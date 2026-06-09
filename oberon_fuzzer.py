#!/usr/bin/env python3
"""
Grammar-based fuzzer for the Oberon-07 programming language.

Generates random Oberon-07 modules by walking Wirth's EBNF productions
top-down (each generator method mirrors one production of the report
"The Programming Language Oberon", revision 2016).

Unlike a purely syntactic generator, this one threads a typed symbol table
through the walk:

  * identifiers are declared before use and reused by reference;
  * record fields belong to their record type (no invented selectors);
  * designators legally traverse arrays, records and pointers, with
    in-range index expressions;
  * operators are applied to operands of the right type (DIV on integers,
    "/" on reals/sets, & on booleans, ...);
  * procedure calls match the declared signature, including VAR parameters
    (which receive designators, not expressions);
  * proper procedures are called as statements, function procedures inside
    expressions of their result type;
  * FOR control variables are plain INTEGER variables, array lengths are
    positive, CASE labels are distinct, hex literals start with a digit.

The output is therefore close to compilable, which exercises far more of a
compiler front-end than token soup. For negative testing of a type checker,
pass --chaos P: at every expression node, with probability P, a subexpression
of a deliberately wrong type is produced instead.

Usage:
    python3 oberon_fuzzer.py                  # one module to stdout
    python3 oberon_fuzzer.py -n 5 --seed 42   # five reproducible modules
    python3 oberon_fuzzer.py -d 6             # deeper statement nesting
    python3 oberon_fuzzer.py --chaos 0.05     # sprinkle type errors
    python3 oberon_fuzzer.py -n 100 -o out    # write 100 .Mod files
    python3 oberon_fuzzer.py --selftest 200   # sanity-check 200 seeds
"""

from __future__ import annotations

import argparse
import os
import random
import sys
from dataclasses import dataclass
from typing import Callable, Dict, List, Optional, Tuple

# --------------------------------------------------------------------------- #
# Lexical constants
# --------------------------------------------------------------------------- #

RESERVED = {
    "ARRAY", "BEGIN", "BY", "CASE", "CONST", "DIV", "DO", "ELSE", "ELSIF",
    "END", "FALSE", "FOR", "IF", "IMPORT", "IN", "IS", "MOD", "MODULE", "NIL",
    "OF", "OR", "POINTER", "PROCEDURE", "RECORD", "REPEAT", "RETURN", "THEN",
    "TO", "TRUE", "TYPE", "UNTIL", "VAR", "WHILE",
}

# --------------------------------------------------------------------------- #
# Type model
# --------------------------------------------------------------------------- #


class Type:
    """Base class for the structural type model."""


@dataclass(frozen=True)
class Basic(Type):
    name: str


@dataclass(frozen=True)
class Array(Type):
    length: int
    elem: Type


@dataclass(frozen=True)
class Record(Type):
    fields: Tuple[Tuple[str, Type], ...]


@dataclass(frozen=True)
class Pointer(Type):
    base: Type  # must resolve to a Record


@dataclass(frozen=True)
class Named(Type):
    """A declared type name (TYPE T = ...) wrapping its structural type."""
    name: str
    underlying: Type


INTEGER = Basic("INTEGER")
REAL = Basic("REAL")
BOOLEAN = Basic("BOOLEAN")
CHAR = Basic("CHAR")
SET = Basic("SET")
BASIC_TYPES = [INTEGER, REAL, BOOLEAN, CHAR, SET]


def resolve(ty: Type) -> Type:
    """Strip Named wrappers down to the structural type."""
    while isinstance(ty, Named):
        ty = ty.underlying
    return ty


# --------------------------------------------------------------------------- #
# Symbols
# --------------------------------------------------------------------------- #


@dataclass(frozen=True)
class Var:
    name: str
    ty: Type


@dataclass(frozen=True)
class ConstSym:
    name: str
    ty: Basic


@dataclass(frozen=True)
class Param:
    ty: Basic
    by_ref: bool


@dataclass(frozen=True)
class Proc:
    name: str
    params: Tuple[Param, ...]
    ret: Optional[Basic]  # None for proper procedures


# --------------------------------------------------------------------------- #
# Token stream -> source text
# --------------------------------------------------------------------------- #

NL = "\x00NL"    # force newline
IND = "\x01IND"  # increase indent
DED = "\x02DED"  # decrease indent

_NO_SPACE_BEFORE = {")", ";", ",", ".", "..", "]", "}", ":", "[", "^"}
_NO_SPACE_AFTER = {"(", "[", ".", "..", "^", "~", "{"}


def render(tokens: List[str], indent_str: str = "  ") -> str:
    """Turn a token stream (with layout sentinels) into formatted source."""
    lines: List[str] = []
    cur: List[str] = []
    indent = 0
    prev: Optional[str] = None

    def flush() -> None:
        nonlocal cur
        if cur:
            lines.append(indent_str * indent + "".join(cur).rstrip())
            cur = []

    for tok in tokens:
        if tok == NL:
            flush()
            prev = None
            continue
        if tok == IND:
            flush()
            indent += 1
            prev = None
            continue
        if tok == DED:
            flush()
            indent = max(0, indent - 1)
            prev = None
            continue
        if not tok:
            continue

        if prev is None:
            need_space = False
        elif tok == "(":
            # Attach call parentheses to the callee, keep "x * (y)" spaced.
            need_space = not (prev[-1].isalnum()
                              and prev.upper() not in RESERVED)
        elif tok in _NO_SPACE_BEFORE:
            need_space = False
        elif prev in _NO_SPACE_AFTER:
            need_space = False
        else:
            need_space = True

        if need_space:
            cur.append(" ")
        cur.append(tok)
        prev = tok

    flush()
    return "\n".join(lines)


# --------------------------------------------------------------------------- #
# Generator
# --------------------------------------------------------------------------- #

Tokens = List[str]


class OberonFuzzer:
    """Generates one Oberon-07 module per call to module()."""

    def __init__(self, rng: random.Random, max_depth: int = 4,
                 chaos: float = 0.0):
        self.rng = rng
        self.max_depth = max_depth  # statement nesting budget
        self.chaos = chaos          # probability of a wrong-typed subexpr
        self.scopes: List[Dict[str, list]] = [{}]
        self._counter = 0
        self._gen: Dict[str, Callable[[int], Tokens]] = {
            "INTEGER": self.int_expr,
            "REAL": self.real_expr,
            "BOOLEAN": self.bool_expr,
            "CHAR": self.char_expr,
            "SET": self.set_expr,
        }

    # -- naming / scopes ----------------------------------------------------- #

    def fresh(self, prefix: str) -> str:
        self._counter += 1
        name = f"{prefix}{self._counter}"
        while name.upper() in RESERVED:
            self._counter += 1
            name = f"{prefix}{self._counter}"
        return name

    def mark(self, name: str) -> str:
        """Maybe attach an export mark (only legal at module level)."""
        if len(self.scopes) == 1 and self.rng.random() < 0.15:
            return name + "*"
        return name

    def push_scope(self) -> None:
        self.scopes.append({})

    def pop_scope(self) -> None:
        self.scopes.pop()

    def declare(self, cat: str, sym) -> None:
        self.scopes[-1].setdefault(cat, []).append(sym)

    def visible(self, cat: str) -> list:
        out: list = []
        for scope in self.scopes:
            out.extend(scope.get(cat, []))
        return out

    def plain_vars(self, basic: Basic) -> List[str]:
        """Names of visible variables whose type is directly `basic`."""
        return [v.name for v in self.visible("var")
                if resolve(v.ty) == basic]

    # -- weighted choice ------------------------------------------------------ #

    def pick(self, options: List[Tuple[float, Callable[[], Tokens]]]) -> Tokens:
        weights = [w for w, _ in options]
        thunk = self.rng.choices([f for _, f in options],
                                 weights=weights, k=1)[0]
        return thunk()

    # -- literals -------------------------------------------------------------- #

    @staticmethod
    def _hexlit(value: int, suffix: str) -> str:
        # Oberon hex literals must begin with a digit: 0FFH, not FFH.
        s = f"{value:X}"
        if s[0] not in "0123456789":
            s = "0" + s
        return s + suffix

    def int_literal(self) -> str:
        if self.rng.random() < 0.2:
            return self._hexlit(self.rng.randint(0, 0xFFFF), "H")
        return str(self.rng.randint(0, 9999))

    def real_literal(self) -> str:
        if self.rng.random() < 0.3:
            return f"{self.rng.uniform(0, 100):.2f}E{self.rng.randint(-6, 6)}"
        return f"{self.rng.uniform(0, 1000):.4f}"

    def char_literal(self) -> str:
        if self.rng.random() < 0.6:
            return '"%s"' % self.rng.choice("ABCXYZabcxyz0123*+- ")
        return self._hexlit(self.rng.randint(32, 126), "X")

    # -- designators ------------------------------------------------------------ #
    #
    # leaf_paths enumerates every legal selector chain from a variable down to
    # a basic-typed component: v, v[i], v.f, v^.f[i], ... Array indices are
    # left as (IDX, length) holes and filled with in-range expressions later.

    def leaf_paths(self, var: Var) -> List[Tuple[list, Basic]]:
        out: List[Tuple[list, Basic]] = []

        def walk(toks: list, ty: Type, depth: int) -> None:
            ty = resolve(ty)
            if isinstance(ty, Basic):
                out.append((toks, ty))
                return
            if depth == 0:
                return
            if isinstance(ty, Array):
                walk(toks + ["[", ("IDX", ty.length), "]"],
                     ty.elem, depth - 1)
            elif isinstance(ty, Record):
                for fname, fty in ty.fields:
                    walk(toks + [".", fname], fty, depth - 1)
            elif isinstance(ty, Pointer):
                walk(toks + ["^"], ty.base, depth - 1)

        walk([var.name], var.ty, 3)
        return out

    def fill_path(self, toks: list) -> Tokens:
        out: Tokens = []
        for t in toks:
            if isinstance(t, tuple):  # ("IDX", length)
                out.extend(self.index_tokens(t[1]))
            else:
                out.append(t)
        return out

    def index_tokens(self, length: int) -> Tokens:
        ints = self.plain_vars(INTEGER)
        if ints and length > 0 and self.rng.random() < 0.3:
            # i MOD len is always in range, whatever i holds.
            return [self.rng.choice(ints), "MOD", str(length)]
        return [str(self.rng.randint(0, max(0, length - 1)))]

    def designator_of(self, basic: Basic) -> Optional[Tokens]:
        """A random designator of the requested basic type, or None."""
        cands = [toks
                 for v in self.visible("var")
                 for toks, bty in self.leaf_paths(v)
                 if bty == basic]
        if not cands:
            return None
        return self.fill_path(self.rng.choice(cands))

    # -- expressions -------------------------------------------------------------- #
    #
    # expression(ty, d) dispatches on the requested type. All recursion goes
    # back through expression() so the chaos hook can fire at any node.

    def expression(self, ty: Basic, d: int) -> Tokens:
        if self.chaos > 0 and self.rng.random() < self.chaos:
            ty = self.rng.choice([b for b in BASIC_TYPES if b != ty])
        return self._gen[ty.name](d)

    def _consts_of(self, ty: Basic) -> List[str]:
        return [c.name for c in self.visible("const") if c.ty == ty]

    def _funcs_of(self, ty: Basic) -> List[Proc]:
        return [p for p in self.visible("proc") if p.ret == ty]

    def call(self, proc: Proc) -> Tokens:
        toks: Tokens = [proc.name, "("]
        for i, p in enumerate(proc.params):
            if i:
                toks.append(",")
            if p.by_ref:
                # VAR parameters require a designator, not an expression.
                dsg = self.designator_of(p.ty)
                toks += dsg if dsg else self.expression(p.ty, 0)
            else:
                toks += self.expression(p.ty, 1)
        toks.append(")")
        return toks

    def _terminal_options(self, ty: Basic, literal: Callable[[], str]
                          ) -> List[Tuple[float, Callable[[], Tokens]]]:
        opts: List[Tuple[float, Callable[[], Tokens]]] = [
            (3.0, lambda: [literal()]),
            (2.5, lambda: self.designator_of(ty) or [literal()]),
        ]
        consts = self._consts_of(ty)
        if consts:
            opts.append((1.5, lambda: [self.rng.choice(consts)]))
        return opts

    def _func_option(self, ty: Basic, d: int,
                     opts: List[Tuple[float, Callable[[], Tokens]]]) -> None:
        funcs = self._funcs_of(ty)
        if funcs and d > 0:
            opts.append((0.8, lambda: self.call(self.rng.choice(funcs))))

    def int_expr(self, d: int) -> Tokens:
        opts = self._terminal_options(INTEGER, self.int_literal)
        if d > 0:
            opts += [
                (1.5, lambda: self.expression(INTEGER, d - 1)
                    + [self.rng.choice(["+", "-", "*"])]
                    + self.expression(INTEGER, d - 1)),
                # Literal nonzero divisor: keeps generated code trap-free.
                (1.0, lambda: self.expression(INTEGER, d - 1)
                    + [self.rng.choice(["DIV", "MOD"]),
                       str(self.rng.randint(1, 99))]),
                (0.6, lambda: ["-", "("] + self.expression(INTEGER, d - 1)
                    + [")"]),
                (0.6, lambda: ["ABS", "("] + self.expression(INTEGER, d - 1)
                    + [")"]),
                (0.5, lambda: ["ORD", "("] + self.expression(CHAR, d - 1)
                    + [")"]),
                (0.4, lambda: ["("] + self.expression(INTEGER, d - 1)
                    + [")"]),
            ]
        self._func_option(INTEGER, d, opts)
        return self.pick(opts)

    def real_expr(self, d: int) -> Tokens:
        opts = self._terminal_options(REAL, self.real_literal)
        if d > 0:
            opts += [
                (1.5, lambda: self.expression(REAL, d - 1)
                    + [self.rng.choice(["+", "-", "*"])]
                    + self.expression(REAL, d - 1)),
                (0.8, lambda: self.expression(REAL, d - 1)
                    + ["/", f"{self.rng.uniform(0.5, 9.5):.2f}"]),
                (0.8, lambda: ["FLT", "("] + self.expression(INTEGER, d - 1)
                    + [")"]),
                (0.5, lambda: ["-", "("] + self.expression(REAL, d - 1)
                    + [")"]),
                (0.4, lambda: ["ABS", "("] + self.expression(REAL, d - 1)
                    + [")"]),
            ]
        self._func_option(REAL, d, opts)
        return self.pick(opts)

    def bool_expr(self, d: int) -> Tokens:
        opts = [
            (1.5, lambda: [self.rng.choice(["TRUE", "FALSE"])]),
            (2.0, lambda: self.designator_of(BOOLEAN) or ["TRUE"]),
        ]
        if d > 0:
            def relation() -> Tokens:
                t = self.rng.choice([INTEGER, REAL, CHAR])
                op = self.rng.choice(["=", "#", "<", "<=", ">", ">="])
                return (self.expression(t, d - 1) + [op]
                        + self.expression(t, d - 1))

            def junction() -> Tokens:
                # Operands are parenthesized: relations bind looser than &/OR.
                op = self.rng.choice(["&", "OR"])
                return (["("] + self.expression(BOOLEAN, d - 1) + [")", op,
                        "("] + self.expression(BOOLEAN, d - 1) + [")"])

            opts += [
                (2.5, relation),
                (1.2, junction),
                (0.8, lambda: ["~", "("] + self.expression(BOOLEAN, d - 1)
                    + [")"]),
                (0.6, lambda: ["ODD", "("] + self.expression(INTEGER, d - 1)
                    + [")"]),
                (0.5, lambda: self.expression(INTEGER, d - 1) + ["IN"]
                    + self.expression(SET, d - 1)),
            ]
        self._func_option(BOOLEAN, d, opts)
        return self.pick(opts)

    def char_expr(self, d: int) -> Tokens:
        opts = self._terminal_options(CHAR, self.char_literal)
        if d > 0:
            opts.append(
                (0.6, lambda: ["CHR", "("] + self.expression(INTEGER, d - 1)
                    + ["MOD", "256", ")"]))
        self._func_option(CHAR, d, opts)
        return self.pick(opts)

    def set_expr(self, d: int) -> Tokens:
        def set_literal() -> Tokens:
            toks: Tokens = ["{"]
            for i in range(self.rng.randint(0, 3)):
                if i:
                    toks.append(",")
                a = self.rng.randint(0, 31)
                if self.rng.random() < 0.3:
                    toks += [str(a), "..", str(self.rng.randint(a, 31))]
                else:
                    toks.append(str(a))
            toks.append("}")
            return toks

        opts = [
            (3.0, set_literal),
            (2.0, lambda: self.designator_of(SET) or set_literal()),
        ]
        if d > 0:
            opts += [
                (1.2, lambda: self.expression(SET, d - 1)
                    + [self.rng.choice(["+", "-", "*", "/"])]
                    + self.expression(SET, d - 1)),
                (0.4, lambda: ["("] + self.expression(SET, d - 1) + [")"]),
            ]
        self._func_option(SET, d, opts)
        return self.pick(opts)

    # -- statements ------------------------------------------------------------- #

    def expr_depth(self) -> int:
        return self.rng.randint(1, 3)

    def stmt_seq(self, d: int) -> Tokens:
        toks: Tokens = []
        for i in range(self.rng.randint(1, 3)):
            if i:
                toks += [";", NL]
            toks += self.statement(d)
        return toks

    def statement(self, d: int) -> Tokens:
        opts: List[Tuple[float, Callable[[], Tokens]]] = [
            (4.0, self.assignment),
            (1.2, self.builtin_call),
        ]
        propers = [p for p in self.visible("proc") if p.ret is None]
        if propers:
            opts.append((1.5, lambda: self.call(self.rng.choice(propers))))
        if d > 0:
            opts += [
                (1.4, lambda: self.if_stmt(d)),
                (0.9, lambda: self.while_stmt(d)),
                (0.6, lambda: self.repeat_stmt(d)),
                (0.9, lambda: self.for_stmt(d)),
                (0.6, lambda: self.case_stmt(d)),
            ]
        return self.pick(opts)

    def assignment(self) -> Tokens:
        """assignment = designator ":=" expression."""
        ptrs = [v.name for v in self.visible("var")
                if isinstance(resolve(v.ty), Pointer)]
        if ptrs and self.rng.random() < 0.1:
            return [self.rng.choice(ptrs), ":=", "NIL"]
        cands = [(toks, bty)
                 for v in self.visible("var")
                 for toks, bty in self.leaf_paths(v)]
        toks, bty = self.rng.choice(cands)
        return (self.fill_path(toks) + [":="]
                + self.expression(bty, self.expr_depth()))

    def builtin_call(self) -> Tokens:
        def inc_dec() -> Tokens:
            op = self.rng.choice(["INC", "DEC"])
            toks = [op, "("] + self.designator_of(INTEGER)
            if self.rng.random() < 0.3:
                toks += [",", str(self.rng.randint(1, 9))]
            return toks + [")"]

        def incl_excl() -> Tokens:
            op = self.rng.choice(["INCL", "EXCL"])
            return ([op, "("] + self.designator_of(SET)
                    + [",", str(self.rng.randint(0, 31)), ")"])

        opts = [
            (1.5, inc_dec),
            (1.0, incl_excl),
            (0.8, lambda: ["ASSERT", "("] + self.expression(BOOLEAN, 1)
                + [")"]),
        ]
        ptrs = [v.name for v in self.visible("var")
                if isinstance(resolve(v.ty), Pointer)]
        if ptrs:
            opts.append(
                (1.0, lambda: ["NEW", "(", self.rng.choice(ptrs), ")"]))
        return self.pick(opts)

    def if_stmt(self, d: int) -> Tokens:
        toks = (["IF"] + self.expression(BOOLEAN, 2) + ["THEN", IND, NL]
                + self.stmt_seq(d - 1) + [DED, NL])
        if self.rng.random() < 0.3:
            toks += (["ELSIF"] + self.expression(BOOLEAN, 2)
                     + ["THEN", IND, NL] + self.stmt_seq(d - 1) + [DED, NL])
        if self.rng.random() < 0.4:
            toks += ["ELSE", IND, NL] + self.stmt_seq(d - 1) + [DED, NL]
        return toks + ["END"]

    def while_stmt(self, d: int) -> Tokens:
        return (["WHILE"] + self.expression(BOOLEAN, 2) + ["DO", IND, NL]
                + self.stmt_seq(d - 1) + [DED, NL, "END"])

    def repeat_stmt(self, d: int) -> Tokens:
        return (["REPEAT", IND, NL] + self.stmt_seq(d - 1)
                + [DED, NL, "UNTIL"] + self.expression(BOOLEAN, 2))

    def for_stmt(self, d: int) -> Tokens:
        ctrl = self.rng.choice(self.plain_vars(INTEGER))
        toks = (["FOR", ctrl, ":="] + self.expression(INTEGER, 1)
                + ["TO"] + self.expression(INTEGER, 1))
        if self.rng.random() < 0.3:
            toks += ["BY", str(self.rng.choice([1, 2, 3, -1, -2]))]
        return toks + ["DO", IND, NL] + self.stmt_seq(d - 1) + [DED, NL, "END"]

    def case_stmt(self, d: int) -> Tokens:
        subject = self.designator_of(INTEGER)
        labels = self.rng.sample(range(0, 256), self.rng.randint(1, 3))
        toks = ["CASE"] + subject + ["OF", IND, NL]
        for i, label in enumerate(labels):
            if i:
                toks.append("|")
            toks += [str(label), ":"] + self.statement(d - 1) + [NL]
        return toks + [DED, "END"]

    # -- declarations -------------------------------------------------------------- #

    def random_type(self, d: int) -> Type:
        opts: List[Tuple[float, Callable[[], Type]]] = [
            (3.0, lambda: self.rng.choice(BASIC_TYPES)),
        ]
        named = self.visible("type")
        if named:
            opts.append((1.5, lambda: self.rng.choice(named)))
        if d > 0:
            opts += [
                (1.2, lambda: Array(self.rng.randint(1, 20),
                                    self.random_type(d - 1))),
                (1.0, lambda: Record(tuple(
                    (self.fresh("f"), self.random_type(d - 1))
                    for _ in range(self.rng.randint(1, 3))))),
                (0.7, self.pointer_type),
            ]
        weights = [w for w, _ in opts]
        return self.rng.choices([f for _, f in opts],
                                weights=weights, k=1)[0]()

    def pointer_type(self) -> Type:
        # Pointer bases must be records; prefer an already-declared one.
        recs = [t for t in self.visible("type")
                if isinstance(resolve(t), Record)]
        if recs and self.rng.random() < 0.6:
            return Pointer(self.rng.choice(recs))
        fields = tuple((self.fresh("f"), self.rng.choice(BASIC_TYPES))
                       for _ in range(self.rng.randint(1, 2)))
        return Pointer(Record(fields))

    def type_tokens(self, ty: Type) -> Tokens:
        if isinstance(ty, (Basic, Named)):
            return [ty.name]
        if isinstance(ty, Array):
            return ["ARRAY", str(ty.length), "OF"] + self.type_tokens(ty.elem)
        if isinstance(ty, Record):
            toks: Tokens = ["RECORD", IND, NL]
            for fname, fty in ty.fields:
                toks += [fname, ":"] + self.type_tokens(fty) + [";", NL]
            return toks + [DED, "END"]
        if isinstance(ty, Pointer):
            return ["POINTER", "TO"] + self.type_tokens(ty.base)
        raise TypeError(f"unknown type {ty!r}")

    def const_value(self, ty: Basic) -> Tokens:
        if ty == INTEGER:
            consts = self._consts_of(INTEGER)
            if consts and self.rng.random() < 0.3:
                return [self.rng.choice(consts),
                        self.rng.choice(["+", "-", "*"]),
                        str(self.rng.randint(1, 9))]
            return [self.int_literal()]
        return [self.real_literal()]

    def declarations(self, module: bool) -> Tokens:
        toks: Tokens = []

        if self.rng.random() < (0.8 if module else 0.4):
            toks += ["CONST", IND, NL]
            for _ in range(self.rng.randint(1, 3)):
                ty = self.rng.choice([INTEGER, INTEGER, REAL])
                name = self.fresh("c")
                toks += [self.mark(name), "="] + self.const_value(ty)
                toks += [";", NL]
                self.declare("const", ConstSym(name, ty))
            toks += [DED]

        if self.rng.random() < (0.6 if module else 0.25):
            toks += ["TYPE", IND, NL]
            for _ in range(self.rng.randint(1, 3)):
                ty = self.random_type(2)
                name = self.fresh("T")
                toks += [self.mark(name), "="] + self.type_tokens(ty)
                toks += [";", NL]
                self.declare("type", Named(name, ty))
            toks += [DED]

        var_lines: Tokens = []
        if module:
            # One global of every basic type: guarantees that designators,
            # VAR-parameter arguments and FOR control variables always exist.
            for basic in BASIC_TYPES:
                name = self.fresh("g")
                self.declare("var", Var(name, basic))
                var_lines += [self.mark(name), ":", basic.name, ";", NL]
        for _ in range(self.rng.randint(1, 4) if module
                       else self.rng.randint(0, 3)):
            ty = self.random_type(2)
            name = self.fresh("v")
            self.declare("var", Var(name, ty))
            var_lines += [self.mark(name), ":"] + self.type_tokens(ty)
            var_lines += [";", NL]
        if var_lines:
            toks += ["VAR", IND, NL] + var_lines + [DED]

        return toks + [NL]

    # -- procedures / module --------------------------------------------------------- #

    def procedure_decl(self) -> Tokens:
        name = self.fresh("P")
        marked = self.mark(name)
        params = tuple(Param(self.rng.choice(BASIC_TYPES),
                             self.rng.random() < 0.3)
                       for _ in range(self.rng.randint(0, 3)))
        ret = self.rng.choice(BASIC_TYPES) if self.rng.random() < 0.4 else None

        self.push_scope()
        try:
            toks: Tokens = ["PROCEDURE", marked, "("]
            for i, p in enumerate(params):
                if i:
                    toks.append(";")
                if p.by_ref:
                    toks.append("VAR")
                pname = self.fresh("p")
                self.declare("var", Var(pname, p.ty))
                toks += [pname, ":", p.ty.name]
            toks.append(")")
            if ret:
                toks += [":", ret.name]
            toks += [";", NL]

            toks += self.declarations(module=False)
            toks += ["BEGIN", IND, NL]
            toks += self.stmt_seq(self.max_depth)
            if ret:
                toks += [NL, "RETURN"] + self.expression(ret, 2)
            toks += [DED, NL, "END", name, ";", NL, NL]
            return toks
        finally:
            self.pop_scope()
            self.declare("proc", Proc(name, params, ret))

    def module(self) -> Tokens:
        name = f"Fuzz{self.rng.randint(0, 9999)}"
        toks: Tokens = ["MODULE", name, ";", NL, NL]
        toks += self.declarations(module=True)
        for _ in range(self.rng.randint(1, 3)):
            toks += self.procedure_decl()
        toks += ["BEGIN", IND, NL]
        toks += self.stmt_seq(self.max_depth)
        toks += [DED, NL, "END", name, "."]
        return toks


# --------------------------------------------------------------------------- #
# Public API
# --------------------------------------------------------------------------- #


def generate_program(seed: Optional[int] = None, max_depth: int = 4,
                     chaos: float = 0.0) -> str:
    """Generate one Oberon-07 module as a formatted source string."""
    fuzzer = OberonFuzzer(random.Random(seed), max_depth=max_depth,
                          chaos=chaos)
    return render(fuzzer.module())


def selftest(count: int) -> int:
    """Cheap structural checks over many seeds (brackets, framing)."""
    for i in range(count):
        chaos = 0.1 if i % 3 == 0 else 0.0
        src = generate_program(seed=i, max_depth=2 + i % 5, chaos=chaos)
        for opener, closer in [("(", ")"), ("[", "]"), ("{", "}")]:
            if src.count(opener) != src.count(closer):
                print(f"seed {i}: unbalanced {opener}{closer}\n{src}")
                return 1
        if not (src.startswith("MODULE") and src.rstrip().endswith(".")):
            print(f"seed {i}: bad module framing\n{src}")
            return 1
    print(f"selftest OK: {count} programs generated and checked")
    return 0


# --------------------------------------------------------------------------- #
# CLI
# --------------------------------------------------------------------------- #


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Grammar-based, type-aware fuzzer for Oberon-07.")
    parser.add_argument("-n", "--count", type=int, default=1,
                        help="number of modules to generate (default: 1)")
    parser.add_argument("--seed", type=int, default=None,
                        help="base RNG seed; program i uses seed+i")
    parser.add_argument("-d", "--max-depth", type=int, default=4,
                        help="statement nesting budget (default: 4)")
    parser.add_argument("--chaos", type=float, default=0.0, metavar="P",
                        help="probability of injecting a wrong-typed "
                             "subexpression at each expression node "
                             "(type-checker fuzzing; default: 0)")
    parser.add_argument("-o", "--out-dir", default=None,
                        help="write each module to a .Mod file in this dir")
    parser.add_argument("--selftest", type=int, default=None, metavar="N",
                        help="generate and structurally check N seeds, "
                             "then exit")
    args = parser.parse_args(argv)

    if args.selftest is not None:
        return selftest(args.selftest)

    if args.out_dir:
        os.makedirs(args.out_dir, exist_ok=True)

    for i in range(args.count):
        seed = None if args.seed is None else args.seed + i
        program = generate_program(seed=seed, max_depth=args.max_depth,
                                   chaos=args.chaos)
        if args.out_dir:
            path = os.path.join(args.out_dir, f"fuzz_{i:04d}.Mod")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(program + "\n")
            print(path)
        else:
            if args.count > 1:
                print(f"(* ---- program {i} (seed={seed}) ---- *)")
            print(program)
            print()

    return 0


if __name__ == "__main__":
    sys.exit(main())
