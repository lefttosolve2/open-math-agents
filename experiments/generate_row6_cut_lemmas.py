"""Generate compositional Lean checks for a reached Row6 certificate subtree.

The input is Mason Hargrave's checksum-pinned v6 archive.  The parser expands
the exact archived certificate, propagates the checker's state to every node,
and numbers nodes in deterministic postorder.  The generated Lean proof gives
each node its own certificate definition and check theorem, so no theorem asks
the kernel to normalise an already-proved child tree.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import md5
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile


sys.set_int_max_str_digits(0)

ARCHIVE_MD5 = "ba167e3a7842dff30c00317a25669a14"
TOKEN = re.compile(r"\s+|c\d+e\d+_s\d+|\.[UTAKO]|[0-9]+|[\[\](),]")


def tokens(source: str):
    index = 0
    while index < len(source):
        match = TOKEN.match(source, index)
        if not match:
            raise ValueError(f"unrecognised certificate syntax at offset {index}")
        token = match[0]
        if not token.isspace():
            yield token
        index = match.end()


def expand(source: str, definitions: dict[str, str]):
    for token in tokens(source):
        if token in definitions:
            yield from expand(definitions[token], definitions)
        else:
            yield token


def archive_certificate(archive: ZipFile, prime: int, exponent: int):
    module = f"Row6Cert{prime}{exponent}"
    filename = re.compile(rf"lean/{module}(?:_[a-z]+)?\.lean")
    definitions: dict[str, str] = {}
    for name in archive.namelist():
        if filename.fullmatch(name):
            source = archive.read(name).decode()
            definitions.update(re.findall(r"^def (\w+) : Cert := (.+)$", source, re.M))
    root = f"cert_c{prime}e{exponent}"
    if root not in definitions:
        raise ValueError(f"archive does not define {root}")
    return expand(definitions[root], definitions)


State = tuple[tuple[int, ...], int, int, int, int]


@dataclass
class Node:
    number: int
    kind: str
    state: State
    args: tuple
    children: tuple["Node", ...]
    size: int


@dataclass
class CutRef:
    module: int
    state: State
    size: int = 0


@dataclass
class Fragment:
    node: Node
    children: tuple["Fragment | CutRef", ...]
    size: int


@dataclass
class CompactModule:
    number: int
    fragment: Fragment


class Parser:
    def __init__(self, source, prime: int, exponent: int):
        self.source = iter(source)
        self.prime = prime
        self.exponent = exponent
        self.initial_numerator = prime**exponent + 1
        self.nodes: list[Node] = []

    def expect(self, expected: str):
        got = next(self.source)
        if got != expected:
            raise ValueError(f"expected {expected}, found {got}")

    def read_list(self) -> tuple[int, ...]:
        self.expect("[")
        result: list[int] = []
        token = next(self.source)
        while token != "]":
            result.append(int(token))
            token = next(self.source)
            if token == "]":
                break
            if token != ",":
                raise ValueError(f"invalid list separator {token}")
            token = next(self.source)
        return tuple(result)

    def add(self, kind: str, state: State, args=(), children=()) -> Node:
        size = 1 + sum(child.size for child in children)
        node = Node(len(self.nodes), kind, state, tuple(args), tuple(children), size)
        self.nodes.append(node)
        return node

    def parse_node(self, state: State) -> Node:
        roots, remaining, numerator, denominator, lower = state
        token = next(self.source)
        if token in (".U", ".T"):
            return self.add(token[1], state)
        if token != "(":
            raise ValueError(f"invalid constructor {token}")
        kind = next(self.source)
        if kind == ".O":
            obstruction = int(next(self.source))
            node = self.add("O", state, (obstruction,))
        elif kind == ".A":
            upper = int(next(self.source))
            witnesses = self.read_list()
            child = self.parse_node((roots, remaining, numerator, denominator, upper))
            node = self.add("A", state, (upper, witnesses), (child,))
        elif kind == ".K":
            subset = self.read_list()
            charge = int(next(self.source))
            binary_cost = int(next(self.source))
            new_roots = tuple(root for root in roots if root not in subset)
            if self.initial_numerator % lower:
                new_roots += (lower,)
            included = self.parse_node(
                (new_roots, remaining - charge, numerator * (lower + 1),
                 denominator * lower, lower + 1)
            )
            excluded = self.parse_node((roots, remaining, numerator, denominator, lower + 1))
            node = self.add("K", state, (subset, charge, binary_cost), (included, excluded))
        else:
            raise ValueError(f"unknown constructor {kind}")
        self.expect(")")
        return node


def lean_list(values: tuple[int, ...]) -> str:
    return "[" + ", ".join(map(str, values)) + "]"


def state_args(state: State) -> str:
    roots, remaining, numerator, denominator, lower = state
    return f"{lean_list(roots)} {remaining} {numerator} {denominator} {lower}"


def cert_expression(node: Node) -> str:
    if node.kind in ("U", "T"):
        return f".{node.kind}"
    if node.kind == "O":
        return f"(.O {node.args[0]})"
    if node.kind == "A":
        upper, witnesses = node.args
        return f"(.A {upper} {lean_list(witnesses)} cert_{node.children[0].number})"
    subset, charge, binary_cost = node.args
    return (f"(.K {lean_list(subset)} {charge} {binary_cost} "
            f"cert_{node.children[0].number} cert_{node.children[1].number})")


def theorem(node: Node) -> str:
    target = f"check Pc cert_{node.number} {state_args(node.state)} = true"
    if node.kind in ("U", "T", "O"):
        proof = "by decide"
    elif node.kind == "A":
        child = node.children[0]
        proof = f"check_A_compose (by decide) cert_{child.number}_ok"
    else:
        included, excluded = node.children
        proof = (f"check_K_compose (by decide) cert_{included.number}_ok "
                 f"cert_{excluded.number}_ok")
    return f"theorem cert_{node.number}_ok : {target} := {proof}"


def select_subtree(nodes: list[Node], root: Node, limit: int | None) -> Node:
    if limit is None or root.size <= limit:
        return root
    candidates = (node for node in nodes if node.size <= limit)
    return max(candidates, key=lambda node: (node.size, node.number))


HEADER = """import Row6Checker

/-! Generated by `generate_row6_cut_lemmas.py` from checksum-pinned Hargrave v6 data. -/

namespace Row6GeneratedCut

open Row6

def Pc : Params := ⟨__PRIME__, __EXPONENT__, 2 ^ __GAP_BITS__⟩

theorem check_A_compose {P : Params} {upper : Nat} {witnesses : List Nat}
    {child : Cert} {roots : List Nat} {remaining numerator denominator lower : Nat}
    (hlocal : (decide (lower ≤ upper) &&
      candOk P roots remaining lower upper witnesses) = true)
    (hchild : check P child roots remaining numerator denominator upper = true) :
    check P (.A upper witnesses child) roots remaining numerator denominator lower = true := by
  obtain ⟨hlower, hcand⟩ := Bool.and_eq_true_iff.mp hlocal
  simp only [check, Bool.and_eq_true]
  exact ⟨⟨hlower, hcand⟩, hchild⟩

theorem check_K_compose {P : Params} {subset : List Nat} {charge binaryCost : Nat}
    {included excluded : Cert} {roots : List Nat}
    {remaining numerator denominator lower : Nat}
    (hlocal : ((2 ^ binaryCost * (P.z ^ charge * ThmA.lprod subset) == lower + 1) &&
      subset.all (fun root => roots.contains root) && decide (charge ≤ remaining)) = true)
    (hincluded : check P included
      (roots.filter (fun root => !subset.contains root) ++
        (if (P.z ^ P.e + 1) % lower == 0 then [] else [lower]))
      (remaining - charge) (numerator * (lower + 1)) (denominator * lower)
      (lower + 1) = true)
    (hexcluded : check P excluded roots remaining numerator denominator (lower + 1) = true) :
    check P (.K subset charge binaryCost included excluded)
      roots remaining numerator denominator lower = true := by
  have houter := Bool.and_eq_true_iff.mp hlocal
  have hguards := Bool.and_eq_true_iff.mp houter.1
  simp only [check, Bool.and_eq_true]
  exact ⟨⟨⟨⟨hguards.1, hguards.2⟩, houter.2⟩, hincluded⟩, hexcluded⟩

"""


def emit(output: Path, nodes: list[Node], selected: Node, prime: int,
         exponent: int, gap_bits: int):
    first = selected.number - selected.size + 1
    chosen = nodes[first:selected.number + 1]
    with output.open("w") as target:
        target.write(HEADER.replace("__PRIME__", str(prime))
                     .replace("__EXPONENT__", str(exponent))
                     .replace("__GAP_BITS__", str(gap_bits)))
        target.write(f"-- Original postorder nodes {first} through {selected.number}; "
                     f"{selected.size} reached nodes.\n\n")
        for node in chosen:
            target.write(f"def cert_{node.number} : Cert := {cert_expression(node)}\n")
            target.write(theorem(node) + "\n\n")
        target.write(f"theorem selected_cut_ok : check Pc cert_{selected.number} "
                     f"{state_args(selected.state)} = true := cert_{selected.number}_ok\n\n")
        target.write("#print axioms selected_cut_ok\n\nend Row6GeneratedCut\n")


def configured_header(prime: int, exponent: int, gap_bits: int) -> str:
    return (HEADER.replace("__PRIME__", str(prime))
            .replace("__EXPONENT__", str(exponent))
            .replace("__GAP_BITS__", str(gap_bits)))


def emit_chunked(output_dir: Path, nodes: list[Node], root: Node, prime: int,
                 exponent: int, gap_bits: int, chunk_size: int):
    if chunk_size <= 0:
        raise ValueError("chunk size must be positive")
    output_dir.mkdir(parents=True, exist_ok=True)
    support = output_dir / "Row6GeneratedSupport.lean"
    support.write_text(configured_header(prime, exponent, gap_bits) +
                       "end Row6GeneratedCut\n")

    chunks = []
    for chunk_number, first in enumerate(range(0, len(nodes), chunk_size)):
        last = min(first + chunk_size, len(nodes))
        module = f"Row6GeneratedChunk{chunk_number:04d}"
        imported = ("Row6GeneratedSupport" if chunk_number == 0 else
                    f"Row6GeneratedChunk{chunk_number - 1:04d}")
        path = output_dir / f"{module}.lean"
        with path.open("w") as target:
            target.write(f"import {imported}\n\nset_option maxRecDepth 100000\n"
                         f"set_option maxHeartbeats 0\n\n"
                         f"namespace Row6GeneratedCut\n\nopen Row6\n\n")
            target.write(f"-- Exact archived postorder nodes {first} through {last - 1}.\n\n")
            for node in nodes[first:last]:
                target.write(f"def cert_{node.number} : Cert := {cert_expression(node)}\n")
                target.write(theorem(node) + "\n\n")
            if last == len(nodes):
                target.write(f"theorem full_check_ok : check Pc cert_{root.number} "
                             f"{state_args(root.state)} = true := cert_{root.number}_ok\n\n")
                target.write(f"theorem full_run_ok : run Pc cert_{root.number} = true := by\n"
                             f"  exact full_check_ok\n\n"
                             f"#print axioms full_run_ok\n\n")
            target.write("end Row6GeneratedCut\n")
        chunks.append({"module": module, "first": first, "last": last - 1,
                       "nodes": last - first, "source_bytes": path.stat().st_size})

    manifest = {
        "archive_md5": ARCHIVE_MD5,
        "prime": prime,
        "exponent": exponent,
        "gap_bits": gap_bits,
        "total_nodes": len(nodes),
        "root_node": root.number,
        "root_state": [list(root.state[0]), *root.state[1:]],
        "chunk_size": chunk_size,
        "chunks": chunks,
    }
    (output_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    return chunks


def compact_cert_expression(part: Fragment | CutRef) -> str:
    if isinstance(part, CutRef):
        return f"cut_{part.module}"
    node = part.node
    if node.kind in ("U", "T"):
        return f".{node.kind}"
    if node.kind == "O":
        return f"(.O {node.args[0]})"
    if node.kind == "A":
        upper, witnesses = node.args
        return f"(.A {upper} {lean_list(witnesses)} {compact_cert_expression(part.children[0])})"
    subset, charge, binary_cost = node.args
    return (f"(.K {lean_list(subset)} {charge} {binary_cost} "
            f"{compact_cert_expression(part.children[0])} "
            f"{compact_cert_expression(part.children[1])})")


def compact_proof(part: Fragment | CutRef) -> str:
    if isinstance(part, CutRef):
        return f"cut_{part.module}_ok"
    node = part.node
    if node.kind in ("U", "T", "O"):
        return "(by decide)"
    if node.kind == "A":
        return f"(check_A_compose (by decide) {compact_proof(part.children[0])})"
    return (f"(check_K_compose (by decide) {compact_proof(part.children[0])} "
            f"{compact_proof(part.children[1])})")


def compact_refs(part: Fragment | CutRef, found: set[int]):
    if isinstance(part, CutRef):
        found.add(part.module)
    else:
        for child in part.children:
            compact_refs(child, found)


def partition_compact(nodes: list[Node], root: Node, limit: int):
    if limit <= 0:
        raise ValueError("compact node limit must be positive")
    modules: list[CompactModule] = []
    representations: dict[int, Fragment | CutRef] = {}

    def freeze(fragment: Fragment) -> CutRef:
        number = len(modules)
        modules.append(CompactModule(number, fragment))
        return CutRef(number, fragment.node.state)

    for node in nodes:
        children = [representations[child.number] for child in node.children]
        total = 1 + sum(child.size for child in children)
        if total > limit:
            candidates = sorted(
                (index for index, child in enumerate(children) if isinstance(child, Fragment)),
                key=lambda index: children[index].size,
                reverse=True,
            )
            for index in candidates:
                child = children[index]
                assert isinstance(child, Fragment)
                total -= child.size
                children[index] = freeze(child)
                if total <= limit:
                    break
        if total > limit:
            raise ValueError(f"could not partition node {node.number} under limit {limit}")
        representations[node.number] = Fragment(node, tuple(children), total)

    final = representations[root.number]
    if isinstance(final, Fragment):
        final_ref = freeze(final)
    else:
        final_ref = final
    assert sum(module.fragment.size for module in modules) == len(nodes)
    return modules, final_ref


def emit_compact(output_dir: Path, nodes: list[Node], root: Node, prime: int,
                 exponent: int, gap_bits: int, node_limit: int):
    output_dir.mkdir(parents=True, exist_ok=True)
    (output_dir / "Row6GeneratedSupport.lean").write_text(
        configured_header(prime, exponent, gap_bits) + "end Row6GeneratedCut\n")
    modules, final_ref = partition_compact(nodes, root, node_limit)
    manifest_modules = []
    for module in modules:
        name = f"Row6CompactCut{module.number:04d}"
        dependencies: set[int] = set()
        compact_refs(module.fragment, dependencies)
        path = output_dir / f"{name}.lean"
        with path.open("w") as target:
            target.write("import Row6GeneratedSupport\n")
            for dependency in sorted(dependencies):
                target.write(f"import Row6CompactCut{dependency:04d}\n")
            target.write("\nset_option maxRecDepth 100000\n"
                         "set_option maxHeartbeats 0\n\n"
                         "namespace Row6GeneratedCut\n\nopen Row6\n\n")
            target.write(f"def cut_{module.number} : Cert := "
                         f"{compact_cert_expression(module.fragment)}\n\n")
            target.write(f"theorem cut_{module.number}_ok : check Pc cut_{module.number} "
                         f"{state_args(module.fragment.node.state)} = true := by\n"
                         f"  unfold cut_{module.number}\n"
                         f"  exact {compact_proof(module.fragment)}\n\n")
            if module.number == final_ref.module:
                target.write(f"theorem full_run_ok : run Pc cut_{module.number} = true := by\n"
                             f"  exact cut_{module.number}_ok\n\n"
                             f"#print axioms full_run_ok\n\n")
            target.write("end Row6GeneratedCut\n")
        manifest_modules.append({
            "module": name,
            "root_node": module.fragment.node.number,
            "nodes": module.fragment.size,
            "dependencies": sorted(dependencies),
            "source_bytes": path.stat().st_size,
        })
    manifest = {
        "archive_md5": ARCHIVE_MD5,
        "prime": prime,
        "exponent": exponent,
        "gap_bits": gap_bits,
        "total_nodes": len(nodes),
        "root_node": root.number,
        "root_state": [list(root.state[0]), *root.state[1:]],
        "compact_node_limit": node_limit,
        "final_module": final_ref.module,
        "modules": manifest_modules,
    }
    (output_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    return modules, final_ref


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path, nargs="?")
    parser.add_argument("--prime", type=int, default=5)
    parser.add_argument("--exponent", type=int, default=2)
    parser.add_argument("--gap-bits", type=int, default=43)
    parser.add_argument("--max-subtree-nodes", type=int)
    parser.add_argument("--chunk-dir", type=Path)
    parser.add_argument("--chunk-size", type=int, default=10_000)
    parser.add_argument("--compact-dir", type=Path)
    parser.add_argument("--compact-nodes", type=int, default=1_000)
    args = parser.parse_args()

    if md5(args.archive.read_bytes()).hexdigest() != ARCHIVE_MD5:
        parser.error("unexpected Hargrave v6 archive checksum")
    with ZipFile(args.archive) as archive:
        source = archive_certificate(archive, args.prime, args.exponent)
        cert_parser = Parser(source, args.prime, args.exponent)
        power = args.prime ** args.exponent
        root = cert_parser.parse_node(((), args.exponent, power + 1, power, 3))
        if next(cert_parser.source, None) is not None:
            raise ValueError("unconsumed certificate tokens")

    if args.chunk_dir is not None and args.compact_dir is not None:
        parser.error("choose only one of --chunk-dir and --compact-dir")
    if args.compact_dir is not None:
        if args.output is not None or args.max_subtree_nodes is not None:
            parser.error("--compact-dir cannot be combined with output or --max-subtree-nodes")
        modules, final_ref = emit_compact(
            args.compact_dir, cert_parser.nodes, root, args.prime, args.exponent,
            args.gap_bits, args.compact_nodes)
        print(f"parsed {root.size:,} nodes; emitted {len(modules)} compact modules "
              f"to {args.compact_dir}; final module {final_ref.module}")
    elif args.chunk_dir is not None:
        if args.output is not None or args.max_subtree_nodes is not None:
            parser.error("--chunk-dir cannot be combined with output or --max-subtree-nodes")
        chunks = emit_chunked(args.chunk_dir, cert_parser.nodes, root, args.prime,
                              args.exponent, args.gap_bits, args.chunk_size)
        print(f"parsed {root.size:,} nodes; emitted {len(chunks)} chunks to {args.chunk_dir}")
    else:
        if args.output is None:
            parser.error("output is required unless --chunk-dir is used")
        selected = select_subtree(cert_parser.nodes, root, args.max_subtree_nodes)
        emit(args.output, cert_parser.nodes, selected, args.prime, args.exponent, args.gap_bits)
        print(f"parsed {root.size:,} nodes; emitted reached subtree {selected.number} "
              f"with {selected.size:,} nodes to {args.output}")


if __name__ == "__main__":
    main()
