"""Read-only structural audit of a lean4export 3.x NDJSON file.

Run: python check_export.py FILE --expect Namespace.theorem
The export is read once in order, followed by a few seeks for the final term.
This checks declaration records and expression IDs. Kernel replay is separate.
"""

import argparse
import hashlib
import json
import sys
from array import array
from collections import Counter
from pathlib import Path

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
QUOT = {"type": "Quot", "ctor": "Quot.mk", "lift": "Quot.lift", "ind": "Quot.ind"}
STRIDE = 512
TRAILING_ID = (b'{"app":', b'{"bvar":', b'{"const":', b'{"forallE":')


def check(ok, message):
    if not ok:
        raise ValueError(message)


def fast_id(line):
    """The exporter sorts object keys. Read just the ID from expression records."""
    if line.startswith(b'{"ie":'):
        return int(line[6:line.index(b",", 6)])
    if line.startswith(TRAILING_ID):
        return int(line[line.rindex(b',"ie":') + 6:line.rindex(b"}")])
    return None


def audit(path, expected):
    digest = hashlib.sha256()
    names, parents, declared = [""], array("I", [0]), bytearray(1)
    offsets = array("Q")
    counts, axioms, primitives = Counter(), {}, {}
    size = lines = exprs = levels = groups = 0
    meta = last = None

    def name(n):
        parts = []
        while n:
            item = names[n]
            parts.append("«" + item + "»" if "." in item else item)
            n = parents[n]
        return ".".join(reversed(parts))

    def decl(tag, d):
        idx = d["name"]
        check(0 < idx < len(names) and not declared[idx], f"bad or duplicate name ID {idx}")
        declared[idx] = 1
        counts[tag] += 1
        check(not d.get("isUnsafe") and d.get("safety", "safe") == "safe",
              f"unsafe or partial declaration {idx}")
        for key in (("type", "value") if tag in {"def", "opaque", "thm"} else ("type",)):
            ref = d.get(key)
            check(type(ref) is int and 0 <= ref < exprs, f"{tag} {idx} has invalid {key} ID")
        if tag == "axiom":
            axioms[name(idx)] = {"name_id": idx, "type_id": d["type"]}
        if tag == "quot":
            check(QUOT.get(d["kind"]) == name(idx), f"unexpected quotient primitive {idx}")
            primitives[name(idx)] = d["kind"]

    with path.open("rb") as stream:
        for lines, raw in enumerate(stream, 1):
            start = size
            size += len(raw)
            digest.update(raw)
            eid = fast_id(raw)
            if eid is None:
                record = json.loads(raw)
                if "in" in record:
                    idx = record["in"]
                    atom = record.get("str") or record["num"]
                    pre = atom["pre"]
                    check(idx == len(names) and 0 <= pre < idx, f"bad name ID at line {lines}")
                    names.append(atom["str"] if "str" in atom else str(atom["i"]))
                    parents.append(pre)
                    declared.append(0)
                    continue
                if "il" in record:
                    levels += 1
                    check(record["il"] == levels, f"bad universe level at line {lines}")
                    continue
                if "ie" in record:
                    eid = record["ie"]
                else:
                    check(len(record) == 1, f"unknown record at line {lines}")
                    tag, data = next(iter(record.items()))
                    if tag == "meta":
                        check(lines == 1 and data["format"]["version"].startswith("3."),
                              "expected a lean4export 3.x header")
                        meta = data
                        continue
                    groups += 1
                    if tag == "inductive":
                        for key, kind in (("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")):
                            for d in data[key]:
                                decl(kind, d)
                    else:
                        check(tag in {"axiom", "quot", "def", "opaque", "thm"},
                              f"unknown declaration kind {tag}")
                        decl(tag, data)
                    last = (tag, data, lines)
                    continue
            if eid != exprs:
                raise ValueError(f"expected expression {exprs} at line {lines}, got {eid}")
            if exprs % STRIDE == 0:
                offsets.append(start)
            exprs += 1

        check(meta and last and last[0] == "thm", "missing header or final theorem")
        _, theorem, line_no = last
        check(line_no == lines, "extra records after the last declaration")
        target = name(theorem["name"])
        check(not expected or target == expected, f"expected {expected}, found {target}")

        def expression(ref):
            stream.seek(offsets[ref // STRIDE])
            for line in stream:
                eid = fast_id(line)
                if eid is None and b'"ie"' in line:
                    eid = json.loads(line).get("ie")
                if eid == ref:
                    node = json.loads(line)
                    check(node.pop("ie") == ref and len(node) == 1, f"bad expression {ref}")
                    return node
            raise ValueError(f"missing expression {ref}")

        def describe(ref):
            # Follow the final term's own DAG only, without expanding other definitions.
            todo, seen, constants = [ref], set(), set()
            while todo and len(seen) < 10000:
                idx = todo.pop()
                if idx in seen:
                    continue
                seen.add(idx)
                node = expression(idx)
                tag, arg = next(iter(node.items()))
                if tag == "const":
                    constants.add(name(arg["name"]))
                elif tag in {"app", "lam", "forallE", "letE", "proj"}:
                    for key in ("fn", "arg", "type", "body", "value", "struct"):
                        if key in arg:
                            check(0 <= arg[key] < idx, f"bad child reference in expression {idx}")
                            todo.append(arg[key])
                else:
                    check(tag in {"bvar", "sort", "strVal", "natVal"}, f"unknown expression {tag}")
            return {"id": ref, "root": expression(ref), "visited": len(seen),
                    "truncated": bool(todo), "direct_constants": sorted(constants)}

        summary = {
            "file": path.name, "bytes": size, "sha256": digest.hexdigest(),
            "meta": meta, "lines": lines, "names": len(names) - 1, "levels": levels,
            "expressions": exprs, "declaration_records": groups,
            "named_declarations": sum(counts.values()), "by_kind": dict(sorted(counts.items())),
            "axioms": axioms, "unexpected_axioms": sorted(set(axioms) - STANDARD),
            "quotient_primitives": primitives,
            "last_theorem": {"name": target, "name_id": theorem["name"],
                             "type": describe(theorem["type"]),
                             "proof": describe(theorem["value"])},
        }
        summary["structural_audit"] = "FAIL" if summary["unexpected_axioms"] else "PASS"
        return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="lean4export 3.x NDJSON file")
    parser.add_argument("--expect", help="required fully qualified final theorem name")
    args = parser.parse_args()
    try:
        result = audit(args.file, args.expect)
    except (OSError, ValueError, KeyError, TypeError, IndexError) as exc:
        print(f"Audit failed: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(result, indent=2))
    return int(result["structural_audit"] != "PASS")


if __name__ == "__main__":
    raise SystemExit(main())
