"""Rebuild the finite jet proof in a temporary directory with Lean 4.33.1.

Usage: python -B verify.py --bin PATH_TO_LEAN_4_33_1_BIN
Only reads source files; temporary outputs are deleted automatically.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from generate import HERE, render

MODULES = (["JetDefs", "JetExceptional"] +
           [f"JetOrd{i:02}" for i in range(18)] +
           ["JetCover", "JetCount", "JetMultiplicity"])


def run(argv, cwd, env):
    p = subprocess.run(argv, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{argv}:\n{p.stdout}")
    if "warning:" in p.stdout or "error:" in p.stdout:
        raise RuntimeError(f"{argv}:\n{p.stdout}")
    return p.stdout


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bin", required=True, type=Path)
    args = parser.parse_args()
    lean = args.bin.resolve() / ("lean.exe" if os.name == "nt" else "lean")
    replay = args.bin.resolve() / ("leanchecker.exe" if os.name == "nt" else "leanchecker")
    if not lean.is_file() or not replay.is_file():
        raise RuntimeError("Lean and leanchecker binaries are required")
    with tempfile.TemporaryDirectory(prefix="factor404-jets-") as t:
        tmp = Path(t)
        env = dict(os.environ, LEAN_PATH=str(tmp), LEAN_NUM_THREADS="2")
        env["PATH"] = str(args.bin.resolve()) + os.pathsep + env.get("PATH", "")
        version = run([str(lean), "--version"], tmp, env)
        if "version 4.33.1," not in version:
            raise RuntimeError("Expected Lean 4.33.1: " + version)
        generated = render()  # Runs finite.py and compares finite.json.
        for name, body in generated.items():
            if (HERE / name).read_text(encoding="utf-8") != body:
                raise RuntimeError("Regeneration mismatch: " + name)
        for name in MODULES:
            source = (HERE / f"{name}.lean").read_text(encoding="utf-8")
            if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", source):
                raise RuntimeError("Forbidden proof keyword: " + name)
            (tmp / f"{name}.lean").write_text(source, encoding="utf-8")
            run([str(lean), "-j2", "--trust=0", "-R", ".", "-o",
                 f"{name}.olean", f"{name}.lean"], tmp, env)
            print("Built", name, flush=True)
        declarations = ["Factor404.exceptional"] + [
            f"Factor404.ordinary_{x}" for x in range(729)
            if x % 9 == 0 and (x + 9) % 27 != 0]
        declarations += ["Factor404.ordinaryCases_complete",
                         "Factor404.witnesses_complete", "Factor404.witnesses_valid"]
        declarations += ["Factor404.insertSorted_perm", "Factor404.insertionSort_perm",
                         "Factor404.insertSorted_pairwise", "Factor404.insertionSort_pairwise",
                         "Factor404.noFour_pairwise_sound", "Factor404.noThree_pairwise_sound",
                         "Factor404.noFour_count_sound", "Factor404.noThree_count_sound",
                         "Factor404.ordinaryValid_sortedCheck",
                         "Factor404.ordinaryMultiplicityOfValid"]
        declarations += [f"Factor404.ordinaryMultiplicity_{x}" for x in range(729)
                         if x % 9 == 0 and (x + 9) % 27 != 0]
        declarations += ["Factor404.exceptionalMultiplicity",
                         "Factor404.ordinaryMultiplicityAll"]
        (tmp / "Audit.lean").write_text(
            "import JetMultiplicity\n" + "".join(f"#print axioms {n}\n" for n in declarations),
            encoding="utf-8")
        audit = run([str(lean), "-j2", "--trust=0", "-R", ".", "Audit.lean"], tmp, env)
        records = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|"
                             r"does not depend on any axioms)$", audit, re.M)
        if [name for name, _ in records] != declarations:
            raise RuntimeError("Missing axiom audit records:\n" + audit)
        for name, dependencies in records:
            if dependencies and set(dependencies.split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
                raise RuntimeError("Unexpected axiom in " + name + ": " + dependencies)
        print("Axioms audited for", len(records), "theorems", flush=True)
        # LeanChecker.replayFromFresh replays imported and local constants.
        for name in ["JetMultiplicity"]:
            output = run([str(replay), "--verbose", "--fresh", name], tmp, env)
            if f"replaying {name} with --fresh" not in output:
                raise RuntimeError("Fresh replay absent for " + name + ": " + output)
            print("Fresh replay", name, flush=True)


if __name__ == "__main__":
    main()
