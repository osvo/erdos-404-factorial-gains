"""Regenerate Lean jet certificates from ../finite.py and check ../finite.json."""

import argparse
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent


def source_data():
    run = subprocess.run([sys.executable, "-B", str(SOURCE / "finite.py")],
                         capture_output=True, text=True, check=True)
    computed = json.loads(run.stdout)
    stored = json.loads((SOURCE / "finite.json").read_text(encoding="utf-8"))
    if computed != stored:
        raise RuntimeError("finite.py and finite.json disagree")
    spec = importlib.util.spec_from_file_location("factor404_finite", SOURCE / "finite.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return computed, mod


def render():
    data, finite = source_data()
    cases = [x for x in range(729) if x % 9 == 0 and (x + 9) % 27]
    assert len(cases) == data["ordinary_cases"] == 54
    outputs = {}
    for batch in range(18):
        lines = ["import JetDefs", "", "namespace Factor404", "",
                 "set_option maxRecDepth 10000", ""]
        for x in cases[3*batch:3*(batch+1)]:
            _, w, d = finite.evaluate(x)
            assert w % 81 == 0 and w // 81 % 3
            e = d * pow(w // 81, -1, 81) % 81
            lines.append(f"theorem ordinary_{x} : ordinaryValid {x} {e} = true := by decide")
        lines.extend(["", "end Factor404", ""])
        outputs[f"JetOrd{batch:02}.lean"] = "\n".join(lines)
    outputs["JetExceptional.lean"] = ("import JetDefs\n\nnamespace Factor404\n\n"
        "set_option maxRecDepth 10000\n\n"
        "theorem exceptional : exceptionalSortedCheck = true := by decide\n\n"
        "end Factor404\n")
    xs = ", ".join(map(str, cases))
    lines = [*(f"import JetOrd{b:02}" for b in range(18)),
             "import JetExceptional", "", "namespace Factor404", "",
             "set_option maxRecDepth 10000", "",
             "def ordinaryCases : List Nat :=",
             "  (List.range 729).filter (fun x => x % 9 == 0 && (x + 9) % 27 != 0)",
             "", "theorem ordinaryCases_complete :",
             f"    ordinaryCases = [{xs}] := by decide", "",
             "-- The theorem list contains one checked witness for every ordinary case.",
             "def witnesses : List (Nat × Nat) := ["]
    pairs = []
    for x in cases:
        _, w, d = finite.evaluate(x)
        e = d * pow(w // 81, -1, 81) % 81
        pairs.append(f"  ({x}, {e})")
    lines.append(",\n".join(pairs) + "]")
    lines += ["", "theorem witnesses_complete : witnesses.map Prod.fst = ordinaryCases := by decide",
              "", "theorem witnesses_valid :",
              "    witnesses.all (fun xe => ordinaryValid xe.1 xe.2) = true := by",
              "  simp [witnesses, " + ", ".join(f"ordinary_{x}" for x in cases) + "]",
              "", "end Factor404", ""]
    outputs["JetCover.lean"] = "\n".join(lines)
    lines = ["import JetCover", "import JetCount", "", "namespace Factor404", ""]
    for x in cases:
        _, w, d = finite.evaluate(x)
        e = d * pow(w // 81, -1, 81) % 81
        lines += [f"theorem ordinaryMultiplicity_{x} (key : Nat) :",
                  f"    ((List.range 512).map (ordinaryKey {x} {e})).count key ≤ 3 := by",
                  f"  exact ordinaryMultiplicityOfValid {x} {e} ordinary_{x} key", ""]
    lines += ["theorem exceptionalMultiplicity (key : Nat) :",
              "    ((List.range 512).map exceptionalKey).count key ≤ 2 := by",
              "  exact noThree_count_sound _ exceptional key", "",
              "theorem ordinaryMultiplicityAll (x : Nat) (hx : x < 729)",
              "    (h9 : x % 9 = 0) (h27 : (x + 9) % 27 ≠ 0) :",
              "    ∃ e, ordinaryValid x e = true ∧ ∀ key : Nat,",
              "      ((List.range 512).map (ordinaryKey x e)).count key ≤ 3 := by",
              "  have hxcase : x ∈ ordinaryCases := by",
              "    simp [ordinaryCases, hx, h9, h27]",
              "  have hxmap : x ∈ witnesses.map Prod.fst := by",
              "    rw [witnesses_complete]",
              "    exact hxcase",
              "  obtain ⟨⟨y, e⟩, hmem, hy⟩ := List.mem_map.mp hxmap",
              "  change y = x at hy",
              "  subst y",
              "  have hvalid : ordinaryValid x e = true := by",
              "    exact (List.all_eq_true.mp witnesses_valid) (x, e) hmem",
              "  exact ⟨e, hvalid, fun key => ordinaryMultiplicityOfValid x e hvalid key⟩", "",
              "end Factor404", ""]
    outputs["JetMultiplicity.lean"] = "\n".join(lines)
    return outputs


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=HERE)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for name, body in render().items():
        (args.output / name).write_text(body, encoding="utf-8")
    print("finite.py agrees with finite.json; generated 54 ordinary and one exceptional theorem")


if __name__ == "__main__":
    main()
