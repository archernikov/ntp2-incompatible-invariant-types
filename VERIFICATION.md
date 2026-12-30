# Verifying Theorem 1.1

The [comparison configuration](comparator.json) selects one theorem, `Simon.incompatible_invariant_types`. Both sides give it the type `Simon.MainResult`. The comparison checks the definitions used by that type as well.

## Reproduce the checks

Install the Lean toolchain specified by [lean-toolchain](lean-toolchain) and use the committed [manifest](lake-manifest.json). Python 3 is used to check the reports. With the Comparator sandbox available, run

```sh
lake exe cache get
scripts/verify.sh
```

The script builds both modules, prints the axioms of the theorem and 22 supporting declarations, checks the reports against the allowlist, and runs `lake comparator --paranoid`. New logs go to `.lake/verification/`. To build only the proof, use `lake build Solution`.

The independent [challenge](Challenge.lean) imports only Mathlib. Its one intentional `sorry` stands for the theorem to be proved. The [solution](Solution.lean) and the modules it imports contain no proof holes. Import only one side at a time because both declare the same names.

## Local results

| Check | Result |
| --- | --- |
| Toolchain | Lean 4.35.0 on Apple silicon, Mathlib [56a0058](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679) |
| [Axiom audit](verification/axioms.txt) | All 23 declarations use only `propext`, `Classical.choice` and `Quot.sound`. |
| [Comparator](verification/comparator.txt) | The declarations matched. Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default accepted the export. |
| [Local submission checks](verification/metadata.txt) | The metadata, toolchain, comparator configuration, module headers, file lengths, licence and pinned dependencies passed the selected checks. |

The local run used `scripts/verify.sh --inadvisably-no-sandbox` because Linux sandboxing is unavailable on this Mac. The warning is preserved in the log. Use this option only for code you trust. The results do not certify isolation or reproduce the registry’s separate checker environment.

The metadata checks used [PalomarSubmission at e6254ae](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8), the v0.4 JSON Schema and local checks of the source digest and dependency revisions. They cover a subset of the registry workflow.

## Submission settings

For a later [Palomar submission](https://palomar-registry.org/how-to-submit), use the public repository URL and full commit SHA. The project is at the repository root and the configuration is `comparator.json`. The metadata is in [formalization.yaml](formalization.yaml).
