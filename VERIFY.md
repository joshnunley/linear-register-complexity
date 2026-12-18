# How to check the result

Start with [Fastness](lean/Fastness.lean) for equality of actual minima and additivity. [RegisterFast](lean/RegisterFast.lean) specifies a permutation step, a linear step, and a nonidentity step. [RegModel](lean/RegModel.lean) specifies the separate subspace model. [Alphabet](lean/Alphabet.lean) defines fixed and dynamic auxiliary information. Compare the two sides of [alphabet_law](lean/AlphabetOptimum.lean) with [bestCount](lean/AlphabetUpper.lean). The [theorem index](metadata/results.json) gives the remaining entry points.

## Clean Lean verification

Install elan, Bash, Python 3.11 or later, Git and either `sha256sum` or `shasum`. The toolchain is Lean 4.33.1. The Lake manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run from the repository root.

```sh
lake exe cache get
bash scripts/verify.sh
```

If you already have a matching environment, set `LEAN_PATH` to its built Mathlib and dependency directories and run `bash scripts/verify.sh --env` under that toolchain. This is the path used for the recorded check. It avoids downloading a second Mathlib. There is no need to build unrelated Lean projects.

[verify.sh](scripts/verify.sh) first verifies the [source checksums](evidence/lean.sha256). The [driver](scripts/audit.py) computes the local import order, compiles each module to a new temporary directory, treats warnings as errors, and checks the dependency reports printed by the source. It rejects proof holes and several unsafe shortcuts. A text scan is a consistency check. The proof checker is Lean. To save a comparable log in a pinned environment, run `lake env python3 -B scripts/audit.py > audit.log`.

The local build checked 27 modules and 54 named dependency reports. The [saved log](evidence/lean.log) includes the version and all requested dependency reports. The permitted foundations are propositional extensionality, classical choice and quotient soundness. An axiom report does not by itself validate the interpretation of a definition, so read the statements linked above.

## Additional checks

The [runner](scripts/examples.py) needs only the Python standard library. [The transition checks](checks/check_linear_instructions.py) enumerate all binary two-register linear starts and linear targets on a finite test family of write schedules, without restricting the competitor to linear updates. They also enumerate three-register binary permutation programs through length four after merging repeats. [The message checks](checks/check_messages.py) replay every input of the examples and 180 small rectangular instances. Allow about a minute on a laptop.

```sh
python3 -B scripts/examples.py | diff -u evidence/examples.log -
shasum -a 256 -c evidence/artifacts.sha256
```

Use `sha256sum --check` on systems with GNU coreutils. The [artifact manifest](evidence/artifacts.sha256) covers the ancillary files and the proof manifest. These hashes detect changes to the snapshot. They are unsigned. Check the original files before rebuilding the PDF.

## Paper

The [Markdown](paper/paper.md) includes the references and methodology. The [typesetter](paper/render.py) uses [metadata](metadata/results.json), Pandoc 3, TeX Live with pdfLaTeX, Palatino and Helvetica, and the pinned Python packages. PDF bytes can differ with system fonts and tool versions.

```sh
python3 -m venv .venv
.venv/bin/pip install -r paper/requirements.txt
.venv/bin/python paper/render.py
```

The synthesis implementation and field-operation counts are separate from the Lean development. Peer review and priority assessment remain outstanding.
