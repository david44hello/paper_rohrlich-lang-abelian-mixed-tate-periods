# RohrlichLang — Lean 4.35.0 Formalization

Local Lean 4.35.0 assessment of:
*The Rohrlich--Lang Conjecture Holds; Abelian and Mixed Tate Periods Are Disjoint*.

## Layout
- `RohrlichLang/Defs/Core.lean`: Frozen mathematical definitions.
- `RohrlichLang/Paper/Statements.lean`: Frozen 24 mapped statements (`FROZEN_STATEMENTS_SHA256SUMS`).
- `RohrlichLang/Proofs/{Goursat,Disjointness,Kubert,CyclicCurves,SaturationIdeal,Examples}.lean`: Zero-`sorry` proof modules.
- `CLAIM_MAP.tsv`: Paper-to-Lean claim map (24 mapped + 4 unformalized rows).
- `AUDIT.md`: Generated kernel axiom audit (strictly `propext`, `Classical.choice`, `Quot.sound`).
- `scripts/{check.sh,audit.py,kernel_replay.sh}`: Build, hygiene scan, axiom audit, and multi-checker replay.

## Reproduce
```bash
bash scripts/check.sh
```
