# Comparator Verification Setup (`RohrlichLang`)

This directory provides the `lake comparator` challenge interface (`Challenge.lean`,
`comparator.json`, `lakefile.toml`) checking all 24 mapped theorems of `RohrlichLang.Statements`
against the frozen definitions in `RohrlichLang.Defs.Core` with permitted axioms restricted
strictly to `propext`, `Classical.choice`, and `Quot.sound`.
