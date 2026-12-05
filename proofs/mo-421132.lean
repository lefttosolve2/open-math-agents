import OMAStatements.S_mo_421132

/-!
# Proof for MO 421132

Applies Mathlib's Hahn-Banach extension theorem (`Real.exists_extension_norm_eq`)
for continuous linear functionals on a real normed space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421132.main := by
  intro E _ _ p f
  exact exists_extension_norm_eq p f
