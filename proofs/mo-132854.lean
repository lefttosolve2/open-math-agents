import OMAStatements.S_mo_132854
import Mathlib

/-!
# Proof for MO 132854: Pointwise positivity and invariance of product Kähler forms

For two linear maps `J`, `K` and `J`/`K`-positive, `J`/`K`-invariant bilinear forms `ω`, `η`,
the direct sum `ω ⊕ η` is positive on nonzero `(e, f)` and invariant under `J ⊕ K`.
-/

/-- Proof of `OMA.S_mo_132854.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hωpos hηpos hωinv hηinv
  refine ⟨?_, ?_⟩
  · intro e f hef
    rcases hef with he | hf
    · have h1 : 0 < ω e (J e) := hωpos e he
      have h2 : 0 ≤ η f (K f) := by
        by_cases hfz : f = 0
        · subst hfz; simp
        · exact le_of_lt (hηpos f hfz)
      linarith
    · have h2 : 0 < η f (K f) := hηpos f hf
      have h1 : 0 ≤ ω e (J e) := by
        by_cases hez : e = 0
        · subst hez; simp
        · exact le_of_lt (hωpos e hez)
      linarith
  · intro e₁ e₂ f₁ f₂
    rw [hωinv e₁ e₂, hηinv f₁ f₂]
