import OMAStatements.S_mo_87914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  have hge : g ^ 2 ≤ f := by rw [hf]; nlinarith [sq_nonneg h]
  have hnonneg : 0 ≤ f - g ^ 2 := by linarith
  refine ⟨by rw [hf]; nlinarith [sq_nonneg g, sq_nonneg h], hge, ?_⟩
  have hsq : (Real.sqrt (f - g ^ 2)) ^ 2 = h ^ 2 := by
    rw [Real.sq_sqrt hnonneg]
    rw [hf]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e
  · exact Or.inl e.symm
  · exact Or.inr (by linarith)
