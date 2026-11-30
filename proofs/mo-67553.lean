import OMAStatements.S_mo_67553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  refine ⟨fun R _ fx gx a b => by ring, ?_⟩
  intro n hn f g
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have e : ∑ i, (f i - (∑ j, f j) / n) * (g i - (∑ j, g j) / n) =
      ∑ i, f i * g i - (∑ j, f j) * (∑ j, g j) / n := by
    have h : ∀ i, (f i - (∑ j, f j) / n) * (g i - (∑ j, g j) / n) =
        f i * g i - f i * ((∑ j, g j) / n) - ((∑ j, f j) / n) * g i +
          ((∑ j, f j) / n) * ((∑ j, g j) / n) := fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [e]
  field_simp
