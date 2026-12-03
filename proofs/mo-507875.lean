import OMAStatements.S_mo_507875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507875.main := by
  intro n a b c d x y h hx hy
  unfold OMA.S_mo_507875.Harmonic
  have key : ∀ σ : Equiv.Perm (Fin n),
      ∏ i, (OMA.S_mo_507875.mob a b c d (x i) - OMA.S_mo_507875.mob a b c d (y (σ i)))
        = (∏ i, (x i - y (σ i))) / ((∏ i, (c * x i + d)) * ∏ i, (c * y i + d)) := by
    intro σ
    rw [← Equiv.prod_comp σ (fun i => c * y i + d), ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold OMA.S_mo_507875.mob
    have h1 := hx i
    have h2 := hy (σ i)
    rw [div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]
    linear_combination (x i - y (σ i)) * ((c * x i + d) * (c * y (σ i) + d)) * h
  simp only [key]
  rw [← Finset.sum_div, div_eq_zero_iff]
  have hP : (∏ i, (c * x i + d)) * ∏ i, (c * y i + d) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hx i)
      (Finset.prod_ne_zero_iff.mpr fun i _ => hy i)
  simp [hP]
