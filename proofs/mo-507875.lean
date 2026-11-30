import OMAStatements.S_mo_507875
import Mathlib

open OMA.S_mo_507875

theorem OMA.mo507875_diff (a b c d u v : ℂ) (h : a * d - b * c = 1) (hu : c * u + d ≠ 0)
    (hv : c * v + d ≠ 0) :
    mob a b c d u - mob a b c d v = (u - v) / ((c * u + d) * (c * v + d)) := by
  unfold mob
  rw [div_sub_div _ _ hu hv]
  congr 1
  linear_combination (u - v) * h

theorem OMA.solution : type_of% @OMA.S_mo_507875.main := by
  intro n a b c d x y h hx hy
  unfold Harmonic
  have hPx : (∏ i, (c * x i + d)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
  have hPy : (∏ i, (c * y i + d)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
  have key : ∀ σ : Equiv.Perm (Fin n),
      ∏ i, (mob a b c d (x i) - mob a b c d (y (σ i)))
        = (∏ i, (x i - y (σ i))) / ((∏ i, (c * x i + d)) * (∏ i, (c * y i + d))) := by
    intro σ
    have e1 : ∀ i, mob a b c d (x i) - mob a b c d (y (σ i))
        = (x i - y (σ i)) / ((c * x i + d) * (c * y (σ i) + d)) :=
      fun i => OMA.mo507875_diff a b c d _ _ h (hx i) (hy (σ i))
    simp_rw [e1]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    congr 2
    exact Equiv.prod_comp σ (fun j => c * y j + d)
  simp_rw [key]
  rw [← Finset.sum_div]
  rw [div_eq_zero_iff]
  constructor
  · intro h'
    rcases h' with h' | h'
    · exact h'
    · exact absurd h' (mul_ne_zero hPx hPy)
  · intro h'
    exact Or.inl h'
