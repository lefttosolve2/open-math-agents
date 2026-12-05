import OMAStatements.S_mo_401582
import Mathlib

namespace OMA.P_mo_401582

open OMA.S_mo_401582

theorem mom_eq (m : ℝ →₀ ℝ) (T : Finset ℝ) (hm : m.support ⊆ T) (j : ℕ) :
    moment m j = ∑ r ∈ T, m r * r ^ j := by
  rw [moment, Finsupp.sum_of_support_subset m hm _ (by simp)]

theorem odd_eq (m : ℝ →₀ ℝ) (T : Finset ℝ) (hm : m.support ⊆ T) (h : ℝ) (hh : h ≠ 0) (k : ℕ) :
    ∑ r ∈ T, m r * r ^ (2 * k + 1) = moment m (2 * k) - h * quadraticValue m h k := by
  rw [mom_eq m T hm, quadraticValue, Finsupp.sum_of_support_subset m hm _ (by simp),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  field_simp
  ring

end OMA.P_mo_401582

open OMA.S_mo_401582 OMA.P_mo_401582 in
theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by
  intro h d a b hh ha hb hyp
  classical
  have hcard0 : (a.support ∪ b.support).card ≤ 2 * d := by
    have := Finset.card_union_le a.support b.support
    omega
  set T := a.support ∪ b.support with hT
  have hTa : a.support ⊆ T := Finset.subset_union_left
  have hTb : b.support ⊆ T := Finset.subset_union_right
  have hcard : T.card ≤ 2 * d := hcard0
  have hmom : ∀ j < 2 * d, ∑ r ∈ T, (a r - b r) * r ^ j = 0 := by
    intro j hj
    have hsplit : ∑ r ∈ T, (a r - b r) * r ^ j =
        ∑ r ∈ T, a r * r ^ j - ∑ r ∈ T, b r * r ^ j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit]
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : k < d := by omega
      rw [← two_mul, ← mom_eq a T hTa, ← mom_eq b T hTb, (hyp k hk).1, sub_self]
    · have hk : k < d := by omega
      rw [odd_eq a T hTa h hh, odd_eq b T hTb h hh, (hyp k hk).1, (hyp k hk).2, sub_self]
  set n := T.card
  let t : Fin n → ℝ := fun i => (T.equivFin.symm i : ℝ)
  have tinj : Function.Injective t := fun i j hij =>
    T.equivFin.symm.injective (Subtype.ext hij)
  have hdet := (Matrix.det_vandermonde_ne_zero_iff).2 tinj
  let v : Fin n → ℝ := fun i => a (t i) - b (t i)
  have hv : Matrix.vecMul v (Matrix.vandermonde t) = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    have : ∑ i, v i * t i ^ (j : ℕ) = ∑ r ∈ T, (a r - b r) * r ^ (j : ℕ) := by
      rw [← Finset.sum_coe_sort T]
      exact Fintype.sum_equiv T.equivFin.symm _ _ (fun i => rfl)
    rw [this]
    exact hmom j (by omega)
  have hv0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  ext r
  by_cases hr : r ∈ T
  · have := congrFun hv0 (T.equivFin ⟨r, hr⟩)
    simp only [v, t, Equiv.symm_apply_apply, Pi.zero_apply] at this
    linarith
  · have h1 : a r = 0 := Finsupp.notMem_support_iff.1 fun h => hr (hTa h)
    have h2 : b r = 0 := Finsupp.notMem_support_iff.1 fun h => hr (hTb h)
    rw [h1, h2]
