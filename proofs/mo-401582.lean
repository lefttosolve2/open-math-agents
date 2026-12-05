import OMAStatements.S_mo_401582

open OMA.S_mo_401582

namespace OMA.P_mo_401582

open Polynomial

lemma vanish (s : Finset ℝ) (c : ℝ → ℝ) (N : ℕ) (hN : s.card ≤ N)
    (h : ∀ j < N, ∑ r ∈ s, c r * r ^ j = 0) : ∀ r ∈ s, c r = 0 := by
  classical
  intro r0 hr0
  set P : ℝ[X] := ∏ t ∈ s.erase r0, (X - C t) with hP
  have hdeg : P.natDegree = s.card - 1 := by
    rw [hP, natDegree_finset_prod_X_sub_C_eq_card, Finset.card_erase_of_mem hr0]
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨r0, hr0⟩
  have hsum : ∑ r ∈ s, c r * P.eval r = 0 := by
    have hexp : ∀ r, c r * P.eval r =
        ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (c r * r ^ j) := by
      intro r
      rw [eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [hdeg] at hj'
    rw [← Finset.mul_sum, h j (by omega), mul_zero]
  rw [Finset.sum_eq_single r0] at hsum
  · have hne : P.eval r0 ≠ 0 := by
      rw [hP, eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun t ht => ?_
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.2 (Finset.ne_of_mem_erase ht).symm
    exact (mul_eq_zero.1 hsum).resolve_right hne
  · intro r hr hne
    have h0 : P.eval r = 0 := by
      rw [hP, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hr⟩) (by simp)
    rw [h0, mul_zero]
  · intro h'
    exact absurd hr0 h'

end OMA.P_mo_401582

theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by
  intro h d a b hh ha hb hmom
  classical
  set s := a.support ∪ b.support with hs
  have hcard : s.card ≤ 2 * d := (Finset.card_union_le _ _).trans (by omega)
  have ma : ∀ k, moment a k = ∑ r ∈ s, a r * r ^ k := fun k => by
    unfold moment
    exact Finsupp.sum_of_support_subset a Finset.subset_union_left _ (by simp)
  have mb : ∀ k, moment b k = ∑ r ∈ s, b r * r ^ k := fun k => by
    unfold moment
    exact Finsupp.sum_of_support_subset b Finset.subset_union_right _ (by simp)
  have qa : ∀ k, quadraticValue a h k = (moment a (2 * k) - moment a (2 * k + 1)) / h := by
    intro k
    rw [ma, ma]
    unfold quadraticValue
    rw [Finsupp.sum_of_support_subset a Finset.subset_union_left _ (by simp),
      ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by ring
  have qb : ∀ k, quadraticValue b h k = (moment b (2 * k) - moment b (2 * k + 1)) / h := by
    intro k
    rw [mb, mb]
    unfold quadraticValue
    rw [Finsupp.sum_of_support_subset b Finset.subset_union_right _ (by simp),
      ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by ring
  have key : ∀ j < 2 * d, ∑ r ∈ s, (a r - b r) * r ^ j = 0 := by
    intro j hj
    have hsplit : ∑ r ∈ s, (a r - b r) * r ^ j = moment a j - moment b j := by
      rw [ma, mb, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [(hmom k (by omega)).1, sub_self]
    · obtain ⟨h1, h2⟩ := hmom k (by omega)
      rw [qa, qb, h1] at h2
      have h3 := (div_left_inj' hh).1 h2
      linarith
  have hv := OMA.P_mo_401582.vanish s (fun r => a r - b r) (2 * d) hcard key
  ext r
  by_cases hr : r ∈ s
  · exact sub_eq_zero.1 (hv r hr)
  · rw [hs, Finset.mem_union, not_or] at hr
    rw [Finsupp.notMem_support_iff.1 hr.1, Finsupp.notMem_support_iff.1 hr.2]
