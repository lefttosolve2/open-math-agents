import OMAStatements.S_mo_401582

namespace OMA.P_mo_401582

open OMA.S_mo_401582 Polynomial
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_401582.main := by
  classical
  intro h d a b hh ha hb hmom
  have hmom_all : ∀ m < 2 * d, moment a m = moment b m := by
    intro m hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact (hmom k (by omega)).1
    · have hk : k < d := by omega
      have hquad_eq : ∀ mass : ℝ →₀ ℝ,
          quadraticValue mass h k = (moment mass (2 * k) - moment mass (2 * k + 1)) / h := by
        intro mass
        dsimp only [quadraticValue, moment, Finsupp.sum]
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_succ]
        field_simp [hh]
      have h1 := (hmom k hk).1
      have h2 := (hmom k hk).2
      rw [hquad_eq a, hquad_eq b, h1] at h2
      have h3 : moment a (2 * k) - moment a (2 * k + 1) = moment a (2 * k) - moment b (2 * k + 1) := by
        have := congrArg (· * h) h2
        simpa [div_mul_cancel₀ _ hh] using this
      linarith
  -- Let S = a.support ∪ b.support, card S ≤ 2 * d
  let S : Finset ℝ := a.support ∪ b.support
  have hS_card : S.card ≤ 2 * d :=
    (Finset.card_union_le a.support b.support).trans (by omega)
  have hsum_pow : ∀ m < 2 * d, ∑ r ∈ S, (a r - b r) * r ^ m = 0 := by
    intro m hm
    have ha_sum : moment a m = ∑ r ∈ S, a r * r ^ m := by
      dsimp only [moment, Finsupp.sum]
      refine Finset.sum_subset Finset.subset_union_left ?_
      intro r _ hr
      rw [Finsupp.notMem_support_iff.mp hr, zero_mul]
    have hb_sum : moment b m = ∑ r ∈ S, b r * r ^ m := by
      dsimp only [moment, Finsupp.sum]
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro r _ hr
      rw [Finsupp.notMem_support_iff.mp hr, zero_mul]
    have hdiff : ∑ r ∈ S, (a r - b r) * r ^ m = (∑ r ∈ S, a r * r ^ m) - ∑ r ∈ S, b r * r ^ m := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hdiff, ← ha_sum, ← hb_sum, hmom_all m hm, sub_self]
  have hsum_poly : ∀ P : ℝ[X], P.natDegree < 2 * d → ∑ r ∈ S, (a r - b r) * P.eval r = 0 := by
    intro P hP
    rw [P.as_sum_range_C_mul_X_pow]
    have hterm : ∀ r ∈ S, (a r - b r) *
        (∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * X ^ i).eval r =
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ((a r - b r) * r ^ i) := by
      intro r _
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.mul_sum, hsum_pow i (by rw [Finset.mem_range] at hi; omega), mul_zero]
  ext r₀
  by_cases hr₀ : r₀ ∈ S
  · let P : ℝ[X] := ∏ r ∈ S.erase r₀, (X - C r)
    have hP_deg : P.natDegree < 2 * d := by
      have hdeg_le : P.natDegree ≤ (S.erase r₀).card := by
        calc P.natDegree ≤ ∑ r ∈ S.erase r₀, (X - C r : ℝ[X]).natDegree :=
              natDegree_prod_le _ _
          _ = ∑ _r ∈ S.erase r₀, 1 := Finset.sum_congr rfl fun r _ => natDegree_X_sub_C r
          _ = (S.erase r₀).card := by simp
      have hcard_lt : (S.erase r₀).card < S.card := Finset.card_erase_lt_of_mem hr₀
      omega
    have hzero := hsum_poly P hP_deg
    rw [Finset.sum_eq_single r₀] at hzero
    · have hPr₀ : P.eval r₀ ≠ 0 := by
        dsimp only [P]
        rw [Polynomial.eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
        simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr (Finset.mem_erase.mp hr).1.symm
      have hab0 : a r₀ - b r₀ = 0 := (mul_eq_zero.mp hzero).resolve_right hPr₀
      linarith
    · intro r hr hne
      have hPr : P.eval r = 0 := by
        dsimp only [P]
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hr⟩) ?_
        simp
      rw [hPr, mul_zero]
    · intro h; exact (h hr₀).elim
  · have ha0 : a r₀ = 0 := Finsupp.notMem_support_iff.mp fun h => hr₀ (Finset.mem_union_left _ h)
    have hb0 : b r₀ = 0 := Finsupp.notMem_support_iff.mp fun h => hr₀ (Finset.mem_union_right _ h)
    rw [ha0, hb0]

end OMA.P_mo_401582

theorem OMA.solution : type_of% @OMA.S_mo_401582.main :=
  OMA.P_mo_401582.solution
