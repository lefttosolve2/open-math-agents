import OMAStatements.S_mo_39466
import Mathlib

/-!
A solution `x` extends (with `(∏ x i)⁻¹` for the extra variable) to a common zero of all generators,
so the ideal is proper. Conversely a proper ideal lies in a maximal ideal, which is the ideal of a
point `y` (weak Nullstellensatz), and `y ∘ some` is a solution.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_39466.main := by
  intro n k a c torus s u
  constructor
  · rintro ⟨x, hs, heq, ht⟩ hI
    let y : Option (Fin n) → ℂ := fun o => o.elim (∏ i, x i)⁻¹ x
    have hle : OMA.S_mo_39466.systemIdeal a c torus s u ≤ RingHom.ker (eval y) := by
      refine Ideal.span_le.2 ?_
      rintro q ((⟨j, rfl⟩ | ⟨i, hi, rfl⟩) | hq)
      · show eval y (OMA.S_mo_39466.equation a c j) = 0
        simp only [OMA.S_mo_39466.equation, map_sum, map_mul, map_pow, eval_C, eval_X]
        exact heq j
      · show eval y (X (some i) - C (u i)) = 0
        rw [map_sub, eval_X, eval_C]
        exact sub_eq_zero.2 (hs i hi)
      · cases torus
        · simp at hq
        · rw [if_pos rfl, Set.mem_singleton_iff] at hq
          subst hq
          show eval y (X none * ∏ i, X (some i) - 1) = 0
          simp only [map_sub, map_mul, map_prod, eval_X, map_one]
          have hne : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ht rfl i
          exact sub_eq_zero.2 (inv_mul_cancel₀ hne)
    have h1 := hle (hI ▸ Submodule.mem_top : (1 : MvPolynomial (Option (Fin n)) ℂ) ∈ _)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · intro hI
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨y, hy⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
    have hz : ∀ q ∈ OMA.S_mo_39466.systemIdeal a c torus s u, eval y q = 0 := fun q hq =>
      (MvPolynomial.mem_vanishingIdeal_singleton_iff y q).1 (hy ▸ hIM hq)
    refine ⟨y ∘ some, fun i hi => ?_, fun j => ?_, fun ht i hi0 => ?_⟩
    · have h := hz (X (some i) - C (u i))
        (Ideal.subset_span (Set.mem_union_left _ (Set.mem_union_right _ ⟨i, hi, rfl⟩)))
      rw [map_sub, eval_X, eval_C] at h
      exact sub_eq_zero.1 h
    · have h := hz (OMA.S_mo_39466.equation a c j)
        (Ideal.subset_span (Set.mem_union_left _ (Set.mem_union_left _ ⟨j, rfl⟩)))
      simp only [OMA.S_mo_39466.equation, map_sum, map_mul, map_pow, eval_C, eval_X] at h
      exact h
    · subst ht
      have h := hz (X none * ∏ i, X (some i) - 1)
        (Ideal.subset_span (Set.mem_union_right _ (by rw [if_pos rfl]; exact Set.mem_singleton _)))
      simp only [map_sub, map_mul, map_prod, eval_X, map_one] at h
      have hp : ∏ i, y (some i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi0
      rw [hp, mul_zero, zero_sub] at h
      exact one_ne_zero (neg_eq_zero.1 h)
