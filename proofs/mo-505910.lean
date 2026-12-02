import OMAStatements.S_mo_505910
import Mathlib

open OMA.S_mo_505910 in
theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  have dx0 : MvPowerSeries.pderiv ℂ 0 x = 1 := MvPowerSeries.pderiv_X_self
  have dx1 : MvPowerSeries.pderiv ℂ 1 x = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
  have dy0 : MvPowerSeries.pderiv ℂ 0 y = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
  have dy1 : MvPowerSeries.pderiv ℂ 1 y = 1 := MvPowerSeries.pderiv_X_self
  have hm1 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
    simp only [minor, MvPowerSeries.pderiv_pow, dx0, dx1, dy0, dy1]
    push_cast
    ring
  have hm2 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
    simp only [minor, Derivation.leibniz, MvPowerSeries.pderiv_pow, dx0, dx1, dy0, dy1, smul_eq_mul]
    push_cast
    ring
  have hm3 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
    simp only [minor, Derivation.leibniz, MvPowerSeries.pderiv_pow, dx0, dx1, dy0, dy1, smul_eq_mul]
    push_cast
    ring
  have hJ2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
    unfold Jac
    congr 1
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp at hij
      simpa using hm1
    · rintro rfl
      exact ⟨0, 1, by decide, by simpa using hm1.symm⟩
  have hJ3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] = Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
    unfold Jac
    congr 1
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp at hij
      · left; simpa using hm1
      · right; left; simpa using hm2
      · right; right; simpa using hm3
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, 1, by decide, by simpa using hm1.symm⟩
      · exact ⟨0, 2, by decide, by simpa using hm2.symm⟩
      · exact ⟨1, 2, by decide, by simpa using hm3.symm⟩
  refine ⟨?_, hJ2, hJ3, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_mono
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      tauto
    · rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [hJ2, hJ3]
    refine lt_of_le_of_ne (Ideal.span_mono (by intro p hp; simp only [Set.mem_singleton_iff] at hp; simp [hp])) ?_
    intro heq
    have hmem : -2 * y ^ 3 ∈ Ideal.span ({4 * x * y} : Set R) := by
      rw [heq]
      exact Ideal.subset_span (by simp)
    have hle : Ideal.span ({4 * x * y} : Set R) ≤ Ideal.span {x} := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨4 * y, by ring⟩
    have hdvd := Ideal.mem_span_singleton.1 (hle hmem)
    rw [MvPowerSeries.X_dvd_iff] at hdvd
    have := hdvd (Finsupp.single 1 3) (by simp)
    rw [show (-2 : R) * y ^ 3 = MvPowerSeries.C (-2 : ℂ) * MvPowerSeries.X 1 ^ 3 by rw [map_neg, map_ofNat]] at this
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow] at this
    simp at this
