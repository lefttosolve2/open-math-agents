import OMAStatements.S_mo_228478
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]; norm_num
  have hrd : round (1 / 2 : ℝ) = 1 := by
    rw [round_eq, Int.floor_eq_iff]; norm_num
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt h2
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hn1 : OMA.S_mo_228478.nrm ((1 : ℝ), (0 : ℝ)) ≤ 1 := by
    unfold OMA.S_mo_228478.nrm OMA.S_mo_228478.dot
    rw [Real.sqrt_le_iff]
    norm_num
  have hn2 : OMA.S_mo_228478.nrm ((1 / 2 : ℝ), (3 / 4 : ℝ)) ≤ 1 := by
    unfold OMA.S_mo_228478.nrm OMA.S_mo_228478.dot
    rw [Real.sqrt_le_iff]
    norm_num
  have hmax : max (OMA.S_mo_228478.nrm ((1 : ℝ), (0 : ℝ)))
      (OMA.S_mo_228478.nrm ((1 / 2 : ℝ), (3 / 4 : ℝ))) ≤ 1 := max_le hn1 hn2
  have hkey : 1 / 2 * Real.sqrt 2 < Real.sqrt (45 / 64) := by
    rw [Real.lt_sqrt (by positivity)]
    nlinarith
  have hlhs : 1 / 2 * Real.sqrt 2 * max (OMA.S_mo_228478.nrm ((1 : ℝ), (0 : ℝ)))
      (OMA.S_mo_228478.nrm ((1 / 2 : ℝ), (3 / 4 : ℝ))) < Real.sqrt (45 / 64) := by
    have h3 : 1 / 2 * Real.sqrt 2 * max (OMA.S_mo_228478.nrm ((1 : ℝ), (0 : ℝ)))
        (OMA.S_mo_228478.nrm ((1 / 2 : ℝ), (3 / 4 : ℝ))) ≤ 1 / 2 * Real.sqrt 2 * 1 :=
      mul_le_mul_of_nonneg_left hmax (by positivity)
    linarith
  refine ⟨((1 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (3 / 4 : ℝ)), ((3 / 4 : ℝ), (3 / 8 : ℝ)),
    1 / 2, 1 / 2, ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_228478.LLLReduced OMA.S_mo_228478.dot
    refine ⟨?_, ?_, ?_⟩
    · norm_num
    · norm_num [abs_le]
    · norm_num
  · ext <;> norm_num
  · have hv : OMA.S_mo_228478.nrm (((⌊(1 / 2 : ℝ)⌋ : ℤ) : ℝ) • ((1 : ℝ), (0 : ℝ)) +
        ((⌊(1 / 2 : ℝ)⌋ : ℤ) : ℝ) • ((1 / 2 : ℝ), (3 / 4 : ℝ)) - ((3 / 4 : ℝ), (3 / 8 : ℝ)))
        = Real.sqrt (45 / 64) := by
      rw [hfl]
      unfold OMA.S_mo_228478.nrm OMA.S_mo_228478.dot
      congr 1
      norm_num
    rw [hv]
    exact hlhs
  · have hv : OMA.S_mo_228478.nrm (((round (1 / 2 : ℝ) : ℤ) : ℝ) • ((1 : ℝ), (0 : ℝ)) +
        ((round (1 / 2 : ℝ) : ℤ) : ℝ) • ((1 / 2 : ℝ), (3 / 4 : ℝ)) - ((3 / 4 : ℝ), (3 / 8 : ℝ)))
        = Real.sqrt (45 / 64) := by
      rw [hrd]
      unfold OMA.S_mo_228478.nrm OMA.S_mo_228478.dot
      congr 1
      norm_num
    rw [hv]
    exact hlhs
