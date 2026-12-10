import OMAStatements.S_arxiv_1804_09945
import Mathlib


open OMA.S_arxiv_1804_09945 in
lemma OMA.P1804.hS {n : ℕ} (p μ : ℝ) (ξ : EuclideanSpace ℝ (Fin n × Fin n))
    (h : 0 ≤ μ + ‖ξ‖ ^ 2) :
    ‖strainMap p μ ξ‖ ^ 2 = (μ + ‖ξ‖ ^ 2) ^ ((p - 2) / 2) * ‖ξ‖ ^ 2 := by
  unfold strainMap
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h _), mul_pow,
    ← Real.rpow_natCast ((μ + ‖ξ‖ ^ 2) ^ ((p - 2) / 4)), ← Real.rpow_mul h]
  congr 2
  push_cast
  ring

open OMA.S_arxiv_1804_09945 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_09945.main := by
  intro p hp
  constructor
  · intro n ξ
    rw [OMA.P1804.hS p 0 ξ (by positivity), zero_add]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with h | h
    · rw [← h]
      simp
      exact (Real.zero_rpow (by linarith)).symm
    · rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_add h]
      congr 1
      push_cast
      ring
  · refine ⟨2 + 2 ^ (p / 2), by positivity, ?_⟩
    intro n μ hμ ξ
    have hA : 0 < μ + ‖ξ‖ ^ 2 := by positivity
    set A := μ + ‖ξ‖ ^ 2 with hAdef
    have hsplit : A ^ (p / 2) = A ^ ((p - 2) / 2) * A := by
      rw [← Real.rpow_add_one hA.ne']
      congr 1
      ring
    have he : (p - 2) / 2 = p / 2 - 1 := by ring
    rw [OMA.P1804.hS p μ ξ hA.le]
    have hB : 0 ≤ A ^ ((p - 2) / 2) := Real.rpow_nonneg hA.le _
    refine ⟨?_, ?_, ?_⟩
    · rw [hsplit]
      exact mul_le_mul_of_nonneg_left (by rw [hAdef]; linarith) hB
    · rw [hsplit, ← he, hAdef]
      ring
    · have hc0 : (0 : ℝ) ≤ 2 ^ (p / 2) := by positivity
      have hS0 : 0 ≤ A ^ ((p - 2) / 2) * ‖ξ‖ ^ 2 := by positivity
      have hm0 : 0 ≤ μ ^ (p / 2) := Real.rpow_nonneg hμ.le _
      rcases le_or_gt μ (‖ξ‖ ^ 2) with h | h
      · have : A ^ (p / 2) ≤ 2 * (A ^ ((p - 2) / 2) * ‖ξ‖ ^ 2) := by
          rw [hsplit]
          have : A ≤ 2 * ‖ξ‖ ^ 2 := by rw [hAdef]; linarith
          nlinarith
        nlinarith
      · have : A ^ (p / 2) ≤ (2 * μ) ^ (p / 2) :=
          Real.rpow_le_rpow hA.le (by rw [hAdef]; linarith) (by linarith)
        rw [Real.mul_rpow (by norm_num) hμ.le] at this
        nlinarith
