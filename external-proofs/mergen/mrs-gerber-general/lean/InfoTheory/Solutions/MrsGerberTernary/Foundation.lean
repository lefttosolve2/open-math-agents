import InfoTheory.Problems.MrsGerberGeneral
import InfoTheory.Known.Entropy
import Mathlib.Topology.Order.IntermediateValue

open scoped BigOperators

namespace InfoTheory.Solutions.MrsGerberGeneral

noncomputable section

def maxEntropy : ℝ := log2 3

def noiseEntropy : ℝ := maxEntropy - 1 / 3

def weight : ℝ := 1 / 1000000

def contraction : ℝ := (1003 / 997) / 4

def deficit (P : ProbDist (Fin 3)) : ℝ :=
  ∑ i, P.pmf i * Real.log (3 * P.pmf i)

theorem logTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem logTwoLtOne : Real.log 2 < 1 := by
  linarith [Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)]

theorem maxEntropy_ge_one : 1 ≤ maxEntropy := by
  have h := Real.log_le_log (x := (2 : ℝ)) (y := 3) (by norm_num) (by norm_num)
  simpa [maxEntropy, log2, le_div_iff₀ logTwoPos] using h

theorem deficit_eq (P : ProbDist (Fin 3)) :
    deficit P = (maxEntropy - shannonEntropy P) * Real.log 2 := by
  have hlog (x : ℝ) (hx : 0 ≤ x) :
      x * Real.log (3 * x) = x * Real.log 3 - Real.negMulLog x := by
    rcases hx.eq_or_lt with hzero | hpos
    · simp [← hzero, Real.negMulLog]
    · rw [Real.log_mul (by norm_num) hpos.ne', Real.negMulLog]
      ring
  unfold deficit
  simp_rw [hlog _ (P.nonneg _)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul,
    Known.shannonEntropy_eq_sum_negMulLog, maxEntropy, log2]
  field_simp [logTwoPos.ne']

/-- A line from the uniform law to the law concentrated at zero. -/
def ray (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ProbDist (Fin 3) where
  pmf i := if i = 0 then (1 + 2 * t) / 3 else (1 - t) / 3
  nonneg i := by
    split_ifs <;> linarith [ht.1, ht.2]
  sum_one := by
    rw [Fin.sum_univ_three]
    norm_num
    ring

def witness : ProbDist (Fin 3) := ray (1 / 2) ⟨by norm_num, by norm_num⟩

@[simp] theorem witness_pmf_zero : witness.pmf 0 = 2 / 3 := by norm_num [witness, ray]
@[simp] theorem witness_pmf_one : witness.pmf 1 = 1 / 6 := by norm_num [witness, ray]
@[simp] theorem witness_pmf_two : witness.pmf 2 = 1 / 6 := by norm_num [witness, ray]

private def rayEntropy (t : ℝ) : ℝ :=
  (Real.negMulLog ((1 + 2 * t) / 3) + 2 * Real.negMulLog ((1 - t) / 3)) / Real.log 2

private theorem rayEntropy_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shannonEntropy (ray t ht) = rayEntropy t := by
  rw [Known.shannonEntropy_eq_sum_negMulLog, Fin.sum_univ_three]
  norm_num [ray, rayEntropy]
  ring

theorem witness_entropy : shannonEntropy witness = noiseEntropy := by
  have hd := deficit_eq witness
  rw [deficit, Fin.sum_univ_three, witness_pmf_zero, witness_pmf_one, witness_pmf_two] at hd
  have h₀ : (3 : ℝ) * (2 / 3) = 2 := by norm_num
  have h₁ : (3 : ℝ) * (1 / 6) = 2⁻¹ := by norm_num
  rw [h₀, h₁, Real.log_inv] at hd
  apply (mul_right_cancel₀ logTwoPos.ne' : _)
  unfold noiseEntropy
  linear_combination hd

def uniformLaw : ProbDist (Fin 3) := ProbDist.uniform

@[simp] theorem uniformLaw_entropy : shannonEntropy uniformLaw = maxEntropy := by
  simpa [uniformLaw, maxEntropy] using Known.shannonEntropy_uniform (α := Fin 3)

/-- Every entropy between zero and the maximum is attained on the ray. -/
theorem entropy_attained (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) maxEntropy) :
    ∃ P : ProbDist (Fin 3), shannonEntropy P = u := by
  have hc : Continuous rayEntropy := by
    unfold rayEntropy
    fun_prop
  have h₀ : rayEntropy 0 = maxEntropy := by
    unfold rayEntropy maxEntropy log2 Real.negMulLog
    rw [show ((1 + 2 * 0) / 3 : ℝ) = 3⁻¹ by norm_num,
      show ((1 - 0) / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv]
    ring
  have h₁ : rayEntropy 1 = 0 := by norm_num [rayEntropy, Real.negMulLog]
  have hu' : u ∈ Set.Icc (rayEntropy 1) (rayEntropy 0) := by simpa [h₀, h₁] using hu
  obtain ⟨t, ht, htu⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn hu'
  exact ⟨ray t ht, (rayEntropy_eq t ht).trans htu⟩

end

end InfoTheory.Solutions.MrsGerberGeneral
