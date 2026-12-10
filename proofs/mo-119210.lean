import OMAStatements.S_mo_119210
import Mathlib

open OMA.S_mo_119210 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_119210.main := by
  intro n hn s z hz hns
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hw : (z - (n : ℂ) * s) / (n : ℂ) = 0 := by rw [hns]; simp
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ x : ℝ, 2 ≤ x → logarithmicIntegralDifference ((z - (n : ℂ) * s) / (n : ℂ)) x
      = (Real.log (Real.log x / Real.log 2) : ℂ) := by
    intro x hx
    have lx : 0 < Real.log x := Real.log_pos (by linarith)
    unfold logarithmicIntegralDifference
    rw [hw]
    have : ∀ u : ℝ, Complex.exp (0 * (u : ℂ)) / (u : ℂ) = ((u⁻¹ : ℝ) : ℂ) := by
      intro u; simp
    simp_rw [this]
    rw [intervalIntegral.integral_ofReal, integral_inv_of_pos l2 lx]
  have hk : ∀ x : ℝ, 2 ≤ x → signedSummand n s z x = summandSign z * (Real.log (Real.log x / Real.log 2) : ℂ) := by
    intro x hx
    unfold signedSummand
    rw [key x hx]
  refine ⟨hk, ?_⟩
  have ht : Tendsto (fun x : ℝ => Real.log (Real.log x / Real.log 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.atTop_div_const l2)
  by_cases h1 : z = 1
  · have : (if z = 1 then atTop else atBot : Filter ℝ) = atTop := by simp [h1]
    rw [this]
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    rw [hk x hx]
    simp [summandSign, h1]
  · have : (if z = 1 then atTop else atBot : Filter ℝ) = atBot := by simp [h1]
    rw [this]
    have := tendsto_neg_atTop_atBot.comp ht
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    rw [hk x hx]
    simp [summandSign, h1]
