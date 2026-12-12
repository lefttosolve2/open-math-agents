import OMAStatements.S_mo_300231
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Filter Set OMA.S_mo_300231
open scoped RealInnerProductSpace Topology

private noncomputable def wave (x : ℝ) := x * Real.cos (x⁻¹ * Real.pi)

private theorem contWave : Continuous wave := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have hc : Tendsto (fun y : ℝ => |y|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    change Tendsto wave (𝓝 0) (𝓝 (wave 0))
    rw [show wave 0 = 0 by simp [wave]]
    apply squeeze_zero_norm _ hc
    intro y
    rw [Real.norm_eq_abs, wave, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg y) (Real.abs_cos_le_one _)
  · unfold wave
    exact continuousAt_id.mul (Real.continuous_cos.continuousAt.comp
      ((continuousAt_id.inv₀ hx).mul (continuousAt_const (y := Real.pi))))

theorem OMA.solution : type_of% @OMA.S_mo_300231.main := by
  intro H _ _ e he
  let F : H → ℝ := fun x => wave ⟪x,e⟫
  let t : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  let a : ℕ → ℝ := fun n => (-1:ℝ)^n
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have val (n : ℕ) : F (t n • e) = -(t n * a n) := by
    unfold F wave
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hr : (t n)⁻¹ = ((n+1 : ℕ):ℝ) := by simp [t]
    rw [hr, Real.cos_nat_mul_pi, pow_succ]
    unfold a
    ring
  refine ⟨F,t,fun n => -a n,contWave.comp (continuous_id.inner continuous_const),
    by simp [F,wave],?_,?_,?_⟩
  · intro m n h
    exact one_div_lt_one_div_of_lt (by positivity : 0 < (m:ℝ)+1)
      (by exact_mod_cast Nat.succ_lt_succ h)
  · intro n
    exact ⟨⟨ht n, div_le_self (by norm_num : (0:ℝ) ≤ 1)
      (by simp : (1:ℝ) ≤ (n:ℝ)+1)⟩,by simp [a, abs_pow]⟩
  · apply tendsto_atTop_mono _ Real.tendsto_sum_range_one_div_nat_succ_atTop
    intro N
    apply Finset.sum_le_sum
    intro n _
    rw [val, val]
    have hs : a (n+1) = -a n := by simp [a, pow_succ]
    have ha : a n ^ 2 = 1 := by rw [← sq_abs]; simp [a,abs_pow]
    change t n ≤ _
    rw [hs]
    calc
      t n ≤ t n + t (n+1) := le_add_of_nonneg_right (ht _).le
      _ = (a n)^2 * (t n + t (n+1)) := by rw [ha, one_mul]
      _ = _ := by ring
