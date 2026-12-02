import OMAStatements.S_mo_466014
import Mathlib
open OMA.S_mo_466014 Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_466014.main := by
  constructor
  · rintro ⟨F,hF,e,he,h⟩
    let c : ℝ → ℝ × ℝ := fun t => (2*t^2,0)
    have hc : DifferentiableAt ℝ c 0 := by dsimp [c]; fun_prop
    have h0 : c 0 = 0 := by ext <;> norm_num [c]
    have hf : DifferentiableAt ℝ F (c 0) := h0.symm ▸ hF
    have hd := hf.comp 0 hc
    have heq : (F ∘ c) =ᶠ[𝓝 0] fun t => |t| / Real.sqrt 2 := by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) he] with t ht
      have ht' : |t| < e := by simpa [Real.dist_eq] using ht
      have hh := h |t| |t| (abs_nonneg _) ht' (abs_nonneg _) ht'
      have eqc : c t = chart |t| |t| := by
        ext <;> simp [c,chart,mul_assoc,abs_mul_abs_self,pow_two]
      change F (c t) = _
      rw [eqc,hh,← two_mul,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (abs_nonneg t)]
      by_cases hz : |t| = 0
      · simp [hz]
      · field_simp
    have hd' := hd.congr_of_eventuallyEq heq.symm
    have hmul := hd'.mul_const (Real.sqrt 2)
    have hn : Real.sqrt 2 ≠ 0 := by positivity
    simp [hn] at hmul
    exact not_differentiableAt_abs_zero hmul
  · refine ⟨Prod.fst, by fun_prop, ?_, ?_⟩
    · intro p hz
      have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
      have he := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) (hd.fderiv.symm.trans hz)
      norm_num at he
    · intro a b ha hb
      refine ⟨rfl, by simp [chart,mul_eq_zero], ?_⟩
      change 0 < 2*a*b ↔ _
      rw [mul_assoc,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2),mul_pos_iff]
      simp [not_lt_of_ge ha]
