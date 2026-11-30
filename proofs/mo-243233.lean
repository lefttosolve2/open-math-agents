import OMAStatements.S_mo_243233
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

-- Problem: u = 1 - e^{-1+|x|} solves -inf_{|b|≤1} b u' + u - 1 = 0 (MathOverflow 243233)
-- Credit: @yhay81
-- F(r, p) = |p| + r - 1. Away from 0, u is differentiable with |u'| = e^{-1+|x|} = 1 - u, and a
-- test function touching u has φ' = u'. At 0, u = min(1 - e^{-1+y}, 1 - e^{-1-y}) has a concave
-- kink: one-sided slopes show touching from above forces |φ'(0)| ≤ e^{-1}, and from below is
-- impossible.

namespace OMA.P243233

open OMA.S_mo_243233 Filter Topology

theorem sInf_eq (p : ℝ) : sInf ((fun b => b * p) '' Set.Icc (-1) 1) = -|p| := by
  apply IsLeast.csInf_eq
  constructor
  · rcases le_total 0 p with h | h
    · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by simp [abs_of_nonneg h]⟩
    · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp [abs_of_nonpos h]⟩
  · rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
    have : |b * p| ≤ |p| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨hb1, hb2⟩)
    show -|p| ≤ b * p
    linarith [neg_abs_le (b * p)]

theorem F_eq (r p : ℝ) : F r p = |p| + r - 1 := by
  unfold F; rw [sInf_eq]; ring

theorem right_gt {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 < g t := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (lt_mem_nhds hd), self_mem_nhdsWithin]
    with t ht htp
  simp only [zero_add, smul_eq_mul] at ht
  have htp' : (0 : ℝ) < t := htp
  have e : g t - g 0 = t * (t⁻¹ * (g t - g 0)) := by field_simp
  have : 0 < g t - g 0 := by rw [e]; exact mul_pos htp' ht
  linarith

theorem right_lt {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < g 0 := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (gt_mem_nhds hd), self_mem_nhdsWithin]
    with t ht htp
  simp only [zero_add, smul_eq_mul] at ht
  have htp' : (0 : ℝ) < t := htp
  have e : g t - g 0 = t * (t⁻¹ * (g t - g 0)) := by field_simp
  have : g t - g 0 < 0 := by rw [e]; exact mul_neg_of_pos_of_neg htp' ht
  linarith

theorem left_gt {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d 0) (hd : d < 0) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), g 0 < g t := by
  filter_upwards [h.tendsto_slope_zero_left.eventually (gt_mem_nhds hd), self_mem_nhdsWithin]
    with t ht htp
  simp only [zero_add, smul_eq_mul] at ht
  have htp' : t < (0 : ℝ) := htp
  have htne : t ≠ 0 := htp'.ne
  have e : g t - g 0 = t * (t⁻¹ * (g t - g 0)) := by field_simp
  have : 0 < g t - g 0 := by rw [e]; exact mul_pos_of_neg_of_neg htp' ht
  linarith

theorem left_lt {g : ℝ → ℝ} {d : ℝ} (h : HasDerivAt g d 0) (hd : 0 < d) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), g t < g 0 := by
  filter_upwards [h.tendsto_slope_zero_left.eventually (lt_mem_nhds hd), self_mem_nhdsWithin]
    with t ht htp
  simp only [zero_add, smul_eq_mul] at ht
  have htp' : t < (0 : ℝ) := htp
  have htne : t ≠ 0 := htp'.ne
  have e : g t - g 0 = t * (t⁻¹ * (g t - g 0)) := by field_simp
  have : g t - g 0 < 0 := by rw [e]; exact mul_neg_of_neg_of_pos htp' ht
  linarith

theorem u_deriv (x : ℝ) (hx : x ≠ 0) : ∃ d, HasDerivAt u d x ∧ |d| = Real.exp (-1 + |x|) := by
  rcases hx.lt_or_gt with hx | hx
  · have h := (((hasDerivAt_abs_neg hx).const_add (-1)).exp).const_sub 1
    refine ⟨_, h, ?_⟩
    rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]; simp
  · have h := (((hasDerivAt_abs_pos hx).const_add (-1)).exp).const_sub 1
    refine ⟨_, h, ?_⟩
    rw [abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]; simp

theorem off_zero (x : ℝ) (hx : x ≠ 0) (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ x)
    (hext : IsLocalExtr (fun y => u y - φ y) x) : F (u x) (deriv φ x) = 0 := by
  obtain ⟨d, hd, hdabs⟩ := u_deriv x hx
  have h0 := hext.hasDerivAt_eq_zero (hd.sub hφ.hasDerivAt)
  have : deriv φ x = d := by linarith
  rw [F_eq, this, hdabs]; unfold u; ring

/-- `1 - e^{-1+y}`. -/
noncomputable def vp (y : ℝ) : ℝ := 1 - Real.exp (-1 + y)

/-- `1 - e^{-1-y}`. -/
noncomputable def vm (y : ℝ) : ℝ := 1 - Real.exp (-1 + -y)

theorem vp_deriv : HasDerivAt vp (-Real.exp (-1)) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_add (-1)).exp).const_sub 1
  simp only [id, add_zero, mul_one] at h
  exact h

theorem vm_deriv : HasDerivAt vm (Real.exp (-1)) 0 := by
  have h := (((hasDerivAt_neg (0 : ℝ)).const_add (-1)).exp).const_sub 1
  simp only [neg_zero, add_zero, mul_neg, mul_one, neg_neg] at h
  exact h

theorem u_pos (y : ℝ) (hy : 0 ≤ y) : u y = vp y := by simp [u, vp, abs_of_nonneg hy]

theorem u_neg (y : ℝ) (hy : y ≤ 0) : u y = vm y := by
  simp [u, vm, abs_of_nonpos hy]

end OMA.P243233

open OMA.P243233 OMA.S_mo_243233 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_243233.main := by
  have u0 : u 0 = 1 - Real.exp (-1) := by simp [u]
  have e0 : 0 < Real.exp (-1) := Real.exp_pos _
  refine ⟨?_, by simp [u], by simp [u], ?_, ?_⟩
  · exact (continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.add continuous_abs))).continuousOn
  · intro x _ φ hφ hmax
    by_cases hx : x = 0
    · subst hx
      set p := deriv φ 0
      have hgp : HasDerivAt (fun y => vp y - φ y) (-Real.exp (-1) - p) 0 :=
        vp_deriv.sub hφ.hasDerivAt
      have hgm : HasDerivAt (fun y => vm y - φ y) (Real.exp (-1) - p) 0 :=
        vm_deriv.sub hφ.hasDerivAt
      have hp1 : -Real.exp (-1) ≤ p := by
        by_contra hlt
        push Not at hlt
        obtain ⟨t, h1, h2, h3⟩ := ((right_gt hgp (by linarith)).and
          ((hmax.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
        have ht : (0 : ℝ) ≤ t := le_of_lt h3
        simp only at h1 h2
        rw [u_pos t ht, u_pos 0 le_rfl] at h2
        linarith
      have hp2 : p ≤ Real.exp (-1) := by
        by_contra hlt
        push Not at hlt
        obtain ⟨t, h1, h2, h3⟩ := ((left_gt hgm (by linarith)).and
          ((hmax.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
        have ht : t ≤ (0 : ℝ) := le_of_lt h3
        simp only at h1 h2
        rw [u_neg t ht, u_neg 0 le_rfl] at h2
        linarith
      rw [F_eq, u0]
      have := abs_le.2 ⟨hp1, hp2⟩
      linarith
    · exact (off_zero x hx φ hφ (Or.inr hmax)).le
  · intro x _ φ hφ hmin
    by_cases hx : x = 0
    · subst hx
      exfalso
      set p := deriv φ 0
      have hgp : HasDerivAt (fun y => vp y - φ y) (-Real.exp (-1) - p) 0 :=
        vp_deriv.sub hφ.hasDerivAt
      have hgm : HasDerivAt (fun y => vm y - φ y) (Real.exp (-1) - p) 0 :=
        vm_deriv.sub hφ.hasDerivAt
      by_cases ha : -Real.exp (-1) - p < 0
      · obtain ⟨t, h1, h2, h3⟩ := ((right_lt hgp ha).and
          ((hmin.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
        have ht : (0 : ℝ) ≤ t := le_of_lt h3
        simp only at h1 h2
        rw [u_pos t ht, u_pos 0 le_rfl] at h2
        linarith
      · obtain ⟨t, h1, h2, h3⟩ := ((left_lt hgm (by linarith)).and
          ((hmin.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
        have ht : t ≤ (0 : ℝ) := le_of_lt h3
        simp only at h1 h2
        rw [u_neg t ht, u_neg 0 le_rfl] at h2
        linarith
    · exact (off_zero x hx φ hφ (Or.inl hmin)).ge
