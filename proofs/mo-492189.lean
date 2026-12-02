import OMAStatements.S_mo_492189
import Mathlib
open OMA.S_mo_492189 MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
private def f (u : ℝ) := 1 + Real.smoothTransition u
private theorem fp (u : ℝ) : 0 < f u := by unfold f; linarith [Real.smoothTransition.nonneg u]
private theorem fs : ContDiff ℝ ∞ f := contDiff_const.add Real.smoothTransition.contDiff
private theorem fr (p : ENNReal) : MemLp (rate f) p (vol f) := by
  have hc : Continuous (rate f) := (continuous_const.mul (fs.continuous_deriv (by simp))).div fs.continuous (fun x => (fp x).ne')
  have hs : HasCompactSupport (rate f) := by
    apply HasCompactSupport.intro (K := Icc 0 1) isCompact_Icc
    intro x hx
    have h : deriv f x = 0 := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h
      · have he : f =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [gt_mem_nhds h] with y hy
          simp [f, Real.smoothTransition.zero_of_nonpos hy.le]
        rw [he.deriv_eq]; simp
      · have he : f =ᶠ[𝓝 x] fun _ => (2 : ℝ) := by
          filter_upwards [lt_mem_nhds h] with y hy
          norm_num [f, Real.smoothTransition.one_of_one_le hy.le]
        rw [he.deriv_eq]; simp
    simp [rate,h]
  have hm : vol f ≤ ENNReal.ofReal 2 • volume := by
    rw [vol, ← withDensity_const]
    apply withDensity_mono
    filter_upwards with x
    apply ENNReal.ofReal_le_ofReal
    unfold f
    linarith [Real.smoothTransition.le_one x]
  exact ((hc.memLp_of_hasCompactSupport hs (μ := volume) (p := p)).smul_measure (by simp : ENNReal.ofReal 2 ≠ ⊤)).mono_measure hm
private instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩
private theorem gap : 0 < GromovHausdorff.ghDist (AddCircle (1:ℝ)) (AddCircle (2:ℝ)) := by
  unfold GromovHausdorff.ghDist

  apply dist_pos.mpr
  intro h
  obtain ⟨e⟩ : Nonempty (AddCircle (1:ℝ) ≃ᵢ AddCircle (2:ℝ)) := by
    apply_rules [GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp]
  have hb : ‖e.symm 0 - e.symm ((1:ℝ) : AddCircle (2:ℝ))‖ ≤ |(1:ℝ)| / 2 := AddCircle.norm_le_half_period 1 one_ne_zero
  rw [← dist_eq_norm, e.symm.dist_eq, dist_zero_left] at hb
  norm_num [AddCircle.norm_eq] at hb

theorem OMA.solution : type_of% @OMA.S_mo_492189.main := by
  rintro p hp ⟨C,hC,h⟩
  let A := (eLpNorm (rate f) p (vol f)).toReal
  let D := GromovHausdorff.ghDist (AddCircle (1:ℝ)) (AddCircle (2:ℝ))
  have hd : 0 < D := gap
  let T := C*A/D + 1
  have ha : 0 ≤ A := ENNReal.toReal_nonneg
  have ht : 0 < T := by dsimp [T]; positivity
  haveI : Fact (0 < f 0) := ⟨fp _⟩
  haveI : Fact (0 < f 1) := ⟨fp _⟩
  have hb := h f fs fp (fr p) T ht 0 1 zero_lt_one
  have h0 : f 0 = 1 := by simp [f,Real.smoothTransition.zero_of_nonpos]
  have h1 : f 1 = 2 := by norm_num [f,Real.smoothTransition.one_of_one_le]
  have eqD : GromovHausdorff.ghDist (AddCircle (f 0)) (AddCircle (f 1)) = D := by
    let g (a b : ℝ) [Fact (0 < a)] [Fact (0 < b)] := GromovHausdorff.ghDist (AddCircle a) (AddCircle b)
    change g (f 0) (f 1) = g 1 2
    simp only [h0,h1]
  rw [eqD,eLpNorm_const_smul, ENNReal.toReal_mul] at hb
  have he : (‖T⁻¹‖ₑ).toReal = T⁻¹ := by simp [Real.norm_eq_abs,abs_of_pos ht]
  rw [he] at hb
  change D ≤ C * (T⁻¹ * A) at hb
  have hh : D*T ≤ C*A := by calc
    D*T ≤ (C*(T⁻¹*A))*T := mul_le_mul_of_nonneg_right hb ht.le
    _ = C*A := by field_simp
  dsimp only [T] at hh
  field_simp at hh
  nlinarith
