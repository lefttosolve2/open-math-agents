import OMAStatements.S_mo_85401

open OMA.S_mo_85401
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_85401.main := by
  classical
  intro d hd
  let E := EuclideanSpace ℝ (Fin d)
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have := congrArg Fin.val h
    simp [i, j] at this
  let Ω : Set E := {x | x i ≠ 0}
  let v : E := EuclideanSpace.single j 1
  let p : E := EuclideanSpace.single i 1
  have ho : IsOpen Ω := isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)
  have hv : v ≠ 0 := by
    exact (PiLp.single_eq_zero_iff 2 j).not.mpr one_ne_zero
  have hp : p ∈ Ω := by simp [p, Ω]
  refine ⟨Ω, v, ho, hv, ?_, ?_⟩
  · have he : {l : ℝ | l • v ∈ Ω} = ∅ := by
      ext l
      change (l • v) i ≠ 0 ↔ False
      rw [PiLp.smul_apply]
      simp [v, EuclideanSpace.single_apply, hij]
    rw [he, measure_empty]
    exact ENNReal.zero_lt_top
  · rintro ⟨C, hC⟩
    obtain ⟨f, hfs, hfc, hfd, _, hfp⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hp)
    let A : ℝ := ∫ x, f x ^ 2
    let B : ℝ := ∫ x, ‖fderiv ℝ f x‖ ^ 2
    have hA : 0 < A := by
      apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p)
      · exact hfd.continuous.pow 2
      · simp only [pow_two]
        change HasCompactSupport (f * f : E → ℝ)
        exact hfc.mul_right
      · exact fun x => sq_nonneg _
      · simp [hfp]
    have hdiff : Differentiable ℝ f := hfd.differentiable (by simp)
    let R : ℝ := |C * B| / A + 1
    have hR1 : 1 ≤ R := by
      dsimp [R]
      linarith [div_nonneg (abs_nonneg (C * B)) hA.le]
    have hR : 0 < R := by linarith
    have hRA : R * A = |C * B| + A := by
      dsimp [R]
      field_simp
    have hR2 : R ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
    let r : ℝ := R⁻¹
    have hr : 0 < r := inv_pos.mpr hR
    let L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
    have hL (x : E) : L x = r • x := rfl
    let u : E → ℝ := fun x => f (r • x)
    have hud : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u := by
      simpa only [u, Function.comp_def, hL] using hfd.comp L.contDiff
    have huc : HasCompactSupport u := hfc.comp_smul hr.ne'
    have hus : tsupport u ⊆ Ω := by
      have hsub : tsupport u ⊆ L ⁻¹' tsupport f := by
        apply (isClosed_tsupport f).preimage L.continuous |>.closure_subset_iff.mpr
        intro x hx
        apply subset_tsupport f
        simpa only [Set.mem_preimage, hL, u, Function.mem_support] using hx
      intro x hx
      have hx' := hfs (hsub hx)
      change (L x) i ≠ 0 at hx'
      rw [hL, PiLp.smul_apply] at hx'
      change x i ≠ 0
      intro hz
      simp [hz] at hx'
    have hgrad (x : E) : fderiv ℝ u x = r • fderiv ℝ f (r • x) := by
      have hder := ((hdiff (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
      have hcomp : (fderiv ℝ f (L x)).comp L =
          r • fderiv ℝ f (r • x) := by
        ext y
        simp [hL]
      rw [← hcomp, ← hder]
      rfl
    let k : ℝ := (r ^ Module.finrank ℝ E)⁻¹
    have hk : 0 < k := inv_pos.mpr (pow_pos hr _)
    have hleft : (∫ x, u x ^ 2) = k * A := by
      exact Measure.integral_comp_smul_of_nonneg volume (fun x => f x ^ 2) r (hR := hr.le)
    have hright : (∫ x, ‖fderiv ℝ u x‖ ^ 2) = r ^ 2 * (k * B) := by
      have heq (x : E) : ‖fderiv ℝ u x‖ ^ 2 = r ^ 2 * ‖fderiv ℝ f (r • x)‖ ^ 2 := by
        rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
      simp_rw [heq]
      rw [integral_const_mul]
      rw [Measure.integral_comp_smul_of_nonneg volume (fun x => ‖fderiv ℝ f x‖ ^ 2) r (hR := hr.le)]
      rfl
    have hi := hC u hud huc hus
    rw [hleft, hright] at hi
    have hineq : A ≤ C * r ^ 2 * B := by
      apply le_of_mul_le_mul_left _ hk
      calc
        k * A ≤ C * (r ^ 2 * (k * B)) := hi
        _ = k * (C * r ^ 2 * B) := by ring
    have hbound : A * R ^ 2 ≤ C * B := by
      have h := mul_le_mul_of_nonneg_right hineq (sq_nonneg R)
      dsimp [r] at h
      have hcancel : R⁻¹ ^ 2 * R ^ 2 = 1 := by field_simp
      calc
        A * R ^ 2 ≤ C * R⁻¹ ^ 2 * B * R ^ 2 := h
        _ = C * B * (R⁻¹ ^ 2 * R ^ 2) := by ring
        _ = C * B := by rw [hcancel, mul_one]
    have hmon := mul_le_mul_of_nonneg_right hR2 hA.le
    have habs := le_abs_self (C * B)
    linarith
