import OMAStatements.S_mo_285103
open OMA.S_mo_285103

theorem OMA.solution : type_of% @OMA.S_mo_285103.main := by
  let X := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let C := Complex.ofRealCLM
  let A := C.comp X
  let B := C.comp Y
  let u : ℝ × ℝ × ℝ := (1, 0, 0)
  let v : ℝ × ℝ × ℝ := (0, 1, 0)
  have hXu : X u = 1 := rfl
  have hXv : X v = 0 := rfl
  have hYu : Y u = 0 := rfl
  have hYv : Y v = 1 := rfl
  have hAu : A u = 1 := by simp [A, C, hXu]
  have hAv : A v = 0 := by simp [A, C, hXv]
  have hBu : B u = 0 := by simp [B, C, hYu]
  have hBv : B v = 1 := by simp [B, C, hYv]
  let f : ℝ × ℝ × ℝ → ℂ := fun p => B p + Complex.I * A p
  let φ : ℝ × ℝ × ℝ → ℂ := fun p => Complex.I * (A p * A p + B p * B p)
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  refine ⟨f, ?_, ?_, ⟨φ, ?_, ?_⟩, ?_⟩
  · exact B.contDiff.add (contDiff_const.mul A.contDiff)
  · intro h
    have hh := congrFun h v
    simpa [f, hAv, hBv] using hh
  · exact contDiff_const.mul ((A.contDiff.mul A.contDiff).add (B.contDiff.mul B.contDiff))
  · intro p
    have hd := ((A.hasFDerivAt (x := p)).mul (A.hasFDerivAt (x := p))).add
      ((B.hasFDerivAt (x := p)).mul (B.hasFDerivAt (x := p)))
    have hdφ : HasFDerivAt φ
        (Complex.I • (A p • A + A p • A + (B p • B + B p • B))) p :=
      hd.const_mul Complex.I
    change (1 / 2 : ℂ) * (fderiv ℝ φ p u - Complex.I * fderiv ℝ φ p v) = f p
    rw [hdφ.fderiv]
    simp [f, hAu, hAv, hBu, hBv, mul_add, ← mul_assoc, Complex.I_mul_I]
    ring
  · intro U hU hne
    rintro ⟨ψ, hψ, heq⟩
    obtain ⟨p, hp⟩ := hne
    have hloc : U ∈ nhds p := hU.mem_nhds hp
    have hs (q : ℝ × ℝ × ℝ) (hq : q ∈ U) : ContDiffAt ℝ 2 ψ q :=
      hψ.contDiffAt (hU.mem_nhds hq)
    have hpartials (q : ℝ × ℝ × ℝ) (hq : q ∈ U) :
        fderiv ℝ ψ q u = 2 * Y q ∧ fderiv ℝ ψ q v = -2 * X q := by
      have hd := (hs q hq).differentiableAt (by norm_num)
      have hdC : HasFDerivAt (fun r => (ψ r : ℂ)) (C.comp (fderiv ℝ ψ q)) q :=
        C.hasFDerivAt.comp q hd.hasFDerivAt
      have h := heq q hq
      change (1 / 2 : ℂ) * (fderiv ℝ (fun r => (ψ r : ℂ)) q u -
        Complex.I * fderiv ℝ (fun r => (ψ r : ℂ)) q v) = f q at h
      rw [hdC.fderiv, hhalf] at h
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp [f, A, B, C, Complex.mul_re, Complex.mul_im] at hr hi
      constructor <;> linarith
    have hu : (fun q => fderiv ℝ ψ q u) =ᶠ[nhds p] (fun q => 2 * Y q) :=
      Filter.mem_of_superset hloc fun q hq => (hpartials q hq).1
    have hv : (fun q => fderiv ℝ ψ q v) =ᶠ[nhds p] (fun q => -2 * X q) :=
      Filter.mem_of_superset hloc fun q hq => (hpartials q hq).2
    have hdd : DifferentiableAt ℝ (fderiv ℝ ψ) p :=
      ((hs p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdu := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp p hdd.hasFDerivAt)
    have hdv := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hdd.hasFDerivAt)
    have hYu' := (Y.hasFDerivAt (x := p)).const_mul (2 : ℝ)
    have hXv' := (X.hasFDerivAt (x := p)).const_mul (-2 : ℝ)
    have h1 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L v)
      (hdu.fderiv.symm.trans (hu.hasFDerivAt_iff.mpr hYu').fderiv)
    have h2 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L u)
      (hdv.fderiv.symm.trans (hv.hasFDerivAt_iff.mpr hXv').fderiv)
    simp [hYv, hXu] at h1 h2
    have hsymm := (hs p hp).isSymmSndFDerivAt (by norm_num [minSmoothness])
    have hh := hsymm u v
    linarith
