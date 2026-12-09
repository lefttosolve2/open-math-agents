import OMAStatements.S_mo_261723

open OMA.S_mo_261723

namespace OMA.P_mo_261723

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma slice_x {φ : ℝ → E → E} (hF : ContDiff ℝ 2 (Function.uncurry φ)) (t : ℝ) (x : E) :
    HasFDerivAt (φ t)
      ((fderiv ℝ (Function.uncurry φ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have hd : DifferentiableAt ℝ (Function.uncurry φ) (t, x) :=
    hF.differentiable (by norm_num) _
  exact hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

lemma slice_t {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G : ℝ × E → E'}
    {t : ℝ} {x : E} (hd : DifferentiableAt ℝ G (t, x)) :
    HasDerivAt (fun s => G (s, x)) (fderiv ℝ G (t, x) (1, 0)) t := by
  have h := (hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h
  exact h

theorem key [FiniteDimensional ℝ E] (φ : ℝ → E → E) (T : E → E →L[ℝ] E) (p : E)
    (hF : ContDiff ℝ 2 (Function.uncurry φ)) (hφ0 : φ 0 = id) (hT : ContDiff ℝ 1 T) :
    ∃ L : E →L[ℝ] E, HasDerivAt (fun t => pullback11 (φ t) T p) L 0 ∧
      ∀ Y : E → E, DifferentiableAt ℝ Y p →
        L (Y p) = VectorField.lieBracket ℝ (fun x => deriv (fun t => φ t x) 0)
            (fun x => T x (Y x)) p -
          T p (VectorField.lieBracket ℝ (fun x => deriv (fun t => φ t x) 0) Y p) := by
  have hFd : Differentiable ℝ (Function.uncurry φ) := hF.differentiable (by norm_num)
  have hF1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry φ)) := hF.fderiv_right (by norm_num)
  have hF1d : Differentiable ℝ (fderiv ℝ (Function.uncurry φ)) :=
    hF1.differentiable (by norm_num)
  set D2 := fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (0, p) with hD2
  have hsymm : ∀ v w, D2 v w = D2 w v :=
    (hF.contDiffAt (x := (0, p))).isSymmSndFDerivAt (by simp)
  have hX : (fun x => deriv (fun t => φ t x) 0) =
      fun x => fderiv ℝ (Function.uncurry φ) (0, x) (1, 0) := by
    funext x
    exact (slice_t (hFd (0, x))).deriv
  set M' : E →L[ℝ] E := (D2 (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E) with hM'
  have hXd : HasFDerivAt (fun x => fderiv ℝ (Function.uncurry φ) (0, x) (1, 0)) M' p := by
    have hc : HasFDerivAt (fun x => fderiv ℝ (Function.uncurry φ) (0, x))
        (D2.comp (ContinuousLinearMap.inr ℝ ℝ E)) p :=
      (hF1d (0, p)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right 0 p)
    have h := hc.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) p)
    convert h using 1
    ext w
    have := hsymm (1, 0) (0, w)
    simpa [hM'] using this
  have hfX : fderiv ℝ (fun x => deriv (fun t => φ t x) 0) p = M' := by
    rw [hX]
    exact hXd.fderiv
  have hMfun : (fun t => fderiv ℝ (φ t) p) =
      fun t => (fderiv ℝ (Function.uncurry φ) (t, p)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    funext t
    exact (slice_x hF t p).fderiv
  have hM : HasDerivAt (fun t => fderiv ℝ (φ t) p) M' 0 := by
    rw [hMfun]
    have hg := slice_t (hF1d (0, p))
    have h := hg.clm_comp (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.inr ℝ ℝ E))
    convert h using 1
    simp [hM', hD2]
  have hM0 : fderiv ℝ (φ 0) p = 1 := by
    rw [hφ0, fderiv_id]
    rfl
  have hφp : φ 0 p = p := by
    rw [hφ0]
    rfl
  have hInv : HasDerivAt (fun t => Ring.inverse (fderiv ℝ (φ t) p)) (-M') 0 := by
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)
    rw [Units.val_one, ← hM0] at h1
    have h2 := h1.comp_hasDerivAt (0 : ℝ) hM
    exact h2.congr_deriv (by simp)
  have hTd : Differentiable ℝ T := hT.differentiable (by norm_num)
  have hcurve : HasDerivAt (fun t => φ t p) (fderiv ℝ (Function.uncurry φ) (0, p) (1, 0)) 0 :=
    slice_t (hFd (0, p))
  have hTc : HasDerivAt (fun t => T (φ t p))
      (fderiv ℝ T p (fderiv ℝ (Function.uncurry φ) (0, p) (1, 0))) 0 := by
    have h := (hTd (φ 0 p)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve
    rw [hφp] at h
    exact h
  have hprod := (hInv.mul hTc).mul hM
  refine ⟨_, hprod, ?_⟩
  intro Y hY
  have hTY : fderiv ℝ (fun x => T x (Y x)) p =
      (T p).comp (fderiv ℝ Y p) + (fderiv ℝ T p).flip (Y p) :=
    ((hTd p).hasFDerivAt.clm_apply hY.hasFDerivAt).fderiv
  have hXp : deriv (fun t => φ t p) 0 = fderiv ℝ (Function.uncurry φ) (0, p) (1, 0) :=
    hcurve.deriv
  simp only [VectorField.lieBracket, hfX, hTY, hXp, hM0, hφp, Ring.inverse_one, Pi.mul_apply,
    one_mul, mul_one]
  simp only [add_apply, mul_apply_eq_comp, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_sub]
  abel

end OMA.P_mo_261723

theorem OMA.solution : type_of% @OMA.S_mo_261723.main := by
  intro E _ _ _ φ T p hF hφ0 hT
  exact OMA.P_mo_261723.key φ T p hF hφ0 hT
