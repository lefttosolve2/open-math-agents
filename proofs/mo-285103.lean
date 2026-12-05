import OMAStatements.S_mo_285103
import Mathlib


namespace OMA.X_mo_285103
open OMA.S_mo_285103

noncomputable def f0 : ℝ × ℝ × ℝ → ℂ := fun p => (p.2.1 : ℂ) + Complex.I * (p.1 : ℂ)
noncomputable def phi0 : ℝ × ℝ × ℝ → ℂ := fun p => Complex.I * ((p.1 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2)

lemma f0_smooth : ContDiff ℝ (⊤ : ℕ∞) f0 := by
  unfold f0
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => p.2.1) := by fun_prop
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => p.1) := by fun_prop
  have h1' := Complex.ofRealCLM.contDiff.comp h1
  have h2' := Complex.ofRealCLM.contDiff.comp h2
  exact h1'.add (contDiff_const.mul h2')

lemma phi0_smooth : ContDiff ℝ (⊤ : ℕ∞) phi0 := by
  unfold phi0
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => p.2.1) := by fun_prop
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => p.1) := by fun_prop
  have h1' := Complex.ofRealCLM.contDiff.comp h1
  have h2' := Complex.ofRealCLM.contDiff.comp h2
  exact contDiff_const.mul ((h2'.pow 2).add (h1'.pow 2))

lemma phi0_dir (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ phi0 p v = Complex.I * (2 * (p.1 : ℂ) * (v.1 : ℂ) + 2 * (p.2.1 : ℂ) * (v.2.1 : ℂ)) := by
  have hd : DifferentiableAt ℝ phi0 p :=
    (phi0_smooth.differentiable (by simp)).differentiableAt
  rw [← hd.lineDeriv_eq_fderiv]
  have hl : HasDerivAt (fun t : ℝ => phi0 (p + t • v))
      (Complex.I * (2 * (p.1 : ℂ) * (v.1 : ℂ) + 2 * (p.2.1 : ℂ) * (v.2.1 : ℂ))) 0 := by
    have e : (fun t : ℝ => phi0 (p + t • v)) = fun t : ℝ =>
        Complex.I * ((((p.1 + t * v.1 : ℝ)) : ℂ) ^ 2 + (((p.2.1 + t * v.2.1 : ℝ)) : ℂ) ^ 2) := by
      funext t; simp [phi0]
    rw [e]
    have a1 : HasDerivAt (fun t : ℝ => ((p.1 + t * v.1 : ℝ) : ℂ)) (v.1 : ℂ) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add p.1
      simpa using (this.ofReal_comp)
    have a2 : HasDerivAt (fun t : ℝ => ((p.2.1 + t * v.2.1 : ℝ) : ℂ)) (v.2.1 : ℂ) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).mul_const v.2.1).const_add p.2.1
      simpa using (this.ofReal_comp)
    have := ((a1.pow 2).add (a2.pow 2)).const_mul Complex.I
    refine HasDerivAt.congr_deriv this ?_
    push_cast
    ring
  exact HasLineDerivAt.lineDeriv (f := phi0) hl

theorem sol : ∃ f : ℝ × ℝ × ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      f ≠ 0 ∧
      (∃ φ : ℝ × ℝ × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ ∀ p, wirtingerDeriv φ p = f p) ∧
      ∀ (U : Set (ℝ × ℝ × ℝ)), IsOpen U → U.Nonempty →
        ¬ ∃ ψ : ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ U ∧
          ∀ p ∈ U, wirtingerDeriv (fun q => (ψ q : ℂ)) p = f p := by
  refine ⟨f0, f0_smooth, ?_, ⟨phi0, phi0_smooth, ?_⟩, ?_⟩
  · intro h
    have := congrFun h (1, 0, 0)
    simp [f0] at this
  · intro p
    unfold wirtingerDeriv
    rw [phi0_dir, phi0_dir]
    simp [f0]
    ring_nf
    simp [Complex.I_sq]
  · rintro U hU ⟨p, hp⟩ ⟨ψ, hψ, heq⟩
    have hca : ∀ q ∈ U, ContDiffAt ℝ 2 ψ q := fun q hq => hψ.contDiffAt (hU.mem_nhds hq)
    -- first derivatives
    have hfd : ∀ q ∈ U, fderiv ℝ ψ q (1, 0, 0) = 2 * q.2.1 ∧ fderiv ℝ ψ q (0, 1, 0) = -2 * q.1 := by
      intro q hq
      have hd : DifferentiableAt ℝ ψ q := (hca q hq).differentiableAt (by norm_num)
      have hc : fderiv ℝ (fun q => (ψ q : ℂ)) q = Complex.ofRealCLM.comp (fderiv ℝ ψ q) := by
        have := (Complex.ofRealCLM.hasFDerivAt (x := ψ q)).comp q hd.hasFDerivAt
        exact this.fderiv
      have h := heq q hq
      unfold wirtingerDeriv at h
      rw [hc] at h
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, f0] at h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp at hre him
      constructor <;> linarith
    have hev1 : (fun q => fderiv ℝ ψ q (1, 0, 0)) =ᶠ[nhds p] fun q => 2 * q.2.1 := by
      filter_upwards [hU.mem_nhds hp] with q hq using (hfd q hq).1
    have hev2 : (fun q => fderiv ℝ ψ q (0, 1, 0)) =ᶠ[nhds p] fun q => -2 * q.1 := by
      filter_upwards [hU.mem_nhds hp] with q hq using (hfd q hq).2
    have hsymm : IsSymmSndFDerivAt ℝ ψ p :=
      (hca p hp).isSymmSndFDerivAt (by simp)
    have hdd : DifferentiableAt ℝ (fderiv ℝ ψ) p := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ ψ) p := (hca p hp).fderiv_right (by norm_num)
      exact h1.differentiableAt (by norm_num)
    set D := fderiv ℝ (fderiv ℝ ψ) p
    have hD : HasFDerivAt (fderiv ℝ ψ) D p := hdd.hasFDerivAt
    have k1 : HasFDerivAt (fun q => fderiv ℝ ψ q (1, 0, 0)) (D.flip (1, 0, 0)) p := by
      have := hD.clm_apply (hasFDerivAt_const ((1, 0, 0) : ℝ × ℝ × ℝ) p)
      simpa using this
    have k2 : HasFDerivAt (fun q => fderiv ℝ ψ q (0, 1, 0)) (D.flip (0, 1, 0)) p := by
      have := hD.clm_apply (hasFDerivAt_const ((0, 1, 0) : ℝ × ℝ × ℝ) p)
      simpa using this
    have g1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => 2 * q.2.1)
        ((2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
      have := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := p)).const_smul (2 : ℝ)
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by simp)
    have g2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => -2 * q.1)
        ((-2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) p := by
      have := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := p)).const_smul (-2 : ℝ)
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by simp)
    have e1 := (k1.congr_of_eventuallyEq hev1.symm).unique g1
    have e2 := (k2.congr_of_eventuallyEq hev2.symm).unique g2
    have v1 := congrArg (fun L => L (0, 1, 0)) e1
    have v2 := congrArg (fun L => L (1, 0, 0)) e2
    simp at v1 v2
    have := hsymm (1, 0, 0) (0, 1, 0)
    rw [v1, v2] at this
    norm_num at this

end OMA.X_mo_285103

theorem OMA.solution : type_of% @OMA.S_mo_285103.main := OMA.X_mo_285103.sol
