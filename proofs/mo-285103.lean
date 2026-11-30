import OMAStatements.S_mo_285103
import Mathlib

namespace OMA.S_mo_285103.Proof

private abbrev E := ℝ × ℝ × ℝ

private def fEx (p : E) : ℂ := (p.2.1 : ℂ) + Complex.I * (p.1 : ℂ)

private def φEx (p : E) : ℂ := Complex.I * ((p.1 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2)

private lemma contDiff_fEx : ContDiff ℝ (⊤ : ℕ∞) fEx := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => (p.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  exact h2.add (contDiff_const.mul h1)

private lemma contDiff_φEx : ContDiff ℝ (⊤ : ℕ∞) φEx := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => (p.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  exact contDiff_const.mul ((h1.pow 2).add (h2.pow 2))

private lemma hasFDerivAt_φEx (p : E) :
    HasFDerivAt φEx
      (Complex.I •
        ((2 * (p.1 : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) +
         (2 * (p.2.1 : ℂ)) •
           (Complex.ofRealCLM.comp
             ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))) p := by
  have hx : HasFDerivAt (fun q : E => (q.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) p :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hy : HasFDerivAt (fun q : E => (q.2.1 : ℂ))
      (Complex.ofRealCLM.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
  have hx2 : HasFDerivAt (fun q : E => (q.1 : ℂ) ^ 2)
      ((2 * (p.1 : ℂ)) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) p := by
    have := hx.pow 2
    simpa [pow_one, mul_comm] using this
  have hy2 : HasFDerivAt (fun q : E => (q.2.1 : ℂ) ^ 2)
      ((2 * (p.2.1 : ℂ)) •
        (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := by
    have := hy.pow 2
    simpa [pow_one, mul_comm] using this
  exact (hx2.add hy2).const_mul Complex.I

private lemma wirtinger_φEx (p : E) : wirtingerDeriv φEx p = fEx p := by
  unfold wirtingerDeriv fEx
  rw [(hasFDerivAt_φEx p).fderiv]
  simp
  ring_nf
  simp [Complex.I_sq]

private lemma main_proof :
    ∃ f : ℝ × ℝ × ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      f ≠ 0 ∧
      (∃ φ : ℝ × ℝ × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ ∀ p, wirtingerDeriv φ p = f p) ∧
      ∀ (U : Set (ℝ × ℝ × ℝ)), IsOpen U → U.Nonempty →
        ¬ ∃ ψ : ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ U ∧
          ∀ p ∈ U, wirtingerDeriv (fun q => (ψ q : ℂ)) p = f p := by
  refine ⟨fEx, contDiff_fEx, ?_, ⟨φEx, contDiff_φEx, wirtinger_φEx⟩, ?_⟩
  · intro hf0
    have h := congrFun hf0 (0, 1, 0)
    simp [fEx] at h
  · intro U hUopen ⟨p₀, hp₀⟩ ⟨ψ, hψC2, hψeq⟩
    have hψC2_at : ∀ p ∈ U, ContDiffAt ℝ 2 ψ p := fun p hp =>
      hψC2.contDiffAt (hUopen.mem_nhds hp)
    have hdiff_at : ∀ p ∈ U, DifferentiableAt ℝ ψ p := fun p hp =>
      (hψC2_at p hp).differentiableAt (by norm_num)
    have hpart : ∀ p ∈ U,
        fderiv ℝ ψ p (1, 0, 0) = 2 * p.2.1 ∧ fderiv ℝ ψ p (0, 1, 0) = -2 * p.1 := by
      intro p hp
      have hfd : fderiv ℝ (fun q : E => (ψ q : ℂ)) p =
          Complex.ofRealCLM.comp (fderiv ℝ ψ p) :=
        (Complex.ofRealCLM.hasFDerivAt.comp p (hdiff_at p hp).hasFDerivAt).fderiv
      have heq := hψeq p hp
      unfold wirtingerDeriv fEx at heq
      rw [hfd] at heq
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at heq
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im] at hre him
      constructor <;> linarith
    have hsymm := (hψC2_at p₀ hp₀).isSymmSndFDerivAt (by norm_num)
    have hsymm_eq : fderiv ℝ (fderiv ℝ ψ) p₀ (0, 1, 0) (1, 0, 0) =
        fderiv ℝ (fderiv ℝ ψ) p₀ (1, 0, 0) (0, 1, 0) :=
      hsymm.eq (0, 1, 0) (1, 0, 0)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ψ) p₀ :=
      ((hψC2_at p₀ hp₀).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hLHS : fderiv ℝ (fderiv ℝ ψ) p₀ (0, 1, 0) (1, 0, 0) = 2 := by
      let ev₁ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1, 0, 0) : E)
      have h1 : HasFDerivAt (fun p : E => fderiv ℝ ψ p (1, 0, 0))
          (ev₁.comp (fderiv ℝ (fderiv ℝ ψ) p₀)) p₀ :=
        ev₁.hasFDerivAt.comp p₀ hfd_diff.hasFDerivAt
      have h2 : HasFDerivAt (fun p : E => 2 * p.2.1)
          ((2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p₀ :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_mul 2
      have hcongr : (fun p : E => fderiv ℝ ψ p (1, 0, 0)) =ᶠ[nhds p₀] (fun p : E => 2 * p.2.1) := by
        filter_upwards [hUopen.mem_nhds hp₀] with p hp
        exact (hpart p hp).1
      have huniq := h1.unique (h2.congr_of_eventuallyEq hcongr)
      have happ := congrArg (fun L : E →L[ℝ] ℝ => L (0, 1, 0)) huniq
      simpa [ev₁] using happ
    have hRHS : fderiv ℝ (fderiv ℝ ψ) p₀ (1, 0, 0) (0, 1, 0) = -2 := by
      let ev₂ : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0, 1, 0) : E)
      have h1 : HasFDerivAt (fun p : E => fderiv ℝ ψ p (0, 1, 0))
          (ev₂.comp (fderiv ℝ (fderiv ℝ ψ) p₀)) p₀ :=
        ev₂.hasFDerivAt.comp p₀ hfd_diff.hasFDerivAt
      have h2 : HasFDerivAt (fun p : E => -2 * p.1)
          ((-2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) p₀ :=
        hasFDerivAt_fst.const_mul (-2)
      have hcongr : (fun p : E => fderiv ℝ ψ p (0, 1, 0)) =ᶠ[nhds p₀] (fun p : E => -2 * p.1) := by
        filter_upwards [hUopen.mem_nhds hp₀] with p hp
        exact (hpart p hp).2
      have huniq := h1.unique (h2.congr_of_eventuallyEq hcongr)
      have happ := congrArg (fun L : E →L[ℝ] ℝ => L (1, 0, 0)) huniq
      simpa [ev₂] using happ
    linarith

end OMA.S_mo_285103.Proof

theorem OMA.solution : type_of% @OMA.S_mo_285103.main :=
  OMA.S_mo_285103.Proof.main_proof
