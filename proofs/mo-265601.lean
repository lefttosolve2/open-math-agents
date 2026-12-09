import OMAStatements.S_mo_265601

open OMA.S_mo_265601 MeasureTheory
open scoped ContDiff

namespace OMA

private lemma c265601_pd {φ : ℝ × ℝ → ℂ} (h : ContDiff ℝ ∞ φ) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ φ p v) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma c265601_fd_comb {A B : ℝ × ℝ → ℂ} (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (c0 c1 : ℂ) (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => c0 * A q + c1 * B q) p v
      = c0 * fderiv ℝ A p v + c1 * fderiv ℝ B p v := by
  have h1 : HasFDerivAt (fun q => c0 * A q + c1 * B q)
      (c0 • fderiv ℝ A p + c1 • fderiv ℝ B p) p :=
    ((hA p).hasFDerivAt.const_mul c0).add ((hB p).hasFDerivAt.const_mul c1)
  rw [h1.fderiv]
  simp

private lemma c265601_fd_pd {φ : ℝ × ℝ → ℂ} (h : ContDiff ℝ ∞ φ) (p v w : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ φ q w) p v = fderiv ℝ (fderiv ℝ φ) p v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
  have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
  rw [this]
  simp

private lemma c265601_core {φ : ℝ × ℝ → ℂ} (h : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) :
    ∑ i, D (![![1, 0], ![Complex.I, 1]] i) (D (![![1, 0], ![Complex.I, 1]] i) φ) p
      = fderiv ℝ (fun q => (2 * Complex.I) * fderiv ℝ φ q (1, 0) + 1 * fderiv ℝ φ q (0, 1)) p
          (0, 1) := by
  have hA : Differentiable ℝ (fun q => fderiv ℝ φ q ((1 : ℝ), (0 : ℝ))) :=
    (c265601_pd h _).differentiable (by simp)
  have hB : Differentiable ℝ (fun q => fderiv ℝ φ q ((0 : ℝ), (1 : ℝ))) :=
    (c265601_pd h _).differentiable (by simp)
  have sym := (h.contDiffAt (x := p)).isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have s := sym.eq (1, 0) (0, 1)
  have e : ∀ a : Fin 2 → ℂ, D a φ =
      fun q => a 0 * fderiv ℝ φ q (1, 0) + a 1 * fderiv ℝ φ q (0, 1) := by
    intro a; rfl
  simp only [Fin.sum_univ_two, D]
  rw [e, e, c265601_fd_comb hA hB, c265601_fd_comb hA hB, c265601_fd_comb hA hB,
    c265601_fd_comb hA hB, c265601_fd_comb hA hB]
  simp only [c265601_fd_pd h]
  simp
  linear_combination (Complex.I) * s +
    (fderiv ℝ (fderiv ℝ φ) p (1, 0) (1, 0)) * Complex.I_sq

private lemma c265601_sect {G : ℝ × ℝ → ℂ} (hG : HasCompactSupport G) (x : ℝ) :
    HasCompactSupport (fun y => G (x, y)) := by
  refine HasCompactSupport.intro (hG.image continuous_snd) ?_
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact hy ⟨(x, y), hmem, rfl⟩

private lemma c265601_vanish {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (x : ℝ) : ∫ y, fderiv ℝ G (x, y) (0, 1) = 0 := by
  have hd : ∀ y, HasDerivAt (fun y => G (x, y)) (fderiv ℝ G (x, y) (0, 1)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (x, y)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have h2 := ((hG.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt y h1
    exact h2
  have hc1 : HasCompactSupport (fun y => fderiv ℝ G (x, y) (0, 1)) := by
    have := c265601_sect (hc.fderiv_apply (𝕜 := ℝ) ((0 : ℝ), (1 : ℝ))) x
    exact this
  have hcont1 : Continuous (fun y => fderiv ℝ G (x, y) (0, 1)) := by
    have := (c265601_pd hG ((0 : ℝ), (1 : ℝ))).continuous
    exact this.comp (Continuous.prodMk_right x)
  have hcont0 : Continuous (fun y => G (x, y)) := hG.continuous.comp (Continuous.prodMk_right x)
  exact integral_eq_zero_of_hasDerivAt_of_integrable hd
    (hcont1.integrable_of_hasCompactSupport hc1)
    (hcont0.integrable_of_hasCompactSupport (c265601_sect hc x))

private lemma c265601_weak {φ : ℝ × ℝ → ℂ} (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ p : ℝ × ℝ, (fun p : ℝ × ℝ => ((|p.1| : ℝ) : ℂ)) p *
      ∑ i, D (![![1, 0], ![Complex.I, 1]] i) (D (![![1, 0], ![Complex.I, 1]] i) φ) p = 0 := by
  set G : ℝ × ℝ → ℂ := fun q => (2 * Complex.I) * fderiv ℝ φ q (1, 0) + 1 * fderiv ℝ φ q (0, 1)
    with hGdef
  have hG : ContDiff ℝ ∞ G :=
    (contDiff_const.mul (c265601_pd h _)).add (contDiff_const.mul (c265601_pd h _))
  have hGc : HasCompactSupport G := by
    have h1 := hc.fderiv_apply (𝕜 := ℝ) ((1 : ℝ), (0 : ℝ))
    have h2 := hc.fderiv_apply (𝕜 := ℝ) ((0 : ℝ), (1 : ℝ))
    exact (h1.mul_left (f := fun _ => 2 * Complex.I)).add (h2.mul_left (f := fun _ => 1))
  have hcore : ∀ p, ∑ i, D (![![1, 0], ![Complex.I, 1]] i)
      (D (![![1, 0], ![Complex.I, 1]] i) φ) p = fderiv ℝ G p (0, 1) :=
    fun p => c265601_core h p
  simp only [hcore]
  have hH : HasCompactSupport (fun p => fderiv ℝ G p (0, 1)) := hGc.fderiv_apply (𝕜 := ℝ) _
  have hHc : Continuous (fun p => fderiv ℝ G p (0, 1)) :=
    (c265601_pd hG ((0 : ℝ), (1 : ℝ))).continuous
  have hint : Integrable (fun p : ℝ × ℝ => ((|p.1| : ℝ) : ℂ) * fderiv ℝ G p (0, 1)) := by
    have hu : Continuous (fun p : ℝ × ℝ => ((|p.1| : ℝ) : ℂ)) := by fun_prop
    exact (hu.mul hHc).integrable_of_hasCompactSupport
      (hH.mul_left (f := fun p : ℝ × ℝ => ((|p.1| : ℝ) : ℂ)))
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  simp only [integral_const_mul, c265601_vanish hG hGc, mul_zero, integral_zero]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_265601.main := by
  refine ⟨![![1, 0], ![Complex.I, 1]], ?_, ⟨0, 1, by simp⟩, fun p => ((|p.1| : ℝ) : ℂ), ?_,
    fun φ h hc => OMA.c265601_weak h hc, ?_⟩
  · rw [Submodule.eq_top_iff']
    intro z
    have h0 : (![![1, 0], ![Complex.I, 1]] 0 : Fin 2 → ℂ) ∈ Submodule.span ℂ
        (Set.range (![![1, 0], ![Complex.I, 1]] : Fin 2 → Fin 2 → ℂ)) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h1 : (![![1, 0], ![Complex.I, 1]] 1 : Fin 2 → ℂ) ∈ Submodule.span ℂ
        (Set.range (![![1, 0], ![Complex.I, 1]] : Fin 2 → Fin 2 → ℂ)) :=
      Submodule.subset_span ⟨1, rfl⟩
    have := Submodule.add_mem _ (Submodule.smul_mem _ (z 0 - Complex.I * z 1) h0)
      (Submodule.smul_mem _ (z 1) h1)
    convert this using 1
    ext i
    fin_cases i
    · simp
      ring
    · simp
  · fun_prop
  · rintro ⟨v, hv, hae⟩
    have hc : Continuous v := hv.continuous
    have hcont : Continuous (fun p : ℝ × ℝ => ((|p.1| : ℝ) : ℂ)) := by fun_prop
    have heq : (fun p : ℝ × ℝ => ((|p.1| : ℝ) : ℂ)) = v :=
      (hcont.ae_eq_iff_eq volume hc).mp hae
    have hd : DifferentiableAt ℝ (fun x : ℝ => ((|x| : ℝ) : ℂ)) 0 := by
      have h1 : DifferentiableAt ℝ (fun x : ℝ => (x, (0 : ℝ))) 0 :=
        (differentiableAt_id.prodMk (differentiableAt_const _))
      have h2 : DifferentiableAt ℝ v ((fun x : ℝ => (x, (0 : ℝ))) 0) :=
        (hv.differentiable (by simp)) _
      have h3 := DifferentiableAt.comp (g := v) (f := fun x : ℝ => (x, (0 : ℝ))) (0 : ℝ) h2 h1
      have hfun : (v ∘ fun x : ℝ => (x, (0 : ℝ))) = fun x : ℝ => ((|x| : ℝ) : ℂ) := by
        funext x
        rw [← heq]
        rfl
      rw [hfun] at h3
      exact h3
    have h3 : DifferentiableAt ℝ (fun x : ℝ => Complex.reCLM (((|x| : ℝ) : ℂ))) 0 :=
      Complex.reCLM.differentiableAt.comp (0 : ℝ) hd
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at h3
    exact not_differentiableAt_abs_zero h3
