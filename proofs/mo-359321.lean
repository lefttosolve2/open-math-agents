import OMAStatements.S_mo_359321
open OMA.S_mo_359321

theorem OMA.solution : type_of% @OMA.S_mo_359321.main := by
  let e₁ : ℝ × ℝ → ℝ × ℝ := fun p => (Real.cos p.1, Real.sin p.1)
  let e₂ : ℝ × ℝ → ℝ × ℝ := fun p => (-Real.sin p.1, Real.cos p.1)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + Real.cos p.1, p.2 + Real.sin p.1)
  let A : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun p =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ + (-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hA (p u : ℝ × ℝ) :
      A p u = ((1 - Real.sin p.1) * u.1, u.2 + Real.cos p.1 * u.1) := by
    apply Prod.ext
    · simp [A, smul_eq_mul]
      ring
    · simp [A, smul_eq_mul]
  have hφ (p : ℝ × ℝ) : HasFDerivAt φ (A p) p := by
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
    have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    exact (h₁.add h₁.cos).prodMk (h₂.add h₁.sin)
  have hs : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  have hc : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  refine ⟨e₁, e₂, φ, hc.prodMk hs, hs.neg.prodMk hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have ht := Real.sin_sq_add_cos_sq p.1
    dsimp [e₁, e₂]
    constructor
    · linarith
    constructor
    · nlinarith
    · ring
  · intro p
    have hn : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
    rw [smul_smul, one_div, inv_mul_cancel₀ hn, one_smul]
    rfl
  · intro p u
    rw [(hφ p).fderiv, hA]
  · intro p
    simp [Matrix.det_fin_two]
  · rintro ⟨ψ, hψ, hleft⟩
    let p : ℝ × ℝ := (Real.pi / 2, 0)
    have hcomp := (hψ (φ p)).hasFDerivAt.comp p (hφ p)
    have heq : ψ ∘ φ = (id : ℝ × ℝ → ℝ × ℝ) := funext hleft
    rw [heq] at hcomp
    have hm := hcomp.fderiv.symm.trans (hasFDerivAt_id p).fderiv
    have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => (L (1, 0)).1) hm
    have hz : A p (1, 0) = 0 := by
      simp [hA, p, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp [hz] at hv
