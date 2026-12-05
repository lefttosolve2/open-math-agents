import OMAStatements.S_mo_462677

open scoped ComplexOrder InnerProductSpace

namespace OMA.P_mo_462677

open OMA.S_mo_462677

section Forward

variable {G H : Type} [Group G] [StarMul G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

private noncomputable def kernelInner (φ : G → H →L[ℂ] H) (f g : G →₀ H) : ℂ :=
  g.sum fun s u => f.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ

private lemma kernelInner_add_left (φ : G → H →L[ℂ] H) (f₁ f₂ g : G →₀ H) :
    kernelInner φ (f₁ + f₂) g = kernelInner φ f₁ g + kernelInner φ f₂ g := by
  unfold kernelInner
  have hinner : ∀ s u,
      (f₁ + f₂).sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) =
        f₁.sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) +
        f₂.sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) := by
    intro s u
    exact Finsupp.sum_add_index' (fun t => by simp) (fun t v₁ v₂ => by simp [inner_add_left])
  simp_rw [hinner]
  exact Finset.sum_add_distrib

private lemma kernelInner_add_right (φ : G → H →L[ℂ] H) (f g₁ g₂ : G →₀ H) :
    kernelInner φ f (g₁ + g₂) = kernelInner φ f g₁ + kernelInner φ f g₂ := by
  unfold kernelInner
  exact Finsupp.sum_add_index'
    (fun s => by simp)
    (fun s u₁ u₂ => by
      simp_rw [inner_add_right]
      exact Finset.sum_add_distrib)

private lemma kernelInner_smul_left (φ : G → H →L[ℂ] H) (f g : G →₀ H) (r : ℂ) :
    kernelInner φ (r • f) g = (starRingEnd ℂ) r * kernelInner φ f g := by
  unfold kernelInner
  have hinner : ∀ s u,
      (r • f).sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) =
        (starRingEnd ℂ) r * f.sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) := by
    intro s u
    rw [Finsupp.sum_smul_index' (fun t => by simp)]
    simp_rw [map_smul, inner_smul_left]
    simp only [Finsupp.sum, Finset.mul_sum]
  simp_rw [hinner]
  simp only [Finsupp.sum, Finset.mul_sum]

private lemma kernelInner_smul_right (φ : G → H →L[ℂ] H) (f g : G →₀ H) (r : ℂ) :
    kernelInner φ f (r • g) = r * kernelInner φ f g := by
  unfold kernelInner
  rw [Finsupp.sum_smul_index' (fun s => by simp)]
  have hinner : ∀ s u,
      f.sum (fun t v => ⟪φ (star s * t) v, r • u⟫_ℂ) =
        r * f.sum (fun t v => ⟪φ (star s * t) v, u⟫_ℂ) := by
    intro s u
    simp_rw [inner_smul_right]
    simp only [Finsupp.sum, Finset.mul_sum]
  simp_rw [hinner]
  simp only [Finsupp.sum, Finset.mul_sum]

private lemma kernelInner_self_nonneg (φ : G → H →L[ℂ] H) (hφ : PositiveDefinite φ)
    (f : G →₀ H) : 0 ≤ kernelInner φ f f :=
  hφ f

private lemma kernelInner_conj_symm (φ : G → H →L[ℂ] H) (hφ : PositiveDefinite φ)
    (f g : G →₀ H) : (starRingEnd ℂ) (kernelInner φ g f) = kernelInner φ f g := by
  have him : ∀ x : G →₀ H, (kernelInner φ x x).im = 0 := fun x =>
    ((Complex.le_def.mp (hφ x)).2).symm
  have h1 : (kernelInner φ (f + g) (f + g)).im = 0 := him (f + g)
  rw [kernelInner_add_left, kernelInner_add_right, kernelInner_add_right,
    Complex.add_im, Complex.add_im, Complex.add_im, him f, him g] at h1
  have him_eq : (kernelInner φ g f).im = -(kernelInner φ f g).im := by linarith
  have h2 : (kernelInner φ (f + Complex.I • g) (f + Complex.I • g)).im = 0 :=
    him (f + Complex.I • g)
  rw [kernelInner_add_left, kernelInner_add_right, kernelInner_add_right,
    kernelInner_smul_left, kernelInner_smul_right, kernelInner_smul_left, kernelInner_smul_right] at h2
  have hIconj : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  rw [hIconj] at h2
  have hIg : (-Complex.I * (Complex.I * kernelInner φ g g)).im = 0 := by
    have : -Complex.I * (Complex.I * kernelInner φ g g) = kernelInner φ g g := by
      rw [← mul_assoc]; simp
    rw [this, him g]
  rw [Complex.add_im, Complex.add_im, Complex.add_im, him f, hIg] at h2
  simp only [zero_add, add_zero, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, zero_mul, one_mul, neg_mul] at h2
  have hre_eq : (kernelInner φ g f).re = (kernelInner φ f g).re := by linarith
  apply Complex.ext
  · simp [hre_eq]
  · simp [him_eq]

private lemma kernelInner_single (φ : G → H →L[ℂ] H) (t s : G) (v u : H) :
    kernelInner φ (Finsupp.single t v) (Finsupp.single s u) = ⟪φ (star s * t) v, u⟫_ℂ := by
  unfold kernelInner
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

private noncomputable def kernelCore (φ : G → H →L[ℂ] H) (hφ : PositiveDefinite φ) :
    PreInnerProductSpace.Core ℂ (G →₀ H) where
  inner := kernelInner φ
  conj_inner_symm := kernelInner_conj_symm φ hφ
  re_inner_nonneg f := (Complex.le_def.mp (hφ f)).1
  add_left := kernelInner_add_left φ
  smul_left := kernelInner_smul_left φ

private lemma forward [CompleteSpace H] (φ : G → H →L[ℂ] H) (hφ : PositiveDefinite φ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : G → H →L[ℂ] K),
      ∀ s t, φ (star s * t) = (V s).adjoint ∘L V t := by
  let _ : PreInnerProductSpace.Core ℂ (G →₀ H) := kernelCore φ hφ
  let _ : SeminormedAddCommGroup (G →₀ H) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ (G →₀ H) := InnerProductSpace.ofCore _
  let K : Type := UniformSpace.Completion (G →₀ H)
  let Vlin : G → H →ₗ[ℂ] K := fun t =>
    { toFun := fun v => (Finsupp.single t v : K)
      map_add' := fun v₁ v₂ => by
        rw [Finsupp.single_add, UniformSpace.Completion.coe_add]
      map_smul' := fun c v => by
        rw [← Finsupp.smul_single, UniformSpace.Completion.coe_smul]; rfl }
  have hVbound : ∀ (t : G) (v : H), ‖Vlin t v‖ ≤ Real.sqrt ‖φ (star t * t)‖ * ‖v‖ := by
    intro t v
    have hsq : ‖Vlin t v‖ ^ 2 ≤ (Real.sqrt ‖φ (star t * t)‖ * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      have hn : ‖Vlin t v‖ ^ 2 = (⟪φ (star t * t) v, v⟫_ℂ).re := by
        change ‖(Finsupp.single t v : K)‖ ^ 2 = _
        rw [UniformSpace.Completion.norm_coe]
        have h1 : ‖(Finsupp.single t v : G →₀ H)‖ ^ 2 =
            RCLike.re (⟪(Finsupp.single t v : G →₀ H), Finsupp.single t v⟫_ℂ) :=
          norm_sq_eq_re_inner (𝕜 := ℂ) (Finsupp.single t v)
        rw [h1]
        change (kernelInner φ (Finsupp.single t v) (Finsupp.single t v)).re = _
        rw [kernelInner_single]
      rw [hn]
      calc (⟪φ (star t * t) v, v⟫_ℂ).re
          ≤ ‖⟪φ (star t * t) v, v⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖φ (star t * t) v‖ * ‖v‖ := norm_inner_le_norm _ _
        _ ≤ (‖φ (star t * t)‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖φ (star t * t)‖ * ‖v‖ ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  let V : G → H →L[ℂ] K := fun t =>
    (Vlin t).mkContinuous (Real.sqrt ‖φ (star t * t)‖) (hVbound t)
  refine ⟨K, inferInstance, inferInstance, inferInstance, V, ?_⟩
  intro s t
  ext v
  refine ext_inner_right ℂ fun u => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_left]
  symm
  change ⟪(Finsupp.single t v : K), (Finsupp.single s u : K)⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe]
  exact kernelInner_single φ t s v u

private lemma backward [CompleteSpace H] (φ : G → H →L[ℂ] H)
    (h : ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : G → H →L[ℂ] K),
      ∀ s t, φ (star s * t) = (V s).adjoint ∘L V t) :
    PositiveDefinite φ := by
  obtain ⟨K, _, _, _, V, hV⟩ := h
  intro f
  let x : K := f.sum fun t v => V t v
  have heq : (f.sum fun s u => f.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ) = ⟪x, x⟫_ℂ := by
    have hstep : ∀ s u,
        (f.sum fun t v => ⟪φ (star s * t) v, u⟫_ℂ) = ⟪x, V s u⟫_ℂ := by
      intro s u
      dsimp only [x]
      simp only [Finsupp.sum]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hV s t, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    simp_rw [hstep]
    dsimp only [x]
    simp only [Finsupp.sum]
    rw [inner_sum]
  rw [heq, Complex.le_def]
  simp only [Complex.zero_re, Complex.zero_im]
  exact ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) x).symm⟩

end Forward

end OMA.P_mo_462677

theorem OMA.solution : type_of% @OMA.S_mo_462677.main := by
  intro G H _ _ _ _ _ φ
  exact ⟨OMA.P_mo_462677.forward φ, OMA.P_mo_462677.backward φ⟩
