import OMAStatements.S_mo_22651

open Manifold IsManifold Set Filter Topology ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators

noncomputable section Proof

open OMA.S_mo_22651
open scoped Classical

/-! ### Part A: Calculus, Taylor Composition, Leibniz Vanishing, and Holomorphic Hadamard Lemma -/

private lemma natCast_le_infty (j : ℕ) : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) :=
  WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤)

private lemma infty_add_one_le : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) :=
  WithTop.coe_le_coe.mpr (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤)

private lemma taylorComp_congr_le
    {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {q₁ q₂ : FormalMultilinearSeries 𝕜 F G}
    {p₁ p₂ : FormalMultilinearSeries 𝕜 E F} {k : ℕ}
    (hq : ∀ j ≤ k, q₁ j = q₂ j) (hp : ∀ j ≤ k, p₁ j = p₂ j) :
    ∀ j ≤ k, q₁.taylorComp p₁ j = q₂.taylorComp p₂ j := by
  intro j hj
  simp only [FormalMultilinearSeries.taylorComp]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hp' : (fun m => p₁ (c.partSize m)) = fun m => p₂ (c.partSize m) :=
    funext fun m => hp (c.partSize m) ((c.partSize_le m).trans hj)
  ext v
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  rw [hq c.length (c.length_le.trans hj), hp']

private lemma iteratedFDeriv_comp_congr_le
    {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f₁ f₂ : E → F} {g₁ g₂ : F → G} {x : E} {k : ℕ}
    (hf₁ : ContDiffAt 𝕜 ∞ f₁ x) (hf₂ : ContDiffAt 𝕜 ∞ f₂ x)
    (hg₁ : ContDiffAt 𝕜 ∞ g₁ (f₁ x)) (hg₂ : ContDiffAt 𝕜 ∞ g₂ (f₂ x))
    (hf : ∀ j ≤ k, iteratedFDeriv 𝕜 j f₁ x = iteratedFDeriv 𝕜 j f₂ x)
    (hg : ∀ j ≤ k, iteratedFDeriv 𝕜 j g₁ (f₁ x) = iteratedFDeriv 𝕜 j g₂ (f₂ x)) :
    ∀ j ≤ k, iteratedFDeriv 𝕜 j (g₁ ∘ f₁) x = iteratedFDeriv 𝕜 j (g₂ ∘ f₂) x := by
  intro j hj
  rw [iteratedFDeriv_comp hg₁ hf₁ (natCast_le_infty j),
    iteratedFDeriv_comp hg₂ hf₂ (natCast_le_infty j)]
  exact taylorComp_congr_le (fun i hi => hg i hi) (fun i hi => hf i hi) j hj

private lemma iteratedFDeriv_zero_eq_zero_iff
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : E} :
    iteratedFDeriv 𝕜 0 f x = 0 ↔ f x = 0 := by
  constructor
  · intro h
    have := congrArg (fun L : E [×0]→L[𝕜] F => L 0) h
    simpa [iteratedFDeriv_zero_apply] using this
  · intro h
    ext v
    simp [iteratedFDeriv_zero_apply, h]

private lemma iteratedFDeriv_eq_of_sub_eq_zero
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : E → F} {x : E} {j : ℕ}
    (hf : ContDiffAt 𝕜 ∞ f x) (hg : ContDiffAt 𝕜 ∞ g x) :
    iteratedFDeriv 𝕜 j (fun y => f y - g y) x = 0 ↔
      iteratedFDeriv 𝕜 j f x = iteratedFDeriv 𝕜 j g x := by
  have h1 : ContDiffAt 𝕜 (j : ℕ∞ω) f x := hf.of_le (natCast_le_infty j)
  have h2 : ContDiffAt 𝕜 (j : ℕ∞ω) g x := hg.of_le (natCast_le_infty j)
  change iteratedFDeriv 𝕜 j (f - g) x = 0 ↔ _
  rw [iteratedFDeriv_sub_apply h1 h2, sub_eq_zero]

private lemma iteratedFDeriv_comp_const_zero
    {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {f : E → F} {g : F → G} {x : E} {r : ℕ}
    (hf : ContDiffAt 𝕜 ∞ f x) (hg : ContDiffAt 𝕜 ∞ g (f x))
    (h0 : ∀ j < r, iteratedFDeriv 𝕜 j g (f x) = 0) :
    ∀ j < r, iteratedFDeriv 𝕜 j (g ∘ f) x = 0 := by
  cases r with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k =>
    have hzero : ∀ j ≤ k, iteratedFDeriv 𝕜 j (fun _ : F => (0 : G)) (f x) = 0 := by
      intro j _
      exact congrFun (iteratedFDeriv_fun_zero (𝕜 := 𝕜) (E := F) (F := G) (n := j)) (f x)
    have hcomp := iteratedFDeriv_comp_congr_le hf hf hg contDiffAt_const
      (fun _ _ => rfl) (fun j hj => (h0 j (Nat.lt_succ_of_le hj)).trans (hzero j hj).symm)
    intro j hj
    have h := hcomp j (Nat.le_of_lt_succ hj)
    have hz : iteratedFDeriv 𝕜 j ((fun _ : F => (0 : G)) ∘ f) x = 0 :=
      congrFun (iteratedFDeriv_fun_zero (𝕜 := 𝕜) (E := E) (F := G) (n := j)) x
    exact h.trans hz

private lemma iteratedFDeriv_bilin_vanish_add
    {𝕜 : Type*} {E : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ∀ (s : ℕ) {r₁ r₂ : ℕ} (_ : r₁ + r₂ = s)
      {F₁ F₂ G : Type u}
      [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
      [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
      [NormedAddCommGroup G] [NormedSpace 𝕜 G]
      (B : F₁ →L[𝕜] F₂ →L[𝕜] G)
      {f : E → F₁} {g : E → F₂} {x : E},
      ContDiffAt 𝕜 ∞ f x → ContDiffAt 𝕜 ∞ g x →
      (∀ j < r₁, iteratedFDeriv 𝕜 j f x = 0) →
      (∀ j < r₂, iteratedFDeriv 𝕜 j g x = 0) →
      ∀ j < s, iteratedFDeriv 𝕜 j (fun y => B (f y) (g y)) x = 0 := by
  intro s
  induction s with
  | zero =>
    intro r₁ r₂ _ F₁ F₂ G _ _ _ _ _ _ B f g x _ _ _ _ j hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ s IH =>
    intro r₁ r₂ hsum F₁ F₂ G _ _ _ _ _ _ B f g x hf hg hf0 hg0 j hj
    cases j with
    | zero =>
      rw [iteratedFDeriv_zero_eq_zero_iff]
      rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
      · have hr₂ : 0 < r₂ := by omega
        have hg00 : g x = 0 := iteratedFDeriv_zero_eq_zero_iff.mp (hg0 0 hr₂)
        simp [hg00]
      · have hf00 : f x = 0 := iteratedFDeriv_zero_eq_zero_iff.mp (hf0 0 hr₁)
        simp [hf00]
    | succ j =>
      have hj' : j < s := Nat.lt_of_succ_lt_succ hj
      let B₁ : (E →L[𝕜] F₁) →L[𝕜] F₂ →L[𝕜] (E →L[𝕜] G) :=
        (ContinuousLinearMap.compL 𝕜 E F₁ G).comp B.flip |>.flip
      let B₂ : F₁ →L[𝕜] (E →L[𝕜] F₂) →L[𝕜] (E →L[𝕜] G) :=
        (ContinuousLinearMap.compL 𝕜 E F₂ G).comp B
      have hfd_ev : fderiv 𝕜 (fun y => B (f y) (g y)) =ᶠ[𝓝 x]
          (fun y => B₁ (fderiv 𝕜 f y) (g y) + B₂ (f y) (fderiv 𝕜 g y)) := by
        have hfev := (hf.of_le (natCast_le_infty 1)).eventually (by simp)
        have hgev := (hg.of_le (natCast_le_infty 1)).eventually (by simp)
        filter_upwards [hfev, hgev] with y hfy hgy
        have h1 : HasFDerivAt (fun z => B (f z)) (B.comp (fderiv 𝕜 f y)) y :=
          B.hasFDerivAt.comp y (hfy.differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt g (fderiv 𝕜 g y) y :=
          (hgy.differentiableAt (by simp)).hasFDerivAt
        have htot := h1.clm_apply h2
        rw [htot.fderiv]
        ext v
        simp [B₁, B₂, add_comm]
      have hB₁_smooth : ContDiffAt 𝕜 ∞ (fun y => B₁ (fderiv 𝕜 f y) (g y)) x :=
        B₁.isBoundedBilinearMap.contDiff.contDiffAt.comp x
          ((hf.fderiv_right infty_add_one_le).prodMk hg)
      have hB₂_smooth : ContDiffAt 𝕜 ∞ (fun y => B₂ (f y) (fderiv 𝕜 g y)) x :=
        B₂.isBoundedBilinearMap.contDiff.contDiffAt.comp x
          (hf.prodMk (hg.fderiv_right infty_add_one_le))
      have hfd_f0 : ∀ i < r₁ - 1, iteratedFDeriv 𝕜 i (fderiv 𝕜 f) x = 0 := by
        intro i hi
        have hi' : i + 1 < r₁ := by omega
        have h := hf0 (i + 1) hi'
        rw [iteratedFDeriv_succ_eq_comp_right] at h
        ext m v
        have hv := congrArg (fun L : E [×(i + 1)]→L[𝕜] F₁ => L (Fin.snoc m v)) h
        simpa [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last] using hv
      have hfd_g0 : ∀ i < r₂ - 1, iteratedFDeriv 𝕜 i (fderiv 𝕜 g) x = 0 := by
        intro i hi
        have hi' : i + 1 < r₂ := by omega
        have h := hg0 (i + 1) hi'
        rw [iteratedFDeriv_succ_eq_comp_right] at h
        ext m v
        have hv := congrArg (fun L : E [×(i + 1)]→L[𝕜] F₂ => L (Fin.snoc m v)) h
        simpa [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last] using hv
      have hterm1 : iteratedFDeriv 𝕜 j (fun y => B₁ (fderiv 𝕜 f y) (g y)) x = 0 := by
        rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
        · have hr₂ : r₂ = s + 1 := by omega
          exact IH (r₁ := 0) (r₂ := s) (by omega) B₁ (hf.fderiv_right infty_add_one_le) hg
            (fun i hi => absurd hi (Nat.not_lt_zero i))
            (fun i hi => hg0 i (by omega)) j hj'
        · exact IH (r₁ := r₁ - 1) (r₂ := r₂) (by omega) B₁ (hf.fderiv_right infty_add_one_le) hg
            hfd_f0 hg0 j hj'
      have hterm2 : iteratedFDeriv 𝕜 j (fun y => B₂ (f y) (fderiv 𝕜 g y)) x = 0 := by
        rcases Nat.eq_zero_or_pos r₂ with rfl | hr₂
        · have hr₁ : r₁ = s + 1 := by omega
          exact IH (r₁ := s) (r₂ := 0) (by omega) B₂ hf (hg.fderiv_right infty_add_one_le)
            (fun i hi => hf0 i (by omega))
            (fun i hi => absurd hi (Nat.not_lt_zero i)) j hj'
        · exact IH (r₁ := r₁) (r₂ := r₂ - 1) (by omega) B₂ hf (hg.fderiv_right infty_add_one_le)
            hf0 hfd_g0 j hj'
      have hsum0 : iteratedFDeriv 𝕜 j (fderiv 𝕜 (fun y => B (f y) (g y))) x = 0 := by
        rw [(hfd_ev.iteratedFDeriv 𝕜 j).eq_of_nhds]
        change iteratedFDeriv 𝕜 j
          ((fun y => B₁ (fderiv 𝕜 f y) (g y)) + (fun y => B₂ (f y) (fderiv 𝕜 g y))) x = 0
        rw [iteratedFDeriv_add_apply (hB₁_smooth.of_le (natCast_le_infty j))
          (hB₂_smooth.of_le (natCast_le_infty j)), hterm1, hterm2, add_zero]
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply, hsum0]
      exact LinearIsometryEquiv.map_zero _

private lemma iteratedFDeriv_real_eq_complex_aux
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} :
    ∀ (j : ℕ) {x : E}, ContDiffAt ℂ (j : ℕ∞ω) f x → ∀ (v : Fin j → E),
      iteratedFDeriv ℝ j f x v = iteratedFDeriv ℂ j f x v := by
  intro j
  induction j with
  | zero =>
    intro x _ v
    simp [iteratedFDeriv_zero_apply]
  | succ j IH =>
    intro x hf v
    have hR : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
      (((hf.restrict_scalars ℝ).iteratedFDeriv_right (i := j) (m := (1 : ℕ∞ω))
        (by norm_cast; omega)).differentiableAt (by simp))
    have hC : DifferentiableAt ℂ (iteratedFDeriv ℂ j f) x :=
      ((hf.iteratedFDeriv_right (i := j) (m := (1 : ℕ∞ω))
        (by norm_cast; omega)).differentiableAt (by simp))
    rw [hR.iteratedFDeriv_succ_apply_left', hC.iteratedFDeriv_succ_apply_left']
    have hev : (fun y => iteratedFDeriv ℝ j f y (Fin.tail v)) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℂ j f y (Fin.tail v)) := by
      filter_upwards [(hf.of_le (by norm_cast; omega : (j : ℕ∞ω) ≤ ((j + 1 : ℕ) : ℕ∞ω))).eventually
        (by simp)] with y hy
      exact IH hy (Fin.tail v)
    rw [hev.fderiv_eq]
    have hgC : HasFDerivAt (fun y => iteratedFDeriv ℂ j f y (Fin.tail v))
        (fderiv ℂ (fun y => iteratedFDeriv ℂ j f y (Fin.tail v)) x) x := by
      have hdiff : DifferentiableAt ℂ (fun y => iteratedFDeriv ℂ j f y (Fin.tail v)) x :=
        (ContinuousMultilinearMap.apply ℂ (fun _ : Fin j => E) F (Fin.tail v)).differentiableAt.comp
          x hC
      exact hdiff.hasFDerivAt
    rw [(hgC.restrictScalars ℝ).fderiv]
    rfl

private lemma iteratedFDeriv_real_eq_complex
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℂ ∞ f x) (j : ℕ) (v : Fin j → E) :
    iteratedFDeriv ℝ j f x v = iteratedFDeriv ℂ j f x v :=
  iteratedFDeriv_real_eq_complex_aux j (hf.of_le (natCast_le_infty j)) v

private lemma mem_contDiffGroupoid_real_of_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : OpenPartialHomeomorph E E}
    (h : φ ∈ contDiffGroupoid ∞ 𝓘(ℂ, E)) :
    φ ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
  have h1 : ContDiffOn ℂ ∞ φ φ.source := by
    simpa [contDiffGroupoid, contDiffPregroupoid, mfld_simps] using h.1
  have h2 : ContDiffOn ℂ ∞ φ.symm φ.target := by
    simpa [contDiffGroupoid, contDiffPregroupoid, mfld_simps] using h.2
  refine ⟨?_, ?_⟩
  · simpa [contDiffGroupoid, contDiffPregroupoid, mfld_simps] using h1.restrict_scalars ℝ
  · simpa [contDiffGroupoid, contDiffPregroupoid, mfld_simps] using h2.restrict_scalars ℝ

private lemma isManifold_real_of_complex
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] :
    IsManifold 𝓘(ℝ, E) ∞ X :=
  { compatible := fun he he' =>
      mem_contDiffGroupoid_real_of_complex
        (HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℂ, E)) he he') }

private lemma contMDiffOn_real_of_complex
    {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace F Y]
    {f : X → Y} {s : Set X}
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f s) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s := by
  intro x hx
  have h := hf x hx
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, h.2.restrict_scalars ℝ⟩

private lemma chart_mem_real_maximalAtlas
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    {e : OpenPartialHomeomorph X E} (he : e ∈ maximalAtlas 𝓘(ℂ, E) ∞ X) :
    letI := isManifold_real_of_complex (E := E) (X := X)
    e ∈ maximalAtlas 𝓘(ℝ, E) ∞ X := by
  intro e' he'
  have hC := he e' he'
  exact ⟨mem_contDiffGroupoid_real_of_complex hC.1, mem_contDiffGroupoid_real_of_complex hC.2⟩

/-- Basis vectors of `Model n = (Fin n → ℂ) × ℂ` indexed by `Fin n ⊕ Unit`. -/
private def modelBasis {n : ℕ} : Fin n ⊕ Unit → Model n
  | Sum.inl i => (Pi.single i (1 : ℂ), 0)
  | Sum.inr () => (0, 1)

/-- Coordinate projections of `Model n = (Fin n → ℂ) × ℂ` indexed by `Fin n ⊕ Unit`. -/
private def modelCoord {n : ℕ} : Fin n ⊕ Unit → Model n → ℂ
  | Sum.inl i => fun y => y.1 i
  | Sum.inr () => fun y => y.2

private lemma model_eq_sum_basis {n : ℕ} (y : Model n) :
    y = ∑ a : Fin n ⊕ Unit, modelCoord a y • modelBasis a := by
  apply Prod.ext
  · funext i
    simp [modelCoord, modelBasis, Fintype.sum_sum_type, Prod.fst_sum, Finset.sum_apply,
      Pi.single_apply]
  · simp [modelCoord, modelBasis, Fintype.sum_sum_type, Prod.snd_sum]

private lemma contDiff_modelCoord {n : ℕ} (a : Fin n ⊕ Unit) :
    ContDiff ℂ ∞ (modelCoord (n := n) a) := by
  cases a with
  | inl i =>
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).contDiff.comp contDiff_fst
  | inr _ => exact contDiff_snd

/-- Parametric segment integral `y ↦ ∫ t in (0:ℝ)..1, p t • f (y₀ + (t : ℂ) • (y - y₀))` is
holomorphic (`ContDiffOn ℂ ∞`) on an open ball `Metric.ball y₀ ε` whenever `f` is holomorphic on
`Metric.ball y₀ ε` and `p` is continuous on `[0, 1]`. -/
private lemma contDiffOn_segment_integral.{u}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {y₀ : E} {ε : ℝ} :
    ∀ (m : ℕ) {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
      (p : ℝ → ℂ) (_ : ContinuousOn p (uIcc 0 1))
      (f : E → G) (_ : ContDiffOn ℂ ∞ f (Metric.ball y₀ ε)),
      ContDiffOn ℂ (m : ℕ∞ω)
        (fun y => ∫ t in (0 : ℝ)..1, p t • f (y₀ + (t : ℂ) • (y - y₀)))
        (Metric.ball y₀ ε) := by
  intro m
  induction m with
  | zero =>
    intro G _ _ _ p hp f hf
    rw [Nat.cast_zero, contDiffOn_zero]
    intro y hy
    have hball_mem : Metric.ball y₀ ε ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hball_mem
    have hrad : ∃ r, 0 < r ∧ Metric.closedBall y r ⊆ Metric.ball y₀ ε :=
      ⟨δ / 2, half_pos hδ_pos,
        (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := hrad
    have hseg : ∀ z ∈ Metric.closedBall y r, ∀ t ∈ uIcc (0 : ℝ) 1,
        y₀ + (t : ℂ) • (z - y₀) ∈ Metric.ball y₀ ε := by
      intro z hz t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hz' : z ∈ Metric.ball y₀ ε := hr_sub hz
      rw [Metric.mem_ball, dist_eq_norm] at hz' ⊢
      have hsub : y₀ + (t : ℂ) • (z - y₀) - y₀ = (t : ℂ) • (z - y₀) := by abel
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z - y₀‖ ≤ 1 * ‖z - y₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖z - y₀‖ := one_mul _
        _ < ε := hz'
    have hcont_prod : ContinuousOn
        (fun zt : E × ℝ => p zt.2 • f (y₀ + (zt.2 : ℂ) • (zt.1 - y₀)))
        (Metric.closedBall y r ×ˢ uIcc (0 : ℝ) 1) := by
      refine (hp.comp continuousOn_snd (fun _ h => h.2)).smul ?_
      refine hf.continuousOn.comp ?_ (fun zt hzt => hseg zt.1 hzt.1 zt.2 hzt.2)
      exact continuousOn_const.add
        ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.smul
          (continuousOn_fst.sub continuousOn_const))
    have hcomp_set : IsCompact (Metric.closedBall y r ×ˢ uIcc (0 : ℝ) 1) :=
      (isCompact_closedBall y r).prod isCompact_uIcc
    obtain ⟨C, hC⟩ := hcomp_set.exists_bound_of_continuousOn hcont_prod
    have hcont_at : ContinuousAt
        (fun z => ∫ t in (0 : ℝ)..1, p t • f (y₀ + (t : ℂ) • (z - y₀))) y := by
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun _ => C) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Metric.closedBall_mem_nhds y hr_pos] with z hz
        have hcz : ContinuousOn (fun t : ℝ => p t • f (y₀ + (t : ℂ) • (z - y₀)))
            (uIcc (0 : ℝ) 1) :=
          hcont_prod.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hz, ht⟩)
        exact (hcz.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [Metric.closedBall_mem_nhds y hr_pos] with z hz
        exact Filter.Eventually.of_forall fun t ht =>
          hC (z, t) ⟨hz, Set.uIoc_subset_uIcc ht⟩
      · exact Filter.Eventually.of_forall fun t ht => by
          have hct : ContinuousOn (fun z : E => p t • f (y₀ + (t : ℂ) • (z - y₀)))
              (Metric.closedBall y r) :=
            hcont_prod.comp (continuousOn_id.prodMk continuousOn_const)
              (fun z hz => ⟨hz, Set.uIoc_subset_uIcc ht⟩)
          exact hct.continuousAt (Metric.closedBall_mem_nhds y hr_pos)
    exact hcont_at.continuousWithinAt
  | succ m IH =>
    intro G _ _ _ p hp f hf
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    have hhasFDeriv : ∀ y ∈ Metric.ball y₀ ε,
        HasFDerivAt
          (fun z => ∫ t in (0 : ℝ)..1, p t • f (y₀ + (t : ℂ) • (z - y₀)))
          (∫ t in (0 : ℝ)..1, ((t : ℂ) * p t) • fderiv ℂ f (y₀ + (t : ℂ) • (y - y₀))) y := by
      intro y hy
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hy)
      let r := δ / 2
      have hr_pos : 0 < r := half_pos hδ_pos
      have hr_sub : Metric.closedBall y r ⊆ Metric.ball y₀ ε :=
        (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
      have hseg : ∀ z ∈ Metric.closedBall y r, ∀ t ∈ uIcc (0 : ℝ) 1,
          y₀ + (t : ℂ) • (z - y₀) ∈ Metric.ball y₀ ε := by
        intro z hz t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hz' : z ∈ Metric.ball y₀ ε := hr_sub hz
        rw [Metric.mem_ball, dist_eq_norm] at hz' ⊢
        have hsub : y₀ + (t : ℂ) • (z - y₀) - y₀ = (t : ℂ) • (z - y₀) := by abel
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖z - y₀‖ ≤ 1 * ‖z - y₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ = ‖z - y₀‖ := one_mul _
          _ < ε := hz'
      have hf' : ContDiffOn ℂ ∞ (fderiv ℂ f) (Metric.ball y₀ ε) :=
        hf.fderiv_of_isOpen Metric.isOpen_ball infty_add_one_le
      have hcontF : ContinuousOn
          (fun zt : E × ℝ => p zt.2 • f (y₀ + (zt.2 : ℂ) • (zt.1 - y₀)))
          (Metric.closedBall y r ×ˢ uIcc (0 : ℝ) 1) := by
        refine (hp.comp continuousOn_snd (fun _ h => h.2)).smul ?_
        refine hf.continuousOn.comp ?_ (fun zt hzt => hseg zt.1 hzt.1 zt.2 hzt.2)
        exact continuousOn_const.add
          ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.smul
            (continuousOn_fst.sub continuousOn_const))
      have hcontF' : ContinuousOn
          (fun zt : E × ℝ => ((zt.2 : ℂ) * p zt.2) • fderiv ℂ f (y₀ + (zt.2 : ℂ) • (zt.1 - y₀)))
          (Metric.closedBall y r ×ˢ uIcc (0 : ℝ) 1) := by
        refine ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
          (hp.comp continuousOn_snd (fun _ h => h.2))).smul ?_
        refine hf'.continuousOn.comp ?_ (fun zt hzt => hseg zt.1 hzt.1 zt.2 hzt.2)
        exact continuousOn_const.add
          ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.smul
            (continuousOn_fst.sub continuousOn_const))
      obtain ⟨C, hC⟩ :=
        ((isCompact_closedBall y r).prod isCompact_uIcc).exists_bound_of_continuousOn hcontF'
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
        (H := E) (E := G)
        (F' := fun z t => ((t : ℂ) * p t) • fderiv ℂ f (y₀ + (t : ℂ) • (z - y₀)))
        (s := Metric.closedBall y r) (bound := fun _ => C)
        (Metric.closedBall_mem_nhds y hr_pos) ?_ ?_ ?_ ?_
        (intervalIntegrable_const (μ := MeasureTheory.volume)) ?_
      · filter_upwards [Metric.closedBall_mem_nhds y hr_pos] with z hz
        have hcz : ContinuousOn (fun t : ℝ => p t • f (y₀ + (t : ℂ) • (z - y₀))) (uIcc 0 1) :=
          hcontF.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hz, ht⟩)
        exact (hcz.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · have hcy : ContinuousOn (fun t : ℝ => p t • f (y₀ + (t : ℂ) • (y - y₀))) (uIcc 0 1) :=
          hcontF.comp (continuousOn_const.prodMk continuousOn_id)
            (fun t ht => ⟨Metric.mem_closedBall_self hr_pos.le, ht⟩)
        exact hcy.intervalIntegrable
      · have hcy' : ContinuousOn
            (fun t : ℝ => ((t : ℂ) * p t) • fderiv ℂ f (y₀ + (t : ℂ) • (y - y₀))) (uIcc 0 1) :=
          hcontF'.comp (continuousOn_const.prodMk continuousOn_id)
            (fun t ht => ⟨Metric.mem_closedBall_self hr_pos.le, ht⟩)
        exact (hcy'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · exact Filter.Eventually.of_forall fun t ht z hz =>
          hC (z, t) ⟨hz, Set.uIoc_subset_uIcc ht⟩
      · exact Filter.Eventually.of_forall fun t ht z hz => by
          have hmem : y₀ + (t : ℂ) • (z - y₀) ∈ Metric.ball y₀ ε :=
            hseg z hz t (Set.uIoc_subset_uIcc ht)
          have hfd_f : HasFDerivAt f (fderiv ℂ f (y₀ + (t : ℂ) • (z - y₀)))
              (y₀ + (t : ℂ) • (z - y₀)) :=
            ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt
              (by simp)).hasFDerivAt
          have hlin : HasFDerivAt (fun w : E => y₀ + (t : ℂ) • (w - y₀))
              ((t : ℂ) • ContinuousLinearMap.id ℂ E) z :=
            (((hasFDerivAt_id (𝕜 := ℂ) z).sub_const y₀).const_smul (t : ℂ)).const_add y₀
          have hcomp' : HasFDerivAt (fun w : E => p t • f (y₀ + (t : ℂ) • (w - y₀)))
              (p t • (fderiv ℂ f (y₀ + (t : ℂ) • (z - y₀))).comp
                ((t : ℂ) • ContinuousLinearMap.id ℂ E)) z :=
            (hfd_f.comp z hlin).const_smul (p t)
          convert hcomp' using 1
          ext v
          change ((t : ℂ) * p t) • fderiv ℂ f (y₀ + (t : ℂ) • (z - y₀)) v =
            p t • fderiv ℂ f (y₀ + (t : ℂ) • (z - y₀)) ((t : ℂ) • v)
          rw [map_smul, smul_smul, mul_comm]
    refine ⟨fun y hy => (hhasFDeriv y hy).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have hf' : ContDiffOn ℂ ∞ (fderiv ℂ f) (Metric.ball y₀ ε) :=
      hf.fderiv_of_isOpen Metric.isOpen_ball infty_add_one_le
    have hp' : ContinuousOn (fun t : ℝ => (t : ℂ) * p t) (uIcc 0 1) :=
      Complex.continuous_ofReal.continuousOn.mul hp
    have hIH := IH (fun t : ℝ => (t : ℂ) * p t) hp' (fderiv ℂ f) hf'
    exact hIH.congr fun y hy => (hhasFDeriv y hy).fderiv

/-- Holomorphic Hadamard lemma on an open ball in `Model n`: every holomorphic function `u` on
`Metric.ball y₀ ε` satisfies `u y - u y₀ = ∑ a, (modelCoord a y - modelCoord a y₀) * g a y` for
holomorphic functions `g a` on `Metric.ball y₀ ε`. -/
private lemma holomorphic_hadamard {n : ℕ} {y₀ : Model n} {ε : ℝ}
    {u : Model n → ℂ} (hu : ContDiffOn ℂ ∞ u (Metric.ball y₀ ε)) :
    ∃ g : Fin n ⊕ Unit → Model n → ℂ,
      (∀ a, ContDiffOn ℂ ∞ (g a) (Metric.ball y₀ ε)) ∧
      ∀ y ∈ Metric.ball y₀ ε,
        u y - u y₀ = ∑ a : Fin n ⊕ Unit, (modelCoord a y - modelCoord a y₀) * g a y := by
  let g : Fin n ⊕ Unit → Model n → ℂ := fun a y =>
    ∫ t in (0 : ℝ)..1, (1 : ℂ) • (fderiv ℂ u (y₀ + (t : ℂ) • (y - y₀)) (modelBasis a))
  refine ⟨g, fun a => ?_, fun y hy => ?_⟩
  · rw [contDiffOn_infty]
    intro m
    have hfa : ContDiffOn ℂ ∞ (fun z => fderiv ℂ u z (modelBasis a)) (Metric.ball y₀ ε) :=
      (ContinuousLinearMap.apply ℂ ℂ (modelBasis a)).contDiff.comp_contDiffOn
        (hu.fderiv_of_isOpen Metric.isOpen_ball infty_add_one_le)
    exact contDiffOn_segment_integral m (fun _ => (1 : ℂ)) continuousOn_const _ hfa
  · have hseg : ∀ t ∈ uIcc (0 : ℝ) 1, y₀ + (t : ℂ) • (y - y₀) ∈ Metric.ball y₀ ε := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have hsub : y₀ + (t : ℂ) • (y - y₀) - y₀ = (t : ℂ) • (y - y₀) := by abel
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖y - y₀‖ ≤ 1 * ‖y - y₀‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖y - y₀‖ := one_mul _
        _ < ε := hy
    have hftc : ∫ t in (0 : ℝ)..1, fderiv ℂ u (y₀ + (t : ℂ) • (y - y₀)) (y - y₀) =
        u y - u y₀ := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => u (y₀ + (s : ℂ) • (y - y₀)))
            (fderiv ℂ u (y₀ + (t : ℂ) • (y - y₀)) (y - y₀)) t := by
        intro t ht
        have hmem := hseg t ht
        have hu_at : HasFDerivAt u ((fderiv ℂ u (y₀ + (t : ℂ) • (y - y₀))).restrictScalars ℝ)
            (y₀ + (t : ℂ) • (y - y₀)) :=
          (((hu.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt
            (by simp)).hasFDerivAt).restrictScalars ℝ
        have hpath : HasDerivAt (fun s : ℝ => y₀ + (s : ℂ) • (y - y₀)) (y - y₀) t := by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
            Complex.ofRealCLM.hasDerivAt
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • (y - y₀)) ((1 : ℂ) • (y - y₀)) t :=
            h1.smul_const (y - y₀)
          simpa using h2.const_add y₀
        exact hu_at.comp_hasDerivAt t hpath
      have hcont_d : ContinuousOn (fun t : ℝ => fderiv ℂ u (y₀ + (t : ℂ) • (y - y₀)) (y - y₀))
          (uIcc (0 : ℝ) 1) := by
        have hfd := (hu.fderiv_of_isOpen Metric.isOpen_ball infty_add_one_le).continuousOn
        have h1 : ContinuousOn (fun t : ℝ => fderiv ℂ u (y₀ + (t : ℂ) • (y - y₀)))
            (uIcc (0 : ℝ) 1) :=
          hfd.comp (continuousOn_const.add
            (Complex.continuous_ofReal.continuousOn.smul continuousOn_const)) hseg
        exact (ContinuousLinearMap.apply ℂ ℂ (y - y₀)).continuous.comp_continuousOn h1
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d.intervalIntegrable
      simpa using h
    rw [← hftc]
    have hlin : ∀ t : ℝ,
        fderiv ℂ u (y₀ + (t : ℂ) • (y - y₀)) (y - y₀) =
          ∑ a : Fin n ⊕ Unit,
            (modelCoord a y - modelCoord a y₀) *
              fderiv ℂ u (y₀ + (t : ℂ) • (y - y₀)) (modelBasis a) := by
      intro t
      conv_lhs => arg 2; rw [model_eq_sum_basis (y - y₀)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_eq_mul]
      cases a <;> rfl
    simp_rw [hlin]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [g, intervalIntegral.integral_const_mul]
    · intro a _
      have hfd := (hu.fderiv_of_isOpen Metric.isOpen_ball infty_add_one_le).continuousOn
      have h1 : ContinuousOn (fun t : ℝ => fderiv ℂ u (y₀ + (t : ℂ) • (y - y₀))) (uIcc 0 1) :=
        hfd.comp (continuousOn_const.add
          (Complex.continuous_ofReal.continuousOn.smul continuousOn_const)) hseg
      exact (continuousOn_const.mul
        ((ContinuousLinearMap.apply ℂ ℂ (modelBasis a)).continuous.comp_continuousOn
          h1)).intervalIntegrable

private lemma contDiffAt_hol_chart {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {U : Set X} {f : X → ℂ} (hU : IsOpen U) (hf : IsHolOn n U f)
    {e : OpenPartialHomeomorph X (Model n)} (he : e ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X)
    {x : X} (hxU : x ∈ U) (hxe : x ∈ e.source) :
    ContDiffAt ℂ ∞ (f ∘ e.symm) (e x) := by
  have hca : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, ℂ) ∞ f (e.symm (e x)) := by
    rw [e.left_inv hxe]
    exact (hf x hxU).contMDiffAt (hU.mem_nhds hxU)
  have he_inv : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hxe)
  exact contMDiffAt_iff_contDiffAt.mp (hca.comp (e x) he_inv)

private lemma contDiffAt_chart_trans_hol {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {e₁ e₂ : OpenPartialHomeomorph X (Model n)}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X) (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X)
    {x : X} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    ContDiffAt ℂ ∞ (e₂ ∘ e₁.symm) (e₁ x) := by
  have he₂_m : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ e₂ (e₁.symm (e₁ x)) := by
    rw [e₁.left_inv hx₁]
    exact contMDiffAt_of_mem_maximalAtlas he₂ hx₂
  have he₁_inv : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ e₁.symm (e₁ x) :=
    contMDiffAt_symm_of_mem_maximalAtlas he₁ (e₁.map_source hx₁)
  exact contMDiffAt_iff_contDiffAt.mp (he₂_m.comp (e₁ x) he₁_inv)

private lemma isHolNearD_of_isHolOn {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {U : Set X} (hU : IsOpen U) {f : X → ℂ}
    (hf : IsHolOn n U f) : IsHolNearD D U f :=
  ⟨U, Subset.rfl, hU, Set.inter_subset_left, hf⟩

private lemma isHolNearD_const {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {U : Set X} (hU : IsOpen U) (c : ℂ) :
    IsHolNearD D U (fun _ => c) :=
  isHolNearD_of_isHolOn hU contMDiffOn_const

private lemma isHolNearD_add {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {U : Set X} {f g : X → ℂ}
    (hf : IsHolNearD D U f) (hg : IsHolNearD D U g) : IsHolNearD D U (fun x => f x + g x) := by
  obtain ⟨U₁, h1, ho1, hd1, hf1⟩ := hf
  obtain ⟨U₂, h2, ho2, hd2, hg2⟩ := hg
  exact ⟨U₁ ∩ U₂, Set.inter_subset_left.trans h1, ho1.inter ho2, Set.subset_inter hd1 hd2,
    (hf1.mono Set.inter_subset_left).add (hg2.mono Set.inter_subset_right)⟩

private lemma isHolNearD_sub {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {U : Set X} {f g : X → ℂ}
    (hf : IsHolNearD D U f) (hg : IsHolNearD D U g) : IsHolNearD D U (fun x => f x - g x) := by
  obtain ⟨U₁, h1, ho1, hd1, hf1⟩ := hf
  obtain ⟨U₂, h2, ho2, hd2, hg2⟩ := hg
  exact ⟨U₁ ∩ U₂, Set.inter_subset_left.trans h1, ho1.inter ho2, Set.subset_inter hd1 hd2,
    (hf1.mono Set.inter_subset_left).sub (hg2.mono Set.inter_subset_right)⟩

private lemma isHolNearD_mul {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {U : Set X} {f g : X → ℂ}
    (hf : IsHolNearD D U f) (hg : IsHolNearD D U g) : IsHolNearD D U (fun x => f x * g x) := by
  obtain ⟨U₁, h1, ho1, hd1, hf1⟩ := hf
  obtain ⟨U₂, h2, ho2, hd2, hg2⟩ := hg
  exact ⟨U₁ ∩ U₂, Set.inter_subset_left.trans h1, ho1.inter ho2, Set.subset_inter hd1 hd2,
    (hf1.mono Set.inter_subset_left).mul (hg2.mono Set.inter_subset_right)⟩

private lemma isHolNearD_mono {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {U U' : Set X} (hU' : IsOpen U') (hsub : U' ⊆ U)
    {f : X → ℂ} (hf : IsHolNearD D U f) : IsHolNearD D U' f := by
  obtain ⟨W, hW, hoW, hdW, hfW⟩ := hf
  exact ⟨W ∩ U', Set.inter_subset_right, hoW.inter hU',
    fun x hx => ⟨hdW ⟨hsub hx.1, hx.2⟩, hx.1⟩, hfW.mono Set.inter_subset_left⟩

private lemma isHolNearD_sum {n : ℕ} {X ι : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {U : Set X} (hU : IsOpen U)
    (S : Finset ι) {f : ι → X → ℂ} (hf : ∀ a ∈ S, IsHolNearD D U (f a)) :
    IsHolNearD D U (fun x => ∑ a ∈ S, f a x) := by
  induction S using Finset.induction_on with
  | empty => simpa using isHolNearD_const (D := D) hU 0
  | @insert a S ha IH =>
    have h1 := isHolNearD_add (hf a (Finset.mem_insert_self a S))
      (IH fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have heq : (fun x => ∑ b ∈ insert a S, f b x) = fun x => f a x + ∑ b ∈ S, f b x := by
      funext x; exact Finset.sum_insert ha
    rwa [heq]

private lemma isHolNearD_comp_hol {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    {DX : SmoothComplexDivisor n X} {DN : SmoothComplexDivisor n N}
    {U : Set X} {V : Set N} (hU : IsOpen U) {H : X → N}
    (hH : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H U) (hmaps : MapsTo H U V)
    (hmapsD : MapsTo H (U ∩ DX.carrier) DN.carrier)
    {h : N → ℂ} (hh : IsHolNearD DN V h) : IsHolNearD DX U (h ∘ H) := by
  obtain ⟨V', hV', hoV', hdV', hh'⟩ := hh
  refine ⟨U ∩ H ⁻¹' V', Set.inter_subset_left, hH.continuousOn.isOpen_inter_preimage hU hoV',
    fun q hq => ⟨hq.1, hdV' ⟨hmaps hq.1, hmapsD hq⟩⟩,
    hh'.comp (hH.mono Set.inter_subset_left) (fun _ hq => hq.2)⟩

private lemma contDiffAt_holNearD_chart {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {U : Set X} {f : X → ℂ} (hf : IsHolNearD D U f)
    {e : OpenPartialHomeomorph X (Model n)} (he : e ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X)
    {x : X} (hx : x ∈ U ∩ D.carrier) (hxe : x ∈ e.source) :
    ContDiffAt ℂ ∞ (f ∘ e.symm) (e x) := by
  obtain ⟨U', _, hoU', hdU', hf'⟩ := hf
  exact contDiffAt_hol_chart hoU' hf' he (hdU' hx) hxe

/-- Generic algebraic pullback lemma: any `ℂ`-algebra pullback satisfying the axioms of
`InfNbhdIso.pull` (or `InfNbhdIso.push`) agrees modulo order `k` with composition along the
holomorphic map `H` determined by the coordinate images. -/
private lemma algPull_eq_comp {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (DX : SmoothComplexDivisor n X) (DN : SmoothComplexDivisor n N)
    (zSec : X → N) (hzSec_maps : MapsTo zSec DX.carrier DN.carrier)
    (k : ℕ) (pull : Set X → Set N → (N → ℂ) → (X → ℂ))
    (hpull_hol : ∀ U V h, (IsOpen U ∧ IsOpen V ∧ zSec '' (U ∩ DX.carrier) = V ∩ DN.carrier) →
      IsHolNearD DN V h → IsHolNearD DX U (pull U V h))
    (hpull_congr : ∀ U V h₁ h₂, (IsOpen U ∧ IsOpen V ∧ zSec '' (U ∩ DX.carrier) = V ∩ DN.carrier) →
      IsHolNearD DN V h₁ → IsHolNearD DN V h₂ → EqModOrder DN k V h₁ h₂ →
      EqModOrder DX k U (pull U V h₁) (pull U V h₂))
    (hpull_const : ∀ U V (c : ℂ),
      (IsOpen U ∧ IsOpen V ∧ zSec '' (U ∩ DX.carrier) = V ∩ DN.carrier) →
      EqModOrder DX k U (pull U V (fun _ => c)) (fun _ => c))
    (hpull_add : ∀ U V h₁ h₂, (IsOpen U ∧ IsOpen V ∧ zSec '' (U ∩ DX.carrier) = V ∩ DN.carrier) →
      IsHolNearD DN V h₁ → IsHolNearD DN V h₂ →
      EqModOrder DX k U (pull U V (fun y => h₁ y + h₂ y))
        (fun x => pull U V h₁ x + pull U V h₂ x))
    (hpull_mul : ∀ U V h₁ h₂, (IsOpen U ∧ IsOpen V ∧ zSec '' (U ∩ DX.carrier) = V ∩ DN.carrier) →
      IsHolNearD DN V h₁ → IsHolNearD DN V h₂ →
      EqModOrder DX k U (pull U V (fun y => h₁ y * h₂ y))
        (fun x => pull U V h₁ x * pull U V h₂ x))
    (hpull_restrict : ∀ U U' V V' h,
      (IsOpen U ∧ IsOpen V ∧ zSec '' (U ∩ DX.carrier) = V ∩ DN.carrier) →
      (IsOpen U' ∧ IsOpen V' ∧ zSec '' (U' ∩ DX.carrier) = V' ∩ DN.carrier) →
      U' ⊆ U → V' ⊆ V → IsHolNearD DN V h → EqModOrder DX k U' (pull U' V' h) (pull U V h))
    {eX : OpenPartialHomeomorph X (Model n)} {eN : OpenPartialHomeomorph N (Model n)}
    (heX : eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X)
    (heN : eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N)
    {Ux : Set X} {Vx : Set N}
    (hcompat : IsOpen Ux ∧ IsOpen Vx ∧ zSec '' (Ux ∩ DX.carrier) = Vx ∩ DN.carrier)
    (hUx : Ux ⊆ eX.source) (hVx : Vx ⊆ eN.source)
    {H : X → N} (hH_maps : MapsTo H Ux Vx)
    (hH_hol : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H Ux)
    (hH_fix : ∀ q ∈ Ux ∩ DX.carrier, H q = zSec q)
    (hH_coords : ∀ a : Fin n ⊕ Unit,
      EqModOrder DX k Ux (pull Ux Vx (fun r => modelCoord a (eN r)))
        (fun q => modelCoord a (eN (H q))))
    {h : N → ℂ} (hh : IsHolNearD DN Vx h) :
    EqModOrder DX k Ux (pull Ux Vx h) (h ∘ H) := by
  intro x hx e he hxe
  have hH_mapsD : MapsTo H (Ux ∩ DX.carrier) DN.carrier := fun q hq => by
    rw [hH_fix q hq]; exact hzSec_maps hq.2
  -- It suffices to prove vanishing at `x` in the chart `eX`, then transfer to `e`.
  suffices hsuff : ∀ j < k,
      iteratedFDeriv ℂ j ((fun q => pull Ux Vx h q - h (H q)) ∘ eX.symm) (eX x) = 0 by
    have hdiff_hol : IsHolNearD DX Ux (fun q => pull Ux Vx h q - h (H q)) :=
      isHolNearD_sub (hpull_hol Ux Vx h hcompat hh)
        (isHolNearD_comp_hol hcompat.1 hH_hol hH_maps hH_mapsD hh)
    have h1 : ContDiffAt ℂ ∞ ((fun q => pull Ux Vx h q - h (H q)) ∘ eX.symm) (eX x) :=
      contDiffAt_holNearD_chart hdiff_hol heX hx (hUx hx.1)
    have htr : ContDiffAt ℂ ∞ (eX ∘ e.symm) (e x) :=
      contDiffAt_chart_trans_hol he heX hxe (hUx hx.1)
    have hev : ((fun q => pull Ux Vx h q - (h ∘ H) q) ∘ e.symm) =ᶠ[𝓝 (e x)]
        (((fun q => pull Ux Vx h q - h (H q)) ∘ eX.symm) ∘ (eX ∘ e.symm)) := by
      have hmem : e x ∈ (e.symm.trans eX).source := by
        refine ⟨e.map_source hxe, ?_⟩
        simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm, e.left_inv hxe]
        exact hUx hx.1
      filter_upwards [(e.symm.trans eX).open_source.mem_nhds hmem] with y hy
      have hy2 : e.symm y ∈ eX.source := hy.2
      simp only [Function.comp_def, eX.left_inv hy2]
    intro j hj
    rw [(hev.iteratedFDeriv ℂ j).eq_of_nhds]
    have hx_eq : (eX ∘ e.symm) (e x) = eX x := by simp [e.left_inv hxe]
    exact iteratedFDeriv_comp_const_zero htr (by rw [hx_eq]; exact h1)
      (by rw [hx_eq]; exact hsuff) j hj
  -- Now prove vanishing at `x` in chart `eX` by Hadamard decomposition of `h ∘ eN.symm` on a ball
  -- around `y₀ = eN (zSec x)` contained in `V_hol ⊆ Vx` where `h` is genuinely holomorphic!
  obtain ⟨V_hol, hVhol_sub, hVhol_open, hVDN_sub, hh_on⟩ := hh
  have hxV : zSec x ∈ Vx := by
    have : zSec x ∈ zSec '' (Ux ∩ DX.carrier) := ⟨x, hx, rfl⟩
    rw [hcompat.2.2] at this
    exact this.1
  have hxVhol : zSec x ∈ V_hol := hVDN_sub ⟨hxV, hzSec_maps hx.2⟩
  have hy₀_mem : eN (zSec x) ∈ eN.target ∩ eN.symm ⁻¹' V_hol := by
    refine ⟨eN.map_source (hVx hxV), ?_⟩
    simp only [Set.mem_preimage, eN.left_inv (hVx hxV)]
    exact hxVhol
  have hopen_B : IsOpen (eN.target ∩ eN.symm ⁻¹' V_hol) :=
    eN.continuousOn_symm.isOpen_inter_preimage eN.open_target hVhol_open
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen_B _ hy₀_mem
  let y₀ : Model n := eN (zSec x)
  let V' : Set N := eN.symm '' Metric.ball y₀ ε
  have hV'_open : IsOpen V' := by
    have heq : V' = eN.source ∩ eN ⁻¹' Metric.ball y₀ ε := by
      ext r
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨eN.map_target (hε_sub hy).1, ?_⟩
        simp only [Set.mem_preimage, eN.right_inv (hε_sub hy).1]
        exact hy
      · rintro ⟨hr1, hr2⟩
        exact ⟨eN r, hr2, eN.left_inv hr1⟩
    rw [heq]
    exact eN.continuousOn.isOpen_inter_preimage eN.open_source Metric.isOpen_ball
  have hV'_sub_Vhol : V' ⊆ V_hol := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hε_sub hy).2
  have hV'_sub_Vx : V' ⊆ Vx := hV'_sub_Vhol.trans hVhol_sub
  have hV'_sub_eN : V' ⊆ eN.source := hV'_sub_Vx.trans hVx
  -- Compatible open `U' ⊆ Ux` around `x` mapping into `V'` under both `zSec` and `H`.
  let U' : Set X := Ux ∩ H ⁻¹' V'
  have hU'_open : IsOpen U' :=
    hH_hol.continuousOn.isOpen_inter_preimage hcompat.1 hV'_open
  have hU'_sub : U' ⊆ Ux := Set.inter_subset_left
  have hxU' : x ∈ U' := by
    refine ⟨hx.1, ?_⟩
    simp only [Set.mem_preimage, hH_fix x hx]
    exact ⟨y₀, Metric.mem_ball_self hε_pos, eN.left_inv (hVx hxV)⟩
  have hcompat' : IsOpen U' ∧ IsOpen V' ∧ zSec '' (U' ∩ DX.carrier) = V' ∩ DN.carrier := by
    refine ⟨hU'_open, hV'_open, ?_⟩
    ext r
    constructor
    · rintro ⟨q, ⟨⟨hqU, hqH⟩, hqD⟩, rfl⟩
      simp only [Set.mem_preimage, hH_fix q ⟨hqU, hqD⟩] at hqH
      exact ⟨hqH, hzSec_maps hqD⟩
    · rintro ⟨hrV', hrDN⟩
      have hrV : r ∈ Vx ∩ DN.carrier := ⟨hV'_sub_Vx hrV', hrDN⟩
      rw [← hcompat.2.2] at hrV
      obtain ⟨q, ⟨hqU, hqD⟩, rfl⟩ := hrV
      refine ⟨q, ⟨⟨hqU, ?_⟩, hqD⟩, rfl⟩
      simp only [Set.mem_preimage, hH_fix q ⟨hqU, hqD⟩]
      exact hrV'
  -- Key claim by induction on `r ≤ k`: for EVERY holomorphic `u` on `V'`,
  -- `pull U' V' u - u ∘ H` vanishes to order `r` at `x` in chart `eX`!
  have hind : ∀ r ≤ k, ∀ u : N → ℂ, IsHolOn n V' u →
      ∀ j < r, iteratedFDeriv ℂ j ((fun q => pull U' V' u q - u (H q)) ∘ eX.symm) (eX x) = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ _ _ j hj
      exact absurd hj (Nat.not_lt_zero j)
    | succ r IH =>
      intro hrk u hu
      have hu_ball : ContDiffOn ℂ ∞ (u ∘ eN.symm) (Metric.ball y₀ ε) := by
        intro y hy
        have hmemV' : eN.symm y ∈ V' := ⟨y, hy, rfl⟩
        have hua : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, ℂ) ∞ u (eN.symm y) :=
          (hu (eN.symm y) hmemV').contMDiffAt (hV'_open.mem_nhds hmemV')
        have heN_inv : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eN.symm y :=
          contMDiffAt_symm_of_mem_maximalAtlas heN (hε_sub hy).1
        exact (contMDiffAt_iff_contDiffAt.mp (hua.comp y heN_inv)).contDiffWithinAt
      obtain ⟨g, hg_hol, hg_eq⟩ := holomorphic_hadamard hu_ball
      let gN : Fin n ⊕ Unit → N → ℂ := fun a r => g a (eN r)
      have hgN_hol : ∀ a, IsHolOn n V' (gN a) := by
        intro a r hr
        have hmem : eN r ∈ Metric.ball y₀ ε := by
          obtain ⟨y, hy, rfl⟩ := hr
          rw [eN.right_inv (hε_sub hy).1]; exact hy
        have hga := (hg_hol a).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)
        have heN_m : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eN r :=
          contMDiffAt_of_mem_maximalAtlas heN (hV'_sub_eN hr)
        exact (hga.contMDiffAt.comp r heN_m).contMDiffWithinAt
      let coordDiff : Fin n ⊕ Unit → N → ℂ := fun a r => modelCoord a (eN r) - modelCoord a y₀
      have hcoord_hol : ∀ a, IsHolOn n V' (coordDiff a) := by
        intro a r hr
        have heN_m : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eN r :=
          contMDiffAt_of_mem_maximalAtlas heN (hV'_sub_eN hr)
        exact (((contDiff_modelCoord a).contDiffAt.contMDiffAt.comp r heN_m).sub
          contMDiffAt_const).contMDiffWithinAt
      -- Identity on `V'`: `u r = u (zSec x) + ∑ a, coordDiff a r * gN a r`.
      have hu_eq : EqModOrder DN k V' u
          (fun r => u (zSec x) + ∑ a : Fin n ⊕ Unit, coordDiff a r * gN a r) := by
        intro z hz e' he' hze' j _
        have hev : (fun q => u q - (u (zSec x) +
            ∑ a : Fin n ⊕ Unit, coordDiff a q * gN a q)) ∘ e'.symm =ᶠ[𝓝 (e' z)]
            fun _ => (0 : ℂ) := by
          have hmem : e' z ∈ e'.target ∩ e'.symm ⁻¹' V' := by
            refine ⟨e'.map_source hze', ?_⟩
            simp only [Set.mem_preimage, e'.left_inv hze']
            exact hz.1
          have hopen : IsOpen (e'.target ∩ e'.symm ⁻¹' V') :=
            e'.continuousOn_symm.isOpen_inter_preimage e'.open_target hV'_open
          filter_upwards [hopen.mem_nhds hmem] with y hy
          have hqV' : e'.symm y ∈ V' := hy.2
          obtain ⟨w, hw, hweq⟩ := hqV'
          have h1 := hg_eq w hw
          have h2 : eN (e'.symm y) = w := by rw [← hweq, eN.right_inv (hε_sub hw).1]
          have h3 : u (e'.symm y) = (u ∘ eN.symm) w := by simp [← hweq]
          have h4 : u (zSec x) = (u ∘ eN.symm) y₀ := by
            simp [y₀, eN.left_inv (hVx hxV)]
          simp only [Function.comp_def, coordDiff, gN, h2, h3, h4]
          rw [sub_eq_zero, ← sub_eq_iff_eq_add']
          exact h1
        rw [(hev.iteratedFDeriv ℂ j).eq_of_nhds]
        exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℂ) (E := Model n) (F := ℂ) (n := j)) (e' z)
      -- Pull back this algebraic identity via `pull U' V'`!
      let sumTerm : N → ℂ := fun r => ∑ a : Fin n ⊕ Unit, coordDiff a r * gN a r
      have hsum_hol : IsHolOn n V' sumTerm := by
        intro r hr
        exact (ContMDiffWithinAt.sum fun a _ =>
          (hcoord_hol a r hr).mul (hgN_hol a r hr))
      have hpull_u := hpull_congr U' V' u (fun r => u (zSec x) + sumTerm r)
        hcompat' (isHolNearD_of_isHolOn hV'_open hu)
        (isHolNearD_of_isHolOn hV'_open (contMDiffOn_const.add hsum_hol)) hu_eq
      have hpull_add_u := hpull_add U' V' (fun _ => u (zSec x)) sumTerm hcompat'
        (isHolNearD_const hV'_open _) (isHolNearD_of_isHolOn hV'_open hsum_hol)
      have hpull_c := hpull_const U' V' (u (zSec x)) hcompat'
      -- Pull back the finite sum `∑ a, coordDiff a * gN a` term by term!
      have hpull_sum : ∀ (S : Finset (Fin n ⊕ Unit)),
          EqModOrder DX k U'
            (pull U' V' (fun r => ∑ a ∈ S, coordDiff a r * gN a r))
            (fun q => ∑ a ∈ S, pull U' V' (coordDiff a) q * pull U' V' (gN a) q) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          simpa using hpull_const U' V' 0 hcompat'
        | @insert a S ha IHS =>
          have hS_hol : IsHolOn n V' (fun r => ∑ b ∈ S, coordDiff b r * gN b r) :=
            fun r hr => ContMDiffWithinAt.sum fun b _ =>
              (hcoord_hol b r hr).mul (hgN_hol b r hr)
          have ha_hol : IsHolOn n V' (fun r => coordDiff a r * gN a r) :=
            (hcoord_hol a).mul (hgN_hol a)
          have h1 := hpull_add U' V' (fun r => coordDiff a r * gN a r)
            (fun r => ∑ b ∈ S, coordDiff b r * gN b r) hcompat'
            (isHolNearD_of_isHolOn hV'_open ha_hol) (isHolNearD_of_isHolOn hV'_open hS_hol)
          have h2 := hpull_mul U' V' (coordDiff a) (gN a) hcompat'
            (isHolNearD_of_isHolOn hV'_open (hcoord_hol a))
            (isHolNearD_of_isHolOn hV'_open (hgN_hol a))
          intro z hz e' he' hze' j hj
          have hcongr_ins : (fun r => ∑ b ∈ insert a S, coordDiff b r * gN b r) =
              fun r => coordDiff a r * gN a r + ∑ b ∈ S, coordDiff b r * gN b r := by
            funext r; exact Finset.sum_insert ha
          rw [hcongr_ins]
          have hsmooth_all : ∀ f : X → ℂ, IsHolNearD DX U' f →
              ContDiffAt ℂ ∞ (f ∘ e'.symm) (e' z) := fun f hf =>
            contDiffAt_holNearD_chart hf he' hz hze'
          have h_s1 := hsmooth_all _ (hpull_hol U' V' _ hcompat'
            (isHolNearD_of_isHolOn hV'_open (ha_hol.add hS_hol)))
          have h_s2 := hsmooth_all _ (hpull_hol U' V' _ hcompat'
            (isHolNearD_of_isHolOn hV'_open ha_hol))
          have h_s3 := hsmooth_all _ (hpull_hol U' V' _ hcompat'
            (isHolNearD_of_isHolOn hV'_open hS_hol))
          have h_s4 := hsmooth_all _ (isHolNearD_mul
            (hpull_hol U' V' _ hcompat' (isHolNearD_of_isHolOn hV'_open (hcoord_hol a)))
            (hpull_hol U' V' _ hcompat' (isHolNearD_of_isHolOn hV'_open (hgN_hol a))))
          have h_s5 : ContDiffAt ℂ ∞
              ((fun q => ∑ b ∈ S, pull U' V' (coordDiff b) q * pull U' V' (gN b) q) ∘
                e'.symm) (e' z) :=
            hsmooth_all _ (isHolNearD_sum hU'_open S fun b _ =>
              isHolNearD_mul
                (hpull_hol U' V' _ hcompat' (isHolNearD_of_isHolOn hV'_open (hcoord_hol b)))
                (hpull_hol U' V' _ hcompat' (isHolNearD_of_isHolOn hV'_open (hgN_hol b))))
          have hA := (iteratedFDeriv_eq_of_sub_eq_zero h_s1 (h_s2.add h_s3) (j := j)).mp
            (h1 z hz e' he' hze' j hj)
          have hB := (iteratedFDeriv_eq_of_sub_eq_zero h_s2 h_s4 (j := j)).mp
            (h2 z hz e' he' hze' j hj)
          have hC := (iteratedFDeriv_eq_of_sub_eq_zero h_s3 h_s5 (j := j)).mp
            (IHS z hz e' he' hze' j hj)
          have h_s6 : ContDiffAt ℂ ∞
              ((fun q => ∑ b ∈ insert a S,
                pull U' V' (coordDiff b) q * pull U' V' (gN b) q) ∘ e'.symm) (e' z) := by
            have : (fun q => ∑ b ∈ insert a S,
                pull U' V' (coordDiff b) q * pull U' V' (gN b) q) =
                fun q => pull U' V' (coordDiff a) q * pull U' V' (gN a) q +
                  ∑ b ∈ S, pull U' V' (coordDiff b) q * pull U' V' (gN b) q := by
              funext q; exact Finset.sum_insert ha
            rw [this]; exact h_s4.add h_s5
          refine (iteratedFDeriv_eq_of_sub_eq_zero h_s1 h_s6 (j := j)).mpr ?_
          have h_ins_eq : ((fun q => ∑ b ∈ insert a S,
              pull U' V' (coordDiff b) q * pull U' V' (gN b) q) ∘ e'.symm) =
              ((fun q => pull U' V' (coordDiff a) q * pull U' V' (gN a) q) ∘ e'.symm) +
              ((fun q => ∑ b ∈ S, pull U' V' (coordDiff b) q * pull U' V' (gN b) q) ∘
                e'.symm) := by
            funext y; exact Finset.sum_insert ha
          rw [h_ins_eq, hA]
          change iteratedFDeriv ℂ j
            (((pull U' V' fun r => coordDiff a r * gN a r) ∘ e'.symm) +
              ((pull U' V' fun r => ∑ b ∈ S, coordDiff b r * gN b r) ∘ e'.symm)) (e' z) = _
          rw [iteratedFDeriv_add_apply (h_s2.of_le (natCast_le_infty j))
              (h_s3.of_le (natCast_le_infty j)),
            iteratedFDeriv_add_apply (h_s4.of_le (natCast_le_infty j))
              (h_s5.of_le (natCast_le_infty j)), hB, hC]
      -- Now evaluate at `x` in chart `eX` for every `j < r + 1`!
      intro j hj
      have hjk : j < k := lt_of_lt_of_le hj hrk
      have hsmooth_U' : ∀ f : X → ℂ, IsHolNearD DX U' f →
          ContDiffAt ℂ ∞ (f ∘ eX.symm) (eX x) := fun f hf =>
        contDiffAt_holNearD_chart hf heX ⟨hxU', hx.2⟩ (hUx hx.1)
      -- Step 1: `pull U' V' (coordDiff a) ≡ coordDiff a ∘ H` modulo order `k` at `x`!
      have hcoord_eq : ∀ a, ∀ i < k,
          iteratedFDeriv ℂ i
            ((fun q => pull U' V' (coordDiff a) q - coordDiff a (H q)) ∘ eX.symm) (eX x) = 0 := by
        intro a i hi
        have h_c_hol : IsHolOn n Vx (fun r => modelCoord a (eN r)) := by
          intro r hr
          have heN_m : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eN r :=
            contMDiffAt_of_mem_maximalAtlas heN (hVx hr)
          exact ((contDiff_modelCoord a).contDiffAt.contMDiffAt.comp r heN_m).contMDiffWithinAt
        have hrestr := hpull_restrict Ux U' Vx V' (fun r => modelCoord a (eN r))
          hcompat hcompat' hU'_sub hV'_sub_Vx (isHolNearD_of_isHolOn hcompat.2.1 h_c_hol)
        have hsub_eq : EqModOrder DX k U' (pull U' V' (coordDiff a))
            (fun q => pull U' V' (fun r => modelCoord a (eN r)) q - modelCoord a y₀) := by
          have h1 := hpull_add U' V' (fun r => modelCoord a (eN r))
            (fun _ => -modelCoord a y₀) hcompat'
            (isHolNearD_of_isHolOn hV'_open (h_c_hol.mono hV'_sub_Vx))
            (isHolNearD_const hV'_open _)
          have h2 := hpull_const U' V' (-modelCoord a y₀) hcompat'
          intro z hz e' he' hze' m hm
          have hA := h1 z hz e' he' hze' m hm
          have hB := h2 z hz e' he' hze' m hm
          have hsm : ∀ f : X → ℂ, IsHolNearD DX U' f → ContDiffAt ℂ ∞ (f ∘ e'.symm) (e' z) :=
            fun f hf => contDiffAt_holNearD_chart hf he' hz hze'
          have hcd_eq : coordDiff a = fun r => modelCoord a (eN r) + -modelCoord a y₀ := by
            funext r; simp [coordDiff, sub_eq_add_neg]
          rw [hcd_eq]
          have hs1 := hsm _ (hpull_hol U' V' _ hcompat'
            (isHolNearD_of_isHolOn hV'_open
              ((h_c_hol.mono hV'_sub_Vx).add (contMDiffOn_const (c := -modelCoord a y₀)))))
          have hs2 := hsm _ (hpull_hol U' V' _ hcompat'
            (isHolNearD_of_isHolOn hV'_open (h_c_hol.mono hV'_sub_Vx)))
          have hs3 := hsm _ (hpull_hol U' V' _ hcompat'
            (isHolNearD_const hV'_open (-modelCoord a y₀)))
          have hA' := (iteratedFDeriv_eq_of_sub_eq_zero hs1 (hs2.add hs3) (j := m)).mp hA
          have hB' := (iteratedFDeriv_eq_of_sub_eq_zero hs3 contDiffAt_const (j := m)).mp hB
          refine (iteratedFDeriv_eq_of_sub_eq_zero hs1 (hs2.sub contDiffAt_const) (j := m)).mpr ?_
          rw [hA']
          change iteratedFDeriv ℂ m
            ((pull U' V' (fun r => modelCoord a (eN r)) ∘ e'.symm) +
              (pull U' V' (fun _ => -modelCoord a y₀) ∘ e'.symm)) (e' z) =
            iteratedFDeriv ℂ m
              ((pull U' V' (fun r => modelCoord a (eN r)) ∘ e'.symm) -
                fun _ => modelCoord a y₀) (e' z)
          rw [iteratedFDeriv_add_apply (hs2.of_le (natCast_le_infty m))
              (hs3.of_le (natCast_le_infty m)),
            iteratedFDeriv_sub_apply (hs2.of_le (natCast_le_infty m))
              (contDiffAt_const.of_le (natCast_le_infty m)),
            hB']
          have hneg : iteratedFDeriv ℂ m (fun _ : Model n => -modelCoord a y₀) (e' z) =
              -iteratedFDeriv ℂ m (fun _ : Model n => modelCoord a y₀) (e' z) := by
            change iteratedFDeriv ℂ m (-(fun _ : Model n => modelCoord a y₀)) (e' z) = _
            exact iteratedFDeriv_neg_apply
          rw [hneg, sub_eq_add_neg]
        have hs1 := hsmooth_U' _ (hpull_hol U' V' _ hcompat'
          (isHolNearD_of_isHolOn hV'_open (hcoord_hol a)))
        have hs2 := hsmooth_U' _ (hpull_hol U' V' _ hcompat'
          (isHolNearD_of_isHolOn hV'_open (h_c_hol.mono hV'_sub_Vx)))
        have hs3 := hsmooth_U' _ (isHolNearD_mono hU'_open hU'_sub
          (hpull_hol Ux Vx _ hcompat (isHolNearD_of_isHolOn hcompat.2.1 h_c_hol)))
        have hs4 := hsmooth_U' _ (isHolNearD_of_isHolOn hU'_open
          ((h_c_hol.comp hH_hol hH_maps).mono hU'_sub))
        have hA := (iteratedFDeriv_eq_of_sub_eq_zero hs1 (hs2.sub contDiffAt_const) (j := i)).mp
          (hsub_eq x ⟨hxU', hx.2⟩ eX heX (hUx hx.1) i hi)
        have hB := (iteratedFDeriv_eq_of_sub_eq_zero hs2 hs3 (j := i)).mp
          (hrestr x ⟨hxU', hx.2⟩ eX heX (hUx hx.1) i hi)
        have hC := (iteratedFDeriv_eq_of_sub_eq_zero hs3 hs4 (j := i)).mp
          (hH_coords a x hx eX heX (hUx hx.1) i hi)
        refine (iteratedFDeriv_eq_of_sub_eq_zero hs1 (hs4.sub contDiffAt_const) (j := i)).mpr ?_
        rw [hA]
        change iteratedFDeriv ℂ i
            ((pull U' V' (fun r => modelCoord a (eN r)) ∘ eX.symm) -
              fun _ => modelCoord a y₀) (eX x) =
          iteratedFDeriv ℂ i
            ((((fun r => modelCoord a (eN r)) ∘ H) ∘ eX.symm) - fun _ => modelCoord a y₀) (eX x)
        rw [iteratedFDeriv_sub_apply (hs2.of_le (natCast_le_infty i))
            (contDiffAt_const.of_le (natCast_le_infty i)),
          iteratedFDeriv_sub_apply (hs4.of_le (natCast_le_infty i))
            (contDiffAt_const.of_le (natCast_le_infty i)),
          hB, hC]
      -- Step 2: For each `a`, `pull (coordDiff a) * pull (gN a)` and `(coordDiff a ∘ H) *
      -- (gN a ∘ H)` agree to order `r + 1` at `x`!
      have hterm_eq : ∀ a : Fin n ⊕ Unit,
          iteratedFDeriv ℂ j
            ((fun q => pull U' V' (coordDiff a) q * pull U' V' (gN a) q -
              coordDiff a (H q) * gN a (H q)) ∘ eX.symm) (eX x) = 0 := by
        intro a
        let A₁ : X → ℂ := pull U' V' (coordDiff a)
        let A₂ : X → ℂ := fun q => coordDiff a (H q)
        let B₁ : X → ℂ := pull U' V' (gN a)
        let B₂ : X → ℂ := fun q => gN a (H q)
        have hA₁ := hsmooth_U' A₁ (hpull_hol U' V' _ hcompat'
          (isHolNearD_of_isHolOn hV'_open (hcoord_hol a)))
        have hA₂ := hsmooth_U' A₂ (isHolNearD_of_isHolOn hU'_open
          ((hcoord_hol a).comp (hH_hol.mono hU'_sub) (fun q hq => hq.2)))
        have hB₁ := hsmooth_U' B₁ (hpull_hol U' V' _ hcompat'
          (isHolNearD_of_isHolOn hV'_open (hgN_hol a)))
        have hB₂ := hsmooth_U' B₂ (isHolNearD_of_isHolOn hU'_open
          ((hgN_hol a).comp (hH_hol.mono hU'_sub) (fun q hq => hq.2)))
        have hsplit : ((fun q => A₁ q * B₁ q - A₂ q * B₂ q) ∘ eX.symm) =
            (fun y => ((A₁ ∘ eX.symm) y - (A₂ ∘ eX.symm) y) * (B₁ ∘ eX.symm) y) +
            (fun y => (A₂ ∘ eX.symm) y * ((B₁ ∘ eX.symm) y - (B₂ ∘ eX.symm) y)) := by
          funext y; simp; ring
        rw [hsplit, iteratedFDeriv_add_apply
          (((hA₁.sub hA₂).mul hB₁).of_le (natCast_le_infty j))
          ((hA₂.mul (hB₁.sub hB₂)).of_le (natCast_le_infty j))]
        have hT1 : iteratedFDeriv ℂ j
            (fun y => ((A₁ ∘ eX.symm) y - (A₂ ∘ eX.symm) y) * (B₁ ∘ eX.symm) y) (eX x) = 0 :=
          iteratedFDeriv_bilin_vanish_add k (r₁ := k) (r₂ := 0) (by omega)
            (ContinuousLinearMap.mul ℂ ℂ) (hA₁.sub hA₂) hB₁
            (fun i hi => hcoord_eq a i hi) (fun i hi => absurd hi (Nat.not_lt_zero i)) j hjk
        have hA₂_zero : A₂ x = 0 := by
          simp [A₂, coordDiff, hH_fix x hx, y₀]
        have hT2 : iteratedFDeriv ℂ j
            (fun y => (A₂ ∘ eX.symm) y * ((B₁ ∘ eX.symm) y - (B₂ ∘ eX.symm) y)) (eX x) = 0 :=
          iteratedFDeriv_bilin_vanish_add (r + 1) (r₁ := 1) (r₂ := r) (by omega)
            (ContinuousLinearMap.mul ℂ ℂ) hA₂ (hB₁.sub hB₂)
            (fun i hi => by
              have : i = 0 := Nat.lt_one_iff.mp hi
              subst this
              rw [iteratedFDeriv_zero_eq_zero_iff]
              simpa [eX.left_inv (hUx hx.1)] using hA₂_zero)
            (fun i hi => IH (Nat.le_of_succ_le hrk) (gN a) (hgN_hol a) i hi) j hj
        rw [hT1, hT2, add_zero]
      -- Combine the pieces!
      have hA := hpull_u x ⟨hxU', hx.2⟩ eX heX (hUx hx.1) j hjk
      have hB := hpull_add_u x ⟨hxU', hx.2⟩ eX heX (hUx hx.1) j hjk
      have hC := hpull_c x ⟨hxU', hx.2⟩ eX heX (hUx hx.1) j hjk
      have hD := hpull_sum Finset.univ x ⟨hxU', hx.2⟩ eX heX (hUx hx.1) j hjk
      have hs_pu := hsmooth_U' _ (hpull_hol U' V' u hcompat' (isHolNearD_of_isHolOn hV'_open hu))
      have hs_padd := hsmooth_U' _ (hpull_hol U' V' (fun q => u (zSec x) + sumTerm q) hcompat'
        (isHolNearD_of_isHolOn hV'_open ((contMDiffOn_const (c := u (zSec x))).add hsum_hol)))
      have hs_pc := hsmooth_U' _ (hpull_hol U' V' (fun _ => u (zSec x)) hcompat'
        (isHolNearD_const hV'_open _))
      have hs_ps := hsmooth_U' _ (hpull_hol U' V' sumTerm hcompat'
        (isHolNearD_of_isHolOn hV'_open hsum_hol))
      have hs_sum1 : ContDiffAt ℂ ∞
          ((fun q => ∑ a : Fin n ⊕ Unit, pull U' V' (coordDiff a) q * pull U' V' (gN a) q) ∘
            eX.symm) (eX x) :=
        hsmooth_U' _ (isHolNearD_sum hU'_open Finset.univ fun a _ =>
          isHolNearD_mul
            (hpull_hol U' V' _ hcompat' (isHolNearD_of_isHolOn hV'_open (hcoord_hol a)))
            (hpull_hol U' V' _ hcompat' (isHolNearD_of_isHolOn hV'_open (hgN_hol a))))
      have hs_sum2 : ContDiffAt ℂ ∞
          ((fun q => ∑ a : Fin n ⊕ Unit, coordDiff a (H q) * gN a (H q)) ∘ eX.symm) (eX x) :=
        hsmooth_U' _ (isHolNearD_of_isHolOn hU'_open fun q hq => ContMDiffWithinAt.sum fun a _ =>
          ((hcoord_hol a).comp (hH_hol.mono hU'_sub) (fun z hz => hz.2) q hq).mul
            ((hgN_hol a).comp (hH_hol.mono hU'_sub) (fun z hz => hz.2) q hq))
      have hs_uH := hsmooth_U' (u ∘ H) (isHolNearD_of_isHolOn hU'_open
        (hu.comp (hH_hol.mono hU'_sub) (fun z hz => hz.2)))
      replace hA := (iteratedFDeriv_eq_of_sub_eq_zero hs_pu hs_padd (j := j)).mp hA
      replace hB := (iteratedFDeriv_eq_of_sub_eq_zero hs_padd (hs_pc.add hs_ps) (j := j)).mp hB
      replace hC := (iteratedFDeriv_eq_of_sub_eq_zero hs_pc contDiffAt_const (j := j)).mp hC
      replace hD := (iteratedFDeriv_eq_of_sub_eq_zero hs_ps hs_sum1 (j := j)).mp hD
      have hsum12 : iteratedFDeriv ℂ j
          ((fun q => ∑ a : Fin n ⊕ Unit, pull U' V' (coordDiff a) q * pull U' V' (gN a) q) ∘
            eX.symm) (eX x) =
          iteratedFDeriv ℂ j
            ((fun q => ∑ a : Fin n ⊕ Unit, coordDiff a (H q) * gN a (H q)) ∘ eX.symm) (eX x) := by
        rw [← iteratedFDeriv_eq_of_sub_eq_zero hs_sum1 hs_sum2]
        have hsub_sum : (fun y => (∑ a : Fin n ⊕ Unit,
              pull U' V' (coordDiff a) (eX.symm y) * pull U' V' (gN a) (eX.symm y)) -
              ∑ a : Fin n ⊕ Unit, coordDiff a (H (eX.symm y)) * gN a (H (eX.symm y))) =
            ∑ a : Fin n ⊕ Unit, (fun y =>
              pull U' V' (coordDiff a) (eX.symm y) * pull U' V' (gN a) (eX.symm y) -
              coordDiff a (H (eX.symm y)) * gN a (H (eX.symm y))) := by
          funext y; simp [Finset.sum_sub_distrib]
        change iteratedFDeriv ℂ j (fun y =>
          (∑ a : Fin n ⊕ Unit,
            pull U' V' (coordDiff a) (eX.symm y) * pull U' V' (gN a) (eX.symm y)) -
          ∑ a : Fin n ⊕ Unit, coordDiff a (H (eX.symm y)) * gN a (H (eX.symm y))) (eX x) = 0
        rw [hsub_sum, iteratedFDeriv_sum_apply]
        · exact Finset.sum_eq_zero fun a _ => hterm_eq a
        · intro a _
          exact (((hsmooth_U' _ (hpull_hol U' V' _ hcompat'
            (isHolNearD_of_isHolOn hV'_open (hcoord_hol a)))).mul
            (hsmooth_U' _ (hpull_hol U' V' _ hcompat'
              (isHolNearD_of_isHolOn hV'_open (hgN_hol a))))).sub
            ((hsmooth_U' _ (isHolNearD_of_isHolOn hU'_open
              ((hcoord_hol a).comp (hH_hol.mono hU'_sub) (fun z hz => hz.2)))).mul
              (hsmooth_U' _ (isHolNearD_of_isHolOn hU'_open
                ((hgN_hol a).comp (hH_hol.mono hU'_sub) (fun z hz => hz.2)))))).of_le
            (natCast_le_infty j)
      have huH_eq : (u ∘ H) ∘ eX.symm =ᶠ[𝓝 (eX x)]
          (fun _ => u (zSec x)) +
            ((fun q => ∑ a : Fin n ⊕ Unit, coordDiff a (H q) * gN a (H q)) ∘ eX.symm) := by
        have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹' U' := by
          refine ⟨eX.map_source (hUx hx.1), ?_⟩
          simp only [Set.mem_preimage, eX.left_inv (hUx hx.1)]
          exact hxU'
        have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹' U') :=
          eX.continuousOn_symm.isOpen_inter_preimage eX.open_target hU'_open
        filter_upwards [hopen.mem_nhds hmem] with y hy
        have hqU' : eX.symm y ∈ U' := hy.2
        obtain ⟨w, hw, hweq⟩ := hqU'.2
        have h1 := hg_eq w hw
        have h2 : eN (H (eX.symm y)) = w := by rw [← hweq, eN.right_inv (hε_sub hw).1]
        have h3 : u (H (eX.symm y)) = (u ∘ eN.symm) w := by simp [← hweq]
        have h4 : u (zSec x) = (u ∘ eN.symm) y₀ := by
          simp [y₀, eN.left_inv (hVx hxV)]
        simp only [Function.comp_def, Pi.add_apply, coordDiff, gN, h2, h3, h4]
        rw [← sub_eq_iff_eq_add']
        exact h1
      refine (iteratedFDeriv_eq_of_sub_eq_zero hs_pu hs_uH (j := j)).mpr ?_
      rw [hA, hB]
      change iteratedFDeriv ℂ j
        ((pull U' V' (fun _ => u (zSec x)) ∘ eX.symm) +
          (pull U' V' sumTerm ∘ eX.symm)) (eX x) = _
      rw [iteratedFDeriv_add_apply (hs_pc.of_le (natCast_le_infty j))
          (hs_ps.of_le (natCast_le_infty j)), hC, hD, hsum12,
        (huH_eq.iteratedFDeriv ℂ j).eq_of_nhds,
        iteratedFDeriv_add_apply (contDiffAt_const.of_le (natCast_le_infty j))
          (hs_sum2.of_le (natCast_le_infty j))]
  -- Finally relate `pull Ux Vx h` to `pull U' V' h` at `x` by `hpull_restrict`!
  intro j hj
  have hsm : ∀ f : X → ℂ, IsHolNearD DX U' f → ContDiffAt ℂ ∞ (f ∘ eX.symm) (eX x) := fun f hf =>
    contDiffAt_holNearD_chart hf heX ⟨hxU', hx.2⟩ (hUx hx.1)
  have hs1 := hsm _ (isHolNearD_mono hU'_open hU'_sub (hpull_hol Ux Vx h hcompat
    ⟨V_hol, hVhol_sub, hVhol_open, hVDN_sub, hh_on⟩))
  have hs2 := hsm _ (hpull_hol U' V' h hcompat'
    (isHolNearD_of_isHolOn hV'_open (hh_on.mono hV'_sub_Vhol)))
  have hs3 := hsm _ (isHolNearD_of_isHolOn hU'_open
    ((hh_on.mono hV'_sub_Vhol).comp (hH_hol.mono hU'_sub) (fun _ hq => hq.2)))
  have hrestr := (iteratedFDeriv_eq_of_sub_eq_zero hs2 hs1 (j := j)).mp
    (hpull_restrict Ux U' Vx V' h hcompat hcompat' hU'_sub hV'_sub_Vx
      ⟨V_hol, hVhol_sub, hVhol_open, hVDN_sub, hh_on⟩ x ⟨hxU', hx.2⟩ eX heX (hUx hx.1) j hj)
  have hmain := (iteratedFDeriv_eq_of_sub_eq_zero hs2 hs3 (j := j)).mp
    (hind k le_rfl h (hh_on.mono hV'_sub_Vhol) j hj)
  exact (iteratedFDeriv_eq_of_sub_eq_zero hs1 hs3 (j := j)).mpr (hrestr.symm.trans hmain)

/-! ### Part B: General Theory (Local Holomorphic Realization, Uniqueness, Naturality,
Injectivity, and Global `C^∞` Gluing) -/

private lemma contDiffAt_hol_map_chart {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    {U : Set X} {H : X → N} (hU : IsOpen U)
    (hH : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H U)
    {eX : OpenPartialHomeomorph X (Model n)} {eN : OpenPartialHomeomorph N (Model n)}
    (heX : eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X) (heN : eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N)
    {x : X} (hxU : x ∈ U) (hxeX : x ∈ eX.source) (hHxeN : H x ∈ eN.source) :
    ContDiffAt ℂ ∞ (eN ∘ H ∘ eX.symm) (eX x) := by
  have heX_inv : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eX.symm (eX x) :=
    contMDiffAt_symm_of_mem_maximalAtlas heX (eX.map_source hxeX)
  have hHa : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H (eX.symm (eX x)) := by
    rw [eX.left_inv hxeX]
    exact (hH x hxU).contMDiffAt (hU.mem_nhds hxU)
  have heN_m : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eN (H (eX.symm (eX x))) := by
    rw [eX.left_inv hxeX]
    exact contMDiffAt_of_mem_maximalAtlas heN hHxeN
  exact contMDiffAt_iff_contDiffAt.mp (heN_m.comp (eX x) (hHa.comp (eX x) heX_inv))

private lemma contDiffAt_real_map_chart {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    {U : Set X} {F : X → N} (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F U)
    {eX : OpenPartialHomeomorph X (Model n)} {eN : OpenPartialHomeomorph N (Model n)}
    (heX : eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X) (heN : eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N)
    {x : X} (hxU : x ∈ U) (hxeX : x ∈ eX.source) (hFxeN : F x ∈ eN.source) :
    ContDiffAt ℝ ∞ (eN ∘ F ∘ eX.symm) (eX x) := by
  have : IsManifold 𝓘(ℝ, Model n) ∞ X := isManifold_real_of_complex
  have : IsManifold 𝓘(ℝ, Model n) ∞ N := isManifold_real_of_complex
  have heX_r : eX ∈ maximalAtlas 𝓘(ℝ, Model n) ∞ X := chart_mem_real_maximalAtlas heX
  have heN_r : eN ∈ maximalAtlas 𝓘(ℝ, Model n) ∞ N := chart_mem_real_maximalAtlas heN
  have heX_inv : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ eX.symm (eX x) :=
    contMDiffAt_symm_of_mem_maximalAtlas heX_r (eX.map_source hxeX)
  have hFa : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F (eX.symm (eX x)) := by
    rw [eX.left_inv hxeX]
    exact (hF x hxU).contMDiffAt (hU.mem_nhds hxU)
  have heN_m : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ eN (F (eX.symm (eX x))) := by
    rw [eX.left_inv hxeX]
    exact contMDiffAt_of_mem_maximalAtlas heN_r hFxeN
  exact contMDiffAt_iff_contDiffAt.mp (heN_m.comp (eX x) (hFa.comp (eX x) heX_inv))

private lemma sameJet_of_coords_eq {n : ℕ} {z₀ : Model n} {k : ℕ}
    {f g : Model n → Model n} (hf : ContDiffAt ℂ ∞ f z₀) (hg : ContDiffAt ℂ ∞ g z₀)
    (hcoords : ∀ a : Fin n ⊕ Unit, ∀ j ≤ k,
      iteratedFDeriv ℂ j (fun z => modelCoord a (f z)) z₀ =
        iteratedFDeriv ℂ j (fun z => modelCoord a (g z)) z₀) :
    ∀ j ≤ k, iteratedFDeriv ℂ j f z₀ = iteratedFDeriv ℂ j g z₀ := by
  intro j hj
  refine (iteratedFDeriv_eq_of_sub_eq_zero hf hg (j := j)).mp ?_
  have hsub : (fun z => f z - g z) =
      ∑ a : Fin n ⊕ Unit, fun z => (modelCoord a (f z) - modelCoord a (g z)) • modelBasis a := by
    funext z
    calc f z - g z = ∑ a : Fin n ⊕ Unit, modelCoord a (f z - g z) • modelBasis a :=
          model_eq_sum_basis (f z - g z)
      _ = ∑ a : Fin n ⊕ Unit, (modelCoord a (f z) - modelCoord a (g z)) • modelBasis a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          cases a <;> rfl
      _ = (∑ a : Fin n ⊕ Unit,
            fun w => (modelCoord a (f w) - modelCoord a (g w)) • modelBasis a) z := by
          simp [Finset.sum_apply]
  rw [hsub, iteratedFDeriv_sum_apply]
  · refine Finset.sum_eq_zero fun a _ => ?_
    have hfa : ContDiffAt ℂ ∞ (fun z => modelCoord a (f z)) z₀ :=
      (contDiff_modelCoord a).contDiffAt.comp z₀ hf
    have hga : ContDiffAt ℂ ∞ (fun z => modelCoord a (g z)) z₀ :=
      (contDiff_modelCoord a).contDiffAt.comp z₀ hg
    exact iteratedFDeriv_bilin_vanish_add (k + 1) (r₁ := k + 1) (r₂ := 0) (by omega)
      (ContinuousLinearMap.lsmul ℂ ℂ (E := Model n)) (hfa.sub hga) contDiffAt_const
      (fun i hi => (iteratedFDeriv_eq_of_sub_eq_zero hfa hga (j := i)).mpr
        (hcoords a i (Nat.lt_succ_iff.mp hi)))
      (fun i hi => absurd hi (Nat.not_lt_zero i)) j (Nat.lt_succ_of_le hj)
  · intro a _
    have hfa : ContDiffAt ℂ ∞ (fun z => modelCoord a (f z)) z₀ :=
      (contDiff_modelCoord a).contDiffAt.comp z₀ hf
    have hga : ContDiffAt ℂ ∞ (fun z => modelCoord a (g z)) z₀ :=
      (contDiff_modelCoord a).contDiffAt.comp z₀ hg
    exact ((hfa.sub hga).smul contDiffAt_const).of_le (natCast_le_infty j)

private lemma sameJet_chart_independent {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    {U₁ U₂ : Set X} {F₁ F₂ : X → N} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hF₁ : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F₁ U₁)
    (hF₂ : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F₂ U₂)
    {x : X} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) (hFx : F₁ x = F₂ x)
    {eX₀ : OpenPartialHomeomorph X (Model n)} {eN₀ : OpenPartialHomeomorph N (Model n)}
    (heX₀ : eX₀ ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X)
    (heN₀ : eN₀ ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N)
    (hx₀ : x ∈ eX₀.source) (hy₀ : F₁ x ∈ eN₀.source)
    {k : ℕ}
    (hjet₀ : ∀ j ≤ k,
      iteratedFDeriv ℝ j (eN₀ ∘ F₁ ∘ eX₀.symm) (eX₀ x) =
        iteratedFDeriv ℝ j (eN₀ ∘ F₂ ∘ eX₀.symm) (eX₀ x)) :
    ∀ eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X, x ∈ eX.source →
    ∀ eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N, F₁ x ∈ eN.source →
      ∀ j ≤ k,
        iteratedFDeriv ℝ j (eN ∘ F₁ ∘ eX.symm) (eX x) =
          iteratedFDeriv ℝ j (eN ∘ F₂ ∘ eX.symm) (eX x) := by
  intro eX heX hxeX eN heN hyeN j hj
  have htrX : ContDiffAt ℝ ∞ (eX₀ ∘ eX.symm) (eX x) :=
    (contDiffAt_chart_trans_hol heX heX₀ hxeX hx₀).restrict_scalars ℝ
  have htrN : ContDiffAt ℝ ∞ (eN ∘ eN₀.symm) (eN₀ (F₁ x)) :=
    (contDiffAt_chart_trans_hol heN₀ heN hy₀ hyeN).restrict_scalars ℝ
  have hf1 : ContDiffAt ℝ ∞ (eN₀ ∘ F₁ ∘ eX₀.symm) (eX₀ x) :=
    contDiffAt_real_map_chart hU₁ hF₁ heX₀ heN₀ hx₁ hx₀ hy₀
  have hf2 : ContDiffAt ℝ ∞ (eN₀ ∘ F₂ ∘ eX₀.symm) (eX₀ x) :=
    contDiffAt_real_map_chart hU₂ hF₂ heX₀ heN₀ hx₂ hx₀ (hFx ▸ hy₀)
  have hF₁_cont : ContinuousAt F₁ x :=
    (hF₁ x hx₁).continuousWithinAt.continuousAt (hU₁.mem_nhds hx₁)
  have hF₂_cont : ContinuousAt F₂ x :=
    (hF₂ x hx₂).continuousWithinAt.continuousAt (hU₂.mem_nhds hx₂)
  have hev_fn : ∀ (F : X → N) (hFc : ContinuousAt F x) (hFx_eq : F x = F₁ x),
      (eN ∘ F ∘ eX.symm) =ᶠ[𝓝 (eX x)]
        ((eN ∘ eN₀.symm) ∘ ((eN₀ ∘ F ∘ eX₀.symm) ∘ (eX₀ ∘ eX.symm))) := by
    intro F hFc hFx_eq
    have h1 : eX.symm ⁻¹' (eX₀.source ∩ F ⁻¹' eN₀.source) ∈ 𝓝 (eX x) := by
      have heX_c : ContinuousAt eX.symm (eX x) :=
        eX.continuousOn_symm.continuousAt (eX.open_target.mem_nhds (eX.map_source hxeX))
      have hopen_pre : eX₀.source ∩ F ⁻¹' eN₀.source ∈ 𝓝 x :=
        Filter.inter_mem (eX₀.open_source.mem_nhds hx₀)
          (hFc.preimage_mem_nhds (eN₀.open_source.mem_nhds (hFx_eq.symm ▸ hy₀)))
      exact heX_c.preimage_mem_nhds (by rw [eX.left_inv hxeX]; exact hopen_pre)
    filter_upwards [h1] with y hy
    have hq₁ : eX.symm y ∈ eX₀.source := hy.1
    have hq₂ : F (eX.symm y) ∈ eN₀.source := hy.2
    simp only [Function.comp_def, eX₀.left_inv hq₁, eN₀.left_inv hq₂]
  have hev1 := hev_fn F₁ hF₁_cont rfl
  have hev2 := hev_fn F₂ hF₂_cont hFx.symm
  rw [(hev1.iteratedFDeriv ℝ j).eq_of_nhds, (hev2.iteratedFDeriv ℝ j).eq_of_nhds]
  have htx : (eX₀ ∘ eX.symm) (eX x) = eX₀ x := by simp [eX.left_inv hxeX]
  have hstep1 : ∀ i ≤ k,
      iteratedFDeriv ℝ i ((eN₀ ∘ F₁ ∘ eX₀.symm) ∘ (eX₀ ∘ eX.symm)) (eX x) =
        iteratedFDeriv ℝ i ((eN₀ ∘ F₂ ∘ eX₀.symm) ∘ (eX₀ ∘ eX.symm)) (eX x) := fun i hi =>
    iteratedFDeriv_comp_congr_le htrX htrX (by rw [htx]; exact hf1) (by rw [htx]; exact hf2)
      (fun _ _ => rfl) (fun m hm => by rw [htx]; exact hjet₀ m hm) i hi
  have hmid1 : ContDiffAt ℝ ∞ ((eN₀ ∘ F₁ ∘ eX₀.symm) ∘ (eX₀ ∘ eX.symm)) (eX x) :=
    (show ContDiffAt ℝ ∞ (eN₀ ∘ F₁ ∘ eX₀.symm) ((eX₀ ∘ eX.symm) (eX x)) by
      rw [htx]; exact hf1).comp (eX x) htrX
  have hmid2 : ContDiffAt ℝ ∞ ((eN₀ ∘ F₂ ∘ eX₀.symm) ∘ (eX₀ ∘ eX.symm)) (eX x) :=
    (show ContDiffAt ℝ ∞ (eN₀ ∘ F₂ ∘ eX₀.symm) ((eX₀ ∘ eX.symm) (eX x)) by
      rw [htx]; exact hf2).comp (eX x) htrX
  have hval1 : ((eN₀ ∘ F₁ ∘ eX₀.symm) ∘ (eX₀ ∘ eX.symm)) (eX x) = eN₀ (F₁ x) := by
    simp [eX.left_inv hxeX, eX₀.left_inv hx₀]
  have hval2 : ((eN₀ ∘ F₂ ∘ eX₀.symm) ∘ (eX₀ ∘ eX.symm)) (eX x) = eN₀ (F₁ x) := by
    simp [eX.left_inv hxeX, eX₀.left_inv hx₀, ← hFx]
  exact iteratedFDeriv_comp_congr_le hmid1 hmid2
    (by rw [hval1]; exact htrN) (by rw [hval2]; exact htrN)
    hstep1 (fun _ _ => by rw [hval1, hval2]) j hj

private lemma eqModOrder_refl {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {k : ℕ} {U : Set X} (f : X → ℂ) :
    EqModOrder D k U f f := by
  intro x _ e _ _ j _
  have : ((fun q => f q - f q) ∘ e.symm) = fun _ => (0 : ℂ) := by
    funext y; simp
  rw [this]
  exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℂ) (E := Model n) (F := ℂ) (n := j)) (e x)

private lemma eqModOrder_symm {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {k : ℕ} {U : Set X}
    {f g : X → ℂ} (hf : IsHolNearD D U f) (hg : IsHolNearD D U g)
    (h : EqModOrder D k U f g) : EqModOrder D k U g f := by
  intro x hx e he hxe j hj
  have hsf := contDiffAt_holNearD_chart hf he hx hxe
  have hsg := contDiffAt_holNearD_chart hg he hx hxe
  exact (iteratedFDeriv_eq_of_sub_eq_zero hsg hsf (j := j)).mpr
    ((iteratedFDeriv_eq_of_sub_eq_zero hsf hsg (j := j)).mp (h x hx e he hxe j hj)).symm

private lemma eqModOrder_trans {n : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {D : SmoothComplexDivisor n X} {k : ℕ} {U : Set X}
    {f g h : X → ℂ} (hf : IsHolNearD D U f) (hg : IsHolNearD D U g) (hh : IsHolNearD D U h)
    (h1 : EqModOrder D k U f g) (h2 : EqModOrder D k U g h) : EqModOrder D k U f h := by
  intro x hx e he hxe j hj
  have hsf := contDiffAt_holNearD_chart hf he hx hxe
  have hsg := contDiffAt_holNearD_chart hg he hx hxe
  have hsh := contDiffAt_holNearD_chart hh he hx hxe
  exact (iteratedFDeriv_eq_of_sub_eq_zero hsf hsh (j := j)).mpr
    (((iteratedFDeriv_eq_of_sub_eq_zero hsf hsg (j := j)).mp (h1 x hx e he hxe j hj)).trans
      ((iteratedFDeriv_eq_of_sub_eq_zero hsg hsh (j := j)).mp (h2 x hx e he hxe j hj)))

private lemma compatOpens_symm_iff {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    {P : NormalBundleDivisor n X N} {U : Set X} {V : Set N} :
    CompatOpens P U V ↔
      IsOpen V ∧ IsOpen U ∧ P.zeroSecInv '' (V ∩ P.divN.carrier) = U ∩ P.divX.carrier := by
  constructor
  · intro hc
    refine ⟨hc.2.1, hc.1, ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hc.2.2] at hy
      obtain ⟨q, hq, rfl⟩ := hy
      rwa [P.zeroSec_left_inv q hq.2]
    · intro hx
      have hy : P.zeroSec x ∈ V ∩ P.divN.carrier := by
        rw [← hc.2.2]; exact ⟨x, hx, rfl⟩
      exact ⟨P.zeroSec x, hy, P.zeroSec_left_inv x hx.2⟩
  · intro hc
    refine ⟨hc.2.1, hc.1, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hc.2.2] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      rwa [P.zeroSec_right_inv r hr.2]
    · intro hy
      have hx : P.zeroSecInv y ∈ U ∩ P.divX.carrier := by
        rw [← hc.2.2]; exact ⟨y, hy, rfl⟩
      exact ⟨P.zeroSecInv y, hx, P.zeroSec_right_inv y hy.2⟩

/-- Any two local holomorphic realizations of the SAME `ψ : InfNbhdIso P (k + 1)` at `x ∈ D` have
the exact same complex and real `k`-jet at `x` in every chart pair. -/
private lemma local_hol_realizations_same_jet {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (k : ℕ) (ψ : InfNbhdIso P (k + 1))
    {x : X} (hx : x ∈ P.divX.carrier)
    {U₁ U₂ : Set X} {V₁ V₂ : Set N} {H₁ H₂ : X → N}
    (hc₁ : CompatOpens P U₁ V₁) (hc₂ : CompatOpens P U₂ V₂)
    (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂)
    (hh₁ : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H₁ U₁)
    (hh₂ : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H₂ U₂)
    (hf₁ : ∀ q ∈ U₁ ∩ P.divX.carrier, H₁ q = P.zeroSec q)
    (hf₂ : ∀ q ∈ U₂ ∩ P.divX.carrier, H₂ q = P.zeroSec q)
    (hp₁ : ∀ U' V' h, CompatOpens P U' V' → U' ⊆ U₁ → V' ⊆ V₁ → MapsTo H₁ U' V' →
      IsHolNearD P.divN V' h → EqModOrder P.divX (k + 1) U' (ψ.pull U' V' h) (h ∘ H₁))
    (hp₂ : ∀ U' V' h, CompatOpens P U' V' → U' ⊆ U₂ → V' ⊆ V₂ → MapsTo H₂ U' V' →
      IsHolNearD P.divN V' h → EqModOrder P.divX (k + 1) U' (ψ.pull U' V' h) (h ∘ H₂)) :
    ∀ eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X, x ∈ eX.source →
    ∀ eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N, P.zeroSec x ∈ eN.source →
      ∀ j ≤ k,
        iteratedFDeriv ℝ j (eN ∘ H₁ ∘ eX.symm) (eX x) =
          iteratedFDeriv ℝ j (eN ∘ H₂ ∘ eX.symm) (eX x) := by
  intro eX heX hxeX eN heN hyeN j hj
  let V' : Set N := V₁ ∩ V₂ ∩ eN.source
  have hV'_open : IsOpen V' := (hc₁.2.1.inter hc₂.2.1).inter eN.open_source
  let U' : Set X := (U₁ ∩ H₁ ⁻¹' V') ∩ (U₂ ∩ H₂ ⁻¹' V')
  have hU'_open : IsOpen U' :=
    (hh₁.continuousOn.isOpen_inter_preimage hc₁.1 hV'_open).inter
      (hh₂.continuousOn.isOpen_inter_preimage hc₂.1 hV'_open)
  have hxV' : P.zeroSec x ∈ V' := by
    have h1 : P.zeroSec x ∈ V₁ ∩ P.divN.carrier := by
      rw [← hc₁.2.2]; exact ⟨x, ⟨hx₁, hx⟩, rfl⟩
    have h2 : P.zeroSec x ∈ V₂ ∩ P.divN.carrier := by
      rw [← hc₂.2.2]; exact ⟨x, ⟨hx₂, hx⟩, rfl⟩
    exact ⟨⟨h1.1, h2.1⟩, hyeN⟩
  have hxU' : x ∈ U' := by
    refine ⟨⟨hx₁, ?_⟩, ⟨hx₂, ?_⟩⟩
    · simp only [Set.mem_preimage, hf₁ x ⟨hx₁, hx⟩]; exact hxV'
    · simp only [Set.mem_preimage, hf₂ x ⟨hx₂, hx⟩]; exact hxV'
  have hcompat' : CompatOpens P U' V' := by
    refine ⟨hU'_open, hV'_open, ?_⟩
    ext r
    constructor
    · rintro ⟨q, ⟨⟨⟨hq1, hqH1⟩, _⟩, hqD⟩, rfl⟩
      simp only [Set.mem_preimage, hf₁ q ⟨hq1, hqD⟩] at hqH1
      exact ⟨hqH1, P.zeroSec_mapsTo hqD⟩
    · rintro ⟨⟨⟨hr1, hr2⟩, hreN⟩, hrDN⟩
      have hq1 : r ∈ P.zeroSec '' (U₁ ∩ P.divX.carrier) := by rw [hc₁.2.2]; exact ⟨hr1, hrDN⟩
      have hq2 : r ∈ P.zeroSec '' (U₂ ∩ P.divX.carrier) := by rw [hc₂.2.2]; exact ⟨hr2, hrDN⟩
      obtain ⟨q₁, ⟨hq1U, hq1D⟩, rfl⟩ := hq1
      obtain ⟨q₂, ⟨hq2U, hq2D⟩, hqeq⟩ := hq2
      have hq12 : q₁ = q₂ := by
        have h := congrArg P.zeroSecInv hqeq
        rw [P.zeroSec_left_inv q₂ hq2D, P.zeroSec_left_inv q₁ hq1D] at h
        exact h.symm
      subst hq12
      refine ⟨q₁, ⟨⟨⟨hq1U, ?_⟩, ⟨hq2U, ?_⟩⟩, hq1D⟩, rfl⟩
      · simp only [Set.mem_preimage, hf₁ q₁ ⟨hq1U, hq1D⟩]; exact ⟨⟨hr1, hr2⟩, hreN⟩
      · simp only [Set.mem_preimage, hf₂ q₁ ⟨hq2U, hq1D⟩]; exact ⟨⟨hr1, hr2⟩, hreN⟩
  have hU'_sub1 : U' ⊆ U₁ := fun q hq => hq.1.1
  have hU'_sub2 : U' ⊆ U₂ := fun q hq => hq.2.1
  have hV'_sub1 : V' ⊆ V₁ := fun r hr => hr.1.1
  have hV'_sub2 : V' ⊆ V₂ := fun r hr => hr.1.2
  have hV'_sub_eN : V' ⊆ eN.source := fun r hr => hr.2
  have hm1' : MapsTo H₁ U' V' := fun q hq => hq.1.2
  have hm2' : MapsTo H₂ U' V' := fun q hq => hq.2.2
  have hcd1 : ContDiffAt ℂ ∞ (eN ∘ H₁ ∘ eX.symm) (eX x) :=
    contDiffAt_hol_map_chart hc₁.1 hh₁ heX heN hx₁ hxeX (by rw [hf₁ x ⟨hx₁, hx⟩]; exact hyeN)
  have hcd2 : ContDiffAt ℂ ∞ (eN ∘ H₂ ∘ eX.symm) (eX x) :=
    contDiffAt_hol_map_chart hc₂.1 hh₂ heX heN hx₂ hxeX (by rw [hf₂ x ⟨hx₂, hx⟩]; exact hyeN)
  have hcomplex_eq : ∀ i ≤ k,
      iteratedFDeriv ℂ i (eN ∘ H₁ ∘ eX.symm) (eX x) =
        iteratedFDeriv ℂ i (eN ∘ H₂ ∘ eX.symm) (eX x) := by
    refine sameJet_of_coords_eq hcd1 hcd2 fun a i hi => ?_
    let coord : N → ℂ := fun r => modelCoord a (eN r)
    have hcoord_hol : IsHolOn n V' coord := fun r hr => by
      have heN_m : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eN r :=
        contMDiffAt_of_mem_maximalAtlas heN (hV'_sub_eN hr)
      exact ((contDiff_modelCoord a).contDiffAt.contMDiffAt.comp r heN_m).contMDiffWithinAt
    have h1 := hp₁ U' V' coord hcompat' hU'_sub1 hV'_sub1 hm1'
      (isHolNearD_of_isHolOn hV'_open hcoord_hol)
    have h2 := hp₂ U' V' coord hcompat' hU'_sub2 hV'_sub2 hm2'
      (isHolNearD_of_isHolOn hV'_open hcoord_hol)
    have hs_p := contDiffAt_holNearD_chart
      (ψ.pull_hol U' V' coord hcompat' (isHolNearD_of_isHolOn hV'_open hcoord_hol))
      heX ⟨hxU', hx⟩ hxeX
    have hs_1 := contDiffAt_hol_chart hU'_open (hcoord_hol.comp (hh₁.mono hU'_sub1) hm1')
      heX hxU' hxeX
    have hs_2 := contDiffAt_hol_chart hU'_open (hcoord_hol.comp (hh₂.mono hU'_sub2) hm2')
      heX hxU' hxeX
    have heq1 := (iteratedFDeriv_eq_of_sub_eq_zero hs_p hs_1 (j := i)).mp
      (h1 x ⟨hxU', hx⟩ eX heX hxeX i (Nat.lt_succ_of_le hi))
    have heq2 := (iteratedFDeriv_eq_of_sub_eq_zero hs_p hs_2 (j := i)).mp
      (h2 x ⟨hxU', hx⟩ eX heX hxeX i (Nat.lt_succ_of_le hi))
    exact heq1.symm.trans heq2
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [iteratedFDeriv_real_eq_complex hcd1 j, iteratedFDeriv_real_eq_complex hcd2 j,
    hcomplex_eq j hj]

/-- Local holomorphic realization of any `ψ : InfNbhdIso P (k + 1)` (with `k ≥ 1`) at any point
`x ∈ D`: produces a normal adapted chart pair `(eX, eN)`, a convex chart ball `V₀ = eN.symm ''
Metric.ball c r`, a compatible open `Ux ⊆ eX.source` containing `x`, a holomorphic map `H : Ux →
V₀` realizing `ψ` on every compatible sub-pair `(U', V')`, AND a complex-linear (hence real-linear)
invertible derivative `L : Model n ≃L[ℝ] Model n` of `eN ∘ H ∘ eX.symm` at `eX x`! -/
private lemma local_hol_realization_exists {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) {k : ℕ} (hk : 1 ≤ k) (ψ : InfNbhdIso P (k + 1))
    {x : X} (hx : x ∈ P.divX.carrier) :
    ∃ (eX : OpenPartialHomeomorph X (Model n)) (eN : OpenPartialHomeomorph N (Model n))
      (c : Model n) (r : ℝ) (Ux : Set X) (H : X → N) (L : Model n ≃L[ℝ] Model n),
      eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X ∧
      eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N ∧
      0 < r ∧ Metric.ball c r ⊆ eX.target ∩ eN.target ∧
      x ∈ Ux ∧ Ux ⊆ eX.source ∧
      CompatOpens P Ux (eN.symm '' Metric.ball c r) ∧
      MapsTo H Ux (eN.symm '' Metric.ball c r) ∧
      ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H Ux ∧
      (∀ q ∈ Ux ∩ P.divX.carrier, H q = P.zeroSec q) ∧
      (∀ U' V' h, CompatOpens P U' V' → U' ⊆ Ux → V' ⊆ eN.symm '' Metric.ball c r →
        MapsTo H U' V' → IsHolNearD P.divN V' h →
        EqModOrder P.divX (k + 1) U' (ψ.pull U' V' h) (h ∘ H)) ∧
      HasFDerivAt (eN ∘ H ∘ eX.symm) (L : Model n →L[ℝ] Model n) (eX x) := by
  obtain ⟨⟨eX, eN⟩, hpair_mem, hxeX, hyeN⟩ := P.normalAtlas_covers x hx
  obtain ⟨heX, heN, _, _, hmatchX, hmatchN⟩ := P.normalAtlas_mem ⟨eX, eN⟩ hpair_mem
  let c : Model n := eX x
  have hc_eN : eN (P.zeroSec x) = c := (hmatchX x ⟨hxeX, hx⟩).2
  have hc_mem : c ∈ eX.target ∩ eN.target :=
    ⟨eX.map_source hxeX, hc_eN ▸ eN.map_source hyeN⟩
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp (eX.open_target.inter eN.open_target) c hc_mem
  let U₀ : Set X := eX.symm '' Metric.ball c r
  let V₀ : Set N := eN.symm '' Metric.ball c r
  have hU₀_eq : U₀ = eX.source ∩ eX ⁻¹' Metric.ball c r := by
    ext q; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨eX.map_target (hr_sub hy).1, by simp [eX.right_inv (hr_sub hy).1, hy]⟩
    · rintro ⟨hq1, hq2⟩; exact ⟨eX q, hq2, eX.left_inv hq1⟩
  have hV₀_eq : V₀ = eN.source ∩ eN ⁻¹' Metric.ball c r := by
    ext q; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨eN.map_target (hr_sub hy).2, by simp [eN.right_inv (hr_sub hy).2, hy]⟩
    · rintro ⟨hq1, hq2⟩; exact ⟨eN q, hq2, eN.left_inv hq1⟩
  have hU₀_open : IsOpen U₀ := by
    rw [hU₀_eq]; exact eX.continuousOn.isOpen_inter_preimage eX.open_source Metric.isOpen_ball
  have hV₀_open : IsOpen V₀ := by
    rw [hV₀_eq]; exact eN.continuousOn.isOpen_inter_preimage eN.open_source Metric.isOpen_ball
  have hU₀_sub : U₀ ⊆ eX.source := by rw [hU₀_eq]; exact Set.inter_subset_left
  have hV₀_sub : V₀ ⊆ eN.source := by rw [hV₀_eq]; exact Set.inter_subset_left
  have hcompat₀ : CompatOpens P U₀ V₀ := by
    refine ⟨hU₀_open, hV₀_open, ?_⟩
    ext y; constructor
    · rintro ⟨q, ⟨hqU₀, hqD⟩, rfl⟩
      rw [hU₀_eq] at hqU₀
      have hm := hmatchX q ⟨hqU₀.1, hqD⟩
      refine ⟨?_, P.zeroSec_mapsTo hqD⟩
      rw [hV₀_eq]
      exact ⟨hm.1, by simp only [Set.mem_preimage, hm.2]; exact hqU₀.2⟩
    · rintro ⟨hyV₀, hyDN⟩
      rw [hV₀_eq] at hyV₀
      have hm := hmatchN y ⟨hyV₀.1, hyDN⟩
      refine ⟨P.zeroSecInv y, ⟨?_, P.zeroSecInv_mapsTo hyDN⟩, P.zeroSec_right_inv y hyDN⟩
      rw [hU₀_eq]
      exact ⟨hm.1, by simp only [Set.mem_preimage, hm.2]; exact hyV₀.2⟩
  -- Pull back `eN`-coordinates via `ψ.pull U₀ V₀` to build `Φ : X → Model n` and `H := eN.symm ∘ Φ`
  have hcoordN_hol : ∀ a : Fin n ⊕ Unit, IsHolOn n V₀ (fun y => modelCoord a (eN y)) := by
    intro a y hy
    have heN_m : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eN y :=
      contMDiffAt_of_mem_maximalAtlas heN (hV₀_sub hy)
    exact ((contDiff_modelCoord a).contDiffAt.contMDiffAt.comp y heN_m).contMDiffWithinAt
  have hcoordN_near : ∀ a : Fin n ⊕ Unit, IsHolNearD P.divN V₀ (fun y => modelCoord a (eN y)) :=
    fun a => isHolNearD_of_isHolOn hV₀_open (hcoordN_hol a)
  have hpull_coord_ex : ∀ a : Fin n ⊕ Unit, ∃ Ua ⊆ U₀, IsOpen Ua ∧ U₀ ∩ P.divX.carrier ⊆ Ua ∧
      IsHolOn n Ua (ψ.pull U₀ V₀ (fun y => modelCoord a (eN y))) :=
    fun a => ψ.pull_hol U₀ V₀ _ hcompat₀ (hcoordN_near a)
  choose Ua hUa_sub hUa_open hUa_D hUa_hol using hpull_coord_ex
  let U₀_hol : Set X := U₀ ∩ ⋂ a : Fin n ⊕ Unit, Ua a
  have hU₀hol_open : IsOpen U₀_hol := hU₀_open.inter (isOpen_iInter_of_finite hUa_open)
  have hU₀hol_sub : U₀_hol ⊆ U₀ := Set.inter_subset_left
  have hU₀hol_D : U₀ ∩ P.divX.carrier ⊆ U₀_hol := fun q hq =>
    ⟨hq.1, Set.mem_iInter.mpr fun a => hUa_D a hq⟩
  let Φ : X → Model n := fun q =>
    (fun i => ψ.pull U₀ V₀ (fun y => modelCoord (Sum.inl i) (eN y)) q,
      ψ.pull U₀ V₀ (fun y => modelCoord (Sum.inr ()) (eN y)) q)
  have hΦ_hol : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ Φ U₀_hol := by
    intro q hq
    have hcd_q : ContDiffAt ℂ ∞ (Φ ∘ eX.symm) (eX q) := by
      refine ContDiffAt.prodMk ?_ ?_
      · rw [contDiffAt_pi]
        intro i
        exact contDiffAt_hol_chart (hUa_open (Sum.inl i)) (hUa_hol (Sum.inl i)) heX
          (Set.mem_iInter.mp hq.2 (Sum.inl i)) (hU₀_sub (hU₀hol_sub hq))
      · exact contDiffAt_hol_chart (hUa_open (Sum.inr ())) (hUa_hol (Sum.inr ())) heX
          (Set.mem_iInter.mp hq.2 (Sum.inr ())) (hU₀_sub (hU₀hol_sub hq))
    have heX_m : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eX q :=
      contMDiffAt_of_mem_maximalAtlas heX (hU₀_sub (hU₀hol_sub hq))
    have hcomp := hcd_q.contMDiffAt.comp q heX_m
    have hev : (Φ ∘ eX.symm) ∘ eX =ᶠ[𝓝 q] Φ := by
      filter_upwards [eX.open_source.mem_nhds (hU₀_sub (hU₀hol_sub hq))] with z hz
      simp [Function.comp_def, eX.left_inv hz]
    exact (hcomp.congr_of_eventuallyEq hev.symm).contMDiffWithinAt
  have hΦ_fix : ∀ q ∈ U₀ ∩ P.divX.carrier, Φ q = eN (P.zeroSec q) := by
    intro q hq
    apply Prod.ext
    · funext i
      exact ψ.pull_fixes_D U₀ V₀ _ hcompat₀ (hcoordN_near (Sum.inl i)) q hq
    · exact ψ.pull_fixes_D U₀ V₀ _ hcompat₀ (hcoordN_near (Sum.inr ())) q hq
  let Ux : Set X := U₀_hol ∩ Φ ⁻¹' Metric.ball c r
  have hUx_open : IsOpen Ux :=
    hΦ_hol.continuousOn.isOpen_inter_preimage hU₀hol_open Metric.isOpen_ball
  have hUx_sub_U₀hol : Ux ⊆ U₀_hol := Set.inter_subset_left
  have hUx_sub_U₀ : Ux ⊆ U₀ := hUx_sub_U₀hol.trans hU₀hol_sub
  have hUx_sub_eX : Ux ⊆ eX.source := hUx_sub_U₀.trans hU₀_sub
  have hxU₀ : x ∈ U₀ := by rw [hU₀_eq]; exact ⟨hxeX, Metric.mem_ball_self hr_pos⟩
  have hxUx : x ∈ Ux := by
    refine ⟨hU₀hol_D ⟨hxU₀, hx⟩, ?_⟩
    simp only [Set.mem_preimage, hΦ_fix x ⟨hxU₀, hx⟩, hc_eN]
    exact Metric.mem_ball_self hr_pos
  have hUx_inter_D : Ux ∩ P.divX.carrier = U₀ ∩ P.divX.carrier := by
    ext q; constructor
    · exact fun h => ⟨hUx_sub_U₀ h.1, h.2⟩
    · intro h
      refine ⟨⟨hU₀hol_D h, ?_⟩, h.2⟩
      simp only [Set.mem_preimage, hΦ_fix q h]
      have hmem : P.zeroSec q ∈ V₀ ∩ P.divN.carrier := by rw [← hcompat₀.2.2]; exact ⟨q, h, rfl⟩
      rw [hV₀_eq] at hmem
      exact hmem.1.2
  have hcompat_x : CompatOpens P Ux V₀ := by
    refine ⟨hUx_open, hV₀_open, ?_⟩
    rw [hUx_inter_D, hcompat₀.2.2]
  let H : X → N := eN.symm ∘ Φ
  have hH_maps : MapsTo H Ux V₀ := fun q hq => ⟨Φ q, hq.2, rfl⟩
  have hH_hol : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H Ux := by
    intro q hq
    have hΦa := (hΦ_hol q (hUx_sub_U₀hol hq)).contMDiffAt
      (hU₀hol_open.mem_nhds (hUx_sub_U₀hol hq))
    have heN_inv := contMDiffAt_symm_of_mem_maximalAtlas heN (hr_sub hq.2).2
    exact (heN_inv.comp q hΦa).contMDiffWithinAt
  have hH_fix : ∀ q ∈ Ux ∩ P.divX.carrier, H q = P.zeroSec q := by
    intro q hq
    simp only [H, Function.comp_def, hΦ_fix q ⟨hUx_sub_U₀ hq.1, hq.2⟩]
    exact eN.left_inv (hmatchX q ⟨hUx_sub_eX hq.1, hq.2⟩).1
  have hH_pull_all : ∀ U' V' h, CompatOpens P U' V' → U' ⊆ Ux → V' ⊆ V₀ → MapsTo H U' V' →
      IsHolNearD P.divN V' h → EqModOrder P.divX (k + 1) U' (ψ.pull U' V' h) (h ∘ H) := by
    intro U' V' h hcompat' hU' hV' hm' hh
    refine algPull_eq_comp P.divX P.divN P.zeroSec P.zeroSec_mapsTo (k + 1) ψ.pull
      ψ.pull_hol ψ.pull_congr ψ.pull_const ψ.pull_add ψ.pull_mul ψ.pull_restrict
      heX heN hcompat' (hU'.trans hUx_sub_eX) (hV'.trans hV₀_sub) hm' (hH_hol.mono hU')
      (fun q hq => hH_fix q ⟨hU' hq.1, hq.2⟩) ?_ hh
    intro a
    have hrestr := ψ.pull_restrict U₀ U' V₀ V' (fun y => modelCoord a (eN y))
      hcompat₀ hcompat' (hU'.trans hUx_sub_U₀) hV' (hcoordN_near a)
    have heq_on : ∀ q ∈ U', modelCoord a (eN (H q)) =
        ψ.pull U₀ V₀ (fun y => modelCoord a (eN y)) q := by
      intro q hq
      have hqUx : q ∈ Ux := hU' hq
      simp only [H, Function.comp_def, eN.right_inv (hr_sub hqUx.2).2]
      cases a with
      | inl i => rfl
      | inr u => cases u; rfl
    intro z hz e he hze j hj
    have hev : (fun q => ψ.pull U' V' (fun r => modelCoord a (eN r)) q -
        modelCoord a (eN (H q))) ∘ e.symm =ᶠ[𝓝 (e z)]
        (fun q => ψ.pull U' V' (fun r => modelCoord a (eN r)) q -
          ψ.pull U₀ V₀ (fun r => modelCoord a (eN r)) q) ∘ e.symm := by
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' U') :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hcompat'.1
      have hmem : e z ∈ e.target ∩ e.symm ⁻¹' U' := by
        refine ⟨e.map_source hze, ?_⟩
        simp only [Set.mem_preimage, e.left_inv hze]; exact hz.1
      filter_upwards [hopen.mem_nhds hmem] with y hy
      simp only [Function.comp_def, heq_on _ hy.2]
    rw [(hev.iteratedFDeriv ℂ j).eq_of_nhds]
    exact hrestr z hz e he hze j hj
  -- Symmetrically, construct a local holomorphic map `K : Vx → U₀` from `ψ.push U₀ V₀` to prove
  -- that `fderiv ℂ (eN ∘ H ∘ eX.symm) (eX x)` is invertible!
  have hcoordX_hol : ∀ a : Fin n ⊕ Unit, IsHolOn n U₀ (fun q => modelCoord a (eX q)) := by
    intro a q hq
    have heX_m : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eX q :=
      contMDiffAt_of_mem_maximalAtlas heX (hU₀_sub hq)
    exact ((contDiff_modelCoord a).contDiffAt.contMDiffAt.comp q heX_m).contMDiffWithinAt
  have hcoordX_near : ∀ a : Fin n ⊕ Unit, IsHolNearD P.divX U₀ (fun q => modelCoord a (eX q)) :=
    fun a => isHolNearD_of_isHolOn hU₀_open (hcoordX_hol a)
  have hpush_coord_ex : ∀ a : Fin n ⊕ Unit, ∃ Va ⊆ V₀, IsOpen Va ∧ V₀ ∩ P.divN.carrier ⊆ Va ∧
      IsHolOn n Va (ψ.push U₀ V₀ (fun q => modelCoord a (eX q))) :=
    fun a => ψ.push_hol U₀ V₀ _ hcompat₀ (hcoordX_near a)
  choose Va hVa_sub hVa_open hVa_D hVa_hol using hpush_coord_ex
  let V₀_hol : Set N := V₀ ∩ ⋂ a : Fin n ⊕ Unit, Va a
  have hV₀hol_open : IsOpen V₀_hol := hV₀_open.inter (isOpen_iInter_of_finite hVa_open)
  have hV₀hol_sub : V₀_hol ⊆ V₀ := Set.inter_subset_left
  have hV₀hol_D : V₀ ∩ P.divN.carrier ⊆ V₀_hol := fun y hy =>
    ⟨hy.1, Set.mem_iInter.mpr fun a => hVa_D a hy⟩
  let Ψ : N → Model n := fun y =>
    (fun i => ψ.push U₀ V₀ (fun q => modelCoord (Sum.inl i) (eX q)) y,
      ψ.push U₀ V₀ (fun q => modelCoord (Sum.inr ()) (eX q)) y)
  have hΨ_hol : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ Ψ V₀_hol := by
    intro y hy
    have hcd_y : ContDiffAt ℂ ∞ (Ψ ∘ eN.symm) (eN y) := by
      refine ContDiffAt.prodMk ?_ ?_
      · rw [contDiffAt_pi]
        intro i
        exact contDiffAt_hol_chart (hVa_open (Sum.inl i)) (hVa_hol (Sum.inl i)) heN
          (Set.mem_iInter.mp hy.2 (Sum.inl i)) (hV₀_sub (hV₀hol_sub hy))
      · exact contDiffAt_hol_chart (hVa_open (Sum.inr ())) (hVa_hol (Sum.inr ())) heN
          (Set.mem_iInter.mp hy.2 (Sum.inr ())) (hV₀_sub (hV₀hol_sub hy))
    have heN_m : ContMDiffAt 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ eN y :=
      contMDiffAt_of_mem_maximalAtlas heN (hV₀_sub (hV₀hol_sub hy))
    have hcomp := hcd_y.contMDiffAt.comp y heN_m
    have hev : (Ψ ∘ eN.symm) ∘ eN =ᶠ[𝓝 y] Ψ := by
      filter_upwards [eN.open_source.mem_nhds (hV₀_sub (hV₀hol_sub hy))] with z hz
      simp [Function.comp_def, eN.left_inv hz]
    exact (hcomp.congr_of_eventuallyEq hev.symm).contMDiffWithinAt
  have hΨ_fix : ∀ y ∈ V₀ ∩ P.divN.carrier, Ψ y = eX (P.zeroSecInv y) := by
    intro y hy
    apply Prod.ext
    · funext i
      exact ψ.push_fixes_D U₀ V₀ _ hcompat₀ (hcoordX_near (Sum.inl i)) y hy
    · exact ψ.push_fixes_D U₀ V₀ _ hcompat₀ (hcoordX_near (Sum.inr ())) y hy
  let Vx : Set N := V₀_hol ∩ Ψ ⁻¹' Metric.ball c r
  have hVx_open : IsOpen Vx :=
    hΨ_hol.continuousOn.isOpen_inter_preimage hV₀hol_open Metric.isOpen_ball
  have hVx_sub_V₀hol : Vx ⊆ V₀_hol := Set.inter_subset_left
  have hVx_sub_V₀ : Vx ⊆ V₀ := hVx_sub_V₀hol.trans hV₀hol_sub
  have hVx_sub_eN : Vx ⊆ eN.source := hVx_sub_V₀.trans hV₀_sub
  have hyV₀ : P.zeroSec x ∈ V₀ := by
    rw [hV₀_eq]
    exact ⟨hyeN, by simp only [Set.mem_preimage, hc_eN]; exact Metric.mem_ball_self hr_pos⟩
  have hyVx : P.zeroSec x ∈ Vx := by
    refine ⟨hV₀hol_D ⟨hyV₀, P.zeroSec_mapsTo hx⟩, ?_⟩
    simp only [Set.mem_preimage, hΨ_fix _ ⟨hyV₀, P.zeroSec_mapsTo hx⟩, P.zeroSec_left_inv x hx]
    exact Metric.mem_ball_self hr_pos
  have hVx_inter_D : Vx ∩ P.divN.carrier = V₀ ∩ P.divN.carrier := by
    ext y; constructor
    · exact fun h => ⟨hVx_sub_V₀ h.1, h.2⟩
    · intro h
      refine ⟨⟨hV₀hol_D h, ?_⟩, h.2⟩
      simp only [Set.mem_preimage, hΨ_fix y h]
      have hmem : P.zeroSecInv y ∈ U₀ ∩ P.divX.carrier := by
        rw [← (compatOpens_symm_iff.mp hcompat₀).2.2]; exact ⟨y, h, rfl⟩
      rw [hU₀_eq] at hmem
      exact hmem.1.2
  have hcompat_y : CompatOpens P U₀ Vx := by
    refine ⟨hU₀_open, hVx_open, ?_⟩
    rw [hVx_inter_D, hcompat₀.2.2]
  let K : N → X := eX.symm ∘ Ψ
  have hK_maps : MapsTo K Vx U₀ := fun y hy => ⟨Ψ y, hy.2, rfl⟩
  have hK_hol : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ K Vx := by
    intro y hy
    have hΨa := (hΨ_hol y (hVx_sub_V₀hol hy)).contMDiffAt
      (hV₀hol_open.mem_nhds (hVx_sub_V₀hol hy))
    have heX_inv := contMDiffAt_symm_of_mem_maximalAtlas heX (hr_sub hy.2).1
    exact (heX_inv.comp y hΨa).contMDiffWithinAt
  have hK_fix : ∀ y ∈ Vx ∩ P.divN.carrier, K y = P.zeroSecInv y := by
    intro y hy
    simp only [K, Function.comp_def, hΨ_fix y ⟨hVx_sub_V₀ hy.1, hy.2⟩]
    exact eX.left_inv (hmatchN y ⟨hVx_sub_eN hy.1, hy.2⟩).1
  have hK_push_all : ∀ U' V' f, CompatOpens P U' V' → U' ⊆ U₀ → V' ⊆ Vx → MapsTo K V' U' →
      IsHolNearD P.divX U' f → EqModOrder P.divN (k + 1) V' (ψ.push U' V' f) (f ∘ K) := by
    intro U' V' f hcompat' hU' hV' hm' hf
    refine algPull_eq_comp P.divN P.divX P.zeroSecInv P.zeroSecInv_mapsTo (k + 1)
      (fun V U g => ψ.push U V g)
      (fun V U g h => ψ.push_hol U V g (compatOpens_symm_iff.mpr h))
      (fun V U g₁ g₂ h => ψ.push_congr U V g₁ g₂ (compatOpens_symm_iff.mpr h))
      (fun V U c₀ h => ψ.push_const U V c₀ (compatOpens_symm_iff.mpr h))
      (fun V U g₁ g₂ h => ψ.push_add U V g₁ g₂ (compatOpens_symm_iff.mpr h))
      (fun V U g₁ g₂ h => ψ.push_mul U V g₁ g₂ (compatOpens_symm_iff.mpr h))
      (fun V V'' U U'' g h1 h2 hVV hUU =>
        ψ.push_restrict U U'' V V'' g (compatOpens_symm_iff.mpr h1)
          (compatOpens_symm_iff.mpr h2) hUU hVV)
      heN heX (compatOpens_symm_iff.mp hcompat') (hV'.trans hVx_sub_eN) (hU'.trans hU₀_sub) hm'
      (hK_hol.mono hV') (fun y hy => hK_fix y ⟨hV' hy.1, hy.2⟩) ?_ hf
    intro a
    have hrestr := ψ.push_restrict U₀ U' V₀ V' (fun q => modelCoord a (eX q))
      hcompat₀ hcompat' hU' (hV'.trans hVx_sub_V₀) (hcoordX_near a)
    have heq_on : ∀ y ∈ V', modelCoord a (eX (K y)) =
        ψ.push U₀ V₀ (fun q => modelCoord a (eX q)) y := by
      intro y hy
      have hyVx' : y ∈ Vx := hV' hy
      simp only [K, Function.comp_def, eX.right_inv (hr_sub hyVx'.2).1]
      cases a with
      | inl i => rfl
      | inr u => cases u; rfl
    intro z hz e he hze j hj
    have hev : (fun y => ψ.push U' V' (fun q => modelCoord a (eX q)) y -
        modelCoord a (eX (K y))) ∘ e.symm =ᶠ[𝓝 (e z)]
        (fun y => ψ.push U' V' (fun q => modelCoord a (eX q)) y -
          ψ.push U₀ V₀ (fun q => modelCoord a (eX q)) y) ∘ e.symm := by
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' V') :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hcompat'.2.1
      have hmem : e z ∈ e.target ∩ e.symm ⁻¹' V' := by
        refine ⟨e.map_source hze, ?_⟩
        simp only [Set.mem_preimage, e.left_inv hze]; exact hz.1
      filter_upwards [hopen.mem_nhds hmem] with w hw
      simp only [Function.comp_def, heq_on _ hw.2]
    rw [(hev.iteratedFDeriv ℂ j).eq_of_nhds]
    exact hrestr z hz e he hze j hj
  -- Now prove `fderiv ℂ (eN ∘ H ∘ eX.symm) (eX x)` and `fderiv ℂ (eX ∘ K ∘ eN.symm) (eN (zSec x))`
  -- are mutual inverses!
  have hH_cd : ContDiffAt ℂ ∞ (eN ∘ H ∘ eX.symm) (eX x) :=
    contDiffAt_hol_map_chart hUx_open hH_hol heX heN hxUx hxeX
      (by rw [hH_fix x ⟨hxUx, hx⟩]; exact hyeN)
  have hK_cd : ContDiffAt ℂ ∞ (eX ∘ K ∘ eN.symm) (eN (P.zeroSec x)) :=
    contDiffAt_hol_map_chart hVx_open hK_hol heN heX hyVx hyeN
      (by rw [hK_fix _ ⟨hyVx, P.zeroSec_mapsTo hx⟩, P.zeroSec_left_inv x hx]; exact hxeX)
  -- `K ∘ H` agrees with `id` to order `1 < k + 1` at `x`!
  let U1 : Set X := Ux ∩ H ⁻¹' Vx
  have hU1_open : IsOpen U1 := hH_hol.continuousOn.isOpen_inter_preimage hUx_open hVx_open
  have hxU1 : x ∈ U1 := ⟨hxUx, by simp only [Set.mem_preimage, hH_fix x ⟨hxUx, hx⟩]; exact hyVx⟩
  have hcompat_1 : CompatOpens P U1 Vx := by
    refine ⟨hU1_open, hVx_open, ?_⟩
    have : U1 ∩ P.divX.carrier = U₀ ∩ P.divX.carrier := by
      ext q; constructor
      · exact fun h => ⟨hU₀hol_sub h.1.1.1, h.2⟩
      · intro h
        have hqUx : q ∈ Ux := by rw [← hUx_inter_D] at h; exact h.1
        refine ⟨⟨hqUx, ?_⟩, h.2⟩
        simp only [Set.mem_preimage, hH_fix q ⟨hqUx, h.2⟩]
        have hm : P.zeroSec q ∈ V₀ ∩ P.divN.carrier := by rw [← hcompat₀.2.2]; exact ⟨q, h, rfl⟩
        rw [← hVx_inter_D] at hm; exact hm.1
    rw [this, hVx_inter_D, hcompat₀.2.2]
  have hKH_id : fderiv ℂ ((eX ∘ K ∘ eN.symm) ∘ (eN ∘ H ∘ eX.symm)) (eX x) =
      ContinuousLinearMap.id ℂ (Model n) := by
    have hcomp_ev : ((eX ∘ K ∘ eN.symm) ∘ (eN ∘ H ∘ eX.symm)) =ᶠ[𝓝 (eX x)]
        (eX ∘ (K ∘ H) ∘ eX.symm) := by
      have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹' U1) :=
        eX.continuousOn_symm.isOpen_inter_preimage eX.open_target hU1_open
      have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹' U1 := by
        refine ⟨eX.map_source hxeX, ?_⟩
        simp only [Set.mem_preimage, eX.left_inv hxeX]; exact hxU1
      filter_upwards [hopen.mem_nhds hmem] with y hy
      have hHy : H (eX.symm y) ∈ eN.source := hVx_sub_eN hy.2.2
      simp only [Function.comp_def, eN.left_inv hHy]
    rw [hcomp_ev.fderiv_eq]
    have hKH_cd : ContDiffAt ℂ ∞ (eX ∘ (K ∘ H) ∘ eX.symm) (eX x) := by
      have hKH_hol : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ (K ∘ H) U1 :=
        hK_hol.comp (hH_hol.mono Set.inter_subset_left) (fun _ h => h.2)
      exact contDiffAt_hol_map_chart hU1_open hKH_hol heX heX hxU1 hxeX
        (by simp [hH_fix x ⟨hxUx, hx⟩, hK_fix _ ⟨hyVx, P.zeroSec_mapsTo hx⟩,
          P.zeroSec_left_inv x hx, hxeX])
    have hjet1 : iteratedFDeriv ℂ 1 (eX ∘ (K ∘ H) ∘ eX.symm) (eX x) =
        iteratedFDeriv ℂ 1 (id : Model n → Model n) (eX x) := by
      refine sameJet_of_coords_eq hKH_cd contDiffAt_id (k := 1) (fun a i hi => ?_) 1 le_rfl
      have hpush := hK_push_all U₀ Vx (fun q => modelCoord a (eX q)) hcompat_y
        Subset.rfl Subset.rfl hK_maps (hcoordX_near a)
      have hpull1 := hH_pull_all U1 Vx (ψ.push U₀ Vx (fun q => modelCoord a (eX q)))
        hcompat_1 Set.inter_subset_left hVx_sub_V₀ (fun _ h => h.2)
        (ψ.push_hol U₀ Vx _ hcompat_y (hcoordX_near a))
      have hpull2 := hH_pull_all U1 Vx ((fun q => modelCoord a (eX q)) ∘ K)
        hcompat_1 Set.inter_subset_left hVx_sub_V₀ (fun _ h => h.2)
        (isHolNearD_of_isHolOn hVx_open ((hcoordX_hol a).comp hK_hol hK_maps))
      have hcongr := ψ.pull_congr U1 Vx _ _ hcompat_1
        (ψ.push_hol U₀ Vx _ hcompat_y (hcoordX_near a))
        (isHolNearD_of_isHolOn hVx_open ((hcoordX_hol a).comp hK_hol hK_maps)) hpush
      have hpp := ψ.pull_push U₀ Vx (fun q => modelCoord a (eX q)) hcompat_y (hcoordX_near a)
      have hU1_sub_U₀ : U1 ⊆ U₀ := Set.inter_subset_left.trans hUx_sub_U₀
      have hpr := ψ.pull_restrict U₀ U1 Vx Vx (ψ.push U₀ Vx (fun q => modelCoord a (eX q)))
        hcompat_y hcompat_1 hU1_sub_U₀ Subset.rfl
        (ψ.push_hol U₀ Vx _ hcompat_y (hcoordX_near a))
      have hchain : EqModOrder P.divX (k + 1) U1
          (fun q => modelCoord a (eX (K (H q)))) (fun q => modelCoord a (eX q)) := by
        have hhol_KH : IsHolNearD P.divX U1 (fun q => modelCoord a (eX (K (H q)))) :=
          isHolNearD_of_isHolOn hU1_open (((hcoordX_hol a).comp hK_hol hK_maps).comp
            (hH_hol.mono Set.inter_subset_left) (fun _ h => h.2))
        have hhol_pKH := ψ.pull_hol U1 Vx _ hcompat_1
          (isHolNearD_of_isHolOn hVx_open ((hcoordX_hol a).comp hK_hol hK_maps))
        have hhol_p1 := ψ.pull_hol U1 Vx _ hcompat_1
          (ψ.push_hol U₀ Vx _ hcompat_y (hcoordX_near a))
        have hhol_p0 : IsHolNearD P.divX U1
            (ψ.pull U₀ Vx (ψ.push U₀ Vx (fun q => modelCoord a (eX q)))) :=
          isHolNearD_mono hU1_open hU1_sub_U₀
            (ψ.pull_hol U₀ Vx _ hcompat_y (ψ.push_hol U₀ Vx _ hcompat_y (hcoordX_near a)))
        have hhol_c : IsHolNearD P.divX U1 (fun q => modelCoord a (eX q)) :=
          isHolNearD_mono hU1_open hU1_sub_U₀ (hcoordX_near a)
        have step1 := eqModOrder_symm hhol_pKH hhol_KH hpull2
        have step2 := eqModOrder_symm hhol_p1 hhol_pKH hcongr
        have step3 : EqModOrder P.divX (k + 1) U1
            (ψ.pull U₀ Vx (ψ.push U₀ Vx (fun q => modelCoord a (eX q))))
            (fun q => modelCoord a (eX q)) :=
          fun z hz e he hze m hm => hpp z ⟨hU1_sub_U₀ hz.1, hz.2⟩ e he hze m hm
        exact eqModOrder_trans hhol_KH hhol_pKH hhol_c step1
          (eqModOrder_trans hhol_pKH hhol_p1 hhol_c step2
            (eqModOrder_trans hhol_p1 hhol_p0 hhol_c hpr step3))
      have hev_id : ((fun q => modelCoord a (eX q)) ∘ eX.symm) =ᶠ[𝓝 (eX x)]
          (fun z => modelCoord a z) := by
        filter_upwards [eX.open_target.mem_nhds (eX.map_source hxeX)] with z hz
        simp [eX.right_inv hz]
      have hs1 := contDiffAt_hol_chart hU1_open
        (((hcoordX_hol a).comp hK_hol hK_maps).comp
          (hH_hol.mono Set.inter_subset_left) (fun _ h => h.2)) heX hxU1 hxeX
      have hs2 := contDiffAt_hol_chart hU1_open
        ((hcoordX_hol a).mono hU1_sub_U₀) heX hxU1 hxeX
      have hres := (iteratedFDeriv_eq_of_sub_eq_zero hs1 hs2 (j := i)).mp
        (hchain x ⟨hxU1, hx⟩ eX heX hxeX i (by omega))
      rw [(hev_id.iteratedFDeriv ℂ i).eq_of_nhds] at hres
      exact hres
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrFun (congrArg DFunLike.coe hjet1) (fun _ : Fin 1 => v)
    simpa [iteratedFDeriv_one_apply, fderiv_id] using h1
  -- Symmetrically, `H ∘ K` agrees with `id` to order `1 < k + 1` at `P.zeroSec x`!
  let V1 : Set N := Vx ∩ K ⁻¹' Ux
  have hV1_open : IsOpen V1 := hK_hol.continuousOn.isOpen_inter_preimage hVx_open hUx_open
  have hyV1 : P.zeroSec x ∈ V1 :=
    ⟨hyVx, by simp only [Set.mem_preimage, hK_fix _ ⟨hyVx, P.zeroSec_mapsTo hx⟩,
      P.zeroSec_left_inv x hx]; exact hxUx⟩
  have hcompat_2 : CompatOpens P Ux V1 := by
    refine ⟨hUx_open, hV1_open, ?_⟩
    have : V1 ∩ P.divN.carrier = V₀ ∩ P.divN.carrier := by
      ext y; constructor
      · exact fun h => ⟨hV₀hol_sub h.1.1.1, h.2⟩
      · intro h
        have hyVx' : y ∈ Vx := by rw [← hVx_inter_D] at h; exact h.1
        refine ⟨⟨hyVx', ?_⟩, h.2⟩
        simp only [Set.mem_preimage, hK_fix y ⟨hyVx', h.2⟩]
        have hm : P.zeroSecInv y ∈ U₀ ∩ P.divX.carrier := by
          rw [← (compatOpens_symm_iff.mp hcompat₀).2.2]; exact ⟨y, h, rfl⟩
        rw [← hUx_inter_D] at hm; exact hm.1
    rw [this, hUx_inter_D, hcompat₀.2.2]
  have hHK_id : fderiv ℂ ((eN ∘ H ∘ eX.symm) ∘ (eX ∘ K ∘ eN.symm)) (eN (P.zeroSec x)) =
      ContinuousLinearMap.id ℂ (Model n) := by
    have hcomp_ev : ((eN ∘ H ∘ eX.symm) ∘ (eX ∘ K ∘ eN.symm)) =ᶠ[𝓝 (eN (P.zeroSec x))]
        (eN ∘ (H ∘ K) ∘ eN.symm) := by
      have hopen : IsOpen (eN.target ∩ eN.symm ⁻¹' V1) :=
        eN.continuousOn_symm.isOpen_inter_preimage eN.open_target hV1_open
      have hmem : eN (P.zeroSec x) ∈ eN.target ∩ eN.symm ⁻¹' V1 := by
        refine ⟨eN.map_source hyeN, ?_⟩
        simp only [Set.mem_preimage, eN.left_inv hyeN]; exact hyV1
      filter_upwards [hopen.mem_nhds hmem] with y hy
      have hKy : K (eN.symm y) ∈ eX.source := hUx_sub_eX hy.2.2
      simp only [Function.comp_def, eX.left_inv hKy]
    rw [hcomp_ev.fderiv_eq]
    have hHK_cd : ContDiffAt ℂ ∞ (eN ∘ (H ∘ K) ∘ eN.symm) (eN (P.zeroSec x)) := by
      have hHK_hol : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ (H ∘ K) V1 :=
        hH_hol.comp (hK_hol.mono Set.inter_subset_left) (fun _ h => h.2)
      exact contDiffAt_hol_map_chart hV1_open hHK_hol heN heN hyV1 hyeN
        (by simp [hK_fix _ ⟨hyVx, P.zeroSec_mapsTo hx⟩, P.zeroSec_left_inv x hx,
          hH_fix x ⟨hxUx, hx⟩, hyeN])
    have hjet1 : iteratedFDeriv ℂ 1 (eN ∘ (H ∘ K) ∘ eN.symm) (eN (P.zeroSec x)) =
        iteratedFDeriv ℂ 1 (id : Model n → Model n) (eN (P.zeroSec x)) := by
      refine sameJet_of_coords_eq hHK_cd contDiffAt_id (k := 1) (fun a i hi => ?_) 1 le_rfl
      have hpull := hH_pull_all Ux V₀ (fun y => modelCoord a (eN y)) hcompat_x
        Subset.rfl Subset.rfl hH_maps (hcoordN_near a)
      have hpush2 := hK_push_all Ux V1 ((fun y => modelCoord a (eN y)) ∘ H)
        hcompat_2 hUx_sub_U₀ Set.inter_subset_left (fun _ h => h.2)
        (isHolNearD_of_isHolOn hUx_open ((hcoordN_hol a).comp hH_hol hH_maps))
      have hcongr := ψ.push_congr Ux V1 _ _ hcompat_2
        (ψ.pull_hol Ux V₀ _ hcompat_x (hcoordN_near a))
        (isHolNearD_of_isHolOn hUx_open ((hcoordN_hol a).comp hH_hol hH_maps)) hpull
      have hpp := ψ.push_pull Ux V₀ (fun y => modelCoord a (eN y)) hcompat_x (hcoordN_near a)
      have hV1_sub_V₀ : V1 ⊆ V₀ := Set.inter_subset_left.trans hVx_sub_V₀
      have hpr := ψ.push_restrict Ux Ux V₀ V1 (ψ.pull Ux V₀ (fun y => modelCoord a (eN y)))
        hcompat_x hcompat_2 Subset.rfl hV1_sub_V₀
        (ψ.pull_hol Ux V₀ _ hcompat_x (hcoordN_near a))
      have hchain : EqModOrder P.divN (k + 1) V1
          (fun y => modelCoord a (eN (H (K y)))) (fun y => modelCoord a (eN y)) := by
        have hhol_HK : IsHolNearD P.divN V1 (fun y => modelCoord a (eN (H (K y)))) :=
          isHolNearD_of_isHolOn hV1_open (((hcoordN_hol a).comp hH_hol hH_maps).comp
            (hK_hol.mono Set.inter_subset_left) (fun _ h => h.2))
        have hhol_pHK := ψ.push_hol Ux V1 _ hcompat_2
          (isHolNearD_of_isHolOn hUx_open ((hcoordN_hol a).comp hH_hol hH_maps))
        have hhol_p1 := ψ.push_hol Ux V1 _ hcompat_2
          (ψ.pull_hol Ux V₀ _ hcompat_x (hcoordN_near a))
        have hhol_p0 : IsHolNearD P.divN V1
            (ψ.push Ux V₀ (ψ.pull Ux V₀ (fun y => modelCoord a (eN y)))) :=
          isHolNearD_mono hV1_open hV1_sub_V₀
            (ψ.push_hol Ux V₀ _ hcompat_x (ψ.pull_hol Ux V₀ _ hcompat_x (hcoordN_near a)))
        have hhol_c : IsHolNearD P.divN V1 (fun y => modelCoord a (eN y)) :=
          isHolNearD_mono hV1_open hV1_sub_V₀ (hcoordN_near a)
        have step1 := eqModOrder_symm hhol_pHK hhol_HK hpush2
        have step2 := eqModOrder_symm hhol_p1 hhol_pHK hcongr
        have step3 : EqModOrder P.divN (k + 1) V1
            (ψ.push Ux V₀ (ψ.pull Ux V₀ (fun y => modelCoord a (eN y))))
            (fun y => modelCoord a (eN y)) :=
          fun z hz e he hze m hm => hpp z ⟨hV1_sub_V₀ hz.1, hz.2⟩ e he hze m hm
        exact eqModOrder_trans hhol_HK hhol_pHK hhol_c step1
          (eqModOrder_trans hhol_pHK hhol_p1 hhol_c step2
            (eqModOrder_trans hhol_p1 hhol_p0 hhol_c hpr step3))
      have hev_id : ((fun y => modelCoord a (eN y)) ∘ eN.symm) =ᶠ[𝓝 (eN (P.zeroSec x))]
          (fun z => modelCoord a z) := by
        filter_upwards [eN.open_target.mem_nhds (eN.map_source hyeN)] with z hz
        simp [eN.right_inv hz]
      have hs1 := contDiffAt_hol_chart hV1_open
        (((hcoordN_hol a).comp hH_hol hH_maps).comp
          (hK_hol.mono Set.inter_subset_left) (fun _ h => h.2)) heN hyV1 hyeN
      have hs2 := contDiffAt_hol_chart hV1_open
        ((hcoordN_hol a).mono hV1_sub_V₀) heN hyV1 hyeN
      have hres := (iteratedFDeriv_eq_of_sub_eq_zero hs1 hs2 (j := i)).mp
        (hchain (P.zeroSec x) ⟨hyV1, P.zeroSec_mapsTo hx⟩ eN heN hyeN i (by omega))
      rw [(hev_id.iteratedFDeriv ℂ i).eq_of_nhds] at hres
      exact hres
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congrFun (congrArg DFunLike.coe hjet1) (fun _ : Fin 1 => v)
    simpa [iteratedFDeriv_one_apply, fderiv_id] using h1
  -- Chain rule gives mutual inverse `L₁, L₂ : Model n →L[ℂ] Model n`!
  let L₁ : Model n →L[ℂ] Model n := fderiv ℂ (eN ∘ H ∘ eX.symm) (eX x)
  let L₂ : Model n →L[ℂ] Model n := fderiv ℂ (eX ∘ K ∘ eN.symm) (eN (P.zeroSec x))
  have hH_val : (eN ∘ H ∘ eX.symm) (eX x) = eN (P.zeroSec x) := by
    simp [eX.left_inv hxeX, hH_fix x ⟨hxUx, hx⟩]
  have hK_val : (eX ∘ K ∘ eN.symm) (eN (P.zeroSec x)) = eX x := by
    simp [eN.left_inv hyeN, hK_fix _ ⟨hyVx, P.zeroSec_mapsTo hx⟩, P.zeroSec_left_inv x hx]
  have hL₂₁ : L₂.comp L₁ = ContinuousLinearMap.id ℂ (Model n) := by
    have hcomp := fderiv_comp (eX x)
      (by rw [hH_val]; exact hK_cd.differentiableAt (by simp))
      (hH_cd.differentiableAt (by simp))
    rw [← hKH_id, hcomp, hH_val]
  have hL₁₂ : L₁.comp L₂ = ContinuousLinearMap.id ℂ (Model n) := by
    have hcomp := fderiv_comp (eN (P.zeroSec x))
      (by rw [hK_val]; exact hH_cd.differentiableAt (by simp))
      (hK_cd.differentiableAt (by simp))
    rw [← hHK_id, hcomp, hK_val]
  let L : Model n ≃L[ℝ] Model n :=
    ContinuousLinearEquiv.equivOfInverse (L₁.restrictScalars ℝ) (L₂.restrictScalars ℝ)
      (fun v => by
        have := congrFun (congrArg DFunLike.coe hL₂₁) v
        simpa using this)
      (fun v => by
        have := congrFun (congrArg DFunLike.coe hL₁₂) v
        simpa using this)
  have hfd_R : HasFDerivAt (eN ∘ H ∘ eX.symm) (L : Model n →L[ℝ] Model n) (eX x) := by
    have hfd_C : HasFDerivAt (eN ∘ H ∘ eX.symm) L₁ (eX x) :=
      (hH_cd.differentiableAt (by simp)).hasFDerivAt
    exact hfd_C.restrictScalars ℝ
  exact ⟨eX, eN, c, r, Ux, H, L, heX, heN, hr_pos, hr_sub, hxUx, hUx_sub_eX, hcompat_x,
    hH_maps, hH_hol, hH_fix, hH_pull_all, hfd_R⟩

/-- Canonical uniqueness of the smooth `k`-jet realizing `ψ : InfNbhdIso P (k + 1)`. -/
private lemma realizesInfIso_unique {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (k : ℕ) (ψ : InfNbhdIso P (k + 1))
    {F₁ F₂ : TubularDiffeo P}
    (h₁ : RealizesInfIso P k F₁ ψ) (h₂ : RealizesInfIso P k F₂ ψ) :
    SameSmoothJetAlongD P k F₁ F₂ := by
  intro x hx eX heX hxeX eN heN hyeN j hj
  obtain ⟨U₁, V₁, H₁, hc₁, hx₁, _, hh₁, hf₁, hp₁, hjet₁⟩ := h₁ x hx
  obtain ⟨U₂, V₂, H₂, hc₂, hx₂, _, hh₂, hf₂, hp₂, hjet₂⟩ := h₂ x hx
  have h12 := local_hol_realizations_same_jet P k ψ hx hc₁ hc₂ hx₁ hx₂ hh₁ hh₂ hf₁ hf₂ hp₁ hp₂
    eX heX hxeX eN heN hyeN j hj
  exact (hjet₁ eX heX hxeX eN heN hyeN j hj).trans
    (h12.trans (hjet₂ eX heX hxeX eN heN hyeN j hj).symm)

/-- Injectivity: two `InfNbhdIso P (k + 1)` realized by diffeomorphisms with the same `k`-jet along
`D` are equivalent as sheaf morphisms `O_N / p^{k+1} ≃ O_X / m^{k+1}`. -/
private lemma realizesInfIso_injective {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (k : ℕ)
    {ψ₁ ψ₂ : InfNbhdIso P (k + 1)} {F₁ F₂ : TubularDiffeo P}
    (h₁ : RealizesInfIso P k F₁ ψ₁) (h₂ : RealizesInfIso P k F₂ ψ₂)
    (hsame : SameSmoothJetAlongD P k F₁ F₂) :
    InfNbhdIso.Equiv ψ₁ ψ₂ := by
  intro U V h hcompat hh x hx eX heX hxeX j hj
  obtain ⟨U₁, V₁, H₁, hc₁, hx₁, _, hh₁, hf₁, hp₁, hjet₁⟩ := h₁ x hx.2
  obtain ⟨U₂, V₂, H₂, hc₂, hx₂, _, hh₂, hf₂, hp₂, hjet₂⟩ := h₂ x hx.2
  obtain ⟨eN, heN, hyeN, _⟩ := P.divN.exists_adaptedChart (P.zeroSec x) (P.zeroSec_mapsTo hx.2)
  -- Common compatible open `(U', V')` inside `(U, V)`, `(U₁, V₁)`, `(U₂, V₂)`!
  let V' : Set N := V ∩ V₁ ∩ V₂ ∩ eN.source
  have hV'_open : IsOpen V' := ((hcompat.2.1.inter hc₁.2.1).inter hc₂.2.1).inter eN.open_source
  let U' : Set X := U ∩ (U₁ ∩ H₁ ⁻¹' V') ∩ (U₂ ∩ H₂ ⁻¹' V')
  have hU'_open : IsOpen U' :=
    (hcompat.1.inter (hh₁.continuousOn.isOpen_inter_preimage hc₁.1 hV'_open)).inter
      (hh₂.continuousOn.isOpen_inter_preimage hc₂.1 hV'_open)
  have hxV' : P.zeroSec x ∈ V' := by
    have h0 : P.zeroSec x ∈ V ∩ P.divN.carrier := by rw [← hcompat.2.2]; exact ⟨x, hx, rfl⟩
    have h1' : P.zeroSec x ∈ V₁ ∩ P.divN.carrier := by
      rw [← hc₁.2.2]; exact ⟨x, ⟨hx₁, hx.2⟩, rfl⟩
    have h2' : P.zeroSec x ∈ V₂ ∩ P.divN.carrier := by
      rw [← hc₂.2.2]; exact ⟨x, ⟨hx₂, hx.2⟩, rfl⟩
    exact ⟨⟨⟨h0.1, h1'.1⟩, h2'.1⟩, hyeN⟩
  have hxU' : x ∈ U' := by
    refine ⟨⟨hx.1, ⟨hx₁, ?_⟩⟩, ⟨hx₂, ?_⟩⟩
    · simp only [Set.mem_preimage, hf₁ x ⟨hx₁, hx.2⟩]; exact hxV'
    · simp only [Set.mem_preimage, hf₂ x ⟨hx₂, hx.2⟩]; exact hxV'
  have hcompat' : CompatOpens P U' V' := by
    refine ⟨hU'_open, hV'_open, ?_⟩
    ext r; constructor
    · rintro ⟨q, ⟨⟨⟨_, ⟨hq1, hqH1⟩⟩, _⟩, hqD⟩, rfl⟩
      simp only [Set.mem_preimage, hf₁ q ⟨hq1, hqD⟩] at hqH1
      exact ⟨hqH1, P.zeroSec_mapsTo hqD⟩
    · rintro ⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hreN⟩, hrDN⟩
      have hq0 : r ∈ P.zeroSec '' (U ∩ P.divX.carrier) := by rw [hcompat.2.2]; exact ⟨hr0, hrDN⟩
      have hq1 : r ∈ P.zeroSec '' (U₁ ∩ P.divX.carrier) := by rw [hc₁.2.2]; exact ⟨hr1, hrDN⟩
      have hq2 : r ∈ P.zeroSec '' (U₂ ∩ P.divX.carrier) := by rw [hc₂.2.2]; exact ⟨hr2, hrDN⟩
      obtain ⟨q₀, ⟨hq0U, hq0D⟩, rfl⟩ := hq0
      obtain ⟨q₁, ⟨hq1U, hq1D⟩, hqeq1⟩ := hq1
      obtain ⟨q₂, ⟨hq2U, hq2D⟩, hqeq2⟩ := hq2
      have heq1 : q₀ = q₁ := by
        have h := congrArg P.zeroSecInv hqeq1
        rw [P.zeroSec_left_inv q₁ hq1D, P.zeroSec_left_inv q₀ hq0D] at h
        exact h.symm
      have heq2 : q₀ = q₂ := by
        have h := congrArg P.zeroSecInv hqeq2
        rw [P.zeroSec_left_inv q₂ hq2D, P.zeroSec_left_inv q₀ hq0D] at h
        exact h.symm
      subst heq1; subst heq2
      refine ⟨q₀, ⟨⟨⟨hq0U, ⟨hq1U, ?_⟩⟩, ⟨hq2U, ?_⟩⟩, hq0D⟩, rfl⟩
      · simp only [Set.mem_preimage, hf₁ q₀ ⟨hq1U, hq0D⟩]; exact ⟨⟨⟨hr0, hr1⟩, hr2⟩, hreN⟩
      · simp only [Set.mem_preimage, hf₂ q₀ ⟨hq2U, hq0D⟩]; exact ⟨⟨⟨hr0, hr1⟩, hr2⟩, hreN⟩
  have hU'_subU : U' ⊆ U := fun q hq => hq.1.1
  have hU'_sub1 : U' ⊆ U₁ := fun q hq => hq.1.2.1
  have hU'_sub2 : U' ⊆ U₂ := fun q hq => hq.2.1
  have hV'_subV : V' ⊆ V := fun r hr => hr.1.1.1
  have hV'_sub1 : V' ⊆ V₁ := fun r hr => hr.1.1.2
  have hV'_sub2 : V' ⊆ V₂ := fun r hr => hr.1.2
  have hm1' : MapsTo H₁ U' V' := fun q hq => hq.1.2.2
  have hm2' : MapsTo H₂ U' V' := fun q hq => hq.2.2
  -- First, `H₁` and `H₂` have the same REAL `k`-jet at `x`, hence the same COMPLEX `k`-jet!
  have hcd1 : ContDiffAt ℂ ∞ (eN ∘ H₁ ∘ eX.symm) (eX x) :=
    contDiffAt_hol_map_chart hc₁.1 hh₁ heX heN hx₁ hxeX (by rw [hf₁ x ⟨hx₁, hx.2⟩]; exact hyeN)
  have hcd2 : ContDiffAt ℂ ∞ (eN ∘ H₂ ∘ eX.symm) (eX x) :=
    contDiffAt_hol_map_chart hc₂.1 hh₂ heX heN hx₂ hxeX (by rw [hf₂ x ⟨hx₂, hx.2⟩]; exact hyeN)
  have hH_same_real : ∀ i ≤ k,
      iteratedFDeriv ℝ i (eN ∘ H₁ ∘ eX.symm) (eX x) =
        iteratedFDeriv ℝ i (eN ∘ H₂ ∘ eX.symm) (eX x) := fun i hi =>
    (hjet₁ eX heX hxeX eN heN hyeN i hi).symm.trans
      ((hsame x hx.2 eX heX hxeX eN heN hyeN i hi).trans
        (hjet₂ eX heX hxeX eN heN hyeN i hi))
  -- Therefore `(h ∘ H₁) ∘ eX.symm` and `(h ∘ H₂) ∘ eX.symm` have the same REAL (hence COMPLEX)
  -- `j`-th derivative at `eX x`!
  have hh_cd : ContDiffAt ℂ ∞ (h ∘ eN.symm) (eN (P.zeroSec x)) :=
    contDiffAt_holNearD_chart (isHolNearD_mono hV'_open hV'_subV hh) heN
      ⟨hxV', P.zeroSec_mapsTo hx.2⟩ hyeN
  have hev_h1 : ((h ∘ H₁) ∘ eX.symm) =ᶠ[𝓝 (eX x)] ((h ∘ eN.symm) ∘ (eN ∘ H₁ ∘ eX.symm)) := by
    have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹' U') :=
      eX.continuousOn_symm.isOpen_inter_preimage eX.open_target hU'_open
    have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹' U' := by
      refine ⟨eX.map_source hxeX, ?_⟩
      simp only [Set.mem_preimage, eX.left_inv hxeX]; exact hxU'
    filter_upwards [hopen.mem_nhds hmem] with y hy
    simp only [Function.comp_def, eN.left_inv (hm1' hy.2).2]
  have hev_h2 : ((h ∘ H₂) ∘ eX.symm) =ᶠ[𝓝 (eX x)] ((h ∘ eN.symm) ∘ (eN ∘ H₂ ∘ eX.symm)) := by
    have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹' U') :=
      eX.continuousOn_symm.isOpen_inter_preimage eX.open_target hU'_open
    have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹' U' := by
      refine ⟨eX.map_source hxeX, ?_⟩
      simp only [Set.mem_preimage, eX.left_inv hxeX]; exact hxU'
    filter_upwards [hopen.mem_nhds hmem] with y hy
    simp only [Function.comp_def, eN.left_inv (hm2' hy.2).2]
  have hhH1_cd : ContDiffAt ℂ ∞ ((h ∘ H₁) ∘ eX.symm) (eX x) :=
    contDiffAt_holNearD_chart
      (isHolNearD_comp_hol hU'_open (hh₁.mono hU'_sub1) hm1'
        (fun q hq => by rw [hf₁ q ⟨hU'_sub1 hq.1, hq.2⟩]; exact P.zeroSec_mapsTo hq.2)
        (isHolNearD_mono hV'_open hV'_subV hh))
      heX ⟨hxU', hx.2⟩ hxeX
  have hhH2_cd : ContDiffAt ℂ ∞ ((h ∘ H₂) ∘ eX.symm) (eX x) :=
    contDiffAt_holNearD_chart
      (isHolNearD_comp_hol hU'_open (hh₂.mono hU'_sub2) hm2'
        (fun q hq => by rw [hf₂ q ⟨hU'_sub2 hq.1, hq.2⟩]; exact P.zeroSec_mapsTo hq.2)
        (isHolNearD_mono hV'_open hV'_subV hh))
      heX ⟨hxU', hx.2⟩ hxeX
  have hreal_hH : iteratedFDeriv ℝ j ((h ∘ H₁) ∘ eX.symm) (eX x) =
      iteratedFDeriv ℝ j ((h ∘ H₂) ∘ eX.symm) (eX x) := by
    rw [(hev_h1.iteratedFDeriv ℝ j).eq_of_nhds, (hev_h2.iteratedFDeriv ℝ j).eq_of_nhds]
    have hv1 : (eN ∘ H₁ ∘ eX.symm) (eX x) = eN (P.zeroSec x) := by
      simp [eX.left_inv hxeX, hf₁ x ⟨hx₁, hx.2⟩]
    have hv2 : (eN ∘ H₂ ∘ eX.symm) (eX x) = eN (P.zeroSec x) := by
      simp [eX.left_inv hxeX, hf₂ x ⟨hx₂, hx.2⟩]
    exact iteratedFDeriv_comp_congr_le (hcd1.restrict_scalars ℝ) (hcd2.restrict_scalars ℝ)
      (by rw [hv1]; exact hh_cd.restrict_scalars ℝ)
      (by rw [hv2]; exact hh_cd.restrict_scalars ℝ)
      hH_same_real (fun _ _ => by rw [hv1, hv2]) j (Nat.lt_succ_iff.mp hj)
  have hcomplex_hH : iteratedFDeriv ℂ j ((h ∘ H₁) ∘ eX.symm) (eX x) =
      iteratedFDeriv ℂ j ((h ∘ H₂) ∘ eX.symm) (eX x) := by
    ext v
    have := congrFun (congrArg DFunLike.coe hreal_hH) v
    rwa [iteratedFDeriv_real_eq_complex hhH1_cd j,
      iteratedFDeriv_real_eq_complex hhH2_cd j] at this
  -- Chain `ψ₁.pull U V h ≡ ψ₁.pull U' V' h ≡ h ∘ H₁ ≡ h ∘ H₂ ≡ ψ₂.pull U' V' h ≡ ψ₂.pull U V h`!
  have hs_p1U := contDiffAt_holNearD_chart
    (isHolNearD_mono hU'_open hU'_subU (ψ₁.pull_hol U V h hcompat hh)) heX ⟨hxU', hx.2⟩ hxeX
  have hs_p2U := contDiffAt_holNearD_chart
    (isHolNearD_mono hU'_open hU'_subU (ψ₂.pull_hol U V h hcompat hh)) heX ⟨hxU', hx.2⟩ hxeX
  have hs_p1' := contDiffAt_holNearD_chart
    (ψ₁.pull_hol U' V' h hcompat' (isHolNearD_mono hV'_open hV'_subV hh)) heX ⟨hxU', hx.2⟩ hxeX
  have hs_p2' := contDiffAt_holNearD_chart
    (ψ₂.pull_hol U' V' h hcompat' (isHolNearD_mono hV'_open hV'_subV hh)) heX ⟨hxU', hx.2⟩ hxeX
  have hr1 := (iteratedFDeriv_eq_of_sub_eq_zero hs_p1' hs_p1U (j := j)).mp
    (ψ₁.pull_restrict U U' V V' h hcompat hcompat' hU'_subU hV'_subV hh
      x ⟨hxU', hx.2⟩ eX heX hxeX j hj)
  have hr2 := (iteratedFDeriv_eq_of_sub_eq_zero hs_p2' hs_p2U (j := j)).mp
    (ψ₂.pull_restrict U U' V V' h hcompat hcompat' hU'_subU hV'_subV hh
      x ⟨hxU', hx.2⟩ eX heX hxeX j hj)
  have ha1 := (iteratedFDeriv_eq_of_sub_eq_zero hs_p1' hhH1_cd (j := j)).mp
    (hp₁ U' V' h hcompat' hU'_sub1 hV'_sub1 hm1' (isHolNearD_mono hV'_open hV'_subV hh)
      x ⟨hxU', hx.2⟩ eX heX hxeX j hj)
  have ha2 := (iteratedFDeriv_eq_of_sub_eq_zero hs_p2' hhH2_cd (j := j)).mp
    (hp₂ U' V' h hcompat' hU'_sub2 hV'_sub2 hm2' (isHolNearD_mono hV'_open hV'_subV hh)
      x ⟨hxU', hx.2⟩ eX heX hxeX j hj)
  exact (iteratedFDeriv_eq_of_sub_eq_zero hs_p1U hs_p2U (j := j)).mpr
    (hr1.symm.trans (ha1.trans (hcomplex_hH.trans (ha2.symm.trans hr2))))

/-- Naturality (equivariance) of `RealizesInfIso` under post-composition by any holomorphic tubular
automorphism `γ : TubularBiholoAuto P`. -/
private lemma realizesInfIso_postComp {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (k : ℕ)
    {γ : TubularBiholoAuto P} {ψ ψ' : InfNbhdIso P (k + 1)} {F F' : TubularDiffeo P}
    (hreal : RealizesInfIso P k F ψ)
    (hpost_iso : IsPostCompInfIso P (k + 1) γ ψ ψ')
    (hpost_dif : IsPostCompDiffeo P γ F F') :
    RealizesInfIso P k F' ψ' := by
  obtain ⟨U_pc, hU_pc_sub, hU_pc_open, hD_sub_Upc, hF_maps_γ, hF'_eq⟩ := hpost_dif
  intro x hx
  obtain ⟨Ux, Vx, H, hcompat, hxUx, hH_maps, hH_hol, hH_fix, hH_pull, hH_jet⟩ := hreal x hx
  let Vx' : Set N := Vx ∩ γ.source
  have hVx'_open : IsOpen Vx' := hcompat.2.1.inter γ.isOpen_source
  let Wx : Set N := γ.target ∩ γ.invFun ⁻¹' Vx'
  have hWx_open : IsOpen Wx :=
    γ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage γ.isOpen_target hVx'_open
  let Ux' : Set X := Ux ∩ H ⁻¹' Vx'
  have hUx'_open : IsOpen Ux' := hH_hol.continuousOn.isOpen_inter_preimage hcompat.1 hVx'_open
  have hγ_inv_fix : ∀ y ∈ P.divN.carrier, γ.invFun y = y := fun y hy => by
    have := γ.left_inv y (γ.divN_subset_source hy)
    rwa [γ.fixes_DN y hy] at this
  have hcompat_new : CompatOpens P Ux' Wx := by
    refine ⟨hUx'_open, hWx_open, ?_⟩
    ext r; constructor
    · rintro ⟨q, ⟨⟨hqU, hqH⟩, hqD⟩, rfl⟩
      simp only [Set.mem_preimage, hH_fix q ⟨hqU, hqD⟩] at hqH
      refine ⟨⟨γ.divN_subset_target (P.zeroSec_mapsTo hqD), ?_⟩, P.zeroSec_mapsTo hqD⟩
      simp only [Set.mem_preimage, hγ_inv_fix _ (P.zeroSec_mapsTo hqD)]
      exact hqH
    · rintro ⟨⟨_, hrInv⟩, hrDN⟩
      simp only [Set.mem_preimage, hγ_inv_fix r hrDN] at hrInv
      have hrV : r ∈ Vx ∩ P.divN.carrier := ⟨hrInv.1, hrDN⟩
      rw [← hcompat.2.2] at hrV
      obtain ⟨q, ⟨hqU, hqD⟩, rfl⟩ := hrV
      refine ⟨q, ⟨⟨hqU, ?_⟩, hqD⟩, rfl⟩
      simp only [Set.mem_preimage, hH_fix q ⟨hqU, hqD⟩]
      exact hrInv
  have hxVx' : P.zeroSec x ∈ Vx' := by
    have : P.zeroSec x ∈ Vx ∩ P.divN.carrier := by rw [← hcompat.2.2]; exact ⟨x, ⟨hxUx, hx⟩, rfl⟩
    exact ⟨this.1, γ.divN_subset_source this.2⟩
  have hxUx' : x ∈ Ux' := ⟨hxUx, by simp only [Set.mem_preimage, hH_fix x ⟨hxUx, hx⟩]; exact hxVx'⟩
  let H' : X → N := γ.toFun ∘ H
  have hH'_maps : MapsTo H' Ux' Wx := by
    intro q hq
    refine ⟨γ.mapsTo hq.2.2, ?_⟩
    simp only [Set.mem_preimage, H', Function.comp_def, γ.left_inv _ hq.2.2]
    exact hq.2
  have hH'_hol : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H' Ux' :=
    γ.contMDiffOn_toFun.comp (hH_hol.mono Set.inter_subset_left) (fun _ h => h.2.2)
  have hH'_fix : ∀ q ∈ Ux' ∩ P.divX.carrier, H' q = P.zeroSec q := fun q hq => by
    simp only [H', Function.comp_def, hH_fix q ⟨hq.1.1, hq.2⟩,
      γ.fixes_DN _ (P.zeroSec_mapsTo hq.2)]
  refine ⟨Ux', Wx, H', hcompat_new, hxUx', hH'_maps, hH'_hol, hH'_fix, ?_, ?_⟩
  · intro U' W' h hcompat' hU' hW' hm' hh
    let V_pre : Set N := γ.source ∩ γ.toFun ⁻¹' W'
    have hVpre_open : IsOpen V_pre :=
      γ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage γ.isOpen_source hcompat'.2.1
    have hcompat_pre : CompatOpens P U' V_pre := by
      refine ⟨hcompat'.1, hVpre_open, ?_⟩
      rw [hcompat'.2.2]
      ext y; constructor
      · rintro ⟨hyW', hyDN⟩
        exact ⟨⟨γ.divN_subset_source hyDN, by simp [γ.fixes_DN y hyDN, hyW']⟩, hyDN⟩
      · rintro ⟨⟨_, hypre⟩, hyDN⟩
        simp only [Set.mem_preimage, γ.fixes_DN y hyDN] at hypre
        exact ⟨hypre, hyDN⟩
    have hVpre_sub_Vx : V_pre ⊆ Vx := fun y hy => by
      have hγy : γ.toFun y ∈ Wx := hW' hy.2
      have hinv := hγy.2
      simp only [Set.mem_preimage, γ.left_inv y hy.1] at hinv
      exact hinv.1
    have hH_maps_pre : MapsTo H U' V_pre := fun q hq => ⟨(hU' hq).2.2, hm' hq⟩
    have hhγ_hol : IsHolNearD P.divN V_pre (h ∘ γ.toFun) :=
      isHolNearD_comp_hol hVpre_open (γ.contMDiffOn_toFun.mono Set.inter_subset_left)
        (fun _ h => h.2) (fun y hy => by rw [γ.fixes_DN y hy.2]; exact hy.2) hh
    have h1 := hpost_iso U' W' h hcompat' (hW'.trans Set.inter_subset_left) hh
    have h2 := hH_pull U' V_pre (h ∘ γ.toFun) hcompat_pre
      (hU'.trans Set.inter_subset_left) hVpre_sub_Vx hH_maps_pre hhγ_hol
    exact eqModOrder_trans
      (ψ'.pull_hol U' W' h hcompat' hh)
      (ψ.pull_hol U' V_pre (h ∘ γ.toFun) hcompat_pre hhγ_hol)
      (isHolNearD_comp_hol hcompat'.1 (hH'_hol.mono hU') hm'
        (fun q hq => by rw [hH'_fix q ⟨hU' hq.1, hq.2⟩]; exact P.zeroSec_mapsTo hq.2) hh) h1 h2
  · intro eX heX hxeX eN heN hyeN j hj
    -- Both `F'` and `H'` equal `γ.toFun ∘ F` and `γ.toFun ∘ H` near `x`, and `F` and `H` share the
    -- same real `k`-jet at `x`!
    obtain ⟨eN₀, heN₀, hyeN₀, _⟩ := P.divN.exists_adaptedChart (P.zeroSec x) (P.zeroSec_mapsTo hx)
    have hγ_cd : ContDiffAt ℝ ∞ (eN ∘ γ.toFun ∘ eN₀.symm) (eN₀ (P.zeroSec x)) :=
      (contDiffAt_hol_map_chart γ.isOpen_source γ.contMDiffOn_toFun heN₀ heN
        (γ.divN_subset_source (P.zeroSec_mapsTo hx)) hyeN₀
        (by rw [γ.fixes_DN _ (P.zeroSec_mapsTo hx)]; exact hyeN)).restrict_scalars ℝ
    have hF_cd : ContDiffAt ℝ ∞ (eN₀ ∘ F.toFun ∘ eX.symm) (eX x) :=
      contDiffAt_real_map_chart F.isOpen_source F.contMDiffOn_toFun heX heN₀
        (F.divX_subset hx) hxeX (by rw [F.fixes_D x hx]; exact hyeN₀)
    have hH_cd : ContDiffAt ℝ ∞ (eN₀ ∘ H ∘ eX.symm) (eX x) :=
      (contDiffAt_hol_map_chart hcompat.1 hH_hol heX heN₀ hxUx hxeX
        (by rw [hH_fix x ⟨hxUx, hx⟩]; exact hyeN₀)).restrict_scalars ℝ
    have hev_F' : (eN ∘ F'.toFun ∘ eX.symm) =ᶠ[𝓝 (eX x)]
        ((eN ∘ γ.toFun ∘ eN₀.symm) ∘ (eN₀ ∘ F.toFun ∘ eX.symm)) := by
      have hopen_U : IsOpen (U_pc ∩ F.toFun ⁻¹' eN₀.source) :=
        (F.contMDiffOn_toFun.mono (hU_pc_sub.trans Set.inter_subset_left)).continuousOn
          |>.isOpen_inter_preimage hU_pc_open eN₀.open_source
      have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹' (U_pc ∩ F.toFun ⁻¹' eN₀.source)) :=
        eX.continuousOn_symm.isOpen_inter_preimage eX.open_target hopen_U
      have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹' (U_pc ∩ F.toFun ⁻¹' eN₀.source) := by
        refine ⟨eX.map_source hxeX, ?_⟩
        simp only [Set.mem_preimage, eX.left_inv hxeX]
        exact ⟨hD_sub_Upc hx, by simp [F.fixes_D x hx, hyeN₀]⟩
      filter_upwards [hopen.mem_nhds hmem] with y hy
      simp only [Function.comp_def, hF'_eq _ hy.2.1, eN₀.left_inv hy.2.2]
    have hev_H' : (eN ∘ H' ∘ eX.symm) =ᶠ[𝓝 (eX x)]
        ((eN ∘ γ.toFun ∘ eN₀.symm) ∘ (eN₀ ∘ H ∘ eX.symm)) := by
      have hopen_U : IsOpen (Ux' ∩ H ⁻¹' eN₀.source) :=
        (hH_hol.mono Set.inter_subset_left).continuousOn.isOpen_inter_preimage hUx'_open
          eN₀.open_source
      have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹' (Ux' ∩ H ⁻¹' eN₀.source)) :=
        eX.continuousOn_symm.isOpen_inter_preimage eX.open_target hopen_U
      have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹' (Ux' ∩ H ⁻¹' eN₀.source) := by
        refine ⟨eX.map_source hxeX, ?_⟩
        simp only [Set.mem_preimage, eX.left_inv hxeX]
        exact ⟨hxUx', by simp [hH_fix x ⟨hxUx, hx⟩, hyeN₀]⟩
      filter_upwards [hopen.mem_nhds hmem] with y hy
      simp only [Function.comp_def, H', eN₀.left_inv hy.2.2]
    rw [(hev_F'.iteratedFDeriv ℝ j).eq_of_nhds, (hev_H'.iteratedFDeriv ℝ j).eq_of_nhds]
    have hvF : (eN₀ ∘ F.toFun ∘ eX.symm) (eX x) = eN₀ (P.zeroSec x) := by
      simp [eX.left_inv hxeX, F.fixes_D x hx]
    have hvH : (eN₀ ∘ H ∘ eX.symm) (eX x) = eN₀ (P.zeroSec x) := by
      simp [eX.left_inv hxeX, hH_fix x ⟨hxUx, hx⟩]
    exact iteratedFDeriv_comp_congr_le hF_cd hH_cd
      (by rw [hvF]; exact hγ_cd) (by rw [hvH]; exact hγ_cd)
      (fun i hi => hH_jet eX heX hxeX eN₀ heN₀ hyeN₀ i hi)
      (fun _ _ => by rw [hvF, hvH]) j hj

/-- In a Hausdorff complex manifold, every compact subset `K` contained in an open set `W` has an
open neighbourhood `A` with `K ⊆ A` and `closure A ⊆ W` (using closed chart balls!). -/
private lemma exists_open_closure_subset {n : ℕ} {X : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    {K W : Set X} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ A : Set X, IsOpen A ∧ K ⊆ A ∧ closure A ⊆ W := by
  have hpt : ∀ x ∈ K, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ closure O ⊆ W := by
    intro x hx
    let e := chartAt (Model n) x
    have hxe : x ∈ e.source := mem_chart_source (Model n) x
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
    have hmem : e x ∈ e.target ∩ e.symm ⁻¹' W :=
      ⟨e.map_source hxe, by simp [e.left_inv hxe, hKW hx]⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen _ hmem
    let O : Set X := e.source ∩ e ⁻¹' Metric.ball (e x) (δ / 2)
    let C : Set X := e.symm '' Metric.closedBall (e x) (δ / 2)
    have hO_open : IsOpen O :=
      e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hC_sub_W : C ⊆ W := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hδ_sub (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hy)).2
    have hC_compact : IsCompact C := by
      have hsub_tgt : Metric.closedBall (e x) (δ / 2) ⊆ e.target := fun y hy =>
        (hδ_sub (Metric.closedBall_subset_ball (half_lt_self hδ_pos) hy)).1
      exact (isCompact_closedBall (e x) (δ / 2)).image_of_continuousOn
        (e.continuousOn_symm.mono hsub_tgt)
    have hO_sub_C : O ⊆ C := fun q hq =>
      ⟨e q, Metric.ball_subset_closedBall hq.2, e.left_inv hq.1⟩
    exact ⟨O, hO_open, ⟨hxe, Metric.mem_ball_self (half_pos hδ_pos)⟩,
      (closure_minimal hO_sub_C hC_compact.isClosed).trans hC_sub_W⟩
  choose O hO_open hO_mem hO_cl using hpt
  obtain ⟨t, ht_sub, ht_cov⟩ := hK.elim_nhds_subcover (fun x => if hx : x ∈ K then O x hx else ∅)
    (fun x hx => by simp [hx, (hO_open x hx).mem_nhds (hO_mem x hx)])
  let A : Set X := ⋃ x ∈ t, if hx : x ∈ K then O x hx else ∅
  refine ⟨A, isOpen_biUnion fun x _ => ?_, ht_cov, ?_⟩
  · split_ifs with hx
    · exact hO_open x hx
    · exact isOpen_empty
  · have hcl_sub : closure A ⊆ ⋃ x ∈ t, closure (if hx : x ∈ K then O x hx else ∅) :=
      closure_minimal (Set.iUnion₂_mono fun _ _ => subset_closure)
        (isClosed_biUnion_finset fun _ _ => isClosed_closure)
    refine hcl_sub.trans (Set.iUnion₂_subset fun x hx => ?_)
    have hxK : x ∈ K := ht_sub x hx
    simpa [hxK] using hO_cl x hxK

/-- A local holomorphic realization piece covering a compact subset `K ⊆ D`, with target a convex
chart ball `eN.symm '' Metric.ball c r` in `N`. -/
private structure GluingPiece {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (k : ℕ) (ψ : InfNbhdIso P (k + 1)) where
  K : Set X
  hK_compact : IsCompact K
  hK_sub_D : K ⊆ P.divX.carrier
  eX : OpenPartialHomeomorph X (Model n)
  eN : OpenPartialHomeomorph N (Model n)
  heX : eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X
  heN : eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N
  c : Model n
  r : ℝ
  hr_pos : 0 < r
  hr_sub : Metric.ball c r ⊆ eX.target ∩ eN.target
  U : Set X
  hK_sub_U : K ⊆ U
  hU_sub_eX : U ⊆ eX.source
  hcompat : CompatOpens P U (eN.symm '' Metric.ball c r)
  H : X → N
  hH_maps : MapsTo H U (eN.symm '' Metric.ball c r)
  hH_hol : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H U
  hH_fix : ∀ q ∈ U ∩ P.divX.carrier, H q = P.zeroSec q
  hH_pull : ∀ U' V' h, CompatOpens P U' V' → U' ⊆ U → V' ⊆ eN.symm '' Metric.ball c r →
    MapsTo H U' V' → IsHolNearD P.divN V' h →
    EqModOrder P.divX (k + 1) U' (ψ.pull U' V' h) (h ∘ H)

/-- Smooth `k`-jet agreement of a smooth map `F` on an open `W` with `ψ : InfNbhdIso P (k + 1)` at
every `x ∈ W ∩ D`. -/
private def MatchesInfIsoJetOn {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (k : ℕ) (ψ : InfNbhdIso P (k + 1))
    (W : Set X) (F : X → N) : Prop :=
  ∀ x ∈ W ∩ P.divX.carrier,
    ∃ (Ux : Set X) (Vx : Set N) (H : X → N),
      CompatOpens P Ux Vx ∧ x ∈ Ux ∧ MapsTo H Ux Vx ∧
      ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, Model n) ∞ H Ux ∧
      (∀ q ∈ Ux ∩ P.divX.carrier, H q = P.zeroSec q) ∧
      (∀ U' V' h, CompatOpens P U' V' → U' ⊆ Ux → V' ⊆ Vx → MapsTo H U' V' →
        IsHolNearD P.divN V' h → EqModOrder P.divX (k + 1) U' (ψ.pull U' V' h) (h ∘ H)) ∧
      (∀ eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X, x ∈ eX.source →
        ∀ eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N, P.zeroSec x ∈ eN.source →
          ∀ j ≤ k,
            iteratedFDeriv ℝ j (eN ∘ F ∘ eX.symm) (eX x) =
              iteratedFDeriv ℝ j (eN ∘ H ∘ eX.symm) (eX x))

/-- Finite inductive gluing of local holomorphic realizations into a single global `C^∞` map `F`
on an open neighbourhood `W` of `⋃ p ∈ L, p.K` fixing `D` and matching the `k`-jet of `ψ`. -/
private lemma glue_pieces_list {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (k : ℕ) (ψ : InfNbhdIso P (k + 1))
    (L : List (GluingPiece P k ψ)) :
    ∃ (W : Set X) (F : X → N),
      IsOpen W ∧ (∀ p ∈ L, p.K ⊆ W) ∧
      ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F W ∧
      (∀ q ∈ W ∩ P.divX.carrier, F q = P.zeroSec q) ∧
      MatchesInfIsoJetOn P k ψ W F := by
  have : IsManifold 𝓘(ℝ, Model n) ∞ X := isManifold_real_of_complex
  have : IsManifold 𝓘(ℝ, Model n) ∞ N := isManifold_real_of_complex
  induction L with
  | nil =>
    refine ⟨∅, P.zeroSec, isOpen_empty, fun _ hp => (List.not_mem_nil hp).elim, contMDiffOn_empty,
      fun _ hq => absurd hq.1 (Set.notMem_empty _),
      fun _ hq => absurd hq.1 (Set.notMem_empty _)⟩
  | cons p rest IH =>
    obtain ⟨W_r, F_r, hWr_open, hWr_cov, hFr_smooth, hFr_fix, hFr_jet⟩ := IH
    let K_r : Set X := ⋃ q ∈ rest, q.K
    have hKr_compact : IsCompact K_r := by
      have : K_r = ⋃ q ∈ rest.toFinset, q.K := by ext x; simp [K_r]
      rw [this]
      exact rest.toFinset.isCompact_biUnion fun q hq => q.hK_compact
    have hKr_sub_Wr : K_r ⊆ W_r := by
      rintro x ⟨_, ⟨q, rfl⟩, ⟨_, ⟨hq, rfl⟩, hx⟩⟩
      exact hWr_cov q hq hx
    obtain ⟨A_r, hAr_open, hKr_sub_Ar, hclAr_sub_Wr⟩ :=
      exists_open_closure_subset (n := n) (X := X) hKr_compact hWr_open hKr_sub_Wr
    obtain ⟨A_r0, hAr0_open, hKr_sub_Ar0, hclAr0_sub_Ar⟩ :=
      exists_open_closure_subset (n := n) (X := X) hKr_compact hAr_open hKr_sub_Ar
    let V : Set N := p.eN.symm '' Metric.ball p.c p.r
    have hV_eq : V = p.eN.source ∩ p.eN ⁻¹' Metric.ball p.c p.r := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨p.eN.map_target (p.hr_sub hz).2, by simp [p.eN.right_inv (p.hr_sub hz).2, hz]⟩
      · rintro ⟨hy1, hy2⟩; exact ⟨p.eN y, hy2, p.eN.left_inv hy1⟩
    have hV_open : IsOpen V := p.hcompat.2.1
    have hV_sub_eN : V ⊆ p.eN.source := by rw [hV_eq]; exact Set.inter_subset_left
    let W_ov : Set X := (W_r ∩ F_r ⁻¹' V) ∩ p.U
    have hWov_open : IsOpen W_ov :=
      (hFr_smooth.continuousOn.isOpen_inter_preimage hWr_open hV_open).inter p.hcompat.1
    let B : Set X := closure A_r \ W_ov
    have hB_closed : IsClosed B := isClosed_closure.sdiff hWov_open
    let U₁ : Set X := p.U ∩ Bᶜ
    have hU₁_open : IsOpen U₁ := p.hcompat.1.inter hB_closed.isOpen_compl
    have hK_sub_U₁ : p.K ⊆ U₁ := by
      intro x hx
      refine ⟨p.hK_sub_U hx, fun hxB => ?_⟩
      have hxWr : x ∈ W_r := hclAr_sub_Wr hxB.1
      have hxD : x ∈ P.divX.carrier := p.hK_sub_D hx
      have hFr_V : F_r x ∈ V := by
        rw [hFr_fix x ⟨hxWr, hxD⟩, ← p.hH_fix x ⟨p.hK_sub_U hx, hxD⟩]
        exact p.hH_maps (p.hK_sub_U hx)
      exact hxB.2 ⟨⟨hxWr, hFr_V⟩, p.hK_sub_U hx⟩
    have hU₁_clAr_sub_Wov : U₁ ∩ closure A_r ⊆ W_ov := by
      intro x ⟨hxU1, hxcl⟩
      by_contra hnot
      exact hxU1.2 ⟨hxcl, hnot⟩
    -- Smooth Urysohn `ρ : X → [0, 1]` with `ρ = 0` on `A_rᶜ` and `ρ = 1` on `closure A_r0`!
    have hdisj : Disjoint A_rᶜ (closure A_r0) :=
      Set.disjoint_compl_left_iff_subset.mpr hclAr0_sub_Ar
    obtain ⟨ρ, hρ_smooth_top, hρ_range, hρ_zero, hρ_one⟩ :=
      exists_contMDiff_zero_iff_one_iff_of_isClosed (I := 𝓘(ℝ, Model n)) (n := (⊤ : ℕ∞))
        hAr_open.isClosed_compl isClosed_closure hdisj
    have hρ_smooth : ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ ρ := hρ_smooth_top
    let G : X → N := fun q =>
      p.eN.symm (ρ q • p.eN (F_r q) + (1 - ρ q) • p.eN (p.H q))
    let W_new : Set X := A_r0 ∪ U₁
    let F_new : X → N := fun q =>
      if q ∈ A_r0 then F_r q
      else if q ∈ A_r ∩ U₁ then G q
      else p.H q
    -- Helper: `G` maps `W_ov` into `V` and is `C^∞` on `W_ov`, and `F_new = G` on `U₁ ∩ W_ov`!
    have hG_ball : ∀ q ∈ W_ov,
        ρ q • p.eN (F_r q) + (1 - ρ q) • p.eN (p.H q) ∈ Metric.ball p.c p.r := by
      intro q hq
      have h1 : p.eN (F_r q) ∈ Metric.ball p.c p.r := by
        have hmem : F_r q ∈ V := hq.1.2
        rw [hV_eq] at hmem; exact hmem.2
      have h2 : p.eN (p.H q) ∈ Metric.ball p.c p.r := by
        have hmem : p.H q ∈ V := p.hH_maps hq.2
        rw [hV_eq] at hmem; exact hmem.2
      have hρ01 : ρ q ∈ Set.Icc (0 : ℝ) 1 := hρ_range ⟨q, rfl⟩
      exact convex_ball p.c p.r h1 h2 hρ01.1 (sub_nonneg.mpr hρ01.2) (by ring)
    have hFnew_eq_O1 : ∀ q ∈ A_r0, F_new q = F_r q := fun q hq => by simp [F_new, hq]
    have hFnew_eq_O2 : ∀ q ∈ U₁ ∩ (closure A_r)ᶜ, F_new q = p.H q := fun q hq => by
      have h1 : q ∉ A_r := fun h => hq.2 (subset_closure h)
      have h2 : q ∉ A_r0 := fun h => h1 (hclAr0_sub_Ar (subset_closure h))
      simp [F_new, h1, h2]
    have hFnew_eq_O3 : ∀ q ∈ U₁ ∩ W_ov, F_new q = G q := fun q hq => by
      by_cases h1 : q ∈ A_r0
      · have hρ1 : ρ q = 1 := (hρ_one q).mp (subset_closure h1)
        simp only [F_new, h1, ite_true, G, hρ1, one_smul, sub_self, zero_smul, add_zero]
        exact (p.eN.left_inv (hV_sub_eN hq.2.1.2)).symm
      · by_cases h2 : q ∈ A_r
        · simp [F_new, h1, h2, hq.1]
        · have hρ0 : ρ q = 0 := (hρ_zero q).mp h2
          have hnot : q ∉ A_r ∩ U₁ := fun h => h2 h.1
          simp only [F_new, h1, hnot, ite_false, G, hρ0, zero_smul, sub_zero, one_smul,
            zero_add]
          exact (p.eN.left_inv (hV_sub_eN (p.hH_maps hq.2.2))).symm
    have hG_smooth : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ G W_ov := by
      have heN_r := chart_mem_real_maximalAtlas p.heN
      have hH_real : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ p.H p.U :=
        contMDiffOn_real_of_complex p.hH_hol
      intro q hq
      have hFr_a : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F_r q :=
        (hFr_smooth q hq.1.1).contMDiffAt (hWr_open.mem_nhds hq.1.1)
      have hH_a : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ p.H q :=
        (hH_real q hq.2).contMDiffAt (p.hcompat.1.mem_nhds hq.2)
      have heN_Fr : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ p.eN (F_r q) :=
        contMDiffAt_of_mem_maximalAtlas heN_r (hV_sub_eN hq.1.2)
      have heN_H : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ p.eN (p.H q) :=
        contMDiffAt_of_mem_maximalAtlas heN_r (hV_sub_eN (p.hH_maps hq.2))
      have hcomb : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞
          (fun z => ρ z • p.eN (F_r z) + (1 - ρ z) • p.eN (p.H z)) q :=
        ((hρ_smooth q).smul (heN_Fr.comp q hFr_a)).add
          ((contMDiffAt_const.sub (hρ_smooth q)).smul (heN_H.comp q hH_a))
      have heN_inv : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ p.eN.symm
          (ρ q • p.eN (F_r q) + (1 - ρ q) • p.eN (p.H q)) :=
        contMDiffAt_symm_of_mem_maximalAtlas heN_r (p.hr_sub (hG_ball q hq)).2
      exact (heN_inv.comp q hcomb).contMDiffWithinAt
    have hWnew_open : IsOpen W_new := hAr0_open.union hU₁_open
    have hWnew_cov : ∀ q ∈ p :: rest, q.K ⊆ W_new := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · exact hK_sub_U₁.trans Set.subset_union_right
      · have hq_sub : q.K ⊆ K_r := fun x hx => Set.mem_biUnion hq_rest hx
        exact hq_sub.trans (hKr_sub_Ar0.trans Set.subset_union_left)
    have hFnew_smooth : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F_new W_new := by
      intro q hq
      rcases hq with h1 | hU1
      · have hFr_a := (hFr_smooth q (hclAr_sub_Wr (subset_closure (hclAr0_sub_Ar
          (subset_closure h1))))).contMDiffAt (hWr_open.mem_nhds (hclAr_sub_Wr
          (subset_closure (hclAr0_sub_Ar (subset_closure h1)))))
        exact (hFr_a.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hAr0_open.mem_nhds h1) hFnew_eq_O1)).contMDiffWithinAt
      · by_cases hcl : q ∈ closure A_r
        · have hqO3 : q ∈ U₁ ∩ W_ov := ⟨hU1, hU₁_clAr_sub_Wov ⟨hU1, hcl⟩⟩
          have hG_a := (hG_smooth q hqO3.2).contMDiffAt (hWov_open.mem_nhds hqO3.2)
          exact (hG_a.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem ((hU₁_open.inter hWov_open).mem_nhds hqO3)
              hFnew_eq_O3)).contMDiffWithinAt
        · have hqO2 : q ∈ U₁ ∩ (closure A_r)ᶜ := ⟨hU1, hcl⟩
          have hH_a := ((contMDiffOn_real_of_complex p.hH_hol) q hU1.1).contMDiffAt
            (p.hcompat.1.mem_nhds hU1.1)
          exact (hH_a.congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem
              ((hU₁_open.inter isClosed_closure.isOpen_compl).mem_nhds hqO2)
              hFnew_eq_O2)).contMDiffWithinAt
    have hFnew_fix : ∀ q ∈ W_new ∩ P.divX.carrier, F_new q = P.zeroSec q := by
      intro q ⟨hqW, hqD⟩
      rcases hqW with h1 | hU1
      · rw [hFnew_eq_O1 q h1]
        exact hFr_fix q ⟨hclAr_sub_Wr (subset_closure (hclAr0_sub_Ar (subset_closure h1))), hqD⟩
      · by_cases hcl : q ∈ closure A_r
        · have hqO3 : q ∈ U₁ ∩ W_ov := ⟨hU1, hU₁_clAr_sub_Wov ⟨hU1, hcl⟩⟩
          rw [hFnew_eq_O3 q hqO3]
          simp only [G, hFr_fix q ⟨hqO3.2.1.1, hqD⟩, p.hH_fix q ⟨hqO3.2.2, hqD⟩]
          have hsum : ρ q • p.eN (P.zeroSec q) + (1 - ρ q) • p.eN (P.zeroSec q) =
              p.eN (P.zeroSec q) := by
            rw [← add_smul, add_sub_cancel, one_smul]
          rw [hsum]
          exact p.eN.left_inv (hV_sub_eN (p.hH_fix q ⟨hqO3.2.2, hqD⟩ ▸ p.hH_maps hqO3.2.2))
        · rw [hFnew_eq_O2 q ⟨hU1, hcl⟩]
          exact p.hH_fix q ⟨hU1.1, hqD⟩
    have hFnew_jet : MatchesInfIsoJetOn P k ψ W_new F_new := by
      intro x ⟨hxW, hxD⟩
      rcases hxW with h1 | hU1
      · have hxWr : x ∈ W_r := hclAr_sub_Wr (subset_closure (hclAr0_sub_Ar (subset_closure h1)))
        obtain ⟨Ux, Vx, H, hc, hxU, hm, hh, hfix, hpull, hjet⟩ := hFr_jet x ⟨hxWr, hxD⟩
        refine ⟨Ux, Vx, H, hc, hxU, hm, hh, hfix, hpull, fun eX heX hxeX eN heN hyeN j hj => ?_⟩
        have hev : (eN ∘ F_new ∘ eX.symm) =ᶠ[𝓝 (eX x)] (eN ∘ F_r ∘ eX.symm) := by
          have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹' A_r0) :=
            eX.continuousOn_symm.isOpen_inter_preimage eX.open_target hAr0_open
          have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹' A_r0 :=
            ⟨eX.map_source hxeX, by simp [eX.left_inv hxeX, h1]⟩
          filter_upwards [hopen.mem_nhds hmem] with y hy
          simp only [Function.comp_def, hFnew_eq_O1 _ hy.2]
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        exact hjet eX heX hxeX eN heN hyeN j hj
      · refine ⟨p.U, V, p.H, p.hcompat, hU1.1, p.hH_maps, p.hH_hol, p.hH_fix, p.hH_pull, ?_⟩
        by_cases hcl : x ∈ closure A_r
        · have hxO3 : x ∈ U₁ ∩ W_ov := ⟨hU1, hU₁_clAr_sub_Wov ⟨hU1, hcl⟩⟩
          -- Prove `F_new` and `p.H` have the same real `k`-jet at `x` in chart `(p.eX, p.eN)`,
          -- then transfer to arbitrary `(eX, eN)` by `sameJet_chart_independent`!
          have hxeX₀ : x ∈ p.eX.source := p.hU_sub_eX hU1.1
          have hyeN₀ : P.zeroSec x ∈ p.eN.source :=
            hV_sub_eN (p.hH_fix x ⟨hU1.1, hxD⟩ ▸ p.hH_maps hU1.1)
          have hjet_chart0 : ∀ j ≤ k,
              iteratedFDeriv ℝ j (p.eN ∘ F_new ∘ p.eX.symm) (p.eX x) =
                iteratedFDeriv ℝ j (p.eN ∘ p.H ∘ p.eX.symm) (p.eX x) := by
            -- First get `F_r` and `p.H` have the same real `k`-jet at `x` in `(p.eX, p.eN)`!
            obtain ⟨Ur, Vr, Hr, hcr, hxUr, _, hhr, hfixr, hpullr, hjetr⟩ :=
              hFr_jet x ⟨hxO3.2.1.1, hxD⟩
            have hFr_eq_H : ∀ i ≤ k,
                iteratedFDeriv ℝ i (p.eN ∘ F_r ∘ p.eX.symm) (p.eX x) =
                  iteratedFDeriv ℝ i (p.eN ∘ p.H ∘ p.eX.symm) (p.eX x) := fun i hi =>
              (hjetr p.eX p.heX hxeX₀ p.eN p.heN hyeN₀ i hi).trans
                (local_hol_realizations_same_jet P k ψ hxD hcr p.hcompat hxUr hU1.1 hhr p.hH_hol
                  hfixr p.hH_fix hpullr p.hH_pull p.eX p.heX hxeX₀ p.eN p.heN hyeN₀ i hi)
            have hev_G : (p.eN ∘ F_new ∘ p.eX.symm) =ᶠ[𝓝 (p.eX x)]
                fun y => (p.eN ∘ p.H ∘ p.eX.symm) y +
                  (ρ ∘ p.eX.symm) y •
                    ((p.eN ∘ F_r ∘ p.eX.symm) y - (p.eN ∘ p.H ∘ p.eX.symm) y) := by
              have hopen : IsOpen (p.eX.target ∩ p.eX.symm ⁻¹' (U₁ ∩ W_ov)) :=
                p.eX.continuousOn_symm.isOpen_inter_preimage p.eX.open_target
                  (hU₁_open.inter hWov_open)
              have hmem : p.eX x ∈ p.eX.target ∩ p.eX.symm ⁻¹' (U₁ ∩ W_ov) :=
                ⟨p.eX.map_source hxeX₀, by
                  simp only [Set.mem_preimage, p.eX.left_inv hxeX₀]; exact hxO3⟩
              filter_upwards [hopen.mem_nhds hmem] with y hy
              simp only [Function.comp_def, hFnew_eq_O3 _ hy.2, G,
                p.eN.right_inv (p.hr_sub (hG_ball _ hy.2.2)).2]
              rw [smul_sub, sub_smul, one_smul]
              abel
            have hcd_Fr : ContDiffAt ℝ ∞ (p.eN ∘ F_r ∘ p.eX.symm) (p.eX x) :=
              contDiffAt_real_map_chart hWr_open hFr_smooth p.heX p.heN hxO3.2.1.1 hxeX₀
                (by rw [hFr_fix x ⟨hxO3.2.1.1, hxD⟩]; exact hyeN₀)
            have hcd_H : ContDiffAt ℝ ∞ (p.eN ∘ p.H ∘ p.eX.symm) (p.eX x) :=
              contDiffAt_real_map_chart p.hcompat.1 (contMDiffOn_real_of_complex p.hH_hol)
                p.heX p.heN hU1.1 hxeX₀ (by rw [p.hH_fix x ⟨hU1.1, hxD⟩]; exact hyeN₀)
            have hcd_ρ : ContDiffAt ℝ ∞ (ρ ∘ p.eX.symm) (p.eX x) := by
              have heX_r := chart_mem_real_maximalAtlas p.heX
              have heX_inv : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ p.eX.symm (p.eX x) :=
                contMDiffAt_symm_of_mem_maximalAtlas heX_r (p.eX.map_source hxeX₀)
              exact contMDiffAt_iff_contDiffAt.mp ((hρ_smooth _).comp (p.eX x) heX_inv)
            intro j hj
            rw [(hev_G.iteratedFDeriv ℝ j).eq_of_nhds]
            change iteratedFDeriv ℝ j
              ((p.eN ∘ p.H ∘ p.eX.symm) +
                ((ρ ∘ p.eX.symm) • fun y =>
                  (p.eN ∘ F_r ∘ p.eX.symm) y - (p.eN ∘ p.H ∘ p.eX.symm) y)) (p.eX x) = _
            rw [iteratedFDeriv_add_apply (hcd_H.of_le (natCast_le_infty j))
              ((hcd_ρ.smul (hcd_Fr.sub hcd_H)).of_le (natCast_le_infty j))]
            have hvan : iteratedFDeriv ℝ j
                (fun y => (ρ ∘ p.eX.symm) y •
                  ((p.eN ∘ F_r ∘ p.eX.symm) y - (p.eN ∘ p.H ∘ p.eX.symm) y)) (p.eX x) = 0 :=
              iteratedFDeriv_bilin_vanish_add (k + 1) (r₁ := 0) (r₂ := k + 1) (by omega)
                (ContinuousLinearMap.lsmul ℝ ℝ (E := Model n)) hcd_ρ (hcd_Fr.sub hcd_H)
                (fun i hi => absurd hi (Nat.not_lt_zero i))
                (fun i hi => (iteratedFDeriv_eq_of_sub_eq_zero hcd_Fr hcd_H (j := i)).mpr
                  (hFr_eq_H i (Nat.lt_succ_iff.mp hi)))
                j (Nat.lt_succ_of_le hj)
            change iteratedFDeriv ℝ j (p.eN ∘ p.H ∘ p.eX.symm) (p.eX x) +
                iteratedFDeriv ℝ j (fun y => (ρ ∘ p.eX.symm) y •
                  ((p.eN ∘ F_r ∘ p.eX.symm) y - (p.eN ∘ p.H ∘ p.eX.symm) y)) (p.eX x) = _
            rw [hvan, add_zero]
          have hFnew_x : F_new x = P.zeroSec x := hFnew_fix x ⟨Or.inr hU1, hxD⟩
          have hH_x : p.H x = P.zeroSec x := p.hH_fix x ⟨hU1.1, hxD⟩
          exact fun eX heX hxeX eN heN hyeN j hj =>
            sameJet_chart_independent hWnew_open p.hcompat.1 hFnew_smooth
              (contMDiffOn_real_of_complex p.hH_hol) (Or.inr hU1) hU1.1 (hFnew_x.trans hH_x.symm)
              p.heX p.heN hxeX₀ (hFnew_x ▸ hyeN₀) hjet_chart0
              eX heX hxeX eN heN (hFnew_x ▸ hyeN) j hj
        · intro eX heX hxeX eN heN hyeN j _
          have hev : (eN ∘ F_new ∘ eX.symm) =ᶠ[𝓝 (eX x)] (eN ∘ p.H ∘ eX.symm) := by
            have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹' (U₁ ∩ (closure A_r)ᶜ)) :=
              eX.continuousOn_symm.isOpen_inter_preimage eX.open_target
                (hU₁_open.inter isClosed_closure.isOpen_compl)
            have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹' (U₁ ∩ (closure A_r)ᶜ) :=
              ⟨eX.map_source hxeX, by simp [eX.left_inv hxeX, hU1, hcl]⟩
            filter_upwards [hopen.mem_nhds hmem] with y hy
            simp only [Function.comp_def, hFnew_eq_O2 _ hy.2]
          rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    exact ⟨W_new, F_new, hWnew_open, hWnew_cov, hFnew_smooth, hFnew_fix, hFnew_jet⟩

/-- Local `C^∞` inverse function theorem on manifolds: if `F : X → N` is `C^∞` on an open set `W`
and has invertible real derivative in some chart pair at `x ∈ W`, then there exist open
neighbourhoods `A ⊆ W` of `x` and `B` of `F x` and a `C^∞` inverse `G : N → X` on `B` with
`F '' A = B`, `InjOn F A`, `G (F p) = p` on `A`, and `F (G q) = q` on `B`. -/
private lemma local_smooth_diffeo_of_inv_fderiv {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    {W : Set X} {F : X → N} (hW : IsOpen W)
    (hF : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ F W)
    {x : X} (hxW : x ∈ W)
    {eX : OpenPartialHomeomorph X (Model n)} {eN : OpenPartialHomeomorph N (Model n)}
    (heX : eX ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ X) (heN : eN ∈ maximalAtlas 𝓘(ℂ, Model n) ∞ N)
    (hxeX : x ∈ eX.source) (hFxeN : F x ∈ eN.source)
    {L : Model n ≃L[ℝ] Model n}
    (hfd : HasFDerivAt (eN ∘ F ∘ eX.symm) (L : Model n →L[ℝ] Model n) (eX x)) :
    ∃ (A : Set X) (B : Set N) (G : N → X),
      IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ A ⊆ W ∧
      MapsTo F A B ∧ MapsTo G B A ∧
      (∀ p ∈ A, G (F p) = p) ∧ (∀ q ∈ B, F (G q) = q) ∧
      ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ G B := by
  have : IsManifold 𝓘(ℝ, Model n) ∞ X := isManifold_real_of_complex
  have : IsManifold 𝓘(ℝ, Model n) ∞ N := isManifold_real_of_complex
  have heX_r := chart_mem_real_maximalAtlas heX
  have heN_r := chart_mem_real_maximalAtlas heN
  let f : Model n → Model n := eN ∘ F ∘ eX.symm
  let S : Set (Model n) := eX.target ∩ eX.symm ⁻¹' (W ∩ F ⁻¹' eN.source)
  have hS_open : IsOpen S :=
    eX.continuousOn_symm.isOpen_inter_preimage eX.open_target
      (hF.continuousOn.isOpen_inter_preimage hW eN.open_source)
  have hxS : eX x ∈ S := by
    refine ⟨eX.map_source hxeX, ?_⟩
    simp only [Set.mem_preimage, eX.left_inv hxeX]
    exact ⟨hxW, hFxeN⟩
  have hf_on : ContDiffOn ℝ ∞ f S := by
    intro z hz
    have hc := contDiffAt_real_map_chart hW hF heX heN hz.2.1 (eX.map_target hz.1) hz.2.2
    exact (by simpa [f, eX.right_inv hz.1] using hc : ContDiffAt ℝ ∞ f z).contDiffWithinAt
  have hf_at : ContDiffAt ℝ ∞ f (eX x) := hf_on.contDiffAt (hS_open.mem_nhds hxS)
  let φ : OpenPartialHomeomorph (Model n) (Model n) :=
    hf_at.toOpenPartialHomeomorph f hfd (by simp)
  have hφ_coe : (φ : Model n → Model n) = f := rfl
  have hx_φ : eX x ∈ φ.source := hf_at.mem_toOpenPartialHomeomorph_source hfd (by simp)
  -- Open neighbourhood `S' ⊆ S` where `fderiv ℝ f z` stays invertible!
  have hfd_cont : ContinuousOn (fderiv ℝ f) S :=
    (hf_on.fderiv_of_isOpen hS_open infty_add_one_le).continuousOn
  let S' : Set (Model n) := S ∩ (fderiv ℝ f) ⁻¹' {u : Model n →L[ℝ] Model n | IsUnit u}
  have hS'_open : IsOpen S' := hfd_cont.isOpen_inter_preimage hS_open Units.isOpen
  have hxS' : eX x ∈ S' := by
    refine ⟨hxS, ?_⟩
    change IsUnit (fderiv ℝ f (eX x))
    rw [hfd.fderiv]
    exact ⟨⟨(L : Model n →L[ℝ] Model n), (L.symm : Model n →L[ℝ] Model n),
      ContinuousLinearMap.ext fun v => by simp [mul_apply_eq_comp],
      ContinuousLinearMap.ext fun v => by simp [mul_apply_eq_comp]⟩, rfl⟩
  let S'' : Set (Model n) := φ.source ∩ S' ∩ φ ⁻¹' eN.target
  have hS''_open : IsOpen S'' := by
    have hEq : S'' = (φ.source ∩ S') ∩ (φ.source ∩ φ ⁻¹' eN.target) := by
      ext z; simp only [S'', Set.mem_inter_iff]; tauto
    rw [hEq]
    exact (φ.open_source.inter hS'_open).inter
      (φ.continuousOn.isOpen_inter_preimage φ.open_source eN.open_target)
  have hxS'' : eX x ∈ S'' := by
    refine ⟨⟨hx_φ, hxS'⟩, ?_⟩
    simp only [Set.mem_preimage, hφ_coe, f, Function.comp_def, eX.left_inv hxeX]
    exact eN.map_source hFxeN
  let T'' : Set (Model n) := φ.target ∩ φ.symm ⁻¹' S''
  have hT''_open : IsOpen T'' :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hS''_open
  have hT''_sub_eN : T'' ⊆ eN.target := fun y hy => by
    have hmem := hy.2.2
    simp only [Set.mem_preimage, φ.right_inv hy.1] at hmem
    exact hmem
  -- `φ.symm` is `ContDiffOn ℝ ∞` on `T''` by `OpenPartialHomeomorph.contDiffAt_symm`!
  have hφinv_on : ContDiffOn ℝ ∞ φ.symm T'' := by
    intro y hy
    have hzS' : φ.symm y ∈ S' := hy.2.1.2
    have hfz : ContDiffAt ℝ ∞ (φ : Model n → Model n) (φ.symm y) := by
      rw [hφ_coe]; exact hf_on.contDiffAt (hS_open.mem_nhds hzS'.1)
    obtain ⟨u, hu⟩ := hzS'.2
    let Ly : Model n ≃L[ℝ] Model n :=
      ContinuousLinearEquiv.equivOfInverse u.val u.inv
        (fun v => congrArg (fun g : Model n →L[ℝ] Model n => g v) u.inv_mul)
        (fun v => congrArg (fun g : Model n →L[ℝ] Model n => g v) u.mul_inv)
    have hfd_z : HasFDerivAt (φ : Model n → Model n) (Ly : Model n →L[ℝ] Model n) (φ.symm y) := by
      have h := (hfz.differentiableAt (by simp)).hasFDerivAt
      change HasFDerivAt (φ : Model n → Model n) (fderiv ℝ f (φ.symm y)) (φ.symm y) at h
      rwa [← hu] at h
    exact (φ.contDiffAt_symm hy.1 hfd_z hfz).contDiffWithinAt
  -- Pull back `(S'', T'')` to `(A, B)` on the manifolds `(X, N)`!
  let A : Set X := eX.source ∩ eX ⁻¹' S''
  let B : Set N := eN.source ∩ eN ⁻¹' T''
  let G : N → X := eX.symm ∘ φ.symm ∘ eN
  have hA_open : IsOpen A := eX.continuousOn.isOpen_inter_preimage eX.open_source hS''_open
  have hB_open : IsOpen B := eN.continuousOn.isOpen_inter_preimage eN.open_source hT''_open
  have hA_sub_W : A ⊆ W := fun p hp => by
    have hmem := hp.2.1.2.1.2
    simp only [Set.mem_preimage, eX.left_inv hp.1] at hmem
    exact hmem.1
  have hF_maps_eN : ∀ p ∈ A, F p ∈ eN.source := fun p hp => by
    have hmem := hp.2.1.2.1.2
    simp only [Set.mem_preimage, eX.left_inv hp.1] at hmem
    exact hmem.2
  have hF_maps : MapsTo F A B := by
    intro p hp
    refine ⟨hF_maps_eN p hp, ?_⟩
    have hφeq : φ (eX p) = eN (F p) := by
      simp only [hφ_coe, f, Function.comp_def, eX.left_inv hp.1]
    refine ⟨?_, ?_⟩
    · rw [← hφeq]; exact φ.map_source hp.2.1.1
    · simp only [Set.mem_preimage, ← hφeq, φ.left_inv hp.2.1.1]; exact hp.2
  have hG_maps : MapsTo G B A := by
    intro q hq
    have hφsymm_S : φ.symm (eN q) ∈ S'' := hq.2.2
    have hφsymm_tgt : φ.symm (eN q) ∈ eX.target := hφsymm_S.1.2.1.1
    refine ⟨eX.map_target hφsymm_tgt, ?_⟩
    simp only [Set.mem_preimage, G, Function.comp_def, eX.right_inv hφsymm_tgt]
    exact hφsymm_S
  have hleft : ∀ p ∈ A, G (F p) = p := by
    intro p hp
    have hφeq : φ (eX p) = eN (F p) := by
      simp only [hφ_coe, f, Function.comp_def, eX.left_inv hp.1]
    simp only [G, Function.comp_def, ← hφeq, φ.left_inv hp.2.1.1, eX.left_inv hp.1]
  have hright : ∀ q ∈ B, F (G q) = q := by
    intro q hq
    have hφsymm_S : φ.symm (eN q) ∈ S'' := hq.2.2
    have hφsymm_tgt : φ.symm (eN q) ∈ eX.target := hφsymm_S.1.2.1.1
    have hFq : F (G q) ∈ eN.source := hF_maps_eN (G q) (hG_maps hq)
    have h1 : eN (F (G q)) = eN q := by
      calc eN (F (G q)) = φ (φ.symm (eN q)) := by
            simp only [hφ_coe, f, G, Function.comp_def]
        _ = eN q := φ.right_inv hq.2.1
    have := congrArg eN.symm h1
    rwa [eN.left_inv hFq, eN.left_inv hq.1] at this
  have hG_smooth : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ G B := by
    intro q hq
    have heN_a : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ eN q :=
      contMDiffAt_of_mem_maximalAtlas heN_r hq.1
    have hφi_a : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ φ.symm (eN q) :=
      (hφinv_on.contDiffAt (hT''_open.mem_nhds hq.2)).contMDiffAt
    have heX_a : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ eX.symm (φ.symm (eN q)) :=
      contMDiffAt_symm_of_mem_maximalAtlas heX_r hq.2.2.1.2.1.1
    exact (heX_a.comp q (hφi_a.comp q heN_a)).contMDiffWithinAt
  exact ⟨A, B, G, hA_open, hB_open, ⟨hxeX, hxS''⟩, hA_sub_W, hF_maps, hG_maps,
    hleft, hright, hG_smooth⟩

/-- Global existence of a `C^∞` tubular diffeomorphism `F : TubularDiffeo P` realizing any
`ψ : InfNbhdIso P (k + 1)` (`k ≥ 1`) on any Hausdorff σ-compact `P : NormalBundleDivisor n X N`! -/
private lemma realizesInfIso_exists {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [T2Space N]
    [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) {k : ℕ} (hk : 1 ≤ k) (ψ : InfNbhdIso P (k + 1)) :
    ∃ F : TubularDiffeo P, RealizesInfIso P k F ψ := by
  -- Step 1: Cover compact `D = P.divX.carrier` by finitely many `GluingPiece`s and glue them!
  have hpiece : ∀ x ∈ P.divX.carrier,
      ∃ (O : Set X) (p : GluingPiece P k ψ), IsOpen O ∧ x ∈ O ∧ O ∩ P.divX.carrier ⊆ p.K := by
    intro x hx
    obtain ⟨eX, eN, c, r, Ux, H, _, heX, heN, hr_pos, hr_sub, hxUx, hUx_sub_eX, hcompat,
      hH_maps, hH_hol, hH_fix, hH_pull, _⟩ := local_hol_realization_exists P hk ψ hx
    obtain ⟨O, hO_open, hxO, hclO_sub⟩ :=
      exists_open_closure_subset (n := n) (X := X) (isCompact_singleton (x := x)) hcompat.1
        (Set.singleton_subset_iff.mpr hxUx)
    let K : Set X := closure O ∩ P.divX.carrier
    have hK_compact : IsCompact K := P.divX.isCompact.of_isClosed_subset
      (isClosed_closure.inter P.divX.isClosed) Set.inter_subset_right
    have hK_sub_U : K ⊆ Ux := Set.inter_subset_left.trans hclO_sub
    exact ⟨O, ⟨K, hK_compact, Set.inter_subset_right, eX, eN, heX, heN, c, r, hr_pos, hr_sub,
      Ux, hK_sub_U, hUx_sub_eX, hcompat, H, hH_maps, hH_hol, hH_fix, hH_pull⟩,
      hO_open, hxO (Set.mem_singleton x), Set.inter_subset_inter_left _ subset_closure⟩
  choose O piece hO_open hO_mem hO_sub using hpiece
  obtain ⟨t, ht_sub, ht_cov⟩ := P.divX.isCompact.elim_nhds_subcover
    (fun x => if hx : x ∈ P.divX.carrier then O x hx else ∅)
    (fun x hx => by simp [hx, (hO_open x hx).mem_nhds (hO_mem x hx)])
  let pieces : List (GluingPiece P k ψ) :=
    t.attach.toList.map fun x => piece x.1 (ht_sub x.1 x.2)
  obtain ⟨W, F_map, hW_open, hW_cov, hF_smooth, hF_fix, hF_jet⟩ :=
    glue_pieces_list P k ψ pieces
  have hD_sub_W : P.divX.carrier ⊆ W := by
    intro x hx
    have hmem := ht_cov hx
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨y, hy_t, hxO⟩ := hmem
    have hyD : y ∈ P.divX.carrier := ht_sub y hy_t
    simp only [hyD, dite_true] at hxO
    have hp_mem : piece y hyD ∈ pieces := by
      simp only [pieces, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
      exact ⟨⟨y, hy_t⟩, rfl⟩
    exact hW_cov _ hp_mem (hO_sub y hyD ⟨hxO, hx⟩)
  -- Step 2: At every `x ∈ D`, `F_map` has an invertible real derivative (since it matches `ψ`'s
  -- `k`-jet with `k ≥ 1`!), so `F_map` is a local `C^∞` diffeomorphism on an open `A x ∋ x`!
  have hloc : ∀ x ∈ P.divX.carrier,
      ∃ (A : Set X) (B : Set N) (G : N → X),
        IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ A ⊆ W ∧
        MapsTo F_map A B ∧ MapsTo G B A ∧
        (∀ p ∈ A, G (F_map p) = p) ∧ (∀ q ∈ B, F_map (G q) = q) ∧
        ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ G B := by
    intro x hx
    obtain ⟨eX, eN, c, r, Ux, H, L, heX, heN, _, hr_sub, hxUx, hUx_sub_eX, hcompat,
      _, hH_hol, hH_fix, hH_pull, hfd_H⟩ := local_hol_realization_exists P hk ψ hx
    obtain ⟨U', V', H', hc', hxU', _, hh', hfix', hpull', hjet'⟩ :=
      hF_jet x ⟨hD_sub_W hx, hx⟩
    have hyeN : P.zeroSec x ∈ eN.source := by
      have : P.zeroSec x ∈ eN.symm '' Metric.ball c r ∩ P.divN.carrier := by
        rw [← hcompat.2.2]; exact ⟨x, ⟨hxUx, hx⟩, rfl⟩
      obtain ⟨z, hz, hzeq⟩ := this.1
      rw [← hzeq]; exact eN.map_target (hr_sub hz).2
    have h1_eq : iteratedFDeriv ℝ 1 (eN ∘ F_map ∘ eX.symm) (eX x) =
        iteratedFDeriv ℝ 1 (eN ∘ H ∘ eX.symm) (eX x) :=
      (hjet' eX heX (hUx_sub_eX hxUx) eN heN hyeN 1 hk).trans
        (local_hol_realizations_same_jet P k ψ hx hc' hcompat hxU' hxUx hh' hH_hol
          hfix' hH_fix hpull' hH_pull eX heX (hUx_sub_eX hxUx) eN heN hyeN 1 hk)
    have hfd_F_eq : fderiv ℝ (eN ∘ F_map ∘ eX.symm) (eX x) = (L : Model n →L[ℝ] Model n) := by
      rw [← hfd_H.fderiv]
      refine ContinuousLinearMap.ext fun v => ?_
      have h1 := congrFun (congrArg DFunLike.coe h1_eq) (fun _ : Fin 1 => v)
      simpa [iteratedFDeriv_one_apply] using h1
    have hcd_F : ContDiffAt ℝ ∞ (eN ∘ F_map ∘ eX.symm) (eX x) :=
      contDiffAt_real_map_chart hW_open hF_smooth heX heN (hD_sub_W hx) (hUx_sub_eX hxUx)
        (by rw [hF_fix x ⟨hD_sub_W hx, hx⟩]; exact hyeN)
    have hfd_F : HasFDerivAt (eN ∘ F_map ∘ eX.symm) (L : Model n →L[ℝ] Model n) (eX x) := by
      rw [← hfd_F_eq]
      exact (hcd_F.differentiableAt (by simp)).hasFDerivAt
    exact local_smooth_diffeo_of_inv_fderiv hW_open hF_smooth (hD_sub_W hx) heX heN
      (hUx_sub_eX hxUx) (by rw [hF_fix x ⟨hD_sub_W hx, hx⟩]; exact hyeN) hfd_F
  choose A B G hA_open hB_open hA_mem hA_sub hF_AB hG_BA hG_left hG_right hG_smooth using hloc
  obtain ⟨tA, htA_sub, htA_cov⟩ := P.divX.isCompact.elim_nhds_subcover
    (fun x => if hx : x ∈ P.divX.carrier then A x hx else ∅)
    (fun x hx => by simp [hx, (hA_open x hx).mem_nhds (hA_mem x hx)])
  let U₀ : Set X := ⋃ x ∈ tA, if hx : x ∈ P.divX.carrier then A x hx else ∅
  have hU₀_open : IsOpen U₀ := isOpen_biUnion fun x _ => by
    split_ifs with hx
    · exact hA_open x hx
    · exact isOpen_empty
  have hD_sub_U₀ : P.divX.carrier ⊆ U₀ := htA_cov
  have hU₀_sub_W : U₀ ⊆ W := Set.iUnion₂_subset fun x _ => by
    split_ifs with hx
    · exact hA_sub x hx
    · exact Set.empty_subset _
  -- Step 3: Shrink `U₀` via Hausdorff compactness on `D ×ˢ D` + `generalized_tube_lemma` so `F_map`
  -- is globally injective on `U_tub`!
  let diagOpen : Set (X × X) :=
    ⋃ x ∈ tA, if hx : x ∈ P.divX.carrier then A x hx ×ˢ A x hx else ∅
  have hdiag_open : IsOpen diagOpen := isOpen_biUnion fun x _ => by
    split_ifs with hx
    · exact (hA_open x hx).prod (hA_open x hx)
    · exact isOpen_empty
  let K_off : Set (X × X) := (P.divX.carrier ×ˢ P.divX.carrier) \ diagOpen
  have hKoff_compact : IsCompact K_off :=
    (P.divX.isCompact.prod P.divX.isCompact).diff hdiag_open
  have hsep : ∀ p ∈ K_off, ∃ O₁ O₂ : Set X,
      IsOpen O₁ ∧ IsOpen O₂ ∧ p.1 ∈ O₁ ∧ p.2 ∈ O₂ ∧
      ∀ a ∈ O₁, ∀ b ∈ O₂, F_map a ≠ F_map b := by
    intro ⟨x₁, x₂⟩ ⟨⟨hx1D, hx2D⟩, hnot_diag⟩
    have hne : x₁ ≠ x₂ := by
      intro heq; subst heq
      have hmem := htA_cov hx1D
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨y, hy_t, hxA⟩ := hmem
      have hyD : y ∈ P.divX.carrier := htA_sub y hy_t
      simp only [hyD, dite_true] at hxA
      exact hnot_diag (Set.mem_biUnion hy_t (by simp [hyD, hxA]))
    have hFne : F_map x₁ ≠ F_map x₂ := by
      rw [hF_fix x₁ ⟨hD_sub_W hx1D, hx1D⟩, hF_fix x₂ ⟨hD_sub_W hx2D, hx2D⟩]
      intro hFeq
      have := congrArg P.zeroSecInv hFeq
      rw [P.zeroSec_left_inv x₁ hx1D, P.zeroSec_left_inv x₂ hx2D] at this
      exact hne this
    obtain ⟨V₁, V₂, hV₁, hV₂, hFx1, hFx2, hdisj⟩ := t2_separation hFne
    let O₁ : Set X := U₀ ∩ F_map ⁻¹' V₁
    let O₂ : Set X := U₀ ∩ F_map ⁻¹' V₂
    have hF_cont : ContinuousOn F_map U₀ := (hF_smooth.mono hU₀_sub_W).continuousOn
    refine ⟨O₁, O₂, hF_cont.isOpen_inter_preimage hU₀_open hV₁,
      hF_cont.isOpen_inter_preimage hU₀_open hV₂,
      ⟨hD_sub_U₀ hx1D, hFx1⟩, ⟨hD_sub_U₀ hx2D, hFx2⟩, fun a ha b hb hFab => ?_⟩
    exact Set.disjoint_left.mp hdisj ha.2 (hFab ▸ hb.2)
  choose O₁ O₂ hO₁_open hO₂_open hO₁_mem hO₂_mem hO_sep using hsep
  obtain ⟨tK, htK_sub, htK_cov⟩ := hKoff_compact.elim_nhds_subcover
    (fun p => if hp : p ∈ K_off then O₁ p hp ×ˢ O₂ p hp else ∅)
    (fun p hp => by simp [hp, ((hO₁_open p hp).prod (hO₂_open p hp)).mem_nhds
      ⟨hO₁_mem p hp, hO₂_mem p hp⟩])
  let offOpen : Set (X × X) :=
    ⋃ p ∈ tK, if hp : p ∈ K_off then O₁ p hp ×ˢ O₂ p hp else ∅
  have hoff_open : IsOpen offOpen := isOpen_biUnion fun p _ => by
    split_ifs with hp
    · exact (hO₁_open p hp).prod (hO₂_open p hp)
    · exact isOpen_empty
  let R : Set (X × X) := diagOpen ∪ offOpen
  have hR_open : IsOpen R := hdiag_open.union hoff_open
  have hDD_sub_R : P.divX.carrier ×ˢ P.divX.carrier ⊆ R := by
    intro p hp
    by_cases hd : p ∈ diagOpen
    · exact Or.inl hd
    · exact Or.inr (htK_cov ⟨hp, hd⟩)
  obtain ⟨u, v, hu_open, hv_open, hDu, hDv, huv_R⟩ :=
    generalized_tube_lemma P.divX.isCompact P.divX.isCompact hR_open hDD_sub_R
  let U_tub : Set X := U₀ ∩ u ∩ v
  have hUtub_open : IsOpen U_tub := (hU₀_open.inter hu_open).inter hv_open
  have hD_sub_Utub : P.divX.carrier ⊆ U_tub := fun x hx => ⟨⟨hD_sub_U₀ hx, hDu hx⟩, hDv hx⟩
  have hUtub_sub_U₀ : U_tub ⊆ U₀ := fun _ h => h.1.1
  have hUtub_sub_W : U_tub ⊆ W := hUtub_sub_U₀.trans hU₀_sub_W
  have hF_inj : InjOn F_map U_tub := by
    intro a ha b hb hFab
    have hab_R : (a, b) ∈ R := huv_R ⟨ha.1.2, hb.2⟩
    rcases hab_R with hdiag | hoff
    · simp only [diagOpen, Set.mem_iUnion, exists_prop] at hdiag
      obtain ⟨y, hy_t, hy_mem⟩ := hdiag
      have hyD : y ∈ P.divX.carrier := htA_sub y hy_t
      simp only [hyD, dite_true, Set.mem_prod] at hy_mem
      calc a = G y hyD (F_map a) := (hG_left y hyD a hy_mem.1).symm
        _ = G y hyD (F_map b) := by rw [hFab]
        _ = b := hG_left y hyD b hy_mem.2
    · simp only [offOpen, Set.mem_iUnion, exists_prop] at hoff
      obtain ⟨p, hp_t, hp_mem⟩ := hoff
      have hpK : p ∈ K_off := htK_sub p hp_t
      simp only [hpK, dite_true, Set.mem_prod] at hp_mem
      exact absurd hFab (hO_sep p hpK a hp_mem.1 b hp_mem.2)
  -- Step 4: Define `V_tub := F_map '' U_tub` and smooth inverse `invFun`!
  let V_tub : Set N := F_map '' U_tub
  have hVtub_piece : ∀ y (hy : y ∈ P.divX.carrier),
      F_map '' (U_tub ∩ A y hy) = B y hy ∩ G y hy ⁻¹' (U_tub ∩ A y hy) := by
    intro y hy
    ext q; constructor
    · rintro ⟨p, ⟨hpU, hpA⟩, rfl⟩
      exact ⟨hF_AB y hy hpA, by simp [hG_left y hy p hpA, hpU, hpA]⟩
    · rintro ⟨hqB, hqG⟩
      exact ⟨G y hy q, hqG, hG_right y hy q hqB⟩
  have hVtub_eq : V_tub = ⋃ y ∈ tA, if hy : y ∈ P.divX.carrier then
      B y hy ∩ G y hy ⁻¹' (U_tub ∩ A y hy) else ∅ := by
    ext q; constructor
    · rintro ⟨p, hpU, rfl⟩
      have hpU₀ := hUtub_sub_U₀ hpU
      simp only [U₀, Set.mem_iUnion, exists_prop] at hpU₀
      obtain ⟨y, hy_t, hpA⟩ := hpU₀
      have hyD : y ∈ P.divX.carrier := htA_sub y hy_t
      simp only [hyD, dite_true] at hpA
      refine Set.mem_biUnion hy_t ?_
      simp only [hyD, dite_true, ← hVtub_piece y hyD]
      exact ⟨p, ⟨hpU, hpA⟩, rfl⟩
    · intro hq
      simp only [Set.mem_iUnion, exists_prop] at hq
      obtain ⟨y, hy_t, hq_mem⟩ := hq
      have hyD : y ∈ P.divX.carrier := htA_sub y hy_t
      simp only [hyD, dite_true, ← hVtub_piece y hyD] at hq_mem
      obtain ⟨p, ⟨hpU, _⟩, rfl⟩ := hq_mem
      exact ⟨p, hpU, rfl⟩
  have hVtub_open : IsOpen V_tub := by
    rw [hVtub_eq]
    refine isOpen_biUnion fun y _ => ?_
    split_ifs with hy
    · exact (hG_smooth y hy).continuousOn.isOpen_inter_preimage (hB_open y hy)
        (hUtub_open.inter (hA_open y hy))
    · exact isOpen_empty
  have hDN_sub_Vtub : P.divN.carrier ⊆ V_tub := by
    intro q hq
    refine ⟨P.zeroSecInv q, hD_sub_Utub (P.zeroSecInv_mapsTo hq), ?_⟩
    rw [hF_fix _ ⟨hD_sub_W (P.zeroSecInv_mapsTo hq), P.zeroSecInv_mapsTo hq⟩,
      P.zeroSec_right_inv q hq]
  -- Handle `Nonempty X` vs `IsEmpty X` cleanly when defining `invFun`!
  let invFun : N → X := fun q =>
    if hq : q ∈ V_tub then Classical.choose hq else P.zeroSecInv q
  have hinv_maps : MapsTo invFun V_tub U_tub := fun q hq => by
    simp only [invFun, hq, dite_true]
    exact (Classical.choose_spec hq).1
  have hright_inv : ∀ q ∈ V_tub, F_map (invFun q) = q := fun q hq => by
    simp only [invFun, hq, dite_true]
    exact (Classical.choose_spec hq).2
  have hleft_inv : ∀ p ∈ U_tub, invFun (F_map p) = p := fun p hp =>
    hF_inj (hinv_maps ⟨p, hp, rfl⟩) hp (hright_inv _ ⟨p, hp, rfl⟩)
  have hinv_smooth : ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ invFun V_tub := by
    intro q hq
    have hq_un := hq
    rw [hVtub_eq] at hq_un
    simp only [Set.mem_iUnion, exists_prop] at hq_un
    obtain ⟨y, hy_t, hq_mem⟩ := hq_un
    have hyD : y ∈ P.divX.carrier := htA_sub y hy_t
    simp only [hyD, dite_true] at hq_mem
    let Oq : Set N := B y hyD ∩ G y hyD ⁻¹' (U_tub ∩ A y hyD)
    have hOq_open : IsOpen Oq :=
      (hG_smooth y hyD).continuousOn.isOpen_inter_preimage (hB_open y hyD)
        (hUtub_open.inter (hA_open y hyD))
    have hOq_sub_Vtub : Oq ⊆ V_tub := by
      intro z hz
      change z ∈ B y hyD ∩ G y hyD ⁻¹' (U_tub ∩ A y hyD) at hz
      rw [← hVtub_piece y hyD] at hz
      obtain ⟨p, ⟨hpU, _⟩, rfl⟩ := hz
      exact ⟨p, hpU, rfl⟩
    have heq_on : ∀ z ∈ Oq, invFun z = G y hyD z := fun z hz => by
      have hzV : z ∈ V_tub := hOq_sub_Vtub hz
      exact hF_inj (hinv_maps hzV) hz.2.1 ((hright_inv z hzV).trans (hG_right y hyD z hz.1).symm)
    have hGa : ContMDiffAt 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) ∞ (G y hyD) q :=
      (hG_smooth y hyD q hq_mem.1).contMDiffAt ((hB_open y hyD).mem_nhds hq_mem.1)
    exact (hGa.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hOq_open.mem_nhds hq_mem) heq_on)).contMDiffWithinAt
  let F_tub : TubularDiffeo P :=
    { source := U_tub
      target := V_tub
      isOpen_source := hUtub_open
      isOpen_target := hVtub_open
      divX_subset := hD_sub_Utub
      divN_subset := hDN_sub_Vtub
      toFun := F_map
      invFun := invFun
      mapsTo := fun p hp => ⟨p, hp, rfl⟩
      invMapsTo := hinv_maps
      left_inv := hleft_inv
      right_inv := hright_inv
      contMDiffOn_toFun := hF_smooth.mono hUtub_sub_W
      contMDiffOn_invFun := hinv_smooth
      fixes_D := fun x hx => hF_fix x ⟨hD_sub_W hx, hx⟩ }
  exact ⟨F_tub, fun x hx => hF_jet x ⟨hD_sub_W hx, hx⟩⟩

/-! ### Part C: Explicit Compact Kähler Counterexample `X = ℂP¹ × ℂP¹`, `D = ℂP¹ × {0}`,
`N = ℂP¹ × ℂ` (Parts 2(a), 2(b), and 3 of `main`) -/

/-- Exact `l`-th real derivative formula for `x ↦ (A x) ^ l` at `0` for any `ℝ`-linear map
`A : E →L[ℝ] ℂ`, plus vanishing of all lower derivatives `< l`. -/
private lemma iteratedFDeriv_clm_pow_vanish {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] ℂ) :
    ∀ (l : ℕ) (j : ℕ), j < l → iteratedFDeriv ℝ j (fun x : E => (A x) ^ l) 0 = 0 := by
  intro l
  induction l with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ l IH =>
    intro j hj
    have hsplit : (fun x : E => (A x) ^ (l + 1)) = fun x => A x * (A x) ^ l := by
      funext x; rw [pow_succ']
    rw [hsplit]
    exact iteratedFDeriv_bilin_vanish_add (l + 1) (r₁ := 1) (r₂ := l) (by omega)
      (ContinuousLinearMap.mul ℝ ℂ) A.contDiff.contDiffAt
      (A.contDiff.pow l).contDiffAt
      (fun i hi => by
        have : i = 0 := Nat.lt_one_iff.mp hi
        subst this
        rw [iteratedFDeriv_zero_eq_zero_iff]
        exact map_zero A)
      IH j hj

private lemma iteratedFDeriv_clm_pow_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] ℂ) :
    ∀ (l : ℕ) (v : Fin l → E),
      iteratedFDeriv ℝ l (fun x : E => (A x) ^ l) 0 v =
        (l.factorial : ℂ) * ∏ i : Fin l, A (v i) := by
  intro l
  induction l with
  | zero =>
    intro v
    simp [iteratedFDeriv_zero_apply]
  | succ l IH =>
    intro v
    let M_lin : ℂ →L[ℝ] (E →L[ℝ] ℂ) :=
      ((ContinuousLinearMap.compL ℝ E ℂ ℂ).flip A).comp
        (((ContinuousLinearMap.mul ℝ ℂ).comp
          ((ContinuousLinearMap.mul ℂ ℂ (l + 1 : ℂ)).restrictScalars ℝ)))
    have hfd_eq : fderiv ℝ (fun y : E => (A y) ^ (l + 1)) = M_lin ∘ fun y : E => (A y) ^ l := by
      funext x
      have hpow : HasDerivAt (fun z : ℂ => z ^ (l + 1)) ((l + 1 : ℂ) * (A x) ^ l) (A x) := by
        simpa using hasDerivAt_pow (l + 1) (A x)
      have hcomp : HasFDerivAt (fun y : E => (A y) ^ (l + 1)) (M_lin ((A x) ^ l)) x := by
        have h1' : HasFDerivAt (fun y : E => (A y) ^ (l + 1))
            (((ContinuousLinearMap.toSpanSingleton ℂ
              ((l + 1 : ℂ) * (A x) ^ l)).restrictScalars ℝ).comp A) x :=
          (hpow.hasFDerivAt.restrictScalars ℝ).comp x A.hasFDerivAt
        convert h1' using 1
        apply ContinuousLinearMap.ext
        intro w
        simp only [M_lin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.mul_apply',
          ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
          smul_eq_mul]
        ring
      exact hcomp.fderiv
    rw [iteratedFDeriv_succ_apply_right, hfd_eq,
      M_lin.iteratedFDeriv_comp_left ((A.contDiff.pow l).contDiffAt.of_le (natCast_le_infty l))
        le_rfl]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def, M_lin,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.coe_restrictScalars']
    rw [IH (Fin.init v), Fin.prod_univ_castSucc, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    change ((l + 1 : ℂ) * ((l.factorial : ℂ) * ∏ i : Fin l, A (v i.castSucc))) *
        A (v (Fin.last l)) = _
    ring

/-- Closedness of the pullback of any 2-form `g(w) (dw₁ ∧ dw₂)` on `ℂ` along a smooth map
`ψ : Model 1 → ℂ`: proves `d(ψ* β) = 0` in one shot using symmetry of second derivatives! -/
private lemma pullback_complex_twoForm_closed
    {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    {ψ : Model 1 → ℂ} {y : Model 1} (hψ : ContDiffAt ℝ ∞ ψ y) (u v w : Model 1) :
    let β : Model 1 → Model 1 → Model 1 → ℝ := fun z a b =>
      g (ψ z) * ((fderiv ℝ ψ z a).re * (fderiv ℝ ψ z b).im -
        (fderiv ℝ ψ z a).im * (fderiv ℝ ψ z b).re)
    fderiv ℝ (fun z => β z v w) y u - fderiv ℝ (fun z => β z u w) y v +
      fderiv ℝ (fun z => β z u v) y w = 0 := by
  intro β
  let L : Model 1 → Model 1 →L[ℝ] ℂ := fderiv ℝ ψ
  let M : Model 1 →L[ℝ] (Model 1 →L[ℝ] ℂ) := fderiv ℝ L y
  let Dg : ℂ →L[ℝ] ℝ := fderiv ℝ g (ψ y)
  have hL_cd : ContDiffAt ℝ ∞ L y := hψ.fderiv_right infty_add_one_le
  have hL_diff : DifferentiableAt ℝ L y := hL_cd.differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ ψ y := hψ.differentiableAt (by simp)
  have hsymm : ∀ a b : Model 1, M a b = M b a :=
    (hψ.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact natCast_le_infty 2)).eq
  have hfd_β : ∀ a b c : Model 1,
      fderiv ℝ (fun z => β z a b) y c =
        Dg (L y c) * ((L y a).re * (L y b).im - (L y a).im * (L y b).re) +
          g (ψ y) * ((M c a).re * (L y b).im + (L y a).re * (M c b).im -
            (M c a).im * (L y b).re - (L y a).im * (M c b).re) := by
    intro a b c
    have hgψ : HasFDerivAt (fun z => g (ψ z)) (Dg.comp (L y)) y :=
      (hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp y hψ_diff.hasFDerivAt
    have hLa : HasFDerivAt (fun z => L z a)
        ((ContinuousLinearMap.apply ℝ ℂ a).comp M) y :=
      (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp y hL_diff.hasFDerivAt
    have hLb : HasFDerivAt (fun z => L z b)
        ((ContinuousLinearMap.apply ℝ ℂ b).comp M) y :=
      (ContinuousLinearMap.apply ℝ ℂ b).hasFDerivAt.comp y hL_diff.hasFDerivAt
    have hLa_re := Complex.reCLM.hasFDerivAt.comp y hLa
    have hLa_im := Complex.imCLM.hasFDerivAt.comp y hLa
    have hLb_re := Complex.reCLM.hasFDerivAt.comp y hLb
    have hLb_im := Complex.imCLM.hasFDerivAt.comp y hLb
    have hdet := (hLa_re.mul hLb_im).sub (hLa_im.mul hLb_re)
    have hfull : HasFDerivAt (fun z => β z a b) _ y := hgψ.mul hdet
    rw [hfull.fderiv]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Function.comp_apply, smul_eq_mul]
    ring
  have hDg_decomp : ∀ z : ℂ, Dg z = Dg 1 * z.re + Dg Complex.I * z.im := by
    intro z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, show (z.re : ℂ) = z.re • (1 : ℂ) by simp [Complex.real_smul],
      show (z.im : ℂ) * Complex.I = z.im • Complex.I by simp [Complex.real_smul],
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hfd_β v w u, hfd_β u w v, hfd_β u v w,
    hDg_decomp (L y u), hDg_decomp (L y v), hDg_decomp (L y w),
    hsymm v u, hsymm w u, hsymm w v]
  ring

/-- Explicit standard charts `cp1Chart0` and `cp1ChartInf` on `OnePoint ℂ`. -/
private def cp1ToZero (p : OnePoint ℂ) : ℂ := by
  cases p with
  | infty => exact 0
  | coe z => exact z

private def cp1ToInf (p : OnePoint ℂ) : ℂ := by
  cases p with
  | infty => exact 0
  | coe z => exact z⁻¹

private lemma cp1ToInf_infty : cp1ToInf OnePoint.infty = 0 := rfl
private lemma cp1ToInf_coe (z : ℂ) : cp1ToInf (z : OnePoint ℂ) = z⁻¹ := rfl

private def cp1Chart0 : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun := cp1ToZero
  invFun z := (z : OnePoint ℂ)
  source := {p : OnePoint ℂ | p ≠ OnePoint.infty}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := OnePoint.coe_ne_infty z
  left_inv' p hp := by
    cases p with
    | infty => exact absurd rfl hp
    | coe z => rfl
  right_inv' _ _ := rfl
  open_source := isOpen_ne
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro p hp
    cases p with
    | infty => exact absurd rfl hp
    | coe z =>
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hball : IsOpen (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z ε) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
      filter_upwards [hball.mem_nhds ⟨z, Metric.mem_ball_self hε, rfl⟩] with q hq
      obtain ⟨w, hw, rfl⟩ := hq
      exact hw
  continuousOn_invFun := OnePoint.continuous_coe.continuousOn

private def cp1ChartInf : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun := cp1ToInf
  invFun z := if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ)
  source := {p : OnePoint ℂ | p ≠ ((0 : ℂ) : OnePoint ℂ)}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := by
    by_cases hz : z = 0
    · simp only [hz, ite_true]; exact (OnePoint.coe_ne_infty 0).symm
    · simp only [hz, ite_false]
      exact fun h => inv_ne_zero hz (OnePoint.coe_injective h)
  left_inv' p hp := by
    cases p with
    | infty =>
      rw [cp1ToInf_infty]; simp
    | coe z =>
      have hz : z ≠ 0 := fun h => hp (congrArg ((↑) : ℂ → OnePoint ℂ) h)
      change (if z⁻¹ = 0 then OnePoint.infty else (((z⁻¹)⁻¹ : ℂ) : OnePoint ℂ)) = (z : OnePoint ℂ)
      rw [if_neg (inv_ne_zero hz), inv_inv]
  right_inv' z _ := by
    by_cases hz : z = 0
    · subst hz
      rw [if_pos rfl, cp1ToInf_infty]
    · rw [if_neg hz]
      exact inv_inv z
  open_source := isOpen_ne
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro p hp
    cases p with
    | infty =>
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hnhds : (OnePoint.infty : OnePoint ℂ) ∈
          (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) ε⁻¹)ᶜ :=
        fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h
      have hclosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) ε⁻¹) :=
        ((isCompact_closedBall (0 : ℂ) ε⁻¹).image OnePoint.continuous_coe).isClosed
      filter_upwards [hclosed.isOpen_compl.mem_nhds hnhds] with q hq
      cases q with
      | infty => simpa [cp1ToInf] using hε
      | coe z =>
        have hgt : ε⁻¹ < ‖z‖ := by
          by_contra hle
          push Not at hle
          exact hq ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
        have hz_pos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hε) hgt
        change dist z⁻¹ 0 < ε
        simp only [dist_zero_right, norm_inv]
        exact (inv_lt_comm₀ hz_pos hε).mpr hgt
    | coe z =>
      have hz : z ≠ 0 := fun h => hp (congrArg ((↑) : ℂ → OnePoint ℂ) h)
      refine ContinuousAt.continuousWithinAt ?_
      have hcont : ContinuousAt (fun w : ℂ => w⁻¹) z := continuousAt_inv₀ hz
      rw [ContinuousAt, Metric.tendsto_nhds] at hcont ⊢
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont ε hε)
      have hball : IsOpen (((↑) : ℂ → OnePoint ℂ) '' Metric.ball z δ) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
      filter_upwards [hball.mem_nhds ⟨z, Metric.mem_ball_self hδ_pos, rfl⟩] with q hq
      obtain ⟨w, hw, rfl⟩ := hq
      exact hδ hw
  continuousOn_invFun := by
    intro z _
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hz : z = 0
    · subst hz
      rw [ContinuousAt,
        show (if (0 : ℂ) = 0 then (OnePoint.infty : OnePoint ℂ)
          else (((0 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) = OnePoint.infty by simp]
      intro s hs
      obtain ⟨t, ht_sub, ht_open, hinf_t⟩ := mem_nhds_iff.mp hs
      have htc_compact : IsCompact tᶜ := ht_open.isClosed_compl.isCompact
      have htc_sub : tᶜ ⊆ cp1Chart0.source := fun p hp h => hp (h ▸ hinf_t)
      let K : Set ℂ := cp1Chart0 '' tᶜ
      have hK_compact : IsCompact K :=
        htc_compact.image_of_continuousOn (cp1Chart0.continuousOn.mono htc_sub)
      obtain ⟨R, hR⟩ := hK_compact.isBounded.subset_closedBall (0 : ℂ)
      let R' : ℝ := max R 0 + 1
      have hR'_pos : 0 < R' := by dsimp [R']; linarith [le_max_right R 0]
      rw [Filter.mem_map]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hR'_pos)] with w hw
      by_cases hw0 : w = 0
      · simp only [Set.mem_preimage, hw0, ite_true]
        exact ht_sub hinf_t
      · simp only [Set.mem_preimage, hw0, ite_false]
        refine ht_sub ?_
        by_contra hw_nt
        have hwK : w⁻¹ ∈ K := ⟨((w⁻¹ : ℂ) : OnePoint ℂ), hw_nt, rfl⟩
        have h1 : ‖w⁻¹‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hwK
        have h2 : ‖w‖ < R'⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have h3 : R' < ‖w⁻¹‖ := by
          rw [norm_inv]; exact (lt_inv_comm₀ hR'_pos hw_pos).mpr h2
        have hRle : R < R' := by dsimp [R']; linarith [le_max_left R 0]
        linarith
    · have hcont : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [hw]

private lemma cp1Chart0_coe (z : ℂ) : cp1Chart0 (z : OnePoint ℂ) = z := rfl
private lemma cp1Chart0_symm (z : ℂ) : cp1Chart0.symm z = (z : OnePoint ℂ) := rfl
private lemma cp1ChartInf_coe (z : ℂ) : cp1ChartInf (z : OnePoint ℂ) = z⁻¹ := rfl
private lemma cp1ChartInf_infty : cp1ChartInf OnePoint.infty = 0 := rfl
private lemma cp1ChartInf_symm_zero : cp1ChartInf.symm 0 = OnePoint.infty := by
  change (if (0 : ℂ) = 0 then OnePoint.infty else (((0 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) = OnePoint.infty
  simp
private lemma cp1ChartInf_symm_ne {z : ℂ} (hz : z ≠ 0) :
    cp1ChartInf.symm z = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  change (if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ)) = _
  simp [hz]

/-- Model-1 chart builder from two `ℂ`-charts on `OnePoint ℂ` (or `OnePoint ℂ` and `ℂ`). -/
private def toModel1Homeo : ℂ × ℂ ≃ₜ Model 1 :=
  ((ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.toHomeomorph).prodCongr (Homeomorph.refl ℂ)

private abbrev X_CP1 : Type := OnePoint ℂ × OnePoint ℂ
private abbrev N_CP1 : Type := OnePoint ℂ × ℂ

private def cp1ProdChart (c₁ c₂ : OpenPartialHomeomorph (OnePoint ℂ) ℂ) :
    OpenPartialHomeomorph X_CP1 (Model 1) :=
  (c₁.prod c₂).transHomeomorph toModel1Homeo

private def cp1NChart (c₁ : OpenPartialHomeomorph (OnePoint ℂ) ℂ) :
    OpenPartialHomeomorph N_CP1 (Model 1) :=
  (c₁.prod (OpenPartialHomeomorph.refl ℂ)).transHomeomorph toModel1Homeo

private def cp1PickChart (p : OnePoint ℂ) : OpenPartialHomeomorph (OnePoint ℂ) ℂ :=
  if p = OnePoint.infty then cp1ChartInf else cp1Chart0

private lemma mem_cp1PickChart_source (p : OnePoint ℂ) : p ∈ (cp1PickChart p).source := by
  by_cases hp : p = OnePoint.infty
  · simp only [cp1PickChart, hp, ite_true, cp1ChartInf]; exact (OnePoint.coe_ne_infty 0).symm
  · simp [cp1PickChart, hp, cp1Chart0]

private lemma cp1PickChart_target (p : OnePoint ℂ) : (cp1PickChart p).target = Set.univ := by
  by_cases h : p = OnePoint.infty <;> simp [cp1PickChart, h, cp1Chart0, cp1ChartInf]

private lemma cp1_trans_hol (c₁ c₂ : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (hc₁ : c₁ = cp1Chart0 ∨ c₁ = cp1ChartInf) (hc₂ : c₂ = cp1Chart0 ∨ c₂ = cp1ChartInf) :
    ContDiffOn ℂ ∞ (c₂ ∘ c₁.symm) (c₁.symm.trans c₂).source := by
  rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
  · refine contDiffOn_id.congr fun z _ => ?_
    exact cp1Chart0_coe z
  · have hsub : (cp1Chart0.symm.trans cp1ChartInf).source ⊆ ({(0 : ℂ)}ᶜ : Set ℂ) := by
      intro z hz
      have h2 := hz.2
      simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm, cp1Chart0_symm] at h2
      exact fun h0 => h2 (congrArg ((↑) : ℂ → OnePoint ℂ) h0)
    intro z hz
    have hcd : ContDiffAt ℂ ∞ (fun w : ℂ => w⁻¹) z := contDiffAt_id.inv (hsub hz)
    have hev : (cp1ChartInf ∘ cp1Chart0.symm) =ᶠ[𝓝 z] fun w : ℂ => w⁻¹ :=
      Filter.Eventually.of_forall fun w => cp1ChartInf_coe w
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hsub : (cp1ChartInf.symm.trans cp1Chart0).source ⊆ ({(0 : ℂ)}ᶜ : Set ℂ) := by
      intro z hz
      have h2 := hz.2
      simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm] at h2
      intro h0; subst h0; rw [cp1ChartInf_symm_zero] at h2; exact h2 rfl
    intro z hz
    have hcd : ContDiffAt ℂ ∞ (fun w : ℂ => w⁻¹) z := contDiffAt_id.inv (hsub hz)
    have hev : (cp1Chart0 ∘ cp1ChartInf.symm) =ᶠ[𝓝 z] fun w : ℂ => w⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds (hsub hz)] with w hw
      simp only [Function.comp_def, cp1ChartInf_symm_ne hw, cp1Chart0_coe]
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · refine contDiffOn_id.congr fun z _ => ?_
    by_cases hz : z = 0
    · subst hz; simp [cp1ChartInf_symm_zero, cp1ChartInf_infty]
    · simp [cp1ChartInf_symm_ne hz, cp1ChartInf_coe]

private instance instChartedX_CP1 : ChartedSpace (Model 1) X_CP1 where
  atlas := {e | ∃ c₁ ∈ ({cp1Chart0, cp1ChartInf} : Set _),
    ∃ c₂ ∈ ({cp1Chart0, cp1ChartInf} : Set _), e = cp1ProdChart c₁ c₂}
  chartAt p := cp1ProdChart (cp1PickChart p.1) (cp1PickChart p.2)
  mem_chart_source p := ⟨mem_cp1PickChart_source p.1, mem_cp1PickChart_source p.2⟩
  chart_mem_atlas p := by
    refine ⟨cp1PickChart p.1, ?_, cp1PickChart p.2, ?_, rfl⟩
    · by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h]
    · by_cases h : p.2 = OnePoint.infty <;> simp [cp1PickChart, h]

private instance instManifoldX_CP1 : IsManifold 𝓘(ℂ, Model 1) ∞ X_CP1 := by
  refine { compatible := ?_ }
  rintro _ _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩ ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  have hdir : ∀ (a₁ a₂ b₁ b₂ : OpenPartialHomeomorph (OnePoint ℂ) ℂ),
      a₁ ∈ ({cp1Chart0, cp1ChartInf} : Set _) → a₂ ∈ ({cp1Chart0, cp1ChartInf} : Set _) →
      b₁ ∈ ({cp1Chart0, cp1ChartInf} : Set _) → b₂ ∈ ({cp1Chart0, cp1ChartInf} : Set _) →
      ContDiffOn ℂ ∞ ((cp1ProdChart b₁ b₂) ∘ (cp1ProdChart a₁ a₂).symm)
        ((cp1ProdChart a₁ a₂).symm.trans (cp1ProdChart b₁ b₂)).source := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂
    have h1 := cp1_trans_hol a₁ b₁ ha₁ hb₁
    have h2 := cp1_trans_hol a₂ b₂ ha₂ hb₂
    have hfst : ContDiffOn ℂ ∞ (fun y : Model 1 => (b₁ (a₁.symm (y.1 0))))
        ((cp1ProdChart a₁ a₂).symm.trans (cp1ProdChart b₁ b₂)).source := by
      refine h1.comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).contDiff.comp
          contDiff_fst).contDiffOn ?_
      intro y hy
      exact ⟨hy.1.1, hy.2.1⟩
    have hsnd : ContDiffOn ℂ ∞ (fun y : Model 1 => (b₂ (a₂.symm y.2)))
        ((cp1ProdChart a₁ a₂).symm.trans (cp1ProdChart b₁ b₂)).source := by
      refine h2.comp contDiff_snd.contDiffOn ?_
      intro y hy
      exact ⟨hy.1.2, hy.2.2⟩
    have hpi : ContDiffOn ℂ ∞ (fun y : Model 1 => (fun _ : Fin 1 => b₁ (a₁.symm (y.1 0))))
        ((cp1ProdChart a₁ a₂).symm.trans (cp1ProdChart b₁ b₂)).source :=
      contDiffOn_pi.mpr fun _ => hfst
    exact (hpi.prodMk hsnd).congr fun y _ => by
      apply Prod.ext
      · funext i; fin_cases i; rfl
      · rfl
  refine ⟨?_, ?_⟩
  · simp only [contDiffPregroupoid, mfld_simps]
    exact hdir c₁ c₂ d₁ d₂ hc₁ hc₂ hd₁ hd₂
  · simp only [contDiffPregroupoid, mfld_simps]
    exact hdir d₁ d₂ c₁ c₂ hd₁ hd₂ hc₁ hc₂

private instance instChartedN_CP1 : ChartedSpace (Model 1) N_CP1 where
  atlas := {e | ∃ c₁ ∈ ({cp1Chart0, cp1ChartInf} : Set _), e = cp1NChart c₁}
  chartAt p := cp1NChart (cp1PickChart p.1)
  mem_chart_source p := ⟨mem_cp1PickChart_source p.1, Set.mem_univ p.2⟩
  chart_mem_atlas p :=
    ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h], rfl⟩

private instance instManifoldN_CP1 : IsManifold 𝓘(ℂ, Model 1) ∞ N_CP1 := by
  refine { compatible := ?_ }
  rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨d₁, hd₁, rfl⟩
  have hdir : ∀ (a₁ b₁ : OpenPartialHomeomorph (OnePoint ℂ) ℂ),
      a₁ ∈ ({cp1Chart0, cp1ChartInf} : Set _) → b₁ ∈ ({cp1Chart0, cp1ChartInf} : Set _) →
      ContDiffOn ℂ ∞ ((cp1NChart b₁) ∘ (cp1NChart a₁).symm)
        ((cp1NChart a₁).symm.trans (cp1NChart b₁)).source := by
    intro a₁ b₁ ha₁ hb₁
    have h1 := cp1_trans_hol a₁ b₁ ha₁ hb₁
    have hfst : ContDiffOn ℂ ∞ (fun y : Model 1 => b₁ (a₁.symm (y.1 0)))
        ((cp1NChart a₁).symm.trans (cp1NChart b₁)).source := by
      refine h1.comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).contDiff.comp
          contDiff_fst).contDiffOn ?_
      intro y hy
      exact ⟨hy.1.1, hy.2.1⟩
    have hpi : ContDiffOn ℂ ∞ (fun y : Model 1 => (fun _ : Fin 1 => b₁ (a₁.symm (y.1 0))))
        ((cp1NChart a₁).symm.trans (cp1NChart b₁)).source :=
      contDiffOn_pi.mpr fun _ => hfst
    exact (hpi.prodMk contDiff_snd.contDiffOn).congr fun y _ => by
      apply Prod.ext
      · funext i; fin_cases i; rfl
      · rfl
  refine ⟨?_, ?_⟩
  · simp only [contDiffPregroupoid, mfld_simps]
    exact hdir c₁ d₁ hc₁ hd₁
  · simp only [contDiffPregroupoid, mfld_simps]
    exact hdir d₁ c₁ hd₁ hc₁

/-- Fubini-Study scalar factor `1 / (1 + |w|²)²` on `ℂ` (positive, real, smooth, and invariant under
`w ↦ w⁻¹`). -/
private def fsReal (w : ℂ) : ℝ := ((1 + Complex.normSq w) ^ 2)⁻¹

private lemma fsReal_pos (w : ℂ) : 0 < fsReal w := by
  unfold fsReal
  have := Complex.normSq_nonneg w
  positivity

private lemma contDiff_fsReal : ContDiff ℝ ∞ fsReal := by
  unfold fsReal
  have hns : ContDiff ℝ ∞ (fun w : ℂ => Complex.normSq w) := by
    have : (fun w : ℂ => Complex.normSq w) = fun w => w.re * w.re + w.im * w.im := by
      funext w; simp [Complex.normSq_apply]
    rw [this]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact ((contDiff_const.add hns).pow 2).inv fun w => by
    have := Complex.normSq_nonneg w
    have hpos : 0 < (1 + Complex.normSq w) ^ 2 := by positivity
    exact ne_of_gt hpos

private lemma fsReal_inv_invariance {w : ℂ} (hw : w ≠ 0) :
    fsReal w⁻¹ * Complex.normSq (-(w ^ 2)⁻¹) = fsReal w := by
  unfold fsReal
  have hnw : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have h1 : Complex.normSq w⁻¹ = (Complex.normSq w)⁻¹ := map_inv₀ Complex.normSq w
  have h2 : Complex.normSq (-(w ^ 2)⁻¹) = ((Complex.normSq w) ^ 2)⁻¹ := by
    rw [Complex.normSq_neg, map_inv₀, map_pow]
  rw [h1, h2]
  have hne1 : Complex.normSq w ≠ 0 := ne_of_gt hnw
  have hne2 : 1 + Complex.normSq w ≠ 0 := by positivity
  field_simp [hne1, hne2]
  ring

private lemma cp1_chart_fs_invariant (c₁ c₂ : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
    (hc₁ : c₁ = cp1Chart0 ∨ c₁ = cp1ChartInf) (hc₂ : c₂ = cp1Chart0 ∨ c₂ = cp1ChartInf)
    {p : OnePoint ℂ} (hp₁ : p ∈ c₁.source) (hp₂ : p ∈ c₂.source) (u v : ℂ) :
    (fsReal (c₂ p) : ℂ) *
        (fderiv ℂ (c₂ ∘ c₁.symm) (c₁ p) u * star (fderiv ℂ (c₂ ∘ c₁.symm) (c₁ p) v)) =
      (fsReal (c₁ p) : ℂ) * (u * star v) := by
  rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
  · have hev : (cp1Chart0 ∘ cp1Chart0.symm) =ᶠ[𝓝 (cp1Chart0 p)] id :=
      Filter.Eventually.of_forall fun w => cp1Chart0_coe w
    rw [hev.fderiv_eq, fderiv_id]; simp
  · cases p with
    | infty => exact absurd rfl hp₁
    | coe z =>
      have hz : z ≠ 0 := fun h => hp₂ (congrArg ((↑) : ℂ → OnePoint ℂ) h)
      have hev : (cp1ChartInf ∘ cp1Chart0.symm) =ᶠ[𝓝 z] fun w => w⁻¹ :=
        Filter.Eventually.of_forall fun w => cp1ChartInf_coe w
      have hfd : fderiv ℂ (cp1ChartInf ∘ cp1Chart0.symm) z =
          (-(z ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ := by
        rw [hev.fderiv_eq, (hasDerivAt_inv hz).hasFDerivAt.fderiv]
        apply ContinuousLinearMap.ext; intro w; simp [mul_comm]
      rw [cp1Chart0_coe, cp1ChartInf_coe, hfd]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, star_mul']
      have hmul : (-(z ^ 2)⁻¹) * star (-(z ^ 2)⁻¹) = (Complex.normSq (-(z ^ 2)⁻¹) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      calc (fsReal z⁻¹ : ℂ) * (-(z ^ 2)⁻¹ * u * (star (-(z ^ 2)⁻¹) * star v))
          = ((fsReal z⁻¹ : ℂ) * (-(z ^ 2)⁻¹ * star (-(z ^ 2)⁻¹))) * (u * star v) := by ring
        _ = ((fsReal z⁻¹ * Complex.normSq (-(z ^ 2)⁻¹) : ℝ) : ℂ) * (u * star v) := by
            rw [hmul, Complex.ofReal_mul]
        _ = (fsReal z : ℂ) * (u * star v) := by rw [fsReal_inv_invariance hz]
  · cases p with
    | infty => exact absurd rfl hp₂
    | coe z =>
      have hz : z ≠ 0 := fun h => hp₁ (congrArg ((↑) : ℂ → OnePoint ℂ) h)
      have hev : (cp1Chart0 ∘ cp1ChartInf.symm) =ᶠ[𝓝 z⁻¹] fun w => w⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds (inv_ne_zero hz)] with w hw
        simp only [Function.comp_def, cp1ChartInf_symm_ne hw, cp1Chart0_coe]
      have hfd : fderiv ℂ (cp1Chart0 ∘ cp1ChartInf.symm) z⁻¹ =
          (-((z⁻¹) ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ := by
        rw [hev.fderiv_eq, (hasDerivAt_inv (inv_ne_zero hz)).hasFDerivAt.fderiv]
        apply ContinuousLinearMap.ext; intro w; simp [mul_comm]
      rw [cp1Chart0_coe, cp1ChartInf_coe, hfd]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, star_mul']
      have hmul : (-((z⁻¹) ^ 2)⁻¹) * star (-((z⁻¹) ^ 2)⁻¹) =
          (Complex.normSq (-((z⁻¹) ^ 2)⁻¹) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      have hinv := fsReal_inv_invariance (inv_ne_zero hz)
      rw [inv_inv] at hinv
      calc (fsReal z : ℂ) * (-((z⁻¹) ^ 2)⁻¹ * u * (star (-((z⁻¹) ^ 2)⁻¹) * star v))
          = ((fsReal z : ℂ) * (-((z⁻¹) ^ 2)⁻¹ * star (-((z⁻¹) ^ 2)⁻¹))) * (u * star v) := by ring
        _ = ((fsReal z * Complex.normSq (-((z⁻¹) ^ 2)⁻¹) : ℝ) : ℂ) * (u * star v) := by
            rw [hmul, Complex.ofReal_mul]
        _ = (fsReal z⁻¹ : ℂ) * (u * star v) := by rw [hinv]
  · have hev : (cp1ChartInf ∘ cp1ChartInf.symm) =ᶠ[𝓝 (cp1ChartInf p)] id :=
      Filter.Eventually.of_forall fun z => by
        by_cases hz : z = 0
        · subst hz; simp [cp1ChartInf_symm_zero, cp1ChartInf_infty]
        · simp [cp1ChartInf_symm_ne hz, cp1ChartInf_coe]
    rw [hev.fderiv_eq, fderiv_id]; simp

/-- Explicit Fubini-Study product Kähler structure on `X_CP1 = ℂP¹ × ℂP¹`! -/
private def K_CP1 : KahlerStructure 1 X_CP1 where
  metric x u v :=
    (fsReal ((chartAt (Model 1) x x).1 0) : ℂ) * (u.1 0 * star (v.1 0)) +
      (fsReal ((chartAt (Model 1) x x).2) : ℂ) * (u.2 * star v.2)
  linear_left x a b u₁ u₂ v := by
    change (fsReal ((chartAt (Model 1) x x).1 0) : ℂ) *
        ((a * u₁.1 0 + b * u₂.1 0) * star (v.1 0)) +
      (fsReal ((chartAt (Model 1) x x).2) : ℂ) *
        ((a * u₁.2 + b * u₂.2) * star v.2) = _
    ring
  conj_symm x u v := by
    simp only [map_add, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  pos_def x u hu := by
    have hre1 : ((fsReal ((chartAt (Model 1) x x).1 0) : ℂ) * (u.1 0 * star (u.1 0))).re =
        fsReal ((chartAt (Model 1) x x).1 0) * Complex.normSq (u.1 0) := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre2 : ((fsReal ((chartAt (Model 1) x x).2) : ℂ) * (u.2 * star u.2)).re =
        fsReal ((chartAt (Model 1) x x).2) * Complex.normSq u.2 := by
      rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Complex.add_re, hre1, hre2]
    have hne : u.1 0 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hu; apply Prod.ext
      · funext i; fin_cases i; exact hall.1
      · exact hall.2
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (fsReal_pos _) (Complex.normSq_pos.mpr h1))
        (mul_nonneg (fsReal_pos _).le (Complex.normSq_nonneg _))
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (fsReal_pos _).le (Complex.normSq_nonneg _))
        (mul_pos (fsReal_pos _) (Complex.normSq_pos.mpr h2))
  smooth_in_charts := by
    intro e he u v y₀ hy₀
    -- On the open neighbourhood `e.target ∩ e.symm ⁻¹' e₀.source` (where `e₀ = chartAt (e.symm y₀)`
    -- is a FIXED atlas chart!), the pullback metric has a smooth formula in `φ = e₀ ∘ e.symm`!
    let x₀ : X_CP1 := e.symm y₀
    let e₀ := chartAt (Model 1) x₀
    let c₁ := cp1PickChart x₀.1
    let c₂ := cp1PickChart x₀.2
    have he₀_mem : e₀ ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ X_CP1 :=
      chart_mem_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞) x₀
    have hopen_U : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
    have hy₀_U : y₀ ∈ e.target ∩ e.symm ⁻¹' e₀.source :=
      ⟨hy₀, mem_chart_source (Model 1) x₀⟩
    let φ : Model 1 → Model 1 := e₀ ∘ e.symm
    have hφ_cd : ContDiffAt ℂ ∞ φ y₀ := by
      have h1 : ContMDiffAt 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) ∞ e.symm y₀ :=
        contMDiffAt_symm_of_mem_maximalAtlas he hy₀
      have h2 : ContMDiffAt 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) ∞ e₀ (e.symm y₀) :=
        contMDiffAt_of_mem_maximalAtlas he₀_mem (mem_chart_source (Model 1) x₀)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp y₀ h1)
    have hc1_target : c₁.target = Set.univ := by
      by_cases h : x₀.1 = OnePoint.infty <;> simp [c₁, cp1PickChart, h, cp1Chart0, cp1ChartInf]
    have hc2_target : c₂.target = Set.univ := by
      by_cases h : x₀.2 = OnePoint.infty <;> simp [c₂, cp1PickChart, h, cp1Chart0, cp1ChartInf]
    -- Show the metric pullback equals the fixed `φ`-formula on `e.target ∩ e.symm ⁻¹' e₀.source`!
    have hev_metric : (fun y : Model 1 =>
        (fsReal ((chartAt (Model 1) (e.symm y) (e.symm y)).1 0) : ℂ) *
          ((mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm y u).1 0 *
            star ((mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm y v).1 0)) +
        (fsReal ((chartAt (Model 1) (e.symm y) (e.symm y)).2) : ℂ) *
          ((mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm y u).2 *
            star ((mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm y v).2))) =ᶠ[𝓝 y₀]
        fun y : Model 1 =>
          (fsReal ((φ y).1 0) : ℂ) * ((fderiv ℂ φ y u).1 0 * star ((fderiv ℂ φ y v).1 0)) +
          (fsReal ((φ y).2) : ℂ) * ((fderiv ℂ φ y u).2 * star ((fderiv ℂ φ y v).2)) := by
      filter_upwards [hopen_U.mem_nhds hy₀_U] with y hy
      have hmd : MDifferentiableAt 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm y :=
        (contMDiffAt_symm_of_mem_maximalAtlas he hy.1).mdifferentiableAt (by simp)
      have hmfd : ∀ t : Model 1,
          (mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm y t : Model 1) =
            fderiv ℂ (chartAt (Model 1) (e.symm y) ∘ e.symm) y t := by
        intro t
        have h1 : mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm y =
            fderivWithin ℂ (writtenInExtChartAt 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) y e.symm)
              (Set.range 𝓘(ℂ, Model 1)) (extChartAt 𝓘(ℂ, Model 1) y y) :=
          if_pos hmd
        rw [h1]
        change fderivWithin ℂ (chartAt (Model 1) (e.symm y) ∘ e.symm) (Set.range id) y t = _
        rw [Set.range_id, fderivWithin_univ]
      rw [hmfd u, hmfd v]
      let d₁ := cp1PickChart (e.symm y).1
      let d₂ := cp1PickChart (e.symm y).2
      have hcd_φy : ContDiffAt ℂ ∞ φ y := by
        have h1 := contMDiffAt_symm_of_mem_maximalAtlas he hy.1
        have h2 := contMDiffAt_of_mem_maximalAtlas he₀_mem hy.2
        exact contMDiffAt_iff_contDiffAt.mp (h2.comp y h1)
      have htr_ev : (chartAt (Model 1) (e.symm y) ∘ e.symm) =ᶠ[𝓝 y]
          ((chartAt (Model 1) (e.symm y) ∘ e₀.symm) ∘ φ) := by
        filter_upwards [hopen_U.mem_nhds hy] with z hz
        simp only [Function.comp_def, φ, e₀.left_inv hz.2]
      have htr_cd : ContDiffAt ℂ ∞ (chartAt (Model 1) (e.symm y) ∘ e₀.symm) (φ y) := by
        have h := contDiffAt_chart_trans_hol he₀_mem
          (chart_mem_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞) (e.symm y))
          hy.2 (mem_chart_source (Model 1) (e.symm y))
        simpa [φ] using h
      rw [htr_ev.fderiv_eq, fderiv_comp y (htr_cd.differentiableAt (by simp))
        (hcd_φy.differentiableAt (by simp))]
      -- The product transition `chartAt (e.symm y) ∘ e₀.symm` splits diagonally on `(w, z)`!
      have hsplit_tr : (chartAt (Model 1) (e.symm y) ∘ e₀.symm) =
          fun p : Model 1 => (fun _ : Fin 1 => (d₁ ∘ c₁.symm) (p.1 0), (d₂ ∘ c₂.symm) p.2) := by
        funext p; apply Prod.ext
        · funext i; fin_cases i; rfl
        · rfl
      have h1_cd : ContDiffAt ℂ ∞ (d₁ ∘ c₁.symm) ((φ y).1 0) :=
        (cp1_trans_hol c₁ d₁ (by by_cases h : x₀.1 = OnePoint.infty <;> simp [c₁, cp1PickChart, h])
          (by by_cases h : (e.symm y).1 = OnePoint.infty <;> simp [d₁, cp1PickChart, h])).contDiffAt
          ((c₁.symm.trans d₁).open_source.mem_nhds
            ⟨hc1_target.symm ▸ Set.mem_univ _, by
              change c₁.symm (c₁ (e.symm y).1) ∈ d₁.source
              rw [c₁.left_inv hy.2.1]; exact mem_cp1PickChart_source _⟩)
      have h2_cd : ContDiffAt ℂ ∞ (d₂ ∘ c₂.symm) ((φ y).2) :=
        (cp1_trans_hol c₂ d₂ (by by_cases h : x₀.2 = OnePoint.infty <;> simp [c₂, cp1PickChart, h])
          (by by_cases h : (e.symm y).2 = OnePoint.infty <;> simp [d₂, cp1PickChart, h])).contDiffAt
          ((c₂.symm.trans d₂).open_source.mem_nhds
            ⟨hc2_target.symm ▸ Set.mem_univ _, by
              change c₂.symm (c₂ (e.symm y).2) ∈ d₂.source
              rw [c₂.left_inv hy.2.2]; exact mem_cp1PickChart_source _⟩)
      have hfd_tr : ∀ a : Model 1,
          (fderiv ℂ (chartAt (Model 1) (e.symm y) ∘ e₀.symm) (φ y) a).1 0 =
            fderiv ℂ (d₁ ∘ c₁.symm) ((φ y).1 0) (a.1 0) ∧
          (fderiv ℂ (chartAt (Model 1) (e.symm y) ∘ e₀.symm) (φ y) a).2 =
            fderiv ℂ (d₂ ∘ c₂.symm) ((φ y).2) a.2 := by
        intro a
        have hA : HasFDerivAt (fun p : Model 1 => fun _ : Fin 1 => (d₁ ∘ c₁.symm) (p.1 0))
            (ContinuousLinearMap.pi fun _ : Fin 1 =>
              (fderiv ℂ (d₁ ∘ c₁.symm) ((φ y).1 0)).comp
                ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
                  (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ))) (φ y) := by
          rw [hasFDerivAt_pi]
          intro _
          exact (h1_cd.differentiableAt (by simp)).hasFDerivAt.comp (φ y)
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
              (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)).hasFDerivAt
        have hB : HasFDerivAt (fun p : Model 1 => (d₂ ∘ c₂.symm) p.2)
            ((fderiv ℂ (d₂ ∘ c₂.symm) ((φ y).2)).comp
              (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ)) (φ y) :=
          (h2_cd.differentiableAt (by simp)).hasFDerivAt.comp (φ y)
            (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ).hasFDerivAt
        have hAB := hA.prodMk hB
        rw [hsplit_tr, hAB.fderiv]
        exact ⟨rfl, rfl⟩
      simp only [ContinuousLinearMap.comp_apply, (hfd_tr _).1, (hfd_tr _).2]
      have hinv1 := cp1_chart_fs_invariant c₁ d₁
        (by by_cases h : x₀.1 = OnePoint.infty <;> simp [c₁, cp1PickChart, h])
        (by by_cases h : (e.symm y).1 = OnePoint.infty <;> simp [d₁, cp1PickChart, h])
        hy.2.1 (mem_cp1PickChart_source (e.symm y).1)
        ((fderiv ℂ φ y u).1 0) ((fderiv ℂ φ y v).1 0)
      have hinv2 := cp1_chart_fs_invariant c₂ d₂
        (by by_cases h : x₀.2 = OnePoint.infty <;> simp [c₂, cp1PickChart, h])
        (by by_cases h : (e.symm y).2 = OnePoint.infty <;> simp [d₂, cp1PickChart, h])
        hy.2.2 (mem_cp1PickChart_source (e.symm y).2)
        ((fderiv ℂ φ y u).2) ((fderiv ℂ φ y v).2)
      have hφ1 : (φ y).1 0 = c₁ (e.symm y).1 := rfl
      have hφ2 : (φ y).2 = c₂ (e.symm y).2 := rfl
      have hd1 : (chartAt (Model 1) (e.symm y) (e.symm y)).1 0 = d₁ (e.symm y).1 := rfl
      have hd2 : (chartAt (Model 1) (e.symm y) (e.symm y)).2 = d₂ (e.symm y).2 := rfl
      rw [hφ1, hφ2, hd1, hd2, hinv1, hinv2]
    have hsmooth_rhs : ContDiffAt ℝ ∞
        (fun y : Model 1 =>
          (fsReal ((φ y).1 0) : ℂ) * ((fderiv ℂ φ y u).1 0 * star ((fderiv ℂ φ y v).1 0)) +
          (fsReal ((φ y).2) : ℂ) * ((fderiv ℂ φ y u).2 * star ((fderiv ℂ φ y v).2))) y₀ := by
      have hφ_r := hφ_cd.restrict_scalars ℝ
      have hfd_r := (hφ_cd.fderiv_right infty_add_one_le).restrict_scalars ℝ
      have hproj0 : ContDiff ℝ ∞ (fun p : Model 1 => p.1 0) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
          (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)).restrictScalars ℝ |>.contDiff
      have hfu : ContDiffAt ℝ ∞ (fun y => fderiv ℂ φ y u) y₀ :=
        ((ContinuousLinearMap.apply ℂ (Model 1) u).restrictScalars ℝ).contDiff.contDiffAt.comp
          y₀ hfd_r
      have hfv : ContDiffAt ℝ ∞ (fun y => fderiv ℂ φ y v) y₀ :=
        ((ContinuousLinearMap.apply ℂ (Model 1) v).restrictScalars ℝ).contDiff.contDiffAt.comp
          y₀ hfd_r
      have h1 : ContDiffAt ℝ ∞ (fun y => (fsReal ((φ y).1 0) : ℂ)) y₀ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp y₀
          (contDiff_fsReal.contDiffAt.comp y₀ (hproj0.contDiffAt.comp y₀ hφ_r))
      have h2 : ContDiffAt ℝ ∞ (fun y => (fsReal ((φ y).2) : ℂ)) y₀ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp y₀
          (contDiff_fsReal.contDiffAt.comp y₀ (contDiff_snd.contDiffAt.comp y₀ hφ_r))
      have hu1 := hproj0.contDiffAt.comp y₀ hfu
      have hv1 := Complex.conjCLE.contDiff.contDiffAt.comp y₀ (hproj0.contDiffAt.comp y₀ hfv)
      have hu2 := contDiff_snd.contDiffAt.comp y₀ hfu
      have hv2 := Complex.conjCLE.contDiff.contDiffAt.comp y₀ (contDiff_snd.contDiffAt.comp y₀ hfv)
      exact (h1.mul (hu1.mul hv1)).add (h2.mul (hu2.mul hv2))
    exact (hsmooth_rhs.congr_of_eventuallyEq hev_metric).contDiffWithinAt
  closed_kahlerForm := by
    intro e he y₀ hy₀ u v w
    let x₀ : X_CP1 := e.symm y₀
    let e₀ := chartAt (Model 1) x₀
    let c₁ := cp1PickChart x₀.1
    let c₂ := cp1PickChart x₀.2
    have he₀_mem : e₀ ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ X_CP1 :=
      chart_mem_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞) x₀
    have hopen_U : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
    have hy₀_U : y₀ ∈ e.target ∩ e.symm ⁻¹' e₀.source :=
      ⟨hy₀, mem_chart_source (Model 1) x₀⟩
    let φ : Model 1 → Model 1 := e₀ ∘ e.symm
    have hφ_cd : ContDiffAt ℂ ∞ φ y₀ := by
      have h1 := contMDiffAt_symm_of_mem_maximalAtlas he hy₀
      have h2 := contMDiffAt_of_mem_maximalAtlas he₀_mem (mem_chart_source (Model 1) x₀)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp y₀ h1)
    have hc1_target : c₁.target = Set.univ := by
      by_cases h : x₀.1 = OnePoint.infty <;> simp [c₁, cp1PickChart, h, cp1Chart0, cp1ChartInf]
    have hc2_target : c₂.target = Set.univ := by
      by_cases h : x₀.2 = OnePoint.infty <;> simp [c₂, cp1PickChart, h, cp1Chart0, cp1ChartInf]
    let ψ₁ : Model 1 → ℂ := fun z => (φ z).1 0
    let ψ₂ : Model 1 → ℂ := fun z => (φ z).2
    have hψ₁_cd : ContDiffAt ℂ ∞ ψ₁ y₀ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
        (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)).contDiff.contDiffAt.comp y₀ hφ_cd
    have hψ₂_cd : ContDiffAt ℂ ∞ ψ₂ y₀ :=
      (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ).contDiff.contDiffAt.comp y₀ hφ_cd
    let β₁ : Model 1 → Model 1 → Model 1 → ℝ := fun z a b =>
      fsReal (ψ₁ z) * ((fderiv ℝ ψ₁ z a).re * (fderiv ℝ ψ₁ z b).im -
        (fderiv ℝ ψ₁ z a).im * (fderiv ℝ ψ₁ z b).re)
    let β₂ : Model 1 → Model 1 → Model 1 → ℝ := fun z a b =>
      fsReal (ψ₂ z) * ((fderiv ℝ ψ₂ z a).re * (fderiv ℝ ψ₂ z b).im -
        (fderiv ℝ ψ₂ z a).im * (fderiv ℝ ψ₂ z b).re)
    -- Show `α(z, a, b) = β₁(z, a, b) + β₂(z, a, b)` on `e.target ∩ e.symm ⁻¹' e₀.source`!
    have hev_α : ∀ a b : Model 1,
        (fun z : Model 1 =>
          -((fsReal ((chartAt (Model 1) (e.symm z) (e.symm z)).1 0) : ℂ) *
              ((mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm z a).1 0 *
                star ((mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm z b).1 0)) +
            (fsReal ((chartAt (Model 1) (e.symm z) (e.symm z)).2) : ℂ) *
              ((mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm z a).2 *
                star ((mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm z b).2))).im) =ᶠ[𝓝 y₀]
          fun z => β₁ z a b + β₂ z a b := by
      intro a b
      filter_upwards [hopen_U.mem_nhds hy₀_U] with z hz
      have hmd : MDifferentiableAt 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm z :=
        (contMDiffAt_symm_of_mem_maximalAtlas he hz.1).mdifferentiableAt (by simp)
      have hmfd : ∀ t : Model 1,
          (mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm z t : Model 1) =
            fderiv ℂ (chartAt (Model 1) (e.symm z) ∘ e.symm) z t := by
        intro t
        have h1 : mfderiv 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) e.symm z =
            fderivWithin ℂ (writtenInExtChartAt 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) z e.symm)
              (Set.range 𝓘(ℂ, Model 1)) (extChartAt 𝓘(ℂ, Model 1) z z) :=
          if_pos hmd
        rw [h1]
        change fderivWithin ℂ (chartAt (Model 1) (e.symm z) ∘ e.symm) (Set.range id) z t = _
        rw [Set.range_id, fderivWithin_univ]
      rw [hmfd a, hmfd b]
      let d₁ := cp1PickChart (e.symm z).1
      let d₂ := cp1PickChart (e.symm z).2
      have hcd_φz : ContDiffAt ℂ ∞ φ z := by
        have h1 := contMDiffAt_symm_of_mem_maximalAtlas he hz.1
        have h2 := contMDiffAt_of_mem_maximalAtlas he₀_mem hz.2
        exact contMDiffAt_iff_contDiffAt.mp (h2.comp z h1)
      have htr_ev : (chartAt (Model 1) (e.symm z) ∘ e.symm) =ᶠ[𝓝 z]
          ((chartAt (Model 1) (e.symm z) ∘ e₀.symm) ∘ φ) := by
        filter_upwards [hopen_U.mem_nhds hz] with q hq
        simp only [Function.comp_def, φ, e₀.left_inv hq.2]
      have htr_cd : ContDiffAt ℂ ∞ (chartAt (Model 1) (e.symm z) ∘ e₀.symm) (φ z) := by
        have h := contDiffAt_chart_trans_hol he₀_mem
          (chart_mem_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞) (e.symm z))
          hz.2 (mem_chart_source (Model 1) (e.symm z))
        simpa [φ] using h
      rw [htr_ev.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp))
        (hcd_φz.differentiableAt (by simp))]
      have hsplit_tr : (chartAt (Model 1) (e.symm z) ∘ e₀.symm) =
          fun p : Model 1 => (fun _ : Fin 1 => (d₁ ∘ c₁.symm) (p.1 0), (d₂ ∘ c₂.symm) p.2) := by
        funext p; apply Prod.ext
        · funext i; fin_cases i; rfl
        · rfl
      have h1_cd : ContDiffAt ℂ ∞ (d₁ ∘ c₁.symm) ((φ z).1 0) :=
        (cp1_trans_hol c₁ d₁ (by by_cases h : x₀.1 = OnePoint.infty <;> simp [c₁, cp1PickChart, h])
          (by by_cases h : (e.symm z).1 = OnePoint.infty <;> simp [d₁, cp1PickChart, h])).contDiffAt
          ((c₁.symm.trans d₁).open_source.mem_nhds
            ⟨hc1_target.symm ▸ Set.mem_univ _, by
              change c₁.symm (c₁ (e.symm z).1) ∈ d₁.source
              rw [c₁.left_inv hz.2.1]; exact mem_cp1PickChart_source _⟩)
      have h2_cd : ContDiffAt ℂ ∞ (d₂ ∘ c₂.symm) ((φ z).2) :=
        (cp1_trans_hol c₂ d₂ (by by_cases h : x₀.2 = OnePoint.infty <;> simp [c₂, cp1PickChart, h])
          (by by_cases h : (e.symm z).2 = OnePoint.infty <;> simp [d₂, cp1PickChart, h])).contDiffAt
          ((c₂.symm.trans d₂).open_source.mem_nhds
            ⟨hc2_target.symm ▸ Set.mem_univ _, by
              change c₂.symm (c₂ (e.symm z).2) ∈ d₂.source
              rw [c₂.left_inv hz.2.2]; exact mem_cp1PickChart_source _⟩)
      have hfd_tr : ∀ t : Model 1,
          (fderiv ℂ (chartAt (Model 1) (e.symm z) ∘ e₀.symm) (φ z) t).1 0 =
            fderiv ℂ (d₁ ∘ c₁.symm) ((φ z).1 0) (t.1 0) ∧
          (fderiv ℂ (chartAt (Model 1) (e.symm z) ∘ e₀.symm) (φ z) t).2 =
            fderiv ℂ (d₂ ∘ c₂.symm) ((φ z).2) t.2 := by
        intro t
        have hA : HasFDerivAt (fun p : Model 1 => fun _ : Fin 1 => (d₁ ∘ c₁.symm) (p.1 0))
            (ContinuousLinearMap.pi fun _ : Fin 1 =>
              (fderiv ℂ (d₁ ∘ c₁.symm) ((φ z).1 0)).comp
                ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
                  (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ))) (φ z) := by
          rw [hasFDerivAt_pi]
          intro _
          exact (h1_cd.differentiableAt (by simp)).hasFDerivAt.comp (φ z)
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
              (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)).hasFDerivAt
        have hB : HasFDerivAt (fun p : Model 1 => (d₂ ∘ c₂.symm) p.2)
            ((fderiv ℂ (d₂ ∘ c₂.symm) ((φ z).2)).comp
              (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ)) (φ z) :=
          (h2_cd.differentiableAt (by simp)).hasFDerivAt.comp (φ z)
            (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ).hasFDerivAt
        rw [hsplit_tr, (hA.prodMk hB).fderiv]
        exact ⟨rfl, rfl⟩
      simp only [ContinuousLinearMap.comp_apply, (hfd_tr _).1, (hfd_tr _).2]
      have hinv1 := cp1_chart_fs_invariant c₁ d₁
        (by by_cases h : x₀.1 = OnePoint.infty <;> simp [c₁, cp1PickChart, h])
        (by by_cases h : (e.symm z).1 = OnePoint.infty <;> simp [d₁, cp1PickChart, h])
        hz.2.1 (mem_cp1PickChart_source (e.symm z).1)
        ((fderiv ℂ φ z a).1 0) ((fderiv ℂ φ z b).1 0)
      have hinv2 := cp1_chart_fs_invariant c₂ d₂
        (by by_cases h : x₀.2 = OnePoint.infty <;> simp [c₂, cp1PickChart, h])
        (by by_cases h : (e.symm z).2 = OnePoint.infty <;> simp [d₂, cp1PickChart, h])
        hz.2.2 (mem_cp1PickChart_source (e.symm z).2)
        ((fderiv ℂ φ z a).2) ((fderiv ℂ φ z b).2)
      have hφ1 : (φ z).1 0 = c₁ (e.symm z).1 := rfl
      have hφ2 : (φ z).2 = c₂ (e.symm z).2 := rfl
      have hd1 : (chartAt (Model 1) (e.symm z) (e.symm z)).1 0 = d₁ (e.symm z).1 := rfl
      have hd2 : (chartAt (Model 1) (e.symm z) (e.symm z)).2 = d₂ (e.symm z).2 := rfl
      rw [hφ1, hφ2, hd1, hd2, hinv1, hinv2]
      have hψ1_fd : ∀ t : Model 1, (fderiv ℂ φ z t).1 0 = fderiv ℝ ψ₁ z t := by
        intro t
        have h1 : HasFDerivAt ψ₁
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
              (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)).comp (fderiv ℂ φ z)) z :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
            (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ)).hasFDerivAt.comp z
            (hcd_φz.differentiableAt (by simp)).hasFDerivAt
        rw [(h1.restrictScalars ℝ).fderiv]; rfl
      have hψ2_fd : ∀ t : Model 1, (fderiv ℂ φ z t).2 = fderiv ℝ ψ₂ z t := by
        intro t
        have h2 : HasFDerivAt ψ₂
            ((ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ).comp (fderiv ℂ φ z)) z :=
          (ContinuousLinearMap.snd ℂ (Fin 1 → ℂ) ℂ).hasFDerivAt.comp z
            (hcd_φz.differentiableAt (by simp)).hasFDerivAt
        rw [(h2.restrictScalars ℝ).fderiv]; rfl
      rw [hψ1_fd a, hψ1_fd b, hψ2_fd a, hψ2_fd b]
      simp only [β₁, β₂, ψ₁, ψ₂, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hφ1, hφ2]
      ring
    -- Differentiability of `β₁, β₂` at `y₀` so `fderiv_fun_add` splits the sum!
    have hdiff_β : ∀ {ψ : Model 1 → ℂ} (hψ : ContDiffAt ℝ ∞ ψ y₀) (a b : Model 1),
        DifferentiableAt ℝ (fun z =>
          fsReal (ψ z) * ((fderiv ℝ ψ z a).re * (fderiv ℝ ψ z b).im -
            (fderiv ℝ ψ z a).im * (fderiv ℝ ψ z b).re)) y₀ := by
      intro ψ hψ a b
      have hL := (hψ.fderiv_right infty_add_one_le).differentiableAt (by simp)
      have ha := (ContinuousLinearMap.apply ℝ ℂ a).differentiableAt.comp y₀ hL
      have hb := (ContinuousLinearMap.apply ℝ ℂ b).differentiableAt.comp y₀ hL
      exact ((contDiff_fsReal.contDiffAt.differentiableAt (by simp)).comp y₀
        (hψ.differentiableAt (by simp))).mul
        (((Complex.reCLM.differentiableAt.comp y₀ ha).mul
            (Complex.imCLM.differentiableAt.comp y₀ hb)).sub
          ((Complex.imCLM.differentiableAt.comp y₀ ha).mul
            (Complex.reCLM.differentiableAt.comp y₀ hb)))
    dsimp only
    rw [(hev_α v w).fderiv_eq, (hev_α u w).fderiv_eq, (hev_α u v).fderiv_eq,
      fderiv_fun_add (hdiff_β (hψ₁_cd.restrict_scalars ℝ) v w)
        (hdiff_β (hψ₂_cd.restrict_scalars ℝ) v w),
      fderiv_fun_add (hdiff_β (hψ₁_cd.restrict_scalars ℝ) u w)
        (hdiff_β (hψ₂_cd.restrict_scalars ℝ) u w),
      fderiv_fun_add (hdiff_β (hψ₁_cd.restrict_scalars ℝ) u v)
        (hdiff_β (hψ₂_cd.restrict_scalars ℝ) u v)]
    have hc1 := pullback_complex_twoForm_closed contDiff_fsReal (hψ₁_cd.restrict_scalars ℝ) u v w
    have hc2 := pullback_complex_twoForm_closed contDiff_fsReal (hψ₂_cd.restrict_scalars ℝ) u v w
    simp only [add_apply]
    linarith [hc1, hc2]

/-- Normal-bundle divisor pair `P_CP1` for `D = ℂP¹ × {0} ⊂ X_CP1 = ℂP¹ × ℂP¹` with normal
bundle `N_CP1 = ℂP¹ × ℂ`. -/
private def P_CP1 : NormalBundleDivisor 1 X_CP1 N_CP1 where
  divX :=
    { carrier := Set.univ ×ˢ {((0 : ℂ) : OnePoint ℂ)}
      isClosed := isClosed_univ.prod isClosed_singleton
      isCompact := isCompact_univ.prod isCompact_singleton
      exists_adaptedChart := by
        intro x hx
        refine ⟨cp1ProdChart (cp1PickChart x.1) cp1Chart0, ?_, ?_, ?_⟩
        · exact subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
            ⟨cp1PickChart x.1, by by_cases h : x.1 = OnePoint.infty <;> simp [cp1PickChart, h],
              cp1Chart0, Set.mem_insert _ _, rfl⟩
        · refine ⟨mem_cp1PickChart_source x.1, ?_⟩
          have h2 : x.2 = ((0 : ℂ) : OnePoint ℂ) := hx.2
          rw [h2]; exact OnePoint.coe_ne_infty 0
        · intro q hq
          cases hq2 : q.2 with
          | infty => exact absurd hq2 hq.2
          | coe z =>
            change (q.1 ∈ Set.univ ∧ q.2 = ((0 : ℂ) : OnePoint ℂ)) ↔ cp1Chart0 q.2 = 0
            rw [hq2, cp1Chart0_coe]
            simp }
  divN :=
    { carrier := Set.univ ×ˢ {(0 : ℂ)}
      isClosed := isClosed_univ.prod isClosed_singleton
      isCompact := isCompact_univ.prod isCompact_singleton
      exists_adaptedChart := by
        intro y _
        refine ⟨cp1NChart (cp1PickChart y.1), ?_, ?_, ?_⟩
        · exact subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
            ⟨cp1PickChart y.1, by by_cases h : y.1 = OnePoint.infty <;> simp [cp1PickChart, h], rfl⟩
        · exact ⟨mem_cp1PickChart_source y.1, Set.mem_univ y.2⟩
        · intro r _
          change (r.1 ∈ Set.univ ∧ r.2 = 0) ↔ r.2 = 0
          simp }
  zeroSec p := (p.1, 0)
  zeroSecInv p := (p.1, ((0 : ℂ) : OnePoint ℂ))
  zeroSec_mapsTo _ _ := ⟨Set.mem_univ _, rfl⟩
  zeroSecInv_mapsTo _ _ := ⟨Set.mem_univ _, rfl⟩
  zeroSec_left_inv x hx := Prod.ext rfl hx.2.symm
  zeroSec_right_inv y hy := Prod.ext rfl hy.2.symm
  continuousOn_zeroSec := (continuous_fst.prodMk continuous_const).continuousOn
  continuousOn_zeroSecInv := (continuous_fst.prodMk continuous_const).continuousOn
  normalAtlas :=
    {(cp1ProdChart cp1Chart0 cp1Chart0, cp1NChart cp1Chart0),
      (cp1ProdChart cp1ChartInf cp1Chart0, cp1NChart cp1ChartInf)}
  normalAtlas_mem := by
    rintro ⟨eX, eN⟩ hmem
    have hcase : ∃ c ∈ ({cp1Chart0, cp1ChartInf} : Set _),
        eX = cp1ProdChart c cp1Chart0 ∧ eN = cp1NChart c := by
      rcases hmem with h | h
      · injection h with h1 h2; exact ⟨cp1Chart0, Set.mem_insert _ _, h1, h2⟩
      · have h' : (eX, eN) = (cp1ProdChart cp1ChartInf cp1Chart0, cp1NChart cp1ChartInf) := h
        injection h' with h1 h2; exact ⟨cp1ChartInf, Set.mem_insert_of_mem _ rfl, h1, h2⟩
    obtain ⟨c, hc, rfl, rfl⟩ := hcase
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨c, hc, cp1Chart0, Set.mem_insert _ _, rfl⟩
    · exact subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞) ⟨c, hc, rfl⟩
    · intro q hq
      cases hq2 : q.2 with
      | infty => exact absurd hq2 hq.2
      | coe z =>
        change (q.1 ∈ Set.univ ∧ q.2 = ((0 : ℂ) : OnePoint ℂ)) ↔ cp1Chart0 q.2 = 0
        rw [hq2, cp1Chart0_coe]
        simp
    · intro r _
      change (r.1 ∈ Set.univ ∧ r.2 = 0) ↔ r.2 = 0
      simp
    · intro q ⟨hq1, hq2⟩
      have h2 : q.2 = ((0 : ℂ) : OnePoint ℂ) := hq2.2
      refine ⟨⟨hq1.1, Set.mem_univ 0⟩, ?_⟩
      apply Prod.ext
      · funext i; fin_cases i; rfl
      · change (0 : ℂ) = cp1Chart0 q.2; rw [h2, cp1Chart0_coe]
    · intro r ⟨hr1, hr2⟩
      have h2 : r.2 = 0 := hr2.2
      refine ⟨⟨hr1.1, OnePoint.coe_ne_infty 0⟩, ?_⟩
      apply Prod.ext
      · funext i; fin_cases i; rfl
      · change cp1Chart0 ((0 : ℂ) : OnePoint ℂ) = r.2; rw [h2, cp1Chart0_coe]
  normalAtlas_covers := by
    intro x hx
    have h2 : x.2 = ((0 : ℂ) : OnePoint ℂ) := hx.2
    by_cases h1 : x.1 = OnePoint.infty
    · refine ⟨(cp1ProdChart cp1ChartInf cp1Chart0, cp1NChart cp1ChartInf),
        Set.mem_insert_of_mem _ rfl, ⟨?_, ?_⟩, ⟨?_, Set.mem_univ 0⟩⟩
      · rw [h1]; exact (OnePoint.coe_ne_infty 0).symm
      · rw [h2]; exact OnePoint.coe_ne_infty 0
      · rw [h1]; exact (OnePoint.coe_ne_infty 0).symm
    · refine ⟨(cp1ProdChart cp1Chart0 cp1Chart0, cp1NChart cp1Chart0),
        Set.mem_insert _ _, ⟨h1, ?_⟩, ⟨h1, Set.mem_univ 0⟩⟩
      rw [h2]; exact OnePoint.coe_ne_infty 0
  normal_linear_transition := by
    rintro ⟨eX₁, eN₁⟩ h1 ⟨eX₂, eN₂⟩ h2 x _ ζ _ _ _
    have hcase : ∀ p ∈ ({(cp1ProdChart cp1Chart0 cp1Chart0, cp1NChart cp1Chart0),
        (cp1ProdChart cp1ChartInf cp1Chart0, cp1NChart cp1ChartInf)} : Set _),
        ∃ c, p.1 = cp1ProdChart c cp1Chart0 ∧ p.2 = cp1NChart c := by
      rintro ⟨a, b⟩ (h | h)
      · injection h with h1 h2; exact ⟨cp1Chart0, h1, h2⟩
      · have h' : (a, b) = (cp1ProdChart cp1ChartInf cp1Chart0, cp1NChart cp1ChartInf) := h
        injection h' with h1 h2; exact ⟨cp1ChartInf, h1, h2⟩
    obtain ⟨c₁, rfl, rfl⟩ := hcase _ h1
    obtain ⟨c₂, rfl, rfl⟩ := hcase _ h2
    refine ⟨?_, ?_⟩
    · funext i; fin_cases i; rfl
    · dsimp only
      have hconst : (fun z : ℂ => (cp1ProdChart c₂ cp1Chart0
            ((cp1ProdChart c₁ cp1Chart0).symm (ζ, z))).2) = fun z => z := by
        funext z; rfl
      rw [hconst, deriv_id'', one_mul]
      rfl

/-- Composition of a `TubularDiffeo P` with a `TubularBiholoAuto P`. -/
private def compTubularDiffeo {n : ℕ} {X N : Type*}
    [TopologicalSpace X] [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
    [TopologicalSpace N] [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
    (P : NormalBundleDivisor n X N) (γ : TubularBiholoAuto P) (F : TubularDiffeo P) :
    TubularDiffeo P where
  source := F.source ∩ F.toFun ⁻¹' γ.source
  target := γ.target ∩ γ.invFun ⁻¹' (F.target ∩ γ.source)
  isOpen_source := F.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    F.isOpen_source γ.isOpen_source
  isOpen_target := γ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
    γ.isOpen_target (F.isOpen_target.inter γ.isOpen_source)
  divX_subset := fun x hx =>
    ⟨F.divX_subset hx, by simp [F.fixes_D x hx, γ.divN_subset_source (P.zeroSec_mapsTo hx)]⟩
  divN_subset := fun y hy => by
    have hinv : γ.invFun y = y := by
      have := γ.left_inv y (γ.divN_subset_source hy); rwa [γ.fixes_DN y hy] at this
    exact ⟨γ.divN_subset_target hy, by
      simp [hinv, F.divN_subset hy, γ.divN_subset_source hy]⟩
  toFun := γ.toFun ∘ F.toFun
  invFun := F.invFun ∘ γ.invFun
  mapsTo := fun x hx =>
    ⟨γ.mapsTo hx.2, by
      simp only [Set.mem_preimage, Function.comp_def, γ.left_inv _ hx.2]
      exact ⟨F.mapsTo hx.1, hx.2⟩⟩
  invMapsTo := fun y hy =>
    ⟨F.invMapsTo hy.2.1, by
      simp only [Set.mem_preimage, Function.comp_def, F.right_inv _ hy.2.1]
      exact hy.2.2⟩
  left_inv := fun x hx => by
    simp only [Function.comp_def, γ.left_inv _ hx.2, F.left_inv _ hx.1]
  right_inv := fun y hy => by
    simp only [Function.comp_def, F.right_inv _ hy.2.1, γ.right_inv _ hy.1]
  contMDiffOn_toFun :=
    (contMDiffOn_real_of_complex γ.contMDiffOn_toFun).comp
      (F.contMDiffOn_toFun.mono Set.inter_subset_left) (fun _ h => h.2)
  contMDiffOn_invFun :=
    F.contMDiffOn_invFun.comp
      ((contMDiffOn_real_of_complex γ.contMDiffOn_invFun).mono Set.inter_subset_left)
      (fun _ h => h.2.1)
  fixes_D := fun x hx => by
    simp only [Function.comp_def, F.fixes_D x hx, γ.fixes_DN _ (P.zeroSec_mapsTo hx)]

/-- The identity `TubularDiffeo P_CP1` (`(w, some z) ↦ (w, z)` on `ℂP¹ × {some z}`), holomorphic! -/
private def idDiffeo_CP1 : TubularDiffeo P_CP1 where
  source := Set.univ ×ˢ {p : OnePoint ℂ | p ≠ OnePoint.infty}
  target := Set.univ
  isOpen_source := isOpen_univ.prod isOpen_ne
  isOpen_target := isOpen_univ
  divX_subset := fun x hx => ⟨Set.mem_univ _, by rw [hx.2]; exact OnePoint.coe_ne_infty 0⟩
  divN_subset := Set.subset_univ _
  toFun p := (p.1, cp1Chart0 p.2)
  invFun p := (p.1, (p.2 : OnePoint ℂ))
  mapsTo _ _ := Set.mem_univ _
  invMapsTo _ _ := ⟨Set.mem_univ _, OnePoint.coe_ne_infty _⟩
  left_inv := fun p hp => Prod.ext rfl (cp1Chart0.left_inv hp.2)
  right_inv := fun _ _ => rfl
  contMDiffOn_toFun := by
    refine contMDiffOn_real_of_complex ?_
    intro p hp
    let eX := cp1ProdChart (cp1PickChart p.1) cp1Chart0
    let eN := cp1NChart (cp1PickChart p.1)
    have heX : eX ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ X_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h],
          cp1Chart0, Set.mem_insert _ _, rfl⟩
    have heN : eN ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ N_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h], rfl⟩
    have hpX : p ∈ eX.source := ⟨mem_cp1PickChart_source p.1, hp.2⟩
    have hev : (fun q : X_CP1 => (q.1, cp1Chart0 q.2)) =ᶠ[𝓝 p] eN.symm ∘ eX := by
      filter_upwards [eX.open_source.mem_nhds hpX] with q hq
      exact Prod.ext ((cp1PickChart p.1).left_inv hq.1).symm rfl
    have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas heN
      ⟨(cp1PickChart_target p.1).symm ▸ Set.mem_univ _, Set.mem_univ _⟩).comp p
      (contMDiffAt_of_mem_maximalAtlas heX hpX)
    exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
  contMDiffOn_invFun := by
    refine contMDiffOn_real_of_complex ?_
    intro p _
    let eX := cp1ProdChart (cp1PickChart p.1) cp1Chart0
    let eN := cp1NChart (cp1PickChart p.1)
    have heX : eX ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ X_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h],
          cp1Chart0, Set.mem_insert _ _, rfl⟩
    have heN : eN ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ N_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h], rfl⟩
    have hpN : p ∈ eN.source := ⟨mem_cp1PickChart_source p.1, Set.mem_univ _⟩
    have hev : (fun q : N_CP1 => (q.1, (q.2 : OnePoint ℂ))) =ᶠ[𝓝 p] eX.symm ∘ eN := by
      filter_upwards [eN.open_source.mem_nhds hpN] with q hq
      exact Prod.ext ((cp1PickChart p.1).left_inv hq.1).symm rfl
    have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas heX
      ⟨(cp1PickChart_target p.1).symm ▸ Set.mem_univ _, Set.mem_univ _⟩).comp p
      (contMDiffAt_of_mem_maximalAtlas heN hpN)
    exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
  fixes_D := fun x hx => Prod.ext rfl (by rw [hx.2]; rfl)

private lemma idDiffeo_CP1_hol :
    ContMDiffOn 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) ∞ idDiffeo_CP1.toFun idDiffeo_CP1.source ∧
    ContMDiffOn 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) ∞ idDiffeo_CP1.invFun idDiffeo_CP1.target := by
  constructor
  · intro p hp
    let eX := cp1ProdChart (cp1PickChart p.1) cp1Chart0
    let eN := cp1NChart (cp1PickChart p.1)
    have heX : eX ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ X_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h],
          cp1Chart0, Set.mem_insert _ _, rfl⟩
    have heN : eN ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ N_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h], rfl⟩
    have hpX : p ∈ eX.source :=
      ⟨mem_cp1PickChart_source p.1,
        (hp : p ∈ Set.univ ×ˢ {q : OnePoint ℂ | q ≠ OnePoint.infty}).2⟩
    have hev : idDiffeo_CP1.toFun =ᶠ[𝓝 p] eN.symm ∘ eX := by
      filter_upwards [eX.open_source.mem_nhds hpX] with q hq
      exact Prod.ext ((cp1PickChart p.1).left_inv hq.1).symm rfl
    have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas heN
      ⟨(cp1PickChart_target p.1).symm ▸ Set.mem_univ _, Set.mem_univ _⟩).comp p
      (contMDiffAt_of_mem_maximalAtlas heX hpX)
    exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
  · intro p _
    let eX := cp1ProdChart (cp1PickChart p.1) cp1Chart0
    let eN := cp1NChart (cp1PickChart p.1)
    have heX : eX ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ X_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h],
          cp1Chart0, Set.mem_insert _ _, rfl⟩
    have heN : eN ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ N_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h], rfl⟩
    have hpN : p ∈ eN.source := ⟨mem_cp1PickChart_source p.1, Set.mem_univ _⟩
    have hev : idDiffeo_CP1.invFun =ᶠ[𝓝 p] eX.symm ∘ eN := by
      filter_upwards [eN.open_source.mem_nhds hpN] with q hq
      exact Prod.ext ((cp1PickChart p.1).left_inv hq.1).symm rfl
    have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas heX
      ⟨(cp1PickChart_target p.1).symm ▸ Set.mem_univ _, Set.mem_univ _⟩).comp p
      (contMDiffAt_of_mem_maximalAtlas heN hpN)
    exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt

/-- Lifting a 1D complex map `g : ℂ → ℂ` on an open `S ⊆ ℂ` to a holomorphic/smooth map
`(w, z) ↦ (w, g z)` on `Set.univ ×ˢ S ⊆ N_CP1`. -/
private lemma contMDiffOn_N_fiber_hol {S : Set ℂ} (hS : IsOpen S) {g : ℂ → ℂ}
    (hg : ContDiffOn ℂ ∞ g S) :
    ContMDiffOn 𝓘(ℂ, Model 1) 𝓘(ℂ, Model 1) ∞
      (fun p : N_CP1 => ((p.1, g p.2) : N_CP1)) (Set.univ ×ˢ S : Set N_CP1) := by
  intro p hp
  let eN := cp1NChart (cp1PickChart p.1)
  have heN : eN ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ N_CP1 :=
    subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
      ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h], rfl⟩
  have hpN : p ∈ eN.source := ⟨mem_cp1PickChart_source p.1, Set.mem_univ _⟩
  let f : Model 1 → Model 1 := fun y => (y.1, g y.2)
  have hf_at : ContDiffAt ℂ ∞ f (eN p) :=
    contDiffAt_fst.prodMk ((hg.contDiffAt (hS.mem_nhds hp.2)).comp (eN p) contDiffAt_snd)
  have hev : (fun q : N_CP1 => ((q.1, g q.2) : N_CP1)) =ᶠ[𝓝 p] eN.symm ∘ f ∘ eN := by
    filter_upwards [eN.open_source.mem_nhds hpN] with q hq
    exact Prod.ext ((cp1PickChart p.1).left_inv hq.1).symm rfl
  have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas heN
    ⟨(cp1PickChart_target p.1).symm ▸ Set.mem_univ _, Set.mem_univ _⟩).comp p
    (hf_at.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas heN hpN))
  exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt

private lemma contMDiffOn_N_fiber_real {S : Set ℂ} (hS : IsOpen S) {g : ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ g S) :
    ContMDiffOn 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) ∞
      (fun p : N_CP1 => ((p.1, g p.2) : N_CP1)) (Set.univ ×ˢ S : Set N_CP1) := by
  have : IsManifold 𝓘(ℝ, Model 1) ∞ N_CP1 := isManifold_real_of_complex
  intro p hp
  let eN := cp1NChart (cp1PickChart p.1)
  have heN : eN ∈ maximalAtlas 𝓘(ℝ, Model 1) ∞ N_CP1 :=
    chart_mem_real_maximalAtlas (subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
      ⟨cp1PickChart p.1, by by_cases h : p.1 = OnePoint.infty <;> simp [cp1PickChart, h], rfl⟩)
  have hpN : p ∈ eN.source := ⟨mem_cp1PickChart_source p.1, Set.mem_univ _⟩
  let f : Model 1 → Model 1 := fun y => (y.1, g y.2)
  have hf_at : ContDiffAt ℝ ∞ f (eN p) :=
    contDiffAt_fst.prodMk ((hg.contDiffAt (hS.mem_nhds hp.2)).comp (eN p) contDiffAt_snd)
  have hev : (fun q : N_CP1 => ((q.1, g q.2) : N_CP1)) =ᶠ[𝓝 p] eN.symm ∘ f ∘ eN := by
    filter_upwards [eN.open_source.mem_nhds hpN] with q hq
    exact Prod.ext ((cp1PickChart p.1).left_inv hq.1).symm rfl
  have hcomp := (contMDiffAt_symm_of_mem_maximalAtlas heN
    ⟨(cp1PickChart_target p.1).symm ▸ Set.mem_univ _, Set.mem_univ _⟩).comp p
    (hf_at.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas heN hpN))
  exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt

/-- General 1D inverse-function helper on a ball `Metric.ball 0 r ⊆ ℂ`: any injective `C^∞` (over
`ℝ` or `ℂ`) map `g : ℂ → ℂ` with invertible derivative at every point of `Metric.ball 0 r` maps
`Metric.ball 0 r` diffeomorphically onto an open set containing `g 0`! -/
private lemma open_diffeo_of_inj_inv_fderiv {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ]
    {r : ℝ} (_hr : 0 < r) {g : ℂ → ℂ} (hg : ContDiffOn 𝕜 ∞ g (Metric.ball 0 r))
    (hinj : InjOn g (Metric.ball 0 r))
    (hinv : ∀ z ∈ Metric.ball (0 : ℂ) r, ∃ L : ℂ ≃L[𝕜] ℂ, HasFDerivAt g (L : ℂ →L[𝕜] ℂ) z) :
    IsOpen (g '' Metric.ball 0 r) ∧
      ∃ g_inv : ℂ → ℂ,
        MapsTo g_inv (g '' Metric.ball 0 r) (Metric.ball 0 r) ∧
        (∀ z ∈ Metric.ball 0 r, g_inv (g z) = z) ∧
        (∀ w ∈ g '' Metric.ball 0 r, g (g_inv w) = w) ∧
        ContDiffOn 𝕜 ∞ g_inv (g '' Metric.ball 0 r) := by
  have hloc : ∀ z ∈ Metric.ball (0 : ℂ) r,
      ∃ (Tz : Set ℂ) (φ : OpenPartialHomeomorph ℂ ℂ),
        IsOpen Tz ∧ g z ∈ Tz ∧ Tz ⊆ g '' Metric.ball 0 r ∧
        (∀ w ∈ Tz, φ.symm w ∈ Metric.ball 0 r ∧ g (φ.symm w) = w) ∧
        ContDiffAt 𝕜 ∞ φ.symm (g z) := by
    intro z hz
    obtain ⟨L, hfd⟩ := hinv z hz
    have hgz : ContDiffAt 𝕜 ∞ g z := hg.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    let φ := hgz.toOpenPartialHomeomorph g hfd (by simp)
    have hφ_coe : (φ : ℂ → ℂ) = g := rfl
    have hzφ : z ∈ φ.source := hgz.mem_toOpenPartialHomeomorph_source hfd (by simp)
    let Sz : Set ℂ := φ.source ∩ Metric.ball 0 r
    have hSz_open : IsOpen Sz := φ.open_source.inter Metric.isOpen_ball
    let Tz : Set ℂ := φ.target ∩ φ.symm ⁻¹' Sz
    have hTz_open : IsOpen Tz := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hSz_open
    have hgz_Tz : g z ∈ Tz := by
      refine ⟨?_, ?_⟩
      · change φ z ∈ φ.target; exact φ.map_source hzφ
      · simp only [Set.mem_preimage]
        change φ.symm (φ z) ∈ Sz
        rw [φ.left_inv hzφ]; exact ⟨hzφ, hz⟩
    have hTz_prop : ∀ w ∈ Tz, φ.symm w ∈ Metric.ball 0 r ∧ g (φ.symm w) = w := fun w hw =>
      ⟨hw.2.2, by change φ (φ.symm w) = w; exact φ.right_inv hw.1⟩
    have hTz_sub : Tz ⊆ g '' Metric.ball 0 r := fun w hw =>
      ⟨φ.symm w, (hTz_prop w hw).1, (hTz_prop w hw).2⟩
    have hcd_inv : ContDiffAt 𝕜 ∞ φ.symm (g z) := by
      have h1 : g z ∈ φ.target := hgz_Tz.1
      have h2 : φ.symm (g z) = z := by change φ.symm (φ z) = z; exact φ.left_inv hzφ
      exact φ.contDiffAt_symm h1 (by rwa [h2]) (by rwa [h2])
    exact ⟨Tz, φ, hTz_open, hgz_Tz, hTz_sub, hTz_prop, hcd_inv⟩
  choose Tz φ hTz_open hgz_Tz hTz_sub hTz_prop hcd_inv using hloc
  have hopen : IsOpen (g '' Metric.ball 0 r) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    exact Filter.mem_of_superset ((hTz_open z hz).mem_nhds (hgz_Tz z hz)) (hTz_sub z hz)
  let g_inv : ℂ → ℂ := fun w => if hw : w ∈ g '' Metric.ball 0 r then Classical.choose hw else 0
  have hmaps : MapsTo g_inv (g '' Metric.ball 0 r) (Metric.ball 0 r) := fun w hw => by
    simp only [g_inv, hw, dite_true]; exact (Classical.choose_spec hw).1
  have hright : ∀ w ∈ g '' Metric.ball 0 r, g (g_inv w) = w := fun w hw => by
    simp only [g_inv, hw, dite_true]; exact (Classical.choose_spec hw).2
  have hleft : ∀ z ∈ Metric.ball 0 r, g_inv (g z) = z := fun z hz =>
    hinj (hmaps ⟨z, hz, rfl⟩) hz (hright _ ⟨z, hz, rfl⟩)
  have hcd : ContDiffOn 𝕜 ∞ g_inv (g '' Metric.ball 0 r) := by
    rintro _ ⟨z, hz, rfl⟩
    have hev : g_inv =ᶠ[𝓝 (g z)] (φ z hz).symm := by
      filter_upwards [(hTz_open z hz).mem_nhds (hgz_Tz z hz)] with w hw
      have hw_im : w ∈ g '' Metric.ball 0 r := hTz_sub z hz hw
      exact hinj (hmaps hw_im) (hTz_prop z hz w hw).1
        ((hright w hw_im).trans (hTz_prop z hz w hw).2.symm)
    exact ((hcd_inv z hz).congr_of_eventuallyEq hev).contDiffWithinAt
  exact ⟨hopen, g_inv, hmaps, hleft, hright, hcd⟩

/-- Algebraic Lipschitz bound for `z ↦ z ^ l` on `Metric.ball 0 r` (`r > 0`, `l ≥ 1`). -/
private lemma norm_pow_sub_pow_le {l : ℕ} {r : ℝ} (hr : 0 < r)
    {z₁ z₂ : ℂ} (h1 : z₁ ∈ Metric.ball (0 : ℂ) r) (h2 : z₂ ∈ Metric.ball (0 : ℂ) r) :
    ‖z₁ ^ l - z₂ ^ l‖ ≤ (l : ℝ) * r ^ (l - 1) * ‖z₁ - z₂‖ := by
  cases l with
  | zero => simp
  | succ m =>
    have hfac : z₁ ^ (m + 1) - z₂ ^ (m + 1) =
        (z₁ - z₂) * ∑ i ∈ Finset.range (m + 1), z₁ ^ i * z₂ ^ (m - i) := by
      simpa [Nat.succ_sub_one, mul_comm] using (geom_sum₂_mul z₁ z₂ (m + 1)).symm
    rw [hfac, norm_mul]
    have h1n : ‖z₁‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using h1)
    have h2n : ‖z₂‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using h2)
    have hsum : ‖∑ i ∈ Finset.range (m + 1), z₁ ^ i * z₂ ^ (m - i)‖ ≤
        ((m + 1 : ℕ) : ℝ) * r ^ m := by
      calc ‖∑ i ∈ Finset.range (m + 1), z₁ ^ i * z₂ ^ (m - i)‖
          ≤ ∑ i ∈ Finset.range (m + 1), ‖z₁ ^ i * z₂ ^ (m - i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range (m + 1), r ^ m := by
            refine Finset.sum_le_sum fun i hi => ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖z₁‖ ^ i * ‖z₂‖ ^ (m - i)
                ≤ r ^ i * r ^ (m - i) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1n i)
                    (pow_le_pow_left₀ (norm_nonneg _) h2n (m - i)) (by positivity) (by positivity)
              _ = r ^ (i + (m - i)) := (pow_add r i (m - i)).symm
              _ = r ^ m := by rw [Nat.add_sub_cancel' him]
        _ = ((m + 1 : ℕ) : ℝ) * r ^ m := by simp [Finset.sum_const]
    have hgoal : ‖z₁ - z₂‖ * ‖∑ i ∈ Finset.range (m + 1), z₁ ^ i * z₂ ^ (m - i)‖ ≤
        ((m + 1 : ℕ) : ℝ) * r ^ m * ‖z₁ - z₂‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    simpa only [Nat.succ_sub_one] using hgoal

/-- The identity `InfNbhdIso P_CP1 l` (for ANY `l : ℕ`) induced by `idDiffeo_CP1`, now 100%
rigorous on compact `X_CP1 = ℂP¹ × ℂP¹` via `IsHolNearD`! -/
private def idInfIso_CP1 (l : ℕ) : InfNbhdIso P_CP1 l where
  pull _ _ h := h ∘ idDiffeo_CP1.toFun
  push _ _ f := f ∘ idDiffeo_CP1.invFun
  pull_hol := fun U V h hcompat hh => by
    obtain ⟨V', hV', hoV', hdV', hh'⟩ := hh
    let U' : Set X_CP1 := (U ∩ idDiffeo_CP1.source) ∩ idDiffeo_CP1.toFun ⁻¹' V'
    have hU'_open : IsOpen U' :=
      (idDiffeo_CP1_hol.1.mono Set.inter_subset_right).continuousOn.isOpen_inter_preimage
        (hcompat.1.inter idDiffeo_CP1.isOpen_source) hoV'
    refine ⟨U', Set.inter_subset_left.trans Set.inter_subset_left, hU'_open, fun q hq => ?_, ?_⟩
    · refine ⟨⟨hq.1, idDiffeo_CP1.divX_subset hq.2⟩, ?_⟩
      simp only [Set.mem_preimage, idDiffeo_CP1.fixes_D q hq.2]
      have hy : P_CP1.zeroSec q ∈ V ∩ P_CP1.divN.carrier := by
        rw [← hcompat.2.2]; exact ⟨q, hq, rfl⟩
      exact hdV' hy
    · exact hh'.comp (idDiffeo_CP1_hol.1.mono
        (Set.inter_subset_left.trans Set.inter_subset_right)) (fun _ hq => hq.2)
  push_hol := fun U V f hcompat hf => by
    obtain ⟨U', hU', hoU', hdU', hf'⟩ := hf
    let V' : Set N_CP1 := V ∩ idDiffeo_CP1.invFun ⁻¹' U'
    have hV'_open : IsOpen V' :=
      (idDiffeo_CP1_hol.2.mono (Set.subset_univ _)).continuousOn.isOpen_inter_preimage
        hcompat.2.1 hoU'
    refine ⟨V', Set.inter_subset_left, hV'_open, fun y hy => ?_, ?_⟩
    · refine ⟨hy.1, ?_⟩
      have hx : P_CP1.zeroSecInv y ∈ U ∩ P_CP1.divX.carrier := by
        rw [← (compatOpens_symm_iff.mp hcompat).2.2]; exact ⟨y, hy, rfl⟩
      have hinv_eq : idDiffeo_CP1.invFun y = P_CP1.zeroSecInv y :=
        Prod.ext rfl (by change (y.2 : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ); rw [hy.2.2])
      simp only [Set.mem_preimage, hinv_eq]
      exact hdU' hx
    · exact hf'.comp (idDiffeo_CP1_hol.2.mono (Set.subset_univ _)) (fun _ hy => hy.2)
  pull_congr := fun U V h₁ h₂ hcompat hh₁ hh₂ heq => by
    intro x hx eX heX hxeX j hj
    let eN := cp1NChart (cp1PickChart x.1)
    have heN : eN ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ N_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1PickChart x.1, by by_cases h : x.1 = OnePoint.infty <;> simp [cp1PickChart, h], rfl⟩
    have hyN : P_CP1.zeroSec x ∈ eN.source := ⟨mem_cp1PickChart_source x.1, Set.mem_univ _⟩
    have hxV : P_CP1.zeroSec x ∈ V ∩ P_CP1.divN.carrier := by
      rw [← hcompat.2.2]; exact ⟨x, hx, rfl⟩
    have h1 : ContDiffAt ℂ ∞ ((fun y => h₁ y - h₂ y) ∘ eN.symm) (eN (P_CP1.zeroSec x)) :=
      contDiffAt_holNearD_chart (isHolNearD_sub hh₁ hh₂) heN hxV hyN
    have htr : ContDiffAt ℂ ∞ (eN ∘ idDiffeo_CP1.toFun ∘ eX.symm) (eX x) :=
      contDiffAt_hol_map_chart idDiffeo_CP1.isOpen_source idDiffeo_CP1_hol.1 heX heN
        (idDiffeo_CP1.divX_subset hx.2) hxeX (by rw [idDiffeo_CP1.fixes_D x hx.2]; exact hyN)
    have hev : ((fun q => h₁ (idDiffeo_CP1.toFun q) - h₂ (idDiffeo_CP1.toFun q)) ∘ eX.symm) =ᶠ[
        𝓝 (eX x)] (((fun y => h₁ y - h₂ y) ∘ eN.symm) ∘ (eN ∘ idDiffeo_CP1.toFun ∘ eX.symm)) := by
      have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹'
          (idDiffeo_CP1.source ∩ idDiffeo_CP1.toFun ⁻¹' eN.source)) :=
        eX.continuousOn_symm.isOpen_inter_preimage eX.open_target
          (idDiffeo_CP1_hol.1.continuousOn.isOpen_inter_preimage idDiffeo_CP1.isOpen_source
            eN.open_source)
      have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹'
          (idDiffeo_CP1.source ∩ idDiffeo_CP1.toFun ⁻¹' eN.source) :=
        ⟨eX.map_source hxeX, by
          simp only [Set.mem_preimage, eX.left_inv hxeX]
          exact ⟨idDiffeo_CP1.divX_subset hx.2, by
            simp [idDiffeo_CP1.fixes_D x hx.2, hyN]⟩⟩
      filter_upwards [hopen.mem_nhds hmem] with y hy
      dsimp only [Function.comp_def]
      rw [eN.left_inv hy.2.2]
    change iteratedFDeriv ℂ j
        ((fun q => h₁ (idDiffeo_CP1.toFun q) - h₂ (idDiffeo_CP1.toFun q)) ∘ eX.symm) (eX x) = 0
    rw [(hev.iteratedFDeriv ℂ j).eq_of_nhds]
    have hval : (eN ∘ idDiffeo_CP1.toFun ∘ eX.symm) (eX x) = eN (P_CP1.zeroSec x) := by
      simp only [Function.comp_def, eX.left_inv hxeX, idDiffeo_CP1.fixes_D x hx.2]
    exact iteratedFDeriv_comp_const_zero htr (by rw [hval]; exact h1)
      (fun i hi => by rw [hval]; exact heq (P_CP1.zeroSec x) hxV eN heN hyN i hi) j hj
  push_congr := fun U V f₁ f₂ hcompat hf₁ hf₂ heq => by
    intro y hy eN heN hyeN j hj
    let eX := cp1ProdChart (cp1PickChart y.1) cp1Chart0
    have heX : eX ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ X_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1PickChart y.1, by by_cases h : y.1 = OnePoint.infty <;> simp [cp1PickChart, h],
          cp1Chart0, Set.mem_insert _ _, rfl⟩
    have hxX : P_CP1.zeroSecInv y ∈ eX.source :=
      ⟨mem_cp1PickChart_source y.1, OnePoint.coe_ne_infty 0⟩
    have hyU : P_CP1.zeroSecInv y ∈ U ∩ P_CP1.divX.carrier := by
      rw [← (compatOpens_symm_iff.mp hcompat).2.2]; exact ⟨y, hy, rfl⟩
    have hinv_eq : idDiffeo_CP1.invFun y = P_CP1.zeroSecInv y :=
      Prod.ext rfl (by change (y.2 : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ); rw [hy.2.2])
    have h1 : ContDiffAt ℂ ∞ ((fun q => f₁ q - f₂ q) ∘ eX.symm) (eX (P_CP1.zeroSecInv y)) :=
      contDiffAt_holNearD_chart (isHolNearD_sub hf₁ hf₂) heX hyU hxX
    have htr : ContDiffAt ℂ ∞ (eX ∘ idDiffeo_CP1.invFun ∘ eN.symm) (eN y) :=
      contDiffAt_hol_map_chart idDiffeo_CP1.isOpen_target idDiffeo_CP1_hol.2 heN heX
        (Set.mem_univ y) hyeN (by rw [hinv_eq]; exact hxX)
    have hev : ((fun r => f₁ (idDiffeo_CP1.invFun r) - f₂ (idDiffeo_CP1.invFun r)) ∘ eN.symm) =ᶠ[
        𝓝 (eN y)] (((fun q => f₁ q - f₂ q) ∘ eX.symm) ∘ (eX ∘ idDiffeo_CP1.invFun ∘ eN.symm)) := by
      have hopen : IsOpen (eN.target ∩ eN.symm ⁻¹'
          (idDiffeo_CP1.target ∩ idDiffeo_CP1.invFun ⁻¹' eX.source)) :=
        eN.continuousOn_symm.isOpen_inter_preimage eN.open_target
          (idDiffeo_CP1_hol.2.continuousOn.isOpen_inter_preimage idDiffeo_CP1.isOpen_target
            eX.open_source)
      have hmem : eN y ∈ eN.target ∩ eN.symm ⁻¹'
          (idDiffeo_CP1.target ∩ idDiffeo_CP1.invFun ⁻¹' eX.source) :=
        ⟨eN.map_source hyeN, by
          simp only [Set.mem_preimage, eN.left_inv hyeN]
          exact ⟨Set.mem_univ y, by simp [hinv_eq, hxX]⟩⟩
      filter_upwards [hopen.mem_nhds hmem] with z hz
      dsimp only [Function.comp_def]
      rw [eX.left_inv hz.2.2]
    change iteratedFDeriv ℂ j
        ((fun r => f₁ (idDiffeo_CP1.invFun r) - f₂ (idDiffeo_CP1.invFun r)) ∘ eN.symm) (eN y) = 0
    rw [(hev.iteratedFDeriv ℂ j).eq_of_nhds]
    have hval : (eX ∘ idDiffeo_CP1.invFun ∘ eN.symm) (eN y) = eX (P_CP1.zeroSecInv y) := by
      simp only [Function.comp_def, eN.left_inv hyeN, hinv_eq]
    exact iteratedFDeriv_comp_const_zero htr (by rw [hval]; exact h1)
      (fun i hi => by rw [hval]; exact heq (P_CP1.zeroSecInv y) hyU eX heX hxX i hi) j hj
  pull_const := fun _ _ c _ => eqModOrder_refl (fun _ => c)
  pull_add := fun _ _ h₁ h₂ _ _ _ => eqModOrder_refl _
  pull_mul := fun _ _ h₁ h₂ _ _ _ => eqModOrder_refl _
  push_const := fun _ _ c _ => eqModOrder_refl (fun _ => c)
  push_add := fun _ _ f₁ f₂ _ _ _ => eqModOrder_refl _
  push_mul := fun _ _ f₁ f₂ _ _ _ => eqModOrder_refl _
  pull_restrict := fun _ _ _ _ h _ _ _ _ _ => eqModOrder_refl _
  push_restrict := fun _ _ _ _ f _ _ _ _ _ => eqModOrder_refl _
  pull_fixes_D := fun _ _ h _ _ x hx => by simp [idDiffeo_CP1.fixes_D x hx.2]
  push_fixes_D := fun _ _ f _ _ y hy => by
    have hinv_eq : idDiffeo_CP1.invFun y = P_CP1.zeroSecInv y :=
      Prod.ext rfl (by change (y.2 : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ); rw [hy.2.2])
    simp [hinv_eq]
  pull_push := fun U V f hcompat _ => by
    intro x hx eX heX hxeX j _
    have hev : ((fun q => f (idDiffeo_CP1.invFun (idDiffeo_CP1.toFun q)) - f q) ∘ eX.symm) =ᶠ[
        𝓝 (eX x)] fun _ => (0 : ℂ) := by
      have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹' idDiffeo_CP1.source) :=
        eX.continuousOn_symm.isOpen_inter_preimage eX.open_target idDiffeo_CP1.isOpen_source
      have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹' idDiffeo_CP1.source :=
        ⟨eX.map_source hxeX, by simp [eX.left_inv hxeX, idDiffeo_CP1.divX_subset hx.2]⟩
      filter_upwards [hopen.mem_nhds hmem] with y hy
      simp [idDiffeo_CP1.left_inv _ hy.2]
    change iteratedFDeriv ℂ j
        ((fun q => f (idDiffeo_CP1.invFun (idDiffeo_CP1.toFun q)) - f q) ∘ eX.symm) (eX x) = 0
    rw [(hev.iteratedFDeriv ℂ j).eq_of_nhds]
    exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℂ) (E := Model 1) (F := ℂ) (n := j)) (eX x)
  push_pull := fun _ _ h _ _ => by
    have heq : (h ∘ idDiffeo_CP1.toFun) ∘ idDiffeo_CP1.invFun = h := by
      funext y; simp [Function.comp_def, idDiffeo_CP1.right_inv y (Set.mem_univ y)]
    rw [heq]; exact eqModOrder_refl h

/-- For every `l ≥ 1`, construct the explicit holomorphic tubular automorphism `γ_l` of `N_CP1`:
`(w, 2z)` for `l = 1`, and `(w, z + z^l)` on `Set.univ ×ˢ Metric.ball 0 (1 / (4 * l))` for `l ≥ 2`!
It fixes `idInfIso_CP1 l` under post-composition yet shifts the `l`-jet nontrivially! -/
private lemma exists_gamma_l (l : ℕ) (hl : 1 ≤ l) :
    ∃ γ : TubularBiholoAuto P_CP1,
      IsPostCompInfIso P_CP1 l γ (idInfIso_CP1 l) (idInfIso_CP1 l) ∧
      iteratedFDeriv ℝ l
        (cp1NChart cp1Chart0 ∘ γ.toFun ∘ (cp1NChart cp1Chart0).symm) 0 ≠
          iteratedFDeriv ℝ l (id : Model 1 → Model 1) 0 := by
  by_cases hl1 : l = 1
  · subst hl1
    let γ : TubularBiholoAuto P_CP1 :=
      { source := Set.univ
        target := Set.univ
        isOpen_source := isOpen_univ
        isOpen_target := isOpen_univ
        divN_subset_source := Set.subset_univ _
        divN_subset_target := Set.subset_univ _
        toFun := fun p => (p.1, 2 * p.2)
        invFun := fun p => (p.1, (2 : ℂ)⁻¹ * p.2)
        mapsTo := fun _ _ => Set.mem_univ _
        invMapsTo := fun _ _ => Set.mem_univ _
        left_inv := fun p _ => Prod.ext rfl (by ring)
        right_inv := fun p _ => Prod.ext rfl (by ring)
        contMDiffOn_toFun := by
          have := contMDiffOn_N_fiber_hol (S := Set.univ) isOpen_univ (g := fun z : ℂ => 2 * z)
            ((contDiff_const (c := (2 : ℂ))).mul contDiff_id).contDiffOn
          simpa [Set.univ_prod_univ] using this
        contMDiffOn_invFun := by
          have := contMDiffOn_N_fiber_hol (S := Set.univ) isOpen_univ
            (g := fun z : ℂ => (2 : ℂ)⁻¹ * z)
            ((contDiff_const (c := (2 : ℂ)⁻¹)).mul contDiff_id).contDiffOn
          simpa [Set.univ_prod_univ] using this
        fixes_DN := fun y hy => Prod.ext rfl (by rw [hy.2]; ring) }
    refine ⟨γ, ?_, ?_⟩
    · intro U V h hcompat _ _ x hx eX _ hxeX j hj
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      rw [iteratedFDeriv_zero_eq_zero_iff]
      simp only [Function.comp_def, idInfIso_CP1, eX.left_inv hxeX, idDiffeo_CP1.fixes_D x hx.2,
        γ.fixes_DN _ (P_CP1.zeroSec_mapsTo hx.2), sub_self]
    · intro heq
      have h1 := congrFun (congrArg DFunLike.coe heq) (fun _ : Fin 1 => ((0, 1) : Model 1))
      have hfn : (cp1NChart cp1Chart0 ∘ γ.toFun ∘ (cp1NChart cp1Chart0).symm) =
          fun y : Model 1 => (y.1, 2 * y.2) := by
        funext y; apply Prod.ext
        · funext i; fin_cases i; rfl
        · rfl
      rw [hfn, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, fderiv_id] at h1
      have hfd : HasFDerivAt (fun y : Model 1 => (y.1, 2 * y.2))
          ((ContinuousLinearMap.fst ℝ (Fin 1 → ℂ) ℂ).prod
            ((2 : ℝ) • ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ)) 0 := by
        refine (ContinuousLinearMap.fst ℝ (Fin 1 → ℂ) ℂ).hasFDerivAt.prodMk ?_
        have := ((ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ).hasFDerivAt
          (x := (0 : Model 1))).const_smul (2 : ℝ)
        convert this using 1
        funext y; simp [Complex.real_smul]
      rw [hfd.fderiv] at h1
      have h2 := congrArg Prod.snd h1
      norm_num at h2
  · have hl2 : 2 ≤ l := by omega
    let r : ℝ := 1 / (4 * (l : ℝ))
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_le1 : r ≤ 1 := by
      dsimp [r]; rw [div_le_one (by positivity)]
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
      linarith
    have hcoeff_le : (l : ℝ) * r ^ (l - 1) ≤ 1 / 4 := by
      have hpow : r ^ (l - 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_le1 (by omega)
      calc (l : ℝ) * r ^ (l - 1) ≤ (l : ℝ) * r ^ 1 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (l : ℝ) * (1 / (4 * (l : ℝ))) := by rw [pow_one]
        _ = 1 / 4 := by
            have hl0 : (l : ℝ) ≠ 0 := by positivity
            field_simp [hl0]
    let g : ℂ → ℂ := fun z => z + z ^ l
    have hg_cd : ContDiffOn ℂ ∞ g (Metric.ball 0 r) :=
      (contDiff_id.add (contDiff_id.pow l)).contDiffOn
    have hg_inj : InjOn g (Metric.ball 0 r) := by
      intro z₁ h1 z₂ h2 hgeq
      have hsub : z₁ - z₂ = -(z₁ ^ l - z₂ ^ l) := by
        have : z₁ + z₁ ^ l = z₂ + z₂ ^ l := hgeq
        linear_combination this
      have hnorm : ‖z₁ - z₂‖ ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖ := by
        calc ‖z₁ - z₂‖ = ‖z₁ ^ l - z₂ ^ l‖ := by rw [hsub, norm_neg]
          _ ≤ (l : ℝ) * r ^ (l - 1) * ‖z₁ - z₂‖ := norm_pow_sub_pow_le hr_pos h1 h2
          _ ≤ (1 / 4 : ℝ) * ‖z₁ - z₂‖ :=
              mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
      have h0 : ‖z₁ - z₂‖ = 0 := by linarith [norm_nonneg (z₁ - z₂)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hg_inv : ∀ z ∈ Metric.ball (0 : ℂ) r,
        ∃ L : ℂ ≃L[ℂ] ℂ, HasFDerivAt g (L : ℂ →L[ℂ] ℂ) z := by
      intro z hz
      let c : ℂ := 1 + (l : ℂ) * z ^ (l - 1)
      have hc_ne : c ≠ 0 := by
        intro hc0
        have h1 : (l : ℂ) * z ^ (l - 1) = -1 := by linear_combination hc0
        have hzn : ‖z‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
        have hnorm : ‖(l : ℂ) * z ^ (l - 1)‖ ≤ 1 / 4 := by
          rw [norm_mul, Complex.norm_natCast, norm_pow]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzn (l - 1))
            (by positivity)).trans hcoeff_le
        rw [h1, norm_neg, norm_one] at hnorm
        norm_num at hnorm
      let L : ℂ ≃L[ℂ] ℂ :=
        ContinuousLinearEquiv.equivOfInverse
          (c • ContinuousLinearMap.id ℂ ℂ) (c⁻¹ • ContinuousLinearMap.id ℂ ℂ)
          (fun w => by simp [smul_eq_mul, inv_mul_cancel_left₀ hc_ne])
          (fun w => by simp [smul_eq_mul, mul_inv_cancel_left₀ hc_ne])
      refine ⟨L, ?_⟩
      have hd : HasDerivAt g c z := (hasDerivAt_id z).fun_add (hasDerivAt_pow l z)
      have hL_eq : (L : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ c := by
        apply ContinuousLinearMap.ext; intro w; simp [L, mul_comm]
      rw [hL_eq]
      exact hd.hasFDerivAt
    obtain ⟨hopen_im, g_inv, hmaps_inv, hleft_inv, hright_inv, hcd_inv⟩ :=
      open_diffeo_of_inj_inv_fderiv hr_pos hg_cd hg_inj hg_inv
    have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr_pos
    have hg0 : g 0 = 0 := by simp [g, zero_pow (by omega : l ≠ 0)]
    have h0_im : (0 : ℂ) ∈ g '' Metric.ball 0 r := ⟨0, h0_ball, hg0⟩
    let γ : TubularBiholoAuto P_CP1 :=
      { source := Set.univ ×ˢ Metric.ball 0 r
        target := Set.univ ×ˢ (g '' Metric.ball 0 r)
        isOpen_source := isOpen_univ.prod Metric.isOpen_ball
        isOpen_target := isOpen_univ.prod hopen_im
        divN_subset_source := fun y hy => ⟨Set.mem_univ _, by rw [hy.2]; exact h0_ball⟩
        divN_subset_target := fun y hy => ⟨Set.mem_univ _, by rw [hy.2]; exact h0_im⟩
        toFun := fun p => (p.1, g p.2)
        invFun := fun p => (p.1, g_inv p.2)
        mapsTo := fun p hp => ⟨Set.mem_univ _, ⟨p.2, hp.2, rfl⟩⟩
        invMapsTo := fun p hp => ⟨Set.mem_univ _, hmaps_inv hp.2⟩
        left_inv := fun p hp => Prod.ext rfl (hleft_inv p.2 hp.2)
        right_inv := fun p hp => Prod.ext rfl (hright_inv p.2 hp.2)
        contMDiffOn_toFun := contMDiffOn_N_fiber_hol Metric.isOpen_ball hg_cd
        contMDiffOn_invFun := contMDiffOn_N_fiber_hol hopen_im hcd_inv
        fixes_DN := fun y hy => Prod.ext rfl (by rw [hy.2]; exact hg0) }
    refine ⟨γ, ?_, ?_⟩
    · -- Prove `IsPostCompInfIso P_CP1 l γ (idInfIso_CP1 l) (idInfIso_CP1 l)`!
      intro U V h hcompat hV_sub hh x hx eX heX hxeX j hj
      let eN := cp1NChart (cp1PickChart x.1)
      have heN : eN ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ N_CP1 :=
        subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
          ⟨cp1PickChart x.1, by by_cases h : x.1 = OnePoint.infty <;> simp [cp1PickChart, h], rfl⟩
      have hyN : P_CP1.zeroSec x ∈ eN.source := ⟨mem_cp1PickChart_source x.1, Set.mem_univ _⟩
      have hxV : P_CP1.zeroSec x ∈ V ∩ P_CP1.divN.carrier := by
        rw [← hcompat.2.2]; exact ⟨x, hx, rfl⟩
      -- In chart `eN`, `eN ∘ γ.toFun ∘ eN.symm` is `y ↦ (y.1, y.2 + y.2^l)`, whose derivatives of
      -- order `< l` at `y₀ = (w₀, 0)` agree with `id`!
      have hγ_jet : ∀ i < l,
          iteratedFDeriv ℂ i (eN ∘ γ.toFun ∘ eN.symm) (eN (P_CP1.zeroSec x)) =
            iteratedFDeriv ℂ i (id : Model 1 → Model 1) (eN (P_CP1.zeroSec x)) := by
        have hfn : (eN ∘ γ.toFun ∘ eN.symm) = fun y : Model 1 => (y.1, y.2 + y.2 ^ l) := by
          funext y; apply Prod.ext
          · funext i; fin_cases i
            exact (cp1PickChart x.1).right_inv
              ((cp1PickChart_target x.1).symm ▸ Set.mem_univ _)
          · rfl
        have hcd_γ : ContDiffAt ℂ ∞ (fun y : Model 1 => (y.1, y.2 + y.2 ^ l))
            (eN (P_CP1.zeroSec x)) :=
          (contDiff_fst.prodMk (contDiff_snd.add (contDiff_snd.pow l))).contDiffAt
        intro i hi
        rw [hfn]
        refine (iteratedFDeriv_eq_of_sub_eq_zero hcd_γ contDiffAt_id (j := i)).mp ?_
        have hsub : (fun y : Model 1 => (y.1, y.2 + y.2 ^ l) - id y) =
            fun y : Model 1 => ((0 : Fin 1 → ℂ), y.2 ^ l) := by
          funext y; apply Prod.ext <;> simp
        rw [hsub]
        -- Shift origin from `y₀ = (w₀, 0)` to `0` (`y.2` doesn't depend on `w₀`!)!
        let y₀ : Model 1 := eN (P_CP1.zeroSec x)
        have hy₀2 : y₀.2 = 0 := rfl
        have hshift : (fun y : Model 1 => ((0 : Fin 1 → ℂ), y.2 ^ l)) =
            (fun z : Model 1 => ((0 : Fin 1 → ℂ), z.2 ^ l)) ∘ (fun y : Model 1 => y - y₀) := by
          funext y; simp [hy₀2]
        have hvan0 : ∀ m < l,
            iteratedFDeriv ℂ m (fun z : Model 1 => ((0 : Fin 1 → ℂ), z.2 ^ l)) 0 = 0 := by
          intro m hm
          have hreal0 :
              iteratedFDeriv ℝ m (fun z : Model 1 => ((0 : Fin 1 → ℂ), z.2 ^ l)) 0 = 0 := by
            let emb : ℂ →L[ℝ] Model 1 := ContinuousLinearMap.inr ℝ (Fin 1 → ℂ) ℂ
            have hemb : (fun z : Model 1 => ((0 : Fin 1 → ℂ), z.2 ^ l)) =
                emb ∘ fun z : Model 1 => (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ z) ^ l := by
              funext z; rfl
            rw [hemb, emb.iteratedFDeriv_comp_left
              (((ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ).contDiff.pow l).contDiffAt.of_le
                (natCast_le_infty m)) le_rfl,
              iteratedFDeriv_clm_pow_vanish (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ) l m hm]
            exact ContinuousMultilinearMap.ext fun v => by simp
          have hcd0 : ContDiffAt ℂ ∞ (fun z : Model 1 => ((0 : Fin 1 → ℂ), z.2 ^ l)) 0 :=
            (contDiff_const.prodMk (contDiff_snd.pow l)).contDiffAt
          refine ContinuousMultilinearMap.ext fun v => ?_
          have := congrFun (congrArg DFunLike.coe hreal0) v
          rwa [iteratedFDeriv_real_eq_complex hcd0 m] at this
        rw [hshift]
        exact iteratedFDeriv_comp_const_zero (contDiffAt_id.sub contDiffAt_const)
          (by simp only [id_eq, y₀, sub_self]
              exact (contDiff_const.prodMk (contDiff_snd.pow l)).contDiffAt)
          (by simp only [id_eq, y₀, sub_self]; exact hvan0) i hi
      -- Now transfer via `iteratedFDeriv_comp_congr_le` to `h ∘ idDiffeo_CP1.toFun` vs
      -- `h ∘ γ.toFun ∘ idDiffeo_CP1.toFun`!
      have hh_cd : ContDiffAt ℂ ∞ (h ∘ eN.symm) (eN (P_CP1.zeroSec x)) :=
        contDiffAt_holNearD_chart hh heN hxV hyN
      have htr_id : ContDiffAt ℂ ∞ (eN ∘ idDiffeo_CP1.toFun ∘ eX.symm) (eX x) :=
        contDiffAt_hol_map_chart idDiffeo_CP1.isOpen_source idDiffeo_CP1_hol.1 heX heN
          (idDiffeo_CP1.divX_subset hx.2) hxeX (by rw [idDiffeo_CP1.fixes_D x hx.2]; exact hyN)
      have hγ_cd : ContDiffAt ℂ ∞ (eN ∘ γ.toFun ∘ eN.symm) (eN (P_CP1.zeroSec x)) :=
        contDiffAt_hol_map_chart γ.isOpen_source γ.contMDiffOn_toFun heN heN
          (γ.divN_subset_source hxV.2) hyN (by rw [γ.fixes_DN _ hxV.2]; exact hyN)
      have hval_id : (eN ∘ idDiffeo_CP1.toFun ∘ eX.symm) (eX x) = eN (P_CP1.zeroSec x) := by
        simp only [Function.comp_def, eX.left_inv hxeX, idDiffeo_CP1.fixes_D x hx.2]
      have hval_γ : (eN ∘ γ.toFun ∘ eN.symm) (eN (P_CP1.zeroSec x)) = eN (P_CP1.zeroSec x) := by
        simp only [Function.comp_def, eN.left_inv hyN, γ.fixes_DN _ hxV.2]
      have hh_cd_γ : ContDiffAt ℂ ∞ (h ∘ eN.symm)
          ((eN ∘ γ.toFun ∘ eN.symm) (eN (P_CP1.zeroSec x))) := by
        rw [hval_γ]; exact hh_cd
      have hh_cd_id : ContDiffAt ℂ ∞ (h ∘ eN.symm)
          ((eN ∘ idDiffeo_CP1.toFun ∘ eX.symm) (eX x)) := by
        rw [hval_id]; exact hh_cd
      have hcomp_cd : ContDiffAt ℂ ∞ ((h ∘ eN.symm) ∘ (eN ∘ γ.toFun ∘ eN.symm))
          ((eN ∘ idDiffeo_CP1.toFun ∘ eX.symm) (eX x)) := by
        rw [hval_id]; exact hh_cd_γ.comp _ hγ_cd
      have hstep1 : ∀ i ≤ j,
          iteratedFDeriv ℂ i ((h ∘ eN.symm) ∘ (eN ∘ γ.toFun ∘ eN.symm)) (eN (P_CP1.zeroSec x)) =
            iteratedFDeriv ℂ i ((h ∘ eN.symm) ∘ id) (eN (P_CP1.zeroSec x)) := fun i hi =>
        iteratedFDeriv_comp_congr_le hγ_cd contDiffAt_id hh_cd_γ hh_cd
          (fun m hm => hγ_jet m (lt_of_le_of_lt hm (lt_of_le_of_lt hi hj)))
          (fun _ _ => by rw [hval_γ]; rfl) i le_rfl
      have hstep2 : iteratedFDeriv ℂ j
          (((h ∘ eN.symm) ∘ (eN ∘ γ.toFun ∘ eN.symm)) ∘ (eN ∘ idDiffeo_CP1.toFun ∘ eX.symm))
            (eX x) =
          iteratedFDeriv ℂ j ((h ∘ eN.symm) ∘ (eN ∘ idDiffeo_CP1.toFun ∘ eX.symm)) (eX x) :=
        iteratedFDeriv_comp_congr_le htr_id htr_id hcomp_cd hh_cd_id
          (fun _ _ => rfl) (fun m hm => by rw [hval_id]; exact hstep1 m hm) j le_rfl
      have hev1 : ((h ∘ idDiffeo_CP1.toFun) ∘ eX.symm) =ᶠ[𝓝 (eX x)]
          ((h ∘ eN.symm) ∘ (eN ∘ idDiffeo_CP1.toFun ∘ eX.symm)) := by
        have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹'
            (idDiffeo_CP1.source ∩ idDiffeo_CP1.toFun ⁻¹' eN.source)) :=
          eX.continuousOn_symm.isOpen_inter_preimage eX.open_target
            (idDiffeo_CP1_hol.1.continuousOn.isOpen_inter_preimage idDiffeo_CP1.isOpen_source
              eN.open_source)
        have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹'
            (idDiffeo_CP1.source ∩ idDiffeo_CP1.toFun ⁻¹' eN.source) :=
          ⟨eX.map_source hxeX, by
            simp only [Set.mem_preimage, eX.left_inv hxeX]
            exact ⟨idDiffeo_CP1.divX_subset hx.2, by
              change idDiffeo_CP1.toFun x ∈ eN.source
              rw [idDiffeo_CP1.fixes_D x hx.2]; exact hyN⟩⟩
        filter_upwards [hopen.mem_nhds hmem] with y hy
        simp only [Function.comp_def, eN.left_inv hy.2.2]
      have hev2 : (((h ∘ γ.toFun) ∘ idDiffeo_CP1.toFun) ∘ eX.symm) =ᶠ[𝓝 (eX x)]
          (((h ∘ eN.symm) ∘ (eN ∘ γ.toFun ∘ eN.symm)) ∘ (eN ∘ idDiffeo_CP1.toFun ∘ eX.symm)) := by
        let W : Set X_CP1 := idDiffeo_CP1.source ∩ idDiffeo_CP1.toFun ⁻¹'
          ((eN.source ∩ γ.source) ∩ (γ.source ∩ γ.toFun ⁻¹' eN.source))
        have hW_open : IsOpen W :=
          idDiffeo_CP1_hol.1.continuousOn.isOpen_inter_preimage idDiffeo_CP1.isOpen_source
            ((eN.open_source.inter γ.isOpen_source).inter
              (γ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage γ.isOpen_source
                eN.open_source))
        have hopen : IsOpen (eX.target ∩ eX.symm ⁻¹' W) :=
          eX.continuousOn_symm.isOpen_inter_preimage eX.open_target hW_open
        have hmem : eX x ∈ eX.target ∩ eX.symm ⁻¹' W :=
          ⟨eX.map_source hxeX, by
            simp only [Set.mem_preimage, eX.left_inv hxeX, W]
            exact ⟨idDiffeo_CP1.divX_subset hx.2,
              ⟨⟨by rw [idDiffeo_CP1.fixes_D x hx.2]; exact hyN,
                by rw [idDiffeo_CP1.fixes_D x hx.2]; exact γ.divN_subset_source hxV.2⟩,
               ⟨by rw [idDiffeo_CP1.fixes_D x hx.2]; exact γ.divN_subset_source hxV.2,
                by change γ.toFun (idDiffeo_CP1.toFun x) ∈ eN.source
                   rw [idDiffeo_CP1.fixes_D x hx.2, γ.fixes_DN _ hxV.2]; exact hyN⟩⟩⟩⟩
        filter_upwards [hopen.mem_nhds hmem] with y hy
        have h1 : eN.symm (eN (idDiffeo_CP1.toFun (eX.symm y))) =
            idDiffeo_CP1.toFun (eX.symm y) :=
          eN.left_inv hy.2.2.1.1
        have h2 : eN.symm (eN (γ.toFun (idDiffeo_CP1.toFun (eX.symm y)))) =
            γ.toFun (idDiffeo_CP1.toFun (eX.symm y)) :=
          eN.left_inv hy.2.2.2.2
        dsimp only [Function.comp_def]
        rw [h1, h2]
      have hs1 : ContDiffAt ℂ ∞ ((h ∘ idDiffeo_CP1.toFun) ∘ eX.symm) (eX x) :=
        (hh_cd_id.comp (eX x) htr_id).congr_of_eventuallyEq hev1
      have hs2 : ContDiffAt ℂ ∞ (((h ∘ γ.toFun) ∘ idDiffeo_CP1.toFun) ∘ eX.symm) (eX x) :=
        (hcomp_cd.comp (eX x) htr_id).congr_of_eventuallyEq hev2
      refine (iteratedFDeriv_eq_of_sub_eq_zero hs1 hs2 (j := j)).mpr ?_
      rw [(hev1.iteratedFDeriv ℂ j).eq_of_nhds, (hev2.iteratedFDeriv ℂ j).eq_of_nhds]
      exact hstep2.symm
    · -- Prove `iteratedFDeriv ℝ l (cp1NChart cp1Chart0 ∘ γ.toFun ∘ (cp1NChart cp1Chart0).symm) 0 ≠
      -- iteratedFDeriv ℝ l id 0`!
      intro heq
      have hfn : (cp1NChart cp1Chart0 ∘ γ.toFun ∘ (cp1NChart cp1Chart0).symm) =
          fun y : Model 1 => (y.1, y.2 + y.2 ^ l) := by
        funext y; apply Prod.ext
        · funext i; fin_cases i; rfl
        · rfl
      rw [hfn] at heq
      have hcd_γ : ContDiffAt ℝ ∞ (fun y : Model 1 => (y.1, y.2 + y.2 ^ l)) 0 :=
        (contDiff_fst.prodMk (contDiff_snd.add (contDiff_snd.pow l))).contDiffAt
      have hsub_zero := (iteratedFDeriv_eq_of_sub_eq_zero hcd_γ contDiffAt_id (j := l)).mpr heq
      have hsub : (fun y : Model 1 => (y.1, y.2 + y.2 ^ l) - id y) =
          (ContinuousLinearMap.inr ℝ (Fin 1 → ℂ) ℂ) ∘
            fun y : Model 1 => (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ y) ^ l := by
        funext y; apply Prod.ext <;> simp
      rw [hsub, (ContinuousLinearMap.inr ℝ (Fin 1 → ℂ) ℂ).iteratedFDeriv_comp_left
        (((ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ).contDiff.pow l).contDiffAt.of_le
          (natCast_le_infty l)) le_rfl] at hsub_zero
      have hval := congrArg Prod.snd
        (congrFun (congrArg DFunLike.coe hsub_zero) (fun _ : Fin l => ((0, 1) : Model 1)))
      simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def,
        ContinuousLinearMap.inr_apply, zero_apply, Prod.snd_zero] at hval
      rw [iteratedFDeriv_clm_pow_eq (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ) l] at hval
      change (l.factorial : ℂ) * ∏ _ : Fin l, (1 : ℂ) = 0 at hval
      simp only [Finset.prod_const_one, mul_one, Nat.cast_eq_zero] at hval
      exact Nat.factorial_ne_zero l hval

/-- Part 2(a) on `(X_CP1, D, N_CP1)`: for every `l ≥ 1`, `idDiffeo_CP1` and `γ_l ∘ idDiffeo_CP1`
both induce `idInfIso_CP1 l`, yet have DIFFERENT real `l`-jets along `D`! -/
private lemma part2a_CP1 (l : ℕ) (hl : 1 ≤ l) :
    ∃ (ψ : InfNbhdIso P_CP1 l) (F₁ F₂ : TubularDiffeo P_CP1),
      InducesInfIso P_CP1 l F₁ ψ ∧ InducesInfIso P_CP1 l F₂ ψ ∧
      ¬ SameSmoothJetAlongD P_CP1 l F₁ F₂ := by
  obtain ⟨γ, hγ_post, hγ_neq⟩ := exists_gamma_l l hl
  let ψ := idInfIso_CP1 l
  let F₁ := idDiffeo_CP1
  let F₂ := compTubularDiffeo P_CP1 γ idDiffeo_CP1
  refine ⟨ψ, F₁, F₂, ?_, ?_, ?_⟩
  · exact ⟨idDiffeo_CP1_hol.1, idDiffeo_CP1_hol.2, fun _ _ _ _ _ _ _ _ => eqModOrder_refl _⟩
  · refine ⟨γ.contMDiffOn_toFun.comp (idDiffeo_CP1_hol.1.mono Set.inter_subset_left)
        (fun _ h => h.2),
      idDiffeo_CP1_hol.2.comp (γ.contMDiffOn_invFun.mono Set.inter_subset_left) (fun _ h => h.2.1),
      fun U V h hcompat _ hV_sub _ hh => ?_⟩
    exact hγ_post U V h hcompat (hV_sub.trans Set.inter_subset_left) hh
  · intro hsame
    let x₀ : X_CP1 := (((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ))
    have hx₀ : x₀ ∈ P_CP1.divX.carrier := ⟨Set.mem_univ _, rfl⟩
    let eX₀ := cp1ProdChart cp1Chart0 cp1Chart0
    let eN₀ := cp1NChart cp1Chart0
    have heX₀ : eX₀ ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ X_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1Chart0, Set.mem_insert _ _, cp1Chart0, Set.mem_insert _ _, rfl⟩
    have heN₀ : eN₀ ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ N_CP1 :=
      subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
        ⟨cp1Chart0, Set.mem_insert _ _, rfl⟩
    have hx₀X : x₀ ∈ eX₀.source := ⟨OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 0⟩
    have hy₀N : P_CP1.zeroSec x₀ ∈ eN₀.source := ⟨OnePoint.coe_ne_infty 0, Set.mem_univ 0⟩
    have hjet := hsame x₀ hx₀ eX₀ heX₀ hx₀X eN₀ heN₀ hy₀N l le_rfl
    have heX₀_x₀ : eX₀ x₀ = (0 : Model 1) := by
      apply Prod.ext
      · funext i; fin_cases i; rfl
      · rfl
    have hF1_eq : (eN₀ ∘ F₁.toFun ∘ eX₀.symm) = (id : Model 1 → Model 1) := by
      funext y; apply Prod.ext
      · funext i; fin_cases i; rfl
      · rfl
    have hF2_eq : (eN₀ ∘ F₂.toFun ∘ eX₀.symm) = (eN₀ ∘ γ.toFun ∘ eN₀.symm) := by
      funext y; rfl
    rw [heX₀_x₀, hF1_eq, hF2_eq] at hjet
    exact hγ_neq hjet.symm

/-- Part 2(b) on `(X_CP1, D, N_CP1)`: for every `l ≥ 1`, there is NO natural (equivariant)
assignment `s : InfNbhdIso P_CP1 l → TubularDiffeo P_CP1` with respect to post-composition by
`TubularBiholoAuto P_CP1`! -/
private lemma part2b_CP1 (l : ℕ) (hl : 1 ≤ l) :
    ¬ ∃ s : InfNbhdIso P_CP1 l → TubularDiffeo P_CP1,
      ∀ (γ : TubularBiholoAuto P_CP1) (ψ ψ' : InfNbhdIso P_CP1 l) (F' : TubularDiffeo P_CP1),
        IsPostCompInfIso P_CP1 l γ ψ ψ' →
        IsPostCompDiffeo P_CP1 γ (s ψ) F' →
        SameSmoothJetAlongD P_CP1 l (s ψ') F' := by
  rintro ⟨s, hs⟩
  obtain ⟨γ, hγ_post, hγ_neq⟩ := exists_gamma_l l hl
  let ψ := idInfIso_CP1 l
  let F := s ψ
  let F' := compTubularDiffeo P_CP1 γ F
  have hpost_dif : IsPostCompDiffeo P_CP1 γ F F' :=
    ⟨F'.source, fun _ h => ⟨h.1, h⟩, F'.isOpen_source, F'.divX_subset, fun _ h => h.2,
      fun _ _ => rfl⟩
  have hsame : SameSmoothJetAlongD P_CP1 l F F' := hs γ ψ ψ F' hγ_post hpost_dif
  let x₀ : X_CP1 := (((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ))
  have hx₀ : x₀ ∈ P_CP1.divX.carrier := ⟨Set.mem_univ _, rfl⟩
  let eX₀ := cp1ProdChart cp1Chart0 cp1Chart0
  let eN₀ := cp1NChart cp1Chart0
  have heX₀ : eX₀ ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ X_CP1 :=
    subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
      ⟨cp1Chart0, Set.mem_insert _ _, cp1Chart0, Set.mem_insert _ _, rfl⟩
  have heN₀ : eN₀ ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ N_CP1 :=
    subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
      ⟨cp1Chart0, Set.mem_insert _ _, rfl⟩
  have hx₀X : x₀ ∈ eX₀.source := ⟨OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 0⟩
  have hy₀N : P_CP1.zeroSec x₀ ∈ eN₀.source := ⟨OnePoint.coe_ne_infty 0, Set.mem_univ 0⟩
  have heX₀_x₀ : eX₀ x₀ = (0 : Model 1) := by
    apply Prod.ext
    · funext i; fin_cases i; rfl
    · rfl
  have heN₀_y₀ : eN₀ (P_CP1.zeroSec x₀) = (0 : Model 1) := by
    apply Prod.ext
    · funext i; fin_cases i; rfl
    · rfl
  let f : Model 1 → Model 1 := eN₀ ∘ F.toFun ∘ eX₀.symm
  let f' : Model 1 → Model 1 := eN₀ ∘ F'.toFun ∘ eX₀.symm
  let g : Model 1 → Model 1 := eX₀ ∘ F.invFun ∘ eN₀.symm
  have hf_cd : ContDiffAt ℝ ∞ f 0 := by
    rw [← heX₀_x₀]
    exact contDiffAt_real_map_chart F.isOpen_source F.contMDiffOn_toFun heX₀ heN₀
      (F.divX_subset hx₀) hx₀X (by rw [F.fixes_D x₀ hx₀]; exact hy₀N)
  have hf'_cd : ContDiffAt ℝ ∞ f' 0 := by
    rw [← heX₀_x₀]
    exact contDiffAt_real_map_chart F'.isOpen_source F'.contMDiffOn_toFun heX₀ heN₀
      (F'.divX_subset hx₀) hx₀X (by rw [F'.fixes_D x₀ hx₀]; exact hy₀N)
  have hFinv_y₀ : F.invFun (P_CP1.zeroSec x₀) = x₀ := by
    rw [← F.fixes_D x₀ hx₀, F.left_inv x₀ (F.divX_subset hx₀)]
  have hg_cd : ContDiffAt ℝ ∞ g 0 := by
    rw [← heN₀_y₀]
    exact contDiffAt_real_map_chart F.isOpen_target F.contMDiffOn_invFun heN₀ heX₀
      (F.divN_subset (P_CP1.zeroSec_mapsTo hx₀)) hy₀N (by rw [hFinv_y₀]; exact hx₀X)
  have hg0 : g 0 = 0 := by
    simp [g, ← heN₀_y₀, eN₀.left_inv hy₀N, hFinv_y₀, heX₀_x₀]
  have hfg : f ∘ g =ᶠ[𝓝 (0 : Model 1)] id := by
    let V0 := F.target ∩ F.invFun ⁻¹' eX₀.source
    have hV0_open : IsOpen V0 :=
      F.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage F.isOpen_target eX₀.open_source
    have hopen : IsOpen (eN₀.target ∩ eN₀.symm ⁻¹' V0) :=
      eN₀.continuousOn_symm.isOpen_inter_preimage eN₀.open_target hV0_open
    have hmem : (0 : Model 1) ∈ eN₀.target ∩ eN₀.symm ⁻¹' V0 := by
      rw [← heN₀_y₀]
      refine ⟨eN₀.map_source hy₀N, ?_⟩
      simp only [Set.mem_preimage, eN₀.left_inv hy₀N, V0]
      exact ⟨F.divN_subset (P_CP1.zeroSec_mapsTo hx₀), by
        change F.invFun (P_CP1.zeroSec x₀) ∈ eX₀.source; rw [hFinv_y₀]; exact hx₀X⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    simp only [f, g, Function.comp_def, eX₀.left_inv hy.2.2, F.right_inv _ hy.2.1,
      eN₀.right_inv hy.1, id]
  have hf'g : f' ∘ g =ᶠ[𝓝 (0 : Model 1)] (eN₀ ∘ γ.toFun ∘ eN₀.symm) := by
    let V0 := F.target ∩ F.invFun ⁻¹' eX₀.source
    have hV0_open : IsOpen V0 :=
      F.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage F.isOpen_target eX₀.open_source
    have hopen : IsOpen (eN₀.target ∩ eN₀.symm ⁻¹' V0) :=
      eN₀.continuousOn_symm.isOpen_inter_preimage eN₀.open_target hV0_open
    have hmem : (0 : Model 1) ∈ eN₀.target ∩ eN₀.symm ⁻¹' V0 := by
      rw [← heN₀_y₀]
      refine ⟨eN₀.map_source hy₀N, ?_⟩
      simp only [Set.mem_preimage, eN₀.left_inv hy₀N, V0]
      exact ⟨F.divN_subset (P_CP1.zeroSec_mapsTo hx₀), by
        change F.invFun (P_CP1.zeroSec x₀) ∈ eX₀.source; rw [hFinv_y₀]; exact hx₀X⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    simp only [f', g, F', compTubularDiffeo, Function.comp_def, eX₀.left_inv hy.2.2,
      F.right_inv _ hy.2.1]
  have hcomp_eq : iteratedFDeriv ℝ l (f ∘ g) 0 = iteratedFDeriv ℝ l (f' ∘ g) 0 :=
    iteratedFDeriv_comp_congr_le hg_cd hg_cd (by rw [hg0]; exact hf_cd) (by rw [hg0]; exact hf'_cd)
      (fun _ _ => rfl)
      (fun j hj => by
        rw [hg0, ← heX₀_x₀]
        exact hsame x₀ hx₀ eX₀ heX₀ hx₀X eN₀ heN₀ hy₀N j hj) l le_rfl
  rw [(hfg.iteratedFDeriv ℝ l).eq_of_nhds, (hf'g.iteratedFDeriv ℝ l).eq_of_nhds] at hcomp_eq
  exact hγ_neq hcomp_eq.symm

/-- Part 3 on `(X_CP1, D, N_CP1)`: for every `k ≥ 1`, construct a global `C^∞` `TubularDiffeo P_CP1`
whose `k`-jet along `D` fails `ℂ`-multilinearity (`G_k(w, z) = (w, z + (1/2) * (star z)^k)`), so it
cannot be realized by ANY `ψ : InfNbhdIso P_CP1 (k + 1)`! -/
private lemma part3_CP1 (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : TubularDiffeo P_CP1, ∀ ψ : InfNbhdIso P_CP1 (k + 1), ¬ RealizesInfIso P_CP1 k G ψ := by
  let g : ℂ → ℂ := fun z => z + ((2 : ℂ)⁻¹) * (star z) ^ k
  have hg_cd_all : ContDiff ℝ ∞ g :=
    contDiff_id.add (contDiff_const.mul (Complex.conjCLE.contDiff.pow k))
  -- Build a `TubularDiffeo P_CP1` with `toFun (w, some z) = (w, g z)` on a small normal ball!
  have hG_exists : ∃ G : TubularDiffeo P_CP1,
      (cp1NChart cp1Chart0 ∘ G.toFun ∘ (cp1ProdChart cp1Chart0 cp1Chart0).symm) =
        fun y : Model 1 => (y.1, g y.2) := by
    let r : ℝ := 1 / (4 * (k : ℝ))
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_le1 : r ≤ 1 := by
      dsimp [r]; rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hcoeff_le : (1 / 2 : ℝ) * ((k : ℝ) * r ^ (k - 1)) ≤ 1 / 2 := by
      by_cases hk1 : k = 1
      · subst hk1; norm_num [r]
      · have hk2 : 2 ≤ k := by omega
        have hpow : r ^ (k - 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_le1 (by omega)
        have h1 : (k : ℝ) * r ^ (k - 1) ≤ 1 / 4 := by
          calc (k : ℝ) * r ^ (k - 1) ≤ (k : ℝ) * r ^ 1 :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = (k : ℝ) * (1 / (4 * (k : ℝ))) := by rw [pow_one]
            _ = 1 / 4 := by
                have hk0 : (k : ℝ) ≠ 0 := by positivity
                field_simp [hk0]
        linarith
    have hg_inj : InjOn g (Metric.ball 0 r) := by
      intro z₁ h1 z₂ h2 hgeq
      have hsub : z₁ - z₂ = -(((2 : ℂ)⁻¹) * ((star z₁) ^ k - (star z₂) ^ k)) := by
        have : z₁ + (2 : ℂ)⁻¹ * (star z₁) ^ k = z₂ + (2 : ℂ)⁻¹ * (star z₂) ^ k := hgeq
        linear_combination this
      have hs1 : star z₁ ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right] using h1
      have hs2 : star z₂ ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right] using h2
      have hnorm : ‖z₁ - z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
        calc ‖z₁ - z₂‖ = ‖(2 : ℂ)⁻¹‖ * ‖(star z₁) ^ k - (star z₂) ^ k‖ := by
              rw [hsub, norm_neg, norm_mul]
          _ = (1 / 2 : ℝ) * ‖(star z₁) ^ k - (star z₂) ^ k‖ := by norm_num
          _ ≤ (1 / 2 : ℝ) * ((k : ℝ) * r ^ (k - 1) * ‖star z₁ - star z₂‖) :=
              mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hr_pos hs1 hs2) (by norm_num)
          _ = ((1 / 2 : ℝ) * ((k : ℝ) * r ^ (k - 1))) * ‖z₁ - z₂‖ := by
              rw [← star_sub, norm_star]; ring
          _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ :=
              mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
      have h0 : ‖z₁ - z₂‖ = 0 := by linarith [norm_nonneg (z₁ - z₂)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hg_inv : ∀ z ∈ Metric.ball (0 : ℂ) r,
        ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt g (L : ℂ →L[ℝ] ℂ) z := by
      intro z hz
      let T : ℂ →L[ℝ] ℂ :=
        ((ContinuousLinearMap.mul ℂ ℂ ((2 : ℂ)⁻¹ * (k : ℂ) * (star z) ^ (k - 1))).restrictScalars
          ℝ).comp Complex.conjCLE.toContinuousLinearMap
      have hT_norm : ‖T‖ < 1 := by
        have hzn : ‖z‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
        refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound T (by norm_num : (0 : ℝ) ≤ 1 / 2)
          fun w => ?_) (by norm_num : (1 / 2 : ℝ) < 1)
        simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.mul_apply', ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
          norm_mul, norm_pow, norm_star, Complex.norm_conj, Complex.norm_natCast]
        have h2 : ‖(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) := by norm_num
        rw [h2]
        have hpow : ‖z‖ ^ (k - 1) ≤ r ^ (k - 1) := pow_le_pow_left₀ (norm_nonneg _) hzn (k - 1)
        calc (1 / 2 : ℝ) * (k : ℝ) * ‖z‖ ^ (k - 1) * ‖w‖
            ≤ ((1 / 2 : ℝ) * ((k : ℝ) * r ^ (k - 1))) * ‖w‖ := by
              rw [mul_assoc (1 / 2 : ℝ)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
                  (by norm_num)) (norm_nonneg _)
          _ ≤ (1 / 2 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
      let u : (ℂ →L[ℝ] ℂ)ˣ := Units.oneSub (-T) (by rw [norm_neg]; exact hT_norm)
      let L : ℂ ≃L[ℝ] ℂ :=
        ContinuousLinearEquiv.equivOfInverse u.val u.inv
          (fun w => congrArg (fun f : ℂ →L[ℝ] ℂ => f w) u.inv_mul)
          (fun w => congrArg (fun f : ℂ →L[ℝ] ℂ => f w) u.mul_inv)
      refine ⟨L, ?_⟩
      have hfd_pow : HasFDerivAt (fun w : ℂ => (star w) ^ k)
          (((ContinuousLinearMap.mul ℂ ℂ ((k : ℂ) * (star z) ^ (k - 1))).restrictScalars ℝ).comp
            Complex.conjCLE.toContinuousLinearMap) z := by
        have h1 : HasFDerivAt (fun w : ℂ => (star w) ^ k)
            (((ContinuousLinearMap.toSpanSingleton ℂ ((k : ℂ) * (star z) ^ (k - 1))).restrictScalars
              ℝ).comp Complex.conjCLE.toContinuousLinearMap) z :=
          ((hasDerivAt_pow k (star z)).hasFDerivAt.restrictScalars ℝ).comp z
            Complex.conjCLE.hasFDerivAt
        convert h1 using 1
        apply ContinuousLinearMap.ext; intro w; simp [mul_comm]
      have hfd_term : HasFDerivAt (fun w : ℂ => (2 : ℂ)⁻¹ * (star w) ^ k) T z := by
        have h1 : HasFDerivAt (fun w : ℂ => (2 : ℂ)⁻¹ * (star w) ^ k)
            (((ContinuousLinearMap.mul ℂ ℂ (2 : ℂ)⁻¹).restrictScalars ℝ).comp
              (((ContinuousLinearMap.mul ℂ ℂ ((k : ℂ) * (star z) ^ (k - 1))).restrictScalars
                ℝ).comp Complex.conjCLE.toContinuousLinearMap)) z :=
          ((ContinuousLinearMap.mul ℂ ℂ (2 : ℂ)⁻¹).restrictScalars ℝ).hasFDerivAt.comp z hfd_pow
        convert h1 using 1
        apply ContinuousLinearMap.ext; intro w; simp [T, mul_assoc]
      have hfd_g : HasFDerivAt g (ContinuousLinearMap.id ℝ ℂ + T) z :=
        (hasFDerivAt_id z).add hfd_term
      have hL_eq : (L : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ + T := by
        change (1 - -T : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ + T
        rw [sub_neg_eq_add]; rfl
      rw [hL_eq]
      exact hfd_g
    obtain ⟨hopen_im, g_inv, hmaps_inv, hleft_inv, hright_inv, hcd_inv⟩ :=
      open_diffeo_of_inj_inv_fderiv hr_pos hg_cd_all.contDiffOn hg_inj hg_inv
    have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr_pos
    have hg0 : g 0 = 0 := by simp [g, zero_pow (by omega : k ≠ 0)]
    have h0_im : (0 : ℂ) ∈ g '' Metric.ball 0 r := ⟨0, h0_ball, hg0⟩
    let B_X : Set (OnePoint ℂ) := cp1Chart0.source ∩ cp1Chart0 ⁻¹' Metric.ball 0 r
    have hBX_open : IsOpen B_X :=
      cp1Chart0.continuousOn.isOpen_inter_preimage cp1Chart0.open_source Metric.isOpen_ball
    let G : TubularDiffeo P_CP1 :=
      { source := Set.univ ×ˢ B_X
        target := Set.univ ×ˢ (g '' Metric.ball 0 r)
        isOpen_source := isOpen_univ.prod hBX_open
        isOpen_target := isOpen_univ.prod hopen_im
        divX_subset := fun x hx => ⟨Set.mem_univ _, by
          rw [hx.2]; exact ⟨OnePoint.coe_ne_infty 0, h0_ball⟩⟩
        divN_subset := fun y hy => ⟨Set.mem_univ _, by rw [hy.2]; exact h0_im⟩
        toFun := fun p => (p.1, g (cp1Chart0 p.2))
        invFun := fun p => (p.1, ((g_inv p.2 : ℂ) : OnePoint ℂ))
        mapsTo := fun p hp => ⟨Set.mem_univ _, ⟨cp1Chart0 p.2, hp.2.2, rfl⟩⟩
        invMapsTo := fun p hp => ⟨Set.mem_univ _,
          ⟨OnePoint.coe_ne_infty _, by
            change cp1Chart0 ((g_inv p.2 : ℂ) : OnePoint ℂ) ∈ Metric.ball 0 r
            rw [cp1Chart0_coe]; exact hmaps_inv hp.2⟩⟩
        left_inv := fun p hp => Prod.ext rfl (by
          rw [hleft_inv _ hp.2.2]; exact cp1Chart0.left_inv hp.2.1)
        right_inv := fun p hp => Prod.ext rfl (hright_inv _ hp.2)
        contMDiffOn_toFun := by
          have h1 : ContMDiffOn 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) ∞
              (fun p : N_CP1 => (p.1, g p.2)) (Set.univ ×ˢ Metric.ball 0 r) :=
            contMDiffOn_N_fiber_real Metric.isOpen_ball hg_cd_all.contDiffOn
          have h2 : ContMDiffOn 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) ∞
              idDiffeo_CP1.toFun (Set.univ ×ˢ B_X) :=
            idDiffeo_CP1.contMDiffOn_toFun.mono (fun p hp => ⟨Set.mem_univ _, hp.2.1⟩)
          have hcomp := h1.comp h2 (fun p hp => ⟨Set.mem_univ _, hp.2.2⟩)
          exact hcomp
        contMDiffOn_invFun := by
          have h1 := idDiffeo_CP1.contMDiffOn_invFun
          have h2 := contMDiffOn_N_fiber_real hopen_im hcd_inv
          exact h1.comp h2 (fun _ _ => Set.mem_univ _)
        fixes_D := fun x hx => Prod.ext rfl (by rw [hx.2]; exact hg0) }
    refine ⟨G, ?_⟩
    funext y; apply Prod.ext
    · funext i; fin_cases i; rfl
    · rfl
  obtain ⟨G, hG_eq⟩ := hG_exists
  refine ⟨G, fun ψ hreal => ?_⟩
  let x₀ : X_CP1 := (((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ))
  have hx₀ : x₀ ∈ P_CP1.divX.carrier := ⟨Set.mem_univ _, rfl⟩
  let eX₀ := cp1ProdChart cp1Chart0 cp1Chart0
  let eN₀ := cp1NChart cp1Chart0
  have heX₀ : eX₀ ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ X_CP1 :=
    subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
      ⟨cp1Chart0, Set.mem_insert _ _, cp1Chart0, Set.mem_insert _ _, rfl⟩
  have heN₀ : eN₀ ∈ maximalAtlas 𝓘(ℂ, Model 1) ∞ N_CP1 :=
    subset_maximalAtlas (I := 𝓘(ℂ, Model 1)) (n := ∞)
      ⟨cp1Chart0, Set.mem_insert _ _, rfl⟩
  have hx₀X : x₀ ∈ eX₀.source := ⟨OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 0⟩
  have hy₀N : P_CP1.zeroSec x₀ ∈ eN₀.source := ⟨OnePoint.coe_ne_infty 0, Set.mem_univ 0⟩
  have heX₀_x₀ : eX₀ x₀ = (0 : Model 1) := by
    apply Prod.ext
    · funext i; fin_cases i; rfl
    · rfl
  obtain ⟨Ux, Vx, H, hcompat, hxUx, _, hH_hol, hH_fix, _, hH_jet⟩ := hreal x₀ hx₀
  have hjet := hH_jet eX₀ heX₀ hx₀X eN₀ heN₀ hy₀N k le_rfl
  rw [heX₀_x₀, hG_eq] at hjet
  have hH_cd : ContDiffAt ℂ ∞ (eN₀ ∘ H ∘ eX₀.symm) 0 := by
    rw [← heX₀_x₀]
    exact contDiffAt_hol_map_chart hcompat.1 hH_hol heX₀ heN₀ hxUx hx₀X
      (by rw [hH_fix x₀ ⟨hxUx, hx₀⟩]; exact hy₀N)
  -- Since `H` is holomorphic, `iteratedFDeriv ℝ k (eN₀ ∘ H ∘ eX₀.symm) 0` is `ℂ`-multilinear!
  let i0 : Fin k := ⟨0, hk⟩
  let v₁ : Fin k → Model 1 := fun _ => (0, 1)
  let v₂ : Fin k → Model 1 := Function.update v₁ i0 (Complex.I • ((0, 1) : Model 1))
  have hC_lin : iteratedFDeriv ℝ k (fun y : Model 1 => (y.1, g y.2)) 0 v₂ =
      Complex.I • iteratedFDeriv ℝ k (fun y : Model 1 => (y.1, g y.2)) 0 v₁ := by
    rw [hjet, iteratedFDeriv_real_eq_complex hH_cd k, iteratedFDeriv_real_eq_complex hH_cd k]
    have hupd : Function.update v₁ i0 ((0, 1) : Model 1) = v₁ := Function.update_eq_self i0 v₁
    have hms :=
      (iteratedFDeriv ℂ k (eN₀ ∘ H ∘ eX₀.symm) 0).map_update_smul v₁ i0 Complex.I (0, 1)
    rwa [hupd] at hms
  have hC_snd := congrArg Prod.snd hC_lin
  -- Compute `(iteratedFDeriv ℝ k (y ↦ (y.1, g y.2)) 0 v).2 = iteratedFDeriv ℝ k (y ↦ g y.2) 0 v`!
  have hsnd_eq : ∀ v : Fin k → Model 1,
      (iteratedFDeriv ℝ k (fun y : Model 1 => (y.1, g y.2)) 0 v).2 =
        iteratedFDeriv ℝ k (fun y : Model 1 => g y.2) 0 v := by
    intro v
    have hcd_G : ContDiffAt ℝ ∞ (fun y : Model 1 => (y.1, g y.2)) 0 :=
      (contDiff_fst.prodMk (hg_cd_all.comp contDiff_snd)).contDiffAt
    have hcomp := (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ).iteratedFDeriv_comp_left
      (hcd_G.of_le (natCast_le_infty k)) (x := (0 : Model 1)) le_rfl
    have hv := congrFun (congrArg DFunLike.coe hcomp) v
    exact hv.symm
  rw [Prod.smul_snd, hsnd_eq v₂, hsnd_eq v₁] at hC_snd
  -- Split `g y.2 = y.2 + (2⁻¹) * (star y.2)^k`!
  let A : Model 1 →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ)
  have hsplit : (fun y : Model 1 => g y.2) =
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ : Model 1 → ℂ) +
      ((ContinuousLinearMap.mul ℂ ℂ (2 : ℂ)⁻¹).restrictScalars ℝ ∘ fun y => (A y) ^ k) := by
    funext y; simp [g, A]
  have hcd_term : ContDiffAt ℝ ∞
      ((ContinuousLinearMap.mul ℂ ℂ (2 : ℂ)⁻¹).restrictScalars ℝ ∘
        fun y : Model 1 => (A y) ^ k) 0 :=
    ((ContinuousLinearMap.mul ℂ ℂ (2 : ℂ)⁻¹).restrictScalars ℝ).contDiff.contDiffAt.comp 0
      (A.contDiff.pow k).contDiffAt
  have hcalc : ∀ v : Fin k → Model 1,
      iteratedFDeriv ℝ k (fun y : Model 1 => g y.2) 0 v =
        iteratedFDeriv ℝ k (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ : Model 1 → ℂ) 0 v +
          (2 : ℂ)⁻¹ * ((k.factorial : ℂ) * ∏ i : Fin k, A (v i)) := by
    intro v
    rw [hsplit, iteratedFDeriv_add_apply
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ).contDiff.contDiffAt.of_le (natCast_le_infty k))
      (hcd_term.of_le (natCast_le_infty k))]
    simp only [add_apply]
    congr 1
    rw [((ContinuousLinearMap.mul ℂ ℂ (2 : ℂ)⁻¹).restrictScalars ℝ).iteratedFDeriv_comp_left
      ((A.contDiff.pow k).contDiffAt.of_le (natCast_le_infty k)) le_rfl]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_def,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply']
    rw [iteratedFDeriv_clm_pow_eq A k v]
  rw [hcalc v₂, hcalc v₁] at hC_snd
  have hprod1 : (∏ i : Fin k, A (v₁ i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp [A, v₁]
  have hprod2 : (∏ i : Fin k, A (v₂ i)) = -Complex.I := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : (∏ i ∈ Finset.univ.erase i0, A (v₂ i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [A, v₂, v₁, Function.update_of_ne hne]
    rw [hrest, mul_one]
    simp [A, v₂, i0]
  rw [hprod1, hprod2] at hC_snd
  by_cases hk1 : k = 1
  · subst hk1
    have h1 : iteratedFDeriv ℝ 1
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ : Model 1 → ℂ) 0 v₁ = 1 := by
      rw [iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv]; rfl
    have h2 : iteratedFDeriv ℝ 1 (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ : Model 1 → ℂ) 0 v₂ =
        Complex.I := by
      rw [iteratedFDeriv_one_apply, ContinuousLinearMap.fderiv]
      simp [v₂, i0]
    rw [h1, h2] at hC_snd
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, smul_eq_mul] at hC_snd
    have hI : Complex.I = 0 := by linear_combination -hC_snd
    exact Complex.I_ne_zero hI
  · have hk2 : 2 ≤ k := by omega
    have hlin0 : iteratedFDeriv ℝ k
        (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ : Model 1 → ℂ) 0 = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      refine ContinuousMultilinearMap.ext fun v => ?_
      rw [iteratedFDeriv_succ_apply_right]
      have hfd_c : fderiv ℝ (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ : Model 1 → ℂ) =
          fun _ => ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ := by
        funext x; exact (ContinuousLinearMap.snd ℝ (Fin 1 → ℂ) ℂ).fderiv
      rw [hfd_c, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      rfl
    rw [hlin0] at hC_snd
    simp only [zero_apply, zero_add, mul_one, smul_eq_mul] at hC_snd
    have h0 : (k.factorial : ℂ) * Complex.I = 0 := by linear_combination -hC_snd
    rcases mul_eq_zero.mp h0 with hfac | hI
    · exact Nat.factorial_ne_zero k (Nat.cast_eq_zero.mp hfac)
    · exact Complex.I_ne_zero hI

/-- Complete proof of all three parts of the theorem. -/
private theorem solve_all :
    -- Part 1 (Sharp positive theorem at order `k` from `(k+1)`-st infinitesimal neighbourhood):
    (∀ (n : ℕ) (X N : Type) [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
        [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ∞ X]
        [TopologicalSpace N] [T2Space N]
        [ChartedSpace (Model n) N] [IsManifold 𝓘(ℂ, Model n) ∞ N]
        (P : NormalBundleDivisor n X N) (k : ℕ), 1 ≤ k →
        ∀ ψ : InfNbhdIso P (k + 1),
          (∃ F : TubularDiffeo P, RealizesInfIso P k F ψ) ∧
          (∀ F₁ F₂ : TubularDiffeo P,
            RealizesInfIso P k F₁ ψ → RealizesInfIso P k F₂ ψ →
            SameSmoothJetAlongD P k F₁ F₂) ∧
          (∀ (γ : TubularBiholoAuto P) (ψ' : InfNbhdIso P (k + 1)) (F F' : TubularDiffeo P),
            RealizesInfIso P k F ψ → IsPostCompInfIso P (k + 1) γ ψ ψ' →
            IsPostCompDiffeo P γ F F' → RealizesInfIso P k F' ψ') ∧
          (∀ (ψ₂ : InfNbhdIso P (k + 1)) (F₁ F₂ : TubularDiffeo P),
            RealizesInfIso P k F₁ ψ → RealizesInfIso P k F₂ ψ₂ →
            SameSmoothJetAlongD P k F₁ F₂ → InfNbhdIso.Equiv ψ ψ₂)) ∧
    -- Parts 2 & 3 (Explicit compact Kähler counterexample `X = ℂP¹ × ℂP¹`, `D = ℂP¹ × {0}`):
    (∃ (X N : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
        (_ : ChartedSpace (Model 1) X) (_ : IsManifold 𝓘(ℂ, Model 1) ∞ X)
        (_ : TopologicalSpace N) (_ : T2Space N)
        (_ : ChartedSpace (Model 1) N) (_ : IsManifold 𝓘(ℂ, Model 1) ∞ N)
        (_ : KahlerStructure 1 X) (P : NormalBundleDivisor 1 X N),
        P.divX.carrier.Nonempty ∧
        (∀ l : ℕ, 1 ≤ l →
          ∃ (ψ : InfNbhdIso P l) (F₁ F₂ : TubularDiffeo P),
            InducesInfIso P l F₁ ψ ∧ InducesInfIso P l F₂ ψ ∧
            ¬ SameSmoothJetAlongD P l F₁ F₂) ∧
        (∀ l : ℕ, 1 ≤ l →
          ¬ ∃ s : InfNbhdIso P l → TubularDiffeo P,
            ∀ (γ : TubularBiholoAuto P) (ψ ψ' : InfNbhdIso P l) (F' : TubularDiffeo P),
              IsPostCompInfIso P l γ ψ ψ' →
              IsPostCompDiffeo P γ (s ψ) F' →
              SameSmoothJetAlongD P l (s ψ') F') ∧
        (∀ k : ℕ, 1 ≤ k →
          ∃ G : TubularDiffeo P,
            ∀ ψ : InfNbhdIso P (k + 1), ¬ RealizesInfIso P k G ψ)) := by
  refine ⟨fun n X N _ _ _ _ _ _ _ _ _ P k hk ψ =>
    ⟨realizesInfIso_exists P hk ψ,
      fun _ _ h₁ h₂ => realizesInfIso_unique P k ψ h₁ h₂,
      fun _ _ _ _ h1 h2 h3 => realizesInfIso_postComp P k h1 h2 h3,
      fun _ _ _ h1 h2 h3 => realizesInfIso_injective P k h1 h2 h3⟩, ?_⟩
  exact ⟨X_CP1, N_CP1, inferInstance, inferInstance, inferInstance, instChartedX_CP1,
    instManifoldX_CP1, inferInstance, inferInstance, instChartedN_CP1, instManifoldN_CP1,
    K_CP1, P_CP1, ⟨(((0 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)), ⟨Set.mem_univ _, rfl⟩⟩,
    part2a_CP1, part2b_CP1, part3_CP1⟩

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_22651.main :=
  solve_all
