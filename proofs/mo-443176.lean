import OMAStatements.S_mo_443176

open OMA.S_mo_443176
open scoped ContDiff Laplacian
open Set Function MeasureTheory

namespace OMA.P_mo_443176

abbrev Eu (m : ℕ) : Type := EuclideanSpace ℝ (Fin (m + 1))

/-- The integral of a directional derivative of a compactly supported `C¹` function vanishes. -/
lemma integral_fderiv_apply_eq_zero {m : ℕ} (G : Eu m → ℝ) (hG : ContDiff ℝ 1 G)
    (hcs : HasCompactSupport G) (v : Eu m) : ∫ x, fderiv ℝ G x v = 0 := by
  have hcont : Continuous fun x => fderiv ℝ G x v :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Eu m => (1 : ℝ)) (g := G) (v := v) ?_ ?_ ?_ ?_ ?_
  · simpa using h
  · simp
  · simpa using hcont.integrable_of_hasCompactSupport (hcs.fderiv_apply ℝ v)
  · simpa using hG.continuous.integrable_of_hasCompactSupport hcs
  · intro x _
    exact differentiableAt_const _
  · intro x _
    exact hG.differentiable one_ne_zero x

/-- Exact compactly supported top forms integrate to zero. -/
lemma integral_extDeriv_eq_zero {m k : ℕ} (η : Eu m → (Eu m) [⋀^Fin k]→L[ℝ] ℝ)
    (hη : ContDiff ℝ 1 η) (hcs : HasCompactSupport η) (v : Fin (k + 1) → Eu m) :
    ∫ x, extDeriv η x v = 0 := by
  have hG : ∀ w : Fin k → Eu m, ContDiff ℝ 1 (fun y => η y w) := fun w =>
    (ContinuousAlternatingMap.apply ℝ (Eu m) ℝ w).contDiff.comp hη
  have hGcs : ∀ w : Fin k → Eu m, HasCompactSupport (fun y => η y w) := by
    intro w
    apply hcs.mono
    intro y hy
    contrapose hy
    simp only [mem_support, not_not] at hy ⊢
    rw [hy]
    rfl
  have hexp : ∀ x, extDeriv η x v =
      ∑ i, (-1) ^ i.val • fderiv ℝ (fun y => η y (i.removeNth v)) x (v i) := fun x =>
    extDeriv_apply (hη.differentiable one_ne_zero x) v
  simp_rw [hexp]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    have hF := integral_fderiv_apply_eq_zero _ (hG (i.removeNth v)) (hGcs (i.removeNth v)) (v i)
    rcases Nat.even_or_odd (i : ℕ) with he | ho
    · simp [he.neg_one_pow, hF]
    · simp [ho.neg_one_pow, integral_neg, hF]
  · intro i _
    have hcont : Continuous fun x => fderiv ℝ (fun y => η y (i.removeNth v)) x (v i) :=
      ((hG _).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hI : Integrable (fun x => fderiv ℝ (fun y => η y (i.removeNth v)) x (v i)) volume :=
      hcont.integrable_of_hasCompactSupport ((hGcs (i.removeNth v)).fderiv_apply ℝ (v i))
    rcases Nat.even_or_odd (i : ℕ) with he | ho
    · simpa [he.neg_one_pow] using hI
    · simpa [ho.neg_one_pow] using hI.neg

/-- A compactly supported harmonic function on Euclidean space vanishes. -/
lemma harmonic_cs_eq_zero {m : ℕ} (g : Eu m → ℝ)
    (hg : InnerProductSpace.HarmonicOnNhd g univ) (hcs : HasCompactSupport g) : g = 0 := by
  have hC2 : ContDiff ℝ 2 g := contDiffOn_univ.mp hg.contDiffOn
  have hΔ : ∀ x, Δ g x = 0 := fun x => (hg x (mem_univ x)).2.eq_of_nhds
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let D : Fin (m + 1) → Eu m → ℝ := fun i x => fderiv ℝ g x (b i)
  have hfd : ContDiff ℝ 1 (fderiv ℝ g) := hC2.fderiv_right (by norm_num)
  have hD : ∀ i, ContDiff ℝ 1 (D i) := fun i => hfd.clm_apply contDiff_const
  have hgd : Differentiable ℝ g := hC2.differentiable (by norm_num)
  have hDcs : ∀ i, HasCompactSupport (D i) := fun i => hcs.fderiv_apply ℝ (b i)
  have hlap : ∀ x, Δ g x = ∑ i, fderiv ℝ (D i) x (b i) := by
    intro x
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    simp only [iteratedFDeriv_two_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : fderiv ℝ (D i) x =
        (fderiv ℝ g x).comp (fderiv ℝ (fun _ => b i) x) + (fderiv ℝ (fderiv ℝ g) x).flip (b i) :=
      fderiv_clm_apply (hfd.differentiable one_ne_zero x) (differentiableAt_const _)
    rw [h1]
    simp
  have hibp : ∀ i, ∫ x, g x * fderiv ℝ (D i) x (b i) = - ∫ x, D i x * D i x := by
    intro i
    have hcont : Continuous fun x => fderiv ℝ (D i) x (b i) :=
      ((hD i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (((hD i).continuous.mul (hD i).continuous).integrable_of_hasCompactSupport
        ((hDcs i).mul_right))
      ((hC2.continuous.mul hcont).integrable_of_hasCompactSupport hcs.mul_right)
      ((hC2.continuous.mul (hD i).continuous).integrable_of_hasCompactSupport hcs.mul_right)
      (fun x _ => hgd x) (fun x _ => (hD i).differentiable one_ne_zero x)
  have hint : ∀ i, Integrable (fun x => g x * fderiv ℝ (D i) x (b i)) := by
    intro i
    have hcont : Continuous fun x => fderiv ℝ (D i) x (b i) :=
      ((hD i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hC2.continuous.mul hcont).integrable_of_hasCompactSupport hcs.mul_right
  have hsum : ∑ i, ∫ x, D i x * D i x = 0 := by
    have h2 : ∫ x, ∑ i, g x * fderiv ℝ (D i) x (b i) = 0 := by
      have : ∀ x, ∑ i, g x * fderiv ℝ (D i) x (b i) = g x * Δ g x := by
        intro x
        rw [hlap x, Finset.mul_sum]
      simp_rw [this, hΔ, mul_zero, integral_zero]
    rw [integral_finsetSum _ (fun i _ => hint i)] at h2
    simp_rw [hibp] at h2
    rw [Finset.sum_neg_distrib, neg_eq_zero] at h2
    exact h2
  have hzero : ∀ i, ∫ x, D i x * D i x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => integral_nonneg
      (fun x => mul_self_nonneg (D i x)))).mp hsum |> fun h i => h i (Finset.mem_univ i)
  have hDzero : ∀ i x, D i x = 0 := by
    intro i
    have hc : Continuous fun x => D i x * D i x := (hD i).continuous.mul (hD i).continuous
    have hae : (fun x => D i x * D i x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (D i x))
        (hc.integrable_of_hasCompactSupport (hDcs i).mul_right)).mp (hzero i)
    have heq := (hc.ae_eq_iff_eq volume continuous_const).mp hae
    intro x
    exact mul_self_eq_zero.mp (congrFun heq x)
  have hfd0 : ∀ x, fderiv ℝ g x = 0 := by
    intro x
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    simpa [D] using hDzero i x
  have hconst : ∀ x y, g x = g y := is_const_of_fderiv_eq_zero hgd hfd0
  obtain ⟨y, hy⟩ : ∃ y, y ∉ tsupport g := by
    by_contra hcon
    push Not at hcon
    exact hcs.isCompact.ne_univ (eq_univ_of_forall hcon)
  funext x
  rw [hconst x y]
  exact image_eq_zero_of_notMem_tsupport hy

/-- The determinant top form of the standard basis. -/
noncomputable def detForm (m : ℕ) : (Eu m) [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
  { (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.det with
    cont := by
      have : (fun v : Fin (m + 1) → Eu m =>
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.det v) =
          fun v => ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.toMatrix v).det := by
        funext v
        exact Module.Basis.det_apply _ _
      change Continuous (fun v : Fin (m + 1) → Eu m =>
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.det v)
      rw [this]
      apply Continuous.matrix_det
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [Module.Basis.toMatrix_apply]
      have hc := ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.coord i
        ).continuous_of_finiteDimensional
      exact hc.comp (continuous_apply j) }

lemma detForm_basis (m : ℕ) :
    detForm m (fun i => EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) = 1 := by
  change (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.det
    (fun i => EuclideanSpace.basisFun (Fin (m + 1)) ℝ i) = 1
  rw [← OrthonormalBasis.coe_toBasis]
  exact Module.Basis.det_self _

lemma extDeriv_hasCompactSupport {m k : ℕ} (η : Eu m → (Eu m) [⋀^Fin k]→L[ℝ] ℝ)
    (hcs : HasCompactSupport η) (v : Fin (k + 1) → Eu m) :
    HasCompactSupport (fun x => extDeriv η x v) := by
  apply hcs.mono'
  intro x hx
  by_contra hxs
  apply hx
  have h0 : fderiv ℝ η x = 0 := fderiv_of_notMem_tsupport ℝ hxs
  simp only [extDeriv, h0]
  rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  rfl

end OMA.P_mo_443176

open OMA.P_mo_443176 in
theorem OMA.solution : type_of% @OMA.S_mo_443176.main := by
  intro m
  let φ : ContDiffBump (0 : Eu m) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x => φ x • detForm m, ?_, ?_, ?_⟩
  · exact φ.contDiff.smul contDiff_const
  · exact φ.hasCompactSupport.smul_right
  · rintro ⟨h, η, hh, hη, hηcs, heq⟩
    let e : Fin (m + 1) → Eu m := fun i => EuclideanSpace.basisFun (Fin (m + 1)) ℝ i
    have hg_eq : (fun x => h x e) = fun x => φ x - extDeriv η x e := by
      funext x
      have := congrArg (fun F => F x e) heq
      simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul] at this
      rw [detForm_basis, mul_one] at this
      linarith
    have hg_cs : HasCompactSupport (fun x => h x e) := by
      rw [hg_eq]
      exact φ.hasCompactSupport.sub (extDeriv_hasCompactSupport η hηcs e)
    have hg0 := harmonic_cs_eq_zero _ (hh e) hg_cs
    have hφ : (fun x => φ x) = fun x => extDeriv η x e := by
      funext x
      have h1 : h x e = φ x - extDeriv η x e := congrFun hg_eq x
      have h2 : h x e = 0 := congrFun hg0 x
      linarith
    have hint := integral_extDeriv_eq_zero η hη hηcs e
    rw [← hφ] at hint
    exact (φ.integral_pos (μ := volume)).ne' hint
