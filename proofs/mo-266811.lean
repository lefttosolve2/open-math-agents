import OMAStatements.S_mo_266811

/- References:
Hans Hahn, Hahn–Banach theorem, 1927, https://doi.org/10.1515/crll.1927.157.214
Stefan Banach, Sur les fonctionnelles linéaires, 1929, https://doi.org/10.4064/sm-1-1-211-216
Shizuo Kakutani, Riesz–Markov–Kakutani representation theorem, 1941, https://doi.org/10.2307/1968778
-/

open Set MeasureTheory MvPolynomial OMA.S_mo_266811
open scoped CompactlySupported ENNReal

namespace QuarticMeasure

private theorem eval_scale (g : Quartic) (c : ℝ) (x : Fin 3 → ℝ) :
    eval (c • x) g.val = c ^ 4 * eval x g.val := by
  let f := g.val
  change eval (c • x) f = c ^ 4 * eval x f
  have hf : f.IsHomogeneous 4 := (mem_homogeneousSubmodule _ _).mp g.property
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, ← mul_assoc, mul_comm (f.coeff m), mul_assoc]
  congr 1
  have hsum : m.sum (fun _ e => e) = 4 := by
    simpa [Finsupp.weight_apply] using hf (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  exact congrArg (fun n : ℕ => c ^ n) hsum

private theorem fourth_le_sum (p : Fin 3 → ℝ) (i : Fin 3) :
    p i ^ 4 ≤ p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 := by
  have h0 : 0 ≤ p 0 ^ 4 := by positivity
  have h1 : 0 ≤ p 1 ^ 4 := by positivity
  have h2 : 0 ≤ p 2 ^ 4 := by positivity
  fin_cases i
  · change p 0 ^ 4 ≤ _
    linarith only [h1, h2]
  · change p 1 ^ 4 ≤ _
    linarith only [h0, h2]
  · change p 2 ^ 4 ≤ _
    linarith only [h0, h1]

private theorem nonneg_of_nonneg_on_quartic (g : Quartic)
    (hg : ∀ p : fermatQuartic, 0 ≤ eval p.val g.val) :
    ∀ p : Fin 3 → ℝ, 0 ≤ eval p g.val := by
  intro p
  by_cases hp : p = 0
  · subst p
    have hz := eval_scale g 0 (0 : Fin 3 → ℝ)
    simpa using hz.ge
  let q := p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4
  have hq : 0 < q := by
    by_contra! h
    apply hp
    funext i
    have hi : p i ^ 4 = 0 := le_antisymm ((fourth_le_sum p i).trans h) (by positivity)
    exact eq_zero_of_pow_eq_zero hi
  let r := Real.sqrt (Real.sqrt q)
  have hr : r ^ 4 = q := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hq.le]
  have hmem : r⁻¹ • p ∈ fermatQuartic := by
    change (r⁻¹ * p 0) ^ 4 + (r⁻¹ * p 1) ^ 4 + (r⁻¹ * p 2) ^ 4 = 1
    calc
      _ = r⁻¹ ^ 4 * q := by dsimp only [q]; ring
      _ = 1 := by rw [inv_pow, hr, inv_mul_cancel₀ hq.ne']
  have h := hg ⟨r⁻¹ • p, hmem⟩
  change 0 ≤ eval (r⁻¹ • p) g.val at h
  rw [eval_scale, inv_pow, hr] at h
  exact nonneg_of_mul_nonneg_right h (inv_pos.mpr hq)

private theorem quartic_closed : IsClosed fermatQuartic := by
  exact isClosed_eq
    ((((continuous_apply (0 : Fin 3)).pow 4).add ((continuous_apply 1).pow 4)).add
      ((continuous_apply 2).pow 4))
    continuous_const

private theorem quartic_compact : IsCompact fermatQuartic := by
  apply (isCompact_Icc (a := fun _ : Fin 3 => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    quartic_closed
  intro p hp
  change p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 = 1 at hp
  have hbound (i : Fin 3) : |p i| ≤ 1 := by
    have h : p i ^ 4 ≤ 1 := (fourth_le_sum p i).trans_eq hp
    by_contra! hi
    have hlt := pow_lt_pow_left₀ hi (by norm_num : 0 ≤ (1 : ℝ)) (by decide : (4 : ℕ) ≠ 0)
    rw [one_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ p i ^ 4)] at hlt
    exact (not_lt_of_ge h) hlt
  exact ⟨fun i => (abs_le.mp (hbound i)).1, fun i => (abs_le.mp (hbound i)).2⟩

private noncomputable def normalizer : Quartic :=
  ⟨X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4, by
    apply (mem_homogeneousSubmodule _ _).mpr
    exact ((isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) 4).add
      (isHomogeneous_X_pow 1 4)).add (isHomogeneous_X_pow 2 4)⟩

private noncomputable def restrictQuartic : Quartic →ₗ[ℝ] C(fermatQuartic, ℝ) where
  toFun g := ⟨fun p => eval p.val g.val, (MvPolynomial.continuous_eval g.val).comp continuous_subtype_val⟩
  map_add' g h := by
    ext p
    exact (eval p.val).map_add g.val h.val
  map_smul' c g := by
    ext p
    exact (aeval (R := ℝ) p.val).toLinearMap.map_smul c g.val

private theorem restrict_normalizer : restrictQuartic normalizer = 1 := by
  ext p
  change eval p.val (X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4) = 1
  simp only [map_add, map_pow, eval_X]
  exact p.property

private theorem le_norm_of_positive {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (U : Submodule ℝ C(K, ℝ)) (L : U →ₗ[ℝ] ℝ)
    (h1 : (1 : C(K, ℝ)) ∈ U) (hL1 : L ⟨1, h1⟩ = 1)
    (hpos : ∀ u : U, 0 ≤ u.val → 0 ≤ L u) (u : U) :
    L u ≤ ‖u.val‖ := by
  let unit : U := ⟨1, h1⟩
  have hpoint : 0 ≤ (‖u.val‖ • unit - u : U).val := by
    intro x
    change 0 ≤ ‖u.val‖ * 1 - u.val x
    rw [mul_one, sub_nonneg]
    calc
      u.val x ≤ |u.val x| := le_abs_self _
      _ = ‖u.val x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u.val‖ := u.val.norm_coe_le_norm x
  have h := hpos _ hpoint
  change 0 ≤ L (‖u.val‖ • unit - u) at h
  have hu : L unit = 1 := hL1
  rw [map_sub, map_smul, hu, smul_eq_mul, mul_one] at h
  exact sub_nonneg.mp h

private theorem bounded_nonneg {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (F : C(K, ℝ) →ₗ[ℝ] ℝ) (hFbound : ∀ f, F f ≤ ‖f‖) (hF1 : F 1 = 1)
    (f : C(K, ℝ)) (hf : 0 ≤ f) : 0 ≤ F f := by
  let v := ‖f‖ • (1 : C(K, ℝ)) - f
  have hv : ‖v‖ ≤ ‖f‖ := (ContinuousMap.norm_le v (norm_nonneg _)).2 fun x => by
    have hx : 0 ≤ f x := hf x
    have hx' : f x ≤ ‖f‖ := calc
      f x ≤ |f x| := le_abs_self _
      _ = ‖f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ := f.norm_coe_le_norm x
    change ‖‖f‖ * 1 - f x‖ ≤ ‖f‖
    rw [Real.norm_eq_abs, mul_one, abs_of_nonneg (sub_nonneg.mpr hx')]
    exact sub_le_self _ hx
  have he : F v = ‖f‖ - F f := by
    change F (‖f‖ • (1 : C(K, ℝ)) - f) = _
    rw [map_sub, map_smul, hF1, smul_eq_mul, mul_one]
  have h := (hFbound v).trans hv
  rw [he] at h
  linarith only [h]

private theorem bounded_monotone {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (F : C(K, ℝ) →ₗ[ℝ] ℝ) (hFbound : ∀ f, F f ≤ ‖f‖) (hF1 : F 1 = 1) :
    Monotone F := by
  intro f g hfg
  have h := bounded_nonneg F hFbound hF1 (g - f) (fun x => sub_nonneg.mpr (hfg x))
  rw [map_sub, sub_nonneg] at h
  exact h

private theorem extend_positive {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (U : Submodule ℝ C(K, ℝ)) (L : U →ₗ[ℝ] ℝ)
    (h1 : (1 : C(K, ℝ)) ∈ U) (hL1 : L ⟨1, h1⟩ = 1)
    (hpos : ∀ u : U, 0 ≤ u.val → 0 ≤ L u) :
    ∃ P : C(K, ℝ) →ₚ[ℝ] ℝ, ∀ u : U, P u.val = L u := by
  let partialL : C(K, ℝ) →ₗ.[ℝ] ℝ := ⟨U, L⟩
  have hscale (c : ℝ) (hc : 0 < c) (f : C(K, ℝ)) : ‖c • f‖ = c * ‖f‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  obtain ⟨F, hF, hFbound⟩ := exists_extension_of_le_sublinear partialL (fun f => ‖f‖)
    hscale (fun f g => norm_add_le f g) (le_norm_of_positive U L h1 hL1 hpos)
  have hF1 : F 1 = 1 := (hF ⟨1, h1⟩).trans hL1
  let P : C(K, ℝ) →ₚ[ℝ] ℝ :=
    { toLinearMap := F
      monotone' := bounded_monotone F hFbound hF1 }
  exact ⟨P, fun u => hF u⟩

private theorem probability_of_positive {K : Type*} [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (P : C(K, ℝ) →ₚ[ℝ] ℝ) (hP : P 1 = 1) :
    ∃ ν : Measure K, IsProbabilityMeasure ν ∧ ∀ f : C(K, ℝ), ∫ x, f x ∂ν = P f := by
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => P f.toContinuousMap
      map_add' := fun f g => P.map_add _ _
      map_smul' := fun c f => P.map_smul _ _
      monotone' := fun _ _ h => P.monotone h }
  let ν := RealRMK.rieszMeasure Λ
  have hν (f : C(K, ℝ)) : ∫ x, f x ∂ν = P f := by
    let fc : C_c(K, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
    exact RealRMK.integral_rieszMeasure Λ fc
  refine ⟨ν, ⟨?_⟩, hν⟩
  have hmass : ν.real univ = 1 := by
    simpa [integral_const, hP] using hν 1
  exact (ENNReal.toReal_eq_one_iff _).mp hmass

private theorem restrict_injective : Function.Injective restrictQuartic := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro g hg
  have h : restrictQuartic g = 0 := LinearMap.mem_ker.mp hg
  have he (p : fermatQuartic) : eval p.val g.val = 0 :=
    congrArg (fun f : C(fermatQuartic, ℝ) => f p) h
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply MvPolynomial.funext
  intro p
  have hg' := nonneg_of_nonneg_on_quartic g (fun q => (he q).ge) p
  have hneg := nonneg_of_nonneg_on_quartic (-g) (fun q => by
    change 0 ≤ eval q.val (-g.val)
    rw [map_neg, he q, neg_zero]) p
  change 0 ≤ eval p (-g.val) at hneg
  rw [map_neg, neg_nonneg] at hneg
  simpa using le_antisymm hneg hg'

end QuarticMeasure

open QuarticMeasure

theorem OMA.solution : type_of% @OMA.S_mo_266811.main := by
  intro T hpos hnorm
  let : CompactSpace fermatQuartic := isCompact_iff_compactSpace.mp quartic_compact
  let U := LinearMap.range restrictQuartic
  let e : Quartic ≃ₗ[ℝ] U := LinearEquiv.ofInjective restrictQuartic restrict_injective
  have he (g : Quartic) : (e g).val = restrictQuartic g := rfl
  let L : U →ₗ[ℝ] ℝ := T.comp e.symm.toLinearMap
  have hL (g : Quartic) : L (e g) = T g := by
    change T (e.symm (e g)) = T g
    rw [e.symm_apply_apply]
  have h1 : (1 : C(fermatQuartic, ℝ)) ∈ U := ⟨normalizer, restrict_normalizer⟩
  have hpoint : (⟨1, h1⟩ : U) = e normalizer := Subtype.ext restrict_normalizer.symm
  have hL1 : L ⟨1, h1⟩ = 1 := by
    rw [hpoint, hL]
    exact hnorm normalizer rfl
  have hLpos (u : U) (hu : 0 ≤ u.val) : 0 ≤ L u := by
    obtain ⟨g, rfl⟩ := e.surjective u
    rw [hL]
    by_cases hg : g = 0
    · simp [hg]
    · exact (hpos g hg (nonneg_of_nonneg_on_quartic g (fun p => hu p))).le
  obtain ⟨P, hP⟩ := extend_positive U L h1 hL1 hLpos
  have hP1 : P 1 = 1 := (hP ⟨1, h1⟩).trans hL1
  obtain ⟨ν, hνprob, hν⟩ := probability_of_positive P hP1
  let : IsProbabilityMeasure ν := hνprob
  let i : fermatQuartic → (Fin 3 → ℝ) := Subtype.val
  have hi : Measurable i := continuous_subtype_val.measurable
  refine ⟨ν.map i, Measure.isProbabilityMeasure_map hi.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply hi quartic_closed.measurableSet.compl]
    have hpre : i ⁻¹' fermatQuarticᶜ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p hp => hp p.property
    rw [hpre, measure_empty]
  · intro g
    rw [integral_map hi.aemeasurable (MvPolynomial.continuous_eval g.val).measurable.aestronglyMeasurable]
    change (∫ x, restrictQuartic g x ∂ν) = T g
    rw [hν, ← he, hP, hL]
