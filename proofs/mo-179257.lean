import OMAStatements.S_mo_179257

/-!
# Proof for MO 179257: Ultracoproducts of C(X)-algebras and fibres of C(X × Y)_ω over X^ω

Source: https://mathoverflow.net/questions/179257
-/

namespace MO179257Proof

noncomputable section

open Filter Topology OMA.S_mo_179257
open scoped BoundedContinuousFunction OnePoint

/-! ### Section 1: Null Ideal, Ultrapower Norm, and Character Properties -/

lemma mem_nullIdealGen_iff {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] (V : Ultrafilter I) (f : I →ᵇ C(X, ℂ)) :
    f ∈ nullIdealGen X I V ↔ Tendsto (fun i => ‖f i‖) (V : Filter I) (nhds 0) := by
  constructor
  · intro hf
    let J : Ideal (I →ᵇ C(X, ℂ)) :=
      { carrier := {g | Tendsto (fun i => ‖g i‖) (V : Filter I) (nhds 0)}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          refine squeeze_zero (fun _ => norm_nonneg _) (fun i => norm_add_le (a i) (b i)) ?_
          simpa using ha.add hb
        smul_mem' := fun c {a} ha => by
          refine squeeze_zero (g := fun i => ‖c‖ * ‖a i‖) (fun _ => norm_nonneg _) (fun i => ?_) ?_
          · exact (norm_mul_le (c i) (a i)).trans
              (mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm c i)
                (norm_nonneg _))
          · simpa using tendsto_const_nhds.mul ha }
    exact (Ideal.span_le.mpr (fun _ h => h) : nullIdealGen X I V ≤ J) hf
  · exact fun h => Ideal.subset_span h

lemma ultrapowerMkGen_eq_zero_iff {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] (V : Ultrafilter I) (f : I →ᵇ C(X, ℂ)) :
    ultrapowerMkGen X I V f = 0 ↔ Tendsto (fun i => ‖f i‖) (V : Filter I) (nhds 0) := by
  change Ideal.Quotient.mk (nullIdealGen X I V) f = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nullIdealGen_iff]

lemma exists_tendsto_of_bounded_real {I : Type*} (V : Ultrafilter I) (g : I → ℝ) (C : ℝ)
    (hC : ∀ i, g i ∈ Set.Icc (-C) C) :
    ∃ L ∈ Set.Icc (-C) C, Tendsto g (V : Filter I) (nhds L) := by
  have hmem : Set.Icc (-C) C ∈ (V.map g : Filter ℝ) := by
    rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' hC
  rcases isCompact_Icc.ultrafilter_le_nhds (V.map g) (Filter.le_principal_iff.mpr hmem) with
    ⟨L, hL, hle⟩
  exact ⟨L, hL, hle⟩

lemma exists_tendsto_of_bounded_complex {I : Type*} (V : Ultrafilter I) (g : I → ℂ) (C : ℝ)
    (hC : ∀ i, ‖g i‖ ≤ C) :
    ∃ z : ℂ, ‖z‖ ≤ C ∧ Tendsto g (V : Filter I) (nhds z) := by
  have hmem : Metric.closedBall (0 : ℂ) C ∈ (V.map g : Filter ℂ) := by
    rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' (fun i => by simpa [Metric.mem_closedBall] using hC i)
  rcases (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (V.map g)
      (Filter.le_principal_iff.mpr hmem) with ⟨z, hz, hle⟩
  exact ⟨z, by simpa [Metric.mem_closedBall] using hz, hle⟩

lemma exists_tendsto_norm_ultrapower {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] (V : Ultrafilter I) (f : I →ᵇ C(X, ℂ)) :
    ∃ L ∈ Set.Icc (0 : ℝ) ‖f‖, Tendsto (fun i => ‖f i‖) (V : Filter I) (nhds L) := by
  have hmem : Set.Icc (0 : ℝ) ‖f‖ ∈ (V.map (fun i => ‖f i‖) : Filter ℝ) := by
    rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' (fun i =>
      ⟨norm_nonneg _, BoundedContinuousFunction.norm_coe_le_norm f i⟩)
  rcases isCompact_Icc.ultrafilter_le_nhds (V.map (fun i => ‖f i‖))
      (Filter.le_principal_iff.mpr hmem) with ⟨L, hL, hle⟩
  exact ⟨L, hL, hle⟩

lemma ultrapowerNormGen_eq_lim {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] [DiscreteTopology I] (V : Ultrafilter I)
    (f : I →ᵇ C(X, ℂ)) {L : ℝ} (hL : Tendsto (fun i => ‖f i‖) (V : Filter I) (nhds L)) :
    ultrapowerNormGen (ultrapowerMkGen X I V f) = L := by
  have hL0 : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun _ => norm_nonneg _)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hA : {i : I | ‖f i‖ < L + ε} ∈ (V : Filter I) :=
      hL.eventually (gt_mem_nhds (by linarith))
    let g : I →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun i => if ‖f i‖ < L + ε then f i else 0)
      continuous_of_discreteTopology (L + ε)
      (fun i => by split_ifs with h <;> [exact h.le; exact by rw [norm_zero]; linarith])
    have hfg : ultrapowerMkGen X I V g = ultrapowerMkGen X I V f := by
      rw [← sub_eq_zero, ← map_sub, ultrapowerMkGen_eq_zero_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hA] with i hi
      simp [g, hi]
    have hle : ultrapowerNormGen (ultrapowerMkGen X I V f) ≤ ‖g‖ := by
      refine csInf_le ⟨0, ?_⟩ ⟨g, hfg, rfl⟩
      rintro r ⟨_, _, rfl⟩
      exact norm_nonneg _
    exact hle.trans ((BoundedContinuousFunction.norm_le (by linarith)).mpr fun i => by
      change ‖if ‖f i‖ < L + ε then f i else 0‖ ≤ L + ε
      split_ifs with h <;> [exact h.le; exact by rw [norm_zero]; linarith])
  · refine le_csInf ⟨‖f‖, f, rfl, rfl⟩ ?_
    rintro r ⟨g, hgf, rfl⟩
    have hdiff : Tendsto (fun i => ‖(f - g) i‖) (V : Filter I) (nhds 0) :=
      (ultrapowerMkGen_eq_zero_iff V (f - g)).mp (by rw [map_sub, hgf, sub_self])
    have hbound : ∀ i, ‖f i‖ ≤ ‖(f - g) i‖ + ‖g‖ := fun i =>
      calc ‖f i‖ = ‖(f - g) i + g i‖ := by simp
        _ ≤ ‖(f - g) i‖ + ‖g i‖ := norm_add_le _ _
        _ ≤ ‖(f - g) i‖ + ‖g‖ :=
            add_le_add le_rfl (BoundedContinuousFunction.norm_coe_le_norm g i)
    have hlim : Tendsto (fun i => ‖(f - g) i‖ + ‖g‖) (V : Filter I) (nhds (0 + ‖g‖)) :=
      hdiff.add tendsto_const_nhds
    simpa using le_of_tendsto_of_tendsto hL hlim (Eventually.of_forall hbound)

lemma ultrapowerMkGen_surjective {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] (V : Ultrafilter I) :
    Function.Surjective (ultrapowerMkGen X I V) :=
  Ideal.Quotient.mk_surjective

lemma ultrapowerNormGen_eq_zero_iff {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] [DiscreteTopology I] {V : Ultrafilter I}
    (q : UltrapowerCGen X I V) :
    ultrapowerNormGen q = 0 ↔ q = 0 := by
  rcases ultrapowerMkGen_surjective V q with ⟨f, rfl⟩
  rcases exists_tendsto_norm_ultrapower V f with ⟨L, _, hL⟩
  rw [ultrapowerNormGen_eq_lim V f hL, ultrapowerMkGen_eq_zero_iff]
  exact ⟨fun h => h ▸ hL, fun h => tendsto_nhds_unique hL h⟩

lemma ultrapowerNormGen_nonneg {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] {V : Ultrafilter I} (q : UltrapowerCGen X I V) :
    0 ≤ ultrapowerNormGen q := by
  rcases ultrapowerMkGen_surjective V q with ⟨f, rfl⟩
  exact le_csInf ⟨‖f‖, f, rfl, rfl⟩ (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

lemma ultrapowerNormGen_mk_le {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace I] (V : Ultrafilter I) (f : I →ᵇ C(X, ℂ)) :
    ultrapowerNormGen (ultrapowerMkGen X I V f) ≤ ‖f‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨f, rfl, rfl⟩

/-- Automatic continuity / contractivity of every `ℂ`-algebra character on `C(X)_ω`. -/
lemma chi_norm_le {X : Type*} [TopologicalSpace X] [CompactSpace X] {ω : Ultrafilter ℕ}
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (a : UltrapowerC X ω) :
    ‖χ a‖ ≤ ultrapowerNorm a := by
  by_contra hlt
  push Not at hlt
  set z : ℂ := χ a
  rcases ultrapowerMkGen_surjective ω a with ⟨f₀, rfl⟩
  have hne : {r : ℝ | ∃ f : ℕ →ᵇ C(X, ℂ),
      ultrapowerMk X ω f = ultrapowerMk X ω f₀ ∧ r = ‖f‖}.Nonempty :=
    ⟨‖f₀‖, f₀, rfl, rfl⟩
  rcases exists_lt_of_csInf_lt hne hlt with ⟨r, ⟨f, hf, rfl⟩, hr⟩
  have hpos : 0 < ‖z‖ - ‖f‖ := sub_pos.mpr hr
  have hinv_cont : ∀ n : ℕ, Continuous (fun x : X => (z - f n x)⁻¹) := by
    intro n
    refine (continuous_const.sub (f n).continuous).inv₀ fun x hx => ?_
    have h1 : ‖f n x‖ ≤ ‖f‖ :=
      (ContinuousMap.norm_coe_le_norm (f n) x).trans
        (BoundedContinuousFunction.norm_coe_le_norm f n)
    have h2 : z = f n x := sub_eq_zero.mp hx
    linarith [h2 ▸ h1]
  have hinv_bd : ∀ n : ℕ, ‖ContinuousMap.mk (fun x : X => (z - f n x)⁻¹) (hinv_cont n)‖ ≤
      (‖z‖ - ‖f‖)⁻¹ := by
    intro n
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    rw [ContinuousMap.coe_mk, norm_inv]
    have h1 : ‖f n x‖ ≤ ‖f‖ :=
      (ContinuousMap.norm_coe_le_norm (f n) x).trans
        (BoundedContinuousFunction.norm_coe_le_norm f n)
    have h2 : ‖z‖ - ‖f‖ ≤ ‖z - f n x‖ := by
      have := norm_sub_norm_le z (f n x)
      linarith
    exact inv_anti₀ hpos h2
  let g : ℕ →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => ⟨fun x => (z - f n x)⁻¹, hinv_cont n⟩)
    continuous_of_discreteTopology ((‖z‖ - ‖f‖)⁻¹) hinv_bd
  have hmul : (algebraMap ℂ (ℕ →ᵇ C(X, ℂ)) z - f) * g = 1 := by
    ext n x
    change (z - f n x) * (z - f n x)⁻¹ = 1
    apply mul_inv_cancel₀
    intro hx
    have h1 : ‖f n x‖ ≤ ‖f‖ :=
      (ContinuousMap.norm_coe_le_norm (f n) x).trans
        (BoundedContinuousFunction.norm_coe_le_norm f n)
    have h2 : z = f n x := sub_eq_zero.mp hx
    linarith [h2 ▸ h1]
  have hχ := congrArg (fun u => χ (ultrapowerMk X ω u)) hmul
  simp only [map_mul, map_sub, AlgHom.commutes, map_one, hf] at hχ
  change (z - χ (ultrapowerMk X ω f₀)) * χ (ultrapowerMk X ω g) = 1 at hχ
  have hzero : z - χ (ultrapowerMk X ω f₀) = 0 := sub_self z
  rw [hzero, zero_mul] at hχ
  exact zero_ne_one hχ

/-- Every character maps real-valued bounded sequences to real numbers. -/
lemma chi_im_eq_zero_of_real {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ω : Ultrafilter ℕ} (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (f : ℕ →ᵇ C(X, ℂ))
    (hreal : ∀ n x, (f n x).im = 0) :
    (χ (ultrapowerMk X ω f)).im = 0 := by
  set z := χ (ultrapowerMk X ω f)
  by_contra him
  have hbound : ∀ t : ℝ, (z.im + t) ^ 2 ≤ ‖f‖ ^ 2 + t ^ 2 := by
    intro t
    let ft : ℕ →ᵇ C(X, ℂ) := f + algebraMap ℂ (ℕ →ᵇ C(X, ℂ)) (Complex.I * (t : ℂ))
    have hft_le : ‖ft‖ ≤ Real.sqrt (‖f‖ ^ 2 + t ^ 2) := by
      refine (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).mpr fun n =>
        (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun x => ?_
      have hsq : ‖ft n x‖ ^ 2 ≤ ‖f‖ ^ 2 + t ^ 2 := by
        have hre : (ft n x).re = (f n x).re := by
          simp [ft, Algebra.algebraMap_eq_smul_one]
        have him' : (ft n x).im = t := by
          simp [ft, Algebra.algebraMap_eq_smul_one, hreal n x]
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him', ← sq, ← sq]
        have hfx : |(f n x).re| ≤ ‖f‖ :=
          (Complex.abs_re_le_norm (f n x)).trans
            ((ContinuousMap.norm_coe_le_norm (f n) x).trans
              (BoundedContinuousFunction.norm_coe_le_norm f n))
        have hfx_sq : (f n x).re ^ 2 ≤ ‖f‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hfx 2
        linarith
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hsq
    have hχt : χ (ultrapowerMk X ω ft) = z + Complex.I * (t : ℂ) := by
      simp [ft, z]
    have hnorm : ‖z + Complex.I * (t : ℂ)‖ ≤ Real.sqrt (‖f‖ ^ 2 + t ^ 2) := by
      rw [← hχt]
      exact (chi_norm_le χ _).trans ((ultrapowerNormGen_mk_le ω ft).trans hft_le)
    have hsq2 : ‖z + Complex.I * (t : ℂ)‖ ^ 2 ≤ ‖f‖ ^ 2 + t ^ 2 := by
      calc ‖z + Complex.I * (t : ℂ)‖ ^ 2
          ≤ (Real.sqrt (‖f‖ ^ 2 + t ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = ‖f‖ ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq2
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im] at hsq2
    nlinarith [sq_nonneg z.re]
  have hlin : ∀ t : ℝ, 2 * z.im * t ≤ ‖f‖ ^ 2 := fun t => by
    have := hbound t
    nlinarith [sq_nonneg z.im]
  have h1 := hlin ((‖f‖ ^ 2 + 1) / (2 * z.im))
  have hne2 : (2 * z.im : ℝ) ≠ 0 := mul_ne_zero two_ne_zero him
  rw [mul_div_cancel₀ _ hne2] at h1
  linarith

/-- Every character maps nonnegative real-valued bounded sequences to nonnegative reals. -/
lemma chi_re_nonneg_of_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ω : Ultrafilter ℕ} (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (f : ℕ →ᵇ C(X, ℂ))
    (hreal : ∀ n x, (f n x).im = 0) (hnn : ∀ n x, 0 ≤ (f n x).re) :
    0 ≤ (χ (ultrapowerMk X ω f)).re := by
  let M : ℝ := ‖f‖
  have hM : 0 ≤ M := norm_nonneg f
  let g : ℕ →ᵇ C(X, ℂ) := algebraMap ℂ (ℕ →ᵇ C(X, ℂ)) (M : ℂ) - f
  have hg_le : ‖g‖ ≤ M := by
    refine (BoundedContinuousFunction.norm_le hM).mpr fun n =>
      (ContinuousMap.norm_le _ hM).mpr fun x => ?_
    have hfx_le : (f n x).re ≤ M :=
      (le_abs_self _).trans <| (Complex.abs_re_le_norm (f n x)).trans <|
        (ContinuousMap.norm_coe_le_norm (f n) x).trans
          (BoundedContinuousFunction.norm_coe_le_norm f n)
    have hgre : (g n x).re = M - (f n x).re := by simp [g, Algebra.algebraMap_eq_smul_one]
    have hgim : (g n x).im = 0 := by simp [g, Algebra.algebraMap_eq_smul_one, hreal n x]
    have hgnorm : ‖g n x‖ = |M - (f n x).re| := by
      have h1 : g n x = ((M - (f n x).re : ℝ) : ℂ) := Complex.ext hgre (by simpa using hgim)
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
    rw [hgnorm, abs_of_nonneg (sub_nonneg.mpr hfx_le)]
    linarith [hnn n x]
  have hχg : ‖(M : ℂ) - χ (ultrapowerMk X ω f)‖ ≤ M := by
    have : χ (ultrapowerMk X ω g) = (M : ℂ) - χ (ultrapowerMk X ω f) := by simp [g]
    rw [← this]
    exact (chi_norm_le χ _).trans ((ultrapowerNormGen_mk_le ω g).trans hg_le)
  have hre : M - (χ (ultrapowerMk X ω f)).re ≤ M := by
    have := (Complex.re_le_norm ((M : ℂ) - χ (ultrapowerMk X ω f))).trans hχg
    simpa using this
  linarith

lemma chi_re_mono {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ω : Ultrafilter ℕ} (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (f g : ℕ →ᵇ C(X, ℂ))
    (hf : ∀ n x, (f n x).im = 0) (hg : ∀ n x, (g n x).im = 0)
    (hle : ∀ n x, (f n x).re ≤ (g n x).re) :
    (χ (ultrapowerMk X ω f)).re ≤ (χ (ultrapowerMk X ω g)).re := by
  have h := chi_re_nonneg_of_nonneg χ (g - f)
    (fun n x => by simp [hf n x, hg n x])
    (fun n x => by simp [sub_nonneg.mpr (hle n x)])
  simp only [map_sub, Complex.sub_re] at h
  linarith

lemma chi_star {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ω : Ultrafilter ℕ} (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (f : ℕ →ᵇ C(X, ℂ)) :
    χ (ultrapowerMk X ω (star f)) = star (χ (ultrapowerMk X ω f)) := by
  let reF : ℕ →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => ⟨fun x => ((f n x).re : ℂ),
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp (f n).continuous)⟩)
    continuous_of_discreteTopology ‖f‖
    (fun n => (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => by
      rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (f n x)).trans
        ((ContinuousMap.norm_coe_le_norm (f n) x).trans
          (BoundedContinuousFunction.norm_coe_le_norm f n)))
  let imF : ℕ →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => ⟨fun x => ((f n x).im : ℂ),
      Complex.continuous_ofReal.comp (Complex.continuous_im.comp (f n).continuous)⟩)
    continuous_of_discreteTopology ‖f‖
    (fun n => (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => by
      rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm (f n x)).trans
        ((ContinuousMap.norm_coe_le_norm (f n) x).trans
          (BoundedContinuousFunction.norm_coe_le_norm f n)))
  have hf_eq : f = reF + algebraMap ℂ (ℕ →ᵇ C(X, ℂ)) Complex.I * imF := by
    ext n x
    change f n x = ((f n x).re : ℂ) + Complex.I * ((f n x).im : ℂ)
    exact (Complex.re_add_im (f n x)).symm.trans (by ring)
  have hsf_eq : star f = reF - algebraMap ℂ (ℕ →ᵇ C(X, ℂ)) Complex.I * imF := by
    ext n x
    change star (f n x) = ((f n x).re : ℂ) - Complex.I * ((f n x).im : ℂ)
    apply Complex.ext <;> simp
  have hre_im : (χ (ultrapowerMk X ω reF)).im = 0 :=
    chi_im_eq_zero_of_real χ reF (fun n x => by simp [reF])
  have him_im : (χ (ultrapowerMk X ω imF)).im = 0 :=
    chi_im_eq_zero_of_real χ imF (fun n x => by simp [imF])
  rw [hsf_eq, hf_eq]
  simp only [map_sub, map_add, map_mul, AlgHom.commutes]
  change χ (ultrapowerMk X ω reF) - Complex.I * χ (ultrapowerMk X ω imF) =
    star (χ (ultrapowerMk X ω reF) + Complex.I * χ (ultrapowerMk X ω imF))
  apply Complex.ext <;> simp [hre_im, him_im]

/-- Characters commute with `max · 0` on real-valued bounded sequences. -/
lemma chi_posPart {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ω : Ultrafilter ℕ} (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (g : ℕ →ᵇ C(X, ℂ))
    (hreal : ∀ n x, (g n x).im = 0) :
    let gPos : ℕ →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => ⟨fun x => ((max (g n x).re 0 : ℝ) : ℂ),
        Complex.continuous_ofReal.comp
          ((Complex.continuous_re.comp (g n).continuous).max continuous_const)⟩)
      continuous_of_discreteTopology ‖g‖
      (fun n => (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x => by
        rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans <| (Complex.abs_re_le_norm (g n x)).trans <|
          (ContinuousMap.norm_coe_le_norm (g n) x).trans
            (BoundedContinuousFunction.norm_coe_le_norm g n)) (norm_nonneg g))
    χ (ultrapowerMk X ω gPos) = ((max (χ (ultrapowerMk X ω g)).re 0 : ℝ) : ℂ) := by
  intro gPos
  let gNeg : ℕ →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => ⟨fun x => ((max (-(g n x).re) 0 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        (((Complex.continuous_re.comp (g n).continuous).neg).max continuous_const)⟩)
    continuous_of_discreteTopology ‖g‖
    (fun n => (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x => by
      rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans <| (Complex.abs_re_le_norm (g n x)).trans <|
        (ContinuousMap.norm_coe_le_norm (g n) x).trans
          (BoundedContinuousFunction.norm_coe_le_norm g n)) (norm_nonneg g))
  have hsub : gPos - gNeg = g := by
    ext n x
    apply Complex.ext
    · change max (g n x).re 0 - max (-(g n x).re) 0 = (g n x).re
      by_cases h : 0 ≤ (g n x).re
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · change 0 - 0 = (g n x).im
      rw [hreal n x, sub_self]
  have hmul : gPos * gNeg = 0 := by
    ext n x
    change ((max (g n x).re 0 : ℝ) : ℂ) * ((max (-(g n x).re) 0 : ℝ) : ℂ) = 0
    by_cases h : 0 ≤ (g n x).re
    · rw [max_eq_right (show -(g n x).re ≤ 0 by linarith)]; simp
    · rw [max_eq_right (show (g n x).re ≤ 0 by linarith)]; simp
  have ha_im : (χ (ultrapowerMk X ω gPos)).im = 0 :=
    chi_im_eq_zero_of_real χ gPos (fun n x => by simp [gPos])
  have hb_im : (χ (ultrapowerMk X ω gNeg)).im = 0 :=
    chi_im_eq_zero_of_real χ gNeg (fun n x => by simp [gNeg])
  have ha_nn : 0 ≤ (χ (ultrapowerMk X ω gPos)).re :=
    chi_re_nonneg_of_nonneg χ gPos (fun n x => by simp [gPos]) (fun n x => by simp [gPos])
  have hb_nn : 0 ≤ (χ (ultrapowerMk X ω gNeg)).re :=
    chi_re_nonneg_of_nonneg χ gNeg (fun n x => by simp [gNeg]) (fun n x => by simp [gNeg])
  have hχsub : (χ (ultrapowerMk X ω gPos)).re - (χ (ultrapowerMk X ω gNeg)).re =
      (χ (ultrapowerMk X ω g)).re := by
    have := congrArg (fun u => (χ (ultrapowerMk X ω u)).re) hsub
    simpa using this
  have hχmul : (χ (ultrapowerMk X ω gPos)).re * (χ (ultrapowerMk X ω gNeg)).re = 0 := by
    have := congrArg (fun u => (χ (ultrapowerMk X ω u)).re) hmul
    simp only [map_mul, map_zero, Complex.mul_re, Complex.zero_re, ha_im, hb_im, mul_zero,
      sub_zero] at this
    exact this
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    rcases mul_eq_zero.mp hχmul with ha0 | hb0
    · rw [ha0] at hχsub ⊢
      exact (max_eq_right (by linarith)).symm
    · rw [hb0, sub_zero] at hχsub
      rw [hχsub]
      exact (max_eq_left (hχsub ▸ ha_nn)).symm
  · simpa using ha_im

/-! ### Section 2: Part (1) Universal Fibre Norm Formula & Part (2) Sequence Characters -/

lemma sliceNormSeq_im {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (F : ℕ →ᵇ C(X × Y, ℂ)) (n : ℕ) (x : X) :
    (sliceNormSeq F n x).im = 0 := by
  simp [sliceNormSeq, sliceNormMap]

lemma sliceNormSeq_re {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (F : ℕ →ᵇ C(X × Y, ℂ)) (n : ℕ) (x : X) :
    (sliceNormSeq F n x).re = ‖(F n).curry x‖ := by
  simp [sliceNormSeq, sliceNormMap]

lemma chi_sliceNormSeq_eq_of_mk_eq {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {ω : Ultrafilter ℕ}
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) {F G : ℕ →ᵇ C(X × Y, ℂ)}
    (hFG : ultrapowerMk (X × Y) ω F = ultrapowerMk (X × Y) ω G) :
    χ (ultrapowerMk X ω (sliceNormSeq F)) = χ (ultrapowerMk X ω (sliceNormSeq G)) := by
  have hdiff : Tendsto (fun n => ‖(F - G) n‖) (ω : Filter ℕ) (nhds 0) :=
    (ultrapowerMkGen_eq_zero_iff ω (F - G)).mp (by rw [map_sub, hFG, sub_self])
  have hslice : Tendsto (fun n => ‖(sliceNormSeq F - sliceNormSeq G) n‖)
      (ω : Filter ℕ) (nhds 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hdiff
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
    change ‖(((‖(F n).curry x‖ : ℝ) : ℂ) - ((‖(G n).curry x‖ : ℝ) : ℂ))‖ ≤ ‖(F - G) n‖
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_norm_sub_norm_le ((F n).curry x) ((G n).curry x)).trans ?_
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => ?_
    exact ContinuousMap.norm_coe_le_norm ((F - G) n) (x, y)
  have hmk : ultrapowerMk X ω (sliceNormSeq F) = ultrapowerMk X ω (sliceNormSeq G) := by
    rw [← sub_eq_zero, ← map_sub, ultrapowerMkGen_eq_zero_iff]
    exact hslice
  rw [hmk]

lemma chi_sliceNormSeq_eq_zero_of_mem_fibreIdeal {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y] {ω : Ultrafilter ℕ}
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) {F : ℕ →ᵇ C(X × Y, ℂ)}
    (hF : ultrapowerMk (X × Y) ω F ∈ fibreIdeal X Y ω χ) :
    χ (ultrapowerMk X ω (sliceNormSeq F)) = 0 := by
  let J : Ideal (UltrapowerC (X × Y) ω) :=
    { carrier := {q | ∀ G : ℕ →ᵇ C(X × Y, ℂ),
        ultrapowerMk (X × Y) ω G = q → χ (ultrapowerMk X ω (sliceNormSeq G)) = 0}
      zero_mem' := fun G hG => by
        have h0 : χ (ultrapowerMk X ω (sliceNormSeq (0 : ℕ →ᵇ C(X × Y, ℂ)))) = 0 := by
          have : sliceNormSeq (0 : ℕ →ᵇ C(X × Y, ℂ)) = 0 := by
            ext n x
            change ((‖(0 : C(X × Y, ℂ)).curry x‖ : ℝ) : ℂ) = 0
            have hz : (0 : C(X × Y, ℂ)).curry x = 0 := ContinuousMap.ext fun _ => rfl
            rw [hz, norm_zero, Complex.ofReal_zero]
          rw [this, map_zero, map_zero]
        rw [chi_sliceNormSeq_eq_of_mk_eq χ (hG.trans (map_zero _).symm), h0]
      add_mem' := fun {a b} ha hb G hG => by
        rcases ultrapowerMkGen_surjective ω a with ⟨A, rfl⟩
        rcases ultrapowerMkGen_surjective ω b with ⟨B, rfl⟩
        have hA := ha A rfl
        have hB := hb B rfl
        rw [chi_sliceNormSeq_eq_of_mk_eq χ (hG.trans (map_add _ A B).symm)]
        have hre_le : (χ (ultrapowerMk X ω (sliceNormSeq (A + B)))).re ≤
            (χ (ultrapowerMk X ω (sliceNormSeq A + sliceNormSeq B))).re :=
          chi_re_mono χ _ _ (sliceNormSeq_im _)
            (fun n x => by simp [sliceNormSeq_im])
            (fun n x => by
              simp only [BoundedContinuousFunction.add_apply, ContinuousMap.add_apply,
                Complex.add_re, sliceNormSeq_re]
              exact norm_add_le ((A n).curry x) ((B n).curry x))
        have hre_nn : 0 ≤ (χ (ultrapowerMk X ω (sliceNormSeq (A + B)))).re :=
          chi_re_nonneg_of_nonneg χ _ (sliceNormSeq_im _)
            (fun n x => by rw [sliceNormSeq_re]; exact norm_nonneg _)
        rw [map_add, map_add, hA, hB, add_zero, Complex.zero_re] at hre_le
        exact Complex.ext (le_antisymm hre_le hre_nn)
          (chi_im_eq_zero_of_real χ _ (sliceNormSeq_im _))
      smul_mem' := fun c {a} ha G hG => by
        rcases ultrapowerMkGen_surjective ω c with ⟨C, rfl⟩
        rcases ultrapowerMkGen_surjective ω a with ⟨A, rfl⟩
        have hA := ha A rfl
        rw [chi_sliceNormSeq_eq_of_mk_eq χ (hG.trans (map_mul _ C A).symm)]
        have hre_le : (χ (ultrapowerMk X ω (sliceNormSeq (C * A)))).re ≤
            (χ (ultrapowerMk X ω (algebraMap ℂ (ℕ →ᵇ C(X, ℂ)) (‖C‖ : ℂ) * sliceNormSeq A))).re :=
          chi_re_mono χ _ _ (sliceNormSeq_im _)
            (fun n x => by simp [Algebra.algebraMap_eq_smul_one, sliceNormSeq_im])
            (fun n x => by
              change ‖((C * A) n).curry x‖ ≤
                (((‖C‖ : ℂ) * ((‖(A n).curry x‖ : ℝ) : ℂ))).re
              rw [← Complex.ofReal_mul, Complex.ofReal_re]
              have hle1 : ‖((C * A) n).curry x‖ ≤ ‖(C n).curry x‖ * ‖(A n).curry x‖ :=
                norm_mul_le ((C n).curry x) ((A n).curry x)
              have hle2 : ‖(C n).curry x‖ ≤ ‖C‖ :=
                ((ContinuousMap.norm_le _ (norm_nonneg (C n))).mpr fun y =>
                  ContinuousMap.norm_coe_le_norm (C n) (x, y)).trans
                  (BoundedContinuousFunction.norm_coe_le_norm C n)
              exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)))
        have hre_nn : 0 ≤ (χ (ultrapowerMk X ω (sliceNormSeq (C * A)))).re :=
          chi_re_nonneg_of_nonneg χ _ (sliceNormSeq_im _)
            (fun n x => by rw [sliceNormSeq_re]; exact norm_nonneg _)
        rw [map_mul, map_mul, hA, mul_zero, Complex.zero_re] at hre_le
        exact Complex.ext (le_antisymm hre_le hre_nn)
          (chi_im_eq_zero_of_real χ _ (sliceNormSeq_im _)) }
  have hle : fibreIdeal X Y ω χ ≤ J := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ G hG
    rcases ultrapowerMkGen_surjective ω a with ⟨f, rfl⟩
    have hpull : pullbackFst X Y ω (ultrapowerMk X ω f) =
        ultrapowerMk (X × Y) ω (pullbackSeq (ContinuousMap.fst : C(X × Y, X)) f) := rfl
    rw [chi_sliceNormSeq_eq_of_mk_eq χ (hG.trans hpull)]
    set S := sliceNormSeq (pullbackSeq (ContinuousMap.fst : C(X × Y, X)) f)
    have hsq_le : (χ (ultrapowerMk X ω (S * S))).re ≤ (χ (ultrapowerMk X ω (f * star f))).re :=
      chi_re_mono χ _ _
        (fun n x => by simp [sliceNormSeq_im, S])
        (fun n x => by
          change (f n x * star (f n x)).im = 0
          simp [Complex.mul_im]; ring)
        (fun n x => by
          have hS : ‖((pullbackSeq (ContinuousMap.fst : C(X × Y, X)) f) n).curry x‖ ≤ ‖f n x‖ :=
            (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => le_rfl
          have h1 : (S * S) n x = (((‖((pullbackSeq (ContinuousMap.fst : C(X × Y, X)) f) n).curry x‖
              : ℝ) ^ 2 : ℝ) : ℂ) := by
            simp [S, sliceNormSeq, sliceNormMap, sq]
          have h2 : ((f * star f) n x).re = ‖f n x‖ ^ 2 := by
            change (f n x * star (f n x)).re = ‖f n x‖ ^ 2
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp [Complex.mul_re]
          rw [h1, Complex.ofReal_re, h2]
          exact pow_le_pow_left₀ (norm_nonneg _) hS 2)
    have hS_im : (χ (ultrapowerMk X ω S)).im = 0 := chi_im_eq_zero_of_real χ S (sliceNormSeq_im _)
    have hχf : χ (ultrapowerMk X ω f) = 0 := ha
    rw [map_mul, map_mul, map_mul, map_mul, hχf, zero_mul, Complex.zero_re] at hsq_le
    simp only [Complex.mul_re, hS_im, mul_zero, sub_zero] at hsq_le
    have hS_re : (χ (ultrapowerMk X ω S)).re = 0 := by
      nlinarith [sq_nonneg (χ (ultrapowerMk X ω S)).re]
    exact Complex.ext hS_re hS_im
  exact hle hF F rfl

/-- Universal fibre norm formula: `‖[F]‖_{Fibre(χ)} = χ(sliceNormSeq F)`. -/
theorem fibreNorm_eq_chi_sliceNorm {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (F : ℕ →ᵇ C(X × Y, ℂ)) :
    ((fibreNorm (fibreMk X Y ω χ F) : ℝ) : ℂ) = χ (ultrapowerMk X ω (sliceNormSeq F)) := by
  have him : (χ (ultrapowerMk X ω (sliceNormSeq F))).im = 0 :=
    chi_im_eq_zero_of_real χ _ (sliceNormSeq_im _)
  set r : ℝ := (χ (ultrapowerMk X ω (sliceNormSeq F))).re
  have hr_nn : 0 ≤ r :=
    chi_re_nonneg_of_nonneg χ _ (sliceNormSeq_im _)
      (fun n x => by rw [sliceNormSeq_re]; exact norm_nonneg _)
  have hnorm_eq : fibreNorm (fibreMk X Y ω χ F) = r := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hpos : 0 < r + ε := by linarith
      let c : ℕ →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun n => ⟨fun x => (((r + ε) / max (r + ε) ‖(F n).curry x‖ : ℝ) : ℂ),
          Complex.continuous_ofReal.comp <|
            continuous_const.div
              (continuous_const.max (continuous_norm.comp (F n).curry.continuous))
              (fun x => ne_of_gt (lt_of_lt_of_le hpos (le_max_left _ _)))⟩)
        continuous_of_discreteTopology 1
        (fun n => (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
          rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg hpos.le (le_trans hpos.le (le_max_left _ _)))]
          exact (div_le_one (lt_of_lt_of_le hpos (le_max_left _ _))).mpr (le_max_left _ _))
      have hχc : χ (ultrapowerMk X ω c) = 1 := by
        let g : ℕ →ᵇ C(X, ℂ) := sliceNormSeq F - algebraMap ℂ (ℕ →ᵇ C(X, ℂ)) ((r + ε : ℝ) : ℂ)
        have hg_real : ∀ n x, (g n x).im = 0 := fun n x => by
          simp [g, Algebra.algebraMap_eq_smul_one, sliceNormSeq_im]
        have hχg_re : (χ (ultrapowerMk X ω g)).re = -ε := by
          simp [g, r]
        let gPos : ℕ →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
          (fun n => ⟨fun x => ((max (g n x).re 0 : ℝ) : ℂ),
            Complex.continuous_ofReal.comp
              ((Complex.continuous_re.comp (g n).continuous).max continuous_const)⟩)
          continuous_of_discreteTopology ‖g‖
          (fun n => (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x => by
            rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (le_max_right _ _)]
            exact max_le ((le_abs_self _).trans <| (Complex.abs_re_le_norm (g n x)).trans <|
              (ContinuousMap.norm_coe_le_norm (g n) x).trans
                (BoundedContinuousFunction.norm_coe_le_norm g n)) (norm_nonneg g))
        have hχgPos : χ (ultrapowerMk X ω gPos) = 0 := by
          have h := chi_posPart χ g hg_real
          dsimp only at h
          rw [h, hχg_re, max_eq_right (by linarith : -ε ≤ 0), Complex.ofReal_zero]
        have h1c_real : ∀ n x, ((1 - c) n x).im = 0 := fun n x => by simp [c]
        have h1c_nn : ∀ n x, 0 ≤ ((1 - c) n x).re := fun n x => by
          change 0 ≤ ((1 : ℂ) - (((r + ε) / max (r + ε) ‖(F n).curry x‖ : ℝ) : ℂ)).re
          rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
          have hd : 0 < max (r + ε) ‖(F n).curry x‖ := lt_of_lt_of_le hpos (le_max_left _ _)
          linarith [(div_le_one hd).mpr (le_max_left _ _)]
        have h1c_le : (χ (ultrapowerMk X ω (1 - c))).re ≤
            (χ (ultrapowerMk X ω (algebraMap ℂ (ℕ →ᵇ C(X, ℂ)) (((r + ε)⁻¹ : ℝ) : ℂ) * gPos))).re :=
          chi_re_mono χ _ _ h1c_real
            (fun n x => by simp [Algebra.algebraMap_eq_smul_one, gPos])
            (fun n x => by
              change ((1 : ℂ) - (((r + ε) / max (r + ε) ‖(F n).curry x‖ : ℝ) : ℂ)).re ≤
                ((((r + ε)⁻¹ : ℝ) : ℂ) *
                  ((max (‖(F n).curry x‖ - (r + ε)) 0 : ℝ) : ℂ)).re
              rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, ← Complex.ofReal_mul,
                Complex.ofReal_re]
              have hd : 0 < max (r + ε) ‖(F n).curry x‖ := lt_of_lt_of_le hpos (le_max_left _ _)
              by_cases hle : ‖(F n).curry x‖ ≤ r + ε
              · rw [max_eq_left hle, div_self hpos.ne', sub_self]
                exact mul_nonneg (inv_nonneg.mpr hpos.le) (le_max_right _ _)
              · push Not at hle
                rw [max_eq_right hle.le, max_eq_left (by linarith : 0 ≤ ‖(F n).curry x‖ - (r + ε))]
                rw [one_sub_div (by linarith : ‖(F n).curry x‖ ≠ 0), inv_mul_eq_div]
                exact div_le_div_of_nonneg_left (by linarith) hpos hle.le)
        have h1c_re_nn : 0 ≤ (χ (ultrapowerMk X ω (1 - c))).re :=
          chi_re_nonneg_of_nonneg χ (1 - c) h1c_real h1c_nn
        rw [map_mul, map_mul, hχgPos, mul_zero, Complex.zero_re] at h1c_le
        have h1c_zero : χ (ultrapowerMk X ω (1 - c)) = 0 :=
          Complex.ext (le_antisymm h1c_le h1c_re_nn) (chi_im_eq_zero_of_real χ (1 - c) h1c_real)
        rw [map_sub, map_one, map_sub, map_one, sub_eq_zero] at h1c_zero
        exact h1c_zero.symm
      let F' : ℕ →ᵇ C(X × Y, ℂ) := pullbackSeq (ContinuousMap.fst : C(X × Y, X)) c * F
      have hF'_eq : fibreMk X Y ω χ F' = fibreMk X Y ω χ F := by
        have h1c : χ (ultrapowerMk X ω (1 - c)) = 0 := by
          rw [map_sub, map_one, map_sub, map_one, hχc, sub_self]
        have hmem : pullbackFst X Y ω (ultrapowerMk X ω (1 - c)) ∈ fibreIdeal X Y ω χ :=
          Ideal.subset_span ⟨ultrapowerMk X ω (1 - c), h1c, rfl⟩
        have hsub : fibreMk X Y ω χ (F - F') = 0 := by
          have heq : F - F' = pullbackSeq (ContinuousMap.fst : C(X × Y, X)) (1 - c) * F := by
            simp [F', map_sub, map_one, sub_mul]
          rw [heq]
          change Ideal.Quotient.mk (fibreIdeal X Y ω χ) (ultrapowerMk (X × Y) ω _) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
          exact Ideal.mul_mem_right _ _ hmem
        rw [map_sub, sub_eq_zero] at hsub
        exact hsub.symm
      have hF'_bd : ‖F'‖ ≤ r + ε := by
        refine (BoundedContinuousFunction.norm_le hpos.le).mpr fun n =>
          (ContinuousMap.norm_le _ hpos.le).mpr fun p => ?_
        rcases p with ⟨x, y⟩
        change ‖(((r + ε) / max (r + ε) ‖(F n).curry x‖ : ℝ) : ℂ) * F n (x, y)‖ ≤ r + ε
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hpos.le (le_trans hpos.le (le_max_left _ _)))]
        have hd : 0 < max (r + ε) ‖(F n).curry x‖ := lt_of_lt_of_le hpos (le_max_left _ _)
        have hy : ‖F n (x, y)‖ ≤ ‖(F n).curry x‖ := ContinuousMap.norm_coe_le_norm ((F n).curry x) y
        calc ((r + ε) / max (r + ε) ‖(F n).curry x‖) * ‖F n (x, y)‖
            ≤ ((r + ε) / max (r + ε) ‖(F n).curry x‖) * max (r + ε) ‖(F n).curry x‖ :=
              mul_le_mul_of_nonneg_left (hy.trans (le_max_right _ _)) (div_nonneg hpos.le hd.le)
          _ = r + ε := div_mul_cancel₀ _ hd.ne'
      have hle_F' : fibreNorm (fibreMk X Y ω χ F) ≤ ‖F'‖ :=
        csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨F', hF'_eq, rfl⟩
      exact hle_F'.trans hF'_bd
    · refine le_csInf ⟨‖F‖, F, rfl, rfl⟩ ?_
      rintro s ⟨G, hGF, rfl⟩
      have hmem : ultrapowerMk (X × Y) ω (F - G) ∈ fibreIdeal X Y ω χ := by
        have h0 : fibreMk X Y ω χ (F - G) = 0 := by rw [map_sub, hGF, sub_self]
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hFG0 : χ (ultrapowerMk X ω (sliceNormSeq (F - G))) = 0 :=
        chi_sliceNormSeq_eq_zero_of_mem_fibreIdeal χ hmem
      have hle : r ≤ (χ (ultrapowerMk X ω
          (sliceNormSeq (F - G) + algebraMap ℂ (ℕ →ᵇ C(X, ℂ)) (‖G‖ : ℂ)))).re :=
        chi_re_mono χ _ _ (sliceNormSeq_im _)
          (fun n x => by simp [Algebra.algebraMap_eq_smul_one, sliceNormSeq_im])
          (fun n x => by
            change ‖(F n).curry x‖ ≤ (((‖((F - G) n).curry x‖ : ℝ) : ℂ) + (‖G‖ : ℂ)).re
            rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
            have hG : ‖(G n).curry x‖ ≤ ‖G‖ :=
              ((ContinuousMap.norm_le _ (norm_nonneg (G n))).mpr fun y =>
                ContinuousMap.norm_coe_le_norm (G n) (x, y)).trans
                (BoundedContinuousFunction.norm_coe_le_norm G n)
            calc ‖(F n).curry x‖ = ‖((F - G) n).curry x + (G n).curry x‖ := by
                  congr 1; ext y; simp
              _ ≤ ‖((F - G) n).curry x‖ + ‖(G n).curry x‖ := norm_add_le _ _
              _ ≤ ‖((F - G) n).curry x‖ + ‖G‖ := add_le_add le_rfl hG)
      rw [map_add, map_add, AlgHom.commutes, AlgHom.commutes, hFG0, zero_add] at hle
      simpa using hle
  rw [hnorm_eq]
  exact Complex.ext rfl (by simpa using him.symm)

lemma fibreMk_surjective {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) :
    Function.Surjective (fibreMk X Y ω χ) :=
  Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective

lemma fibreNorm_nonneg {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {ω : Ultrafilter ℕ}
    {χ : UltrapowerC X ω →ₐ[ℂ] ℂ} (b : Fibre X Y ω χ) :
    0 ≤ fibreNorm b := by
  rcases fibreMk_surjective ω χ b with ⟨F, rfl⟩
  exact le_csInf ⟨‖F‖, F, rfl, rfl⟩ (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

lemma fibreNorm_mk_le {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (F : ℕ →ᵇ C(X × Y, ℂ)) :
    fibreNorm (fibreMk X Y ω χ F) ≤ ‖F‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨F, rfl, rfl⟩

def constSeq {A : Type*} [TopologicalSpace A] [CompactSpace A] (z : ℂ) : ℕ →ᵇ C(A, ℂ) :=
  algebraMap ℂ (ℕ →ᵇ C(A, ℂ)) z

lemma constSeq_apply {A : Type*} [TopologicalSpace A] [CompactSpace A] (z : ℂ) (n : ℕ) (a : A) :
    constSeq z n a = z := by
  dsimp only [constSeq]
  rw [Algebra.algebraMap_eq_smul_one]
  simp

lemma fibreMk_constSeq {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (z : ℂ) :
    fibreMk X Y ω χ (constSeq z) = algebraMap ℂ _ z :=
  AlgHom.commutes _ z

lemma fibreMk_sub_eq {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (F G : ℕ →ᵇ C(X × Y, ℂ)) :
    fibreMk X Y ω χ (F - G) = fibreMk X Y ω χ F - fibreMk X Y ω χ G :=
  map_sub _ F G

lemma fibreMk_mul_eq {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (F G : ℕ →ᵇ C(X × Y, ℂ)) :
    fibreMk X Y ω χ (F * G) = fibreMk X Y ω χ F * fibreMk X Y ω χ G :=
  map_mul _ F G

lemma fibreMk_one_eq {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) :
    fibreMk X Y ω χ 1 = 1 :=
  map_one _

lemma ultrapowerMk_constSeq_mul_sub {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (ω : Ultrafilter ℕ) (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (z₁ z₂ : ℂ) (f : ℕ →ᵇ C(X, ℂ)) :
    χ (ultrapowerMk X ω (constSeq z₁ * f - constSeq z₂)) =
      z₁ * χ (ultrapowerMk X ω f) - z₂ := by
  simp only [constSeq, map_sub, map_mul, AlgHom.commutes]
  rfl

lemma fibreMk_mul_fst_eq_of_chi_eq_one {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (d : ℕ →ᵇ C(X, ℂ))
    (hχd : χ (ultrapowerMk X ω d) = 1) (A : ℕ →ᵇ C(X × Y, ℂ)) :
    fibreMk X Y ω χ (pullbackSeq (ContinuousMap.fst : C(X × Y, X)) d * A) =
      fibreMk X Y ω χ A := by
  have h1d : χ (ultrapowerMk X ω (1 - d)) = 0 := by
    rw [map_sub, map_one, map_sub, map_one, hχd, sub_self]
  have hsub : fibreMk X Y ω χ
      (A - pullbackSeq (ContinuousMap.fst : C(X × Y, X)) d * A) = 0 := by
    have heq : A - pullbackSeq (ContinuousMap.fst : C(X × Y, X)) d * A =
        pullbackSeq (ContinuousMap.fst : C(X × Y, X)) (1 - d) * A := by
      simp [map_sub, map_one, sub_mul]
    rw [heq]
    change Ideal.Quotient.mk (fibreIdeal X Y ω χ) (ultrapowerMk (X × Y) ω _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨ultrapowerMk X ω (1 - d), h1d, rfl⟩)
  rw [map_sub, sub_eq_zero] at hsub
  exact hsub.symm

/-- The algebraic fibre ideal is already norm-closed: `fibreNorm b = 0 ↔ b = 0`. -/
theorem fibreNorm_eq_zero_iff {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (b : Fibre X Y ω χ) :
    fibreNorm b = 0 ↔ b = 0 := by
  constructor
  · intro hb0
    rcases fibreMk_surjective ω χ b with ⟨F, rfl⟩
    have hχ0 : χ (ultrapowerMk X ω (sliceNormSeq F)) = 0 := by
      rw [← fibreNorm_eq_chi_sliceNorm ω χ F, hb0, Complex.ofReal_zero]
    let s : ℕ →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => ⟨fun x => ((Real.sqrt ‖(F n).curry x‖ : ℝ) : ℂ),
        Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp (continuous_norm.comp (F n).curry.continuous))⟩)
      continuous_of_discreteTopology (Real.sqrt ‖F‖)
      (fun n => (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun x => by
        rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt <|
          ((ContinuousMap.norm_le _ (norm_nonneg (F n))).mpr fun y =>
            ContinuousMap.norm_coe_le_norm (F n) (x, y)).trans
            (BoundedContinuousFunction.norm_coe_le_norm F n))
    have hs_sq : s * s = sliceNormSeq F := by
      ext n x
      change (((Real.sqrt ‖(F n).curry x‖ : ℝ) : ℂ) * ((Real.sqrt ‖(F n).curry x‖ : ℝ) : ℂ)) =
        ((‖(F n).curry x‖ : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg _)]
    have hχs : χ (ultrapowerMk X ω s) = 0 := by
      have hsq : χ (ultrapowerMk X ω s) * χ (ultrapowerMk X ω s) = 0 := by
        rw [← map_mul, ← map_mul, hs_sq, hχ0]
      exact mul_self_eq_zero.mp hsq
    have hG_cont : ∀ n : ℕ, Continuous (fun p : X × Y =>
        if ‖(F n).curry p.1‖ = 0 then (0 : ℂ)
        else F n p / ((Real.sqrt ‖(F n).curry p.1‖ : ℝ) : ℂ)) := by
      intro n
      rw [continuous_iff_continuousAt]
      intro p₀
      by_cases h0 : ‖(F n).curry p₀.1‖ = 0
      · rw [ContinuousAt, if_pos h0]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun p : X × Y => Real.sqrt ‖(F n).curry p.1‖)
          (fun _ => norm_nonneg _) (fun p => ?_) ?_
        · split_ifs with hp
          · rw [norm_zero]; exact Real.sqrt_nonneg _
          · have hpos : 0 < ‖(F n).curry p.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp)
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.sqrt_nonneg _)]
            calc ‖F n p‖ / Real.sqrt ‖(F n).curry p.1‖
                ≤ ‖(F n).curry p.1‖ / Real.sqrt ‖(F n).curry p.1‖ :=
                  div_le_div_of_nonneg_right
                    (ContinuousMap.norm_coe_le_norm ((F n).curry p.1) p.2) (Real.sqrt_nonneg _)
              _ = Real.sqrt ‖(F n).curry p.1‖ := Real.div_sqrt
        · have hcont : Continuous (fun p : X × Y => Real.sqrt ‖(F n).curry p.1‖) :=
            Real.continuous_sqrt.comp
              (continuous_norm.comp ((F n).curry.continuous.comp continuous_fst))
          simpa [h0] using (hcont.continuousAt (x := p₀)).tendsto
      · have hopen : IsOpen {p : X × Y | ‖(F n).curry p.1‖ ≠ 0} :=
          isOpen_ne.preimage (continuous_norm.comp ((F n).curry.continuous.comp continuous_fst))
        have hnhds : {p : X × Y | ‖(F n).curry p.1‖ ≠ 0} ∈ nhds p₀ := hopen.mem_nhds h0
        have hcont_div : ContinuousAt
            (fun p : X × Y => F n p / ((Real.sqrt ‖(F n).curry p.1‖ : ℝ) : ℂ)) p₀ :=
          (F n).continuous.continuousAt.div
            (Complex.continuous_ofReal.comp
              (Real.continuous_sqrt.comp
                (continuous_norm.comp ((F n).curry.continuous.comp continuous_fst)))).continuousAt
            (by
              rw [Complex.ofReal_ne_zero]
              exact (Real.sqrt_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).ne')
        refine hcont_div.congr ?_
        filter_upwards [hnhds] with p hp
        exact (if_neg hp).symm
    let G : ℕ →ᵇ C(X × Y, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => ⟨fun p => if ‖(F n).curry p.1‖ = 0 then (0 : ℂ)
        else F n p / ((Real.sqrt ‖(F n).curry p.1‖ : ℝ) : ℂ), hG_cont n⟩)
      continuous_of_discreteTopology (Real.sqrt ‖F‖)
      (fun n => (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun p => by
        rw [ContinuousMap.coe_mk]
        split_ifs with hp
        · rw [norm_zero]; exact Real.sqrt_nonneg _
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc ‖F n p‖ / Real.sqrt ‖(F n).curry p.1‖
              ≤ ‖(F n).curry p.1‖ / Real.sqrt ‖(F n).curry p.1‖ :=
                div_le_div_of_nonneg_right
                  (ContinuousMap.norm_coe_le_norm ((F n).curry p.1) p.2) (Real.sqrt_nonneg _)
            _ = Real.sqrt ‖(F n).curry p.1‖ := Real.div_sqrt
            _ ≤ Real.sqrt ‖F‖ := Real.sqrt_le_sqrt <|
                ((ContinuousMap.norm_le _ (norm_nonneg (F n))).mpr fun y =>
                  ContinuousMap.norm_coe_le_norm (F n) (p.1, y)).trans
                  (BoundedContinuousFunction.norm_coe_le_norm F n))
    have hfac : F = pullbackSeq (ContinuousMap.fst : C(X × Y, X)) s * G := by
      ext n ⟨x, y⟩
      change F n (x, y) = ((Real.sqrt ‖(F n).curry x‖ : ℝ) : ℂ) *
        (if ‖(F n).curry x‖ = 0 then 0 else F n (x, y) / ((Real.sqrt ‖(F n).curry x‖ : ℝ) : ℂ))
      by_cases h0 : ‖(F n).curry x‖ = 0
      · rw [if_pos h0, mul_zero]
        have : ‖F n (x, y)‖ ≤ 0 := h0 ▸ ContinuousMap.norm_coe_le_norm ((F n).curry x) y
        exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
      · rw [if_neg h0, mul_div_cancel₀]
        rw [Complex.ofReal_ne_zero]
        exact (Real.sqrt_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).ne'
    rw [hfac]
    change Ideal.Quotient.mk (fibreIdeal X Y ω χ) (ultrapowerMk (X × Y) ω _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨ultrapowerMk X ω s, hχs, rfl⟩)
  · rintro rfl
    apply le_antisymm
    · refine csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
        ⟨0, map_zero _, norm_zero.symm⟩
    · exact le_csInf ⟨0, 0, map_zero _, norm_zero.symm⟩
        (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)

/-- `fibreMapY` is an isometry `C(Y)_ω → Fibre X Y ω χ`. -/
theorem fibreNorm_fibreMapY {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (g : UltrapowerC Y ω) :
    fibreNorm (fibreMapY X Y ω χ g) = ultrapowerNorm g := by
  rcases ultrapowerMkGen_surjective ω g with ⟨f, rfl⟩
  rcases exists_tendsto_norm_ultrapower ω f with ⟨L, _, hL⟩
  dsimp only [ultrapowerNorm]
  rw [ultrapowerNormGen_eq_lim ω f hL]
  have hmap : fibreMapY X Y ω χ (ultrapowerMk Y ω f) =
      fibreMk X Y ω χ (pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) f) := rfl
  rw [hmap]
  have hcomplex := fibreNorm_eq_chi_sliceNorm ω χ
    (pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) f)
  have hslice_eq : ultrapowerMk X ω
      (sliceNormSeq (pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) f)) =
      algebraMap ℂ (UltrapowerC X ω) (L : ℂ) := by
    rw [← sub_eq_zero, ← AlgHom.commutes (ultrapowerMk X ω), ← map_sub, ultrapowerMkGen_eq_zero_iff]
    have hpt : ∀ n (x : X),
        ((pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) f) n).curry x = f n :=
      fun _ _ => ContinuousMap.ext fun _ => rfl
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hL)
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
    change ‖(((‖((pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) f) n).curry x‖ : ℝ) : ℂ) -
      (L : ℂ))‖ ≤ ‖‖f n‖ - L‖
    rw [hpt n x, ← Complex.ofReal_sub, Complex.norm_real]
  rw [hslice_eq, AlgHom.commutes] at hcomplex
  exact Complex.ofReal_injective hcomplex

/-- Part (2): At every sequence character, `fibreMapY` is bijective. -/
theorem sequence_char_bijective {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (ω : Ultrafilter ℕ)
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (hseq : IsSequenceCharacter χ) :
    Function.Bijective (fibreMapY X Y ω χ) := by
  constructor
  · intro g₁ g₂ h
    have h0 : fibreMapY X Y ω χ (g₁ - g₂) = 0 := by rw [map_sub, h, sub_self]
    have hn : ultrapowerNorm (g₁ - g₂) = 0 := by
      rw [← fibreNorm_fibreMapY ω χ (g₁ - g₂), h0]
      exact (fibreNorm_eq_zero_iff ω χ 0).mpr rfl
    exact sub_eq_zero.mp ((ultrapowerNormGen_eq_zero_iff (g₁ - g₂)).mp hn)
  · intro b
    rcases hseq with ⟨x, hx⟩
    rcases fibreMk_surjective ω χ b with ⟨F, rfl⟩
    let g : ℕ →ᵇ C(Y, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => (F n).curry (x n)) continuous_of_discreteTopology ‖F‖
      (fun n => ((ContinuousMap.norm_le _ (norm_nonneg (F n))).mpr fun y =>
        ContinuousMap.norm_coe_le_norm (F n) (x n, y)).trans
        (BoundedContinuousFunction.norm_coe_le_norm F n))
    refine ⟨ultrapowerMk Y ω g, ?_⟩
    have hH : fibreMk X Y ω χ (pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) g - F) = 0 := by
      rw [← fibreNorm_eq_zero_iff ω χ]
      have hslice0 : ∀ n,
          sliceNormSeq (pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) g - F) n (x n) = 0 := by
        intro n
        change ((‖((pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) g - F) n).curry
            (x n)‖ : ℝ) : ℂ) = 0
        have : ((pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) g - F) n).curry (x n) = 0 := by
          ext y; change (F n).curry (x n) y - F n (x n, y) = 0; exact sub_self _
        rw [this, norm_zero, Complex.ofReal_zero]
      have ht := hx (sliceNormSeq (pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) g - F))
      simp_rw [hslice0] at ht
      have hχ0 : χ (ultrapowerMk X ω
          (sliceNormSeq (pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) g - F))) = 0 :=
        (tendsto_nhds_unique ht tendsto_const_nhds)
      have hnorm := fibreNorm_eq_chi_sliceNorm ω χ
        (pullbackSeq (ContinuousMap.snd : C(X × Y, Y)) g - F)
      rw [hχ0] at hnorm
      exact Complex.ofReal_injective (hnorm.trans Complex.ofReal_zero.symm)
    rw [map_sub, sub_eq_zero] at hH
    exact hH

/-! ### Section 3: Part (3) Fubini Character on `OnePoint ℕ` -/

lemma freeUltrafilter_mem_ne {ω : Ultrafilter ℕ} (hω : IsFreeUltrafilter ω) (m : ℕ) :
    {n : ℕ | n ≠ m} ∈ (ω : Filter ℕ) := by
  by_contra h
  have hmem : ({m} : Set ℕ) ∈ (ω : Filter ℕ) := by
    have := (Ultrafilter.compl_mem_iff_notMem.mpr h)
    simpa [Set.compl_def] using this
  have hle : (ω : Filter ℕ) ≤ pure m := Filter.le_pure_iff.mpr hmem
  have hge : pure m ≤ (ω : Filter ℕ) := fun s hs => by
    rcases (ω : Filter ℕ).nonempty_of_mem (Filter.inter_mem hs hmem) with ⟨k, hk1, hk2⟩
    rw [Set.mem_singleton_iff.mp hk2] at hk1
    exact hk1
  exact hω m (le_antisymm hle hge)

lemma freeUltrafilter_mem_ge {ω : Ultrafilter ℕ} (hω : IsFreeUltrafilter ω) (m : ℕ) :
    {n : ℕ | m ≤ n} ∈ (ω : Filter ℕ) := by
  induction m with
  | zero => exact Filter.univ_mem' (fun _ => Nat.zero_le _)
  | succ m ih =>
    filter_upwards [ih, freeUltrafilter_mem_ne hω m] with n h1 h2
    omega

lemma mem_fubiniUltrafilter_iff (η ω : Ultrafilter ℕ) (A : Set (ℕ × ℕ)) :
    A ∈ (fubiniUltrafilter η ω : Filter (ℕ × ℕ)) ↔
      {m : ℕ | {n : ℕ | (m, n) ∈ A} ∈ (ω : Filter ℕ)} ∈ (η : Filter ℕ) := by
  change A ∈ Filter.bind (η : Filter ℕ) (fun m => (ω.map (fun n => (m, n)) : Filter (ℕ × ℕ))) ↔ _
  rw [Filter.mem_bind']
  rfl

/-- Helper: indicator of a finite subset of `ℕ` extends continuously by `0` at `∞`
on `OnePoint ℕ`. -/
def onePointFinInd (P : ℕ → Prop) [DecidablePred P] (hfin : {m : ℕ | P m}.Finite) :
    C(OnePoint ℕ, ℂ) where
  toFun z := match z with
    | Option.none => 0
    | Option.some m => if P m then 1 else 0
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    cases z with
    | infty =>
      let S : Set (OnePoint ℕ) := ((↑) : ℕ → OnePoint ℕ) '' {m : ℕ | P m}
      have hS_closed : IsClosed S := (hfin.image _).isClosed
      have hopen : IsOpen Sᶜ := hS_closed.isOpen_compl
      have hmem : (∞ : OnePoint ℕ) ∈ Sᶜ := OnePoint.infty_notMem_image_coe
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hopen.mem_nhds hmem] with w hw
      cases w with
      | infty => rfl
      | coe m =>
        have hnot : ¬ P m := fun hm => hw ⟨m, hm, rfl⟩
        exact (if_neg hnot).symm
    | coe m =>
      have hopen : IsOpen ({(m : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
        have : ({(m : OnePoint ℕ)} : Set (OnePoint ℕ)) = ((↑) : ℕ → OnePoint ℕ) '' {m} := by
          simp
        rw [this]
        exact OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)
      refine (continuousAt_const (y := if P m then (1 : ℂ) else 0)).congr ?_
      filter_upwards [hopen.mem_nhds rfl] with w hw
      rw [Set.mem_singleton_iff.mp hw]

lemma norm_onePointFinInd_le (P : ℕ → Prop) [DecidablePred P] (hfin : {m : ℕ | P m}.Finite) :
    ‖onePointFinInd P hfin‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun z => ?_
  cases z with
  | infty => simp [onePointFinInd]
  | coe m =>
    change ‖if P m then (1 : ℂ) else 0‖ ≤ 1
    split_ifs <;> simp

/-- The Fubini character `f ↦ lim_{(m, n) → η ⊗ ω} f_n(m)` on `C(OnePoint ℕ)_ω`. -/
def fubiniCharSeq (η ω : Ultrafilter ℕ) : (ℕ →ᵇ C(OnePoint ℕ, ℂ)) →ₐ[ℂ] ℂ where
  toFun f := limUnder (fubiniUltrafilter η ω : Filter (ℕ × ℕ))
    (fun p : ℕ × ℕ => f p.2 (p.1 : OnePoint ℕ))
  map_one' := by
    have : (fun p : ℕ × ℕ => (1 : ℕ →ᵇ C(OnePoint ℕ, ℂ)) p.2 (p.1 : OnePoint ℕ)) = fun _ => 1 :=
      rfl
    rw [this]
    exact tendsto_const_nhds.limUnder_eq
  map_mul' f g := by
    rcases exists_tendsto_of_bounded_complex (fubiniUltrafilter η ω)
        (fun p : ℕ × ℕ => f p.2 (p.1 : OnePoint ℕ)) ‖f‖
        (fun p => (ContinuousMap.norm_coe_le_norm (f p.2) _).trans
          (BoundedContinuousFunction.norm_coe_le_norm f p.2)) with ⟨zf, _, hzf⟩
    rcases exists_tendsto_of_bounded_complex (fubiniUltrafilter η ω)
        (fun p : ℕ × ℕ => g p.2 (p.1 : OnePoint ℕ)) ‖g‖
        (fun p => (ContinuousMap.norm_coe_le_norm (g p.2) _).trans
          (BoundedContinuousFunction.norm_coe_le_norm g p.2)) with ⟨zg, _, hzg⟩
    rw [hzf.limUnder_eq, hzg.limUnder_eq]
    exact (hzf.mul hzg).limUnder_eq
  map_zero' := by
    have : (fun p : ℕ × ℕ => (0 : ℕ →ᵇ C(OnePoint ℕ, ℂ)) p.2 (p.1 : OnePoint ℕ)) = fun _ => 0 :=
      rfl
    rw [this]
    exact tendsto_const_nhds.limUnder_eq
  map_add' f g := by
    rcases exists_tendsto_of_bounded_complex (fubiniUltrafilter η ω)
        (fun p : ℕ × ℕ => f p.2 (p.1 : OnePoint ℕ)) ‖f‖
        (fun p => (ContinuousMap.norm_coe_le_norm (f p.2) _).trans
          (BoundedContinuousFunction.norm_coe_le_norm f p.2)) with ⟨zf, _, hzf⟩
    rcases exists_tendsto_of_bounded_complex (fubiniUltrafilter η ω)
        (fun p : ℕ × ℕ => g p.2 (p.1 : OnePoint ℕ)) ‖g‖
        (fun p => (ContinuousMap.norm_coe_le_norm (g p.2) _).trans
          (BoundedContinuousFunction.norm_coe_le_norm g p.2)) with ⟨zg, _, hzg⟩
    rw [hzf.limUnder_eq, hzg.limUnder_eq]
    exact (hzf.add hzg).limUnder_eq
  commutes' c := by
    have : (fun p : ℕ × ℕ => (algebraMap ℂ (ℕ →ᵇ C(OnePoint ℕ, ℂ)) c) p.2 (p.1 : OnePoint ℕ)) =
        fun _ => c := by
      funext p; simp [Algebra.algebraMap_eq_smul_one]
    rw [this]
    exact tendsto_const_nhds.limUnder_eq

def fubiniChar (η ω : Ultrafilter ℕ) : UltrapowerC (OnePoint ℕ) ω →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (nullIdealGen (OnePoint ℕ) ℕ ω) (fubiniCharSeq η ω) fun f hf => by
    have h0 : Tendsto (fun n => ‖f n‖) (ω : Filter ℕ) (nhds 0) :=
      (mem_nullIdealGen_iff ω f).mp hf
    have ht : Tendsto (fun p : ℕ × ℕ => f p.2 (p.1 : OnePoint ℕ))
        (fubiniUltrafilter η ω : Filter (ℕ × ℕ)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hA : {n : ℕ | ‖f n‖ < ε} ∈ (ω : Filter ℕ) := h0.eventually (gt_mem_nhds hε)
      change {p : ℕ × ℕ | dist ‖f p.2 (p.1 : OnePoint ℕ)‖ 0 < ε} ∈
        (fubiniUltrafilter η ω : Filter (ℕ × ℕ))
      rw [mem_fubiniUltrafilter_iff]
      refine Filter.univ_mem' fun m => ?_
      filter_upwards [hA] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact (ContinuousMap.norm_coe_le_norm (f n) _).trans_lt hn
    exact ht.limUnder_eq

lemma fubiniChar_tendsto (η ω : Ultrafilter ℕ) (f : ℕ →ᵇ C(OnePoint ℕ, ℂ)) :
    Tendsto (fun p : ℕ × ℕ => f p.2 (p.1 : OnePoint ℕ))
      (fubiniUltrafilter η ω : Filter (ℕ × ℕ))
      (nhds (fubiniChar η ω (ultrapowerMk (OnePoint ℕ) ω f))) := by
  rcases exists_tendsto_of_bounded_complex (fubiniUltrafilter η ω)
      (fun p : ℕ × ℕ => f p.2 (p.1 : OnePoint ℕ)) ‖f‖
      (fun p => (ContinuousMap.norm_coe_le_norm (f p.2) _).trans
        (BoundedContinuousFunction.norm_coe_le_norm f p.2)) with ⟨z, _, hz⟩
  have hEq : fubiniChar η ω (ultrapowerMk (OnePoint ℕ) ω f) = z := hz.limUnder_eq
  rw [hEq]
  exact hz

lemma not_isSequenceCharacter_fubiniChar {ω η : Ultrafilter ℕ}
    (hω : IsFreeUltrafilter ω) (hη : IsFreeUltrafilter η) :
    ¬ IsSequenceCharacter (fubiniChar η ω) := by
  rintro ⟨x, hx⟩
  by_cases hinf : {n : ℕ | x n = ∞} ∈ (ω : Filter ℕ)
  · let f : ℕ →ᵇ C(OnePoint ℕ, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => onePointFinInd (fun m => m ≤ n) (Set.finite_le_nat n))
      continuous_of_discreteTopology 1
      (fun n => norm_onePointFinInd_le _ _)
    have hχ1 : fubiniChar η ω (ultrapowerMk (OnePoint ℕ) ω f) = 1 := by
      have h1 : Tendsto (fun p : ℕ × ℕ => f p.2 (p.1 : OnePoint ℕ))
          (fubiniUltrafilter η ω : Filter (ℕ × ℕ)) (nhds 1) := by
        refine tendsto_const_nhds.congr' ?_
        change {p : ℕ × ℕ | (1 : ℂ) = f p.2 (p.1 : OnePoint ℕ)} ∈
          (fubiniUltrafilter η ω : Filter (ℕ × ℕ))
        rw [mem_fubiniUltrafilter_iff]
        refine Filter.univ_mem' fun m => ?_
        filter_upwards [freeUltrafilter_mem_ge hω m] with n hn
        change (1 : ℂ) = if m ≤ n then 1 else 0
        rw [if_pos hn]
      exact tendsto_nhds_unique (fubiniChar_tendsto η ω f) h1
    have h0 : Tendsto (fun n => f n (x n)) (ω : Filter ℕ) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hinf] with n hn
      rw [hn]; rfl
    have heq := tendsto_nhds_unique (hx f) h0
    rw [hχ1] at heq
    exact one_ne_zero heq
  · have hfin_set : {n : ℕ | x n ≠ ∞} ∈ (ω : Filter ℕ) :=
      Ultrafilter.compl_mem_iff_notMem.mpr hinf
    let k : ℕ → ℕ := fun n => match x n with | Option.none => 0 | Option.some m => m
    have hxk : ∀ n, x n ≠ ∞ → x n = (k n : OnePoint ℕ) := fun n hn => by
      cases h : x n with
      | infty => exact absurd h hn
      | coe m => simp [k, h]
    by_cases hbd : ∃ m₀ : ℕ, {n : ℕ | x n = (m₀ : OnePoint ℕ)} ∈ (ω : Filter ℕ)
    · rcases hbd with ⟨m₀, hm₀⟩
      let f : ℕ →ᵇ C(OnePoint ℕ, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun _ => onePointFinInd (fun m => m = m₀) (Set.finite_singleton m₀))
        continuous_of_discreteTopology 1
        (fun _ => norm_onePointFinInd_le _ _)
      have hχ0 : fubiniChar η ω (ultrapowerMk (OnePoint ℕ) ω f) = 0 := by
        have h0 : Tendsto (fun p : ℕ × ℕ => f p.2 (p.1 : OnePoint ℕ))
            (fubiniUltrafilter η ω : Filter (ℕ × ℕ)) (nhds 0) := by
          refine tendsto_const_nhds.congr' ?_
          change {p : ℕ × ℕ | (0 : ℂ) = f p.2 (p.1 : OnePoint ℕ)} ∈
            (fubiniUltrafilter η ω : Filter (ℕ × ℕ))
          rw [mem_fubiniUltrafilter_iff]
          filter_upwards [freeUltrafilter_mem_ne hη m₀] with m hm
          refine Filter.univ_mem' fun n => ?_
          change (0 : ℂ) = if m = m₀ then 1 else 0
          rw [if_neg hm]
        exact tendsto_nhds_unique (fubiniChar_tendsto η ω f) h0
      have h1 : Tendsto (fun n => f n (x n)) (ω : Filter ℕ) (nhds 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hm₀] with n hn
        rw [hn]
        change (1 : ℂ) = if m₀ = m₀ then 1 else 0
        rw [if_pos rfl]
      have heq := tendsto_nhds_unique (hx f) h1
      rw [hχ0] at heq
      exact zero_ne_one heq
    · push Not at hbd
      have hgt : ∀ m : ℕ, {n : ℕ | m < k n} ∈ (ω : Filter ℕ) := by
        intro m
        induction m with
        | zero =>
          filter_upwards [hfin_set, Ultrafilter.compl_mem_iff_notMem.mpr (hbd 0)] with n hn hne
          have hxn := hxk n hn
          have hk0 : k n ≠ 0 := fun h => hne (hxn.trans (by rw [h]))
          omega
        | succ m ih =>
          filter_upwards [ih, hfin_set,
            Ultrafilter.compl_mem_iff_notMem.mpr (hbd (m + 1))] with n h1 hn hne
          have hxn := hxk n hn
          have hkm : k n ≠ m + 1 := fun h => hne (hxn.trans (by rw [h]))
          omega
      let f : ℕ →ᵇ C(OnePoint ℕ, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun n => onePointFinInd (fun m => m < k n) (Set.finite_lt_nat (k n)))
        continuous_of_discreteTopology 1
        (fun n => norm_onePointFinInd_le _ _)
      have hχ1 : fubiniChar η ω (ultrapowerMk (OnePoint ℕ) ω f) = 1 := by
        have h1 : Tendsto (fun p : ℕ × ℕ => f p.2 (p.1 : OnePoint ℕ))
            (fubiniUltrafilter η ω : Filter (ℕ × ℕ)) (nhds 1) := by
          refine tendsto_const_nhds.congr' ?_
          change {p : ℕ × ℕ | (1 : ℂ) = f p.2 (p.1 : OnePoint ℕ)} ∈
            (fubiniUltrafilter η ω : Filter (ℕ × ℕ))
          rw [mem_fubiniUltrafilter_iff]
          refine Filter.univ_mem' fun m => ?_
          filter_upwards [hgt m] with n hn
          change (1 : ℂ) = if m < k n then 1 else 0
          rw [if_pos hn]
        exact tendsto_nhds_unique (fubiniChar_tendsto η ω f) h1
      have h0 : Tendsto (fun n => f n (x n)) (ω : Filter ℕ) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hfin_set] with n hn
        rw [hxk n hn]
        change (0 : ℂ) = if k n < k n then 1 else 0
        rw [if_neg (lt_irrefl _)]
      have heq := tendsto_nhds_unique (hx f) h0
      rw [hχ1] at heq
      exact one_ne_zero heq

/-- Helper: in an infinite Hausdorff space, there exists a sequence of pairwise disjoint open
sets `U k` with points `y k ∈ U k`. -/
lemma exists_pairwise_disjoint_open_of_infinite {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [Infinite Y] :
    ∃ (y : ℕ → Y) (U : ℕ → Set Y),
      (∀ k, IsOpen (U k)) ∧ (∀ k, y k ∈ U k) ∧ Pairwise (Function.onFun Disjoint U) := by
  classical
  have hstep : ∀ W : Set Y, IsOpen W → W.Infinite →
      ∃ (y : Y) (U W' : Set Y), IsOpen U ∧ y ∈ U ∧ U ⊆ W ∧
        IsOpen W' ∧ W'.Infinite ∧ W' ⊆ W ∧ Disjoint U W' := by
    intro W hW hWinf
    rcases hWinf.exists_subset_card_eq 2 with ⟨s, hsW, hscard⟩
    rcases Finset.card_eq_two.mp hscard with ⟨a, b, hab, hs_eq⟩
    have ha : a ∈ W := hsW (by rw [hs_eq]; exact Finset.mem_insert_self _ _)
    have hb : b ∈ W := hsW (by
      rw [hs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases t2_separation hab with ⟨Ua, Ub, hUa, hUb, haUa, hbUb, hdisj⟩
    let Va := Ua ∩ W
    let Vb := Ub ∩ W
    have hVa : IsOpen Va := hUa.inter hW
    have hVb : IsOpen Vb := hUb.inter hW
    have hdisjV : Disjoint Va Vb := hdisj.mono Set.inter_subset_left Set.inter_subset_left
    by_cases hinf : (W \ closure Va).Infinite
    · refine ⟨a, Va, W \ closure Va, hVa, ⟨haUa, ha⟩, Set.inter_subset_right,
        hW.sdiff isClosed_closure, hinf, Set.sdiff_subset, ?_⟩
      exact Set.disjoint_left.mpr fun x hx1 hx2 => hx2.2 (subset_closure hx1)
    · have hfin : (W \ closure Va).Finite := Set.not_infinite.mp hinf
      have hVb_sub : Vb ⊆ W \ closure Va := fun x hx =>
        ⟨hx.2, fun hxcl => by
          rcases mem_closure_iff.mp hxcl Vb hVb hx with ⟨z, hz1, hz2⟩
          exact hdisjV.le_bot ⟨hz2, hz1⟩⟩
      have hVb_fin : Vb.Finite := hfin.subset hVb_sub
      refine ⟨b, Vb, W \ Vb, hVb, ⟨hbUb, hb⟩, Set.inter_subset_right,
        hW.sdiff hVb_fin.isClosed, hWinf.sdiff hVb_fin, Set.sdiff_subset,
        disjoint_sdiff_self_right⟩
  let step : {W : Set Y // IsOpen W ∧ W.Infinite} →
      Y × Set Y × {W : Set Y // IsOpen W ∧ W.Infinite} := fun W =>
    let h := hstep W.1 W.2.1 W.2.2
    (h.choose, h.choose_spec.choose,
      ⟨h.choose_spec.choose_spec.choose,
        h.choose_spec.choose_spec.choose_spec.2.2.2.1,
        h.choose_spec.choose_spec.choose_spec.2.2.2.2.1⟩)
  let seq : ℕ → {W : Set Y // IsOpen W ∧ W.Infinite} :=
    Nat.rec ⟨Set.univ, isOpen_univ, Set.infinite_univ⟩ (fun _ W => (step W).2.2)
  let y : ℕ → Y := fun k => (step (seq k)).1
  let U : ℕ → Set Y := fun k => (step (seq k)).2.1
  have hUopen : ∀ k, IsOpen (U k) := fun k =>
    (hstep (seq k).1 (seq k).2.1 (seq k).2.2).choose_spec.choose_spec.choose_spec.1
  have hyU : ∀ k, y k ∈ U k := fun k =>
    (hstep (seq k).1 (seq k).2.1 (seq k).2.2).choose_spec.choose_spec.choose_spec.2.1
  have hUsub : ∀ k, U k ⊆ (seq k).1 := fun k =>
    (hstep (seq k).1 (seq k).2.1 (seq k).2.2).choose_spec.choose_spec.choose_spec.2.2.1
  have hWsub : ∀ k, (seq (k + 1)).1 ⊆ (seq k).1 := fun k =>
    (hstep (seq k).1 (seq k).2.1 (seq k).2.2).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  have hUWdisj : ∀ k, Disjoint (U k) (seq (k + 1)).1 := fun k =>
    (hstep (seq k).1 (seq k).2.1 (seq k).2.2).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2
  have hseq_mono : ∀ {i j}, i ≤ j → (seq j).1 ⊆ (seq i).1 := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact (hWsub _).trans ih
  refine ⟨y, U, hUopen, hyU, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hUWdisj i).mono_right ((hUsub j).trans (hseq_mono hlt))
  · exact ((hUWdisj j).mono_right ((hUsub i).trans (hseq_mono hgt))).symm

/-- Part (3): Complete Fubini fibre theorem for `X = OnePoint ℕ`. -/
theorem part3_fubini (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (ω η : Ultrafilter ℕ) (hω : IsFreeUltrafilter ω) (hη : IsFreeUltrafilter η) :
    ∃ χ : UltrapowerC (OnePoint ℕ) ω →ₐ[ℂ] ℂ,
      ¬ IsSequenceCharacter χ ∧
      (∃ e : Fibre (OnePoint ℕ) Y ω χ ≃ₐ[ℂ]
          UltrapowerCGen Y (ℕ × ℕ) (fubiniUltrafilter η ω),
        (∀ b, ultrapowerNormGen (e b) = fibreNorm b) ∧
        (∀ (F : ℕ →ᵇ C(OnePoint ℕ × Y, ℂ)) (G : (ℕ × ℕ) →ᵇ C(Y, ℂ)),
          e (fibreMk (OnePoint ℕ) Y ω χ F) =
            ultrapowerMkGen Y (ℕ × ℕ) (fubiniUltrafilter η ω) G →
          e (fibreMk (OnePoint ℕ) Y ω χ (star F)) =
            ultrapowerMkGen Y (ℕ × ℕ) (fubiniUltrafilter η ω) (star G))) ∧
      (Infinite Y → ¬ Function.Surjective (fibreMapY (OnePoint ℕ) Y ω χ)) := by
  let V := fubiniUltrafilter η ω
  let χ := fubiniChar η ω
  refine ⟨χ, not_isSequenceCharacter_fubiniChar hω hη, ?_, ?_⟩
  · -- Build the isometric *-isomorphism `e`
    let Φ : (ℕ →ᵇ C(OnePoint ℕ × Y, ℂ)) →ₐ[ℂ] ((ℕ × ℕ) →ᵇ C(Y, ℂ)) :=
      { toFun := fun F => BoundedContinuousFunction.ofNormedAddCommGroup
          (fun p : ℕ × ℕ => (F p.2).curry (p.1 : OnePoint ℕ))
          continuous_of_discreteTopology ‖F‖
          (fun p => ((ContinuousMap.norm_le _ (norm_nonneg (F p.2))).mpr fun y =>
            ContinuousMap.norm_coe_le_norm (F p.2) ((p.1 : OnePoint ℕ), y)).trans
            (BoundedContinuousFunction.norm_coe_le_norm F p.2))
        map_one' := by ext p y; rfl
        map_mul' := fun _ _ => by ext p y; rfl
        map_zero' := by ext p y; rfl
        map_add' := fun _ _ => by ext p y; rfl
        commutes' := fun c => by ext p y; simp [Algebra.algebraMap_eq_smul_one] }
    have hΦ_norm : ∀ F : ℕ →ᵇ C(OnePoint ℕ × Y, ℂ),
        ultrapowerNormGen (ultrapowerMkGen Y (ℕ × ℕ) V (Φ F)) =
          fibreNorm (fibreMk (OnePoint ℕ) Y ω χ F) := by
      intro F
      have htC := fubiniChar_tendsto η ω (sliceNormSeq F)
      rw [← fibreNorm_eq_chi_sliceNorm ω χ F] at htC
      have htR : Tendsto (fun p : ℕ × ℕ => ‖Φ F p‖) (V : Filter (ℕ × ℕ))
          (nhds (fibreNorm (fibreMk (OnePoint ℕ) Y ω χ F))) := by
        have hre : Tendsto (fun p : ℕ × ℕ => (sliceNormSeq F p.2 (p.1 : OnePoint ℕ)).re)
            (V : Filter (ℕ × ℕ)) (nhds (fibreNorm (fibreMk (OnePoint ℕ) Y ω χ F))) := by
          have := Complex.continuous_re.continuousAt.tendsto.comp htC
          simpa only [Function.comp_def, Complex.ofReal_re] using this
        exact hre.congr fun p => by simp [Φ, sliceNormSeq, sliceNormMap]
      exact ultrapowerNormGen_eq_lim V (Φ F) htR
    have hΦ_lift_null : ∀ F ∈ nullIdealGen (OnePoint ℕ × Y) ℕ ω,
        ultrapowerMkGen Y (ℕ × ℕ) V (Φ F) = 0 := by
      intro F hF
      have h0 : fibreMk (OnePoint ℕ) Y ω χ F = 0 := by
        change fibreQuotMk (OnePoint ℕ) Y ω χ (ultrapowerMk (OnePoint ℕ × Y) ω F) = 0
        have : ultrapowerMk (OnePoint ℕ × Y) ω F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hF
        rw [this, map_zero]
      rw [← ultrapowerNormGen_eq_zero_iff, hΦ_norm, h0]
      exact (fibreNorm_eq_zero_iff ω χ 0).mpr rfl
    let e₁ : UltrapowerC (OnePoint ℕ × Y) ω →ₐ[ℂ] UltrapowerCGen Y (ℕ × ℕ) V :=
      Ideal.Quotient.liftₐ (nullIdealGen (OnePoint ℕ × Y) ℕ ω)
        ((ultrapowerMkGen Y (ℕ × ℕ) V).comp Φ) hΦ_lift_null
    have he₁_lift_fibre : ∀ q ∈ fibreIdeal (OnePoint ℕ) Y ω χ, e₁ q = 0 := by
      intro q hq
      rcases ultrapowerMkGen_surjective ω q with ⟨F, rfl⟩
      have h0 : fibreMk (OnePoint ℕ) Y ω χ F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq
      change ultrapowerMkGen Y (ℕ × ℕ) V (Φ F) = 0
      rw [← ultrapowerNormGen_eq_zero_iff, hΦ_norm, h0]
      exact (fibreNorm_eq_zero_iff ω χ 0).mpr rfl
    let eHom : Fibre (OnePoint ℕ) Y ω χ →ₐ[ℂ] UltrapowerCGen Y (ℕ × ℕ) V :=
      Ideal.Quotient.liftₐ (fibreIdeal (OnePoint ℕ) Y ω χ) e₁ he₁_lift_fibre
    have heHom_mk : ∀ F, eHom (fibreMk (OnePoint ℕ) Y ω χ F) =
        ultrapowerMkGen Y (ℕ × ℕ) V (Φ F) := fun _ => rfl
    have heHom_norm : ∀ b, ultrapowerNormGen (eHom b) = fibreNorm b := by
      intro b
      rcases fibreMk_surjective ω χ b with ⟨F, rfl⟩
      exact hΦ_norm F
    have heHom_inj : Function.Injective eHom := by
      intro b₁ b₂ h
      have h0 : eHom (b₁ - b₂) = 0 := by rw [map_sub, h, sub_self]
      have hn : fibreNorm (b₁ - b₂) = 0 := by
        rw [← heHom_norm, h0]
        exact (ultrapowerNormGen_eq_zero_iff 0).mpr rfl
      exact sub_eq_zero.mp ((fibreNorm_eq_zero_iff ω χ _).mp hn)
    have heHom_surj : Function.Surjective eHom := by
      intro q
      rcases ultrapowerMkGen_surjective V q with ⟨G, rfl⟩
      have hF_cont : ∀ n : ℕ, Continuous (fun p : OnePoint ℕ × Y =>
          match p.1 with
          | Option.none => (0 : ℂ)
          | Option.some m => if m ≤ n then G (m, n) p.2 else 0) := by
        intro n
        rw [continuous_iff_continuousAt]
        intro ⟨z, y⟩
        cases z with
        | infty =>
          let S : Set (OnePoint ℕ) := ((↑) : ℕ → OnePoint ℕ) '' {m : ℕ | m ≤ n}
          have hopen : IsOpen (Sᶜ ×ˢ (Set.univ : Set Y)) :=
            (((Set.finite_le_nat n).image _).isClosed.isOpen_compl).prod isOpen_univ
          have hmem : ((∞ : OnePoint ℕ), y) ∈ Sᶜ ×ˢ (Set.univ : Set Y) :=
            ⟨OnePoint.infty_notMem_image_coe, trivial⟩
          refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          filter_upwards [hopen.mem_nhds hmem] with ⟨w, y'⟩ ⟨hw, _⟩
          cases w with
          | infty => rfl
          | coe m => exact (if_neg (fun hm => hw ⟨m, hm, rfl⟩)).symm
        | coe m =>
          have hopen : IsOpen (({(m : OnePoint ℕ)} : Set (OnePoint ℕ)) ×ˢ (Set.univ : Set Y)) := by
            have : ({(m : OnePoint ℕ)} : Set (OnePoint ℕ)) = ((↑) : ℕ → OnePoint ℕ) '' {m} := by
              simp
            rw [this]
            exact (OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)).prod isOpen_univ
          by_cases hmn : m ≤ n
          · refine ((G (m, n)).continuous.comp continuous_snd).continuousAt.congr ?_
            filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with ⟨w, y'⟩ ⟨hw, _⟩
            rw [Set.mem_singleton_iff.mp hw]
            exact (if_pos hmn).symm
          · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
            filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with ⟨w, y'⟩ ⟨hw, _⟩
            rw [Set.mem_singleton_iff.mp hw]
            exact (if_neg hmn).symm
      let F : ℕ →ᵇ C(OnePoint ℕ × Y, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun n => ⟨fun p => match p.1 with
          | Option.none => 0
          | Option.some m => if m ≤ n then G (m, n) p.2 else 0, hF_cont n⟩)
        continuous_of_discreteTopology ‖G‖
        (fun n => (ContinuousMap.norm_le _ (norm_nonneg G)).mpr fun p => by
          rcases p with ⟨z, y⟩
          rw [ContinuousMap.coe_mk]
          cases z with
          | infty => simp
          | coe m =>
            change ‖if m ≤ n then G (m, n) y else 0‖ ≤ ‖G‖
            split_ifs with hmn
            · exact (ContinuousMap.norm_coe_le_norm (G (m, n)) y).trans
                (BoundedContinuousFunction.norm_coe_le_norm G (m, n))
            · simp)
      refine ⟨fibreMk (OnePoint ℕ) Y ω χ F, ?_⟩
      rw [heHom_mk, ← sub_eq_zero, ← map_sub, ultrapowerMkGen_eq_zero_iff]
      refine tendsto_const_nhds.congr' ?_
      change {p : ℕ × ℕ | (0 : ℝ) = ‖(Φ F - G) p‖} ∈ (fubiniUltrafilter η ω : Filter (ℕ × ℕ))
      rw [mem_fubiniUltrafilter_iff]
      refine Filter.univ_mem' fun m => ?_
      filter_upwards [freeUltrafilter_mem_ge hω m] with n hmn
      have hEq : (Φ F - G) (m, n) = 0 := by
        ext y
        change (if m ≤ n then G (m, n) y else 0) - G (m, n) y = 0
        rw [if_pos hmn, sub_self]
      rw [hEq, norm_zero]
    let e := AlgEquiv.ofBijective eHom ⟨heHom_inj, heHom_surj⟩
    refine ⟨e, heHom_norm, fun F G hFG => ?_⟩
    change ultrapowerMkGen Y (ℕ × ℕ) V (Φ (star F)) = ultrapowerMkGen Y (ℕ × ℕ) V (star G)
    have hstar : Φ (star F) = star (Φ F) := by ext p y; rfl
    rw [hstar, ← sub_eq_zero, ← map_sub, ultrapowerMkGen_eq_zero_iff]
    have hdiff : Tendsto (fun p => ‖(Φ F - G) p‖) (V : Filter (ℕ × ℕ)) (nhds 0) :=
      (ultrapowerMkGen_eq_zero_iff V (Φ F - G)).mp (by rw [map_sub]; exact sub_eq_zero.mpr hFG)
    refine hdiff.congr fun p => ?_
    have heq : (star (Φ F) - star G) p = star ((Φ F - G) p) := by
      ext y; change star (Φ F p y) - star (G p y) = star (Φ F p y - G p y); rw [star_sub]
    rw [heq, norm_star]
  · -- Non-surjectivity of `fibreMapY` when `Infinite Y`
    intro hInf hsurj
    rcases @exists_pairwise_disjoint_open_of_infinite Y _ _ hInf with ⟨y, U, hUopen, hyU, hUdisj⟩
    have hury : ∀ m : ℕ, ∃ φ : C(Y, ℝ),
        Set.EqOn φ 0 (U m)ᶜ ∧ Set.EqOn φ 1 {y m} ∧ ∀ z, φ z ∈ Set.Icc (0 : ℝ) 1 := fun m =>
      exists_continuous_zero_one_of_isClosed (hUopen m).isClosed_compl isClosed_singleton
        (Set.disjoint_singleton_right.mpr (Set.notMem_compl_iff.mpr (hyU m)))
    choose φ hφ0 hφ1 hφ01 using hury
    let φC : ℕ → C(Y, ℂ) := fun m =>
      ⟨fun z => ((φ m z : ℝ) : ℂ), Complex.continuous_ofReal.comp (φ m).continuous⟩
    have hφC_bd : ∀ m, ‖φC m‖ ≤ 1 := fun m =>
      (ContinuousMap.norm_le _ zero_le_one).mpr fun z => by
        rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hφ01 m z).1]
        exact (hφ01 m z).2
    -- Build `F ∈ ℓ∞(ℕ, C(OnePoint ℕ × Y, ℂ))` with `F_n(m, y) = φ_m(y)` for `m ≤ n`
    have hF_cont : ∀ n : ℕ, Continuous (fun p : OnePoint ℕ × Y =>
        match p.1 with
        | Option.none => (0 : ℂ)
        | Option.some m => if m ≤ n then φC m p.2 else 0) := by
      intro n
      rw [continuous_iff_continuousAt]
      intro ⟨z, y₀⟩
      cases z with
      | infty =>
        let S : Set (OnePoint ℕ) := ((↑) : ℕ → OnePoint ℕ) '' {m : ℕ | m ≤ n}
        have hopen : IsOpen (Sᶜ ×ˢ (Set.univ : Set Y)) :=
          (((Set.finite_le_nat n).image _).isClosed.isOpen_compl).prod isOpen_univ
        refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [hopen.mem_nhds ⟨OnePoint.infty_notMem_image_coe, trivial⟩] with
          ⟨w, y'⟩ ⟨hw, _⟩
        cases w with
        | infty => rfl
        | coe m => exact (if_neg (fun hm => hw ⟨m, hm, rfl⟩)).symm
      | coe m =>
        have hopen : IsOpen (({(m : OnePoint ℕ)} : Set (OnePoint ℕ)) ×ˢ (Set.univ : Set Y)) := by
          have : ({(m : OnePoint ℕ)} : Set (OnePoint ℕ)) = ((↑) : ℕ → OnePoint ℕ) '' {m} := by
            simp
          rw [this]
          exact (OnePoint.isOpen_image_coe.mpr (isOpen_discrete _)).prod isOpen_univ
        by_cases hmn : m ≤ n
        · refine ((φC m).continuous.comp continuous_snd).continuousAt.congr ?_
          filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with ⟨w, y'⟩ ⟨hw, _⟩
          rw [Set.mem_singleton_iff.mp hw]
          exact (if_pos hmn).symm
        · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          filter_upwards [hopen.mem_nhds ⟨rfl, trivial⟩] with ⟨w, y'⟩ ⟨hw, _⟩
          rw [Set.mem_singleton_iff.mp hw]
          exact (if_neg hmn).symm
    let F : ℕ →ᵇ C(OnePoint ℕ × Y, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => ⟨fun p => match p.1 with
        | Option.none => 0
        | Option.some m => if m ≤ n then φC m p.2 else 0, hF_cont n⟩)
      continuous_of_discreteTopology 1
      (fun n => (ContinuousMap.norm_le _ zero_le_one).mpr fun p => by
        rcases p with ⟨z, y₀⟩
        rw [ContinuousMap.coe_mk]
        cases z with
        | infty => simp
        | coe m =>
          change ‖if m ≤ n then φC m y₀ else 0‖ ≤ 1
          split_ifs with hmn
          · exact (ContinuousMap.norm_coe_le_norm (φC m) y₀).trans (hφC_bd m)
          · simp)
    rcases hsurj (fibreMk (OnePoint ℕ) Y ω χ F) with ⟨qg, hqg⟩
    rcases ultrapowerMkGen_surjective ω qg with ⟨g, rfl⟩
    let H : ℕ →ᵇ C(OnePoint ℕ × Y, ℂ) :=
      pullbackSeq (ContinuousMap.snd : C(OnePoint ℕ × Y, Y)) g - F
    have hH0 : fibreMk (OnePoint ℕ) Y ω χ H = 0 := by
      rw [map_sub, sub_eq_zero]; exact hqg
    have hχH0 : χ (ultrapowerMk (OnePoint ℕ) ω (sliceNormSeq H)) = 0 := by
      rw [← fibreNorm_eq_chi_sliceNorm ω χ H, hH0, (fibreNorm_eq_zero_iff ω χ 0).mpr rfl,
        Complex.ofReal_zero]
    have htH : Tendsto (fun p : ℕ × ℕ => sliceNormSeq H p.2 (p.1 : OnePoint ℕ))
        (V : Filter (ℕ × ℕ)) (nhds 0) := by
      have ht := fubiniChar_tendsto η ω (sliceNormSeq H)
      change Tendsto (fun p : ℕ × ℕ => sliceNormSeq H p.2 (p.1 : OnePoint ℕ))
        (V : Filter (ℕ × ℕ)) (nhds (χ (ultrapowerMk (OnePoint ℕ) ω (sliceNormSeq H)))) at ht
      rwa [hχH0] at ht
    have hlt : {p : ℕ × ℕ | ‖(H p.2).curry (p.1 : OnePoint ℕ)‖ < 1 / 4} ∈ (V : Filter (ℕ × ℕ)) := by
      have h := (Metric.tendsto_nhds.mp htH) (1 / 4) (by norm_num)
      filter_upwards [h] with p hp
      simpa [sliceNormSeq, sliceNormMap, Real.dist_eq, Complex.dist_eq,
        abs_of_nonneg (norm_nonneg _)] using hp
    rw [mem_fubiniUltrafilter_iff] at hlt
    have hB_ne : ({m : ℕ | {n : ℕ | ‖(H n).curry (m : OnePoint ℕ)‖ < 1 / 4} ∈
        (ω : Filter ℕ)}).Nonempty :=
      (η : Filter ℕ).nonempty_of_mem hlt
    rcases hB_ne with ⟨m₁, hm₁⟩
    have hB2 : ({m : ℕ | {n : ℕ | ‖(H n).curry (m : OnePoint ℕ)‖ < 1 / 4} ∈ (ω : Filter ℕ)} ∩
        {m : ℕ | m ≠ m₁}) ∈ (η : Filter ℕ) :=
      Filter.inter_mem hlt (freeUltrafilter_mem_ne hη m₁)
    rcases (η : Filter ℕ).nonempty_of_mem hB2 with ⟨m₂, hm₂, hne⟩
    have hA : ({n : ℕ | ‖(H n).curry (m₁ : OnePoint ℕ)‖ < 1 / 4} ∩
        {n : ℕ | ‖(H n).curry (m₂ : OnePoint ℕ)‖ < 1 / 4} ∩
        {n : ℕ | m₁ ≤ n} ∩ {n : ℕ | m₂ ≤ n}) ∈ (ω : Filter ℕ) :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hm₁ hm₂)
        (freeUltrafilter_mem_ge hω m₁)) (freeUltrafilter_mem_ge hω m₂)
    rcases (ω : Filter ℕ).nonempty_of_mem hA with ⟨n, ⟨⟨⟨h1, h2⟩, hn1⟩, hn2⟩⟩
    have hdiff1 : ‖g n (y m₁) - φC m₁ (y m₁)‖ < 1 / 4 := by
      have : ((H n).curry (m₁ : OnePoint ℕ)) (y m₁) = g n (y m₁) - φC m₁ (y m₁) := by
        change g n (y m₁) - (if m₁ ≤ n then φC m₁ (y m₁) else 0) = g n (y m₁) - φC m₁ (y m₁)
        rw [if_pos (Set.mem_ofPred_eq.mp hn1)]
      rw [← this]
      exact (ContinuousMap.norm_coe_le_norm _ _).trans_lt h1
    have hdiff2 : ‖g n (y m₁) - φC m₂ (y m₁)‖ < 1 / 4 := by
      have : ((H n).curry (m₂ : OnePoint ℕ)) (y m₁) = g n (y m₁) - φC m₂ (y m₁) := by
        change g n (y m₁) - (if m₂ ≤ n then φC m₂ (y m₁) else 0) = g n (y m₁) - φC m₂ (y m₁)
        rw [if_pos (Set.mem_ofPred_eq.mp hn2)]
      rw [← this]
      exact (ContinuousMap.norm_coe_le_norm _ _).trans_lt h2
    have hv1 : φC m₁ (y m₁) = 1 := by
      change ((φ m₁ (y m₁) : ℝ) : ℂ) = 1
      rw [hφ1 m₁ (Set.mem_singleton _)]; simp
    have hv2 : φC m₂ (y m₁) = 0 := by
      change ((φ m₂ (y m₁) : ℝ) : ℂ) = 0
      have hnot : y m₁ ∉ U m₂ := fun hmem => (hUdisj hne.symm).le_bot ⟨hyU m₁, hmem⟩
      rw [hφ0 m₂ hnot]; simp
    have htri : ‖(1 : ℂ)‖ < 1 / 2 := by
      calc ‖(1 : ℂ)‖ = ‖(g n (y m₁) - 0) - (g n (y m₁) - 1)‖ := by ring_nf
        _ ≤ ‖g n (y m₁) - 0‖ + ‖g n (y m₁) - 1‖ := norm_sub_le _ _
        _ = ‖g n (y m₁) - φC m₂ (y m₁)‖ + ‖g n (y m₁) - φC m₁ (y m₁)‖ := by rw [hv1, hv2]
        _ < 1 / 4 + 1 / 4 := add_lt_add hdiff2 hdiff1
        _ = 1 / 2 := by norm_num
    rw [norm_one] at htri
    norm_num at htri


/-! ### Section 4: Kuhn's Cubical Sperner Lemma and Poincaré–Miranda -/


/-- Grid points `{0, ..., N}^n`. -/
abbrev Grid (n N : ℕ) := Fin n → Fin (N + 1)

/-- Base corners `{0, ..., N - 1}^n` of unit subcubes. -/
abbrev Corner (n N : ℕ) := Fin n → Fin N

/-- A Kuhn (Freudenthal) `n`-simplex in `{0, ..., N}^n`. -/
abbrev KuhnSimplex (n N : ℕ) := Corner n N × Equiv.Perm (Fin n)

/-- The `k`-th vertex (`0 ≤ k ≤ n`) of the Kuhn simplex `(v, π)`. -/
def kuhnVertex {n N : ℕ} (v : Corner n N) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Grid n N :=
  fun i => ⟨(v i).val + if (π.symm i).val < k.val then 1 else 0, by
    have hv := (v i).isLt
    split_ifs <;> omega⟩

/-- A Kuhn simplex is fully colored if its `n + 1` vertices take all `n + 1` colors. -/
def IsFullyColored {n N : ℕ} (c : Grid n N → Fin (n + 1)) (s : KuhnSimplex n N) : Prop :=
  Finset.univ.image (fun k : Fin (n + 1) => c (kuhnVertex s.1 s.2 k)) = Finset.univ

instance {n N : ℕ} (c : Grid n N → Fin (n + 1)) : DecidablePred (IsFullyColored c) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

/-- Boundary conditions (B0) and (B1) for a cubical Sperner coloring. -/
def IsCubicalSperner {n N : ℕ} (c : Grid n N → Fin (n + 1)) : Prop :=
  (∀ (x : Grid n N) (j : Fin n), (x j).val = 0 → (c x).val ≠ j.val + 1) ∧
  (∀ (x : Grid n N) (j : Fin n), (x j).val = N → 1 ≤ (c x).val ∧ (c x).val ≤ j.val + 1)

/-- A facet of a Kuhn `(n + 1)`-simplex is a door if its `n + 1` vertices carry colors `0..n`. -/
def IsDoor {n N : ℕ} (c : Grid (n + 1) N → Fin (n + 2))
    (f : KuhnSimplex (n + 1) N × Fin (n + 2)) : Prop :=
  (Finset.univ.erase f.2).image (fun m : Fin (n + 2) => c (kuhnVertex f.1.1 f.1.2 m)) =
    Finset.univ.erase (Fin.last (n + 1))

instance {n N : ℕ} (c : Grid (n + 1) N → Fin (n + 2)) : DecidablePred (IsDoor c) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

/-- Parity of the number of doors of a single Kuhn `(n + 1)`-simplex equals the parity of
whether it is fully colored. -/
lemma door_count_mod_two {n N : ℕ} (c : Grid (n + 1) N → Fin (n + 2))
    (s : KuhnSimplex (n + 1) N) :
    ((Finset.univ.filter (fun k : Fin (n + 2) => IsDoor c (s, k))).card : ZMod 2) =
      if IsFullyColored c s then 1 else 0 := by
  let g : Fin (n + 2) → Fin (n + 2) := fun k => c (kuhnVertex s.1 s.2 k)
  let top : Fin (n + 2) := Fin.last (n + 1)
  let T : Finset (Fin (n + 2)) := Finset.univ.erase top
  have hTcard : T.card = n + 1 := by
    simp [T, Finset.card_erase_of_mem]
  by_cases hfull : IsFullyColored c s
  · rw [if_pos hfull]
    have hsurj : Function.Surjective g := by
      intro y
      have hy : y ∈ Finset.univ.image g := by rw [hfull]; exact Finset.mem_univ y
      rcases Finset.mem_image.mp hy with ⟨k, _, hk⟩
      exact ⟨k, hk⟩
    have hinj : Function.Injective g := Finite.injective_iff_surjective.mpr hsurj
    rcases hsurj top with ⟨k₀, hk₀⟩
    have hfilt : Finset.univ.filter (fun k : Fin (n + 2) => IsDoor c (s, k)) = {k₀} := by
      ext k
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, IsDoor]
      constructor
      · intro hdoor
        by_contra hne
        have hmem : top ∈ (Finset.univ.erase k).image g :=
          Finset.mem_image.mpr ⟨k₀, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩, hk₀⟩
        change (Finset.univ.erase k).image g = T at hdoor
        rw [hdoor] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      · rintro rfl
        change (Finset.univ.erase k).image g = T
        ext y
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, T]
        constructor
        · rintro ⟨m, hm, rfl⟩
          exact fun h => hm (hinj (h.trans hk₀.symm))
        · intro hy
          rcases hsurj y with ⟨m, rfl⟩
          exact ⟨m, fun h => hy (by rw [h, hk₀]), rfl⟩
    rw [hfilt, Finset.card_singleton]
    simp
  · rw [if_neg hfull]
    by_cases hsub : T ⊆ Finset.univ.image g
    · have hnotTop : top ∉ Finset.univ.image g := by
        intro htop
        apply hfull
        ext y
        simp only [Finset.mem_univ, iff_true]
        by_cases hy : y = top
        · exact hy ▸ htop
        · exact hsub (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
      have himg : Finset.univ.image g = T := by
        apply Finset.Subset.antisymm _ hsub
        intro y hy
        exact Finset.mem_erase.mpr ⟨fun h => hnotTop (h ▸ hy), Finset.mem_univ y⟩
      -- By pigeonhole, there is a unique color y₀ hit twice and all others hit once.
      have hcard_lt : (Finset.univ.image g).card < (Finset.univ : Finset (Fin (n + 2))).card := by
        rw [himg, hTcard, Finset.card_fin]; omega
      rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
        (fun x _ => Finset.mem_image_of_mem g (Finset.mem_univ x)) with ⟨k₁, _, k₂, _, hne, heq⟩
      have hfilt : Finset.univ.filter (fun k : Fin (n + 2) => IsDoor c (s, k)) = {k₁, k₂} := by
        ext k
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_univ, true_and, IsDoor]
        constructor
        · intro hdoor
          change (Finset.univ.erase k).image g = T at hdoor
          by_contra hk
          push Not at hk
          -- Then k₁, k₂ ∈ univ.erase k and map to the same element, so image has card ≤ n!
          have hk₁ : k₁ ∈ Finset.univ.erase k :=
            Finset.mem_erase.mpr ⟨Ne.symm hk.1, Finset.mem_univ _⟩
          have hk₂ : k₂ ∈ Finset.univ.erase k :=
            Finset.mem_erase.mpr ⟨Ne.symm hk.2, Finset.mem_univ _⟩
          have hle : ((Finset.univ.erase k).image g).card ≤
              ((Finset.univ.erase k).erase k₂).card := by
            have hsub2 : (Finset.univ.erase k).image g ⊆
                ((Finset.univ.erase k).erase k₂).image g := by
              intro y hy
              rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
              by_cases hm2 : m = k₂
              · exact Finset.mem_image.mpr ⟨k₁, Finset.mem_erase.mpr ⟨hne, hk₁⟩, hm2 ▸ heq⟩
              · exact Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hm2, hm⟩, rfl⟩
            exact (Finset.card_le_card hsub2).trans Finset.card_image_le
          rw [hdoor, hTcard, Finset.card_erase_of_mem hk₂,
            Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin] at hle
          omega
        · rintro (rfl | rfl)
          · change (Finset.univ.erase k).image g = T
            apply Finset.Subset.antisymm
            · exact (Finset.image_subset_image (Finset.erase_subset _ _)).trans (by rw [himg])
            · intro y hy
              rw [← himg] at hy
              rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
              by_cases hm : m = k
              · exact Finset.mem_image.mpr
                  ⟨k₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, hm ▸ heq.symm⟩
              · exact Finset.mem_image.mpr
                  ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩, rfl⟩
          · change (Finset.univ.erase k).image g = T
            apply Finset.Subset.antisymm
            · exact (Finset.image_subset_image (Finset.erase_subset _ _)).trans (by rw [himg])
            · intro y hy
              rw [← himg] at hy
              rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
              by_cases hm : m = k
              · exact Finset.mem_image.mpr
                  ⟨k₁, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hm ▸ heq⟩
              · exact Finset.mem_image.mpr
                  ⟨m, Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩, rfl⟩
      rw [hfilt, Finset.card_pair hne]
      decide
    · have hfilt : Finset.univ.filter (fun k : Fin (n + 2) => IsDoor c (s, k)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro k _ hdoor
        apply hsub
        dsimp only [T]
        rw [← hdoor]
        exact Finset.image_subset_image (Finset.erase_subset _ _)
      rw [hfilt, Finset.card_empty]
      simp

/-- A finite set admitting a fixed-point-free involution has even cardinality (0 in `ZMod 2`). -/
lemma card_zmod2_eq_zero_of_involution {α : Type*} [DecidableEq α] (S : Finset α)
    (τ : α → α) (hmem : ∀ x ∈ S, τ x ∈ S) (hinv : ∀ x ∈ S, τ (τ x) = x)
    (hfix : ∀ x ∈ S, τ x ≠ x) : (S.card : ZMod 2) = 0 := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · rcases hne with ⟨a, ha⟩
      let S' := (S.erase (τ a)).erase a
      have hτa : τ a ∈ S := hmem a ha
      have hne_a : τ a ≠ a := hfix a ha
      have hsub : S' ⊂ S := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun h => ?_⟩
        have : a ∈ S' := h ▸ ha
        exact (Finset.mem_erase.mp this).1 rfl
      have hmem' : ∀ x ∈ S', τ x ∈ S' := by
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem x hx2.2⟩⟩
        · intro h; exact hx2.1 (by rw [← hinv x hx2.2, h])
        · intro h; exact hx1.1 (by rw [← hinv x hx2.2, h, hinv a ha])
      have hcard' : (S'.card : ZMod 2) = 0 :=
        ih S' hsub hmem' (fun x hx => hinv x (hsub.1 hx)) (fun x hx => hfix x (hsub.1 hx))
      have ha_in : a ∈ S.erase (τ a) := Finset.mem_erase.mpr ⟨hne_a.symm, ha⟩
      have hcard : S.card = S'.card + 2 := by
        have h1 : S'.card + 1 = (S.erase (τ a)).card := Finset.card_erase_add_one ha_in
        have h2 : (S.erase (τ a)).card + 1 = S.card := Finset.card_erase_add_one hτa
        omega
      rw [hcard, Nat.cast_add, hcard']
      decide
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      simp

/-- Predicate for interior facets of Kuhn `(n + 1)`-simplices in `{0, ..., N}^{n+1}`. -/
def IsInteriorFacet {n N : ℕ} (f : KuhnSimplex (n + 1) N × Fin (n + 2)) : Prop :=
  (0 < f.2.val ∧ f.2.val < n + 1) ∨
  (f.2.val = 0 ∧ (f.1.1 (f.1.2 0)).val + 1 < N) ∨
  (f.2.val = n + 1 ∧ 0 < (f.1.1 (f.1.2 (Fin.last n))).val)

instance {n N : ℕ} : DecidablePred (@IsInteriorFacet n N) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Explicit fixed-point-free involution on interior facets preserving the vertex set. -/
def flipInterior {n N : ℕ} (f : KuhnSimplex (n + 1) N × Fin (n + 2)) :
    KuhnSimplex (n + 1) N × Fin (n + 2) :=
  let v := f.1.1
  let π := f.1.2
  let k := f.2
  if h1 : 0 < k.val ∧ k.val < n + 1 then
    ((v, π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩), k)
  else if h2 : k.val = 0 ∧ (v (π 0)).val + 1 < N then
    let v' : Corner (n + 1) N := fun i =>
      if hi : i = π 0 then ⟨(v i).val + 1, by rw [hi]; exact h2.2⟩ else v i
    ((v', π * finRotate (n + 1)), Fin.last (n + 1))
  else if h3 : k.val = n + 1 ∧ 0 < (v (π (Fin.last n))).val then
    let v' : Corner (n + 1) N := fun i =>
      if i = π (Fin.last n) then ⟨(v i).val - 1, by have := (v i).isLt; omega⟩ else v i
    ((v', π * (finRotate (n + 1)).symm), 0)
  else f

lemma perm_symm_mul_apply {α : Type*} (π σ : Equiv.Perm α) (i : α) :
    (π * σ).symm i = σ.symm (π.symm i) := by
  change (π * σ)⁻¹ i = σ⁻¹ (π⁻¹ i)
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

lemma finRotate_last_val (n : ℕ) : (finRotate (n + 1) (Fin.last n)).val = 0 := by
  rw [finRotate_last]; rfl

lemma finRotate_symm_zero_val (n : ℕ) : ((finRotate (n + 1)).symm 0).val = n := by
  have h : (finRotate (n + 1)).symm 0 = Fin.last n := by
    apply (finRotate (n + 1)).injective
    rw [Equiv.apply_symm_apply, finRotate_last]
  rw [h]; rfl

lemma finRotate_symm_pos_val {n : ℕ} (p : Fin (n + 1)) (hp : 0 < p.val) :
    ((finRotate (n + 1)).symm p).val = p.val - 1 := by
  have hp0 : p ≠ 0 := fun h => by subst h; simp at hp
  exact coe_finRotate_symm_of_ne_zero hp0

lemma flipInterior_preserves_door {n N : ℕ} (c : Grid (n + 1) N → Fin (n + 2))
    (f : KuhnSimplex (n + 1) N × Fin (n + 2)) (hf : IsInteriorFacet f) :
    IsDoor c (flipInterior f) ↔ IsDoor c f := by
  rcases f with ⟨⟨v, π⟩, k⟩
  dsimp only [IsInteriorFacet] at hf
  by_cases h1 : 0 < k.val ∧ k.val < n + 1
  · simp only [flipInterior, dif_pos h1, IsDoor]
    have hvtx : ∀ m : Fin (n + 2), m ≠ k →
        kuhnVertex v (π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) m =
          kuhnVertex v π m := by
      intro m hm
      funext i
      apply Fin.ext
      simp only [kuhnVertex, perm_symm_mul_apply, Equiv.symm_swap]
      congr 1
      have hiff : ((Equiv.swap (⟨k.val - 1, by omega⟩ : Fin (n + 1))
          ⟨k.val, by omega⟩) (π.symm i)).val < m.val ↔ (π.symm i).val < m.val := by
        have hmk : m.val ≠ k.val := fun h => hm (Fin.ext h)
        by_cases ha : π.symm i = ⟨k.val - 1, by omega⟩
        · rw [ha, Equiv.swap_apply_left]; simp; omega
        · by_cases hb : π.symm i = ⟨k.val, by omega⟩
          · rw [hb, Equiv.swap_apply_right]; simp; omega
          · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      by_cases hlt : (π.symm i).val < m.val
      · rw [if_pos (hiff.mpr hlt), if_pos hlt]
      · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
    have himg : (Finset.univ.erase k).image
        (fun m => c (kuhnVertex v (π * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, by omega⟩) m)) =
        (Finset.univ.erase k).image (fun m => c (kuhnVertex v π m)) :=
      Finset.image_congr fun m hm => by rw [hvtx m (Finset.mem_erase.mp hm).1]
    rw [himg]
  · rcases hf with h1' | h2 | h3
    · exact absurd h1' h1
    · have hk0 : k = 0 := Fin.ext h2.1
      subst hk0
      simp only [flipInterior, dif_neg h1, dif_pos h2, IsDoor]
      let v' : Corner (n + 1) N := fun i =>
        if hi : i = π 0 then ⟨(v i).val + 1, by rw [hi]; exact h2.2⟩ else v i
      have hvtx : ∀ m : Fin (n + 1),
          kuhnVertex v' (π * finRotate (n + 1)) m.castSucc = kuhnVertex v π m.succ := by
        intro m
        funext i
        apply Fin.ext
        simp only [kuhnVertex, perm_symm_mul_apply, Fin.val_castSucc, Fin.val_succ, v']
        by_cases hi : i = π 0
        · rw [dif_pos hi]
          have hsymm : π.symm i = 0 := by rw [hi, Equiv.symm_apply_apply]
          rw [hsymm, finRotate_symm_zero_val]
          have hm : ¬ n < m.val := by omega
          simp [hm]
        · rw [dif_neg hi]
          have hpos : 0 < (π.symm i).val := by
            by_contra h0
            have hz : π.symm i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            exact hi (by rw [← hz, Equiv.apply_symm_apply])
          rw [finRotate_symm_pos_val _ hpos]
          have hiff : (π.symm i).val - 1 < m.val ↔ (π.symm i).val < m.val + 1 := by omega
          by_cases hlt : (π.symm i).val < m.val + 1
          · rw [if_pos (hiff.mpr hlt), if_pos hlt]
          · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
      have himg : (Finset.univ.erase (Fin.last (n + 1))).image
            (fun m => c (kuhnVertex v' (π * finRotate (n + 1)) m)) =
          (Finset.univ.erase (0 : Fin (n + 2))).image (fun m => c (kuhnVertex v π m)) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨m, hm, rfl⟩
          have hlt : m.val < n + 1 := by
            have := m.isLt; have : m.val ≠ n + 1 := fun h => hm (Fin.ext h); omega
          refine ⟨(⟨m.val, hlt⟩ : Fin (n + 1)).succ, Fin.succ_ne_zero _, ?_⟩
          rw [← hvtx ⟨m.val, hlt⟩]; rfl
        · rintro ⟨m, hm, rfl⟩
          have hpos : 0 < m.val := Nat.pos_of_ne_zero (fun h => hm (Fin.ext h))
          let m' : Fin (n + 1) := ⟨m.val - 1, by omega⟩
          have hm' : m'.succ = m := Fin.ext (by simp [m']; omega)
          refine ⟨m'.castSucc, Fin.castSucc_ne_last m', ?_⟩
          rw [hvtx m', hm']
      rw [himg]
    · have hkn : k = Fin.last (n + 1) := Fin.ext h3.1
      subst hkn
      have hn2 : ¬ ((Fin.last (n + 1) : Fin (n + 2)).val = 0 ∧
          (v (π 0)).val + 1 < N) := by simp
      simp only [flipInterior, dif_neg h1, dif_neg hn2, dif_pos h3, IsDoor]
      let v' : Corner (n + 1) N := fun i =>
        if i = π (Fin.last n) then ⟨(v i).val - 1, by have := (v i).isLt; omega⟩ else v i
      let π' := π * (finRotate (n + 1)).symm
      have hvtx : ∀ m : Fin (n + 1),
          kuhnVertex v' π' m.succ = kuhnVertex v π m.castSucc := by
        intro m
        funext i
        apply Fin.ext
        simp only [kuhnVertex, perm_symm_mul_apply, Equiv.symm_symm,
          Fin.val_castSucc, Fin.val_succ, v', π']
        by_cases hi : i = π (Fin.last n)
        · rw [if_pos hi]
          have hsymm : π.symm i = Fin.last n := by rw [hi, Equiv.symm_apply_apply]
          rw [hsymm, finRotate_last_val]
          have hpos : 0 < (v i).val := by rw [hi]; exact h3.2
          have hm : ¬ n < m.val := by omega
          simp [hm]; omega
        · rw [if_neg hi]
          have hne_last : π.symm i ≠ Fin.last n := fun h =>
            hi (by rw [← h, Equiv.apply_symm_apply])
          have hrot : (finRotate (n + 1) (π.symm i)).val = (π.symm i).val + 1 :=
            coe_finRotate_of_ne_last hne_last
          rw [hrot]
          have hiff : (π.symm i).val + 1 < m.val + 1 ↔ (π.symm i).val < m.val := by omega
          by_cases hlt : (π.symm i).val < m.val
          · rw [if_pos (hiff.mpr hlt), if_pos hlt]
          · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
      have himg : (Finset.univ.erase (0 : Fin (n + 2))).image (fun m => c (kuhnVertex v' π' m)) =
          (Finset.univ.erase (Fin.last (n + 1))).image (fun m => c (kuhnVertex v π m)) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨m, hm, rfl⟩
          have hpos : 0 < m.val := Nat.pos_of_ne_zero (fun h => hm (Fin.ext h))
          let m' : Fin (n + 1) := ⟨m.val - 1, by omega⟩
          have hm' : m'.succ = m := Fin.ext (by simp [m']; omega)
          refine ⟨m'.castSucc, Fin.castSucc_ne_last m', ?_⟩
          rw [← hvtx m', hm']
        · rintro ⟨m, hm, rfl⟩
          have hlt : m.val < n + 1 := by
            have := m.isLt; have : m.val ≠ n + 1 := fun h => hm (Fin.ext h); omega
          refine ⟨(⟨m.val, hlt⟩ : Fin (n + 1)).succ, Fin.succ_ne_zero _, ?_⟩
          rw [hvtx ⟨m.val, hlt⟩]; rfl
      rw [himg]

lemma flipInterior_mem {n N : ℕ} (f : KuhnSimplex (n + 1) N × Fin (n + 2))
    (hf : IsInteriorFacet f) : IsInteriorFacet (flipInterior f) := by
  rcases f with ⟨⟨v, π⟩, k⟩
  dsimp only [IsInteriorFacet] at hf ⊢
  by_cases h1 : 0 < k.val ∧ k.val < n + 1
  · simp only [flipInterior, dif_pos h1]; left; exact h1
  · rcases hf with h1' | h2 | h3
    · exact absurd h1' h1
    · simp only [flipInterior, dif_neg h1, dif_pos h2]
      right; right
      refine ⟨rfl, ?_⟩
      simp only [Equiv.Perm.mul_apply, finRotate_last, ↓reduceDIte]
      omega
    · have hn2 : ¬ (k.val = 0 ∧ (v (π 0)).val + 1 < N) := by omega
      simp only [flipInterior, dif_neg h1, dif_neg hn2, dif_pos h3]
      right; left
      refine ⟨rfl, ?_⟩
      have h0 : (finRotate (n + 1)).symm 0 = Fin.last n := by
        apply (finRotate (n + 1)).injective; rw [Equiv.apply_symm_apply, finRotate_last]
      simp only [Equiv.Perm.mul_apply, h0, ↓reduceIte]
      have := (v (π (Fin.last n))).isLt
      omega

lemma flipInterior_involutive {n N : ℕ} (f : KuhnSimplex (n + 1) N × Fin (n + 2))
    (hf : IsInteriorFacet f) : flipInterior (flipInterior f) = f := by
  rcases f with ⟨⟨v, π⟩, k⟩
  dsimp only [IsInteriorFacet] at hf
  by_cases h1 : 0 < k.val ∧ k.val < n + 1
  · simp only [flipInterior, dif_pos h1]
    ext1
    · ext1
      · rfl
      · simp [mul_assoc]
    · rfl
  · rcases hf with h1' | h2 | h3
    · exact absurd h1' h1
    · have hk0 : k = 0 := Fin.ext h2.1
      subst hk0
      simp only [flipInterior, dif_neg h1, dif_pos h2]
      have hn1 : ¬ (0 < (Fin.last (n + 1) : Fin (n + 2)).val ∧
          (Fin.last (n + 1) : Fin (n + 2)).val < n + 1) := by simp
      have hn2 : ∀ P : Prop, ¬ ((Fin.last (n + 1) : Fin (n + 2)).val = 0 ∧ P) := fun _ h => by
        simp at h
      have h3' : (Fin.last (n + 1) : Fin (n + 2)).val = n + 1 ∧
          0 < ((if hi : (π * finRotate (n + 1)) (Fin.last n) = π 0 then
            (⟨(v ((π * finRotate (n + 1)) (Fin.last n))).val + 1, by rw [hi]; exact h2.2⟩ : Fin N)
          else v ((π * finRotate (n + 1)) (Fin.last n)))).val := by
        refine ⟨rfl, ?_⟩
        simp only [Equiv.Perm.mul_apply, finRotate_last, ↓reduceDIte]
        omega
      rw [dif_neg hn1, dif_neg (hn2 _), dif_pos h3']
      ext1
      · ext1
        · funext i
          simp only [Equiv.Perm.mul_apply, finRotate_last]
          by_cases hi : i = π 0
          · simp [hi]
          · simp [hi]
        · ext x; simp [mul_assoc, Equiv.Perm.mul_apply]
      · rfl
    · have hkn : k = Fin.last (n + 1) := Fin.ext h3.1
      subst hkn
      have hn2 : ¬ ((Fin.last (n + 1) : Fin (n + 2)).val = 0 ∧
          (v (π 0)).val + 1 < N) := by simp
      simp only [flipInterior, dif_neg h1, dif_neg hn2, dif_pos h3]
      have hn1' : ¬ (0 < (0 : Fin (n + 2)).val ∧ (0 : Fin (n + 2)).val < n + 1) := by simp
      have h0 : (finRotate (n + 1)).symm 0 = Fin.last n := by
        apply (finRotate (n + 1)).injective; rw [Equiv.apply_symm_apply, finRotate_last]
      have h2' : (0 : Fin (n + 2)).val = 0 ∧
          ((if (π * (finRotate (n + 1)).symm) 0 = π (Fin.last n) then
            (⟨(v ((π * (finRotate (n + 1)).symm) 0)).val - 1, by
              have := (v ((π * (finRotate (n + 1)).symm) 0)).isLt; omega⟩ : Fin N)
          else v ((π * (finRotate (n + 1)).symm) 0))).val + 1 < N := by
        refine ⟨rfl, ?_⟩
        simp only [Equiv.Perm.mul_apply, h0, ↓reduceIte]
        have := (v (π (Fin.last n))).isLt
        omega
      rw [dif_neg hn1', dif_pos h2']
      ext1
      · ext1
        · funext i
          simp only [Equiv.Perm.mul_apply, h0]
          by_cases hi : i = π (Fin.last n)
          · apply Fin.ext; simp only [hi, ↓reduceDIte, ↓reduceIte]; have := h3.2; omega
          · simp [hi]
        · ext x; simp [mul_assoc, Equiv.Perm.mul_apply]
      · rfl

lemma flipInterior_ne_self {n N : ℕ} (f : KuhnSimplex (n + 1) N × Fin (n + 2))
    (hf : IsInteriorFacet f) : flipInterior f ≠ f := by
  rcases f with ⟨⟨v, π⟩, k⟩
  dsimp only [IsInteriorFacet] at hf
  by_cases h1 : 0 < k.val ∧ k.val < n + 1
  · simp only [flipInterior, dif_pos h1]
    intro heq
    have hπ : π * Equiv.swap (⟨k.val - 1, by omega⟩ : Fin (n + 1)) ⟨k.val, by omega⟩ = π :=
      congrArg (fun x => x.1.2) heq
    have hsw : Equiv.swap (⟨k.val - 1, by omega⟩ : Fin (n + 1)) ⟨k.val, by omega⟩ = 1 :=
      mul_left_cancel (hπ.trans (mul_one π).symm)
    have hval := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => (e ⟨k.val, by omega⟩).val) hsw
    simp only [Equiv.swap_apply_right, Equiv.Perm.coe_one, id_eq] at hval
    omega
  · rcases hf with h1' | h2 | h3
    · exact absurd h1' h1
    · simp only [flipInterior, dif_neg h1, dif_pos h2]
      intro heq
      have hk := congrArg (fun x => x.2.val) heq
      simp only [Fin.val_last] at hk
      omega
    · have hn2 : ¬ (k.val = 0 ∧ (v (π 0)).val + 1 < N) := by omega
      simp only [flipInterior, dif_neg h1, dif_neg hn2, dif_pos h3]
      intro heq
      have hk := congrArg (fun x => x.2.val) heq
      simp only [Fin.val_zero] at hk
      omega

/-- Kuhn's Cubical Sperner Lemma: every cubical Sperner coloring of `{0, ..., N}^n` (`N ≥ 1`)
has an odd number of fully colored Kuhn `n`-simplices. -/
theorem kuhn_cubical_sperner (n N : ℕ) (hN : 1 ≤ N) (c : Grid n N → Fin (n + 1))
    (hc : IsCubicalSperner c) :
    ((Finset.univ.filter (IsFullyColored c)).card : ZMod 2) = 1 := by
  induction n with
  | zero =>
    have hcard : (Finset.univ.filter (IsFullyColored c)).card = 1 := by
      have hall : Finset.univ.filter (IsFullyColored c) = Finset.univ := by
        rw [Finset.filter_eq_self]
        intro s _
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨0, Fin.ext (by have := y.isLt; have := (c (kuhnVertex s.1 s.2 0)).isLt; omega)⟩
      rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm,
        Fintype.card_fin]
      simp
    rw [hcard]; simp
  | succ n ih =>
    -- Sum of door parities over all simplices equals number of fully colored simplices mod 2
    have hsum1 :
        ((Finset.univ.filter (IsFullyColored c)).card : ZMod 2) =
        ((Finset.univ.filter (IsDoor c)).card : ZMod 2) := by
      have h1 : ((Finset.univ.filter (IsFullyColored c)).card : ZMod 2) =
          ∑ s : KuhnSimplex (n + 1) N, if IsFullyColored c s then (1 : ZMod 2) else 0 := by
        simp [Finset.sum_boole]
      have h2 : ∑ s : KuhnSimplex (n + 1) N,
            ((Finset.univ.filter (fun k : Fin (n + 2) => IsDoor c (s, k))).card : ZMod 2) =
          ((Finset.univ.filter (IsDoor c)).card : ZMod 2) := by
        rw [← Nat.cast_sum]
        congr 1
        simp_rw [Finset.card_filter]
        conv_rhs => rw [← Finset.univ_product_univ, Finset.sum_product]
      rw [h1, ← h2]
      exact Finset.sum_congr rfl fun s _ => (door_count_mod_two c s).symm
    -- Split doors into interior doors and boundary doors
    let D := Finset.univ.filter (IsDoor c)
    let D_int := D.filter IsInteriorFacet
    let D_bnd := D.filter (fun f => ¬ IsInteriorFacet f)
    have hsplit : (D.card : ZMod 2) = (D_int.card : ZMod 2) + (D_bnd.card : ZMod 2) := by
      rw [← Nat.cast_add]
      congr 1
      have hcard_eq : D_int.card + D_bnd.card = D.card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        calc ∑ x ∈ D, ((if IsInteriorFacet x then 1 else 0) +
              (if ¬ IsInteriorFacet x then 1 else 0))
            = ∑ _x ∈ D, (1 : ℕ) :=
              Finset.sum_congr rfl fun x _ => by by_cases h : IsInteriorFacet x <;> simp [h]
          _ = D.card := by simp
      exact hcard_eq.symm
    have hint_zero : (D_int.card : ZMod 2) = 0 := by
      apply card_zmod2_eq_zero_of_involution D_int flipInterior
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfd, hfi⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (flipInterior_preserves_door c f hfi).mpr (Finset.mem_filter.mp hfd).2⟩,
            flipInterior_mem f hfi⟩
      · intro f hf; exact flipInterior_involutive f (Finset.mem_filter.mp hf).2
      · intro f hf; exact flipInterior_ne_self f (Finset.mem_filter.mp hf).2
    -- Every boundary door must lie on the bottom face `x_n = 0` (`k = last, v_n = 0, π n = n`)
    let c' : Grid n N → Fin (n + 1) := fun x =>
      let y : Grid (n + 1) N := Fin.snoc x ⟨0, Nat.zero_lt_succ N⟩
      have hne : (c y).val ≠ n + 1 := hc.1 y (Fin.last n) (by simp [y])
      ⟨(c y).val, by have := (c y).isLt; omega⟩
    have hc' : IsCubicalSperner c' := by
      refine ⟨fun x j hj => ?_, fun x j hj => ?_⟩
      · have := hc.1 (Fin.snoc x ⟨0, Nat.zero_lt_succ N⟩) j.castSucc (by simp [hj])
        simpa [c'] using this
      · have := hc.2 (Fin.snoc x ⟨0, Nat.zero_lt_succ N⟩) j.castSucc (by simp [hj])
        simpa [c'] using this
    -- Explicit bijection between fully colored `n`-simplices for `c'` and `D_bnd`
    let emb : KuhnSimplex n N → KuhnSimplex (n + 1) N × Fin (n + 2) := fun s =>
      let v' : Corner (n + 1) N := Fin.snoc s.1 ⟨0, hN⟩
      let π' : Equiv.Perm (Fin (n + 1)) :=
        { toFun := fun i => if hi : i.val < n then (s.2 ⟨i.val, hi⟩).castSucc else Fin.last n
          invFun := fun i => if hi : i.val < n then (s.2.symm ⟨i.val, hi⟩).castSucc else Fin.last n
          left_inv := fun i => by
            by_cases hi : i.val < n
            · simp [hi]
            · have hi' : i = Fin.last n := Fin.ext (by
                simp only [Fin.val_last]; have := i.isLt; omega)
              simp [hi']
          right_inv := fun i => by
            by_cases hi : i.val < n
            · simp [hi]
            · have hi' : i = Fin.last n := Fin.ext (by
                simp only [Fin.val_last]; have := i.isLt; omega)
              simp [hi'] }
      ((v', π'), Fin.last (n + 1))
    have hemb_vtx : ∀ (s : KuhnSimplex n N) (m : Fin (n + 1)),
        kuhnVertex (emb s).1.1 (emb s).1.2 m.castSucc =
          Fin.snoc (kuhnVertex s.1 s.2 m) ⟨0, Nat.zero_lt_succ N⟩ := by
      intro s m
      funext i
      by_cases hi : i.val < n
      · apply Fin.ext
        have hcast : i = (⟨i.val, hi⟩ : Fin n).castSucc := rfl
        rw [hcast]
        simp only [kuhnVertex, emb, Fin.snoc_castSucc, Fin.val_castSucc]
        simp [emb, hi]
      · have hi' : i = Fin.last n := Fin.ext (by
          simp only [Fin.val_last]; have := i.isLt; omega)
        subst hi'
        apply Fin.ext
        simp only [kuhnVertex, emb, Fin.snoc_last, Fin.val_castSucc]
        have hm : ¬ n < m.val := by omega
        simp [hm]
    have hbij : D_bnd.card = (Finset.univ.filter (IsFullyColored c')).card := by
      symm
      refine Finset.card_bij (fun s _ => emb s) ?_ ?_ ?_
      · intro s hs
        have hfull : IsFullyColored c' s := (Finset.mem_filter.mp hs).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · -- IsDoor c (emb s)
          dsimp only [IsDoor]
          ext y
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨m, hm, rfl⟩
            have hlt : m.val < n + 1 := by
              have := m.isLt; have : m.val ≠ n + 1 := fun h => hm (Fin.ext h); omega
            have hm' : m = (⟨m.val, hlt⟩ : Fin (n + 1)).castSucc := rfl
            rw [hm', hemb_vtx]
            intro hlast
            have := hc.1 (Fin.snoc (kuhnVertex s.1 s.2 ⟨m.val, hlt⟩) ⟨0, Nat.zero_lt_succ N⟩)
              (Fin.last n) (by simp)
            exact this (by rw [hlast]; rfl)
          · intro hy
            have hlt : y.val < n + 1 := by
              have := y.isLt; have : y.val ≠ n + 1 := fun h => hy (Fin.ext h); omega
            have hy' : (⟨y.val, hlt⟩ : Fin (n + 1)) ∈
                Finset.univ.image (fun m => c' (kuhnVertex s.1 s.2 m)) := by
              rw [hfull]; exact Finset.mem_univ _
            rcases Finset.mem_image.mp hy' with ⟨m, _, hm⟩
            refine ⟨m.castSucc, Fin.castSucc_ne_last m, ?_⟩
            rw [hemb_vtx]
            exact Fin.ext (by simpa [c'] using congrArg Fin.val hm)
        · -- ¬ IsInteriorFacet (emb s)
          simp [IsInteriorFacet, emb]
      · intro s₁ _ s₂ _ heq
        have hv : (emb s₁).1.1 = (emb s₂).1.1 := congrArg (fun x => x.1.1) heq
        have hπ : (emb s₁).1.2 = (emb s₂).1.2 := congrArg (fun x => x.1.2) heq
        ext1
        · funext i
          have := congrFun hv i.castSucc
          simpa [emb] using this
        · ext i
          have := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => (e i.castSucc).val) hπ
          simpa [emb, i.isLt] using this
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfd, hnotint⟩
        have hdoor : IsDoor c f := (Finset.mem_filter.mp hfd).2
        rcases f with ⟨⟨v, π⟩, k⟩
        dsimp only [IsInteriorFacet] at hnotint
        push Not at hnotint
        have hk_last : k = Fin.last (n + 1) := by
          by_cases hk0 : k.val = 0
          · -- Cannot have k = 0: then (v (π 0)).val + 1 ≥ N, so = N, violating (B1)!
            exfalso
            have hvN : (v (π 0)).val + 1 = N := by
              have := (v (π 0)).isLt; have := hnotint.2.1 hk0; omega
            have h0mem : (0 : Fin (n + 2)) ∈ (Finset.univ.erase k).image
                (fun m => c (kuhnVertex v π m)) := by
              rw [hdoor]; exact Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
            rcases Finset.mem_image.mp h0mem with ⟨m, hm, hm0⟩
            have hmpos : 0 < m.val := by
              have : m.val ≠ 0 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext (h.trans hk0.symm))
              omega
            have hxN : (kuhnVertex v π m (π 0)).val = N := by
              simp [kuhnVertex, hmpos, hvN]
            have hB1 := (hc.2 (kuhnVertex v π m) (π 0) hxN).1
            rw [hm0, Fin.val_zero] at hB1; omega
          · have hkn : k.val ≥ n + 1 := hnotint.1 (Nat.pos_of_ne_zero hk0)
            exact Fin.ext (by simp only [Fin.val_last]; have := k.isLt; omega)
        subst hk_last
        have hvj0 : (v (π (Fin.last n))).val = 0 := by
          have := hnotint.2.2 rfl; omega
        have hπ_last : π (Fin.last n) = Fin.last n := by
          by_contra hne
          let j := π (Fin.last n)
          have hjlt : j.val < n := by
            have := j.isLt; have : j.val ≠ n := fun h => hne (Fin.ext h); omega
          have hcmem : (⟨j.val + 1, by omega⟩ : Fin (n + 2)) ∈
              (Finset.univ.erase (Fin.last (n + 1))).image (fun m => c (kuhnVertex v π m)) := by
            rw [hdoor]
            exact Finset.mem_erase.mpr
              ⟨by intro h; have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩
          rcases Finset.mem_image.mp hcmem with ⟨m, hm, hmc⟩
          have hmlt : m.val ≤ n := by
            have := m.isLt
            have : m.val ≠ n + 1 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
            omega
          have hxj0 : (kuhnVertex v π m j).val = 0 := by
            have hsymm : π.symm j = Fin.last n := Equiv.symm_apply_apply π _
            have hnotlt : ¬ n < m.val := by omega
            simp only [kuhnVertex, hsymm, Fin.val_last, hnotlt, ↓reduceIte, add_zero]
            exact hvj0
          exact hc.1 (kuhnVertex v π m) j hxj0 (by rw [hmc])
        -- Construct the preimage `s : KuhnSimplex n N`
        let v₀ : Corner n N := fun i => v i.castSucc
        have hπ_lt : ∀ i : Fin n, (π i.castSucc).val < n := by
          intro i
          have := (π i.castSucc).isLt
          have hne : π i.castSucc ≠ Fin.last n := by
            rw [← hπ_last]
            exact π.injective.ne (Fin.castSucc_ne_last i)
          have hne' : (π i.castSucc).val ≠ n := fun h => hne (Fin.ext h)
          omega
        have hπs_lt : ∀ i : Fin n, (π.symm i.castSucc).val < n := by
          intro i
          have := (π.symm i.castSucc).isLt
          have hsymm_last : π.symm (Fin.last n) = Fin.last n := by
            conv_lhs => rw [← hπ_last]
            exact Equiv.symm_apply_apply π (Fin.last n)
          have hne : π.symm i.castSucc ≠ Fin.last n := by
            rw [← hsymm_last]
            exact π.symm.injective.ne (Fin.castSucc_ne_last i)
          have hne' : (π.symm i.castSucc).val ≠ n := fun h => hne (Fin.ext h)
          omega
        let π₀ : Equiv.Perm (Fin n) :=
          { toFun := fun i => ⟨(π i.castSucc).val, hπ_lt i⟩
            invFun := fun i => ⟨(π.symm i.castSucc).val, hπs_lt i⟩
            left_inv := fun i => Fin.ext (by
              have : (⟨(π i.castSucc).val, hπ_lt i⟩ : Fin n).castSucc = π i.castSucc := rfl
              simp [this])
            right_inv := fun i => Fin.ext (by
              have : (⟨(π.symm i.castSucc).val, hπs_lt i⟩ : Fin n).castSucc = π.symm i.castSucc :=
                rfl
              simp [this]) }
        have hemb_eq : emb (v₀, π₀) = ((v, π), Fin.last (n + 1)) := by
          ext1
          · ext1
            · funext i
              by_cases hi : i.val < n
              · have hcast : i = (⟨i.val, hi⟩ : Fin n).castSucc := rfl
                dsimp only [emb, v₀]
                rw [hcast, Fin.snoc_castSucc]
              · have hi' : i = Fin.last n := Fin.ext (by
                  simp only [Fin.val_last]; have := i.isLt; omega)
                subst hi'
                apply Fin.ext
                simp only [emb, Fin.snoc_last]
                rw [← hπ_last]; exact hvj0.symm
            · ext i
              by_cases hi : i.val < n
              · simp [emb, π₀, hi]
              · have hi' : i = Fin.last n := Fin.ext (by
                  simp only [Fin.val_last]; have := i.isLt; omega)
                subst hi'
                simp [emb, hπ_last]
          · rfl
        refine ⟨(v₀, π₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hemb_eq⟩
        -- Prove IsFullyColored c' (v₀, π₀) from hdoor
        dsimp only [IsFullyColored]
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        have hy : y.castSucc ∈ (Finset.univ.erase (Fin.last (n + 1))).image
            (fun m => c (kuhnVertex v π m)) := by
          rw [hdoor]; exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last y, Finset.mem_univ _⟩
        rcases Finset.mem_image.mp hy with ⟨m, hm, hmy⟩
        have hlt : m.val < n + 1 := by
          have := m.isLt; have : m.val ≠ n + 1 := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
          omega
        refine ⟨⟨m.val, hlt⟩, Fin.ext ?_⟩
        have hveq : kuhnVertex v π m =
            Fin.snoc (kuhnVertex v₀ π₀ ⟨m.val, hlt⟩) ⟨0, Nat.zero_lt_succ N⟩ := by
          have h1 : m = (⟨m.val, hlt⟩ : Fin (n + 1)).castSucc := rfl
          conv_lhs => rw [h1]
          rw [← hemb_vtx (v₀, π₀) ⟨m.val, hlt⟩, hemb_eq]
        dsimp only [c']
        rw [← hveq, hmy]; rfl
    rw [hsum1, hsplit, hint_zero, zero_add, hbij, ih c' hc']

/-- Strict `n`-dimensional Poincaré–Miranda theorem on `[0, 1]^n`. -/
theorem poincare_miranda_strict (n : ℕ) (f : (Fin n → unitInterval) → (Fin n → ℝ))
    (hf : Continuous f)
    (h0 : ∀ (x : Fin n → unitInterval) (j : Fin n), (x j : ℝ) = 0 → f x j < 0)
    (h1 : ∀ (x : Fin n → unitInterval) (j : Fin n), (x j : ℝ) = 1 → 0 < f x j) :
    ∃ x : Fin n → unitInterval, ∀ j : Fin n, f x j = 0 := by
  have hex : ∀ m : ℕ, ∃ (a : Fin n → unitInterval) (b : Fin n → (Fin n → unitInterval)),
      (∀ j, f a j ≤ 0) ∧ (∀ j, 0 < f (b j) j) ∧
      (∀ j i, |(a i : ℝ) - (b j i : ℝ)| ≤ 1 / (m + 1 : ℝ)) := by
    intro m
    let N := m + 1
    let pt : Grid n N → (Fin n → unitInterval) := fun g i =>
      ⟨((g i).val : ℝ) / (N : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ (g i).isLt)⟩
    let c : Grid n N → Fin (n + 1) := fun g =>
      if h : ∃ j : Fin n, 0 < f (pt g) j then
        (Finset.min' (Finset.univ.filter (fun j : Fin n => 0 < f (pt g) j))
          (by rcases h with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)).succ
      else 0
    have hc : IsCubicalSperner c := by
      refine ⟨fun g j hj => ?_, fun g j hj => ?_⟩
      · dsimp only [c]
        split_ifs with h
        · intro heq
          have hmin_eq : Finset.min' (Finset.univ.filter (fun i : Fin n => 0 < f (pt g) i)) _ = j :=
            Fin.ext (by simpa using heq)
          have hpos : 0 < f (pt g) j := by
            have := Finset.min'_mem (Finset.univ.filter (fun i : Fin n => 0 < f (pt g) i))
              (by rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
            rw [hmin_eq] at this
            exact (Finset.mem_filter.mp this).2
          have hneg : f (pt g) j < 0 := h0 (pt g) j (by simp [pt, hj])
          linarith
        · simp
      · have hposj : 0 < f (pt g) j := h1 (pt g) j (by
          simp only [pt, hj]; exact div_self (by positivity))
        have hex' : ∃ i : Fin n, 0 < f (pt g) i := ⟨j, hposj⟩
        dsimp only [c]
        rw [dif_pos hex']
        refine ⟨by simp, ?_⟩
        have hle := Finset.min'_le (Finset.univ.filter (fun i : Fin n => 0 < f (pt g) i)) j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hposj⟩)
        simp only [Fin.val_succ]
        exact Nat.succ_le_succ hle
    have hodd := kuhn_cubical_sperner n N (Nat.succ_pos m) c hc
    have hne : (Finset.univ.filter (IsFullyColored c)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty] at hodd
      exact zero_ne_one hodd
    rcases hne with ⟨s, hs⟩
    have hfull : IsFullyColored c s := (Finset.mem_filter.mp hs).2
    have h0mem : (0 : Fin (n + 1)) ∈ Finset.univ.image (fun k => c (kuhnVertex s.1 s.2 k)) := by
      rw [hfull]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp h0mem with ⟨k₀, _, hk₀⟩
    have hpos_mem : ∀ j : Fin n, ∃ k : Fin (n + 1), c (kuhnVertex s.1 s.2 k) = j.succ := by
      intro j
      have hjmem : j.succ ∈ Finset.univ.image (fun k => c (kuhnVertex s.1 s.2 k)) := by
        rw [hfull]; exact Finset.mem_univ _
      rcases Finset.mem_image.mp hjmem with ⟨k, _, hk⟩
      exact ⟨k, hk⟩
    choose kb hkb using hpos_mem
    refine ⟨pt (kuhnVertex s.1 s.2 k₀), fun j => pt (kuhnVertex s.1 s.2 (kb j)), ?_, ?_, ?_⟩
    · intro j
      dsimp only [c] at hk₀
      split_ifs at hk₀ with h
      · exact absurd hk₀ (Fin.succ_ne_zero _)
      · push Not at h; exact h j
    · intro j
      have hkj := hkb j
      dsimp only [c] at hkj
      split_ifs at hkj with h
      · have hmin_eq : Finset.min'
            (Finset.univ.filter (fun i : Fin n => 0 < f (pt (kuhnVertex s.1 s.2 (kb j))) i)) _ =
            j :=
          Fin.succ_injective _ hkj
        have hmem := Finset.min'_mem
          (Finset.univ.filter (fun i : Fin n => 0 < f (pt (kuhnVertex s.1 s.2 (kb j))) i))
          (by rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
        rw [hmin_eq] at hmem
        exact (Finset.mem_filter.mp hmem).2
      · exact absurd hkj.symm (Fin.succ_ne_zero _)
    · intro j i
      simp only [pt, kuhnVertex]
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hNeq : (N : ℝ) = (m : ℝ) + 1 := by simp [N]
      rw [← sub_div, abs_div, abs_of_pos hNpos, ← hNeq]
      apply div_le_div_of_nonneg_right _ hNpos.le
      split_ifs <;> simp
  choose a b ha hb hdist using hex
  -- Extract a convergent subsequence from compact `Fin n → unitInterval`
  rcases isCompact_univ.tendsto_subseq (fun m => Set.mem_univ (a m)) with
    ⟨x, _, φ, hφ_mono, hφ_tendsto⟩
  refine ⟨x, fun j => ?_⟩
  have hle : f x j ≤ 0 := by
    have hfj : Filter.Tendsto (fun m => f (a (φ m)) j) Filter.atTop (nhds (f x j)) :=
      ((continuous_apply j).comp hf).continuousAt.tendsto.comp hφ_tendsto
    exact le_of_tendsto hfj (Filter.Eventually.of_forall fun m => ha (φ m) j)
  have hge : 0 ≤ f x j := by
    have hb_tendsto : Filter.Tendsto (fun m => b (φ m) j) Filter.atTop (nhds x) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_subtype_rng]
      have hai : Filter.Tendsto (fun m => (a (φ m) i : ℝ)) Filter.atTop (nhds (x i : ℝ)) :=
        continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_tendsto) i)
      have hdiff : Filter.Tendsto (fun m => (b (φ m) j i : ℝ) - (a (φ m) i : ℝ))
          Filter.atTop (nhds 0) := by
        apply squeeze_zero_norm (a := fun m => 1 / ((φ m : ℝ) + 1))
        · intro m
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact hdist (φ m) j i
        · have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          exact h1.comp hφ_mono.tendsto_atTop
      simpa using hai.add hdiff
    have hfj : Filter.Tendsto (fun m => f (b (φ m) j) j) Filter.atTop (nhds (f x j)) :=
      ((continuous_apply j).comp hf).continuousAt.tendsto.comp hb_tendsto
    exact ge_of_tendsto hfj (Filter.Eventually.of_forall fun m => (hb (φ m) j).le)
  exact le_antisymm hle hge

/-- Non-strict `n`-dimensional Poincaré–Miranda theorem on `[0, 1]^n`. -/
theorem poincare_miranda (n : ℕ) (f : (Fin n → unitInterval) → (Fin n → ℝ))
    (hf : Continuous f)
    (h0 : ∀ (x : Fin n → unitInterval) (j : Fin n), (x j : ℝ) = 0 → f x j ≤ 0)
    (h1 : ∀ (x : Fin n → unitInterval) (j : Fin n), (x j : ℝ) = 1 → 0 ≤ f x j) :
    ∃ x : Fin n → unitInterval, ∀ j : Fin n, f x j = 0 := by
  have hex : ∀ m : ℕ, ∃ x : Fin n → unitInterval, ∀ j : Fin n,
      f x j + (1 / ((m : ℝ) + 1)) * (2 * (x j : ℝ) - 1) = 0 := by
    intro m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    apply poincare_miranda_strict n (fun x j => f x j + (1 / ((m : ℝ) + 1)) * (2 * (x j : ℝ) - 1))
    · refine continuous_pi fun j => ((continuous_apply j).comp hf).add ?_
      exact continuous_const.mul
        ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))).sub
          continuous_const)
    · intro x j hx
      have := h0 x j hx
      rw [hx]; linarith
    · intro x j hx
      have := h1 x j hx
      rw [hx]; linarith
  choose x hx using hex
  rcases isCompact_univ.tendsto_subseq (fun m => Set.mem_univ (x m)) with
    ⟨x₀, _, φ, hφ_mono, hφ_tendsto⟩
  refine ⟨x₀, fun j => ?_⟩
  have hfj : Filter.Tendsto (fun m => f (x (φ m)) j) Filter.atTop (nhds (f x₀ j)) :=
    ((continuous_apply j).comp hf).continuousAt.tendsto.comp hφ_tendsto
  have hpert : Filter.Tendsto (fun m => (1 / ((φ m : ℝ) + 1)) * (2 * (x (φ m) j : ℝ) - 1))
      Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun m => 1 / ((φ m : ℝ) + 1))
    · intro m
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      have h01 := (x (φ m) j).2
      have habs : |2 * (x (φ m) j : ℝ) - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [h01.1, h01.2]
      calc (1 / ((φ m : ℝ) + 1)) * |2 * (x (φ m) j : ℝ) - 1|
          ≤ (1 / ((φ m : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = 1 / ((φ m : ℝ) + 1) := mul_one _
    · exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hsum := hfj.add hpert
  have hzero : (fun m => f (x (φ m)) j + (1 / ((φ m : ℝ) + 1)) * (2 * (x (φ m) j : ℝ) - 1)) =
      fun _ => (0 : ℝ) := funext fun m => hx (φ m) j
  rw [hzero] at hsum
  simpa using tendsto_nhds_unique hsum tendsto_const_nhds


/-! ### Section 5: 1D Zero-Avoiding Approximation and Part (4a) -/

/-- Tent function `ψ_k(t) = max 0 (1 - |M * t - k|)` on `[0, 1]` for `M ≥ 1` and
`k : Fin (M + 1)`. -/
def tentFn (M : ℕ) (k : Fin (M + 1)) (t : unitInterval) : ℝ :=
  max 0 (1 - |(M : ℝ) * (t : ℝ) - (k.val : ℝ)|)

lemma continuous_tentFn (M : ℕ) (k : Fin (M + 1)) : Continuous (tentFn M k) :=
  continuous_const.max <| continuous_const.sub <|
    (continuous_const.mul continuous_subtype_val |>.sub continuous_const).abs

lemma tentFn_nonneg (M : ℕ) (k : Fin (M + 1)) (t : unitInterval) : 0 ≤ tentFn M k t :=
  le_max_left _ _

lemma tentFn_le_one (M : ℕ) (k : Fin (M + 1)) (t : unitInterval) : tentFn M k t ≤ 1 := by
  dsimp only [tentFn]
  exact max_le zero_le_one (by linarith [abs_nonneg ((M : ℝ) * (t : ℝ) - (k.val : ℝ))])

lemma tentFn_eq_zero_of_abs_ge {M : ℕ} {k : Fin (M + 1)} {t : unitInterval}
    (h : 1 ≤ |(M : ℝ) * (t : ℝ) - (k.val : ℝ)|) : tentFn M k t = 0 := by
  dsimp only [tentFn]
  exact max_eq_left (by linarith)

/-- Every `t ∈ [0, 1]` lies in `[k₀ / M, (k₀ + 1) / M]` for some `k₀ < M`, and the tent functions
vanish outside `{k₀, k₀ + 1}` while giving convex weights `1 - u` and `u` at `k₀` and `k₀ + 1`. -/
lemma tentFn_active_pair {M : ℕ} (hM : 1 ≤ M) (t : unitInterval) :
    ∃ k₀ : Fin M,
      let u : ℝ := (M : ℝ) * (t : ℝ) - (k₀.val : ℝ)
      0 ≤ u ∧ u ≤ 1 ∧
      tentFn M k₀.castSucc t = 1 - u ∧
      tentFn M k₀.succ t = u ∧
      (∀ k : Fin (M + 1), k ≠ k₀.castSucc → k ≠ k₀.succ → tentFn M k t = 0) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let kNat : ℕ := min (Nat.floor ((M : ℝ) * (t : ℝ))) (M - 1)
  have hklt : kNat < M := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hM Nat.one_pos)
  refine ⟨⟨kNat, hklt⟩, ?_⟩
  dsimp only
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hMt_nn : 0 ≤ (M : ℝ) * (t : ℝ) := mul_nonneg hMpos.le ht0
  have hMt_le : (M : ℝ) * (t : ℝ) ≤ (M : ℝ) := by nlinarith
  have hu0 : 0 ≤ (M : ℝ) * (t : ℝ) - (kNat : ℝ) := by
    have h1 : (kNat : ℝ) ≤ (Nat.floor ((M : ℝ) * (t : ℝ)) : ℝ) := by
      exact_mod_cast Nat.min_le_left _ _
    have h2 : (Nat.floor ((M : ℝ) * (t : ℝ)) : ℝ) ≤ (M : ℝ) * (t : ℝ) := Nat.floor_le hMt_nn
    linarith
  have hu1 : (M : ℝ) * (t : ℝ) - (kNat : ℝ) ≤ 1 := by
    by_cases hfl : Nat.floor ((M : ℝ) * (t : ℝ)) ≤ M - 1
    · have hk_eq : kNat = Nat.floor ((M : ℝ) * (t : ℝ)) := min_eq_left hfl
      rw [hk_eq]
      have := (Nat.lt_floor_add_one ((M : ℝ) * (t : ℝ))).le
      linarith
    · have hk_eq : kNat = M - 1 := min_eq_right (le_of_not_ge hfl)
      rw [hk_eq, Nat.cast_sub hM, Nat.cast_one]
      linarith
  refine ⟨hu0, hu1, ?_, ?_, ?_⟩
  · dsimp only [tentFn, Fin.val_castSucc]
    rw [abs_of_nonneg hu0, max_eq_right (by linarith)]
  · dsimp only [tentFn, Fin.val_succ]
    have hsub : (M : ℝ) * (t : ℝ) - ((kNat + 1 : ℕ) : ℝ) =
        ((M : ℝ) * (t : ℝ) - (kNat : ℝ)) - 1 := by
      push_cast; ring
    rw [hsub, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · intro k hk1 hk2
    apply tentFn_eq_zero_of_abs_ge
    have hne1 : k.val ≠ kNat := fun h => hk1 (Fin.ext h)
    have hne2 : k.val ≠ kNat + 1 := fun h => hk2 (Fin.ext h)
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have hle : (k.val : ℝ) + 1 ≤ (kNat : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hge : (kNat : ℝ) + 2 ≤ (k.val : ℝ) := by exact_mod_cast (show kNat + 2 ≤ k.val by omega)
      rw [abs_of_nonpos (by linarith)]; linarith

lemma sum_tentFn_eq_one {M : ℕ} (hM : 1 ≤ M) (t : unitInterval) :
    ∑ k : Fin (M + 1), tentFn M k t = 1 := by
  rcases tentFn_active_pair hM t with ⟨k₀, hu0, hu1, h1, h2, h0⟩
  have hne : k₀.castSucc ≠ k₀.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hsub : ({k₀.castSucc, k₀.succ} : Finset (Fin (M + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun k _ hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact h0 k hk.1 hk.2)]
  rw [Finset.sum_pair hne, h1, h2]
  ring

/-- A nonzero real quadratic/linear function `A t^2 + B t + C` has at most 2 roots in any
`Finset`. -/
lemma card_quadratic_roots_le_two {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (τ : ι → ℝ) (hτ : Function.Injective τ) (A B C : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0) :
    (S.filter (fun j => A * (τ j) ^ 2 + B * (τ j) + C = 0)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h3 : 2 < (S.filter (fun j => A * (τ j) ^ 2 + B * (τ j) + C = 0)).card := hgt
  rcases Finset.two_lt_card.mp h3 with ⟨j₁, hj₁, j₂, hj₂, j₃, hj₃, h12, h13, h23⟩
  have e1 : A * (τ j₁) ^ 2 + B * (τ j₁) + C = 0 := (Finset.mem_filter.mp hj₁).2
  have e2 : A * (τ j₂) ^ 2 + B * (τ j₂) + C = 0 := (Finset.mem_filter.mp hj₂).2
  have e3 : A * (τ j₃) ^ 2 + B * (τ j₃) + C = 0 := (Finset.mem_filter.mp hj₃).2
  have d12 : τ j₂ - τ j₁ ≠ 0 := sub_ne_zero.mpr (hτ.ne h12.symm)
  have d13 : τ j₃ - τ j₁ ≠ 0 := sub_ne_zero.mpr (hτ.ne h13.symm)
  have d23 : τ j₃ - τ j₂ ≠ 0 := sub_ne_zero.mpr (hτ.ne h23.symm)
  have f12 : (τ j₂ - τ j₁) * (A * (τ j₂ + τ j₁) + B) = 0 := by linarith
  have f13 : (τ j₃ - τ j₁) * (A * (τ j₃ + τ j₁) + B) = 0 := by linarith
  have g12 : A * (τ j₂ + τ j₁) + B = 0 := (mul_eq_zero.mp f12).resolve_left d12
  have g13 : A * (τ j₃ + τ j₁) + B = 0 := (mul_eq_zero.mp f13).resolve_left d13
  have f23 : A * (τ j₃ - τ j₂) = 0 := by linarith
  have hA0 : A = 0 := (mul_eq_zero.mp f23).resolve_right d23
  have hB0 : B = 0 := by rw [hA0, zero_mul, zero_add] at g12; exact g12
  exact hAB.elim (fun h => h hA0) (fun h => h hB0)

/-- Elementary 1D zero-avoiding uniform approximation on `[0, 1]`: every `f : C([0, 1], ℂ)` can be
uniformly approximated within `ε` by `g : C([0, 1], ℂ)` bounded away from `0` by `ε / 4`. -/
lemma approx_nonzero_unitInterval (f : C(unitInterval, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(unitInterval, ℂ), (∀ y, ‖f y - g y‖ < ε) ∧ (∀ y, ε / 4 ≤ ‖g y‖) := by
  classical
  have hunif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  rcases Metric.uniformContinuous_iff.mp hunif (ε / 8) (by positivity) with ⟨δ, hδ, hδ_unif⟩
  let M : ℕ := Nat.ceil (1 / δ) + 1
  have hM : 1 ≤ M := Nat.le_add_left 1 _
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hinvM : 1 / (M : ℝ) < δ := by
    have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have hgt : 1 / δ < (M : ℝ) := by
      have : (M : ℝ) = (Nat.ceil (1 / δ) : ℝ) + 1 := by simp [M]
      linarith
    rw [div_lt_iff₀ hMpos]
    have h1 := (div_lt_iff₀ hδ).mp hgt
    linarith
  let node : Fin (M + 1) → unitInterval := fun k =>
    ⟨(k.val : ℝ) / (M : ℝ), div_nonneg (Nat.cast_nonneg _) hMpos.le,
      (div_le_one hMpos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
  let h : C(unitInterval, ℂ) :=
    ⟨fun t => ∑ k : Fin (M + 1), ((tentFn M k t : ℝ) : ℂ) * f (node k),
      continuous_finsetSum _ fun k _ =>
        (Complex.continuous_ofReal.comp (continuous_tentFn M k)).mul continuous_const⟩
  have hh_seg : ∀ t : unitInterval, ∃ (k₀ : Fin M) (u : ℝ),
      0 ≤ u ∧ u ≤ 1 ∧ h t = ((1 - u : ℝ) : ℂ) * f (node k₀.castSucc) + (u : ℂ) * f (node k₀.succ) ∧
      dist t (node k₀.castSucc) ≤ 1 / (M : ℝ) ∧ dist t (node k₀.succ) ≤ 1 / (M : ℝ) := by
    intro t
    rcases tentFn_active_pair hM t with ⟨k₀, hu0, hu1, h1, h2, h0⟩
    set u : ℝ := (M : ℝ) * (t : ℝ) - (k₀.val : ℝ)
    have hne : k₀.castSucc ≠ k₀.succ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    have hht : h t = ((1 - u : ℝ) : ℂ) * f (node k₀.castSucc) + (u : ℂ) * f (node k₀.succ) := by
      change ∑ k : Fin (M + 1), ((tentFn M k t : ℝ) : ℂ) * f (node k) = _
      have hsub : ({k₀.castSucc, k₀.succ} : Finset (Fin (M + 1))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [h0 k hk.1 hk.2, Complex.ofReal_zero, zero_mul])]
      rw [Finset.sum_pair hne, h1, h2]
    refine ⟨k₀, u, hu0, hu1, hht, ?_, ?_⟩
    · rw [Subtype.dist_eq, Real.dist_eq]
      change |(t : ℝ) - (k₀.val : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ)
      have heq : (t : ℝ) - (k₀.val : ℝ) / (M : ℝ) = u / (M : ℝ) := by
        dsimp only [u]; field_simp
      rw [heq, abs_div, abs_of_nonneg hu0, abs_of_pos hMpos]
      exact div_le_div_of_nonneg_right hu1 hMpos.le
    · rw [Subtype.dist_eq, Real.dist_eq]
      change |(t : ℝ) - ((k₀.val + 1 : ℕ) : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ)
      have heq : (t : ℝ) - ((k₀.val + 1 : ℕ) : ℝ) / (M : ℝ) = (u - 1) / (M : ℝ) := by
        dsimp only [u]; push_cast; field_simp; ring
      rw [heq, abs_div, abs_of_nonpos (by linarith), abs_of_pos hMpos]
      exact div_le_div_of_nonneg_right (by linarith) hMpos.le
  have hfh : ∀ t : unitInterval, ‖f t - h t‖ < ε / 8 := by
    intro t
    rcases hh_seg t with ⟨k₀, u, hu0, hu1, hht, hd1, hd2⟩
    have hf1 : ‖f t - f (node k₀.castSucc)‖ < ε / 8 := by
      simpa [dist_eq_norm] using hδ_unif (hd1.trans_lt hinvM)
    have hf2 : ‖f t - f (node k₀.succ)‖ < ε / 8 := by
      simpa [dist_eq_norm] using hδ_unif (hd2.trans_lt hinvM)
    have hdiff : f t - h t =
        ((1 - u : ℝ) : ℂ) * (f t - f (node k₀.castSucc)) +
        (u : ℂ) * (f t - f (node k₀.succ)) := by
      rw [hht]; push_cast; ring
    rw [hdiff]
    calc ‖((1 - u : ℝ) : ℂ) * (f t - f (node k₀.castSucc)) +
            (u : ℂ) * (f t - f (node k₀.succ))‖
        ≤ ‖((1 - u : ℝ) : ℂ) * (f t - f (node k₀.castSucc))‖ +
            ‖(u : ℂ) * (f t - f (node k₀.succ))‖ := norm_add_le _ _
      _ = (1 - u) * ‖f t - f (node k₀.castSucc)‖ + u * ‖f t - f (node k₀.succ)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hu0]
      _ < (1 - u) * (ε / 8) + u * (ε / 8) := by
            by_cases hu : u = 0
            · subst hu; linarith
            · have hpos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
              have hle1 : (1 - u) * ‖f t - f (node k₀.castSucc)‖ ≤ (1 - u) * (ε / 8) :=
                mul_le_mul_of_nonneg_left hf1.le (by linarith)
              have hlt2 : u * ‖f t - f (node k₀.succ)‖ < u * (ε / 8) :=
                mul_lt_mul_of_pos_left hf2 hpos
              linarith
      _ = ε / 8 := by ring
  -- Choose a parabola point `w(j) = (ε / 10) * (τ j + I * (τ j)^2)` missing all `M` segments
  let r : ℝ := ε / 10
  have hr : 0 < r := by positivity
  let τ : Fin (2 * M + 1) → ℝ := fun j => (j.val : ℝ) / ((2 * M + 1 : ℕ) : ℝ)
  have hτ_inj : Function.Injective τ := by
    intro j₁ j₂ hEq
    have hpos : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by positivity
    have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := (div_left_inj' hpos.ne').mp hEq
    exact Fin.ext (by exact_mod_cast hval)
  let w : Fin (2 * M + 1) → ℂ := fun j =>
    (r : ℂ) * ((τ j : ℂ) + Complex.I * ((τ j ^ 2 : ℝ) : ℂ))
  have hw_re : ∀ j, (w j).re = r * τ j := fun j => by
    dsimp only [w]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hw_im : ∀ j, (w j).im = r * (τ j) ^ 2 := fun j => by
    dsimp only [w]
    simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, one_mul]
    ring
  have hw_norm : ∀ j, ‖w j‖ ≤ ε / 5 := by
    intro j
    have hτ0 : 0 ≤ τ j := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hτ1 : τ j ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast j.isLt.le)
    have hsq1 : (τ j) ^ 2 ≤ 1 := by nlinarith
    calc ‖w j‖ = r * ‖(τ j : ℂ) + Complex.I * ((τ j ^ 2 : ℝ) : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      _ ≤ r * (‖(τ j : ℂ)‖ + ‖Complex.I * ((τ j ^ 2 : ℝ) : ℂ)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hr.le
      _ = r * (τ j + (τ j) ^ 2) := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hτ0, abs_of_nonneg (sq_nonneg _)]
      _ ≤ r * 2 := by nlinarith
      _ = ε / 5 := by dsimp only [r]; ring
  let hit (k : Fin M) (j : Fin (2 * M + 1)) : Prop :=
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
      w j = ((1 - u : ℝ) : ℂ) * f (node k.castSucc) + (u : ℂ) * f (node k.succ)
  have hbad_card : ∀ k : Fin M, (Finset.univ.filter (hit k)).card ≤ 2 := by
    intro k
    set a := f (node k.castSucc)
    set b := f (node k.succ)
    set d := b - a
    by_cases hd : d = 0
    · have hsub : Finset.univ.filter (hit k) ⊆
          Finset.univ.filter (fun j => 0 * (τ j) ^ 2 + r * (τ j) + (-a.re) = 0) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨u, _, _, hEq⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hb : b = a := sub_eq_zero.mp hd
        change w j = ((1 - u : ℝ) : ℂ) * a + (u : ℂ) * b at hEq
        rw [hb] at hEq
        have ha : w j = a := by
          calc w j = ((1 - u : ℝ) : ℂ) * a + (u : ℂ) * a := hEq
            _ = a := by push_cast; ring
        have hre := congrArg Complex.re ha
        rw [hw_re] at hre
        linarith
      exact (Finset.card_le_card hsub).trans
        (card_quadratic_roots_le_two Finset.univ τ hτ_inj 0 r (-a.re) (Or.inr hr.ne'))
    · have hAB : (-r * d.re) ≠ 0 ∨ (r * d.im) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have hre0 : d.re = 0 := (mul_eq_zero.mp hboth.1).resolve_left (neg_ne_zero.mpr hr.ne')
        have him0 : d.im = 0 := (mul_eq_zero.mp hboth.2).resolve_left hr.ne'
        exact hd (Complex.ext hre0 him0)
      have hsub : Finset.univ.filter (hit k) ⊆
          Finset.univ.filter (fun j =>
            (-r * d.re) * (τ j) ^ 2 + (r * d.im) * (τ j) + (a.im * d.re - a.re * d.im) = 0) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨u, _, _, hEq⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hEq' : w j - a = (u : ℂ) * d := by
          change w j = ((1 - u : ℝ) : ℂ) * a + (u : ℂ) * b at hEq
          dsimp only [d]; rw [hEq]; push_cast; ring
        have hre := congrArg Complex.re hEq'
        have him := congrArg Complex.im hEq'
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, hw_re, hw_im, zero_mul, sub_zero,
          add_zero] at hre him
        have hcross : (r * τ j - a.re) * d.im = (r * (τ j) ^ 2 - a.im) * d.re := by
          rw [hre, him]; ring
        linarith
      exact (Finset.card_le_card hsub).trans
        (card_quadratic_roots_le_two Finset.univ τ hτ_inj _ _ _ hAB)
  have hunion_lt :
      (Finset.univ.biUnion (fun k : Fin M => Finset.univ.filter (hit k))).card <
        (Finset.univ : Finset (Fin (2 * M + 1))).card := by
    calc (Finset.univ.biUnion (fun k : Fin M => Finset.univ.filter (hit k))).card
        ≤ ∑ k : Fin M, (Finset.univ.filter (hit k)).card := Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin M, 2 := Finset.sum_le_sum fun k _ => hbad_card k
      _ = 2 * M := by simp [mul_comm]
      _ < 2 * M + 1 := Nat.lt_succ_self _
      _ = (Finset.univ : Finset (Fin (2 * M + 1))).card := (Finset.card_fin _).symm
  have hex_good : ∃ j₀ : Fin (2 * M + 1), ∀ k : Fin M, ¬ hit k j₀ := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin (2 * M + 1))) ⊆
        Finset.univ.biUnion (fun k : Fin M => Finset.univ.filter (hit k)) := by
      intro j _
      rcases hall j with ⟨k, hk⟩
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hunion_lt)
  rcases hex_good with ⟨j₀, hj₀⟩
  let g₀ : C(unitInterval, ℂ) := ⟨fun y => h y - w j₀, h.continuous.sub continuous_const⟩
  have hg₀_ne : ∀ y : unitInterval, g₀ y ≠ 0 := by
    intro y hy
    rcases hh_seg y with ⟨k₀, u, hu0, hu1, hht, _, _⟩
    exact hj₀ k₀ ⟨u, hu0, hu1, (sub_eq_zero.mp hy).symm.trans hht⟩
  have hfg₀ : ∀ y : unitInterval, ‖f y - g₀ y‖ < ε / 2 := by
    intro y
    have heq : f y - g₀ y = (f y - h y) + w j₀ := by change f y - (h y - w j₀) = _; ring
    rw [heq]
    calc ‖(f y - h y) + w j₀‖ ≤ ‖f y - h y‖ + ‖w j₀‖ := norm_add_le _ _
      _ < ε / 8 + ε / 5 := add_lt_add_of_lt_of_le (hfh y) (hw_norm j₀)
      _ < ε / 2 := by linarith
  -- Radial push-out to ensure uniform lower bound `ε / 4 ≤ ‖g y‖`
  let g : C(unitInterval, ℂ) :=
    ⟨fun y => ((max (ε / 4) ‖g₀ y‖ / ‖g₀ y‖ : ℝ) : ℂ) * g₀ y,
      (Complex.continuous_ofReal.comp <|
        (continuous_const.max (continuous_norm.comp g₀.continuous)).div
          (continuous_norm.comp g₀.continuous) (fun y => norm_ne_zero_iff.mpr (hg₀_ne y))).mul
        g₀.continuous⟩
  refine ⟨g, fun y => ?_, fun y => ?_⟩
  · have hpos : 0 < ‖g₀ y‖ := norm_pos_iff.mpr (hg₀_ne y)
    have hdiff : g₀ y - g y = ((1 - max (ε / 4) ‖g₀ y‖ / ‖g₀ y‖ : ℝ) : ℂ) * g₀ y := by
      change g₀ y - ((max (ε / 4) ‖g₀ y‖ / ‖g₀ y‖ : ℝ) : ℂ) * g₀ y = _
      push_cast; ring
    have hpush : ‖g₀ y - g y‖ ≤ ε / 4 := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hle : 1 ≤ max (ε / 4) ‖g₀ y‖ / ‖g₀ y‖ := (one_le_div hpos).mpr (le_max_right _ _)
      rw [abs_of_nonpos (by linarith), neg_sub, sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
      by_cases hcmp : ε / 4 ≤ ‖g₀ y‖
      · rw [max_eq_right hcmp, sub_self]; positivity
      · rw [max_eq_left (le_of_not_ge hcmp)]; linarith
    calc ‖f y - g y‖ = ‖(f y - g₀ y) + (g₀ y - g y)‖ := by ring_nf
      _ ≤ ‖f y - g₀ y‖ + ‖g₀ y - g y‖ := norm_add_le _ _
      _ < ε / 2 + ε / 4 := add_lt_add_of_lt_of_le (hfg₀ y) hpush
      _ < ε := by linarith
  · have hpos : 0 < ‖g₀ y‖ := norm_pos_iff.mpr (hg₀_ne y)
    change ε / 4 ≤ ‖((max (ε / 4) ‖g₀ y‖ / ‖g₀ y‖ : ℝ) : ℂ) * g₀ y‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (le_trans (by positivity) (le_max_left _ _)) hpos.le),
      div_mul_cancel₀ _ hpos.ne']
    exact le_max_left _ _

/-- Part (4a): Every ultrapower of `C([0, 1])` has dense invertible elements. -/
theorem hasDenseUnits_ultrapower_unitInterval (I : Type) [TopologicalSpace I] [DiscreteTopology I]
    (V : Ultrafilter I) :
    HasDenseUnits (@ultrapowerNormGen unitInterval I _ _ _ V) := by
  intro a ε hε
  rcases ultrapowerMkGen_surjective V a with ⟨f, rfl⟩
  have hex : ∀ i : I, ∃ g : C(unitInterval, ℂ),
      (∀ y, ‖f i y - g y‖ < ε / 2) ∧ (∀ y, (ε / 2) / 4 ≤ ‖g y‖) := fun i =>
    approx_nonzero_unitInterval (f i) (half_pos hε)
  choose g hg_dist hg_low using hex
  let gB : I →ᵇ C(unitInterval, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
    g continuous_of_discreteTopology (‖f‖ + ε / 2)
    (fun i => (ContinuousMap.norm_le _ (by linarith [norm_nonneg f])).mpr fun y => by
      have h1 : ‖g i y‖ ≤ ‖f i y‖ + ‖f i y - g i y‖ := by
        calc ‖g i y‖ = ‖f i y - (f i y - g i y)‖ := by ring_nf
          _ ≤ ‖f i y‖ + ‖f i y - g i y‖ := norm_sub_le _ _
      have h2 : ‖f i y‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_coe_le_norm (f i) y).trans
          (BoundedContinuousFunction.norm_coe_le_norm f i)
      linarith [hg_dist i y])
  have hg_inv_cont : ∀ i : I, Continuous (fun y : unitInterval => (g i y)⁻¹) := fun i =>
    (g i).continuous.inv₀ fun y hy => by
      have := hg_low i y
      rw [hy, norm_zero] at this
      linarith
  let gInv : I →ᵇ C(unitInterval, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun i => ⟨fun y => (g i y)⁻¹, hg_inv_cont i⟩)
    continuous_of_discreteTopology (((ε / 2) / 4)⁻¹)
    (fun i => (ContinuousMap.norm_le _ (by positivity)).mpr fun y => by
      rw [ContinuousMap.coe_mk, norm_inv]
      exact inv_anti₀ (by positivity) (hg_low i y))
  have hmul : gB * gInv = 1 := by
    ext i y
    change g i y * (g i y)⁻¹ = 1
    apply mul_inv_cancel₀
    intro hy
    have := hg_low i y
    rw [hy, norm_zero] at this
    linarith
  refine ⟨ultrapowerMkGen unitInterval I V gB, ?_, ?_⟩
  · exact isUnit_iff_exists_inv.mpr ⟨ultrapowerMkGen unitInterval I V gInv, by
      rw [← map_mul, hmul, map_one]⟩
  · rw [← map_sub]
    have hle : ultrapowerNormGen (ultrapowerMkGen unitInterval I V (f - gB)) ≤ ‖f - gB‖ :=
      ultrapowerNormGen_mk_le V (f - gB)
    have hbd : ‖f - gB‖ ≤ ε / 2 :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun i =>
        (ContinuousMap.norm_le _ (by positivity)).mpr fun y => (hg_dist i y).le
    linarith

/-! ### Section 6: Part (4b) Hilbert Cube Fibre with Stable Rank `≥ 2` -/

abbrev HilbertCube := ℕ → unitInterval

/-- Straight-line path in `Fin r → unitInterval` from `z₁` to `z₂`, staying within `dist z₂ z₁`
of `z₁`. -/
def cubeSeg {r : ℕ} (z₁ z₂ : Fin r → unitInterval) : Path z₁ z₂ where
  toFun t k := ⟨(1 - (t : ℝ)) * (z₁ k : ℝ) + (t : ℝ) * (z₂ k : ℝ),
    by
      have ht0 := t.2.1; have ht1 := t.2.2
      have h10 := (z₁ k).2.1; have h20 := (z₂ k).2.1
      nlinarith,
    by
      have ht0 := t.2.1; have ht1 := t.2.2
      have h11 := (z₁ k).2.2; have h21 := (z₂ k).2.2
      nlinarith⟩
  continuous_toFun := continuous_pi fun k => Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _
  source' := by funext k; apply Subtype.ext; simp
  target' := by funext k; apply Subtype.ext; simp

lemma dist_cubeSeg_le {r : ℕ} (z₁ z₂ : Fin r → unitInterval) (t : unitInterval) :
    dist (cubeSeg z₁ z₂ t) z₂ ≤ dist z₁ z₂ := by
  rw [dist_pi_le_iff dist_nonneg]
  intro k
  rw [Subtype.dist_eq, Real.dist_eq]
  change |((1 - (t : ℝ)) * (z₁ k : ℝ) + (t : ℝ) * (z₂ k : ℝ)) - (z₂ k : ℝ)| ≤ dist z₁ z₂
  have heq : ((1 - (t : ℝ)) * (z₁ k : ℝ) + (t : ℝ) * (z₂ k : ℝ)) - (z₂ k : ℝ) =
      (1 - (t : ℝ)) * ((z₁ k : ℝ) - (z₂ k : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by linarith [t.2.2])]
  have hk : |(z₁ k : ℝ) - (z₂ k : ℝ)| ≤ dist z₁ z₂ := by
    simpa [Subtype.dist_eq, Real.dist_eq] using dist_le_pi_dist z₁ z₂ k
  calc (1 - (t : ℝ)) * |(z₁ k : ℝ) - (z₂ k : ℝ)|
      ≤ 1 * |(z₁ k : ℝ) - (z₂ k : ℝ)| :=
        mul_le_mul_of_nonneg_right (by linarith [t.2.1]) (abs_nonneg _)
    _ = |(z₁ k : ℝ) - (z₂ k : ℝ)| := one_mul _
    _ ≤ dist z₁ z₂ := hk

/-- Open-cover path-crossing theorem on `[0, 1]^r` via Poincaré–Miranda: if `r` open sets
`O 0, ..., O (r-1)` in `[0, 1]^r` contain no path crossing coordinate `j` from `0` to `1`, then
they do not cover `[0, 1]^r`. -/
lemma exists_not_mem_of_no_path_crossing (r : ℕ) (O : Fin r → Set (Fin r → unitInterval))
    (hOopen : ∀ j, IsOpen (O j))
    (hnocross : ∀ (j : Fin r) (a b : Fin r → unitInterval) (γ : Path a b),
      (a j : ℝ) = 0 → (b j : ℝ) = 1 → ¬ Set.range γ ⊆ O j) :
    ∃ x₀ : Fin r → unitInterval, ∀ j : Fin r, x₀ ∉ O j := by
  let U : Fin r → Set (Fin r → unitInterval) := fun j =>
    {z ∈ O j | ∃ (b : Fin r → unitInterval) (γ : Path z b), (b j : ℝ) = 0 ∧ Set.range γ ⊆ O j}
  let V : Fin r → Set (Fin r → unitInterval) := fun j => O j \ U j
  have hUopen : ∀ j, IsOpen (U j) := by
    intro j
    rw [Metric.isOpen_iff]
    rintro z ⟨hzO, b, γ, hbj, hγO⟩
    rcases Metric.isOpen_iff.mp (hOopen j) z hzO with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun z' hz' => ?_⟩
    have hz'O : z' ∈ O j := hball hz'
    have hseg : Set.range (cubeSeg z' z) ⊆ O j := by
      rintro _ ⟨t, rfl⟩
      apply hball
      rw [Metric.mem_ball]
      exact (dist_cubeSeg_le z' z t).trans_lt (Metric.mem_ball.mp hz')
    refine ⟨hz'O, b, (cubeSeg z' z).trans γ, hbj, ?_⟩
    rw [Path.trans_range]
    exact Set.union_subset hseg hγO
  have hVopen : ∀ j, IsOpen (V j) := by
    intro j
    rw [Metric.isOpen_iff]
    rintro z ⟨hzO, hznotU⟩
    rcases Metric.isOpen_iff.mp (hOopen j) z hzO with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun z' hz' => ⟨hball hz', fun hz'U => ?_⟩⟩
    rcases hz'U with ⟨_, b, γ, hbj, hγO⟩
    have hseg : Set.range (cubeSeg z z') ⊆ O j := by
      rintro _ ⟨t, rfl⟩
      apply hball
      rw [Metric.mem_ball]
      have h1 : dist (cubeSeg z z' t) z ≤ dist z' z := by
        have hsymm : ∀ s : unitInterval, cubeSeg z z' s = cubeSeg z' z (unitInterval.symm s) := by
          intro s; funext k; apply Subtype.ext
          change (1 - (s : ℝ)) * (z k : ℝ) + (s : ℝ) * (z' k : ℝ) =
            (1 - (unitInterval.symm s : ℝ)) * (z' k : ℝ) + (unitInterval.symm s : ℝ) * (z k : ℝ)
          rw [unitInterval.coe_symm_eq]; ring
        rw [hsymm t]
        exact dist_cubeSeg_le z' z (unitInterval.symm t)
      exact h1.trans_lt (Metric.mem_ball.mp hz')
    apply hznotU
    refine ⟨hzO, b, (cubeSeg z z').trans γ, hbj, ?_⟩
    rw [Path.trans_range]
    exact Set.union_subset hseg hγO
  have hV0 : ∀ (x : Fin r → unitInterval) (j : Fin r), (x j : ℝ) = 0 → x ∉ V j := by
    intro x j hxj hxV
    apply hxV.2
    refine ⟨hxV.1, x, Path.refl x, hxj, ?_⟩
    rintro _ ⟨_, rfl⟩
    exact hxV.1
  have hU1 : ∀ (x : Fin r → unitInterval) (j : Fin r), (x j : ℝ) = 1 → x ∉ U j := by
    intro x j hxj ⟨_, b, γ, hbj, hγO⟩
    apply hnocross j b x γ.symm hbj hxj
    rintro _ ⟨t, rfl⟩
    exact hγO ⟨unitInterval.symm t, rfl⟩
  have hUc_ne : ∀ j : Fin r, (U j)ᶜ.Nonempty := fun j =>
    ⟨fun _ => 1, hU1 (fun _ => 1) j rfl⟩
  have hVc_ne : ∀ j : Fin r, (V j)ᶜ.Nonempty := fun j =>
    ⟨fun _ => 0, hV0 (fun _ => 0) j rfl⟩
  let f : (Fin r → unitInterval) → (Fin r → ℝ) := fun x j =>
    Metric.infDist x (V j)ᶜ - Metric.infDist x (U j)ᶜ
  have hf_cont : Continuous f :=
    continuous_pi fun j => (Metric.continuous_infDist_pt _).sub (Metric.continuous_infDist_pt _)
  have hf0 : ∀ (x : Fin r → unitInterval) (j : Fin r), (x j : ℝ) = 0 → f x j ≤ 0 := by
    intro x j hxj
    dsimp only [f]
    have h0 : Metric.infDist x (V j)ᶜ = 0 := Metric.infDist_zero_of_mem (hV0 x j hxj)
    rw [h0, zero_sub]
    linarith [Metric.infDist_nonneg (x := x) (s := (U j)ᶜ)]
  have hf1 : ∀ (x : Fin r → unitInterval) (j : Fin r), (x j : ℝ) = 1 → 0 ≤ f x j := by
    intro x j hxj
    dsimp only [f]
    have h0 : Metric.infDist x (U j)ᶜ = 0 := Metric.infDist_zero_of_mem (hU1 x j hxj)
    rw [h0, sub_zero]
    exact Metric.infDist_nonneg
  rcases poincare_miranda r f hf_cont hf0 hf1 with ⟨x₀, hx₀⟩
  refine ⟨x₀, fun j hxO => ?_⟩
  have hEq : Metric.infDist x₀ (V j)ᶜ = Metric.infDist x₀ (U j)ᶜ := sub_eq_zero.mp (hx₀ j)
  by_cases hxU : x₀ ∈ U j
  · have hVzero : Metric.infDist x₀ (V j)ᶜ = 0 :=
      Metric.infDist_zero_of_mem (fun hxV => hxV.2 hxU)
    have hUzero : Metric.infDist x₀ (U j)ᶜ = 0 := hEq.symm.trans hVzero
    have hxcl : x₀ ∈ closure (U j)ᶜ :=
      (Metric.mem_closure_iff_infDist_zero (hUc_ne j)).mpr hUzero
    rw [(hUopen j).isClosed_compl.closure_eq] at hxcl
    exact hxcl hxU
  · have hxV : x₀ ∈ V j := ⟨hxO, hxU⟩
    have hUzero : Metric.infDist x₀ (U j)ᶜ = 0 := Metric.infDist_zero_of_mem hxU
    have hVzero : Metric.infDist x₀ (V j)ᶜ = 0 := hEq.trans hUzero
    have hxcl : x₀ ∈ closure (V j)ᶜ :=
      (Metric.mem_closure_iff_infDist_zero (hVc_ne j)).mpr hVzero
    rw [(hVopen j).isClosed_compl.closure_eq] at hxcl
    exact hxcl hxV

/-- A subset `S ⊆ ℕ × HilbertCube` is bad if each slice `S_n` is open and contains no path crossing
any of the first `n + 1` coordinates from `0` to `1`. -/
def IsBadSliceSet (S : Set (ℕ × HilbertCube)) : Prop :=
  ∀ n : ℕ, IsOpen {x : HilbertCube | (n, x) ∈ S} ∧
    ∀ (i : Fin (n + 1)) (a b : HilbertCube) (γ : Path a b),
      (a i.val : ℝ) = 0 → (b i.val : ℝ) = 1 → ¬ Set.range γ ⊆ {x : HilbertCube | (n, x) ∈ S}

/-- Construction of the ultrafilter `U` on `ℕ × HilbertCube` projecting to `ω` and avoiding every
bad open slice set. -/
lemma exists_hilbert_ultrafilter {ω : Ultrafilter ℕ} (hω : IsFreeUltrafilter ω) :
    ∃ U : Ultrafilter (ℕ × HilbertCube),
      (∀ A ∈ (ω : Filter ℕ), (A ×ˢ (Set.univ : Set HilbertCube)) ∈ (U : Filter (ℕ × HilbertCube))) ∧
      (∀ S : Set (ℕ × HilbertCube), IsBadSliceSet S → Sᶜ ∈ (U : Filter (ℕ × HilbertCube))) := by
  classical
  let ℱ : Set (Set (ℕ × HilbertCube)) :=
    {T | (∃ A ∈ (ω : Filter ℕ), T = A ×ˢ Set.univ) ∨ (∃ S, IsBadSliceSet S ∧ T = Sᶜ)}
  have hneBot : (Filter.generate ℱ).NeBot := by
    rw [Filter.generate_neBot_iff]
    intro t ht_sub ht_fin
    let tF : Finset (Set (ℕ × HilbertCube)) := ht_fin.toFinset
    let tA := tF.filter (fun T => ∃ A ∈ (ω : Filter ℕ), T = A ×ˢ Set.univ)
    let tS := tF.filter (fun T => ¬ ∃ A ∈ (ω : Filter ℕ), T = A ×ˢ Set.univ)
    have hA_mem : ∀ T ∈ tA, ∃ A ∈ (ω : Filter ℕ), T = A ×ˢ Set.univ :=
      fun T hT => (Finset.mem_filter.mp hT).2
    have hS_mem : ∀ T ∈ tS, ∃ S, IsBadSliceSet S ∧ T = Sᶜ := by
      intro T hT
      have h1 := ht_sub (ht_fin.mem_toFinset.mp (Finset.mem_filter.mp hT).1)
      exact h1.resolve_left (Finset.mem_filter.mp hT).2
    choose getA hgetA_mem hgetA_eq using fun (T : tA) => hA_mem T.1 T.2
    choose getS hgetS_bad hgetS_eq using fun (T : tS) => hS_mem T.1 T.2
    have hI_mem : (⋂ T : tA, getA T) ∩ {n : ℕ | tS.card ≤ n + 1} ∈ (ω : Filter ℕ) := by
      refine Filter.inter_mem ?_ ?_
      · exact Filter.iInter_mem.mpr fun T => hgetA_mem T
      · filter_upwards [freeUltrafilter_mem_ge hω tS.card] with n hn
        omega
    rcases (ω : Filter ℕ).nonempty_of_mem hI_mem with ⟨n, hnA, hnr⟩
    let r : ℕ := tS.card
    let e : Fin r ≃ tS := (Fintype.equivFinOfCardEq (Fintype.card_coe tS)).symm
    let ι : (Fin r → unitInterval) → HilbertCube := fun z k =>
      if hk : k < r then z ⟨k, hk⟩ else 0
    have hι_cont : Continuous ι :=
      continuous_pi fun k => by
        dsimp only [ι]
        split_ifs with hk
        · exact continuous_apply (⟨k, hk⟩ : Fin r)
        · exact continuous_const
    let O : Fin r → Set (Fin r → unitInterval) := fun j =>
      ι ⁻¹' {x : HilbertCube | (n, x) ∈ getS (e j)}
    have hOopen : ∀ j, IsOpen (O j) := fun j =>
      ((hgetS_bad (e j) n).1).preimage hι_cont
    have hnocross : ∀ (j : Fin r) (a b : Fin r → unitInterval) (γ : Path a b),
        (a j : ℝ) = 0 → (b j : ℝ) = 1 → ¬ Set.range γ ⊆ O j := by
      intro j a b γ ha hb hsub
      have hjlt : j.val < n + 1 := lt_of_lt_of_le j.isLt hnr
      apply (hgetS_bad (e j) n).2 (⟨j.val, hjlt⟩ : Fin (n + 1)) (ι a) (ι b) (γ.map hι_cont)
      · simp [ι, j.isLt, ha]
      · simp [ι, j.isLt, hb]
      · rintro _ ⟨s, rfl⟩
        exact hsub ⟨s, rfl⟩
    rcases exists_not_mem_of_no_path_crossing r O hOopen hnocross with ⟨z₀, hz₀⟩
    refine ⟨(n, ι z₀), Set.mem_sInter.mpr fun T hT => ?_⟩
    have hTF : T ∈ tF := ht_fin.mem_toFinset.mpr hT
    by_cases hTA : T ∈ tA
    · have hTeq : T = getA ⟨T, hTA⟩ ×ˢ Set.univ := hgetA_eq ⟨T, hTA⟩
      rw [hTeq]
      exact ⟨Set.mem_iInter.mp hnA ⟨T, hTA⟩, trivial⟩
    · have hTS : T ∈ tS :=
        Finset.mem_filter.mpr ⟨hTF, fun h => hTA (Finset.mem_filter.mpr ⟨hTF, h⟩)⟩
      let j : Fin r := e.symm ⟨T, hTS⟩
      have hej : e j = ⟨T, hTS⟩ := Equiv.apply_symm_apply e ⟨T, hTS⟩
      have hTeq : T = (getS (e j))ᶜ := by rw [hej]; exact hgetS_eq ⟨T, hTS⟩
      rw [hTeq]
      exact hz₀ j
  let U : Ultrafilter (ℕ × HilbertCube) := Ultrafilter.of (Filter.generate ℱ)
  have hle : (U : Filter (ℕ × HilbertCube)) ≤ Filter.generate ℱ := Ultrafilter.of_le _
  refine ⟨U, fun A hA => hle (Filter.mem_generate_of_mem (Or.inl ⟨A, hA, rfl⟩)),
    fun S hS => hle (Filter.mem_generate_of_mem (Or.inr ⟨S, hS, rfl⟩))⟩

/-- Character `χ_U` on `C(HilbertCube)_ω` associated to an ultrafilter `U` on `ℕ × HilbertCube`
projecting to `ω`. -/
def hilbertCharSeq (U : Ultrafilter (ℕ × HilbertCube)) : (ℕ →ᵇ C(HilbertCube, ℂ)) →ₐ[ℂ] ℂ where
  toFun f := limUnder (U : Filter (ℕ × HilbertCube)) (fun p : ℕ × HilbertCube => f p.1 p.2)
  map_one' := by
    have : (fun p : ℕ × HilbertCube => (1 : ℕ →ᵇ C(HilbertCube, ℂ)) p.1 p.2) = fun _ => 1 := rfl
    rw [this]; exact tendsto_const_nhds.limUnder_eq
  map_mul' f g := by
    rcases exists_tendsto_of_bounded_complex U (fun p => f p.1 p.2) ‖f‖
        (fun p => (ContinuousMap.norm_coe_le_norm (f p.1) _).trans
          (BoundedContinuousFunction.norm_coe_le_norm f p.1)) with ⟨zf, _, hzf⟩
    rcases exists_tendsto_of_bounded_complex U (fun p => g p.1 p.2) ‖g‖
        (fun p => (ContinuousMap.norm_coe_le_norm (g p.1) _).trans
          (BoundedContinuousFunction.norm_coe_le_norm g p.1)) with ⟨zg, _, hzg⟩
    rw [hzf.limUnder_eq, hzg.limUnder_eq]
    exact (hzf.mul hzg).limUnder_eq
  map_zero' := by
    have : (fun p : ℕ × HilbertCube => (0 : ℕ →ᵇ C(HilbertCube, ℂ)) p.1 p.2) = fun _ => 0 := rfl
    rw [this]; exact tendsto_const_nhds.limUnder_eq
  map_add' f g := by
    rcases exists_tendsto_of_bounded_complex U (fun p => f p.1 p.2) ‖f‖
        (fun p => (ContinuousMap.norm_coe_le_norm (f p.1) _).trans
          (BoundedContinuousFunction.norm_coe_le_norm f p.1)) with ⟨zf, _, hzf⟩
    rcases exists_tendsto_of_bounded_complex U (fun p => g p.1 p.2) ‖g‖
        (fun p => (ContinuousMap.norm_coe_le_norm (g p.1) _).trans
          (BoundedContinuousFunction.norm_coe_le_norm g p.1)) with ⟨zg, _, hzg⟩
    rw [hzf.limUnder_eq, hzg.limUnder_eq]
    exact (hzf.add hzg).limUnder_eq
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    have hconst : (fun p : ℕ × HilbertCube =>
        (c • (1 : ℕ →ᵇ C(HilbertCube, ℂ))) p.1 p.2) = fun _ => c := by
      funext p; simp
    rw [hconst]; exact tendsto_const_nhds.limUnder_eq

def liftUltrapowerChar {X : Type*} [TopologicalSpace X] [CompactSpace X] (ω : Ultrafilter ℕ)
    (φ : (ℕ →ᵇ C(X, ℂ)) →ₐ[ℂ] ℂ) (hφ : ∀ f ∈ nullIdealGen X ℕ ω, φ f = 0) :
    UltrapowerC X ω →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (nullIdealGen X ℕ ω) φ hφ

def hilbertChar (ω : Ultrafilter ℕ) (U : Ultrafilter (ℕ × HilbertCube))
    (hproj : ∀ A ∈ (ω : Filter ℕ),
      (A ×ˢ (Set.univ : Set HilbertCube)) ∈ (U : Filter (ℕ × HilbertCube))) :
    UltrapowerC HilbertCube ω →ₐ[ℂ] ℂ :=
  liftUltrapowerChar ω (hilbertCharSeq U) fun f hf => by
    have h0 : Tendsto (fun n => ‖f n‖) (ω : Filter ℕ) (nhds 0) :=
      (mem_nullIdealGen_iff ω f).mp hf
    have ht : Tendsto (fun p : ℕ × HilbertCube => f p.1 p.2)
        (U : Filter (ℕ × HilbertCube)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      have hA : {n : ℕ | ‖f n‖ < ε} ∈ (ω : Filter ℕ) := h0.eventually (gt_mem_nhds hε)
      filter_upwards [hproj _ hA] with p hp
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact (ContinuousMap.norm_coe_le_norm (f p.1) p.2).trans_lt hp.1
    exact ht.limUnder_eq

lemma hilbertChar_tendsto (ω : Ultrafilter ℕ) (U : Ultrafilter (ℕ × HilbertCube))
    (hproj : ∀ A ∈ (ω : Filter ℕ),
      (A ×ˢ (Set.univ : Set HilbertCube)) ∈ (U : Filter (ℕ × HilbertCube)))
    (f : ℕ →ᵇ C(HilbertCube, ℂ)) :
    Tendsto (fun p : ℕ × HilbertCube => f p.1 p.2) (U : Filter (ℕ × HilbertCube))
      (nhds (hilbertChar ω U hproj (ultrapowerMk HilbertCube ω f))) := by
  rcases exists_tendsto_of_bounded_complex U (fun p => f p.1 p.2) ‖f‖
      (fun p => (ContinuousMap.norm_coe_le_norm (f p.1) _).trans
        (BoundedContinuousFunction.norm_coe_le_norm f p.1)) with ⟨z, _, hz⟩
  have hEq : hilbertChar ω U hproj (ultrapowerMk HilbertCube ω f) = z := hz.limUnder_eq
  rw [hEq]; exact hz

/-- Zero-trigonometry piecewise-linear witness `F_n ∈ C(HilbertCube × [0, 1], ℂ)` whose `(i)`-th
subinterval `[i/(n+1), (i+1)/(n+1)]` executes `(2 x_i - 1) + I * (2 τ - 1)` on `[1/4, 3/4]`. -/
def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)
def reWave (xi t : ℝ) : ℝ := (2 * xi - 1) * min (4 * t) (min 1 (4 * (1 - t)))
def imWave (t : ℝ) : ℝ := max (-4 * t) (min (4 * t - 2) (4 * (1 - t)))

lemma reWave_zero (xi : ℝ) : reWave xi 0 = 0 := by simp [reWave]
lemma reWave_one (xi : ℝ) : reWave xi 1 = 0 := by simp [reWave]
lemma imWave_zero : imWave 0 = 0 := by norm_num [imWave]
lemma imWave_one : imWave 1 = 0 := by norm_num [imWave]

lemma abs_reWave_le_one {xi t : ℝ} (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |reWave xi t| ≤ 1 := by
  dsimp only [reWave]
  rw [abs_mul]
  have h1 : |2 * xi - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : 0 ≤ min (4 * t) (min 1 (4 * (1 - t))) :=
    le_min (by linarith) (le_min zero_le_one (by linarith))
  have h3 : min (4 * t) (min 1 (4 * (1 - t))) ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  rw [abs_of_nonneg h2]
  nlinarith [abs_nonneg (2 * xi - 1)]

lemma abs_imWave_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : |imWave t| ≤ 1 := by
  dsimp only [imWave]
  rw [abs_le]
  constructor
  · by_cases h : t ≤ 1 / 4
    · exact le_trans (by linarith : -1 ≤ -4 * t) (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      exact le_min (by linarith) (by linarith)
  · refine max_le (by linarith) ?_
    by_cases h : t ≤ 3 / 4
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

lemma reWave_mid (xi : ℝ) {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    reWave xi t = 2 * xi - 1 := by
  dsimp only [reWave]
  have hm : min (4 * t) (min 1 (4 * (1 - t))) = 1 := by
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ 4 * (1 - t)),
      min_eq_right (by linarith : (1 : ℝ) ≤ 4 * t)]
  rw [hm, mul_one]

lemma imWave_mid {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 3 / 4) :
    imWave t = 4 * t - 2 := by
  dsimp only [imWave]
  rw [min_eq_left (by linarith : 4 * t - 2 ≤ 4 * (1 - t)),
    max_eq_right (by linarith : -4 * t ≤ 4 * t - 2)]

def hilbertWitnessMap (n : ℕ) : C(HilbertCube × unitInterval, ℂ) where
  toFun p := ∑ i : Fin (n + 1),
    ((reWave (p.1 i.val : ℝ) (clamp01 ((n + 1 : ℝ) * (p.2 : ℝ) - (i.val : ℝ))) : ℂ) +
      Complex.I * (imWave (clamp01 ((n + 1 : ℝ) * (p.2 : ℝ) - (i.val : ℝ))) : ℂ))
  continuous_toFun := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hcl : Continuous (fun p : HilbertCube × unitInterval =>
        clamp01 ((n + 1 : ℝ) * (p.2 : ℝ) - (i.val : ℝ))) :=
      continuous_const.max <| continuous_const.min <|
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const
    have hxi : Continuous (fun p : HilbertCube × unitInterval => (p.1 i.val : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply i.val).comp continuous_fst)
    have hre : Continuous (fun p : HilbertCube × unitInterval =>
        reWave (p.1 i.val : ℝ) (clamp01 ((n + 1 : ℝ) * (p.2 : ℝ) - (i.val : ℝ)))) :=
      ((continuous_const.mul hxi).sub continuous_const).mul <|
        (continuous_const.mul hcl).min
          (continuous_const.min (continuous_const.mul (continuous_const.sub hcl)))
    have him : Continuous (fun p : HilbertCube × unitInterval =>
        imWave (clamp01 ((n + 1 : ℝ) * (p.2 : ℝ) - (i.val : ℝ)))) :=
      (continuous_const.mul hcl).max <|
        ((continuous_const.mul hcl).sub continuous_const).min
          (continuous_const.mul (continuous_const.sub hcl))
    exact (Complex.continuous_ofReal.comp hre).add
      (continuous_const.mul (Complex.continuous_ofReal.comp him))

lemma hilbertWitnessMap_norm_le (n : ℕ) : ‖hilbertWitnessMap n‖ ≤ 2 := by
  refine (ContinuousMap.norm_le _ (by norm_num)).mpr fun p => ?_
  rcases p with ⟨x, y⟩
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  let iNat : ℕ := min (Nat.floor ((n + 1 : ℝ) * (y : ℝ))) n
  have hilt : iNat < n + 1 := Nat.lt_succ_of_le (Nat.min_le_right _ _)
  let i₀ : Fin (n + 1) := ⟨iNat, hilt⟩
  have hcl_zero_or_one : ∀ i : Fin (n + 1), i ≠ i₀ →
      clamp01 ((n + 1 : ℝ) * (y : ℝ) - (i.val : ℝ)) = 0 ∨
      clamp01 ((n + 1 : ℝ) * (y : ℝ) - (i.val : ℝ)) = 1 := by
    intro i hi
    have hne : i.val ≠ iNat := fun h => hi (Fin.ext h)
    have hy0 := y.2.1; have hy1 := y.2.2
    have hu0 : (iNat : ℝ) ≤ (n + 1 : ℝ) * (y : ℝ) :=
      le_trans (Nat.cast_le.mpr (Nat.min_le_left _ _)) (Nat.floor_le (by positivity))
    have hu1 : (n + 1 : ℝ) * (y : ℝ) ≤ (iNat : ℝ) + 1 := by
      by_cases hfl : Nat.floor ((n + 1 : ℝ) * (y : ℝ)) ≤ n
      · have : iNat = Nat.floor ((n + 1 : ℝ) * (y : ℝ)) := min_eq_left hfl
        rw [this]; exact (Nat.lt_floor_add_one _).le
      · have : iNat = n := min_eq_right (le_of_not_ge hfl)
        rw [this]; nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      have hge1 : (1 : ℝ) ≤ (n + 1 : ℝ) * (y : ℝ) - (i.val : ℝ) := by
        have : (i.val : ℝ) + 1 ≤ (iNat : ℝ) := by exact_mod_cast hlt
        linarith
      dsimp only [clamp01]
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    · left
      have hle0 : (n + 1 : ℝ) * (y : ℝ) - (i.val : ℝ) ≤ 0 := by
        have : (iNat : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
        linarith
      dsimp only [clamp01]
      rw [min_eq_right (by linarith), max_eq_left hle0]
  have hsingle : hilbertWitnessMap n (x, y) =
      ((reWave (x i₀.val : ℝ) (clamp01 ((n + 1 : ℝ) * (y : ℝ) - (i₀.val : ℝ))) : ℂ) +
        Complex.I * (imWave (clamp01 ((n + 1 : ℝ) * (y : ℝ) - (i₀.val : ℝ))) : ℂ)) := by
    change ∑ i : Fin (n + 1), _ = _
    rw [Finset.sum_eq_single i₀]
    · intro i _ hi
      rcases hcl_zero_or_one i hi with h0 | h1
      · rw [h0, reWave_zero, imWave_zero]; simp
      · rw [h1, reWave_one, imWave_one]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle]
  set t := clamp01 ((n + 1 : ℝ) * (y : ℝ) - (i₀.val : ℝ))
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  calc ‖(reWave (x i₀.val : ℝ) t : ℂ) + Complex.I * (imWave t : ℂ)‖
      ≤ ‖(reWave (x i₀.val : ℝ) t : ℂ)‖ + ‖Complex.I * (imWave t : ℂ)‖ := norm_add_le _ _
    _ = |reWave (x i₀.val : ℝ) t| + |imWave t| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 + 1 := add_le_add (abs_reWave_le_one (x i₀.val).2.1 (x i₀.val).2.2 ht0 ht1)
          (abs_imWave_le_one ht0 ht1)
    _ = 2 := by norm_num

def hilbertWitness : ℕ →ᵇ C(HilbertCube × unitInterval, ℂ) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    hilbertWitnessMap continuous_of_discreteTopology 2 hilbertWitnessMap_norm_le

lemma hilbertWitness_on_mid (n : ℕ) (i₀ : Fin (n + 1)) (x : HilbertCube) (τ : unitInterval) :
    let y : unitInterval := ⟨((i₀.val : ℝ) + (1 / 4 + (τ : ℝ) / 2)) / (n + 1 : ℝ),
      div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i₀.val, τ.2.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by
        have hi : (i₀.val : ℝ) + 1 ≤ (n + 1 : ℝ) := by exact_mod_cast i₀.isLt
        linarith [τ.2.2])⟩
    (hilbertWitness n (x, y)).re = 2 * (x i₀.val : ℝ) - 1 ∧
    (hilbertWitness n (x, y)).im = 2 * (τ : ℝ) - 1 := by
  intro y
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have harg : (n + 1 : ℝ) * (y : ℝ) - (i₀.val : ℝ) = 1 / 4 + (τ : ℝ) / 2 := by
    dsimp only [y]; field_simp; ring
  have hsingle : hilbertWitness n (x, y) =
      ((reWave (x i₀.val : ℝ) (1 / 4 + (τ : ℝ) / 2) : ℂ) +
        Complex.I * (imWave (1 / 4 + (τ : ℝ) / 2) : ℂ)) := by
    change ∑ i : Fin (n + 1), _ = _
    rw [Finset.sum_eq_single i₀]
    · have hcl : clamp01 ((n + 1 : ℝ) * (y : ℝ) - (i₀.val : ℝ)) = 1 / 4 + (τ : ℝ) / 2 := by
        rw [harg]; dsimp only [clamp01]
        rw [min_eq_right (by linarith [τ.2.2]), max_eq_right (by linarith [τ.2.1])]
      rw [hcl]
    · intro i _ hi
      have hne : i.val ≠ i₀.val := fun h => hi (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hge1 : (1 : ℝ) ≤ (n + 1 : ℝ) * (y : ℝ) - (i.val : ℝ) := by
          have : (i.val : ℝ) + 1 ≤ (i₀.val : ℝ) := by exact_mod_cast hlt
          linarith [harg, τ.2.1]
        have hcl : clamp01 ((n + 1 : ℝ) * (y : ℝ) - (i.val : ℝ)) = 1 := by
          dsimp only [clamp01]; rw [min_eq_left hge1, max_eq_right zero_le_one]
        rw [hcl, reWave_one, imWave_one]; simp
      · have hle0 : (n + 1 : ℝ) * (y : ℝ) - (i.val : ℝ) ≤ 0 := by
          have : (i₀.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
          linarith [harg, τ.2.2]
        have hcl : clamp01 ((n + 1 : ℝ) * (y : ℝ) - (i.val : ℝ)) = 0 := by
          dsimp only [clamp01]; rw [min_eq_right (by linarith), max_eq_left hle0]
        rw [hcl, reWave_zero, imWave_zero]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle, reWave_mid _ (by linarith [τ.2.1]) (by linarith [τ.2.2]),
    imWave_mid (by linarith [τ.2.1]) (by linarith [τ.2.2])]
  constructor
  · simp
  · simp; ring

/-- Algebraic norm characterization for any ultrapower `C(Y)_V` over a discrete index set `I`. -/
lemma ultrapowerNormGen_le_iff_isUnit {Y I : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace I] [DiscreteTopology I] (V : Ultrafilter I)
    (a : UltrapowerCGen Y I V) {r : ℝ} (hr : 0 ≤ r) :
    ultrapowerNormGen a ≤ r ↔ ∀ z : ℂ, r < ‖z‖ → IsUnit (algebraMap ℂ _ z - a) := by
  constructor
  · intro hle z hz
    rcases ultrapowerMkGen_surjective V a with ⟨f₀, rfl⟩
    have hlt : ultrapowerNormGen (ultrapowerMkGen Y I V f₀) < ‖z‖ := lt_of_le_of_lt hle hz
    have hne : {s : ℝ | ∃ f : I →ᵇ C(Y, ℂ),
        ultrapowerMkGen Y I V f = ultrapowerMkGen Y I V f₀ ∧ s = ‖f‖}.Nonempty :=
      ⟨‖f₀‖, f₀, rfl, rfl⟩
    rcases exists_lt_of_csInf_lt hne hlt with ⟨s, ⟨f, hf, rfl⟩, hs⟩
    have hpos : 0 < ‖z‖ - ‖f‖ := sub_pos.mpr hs
    have hinv_cont : ∀ i : I, Continuous (fun y : Y => (z - f i y)⁻¹) := fun i =>
      (continuous_const.sub (f i).continuous).inv₀ fun y hy => by
        have h1 : ‖f i y‖ ≤ ‖f‖ :=
          (ContinuousMap.norm_coe_le_norm (f i) y).trans
            (BoundedContinuousFunction.norm_coe_le_norm f i)
        have h2 : z = f i y := sub_eq_zero.mp hy
        linarith [h2 ▸ h1]
    let g : I →ᵇ C(Y, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun i => ⟨fun y => (z - f i y)⁻¹, hinv_cont i⟩)
      continuous_of_discreteTopology ((‖z‖ - ‖f‖)⁻¹)
      (fun i => (ContinuousMap.norm_le _ (by positivity)).mpr fun y => by
        rw [ContinuousMap.coe_mk, norm_inv]
        have h1 : ‖f i y‖ ≤ ‖f‖ :=
          (ContinuousMap.norm_coe_le_norm (f i) y).trans
            (BoundedContinuousFunction.norm_coe_le_norm f i)
        exact inv_anti₀ hpos (by linarith [norm_sub_norm_le z (f i y)]))
    have hmul : (algebraMap ℂ (I →ᵇ C(Y, ℂ)) z - f) * g = 1 := by
      ext i y
      change (z - f i y) * (z - f i y)⁻¹ = 1
      apply mul_inv_cancel₀
      intro hy
      have h1 : ‖f i y‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_coe_le_norm (f i) y).trans
          (BoundedContinuousFunction.norm_coe_le_norm f i)
      have h2 : z = f i y := sub_eq_zero.mp hy
      linarith [h2 ▸ h1]
    refine isUnit_iff_exists_inv.mpr ⟨ultrapowerMkGen Y I V g, ?_⟩
    rw [← hf, ← AlgHom.commutes (ultrapowerMkGen Y I V), ← map_sub, ← map_mul, hmul, map_one]
  · intro hall
    by_contra hgt
    push Not at hgt
    rcases ultrapowerMkGen_surjective V a with ⟨f, rfl⟩
    rcases exists_tendsto_norm_ultrapower V f with ⟨R, _, hR⟩
    rw [ultrapowerNormGen_eq_lim V f hR] at hgt
    have hRpos : 0 < R := lt_of_le_of_lt hr hgt
    have hpos_mem : {i : I | 0 < ‖f i‖} ∈ (V : Filter I) := hR.eventually (lt_mem_nhds hRpos)
    have hneY : Nonempty Y := by
      rcases (V : Filter I).nonempty_of_mem hpos_mem with ⟨i, hi⟩
      by_contra hEmp
      have hEmp' : IsEmpty Y := not_nonempty_iff.mp hEmp
      have h0 : ‖f i‖ ≤ 0 := (ContinuousMap.norm_le (f i) le_rfl).mpr fun y => hEmp'.elim y
      have hpos : 0 < ‖f i‖ := Set.mem_ofPred_eq.mp hi
      linarith
    have hmax : ∀ i : I, ∃ y : Y, ‖f i y‖ = ‖f i‖ := fun i => by
      rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty
          (continuous_norm.comp (f i).continuous).continuousOn with ⟨y, _, hy⟩
      refine ⟨y, le_antisymm (ContinuousMap.norm_coe_le_norm (f i) y) ?_⟩
      exact (ContinuousMap.norm_le (f i) (norm_nonneg _)).mpr fun y' => hy (Set.mem_univ y')
    choose ym hym using hmax
    rcases exists_tendsto_of_bounded_complex V (fun i => f i (ym i)) ‖f‖
        (fun i => (ContinuousMap.norm_coe_le_norm (f i) (ym i)).trans
          (BoundedContinuousFunction.norm_coe_le_norm f i)) with ⟨z₀, _, hz₀⟩
    have hz₀_norm : ‖z₀‖ = R := by
      have ht1 : Tendsto (fun i => ‖f i (ym i)‖) (V : Filter I) (nhds ‖z₀‖) :=
        continuous_norm.continuousAt.tendsto.comp hz₀
      have ht2 : Tendsto (fun i => ‖f i (ym i)‖) (V : Filter I) (nhds R) := by
        simpa [hym] using hR
      exact tendsto_nhds_unique ht1 ht2
    have hu : IsUnit (algebraMap ℂ _ z₀ - ultrapowerMkGen Y I V f) := hall z₀ (hz₀_norm.symm ▸ hgt)
    rcases isUnit_iff_exists_inv.mp hu with ⟨qv, hqv⟩
    rcases ultrapowerMkGen_surjective V qv with ⟨g, rfl⟩
    have hmul0 : Tendsto (fun i => ‖((algebraMap ℂ (I →ᵇ C(Y, ℂ)) z₀ - f) * g - 1) i‖)
        (V : Filter I) (nhds 0) :=
      (ultrapowerMkGen_eq_zero_iff V _).mp (by
        rw [map_sub, map_mul, map_sub, AlgHom.commutes, map_one, hqv, sub_self])
    have hA1 : {i : I | ‖((algebraMap ℂ (I →ᵇ C(Y, ℂ)) z₀ - f) * g - 1) i‖ < 1 / 2} ∈
        (V : Filter I) :=
      hmul0.eventually (gt_mem_nhds (by norm_num))
    have hA2 : {i : I | ‖z₀ - f i (ym i)‖ * (‖g‖ + 1) < 1 / 2} ∈ (V : Filter I) := by
      have hposG : (0 : ℝ) < ‖g‖ + 1 := by linarith [norm_nonneg g]
      have hd : Tendsto (fun i => ‖z₀ - f i (ym i)‖) (V : Filter I) (nhds 0) := by
        have := (tendsto_iff_norm_sub_tendsto_zero.mp hz₀)
        exact this.congr fun i => norm_sub_rev _ _
      have hmul := hd.mul (tendsto_const_nhds (x := ‖g‖ + 1))
      rw [zero_mul] at hmul
      exact hmul.eventually (gt_mem_nhds (by norm_num))
    rcases (V : Filter I).nonempty_of_mem (Filter.inter_mem hA1 hA2) with ⟨i, hi1, hi2⟩
    have hpt : ‖(z₀ - f i (ym i)) * g i (ym i) - 1‖ < 1 / 2 :=
      (ContinuousMap.norm_coe_le_norm _ (ym i)).trans_lt hi1
    have hbd : ‖(z₀ - f i (ym i)) * g i (ym i)‖ < 1 / 2 := by
      rw [norm_mul]
      have hg_le : ‖g i (ym i)‖ ≤ ‖g‖ + 1 := by
        have := (ContinuousMap.norm_coe_le_norm (g i) (ym i)).trans
          (BoundedContinuousFunction.norm_coe_le_norm g i)
        linarith
      exact (mul_le_mul_of_nonneg_left hg_le (norm_nonneg _)).trans_lt hi2
    have h1 : (1 : ℝ) ≤
        ‖(z₀ - f i (ym i)) * g i (ym i) - 1‖ + ‖(z₀ - f i (ym i)) * g i (ym i)‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖((z₀ - f i (ym i)) * g i (ym i)) - ((z₀ - f i (ym i)) * g i (ym i) - 1)‖ := by ring_nf
        _ ≤ ‖(z₀ - f i (ym i)) * g i (ym i)‖ + ‖(z₀ - f i (ym i)) * g i (ym i) - 1‖ :=
          norm_sub_le _ _
        _ = ‖(z₀ - f i (ym i)) * g i (ym i) - 1‖ + ‖(z₀ - f i (ym i)) * g i (ym i)‖ := add_comm _ _
    linarith

/-- Algebraic norm characterization for `Fibre HilbertCube unitInterval ω
(hilbertChar ω U hproj)`. -/
lemma fibreNorm_le_iff_isUnit_hilbert (ω : Ultrafilter ℕ) (U : Ultrafilter (ℕ × HilbertCube))
    (hproj : ∀ A ∈ (ω : Filter ℕ),
      (A ×ˢ (Set.univ : Set HilbertCube)) ∈ (U : Filter (ℕ × HilbertCube)))
    (b : Fibre HilbertCube unitInterval ω (hilbertChar ω U hproj)) {r : ℝ} (_hr : 0 ≤ r) :
    fibreNorm b ≤ r ↔ ∀ z : ℂ, r < ‖z‖ → IsUnit (algebraMap ℂ _ z - b) := by
  let χ := hilbertChar ω U hproj
  constructor
  · intro hle z hz
    rcases fibreMk_surjective ω χ b with ⟨F₀, rfl⟩
    have hlt : fibreNorm (fibreMk HilbertCube unitInterval ω χ F₀) < ‖z‖ := lt_of_le_of_lt hle hz
    have hne : {s : ℝ | ∃ F : ℕ →ᵇ C(HilbertCube × unitInterval, ℂ),
        fibreMk HilbertCube unitInterval ω χ F = fibreMk HilbertCube unitInterval ω χ F₀ ∧
        s = ‖F‖}.Nonempty := ⟨‖F₀‖, F₀, rfl, rfl⟩
    rcases exists_lt_of_csInf_lt hne hlt with ⟨s, ⟨F, hF, rfl⟩, hs⟩
    have hpos : 0 < ‖z‖ - ‖F‖ := sub_pos.mpr hs
    have hinv_cont : ∀ n : ℕ, Continuous (fun p : HilbertCube × unitInterval => (z - F n p)⁻¹) :=
      fun n => (continuous_const.sub (F n).continuous).inv₀ fun p hp => by
        have h1 : ‖F n p‖ ≤ ‖F‖ :=
          (ContinuousMap.norm_coe_le_norm (F n) p).trans
            (BoundedContinuousFunction.norm_coe_le_norm F n)
        have h2 : z = F n p := sub_eq_zero.mp hp
        linarith [h2 ▸ h1]
    let G : ℕ →ᵇ C(HilbertCube × unitInterval, ℂ) :=
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun n => ⟨fun p => (z - F n p)⁻¹, hinv_cont n⟩)
        continuous_of_discreteTopology ((‖z‖ - ‖F‖)⁻¹)
        (fun n => (ContinuousMap.norm_le _ (by positivity)).mpr fun p => by
          rw [ContinuousMap.coe_mk, norm_inv]
          have h1 : ‖F n p‖ ≤ ‖F‖ :=
            (ContinuousMap.norm_coe_le_norm (F n) p).trans
              (BoundedContinuousFunction.norm_coe_le_norm F n)
          exact inv_anti₀ hpos (by linarith [norm_sub_norm_le z (F n p)]))
    have hmul : (constSeq z - F) * G = 1 := by
      ext n p
      change (constSeq z n p - F n p) * (z - F n p)⁻¹ = 1
      rw [constSeq_apply]
      apply mul_inv_cancel₀
      intro hp
      have h1 : ‖F n p‖ ≤ ‖F‖ :=
        (ContinuousMap.norm_coe_le_norm (F n) p).trans
          (BoundedContinuousFunction.norm_coe_le_norm F n)
      have h2 : z = F n p := sub_eq_zero.mp hp
      linarith [h2 ▸ h1]
    refine isUnit_iff_exists_inv.mpr ⟨fibreMk HilbertCube unitInterval ω χ G, ?_⟩
    rw [← hF, ← fibreMk_constSeq ω χ z, ← fibreMk_sub_eq, ← fibreMk_mul_eq, hmul, fibreMk_one_eq]
  · intro hall
    by_contra hgt
    push Not at hgt
    rcases fibreMk_surjective ω χ b with ⟨F, rfl⟩
    set R := fibreNorm (fibreMk HilbertCube unitInterval ω χ F)
    have hR_tendsto : Tendsto (fun p : ℕ × HilbertCube => ‖(F p.1).curry p.2‖)
        (U : Filter (ℕ × HilbertCube)) (nhds R) := by
      have ht := hilbertChar_tendsto ω U hproj (sliceNormSeq F)
      rw [← fibreNorm_eq_chi_sliceNorm ω χ F] at ht
      have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
      have hre' : Tendsto (fun p : ℕ × HilbertCube => (sliceNormSeq F p.1 p.2).re)
          (U : Filter (ℕ × HilbertCube)) (nhds R) := by
        simpa only [Function.comp_def, Complex.ofReal_re] using hre
      exact hre'.congr fun p => by simp [sliceNormSeq, sliceNormMap]
    have hmax : ∀ p : ℕ × HilbertCube, ∃ y : unitInterval, ‖F p.1 (p.2, y)‖ = ‖(F p.1).curry p.2‖ :=
      fun p => by
        rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty
            (continuous_norm.comp ((F p.1).curry p.2).continuous).continuousOn with ⟨y, _, hy⟩
        refine ⟨y, le_antisymm (ContinuousMap.norm_coe_le_norm ((F p.1).curry p.2) y) ?_⟩
        exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y' => hy (Set.mem_univ y')
    choose ym hym using hmax
    rcases exists_tendsto_of_bounded_complex U (fun p => F p.1 (p.2, ym p)) ‖F‖
        (fun p => (ContinuousMap.norm_coe_le_norm (F p.1) (p.2, ym p)).trans
          (BoundedContinuousFunction.norm_coe_le_norm F p.1)) with ⟨z₀, _, hz₀⟩
    have hz₀_norm : ‖z₀‖ = R := by
      have ht1 : Tendsto (fun p => ‖F p.1 (p.2, ym p)‖)
          (U : Filter (ℕ × HilbertCube)) (nhds ‖z₀‖) :=
        continuous_norm.continuousAt.tendsto.comp hz₀
      have ht2 : Tendsto (fun p => ‖F p.1 (p.2, ym p)‖)
          (U : Filter (ℕ × HilbertCube)) (nhds R) := by
        simpa [hym] using hR_tendsto
      exact tendsto_nhds_unique ht1 ht2
    have hu : IsUnit (algebraMap ℂ _ z₀ - fibreMk HilbertCube unitInterval ω χ F) :=
      hall z₀ (hz₀_norm.symm ▸ hgt)
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
    rcases fibreMk_surjective ω χ v with ⟨H, rfl⟩
    let E : ℕ →ᵇ C(HilbertCube × unitInterval, ℂ) := (constSeq z₀ - F) * H - 1
    have hE0 : fibreMk HilbertCube unitInterval ω χ E = 0 := by
      dsimp only [E]
      rw [fibreMk_sub_eq, fibreMk_mul_eq, fibreMk_sub_eq, fibreMk_constSeq, fibreMk_one_eq,
        hv, sub_self]
    have hE_tendsto : Tendsto (fun p : ℕ × HilbertCube => ‖(E p.1).curry p.2‖)
        (U : Filter (ℕ × HilbertCube)) (nhds 0) := by
      have hχ0 : χ (ultrapowerMk HilbertCube ω (sliceNormSeq E)) = 0 := by
        rw [← fibreNorm_eq_chi_sliceNorm ω χ E, hE0, (fibreNorm_eq_zero_iff ω χ 0).mpr rfl,
          Complex.ofReal_zero]
      have ht := hilbertChar_tendsto ω U hproj (sliceNormSeq E)
      change Tendsto (fun p => sliceNormSeq E p.1 p.2) (U : Filter (ℕ × HilbertCube))
        (nhds (χ (ultrapowerMk HilbertCube ω (sliceNormSeq E)))) at ht
      rw [hχ0] at ht
      have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
      have hre' : Tendsto (fun p : ℕ × HilbertCube => (sliceNormSeq E p.1 p.2).re)
          (U : Filter (ℕ × HilbertCube)) (nhds 0) := by
        simpa only [Function.comp_def, Complex.zero_re] using hre
      exact hre'.congr fun p => by simp [sliceNormSeq, sliceNormMap]
    have hA1 : {p : ℕ × HilbertCube | ‖(E p.1).curry p.2‖ < 1 / 2} ∈
        (U : Filter (ℕ × HilbertCube)) :=
      hE_tendsto.eventually (gt_mem_nhds (by norm_num))
    have hA2 : {p : ℕ × HilbertCube | ‖z₀ - F p.1 (p.2, ym p)‖ * (‖H‖ + 1) < 1 / 2} ∈
        (U : Filter (ℕ × HilbertCube)) := by
      have hd : Tendsto (fun p => ‖z₀ - F p.1 (p.2, ym p)‖)
          (U : Filter (ℕ × HilbertCube)) (nhds 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hz₀).congr fun p => norm_sub_rev _ _
      have hmul := hd.mul (tendsto_const_nhds (x := ‖H‖ + 1))
      rw [zero_mul] at hmul
      exact hmul.eventually (gt_mem_nhds (by norm_num))
    rcases (U : Filter (ℕ × HilbertCube)).nonempty_of_mem (Filter.inter_mem hA1 hA2) with
      ⟨p, hp1, hp2⟩
    have hpt : ‖(z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p) - 1‖ < 1 / 2 := by
      have heq : (E p.1).curry p.2 (ym p) = (z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p) - 1 := by
        change (constSeq z₀ p.1 (p.2, ym p) - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p) - 1 = _
        rw [constSeq_apply]
      rw [← heq]
      exact (ContinuousMap.norm_coe_le_norm ((E p.1).curry p.2) (ym p)).trans_lt hp1
    have hbd : ‖(z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p)‖ < 1 / 2 := by
      rw [norm_mul]
      have hH_le : ‖H p.1 (p.2, ym p)‖ ≤ ‖H‖ + 1 := by
        have := (ContinuousMap.norm_coe_le_norm (H p.1) (p.2, ym p)).trans
          (BoundedContinuousFunction.norm_coe_le_norm H p.1)
        linarith
      exact (mul_le_mul_of_nonneg_left hH_le (norm_nonneg _)).trans_lt hp2
    have h1 : (1 : ℝ) ≤ ‖(z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p) - 1‖ +
        ‖(z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p)‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖((z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p)) -
              ((z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p) - 1)‖ := by ring_nf
        _ ≤ ‖(z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p)‖ +
              ‖(z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p) - 1‖ := norm_sub_le _ _
        _ = ‖(z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p) - 1‖ +
              ‖(z₀ - F p.1 (p.2, ym p)) * H p.1 (p.2, ym p)‖ := add_comm _ _
    linarith

/-- Part (4b): Hilbert cube fibre fails `HasDenseUnits` and is not `ℂ`-algebra isomorphic to any
ultrapower of `C([0, 1])`. -/
theorem part4b_hilbert_fibre (ω : Ultrafilter ℕ) (hω : IsFreeUltrafilter ω) :
    ∃ χ : UltrapowerC HilbertCube ω →ₐ[ℂ] ℂ,
      (∃ b : Fibre HilbertCube unitInterval ω χ,
        ∀ u : Fibre HilbertCube unitInterval ω χ,
          IsUnit u → (1 / 4 : ℝ) ≤ fibreNorm (b - u)) ∧
      (∀ (I : Type) [TopologicalSpace I] [DiscreteTopology I] (V : Ultrafilter I),
        IsEmpty (Fibre HilbertCube unitInterval ω χ ≃ₐ[ℂ]
          UltrapowerCGen unitInterval I V)) := by
  rcases exists_hilbert_ultrafilter hω with ⟨U, hproj, havoid⟩
  let χ := hilbertChar ω U hproj
  let b := fibreMk HilbertCube unitInterval ω χ hilbertWitness
  have hdist : ∀ u : Fibre HilbertCube unitInterval ω χ,
      IsUnit u → (1 / 4 : ℝ) ≤ fibreNorm (b - u) := by
    intro u hu
    by_contra hlt
    push Not at hlt
    rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
    rcases fibreMk_surjective ω χ u with ⟨G, rfl⟩
    rcases fibreMk_surjective ω χ v with ⟨H, rfl⟩
    let S : Set (ℕ × HilbertCube) :=
      {p | (∀ y : unitInterval, G p.1 (p.2, y) ≠ 0) ∧
        ‖(hilbertWitness p.1 - G p.1).curry p.2‖ < 1 / 4}
    -- First show `S ∈ U`
    have hS_mem : S ∈ (U : Filter (ℕ × HilbertCube)) := by
      have hGH0 : fibreMk HilbertCube unitInterval ω χ (G * H - 1) = 0 := by
        rw [fibreMk_sub_eq, fibreMk_mul_eq, fibreMk_one_eq, hv, sub_self]
      have hGH_t : Tendsto (fun p : ℕ × HilbertCube => ‖((G * H - 1) p.1).curry p.2‖)
          (U : Filter (ℕ × HilbertCube)) (nhds 0) := by
        have hχ0 : χ (ultrapowerMk HilbertCube ω (sliceNormSeq (G * H - 1))) = 0 := by
          rw [← fibreNorm_eq_chi_sliceNorm ω χ _, hGH0, (fibreNorm_eq_zero_iff ω χ 0).mpr rfl,
            Complex.ofReal_zero]
        have ht := hilbertChar_tendsto ω U hproj (sliceNormSeq (G * H - 1))
        change Tendsto (fun p => sliceNormSeq (G * H - 1) p.1 p.2)
          (U : Filter (ℕ × HilbertCube))
          (nhds (χ (ultrapowerMk HilbertCube ω (sliceNormSeq (G * H - 1))))) at ht
        rw [hχ0] at ht
        have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
        have hre' : Tendsto (fun p : ℕ × HilbertCube => (sliceNormSeq (G * H - 1) p.1 p.2).re)
            (U : Filter (ℕ × HilbertCube)) (nhds 0) := by
          simpa only [Function.comp_def, Complex.zero_re] using hre
        exact hre'.congr fun p => by simp [sliceNormSeq, sliceNormMap]
      have hFG_t : Tendsto (fun p : ℕ × HilbertCube => ‖(hilbertWitness p.1 - G p.1).curry p.2‖)
          (U : Filter (ℕ × HilbertCube))
          (nhds (fibreNorm (b - fibreMk HilbertCube unitInterval ω χ G))) := by
        have ht := hilbertChar_tendsto ω U hproj (sliceNormSeq (hilbertWitness - G))
        rw [← fibreNorm_eq_chi_sliceNorm ω χ (hilbertWitness - G), fibreMk_sub_eq] at ht
        have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
        have hre' : Tendsto
            (fun p : ℕ × HilbertCube => (sliceNormSeq (hilbertWitness - G) p.1 p.2).re)
            (U : Filter (ℕ × HilbertCube))
            (nhds (fibreNorm (b - fibreMk HilbertCube unitInterval ω χ G))) := by
          simpa only [Function.comp_def, Complex.ofReal_re] using hre
        exact hre'.congr fun p => by simp [sliceNormSeq, sliceNormMap]
      filter_upwards [hGH_t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hFG_t.eventually (gt_mem_nhds hlt)] with p hp1 hp2
      refine ⟨fun y hy0 => ?_, hp2⟩
      have hpt : ‖G p.1 (p.2, y) * H p.1 (p.2, y) - 1‖ < 1 / 2 :=
        (ContinuousMap.norm_coe_le_norm (((G * H - 1) p.1).curry p.2) y).trans_lt hp1
      rw [hy0, zero_mul, zero_sub, norm_neg, norm_one] at hpt
      norm_num at hpt
    -- Next show `IsBadSliceSet S` using 2D Poincaré–Miranda
    have hS_bad : IsBadSliceSet S := by
      intro n
      constructor
      · -- Openness of `{x | (n, x) ∈ S}`
        have hopen1 : IsOpen {x : HilbertCube | ∀ y : unitInterval, G n (x, y) ≠ 0} := by
          rw [isOpen_iff_forall_mem_open]
          intro x₀ hx₀
          rcases isCompact_univ.exists_isMinOn Set.univ_nonempty
              (continuous_norm.comp ((G n).curry x₀).continuous).continuousOn with ⟨y₀, _, hy₀⟩
          have hm : 0 < ‖G n (x₀, y₀)‖ := norm_pos_iff.mpr (hx₀ y₀)
          let W := {x : HilbertCube | ‖(G n).curry x - (G n).curry x₀‖ < ‖G n (x₀, y₀)‖}
          refine ⟨W, fun x hx y hy0 => ?_, ?_, ?_⟩
          · have h1 : ‖G n (x₀, y₀)‖ ≤ ‖G n (x₀, y)‖ := hy₀ (Set.mem_univ y)
            have h2 : ‖G n (x, y) - G n (x₀, y)‖ < ‖G n (x₀, y₀)‖ :=
              (ContinuousMap.norm_coe_le_norm ((G n).curry x - (G n).curry x₀) y).trans_lt hx
            rw [hy0, zero_sub, norm_neg] at h2
            linarith
          · exact isOpen_lt (continuous_norm.comp ((G n).curry.continuous.sub continuous_const))
              continuous_const
          · change ‖(G n).curry x₀ - (G n).curry x₀‖ < ‖G n (x₀, y₀)‖
            rw [sub_self, norm_zero]; exact hm
        have hopen2 : IsOpen {x : HilbertCube | ‖(hilbertWitness n - G n).curry x‖ < 1 / 4} :=
          isOpen_lt (continuous_norm.comp (hilbertWitness n - G n).curry.continuous)
            continuous_const
        exact hopen1.inter hopen2
      · -- No path crossing coordinate `i : Fin (n + 1)` from `0` to `1`
        intro i a b γ ha hb hsub
        let yMap : unitInterval → unitInterval := fun τ =>
          ⟨((i.val : ℝ) + (1 / 4 + (τ : ℝ) / 2)) / (n + 1 : ℝ),
            div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i.val, τ.2.1]) (by positivity),
            (div_le_one (by positivity)).mpr (by
              have hi : (i.val : ℝ) + 1 ≤ (n + 1 : ℝ) := by exact_mod_cast i.isLt
              linarith [τ.2.2])⟩
        have hyMap_cont : Continuous yMap := Continuous.subtype_mk
          ((continuous_const.add
            (continuous_const.add (continuous_subtype_val.div_const 2))).div_const _) _
        let g2 : (Fin 2 → unitInterval) → (Fin 2 → ℝ) := fun p j =>
          if j.val = 0 then (G n (γ (p 0), yMap (p 1))).re
          else (G n (γ (p 0), yMap (p 1))).im
        have hg2_cont : Continuous g2 := by
          refine continuous_pi fun j => ?_
          have hcomp : Continuous (fun p : Fin 2 → unitInterval => G n (γ (p 0), yMap (p 1))) :=
            (G n).continuous.comp
              ((γ.continuous.comp (continuous_apply 0)).prodMk
                (hyMap_cont.comp (continuous_apply 1)))
          fin_cases j
          · exact Complex.continuous_re.comp hcomp
          · exact Complex.continuous_im.comp hcomp
        have hclose : ∀ p : Fin 2 → unitInterval,
            ‖hilbertWitness n (γ (p 0), yMap (p 1)) - G n (γ (p 0), yMap (p 1))‖ < 1 / 4 := by
          intro p
          have hmem : γ (p 0) ∈ {x : HilbertCube | (n, x) ∈ S} := hsub ⟨p 0, rfl⟩
          exact (ContinuousMap.norm_coe_le_norm
            ((hilbertWitness n - G n).curry (γ (p 0))) (yMap (p 1))).trans_lt hmem.2
        have h0 : ∀ (p : Fin 2 → unitInterval) (j : Fin 2), (p j : ℝ) = 0 → g2 p j < 0 := by
          intro p j hpj
          have hmid := hilbertWitness_on_mid n i (γ (p 0)) (p 1)
          have hcl := hclose p
          fin_cases j
          · have hp0 : p 0 = 0 := Subtype.ext hpj
            have hreF : (hilbertWitness n (γ (p 0), yMap (p 1))).re = -1 := by
              rw [hmid.1, hp0, γ.source, ha]; norm_num
            have hre_diff : |(hilbertWitness n (γ (p 0), yMap (p 1))).re -
                (G n (γ (p 0), yMap (p 1))).re| < 1 / 4 := by
              have := (Complex.abs_re_le_norm _).trans_lt hcl
              simpa using this
            dsimp only [g2]; simp only [↓reduceIte]
            rw [hreF, abs_lt] at hre_diff; linarith
          · have hp1 : (p 1 : ℝ) = 0 := hpj
            have himF : (hilbertWitness n (γ (p 0), yMap (p 1))).im = -1 := by
              rw [hmid.2, hp1]; norm_num
            have him_diff : |(hilbertWitness n (γ (p 0), yMap (p 1))).im -
                (G n (γ (p 0), yMap (p 1))).im| < 1 / 4 := by
              have := (Complex.abs_im_le_norm _).trans_lt hcl
              simpa using this
            dsimp only [g2]; simp only [one_ne_zero, ↓reduceIte]
            rw [himF, abs_lt] at him_diff; linarith
        have h1 : ∀ (p : Fin 2 → unitInterval) (j : Fin 2), (p j : ℝ) = 1 → 0 < g2 p j := by
          intro p j hpj
          have hmid := hilbertWitness_on_mid n i (γ (p 0)) (p 1)
          have hcl := hclose p
          fin_cases j
          · have hp0 : p 0 = 1 := Subtype.ext hpj
            have hreF : (hilbertWitness n (γ (p 0), yMap (p 1))).re = 1 := by
              rw [hmid.1, hp0, γ.target, hb]; norm_num
            have hre_diff : |(hilbertWitness n (γ (p 0), yMap (p 1))).re -
                (G n (γ (p 0), yMap (p 1))).re| < 1 / 4 := by
              have := (Complex.abs_re_le_norm _).trans_lt hcl
              simpa using this
            dsimp only [g2]; simp only [↓reduceIte]
            rw [hreF, abs_lt] at hre_diff; linarith
          · have hp1 : (p 1 : ℝ) = 1 := hpj
            have himF : (hilbertWitness n (γ (p 0), yMap (p 1))).im = 1 := by
              rw [hmid.2, hp1]; norm_num
            have him_diff : |(hilbertWitness n (γ (p 0), yMap (p 1))).im -
                (G n (γ (p 0), yMap (p 1))).im| < 1 / 4 := by
              have := (Complex.abs_im_le_norm _).trans_lt hcl
              simpa using this
            dsimp only [g2]; simp only [one_ne_zero, ↓reduceIte]
            rw [himF, abs_lt] at him_diff; linarith
        rcases poincare_miranda_strict 2 g2 hg2_cont h0 h1 with ⟨p₀, hp₀⟩
        have hzero : G n (γ (p₀ 0), yMap (p₀ 1)) = 0 :=
          Complex.ext (by simpa [g2] using hp₀ 0) (by simpa [g2] using hp₀ 1)
        exact (hsub ⟨p₀ 0, rfl⟩).1 (yMap (p₀ 1)) hzero
    -- Contradiction: `S ∈ U` and `Sᶜ ∈ U`
    have hSc_mem : Sᶜ ∈ (U : Filter (ℕ × HilbertCube)) := havoid S hS_bad
    rcases (U : Filter (ℕ × HilbertCube)).nonempty_of_mem (Filter.inter_mem hS_mem hSc_mem) with
      ⟨_, h1, h2⟩
    exact h2 h1
  refine ⟨χ, ⟨b, hdist⟩, fun I _ _ V => ⟨fun e => ?_⟩⟩
  -- Transfer `HasDenseUnits` across `e` using the purely algebraic norm characterization
  have he_norm : ∀ a : Fibre HilbertCube unitInterval ω χ,
      ultrapowerNormGen (e a) = fibreNorm a := by
    intro a
    have ha_nn : 0 ≤ fibreNorm a := fibreNorm_nonneg a
    have hea_nn : 0 ≤ ultrapowerNormGen (e a) := ultrapowerNormGen_nonneg (e a)
    apply le_antisymm
    · rw [ultrapowerNormGen_le_iff_isUnit V (e a) ha_nn]
      intro z hz
      have hu : IsUnit (algebraMap ℂ _ z - a) :=
        (fibreNorm_le_iff_isUnit_hilbert ω U hproj a ha_nn).mp le_rfl z hz
      have heq : e (algebraMap ℂ _ z - a) = algebraMap ℂ _ z - e a := by
        rw [map_sub, AlgEquiv.commutes]
      rw [← heq]
      exact hu.map e.toRingHom
    · rw [fibreNorm_le_iff_isUnit_hilbert ω U hproj a hea_nn]
      intro z hz
      have hu : IsUnit (algebraMap ℂ _ z - e a) :=
        (ultrapowerNormGen_le_iff_isUnit V (e a) hea_nn).mp le_rfl z hz
      have heq : e.symm (algebraMap ℂ _ z - e a) = algebraMap ℂ _ z - a := by
        rw [map_sub, AlgEquiv.commutes, AlgEquiv.symm_apply_apply]
      rw [← heq]
      exact hu.map e.symm.toRingHom
  rcases hasDenseUnits_ultrapower_unitInterval I V (e b) (1 / 4) (by norm_num) with
    ⟨v, hv, hv_dist⟩
  have hu : IsUnit (e.symm v) := hv.map e.symm.toRingHom
  have hge := hdist (e.symm v) hu
  have hEq : fibreNorm (b - e.symm v) = ultrapowerNormGen (e b - v) := by
    rw [← he_norm (b - e.symm v), map_sub, AlgEquiv.apply_symm_apply]
  linarith

/-! ### Section 7: Part (5) Sharp 1D Contrast — Every Fibre over `[0, 1]^ω` Has Dense Units -/

/-- Helper: `χ` maps `max 0 (min 1 g)` to `max 0 (min 1 (χ g))` on real-valued bounded sequences,
in particular mapping it to `1` whenever `(χ g).re ≥ 1`. -/
lemma chi_clamp01_eq_one {X : Type*} [TopologicalSpace X] [CompactSpace X] {ω : Ultrafilter ℕ}
    (χ : UltrapowerC X ω →ₐ[ℂ] ℂ) (g : ℕ →ᵇ C(X, ℂ))
    (hreal : ∀ n x, (g n x).im = 0) (hge : 1 ≤ (χ (ultrapowerMk X ω g)).re) :
    let d : ℕ →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => ⟨fun x => ((clamp01 (g n x).re : ℝ) : ℂ),
        Complex.continuous_ofReal.comp <|
          continuous_const.max
            (continuous_const.min (Complex.continuous_re.comp (g n).continuous))⟩)
      continuous_of_discreteTopology 1
      (fun n => (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
        rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _))
    χ (ultrapowerMk X ω d) = 1 := by
  intro d
  -- First `gPos = max g 0` has `χ gPos = χ g` (re ≥ 1)
  let gPos : ℕ →ᵇ C(X, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => ⟨fun x => ((max (g n x).re 0 : ℝ) : ℂ),
      Complex.continuous_ofReal.comp
        ((Complex.continuous_re.comp (g n).continuous).max continuous_const)⟩)
    continuous_of_discreteTopology ‖g‖
    (fun n => (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x => by
      rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans <| (Complex.abs_re_le_norm (g n x)).trans <|
        (ContinuousMap.norm_coe_le_norm (g n) x).trans
          (BoundedContinuousFunction.norm_coe_le_norm g n)) (norm_nonneg g))
  have hχgPos : χ (ultrapowerMk X ω gPos) = (((χ (ultrapowerMk X ω g)).re : ℝ) : ℂ) := by
    have h := chi_posPart χ g hreal
    dsimp only at h
    rw [h, max_eq_left (by linarith)]
  -- Next `1 - d = max (1 - gPos) 0`, and `χ (1 - gPos) ≤ 0` so `χ (1 - d) = 0`
  let h1 : ℕ →ᵇ C(X, ℂ) := 1 - gPos
  have hh1_real : ∀ n x, (h1 n x).im = 0 := fun n x => by simp [h1, gPos]
  have hχh1_re : (χ (ultrapowerMk X ω h1)).re ≤ 0 := by
    simp only [h1, map_sub, map_one, hχgPos, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hd_eq : 1 - d = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => ⟨fun x => ((max (h1 n x).re 0 : ℝ) : ℂ),
        Complex.continuous_ofReal.comp
          ((Complex.continuous_re.comp (h1 n).continuous).max continuous_const)⟩)
      continuous_of_discreteTopology ‖h1‖
      (fun n => (ContinuousMap.norm_le _ (norm_nonneg h1)).mpr fun x => by
        rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans <| (Complex.abs_re_le_norm (h1 n x)).trans <|
          (ContinuousMap.norm_coe_le_norm (h1 n) x).trans
            (BoundedContinuousFunction.norm_coe_le_norm h1 n)) (norm_nonneg h1)) := by
    ext n x
    apply Complex.ext
    · change 1 - max 0 (min 1 (g n x).re) = max (1 - max (g n x).re 0) 0
      by_cases h0 : (g n x).re ≤ 0
      · rw [min_eq_right (by linarith), max_eq_left h0, max_eq_right h0, sub_zero,
          max_eq_left zero_le_one]
      · push Not at h0
        rw [max_eq_left h0.le]
        by_cases h1' : (g n x).re ≤ 1
        · rw [min_eq_right h1', max_eq_right h0.le, max_eq_left (by linarith)]
        · push Not at h1'
          rw [min_eq_left h1'.le, max_eq_right zero_le_one, sub_self, max_eq_right (by linarith)]
    · change 0 - 0 = 0; ring
  have h1d0 : χ (ultrapowerMk X ω (1 - d)) = 0 := by
    rw [hd_eq]
    have h := chi_posPart χ h1 hh1_real
    dsimp only at h
    rw [h, max_eq_right hχh1_re, Complex.ofReal_zero]
  rw [map_sub, map_one, map_sub, map_one, sub_eq_zero] at h1d0
  exact h1d0.symm

/-- Part (5): For `X = unitInterval` and `Y = unitInterval`, every fibre over `X^ω` has dense
invertible elements. -/
theorem hasDenseUnits_fibre_unitInterval (ω : Ultrafilter ℕ)
    (χ : UltrapowerC unitInterval ω →ₐ[ℂ] ℂ) :
    HasDenseUnits (@fibreNorm unitInterval unitInterval _ _ _ _ ω χ) := by
  intro b ε hε
  rcases fibreMk_surjective ω χ b with ⟨F, rfl⟩
  -- For each `n`, pick a mesh `M n ≥ 1` where `F n` varies by `< ε / 4` in `x` over `1 / M n`
  have hmesh : ∀ n : ℕ, ∃ M : ℕ, 1 ≤ M ∧
      ∀ (x₁ x₂ y : unitInterval), |(x₁ : ℝ) - (x₂ : ℝ)| ≤ 1 / (M : ℝ) →
        ‖F n (x₁, y) - F n (x₂, y)‖ < ε / 4 := by
    intro n
    have hunif : UniformContinuous (F n) :=
      CompactSpace.uniformContinuous_of_continuous (F n).continuous
    rcases Metric.uniformContinuous_iff.mp hunif (ε / 4) (by positivity) with ⟨δ, hδ, hδ_unif⟩
    let M : ℕ := Nat.ceil (1 / δ) + 1
    have hM : 1 ≤ M := Nat.le_add_left 1 _
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hinvM : 1 / (M : ℝ) < δ := by
      have hgt : 1 / δ < (M : ℝ) := by
        have : (M : ℝ) = (Nat.ceil (1 / δ) : ℝ) + 1 := by simp [M]
        linarith [Nat.le_ceil (1 / δ)]
      rw [div_lt_iff₀ hMpos]
      linarith [(div_lt_iff₀ hδ).mp hgt]
    refine ⟨M, hM, fun x₁ x₂ y hx => ?_⟩
    have hdist : dist (x₁, y) (x₂, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      exact hx.trans_lt hinvM
    simpa [dist_eq_norm] using hδ_unif hdist
  choose M hM hM_osc using hmesh
  -- Two-color tent partition `e₀ + e₁ = 1` on `[0, 1]`
  let ePar (par : ℕ) : ℕ →ᵇ C(unitInterval, ℂ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => ⟨fun x =>
          ((∑ k : Fin (M n + 1), if k.val % 2 = par then tentFn (M n) k x else 0 : ℝ) : ℂ),
        Complex.continuous_ofReal.comp <| continuous_finsetSum _ fun k _ => by
          by_cases hk : k.val % 2 = par
          · simp [hk, continuous_tentFn]
          · simp [hk, continuous_const]⟩)
      continuous_of_discreteTopology 1
      (fun n => (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
        rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
        have hnn : 0 ≤ ∑ k : Fin (M n + 1), if k.val % 2 = par then tentFn (M n) k x else 0 :=
          Finset.sum_nonneg fun k _ => by split_ifs <;> [exact tentFn_nonneg _ _ _; exact le_rfl]
        rw [abs_of_nonneg hnn]
        calc ∑ k : Fin (M n + 1), (if k.val % 2 = par then tentFn (M n) k x else 0)
            ≤ ∑ k : Fin (M n + 1), tentFn (M n) k x :=
              Finset.sum_le_sum fun k _ => by
                split_ifs <;> [exact le_rfl; exact tentFn_nonneg _ _ _]
          _ = 1 := sum_tentFn_eq_one (hM n) x)
  have he_sum : ePar 0 + ePar 1 = 1 := by
    ext n x
    change ((∑ k : Fin (M n + 1), if k.val % 2 = 0 then tentFn (M n) k x else 0 : ℝ) : ℂ) +
      ((∑ k : Fin (M n + 1), if k.val % 2 = 1 then tentFn (M n) k x else 0 : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_add, ← Finset.sum_add_distrib]
    have h1 : ∑ k : Fin (M n + 1), ((if k.val % 2 = 0 then tentFn (M n) k x else 0) +
        (if k.val % 2 = 1 then tentFn (M n) k x else 0)) =
        ∑ k : Fin (M n + 1), tentFn (M n) k x :=
      Finset.sum_congr rfl fun k _ => by
        rcases Nat.mod_two_eq_zero_or_one k.val with hm0 | hm1
        · simp [hm0]
        · simp [hm1]
    rw [h1, sum_tentFn_eq_one (hM n) x, Complex.ofReal_one]
  have hχ_sum : (χ (ultrapowerMk unitInterval ω (ePar 0))).re +
      (χ (ultrapowerMk unitInterval ω (ePar 1))).re = 1 := by
    have := congrArg (fun u => (χ (ultrapowerMk unitInterval ω u)).re) he_sum
    simpa using this
  have hpar_exists : ∃ par : ℕ, (par = 0 ∨ par = 1) ∧
      1 / 2 ≤ (χ (ultrapowerMk unitInterval ω (ePar par))).re := by
    by_cases h0 : 1 / 2 ≤ (χ (ultrapowerMk unitInterval ω (ePar 0))).re
    · exact ⟨0, Or.inl rfl, h0⟩
    · exact ⟨1, Or.inr rfl, by linarith⟩
  rcases hpar_exists with ⟨par, hpar01, hχ_half⟩
  -- For each `n` and node `k` of parity `par`, approximate `F n (node k, ·)` by nonzero `g n k`
  let node (n : ℕ) (k : Fin (M n + 1)) : unitInterval :=
    ⟨(k.val : ℝ) / (M n : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (by have := hM n; positivity)).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
  have happrox : ∀ (n : ℕ) (k : Fin (M n + 1)),
      ∃ g : C(unitInterval, ℂ),
        (∀ y, ‖F n (node n k, y) - g y‖ < ε / 4) ∧ (∀ y, (ε / 4) / 4 ≤ ‖g y‖) := fun n k =>
    approx_nonzero_unitInterval ((F n).curry (node n k)) (by positivity)
  choose g hg_dist hg_low using happrox
  -- At every `x`, at most ONE index `k` of parity `par` has `tentFn (M n) k x > 0`
  have huniq_par : ∀ (n : ℕ) (x : unitInterval) (k₁ k₂ : Fin (M n + 1)),
      k₁.val % 2 = par → k₂.val % 2 = par →
      0 < tentFn (M n) k₁ x → 0 < tentFn (M n) k₂ x → k₁ = k₂ := by
    intro n x k₁ k₂ hp1 hp2 ht1 ht2
    rcases tentFn_active_pair (hM n) x with ⟨k₀, _, _, _, _, hzero⟩
    have h1 : k₁ = k₀.castSucc ∨ k₁ = k₀.succ := by
      by_contra h; push Not at h; linarith [hzero k₁ h.1 h.2]
    have h2 : k₂ = k₀.castSucc ∨ k₂ = k₀.succ := by
      by_contra h; push Not at h; linarith [hzero k₂ h.1 h.2]
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · rfl
    · simp only [Fin.val_castSucc, Fin.val_succ] at hp1 hp2; omega
    · simp only [Fin.val_castSucc, Fin.val_succ] at hp1 hp2; omega
    · rfl
  -- Define cutoff `φ_{n, k}(x) = clamp01 (8 * tentFn (M n) k x - 2)` and `G`, `H`
  let φ (n : ℕ) (k : Fin (M n + 1)) (x : unitInterval) : ℝ :=
    clamp01 (8 * tentFn (M n) k x - 2)
  have hφ_cont : ∀ n k, Continuous (φ n k) := fun n k =>
    continuous_const.max <| continuous_const.min <|
      (continuous_const.mul (continuous_tentFn (M n) k)).sub continuous_const
  have hφ_pos_imp : ∀ n k x, 0 < φ n k x → 0 < tentFn (M n) k x := by
    intro n k x hpos
    by_contra hle
    have h0 : tentFn (M n) k x = 0 := le_antisymm (not_lt.mp hle) (tentFn_nonneg _ _ _)
    dsimp only [φ, clamp01] at hpos
    rw [h0] at hpos; norm_num at hpos
  let G : ℕ →ᵇ C(unitInterval × unitInterval, ℂ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => ⟨fun p => ∑ k : Fin (M n + 1),
          if k.val % 2 = par then ((φ n k p.1 : ℝ) : ℂ) * g n k p.2 else 0,
        continuous_finsetSum _ fun k _ => by
          by_cases hk : k.val % 2 = par
          · simp only [hk, ↓reduceIte]
            exact (Complex.continuous_ofReal.comp ((hφ_cont n k).comp continuous_fst)).mul
              ((g n k).continuous.comp continuous_snd)
          · simp only [hk, ↓reduceIte]; exact continuous_const⟩)
      continuous_of_discreteTopology (‖F‖ + ε / 4)
      (fun n => (ContinuousMap.norm_le _ (by linarith [norm_nonneg F])).mpr fun p => by
        rcases p with ⟨x, y⟩
        rw [ContinuousMap.coe_mk]
        by_cases hex : ∃ k : Fin (M n + 1), k.val % 2 = par ∧ 0 < φ n k x
        · rcases hex with ⟨ks, hksp, hkspos⟩
          have hsingle : (∑ k : Fin (M n + 1),
              if k.val % 2 = par then ((φ n k x : ℝ) : ℂ) * g n k y else 0) =
              ((φ n ks x : ℝ) : ℂ) * g n ks y := by
            rw [Finset.sum_eq_single ks]
            · rw [if_pos hksp]
            · intro k _ hne
              by_cases hkp : k.val % 2 = par
              · rw [if_pos hkp]
                have hφ0 : φ n k x = 0 := by
                  by_contra hnz
                  have hpos : 0 < φ n k x := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hnz)
                  exact hne (huniq_par n x k ks hkp hksp (hφ_pos_imp _ _ _ hpos)
                    (hφ_pos_imp _ _ _ hkspos))
                rw [hφ0, Complex.ofReal_zero, zero_mul]
              · rw [if_neg hkp]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsingle, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (le_max_left _ _)]
          have hφ1 : φ n ks x ≤ 1 := max_le zero_le_one (min_le_left _ _)
          have hg_bd : ‖g n ks y‖ ≤ ‖F‖ + ε / 4 := by
            have h1 : ‖g n ks y‖ ≤ ‖F n (node n ks, y)‖ + ‖F n (node n ks, y) - g n ks y‖ := by
              calc ‖g n ks y‖ = ‖F n (node n ks, y) - (F n (node n ks, y) - g n ks y)‖ := by ring_nf
                _ ≤ _ := norm_sub_le _ _
            have h2 : ‖F n (node n ks, y)‖ ≤ ‖F‖ :=
              (ContinuousMap.norm_coe_le_norm (F n) _).trans
                (BoundedContinuousFunction.norm_coe_le_norm F n)
            linarith [hg_dist n ks y]
          calc φ n ks x * ‖g n ks y‖ ≤ 1 * ‖g n ks y‖ :=
                mul_le_mul_of_nonneg_right hφ1 (norm_nonneg _)
            _ = ‖g n ks y‖ := one_mul _
            _ ≤ ‖F‖ + ε / 4 := hg_bd
        · push Not at hex
          have hzero : (∑ k : Fin (M n + 1),
              if k.val % 2 = par then ((φ n k x : ℝ) : ℂ) * g n k y else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hkp : k.val % 2 = par
            · rw [if_pos hkp]
              have hφ0 : φ n k x = 0 := le_antisymm (hex k hkp) (le_max_left _ _)
              rw [hφ0, Complex.ofReal_zero, zero_mul]
            · rw [if_neg hkp]
          rw [hzero, norm_zero]; linarith [norm_nonneg F])
  have hgInv_cont : ∀ n k, Continuous (fun y : unitInterval => (g n k y)⁻¹) := fun n k =>
    (g n k).continuous.inv₀ fun y hy => by
      have := hg_low n k y; rw [hy, norm_zero] at this; linarith
  let H : ℕ →ᵇ C(unitInterval × unitInterval, ℂ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun n => ⟨fun p => ∑ k : Fin (M n + 1),
          if k.val % 2 = par then ((φ n k p.1 : ℝ) : ℂ) * (g n k p.2)⁻¹ else 0,
        continuous_finsetSum _ fun k _ => by
          by_cases hk : k.val % 2 = par
          · simp only [hk, ↓reduceIte]
            exact (Complex.continuous_ofReal.comp ((hφ_cont n k).comp continuous_fst)).mul
              ((hgInv_cont n k).comp continuous_snd)
          · simp only [hk, ↓reduceIte]; exact continuous_const⟩)
      continuous_of_discreteTopology (((ε / 4) / 4)⁻¹)
      (fun n => (ContinuousMap.norm_le _ (by positivity)).mpr fun p => by
        rcases p with ⟨x, y⟩
        rw [ContinuousMap.coe_mk]
        by_cases hex : ∃ k : Fin (M n + 1), k.val % 2 = par ∧ 0 < φ n k x
        · rcases hex with ⟨ks, hksp, hkspos⟩
          have hsingle : (∑ k : Fin (M n + 1),
              if k.val % 2 = par then ((φ n k x : ℝ) : ℂ) * (g n k y)⁻¹ else 0) =
              ((φ n ks x : ℝ) : ℂ) * (g n ks y)⁻¹ := by
            rw [Finset.sum_eq_single ks]
            · rw [if_pos hksp]
            · intro k _ hne
              by_cases hkp : k.val % 2 = par
              · rw [if_pos hkp]
                have hφ0 : φ n k x = 0 := by
                  by_contra hnz
                  have hpos : 0 < φ n k x := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hnz)
                  exact hne (huniq_par n x k ks hkp hksp (hφ_pos_imp _ _ _ hpos)
                    (hφ_pos_imp _ _ _ hkspos))
                rw [hφ0, Complex.ofReal_zero, zero_mul]
              · rw [if_neg hkp]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsingle, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (le_max_left _ _), norm_inv]
          have hφ1 : φ n ks x ≤ 1 := max_le zero_le_one (min_le_left _ _)
          calc φ n ks x * ‖g n ks y‖⁻¹ ≤ 1 * ‖g n ks y‖⁻¹ :=
                mul_le_mul_of_nonneg_right hφ1 (inv_nonneg.mpr (norm_nonneg _))
            _ = ‖g n ks y‖⁻¹ := one_mul _
            _ ≤ ((ε / 4) / 4)⁻¹ := inv_anti₀ (by positivity) (hg_low n ks y)
        · push Not at hex
          have hzero : (∑ k : Fin (M n + 1),
              if k.val % 2 = par then ((φ n k x : ℝ) : ℂ) * (g n k y)⁻¹ else 0) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hkp : k.val % 2 = par
            · rw [if_pos hkp]
              have hφ0 : φ n k x = 0 := le_antisymm (hex k hkp) (le_max_left _ _)
              rw [hφ0, Complex.ofReal_zero, zero_mul]
            · rw [if_neg hkp]
          rw [hzero, norm_zero]; positivity)
  -- Define `d = clamp01 (8 * ePar par - 3)` with `χ (mk d) = 1`
  let g8 : ℕ →ᵇ C(unitInterval, ℂ) := constSeq (8 : ℂ) * ePar par - constSeq (3 : ℂ)
  have hg8_real : ∀ n x, (g8 n x).im = 0 := fun n x => by
    change (constSeq (8 : ℂ) n x * ePar par n x - constSeq (3 : ℂ) n x).im = 0
    rw [constSeq_apply, constSeq_apply]
    simp [ePar]
  have hχg8_ge : 1 ≤ (χ (ultrapowerMk unitInterval ω g8)).re := by
    have hEq := ultrapowerMk_constSeq_mul_sub ω χ 8 3 (ePar par)
    rw [show g8 = constSeq 8 * ePar par - constSeq 3 from rfl, hEq]
    have him : (χ (ultrapowerMk unitInterval ω (ePar par))).im = 0 :=
      chi_im_eq_zero_of_real χ (ePar par) (fun n x => by simp [ePar])
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, him, mul_zero,
      sub_zero]
    linarith
  let d : ℕ →ᵇ C(unitInterval, ℂ) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n => ⟨fun x => ((clamp01 (g8 n x).re : ℝ) : ℂ),
      Complex.continuous_ofReal.comp <|
        continuous_const.max (continuous_const.min (Complex.continuous_re.comp (g8 n).continuous))⟩)
    continuous_of_discreteTopology 1
    (fun n => (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
      rw [ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _))
  have hχd : χ (ultrapowerMk unitInterval ω d) = 1 := chi_clamp01_eq_one χ g8 hg8_real hχg8_ge
  -- Where `d n x ≠ 0`, `ePar par n x > 3 / 8`, so unique `ks` has `φ n ks x = 1`
  have hd_active : ∀ n x, d n x ≠ 0 →
      ∃ ks : Fin (M n + 1), ks.val % 2 = par ∧
        φ n ks x = 1 ∧ (∀ k : Fin (M n + 1), k.val % 2 = par → k ≠ ks → φ n k x = 0) ∧
        |(x : ℝ) - (node n ks : ℝ)| ≤ 1 / (M n : ℝ) := by
    intro n x hd_ne
    have hgt : 3 / 8 < (ePar par n x).re := by
      by_contra hle
      push Not at hle
      apply hd_ne
      change ((clamp01 (g8 n x).re : ℝ) : ℂ) = 0
      have hg8_le : (g8 n x).re ≤ 0 := by
        have : (g8 n x).re = 8 * (ePar par n x).re - 3 := by
          change (constSeq (8 : ℂ) n x * ePar par n x - constSeq (3 : ℂ) n x).re = _
          rw [constSeq_apply, constSeq_apply]
          simp [ePar]
        linarith
      dsimp only [clamp01]
      rw [min_eq_right (by linarith), max_eq_left hg8_le, Complex.ofReal_zero]
    have hsum_gt :
        3 / 8 < ∑ k : Fin (M n + 1), if k.val % 2 = par then tentFn (M n) k x else 0 := by
      simpa [ePar] using hgt
    have hex_pos : ∃ ks : Fin (M n + 1), ks.val % 2 = par ∧ 0 < tentFn (M n) ks x := by
      by_contra hnone
      push Not at hnone
      have h0 : (∑ k : Fin (M n + 1), if k.val % 2 = par then tentFn (M n) k x else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          by_cases hkp : k.val % 2 = par
          · rw [if_pos hkp]; exact le_antisymm (hnone k hkp) (tentFn_nonneg _ _ _)
          · rw [if_neg hkp]
      linarith
    rcases hex_pos with ⟨ks, hksp, hkstpos⟩
    have htent_eq : tentFn (M n) ks x =
        ∑ k : Fin (M n + 1), if k.val % 2 = par then tentFn (M n) k x else 0 := by
      symm
      rw [Finset.sum_eq_single ks]
      · rw [if_pos hksp]
      · intro k _ hne
        by_cases hkp : k.val % 2 = par
        · rw [if_pos hkp]
          by_contra hnz
          exact hne (huniq_par n x k ks hkp hksp
            (lt_of_le_of_ne (tentFn_nonneg _ _ _) (Ne.symm hnz)) hkstpos)
        · rw [if_neg hkp]
      · intro h; exact absurd (Finset.mem_univ _) h
    have ht_gt : 3 / 8 < tentFn (M n) ks x := htent_eq.symm ▸ hsum_gt
    refine ⟨ks, hksp, ?_, ?_, ?_⟩
    · dsimp only [φ, clamp01]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · intro k hkp hne
      by_contra hnz
      have hpos : 0 < φ n k x := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hnz)
      exact hne (huniq_par n x k ks hkp hksp (hφ_pos_imp _ _ _ hpos) hkstpos)
    · have hMpos : (0 : ℝ) < (M n : ℝ) := by have := hM n; positivity
      have habs : |(M n : ℝ) * (x : ℝ) - (ks.val : ℝ)| ≤ 1 := by
        by_contra hgt1
        push Not at hgt1
        have := tentFn_eq_zero_of_abs_ge (le_of_lt hgt1)
        linarith
      change |(x : ℝ) - (ks.val : ℝ) / (M n : ℝ)| ≤ 1 / (M n : ℝ)
      have heq : (x : ℝ) - (ks.val : ℝ) / (M n : ℝ) =
          ((M n : ℝ) * (x : ℝ) - (ks.val : ℝ)) / (M n : ℝ) := by field_simp
      rw [heq, abs_div, abs_of_pos hMpos]
      exact div_le_div_of_nonneg_right habs hMpos.le
  -- `pullbackFst (mk d) = 1` in `Fibre`
  have hd_one : ∀ A : ℕ →ᵇ C(unitInterval × unitInterval, ℂ),
      fibreMk unitInterval unitInterval ω χ
        (pullbackSeq (ContinuousMap.fst : C(unitInterval × unitInterval, unitInterval)) d * A) =
      fibreMk unitInterval unitInterval ω χ A :=
    fibreMk_mul_fst_eq_of_chi_eq_one ω χ d hχd
  -- Verify `IsUnit (fibreMk G)` and `fibreNorm (fibreMk F - fibreMk G) < ε`
  refine ⟨fibreMk unitInterval unitInterval ω χ G, ?_, ?_⟩
  · refine isUnit_iff_exists_inv.mpr ⟨fibreMk unitInterval unitInterval ω χ H, ?_⟩
    rw [← fibreMk_mul_eq, ← sub_eq_zero, ← fibreMk_one_eq ω χ, ← fibreMk_sub_eq,
      ← hd_one (G * H - 1)]
    have hzero : pullbackSeq (ContinuousMap.fst : C(unitInterval × unitInterval, unitInterval)) d *
        (G * H - 1) = 0 := by
      ext n p
      rcases p with ⟨x, y⟩
      change d n x * (G n (x, y) * H n (x, y) - 1) = 0
      by_cases hd0 : d n x = 0
      · rw [hd0, zero_mul]
      · rcases hd_active n x hd0 with ⟨ks, hksp, hφ1, hφ0, _⟩
        have hGeq : G n (x, y) = g n ks y := by
          change (∑ k : Fin (M n + 1),
              if k.val % 2 = par then ((φ n k x : ℝ) : ℂ) * g n k y else 0) = _
          rw [Finset.sum_eq_single ks]
          · rw [if_pos hksp, hφ1, Complex.ofReal_one, one_mul]
          · intro k _ hne
            by_cases hkp : k.val % 2 = par
            · rw [if_pos hkp, hφ0 k hkp hne, Complex.ofReal_zero, zero_mul]
            · rw [if_neg hkp]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hHeq : H n (x, y) = (g n ks y)⁻¹ := by
          change (∑ k : Fin (M n + 1),
              if k.val % 2 = par then ((φ n k x : ℝ) : ℂ) * (g n k y)⁻¹ else 0) = _
          rw [Finset.sum_eq_single ks]
          · rw [if_pos hksp, hφ1, Complex.ofReal_one, one_mul]
          · intro k _ hne
            by_cases hkp : k.val % 2 = par
            · rw [if_pos hkp, hφ0 k hkp hne, Complex.ofReal_zero, zero_mul]
            · rw [if_neg hkp]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hgne : g n ks y ≠ 0 := fun hy => by
          have := hg_low n ks y; rw [hy, norm_zero] at this; linarith
        rw [hGeq, hHeq, mul_inv_cancel₀ hgne, sub_self, mul_zero]
    rw [hzero, map_zero]
  · rw [← fibreMk_sub_eq, ← hd_one (F - G)]
    have hle : fibreNorm (fibreMk unitInterval unitInterval ω χ
        (pullbackSeq (ContinuousMap.fst : C(unitInterval × unitInterval, unitInterval)) d *
          (F - G))) ≤
        ‖pullbackSeq (ContinuousMap.fst : C(unitInterval × unitInterval, unitInterval)) d *
          (F - G)‖ :=
      fibreNorm_mk_le ω χ _
    have hbd : ‖pullbackSeq (ContinuousMap.fst : C(unitInterval × unitInterval, unitInterval)) d *
        (F - G)‖ ≤ ε / 2 := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n =>
        (ContinuousMap.norm_le _ (by positivity)).mpr fun p => ?_
      rcases p with ⟨x, y⟩
      change ‖d n x * (F n (x, y) - G n (x, y))‖ ≤ ε / 2
      by_cases hd0 : d n x = 0
      · rw [hd0, zero_mul, norm_zero]; positivity
      · rcases hd_active n x hd0 with ⟨ks, hksp, hφ1, hφ0, hxdist⟩
        have hGeq : G n (x, y) = g n ks y := by
          change (∑ k : Fin (M n + 1),
              if k.val % 2 = par then ((φ n k x : ℝ) : ℂ) * g n k y else 0) = _
          rw [Finset.sum_eq_single ks]
          · rw [if_pos hksp, hφ1, Complex.ofReal_one, one_mul]
          · intro k _ hne
            by_cases hkp : k.val % 2 = par
            · rw [if_pos hkp, hφ0 k hkp hne, Complex.ofReal_zero, zero_mul]
            · rw [if_neg hkp]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hd_le : ‖d n x‖ ≤ 1 := by
          change ‖((clamp01 (g8 n x).re : ℝ) : ℂ)‖ ≤ 1
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _)
        have hdiff : ‖F n (x, y) - g n ks y‖ < ε / 2 := by
          calc ‖F n (x, y) - g n ks y‖
              = ‖(F n (x, y) - F n (node n ks, y)) +
                  (F n (node n ks, y) - g n ks y)‖ := by ring_nf
            _ ≤ ‖F n (x, y) - F n (node n ks, y)‖ +
                  ‖F n (node n ks, y) - g n ks y‖ := norm_add_le _ _
            _ < ε / 4 + ε / 4 := add_lt_add (hM_osc n x (node n ks) y hxdist) (hg_dist n ks y)
            _ = ε / 2 := by ring
        rw [hGeq, norm_mul]
        calc ‖d n x‖ * ‖F n (x, y) - g n ks y‖ ≤ 1 * (ε / 2) :=
              mul_le_mul hd_le hdiff.le (norm_nonneg _) zero_le_one
          _ = ε / 2 := one_mul _
    linarith

end

end MO179257Proof

theorem OMA.solution : type_of% @OMA.S_mo_179257.main :=
  ⟨fun _ _ _ _ _ _ _ _ ω χ =>
      ⟨MO179257Proof.fibreNorm_eq_chi_sliceNorm ω χ,
       MO179257Proof.fibreNorm_eq_zero_iff ω χ,
       MO179257Proof.fibreNorm_fibreMapY ω χ⟩,
   fun _ _ _ _ _ _ _ _ ω χ hseq => MO179257Proof.sequence_char_bijective ω χ hseq,
   fun Y _ _ _ ω η hω hη => MO179257Proof.part3_fubini Y ω η hω hη,
   ⟨fun I _ _ V => MO179257Proof.hasDenseUnits_ultrapower_unitInterval I V,
    fun ω hω => MO179257Proof.part4b_hilbert_fibre ω hω⟩,
   fun ω χ => MO179257Proof.hasDenseUnits_fibre_unitInterval ω χ⟩
