import OMAStatements.S_mo_319341

/-
Proof of MathOverflow 319341:
1. Compact self-adjoint strictly positive spectral theorem and abstract alignment theorem for any
   compact, injective, dense-range continuous linear map between complex Hilbert spaces.
2. Impossibility on unbounded ℝ^d (s₁ ≠ s₂): any aligned basis element would be an eigenfunction
   of the Bessel-weight multiplier, forcing support on a measure-zero sphere.
3. Existence on any bounded open Ω ⊆ ℝ^d (s₁, s₂ ≥ 0): compact embedding H^{s₂}(Ω) → H^{s₁}(Ω)
   for s₁ < s₂ via smooth bump cutoff, frequency-space Schwartz convolution, Peetre/Tonelli
   bounds, and explicit finite-rank step-operator approximation.
-/

open MeasureTheory Filter Topology
open scoped FourierTransform ComplexInnerProductSpace ENNReal SchwartzMap

namespace MO319341Proof

open OMA.S_mo_319341

/-! ### Section 1: Spectral theorem for compact self-adjoint strictly positive operators -/

section Spectral

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every nonzero compact self-adjoint positive operator `T : H →L[ℂ] H` has a unit
eigenvector with strictly positive eigenvalue `‖T‖`. -/
lemma exists_unit_eigenvector_of_compact_selfAdjoint_pos
    (T : H →L[ℂ] H) (hcomp : IsCompactOperator T)
    (hsa : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ (⟪x, T x⟫).re)
    (hTne : T ≠ 0) :
    ∃ (u : H) (lam : ℝ), ‖u‖ = 1 ∧ 0 < lam ∧ T u = (lam : ℂ) • u := by
  have hsym : (T : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  have hMpos : 0 < ‖T‖ := norm_pos_iff.mpr hTne
  have hle : ∀ x : H, ‖x‖ = 1 → (⟪x, T x⟫).re ≤ ‖T‖ := by
    intro x hx
    calc (⟪x, T x⟫).re ≤ ‖⟪x, T x⟫‖ := Complex.re_le_norm _
      _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
      _ = ‖T‖ := by simp [hx]
  have hsup : ∀ ε : ℝ, 0 < ε → ∃ x : H, ‖x‖ = 1 ∧ ‖T‖ - ε < (⟪x, T x⟫).re := by
    intro ε hε
    by_contra h
    push Not at h
    set M := ‖T‖ - ε
    have hMnn : 0 ≤ M := by
      have hne : Nontrivial H := by
        by_contra hnt
        rw [not_nontrivial_iff_subsingleton] at hnt
        exact hTne (Subsingleton.elim _ _)
      obtain ⟨x0, hx0⟩ := exists_ne (0 : H)
      set u0 : H := ((‖x0‖⁻¹ : ℝ) : ℂ) • x0
      have hu0 : ‖u0‖ = 1 := by
        simp [u0, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      exact le_trans (hpos u0) (h u0 hu0)
    have hquad : ∀ x : H, (⟪x, T x⟫).re ≤ M * ‖x‖ ^ 2 := by
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
        set u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
        have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hxn.ne']
        have h1 := h u hu
        have h2 : (⟪u, T u⟫).re = (‖x‖ ^ 2)⁻¹ * (⟪x, T x⟫).re := by
          simp only [u, map_smul, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
          rw [show ‖x‖⁻¹ * ‖x‖⁻¹ = (‖x‖ ^ 2)⁻¹ by field_simp, Complex.re_ofReal_mul]
        rw [h2, inv_mul_le_iff₀ (sq_pos_of_pos hxn)] at h1
        linarith
    have hop : ‖T‖ ≤ M := by
      refine ContinuousLinearMap.opNorm_le_bound T hMnn (fun x => ?_)
      by_cases hTx : T x = 0
      · rw [hTx, norm_zero]; positivity
      · have hTxn : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
        have hxn : 0 < ‖x‖ := by
          by_contra h0
          have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg x))
          exact hTx (by simp [hx0])
        set t : ℝ := Real.sqrt (‖T x‖ / ‖x‖)
        have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hTxn hxn)
        set y : H := ((t⁻¹ : ℝ) : ℂ) • T x
        have hy_norm : ‖y‖ = t⁻¹ * ‖T x‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
        have hpol : 4 * (⟪(t : ℂ) • x, T y⟫).re =
            (⟪(t : ℂ) • x + y, T ((t : ℂ) • x + y)⟫).re -
            (⟪(t : ℂ) • x - y, T ((t : ℂ) • x - y)⟫).re := by
          have hxy : (⟪y, T ((t : ℂ) • x)⟫).re = (⟪(t : ℂ) • x, T y⟫).re := by
            have h1 : ⟪T y, (t : ℂ) • x⟫ = ⟪y, T ((t : ℂ) • x)⟫ := hsym y ((t : ℂ) • x)
            have h2 : ⟪(t : ℂ) • x, T y⟫ = starRingEnd ℂ ⟪T y, (t : ℂ) • x⟫ :=
              (inner_conj_symm ((t : ℂ) • x) (T y)).symm
            rw [h2, h1, Complex.conj_re]
          simp only [map_add, map_sub, inner_add_left, inner_add_right,
            inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re]
          linarith
        have h_lhs : (⟪(t : ℂ) • x, T y⟫).re = ‖T x‖ ^ 2 := by
          have h1 : ⟪(t : ℂ) • x, T y⟫ = ⟪T ((t : ℂ) • x), y⟫ := (hsym ((t : ℂ) • x) y).symm
          rw [h1]
          simp only [y, map_smul, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
          rw [inv_mul_cancel₀ ht.ne', Complex.ofReal_one, one_mul, inner_self_eq_norm_sq_to_K]
          change ((‖T x‖ : ℂ) ^ 2).re = ‖T x‖ ^ 2
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        have h_sub_nonneg : 0 ≤ (⟪(t : ℂ) • x - y, T ((t : ℂ) • x - y)⟫).re := hpos _
        have h_add_le : (⟪(t : ℂ) • x + y, T ((t : ℂ) • x + y)⟫).re ≤
            M * ‖(t : ℂ) • x + y‖ ^ 2 := hquad _
        have h_par : ‖(t : ℂ) • x + y‖ ^ 2 ≤ 2 * (‖(t : ℂ) • x‖ ^ 2 + ‖y‖ ^ 2) := by
          have := parallelogram_law_with_norm ℂ ((t : ℂ) • x) y
          nlinarith [sq_nonneg ‖(t : ℂ) • x - y‖]
        have h_tx_norm : ‖(t : ℂ) • x‖ ^ 2 = ‖T x‖ * ‖x‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_pow,
            Real.sq_sqrt (div_pos hTxn hxn).le]
          field_simp [hxn.ne']
        have h_y_norm_sq : ‖y‖ ^ 2 = ‖T x‖ * ‖x‖ := by
          rw [hy_norm, mul_pow, inv_pow, Real.sq_sqrt (div_pos hTxn hxn).le]
          field_simp [hTxn.ne', hxn.ne']
        have h4 : 4 * ‖T x‖ ^ 2 ≤ 4 * M * (‖T x‖ * ‖x‖) := by
          nlinarith [hpol, h_lhs, h_sub_nonneg, h_add_le, h_par, h_tx_norm, h_y_norm_sq]
        nlinarith [hTxn]
    linarith
  have hseq : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧ ‖T‖ - 1 / ((n : ℝ) + 1) < (⟪x, T x⟫).re :=
    fun n => hsup (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hx_norm hx_re using hseq
  have hcb : IsCompact (closure (T '' Metric.closedBall (0 : H) 1)) :=
    hcomp.isCompact_closure_image_closedBall 1
  have hmem : ∀ n : ℕ, T (x n) ∈ closure (T '' Metric.closedBall (0 : H) 1) := by
    intro n
    apply subset_closure
    exact ⟨x n, by simp [Metric.mem_closedBall, hx_norm n], rfl⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hcb.tendsto_subseq hmem
  have hre_tend : Tendsto (fun n => (⟪x (φ n), T (x (φ n))⟫).re) atTop (𝓝 ‖T‖) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n => ‖T‖ - 1 / (((φ n : ℕ) : ℝ) + 1)) (h := fun _ => ‖T‖) ?_ tendsto_const_nhds
      (fun n => (hx_re (φ n)).le) (fun n => hle (x (φ n)) (hx_norm (φ n)))
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      have hφ_atTop : Tendsto (fun n : ℕ => ((φ n : ℕ) : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hφ_atTop
    simpa using tendsto_const_nhds.sub h1
  have hdiff_sq : ∀ n : ℕ,
      ‖T (x (φ n)) - (‖T‖ : ℂ) • x (φ n)‖ ^ 2 ≤
        2 * ‖T‖ * (‖T‖ - (⟪x (φ n), T (x (φ n))⟫).re) := by
    intro n
    have h1 : ‖T (x (φ n)) - (‖T‖ : ℂ) • x (φ n)‖ ^ 2 =
        ‖T (x (φ n))‖ ^ 2 - 2 * (⟪T (x (φ n)), (‖T‖ : ℂ) • x (φ n)⟫).re +
        ‖(‖T‖ : ℂ) • x (φ n)‖ ^ 2 := @norm_sub_sq ℂ _ _ _ _ _ _
    have h2 : (⟪T (x (φ n)), (‖T‖ : ℂ) • x (φ n)⟫).re =
        ‖T‖ * (⟪x (φ n), T (x (φ n))⟫).re := by
      rw [inner_smul_right, Complex.re_ofReal_mul, ← inner_conj_symm (x (φ n)) (T (x (φ n))),
        Complex.conj_re]
    have h3 : ‖T (x (φ n))‖ ^ 2 ≤ ‖T‖ ^ 2 := by
      have := T.le_opNorm (x (φ n))
      rw [hx_norm (φ n), mul_one] at this
      nlinarith [norm_nonneg (T (x (φ n)))]
    have h4 : ‖(‖T‖ : ℂ) • x (φ n)‖ ^ 2 = ‖T‖ ^ 2 := by
      simp [norm_smul, hx_norm (φ n)]
    nlinarith
  have hdiff_tend : Tendsto (fun n => T (x (φ n)) - (‖T‖ : ℂ) • x (φ n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_tend : Tendsto (fun n => ‖T (x (φ n)) - (‖T‖ : ℂ) • x (φ n)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n => sq_nonneg _) hdiff_sq
      have := (tendsto_const_nhds (x := ‖T‖)).sub hre_tend
      simpa using this.const_mul (2 * ‖T‖)
    have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr (fun n => Real.sqrt_sq (norm_nonneg _))
  set u : H := ((‖T‖⁻¹ : ℝ) : ℂ) • y
  have hx_tend : Tendsto (fun n => x (φ n)) atTop (𝓝 u) := by
    have hsm : Tendsto (fun n => (‖T‖ : ℂ) • x (φ n)) atTop (𝓝 y) := by
      have := hφ_tend.sub hdiff_tend
      simpa [sub_sub_cancel] using this
    have := hsm.const_smul ((‖T‖⁻¹ : ℝ) : ℂ)
    refine this.congr (fun n => ?_)
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hMpos.ne', Complex.ofReal_one, one_smul]
  have hu_norm : ‖u‖ = 1 := by
    have hnt := hx_tend.norm
    have hconst : (fun n => ‖x (φ n)‖) = fun _ => (1 : ℝ) := funext (fun n => hx_norm (φ n))
    rw [hconst] at hnt
    exact tendsto_nhds_unique hnt tendsto_const_nhds
  have hTu : T u = (‖T‖ : ℂ) • u := by
    have h1 : Tendsto (fun n => T (x (φ n))) atTop (𝓝 (T u)) :=
      T.continuous.continuousAt.tendsto.comp hx_tend
    have h2 : T u = y := tendsto_nhds_unique h1 hφ_tend
    rw [h2]
    simp only [u, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hMpos.ne',
      Complex.ofReal_one, one_smul]
  exact ⟨u, ‖T‖, hu_norm, hMpos, hTu⟩

/-- Every compact self-adjoint strictly positive (injective positive) operator `T : H →L[ℂ] H`
has a Hilbert basis of eigenvectors with strictly positive eigenvalues. -/
lemma exists_hilbertBasis_eigenvectors_of_compact_selfAdjoint_pos_inj
    (T : H →L[ℂ] H) (hcomp : IsCompactOperator T)
    (hsa : IsSelfAdjoint T)
    (hpos : ∀ x : H, 0 ≤ (⟪x, T x⟫).re)
    (hinj : Function.Injective T) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℂ H) (lam : ι → ℝ),
      (∀ i, 0 < lam i) ∧ (∀ i, T (e i) = (lam i : ℂ) • e i) := by
  classical
  let IsEigSet (S : Set H) : Prop :=
    Orthonormal ℂ ((↑) : S → H) ∧
      ∀ v ∈ S, ∃ lam : ℝ, 0 < lam ∧ T v = (lam : ℂ) • v
  have hzorn : ∃ S : Set H, IsEigSet S ∧ ∀ S', IsEigSet S' → S ⊆ S' → S' = S := by
    obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset {S : Set H | IsEigSet S} (by
      intro c hc hchain
      refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
      refine ⟨?_, ?_⟩
      · rw [orthonormal_iff_ite]
        intro ⟨u, hu⟩ ⟨v, hv⟩
        obtain ⟨su, hsu, husu⟩ := Set.mem_sUnion.mp hu
        obtain ⟨sv, hsv, hvsv⟩ := Set.mem_sUnion.mp hv
        rcases hchain.total hsu hsv with hsub | hsub
        · have h1 := (orthonormal_iff_ite.mp (hc hsv).1) ⟨u, hsub husu⟩ ⟨v, hvsv⟩
          simpa using h1
        · have h1 := (orthonormal_iff_ite.mp (hc hsu).1) ⟨u, husu⟩ ⟨v, hsub hvsv⟩
          simpa using h1
      · intro v hv
        obtain ⟨s, hs, hvs⟩ := Set.mem_sUnion.mp hv
        exact (hc hs).2 v hvs)
    exact ⟨S, hS_mem, fun S' hS' hsub => Set.Subset.antisymm (hS_max hS' hsub) hsub⟩
  obtain ⟨S, ⟨hS_ortho, hS_eig⟩, hS_max⟩ := hzorn
  have hsp : (Submodule.span ℂ (Set.range ((↑) : S → H)))ᗮ = ⊥ := by
    by_contra hne
    set K : Submodule ℂ H := (Submodule.span ℂ (Set.range ((↑) : S → H)))ᗮ
    have hK_ne : K ≠ ⊥ := hne
    have hsym : (T : H →ₗ[ℂ] H).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
    have hTK : ∀ x ∈ K, T x ∈ K := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      have hTy : T y ∈ Submodule.span ℂ (Set.range ((↑) : S → H)) := by
        induction hy using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨⟨v, hv⟩, rfl⟩
          obtain ⟨lam, _, hTv⟩ := hS_eig v hv
          rw [hTv]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩)
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
      have hsym_yx : ⟪T y, x⟫ = ⟪y, T x⟫ := hsym y x
      exact hsym_yx.symm.trans (hx (T y) hTy)
    let TK_lin : K →ₗ[ℂ] K := (T : H →ₗ[ℂ] H).restrict hTK
    have hTK_cont : Continuous TK_lin :=
      Continuous.subtype_mk (T.continuous.comp continuous_subtype_val) _
    let TK : K →L[ℂ] K := ⟨TK_lin, hTK_cont⟩
    have hTK_eq : TK = (K.subtypeL.adjoint).comp (T.comp K.subtypeL) := by
      ext x
      have hmem_K : T (x : H) ∈ K := hTK x.1 x.2
      have hadj : K.subtypeL.adjoint (T (x : H)) = ⟨T (x : H), hmem_K⟩ := by
        apply ext_inner_left ℂ
        intro y
        rw [ContinuousLinearMap.adjoint_inner_right]
        rfl
      exact (congrArg Subtype.val hadj).symm
    have hTK_comp : IsCompactOperator TK := by
      rw [hTK_eq]
      exact (hcomp.comp_clm K.subtypeL).clm_comp K.subtypeL.adjoint
    have hTK_sa : IsSelfAdjoint TK := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      exact hsym (x : H) (y : H)
    have hTK_pos : ∀ x : K, 0 ≤ (⟪x, TK x⟫).re := fun x => hpos (x : H)
    have hTK_ne : TK ≠ 0 := by
      intro h0
      obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne
      have hTx : T x = 0 := congrArg (fun f : K →L[ℂ] K => (f ⟨x, hxK⟩ : H)) h0
      exact hx0 (hinj (hTx.trans (map_zero T).symm))
    obtain ⟨u, lam, hu_norm, hlam_pos, hTu⟩ :=
      exists_unit_eigenvector_of_compact_selfAdjoint_pos TK hTK_comp hTK_sa hTK_pos hTK_ne
    have hu_not_mem : (u : H) ∉ S := by
      intro huS
      have h0 : ⟪(u : H), (u : H)⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp u.2 (u : H) (Submodule.subset_span ⟨⟨u, huS⟩, rfl⟩)
      have hu0 : (u : H) = 0 := inner_self_eq_zero.mp h0
      have : ‖(u : H)‖ = 1 := hu_norm
      simp [hu0] at this
    let S' : Set H := insert (u : H) S
    have hS'_eig : IsEigSet S' := by
      refine ⟨?_, ?_⟩
      · rw [orthonormal_iff_ite]
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        rcases ha with rfl | haS <;> rcases hb with rfl | hbS
        · simp [inner_self_eq_norm_sq_to_K, show ‖(u : H)‖ = 1 from hu_norm]
        · have hne_ab : (⟨(u : H), Set.mem_insert _ _⟩ : S') ≠ ⟨b, Set.mem_insert_of_mem _ hbS⟩ :=
            fun heq => hu_not_mem (by simpa using congrArg Subtype.val heq ▸ hbS)
          simp only [hne_ab, ↓reduceIte]
          rw [← inner_conj_symm]
          have h0 := (Submodule.mem_orthogonal _ _).mp u.2 b
            (Submodule.subset_span ⟨⟨b, hbS⟩, rfl⟩)
          simp [h0]
        · have hne_ab : (⟨a, Set.mem_insert_of_mem _ haS⟩ : S') ≠ ⟨(u : H), Set.mem_insert _ _⟩ :=
            fun heq => hu_not_mem (by simpa using congrArg Subtype.val heq ▸ haS)
          simp only [hne_ab, ↓reduceIte]
          exact (Submodule.mem_orthogonal _ _).mp u.2 a (Submodule.subset_span ⟨⟨a, haS⟩, rfl⟩)
        · have h1 := (orthonormal_iff_ite.mp hS_ortho) ⟨a, haS⟩ ⟨b, hbS⟩
          by_cases hab : a = b
          · subst hab; simpa using h1
          · have hne1 : (⟨a, haS⟩ : S) ≠ ⟨b, hbS⟩ := fun he => hab (congrArg Subtype.val he)
            have hne2 : (⟨a, Set.mem_insert_of_mem _ haS⟩ : S') ≠
                ⟨b, Set.mem_insert_of_mem _ hbS⟩ := fun he => hab (congrArg Subtype.val he)
            simp [hne1, hne2] at h1 ⊢
            exact h1
      · rintro v (rfl | hvS)
        · exact ⟨lam, hlam_pos, congrArg Subtype.val hTu⟩
        · exact hS_eig v hvS
    have hEq := hS_max S' hS'_eig (Set.subset_insert _ _)
    exact hu_not_mem (hEq ▸ Set.mem_insert (u : H) S)
  let e : HilbertBasis S ℂ H := HilbertBasis.mkOfOrthogonalEqBot hS_ortho hsp
  have he_apply : ∀ i : S, e i = (i : H) := fun i => by
    simp [e, HilbertBasis.mkOfOrthogonalEqBot]
  choose lam hlam_pos hlam_eq using fun i : S => hS_eig i.1 i.2
  exact ⟨S, e, lam, hlam_pos, fun i => by rw [he_apply]; exact hlam_eq i⟩

/-- Abstract alignment theorem: given two Hilbert spaces `H₁, H₂` and a compact, injective,
dense-range continuous linear map `J : H₂ →L[ℂ] H₁`, there exist aligned Hilbert bases `e₁`
of `H₁` and `e₂` of `H₂` and positive scalars `c_i > 0` with `J (e₂ i) = (c i : ℂ) • e₁ i`. -/
lemma exists_aligned_hilbertBasis_of_compact_inj_dense
    {H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (J : H₂ →L[ℂ] H₁) (hcomp : IsCompactOperator J)
    (hinj : Function.Injective J) (hdense : DenseRange J) :
    ∃ (ι : Type) (e₁ : HilbertBasis ι ℂ H₁) (e₂ : HilbertBasis ι ℂ H₂) (c : ι → ℝ),
      (∀ i, 0 < c i) ∧ ∀ i, J (e₂ i) = (c i : ℂ) • e₁ i := by
  classical
  let T : H₁ →L[ℂ] H₁ := J.comp J.adjoint
  have hT_comp : IsCompactOperator T := hcomp.comp_clm J.adjoint
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪J (J.adjoint x), y⟫ = ⟪x, J (J.adjoint y)⟫
    rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  have hT_pos : ∀ x : H₁, 0 ≤ (⟪x, T x⟫).re := by
    intro x
    have h1 : ⟪x, T x⟫ = ⟪J.adjoint x, J.adjoint x⟫ :=
      (ContinuousLinearMap.adjoint_inner_left J (J.adjoint x) x).symm
    rw [h1, inner_self_eq_norm_sq_to_K]
    change 0 ≤ ((‖J.adjoint x‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ⟪J.adjoint x, J.adjoint x⟫ = 0 := by
      have h1 : ⟪x, T x⟫ = ⟪J.adjoint x, J.adjoint x⟫ :=
        (ContinuousLinearMap.adjoint_inner_left J (J.adjoint x) x).symm
      rw [← h1, hx, inner_zero_right]
    have hJadj : J.adjoint x = 0 := inner_self_eq_zero.mp h0
    have horth : ∀ y : H₂, ⟪J y, x⟫ = 0 := by
      intro y
      rw [← ContinuousLinearMap.adjoint_inner_right, hJadj, inner_zero_right]
    have hall : ∀ z : H₁, ⟪z, x⟫ = 0 := by
      intro z
      have hcl : IsClosed {z : H₁ | ⟪z, x⟫ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hsub : Set.range J ⊆ {z : H₁ | ⟪z, x⟫ = 0} := by
        rintro _ ⟨y, rfl⟩; exact horth y
      have := closure_minimal hsub hcl
      rw [hdense.closure_eq] at this
      exact this (Set.mem_univ z)
    exact inner_self_eq_zero.mp (hall x)
  obtain ⟨ι, e₁, lam, hlam_pos, hTe₁⟩ :=
    exists_hilbertBasis_eigenvectors_of_compact_selfAdjoint_pos_inj
      T hT_comp hT_sa hT_pos hT_inj
  let c : ι → ℝ := fun i => Real.sqrt (lam i)
  have hc_pos : ∀ i, 0 < c i := fun i => Real.sqrt_pos.mpr (hlam_pos i)
  let f : ι → H₂ := fun i => (((c i)⁻¹ : ℝ) : ℂ) • J.adjoint (e₁ i)
  have hJf : ∀ i, J (f i) = (c i : ℂ) • e₁ i := by
    intro i
    simp only [f, map_smul]
    change (((c i)⁻¹ : ℝ) : ℂ) • T (e₁ i) = (c i : ℂ) • e₁ i
    rw [hTe₁ i, smul_smul, ← Complex.ofReal_mul]
    congr 2
    have hsq : c i * c i = lam i := Real.mul_self_sqrt (hlam_pos i).le
    rw [← hsq, ← mul_assoc, inv_mul_cancel₀ (hc_pos i).ne', one_mul]
  have hf_ortho : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [f, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [ContinuousLinearMap.adjoint_inner_left, mul_left_comm]
    change (((c i)⁻¹ : ℝ) : ℂ) * ((((c j)⁻¹ : ℝ) : ℂ) * ⟪e₁ i, T (e₁ j)⟫) = if i = j then 1 else 0
    rw [hTe₁ j, inner_smul_right, orthonormal_iff_ite.mp e₁.orthonormal i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, ← mul_assoc, ← Complex.ofReal_mul]
      have hsq : c i * c i = lam i := Real.mul_self_sqrt (hlam_pos i).le
      have : (c i)⁻¹ * (c i)⁻¹ * lam i = 1 := by
        rw [← hsq]; field_simp [(hc_pos i).ne']
      simp [this]
    · simp [hij]
  have hf_sp : (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hJy_orth : ∀ i : ι, ⟪e₁ i, J y⟫ = 0 := by
      intro i
      have h0 : ⟪f i, y⟫ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hy (f i) (Submodule.subset_span ⟨i, rfl⟩)
      simp only [f, inner_smul_left, Complex.conj_ofReal,
        ContinuousLinearMap.adjoint_inner_left] at h0
      have hci : (((c i)⁻¹ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (inv_ne_zero (hc_pos i).ne')
      exact (mul_eq_zero.mp h0).resolve_left hci
    have hJy0 : J y = 0 := by
      apply e₁.repr.injective
      ext i
      simp [e₁.repr_apply_apply, hJy_orth i]
    exact hinj (hJy0.trans (map_zero J).symm)
  let e₂ : HilbertBasis ι ℂ H₂ := HilbertBasis.mkOfOrthogonalEqBot hf_ortho hf_sp
  have he₂_apply : ∀ i, e₂ i = f i := fun i => by simp [e₂, HilbertBasis.mkOfOrthogonalEqBot]
  exact ⟨ι, e₁, e₂, c, hc_pos, fun i => by rw [he₂_apply]; exact hJf i⟩

end Spectral

/-! ### Section 2: Sobolev measure infrastructure & Part 2 (unbounded `ℝ^d` impossibility) -/

section SobolevInfra

lemma sobWeight_pos (d : ℕ) (s : ℝ) (ξ : Rd d) : 0 < sobWeight d s ξ := by
  unfold sobWeight
  positivity

lemma one_le_sobWeight (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (ξ : Rd d) : 1 ≤ sobWeight d s ξ := by
  unfold sobWeight
  exact Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) hs

lemma sobWeight_mono (d : ℕ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (ξ : Rd d) :
    sobWeight d s₁ ξ ≤ sobWeight d s₂ ξ := by
  unfold sobWeight
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) h

lemma continuous_sobWeight (d : ℕ) (s : ℝ) : Continuous (sobWeight d s) := by
  unfold sobWeight
  refine Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2)) ?_
  intro ξ
  left
  linarith [sq_nonneg ‖ξ‖]

lemma measurable_ofReal_sobWeight (d : ℕ) (s : ℝ) :
    Measurable (fun ξ : Rd d => ENNReal.ofReal (sobWeight d s ξ)) :=
  ENNReal.continuous_ofReal.measurable.comp (continuous_sobWeight d s).measurable

lemma sobMeasure_mono (d : ℕ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    sobMeasure d s₁ ≤ sobMeasure d s₂ := by
  unfold sobMeasure
  exact withDensity_mono
    (Eventually.of_forall (fun ξ => ENNReal.ofReal_le_ofReal (sobWeight_mono d h ξ)))

lemma volume_le_sobMeasure (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (volume : Measure (Rd d)) ≤ sobMeasure d s := by
  have h0 : sobMeasure d 0 = volume := by
    simp [sobMeasure, sobWeight]
  rw [← h0]
  exact sobMeasure_mono d hs

lemma sobMeasure_ae_eq_iff (d : ℕ) (s : ℝ) {α : Type*} {f g : Rd d → α} :
    f =ᵐ[sobMeasure d s] g ↔ f =ᵐ[volume] g := by
  unfold sobMeasure
  have hmeas := measurable_ofReal_sobWeight d s
  rw [EventuallyEq, ae_withDensity_iff hmeas]
  constructor
  · intro h
    filter_upwards [h] with ξ hξ
    exact hξ (ENNReal.ofReal_pos.mpr (sobWeight_pos d s ξ)).ne'
  · intro h
    filter_upwards [h] with ξ hξ _
    exact hξ

lemma lintegral_sobMeasure (d : ℕ) (s : ℝ) {f : Rd d → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ ξ, f ξ ∂(sobMeasure d s) = ∫⁻ ξ, ENNReal.ofReal (sobWeight d s ξ) * f ξ ∂volume :=
  lintegral_withDensity_eq_lintegral_mul₀ (measurable_ofReal_sobWeight d s).aemeasurable hf

lemma integral_sobMeasure (d : ℕ) (s : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Rd d → E) :
    ∫ ξ, f ξ ∂(sobMeasure d s) = ∫ ξ, sobWeight d s ξ • f ξ ∂volume := by
  unfold sobMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_sobWeight d s)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Eventually.of_forall (fun ξ => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (sobWeight_pos d s ξ).le]

lemma integrable_sobMeasure_iff (d : ℕ) (s : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Rd d → E} :
    Integrable f (sobMeasure d s) ↔ Integrable (fun ξ => sobWeight d s ξ • f ξ) volume := by
  unfold sobMeasure
  rw [integrable_withDensity_iff_integrable_smul₀' (measurable_ofReal_sobWeight d s).aemeasurable
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integrable_congr (Eventually.of_forall (fun ξ => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (sobWeight_pos d s ξ).le]

lemma isFiniteMeasureOnCompacts_sobMeasure (d : ℕ) (s : ℝ) :
    IsFiniteMeasureOnCompacts (sobMeasure d s) := by
  refine ⟨fun K hK => ?_⟩
  unfold sobMeasure
  rw [withDensity_apply _ hK.measurableSet]
  obtain ⟨C, hC⟩ := hK.bddAbove_image (continuous_sobWeight d s).continuousOn
  have hle : ∀ ξ ∈ K, ENNReal.ofReal (sobWeight d s ξ) ≤ ENNReal.ofReal (max C 0) := by
    intro ξ hξ
    exact ENNReal.ofReal_le_ofReal (le_trans (hC ⟨ξ, hξ, rfl⟩) (le_max_left _ _))
  calc ∫⁻ ξ in K, ENNReal.ofReal (sobWeight d s ξ) ∂volume
      ≤ ∫⁻ _ in K, ENNReal.ofReal (max C 0) ∂volume := setLIntegral_mono' hK.measurableSet hle
    _ = ENNReal.ofReal (max C 0) * volume K := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- Continuous linear map `L^2(ν) → L^2(μ)` induced by a measure inequality `μ ≤ ν`. -/
noncomputable def lpMonoMeasureCLM {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : μ ≤ ν) :
    Lp (α := α) ℂ 2 ν →L[ℂ] Lp (α := α) ℂ 2 μ :=
  let f : Lp (α := α) ℂ 2 ν →ₗ[ℂ] Lp (α := α) ℂ 2 μ :=
    { toFun := fun u => ((Lp.memLp u).mono_measure h).toLp u
      map_add' := fun u v => by
        apply Lp.ext
        have hadd : ((u + v : Lp (α := α) ℂ 2 ν) : α → ℂ) =ᵐ[μ] (u : α → ℂ) + (v : α → ℂ) :=
          (Measure.absolutelyContinuous_of_le h).ae_eq (Lp.coeFn_add u v)
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (u + v)).mono_measure h), hadd,
          MemLp.coeFn_toLp ((Lp.memLp u).mono_measure h),
          MemLp.coeFn_toLp ((Lp.memLp v).mono_measure h),
          Lp.coeFn_add (((Lp.memLp u).mono_measure h).toLp u)
            (((Lp.memLp v).mono_measure h).toLp v)] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h2, h5, h3, h4]
      map_smul' := fun c u => by
        apply Lp.ext
        have hsm : ((c • u : Lp (α := α) ℂ 2 ν) : α → ℂ) =ᵐ[μ] c • (u : α → ℂ) :=
          (Measure.absolutelyContinuous_of_le h).ae_eq (Lp.coeFn_smul c u)
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • u)).mono_measure h), hsm,
          MemLp.coeFn_toLp ((Lp.memLp u).mono_measure h),
          Lp.coeFn_smul c (((Lp.memLp u).mono_measure h).toLp u)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply] at h2 h4
        rw [h1, h2, RingHom.id_apply, h4, h3] }
  LinearMap.mkContinuous f 1 (fun u => by
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    have hcoe : ((f u : Lp (α := α) ℂ 2 μ) : α → ℂ) =ᵐ[μ] (u : α → ℂ) :=
      MemLp.coeFn_toLp ((Lp.memLp u).mono_measure h)
    rw [eLpNorm_congr_ae hcoe]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure (u : α → ℂ) h))

lemma coeFn_lpMonoMeasureCLM {α : Type*} [MeasurableSpace α] {μ ν : Measure α} (h : μ ≤ ν)
    (u : Lp (α := α) ℂ 2 ν) :
    ((lpMonoMeasureCLM h u : Lp (α := α) ℂ 2 μ) : α → ℂ) =ᵐ[μ] (u : α → ℂ) :=
  MemLp.coeFn_toLp ((Lp.memLp u).mono_measure h)

/-- Continuous injective linear map `H^{s₂}(ℝ^d) → H^{s₁}(ℝ^d)` for `s₁ ≤ s₂`. -/
noncomputable def freqIncl (d : ℕ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    SobolevRd d s₂ →L[ℂ] SobolevRd d s₁ :=
  lpMonoMeasureCLM (sobMeasure_mono d h)

lemma coeFn_freqIncl (d : ℕ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : SobolevRd d s₂) :
    ((freqIncl d h u : SobolevRd d s₁) : Rd d → ℂ) =ᵐ[volume] (u : Rd d → ℂ) :=
  (sobMeasure_ae_eq_iff d s₁).mp (coeFn_lpMonoMeasureCLM (sobMeasure_mono d h) u)

/-- Continuous injective linear map `H^s(ℝ^d) → L^2(ℝ^d)` in frequency coordinates for `s ≥ 0`. -/
noncomputable def toL2Freq (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    SobolevRd d s →L[ℂ] Lp (α := Rd d) ℂ 2 volume :=
  lpMonoMeasureCLM (volume_le_sobMeasure d hs)

lemma coeFn_toL2Freq (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (u : SobolevRd d s) :
    ((toL2Freq d hs u : Lp (α := Rd d) ℂ 2 volume) : Rd d → ℂ) =ᵐ[volume] (u : Rd d → ℂ) :=
  coeFn_lpMonoMeasureCLM (volume_le_sobMeasure d hs) u

lemma toL2Freq_injective (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (toL2Freq d hs) := by
  intro u v h
  apply Lp.ext
  rw [sobMeasure_ae_eq_iff]
  have hu := coeFn_toL2Freq d hs u
  have hv := coeFn_toL2Freq d hs v
  rw [h] at hu
  exact hu.symm.trans hv

lemma toL2Freq_freqIncl (d : ℕ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) (u : SobolevRd d s₂) :
    toL2Freq d hs₁ (freqIncl d h u) = toL2Freq d (le_trans hs₁ h) u := by
  apply Lp.ext
  exact (coeFn_toL2Freq d hs₁ (freqIncl d h u)).trans
    ((coeFn_freqIncl d h u).trans (coeFn_toL2Freq d (le_trans hs₁ h) u).symm)

/-- Physical-space realization `H^s(ℝ^d) → L^2(ℝ^d)` via inverse Fourier transform. -/
noncomputable def physMap (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    SobolevRd d s →L[ℂ] Lp (α := Rd d) ℂ 2 volume :=
  ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm.toLinearIsometry.toContinuousLinearMap).comp
    (toL2Freq d hs)

lemma physMap_fourier (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (u : SobolevRd d s) :
    Lp.fourierTransformₗᵢ (Rd d) ℂ (physMap d hs u) = toL2Freq d hs u := by
  simp [physMap]

lemma physMap_ae_eq_iff (d : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (u : SobolevRd d s) (f : Lp (α := Rd d) ℂ 2 volume) :
    ((u : Rd d → ℂ) =ᵐ[volume] (Lp.fourierTransformₗᵢ (Rd d) ℂ f : Rd d → ℂ)) ↔
      f = physMap d hs u := by
  constructor
  · intro h
    have hL2 : toL2Freq d hs u = Lp.fourierTransformₗᵢ (Rd d) ℂ f := by
      apply Lp.ext
      exact (coeFn_toL2Freq d hs u).trans h
    change f = (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (toL2Freq d hs u)
    rw [hL2]
    exact ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm_apply_apply f).symm
  · rintro rfl
    rw [physMap_fourier]
    exact (coeFn_toL2Freq d hs u).symm

/-- Continuous linear restriction `L^2(ℝ^d) → L^2(Ω)`. -/
noncomputable def restrictToSet (d : ℕ) (Ω : Set (Rd d)) :
    Lp (α := Rd d) ℂ 2 volume →L[ℂ] Lp (α := Rd d) ℂ 2 (volume.restrict Ω) :=
  lpMonoMeasureCLM Measure.restrict_le_self

lemma coeFn_restrictToSet (d : ℕ) (Ω : Set (Rd d)) (f : Lp (α := Rd d) ℂ 2 volume) :
    ((restrictToSet d Ω f : Lp (α := Rd d) ℂ 2 (volume.restrict Ω)) : Rd d → ℂ)
      =ᵐ[volume.restrict Ω] (f : Rd d → ℂ) :=
  coeFn_lpMonoMeasureCLM Measure.restrict_le_self f

lemma vanishSet_eq_ker (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (Ω : Set (Rd d)) :
    vanishSet d s Ω =
      (LinearMap.ker (((restrictToSet d Ω).comp (physMap d hs)) :
        SobolevRd d s →ₗ[ℂ] Lp (α := Rd d) ℂ 2 (volume.restrict Ω)) : Set (SobolevRd d s)) := by
  ext u
  simp only [vanishSet, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  constructor
  · rintro ⟨f, hf1, hf2⟩
    have hf : f = physMap d hs u := (physMap_ae_eq_iff d hs u f).mp hf1
    subst hf
    apply Lp.ext
    filter_upwards [coeFn_restrictToSet d Ω (physMap d hs u), hf2,
      Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with x h1 h2 h3
    rw [h1, h2, h3]
  · intro h0
    refine ⟨physMap d hs u, (physMap_ae_eq_iff d hs u (physMap d hs u)).mpr rfl, ?_⟩
    have hzero : ((restrictToSet d Ω (physMap d hs u) :
        Lp (α := Rd d) ℂ 2 (volume.restrict Ω)) : Rd d → ℂ) =ᵐ[volume.restrict Ω]
        (0 : Rd d → ℂ) := by
      rw [h0]
      exact Lp.coeFn_zero ℂ 2 (volume.restrict Ω)
    exact (coeFn_restrictToSet d Ω (physMap d hs u)).symm.trans hzero

lemma span_vanishSet_eq_ker (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (Ω : Set (Rd d)) :
    Submodule.span ℂ (vanishSet d s Ω) =
      LinearMap.ker (((restrictToSet d Ω).comp (physMap d hs)) :
        SobolevRd d s →ₗ[ℂ] Lp (α := Rd d) ℂ 2 (volume.restrict Ω)) := by
  rw [vanishSet_eq_ker d hs Ω, Submodule.span_eq]

lemma isClosed_span_vanishSet (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (Ω : Set (Rd d)) :
    IsClosed (Submodule.span ℂ (vanishSet d s Ω) : Set (SobolevRd d s)) := by
  rw [span_vanishSet_eq_ker d hs Ω]
  exact isClosed_eq ((restrictToSet d Ω).comp (physMap d hs)).continuous continuous_const

lemma span_vanishSet_univ (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Submodule.span ℂ (vanishSet d s Set.univ) = ⊥ := by
  rw [span_vanishSet_eq_ker d hs Set.univ, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at hu
  have h1 : ((physMap d hs u : Lp (α := Rd d) ℂ 2 volume) : Rd d → ℂ) =ᵐ[volume]
      (0 : Rd d → ℂ) := by
    have hcoe := coeFn_restrictToSet d Set.univ (physMap d hs u)
    rw [hu] at hcoe
    have h2 : ((physMap d hs u : Lp (α := Rd d) ℂ 2 volume) : Rd d → ℂ) =ᵐ[volume.restrict Set.univ]
        (0 : Rd d → ℂ) := hcoe.symm.trans (Lp.coeFn_zero ℂ 2 (volume.restrict Set.univ))
    rwa [Measure.restrict_univ] at h2
  have hf0 : physMap d hs u = 0 := by
    apply Lp.ext
    exact h1.trans (Lp.coeFn_zero ℂ 2 volume).symm
  have hL2 : toL2Freq d hs u = 0 := by
    rw [← physMap_fourier d hs u, hf0, map_zero]
  exact toL2Freq_injective d hs (hL2.trans (map_zero (toL2Freq d hs)).symm)

lemma denseRange_freqIncl (d : ℕ) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    DenseRange (freqIncl d h) := by
  have : IsFiniteMeasureOnCompacts (sobMeasure d s₁) := isFiniteMeasureOnCompacts_sobMeasure d s₁
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg_supp, hg_smooth, hg_dist⟩ :=
    MemLp.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num) (Lp.memLp f) (half_pos hε)
  have hg_cont : Continuous g := hg_smooth.continuous
  have hg_mem_s2 : MemLp g 2 (sobMeasure d s₂) := by
    have : IsFiniteMeasureOnCompacts (sobMeasure d s₂) :=
      isFiniteMeasureOnCompacts_sobMeasure d s₂
    exact hg_cont.memLp_of_hasCompactSupport hg_supp
  set u : SobolevRd d s₂ := hg_mem_s2.toLp g
  refine ⟨freqIncl d h u, ⟨u, rfl⟩, ?_⟩
  rw [Lp.dist_def]
  have hsub : ((f : Rd d → ℂ) - ((freqIncl d h u : SobolevRd d s₁) : Rd d → ℂ)) =ᵐ[sobMeasure d s₁]
      ((f : Rd d → ℂ) - g) := by
    have h1 : ((freqIncl d h u : SobolevRd d s₁) : Rd d → ℂ) =ᵐ[sobMeasure d s₁] g :=
      (sobMeasure_ae_eq_iff d s₁).mpr
        ((coeFn_freqIncl d h u).trans ((sobMeasure_ae_eq_iff d s₂).mp (MemLp.coeFn_toLp hg_mem_s2)))
    filter_upwards [h1] with ξ hξ
    simp [hξ]
  rw [eLpNorm_congr_ae hsub]
  have hle : (eLpNorm ((f : Rd d → ℂ) - g) 2 (sobMeasure d s₁)).toReal ≤ ε / 2 := by
    calc (eLpNorm ((f : Rd d → ℂ) - g) 2 (sobMeasure d s₁)).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
      _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
  linarith

/-! ### Part 2: Impossibility of aligned rescaled bases on unbounded `Ω = ℝ^d` -/

lemma sobolevRd_nontrivial (d : ℕ) (s : ℝ) : Nontrivial (SobolevRd d s) := by
  have : IsFiniteMeasureOnCompacts (sobMeasure d s) := isFiniteMeasureOnCompacts_sobMeasure d s
  have hK : IsCompact (Metric.closedBall (0 : Rd d) 1) := isCompact_closedBall _ _
  have hmeas : MeasurableSet (Metric.closedBall (0 : Rd d) 1) := measurableSet_closedBall
  have hfin : sobMeasure d s (Metric.closedBall (0 : Rd d) 1) ≠ ∞ :=
    hK.measure_lt_top.ne
  have hpos : sobMeasure d s (Metric.closedBall (0 : Rd d) 1) ≠ 0 := by
    intro h0
    have hvol0 : volume (Metric.closedBall (0 : Rd d) 1) = 0 := by
      have hle : sobMeasure d s (Metric.closedBall (0 : Rd d) 1) = 0 := h0
      unfold sobMeasure at hle
      rw [withDensity_apply _ hmeas, lintegral_eq_zero_iff (measurable_ofReal_sobWeight d s)] at hle
      have hball_ae : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : Rd d) 1)), False := by
        filter_upwards [hle] with ξ hξ
        exact (ENNReal.ofReal_pos.mpr (sobWeight_pos d s ξ)).ne' hξ
      rw [ae_iff, not_false_eq_true] at hball_ae
      simpa [Measure.restrict_apply_univ] using hball_ae
    have hvol_pos : 0 < volume (Metric.closedBall (0 : Rd d) 1) :=
      Metric.measure_closedBall_pos volume 0 zero_lt_one
    exact hvol_pos.ne' hvol0
  set f : SobolevRd d s := indicatorConstLp 2 hmeas hfin (1 : ℂ)
  refine ⟨⟨f, 0, ?_⟩⟩
  intro hf0
  have hn : ‖f‖ = 0 := by rw [hf0, norm_zero]
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
    ENNReal.toReal_ofNat] at hn
  have hreal_pos : 0 < (sobMeasure d s).real (Metric.closedBall (0 : Rd d) 1) :=
    ENNReal.toReal_pos hpos hfin
  have hrpow_pos : 0 < (sobMeasure d s).real (Metric.closedBall (0 : Rd d) 1) ^ (1 / (2 : ℝ)) :=
    Real.rpow_pos_of_pos hreal_pos (1 / 2)
  linarith

/-- For `d ≥ 1` and `0 ≤ s₁ < s₂`, `H^{s₁}(ℝ^d)` and `H^{s₂}(ℝ^d)` do not possess aligned
rescaled orthonormal bases. -/
lemma not_hasAlignedSobolevBases_univ_of_lt
    (d : ℕ) (hd : 1 ≤ d) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) :
    ¬ HasAlignedSobolevBases d Set.univ s₁ s₂ := by
  have hs₂ : 0 ≤ s₂ := le_trans hs₁ hlt.le
  intro ⟨ι, e₁, e₂, c, hc_pos, halign⟩
  -- Since vanishSet = ⊥ on univ, SobolevOpen d s Set.univ = ⊤
  have htop₁ : (Submodule.span ℂ (vanishSet d s₁ Set.univ))ᗮ = ⊤ := by
    rw [span_vanishSet_univ d hs₁, Submodule.bot_orthogonal_eq_top]
  have htop₂ : (Submodule.span ℂ (vanishSet d s₂ Set.univ))ᗮ = ⊤ := by
    rw [span_vanishSet_univ d hs₂, Submodule.bot_orthogonal_eq_top]
  -- Pick some i₀ : ι using nontriviality of SobolevRd d s₁
  have : Nontrivial (SobolevRd d s₁) := sobolevRd_nontrivial d s₁
  have hne_ι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨x, hx⟩ := exists_ne (0 : SobolevRd d s₁)
    set x' : SobolevOpen d s₁ Set.univ := ⟨x, by rw [htop₁]; trivial⟩
    have hx'0 : x' = 0 := by
      apply e₁.repr.injective
      ext i
      exact IsEmpty.elim h i
    exact hx (congrArg Subtype.val hx'0)
  obtain ⟨i₀⟩ := hne_ι
  -- Extract the a.e. relation (e₂ i : Rd d → ℂ) =ᵐ[volume] (c i : ℂ) * (e₁ i : Rd d → ℂ)
  have hce : ∀ i : ι,
      ((e₂ i : SobolevRd d s₂) : Rd d → ℂ) =ᵐ[volume]
        fun ξ => (c i : ℂ) * ((e₁ i : SobolevRd d s₁) : Rd d → ℂ) ξ := by
    intro i
    obtain ⟨f₁, f₂, hf₁, hf₂, hf12⟩ := halign i
    rw [Measure.restrict_univ] at hf12
    have hf2_eq : f₂ = (c i : ℂ) • f₁ := by
      apply Lp.ext
      filter_upwards [hf12, Lp.coeFn_smul (c i : ℂ) f₁] with x h1 h2
      rw [h2, Pi.smul_apply, smul_eq_mul]
      exact h1
    have hF : Lp.fourierTransformₗᵢ (Rd d) ℂ f₂ =
        (c i : ℂ) • Lp.fourierTransformₗᵢ (Rd d) ℂ f₁ := by
      rw [hf2_eq, map_smul]
    filter_upwards [hf₂, hf₁,
      Lp.coeFn_smul (c i : ℂ) (Lp.fourierTransformₗᵢ (Rd d) ℂ f₁)] with ξ h2 h1 hsm
    rw [h2, hF, hsm]
    simp [h1]
  -- Let u₀ = (e₁ i₀).1 ∈ SobolevRd d s₁, v₀ = (e₂ i₀).1 ∈ SobolevRd d s₂
  set u₀ : SobolevRd d s₁ := (e₁ i₀ : SobolevRd d s₁)
  set v₀ : SobolevRd d s₂ := (e₂ i₀ : SobolevRd d s₂)
  set lam : ℝ := (c i₀)⁻¹ ^ 2
  have hlam_pos : 0 < lam := sq_pos_of_pos (inv_pos.mpr (hc_pos i₀))
  -- Key orthogonality identity: for every g ∈ SobolevRd d s₂,
  -- ⟪v₀, g⟫_{s₂} = (c i₀)⁻¹ * ⟪u₀, freqIncl g⟫_{s₁}
  have hinner_eq : ∀ g : SobolevRd d s₂,
      ⟪v₀, g⟫ = (((c i₀)⁻¹ : ℝ) : ℂ) * ⟪u₀, freqIncl d hlt.le g⟫ := by
    -- Check on the Hilbert basis e₂ of SobolevOpen d s₂ Set.univ
    let φ₁ : SobolevOpen d s₂ Set.univ →L[ℂ] ℂ :=
      (innerSL ℂ v₀).comp (Submodule.subtypeL _)
    let φ₂ : SobolevOpen d s₂ Set.univ →L[ℂ] ℂ :=
      ((((c i₀)⁻¹ : ℝ) : ℂ) • (innerSL ℂ u₀).comp (freqIncl d hlt.le)).comp (Submodule.subtypeL _)
    have hφ_eq_basis : ∀ j : ι, φ₁ (e₂ j) = φ₂ (e₂ j) := by
      intro j
      change ⟪v₀, (e₂ j : SobolevRd d s₂)⟫ =
        (((c i₀)⁻¹ : ℝ) : ℂ) * ⟪u₀, freqIncl d hlt.le (e₂ j : SobolevRd d s₂)⟫
      have h_fe2 : freqIncl d hlt.le (e₂ j : SobolevRd d s₂) =
          (c j : ℂ) • (e₁ j : SobolevRd d s₁) := by
        apply Lp.ext
        rw [sobMeasure_ae_eq_iff]
        filter_upwards [coeFn_freqIncl d hlt.le (e₂ j : SobolevRd d s₂), hce j,
          (sobMeasure_ae_eq_iff d s₁).mp (Lp.coeFn_smul (c j : ℂ) (e₁ j : SobolevRd d s₁))]
          with ξ h1 h2 h3
        rw [h1, h2, h3]; rfl
      rw [h_fe2, inner_smul_right]
      have h_lhs : ⟪v₀, (e₂ j : SobolevRd d s₂)⟫ = ⟪e₂ i₀, e₂ j⟫ := rfl
      have h_rhs : ⟪u₀, (e₁ j : SobolevRd d s₁)⟫ = ⟪e₁ i₀, e₁ j⟫ := rfl
      rw [h_lhs, h_rhs]
      by_cases hij : i₀ = j
      · subst hij
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
          e₂.orthonormal.1 i₀, e₁.orthonormal.1 i₀]
        simp only [one_pow, map_one, mul_one, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (hc_pos i₀).ne', Complex.ofReal_one]
      · rw [e₂.orthonormal.2 hij, e₁.orthonormal.2 hij, mul_zero, mul_zero]
    have hφ_eq : φ₁ = φ₂ := by
      have hcl : IsClosed {x : SobolevOpen d s₂ Set.univ | φ₁ x = φ₂ x} :=
        isClosed_eq φ₁.continuous φ₂.continuous
      have hsub : (Submodule.span ℂ (Set.range e₂) : Set (SobolevOpen d s₂ Set.univ)) ⊆
          {x | φ₁ x = φ₂ x} := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨j, rfl⟩
          exact hφ_eq_basis j
        | zero => simp
        | add a b _ _ ha hb =>
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_add, map_add, ha, hb]
        | smul r a _ ha =>
          simp only [Set.mem_ofPred_eq] at ha ⊢
          rw [map_smul, map_smul, ha]
      have htop := closure_minimal hsub hcl
      rw [← Submodule.topologicalClosure_coe, e₂.dense_span, Submodule.top_coe] at htop
      exact ContinuousLinearMap.ext (fun x => htop (Set.mem_univ x))
    intro g
    exact DFunLike.congr_fun hφ_eq ⟨g, by rw [htop₂]; trivial⟩
  -- Rewrite hinner_eq as ∫ (w_{s₂} - lam * w_{s₁}) * conj(u₀ ξ) * g ξ = 0 for all g ∈ H^{s₂}
  -- Test against g = u₀ · 1_{A_N} and g = u₀ · 1_{B_N}!
  have hzero_outside : ∀ (N : ℕ),
      ∀ᵐ ξ ∂(volume : Measure (Rd d)),
        ‖ξ‖ ≤ (N : ℝ) → sobWeight d s₂ ξ ≠ lam * sobWeight d s₁ ξ → (u₀ : Rd d → ℂ) ξ = 0 := by
    intro N
    have hvanish_on : ∀ (E : Set (Rd d)), MeasurableSet E → E ⊆ Metric.closedBall 0 (N : ℝ) →
        ((∀ ξ ∈ E, 0 < sobWeight d s₂ ξ - lam * sobWeight d s₁ ξ) ∨
         (∀ ξ ∈ E, sobWeight d s₂ ξ - lam * sobWeight d s₁ ξ < 0)) →
        ∀ᵐ ξ ∂(volume : Measure (Rd d)), ξ ∈ E → (u₀ : Rd d → ℂ) ξ = 0 := by
      intro E hEm hEb hsign
      have hu0_vol_meas : AEStronglyMeasurable (u₀ : Rd d → ℂ) volume :=
        (Lp.aestronglyMeasurable u₀).mono_ac
          (Measure.absolutelyContinuous_of_le (volume_le_sobMeasure d hs₁))
      have hgu_vol_meas : AEStronglyMeasurable (E.indicator (u₀ : Rd d → ℂ)) volume :=
        hu0_vol_meas.indicator hEm
      have hgu_meas : AEStronglyMeasurable (E.indicator (u₀ : Rd d → ℂ)) (sobMeasure d s₂) :=
        hgu_vol_meas.mono_ac (withDensity_absolutelyContinuous _ _)
      have hgu_mem : MemLp (E.indicator (u₀ : Rd d → ℂ)) 2 (sobMeasure d s₂) := by
        refine ⟨hgu_meas, ?_⟩
        set C_N : ℝ := (1 + (N : ℝ) ^ 2) ^ (s₂ - s₁)
        have hCN_pos : 0 < C_N := by positivity
        have hle_lint : ∫⁻ ξ, (‖E.indicator (u₀ : Rd d → ℂ) ξ‖ₑ) ^ (2 : ℝ) ∂(sobMeasure d s₂) ≤
            ENNReal.ofReal C_N * ∫⁻ ξ, (‖(u₀ : Rd d → ℂ) ξ‖ₑ) ^ (2 : ℝ) ∂(sobMeasure d s₁) := by
          rw [lintegral_sobMeasure d s₂ (hgu_vol_meas.enorm.pow_const (2 : ℝ)),
            lintegral_sobMeasure d s₁ (hu0_vol_meas.enorm.pow_const (2 : ℝ)),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono (fun ξ => ?_)
          by_cases hξ : ξ ∈ E
          · rw [Set.indicator_of_mem hξ]
            have hnorm : ‖ξ‖ ≤ (N : ℝ) := by simpa [Metric.mem_closedBall] using hEb hξ
            have hw_le : sobWeight d s₂ ξ ≤ C_N * sobWeight d s₁ ξ := by
              unfold sobWeight
              have hbase : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
              have hsplit : (1 + ‖ξ‖ ^ 2) ^ s₂ =
                  (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) * (1 + ‖ξ‖ ^ 2) ^ s₁ := by
                rw [← Real.rpow_add (by linarith)]; ring_nf
              rw [hsplit]
              have h1 : (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) ≤ C_N :=
                Real.rpow_le_rpow (by linarith) (by nlinarith [norm_nonneg ξ])
                  (sub_nonneg.mpr hlt.le)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
            rw [← mul_assoc, ← ENNReal.ofReal_mul hCN_pos.le]
            gcongr
          · simp [Set.indicator_of_notMem hξ]
        have hu0_fin : eLpNorm (u₀ : Rd d → ℂ) 2 (sobMeasure d s₁) < ∞ := Lp.eLpNorm_lt_top u₀
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hu0_fin ⊢
        simp only [ENNReal.toReal_ofNat, one_div] at hu0_fin ⊢
        have hlt_top : ∫⁻ ξ, ‖(u₀ : Rd d → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁) < ∞ := by
          by_contra htop
          rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hu0_fin
          exact lt_irrefl _ hu0_fin
        have hmul_fin : ∫⁻ ξ, ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₂) < ∞ :=
          lt_of_le_of_lt hle_lint (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt_top)
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hmul_fin.ne
      set g : SobolevRd d s₂ := hgu_mem.toLp (E.indicator (u₀ : Rd d → ℂ))
      have hg_coe : (g : Rd d → ℂ) =ᵐ[volume] E.indicator (u₀ : Rd d → ℂ) :=
        (sobMeasure_ae_eq_iff d s₂).mp (MemLp.coeFn_toLp hgu_mem)
      have h_eq := hinner_eq g
      rw [L2.inner_def, L2.inner_def] at h_eq
      have h_int2 : ∫ ξ, ⟪(v₀ : Rd d → ℂ) ξ, (g : Rd d → ℂ) ξ⟫ ∂(sobMeasure d s₂) =
          ∫ ξ, (sobWeight d s₂ ξ : ℝ) • ⟪(v₀ : Rd d → ℂ) ξ, (g : Rd d → ℂ) ξ⟫ ∂volume :=
        integral_sobMeasure d s₂ _
      have h_int1 : ∫ ξ, ⟪(u₀ : Rd d → ℂ) ξ, (freqIncl d hlt.le g : Rd d → ℂ) ξ⟫
            ∂(sobMeasure d s₁) =
          ∫ ξ, (sobWeight d s₁ ξ : ℝ) •
            ⟪(u₀ : Rd d → ℂ) ξ, (freqIncl d hlt.le g : Rd d → ℂ) ξ⟫ ∂volume :=
        integral_sobMeasure d s₁ _
      have hint2_ae : (fun ξ => (sobWeight d s₂ ξ : ℝ) • ⟪(v₀ : Rd d → ℂ) ξ, (g : Rd d → ℂ) ξ⟫)
          =ᵐ[volume] fun ξ =>
            ((c i₀ * (sobWeight d s₂ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2) : ℝ) : ℂ) := by
        filter_upwards [hce i₀, hg_coe] with ξ hv hg
        rw [show (v₀ : Rd d → ℂ) ξ = ((e₂ i₀ : SobolevRd d s₂) : Rd d → ℂ) ξ from rfl, hv, hg]
        by_cases hξ : ξ ∈ E
        · rw [Set.indicator_of_mem hξ, Complex.real_smul]
          have hinner : ⟪(c i₀ : ℂ) * ((e₁ i₀ : SobolevRd d s₁) : Rd d → ℂ) ξ, (u₀ : Rd d → ℂ) ξ⟫ =
              (c i₀ : ℂ) * ((‖(u₀ : Rd d → ℂ) ξ‖ : ℂ) ^ 2) := by
            rw [← smul_eq_mul, inner_smul_left, Complex.conj_ofReal]
            change (c i₀ : ℂ) * ⟪(u₀ : Rd d → ℂ) ξ, (u₀ : Rd d → ℂ) ξ⟫ = _
            rw [inner_self_eq_norm_sq_to_K]
            rfl
          rw [hinner]
          push_cast
          ring
        · simp [Set.indicator_of_notMem hξ]
      have hint1_ae : (fun ξ => (sobWeight d s₁ ξ : ℝ) •
          ⟪(u₀ : Rd d → ℂ) ξ, (freqIncl d hlt.le g : Rd d → ℂ) ξ⟫)
          =ᵐ[volume] fun ξ =>
            ((sobWeight d s₁ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [coeFn_freqIncl d hlt.le g, hg_coe] with ξ hfg hg
        rw [hfg, hg]
        by_cases hξ : ξ ∈ E
        · rw [Set.indicator_of_mem hξ, Complex.real_smul, inner_self_eq_norm_sq_to_K]
          change (sobWeight d s₁ ξ : ℂ) * ((‖(u₀ : Rd d → ℂ) ξ‖ : ℂ) ^ 2) = _
          push_cast
          rfl
        · simp [Set.indicator_of_notMem hξ]
      have hInt2_real :
          Integrable (fun ξ => sobWeight d s₂ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2) volume := by
        have hvol_i : Integrable
            (fun ξ => (sobWeight d s₂ ξ : ℝ) • ⟪(v₀ : Rd d → ℂ) ξ, (g : Rd d → ℂ) ξ⟫) volume :=
          (integrable_sobMeasure_iff d s₂).mp (L2.integrable_inner v₀ g)
        have hci : Integrable (fun ξ =>
            ((c i₀ * (sobWeight d s₂ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2) : ℝ) : ℂ)) volume :=
          hvol_i.congr hint2_ae
        have hre : Integrable
            (fun ξ => c i₀ * (sobWeight d s₂ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2)) volume := by
          simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
            Complex.reCLM.integrable_comp hci
        simpa [inv_mul_cancel_left₀ (hc_pos i₀).ne'] using hre.const_mul (c i₀)⁻¹
      have hInt1_real :
          Integrable (fun ξ => sobWeight d s₁ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2) volume := by
        have hvol_i : Integrable (fun ξ => (sobWeight d s₁ ξ : ℝ) •
            ⟪(u₀ : Rd d → ℂ) ξ, (freqIncl d hlt.le g : Rd d → ℂ) ξ⟫) volume :=
          (integrable_sobMeasure_iff d s₁).mp (L2.integrable_inner u₀ (freqIncl d hlt.le g))
        have hci := hvol_i.congr hint1_ae
        simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
          Complex.reCLM.integrable_comp hci
      -- Take real parts of h_eq to get ∫ (w_{s₂} - lam * w_{s₁}) * ‖E.indicator u₀‖^2 = 0
      rw [h_int2, h_int1, integral_congr_ae hint2_ae, integral_congr_ae hint1_ae,
        integral_complex_ofReal, integral_complex_ofReal] at h_eq
      have h_eq_real :
          ∫ ξ, c i₀ * (sobWeight d s₂ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2) ∂volume =
          (c i₀)⁻¹ * ∫ ξ, sobWeight d s₁ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 ∂volume := by
        have := congrArg Complex.re h_eq
        simpa [Complex.mul_re] using this
      rw [integral_const_mul] at h_eq_real
      have h_diff_zero : ∫ ξ, (sobWeight d s₂ ξ - lam * sobWeight d s₁ ξ) *
          ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 ∂volume = 0 := by
        have h1 : ∫ ξ, sobWeight d s₂ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 ∂volume =
            lam * ∫ ξ, sobWeight d s₁ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 ∂volume := by
          have hci_ne : c i₀ ≠ 0 := (hc_pos i₀).ne'
          have hlam_def : lam = (c i₀)⁻¹ * (c i₀)⁻¹ := sq (c i₀)⁻¹
          rw [hlam_def]
          have := congrArg (fun z => (c i₀)⁻¹ * z) h_eq_real
          simpa [mul_assoc, inv_mul_cancel_left₀ hci_ne] using this
        have h2 : ∫ ξ, (sobWeight d s₂ ξ - lam * sobWeight d s₁ ξ) *
            ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 ∂volume =
            (∫ ξ, sobWeight d s₂ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 ∂volume) -
            lam * (∫ ξ, sobWeight d s₁ ξ * ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 ∂volume) := by
          rw [← integral_const_mul, ← integral_sub hInt2_real (hInt1_real.const_mul lam)]
          refine integral_congr_ae (Eventually.of_forall (fun ξ => by ring))
        rw [h2, h1, sub_self]
      have hInt_diff : Integrable (fun ξ => (sobWeight d s₂ ξ - lam * sobWeight d s₁ ξ) *
          ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2) volume := by
        have := hInt2_real.sub (hInt1_real.const_mul lam)
        refine this.congr (Eventually.of_forall (fun ξ => by dsimp only [Pi.sub_apply]; ring))
      rcases hsign with hposE | hnegE
      · have hnn : 0 ≤ᵐ[volume] fun ξ => (sobWeight d s₂ ξ - lam * sobWeight d s₁ ξ) *
            ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 := by
          filter_upwards with ξ
          by_cases hξ : ξ ∈ E
          · exact mul_nonneg (hposE ξ hξ).le (sq_nonneg _)
          · simp [Set.indicator_of_notMem hξ]
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hInt_diff).mp h_diff_zero
        filter_upwards [hae0] with ξ hξ hξE
        simp only [Pi.zero_apply, Set.indicator_of_mem hξE] at hξ
        have hnorm0 : ‖(u₀ : Rd d → ℂ) ξ‖ ^ 2 = 0 :=
          (mul_eq_zero.mp hξ).resolve_left (hposE ξ hξE).ne'
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      · have hnn : 0 ≤ᵐ[volume] fun ξ => (lam * sobWeight d s₁ ξ - sobWeight d s₂ ξ) *
            ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 := by
          filter_upwards with ξ
          by_cases hξ : ξ ∈ E
          · exact mul_nonneg (by linarith [hnegE ξ hξ]) (sq_nonneg _)
          · simp [Set.indicator_of_notMem hξ]
        have hInt_neg : Integrable (fun ξ => (lam * sobWeight d s₁ ξ - sobWeight d s₂ ξ) *
            ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2) volume := by
          refine hInt_diff.neg.congr (Eventually.of_forall (fun ξ => by
            dsimp only [Pi.neg_apply]; ring))
        have h_neg_zero : ∫ ξ, (lam * sobWeight d s₁ ξ - sobWeight d s₂ ξ) *
            ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2 ∂volume = 0 := by
          have : (fun ξ => (lam * sobWeight d s₁ ξ - sobWeight d s₂ ξ) *
              ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2) =
              fun ξ => -((sobWeight d s₂ ξ - lam * sobWeight d s₁ ξ) *
                ‖E.indicator (u₀ : Rd d → ℂ) ξ‖ ^ 2) := funext (fun ξ => by ring)
          rw [this, integral_neg, h_diff_zero, neg_zero]
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hInt_neg).mp h_neg_zero
        filter_upwards [hae0] with ξ hξ hξE
        simp only [Pi.zero_apply, Set.indicator_of_mem hξE] at hξ
        have hnorm0 : ‖(u₀ : Rd d → ℂ) ξ‖ ^ 2 = 0 :=
          (mul_eq_zero.mp hξ).resolve_left (by linarith [hnegE ξ hξE])
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    -- Apply hvanish_on to E_pos and E_neg!
    let Epos : Set (Rd d) := {ξ | ‖ξ‖ ≤ (N : ℝ) ∧ 0 < sobWeight d s₂ ξ - lam * sobWeight d s₁ ξ}
    let Eneg : Set (Rd d) := {ξ | ‖ξ‖ ≤ (N : ℝ) ∧ sobWeight d s₂ ξ - lam * sobWeight d s₁ ξ < 0}
    have hEpos_m : MeasurableSet Epos :=
      (isClosed_le continuous_norm continuous_const).measurableSet.inter
        (isOpen_lt continuous_const ((continuous_sobWeight d s₂).sub
          (continuous_const.mul (continuous_sobWeight d s₁)))).measurableSet
    have hEneg_m : MeasurableSet Eneg :=
      (isClosed_le continuous_norm continuous_const).measurableSet.inter
        (isOpen_lt ((continuous_sobWeight d s₂).sub
          (continuous_const.mul (continuous_sobWeight d s₁))) continuous_const).measurableSet
    have hae_pos := hvanish_on Epos hEpos_m (fun ξ h => by simpa [Metric.mem_closedBall] using h.1)
      (Or.inl (fun ξ h => h.2))
    have hae_neg := hvanish_on Eneg hEneg_m (fun ξ h => by simpa [Metric.mem_closedBall] using h.1)
      (Or.inr (fun ξ h => h.2))
    filter_upwards [hae_pos, hae_neg] with ξ hp hn hle hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact hn ⟨hle, by linarith⟩
    · exact hp ⟨hle, by linarith⟩
  -- Combine over all N : ℕ, and show the exceptional sphere has Lebesgue measure zero!
  have hae_all : ∀ᵐ ξ ∂(volume : Measure (Rd d)),
      sobWeight d s₂ ξ ≠ lam * sobWeight d s₁ ξ → (u₀ : Rd d → ℂ) ξ = 0 := by
    rw [← ae_all_iff] at hzero_outside
    filter_upwards [hzero_outside] with ξ hξ hne
    obtain ⟨N, hN⟩ := exists_nat_ge ‖ξ‖
    exact hξ N hN hne
  -- Show {ξ | sobWeight d s₂ ξ = lam * sobWeight d s₁ ξ} has measure 0 (subset of a sphere!)
  have hsphere_zero : volume {ξ : Rd d | sobWeight d s₂ ξ = lam * sobWeight d s₁ ξ} = 0 := by
    have : Nontrivial (Rd d) := by
      refine ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, ?_⟩⟩
      intro h0
      have := congrArg (fun v : Rd d => v ⟨0, hd⟩) h0
      simp at this
    by_cases hlam1 : lam < 1
    · have hempty : {ξ : Rd d | sobWeight d s₂ ξ = lam * sobWeight d s₁ ξ} = ∅ := by
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have h1 : sobWeight d s₁ ξ ≤ sobWeight d s₂ ξ := sobWeight_mono d hlt.le ξ
        have h2 : lam * sobWeight d s₁ ξ < 1 * sobWeight d s₁ ξ :=
          mul_lt_mul_of_pos_right hlam1 (sobWeight_pos d s₁ ξ)
        linarith
      rw [hempty, measure_empty]
    · push Not at hlam1
      set r : ℝ := Real.sqrt (lam ^ ((s₂ - s₁)⁻¹) - 1)
      have hsub : {ξ : Rd d | sobWeight d s₂ ξ = lam * sobWeight d s₁ ξ} ⊆
          Metric.sphere (0 : Rd d) r := by
        intro ξ hξ
        simp only [Set.mem_ofPred_eq, sobWeight] at hξ
        have hbase : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
        have hsplit : (1 + ‖ξ‖ ^ 2) ^ s₂ = (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) * (1 + ‖ξ‖ ^ 2) ^ s₁ := by
          rw [← Real.rpow_add hbase]; ring_nf
        rw [hsplit] at hξ
        have hpow : (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) = lam :=
          mul_right_cancel₀ (Real.rpow_pos_of_pos hbase s₁).ne' hξ
        have h1norm : 1 + ‖ξ‖ ^ 2 = lam ^ ((s₂ - s₁)⁻¹) := by
          rw [← hpow, ← Real.rpow_mul hbase.le, mul_inv_cancel₀ (sub_pos.mpr hlt).ne',
            Real.rpow_one]
        have hsq : ‖ξ‖ ^ 2 = lam ^ ((s₂ - s₁)⁻¹) - 1 := by linarith
        rw [Metric.mem_sphere, dist_zero_right]
        rw [← Real.sqrt_sq (norm_nonneg ξ), hsq]
      exact measure_mono_null hsub (Measure.addHaar_sphere volume 0 r)
  have hu0_ae_zero : (u₀ : Rd d → ℂ) =ᵐ[volume] (0 : Rd d → ℂ) := by
    have hnot_eq : ∀ᵐ ξ ∂(volume : Measure (Rd d)), sobWeight d s₂ ξ ≠ lam * sobWeight d s₁ ξ := by
      rw [ae_iff]
      simpa using hsphere_zero
    filter_upwards [hae_all, hnot_eq] with ξ h1 h2
    exact h1 h2
  have hu0_zero : u₀ = 0 := by
    apply Lp.ext
    rw [sobMeasure_ae_eq_iff]
    exact hu0_ae_zero.trans
      ((sobMeasure_ae_eq_iff d s₁).mp (Lp.coeFn_zero ℂ 2 (sobMeasure d s₁))).symm
  have hnorm1 : ‖u₀‖ = 1 := e₁.orthonormal.1 i₀
  rw [hu0_zero, norm_zero] at hnorm1
  norm_num at hnorm1

/-- Part 2 of MO 319341: on `Ω = ℝ^d`, no aligned rescaled bases exist for any `0 ≤ s₁ ≠ s₂`. -/
lemma not_hasAlignedSobolevBases_univ
    (d : ℕ) (hd : 1 ≤ d) (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hne : s₁ ≠ s₂) :
    ¬ HasAlignedSobolevBases d Set.univ s₁ s₂ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_hasAlignedSobolevBases_univ_of_lt d hd hs₁ hlt
  · intro ⟨ι, e₁, e₂, c, hc_pos, halign⟩
    refine not_hasAlignedSobolevBases_univ_of_lt d hd hs₂ hgt
      ⟨ι, e₂, e₁, fun i => (c i)⁻¹, fun i => inv_pos.mpr (hc_pos i), fun i => ?_⟩
    obtain ⟨f₁, f₂, hf₁, hf₂, hf12⟩ := halign i
    refine ⟨f₂, f₁, hf₂, hf₁, ?_⟩
    filter_upwards [hf12] with x hx
    rw [hx, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hc_pos i).ne',
      Complex.ofReal_one, one_mul]

end SobolevInfra

/-! ### Section 3: Part 1 — Compact embedding and aligned bases on bounded open `Ω` -/

section BoundedOpen

lemma one_add_pow_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : (1 + a) ^ k ≤ 2 ^ k * (1 + a ^ k) := by
  by_cases h : a ≤ 1
  · have h1 : (1 + a) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have h2 : (1 : ℝ) ≤ 1 + a ^ k := by linarith [pow_nonneg ha k]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
  · push Not at h
    have h1 : (1 + a) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    rw [mul_pow] at h1
    have h2 : a ^ k ≤ 1 + a ^ k := by linarith
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]

lemma peetre_sobWeight (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (ξ η : Rd d) :
    sobWeight d s ξ ≤ 2 ^ s * sobWeight d s (ξ - η) * sobWeight d s η := by
  unfold sobWeight
  have hnorm : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by
    have := norm_add_le (ξ - η) η
    simpa [sub_add_cancel] using this
  have hsq : 1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖η‖ ^ 2) := by
    have h2 : ‖ξ‖ ^ 2 ≤ (‖ξ - η‖ + ‖η‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg ξ) hnorm 2
    nlinarith [sq_nonneg (‖ξ - η‖ - ‖η‖), sq_nonneg ‖ξ - η‖, sq_nonneg ‖η‖]
  have hpow : (1 + ‖ξ‖ ^ 2) ^ s ≤ (2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖η‖ ^ 2)) ^ s :=
    Real.rpow_le_rpow (by positivity) hsq hs
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num) (by positivity)] at hpow
  exact hpow

lemma sobWeight_half_sq (d : ℕ) (s : ℝ) (ξ : Rd d) :
    (sobWeight d (s / 2) ξ) ^ (2 : ℝ) = sobWeight d s ξ := by
  unfold sobWeight
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  ring

lemma schwartz_sobWeight_integrable (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s : ℝ} (_hs : 0 ≤ s) :
    Integrable (fun ζ : Rd d => sobWeight d (s / 2) ζ * ‖g ζ‖) volume := by
  set k : ℕ := ⌈s⌉₊
  have hsk : s / 2 ≤ (k : ℝ) := by
    have : s ≤ (k : ℝ) := Nat.le_ceil s
    linarith
  have hdom : Integrable (fun ζ : Rd d => (2 : ℝ) ^ k * (‖g ζ‖ + ‖ζ‖ ^ (2 * k) * ‖g ζ‖)) volume :=
    (g.integrable.norm.add
      (SchwartzMap.integrable_pow_mul volume g (2 * k))).const_mul ((2 : ℝ) ^ k)
  refine hdom.mono' (((continuous_sobWeight d (s / 2)).mul g.continuous.norm).aestronglyMeasurable)
    (Eventually.of_forall (fun ζ => ?_))
  have hnn : 0 ≤ sobWeight d (s / 2) ζ * ‖g ζ‖ :=
    mul_nonneg (sobWeight_pos d (s / 2) ζ).le (norm_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  have hw1 : sobWeight d (s / 2) ζ ≤ (1 + ‖ζ‖ ^ 2) ^ k := by
    unfold sobWeight
    calc (1 + ‖ζ‖ ^ 2) ^ (s / 2)
        ≤ (1 + ‖ζ‖ ^ 2) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ζ‖]) hsk
      _ = (1 + ‖ζ‖ ^ 2) ^ k := Real.rpow_natCast _ k
  have hw2 : (1 + ‖ζ‖ ^ 2) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖ζ‖ ^ (2 * k)) := by
    have := one_add_pow_le (sq_nonneg ‖ζ‖) k
    simpa [pow_mul] using this
  calc sobWeight d (s / 2) ζ * ‖g ζ‖
      ≤ ((2 : ℝ) ^ k * (1 + ‖ζ‖ ^ (2 * k))) * ‖g ζ‖ :=
        mul_le_mul_of_nonneg_right (le_trans hw1 hw2) (norm_nonneg _)
    _ = (2 : ℝ) ^ k * (‖g ζ‖ + ‖ζ‖ ^ (2 * k) * ‖g ζ‖) := by ring

/-- Pointwise frequency-space convolution `(g ⋆ u)(ξ) = ∫ g(ξ - η) u(η) dη`. -/
noncomputable def convFn (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s : ℝ} (u : SobolevRd d s) (ξ : Rd d) : ℂ :=
  ∫ η, g (ξ - η) * (u : Rd d → ℂ) η ∂volume

lemma integrable_conv_integrand (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s : ℝ} (hs : 0 ≤ s)
    (u : SobolevRd d s) (ξ : Rd d) :
    Integrable (fun η : Rd d => g (ξ - η) * (u : Rd d → ℂ) η) volume := by
  have hu_vol : AEStronglyMeasurable (u : Rd d → ℂ) volume :=
    (Lp.aestronglyMeasurable u).mono_ac
      (Measure.absolutelyContinuous_of_le (volume_le_sobMeasure d hs))
  have hg_meas : AEStronglyMeasurable (fun η : Rd d => g (ξ - η)) volume :=
    (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine ⟨hg_meas.mul hu_vol, ?_⟩
  rw [HasFiniteIntegral]
  have hhc : Real.HolderConjugate (2 : ℝ) 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hle : ∫⁻ η, ‖g (ξ - η) * (u : Rd d → ℂ) η‖ₑ ∂volume ≤
      (∫⁻ η, ‖g (ξ - η)‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
      (∫⁻ η, ‖(u : Rd d → ℂ) η‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
    have hmul : (fun η => ‖g (ξ - η) * (u : Rd d → ℂ) η‖ₑ) =
        (fun η => ‖g (ξ - η)‖ₑ) * (fun η => ‖(u : Rd d → ℂ) η‖ₑ) := by
      ext η; simp [enorm_mul]
    rw [hmul]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc hg_meas.enorm hu_vol.enorm
  have hg_fin : (∫⁻ η, ‖g (ξ - η)‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) < ∞ := by
    have htr : ∫⁻ η, ‖g (ξ - η)‖ₑ ^ (2 : ℝ) ∂volume = ∫⁻ ζ, ‖g ζ‖ₑ ^ (2 : ℝ) ∂volume :=
      lintegral_sub_left_eq_self (fun ζ => ‖g ζ‖ₑ ^ (2 : ℝ)) ξ
    rw [htr]
    have hm : eLpNorm (g : Rd d → ℂ) 2 volume < ∞ := (g.memLp 2 volume).2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hm
    simpa [ENNReal.toReal_ofNat] using hm
  have hu_fin : (∫⁻ η, ‖(u : Rd d → ℂ) η‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) < ∞ := by
    have hm : eLpNorm (u : Rd d → ℂ) 2 volume < ∞ :=
      ((Lp.memLp u).mono_measure (volume_le_sobMeasure d hs)).2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hm
    simpa [ENNReal.toReal_ofNat] using hm
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top hg_fin hu_fin)

lemma norm_convFn_le (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s : ℝ} (hs : 0 ≤ s)
    (u : SobolevRd d s) (ξ : Rd d) :
    ‖convFn d g u ξ‖ ≤ ‖g.toLp 2 volume‖ * ‖u‖ := by
  have hu_vol : AEStronglyMeasurable (u : Rd d → ℂ) volume :=
    (Lp.aestronglyMeasurable u).mono_ac
      (Measure.absolutelyContinuous_of_le (volume_le_sobMeasure d hs))
  have hg_meas : AEStronglyMeasurable (fun η : Rd d => g (ξ - η)) volume :=
    (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hhc : Real.HolderConjugate (2 : ℝ) 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hen : ‖convFn d g u ξ‖ₑ ≤
      eLpNorm (g : Rd d → ℂ) 2 volume * eLpNorm (u : Rd d → ℂ) 2 (sobMeasure d s) := by
    calc ‖convFn d g u ξ‖ₑ
        ≤ ∫⁻ η, ‖g (ξ - η) * (u : Rd d → ℂ) η‖ₑ ∂volume :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ η, ((fun η => ‖g (ξ - η)‖ₑ) * (fun η => ‖(u : Rd d → ℂ) η‖ₑ)) η ∂volume := by
          congr 1; ext η; simp [enorm_mul]
      _ ≤ (∫⁻ η, ‖g (ξ - η)‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
          (∫⁻ η, ‖(u : Rd d → ℂ) η‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc hg_meas.enorm hu_vol.enorm
      _ = eLpNorm (g : Rd d → ℂ) 2 volume * eLpNorm (u : Rd d → ℂ) 2 volume := by
          rw [lintegral_sub_left_eq_self (fun ζ => ‖g ζ‖ₑ ^ (2 : ℝ)) ξ,
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
            eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          simp [ENNReal.toReal_ofNat]
      _ ≤ eLpNorm (g : Rd d → ℂ) 2 volume * eLpNorm (u : Rd d → ℂ) 2 (sobMeasure d s) := by
          gcongr
          exact volume_le_sobMeasure d hs
  have hne : eLpNorm (g : Rd d → ℂ) 2 volume * eLpNorm (u : Rd d → ℂ) 2 (sobMeasure d s) ≠ ∞ :=
    ENNReal.mul_ne_top (g.memLp 2 volume).2.ne (Lp.eLpNorm_ne_top u)
  have hreal := ENNReal.toReal_mono hne hen
  rw [ENNReal.toReal_mul, ← ofReal_norm (convFn d g u ξ),
    ENNReal.toReal_ofReal (norm_nonneg _)] at hreal
  have hg_norm : ‖g.toLp 2 volume‖ = (eLpNorm (g : Rd d → ℂ) 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (g.coeFn_toLp 2 volume)]
  rw [hg_norm, Lp.norm_def]
  exact hreal

lemma convFn_lipschitz_on_ball (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s : ℝ} (hs : 0 ≤ s)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : SobolevRd d s) (ξ₁ ξ₂ : Rd d),
      ξ₁ ∈ Metric.closedBall 0 R → ξ₂ ∈ Metric.closedBall 0 R →
      ‖convFn d g u ξ₁ - convFn d g u ξ₂‖ ≤ L * ‖ξ₁ - ξ₂‖ * ‖u‖ := by
  set k : ℕ := d + 1
  have hk_gt : (Module.finrank ℝ (Rd d) : ℝ) < (k : ℝ) := by
    simp [k, Rd]
  have hint_w : Integrable (fun η : Rd d => (1 + ‖η‖) ^ (-(k : ℝ))) volume :=
    integrable_one_add_norm hk_gt
  set C_g : ℝ := (2 : ℝ) ^ k * (SchwartzMap.seminorm ℝ 0 1 g + SchwartzMap.seminorm ℝ k 1 g)
  have hCg_nn : 0 ≤ C_g := by
    have h0 : 0 ≤ SchwartzMap.seminorm ℝ 0 1 g := apply_nonneg _ _
    have hk : 0 ≤ SchwartzMap.seminorm ℝ k 1 g := apply_nonneg _ _
    positivity
  have hderiv_bound : ∀ z : Rd d, (1 + ‖z‖) ^ k * ‖fderiv ℝ (g : Rd d → ℂ) z‖ ≤ C_g := by
    intro z
    have h1 := one_add_pow_le (norm_nonneg z) k
    have hs0 : ‖fderiv ℝ (g : Rd d → ℂ) z‖ ≤ SchwartzMap.seminorm ℝ 0 1 g := by
      have := SchwartzMap.le_seminorm ℝ 0 1 g z
      simpa [norm_iteratedFDeriv_one] using this
    have hsk : ‖z‖ ^ k * ‖fderiv ℝ (g : Rd d → ℂ) z‖ ≤ SchwartzMap.seminorm ℝ k 1 g := by
      have := SchwartzMap.le_seminorm ℝ k 1 g z
      simpa [norm_iteratedFDeriv_one] using this
    calc (1 + ‖z‖) ^ k * ‖fderiv ℝ (g : Rd d → ℂ) z‖
        ≤ ((2 : ℝ) ^ k * (1 + ‖z‖ ^ k)) * ‖fderiv ℝ (g : Rd d → ℂ) z‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖fderiv ℝ (g : Rd d → ℂ) z‖ + ‖z‖ ^ k * ‖fderiv ℝ (g : Rd d → ℂ) z‖) := by
          ring
      _ ≤ (2 : ℝ) ^ k * (SchwartzMap.seminorm ℝ 0 1 g + SchwartzMap.seminorm ℝ k 1 g) := by
          gcongr
  set I_d : ℝ :=
    (∫⁻ η : Rd d, ENNReal.ofReal ((1 + ‖η‖) ^ (-(k : ℝ))) ∂volume).toReal ^ (1 / (2 : ℝ))
  have hId_nn : 0 ≤ I_d := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set L : ℝ := C_g * (1 + R) ^ k * I_d
  refine ⟨L, by positivity, fun u ξ₁ ξ₂ hξ₁ hξ₂ => ?_⟩
  have hξ₁_n : ‖ξ₁‖ ≤ R := by simpa [Metric.mem_closedBall] using hξ₁
  have hξ₂_n : ‖ξ₂‖ ≤ R := by simpa [Metric.mem_closedBall] using hξ₂
  have hsub_eq : convFn d g u ξ₁ - convFn d g u ξ₂ =
      ∫ η, (g (ξ₁ - η) - g (ξ₂ - η)) * (u : Rd d → ℂ) η ∂volume := by
    unfold convFn
    rw [← integral_sub (integrable_conv_integrand d g hs u ξ₁)
      (integrable_conv_integrand d g hs u ξ₂)]
    refine integral_congr_ae (Eventually.of_forall (fun η => by ring))
  have hpt : ∀ η : Rd d, ‖g (ξ₁ - η) - g (ξ₂ - η)‖ ≤
      C_g * (1 + R) ^ k * (1 + ‖η‖) ^ (-(k : ℝ)) * ‖ξ₁ - ξ₂‖ := by
    intro η
    have hmvt : ‖g (ξ₁ - η) - g (ξ₂ - η)‖ ≤
        (C_g * (1 + R) ^ k * (1 + ‖η‖) ^ (-(k : ℝ))) * ‖(ξ₁ - η) - (ξ₂ - η)‖ := by
      refine (convex_segment (ξ₂ - η) (ξ₁ - η)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (g.smooth 1).differentiable (by norm_num) z) (fun z hz => ?_)
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
      have hmid : ‖a • (ξ₂ - η) + b • (ξ₁ - η) + η‖ ≤ R := by
        have hEq : a • (ξ₂ - η) + b • (ξ₁ - η) + η = a • ξ₂ + b • ξ₁ := by
          simp only [smul_sub]
          have : -(a • η) + -(b • η) + η = 0 := by
            rw [← neg_add, ← add_smul, hab, one_smul, neg_add_cancel]
          calc a • ξ₂ - a • η + (b • ξ₁ - b • η) + η
              = a • ξ₂ + b • ξ₁ + (-(a • η) + -(b • η) + η) := by abel
            _ = a • ξ₂ + b • ξ₁ := by rw [this, add_zero]
        rw [hEq]
        calc ‖a • ξ₂ + b • ξ₁‖ ≤ ‖a • ξ₂‖ + ‖b • ξ₁‖ := norm_add_le _ _
          _ = a * ‖ξ₂‖ + b * ‖ξ₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * R + b * R := by gcongr
          _ = R := by rw [← add_mul, hab, one_mul]
      set z := a • (ξ₂ - η) + b • (ξ₁ - η)
      have hη : 1 + ‖η‖ ≤ (1 + R) * (1 + ‖z‖) := by
        have h1 : ‖η‖ ≤ ‖z + η‖ + ‖z‖ := by
          have := norm_sub_le (z + η) z
          simpa [add_sub_cancel_left] using this
        nlinarith [norm_nonneg z]
      have hpow_le : (1 + ‖η‖) ^ k ≤ (1 + R) ^ k * (1 + ‖z‖) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hη k
      have hpos_η : 0 < (1 + ‖η‖) ^ k := by positivity
      have hpos_z : 0 < (1 + ‖z‖) ^ k := by positivity
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      have hstep : ‖fderiv ℝ (g : Rd d → ℂ) z‖ * (1 + ‖η‖) ^ k ≤ C_g * (1 + R) ^ k := by
        calc ‖fderiv ℝ (g : Rd d → ℂ) z‖ * (1 + ‖η‖) ^ k
            ≤ ‖fderiv ℝ (g : Rd d → ℂ) z‖ * ((1 + R) ^ k * (1 + ‖z‖) ^ k) :=
              mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
          _ = (1 + R) ^ k * ((1 + ‖z‖) ^ k * ‖fderiv ℝ (g : Rd d → ℂ) z‖) := by ring
          _ ≤ (1 + R) ^ k * C_g := mul_le_mul_of_nonneg_left (hderiv_bound z) (by positivity)
          _ = C_g * (1 + R) ^ k := mul_comm _ _
      rw [mul_assoc, ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hpos_η]
      exact hstep
    simpa [sub_sub_sub_cancel_right] using hmvt
  have hu_vol : AEStronglyMeasurable (u : Rd d → ℂ) volume :=
    (Lp.aestronglyMeasurable u).mono_ac
      (Measure.absolutelyContinuous_of_le (volume_le_sobMeasure d hs))
  have hw_meas : AEMeasurable (fun η : Rd d => ENNReal.ofReal ((1 + ‖η‖) ^ (-(k : ℝ)))) volume :=
    (ENNReal.continuous_ofReal.comp
      ((continuous_const.add continuous_norm).rpow_const (fun x =>
        Or.inl (by dsimp only [Pi.add_apply]; linarith [norm_nonneg x])))).measurable.aemeasurable
  have hhc : Real.HolderConjugate (2 : ℝ) 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hen_int : ‖convFn d g u ξ₁ - convFn d g u ξ₂‖ₑ ≤
      ENNReal.ofReal (C_g * (1 + R) ^ k * ‖ξ₁ - ξ₂‖) *
      ((∫⁻ η : Rd d, ENNReal.ofReal ((1 + ‖η‖) ^ (-(k : ℝ))) ∂volume) ^ (1 / (2 : ℝ)) *
       eLpNorm (u : Rd d → ℂ) 2 (sobMeasure d s)) := by
    rw [hsub_eq]
    calc ‖∫ η, (g (ξ₁ - η) - g (ξ₂ - η)) * (u : Rd d → ℂ) η ∂volume‖ₑ
        ≤ ∫⁻ η, ‖(g (ξ₁ - η) - g (ξ₂ - η)) * (u : Rd d → ℂ) η‖ₑ ∂volume :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ η, ENNReal.ofReal (C_g * (1 + R) ^ k * ‖ξ₁ - ξ₂‖) *
            (ENNReal.ofReal ((1 + ‖η‖) ^ (-(k : ℝ))) * ‖(u : Rd d → ℂ) η‖ₑ) ∂volume := by
          refine lintegral_mono (fun η => ?_)
          rw [enorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          gcongr
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          linarith [hpt η]
      _ = ENNReal.ofReal (C_g * (1 + R) ^ k * ‖ξ₁ - ξ₂‖) *
          ∫⁻ η, ((fun η : Rd d => ENNReal.ofReal ((1 + ‖η‖) ^ (-(k : ℝ)))) *
            (fun η : Rd d => ‖(u : Rd d → ℂ) η‖ₑ)) η ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
      _ ≤ ENNReal.ofReal (C_g * (1 + R) ^ k * ‖ξ₁ - ξ₂‖) *
          ((∫⁻ η, ENNReal.ofReal ((1 + ‖η‖) ^ (-(k : ℝ))) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
           (∫⁻ η, ‖(u : Rd d → ℂ) η‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))) := by
          gcongr
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc hw_meas hu_vol.enorm
      _ ≤ ENNReal.ofReal (C_g * (1 + R) ^ k * ‖ξ₁ - ξ₂‖) *
          ((∫⁻ η, ENNReal.ofReal ((1 + ‖η‖) ^ (-(k : ℝ))) ∂volume) ^ (1 / (2 : ℝ)) *
           eLpNorm (u : Rd d → ℂ) 2 (sobMeasure d s)) := by
          gcongr
          · have hle1 : (1 + ‖η‖) ^ (-(k : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg η]))
            have hnn : 0 ≤ (1 + ‖η‖) ^ (-(k : ℝ)) := by positivity
            rw [ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_two]
            nlinarith
          · calc (∫⁻ η, ‖(u : Rd d → ℂ) η‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))
                = eLpNorm (u : Rd d → ℂ) 2 volume := by
                  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
                  simp [ENNReal.toReal_ofNat]
              _ ≤ eLpNorm (u : Rd d → ℂ) 2 (sobMeasure d s) :=
                  eLpNorm_mono_measure _ (volume_le_sobMeasure d hs)
  have hlint_fin : ∫⁻ η : Rd d, ENNReal.ofReal ((1 + ‖η‖) ^ (-(k : ℝ))) ∂volume < ∞ := by
    have := hint_w.2
    rw [HasFiniteIntegral] at this
    refine lt_of_le_of_lt (lintegral_mono (fun η => ?_)) this
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  have hne : ENNReal.ofReal (C_g * (1 + R) ^ k * ‖ξ₁ - ξ₂‖) *
      ((∫⁻ η : Rd d, ENNReal.ofReal ((1 + ‖η‖) ^ (-(k : ℝ))) ∂volume) ^ (1 / (2 : ℝ)) *
       eLpNorm (u : Rd d → ℂ) 2 (sobMeasure d s)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlint_fin.ne).ne
        (Lp.eLpNorm_ne_top u))
  have hreal := ENNReal.toReal_mono hne hen_int
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow, ← Lp.norm_def] at hreal
  calc ‖convFn d g u ξ₁ - convFn d g u ξ₂‖
      ≤ C_g * (1 + R) ^ k * ‖ξ₁ - ξ₂‖ * (I_d * ‖u‖) := hreal
    _ = L * ‖ξ₁ - ξ₂‖ * ‖u‖ := by dsimp only [L]; ring

lemma continuous_convFn (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s : ℝ} (hs : 0 ≤ s) (u : SobolevRd d s) :
    Continuous (convFn d g u) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  obtain ⟨L, hL_nn, hLip⟩ := convFn_lipschitz_on_ball d g hs (R := ‖ξ₀‖ + 1) (by positivity)
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (L * ‖u‖ + 1)), by positivity, fun ξ hξ => ?_⟩
  have hξ_lt1 : dist ξ ξ₀ < 1 := lt_of_lt_of_le hξ (min_le_left _ _)
  have hξ_mem : ξ ∈ Metric.closedBall 0 (‖ξ₀‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have : ‖ξ‖ ≤ ‖ξ - ξ₀‖ + ‖ξ₀‖ := by
      have := norm_add_le (ξ - ξ₀) ξ₀; simpa [sub_add_cancel] using this
    rw [dist_eq_norm] at hξ_lt1
    linarith
  have hξ₀_mem : ξ₀ ∈ Metric.closedBall 0 (‖ξ₀‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have h1 := hLip u ξ ξ₀ hξ_mem hξ₀_mem
  rw [dist_eq_norm] at hξ ⊢
  have hξ_lt2 : ‖ξ - ξ₀‖ < ε / (L * ‖u‖ + 1) := lt_of_lt_of_le hξ (min_le_right _ _)
  have hden : 0 < L * ‖u‖ + 1 := by positivity
  have hmul : ‖ξ - ξ₀‖ * (L * ‖u‖ + 1) < ε := (lt_div_iff₀ hden).mp hξ_lt2
  nlinarith [norm_nonneg (ξ - ξ₀)]

lemma convFn_eLpNorm_le (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s : ℝ} (hs : 0 ≤ s) (u : SobolevRd d s) :
    eLpNorm (convFn d g u) 2 (sobMeasure d s) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) *
      (∫⁻ ζ : Rd d, ENNReal.ofReal (sobWeight d (s / 2) ζ * ‖g ζ‖) ∂volume) *
      eLpNorm (u : Rd d → ℂ) 2 (sobMeasure d s) := by
  let p : Rd d → ℝ≥0∞ := fun ζ => ENNReal.ofReal (sobWeight d (s / 2) ζ * ‖g ζ‖)
  have hp_meas : Measurable p :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_sobWeight d (s / 2)).mul g.continuous.norm).measurable
  set Ig : ℝ≥0∞ := ∫⁻ ζ : Rd d, p ζ ∂volume
  have hu_vol : AEStronglyMeasurable (u : Rd d → ℂ) volume :=
    (Lp.aestronglyMeasurable u).mono_ac
      (Measure.absolutelyContinuous_of_le (volume_le_sobMeasure d hs))
  let Q : Rd d → ℝ≥0∞ := fun η => ENNReal.ofReal (sobWeight d (s / 2) η) * ‖(u : Rd d → ℂ) η‖ₑ
  have hQ_meas : AEMeasurable Q volume :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_sobWeight d (s / 2)).measurable).aemeasurable.mul hu_vol.enorm
  have hhc : Real.HolderConjugate (2 : ℝ) 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hpt : ∀ ξ : Rd d,
      ENNReal.ofReal (sobWeight d s ξ) * ‖convFn d g u ξ‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ s) * Ig * ∫⁻ η, p (ξ - η) * Q η ^ (2 : ℝ) ∂volume := by
    intro ξ
    have hpξ_meas : AEMeasurable (fun η => p (ξ - η)) volume :=
      (hp_meas.comp (measurable_const.sub measurable_id)).aemeasurable
    have hstep1 : ENNReal.ofReal (sobWeight d (s / 2) ξ) * ‖convFn d g u ξ‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) *
        (Ig ^ (1 / (2 : ℝ)) * (∫⁻ η, p (ξ - η) * Q η ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))) := by
      calc ENNReal.ofReal (sobWeight d (s / 2) ξ) * ‖convFn d g u ξ‖ₑ
          ≤ ENNReal.ofReal (sobWeight d (s / 2) ξ) *
              ∫⁻ η, ‖g (ξ - η) * (u : Rd d → ℂ) η‖ₑ ∂volume := by
            gcongr; exact enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ η, ENNReal.ofReal (sobWeight d (s / 2) ξ) *
              (‖g (ξ - η)‖ₑ * ‖(u : Rd d → ℂ) η‖ₑ) ∂volume := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; ext η; rw [enorm_mul]
        _ ≤ ∫⁻ η, ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) * (p (ξ - η) * Q η) ∂volume := by
            refine lintegral_mono (fun η => ?_)
            have hpeetre := peetre_sobWeight d (show 0 ≤ s / 2 by linarith) ξ η
            have hleft : ENNReal.ofReal (sobWeight d (s / 2) ξ) * ‖g (ξ - η)‖ₑ ≤
                ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) * p (ξ - η) *
                ENNReal.ofReal (sobWeight d (s / 2) η) := by
              rw [← ofReal_norm, ← ENNReal.ofReal_mul (sobWeight_pos d (s / 2) ξ).le]
              dsimp only [p]
              have hnn1 : 0 ≤ (2 : ℝ) ^ (s / 2) := by positivity
              have hnn2 : 0 ≤ (2 : ℝ) ^ (s / 2) * (sobWeight d (s / 2) (ξ - η) * ‖g (ξ - η)‖) :=
                mul_nonneg hnn1 (mul_nonneg (sobWeight_pos _ _ _).le (norm_nonneg _))
              rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2]
              refine ENNReal.ofReal_le_ofReal ?_
              calc sobWeight d (s / 2) ξ * ‖g (ξ - η)‖
                  ≤ (2 ^ (s / 2) * sobWeight d (s / 2) (ξ - η) * sobWeight d (s / 2) η) *
                      ‖g (ξ - η)‖ := mul_le_mul_of_nonneg_right hpeetre (norm_nonneg _)
                _ = 2 ^ (s / 2) * (sobWeight d (s / 2) (ξ - η) * ‖g (ξ - η)‖) *
                      sobWeight d (s / 2) η := by ring
            calc ENNReal.ofReal (sobWeight d (s / 2) ξ) * (‖g (ξ - η)‖ₑ * ‖(u : Rd d → ℂ) η‖ₑ)
                = (ENNReal.ofReal (sobWeight d (s / 2) ξ) * ‖g (ξ - η)‖ₑ) *
                    ‖(u : Rd d → ℂ) η‖ₑ := by ring
              _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) * p (ξ - η) *
                    ENNReal.ofReal (sobWeight d (s / 2) η)) * ‖(u : Rd d → ℂ) η‖ₑ := by
                  gcongr
              _ = ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) * (p (ξ - η) * Q η) := by
                  dsimp only [Q]; ring
        _ = ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) *
            ∫⁻ η, ((fun η : Rd d => p (ξ - η) ^ (1 / (2 : ℝ))) *
              (fun η : Rd d => p (ξ - η) ^ (1 / (2 : ℝ)) * Q η)) η ∂volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; refine lintegral_congr (fun η => ?_)
            dsimp only [Pi.mul_apply, Q]
            rw [← mul_assoc (p (ξ - η) ^ (1 / (2 : ℝ))),
              ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
            norm_num
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) *
            ((∫⁻ η, (p (ξ - η) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) *
             (∫⁻ η, (p (ξ - η) ^ (1 / (2 : ℝ)) * Q η) ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))) := by
            gcongr
            exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc
              (hpξ_meas.pow_const _) ((hpξ_meas.pow_const _).mul hQ_meas)
        _ = ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) *
            (Ig ^ (1 / (2 : ℝ)) * (∫⁻ η, p (ξ - η) * Q η ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ))) := by
            congr 2
            · congr 1
              have h1 : (fun η => (p (ξ - η) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)) = fun η => p (ξ - η) := by
                ext η; rw [← ENNReal.rpow_mul]; norm_num
              rw [h1, lintegral_sub_left_eq_self p ξ]
            · congr 1
              refine lintegral_congr (fun η => ?_)
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
              norm_num
    have hsq := ENNReal.rpow_le_rpow hstep1 (show (0 : ℝ) ≤ 2 by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (sobWeight_pos d (s / 2) ξ).le (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      sobWeight_half_sq d s ξ, ← Real.rpow_mul (by norm_num)] at hsq
    simpa [mul_assoc] using hsq
  have hQ_sq : ∀ η : Rd d, Q η ^ (2 : ℝ) =
      ENNReal.ofReal (sobWeight d s η) * ‖(u : Rd d → ℂ) η‖ₑ ^ (2 : ℝ) := by
    intro η
    dsimp only [Q]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (sobWeight_pos d (s / 2) η).le (by norm_num),
      sobWeight_half_sq d s η]
  have hconv_meas : AEMeasurable (fun ξ => ‖convFn d g u ξ‖ₑ ^ (2 : ℝ)) volume :=
    (continuous_convFn d g hs u).aestronglyMeasurable.enorm.pow_const _
  have hprod_meas : AEMeasurable
      (Function.uncurry (fun ξ η : Rd d => p (ξ - η) * Q η ^ (2 : ℝ)))
      (volume.prod volume) := by
    have h1 : Measurable (fun x : Rd d × Rd d => p (x.1 - x.2)) :=
      hp_meas.comp (measurable_fst.sub measurable_snd)
    have h2 : AEMeasurable (fun x : Rd d × Rd d => Q x.2 ^ (2 : ℝ)) (volume.prod volume) :=
      (hQ_meas.pow_const _).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact h1.aemeasurable.mul h2
  have hlint : ∫⁻ ξ, ‖convFn d g u ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s) ≤
      ENNReal.ofReal ((2 : ℝ) ^ s) * (Ig * Ig) *
      ∫⁻ η, ‖(u : Rd d → ℂ) η‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s) := by
    rw [lintegral_sobMeasure d s hconv_meas,
      lintegral_sobMeasure d s (hu_vol.enorm.pow_const (2 : ℝ))]
    calc ∫⁻ ξ, ENNReal.ofReal (sobWeight d s ξ) * ‖convFn d g u ξ‖ₑ ^ (2 : ℝ) ∂volume
        ≤ ∫⁻ ξ, ENNReal.ofReal ((2 : ℝ) ^ s) * Ig *
            (∫⁻ η, p (ξ - η) * Q η ^ (2 : ℝ) ∂volume) ∂volume := lintegral_mono hpt
      _ = ENNReal.ofReal ((2 : ℝ) ^ s) * Ig *
            ∫⁻ ξ, ∫⁻ η, p (ξ - η) * Q η ^ (2 : ℝ) ∂volume ∂volume := by
          rw [lintegral_const_mul' _ _]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
            have hint := (schwartz_sobWeight_integrable d g hs).2
            rw [HasFiniteIntegral] at hint
            have hle : Ig ≤ ∫⁻ ζ, ‖sobWeight d (s / 2) ζ * ‖g ζ‖‖ₑ ∂volume := by
              refine lintegral_mono (fun ζ => ?_)
              dsimp only [p]
              rw [← ofReal_norm,
                Real.norm_of_nonneg (mul_nonneg (sobWeight_pos _ _ _).le (norm_nonneg _))]
            exact (lt_of_le_of_lt hle hint).ne)
      _ = ENNReal.ofReal ((2 : ℝ) ^ s) * Ig *
            ∫⁻ η, ∫⁻ ξ, p (ξ - η) * Q η ^ (2 : ℝ) ∂volume ∂volume := by
          rw [lintegral_lintegral_swap hprod_meas]
      _ = ENNReal.ofReal ((2 : ℝ) ^ s) * Ig *
            ∫⁻ η, (∫⁻ ξ, p (ξ - η) ∂volume) * Q η ^ (2 : ℝ) ∂volume := by
          congr 1; refine lintegral_congr (fun η => ?_)
          have hm : Measurable (fun ξ : Rd d => p (ξ - η)) :=
            hp_meas.comp (measurable_sub_const η)
          rw [lintegral_mul_const _ hm]
      _ = ENNReal.ofReal ((2 : ℝ) ^ s) * Ig *
            ∫⁻ η, Ig * (ENNReal.ofReal (sobWeight d s η) *
              ‖(u : Rd d → ℂ) η‖ₑ ^ (2 : ℝ)) ∂volume := by
          congr 1; refine lintegral_congr (fun η => ?_)
          rw [lintegral_sub_right_eq_self p η, hQ_sq η]
      _ = ENNReal.ofReal ((2 : ℝ) ^ s) * (Ig * Ig) *
            ∫⁻ η, ENNReal.ofReal (sobWeight d s η) * ‖(u : Rd d → ℂ) η‖ₑ ^ (2 : ℝ) ∂volume := by
          have hIg_ne : Ig ≠ ∞ := by
            have hint := (schwartz_sobWeight_integrable d g hs).2
            rw [HasFiniteIntegral] at hint
            have hle : Ig ≤ ∫⁻ ζ, ‖sobWeight d (s / 2) ζ * ‖g ζ‖‖ₑ ∂volume := by
              refine lintegral_mono (fun ζ => ?_)
              dsimp only [p]
              rw [← ofReal_norm,
                Real.norm_of_nonneg (mul_nonneg (sobWeight_pos _ _ _).le (norm_nonneg _))]
            exact (lt_of_le_of_lt hle hint).ne
          rw [lintegral_const_mul' _ _ hIg_ne]
          ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hrpow := ENNReal.rpow_le_rpow hlint (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.rpow_mul (by norm_num)] at hrpow
  norm_num at hrpow
  simpa [div_eq_mul_inv, mul_assoc] using hrpow

lemma convFn_memLp (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s : ℝ} (hs : 0 ≤ s) (u : SobolevRd d s) :
    MemLp (convFn d g u) 2 (sobMeasure d s) := by
  refine ⟨(continuous_convFn d g hs u).aestronglyMeasurable, ?_⟩
  have hle := convFn_eLpNorm_le d g hs u
  have hIg_lt : ∫⁻ ζ : Rd d, ENNReal.ofReal (sobWeight d (s / 2) ζ * ‖g ζ‖) ∂volume < ∞ := by
    have hint := (schwartz_sobWeight_integrable d g hs).2
    rw [HasFiniteIntegral] at hint
    refine lt_of_le_of_lt (lintegral_mono (fun ζ => ?_)) hint
    rw [← ofReal_norm,
      Real.norm_of_nonneg (mul_nonneg (sobWeight_pos _ _ _).le (norm_nonneg _))]
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIg_lt) (Lp.eLpNorm_lt_top u))

/-- Frequency-space convolution operator `K_g : H^s(ℝ^d) →L[ℂ] H^s(ℝ^d)` for `g ∈ 𝓢(ℝ^d, ℂ)`. -/
noncomputable def convOp (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    SobolevRd d s →L[ℂ] SobolevRd d s :=
  let Ig : ℝ≥0∞ := ∫⁻ ζ : Rd d, ENNReal.ofReal (sobWeight d (s / 2) ζ * ‖g ζ‖) ∂volume
  let f : SobolevRd d s →ₗ[ℂ] SobolevRd d s :=
    { toFun := fun u => (convFn_memLp d g hs u).toLp (convFn d g u)
      map_add' := fun u v => by
        apply Lp.ext
        have hadd : convFn d g (u + v) = fun ξ => convFn d g u ξ + convFn d g v ξ := by
          ext ξ
          unfold convFn
          rw [← integral_add (integrable_conv_integrand d g hs u ξ)
            (integrable_conv_integrand d g hs v ξ)]
          refine integral_congr_ae ?_
          filter_upwards [(sobMeasure_ae_eq_iff d s).mp (Lp.coeFn_add u v)] with η hη
          rw [hη, Pi.add_apply, mul_add]
        filter_upwards [MemLp.coeFn_toLp (convFn_memLp d g hs (u + v)),
          MemLp.coeFn_toLp (convFn_memLp d g hs u),
          MemLp.coeFn_toLp (convFn_memLp d g hs v),
          Lp.coeFn_add ((convFn_memLp d g hs u).toLp (convFn d g u))
            ((convFn_memLp d g hs v).toLp (convFn d g v))] with ξ h1 h2 h3 h4
        simp only [Pi.add_apply] at h4
        rw [h1, hadd, h4, h2, h3]
      map_smul' := fun c u => by
        apply Lp.ext
        have hsm : convFn d g (c • u) = fun ξ => c * convFn d g u ξ := by
          ext ξ
          unfold convFn
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [(sobMeasure_ae_eq_iff d s).mp (Lp.coeFn_smul c u)] with η hη
          simp only [Pi.smul_apply, smul_eq_mul] at hη
          rw [hη]; ring
        filter_upwards [MemLp.coeFn_toLp (convFn_memLp d g hs (c • u)),
          MemLp.coeFn_toLp (convFn_memLp d g hs u),
          Lp.coeFn_smul c ((convFn_memLp d g hs u).toLp (convFn d g u))] with ξ h1 h2 h3
        simp only [Pi.smul_apply, smul_eq_mul] at h3
        rw [h1, hsm, RingHom.id_apply, h3, h2] }
  LinearMap.mkContinuous f ((2 : ℝ) ^ (s / 2) * Ig.toReal) (fun u => by
    rw [Lp.norm_def, Lp.norm_def]
    have hcoe : ((f u : SobolevRd d s) : Rd d → ℂ) =ᵐ[sobMeasure d s] convFn d g u :=
      MemLp.coeFn_toLp (convFn_memLp d g hs u)
    rw [eLpNorm_congr_ae hcoe]
    have hIg_lt : Ig < ∞ := by
      have hint := (schwartz_sobWeight_integrable d g hs).2
      rw [HasFiniteIntegral] at hint
      refine lt_of_le_of_lt (lintegral_mono (fun ζ => ?_)) hint
      rw [← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg (sobWeight_pos _ _ _).le (norm_nonneg _))]
    have hne : ENNReal.ofReal ((2 : ℝ) ^ (s / 2)) * Ig *
        eLpNorm (u : Rd d → ℂ) 2 (sobMeasure d s) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIg_lt.ne) (Lp.eLpNorm_ne_top u)
    have hreal := ENNReal.toReal_mono hne (convFn_eLpNorm_le d g hs u)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    exact hreal)

lemma coeFn_convOp (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s : ℝ} (hs : 0 ≤ s) (u : SobolevRd d s) :
    ((convOp d g hs u : SobolevRd d s) : Rd d → ℂ) =ᵐ[volume] convFn d g u :=
  (sobMeasure_ae_eq_iff d s).mp (MemLp.coeFn_toLp (convFn_memLp d g hs u))

lemma mulSchwartz_eLpNorm_le (d : ℕ) (χ : 𝓢(Rd d, ℂ)) (f : Lp (α := Rd d) ℂ 2 volume) :
    eLpNorm (fun x => χ x * (f : Rd d → ℂ) x) 2 volume ≤
      ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 χ) * eLpNorm (f : Rd d → ℂ) 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have h1 : ∫⁻ x, ‖χ x * (f : Rd d → ℂ) x‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 χ) ^ (2 : ℝ) *
      ∫⁻ x, ‖(f : Rd d → ℂ) x‖ₑ ^ (2 : ℝ) ∂volume := by
    rw [← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
    refine lintegral_mono (fun x => ?_)
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ χ x)
  have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul] at h2
  simpa using h2

lemma mulSchwartz_memLp (d : ℕ) (χ : 𝓢(Rd d, ℂ)) (f : Lp (α := Rd d) ℂ 2 volume) :
    MemLp (fun x => χ x * (f : Rd d → ℂ) x) 2 volume :=
  ⟨χ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f),
   lt_of_le_of_lt (mulSchwartz_eLpNorm_le d χ f)
     (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))⟩

/-- Pointwise multiplication on `L^2(ℝ^d)` by a Schwartz function `χ`. -/
noncomputable def mulSchwartzCLM (d : ℕ) (χ : 𝓢(Rd d, ℂ)) :
    Lp (α := Rd d) ℂ 2 volume →L[ℂ] Lp (α := Rd d) ℂ 2 volume :=
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 χ
  let lm : Lp (α := Rd d) ℂ 2 volume →ₗ[ℂ] Lp (α := Rd d) ℂ 2 volume :=
    { toFun := fun f => (mulSchwartz_memLp d χ f).toLp (fun x => χ x * (f : Rd d → ℂ) x)
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mulSchwartz_memLp d χ (f₁ + f₂)), Lp.coeFn_add f₁ f₂,
          MemLp.coeFn_toLp (mulSchwartz_memLp d χ f₁), MemLp.coeFn_toLp (mulSchwartz_memLp d χ f₂),
          Lp.coeFn_add ((mulSchwartz_memLp d χ f₁).toLp _)
            ((mulSchwartz_memLp d χ f₂).toLp _)] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5
        rw [h1, h2, h5, h3, h4, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (mulSchwartz_memLp d χ (c • f)), Lp.coeFn_smul c f,
          MemLp.coeFn_toLp (mulSchwartz_memLp d χ f),
          Lp.coeFn_smul c ((mulSchwartz_memLp d χ f).toLp _)] with x h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul] at h2 h4
        rw [h1, h2, RingHom.id_apply, h4, h3]; ring }
  LinearMap.mkContinuous lm C (fun f => by
    rw [Lp.norm_def, Lp.norm_def]
    have hcoe : ((lm f : Lp (α := Rd d) ℂ 2 volume) : Rd d → ℂ) =ᵐ[volume]
        fun x => χ x * (f : Rd d → ℂ) x := MemLp.coeFn_toLp (mulSchwartz_memLp d χ f)
    rw [eLpNorm_congr_ae hcoe]
    have hCnn : 0 ≤ C := apply_nonneg _ _
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
      (mulSchwartz_eLpNorm_le d χ f)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCnn] at hreal
    exact hreal)

lemma coeFn_mulSchwartzCLM (d : ℕ) (χ : 𝓢(Rd d, ℂ)) (f : Lp (α := Rd d) ℂ 2 volume) :
    ((mulSchwartzCLM d χ f : Lp (α := Rd d) ℂ 2 volume) : Rd d → ℂ) =ᵐ[volume]
      fun x => χ x * (f : Rd d → ℂ) x :=
  MemLp.coeFn_toLp (mulSchwartz_memLp d χ f)

/-- Key Fourier identity: convolution by `𝓕 χ` in frequency space corresponds to multiplication
by `χ` in physical space. -/
lemma physMap_convOp (d : ℕ) (χ : 𝓢(Rd d, ℂ)) {s : ℝ} (hs : 0 ≤ s) (u : SobolevRd d s) :
    physMap d hs (convOp d (𝓕 χ) hs u) = mulSchwartzCLM d χ (physMap d hs u) := by
  let L₁ : SobolevRd d s →L[ℂ] Lp (α := Rd d) ℂ 2 volume :=
    (physMap d hs).comp (convOp d (𝓕 χ) hs)
  let L₂ : SobolevRd d s →L[ℂ] Lp (α := Rd d) ℂ 2 volume :=
    (mulSchwartzCLM d χ).comp (physMap d hs)
  suffices hEq : L₁ = L₂ from DFunLike.congr_fun hEq u
  -- Show L₁ and L₂ agree on the dense subset of C_c^∞ (hence Schwartz) functions in SobolevRd d s
  have hcl : IsClosed {w : SobolevRd d s | L₁ w = L₂ w} := isClosed_eq L₁.continuous L₂.continuous
  have hdense : ∀ w : SobolevRd d s, w ∈ closure {w : SobolevRd d s | L₁ w = L₂ w} := by
    have : IsFiniteMeasureOnCompacts (sobMeasure d s) := isFiniteMeasureOnCompacts_sobMeasure d s
    intro w
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨h_fn, hh_supp, hh_smooth, hh_dist⟩ :=
      MemLp.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num) (Lp.memLp w) (half_pos hε)
    let h : 𝓢(Rd d, ℂ) := hh_supp.toSchwartzMap hh_smooth
    have hh_mem : MemLp (h : Rd d → ℂ) 2 (sobMeasure d s) :=
      hh_smooth.continuous.memLp_of_hasCompactSupport hh_supp
    set v : SobolevRd d s := hh_mem.toLp h
    refine ⟨v, ?_, ?_⟩
    · -- Prove L₁ v = L₂ v using SchwartzMap.convolution and toLp_fourierInv_eq!
      change physMap d hs (convOp d (𝓕 χ) hs v) = mulSchwartzCLM d χ (physMap d hs v)
      have hv_coe : (v : Rd d → ℂ) =ᵐ[volume] (h : Rd d → ℂ) :=
        (sobMeasure_ae_eq_iff d s).mp (MemLp.coeFn_toLp hh_mem)
      let conv_s : 𝓢(Rd d, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 χ) h
      have hconv_eq : ∀ ξ : Rd d, convFn d (𝓕 χ) v ξ = conv_s ξ := by
        intro ξ
        have h1 : convFn d (𝓕 χ) v ξ = ∫ η, (𝓕 χ) (ξ - η) * h η ∂volume := by
          unfold convFn
          refine integral_congr_ae ?_
          filter_upwards [hv_coe] with η hη
          rw [hη]
        have h2 : ∫ η, (𝓕 χ) (ξ - η) * h η ∂volume = ∫ ζ, (𝓕 χ) ζ * h (ξ - ζ) ∂volume := by
          have := integral_sub_left_eq_self (fun ζ => (𝓕 χ) ζ * h (ξ - ζ)) volume ξ
          simpa [sub_sub_cancel] using this
        rw [h1, h2]
        exact (SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (𝓕 χ) h ξ).symm
      have htoL2_conv : toL2Freq d hs (convOp d (𝓕 χ) hs v) = conv_s.toLp 2 volume := by
        apply Lp.ext
        filter_upwards [coeFn_toL2Freq d hs (convOp d (𝓕 χ) hs v),
          coeFn_convOp d (𝓕 χ) hs v, conv_s.coeFn_toLp 2 volume] with ξ h1 h2 h3
        rw [h1, h2, hconv_eq ξ, h3]
      have htoL2_v : toL2Freq d hs v = h.toLp 2 volume := by
        apply Lp.ext
        filter_upwards [coeFn_toL2Freq d hs v, hv_coe, h.coeFn_toLp 2 volume] with ξ h1 h2 h3
        rw [h1, h2, h3]
      have hphys_conv : physMap d hs (convOp d (𝓕 χ) hs v) = (𝓕⁻ conv_s).toLp 2 volume := by
        change (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (toL2Freq d hs (convOp d (𝓕 χ) hs v)) = _
        rw [htoL2_conv]
        exact SchwartzMap.toLp_fourierInv_eq conv_s
      have hphys_v : physMap d hs v = (𝓕⁻ h).toLp 2 volume := by
        change (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (toL2Freq d hs v) = _
        rw [htoL2_v]
        exact SchwartzMap.toLp_fourierInv_eq h
      rw [hphys_conv, hphys_v]
      apply Lp.ext
      filter_upwards [(𝓕⁻ conv_s).coeFn_toLp 2 volume,
        coeFn_mulSchwartzCLM d χ ((𝓕⁻ h).toLp 2 volume),
        (𝓕⁻ h).coeFn_toLp 2 volume] with x h1 h2 h3
      rw [h1, h2, h3]
      -- Compute (𝓕⁻ conv_s) x = χ x * (𝓕⁻ h) x in 4 lines!
      have hf_neg : ∀ f : 𝓢(Rd d, ℂ), (𝓕⁻ f) x = (𝓕 f) (-x) := fun _ => rfl
      rw [hf_neg conv_s]
      dsimp only [conv_s]
      rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
      change (𝓕 (𝓕 χ)) (-x) * (𝓕 h) (-x) = χ x * (𝓕⁻ h) x
      rw [← hf_neg (𝓕 χ), ← hf_neg h, FourierTransform.fourierInv_fourier_eq]
    · rw [Lp.dist_def]
      have hsub : ((w : Rd d → ℂ) - (v : Rd d → ℂ)) =ᵐ[sobMeasure d s] ((w : Rd d → ℂ) - h_fn) := by
        filter_upwards [MemLp.coeFn_toLp hh_mem] with ξ hξ
        change (w : Rd d → ℂ) ξ - (v : Rd d → ℂ) ξ = (w : Rd d → ℂ) ξ - h_fn ξ
        rw [show (v : Rd d → ℂ) ξ = h ξ from hξ]
        rfl
      rw [eLpNorm_congr_ae hsub]
      have hle : (eLpNorm ((w : Rd d → ℂ) - h_fn) 2 (sobMeasure d s)).toReal ≤ ε / 2 := by
        calc (eLpNorm ((w : Rd d → ℂ) - h_fn) 2 (sobMeasure d s)).toReal
            ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh_dist
          _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
      linarith
  exact ContinuousLinearMap.ext (fun w => by
    have := hdense w
    rw [hcl.closure_eq] at this
    exact this)

/-- Compactness of `freqIncl ∘ convOp` from `H^{s₂}(ℝ^d)` to `H^{s₁}(ℝ^d)` for `0 ≤ s₁ < s₂`,
proved by explicit operator-norm approximation with finite-rank step operators. -/
lemma isCompactOperator_freqIncl_comp_convOp
    (d : ℕ) (g : 𝓢(Rd d, ℂ)) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) :
    IsCompactOperator ((freqIncl d hlt.le).comp (convOp d g (le_trans hs₁ hlt.le))) := by
  have hs₂ : 0 ≤ s₂ := le_trans hs₁ hlt.le
  have : IsFiniteMeasureOnCompacts (sobMeasure d s₁) := isFiniteMeasureOnCompacts_sobMeasure d s₁
  set A : SobolevRd d s₂ →L[ℂ] SobolevRd d s₁ := (freqIncl d hlt.le).comp (convOp d g hs₂)
  -- Show A lies in the closure of compact operators (which is closed!)
  suffices hmem : A ∈ closure {F : SobolevRd d s₂ →L[ℂ] SobolevRd d s₁ | IsCompactOperator F} by
    rw [isClosed_setOfPred_isCompactOperator.closure_eq] at hmem
    exact hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Step 1: Pick high-frequency cutoff R_f ≥ 1 so tail op-norm ≤ ε / 2
  set M : ℝ := ‖convOp d g hs₂‖ + 1
  have hM_pos : 0 < M := by positivity
  set R_f : ℝ := max 1 ((2 * M / ε) ^ (2 / (s₂ - s₁)))
  have hRf_ge1 : 1 ≤ R_f := le_max_left _ _
  have hRf_pos : 0 < R_f := by linarith
  have htail_w : ∀ ξ : Rd d, R_f ≤ ‖ξ‖ →
      sobWeight d s₁ ξ ≤ (ε / (2 * M)) ^ 2 * sobWeight d s₂ ξ := by
    intro ξ hξ
    have hbase : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
    have h1 : R_f ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith
    have h2 : (2 * M / ε) ^ (2 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) := by
      have hRf_ge : (2 * M / ε) ^ (2 / (s₂ - s₁)) ≤ R_f := le_max_right _ _
      calc (2 * M / ε) ^ (2 : ℝ)
          = ((2 * M / ε) ^ (2 / (s₂ - s₁))) ^ (s₂ - s₁) := by
            rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
        _ ≤ R_f ^ (s₂ - s₁) :=
            Real.rpow_le_rpow (by positivity) hRf_ge (sub_pos.mpr hlt).le
        _ ≤ (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) :=
            Real.rpow_le_rpow (by positivity) h1 (sub_pos.mpr hlt).le
    rw [Real.rpow_two] at h2
    have hsplit : sobWeight d s₂ ξ = (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) * sobWeight d s₁ ξ := by
      unfold sobWeight
      rw [← Real.rpow_add (by linarith)]
      congr 1; ring
    rw [hsplit]
    have hinv : 1 ≤ (ε / (2 * M)) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) := by
      have hmul : (ε / (2 * M)) ^ 2 * (2 * M / ε) ^ 2 = 1 := by
        field_simp [hε.ne', hM_pos.ne']
      calc (1 : ℝ) = (ε / (2 * M)) ^ 2 * (2 * M / ε) ^ 2 := hmul.symm
        _ ≤ (ε / (2 * M)) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    calc sobWeight d s₁ ξ = 1 * sobWeight d s₁ ξ := (one_mul _).symm
      _ ≤ ((ε / (2 * M)) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁)) * sobWeight d s₁ ξ :=
        mul_le_mul_of_nonneg_right hinv (sobWeight_pos d s₁ ξ).le
      _ = (ε / (2 * M)) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (s₂ - s₁) * sobWeight d s₁ ξ) := by ring
  -- Step 2: Get Lipschitz constant L on K = closedBall 0 R_f and choose step size δ > 0
  set K : Set (Rd d) := Metric.closedBall 0 R_f
  have hK_comp : IsCompact K := isCompact_closedBall 0 R_f
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  have hK_fin : sobMeasure d s₁ K ≠ ∞ := hK_comp.measure_lt_top.ne
  obtain ⟨L, hL_nn, hLip⟩ := convFn_lipschitz_on_ball d g hs₂ hRf_pos.le
  set volK : ℝ := (sobMeasure d s₁).real K
  have hvolK_nn : 0 ≤ volK := ENNReal.toReal_nonneg
  set δ : ℝ := (ε / 2) / (L * (Real.sqrt volK + 1) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hLδ : L * δ * Real.sqrt volK ≤ ε / 2 := by
    have hden : 0 < L * (Real.sqrt volK + 1) + 1 := by positivity
    have h1 : L * Real.sqrt volK ≤ L * (Real.sqrt volK + 1) + 1 := by nlinarith
    calc L * δ * Real.sqrt volK
        = (L * Real.sqrt volK) * ((ε / 2) / (L * (Real.sqrt volK + 1) + 1)) := by ring
      _ ≤ (L * (Real.sqrt volK + 1) + 1) * ((ε / 2) / (L * (Real.sqrt volK + 1) + 1)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ hden.ne'
  -- Step 3: Cover K by finitely many δ-balls centered at points in K, and disjointify!
  obtain ⟨t, ht_sub, ht_cov⟩ := hK_comp.elim_nhds_subcover (fun ξ => Metric.ball ξ δ)
    (fun ξ _ => Metric.ball_mem_nhds ξ hδ_pos)
  classical
  let m : ℕ := t.card
  let e : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let centers : Fin m → Rd d := fun j => (e j : Rd d)
  have hcenters_mem : ∀ j : Fin m, centers j ∈ K := fun j => ht_sub (e j).1 (e j).2
  have hcov_fin : K ⊆ ⋃ j : Fin m, Metric.ball (centers j) δ := by
    intro ξ hξ
    have h1 := ht_cov hξ
    simp only [Set.mem_iUnion, exists_prop] at h1 ⊢
    obtain ⟨c, hc, hξc⟩ := h1
    exact ⟨e.symm ⟨c, hc⟩, by simpa [centers] using hξc⟩
  let E : Fin m → Set (Rd d) := fun j =>
    (K ∩ Metric.ball (centers j) δ) \ ⋃ (k : Fin m) (_ : k < j), Metric.ball (centers k) δ
  have hE_meas : ∀ j : Fin m, MeasurableSet (E j) := fun j =>
    (hK_meas.inter Metric.isOpen_ball.measurableSet).diff
      (MeasurableSet.iUnion (fun _ =>
        MeasurableSet.iUnion (fun _ => Metric.isOpen_ball.measurableSet)))
  have hE_sub_K : ∀ j : Fin m, E j ⊆ K := fun j _ h => h.1.1
  have hE_sub_ball : ∀ j : Fin m, E j ⊆ Metric.ball (centers j) δ := fun j _ h => h.1.2
  have hE_fin : ∀ j : Fin m, sobMeasure d s₁ (E j) ≠ ∞ := fun j =>
    ne_of_lt (lt_of_le_of_lt (measure_mono (hE_sub_K j)) hK_comp.measure_lt_top)
  have hE_disj : Pairwise (fun j k => Disjoint (E j) (E k)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro ξ hξj hξk
    rcases lt_or_gt_of_ne hjk with hlt_jk | hgt_jk
    · exact hξk.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hlt_jk, hξj.1.2⟩⟩)
    · exact hξj.2 (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hgt_jk, hξk.1.2⟩⟩)
  have hE_union : ∀ ξ ∈ K, ∃ j : Fin m, ξ ∈ E j := by
    intro ξ hξ
    have hex : ∃ n : ℕ, ∃ hn : n < m, ξ ∈ Metric.ball (centers ⟨n, hn⟩) δ := by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov_fin hξ)
      exact ⟨j.1, j.2, hj⟩
    let n₀ : ℕ := Nat.find hex
    obtain ⟨hn₀, hball⟩ := Nat.find_spec hex
    refine ⟨⟨n₀, hn₀⟩, ⟨hξ, hball⟩, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro k hk hξk
    exact Nat.find_min hex hk ⟨k.2, hξk⟩
  -- Step 4: Build finite-rank step operator F = ∑ j, φ_j • 1_{E_j}
  let φ : Fin m → (SobolevRd d s₂ →L[ℂ] ℂ) := fun j =>
    let lm : SobolevRd d s₂ →ₗ[ℂ] ℂ :=
      { toFun := fun u => convFn d g u (centers j)
        map_add' := fun u v => by
          unfold convFn
          rw [← integral_add (integrable_conv_integrand d g hs₂ u (centers j))
            (integrable_conv_integrand d g hs₂ v (centers j))]
          refine integral_congr_ae ?_
          filter_upwards [(sobMeasure_ae_eq_iff d s₂).mp (Lp.coeFn_add u v)] with η hη
          change g (centers j - η) * ((u + v : SobolevRd d s₂) : Rd d → ℂ) η = _
          rw [hη, Pi.add_apply, mul_add]
        map_smul' := fun c u => by
          unfold convFn
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [(sobMeasure_ae_eq_iff d s₂).mp (Lp.coeFn_smul c u)] with η hη
          simp only [Pi.smul_apply, smul_eq_mul] at hη
          rw [hη]; ring }
    LinearMap.mkContinuous lm ‖g.toLp 2 volume‖ (fun u => norm_convFn_le d g hs₂ u (centers j))
  let v : Fin m → SobolevRd d s₁ := fun j => indicatorConstLp 2 (hE_meas j) (hE_fin j) (1 : ℂ)
  let rank1 : Fin m → (SobolevRd d s₂ →L[ℂ] SobolevRd d s₁) := fun j =>
    (ContinuousLinearMap.smulRightL ℂ ℂ (SobolevRd d s₁) (ContinuousLinearMap.id ℂ ℂ) (v j)).comp
      (φ j)
  let F : SobolevRd d s₂ →L[ℂ] SobolevRd d s₁ := ∑ j : Fin m, rank1 j
  have hF_comp : IsCompactOperator F := by
    have hrank1 : ∀ j : Fin m, IsCompactOperator (rank1 j) := fun j => by
      have hid : IsCompactOperator (ContinuousLinearMap.id ℂ ℂ) :=
        (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℂ)).mpr inferInstance
      exact (hid.comp_clm (φ j)).clm_comp
        (ContinuousLinearMap.smulRightL ℂ ℂ (SobolevRd d s₁) (ContinuousLinearMap.id ℂ ℂ) (v j))
    dsimp only [F]
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty =>
      simpa using (isCompactOperator_zero :
        IsCompactOperator (0 : SobolevRd d s₂ →L[ℂ] SobolevRd d s₁))
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hrank1 a).add ih
  refine ⟨F, hF_comp, ?_⟩
  -- Step 5: Prove dist A F < ε (actually ‖A - F‖ ≤ 3/4 * ε < ε!)
  rw [dist_eq_norm]
  have hnorm_le : ‖A - F‖ ≤ (3 / 4 : ℝ) * ε := by
    refine ContinuousLinearMap.opNorm_le_bound (A - F) (by positivity) (fun u => ?_)
    have hF_coe : ((F u : SobolevRd d s₁) : Rd d → ℂ) =ᵐ[volume]
        fun ξ => ∑ j : Fin m, (E j).indicator (fun _ => convFn d g u (centers j)) ξ := by
      have hsum_apply : F u = ∑ j : Fin m, (convFn d g u (centers j)) • v j := by
        simp [F, rank1, φ]
      rw [hsum_apply]
      have hterm : ∀ j : Fin m,
          (((convFn d g u (centers j)) • v j : SobolevRd d s₁) : Rd d → ℂ) =ᵐ[volume]
            (E j).indicator (fun _ => convFn d g u (centers j)) := by
        intro j
        filter_upwards
          [(sobMeasure_ae_eq_iff d s₁).mp (Lp.coeFn_smul (convFn d g u (centers j)) (v j)),
          (sobMeasure_ae_eq_iff d s₁).mp (indicatorConstLp_coeFn (p := 2) (hs := hE_meas j)
            (hμs := hE_fin j) (c := (1 : ℂ)))] with ξ h1 h2
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        rw [h1, h2]
        by_cases hξ : ξ ∈ E j
        · simp [Set.indicator_of_mem hξ]
        · simp [Set.indicator_of_notMem hξ]
      have hsum_coe : ∀ (s : Finset (Fin m)),
          ((∑ j ∈ s, (convFn d g u (centers j)) • v j : SobolevRd d s₁) : Rd d → ℂ) =ᵐ[volume]
            fun ξ => ∑ j ∈ s,
              (((convFn d g u (centers j)) • v j : SobolevRd d s₁) : Rd d → ℂ) ξ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact (sobMeasure_ae_eq_iff d s₁).mp (Lp.coeFn_zero ℂ 2 (sobMeasure d s₁))
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards
            [(sobMeasure_ae_eq_iff d s₁).mp (Lp.coeFn_add ((convFn d g u (centers a)) • v a)
              (∑ j ∈ s, (convFn d g u (centers j)) • v j)), ih] with ξ h1 h2
          simp only [Pi.add_apply] at h1
          rw [h1, h2, Finset.sum_insert ha]
      have hall : ∀ᵐ ξ ∂(volume : Measure (Rd d)), ∀ j : Fin m,
          (((convFn d g u (centers j)) • v j : SobolevRd d s₁) : Rd d → ℂ) ξ =
            (E j).indicator (fun _ => convFn d g u (centers j)) ξ :=
        ae_all_iff.mpr hterm
      filter_upwards [hsum_coe Finset.univ, hall] with ξ h1 h2
      rw [h1]
      exact Finset.sum_congr rfl (fun j _ => h2 j)
    have hA_coe : ((A u : SobolevRd d s₁) : Rd d → ℂ) =ᵐ[volume] convFn d g u :=
      (coeFn_freqIncl d hlt.le (convOp d g hs₂ u)).trans (coeFn_convOp d g hs₂ u)
    have hdiff_coe : (((A - F) u : SobolevRd d s₁) : Rd d → ℂ) =ᵐ[sobMeasure d s₁]
        fun ξ => convFn d g u ξ -
          ∑ j : Fin m, (E j).indicator (fun _ => convFn d g u (centers j)) ξ := by
      rw [sobMeasure_ae_eq_iff]
      filter_upwards [(sobMeasure_ae_eq_iff d s₁).mp (Lp.coeFn_sub (A u) (F u)),
        hA_coe, hF_coe] with ξ h1 h2 h3
      change ((A u - F u : SobolevRd d s₁) : Rd d → ℂ) ξ = _
      simp only [Pi.sub_apply] at h1
      rw [h1, h2, h3]
    -- Bound the L^2(sobMeasure d s₁) norm squared by splitting into K and Kᶜ!
    set w_fn : Rd d → ℂ :=
      fun ξ => convFn d g u ξ - ∑ j : Fin m, (E j).indicator (fun _ => convFn d g u (centers j)) ξ
    have hK_pt : ∀ ξ ∈ K, ‖w_fn ξ‖ ≤ L * δ * ‖u‖ := by
      intro ξ hξ
      obtain ⟨j₀, hj₀⟩ := hE_union ξ hξ
      have hsum_val : ∑ j : Fin m, (E j).indicator (fun _ => convFn d g u (centers j)) ξ =
          convFn d g u (centers j₀) := by
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hj₀ _
        · intro j _ hne
          have hnot : ξ ∉ E j := Set.disjoint_left.mp (hE_disj hne.symm) hj₀
          exact Set.indicator_of_notMem hnot _
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      dsimp only [w_fn]
      rw [hsum_val]
      have hdist : ‖ξ - centers j₀‖ ≤ δ := by
        have := hE_sub_ball j₀ hj₀
        rw [Metric.mem_ball, dist_eq_norm] at this
        exact this.le
      calc ‖convFn d g u ξ - convFn d g u (centers j₀)‖
          ≤ L * ‖ξ - centers j₀‖ * ‖u‖ := hLip u ξ (centers j₀) hξ (hcenters_mem j₀)
        _ ≤ L * δ * ‖u‖ := by gcongr
    have hKc_pt : ∀ ξ ∉ K, w_fn ξ = convFn d g u ξ := by
      intro ξ hξ
      have hsum0 : ∑ j : Fin m, (E j).indicator (fun _ => convFn d g u (centers j)) ξ = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        exact Set.indicator_of_notMem (fun h => hξ (hE_sub_K j h)) _
      simp [w_fn, hsum0]
    have hlint_split : ∫⁻ ξ, ‖w_fn ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁) =
        (∫⁻ ξ in K, ‖w_fn ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁)) +
        (∫⁻ ξ in Kᶜ, ‖w_fn ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁)) := by
      rw [← lintegral_add_compl _ hK_meas]
    have hlint_K : ∫⁻ ξ in K, ‖w_fn ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁) ≤
        ENNReal.ofReal ((ε / 2 * ‖u‖) ^ 2) := by
      calc ∫⁻ ξ in K, ‖w_fn ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁)
          ≤ ∫⁻ _ in K, ENNReal.ofReal ((L * δ * ‖u‖) ^ 2) ∂(sobMeasure d s₁) := by
            refine setLIntegral_mono' hK_meas (fun ξ hξ => ?_)
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
              Real.rpow_two]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hK_pt ξ hξ) 2)
        _ = ENNReal.ofReal ((L * δ * ‖u‖) ^ 2) * sobMeasure d s₁ K := by simp
        _ = ENNReal.ofReal ((L * δ * ‖u‖) ^ 2 * volK) := by
            rw [← ENNReal.ofReal_toReal hK_fin, ← ENNReal.ofReal_mul (sq_nonneg _)]
            rfl
        _ ≤ ENNReal.ofReal ((ε / 2 * ‖u‖) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : (L * δ * ‖u‖) ^ 2 * volK = (L * δ * Real.sqrt volK * ‖u‖) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hvolK_nn]; ring
            rw [h1]
            exact pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right hLδ (norm_nonneg u)) 2
    have hlint_Kc : ∫⁻ ξ in Kᶜ, ‖w_fn ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁) ≤
        ENNReal.ofReal ((ε / 2 * ‖u‖) ^ 2) := by
      have hconv_m : AEMeasurable (fun ξ => ‖convFn d g u ξ‖ₑ ^ (2 : ℝ)) volume :=
        (continuous_convFn d g hs₂ u).aestronglyMeasurable.enorm.pow_const _
      have hind_m : AEMeasurable (Kᶜ.indicator (fun ξ => ‖convFn d g u ξ‖ₑ ^ (2 : ℝ))) volume :=
        hconv_m.indicator hK_meas.compl
      calc ∫⁻ ξ in Kᶜ, ‖w_fn ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁)
          = ∫⁻ ξ in Kᶜ, ‖convFn d g u ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁) :=
            setLIntegral_congr_fun hK_meas.compl (fun ξ hξ => by rw [hKc_pt ξ hξ])
        _ = ∫⁻ ξ, Kᶜ.indicator (fun ξ => ‖convFn d g u ξ‖ₑ ^ (2 : ℝ)) ξ ∂(sobMeasure d s₁) := by
            rw [lintegral_indicator hK_meas.compl]
        _ = ∫⁻ ξ, ENNReal.ofReal (sobWeight d s₁ ξ) *
              Kᶜ.indicator (fun ξ => ‖convFn d g u ξ‖ₑ ^ (2 : ℝ)) ξ ∂volume :=
            lintegral_sobMeasure d s₁ hind_m
        _ ≤ ∫⁻ ξ, ENNReal.ofReal ((ε / (2 * M)) ^ 2) *
              (ENNReal.ofReal (sobWeight d s₂ ξ) * ‖convFn d g u ξ‖ₑ ^ (2 : ℝ)) ∂volume := by
            refine lintegral_mono (fun ξ => ?_)
            by_cases hξ : ξ ∈ Kᶜ
            · rw [Set.indicator_of_mem hξ, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
              have hge : R_f ≤ ‖ξ‖ := by
                have : ¬ ‖ξ‖ ≤ R_f := by simpa [K, Metric.mem_closedBall] using hξ
                linarith
              gcongr
              exact htail_w ξ hge
            · simp [Set.indicator_of_notMem hξ]
        _ = ENNReal.ofReal ((ε / (2 * M)) ^ 2) *
              ∫⁻ ξ, ‖convFn d g u ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₂) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sobMeasure d s₂ hconv_m]
        _ = ENNReal.ofReal ((ε / (2 * M)) ^ 2) *
              (eLpNorm (convFn d g u) 2 (sobMeasure d s₂)) ^ (2 : ℝ) := by
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            simp only [ENNReal.toReal_ofNat]
            rw [← ENNReal.rpow_mul]
            norm_num
        _ = ENNReal.ofReal ((ε / (2 * M)) ^ 2 * ‖convOp d g hs₂ u‖ ^ 2) := by
            have hcoe_op : ((convOp d g hs₂ u : SobolevRd d s₂) : Rd d → ℂ) =ᵐ[sobMeasure d s₂]
                convFn d g u := MemLp.coeFn_toLp (convFn_memLp d g hs₂ u)
            rw [← eLpNorm_congr_ae hcoe_op, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
              ← Lp.norm_def, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
              Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg _)]
        _ ≤ ENNReal.ofReal ((ε / 2 * ‖u‖) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hop : ‖convOp d g hs₂ u‖ ≤ M * ‖u‖ := by
              have h1 := (convOp d g hs₂).le_opNorm u
              nlinarith [norm_nonneg u]
            have hmul : ε / (2 * M) * ‖convOp d g hs₂ u‖ ≤ ε / 2 * ‖u‖ := by
              calc ε / (2 * M) * ‖convOp d g hs₂ u‖
                  ≤ ε / (2 * M) * (M * ‖u‖) := mul_le_mul_of_nonneg_left hop (by positivity)
                _ = ε / 2 * ‖u‖ := by field_simp [hM_pos.ne']
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) hmul 2
    have hlint_tot : ∫⁻ ξ, ‖w_fn ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁) ≤
        ENNReal.ofReal (((3 / 4 : ℝ) * ε * ‖u‖) ^ 2) := by
      calc ∫⁻ ξ, ‖w_fn ξ‖ₑ ^ (2 : ℝ) ∂(sobMeasure d s₁)
          ≤ ENNReal.ofReal ((ε / 2 * ‖u‖) ^ 2) + ENNReal.ofReal ((ε / 2 * ‖u‖) ^ 2) := by
            rw [hlint_split]; exact add_le_add hlint_K hlint_Kc
        _ = ENNReal.ofReal ((ε / 2 * ‖u‖) ^ 2 + (ε / 2 * ‖u‖) ^ 2) :=
            (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal (((3 / 4 : ℝ) * ε * ‖u‖) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [sq_nonneg (ε * ‖u‖)]
    rw [Lp.norm_def, eLpNorm_congr_ae hdiff_coe,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hrpow := ENNReal.rpow_le_rpow hlint_tot (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← Real.rpow_two, ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hrpow
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrpow
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    simpa only [one_div] using hreal
  linarith

lemma mem_span_vanishSet_iff (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (Ω : Set (Rd d)) (w : SobolevRd d s) :
    w ∈ Submodule.span ℂ (vanishSet d s Ω) ↔
      restrictToSet d Ω (physMap d hs w) = 0 := by
  rw [span_vanishSet_eq_ker d hs Ω, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]

/-- Orthogonal projection `H^s(ℝ^d) →L[ℂ] H^s(Ω)` onto `(span (vanishSet d s Ω))ᗮ`. -/
noncomputable def sobProj (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) :
    SobolevRd d s →L[ℂ] SobolevOpen d s Ω :=
  ((Submodule.span ℂ (vanishSet d s Ω))ᗮ).subtypeL.adjoint

lemma sobProj_subtype (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) (v : SobolevOpen d s Ω) :
    sobProj d s Ω (v : SobolevRd d s) = v := by
  apply ext_inner_left ℂ
  intro w
  rw [sobProj, ContinuousLinearMap.adjoint_inner_right]
  rfl

lemma sobProj_eq_zero_of_mem_span (d : ℕ) (s : ℝ) (Ω : Set (Rd d))
    {z : SobolevRd d s} (hz : z ∈ Submodule.span ℂ (vanishSet d s Ω)) :
    sobProj d s Ω z = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [sobProj, ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  change ⟪(w : SobolevRd d s), z⟫ = 0
  rw [← inner_conj_symm]
  simp [(Submodule.mem_orthogonal _ _).mp w.2 z hz]

lemma sub_sobProj_mem_span (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (Ω : Set (Rd d)) (w : SobolevRd d s) :
    w - (sobProj d s Ω w : SobolevRd d s) ∈ Submodule.span ℂ (vanishSet d s Ω) := by
  have horth : w - (sobProj d s Ω w : SobolevRd d s) ∈
      ((Submodule.span ℂ (vanishSet d s Ω))ᗮ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [inner_sub_right]
    have h1 : ⟪v, (sobProj d s Ω w : SobolevRd d s)⟫ =
        ⟪(⟨v, hv⟩ : SobolevOpen d s Ω), sobProj d s Ω w⟫ := rfl
    rw [h1, sobProj, ContinuousLinearMap.adjoint_inner_right]
    exact sub_self _
  rw [Submodule.orthogonal_orthogonal_eq_closure] at horth
  have hcl : (Submodule.span ℂ (vanishSet d s Ω)).topologicalClosure =
      Submodule.span ℂ (vanishSet d s Ω) := by
    ext x
    change x ∈ closure (Submodule.span ℂ (vanishSet d s Ω) : Set (SobolevRd d s)) ↔ _
    rw [(isClosed_span_vanishSet d hs Ω).closure_eq]
    rfl
  rwa [hcl] at horth

lemma restrictToSet_physMap_sobProj (d : ℕ) {s : ℝ} (hs : 0 ≤ s) (Ω : Set (Rd d))
    (w : SobolevRd d s) :
    restrictToSet d Ω (physMap d hs (sobProj d s Ω w : SobolevRd d s)) =
      restrictToSet d Ω (physMap d hs w) := by
  have hmem := (mem_span_vanishSet_iff d hs Ω _).mp (sub_sobProj_mem_span d hs Ω w)
  rw [map_sub, map_sub, sub_eq_zero] at hmem
  exact hmem.symm

lemma norm_sobProj_le_one (d : ℕ) (s : ℝ) (Ω : Set (Rd d)) (w : SobolevRd d s) :
    ‖sobProj d s Ω w‖ ≤ ‖w‖ := by
  by_cases h0 : sobProj d s Ω w = 0
  · rw [h0, norm_zero]; exact norm_nonneg w
  · have hpos : 0 < ‖sobProj d s Ω w‖ := norm_pos_iff.mpr h0
    have hsq : ‖sobProj d s Ω w‖ ^ 2 ≤ ‖sobProj d s Ω w‖ * ‖w‖ := by
      have h1 : ⟪sobProj d s Ω w, sobProj d s Ω w⟫ = ⟪(sobProj d s Ω w : SobolevRd d s), w⟫ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
      have h2 : ‖sobProj d s Ω w‖ ^ 2 = ‖⟪(sobProj d s Ω w : SobolevRd d s), w⟫‖ := by
        rw [← h1, inner_self_eq_norm_sq_to_K]
        change ‖sobProj d s Ω w‖ ^ 2 = ‖((‖sobProj d s Ω w‖ : ℂ) ^ 2)‖
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      rw [h2]
      exact norm_inner_le_norm (sobProj d s Ω w : SobolevRd d s) w
    nlinarith

/-- Natural restriction-preserving map `J : H^{s₂}(Ω) →L[ℂ] H^{s₁}(Ω)` for `0 ≤ s₁ ≤ s₂`. -/
noncomputable def sobOpenIncl (d : ℕ) (Ω : Set (Rd d)) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    SobolevOpen d s₂ Ω →L[ℂ] SobolevOpen d s₁ Ω :=
  (sobProj d s₁ Ω).comp ((freqIncl d h).comp (Submodule.subtypeL _))

lemma physMap_freqIncl (d : ℕ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) (u : SobolevRd d s₂) :
    physMap d hs₁ (freqIncl d h u) = physMap d (le_trans hs₁ h) u := by
  change (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (toL2Freq d hs₁ (freqIncl d h u)) =
    (Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (toL2Freq d (le_trans hs₁ h) u)
  rw [toL2Freq_freqIncl d hs₁ h u]

lemma sobOpenIncl_restrict (d : ℕ) (Ω : Set (Rd d)) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂)
    (u : SobolevOpen d s₂ Ω) :
    restrictToSet d Ω (physMap d hs₁ (sobOpenIncl d Ω h u : SobolevRd d s₁)) =
      restrictToSet d Ω (physMap d (le_trans hs₁ h) (u : SobolevRd d s₂)) := by
  rw [sobOpenIncl, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    restrictToSet_physMap_sobProj d hs₁ Ω, physMap_freqIncl d hs₁ h]
  rfl

lemma sobOpenIncl_injective (d : ℕ) (Ω : Set (Rd d)) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    Function.Injective (sobOpenIncl d Ω h) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hres := sobOpenIncl_restrict d Ω hs₁ h u
  rw [hu, Submodule.coe_zero, map_zero, map_zero] at hres
  have hmem : (u : SobolevRd d s₂) ∈ Submodule.span ℂ (vanishSet d s₂ Ω) :=
    (mem_span_vanishSet_iff d (le_trans hs₁ h) Ω (u : SobolevRd d s₂)).mpr hres.symm
  have h0 : ⟪(u : SobolevRd d s₂), (u : SobolevRd d s₂)⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp u.2 (u : SobolevRd d s₂) hmem
  exact Subtype.ext (inner_self_eq_zero.mp h0)

lemma sobOpenIncl_denseRange (d : ℕ) (Ω : Set (Rd d)) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
    DenseRange (sobOpenIncl d Ω h) := by
  have hs₂ : 0 ≤ s₂ := le_trans hs₁ h
  intro v
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ :=
    Metric.mem_closure_iff.mp (denseRange_freqIncl d h (v : SobolevRd d s₁)) ε hε
  set u : SobolevOpen d s₂ Ω := sobProj d s₂ Ω w
  refine ⟨sobOpenIncl d Ω h u, ⟨u, rfl⟩, ?_⟩
  have hproj_eq : sobOpenIncl d Ω h u = sobProj d s₁ Ω (freqIncl d h w) := by
    have hz : restrictToSet d Ω (physMap d hs₂ (w - (u : SobolevRd d s₂))) = 0 :=
      (mem_span_vanishSet_iff d hs₂ Ω _).mp (sub_sobProj_mem_span d hs₂ Ω w)
    have hfz : freqIncl d h (w - (u : SobolevRd d s₂)) ∈ Submodule.span ℂ (vanishSet d s₁ Ω) := by
      rw [mem_span_vanishSet_iff d hs₁ Ω, physMap_freqIncl d hs₁ h]
      exact hz
    have h0 := sobProj_eq_zero_of_mem_span d s₁ Ω hfz
    rw [map_sub, map_sub, sub_eq_zero] at h0
    exact h0.symm
  rw [hproj_eq, dist_comm, dist_eq_norm]
  rw [← sobProj_subtype d s₁ Ω v, ← map_sub]
  calc ‖sobProj d s₁ Ω (freqIncl d h w - (v : SobolevRd d s₁))‖
      ≤ ‖freqIncl d h w - (v : SobolevRd d s₁)‖ := norm_sobProj_le_one d s₁ Ω _
    _ = dist (freqIncl d h w) (v : SobolevRd d s₁) := (dist_eq_norm _ _).symm
    _ = dist (v : SobolevRd d s₁) (freqIncl d h w) := dist_comm _ _
    _ < ε := hw

lemma isCompactOperator_sobOpenIncl_of_bounded
    (d : ℕ) {Ω : Set (Rd d)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) :
    IsCompactOperator (sobOpenIncl d Ω hlt.le) := by
  have hs₂ : 0 ≤ s₂ := le_trans hs₁ hlt.le
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall (0 : Rd d)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hΩ_sub : Ω ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let b : ContDiffBump (0 : Rd d) := ⟨R, R + 1, hR_pos, by linarith⟩
  let χ_fn : Rd d → ℂ := fun x => (b x : ℂ)
  have hχ_supp : HasCompactSupport χ_fn := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ_fn := Complex.ofRealCLM.contDiff.comp b.contDiff
  let χ : 𝓢(Rd d, ℂ) := hχ_supp.toSchwartzMap hχ_smooth
  have hχ_one : ∀ x ∈ Ω, χ x = 1 := fun x hx => by
    change ((b x : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (hΩ_sub hx), Complex.ofReal_one]
  -- Factor sobOpenIncl = sobProj ∘ (freqIncl ∘ convOp (𝓕 χ)) ∘ subtypeL!
  have hfac : sobOpenIncl d Ω hlt.le =
      (sobProj d s₁ Ω).comp (((freqIncl d hlt.le).comp (convOp d (𝓕 χ) hs₂)).comp
        (Submodule.subtypeL _)) := by
    apply ContinuousLinearMap.ext
    intro u
    have hdiff : freqIncl d hlt.le (convOp d (𝓕 χ) hs₂ (u : SobolevRd d s₂)) -
        freqIncl d hlt.le (u : SobolevRd d s₂) ∈ Submodule.span ℂ (vanishSet d s₁ Ω) := by
      rw [mem_span_vanishSet_iff d hs₁ Ω, map_sub, map_sub, sub_eq_zero,
        physMap_freqIncl d hs₁ hlt.le, physMap_freqIncl d hs₁ hlt.le, physMap_convOp d χ hs₂]
      apply Lp.ext
      filter_upwards
        [coeFn_restrictToSet d Ω (mulSchwartzCLM d χ (physMap d hs₂ (u : SobolevRd d s₂))),
        ae_restrict_of_ae (coeFn_mulSchwartzCLM d χ (physMap d hs₂ (u : SobolevRd d s₂))),
        coeFn_restrictToSet d Ω (physMap d hs₂ (u : SobolevRd d s₂)),
        ae_restrict_mem hΩ_open.measurableSet] with x h1 h2 h3 hx
      rw [h1, h2, h3, hχ_one x hx, one_mul]
    have h0 := sobProj_eq_zero_of_mem_span d s₁ Ω hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  rw [hfac]
  change IsCompactOperator
    ((sobProj d s₁ Ω) ∘ (((freqIncl d hlt.le).comp (convOp d (𝓕 χ) hs₂)) ∘
      (Submodule.subtypeL _)))
  exact ((isCompactOperator_freqIncl_comp_convOp d (𝓕 χ) hs₁ hlt).comp_clm _).clm_comp _

lemma hasAlignedSobolevBases_of_bounded_open_lt
    (d : ℕ) {Ω : Set (Rd d)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) :
    HasAlignedSobolevBases d Ω s₁ s₂ := by
  have hs₂ : 0 ≤ s₂ := le_trans hs₁ hlt.le
  obtain ⟨ι, e₁, e₂, c, hc_pos, hJ⟩ :=
    exists_aligned_hilbertBasis_of_compact_inj_dense
      (sobOpenIncl d Ω hlt.le)
      (isCompactOperator_sobOpenIncl_of_bounded d hΩ_open hΩ_bdd hs₁ hlt)
      (sobOpenIncl_injective d Ω hs₁ hlt.le)
      (sobOpenIncl_denseRange d Ω hs₁ hlt.le)
  refine ⟨ι, e₁, e₂, c, hc_pos, fun i => ?_⟩
  set f₁ : Lp (α := Rd d) ℂ 2 volume := physMap d hs₁ (e₁ i : SobolevRd d s₁)
  set f₂ : Lp (α := Rd d) ℂ 2 volume := physMap d hs₂ (e₂ i : SobolevRd d s₂)
  refine ⟨f₁, f₂, (physMap_ae_eq_iff d hs₁ _ f₁).mpr rfl,
    (physMap_ae_eq_iff d hs₂ _ f₂).mpr rfl, ?_⟩
  have hres : restrictToSet d Ω f₂ = (c i : ℂ) • restrictToSet d Ω f₁ := by
    have h1 := sobOpenIncl_restrict d Ω hs₁ hlt.le (e₂ i)
    rw [hJ i] at h1
    change restrictToSet d Ω (physMap d hs₁ ((c i : ℂ) • (e₁ i : SobolevRd d s₁))) =
      restrictToSet d Ω f₂ at h1
    rw [map_smul, map_smul] at h1
    exact h1.symm
  filter_upwards [coeFn_restrictToSet d Ω f₂,
    Lp.coeFn_smul (c i : ℂ) (restrictToSet d Ω f₁),
    coeFn_restrictToSet d Ω f₁] with x h1 h2 h3
  rw [← h1, hres, h2]
  simp only [Pi.smul_apply, smul_eq_mul, h3]

/-- Part 1 of MO 319341: on any bounded open `Ω ⊆ ℝ^d` (`d ≥ 1`) and any `s₁, s₂ ≥ 0`,
`H^{s₁}(Ω)` and `H^{s₂}(Ω)` possess aligned rescaled orthonormal bases. -/
lemma hasAlignedSobolevBases_of_bounded_open
    (d : ℕ) (Ω : Set (Rd d)) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    HasAlignedSobolevBases d Ω s₁ s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact hasAlignedSobolevBases_of_bounded_open_lt d hΩ_open hΩ_bdd hs₁ hlt
  · obtain ⟨w, _, hw_ortho, hw_max⟩ := exists_maximal_orthonormal
      (𝕜 := ℂ) (s := (∅ : Set (SobolevOpen d s₁ Ω)))
      (by rw [orthonormal_iff_ite]; rintro ⟨_, h⟩; exact h.elim)
    let e : HilbertBasis w ℂ (SobolevOpen d s₁ Ω) := HilbertBasis.mkOfOrthogonalEqBot hw_ortho
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq,
        maximal_orthonormal_iff_orthogonalComplement_eq_bot hw_ortho] using hw_max)
    refine ⟨w, e, e, fun _ => 1, fun _ => zero_lt_one, fun i => ?_⟩
    set f : Lp (α := Rd d) ℂ 2 volume := physMap d hs₁ (e i : SobolevRd d s₁)
    refine ⟨f, f, (physMap_ae_eq_iff d hs₁ _ f).mpr rfl, (physMap_ae_eq_iff d hs₁ _ f).mpr rfl, ?_⟩
    filter_upwards with x
    simp
  · obtain ⟨ι, e₂, e₁, c, hc_pos, halign⟩ :=
      hasAlignedSobolevBases_of_bounded_open_lt d hΩ_open hΩ_bdd hs₂ hgt
    refine ⟨ι, e₁, e₂, fun i => (c i)⁻¹, fun i => inv_pos.mpr (hc_pos i), fun i => ?_⟩
    obtain ⟨f₂, f₁, hf₂, hf₁, hf21⟩ := halign i
    refine ⟨f₁, f₂, hf₁, hf₂, ?_⟩
    filter_upwards [hf21] with x hx
    rw [hx, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hc_pos i).ne',
      Complex.ofReal_one, one_mul]

/-- Complete proof of both parts of MO 319341. -/
theorem main_proof :
    (∀ (d : ℕ), 1 ≤ d → ∀ (Ω : Set (Rd d)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (s₁ s₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → HasAlignedSobolevBases d Ω s₁ s₂) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (s₁ s₂ : ℝ), 0 ≤ s₁ → 0 ≤ s₂ → s₁ ≠ s₂ →
      ¬ HasAlignedSobolevBases d Set.univ s₁ s₂) :=
  ⟨fun d _ Ω hopen hbdd s₁ s₂ hs₁ hs₂ =>
      hasAlignedSobolevBases_of_bounded_open d Ω hopen hbdd s₁ s₂ hs₁ hs₂,
   fun d hd s₁ s₂ hs₁ hs₂ hne =>
      not_hasAlignedSobolevBases_univ d hd s₁ s₂ hs₁ hs₂ hne⟩

end BoundedOpen

end MO319341Proof

theorem OMA.solution : type_of% @OMA.S_mo_319341.main :=
  MO319341Proof.main_proof
