import OMAStatements.S_mo_111827

open OMA.S_mo_111827 MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators RealInnerProductSpace NNReal ENNReal

namespace OMA_mo_111827

/-! ### Part 1: Weyl inequality for singular values -/

private lemma norm_sq_eq_sum_eigenvectorBasis {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) {n : ℕ} (hn : Module.finrank ℝ E = n) (x : E) :
    ‖T x‖ ^ 2 = ∑ k : Fin n,
      (T.singularValues k) ^ 2 *
        (⟪T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn k, x⟫) ^ 2 := by
  set hsym := T.isSymmetric_adjoint_comp_self
  set b := hsym.eigenvectorBasis hn
  have h1 : ‖T x‖ ^ 2 = ⟪x, (LinearMap.adjoint T ∘ₗ T) x⟫ := by
    rw [← real_inner_self_eq_norm_sq, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rw [h1]
  have hx : x = ∑ k : Fin n, ⟪b k, x⟫ • b k := (b.sum_repr' x).symm
  conv_lhs => rw [hx]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum]
  have horth : ∀ i j : Fin n, ⟪b i, b j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hterm : ∀ j : Fin n,
      ⟪⟪b k, x⟫ • b k, (LinearMap.adjoint T ∘ₗ T) (⟪b j, x⟫ • b j)⟫ =
        if j = k then (T.singularValues k) ^ 2 * (⟪b k, x⟫) ^ 2 else 0 := by
    intro j
    rw [map_smul, hsym.apply_eigenvectorBasis hn j, smul_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, RCLike.ofReal_real_eq_id, id_eq]
    change ⟪b k, x⟫ * (⟪b j, x⟫ * hsym.eigenvalues hn j * ⟪b k, b j⟫) = _
    rw [horth k j]
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true]
      rw [T.sq_singularValues_fin hn j]
      ring
    · have hkj : k ≠ j := fun h => hjk h.symm
      simp [hjk, hkj]
  simp_rw [hterm]
  simp

private lemma singularValues_le_add_opNorm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (S T : E →ₗ[ℝ] F) (i : ℕ) :
    S.singularValues i ≤ T.singularValues i + ‖(S - T).toContinuousLinearMap‖ := by
  by_cases hi : Module.finrank ℝ E ≤ i
  · rw [S.singularValues_of_finrank_le hi]
    exact add_nonneg (T.singularValues_nonneg i) (norm_nonneg _)
  push Not at hi
  set n := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  set bS := S.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  set bT := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  set I1 : Finset (Fin n) := Finset.univ.filter fun k : Fin n => k.val ≤ i
  set I2 : Finset (Fin n) := Finset.univ.filter fun k : Fin n => i ≤ k.val
  set W1 : Submodule ℝ E := Submodule.span ℝ (bS '' (I1 : Set (Fin n)))
  set W2 : Submodule ℝ E := Submodule.span ℝ (bT '' (I2 : Set (Fin n)))
  have hcard1 : I1.card = i + 1 := by
    have hbij : I1 = (Finset.range (i + 1)).attach.image
        (fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩) := by
      ext ⟨k, hk⟩
      simp only [I1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hki
        exact ⟨k, by omega, rfl⟩
      · rintro ⟨m, hm, hmk⟩
        have := congrArg Fin.val hmk
        dsimp at this
        omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  have hcard2 : I2.card = n - i := by
    have hbij : I2 = (Finset.Ico i n).attach.image
        (fun k => ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩) := by
      ext ⟨k, hk⟩
      simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
      constructor
      · intro hik
        exact ⟨k, ⟨hik, hk⟩, rfl⟩
      · rintro ⟨m, hm, hmk⟩
        have := congrArg Fin.val hmk
        dsimp at this
        omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  have hdim1 : Module.finrank ℝ W1 = I1.card := by
    have hW1 : W1 = Submodule.span ℝ (Set.range (bS.toBasis ∘ (Subtype.val : I1 → Fin n))) := by
      simp [W1, Set.image_eq_range, Function.comp_def]
    rw [hW1, finrank_span_eq_card (bS.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective)]
    simp
  have hdim2 : Module.finrank ℝ W2 = I2.card := by
    have hW2 : W2 = Submodule.span ℝ (Set.range (bT.toBasis ∘ (Subtype.val : I2 → Fin n))) := by
      simp [W2, Set.image_eq_range, Function.comp_def]
    rw [hW2, finrank_span_eq_card (bT.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective)]
    simp
  have hinf_pos : 0 < Module.finrank ℝ (W1 ⊓ W2 : Submodule ℝ E) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W1 W2
    have hle : Module.finrank ℝ (W1 ⊔ W2 : Submodule ℝ E) ≤ n := Submodule.finrank_le _
    omega
  have hne_bot : (W1 ⊓ W2 : Submodule ℝ E) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  set x : E := (‖v‖)⁻¹ • v
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hx1 : x ∈ W1 := Submodule.smul_mem W1 _ hv_mem.1
  have hx2 : x ∈ W2 := Submodule.smul_mem W2 _ hv_mem.2
  have hS_lower : S.singularValues i ≤ ‖S x‖ := by
    have hsq : (S.singularValues i) ^ 2 ≤ ‖S x‖ ^ 2 := by
      rw [norm_sq_eq_sum_eigenvectorBasis S hn x]
      have horthS := orthonormal_iff_ite.mp bS.orthonormal
      have hzero : ∀ k : Fin n, ¬ k.val ≤ i → ⟪bS k, x⟫ = 0 := by
        intro k hk
        have hmem : ∀ y ∈ W1, ⟪bS k, y⟫ = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
            rw [inner_add_right, ha, hb, add_zero])
            (fun r a _ ha => by rw [inner_smul_right, ha, mul_zero]) hy
          rintro z ⟨j, hj, rfl⟩
          have hj_le : j.val ≤ i := (Finset.mem_filter.mp hj).2
          have hkj : k ≠ j := fun h => hk (h ▸ hj_le)
          simp [horthS, hkj]
        exact hmem x hx1
      have hge : ∑ k : Fin n, (S.singularValues i) ^ 2 * (⟪bS k, x⟫) ^ 2 ≤
          ∑ k : Fin n, (S.singularValues k) ^ 2 * (⟪bS k, x⟫) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : k.val ≤ i
        · gcongr
          exact S.singularValues_nonneg i
          exact S.singularValues_antitone hk
        · rw [hzero k hk]
          simp
      calc (S.singularValues i) ^ 2
          = (S.singularValues i) ^ 2 * ‖x‖ ^ 2 := by rw [hx_norm]; ring
        _ = (S.singularValues i) ^ 2 * ∑ k : Fin n, (⟪bS k, x⟫) ^ 2 := by
            congr 1
            have := bS.sum_sq_norm_inner_right x
            simpa [Real.norm_eq_abs, sq_abs] using this.symm
        _ = ∑ k : Fin n, (S.singularValues i) ^ 2 * (⟪bS k, x⟫) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ _ := hge
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hT_upper : ‖T x‖ ≤ T.singularValues i := by
    have hsq : ‖T x‖ ^ 2 ≤ (T.singularValues i) ^ 2 := by
      rw [norm_sq_eq_sum_eigenvectorBasis T hn x]
      have horthT := orthonormal_iff_ite.mp bT.orthonormal
      have hzero : ∀ k : Fin n, ¬ i ≤ k.val → ⟪bT k, x⟫ = 0 := by
        intro k hk
        have hmem : ∀ y ∈ W2, ⟪bT k, y⟫ = 0 := by
          intro y hy
          refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
            rw [inner_add_right, ha, hb, add_zero])
            (fun r a _ ha => by rw [inner_smul_right, ha, mul_zero]) hy
          rintro z ⟨j, hj, rfl⟩
          have hj_ge : i ≤ j.val := (Finset.mem_filter.mp hj).2
          have hkj : k ≠ j := fun h => hk (h ▸ hj_ge)
          simp [horthT, hkj]
        exact hmem x hx2
      have hle : ∑ k : Fin n, (T.singularValues k) ^ 2 * (⟪bT k, x⟫) ^ 2 ≤
          ∑ k : Fin n, (T.singularValues i) ^ 2 * (⟪bT k, x⟫) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : i ≤ k.val
        · gcongr
          exact T.singularValues_nonneg k
          exact T.singularValues_antitone hk
        · rw [hzero k hk]
          simp
      calc _ ≤ ∑ k : Fin n, (T.singularValues i) ^ 2 * (⟪bT k, x⟫) ^ 2 := hle
        _ = (T.singularValues i) ^ 2 * ∑ k : Fin n, (⟪bT k, x⟫) ^ 2 := by
            rw [Finset.mul_sum]
        _ = (T.singularValues i) ^ 2 * ‖x‖ ^ 2 := by
            congr 1
            have := bT.sum_sq_norm_inner_right x
            simpa [Real.norm_eq_abs, sq_abs] using this
        _ = (T.singularValues i) ^ 2 := by rw [hx_norm]; ring
    exact le_of_sq_le_sq hsq (T.singularValues_nonneg i)
  calc S.singularValues i
      ≤ ‖S x‖ := hS_lower
    _ = ‖T x + (S - T) x‖ := by simp
    _ ≤ ‖T x‖ + ‖(S - T) x‖ := norm_add_le _ _
    _ ≤ T.singularValues i + ‖(S - T).toContinuousLinearMap‖ * ‖x‖ := by
        gcongr
        exact (S - T).toContinuousLinearMap.le_opNorm x
    _ = T.singularValues i + ‖(S - T).toContinuousLinearMap‖ := by rw [hx_norm, mul_one]

private lemma abs_sv_sub_le_opNorm {m n : ℕ}
    (U E : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    |sv (U + E) i - sv U i| ≤ ‖(Matrix.toEuclideanLin E).toContinuousLinearMap‖ := by
  rw [abs_sub_le_iff]
  have hlin : Matrix.toEuclideanLin (U + E) - Matrix.toEuclideanLin U =
      Matrix.toEuclideanLin E := by
    rw [map_add, add_sub_cancel_left]
  have hlin2 : Matrix.toEuclideanLin U - Matrix.toEuclideanLin (U + E) =
      -(Matrix.toEuclideanLin E) := by
    rw [map_add, sub_add_cancel_left]
  constructor
  · have h := singularValues_le_add_opNorm
      (Matrix.toEuclideanLin (U + E)) (Matrix.toEuclideanLin U) i
    rw [hlin] at h
    unfold sv
    linarith
  · have h := singularValues_le_add_opNorm
      (Matrix.toEuclideanLin U) (Matrix.toEuclideanLin (U + E)) i
    rw [hlin2] at h
    have hneg : ‖(-(Matrix.toEuclideanLin E)).toContinuousLinearMap‖ =
        ‖(Matrix.toEuclideanLin E).toContinuousLinearMap‖ := by
      have : (-(Matrix.toEuclideanLin E)).toContinuousLinearMap =
          -(Matrix.toEuclideanLin E).toContinuousLinearMap := by
        ext x; simp
      rw [this, norm_neg]
    rw [hneg] at h
    unfold sv
    linarith

/-! ### Part 2: 1D Gaussian Integration by Parts (Stein Lemma) -/

private lemma hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have heq : gaussianPDFReal 0 1 = fun t : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    ext t
    simp [gaussianPDFReal_def]
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-(2 * x) / 2) x :=
      (h1.neg).div_const 2
    have hval : -(2 * x) / 2 = -x := by ring
    rwa [hval] at h2
  have h3 := (hd.exp).const_mul (√(2 * Real.pi))⁻¹
  have hval : (√(2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2) / 2) * -x) =
      -x * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) := by ring
  rwa [hval] at h3

private lemma tendsto_mul_gaussianPDFReal_atTop (C D : ℝ) :
    Tendsto (fun x : ℝ => (C + D * |x|) * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hhalf : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      hsq.atTop_div_const (by norm_num)
    exact (tendsto_neg_atTop_atBot.comp hhalf).congr fun x => by simp [neg_div]
  have h2 : Tendsto (fun x : ℝ => x * Real.exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
    have hbound : ∀ᶠ x : ℝ in atTop, ‖x * Real.exp (-(x ^ 2) / 2)‖ ≤ Real.exp (-x / 2) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by linarith)]
      have hexp : x ≤ Real.exp (x / 2) := by
        have h := Real.add_one_le_exp (x / 4)
        have hsq : (x / 4 + 1) ^ 2 ≤ (Real.exp (x / 4)) ^ 2 := by nlinarith
        have heq2 : (Real.exp (x / 4)) ^ 2 = Real.exp (x / 2) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        nlinarith
      calc x * Real.exp (-(x ^ 2) / 2)
          ≤ Real.exp (x / 2) * Real.exp (-(x ^ 2) / 2) := by gcongr
        _ = Real.exp (x / 2 + -(x ^ 2) / 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-x / 2) := by
            apply Real.exp_le_exp.mpr
            nlinarith
    have hlim : Tendsto (fun x : ℝ => Real.exp (-x / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      exact (tendsto_neg_atTop_atBot.comp hhalf).congr fun x => by simp [neg_div]
    exact squeeze_zero_norm' hbound hlim
  have h3 : Tendsto (fun x : ℝ => (√(2 * Real.pi))⁻¹ *
      (C * Real.exp (-(x ^ 2) / 2) + D * (x * Real.exp (-(x ^ 2) / 2)))) atTop (𝓝 0) := by
    have := ((h1.const_mul C).add (h2.const_mul D)).const_mul (√(2 * Real.pi))⁻¹
    simpa using this
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, abs_of_nonneg hx]
  ring

private lemma integrable_mul_gaussianPDFReal_iff {f : ℝ → ℝ} :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) volume ↔
      Integrable f (gaussianReal 0 1) := by
  let g : ℝ → ℝ≥0 := fun x => ⟨gaussianPDFReal 0 1 x, gaussianPDFReal_nonneg 0 1 x⟩
  have hg_meas : Measurable g := (measurable_gaussianPDFReal 0 1).subtype_mk
  have hg_eq : gaussianReal 0 1 = volume.withDensity (fun x => (g x : ℝ≥0∞)) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
    congr 1
    ext x
    simp only [g, gaussianPDF_def]
    exact ENNReal.ofReal_eq_coe_nnreal (gaussianPDFReal_nonneg 0 1 x)
  rw [hg_eq]
  have h := integrable_withDensity_iff_integrable_coe_smul (μ := volume) hg_meas (g := f)
  have hsmul : (fun x => (g x : ℝ) • f x) = fun x => gaussianPDFReal 0 1 x * f x := by
    ext x
    rw [smul_eq_mul]
    rfl
  rw [hsmul] at h
  exact h.symm

private lemma gaussian_stein_1d {f f' : ℝ → ℝ} {M : ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hcont' : Continuous f')
    (hbound : ∀ x, |f' x| ≤ M) :
    ∫ x, x * f x ∂(gaussianReal 0 1) = ∫ x, f' x ∂(gaussianReal 0 1) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hbound 0)
  have hf_lip : ∀ x : ℝ, |f x| ≤ |f 0| + M * |x| := by
    intro x
    have hsub : ‖f x - f 0‖ ≤ M * ‖x - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun y _ => (hderiv y).hasDerivWithinAt)
        (fun y _ => by simpa [Real.norm_eq_abs] using hbound y)
        convex_univ (Set.mem_univ 0) (Set.mem_univ x)
    simp only [Real.norm_eq_abs, sub_zero] at hsub
    have htri := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have h_id_int : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have h_sq_int : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hxf_int : Integrable (fun x : ℝ => x * f x) (gaussianReal 0 1) := by
    have hdom : Integrable (fun x : ℝ => |f 0| * |x| + M * x ^ 2) (gaussianReal 0 1) :=
      (h_id_int.norm.const_mul |f 0|).add (h_sq_int.const_mul M)
    refine hdom.mono' (continuous_id.mul hf_cont).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |x| * |f x| ≤ |x| * (|f 0| + M * |x|) := by gcongr; exact hf_lip x
      _ = |f 0| * |x| + M * x ^ 2 := by rw [mul_add, mul_comm |x| |f 0|, ← mul_assoc,
          mul_comm |x| M, mul_assoc, ← sq, sq_abs]
  have hf'_int : Integrable f' (gaussianReal 0 1) :=
    (integrable_const M).mono' hcont'.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hbound x)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have h1 : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * (x * f x)) volume :=
    integrable_mul_gaussianPDFReal_iff.mpr hxf_int
  have h2 : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * f' x) volume :=
    integrable_mul_gaussianPDFReal_iff.mpr hf'_int
  have hdiff_int : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * f' x -
      gaussianPDFReal 0 1 x * (x * f x)) volume := h2.sub h1
  have hzero : ∫ x : ℝ, (gaussianPDFReal 0 1 x * f' x -
      gaussianPDFReal 0 1 x * (x * f x)) = 0 := by
    have htend1 : Tendsto (fun R : ℝ => ∫ x in (-R)..R,
        (gaussianPDFReal 0 1 x * f' x - gaussianPDFReal 0 1 x * (x * f x))) atTop
        (𝓝 (∫ x : ℝ, (gaussianPDFReal 0 1 x * f' x -
          gaussianPDFReal 0 1 x * (x * f x)))) :=
      intervalIntegral_tendsto_integral hdiff_int tendsto_neg_atTop_atBot tendsto_id
    have heq_int : ∀ R : ℝ, ∫ x in (-R)..R,
        (gaussianPDFReal 0 1 x * f' x - gaussianPDFReal 0 1 x * (x * f x)) =
        f R * gaussianPDFReal 0 1 R - f (-R) * gaussianPDFReal 0 1 (-R) := by
      intro R
      have hfg : ∀ x : ℝ, HasDerivAt (fun t => f t * gaussianPDFReal 0 1 t)
          (gaussianPDFReal 0 1 x * f' x - gaussianPDFReal 0 1 x * (x * f x)) x := by
        intro x
        have hm := (hderiv x).mul (hasDerivAt_gaussianPDFReal_std x)
        have hval : f' x * gaussianPDFReal 0 1 x + f x * (-x * gaussianPDFReal 0 1 x) =
            gaussianPDFReal 0 1 x * f' x - gaussianPDFReal 0 1 x * (x * f x) := by ring
        rwa [hval] at hm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hfg x) ?_
      have hpc : Continuous (gaussianPDFReal 0 1) := by
        have : gaussianPDFReal 0 1 = fun t : ℝ =>
            (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
          ext t; simp [gaussianPDFReal_def]
        rw [this]; fun_prop
      exact ((hpc.mul hcont').sub (hpc.mul (continuous_id.mul hf_cont))).intervalIntegrable (-R) R
    have hpos_lim : Tendsto (fun R : ℝ => f R * gaussianPDFReal 0 1 R) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun R => ?_) (tendsto_mul_gaussianPDFReal_atTop |f 0| M)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (hf_lip R) (gaussianPDFReal_nonneg _ _ _)
    have hneg_lim : Tendsto (fun R : ℝ => f (-R) * gaussianPDFReal 0 1 (-R)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun R => ?_) (tendsto_mul_gaussianPDFReal_atTop |f 0| M)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      have heven : gaussianPDFReal 0 1 (-R) = gaussianPDFReal 0 1 R := by
        simp [gaussianPDFReal_def]
      rw [heven]
      have hlip' := hf_lip (-R)
      rw [abs_neg] at hlip'
      exact mul_le_mul_of_nonneg_right hlip' (gaussianPDFReal_nonneg _ _ _)
    have htend2 : Tendsto (fun R : ℝ => ∫ x in (-R)..R,
        (gaussianPDFReal 0 1 x * f' x - gaussianPDFReal 0 1 x * (x * f x))) atTop (𝓝 0) := by
      simp_rw [heq_int]
      simpa using hpos_lim.sub hneg_lim
    exact tendsto_nhds_unique htend1 htend2
  rw [integral_sub h2 h1] at hzero
  linarith

/-! ### Part 3: Multivariate Gaussian Integration by Parts on Measure.pi -/

private noncomputable def stdGaussPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

private lemma isProbabilityMeasure_stdGaussPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGaussPi ι) := by
  unfold stdGaussPi
  infer_instance

private lemma integrable_coord_stdGaussPi {ι : Type*} [Fintype ι] (k : ι) :
    Integrable (fun x : ι → ℝ => x k) (stdGaussPi ι) := by
  have hmp : MeasurePreserving (fun x : ι → ℝ => x k) (stdGaussPi ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 1) k
  have h1 : Integrable id (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  exact hmp.integrable_comp_of_integrable h1

private lemma integrable_sq_coord_stdGaussPi {ι : Type*} [Fintype ι] (k : ι) :
    Integrable (fun x : ι → ℝ => (x k) ^ 2) (stdGaussPi ι) := by
  have hmp : MeasurePreserving (fun x : ι → ℝ => x k) (stdGaussPi ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 1) k
  have h2 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  exact hmp.integrable_comp_of_integrable h2

private lemma integral_sq_coord_stdGaussPi {ι : Type*} [Fintype ι] (k : ι) :
    ∫ x : ι → ℝ, (x k) ^ 2 ∂(stdGaussPi ι) = 1 := by
  have hmp : MeasurePreserving (fun x : ι → ℝ => x k) (stdGaussPi ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 1) k
  have h1 : ∫ x : ι → ℝ, (x k) ^ 2 ∂(stdGaussPi ι) = ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
  rw [h1]
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at hv
  simpa [integral_id_gaussianReal] using hv

private lemma gaussian_stein_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι)
    {Φ Φ' : (ι → ℝ) → ℝ} {B M : ℝ}
    (hcont : Continuous Φ) (hcont' : Continuous Φ')
    (hB : ∀ x, |Φ x| ≤ B) (hM : ∀ x, |Φ' x| ≤ M)
    (hderiv : ∀ x, HasDerivAt (fun t => Φ (Function.update x k t)) (Φ' x) (x k)) :
    ∫ x, x k * Φ x ∂(stdGaussPi ι) = ∫ x, Φ' x ∂(stdGaussPi ι) := by
  letI : IsProbabilityMeasure (stdGaussPi ι) := isProbabilityMeasure_stdGaussPi ι
  let e1 : (ι → ℝ) ≃ᵐ ({j : ι // j = k} → ℝ) × ({j : ι // j ≠ k} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = k)
  have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) (fun j => j = k)
  let μ_rest : Measure ({j : ι // j ≠ k} → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  letI : IsProbabilityMeasure μ_rest := by unfold μ_rest; infer_instance
  let e2 : ({j : ι // j = k} → ℝ) ≃ᵐ ℝ :=
    { toFun := fun f => f ⟨k, rfl⟩
      invFun := fun t _ => t
      left_inv := fun f => by ext ⟨j, hj⟩; subst hj; rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_apply _
      measurable_invFun := measurable_pi_lambda _ fun _ => measurable_id }
  have hmp2 : MeasurePreserving e2
      (Measure.pi fun _ : {j : ι // j = k} => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : {j : ι // j = k} => gaussianReal 0 1) ⟨k, rfl⟩
  have hpi_eq : (@Measure.pi {j : ι // j = k} (fun _ => ℝ) (Subtype.fintype fun j => j = k) _
      fun _ => gaussianReal 0 1) =
    (@Measure.pi {j : ι // j = k} (fun _ => ℝ) (Fintype.subtypeEq k) _
      fun _ => gaussianReal 0 1) := by
    congr 1
    exact Subsingleton.elim _ _
  rw [hpi_eq] at hmp1
  let E : (ι → ℝ) ≃ᵐ ℝ × ({j : ι // j ≠ k} → ℝ) :=
    e1.trans (e2.prodCongr (MeasurableEquiv.refl _))
  have hmpE : MeasurePreserving E (stdGaussPi ι) ((gaussianReal 0 1).prod μ_rest) :=
    (hmp2.prod (MeasurePreserving.id μ_rest)).comp hmp1
  have hsymm_apply : ∀ (t : ℝ) (y : {j : ι // j ≠ k} → ℝ) (j : ι),
      (E.symm (t, y)) j = if h : j = k then t else y ⟨j, h⟩ := by
    intro t y j
    change (e1.symm (e2.symm t, y)) j = _
    by_cases hjk : j = k
    · simp [e1, e2, MeasurableEquiv.piEquivPiSubtypeProd, hjk]
    · simp [e1, e2, MeasurableEquiv.piEquivPiSubtypeProd, hjk]
  have hsymm_k : ∀ (t : ℝ) (y : {j : ι // j ≠ k} → ℝ), (E.symm (t, y)) k = t := by
    intro t y; simp [hsymm_apply]
  have hsymm_upd : ∀ (t s : ℝ) (y : {j : ι // j ≠ k} → ℝ),
      Function.update (E.symm (t, y)) k s = E.symm (s, y) := by
    intro t s y
    ext j
    by_cases hjk : j = k
    · subst hjk; simp [hsymm_k]
    · simp [Function.update_of_ne hjk, hsymm_apply, hjk]
  have h_lhs_int : Integrable (fun x : ι → ℝ => x k * Φ x) (stdGaussPi ι) := by
    have hdom : Integrable (fun x : ι → ℝ => B * |x k|) (stdGaussPi ι) :=
      (integrable_coord_stdGaussPi k).norm.const_mul B
    refine hdom.mono' ((continuous_apply k).mul hcont).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
  have h_rhs_int : Integrable Φ' (stdGaussPi ι) :=
    (integrable_const M).mono' hcont'.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hM x)
  have h_lhs_eq : ∫ x, x k * Φ x ∂(stdGaussPi ι) =
      ∫ p : ℝ × ({j : ι // j ≠ k} → ℝ), p.1 * Φ (E.symm p) ∂((gaussianReal 0 1).prod μ_rest) := by
    have h := hmpE.symm.integral_comp' (g := fun x : ι → ℝ => x k * Φ x)
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun ⟨t, y⟩ => ?_)
    simp [hsymm_k]
  have h_rhs_eq : ∫ x, Φ' x ∂(stdGaussPi ι) =
      ∫ p : ℝ × ({j : ι // j ≠ k} → ℝ), Φ' (E.symm p) ∂((gaussianReal 0 1).prod μ_rest) :=
    (hmpE.symm.integral_comp' (g := Φ')).symm
  have h_lhs_prod_int : Integrable (fun p : ℝ × ({j : ι // j ≠ k} → ℝ) => p.1 * Φ (E.symm p))
      ((gaussianReal 0 1).prod μ_rest) := by
    have h := hmpE.symm.integrable_comp_of_integrable h_lhs_int
    refine h.congr (ae_of_all _ fun ⟨t, y⟩ => ?_)
    simp [hsymm_k]
  have h_rhs_prod_int : Integrable (fun p : ℝ × ({j : ι // j ≠ k} → ℝ) => Φ' (E.symm p))
      ((gaussianReal 0 1).prod μ_rest) :=
    hmpE.symm.integrable_comp_of_integrable h_rhs_int
  rw [h_lhs_eq, h_rhs_eq, integral_prod_symm _ h_lhs_prod_int, integral_prod_symm _ h_rhs_prod_int]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hcont_symm : Continuous (fun t : ℝ => E.symm (t, y)) := by
    refine continuous_pi fun j => ?_
    simp_rw [hsymm_apply]
    by_cases hjk : j = k
    · simp only [hjk, dite_true]; exact continuous_id'
    · simp only [hjk, dite_false]; exact continuous_const
  refine gaussian_stein_1d (M := M)
    (f := fun t => Φ (E.symm (t, y)))
    (f' := fun t => Φ' (E.symm (t, y))) ?_ (hcont'.comp hcont_symm) (fun t => hM _)
  intro t
  have hd := hderiv (E.symm (t, y))
  rw [hsymm_k t y] at hd
  have hfun : (fun s => Φ (Function.update (E.symm (t, y)) k s)) = fun s => Φ (E.symm (s, y)) := by
    ext s; rw [hsymm_upd]
  rwa [hfun] at hd

/-! ### Part 4: Sudakov-Fernique / Gordon Interpolation on a Finite Set -/

private noncomputable def lse {N : ℕ} (β : ℝ) (z : Fin (N + 1) → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ p : Fin (N + 1), Real.exp (β * z p))

private noncomputable def softmax {N : ℕ} (β : ℝ) (z : Fin (N + 1) → ℝ) (p : Fin (N + 1)) : ℝ :=
  Real.exp (β * z p) / ∑ q : Fin (N + 1), Real.exp (β * z q)

private lemma sum_exp_pos {N : ℕ} (β : ℝ) (z : Fin (N + 1) → ℝ) :
    0 < ∑ q : Fin (N + 1), Real.exp (β * z q) :=
  Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty

private lemma softmax_nonneg {N : ℕ} (β : ℝ) (z : Fin (N + 1) → ℝ) (p : Fin (N + 1)) :
    0 ≤ softmax β z p :=
  div_nonneg (Real.exp_pos _).le (sum_exp_pos β z).le

private lemma softmax_le_one {N : ℕ} (β : ℝ) (z : Fin (N + 1) → ℝ) (p : Fin (N + 1)) :
    softmax β z p ≤ 1 := by
  unfold softmax
  rw [div_le_one (sum_exp_pos β z)]
  exact Finset.single_le_sum (f := fun q => Real.exp (β * z q))
    (fun q _ => (Real.exp_pos _).le) (Finset.mem_univ p)

private lemma sum_softmax_eq_one {N : ℕ} (β : ℝ) (z : Fin (N + 1) → ℝ) :
    ∑ p : Fin (N + 1), softmax β z p = 1 := by
  unfold softmax
  rw [← Finset.sum_div, div_self (sum_exp_pos β z).ne']

private lemma sup_le_lse {N : ℕ} {β : ℝ} (hβ : 0 < β) (z : Fin (N + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty z ≤ lse β z := by
  refine Finset.sup'_le _ _ fun p _ => ?_
  unfold lse
  have h1 : Real.exp (β * z p) ≤ ∑ q : Fin (N + 1), Real.exp (β * z q) :=
    Finset.single_le_sum (f := fun q => Real.exp (β * z q))
      (fun q _ => (Real.exp_pos _).le) (Finset.mem_univ p)
  have h2 : β * z p ≤ Real.log (∑ q : Fin (N + 1), Real.exp (β * z q)) := by
    rw [← Real.log_exp (β * z p)]
    exact Real.log_le_log (Real.exp_pos _) h1
  calc z p = β⁻¹ * (β * z p) := by field_simp [hβ.ne']
    _ ≤ β⁻¹ * Real.log (∑ q : Fin (N + 1), Real.exp (β * z q)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hβ.le)

private lemma lse_le_sup_add {N : ℕ} {β : ℝ} (hβ : 0 < β) (z : Fin (N + 1) → ℝ) :
    lse β z ≤ Finset.univ.sup' Finset.univ_nonempty z + β⁻¹ * Real.log (N + 1 : ℝ) := by
  set M := Finset.univ.sup' Finset.univ_nonempty z
  have hsum : ∑ q : Fin (N + 1), Real.exp (β * z q) ≤
      (N + 1 : ℝ) * Real.exp (β * M) := by
    calc ∑ q : Fin (N + 1), Real.exp (β * z q)
        ≤ ∑ _q : Fin (N + 1), Real.exp (β * M) := by
          refine Finset.sum_le_sum fun q _ => Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_left (Finset.le_sup' z (Finset.mem_univ q)) hβ.le
      _ = (N + 1 : ℝ) * Real.exp (β * M) := by simp
  have hlog : Real.log (∑ q : Fin (N + 1), Real.exp (β * z q)) ≤
      Real.log (N + 1 : ℝ) + β * M := by
    calc Real.log (∑ q : Fin (N + 1), Real.exp (β * z q))
        ≤ Real.log ((N + 1 : ℝ) * Real.exp (β * M)) :=
          Real.log_le_log (sum_exp_pos β z) hsum
      _ = Real.log (N + 1 : ℝ) + Real.log (Real.exp (β * M)) :=
          Real.log_mul (by positivity) (Real.exp_pos _).ne'
      _ = Real.log (N + 1 : ℝ) + β * M := by rw [Real.log_exp]
  unfold lse
  calc β⁻¹ * Real.log (∑ q : Fin (N + 1), Real.exp (β * z q))
      ≤ β⁻¹ * (Real.log (N + 1 : ℝ) + β * M) := by gcongr
    _ = M + β⁻¹ * Real.log (N + 1 : ℝ) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm]

private lemma hasDerivAt_lse_comp {N : ℕ} {β : ℝ} (hβ : 0 < β)
    {γ γ' : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hγ : ∀ p, HasDerivAt (fun s => γ s p) (γ' t p) t) :
    HasDerivAt (fun s => lse β (γ s)) (∑ p, softmax β (γ t) p * γ' t p) t := by
  have hexp : ∀ p, HasDerivAt (fun s => Real.exp (β * γ s p))
      (Real.exp (β * γ t p) * (β * γ' t p)) t := fun p =>
    ((hγ p).const_mul β).exp
  have hsum : HasDerivAt (fun s => ∑ p, Real.exp (β * γ s p))
      (∑ p, Real.exp (β * γ t p) * (β * γ' t p)) t :=
    HasDerivAt.fun_sum fun p _ => hexp p
  have hlog := hsum.log (sum_exp_pos β (γ t)).ne'
  have hlse := hlog.const_mul β⁻¹
  have hval : β⁻¹ * ((∑ p, Real.exp (β * γ t p) * (β * γ' t p)) /
      ∑ p, Real.exp (β * γ t p)) = ∑ p, softmax β (γ t) p * γ' t p := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold softmax
    field_simp [hβ.ne', (sum_exp_pos β (γ t)).ne']
  rwa [hval] at hlse

private lemma hasDerivAt_softmax_comp {N : ℕ} {β : ℝ}
    {γ γ' : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (p : Fin (N + 1))
    (hγ : ∀ q, HasDerivAt (fun s => γ s q) (γ' t q) t) :
    HasDerivAt (fun s => softmax β (γ s) p)
      (β * (softmax β (γ t) p * γ' t p -
        softmax β (γ t) p * ∑ q, softmax β (γ t) q * γ' t q)) t := by
  have hexp : ∀ q, HasDerivAt (fun s => Real.exp (β * γ s q))
      (Real.exp (β * γ t q) * (β * γ' t q)) t := fun q =>
    ((hγ q).const_mul β).exp
  have hsum : HasDerivAt (fun s => ∑ q, Real.exp (β * γ s q))
      (∑ q, Real.exp (β * γ t q) * (β * γ' t q)) t :=
    HasDerivAt.fun_sum fun q _ => hexp q
  have hdiv := (hexp p).div hsum (sum_exp_pos β (γ t)).ne'
  set S := ∑ q, Real.exp (β * γ t q) with hS_def
  have hS : S ≠ 0 := (sum_exp_pos β (γ t)).ne'
  have hrewrite : ∑ q, Real.exp (β * γ t q) * (β * γ' t q) =
      β * S * ∑ q, softmax β (γ t) q * γ' t q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold softmax
    rw [← hS_def]
    field_simp [hS]
  have hval : (Real.exp (β * γ t p) * (β * γ' t p) * S -
      Real.exp (β * γ t p) * ∑ q, Real.exp (β * γ t q) * (β * γ' t q)) / S ^ 2 =
      β * (softmax β (γ t) p * γ' t p -
        softmax β (γ t) p * ∑ q, softmax β (γ t) q * γ' t q) := by
    rw [hrewrite]
    unfold softmax
    rw [← hS_def]
    field_simp [hS]
  exact hval ▸ hdiv

private lemma sudakov_fernique_finite {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (A B : Fin (N + 1) → ι → ℝ)
    (hdisj : ∀ p q k, A p k * B q k = 0)
    (hinc : ∀ p q, ∑ k, (A p k - A q k) ^ 2 ≤ ∑ k, (B p k - B q k) ^ 2) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun p => ∑ k, A p k * x k) ∂(stdGaussPi ι) ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun p => ∑ k, B p k * x k) ∂(stdGaussPi ι) := by
  letI : IsProbabilityMeasure (stdGaussPi ι) := isProbabilityMeasure_stdGaussPi ι
  let X : Fin (N + 1) → (ι → ℝ) → ℝ := fun p x => ∑ k, A p k * x k
  let Y : Fin (N + 1) → (ι → ℝ) → ℝ := fun p x => ∑ k, B p k * x k
  let Z : ℝ → Fin (N + 1) → (ι → ℝ) → ℝ := fun t p x => √t * X p x + √(1 - t) * Y p x
  have hMA : ∃ CA : ℝ, 0 ≤ CA ∧ ∀ p k, |A p k| ≤ CA := by
    refine ⟨∑ p, ∑ k, |A p k|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p k => ?_⟩
    have h1 : |A p k| ≤ ∑ j : ι, |A p j| :=
      Finset.single_le_sum (f := fun j => |A p j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ j : ι, |A p j| ≤ ∑ q : Fin (N + 1), ∑ j : ι, |A q j| :=
      Finset.single_le_sum (f := fun q => ∑ j : ι, |A q j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
    exact le_trans h1 h2
  have hMB : ∃ CB : ℝ, 0 ≤ CB ∧ ∀ p k, |B p k| ≤ CB := by
    refine ⟨∑ p, ∑ k, |B p k|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun p k => ?_⟩
    have h1 : |B p k| ≤ ∑ j : ι, |B p j| :=
      Finset.single_le_sum (f := fun j => |B p j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ j : ι, |B p j| ≤ ∑ q : Fin (N + 1), ∑ j : ι, |B q j| :=
      Finset.single_le_sum (f := fun q => ∑ j : ι, |B q j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)
    exact le_trans h1 h2
  obtain ⟨CA, hCA0, hCA⟩ := hMA
  obtain ⟨CB, hCB0, hCB⟩ := hMB
  have hX_le : ∀ p x, |X p x| ≤ CA * ∑ k, |x k| := fun p x => by
    calc |∑ k, A p k * x k| ≤ ∑ k, |A p k * x k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |A p k| * |x k| := by simp_rw [abs_mul]
      _ ≤ ∑ k, CA * |x k| := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hCA p k) (abs_nonneg _)
      _ = CA * ∑ k, |x k| := (Finset.mul_sum _ _ _).symm
  have hY_le : ∀ p x, |Y p x| ≤ CB * ∑ k, |x k| := fun p x => by
    calc |∑ k, B p k * x k| ≤ ∑ k, |B p k * x k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |B p k| * |x k| := by simp_rw [abs_mul]
      _ ≤ ∑ k, CB * |x k| := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hCB p k) (abs_nonneg _)
      _ = CB * ∑ k, |x k| := (Finset.mul_sum _ _ _).symm
  have hsum_abs_int : Integrable (fun x : ι → ℝ => ∑ k, |x k|) (stdGaussPi ι) :=
    integrable_finset_sum _ fun k _ => (integrable_coord_stdGaussPi k).norm
  have hsupX_cont : Continuous (fun x : ι → ℝ => Finset.univ.sup' Finset.univ_nonempty (fun p => X p x)) := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ => ?_
    exact continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_apply k)
  have hsupY_cont : Continuous (fun x : ι → ℝ => Finset.univ.sup' Finset.univ_nonempty (fun p => Y p x)) := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ => ?_
    exact continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_apply k)
  have hsupX_int : Integrable (fun x : ι → ℝ => Finset.univ.sup' Finset.univ_nonempty (fun p => X p x))
      (stdGaussPi ι) := by
    refine (hsum_abs_int.const_mul CA).mono' hsupX_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h0 := Finset.le_sup' (fun p => X p x) (Finset.mem_univ (0 : Fin (N + 1)))
      have := (abs_le.mp (hX_le 0 x)).1
      linarith
    · exact Finset.sup'_le _ _ fun p _ => (abs_le.mp (hX_le p x)).2
  have hsupY_int : Integrable (fun x : ι → ℝ => Finset.univ.sup' Finset.univ_nonempty (fun p => Y p x))
      (stdGaussPi ι) := by
    refine (hsum_abs_int.const_mul CB).mono' hsupY_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h0 := Finset.le_sup' (fun p => Y p x) (Finset.mem_univ (0 : Fin (N + 1)))
      have := (abs_le.mp (hY_le 0 x)).1
      linarith
    · exact Finset.sup'_le _ _ fun p _ => (abs_le.mp (hY_le p x)).2
  suffices hβ_bound : ∀ β : ℝ, 0 < β →
      ∫ x, lse β (fun p => X p x) ∂(stdGaussPi ι) ≤
        ∫ x, lse β (fun p => Y p x) ∂(stdGaussPi ι) by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set L := Real.log (N + 1 : ℝ)
    have hL0 : 0 ≤ L := Real.log_nonneg (by norm_cast; omega)
    set β := (L + 1) / ε
    have hβ : 0 < β := by positivity
    have hlseX_int : Integrable (fun x => lse β (fun p => X p x)) (stdGaussPi ι) := by
      have hc : Continuous (fun x => lse β (fun p => X p x)) := by
        unfold lse
        refine continuous_const.mul (Continuous.log ?_ fun x => (sum_exp_pos β _).ne')
        exact continuous_finset_sum _ fun p _ =>
          Real.continuous_exp.comp (continuous_const.mul
            (continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_apply k)))
      have hdom : Integrable (fun x : ι → ℝ => CA * ∑ k, |x k| + β⁻¹ * L) (stdGaussPi ι) :=
        (hsum_abs_int.const_mul CA).add (integrable_const (β⁻¹ * L))
      refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hlo := sup_le_lse hβ (fun p => X p x)
      have hhi := lse_le_sup_add hβ (fun p => X p x)
      have h0 := Finset.le_sup' (fun p => X p x) (Finset.mem_univ (0 : Fin (N + 1)))
      have h0b := (abs_le.mp (hX_le 0 x)).1
      have hsupb : Finset.univ.sup' Finset.univ_nonempty (fun p => X p x) ≤ CA * ∑ k, |x k| :=
        Finset.sup'_le _ _ fun p _ => (abs_le.mp (hX_le p x)).2
      have hβL : 0 ≤ β⁻¹ * L := by positivity
      constructor <;> linarith
    have hlseY_int : Integrable (fun x => lse β (fun p => Y p x)) (stdGaussPi ι) := by
      have hc : Continuous (fun x => lse β (fun p => Y p x)) := by
        unfold lse
        refine continuous_const.mul (Continuous.log ?_ fun x => (sum_exp_pos β _).ne')
        exact continuous_finset_sum _ fun p _ =>
          Real.continuous_exp.comp (continuous_const.mul
            (continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_apply k)))
      have hdom : Integrable (fun x : ι → ℝ => CB * ∑ k, |x k| + β⁻¹ * L) (stdGaussPi ι) :=
        (hsum_abs_int.const_mul CB).add (integrable_const (β⁻¹ * L))
      refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hlo := sup_le_lse hβ (fun p => Y p x)
      have hhi := lse_le_sup_add hβ (fun p => Y p x)
      have h0 := Finset.le_sup' (fun p => Y p x) (Finset.mem_univ (0 : Fin (N + 1)))
      have h0b := (abs_le.mp (hY_le 0 x)).1
      have hsupb : Finset.univ.sup' Finset.univ_nonempty (fun p => Y p x) ≤ CB * ∑ k, |x k| :=
        Finset.sup'_le _ _ fun p _ => (abs_le.mp (hY_le p x)).2
      have hβL : 0 ≤ β⁻¹ * L := by positivity
      constructor <;> linarith
    have h1 : ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun p => X p x) ∂(stdGaussPi ι) ≤
        ∫ x, lse β (fun p => X p x) ∂(stdGaussPi ι) :=
      integral_mono hsupX_int hlseX_int fun x => sup_le_lse hβ _
    have h2 : ∫ x, lse β (fun p => Y p x) ∂(stdGaussPi ι) ≤
        ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun p => Y p x) ∂(stdGaussPi ι) +
          β⁻¹ * L := by
      have hadd := integral_mono hlseY_int
        (show Integrable (fun x => Finset.univ.sup' Finset.univ_nonempty (fun p => Y p x) + β⁻¹ * L)
          (stdGaussPi ι) from hsupY_int.add (integrable_const (β⁻¹ * L)))
        fun x => lse_le_sup_add hβ (fun p => Y p x)
      rwa [integral_add hsupY_int (integrable_const _), integral_const, probReal_univ, one_smul] at hadd
    have h3 : β⁻¹ * L ≤ ε := by
      rw [show β⁻¹ * L = L * ε / (L + 1) by simp only [β]; field_simp]
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith [hβ_bound β hβ]
  intro β hβ
  set L := Real.log (N + 1 : ℝ)
  have hL0 : 0 ≤ L := Real.log_nonneg (by norm_cast; omega)
  let F : ℝ → (ι → ℝ) → ℝ := fun t x => lse β (fun p => Z t p x)
  let ψ : ℝ → ℝ := fun t => ∫ x, F t x ∂(stdGaussPi ι)
  have hψ1 : ψ 1 = ∫ x, lse β (fun p => X p x) ∂(stdGaussPi ι) := by
    simp [ψ, F, Z]
  have hψ0 : ψ 0 = ∫ x, lse β (fun p => Y p x) ∂(stdGaussPi ι) := by
    simp [ψ, F, Z]
  rw [← hψ1, ← hψ0]
  have hF_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖F t x‖ ≤ (CA + CB) * ∑ k, |x k| + β⁻¹ * L := by
    intro t ht x
    have hst : √t ≤ 1 := calc √t ≤ √1 := Real.sqrt_le_sqrt ht.2
      _ = 1 := Real.sqrt_one
    have hst' : √(1 - t) ≤ 1 := calc √(1 - t) ≤ √1 := Real.sqrt_le_sqrt (by linarith [ht.1])
      _ = 1 := Real.sqrt_one
    have hZ_le : ∀ p, |Z t p x| ≤ (CA + CB) * ∑ k, |x k| := fun p => by
      calc |√t * X p x + √(1 - t) * Y p x|
          ≤ |√t * X p x| + |√(1 - t) * Y p x| := abs_add_le _ _
        _ = √t * |X p x| + √(1 - t) * |Y p x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ 1 * (CA * ∑ k, |x k|) + 1 * (CB * ∑ k, |x k|) := by
            gcongr
            · exact hX_le p x
            · exact hY_le p x
        _ = (CA + CB) * ∑ k, |x k| := by ring
    rw [Real.norm_eq_abs, abs_le]
    have hlo := sup_le_lse hβ (fun p => Z t p x)
    have hhi := lse_le_sup_add hβ (fun p => Z t p x)
    have h0 := Finset.le_sup' (fun p => Z t p x) (Finset.mem_univ (0 : Fin (N + 1)))
    have h0b := (abs_le.mp (hZ_le 0)).1
    have hsupb : Finset.univ.sup' Finset.univ_nonempty (fun p => Z t p x) ≤
        (CA + CB) * ∑ k, |x k| := Finset.sup'_le _ _ fun p _ => (abs_le.mp (hZ_le p)).2
    have hβL : 0 ≤ β⁻¹ * L := by positivity
    constructor <;> linarith
  have hF_cont : ∀ t, Continuous (F t) := fun t => by
    unfold F lse
    refine continuous_const.mul (Continuous.log ?_ fun x => (sum_exp_pos β _).ne')
    exact continuous_finset_sum _ fun p _ =>
      Real.continuous_exp.comp (continuous_const.mul
        ((continuous_const.mul (continuous_finset_sum _ fun k _ =>
          continuous_const.mul (continuous_apply k))).add
        (continuous_const.mul (continuous_finset_sum _ fun k _ =>
          continuous_const.mul (continuous_apply k)))))
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    refine continuousOn_of_dominated
      (bound := fun x => (CA + CB) * ∑ k, |x k| + β⁻¹ * L)
      (fun t _ => (hF_cont t).aestronglyMeasurable)
      (fun t ht => ae_of_all _ fun x => hF_bound t ht x)
      ((hsum_abs_int.const_mul (CA + CB)).add (integrable_const _))
      (ae_of_all _ fun x => ?_)
    have hc : Continuous (fun t => F t x) := by
      unfold F lse
      refine continuous_const.mul (Continuous.log ?_ fun t => (sum_exp_pos β _).ne')
      exact continuous_finset_sum _ fun p _ =>
        Real.continuous_exp.comp (continuous_const.mul
          (((Real.continuous_sqrt).mul continuous_const).add
            ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const)))
    exact hc.continuousOn
  have hψ_deriv_nonpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ D : ℝ, HasDerivAt ψ D t ∧ D ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    let F' : ℝ → (ι → ℝ) → ℝ := fun s x =>
      ∑ p, softmax β (fun q => Z s q x) p * ((2 * √s)⁻¹ * X p x - (2 * √(1 - s))⁻¹ * Y p x)
    set δ := min (t / 2) ((1 - t) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    set s_nbhd := Set.Ioo (t - δ) (t + δ)
    have hs_mem : s_nbhd ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have hs_sub : ∀ s ∈ s_nbhd, t / 2 < s ∧ (1 - t) / 2 < 1 - s := by
      intro s hs
      have h1 : δ ≤ t / 2 := min_le_left _ _
      have h2 : δ ≤ (1 - t) / 2 := min_le_right _ _
      constructor <;> linarith [hs.1, hs.2]
    set M_s := (2 * √(t / 2))⁻¹ * CA + (2 * √((1 - t) / 2))⁻¹ * CB
    have hF'_diff : ∀ x, ∀ s ∈ s_nbhd, HasDerivAt (fun u => F u x) (F' s x) s := by
      intro x s hs
      have hs0 : 0 < s := by linarith [(hs_sub s hs).1]
      have hs1 : 0 < 1 - s := by linarith [(hs_sub s hs).2]
      refine hasDerivAt_lse_comp hβ (γ := fun u p => Z u p x)
        (γ' := fun u p => (2 * √u)⁻¹ * X p x - (2 * √(1 - u))⁻¹ * Y p x) fun p => ?_
      have hd1 : HasDerivAt (fun u => √u * X p x) ((2 * √s)⁻¹ * X p x) s := by
        simpa [one_div] using (Real.hasDerivAt_sqrt hs0.ne').mul_const (X p x)
      have hd2 : HasDerivAt (fun u => √(1 - u) * Y p x) (-((2 * √(1 - s))⁻¹ * Y p x)) s := by
        have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
          have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
          have hval : (0 : ℝ) - 1 = -1 := by ring
          rwa [hval] at h
        have hsq : HasDerivAt (fun u : ℝ => √(1 - u)) ((2 * √(1 - s))⁻¹ * (-1)) s := by
          have h := (Real.hasDerivAt_sqrt hs1.ne').comp s hsub
          simpa [one_div, Function.comp_def] using h
        have hm := hsq.mul_const (Y p x)
        have hval : (2 * √(1 - s))⁻¹ * -1 * Y p x = -((2 * √(1 - s))⁻¹ * Y p x) := by ring
        rwa [hval] at hm
      have hadd := hd1.add hd2
      have hval : (2 * √s)⁻¹ * X p x + -((2 * √(1 - s))⁻¹ * Y p x) =
          (2 * √s)⁻¹ * X p x - (2 * √(1 - s))⁻¹ * Y p x := by ring
      rwa [hval] at hadd
    have hF'_bound : ∀ x, ∀ s ∈ s_nbhd, ‖F' s x‖ ≤ M_s * ∑ k, |x k| := by
      intro x s hs
      have ⟨hs_lo, hs_hi⟩ := hs_sub s hs
      have hinv1 : (2 * √s)⁻¹ ≤ (2 * √(t / 2))⁻¹ := by gcongr
      have hinv2 : (2 * √(1 - s))⁻¹ ≤ (2 * √((1 - t) / 2))⁻¹ := by gcongr
      have hnn1 : 0 ≤ (2 * √s)⁻¹ := by positivity
      have hnn2 : 0 ≤ (2 * √(1 - s))⁻¹ := by positivity
      rw [Real.norm_eq_abs]
      calc |∑ p, softmax β (fun q => Z s q x) p * ((2 * √s)⁻¹ * X p x - (2 * √(1 - s))⁻¹ * Y p x)|
          ≤ ∑ p, |softmax β (fun q => Z s q x) p * ((2 * √s)⁻¹ * X p x - (2 * √(1 - s))⁻¹ * Y p x)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p, softmax β (fun q => Z s q x) p * (M_s * ∑ k, |x k|) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul, abs_of_nonneg (softmax_nonneg β _ p)]
            refine mul_le_mul_of_nonneg_left ?_ (softmax_nonneg β _ p)
            calc |(2 * √s)⁻¹ * X p x - (2 * √(1 - s))⁻¹ * Y p x|
                ≤ |(2 * √s)⁻¹ * X p x| + |(2 * √(1 - s))⁻¹ * Y p x| := abs_sub _ _
              _ = (2 * √s)⁻¹ * |X p x| + (2 * √(1 - s))⁻¹ * |Y p x| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
              _ ≤ (2 * √(t / 2))⁻¹ * (CA * ∑ k, |x k|) + (2 * √((1 - t) / 2))⁻¹ * (CB * ∑ k, |x k|) := by
                  gcongr
                  · exact hX_le p x
                  · exact hY_le p x
              _ = M_s * ∑ k, |x k| := by ring
        _ = (∑ p, softmax β (fun q => Z s q x) p) * (M_s * ∑ k, |x k|) :=
            (Finset.sum_mul _ _ _).symm
        _ = M_s * ∑ k, |x k| := by rw [sum_softmax_eq_one, one_mul]
    have hF'_cont : Continuous (F' t) := by
      refine continuous_finset_sum _ fun p _ => Continuous.mul ?_ ?_
      · unfold softmax
        refine Continuous.div ?_ ?_ (fun x => (sum_exp_pos β _).ne')
        · exact Real.continuous_exp.comp (continuous_const.mul
            ((continuous_const.mul (continuous_finset_sum _ fun k _ =>
              continuous_const.mul (continuous_apply k))).add
            (continuous_const.mul (continuous_finset_sum _ fun k _ =>
              continuous_const.mul (continuous_apply k)))))
        · exact continuous_finset_sum _ fun q _ =>
            Real.continuous_exp.comp (continuous_const.mul
              ((continuous_const.mul (continuous_finset_sum _ fun k _ =>
                continuous_const.mul (continuous_apply k))).add
              (continuous_const.mul (continuous_finset_sum _ fun k _ =>
                continuous_const.mul (continuous_apply k)))))
      · exact (continuous_const.mul (continuous_finset_sum _ fun k _ =>
          continuous_const.mul (continuous_apply k))).sub
          (continuous_const.mul (continuous_finset_sum _ fun k _ =>
            continuous_const.mul (continuous_apply k)))
    have hF_t_int : Integrable (F t) (stdGaussPi ι) :=
      ((hsum_abs_int.const_mul (CA + CB)).add (integrable_const _)).mono'
        (hF_cont t).aestronglyMeasurable
        (ae_of_all _ fun x => hF_bound t ⟨ht0.le, ht.2.le⟩ x)
    have hderiv_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_mem (Eventually.of_forall fun s => (hF_cont s).aestronglyMeasurable)
      hF_t_int hF'_cont.aestronglyMeasurable
      (ae_of_all _ hF'_bound) (hsum_abs_int.const_mul M_s)
      (ae_of_all _ hF'_diff)
    refine ⟨∫ x, F' t x ∂(stdGaussPi ι), hderiv_res.2, ?_⟩
    let w : (ι → ℝ) → Fin (N + 1) → ℝ := fun x p => softmax β (fun q => Z t q x) p
    let c : Fin (N + 1) → ι → ℝ := fun p k => √t * A p k + √(1 - t) * B p k
    let d : Fin (N + 1) → ι → ℝ := fun p k => (2 * √t)⁻¹ * A p k - (2 * √(1 - t))⁻¹ * B p k
    have hF'_eq : ∀ x, F' t x = ∑ p, ∑ k, d p k * (x k * w x p) := by
      intro x
      refine Finset.sum_congr rfl fun p _ => ?_
      change w x p * ((2 * √t)⁻¹ * ∑ k, A p k * x k - (2 * √(1 - t))⁻¹ * ∑ k, B p k * x k) =
        ∑ k, ((2 * √t)⁻¹ * A p k - (2 * √(1 - t))⁻¹ * B p k) * (x k * w x p)
      rw [Finset.mul_sum, Finset.mul_sum, mul_sub, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hw_cont : ∀ p, Continuous (fun x => w x p) := fun p => by
      unfold w softmax
      refine Continuous.div ?_ ?_ (fun x => (sum_exp_pos β _).ne')
      · exact Real.continuous_exp.comp (continuous_const.mul
          ((continuous_const.mul (continuous_finset_sum _ fun k _ =>
            continuous_const.mul (continuous_apply k))).add
          (continuous_const.mul (continuous_finset_sum _ fun k _ =>
            continuous_const.mul (continuous_apply k)))))
      · exact continuous_finset_sum _ fun q _ =>
          Real.continuous_exp.comp (continuous_const.mul
            ((continuous_const.mul (continuous_finset_sum _ fun k _ =>
              continuous_const.mul (continuous_apply k))).add
            (continuous_const.mul (continuous_finset_sum _ fun k _ =>
              continuous_const.mul (continuous_apply k)))))
    have hc_le : ∀ q k, |c q k| ≤ CA + CB := fun q k => by
      have hst : √t ≤ 1 := calc √t ≤ √1 := Real.sqrt_le_sqrt ht.2.le
        _ = 1 := Real.sqrt_one
      have hst' : √(1 - t) ≤ 1 := calc √(1 - t) ≤ √1 := Real.sqrt_le_sqrt (by linarith [ht.1])
        _ = 1 := Real.sqrt_one
      calc |√t * A q k + √(1 - t) * B q k|
          ≤ |√t * A q k| + |√(1 - t) * B q k| := abs_add_le _ _
        _ = √t * |A q k| + √(1 - t) * |B q k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ 1 * CA + 1 * CB := by gcongr; exact hCA q k; exact hCB q k
        _ = CA + CB := by ring
    have hM_c : ∀ p k x, |β * (w x p * c p k - w x p * ∑ q, w x q * c q k)| ≤
        2 * β * (CA + CB) := by
      intro p k x
      have hsum_le : |∑ q, w x q * c q k| ≤ CA + CB := by
        calc |∑ q, w x q * c q k| ≤ ∑ q, |w x q * c q k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ q, w x q * |c q k| := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [abs_mul, abs_of_nonneg (softmax_nonneg β _ q)]
          _ ≤ ∑ q, w x q * (CA + CB) := Finset.sum_le_sum fun q _ =>
              mul_le_mul_of_nonneg_left (hc_le q k) (softmax_nonneg β _ q)
          _ = CA + CB := by rw [← Finset.sum_mul, sum_softmax_eq_one, one_mul]
      rw [abs_mul, abs_of_pos hβ]
      have hw0 : 0 ≤ w x p := softmax_nonneg β _ p
      have hw1 : w x p ≤ 1 := softmax_le_one β _ p
      have hdiff : |w x p * c p k - w x p * ∑ q, w x q * c q k| ≤ 2 * (CA + CB) := by
        calc |w x p * c p k - w x p * ∑ q, w x q * c q k|
            ≤ |w x p * c p k| + |w x p * ∑ q, w x q * c q k| := abs_sub _ _
          _ = w x p * |c p k| + w x p * |∑ q, w x q * c q k| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hw0]
          _ ≤ 1 * (CA + CB) + 1 * (CA + CB) := by gcongr; exact hc_le p k
          _ = 2 * (CA + CB) := by ring
      nlinarith
    have hstein_pk : ∀ p k,
        ∫ x, x k * w x p ∂(stdGaussPi ι) =
          ∫ x, β * (w x p * c p k - w x p * ∑ q, w x q * c q k) ∂(stdGaussPi ι) := by
      intro p k
      refine gaussian_stein_pi k (B := 1) (M := 2 * β * (CA + CB))
        (hw_cont p) ?_ (fun x => by rw [abs_of_nonneg (softmax_nonneg β _ p)]; exact softmax_le_one β _ p)
        (hM_c p k) ?_
      · exact continuous_const.mul (((hw_cont p).mul continuous_const).sub
          ((hw_cont p).mul (continuous_finset_sum _ fun q _ => (hw_cont q).mul continuous_const)))
      · intro x
        have hZ_deriv : ∀ q, HasDerivAt (fun s => Z t q (Function.update x k s)) (c q k) (x k) := by
          intro q
          have hlin_upd : ∀ (f : ι → ℝ), HasDerivAt (fun s => ∑ j, f j * Function.update x k s j)
              (f k) (x k) := fun f => by
            have heq : (fun s => ∑ j, f j * Function.update x k s j) =
                fun s => f k * s + ∑ j ∈ Finset.univ.erase k, f j * x j := by
              ext s
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
              congr 1
              · simp
              · refine Finset.sum_congr rfl fun j hj => ?_
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [heq]
            have h1 : HasDerivAt (fun s => f k * s + ∑ j ∈ Finset.univ.erase k, f j * x j)
                (f k * 1) (x k) := ((hasDerivAt_id (x k)).const_mul (f k)).add_const _
            simpa [mul_one] using h1
          exact ((hlin_upd (A q)).const_mul (√t)).add ((hlin_upd (B q)).const_mul (√(1 - t)))
        have h := hasDerivAt_softmax_comp (β := β) (γ := fun s q => Z t q (Function.update x k s))
          (γ' := fun _ q => c q k) (t := x k) p hZ_deriv
        simpa [w, Function.update_eq_self] using h
    have hterm_int : ∀ p k, Integrable (fun x => d p k * (x k * w x p)) (stdGaussPi ι) := by
      intro p k
      have h1 : Integrable (fun x : ι → ℝ => x k * w x p) (stdGaussPi ι) := by
        refine (integrable_coord_stdGaussPi k).norm.mono'
          ((continuous_apply k).mul (hw_cont p)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmax_nonneg β _ p)]
        exact mul_le_of_le_one_right (abs_nonneg _) (softmax_le_one β _ p)
      exact h1.const_mul (d p k)
    have hterm_rhs_int : ∀ p k,
        Integrable (fun x => d p k * (β * (w x p * c p k - w x p * ∑ q, w x q * c q k)))
          (stdGaussPi ι) := by
      intro p k
      have hc_cont : Continuous (fun x => d p k * (β * (w x p * c p k - w x p * ∑ q, w x q * c q k))) :=
        continuous_const.mul (continuous_const.mul (((hw_cont p).mul continuous_const).sub
          ((hw_cont p).mul (continuous_finset_sum _ fun q _ => (hw_cont q).mul continuous_const))))
      refine (integrable_const (|d p k| * (2 * β * (CA + CB)))).mono'
        hc_cont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM_c p k x) (abs_nonneg _)
    have h_int_eq : ∫ x, F' t x ∂(stdGaussPi ι) =
        ∫ x, ∑ p, ∑ k, d p k * (β * (w x p * c p k - w x p * ∑ q, w x q * c q k)) ∂(stdGaussPi ι) := by
      simp_rw [hF'_eq]
      rw [integral_finset_sum _ fun p _ => integrable_finset_sum _ fun k _ => hterm_int p k]
      rw [integral_finset_sum _ fun p _ => integrable_finset_sum _ fun k _ => hterm_rhs_int p k]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_finset_sum _ fun k _ => hterm_int p k]
      rw [integral_finset_sum _ fun k _ => hterm_rhs_int p k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_const_mul, hstein_pk p k]
    rw [h_int_eq]
    refine integral_nonpos_of_ae (ae_of_all _ fun x => ?_)
    dsimp only [Pi.zero_apply]
    have hdc : ∀ p q k, d p k * c q k = (A p k * A q k - B p k * B q k) / 2 := by
      intro p q k
      have hsqt : (2 * √t)⁻¹ * √t = 1 / 2 := by
        have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
        field_simp [hst]
      have hsq1t : (2 * √(1 - t))⁻¹ * √(1 - t) = 1 / 2 := by
        have hst : √(1 - t) ≠ 0 := (Real.sqrt_pos.mpr ht1).ne'
        field_simp [hst]
      have h1 : A p k * B q k = 0 := hdisj p q k
      have h2 : B p k * A q k = 0 := by rw [mul_comm]; exact hdisj q p k
      simp only [d, c]
      calc ((2 * √t)⁻¹ * A p k - (2 * √(1 - t))⁻¹ * B p k) * (√t * A q k + √(1 - t) * B q k)
          = ((2 * √t)⁻¹ * √t) * (A p k * A q k) +
            (2 * √t)⁻¹ * √(1 - t) * (A p k * B q k) -
            (2 * √(1 - t))⁻¹ * √t * (B p k * A q k) -
            ((2 * √(1 - t))⁻¹ * √(1 - t)) * (B p k * B q k) := by ring
        _ = (1 / 2) * (A p k * A q k) + 0 - 0 - (1 / 2) * (B p k * B q k) := by
            rw [hsqt, hsq1t, h1, h2]; ring
        _ = (A p k * A q k - B p k * B q k) / 2 := by ring
    let Cdiff : Fin (N + 1) → Fin (N + 1) → ℝ :=
      fun p q => ∑ k, (A p k * A q k - B p k * B q k)
    have hident : ∑ p, ∑ k, d p k * (β * (w x p * c p k - w x p * ∑ q, w x q * c q k)) =
        (β / 4) * ∑ p, ∑ q, w x p * w x q *
          ((∑ k, (A p k - A q k) ^ 2) - (∑ k, (B p k - B q k) ^ 2)) := by
      have hL : ∑ p, ∑ k, d p k * (β * (w x p * c p k - w x p * ∑ q, w x q * c q k)) =
          (β / 2) * (∑ p, w x p * Cdiff p p - ∑ p, ∑ q, w x p * w x q * Cdiff p q) := by
        have hstep1 : ∀ p, ∑ k, d p k * (β * (w x p * c p k - w x p * ∑ q, w x q * c q k)) =
            (β / 2) * (w x p * Cdiff p p - ∑ q, w x p * w x q * Cdiff p q) := by
          intro p
          have h1 : ∀ k, d p k * (β * (w x p * c p k - w x p * ∑ q, w x q * c q k)) =
              β * (w x p * (d p k * c p k) - ∑ q, w x p * w x q * (d p k * c q k)) := by
            intro k
            calc d p k * (β * (w x p * c p k - w x p * ∑ q, w x q * c q k))
                = β * (w x p * (d p k * c p k)) - d p k * (β * (w x p * ∑ q, w x q * c q k)) := by
                  ring
              _ = β * (w x p * (d p k * c p k)) - β * ∑ q, w x p * w x q * (d p k * c q k) := by
                  congr 1
                  simp only [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun q _ => by ring
              _ = β * (w x p * (d p k * c p k) - ∑ q, w x p * w x q * (d p k * c q k)) := by ring
          simp_rw [h1, hdc, ← Finset.mul_sum, Finset.sum_sub_distrib]
          have hswap : ∑ k, ∑ q, w x p * w x q * ((A p k * A q k - B p k * B q k) / 2) =
              ∑ q, ∑ k, w x p * w x q * ((A p k * A q k - B p k * B q k) / 2) := Finset.sum_comm
          rw [hswap]
          have ha : ∑ k, w x p * ((A p k * A p k - B p k * B p k) / 2) =
              w x p * Cdiff p p / 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_div]
            simp only [Cdiff]
            ring
          have hb : ∑ q, ∑ k, w x p * w x q * ((A p k * A q k - B p k * B q k) / 2) =
              (∑ q, w x p * w x q * Cdiff p q) / 2 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.mul_sum, ← Finset.sum_div]
            simp only [Cdiff]
            ring
          rw [ha, hb]
          ring
        simp_rw [hstep1, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hL]
      have hsq_exp : ∀ p q, (∑ k, (A p k - A q k) ^ 2) - (∑ k, (B p k - B q k) ^ 2) =
          Cdiff p p + Cdiff q q - 2 * Cdiff p q := by
        intro p q
        simp only [Cdiff, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hsq_exp]
      have hwsum : ∑ q, w x q = 1 := sum_softmax_eq_one β _
      have h1 : ∑ p, ∑ q, w x p * w x q * Cdiff p p = ∑ p, w x p * Cdiff p p := by
        refine Finset.sum_congr rfl fun p _ => ?_
        calc ∑ q, w x p * w x q * Cdiff p p
            = w x p * Cdiff p p * ∑ q, w x q := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
          _ = w x p * Cdiff p p := by rw [hwsum, mul_one]
      have h2 : ∑ p, ∑ q, w x p * w x q * Cdiff q q = ∑ q, w x q * Cdiff q q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        calc ∑ p, w x p * w x q * Cdiff q q
            = w x q * Cdiff q q * ∑ p, w x p := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
          _ = w x q * Cdiff q q := by rw [hwsum, mul_one]
      have h3 : ∑ p, ∑ q, w x p * w x q * (Cdiff p p + Cdiff q q - 2 * Cdiff p q) =
          2 * (∑ p, w x p * Cdiff p p - ∑ p, ∑ q, w x p * w x q * Cdiff p q) := by
        have hsplit : ∀ p q, w x p * w x q * (Cdiff p p + Cdiff q q - 2 * Cdiff p q) =
            w x p * w x q * Cdiff p p + w x p * w x q * Cdiff q q -
              2 * (w x p * w x q * Cdiff p q) := fun p q => by ring
        simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h1, h2]
        ring
      rw [h3]
      ring
    rw [hident]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    refine Finset.sum_nonpos fun p _ => Finset.sum_nonpos fun q _ => ?_
    refine mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (softmax_nonneg β _ p) (softmax_nonneg β _ q)) ?_
    linarith [hinc p q]
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hψ_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨D, hD, _⟩ := hψ_deriv_nonpos t ht
      exact hD.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨D, hD, hD0⟩ := hψ_deriv_nonpos t ht
      rwa [hD.deriv]
  exact hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

/-! ### Part 5: Gordon bound for standard Gaussian matrices and final theorem -/

private lemma opNorm_toEuclideanLin_le_sum_abs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun x => ?_
  have hcoord : ∀ i : Fin m, |((Matrix.toEuclideanLin A) x) i| ≤ (∑ j : Fin n, |A i j|) * ‖x‖ := by
    intro i
    have heval : ((Matrix.toEuclideanLin A) x) i = ∑ j : Fin n, A i j * x j := by
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
    rw [heval]
    calc |∑ j, A i j * x j| ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |A i j| * |x j| := by simp_rw [abs_mul]
      _ ≤ ∑ j, |A i j| * ‖x‖ := Finset.sum_le_sum fun j _ => by
          gcongr
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      _ = (∑ j, |A i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  have hsq : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ ((∑ i, ∑ j, |A i j|) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖((Matrix.toEuclideanLin A) x) i‖ ^ 2
        = ∑ i, |((Matrix.toEuclideanLin A) x) i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ i, ((∑ j, |A i j|) * ‖x‖) ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ ≤ (∑ i, (∑ j, |A i j|) * ‖x‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ =>
            mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)
      _ = ((∑ i, ∑ j, |A i j|) * ‖x‖) ^ 2 := by rw [← Finset.sum_mul]
  exact le_of_sq_le_sq hsq (mul_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _))

private lemma inner_toEuclideanLin_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin A w⟫ = ∑ i : Fin m, ∑ j : Fin n, (u i * w j) * A i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toEuclideanLin_apply, Matrix.mulVec,
    WithLp.ofLp_toLp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma expected_norm_stdGaussPi_le_sqrt (k : ℕ) :
    ∫ x : Fin k → ℝ, ‖WithLp.toLp 2 x‖ ∂(stdGaussPi (Fin k)) ≤ Real.sqrt k := by
  letI : IsProbabilityMeasure (stdGaussPi (Fin k)) := isProbabilityMeasure_stdGaussPi (Fin k)
  have hnorm_le : ∀ x : Fin k → ℝ, ‖WithLp.toLp 2 x‖ ≤ ∑ i : Fin k, |x i| := fun x => by
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (∑ i : Fin k, |x i|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hcont : Continuous (fun x : Fin k → ℝ => ‖WithLp.toLp 2 x‖) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hint_norm : Integrable (fun x : Fin k → ℝ => ‖WithLp.toLp 2 x‖) (stdGaussPi (Fin k)) :=
    (integrable_finset_sum _ fun i _ => (integrable_coord_stdGaussPi i).norm).mono'
      hcont.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hnorm_le x)
  have hsq_eq : ∀ x : Fin k → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin k, (x i) ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hint_sq : Integrable (fun x : Fin k → ℝ => ‖WithLp.toLp 2 x‖ ^ 2) (stdGaussPi (Fin k)) := by
    simp_rw [hsq_eq]
    exact integrable_finset_sum _ fun i _ => integrable_sq_coord_stdGaussPi i
  have h_int_sq : ∫ x : Fin k → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 ∂(stdGaussPi (Fin k)) = (k : ℝ) := by
    simp_rw [hsq_eq]
    rw [integral_finset_sum _ fun i _ => integrable_sq_coord_stdGaussPi i]
    simp_rw [integral_sq_coord_stdGaussPi]
    simp
  by_cases hk : k = 0
  · subst hk
    have h0 : ∀ x : Fin 0 → ℝ, ‖WithLp.toLp 2 x‖ = 0 := fun x => by
      rw [norm_eq_zero]; ext i; exact Fin.elim0 i
    simp [h0]
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by positivity)
  have hnonneg : 0 ≤ ∫ x : Fin k → ℝ, (‖WithLp.toLp 2 x‖ - Real.sqrt k) ^ 2 ∂(stdGaussPi (Fin k)) :=
    integral_nonneg fun _ => sq_nonneg _
  have hexp : ∀ x : Fin k → ℝ, (‖WithLp.toLp 2 x‖ - Real.sqrt k) ^ 2 =
      (‖WithLp.toLp 2 x‖ ^ 2 - 2 * Real.sqrt k * ‖WithLp.toLp 2 x‖) + (k : ℝ) := fun x => by
    have hs : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    ring_nf
    linarith [hs]
  simp_rw [hexp] at hnonneg
  have hsub_int : Integrable (fun x : Fin k → ℝ =>
      ‖WithLp.toLp 2 x‖ ^ 2 - 2 * Real.sqrt k * ‖WithLp.toLp 2 x‖) (stdGaussPi (Fin k)) :=
    hint_sq.sub (hint_norm.const_mul (2 * Real.sqrt k))
  rw [integral_add hsub_int (integrable_const (k : ℝ)),
      integral_sub hint_sq (hint_norm.const_mul (2 * Real.sqrt k)),
      integral_const_mul, integral_const, probReal_univ, one_smul, h_int_sq] at hnonneg
  have hsqk : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg k)
  nlinarith

private lemma measurePreserving_comp_inj_stdGaussPi {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] [DecidableEq ι]
    (f : ι' → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun (x : ι → ℝ) (j : ι') => x (f j)) (stdGaussPi ι) (stdGaussPi ι') := by
  letI : DecidablePred (fun k : ι => k ∈ Set.range f) := Classical.decPred _
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1)
    (fun k => k ∈ Set.range f)
  have hfst := MeasureTheory.measurePreserving_fst.comp h1
  let e : {k : ι // k ∈ Set.range f} ≃ ι' := (Equiv.ofInjective f hf).symm
  have hcongr : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι' => ℝ) e)
      (Measure.pi fun _ : {k : ι // k ∈ Set.range f} => gaussianReal 0 1)
      (stdGaussPi ι') :=
    MeasureTheory.measurePreserving_piCongrLeft (α := fun _ : ι' => ℝ)
      (fun _ : ι' => gaussianReal 0 1) e
  have hpi_eq : (@Measure.pi {k : ι // k ∈ Set.range f} (fun _ => ℝ)
      (Subtype.fintype fun k => k ∈ Set.range f) _ fun _ => gaussianReal 0 1) =
    (@Measure.pi {k : ι // k ∈ Set.range f} (fun _ => ℝ)
      (Set.fintypeRange f) _ fun _ => gaussianReal 0 1) := by
    congr 1
    exact Subsingleton.elim _ _
  rw [hpi_eq] at hfst
  have hcomp := hcongr.comp hfst
  have heq : ((MeasurableEquiv.piCongrLeft (fun _ : ι' => ℝ) e) ∘
      (Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun k => k ∈ Set.range f))) =
      fun (x : ι → ℝ) (j : ι') => x (f j) := by
    ext x j
    simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft,
      Equiv.piCongrLeft', eq_rec_constant, Equiv.coe_fn_mk, Equiv.symm_symm]
    change x (e.symm j).1 = x (f j)
    simp [e]
  rwa [heq] at hcomp

private lemma opNorm_tendsto_of_dense_seq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (seq : ℕ → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hseq_dense : DenseRange seq)
    (G : Fin m × Fin n → ℝ) :
    Tendsto (fun N => Finset.univ.sup' Finset.univ_nonempty fun p : Fin (N + 1) =>
        ⟪(seq p.val).1.1, Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j)) (seq p.val).1.2⟫)
      atTop
      (𝓝 ‖(Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j))).toContinuousLinearMap‖) := by
  let Sm : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  let Sn : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hSm_ne : Sm.Nonempty := by
    refine ⟨WithLp.toLp 2 (Pi.single ⟨0, hm⟩ 1), ?_⟩
    simp [Sm, Metric.mem_sphere, EuclideanSpace.norm_eq]
  have hSn_ne : Sn.Nonempty := by
    refine ⟨WithLp.toLp 2 (Pi.single ⟨0, hn⟩ 1), ?_⟩
    simp [Sn, Metric.mem_sphere, EuclideanSpace.norm_eq]
  set L := (Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j))).toContinuousLinearMap
  have hupper : ∀ N, (Finset.univ.sup' Finset.univ_nonempty fun p : Fin (N + 1) =>
      ⟪(seq p.val).1.1, L (seq p.val).1.2⟫) ≤ ‖L‖ := fun N => by
    refine Finset.sup'_le _ _ fun p _ => ?_
    have hu : ‖(seq p.val).1.1‖ = 1 := by simpa [Sm, Metric.mem_sphere] using (seq p.val).2.1
    have hw : ‖(seq p.val).1.2‖ = 1 := by simpa [Sn, Metric.mem_sphere] using (seq p.val).2.2
    calc ⟪(seq p.val).1.1, L (seq p.val).1.2⟫
        ≤ ‖(seq p.val).1.1‖ * ‖L (seq p.val).1.2‖ := real_inner_le_norm _ _
      _ ≤ 1 * (‖L‖ * ‖(seq p.val).1.2‖) := by rw [hu]; gcongr; exact L.le_opNorm _
      _ = ‖L‖ := by rw [hw]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex_uw : ∃ u ∈ Sm, ∃ w ∈ Sn, ‖L‖ - ε / 2 < ⟪u, L w⟫ := by
    by_cases hL0 : ‖L‖ = 0
    · obtain ⟨u, hu⟩ := hSm_ne
      obtain ⟨w, hw⟩ := hSn_ne
      have hLw : L w = 0 := by
        have := L.le_opNorm w
        rw [hL0, zero_mul] at this
        exact norm_le_zero_iff.mp this
      refine ⟨u, hu, w, hw, ?_⟩
      rw [hL0, hLw, inner_zero_right]
      linarith
    · have hLpos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
      by_contra! hall
      have hle : ‖L‖ ≤ max 0 (‖L‖ - ε / 2) := by
        refine ContinuousLinearMap.opNorm_le_bound L (le_max_left _ _) fun v => ?_
        by_cases hv : v = 0
        · simp [hv]
        set w : EuclideanSpace ℝ (Fin n) := (‖v‖)⁻¹ • v
        have hw_norm : ‖w‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        have hw_mem : w ∈ Sn := by simpa [Sn, Metric.mem_sphere] using hw_norm
        by_cases hLw : L w = 0
        · have hLv : L v = 0 := by
            have : L v = ‖v‖ • L w := by
              simp [w, map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
            rw [this, hLw, smul_zero]
          rw [hLv, norm_zero]
          exact mul_nonneg (le_max_left _ _) (norm_nonneg _)
        · set u : EuclideanSpace ℝ (Fin m) := (‖L w‖)⁻¹ • L w
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hLw)]
          have hu_mem : u ∈ Sm := by simpa [Sm, Metric.mem_sphere] using hu_norm
          have hinner : ⟪u, L w⟫ = ‖L w‖ := by
            simp only [u, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
            field_simp [norm_ne_zero_iff.mpr hLw]
          have hbound := hall u hu_mem w hw_mem
          rw [hinner] at hbound
          have hLv_eq : ‖L v‖ = ‖L w‖ * ‖v‖ := by
            have : L v = ‖v‖ • L w := by
              simp [w, map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
            rw [this, norm_smul, norm_norm, mul_comm]
          rw [hLv_eq]
          exact mul_le_mul_of_nonneg_right (le_trans hbound (le_max_right _ _)) (norm_nonneg _)
      rcases le_max_iff.mp hle with h0 | h1
      · linarith
      · linarith
  obtain ⟨u, hu, w, hw, huw⟩ := hex_uw
  let φ : ↥(Sm ×ˢ Sn) → ℝ := fun p => ⟪p.1.1, L p.1.2⟫
  have hφ_cont : Continuous φ :=
    Continuous.inner (continuous_fst.comp continuous_subtype_val)
      (L.continuous.comp (continuous_snd.comp continuous_subtype_val))
  have hopen : IsOpen (φ ⁻¹' Set.Ioi (‖L‖ - ε)) := isOpen_Ioi.preimage hφ_cont
  have hmem : (⟨(u, w), ⟨hu, hw⟩⟩ : ↥(Sm ×ˢ Sn)) ∈ φ ⁻¹' Set.Ioi (‖L‖ - ε) := by
    show ‖L‖ - ε < ⟪u, L w⟫
    linarith
  obtain ⟨N0, hN0⟩ := hseq_dense.exists_mem_open hopen ⟨_, hmem⟩
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hge : ‖L‖ - ε < Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (N + 1) =>
      ⟪(seq p.val).1.1, L (seq p.val).1.2⟫) := by
    have hle_sup := Finset.le_sup' (f := fun p : Fin (N + 1) => ⟪(seq p.val).1.1, L (seq p.val).1.2⟫)
      (Finset.mem_univ ⟨N0, by omega⟩)
    exact lt_of_lt_of_le hN0 hle_sup
  have hup := hupper N
  change -ε < (Finset.univ.sup' Finset.univ_nonempty fun p : Fin (N + 1) =>
      ⟪(seq p.val).1.1, L (seq p.val).1.2⟫) - ‖L‖ ∧
    (Finset.univ.sup' Finset.univ_nonempty fun p : Fin (N + 1) =>
      ⟪(seq p.val).1.1, L (seq p.val).1.2⟫) - ‖L‖ < ε
  constructor <;> linarith

set_option maxHeartbeats 400000 in
private lemma gordon_std_matrix_step {m n : ℕ}
    (seq : ℕ → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (N : ℕ) :
    ∫ G : Fin m × Fin n → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun p : Fin (N + 1) =>
          ⟪(seq p.val).1.1, Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j)) (seq p.val).1.2⟫)
        ∂(stdGaussPi (Fin m × Fin n)) ≤
      Real.sqrt m + Real.sqrt n := by
  letI : IsProbabilityMeasure (stdGaussPi (Fin m × Fin n)) :=
    isProbabilityMeasure_stdGaussPi (Fin m × Fin n)
  let Sm : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  let Sn : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  let Mfn : (Fin m × Fin n → ℝ) → ℝ := fun G =>
    Finset.univ.sup' Finset.univ_nonempty fun p : Fin (N + 1) =>
      ⟪(seq p.val).1.1, Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j)) (seq p.val).1.2⟫
  change ∫ G, Mfn G ∂(stdGaussPi (Fin m × Fin n)) ≤ Real.sqrt m + Real.sqrt n
  let ι := (Fin m × Fin n) ⊕ (Fin m ⊕ Fin n)
  letI : IsProbabilityMeasure (stdGaussPi ι) := isProbabilityMeasure_stdGaussPi ι
  let A : Fin (N + 1) → ι → ℝ := fun p k =>
    match k with
    | Sum.inl (i, j) => (seq p.val).1.1 i * (seq p.val).1.2 j
    | Sum.inr _ => 0
  let B : Fin (N + 1) → ι → ℝ := fun p k =>
    match k with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl i) => (seq p.val).1.1 i
    | Sum.inr (Sum.inr j) => (seq p.val).1.2 j
  have hdisj : ∀ p q k, A p k * B q k = 0 := by
    intro p q k
    cases k <;> simp [A, B]
  have hinc : ∀ p q, ∑ k : ι, (A p k - A q k) ^ 2 ≤ ∑ k : ι, (B p k - B q k) ^ 2 := by
    intro p q
    set u := (seq p.val).1.1
    set w := (seq p.val).1.2
    set u' := (seq q.val).1.1
    set w' := (seq q.val).1.2
    have hu : ‖u‖ = 1 := by simpa [Sm, Metric.mem_sphere] using (seq p.val).2.1
    have hw : ‖w‖ = 1 := by simpa [Sn, Metric.mem_sphere] using (seq p.val).2.2
    have hu' : ‖u'‖ = 1 := by simpa [Sm, Metric.mem_sphere] using (seq q.val).2.1
    have hw' : ‖w'‖ = 1 := by simpa [Sn, Metric.mem_sphere] using (seq q.val).2.2
    have hsum_u : ∑ i : Fin m, (u i) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u; rw [hu] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hsum_w : ∑ j : Fin n, (w j) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq w; rw [hw] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hsum_u' : ∑ i : Fin m, (u' i) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u'; rw [hu'] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hsum_w' : ∑ j : Fin n, (w' j) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq w'; rw [hw'] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hiu : ∑ i : Fin m, u i * u' i = ⟪u, u'⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    have hiw : ∑ j : Fin n, w j * w' j = ⟪w, w'⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    have hLHS : ∑ k : ι, (A p k - A q k) ^ 2 = 2 - 2 * ⟪u, u'⟫ * ⟪w, w'⟫ := by
      rw [Fintype.sum_sum_type]
      simp only [A, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
      change ∑ i : Fin m, ∑ j : Fin n, (u i * w j - u' i * w' j) ^ 2 = 2 - 2 * ⟪u, u'⟫ * ⟪w, w'⟫
      have hexp : ∀ i j, (u i * w j - u' i * w' j) ^ 2 =
          (u i) ^ 2 * (w j) ^ 2 + (u' i) ^ 2 * (w' j) ^ 2 - 2 * ((u i * u' i) * (w j * w' j)) :=
        fun i j => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin m, ∑ j : Fin n, (u i) ^ 2 * (w j) ^ 2 = 1 := by
        simp_rw [← Finset.mul_sum, hsum_w, mul_one, hsum_u]
      have h2 : ∑ i : Fin m, ∑ j : Fin n, (u' i) ^ 2 * (w' j) ^ 2 = 1 := by
        simp_rw [← Finset.mul_sum, hsum_w', mul_one, hsum_u']
      have h3 : ∑ i : Fin m, ∑ j : Fin n, 2 * ((u i * u' i) * (w j * w' j)) =
          2 * ⟪u, u'⟫ * ⟪w, w'⟫ := by
        simp_rw [← Finset.mul_sum, hiw, ← Finset.sum_mul, hiu]
        ring
      rw [h1, h2, h3]
      ring
    have hRHS : ∑ k : ι, (B p k - B q k) ^ 2 = 4 - 2 * ⟪u, u'⟫ - 2 * ⟪w, w'⟫ := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [B, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add]
      change (∑ i : Fin m, (u i - u' i) ^ 2) + (∑ j : Fin n, (w j - w' j) ^ 2) =
        4 - 2 * ⟪u, u'⟫ - 2 * ⟪w, w'⟫
      have hex1 : ∀ i, (u i - u' i) ^ 2 = (u i) ^ 2 + (u' i) ^ 2 - 2 * (u i * u' i) := fun _ => by ring
      have hex2 : ∀ j, (w j - w' j) ^ 2 = (w j) ^ 2 + (w' j) ^ 2 - 2 * (w j * w' j) := fun _ => by ring
      simp_rw [hex1, hex2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsum_u, hsum_u', hsum_w, hsum_w', ← Finset.mul_sum, ← Finset.mul_sum, hiu, hiw]
      ring
    rw [hLHS, hRHS]
    have hcs1 : ⟪u, u'⟫ ≤ 1 := by
      have := real_inner_le_norm u u'; rw [hu, hu', mul_one] at this; exact this
    have hcs2 : ⟪w, w'⟫ ≤ 1 := by
      have := real_inner_le_norm w w'; rw [hw, hw', mul_one] at this; exact this
    nlinarith
  have hsf := sudakov_fernique_finite A B hdisj hinc
  let projG : (ι → ℝ) → (Fin m × Fin n → ℝ) := fun x ij => x (Sum.inl ij)
  let projg : (ι → ℝ) → (Fin m → ℝ) := fun x i => x (Sum.inr (Sum.inl i))
  let projh : (ι → ℝ) → (Fin n → ℝ) := fun x j => x (Sum.inr (Sum.inr j))
  have hmpG : MeasurePreserving projG (stdGaussPi ι) (stdGaussPi (Fin m × Fin n)) :=
    measurePreserving_comp_inj_stdGaussPi Sum.inl Sum.inl_injective
  have hmpg : MeasurePreserving projg (stdGaussPi ι) (stdGaussPi (Fin m)) :=
    measurePreserving_comp_inj_stdGaussPi (fun i => Sum.inr (Sum.inl i))
      (Sum.inr_injective.comp Sum.inl_injective)
  have hmph : MeasurePreserving projh (stdGaussPi ι) (stdGaussPi (Fin n)) :=
    measurePreserving_comp_inj_stdGaussPi (fun j => Sum.inr (Sum.inr j))
      (Sum.inr_injective.comp Sum.inr_injective)
  have hMfn_cont_N : Continuous Mfn := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ => ?_
    have heq : (fun G : Fin m × Fin n → ℝ =>
        ⟪(seq p.val).1.1, Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j)) (seq p.val).1.2⟫) =
        fun G => ∑ i, ∑ j, ((seq p.val).1.1 i * (seq p.val).1.2 j) * G (i, j) := by
      ext G; exact inner_toEuclideanLin_eq_sum _ _ _
    rw [heq]
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_apply (i, j))
  have hLHS_eq : ∫ G, Mfn G ∂(stdGaussPi (Fin m × Fin n)) =
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun p => ∑ k, A p k * x k) ∂(stdGaussPi ι) := by
    have h : ∫ x, Mfn (projG x) ∂(stdGaussPi ι) =
        ∫ G, Mfn G ∂(stdGaussPi (Fin m × Fin n)) := by
      rw [← hmpG.map_eq, integral_map hmpG.measurable.aemeasurable hMfn_cont_N.aestronglyMeasurable]
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Mfn]
    congr 1
    ext p
    rw [inner_toEuclideanLin_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [A, projG]
  have hRHS_le : ∀ x : ι → ℝ,
      Finset.univ.sup' Finset.univ_nonempty (fun p => ∑ k, B p k * x k) ≤
        ‖WithLp.toLp 2 (projg x)‖ + ‖WithLp.toLp 2 (projh x)‖ := by
    intro x
    refine Finset.sup'_le _ _ fun p _ => ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [B, zero_mul, Finset.sum_const_zero, zero_add]
    have h1 : ∑ i : Fin m, (seq p.val).1.1 i * x (Sum.inr (Sum.inl i)) =
        ⟪(seq p.val).1.1, WithLp.toLp 2 (projg x)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, projg, mul_comm]
    have h2 : ∑ j : Fin n, (seq p.val).1.2 j * x (Sum.inr (Sum.inr j)) =
        ⟪(seq p.val).1.2, WithLp.toLp 2 (projh x)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, projh, mul_comm]
    rw [h1, h2]
    have hu : ‖(seq p.val).1.1‖ = 1 := by simpa [Sm, Metric.mem_sphere] using (seq p.val).2.1
    have hw : ‖(seq p.val).1.2‖ = 1 := by simpa [Sn, Metric.mem_sphere] using (seq p.val).2.2
    have hb1 := real_inner_le_norm (seq p.val).1.1 (WithLp.toLp 2 (projg x))
    have hb2 := real_inner_le_norm (seq p.val).1.2 (WithLp.toLp 2 (projh x))
    rw [hu, one_mul] at hb1
    rw [hw, one_mul] at hb2
    linarith
  have hint_g : Integrable (fun x : ι → ℝ => ‖WithLp.toLp 2 (projg x)‖) (stdGaussPi ι) := by
    have hc : Continuous (fun y : Fin m → ℝ => ‖WithLp.toLp 2 y‖) :=
      continuous_norm.comp (PiLp.continuous_toLp 2 _)
    have hsum_int : Integrable (fun y : Fin m → ℝ => ∑ i : Fin m, |y i|) (stdGaussPi (Fin m)) :=
      integrable_finset_sum Finset.univ fun i _ => (integrable_coord_stdGaussPi i).norm
    have h1 : Integrable (fun y : Fin m → ℝ => ‖WithLp.toLp 2 y‖) (stdGaussPi (Fin m)) := by
      refine hsum_int.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hsq : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (∑ i : Fin m, |y i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [WithLp.ofLp_toLp, Real.norm_eq_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact hmpg.integrable_comp_of_integrable h1
  have hint_h : Integrable (fun x : ι → ℝ => ‖WithLp.toLp 2 (projh x)‖) (stdGaussPi ι) := by
    have hc : Continuous (fun y : Fin n → ℝ => ‖WithLp.toLp 2 y‖) :=
      continuous_norm.comp (PiLp.continuous_toLp 2 _)
    have hsum_int : Integrable (fun y : Fin n → ℝ => ∑ j : Fin n, |y j|) (stdGaussPi (Fin n)) :=
      integrable_finset_sum Finset.univ fun j _ => (integrable_coord_stdGaussPi j).norm
    have h1 : Integrable (fun y : Fin n → ℝ => ‖WithLp.toLp 2 y‖) (stdGaussPi (Fin n)) := by
      refine hsum_int.mono' hc.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hsq : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (∑ j : Fin n, |y j|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [WithLp.ofLp_toLp, Real.norm_eq_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact hmph.integrable_comp_of_integrable h1
  have hint_Y : Integrable (fun x : ι → ℝ =>
      Finset.univ.sup' Finset.univ_nonempty (fun p => ∑ k, B p k * x k)) (stdGaussPi ι) := by
    have hc : Continuous (fun x : ι → ℝ =>
        Finset.univ.sup' Finset.univ_nonempty (fun p => ∑ k, B p k * x k)) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ =>
        continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_apply k)
    have hdom : Integrable (fun x : ι → ℝ =>
        ‖WithLp.toLp 2 (projg x)‖ + ‖WithLp.toLp 2 (projh x)‖) (stdGaussPi ι) :=
      hint_g.add hint_h
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h0 := Finset.le_sup' (fun p => ∑ k, B p k * x k) (Finset.mem_univ (0 : Fin (N + 1)))
      have hneg : -(‖WithLp.toLp 2 (projg x)‖ + ‖WithLp.toLp 2 (projh x)‖) ≤
          ∑ k, B 0 k * x k := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [B, Fin.val_zero, zero_mul, Finset.sum_const_zero, zero_add]
        have h1 : ∑ i : Fin m, (seq 0).1.1 i * x (Sum.inr (Sum.inl i)) =
            ⟪(seq 0).1.1, WithLp.toLp 2 (projg x)⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, projg, mul_comm]
        have h2 : ∑ j : Fin n, (seq 0).1.2 j * x (Sum.inr (Sum.inr j)) =
            ⟪(seq 0).1.2, WithLp.toLp 2 (projh x)⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, projh, mul_comm]
        rw [h1, h2]
        have hu : ‖(seq 0).1.1‖ = 1 := by simpa [Sm, Metric.mem_sphere] using (seq 0).2.1
        have hw : ‖(seq 0).1.2‖ = 1 := by simpa [Sn, Metric.mem_sphere] using (seq 0).2.2
        have hb1 := abs_real_inner_le_norm (seq 0).1.1 (WithLp.toLp 2 (projg x))
        have hb2 := abs_real_inner_le_norm (seq 0).1.2 (WithLp.toLp 2 (projh x))
        rw [hu, one_mul, abs_le] at hb1
        rw [hw, one_mul, abs_le] at hb2
        linarith
      linarith
    · exact hRHS_le x
  have hg_eq : ∫ x, ‖WithLp.toLp 2 (projg x)‖ ∂(stdGaussPi ι) =
      ∫ y, ‖WithLp.toLp 2 y‖ ∂(stdGaussPi (Fin m)) := by
    have hc : Continuous (fun y : Fin m → ℝ => ‖WithLp.toLp 2 y‖) :=
      continuous_norm.comp (PiLp.continuous_toLp 2 _)
    rw [← hmpg.map_eq, integral_map hmpg.measurable.aemeasurable hc.aestronglyMeasurable]
  have hh_eq : ∫ x, ‖WithLp.toLp 2 (projh x)‖ ∂(stdGaussPi ι) =
      ∫ y, ‖WithLp.toLp 2 y‖ ∂(stdGaussPi (Fin n)) := by
    have hc : Continuous (fun y : Fin n → ℝ => ‖WithLp.toLp 2 y‖) :=
      continuous_norm.comp (PiLp.continuous_toLp 2 _)
    rw [← hmph.map_eq, integral_map hmph.measurable.aemeasurable hc.aestronglyMeasurable]
  calc ∫ G, Mfn G ∂(stdGaussPi (Fin m × Fin n))
      = ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun p => ∑ k, A p k * x k) ∂(stdGaussPi ι) :=
        hLHS_eq
    _ ≤ ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun p => ∑ k, B p k * x k) ∂(stdGaussPi ι) :=
        hsf
    _ ≤ ∫ x, (‖WithLp.toLp 2 (projg x)‖ + ‖WithLp.toLp 2 (projh x)‖) ∂(stdGaussPi ι) :=
        integral_mono hint_Y (hint_g.add hint_h) hRHS_le
    _ = (∫ x, ‖WithLp.toLp 2 (projg x)‖ ∂(stdGaussPi ι)) +
        (∫ x, ‖WithLp.toLp 2 (projh x)‖ ∂(stdGaussPi ι)) :=
        integral_add hint_g hint_h
    _ = (∫ y, ‖WithLp.toLp 2 y‖ ∂(stdGaussPi (Fin m))) +
        (∫ y, ‖WithLp.toLp 2 y‖ ∂(stdGaussPi (Fin n))) := by rw [hg_eq, hh_eq]
    _ ≤ Real.sqrt m + Real.sqrt n :=
        add_le_add (expected_norm_stdGaussPi_le_sqrt m) (expected_norm_stdGaussPi_le_sqrt n)

set_option maxHeartbeats 800000 in
private lemma gordon_std_matrix {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ G : Fin m × Fin n → ℝ,
        ‖(Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j))).toContinuousLinearMap‖
        ∂(stdGaussPi (Fin m × Fin n)) ≤
      Real.sqrt m + Real.sqrt n := by
  letI : IsProbabilityMeasure (stdGaussPi (Fin m × Fin n)) :=
    isProbabilityMeasure_stdGaussPi (Fin m × Fin n)
  let Sm : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  let Sn : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hSm_ne : Sm.Nonempty := by
    refine ⟨WithLp.toLp 2 (Pi.single ⟨0, hm⟩ 1), ?_⟩
    simp [Sm, EuclideanSpace.norm_eq]
  have hSn_ne : Sn.Nonempty := by
    refine ⟨WithLp.toLp 2 (Pi.single ⟨0, hn⟩ 1), ?_⟩
    simp [Sn, EuclideanSpace.norm_eq]
  letI : Nonempty ↥(Sm ×ˢ Sn) := (hSm_ne.prod hSn_ne).to_subtype
  obtain ⟨seq, hseq_dense⟩ := TopologicalSpace.exists_dense_seq ↥(Sm ×ˢ Sn)
  let Mfn : ℕ → (Fin m × Fin n → ℝ) → ℝ := fun N G =>
    Finset.univ.sup' Finset.univ_nonempty fun p : Fin (N + 1) =>
      ⟪(seq p.val).1.1, Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j)) (seq p.val).1.2⟫
  have hbound_N : ∀ N : ℕ, ∫ G, Mfn N G ∂(stdGaussPi (Fin m × Fin n)) ≤
      Real.sqrt m + Real.sqrt n :=
    fun N => gordon_std_matrix_step seq N
  have hMfn_tendsto : ∀ G : Fin m × Fin n → ℝ,
      Tendsto (fun N => Mfn N G) atTop
        (𝓝 ‖(Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j))).toContinuousLinearMap‖) :=
    fun G => opNorm_tendsto_of_dense_seq hm hn seq hseq_dense G
  have hdom_int : Integrable (fun G : Fin m × Fin n → ℝ => ∑ i : Fin m, ∑ j : Fin n, |G (i, j)|)
      (stdGaussPi (Fin m × Fin n)) :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (integrable_coord_stdGaussPi (i, j)).norm
  have hMfn_bound : ∀ N G, ‖Mfn N G‖ ≤ ∑ i : Fin m, ∑ j : Fin n, |G (i, j)| := by
    intro N G
    set L := (Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j))).toContinuousLinearMap
    have hLe : ∀ p : Fin (N + 1), |⟪(seq p.val).1.1, L (seq p.val).1.2⟫| ≤ ‖L‖ := fun p => by
      have hu : ‖(seq p.val).1.1‖ = 1 := by simpa [Sm, Metric.mem_sphere] using (seq p.val).2.1
      have hw : ‖(seq p.val).1.2‖ = 1 := by simpa [Sn, Metric.mem_sphere] using (seq p.val).2.2
      calc |⟪(seq p.val).1.1, L (seq p.val).1.2⟫|
          ≤ ‖(seq p.val).1.1‖ * ‖L (seq p.val).1.2‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖L‖ * ‖(seq p.val).1.2‖) := by rw [hu]; gcongr; exact L.le_opNorm _
        _ = ‖L‖ := by rw [hw]; ring
    have hMle : ‖Mfn N G‖ ≤ ‖L‖ := by
      rw [Real.norm_eq_abs, abs_le]
      change -‖L‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (N + 1) =>
          ⟪(seq p.val).1.1, L (seq p.val).1.2⟫) ∧
        Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (N + 1) =>
          ⟪(seq p.val).1.1, L (seq p.val).1.2⟫) ≤ ‖L‖
      constructor
      · have h0 := Finset.le_sup' (f := fun p : Fin (N + 1) => ⟪(seq p.val).1.1, L (seq p.val).1.2⟫)
          (Finset.mem_univ (0 : Fin (N + 1)))
        have hle0 := (abs_le.mp (hLe 0)).1
        linarith
      · exact Finset.sup'_le _ _ fun p _ => (abs_le.mp (hLe p)).2
    exact le_trans hMle (opNorm_toEuclideanLin_le_sum_abs (Matrix.of fun i j => G (i, j)))
  have hMfn_meas : ∀ N, AEStronglyMeasurable (Mfn N) (stdGaussPi (Fin m × Fin n)) := fun N => by
    refine Continuous.aestronglyMeasurable ?_
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ => ?_
    have heq : (fun G : Fin m × Fin n → ℝ =>
        ⟪(seq p.val).1.1, Matrix.toEuclideanLin (Matrix.of fun i j => G (i, j)) (seq p.val).1.2⟫) =
        fun G => ∑ i, ∑ j, ((seq p.val).1.1 i * (seq p.val).1.2 j) * G (i, j) := by
      ext G
      exact inner_toEuclideanLin_eq_sum _ _ _
    rw [heq]
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_apply (i, j))
  have htend_int := tendsto_integral_of_dominated_convergence
    (fun G => ∑ i : Fin m, ∑ j : Fin n, |G (i, j)|)
    hMfn_meas hdom_int (fun N => ae_of_all _ (hMfn_bound N))
    (ae_of_all _ hMfn_tendsto)
  exact le_of_tendsto htend_int (Eventually.of_forall hbound_N)

end OMA_mo_111827

theorem OMA.solution : type_of% @OMA.S_mo_111827.main := by
  intro Ω _ P _ m n U v E hmeas hlaw hindep i
  by_cases hm : m = 0
  · subst hm
    have hzero : ∀ ω, |sv (U + E ω) i - sv U i| = 0 := fun ω => by
      have h1 := OMA_mo_111827.abs_sv_sub_le_opNorm U (E ω) i
      have hE : (Matrix.toEuclideanLin (E ω)).toContinuousLinearMap = 0 := by
        ext x i0; exact Fin.elim0 i0
      rw [hE, norm_zero] at h1
      exact le_antisymm h1 (abs_nonneg _)
    simp_rw [hzero]
    simp only [integral_zero]
    positivity
  by_cases hn : n = 0
  · subst hn
    have hzero : ∀ ω, |sv (U + E ω) i - sv U i| = 0 := fun ω => by
      have h1 := OMA_mo_111827.abs_sv_sub_le_opNorm U (E ω) i
      have hE : (Matrix.toEuclideanLin (E ω)).toContinuousLinearMap = 0 := by
        ext x
        have hx : x = 0 := by ext j; exact Fin.elim0 j
        simp [hx]
      rw [hE, norm_zero] at h1
      exact le_antisymm h1 (abs_nonneg _)
    simp_rw [hzero]
    simp only [integral_zero]
    positivity
  by_cases hv : v = 0
  · subst hv
    have hae_ij : ∀ a b, ∀ᵐ ω ∂P, E ω a b = 0 := by
      intro a b
      have hdirac : P.map (fun ω => E ω a b) = Measure.dirac 0 := by
        simpa [gaussianReal_zero_var] using hlaw a b
      have hset : (P.map (fun ω => E ω a b)) ({(0 : ℝ)}ᶜ) = 0 := by
        rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
        simp
      rw [Measure.map_apply (hmeas a b) (measurableSet_singleton 0).compl] at hset
      rw [ae_iff]
      simpa [Set.preimage] using hset
    have hae_E : ∀ᵐ ω ∂P, E ω = 0 := by
      have hall : ∀ᵐ ω ∂P, ∀ p : Fin m × Fin n, E ω p.1 p.2 = 0 :=
        ae_all_iff.mpr fun p => hae_ij p.1 p.2
      filter_upwards [hall] with ω hω
      ext a b
      exact hω (a, b)
    have hzero : (fun ω => |sv (U + E ω) i - sv U i|) =ᵐ[P] fun _ => 0 := by
      filter_upwards [hae_E] with ω hω
      simp [hω]
    rw [integral_congr_ae hzero, integral_zero]
    simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrtv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  let G : Ω → (Fin m × Fin n → ℝ) := fun ω p => (Real.sqrt v)⁻¹ * E ω p.1 p.2
  have hG_meas_coord : ∀ p : Fin m × Fin n, Measurable (fun ω => G ω p) := fun p =>
    (hmeas p.1 p.2).const_mul _
  have hG_meas : Measurable G := measurable_pi_lambda _ hG_meas_coord
  have hG_law : ∀ p : Fin m × Fin n, P.map (fun ω => G ω p) = gaussianReal 0 1 := by
    intro p
    have hcomp : P.map (fun ω => G ω p) =
        (P.map (fun ω => E ω p.1 p.2)).map (fun x => (Real.sqrt v)⁻¹ * x) := by
      rw [Measure.map_map (by fun_prop) (hmeas p.1 p.2)]
      rfl
    rw [hcomp, hlaw p.1 p.2, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, Real.coe_nnabs,
        abs_of_pos (inv_pos.mpr hsqrtv_pos), inv_pow, Real.sq_sqrt (NNReal.coe_nonneg v)]
      exact inv_mul_cancel₀ hv_pos.ne'
  have hG_indep : iIndepFun (fun (p : Fin m × Fin n) ω => G ω p) P :=
    hindep.comp (fun _ x => (Real.sqrt v)⁻¹ * x) (fun _ => by fun_prop)
  have hG_pi : P.map G = OMA_mo_111827.stdGaussPi (Fin m × Fin n) := by
    have h := hG_indep.map_fun_eq_pi_map (fun p => (hG_meas_coord p).aemeasurable)
    simpa [OMA_mo_111827.stdGaussPi, hG_law] using h
  let opN : (Fin m × Fin n → ℝ) → ℝ := fun M =>
    ‖(Matrix.toEuclideanLin (Matrix.of fun a b => M (a, b))).toContinuousLinearMap‖
  have hopN_cont : Continuous opN := by
    let lin : (Fin m × Fin n → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
      { toFun := fun M => (Matrix.toEuclideanLin (Matrix.of fun a b => M (a, b))).toContinuousLinearMap
        map_add' := fun M1 M2 => by
          ext x a
          simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r M => by
          ext x a
          simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] }
    exact continuous_norm.comp lin.continuous_of_finiteDimensional
  have hopN_scale : ∀ ω, ‖(Matrix.toEuclideanLin (E ω)).toContinuousLinearMap‖ =
      Real.sqrt v * opN (G ω) := by
    intro ω
    have hE_eq : E ω = Real.sqrt v • Matrix.of (fun a b => G ω (a, b)) := by
      ext a b
      simp [G, smul_eq_mul, mul_inv_cancel_left₀ hsqrtv_pos.ne']
    have hlin_eq : (Matrix.toEuclideanLin (E ω)).toContinuousLinearMap =
        Real.sqrt v • (Matrix.toEuclideanLin (Matrix.of fun a b => G ω (a, b))).toContinuousLinearMap := by
      ext x a
      rw [hE_eq]
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]
    rw [hlin_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hsqrtv_pos]
  have hopN_int_pi : Integrable opN (OMA_mo_111827.stdGaussPi (Fin m × Fin n)) := by
    letI : IsProbabilityMeasure (OMA_mo_111827.stdGaussPi (Fin m × Fin n)) :=
      OMA_mo_111827.isProbabilityMeasure_stdGaussPi _
    have hdom : Integrable (fun M : Fin m × Fin n → ℝ => ∑ a : Fin m, ∑ b : Fin n, |M (a, b)|)
        (OMA_mo_111827.stdGaussPi (Fin m × Fin n)) :=
      integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
        (OMA_mo_111827.integrable_coord_stdGaussPi (a, b)).norm
    refine hdom.mono' hopN_cont.aestronglyMeasurable (ae_of_all _ fun M => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact OMA_mo_111827.opNorm_toEuclideanLin_le_sum_abs _
  have hopN_int_P : Integrable (fun ω => Real.sqrt v * opN (G ω)) P := by
    have h1 : Integrable (fun ω => opN (G ω)) P := by
      rw [← hG_pi] at hopN_int_pi
      exact (integrable_map_measure hopN_cont.aestronglyMeasurable hG_meas.aemeasurable).mp hopN_int_pi
    exact h1.const_mul (Real.sqrt v)
  have hsv_cont : Continuous (fun M : Fin m × Fin n → ℝ =>
      |sv (U + Real.sqrt v • Matrix.of fun a b => M (a, b)) i - sv U i|) := by
    refine Continuous.abs (Continuous.sub ?_ continuous_const)
    refine continuous_iff_continuousAt.mpr fun M0 => Metric.continuousAt_iff.mpr fun ε hε => ?_
    have hlin_cont : Continuous (fun M : Fin m × Fin n → ℝ =>
        Real.sqrt v • (Matrix.toEuclideanLin (Matrix.of fun a b => M (a, b))).toContinuousLinearMap) := by
      let lin : (Fin m × Fin n → ℝ) →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
        { toFun := fun M =>
            Real.sqrt v • (Matrix.toEuclideanLin (Matrix.of fun a b => M (a, b))).toContinuousLinearMap
          map_add' := fun M1 M2 => by
            ext x a
            simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, add_mul,
              Finset.sum_add_distrib, mul_add]
          map_smul' := fun r M => by
            ext x a
            simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, mul_assoc,
              Finset.mul_sum, mul_left_comm] }
      exact lin.continuous_of_finiteDimensional
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hlin_cont.continuousAt ε hε
    refine ⟨δ, hδ, fun M hM => ?_⟩
    have hdiff := hball hM
    rw [Real.dist_eq]
    have hweyl := OMA_mo_111827.abs_sv_sub_le_opNorm
      (U + Real.sqrt v • Matrix.of fun a b => M0 (a, b))
      (Real.sqrt v • Matrix.of fun a b => M (a, b) - M0 (a, b)) i
    have hadd : (U + Real.sqrt v • Matrix.of fun a b => M0 (a, b)) +
        (Real.sqrt v • Matrix.of fun a b => M (a, b) - M0 (a, b)) =
        U + Real.sqrt v • Matrix.of fun a b => M (a, b) := by
      ext a b; simp; ring
    rw [hadd] at hweyl
    have hnorm_eq : ‖(Matrix.toEuclideanLin
        (Real.sqrt v • Matrix.of fun a b => M (a, b) - M0 (a, b))).toContinuousLinearMap‖ =
        dist (Real.sqrt v • (Matrix.toEuclideanLin (Matrix.of fun a b => M (a, b))).toContinuousLinearMap)
          (Real.sqrt v • (Matrix.toEuclideanLin (Matrix.of fun a b => M0 (a, b))).toContinuousLinearMap) := by
      rw [dist_eq_norm]
      congr 1
      ext x a
      simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        PiLp.sub_apply, PiLp.smul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        WithLp.ofLp_toLp, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hnorm_eq] at hweyl
    exact lt_of_le_of_lt hweyl hdiff
  have hlhs_int : Integrable (fun ω => |sv (U + E ω) i - sv U i|) P := by
    have heq : (fun ω => |sv (U + E ω) i - sv U i|) =
        (fun M => |sv (U + Real.sqrt v • Matrix.of fun a b => M (a, b)) i - sv U i|) ∘ G := by
      ext ω
      have hE_eq : E ω = Real.sqrt v • Matrix.of (fun a b => G ω (a, b)) := by
        ext a b; simp [G, smul_eq_mul, mul_inv_cancel_left₀ hsqrtv_pos.ne']
      change |sv (U + E ω) i - sv U i| =
        |sv (U + Real.sqrt v • Matrix.of fun a b => G ω (a, b)) i - sv U i|
      rw [hE_eq]
    refine hopN_int_P.mono' (by rw [heq]; exact (hsv_cont.measurable.comp hG_meas).aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs, ← hopN_scale ω]
    exact OMA_mo_111827.abs_sv_sub_le_opNorm U (E ω) i
  calc ∫ ω, |sv (U + E ω) i - sv U i| ∂P
      ≤ ∫ ω, Real.sqrt v * opN (G ω) ∂P :=
        integral_mono hlhs_int hopN_int_P fun ω => by
          rw [← hopN_scale ω]
          exact OMA_mo_111827.abs_sv_sub_le_opNorm U (E ω) i
    _ = Real.sqrt v * ∫ ω, opN (G ω) ∂P := integral_const_mul _ _
    _ = Real.sqrt v * ∫ M, opN M ∂(OMA_mo_111827.stdGaussPi (Fin m × Fin n)) := by
        congr 1
        rw [← hG_pi, integral_map hG_meas.aemeasurable hopN_cont.aestronglyMeasurable]
    _ ≤ Real.sqrt v * (Real.sqrt m + Real.sqrt n) := by
        gcongr
        exact OMA_mo_111827.gordon_std_matrix hm_pos hn_pos
