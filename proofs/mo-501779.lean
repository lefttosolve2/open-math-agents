import OMAStatements.S_mo_501779

open OMA.S_mo_501779
open scoped BigOperators ComplexConjugate
open Matrix Complex NormedSpace
namespace OMA.aux501779

section
open scoped Matrix.Norms.L2Operator
lemma unitary_log (U : U3) : ∃ A : Mat3, A ∈ skewAdjoint Mat3 ∧ NormedSpace.exp A = U.val := by
  have hfinite : (spectrum ℂ U.val).Finite :=
    (U.val.charpoly.finite_setOfPred_isRoot U.val.charpoly_monic.ne_zero).subset
      (fun _ hx => Matrix.mem_spectrum_iff_isRoot_charpoly.mp hx)
  have hn (z : ℂ) (hz : z ∈ spectrum ℂ U.val) : ‖z‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using Unitary.spectrum_subset_circle (𝕜 := ℂ) U hz
  have hu := Unitary.mem_iff.mp U.property
  have hnormal : IsStarNormal U.val := ⟨hu.1.trans hu.2.symm⟩
  let f : C(spectrum ℂ U.val, ℂ) := ⟨fun z => Complex.log z, (hfinite.continuousOn Complex.log).domRestrict⟩
  let F : C(spectrum ℂ U.val, ℂ) →⋆ₐ[ℂ] Mat3 := cfcHom hnormal
  refine ⟨F f, ?_, ?_⟩
  · change star (F f) = -(F f)
    rw [← map_star, ← map_neg]
    congr 1
    ext z
    have hr : (Complex.log (z : ℂ)).re = 0 := by rw [Complex.log_re, hn z z.property, Real.log_one]
    change star (Complex.log (z : ℂ)) = -(Complex.log (z : ℂ))
    apply Complex.ext <;> simp [hr]
  · rw [← NormedSpace.map_exp F (cfcHom_continuous hnormal)]
    have hf : NormedSpace.exp f = ⟨fun z => (z : ℂ), continuous_subtype_val⟩ := by
      ext z
      change ContinuousMap.evalAlgHom ℂ ℂ z (NormedSpace.exp f) = (z : ℂ)
      have hc : Continuous (ContinuousMap.evalAlgHom ℂ ℂ z) := continuous_eval_const z
      rw [NormedSpace.map_exp _ hc, ← Complex.exp_eq_exp_ℂ]
      change cexp (log (z : ℂ)) = z
      exact Complex.exp_log (norm_ne_zero_iff.mp (by rw [hn z z.property]; norm_num))
    rw [hf]
    exact cfcHom_id hnormal
end

open scoped Matrix.Norms.Frobenius
@[simp] lemma uu (U : U3) : U.val * U.valᴴ = 1 := (Unitary.mem_iff.mp U.property).2
@[simp] lemma u'u (U : U3) : U.valᴴ * U.val = 1 := (Unitary.mem_iff.mp U.property).1
lemma norm_sq_entries (A : Mat3) : ‖A‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ 2 := by
  have hs : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ 2 := by positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.sq_sqrt hs]
lemma norm_sq_trace (A : Mat3) : (‖A‖ : ℂ)^2 = trace (A * Aᴴ) := by
  rw [← Complex.ofReal_pow, norm_sq_entries]
  simp only [Complex.ofReal_sum, trace, diag_apply, mul_apply, conjTranspose_apply]
  congr 1
  funext i
  congr 1
  funext j
  change (↑(‖A i j‖ ^ 2) : ℂ) = A i j * conj (A i j)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
lemma norm_mulU (A : Mat3) (U : U3) : ‖A * U.val‖ = ‖A‖ := by
  have h : ((‖A * U.val‖ : ℂ) ^ 2) = (‖A‖ : ℂ) ^ 2 := by
    rw [norm_sq_trace, norm_sq_trace, Matrix.conjTranspose_mul, mul_assoc A, ← mul_assoc U.val, uu, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)
lemma norm_Umul (A : Mat3) (U : U3) : ‖U.val * A‖ = ‖A‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_mul]
  change ‖Aᴴ * (U⁻¹).val‖ = ‖A‖
  rw [norm_mulU, Matrix.frobenius_norm_conjTranspose]
noncomputable def rot (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)
@[simp] lemma rot_zero : rot 0 = 1 := by simp [rot]
lemma rot_add (s t : ℝ) : rot (s+t) = rot s * rot t := by simp [rot, add_mul, Complex.exp_add]
lemma rot_ne (t : ℝ) : rot t ≠ 0 := Complex.exp_ne_zero _
lemma rot_norm (t : ℝ) : ‖rot t‖ = 1 := by simp [rot, Complex.norm_exp]
lemma rot_neg (x : ℝ) : rot (-x) = (rot x)⁻¹ := by simp [rot, neg_mul, Complex.exp_neg]
lemma rot_nat (x : ℝ) (n : ℕ) : rot (n*x) = rot x ^ n := by simp [rot, mul_assoc, Complex.exp_nat_mul]
lemma rot_sum (a : Fin 3 → ℝ) : rot (∑ i, a i) = ∏ i, rot (a i) := by
  simp [rot, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
lemma rot_eq_one (t : ℝ) : rot t = 1 ↔ ∃ n : ℤ, t = n * (2 * Real.pi) := by
  rw [rot, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hi := congrArg Complex.im hn
    simp [mul_assoc] at hi
    linarith
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩
lemma smallsum {s : ℝ} (hs : |s| < 2 * Real.pi) (h : rot s = 1) : s = 0 := by
  obtain ⟨n, hn⟩ := (rot_eq_one s).mp h
  have hp : 0 < 2 * Real.pi := by positivity
  rw [hn, abs_mul, abs_of_pos hp] at hs
  have hm : |(n : ℝ)| < 1 := by
    by_contra! hh
    exact (not_lt_of_ge (by nlinarith [mul_nonneg (sub_nonneg.mpr hh) hp.le] : 2*Real.pi ≤ _)) hs
  have hb := abs_lt.mp hm
  have hl : (-1 : ℤ) < n := by exact_mod_cast hb.1
  have hu : n < (1 : ℤ) := by exact_mod_cast hb.2
  have : n = 0 := by omega
  simp [hn, this]
lemma rot_sub (x y : ℝ) : rot (x-y) * rot y = rot x := by rw [← rot_add, sub_add_cancel]
lemma rot_inj {a b : ℝ} (h : rot a = rot b) (hab : |a-b| < 2 * Real.pi) : a = b := by
  have H : rot (a-b) = 1 := by
    apply mul_right_cancel₀ (rot_ne b)
    rw [rot_sub, one_mul, h]
  exact sub_eq_zero.mp (smallsum hab H)
lemma rot_arg {z : ℂ} (hz : ‖z‖ = 1) : rot z.arg = z := by
  simpa [hz, rot] using Complex.norm_mul_exp_arg_mul_I z

noncomputable def logDiag (U : U3) (a : Fin 3 → ℝ) : Mat3 :=
  U.val * diagonal (fun i => (a i : ℂ) * I) * U.valᴴ
noncomputable def expDiag (U : U3) (a : Fin 3 → ℝ) : Mat3 :=
  U.val * diagonal (fun i => rot (a i)) * U.valᴴ
lemma skew_diag (U : U3) (a : Fin 3 → ℝ) : logDiag U a ∈ skewAdjoint Mat3 := by
  change (logDiag U a)ᴴ = -(logDiag U a)
  have hh : (diagonal (fun i => (a i : ℂ) * I))ᴴ = -(diagonal (fun i => (a i : ℂ) * I)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp
    · simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  simp only [logDiag, conjTranspose_mul, conjTranspose_conjTranspose, hh, Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
lemma tr_diag (U : U3) (a : Fin 3 → ℝ) : trace (logDiag U a) = 0 ↔ ∑ i, a i = 0 := by
  rw [logDiag, trace_mul_comm, ← mul_assoc, u'u, one_mul, trace_diagonal, ← Finset.sum_mul,
    ← Complex.ofReal_sum, mul_eq_zero]
  simp only [Complex.I_ne_zero, or_false, Complex.ofReal_eq_zero]
lemma exp_logDiag (U : U3) (a : Fin 3 → ℝ) : NormedSpace.exp (logDiag U a) = expDiag U a := by
  let u := Unitary.toUnits U
  change NormedSpace.exp (u.val * diagonal _ * u⁻¹.val) = u.val * diagonal _ * u⁻¹.val
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def]
  simp only [rot, Complex.exp_eq_exp_ℂ]
lemma det_expDiag (U : U3) (a : Fin 3 → ℝ) : det (expDiag U a) = rot (∑ i, a i) := by
  have hu := congrArg det (uu U)
  rw [det_mul, det_one] at hu
  rw [expDiag, det_mul, det_mul, det_diagonal, mul_right_comm, hu, one_mul, rot_sum]
lemma skew_decomp {A : Mat3} (hA : A ∈ skewAdjoint Mat3) : ∃ (U : U3) (a : Fin 3 → ℝ), A = logDiag U a := by
  have hh : ((-I) • A).IsHermitian := by
    change ((-I) • A)ᴴ = (-I) • A
    rw [Matrix.conjTranspose_smul]
    have hs : Aᴴ = -A := hA
    rw [hs]
    simp
  refine ⟨hh.eigenvectorUnitary, hh.eigenvalues, ?_⟩
  have ht := hh.spectral_theorem
  change (-I) • A = hh.eigenvectorUnitary.val * diagonal _ * hh.eigenvectorUnitary.valᴴ at ht
  have he := congrArg (I • ·) ht
  rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul] at he
  have ed : (I • (RCLike.ofReal ∘ hh.eigenvalues) : Fin 3 → ℂ) =
      (fun i => (hh.eigenvalues i : ℂ) * I) := by funext i; exact mul_comm _ _
  rw [ed] at he
  exact he
lemma unitary_decomp (W : U3) : ∃ U a, W.val = expDiag U a := by
  obtain ⟨A, hA, h⟩ := unitary_log W
  obtain ⟨U, a, rfl⟩ := skew_decomp hA
  exact ⟨U, a, h.symm.trans (exp_logDiag U a)⟩
noncomputable def aNorm (a : Fin 3 → ℝ) := ‖WithLp.toLp 2 a‖
lemma aNorm_sq (a : Fin 3 → ℝ) : aNorm a ^ 2 = ∑ i, (a i)^2 := by
  unfold aNorm
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖a i‖))]
  simp [Real.norm_eq_abs, sq_abs]
lemma norm_diag (U : U3) (a : Fin 3 → ℝ) : ‖logDiag U a‖ = aNorm a := by
  change ‖U.val * diagonal _ * (U⁻¹).val‖ = _
  rw [norm_mulU, norm_Umul, Matrix.frobenius_norm_diagonal, aNorm, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp
lemma aNorm_perm (a : Fin 3 → ℝ) (e : Equiv.Perm (Fin 3)) : aNorm (a ∘ e) = aNorm a := by
  have h : aNorm (a ∘ e)^2 = aNorm a^2 := by
    rw [aNorm_sq, aNorm_sq]
    exact Equiv.sum_comp e (fun i => a i ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
abbrev Logs (M : Mat3) : Set Mat3 := {A | A ∈ skewAdjoint Mat3 ∧ trace A = 0 ∧ NormedSpace.exp A = M}
noncomputable def d (M : Mat3) := sInf (norm '' Logs M)
lemma lower (M : Mat3) (A : Mat3) (ha : A ∈ Logs M) : d M ≤ ‖A‖ :=
  csInf_le ⟨0, by rintro x ⟨B, _, rfl⟩; exact norm_nonneg _⟩ ⟨A, ha, rfl⟩
lemma logs_diag (U : U3) (a : Fin 3 → ℝ) (h : ∑ i, a i = 0) : logDiag U a ∈ Logs (expDiag U a) :=
  ⟨skew_diag U a, (tr_diag U a).mpr h, exp_logDiag U a⟩
lemma asU (W : SU3) : W.val ∈ Matrix.unitaryGroup (Fin 3) ℂ := (mem_specialUnitaryGroup_iff.mp W.property).1
lemma tr0_exists (W : SU3) : (Logs W.val).Nonempty := by
  obtain ⟨U, a, ha⟩ := unitary_decomp ⟨W.val, asU W⟩
  have hA : W.val = expDiag U a := ha
  have hr : rot (∑ i, a i) = 1 := by rw [← det_expDiag U a, ← hA]; exact (mem_specialUnitaryGroup_iff.mp W.property).2
  let b (i : Fin 3) := a i - if i = 0 then ∑ j, a j else 0
  have hb : ∑ i, b i = 0 := by simp [b, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hh : (fun i => rot (b i)) = fun i => rot (a i) := by
    funext i
    have he := rot_sub (a i) (if i = 0 then ∑ j, a j else 0)
    by_cases hi : i = 0 <;> simpa [b, hi, hr] using he
  have he : expDiag U b = W.val := by rw [hA]; unfold expDiag; rw [hh]
  exact ⟨logDiag U b, he ▸ logs_diag U b hb⟩
lemma expSU (A : Mat3) (hA : A ∈ skewAdjoint Mat3) (ht : trace A = 0) :
    NormedSpace.exp A ∈ specialUnitaryGroup (Fin 3) ℂ := by
  apply mem_specialUnitaryGroup_iff.mpr
  refine ⟨NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hA, ?_⟩
  obtain ⟨U, a, rfl⟩ := skew_decomp hA
  rw [exp_logDiag, det_expDiag, (tr_diag _ _).mp ht, rot_zero]
lemma dmin (W : SU3) : ∃ A ∈ Logs W.val, d W.val = ‖A‖ := by
  obtain ⟨A, hA⟩ := tr0_exists W
  have hclosed : IsClosed (Logs W.val) := by
    have h1 : IsClosed {A : Mat3 | A ∈ skewAdjoint Mat3} := by
      change IsClosed {A : Mat3 | Aᴴ = -A}
      exact isClosed_eq continuous_star continuous_neg
    have h2 : IsClosed {A : Mat3 | trace A = 0} := isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {A : Mat3 | NormedSpace.exp A = W.val} := isClosed_eq NormedSpace.exp_continuous continuous_const
    exact h1.inter (h2.inter h3)
  let S := Metric.closedBall (0 : Mat3) ‖A‖ ∩ Logs W.val
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right hclosed
  have hS' : S.Nonempty := ⟨A, by simp [S, hA]⟩
  obtain ⟨B, hB, hb⟩ := hS.exists_isMinOn hS' continuous_norm.continuousOn
  refine ⟨B, hB.2, le_antisymm (lower _ _ hB.2) ?_⟩
  apply le_csInf (Set.Nonempty.image _ ⟨A, hA⟩)
  rintro r ⟨C, hC, rfl⟩
  by_cases hh : ‖C‖ ≤ ‖A‖
  · exact hb ⟨by simpa using hh, hC⟩
  · exact (by simpa using hB.1 : ‖B‖ ≤ ‖A‖).trans (le_of_not_ge hh)

lemma weighted_perm (W : Matrix (Fin 3) (Fin 3) ℝ) (hW : W ∈ doublyStochastic ℝ (Fin 3))
    (F : Fin 3 → Fin 3 → ℝ) : ∃ e : Equiv.Perm (Fin 3),
    ∑ i, F i (e i) ≤ ∑ i, ∑ j, W i j * F i j := by
  classical
  obtain ⟨w, hw, hw1, hwe⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hW
  obtain ⟨e, he⟩ := Finite.exists_min (fun e : Equiv.Perm (Fin 3) => ∑ i, F i (e i))
  refine ⟨e, ?_⟩
  calc
    _ = ∑ s, w s * ∑ i, F i (e i) := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ s, w s * ∑ i, F i (s i) := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (he s) (hw s)
    _ = _ := by
      rw [← hwe]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hp : (s.permMatrix ℝ *ᵥ F i) i = F i (s i) := congrFun (Matrix.permMatrix_mulVec s) i
      simpa only [Matrix.mulVec, dotProduct] using hp.symm
lemma norms_doublyStochastic (W : U3) :
    (Matrix.of fun i j => ‖W.val i j‖ ^ 2) ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic]
  refine ⟨fun i j => sq_nonneg _, ?_, ?_⟩
  · funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one]
    have h := congrArg (fun M : Mat3 => M i i) (uu W)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have e (j : Fin 3) : W.val i j * star (W.val i j) = (↑(‖W.val i j‖ ^ 2) : ℂ) := by
      change _ * conj _ = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [e, ← Complex.ofReal_sum] at h
    exact_mod_cast h
  · funext i
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.one_apply, one_mul]
    have h := congrArg (fun M : Mat3 => M i i) (u'u W)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    have e (j : Fin 3) : star (W.val j i) * W.val j i = (↑(‖W.val j i‖ ^ 2) : ℂ) := by
      change conj _ * _ = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [e, ← Complex.ofReal_sum] at h
    exact_mod_cast h
lemma matching (U V : U3) (a b : Fin 3 → ℝ) :
    ∃ e : Equiv.Perm (Fin 3), ∑ i, ‖rot (a i) - rot (b (e i))‖ ^ 2 ≤ ‖expDiag U a - expDiag V b‖ ^ 2 := by
  let W := U⁻¹ * V
  obtain ⟨e, he⟩ := weighted_perm _ (norms_doublyStochastic W) (fun i j => ‖rot (a i) - rot (b j)‖ ^ 2)
  refine ⟨e, he.trans_eq ?_⟩
  let D := expDiag U a - expDiag V b
  let L := diagonal (fun i => rot (a i))
  let R := diagonal (fun i => rot (b i))
  have heq : U.valᴴ * D * V.val = L * W.val - W.val * R := by
    change U.valᴴ * (U.val * L * U.valᴴ - V.val * R * V.valᴴ) * V.val = _
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : U.valᴴ * (U.val * L * U.valᴴ) * V.val = L * W.val := by
      calc
        _ = (U.valᴴ * U.val) * L * (U.valᴴ * V.val) := by noncomm_ring
        _ = _ := by rw [u'u, one_mul]; rfl
    have h2 : U.valᴴ * (V.val * R * V.valᴴ) * V.val = W.val * R := by
      calc
        _ = (U.valᴴ * V.val) * R * (V.valᴴ * V.val) := by noncomm_ring
        _ = _ := by rw [u'u, mul_one]; rfl
    rw [h1, h2]
  calc
    _ = ‖L * W.val - W.val * R‖ ^ 2 := by
      rw [norm_sq_entries]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      simp only [L, R, Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [mul_comm (W.val i j) (rot (b j)), ← sub_mul, norm_mul, mul_pow, mul_comm]
    _ = ‖D‖ ^ 2 := by
      rw [← heq, norm_mulU]
      change ‖(U⁻¹).val * D‖ ^ 2 = ‖D‖ ^ 2
      rw [norm_Umul]
lemma rot_diff_lift (k : ℝ) (hk : 1 < k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, ‖rot x - rot y‖ < δ →
      ∃ t : ℝ, rot (x + t) = rot y ∧ |t| ≤ k * ‖rot x - rot y‖ := by
  have hd : HasDerivAt Complex.log 1 1 := by
    simpa using (Complex.hasDerivAt_log (z := 1) (by simp [Complex.slitPlane]))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp ((hasDerivAt_iff_isLittleO.mp hd).def (show 0 < k - 1 by linarith))
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  let z := rot y / rot x
  have hz : ‖z‖ = 1 := by simp [z, rot_norm]
  have hb : ‖z - 1‖ = ‖rot x - rot y‖ := by
    have hn := rot_ne x
    have heq : z - 1 = (rot y - rot x) / rot x := by dsimp [z]; field_simp
    simp [heq, rot_norm, norm_sub_rev]
  refine ⟨z.arg, ?_, ?_⟩
  · rw [rot_add, rot_arg hz, mul_comm]
    exact div_mul_cancel₀ _ (rot_ne x)
  · have H := h (y := z) (by rwa [dist_eq_norm, hb])
    simp only [Complex.log_one, sub_zero, smul_eq_mul, mul_one, hb] at H
    have hlog : ‖Complex.log z‖ ≤ k * ‖z - 1‖ := by
      calc
        _ = ‖(Complex.log z - (z - 1)) + (z - 1)‖ := by rw [sub_add_cancel]
        _ ≤ ‖Complex.log z - (z - 1)‖ + ‖z - 1‖ := norm_add_le _ _
        _ ≤ _ := by rw [hb]; linarith
    rw [← hb, ← Complex.log_im]
    exact (Complex.abs_im_le_norm _).trans hlog
lemma exp_local_norm (k : ℝ) (hk : 1 < k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Mat3, ‖A‖ < δ → ‖NormedSpace.exp A - 1‖ ≤ k * ‖A‖ := by
  have hd : HasFDerivAt (NormedSpace.exp : Mat3 → Mat3) (1 : Mat3 →L[ℝ] Mat3) 0 := hasFDerivAt_exp_zero
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp ((hasFDerivAt_iff_isLittleO.mp hd).def (show 0 < k - 1 by linarith))
  refine ⟨δ, hδ, fun A hA => ?_⟩
  have H := h (y := A) (by rwa [dist_zero_right])
  simp only [NormedSpace.exp_zero, sub_zero] at H
  change ‖NormedSpace.exp A - 1 - A‖ ≤ (k - 1) * ‖A‖ at H
  calc
    _ = ‖(NormedSpace.exp A - 1 - A) + A‖ := by rw [sub_add_cancel]
    _ ≤ ‖NormedSpace.exp A - 1 - A‖ + ‖A‖ := norm_add_le _ _
    _ ≤ _ := by linarith
lemma near_log (k : ℝ) (hk : 1 < k) : ∃ δ : ℝ, 0 < δ ∧ ∀ (X Y : SU3) (A : Mat3), A ∈ Logs X.val →
      ‖X.val-Y.val‖ < δ → ∃ B ∈ Logs Y.val, ‖B‖ ≤ ‖A‖ + k * ‖X.val-Y.val‖ := by
  classical
  obtain ⟨ε, hε, hsmall⟩ := rot_diff_lift k hk
  have hk0 : 0 < k := by linarith
  let δ := min ε (2*Real.pi/(3*k))
  refine ⟨δ, lt_min hε (by positivity), ?_⟩
  intro X Y A hA hd
  let D := ‖X.val-Y.val‖
  have hδ : D < ε := hd.trans_le (min_le_left _ _)
  have hπ : 3*k*D < 2*Real.pi := by
    have h := (lt_div_iff₀ (show 0 < 3*k by positivity)).mp (hd.trans_le (min_le_right _ _))
    linarith [mul_comm D (3*k)]
  obtain ⟨U, a, rfl⟩ := skew_decomp hA.1
  obtain ⟨V, b, hb'⟩ := unitary_decomp ⟨Y.val, asU Y⟩
  have hb : Y.val = expDiag V b := hb'
  have hX := (exp_logDiag U a).symm.trans hA.2.2
  have ha := (tr_diag U a).mp hA.2.1
  have hdet : rot (∑ i, b i) = 1 := by rw [← det_expDiag V b, ← hb]; exact (mem_specialUnitaryGroup_iff.mp Y.property).2
  obtain ⟨e, hem⟩ := matching U V a b
  rw [hX, ← hb] at hem
  let L := a ∘ e.symm
  let ds (i : Fin 3) := ‖rot (L i) - rot (b i)‖
  have hds : ∑ i, ds i ^ 2 ≤ D ^ 2 := by
    rw [← Equiv.sum_comp e (fun i => ds i ^ 2)]
    simpa [L, ds, Function.comp_def] using hem
  have hle (i : Fin 3) : ds i ≤ D := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (ds j)) (Finset.mem_univ i)).trans hds
  have hloc (i : Fin 3) := hsmall (L i) (b i) ((hle i).trans_lt hδ)
  choose t ht htd using hloc
  let B := fun i => L i + t i
  have hB : ∑ i, B i = 0 := by
    have htπ : |∑ i, t i| < 2*Real.pi := by
      calc
        _ ≤ ∑ i, |t i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin 3, k*D := Finset.sum_le_sum fun i _ => (htd i).trans (mul_le_mul_of_nonneg_left (hle i) hk0.le)
        _ < _ := by simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hπ
    have ha' : ∑ i, L i = 0 := (Equiv.sum_comp e.symm a).trans ha
    have hsum : ∑ i, B i = ∑ i, t i := by simp [B, Finset.sum_add_distrib, ha']
    have hr : rot (∑ i, B i) = 1 := by rw [rot_sum, Finset.prod_congr rfl (fun i _ => ht i), ← rot_sum, hdet]
    rw [hsum] at hr ⊢
    exact smallsum htπ hr
  have htn : aNorm t ≤ k*D := by
    have hs : aNorm t ^ 2 ≤ (k*D)^2 := by
      rw [aNorm_sq, mul_pow]
      calc
        _ ≤ ∑ i, (k * ds i)^2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs (t i)]
          exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hk0.le (norm_nonneg _))).mpr (htd i)
        _ = k^2 * ∑ i, ds i^2 := by simp only [mul_pow, Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hds (sq_nonneg k)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk0.le (norm_nonneg _))).mp hs
  have hh : expDiag V B = Y.val := by
    rw [hb]
    unfold expDiag
    rw [show (fun i => rot (B i)) = (fun i => rot (b i)) from funext ht]
  refine ⟨logDiag V B, hh ▸ logs_diag V B hB, ?_⟩
  rw [norm_diag, norm_diag]
  exact (norm_add_le (WithLp.toLp 2 L) (WithLp.toLp 2 t)).trans (add_le_add (aNorm_perm a e.symm).le htn)
lemma dtri (U V : SU3) : d (U*V).val ≤ d U.val + d V.val := by
  obtain ⟨A, hA, hAn⟩ := dmin U
  obtain ⟨B, hB, hBn⟩ := dmin V
  have H (k : ℝ) (hk : 1 < k) : d (U*V).val ≤ ‖A‖ + k*k*‖B‖ := by
    obtain ⟨δ, hδ, hloc⟩ := exp_local_norm k hk
    obtain ⟨ε, hε, hnear⟩ := near_log k hk
    obtain ⟨n, hn⟩ := exists_nat_gt (max (‖B‖ / δ) (k*‖B‖ / ε) + 1)
    have hn0 : 0 < (n : ℝ) := by
      linarith [le_max_left (‖B‖ / δ) (k*‖B‖ / ε), div_nonneg (norm_nonneg B) hδ.le]
    let b := (n : ℝ)⁻¹ • B
    have hbn : ‖b‖ = ‖B‖ / n := by simp [b, norm_smul, div_eq_mul_inv, mul_comm]
    have hk0 : 0 < k := by linarith
    have hbnδ : ‖b‖ < δ := by
      rw [hbn, div_lt_iff₀ hn0, mul_comm δ, ← div_lt_iff₀ hδ]
      linarith [le_max_left (‖B‖ / δ) (k*‖B‖ / ε)]
    have hknε : k*‖b‖ < ε := by
      rw [hbn, ← mul_div_assoc, div_lt_iff₀ hn0, mul_comm ε, ← div_lt_iff₀ hε]
      linarith [le_max_right (‖B‖ / δ) (k*‖B‖ / ε)]
    have hbsk : b ∈ skewAdjoint Mat3 := by
      change star b = -b
      have hb' : star B = -B := hB.1
      simp [b, star_smul, hb']
    have hbt : trace b = 0 := by simp [b, trace_smul, hB.2.1]
    let E : SU3 := ⟨NormedSpace.exp b, expSU b hbsk hbt⟩
    have hd (m : ℕ) : ‖(U*E^m).val - (U*E^(m+1)).val‖ = ‖NormedSpace.exp b - 1‖ := by
      rw [pow_succ, ← mul_assoc]
      let X := U * E^m
      change ‖X.val - X.val * NormedSpace.exp b‖ = _
      calc
        _ = ‖X.val * (NormedSpace.exp b - 1)‖ := by rw [Matrix.mul_sub, mul_one, norm_sub_rev]
        _ = _ := norm_Umul _ ⟨X.val, asU X⟩
    have hiter (m : ℕ) : ∃ C ∈ Logs (U*E^m).val, ‖C‖ ≤ ‖A‖ + (m : ℝ)*(k*k*‖b‖) := by
      induction m with
      | zero => exact ⟨A, by simpa using hA, by simp⟩
      | succ m ih =>
        obtain ⟨C, hC, hCn⟩ := ih
        have hh := hloc b hbnδ
        obtain ⟨D, hD, hDn⟩ := hnear (U*E^m) (U*E^(m+1)) C hC (by rw [hd]; exact hh.trans_lt hknε)
        refine ⟨D, hD, ?_⟩
        rw [hd] at hDn
        push_cast
        have hh' := mul_le_mul_of_nonneg_left hh hk0.le
        linarith
    have hpow : E^n = V := by
      apply Subtype.ext
      change NormedSpace.exp b ^ n = V.val
      rw [← Matrix.exp_nsmul]
      have hh : n • b = B := by
        change n • ((n : ℝ)⁻¹ • B) = B
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
      rw [hh, hB.2.2]
    obtain ⟨C, hC, hCn⟩ := hiter n
    rw [hpow] at hC
    refine (lower _ C hC).trans (hCn.trans_eq ?_)
    rw [hbn]
    field_simp
  rw [hAn, hBn]
  have hc : Continuous (fun k : ℝ => ‖A‖ + k*k*‖B‖) := by fun_prop
  have hm : (1 : ℝ) ∈ closure (Set.Ioi 1) := by simp [closure_Ioi]
  have hcl : IsClosed {k : ℝ | d (U*V).val ≤ ‖A‖ + k*k*‖B‖} := isClosed_le continuous_const hc
  have hfin := hcl.closure_subset_iff.mpr (fun k hk => H k hk) hm
  simpa using hfin
lemma d_inv (X : SU3) : d X⁻¹.val = d X.val := by
  have H (W : SU3) : d W⁻¹.val ≤ d W.val := by
    obtain ⟨A, hA, hAn⟩ := dmin W
    have hB : -A ∈ Logs W⁻¹.val := by
      refine ⟨neg_mem hA.1, by simp [trace_neg, hA.2.1], ?_⟩
      have hsk : Aᴴ = -A := hA.1
      rw [← hsk, Matrix.exp_conjTranspose, hA.2.2]
      rfl
    simpa [hAn] using lower _ (-A) hB
  exact le_antisymm (H X) (by simpa using H X⁻¹)
lemma d_sym (X Y : SU3) : d (X⁻¹*Y).val = d (Y⁻¹*X).val := by
  simpa using d_inv (Y⁻¹*X)
lemma su_scale (c : ℝ) (hc : 0 < c) (x y : SU3) : su3Dist c x y = c * d (x⁻¹*y).val := by
  obtain ⟨A, hA, hAn⟩ := dmin (x⁻¹*y)
  have he : (x⁻¹*y).val = x.valᴴ * y.val := rfl
  unfold su3Dist
  let S : Set ℝ := {r | ∃ A : Mat3, A ∈ skewAdjoint Mat3 ∧ trace A = 0 ∧ NormedSpace.exp A = x.valᴴ * y.val ∧ r = c * ‖A‖}
  change sInf S = _
  have hl : BddBelow S := ⟨0, by rintro r ⟨B, _, _, _, rfl⟩; positivity⟩
  have hm : c * d (x⁻¹*y).val ∈ S := ⟨A, hA.1, hA.2.1, hA.2.2.trans he, by rw [hAn]⟩
  refine le_antisymm (csInf_le hl hm) (le_csInf ⟨_, hm⟩ ?_)
  rintro r ⟨B, hB, hBt, hBe, rfl⟩
  exact mul_le_mul_of_nonneg_left (lower _ B ⟨hB, hBt, hBe.trans he.symm⟩) hc.le
lemma d_radial (P X : SU3) (A : Mat3) (hA : A ∈ Logs (P⁻¹*X).val)
    (hAn : d (P⁻¹*X).val = ‖A‖) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ∃ Y : SU3, Y.val = P.val * NormedSpace.exp (t • A) ∧
      ∀ Q : SU3, d (X⁻¹*P).val ≤ d (X⁻¹*Q).val → d (Y⁻¹*P).val ≤ d (Y⁻¹*Q).val := by
  have hsk (s : ℝ) : s • A ∈ skewAdjoint Mat3 := by
    change star (s • A) = -(s • A)
    have H : star A = -A := hA.1
    rw [star_smul, star_trivial, H, smul_neg]
  have htr (s : ℝ) : trace (s • A) = 0 := by simp [trace_smul, hA.2.1]
  let E (s : ℝ) : SU3 := ⟨NormedSpace.exp (s • A), expSU _ (hsk s) (htr s)⟩
  have hE (s r : ℝ) : E (s+r) = E s * E r := by
    apply Subtype.ext
    change NormedSpace.exp ((s+r) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (r • A)
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right r)
  have he : E 1 = P⁻¹*X := by apply Subtype.ext; change NormedSpace.exp ((1:ℝ) • A) = _; simpa using hA.2.2
  have hEt : E (1-t) = (E t)⁻¹ * (P⁻¹*X) := by
    have h := hE t (1-t)
    rw [show t+(1-t) = 1 by ring, he] at h
    rw [h, inv_mul_cancel_left]
  let Y := P * E t
  refine ⟨Y, rfl, ?_⟩
  intro Q hQ
  have htlog : d (P⁻¹*Y).val ≤ t*‖A‖ := by
    have h : P⁻¹*Y = E t := by simp [Y]
    rw [h]
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] using lower (E t).val (t • A) ⟨hsk t, htr t, rfl⟩
  have hcross : d (Y⁻¹*X).val ≤ (1-t)*‖A‖ := by
    have h : Y⁻¹*X = E (1-t) := by rw [hEt]; simp [Y, mul_assoc]
    rw [h]
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
      lower (E (1-t)).val ((1-t) • A) ⟨hsk (1-t), htr (1-t), rfl⟩
  have hq := dtri (X⁻¹*Y) (Y⁻¹*Q)
  rw [mul_assoc, mul_inv_cancel_left] at hq
  rw [d_sym X P, hAn] at hQ
  rw [d_sym Y P]
  rw [d_sym X Y] at hq
  linarith

set_option maxHeartbeats 1000000 in
lemma three_cubes (a : Fin 3 → ℂ) (hc : ∀ i, (a i)^3 = 1) (hm : ∏ i, a i = 1) :
    (∀ i, a i = a 0) ∨ Function.Injective a := by
  have H (x y : ℂ) (hx : x^3 = 1) (hp : x*x*y = 1) : y = x := by
    have hn : x*x ≠ 0 := by
      intro hh
      have he : x^3 = 0 := by linear_combination x*hh
      rw [hx] at he; exact one_ne_zero he
    apply mul_left_cancel₀ hn
    linear_combination hp - hx
  rw [Fin.prod_univ_three] at hm
  by_cases h01 : a 0 = a 1
  · left
    have h02 : a 2 = a 0 := H _ _ (hc 0) (by rw [← h01] at hm; exact hm)
    intro i; fin_cases i <;> simp_all
  by_cases h02 : a 0 = a 2
  · left
    have h10 : a 1 = a 0 := H _ _ (hc 0) (by rw [← h02] at hm; linear_combination hm)
    intro i; fin_cases i <;> simp_all
  by_cases h12 : a 1 = a 2
  · left
    have h01' : a 0 = a 1 := H _ _ (hc 1) (by rw [← h12] at hm; linear_combination hm)
    intro i; fin_cases i <;> simp_all
  · right
    intro i j hij
    fin_cases i
    · fin_cases j
      · rfl
      · exact (h01 hij).elim
      · exact (h02 hij).elim
    · fin_cases j
      · exact (h01 hij.symm).elim
      · rfl
      · exact (h12 hij).elim
    · fin_cases j
      · exact (h02 hij.symm).elim
      · exact (h12 hij.symm).elim
      · rfl
lemma commute_diagonal (z : Fin 3 → ℂ) (hz : Function.Injective z) (A : Mat3)
    (hA : Commute (diagonal z) A) : A = diagonal A.diag := by
  ext i j
  by_cases h : i = j
  · subst j; simp
  · rw [diagonal_apply_ne _ h]
    have hh := congrArg (fun B : Mat3 => B i j) hA.eq
    simp only [diagonal_mul, mul_diagonal] at hh
    have hh' : (z i - z j) * A i j = 0 := by linear_combination hh
    exact (mul_eq_zero.mp hh').resolve_left (sub_ne_zero.mpr (fun h' => h (hz h')))
lemma center_cubic_scalar (H : Subgroup U3) (hH : IsEmbeddedValentiner H) :
    ∃ (g : H) (z : ℂ), g.val.val = z • (1 : Mat3) ∧ z^3 = 1 ∧ z ≠ 1 := by
  classical
  obtain ⟨hSU, hP, π, _, hctr, hcard⟩ := hH
  have hnt : Nontrivial ↥(π.ker) := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hs
    letI : Unique ↥(π.ker) := uniqueOfSubsingleton 1
    rw [Nat.card_unique] at hcard
    omega
  obtain ⟨k, hk⟩ := exists_ne (1 : ↥(π.ker))
  let g : H := k.val
  have hg : g ≠ 1 := fun h => hk (Subtype.ext h)
  have hg3 : g^3 = 1 := by
    have h := @pow_card_eq_one' ↥(π.ker) _ k
    rw [hcard] at h
    exact congrArg Subtype.val h
  have hgC : g ∈ Subgroup.center ↥H := hctr k.property
  obtain ⟨V, a, hz'⟩ := unitary_decomp g.val
  let z (i : Fin 3) := rot (a i)
  have hz : g.val.val = V.val * diagonal z * V.valᴴ := hz'
  let e := Unitary.conjStarAlgAut ℂ Mat3 V
  have he : e (diagonal z) = g.val.val := hz.symm
  have hzc : (diagonal z)^3 = (1 : Mat3) := by
    apply e.injective
    simp only [map_pow, map_one]
    change e (diagonal z)^3 = 1
    rw [he]
    exact congrArg (fun x : H => x.val.val) hg3
  have hzi (i : Fin 3) : (z i)^3 = 1 := by
    simpa [Matrix.diagonal_pow] using congrArg (fun A : Mat3 => A i i) hzc
  have hd : ∏ i, z i = 1 := by
    have hdet : g.val.val.det = 1 := (mem_specialUnitaryGroup_iff.mp (hSU g)).2
    have hV := congrArg det (uu V)
    rw [det_mul, det_one] at hV
    rw [hz, det_mul, det_mul, det_diagonal, mul_right_comm, hV, one_mul] at hdet
    exact hdet
  rcases three_cubes z hzi hd with hs | hi
  · have hh : diagonal z = z 0 • (1 : Mat3) := by
      ext i j
      by_cases h : i = j
      · subst j; simp [hs]
      · simp [diagonal_apply_ne _ h, one_apply_ne h]
    have H : g.val.val = z 0 • (1 : Mat3) := by rw [← he, hh, map_smul, map_one]
    refine ⟨g, z 0, H, hzi 0, ?_⟩
    intro h
    apply hg
    apply Subtype.ext
    apply Subtype.ext
    rw [H, h, one_smul]
    rfl
  · have hd' (x : H) : e.symm x.val.val = diagonal (e.symm x.val.val).diag := by
      apply commute_diagonal z hi
      have h := (Subgroup.mem_center_iff.mp hgC) x
      apply e.injective
      simp only [map_mul]
      change e (diagonal z) * e (e.symm x.val.val) = e (e.symm x.val.val) * e (diagonal z)
      rw [he, e.apply_symm_apply]
      exact congrArg (fun u : H => u.val.val) h.symm
    have hcomm : IsMulCommutative ↥H := ⟨⟨by
      intro a b
      apply Subtype.ext
      apply Subtype.ext
      apply e.symm.injective
      change e.symm (a.val.val*b.val.val) = e.symm (b.val.val*a.val.val)
      rw [map_mul, map_mul, hd' a, hd' b, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
      ⟩⟩
    exact (hg (Group.IsPerfect.subsingleton_of_isMulCommutative.elim g 1)).elim
lemma cube_root_sign (z : ℂ) (h : z^3=1) (hn : z ≠ 1) :
    z = rot (2*Real.pi/3) ∨ z = rot (-(2*Real.pi/3)) := by
  have hz : ‖z‖ = 1 := by
    have hh := congrArg norm h
    rw [norm_pow, norm_one] at hh
    nlinarith [mul_nonneg (norm_nonneg z) (sq_nonneg (‖z‖-1)), sq_nonneg (‖z‖-1)]
  have ha := rot_arg hz
  have hr : rot (3*z.arg) = 1 := by simpa only [Nat.cast_ofNat, ha, h] using rot_nat z.arg 3
  obtain ⟨n, he⟩ := (rot_eq_one _).mp hr
  have hpi := Real.pi_pos
  have hl : (-2 : ℝ) < (n : ℝ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) hpi.le, Complex.neg_pi_lt_arg z]
  have hu : (n : ℝ) < 2 := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) hpi.le, Complex.arg_le_pi z]
  have hzl : (-2 : ℤ) < n := by exact_mod_cast hl
  have hzu : n < (2 : ℤ) := by exact_mod_cast hu
  have hnz : n ≠ 0 := by
    intro hn0
    have hg : z.arg = 0 := by simp [hn0] at he; exact he
    exact hn (by simpa [hg] using ha.symm)
  have hm : n = 1 ∨ n = -1 := by omega
  rcases hm with hm | hm
  · left
    have hg : z.arg = 2*Real.pi/3 := by rw [hm] at he; push_cast at he; linarith
    simpa [hg] using ha.symm
  · right
    have hg : z.arg = -(2*Real.pi/3) := by rw [hm] at he; push_cast at he; linarith
    simpa [hg] using ha.symm
lemma neg_scalar (g : U3) (x : ℝ) (h : g.val = rot x • (1 : Mat3)) :
    (g⁻¹).val = rot (-x) • (1 : Mat3) := by
  have e : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  rw [h, Matrix.smul_mul, one_mul] at e
  calc
    _ = (rot x)⁻¹ • (rot x • (g⁻¹).val) := by rw [smul_smul, inv_mul_cancel₀ (rot_ne x), one_smul]
    _ = _ := by rw [e, rot_neg]
noncomputable def T : ℝ := 2*Real.pi/3
lemma centers (H : Subgroup U3) (hH : IsEmbeddedValentiner H) :
    ∀ s : ℝ, s = T ∨ s = -T → ∃ g : H, g.val.val = rot s • (1 : Mat3) := by
  obtain ⟨g, z, hg, hz, hne⟩ := center_cubic_scalar H hH
  have hn (x : ℝ) (hx : g.val.val = rot x • (1 : Mat3)) : (g⁻¹ : H).val.val = rot (-x) • (1 : Mat3) := neg_scalar g.val x hx
  rintro s (rfl | rfl)
  · rcases cube_root_sign z hz hne with h | h
    · exact ⟨g, hg.trans (congrArg (fun z : ℂ => z • (1 : Mat3)) h)⟩
    · refine ⟨g⁻¹, ?_⟩
      simpa only [neg_neg] using hn (-T) (hg.trans (congrArg (fun z : ℂ => z • (1 : Mat3)) h))
  · rcases cube_root_sign z hz hne with h | h
    · exact ⟨g⁻¹, hn T (hg.trans (congrArg (fun z : ℂ => z • (1 : Mat3)) h))⟩
    · exact ⟨g, hg.trans (congrArg (fun z : ℂ => z • (1 : Mat3)) h)⟩
noncomputable def shift (a : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) : Fin 3 → ℝ :=
  fun i => a i + t - if i = j then 3 * t else 0
@[simp] lemma sum_shift (a : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) : ∑ i, shift a t j i = ∑ i, a i := by
  simp [shift, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
lemma sq_shift (a : Fin 3 → ℝ) (h : ∑ i, a i = 0) (t : ℝ) (j : Fin 3) :
    ∑ i, (shift a t j i)^2 = (∑ i, (a i)^2) + 6*t*(t-a j) := by
  have he (i : Fin 3) : (shift a t j i)^2 = a i ^ 2 + 2*t*a i + t ^ 2 +
      (if i = j then 3*t^2-6*t*a j else 0) := by
    by_cases hij : i = j
    · subst i; simp only [shift, if_true]; ring
    · simp only [shift, if_neg hij]; ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
lemma centered_angles (a : Fin 3 → ℝ) (h : ∑ i, a i = 0) (t : ℝ) (ht : 0 < t)
    (h₁ : ∀ j, (∑ i, (a i)^2) ≤ ∑ i, (shift a t j i)^2)
    (h₂ : ∀ j, (∑ i, (a i)^2) ≤ ∑ i, (shift a (-t) j i)^2) :
    ∀ j, |a j| ≤ t := by
  intro j
  have hu := h₁ j
  have hl := h₂ j
  rw [sq_shift a h] at hu hl
  apply abs_le.mpr
  constructor <;> by_contra! hh
  · have := mul_neg_of_neg_of_pos (show 6*(-t) < 0 by linarith) (show 0 < -t-a j by linarith)
    linarith
  · have := mul_neg_of_pos_of_neg (show 0 < 6*t by linarith) (show t-a j < 0 by linarith)
    linarith
lemma expDiag_shift (U : U3) (a : Fin 3 → ℝ) (t : ℝ) (j : Fin 3) (ht : rot (3*t) = 1) :
    expDiag U (shift a t j) = rot t • expDiag U a := by
  have he (i : Fin 3) : rot (shift a t j i) = rot t * rot (a i) := by
    have hh : rot (if i = j then 3 * t else 0) = 1 := by split <;> simp [ht]
    have h := rot_add (shift a t j i) (if i = j then 3*t else 0)
    rw [hh, mul_one] at h
    simp only [shift, sub_add_cancel, rot_add] at h
    exact h.symm.trans (mul_comm _ _)
  have H : (fun i => rot (shift a t j i)) = rot t • (fun i => rot (a i)) := funext he
  rw [expDiag, expDiag, H, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
lemma perT (s : ℝ) (hs : s = T ∨ s = -T) : rot (3*s) = 1 := by
  apply (rot_eq_one _).mpr
  rcases hs with rfl | rfl
  · exact ⟨1, by push_cast; unfold T; ring⟩
  · exact ⟨-1, by push_cast; unfold T; ring⟩
lemma bounds_of_competitors (H : Subgroup U3) (hH : IsEmbeddedValentiner H) (p : H) (X : SU3)
    (P : SU3) (hP : P.val = p.val.val)
    (hx : ∀ q : H, d (X⁻¹*P).val ≤ d (X⁻¹*(⟨q.val.val, hH.1 q⟩ : SU3)).val)
    (A : Mat3) (hA : A ∈ Logs (P⁻¹*X).val) (hAn : d (P⁻¹*X).val = ‖A‖) :
    ∃ (U : U3) (a : Fin 3 → ℝ), A = logDiag U a ∧ ∀ i, |a i| ≤ T := by
  obtain ⟨U, a, rfl⟩ := skew_decomp hA.1
  have ha := (tr_diag U a).mp hA.2.1
  have hM := (exp_logDiag U a).symm.trans hA.2.2
  have hnorm (b : Fin 3 → ℝ) : ‖logDiag U b‖^2 = ∑ i, (b i)^2 := by rw [norm_diag, aNorm_sq]
  have H1 (s : ℝ) (hs : s = T ∨ s = -T) (j : Fin 3) :
      ∑ i, (a i)^2 ≤ ∑ i, (shift a s j i)^2 := by
    obtain ⟨g', hg'⟩ := centers H hH s hs
    let q : H := p * g'⁻¹
    let Q : SU3 := ⟨q.val.val, hH.1 q⟩
    have hQ : (Q⁻¹*X).val = rot s • (P⁻¹*X).val := by
      change (p.val * g'.val⁻¹).valᴴ * X.val = _
      rw [show (p.val * g'.val⁻¹).valᴴ = g'.val.val * p.val.valᴴ by
        exact congrArg Subtype.val (mul_inv_rev p.val g'.val⁻¹) |>.trans (by rw [inv_inv]; rfl)]
      change _ = rot s • (P.valᴴ * X.val)
      rw [hg', Matrix.smul_mul, one_mul, Matrix.smul_mul, hP]
    have hh := hx q
    change d (X⁻¹*P).val ≤ d (X⁻¹*Q).val at hh
    rw [d_sym X P, hAn, d_sym X Q, hQ, ← hM, ← expDiag_shift U a s j (perT s hs)] at hh
    have hs' : ∑ i, shift a s j i = 0 := (sum_shift _ _ _).trans ha
    have hn := hh.trans (lower _ _ (logs_diag U (shift a s j) hs'))
    rw [← hnorm a, ← hnorm (shift a s j)]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  exact ⟨U, a, rfl, centered_angles a ha T (by unfold T; positivity) (H1 T (Or.inl rfl)) (H1 (-T) (Or.inr rfl))⟩

noncomputable def S : Set Mat3 :=
  (fun p : U3 × (Fin 3 → ℝ) => logDiag p.1 p.2) ''
    (Set.univ ×ˢ Set.pi Set.univ (fun _ => Set.Icc (-T) T))
lemma Scompact : IsCompact S := by
  have hU : IsCompact (Matrix.unitaryGroup (Fin 3) ℂ : Set Mat3) := by
    have hclosed : IsClosed (Matrix.unitaryGroup (Fin 3) ℂ : Set Mat3) := by
      have hh : Continuous (fun M : Mat3 => M * star M) := continuous_id.mul continuous_star
      change IsClosed {M : Mat3 | M ∈ Matrix.unitaryGroup (Fin 3) ℂ}
      simpa only [Matrix.mem_unitaryGroup_iff] using isClosed_eq hh (continuous_const (y := (1 : Mat3)))
    apply (isCompact_closedBall (0 : Mat3) ‖(1 : Mat3)‖).of_isClosed_subset hclosed
    intro M hM
    have hh := norm_mulU 1 ⟨M, hM⟩
    change ‖(1 : Mat3) * M‖ = ‖(1 : Mat3)‖ at hh
    simpa using (show ‖M‖ ≤ ‖(1 : Mat3)‖ by rw [← one_mul M, hh])
  have hU' : CompactSpace U3 := isCompact_iff_compactSpace.mp hU
  have hC : IsCompact (Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-T) T)) := isCompact_univ_pi fun _ => isCompact_Icc
  apply (isCompact_univ.prod hC).image
  have h1 : Continuous (fun p : U3 × (Fin 3 → ℝ) => p.1.val) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun p : U3 × (Fin 3 → ℝ) => diagonal (fun i => (p.2 i : ℂ) * I)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases h : i = j
    · subst j
      simp only [diagonal_apply_eq]
      exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).mul continuous_const
    · simp only [diagonal_apply_ne _ h]
      exact continuous_const
  exact (h1.mul h2).mul (continuous_star.comp h1)
lemma cancel_conj (U V : U3) (D E : Mat3) :
    U.val * D * U.valᴴ = V.val * E * V.valᴴ ↔ D * (U.valᴴ * V.val) = (U.valᴴ * V.val) * E := by
  constructor
  · intro h
    calc
      _ = (U.valᴴ * U.val) * D * U.valᴴ * V.val := by rw [u'u, one_mul, mul_assoc]
      _ = U.valᴴ * (U.val * D * U.valᴴ) * V.val := by noncomm_ring
      _ = U.valᴴ * (V.val * E * V.valᴴ) * V.val := by rw [h]
      _ = (U.valᴴ * V.val) * E * (V.valᴴ * V.val) := by noncomm_ring
      _ = _ := by rw [u'u, mul_one]
  · intro h
    calc
      _ = U.val * D * U.valᴴ * (V.val * V.valᴴ) := by rw [uu, mul_one]
      _ = U.val * (D * (U.valᴴ * V.val)) * V.valᴴ := by noncomm_ring
      _ = U.val * ((U.valᴴ * V.val) * E) * V.valᴴ := by rw [h]
      _ = (U.val * U.valᴴ) * V.val * E * V.valᴴ := by noncomm_ring
      _ = _ := by rw [uu, one_mul]
lemma logDiag_inj (U V : U3) (a b : Fin 3 → ℝ) (ha : ∀ i, |a i| ≤ T) (hb : ∀ i, |b i| ≤ T)
    (h : expDiag U a = expDiag V b) : logDiag U a = logDiag V b := by
  apply (cancel_conj U V _ _).mpr
  have H := (cancel_conj U V _ _).mp h
  ext i j
  have H' := congrArg (fun X : Mat3 => X i j) H
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at H' ⊢
  by_cases hh : (U.valᴴ * V.val) i j = 0
  · simp [hh]
  · have hrot : rot (a i) = rot (b j) := mul_right_cancel₀ hh (H'.trans (mul_comm _ _))
    have he : a i = b j := rot_inj hrot (by
      have h1 := ha i
      have h2 := hb j
      unfold T at h1 h2
      linarith [abs_sub (a i) (b j), Real.pi_pos])
    rw [he, mul_comm]
lemma mem_S (U : U3) (a : Fin 3 → ℝ) (h : ∀ i, |a i| ≤ T) : logDiag U a ∈ S :=
  ⟨(U,a), ⟨Set.mem_univ _, fun i _ => abs_le.mp (h i)⟩, rfl⟩
lemma S_inj (P : SU3) : Set.InjOn (fun A : Mat3 => P.val * NormedSpace.exp A) S := by
  rintro _ ⟨⟨U,a⟩, hA, rfl⟩ _ ⟨⟨V,b⟩, hB, rfl⟩ h
  let W : U3 := ⟨P.val, asU P⟩
  change W.val * NormedSpace.exp (logDiag U a) = W.val * NormedSpace.exp (logDiag V b) at h
  have hh := congrArg (fun M : Mat3 => W.valᴴ * M) h
  simp only [← mul_assoc, u'u, one_mul, exp_logDiag] at hh
  exact logDiag_inj U V a b (fun i => abs_le.mpr (hA.2 i (Set.mem_univ _)))
    (fun i => abs_le.mpr (hB.2 i (Set.mem_univ _))) hh
lemma sc_of_radial (S : Set Mat3) (C : Set SU3) (P : SU3)
    (hS : IsCompact S) (hinj : Set.InjOn (fun A : Mat3 => P.val * NormedSpace.exp A) S)
    (hC : ∀ x ∈ C, x.val ∈ (fun A : Mat3 => P.val * NormedSpace.exp A) '' S)
    (hstep : ∀ (x : SU3), x ∈ C → ∀ A ∈ S, P.val * NormedSpace.exp A = x.val →
      ∀ t : ℝ, t ∈ Set.Icc 0 1 → ∃ z ∈ C, z.val = P.val * NormedSpace.exp (t • A))
    (hP : P ∈ C) : IsSimplyConnected C := by
  classical
  let f : Mat3 → Mat3 := fun A => P.val * NormedSpace.exp A
  have hf : Continuous f := continuous_const.mul NormedSpace.exp_continuous
  let R := f '' S
  have hCompact : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let F : S → R := fun x => ⟨f x.val, ⟨x.val, x.property, rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      exact Subtype.ext (hinj x.property y.property (congrArg Subtype.val h))
    · rintro ⟨z, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let E := Equiv.ofBijective F hF
  have hE : Continuous E := (hf.comp continuous_subtype_val).subtype_mk _
  let e := hE.homeoOfEquivCompactToT2
  let L (x : C) : S := e.symm ⟨x.val.val, hC x.val x.property⟩
  have hL : Continuous L := e.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have heq (x : C) : f (L x).val = x.val.val := congrArg Subtype.val (e.apply_symm_apply ⟨x.val.val, hC x.val x.property⟩)
  let G := fun z : unitInterval × C => P.val * NormedSpace.exp ((z.1 : ℝ) • (L z.2).val)
  have hG : Continuous G := continuous_const.mul (NormedSpace.exp_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).smul ((continuous_subtype_val.comp hL).comp continuous_snd)))
  have hG' (z : unitInterval × C) : ∃ x ∈ C, x.val = G z :=
    hstep z.2.val z.2.property (L z.2).val (L z.2).property (heq z.2) z.1.val z.1.property
  have hGS (z : unitInterval × C) : G z ∈ specialUnitaryGroup (Fin 3) ℂ := by
    obtain ⟨x, hx, he⟩ := hG' z
    rw [← he]; exact x.property
  let g (z : unitInterval × C) : SU3 := ⟨G z, hGS z⟩
  have hg (z : unitInterval × C) : g z ∈ C := by
    obtain ⟨x, hx, he⟩ := hG' z
    have : x = g z := Subtype.ext he
    rwa [← this]
  have hContr : ContractibleSpace C := (contractible_iff_id_nullhomotopic C).mpr <| by
    refine ⟨⟨P, hP⟩, Nonempty.intro (ContinuousMap.Homotopy.symm ?_)⟩
    refine {
      toFun := fun z => ⟨g z, hg z⟩
      continuous_toFun := (hG.subtype_mk _).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      change P.val * NormedSpace.exp ((0:ℝ) • (L x).val) = P.val
      simp
    · intro x
      apply Subtype.ext
      apply Subtype.ext
      change P.val * NormedSpace.exp ((1:ℝ) • (L x).val) = x.val.val
      simpa [f] using heq x
  exact (inferInstance : SimplyConnectedSpace C)
end OMA.aux501779

open OMA.aux501779
open scoped Matrix.Norms.Frobenius

theorem OMA.solution : type_of% @OMA.S_mo_501779.main := by
  intro c hc H hH p
  let Q (q : H) : SU3 := ⟨q.val.val, hH.1 q⟩
  let P := Q p
  let C := voronoiCell c H hH p
  have hcell (X : SU3) : X ∈ C ↔ ∀ q : H, d (X⁻¹*P).val ≤ d (X⁻¹*Q q).val := by
    change (∀ q : H, su3Dist c X P ≤ su3Dist c X (Q q)) ↔ _
    simp only [su_scale c hc]
    constructor
    · intro h q
      by_contra! hn
      exact (not_lt_of_ge (h q)) (mul_lt_mul_of_pos_left hn hc)
    · intro h q
      exact mul_le_mul_of_nonneg_left (h q) hc.le
  have hMin (X : SU3) (hx : X ∈ C) : ∃ A ∈ S, A ∈ Logs (P⁻¹*X).val ∧ d (P⁻¹*X).val = ‖A‖ := by
    obtain ⟨A, hA, hAn⟩ := dmin (P⁻¹*X)
    obtain ⟨U, a, he, ha⟩ := bounds_of_competitors H hH p X P rfl ((hcell X).mp hx) A hA hAn
    exact ⟨A, he ▸ mem_S U a ha, hA, hAn⟩
  have hmul (X : SU3) (A : Mat3) (hA : A ∈ Logs (P⁻¹*X).val) : P.val * NormedSpace.exp A = X.val := by
    rw [hA.2.2]
    change (P*(P⁻¹*X)).val = X.val
    simp
  apply sc_of_radial S C P Scompact (S_inj P)
  · intro X hx
    obtain ⟨A, ha, hA, _⟩ := hMin X hx
    exact ⟨A, ha, hmul X A hA⟩
  · intro X hx A ha hAX t ht
    obtain ⟨B, hb, hB, hBn⟩ := hMin X hx
    have he : A = B := S_inj P ha hb (hAX.trans (hmul X B hB).symm)
    subst B
    obtain ⟨Y, hY, hrad⟩ := d_radial P X A hB hBn t ht
    exact ⟨Y, (hcell Y).mpr (fun q => hrad (Q q) ((hcell X).mp hx q)), hY⟩
  · apply (hcell P).mpr
    intro q
    have h0 : d (P⁻¹*P).val ≤ 0 := by
      simpa using lower (P⁻¹*P).val 0 ⟨zero_mem _, trace_zero _ _, by simp⟩
    obtain ⟨A, _, hA⟩ := dmin (P⁻¹*Q q)
    exact h0.trans (hA.symm ▸ norm_nonneg A)
