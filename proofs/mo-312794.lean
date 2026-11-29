import OMAStatements.S_mo_312794

open scoped Matrix Matrix.Norms.Frobenius NNReal ENNReal Topology

namespace OMAProof_S_mo_312794

open Matrix Filter

/-- The inverse Cayley transform takes the spectrum of the Cayley matrix into the left half-plane. -/
private theorem cayley_spectrum_norm {n : ℕ} {A C : Matrix (Fin n) (Fin n) ℂ}
    (hunit : IsUnit (1 - A)) (hC : (1 - A) * C = 1 + A)
    (hA : ∀ μ ∈ spectrum ℂ A, μ.re < 0) :
    ∀ z ∈ spectrum ℂ C, ‖z‖ < 1 := by
  intro z hz
  rw [spectrum.mem_iff] at hz
  have hprod :
      (1 - A) * ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) z - C) =
        (z - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (z + 1) • A := by
    rw [mul_sub, hC, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm,
      mul_one, smul_sub, sub_smul, add_smul]
    simp only [one_smul]
    abel
  have hnot :
      ¬ IsUnit ((z - 1) • (1 : Matrix (Fin n) (Fin n) ℂ) - (z + 1) • A) := by
    rw [← hprod]
    exact fun h => hz (hunit.mul_left_iff.mp h)
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have he : z = -1 := eq_neg_of_add_eq_zero_left h
    apply hnot
    rw [he]
    have ht : (-1 : ℂ) - 1 ≠ 0 := by norm_num
    simpa using
      (isUnit_smul_iff (Units.mk0 ((-1 : ℂ) - 1) ht)
        (1 : Matrix (Fin n) (Fin n) ℂ)).mpr isUnit_one
  let μ := (z - 1) / (z + 1)
  have hμ : μ ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff]
    intro h
    have hs := (isUnit_smul_iff (Units.mk0 (z + 1) hz1)
      ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) μ - A)).mpr h
    change IsUnit ((z + 1) • ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) μ - A)) at hs
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul] at hs
    have hm : (z + 1) * μ = z - 1 := by dsimp [μ]; field_simp
    rw [hm] at hs
    exact hnot hs
  have hneg := hA μ hμ
  change ((z - 1) / (z + 1)).re < 0 at hneg
  rw [Complex.div_re, ← add_div] at hneg
  have hn := (div_lt_iff₀ (Complex.normSq_pos.mpr hz1)).mp hneg
  rw [zero_mul] at hn
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im,
    Complex.add_im, Complex.one_im, sub_zero, add_zero] at hn
  have hsq := Complex.sq_norm z
  rw [Complex.normSq_apply] at hsq
  nlinarith [norm_nonneg z]

/-- Gelfand’s formula gives a geometric bound on the real matrix powers. -/
private theorem cayley_power_bound {n : ℕ} [Nonempty (Fin n)]
    (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : ∀ z ∈ spectrum ℂ (C.map (algebraMap ℝ ℂ)), ‖z‖ < 1) :
    ∃ r : ℝ≥0, r < 1 ∧ ∀ᶠ k : ℕ in atTop, ‖C ^ k‖ ≤ (r : ℝ) ^ k := by
  let Cc := C.map (algebraMap ℝ ℂ)
  have hradius : spectralRadius ℂ Cc < 1 := by
    apply spectrum.spectralRadius_lt_of_forall_lt (r := 1)
    intro z hz
    exact_mod_cast hC z hz
  obtain ⟨r, hr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hradius
  refine ⟨r, ENNReal.coe_lt_coe.mp (by simpa using hr1), ?_⟩
  filter_upwards [(spectrum.gelfand_formula Cc).eventually_lt_const hr,
    eventually_gt_atTop (0 : ℕ)] with k hk hk0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hpow : ‖Cc ^ k‖₊ < r ^ k := by
    rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_lt_coe] at hk
    have h := NNReal.rpow_lt_rpow_iff (x := ‖Cc ^ k‖₊) (y := r ^ k)
      (one_div_pos.mpr hk')
    apply h.mp
    rwa [← NNReal.rpow_natCast, ← NNReal.rpow_mul, mul_one_div_cancel hk'.ne', NNReal.rpow_one]
  rw [← Matrix.map_pow] at hpow
  change ‖(C ^ k).map Complex.ofReal‖₊ < r ^ k at hpow
  rw [Matrix.frobenius_nnnorm_map_eq _ _ Complex.nnnorm_real] at hpow
  exact_mod_cast hpow.le

/-- The Gram series solves the discrete Lyapunov equation. Its zeroth term is positive definite. -/
private theorem gram_series {n : ℕ} (C R : Matrix (Fin n) (Fin n) ℝ)
    (hR : IsUnit R) {r : ℝ≥0} (hr : r < 1)
    (hbound : ∀ᶠ k : ℕ in atTop, ‖C ^ k‖ ≤ (r : ℝ) ^ k) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef ∧ S - C * S * Cᵀ = R * Rᵀ := by
  let f : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => (C ^ k * R) * (C ^ k * R)ᵀ
  have hsum : Summable f := by
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hr2 : (r : ℝ) ^ 2 < 1 := by nlinarith [r.coe_nonneg]
    refine ((summable_geometric_of_lt_one (sq_nonneg (r : ℝ)) hr2).mul_right
      (‖R‖ ^ 2)).of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hbound] with k hk
    have hkr : ‖C ^ k * R‖ ≤ (r : ℝ) ^ k * ‖R‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    calc
      ‖f k‖ ≤ ‖C ^ k * R‖ * ‖C ^ k * R‖ := by
        simpa only [f, Matrix.frobenius_norm_transpose] using
          (norm_mul_le (C ^ k * R) (C ^ k * R)ᵀ)
      _ ≤ ((r : ℝ) ^ k * ‖R‖) * ((r : ℝ) ^ k * ‖R‖) :=
        mul_le_mul hkr hkr (norm_nonneg _) (by positivity)
      _ = ((r : ℝ) ^ 2) ^ k * ‖R‖ ^ 2 := by rw [pow_right_comm]; ring
  have hf0 : f 0 = R * Rᵀ := by simp [f]
  have hsym (k : ℕ) : (f k)ᵀ = f k := by simp [f, transpose_mul]
  have hpsd (k : ℕ) : (f k).PosSemidef := by
    simpa only [f, conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (C ^ k * R)
  have hpd : (f 0).PosDef := by
    rw [hf0]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      PosDef.mul_conjTranspose_self R (vecMul_injective_iff_isUnit.mpr hR)
  let S := ∑' k, f k
  refine ⟨S, ?_, ?_⟩
  · apply posDef_iff_dotProduct_mulVec.mpr
    constructor
    · have ht := hsum.hasSum.map (transposeAddEquiv (Fin n) (Fin n) ℝ)
        (continuous_id.matrix_transpose)
      simpa only [Function.comp_apply, transposeAddEquiv_apply, hsym, S, IsHermitian,
        conjTranspose_eq_transpose_of_trivial] using ht.tsum_eq.symm
    · intro x hx
      let q : Matrix (Fin n) (Fin n) ℝ →+ ℝ :=
        { toFun := fun T => star x ⬝ᵥ (T *ᵥ x)
          map_zero' := by simp
          map_add' := fun T U => by simp [add_mulVec, dotProduct_add] }
      have hq : Continuous q :=
        continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
      have hsq := hsum.hasSum.map q hq
      change 0 < q S
      rw [← hsq.tsum_eq]
      exact (hpd.dotProduct_mulVec_pos hx).trans_le
        (hsq.summable.le_tsum 0 fun k _ => (hpsd k).dotProduct_mulVec_nonneg x)
  · have hstep (k : ℕ) : f (k + 1) = C * f k * Cᵀ := by
      simp only [f, pow_succ', transpose_mul, mul_assoc]
    have htail : (∑' k, f (k + 1)) = C * S * Cᵀ := by
      simp_rw [hstep]
      rw [(hsum.mul_left C).tsum_mul_right, hsum.tsum_mul_left]
    exact sub_eq_of_eq_add (by simpa only [S, hf0, htail, add_comm] using hsum.tsum_eq_zero_add)

/-- The Cayley transform reduces the continuous Lyapunov equation to a discrete one. -/
private theorem lyapunov {n : ℕ} [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ A * P + P * Aᵀ = -1 := by
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    (algebraMap ℝ ℂ).mapMatrix
  have hAc : ∀ μ ∈ spectrum ℂ (φ A), μ.re < 0 := hA
  have hNc : IsUnit (1 - φ A) := by
    have hn : (1 : ℂ) ∉ spectrum ℂ (φ A) := by
      intro h
      have hneg := hAc 1 h
      norm_num at hneg
    simpa using spectrum.notMem_iff.mp hn
  let N := 1 - A
  have hN : IsUnit N.det := by
    have hc : IsUnit (φ N).det := (isUnit_iff_isUnit_det _).mp
      (by simpa [N] using hNc)
    rw [← (algebraMap ℝ ℂ).map_det] at hc
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact isUnit_iff_ne_zero.mp hc (by rw [h, map_zero])
  let R := N⁻¹
  have hR : IsUnit R := (isUnit_iff_isUnit_det R).mpr (isUnit_nonsing_inv_det_iff.mpr hN)
  have hNR : N * R = 1 := N.mul_nonsing_inv hN
  let C := R * (1 + A)
  have hNC : N * C = 1 + A := by
    change N * (R * (1 + A)) = 1 + A
    rw [← mul_assoc, hNR, one_mul]
  have hNCc : (1 - φ A) * φ C = 1 + φ A := by
    simpa only [N, map_mul, map_sub, map_add, map_one] using congrArg φ hNC
  obtain ⟨r, hr, hbound⟩ := cayley_power_bound C (cayley_spectrum_norm hNc hNCc hAc)
  obtain ⟨S, hS, hdiscrete⟩ := gram_series C R hR hr hbound
  have hconj := congrArg (fun X => N * X * Nᵀ) hdiscrete
  change N * (S - C * S * Cᵀ) * Nᵀ = N * (R * Rᵀ) * Nᵀ at hconj
  have hcont : (1 - A) * S * (1 - A)ᵀ - (1 + A) * S * (1 + A)ᵀ = 1 := by
    rw [mul_sub, sub_mul] at hconj
    have hRright : Rᵀ * Nᵀ = 1 := by rw [← transpose_mul, hNR, transpose_one]
    calc
      _ = N * S * Nᵀ - N * (C * S * Cᵀ) * Nᵀ := by
        change N * S * Nᵀ - (1 + A) * S * (1 + A)ᵀ = _
        rw [← hNC, transpose_mul]
        simp only [mul_assoc]
      _ = N * (R * Rᵀ) * Nᵀ := hconj
      _ = (N * R) * (Rᵀ * Nᵀ) := by simp only [mul_assoc]
      _ = 1 := by rw [hNR, hRright, one_mul]
  refine ⟨S + S, hS.add_posSemidef hS.posSemidef, ?_⟩
  have hneg := congrArg Neg.neg hcont
  convert hneg using 1
  simp only [transpose_sub, transpose_add, transpose_one]
  noncomm_ring

/-- Diagonalizing the Lyapunov solution gives the required positive diagonal scaling. -/
private theorem skew_diagonalization {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hLyap : A * P + P * Aᵀ = -1) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      Qᵀ * Q = 1 ∧ (∀ i, 0 < d i) ∧ (∀ i, (Qᵀ * A * Q) i i ≤ 0) ∧
      ((Qᵀ * A * Q - diagonal fun i => (Qᵀ * A * Q) i i) *
        diagonal d)ᵀ = -((Qᵀ * A * Q - diagonal fun i => (Qᵀ * A * Q) i i) * diagonal d) := by
  let U := hP.isHermitian.eigenvectorUnitary
  let Q : Matrix (Fin n) (Fin n) ℝ := U
  let d := hP.isHermitian.eigenvalues
  let D := diagonal d
  have hQ : Qᵀ * Q = 1 := by
    simpa only [Q, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  have hd : ∀ i, 0 < d i := hP.eigenvalues_pos
  have hdiag : P = Q * D * Qᵀ := by
    simpa only [Q, D, d, U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian.spectral_theorem
  let B := Qᵀ * A * Q
  have hB : B * D + D * Bᵀ = -1 := by
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => Qᵀ * X * Q) hLyap
    change Qᵀ * (A * P + P * Aᵀ) * Q = Qᵀ * (-1) * Q at h
    have hleft : Qᵀ * (A * P) * Q = B * D := by
      rw [hdiag]
      calc
        _ = B * D * (Qᵀ * Q) := by simp only [B, mul_assoc]
        _ = _ := by rw [hQ, mul_one]
    have hright : Qᵀ * (P * Aᵀ) * Q = D * Bᵀ := by
      rw [hdiag]
      calc
        _ = (Qᵀ * Q) * (D * Bᵀ) := by
          simp only [B, transpose_mul, transpose_transpose, mul_assoc]
        _ = _ := by rw [hQ, one_mul]
    rwa [mul_add, add_mul, hleft, hright, mul_neg, mul_one, neg_mul, hQ] at h
  have hentry (i j : Fin n) : B i j * d j + d i * B j i =
      -(1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    simpa only [D, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply, Matrix.neg_apply] using
      congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) hB
  refine ⟨Q, d, hQ, hd, ?_, ?_⟩
  · intro i
    change B i i ≤ 0
    have h := hentry i i
    rw [one_apply_eq] at h
    by_contra! hp
    nlinarith [mul_pos hp (hd i)]
  · change ((B - diagonal (fun i => B i i)) * D)ᵀ =
      -((B - diagonal (fun i => B i i)) * D)
    ext i j
    simp only [D, transpose_apply, Matrix.neg_apply, mul_diagonal, Matrix.sub_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp only [diagonal_apply_ne _ (Ne.symm hij), diagonal_apply_ne _ hij, sub_zero]
      have h := hentry i j
      rw [one_apply_ne hij, neg_zero, mul_comm (d i) (B j i)] at h
      linarith

end OMAProof_S_mo_312794

open OMAProof_S_mo_312794 in
theorem OMA.solution : type_of% @OMA.S_mo_312794.main := by
  intro n A hA
  cases n with
  | zero =>
    refine ⟨1, fun _ => 1, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    exact Subsingleton.elim _ _
  | succ n =>
    obtain ⟨P, hP, hLyap⟩ := lyapunov A hA
    exact skew_diagonalization A P hP hLyap
