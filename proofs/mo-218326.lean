import OMAStatements.S_mo_218326

namespace OMA_mo_218326

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology BigOperators NNReal ENNReal RealInnerProductSpace
open OMA.S_mo_218326

/-! ### Part 1: Linear Algebra, Singular Value Bounds, and Good Reduction -/

private lemma norm₂_eq_norm_toLp {n : ℕ} (x : Fin n → ℝ) :
    norm₂ x = ‖WithLp.toLp 2 x‖ := by
  unfold norm₂
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm₂_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ norm₂ x :=
  Real.sqrt_nonneg _

private lemma norm₂_sq {n : ℕ} (x : Fin n → ℝ) : norm₂ x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private noncomputable def smax {k n : ℕ} (A : Mat k n) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

private noncomputable def smin {k m : ℕ} (B : Mat k m) : ℝ :=
  sInf {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 ∧
    r = ‖Matrix.toEuclideanLin B.transpose u‖}

private lemma smax_nonneg {k n : ℕ} (A : Mat k n) : 0 ≤ smax A := norm_nonneg _

private lemma norm₂_mulVec_le_smax {k n : ℕ} (A : Mat k n) (x : Fin n → ℝ) :
    norm₂ (A.mulVec x) ≤ smax A * norm₂ x := by
  rw [norm₂_eq_norm_toLp, norm₂_eq_norm_toLp]
  have h := (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm (WithLp.toLp 2 x)
  simpa [smax, Matrix.toEuclideanLin_apply] using h

private lemma smin_le_norm_mulVec {k m : ℕ} (B : Mat k m) (u : EuclideanSpace ℝ (Fin k))
    (hu : ‖u‖ = 1) : smin B ≤ ‖Matrix.toEuclideanLin B.transpose u‖ := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v, _, rfl⟩
  exact norm_nonneg _

private lemma smin_mul_norm_le {k m : ℕ} (hk : 0 < k) (B : Mat k m)
    (u : EuclideanSpace ℝ (Fin k)) :
    smin B * ‖u‖ ≤ ‖Matrix.toEuclideanLin B.transpose u‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let w : EuclideanSpace ℝ (Fin k) := (‖u‖⁻¹) • u
    have hw : ‖w‖ = 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle := smin_le_norm_mulVec B w hw
    have hBw : ‖Matrix.toEuclideanLin B.transpose w‖ =
        ‖u‖⁻¹ * ‖Matrix.toEuclideanLin B.transpose u‖ := by
      simp [w, map_smul, norm_smul, abs_of_pos (inv_pos.mpr hpos)]
    rw [hBw] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    calc smin B * ‖u‖
        ≤ (‖u‖⁻¹ * ‖Matrix.toEuclideanLin B.transpose u‖) * ‖u‖ := hmul
      _ = ‖Matrix.toEuclideanLin B.transpose u‖ := by field_simp [hpos.ne']

private lemma smin_nonneg {k m : ℕ} (hk : 0 < k) (B : Mat k m) : 0 ≤ smin B := by
  refine le_csInf ?_ ?_
  · refine ⟨‖Matrix.toEuclideanLin B.transpose (WithLp.toLp 2 (Pi.single ⟨0, hk⟩ 1))‖,
      WithLp.toLp 2 (Pi.single ⟨0, hk⟩ 1), ?_, rfl⟩
    simp [EuclideanSpace.norm_eq]
  · rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _

private lemma smax_le_frob {k n : ℕ} (A : Mat k n) :
    smax A ≤ Real.sqrt (∑ i : Fin k, ∑ j : Fin n, A i j ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hsq : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ ^ 2 ≤
      (Real.sqrt (∑ i : Fin k, ∑ j : Fin n, A i j ^ 2) * ‖x‖) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin k, ∑ j : Fin n, A i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [mul_pow, Real.sq_sqrt hnn]
    change ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
      Matrix.mulVec, dotProduct]
    calc ∑ i : Fin k, (∑ j : Fin n, A i j * x.ofLp j) ^ 2
        ≤ ∑ i : Fin k, (∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, x.ofLp j ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x.ofLp j)
      _ = (∑ i : Fin k, ∑ j : Fin n, A i j ^ 2) * (∑ j : Fin n, x.ofLp j ^ 2) := by
          rw [← Finset.sum_mul]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

private lemma smax_lip {k n : ℕ} (A A' : Mat k n) :
    |smax A - smax A'| ≤ Real.sqrt (∑ i : Fin k, ∑ j : Fin n, (A i j - A' i j) ^ 2) := by
  have hsub : (Matrix.toEuclideanLin A).toContinuousLinearMap -
      (Matrix.toEuclideanLin A').toContinuousLinearMap =
      (Matrix.toEuclideanLin (A - A')).toContinuousLinearMap := by
    ext x i; simp [Matrix.toEuclideanLin_apply, Matrix.sub_mulVec]
  calc |smax A - smax A'|
      ≤ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap -
          (Matrix.toEuclideanLin A').toContinuousLinearMap‖ := abs_norm_sub_norm_le _ _
    _ = smax (A - A') := by rw [hsub]; rfl
    _ ≤ Real.sqrt (∑ i : Fin k, ∑ j : Fin n, (A i j - A' i j) ^ 2) := by
        simpa [Matrix.sub_apply] using smax_le_frob (A - A')

private lemma smin_lip {k m : ℕ} (hk : 0 < k) (B B' : Mat k m) :
    |smin B - smin B'| ≤ Real.sqrt (∑ i : Fin k, ∑ j : Fin m, (B i j - B' i j) ^ 2) := by
  have h_one : ∀ X Y : Mat k m,
      smin X - smin Y ≤ Real.sqrt (∑ i : Fin k, ∑ j : Fin m, (X i j - Y i j) ^ 2) := by
    intro X Y
    set D := Real.sqrt (∑ i : Fin k, ∑ j : Fin m, (X i j - Y i j) ^ 2)
    have hD_ge : smax (X - Y).transpose ≤ D := by
      calc smax (X - Y).transpose
          ≤ Real.sqrt (∑ j : Fin m, ∑ i : Fin k, (X i j - Y i j) ^ 2) := by
            simpa [Matrix.transpose_apply, Matrix.sub_apply] using smax_le_frob (X - Y).transpose
        _ = D := by rw [Finset.sum_comm]
    have hle : smin X - D ≤ smin Y := by
      refine le_csInf ?_ ?_
      · refine ⟨‖Matrix.toEuclideanLin Y.transpose (WithLp.toLp 2 (Pi.single ⟨0, hk⟩ 1))‖,
          WithLp.toLp 2 (Pi.single ⟨0, hk⟩ 1), by simp [EuclideanSpace.norm_eq], rfl⟩
      · rintro _ ⟨u, hu, rfl⟩
        have h1 := smin_le_norm_mulVec X u hu
        have hdiff : Matrix.toEuclideanLin X.transpose u =
            Matrix.toEuclideanLin Y.transpose u + Matrix.toEuclideanLin (X - Y).transpose u := by
          ext j; simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
        have h2 : ‖Matrix.toEuclideanLin X.transpose u‖ ≤
            ‖Matrix.toEuclideanLin Y.transpose u‖ + ‖Matrix.toEuclideanLin (X - Y).transpose u‖ := by
          rw [hdiff]; exact norm_add_le _ _
        have h3 : ‖Matrix.toEuclideanLin (X - Y).transpose u‖ ≤ D := by
          have := (Matrix.toEuclideanLin (X - Y).transpose).toContinuousLinearMap.le_opNorm u
          rw [hu, mul_one] at this
          exact le_trans this hD_ge
        linarith
    linarith
  rw [abs_le]
  constructor
  · have h := h_one B' B
    have hsym : Real.sqrt (∑ i : Fin k, ∑ j : Fin m, (B' i j - B i j) ^ 2) =
        Real.sqrt (∑ i : Fin k, ∑ j : Fin m, (B i j - B' i j) ^ 2) := by
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsym] at h; linarith
  · exact h_one B B'

private lemma smin_subcols_le {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) (B : Mat k m) :
    smin (Matrix.of fun (i j : Fin k) => B i ⟨j.1, lt_of_lt_of_le j.2 hkm⟩) ≤ smin B := by
  let B0 : Mat k k := Matrix.of fun i j => B i ⟨j.1, lt_of_lt_of_le j.2 hkm⟩
  refine le_csInf ?_ ?_
  · refine ⟨‖Matrix.toEuclideanLin B.transpose (WithLp.toLp 2 (Pi.single ⟨0, hk⟩ 1))‖,
      WithLp.toLp 2 (Pi.single ⟨0, hk⟩ 1), by simp [EuclideanSpace.norm_eq], rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine le_trans (smin_le_norm_mulVec B0 u hu) ?_
    have hsq : ‖Matrix.toEuclideanLin B0.transpose u‖ ^ 2 ≤
        ‖Matrix.toEuclideanLin B.transpose u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      let f : Fin k → Fin m := fun j => ⟨j.1, lt_of_lt_of_le j.2 hkm⟩
      have hf : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
      calc ∑ j : Fin k, (B0.transpose.mulVec u.ofLp j) ^ 2
          = ∑ j : Fin k, (B.transpose.mulVec u.ofLp (f j)) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [B0, f, Matrix.mulVec, dotProduct]
        _ = ∑ j ∈ Finset.univ.image f, (B.transpose.mulVec u.ofLp j) ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ h => hf h)]
        _ ≤ ∑ j : Fin m, (B.transpose.mulVec u.ofLp j) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma good_of_smax_smin {k n m : ℕ} (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (A : Mat k n) (B : Mat k m) (hA : smax A ≤ a) (hB : b ≤ smin B) :
    Good A B (a / b) := by
  let Q : Mat k k := B * B.transpose
  have hQ_herm : Q.IsHermitian := by
    ext i j
    simp [Q, Matrix.conjTranspose, Matrix.mul_apply, mul_comm]
  have hQ_quad : ∀ x : Fin k → ℝ,
      dotProduct x (Q.mulVec x) = ‖Matrix.toEuclideanLin B.transpose (WithLp.toLp 2 x)‖ ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Q, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, sq]
  have hQ_posdef : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm, fun x hx => ?_⟩
    simp only [star_trivial]
    rw [hQ_quad x]
    have hx_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr (by
      intro h0; exact hx (by ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v.ofLp i) h0))
    have h1 := smin_mul_norm_le hk B (WithLp.toLp 2 x)
    have h2 : 0 < b * ‖WithLp.toLp 2 x‖ := mul_pos hb hx_pos
    have h3 : b * ‖WithLp.toLp 2 x‖ ≤ ‖Matrix.toEuclideanLin B.transpose (WithLp.toLp 2 x)‖ :=
      le_trans (mul_le_mul_of_nonneg_right hB hx_pos.le) h1
    nlinarith
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ_posdef.det_pos.ne'
  let U : Mat k k := (hQ_herm.eigenvectorUnitary : Mat k k)
  let ev : Fin k → ℝ := hQ_herm.eigenvalues
  have hU_mul_star : U * U.transpose = 1 := by
    have h := Unitary.coe_mul_star_self hQ_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_star_mul : U.transpose * U = 1 := by
    have h := Unitary.coe_star_mul_self hQ_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hQ_spec : Q = U * Matrix.diagonal ev * U.transpose := by
    have h := hQ_herm.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have hev_ge : ∀ i : Fin k, b ^ 2 ≤ ev i := by
    intro i
    let vi : Fin k → ℝ := fun j => U j i
    have hvi_norm : ‖WithLp.toLp 2 vi‖ = 1 := by
      have hsq : ‖WithLp.toLp 2 vi‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
        have h11 := congrFun (congrFun hU_star_mul i) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h11
        simpa [vi, sq] using h11
      nlinarith [norm_nonneg (WithLp.toLp 2 vi)]
    have hQvi : dotProduct vi (Q.mulVec vi) = ev i := by
      rw [hQ_spec]
      have hUtv : U.transpose.mulVec vi = Pi.single i 1 := by
        ext j
        have hji := congrFun (congrFun hU_star_mul j) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hji
        simpa [Matrix.mulVec, dotProduct, vi, Pi.single_apply, eq_comm] using hji
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUtv]
      have hdiag : (Matrix.diagonal ev).mulVec (Pi.single i 1) = Pi.single i (ev i) := by
        ext j; by_cases hji : j = i <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hji]
      rw [hdiag, Matrix.mulVec_single]
      simp only [dotProduct, vi, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply]
      have h11 := congrFun (congrFun hU_star_mul i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h11
      have : ∑ x : Fin k, U x i * (U x i * ev i) = (∑ x : Fin k, U x i * U x i) * ev i := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [this, h11, one_mul]
    rw [← hQvi, hQ_quad]
    have hle := le_trans hB (smin_le_norm_mulVec B (WithLp.toLp 2 vi) hvi_norm)
    nlinarith
  have hev_pos : ∀ i : Fin k, 0 < ev i := fun i => lt_of_lt_of_le (sq_pos_of_pos hb) (hev_ge i)
  let S : Mat k k := U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * U.transpose
  have hS_herm : S.IsHermitian := by
    have htd : (Matrix.diagonal fun i => (Real.sqrt (ev i))⁻¹).transpose =
        Matrix.diagonal fun i => (Real.sqrt (ev i))⁻¹ := by
      ext a b; by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h]
    ext i j
    simp only [S, Matrix.conjTranspose, Matrix.transpose_mul, Matrix.transpose_transpose,
      htd, Matrix.mul_assoc, Matrix.map_apply, star_trivial]
  have hS_posdef : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_herm, fun x hx => ?_⟩
    simp only [star_trivial]
    have hquad : dotProduct x (S.mulVec x) =
        ∑ i : Fin k, (Real.sqrt (ev i))⁻¹ * (U.transpose.mulVec x i) ^ 2 := by
      simp only [S, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_comm, mul_left_comm]
    rw [hquad]
    have hne : U.transpose.mulVec x ≠ 0 := by
      intro h0
      have := congrArg (U.mulVec) h0
      rw [Matrix.mulVec_mulVec, hU_mul_star, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hx this
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin k, U.transpose.mulVec x i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    refine Finset.sum_pos' (fun i _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _))
      ⟨i0, Finset.mem_univ _, mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hev_pos i0))) (sq_pos_of_ne_zero hi0)⟩
  have hSS : S * S = Q⁻¹ := by
    have hmul : S * S = U * Matrix.diagonal (fun i => (ev i)⁻¹) * U.transpose := by
      calc S * S
          = U * Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * (U.transpose * U) *
              Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) * U.transpose := by
            simp only [S, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹) *
              Matrix.diagonal (fun i => (Real.sqrt (ev i))⁻¹)) * U.transpose := by
            rw [hU_star_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (ev i)⁻¹) * U.transpose := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; ext i
            rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (hev_pos i).le]
    have hQSS : Q * (S * S) = 1 := by
      rw [hQ_spec, hmul]
      calc U * Matrix.diagonal ev * U.transpose * (U * Matrix.diagonal (fun i => (ev i)⁻¹) * U.transpose)
          = U * Matrix.diagonal ev * (U.transpose * U) * Matrix.diagonal (fun i => (ev i)⁻¹) * U.transpose := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal ev * Matrix.diagonal (fun i => (ev i)⁻¹)) * U.transpose := by
            rw [hU_star_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * U.transpose := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : Matrix.diagonal (fun i => ev i * (ev i)⁻¹) = 1 := by
              ext i j; by_cases hij : i = j
              · subst hij; simp [mul_inv_cancel₀ (hev_pos i).ne']
              · simp [hij]
            rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hU_mul_star]
    exact (Matrix.inv_eq_right_inv hQSS).symm
  have hS_bound : ∀ y : Fin k → ℝ, norm₂ (S.mulVec y) ≤ b⁻¹ * norm₂ y := by
    intro y
    have hsq : norm₂ (S.mulVec y) ^ 2 ≤ (b⁻¹ * norm₂ y) ^ 2 := by
      rw [mul_pow, norm₂_sq, norm₂_sq]
      have hlhs : ∑ i : Fin k, (S.mulVec y i) ^ 2 = dotProduct (S.mulVec y) (S.mulVec y) := by
        simp [dotProduct, sq]
      have horth : ∀ z : Fin k → ℝ, dotProduct (U.mulVec z) (U.mulVec z) = dotProduct z z := by
        intro z
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU_star_mul, Matrix.one_mulVec]
      have horth' : ∀ z : Fin k → ℝ, dotProduct (U.transpose.mulVec z) (U.transpose.mulVec z) = dotProduct z z := by
        intro z
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hU_mul_star, Matrix.one_mulVec]
      rw [hlhs]
      simp only [S, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, horth]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      calc ∑ i : Fin k, ((Real.sqrt (ev i))⁻¹ * U.transpose.mulVec y i) *
              ((Real.sqrt (ev i))⁻¹ * U.transpose.mulVec y i)
          = ∑ i : Fin k, (ev i)⁻¹ * (U.transpose.mulVec y i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : (Real.sqrt (ev i))⁻¹ * (Real.sqrt (ev i))⁻¹ = (ev i)⁻¹ := by
              rw [← _root_.mul_inv_rev, Real.mul_self_sqrt (hev_pos i).le]
            linear_combination (U.transpose.mulVec y i) ^ 2 * h1
        _ ≤ ∑ i : Fin k, (b ^ 2)⁻¹ * (U.transpose.mulVec y i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hb) (hev_ge i)) (sq_nonneg _)
        _ = (b ^ 2)⁻¹ * dotProduct (U.transpose.mulVec y) (U.transpose.mulVec y) := by
            rw [← Finset.mul_sum]; simp [dotProduct, sq]
        _ = (b ^ 2)⁻¹ * dotProduct y y := by rw [horth']
        _ = (b⁻¹) ^ 2 * ∑ i : Fin k, y i ^ 2 := by rw [inv_pow]; simp [dotProduct, sq]
    exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr hb.le) (norm₂_nonneg y))
  refine ⟨hQ_unit, S, hS_posdef, hSS, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  have hnx : 0 ≤ norm₂ x := norm₂_nonneg x
  calc norm₂ (S.mulVec (A.mulVec x))
      ≤ b⁻¹ * norm₂ (A.mulVec x) := hS_bound (A.mulVec x)
    _ ≤ b⁻¹ * (smax A * norm₂ x) := mul_le_mul_of_nonneg_left (norm₂_mulVec_le_smax A x) (inv_nonneg.mpr hb.le)
    _ ≤ b⁻¹ * (a * norm₂ x) := by gcongr
    _ = a / b * norm₂ x := by ring

/-! ### Part 2: 1D & Multivariate Gaussian Integration by Parts and Measure Helpers -/

private lemma hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have heq : gaussianPDFReal 0 1 = fun t : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    ext t; simp [gaussianPDFReal_def]
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h2 := (h1.neg).div_const 2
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
    have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hhalf : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop := hsq.atTop_div_const (by norm_num)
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
        _ ≤ Real.exp (-x / 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hlim : Tendsto (fun x : ℝ => Real.exp (-x / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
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
    congr 1; ext x; simp only [g, gaussianPDF_def]
    exact ENNReal.ofReal_eq_coe_nnreal (gaussianPDFReal_nonneg 0 1 x)
  rw [hg_eq]
  have h := integrable_withDensity_iff_integrable_coe_smul (μ := volume) hg_meas (g := f)
  have hsmul : (fun x => (g x : ℝ) • f x) = fun x => gaussianPDFReal 0 1 x * f x := by
    ext x; rw [smul_eq_mul]; rfl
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
      _ = |f 0| * |x| + M * x ^ 2 := by
          rw [mul_add, mul_comm |x| |f 0|, ← mul_assoc, mul_comm |x| M, mul_assoc, ← sq, sq_abs]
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
  have hdiff_int := h2.sub h1
  have hzero : ∫ x : ℝ, (gaussianPDFReal 0 1 x * f' x -
      gaussianPDFReal 0 1 x * (x * f x)) = 0 := by
    have htend1 := intervalIntegral_tendsto_integral hdiff_int tendsto_neg_atTop_atBot tendsto_id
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
            (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by ext t; simp [gaussianPDFReal_def]
        rw [this]; fun_prop
      exact ((hpc.mul hcont').sub (hpc.mul (continuous_id.mul hf_cont))).intervalIntegrable (-R) R
    have hpos_lim : Tendsto (fun R : ℝ => f R * gaussianPDFReal 0 1 R) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun R => ?_) (tendsto_mul_gaussianPDFReal_atTop |f 0| M)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right (hf_lip R) (gaussianPDFReal_nonneg _ _ _)
    have hneg_lim : Tendsto (fun R : ℝ => f (-R) * gaussianPDFReal 0 1 (-R)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun R => ?_) (tendsto_mul_gaussianPDFReal_atTop |f 0| M)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      have heven : gaussianPDFReal 0 1 (-R) = gaussianPDFReal 0 1 R := by simp [gaussianPDFReal_def]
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

private noncomputable def stdGaussPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)

private lemma isProbabilityMeasure_stdGaussPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGaussPi ι) := by
  unfold stdGaussPi; infer_instance

private lemma integrable_coord_stdGaussPi {ι : Type*} [Fintype ι] (k : ι) :
    Integrable (fun x : ι → ℝ => x k) (stdGaussPi ι) := by
  have hmp : MeasurePreserving (fun x : ι → ℝ => x k) (stdGaussPi ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 1) k
  exact hmp.integrable_comp_of_integrable ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)

private lemma integrable_sq_coord_stdGaussPi {ι : Type*} [Fintype ι] (k : ι) :
    Integrable (fun x : ι → ℝ => (x k) ^ 2) (stdGaussPi ι) := by
  have hmp : MeasurePreserving (fun x : ι → ℝ => x k) (stdGaussPi ι) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : ι => gaussianReal 0 1) k
  exact hmp.integrable_comp_of_integrable ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq)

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
    congr 1; exact Subsingleton.elim _ _
  rw [hpi_eq] at hmp1
  let E : (ι → ℝ) ≃ᵐ ℝ × ({j : ι // j ≠ k} → ℝ) :=
    e1.trans (e2.prodCongr (MeasurableEquiv.refl _))
  have hmpE : MeasurePreserving E (stdGaussPi ι) ((gaussianReal 0 1).prod μ_rest) :=
    (hmp2.prod (MeasurePreserving.id μ_rest)).comp hmp1
  have hsymm_apply : ∀ (t : ℝ) (y : {j : ι // j ≠ k} → ℝ) (j : ι),
      (E.symm (t, y)) j = if h : j = k then t else y ⟨j, h⟩ := by
    intro t y j
    change (e1.symm (e2.symm t, y)) j = _
    by_cases hjk : j = k <;> simp [e1, e2, MeasurableEquiv.piEquivPiSubtypeProd, hjk]
  have hsymm_k : ∀ (t : ℝ) (y : {j : ι // j ≠ k} → ℝ), (E.symm (t, y)) k = t := by
    intro t y; simp [hsymm_apply]
  have hsymm_upd : ∀ (t s : ℝ) (y : {j : ι // j ≠ k} → ℝ),
      Function.update (E.symm (t, y)) k s = E.symm (s, y) := by
    intro t s y; ext j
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
    rw [← h]; refine integral_congr_ae (ae_of_all _ fun ⟨t, y⟩ => by simp [hsymm_k])
  have h_rhs_eq : ∫ x, Φ' x ∂(stdGaussPi ι) =
      ∫ p : ℝ × ({j : ι // j ≠ k} → ℝ), Φ' (E.symm p) ∂((gaussianReal 0 1).prod μ_rest) :=
    (hmpE.symm.integral_comp' (g := Φ')).symm
  have h_lhs_prod_int : Integrable (fun p : ℝ × ({j : ι // j ≠ k} → ℝ) => p.1 * Φ (E.symm p))
      ((gaussianReal 0 1).prod μ_rest) :=
    (hmpE.symm.integrable_comp_of_integrable h_lhs_int).congr (ae_of_all _ fun ⟨t, y⟩ => by simp [hsymm_k])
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
    congr 1; exact Subsingleton.elim _ _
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

private lemma measurePreserving_curry_stdGaussPi (k n : ℕ) :
    @MeasurePreserving (Fin k × Fin n → ℝ) (Mat k n) _ (OMA.S_mo_218326.instMeasurableSpaceMat k n)
      (fun (G : Fin k × Fin n → ℝ) => (Matrix.of fun i j => G (i, j) : Mat k n))
      (stdGaussPi (Fin k × Fin n)) (gaussianMatrix k n) := by
  letI : MeasurableSpace (Mat k n) := OMA.S_mo_218326.instMeasurableSpaceMat k n
  let e : (Fin k × Fin n → ℝ) ≃ᵐ Mat k n :=
    { toFun := fun G => Matrix.of fun i j => G (i, j)
      invFun := fun M p => M p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := by
        change Measurable (α := Fin k × Fin n → ℝ) (β := Fin k → Fin n → ℝ) (fun G i j => G (i, j))
        exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
          measurable_pi_apply (i, j)
      measurable_invFun := by
        change Measurable (α := Fin k → Fin n → ℝ) (β := Fin k × Fin n → ℝ) (fun M p => M p.1 p.2)
        exact measurable_pi_lambda _ fun p =>
          (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hsymm : MeasurePreserving e.symm (gaussianMatrix k n)
      (stdGaussPi (Fin k × Fin n)) := by
    refine ⟨e.symm.measurable, ?_⟩
    unfold stdGaussPi
    refine (Measure.pi_eq fun w hw => ?_).symm
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hw)]
    have hpre : e.symm ⁻¹' Set.univ.pi w =
        Set.univ.pi fun i : Fin k => Set.univ.pi fun j : Fin n => w (i, j) := by
      ext M
      exact ⟨fun h i _ j _ => h (i, j) trivial, fun h ⟨i, j⟩ _ => h i trivial j trivial⟩
    rw [hpre]
    unfold gaussianMatrix
    change (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin n => gaussianReal 0 1)
        (Set.univ.pi fun i : Fin k => Set.univ.pi fun j : Fin n => w (i, j)) = _
    rw [Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Fintype.prod_prod_type]
  exact hsymm.symm

private lemma expected_norm_stdGaussPi_le_sqrt (k : ℕ) :
    ∫ x : Fin k → ℝ, ‖WithLp.toLp 2 x‖ ∂(stdGaussPi (Fin k)) ≤ Real.sqrt k := by
  letI : IsProbabilityMeasure (stdGaussPi (Fin k)) := isProbabilityMeasure_stdGaussPi (Fin k)
  have hc : Continuous (fun x : Fin k → ℝ => ‖WithLp.toLp 2 x‖) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 _)
  have hint_sq : Integrable (fun x : Fin k → ℝ => ‖WithLp.toLp 2 x‖ ^ 2) (stdGaussPi (Fin k)) := by
    have heq : (fun x : Fin k → ℝ => ‖WithLp.toLp 2 x‖ ^ 2) = fun x => ∑ i : Fin k, (x i) ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact integrable_finset_sum Finset.univ fun i _ => integrable_sq_coord_stdGaussPi i
  have hint_norm : Integrable (fun x : Fin k → ℝ => ‖WithLp.toLp 2 x‖) (stdGaussPi (Fin k)) := by
    refine ((integrable_const (1 : ℝ)).add hint_sq).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (WithLp.toLp 2 x), sq_nonneg (‖WithLp.toLp 2 x‖ - 1)]
  have hE_sq : ∫ x : Fin k → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 ∂(stdGaussPi (Fin k)) = k := by
    have heq : (fun x : Fin k → ℝ => ‖WithLp.toLp 2 x‖ ^ 2) = fun x => ∑ i : Fin k, (x i) ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq, integral_finset_sum _ fun i _ => integrable_sq_coord_stdGaussPi i]
    simp [integral_sq_coord_stdGaussPi]
  have hvar : 0 ≤ ∫ x : Fin k → ℝ,
      (‖WithLp.toLp 2 x‖ - ∫ y, ‖WithLp.toLp 2 y‖ ∂(stdGaussPi (Fin k))) ^ 2 ∂(stdGaussPi (Fin k)) :=
    integral_nonneg fun _ => sq_nonneg _
  set μ := ∫ y : Fin k → ℝ, ‖WithLp.toLp 2 y‖ ∂(stdGaussPi (Fin k))
  have hexp : ∫ x : Fin k → ℝ, (‖WithLp.toLp 2 x‖ - μ) ^ 2 ∂(stdGaussPi (Fin k)) =
      (∫ x, ‖WithLp.toLp 2 x‖ ^ 2 ∂(stdGaussPi (Fin k))) - μ ^ 2 := by
    have heq : (fun x : Fin k → ℝ => (‖WithLp.toLp 2 x‖ - μ) ^ 2) =
        fun x => (‖WithLp.toLp 2 x‖ ^ 2 - (2 * μ) * ‖WithLp.toLp 2 x‖) + μ ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x : Fin k → ℝ => ‖WithLp.toLp 2 x‖ ^ 2 - (2 * μ) * ‖WithLp.toLp 2 x‖)
        (stdGaussPi (Fin k)) := hint_sq.sub (hint_norm.const_mul _)
    rw [heq, integral_add hsub_int (integrable_const _),
        integral_sub hint_sq (hint_norm.const_mul _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  rw [hexp, hE_sq] at hvar
  have hsqk : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg k)
  nlinarith [Real.sqrt_nonneg (k : ℝ)]

/-! ### Part 3: Sharp Gaussian Concentration via OU Log-Sobolev & Herbst -/

private lemma measurePreserving_stdGauss_linear_comb_1d {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (fun p : ℝ × ℝ => a * p.1 + b * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  have hind : IndepFun (fun p : ℝ × ℝ => a * p.1) (fun p : ℝ × ℝ => b * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    indepFun_prod₀ (measurable_const_mul a).aemeasurable (measurable_const_mul b).aemeasurable
  have h1 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => a * p.1) =
      gaussianReal 0 ⟨a ^ 2, sq_nonneg a⟩ := by
    have hcomp : (fun p : ℝ × ℝ => a * p.1) = (fun x => a * x) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_mul a) measurable_fst, Measure.map_fst_prod]
    simp only [measure_univ, one_smul]
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · exact Subtype.ext (by simp)
  have h2 : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => b * p.2) =
      gaussianReal 0 ⟨b ^ 2, sq_nonneg b⟩ := by
    have hcomp : (fun p : ℝ × ℝ => b * p.2) = (fun x => b * x) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_mul b) measurable_snd, Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · exact Subtype.ext (by simp)
  have hadd := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have hfun : (fun p : ℝ × ℝ => a * p.1 + b * p.2) = (fun p => a * p.1) + (fun p => b * p.2) := rfl
  rw [hfun, hadd]
  congr 1
  · ring
  · exact Subtype.ext (by change a ^ 2 + b ^ 2 = 1; exact hab)

private lemma measurePreserving_stdGauss_linear_comb_pi {ι : Type*} [Fintype ι]
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => fun k => a * p.1 k + b * p.2 k)
      ((stdGaussPi ι).prod (stdGaussPi ι)) (stdGaussPi ι) := by
  have h1 := (MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)).symm
  have h2 := MeasureTheory.measurePreserving_pi
    (fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ : ι => gaussianReal 0 1)
    (f := fun _ (p : ℝ × ℝ) => a * p.1 + b * p.2)
    (fun _ => measurePreserving_stdGauss_linear_comb_1d hab)
  exact h2.comp h1

private lemma hasDerivAt_gaussian_mollify_1d {h : ℝ → ℝ} {R δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous h) (hR : ∀ t, |h t| ≤ R) (x0 : ℝ) :
    HasDerivAt (fun x => ∫ z, h (x + δ * z) ∂(gaussianReal 0 1))
      (δ⁻¹ * ∫ z, z * h (x0 + δ * z) ∂(gaussianReal 0 1)) x0 ∧
    HasDerivAt (fun x => δ⁻¹ * ∫ z, z * h (x + δ * z) ∂(gaussianReal 0 1))
      (δ⁻¹ ^ 2 * ∫ z, (z ^ 2 - 1) * h (x0 + δ * z) ∂(gaussianReal 0 1)) x0 := by
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 0)
  -- Rewrite both integrals over Lebesgue measure via substitution y = x + δ * z:
  let K : ℝ → ℝ → ℝ := fun x y => (δ * √(2 * Real.pi))⁻¹ * Real.exp (-((y - x) ^ 2) / (2 * δ ^ 2))
  let K1 : ℝ → ℝ → ℝ := fun x y => ((y - x) / δ ^ 2) * K x y
  let K2 : ℝ → ℝ → ℝ := fun x y => (((y - x) / δ) ^ 2 - 1) / δ ^ 2 * K x y
  have hchg_aff : ∀ (F : ℝ → ℝ) (x : ℝ), ∫ z : ℝ, F (δ * z + x) = δ⁻¹ * ∫ y : ℝ, F y := by
    intro F x
    have h1 := Measure.integral_comp_mul_left (fun u => F (u + x)) δ
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hδ)] at h1
    rw [h1, integral_add_right_eq_self]
  have hK_eq : ∀ x : ℝ, ∫ z, h (x + δ * z) ∂(gaussianReal 0 1) = ∫ y, h y * K x y := by
    intro x
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    have hchg := hchg_aff (fun y => h y * K x y) x
    have hrew : (fun z : ℝ => gaussianPDFReal 0 1 z * h (x + δ * z)) =
        fun z => δ * (h (δ * z + x) * K x (δ * z + x)) := by
      ext z
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, K]
      have h1 : δ * z + x - x = δ * z := by ring
      have h2 : -((δ * z) ^ 2) / (2 * δ ^ 2) = -(z ^ 2) / 2 := by field_simp [hδ.ne']
      rw [add_comm x (δ * z), h1, h2]
      field_simp [hδ.ne']
    rw [hrew, integral_const_mul, hchg, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  have hK1_eq : ∀ x : ℝ, δ⁻¹ * ∫ z, z * h (x + δ * z) ∂(gaussianReal 0 1) = ∫ y, h y * K1 x y := by
    intro x
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    have hchg := hchg_aff (fun y => h y * K1 x y) x
    have hrew : (fun z : ℝ => δ⁻¹ * (gaussianPDFReal 0 1 z * (z * h (x + δ * z)))) =
        fun z => δ * (h (δ * z + x) * K1 x (δ * z + x)) := by
      ext z
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, K1, K]
      have h1 : δ * z + x - x = δ * z := by ring
      have h2 : -((δ * z) ^ 2) / (2 * δ ^ 2) = -(z ^ 2) / 2 := by field_simp [hδ.ne']
      rw [add_comm x (δ * z), h1, h2]
      field_simp [hδ.ne']
    rw [← integral_const_mul, hrew, integral_const_mul, hchg, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  have hK2_eq : ∀ x : ℝ, δ⁻¹ ^ 2 * ∫ z, (z ^ 2 - 1) * h (x + δ * z) ∂(gaussianReal 0 1) =
      ∫ y, h y * K2 x y := by
    intro x
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    have hchg := hchg_aff (fun y => h y * K2 x y) x
    have hrew : (fun z : ℝ => δ⁻¹ ^ 2 * (gaussianPDFReal 0 1 z * ((z ^ 2 - 1) * h (x + δ * z)))) =
        fun z => δ * (h (δ * z + x) * K2 x (δ * z + x)) := by
      ext z
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, K2, K]
      have h1 : δ * z + x - x = δ * z := by ring
      have h2 : -((δ * z) ^ 2) / (2 * δ ^ 2) = -(z ^ 2) / 2 := by field_simp [hδ.ne']
      rw [add_comm x (δ * z), h1, h2]
      field_simp [hδ.ne']
    rw [← integral_const_mul, hrew, integral_const_mul, hchg, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  -- Pointwise derivatives of K and K1:
  have hd_sub : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => y - t) (-1) x := by
    intro x y
    have h := (hasDerivAt_const x y).sub (hasDerivAt_id x)
    rw [zero_sub] at h
    exact h
  have hd_exp_arg : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => -((y - t) ^ 2) / (2 * δ ^ 2)) ((y - x) / δ ^ 2) x := by
    intro x y
    have hb := ((hd_sub x y).pow 2).neg.div_const (2 * δ ^ 2)
    have hval : -(((2 : ℕ) : ℝ) * (y - x) ^ (2 - 1) * -1) / (2 * δ ^ 2) = (y - x) / δ ^ 2 := by
      norm_num; ring
    exact hval ▸ hb
  have hdK : ∀ x y, HasDerivAt (fun t => h y * K t y) (h y * K1 x y) x := by
    intro x y
    have h2 := (((hd_exp_arg x y).exp).const_mul (δ * √(2 * Real.pi))⁻¹).const_mul (h y)
    have hval : h y * ((δ * √(2 * Real.pi))⁻¹ * (Real.exp (-((y - x) ^ 2) / (2 * δ ^ 2)) * ((y - x) / δ ^ 2))) =
        h y * K1 x y := by simp only [K1, K]; ring
    exact hval ▸ h2
  have hdK1 : ∀ x y, HasDerivAt (fun t => h y * K1 t y) (h y * K2 x y) x := by
    intro x y
    have h1 : HasDerivAt (fun t => (y - t) / δ ^ 2) (-(1 / δ ^ 2)) x := by
      have := (hd_sub x y).div_const (δ ^ 2)
      have hval : (-1 : ℝ) / δ ^ 2 = -(1 / δ ^ 2) := by ring
      exact hval ▸ this
    have h2 : HasDerivAt (fun t => K t y) (K1 x y) x := by
      have h3 := ((hd_exp_arg x y).exp).const_mul (δ * √(2 * Real.pi))⁻¹
      have hval : (δ * √(2 * Real.pi))⁻¹ * (Real.exp (-((y - x) ^ 2) / (2 * δ ^ 2)) * ((y - x) / δ ^ 2)) =
          K1 x y := by simp only [K1, K]; ring
      exact hval ▸ h3
    have h3 := (h1.mul h2).const_mul (h y)
    have hval : h y * (-(1 / δ ^ 2) * K x y + (y - x) / δ ^ 2 * K1 x y) = h y * K2 x y := by
      simp only [K2, K1]; field_simp [hδ.ne']; ring
    exact hval ▸ h3
  -- Dominated bound on ball(x0, 1) using -(y - x)^2 <= -(y - x0)^2 / 2 + 1:
  have hexp_dom : ∀ x y, x ∈ Metric.ball x0 1 →
      Real.exp (-((y - x) ^ 2) / (2 * δ ^ 2)) ≤
        Real.exp (1 / (2 * δ ^ 2)) * Real.exp (-((y - x0) ^ 2) / (4 * δ ^ 2)) := by
    intro x y hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (y - x0) ^ 2 ≤ 2 * (y - x) ^ 2 + 2 * (x - x0) ^ 2 := by
      nlinarith [sq_nonneg ((y - x) - (x - x0))]
    have hx1 : (x - x0) ^ 2 ≤ 1 := by nlinarith [abs_lt.mp hx]
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have h1 : (y - x0) ^ 2 ≤ 2 * (y - x) ^ 2 + 2 := by linarith
    have hle : -((y - x) ^ 2) / (2 * δ ^ 2) ≤ (2 - (y - x0) ^ 2) / (4 * δ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc -((y - x) ^ 2) / (2 * δ ^ 2)
        ≤ (2 - (y - x0) ^ 2) / (4 * δ ^ 2) := hle
      _ = 1 / (2 * δ ^ 2) + -((y - x0) ^ 2) / (4 * δ ^ 2) := by ring
  have hpoly_int : ∀ (a : ℝ) (p : ℕ), 0 < a →
      Integrable (fun y : ℝ => (|y - x0| + 1) ^ p * Real.exp (-a * (y - x0) ^ 2)) volume := by
    intro a p ha
    have hshift : Integrable (fun u : ℝ => (|u| + 1) ^ p * Real.exp (-a * u ^ 2)) volume := by
      have h1 : Integrable (fun u : ℝ => (|u| + 1) ^ p * Real.exp (-(a / 2) * u ^ 2) *
          Real.exp (-(a / 2) * u ^ 2)) volume := by
        -- (|u| + 1)^p * exp(-(a/2) u^2) is continuous and tends to 0 at ±∞, hence bounded!
        have hdom_bd : ∃ C : ℝ, ∀ u : ℝ, (|u| + 1) ^ p * Real.exp (-(a / 2) * u ^ 2) ≤ C := by
          have ha2 : 0 < a / 2 := half_pos ha
          -- Use (|u| + 1)^p <= 2^p * (|u|^p + 1) and |u|^p * exp(-(a/2) u^2) <= ((p / a) ^ p) ...
          -- Even simpler: exp((a/2) u^2) >= ((a/2) u^2)^p / p! via Real.pow_div_factorial_le_exp!
          refine ⟨(2 : ℝ) ^ p * (1 + ((p.factorial : ℝ) / (a / 2) ^ p + 1)), fun u => ?_⟩
          have hpow : (|u| + 1) ^ p ≤ (2 : ℝ) ^ p * (|u| ^ p + 1) := by
            rcases le_total |u| 1 with hu | hu
            · calc (|u| + 1) ^ p ≤ (1 + 1) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
                _ = 2 ^ p * 1 := by ring
                _ ≤ 2 ^ p * (|u| ^ p + 1) := by gcongr; linarith [pow_nonneg (abs_nonneg u) p]
            · calc (|u| + 1) ^ p ≤ (|u| + |u|) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
                _ = 2 ^ p * |u| ^ p := by rw [← two_mul, mul_pow]
                _ ≤ 2 ^ p * (|u| ^ p + 1) := by gcongr; linarith
          have hterm : |u| ^ p * Real.exp (-(a / 2) * u ^ 2) ≤ (p.factorial : ℝ) / (a / 2) ^ p + 1 := by
            by_cases hu : |u| ≤ 1
            · calc |u| ^ p * Real.exp (-(a / 2) * u ^ 2)
                  ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg u) hu)
                      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])) (Real.exp_nonneg _) zero_le_one
                _ ≤ (p.factorial : ℝ) / (a / 2) ^ p + 1 := by linarith [div_nonneg (Nat.cast_nonneg p.factorial) (pow_nonneg ha2.le p)]
            · push_neg at hu
              have hu2 : |u| ^ p ≤ (u ^ 2) ^ p := by
                rw [← sq_abs u]
                exact pow_le_pow_left₀ (abs_nonneg u) (by nlinarith) p
              have hexp_ge := Real.pow_div_factorial_le_exp ((a / 2) * u ^ 2) (by positivity) p
              rw [mul_pow] at hexp_ge
              have hinv : Real.exp (-(a / 2) * u ^ 2) = (Real.exp ((a / 2) * u ^ 2))⁻¹ := by
                rw [← Real.exp_neg]; congr 1; ring
              rw [hinv]
              have hpos_e : 0 < Real.exp ((a / 2) * u ^ 2) := Real.exp_pos _
              have hle1 : (u ^ 2) ^ p * (Real.exp ((a / 2) * u ^ 2))⁻¹ ≤ (p.factorial : ℝ) / (a / 2) ^ p := by
                rw [mul_inv_le_iff₀ hpos_e, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha2 p)]
                have hfac : (0 : ℝ) < p.factorial := Nat.cast_pos.mpr (Nat.factorial_pos p)
                have := (div_le_iff₀ hfac).mp hexp_ge
                nlinarith
              have := mul_le_mul_of_nonneg_right hu2 (inv_nonneg.mpr hpos_e.le)
              linarith
          have hexp1 : Real.exp (-(a / 2) * u ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
          calc (|u| + 1) ^ p * Real.exp (-(a / 2) * u ^ 2)
              ≤ (2 ^ p * (|u| ^ p + 1)) * Real.exp (-(a / 2) * u ^ 2) := by gcongr
            _ = 2 ^ p * (|u| ^ p * Real.exp (-(a / 2) * u ^ 2) + Real.exp (-(a / 2) * u ^ 2)) := by ring
            _ ≤ 2 ^ p * (((p.factorial : ℝ) / (a / 2) ^ p + 1) + 1) := by gcongr
            _ = 2 ^ p * (1 + ((p.factorial : ℝ) / (a / 2) ^ p + 1)) := by ring
        obtain ⟨C, hC⟩ := hdom_bd
        refine ((integrable_exp_neg_mul_sq (half_pos ha)).const_mul C).mono' (by fun_prop)
          (ae_of_all _ fun u => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hC u) (Real.exp_nonneg _)
      refine h1.congr (ae_of_all _ fun u => ?_)
      dsimp only
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have := hshift.comp_sub_right x0
    simpa using this
  have hbound1_int : Integrable (fun y : ℝ =>
      R * ((δ * √(2 * Real.pi))⁻¹ * Real.exp (1 / (2 * δ ^ 2)) / δ ^ 2) *
        ((|y - x0| + 1) ^ 1 * Real.exp (-(1 / (4 * δ ^ 2)) * (y - x0) ^ 2))) volume :=
    (hpoly_int (1 / (4 * δ ^ 2)) 1 (by positivity)).const_mul _
  have hbound2_int : Integrable (fun y : ℝ =>
      R * ((δ * √(2 * Real.pi))⁻¹ * Real.exp (1 / (2 * δ ^ 2)) / δ ^ 2) *
        (((1 / δ ^ 2) * ((|y - x0| + 1) ^ 2 * Real.exp (-(1 / (4 * δ ^ 2)) * (y - x0) ^ 2))) +
         ((|y - x0| + 1) ^ 0 * Real.exp (-(1 / (4 * δ ^ 2)) * (y - x0) ^ 2)))) volume :=
    (((hpoly_int (1 / (4 * δ ^ 2)) 2 (by positivity)).const_mul _).add
      (hpoly_int (1 / (4 * δ ^ 2)) 0 (by positivity))).const_mul _
  have hK_int : ∀ x, Integrable (fun y => h y * K x y) volume := by
    intro x
    have hcont_f : Continuous (fun y => h y * K x y) := hcont.mul (by unfold K; fun_prop)
    have hdom' : Integrable (fun y => R * (δ * √(2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * δ ^ 2)) * (y - x) ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * δ ^ 2))).comp_sub_right x).const_mul _
    refine hdom'.mono' hcont_f.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hKnn : 0 ≤ K x y := by unfold K; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKnn]
    have heq : -((y - x) ^ 2) / (2 * δ ^ 2) = -(1 / (2 * δ ^ 2)) * (y - x) ^ 2 := by ring
    unfold K; rw [heq, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hR y) (by positivity)
  have hK1_int : ∀ x, Integrable (fun y => h y * K1 x y) volume := by
    intro x
    have hcont_f : Continuous (fun y => h y * K1 x y) := hcont.mul (by unfold K1 K; fun_prop)
    have hdom' : Integrable (fun y => R * ((δ * √(2 * Real.pi))⁻¹ / δ ^ 2) *
        ((|y - x| + 1) ^ 1 * Real.exp (-(1 / (2 * δ ^ 2)) * (y - x) ^ 2))) volume := by
      have hsh := (hpoly_int (1 / (2 * δ ^ 2)) 1 (by positivity)).comp_add_right (x0 - x)
      have heq_sh : (fun y : ℝ => (|y + (x0 - x) - x0| + 1) ^ 1 * Real.exp (-(1 / (2 * δ ^ 2)) * (y + (x0 - x) - x0) ^ 2)) =
          fun y => (|y - x| + 1) ^ 1 * Real.exp (-(1 / (2 * δ ^ 2)) * (y - x) ^ 2) := by
        ext y; ring_nf
      rw [heq_sh] at hsh
      exact hsh.const_mul _
    refine hdom'.mono' hcont_f.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hKnn : 0 ≤ K x y := by unfold K; positivity
    rw [Real.norm_eq_abs, abs_mul]
    simp only [K1]
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hδ), abs_of_nonneg hKnn]
    simp only [K]
    have heq : -((y - x) ^ 2) / (2 * δ ^ 2) = -(1 / (2 * δ ^ 2)) * (y - x) ^ 2 := by ring
    rw [heq, pow_one]
    have h1 : |y - x| ≤ |y - x| + 1 := by linarith
    have h2 : |h y| ≤ R := hR y
    have h3 : 0 ≤ (δ * √(2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * δ ^ 2)) * (y - x) ^ 2) := by positivity
    have h4 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    calc |h y| * (|y - x| / δ ^ 2 * ((δ * √(2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * δ ^ 2)) * (y - x) ^ 2)))
        ≤ R * ((|y - x| + 1) / δ ^ 2 * ((δ * √(2 * Real.pi))⁻¹ * Real.exp (-(1 / (2 * δ ^ 2)) * (y - x) ^ 2))) := by
          gcongr
      _ = R * ((δ * √(2 * Real.pi))⁻¹ / δ ^ 2) * ((|y - x| + 1) * Real.exp (-(1 / (2 * δ ^ 2)) * (y - x) ^ 2)) := by ring
  constructor
  · simp_rw [hK_eq, hK1_eq]
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun x y => h y * K x y) (F' := fun x y => h y * K1 x y)
      (s := Metric.ball x0 1) (Metric.ball_mem_nhds x0 zero_lt_one)
      (Eventually.of_forall fun x => (hcont.mul (by unfold K; fun_prop)).aestronglyMeasurable)
      (hK_int x0)
      (hcont.mul (by unfold K1 K; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y x hx => ?_) hbound1_int (ae_of_all _ fun y x _ => hdK x y)
    · exact h.2
    · have hKnn : 0 ≤ K x y := by unfold K; positivity
      rw [Real.norm_eq_abs, abs_mul]
      simp only [K1]
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hδ), abs_of_nonneg hKnn, pow_one]
      simp only [K]
      have hxy : |y - x| ≤ |y - x0| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have := abs_sub_le y x0 x
        rw [abs_sub_comm x0 x] at this
        linarith
      have hhy : |h y| ≤ R := hR y
      have hex := hexp_dom x y hx
      have heq : -((y - x0) ^ 2) / (4 * δ ^ 2) = -(1 / (4 * δ ^ 2)) * (y - x0) ^ 2 := by ring
      rw [heq] at hex
      calc |h y| * (|y - x| / δ ^ 2 * ((δ * √(2 * Real.pi))⁻¹ * Real.exp (-((y - x) ^ 2) / (2 * δ ^ 2))))
          ≤ R * ((|y - x0| + 1) / δ ^ 2 * ((δ * √(2 * Real.pi))⁻¹ *
              (Real.exp (1 / (2 * δ ^ 2)) * Real.exp (-(1 / (4 * δ ^ 2)) * (y - x0) ^ 2)))) := by gcongr
        _ = R * ((δ * √(2 * Real.pi))⁻¹ * Real.exp (1 / (2 * δ ^ 2)) / δ ^ 2) *
              ((|y - x0| + 1) * Real.exp (-(1 / (4 * δ ^ 2)) * (y - x0) ^ 2)) := by ring
  · simp_rw [hK1_eq, hK2_eq]
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun x y => h y * K1 x y) (F' := fun x y => h y * K2 x y)
      (s := Metric.ball x0 1) (Metric.ball_mem_nhds x0 zero_lt_one)
      (Eventually.of_forall fun x => (hcont.mul (by unfold K1 K; fun_prop)).aestronglyMeasurable)
      (hK1_int x0)
      (hcont.mul (by unfold K2 K; fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y x hx => ?_) hbound2_int (ae_of_all _ fun y x _ => hdK1 x y)
    · exact h.2
    · have hKnn : 0 ≤ K x y := by unfold K; positivity
      rw [Real.norm_eq_abs, abs_mul]
      simp only [K2]
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hδ), abs_of_nonneg hKnn, pow_zero, one_mul]
      simp only [K]
      have hxy : |y - x| ≤ |y - x0| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have := abs_sub_le y x0 x
        rw [abs_sub_comm x0 x] at this
        linarith
      have hhy : |h y| ≤ R := hR y
      have hmid : |((y - x) / δ) ^ 2 - 1| ≤ (1 / δ ^ 2) * (|y - x0| + 1) ^ 2 + 1 := by
        calc |((y - x) / δ) ^ 2 - 1|
            ≤ |((y - x) / δ) ^ 2| + |1| := abs_sub _ _
          _ = (y - x) ^ 2 / δ ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg _), div_pow, abs_one]
          _ = (1 / δ ^ 2) * |y - x| ^ 2 + 1 := by rw [sq_abs]; ring
          _ ≤ (1 / δ ^ 2) * (|y - x0| + 1) ^ 2 + 1 := by gcongr
      have hex := hexp_dom x y hx
      have heq : -((y - x0) ^ 2) / (4 * δ ^ 2) = -(1 / (4 * δ ^ 2)) * (y - x0) ^ 2 := by ring
      rw [heq] at hex
      calc |h y| * (|((y - x) / δ) ^ 2 - 1| / δ ^ 2 * ((δ * √(2 * Real.pi))⁻¹ * Real.exp (-((y - x) ^ 2) / (2 * δ ^ 2))))
          ≤ R * (((1 / δ ^ 2) * (|y - x0| + 1) ^ 2 + 1) / δ ^ 2 * ((δ * √(2 * Real.pi))⁻¹ *
              (Real.exp (1 / (2 * δ ^ 2)) * Real.exp (-(1 / (4 * δ ^ 2)) * (y - x0) ^ 2)))) := by gcongr
        _ = R * ((δ * √(2 * Real.pi))⁻¹ * Real.exp (1 / (2 * δ ^ 2)) / δ ^ 2) *
              (1 / δ ^ 2 * ((|y - x0| + 1) ^ 2 * Real.exp (-(1 / (4 * δ ^ 2)) * (y - x0) ^ 2)) +
               Real.exp (-(1 / (4 * δ ^ 2)) * (y - x0) ^ 2)) := by ring

private lemma hasDerivAt_comp_pi_of_partial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {f' : ι → (ι → ℝ) → ℝ}
    (hcont' : ∀ k, Continuous (f' k))
    (hderiv : ∀ k x, HasDerivAt (fun t => f (Function.update x k t)) (f' k x) (x k))
    {γ : ℝ → ι → ℝ} {γ' : ι → ℝ} {u0 : ℝ}
    (hγ : ∀ k, HasDerivAt (fun u => γ u k) (γ' k) u0) :
    HasDerivAt (fun u => f (γ u)) (∑ k : ι, f' k (γ u0) * γ' k) u0 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  -- Build telescoping interpolation y_j(u) agreeing with γ u on indices < j and γ u0 on >= j.
  let y : Fin (Fintype.card ι + 1) → ℝ → ι → ℝ := fun j u k =>
    if (e.symm k).val < j.val then γ u k else γ u0 k
  have hy0 : ∀ u, y 0 u = γ u0 := fun u => by ext k; simp [y]
  have hy_last : ∀ u, y (Fin.last _) u = γ u := fun u => by
    ext k; simp [y, (e.symm k).isLt]
  have hy_step : ∀ (j : Fin (Fintype.card ι)) (u : ℝ),
      y j.succ u = Function.update (y j.castSucc u) (e j) (γ u (e j)) := by
    intro j u; ext k
    by_cases hk : k = e j
    · subst hk; simp [y]
    · have hne : (e.symm k).val ≠ j.val := fun h => hk (by
        have : e.symm k = j := Fin.ext h
        simpa using congrArg e this)
      simp only [Function.update_of_ne hk, y, Fin.val_succ, Fin.val_castSucc]
      have hiff : (e.symm k).val < j.val + 1 ↔ (e.symm k).val < j.val := by omega
      simp [hiff]
  have hy_cast_ej : ∀ (j : Fin (Fintype.card ι)) (u : ℝ),
      y j.castSucc u (e j) = γ u0 (e j) := fun j u => by simp [y]
  have hy_cont : ∀ (j : Fin (Fintype.card ι + 1)), ContinuousAt (y j) u0 := by
    intro j
    refine continuousAt_pi.mpr fun k => ?_
    by_cases hk : (e.symm k).val < j.val
    · simp only [y, if_pos hk]; exact (hγ k).continuousAt
    · simp only [y, if_neg hk]; exact continuousAt_const
  have hy_u0 : ∀ j, y j u0 = γ u0 := fun j => by ext k; simp [y]
  have hstep_deriv : ∀ j : Fin (Fintype.card ι),
      HasDerivAt (fun u => f (y j.succ u) - f (y j.castSucc u))
        (f' (e j) (γ u0) * γ' (e j)) u0 := by
    intro j
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hval0 : f (y j.succ u0) - f (y j.castSucc u0) = 0 := by rw [hy_u0, hy_u0, sub_self]
    simp only [hval0, sub_zero, smul_eq_mul]
    have hγj : Tendsto (fun t : ℝ => t⁻¹ * (γ (u0 + t) (e j) - γ u0 (e j))) (𝓝[≠] 0) (𝓝 (γ' (e j))) := by
      simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp (hγ (e j)))
    -- Define quotient factor q(t) = f'(e j)(update (y j.castSucc (u0 + t)) (e j) ξ(t)) via MVT:
    have hex_ξ : ∀ t : ℝ, ∃ ξ : ℝ,
        |ξ - γ u0 (e j)| ≤ |γ (u0 + t) (e j) - γ u0 (e j)| ∧
        f (y j.succ (u0 + t)) - f (y j.castSucc (u0 + t)) =
          f' (e j) (Function.update (y j.castSucc (u0 + t)) (e j) ξ) *
            (γ (u0 + t) (e j) - γ u0 (e j)) := by
      intro t
      let x := y j.castSucc (u0 + t)
      let a := γ u0 (e j)
      let b := γ (u0 + t) (e j)
      have hx_ej : x (e j) = a := hy_cast_ej j (u0 + t)
      have hsucc : y j.succ (u0 + t) = Function.update x (e j) b := hy_step j (u0 + t)
      have hcast : y j.castSucc (u0 + t) = Function.update x (e j) a := by
        rw [← hx_ej, Function.update_eq_self]
      by_cases hab : a = b
      · refine ⟨a, by simp [a, b, hab], ?_⟩
        rw [hsucc, hcast, hab, sub_self]
        have hba : γ (u0 + t) (e j) - γ u0 (e j) = 0 := sub_eq_zero.mpr hab.symm
        rw [hba, mul_zero]
      · rcases lt_or_gt_of_ne hab with hlt | hgt
        · obtain ⟨ξ, ⟨hξa, hξb⟩, hslope⟩ := exists_hasDerivAt_eq_slope
            (fun s => f (Function.update x (e j) s))
            (fun s => f' (e j) (Function.update x (e j) s)) hlt
            (fun s _ => by
              have hd := hderiv (e j) (Function.update x (e j) s)
              simp only [Function.update_self, Function.update_idem] at hd
              exact hd.continuousAt.continuousWithinAt)
            (fun s _ => by
              have hd := hderiv (e j) (Function.update x (e j) s)
              simp only [Function.update_self, Function.update_idem] at hd
              exact hd)
          refine ⟨ξ, ?_, ?_⟩
          · rw [abs_of_pos (sub_pos.mpr hξa), abs_of_pos (sub_pos.mpr hlt)]; linarith
          · rw [hsucc, hcast, Function.update_idem]
            have hba : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
            have := (eq_div_iff hba).mp hslope
            change f (Function.update x (e j) b) - f (Function.update x (e j) a) =
              f' (e j) (Function.update x (e j) ξ) * (b - a)
            linarith
        · obtain ⟨ξ, ⟨hξb, hξa⟩, hslope⟩ := exists_hasDerivAt_eq_slope
            (fun s => f (Function.update x (e j) s))
            (fun s => f' (e j) (Function.update x (e j) s)) hgt
            (fun s _ => by
              have hd := hderiv (e j) (Function.update x (e j) s)
              simp only [Function.update_self, Function.update_idem] at hd
              exact hd.continuousAt.continuousWithinAt)
            (fun s _ => by
              have hd := hderiv (e j) (Function.update x (e j) s)
              simp only [Function.update_self, Function.update_idem] at hd
              exact hd)
          refine ⟨ξ, ?_, ?_⟩
          · rw [abs_of_neg (sub_neg.mpr hξa), abs_of_neg (sub_neg.mpr hgt)]; linarith
          · rw [hsucc, hcast, Function.update_idem]
            have hab' : a - b ≠ 0 := (sub_pos.mpr hgt).ne'
            have := (eq_div_iff hab').mp hslope
            change f (Function.update x (e j) b) - f (Function.update x (e j) a) =
              f' (e j) (Function.update x (e j) ξ) * (b - a)
            linarith
    choose ξ hξ_bd hξ_eq using hex_ξ
    have hadd_u0 : Tendsto (fun t : ℝ => u0 + t) (𝓝[≠] 0) (𝓝 u0) := by
      have h : ContinuousAt (fun t : ℝ => u0 + t) 0 := continuousAt_const.add continuousAt_id
      have ht := h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa using ht
    have hξ_tend : Tendsto ξ (𝓝[≠] 0) (𝓝 (γ u0 (e j))) := by
      have h0 : Tendsto (fun t : ℝ => |γ (u0 + t) (e j) - γ u0 (e j)|) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Tendsto (fun t : ℝ => γ (u0 + t) (e j)) (𝓝[≠] 0) (𝓝 (γ u0 (e j))) :=
          ((hγ (e j)).continuousAt.tendsto).comp hadd_u0
        have h1 := (hc.sub (tendsto_const_nhds (x := γ u0 (e j)))).abs
        simpa using h1
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => by simpa [Real.norm_eq_abs] using hξ_bd t) h0
    have hpt_tend : Tendsto (fun t => Function.update (y j.castSucc (u0 + t)) (e j) (ξ t))
        (𝓝[≠] 0) (𝓝 (γ u0)) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      by_cases hk : k = e j
      · subst hk; simpa using hξ_tend
      · simp only [Function.update_of_ne hk]
        have hc := ((hy_cont j.castSucc).tendsto).comp hadd_u0
        simpa [hy_u0] using (tendsto_pi_nhds.mp hc k)
    have hf'_tend : Tendsto (fun t => f' (e j) (Function.update (y j.castSucc (u0 + t)) (e j) (ξ t)))
        (𝓝[≠] 0) (𝓝 (f' (e j) (γ u0))) :=
      ((hcont' (e j)).continuousAt.tendsto).comp hpt_tend
    have hprod := hf'_tend.mul hγj
    refine hprod.congr fun t => ?_
    rw [hξ_eq t]; ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => hstep_deriv j)
  have hfin_tele : ∀ (n : ℕ) (F : Fin (n + 1) → ℝ),
      ∑ j : Fin n, (F j.succ - F j.castSucc) = F (Fin.last n) - F 0 := by
    intro n
    induction n with
    | zero => intro F; simp
    | succ n ih =>
      intro F
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin n, i.castSucc.succ = i.succ.castSucc := fun _ => rfl
      simp_rw [hcast]
      rw [ih (fun j => F j.castSucc)]
      simp only [Fin.castSucc_zero, Fin.succ_last]
      ring
  have htele : (fun u => ∑ j : Fin (Fintype.card ι), (f (y j.succ u) - f (y j.castSucc u))) =
      fun u => f (γ u) - f (γ u0) := by
    ext u
    rw [hfin_tele (Fintype.card ι) (fun j => f (y j u)), hy_last, hy0]
  have hsum_eq : ∑ j : Fin (Fintype.card ι), f' (e j) (γ u0) * γ' (e j) =
      ∑ k : ι, f' k (γ u0) * γ' k :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [htele, hsum_eq] at hsum
  simpa using hsum.add_const (f (γ u0))

set_option maxHeartbeats 600000 in
private lemma ou_lsi_smooth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {f' f'' : ι → (ι → ℝ) → ℝ} {c C M1 M2 : ℝ}
    (hc_pos : 0 < c) (hcont : Continuous f) (hcont' : ∀ k, Continuous (f' k))
    (hcont'' : ∀ k, Continuous (f'' k))
    (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C)
    (hM1 : ∀ k x, |f' k x| ≤ M1) (hM2 : ∀ k x, |f'' k x| ≤ M2)
    (hd1 : ∀ k x, HasDerivAt (fun t => f (Function.update x k t)) (f' k x) (x k))
    (hd2 : ∀ k x, HasDerivAt (fun t => f' k (Function.update x k t)) (f'' k x) (x k)) :
    (∫ x, f x * Real.log (f x) ∂(stdGaussPi ι)) -
        (∫ x, f x ∂(stdGaussPi ι)) * Real.log (∫ x, f x ∂(stdGaussPi ι)) ≤
      (1 / 2 : ℝ) * ∫ x, (∑ k : ι, (f' k x) ^ 2) / f x ∂(stdGaussPi ι) := by
  letI : IsProbabilityMeasure (stdGaussPi ι) := isProbabilityMeasure_stdGaussPi ι
  by_cases hι : IsEmpty ι
  · have hconst_f : ∀ x : ι → ℝ, f x = f 0 := fun x => congrArg f (Subsingleton.elim x 0)
    simp_rw [hconst_f]
    simp only [integral_const, probReal_univ, one_smul, sub_self, Finset.univ_eq_empty,
      Finset.sum_empty, zero_div, mul_zero, le_rfl]
  · rw [not_isEmpty_iff] at hι
    have hM1_0 : 0 ≤ M1 := le_trans (abs_nonneg _) (hM1 (Classical.arbitrary ι) 0)
    have hM2_0 : 0 ≤ M2 := le_trans (abs_nonneg _) (hM2 (Classical.arbitrary ι) 0)
    have hcC : c ≤ C := le_trans (hc 0) (hC 0)
    have hC_pos : 0 < C := lt_of_lt_of_le hc_pos hcC
    let B_log : ℝ := max |Real.log c| |Real.log C| + 1
    have hlog_bd : ∀ y : ℝ, c ≤ y → y ≤ C → |Real.log y| + 1 ≤ B_log := by
      intro y hy1 hy2
      have h1 : Real.log c ≤ Real.log y := Real.log_le_log hc_pos hy1
      have h2 : Real.log y ≤ Real.log C := Real.log_le_log (lt_of_lt_of_le hc_pos hy1) hy2
      have habs : |Real.log y| ≤ max |Real.log c| |Real.log C| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|]
        · linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]
      linarith
    let mix : ℝ → (ι → ℝ) → (ι → ℝ) → (ι → ℝ) := fun u x z k =>
      Real.sqrt u * x k + Real.sqrt (1 - u) * z k
    let P : ℝ → (ι → ℝ) → ℝ := fun u x => ∫ z, f (mix u x z) ∂(stdGaussPi ι)
    let P1 : ℝ → ι → (ι → ℝ) → ℝ := fun u k x =>
      Real.sqrt u * ∫ z, f' k (mix u x z) ∂(stdGaussPi ι)
    let P2 : ℝ → ι → (ι → ℝ) → ℝ := fun u k x =>
      u * ∫ z, f'' k (mix u x z) ∂(stdGaussPi ι)
    let Pu : ℝ → (ι → ℝ) → ℝ := fun u x =>
      (1 / (2 * u)) * ∑ k : ι, (x k * P1 u k x - P2 u k x)
    let H : ℝ → ℝ := fun u => ∫ x, P u x * Real.log (P u x) ∂(stdGaussPi ι)
    have hP_ge : ∀ u x, c ≤ P u x := fun u x => by
      have hint : Integrable (fun z => f (mix u x z)) (stdGaussPi ι) :=
        (integrable_const C).mono' (hcont.comp (by unfold mix; fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc_pos (hc _))]; exact hC _)
      calc c = ∫ _ : ι → ℝ, c ∂(stdGaussPi ι) := by simp
        _ ≤ P u x := integral_mono (integrable_const c) hint (fun z => hc _)
    have hP_le : ∀ u x, P u x ≤ C := fun u x => by
      have hint : Integrable (fun z => f (mix u x z)) (stdGaussPi ι) :=
        (integrable_const C).mono' (hcont.comp (by unfold mix; fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc_pos (hc _))]; exact hC _)
      calc P u x ≤ ∫ _ : ι → ℝ, C ∂(stdGaussPi ι) := integral_mono hint (integrable_const C) (fun z => hC _)
        _ = C := by simp
    have hP_pos : ∀ u x, 0 < P u x := fun u x => lt_of_lt_of_le hc_pos (hP_ge u x)
    have hH1 : H 1 = ∫ x, f x * Real.log (f x) ∂(stdGaussPi ι) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hP1 : P 1 x = f x := by
        simp only [P, mix, Real.sqrt_one, sub_self, Real.sqrt_zero, one_mul, zero_mul, add_zero]
        simp
      dsimp only; rw [hP1]
    have hH0 : H 0 = (∫ x, f x ∂(stdGaussPi ι)) * Real.log (∫ x, f x ∂(stdGaussPi ι)) := by
      have hP0 : ∀ x, P 0 x = ∫ z, f z ∂(stdGaussPi ι) := fun x => by
        simp only [P, mix, Real.sqrt_zero, sub_zero, Real.sqrt_one, zero_mul, one_mul, zero_add]
      simp only [H, hP0, integral_const, probReal_univ, one_smul]
    have hP_cont : Continuous (fun p : ℝ × (ι → ℝ) => P p.1 p.2) := by
      refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
      · intro p; exact (hcont.comp (by unfold mix; fun_prop)).aestronglyMeasurable
      · intro p; exact ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc_pos (hc _))]; exact hC _
      · exact ae_of_all _ fun z => hcont.comp (by unfold mix; fun_prop)
    have hP1_cont : ∀ k, Continuous (fun p : ℝ × (ι → ℝ) => P1 p.1 k p.2) := fun k => by
      refine (Real.continuous_sqrt.comp continuous_fst).mul ?_
      refine continuous_of_dominated (bound := fun _ => M1) ?_ ?_ (integrable_const M1) ?_
      · intro p; exact ((hcont' k).comp (by unfold mix; fun_prop)).aestronglyMeasurable
      · intro p; exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hM1 k _
      · exact ae_of_all _ fun z => (hcont' k).comp (by unfold mix; fun_prop)
    have hP2_cont : ∀ k, Continuous (fun p : ℝ × (ι → ℝ) => P2 p.1 k p.2) := fun k => by
      refine continuous_fst.mul ?_
      refine continuous_of_dominated (bound := fun _ => M2) ?_ ?_ (integrable_const M2) ?_
      · intro p; exact ((hcont'' k).comp (by unfold mix; fun_prop)).aestronglyMeasurable
      · intro p; exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hM2 k _
      · exact ae_of_all _ fun z => (hcont'' k).comp (by unfold mix; fun_prop)
    have hH_cont : ContinuousOn H (Set.Icc 0 1) := by
      have hcH : Continuous H := by
        refine continuous_of_dominated (bound := fun _ => C * B_log) ?_ ?_ (integrable_const _) ?_
        · intro u
          have hPu : Continuous (P u) := hP_cont.comp (continuous_const.prodMk continuous_id)
          exact (hPu.mul (hPu.log fun x => (hP_pos u x).ne')).aestronglyMeasurable
        · intro u; exact ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hP_pos u x)]
            have hlb := hlog_bd (P u x) (hP_ge u x) (hP_le u x)
            nlinarith [hP_le u x, abs_nonneg (Real.log (P u x))]
        · exact ae_of_all _ fun x => by
            have hPx : Continuous (fun u => P u x) := hP_cont.comp (continuous_id.prodMk continuous_const)
            exact hPx.mul (hPx.log fun u => (hP_pos u x).ne')
      exact hcH.continuousOn
    -- Partial derivatives of P u and P1 u k in x_k:
    have hd_P_x : ∀ u k x, HasDerivAt (fun t => P u (Function.update x k t)) (P1 u k x) (x k) := by
      intro u k x
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussPi ι)
        (F := fun t z => f (mix u (Function.update x k t) z))
        (F' := fun t z => Real.sqrt u * f' k (mix u (Function.update x k t) z))
        (x₀ := x k) (s := Set.univ) Filter.univ_mem
        (Eventually.of_forall fun t => (hcont.comp (by unfold mix; fun_prop)).aestronglyMeasurable)
        ((integrable_const C).mono' (hcont.comp (by unfold mix; fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc_pos (hc _))]; exact hC _))
        ((continuous_const.mul ((hcont' k).comp (by unfold mix; fun_prop))).aestronglyMeasurable)
        (ae_of_all _ fun z t _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg u)]
          exact mul_le_mul_of_nonneg_left (hM1 k _) (Real.sqrt_nonneg u))
        (integrable_const (Real.sqrt u * M1))
        (ae_of_all _ fun z t _ => by
          have heq : (fun s => f (mix u (Function.update x k s) z)) =
              fun s => f (Function.update (mix u (Function.update x k t) z) k (Real.sqrt u * s + Real.sqrt (1 - u) * z k)) := by
            ext s; congr 1; ext j
            by_cases hjk : j = k
            · subst hjk; simp [mix]
            · simp [mix, Function.update_of_ne hjk]
          rw [heq]
          have hlin : HasDerivAt (fun s => Real.sqrt u * s + Real.sqrt (1 - u) * z k) (Real.sqrt u) t := by
            simpa using ((hasDerivAt_id t).const_mul (Real.sqrt u)).add_const (Real.sqrt (1 - u) * z k)
          have houter := hd1 k (mix u (Function.update x k t) z)
          simp only [mix, Function.update_self] at houter
          have hcomp := houter.comp t hlin
          have hval : f' k (mix u (Function.update x k t) z) * Real.sqrt u =
              Real.sqrt u * f' k (mix u (Function.update x k t) z) := by ring
          exact hval ▸ hcomp)
      simpa [P, P1, integral_const_mul, Function.update_eq_self] using h.2
    have hd_P1_x : ∀ u, 0 ≤ u → ∀ k x, HasDerivAt (fun t => P1 u k (Function.update x k t)) (P2 u k x) (x k) := by
      intro u hu0 k x
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussPi ι)
        (F := fun t z => f' k (mix u (Function.update x k t) z))
        (F' := fun t z => Real.sqrt u * f'' k (mix u (Function.update x k t) z))
        (x₀ := x k) (s := Set.univ) Filter.univ_mem
        (Eventually.of_forall fun t => ((hcont' k).comp (by unfold mix; fun_prop)).aestronglyMeasurable)
        ((integrable_const M1).mono' ((hcont' k).comp (by unfold mix; fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hM1 k _))
        ((continuous_const.mul ((hcont'' k).comp (by unfold mix; fun_prop))).aestronglyMeasurable)
        (ae_of_all _ fun z t _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg u)]
          exact mul_le_mul_of_nonneg_left (hM2 k _) (Real.sqrt_nonneg u))
        (integrable_const (Real.sqrt u * M2))
        (ae_of_all _ fun z t _ => by
          have heq : (fun s => f' k (mix u (Function.update x k s) z)) =
              fun s => f' k (Function.update (mix u (Function.update x k t) z) k (Real.sqrt u * s + Real.sqrt (1 - u) * z k)) := by
            ext s; congr 1; ext j
            by_cases hjk : j = k
            · subst hjk; simp [mix]
            · simp [mix, Function.update_of_ne hjk]
          rw [heq]
          have hlin : HasDerivAt (fun s => Real.sqrt u * s + Real.sqrt (1 - u) * z k) (Real.sqrt u) t := by
            simpa using ((hasDerivAt_id t).const_mul (Real.sqrt u)).add_const (Real.sqrt (1 - u) * z k)
          have houter := hd2 k (mix u (Function.update x k t) z)
          simp only [mix, Function.update_self] at houter
          have hcomp := houter.comp t hlin
          have hval : f'' k (mix u (Function.update x k t) z) * Real.sqrt u =
              Real.sqrt u * f'' k (mix u (Function.update x k t) z) := by ring
          exact hval ▸ hcomp)
      have hm := (h.2).const_mul (Real.sqrt u)
      have hval : Real.sqrt u * ∫ z, Real.sqrt u * f'' k (mix u (Function.update x k (x k)) z) ∂(stdGaussPi ι) = P2 u k x := by
        rw [Function.update_eq_self, integral_const_mul, ← mul_assoc, Real.mul_self_sqrt hu0]
      rwa [hval] at hm
    -- Step A: HasDerivAt (fun s => P s x) (Pu u x) u for ALL u ∈ (0, 1) and ALL x:
    have hd_P_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ x, HasDerivAt (fun s => P s x) (Pu u x) u := by
      intro u ⟨hu0, hu1⟩ x
      let ε := min (u / 2) ((1 - u) / 2)
      have hε : 0 < ε := lt_min (half_pos hu0) (half_pos (sub_pos.mpr hu1))
      have hI_sub : ∀ s ∈ Metric.ball u ε, ε ≤ s ∧ s ≤ 1 - ε := by
        intro s hs
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have h1 : ε ≤ u / 2 := min_le_left _ _
        have h2 : ε ≤ (1 - u) / 2 := min_le_right _ _
        constructor <;> linarith
      have hdom_z : Integrable (fun z : ι → ℝ =>
          ∑ k : ι, M1 * (|x k| / (2 * Real.sqrt ε) + |z k| / (2 * Real.sqrt ε))) (stdGaussPi ι) :=
        integrable_finset_sum Finset.univ fun k _ =>
          ((integrable_const _).add ((integrable_coord_stdGaussPi k).norm.div_const _)).const_mul M1
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussPi ι)
        (F := fun s z => f (mix s x z))
        (F' := fun s z => ∑ k : ι, f' k (mix s x z) *
          (x k / (2 * Real.sqrt s) - z k / (2 * Real.sqrt (1 - s))))
        (s := Metric.ball u ε) (Metric.ball_mem_nhds u hε)
        (Eventually.of_forall fun s => (hcont.comp (by unfold mix; fun_prop)).aestronglyMeasurable)
        ((integrable_const C).mono' (hcont.comp (by unfold mix; fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc_pos (hc _))]; exact hC _))
        (Continuous.aestronglyMeasurable (continuous_finset_sum Finset.univ fun k _ =>
          ((hcont' k).comp (by unfold mix; fun_prop)).mul (by fun_prop)))
        (ae_of_all _ fun z s hs => by
          obtain ⟨hs1, hs2⟩ := hI_sub s hs
          have hsq1 : Real.sqrt ε ≤ Real.sqrt s := Real.sqrt_le_sqrt hs1
          have hsq2 : Real.sqrt ε ≤ Real.sqrt (1 - s) := Real.sqrt_le_sqrt (by linarith)
          have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
          rw [Real.norm_eq_abs]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          refine mul_le_mul (hM1 k _) ?_ (abs_nonneg _) hM1_0
          have hs_pos : 0 < s := lt_of_lt_of_le hε hs1
          have h1s_pos : 0 < 1 - s := by linarith
          have h2s : 0 < 2 * Real.sqrt s := by positivity
          have h21s : 0 < 2 * Real.sqrt (1 - s) := by positivity
          calc |x k / (2 * Real.sqrt s) - z k / (2 * Real.sqrt (1 - s))|
              ≤ |x k / (2 * Real.sqrt s)| + |z k / (2 * Real.sqrt (1 - s))| := abs_sub _ _
            _ = |x k| / (2 * Real.sqrt s) + |z k| / (2 * Real.sqrt (1 - s)) := by
                rw [abs_div, abs_div, abs_of_pos h2s, abs_of_pos h21s]
            _ ≤ |x k| / (2 * Real.sqrt ε) + |z k| / (2 * Real.sqrt ε) := by gcongr)
        hdom_z
        (ae_of_all _ fun z s hs => by
          obtain ⟨hs1, hs2⟩ := hI_sub s hs
          have hs_pos : 0 < s := lt_of_lt_of_le hε hs1
          have h1s_pos : 0 < 1 - s := by linarith
          refine hasDerivAt_comp_pi_of_partial hcont' hd1 (γ := fun t => mix t x z) fun k => ?_
          have h1 : HasDerivAt (fun t => Real.sqrt t * x k) (x k / (2 * Real.sqrt s)) s := by
            have := (Real.hasDerivAt_sqrt hs_pos.ne').mul_const (x k)
            have hval : 1 / (2 * Real.sqrt s) * x k = x k / (2 * Real.sqrt s) := by ring
            exact hval ▸ this
          have h2 : HasDerivAt (fun t => Real.sqrt (1 - t) * z k) (-(z k / (2 * Real.sqrt (1 - s)))) s := by
            have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
              have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
              rw [zero_sub] at h; exact h
            have hb := ((Real.hasDerivAt_sqrt h1s_pos.ne').comp s ha).mul_const (z k)
            have hval : 1 / (2 * Real.sqrt (1 - s)) * -1 * z k = -(z k / (2 * Real.sqrt (1 - s))) := by ring
            exact hval ▸ hb
          have hval : x k / (2 * Real.sqrt s) + -(z k / (2 * Real.sqrt (1 - s))) =
              x k / (2 * Real.sqrt s) - z k / (2 * Real.sqrt (1 - s)) := by ring
          exact hval ▸ h1.add h2)
      have hval : ∫ z, (∑ k : ι, f' k (mix u x z) * (x k / (2 * Real.sqrt u) - z k / (2 * Real.sqrt (1 - u))))
          ∂(stdGaussPi ι) = Pu u x := by
        have hint_k : ∀ k : ι, Integrable (fun z => f' k (mix u x z) *
            (x k / (2 * Real.sqrt u) - z k / (2 * Real.sqrt (1 - u)))) (stdGaussPi ι) := fun k => by
          have hdom_k : Integrable (fun z : ι → ℝ =>
              M1 * (|x k| / (2 * Real.sqrt u) + |z k| / (2 * Real.sqrt (1 - u)))) (stdGaussPi ι) :=
            ((integrable_const _).add ((integrable_coord_stdGaussPi k).norm.div_const _)).const_mul M1
          refine hdom_k.mono' (Continuous.aestronglyMeasurable
            (((hcont' k).comp (by unfold mix; fun_prop)).mul (by fun_prop))) (ae_of_all _ fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul (hM1 k _) ?_ (abs_nonneg _) hM1_0
          have h2u : 0 < 2 * Real.sqrt u := by positivity
          have h21u : 0 < 2 * Real.sqrt (1 - u) := by positivity
          calc |x k / (2 * Real.sqrt u) - z k / (2 * Real.sqrt (1 - u))|
              ≤ |x k / (2 * Real.sqrt u)| + |z k / (2 * Real.sqrt (1 - u))| := abs_sub _ _
            _ = |x k| / (2 * Real.sqrt u) + |z k| / (2 * Real.sqrt (1 - u)) := by
                rw [abs_div, abs_div, abs_of_pos h2u, abs_of_pos h21u]
        rw [integral_finset_sum Finset.univ fun k _ => hint_k k]
        simp only [Pu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsplit : (fun z => f' k (mix u x z) * (x k / (2 * Real.sqrt u) - z k / (2 * Real.sqrt (1 - u)))) =
            fun z => (x k / (2 * Real.sqrt u)) * f' k (mix u x z) -
              (1 / (2 * Real.sqrt (1 - u))) * (z k * f' k (mix u x z)) := by ext z; ring
        have hint1 : Integrable (fun z => f' k (mix u x z)) (stdGaussPi ι) :=
          (integrable_const M1).mono' ((hcont' k).comp (by unfold mix; fun_prop)).aestronglyMeasurable
            (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hM1 k _)
        have hint2 : Integrable (fun z => z k * f' k (mix u x z)) (stdGaussPi ι) :=
          ((integrable_coord_stdGaussPi k).norm.const_mul M1).mono'
            ((continuous_apply k).mul ((hcont' k).comp (by unfold mix; fun_prop))).aestronglyMeasurable
            (ae_of_all _ fun z => by
              rw [Real.norm_eq_abs, abs_mul, mul_comm M1]
              exact mul_le_mul_of_nonneg_left (hM1 k _) (abs_nonneg _))
        rw [hsplit, integral_sub (hint1.const_mul _) (hint2.const_mul _),
          integral_const_mul, integral_const_mul]
        have hstein : ∫ z, z k * f' k (mix u x z) ∂(stdGaussPi ι) =
            Real.sqrt (1 - u) * ∫ z, f'' k (mix u x z) ∂(stdGaussPi ι) := by
          rw [← integral_const_mul]
          refine gaussian_stein_pi k (B := M1) (M := Real.sqrt (1 - u) * M2)
            ((hcont' k).comp (by unfold mix; fun_prop))
            (continuous_const.mul ((hcont'' k).comp (by unfold mix; fun_prop)))
            (fun z => hM1 k _)
            (fun z => by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact mul_le_mul_of_nonneg_left (hM2 k _) (Real.sqrt_nonneg _))
            (fun z => ?_)
          have heq : (fun t => f' k (mix u x (Function.update z k t))) =
              fun t => f' k (Function.update (mix u x z) k (Real.sqrt u * x k + Real.sqrt (1 - u) * t)) := by
            ext t; congr 1; ext j
            by_cases hjk : j = k
            · subst hjk; simp [mix]
            · simp [mix, Function.update_of_ne hjk]
          rw [heq]
          have hlin : HasDerivAt (fun t => Real.sqrt u * x k + Real.sqrt (1 - u) * t)
              (Real.sqrt (1 - u)) (z k) := by
            simpa using ((hasDerivAt_id (z k)).const_mul (Real.sqrt (1 - u))).const_add (Real.sqrt u * x k)
          have houter := hd2 k (mix u x z)
          have hcomp := houter.comp (z k) hlin
          have hval : f'' k (mix u x z) * Real.sqrt (1 - u) = Real.sqrt (1 - u) * f'' k (mix u x z) := by ring
          exact hval ▸ hcomp
        rw [hstein]
        have hsq2 : Real.sqrt (1 - u) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hu1)).ne'
        have hsqu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
        set A1 := ∫ z, f' k (mix u x z) ∂(stdGaussPi ι)
        set A2 := ∫ z, f'' k (mix u x z) ∂(stdGaussPi ι)
        set r := Real.sqrt u
        set r2 := Real.sqrt (1 - u)
        have hr2 : r ^ 2 = u := Real.sq_sqrt hu0.le
        simp only [P1, P2]
        change x k / (2 * r) * A1 - 1 / (2 * r2) * (r2 * A2) =
          1 / (2 * u) * (x k * (r * A1) - u * A2)
        rw [← hr2]
        field_simp [hsqu, hsq2]
      have h2 := h.2
      rwa [hval] at h2
    -- Step B & C: Differentiate H(u) on u ∈ (0, 1) and bound H'(u) ≤ (1/2) ∫ ∑ (f')² / f:
    have hH_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt H ((1 / (2 * u)) * ∫ x, (∑ k : ι, (P1 u k x) ^ 2) / P u x ∂(stdGaussPi ι)) u := by
      intro u ⟨hu0, hu1⟩
      let ε := min (u / 2) ((1 - u) / 2)
      have hε : 0 < ε := lt_min (half_pos hu0) (half_pos (sub_pos.mpr hu1))
      have hI_sub : ∀ s ∈ Metric.ball u ε, ε ≤ s ∧ s ≤ 1 - ε := by
        intro s hs
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
        have h1 : ε ≤ u / 2 := min_le_left _ _
        have h2 : ε ≤ (1 - u) / 2 := min_le_right _ _
        constructor <;> linarith
      have hP1_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k x, |P1 s k x| ≤ M1 := by
        intro s ⟨hs0, hs1⟩ k x
        simp only [P1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s)]
        have hsq : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
        have hint1 : Integrable (fun z => f' k (mix s x z)) (stdGaussPi ι) :=
          (integrable_const M1).mono' ((hcont' k).comp (by unfold mix; fun_prop)).aestronglyMeasurable
            (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hM1 k _)
        have hi : |∫ z, f' k (mix s x z) ∂(stdGaussPi ι)| ≤ M1 :=
          le_trans abs_integral_le_integral_abs
            (le_trans (integral_mono hint1.abs (integrable_const M1) (fun z => hM1 k _)) (by simp))
        calc Real.sqrt s * |∫ z, f' k (mix s x z) ∂(stdGaussPi ι)|
            ≤ 1 * M1 := mul_le_mul hsq hi (abs_nonneg _) zero_le_one
          _ = M1 := one_mul _
      have hP2_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k x, |P2 s k x| ≤ M2 := by
        intro s ⟨hs0, hs1⟩ k x
        simp only [P2, abs_mul, abs_of_nonneg hs0]
        have hint2 : Integrable (fun z => f'' k (mix s x z)) (stdGaussPi ι) :=
          (integrable_const M2).mono' ((hcont'' k).comp (by unfold mix; fun_prop)).aestronglyMeasurable
            (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hM2 k _)
        have hi : |∫ z, f'' k (mix s x z) ∂(stdGaussPi ι)| ≤ M2 :=
          le_trans abs_integral_le_integral_abs
            (le_trans (integral_mono hint2.abs (integrable_const M2) (fun z => hM2 k _)) (by simp))
        calc s * |∫ z, f'' k (mix s x z) ∂(stdGaussPi ι)|
            ≤ 1 * M2 := mul_le_mul hs1 hi (abs_nonneg _) zero_le_one
          _ = M2 := one_mul _
      have hdom_x : Integrable (fun x : ι → ℝ =>
          B_log * ((1 / (2 * ε)) * ∑ k : ι, (|x k| * M1 + M2))) (stdGaussPi ι) :=
        ((integrable_finset_sum Finset.univ fun k _ =>
          ((integrable_coord_stdGaussPi k).norm.mul_const M1).add (integrable_const M2)).const_mul _).const_mul B_log
      have hH_d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussPi ι)
        (F := fun s x => P s x * Real.log (P s x))
        (F' := fun s x => (Real.log (P s x) + 1) * Pu s x)
        (s := Metric.ball u ε) (Metric.ball_mem_nhds u hε)
        (Eventually.of_forall fun s => by
          have hPs : Continuous (P s) := hP_cont.comp (continuous_const.prodMk continuous_id)
          exact (hPs.mul (hPs.log fun x => (hP_pos s x).ne')).aestronglyMeasurable)
        ((integrable_const (C * B_log)).mono' (by
          have hPu : Continuous (P u) := hP_cont.comp (continuous_const.prodMk continuous_id)
          exact (hPu.mul (hPu.log fun x => (hP_pos u x).ne')).aestronglyMeasurable)
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hP_pos u x)]
            have hlb := hlog_bd (P u x) (hP_ge u x) (hP_le u x)
            nlinarith [hP_le u x, abs_nonneg (Real.log (P u x))]))
        (Continuous.aestronglyMeasurable (by
          have hPu : Continuous (P u) := hP_cont.comp (continuous_const.prodMk continuous_id)
          have hP1c : ∀ k, Continuous (P1 u k) := fun k => (hP1_cont k).comp (continuous_const.prodMk continuous_id)
          have hP2c : ∀ k, Continuous (P2 u k) := fun k => (hP2_cont k).comp (continuous_const.prodMk continuous_id)
          exact ((hPu.log fun x => (hP_pos u x).ne').add continuous_const).mul
            (continuous_const.mul (continuous_finset_sum Finset.univ fun k _ =>
              ((continuous_apply k).mul (hP1c k)).sub (hP2c k)))))
        (ae_of_all _ fun x s hs => by
          obtain ⟨hs1, hs2⟩ := hI_sub s hs
          have hs_pos : 0 < s := lt_of_lt_of_le hε hs1
          have hlb := hlog_bd (P s x) (hP_ge s x) (hP_le s x)
          have hB_nn : 0 ≤ B_log := by linarith [abs_nonneg (Real.log (P s x))]
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul (le_trans (abs_add_le _ _) (by simpa using hlb)) ?_ (abs_nonneg _) hB_nn
          simp only [Pu, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * s))]
          refine mul_le_mul (by gcongr) ?_ (abs_nonneg _) (by positivity)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
          calc |x k * P1 s k x - P2 s k x|
              ≤ |x k * P1 s k x| + |P2 s k x| := abs_sub _ _
            _ = |x k| * |P1 s k x| + |P2 s k x| := by rw [abs_mul]
            _ ≤ |x k| * M1 + M2 := by
                gcongr
                · exact hP1_bd s ⟨hs_pos.le, by linarith⟩ k x
                · exact hP2_bd s ⟨hs_pos.le, by linarith⟩ k x)
        hdom_x
        (ae_of_all _ fun x s hs => by
          obtain ⟨hs1, hs2⟩ := hI_sub s hs
          have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε hs1, by linarith⟩
          have hdPs := hd_P_u s hs_mem x
          have hlogd : HasDerivAt (fun t => Real.log (P t x)) (Pu s x / P s x) s :=
            hdPs.log (hP_pos s x).ne'
          have hmul := hdPs.mul hlogd
          have hval : Pu s x * Real.log (P s x) + P s x * (Pu s x / P s x) =
              (Real.log (P s x) + 1) * Pu s x := by
            field_simp [(hP_pos s x).ne']
          rwa [hval] at hmul)
      -- Simplify ∫ (log(P u x) + 1) * Pu u x via gaussian_stein_pi in x:
      have hsimp : ∫ x, (Real.log (P u x) + 1) * Pu u x ∂(stdGaussPi ι) =
          (1 / (2 * u)) * ∫ x, (∑ k : ι, (P1 u k x) ^ 2) / P u x ∂(stdGaussPi ι) := by
        have hPu_cont : Continuous (P u) := hP_cont.comp (continuous_const.prodMk continuous_id)
        have hP1c : ∀ k, Continuous (P1 u k) := fun k => (hP1_cont k).comp (continuous_const.prodMk continuous_id)
        have hP2c : ∀ k, Continuous (P2 u k) := fun k => (hP2_cont k).comp (continuous_const.prodMk continuous_id)
        have hrew : (fun x : ι → ℝ => (Real.log (P u x) + 1) * Pu u x) =
            fun x => (1 / (2 * u)) * ∑ k : ι, ((Real.log (P u x) + 1) * (x k * P1 u k x) -
              (Real.log (P u x) + 1) * P2 u k x) := by
          ext x; simp only [Pu, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        have hterm_int : ∀ k : ι, Integrable (fun x => (Real.log (P u x) + 1) * (x k * P1 u k x) -
            (Real.log (P u x) + 1) * P2 u k x) (stdGaussPi ι) := fun k => by
          have h1 : Integrable (fun x => x k * ((Real.log (P u x) + 1) * P1 u k x)) (stdGaussPi ι) := by
            refine ((integrable_coord_stdGaussPi k).norm.const_mul (B_log * M1)).mono'
              ((continuous_apply k).mul (((hPu_cont.log fun x => (hP_pos u x).ne').add continuous_const).mul (hP1c k))).aestronglyMeasurable
              (ae_of_all _ fun x => ?_)
            have hlb := hlog_bd (P u x) (hP_ge u x) (hP_le u x)
            have hB_nn : 0 ≤ B_log := by linarith [abs_nonneg (Real.log (P u x))]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (B_log * M1)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (le_trans (abs_add_le _ _) (by simpa using hlb))
                (hP1_bd u ⟨hu0.le, hu1.le⟩ k x) (abs_nonneg _) hB_nn) (abs_nonneg _)
          have h2 : Integrable (fun x => (Real.log (P u x) + 1) * P2 u k x) (stdGaussPi ι) := by
            refine (integrable_const (B_log * M2)).mono'
              (((hPu_cont.log fun x => (hP_pos u x).ne').add continuous_const).mul (hP2c k)).aestronglyMeasurable
              (ae_of_all _ fun x => ?_)
            have hlb := hlog_bd (P u x) (hP_ge u x) (hP_le u x)
            have hB_nn : 0 ≤ B_log := by linarith [abs_nonneg (Real.log (P u x))]
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (le_trans (abs_add_le _ _) (by simpa using hlb))
              (hP2_bd u ⟨hu0.le, hu1.le⟩ k x) (abs_nonneg _) hB_nn
          have heq1 : (fun x => (Real.log (P u x) + 1) * (x k * P1 u k x) - (Real.log (P u x) + 1) * P2 u k x) =
              fun x => x k * ((Real.log (P u x) + 1) * P1 u k x) - (Real.log (P u x) + 1) * P2 u k x := by ext x; ring
          rw [heq1]; exact h1.sub h2
        have hstep_k : ∀ k : ι,
            ∫ x, ((Real.log (P u x) + 1) * (x k * P1 u k x) - (Real.log (P u x) + 1) * P2 u k x) ∂(stdGaussPi ι) =
            ∫ x, (P1 u k x) ^ 2 / P u x ∂(stdGaussPi ι) := by
          intro k
          have h1 : Integrable (fun x => x k * ((Real.log (P u x) + 1) * P1 u k x)) (stdGaussPi ι) := by
            refine ((integrable_coord_stdGaussPi k).norm.const_mul (B_log * M1)).mono'
              ((continuous_apply k).mul (((hPu_cont.log fun x => (hP_pos u x).ne').add continuous_const).mul (hP1c k))).aestronglyMeasurable
              (ae_of_all _ fun x => ?_)
            have hlb := hlog_bd (P u x) (hP_ge u x) (hP_le u x)
            have hB_nn : 0 ≤ B_log := by linarith [abs_nonneg (Real.log (P u x))]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (B_log * M1)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (le_trans (abs_add_le _ _) (by simpa using hlb))
                (hP1_bd u ⟨hu0.le, hu1.le⟩ k x) (abs_nonneg _) hB_nn) (abs_nonneg _)
          have h2 : Integrable (fun x => (Real.log (P u x) + 1) * P2 u k x) (stdGaussPi ι) := by
            refine (integrable_const (B_log * M2)).mono'
              (((hPu_cont.log fun x => (hP_pos u x).ne').add continuous_const).mul (hP2c k)).aestronglyMeasurable
              (ae_of_all _ fun x => ?_)
            have hlb := hlog_bd (P u x) (hP_ge u x) (hP_le u x)
            have hB_nn : 0 ≤ B_log := by linarith [abs_nonneg (Real.log (P u x))]
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (le_trans (abs_add_le _ _) (by simpa using hlb))
              (hP2_bd u ⟨hu0.le, hu1.le⟩ k x) (abs_nonneg _) hB_nn
          have h3 : Integrable (fun x => (P1 u k x) ^ 2 / P u x) (stdGaussPi ι) := by
            refine (integrable_const (M1 ^ 2 / c)).mono'
              (((hP1c k).pow 2).div hPu_cont fun x => (hP_pos u x).ne').aestronglyMeasurable
              (ae_of_all _ fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hP_pos u x).le)]
            have hsq : (P1 u k x) ^ 2 ≤ M1 ^ 2 := by
              rw [← sq_abs (P1 u k x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hP1_bd u ⟨hu0.le, hu1.le⟩ k x) 2
            exact div_le_div₀ (sq_nonneg M1) hsq hc_pos (hP_ge u x)
          have hstein_x : ∫ x, x k * ((Real.log (P u x) + 1) * P1 u k x) ∂(stdGaussPi ι) =
              ∫ x, ((P1 u k x) ^ 2 / P u x + (Real.log (P u x) + 1) * P2 u k x) ∂(stdGaussPi ι) := by
            refine gaussian_stein_pi k (B := B_log * M1) (M := M1 ^ 2 / c + B_log * M2)
              (((hPu_cont.log fun x => (hP_pos u x).ne').add continuous_const).mul (hP1c k))
              ((((hP1c k).pow 2).div hPu_cont fun x => (hP_pos u x).ne').add
                (((hPu_cont.log fun x => (hP_pos u x).ne').add continuous_const).mul (hP2c k)))
              (fun x => by
                have hlb := hlog_bd (P u x) (hP_ge u x) (hP_le u x)
                have hB_nn : 0 ≤ B_log := by linarith [abs_nonneg (Real.log (P u x))]
                rw [abs_mul]
                exact mul_le_mul (le_trans (abs_add_le _ _) (by simpa using hlb))
                  (hP1_bd u ⟨hu0.le, hu1.le⟩ k x) (abs_nonneg _) hB_nn)
              (fun x => by
                have hlb := hlog_bd (P u x) (hP_ge u x) (hP_le u x)
                have hB_nn : 0 ≤ B_log := by linarith [abs_nonneg (Real.log (P u x))]
                have hsq : (P1 u k x) ^ 2 ≤ M1 ^ 2 := by
                  rw [← sq_abs (P1 u k x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hP1_bd u ⟨hu0.le, hu1.le⟩ k x) 2
                calc |(P1 u k x) ^ 2 / P u x + (Real.log (P u x) + 1) * P2 u k x|
                    ≤ |(P1 u k x) ^ 2 / P u x| + |(Real.log (P u x) + 1) * P2 u k x| := abs_add_le _ _
                  _ = (P1 u k x) ^ 2 / P u x + |Real.log (P u x) + 1| * |P2 u k x| := by
                      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hP_pos u x).le), abs_mul]
                  _ ≤ M1 ^ 2 / c + B_log * M2 :=
                      add_le_add (div_le_div₀ (sq_nonneg M1) hsq hc_pos (hP_ge u x))
                        (mul_le_mul (le_trans (abs_add_le _ _) (by simpa using hlb))
                          (hP2_bd u ⟨hu0.le, hu1.le⟩ k x) (abs_nonneg _) hB_nn))
              (fun x => by
                have hdP := hd_P_x u k x
                have hdP1 := hd_P1_x u hu0.le k x
                have hPne : P u (Function.update x k (x k)) ≠ 0 := by
                  rw [Function.update_eq_self]; exact (hP_pos u x).ne'
                have hdlog := (hdP.log hPne).add_const (1 : ℝ)
                have hmul := hdlog.mul hdP1
                rw [Function.update_eq_self] at hmul
                have hval : P1 u k x / P u x * P1 u k x + (Real.log (P u x) + 1) * P2 u k x =
                    (P1 u k x) ^ 2 / P u x + (Real.log (P u x) + 1) * P2 u k x := by ring
                exact hval ▸ hmul)
          have heq1 : (fun x => (Real.log (P u x) + 1) * (x k * P1 u k x) - (Real.log (P u x) + 1) * P2 u k x) =
              fun x => x k * ((Real.log (P u x) + 1) * P1 u k x) - (Real.log (P u x) + 1) * P2 u k x := by ext x; ring
          rw [heq1, integral_sub h1 h2, hstein_x, integral_add h3 h2, add_sub_cancel_right]
        have hint_rhs : ∀ k : ι, Integrable (fun x => (P1 u k x) ^ 2 / P u x) (stdGaussPi ι) := fun k => by
          refine (integrable_const (M1 ^ 2 / c)).mono'
            (((hP1c k).pow 2).div hPu_cont fun x => (hP_pos u x).ne').aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hP_pos u x).le)]
          have hsq : (P1 u k x) ^ 2 ≤ M1 ^ 2 := by
            rw [← sq_abs (P1 u k x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hP1_bd u ⟨hu0.le, hu1.le⟩ k x) 2
          exact div_le_div₀ (sq_nonneg M1) hsq hc_pos (hP_ge u x)
        rw [hrew, integral_const_mul, integral_finset_sum Finset.univ fun k _ => hterm_int k]
        simp_rw [hstep_k]
        rw [← integral_finset_sum Finset.univ fun k _ => hint_rhs k]
        congr 1; refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; rw [Finset.sum_div]
      have h2 := hH_d.2
      rwa [hsimp] at h2
    -- Cauchy-Schwarz bound on H'(u) for u ∈ (0, 1):
    have hH_deriv_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (1 / (2 * u)) * ∫ x, (∑ k : ι, (P1 u k x) ^ 2) / P u x ∂(stdGaussPi ι) ≤
          (1 / 2 : ℝ) * ∫ y, (∑ k : ι, (f' k y) ^ 2) / f y ∂(stdGaussPi ι) := by
      intro u ⟨hu0, hu1⟩
      have hpoint : ∀ x : ι → ℝ,
          (∑ k : ι, (P1 u k x) ^ 2) / P u x ≤
            u * ∫ z, (∑ k : ι, (f' k (mix u x z)) ^ 2) / f (mix u x z) ∂(stdGaussPi ι) := by
        intro x
        have hint_num : ∀ k : ι, Integrable (fun z => (f' k (mix u x z)) ^ 2 / f (mix u x z)) (stdGaussPi ι) := fun k => by
          refine (integrable_const (M1 ^ 2 / c)).mono'
            ((((hcont' k).comp (by unfold mix; fun_prop)).pow 2).div
              (hcont.comp (by unfold mix; fun_prop)) fun z => (lt_of_lt_of_le hc_pos (hc _)).ne').aestronglyMeasurable
            (ae_of_all _ fun z => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (lt_of_lt_of_le hc_pos (hc _)).le)]
          have hsq : (f' k (mix u x z)) ^ 2 ≤ M1 ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM1 k _) 2
          exact div_le_div₀ (sq_nonneg M1) hsq hc_pos (hc _)
        have hcs_k : ∀ k : ι,
            (P1 u k x) ^ 2 / P u x ≤ u * ∫ z, (f' k (mix u x z)) ^ 2 / f (mix u x z) ∂(stdGaussPi ι) := by
          intro k
          set a := ∫ z, f' k (mix u x z) ∂(stdGaussPi ι)
          set b := P u x
          have hb_pos : 0 < b := hP_pos u x
          set α := a / b
          have hsq_nn : 0 ≤ ∫ z, (f' k (mix u x z) / Real.sqrt (f (mix u x z)) -
              α * Real.sqrt (f (mix u x z))) ^ 2 ∂(stdGaussPi ι) :=
            integral_nonneg fun _ => sq_nonneg _
          have hint_a : Integrable (fun z => f' k (mix u x z)) (stdGaussPi ι) :=
            (integrable_const M1).mono' ((hcont' k).comp (by unfold mix; fun_prop)).aestronglyMeasurable
              (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hM1 k _)
          have hint_b : Integrable (fun z => f (mix u x z)) (stdGaussPi ι) :=
            (integrable_const C).mono' (hcont.comp (by unfold mix; fun_prop)).aestronglyMeasurable
              (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc_pos (hc _))]; exact hC _)
          have hexp : (fun z => (f' k (mix u x z) / Real.sqrt (f (mix u x z)) -
              α * Real.sqrt (f (mix u x z))) ^ 2) =
              fun z => (f' k (mix u x z)) ^ 2 / f (mix u x z) - (2 * α) * f' k (mix u x z) +
                α ^ 2 * f (mix u x z) := by
            ext z
            have hfpos : 0 < f (mix u x z) := lt_of_lt_of_le hc_pos (hc _)
            have hsqf : Real.sqrt (f (mix u x z)) ^ 2 = f (mix u x z) := Real.sq_sqrt hfpos.le
            have hsqrt_ne : Real.sqrt (f (mix u x z)) ≠ 0 := (Real.sqrt_pos.mpr hfpos).ne'
            set fv := f (mix u x z)
            set fp := f' k (mix u x z)
            set r := Real.sqrt fv
            have hr2 : r ^ 2 = fv := hsqf
            have hrne : r ≠ 0 := hsqrt_ne
            rw [← hr2]; field_simp [hrne]; ring
          have hsub_int : Integrable (fun z => (f' k (mix u x z)) ^ 2 / f (mix u x z) - (2 * α) * f' k (mix u x z))
              (stdGaussPi ι) := (hint_num k).sub (hint_a.const_mul _)
          rw [hexp, integral_add hsub_int (hint_b.const_mul _),
            integral_sub (hint_num k) (hint_a.const_mul _), integral_const_mul, integral_const_mul] at hsq_nn
          have hcs : a ^ 2 / b ≤ ∫ z, (f' k (mix u x z)) ^ 2 / f (mix u x z) ∂(stdGaussPi ι) := by
            have hsimp_α : (2 * α) * a - α ^ 2 * b = a ^ 2 / b := by
              simp only [α]; field_simp [hb_pos.ne']; ring
            linarith
          have hP1sq : (P1 u k x) ^ 2 / P u x = u * (a ^ 2 / b) := by
            simp only [P1, a, b, mul_pow, Real.sq_sqrt hu0.le]; ring
          rw [hP1sq]
          exact mul_le_mul_of_nonneg_left hcs hu0.le
        rw [Finset.sum_div]
        calc ∑ k : ι, (P1 u k x) ^ 2 / P u x
            ≤ ∑ k : ι, u * ∫ z, (f' k (mix u x z)) ^ 2 / f (mix u x z) ∂(stdGaussPi ι) :=
              Finset.sum_le_sum fun k _ => hcs_k k
          _ = u * ∑ k : ι, ∫ z, (f' k (mix u x z)) ^ 2 / f (mix u x z) ∂(stdGaussPi ι) := by
              rw [← Finset.mul_sum]
          _ = u * ∫ z, (∑ k : ι, (f' k (mix u x z)) ^ 2) / f (mix u x z) ∂(stdGaussPi ι) := by
              rw [← integral_finset_sum Finset.univ fun k _ => hint_num k]
              congr 1; refine integral_congr_ae (ae_of_all _ fun z => ?_); dsimp only; rw [Finset.sum_div]
      have hG_int_pi : Integrable (fun y : ι → ℝ => (∑ k : ι, (f' k y) ^ 2) / f y) (stdGaussPi ι) := by
        refine (integrable_const ((Fintype.card ι : ℝ) * M1 ^ 2 / c)).mono'
          ((continuous_finset_sum Finset.univ fun k _ => (hcont' k).pow 2).div hcont
            fun y => (lt_of_lt_of_le hc_pos (hc y)).ne').aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (lt_of_lt_of_le hc_pos (hc y)).le)]
        have hsum : ∑ k : ι, (f' k y) ^ 2 ≤ (Fintype.card ι : ℝ) * M1 ^ 2 := by
          calc ∑ k : ι, (f' k y) ^ 2
              ≤ ∑ _k : ι, M1 ^ 2 := Finset.sum_le_sum fun k _ => by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM1 k y) 2
            _ = (Fintype.card ι : ℝ) * M1 ^ 2 := by simp
        exact div_le_div₀ (by positivity) hsum hc_pos (hc y)
      have hmp_mix : MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => mix u p.1 p.2)
          ((stdGaussPi ι).prod (stdGaussPi ι)) (stdGaussPi ι) :=
        measurePreserving_stdGauss_linear_comb_pi (by
          rw [Real.sq_sqrt hu0.le, Real.sq_sqrt (sub_nonneg.mpr hu1.le)]; ring)
      have hprod_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
          (∑ k : ι, (f' k (mix u p.1 p.2)) ^ 2) / f (mix u p.1 p.2))
          ((stdGaussPi ι).prod (stdGaussPi ι)) :=
        hmp_mix.integrable_comp_of_integrable hG_int_pi
      have hLHS_int : Integrable (fun x : ι → ℝ => (∑ k : ι, (P1 u k x) ^ 2) / P u x) (stdGaussPi ι) := by
        have hPu_cont : Continuous (P u) := hP_cont.comp (continuous_const.prodMk continuous_id)
        have hP1c : ∀ k, Continuous (P1 u k) := fun k => (hP1_cont k).comp (continuous_const.prodMk continuous_id)
        refine (integrable_const ((Fintype.card ι : ℝ) * (Real.sqrt u * M1) ^ 2 / c)).mono'
          ((continuous_finset_sum Finset.univ fun k _ => (hP1c k).pow 2).div hPu_cont
            fun x => (hP_pos u x).ne').aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (hP_pos u x).le)]
        have hsum : ∑ k : ι, (P1 u k x) ^ 2 ≤ (Fintype.card ι : ℝ) * (Real.sqrt u * M1) ^ 2 := by
          calc ∑ k : ι, (P1 u k x) ^ 2
              ≤ ∑ _k : ι, (Real.sqrt u * M1) ^ 2 := Finset.sum_le_sum fun k _ => by
                rw [← sq_abs]
                refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                simp only [P1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg u)]
                have hint1 : Integrable (fun z => f' k (mix u x z)) (stdGaussPi ι) :=
                  (integrable_const M1).mono' ((hcont' k).comp (by unfold mix; fun_prop)).aestronglyMeasurable
                    (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hM1 k _)
                exact mul_le_mul_of_nonneg_left
                  (le_trans abs_integral_le_integral_abs
                    (le_trans (integral_mono hint1.abs (integrable_const M1) (fun z => hM1 k _)) (by simp)))
                  (Real.sqrt_nonneg u)
            _ = (Fintype.card ι : ℝ) * (Real.sqrt u * M1) ^ 2 := by simp
        exact div_le_div₀ (by positivity) hsum hc_pos (hP_ge u x)
      have hRHS_eq : ∫ x, (∫ z, (∑ k : ι, (f' k (mix u x z)) ^ 2) / f (mix u x z) ∂(stdGaussPi ι))
          ∂(stdGaussPi ι) = ∫ y, (∑ k : ι, (f' k y) ^ 2) / f y ∂(stdGaussPi ι) := by
        rw [← integral_prod _ hprod_int]
        conv_rhs => rw [← hmp_mix.map_eq]
        rw [integral_map hmp_mix.measurable.aemeasurable
          (by rw [hmp_mix.map_eq]; exact hG_int_pi.aestronglyMeasurable)]
      have hint_mono := integral_mono hLHS_int (hprod_int.integral_prod_left.const_mul u) hpoint
      rw [integral_const_mul, hRHS_eq] at hint_mono
      calc (1 / (2 * u)) * ∫ x, (∑ k : ι, (P1 u k x) ^ 2) / P u x ∂(stdGaussPi ι)
          ≤ (1 / (2 * u)) * (u * ∫ y, (∑ k : ι, (f' k y) ^ 2) / f y ∂(stdGaussPi ι)) :=
            mul_le_mul_of_nonneg_left hint_mono (by positivity)
        _ = (1 / 2 : ℝ) * ∫ y, (∑ k : ι, (f' k y) ^ 2) / f y ∂(stdGaussPi ι) := by
            field_simp [hu0.ne']
    -- Apply Mean Value Theorem on [0, 1]:
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H
      (fun u => (1 / (2 * u)) * ∫ x, (∑ k : ι, (P1 u k x) ^ 2) / P u x ∂(stdGaussPi ι))
      zero_lt_one hH_cont hH_deriv
    rw [hH1, hH0, sub_zero, div_one] at hslope
    rw [← hslope]
    exact hH_deriv_le ξ hξ

private lemma herbst_smooth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} {g' g'' : ι → (ι → ℝ) → ℝ} {R M2 : ℝ}
    (hcont : Continuous g) (hcont' : ∀ k, Continuous (g' k)) (hcont'' : ∀ k, Continuous (g'' k))
    (hR : ∀ x, |g x| ≤ R) (hgrad : ∀ x, ∑ k : ι, (g' k x) ^ 2 ≤ 1)
    (hM2 : ∀ k x, |g'' k x| ≤ M2)
    (hd1 : ∀ k x, HasDerivAt (fun t => g (Function.update x k t)) (g' k x) (x k))
    (hd2 : ∀ k x, HasDerivAt (fun t => g' k (Function.update x k t)) (g'' k x) (x k))
    (hmean : ∫ x, g x ∂(stdGaussPi ι) = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, Real.exp (lam * g x) ∂(stdGaussPi ι) ≤ Real.exp (lam ^ 2 / 2) := by
  letI : IsProbabilityMeasure (stdGaussPi ι) := isProbabilityMeasure_stdGaussPi ι
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 0)
  have hM1_1 : ∀ k x, |g' k x| ≤ 1 := fun k x => by
    have h1 : (g' k x) ^ 2 ≤ ∑ j : ι, (g' j x) ^ 2 :=
      Finset.single_le_sum (f := fun j => (g' j x) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    have h2 : (g' k x) ^ 2 ≤ 1 := le_trans h1 (hgrad x)
    nlinarith [sq_abs (g' k x), abs_nonneg (g' k x)]
  let M : ℝ → ℝ := fun s => ∫ x, Real.exp (s * g x) ∂(stdGaussPi ι)
  let M' : ℝ → ℝ := fun s => ∫ x, g x * Real.exp (s * g x) ∂(stdGaussPi ι)
  have hM_pos : ∀ s : ℝ, 0 < M s := fun s => by
    have hc : 0 < Real.exp (-(|s| * R)) := Real.exp_pos _
    have hint : Integrable (fun x => Real.exp (s * g x)) (stdGaussPi ι) :=
      (integrable_const (Real.exp (|s| * R))).mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR x) (abs_nonneg _))))
    have hle : Real.exp (-(|s| * R)) ≤ M s := by
      calc Real.exp (-(|s| * R)) = ∫ _ : ι → ℝ, Real.exp (-(|s| * R)) ∂(stdGaussPi ι) := by simp
        _ ≤ M s := integral_mono (integrable_const _) hint fun x => Real.exp_le_exp.mpr (by
            have : -( |s| * R ) ≤ s * g x := by
              have h1 := neg_abs_le (s * g x)
              rw [abs_mul] at h1
              have h2 : |s| * |g x| ≤ |s| * R := mul_le_mul_of_nonneg_left (hR x) (abs_nonneg _)
              linarith
            exact this)
    exact lt_of_lt_of_le hc hle
  have hM_deriv : ∀ s : ℝ, HasDerivAt M (M' s) s := by
    intro s
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussPi ι)
      (F := fun t x => Real.exp (t * g x))
      (F' := fun t x => g x * Real.exp (t * g x))
      (s := Metric.ball s 1) (Metric.ball_mem_nhds s zero_lt_one)
      (Eventually.of_forall fun t => (by fun_prop : Continuous fun x => Real.exp (t * g x)).aestronglyMeasurable)
      ((integrable_const (Real.exp (|s| * R))).mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hR x) (abs_nonneg _)))))
      (by fun_prop : Continuous fun x => g x * Real.exp (s * g x)).aestronglyMeasurable
      (ae_of_all _ fun x t ht => by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_bd : |t| ≤ |s| + 1 := by
          have := abs_sub_abs_le_abs_sub t s
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul (hR x) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hR0
        calc t * g x ≤ |t * g x| := le_abs_self _
          _ = |t| * |g x| := abs_mul _ _
          _ ≤ (|s| + 1) * R := mul_le_mul ht_bd (hR x) (abs_nonneg _) (by positivity))
      (integrable_const (R * Real.exp ((|s| + 1) * R)))
      (ae_of_all _ fun x t _ => by
        have h1 : HasDerivAt (fun u => u * g x) (g x) t := by simpa using (hasDerivAt_id t).mul_const (g x)
        simpa [mul_comm] using h1.exp)
    exact h.2
  have hLSI_s : ∀ s : ℝ, 0 < s →
      s * M' s - M s * Real.log (M s) ≤ (s ^ 2 / 2) * M s := by
    intro s hs
    let f : (ι → ℝ) → ℝ := fun x => Real.exp (s * g x)
    let f' : ι → (ι → ℝ) → ℝ := fun k x => s * g' k x * Real.exp (s * g x)
    let f'' : ι → (ι → ℝ) → ℝ := fun k x => (s * g'' k x + (s * g' k x) ^ 2) * Real.exp (s * g x)
    have hlsi := ou_lsi_smooth (f := f) (f' := f') (f'' := f'')
      (c := Real.exp (-(s * R))) (C := Real.exp (s * R))
      (M1 := s * Real.exp (s * R)) (M2 := (s * |M2| + s ^ 2) * Real.exp (s * R))
      (Real.exp_pos _) (by unfold f; fun_prop)
      (fun k => by unfold f'; exact (continuous_const.mul (hcont' k)).mul (by fun_prop))
      (fun k => by unfold f''; exact ((continuous_const.mul (hcont'' k)).add ((continuous_const.mul (hcont' k)).pow 2)).mul (by fun_prop))
      (fun x => Real.exp_le_exp.mpr (by nlinarith [abs_le.mp (hR x)]))
      (fun x => Real.exp_le_exp.mpr (by nlinarith [abs_le.mp (hR x)]))
      (fun k x => by
        simp only [f', abs_mul, abs_of_pos hs, abs_of_pos (Real.exp_pos _)]
        calc s * |g' k x| * Real.exp (s * g x)
            ≤ s * 1 * Real.exp (s * R) := by
              gcongr
              · exact hM1_1 k x
              · nlinarith [abs_le.mp (hR x)]
          _ = s * Real.exp (s * R) := by ring)
      (fun k x => by
        simp only [f'', abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |s * g'' k x + (s * g' k x) ^ 2| ≤ s * |M2| + s ^ 2 := by
          calc |s * g'' k x + (s * g' k x) ^ 2|
              ≤ |s * g'' k x| + |(s * g' k x) ^ 2| := abs_add_le _ _
            _ = s * |g'' k x| + s ^ 2 * |g' k x| ^ 2 := by
                have hsq0 : 0 ≤ (s * g' k x) ^ 2 := sq_nonneg _
                rw [abs_mul, abs_of_pos hs, abs_of_nonneg hsq0, mul_pow, sq_abs]
            _ ≤ s * |M2| + s ^ 2 * 1 ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_left (le_trans (hM2 k x) (le_abs_self M2)) hs.le)
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM1_1 k x) 2) (sq_nonneg s))
            _ = s * |M2| + s ^ 2 := by ring
        have h2 : Real.exp (s * g x) ≤ Real.exp (s * R) := Real.exp_le_exp.mpr (by nlinarith [abs_le.mp (hR x)])
        exact mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity))
      (fun k x => by
        have h1 := ((hd1 k x).const_mul s).exp
        have hval : Real.exp (s * g (Function.update x k (x k))) * (s * g' k x) = f' k x := by
          rw [Function.update_eq_self]; simp only [f']; ring
        rwa [hval] at h1)
      (fun k x => by
        have h1 := (hd2 k x).const_mul s
        have h2 := ((hd1 k x).const_mul s).exp
        have hmul := h1.mul h2
        have hval : s * g'' k x * Real.exp (s * g (Function.update x k (x k))) +
            s * g' k (Function.update x k (x k)) * (Real.exp (s * g (Function.update x k (x k))) * (s * g' k x)) =
            f'' k x := by
          rw [Function.update_eq_self]; simp only [f'']; ring
        rwa [hval] at hmul)
    have hLHS : ∫ x, f x * Real.log (f x) ∂(stdGaussPi ι) = s * M' s := by
      simp only [f, Real.log_exp]
      have heq : (fun x => Real.exp (s * g x) * (s * g x)) = fun x => s * (g x * Real.exp (s * g x)) := by
        ext x; ring
      rw [heq, integral_const_mul]
    have hRHS : (1 / 2 : ℝ) * ∫ x, (∑ k : ι, (f' k x) ^ 2) / f x ∂(stdGaussPi ι) ≤ (s ^ 2 / 2) * M s := by
      have hint_f : Integrable f (stdGaussPi ι) :=
        (integrable_const (Real.exp (s * R))).mono' (by unfold f; fun_prop) (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (by nlinarith [abs_le.mp (hR x)]))
      have hint_l : Integrable (fun x => (∑ k : ι, (f' k x) ^ 2) / f x) (stdGaussPi ι) := by
        refine (hint_f.const_mul (s ^ 2)).mono'
          ((continuous_finset_sum Finset.univ fun k _ => ((continuous_const.mul (hcont' k)).mul (by fun_prop)).pow 2).div
            (by fun_prop) fun x => (Real.exp_pos _).ne').aestronglyMeasurable
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)]
        have heq : (∑ k : ι, (f' k x) ^ 2) / f x = s ^ 2 * (∑ k : ι, (g' k x) ^ 2) * f x := by
          simp only [f', f]
          have heq1 : ∑ k : ι, (s * g' k x * Real.exp (s * g x)) ^ 2 =
              s ^ 2 * Real.exp (s * g x) ^ 2 * ∑ k : ι, (g' k x) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [heq1]; field_simp [(Real.exp_pos _).ne']
        rw [heq]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrad x) (sq_nonneg s)) (Real.exp_pos (s * g x)).le
        simpa [mul_one] using this
      have hle := integral_mono hint_l (hint_f.const_mul (s ^ 2)) fun x => by
        have heq : (∑ k : ι, (f' k x) ^ 2) / f x = s ^ 2 * (∑ k : ι, (g' k x) ^ 2) * f x := by
          simp only [f', f]
          have heq1 : ∑ k : ι, (s * g' k x * Real.exp (s * g x)) ^ 2 =
              s ^ 2 * Real.exp (s * g x) ^ 2 * ∑ k : ι, (g' k x) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [heq1]; field_simp [(Real.exp_pos _).ne']
        rw [heq]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgrad x) (sq_nonneg s)) (Real.exp_pos (s * g x)).le
        simpa [mul_one] using this
      rw [integral_const_mul] at hle
      calc (1 / 2 : ℝ) * ∫ x, (∑ k : ι, (f' k x) ^ 2) / f x ∂(stdGaussPi ι)
          ≤ (1 / 2 : ℝ) * (s ^ 2 * M s) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (s ^ 2 / 2) * M s := by ring
    rw [hLHS] at hlsi
    exact le_trans hlsi hRHS
  -- Define φ(s) = log (M s) / s for s > 0, φ(0) = 0. Then φ'(s) ≤ 1/2 on (0, lam), so φ(lam) ≤ lam / 2!
  let φ : ℝ → ℝ := fun s => if s = 0 then 0 else Real.log (M s) / s
  have hM0 : M 0 = 1 := by simp [M]
  have hM'0 : M' 0 = 0 := by simpa [M'] using hmean
  have hlogM_d0 : HasDerivAt (fun s => Real.log (M s)) 0 0 := by
    have := (hM_deriv 0).log (hM_pos 0).ne'
    simpa [hM0, hM'0] using this
  have hφ_cont : ContinuousOn φ (Set.Icc 0 lam) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hlim : Tendsto (fun t => Real.log (M t) / t) (𝓝[≠] 0) (𝓝 0) := by
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hlogM_d0
        simp only [zero_add, hM0, Real.log_one, sub_zero, smul_eq_mul] at h1
        refine h1.congr fun t => by ring
      have hlim2 : Tendsto φ (𝓝 0) (𝓝 (φ 0)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        rw [Metric.tendsto_nhds] at hlim
        have hev := hlim ε hε
        rw [eventually_nhdsWithin_iff] at hev
        filter_upwards [hev] with t ht
        by_cases ht0 : t = 0
        · subst ht0; simp [φ, hε]
        · simpa [φ, ht0] using ht ht0
      exact ContinuousAt.continuousWithinAt hlim2
    · have hcont_at : ContinuousAt (fun t => Real.log (M t) / t) s :=
        (((hM_deriv s).continuousAt).log (hM_pos s).ne').div continuousAt_id hs0
      have hev : φ =ᶠ[𝓝 s] fun t => Real.log (M t) / t := by
        filter_upwards [isOpen_ne.mem_nhds hs0] with t ht
        simp [φ, ht]
      exact (hcont_at.congr hev.symm).continuousWithinAt
  have hφ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) lam,
      HasDerivAt φ ((s * M' s - M s * Real.log (M s)) / (s ^ 2 * M s)) s := by
    intro s ⟨hs0, _⟩
    have hev : φ =ᶠ[𝓝 s] fun t => Real.log (M t) / t := by
      filter_upwards [isOpen_ne.mem_nhds hs0.ne'] with t ht
      simp [φ, ht]
    have hd := ((hM_deriv s).log (hM_pos s).ne').div (hasDerivAt_id s) hs0.ne'
    simp only [id_eq] at hd
    have hval : (M' s / M s * s - Real.log (M s) * 1) / s ^ 2 =
        (s * M' s - M s * Real.log (M s)) / (s ^ 2 * M s) := by
      field_simp [hs0.ne', (hM_pos s).ne']
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq hev
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun s => (s * M' s - M s * Real.log (M s)) / (s ^ 2 * M s)) hlam hφ_cont hφ_deriv
  have hξ_pos : 0 < ξ := hξ.1
  have hbound_ξ : (ξ * M' ξ - M ξ * Real.log (M ξ)) / (ξ ^ 2 * M ξ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hξ_pos) (hM_pos ξ))]
    have h1 := hLSI_s ξ hξ_pos
    linarith
  have hφ_lam : φ lam ≤ lam / 2 := by
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero, sub_zero] at hslope
    have hle : φ lam / lam ≤ 1 / 2 := by linarith
    have := (div_le_iff₀ hlam).mp hle
    linarith
  simp only [φ, hlam.ne', if_false] at hφ_lam
  have hlog_le : Real.log (M lam) ≤ lam ^ 2 / 2 := by
    have := (div_le_iff₀ hlam).mp hφ_lam
    nlinarith
  calc M lam = Real.exp (Real.log (M lam)) := (Real.exp_log (hM_pos lam)).symm
    _ ≤ Real.exp (lam ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le

set_option maxHeartbeats 600000 in
private lemma gaussian_mollify_pi_smooth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} {R δ : ℝ} (hδ : 0 < δ)
    (hR : ∀ x, |g x| ≤ R)
    (hlip : ∀ x y, |g x - g y| ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖) :
    let gδ : (ι → ℝ) → ℝ := fun x => ∫ z, g (fun j => x j + δ * z j) ∂(stdGaussPi ι)
    let gδ' : ι → (ι → ℝ) → ℝ := fun k x => δ⁻¹ * ∫ z, z k * g (fun j => x j + δ * z j) ∂(stdGaussPi ι)
    let gδ'' : ι → (ι → ℝ) → ℝ := fun k x => δ⁻¹ ^ 2 * ∫ z, (z k ^ 2 - 1) * g (fun j => x j + δ * z j) ∂(stdGaussPi ι)
    Continuous gδ ∧ (∀ k, Continuous (gδ' k)) ∧ (∀ k, Continuous (gδ'' k)) ∧
    (∀ x, |gδ x| ≤ R) ∧ (∀ x, ∑ k : ι, (gδ' k x) ^ 2 ≤ 1) ∧
    (∀ k x, |gδ'' k x| ≤ 2 * R / δ ^ 2) ∧
    (∀ k x, HasDerivAt (fun t => gδ (Function.update x k t)) (gδ' k x) (x k)) ∧
    (∀ k x, HasDerivAt (fun t => gδ' k (Function.update x k t)) (gδ'' k x) (x k)) := by
  letI : IsProbabilityMeasure (stdGaussPi ι) := isProbabilityMeasure_stdGaussPi ι
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 0)
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    by_cases hι : IsEmpty ι
    · refine ⟨1, zero_lt_one, fun y _ => ?_⟩
      have : y = x := Subsingleton.elim y x
      subst this; simpa using hε
    · rw [not_isEmpty_iff] at hι
      have hcard_pos : (0 : ℝ) < Real.sqrt (Fintype.card ι) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      refine ⟨ε / Real.sqrt (Fintype.card ι), div_pos hε hcard_pos, fun y hy => ?_⟩
      rw [Real.dist_eq]
      calc |g y - g x|
          ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := hlip y x
        _ ≤ Real.sqrt (Fintype.card ι) * dist y x := by
            have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * dist y x) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
              simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
              calc ∑ i : ι, (y i - x i) ^ 2
                  ≤ ∑ _i : ι, (dist y x) ^ 2 := Finset.sum_le_sum fun i _ => by
                    rw [← sq_abs]
                    have hi : |y i - x i| ≤ dist y x := by
                      simpa [Real.dist_eq] using dist_le_pi_dist y x i
                    exact pow_le_pow_left₀ (abs_nonneg _) hi 2
                _ = (Fintype.card ι : ℝ) * (dist y x) ^ 2 := by simp
            exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
        _ < Real.sqrt (Fintype.card ι) * (ε / Real.sqrt (Fintype.card ι)) := by gcongr
        _ = ε := mul_div_cancel₀ ε hcard_pos.ne'
  dsimp only
  let gδ : (ι → ℝ) → ℝ := fun x => ∫ z, g (fun j => x j + δ * z j) ∂(stdGaussPi ι)
  let gδ' : ι → (ι → ℝ) → ℝ := fun k x => δ⁻¹ * ∫ z, z k * g (fun j => x j + δ * z j) ∂(stdGaussPi ι)
  let gδ'' : ι → (ι → ℝ) → ℝ := fun k x => δ⁻¹ ^ 2 * ∫ z, (z k ^ 2 - 1) * g (fun j => x j + δ * z j) ∂(stdGaussPi ι)
  have hgδ_cont : Continuous gδ := by
    refine continuous_of_dominated (bound := fun _ => R) ?_ ?_ (integrable_const R) ?_
    · intro x; exact (hg_cont.comp (by fun_prop)).aestronglyMeasurable
    · intro x; exact ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hR _
    · exact ae_of_all _ fun z => hg_cont.comp (by fun_prop)
  have hgδ'_cont : ∀ k, Continuous (gδ' k) := fun k => by
    refine continuous_const.mul (continuous_of_dominated (bound := fun z => R * |z k|) ?_ ?_
      ((integrable_coord_stdGaussPi k).norm.const_mul R) ?_)
    · intro x; exact ((continuous_apply k).mul (hg_cont.comp (by fun_prop))).aestronglyMeasurable
    · intro x; exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm R]
        exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _)
    · exact ae_of_all _ fun z => continuous_const.mul (hg_cont.comp (by fun_prop))
  have hgδ''_cont : ∀ k, Continuous (gδ'' k) := fun k => by
    refine continuous_const.mul (continuous_of_dominated (bound := fun z => R * ((z k) ^ 2 + 1)) ?_ ?_
      (((integrable_sq_coord_stdGaussPi k).add (integrable_const 1)).const_mul R) ?_)
    · intro x; exact ((((continuous_apply k).pow 2).sub continuous_const).mul (hg_cont.comp (by fun_prop))).aestronglyMeasurable
    · intro x; exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm R]
        refine mul_le_mul (le_trans (abs_sub _ _) (by rw [abs_of_nonneg (sq_nonneg _), abs_one]))
          (hR _) (abs_nonneg _) (by positivity)
    · exact ae_of_all _ fun z => continuous_const.mul (hg_cont.comp (by fun_prop))
  have hgδ_R : ∀ x, |gδ x| ≤ R := fun x => by
    have hint : Integrable (fun z => g (fun j => x j + δ * z j)) (stdGaussPi ι) :=
      (integrable_const R).mono' (hg_cont.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hR _)
    calc |gδ x| ≤ ∫ z, |g (fun j => x j + δ * z j)| ∂(stdGaussPi ι) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ι → ℝ, R ∂(stdGaussPi ι) := integral_mono hint.abs (integrable_const R) (fun z => hR _)
      _ = R := by simp
  have hgδ''_bd : ∀ k x, |gδ'' k x| ≤ 2 * R / δ ^ 2 := fun k x => by
    have hint : Integrable (fun z => (z k ^ 2 - 1) * g (fun j => x j + δ * z j)) (stdGaussPi ι) :=
      (((integrable_sq_coord_stdGaussPi k).add (integrable_const 1)).const_mul R).mono'
        ((((continuous_apply k).pow 2).sub continuous_const).mul (hg_cont.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun z => by
          simp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_mul, mul_comm R]
          exact mul_le_mul (le_trans (abs_sub _ _) (by rw [abs_of_nonneg (sq_nonneg _), abs_one]))
            (hR _) (abs_nonneg _) (by positivity))
    have h1 : |∫ z, (z k ^ 2 - 1) * g (fun j => x j + δ * z j) ∂(stdGaussPi ι)| ≤ 2 * R := by
      calc |∫ z, (z k ^ 2 - 1) * g (fun j => x j + δ * z j) ∂(stdGaussPi ι)|
          ≤ ∫ z, |(z k ^ 2 - 1) * g (fun j => x j + δ * z j)| ∂(stdGaussPi ι) := abs_integral_le_integral_abs
        _ ≤ ∫ z, R * (z k ^ 2 + 1) ∂(stdGaussPi ι) :=
            integral_mono hint.abs (((integrable_sq_coord_stdGaussPi k).add (integrable_const 1)).const_mul R)
              fun z => by
                simp only [Pi.add_apply]
                rw [abs_mul, mul_comm R]
                exact mul_le_mul (le_trans (abs_sub _ _) (by rw [abs_of_nonneg (sq_nonneg _), abs_one]))
                  (hR _) (abs_nonneg _) (by positivity)
        _ = 2 * R := by
            rw [integral_const_mul, integral_add (integrable_sq_coord_stdGaussPi k) (integrable_const 1),
              integral_sq_coord_stdGaussPi k]
            simp; ring
    simp only [gδ'', abs_mul, abs_of_nonneg (sq_nonneg (δ⁻¹))]
    calc δ⁻¹ ^ 2 * |∫ z, (z k ^ 2 - 1) * g (fun j => x j + δ * z j) ∂(stdGaussPi ι)|
        ≤ δ⁻¹ ^ 2 * (2 * R) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 2 * R / δ ^ 2 := by rw [inv_pow]; ring
  -- Coordinatewise 1st & 2nd derivatives by splitting off coordinate k and applying hasDerivAt_gaussian_mollify_1d:
  have hderivs : ∀ k x,
      HasDerivAt (fun t => gδ (Function.update x k t)) (gδ' k x) (x k) ∧
      HasDerivAt (fun t => gδ' k (Function.update x k t)) (gδ'' k x) (x k) := by
    intro k x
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
      congr 1; exact Subsingleton.elim _ _
    rw [hpi_eq] at hmp1
    let E : (ι → ℝ) ≃ᵐ ℝ × ({j : ι // j ≠ k} → ℝ) :=
      e1.trans (e2.prodCongr (MeasurableEquiv.refl _))
    have hmpE : MeasurePreserving E (stdGaussPi ι) ((gaussianReal 0 1).prod μ_rest) :=
      (hmp2.prod (MeasurePreserving.id μ_rest)).comp hmp1
    have hsymm_apply : ∀ (s : ℝ) (y : {j : ι // j ≠ k} → ℝ) (j : ι),
        (E.symm (s, y)) j = if h : j = k then s else y ⟨j, h⟩ := by
      intro s y j
      change (e1.symm (e2.symm s, y)) j = _
      by_cases hjk : j = k <;> simp [e1, e2, MeasurableEquiv.piEquivPiSubtypeProd, hjk]
    let hy_fn : ({j : ι // j ≠ k} → ℝ) → ℝ → ℝ := fun y u =>
      g (fun j => if h : j = k then u else x j + δ * y ⟨j, h⟩)
    have hhy_cont : ∀ y, Continuous (hy_fn y) := fun y => by
      refine hg_cont.comp (continuous_pi fun j => ?_)
      by_cases hjk : j = k
      · simp only [hjk, dite_true]; exact continuous_id
      · simp only [hjk, dite_false]; exact continuous_const
    have hhy_eq : ∀ t s y, g (fun j => Function.update x k t j + δ * (E.symm (s, y)) j) =
        hy_fn y (t + δ * s) := fun t s y => by
      congr 1; ext j
      by_cases hjk : j = k
      · subst hjk; simp [hsymm_apply]
      · simp [Function.update_of_ne hjk, hsymm_apply, hjk]
    have hgδ_fub : ∀ t, gδ (Function.update x k t) =
        ∫ y, (∫ s, hy_fn y (t + δ * s) ∂(gaussianReal 0 1)) ∂μ_rest := by
      intro t
      have hint : Integrable (fun z => g (fun j => Function.update x k t j + δ * z j)) (stdGaussPi ι) :=
        (integrable_const R).mono' (hg_cont.comp (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hR _)
      have h1 := (hmpE.symm.integral_comp' (g := fun z => g (fun j => Function.update x k t j + δ * z j))).symm
      have hint_p : Integrable (fun p : ℝ × ({j : ι // j ≠ k} → ℝ) =>
          g (fun j => Function.update x k t j + δ * (E.symm p) j)) ((gaussianReal 0 1).prod μ_rest) :=
        hmpE.symm.integrable_comp_of_integrable hint
      rw [show gδ (Function.update x k t) = _ from h1, integral_prod_symm _ hint_p]
      refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun s => hhy_eq t s y))
    have hgδ'_fub : ∀ t, gδ' k (Function.update x k t) =
        ∫ y, (δ⁻¹ * ∫ s, s * hy_fn y (t + δ * s) ∂(gaussianReal 0 1)) ∂μ_rest := by
      intro t
      have hint : Integrable (fun z => z k * g (fun j => Function.update x k t j + δ * z j)) (stdGaussPi ι) :=
        ((integrable_coord_stdGaussPi k).norm.const_mul R).mono'
          ((continuous_apply k).mul (hg_cont.comp (by fun_prop))).aestronglyMeasurable
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_mul, mul_comm R]; exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _))
      have h1 := (hmpE.symm.integral_comp' (g := fun z => z k * g (fun j => Function.update x k t j + δ * z j))).symm
      have hint_p : Integrable (fun p : ℝ × ({j : ι // j ≠ k} → ℝ) =>
          (E.symm p) k * g (fun j => Function.update x k t j + δ * (E.symm p) j)) ((gaussianReal 0 1).prod μ_rest) :=
        hmpE.symm.integrable_comp_of_integrable hint
      simp only [gδ']
      rw [h1, integral_prod_symm _ hint_p, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; congr 1
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      rw [hhy_eq t s y, hsymm_apply]; simp
    have hgδ''_fub : gδ'' k x =
        ∫ y, (δ⁻¹ ^ 2 * ∫ s, (s ^ 2 - 1) * hy_fn y (x k + δ * s) ∂(gaussianReal 0 1)) ∂μ_rest := by
      have hint : Integrable (fun z => (z k ^ 2 - 1) * g (fun j => x j + δ * z j)) (stdGaussPi ι) :=
        (((integrable_sq_coord_stdGaussPi k).add (integrable_const 1)).const_mul R).mono'
          ((((continuous_apply k).pow 2).sub continuous_const).mul (hg_cont.comp (by fun_prop))).aestronglyMeasurable
          (ae_of_all _ fun z => by
            simp only [Pi.add_apply]
            rw [Real.norm_eq_abs, abs_mul, mul_comm R]
            exact mul_le_mul (le_trans (abs_sub _ _) (by rw [abs_of_nonneg (sq_nonneg _), abs_one]))
              (hR _) (abs_nonneg _) (by positivity))
      have h1 := (hmpE.symm.integral_comp' (g := fun z => (z k ^ 2 - 1) * g (fun j => x j + δ * z j))).symm
      have hint_p : Integrable (fun p : ℝ × ({j : ι // j ≠ k} → ℝ) =>
          ((E.symm p) k ^ 2 - 1) * g (fun j => x j + δ * (E.symm p) j)) ((gaussianReal 0 1).prod μ_rest) :=
        hmpE.symm.integrable_comp_of_integrable hint
      simp only [gδ'']
      rw [h1, integral_prod_symm _ hint_p, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; congr 1
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      have hupd := hhy_eq (x k) s y
      rw [Function.update_eq_self] at hupd
      dsimp only
      rw [hupd, hsymm_apply]; simp
    have hint_id1 : Integrable (fun s : ℝ => |s|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
    have hE_abs : ∫ s : ℝ, |s| ∂(gaussianReal 0 1) ≤ 1 := by
      have hsq : (∫ s : ℝ, |s| ∂(gaussianReal 0 1)) ^ 2 ≤ 1 := by
        have h := expected_norm_stdGaussPi_le_sqrt 1
        have h1 : ∫ s : ℝ, |s| ∂(gaussianReal 0 1) = ∫ z : Fin 1 → ℝ, ‖WithLp.toLp 2 z‖ ∂(stdGaussPi (Fin 1)) := by
          have hmp : MeasurePreserving (fun z : Fin 1 → ℝ => z 0) (stdGaussPi (Fin 1)) (gaussianReal 0 1) :=
            measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
        rw [h1]
        have hnn : 0 ≤ ∫ z : Fin 1 → ℝ, ‖WithLp.toLp 2 z‖ ∂(stdGaussPi (Fin 1)) :=
          integral_nonneg fun _ => norm_nonneg _
        simp only [Nat.cast_one, Real.sqrt_one] at h
        nlinarith
      nlinarith [integral_nonneg (μ := gaussianReal 0 1) (f := fun s : ℝ => |s|) (fun _ => abs_nonneg _)]
    have hcont_F0 : ∀ t, Continuous (fun y => ∫ s, hy_fn y (t + δ * s) ∂(gaussianReal 0 1)) := fun t => by
      refine continuous_of_dominated (bound := fun _ => R) ?_ ?_ (integrable_const R) ?_
      · intro y; exact ((hhy_cont y).comp (by fun_prop)).aestronglyMeasurable
      · intro y; exact ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using hR _
      · exact ae_of_all _ fun s => hg_cont.comp (continuous_pi fun j => by
          by_cases hjk : j = k
          · simp only [hjk, dite_true]; exact continuous_const
          · simp only [hjk, dite_false]; exact continuous_const.add (continuous_const.mul (continuous_apply (⟨j, hjk⟩ : {j : ι // j ≠ k}))))
    have hcont_F1 : ∀ t, Continuous (fun y => δ⁻¹ * ∫ s, s * hy_fn y (t + δ * s) ∂(gaussianReal 0 1)) := fun t => by
      refine continuous_const.mul (continuous_of_dominated (bound := fun s => R * |s|) ?_ ?_ (hint_id1.const_mul R) ?_)
      · intro y; exact (continuous_id.mul ((hhy_cont y).comp (by fun_prop))).aestronglyMeasurable
      · intro y; exact ae_of_all _ fun s => by
          rw [Real.norm_eq_abs, abs_mul, mul_comm R]; exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _)
      · exact ae_of_all _ fun s => continuous_const.mul (hg_cont.comp (continuous_pi fun j => by
          by_cases hjk : j = k
          · simp only [hjk, dite_true]; exact continuous_const
          · simp only [hjk, dite_false]; exact continuous_const.add (continuous_const.mul (continuous_apply (⟨j, hjk⟩ : {j : ι // j ≠ k})))))
    have hcont_F2 : Continuous (fun y => δ⁻¹ ^ 2 * ∫ s, (s ^ 2 - 1) * hy_fn y (x k + δ * s) ∂(gaussianReal 0 1)) := by
      have hint_s2 : Integrable (fun s : ℝ => s ^ 2 + 1) (gaussianReal 0 1) :=
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).add (integrable_const 1)
      refine continuous_const.mul (continuous_of_dominated (bound := fun s => R * (s ^ 2 + 1)) ?_ ?_ (hint_s2.const_mul R) ?_)
      · intro y; exact (((continuous_pow 2).sub continuous_const).mul ((hhy_cont y).comp (by fun_prop))).aestronglyMeasurable
      · intro y; exact ae_of_all _ fun s => by
          rw [Real.norm_eq_abs, abs_mul, mul_comm R]
          exact mul_le_mul (le_trans (abs_sub _ _) (by rw [abs_of_nonneg (sq_nonneg _), abs_one])) (hR _) (abs_nonneg _) (by positivity)
      · exact ae_of_all _ fun s => continuous_const.mul (hg_cont.comp (continuous_pi fun j => by
          by_cases hjk : j = k
          · simp only [hjk, dite_true]; exact continuous_const
          · simp only [hjk, dite_false]; exact continuous_const.add (continuous_const.mul (continuous_apply (⟨j, hjk⟩ : {j : ι // j ≠ k})))))
    constructor
    · simp_rw [hgδ_fub]
      rw [show gδ' k x = gδ' k (Function.update x k (x k)) by rw [Function.update_eq_self], hgδ'_fub (x k)]
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ_rest)
        (F := fun t y => ∫ s, hy_fn y (t + δ * s) ∂(gaussianReal 0 1))
        (F' := fun t y => δ⁻¹ * ∫ s, s * hy_fn y (t + δ * s) ∂(gaussianReal 0 1))
        (s := Set.univ) Filter.univ_mem
        (Eventually.of_forall fun t => (hcont_F0 t).aestronglyMeasurable)
        ((integrable_const R).mono' (hcont_F0 (x k)).aestronglyMeasurable (ae_of_all _ fun y => by
          have hint : Integrable (fun s => hy_fn y (x k + δ * s)) (gaussianReal 0 1) :=
            (integrable_const R).mono' ((hhy_cont y).comp (by fun_prop)).aestronglyMeasurable
              (ae_of_all _ fun s => by simpa [Real.norm_eq_abs] using hR _)
          rw [Real.norm_eq_abs]
          exact le_trans abs_integral_le_integral_abs (le_trans (integral_mono hint.abs (integrable_const R) fun _ => hR _) (by simp))))
        (hcont_F1 (x k)).aestronglyMeasurable
        (ae_of_all _ fun y t _ => by
          have hint : Integrable (fun s => s * hy_fn y (t + δ * s)) (gaussianReal 0 1) :=
            (hint_id1.const_mul R).mono' (continuous_id.mul ((hhy_cont y).comp (by fun_prop))).aestronglyMeasurable
              (ae_of_all _ fun s => by rw [Real.norm_eq_abs, abs_mul, mul_comm R]; exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _))
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
          calc |∫ s, s * hy_fn y (t + δ * s) ∂(gaussianReal 0 1)|
              ≤ ∫ s, |s * hy_fn y (t + δ * s)| ∂(gaussianReal 0 1) := abs_integral_le_integral_abs
            _ ≤ ∫ s, R * |s| ∂(gaussianReal 0 1) := integral_mono hint.abs (hint_id1.const_mul R) fun s => by
                rw [abs_mul, mul_comm R]; exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _)
            _ = R * ∫ s, |s| ∂(gaussianReal 0 1) := integral_const_mul _ _
            _ ≤ R * 1 := mul_le_mul_of_nonneg_left hE_abs hR0
            _ = R := mul_one R)
        (integrable_const (δ⁻¹ * R))
        (ae_of_all _ fun y t _ => (hasDerivAt_gaussian_mollify_1d hδ (hhy_cont y) (fun _ => hR _) t).1)
      exact h.2
    · simp_rw [hgδ'_fub]
      rw [hgδ''_fub]
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ_rest)
        (F := fun t y => δ⁻¹ * ∫ s, s * hy_fn y (t + δ * s) ∂(gaussianReal 0 1))
        (F' := fun t y => δ⁻¹ ^ 2 * ∫ s, (s ^ 2 - 1) * hy_fn y (t + δ * s) ∂(gaussianReal 0 1))
        (s := Set.univ) Filter.univ_mem
        (Eventually.of_forall fun t => (hcont_F1 t).aestronglyMeasurable)
        ((integrable_const (δ⁻¹ * R)).mono' (hcont_F1 (x k)).aestronglyMeasurable (ae_of_all _ fun y => by
          have hint : Integrable (fun s => s * hy_fn y (x k + δ * s)) (gaussianReal 0 1) :=
            (hint_id1.const_mul R).mono' (continuous_id.mul ((hhy_cont y).comp (by fun_prop))).aestronglyMeasurable
              (ae_of_all _ fun s => by rw [Real.norm_eq_abs, abs_mul, mul_comm R]; exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _))
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
          calc |∫ s, s * hy_fn y (x k + δ * s) ∂(gaussianReal 0 1)|
              ≤ ∫ s, R * |s| ∂(gaussianReal 0 1) := le_trans abs_integral_le_integral_abs
                (integral_mono hint.abs (hint_id1.const_mul R) fun s => by rw [abs_mul, mul_comm R]; exact mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _))
            _ ≤ R := by rw [integral_const_mul]; nlinarith [hE_abs]))
        hcont_F2.aestronglyMeasurable
        (ae_of_all _ fun y t _ => by
          have hint_s2 : Integrable (fun s : ℝ => s ^ 2 + 1) (gaussianReal 0 1) :=
            ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).add (integrable_const 1)
          have hint : Integrable (fun s => (s ^ 2 - 1) * hy_fn y (t + δ * s)) (gaussianReal 0 1) :=
            (hint_s2.const_mul R).mono'
              (((continuous_pow 2).sub continuous_const).mul ((hhy_cont y).comp (by fun_prop))).aestronglyMeasurable
              (ae_of_all _ fun s => by
                rw [Real.norm_eq_abs, abs_mul, mul_comm R]
                exact mul_le_mul (le_trans (abs_sub _ _) (by rw [abs_of_nonneg (sq_nonneg _), abs_one])) (hR _) (abs_nonneg _) (by positivity))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hE2 : ∫ s : ℝ, s ^ 2 ∂(gaussianReal 0 1) = 1 := by
            have hv := variance_id_gaussianReal (μ := 0) (v := 1)
            rw [variance_eq_integral measurable_id.aemeasurable] at hv
            simpa [integral_id_gaussianReal] using hv
          calc |∫ s, (s ^ 2 - 1) * hy_fn y (t + δ * s) ∂(gaussianReal 0 1)|
              ≤ ∫ s, R * (s ^ 2 + 1) ∂(gaussianReal 0 1) := le_trans abs_integral_le_integral_abs
                (integral_mono hint.abs (hint_s2.const_mul R) fun s => by
                  rw [abs_mul, mul_comm R]
                  exact mul_le_mul (le_trans (abs_sub _ _) (by rw [abs_of_nonneg (sq_nonneg _), abs_one])) (hR _) (abs_nonneg _) (by positivity))
            _ = 2 * R := by
                have hint_sq1 : Integrable (fun s : ℝ => s ^ 2) (gaussianReal 0 1) :=
                  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
                rw [integral_const_mul, integral_add hint_sq1 (integrable_const 1), hE2]
                simp; ring)
        (integrable_const (δ⁻¹ ^ 2 * (2 * R)))
        (ae_of_all _ fun y t _ => (hasDerivAt_gaussian_mollify_1d hδ (hhy_cont y) (fun _ => hR _) t).2)
      exact h.2
  -- Gradient norm ≤ 1 from 1-Lipschitzness of gδ:
  have hgδ_lip : ∀ x y, |gδ x - gδ y| ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
    intro x y
    have hix : Integrable (fun z => g (fun j => x j + δ * z j)) (stdGaussPi ι) :=
      (integrable_const R).mono' (hg_cont.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hR _)
    have hiy : Integrable (fun z => g (fun j => y j + δ * z j)) (stdGaussPi ι) :=
      (integrable_const R).mono' (hg_cont.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hR _)
    calc |gδ x - gδ y|
        = |∫ z, (g (fun j => x j + δ * z j) - g (fun j => y j + δ * z j)) ∂(stdGaussPi ι)| := by
          rw [integral_sub hix hiy]
      _ ≤ ∫ z, |g (fun j => x j + δ * z j) - g (fun j => y j + δ * z j)| ∂(stdGaussPi ι) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _z : ι → ℝ, ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ∂(stdGaussPi ι) :=
          integral_mono (hix.sub hiy).abs (integrable_const _) fun z => by
            have h1 := hlip (fun j => x j + δ * z j) (fun j => y j + δ * z j)
            have heq : WithLp.toLp 2 (fun j => x j + δ * z j) - WithLp.toLp 2 (fun j => y j + δ * z j) =
                WithLp.toLp 2 x - WithLp.toLp 2 y := by ext j; simp
            rwa [heq] at h1
      _ = ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by simp
  have hgδ_grad : ∀ x, ∑ k : ι, (gδ' k x) ^ 2 ≤ 1 := by
    intro x
    let v : ι → ℝ := fun k => gδ' k x
    have hd_dir : HasDerivAt (fun h : ℝ => gδ (fun k => x k + h * v k)) (∑ k : ι, (v k) ^ 2) 0 := by
      have h := hasDerivAt_comp_pi_of_partial hgδ'_cont (fun k y => (hderivs k y).1)
        (γ := fun h k => x k + h * v k) (γ' := v) (u0 := 0) fun k => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (x k)
      have h0 : (fun k => x k + 0 * v k) = x := by ext k; simp
      have hsq : ∑ k : ι, gδ' k x * v k = ∑ k : ι, (v k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by simp [v, sq]
      rwa [h0, hsq] at h
    have htend := hasDerivAt_iff_tendsto_slope_zero.mp hd_dir
    have h0 : (fun k => x k + 0 * v k) = x := by ext k; simp
    simp only [zero_add, h0, smul_eq_mul] at htend
    have hle_slope : ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ * (gδ (fun k => x k + h * v k) - gδ x) ≤
        Real.sqrt (∑ k : ι, (v k) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have h1 := hgδ_lip (fun k => x k + h * v k) x
      have hnorm : ‖WithLp.toLp 2 (fun k => x k + h * v k) - WithLp.toLp 2 x‖ =
          h * Real.sqrt (∑ k : ι, (v k) ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        have heq : ∑ k : ι, ‖(WithLp.toLp 2 (fun k => x k + h * v k) - WithLp.toLp 2 x) k‖ ^ 2 =
            h ^ 2 * ∑ k : ι, (v k) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
            simp [Real.norm_eq_abs, mul_pow]
        rw [heq, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
      rw [hnorm] at h1
      have h2 := le_trans (le_abs_self _) h1
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hh.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at h3
    have hle_lim : ∑ k : ι, (v k) ^ 2 ≤ Real.sqrt (∑ k : ι, (v k) ^ 2) := by
      haveI : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact le_of_tendsto (htend.mono_left (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ h => ne_of_gt h)) hle_slope
    have hnn : 0 ≤ ∑ k : ι, (v k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (∑ k : ι, (v k) ^ 2)]
  exact ⟨hgδ_cont, hgδ'_cont, hgδ''_cont, hgδ_R, hgδ_grad, hgδ''_bd,
    fun k x => (hderivs k x).1, fun k x => (hderivs k x).2⟩

private lemma gaussian_mgf_of_bounded_lip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} {R : ℝ}
    (hR : ∀ x, |g x| ≤ R)
    (hlip : ∀ x y, |g x - g y| ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖)
    {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, Real.exp (lam * (g x - ∫ y, g y ∂(stdGaussPi ι))) ∂(stdGaussPi ι) ≤
      Real.exp (lam ^ 2 / 2) := by
  letI : IsProbabilityMeasure (stdGaussPi ι) := isProbabilityMeasure_stdGaussPi ι
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR 0)
  let g0 : (ι → ℝ) → ℝ := fun x => g x - ∫ y, g y ∂(stdGaussPi ι)
  have hg0_lip : ∀ x y, |g0 x - g0 y| ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := fun x y => by
    have : g0 x - g0 y = g x - g y := by simp [g0]
    rw [this]; exact hlip x y
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    by_cases hι : IsEmpty ι
    · refine ⟨1, zero_lt_one, fun y _ => by rw [Subsingleton.elim y x]; simpa using hε⟩
    · rw [not_isEmpty_iff] at hι
      have hcp : (0 : ℝ) < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
      refine ⟨ε / Real.sqrt (Fintype.card ι), div_pos hε hcp, fun y hy => ?_⟩
      rw [Real.dist_eq]
      calc |g y - g x| ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := hlip y x
        _ ≤ Real.sqrt (Fintype.card ι) * dist y x := by
            have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * dist y x) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
              simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
              calc ∑ i : ι, (y i - x i) ^ 2 ≤ ∑ _i : ι, (dist y x) ^ 2 := Finset.sum_le_sum fun i _ => by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x i) 2
                _ = (Fintype.card ι : ℝ) * (dist y x) ^ 2 := by simp
            exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
        _ < ε := by
            have := mul_lt_mul_of_pos_left hy hcp
            rwa [mul_div_cancel₀ ε hcp.ne'] at this
  have hmean_bd : |∫ y, g y ∂(stdGaussPi ι)| ≤ R := by
    have hint : Integrable g (stdGaussPi ι) :=
      (integrable_const R).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hR y)
    exact le_trans abs_integral_le_integral_abs (le_trans (integral_mono hint.abs (integrable_const R) hR) (by simp))
  have hg0_R : ∀ x, |g0 x| ≤ 2 * R := fun x => by
    calc |g x - ∫ y, g y ∂(stdGaussPi ι)| ≤ |g x| + |∫ y, g y ∂(stdGaussPi ι)| := abs_sub _ _
      _ ≤ R + R := add_le_add (hR x) hmean_bd
      _ = 2 * R := by ring
  have hg0_mean : ∫ x, g0 x ∂(stdGaussPi ι) = 0 := by
    have hint : Integrable g (stdGaussPi ι) :=
      (integrable_const R).mono' hg_cont.aestronglyMeasurable (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hR y)
    simp only [g0]
    rw [integral_sub hint (integrable_const _)]
    simp
  -- Mollify g0 with δ = 1/(n+1) and pass to limit n → ∞:
  let g_seq : ℕ → (ι → ℝ) → ℝ := fun n x =>
    let δ : ℝ := ((n : ℝ) + 1)⁻¹
    (∫ z, g0 (fun j => x j + δ * z j) ∂(stdGaussPi ι)) -
      ∫ y, (∫ z, g0 (fun j => y j + δ * z j) ∂(stdGaussPi ι)) ∂(stdGaussPi ι)
  have hmgf_n : ∀ n : ℕ, ∫ x, Real.exp (lam * g_seq n x) ∂(stdGaussPi ι) ≤ Real.exp (lam ^ 2 / 2) := by
    intro n
    let δ : ℝ := ((n : ℝ) + 1)⁻¹
    have hδ : 0 < δ := inv_pos.mpr (by positivity)
    obtain ⟨hc, hc', hc'', hbd, hgr, hbd2, hd1, hd2⟩ := gaussian_mollify_pi_smooth hδ hg0_R hg0_lip
    let μn := ∫ y, (∫ z, g0 (fun j => y j + δ * z j) ∂(stdGaussPi ι)) ∂(stdGaussPi ι)
    have hμn_bd : |μn| ≤ 2 * R := by
      have hint : Integrable (fun y => ∫ z, g0 (fun j => y j + δ * z j) ∂(stdGaussPi ι)) (stdGaussPi ι) :=
        (integrable_const (2 * R)).mono' hc.aestronglyMeasurable (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hbd y)
      exact le_trans abs_integral_le_integral_abs (le_trans (integral_mono hint.abs (integrable_const _) hbd) (by simp))
    refine herbst_smooth (R := 4 * R) (M2 := 2 * (2 * R) / δ ^ 2)
      (hc.sub continuous_const) hc' hc''
      (fun x => by
        calc |(∫ z, g0 (fun j => x j + δ * z j) ∂(stdGaussPi ι)) - μn|
            ≤ |∫ z, g0 (fun j => x j + δ * z j) ∂(stdGaussPi ι)| + |μn| := abs_sub _ _
          _ ≤ 2 * R + 2 * R := add_le_add (hbd x) hμn_bd
          _ = 4 * R := by ring)
      hgr hbd2
      (fun k x => by simpa using (hd1 k x).sub_const μn)
      hd2
      (by
        have hint : Integrable (fun y => ∫ z, g0 (fun j => y j + δ * z j) ∂(stdGaussPi ι)) (stdGaussPi ι) :=
          (integrable_const (2 * R)).mono' hc.aestronglyMeasurable (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hbd y)
        change ∫ x, ((∫ z, g0 (fun j => x j + δ * z j) ∂(stdGaussPi ι)) - μn) ∂(stdGaussPi ι) = 0
        rw [integral_sub hint (integrable_const _)]
        simp [μn])
      hlam
  have hdiff_n : ∀ (n : ℕ) (x : ι → ℝ),
      |(∫ z, g0 (fun j => x j + ((n : ℝ) + 1)⁻¹ * z j) ∂(stdGaussPi ι)) - g0 x| ≤
        ((n : ℝ) + 1)⁻¹ * Real.sqrt (Fintype.card ι) := by
    intro n x
    let δ : ℝ := ((n : ℝ) + 1)⁻¹
    have hδ : 0 < δ := inv_pos.mpr (by positivity)
    have hint1 : Integrable (fun z => g0 (fun j => x j + δ * z j)) (stdGaussPi ι) :=
      (integrable_const (2 * R)).mono' ((hg_cont.sub continuous_const).comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hg0_R _)
    have hint_norm : Integrable (fun z : ι → ℝ => ‖WithLp.toLp 2 z‖) (stdGaussPi ι) := by
      have hsq : Integrable (fun z : ι → ℝ => ‖WithLp.toLp 2 z‖ ^ 2) (stdGaussPi ι) := by
        have heq : (fun z : ι → ℝ => ‖WithLp.toLp 2 z‖ ^ 2) = fun z => ∑ k : ι, (z k) ^ 2 := by
          ext z; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [heq]; exact integrable_finset_sum Finset.univ fun k _ => integrable_sq_coord_stdGaussPi k
      refine ((integrable_const (1 : ℝ)).add hsq).mono' (continuous_norm.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable
        (ae_of_all _ fun z => by
          simp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          nlinarith [norm_nonneg (WithLp.toLp 2 z), sq_nonneg (‖WithLp.toLp 2 z‖ - 1)])
    have hEnorm : ∫ z : ι → ℝ, ‖WithLp.toLp 2 z‖ ∂(stdGaussPi ι) ≤ Real.sqrt (Fintype.card ι) := by
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      have hmp := measurePreserving_comp_inj_stdGaussPi e e.injective
      have h1 : ∫ z : ι → ℝ, ‖WithLp.toLp 2 z‖ ∂(stdGaussPi ι) =
          ∫ w : Fin (Fintype.card ι) → ℝ, ‖WithLp.toLp 2 w‖ ∂(stdGaussPi (Fin (Fintype.card ι))) := by
        have hc_n : Continuous (fun w : Fin (Fintype.card ι) → ℝ => ‖WithLp.toLp 2 w‖) :=
          continuous_norm.comp (PiLp.continuous_toLp 2 _)
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hc_n.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1; exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
      rw [h1]; exact expected_norm_stdGaussPi_le_sqrt _
    calc |(∫ z, g0 (fun j => x j + δ * z j) ∂(stdGaussPi ι)) - g0 x|
        = |∫ z, (g0 (fun j => x j + δ * z j) - g0 x) ∂(stdGaussPi ι)| := by
          rw [integral_sub hint1 (integrable_const _)]; simp
      _ ≤ ∫ z, |g0 (fun j => x j + δ * z j) - g0 x| ∂(stdGaussPi ι) := abs_integral_le_integral_abs
      _ ≤ ∫ z, δ * ‖WithLp.toLp 2 z‖ ∂(stdGaussPi ι) :=
          integral_mono (hint1.sub (integrable_const _)).abs (hint_norm.const_mul δ) fun z => by
            have h1 := hg0_lip (fun j => x j + δ * z j) x
            have h2 : ‖WithLp.toLp 2 (fun j => x j + δ * z j) - WithLp.toLp 2 x‖ = δ * ‖WithLp.toLp 2 z‖ := by
              rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
              have heq : ∑ j : ι, ‖(WithLp.toLp 2 (fun j => x j + δ * z j) - WithLp.toLp 2 x) j‖ ^ 2 =
                  δ ^ 2 * ∑ j : ι, ‖(WithLp.toLp 2 z) j‖ ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, mul_pow]
              rw [heq, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
            rwa [h2] at h1
      _ = δ * ∫ z, ‖WithLp.toLp 2 z‖ ∂(stdGaussPi ι) := integral_const_mul _ _
      _ ≤ δ * Real.sqrt (Fintype.card ι) := mul_le_mul_of_nonneg_left hEnorm hδ.le
  have htend_pt : ∀ x, Tendsto (fun n => Real.exp (lam * g_seq n x)) atTop (𝓝 (Real.exp (lam * g0 x))) := by
    intro x
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * Real.sqrt (Fintype.card ι)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).mul_const (Real.sqrt (Fintype.card ι))
      simpa using this
    have h1 : Tendsto (fun n : ℕ => ∫ z, g0 (fun j => x j + ((n : ℝ) + 1)⁻¹ * z j) ∂(stdGaussPi ι)) atTop (𝓝 (g0 x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hdiff_n n x) h0
    have h2 : Tendsto (fun n : ℕ => ∫ y, (∫ z, g0 (fun j => y j + ((n : ℝ) + 1)⁻¹ * z j) ∂(stdGaussPi ι)) ∂(stdGaussPi ι))
        atTop (𝓝 0) := by
      rw [← hg0_mean, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
      have hint_g0 : Integrable g0 (stdGaussPi ι) :=
        (integrable_const (2 * R)).mono' (hg_cont.sub continuous_const).aestronglyMeasurable
          (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hg0_R y)
      obtain ⟨hc, _, _, hbd, _, _, _, _⟩ := gaussian_mollify_pi_smooth (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) hg0_R hg0_lip
      have hint_m : Integrable (fun y => ∫ z, g0 (fun j => y j + ((n : ℝ) + 1)⁻¹ * z j) ∂(stdGaussPi ι)) (stdGaussPi ι) :=
        (integrable_const (2 * R)).mono' hc.aestronglyMeasurable (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hbd y)
      rw [Real.norm_eq_abs, ← integral_sub hint_m hint_g0]
      exact le_trans abs_integral_le_integral_abs
        (le_trans (integral_mono (hint_m.sub hint_g0).abs (integrable_const _) (hdiff_n n)) (by simp))
    have h3 : Tendsto (fun n => g_seq n x) atTop (𝓝 (g0 x)) := by
      simpa [g_seq] using h1.sub h2
    exact Real.continuous_exp.continuousAt.tendsto.comp (h3.const_mul lam)
  have htend_int : Tendsto (fun n => ∫ x, Real.exp (lam * g_seq n x) ∂(stdGaussPi ι)) atTop
      (𝓝 (∫ x, Real.exp (lam * g0 x) ∂(stdGaussPi ι))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (lam * (4 * R)))
      (fun n => by
        obtain ⟨hc, _, _, _, _, _, _, _⟩ := gaussian_mollify_pi_smooth (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) hg0_R hg0_lip
        exact (Real.continuous_exp.comp ((hc.sub continuous_const).const_mul lam)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun x => by
        obtain ⟨hc, _, _, hbd, _, _, _, _⟩ := gaussian_mollify_pi_smooth (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)) hg0_R hg0_lip
        have hint_m : Integrable (fun y => ∫ z, g0 (fun j => y j + ((n : ℝ) + 1)⁻¹ * z j) ∂(stdGaussPi ι)) (stdGaussPi ι) :=
          (integrable_const (2 * R)).mono' hc.aestronglyMeasurable (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hbd y)
        have hμ_bd : |∫ y, (∫ z, g0 (fun j => y j + ((n : ℝ) + 1)⁻¹ * z j) ∂(stdGaussPi ι)) ∂(stdGaussPi ι)| ≤ 2 * R :=
          le_trans abs_integral_le_integral_abs (le_trans (integral_mono hint_m.abs (integrable_const _) hbd) (by simp))
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam.le)
        calc g_seq n x ≤ |g_seq n x| := le_abs_self _
          _ ≤ 2 * R + 2 * R := le_trans (abs_sub _ _) (add_le_add (hbd x) hμ_bd)
          _ = 4 * R := by ring)
      (ae_of_all _ htend_pt)
  exact le_of_tendsto htend_int (Eventually.of_forall hmgf_n)

private lemma gaussian_tail_of_lip {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ}
    (hlip : ∀ x y, |g x - g y| ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖)
    {t : ℝ} (ht : 0 < t) :
    ((stdGaussPi ι) {x | t < g x - ∫ y, g y ∂(stdGaussPi ι)}).toReal ≤ Real.exp (-(t ^ 2) / 2) := by
  letI : IsProbabilityMeasure (stdGaussPi ι) := isProbabilityMeasure_stdGaussPi ι
  -- Truncate g to g_n(x) = max (-n) (min n (g x)), apply Chernoff, then take n → ∞:
  let clamp : ℕ → (ι → ℝ) → ℝ := fun n x => max (-(n : ℝ)) (min (n : ℝ) (g x))
  have hclamp_bd : ∀ n x, |clamp n x| ≤ (n : ℝ) := fun n x => by
    simp only [clamp, abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)
  have hclamp_lip : ∀ n x y, |clamp n x - clamp n y| ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
    intro n x y
    have h1 : |clamp n x - clamp n y| ≤ |g x - g y| := by
      simp only [clamp]
      have ha : |max (-(n : ℝ)) (min (n : ℝ) (g x)) - max (-(n : ℝ)) (min (n : ℝ) (g y))| ≤
          |min (n : ℝ) (g x) - min (n : ℝ) (g y)| := by
        rw [max_comm (-(n : ℝ)), max_comm (-(n : ℝ))]
        exact abs_max_sub_max_le_abs _ _ _
      have hb : |min (n : ℝ) (g x) - min (n : ℝ) (g y)| ≤ |g x - g y| := by
        rcases le_total (n : ℝ) (g x) with hx | hx <;> rcases le_total (n : ℝ) (g y) with hy | hy
        · simp [min_eq_left hx, min_eq_left hy]
        · rw [min_eq_left hx, min_eq_right hy, abs_le]
          constructor <;> linarith [le_abs_self (g x - g y), neg_abs_le (g x - g y)]
        · rw [min_eq_right hx, min_eq_left hy, abs_le]
          constructor <;> linarith [le_abs_self (g x - g y), neg_abs_le (g x - g y)]
        · simp [min_eq_right hx, min_eq_right hy]
      exact le_trans ha hb
    exact le_trans h1 (hlip x y)
  have htail_clamp : ∀ (n : ℕ) {s : ℝ}, 0 < s →
      ((stdGaussPi ι) {x | s ≤ clamp n x - ∫ y, clamp n y ∂(stdGaussPi ι)}).toReal ≤
        Real.exp (-(s ^ 2) / 2) := by
    intro n s hs
    let μn := ∫ y, clamp n y ∂(stdGaussPi ι)
    have hmgf := gaussian_mgf_of_bounded_lip (hclamp_bd n) (hclamp_lip n) hs
    have hcont_c : Continuous (clamp n) := by
      -- Continuous from 1-Lipschitz:
      rw [Metric.continuous_iff]
      intro x ε hε
      by_cases hι : IsEmpty ι
      · refine ⟨1, zero_lt_one, fun y _ => by rw [Subsingleton.elim y x]; simpa using hε⟩
      · rw [not_isEmpty_iff] at hι
        have hcp : (0 : ℝ) < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
        refine ⟨ε / Real.sqrt (Fintype.card ι), div_pos hε hcp, fun y hy => ?_⟩
        rw [Real.dist_eq]
        calc |clamp n y - clamp n x| ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := hclamp_lip n y x
          _ ≤ Real.sqrt (Fintype.card ι) * dist y x := by
              have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * dist y x) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
                simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
                calc ∑ i : ι, (y i - x i) ^ 2 ≤ ∑ _i : ι, (dist y x) ^ 2 := Finset.sum_le_sum fun i _ => by
                      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x i) 2
                  _ = (Fintype.card ι : ℝ) * (dist y x) ^ 2 := by simp
              exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
          _ < ε := by have := mul_lt_mul_of_pos_left hy hcp; rwa [mul_div_cancel₀ ε hcp.ne'] at this
    have hint_exp : Integrable (fun x => Real.exp (s * (clamp n x - μn))) (stdGaussPi ι) := by
      have hμ_bd : |μn| ≤ n := by
        have hint : Integrable (clamp n) (stdGaussPi ι) :=
          (integrable_const (n : ℝ)).mono' hcont_c.aestronglyMeasurable
            (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hclamp_bd n y)
        exact le_trans abs_integral_le_integral_abs (le_trans (integral_mono hint.abs (integrable_const _) (hclamp_bd n)) (by simp))
      refine (integrable_const (Real.exp (s * (2 * n)))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs.le)
      calc clamp n x - μn ≤ |clamp n x - μn| := le_abs_self _
        _ ≤ (n : ℝ) + n := le_trans (abs_sub _ _) (add_le_add (hclamp_bd n x) hμ_bd)
        _ = 2 * n := by ring
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (Real.exp_pos (s * (clamp n x - μn))).le)
      hint_exp (Real.exp (s ^ 2))
    have hsub : {x | s ≤ clamp n x - μn} ⊆ {x | Real.exp (s ^ 2) ≤ Real.exp (s * (clamp n x - μn))} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx ⊢
      refine Real.exp_le_exp.mpr ?_
      nlinarith
    have hmeas_le : ((stdGaussPi ι) {x | s ≤ clamp n x - μn}).toReal ≤
        ((stdGaussPi ι) {x | Real.exp (s ^ 2) ≤ Real.exp (s * (clamp n x - μn))}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hle1 : Real.exp (s ^ 2) * ((stdGaussPi ι) {x | s ≤ clamp n x - μn}).toReal ≤ Real.exp (s ^ 2 / 2) :=
      calc Real.exp (s ^ 2) * ((stdGaussPi ι) {x | s ≤ clamp n x - μn}).toReal
          ≤ Real.exp (s ^ 2) * ((stdGaussPi ι) {x | Real.exp (s ^ 2) ≤ Real.exp (s * (clamp n x - μn))}).toReal :=
            mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le
        _ ≤ ∫ x, Real.exp (s * (clamp n x - μn)) ∂(stdGaussPi ι) := hmarkov
        _ ≤ Real.exp (s ^ 2 / 2) := hmgf
    have hdiv := (le_div_iff₀' (Real.exp_pos (s ^ 2))).mpr hle1
    rw [← Real.exp_sub] at hdiv
    have hval : s ^ 2 / 2 - s ^ 2 = -(s ^ 2) / 2 := by ring
    rwa [hval] at hdiv
  -- Show ∫ clamp n → ∫ g by DCT, then conclude P(g - Eg > t) ≤ exp(-t^2/2):
  have hint_norm : Integrable (fun x : ι → ℝ => ‖WithLp.toLp 2 x‖) (stdGaussPi ι) := by
    have hsq : Integrable (fun z : ι → ℝ => ‖WithLp.toLp 2 z‖ ^ 2) (stdGaussPi ι) := by
      have heq : (fun z : ι → ℝ => ‖WithLp.toLp 2 z‖ ^ 2) = fun z => ∑ k : ι, (z k) ^ 2 := by
        ext z; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]; exact integrable_finset_sum Finset.univ fun k _ => integrable_sq_coord_stdGaussPi k
    refine ((integrable_const (1 : ℝ)).add hsq).mono' (continuous_norm.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable
      (ae_of_all _ fun z => by
        simp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        nlinarith [norm_nonneg (WithLp.toLp 2 z), sq_nonneg (‖WithLp.toLp 2 z‖ - 1)])
  have hclamp_tend : ∀ x, Tendsto (fun n => clamp n x) atTop (𝓝 (g x)) := by
    intro x
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |g x|) fun n hn => ?_
    have h1 : |g x| ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
    have ⟨h2, h3⟩ := abs_le.mp h1
    simp [clamp, min_eq_right h3, max_eq_right h2]
  have hmean_tend : Tendsto (fun n => ∫ y, clamp n y ∂(stdGaussPi ι)) atTop (𝓝 (∫ y, g y ∂(stdGaussPi ι))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |g 0| + ‖WithLp.toLp 2 y‖)
      (fun n => by
        refine Continuous.aestronglyMeasurable ?_
        rw [Metric.continuous_iff]
        intro x ε hε
        by_cases hι : IsEmpty ι
        · refine ⟨1, zero_lt_one, fun y _ => by rw [Subsingleton.elim y x]; simpa using hε⟩
        · rw [not_isEmpty_iff] at hι
          have hcp : (0 : ℝ) < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
          refine ⟨ε / Real.sqrt (Fintype.card ι), div_pos hε hcp, fun y hy => ?_⟩
          rw [Real.dist_eq]
          calc |clamp n y - clamp n x| ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := hclamp_lip n y x
            _ ≤ Real.sqrt (Fintype.card ι) * dist y x := by
                have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * dist y x) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
                  simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
                  calc ∑ i : ι, (y i - x i) ^ 2 ≤ ∑ _i : ι, (dist y x) ^ 2 := Finset.sum_le_sum fun i _ => by
                        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x i) 2
                    _ = (Fintype.card ι : ℝ) * (dist y x) ^ 2 := by simp
                exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
            _ < ε := by have := mul_lt_mul_of_pos_left hy hcp; rwa [mul_div_cancel₀ ε hcp.ne'] at this)
      ((integrable_const |g 0|).add hint_norm)
      (fun n => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        have h1 : |clamp n y| ≤ |g y| := by
          simp only [clamp, abs_le]
          constructor
          · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (g y), Nat.cast_nonneg (α := ℝ) n]) (neg_abs_le (g y)))
          · exact max_le (by linarith [abs_nonneg (g y), Nat.cast_nonneg (α := ℝ) n]) (le_trans (min_le_right _ _) (le_abs_self _))
        have h2 := hlip y 0
        simp only [WithLp.toLp_zero, sub_zero] at h2
        have h3 := abs_sub_abs_le_abs_sub (g y) (g 0)
        linarith)
      (ae_of_all _ hclamp_tend)
  -- For any 0 < s < t, {g - Eg > t} ⊆ ⋃ N, ⋂ n ≥ N, {clamp n - E[clamp n] ≥ s}, hence measure ≤ exp(-s^2/2)!
  have hle_s : ∀ s : ℝ, 0 < s → s < t →
      ((stdGaussPi ι) {x | t < g x - ∫ y, g y ∂(stdGaussPi ι)}).toReal ≤ Real.exp (-(s ^ 2) / 2) := by
    intro s hs hst
    let A : ℕ → Set (ι → ℝ) := fun N => ⋂ n ≥ N, {x | s ≤ clamp n x - ∫ y, clamp n y ∂(stdGaussPi ι)}
    have hsub : {x | t < g x - ∫ y, g y ∂(stdGaussPi ι)} ⊆ ⋃ N : ℕ, A N := by
      intro x hx
      have htend_x : Tendsto (fun n => clamp n x - ∫ y, clamp n y ∂(stdGaussPi ι)) atTop
          (𝓝 (g x - ∫ y, g y ∂(stdGaussPi ι))) := (hclamp_tend x).sub hmean_tend
      have hev := htend_x.eventually (Ioi_mem_nhds (lt_trans hst hx))
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun n hn => (hN n hn).le⟩
    have hmono : Monotone A := fun N₁ N₂ hN x hx =>
      Set.mem_iInter₂.mpr fun n hn => Set.mem_iInter₂.mp hx n (le_trans hN hn)
    have hAN_le : ∀ N : ℕ, ((stdGaussPi ι) (A N)) ≤ ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) := by
      intro N
      have h1 : A N ⊆ {x | s ≤ clamp N x - ∫ y, clamp N y ∂(stdGaussPi ι)} :=
        fun x hx => Set.mem_iInter₂.mp hx N le_rfl
      calc (stdGaussPi ι) (A N)
          ≤ (stdGaussPi ι) {x | s ≤ clamp N x - ∫ y, clamp N y ∂(stdGaussPi ι)} := measure_mono h1
        _ = ENNReal.ofReal ((stdGaussPi ι) {x | s ≤ clamp N x - ∫ y, clamp N y ∂(stdGaussPi ι)}).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) := ENNReal.ofReal_le_ofReal (htail_clamp N hs)
    have hU_le : (stdGaussPi ι) (⋃ N : ℕ, A N) ≤ ENNReal.ofReal (Real.exp (-(s ^ 2) / 2)) := by
      rw [hmono.measure_iUnion]
      exact iSup_le hAN_le
    calc ((stdGaussPi ι) {x | t < g x - ∫ y, g y ∂(stdGaussPi ι)}).toReal
        ≤ ((stdGaussPi ι) (⋃ N : ℕ, A N)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ (ENNReal.ofReal (Real.exp (-(s ^ 2) / 2))).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_le
      _ = Real.exp (-(s ^ 2) / 2) := ENNReal.toReal_ofReal (Real.exp_pos _).le
  -- Send s → t⁻:
  have htend_exp : Tendsto (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) (𝓝[<] t) (𝓝 (Real.exp (-(t ^ 2) / 2))) :=
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(s ^ 2) / 2)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev_s : ∀ᶠ s : ℝ in 𝓝[<] t,
      ((stdGaussPi ι) {x | t < g x - ∫ y, g y ∂(stdGaussPi ι)}).toReal ≤ Real.exp (-(s ^ 2) / 2) := by
    have hmem : Set.Ioo 0 t ∈ 𝓝[<] t := Ioo_mem_nhdsLT ht
    filter_upwards [hmem] with s ⟨hs0, hst⟩
    exact hle_s s hs0 hst
  exact ge_of_tendsto htend_exp hev_s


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


/-! ### Part 5: Gordon Min-Max Lower Bound, Wallis Formula, and Monotonicity -/

private noncomputable def minmaxSmooth {M N : ℕ} (β : ℝ)
    (z : Fin (M + 1) → Fin (N + 1) → ℝ) : ℝ :=
  -(β⁻¹) * Real.log (∑ i : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * z i j))⁻¹)

private noncomputable def mmQ {M N : ℕ} (β : ℝ)
    (z : Fin (M + 1) → Fin (N + 1) → ℝ) (i : Fin (M + 1)) : ℝ :=
  (∑ j : Fin (N + 1), Real.exp (β * z i j))⁻¹ /
    ∑ i' : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * z i' j))⁻¹

private noncomputable def mmW {M N : ℕ} (β : ℝ)
    (z : Fin (M + 1) → Fin (N + 1) → ℝ) (i : Fin (M + 1)) (j : Fin (N + 1)) : ℝ :=
  mmQ β z i * softmax β (z i) j

private lemma sum_inv_sum_exp_pos {M N : ℕ} (β : ℝ)
    (z : Fin (M + 1) → Fin (N + 1) → ℝ) :
    0 < ∑ i : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * z i j))⁻¹ :=
  Finset.sum_pos (fun i _ => inv_pos.mpr (sum_exp_pos β (z i))) Finset.univ_nonempty

private lemma mmQ_nonneg {M N : ℕ} (β : ℝ) (z : Fin (M + 1) → Fin (N + 1) → ℝ)
    (i : Fin (M + 1)) : 0 ≤ mmQ β z i :=
  div_nonneg (inv_nonneg.mpr (sum_exp_pos β (z i)).le) (sum_inv_sum_exp_pos β z).le

private lemma mmQ_le_one {M N : ℕ} (β : ℝ) (z : Fin (M + 1) → Fin (N + 1) → ℝ)
    (i : Fin (M + 1)) : mmQ β z i ≤ 1 := by
  unfold mmQ
  rw [div_le_one (sum_inv_sum_exp_pos β z)]
  exact Finset.single_le_sum (f := fun i' => (∑ j, Real.exp (β * z i' j))⁻¹)
    (fun i' _ => inv_nonneg.mpr (sum_exp_pos β (z i')).le) (Finset.mem_univ i)

private lemma sum_mmQ_eq_one {M N : ℕ} (β : ℝ) (z : Fin (M + 1) → Fin (N + 1) → ℝ) :
    ∑ i : Fin (M + 1), mmQ β z i = 1 := by
  unfold mmQ
  rw [← Finset.sum_div, div_self (sum_inv_sum_exp_pos β z).ne']

private lemma mmW_nonneg {M N : ℕ} (β : ℝ) (z : Fin (M + 1) → Fin (N + 1) → ℝ)
    (i : Fin (M + 1)) (j : Fin (N + 1)) : 0 ≤ mmW β z i j :=
  mul_nonneg (mmQ_nonneg β z i) (softmax_nonneg β (z i) j)

private lemma mmW_le_one {M N : ℕ} (β : ℝ) (z : Fin (M + 1) → Fin (N + 1) → ℝ)
    (i : Fin (M + 1)) (j : Fin (N + 1)) : mmW β z i j ≤ 1 := by
  unfold mmW
  calc mmQ β z i * softmax β (z i) j ≤ 1 * 1 :=
        mul_le_mul (mmQ_le_one β z i) (softmax_le_one β (z i) j) (softmax_nonneg β (z i) j) zero_le_one
    _ = 1 := one_mul 1

private lemma sum_mmW_eq_one {M N : ℕ} (β : ℝ) (z : Fin (M + 1) → Fin (N + 1) → ℝ) :
    ∑ i : Fin (M + 1), ∑ j : Fin (N + 1), mmW β z i j = 1 := by
  unfold mmW
  simp_rw [← Finset.mul_sum, sum_softmax_eq_one, mul_one]
  exact sum_mmQ_eq_one β z

private lemma minmax_sub_le_minmaxSmooth {M N : ℕ} {β : ℝ} (hβ : 0 < β)
    (z : Fin (M + 1) → Fin (N + 1) → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty (z i)) -
      β⁻¹ * Real.log (M + 1 : ℝ) ≤ minmaxSmooth β z := by
  set m := Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty (z i)
  have hterm : ∀ i : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * z i j))⁻¹ ≤ Real.exp (-(β * m)) := by
    intro i
    have hm_le : m ≤ Finset.univ.sup' Finset.univ_nonempty (z i) :=
      Finset.inf'_le (fun i' => Finset.univ.sup' Finset.univ_nonempty (z i')) (Finset.mem_univ i)
    have hsup_le : Finset.univ.sup' Finset.univ_nonempty (z i) ≤ lse β (z i) := sup_le_lse hβ (z i)
    have hbm : β * m ≤ Real.log (∑ j : Fin (N + 1), Real.exp (β * z i j)) := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans hm_le hsup_le) hβ.le
      unfold lse at h1
      rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at h1
    have hexp_le : Real.exp (β * m) ≤ ∑ j : Fin (N + 1), Real.exp (β * z i j) := by
      rw [← Real.exp_log (sum_exp_pos β (z i))]
      exact Real.exp_le_exp.mpr hbm
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hexp_le
  have hsum : ∑ i : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * z i j))⁻¹ ≤
      (M + 1 : ℝ) * Real.exp (-(β * m)) := by
    calc ∑ i : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * z i j))⁻¹
        ≤ ∑ _i : Fin (M + 1), Real.exp (-(β * m)) := Finset.sum_le_sum fun i _ => hterm i
      _ = (M + 1 : ℝ) * Real.exp (-(β * m)) := by simp
  have hlog : Real.log (∑ i : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * z i j))⁻¹) ≤
      Real.log (M + 1 : ℝ) - β * m := by
    calc Real.log (∑ i : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * z i j))⁻¹)
        ≤ Real.log ((M + 1 : ℝ) * Real.exp (-(β * m))) :=
          Real.log_le_log (sum_inv_sum_exp_pos β z) hsum
      _ = Real.log (M + 1 : ℝ) + Real.log (Real.exp (-(β * m))) :=
          Real.log_mul (by positivity) (Real.exp_pos _).ne'
      _ = Real.log (M + 1 : ℝ) - β * m := by rw [Real.log_exp]; ring
  unfold minmaxSmooth
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
  have h1 : β⁻¹ * (Real.log (M + 1 : ℝ) - β * m) = β⁻¹ * Real.log (M + 1 : ℝ) - m := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
  linarith

private lemma minmaxSmooth_le_minmax_add {M N : ℕ} {β : ℝ} (hβ : 0 < β)
    (z : Fin (M + 1) → Fin (N + 1) → ℝ) :
    minmaxSmooth β z ≤
      (Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty (z i)) +
        β⁻¹ * Real.log (N + 1 : ℝ) := by
  suffices h : ∀ i : Fin (M + 1),
      minmaxSmooth β z ≤ Finset.univ.sup' Finset.univ_nonempty (z i) + β⁻¹ * Real.log (N + 1 : ℝ) by
    have hle : minmaxSmooth β z - β⁻¹ * Real.log (N + 1 : ℝ) ≤
        Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty (z i) :=
      Finset.le_inf' _ _ fun i _ => by linarith [h i]
    linarith
  intro i
  have h1 : (∑ j : Fin (N + 1), Real.exp (β * z i j))⁻¹ ≤
      ∑ i' : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * z i' j))⁻¹ :=
    Finset.single_le_sum (f := fun i' => (∑ j, Real.exp (β * z i' j))⁻¹)
      (fun i' _ => inv_nonneg.mpr (sum_exp_pos β (z i')).le) (Finset.mem_univ i)
  have hlog : -Real.log (∑ j : Fin (N + 1), Real.exp (β * z i j)) ≤
      Real.log (∑ i' : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * z i' j))⁻¹) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr (sum_exp_pos β (z i))) h1
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
  have hlse : minmaxSmooth β z ≤ lse β (z i) := by
    unfold minmaxSmooth lse; linarith
  exact le_trans hlse (lse_le_sup_add hβ (z i))

private lemma hasDerivAt_minmaxSmooth_comp {M N : ℕ} {β : ℝ} (hβ : 0 < β)
    {γ γ' : ℝ → Fin (M + 1) → Fin (N + 1) → ℝ} {t : ℝ}
    (hγ : ∀ i j, HasDerivAt (fun s => γ s i j) (γ' t i j) t) :
    HasDerivAt (fun s => minmaxSmooth β (γ s))
      (∑ i : Fin (M + 1), ∑ j : Fin (N + 1), mmW β (γ t) i j * γ' t i j) t := by
  have hS : ∀ i : Fin (M + 1), HasDerivAt (fun s => ∑ j, Real.exp (β * γ s i j))
      (∑ j, Real.exp (β * γ t i j) * (β * γ' t i j)) t := fun i =>
    HasDerivAt.fun_sum fun j _ => ((hγ i j).const_mul β).exp
  have hSinv : ∀ i : Fin (M + 1), HasDerivAt (fun s => (∑ j, Real.exp (β * γ s i j))⁻¹)
      (-(∑ j, Real.exp (β * γ t i j) * (β * γ' t i j)) / (∑ j, Real.exp (β * γ t i j)) ^ 2) t :=
    fun i => (hS i).inv (sum_exp_pos β (γ t i)).ne'
  have hT := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hSinv i
  have hlog := hT.log (sum_inv_sum_exp_pos β (γ t)).ne'
  have hres := hlog.const_mul (-(β⁻¹))
  have hval : -(β⁻¹) * ((∑ i : Fin (M + 1), -(∑ j, Real.exp (β * γ t i j) * (β * γ' t i j)) /
        (∑ j, Real.exp (β * γ t i j)) ^ 2) /
      ∑ i : Fin (M + 1), (∑ j, Real.exp (β * γ t i j))⁻¹) =
      ∑ i : Fin (M + 1), ∑ j : Fin (N + 1), mmW β (γ t) i j * γ' t i j := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set Si := ∑ j : Fin (N + 1), Real.exp (β * γ t i j)
    set T := ∑ i' : Fin (M + 1), (∑ j : Fin (N + 1), Real.exp (β * γ t i' j))⁻¹
    have hSi : Si ≠ 0 := (sum_exp_pos β (γ t i)).ne'
    have hTne : T ≠ 0 := (sum_inv_sum_exp_pos β (γ t)).ne'
    have hrew : ∑ j : Fin (N + 1), Real.exp (β * γ t i j) * (β * γ' t i j) =
        β * Si * ∑ j : Fin (N + 1), softmax β (γ t i) j * γ' t i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold softmax; change _ = β * Si * (Real.exp (β * γ t i j) / Si * γ' t i j)
      field_simp [hSi]
    rw [hrew]
    simp only [mmW, mmQ, mul_assoc, ← Finset.mul_sum]
    change -(β⁻¹) * (-(β * (Si * ∑ j, softmax β (γ t i) j * γ' t i j)) / Si ^ 2 / T) =
      Si⁻¹ / T * ∑ j, softmax β (γ t i) j * γ' t i j
    field_simp [hβ.ne', hSi, hTne]
  exact hval ▸ hres

private lemma hasDerivAt_mmW_comp {M N : ℕ} {β : ℝ}
    {γ γ' : ℝ → Fin (M + 1) → Fin (N + 1) → ℝ} {t : ℝ}
    (i : Fin (M + 1)) (j : Fin (N + 1))
    (hγ : ∀ i' j', HasDerivAt (fun s => γ s i' j') (γ' t i' j') t) :
    HasDerivAt (fun s => mmW β (γ s) i j)
      (β * (mmW β (γ t) i j * (∑ i', ∑ j', mmW β (γ t) i' j' * γ' t i' j') +
        mmW β (γ t) i j * γ' t i j -
        2 * mmW β (γ t) i j * ∑ j', softmax β (γ t i) j' * γ' t i j')) t := by
  have hS : ∀ i' : Fin (M + 1), HasDerivAt (fun s => ∑ j', Real.exp (β * γ s i' j'))
      (∑ j', Real.exp (β * γ t i' j') * (β * γ' t i' j')) t := fun i' =>
    HasDerivAt.fun_sum fun j' _ => ((hγ i' j').const_mul β).exp
  have hSinv : ∀ i' : Fin (M + 1), HasDerivAt (fun s => (∑ j', Real.exp (β * γ s i' j'))⁻¹)
      (-(∑ j', Real.exp (β * γ t i' j') * (β * γ' t i' j')) / (∑ j', Real.exp (β * γ t i' j')) ^ 2) t :=
    fun i' => (hS i').inv (sum_exp_pos β (γ t i')).ne'
  have hT := HasDerivAt.fun_sum (u := Finset.univ) fun i' _ => hSinv i'
  have hQ := (hSinv i).div hT (sum_inv_sum_exp_pos β (γ t)).ne'
  have hP := hasDerivAt_softmax_comp (β := β) (γ := fun s => γ s i) (γ' := fun s => γ' s i) j (hγ i)
  have hW := hQ.mul hP
  have hrew_i : ∀ i' : Fin (M + 1),
      -(∑ j', Real.exp (β * γ t i' j') * (β * γ' t i' j')) / (∑ j', Real.exp (β * γ t i' j')) ^ 2 =
        -(β * (∑ j', Real.exp (β * γ t i' j'))⁻¹ * ∑ j', softmax β (γ t i') j' * γ' t i' j') := by
    intro i'
    set Si' := ∑ j', Real.exp (β * γ t i' j')
    have hSi' : Si' ≠ 0 := (sum_exp_pos β (γ t i')).ne'
    have h1 : ∑ j', Real.exp (β * γ t i' j') * (β * γ' t i' j') =
        β * Si' * ∑ j', softmax β (γ t i') j' * γ' t i' j' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => ?_
      unfold softmax; change _ = β * Si' * (Real.exp (β * γ t i' j') / Si' * γ' t i' j')
      field_simp [hSi']
    rw [h1]; field_simp [hSi']
  have hrew_T : (∑ i' : Fin (M + 1), -(∑ j', Real.exp (β * γ t i' j') * (β * γ' t i' j')) /
        (∑ j', Real.exp (β * γ t i' j')) ^ 2) =
      -(β * (∑ i', (∑ j', Real.exp (β * γ t i' j'))⁻¹) *
        ∑ i', ∑ j', mmW β (γ t) i' j' * γ' t i' j') := by
    simp_rw [hrew_i, Finset.sum_neg_distrib]
    congr 1
    set T := ∑ i', (∑ j', Real.exp (β * γ t i' j'))⁻¹
    have hTne : T ≠ 0 := (sum_inv_sum_exp_pos β (γ t)).ne'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [mmW, mmQ, mul_assoc, ← Finset.mul_sum]
    change β * ((∑ j', Real.exp (β * γ t i' j'))⁻¹ * ∑ j', softmax β (γ t i') j' * γ' t i' j') =
      β * (T * ((∑ j', Real.exp (β * γ t i' j'))⁻¹ / T * ∑ j', softmax β (γ t i') j' * γ' t i' j'))
    field_simp [hTne]
  have hval : ((-(∑ j', Real.exp (β * γ t i j') * (β * γ' t i j')) / (∑ j', Real.exp (β * γ t i j')) ^ 2 *
        ∑ i', (∑ j', Real.exp (β * γ t i' j'))⁻¹ -
        (∑ j', Real.exp (β * γ t i j'))⁻¹ *
          ∑ i', -(∑ j', Real.exp (β * γ t i' j') * (β * γ' t i' j')) / (∑ j', Real.exp (β * γ t i' j')) ^ 2) /
        (∑ i', (∑ j', Real.exp (β * γ t i' j'))⁻¹) ^ 2) * softmax β (γ t i) j +
      ((∑ j', Real.exp (β * γ t i j'))⁻¹ / ∑ i', (∑ j', Real.exp (β * γ t i' j'))⁻¹) *
        (β * (softmax β (γ t i) j * γ' t i j - softmax β (γ t i) j * ∑ j', softmax β (γ t i) j' * γ' t i j')) =
      β * (mmW β (γ t) i j * (∑ i', ∑ j', mmW β (γ t) i' j' * γ' t i' j') +
        mmW β (γ t) i j * γ' t i j -
        2 * mmW β (γ t) i j * ∑ j', softmax β (γ t i) j' * γ' t i j') := by
    rw [hrew_T, hrew_i i]
    set Si := ∑ j', Real.exp (β * γ t i j')
    set T := ∑ i', (∑ j', Real.exp (β * γ t i' j'))⁻¹
    have hTne : T ≠ 0 := (sum_inv_sum_exp_pos β (γ t)).ne'
    simp only [mmW, mmQ]
    change ((-(β * Si⁻¹ * ∑ j', softmax β (γ t i) j' * γ' t i j') * T -
        Si⁻¹ * -(β * T * ∑ i', ∑ j', mmW β (γ t) i' j' * γ' t i' j')) / T ^ 2) * softmax β (γ t i) j +
      (Si⁻¹ / T) * (β * (softmax β (γ t i) j * γ' t i j - softmax β (γ t i) j * ∑ j', softmax β (γ t i) j' * γ' t i j')) =
      β * ((Si⁻¹ / T * softmax β (γ t i) j) * (∑ i', ∑ j', mmW β (γ t) i' j' * γ' t i' j') +
        (Si⁻¹ / T * softmax β (γ t i) j) * γ' t i j -
        2 * (Si⁻¹ / T * softmax β (γ t i) j) * ∑ j', softmax β (γ t i) j' * γ' t i j')
    field_simp [hTne]
    ring
  exact hval ▸ hW

private lemma gordon_minmax_deriv_nonneg {ι : Type*} [Fintype ι] {M N : ℕ} {β : ℝ} (hβ : 0 < β)
    (A B c d : Fin (M + 1) → Fin (N + 1) → ι → ℝ)
    (w p : Fin (M + 1) → Fin (N + 1) → ℝ) (q : Fin (M + 1) → ℝ)
    (hqp : ∀ i j, w i j = q i * p i j)
    (hw1 : ∑ i', ∑ j', w i' j' = 1)
    (hp1 : ∀ i, ∑ j', p i j' = 1)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_le1 : ∀ i, q i ≤ 1)
    (hp_nn : ∀ i j, 0 ≤ p i j) (hw_nn : ∀ i j, 0 ≤ w i j)
    (hdc : ∀ i j i' j' k, d i j k * c i' j' k = (A i j k * A i' j' k - B i j k * B i' j' k) / 2)
    (hinc_ne : ∀ i j i' j', i ≠ i' →
      ∑ k, (A i j k - A i' j' k) ^ 2 ≤ ∑ k, (B i j k - B i' j' k) ^ 2)
    (hinc_eq : ∀ i j j',
      ∑ k, (B i j k - B i j' k) ^ 2 ≤ ∑ k, (A i j k - A i j' k) ^ 2) :
    0 ≤ ∑ i, ∑ j, ∑ k, d i j k *
      (β * (w i j * (∑ i', ∑ j', w i' j' * c i' j' k) + w i j * c i j k -
        2 * w i j * ∑ j', p i j' * c i j' k)) := by
  let Cdiff : Fin (M + 1) → Fin (N + 1) → Fin (M + 1) → Fin (N + 1) → ℝ :=
    fun i j i' j' => ∑ k, (A i j k * A i' j' k - B i j k * B i' j' k)
  let Ddiff : Fin (M + 1) → Fin (N + 1) → Fin (M + 1) → Fin (N + 1) → ℝ :=
    fun i j i' j' => (∑ k, (A i j k - A i' j' k) ^ 2) - (∑ k, (B i j k - B i' j' k) ^ 2)
  have hCD : ∀ i j i' j', Cdiff i j i' j' = (Cdiff i j i j + Cdiff i' j' i' j' - Ddiff i j i' j') / 2 := fun i j i' j' => by
    simp only [Cdiff, Ddiff, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hstep1 : ∑ i, ∑ j, ∑ k, d i j k *
      (β * (w i j * (∑ i', ∑ j', w i' j' * c i' j' k) + w i j * c i j k -
        2 * w i j * ∑ j', p i j' * c i j' k)) =
      (β / 2) * ((∑ i, ∑ j, ∑ i', ∑ j', w i j * w i' j' * Cdiff i j i' j') +
        (∑ i, ∑ j, w i j * Cdiff i j i j) -
        2 * ∑ i, ∑ j, ∑ j', q i * p i j * p i j' * Cdiff i j i j') := by
    have hinner : ∀ i j, ∑ k, d i j k *
        (β * (w i j * (∑ i', ∑ j', w i' j' * c i' j' k) + w i j * c i j k -
          2 * w i j * ∑ j', p i j' * c i j' k)) =
        (β / 2) * ((∑ i', ∑ j', w i j * w i' j' * Cdiff i j i' j') +
          w i j * Cdiff i j i j -
          2 * ∑ j', q i * p i j * p i j' * Cdiff i j i j') := by
      intro i j
      have h1 : ∀ k, d i j k *
          (β * (w i j * (∑ i', ∑ j', w i' j' * c i' j' k) + w i j * c i j k -
            2 * w i j * ∑ j', p i j' * c i j' k)) =
          β * ((∑ i', ∑ j', w i j * w i' j' * (d i j k * c i' j' k)) +
            w i j * (d i j k * c i j k) -
            2 * ∑ j', q i * p i j * p i j' * (d i j k * c i j' k)) := fun k => by
        have ha : d i j k * (w i j * ∑ i', ∑ j', w i' j' * c i' j' k) =
            ∑ i', ∑ j', w i j * w i' j' * (d i j k * c i' j' k) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring
        have hb : d i j k * (2 * w i j * ∑ j', p i j' * c i j' k) =
            2 * ∑ j', q i * p i j * p i j' * (d i j k * c i j' k) := by
          rw [hqp i j]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ => by ring
        calc d i j k * (β * (w i j * (∑ i', ∑ j', w i' j' * c i' j' k) + w i j * c i j k -
                2 * w i j * ∑ j', p i j' * c i j' k))
            = β * (d i j k * (w i j * (∑ i', ∑ j', w i' j' * c i' j' k)) +
                w i j * (d i j k * c i j k) -
                d i j k * (2 * w i j * ∑ j', p i j' * c i j' k)) := by ring
          _ = _ := by rw [ha, hb]
      simp_rw [h1, hdc, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA : ∑ k, ∑ i', ∑ j', w i j * w i' j' * ((A i j k * A i' j' k - B i j k * B i' j' k) / 2) =
          (∑ i', ∑ j', w i j * w i' j' * Cdiff i j i' j') / 2 := by
        rw [Finset.sum_comm]; simp_rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => by
          simp only [Cdiff, ← Finset.mul_sum, ← Finset.sum_div]; ring
      have hB : ∑ k, w i j * ((A i j k * A i j k - B i j k * B i j k) / 2) =
          w i j * Cdiff i j i j / 2 := by
        simp only [Cdiff, ← Finset.mul_sum, ← Finset.sum_div]; ring
      have hC : ∑ k, 2 * ∑ j', q i * p i j * p i j' * ((A i j k * A i j' k - B i j k * B i j' k) / 2) =
          2 * ((∑ j', q i * p i j * p i j' * Cdiff i j i j') / 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j' _ => by
          simp only [Cdiff, ← Finset.mul_sum, ← Finset.sum_div]; ring
      rw [hA, hB, hC]; ring
    simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hstep1]
  have hdiag_cancel :
      (∑ i, ∑ j, ∑ i', ∑ j', w i j * w i' j' * Cdiff i j i' j') +
        (∑ i, ∑ j, w i j * Cdiff i j i j) -
        2 * ∑ i, ∑ j, ∑ j', q i * p i j * p i j' * Cdiff i j i j' =
      -(1 / 2) * (∑ i, ∑ j, ∑ i', ∑ j', w i j * w i' j' * Ddiff i j i' j') +
        ∑ i, ∑ j, ∑ j', q i * p i j * p i j' * Ddiff i j i j' := by
    have hterm1 : ∑ i, ∑ j, ∑ i', ∑ j', w i j * w i' j' * Cdiff i j i' j' =
        (∑ i, ∑ j, w i j * Cdiff i j i j) -
          (1 / 2) * ∑ i, ∑ j, ∑ i', ∑ j', w i j * w i' j' * Ddiff i j i' j' := by
      have h1 : ∀ i j i' j', w i j * w i' j' * Cdiff i j i' j' =
          (1 / 2) * (w i j * w i' j' * Cdiff i j i j) +
          (1 / 2) * (w i j * w i' j' * Cdiff i' j' i' j') -
          (1 / 2) * (w i j * w i' j' * Ddiff i j i' j') := fun i j i' j' => by
        rw [hCD i j i' j']; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ha : ∑ i, ∑ j, ∑ i', ∑ j', w i j * w i' j' * Cdiff i j i j =
          ∑ i, ∑ j, w i j * Cdiff i j i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        calc ∑ i', ∑ j', w i j * w i' j' * Cdiff i j i j
            = (w i j * Cdiff i j i j) * ∑ i', ∑ j', w i' j' := by
              simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = w i j * Cdiff i j i j := by rw [hw1, mul_one]
      have hb : ∑ i, ∑ j, ∑ i', ∑ j', w i j * w i' j' * Cdiff i' j' i' j' =
          ∑ i', ∑ j', w i' j' * Cdiff i' j' i' j' := by
        have hswap : ∀ f : Fin (M + 1) → Fin (N + 1) → Fin (M + 1) → Fin (N + 1) → ℝ,
            ∑ i, ∑ j, ∑ i', ∑ j', f i j i' j' = ∑ i', ∑ j', ∑ i, ∑ j, f i j i' j' := fun f => by
          calc ∑ i, ∑ j, ∑ i', ∑ j', f i j i' j'
              = ∑ i, ∑ i', ∑ j, ∑ j', f i j i' j' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i', ∑ i, ∑ j, ∑ j', f i j i' j' := Finset.sum_comm
            _ = ∑ i', ∑ i, ∑ j', ∑ j, f i j i' j' := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i', ∑ j', ∑ i, ∑ j, f i j i' j' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
        calc ∑ i, ∑ j, w i j * w i' j' * Cdiff i' j' i' j'
            = (w i' j' * Cdiff i' j' i' j') * ∑ i, ∑ j, w i j := by
              simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = w i' j' * Cdiff i' j' i' j' := by rw [hw1, mul_one]
      rw [ha, hb]; ring
    have hterm3 : ∑ i, ∑ j, ∑ j', q i * p i j * p i j' * Cdiff i j i j' =
        (∑ i, ∑ j, w i j * Cdiff i j i j) -
          (1 / 2) * ∑ i, ∑ j, ∑ j', q i * p i j * p i j' * Ddiff i j i j' := by
      have h1 : ∀ i j j', q i * p i j * p i j' * Cdiff i j i j' =
          (1 / 2) * (q i * p i j * p i j' * Cdiff i j i j) +
          (1 / 2) * (q i * p i j * p i j' * Cdiff i j' i j') -
          (1 / 2) * (q i * p i j * p i j' * Ddiff i j i j') := fun i j j' => by
        rw [hCD i j i j']; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have ha : ∑ i, ∑ j, ∑ j', q i * p i j * p i j' * Cdiff i j i j =
          ∑ i, ∑ j, w i j * Cdiff i j i j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        calc ∑ j', q i * p i j * p i j' * Cdiff i j i j
            = (w i j * Cdiff i j i j) * ∑ j', p i j' := by
              rw [hqp i j, Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by ring
          _ = w i j * Cdiff i j i j := by rw [hp1 i, mul_one]
      have hb : ∑ i, ∑ j, ∑ j', q i * p i j * p i j' * Cdiff i j' i j' =
          ∑ i, ∑ j', w i j' * Cdiff i j' i j' := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        calc ∑ j, q i * p i j * p i j' * Cdiff i j' i j'
            = (w i j' * Cdiff i j' i j') * ∑ j, p i j := by
              rw [hqp i j', Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = w i j' * Cdiff i j' i j' := by rw [hp1 i, mul_one]
      rw [ha, hb]; ring
    rw [hterm1, hterm3]; ring
  rw [hdiag_cancel]
  refine mul_nonneg (by positivity) ?_
  have hsplit_eq : -(1 / 2) * (∑ i, ∑ j, ∑ i', ∑ j', w i j * w i' j' * Ddiff i j i' j') +
      ∑ i, ∑ j, ∑ j', q i * p i j * p i j' * Ddiff i j i j' =
      ∑ i, ∑ i', if i = i' then
        (q i * (1 - q i / 2)) * ∑ j, ∑ j', p i j * p i j' * Ddiff i j i j'
      else
        -(1 / 2) * ∑ j, ∑ j', w i j * w i' j' * Ddiff i j i' j' := by
    have h1 : -(1 / 2) * (∑ i, ∑ j, ∑ i', ∑ j', w i j * w i' j' * Ddiff i j i' j') =
        ∑ i, ∑ i', -(1 / 2) * ∑ j, ∑ j', w i j * w i' j' * Ddiff i j i' j' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
    have h2 : ∑ i, ∑ j, ∑ j', q i * p i j * p i j' * Ddiff i j i j' =
        ∑ i, ∑ i', if i = i' then q i * ∑ j, ∑ j', p i j * p i j' * Ddiff i j i j' else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq Finset.univ i]; simp only [Finset.mem_univ, if_true]
      simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases hii' : i = i'
    · subst hii'; simp only [if_true]
      have hww : ∑ j, ∑ j', w i j * w i j' * Ddiff i j i j' =
          q i ^ 2 * ∑ j, ∑ j', p i j * p i j' * Ddiff i j i j' := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by
          rw [hqp i j, hqp i j']; ring
      rw [hww]; ring
    · simp [hii']
  rw [hsplit_eq]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ => ?_
  by_cases hii' : i = i'
  · subst hii'; simp only [if_true]
    refine mul_nonneg (mul_nonneg (hq_nn i) (by linarith [hq_le1 i])) ?_
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ => ?_
    exact mul_nonneg (mul_nonneg (hp_nn i j) (hp_nn i j')) (by linarith [hinc_eq i j j'])
  · simp only [hii', if_false]
    have hneg : ∑ j, ∑ j', w i j * w i' j' * Ddiff i j i' j' ≤ 0 :=
      Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun j' _ =>
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw_nn i j) (hw_nn i' j'))
          (by linarith [hinc_ne i j i' j' hii'])
    linarith

set_option maxHeartbeats 800000 in
private lemma gordon_minmax_finite {ι : Type*} [Fintype ι] [DecidableEq ι] {M N : ℕ}
    (A B : Fin (M + 1) → Fin (N + 1) → ι → ℝ)
    (hdisj : ∀ i j i' j' k, A i j k * B i' j' k = 0)
    (hinc_ne : ∀ i j i' j', i ≠ i' →
      ∑ k, (A i j k - A i' j' k) ^ 2 ≤ ∑ k, (B i j k - B i' j' k) ^ 2)
    (hinc_eq : ∀ i j j',
      ∑ k, (B i j k - B i j' k) ^ 2 ≤ ∑ k, (A i j k - A i j' k) ^ 2) :
    ∫ x, (Finset.univ.inf' Finset.univ_nonempty fun i =>
        Finset.univ.sup' Finset.univ_nonempty fun j => ∑ k, B i j k * x k) ∂(stdGaussPi ι) ≤
      ∫ x, (Finset.univ.inf' Finset.univ_nonempty fun i =>
        Finset.univ.sup' Finset.univ_nonempty fun j => ∑ k, A i j k * x k) ∂(stdGaussPi ι) := by
  letI : IsProbabilityMeasure (stdGaussPi ι) := isProbabilityMeasure_stdGaussPi ι
  let X : Fin (M + 1) → Fin (N + 1) → (ι → ℝ) → ℝ := fun i j x => ∑ k, A i j k * x k
  let Y : Fin (M + 1) → Fin (N + 1) → (ι → ℝ) → ℝ := fun i j x => ∑ k, B i j k * x k
  let Z : ℝ → Fin (M + 1) → Fin (N + 1) → (ι → ℝ) → ℝ := fun t i j x => √t * X i j x + √(1 - t) * Y i j x
  set CA : ℝ := ∑ i, ∑ j, ∑ k, |A i j k|
  set CB : ℝ := ∑ i, ∑ j, ∑ k, |B i j k|
  have hCA0 : 0 ≤ CA := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCB0 : 0 ≤ CB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCA : ∀ i j k, |A i j k| ≤ CA := fun i j k => by
    have h1 : |A i j k| ≤ ∑ k', |A i j k'| :=
      Finset.single_le_sum (f := fun k' => |A i j k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ k', |A i j k'| ≤ ∑ j', ∑ k', |A i j' k'| :=
      Finset.single_le_sum (f := fun j' => ∑ k', |A i j' k'|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j', ∑ k', |A i j' k'| ≤ CA :=
      Finset.single_le_sum (f := fun i' => ∑ j', ∑ k', |A i' j' k'|) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hCB : ∀ i j k, |B i j k| ≤ CB := fun i j k => by
    have h1 : |B i j k| ≤ ∑ k', |B i j k'| :=
      Finset.single_le_sum (f := fun k' => |B i j k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ k', |B i j k'| ≤ ∑ j', ∑ k', |B i j' k'| :=
      Finset.single_le_sum (f := fun j' => ∑ k', |B i j' k'|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j', ∑ k', |B i j' k'| ≤ CB :=
      Finset.single_le_sum (f := fun i' => ∑ j', ∑ k', |B i' j' k'|) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hX_le : ∀ i j x, |X i j x| ≤ CA * ∑ k, |x k| := fun i j x => by
    calc |∑ k, A i j k * x k| ≤ ∑ k, |A i j k * x k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |A i j k| * |x k| := by simp_rw [abs_mul]
      _ ≤ ∑ k, CA * |x k| := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hCA i j k) (abs_nonneg _)
      _ = CA * ∑ k, |x k| := (Finset.mul_sum _ _ _).symm
  have hY_le : ∀ i j x, |Y i j x| ≤ CB * ∑ k, |x k| := fun i j x => by
    calc |∑ k, B i j k * x k| ≤ ∑ k, |B i j k * x k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |B i j k| * |x k| := by simp_rw [abs_mul]
      _ ≤ ∑ k, CB * |x k| := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hCB i j k) (abs_nonneg _)
      _ = CB * ∑ k, |x k| := (Finset.mul_sum _ _ _).symm
  have hsum_abs_int : Integrable (fun x : ι → ℝ => ∑ k, |x k|) (stdGaussPi ι) :=
    integrable_finset_sum Finset.univ fun k _ => (integrable_coord_stdGaussPi k).norm
  have hmm_bd : ∀ (f : Fin (M + 1) → Fin (N + 1) → ℝ) (K : ℝ), (∀ i j, |f i j| ≤ K) →
      |Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty (f i)| ≤ K := by
    intro f K hK
    rw [abs_le]
    constructor
    · refine Finset.le_inf' _ _ fun i _ => ?_
      have h0 := Finset.le_sup' (f i) (Finset.mem_univ (0 : Fin (N + 1)))
      linarith [(abs_le.mp (hK i 0)).1]
    · have h0 := Finset.inf'_le (fun i => Finset.univ.sup' Finset.univ_nonempty (f i)) (Finset.mem_univ (0 : Fin (M + 1)))
      have hsup : Finset.univ.sup' Finset.univ_nonempty (f 0) ≤ K :=
        Finset.sup'_le _ _ fun j _ => (abs_le.mp (hK 0 j)).2
      linarith
  have hmmX_int : Integrable (fun x : ι → ℝ =>
      Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty fun j => X i j x)
      (stdGaussPi ι) := by
    have hc : Continuous (fun x : ι → ℝ =>
        Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty fun j => X i j x) :=
      Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ =>
        Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ =>
          continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)
    refine (hsum_abs_int.const_mul CA).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hmm_bd (fun i j => X i j x) _ fun i j => hX_le i j x
  have hmmY_int : Integrable (fun x : ι → ℝ =>
      Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty fun j => Y i j x)
      (stdGaussPi ι) := by
    have hc : Continuous (fun x : ι → ℝ =>
        Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty fun j => Y i j x) :=
      Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ =>
        Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ =>
          continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)
    refine (hsum_abs_int.const_mul CB).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hmm_bd (fun i j => Y i j x) _ fun i j => hY_le i j x
  suffices hβ_bound : ∀ β : ℝ, 0 < β →
      ∫ x, minmaxSmooth β (fun i j => Y i j x) ∂(stdGaussPi ι) ≤
        ∫ x, minmaxSmooth β (fun i j => X i j x) ∂(stdGaussPi ι) by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set LM := Real.log (M + 1 : ℝ)
    set LN := Real.log (N + 1 : ℝ)
    have hLM : 0 ≤ LM := Real.log_nonneg (by norm_cast; omega)
    have hLN : 0 ≤ LN := Real.log_nonneg (by norm_cast; omega)
    set β := (LM + LN + 1) / ε
    have hβ : 0 < β := by positivity
    have hsmX_int : Integrable (fun x => minmaxSmooth β (fun i j => X i j x)) (stdGaussPi ι) := by
      have hc : Continuous (fun x => minmaxSmooth β (fun i j => X i j x)) := by
        unfold minmaxSmooth
        refine continuous_const.mul (Continuous.log ?_ fun x => (sum_inv_sum_exp_pos β _).ne')
        refine continuous_finset_sum Finset.univ fun i _ => Continuous.inv₀ ?_ fun x => (sum_exp_pos β _).ne'
        exact continuous_finset_sum Finset.univ fun j _ =>
          Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)))
      refine ((hsum_abs_int.const_mul CA).add (integrable_const (β⁻¹ * (LM + LN)))).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
      have hlo := minmax_sub_le_minmaxSmooth hβ (fun i j => X i j x)
      have hhi := minmaxSmooth_le_minmax_add hβ (fun i j => X i j x)
      have hmb := abs_le.mp (hmm_bd (fun i j => X i j x) _ fun i j => hX_le i j x)
      have h1 : 0 ≤ β⁻¹ * LM := by positivity
      have h2 : 0 ≤ β⁻¹ * LN := by positivity
      constructor <;> nlinarith
    have hsmY_int : Integrable (fun x => minmaxSmooth β (fun i j => Y i j x)) (stdGaussPi ι) := by
      have hc : Continuous (fun x => minmaxSmooth β (fun i j => Y i j x)) := by
        unfold minmaxSmooth
        refine continuous_const.mul (Continuous.log ?_ fun x => (sum_inv_sum_exp_pos β _).ne')
        refine continuous_finset_sum Finset.univ fun i _ => Continuous.inv₀ ?_ fun x => (sum_exp_pos β _).ne'
        exact continuous_finset_sum Finset.univ fun j _ =>
          Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)))
      refine ((hsum_abs_int.const_mul CB).add (integrable_const (β⁻¹ * (LM + LN)))).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
      have hlo := minmax_sub_le_minmaxSmooth hβ (fun i j => Y i j x)
      have hhi := minmaxSmooth_le_minmax_add hβ (fun i j => Y i j x)
      have hmb := abs_le.mp (hmm_bd (fun i j => Y i j x) _ fun i j => hY_le i j x)
      have h1 : 0 ≤ β⁻¹ * LM := by positivity
      have h2 : 0 ≤ β⁻¹ * LN := by positivity
      constructor <;> nlinarith
    have h1 : (∫ x, (Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty fun j => Y i j x) ∂(stdGaussPi ι)) -
        β⁻¹ * LM ≤ ∫ x, minmaxSmooth β (fun i j => Y i j x) ∂(stdGaussPi ι) := by
      have hint_sub : Integrable (fun x => (Finset.univ.inf' Finset.univ_nonempty fun i =>
          Finset.univ.sup' Finset.univ_nonempty fun j => Y i j x) - β⁻¹ * LM) (stdGaussPi ι) :=
        hmmY_int.sub (integrable_const (β⁻¹ * LM))
      have hm := integral_mono hint_sub hsmY_int fun x =>
        minmax_sub_le_minmaxSmooth hβ (fun i j => Y i j x)
      rwa [integral_sub hmmY_int (integrable_const _), integral_const, probReal_univ, one_smul] at hm
    have h2 : ∫ x, minmaxSmooth β (fun i j => X i j x) ∂(stdGaussPi ι) ≤
        (∫ x, (Finset.univ.inf' Finset.univ_nonempty fun i => Finset.univ.sup' Finset.univ_nonempty fun j => X i j x) ∂(stdGaussPi ι)) +
          β⁻¹ * LN := by
      have hint_add : Integrable (fun x => (Finset.univ.inf' Finset.univ_nonempty fun i =>
          Finset.univ.sup' Finset.univ_nonempty fun j => X i j x) + β⁻¹ * LN) (stdGaussPi ι) :=
        hmmX_int.add (integrable_const (β⁻¹ * LN))
      have hm := integral_mono hsmX_int hint_add fun x =>
        minmaxSmooth_le_minmax_add hβ (fun i j => X i j x)
      rwa [integral_add hmmX_int (integrable_const _), integral_const, probReal_univ, one_smul] at hm
    have h3 : β⁻¹ * (LM + LN) ≤ ε := by
      rw [show β⁻¹ * (LM + LN) = (LM + LN) * ε / (LM + LN + 1) by simp only [β]; field_simp]
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h4 := hβ_bound β hβ
    nlinarith
  intro β hβ
  set LM := Real.log (M + 1 : ℝ)
  set LN := Real.log (N + 1 : ℝ)
  have hLM : 0 ≤ LM := Real.log_nonneg (by norm_cast; omega)
  have hLN : 0 ≤ LN := Real.log_nonneg (by norm_cast; omega)
  let F : ℝ → (ι → ℝ) → ℝ := fun t x => minmaxSmooth β (fun i j => Z t i j x)
  let ψ : ℝ → ℝ := fun t => ∫ x, F t x ∂(stdGaussPi ι)
  have hψ1 : ψ 1 = ∫ x, minmaxSmooth β (fun i j => X i j x) ∂(stdGaussPi ι) := by simp [ψ, F, Z]
  have hψ0 : ψ 0 = ∫ x, minmaxSmooth β (fun i j => Y i j x) ∂(stdGaussPi ι) := by simp [ψ, F, Z]
  rw [← hψ1, ← hψ0]
  have hF_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖F t x‖ ≤ (CA + CB) * ∑ k, |x k| + β⁻¹ * (LM + LN) := by
    intro t ht x
    have hst : √t ≤ 1 := Real.sqrt_le_one.mpr ht.2
    have hst' : √(1 - t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.1])
    have hZ_le : ∀ i j, |Z t i j x| ≤ (CA + CB) * ∑ k, |x k| := fun i j => by
      calc |√t * X i j x + √(1 - t) * Y i j x|
          ≤ |√t * X i j x| + |√(1 - t) * Y i j x| := abs_add_le _ _
        _ = √t * |X i j x| + √(1 - t) * |Y i j x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ 1 * (CA * ∑ k, |x k|) + 1 * (CB * ∑ k, |x k|) := by
            gcongr; exact hX_le i j x; exact hY_le i j x
        _ = (CA + CB) * ∑ k, |x k| := by ring
    rw [Real.norm_eq_abs, abs_le]
    have hlo := minmax_sub_le_minmaxSmooth hβ (fun i j => Z t i j x)
    have hhi := minmaxSmooth_le_minmax_add hβ (fun i j => Z t i j x)
    have hmb := abs_le.mp (hmm_bd (fun i j => Z t i j x) _ hZ_le)
    have h1 : 0 ≤ β⁻¹ * LM := by positivity
    have h2 : 0 ≤ β⁻¹ * LN := by positivity
    constructor <;> nlinarith
  have hF_cont : ∀ t, Continuous (F t) := fun t => by
    unfold F minmaxSmooth
    refine continuous_const.mul (Continuous.log ?_ fun x => (sum_inv_sum_exp_pos β _).ne')
    refine continuous_finset_sum Finset.univ fun i _ => Continuous.inv₀ ?_ fun x => (sum_exp_pos β _).ne'
    exact continuous_finset_sum Finset.univ fun j _ =>
      Real.continuous_exp.comp (continuous_const.mul
        ((continuous_const.mul (continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k))).add
         (continuous_const.mul (continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)))))
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) := by
    refine continuousOn_of_dominated
      (bound := fun x => (CA + CB) * ∑ k, |x k| + β⁻¹ * (LM + LN))
      (fun t _ => (hF_cont t).aestronglyMeasurable)
      (fun t ht => ae_of_all _ fun x => hF_bound t ht x)
      ((hsum_abs_int.const_mul (CA + CB)).add (integrable_const _))
      (ae_of_all _ fun x => ?_)
    have hc : Continuous (fun t => F t x) := by
      unfold F minmaxSmooth
      refine continuous_const.mul (Continuous.log ?_ fun t => (sum_inv_sum_exp_pos β _).ne')
      refine continuous_finset_sum Finset.univ fun i _ => Continuous.inv₀ ?_ fun t => (sum_exp_pos β _).ne'
      exact continuous_finset_sum Finset.univ fun j _ =>
        Real.continuous_exp.comp (continuous_const.mul
          (((Real.continuous_sqrt).mul continuous_const).add
           ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul continuous_const)))
    exact hc.continuousOn
  have hψ_deriv_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ D : ℝ, HasDerivAt ψ D t ∧ 0 ≤ D := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    let F' : ℝ → (ι → ℝ) → ℝ := fun s x =>
      ∑ i, ∑ j, mmW β (fun i' j' => Z s i' j' x) i j * ((2 * √s)⁻¹ * X i j x - (2 * √(1 - s))⁻¹ * Y i j x)
    set δ := min (t / 2) ((1 - t) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    set s_nbhd := Set.Ioo (t - δ) (t + δ)
    have hs_mem : s_nbhd ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    have hs_sub : ∀ s ∈ s_nbhd, t / 2 < s ∧ (1 - t) / 2 < 1 - s := fun s hs => by
      have h1 : δ ≤ t / 2 := min_le_left _ _
      have h2 : δ ≤ (1 - t) / 2 := min_le_right _ _
      constructor <;> linarith [hs.1, hs.2]
    set M_s := (2 * √(t / 2))⁻¹ * CA + (2 * √((1 - t) / 2))⁻¹ * CB
    have hF'_diff : ∀ x, ∀ s ∈ s_nbhd, HasDerivAt (fun u => F u x) (F' s x) s := by
      intro x s hs
      have hs0 : 0 < s := by linarith [(hs_sub s hs).1]
      have hs1 : 0 < 1 - s := by linarith [(hs_sub s hs).2]
      refine hasDerivAt_minmaxSmooth_comp hβ (γ := fun u i j => Z u i j x)
        (γ' := fun u i j => (2 * √u)⁻¹ * X i j x - (2 * √(1 - u))⁻¹ * Y i j x) fun i j => ?_
      have hd1 : HasDerivAt (fun u => √u * X i j x) ((2 * √s)⁻¹ * X i j x) s := by
        simpa [one_div] using (Real.hasDerivAt_sqrt hs0.ne').mul_const (X i j x)
      have hd2 : HasDerivAt (fun u => √(1 - u) * Y i j x) (-((2 * √(1 - s))⁻¹ * Y i j x)) s := by
        have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
          have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s); rw [zero_sub] at h; exact h
        have hsq := ((Real.hasDerivAt_sqrt hs1.ne').comp s hsub).mul_const (Y i j x)
        have hval : 1 / (2 * √(1 - s)) * -1 * Y i j x = -((2 * √(1 - s))⁻¹ * Y i j x) := by ring
        exact hval ▸ hsq
      have hval : (2 * √s)⁻¹ * X i j x + -((2 * √(1 - s))⁻¹ * Y i j x) =
          (2 * √s)⁻¹ * X i j x - (2 * √(1 - s))⁻¹ * Y i j x := by ring
      exact hval ▸ hd1.add hd2
    have hF'_bound : ∀ x, ∀ s ∈ s_nbhd, ‖F' s x‖ ≤ M_s * ∑ k, |x k| := by
      intro x s hs
      have ⟨hs_lo, hs_hi⟩ := hs_sub s hs
      have hinv1 : (2 * √s)⁻¹ ≤ (2 * √(t / 2))⁻¹ := by gcongr
      have hinv2 : (2 * √(1 - s))⁻¹ ≤ (2 * √((1 - t) / 2))⁻¹ := by gcongr
      have hnn1 : 0 ≤ (2 * √s)⁻¹ := by positivity
      have hnn2 : 0 ≤ (2 * √(1 - s))⁻¹ := by positivity
      rw [Real.norm_eq_abs]
      calc |∑ i, ∑ j, mmW β (fun i' j' => Z s i' j' x) i j * ((2 * √s)⁻¹ * X i j x - (2 * √(1 - s))⁻¹ * Y i j x)|
          ≤ ∑ i, ∑ j, |mmW β (fun i' j' => Z s i' j' x) i j * ((2 * √s)⁻¹ * X i j x - (2 * √(1 - s))⁻¹ * Y i j x)| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, mmW β (fun i' j' => Z s i' j' x) i j * (M_s * ∑ k, |x k|) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (mmW_nonneg β _ i j)]
            refine mul_le_mul_of_nonneg_left ?_ (mmW_nonneg β _ i j)
            calc |(2 * √s)⁻¹ * X i j x - (2 * √(1 - s))⁻¹ * Y i j x|
                ≤ |(2 * √s)⁻¹ * X i j x| + |(2 * √(1 - s))⁻¹ * Y i j x| := abs_sub _ _
              _ = (2 * √s)⁻¹ * |X i j x| + (2 * √(1 - s))⁻¹ * |Y i j x| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
              _ ≤ (2 * √(t / 2))⁻¹ * (CA * ∑ k, |x k|) + (2 * √((1 - t) / 2))⁻¹ * (CB * ∑ k, |x k|) := by
                  gcongr; exact hX_le i j x; exact hY_le i j x
              _ = M_s * ∑ k, |x k| := by ring
        _ = (∑ i, ∑ j, mmW β (fun i' j' => Z s i' j' x) i j) * (M_s * ∑ k, |x k|) := by
            simp_rw [← Finset.sum_mul]
        _ = M_s * ∑ k, |x k| := by rw [sum_mmW_eq_one, one_mul]
    have hw_cont : ∀ i j, Continuous (fun x => mmW β (fun i' j' => Z t i' j' x) i j) := fun i j => by
      have hexp_c : ∀ i' j', Continuous (fun x => Real.exp (β * Z t i' j' x)) := fun i' j' =>
        Real.continuous_exp.comp (continuous_const.mul
          ((continuous_const.mul (continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k))).add
           (continuous_const.mul (continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)))))
      have hS_c : ∀ i', Continuous (fun x => ∑ j', Real.exp (β * Z t i' j' x)) := fun i' =>
        continuous_finset_sum Finset.univ fun j' _ => hexp_c i' j'
      unfold mmW mmQ softmax
      refine Continuous.mul (Continuous.div ((hS_c i).inv₀ fun x => (sum_exp_pos β _).ne')
        (continuous_finset_sum Finset.univ fun i' _ => (hS_c i').inv₀ fun x => (sum_exp_pos β _).ne')
        fun x => (sum_inv_sum_exp_pos β _).ne')
        (Continuous.div (hexp_c i j) (hS_c i) fun x => (sum_exp_pos β _).ne')
    have hp_cont : ∀ i j, Continuous (fun x => softmax β (fun j' => Z t i j' x) j) := fun i j => by
      have hexp_c : ∀ j', Continuous (fun x => Real.exp (β * Z t i j' x)) := fun j' =>
        Real.continuous_exp.comp (continuous_const.mul
          ((continuous_const.mul (continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k))).add
           (continuous_const.mul (continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)))))
      unfold softmax
      exact (hexp_c j).div (continuous_finset_sum Finset.univ fun j' _ => hexp_c j') fun x => (sum_exp_pos β _).ne'
    have hF'_cont : Continuous (F' t) :=
      continuous_finset_sum Finset.univ fun i _ => continuous_finset_sum Finset.univ fun j _ =>
        (hw_cont i j).mul
          ((continuous_const.mul (continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k))).sub
           (continuous_const.mul (continuous_finset_sum Finset.univ fun k _ => continuous_const.mul (continuous_apply k))))
    have hF_t_int : Integrable (F t) (stdGaussPi ι) :=
      ((hsum_abs_int.const_mul (CA + CB)).add (integrable_const _)).mono'
        (hF_cont t).aestronglyMeasurable (ae_of_all _ fun x => hF_bound t ⟨ht0.le, ht.2.le⟩ x)
    have hderiv_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs_mem (Eventually.of_forall fun s => (hF_cont s).aestronglyMeasurable)
      hF_t_int hF'_cont.aestronglyMeasurable
      (ae_of_all _ hF'_bound) (hsum_abs_int.const_mul M_s)
      (ae_of_all _ hF'_diff)
    refine ⟨∫ x, F' t x ∂(stdGaussPi ι), hderiv_res.2, ?_⟩
    let w : (ι → ℝ) → Fin (M + 1) → Fin (N + 1) → ℝ := fun x i j => mmW β (fun i' j' => Z t i' j' x) i j
    let q : (ι → ℝ) → Fin (M + 1) → ℝ := fun x i => mmQ β (fun i' j' => Z t i' j' x) i
    let p : (ι → ℝ) → Fin (M + 1) → Fin (N + 1) → ℝ := fun x i j => softmax β (fun j' => Z t i j' x) j
    let c : Fin (M + 1) → Fin (N + 1) → ι → ℝ := fun i j k => √t * A i j k + √(1 - t) * B i j k
    let d : Fin (M + 1) → Fin (N + 1) → ι → ℝ := fun i j k => (2 * √t)⁻¹ * A i j k - (2 * √(1 - t))⁻¹ * B i j k
    have hc_le : ∀ i j k, |c i j k| ≤ CA + CB := fun i j k => by
      have hst : √t ≤ 1 := Real.sqrt_le_one.mpr ht.2.le
      have hst' : √(1 - t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.1])
      calc |√t * A i j k + √(1 - t) * B i j k|
          ≤ |√t * A i j k| + |√(1 - t) * B i j k| := abs_add_le _ _
        _ = √t * |A i j k| + √(1 - t) * |B i j k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ 1 * CA + 1 * CB := by gcongr; exact hCA i j k; exact hCB i j k
        _ = CA + CB := by ring
    let dw : (ι → ℝ) → Fin (M + 1) → Fin (N + 1) → ι → ℝ := fun x i j k =>
      β * (w x i j * (∑ i', ∑ j', w x i' j' * c i' j' k) + w x i j * c i j k -
        2 * w x i j * ∑ j', p x i j' * c i j' k)
    have hdw_bd : ∀ i j k x, |dw x i j k| ≤ 4 * β * (CA + CB) := fun i j k x => by
      have h1 : |∑ i', ∑ j', w x i' j' * c i' j' k| ≤ CA + CB := by
        calc |∑ i', ∑ j', w x i' j' * c i' j' k|
            ≤ ∑ i', ∑ j', |w x i' j' * c i' j' k| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i', ∑ j', w x i' j' * (CA + CB) := Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => by
              rw [abs_mul, abs_of_nonneg (mmW_nonneg β _ i' j')]
              exact mul_le_mul_of_nonneg_left (hc_le i' j' k) (mmW_nonneg β _ i' j')
          _ = (∑ i', ∑ j', w x i' j') * (CA + CB) := by simp_rw [← Finset.sum_mul]
          _ = CA + CB := by rw [sum_mmW_eq_one, one_mul]
      have h2 : |∑ j', p x i j' * c i j' k| ≤ CA + CB := by
        calc |∑ j', p x i j' * c i j' k|
            ≤ ∑ j', |p x i j' * c i j' k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j', p x i j' * (CA + CB) := Finset.sum_le_sum fun j' _ => by
              rw [abs_mul, abs_of_nonneg (softmax_nonneg β _ j')]
              exact mul_le_mul_of_nonneg_left (hc_le i j' k) (softmax_nonneg β _ j')
          _ = CA + CB := by rw [← Finset.sum_mul, sum_softmax_eq_one, one_mul]
      have hw0 : 0 ≤ w x i j := mmW_nonneg β _ i j
      have hw1 : w x i j ≤ 1 := mmW_le_one β _ i j
      simp only [dw, abs_mul, abs_of_pos hβ]
      have hinner : |w x i j * (∑ i', ∑ j', w x i' j' * c i' j' k) + w x i j * c i j k -
          2 * w x i j * ∑ j', p x i j' * c i j' k| ≤ 4 * (CA + CB) := by
        calc |w x i j * (∑ i', ∑ j', w x i' j' * c i' j' k) + w x i j * c i j k -
              2 * w x i j * ∑ j', p x i j' * c i j' k|
            ≤ |w x i j * (∑ i', ∑ j', w x i' j' * c i' j' k)| + |w x i j * c i j k| +
              |2 * w x i j * ∑ j', p x i j' * c i j' k| :=
              le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
          _ = w x i j * |∑ i', ∑ j', w x i' j' * c i' j' k| + w x i j * |c i j k| +
              2 * w x i j * |∑ j', p x i j' * c i j' k| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
          _ ≤ 1 * (CA + CB) + 1 * (CA + CB) + 2 * 1 * (CA + CB) :=
              add_le_add (add_le_add (mul_le_mul hw1 h1 (abs_nonneg _) zero_le_one)
                (mul_le_mul hw1 (hc_le i j k) (abs_nonneg _) zero_le_one))
                (mul_le_mul (by linarith) h2 (abs_nonneg _) (by norm_num))
          _ = 4 * (CA + CB) := by ring
      nlinarith
    have hdw_cont : ∀ i j k, Continuous (fun x => dw x i j k) := fun i j k =>
      continuous_const.mul ((((hw_cont i j).mul
        (continuous_finset_sum Finset.univ fun i' _ => continuous_finset_sum Finset.univ fun j' _ =>
          (hw_cont i' j').mul continuous_const)).add ((hw_cont i j).mul continuous_const)).sub
        ((continuous_const.mul (hw_cont i j)).mul
          (continuous_finset_sum Finset.univ fun j' _ => (hp_cont i j').mul continuous_const)))
    have hstein : ∀ i j k, ∫ x, x k * w x i j ∂(stdGaussPi ι) = ∫ x, dw x i j k ∂(stdGaussPi ι) := by
      intro i j k
      refine gaussian_stein_pi k (B := 1) (M := 4 * β * (CA + CB)) (hw_cont i j) (hdw_cont i j k)
        (fun x => by rw [abs_of_nonneg (mmW_nonneg β _ i j)]; exact mmW_le_one β _ i j)
        (hdw_bd i j k) fun x => ?_
      have hZ_d : ∀ i' j', HasDerivAt (fun s => Z t i' j' (Function.update x k s)) (c i' j' k) (x k) := by
        intro i' j'
        have hlin : ∀ f : ι → ℝ, HasDerivAt (fun s => ∑ l, f l * Function.update x k s l) (f k) (x k) := fun f => by
          have heq : (fun s => ∑ l, f l * Function.update x k s l) =
              fun s => f k * s + ∑ l ∈ Finset.univ.erase k, f l * x l := by
            ext s; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; congr 1
            · simp
            · exact Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
          rw [heq]
          have h1 : HasDerivAt (fun s => f k * s) (f k) (x k) := by
            have := (hasDerivAt_id (x k)).const_mul (f k)
            rwa [mul_one] at this
          exact h1.add_const _
        exact ((hlin (A i' j')).const_mul (√t)).add ((hlin (B i' j')).const_mul (√(1 - t)))
      have h := hasDerivAt_mmW_comp (β := β) (γ := fun s i' j' => Z t i' j' (Function.update x k s))
        (γ' := fun _ i' j' => c i' j' k) (t := x k) i j hZ_d
      simpa [w, dw, p, Function.update_eq_self] using h
    have hF'_eq : ∀ x, F' t x = ∑ i, ∑ j, ∑ k, d i j k * (x k * w x i j) := fun x => by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change w x i j * ((2 * √t)⁻¹ * ∑ k, A i j k * x k - (2 * √(1 - t))⁻¹ * ∑ k, B i j k * x k) =
        ∑ k, ((2 * √t)⁻¹ * A i j k - (2 * √(1 - t))⁻¹ * B i j k) * (x k * w x i j)
      rw [Finset.mul_sum, Finset.mul_sum, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hterm_int : ∀ i j k, Integrable (fun x => d i j k * (x k * w x i j)) (stdGaussPi ι) := fun i j k => by
      have h1 : Integrable (fun x : ι → ℝ => x k * w x i j) (stdGaussPi ι) :=
        (integrable_coord_stdGaussPi k).norm.mono' ((continuous_apply k).mul (hw_cont i j)).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mmW_nonneg β _ i j)]
            exact mul_le_of_le_one_right (abs_nonneg _) (mmW_le_one β _ i j))
      exact h1.const_mul (d i j k)
    have hterm_rhs : ∀ i j k, Integrable (fun x => d i j k * dw x i j k) (stdGaussPi ι) := fun i j k =>
      (integrable_const (|d i j k| * (4 * β * (CA + CB)))).mono'
        (continuous_const.mul (hdw_cont i j k)).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hdw_bd i j k x) (abs_nonneg _))
    have hint_eq : ∫ x, F' t x ∂(stdGaussPi ι) = ∫ x, ∑ i, ∑ j, ∑ k, d i j k * dw x i j k ∂(stdGaussPi ι) := by
      simp_rw [hF'_eq]
      rw [integral_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ => integrable_finset_sum Finset.univ fun k _ => hterm_int i j k]
      rw [integral_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ => integrable_finset_sum Finset.univ fun k _ => hterm_rhs i j k]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum Finset.univ fun j _ => integrable_finset_sum Finset.univ fun k _ => hterm_int i j k]
      rw [integral_finset_sum Finset.univ fun j _ => integrable_finset_sum Finset.univ fun k _ => hterm_rhs i j k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum Finset.univ fun k _ => hterm_int i j k]
      rw [integral_finset_sum Finset.univ fun k _ => hterm_rhs i j k]
      refine Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, integral_const_mul, hstein i j k]
    rw [hint_eq]
    refine integral_nonneg fun x => ?_
    have hdc : ∀ i j i' j' k, d i j k * c i' j' k = (A i j k * A i' j' k - B i j k * B i' j' k) / 2 := fun i j i' j' k => by
      have hsqt : (2 * √t)⁻¹ * √t = 1 / 2 := by have := (Real.sqrt_pos.mpr ht0).ne'; field_simp [this]
      have hsq1t : (2 * √(1 - t))⁻¹ * √(1 - t) = 1 / 2 := by have := (Real.sqrt_pos.mpr ht1).ne'; field_simp [this]
      have h1 : A i j k * B i' j' k = 0 := hdisj i j i' j' k
      have h2 : B i j k * A i' j' k = 0 := by rw [mul_comm]; exact hdisj i' j' i j k
      simp only [d, c]
      calc ((2 * √t)⁻¹ * A i j k - (2 * √(1 - t))⁻¹ * B i j k) * (√t * A i' j' k + √(1 - t) * B i' j' k)
          = ((2 * √t)⁻¹ * √t) * (A i j k * A i' j' k) + (2 * √t)⁻¹ * √(1 - t) * (A i j k * B i' j' k) -
            (2 * √(1 - t))⁻¹ * √t * (B i j k * A i' j' k) - ((2 * √(1 - t))⁻¹ * √(1 - t)) * (B i j k * B i' j' k) := by ring
        _ = (A i j k * A i' j' k - B i j k * B i' j' k) / 2 := by rw [hsqt, hsq1t, h1, h2]; ring
    exact gordon_minmax_deriv_nonneg hβ A B c d (w x) (p x) (q x)
      (fun _ _ => rfl) (sum_mmW_eq_one β _) (fun _ => sum_softmax_eq_one β _)
      (fun i => mmQ_nonneg β _ i) (fun i => mmQ_le_one β (fun a b => Z t a b x) i)
      (fun _ j => softmax_nonneg β _ j) (fun i j => mmW_nonneg β _ i j)
      hdc hinc_ne hinc_eq
  have hmono : MonotoneOn ψ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hψ_cont ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      obtain ⟨D, hD, _⟩ := hψ_deriv_nonneg t ht
      exact hD.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      obtain ⟨D, hD, hD0⟩ := hψ_deriv_nonneg t ht
      rwa [hD.deriv]
  exact hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

private lemma sup_inner_dense_sphere_tendsto {m : ℕ} (hm : 0 < m)
    (seq : ℕ → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (hseq_dense : DenseRange seq) (w : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun N => Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(seq j.val).1, w⟫)
      atTop (𝓝 ‖w‖) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hupper : ∀ N, (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(seq j.val).1, w⟫) ≤ ‖w‖ := fun N => by
    refine Finset.sup'_le _ _ fun j _ => ?_
    have hv : ‖(seq j.val).1‖ = 1 := by simpa [Metric.mem_sphere] using (seq j.val).2
    have h1 := real_inner_le_norm (seq j.val).1 w
    rwa [hv, one_mul] at h1
  by_cases hw : w = 0
  · refine ⟨0, fun N _ => ?_⟩
    subst hw; simp [Real.dist_eq, hε]
  · set v0 : EuclideanSpace ℝ (Fin m) := ‖w‖⁻¹ • w
    have hv0_norm : ‖v0‖ = 1 := by simp [v0, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hv0_mem : v0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by simpa [Metric.mem_sphere] using hv0_norm
    have hinner0 : ⟪v0, w⟫ = ‖w‖ := by
      simp only [v0, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hw]
    let φ : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) → ℝ := fun p => ⟪p.1, w⟫
    have hopen : IsOpen (φ ⁻¹' Set.Ioi (‖w‖ - ε)) :=
      isOpen_Ioi.preimage (Continuous.inner continuous_subtype_val continuous_const)
    have hmem : (⟨v0, hv0_mem⟩ : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)) ∈ φ ⁻¹' Set.Ioi (‖w‖ - ε) := by
      show ‖w‖ - ε < ⟪v0, w⟫; rw [hinner0]; linarith
    obtain ⟨N0, hN0⟩ := hseq_dense.exists_mem_open hopen ⟨_, hmem⟩
    refine ⟨N0, fun N hN => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hge : ‖w‖ - ε < Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(seq j.val).1, w⟫ :=
      lt_of_lt_of_le hN0 (Finset.le_sup' (f := fun j : Fin (N + 1) => ⟪(seq j.val).1, w⟫) (Finset.mem_univ ⟨N0, by omega⟩))
    have hup := hupper N
    constructor <;> linarith

private lemma inf_norm_dense_sphere_tendsto_aux {k : ℕ}
    (seq : ℕ → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1))
    (hseq_dense : DenseRange seq)
    (φ : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) → ℝ)
    (hφ_cont : Continuous φ)
    (c : ℝ)
    (hlower : ∀ p, c ≤ φ p)
    (happrox : ∀ ε > 0, ∃ p, φ p < c + ε) :
    Tendsto (fun M => Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) => φ (seq i.val)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p0, hp0⟩ := happrox ε hε
  have hopen : IsOpen (φ ⁻¹' Set.Iio (c + ε)) := isOpen_Iio.preimage hφ_cont
  obtain ⟨M0, hM0⟩ := hseq_dense.exists_mem_open hopen ⟨p0, hp0⟩
  refine ⟨M0, fun M hM => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hle : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) => φ (seq i.val)) < c + ε :=
    lt_of_le_of_lt (Finset.inf'_le (f := fun i : Fin (M + 1) => φ (seq i.val))
      (Finset.mem_univ (⟨M0, by omega⟩ : Fin (M + 1)))) hM0
  have hlo : c ≤ Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) => φ (seq i.val) :=
    Finset.le_inf' _ _ fun i _ => hlower (seq i.val)
  constructor <;> linarith

private lemma inf_norm_dense_sphere_tendsto {k m : ℕ} (hk : 0 < k)
    (seq : ℕ → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1))
    (hseq_dense : DenseRange seq) (B : Mat k m) :
    Tendsto (fun M => Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
        ‖Matrix.toEuclideanLin B.transpose (seq i.val).1‖) atTop (𝓝 (smin B)) := by
  refine inf_norm_dense_sphere_tendsto_aux seq hseq_dense
    (fun p => ‖Matrix.toEuclideanLin B.transpose p.1‖) ?_ (smin B) ?_ ?_
  · have heq : (fun p : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) =>
        ‖Matrix.toEuclideanLin B.transpose p.1‖) =
        fun p => ‖WithLp.toLp 2 (fun b : Fin m => ∑ a : Fin k, B a b * p.1 a)‖ := by
      ext p; simp only [Matrix.toEuclideanLin_apply]; congr 1
    rw [heq]
    exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun b =>
      continuous_finset_sum Finset.univ fun a _ =>
        continuous_const.mul ((PiLp.continuous_apply 2 _ a).comp continuous_subtype_val)))
  · intro p
    exact smin_le_norm_mulVec B p.1 (by simpa [Metric.mem_sphere] using p.2)
  · intro ε hε
    let u1 : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single ⟨0, hk⟩ 1)
    have h0_norm : ‖u1‖ = 1 := by
      have hsq : ‖u1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [u1, Pi.single_apply]
      nlinarith [norm_nonneg u1]
    have hS_ne : {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 ∧
        r = ‖Matrix.toEuclideanLin B.transpose u‖}.Nonempty :=
      ⟨‖Matrix.toEuclideanLin B.transpose u1‖, u1, h0_norm, rfl⟩
    have hsmin_def : smin B = sInf {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 ∧
        r = ‖Matrix.toEuclideanLin B.transpose u‖} := rfl
    have hlt : sInf {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 ∧
        r = ‖Matrix.toEuclideanLin B.transpose u‖} < smin B + ε := by
      rw [← hsmin_def]; linarith
    obtain ⟨r, ⟨u0, hu0, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨⟨u0, by simpa [Metric.mem_sphere] using hu0⟩, hr⟩

set_option maxHeartbeats 600000 in
private lemma gordon_smin_step_MN {k m : ℕ}
    (useq : ℕ → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1))
    (vseq : ℕ → ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))
    (M N : ℕ) :
    (∫ h : Fin m → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
        ⟪(vseq j.val).1, WithLp.toLp 2 h⟫) ∂(stdGaussPi (Fin m))) -
      (∫ g : Fin k → ℝ, ‖WithLp.toLp 2 g‖ ∂(stdGaussPi (Fin k))) ≤
      ∫ B : Fin k × Fin m → ℝ,
        (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
            ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫)
        ∂(stdGaussPi (Fin k × Fin m)) := by
  letI : IsProbabilityMeasure (stdGaussPi (Fin k × Fin m)) := isProbabilityMeasure_stdGaussPi (Fin k × Fin m)
  letI : IsProbabilityMeasure (stdGaussPi (Fin k)) := isProbabilityMeasure_stdGaussPi (Fin k)
  letI : IsProbabilityMeasure (stdGaussPi (Fin m)) := isProbabilityMeasure_stdGaussPi (Fin m)
  have hu_norm : ∀ i : ℕ, ‖(useq i).1‖ = 1 := fun i => by simpa [Metric.mem_sphere] using (useq i).2
  have hv_norm : ∀ j : ℕ, ‖(vseq j).1‖ = 1 := fun j => by simpa [Metric.mem_sphere] using (vseq j).2
  let ι := (Fin k × Fin m) ⊕ (Fin k ⊕ Fin m)
  letI : IsProbabilityMeasure (stdGaussPi ι) := isProbabilityMeasure_stdGaussPi ι
  let A : Fin (M + 1) → Fin (N + 1) → ι → ℝ := fun i j l =>
    match l with
    | Sum.inl (a, b) => (useq i.val).1 a * (vseq j.val).1 b
    | Sum.inr _ => 0
  let B : Fin (M + 1) → Fin (N + 1) → ι → ℝ := fun i j l =>
    match l with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl a) => (useq i.val).1 a
    | Sum.inr (Sum.inr b) => (vseq j.val).1 b
  have hdisj : ∀ i j i' j' l, A i j l * B i' j' l = 0 := fun i j i' j' l => by cases l <;> simp [A, B]
  have hdiff_calc : ∀ i j i' j',
      (∑ l : ι, (A i j l - A i' j' l) ^ 2) - (∑ l : ι, (B i j l - B i' j' l) ^ 2) =
        -2 * (1 - ⟪(useq i.val).1, (useq i'.val).1⟫) * (1 - ⟪(vseq j.val).1, (vseq j'.val).1⟫) := by
    intro i j i' j'
    set u := (useq i.val).1; set v := (vseq j.val).1
    set u' := (useq i'.val).1; set v' := (vseq j'.val).1
    have hu : ∑ a : Fin k, (u a) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u; rw [hu_norm i.val] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hv : ∑ b : Fin m, (v b) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq v; rw [hv_norm j.val] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hu' : ∑ a : Fin k, (u' a) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u'; rw [hu_norm i'.val] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hv' : ∑ b : Fin m, (v' b) ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq v'; rw [hv_norm j'.val] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hiu : ∑ a : Fin k, u a * u' a = ⟪u, u'⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    have hiv : ∑ b : Fin m, v b * v' b = ⟪v, v'⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    have hA_eq : ∑ l : ι, (A i j l - A i' j' l) ^ 2 = 2 - 2 * ⟪u, u'⟫ * ⟪v, v'⟫ := by
      rw [Fintype.sum_sum_type]; simp only [A, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
      change ∑ a : Fin k, ∑ b : Fin m, (u a * v b - u' a * v' b) ^ 2 = _
      have hex : ∀ a b, (u a * v b - u' a * v' b) ^ 2 =
          (u a) ^ 2 * (v b) ^ 2 + (u' a) ^ 2 * (v' b) ^ 2 - 2 * ((u a * u' a) * (v b * v' b)) := fun _ _ => by ring
      simp_rw [hex, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ a : Fin k, ∑ b : Fin m, (u a) ^ 2 * (v b) ^ 2 = 1 := by simp_rw [← Finset.mul_sum, hv, mul_one, hu]
      have h2 : ∑ a : Fin k, ∑ b : Fin m, (u' a) ^ 2 * (v' b) ^ 2 = 1 := by simp_rw [← Finset.mul_sum, hv', mul_one, hu']
      have h3 : ∑ a : Fin k, ∑ b : Fin m, 2 * ((u a * u' a) * (v b * v' b)) = 2 * ⟪u, u'⟫ * ⟪v, v'⟫ := by
        simp_rw [← Finset.mul_sum, hiv, ← Finset.sum_mul, hiu]; ring
      rw [h1, h2, h3]; ring
    have hB_eq : ∑ l : ι, (B i j l - B i' j' l) ^ 2 = 4 - 2 * ⟪u, u'⟫ - 2 * ⟪v, v'⟫ := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [B, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, zero_add]
      change (∑ a : Fin k, (u a - u' a) ^ 2) + (∑ b : Fin m, (v b - v' b) ^ 2) = _
      have h1 : ∀ a, (u a - u' a) ^ 2 = (u a) ^ 2 + (u' a) ^ 2 - 2 * (u a * u' a) := fun _ => by ring
      have h2 : ∀ b, (v b - v' b) ^ 2 = (v b) ^ 2 + (v' b) ^ 2 - 2 * (v b * v' b) := fun _ => by ring
      simp_rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hu, hu', hv, hv', ← Finset.mul_sum, ← Finset.mul_sum, hiu, hiv]; ring
    rw [hA_eq, hB_eq]; ring
  have hgmm := gordon_minmax_finite A B hdisj
    (fun i j i' j' _ => by
      have h1 := hdiff_calc i j i' j'
      have hcu : ⟪(useq i.val).1, (useq i'.val).1⟫ ≤ 1 := by
        have := real_inner_le_norm (useq i.val).1 (useq i'.val).1
        rw [hu_norm i.val, hu_norm i'.val, mul_one] at this; exact this
      have hcv : ⟪(vseq j.val).1, (vseq j'.val).1⟫ ≤ 1 := by
        have := real_inner_le_norm (vseq j.val).1 (vseq j'.val).1
        rw [hv_norm j.val, hv_norm j'.val, mul_one] at this; exact this
      nlinarith)
    (fun i j j' => by
      have h1 := hdiff_calc i j i j'
      have hself : ⟪(useq i.val).1, (useq i.val).1⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hu_norm i.val]; norm_num
      rw [hself] at h1; linarith)
  let projg : (ι → ℝ) → (Fin k → ℝ) := fun x a => x (Sum.inr (Sum.inl a))
  let projh : (ι → ℝ) → (Fin m → ℝ) := fun x b => x (Sum.inr (Sum.inr b))
  have hmpB := measurePreserving_comp_inj_stdGaussPi (ι := ι) Sum.inl Sum.inl_injective
  have hmpg := measurePreserving_comp_inj_stdGaussPi (ι := ι) (fun a => Sum.inr (Sum.inl a))
    (Sum.inr_injective.comp Sum.inl_injective)
  have hmph := measurePreserving_comp_inj_stdGaussPi (ι := ι) (fun b => Sum.inr (Sum.inr b))
    (Sum.inr_injective.comp Sum.inr_injective)
  have hRHS_eq : ∫ x, (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ∑ l, A i j l * x l) ∂(stdGaussPi ι) =
      ∫ B : Fin k × Fin m → ℝ,
        (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
            ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫)
        ∂(stdGaussPi (Fin k × Fin m)) := by
    have hc : Continuous (fun B : Fin k × Fin m → ℝ =>
        Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
            ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫) := by
      refine Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ =>
        Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ => ?_
      have heq : (fun B : Fin k × Fin m → ℝ =>
          ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫) =
          fun B => ∑ a, ∑ b, ((useq i.val).1 a * (vseq j.val).1 b) * B (a, b) := by
        ext B; exact inner_toEuclideanLin_eq_sum _ _ _
      rw [heq]; exact continuous_finset_sum Finset.univ fun a _ => continuous_finset_sum Finset.univ fun b _ =>
        continuous_const.mul (continuous_apply (a, b))
    rw [← hmpB.map_eq, integral_map hmpB.measurable.aemeasurable hc.aestronglyMeasurable]
    have hpt : ∀ (x : ι → ℝ) (i : Fin (M + 1)) (j : Fin (N + 1)),
        ∑ l, A i j l * x l =
          ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => x (Sum.inl (a, b))) (vseq j.val).1⟫ := fun x i j => by
      rw [inner_toEuclideanLin_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp [A]
    simp_rw [hpt]
  have hLHS_ge : ∀ x : ι → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫) -
        ‖WithLp.toLp 2 (projg x)‖ ≤
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ∑ l, B i j l * x l := by
    intro x
    refine Finset.le_inf' _ _ fun i _ => ?_
    have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ∑ l, B i j l * x l) =
        ⟪(useq i.val).1, WithLp.toLp 2 (projg x)⟫ +
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫ := by
      have hterm : ∀ j : Fin (N + 1), ∑ l, B i j l * x l =
          ⟪(useq i.val).1, WithLp.toLp 2 (projg x)⟫ + ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫ := fun j => by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [B, zero_mul, Finset.sum_const_zero, zero_add]
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, projg, projh, mul_comm]
      simp_rw [hterm]
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun j _ => add_le_add le_rfl
          (Finset.le_sup' (f := fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫) (Finset.mem_univ j))
      · have : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫) ≤
            (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
              ⟪(useq i.val).1, WithLp.toLp 2 (projg x)⟫ + ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫) -
              ⟪(useq i.val).1, WithLp.toLp 2 (projg x)⟫ :=
          Finset.sup'_le _ _ fun j _ => by
            have := Finset.le_sup' (f := fun j : Fin (N + 1) =>
              ⟪(useq i.val).1, WithLp.toLp 2 (projg x)⟫ + ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫) (Finset.mem_univ j)
            linarith
        linarith
    rw [hsup_eq]
    have hgu : -‖WithLp.toLp 2 (projg x)‖ ≤ ⟪(useq i.val).1, WithLp.toLp 2 (projg x)⟫ := by
      have h := abs_real_inner_le_norm (useq i.val).1 (WithLp.toLp 2 (projg x))
      rw [hu_norm i.val, one_mul, abs_le] at h
      exact h.1
    linarith
  have hint_hsup : Integrable (fun h : Fin m → ℝ =>
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 h⟫)
      (stdGaussPi (Fin m)) := by
    have hc : Continuous (fun h : Fin m → ℝ =>
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 h⟫) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ =>
        Continuous.inner continuous_const (PiLp.continuous_toLp 2 _)
    have hsum_int : Integrable (fun h : Fin m → ℝ => ∑ b : Fin m, |h b|) (stdGaussPi (Fin m)) :=
      integrable_finset_sum Finset.univ fun b _ => (integrable_coord_stdGaussPi b).norm
    refine hsum_int.mono' hc.aestronglyMeasurable (ae_of_all _ fun h => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hnorm : ‖WithLp.toLp 2 h‖ ≤ ∑ b : Fin m, |h b| := by
      have hsq : ‖WithLp.toLp 2 h‖ ^ 2 ≤ (∑ b : Fin m, |h b|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [WithLp.ofLp_toLp, Real.norm_eq_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hjb : ∀ j : Fin (N + 1), |⟪(vseq j.val).1, WithLp.toLp 2 h⟫| ≤ ‖WithLp.toLp 2 h‖ := fun j => by
      have := abs_real_inner_le_norm (vseq j.val).1 (WithLp.toLp 2 h)
      rwa [hv_norm j.val, one_mul] at this
    constructor
    · linarith [Finset.le_sup' (f := fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 h⟫) (Finset.mem_univ (0 : Fin (N + 1))), (abs_le.mp (hjb 0)).1]
    · exact Finset.sup'_le _ _ fun j _ => le_trans (abs_le.mp (hjb j)).2 hnorm
  have hint_gnorm : Integrable (fun g : Fin k → ℝ => ‖WithLp.toLp 2 g‖) (stdGaussPi (Fin k)) := by
    have hsum_int : Integrable (fun g : Fin k → ℝ => ∑ a : Fin k, |g a|) (stdGaussPi (Fin k)) :=
      integrable_finset_sum Finset.univ fun a _ => (integrable_coord_stdGaussPi a).norm
    refine hsum_int.mono' (continuous_norm.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hsq : ‖WithLp.toLp 2 g‖ ^ 2 ≤ (∑ a : Fin k, |g a|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [WithLp.ofLp_toLp, Real.norm_eq_abs]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hint_Bmm : Integrable (fun x : ι → ℝ =>
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ∑ l, B i j l * x l) (stdGaussPi ι) := by
    have hc : Continuous (fun x : ι → ℝ =>
        Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ∑ l, B i j l * x l) :=
      Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ =>
        Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ =>
          continuous_finset_sum Finset.univ fun l _ => continuous_const.mul (continuous_apply l)
    have hint_hnorm : Integrable (fun h : Fin m → ℝ => ‖WithLp.toLp 2 h‖) (stdGaussPi (Fin m)) := by
      have hsum_int : Integrable (fun h : Fin m → ℝ => ∑ b : Fin m, |h b|) (stdGaussPi (Fin m)) :=
        integrable_finset_sum Finset.univ fun b _ => (integrable_coord_stdGaussPi b).norm
      refine hsum_int.mono' (continuous_norm.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable (ae_of_all _ fun h => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hsq : ‖WithLp.toLp 2 h‖ ^ 2 ≤ (∑ b : Fin m, |h b|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [WithLp.ofLp_toLp, Real.norm_eq_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hdom_g : Integrable (fun x : ι → ℝ => ‖WithLp.toLp 2 (projg x)‖) (stdGaussPi ι) :=
      hmpg.integrable_comp_of_integrable hint_gnorm
    have hdom_h : Integrable (fun x : ι → ℝ => ‖WithLp.toLp 2 (projh x)‖) (stdGaussPi ι) :=
      hmph.integrable_comp_of_integrable hint_hnorm
    have hdom : Integrable (fun x : ι → ℝ => ‖WithLp.toLp 2 (projg x)‖ + ‖WithLp.toLp 2 (projh x)‖) (stdGaussPi ι) :=
      hdom_g.add hdom_h
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hterm : ∀ i j, |∑ l, B i j l * x l| ≤ ‖WithLp.toLp 2 (projg x)‖ + ‖WithLp.toLp 2 (projh x)‖ := fun i j => by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [B, zero_mul, Finset.sum_const_zero, zero_add]
      have h1 : ∑ a : Fin k, (useq i.val).1 a * x (Sum.inr (Sum.inl a)) = ⟪(useq i.val).1, WithLp.toLp 2 (projg x)⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, projg, mul_comm]
      have h2 : ∑ b : Fin m, (vseq j.val).1 b * x (Sum.inr (Sum.inr b)) = ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, projh, mul_comm]
      rw [h1, h2]
      have b1 := abs_real_inner_le_norm (useq i.val).1 (WithLp.toLp 2 (projg x))
      have b2 := abs_real_inner_le_norm (vseq j.val).1 (WithLp.toLp 2 (projh x))
      rw [hu_norm i.val, one_mul] at b1
      rw [hv_norm j.val, one_mul] at b2
      exact le_trans (abs_add_le _ _) (add_le_add b1 b2)
    constructor
    · refine Finset.le_inf' _ _ fun i _ => ?_
      linarith [Finset.le_sup' (f := fun j : Fin (N + 1) => ∑ l, B i j l * x l) (Finset.mem_univ (0 : Fin (N + 1))), (abs_le.mp (hterm i 0)).1]
    · exact le_trans (Finset.inf'_le (f := fun i : Fin (M + 1) => Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ∑ l, B i j l * x l) (Finset.mem_univ (0 : Fin (M + 1))))
        (Finset.sup'_le _ _ fun j _ => (abs_le.mp (hterm 0 j)).2)
  have hhi_eq : ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫) ∂(stdGaussPi ι) =
      ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 h⟫) ∂(stdGaussPi (Fin m)) := by
    conv_rhs => rw [← hmph.map_eq]
    rw [integral_map hmph.measurable.aemeasurable (by rw [hmph.map_eq]; exact hint_hsup.aestronglyMeasurable)]
  have hgi_eq : ∫ x, ‖WithLp.toLp 2 (projg x)‖ ∂(stdGaussPi ι) =
      ∫ g, ‖WithLp.toLp 2 g‖ ∂(stdGaussPi (Fin k)) := by
    conv_rhs => rw [← hmpg.map_eq]
    rw [integral_map hmpg.measurable.aemeasurable (by rw [hmpg.map_eq]; exact hint_gnorm.aestronglyMeasurable)]
  have hint_h_comp : Integrable (fun x : ι → ℝ =>
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫) (stdGaussPi ι) :=
    hmph.integrable_comp_of_integrable hint_hsup
  have hint_g_comp : Integrable (fun x : ι → ℝ => ‖WithLp.toLp 2 (projg x)‖) (stdGaussPi ι) :=
    hmpg.integrable_comp_of_integrable hint_gnorm
  have hint_lhs : Integrable (fun x : ι → ℝ =>
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 (projh x)⟫) -
        ‖WithLp.toLp 2 (projg x)‖) (stdGaussPi ι) :=
    hint_h_comp.sub hint_g_comp
  have hmono := integral_mono hint_lhs hint_Bmm hLHS_ge
  rw [integral_sub hint_h_comp hint_g_comp, hhi_eq, hgi_eq] at hmono
  exact le_trans hmono (hRHS_eq ▸ hgmm)

set_option maxHeartbeats 600000 in
private lemma gordon_smin_ge_diff_expected_norm {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    (∫ h : Fin m → ℝ, ‖WithLp.toLp 2 h‖ ∂(stdGaussPi (Fin m))) -
      (∫ g : Fin k → ℝ, ‖WithLp.toLp 2 g‖ ∂(stdGaussPi (Fin k))) ≤
      ∫ B : Fin k × Fin m → ℝ, smin (Matrix.of fun i j => B (i, j)) ∂(stdGaussPi (Fin k × Fin m)) := by
  letI : IsProbabilityMeasure (stdGaussPi (Fin k × Fin m)) := isProbabilityMeasure_stdGaussPi (Fin k × Fin m)
  letI : IsProbabilityMeasure (stdGaussPi (Fin k)) := isProbabilityMeasure_stdGaussPi (Fin k)
  letI : IsProbabilityMeasure (stdGaussPi (Fin m)) := isProbabilityMeasure_stdGaussPi (Fin m)
  let Sk : Set (EuclideanSpace ℝ (Fin k)) := Metric.sphere 0 1
  let Sm : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
  have hSk_ne : Sk.Nonempty := ⟨WithLp.toLp 2 (Pi.single ⟨0, hk⟩ 1), by simp [Sk]⟩
  have hSm_ne : Sm.Nonempty := ⟨WithLp.toLp 2 (Pi.single ⟨0, hm⟩ 1), by simp [Sm]⟩
  letI : Nonempty ↥Sk := hSk_ne.to_subtype
  letI : Nonempty ↥Sm := hSm_ne.to_subtype
  obtain ⟨useq, huseq⟩ := TopologicalSpace.exists_dense_seq ↥Sk
  obtain ⟨vseq, hvseq⟩ := TopologicalSpace.exists_dense_seq ↥Sm
  have hdom_B : Integrable (fun B : Fin k × Fin m → ℝ => ∑ i : Fin k, ∑ j : Fin m, |B (i, j)|)
      (stdGaussPi (Fin k × Fin m)) :=
    integrable_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ =>
      (integrable_coord_stdGaussPi (i, j)).norm
  -- Step 1: For fixed M and N, Gordon's min-max inequality gives:
  have hstep_MN : ∀ (M N : ℕ),
      (∫ h : Fin m → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
          ⟪(vseq j.val).1, WithLp.toLp 2 h⟫) ∂(stdGaussPi (Fin m))) -
        (∫ g : Fin k → ℝ, ‖WithLp.toLp 2 g‖ ∂(stdGaussPi (Fin k))) ≤
        ∫ B : Fin k × Fin m → ℝ,
          (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
            Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
              ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫)
          ∂(stdGaussPi (Fin k × Fin m)) :=
    fun M N => gordon_smin_step_MN useq vseq M N
  -- Step 2: Send N → ∞ for fixed M:
  have hstep_M : ∀ M : ℕ,
      (∫ h : Fin m → ℝ, ‖WithLp.toLp 2 h‖ ∂(stdGaussPi (Fin m))) -
        (∫ g : Fin k → ℝ, ‖WithLp.toLp 2 g‖ ∂(stdGaussPi (Fin k))) ≤
        ∫ B : Fin k × Fin m → ℝ,
          (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
            ‖Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)).transpose (useq i.val).1‖)
          ∂(stdGaussPi (Fin k × Fin m)) := by
    intro M
    have htend_h : Tendsto (fun N => ∫ h : Fin m → ℝ,
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 h⟫) ∂(stdGaussPi (Fin m)))
        atTop (𝓝 (∫ h : Fin m → ℝ, ‖WithLp.toLp 2 h‖ ∂(stdGaussPi (Fin m)))) := by
      have hsum_int : Integrable (fun h : Fin m → ℝ => ∑ b : Fin m, |h b|) (stdGaussPi (Fin m)) :=
        integrable_finset_sum Finset.univ fun b _ => (integrable_coord_stdGaussPi b).norm
      refine tendsto_integral_of_dominated_convergence (fun h => ∑ b : Fin m, |h b|)
        (fun N => (Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ =>
          Continuous.inner continuous_const (PiLp.continuous_toLp 2 _)).aestronglyMeasurable)
        hsum_int
        (fun N => ae_of_all _ fun h => by
          rw [Real.norm_eq_abs, abs_le]
          have hnorm : ‖WithLp.toLp 2 h‖ ≤ ∑ b : Fin m, |h b| := by
            have hsq : ‖WithLp.toLp 2 h‖ ^ 2 ≤ (∑ b : Fin m, |h b|) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]; simp only [WithLp.ofLp_toLp, Real.norm_eq_abs]
              exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
            exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          have hjb : ∀ j : Fin (N + 1), |⟪(vseq j.val).1, WithLp.toLp 2 h⟫| ≤ ‖WithLp.toLp 2 h‖ := fun j => by
            have := abs_real_inner_le_norm (vseq j.val).1 (WithLp.toLp 2 h)
            rwa [show ‖(vseq j.val).1‖ = 1 by simpa [Sm, Metric.mem_sphere] using (vseq j.val).2, one_mul] at this
          constructor
          · linarith [Finset.le_sup' (f := fun j : Fin (N + 1) => ⟪(vseq j.val).1, WithLp.toLp 2 h⟫) (Finset.mem_univ (0 : Fin (N + 1))), (abs_le.mp (hjb 0)).1]
          · exact Finset.sup'_le _ _ fun j _ => le_trans (abs_le.mp (hjb j)).2 hnorm)
        (ae_of_all _ fun h => sup_inner_dense_sphere_tendsto hm vseq hvseq (WithLp.toLp 2 h))
    have htend_B : Tendsto (fun N => ∫ B : Fin k × Fin m → ℝ,
        (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
            ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫)
        ∂(stdGaussPi (Fin k × Fin m))) atTop
        (𝓝 (∫ B : Fin k × Fin m → ℝ,
          (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
            ‖Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)).transpose (useq i.val).1‖)
          ∂(stdGaussPi (Fin k × Fin m)))) := by
      refine tendsto_integral_of_dominated_convergence (fun B => ∑ a : Fin k, ∑ b : Fin m, |B (a, b)|)
        (fun N => (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ =>
          Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ => by
            have heq : (fun B : Fin k × Fin m → ℝ =>
                ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫) =
                fun B => ∑ a, ∑ b, ((useq i.val).1 a * (vseq j.val).1 b) * B (a, b) := by
              ext B; exact inner_toEuclideanLin_eq_sum _ _ _
            rw [heq]; exact continuous_finset_sum Finset.univ fun a _ => continuous_finset_sum Finset.univ fun b _ =>
              continuous_const.mul (continuous_apply (a, b))).aestronglyMeasurable)
        hdom_B
        (fun N => ae_of_all _ fun B => by
          rw [Real.norm_eq_abs, abs_le]
          set L := (Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b))).toContinuousLinearMap
          have hLbd : ‖L‖ ≤ ∑ a : Fin k, ∑ b : Fin m, |B (a, b)| := opNorm_toEuclideanLin_le_sum_abs _
          have hij : ∀ (i : Fin (M + 1)) (j : Fin (N + 1)), |⟪(useq i.val).1, L (vseq j.val).1⟫| ≤ ‖L‖ := fun i j => by
            calc |⟪(useq i.val).1, L (vseq j.val).1⟫|
                ≤ ‖(useq i.val).1‖ * ‖L (vseq j.val).1‖ := abs_real_inner_le_norm _ _
              _ ≤ 1 * (‖L‖ * ‖(vseq j.val).1‖) := by
                  rw [show ‖(useq i.val).1‖ = 1 by simpa [Sk, Metric.mem_sphere] using (useq i.val).2]
                  gcongr; exact L.le_opNorm _
              _ = ‖L‖ := by rw [show ‖(vseq j.val).1‖ = 1 by simpa [Sm, Metric.mem_sphere] using (vseq j.val).2]; ring
          constructor
          · refine Finset.le_inf' _ _ fun i _ => ?_
            have h0 : ⟪(useq i.val).1, L (vseq 0).1⟫ ≤
                Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
                  ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫ :=
              Finset.le_sup' (f := fun j : Fin (N + 1) =>
                ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫)
                (Finset.mem_univ (0 : Fin (N + 1)))
            have h1 := (abs_le.mp (hij i 0)).1
            simp only [Fin.val_zero] at h1
            linarith [h0, h1, hLbd]
          · exact le_trans (Finset.inf'_le (f := fun i : Fin (M + 1) => Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) => ⟪(useq i.val).1, L (vseq j.val).1⟫) (Finset.mem_univ (0 : Fin (M + 1))))
              (Finset.sup'_le _ _ fun j _ => le_trans (abs_le.mp (hij 0 j)).2 hLbd))
        (ae_of_all _ fun B => by
          have hcoord : ∀ i : Fin (M + 1),
              Tendsto (fun N => Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
                  ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫)
                atTop (𝓝 ‖Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)).transpose (useq i.val).1‖) := by
            intro i
            have heq : ∀ j : ℕ, ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j).1⟫ =
                ⟪(vseq j).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)).transpose (useq i.val).1⟫ := fun j => by
              rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                simp only [Matrix.of_apply, Matrix.transpose_apply]; ring
            simp_rw [heq]
            exact sup_inner_dense_sphere_tendsto hm vseq hvseq _
          have hinf_cons : ∀ (i : Fin (M + 1)) (s : Finset (Fin (M + 1))) (hi : i ∉ s) (hs : s.Nonempty)
              (f : Fin (M + 1) → ℝ),
              (s.cons i hi).inf' (Finset.cons_nonempty _) f = min (f i) (s.inf' hs f) := fun i s hi hs f => by
            apply le_antisymm
            · exact le_min (Finset.inf'_le f (Finset.mem_cons_self i s))
                (Finset.le_inf' hs _ fun j hj => Finset.inf'_le f (Finset.mem_cons.mpr (Or.inr hj)))
            · refine Finset.le_inf' _ _ fun j hj => ?_
              rcases Finset.mem_cons.mp hj with rfl | hj'
              · exact min_le_left _ _
              · exact le_trans (min_le_right _ _) (Finset.inf'_le f hj')
          have hfin : ∀ (s : Finset (Fin (M + 1))) (hs : s.Nonempty),
              Tendsto (fun N => s.inf' hs fun i => Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) =>
                  ⟪(useq i.val).1, Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)) (vseq j.val).1⟫)
                atTop (𝓝 (s.inf' hs fun i => ‖Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)).transpose (useq i.val).1‖)) := by
            intro s hs
            induction hs using Finset.Nonempty.cons_induction with
            | singleton i => simpa using hcoord i
            | cons i s hi hs ih =>
              simp_rw [hinf_cons i s hi hs]
              exact (hcoord i).min ih
          exact hfin Finset.univ Finset.univ_nonempty)
    exact le_of_tendsto_of_tendsto (htend_h.sub_const _) htend_B (Eventually.of_forall (hstep_MN M))
  -- Step 3: Send M → ∞:
  have htend_smin : Tendsto (fun M => ∫ B : Fin k × Fin m → ℝ,
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (M + 1) =>
        ‖Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)).transpose (useq i.val).1‖)
      ∂(stdGaussPi (Fin k × Fin m))) atTop
      (𝓝 (∫ B : Fin k × Fin m → ℝ, smin (Matrix.of fun a b => B (a, b)) ∂(stdGaussPi (Fin k × Fin m)))) := by
    refine tendsto_integral_of_dominated_convergence (fun B => ∑ a : Fin k, ∑ b : Fin m, |B (a, b)|)
      (fun M => (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ => by
        have heq : (fun B : Fin k × Fin m → ℝ =>
            ‖Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)).transpose (useq i.val).1‖) =
            fun B => ‖WithLp.toLp 2 (fun b : Fin m => ∑ a : Fin k, B (a, b) * (useq i.val).1 a)‖ := by
          ext B; congr 1
        rw [heq]
        exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun b =>
          continuous_finset_sum Finset.univ fun a _ => (continuous_apply (a, b)).mul continuous_const))).aestronglyMeasurable)
      hdom_B
      (fun M => ae_of_all _ fun B => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.le_inf' _ _ fun _ _ => norm_nonneg _)]
        have h0 := Finset.inf'_le (f := fun i : Fin (M + 1) =>
            ‖Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)).transpose (useq i.val).1‖)
          (Finset.mem_univ (0 : Fin (M + 1)))
        have hL := (Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)).transpose).toContinuousLinearMap.le_opNorm (useq 0).1
        rw [show ‖(useq 0).1‖ = 1 by simpa [Sk, Metric.mem_sphere] using (useq 0).2, mul_one] at hL
        have hsum : ‖(Matrix.toEuclideanLin (Matrix.of fun a b => B (a, b)).transpose).toContinuousLinearMap‖ ≤
            ∑ a : Fin k, ∑ b : Fin m, |B (a, b)| := by
          have h1 := opNorm_toEuclideanLin_le_sum_abs (Matrix.of fun a b => B (a, b)).transpose
          rw [Finset.sum_comm]; simpa using h1
        exact le_trans h0 (le_trans hL hsum))
      (ae_of_all _ fun B => inf_norm_dense_sphere_tendsto hk useq huseq _)
  exact ge_of_tendsto htend_smin (Eventually.of_forall hstep_M)

/-! #### Exact Wallis formula for E[‖Z_n‖₂] and monotonicity √m - √k ≤ E[‖Z_m‖₂] - E[‖Z_k‖₂] -/

private lemma expected_exp_neg_mul_sq_1d {t : ℝ} (ht : 0 < t) :
    ∫ z : ℝ, Real.exp (-t * z ^ 2) ∂(gaussianReal 0 1) = (Real.sqrt (1 + 2 * t))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hrew : (fun z : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2) * Real.exp (-t * z ^ 2)) =
      fun z => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 + t) * z ^ 2) := by
    ext z; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian (1 / 2 + t)]
  have hpos : 0 < 1 + 2 * t := by linarith
  have h1 : Real.pi / (1 / 2 + t) = (2 * Real.pi) / (1 + 2 * t) := by field_simp
  rw [h1, Real.sqrt_div (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne', (Real.sqrt_pos.mpr hpos).ne']

private lemma expected_sq_exp_neg_mul_sq_1d {t : ℝ} (ht : 0 < t) :
    ∫ z : ℝ, z ^ 2 * Real.exp (-t * z ^ 2) ∂(gaussianReal 0 1) = ((Real.sqrt (1 + 2 * t)) ^ 3)⁻¹ := by
  have hstein : ∫ z : ℝ, z * (z * Real.exp (-t * z ^ 2)) ∂(gaussianReal 0 1) =
      ∫ z : ℝ, (1 - 2 * t * z ^ 2) * Real.exp (-t * z ^ 2) ∂(gaussianReal 0 1) := by
    refine gaussian_stein_1d (M := 3) (fun z => ?_) (by fun_prop) (fun z => ?_)
    · have hd1 : HasDerivAt (fun x : ℝ => -t * x ^ 2) (-2 * t * z) z := by
        have h := ((hasDerivAt_pow 2 z).const_mul (-t))
        have hval : -t * (((2 : ℕ) : ℝ) * z ^ (2 - 1)) = -2 * t * z := by norm_num; ring
        exact hval ▸ h
      have hmul := (hasDerivAt_id z).mul hd1.exp
      have hval : 1 * Real.exp (-t * z ^ 2) + z * (Real.exp (-t * z ^ 2) * (-2 * t * z)) =
          (1 - 2 * t * z ^ 2) * Real.exp (-t * z ^ 2) := by ring
      exact hval ▸ hmul
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have htz_nn : 0 ≤ t * z ^ 2 := by positivity
      have hexp_le1 : Real.exp (-t * z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have htz_exp : t * z ^ 2 * Real.exp (-t * z ^ 2) ≤ 1 := by
        have h1 : t * z ^ 2 ≤ Real.exp (t * z ^ 2) := by linarith [Real.add_one_le_exp (t * z ^ 2)]
        have h2 : Real.exp (-t * z ^ 2) = (Real.exp (t * z ^ 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
        rw [h2, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; exact h1
      calc |1 - 2 * t * z ^ 2| * Real.exp (-t * z ^ 2)
          ≤ (1 + 2 * (t * z ^ 2)) * Real.exp (-t * z ^ 2) := by
            gcongr
            calc |1 - 2 * t * z ^ 2| ≤ |1| + |2 * t * z ^ 2| := abs_sub _ _
              _ = 1 + 2 * (t * z ^ 2) := by rw [abs_one, abs_of_nonneg (by positivity)]; ring
        _ = Real.exp (-t * z ^ 2) + 2 * (t * z ^ 2 * Real.exp (-t * z ^ 2)) := by ring
        _ ≤ 1 + 2 * 1 := by linarith
        _ = 3 := by norm_num
  have hint_exp : Integrable (fun z : ℝ => Real.exp (-t * z ^ 2)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z]))
  have hint_sq : Integrable (fun z : ℝ => z ^ 2 * Real.exp (-t * z ^ 2)) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq).mono' (by fun_prop) (ae_of_all _ fun z => by
      dsimp only [id_eq]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : Real.exp (-t * z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
      nlinarith [sq_nonneg z])
  have h1 : (fun z : ℝ => z * (z * Real.exp (-t * z ^ 2))) = fun z => z ^ 2 * Real.exp (-t * z ^ 2) := by
    ext z; ring
  have h2 : (fun z : ℝ => (1 - 2 * t * z ^ 2) * Real.exp (-t * z ^ 2)) =
      fun z => Real.exp (-t * z ^ 2) - (2 * t) * (z ^ 2 * Real.exp (-t * z ^ 2)) := by
    ext z; ring
  rw [h1, h2, integral_sub hint_exp (hint_sq.const_mul (2 * t)), integral_const_mul,
    expected_exp_neg_mul_sq_1d ht] at hstein
  have hpos : 0 < 1 + 2 * t := by linarith
  have hsq : Real.sqrt (1 + 2 * t) ^ 2 = 1 + 2 * t := Real.sq_sqrt hpos.le
  have hsqrt_ne : Real.sqrt (1 + 2 * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsol : (1 + 2 * t) * ∫ z : ℝ, z ^ 2 * Real.exp (-t * z ^ 2) ∂(gaussianReal 0 1) =
      (Real.sqrt (1 + 2 * t))⁻¹ := by linarith
  calc ∫ z : ℝ, z ^ 2 * Real.exp (-t * z ^ 2) ∂(gaussianReal 0 1)
      = (1 + 2 * t)⁻¹ * (Real.sqrt (1 + 2 * t))⁻¹ := by
        rw [← hsol, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ = ((Real.sqrt (1 + 2 * t)) ^ 3)⁻¹ := by
        set r := Real.sqrt (1 + 2 * t)
        have hr2 : r ^ 2 = 1 + 2 * t := hsq
        rw [← hr2]; field_simp [hsqrt_ne]

private lemma expected_norm_stdGaussPi_eq_wallis {n : ℕ} (hn : 0 < n) :
    ∫ x : Fin n → ℝ, ‖WithLp.toLp 2 x‖ ∂(stdGaussPi (Fin n)) =
      Real.sqrt (2 / Real.pi) * (n : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ n := by
  letI : IsProbabilityMeasure (stdGaussPi (Fin n)) := isProbabilityMeasure_stdGaussPi (Fin n)
  let S : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, x i ^ 2
  have hS_eq : ∀ x : Fin n → ℝ, S x = ‖WithLp.toLp 2 x‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]; simp [S, Real.norm_eq_abs, sq_abs]
  -- 1) For each t > 0, E[S(x) * exp(-t S(x))] = n * ((√(1 + 2 t)) ^ (n + 2))⁻¹
  have hinner_x : ∀ t : ℝ, 0 < t →
      ∫ x : Fin n → ℝ, S x * Real.exp (-t * S x) ∂(stdGaussPi (Fin n)) =
        (n : ℝ) * ((Real.sqrt (1 + 2 * t)) ^ (n + 2))⁻¹ := by
    intro t ht
    have hrew : (fun x : Fin n → ℝ => S x * Real.exp (-t * S x)) =
        fun x => ∑ i : Fin n, ∏ j : Fin n, (if j = i then x j ^ 2 * Real.exp (-t * x j ^ 2) else Real.exp (-t * x j ^ 2)) := by
      ext x
      have hexp : Real.exp (-t * S x) = ∏ j : Fin n, Real.exp (-t * x j ^ 2) := by
        simp only [S, Finset.mul_sum, Real.exp_sum]
      rw [hexp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprod : ∏ j : Fin n, (if j = i then x j ^ 2 * Real.exp (-t * x j ^ 2) else Real.exp (-t * x j ^ 2)) =
          (x i ^ 2 * Real.exp (-t * x i ^ 2)) * ∏ j ∈ Finset.univ.erase i, Real.exp (-t * x j ^ 2) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [if_true]
        congr 1; exact Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
      rw [hprod, ← Finset.mul_prod_erase Finset.univ (fun j => Real.exp (-t * x j ^ 2)) (Finset.mem_univ i)]
      ring
    have hint_i : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ =>
        ∏ j : Fin n, (if j = i then x j ^ 2 * Real.exp (-t * x j ^ 2) else Real.exp (-t * x j ^ 2)))
        (stdGaussPi (Fin n)) := fun i => by
      have hc : Continuous (fun x : Fin n → ℝ =>
          ∏ j : Fin n, (if j = i then x j ^ 2 * Real.exp (-t * x j ^ 2) else Real.exp (-t * x j ^ 2))) :=
        continuous_finset_prod Finset.univ fun j _ => by split_ifs <;> fun_prop
      refine (integrable_sq_coord_stdGaussPi i).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => by split_ifs <;> positivity)]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [if_true]
      have hle1 : ∏ j ∈ Finset.univ.erase i, (if j = i then x j ^ 2 * Real.exp (-t * x j ^ 2) else Real.exp (-t * x j ^ 2)) ≤ 1 :=
        Finset.prod_le_one (fun j _ => by split_ifs <;> positivity) fun j hj => by
          rw [if_neg (Finset.ne_of_mem_erase hj)]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x j)])
      have hle2 : Real.exp (-t * x i ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x i)])
      calc x i ^ 2 * Real.exp (-t * x i ^ 2) *
            ∏ j ∈ Finset.univ.erase i, (if j = i then x j ^ 2 * Real.exp (-t * x j ^ 2) else Real.exp (-t * x j ^ 2))
          ≤ x i ^ 2 * 1 * 1 := by gcongr
        _ = x i ^ 2 := by ring
    rw [hrew, integral_finset_sum Finset.univ fun i _ => hint_i i]
    have hterm : ∀ i : Fin n, ∫ x : Fin n → ℝ,
        (∏ j : Fin n, (if j = i then x j ^ 2 * Real.exp (-t * x j ^ 2) else Real.exp (-t * x j ^ 2)))
        ∂(stdGaussPi (Fin n)) = ((Real.sqrt (1 + 2 * t)) ^ (n + 2))⁻¹ := by
      intro i
      unfold stdGaussPi
      rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun j z =>
        if j = i then z ^ 2 * Real.exp (-t * z ^ 2) else Real.exp (-t * z ^ 2))]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [if_true]
      have herase : ∏ j ∈ Finset.univ.erase i,
          ∫ z : ℝ, (if j = i then z ^ 2 * Real.exp (-t * z ^ 2) else Real.exp (-t * z ^ 2)) ∂(gaussianReal 0 1) =
          ((Real.sqrt (1 + 2 * t))⁻¹) ^ (n - 1) := by
        have hcongr : ∏ j ∈ Finset.univ.erase i,
            ∫ z : ℝ, (if j = i then z ^ 2 * Real.exp (-t * z ^ 2) else Real.exp (-t * z ^ 2)) ∂(gaussianReal 0 1) =
            ∏ _j ∈ Finset.univ.erase i, (Real.sqrt (1 + 2 * t))⁻¹ :=
          Finset.prod_congr rfl fun j hj => by
            simp only [if_neg (Finset.ne_of_mem_erase hj)]; exact expected_exp_neg_mul_sq_1d ht
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [herase, expected_sq_exp_neg_mul_sq_1d ht, inv_pow, ← _root_.mul_inv_rev, ← pow_add]
      congr 2; omega
    simp_rw [hterm]
    simp
  -- 2) For each r ≥ 0, ∫⁻ t in Ioi 0, ofReal(r^2 * exp(-t * r^2) * (√t)⁻¹) = ofReal(√π * r)
  have hinner_t : ∀ r : ℝ, 0 ≤ r →
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * Real.exp (-t * r ^ 2) * (Real.sqrt t)⁻¹) =
        ENNReal.ofReal (Real.sqrt Real.pi * r) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp
    have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    let f : ℝ → ℝ := fun u => u ^ 2 / r ^ 2
    let f' : ℝ → ℝ := fun u => 2 * u / r ^ 2
    have himg : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi, f]
      constructor
      · rintro ⟨u, hu, rfl⟩; positivity
      · intro ht; refine ⟨r * Real.sqrt t, by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt ht.le]; field_simp [hrpos.ne']
    have hinj : Set.InjOn f (Set.Ioi (0 : ℝ)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      simp only [Set.mem_Ioi, f] at hu₁ hu₂ heq
      have hsq : u₁ ^ 2 = u₂ ^ 2 := by
        have := congrArg (· * r ^ 2) heq
        simpa [div_mul_cancel₀ _ (sq_pos_of_pos hrpos).ne'] using this
      nlinarith
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Set.Ioi 0) u := fun u _ => by
      have h := ((hasDerivAt_pow 2 u).div_const (r ^ 2)).hasDerivWithinAt (s := Set.Ioi 0)
      have hval : ((2 : ℕ) : ℝ) * u ^ (2 - 1) / r ^ 2 = f' u := by simp only [f']; norm_num
      exact hval ▸ h
    rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
    have hrew : ∀ u ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal |f' u| * ENNReal.ofReal (r ^ 2 * Real.exp (-(f u) * r ^ 2) * (Real.sqrt (f u))⁻¹) =
          ENNReal.ofReal (2 * r * Real.exp (-u ^ 2)) := by
      intro u hu
      simp only [Set.mem_Ioi] at hu
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      have hf'p : 0 < f' u := by simp only [f']; positivity
      rw [abs_of_pos hf'p]
      have hsq : Real.sqrt (u ^ 2 / r ^ 2) = u / r := by
        rw [Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu.le, Real.sqrt_sq hrpos.le]
      have harg : -(u ^ 2 / r ^ 2) * r ^ 2 = -u ^ 2 := by field_simp [hrpos.ne']
      simp only [f, f', hsq, harg]
      field_simp [hu.ne', hrpos.ne']
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hrew]
    have hint_g : IntegrableOn (fun u : ℝ => 2 * r * Real.exp (-u ^ 2)) (Set.Ioi 0) volume := by
      have h1 : Integrable (fun u : ℝ => Real.exp (-1 * u ^ 2)) volume := integrable_exp_neg_mul_sq zero_lt_one
      have h2 : (fun u : ℝ => 2 * r * Real.exp (-u ^ 2)) = fun u => (2 * r) * Real.exp (-1 * u ^ 2) := by
        ext u; congr 2; ring
      rw [h2]; exact (h1.const_mul (2 * r)).integrableOn
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ fun _ => by positivity)]
    congr 1
    rw [integral_const_mul]
    have hgauss := integral_gaussian_Ioi (1 : ℝ)
    simp only [neg_mul, one_mul, div_one] at hgauss
    rw [hgauss]; ring
  -- 3) Wallis substitution: ∫⁻ t in Ioi 0, ofReal(((√(1+2t))^(n+2))⁻¹ * (√t)⁻¹) = ofReal(√2 * ∫ θ in 0..π/2, cos θ ^ n)
  have hwallis_t : ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (((Real.sqrt (1 + 2 * t)) ^ (n + 2))⁻¹ * (Real.sqrt t)⁻¹) =
      ENNReal.ofReal (Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ n) := by
    let φ : ℝ → ℝ := fun θ => Real.tan θ ^ 2 / 2
    let φ' : ℝ → ℝ := fun θ => Real.tan θ / Real.cos θ ^ 2
    let I := Set.Ioo (0 : ℝ) (Real.pi / 2)
    have hcos_pos : ∀ θ ∈ I, 0 < Real.cos θ := fun θ hθ =>
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hsin_pos : ∀ θ ∈ I, 0 < Real.sin θ := fun θ hθ =>
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have htan_pos : ∀ θ ∈ I, 0 < Real.tan θ := fun θ hθ => by
      rw [Real.tan_eq_sin_div_cos]; exact div_pos (hsin_pos θ hθ) (hcos_pos θ hθ)
    have himg : φ '' I = Set.Ioi (0 : ℝ) := by
      ext t; simp only [Set.mem_image, Set.mem_Ioi, φ, I, Set.mem_Ioo]
      constructor
      · rintro ⟨θ, hθ, rfl⟩; have := htan_pos θ hθ; positivity
      · intro ht
        refine ⟨Real.arctan (Real.sqrt (2 * t)),
          ⟨Real.arctan_pos.mpr (Real.sqrt_pos.mpr (by linarith)), Real.arctan_lt_pi_div_two _⟩, ?_⟩
        rw [Real.tan_arctan, Real.sq_sqrt (by linarith)]; ring
    have hinj : Set.InjOn φ I := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      simp only [φ] at heq
      have ht1 := htan_pos θ₁ hθ₁
      have ht2 := htan_pos θ₂ hθ₂
      have htan_eq : Real.tan θ₁ = Real.tan θ₂ := by nlinarith
      exact Real.strictMonoOn_tan.injOn
        ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩
        ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩ htan_eq
    have hderiv : ∀ θ ∈ I, HasDerivWithinAt φ (φ' θ) I θ := fun θ hθ => by
      have hc := (hcos_pos θ hθ).ne'
      have ht := Real.hasDerivAt_tan hc
      have hsq := (ht.pow 2).div_const 2
      have hval : ((2 : ℕ) : ℝ) * Real.tan θ ^ (2 - 1) * (1 / Real.cos θ ^ 2) / 2 = φ' θ := by
        simp only [φ']; norm_num; field_simp [hc]
      exact (hval ▸ hsq).hasDerivWithinAt
    rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
    have hrew : ∀ θ ∈ I,
        ENNReal.ofReal |φ' θ| * ENNReal.ofReal (((Real.sqrt (1 + 2 * φ θ)) ^ (n + 2))⁻¹ * (Real.sqrt (φ θ))⁻¹) =
          ENNReal.ofReal (Real.sqrt 2 * Real.cos θ ^ n) := by
      intro θ hθ
      have hc := hcos_pos θ hθ
      have ht := htan_pos θ hθ
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      have hφ'p : 0 < φ' θ := by simp only [φ']; positivity
      rw [abs_of_pos hφ'p]
      have h1tan : 1 + 2 * φ θ = (Real.cos θ ^ 2)⁻¹ := by
        simp only [φ, Real.tan_eq_sin_div_cos]
        have hsc := Real.sin_sq_add_cos_sq θ
        field_simp [hc.ne']; linarith
      have hsq1 : Real.sqrt (1 + 2 * φ θ) = (Real.cos θ)⁻¹ := by
        rw [h1tan, Real.sqrt_inv, Real.sqrt_sq hc.le]
      have hsq2 : Real.sqrt (φ θ) = Real.tan θ / Real.sqrt 2 := by
        simp only [φ]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ht.le]
      rw [hsq1, hsq2]
      simp only [φ', inv_pow, inv_inv]
      have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hpow : Real.cos θ ^ (n + 2) = Real.cos θ ^ n * Real.cos θ ^ 2 := by ring
      rw [hpow]; field_simp [hc.ne', ht.ne', hsq2_ne]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hrew]
    have hint_cos : IntegrableOn (fun θ : ℝ => Real.sqrt 2 * Real.cos θ ^ n) I volume :=
      ((Real.continuous_cos.pow n).const_mul (Real.sqrt 2)).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_cos
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun θ hθ =>
        mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (hcos_pos θ hθ).le n)))]
    congr 1
    rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
  -- 4) Tonelli on (stdGaussPi (Fin n)) × (volume.restrict (Ioi 0)):
  let G : (Fin n → ℝ) × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (S p.1 * Real.exp (-p.2 * S p.1) * (Real.sqrt p.2)⁻¹)
  have hG_meas : Measurable G := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hS_m : Measurable (fun p : (Fin n → ℝ) × ℝ => S p.1) :=
      (continuous_finset_sum Finset.univ fun i _ => ((continuous_apply i).comp continuous_fst).pow 2).measurable
    exact (hS_m.mul (Real.continuous_exp.measurable.comp (continuous_snd.measurable.neg.mul hS_m))).mul
      ((Real.continuous_sqrt.measurable.comp continuous_snd.measurable).inv)
  have htonelli : ∫⁻ x : Fin n → ℝ, (∫⁻ t in Set.Ioi (0 : ℝ), G (x, t)) ∂(stdGaussPi (Fin n)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), (∫⁻ x : Fin n → ℝ, G (x, t) ∂(stdGaussPi (Fin n))) := by
    rw [← MeasureTheory.lintegral_prod _ hG_meas.aemeasurable,
        MeasureTheory.lintegral_prod_symm _ hG_meas.aemeasurable]
  have hLHS : ∫⁻ x : Fin n → ℝ, (∫⁻ t in Set.Ioi (0 : ℝ), G (x, t)) ∂(stdGaussPi (Fin n)) =
      ENNReal.ofReal (Real.sqrt Real.pi * ∫ x : Fin n → ℝ, ‖WithLp.toLp 2 x‖ ∂(stdGaussPi (Fin n))) := by
    have hpt : ∀ x : Fin n → ℝ, ∫⁻ t in Set.Ioi (0 : ℝ), G (x, t) =
        ENNReal.ofReal (Real.sqrt Real.pi * ‖WithLp.toLp 2 x‖) := fun x => by
      simp only [G, hS_eq x]
      exact hinner_t ‖WithLp.toLp 2 x‖ (norm_nonneg _)
    simp_rw [hpt]
    have hint_n : Integrable (fun x : Fin n → ℝ => Real.sqrt Real.pi * ‖WithLp.toLp 2 x‖) (stdGaussPi (Fin n)) := by
      have hsq : Integrable (fun x : Fin n → ℝ => ‖WithLp.toLp 2 x‖ ^ 2) (stdGaussPi (Fin n)) := by
        have heq : (fun x : Fin n → ℝ => ‖WithLp.toLp 2 x‖ ^ 2) = fun x => ∑ i : Fin n, (x i) ^ 2 := by
          ext x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [heq]; exact integrable_finset_sum Finset.univ fun i _ => integrable_sq_coord_stdGaussPi i
      exact (((integrable_const (1 : ℝ)).add hsq).mono' (continuous_norm.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          simp only [Pi.add_apply, Function.comp_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          nlinarith [norm_nonneg (WithLp.toLp 2 x), sq_nonneg (‖WithLp.toLp 2 x‖ - 1)])).const_mul _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ => by positivity),
        integral_const_mul]
  have hRHS : ∫⁻ t in Set.Ioi (0 : ℝ), (∫⁻ x : Fin n → ℝ, G (x, t) ∂(stdGaussPi (Fin n))) =
      ENNReal.ofReal ((n : ℝ) * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ n) := by
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        ∫⁻ x : Fin n → ℝ, G (x, t) ∂(stdGaussPi (Fin n)) =
          ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (((Real.sqrt (1 + 2 * t)) ^ (n + 2))⁻¹ * (Real.sqrt t)⁻¹) := by
      intro t ht
      simp only [Set.mem_Ioi] at ht
      have hint_x : Integrable (fun x : Fin n → ℝ => S x * Real.exp (-t * S x) * (Real.sqrt t)⁻¹) (stdGaussPi (Fin n)) := by
        have hSint : Integrable S (stdGaussPi (Fin n)) :=
          integrable_finset_sum Finset.univ fun i _ => integrable_sq_coord_stdGaussPi i
        refine (hSint.mul_const (Real.sqrt t)⁻¹).mono'
          (((continuous_finset_sum Finset.univ fun i _ => (continuous_apply i).pow 2).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum Finset.univ fun i _ => (continuous_apply i).pow 2)))).mul
            continuous_const).aestronglyMeasurable
          (ae_of_all _ fun x => by
            have hSnn : 0 ≤ S x := Finset.sum_nonneg fun _ _ => sq_nonneg _
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hexp1 : Real.exp (-t * S x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hSnn hexp1) (inv_nonneg.mpr (Real.sqrt_nonneg t)))
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_x
            (ae_of_all _ fun x => mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le) (inv_nonneg.mpr (Real.sqrt_nonneg _))),
          integral_mul_const, hinner_x t ht, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hpt,
        MeasureTheory.lintegral_const_mul _ (by fun_prop), hwallis_t,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1; ring
  rw [hLHS, hRHS] at htonelli
  have hcos_nn : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ n := by
    refine intervalIntegral.integral_nonneg (by positivity) fun θ hθ => ?_
    exact pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩) n
  have heq := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
    (by positivity)).mp htonelli
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.sqrt_div zero_le_two]
  have := congrArg (fun v => v / Real.sqrt Real.pi) heq
  field_simp [hpi_ne] at this ⊢
  linarith

private lemma expected_norm_diff_ge_sqrt_diff {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    Real.sqrt m - Real.sqrt k ≤
      (∫ h : Fin m → ℝ, ‖WithLp.toLp 2 h‖ ∂(stdGaussPi (Fin m))) -
        (∫ g : Fin k → ℝ, ‖WithLp.toLp 2 g‖ ∂(stdGaussPi (Fin k))) := by
  let a : ℕ → ℝ := fun n => ∫ x : Fin n → ℝ, ‖WithLp.toLp 2 x‖ ∂(stdGaussPi (Fin n))
  let W : ℕ → ℝ := fun n => ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ n
  have ha_eq : ∀ n : ℕ, 0 < n → a n = Real.sqrt (2 / Real.pi) * (n : ℝ) * W n :=
    fun n hn => expected_norm_stdGaussPi_eq_wallis hn
  have hW_rec : ∀ n : ℕ, W (n + 2) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * W n := fun n => by
    simp only [W, integral_cos_pow, Real.cos_pi_div_two, Real.sin_zero, zero_pow (Nat.succ_ne_zero n),
      zero_mul, mul_zero, sub_self, zero_div, zero_add]
  have ha_rec : ∀ n : ℕ, 0 < n → a (n + 2) = ((n : ℝ) + 1) / (n : ℝ) * a n := fun n hn => by
    rw [ha_eq (n + 2) (by omega), ha_eq n hn, hW_rec n]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn2_ne : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hn_ne, hn2_ne]
  have hW1 : W 1 = 1 := by
    simp [W, integral_cos]
  have hW2 : W 2 = Real.pi / 4 := by
    have h0 : W 0 = Real.pi / 2 := by simp [W]
    have h2 := hW_rec 0
    rw [h0] at h2; norm_num at h2; linarith
  have ha1 : a 1 = Real.sqrt (2 / Real.pi) := by rw [ha_eq 1 zero_lt_one, hW1]; simp
  have ha2 : a 2 = Real.sqrt (Real.pi / 2) := by
    rw [ha_eq 2 (by omega), hW2, Real.sqrt_div zero_le_two, Real.sqrt_div Real.pi_pos.le]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsqp : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hpne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [h2ne, hpne]; norm_num; nlinarith [hsq2, hsqp]
  have ha_prod : ∀ n : ℕ, 0 < n → a n * a (n + 1) = (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ d ih =>
      rcases d with _ | d
      · rw [ha1, ha2, ← Real.sqrt_mul (by positivity)]
        have : (2 : ℝ) / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_pos.ne']
        rw [this, Real.sqrt_one]; norm_num
      · have hprev := ih (Nat.succ_pos d)
        have hstep := ha_rec (d + 1) (Nat.succ_pos d)
        have hne : (d + 1 : ℝ) ≠ 0 := by positivity
        calc a (d + 2) * a (d + 3) = a (d + 2) * ((((d + 1 : ℕ) : ℝ) + 1) / ((d + 1 : ℕ) : ℝ) * a (d + 1)) := by
              rw [hstep]
          _ = (((d + 1 : ℕ) : ℝ) + 1) / ((d + 1 : ℕ) : ℝ) * (a (d + 1) * a (d + 2)) := by ring
          _ = (((d + 1 : ℕ) : ℝ) + 1) / ((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) := by rw [hprev]
          _ = ((d + 2 : ℕ) : ℝ) := by push_cast; field_simp [hne]; ring
  have ha_pos : ∀ n : ℕ, 0 < n → 0 < a n := fun n hn => by
    have h1 := ha_prod n hn
    have hnn1 : 0 ≤ a n := integral_nonneg fun _ => norm_nonneg _
    have hnn2 : 0 ≤ a (n + 1) := integral_nonneg fun _ => norm_nonneg _
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    by_contra hle; push Not at hle
    have h0 : a n = 0 := le_antisymm hle hnn1
    rw [h0, zero_mul] at h1; linarith
  -- Upper bound a n ^ 2 ≤ n - 1/2 + 3/(16 n) for all n ≥ 1 via monotonicity of a_n^2 / g(n):
  let g : ℝ → ℝ := fun x => x - 1 / 2 + 3 / (16 * x)
  have hg_pos : ∀ x : ℝ, 1 ≤ x → 0 < g x := fun x hx => by
    simp only [g]; have : 0 < 3 / (16 * x) := by positivity
    linarith
  have ha_sq_le : ∀ n : ℕ, 0 < n → a n ^ 2 ≤ g n := by
    intro n hn
    have hmono_step : ∀ m : ℕ, 0 < m → a m ^ 2 / g (m : ℝ) ≤ a (m + 2) ^ 2 / g ((m + 2 : ℕ) : ℝ) := by
      intro m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hgm : 0 < g (m : ℝ) := hg_pos m hm1
      have hgm2 : 0 < g ((m + 2 : ℕ) : ℝ) := hg_pos ((m + 2 : ℕ) : ℝ) (by push_cast; linarith)
      rw [ha_rec m hm, mul_pow, div_pow, div_le_div_iff₀ hgm hgm2]
      have hnum : ((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 2 * a m ^ 2 * g (m : ℝ) - a m ^ 2 * g ((m + 2 : ℕ) : ℝ) ≥ 0 := by
        have hfactor : ((m : ℝ) + 1) ^ 2 / (m : ℝ) ^ 2 * a m ^ 2 * g (m : ℝ) - a m ^ 2 * g ((m + 2 : ℕ) : ℝ) =
            a m ^ 2 / (m : ℝ) ^ 2 * (((m : ℝ) + 1) ^ 2 * g (m : ℝ) - (m : ℝ) ^ 2 * g ((m + 2 : ℕ) : ℝ)) := by
          field_simp [(by positivity : (m : ℝ) ≠ 0)]
        rw [hfactor]
        refine mul_nonneg (by positivity) ?_
        have hdiff : ((m : ℝ) + 1) ^ 2 * g (m : ℝ) - (m : ℝ) ^ 2 * g ((m + 2 : ℕ) : ℝ) =
            (4 * (m : ℝ) ^ 2 - (m : ℝ) + 6) / (16 * (m : ℝ) * ((m : ℝ) + 2)) := by
          simp only [g]; push_cast; field_simp [(by positivity : (m : ℝ) ≠ 0), (by positivity : (m : ℝ) + 2 ≠ 0)]; ring
        rw [hdiff]
        exact div_nonneg (by nlinarith) (by positivity)
      linarith
    have hchain : ∀ k : ℕ, a n ^ 2 / g (n : ℝ) ≤ a (n + 2 * k) ^ 2 / g ((n + 2 * k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have heq : n + 2 * (k + 1) = (n + 2 * k) + 2 := by omega
        rw [heq]; exact le_trans ih (hmono_step (n + 2 * k) (by omega))
    have hupper : ∀ k : ℕ, a n ^ 2 / g (n : ℝ) ≤ ((n + 2 * k : ℕ) : ℝ) / g ((n + 2 * k : ℕ) : ℝ) := fun k => by
      have h1 := hchain k
      have h2 : a (n + 2 * k) ^ 2 ≤ ((n + 2 * k : ℕ) : ℝ) := by
        have hle := expected_norm_stdGaussPi_le_sqrt (n + 2 * k)
        have hnn : 0 ≤ a (n + 2 * k) := integral_nonneg fun _ => norm_nonneg _
        have hsq := Real.sq_sqrt (Nat.cast_nonneg (n + 2 * k))
        nlinarith
      have hge1 : (1 : ℝ) ≤ ((n + 2 * k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 * k by omega)
      exact le_trans h1 (div_le_div_of_nonneg_right h2 (hg_pos _ hge1).le)
    have htend : Tendsto (fun k : ℕ => ((n + 2 * k : ℕ) : ℝ) / g ((n + 2 * k : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hrew : ∀ k : ℕ, ((n + 2 * k : ℕ) : ℝ) / g ((n + 2 * k : ℕ) : ℝ) =
          (1 - 1 / (2 * ((n + 2 * k : ℕ) : ℝ)) + 3 / (16 * ((n + 2 * k : ℕ) : ℝ) ^ 2))⁻¹ := fun k => by
        have hpos : (0 : ℝ) < ((n + 2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        simp only [g]; field_simp [hpos.ne']
      simp_rw [hrew]
      have hx : Tendsto (fun k : ℕ => ((n + 2 * k : ℕ) : ℝ)) atTop atTop := by
        have h1 : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        refine tendsto_atTop_mono (fun k => ?_) h1
        exact_mod_cast (by omega : k ≤ n + 2 * k)
      have h1 : Tendsto (fun k : ℕ => 1 / (2 * ((n + 2 * k : ℕ) : ℝ))) atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero.comp hx).const_mul (2⁻¹ : ℝ)
        rw [mul_zero] at h
        exact h.congr fun k => by simp only [Function.comp_apply, one_div, mul_inv]
      have h2 : Tendsto (fun k : ℕ => 3 / (16 * ((n + 2 * k : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun k : ℕ => ((n + 2 * k : ℕ) : ℝ) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hx
        have h := (tendsto_inv_atTop_zero.comp hsq).const_mul (3 / 16 : ℝ)
        rw [mul_zero] at h
        exact h.congr fun k => by simp only [Function.comp_apply]; ring
      have hden : Tendsto (fun k : ℕ => 1 - 1 / (2 * ((n + 2 * k : ℕ) : ℝ)) +
          3 / (16 * ((n + 2 * k : ℕ) : ℝ) ^ 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub h1).add h2
      simpa using hden.inv₀ one_ne_zero
    have hle1 : a n ^ 2 / g n ≤ 1 := ge_of_tendsto htend (Eventually.of_forall hupper)
    exact (div_le_one (hg_pos n (by exact_mod_cast hn))).mp hle1
  -- Step inequality: √(n+1) - √n ≤ a(n+1) - a(n) for all n ≥ 1!
  have hstep : ∀ n : ℕ, 0 < n → Real.sqrt (n + 1 : ℕ) - Real.sqrt n ≤ a (n + 1) - a n := by
    intro n hn
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
    · -- n = 1: √2 - 1 ≤ √(π/2) - √(2/π)
      rw [ha1, ha2]
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have h1 : (1.25 : ℝ) < Real.sqrt (Real.pi / 2) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      have h2 : Real.sqrt (2 / Real.pi) < 0.8 := by
        rw [Real.sqrt_lt' (by norm_num)]
        rw [div_lt_iff₀ Real.pi_pos]; linarith
      have h3 : Real.sqrt 2 < 1.42 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_ofNat, Nat.cast_one, Real.sqrt_one]
      linarith
    · -- n ≥ 2:
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hgn : a n ^ 2 ≤ g n := ha_sq_le n hn
      have hsum_sq : 4 * (n : ℝ) + 7 / 4 ≤ (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) ^ 2 := by
        have hsq1 : Real.sqrt (n + 1 : ℕ) ^ 2 = (n : ℝ) + 1 := by push_cast; exact Real.sq_sqrt (by positivity)
        have hsq2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        have hprod : (n : ℝ) + 3 / 8 ≤ Real.sqrt (n + 1 : ℕ) * Real.sqrt n := by
          rw [← Real.sqrt_mul (by positivity)]
          rw [Real.le_sqrt (by positivity) (by positivity)]
          push_cast; nlinarith
        nlinarith [hsq1, hsq2, hprod]
      have hRHS_ge : g n ≤ (1 / 2 - 3 / (16 * (n : ℝ))) ^ 2 * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) ^ 2 := by
        have hc_nn : 0 ≤ (1 / 2 - 3 / (16 * (n : ℝ))) ^ 2 := sq_nonneg _
        have hpoly : g n ≤ (1 / 2 - 3 / (16 * (n : ℝ))) ^ 2 * (4 * (n : ℝ) + 7 / 4) := by
          have hdiff : (1 / 2 - 3 / (16 * (n : ℝ))) ^ 2 * (4 * (n : ℝ) + 7 / 4) - g n =
              (192 * (n : ℝ) ^ 2 - 384 * (n : ℝ) + 63) / (1024 * (n : ℝ) ^ 2) := by
            simp only [g]; field_simp [hn_pos.ne']; ring
          have hpos : 0 ≤ (192 * (n : ℝ) ^ 2 - 384 * (n : ℝ) + 63) / (1024 * (n : ℝ) ^ 2) := by
            refine div_nonneg ?_ (by positivity); nlinarith
          linarith
        exact le_trans hpoly (mul_le_mul_of_nonneg_left hsum_sq hc_nn)
      have ha_le : a n ≤ (1 / 2 - 3 / (16 * (n : ℝ))) * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) := by
        have hc_pos : 0 ≤ 1 / 2 - 3 / (16 * (n : ℝ)) := by
          rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
        have hsq : a n ^ 2 ≤ ((1 / 2 - 3 / (16 * (n : ℝ))) * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n)) ^ 2 := by
          rw [mul_pow]; exact le_trans hgn hRHS_ge
        exact le_of_sq_le_sq hsq (mul_nonneg hc_pos (by positivity))
      have hdiff_pos : 0 < Real.sqrt (n + 1 : ℕ) - Real.sqrt n := by
        rw [sub_pos]; exact Real.sqrt_lt_sqrt (Nat.cast_nonneg n) (by exact_mod_cast Nat.lt_succ_self n)
      have hconj : (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n) = 1 := by
        have hsq1 : Real.sqrt (n + 1 : ℕ) ^ 2 = (n : ℝ) + 1 := by push_cast; exact Real.sq_sqrt (by positivity)
        have hsq2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      have hmul : (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) * a n ≤ (n : ℝ) - a n ^ 2 := by
        calc (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) * a n
            ≤ (Real.sqrt (n + 1 : ℕ) - Real.sqrt n) *
                ((1 / 2 - 3 / (16 * (n : ℝ))) * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n)) :=
              mul_le_mul_of_nonneg_left ha_le hdiff_pos.le
          _ = (1 / 2 - 3 / (16 * (n : ℝ))) *
                ((Real.sqrt (n + 1 : ℕ) - Real.sqrt n) * (Real.sqrt (n + 1 : ℕ) + Real.sqrt n)) := by ring
          _ = 1 / 2 - 3 / (16 * (n : ℝ)) := by rw [hconj, mul_one]
          _ = (n : ℝ) - g n := by simp only [g]; ring
          _ ≤ (n : ℝ) - a n ^ 2 := by linarith
      have hap : 0 < a n := ha_pos n hn
      have hprod := ha_prod n hn
      have hdiv := (le_div_iff₀ hap).mpr hmul
      have hrhs : ((n : ℝ) - a n ^ 2) / a n = a (n + 1) - a n := by
        field_simp [hap.ne']; linarith
      linarith
  -- Induction on m ≥ k:
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := hstep (k + d) (by omega)
    have hcast : k + (d + 1) = (k + d) + 1 := by omega
    rw [hcast]
    linarith

private lemma gordon_smin_ge_sqrt_sub {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    Real.sqrt m - Real.sqrt k ≤
      ∫ B : Fin k × Fin m → ℝ, smin (Matrix.of fun i j => B (i, j)) ∂(stdGaussPi (Fin k × Fin m)) :=
  le_trans (expected_norm_diff_ge_sqrt_diff hk hkm)
    (gordon_smin_ge_diff_expected_norm hk (lt_of_lt_of_le hk hkm))

/-! ### Part 6: Small-Ball Bound for Square and Wide Gaussian Matrices -/

private lemma gaussian_linear_comb_law {k : ℕ} (w : Fin k → ℝ) :
    (stdGaussPi (Fin k)).map (fun x : Fin k → ℝ => ∑ l : Fin k, w l * x l) =
      gaussianReal 0 ⟨∑ l : Fin k, w l ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ := by
  induction k with
  | zero =>
    have h0 : (fun _ : Fin 0 → ℝ => ∑ l : Fin 0, w l * (0 : ℝ)) = fun _ => 0 := rfl
    have hfun : (fun x : Fin 0 → ℝ => ∑ l : Fin 0, w l * x l) = fun _ => 0 := by ext x; simp
    letI : IsProbabilityMeasure (stdGaussPi (Fin 0)) := isProbabilityMeasure_stdGaussPi (Fin 0)
    rw [hfun, Measure.map_const, measure_univ, one_smul]
    have hv : (⟨∑ l : Fin 0, w l ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ : ℝ≥0) = (0 : ℝ≥0) :=
      Subtype.ext (by simp)
    rw [hv, gaussianReal_zero_var]
  | succ k ih =>
    let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
      { toFun := fun x => (x 0, fun j => x j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => by ext <;> simp
        measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply j.succ)
        measurable_invFun := measurable_pi_lambda _ fun i =>
          Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i }
    have hmp : MeasurePreserving e (stdGaussPi (Fin (k + 1))) ((gaussianReal 0 1).prod (stdGaussPi (Fin k))) := by
      have hsymm : MeasurePreserving e.symm ((gaussianReal 0 1).prod (stdGaussPi (Fin k))) (stdGaussPi (Fin (k + 1))) := by
        refine ⟨e.symm.measurable, ?_⟩
        unfold stdGaussPi
        refine (Measure.pi_eq fun s hs => ?_).symm
        rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
        have hpre : e.symm ⁻¹' Set.univ.pi s = s 0 ×ˢ Set.univ.pi (fun j : Fin k => s j.succ) := by
          ext ⟨a, y⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, e,
            MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
          constructor
          · intro h; exact ⟨by simpa using h 0, fun j => by simpa using h j.succ⟩
          · rintro ⟨h0, h1⟩ i; refine Fin.cases ?_ (fun j => ?_) i
            · simpa using h0
            · simpa using h1 j
        rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]
      exact hsymm.symm
    letI : IsProbabilityMeasure (stdGaussPi (Fin k)) := isProbabilityMeasure_stdGaussPi (Fin k)
    let f : (Fin (k + 1) → ℝ) → ℝ := fun x => ∑ l : Fin (k + 1), w l * x l
    let g1 : ℝ × (Fin k → ℝ) → ℝ := fun p => w 0 * p.1
    let g2 : ℝ × (Fin k → ℝ) → ℝ := fun p => ∑ j : Fin k, w j.succ * p.2 j
    have hcomp : f ∘ e.symm = g1 + g2 := by
      ext ⟨a, y⟩
      change ∑ l : Fin (k + 1), w l * e.symm (a, y) l = w 0 * a + ∑ j : Fin k, w j.succ * y j
      simp [e, Fin.sum_univ_succ]
    have hind : IndepFun g1 g2 ((gaussianReal 0 1).prod (stdGaussPi (Fin k))) :=
      indepFun_prod₀ (measurable_const_mul (w 0)).aemeasurable
        (Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (measurable_pi_apply j)).aemeasurable
    have hlaw1 : ((gaussianReal 0 1).prod (stdGaussPi (Fin k))).map g1 =
        gaussianReal 0 ⟨w 0 ^ 2, sq_nonneg _⟩ := by
      have hc : g1 = (fun a => w 0 * a) ∘ Prod.fst := rfl
      rw [hc, ← Measure.map_map (measurable_const_mul (w 0)) measurable_fst, Measure.map_fst_prod]
      simp only [measure_univ, one_smul]
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · exact Subtype.ext (by simp)
    have hlaw2 : ((gaussianReal 0 1).prod (stdGaussPi (Fin k))).map g2 =
        gaussianReal 0 ⟨∑ j : Fin k, w j.succ ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ := by
      have hc : g2 = (fun y : Fin k → ℝ => ∑ j : Fin k, w j.succ * y j) ∘ Prod.snd := rfl
      have hm2 : Measurable (fun y : Fin k → ℝ => ∑ j : Fin k, w j.succ * y j) :=
        Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (measurable_pi_apply j)
      rw [hc, ← Measure.map_map hm2 measurable_snd, Measure.map_snd_prod]
      simp only [measure_univ, one_smul]
      exact ih (fun j => w j.succ)
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind hlaw1 hlaw2
    have hmf : Measurable f := Finset.measurable_sum Finset.univ fun l _ => measurable_const.mul (measurable_pi_apply l)
    calc (stdGaussPi (Fin (k + 1))).map f
        = (((gaussianReal 0 1).prod (stdGaussPi (Fin k))).map e.symm).map f := by rw [hmp.symm.map_eq]
      _ = ((gaussianReal 0 1).prod (stdGaussPi (Fin k))).map (f ∘ e.symm) :=
          Measure.map_map hmf e.symm.measurable
      _ = gaussianReal (0 + 0) (⟨w 0 ^ 2, sq_nonneg _⟩ + ⟨∑ j : Fin k, w j.succ ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩) := by
          rw [hcomp, hadd]
      _ = gaussianReal 0 ⟨∑ l : Fin (k + 1), w l ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ := by
          congr 1
          · ring
          · exact Subtype.ext (by
              change w 0 ^ 2 + ∑ j : Fin k, w j.succ ^ 2 = ∑ l : Fin (k + 1), w l ^ 2
              rw [Fin.sum_univ_succ])

private lemma gaussian_abs_lt_le {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1) {z : ℝ | |z| < a} ≤ ENNReal.ofReal a := by
  have hset : {z : ℝ | |z| < a} = Set.Ioo (-a) a := by ext z; simp [abs_lt]
  rw [hset, gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioo]
  have hpdf_le : ∀ z : ℝ, gaussianPDF 0 1 z ≤ ENNReal.ofReal (1 / 2) := fun z => by
    rw [gaussianPDF, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have h1 : Real.exp (-(z ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
    have h2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_three]
    have h3 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ zero_lt_two h2
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / 2 := by linarith
  calc ∫⁻ z in Set.Ioo (-a) a, gaussianPDF 0 1 z
      ≤ ∫⁻ _z in Set.Ioo (-a) a, ENNReal.ofReal (1 / 2) := setLIntegral_mono' measurableSet_Ioo fun z _ => hpdf_le z
    _ = ENNReal.ofReal (1 / 2) * volume (Set.Ioo (-a) a) := setLIntegral_const _ _
    _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (a - -a) := by rw [Real.volume_Ioo]
    _ = ENNReal.ofReal a := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma gaussian_singleton_zero {v : NNReal} (hv : v ≠ 0) :
    (gaussianReal 0 v) ({0} : Set ℝ) = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton 0)]
  rw [setLIntegral_measure_zero _ _ (by simp)]

private lemma gaussian_det_zero_prob (k : ℕ) :
    (stdGaussPi (Fin k × Fin k)) {B : Fin k × Fin k → ℝ | (Matrix.of fun i j => B (i, j)).det = 0} = 0 := by
  induction k with
  | zero =>
    have h0 : {B : Fin 0 × Fin 0 → ℝ | (Matrix.of fun i j => B (i, j)).det = 0} = ∅ := by
      ext B; simp
    rw [h0, measure_empty]
  | succ k ih =>
    -- Split row 0 from rows 1..k:
    let E : (Fin (k + 1) × Fin (k + 1) → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) × (Fin k × Fin (k + 1) → ℝ) :=
      { toFun := fun B => (fun j => B (0, j), fun p => B (p.1.succ, p.2))
        invFun := fun q p => Fin.cases (q.1 p.2) (fun i' => q.2 (i', p.2)) p.1
        left_inv := fun B => by ext ⟨i, j⟩; refine Fin.cases ?_ (fun i' => ?_) i <;> simp
        right_inv := fun ⟨r, rest⟩ => by ext j <;> simp
        measurable_toFun := (measurable_pi_lambda _ fun j => measurable_pi_apply (0, j)).prodMk
          (measurable_pi_lambda _ fun p => measurable_pi_apply (p.1.succ, p.2))
        measurable_invFun := measurable_pi_lambda _ fun ⟨i, j⟩ => by
          refine Fin.cases ?_ (fun i' => ?_) i
          · exact (measurable_pi_apply j).comp measurable_fst
          · exact (measurable_pi_apply (i', j)).comp measurable_snd }
    have hmpE : MeasurePreserving E (stdGaussPi (Fin (k + 1) × Fin (k + 1)))
        ((stdGaussPi (Fin (k + 1))).prod (stdGaussPi (Fin k × Fin (k + 1)))) := by
      have hsymm : MeasurePreserving E.symm
          ((stdGaussPi (Fin (k + 1))).prod (stdGaussPi (Fin k × Fin (k + 1))))
          (stdGaussPi (Fin (k + 1) × Fin (k + 1))) := by
        refine ⟨E.symm.measurable, ?_⟩
        unfold stdGaussPi
        refine (Measure.pi_eq fun s hs => ?_).symm
        rw [Measure.map_apply E.symm.measurable (MeasurableSet.univ_pi hs)]
        have hpre : E.symm ⁻¹' Set.univ.pi s =
            (Set.univ.pi fun j : Fin (k + 1) => s (0, j)) ×ˢ
            (Set.univ.pi fun p : Fin k × Fin (k + 1) => s (p.1.succ, p.2)) := by
          ext ⟨r, rest⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, E,
            MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
          constructor
          · intro h; exact ⟨fun j => by simpa using h (0, j), fun p => by simpa using h (p.1.succ, p.2)⟩
          · rintro ⟨h0, h1⟩ ⟨i, j⟩; refine Fin.cases ?_ (fun i' => ?_) i
            · simpa using h0 j
            · simpa using h1 (i', j)
        rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
        conv_lhs => rw [Fintype.prod_prod_type]
        conv_rhs => rw [Fintype.prod_prod_type, Fin.prod_univ_succ]
      exact hsymm.symm
    letI : IsProbabilityMeasure (stdGaussPi (Fin (k + 1))) := isProbabilityMeasure_stdGaussPi (Fin (k + 1))
    letI : IsProbabilityMeasure (stdGaussPi (Fin k × Fin (k + 1))) := isProbabilityMeasure_stdGaussPi (Fin k × Fin (k + 1))
    -- Cofactor vector v(rest) along row 0:
    let v : (Fin k × Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ := fun rest j =>
      (-1 : ℝ) ^ (j : ℕ) * (Matrix.of fun (a : Fin k) (b : Fin k) => rest (a, j.succAbove b)).det
    have hdet_eq : ∀ (r : Fin (k + 1) → ℝ) (rest : Fin k × Fin (k + 1) → ℝ),
        (Matrix.of fun i j => E.symm (r, rest) (i, j)).det = ∑ j : Fin (k + 1), v rest j * r j := by
      intro r rest
      rw [Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub : (Matrix.of fun i l => E.symm (r, rest) (i, l)).submatrix Fin.succ j.succAbove =
          Matrix.of fun (a : Fin k) (b : Fin k) => rest (a, j.succAbove b) := by
        ext a b; simp [E]
      have h0 : E.symm (r, rest) (0, j) = r j := rfl
      rw [hsub]; simp only [v, Matrix.of_apply, h0]
      ring
    -- Minor (0, 0) vanishes with probability 0 by IH:
    have hminor0 : (stdGaussPi (Fin k × Fin (k + 1))) {rest | v rest 0 = 0} = 0 := by
      let proj : (Fin k × Fin (k + 1) → ℝ) → (Fin k × Fin k → ℝ) := fun rest p => rest (p.1, p.2.succ)
      have hmp_p : MeasurePreserving proj (stdGaussPi (Fin k × Fin (k + 1))) (stdGaussPi (Fin k × Fin k)) :=
        measurePreserving_comp_inj_stdGaussPi (fun p : Fin k × Fin k => (p.1, p.2.succ))
          fun p₁ p₂ h => Prod.ext (congrArg (Prod.fst : Fin k × Fin (k + 1) → Fin k) h)
            (Fin.succ_injective _ (congrArg (Prod.snd : Fin k × Fin (k + 1) → Fin (k + 1)) h))
      have hset : {rest : Fin k × Fin (k + 1) → ℝ | v rest 0 = 0} =
          proj ⁻¹' {M : Fin k × Fin k → ℝ | (Matrix.of fun a b => M (a, b)).det = 0} := by
        ext rest
        simp only [Set.mem_setOf_eq, Set.mem_preimage, v, Fin.val_zero, pow_zero, one_mul, proj]
        rfl
      have hmeas_M : MeasurableSet {M : Fin k × Fin k → ℝ | (Matrix.of fun a b => M (a, b)).det = 0} := by
        have hc : Continuous (fun M : Fin k × Fin k → ℝ => (Matrix.of fun a b => M (a, b)).det) := by
          simp only [Matrix.det_apply]
          exact continuous_finset_sum Finset.univ fun σ _ =>
            (continuous_finset_prod Finset.univ fun i _ => continuous_apply (σ i, i)).const_smul _
        exact isClosed_singleton.preimage hc |>.measurableSet
      rw [hset, hmp_p.measure_preimage hmeas_M.nullMeasurableSet, ih]
    -- Measure of {det = 0} via Fubini on E:
    have hdet_cont : Continuous (fun B : Fin (k + 1) × Fin (k + 1) → ℝ => (Matrix.of fun i j => B (i, j)).det) := by
      simp only [Matrix.det_apply]
      exact continuous_finset_sum Finset.univ fun σ _ =>
        (continuous_finset_prod Finset.univ fun i _ => continuous_apply (σ i, i)).const_smul _
    have hmeas_det : MeasurableSet {B : Fin (k + 1) × Fin (k + 1) → ℝ | (Matrix.of fun i j => B (i, j)).det = 0} :=
      (isClosed_singleton.preimage hdet_cont).measurableSet
    have hpre_eq : E.symm ⁻¹' {B | (Matrix.of fun i j => B (i, j)).det = 0} =
        {q : (Fin (k + 1) → ℝ) × (Fin k × Fin (k + 1) → ℝ) | ∑ j : Fin (k + 1), v q.2 j * q.1 j = 0} := by
      ext ⟨r, rest⟩; simp only [Set.mem_preimage, Set.mem_setOf_eq, hdet_eq]
    have hmeas_q : MeasurableSet {q : (Fin (k + 1) → ℝ) × (Fin k × Fin (k + 1) → ℝ) | ∑ j : Fin (k + 1), v q.2 j * q.1 j = 0} := by
      rw [← hpre_eq]; exact E.symm.measurable hmeas_det
    rw [← hmpE.symm.measure_preimage hmeas_det.nullMeasurableSet, hpre_eq,
        Measure.prod_apply_symm hmeas_q]
    have hae_zero : ∀ᵐ rest ∂(stdGaussPi (Fin k × Fin (k + 1))),
        (stdGaussPi (Fin (k + 1))) ((fun r : Fin (k + 1) → ℝ => (r, rest)) ⁻¹'
          {q : (Fin (k + 1) → ℝ) × (Fin k × Fin (k + 1) → ℝ) | ∑ j : Fin (k + 1), v q.2 j * q.1 j = 0}) = 0 := by
      have hae_ne : ∀ᵐ rest ∂(stdGaussPi (Fin k × Fin (k + 1))), v rest 0 ≠ 0 := by
        rw [ae_iff]; simpa using hminor0
      filter_upwards [hae_ne] with rest hne
      have hv_pos : 0 < ∑ j : Fin (k + 1), v rest j ^ 2 :=
        Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _, sq_pos_of_ne_zero hne⟩
      have hv_ne : (⟨∑ j : Fin (k + 1), v rest j ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ : NNReal) ≠ 0 :=
        fun h => hv_pos.ne' (congrArg NNReal.toReal h)
      have hlaw := gaussian_linear_comb_law (v rest)
      have hmeas_sum : Measurable (fun r : Fin (k + 1) → ℝ => ∑ j : Fin (k + 1), v rest j * r j) :=
        Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul (measurable_pi_apply j)
      have h1 : (stdGaussPi (Fin (k + 1))) ((fun r : Fin (k + 1) → ℝ => (r, rest)) ⁻¹'
            {q : (Fin (k + 1) → ℝ) × (Fin k × Fin (k + 1) → ℝ) | ∑ j : Fin (k + 1), v q.2 j * q.1 j = 0}) =
          ((stdGaussPi (Fin (k + 1))).map (fun r => ∑ j : Fin (k + 1), v rest j * r j)) {0} := by
        rw [Measure.map_apply hmeas_sum (measurableSet_singleton 0)]; rfl
      rw [h1, hlaw, gaussian_singleton_zero hv_ne]
    rw [lintegral_congr_ae hae_zero, lintegral_zero]

set_option maxHeartbeats 600000 in
private lemma small_ball_smin_square {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 < s) :
    ((stdGaussPi (Fin k × Fin k)) {B : Fin k × Fin k → ℝ |
        smin (Matrix.of fun i j => B (i, j)) < s}).toReal ≤ (k : ℝ) * Real.sqrt k * s := by
  letI : IsProbabilityMeasure (stdGaussPi (Fin k × Fin k)) := isProbabilityMeasure_stdGaussPi (Fin k × Fin k)
  let cof : Fin k → Mat k k → Fin k → ℝ := fun i B l => (B.updateRow i (Pi.single l 1)).det
  have hcof_dot : ∀ (i : Fin k) (B : Mat k k) (r : Fin k → ℝ),
      ∑ l : Fin k, r l * cof i B l = (B.updateRow i r).det := by
    intro i B r
    have hr : r = ∑ l : Fin k, r l • Pi.single l (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hr]
    have hmap := (Matrix.detRowAlternating (n := Fin k) (R := ℝ)).map_update_sum Finset.univ i (fun l => r l • Pi.single l 1) B
    change _ = Matrix.detRowAlternating (Function.update B i (∑ l : Fin k, r l • Pi.single l 1))
    rw [hmap]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (Matrix.det_updateRow_smul B i (r l) (Pi.single l 1)).symm
  have hcof_self : ∀ (i : Fin k) (B : Mat k k), ∑ l : Fin k, B i l * cof i B l = B.det := fun i B => by
    rw [hcof_dot i B (B i), Matrix.updateRow_eq_self]
  have hcof_orth : ∀ (i j : Fin k), j ≠ i → ∀ (B : Mat k k), ∑ l : Fin k, B j l * cof i B l = 0 := by
    intro i j hji B
    rw [hcof_dot i B (B j)]
    refine Matrix.det_zero_of_row_eq hji ?_
    simp [Matrix.updateRow_self, Matrix.updateRow_ne hji]
  have hcof_eq_of_other : ∀ (i : Fin k) (B₁ B₂ : Mat k k),
      (∀ j : Fin k, j ≠ i → B₁ j = B₂ j) → cof i B₁ = cof i B₂ := by
    intro i B₁ B₂ h
    ext l; simp only [cof]
    congr 1; ext j m
    by_cases hji : j = i
    · subst hji; simp [Matrix.updateRow_self]
    · simp only [Matrix.updateRow_ne hji]; exact congrFun (h j hji) m
  -- Inclusion into {det = 0} ∪ ⋃ i, {cof i ≠ 0 ∧ |⟨row i, cof i / ‖cof i‖⟩| < √k * s}:
  let E_det : Set (Fin k × Fin k → ℝ) := {B | (Matrix.of fun i j => B (i, j)).det = 0}
  let E_i : Fin k → Set (Fin k × Fin k → ℝ) := fun i =>
    {B | let M : Mat k k := Matrix.of fun a b => B (a, b)
         cof i M ≠ 0 ∧ |∑ l : Fin k, M i l * (cof i M l / norm₂ (cof i M))| < Real.sqrt k * s}
  have hsub : {B : Fin k × Fin k → ℝ | smin (Matrix.of fun a b => B (a, b)) < s} ⊆
      E_det ∪ ⋃ i : Fin k, E_i i := by
    intro B hB
    set M : Mat k k := Matrix.of fun a b => B (a, b)
    by_cases hdet : M.det = 0
    · exact Or.inl hdet
    · right
      -- Pick u on unit sphere with ‖Mᵀ u‖ < s:
      have hS_ne : {r : ℝ | ∃ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 ∧
          r = ‖Matrix.toEuclideanLin M.transpose u‖}.Nonempty :=
        ⟨‖Matrix.toEuclideanLin M.transpose (WithLp.toLp 2 (Pi.single ⟨0, hk⟩ 1))‖,
          WithLp.toLp 2 (Pi.single ⟨0, hk⟩ 1), by simp, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, hMu⟩ := exists_lt_of_csInf_lt hS_ne hB
      -- Pick i with (u i)^2 ≥ 1 / k:
      have hu_sq : ∑ i : Fin k, (u i) ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq u; rw [hu] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
      have hex_i : ∃ i : Fin k, (1 : ℝ) / (k : ℝ) ≤ (u i) ^ 2 := by
        by_contra hall; push Not at hall
        have hlt : ∑ i : Fin k, (u i) ^ 2 < ∑ _i : Fin k, (1 : ℝ) / (k : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i _ => hall i
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div] at hlt
        rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')] at hlt
        linarith
      obtain ⟨i, hi_sq⟩ := hex_i
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have hcof_ne : cof i M ≠ 0 := by
        intro h0
        have := hcof_self i M
        simp [h0] at this
        exact hdet this.symm
      have hnorm_pos : 0 < norm₂ (cof i M) := by
        rw [norm₂_eq_norm_toLp]
        exact norm_pos_iff.mpr (fun h0 => hcof_ne (by ext l; exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v.ofLp l) h0))
      let w : Fin k → ℝ := fun l => cof i M l / norm₂ (cof i M)
      have hw_norm : ‖WithLp.toLp 2 w‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, w, div_pow, ← Finset.sum_div,
            ← norm₂_sq, div_self (sq_pos_of_pos hnorm_pos).ne']
        nlinarith [norm_nonneg (WithLp.toLp 2 w)]
      have hinner : ⟪Matrix.toEuclideanLin M.transpose u, WithLp.toLp 2 w⟫ =
          u i * ∑ l : Fin k, M i l * w l := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Matrix.toEuclideanLin_apply, Matrix.mulVec, Matrix.transpose_apply,
          WithLp.ofLp_toLp, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hterm : ∀ j : Fin k, ∑ l : Fin k, w l * (M j l * u.ofLp j) =
            if j = i then u i * ∑ l : Fin k, M i l * w l else 0 := by
          intro j
          have hpull : ∑ l : Fin k, w l * (M j l * u.ofLp j) = u j * ((norm₂ (cof i M))⁻¹ * ∑ l : Fin k, M j l * cof i M l) := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by simp only [w]; ring
          by_cases hji : j = i
          · subst hji; simp only [if_true, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by simp only [w]; ring
          · simp only [hji, if_false]; rw [hpull, hcof_orth i j hji M, mul_zero, mul_zero]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [Finset.mul_sum]
      have hcs : |u i| * |∑ l : Fin k, M i l * w l| < s := by
        have h1 := abs_real_inner_le_norm (Matrix.toEuclideanLin M.transpose u) (WithLp.toLp 2 w)
        rw [hinner, abs_mul, hw_norm, mul_one] at h1
        exact lt_of_le_of_lt h1 hMu
      have hui_ge : (Real.sqrt k)⁻¹ ≤ |u i| := by
        have hsq : ((Real.sqrt k)⁻¹) ^ 2 ≤ |u i| ^ 2 := by
          rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg k), sq_abs, ← one_div]; exact hi_sq
        exact le_of_sq_le_sq hsq (abs_nonneg _)
      have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
      refine ⟨hcof_ne, ?_⟩
      have h1 : (Real.sqrt k)⁻¹ * |∑ l : Fin k, M i l * w l| < s :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hui_ge (abs_nonneg _)) hcs
      have h2 := mul_lt_mul_of_pos_left h1 hsqrt_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at h2
  -- Bound measure of each E_i by ENNReal.ofReal (√k * s) via Fubini separating row i:
  have hmeas_Ei : ∀ i : Fin k, (stdGaussPi (Fin k × Fin k)) (E_i i) ≤ ENNReal.ofReal (Real.sqrt k * s) := by
    intro i
    let E : (Fin k × Fin k → ℝ) ≃ᵐ (Fin k → ℝ) × ({j : Fin k // j ≠ i} × Fin k → ℝ) :=
      { toFun := fun B => (fun l => B (i, l), fun p => B (p.1.1, p.2))
        invFun := fun q p => if h : p.1 = i then q.1 p.2 else q.2 (⟨p.1, h⟩, p.2)
        left_inv := fun B => by ext ⟨a, b⟩; by_cases h : a = i <;> simp [h]
        right_inv := fun ⟨r, rest⟩ => Prod.ext (funext fun l => by simp) (funext fun p => by simp [p.1.2])
        measurable_toFun := (measurable_pi_lambda _ fun l => measurable_pi_apply (i, l)).prodMk
          (measurable_pi_lambda _ fun p => measurable_pi_apply (p.1.1, p.2))
        measurable_invFun := measurable_pi_lambda _ fun p => by
          change Measurable fun q : (Fin k → ℝ) × ({j : Fin k // j ≠ i} × Fin k → ℝ) =>
            if h' : p.1 = i then q.1 p.2 else q.2 ((⟨p.1, h'⟩ : {j : Fin k // j ≠ i}), p.2)
          by_cases h : p.1 = i
          · have heq : (fun q : (Fin k → ℝ) × ({j : Fin k // j ≠ i} × Fin k → ℝ) =>
                if h' : p.1 = i then q.1 p.2 else q.2 ((⟨p.1, h'⟩ : {j : Fin k // j ≠ i}), p.2)) = fun q => q.1 p.2 :=
              funext fun q => dif_pos h
            rw [heq]; exact (measurable_pi_apply p.2).comp measurable_fst
          · have heq : (fun q : (Fin k → ℝ) × ({j : Fin k // j ≠ i} × Fin k → ℝ) =>
                if h' : p.1 = i then q.1 p.2 else q.2 ((⟨p.1, h'⟩ : {j : Fin k // j ≠ i}), p.2)) =
                fun q => q.2 ((⟨p.1, h⟩ : {j : Fin k // j ≠ i}), p.2) :=
              funext fun q => dif_neg h
            rw [heq]; exact (measurable_pi_apply ((⟨p.1, h⟩ : {j : Fin k // j ≠ i}), p.2)).comp measurable_snd }
    have hmpE : MeasurePreserving E (stdGaussPi (Fin k × Fin k))
        ((stdGaussPi (Fin k)).prod (stdGaussPi ({j : Fin k // j ≠ i} × Fin k))) := by
      have hsymm : MeasurePreserving E.symm
          ((stdGaussPi (Fin k)).prod (stdGaussPi ({j : Fin k // j ≠ i} × Fin k)))
          (stdGaussPi (Fin k × Fin k)) := by
        refine ⟨E.symm.measurable, ?_⟩
        unfold stdGaussPi
        refine (Measure.pi_eq fun t ht => ?_).symm
        rw [Measure.map_apply E.symm.measurable (MeasurableSet.univ_pi ht)]
        have hpre : E.symm ⁻¹' Set.univ.pi t =
            (Set.univ.pi fun l : Fin k => t (i, l)) ×ˢ
            (Set.univ.pi fun p : {j : Fin k // j ≠ i} × Fin k => t (p.1.1, p.2)) := by
          ext ⟨r, rest⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, E,
            MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
          constructor
          · intro h; exact ⟨fun l => by simpa using h (i, l), fun p => by simpa [p.1.2] using h (p.1.1, p.2)⟩
          · rintro ⟨h0, h1⟩ ⟨a, b⟩; by_cases hai : a = i
            · subst hai; simpa using h0 b
            · simpa [hai] using h1 (⟨a, hai⟩, b)
        rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
        conv_lhs => rw [Fintype.prod_prod_type]
        conv_rhs => rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        refine Finset.prod_bij (fun (a : {j : Fin k // j ≠ i}) _ => a.1)
          (fun a _ => Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
          (fun a₁ _ a₂ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      exact hsymm.symm
    let μ_rest : Measure ({j : Fin k // j ≠ i} × Fin k → ℝ) := stdGaussPi ({j : Fin k // j ≠ i} × Fin k)
    have hprob_k : IsProbabilityMeasure (stdGaussPi (Fin k)) := isProbabilityMeasure_stdGaussPi (Fin k)
    have hprob_r : IsProbabilityMeasure μ_rest := isProbabilityMeasure_stdGaussPi ({j : Fin k // j ≠ i} × Fin k)
    have hfin_r : IsFiniteMeasure μ_rest := ⟨by rw [hprob_r.measure_univ]; exact ENNReal.one_lt_top⟩
    have hsig_r : SigmaFinite μ_rest := @MeasureTheory.IsFiniteMeasure.toSigmaFinite _ _ μ_rest hfin_r
    have hsf_r : SFinite μ_rest := by
      haveI : SigmaFinite μ_rest := hsig_r
      infer_instance
    let cof_rest : ({j : Fin k // j ≠ i} × Fin k → ℝ) → Fin k → ℝ := fun rest =>
      cof i (Matrix.of fun a b => E.symm (0, rest) (a, b))
    have hcof_indep : ∀ r rest, cof i (Matrix.of fun a b => E.symm (r, rest) (a, b)) = cof_rest rest := by
      intro r rest
      refine hcof_eq_of_other i _ _ fun j hji => ?_
      ext l; simp [E, hji]
    have hpre : E.symm ⁻¹' (E_i i) =
        {q : (Fin k → ℝ) × ({j : Fin k // j ≠ i} × Fin k → ℝ) |
          cof_rest q.2 ≠ 0 ∧ |∑ l : Fin k, q.1 l * (cof_rest q.2 l / norm₂ (cof_rest q.2))| < Real.sqrt k * s} := by
      ext ⟨r, rest⟩
      simp only [Set.mem_preimage, E_i, Set.mem_setOf_eq, hcof_indep r rest]
      have hr : ∀ l : Fin k, (Matrix.of fun a b => E.symm (r, rest) (a, b)) i l = r l := fun l => by simp [E]
      simp_rw [hr]
    -- Show E_i i is measurable:
    have hcof_cont : ∀ l : Fin k, Continuous (fun B : Fin k × Fin k → ℝ => cof i (Matrix.of fun a b => B (a, b)) l) := fun l => by
      simp only [cof, Matrix.det_apply]
      refine continuous_finset_sum Finset.univ fun σ _ => (continuous_finset_prod Finset.univ fun j _ => ?_).const_smul _
      by_cases hji : σ j = i
      · simp only [Matrix.updateRow_apply, hji, if_true]; exact continuous_const
      · simp only [Matrix.updateRow_apply, hji, if_false]; exact continuous_apply (σ j, j)
    have hnorm_cont : Continuous (fun B : Fin k × Fin k → ℝ => norm₂ (cof i (Matrix.of fun a b => B (a, b)))) :=
      Real.continuous_sqrt.comp (continuous_finset_sum Finset.univ fun l _ => (hcof_cont l).pow 2)
    have hmeas_ne : MeasurableSet {B : Fin k × Fin k → ℝ | cof i (Matrix.of fun a b => B (a, b)) ≠ 0} := by
      have heq : {B : Fin k × Fin k → ℝ | cof i (Matrix.of fun a b => B (a, b)) ≠ 0} =
          {B : Fin k × Fin k → ℝ | norm₂ (cof i (Matrix.of fun a b => B (a, b))) ≠ 0} := by
        ext B; simp only [Set.mem_setOf_eq, norm₂_eq_norm_toLp, ne_eq, norm_eq_zero]
        exact not_congr ⟨fun h => by ext l; exact congrFun h l,
          fun h => by ext l; exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v.ofLp l) h⟩
      rw [heq]; exact (isOpen_ne.preimage hnorm_cont).measurableSet
    have hmeas_lt : MeasurableSet {B : Fin k × Fin k → ℝ |
        |∑ l : Fin k, B (i, l) * (cof i (Matrix.of fun a b => B (a, b)) l / norm₂ (cof i (Matrix.of fun a b => B (a, b))))| < Real.sqrt k * s} := by
      have hm : Measurable (fun B : Fin k × Fin k → ℝ =>
          |∑ l : Fin k, B (i, l) * (cof i (Matrix.of fun a b => B (a, b)) l / norm₂ (cof i (Matrix.of fun a b => B (a, b))))|) :=
        (Finset.measurable_sum Finset.univ fun l _ =>
          (measurable_pi_apply (i, l)).mul ((hcof_cont l).measurable.div hnorm_cont.measurable)).abs
      exact hm measurableSet_Iio
    have hmeas_Ei_set : MeasurableSet (E_i i) := hmeas_ne.inter hmeas_lt
    have hmeas_pre : MeasurableSet (E.symm ⁻¹' (E_i i)) := E.symm.measurable hmeas_Ei_set
    haveI : IsProbabilityMeasure (stdGaussPi (Fin k)) := hprob_k
    haveI : IsProbabilityMeasure μ_rest := hprob_r
    haveI : SFinite μ_rest := hsf_r
    rw [← hmpE.symm.measure_preimage hmeas_Ei_set.nullMeasurableSet]
    change ((stdGaussPi (Fin k)).prod μ_rest) (E.symm ⁻¹' (E_i i)) ≤ ENNReal.ofReal (Real.sqrt k * s)
    rw [Measure.prod_apply_symm hmeas_pre]
    calc ∫⁻ rest, (stdGaussPi (Fin k)) ((fun r : Fin k → ℝ => (r, rest)) ⁻¹' (E.symm ⁻¹' (E_i i))) ∂μ_rest
        ≤ ∫⁻ _rest, ENNReal.ofReal (Real.sqrt k * s) ∂μ_rest := by
          refine lintegral_mono fun rest => ?_
          rw [hpre]
          by_cases h0 : cof_rest rest = 0
          · have hempty : ((fun r : Fin k → ℝ => (r, rest)) ⁻¹' {q : (Fin k → ℝ) × ({j : Fin k // j ≠ i} × Fin k → ℝ) |
                cof_rest q.2 ≠ 0 ∧
                |∑ l : Fin k, q.1 l * (cof_rest q.2 l / norm₂ (cof_rest q.2))| < Real.sqrt k * s}) = ∅ := by
              ext r; simp [h0]
            rw [hempty, measure_empty]; exact zero_le
          · let w : Fin k → ℝ := fun l => cof_rest rest l / norm₂ (cof_rest rest)
            have hnorm_pos : 0 < norm₂ (cof_rest rest) := by
              rw [norm₂_eq_norm_toLp]
              exact norm_pos_iff.mpr fun h => h0 (by ext l; exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v.ofLp l) h)
            have hw_sq : ∑ l : Fin k, w l ^ 2 = 1 := by
              simp only [w, div_pow, ← Finset.sum_div, ← norm₂_sq, div_self (sq_pos_of_pos hnorm_pos).ne']
            have hlaw := gaussian_linear_comb_law w
            have hv1 : (⟨∑ l : Fin k, w l ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ : ℝ≥0) = (1 : ℝ≥0) :=
              Subtype.ext (by simpa using hw_sq)
            rw [hv1] at hlaw
            have hmeas_sum : Measurable (fun r : Fin k → ℝ => ∑ l : Fin k, w l * r l) :=
              Finset.measurable_sum Finset.univ fun l _ => measurable_const.mul (measurable_pi_apply l)
            have hset_eq : ((fun r : Fin k → ℝ => (r, rest)) ⁻¹' {q : (Fin k → ℝ) × ({j : Fin k // j ≠ i} × Fin k → ℝ) |
                cof_rest q.2 ≠ 0 ∧
                |∑ l : Fin k, q.1 l * (cof_rest q.2 l / norm₂ (cof_rest q.2))| < Real.sqrt k * s}) =
                (fun r : Fin k → ℝ => ∑ l : Fin k, w l * r l) ⁻¹' {z : ℝ | |z| < Real.sqrt k * s} := by
              ext r; simp only [Set.mem_preimage, Set.mem_setOf_eq, h0, ne_eq, not_false_eq_true, true_and, w]
              have hsum : ∑ l : Fin k, r l * (cof_rest rest l / norm₂ (cof_rest rest)) =
                  ∑ l : Fin k, cof_rest rest l / norm₂ (cof_rest rest) * r l :=
                Finset.sum_congr rfl fun l _ => mul_comm _ _
              rw [hsum]
            have hmeas_abs : MeasurableSet {z : ℝ | |z| < Real.sqrt k * s} :=
              measurable_abs measurableSet_Iio
            rw [hset_eq, ← Measure.map_apply hmeas_sum hmeas_abs, hlaw]
            exact gaussian_abs_lt_le (by positivity)
      _ = ENNReal.ofReal (Real.sqrt k * s) := by simp
  have htot : (stdGaussPi (Fin k × Fin k)) {B | smin (Matrix.of fun i j => B (i, j)) < s} ≤
      ENNReal.ofReal ((k : ℝ) * Real.sqrt k * s) := by
    calc (stdGaussPi (Fin k × Fin k)) {B | smin (Matrix.of fun i j => B (i, j)) < s}
        ≤ (stdGaussPi (Fin k × Fin k)) (E_det ∪ ⋃ i : Fin k, E_i i) := measure_mono hsub
      _ ≤ (stdGaussPi (Fin k × Fin k)) E_det + (stdGaussPi (Fin k × Fin k)) (⋃ i : Fin k, E_i i) :=
          measure_union_le _ _
      _ ≤ 0 + ∑ i : Fin k, (stdGaussPi (Fin k × Fin k)) (E_i i) := by
          rw [gaussian_det_zero_prob k]; exact add_le_add le_rfl (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _i : Fin k, ENNReal.ofReal (Real.sqrt k * s) := by
          rw [zero_add]; exact Finset.sum_le_sum fun i _ => hmeas_Ei i
      _ = (k : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt k * s) := by simp
      _ = ENNReal.ofReal ((k : ℝ) * Real.sqrt k * s) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k), mul_assoc]
  calc ((stdGaussPi (Fin k × Fin k)) {B | smin (Matrix.of fun i j => B (i, j)) < s}).toReal
      ≤ (ENNReal.ofReal ((k : ℝ) * Real.sqrt k * s)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
    _ = (k : ℝ) * Real.sqrt k * s := ENNReal.toReal_ofReal (by positivity)

/-! ### Part 7: Assembly of Both Tail Bounds -/

private lemma smax_tail_bound {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ((gaussianMatrix k n) {A : Mat k n | Real.sqrt n + Real.sqrt k + t < smax A}).toReal ≤
      Real.exp (-(t ^ 2) / 2) := by
  letI : MeasurableSpace (Mat k n) := OMA.S_mo_218326.instMeasurableSpaceMat k n
  let g : (Fin k × Fin n → ℝ) → ℝ := fun G => smax (Matrix.of fun i j => G (i, j))
  have hlip : ∀ x y, |g x - g y| ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := fun x y => by
    have h1 := smax_lip (Matrix.of fun i j => x (i, j)) (Matrix.of fun i j => y (i, j))
    have h2 : Real.sqrt (∑ i : Fin k, ∑ j : Fin n, (x (i, j) - y (i, j)) ^ 2) =
        ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
      simp [Real.norm_eq_abs, sq_abs]
    simpa [g, h2] using h1
  have hmean : ∫ G, g G ∂(stdGaussPi (Fin k × Fin n)) ≤ Real.sqrt k + Real.sqrt n :=
    gordon_std_matrix hk hn
  have hsub : {G : Fin k × Fin n → ℝ | Real.sqrt n + Real.sqrt k + t < g G} ⊆
      {G : Fin k × Fin n → ℝ | t < g G - ∫ y, g y ∂(stdGaussPi (Fin k × Fin n))} :=
    fun G hG => by simp only [Set.mem_setOf_eq] at hG ⊢; linarith
  have hmp := measurePreserving_curry_stdGaussPi k n
  have hcont_g : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hcp : (0 : ℝ) < Real.sqrt (Fintype.card (Fin k × Fin n)) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by simp [hk, hn]))
    refine ⟨ε / Real.sqrt (Fintype.card (Fin k × Fin n)), div_pos hε hcp, fun y hy => ?_⟩
    rw [Real.dist_eq]
    calc |g y - g x| ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := hlip y x
      _ ≤ Real.sqrt (Fintype.card (Fin k × Fin n)) * dist y x := by
          have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤
              (Real.sqrt (Fintype.card (Fin k × Fin n)) * dist y x) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
            simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
            calc ∑ p : Fin k × Fin n, (y p - x p) ^ 2 ≤ ∑ _p : Fin k × Fin n, (dist y x) ^ 2 :=
                  Finset.sum_le_sum fun p _ => by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x p) 2
              _ = (Fintype.card (Fin k × Fin n) : ℝ) * (dist y x) ^ 2 := by simp
          exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
      _ < ε := by have := mul_lt_mul_of_pos_left hy hcp; rwa [mul_div_cancel₀ ε hcp.ne'] at this
  have hmeas : MeasurableSet {A : Mat k n | Real.sqrt n + Real.sqrt k + t < smax A} := by
    have hpre : {A : Mat k n | Real.sqrt n + Real.sqrt k + t < smax A} =
        (fun A : Mat k n => fun p : Fin k × Fin n => A p.1 p.2) ⁻¹' {G | Real.sqrt n + Real.sqrt k + t < g G} := rfl
    rw [hpre]
    have hm : Measurable (fun A : Mat k n => fun p : Fin k × Fin n => A p.1 p.2) :=
      measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    exact hm (isOpen_Ioi.preimage hcont_g).measurableSet
  have heq : (gaussianMatrix k n) {A : Mat k n | Real.sqrt n + Real.sqrt k + t < smax A} =
      (stdGaussPi (Fin k × Fin n)) {G | Real.sqrt n + Real.sqrt k + t < g G} := by
    rw [← hmp.measure_preimage hmeas.nullMeasurableSet]; rfl
  letI : IsProbabilityMeasure (stdGaussPi (Fin k × Fin n)) := isProbabilityMeasure_stdGaussPi (Fin k × Fin n)
  rw [heq]
  exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) (gaussian_tail_of_lip hlip ht)

private lemma smin_tail_bound {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) {s : ℝ} (hs : 0 < s) :
    ((gaussianMatrix k m) {B : Mat k m | smin B < Real.sqrt m - Real.sqrt k - s}).toReal ≤
      Real.exp (-(s ^ 2) / 2) := by
  letI : MeasurableSpace (Mat k m) := OMA.S_mo_218326.instMeasurableSpaceMat k m
  let h : (Fin k × Fin m → ℝ) → ℝ := fun G => -(smin (Matrix.of fun i j => G (i, j)))
  have hlip : ∀ x y, |h x - h y| ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := fun x y => by
    have h1 := smin_lip hk (Matrix.of fun i j => x (i, j)) (Matrix.of fun i j => y (i, j))
    have h2 : Real.sqrt (∑ i : Fin k, ∑ j : Fin m, (x (i, j) - y (i, j)) ^ 2) =
        ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
      simp [Real.norm_eq_abs, sq_abs]
    have habs : |h x - h y| = |smin (Matrix.of fun i j => x (i, j)) - smin (Matrix.of fun i j => y (i, j))| := by
      simp only [h]; rw [← abs_neg]; congr 1; ring
    rw [habs, ← h2]; exact h1
  have hmean : ∫ G, h G ∂(stdGaussPi (Fin k × Fin m)) ≤ -(Real.sqrt m - Real.sqrt k) := by
    simp only [h, integral_neg]
    linarith [gordon_smin_ge_sqrt_sub hk hkm]
  have hsub : {G : Fin k × Fin m → ℝ | smin (Matrix.of fun i j => G (i, j)) < Real.sqrt m - Real.sqrt k - s} ⊆
      {G : Fin k × Fin m → ℝ | s < h G - ∫ y, h y ∂(stdGaussPi (Fin k × Fin m))} :=
    fun G hG => by simp only [Set.mem_setOf_eq, h] at hG ⊢; linarith
  have hmp := measurePreserving_curry_stdGaussPi k m
  have hm : 0 < m := lt_of_lt_of_le hk hkm
  have hcont_h : Continuous h := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hcp : (0 : ℝ) < Real.sqrt (Fintype.card (Fin k × Fin m)) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by simp [hk, hm]))
    refine ⟨ε / Real.sqrt (Fintype.card (Fin k × Fin m)), div_pos hε hcp, fun y hy => ?_⟩
    rw [Real.dist_eq]
    calc |h y - h x| ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := hlip y x
      _ ≤ Real.sqrt (Fintype.card (Fin k × Fin m)) * dist y x := by
          have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤
              (Real.sqrt (Fintype.card (Fin k × Fin m)) * dist y x) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
            simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
            calc ∑ p : Fin k × Fin m, (y p - x p) ^ 2 ≤ ∑ _p : Fin k × Fin m, (dist y x) ^ 2 :=
                  Finset.sum_le_sum fun p _ => by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x p) 2
              _ = (Fintype.card (Fin k × Fin m) : ℝ) * (dist y x) ^ 2 := by simp
          exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
      _ < ε := by have := mul_lt_mul_of_pos_left hy hcp; rwa [mul_div_cancel₀ ε hcp.ne'] at this
  have hmeas : MeasurableSet {B : Mat k m | smin B < Real.sqrt m - Real.sqrt k - s} := by
    have hpre : {B : Mat k m | smin B < Real.sqrt m - Real.sqrt k - s} =
        (fun B : Mat k m => fun p : Fin k × Fin m => B p.1 p.2) ⁻¹' {G | -(Real.sqrt m - Real.sqrt k - s) < h G} := by
      ext B; simp only [Set.mem_setOf_eq, Set.mem_preimage, h, neg_lt_neg_iff]; rfl
    rw [hpre]
    have hmb : Measurable (fun B : Mat k m => fun p : Fin k × Fin m => B p.1 p.2) :=
      measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    exact hmb (isOpen_Ioi.preimage hcont_h).measurableSet
  have heq : (gaussianMatrix k m) {B : Mat k m | smin B < Real.sqrt m - Real.sqrt k - s} =
      (stdGaussPi (Fin k × Fin m)) {G | smin (Matrix.of fun i j => G (i, j)) < Real.sqrt m - Real.sqrt k - s} := by
    rw [← hmp.measure_preimage hmeas.nullMeasurableSet]; rfl
  letI : IsProbabilityMeasure (stdGaussPi (Fin k × Fin m)) := isProbabilityMeasure_stdGaussPi (Fin k × Fin m)
  rw [heq]
  exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)) (gaussian_tail_of_lip hlip hs)

private lemma smin_small_ball_bound {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m) {s : ℝ} (hs : 0 < s) :
    ((gaussianMatrix k m) {B : Mat k m | smin B < s}).toReal ≤ (k : ℝ) * Real.sqrt k * s := by
  letI : MeasurableSpace (Mat k m) := OMA.S_mo_218326.instMeasurableSpaceMat k m
  have hmp := measurePreserving_curry_stdGaussPi k m
  have hm : 0 < m := lt_of_lt_of_le hk hkm
  have hcont_smin : Continuous (fun G : Fin k × Fin m → ℝ => smin (Matrix.of fun i j => G (i, j))) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hcp : (0 : ℝ) < Real.sqrt (Fintype.card (Fin k × Fin m)) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by simp [hk, hm]))
    refine ⟨ε / Real.sqrt (Fintype.card (Fin k × Fin m)), div_pos hε hcp, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have h1 := smin_lip hk (Matrix.of fun i j => y (i, j)) (Matrix.of fun i j => x (i, j))
    have h2 : Real.sqrt (∑ i : Fin k, ∑ j : Fin m, (y (i, j) - x (i, j)) ^ 2) =
        ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]; simp [Real.norm_eq_abs, sq_abs]
    calc |smin (Matrix.of fun i j => y (i, j)) - smin (Matrix.of fun i j => x (i, j))|
        ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := h2 ▸ h1
      _ ≤ Real.sqrt (Fintype.card (Fin k × Fin m)) * dist y x := by
          have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤
              (Real.sqrt (Fintype.card (Fin k × Fin m)) * dist y x) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
            simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
            calc ∑ p : Fin k × Fin m, (y p - x p) ^ 2 ≤ ∑ _p : Fin k × Fin m, (dist y x) ^ 2 :=
                  Finset.sum_le_sum fun p _ => by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x p) 2
              _ = (Fintype.card (Fin k × Fin m) : ℝ) * (dist y x) ^ 2 := by simp
          exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
      _ < ε := by have := mul_lt_mul_of_pos_left hy hcp; rwa [mul_div_cancel₀ ε hcp.ne'] at this
  have hmeas : MeasurableSet {B : Mat k m | smin B < s} := by
    have hpre : {B : Mat k m | smin B < s} =
        (fun B : Mat k m => fun p : Fin k × Fin m => B p.1 p.2) ⁻¹' {G | smin (Matrix.of fun i j => G (i, j)) < s} := rfl
    rw [hpre]
    have hmb : Measurable (fun B : Mat k m => fun p : Fin k × Fin m => B p.1 p.2) :=
      measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    exact hmb (isOpen_Iio.preimage hcont_smin).measurableSet
  have heq : (gaussianMatrix k m) {B : Mat k m | smin B < s} =
      (stdGaussPi (Fin k × Fin m)) {G | smin (Matrix.of fun i j => G (i, j)) < s} := by
    rw [← hmp.measure_preimage hmeas.nullMeasurableSet]; rfl
  let f : Fin k × Fin k → Fin k × Fin m := fun p => (p.1, ⟨p.2.1, lt_of_lt_of_le p.2.2 hkm⟩)
  have hf : Function.Injective f := fun p₁ p₂ h =>
    Prod.ext (congrArg (Prod.fst : Fin k × Fin m → Fin k) h)
      (Fin.ext (by simpa [f] using congrArg (fun p : Fin k × Fin m => p.2.1) h))
  have hmp_sub := measurePreserving_comp_inj_stdGaussPi f hf
  have hcont_sq : Continuous (fun G : Fin k × Fin k → ℝ => smin (Matrix.of fun i j => G (i, j))) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hcp : (0 : ℝ) < Real.sqrt (Fintype.card (Fin k × Fin k)) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by simp [hk]))
    refine ⟨ε / Real.sqrt (Fintype.card (Fin k × Fin k)), div_pos hε hcp, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have h1 := smin_lip hk (Matrix.of fun i j => y (i, j)) (Matrix.of fun i j => x (i, j))
    have h2 : Real.sqrt (∑ i : Fin k, ∑ j : Fin k, (y (i, j) - x (i, j)) ^ 2) =
        ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]; simp [Real.norm_eq_abs, sq_abs]
    calc |smin (Matrix.of fun i j => y (i, j)) - smin (Matrix.of fun i j => x (i, j))|
        ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := h2 ▸ h1
      _ ≤ Real.sqrt (Fintype.card (Fin k × Fin k)) * dist y x := by
          have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤
              (Real.sqrt (Fintype.card (Fin k × Fin k)) * dist y x) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
            simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
            calc ∑ p : Fin k × Fin k, (y p - x p) ^ 2 ≤ ∑ _p : Fin k × Fin k, (dist y x) ^ 2 :=
                  Finset.sum_le_sum fun p _ => by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x p) 2
              _ = (Fintype.card (Fin k × Fin k) : ℝ) * (dist y x) ^ 2 := by simp
          exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
      _ < ε := by have := mul_lt_mul_of_pos_left hy hcp; rwa [mul_div_cancel₀ ε hcp.ne'] at this
  have hmeas_sq : MeasurableSet {G : Fin k × Fin k → ℝ | smin (Matrix.of fun i j => G (i, j)) < s} :=
    (isOpen_Iio.preimage hcont_sq).measurableSet
  have hsub : {G : Fin k × Fin m → ℝ | smin (Matrix.of fun i j => G (i, j)) < s} ⊆
      (fun (G : Fin k × Fin m → ℝ) (p : Fin k × Fin k) => G (f p)) ⁻¹'
        {G0 : Fin k × Fin k → ℝ | smin (Matrix.of fun i j => G0 (i, j)) < s} := fun G hG =>
    lt_of_le_of_lt (smin_subcols_le hk hkm (Matrix.of fun i j => G (i, j))) hG
  letI : IsProbabilityMeasure (stdGaussPi (Fin k × Fin m)) := isProbabilityMeasure_stdGaussPi (Fin k × Fin m)
  letI : IsProbabilityMeasure (stdGaussPi (Fin k × Fin k)) := isProbabilityMeasure_stdGaussPi (Fin k × Fin k)
  rw [heq]
  calc ((stdGaussPi (Fin k × Fin m)) {G | smin (Matrix.of fun i j => G (i, j)) < s}).toReal
      ≤ ((stdGaussPi (Fin k × Fin m)) ((fun G p => G (f p)) ⁻¹'
          {G0 | smin (Matrix.of fun i j => G0 (i, j)) < s})).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = ((stdGaussPi (Fin k × Fin k)) {G0 | smin (Matrix.of fun i j => G0 (i, j)) < s}).toReal := by
        rw [hmp_sub.measure_preimage hmeas_sq.nullMeasurableSet]
    _ ≤ (k : ℝ) * Real.sqrt k * s := small_ball_smin_square hk hs

private lemma probabilityGood_ge_of_tails {k n m : ℕ} (hk : 0 < k) {a b p q : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b)
    (hp : ((gaussianMatrix k n) {A : Mat k n | a < smax A}).toReal ≤ p)
    (hq : ((gaussianMatrix k m) {B : Mat k m | smin B < b}).toReal ≤ q)
    (hmeasA : @MeasurableSet (Mat k n) (OMA.S_mo_218326.instMeasurableSpaceMat k n) {A : Mat k n | a < smax A})
    (hmeasB : @MeasurableSet (Mat k m) (OMA.S_mo_218326.instMeasurableSpaceMat k m) {B : Mat k m | smin B < b}) :
    1 - q - p ≤ probabilityGood k n m (a / b) := by
  letI : MeasurableSpace (Mat k n) := OMA.S_mo_218326.instMeasurableSpaceMat k n
  letI : MeasurableSpace (Mat k m) := OMA.S_mo_218326.instMeasurableSpaceMat k m
  haveI : IsProbabilityMeasure (stdGaussPi (Fin k × Fin n)) := isProbabilityMeasure_stdGaussPi (Fin k × Fin n)
  haveI : IsProbabilityMeasure (stdGaussPi (Fin k × Fin m)) := isProbabilityMeasure_stdGaussPi (Fin k × Fin m)
  haveI : IsProbabilityMeasure (gaussianMatrix k n) := ⟨by
    have hmp := measurePreserving_curry_stdGaussPi k n
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  haveI : IsProbabilityMeasure (gaussianMatrix k m) := ⟨by
    have hmp := measurePreserving_curry_stdGaussPi k m
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  haveI : IsProbabilityMeasure ((gaussianMatrix k n).prod (gaussianMatrix k m)) := inferInstance
  let EA : Set (Mat k n) := {A | a < smax A}
  let EB : Set (Mat k m) := {B | smin B < b}
  have hsub : EAᶜ ×ˢ EBᶜ ⊆ {z : Mat k n × Mat k m | Good z.1 z.2 (a / b)} := by
    rintro ⟨A, B⟩ ⟨hA, hB⟩
    simp only [Set.mem_compl_iff, EA, EB, Set.mem_setOf_eq, not_lt] at hA hB
    exact good_of_smax_smin hk ha hb A B hA hB
  have hprod_le : (((gaussianMatrix k n).prod (gaussianMatrix k m)) (EAᶜ ×ˢ EBᶜ)).toReal ≤
      probabilityGood k n m (a / b) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  rw [Measure.prod_prod, ENNReal.toReal_mul] at hprod_le
  dsimp only [EA, EB] at hprod_le
  rw [prob_compl_eq_one_sub hmeasA, prob_compl_eq_one_sub hmeasB,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
      ENNReal.toReal_one] at hprod_le
  have hp0 : 0 ≤ ((gaussianMatrix k n) EA).toReal := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ ((gaussianMatrix k m) EB).toReal := ENNReal.toReal_nonneg
  nlinarith

end OMA_mo_218326

open OMA.S_mo_218326 OMA_mo_218326 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_218326.main := by
  letI : ∀ k n, MeasurableSpace (Mat k n) := OMA.S_mo_218326.instMeasurableSpaceMat
  constructor
  · intro k n m s t hk hkn hs ht hregime
    have hkm : k ≤ m := by
      have hlt : Real.sqrt k < Real.sqrt m := by linarith
      have hsq : (k : ℝ) < (m : ℝ) := by
        have h1 := Real.sq_sqrt (Nat.cast_nonneg k)
        have h2 := Real.sq_sqrt (Nat.cast_nonneg m)
        nlinarith [Real.sqrt_nonneg (k : ℝ), Real.sqrt_nonneg (m : ℝ)]
      exact_mod_cast hsq.le
    have hn : 0 < n := lt_of_lt_of_le hk hkn
    have hm : 0 < m := lt_of_lt_of_le hk hkm
    have ha : 0 ≤ Real.sqrt n + Real.sqrt k + t := by positivity
    have hb : 0 < Real.sqrt m - Real.sqrt k - s := by linarith
    have hmeasA : MeasurableSet {A : Mat k n | Real.sqrt n + Real.sqrt k + t < smax A} := by
      have hc : Continuous (fun G : Fin k × Fin n → ℝ => smax (Matrix.of fun i j => G (i, j))) := by
        rw [Metric.continuous_iff]; intro x ε hε
        have hcp : (0 : ℝ) < Real.sqrt (Fintype.card (Fin k × Fin n)) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by simp [hk, hn]))
        refine ⟨ε / Real.sqrt (Fintype.card (Fin k × Fin n)), div_pos hε hcp, fun y hy => ?_⟩
        rw [Real.dist_eq]
        have h1 := smax_lip (Matrix.of fun i j => y (i, j)) (Matrix.of fun i j => x (i, j))
        have h2 : Real.sqrt (∑ i : Fin k, ∑ j : Fin n, (y (i, j) - x (i, j)) ^ 2) =
            ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := by
          rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]; simp [Real.norm_eq_abs, sq_abs]
        calc |smax (Matrix.of fun i j => y (i, j)) - smax (Matrix.of fun i j => x (i, j))|
            ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := h2 ▸ h1
          _ ≤ Real.sqrt (Fintype.card (Fin k × Fin n)) * dist y x := by
              have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤
                  (Real.sqrt (Fintype.card (Fin k × Fin n)) * dist y x) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
                simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
                calc ∑ p : Fin k × Fin n, (y p - x p) ^ 2 ≤ ∑ _p : Fin k × Fin n, (dist y x) ^ 2 :=
                      Finset.sum_le_sum fun p _ => by
                        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x p) 2
                  _ = (Fintype.card (Fin k × Fin n) : ℝ) * (dist y x) ^ 2 := by simp
              exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
          _ < ε := by have := mul_lt_mul_of_pos_left hy hcp; rwa [mul_div_cancel₀ ε hcp.ne'] at this
      have hmb : Measurable (fun A : Mat k n => fun p : Fin k × Fin n => A p.1 p.2) :=
        measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      exact hmb (isOpen_Ioi.preimage hc).measurableSet
    have hmeasB : MeasurableSet {B : Mat k m | smin B < Real.sqrt m - Real.sqrt k - s} := by
      have hc : Continuous (fun G : Fin k × Fin m → ℝ => smin (Matrix.of fun i j => G (i, j))) := by
        rw [Metric.continuous_iff]; intro x ε hε
        have hcp : (0 : ℝ) < Real.sqrt (Fintype.card (Fin k × Fin m)) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by simp [hk, hm]))
        refine ⟨ε / Real.sqrt (Fintype.card (Fin k × Fin m)), div_pos hε hcp, fun y hy => ?_⟩
        rw [Real.dist_eq]
        have h1 := smin_lip hk (Matrix.of fun i j => y (i, j)) (Matrix.of fun i j => x (i, j))
        have h2 : Real.sqrt (∑ i : Fin k, ∑ j : Fin m, (y (i, j) - x (i, j)) ^ 2) =
            ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := by
          rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]; simp [Real.norm_eq_abs, sq_abs]
        calc |smin (Matrix.of fun i j => y (i, j)) - smin (Matrix.of fun i j => x (i, j))|
            ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := h2 ▸ h1
          _ ≤ Real.sqrt (Fintype.card (Fin k × Fin m)) * dist y x := by
              have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤
                  (Real.sqrt (Fintype.card (Fin k × Fin m)) * dist y x) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
                simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
                calc ∑ p : Fin k × Fin m, (y p - x p) ^ 2 ≤ ∑ _p : Fin k × Fin m, (dist y x) ^ 2 :=
                      Finset.sum_le_sum fun p _ => by
                        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x p) 2
                  _ = (Fintype.card (Fin k × Fin m) : ℝ) * (dist y x) ^ 2 := by simp
              exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
          _ < ε := by have := mul_lt_mul_of_pos_left hy hcp; rwa [mul_div_cancel₀ ε hcp.ne'] at this
      have hmb : Measurable (fun B : Mat k m => fun p : Fin k × Fin m => B p.1 p.2) :=
        measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      exact hmb (isOpen_Iio.preimage hc).measurableSet
    exact probabilityGood_ge_of_tails hk ha hb
      (smax_tail_bound hk hn ht) (smin_tail_bound hk hkm hs) hmeasA hmeasB
  · intro k n m s t hk hkn hkm hs ht
    have hn : 0 < n := lt_of_lt_of_le hk hkn
    have hm : 0 < m := lt_of_lt_of_le hk hkm
    have ha : 0 ≤ Real.sqrt n + Real.sqrt k + t := by positivity
    have hmeasA : MeasurableSet {A : Mat k n | Real.sqrt n + Real.sqrt k + t < smax A} := by
      have hc : Continuous (fun G : Fin k × Fin n → ℝ => smax (Matrix.of fun i j => G (i, j))) := by
        rw [Metric.continuous_iff]; intro x ε hε
        have hcp : (0 : ℝ) < Real.sqrt (Fintype.card (Fin k × Fin n)) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by simp [hk, hn]))
        refine ⟨ε / Real.sqrt (Fintype.card (Fin k × Fin n)), div_pos hε hcp, fun y hy => ?_⟩
        rw [Real.dist_eq]
        have h1 := smax_lip (Matrix.of fun i j => y (i, j)) (Matrix.of fun i j => x (i, j))
        have h2 : Real.sqrt (∑ i : Fin k, ∑ j : Fin n, (y (i, j) - x (i, j)) ^ 2) =
            ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := by
          rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]; simp [Real.norm_eq_abs, sq_abs]
        calc |smax (Matrix.of fun i j => y (i, j)) - smax (Matrix.of fun i j => x (i, j))|
            ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := h2 ▸ h1
          _ ≤ Real.sqrt (Fintype.card (Fin k × Fin n)) * dist y x := by
              have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤
                  (Real.sqrt (Fintype.card (Fin k × Fin n)) * dist y x) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
                simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
                calc ∑ p : Fin k × Fin n, (y p - x p) ^ 2 ≤ ∑ _p : Fin k × Fin n, (dist y x) ^ 2 :=
                      Finset.sum_le_sum fun p _ => by
                        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x p) 2
                  _ = (Fintype.card (Fin k × Fin n) : ℝ) * (dist y x) ^ 2 := by simp
              exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
          _ < ε := by have := mul_lt_mul_of_pos_left hy hcp; rwa [mul_div_cancel₀ ε hcp.ne'] at this
      have hmb : Measurable (fun A : Mat k n => fun p : Fin k × Fin n => A p.1 p.2) :=
        measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      exact hmb (isOpen_Ioi.preimage hc).measurableSet
    have hmeasB : MeasurableSet {B : Mat k m | smin B < s} := by
      have hc : Continuous (fun G : Fin k × Fin m → ℝ => smin (Matrix.of fun i j => G (i, j))) := by
        rw [Metric.continuous_iff]; intro x ε hε
        have hcp : (0 : ℝ) < Real.sqrt (Fintype.card (Fin k × Fin m)) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by simp [hk, hm]))
        refine ⟨ε / Real.sqrt (Fintype.card (Fin k × Fin m)), div_pos hε hcp, fun y hy => ?_⟩
        rw [Real.dist_eq]
        have h1 := smin_lip hk (Matrix.of fun i j => y (i, j)) (Matrix.of fun i j => x (i, j))
        have h2 : Real.sqrt (∑ i : Fin k, ∑ j : Fin m, (y (i, j) - x (i, j)) ^ 2) =
            ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := by
          rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]; simp [Real.norm_eq_abs, sq_abs]
        calc |smin (Matrix.of fun i j => y (i, j)) - smin (Matrix.of fun i j => x (i, j))|
            ≤ ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ := h2 ▸ h1
          _ ≤ Real.sqrt (Fintype.card (Fin k × Fin m)) * dist y x := by
              have hsq : ‖WithLp.toLp 2 y - WithLp.toLp 2 x‖ ^ 2 ≤
                  (Real.sqrt (Fintype.card (Fin k × Fin m)) * dist y x) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
                simp only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
                calc ∑ p : Fin k × Fin m, (y p - x p) ^ 2 ≤ ∑ _p : Fin k × Fin m, (dist y x) ^ 2 :=
                      Finset.sum_le_sum fun p _ => by
                        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.dist_eq] using dist_le_pi_dist y x p) 2
                  _ = (Fintype.card (Fin k × Fin m) : ℝ) * (dist y x) ^ 2 := by simp
              exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
          _ < ε := by have := mul_lt_mul_of_pos_left hy hcp; rwa [mul_div_cancel₀ ε hcp.ne'] at this
      have hmb : Measurable (fun B : Mat k m => fun p : Fin k × Fin m => B p.1 p.2) :=
        measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      exact hmb (isOpen_Iio.preimage hc).measurableSet
    exact probabilityGood_ge_of_tails hk ha hs
      (smax_tail_bound hk hn ht) (smin_small_ball_bound hk hkm hs) hmeasA hmeasB
