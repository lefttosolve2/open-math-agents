import OMAStatements.S_mo_152833

namespace OMA.P_mo_152833

open OMA.S_mo_152833

noncomputable section

private lemma matMul_assoc {r : ℕ} (A B C : Mat r) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext a b
  simp only [matMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

private lemma matMul_add {r : ℕ} (A B C : Mat r) :
    matMul A (B + C) = matMul A B + matMul A C := by
  funext a b
  simp only [matMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma add_matMul {r : ℕ} (A B C : Mat r) :
    matMul (A + B) C = matMul A C + matMul B C := by
  funext a b
  simp only [matMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma matMul_sub {r : ℕ} (A B C : Mat r) :
    matMul A (B - C) = matMul A B - matMul A C := by
  funext a b
  simp only [matMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma sub_matMul {r : ℕ} (A B C : Mat r) :
    matMul (A - B) C = matMul A C - matMul B C := by
  funext a b
  simp only [matMul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma matMul_neg {r : ℕ} (A B : Mat r) :
    matMul A (-B) = -matMul A B := by
  funext a b
  simp only [matMul, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma neg_matMul {r : ℕ} (A B : Mat r) :
    matMul (-A) B = -matMul A B := by
  funext a b
  simp only [matMul, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma matMul_smul_real {r : ℕ} (c : ℝ) (A B : Mat r) :
    matMul A (c • B) = c • matMul A B := by
  funext a b
  simp only [matMul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma smul_real_matMul {r : ℕ} (c : ℝ) (A B : Mat r) :
    matMul (c • A) B = c • matMul A B := by
  funext a b
  simp only [matMul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma matMul_smul_complex {r : ℕ} (c : ℂ) (A B : Mat r) :
    matMul A (c • B) = c • matMul A B := by
  funext a b
  simp only [matMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma smul_complex_matMul {r : ℕ} (c : ℂ) (A B : Mat r) :
    matMul (c • A) B = c • matMul A B := by
  funext a b
  simp only [matMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma matMul_id_left {r : ℕ} (A : Mat r) :
    matMul (matId r) A = A := by
  funext a b
  simp [matMul, matId]

private lemma matMul_id_right {r : ℕ} (A : Mat r) :
    matMul A (matId r) = A := by
  funext a b
  simp [matMul, matId]

private lemma matMul_unitary_cancel {r : ℕ} {U X : Mat r}
    (hU : matMul U (matConjTranspose U) = matId r) :
    matMul U (matMul (matConjTranspose U) X) = X := by
  rw [← matMul_assoc, hU, matMul_id_left]

private lemma matConjTranspose_involutive {r : ℕ} (A : Mat r) :
    matConjTranspose (matConjTranspose A) = A := by
  funext a b
  simp [matConjTranspose]

private lemma matConjTranspose_add {r : ℕ} (A B : Mat r) :
    matConjTranspose (A + B) = matConjTranspose A + matConjTranspose B := by
  funext a b
  simp [matConjTranspose]

private lemma matConjTranspose_sub {r : ℕ} (A B : Mat r) :
    matConjTranspose (A - B) = matConjTranspose A - matConjTranspose B := by
  funext a b
  simp [matConjTranspose]

private lemma matConjTranspose_neg {r : ℕ} (A : Mat r) :
    matConjTranspose (-A) = -matConjTranspose A := by
  funext a b
  simp [matConjTranspose]

private lemma matConjTranspose_smul_real {r : ℕ} (c : ℝ) (A : Mat r) :
    matConjTranspose (c • A) = c • matConjTranspose A := by
  funext a b
  simp [matConjTranspose, Complex.real_smul]

private lemma matConjTranspose_I_smul {r : ℕ} (A : Mat r) :
    matConjTranspose (Complex.I • A) = -(Complex.I • matConjTranspose A) := by
  funext a b
  simp [matConjTranspose]

private lemma matConjTranspose_mul {r : ℕ} (A B : Mat r) :
    matConjTranspose (matMul A B) = matMul (matConjTranspose B) (matConjTranspose A) := by
  funext a b
  simp only [matConjTranspose, matMul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

private lemma matMulLeftCLM_apply {r : ℕ} (M B : Mat r) :
    matMulLeftCLM M B = matMul M B := by
  funext a b
  simp [matMulLeftCLM, matMul]

private lemma matMulRightCLM_apply {r : ℕ} (M B : Mat r) :
    matMulRightCLM M B = matMul B M := by
  funext a b
  simp [matMulRightCLM, matMul]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

private def conjTCLM (r : ℕ) : Mat r →L[ℝ] Mat r :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.pi fun b =>
      Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) a).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) b))

private lemma conjTCLM_apply {r : ℕ} (A : Mat r) :
    conjTCLM r A = matConjTranspose A := by
  funext a b
  rfl

private lemma norm_matMul_le {r : ℕ} (A B : Mat r) :
    ‖matMul A B‖ ≤ (r : ℝ) * ‖A‖ * ‖B‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro a
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro b
  calc ‖∑ c : Fin r, A a c * B c b‖
      ≤ ∑ c : Fin r, ‖A a c * B c b‖ := norm_sum_le _ _
    _ = ∑ c : Fin r, ‖A a c‖ * ‖B c b‖ := by simp only [norm_mul]
    _ ≤ ∑ _c : Fin r, ‖A‖ * ‖B‖ := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)
        · exact (norm_le_pi_norm (A a) c).trans (norm_le_pi_norm A a)
        · exact (norm_le_pi_norm (B c) b).trans (norm_le_pi_norm B c)
    _ = (r : ℝ) * ‖A‖ * ‖B‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private def matMulLeftOp (r : ℕ) : Mat r →L[ℝ] (Mat r →L[ℝ] Mat r) :=
  LinearMap.mkContinuous
    { toFun := matMulLeftCLM
      map_add' := fun M N => by
        apply ContinuousLinearMap.ext; intro B
        simp only [add_apply, matMulLeftCLM_apply, add_matMul]
      map_smul' := fun c M => by
        apply ContinuousLinearMap.ext; intro B
        simp only [smul_apply, matMulLeftCLM_apply, smul_real_matMul, RingHom.id_apply] }
    (r : ℝ)
    (fun M => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B => by
      change ‖matMulLeftCLM M B‖ ≤ _
      rw [matMulLeftCLM_apply]
      exact norm_matMul_le M B)

private def matMulRightOp (r : ℕ) : Mat r →L[ℝ] (Mat r →L[ℝ] Mat r) :=
  LinearMap.mkContinuous
    { toFun := matMulRightCLM
      map_add' := fun M N => by
        apply ContinuousLinearMap.ext; intro B
        simp only [add_apply, matMulRightCLM_apply, matMul_add]
      map_smul' := fun c M => by
        apply ContinuousLinearMap.ext; intro B
        simp only [smul_apply, matMulRightCLM_apply, matMul_smul_real, RingHom.id_apply] }
    (r : ℝ)
    (fun M => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun B => by
      change ‖matMulRightCLM M B‖ ≤ _
      rw [matMulRightCLM_apply]
      calc ‖matMul B M‖ ≤ (r : ℝ) * ‖B‖ * ‖M‖ := norm_matMul_le B M
        _ = (r : ℝ) * ‖M‖ * ‖B‖ := by ring)

private lemma complexStruct_sq {n : ℕ} (v : RealCoord n) :
    complexStruct n (complexStruct n v) = -v := by
  rcases v with ⟨vx, vy⟩
  ext i <;> simp [complexStruct]

private lemma complexStruct_stdBasisVec_inl {n : ℕ} (j : Fin n) :
    complexStruct n (stdBasisVec n (Sum.inl j)) = stdBasisVec n (Sum.inr j) := by
  ext i <;> simp [complexStruct, stdBasisVec]

private lemma form10_apply {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) (v : RealCoord n) :
    form10 α v = (1 / 2 : ℝ) • α v - (1 / 2 : ℝ) • (Complex.I • α (complexStruct n v)) := by
  rfl

private lemma form01_apply {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) (v : RealCoord n) :
    form01 α v = (1 / 2 : ℝ) • α v + (1 / 2 : ℝ) • (Complex.I • α (complexStruct n v)) := by
  rfl

private lemma form10_add_form01 {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) (v : RealCoord n) :
    form10 α v + form01 α v = α v := by
  rw [form10_apply, form01_apply]
  funext a b
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private lemma form01_complexStruct {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) (v : RealCoord n) :
    form01 α (complexStruct n v) = -(Complex.I • form01 α v) := by
  rw [form01_apply, form01_apply, complexStruct_sq, map_neg]
  funext a b
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * α (complexStruct n v) a b * hI

private lemma form10_complexStruct {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) (v : RealCoord n) :
    form10 α (complexStruct n v) = Complex.I • form10 α v := by
  rw [form10_apply, form10_apply, complexStruct_sq, map_neg]
  funext a b
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * α (complexStruct n v) a b * hI

private lemma form10_eq_neg_conjT_form01 {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r)
    (hα : ∀ v, IsSkewHermitian (α v)) (v : RealCoord n) :
    form10 α v = -matConjTranspose (form01 α v) := by
  rw [form10_apply, form01_apply, matConjTranspose_add, matConjTranspose_smul_real,
    matConjTranspose_smul_real, matConjTranspose_I_smul, hα v, hα (complexStruct n v)]
  funext a b
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul]
  ring

private lemma part1 {n r : ℕ} (A : ConnForm n r) (hA : IsUnitaryConn A) :
    IsUnitaryConn (connToReal A) ∧
    (∀ p v, A p v = conn10 A p v + conn01 A p v) ∧
    (∀ p v, conn10 A p v = -matConjTranspose (conn01 A p v)) ∧
    (∀ p v, A p v = conn01 A p v - matConjTranspose (conn01 A p v)) := by
  refine ⟨hA, fun p v => (form10_add_form01 (A p) v).symm,
    fun p v => form10_eq_neg_conjT_form01 (A p) (hA p) v, ?_⟩
  intro p v
  have h1 := (form10_add_form01 (A p) v).symm
  have h2 := form10_eq_neg_conjT_form01 (A p) (hA p) v
  change A p v = conn10 A p v + conn01 A p v at h1
  change conn10 A p v = -matConjTranspose (conn01 A p v) at h2
  rw [h1, h2, neg_add_eq_sub]

private lemma part2 {n r : ℕ} (C : ConnForm n r)
    (hC : ∀ p v, C p (complexStruct n v) = -Complex.I • C p v) :
    ∃! A : ConnForm n r, IsUnitaryConn A ∧ conn01 A = C := by
  let A : ConnForm n r := fun p => C p - (conjTCLM r).comp (C p)
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro p v
    change matConjTranspose (C p v - matConjTranspose (C p v)) =
      -(C p v - matConjTranspose (C p v))
    rw [matConjTranspose_sub, matConjTranspose_involutive, neg_sub]
  · funext p
    apply ContinuousLinearMap.ext; intro v
    change form01 (C p - (conjTCLM r).comp (C p)) v = C p v
    rw [form01_apply]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, conjTCLM_apply, hC p v]
    have h1 : matConjTranspose (-Complex.I • C p v) = Complex.I • matConjTranspose (C p v) := by
      rw [neg_smul, matConjTranspose_neg, matConjTranspose_I_smul, neg_neg]
    rw [h1]
    funext a b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(1 / 2 : ℂ) * (C p v a b + matConjTranspose (C p v) a b) * hI
  · intro A' ⟨hA'u, hA'01⟩
    funext p
    apply ContinuousLinearMap.ext; intro v
    have hrec := (part1 A' hA'u).2.2.2 p v
    rw [hA'01] at hrec
    exact hrec

private lemma frobNormSq_I_smul {r : ℕ} (M : Mat r) :
    frobNormSq (Complex.I • M) = frobNormSq M := by
  simp only [frobNormSq, Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_I, one_mul]

private lemma frobNormSq_neg {r : ℕ} (M : Mat r) :
    frobNormSq (-M) = frobNormSq M := by
  simp only [frobNormSq, Pi.neg_apply, Complex.normSq_neg]

private lemma complex_normSq_pair_add (z w : ℂ) :
    Complex.normSq (((1 / 2 : ℝ) : ℂ) * z + ((1 / 2 : ℝ) : ℂ) * (Complex.I * w)) +
      Complex.normSq (((1 / 2 : ℝ) : ℂ) * (-starRingEnd ℂ z) +
        ((1 / 2 : ℝ) : ℂ) * (Complex.I * (-starRingEnd ℂ w))) =
    (1 / 2 : ℝ) * (Complex.normSq z + Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma complex_normSq_pair_sub (z w : ℂ) :
    Complex.normSq (((1 / 2 : ℝ) : ℂ) * z - ((1 / 2 : ℝ) : ℂ) * (Complex.I * w)) +
      Complex.normSq (((1 / 2 : ℝ) : ℂ) * (-starRingEnd ℂ z) -
        ((1 / 2 : ℝ) : ℂ) * (Complex.I * (-starRingEnd ℂ w))) =
    (1 / 2 : ℝ) * (Complex.normSq z + Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma frobNormSq_skew_add {r : ℕ} (P Q : Mat r)
    (hP : IsSkewHermitian P) (hQ : IsSkewHermitian Q) :
    frobNormSq ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • (Complex.I • Q)) =
      (1 / 4 : ℝ) * (frobNormSq P + frobNormSq Q) := by
  have hPe : ∀ a b, P b a = -starRingEnd ℂ (P a b) := by
    intro a b
    have h := congrFun (congrFun hP a) b
    simp only [matConjTranspose, Pi.neg_apply] at h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply] at h'
    exact h'
  have hQe : ∀ a b, Q b a = -starRingEnd ℂ (Q a b) := by
    intro a b
    have h := congrFun (congrFun hQ a) b
    simp only [matConjTranspose, Pi.neg_apply] at h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply] at h'
    exact h'
  set S : ℝ := frobNormSq ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • (Complex.I • Q))
  have hswap : S = ∑ a : Fin r, ∑ b : Fin r,
      Complex.normSq (((1 / 2 : ℝ) : ℂ) * P b a + ((1 / 2 : ℝ) : ℂ) * (Complex.I * Q b a)) := by
    dsimp only [S, frobNormSq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [Complex.real_smul]
  have htwo : S + S = (1 / 2 : ℝ) * (frobNormSq P + frobNormSq Q) := by
    conv_lhs => rhs; rw [hswap]
    dsimp only [S, frobNormSq]
    rw [← Finset.sum_add_distrib]
    have hmid :
        ∑ a : Fin r,
          ((∑ b : Fin r, Complex.normSq (((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • (Complex.I • Q)) a b)) +
            ∑ b : Fin r, Complex.normSq
              (((1 / 2 : ℝ) : ℂ) * P b a + ((1 / 2 : ℝ) : ℂ) * (Complex.I * Q b a))) =
        ∑ a : Fin r, ∑ b : Fin r,
          (1 / 2 : ℝ) * (Complex.normSq (P a b) + Complex.normSq (Q a b)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [hPe a b, hQe a b]
      exact complex_normSq_pair_add (P a b) (Q a b)
    rw [hmid]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  linarith

private lemma frobNormSq_skew_sub {r : ℕ} (P Q : Mat r)
    (hP : IsSkewHermitian P) (hQ : IsSkewHermitian Q) :
    frobNormSq ((1 / 2 : ℝ) • P - (1 / 2 : ℝ) • (Complex.I • Q)) =
      (1 / 4 : ℝ) * (frobNormSq P + frobNormSq Q) := by
  have hPe : ∀ a b, P b a = -starRingEnd ℂ (P a b) := by
    intro a b
    have h := congrFun (congrFun hP a) b
    simp only [matConjTranspose, Pi.neg_apply] at h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply] at h'
    exact h'
  have hQe : ∀ a b, Q b a = -starRingEnd ℂ (Q a b) := by
    intro a b
    have h := congrFun (congrFun hQ a) b
    simp only [matConjTranspose, Pi.neg_apply] at h
    have h' := congrArg (starRingEnd ℂ) h
    simp only [map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply] at h'
    exact h'
  set S : ℝ := frobNormSq ((1 / 2 : ℝ) • P - (1 / 2 : ℝ) • (Complex.I • Q))
  have hswap : S = ∑ a : Fin r, ∑ b : Fin r,
      Complex.normSq (((1 / 2 : ℝ) : ℂ) * P b a - ((1 / 2 : ℝ) : ℂ) * (Complex.I * Q b a)) := by
    dsimp only [S, frobNormSq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [Complex.real_smul]
  have htwo : S + S = (1 / 2 : ℝ) * (frobNormSq P + frobNormSq Q) := by
    conv_lhs => rhs; rw [hswap]
    dsimp only [S, frobNormSq]
    rw [← Finset.sum_add_distrib]
    have hmid :
        ∑ a : Fin r,
          ((∑ b : Fin r, Complex.normSq (((1 / 2 : ℝ) • P - (1 / 2 : ℝ) • (Complex.I • Q)) a b)) +
            ∑ b : Fin r, Complex.normSq
              (((1 / 2 : ℝ) : ℂ) * P b a - ((1 / 2 : ℝ) : ℂ) * (Complex.I * Q b a))) =
        ∑ a : Fin r, ∑ b : Fin r,
          (1 / 2 : ℝ) * (Complex.normSq (P a b) + Complex.normSq (Q a b)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [hPe a b, hQe a b]
      exact complex_normSq_pair_sub (P a b) (Q a b)
    rw [hmid]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  linarith

private lemma formNormSq_form01 {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r)
    (hα : ∀ v, IsSkewHermitian (α v)) :
    formNormSq (form01 α) = (1 / 2 : ℝ) * formNormSq α := by
  simp only [formNormSq, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinr : form01 α (stdBasisVec n (Sum.inr j)) =
      -(Complex.I • form01 α (stdBasisVec n (Sum.inl j))) := by
    rw [← complexStruct_stdBasisVec_inl, form01_complexStruct]
  rw [hinr, frobNormSq_neg, frobNormSq_I_smul, form01_apply, complexStruct_stdBasisVec_inl,
    frobNormSq_skew_add _ _ (hα _) (hα _)]
  ring

private lemma formNormSq_form10 {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r)
    (hα : ∀ v, IsSkewHermitian (α v)) :
    formNormSq (form10 α) = (1 / 2 : ℝ) * formNormSq α := by
  simp only [formNormSq, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinr : form10 α (stdBasisVec n (Sum.inr j)) =
      Complex.I • form10 α (stdBasisVec n (Sum.inl j)) := by
    rw [← complexStruct_stdBasisVec_inl, form10_complexStruct]
  rw [hinr, frobNormSq_I_smul, form10_apply, complexStruct_stdBasisVec_inl,
    frobNormSq_skew_sub _ _ (hα _) (hα _)]
  ring

private def conjTFormCLM (n r : ℕ) :
    (RealCoord n →L[ℝ] Mat r) →L[ℝ] (RealCoord n →L[ℝ] Mat r) :=
  ContinuousLinearMap.compL ℝ (RealCoord n) (Mat r) (Mat r) (conjTCLM r)

private def proj01CLM (n r : ℕ) :
    (RealCoord n →L[ℝ] Mat r) →L[ℝ] (RealCoord n →L[ℝ] Mat r) :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (RealCoord n →L[ℝ] Mat r) +
    (1 / 2 : ℝ) •
      ((ContinuousLinearMap.compL ℝ (RealCoord n) (Mat r) (Mat r)
          (Complex.I • (ContinuousLinearMap.id ℂ (Mat r)).restrictScalars ℝ)).comp
        ((ContinuousLinearMap.compL ℝ (RealCoord n) (RealCoord n) (Mat r)).flip
          (complexStruct n)))

private def proj10CLM (n r : ℕ) :
    (RealCoord n →L[ℝ] Mat r) →L[ℝ] (RealCoord n →L[ℝ] Mat r) :=
  (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (RealCoord n →L[ℝ] Mat r) -
    (1 / 2 : ℝ) •
      ((ContinuousLinearMap.compL ℝ (RealCoord n) (Mat r) (Mat r)
          (Complex.I • (ContinuousLinearMap.id ℂ (Mat r)).restrictScalars ℝ)).comp
        ((ContinuousLinearMap.compL ℝ (RealCoord n) (RealCoord n) (Mat r)).flip
          (complexStruct n)))

private lemma proj01CLM_apply {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) :
    proj01CLM n r α = form01 α := by
  apply ContinuousLinearMap.ext; intro v
  rfl

private lemma proj10CLM_apply {n r : ℕ} (α : RealCoord n →L[ℝ] Mat r) :
    proj10CLM n r α = form10 α := by
  apply ContinuousLinearMap.ext; intro v
  rfl

private lemma iteratedFDeriv_skew {n r k m : ℕ} (A : ConnForm n r)
    (hA : IsUnitaryConn A) (hC : ContDiff ℝ k A) (hm : m ≤ k) (p : RealCoord n)
    (w : Fin m → RealCoord n) (v : RealCoord n) :
    IsSkewHermitian (iteratedFDeriv ℝ m A p w v) := by
  have heq : (⇑(conjTFormCLM n r) ∘ A) = (⇑(-ContinuousLinearMap.id ℝ (RealCoord n →L[ℝ] Mat r)) ∘ A) := by
    funext q
    apply ContinuousLinearMap.ext; intro u
    exact hA q u
  have h1 := (conjTFormCLM n r).iteratedFDeriv_comp_left (hC.contDiffAt (x := p))
    (i := m) (by exact_mod_cast hm)
  have h2 := (-ContinuousLinearMap.id ℝ (RealCoord n →L[ℝ] Mat r)).iteratedFDeriv_comp_left
    (hC.contDiffAt (x := p)) (i := m) (by exact_mod_cast hm)
  rw [heq] at h1
  have h3 := h1.symm.trans h2
  have h4 := congrFun (congrArg (fun f => f w) h3) v
  exact h4

private lemma part3 {n r k : ℕ} (A : ConnForm n r)
    (hA : IsUnitaryConn A) (hC : ContDiff ℝ k A) :
    (∀ m ≤ k, ∀ p,
      derivNormSq m (connToReal A) p = derivNormSq m A p ∧
      derivNormSq m (conn01 A) p = (1 / 2 : ℝ) * derivNormSq m A p ∧
      derivNormSq m (conn10 A) p = (1 / 2 : ℝ) * derivNormSq m A p) ∧
    (∀ (N q : ℕ) (pts : Fin N → RealCoord n) (wts : Fin N → ℝ),
      sobolevPow k q pts wts (connToReal A) = sobolevPow k q pts wts A ∧
      sobolevPow k q pts wts A =
        (Real.sqrt 2) ^ q * sobolevPow k q pts wts (conn01 A)) := by
  have hderiv : ∀ m ≤ k, ∀ p,
      derivNormSq m (connToReal A) p = derivNormSq m A p ∧
      derivNormSq m (conn01 A) p = (1 / 2 : ℝ) * derivNormSq m A p ∧
      derivNormSq m (conn10 A) p = (1 / 2 : ℝ) * derivNormSq m A p := by
    intro m hm p
    refine ⟨rfl, ?_, ?_⟩
    · have hcomp : conn01 A = ⇑(proj01CLM n r) ∘ A := by
        funext q; exact (proj01CLM_apply (A q)).symm
      rw [hcomp, derivNormSq, derivNormSq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [(proj01CLM n r).iteratedFDeriv_comp_left (hC.contDiffAt (x := p))
        (i := m) (by exact_mod_cast hm)]
      change formNormSq (proj01CLM n r (iteratedFDeriv ℝ m A p (fun i => stdBasisVec n (w i)))) = _
      rw [proj01CLM_apply]
      exact formNormSq_form01 _ (iteratedFDeriv_skew A hA hC hm p _)
    · have hcomp : conn10 A = ⇑(proj10CLM n r) ∘ A := by
        funext q; exact (proj10CLM_apply (A q)).symm
      rw [hcomp, derivNormSq, derivNormSq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [(proj10CLM n r).iteratedFDeriv_comp_left (hC.contDiffAt (x := p))
        (i := m) (by exact_mod_cast hm)]
      change formNormSq (proj10CLM n r (iteratedFDeriv ℝ m A p (fun i => stdBasisVec n (w i)))) = _
      rw [proj10CLM_apply]
      exact formNormSq_form10 _ (iteratedFDeriv_skew A hA hC hm p _)
  refine ⟨hderiv, ?_⟩
  intro N q pts wts
  refine ⟨rfl, ?_⟩
  simp only [sobolevPow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h01 := (hderiv m hmk (pts i)).2.1
  have hA2 : derivNormSq m A (pts i) = 2 * derivNormSq m (conn01 A) (pts i) := by linarith
  rw [hA2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  ring

private lemma fderiv_conn_skew {n r : ℕ} (A : ConnForm n r)
    (hA : IsUnitaryConn A) (hD : Differentiable ℝ A) (p u v : RealCoord n) :
    IsSkewHermitian (fderiv ℝ A p u v) := by
  have heq : (⇑(conjTFormCLM n r) ∘ A) = (⇑(-ContinuousLinearMap.id ℝ (RealCoord n →L[ℝ] Mat r)) ∘ A) := by
    funext q
    apply ContinuousLinearMap.ext; intro w
    exact hA q w
  have h1 : HasFDerivAt (⇑(conjTFormCLM n r) ∘ A) ((conjTFormCLM n r).comp (fderiv ℝ A p)) p :=
    (conjTFormCLM n r).hasFDerivAt.comp p (hD p).hasFDerivAt
  have h2 : HasFDerivAt (⇑(-ContinuousLinearMap.id ℝ (RealCoord n →L[ℝ] Mat r)) ∘ A)
      ((-ContinuousLinearMap.id ℝ (RealCoord n →L[ℝ] Mat r)).comp (fderiv ℝ A p)) p :=
    (-ContinuousLinearMap.id ℝ (RealCoord n →L[ℝ] Mat r)).hasFDerivAt.comp p (hD p).hasFDerivAt
  rw [heq] at h1
  have h3 := h1.unique h2
  exact congrFun (congrArg (fun f => f u) h3) v

private lemma comm_skew {r : ℕ} (X Y : Mat r)
    (hX : IsSkewHermitian X) (hY : IsSkewHermitian Y) :
    IsSkewHermitian (matMul X Y - matMul Y X) := by
  unfold IsSkewHermitian
  rw [matConjTranspose_sub, matConjTranspose_mul, matConjTranspose_mul, hX, hY,
    neg_matMul, matMul_neg, neg_neg, neg_matMul, matMul_neg, neg_neg, neg_sub]

private lemma part4 {n r : ℕ} (A : ConnForm n r)
    (hA : IsUnitaryConn A) (hD : Differentiable ℝ A) :
    (∀ p u v, IsSkewHermitian (curvature A p u v)) ∧
    (∀ p u v, curvature20 A p u v = -matConjTranspose (curvature02 A p u v)) ∧
    (IsIntegrableConn A →
      ∀ p u v, curvature A p (complexStruct n u) (complexStruct n v) = curvature A p u v) := by
  have hFskew : ∀ p u v, IsSkewHermitian (curvature A p u v) := by
    intro p u v
    unfold curvature IsSkewHermitian
    have h1 := fderiv_conn_skew A hA hD p u v
    have h2 := fderiv_conn_skew A hA hD p v u
    have h3 := comm_skew (A p u) (A p v) (hA p u) (hA p v)
    have hsplit : fderiv ℝ A p u v - fderiv ℝ A p v u + matMul (A p u) (A p v) -
        matMul (A p v) (A p u) =
      (fderiv ℝ A p u v - fderiv ℝ A p v u) + (matMul (A p u) (A p v) - matMul (A p v) (A p u)) := by
      abel
    rw [hsplit, matConjTranspose_add, matConjTranspose_sub, h1, h2, h3]
    abel
  have h20 : ∀ p u v, curvature20 A p u v = -matConjTranspose (curvature02 A p u v) := by
    intro p u v
    unfold curvature20 curvature02
    rw [matConjTranspose_smul_real, matConjTranspose_add, matConjTranspose_add,
      matConjTranspose_sub, matConjTranspose_I_smul, matConjTranspose_I_smul,
      hFskew p u v, hFskew p (complexStruct n u) (complexStruct n v),
      hFskew p (complexStruct n u) v, hFskew p u (complexStruct n v)]
    funext a b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul]
    ring
  refine ⟨hFskew, h20, ?_⟩
  intro hint p u v
  have h02z : curvature02 A p u v = 0 := hint p u v
  have h20z : curvature20 A p u v = 0 := by
    rw [h20, h02z]
    funext a b
    simp [matConjTranspose]
  have hsum : curvature02 A p u v + curvature20 A p u v = 0 := by
    rw [h02z, h20z, add_zero]
  funext a b
  have hab := congrFun (congrFun hsum a) b
  simp only [curvature02, curvature20, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] at hab
  linear_combination -2 * hab

private lemma hasFDerivAt_matEntry {n r : ℕ} {f : RealCoord n → Mat r}
    {f' : RealCoord n →L[ℝ] Mat r} {p : RealCoord n} (hf : HasFDerivAt f f' p) (a b : Fin r) :
    HasFDerivAt (fun q => f q a b)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) a)).comp f') p :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) a)).hasFDerivAt.comp p hf

private lemma hasFDerivAt_matMul {n r : ℕ} {f g : RealCoord n → Mat r}
    {f' g' : RealCoord n →L[ℝ] Mat r} {p : RealCoord n}
    (hf : HasFDerivAt f f' p) (hg : HasFDerivAt g g' p) :
    HasFDerivAt (fun q => matMul (f q) (g q))
      ((matMulRightCLM (g p)).comp f' + (matMulLeftCLM (f p)).comp g') p := by
  have hrow : ∀ a : Fin r, HasFDerivAt (fun q b => ∑ c : Fin r, f q a c * g q c b)
      (ContinuousLinearMap.pi fun b =>
        ∑ c : Fin r,
          (f p a c • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) b).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) c)).comp g') +
           g p c b • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) c).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) a)).comp f'))) p := by
    intro a
    rw [hasFDerivAt_pi]
    intro b
    refine HasFDerivAt.fun_sum fun c _ => ?_
    have hm := (hasFDerivAt_matEntry hf a c).mul (hasFDerivAt_matEntry hg c b)
    exact hm
  have hpi : HasFDerivAt (fun q => matMul (f q) (g q))
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
        ∑ c : Fin r,
          (f p a c • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) b).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) c)).comp g') +
           g p c b • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) c).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) a)).comp f'))) p :=
    hasFDerivAt_pi.mpr hrow
  have heq :
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b =>
        ∑ c : Fin r,
          (f p a c • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) b).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) c)).comp g') +
           g p c b • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) c).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin r → ℂ) a)).comp f'))) =
      (matMulRightCLM (g p)).comp f' + (matMulLeftCLM (f p)).comp g' := by
    apply ContinuousLinearMap.ext; intro v
    funext a b
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      matMulRightCLM_apply, matMulLeftCLM_apply, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [← heq]
  exact hpi

private lemma hasFDerivAt_matConjTranspose {n r : ℕ} {f : RealCoord n → Mat r}
    {f' : RealCoord n →L[ℝ] Mat r} {p : RealCoord n} (hf : HasFDerivAt f f' p) :
    HasFDerivAt (fun q => matConjTranspose (f q)) ((conjTCLM r).comp f') p :=
  (conjTCLM r).hasFDerivAt.comp p hf

private lemma unitary_fderiv_skew {n r : ℕ} {φ : RealCoord n → Mat r}
    (hU : ∀ p, IsUnitary (φ p)) (hD : Differentiable ℝ φ) (p v : RealCoord n) :
    IsSkewHermitian (matMul (matConjTranspose (φ p)) (fderiv ℝ φ p v)) := by
  have hprod : (fun q => matMul (matConjTranspose (φ q)) (φ q)) = fun _ => matId r := by
    funext q; exact (hU q).1
  have h1 := hasFDerivAt_matMul (hasFDerivAt_matConjTranspose (hD p).hasFDerivAt) (hD p).hasFDerivAt
  have h2 : HasFDerivAt (fun _ : RealCoord n => matId r) (0 : RealCoord n →L[ℝ] Mat r) p :=
    hasFDerivAt_const (𝕜 := ℝ) (matId r) p
  rw [hprod] at h1
  have h3 := congrArg (fun L => L v) (h1.unique h2)
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    matMulRightCLM_apply, matMulLeftCLM_apply, conjTCLM_apply] at h3
  unfold IsSkewHermitian
  rw [matConjTranspose_mul, matConjTranspose_involutive]
  exact eq_neg_of_add_eq_zero_left h3

private lemma unitary_fderiv_conjT {n r : ℕ} {φ : RealCoord n → Mat r}
    (hU : ∀ p, IsUnitary (φ p)) (hD : Differentiable ℝ φ) (p v : RealCoord n) :
    matConjTranspose (fderiv ℝ φ p v) =
      -matMul (matMul (matConjTranspose (φ p)) (fderiv ℝ φ p v)) (matConjTranspose (φ p)) := by
  have hsk := unitary_fderiv_skew hU hD p v
  unfold IsSkewHermitian at hsk
  rw [matConjTranspose_mul, matConjTranspose_involutive] at hsk
  have hmul := congrArg (fun M => matMul M (matConjTranspose (φ p))) hsk
  simp only [matMul_assoc, (hU p).2, matMul_id_right, neg_matMul] at hmul
  rw [matMul_assoc]
  exact hmul

private lemma gaugeAct_apply {n r : ℕ} (φ : RealCoord n → Mat r) (A : ConnForm n r)
    (p v : RealCoord n) :
    gaugeAct φ A p v =
      matMul (matMul (matConjTranspose (φ p)) (A p v)) (φ p) +
      matMul (matConjTranspose (φ p)) (fderiv ℝ φ p v) := by
  simp [gaugeAct, matMulLeftCLM_apply, matMulRightCLM_apply]

private lemma hasFDerivAt_eval_conn {n r : ℕ} {A : ConnForm n r}
    (hD : Differentiable ℝ A) (p v : RealCoord n) :
    HasFDerivAt (fun q => A q v)
      (((ContinuousLinearMap.apply ℝ (Mat r) v)).comp (fderiv ℝ A p)) p :=
  (ContinuousLinearMap.apply ℝ (Mat r) v).hasFDerivAt.comp p (hD p).hasFDerivAt

private lemma fderiv_gaugeAct_eval {n r : ℕ} (φ : RealCoord n → Mat r) (A : ConnForm n r)
    (hφ : ContDiff ℝ 2 φ) (hA : Differentiable ℝ A) (p u v : RealCoord n) :
    fderiv ℝ (gaugeAct φ A) p u v =
      matMul (matMul (matConjTranspose (fderiv ℝ φ p u)) (A p v)) (φ p) +
      matMul (matMul (matConjTranspose (φ p)) (fderiv ℝ A p u v)) (φ p) +
      matMul (matMul (matConjTranspose (φ p)) (A p v)) (fderiv ℝ φ p u) +
      matMul (matConjTranspose (fderiv ℝ φ p u)) (fderiv ℝ φ p v) +
      matMul (matConjTranspose (φ p)) (fderiv ℝ (fderiv ℝ φ) p u v) := by
  have hφD : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ'D : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hGA_eval : HasFDerivAt (fun q => gaugeAct φ A q v)
      ((matMulRightCLM (φ p)).comp
          ((matMulRightCLM (A p v)).comp ((conjTCLM r).comp (fderiv ℝ φ p)) +
           (matMulLeftCLM (matConjTranspose (φ p))).comp
             ((ContinuousLinearMap.apply ℝ (Mat r) v).comp (fderiv ℝ A p))) +
        (matMulLeftCLM (matMul (matConjTranspose (φ p)) (A p v))).comp (fderiv ℝ φ p) +
        ((matMulRightCLM (fderiv ℝ φ p v)).comp ((conjTCLM r).comp (fderiv ℝ φ p)) +
         (matMulLeftCLM (matConjTranspose (φ p))).comp
           ((ContinuousLinearMap.apply ℝ (Mat r) v).comp (fderiv ℝ (fderiv ℝ φ) p)))) p := by
    have heq : (fun q => gaugeAct φ A q v) =
        fun q => matMul (matMul (matConjTranspose (φ q)) (A q v)) (φ q) +
          matMul (matConjTranspose (φ q)) (fderiv ℝ φ q v) := by
      funext q; exact gaugeAct_apply φ A q v
    rw [heq]
    have h1 := hasFDerivAt_matMul (hasFDerivAt_matConjTranspose (hφD p).hasFDerivAt)
      (hasFDerivAt_eval_conn hA p v)
    have h2 := hasFDerivAt_matMul h1 (hφD p).hasFDerivAt
    have h3 := hasFDerivAt_matMul (hasFDerivAt_matConjTranspose (hφD p).hasFDerivAt)
      ((ContinuousLinearMap.apply ℝ (Mat r) v).hasFDerivAt.comp p (hφ'D p).hasFDerivAt)
    exact h2.add h3
  have hGA_diff : DifferentiableAt ℝ (gaugeAct φ A) p := by
    have hφ1 : DifferentiableAt ℝ (fun q => matConjTranspose (φ q)) p :=
      (hasFDerivAt_matConjTranspose (hφD p).hasFDerivAt).differentiableAt
    have hL1 : DifferentiableAt ℝ (fun q => matMulLeftCLM (matConjTranspose (φ q))) p :=
      (matMulLeftOp r).differentiableAt.comp p hφ1
    have hR1 : DifferentiableAt ℝ (fun q => matMulRightCLM (φ q)) p :=
      (matMulRightOp r).differentiableAt.comp p (hφD p)
    have hcomp1 : DifferentiableAt ℝ
        (fun q => (matMulLeftCLM (matConjTranspose (φ q))).comp (A q)) p :=
      hL1.clm_comp (hA p)
    have hcomp2 : DifferentiableAt ℝ
        (fun q => (matMulRightCLM (φ q)).comp ((matMulLeftCLM (matConjTranspose (φ q))).comp (A q))) p :=
      hR1.clm_comp hcomp1
    have hcomp3 : DifferentiableAt ℝ
        (fun q => (matMulLeftCLM (matConjTranspose (φ q))).comp (fderiv ℝ φ q)) p :=
      hL1.clm_comp (hφ'D p)
    exact hcomp2.add hcomp3
  have hGA_eval2 : HasFDerivAt (fun q => gaugeAct φ A q v)
      ((ContinuousLinearMap.apply ℝ (Mat r) v).comp (fderiv ℝ (gaugeAct φ A) p)) p :=
    (ContinuousLinearMap.apply ℝ (Mat r) v).hasFDerivAt.comp p hGA_diff.hasFDerivAt
  have heq_f := congrArg (fun L => L u) (hGA_eval2.unique hGA_eval)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    matMulRightCLM_apply, matMulLeftCLM_apply, conjTCLM_apply, add_matMul] at heq_f
  rw [heq_f]
  abel

private lemma part5 {n r : ℕ} (φ : RealCoord n → Mat r) (A : ConnForm n r)
    (hU : ∀ p, IsUnitary (φ p)) (hφ : ContDiff ℝ 2 φ)
    (hA : IsUnitaryConn A) (hD : Differentiable ℝ A) :
    IsUnitaryConn (gaugeAct φ A) ∧
    (∀ p v, conn01 (gaugeAct φ A) p v =
      matMul (matMul (matConjTranspose (φ p)) (conn01 A p v)) (φ p) +
      matMul (matConjTranspose (φ p)) (form01 (fderiv ℝ φ p) v)) ∧
    (∀ p u v, curvature (gaugeAct φ A) p u v =
      matMul (matMul (matConjTranspose (φ p)) (curvature A p u v)) (φ p)) ∧
    (IsIntegrableConn A → IsIntegrableConn (gaugeAct φ A)) := by
  have hφD : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ'D : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hGAu : IsUnitaryConn (gaugeAct φ A) := by
    intro p v
    rw [gaugeAct_apply]
    unfold IsSkewHermitian
    rw [matConjTranspose_add, matConjTranspose_mul, matConjTranspose_mul,
      matConjTranspose_involutive, hA p v, neg_matMul, matMul_neg, ← matMul_assoc, neg_add_rev]
    have hsk := unitary_fderiv_skew hU hφD p v
    unfold IsSkewHermitian at hsk
    rw [hsk, add_comm]
  have hGA01 : ∀ p v, conn01 (gaugeAct φ A) p v =
      matMul (matMul (matConjTranspose (φ p)) (conn01 A p v)) (φ p) +
      matMul (matConjTranspose (φ p)) (form01 (fderiv ℝ φ p) v) := by
    intro p v
    change form01 (gaugeAct φ A p) v =
      matMul (matMul (matConjTranspose (φ p)) (form01 (A p) v)) (φ p) +
      matMul (matConjTranspose (φ p)) (form01 (fderiv ℝ φ p) v)
    rw [form01_apply, gaugeAct_apply, gaugeAct_apply, form01_apply, form01_apply]
    simp only [matMul_add, add_matMul, matMul_smul_real, smul_real_matMul,
      matMul_smul_complex, smul_complex_matMul, smul_add]
    abel
  have hGAcurv : ∀ p u v, curvature (gaugeAct φ A) p u v =
      matMul (matMul (matConjTranspose (φ p)) (curvature A p u v)) (φ p) := by
    intro p u v
    unfold curvature
    rw [fderiv_gaugeAct_eval φ A hφ hD p u v, fderiv_gaugeAct_eval φ A hφ hD p v u,
      gaugeAct_apply, gaugeAct_apply]
    have hsym : fderiv ℝ (fderiv ℝ φ) p u v = fderiv ℝ (fderiv ℝ φ) p v u :=
      second_derivative_symmetric (fun q => (hφD q).hasFDerivAt) (hφ'D p).hasFDerivAt u v
    rw [hsym]
    have hcu := unitary_fderiv_conjT hU hφD p u
    have hcv := unitary_fderiv_conjT hU hφD p v
    rw [hcu, hcv]
    simp only [neg_matMul, add_matMul, matMul_add, sub_matMul, matMul_sub,
      matMul_assoc, matMul_unitary_cancel (hU p).2]
    abel
  refine ⟨hGAu, hGA01, hGAcurv, ?_⟩
  intro hint p u v
  unfold curvature02
  rw [hGAcurv, hGAcurv, hGAcurv, hGAcurv]
  have hrew :
      (1 / 4 : ℝ) •
        (matMul (matMul (matConjTranspose (φ p)) (curvature A p u v)) (φ p) -
          matMul (matMul (matConjTranspose (φ p))
            (curvature A p (complexStruct n u) (complexStruct n v))) (φ p) +
          Complex.I • matMul (matMul (matConjTranspose (φ p))
            (curvature A p (complexStruct n u) v)) (φ p) +
          Complex.I • matMul (matMul (matConjTranspose (φ p))
            (curvature A p u (complexStruct n v))) (φ p)) =
      matMul (matMul (matConjTranspose (φ p)) (curvature02 A p u v)) (φ p) := by
    unfold curvature02
    simp only [matMul_smul_real, smul_real_matMul, matMul_add, add_matMul, matMul_sub,
      sub_matMul, matMul_smul_complex, smul_complex_matMul]
  rw [hrew, hint p u v]
  funext a b
  simp [matMul]

private lemma part6 {n r : ℕ} (A_re A_im : ConnForm n r)
    (hre : IsUnitaryConn A_re) (him : IsUnitaryConn A_im) :
    IsUnitaryConn (complexifiedFormEval A_re A_im) ↔ ∀ p v, A_im p v = 0 := by
  constructor
  · intro h p v
    have hp := h p v
    change matConjTranspose (A_re p v + Complex.I • A_im p v) =
      -(A_re p v + Complex.I • A_im p v) at hp
    rw [matConjTranspose_add, matConjTranspose_I_smul, hre p v, him p v, smul_neg, neg_neg] at hp
    funext a b
    have hab := congrFun (congrFun hp a) b
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hab
    have hI2 : (2 : ℂ) * Complex.I ≠ 0 := by
      intro hz
      have := congrArg Complex.im hz
      norm_num at this
    have hmul : (2 : ℂ) * Complex.I * A_im p v a b = 0 := by
      linear_combination hab
    exact (mul_eq_zero.mp hmul).resolve_left hI2
  · intro hz p v
    change matConjTranspose (A_re p v + Complex.I • A_im p v) =
      -(A_re p v + Complex.I • A_im p v)
    rw [hz p v, smul_zero, add_zero]
    exact hre p v

private lemma part7 {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ A_re A_im : ConnForm n r,
      IsUnitaryConn A_re ∧ IsUnitaryConn A_im ∧
      (∀ p v, A_re p v = 0) ∧
      (∀ p, 0 < formNormSq (complexifiedFormEval A_re A_im p)) ∧
      ¬ IsUnitaryConn (complexifiedFormEval A_re A_im) := by
  let j0 : Fin n := ⟨0, hn⟩
  let a0 : Fin r := ⟨0, hr⟩
  let M0 : Mat r := fun a b => if a = a0 ∧ b = a0 then Complex.I else 0
  have hM0 : IsSkewHermitian M0 := by
    funext a b
    by_cases h : a = a0 ∧ b = a0
    · rcases h with ⟨rfl, rfl⟩
      simp [matConjTranspose, M0]
    · have h' : ¬(b = a0 ∧ a = a0) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [matConjTranspose, M0, h, h']
  let y0CLM : RealCoord n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j0).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
  let A_re : ConnForm n r := fun _ => 0
  let A_im : ConnForm n r := fun _ => ((2 : ℝ) • y0CLM).smulRight M0
  have hre : IsUnitaryConn A_re := by
    intro p v
    funext a b
    simp [A_re, matConjTranspose]
  have him : IsUnitaryConn A_im := by
    intro p v
    change IsSkewHermitian ((2 * v.2 j0 : ℝ) • M0)
    unfold IsSkewHermitian
    rw [matConjTranspose_smul_real, hM0, smul_neg]
  refine ⟨A_re, A_im, hre, him, fun _ _ => rfl, ?_, ?_⟩
  · intro p
    have hterm : frobNormSq (complexifiedFormEval A_re A_im p (stdBasisVec n (Sum.inr j0))) = 4 := by
      have heval : complexifiedFormEval A_re A_im p (stdBasisVec n (Sum.inr j0)) =
          Complex.I • ((2 : ℝ) • M0) := by
        simp [complexifiedFormEval, A_re, A_im, y0CLM, stdBasisVec]
      rw [heval]
      simp only [frobNormSq]
      rw [Finset.sum_eq_single a0]
      · rw [Finset.sum_eq_single a0]
        · simp [M0, Complex.real_smul, Complex.normSq_apply]
          norm_num
        · intro b _ hb
          simp [M0, hb]
        · intro h; exact absurd (Finset.mem_univ a0) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [M0, ha]
      · intro h; exact absurd (Finset.mem_univ a0) h
    have hle : frobNormSq (complexifiedFormEval A_re A_im p (stdBasisVec n (Sum.inr j0))) ≤
        formNormSq (complexifiedFormEval A_re A_im p) := by
      unfold formNormSq
      refine Finset.single_le_sum
        (f := fun e : Fin n ⊕ Fin n => frobNormSq (complexifiedFormEval A_re A_im p (stdBasisVec n e)))
        (fun e _ => ?_) (Finset.mem_univ (Sum.inr j0 : Fin n ⊕ Fin n))
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _
    linarith
  · intro hu
    have hz := (part6 A_re A_im hre him).mp hu 0 (stdBasisVec n (Sum.inr j0))
    have h00 := congrFun (congrFun hz a0) a0
    simp [A_im, y0CLM, stdBasisVec, M0, Complex.real_smul] at h00

private theorem main_proved : type_of% @OMA.S_mo_152833.main := by
  refine ⟨fun _ _ A hA => part1 A hA,
    fun _ _ C hC => part2 C hC,
    fun _ _ _ A hA hC => part3 A hA hC,
    fun _ _ A hA hD => part4 A hA hD,
    fun _ _ φ A hU hφ hA hD => part5 φ A hU hφ hA hD,
    fun _ _ A_re A_im hre him => part6 A_re A_im hre him,
    fun _ _ hn hr => part7 hn hr⟩

end

end OMA.P_mo_152833

theorem OMA.solution : type_of% @OMA.S_mo_152833.main :=
  OMA.P_mo_152833.main_proved
