import OMAStatements.S_mo_165115

namespace OMA.P_mo_165115

open OMA.S_mo_165115

/-! ### Helper 1: Characteristic-p Frobenius arithmetic and 2x2 matrix algebra -/

private theorem sub_pow_char_aux {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (a b : E) : (a - b) ^ p = a ^ p - b ^ p := by
  have h : (a - b) ^ p + b ^ p = a ^ p := by
    rw [← add_pow_char (a - b) b p, sub_add_cancel]
  exact eq_sub_of_add_eq h

private theorem neg_pow_char_aux {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (a : E) : (-a) ^ p = -(a ^ p) := by
  have h := sub_pow_char_aux p (0 : E) a
  have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  rw [zero_sub, zero_pow hp0, zero_sub] at h
  exact h

private theorem zero_pow_prime {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] :
    (0 : E) ^ p = 0 :=
  zero_pow (Fact.out : Nat.Prime p).ne_zero

private def mat2One {E : Type*} [Field E] : Mat2 E := ⟨1, 0, 0, 1⟩

private theorem mat2_ext {E : Type*} {A B : Mat2 E}
    (ha : A.a = B.a) (hb : A.b = B.b) (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  cases A; cases B; simp only at ha hb hc hd; subst ha; subst hb; subst hc; subst hd; rfl

private theorem mat2_mul_assoc {E : Type*} [Field E] (A B C : Mat2 E) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  apply mat2_ext <;> dsimp [Mat2.mul] <;>
    simp only [add_mul, mul_add, mul_assoc, add_assoc]
  · rw [add_left_comm (A.a * (B.b * C.c))]
  · rw [add_left_comm (A.a * (B.b * C.d))]
  · rw [add_left_comm (A.c * (B.b * C.c))]
  · rw [add_left_comm (A.c * (B.b * C.d))]

private theorem mat2_mul_one {E : Type*} [Field E] (A : Mat2 E) :
    Mat2.mul A mat2One = A := by
  apply mat2_ext <;> simp [Mat2.mul, mat2One]

private theorem mat2_one_mul {E : Type*} [Field E] (A : Mat2 E) :
    Mat2.mul mat2One A = A := by
  apply mat2_ext <;> simp [Mat2.mul, mat2One]

private theorem mat2_mul_inv {E : Type*} [Field E] (A : Mat2 E) (hA : A.det ≠ 0) :
    Mat2.mul A (Mat2.inv A) = mat2One := by
  apply mat2_ext <;> dsimp [Mat2.mul, Mat2.inv, mat2One, Mat2.det] at hA ⊢
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, ← sub_eq_add_neg, div_self hA]
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, mul_comm A.b A.a, neg_add_cancel, zero_div]
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, mul_comm A.d A.c, add_neg_cancel, zero_div]
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, mul_comm A.c A.b, mul_comm A.d A.a,
      add_comm, ← sub_eq_add_neg, div_self hA]

private theorem mat2_inv_mul {E : Type*} [Field E] (A : Mat2 E) (hA : A.det ≠ 0) :
    Mat2.mul (Mat2.inv A) A = mat2One := by
  apply mat2_ext <;> dsimp [Mat2.mul, Mat2.inv, mat2One, Mat2.det] at hA ⊢
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, neg_mul, mul_comm A.d A.a,
      ← sub_eq_add_neg, div_self hA]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, neg_mul, mul_comm A.d A.b,
      add_neg_cancel, zero_div]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, neg_mul, mul_comm A.a A.c,
      neg_add_cancel, zero_div]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, neg_mul, mul_comm A.c A.b,
      add_comm, ← sub_eq_add_neg, div_self hA]

private theorem mat2_det_inv {E : Type*} [Field E] (A : Mat2 E) (hA : A.det ≠ 0) :
    (Mat2.inv A).det = A.det⁻¹ := by
  dsimp [Mat2.inv, Mat2.det] at hA ⊢
  rw [div_mul_div_comm, div_mul_div_comm, neg_mul_neg, ← sub_div, mul_comm A.d A.a]
  change (A.a * A.d - A.b * A.c) / ((A.a * A.d - A.b * A.c) * (A.a * A.d - A.b * A.c)) =
    (A.a * A.d - A.b * A.c)⁻¹
  rw [div_mul_eq_div_div, div_self hA, one_div]

private theorem mat2_det_frob {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (A : Mat2 E) : (Mat2.frob p A).det = A.det ^ p := by
  dsimp [Mat2.frob, Mat2.det]
  rw [sub_pow_char_aux p, mul_pow, mul_pow]

private theorem mat2_frob_mul {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (A B : Mat2 E) : Mat2.frob p (Mat2.mul A B) = Mat2.mul (Mat2.frob p A) (Mat2.frob p B) := by
  apply mat2_ext <;> dsimp [Mat2.frob, Mat2.mul] <;>
    rw [add_pow_char _ _ p, mul_pow, mul_pow]

private theorem mat2_frob_inv {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (A : Mat2 E) : Mat2.frob p (Mat2.inv A) = Mat2.inv (Mat2.frob p A) := by
  have hdet : A.det ^ p = (Mat2.frob p A).det := (mat2_det_frob p A).symm
  apply mat2_ext
  · change (A.d / A.det) ^ p = A.d ^ p / (Mat2.frob p A).det
    rw [div_pow, hdet]
  · change (-A.b / A.det) ^ p = -(A.b ^ p) / (Mat2.frob p A).det
    rw [div_pow, neg_pow_char_aux, hdet]
  · change (-A.c / A.det) ^ p = -(A.c ^ p) / (Mat2.frob p A).det
    rw [div_pow, neg_pow_char_aux, hdet]
  · change (A.a / A.det) ^ p = A.a ^ p / (Mat2.frob p A).det
    rw [div_pow, hdet]

private theorem mat2_conj_iff {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (A X Y : Mat2 E) (hA : A.det ≠ 0) :
    Mat2.mul (Mat2.mul A X) (Mat2.inv (Mat2.frob p A)) = Y ↔
      Mat2.mul A X = Mat2.mul Y (Mat2.frob p A) := by
  have hF : (Mat2.frob p A).det ≠ 0 := by
    rw [mat2_det_frob]
    exact pow_ne_zero p hA
  constructor
  · intro h
    rw [← h, mat2_mul_assoc, mat2_inv_mul _ hF, mat2_mul_one]
  · intro h
    rw [h, mat2_mul_assoc, mat2_mul_inv _ hF, mat2_mul_one]

private theorem mat2_conj_symm {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    {A X Y : Mat2 E} (hA : A.det ≠ 0)
    (h : Mat2.mul A X = Mat2.mul Y (Mat2.frob p A)) :
    Mat2.mul (Mat2.inv A) Y = Mat2.mul X (Mat2.frob p (Mat2.inv A)) := by
  have hF : (Mat2.frob p A).det ≠ 0 := by
    rw [mat2_det_frob]
    exact pow_ne_zero p hA
  rw [mat2_frob_inv p A]
  have h1 : Mat2.mul (Mat2.inv A) (Mat2.mul A X) =
      Mat2.mul (Mat2.inv A) (Mat2.mul Y (Mat2.frob p A)) := congrArg (Mat2.mul (Mat2.inv A)) h
  rw [← mat2_mul_assoc, mat2_inv_mul A hA, mat2_one_mul] at h1
  have h2 : Mat2.mul X (Mat2.inv (Mat2.frob p A)) =
      Mat2.mul (Mat2.mul (Mat2.inv A) (Mat2.mul Y (Mat2.frob p A))) (Mat2.inv (Mat2.frob p A)) :=
    congrArg (fun M => Mat2.mul M (Mat2.inv (Mat2.frob p A))) h1
  rw [mat2_mul_assoc, mat2_mul_assoc, mat2_mul_inv _ hF, mat2_mul_one] at h2
  exact h2.symm

private theorem mat2_conj_trans {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    {A B X Y Z : Mat2 E}
    (h1 : Mat2.mul A X = Mat2.mul Y (Mat2.frob p A))
    (h2 : Mat2.mul B Y = Mat2.mul Z (Mat2.frob p B)) :
    Mat2.mul (Mat2.mul B A) X = Mat2.mul Z (Mat2.frob p (Mat2.mul B A)) := by
  rw [mat2_mul_assoc, h1, ← mat2_mul_assoc, h2, mat2_mul_assoc, ← mat2_frob_mul]

private theorem borel_inv {E : Type*} [Field E] {u v : E} (a : E) (hu : u ≠ 0) (hv : v ≠ 0) :
    Mat2.inv (borelMat u v a) = borelMat u⁻¹ v⁻¹ (-a / (u * v)) := by
  apply mat2_ext <;> dsimp [Mat2.inv, borelMat, Mat2.det]
  · rw [mul_zero, sub_zero, mul_comm u v, div_mul_eq_div_div, div_self hv, one_div]
  · rw [mul_zero, sub_zero]
  · rw [mul_zero, sub_zero, neg_zero, zero_div]
  · rw [mul_zero, sub_zero, div_mul_eq_div_div, div_self hu, one_div]

private theorem borel_mul {E : Type*} [Field E] (u₁ v₁ a₁ u₂ v₂ a₂ : E) :
    Mat2.mul (borelMat u₂ v₂ a₂) (borelMat u₁ v₁ a₁) =
      borelMat (u₂ * u₁) (v₂ * v₁) (u₂ * a₁ + a₂ * v₁) := by
  apply mat2_ext <;> simp [Mat2.mul, borelMat]

/-! ### Part 1: Unipotent Gauge Formula & Twisted Artin-Schreier Operator -/

private theorem unip_gauge_formula {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (x y a : E) :
    Mat2.mul (Mat2.mul (unipMat a) (redMat x y)) (Mat2.inv (Mat2.frob p (unipMat a))) =
      redMat x (y - a ^ p * x + a) := by
  have hdet : (unipMat a).det ≠ 0 := by
    simp [unipMat, Mat2.det]
  rw [mat2_conj_iff p (unipMat a) (redMat x y) (redMat x (y - a ^ p * x + a)) hdet]
  apply mat2_ext <;> simp [Mat2.mul, Mat2.frob, unipMat, redMat, zero_pow_prime p]
  rw [sub_add_eq_add_sub, mul_comm x (a ^ p), add_sub_cancel]

private theorem twistedAS_add {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (x a b : E) : twistedAS p x (a + b) = twistedAS p x a + twistedAS p x b := by
  unfold twistedAS
  rw [add_pow_char a b p, mul_add, sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg,
    add_assoc, add_left_comm b, ← add_assoc]

private theorem twistedAS_smul_fixed {E : Type*} [Field E] (p : ℕ)
    (x c a : E) (hc : IsFrobFixed p c) :
    twistedAS p x (c * a) = c * twistedAS p x a := by
  unfold twistedAS IsFrobFixed at *
  rw [mul_pow, hc, mul_sub, mul_left_comm x c (a ^ p)]

private theorem unipEquiv_iff {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (x y y' : E) : UnipEquiv p x y y' ↔ ∃ a : E, y' - y = twistedAS p x a := by
  unfold UnipEquiv
  constructor
  · rintro ⟨a, ha⟩
    rw [unip_gauge_formula p x y a] at ha
    have hb : y - a ^ p * x + a = y' := congrArg Mat2.b ha
    refine ⟨a, ?_⟩
    unfold twistedAS
    rw [← hb, mul_comm x (a ^ p), sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [unip_gauge_formula p x y a]
    congr 1
    unfold twistedAS at ha
    have hy' : y' = y + (a - x * a ^ p) := eq_add_of_sub_eq' ha
    rw [hy', mul_comm (a ^ p) x, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-(x * a ^ p))]

/-! ### Part 2: Borel Equivalence and Full GL_2(E) Classification -/

private theorem borelEquiv_iff {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (x y x' y' : E) :
    BorelEquiv p x y x' y' ↔
      ∃ u v a : E, u ≠ 0 ∧ v ≠ 0 ∧ IsFrobFixed p v ∧
        x' * u ^ p = u * x ∧ v * y' = u * y + twistedAS p x' a := by
  unfold BorelEquiv
  constructor
  · rintro ⟨u, v, a, hu, hv, hmat⟩
    have hdet : (borelMat u v a).det ≠ 0 := by
      simp [borelMat, Mat2.det, hu, hv]
    rw [mat2_conj_iff p (borelMat u v a) (redMat x y) (redMat x' y') hdet] at hmat
    have ha := congrArg Mat2.a hmat
    have hb := congrArg Mat2.b hmat
    have hd := congrArg Mat2.d hmat
    simp only [Mat2.mul, Mat2.frob, borelMat, redMat, zero_pow_prime p, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, one_mul] at ha hb hd
    refine ⟨u, v, a, hu, hv, hd.symm, ha.symm, ?_⟩
    unfold twistedAS
    rw [hd.symm] at hb
    rw [mul_comm v y', ← add_sub_assoc, eq_sub_iff_add_eq, add_comm (y' * v), hb]
  · rintro ⟨u, v, a, hu, hv, hfix, hx, hy⟩
    refine ⟨u, v, a, hu, hv, ?_⟩
    have hdet : (borelMat u v a).det ≠ 0 := by
      simp [borelMat, Mat2.det, hu, hv]
    rw [mat2_conj_iff p (borelMat u v a) (redMat x y) (redMat x' y') hdet]
    apply mat2_ext <;>
      simp only [Mat2.mul, Mat2.frob, borelMat, redMat, zero_pow_prime p, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, one_mul]
    · exact hx.symm
    · unfold twistedAS at hy
      rw [hfix, mul_comm y' v, hy, ← add_sub_assoc, add_sub_cancel]
    · exact hfix.symm

private theorem borelEquiv_symm {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    {x y x' y' : E} (h : BorelEquiv p x y x' y') : BorelEquiv p x' y' x y := by
  rcases h with ⟨u, v, a, hu, hv, hmat⟩
  have hdet : (borelMat u v a).det ≠ 0 := by
    simp [borelMat, Mat2.det, hu, hv]
  rw [mat2_conj_iff p _ _ _ hdet] at hmat
  have hsym := mat2_conj_symm p hdet hmat
  rw [borel_inv a hu hv] at hsym
  refine ⟨u⁻¹, v⁻¹, -a / (u * v), inv_ne_zero hu, inv_ne_zero hv, ?_⟩
  have hdet' : (borelMat u⁻¹ v⁻¹ (-a / (u * v))).det ≠ 0 := by
    simp [borelMat, Mat2.det, inv_ne_zero hu, inv_ne_zero hv]
  exact (mat2_conj_iff p _ _ _ hdet').2 hsym

private theorem borelEquiv_trans {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    {x₁ y₁ x₂ y₂ x₃ y₃ : E}
    (h1 : BorelEquiv p x₁ y₁ x₂ y₂) (h2 : BorelEquiv p x₂ y₂ x₃ y₃) :
    BorelEquiv p x₁ y₁ x₃ y₃ := by
  rcases h1 with ⟨u₁, v₁, a₁, hu₁, hv₁, hm1⟩
  rcases h2 with ⟨u₂, v₂, a₂, hu₂, hv₂, hm2⟩
  have hd1 : (borelMat u₁ v₁ a₁).det ≠ 0 := by simp [borelMat, Mat2.det, hu₁, hv₁]
  have hd2 : (borelMat u₂ v₂ a₂).det ≠ 0 := by simp [borelMat, Mat2.det, hu₂, hv₂]
  rw [mat2_conj_iff p _ _ _ hd1] at hm1
  rw [mat2_conj_iff p _ _ _ hd2] at hm2
  have htr := mat2_conj_trans p hm1 hm2
  rw [borel_mul] at htr
  refine ⟨u₂ * u₁, v₂ * v₁, u₂ * a₁ + a₂ * v₁, mul_ne_zero hu₂ hu₁, mul_ne_zero hv₂ hv₁, ?_⟩
  have hd3 : (borelMat (u₂ * u₁) (v₂ * v₁) (u₂ * a₁ + a₂ * v₁)).det ≠ 0 := by
    simp [borelMat, Mat2.det, mul_ne_zero hu₂ hu₁, mul_ne_zero hv₂ hv₁]
  exact (mat2_conj_iff p _ _ _ hd3).2 htr

private theorem borelEquiv_trivial_of_c_ne_zero {E : Type*} [Field E] (p : ℕ)
    [Fact (Nat.Prime p)] [CharP E p]
    {x y x' y' : E} {A : Mat2 E} (hA : A.det ≠ 0) (hc : A.c ≠ 0)
    (hmat : Mat2.mul (Mat2.mul A (redMat x y)) (Mat2.inv (Mat2.frob p A)) = redMat x' y') :
    BorelEquiv p x y 1 0 := by
  rw [mat2_conj_iff p A _ _ hA] at hmat
  have h21 := congrArg Mat2.c hmat
  have h22 := congrArg Mat2.d hmat
  simp only [Mat2.mul, Mat2.frob, redMat, zero_mul, mul_zero, add_zero, zero_add,
    one_mul, mul_one] at h21 h22
  rw [borelEquiv_iff]
  refine ⟨A.c, 1, A.d, hc, one_ne_zero, one_pow p, ?_, ?_⟩
  · rw [one_mul]; exact h21.symm
  · unfold twistedAS
    rw [mul_zero, one_mul, ← add_sub_assoc, h22, sub_self]

private theorem gl2Equiv_iff_borelEquiv {E : Type*} [Field E] (p : ℕ)
    [Fact (Nat.Prime p)] [CharP E p]
    (x x' y y' : E) :
    GL2Equiv p x y x' y' ↔ BorelEquiv p x y x' y' := by
  constructor
  · rintro ⟨A, hA, hmat⟩
    by_cases hc : A.c = 0
    · have ha : A.a ≠ 0 := by
        intro ha0; apply hA; simp [Mat2.det, ha0, hc]
      have hd : A.d ≠ 0 := by
        intro hd0; apply hA; simp [Mat2.det, hd0, hc]
      have hAborel : A = borelMat A.a A.d A.b := by
        apply mat2_ext <;> simp [borelMat, hc]
      rw [hAborel] at hmat
      exact ⟨A.a, A.d, A.b, ha, hd, hmat⟩
    · have h1 : BorelEquiv p x y 1 0 := borelEquiv_trivial_of_c_ne_zero p hA hc hmat
      have hmat' := (mat2_conj_iff p A _ _ hA).1 hmat
      have hsym := mat2_conj_symm p hA hmat'
      have hAinv_det : (Mat2.inv A).det ≠ 0 := by
        rw [mat2_det_inv A hA]
        exact inv_ne_zero hA
      have hAinv_c : (Mat2.inv A).c ≠ 0 := by
        dsimp [Mat2.inv]
        exact div_ne_zero (neg_ne_zero.2 hc) hA
      have hsym_conj := (mat2_conj_iff p (Mat2.inv A) _ _ hAinv_det).2 hsym
      have h2 : BorelEquiv p x' y' 1 0 :=
        borelEquiv_trivial_of_c_ne_zero p hAinv_det hAinv_c hsym_conj
      exact borelEquiv_trans p h1 (borelEquiv_symm p h2)
  · rintro ⟨u, v, a, hu, hv, hmat⟩
    exact ⟨borelMat u v a, by simp [borelMat, Mat2.det, hu, hv], hmat⟩

/-! ### Part 3: Splitting Criterion & Upper-Triangular Rigidity -/

private theorem split_iff {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (x y : E) (hx : x ≠ 0) :
    GL2Equiv p x y x 0 ↔ ∃ a : E, y = twistedAS p x a := by
  rw [gl2Equiv_iff_borelEquiv, borelEquiv_iff]
  constructor
  · rintro ⟨u, v, a, hu, _, _, hux, hy⟩
    have hup : u ^ p = u := by
      have : x * u ^ p = x * u := by rw [hux, mul_comm]
      exact mul_left_cancel₀ hx this
    have hu_fix : IsFrobFixed p u := hup
    have huinv_fix : IsFrobFixed p u⁻¹ := by
      unfold IsFrobFixed; rw [inv_pow, hup]
    refine ⟨-(u⁻¹ * a), ?_⟩
    rw [mul_zero] at hy
    have huy : u * y = -twistedAS p x a := eq_neg_of_add_eq_zero_left hy.symm
    have hy_eq : y = -(u⁻¹ * twistedAS p x a) := by
      have := congrArg (fun t => u⁻¹ * t) huy
      rw [inv_mul_cancel_left₀ hu, mul_neg] at this
      exact this
    rw [hy_eq, ← twistedAS_smul_fixed p x u⁻¹ a huinv_fix]
    unfold twistedAS
    rw [neg_pow_char_aux p, mul_neg, sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]
  · rintro ⟨a, rfl⟩
    refine ⟨1, 1, -a, one_ne_zero, one_ne_zero, one_pow p, by simp, ?_⟩
    unfold twistedAS
    rw [mul_zero, one_mul, neg_pow_char_aux p, mul_neg, sub_neg_eq_add,
      sub_eq_add_neg, add_assoc, add_left_comm (-(x * a ^ p)), ← add_assoc,
      add_neg_cancel, zero_add, neg_add_cancel]

private theorem rigidity_c_eq_zero {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    {x y x' y' : E} (hnot : ¬ GL2Equiv p x y 1 0) {A : Mat2 E} (hA : A.det ≠ 0)
    (hmat : Mat2.mul (Mat2.mul A (redMat x y)) (Mat2.inv (Mat2.frob p A)) = redMat x' y') :
    A.c = 0 := by
  by_contra hc
  have hb : BorelEquiv p x y 1 0 := borelEquiv_trivial_of_c_ne_zero p hA hc hmat
  exact hnot ((gl2Equiv_iff_borelEquiv p x 1 y 0).2 hb)

/-! ### Part 4: Complete Classification over Any Prime Field F_p -/

private theorem part4_prime_field {E : Type*} [Field E] (p : ℕ) [Fact (Nat.Prime p)] [CharP E p]
    (hfix : ∀ a : E, IsFrobFixed p a) :
    ¬ GL2Equiv p (1 : E) 1 1 0 ∧
    (∀ y : E, y ≠ 0 → GL2Equiv p (1 : E) y 1 1) ∧
    (∀ x y : E, x ≠ 0 → x ≠ 1 → GL2Equiv p x y x 0) ∧
    (∀ x x' : E, x ≠ 0 → x' ≠ 0 → (GL2Equiv p x 0 x' 0 ↔ x = x')) ∧
    (∀ x y : E, x ≠ 0 → GL2Equiv p x y x 0 ∨ (x = 1 ∧ GL2Equiv p x y 1 1)) := by
  have htw1 : ∀ a : E, twistedAS p (1 : E) a = 0 := by
    intro a; unfold twistedAS; rw [one_mul, hfix a, sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a1) M(1, 1) is non-split
    rw [split_iff p 1 1 one_ne_zero]
    rintro ⟨a, ha⟩
    rw [htw1 a] at ha
    exact one_ne_zero ha
  · -- (a2) Every M(1, y) with y ≠ 0 is equivalent to M(1, 1)
    intro y hy
    rw [gl2Equiv_iff_borelEquiv, borelEquiv_iff]
    refine ⟨1, y, 0, one_ne_zero, hy, hfix y, by simp, ?_⟩
    rw [htw1 0, mul_one, one_mul, add_zero]
  · -- (b) Every M(x, y) with x ≠ 0, x ≠ 1 splits
    intro x y hx hx1
    rw [split_iff p x y hx]
    have h1x : (1 : E) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
    refine ⟨y / (1 - x), ?_⟩
    unfold twistedAS
    rw [hfix (y / (1 - x))]
    calc y = ((1 - x) * y) / (1 - x) := by rw [mul_div_cancel_left₀ y h1x]
      _ = (y - x * y) / (1 - x) := by rw [sub_mul, one_mul]
      _ = y / (1 - x) - x * (y / (1 - x)) := by rw [sub_div, mul_div_assoc]
  · -- (c1) Split classes M(x, 0) and M(x', 0) are equivalent iff x = x'
    intro x x' hx hx'
    rw [gl2Equiv_iff_borelEquiv, borelEquiv_iff]
    constructor
    · rintro ⟨u, _, _, hu, _, _, hux, _⟩
      rw [hfix u] at hux
      rw [mul_comm x' u] at hux
      exact (mul_left_cancel₀ hu hux).symm
    · rintro rfl
      refine ⟨1, 1, 0, one_ne_zero, one_ne_zero, one_pow p, by simp, ?_⟩
      unfold twistedAS
      simp [zero_pow_prime p]
  · -- (c2) Exhaustiveness: every M(x, y) is either split or (x = 1 and equivalent to M(1, 1))
    intro x y hx
    by_cases hx1 : x = 1
    · subst hx1
      by_cases hy : y = 0
      · subst hy
        left
        rw [split_iff p 1 0 one_ne_zero]
        exact ⟨0, (htw1 0).symm⟩
      · right
        refine ⟨rfl, ?_⟩
        rw [gl2Equiv_iff_borelEquiv, borelEquiv_iff]
        refine ⟨1, y, 0, one_ne_zero, hy, hfix y, by simp, ?_⟩
        rw [htw1 0, mul_one, one_mul, add_zero]
    · left
      rw [split_iff p x y hx]
      have h1x : (1 : E) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
      refine ⟨y / (1 - x), ?_⟩
      unfold twistedAS
      rw [hfix (y / (1 - x))]
      calc y = ((1 - x) * y) / (1 - x) := by rw [mul_div_cancel_left₀ y h1x]
        _ = (y - x * y) / (1 - x) := by rw [sub_mul, one_mul]
        _ = y / (1 - x) - x * (y / (1 - x)) := by rw [sub_div, mul_div_assoc]

private theorem main_proved : type_of% @OMA.S_mo_165115.main := by
  intro E _ p _ _
  refine ⟨⟨unip_gauge_formula p, twistedAS_add p, twistedAS_smul_fixed p, unipEquiv_iff p⟩,
    ?_, ?_, part4_prime_field p⟩
  · intro x x' y y' _ _
    exact ⟨gl2Equiv_iff_borelEquiv p x x' y y',
      (gl2Equiv_iff_borelEquiv p x x' y y').trans (borelEquiv_iff p x y x' y')⟩
  · intro x y hx
    exact ⟨split_iff p x y hx, fun hnot _ _ _ _ hA hmat => rigidity_c_eq_zero p hnot hA hmat⟩

end OMA.P_mo_165115

theorem OMA.solution : type_of% @OMA.S_mo_165115.main := OMA.P_mo_165115.main_proved
