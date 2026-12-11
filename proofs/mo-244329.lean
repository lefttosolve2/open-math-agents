import OMAStatements.S_mo_244329

namespace OMA.P_mo_244329

open OMA.S_mo_244329

/-! ### Part 1 & 2: Binary forms, weighted projective equivalence, and hyperelliptic involution -/

private lemma evalBinaryForm_scale {k : Type} [CommRing k] (g : ℕ)
    (f : Fin (2 * g + 3) → k) (t : k) (p : k × k) :
    evalBinaryForm g f (t * p.1, t * p.2) = t ^ (2 * g + 2) * evalBinaryForm g f p := by
  unfold evalBinaryForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hle : i.val ≤ 2 * g + 2 := Nat.le_of_lt_succ i.isLt
  have hpow : t ^ i.val * t ^ (2 * g + 2 - i.val) = t ^ (2 * g + 2) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [mul_pow, mul_pow, ← hpow]
  simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma neg_one_sq_eq_one {k : Type} [CommRing k] : (-1 : k) ^ 2 = 1 := by
  rw [sq, neg_mul_neg, one_mul]

private lemma evalBinaryForm_neg {k : Type} [CommRing k] (g : ℕ)
    (f : Fin (2 * g + 3) → k) (p : k × k) :
    evalBinaryForm g f (-p.1, -p.2) = evalBinaryForm g f p := by
  have hneg : (-p.1, -p.2) = ((-1 : k) * p.1, (-1 : k) * p.2) := by
    simp
  rw [hneg, evalBinaryForm_scale]
  have hpow : (-1 : k) ^ (2 * g + 2) = 1 := by
    have h2 : 2 * g + 2 = 2 * (g + 1) := by omega
    rw [h2, pow_mul, neg_one_sq_eq_one, one_pow]
  rw [hpow, one_mul]

private lemma onHyperellCurve_of_wProjEq {k : Type} [Field k] (g : ℕ)
    (f : Fin (2 * g + 3) → k) {p q : k × k × k}
    (heq : WProjEq g p q) (hp : OnHyperellCurve g f p) :
    OnHyperellCurve g f q := by
  rcases heq with ⟨t, ht, h1, h2, h3⟩
  rcases hp with ⟨hnz, hcurve⟩
  constructor
  · rcases hnz with hx | hz
    · exact Or.inl (by rw [h1]; exact mul_ne_zero ht hx)
    · exact Or.inr (by rw [h2]; exact mul_ne_zero ht hz)
  · rw [h1, h2, h3]
    have hsc := evalBinaryForm_scale g f t (p.1, p.2.1)
    rw [hsc, mul_pow, ← pow_mul, hcurve]
    have hexp : (g + 1) * 2 = 2 * g + 2 := by omega
    rw [hexp]

private lemma onHyperellCurve_inv {k : Type} [CommRing k] (g : ℕ)
    (f : Fin (2 * g + 3) → k) {p : k × k × k} (hp : OnHyperellCurve g f p) :
    OnHyperellCurve g f (hyperellInv p) := by
  rcases hp with ⟨hnz, hcurve⟩
  refine ⟨hnz, ?_⟩
  change (-p.2.2) ^ 2 = evalBinaryForm g f (p.1, p.2.1)
  rw [neg_sq]
  exact hcurve

private lemma hyperellInv_invol {k : Type} [CommRing k] (p : k × k × k) :
    hyperellInv (hyperellInv p) = p := by
  rcases p with ⟨x, z, y⟩
  simp [hyperellInv]

private lemma not_wProjEq_hyperellInv {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (g : ℕ)
    (p : k × k × k) (hnz : p.1 ≠ 0 ∨ p.2.1 ≠ 0) (hy : p.2.2 ≠ 0) :
    ¬ WProjEq g p (hyperellInv p) := by
  rintro ⟨t, _, h1, h2', h3⟩
  have ht1 : t = 1 := by
    rcases hnz with hx | hz
    · have h : t * p.1 = 1 * p.1 := by rw [one_mul]; exact h1.symm
      exact mul_right_cancel₀ hx h
    · have h : t * p.2.1 = 1 * p.2.1 := by rw [one_mul]; exact h2'.symm
      exact mul_right_cancel₀ hz h
  subst ht1
  simp only [hyperellInv, one_pow, one_mul] at h3
  have h2y : (2 : k) * p.2.2 = 0 := by
    calc (2 : k) * p.2.2 = p.2.2 + p.2.2 := two_mul _
      _ = (-p.2.2) + p.2.2 := by rw [h3]
      _ = 0 := neg_add_cancel _
  exact mul_ne_zero h2 hy h2y

/-! ### Part 3: Odd vs. even genus dichotomy for PGL_2-descent -/

private lemma neg_one_pow_succ_of_odd {k : Type} [CommRing k] {g : ℕ} (hg : Odd g) :
    (-1 : k) ^ (g + 1) = 1 := by
  rcases hg with ⟨m, rfl⟩
  have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  rw [h2, pow_mul, neg_one_sq_eq_one, one_pow]

private lemma neg_one_pow_succ_of_even {k : Type} [CommRing k] {g : ℕ} (hg : Even g) :
    (-1 : k) ^ (g + 1) = -1 := by
  rcases hg with ⟨m, rfl⟩
  have h2 : m + m = 2 * m := by omega
  rw [h2, pow_succ, pow_mul, neg_one_sq_eq_one, one_pow, one_mul]

private lemma neg_one_ne_zero_of_field {k : Type} [Field k] : (-1 : k) ≠ 0 :=
  neg_ne_zero.mpr one_ne_zero

private lemma odd_negOne_trivial {k : Type} [Field k] {g : ℕ} (hg : Odd g)
    (p : k × k × k) : WProjEq g p (sl2ActWProj (mat2NegOne k) p) := by
  refine ⟨-1, neg_one_ne_zero_of_field, ?_, ?_, ?_⟩
  · simp [sl2ActWProj, mat2NegOne]
  · simp [sl2ActWProj, mat2NegOne]
  · simp [sl2ActWProj, neg_one_pow_succ_of_odd hg]

private lemma odd_pgl2_descent {k : Type} [Field k] {g : ℕ} (hg : Odd g)
    (A : Mat2 k) (p : k × k × k) :
    WProjEq g (sl2ActWProj A p) (sl2ActWProj (mat2Mul (mat2NegOne k) A) p) := by
  refine ⟨-1, neg_one_ne_zero_of_field, ?_, ?_, ?_⟩
  · change (-1 * A.a + 0 * A.c) * p.1 + (-1 * A.b + 0 * A.d) * p.2.1 =
      -1 * (A.a * p.1 + A.b * p.2.1)
    simp [mul_add]
  · change (0 * A.a + -1 * A.c) * p.1 + (0 * A.b + -1 * A.d) * p.2.1 =
      -1 * (A.c * p.1 + A.d * p.2.1)
    simp [mul_add]
  · change p.2.2 = (-1 : k) ^ (g + 1) * p.2.2
    rw [neg_one_pow_succ_of_odd hg, one_mul]

private lemma even_negOne_is_inv {k : Type} [Field k] {g : ℕ} (hg : Even g)
    (p : k × k × k) : WProjEq g (hyperellInv p) (sl2ActWProj (mat2NegOne k) p) := by
  refine ⟨-1, neg_one_ne_zero_of_field, ?_, ?_, ?_⟩
  · simp [sl2ActWProj, mat2NegOne, hyperellInv]
  · simp [sl2ActWProj, mat2NegOne, hyperellInv]
  · simp [sl2ActWProj, hyperellInv, neg_one_pow_succ_of_even hg]

private lemma even_negOne_nontrivial {k : Type} [Field k] (h2 : (2 : k) ≠ 0) {g : ℕ}
    (hg : Even g) (p : k × k × k) (hnz : p.1 ≠ 0 ∨ p.2.1 ≠ 0) (hy : p.2.2 ≠ 0) :
    ¬ WProjEq g p (sl2ActWProj (mat2NegOne k) p) := by
  rintro ⟨t, _, h1, h2', h3⟩
  simp only [sl2ActWProj, mat2NegOne, neg_mul, one_mul, zero_mul, add_zero, zero_add] at h1 h2' h3
  have ht : t = -1 := by
    rcases hnz with hx | hz
    · have h : t * p.1 = (-1) * p.1 := by rw [neg_one_mul]; exact h1.symm
      exact mul_right_cancel₀ hx h
    · have h : t * p.2.1 = (-1) * p.2.1 := by rw [neg_one_mul]; exact h2'.symm
      exact mul_right_cancel₀ hz h
  subst ht
  rw [neg_one_pow_succ_of_even hg, neg_one_mul] at h3
  have h2y : (2 : k) * p.2.2 = 0 := by
    calc (2 : k) * p.2.2 = p.2.2 + p.2.2 := two_mul _
      _ = (-p.2.2) + p.2.2 := by rw [← h3]
      _ = 0 := neg_add_cancel _
  exact mul_ne_zero h2 hy h2y

private lemma odd_iff_negOne_trivial {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (g : ℕ) :
    Odd g ↔ ∀ p : k × k × k, WProjEq g p (sl2ActWProj (mat2NegOne k) p) := by
  constructor
  · exact odd_negOne_trivial
  · intro hall
    rcases Nat.even_or_odd g with heven | hodd
    · exfalso
      exact even_negOne_nontrivial h2 heven (1, 0, 1) (Or.inl one_ne_zero) one_ne_zero (hall (1, 0, 1))
    · exact hodd

/-! ### Part 4: Constructive perfectness of SL_2(k) (char k != 2, 3) -/

private def E12 {k : Type} [CommRing k] (t : k) : Mat2 k := ⟨1, t, 0, 1⟩
private def E21 {k : Type} [CommRing k] (t : k) : Mat2 k := ⟨1, 0, t, 1⟩
private def D2 {k : Type} [Field k] : Mat2 k := ⟨2, 0, 0, (2 : k)⁻¹⟩
private def D2Inv {k : Type} [Field k] : Mat2 k := ⟨(2 : k)⁻¹, 0, 0, 2⟩
private def WMat {k : Type} [CommRing k] : Mat2 k := ⟨0, 1, -1, 0⟩
private def WInv {k : Type} [CommRing k] : Mat2 k := ⟨0, -1, 1, 0⟩

private lemma isSL2_E12 {k : Type} [CommRing k] (t : k) : IsSL2 (E12 t) := by
  simp [IsSL2, E12]

private lemma isSL2_E21 {k : Type} [CommRing k] (t : k) : IsSL2 (E21 t) := by
  simp [IsSL2, E21]

private lemma isSL2_D2 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) : IsSL2 (D2 (k := k)) := by
  simp [IsSL2, D2, mul_inv_cancel₀ h2]

private lemma isSL2_D2Inv {k : Type} [Field k] (h2 : (2 : k) ≠ 0) : IsSL2 (D2Inv (k := k)) := by
  simp [IsSL2, D2Inv, inv_mul_cancel₀ h2]

private lemma isSL2_W {k : Type} [CommRing k] : IsSL2 (WMat (k := k)) := by
  simp [IsSL2, WMat]

private lemma isSL2_WInv {k : Type} [CommRing k] : IsSL2 (WInv (k := k)) := by
  simp [IsSL2, WInv]

private lemma isSL2_mul {k : Type} [CommRing k] {A B : Mat2 k}
    (hA : IsSL2 A) (hB : IsSL2 B) : IsSL2 (mat2Mul A B) := by
  unfold IsSL2 mat2Mul at *
  dsimp only
  let X := A.a * B.a * (A.c * B.b) + A.b * B.c * (A.d * B.d)
  let Y := A.a * A.d * (B.a * B.d) + A.b * A.c * (B.b * B.c)
  let Z := A.a * A.d * (B.b * B.c) + A.b * A.c * (B.a * B.d)
  have h1 : (A.a * B.a + A.b * B.c) * (A.c * B.b + A.d * B.d) = X + Y := by
    dsimp only [X, Y]
    simp only [add_mul, mul_add]
    have ht1 : A.a * B.a * (A.d * B.d) = A.a * A.d * (B.a * B.d) := by
      simp only [mul_left_comm, mul_comm]
    have ht2 : A.b * B.c * (A.c * B.b) = A.b * A.c * (B.b * B.c) := by
      simp only [mul_left_comm, mul_comm]
    rw [ht1, ht2]
    ac_rfl
  have h2 : (A.a * B.b + A.b * B.d) * (A.c * B.a + A.d * B.c) = X + Z := by
    dsimp only [X, Z]
    simp only [add_mul, mul_add]
    have ht1 : A.a * B.b * (A.c * B.a) = A.a * B.a * (A.c * B.b) := by
      simp only [mul_left_comm, mul_comm]
    have ht2 : A.a * B.b * (A.d * B.c) = A.a * A.d * (B.b * B.c) := by
      simp only [mul_left_comm, mul_comm]
    have ht3 : A.b * B.d * (A.c * B.a) = A.b * A.c * (B.a * B.d) := by
      simp only [mul_left_comm, mul_comm]
    have ht4 : A.b * B.d * (A.d * B.c) = A.b * B.c * (A.d * B.d) := by
      simp only [mul_left_comm, mul_comm]
    rw [ht1, ht2, ht3, ht4]
    ac_rfl
  have h3 : (A.a * A.d - A.b * A.c) * (B.a * B.d - B.b * B.c) = Y - Z := by
    dsimp only [Y, Z]
    rw [sub_mul, mul_sub, mul_sub, sub_sub_sub_comm]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  rw [h1, h2, add_sub_add_left_eq_sub, ← h3, hA, hB, one_mul]

private lemma isSL2_negOne {k : Type} [CommRing k] : IsSL2 (mat2NegOne k) := by
  simp [IsSL2, mat2NegOne]

private lemma two_mul_two_eq_three_add_one {k : Type} [CommRing k] :
    (2 : k) * 2 = 3 + 1 := by
  have h2 : (2 : k) = 1 + 1 := (one_add_one_eq_two).symm
  have h3 : (3 : k) = 2 + 1 := by norm_cast
  rw [h3, h2]
  simp only [add_mul, mul_add, one_mul, add_assoc]

private lemma sl2Char_E12 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {χ : Mat2 k → k} (hχ : IsSL2Char χ) (t : k) : χ (E12 t) = 1 := by
  let s : k := t / 3
  have hcomm : mat2Mul (mat2Mul (D2 (k := k)) (E12 s)) (mat2Mul (D2Inv (k := k)) (E12 (-s))) = E12 t := by
    unfold mat2Mul D2 D2Inv E12
    dsimp only
    congr 1
    · simp [mul_inv_cancel₀ h2]
    · have h3s : (3 : k) * s = t := mul_div_cancel₀ t h3
      have hmul2 : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
      simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
      calc 2 * ((2 : k)⁻¹ * -s) + 2 * s * 2
          = (2 * (2 : k)⁻¹) * (-s) + ((2 : k) * 2) * s := by
            ac_rfl
        _ = 1 * (-s) + (3 + 1) * s := by rw [hmul2, two_mul_two_eq_three_add_one]
        _ = (-s) + (3 * s + s) := by rw [one_mul, add_mul, one_mul]
        _ = 3 * s := by rw [add_comm (3 * s) s, ← add_assoc, neg_add_cancel, zero_add]
        _ = t := h3s
    · simp
    · simp [inv_mul_cancel₀ h2]
  have hD : χ (D2 (k := k)) * χ (D2Inv (k := k)) = 1 := by
    rw [← hχ.2 _ _ (isSL2_D2 h2) (isSL2_D2Inv h2)]
    have h1 : mat2Mul (D2 (k := k)) (D2Inv (k := k)) = mat2One k := by
      unfold mat2Mul D2 D2Inv mat2One
      simp [mul_inv_cancel₀ h2, inv_mul_cancel₀ h2]
    rw [h1, hχ.1]
  have hE : χ (E12 s) * χ (E12 (-s)) = 1 := by
    rw [← hχ.2 _ _ (isSL2_E12 s) (isSL2_E12 (-s))]
    have h1 : mat2Mul (E12 s) (E12 (-s)) = mat2One k := by
      unfold mat2Mul E12 mat2One
      simp
    rw [h1, hχ.1]
  rw [← hcomm,
      hχ.2 _ _ (isSL2_mul (isSL2_D2 h2) (isSL2_E12 s)) (isSL2_mul (isSL2_D2Inv h2) (isSL2_E12 (-s))),
      hχ.2 _ _ (isSL2_D2 h2) (isSL2_E12 s),
      hχ.2 _ _ (isSL2_D2Inv h2) (isSL2_E12 (-s))]
  calc χ (D2 (k := k)) * χ (E12 s) * (χ (D2Inv (k := k)) * χ (E12 (-s)))
      = (χ (D2 (k := k)) * χ (D2Inv (k := k))) * (χ (E12 s) * χ (E12 (-s))) := by
        ac_rfl
    _ = 1 * 1 := by rw [hD, hE]
    _ = 1 := one_mul 1

private lemma sl2Char_E21 {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {χ : Mat2 k → k} (hχ : IsSL2Char χ) (t : k) : χ (E21 t) = 1 := by
  let s : k := t / 3
  have hcomm : mat2Mul (mat2Mul (D2Inv (k := k)) (E21 s)) (mat2Mul (D2 (k := k)) (E21 (-s))) = E21 t := by
    unfold mat2Mul D2 D2Inv E21
    dsimp only
    congr 1
    · simp [inv_mul_cancel₀ h2]
    · simp
    · have h3s : (3 : k) * s = t := mul_div_cancel₀ t h3
      have hmul2 : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ h2
      simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
      calc 2 * s * 2 + 2 * ((2 : k)⁻¹ * -s)
          = ((2 : k) * 2) * s + (2 * (2 : k)⁻¹) * (-s) := by
            ac_rfl
        _ = (3 + 1) * s + 1 * (-s) := by rw [hmul2, two_mul_two_eq_three_add_one]
        _ = (3 * s + s) + (-s) := by rw [add_mul, one_mul, one_mul]
        _ = 3 * s := by rw [add_assoc, add_neg_cancel, add_zero]
        _ = t := h3s
    · simp [mul_inv_cancel₀ h2]
  have hD : χ (D2Inv (k := k)) * χ (D2 (k := k)) = 1 := by
    rw [← hχ.2 _ _ (isSL2_D2Inv h2) (isSL2_D2 h2)]
    have h1 : mat2Mul (D2Inv (k := k)) (D2 (k := k)) = mat2One k := by
      unfold mat2Mul D2 D2Inv mat2One
      simp [mul_inv_cancel₀ h2, inv_mul_cancel₀ h2]
    rw [h1, hχ.1]
  have hE : χ (E21 s) * χ (E21 (-s)) = 1 := by
    rw [← hχ.2 _ _ (isSL2_E21 s) (isSL2_E21 (-s))]
    have h1 : mat2Mul (E21 s) (E21 (-s)) = mat2One k := by
      unfold mat2Mul E21 mat2One
      simp
    rw [h1, hχ.1]
  rw [← hcomm,
      hχ.2 _ _ (isSL2_mul (isSL2_D2Inv h2) (isSL2_E21 s)) (isSL2_mul (isSL2_D2 h2) (isSL2_E21 (-s))),
      hχ.2 _ _ (isSL2_D2Inv h2) (isSL2_E21 s),
      hχ.2 _ _ (isSL2_D2 h2) (isSL2_E21 (-s))]
  calc χ (D2Inv (k := k)) * χ (E21 s) * (χ (D2 (k := k)) * χ (E21 (-s)))
      = (χ (D2Inv (k := k)) * χ (D2 (k := k))) * (χ (E21 s) * χ (E21 (-s))) := by
        ac_rfl
    _ = 1 * 1 := by rw [hD, hE]
    _ = 1 := one_mul 1

private lemma sl2Char_of_c_ne_zero {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {χ : Mat2 k → k} (hχ : IsSL2Char χ) {A : Mat2 k} (hA : IsSL2 A) (hc : A.c ≠ 0) :
    χ A = 1 := by
  have hdecomp : mat2Mul (mat2Mul (E12 ((A.a - 1) / A.c)) (E21 A.c)) (E12 ((A.d - 1) / A.c)) = A := by
    unfold mat2Mul E12 E21
    dsimp only
    rcases A with ⟨a, b, c, d⟩
    dsimp only at hA hc ⊢
    congr 1
    · simp only [mul_one, mul_zero, add_zero]
      rw [div_mul_cancel₀ _ hc, add_sub_cancel]
    · simp only [mul_one, mul_zero, zero_add]
      rw [div_mul_cancel₀ _ hc, add_sub_cancel]
      have hmul : (a * ((d - 1) / c) + (a - 1) / c) * c = b * c := by
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc, mul_sub, mul_one]
        unfold IsSL2 at hA
        dsimp only at hA
        rw [sub_add_sub_cancel, ← hA, sub_sub_cancel]
      exact mul_right_cancel₀ hc hmul
    · simp
    · simp only [one_mul, zero_add, mul_zero, mul_one]
      rw [mul_div_cancel₀ _ hc, sub_add_cancel]
  rw [← hdecomp,
      hχ.2 _ _ (isSL2_mul (isSL2_E12 _) (isSL2_E21 _)) (isSL2_E12 _),
      hχ.2 _ _ (isSL2_E12 _) (isSL2_E21 _),
      sl2Char_E12 h2 h3 hχ, sl2Char_E21 h2 h3 hχ, sl2Char_E12 h2 h3 hχ, one_mul, one_mul]

private lemma sl2Char_trivial {k : Type} [Field k] [DecidableEq k]
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (χ : Mat2 k → k) (hχ : IsSL2Char χ) (A : Mat2 k) (hA : IsSL2 A) : χ A = 1 := by
  by_cases hc : A.c = 0
  · have ha0 : A.a ≠ 0 := by
      intro ha
      unfold IsSL2 at hA
      rw [ha, hc] at hA
      simp at hA
    have hW : χ (WMat (k := k)) = 1 := by
      have hdecomp : mat2Mul (mat2Mul (E12 (1 : k)) (E21 (-1 : k))) (E12 (1 : k)) = WMat := by
        unfold mat2Mul E12 E21 WMat
        simp
      rw [← hdecomp,
          hχ.2 _ _ (isSL2_mul (isSL2_E12 _) (isSL2_E21 _)) (isSL2_E12 _),
          hχ.2 _ _ (isSL2_E12 _) (isSL2_E21 _),
          sl2Char_E12 h2 h3 hχ, sl2Char_E21 h2 h3 hχ, one_mul, one_mul]
    have hWInv : χ (WInv (k := k)) = 1 := by
      have hmul : mat2Mul (WInv (k := k)) (WMat (k := k)) = mat2One k := by
        unfold mat2Mul WInv WMat mat2One
        simp
      have h1 : χ (WInv (k := k)) * χ (WMat (k := k)) = 1 := by
        rw [← hχ.2 _ _ isSL2_WInv isSL2_W, hmul, hχ.1]
      rw [hW, mul_one] at h1
      exact h1
    let B : Mat2 k := mat2Mul WMat A
    have hB : IsSL2 B := isSL2_mul isSL2_W hA
    have hBc : B.c ≠ 0 := by
      change -1 * A.a + 0 * A.c ≠ 0
      simpa using neg_ne_zero.mpr ha0
    have hχB : χ B = 1 := sl2Char_of_c_ne_zero h2 h3 hχ hB hBc
    have hAeq : mat2Mul WInv B = A := by
      unfold B mat2Mul WInv WMat
      rcases A with ⟨a, b, c, d⟩
      simp
    rw [← hAeq, hχ.2 _ _ isSL2_WInv hB, hWInv, hχB, one_mul]
  · exact sl2Char_of_c_ne_zero h2 h3 hχ hA hc

end OMA.P_mo_244329

theorem OMA.solution : type_of% @OMA.S_mo_244329.main := by
  open OMA.S_mo_244329 OMA.P_mo_244329 in
  intro k _ _ h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Weighted projective invariance & nontrivial hyperelliptic involution
    intro g f
    exact ⟨fun _ _ => onHyperellCurve_of_wProjEq g f,
      fun _ => onHyperellCurve_inv g f,
      hyperellInv_invol,
      not_wProjEq_hyperellInv h2 g⟩
  · -- Part 2: -I_2 acts trivially on every binary form of degree 2g + 2
    exact evalBinaryForm_neg
  · -- Part 3: Exact odd vs. even genus dichotomy
    intro g
    exact ⟨odd_iff_negOne_trivial h2 g,
      odd_pgl2_descent,
      even_negOne_is_inv,
      even_negOne_nontrivial h2⟩
  · -- Part 4: Perfectness of SL_2(k) and impossibility of twisting away the even-genus obstruction
    intro h3
    refine ⟨sl2Char_trivial h2 h3, ?_⟩
    intro g hg χ hχ p hnz hy
    have hneg1 : χ (mat2NegOne k) = 1 := sl2Char_trivial h2 h3 χ hχ (mat2NegOne k) isSL2_negOne
    have hact : sl2TwistedAct χ (mat2NegOne k) p = sl2ActWProj (mat2NegOne k) p := by
      simp [sl2TwistedAct, sl2ActWProj, hneg1]
    rw [hact]
    exact ⟨even_negOne_is_inv hg p, even_negOne_nontrivial h2 hg p hnz hy⟩
