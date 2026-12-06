import OMAStatements.S_mo_496450

-- Proof of mo-496450: Positive rank of E_k : y^2 = x^3 - a_k^2 for all k >= 1
-- Via the explicit rational point P = (a_k^2 + b_k^2, b_k (3 a_k^2 - b_k^2))
-- and the elementary 2-adic formal group of y^2 = x^3 + D showing 2P has infinite order.

namespace OMA_mo_496450

open OMA.S_mo_496450

private def ValGe (k : ℕ) (a : ℚ) : Prop :=
  Odd (a / (2 : ℚ) ^ k).den

private def IsUnit2 (a : ℚ) : Prop :=
  Odd a.den ∧ Odd a.num.natAbs

private lemma odd_den_int (m : ℤ) : Odd (m : ℚ).den := by
  simp

private lemma odd_den_nat (m : ℕ) : Odd (m : ℚ).den := by
  simp

private lemma odd_den_neg {a : ℚ} (h : Odd a.den) : Odd (-a).den := by
  simpa using h

private lemma odd_den_add {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a + b).den := by
  have hd : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
  exact Odd.of_dvd_nat (ha.mul hb) hd

private lemma odd_den_sub {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a - b).den := by
  rw [sub_eq_add_neg]
  exact odd_den_add ha (odd_den_neg hb)

private lemma odd_den_mul {a b : ℚ} (ha : Odd a.den) (hb : Odd b.den) : Odd (a * b).den := by
  have hd : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
  exact Odd.of_dvd_nat (ha.mul hb) hd

private lemma isUnit2_ne_zero {a : ℚ} (h : IsUnit2 a) : a ≠ 0 := by
  intro ha
  rw [ha] at h
  simp [IsUnit2] at h

private lemma odd_den_inv_of_isUnit2 {a : ℚ} (h : IsUnit2 a) : Odd a⁻¹.den := by
  have ha : a ≠ 0 := isUnit2_ne_zero h
  have hnum_ne : (a.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr ha)
  have hmul : a⁻¹ * (a.num : ℚ) = (a.den : ℚ) := by
    have haq : a * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
    calc a⁻¹ * (a.num : ℚ) = a⁻¹ * (a * (a.den : ℚ)) := by rw [haq]
      _ = (a⁻¹ * a) * (a.den : ℚ) := by ring
      _ = (a.den : ℚ) := by rw [inv_mul_cancel₀ ha, one_mul]
  have hmul2 : (a⁻¹.num : ℚ) * (a.num : ℚ) = (a.den : ℚ) * (a⁻¹.den : ℚ) := by
    have h1 := Rat.mul_den_eq_num a⁻¹
    have hd : (a⁻¹.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a⁻¹.den_nz
    calc (a⁻¹.num : ℚ) * (a.num : ℚ)
        = (a⁻¹ * (a⁻¹.den : ℚ)) * (a.num : ℚ) := by rw [h1]
      _ = (a⁻¹ * (a.num : ℚ)) * (a⁻¹.den : ℚ) := by ring
      _ = (a.den : ℚ) * (a⁻¹.den : ℚ) := by rw [hmul]
  have hint : a⁻¹.num * a.num = (a.den : ℤ) * (a⁻¹.den : ℤ) := by exact_mod_cast hmul2
  have hnat := congrArg Int.natAbs hint
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hnat
  have hcop : Nat.Coprime a⁻¹.num.natAbs a⁻¹.den := a⁻¹.reduced
  have hdvd : a⁻¹.den ∣ a.num.natAbs := by
    have h1 : a⁻¹.den ∣ a⁻¹.num.natAbs * a.num.natAbs := by
      rw [hnat]; exact dvd_mul_left _ _
    exact hcop.symm.dvd_of_dvd_mul_left h1
  exact Odd.of_dvd_nat h.2 hdvd

private lemma valGe_zero_iff (a : ℚ) : ValGe 0 a ↔ Odd a.den := by
  simp [ValGe]

private lemma valGe_zero_val (k : ℕ) : ValGe k 0 := by
  simp [ValGe]

private lemma valGe_mono {j k : ℕ} {a : ℚ} (hjk : j ≤ k) (h : ValGe k a) : ValGe j a := by
  unfold ValGe at h ⊢
  have heq : a / (2 : ℚ) ^ j = (a / (2 : ℚ) ^ k) * ((2 ^ (k - j) : ℕ) : ℚ) := by
    have h2 : (2 : ℚ) ^ k = (2 : ℚ) ^ j * (2 : ℚ) ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    push_cast
    rw [h2]
    field_simp
  rw [heq]
  exact odd_den_mul h (odd_den_nat _)

private lemma valGe_add {k : ℕ} {a b : ℚ} (ha : ValGe k a) (hb : ValGe k b) : ValGe k (a + b) := by
  unfold ValGe at ha hb ⊢
  rw [add_div]
  exact odd_den_add ha hb

private lemma valGe_neg {k : ℕ} {a : ℚ} (ha : ValGe k a) : ValGe k (-a) := by
  unfold ValGe at ha ⊢
  rw [neg_div]
  exact odd_den_neg ha

private lemma valGe_sub {k : ℕ} {a b : ℚ} (ha : ValGe k a) (hb : ValGe k b) : ValGe k (a - b) := by
  unfold ValGe at ha hb ⊢
  rw [sub_div]
  exact odd_den_sub ha hb

private lemma valGe_mul {j k : ℕ} {a b : ℚ} (ha : ValGe j a) (hb : ValGe k b) :
    ValGe (j + k) (a * b) := by
  unfold ValGe at ha hb ⊢
  rw [pow_add, mul_div_mul_comm]
  exact odd_den_mul ha hb

private lemma valGe_int_mul {k : ℕ} (m : ℤ) {a : ℚ} (ha : ValGe k a) : ValGe k ((m : ℚ) * a) := by
  have hm : ValGe 0 (m : ℚ) := (valGe_zero_iff _).mpr (odd_den_int m)
  simpa using valGe_mul hm ha

private lemma valGe_div_isUnit2 {k : ℕ} {a u : ℚ} (ha : ValGe k a) (hu : IsUnit2 u) :
    ValGe k (a / u) := by
  unfold ValGe at ha ⊢
  rw [div_right_comm, div_eq_mul_inv]
  exact odd_den_mul ha (odd_den_inv_of_isUnit2 hu)

private lemma isUnit2_add_of_valGe_one {u a : ℚ} (hu : IsUnit2 u) (ha : ValGe 1 a) :
    IsUnit2 (u + a) := by
  unfold ValGe at ha
  simp only [pow_one] at ha
  set b := a / 2
  have hab : a = 2 * b := by dsimp [b]; ring
  have hden : Odd (u + a).den := by
    rw [hab]
    exact odd_den_add hu.1 (odd_den_mul (odd_den_nat 2) ha)
  refine ⟨hden, ?_⟩
  have hmul : (u + a) * ((u.den : ℚ) * (b.den : ℚ)) =
      ((u.num * (b.den : ℤ) + 2 * b.num * (u.den : ℤ) : ℤ) : ℚ) := by
    have huq : u * (u.den : ℚ) = (u.num : ℚ) := Rat.mul_den_eq_num u
    have hbq : b * (b.den : ℚ) = (b.num : ℚ) := Rat.mul_den_eq_num b
    rw [hab]
    push_cast
    calc (u + 2 * b) * ((u.den : ℚ) * (b.den : ℚ))
        = (u * (u.den : ℚ)) * (b.den : ℚ) + 2 * (b * (b.den : ℚ)) * (u.den : ℚ) := by ring
      _ = (u.num : ℚ) * (b.den : ℚ) + 2 * (b.num : ℚ) * (u.den : ℚ) := by rw [huq, hbq]
  have hmul2 : ((u + a).num : ℚ) * ((u.den : ℚ) * (b.den : ℚ)) =
      ((u.num * (b.den : ℤ) + 2 * b.num * (u.den : ℤ) : ℤ) : ℚ) * ((u + a).den : ℚ) := by
    have hq : (u + a) * ((u + a).den : ℚ) = ((u + a).num : ℚ) := Rat.mul_den_eq_num (u + a)
    calc ((u + a).num : ℚ) * ((u.den : ℚ) * (b.den : ℚ))
        = ((u + a) * ((u + a).den : ℚ)) * ((u.den : ℚ) * (b.den : ℚ)) := by rw [hq]
      _ = ((u + a) * ((u.den : ℚ) * (b.den : ℚ))) * ((u + a).den : ℚ) := by ring
      _ = ((u.num * (b.den : ℤ) + 2 * b.num * (u.den : ℤ) : ℤ) : ℚ) * ((u + a).den : ℚ) := by
        rw [hmul]
  have hint : (u + a).num * ((u.den : ℤ) * (b.den : ℤ)) =
      (u.num * (b.den : ℤ) + 2 * b.num * (u.den : ℤ)) * ((u + a).den : ℤ) := by
    exact_mod_cast hmul2
  have hodd_rhs : Odd ((u.num * (b.den : ℤ) + 2 * b.num * (u.den : ℤ)) * ((u + a).den : ℤ)).natAbs := by
    rw [Int.natAbs_mul]
    have h1 : Odd (u.num * (b.den : ℤ) + 2 * b.num * (u.den : ℤ)).natAbs := by
      have hu_odd : Odd u.num := Int.odd_iff.mpr (by
        have h := Nat.odd_iff.mp hu.2
        omega)
      have hb_odd : Odd (b.den : ℤ) := by
        rcases ha with ⟨k, hk⟩
        exact ⟨k, by exact_mod_cast hk⟩
      have hprod : Odd (u.num * (b.den : ℤ)) := hu_odd.mul hb_odd
      have hsum : Odd (u.num * (b.den : ℤ) + 2 * b.num * (u.den : ℤ)) := by
        rcases hprod with ⟨k, hk⟩
        refine ⟨k + b.num * (u.den : ℤ), ?_⟩
        linarith
      have hm := Int.odd_iff.mp hsum
      exact Nat.odd_iff.mpr (by omega)
    exact h1.mul (by simpa using hden)
  have hnat := congrArg Int.natAbs hint
  rw [← hnat, Int.natAbs_mul] at hodd_rhs
  exact Odd.of_dvd_nat hodd_rhs (dvd_mul_right _ _)

private lemma isUnit2_one : IsUnit2 1 := by
  simp [IsUnit2]

private lemma isUnit2_one_add {a : ℚ} (ha : ValGe 1 a) : IsUnit2 (1 + a) :=
  isUnit2_add_of_valGe_one isUnit2_one ha

private lemma isUnit2_one_sub {a : ℚ} (ha : ValGe 1 a) : IsUnit2 (1 - a) := by
  rw [sub_eq_add_neg]
  exact isUnit2_one_add (valGe_neg ha)

private lemma isUnit2_nat_mul {m : ℕ} {a : ℚ} (hm : Odd m) (ha : IsUnit2 a) :
    IsUnit2 ((m : ℚ) * a) := by
  have h1 : IsUnit2 (m : ℚ) := ⟨by simp, by simpa using hm⟩
  have hden : Odd ((m : ℚ) * a).den := odd_den_mul h1.1 ha.1
  refine ⟨hden, ?_⟩
  have hmul : ((m : ℚ) * a) * (a.den : ℚ) = (((m : ℤ) * a.num : ℤ) : ℚ) := by
    have haq : a * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
    push_cast
    calc (m : ℚ) * a * (a.den : ℚ) = (m : ℚ) * (a * (a.den : ℚ)) := by ring
      _ = (m : ℚ) * (a.num : ℚ) := by rw [haq]
  have hmul2 : (((m : ℚ) * a).num : ℚ) * (a.den : ℚ) =
      (((m : ℤ) * a.num : ℤ) : ℚ) * (((m : ℚ) * a).den : ℚ) := by
    have hq := Rat.mul_den_eq_num ((m : ℚ) * a)
    calc (((m : ℚ) * a).num : ℚ) * (a.den : ℚ)
        = (((m : ℚ) * a) * (((m : ℚ) * a).den : ℚ)) * (a.den : ℚ) := by rw [hq]
      _ = (((m : ℚ) * a) * (a.den : ℚ)) * (((m : ℚ) * a).den : ℚ) := by ring
      _ = (((m : ℤ) * a.num : ℤ) : ℚ) * (((m : ℚ) * a).den : ℚ) := by rw [hmul]
  have hint : ((m : ℚ) * a).num * (a.den : ℤ) = ((m : ℤ) * a.num) * (((m : ℚ) * a).den : ℤ) := by
    exact_mod_cast hmul2
  have hnat := congrArg Int.natAbs hint
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_natCast, Int.natAbs_natCast] at hnat
  have hodd : Odd (m * a.num.natAbs * ((m : ℚ) * a).den) := (hm.mul ha.2).mul hden
  have hodd' : Odd (((m : ℚ) * a).num.natAbs * a.den) := hnat ▸ hodd
  exact Odd.of_dvd_nat hodd' (dvd_mul_right _ _)

private lemma exists_val2_decomp {a : ℚ} (ha : a ≠ 0) (hden : Odd a.den) :
    ∃ r : ℕ, ValGe r a ∧ IsUnit2 (a / (2 : ℚ) ^ r) := by
  have hnum_ne : a.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr ha)
  set r := a.num.natAbs.factorization 2
  have hdvd : 2 ^ r ∣ a.num.natAbs := Nat.ordProj_dvd a.num.natAbs 2
  rcases hdvd with ⟨u, hu⟩
  have hu_odd : Odd u := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨v, hv⟩
    have h2dvd : 2 ^ (r + 1) ∣ a.num.natAbs := by
      refine ⟨v, ?_⟩
      rw [hu, hv]
      ring
    have hle : r + 1 ≤ a.num.natAbs.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hnum_ne).mp h2dvd
    omega
  have h2dvdZ : ((2 ^ r : ℕ) : ℤ) ∣ a.num := Int.natCast_dvd.mpr ⟨u, hu⟩
  have hq_div : a / (2 : ℚ) ^ r = ((a.num / (2 ^ r : ℕ) : ℤ) : ℚ) / (a.den : ℚ) := by
    have haq : a * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
    have hnum_eq : (a.num : ℚ) = ((a.num / (2 ^ r : ℕ) : ℤ) : ℚ) * ((2 ^ r : ℕ) : ℚ) := by
      have := Int.ediv_mul_cancel h2dvdZ
      exact_mod_cast this.symm
    have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have h2ne : (2 : ℚ) ^ r ≠ 0 := by positivity
    apply (div_eq_div_iff h2ne had).mpr
    rw [haq, hnum_eq]
    push_cast
    ring
  have hq_num_abs : (a.num / (2 ^ r : ℕ) : ℤ).natAbs = u := by
    have h1 := Int.ediv_mul_cancel h2dvdZ
    have h2 := congrArg Int.natAbs h1
    rw [Int.natAbs_mul, Int.natAbs_natCast, hu] at h2
    have hpos : 0 < 2 ^ r := by positivity
    exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
  have hden_div : Odd (a / (2 : ℚ) ^ r).den := by
    rw [hq_div, div_eq_mul_inv]
    have hd1 : Odd ((a.num / (2 ^ r : ℕ) : ℤ) : ℚ).den := odd_den_int _
    have hd2 : Odd ((a.den : ℚ)⁻¹).den := by
      have hunit : IsUnit2 (a.den : ℚ) := ⟨by simp, by simpa using hden⟩
      exact odd_den_inv_of_isUnit2 hunit
    exact odd_den_mul hd1 hd2
  refine ⟨r, hden_div, hden_div, ?_⟩
  set c := a / (2 : ℚ) ^ r
  have hmul : c * (a.den : ℚ) = ((a.num / (2 ^ r : ℕ) : ℤ) : ℚ) := by
    have hc : c = ((a.num / (2 ^ r : ℕ) : ℤ) : ℚ) / (a.den : ℚ) := hq_div
    rw [hc]
    have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    field_simp [had]
  have hmul2 : (c.num : ℚ) * (a.den : ℚ) = ((a.num / (2 ^ r : ℕ) : ℤ) : ℚ) * (c.den : ℚ) := by
    have hq := Rat.mul_den_eq_num c
    calc (c.num : ℚ) * (a.den : ℚ) = (c * (c.den : ℚ)) * (a.den : ℚ) := by rw [hq]
      _ = (c * (a.den : ℚ)) * (c.den : ℚ) := by ring
      _ = ((a.num / (2 ^ r : ℕ) : ℤ) : ℚ) * (c.den : ℚ) := by rw [hmul]
  have hint : c.num * (a.den : ℤ) = (a.num / (2 ^ r : ℕ) : ℤ) * (c.den : ℤ) := by
    exact_mod_cast hmul2
  have hnat := congrArg Int.natAbs hint
  rw [Int.natAbs_mul, Int.natAbs_mul, hq_num_abs, Int.natAbs_natCast, Int.natAbs_natCast] at hnat
  have hodd : Odd (u * c.den) := hu_odd.mul hden_div
  have hodd' : Odd (c.num.natAbs * a.den) := hnat ▸ hodd
  exact Odd.of_dvd_nat hodd' (dvd_mul_right _ _)

-- Weierstrass curve W D : y^2 = x^3 + D over ℚ
private def W (D : ℤ) : WeierstrassCurve ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := (D : ℚ) }

private def InE (D : ℤ) (r : ℕ) : (W D).toAffine.Point → Prop
  | .zero => True
  | .some x y _ => y ≠ 0 ∧ ValGe r (-x / y) ∧ ValGe (3 * r) (-1 / y)

private def zCoord {D : ℤ} : (W D).toAffine.Point → ℚ
  | .zero => 0
  | .some x y _ => -x / y

private lemma eq_of_nonsingular {D : ℤ} {x y : ℚ}
    (h : (W D).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + (D : ℚ) := by
  have heq := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [W, WeierstrassCurve.toAffine, zero_mul, add_zero] at heq
  linarith

private lemma negY_W (D : ℤ) (x y : ℚ) : (W D).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, W]

private lemma addX_W (D : ℤ) (x₁ x₂ ℓ : ℚ) :
    (W D).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, W]

private lemma addY_W (D : ℤ) (x₁ x₂ y₁ ℓ : ℚ) :
    (W D).toAffine.addY x₁ x₂ y₁ ℓ = ℓ * (x₁ - (W D).toAffine.addX x₁ x₂ ℓ) - y₁ := by
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, W]
  ring

private lemma vieta_x3w3 {D z₁ z₂ w₁ w₂ α β denZ z₃p w₃p x₁ x₂ : ℚ}
    (hdenZ_eq : denZ = 1 + (D : ℚ) * α ^ 3)
    (hdenZ_ne : denZ ≠ 0) (hβ_ne : β ≠ 0) (hw1_ne : w₁ ≠ 0) (hw2_ne : w₂ ≠ 0)
    (hw₁_line : w₁ = α * z₁ + β) (hw₂_line : w₂ = α * z₂ + β) (hw₃p_line : w₃p = α * z₃p + β)
    (hx₁_zw : x₁ * w₁ = z₁) (hx₂_zw : x₂ * w₂ = z₂)
    (hs1 : (z₁ + z₂ + z₃p) * denZ = -(3 * (D : ℚ) * α ^ 2 * β))
    (hs2 : (z₁ * z₂ + z₂ * z₃p + z₃p * z₁) * denZ = 3 * (D : ℚ) * α * β ^ 2 - α)
    (hs3 : (z₁ * z₂ * z₃p) * denZ = -((D : ℚ) * β ^ 3 - β)) :
    ((α / β) ^ 2 - x₁ - x₂) * w₃p = z₃p := by
  have hsym : (α ^ 2 * (w₁ * w₂ * w₃p) -
      β ^ 2 * (z₁ * w₂ * w₃p + z₂ * w₁ * w₃p + z₃p * w₁ * w₂)) * denZ = 0 := by
    rw [hw₁_line, hw₂_line, hw₃p_line]
    linear_combination
      (α ^ 3 * β ^ 2 - β ^ 4) * hs1 +
      (α ^ 4 * β - 2 * α * β ^ 3) * hs2 +
      (α ^ 5 - 3 * α ^ 2 * β ^ 2) * hs3 +
      (α ^ 2 * β ^ 3) * hdenZ_eq
  have hsym0 : α ^ 2 * (w₁ * w₂ * w₃p) -
      β ^ 2 * (z₁ * w₂ * w₃p + z₂ * w₁ * w₃p + z₃p * w₁ * w₂) = 0 :=
    mul_right_cancel₀ hdenZ_ne (by simpa using hsym)
  have hx1 : x₁ = z₁ / w₁ := eq_div_of_mul_eq hw1_ne hx₁_zw
  have hx2 : x₂ = z₂ / w₂ := eq_div_of_mul_eq hw2_ne hx₂_zw
  rw [hx1, hx2]
  field_simp [hβ_ne, hw1_ne, hw2_ne]
  linarith

private lemma y3w3_of_line {x₁ x₃ y₁ y₃ α β z₃ w₃ : ℚ}
    (hβ_ne : β ≠ 0) (hy3 : y₃ = (α / β) * (x₁ - x₃) - y₁)
    (hline₁ : β * y₁ = α * x₁ - 1) (hw₃ : w₃ = α * z₃ - β) (hx₃w₃ : x₃ * w₃ = z₃) :
    y₃ * w₃ = -1 := by
  have hβy₃ : β * y₃ = 1 - α * x₃ := by
    rw [hy3]
    have h1 : β * (α / β * (x₁ - x₃) - y₁) = α * (x₁ - x₃) - β * y₁ := by
      field_simp [hβ_ne]
    rw [h1, hline₁]
    ring
  have h1 : β * (y₃ * w₃) = -β := by
    calc β * (y₃ * w₃) = (β * y₃) * w₃ := by ring
      _ = (1 - α * x₃) * w₃ := by rw [hβy₃]
      _ = w₃ - α * (x₃ * w₃) := by ring
      _ = (α * z₃ - β) - α * z₃ := by rw [hx₃w₃, hw₃]
      _ = -β := by ring
  exact mul_left_cancel₀ hβ_ne (by linarith)

private lemma add_inE_and_zCoord {D : ℤ} {r : ℕ} (hr : 1 ≤ r)
    {P₁ P₂ : (W D).toAffine.Point} (hP₁ : InE D r P₁) (hP₂ : InE D r P₂) :
    InE D r (P₁ + P₂) ∧ ValGe (7 * r) (zCoord (P₁ + P₂) - (zCoord P₁ + zCoord P₂)) := by
  cases P₁ with
  | zero =>
    refine ⟨?_, ?_⟩
    · change InE D r (0 + P₂); simpa using hP₂
    · have h0 : zCoord (0 + P₂) - (zCoord (0 : (W D).toAffine.Point) + zCoord P₂) = 0 := by
        simp [zCoord]
      change ValGe (7 * r) (zCoord (0 + P₂) - (zCoord (0 : (W D).toAffine.Point) + zCoord P₂))
      rw [h0]
      exact valGe_zero_val (7 * r)
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero =>
      refine ⟨?_, ?_⟩
      · change InE D r (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0); simpa using hP₁
      · have h0 : zCoord (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) -
            (zCoord (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
              zCoord (0 : (W D).toAffine.Point)) = 0 := by
          simp [zCoord]
        change ValGe (7 * r) (zCoord (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + 0) -
          (zCoord (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
            zCoord (0 : (W D).toAffine.Point)))
        rw [h0]
        exact valGe_zero_val (7 * r)
    | some x₂ y₂ h₂ =>
      rcases hP₁ with ⟨hy₁, hz₁, hw₁⟩
      rcases hP₂ with ⟨hy₂, hz₂, hw₂⟩
      by_cases hcancel : x₁ = x₂ ∧ y₁ = -y₂
      · rcases hcancel with ⟨hx, hy⟩
        have hadd : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 :=
          WeierstrassCurve.Affine.Point.add_of_Y_eq hx (by rw [negY_W]; exact hy)
        rw [hadd]
        have hzero : zCoord (0 : (W D).toAffine.Point) -
            (zCoord (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
              zCoord (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)) = 0 := by
          change 0 - (-x₁ / y₁ + -x₂ / y₂) = 0
          rw [hx, hy]
          field_simp [hy₂]
          ring
        refine ⟨trivial, ?_⟩
        rw [hzero]
        exact valGe_zero_val (7 * r)
      · have hne_neg : ¬ (x₁ = x₂ ∧ y₁ = (W D).toAffine.negY x₂ y₂) := by
          rintro ⟨hx, hy⟩
          rw [negY_W] at hy
          exact hcancel ⟨hx, hy⟩
        set ℓ := (W D).toAffine.slope x₁ x₂ y₁ y₂
        set x₃ := (W D).toAffine.addX x₁ x₂ ℓ
        set y₃ := (W D).toAffine.addY x₁ x₂ y₁ ℓ
        have hadd : ∃ h₃, WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
            WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
          by_cases hx : x₁ = x₂
          · have hy : y₁ ≠ (W D).toAffine.negY x₂ y₂ := fun h => hne_neg ⟨hx, h⟩
            exact ⟨_, WeierstrassCurve.Affine.Point.add_of_Y_ne hy⟩
          · exact ⟨_, WeierstrassCurve.Affine.Point.add_of_X_ne hx⟩
        rcases hadd with ⟨h₃, hadd_eq⟩
        rw [hadd_eq]
        set z₁ : ℚ := -x₁ / y₁
        set w₁ : ℚ := -1 / y₁
        set z₂ : ℚ := -x₂ / y₂
        set w₂ : ℚ := -1 / y₂
        have heq₁ : y₁ ^ 2 = x₁ ^ 3 + (D : ℚ) := eq_of_nonsingular h₁
        have heq₂ : y₂ ^ 2 = x₂ ^ 3 + (D : ℚ) := eq_of_nonsingular h₂
        have hw₁_eq : w₁ = z₁ ^ 3 + (D : ℚ) * w₁ ^ 3 := by
          dsimp [z₁, w₁]
          field_simp [hy₁]
          linear_combination -heq₁
        have hw₂_eq : w₂ = z₂ ^ 3 + (D : ℚ) * w₂ ^ 3 := by
          dsimp [z₂, w₂]
          field_simp [hy₂]
          linear_combination -heq₂
        set denα : ℚ := 1 - (D : ℚ) * (w₂ ^ 2 + w₁ * w₂ + w₁ ^ 2)
        have hval_dw : ValGe (6 * r) ((D : ℚ) * (w₂ ^ 2 + w₁ * w₂ + w₁ ^ 2)) := by
          have h1 : ValGe (6 * r) (w₂ ^ 2) := by
            have := valGe_mul hw₂ hw₂
            rw [show 3 * r + 3 * r = 6 * r by omega, ← pow_two] at this
            exact this
          have h2 : ValGe (6 * r) (w₁ * w₂) := by
            have := valGe_mul hw₁ hw₂
            rwa [show 3 * r + 3 * r = 6 * r by omega] at this
          have h3 : ValGe (6 * r) (w₁ ^ 2) := by
            have := valGe_mul hw₁ hw₁
            rw [show 3 * r + 3 * r = 6 * r by omega, ← pow_two] at this
            exact this
          exact valGe_int_mul D (valGe_add (valGe_add h1 h2) h3)
        have hdenα_unit : IsUnit2 denα :=
          isUnit2_one_sub (valGe_mono (by omega) hval_dw)
        have hdenα_ne : denα ≠ 0 := isUnit2_ne_zero hdenα_unit
        set α : ℚ := (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) / denα
        have hval_α : ValGe (2 * r) α := by
          have h1 : ValGe (2 * r) (z₂ ^ 2) := by
            have := valGe_mul hz₂ hz₂
            rw [show r + r = 2 * r by omega, ← pow_two] at this
            exact this
          have h2 : ValGe (2 * r) (z₁ * z₂) := by
            have := valGe_mul hz₁ hz₂
            rwa [show r + r = 2 * r by omega] at this
          have h3 : ValGe (2 * r) (z₁ ^ 2) := by
            have := valGe_mul hz₁ hz₁
            rw [show r + r = 2 * r by omega, ← pow_two] at this
            exact this
          exact valGe_div_isUnit2 (valGe_add (valGe_add h1 h2) h3) hdenα_unit
        set β : ℚ := w₁ - α * z₁
        have hval_β : ValGe (3 * r) β := by
          have hαz : ValGe (3 * r) (α * z₁) := by
            have := valGe_mul hval_α hz₁
            rwa [show 2 * r + r = 3 * r by omega] at this
          exact valGe_sub hw₁ hαz
        have hw₁_line : w₁ = α * z₁ + β := by dsimp [β]; ring
        have hw₂_line : w₂ = α * z₂ + β := by
          have hdiff : (w₂ - w₁) * denα = (z₂ - z₁) * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) := by
            dsimp [denα]
            linear_combination hw₂_eq - hw₁_eq
          have hdiff2 : w₂ - w₁ = α * (z₂ - z₁) := by
            apply mul_right_cancel₀ hdenα_ne
            have hαd : α * denα = z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 := div_mul_cancel₀ _ hdenα_ne
            linear_combination hdiff - (z₂ - z₁) * hαd
          dsimp [β]
          linarith
        have hline₁ : β * y₁ = α * x₁ - 1 := by
          have := congrArg (fun t => t * y₁) hw₁_line
          dsimp [w₁, z₁] at this
          field_simp [hy₁] at this
          linarith
        have hline₂ : β * y₂ = α * x₂ - 1 := by
          have := congrArg (fun t => t * y₂) hw₂_line
          dsimp [w₂, z₂] at this
          field_simp [hy₂] at this
          linarith
        have hα_mul_eq : z₁ = z₂ → w₁ = w₂ → α * (1 - 3 * (D : ℚ) * w₁ ^ 2) = 3 * z₁ ^ 2 := by
          intro hz hw
          have hαd : α * denα = z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 := div_mul_cancel₀ _ hdenα_ne
          have hden_eq : denα = 1 - 3 * (D : ℚ) * w₁ ^ 2 := by
            dsimp [denα]; rw [← hw]; ring
          rw [← hden_eq, hαd, ← hz]
          ring
        have hβ_ne : β ≠ 0 := by
          intro hβ0
          rw [hβ0, zero_mul] at hline₁ hline₂
          have hαx₁ : α * x₁ = 1 := by linarith
          have hαx₂ : α * x₂ = 1 := by linarith
          have hα_ne : α ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hαx₁; norm_num at hαx₁
          have hx_eq : x₁ = x₂ := mul_left_cancel₀ hα_ne (hαx₁.trans hαx₂.symm)
          have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by rw [heq₁, heq₂, hx_eq]
          have hy_or : y₁ = y₂ ∨ y₁ = -y₂ := sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq
          have hy_eq : y₁ = y₂ := by
            rcases hy_or with h | h
            · exact h
            · exact absurd ⟨hx_eq, h⟩ hcancel
          have hz_eq : z₁ = z₂ := by dsimp [z₁, z₂]; rw [hx_eq, hy_eq]
          have hw_eq : w₁ = w₂ := by dsimp [w₁, w₂]; rw [hy_eq]
          have hα_eq := hα_mul_eq hz_eq hw_eq
          have hw1_az1 : w₁ = α * z₁ := by rw [hβ0, add_zero] at hw₁_line; exact hw₁_line
          have h2w1 : 2 * w₁ = 0 := by
            have h1 : w₁ * (1 - 3 * (D : ℚ) * w₁ ^ 2) = 3 * z₁ ^ 3 := by
              calc w₁ * (1 - 3 * (D : ℚ) * w₁ ^ 2)
                  = α * z₁ * (1 - 3 * (D : ℚ) * w₁ ^ 2) := by rw [hw1_az1]
                _ = (α * (1 - 3 * (D : ℚ) * w₁ ^ 2)) * z₁ := by ring
                _ = (3 * z₁ ^ 2) * z₁ := by rw [hα_eq]
                _ = 3 * z₁ ^ 3 := by ring
            linear_combination 3 * hw₁_eq - h1
          have hw1_ne : w₁ ≠ 0 := by dsimp [w₁]; exact div_ne_zero (by norm_num) hy₁
          exact hw1_ne (by linarith)
        have hslope : ℓ = α / β := by
          have hℓ_def : ℓ = (W D).toAffine.slope x₁ x₂ y₁ y₂ := rfl
          rw [hℓ_def, WeierstrassCurve.Affine.slope]
          by_cases hx : x₁ = x₂
          · have hy_ne : y₁ ≠ (W D).toAffine.negY x₂ y₂ := fun h => hne_neg ⟨hx, h⟩
            have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by rw [heq₁, heq₂, hx]
            have hy_eq : y₁ = y₂ := by
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with h | h
              · exact h
              · exact absurd (by rw [negY_W]; exact h) hy_ne
            rw [if_pos hx, if_neg hy_ne, negY_W]
            simp only [W, WeierstrassCurve.toAffine, zero_mul, add_zero, sub_zero, sub_neg_eq_add]
            have hz_eq : z₁ = z₂ := by dsimp [z₁, z₂]; rw [hx, hy_eq]
            have hw_eq : w₁ = w₂ := by dsimp [w₁, w₂]; rw [hy_eq]
            have hα_mul := hα_mul_eq hz_eq hw_eq
            have h2y_ne : y₁ + y₁ ≠ 0 := by intro h; exact hy₁ (by linarith)
            apply (div_eq_div_iff h2y_ne hβ_ne).mpr
            have hβ_mul : β * (1 - 3 * (D : ℚ) * w₁ ^ 2) = -2 * w₁ := by
              have h1 : β * (1 - 3 * (D : ℚ) * w₁ ^ 2) =
                  w₁ * (1 - 3 * (D : ℚ) * w₁ ^ 2) - (α * (1 - 3 * (D : ℚ) * w₁ ^ 2)) * z₁ := by
                dsimp [β]; ring
              rw [h1, hα_mul]
              linear_combination 3 * hw₁_eq
            have hd1_ne : 1 - 3 * (D : ℚ) * w₁ ^ 2 ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hβ_mul
              have hw1_ne : w₁ ≠ 0 := by dsimp [w₁]; exact div_ne_zero (by norm_num) hy₁
              exact hw1_ne (by linarith)
            apply mul_right_cancel₀ hd1_ne
            have hkey : 3 * x₁ ^ 2 * (β * (1 - 3 * (D : ℚ) * w₁ ^ 2)) =
                (y₁ + y₁) * (α * (1 - 3 * (D : ℚ) * w₁ ^ 2)) := by
              rw [hβ_mul, hα_mul]
              dsimp [z₁, w₁]
              field_simp [hy₁]
              ring
            linarith
          · rw [if_neg hx]
            have hxd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
            apply (div_eq_div_iff hxd hβ_ne).mpr
            linear_combination hline₁ - hline₂
        set denZ : ℚ := 1 + (D : ℚ) * α ^ 3
        have hval_dα3 : ValGe (6 * r) ((D : ℚ) * α ^ 3) := by
          have hα2 : ValGe (4 * r) (α ^ 2) := by
            have := valGe_mul hval_α hval_α
            rw [show 2 * r + 2 * r = 4 * r by omega, ← pow_two] at this
            exact this
          have hα3 : ValGe (6 * r) (α ^ 3) := by
            have := valGe_mul hα2 hval_α
            rw [show 4 * r + 2 * r = 6 * r by omega, ← pow_succ] at this
            exact this
          exact valGe_int_mul D hα3
        have hdenZ_unit : IsUnit2 denZ :=
          isUnit2_one_add (valGe_mono (by omega) hval_dα3)
        have hdenZ_ne : denZ ≠ 0 := isUnit2_ne_zero hdenZ_unit
        set err : ℚ := 3 * (D : ℚ) * α ^ 2 * β / denZ
        have hval_err : ValGe (7 * r) err := by
          have hα2 : ValGe (4 * r) (α ^ 2) := by
            have := valGe_mul hval_α hval_α
            rw [show 2 * r + 2 * r = 4 * r by omega, ← pow_two] at this
            exact this
          have hα2β : ValGe (7 * r) (α ^ 2 * β) := by
            have := valGe_mul hα2 hval_β
            rwa [show 4 * r + 3 * r = 7 * r by omega] at this
          have hnum : ValGe (7 * r) (3 * (D : ℚ) * α ^ 2 * β) := by
            have : 3 * (D : ℚ) * α ^ 2 * β = (((3 * D : ℤ) : ℚ)) * (α ^ 2 * β) := by
              push_cast; ring
            rw [this]
            exact valGe_int_mul (3 * D) hα2β
          exact valGe_div_isUnit2 hnum hdenZ_unit
        set z₃ : ℚ := z₁ + z₂ + err
        set z₃p : ℚ := -z₃
        set w₃ : ℚ := α * z₃ - β
        set w₃p : ℚ := -w₃
        -- Vieta relations for z₁, z₂, z₃p as roots of f(z) = z^3 + D*(α*z+β)^3 - (α*z+β)
        have hs1 : (z₁ + z₂ + z₃p) * denZ = -(3 * (D : ℚ) * α ^ 2 * β) := by
          have herr_mul : err * denZ = 3 * (D : ℚ) * α ^ 2 * β := div_mul_cancel₀ _ hdenZ_ne
          have h1 : z₁ + z₂ + z₃p = -err := by dsimp [z₃p, z₃]; ring
          rw [h1]
          linear_combination -herr_mul
        have hf1 : denZ * z₁ ^ 3 + 3 * (D : ℚ) * α ^ 2 * β * z₁ ^ 2 +
            (3 * (D : ℚ) * α * β ^ 2 - α) * z₁ + ((D : ℚ) * β ^ 3 - β) = 0 := by
          dsimp [denZ]
          have h := hw₁_eq
          rw [hw₁_line] at h
          linear_combination -h
        have hf2 : denZ * z₂ ^ 3 + 3 * (D : ℚ) * α ^ 2 * β * z₂ ^ 2 +
            (3 * (D : ℚ) * α * β ^ 2 - α) * z₂ + ((D : ℚ) * β ^ 3 - β) = 0 := by
          dsimp [denZ]
          have h := hw₂_eq
          rw [hw₂_line] at h
          linear_combination -h
        have hs2 : (z₁ * z₂ + z₂ * z₃p + z₃p * z₁) * denZ = 3 * (D : ℚ) * α * β ^ 2 - α := by
          by_cases hz : z₁ = z₂
          · have hw_eq : w₁ = w₂ := by rw [hw₁_line, hw₂_line, hz]
            have hα_mul := hα_mul_eq hz hw_eq
            have hderiv : 3 * denZ * z₁ ^ 2 + 6 * (D : ℚ) * α ^ 2 * β * z₁ +
                (3 * (D : ℚ) * α * β ^ 2 - α) = 0 := by
              dsimp [denZ]
              rw [hw₁_line] at hα_mul
              linear_combination -hα_mul
            rw [hz] at hs1 hderiv ⊢
            linear_combination -hderiv + 2 * z₂ * hs1
          · have hzd : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz
            apply mul_left_cancel₀ hzd
            linear_combination -(hf1 - hf2) + (z₁ ^ 2 - z₂ ^ 2) * hs1
        have hs3 : (z₁ * z₂ * z₃p) * denZ = -((D : ℚ) * β ^ 3 - β) := by
          linear_combination hf1 - z₁ ^ 2 * hs1 + z₁ * hs2
        -- Now prove x₃ * w₃ = z₃ and y₃ * w₃ = -1
        have hx₃_eq : x₃ = (α / β) ^ 2 - x₁ - x₂ := by
          have h1 : x₃ = (W D).toAffine.addX x₁ x₂ ℓ := rfl
          rw [h1, addX_W, hslope]
        have hx₁_zw : x₁ * w₁ = z₁ := by dsimp [w₁, z₁]; field_simp [hy₁]
        have hx₂_zw : x₂ * w₂ = z₂ := by dsimp [w₂, z₂]; field_simp [hy₂]
        have hw1_ne : w₁ ≠ 0 := by dsimp [w₁]; exact div_ne_zero (by norm_num) hy₁
        have hw2_ne : w₂ ≠ 0 := by dsimp [w₂]; exact div_ne_zero (by norm_num) hy₂
        have hx₃w₃ : x₃ * w₃ = z₃ := by
          have hw₃p_line : w₃p = α * z₃p + β := by dsimp [w₃p, w₃, z₃p]; ring
          have hdiv := vieta_x3w3 (rfl : denZ = 1 + (D : ℚ) * α ^ 3)
            hdenZ_ne hβ_ne hw1_ne hw2_ne hw₁_line hw₂_line hw₃p_line
            hx₁_zw hx₂_zw hs1 hs2 hs3
          rw [hx₃_eq]
          have hw3p : w₃p = -w₃ := rfl
          have hz3p : z₃p = -z₃ := rfl
          rw [hw3p, hz3p] at hdiv
          linarith
        have hy₃_lin : y₃ = (α / β) * (x₁ - x₃) - y₁ := by
          have hy3_def : y₃ = (W D).toAffine.addY x₁ x₂ y₁ ℓ := rfl
          rw [hy3_def, addY_W]
          change ℓ * (x₁ - x₃) - y₁ = α / β * (x₁ - x₃) - y₁
          rw [hslope]
        have hy₃w₃ : y₃ * w₃ = -1 :=
          y3w3_of_line hβ_ne hy₃_lin hline₁ rfl hx₃w₃
        have hy₃_ne : y₃ ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hy₃w₃; norm_num at hy₃w₃
        have hw₃_eq : -1 / y₃ = w₃ := by
          field_simp [hy₃_ne]
          linarith
        have hz₃_eq : -x₃ / y₃ = z₃ := by
          calc -x₃ / y₃ = x₃ * (-1 / y₃) := by ring
            _ = x₃ * w₃ := by rw [hw₃_eq]
            _ = z₃ := hx₃w₃
        have hval_z₃ : ValGe r z₃ :=
          valGe_add (valGe_add hz₁ hz₂) (valGe_mono (by omega) hval_err)
        have hval_w₃ : ValGe (3 * r) w₃ := by
          have hαz₃ : ValGe (3 * r) (α * z₃) := by
            have := valGe_mul hval_α hval_z₃
            rwa [show 2 * r + r = 3 * r by omega] at this
          exact valGe_sub hαz₃ hval_β
        refine ⟨⟨hy₃_ne, ?_, ?_⟩, ?_⟩
        · rwa [hz₃_eq]
        · rwa [hw₃_eq]
        · change ValGe (7 * r) (-x₃ / y₃ - (z₁ + z₂))
          rw [hz₃_eq]
          have : z₃ - (z₁ + z₂) = err := by dsimp [z₃]; ring
          rwa [this]

private lemma nsmul_inE_and_zCoord {D : ℤ} {r : ℕ} (hr : 1 ≤ r)
    {P : (W D).toAffine.Point} (hP : InE D r P) (m : ℕ) :
    InE D r (m • P) ∧ ValGe (7 * r) (zCoord (m • P) - (m : ℚ) * zCoord P) := by
  induction m with
  | zero =>
    simp [InE, zCoord, valGe_zero_val]
  | succ m ih =>
    rw [succ_nsmul]
    have hstep := add_inE_and_zCoord hr ih.1 hP
    refine ⟨hstep.1, ?_⟩
    have hrew : zCoord (m • P + P) - ((m + 1 : ℕ) : ℚ) * zCoord P =
        (zCoord (m • P + P) - (zCoord (m • P) + zCoord P)) +
        (zCoord (m • P) - (m : ℚ) * zCoord P) := by
      push_cast; ring
    rw [hrew]
    exact valGe_add hstep.2 ih.2

private lemma prime_nsmul_ne_zero {D : ℤ} {P : (W D).toAffine.Point}
    (hP1 : InE D 1 P) (hz_ne : zCoord P ≠ 0) {q : ℕ} (hq : q.Prime) :
    InE D 1 (q • P) ∧ zCoord (q • P) ≠ 0 := by
  have hval1 : ValGe 1 (zCoord P) := by
    cases P with
    | zero => exact absurd rfl hz_ne
    | some x y h => exact hP1.2.1
  have hz_den : Odd (zCoord P).den := (valGe_zero_iff _).mp (valGe_mono (by omega) hval1)
  rcases exists_val2_decomp hz_ne hz_den with ⟨r, hr_val, hr_unit⟩
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero, div_one] at hr_unit
    have hnum_even : Even (zCoord P).num.natAbs := by
      set b := zCoord P / 2
      have hden_b : Odd b.den := by simpa [ValGe, b] using hval1
      have hmul : (zCoord P) * (b.den : ℚ) = ((2 * b.num : ℤ) : ℚ) := by
        have hbq := Rat.mul_den_eq_num b
        have hzp : zCoord P = 2 * b := by dsimp [b]; ring
        rw [hzp]
        push_cast
        calc 2 * b * (b.den : ℚ) = 2 * (b * (b.den : ℚ)) := by ring
          _ = 2 * (b.num : ℚ) := by rw [hbq]
      have hmul2 : ((zCoord P).num : ℚ) * (b.den : ℚ) =
          ((2 * b.num : ℤ) : ℚ) * ((zCoord P).den : ℚ) := by
        have hq := Rat.mul_den_eq_num (zCoord P)
        calc ((zCoord P).num : ℚ) * (b.den : ℚ)
            = ((zCoord P) * ((zCoord P).den : ℚ)) * (b.den : ℚ) := by rw [hq]
          _ = ((zCoord P) * (b.den : ℚ)) * ((zCoord P).den : ℚ) := by ring
          _ = ((2 * b.num : ℤ) : ℚ) * ((zCoord P).den : ℚ) := by rw [hmul]
      have hint : (zCoord P).num * (b.den : ℤ) = (2 * b.num) * ((zCoord P).den : ℤ) := by
        exact_mod_cast hmul2
      have hnat := congrArg Int.natAbs hint
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
        Int.natAbs_natCast] at hnat
      have h2dvd : 2 ∣ (zCoord P).num.natAbs * b.den := by
        rw [hnat]
        exact ⟨b.num.natAbs * (zCoord P).den, by ring⟩
      have h2dvd_num : 2 ∣ (zCoord P).num.natAbs :=
        (Nat.Prime.dvd_mul Nat.prime_two).mp h2dvd |>.resolve_right
          (fun hd => (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hd)) hden_b)
      exact even_iff_two_dvd.mpr h2dvd_num
    exact (Nat.not_odd_iff_even.mpr hnum_even) hr_unit.2
  -- Show InE D r P using w = z^3 + D w^3
  have hPr : InE D r P := by
    cases P with
    | zero => trivial
    | some x y h =>
      rcases hP1 with ⟨hy, _, hw3⟩
      have hz_val : ValGe r (-x / y) := hr_val
      refine ⟨hy, hz_val, ?_⟩
      set z : ℚ := -x / y
      set w : ℚ := -1 / y
      have heq : y ^ 2 = x ^ 3 + (D : ℚ) := eq_of_nonsingular h
      have hw_eq : w = z ^ 3 + (D : ℚ) * w ^ 3 := by
        dsimp [z, w]
        field_simp [hy]
        linear_combination -heq
      have hz3 : ValGe (3 * r) (z ^ 3) := by
        have h1 : ValGe (2 * r) (z ^ 2) := by
          have := valGe_mul hz_val hz_val
          rw [show r + r = 2 * r by omega, ← pow_two] at this
          exact this
        have h2 := valGe_mul h1 hz_val
        rw [show 2 * r + r = 3 * r by omega, ← pow_succ] at h2
        exact h2
      have hstep : ∀ k : ℕ, 1 ≤ k → ValGe k w → ValGe (min (3 * r) (3 * k)) w := by
        intro k hk hwk
        rw [hw_eq]
        have hw3k : ValGe (3 * k) (w ^ 3) := by
          have h1 : ValGe (2 * k) (w ^ 2) := by
            have := valGe_mul hwk hwk
            rw [show k + k = 2 * k by omega, ← pow_two] at this
            exact this
          have h2 := valGe_mul h1 hwk
          rw [show 2 * k + k = 3 * k by omega, ← pow_succ] at h2
          exact h2
        exact valGe_add (valGe_mono (min_le_left _ _) hz3)
          (valGe_mono (min_le_right _ _) (valGe_int_mul D hw3k))
      have hboot : ∀ n : ℕ, ValGe (min (3 * r) (3 ^ n)) w := by
        intro n
        induction n with
        | zero =>
          exact valGe_mono (by omega) hw3
        | succ n ih =>
          by_cases hle : 3 * r ≤ 3 ^ n
          · have h1 : min (3 * r) (3 ^ n) = 3 * r := min_eq_left hle
            have h2 : min (3 * r) (3 ^ (n + 1)) = 3 * r := min_eq_left (by
              calc 3 * r ≤ 3 ^ n := hle
                _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n))
            rw [h1] at ih
            rwa [h2]
          · have h1 : min (3 * r) (3 ^ n) = 3 ^ n := min_eq_right (by omega)
            rw [h1] at ih
            have hpow_pos : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by omega)
            have := hstep (3 ^ n) hpow_pos ih
            simpa [pow_succ', mul_comm] using this
      have hbig : 3 * r ≤ 3 ^ (3 * r) := by
        have := Nat.lt_pow_self (a := 3) (n := 3 * r) (by omega)
        omega
      have hres := hboot (3 * r)
      rwa [min_eq_left hbig] at hres
  have hmain := nsmul_inE_and_zCoord hr_pos hPr q
  have hqP1 : InE D 1 (q • P) := by
    cases hqP : q • P with
    | zero => trivial
    | some x y h =>
      rw [hqP] at hmain
      exact ⟨hmain.1.1, valGe_mono hr_pos hmain.1.2.1, valGe_mono (by omega) hmain.1.2.2⟩
  refine ⟨hqP1, ?_⟩
  by_cases hq2 : q = 2
  · rw [hq2] at hmain ⊢
    have hdiff : ValGe (r + 2) (zCoord (2 • P) - (2 : ℚ) * zCoord P) :=
      valGe_mono (by omega) hmain.2
    have hdiff_scaled : ValGe 1 ((zCoord (2 • P) - (2 : ℚ) * zCoord P) / (2 : ℚ) ^ (r + 1)) := by
      unfold ValGe at hdiff ⊢
      have heq : (zCoord (2 • P) - (2 : ℚ) * zCoord P) / (2 : ℚ) ^ (r + 1) / (2 : ℚ) ^ 1 =
          (zCoord (2 • P) - (2 : ℚ) * zCoord P) / (2 : ℚ) ^ (r + 2) := by
        rw [div_div, ← pow_add]
      rwa [heq]
    have hunit : IsUnit2 (zCoord (2 • P) / (2 : ℚ) ^ (r + 1)) := by
      have heq : zCoord (2 • P) / (2 : ℚ) ^ (r + 1) =
          zCoord P / (2 : ℚ) ^ r + (zCoord (2 • P) - (2 : ℚ) * zCoord P) / (2 : ℚ) ^ (r + 1) := by
        rw [pow_succ]
        field_simp
        ring
      rw [heq]
      exact isUnit2_add_of_valGe_one hr_unit hdiff_scaled
    intro h0
    rw [h0, zero_div] at hunit
    exact isUnit2_ne_zero hunit rfl
  · have hq_odd : Odd q := hq.odd_of_ne_two hq2
    have hdiff : ValGe (r + 1) (zCoord (q • P) - (q : ℚ) * zCoord P) :=
      valGe_mono (by omega) hmain.2
    have hdiff_scaled : ValGe 1 ((zCoord (q • P) - (q : ℚ) * zCoord P) / (2 : ℚ) ^ r) := by
      unfold ValGe at hdiff ⊢
      have heq : (zCoord (q • P) - (q : ℚ) * zCoord P) / (2 : ℚ) ^ r / (2 : ℚ) ^ 1 =
          (zCoord (q • P) - (q : ℚ) * zCoord P) / (2 : ℚ) ^ (r + 1) := by
        rw [div_div, ← pow_add]
      rwa [heq]
    have hunit_q : IsUnit2 ((q : ℚ) * (zCoord P / (2 : ℚ) ^ r)) :=
      isUnit2_nat_mul hq_odd hr_unit
    have hunit : IsUnit2 (zCoord (q • P) / (2 : ℚ) ^ r) := by
      have heq : zCoord (q • P) / (2 : ℚ) ^ r =
          (q : ℚ) * (zCoord P / (2 : ℚ) ^ r) +
          (zCoord (q • P) - (q : ℚ) * zCoord P) / (2 : ℚ) ^ r := by
        ring
      rw [heq]
      exact isUnit2_add_of_valGe_one hunit_q hdiff_scaled
    intro h0
    rw [h0, zero_div] at hunit
    exact isUnit2_ne_zero hunit rfl

private lemma nsmul_ne_zero_of_inE {D : ℤ} :
    ∀ n : ℕ, 0 < n → ∀ P : (W D).toAffine.Point, InE D 1 P → zCoord P ≠ 0 →
      InE D 1 (n • P) ∧ zCoord (n • P) ≠ 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn P hP hz
    by_cases hn1 : n = 1
    · simpa [hn1] using ⟨hP, hz⟩
    · have hfac := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      rcases hfac with ⟨q, hq, hdvd⟩
      rcases hdvd with ⟨m, rfl⟩
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0; omega
      have hm_lt : m < q * m := by
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      have hqP := prime_nsmul_ne_zero hP hz hq
      have hres := ih m hm_lt hm_pos (q • P) hqP.1 hqP.2
      have heq : (q * m) • P = m • (q • P) := mul_nsmul P q m
      rwa [heq]

private lemma addOrderOf_eq_zero_of_inE {D : ℤ} {P : (W D).toAffine.Point}
    (hP : InE D 1 P) (hz : zCoord P ≠ 0) : addOrderOf P = 0 := by
  rw [addOrderOf_eq_zero_iff]
  intro hfin
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
  rcases hfin with ⟨n, hn_pos, hn_eq⟩
  have hres := nsmul_ne_zero_of_inE n hn_pos P hP hz
  rw [hn_eq] at hres
  exact hres.2 rfl

-- Pell sequence properties
private lemma pell_eq (k : ℕ) :
    ((pell k).1 : ℤ) ^ 2 - 3 * ((pell k).2 : ℤ) ^ 2 = 1 := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    simp only [pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination ih

private lemma pell_pos (k : ℕ) (hk : 1 ≤ k) : 0 < (pell k).1 ∧ 0 < (pell k).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [pell]
    | succ k =>
      rcases ih (by omega) with ⟨h1, h2⟩
      rw [pell]
      dsimp only
      constructor <;> omega

private lemma W_eq_E (k : ℕ) : W (-((pell k).1 : ℤ) ^ 2) = E k := by
  ext <;> simp [W, E]

end OMA_mo_496450

theorem OMA.solution : type_of% @OMA.S_mo_496450.main := by
  intro k hk
  open OMA.S_mo_496450 OMA_mo_496450 in
  set a : ℕ := (pell k).1
  set b : ℕ := (pell k).2
  have hpell : (a : ℤ) ^ 2 - 3 * (b : ℤ) ^ 2 = 1 := pell_eq k
  have hpos := pell_pos k hk
  have hb_pos : 0 < b := hpos.2
  have ha_sq : (a : ℚ) ^ 2 = 3 * (b : ℚ) ^ 2 + 1 := by
    have : ((a : ℤ) : ℚ) ^ 2 - 3 * ((b : ℤ) : ℚ) ^ 2 = 1 := by exact_mod_cast hpell
    push_cast at this
    linarith
  set D : ℤ := -((a : ℤ) ^ 2)
  have hWE : W D = E k := W_eq_E k
  -- Build point P = (a^2 + b^2, b*(3*a^2 - b^2)) on W D
  set xP : ℚ := (a : ℚ) ^ 2 + (b : ℚ) ^ 2
  set yP : ℚ := (b : ℚ) * (3 * (a : ℚ) ^ 2 - (b : ℚ) ^ 2)
  have hyP_pos : 0 < yP := by
    have h1 : (0 : ℚ) < b := by exact_mod_cast hb_pos
    have h2 : 0 < 3 * (a : ℚ) ^ 2 - (b : ℚ) ^ 2 := by
      rw [ha_sq]
      nlinarith
    exact mul_pos h1 h2
  have hyP_ne : yP ≠ 0 := ne_of_gt hyP_pos
  have hP_eq : yP ^ 2 = xP ^ 3 + (D : ℚ) := by
    dsimp [xP, yP, D]
    push_cast
    rw [ha_sq]
    ring
  have hP_ns : (W D).toAffine.Nonsingular xP yP := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    refine ⟨?_, Or.inr ?_⟩
    · simp only [W, WeierstrassCurve.toAffine, zero_mul, add_zero]
      linarith
    · simp only [W, WeierstrassCurve.toAffine, zero_mul, sub_zero]
      intro h0
      exact hyP_ne (by linarith)
  set P : (W D).toAffine.Point := WeierstrassCurve.Affine.Point.some xP yP hP_ns
  -- Compute Q = P + P = 2 • P
  have hyP_ne_neg : yP ≠ (W D).toAffine.negY xP yP := by
    rw [negY_W]
    intro h0; exact hyP_ne (by linarith)
  set ℓ : ℚ := (W D).toAffine.slope xP xP yP yP
  set xQ : ℚ := (W D).toAffine.addX xP xP ℓ
  set yQ : ℚ := (W D).toAffine.addY xP xP yP ℓ
  have hQ_ex : ∃ hQ_ns, P + P = WeierstrassCurve.Affine.Point.some xQ yQ hQ_ns :=
    ⟨_, WeierstrassCurve.Affine.Point.add_of_Y_ne hyP_ne_neg⟩
  rcases hQ_ex with ⟨hQ_ns, hQ_eq⟩
  -- Express xQ and yQ explicitly in terms of b : ℕ
  have hxP_b : xP = 4 * (b : ℚ) ^ 2 + 1 := by dsimp [xP]; linarith
  have hyP_b : yP = (b : ℚ) * (8 * (b : ℚ) ^ 2 + 3) := by dsimp [yP]; rw [ha_sq]; ring
  have hℓ_eq : ℓ = 3 * xP ^ 2 / (2 * yP) := by
    have h1 : ℓ = (W D).toAffine.slope xP xP yP yP := rfl
    rw [h1, WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hyP_ne_neg, negY_W]
    simp only [W, WeierstrassCurve.toAffine, zero_mul, add_zero, sub_zero, sub_neg_eq_add]
    ring
  have hxQ_val : xQ = (9 * (4 * (b : ℚ) ^ 2 + 1) ^ 4 -
      8 * (4 * (b : ℚ) ^ 2 + 1) * (b : ℚ) ^ 2 * (8 * (b : ℚ) ^ 2 + 3) ^ 2) /
      (4 * (b : ℚ) ^ 2 * (8 * (b : ℚ) ^ 2 + 3) ^ 2) := by
    have h1 : xQ = (W D).toAffine.addX xP xP ℓ := rfl
    rw [h1, addX_W, hℓ_eq, hxP_b, hyP_b]
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb_pos)
    have h80 : 8 * (b : ℚ) ^ 2 + 3 ≠ 0 := by positivity
    field_simp [hb0, h80]
    ring
  have hyQ_val : yQ = ((3 * (4 * (b : ℚ) ^ 2 + 1) ^ 2) *
      (12 * (4 * (b : ℚ) ^ 2 + 1) * (b : ℚ) ^ 2 * (8 * (b : ℚ) ^ 2 + 3) ^ 2 -
        9 * (4 * (b : ℚ) ^ 2 + 1) ^ 4) -
      8 * (b : ℚ) ^ 4 * (8 * (b : ℚ) ^ 2 + 3) ^ 4) /
      (8 * (b : ℚ) ^ 3 * (8 * (b : ℚ) ^ 2 + 3) ^ 3) := by
    have h1 : yQ = (W D).toAffine.addY xP xP yP ℓ := rfl
    rw [h1, addY_W, addX_W, hℓ_eq, hxP_b, hyP_b]
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb_pos)
    have h80 : 8 * (b : ℚ) ^ 2 + 3 ≠ 0 := by positivity
    field_simp [hb0, h80]
    ring
  -- Check that the numerator of xQ is odd, and the numerator of yQ is odd!
  set Nx : ℤ := 9 * (4 * (b : ℤ) ^ 2 + 1) ^ 4 -
    8 * (4 * (b : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2 * (8 * (b : ℤ) ^ 2 + 3) ^ 2
  set Ny : ℤ := (3 * (4 * (b : ℤ) ^ 2 + 1) ^ 2) *
      (12 * (4 * (b : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2 * (8 * (b : ℤ) ^ 2 + 3) ^ 2 -
        9 * (4 * (b : ℤ) ^ 2 + 1) ^ 4) -
      8 * (b : ℤ) ^ 4 * (8 * (b : ℤ) ^ 2 + 3) ^ 4
  have h4b1_odd : Odd (4 * (b : ℤ) ^ 2 + 1) := ⟨2 * (b : ℤ) ^ 2, by ring⟩
  have h9_odd : Odd (9 : ℤ) := ⟨4, by norm_num⟩
  have h3_odd : Odd (3 : ℤ) := ⟨1, by norm_num⟩
  have hNx_odd : Odd Nx.natAbs := by
    have h1 : Odd (9 * (4 * (b : ℤ) ^ 2 + 1) ^ 4) := h9_odd.mul (h4b1_odd.pow)
    have h2 : Even (8 * (4 * (b : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2 * (8 * (b : ℤ) ^ 2 + 3) ^ 2) :=
      ⟨4 * (4 * (b : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2 * (8 * (b : ℤ) ^ 2 + 3) ^ 2, by ring⟩
    have ho : Odd Nx := h1.sub_even h2
    have hm := Int.odd_iff.mp ho
    exact Nat.odd_iff.mpr (by omega)
  have hNy_odd : Odd Ny.natAbs := by
    have h1 : Odd (3 * (4 * (b : ℤ) ^ 2 + 1) ^ 2) := h3_odd.mul (h4b1_odd.pow)
    have h2 : Even (12 * (4 * (b : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2 * (8 * (b : ℤ) ^ 2 + 3) ^ 2) :=
      ⟨6 * (4 * (b : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2 * (8 * (b : ℤ) ^ 2 + 3) ^ 2, by ring⟩
    have h3 : Odd (9 * (4 * (b : ℤ) ^ 2 + 1) ^ 4) := h9_odd.mul (h4b1_odd.pow)
    have h4 : Odd (12 * (4 * (b : ℤ) ^ 2 + 1) * (b : ℤ) ^ 2 * (8 * (b : ℤ) ^ 2 + 3) ^ 2 -
        9 * (4 * (b : ℤ) ^ 2 + 1) ^ 4) := h2.sub_odd h3
    have h5 : Even (8 * (b : ℤ) ^ 4 * (8 * (b : ℤ) ^ 2 + 3) ^ 4) :=
      ⟨4 * (b : ℤ) ^ 4 * (8 * (b : ℤ) ^ 2 + 3) ^ 4, by ring⟩
    have ho : Odd Ny := (h1.mul h4).sub_even h5
    have hm := Int.odd_iff.mp ho
    exact Nat.odd_iff.mpr (by omega)
  have hNy_unit : IsUnit2 (Ny : ℚ) := ⟨by simp, by simpa using hNy_odd⟩
  have hNy_ne : (Ny : ℚ) ≠ 0 := isUnit2_ne_zero hNy_unit
  have hNx_ne : (Nx : ℚ) ≠ 0 := isUnit2_ne_zero ⟨by simp, by simpa using hNx_odd⟩
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb_pos)
  have h80 : 8 * (b : ℚ) ^ 2 + 3 ≠ 0 := by positivity
  have hxQ_N : xQ = (Nx : ℚ) / (4 * (b : ℚ) ^ 2 * (8 * (b : ℚ) ^ 2 + 3) ^ 2) := by
    rw [hxQ_val]; dsimp [Nx]; push_cast; rfl
  have hyQ_N : yQ = (Ny : ℚ) / (8 * (b : ℚ) ^ 3 * (8 * (b : ℚ) ^ 2 + 3) ^ 3) := by
    rw [hyQ_val]; dsimp [Ny]; push_cast; rfl
  have hyQ_ne : yQ ≠ 0 := by
    rw [hyQ_N]
    exact div_ne_zero hNy_ne (by positivity)
  have hzQ_eq : -xQ / yQ = 2 * ((-Nx : ℤ) : ℚ) * (b : ℚ) * (8 * (b : ℚ) ^ 2 + 3) / (Ny : ℚ) := by
    rw [hxQ_N, hyQ_N]
    push_cast
    field_simp [hb0, h80, hNy_ne]
    ring
  have hwQ_eq : -1 / yQ = 8 * (-(b : ℤ) ^ 3 * (8 * (b : ℤ) ^ 2 + 3) ^ 3 : ℤ) / (Ny : ℚ) := by
    rw [hyQ_N]
    push_cast
    field_simp [hb0, h80, hNy_ne]
  have hzQ_val1 : ValGe 1 (-xQ / yQ) := by
    rw [hzQ_eq]
    have hnum : ValGe 1 (2 * ((-Nx : ℤ) : ℚ) * (b : ℚ) * (8 * (b : ℚ) ^ 2 + 3)) := by
      unfold ValGe
      have heq : 2 * ((-Nx : ℤ) : ℚ) * (b : ℚ) * (8 * (b : ℚ) ^ 2 + 3) / (2 : ℚ) ^ 1 =
          (((-Nx * (b : ℤ) * (8 * (b : ℤ) ^ 2 + 3)) : ℤ) : ℚ) := by
        push_cast; ring
      rw [heq]
      exact odd_den_int _
    exact valGe_div_isUnit2 hnum hNy_unit
  have hwQ_val3 : ValGe 3 (-1 / yQ) := by
    rw [hwQ_eq]
    have hnum : ValGe 3 (8 * ((-(b : ℤ) ^ 3 * (8 * (b : ℤ) ^ 2 + 3) ^ 3 : ℤ) : ℚ)) := by
      unfold ValGe
      have heq : 8 * ((-(b : ℤ) ^ 3 * (8 * (b : ℤ) ^ 2 + 3) ^ 3 : ℤ) : ℚ) / (2 : ℚ) ^ 3 =
          (((-(b : ℤ) ^ 3 * (8 * (b : ℤ) ^ 2 + 3) ^ 3 : ℤ) : ℚ)) := by
        ring
      rw [heq]
      exact odd_den_int _
    exact valGe_div_isUnit2 hnum hNy_unit
  have hzQ_ne : zCoord (P + P) ≠ 0 := by
    rw [hQ_eq]
    change -xQ / yQ ≠ 0
    rw [hzQ_eq]
    refine div_ne_zero ?_ hNy_ne
    have hnx' : ((-Nx : ℤ) : ℚ) ≠ 0 := by push_cast; exact neg_ne_zero.mpr hNx_ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hnx') hb0) h80
  have hQ_inE : InE D 1 (P + P) := by
    rw [hQ_eq]
    exact ⟨hyQ_ne, hzQ_val1, hwQ_val3⟩
  have hordQ : addOrderOf (P + P) = 0 := addOrderOf_eq_zero_of_inE hQ_inE hzQ_ne
  have hordP : addOrderOf P = 0 := by
    rw [addOrderOf_eq_zero_iff] at hordQ ⊢
    intro hfin
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin
    rcases hfin with ⟨n, hn, hnp⟩
    apply hordQ
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨n, hn, ?_⟩
    rw [nsmul_add, hnp, add_zero]
  exact ⟨hWE ▸ P, by cases hWE; exact hordP⟩
