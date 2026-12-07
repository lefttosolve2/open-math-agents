import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2

-- Credit: @Cylonyx

/-!
The exact septic cofactor polynomial gives the congruence modulo the square
of the linear factor. Its cubic term yields an explicit cube witness in
each of the two possible residue classes of the output prime modulo three.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1

private theorem two_base_square_bound {a b C k r m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hk : k ≠ 0)
    (hexp : 4 * r ≤ m * k) (hsum : a ^ k + b ^ k = C ^ r) :
    (a * b) ^ 2 < C ^ m := by
  have ha' : a ^ k < C ^ r := by have := pow_pos hb k; omega
  have hb' : b ^ k < C ^ r := by have := pow_pos ha k; omega
  have hprod : (a * b) ^ k < C ^ r * C ^ r := by
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_lt_of_lt ha' hb'
  apply (Nat.pow_lt_pow_iff_left hk).mp
  calc
    ((a * b) ^ 2) ^ k = ((a * b) ^ k) ^ 2 := pow_right_comm _ _ _
    _ < (C ^ r * C ^ r) ^ 2 := Nat.pow_lt_pow_left hprod (by decide)
    _ = C ^ (4 * r) := by rw [← pow_add, ← pow_mul]; congr 1; omega
    _ ≤ C ^ (m * k) := Nat.pow_le_pow_right hC hexp
    _ = (C ^ m) ^ k := pow_mul _ _ _

private theorem septic_dvd (a b : ℕ) : a + b ∣ a ^ 7 + b ^ 7 := by
  have h := (by decide : Odd (7 : ℕ)).add_dvd_pow_add_pow (a : ℤ) (b : ℤ)
  exact_mod_cast h

private theorem septic_cofactor_residue {a b Q : ℕ} (hd : 0 < a + b)
    (hQ : (a ^ 7 + b ^ 7) / (a + b) = Q) :
    (Q : ZMod ((a + b) ^ 2)) = -7 * ((a * b : ℕ) : ZMod ((a + b) ^ 2)) ^ 3 := by
  let d : ℤ := (a : ℤ) + b
  let w : ℤ := (a : ℤ) * b
  have hmN : (a + b) * Q = a ^ 7 + b ^ 7 := by
    rw [← hQ, Nat.mul_div_cancel' (septic_dvd a b)]
  have hm : d * (Q : ℤ) = (a : ℤ) ^ 7 + (b : ℤ) ^ 7 := by
    dsimp [d]
    exact_mod_cast hmN
  have hdZ : d ≠ 0 := by dsimp [d]; exact_mod_cast hd.ne'
  have hpoly : (Q : ℤ) = d ^ 6 - 7 * w * d ^ 4 + 14 * w ^ 2 * d ^ 2 - 7 * w ^ 3 := by
    apply mul_left_cancel₀ hdZ
    rw [hm]
    dsimp [d, w]
    ring
  let R := ZMod ((a + b) ^ 2)
  have hd2 : (d : R) ^ 2 = 0 := by
    change ((↑((a : ℤ) + b) : R)) ^ 2 = 0
    push_cast
    rw [← Nat.cast_add, ← Nat.cast_pow]
    exact ZMod.natCast_self _
  have hcast := congrArg (Int.castRingHom R) hpoly
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hcast
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hcast
  rw [show (d : R) ^ 6 = ((d : R) ^ 2) ^ 3 by rw [← pow_mul],
    show (d : R) ^ 4 = ((d : R) ^ 2) ^ 2 by rw [← pow_mul], hd2] at hcast
  simpa [R, w, neg_mul] using hcast

private theorem cube_witness {m a b t r e : ℕ} (ha : a.Coprime m) (hb : b.Coprime m)
    (he : r % 3 = e)
    (hc : (t : ZMod m) ^ r = -7 * ((a * b : ℕ) : ZMod m) ^ 3) :
    ∃ z : ZMod m, z ^ 3 = 7 * (t : ZMod m) ^ (3 - e) := by
  let U : ZMod m := -((a * b : ℕ) : ZMod m)
  let T : ZMod m := t
  have hU : IsUnit U := ((ZMod.isUnit_iff_coprime (a * b) m).mpr (ha.mul_left hb)).neg
  have hU3 : U ^ 3 = -(((a * b : ℕ) : ZMod m) ^ 3) :=
    (by decide : Odd (3 : ℕ)).neg_pow _
  have hrel : T ^ r = 7 * U ^ 3 := by
    rw [hU3, mul_neg, ← neg_mul]
    exact hc
  have hpow : (T ^ (r / 3 + 1)) ^ 3 = T ^ r * T ^ (3 - e) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  refine ⟨T ^ (r / 3 + 1) * U⁻¹, ?_⟩
  calc
    (T ^ (r / 3 + 1) * U⁻¹) ^ 3 = 7 * T ^ (3 - e) * (U * U⁻¹) ^ 3 := by
      rw [mul_pow, hpow, hrel, mul_pow]
      ring
    _ = 7 * T ^ (3 - e) := by rw [ZMod.mul_inv_of_unit U hU, one_pow, mul_one]

/-- The output prime is 1 modulo three. -/
def H1 : Prop :=
  ∀ a b r s j : ℕ, 0 < b → b < a → a.Coprime b → r.Prime → Odd r → 11 ≤ r →
    ¬ 7 ∣ a + b → a + b = s ^ r → 3 ≤ s → 0 < j →
    a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    let t := s ^ 6 - 7 * j
    43 ≤ t → t % 42 = 1 → s.Coprime t → ¬ 7 ∣ t →
    (2 ∣ s → 4 ≤ s ∧ t % 168 = 127 ∧ 127 ≤ t) →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    7 * j < t → r * (7 * j) ≤ 63 * t → (7 * j) * s ^ (r - 7 + 1) < b →
    (∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ a ∧ m ∣ b ∧
      q ∣ a ^ 2 + a * b + b ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧
      r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1) →
    r % 3 = 1 →
    (a * b * (s * t)) ^ 2 < (s * t) ^ r →
    (t : ZMod ((s ^ r) ^ 2)) ^ r = -7 * ((a * b : ℕ) : ZMod ((s ^ r) ^ 2)) ^ 3 →
    (∃ z : ZMod ((s ^ r) ^ 2), z ^ 3 = 7 * (t : ZMod ((s ^ r) ^ 2)) ^ 2) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ r

/-- The output prime is 2 modulo three. -/
def H2 : Prop :=
  ∀ a b r s j : ℕ, 0 < b → b < a → a.Coprime b → r.Prime → Odd r → 11 ≤ r →
    ¬ 7 ∣ a + b → a + b = s ^ r → 3 ≤ s → 0 < j →
    a.Coprime s → b.Coprime s → ¬ 7 ∣ s →
    let t := s ^ 6 - 7 * j
    43 ≤ t → t % 42 = 1 → s.Coprime t → ¬ 7 ∣ t →
    (2 ∣ s → 4 ≤ s ∧ t % 168 = 127 ∧ 127 ≤ t) →
    (∀ l : ℕ, l.Prime → l ∣ t → 14 ∣ l - 1) →
    7 * j < t → r * (7 * j) ≤ 63 * t → (7 * j) * s ^ (r - 7 + 1) < b →
    (∃ l m q : ℕ, l.Prime ∧ m.Prime ∧ q.Prime ∧ l ∣ a ∧ m ∣ b ∧
      q ∣ a ^ 2 + a * b + b ^ 2 ∧ l ≠ m ∧ l ≠ q ∧ m ≠ q ∧
      r ∣ l - 1 ∧ r ∣ m - 1 ∧ 6 * r ∣ q - 1) →
    r % 3 = 2 →
    (a * b * (s * t)) ^ 2 < (s * t) ^ r →
    (t : ZMod ((s ^ r) ^ 2)) ^ r = -7 * ((a * b : ℕ) : ZMod ((s ^ r) ^ 2)) ^ 3 →
    (∃ z : ZMod ((s ^ r) ^ 2), z ^ 3 = 7 * (t : ZMod ((s ^ r) ^ 2)) ^ 1) →
    (a ^ 7 + b ^ 7) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2.H4 := by
  intro h1 h2 a b r s j hb hba hab hr hrOdd hr11 hk hs hs3 hj has hbs hs7
  let t := s ^ 6 - 7 * j
  change 43 ≤ t → _
  intro ht ht42 hst ht7 hpar hprime hjt hrjt hjb hsupport hQ
  have ha : 0 < a := by omega
  have hc : (t : ZMod ((s ^ r) ^ 2)) ^ r = -7 * ((a * b : ℕ) : ZMod ((s ^ r) ^ 2)) ^ 3 := by
    have h := septic_cofactor_residue (show 0 < a + b by omega) hQ
    rw [hs] at h
    simpa only [Nat.cast_pow] using h
  have hC : 0 < s * t := Nat.mul_pos (by omega) (by omega)
  have hsum : a ^ 7 + b ^ 7 = (s * t) ^ r := by
    calc
      a ^ 7 + b ^ 7 = (a + b) * t ^ r := by
        rw [← hQ]
        exact (Nat.mul_div_cancel' (septic_dvd a b)).symm
      _ = (s * t) ^ r := by rw [hs, mul_pow]
  have hprod := two_base_square_bound ha hb hC (by decide : (7 : ℕ) ≠ 0)
    (m := r - 2) (by omega) hsum
  have hbound : (a * b * (s * t)) ^ 2 < (s * t) ^ r := by
    rw [mul_pow]
    calc
      (a * b) ^ 2 * (s * t) ^ 2 < (s * t) ^ (r - 2) * (s * t) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hprod (pow_pos hC _)
      _ = (s * t) ^ r := by rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)]
  have hr3 : r % 3 ≠ 0 := by
    intro h
    have hrEq := (Nat.dvd_prime hr).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  by_cases he : r % 3 = 1
  · have hw := cube_witness ((has.pow_right r).pow_right 2) ((hbs.pow_right r).pow_right 2)
      he hc
    exact h1 a b r s j hb hba hab hr hrOdd hr11 hk hs hs3 hj has hbs hs7 ht ht42 hst ht7
      hpar hprime hjt hrjt hjb hsupport he hbound hc hw hQ
  · have he2 : r % 3 = 2 := by omega
    have hw := cube_witness ((has.pow_right r).pow_right 2) ((hbs.pow_right r).pow_right 2)
      he2 hc
    exact h2 a b r s j hb hba hab hr hrOdd hr11 hk hs hs3 hj has hbs hs7 ht ht42 hst ht7
      hpar hprime hjt hrjt hjb hsupport he2 hbound hc hw hQ

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H2_R2_H4_R1
