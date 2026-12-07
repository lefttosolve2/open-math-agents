import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2

-- Credit: @Cylonyx

/-! Check the short even heights. At larger heights, separate the cubic
and fifth-power outputs and the case covered by the six-prime S-unit
classification. At the other heights, residue tests restrict the prime
support of both bases. -/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem short_check : ∀ (m : Fin 20) (j : Fin 127),
    let d := 2 ^ (2 * m.val) - (2 * j.val + 3) ^ 5
    0 < d → (Nat.nthRoot 3 d) ^ 3 ≠ d := by decide

private theorem no_short {a b m : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hbo : b % 2 = 1) (hm : m < 20) : a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2 := by
  intro he
  have hpow : 0 < a ^ 3 := pow_pos (by omega) _
  rw [← pow_mul, Nat.mul_comm m 2] at he
  have hb256 : b < 256 := by
    have hk : (2 : ℕ) ^ (2 * m) < 2 ^ 40 := Nat.pow_lt_pow_right (by decide) (by omega)
    by_contra! hge
    have hp := Nat.pow_le_pow_left hge 5
    norm_num at hp hk
    omega
  let j : Fin 127 := ⟨(b - 3) / 2, by omega⟩
  have hj : 2 * j.val + 3 = b := by dsimp [j]; omega
  have hd : (2 : ℕ) ^ (2 * m) - b ^ 5 = a ^ 3 := by omega
  have ht := short_check ⟨m, hm⟩ j
  dsimp only at ht
  rw [hj, hd, Nat.nthRoot_pow (by decide : 3 ≠ 0)] at ht
  exact ht hpow rfl

private theorem cube_residue_of_square_height :
    ∀ (a : ZMod 9) (i : Fin 3), a ^ 3 = (4 : ZMod 9) ^ i.val → i.val = 0 := by decide

private theorem three_dvd_height {a b m : ℕ} (hb : 3 ∣ b)
    (he : a ^ 3 + b ^ 5 = (2 ^ m) ^ 2) : 3 ∣ m := by
  have hb9 : 9 ∣ b ^ 5 := by
    obtain ⟨j, rfl⟩ := hb
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (by decide : 9 ∣ (3 : ℕ) ^ 5) _
  have hcast := congrArg (fun n : ℕ => (n : ZMod 9)) he
  push_cast at hcast
  have hb0 : (b : ZMod 9) ^ 5 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hb9
  rw [hb0, add_zero, pow_right_comm, show (2 : ZMod 9) ^ 2 = 4 by decide] at hcast
  have hperiod : (4 : ZMod 9) ^ m = (4 : ZMod 9) ^ (m % 3) := by
    conv_lhs => rw [← Nat.mod_add_div m 3, pow_add, pow_mul,
      show (4 : ZMod 9) ^ 3 = 1 by decide, one_pow, mul_one]
  exact Nat.dvd_iff_mod_eq_zero.mpr
    (cube_residue_of_square_height (a : ZMod 9) ⟨m % 3, Nat.mod_lt _ (by decide)⟩ (hcast.trans hperiod))

/-- If 2 is not an `r`th power modulo a prime dividing `b`, the dyadic output is an `r`th power. -/
private theorem prime_dvd_dyadic_height_of_nonpower {r a b q k ℓ : ℕ}
    (hr : r.Prime) (hℓ : ℓ.Prime) (hdiv : r ∣ ℓ - 1)
    (h2 : (2 : ZMod ℓ) ^ ((ℓ - 1) / r) ≠ 1)
    (hq : 0 < q) (hb : ℓ ∣ b) (he : a ^ r + b ^ q = 2 ^ k) : r ∣ k := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact r.Prime := ⟨hr⟩
  have hdegree : r * ((ℓ - 1) / r) = ℓ - 1 := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
  have htwo : (2 : ZMod ℓ) ≠ 0 := by
    change ((2 : ℕ) : ZMod ℓ) ≠ 0
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdvd
    have hℓ2 := hℓ.two_le
    have hr2 := hr.two_le
    have := Nat.le_of_dvd (by omega : 0 < ℓ - 1) hdiv
    omega
  have hb0 : (b : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff b ℓ).mpr hb
  have hc := congrArg (fun n : ℕ => (n : ZMod ℓ)) he
  push_cast at hc
  rw [hb0, zero_pow hq.ne', add_zero] at hc
  have ha0 : (a : ZMod ℓ) ≠ 0 := by
    intro ha
    rw [ha, zero_pow hr.ne_zero] at hc
    exact pow_ne_zero k htwo hc.symm
  have horder : orderOf ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) = r := by
    apply orderOf_eq_prime _ h2
    rw [← pow_mul, mul_comm, hdegree]
    exact ZMod.pow_card_sub_one_eq_one htwo
  have hpower : ((2 : ZMod ℓ) ^ ((ℓ - 1) / r)) ^ k = 1 := by
    rw [pow_right_comm, ← hc, ← pow_mul, hdegree]
    exact ZMod.pow_card_sub_one_eq_one ha0
  exact horder ▸ orderOf_dvd_of_pow_eq_one hpower

/-- Output that is an exact cube. -/
def H1 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → 3 ∣ m → a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

/-- Remaining heights with prime support inside the six-prime S-unit classification. -/
def H2 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 3 ∣ b →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    (∀ q : ℕ, q.Prime → q ∣ a * b → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13) →
    (∀ q : ℕ, q.Prime → q ∣ b → q = 5 ∨ q = 11) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

/-- Remaining heights with a prime beyond the six-prime set. -/
def H3 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 3 ∣ b →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    (∃ q : ℕ, q.Prime ∧ q ∣ a * b ∧ 13 < q) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

/-- A fifth-power output at a height outside the cubic child. -/
def H4 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → ¬ 3 ∣ m → 5 ∣ m → a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

private theorem fifth_base_support {b : ℕ} (hbo : b % 2 = 1) (hb3 : ¬ 3 ∣ b)
    (hs : ∀ q : ℕ, q.Prime → q ∣ b → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13)
    (hc : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) :
    ∀ q : ℕ, q.Prime → q ∣ b → q = 5 ∨ q = 11 := by
  intro q hq hd
  rcases hs q hq hd with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact (hb3 hd).elim
  · exact Or.inl rfl
  · exact (by decide : (2 : ZMod 7) ^ ((7 - 1) / 3 : ℕ) ≠ 1) (hc 7 hq hd (by decide)) |>.elim
  · exact Or.inr rfl
  · exact (by decide : (2 : ZMod 13) ^ ((13 - 1) / 3 : ℕ) ≠ 1) (hc 13 hq hd (by decide)) |>.elim

private theorem small_prime {q : ℕ} (hp : q.Prime) (hle : q ≤ 13) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  have table : ∀ i : Fin 14, i.val.Prime →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
  exact table ⟨q, by omega⟩ hp

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 a b m ha hb hao hbo hcop h8 he
  by_cases hm : m < 20
  · exact no_short ha hb hbo hm he
  have hm20 : 20 ≤ m := by omega
  by_cases hdiv : 3 ∣ m
  · exact h1 ha hb hao hbo hcop h8 hm20 hdiv he
  by_cases hdiv5 : 5 ∣ m
  · exact h4 ha hb hao hbo hcop h8 hm20 hdiv hdiv5 he
  have hb3 : ¬ 3 ∣ b := fun hb' => hdiv (three_dvd_height hb' he)
  have he' : a ^ 3 + b ^ 5 = (2 : ℕ) ^ (2 * m) := by
    simpa only [← pow_mul, Nat.mul_comm m 2] using he
  have hcube (ℓ : ℕ) (hℓ : ℓ.Prime) (hbℓ : ℓ ∣ b) (hdeg : 3 ∣ ℓ - 1) :
      (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1 := by
    by_contra h
    have := prime_dvd_dyadic_height_of_nonpower
      (by decide : Nat.Prime 3) hℓ hdeg h (by decide) hbℓ he'
    omega
  have hfifth (ℓ : ℕ) (hℓ : ℓ.Prime) (haℓ : ℓ ∣ a) (hdeg : 5 ∣ ℓ - 1) :
      (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1 := by
    by_contra h
    have he'' : b ^ 5 + a ^ 3 = (2 : ℕ) ^ (2 * m) := by
      simpa only [Nat.add_comm] using he'
    have := prime_dvd_dyadic_height_of_nonpower
      (by decide : Nat.Prime 5) hℓ hdeg h (by decide) haℓ he''
    omega
  by_cases hlarge : ∃ q : ℕ, q.Prime ∧ q ∣ a * b ∧ 13 < q
  · exact h3 ha hb hao hbo hcop h8 hm20 hdiv hdiv5 hb3 hcube hfifth hlarge he
  have hs : ∀ q : ℕ, q.Prime → q ∣ a * b → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
    intro q hp hq
    apply small_prime hp
    by_contra! h
    exact hlarge ⟨q, hp, hq, h⟩
  have hbs := fifth_base_support hbo hb3
    (fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd _)) hcube
  exact h2 ha hb hao hbo hcop h8 hm20 hdiv hdiv5 hb3 hcube hfifth hs hbs he

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2
