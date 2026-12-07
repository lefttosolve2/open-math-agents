import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2

-- Credit: @Cylonyx

/-! Check the short even heights. At larger heights, separate the cubic
output and the case covered by the six-prime S-unit classification.
The remaining fifth-power base is prime to three by reduction modulo nine. -/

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

/-- Output that is an exact cube. -/
def H1 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → 3 ∣ m → a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

/-- Remaining heights with prime support inside the six-prime S-unit classification. -/
def H2 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → ¬ 3 ∣ m → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ a * b → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

/-- Remaining heights with a prime beyond the six-prime set. -/
def H3 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → ¬ 3 ∣ m → ¬ 3 ∣ b →
    (∃ q : ℕ, q.Prime ∧ q ∣ a * b ∧ 13 < q) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

private theorem small_prime {q : ℕ} (hp : q.Prime) (hle : q ≤ 13) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  have table : ∀ i : Fin 14, i.val.Prime →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
  exact table ⟨q, by omega⟩ hp

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2.H1 := by
  intro h1 h2 h3 a b m ha hb hao hbo hcop h8 he
  by_cases hm : m < 20
  · exact no_short ha hb hbo hm he
  have hm20 : 20 ≤ m := by omega
  by_cases hdiv : 3 ∣ m
  · exact h1 ha hb hao hbo hcop h8 hm20 hdiv he
  have hb3 : ¬ 3 ∣ b := fun hb' => hdiv (three_dvd_height hb' he)
  by_cases hlarge : ∃ q : ℕ, q.Prime ∧ q ∣ a * b ∧ 13 < q
  · exact h3 ha hb hao hbo hcop h8 hm20 hdiv hb3 hlarge he
  exact h2 ha hb hao hbo hcop h8 hm20 hdiv hb3
    (fun q hp hq => small_prime hp (by by_contra! h; exact hlarge ⟨q, hp, hq, h⟩)) he

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2
