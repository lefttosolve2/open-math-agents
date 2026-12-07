import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1

-- Credit: @Cylonyx

/-!
Extend the short-height check for the (3,5) twice-square branch by taking
the natural cube root after subtracting the fifth power. At larger heights,
the cube residues modulo nine exclude a fifth-power base divisible by three.
Four further small prime tests restrict the support of the two bases.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1_H3_R1

private theorem rhs (m : ℕ) : 2 * (2 ^ m) ^ 2 = (2 : ℕ) ^ (2 * m + 1) := by
  rw [← pow_mul, Nat.mul_comm m 2, pow_succ']

-- The finite check has four allowed heights and 127 odd fifth-power bases.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem short_check :
    ∀ (i : Fin 9) (j : Fin 127),
      let k := 2 * (i.val + 11) + 1
      let d := 2 ^ k - (2 * j.val + 3) ^ 5
      ¬ 3 ∣ k → ¬ 5 ∣ k → 0 < d → (Nat.nthRoot 3 d) ^ 3 ≠ d := by
  decide

private theorem no_short {a b m : ℕ} (ha : 1 < a) (hb : 1 < b) (hbo : b % 2 = 1)
    (hm : 11 ≤ m) (hm' : m < 20) (h3 : ¬ 3 ∣ 2 * m + 1) (h5 : ¬ 5 ∣ 2 * m + 1) :
    a ^ 3 + b ^ 5 ≠ 2 ^ (2 * m + 1) := by
  intro h
  have hpower : 0 < a ^ 3 := pow_pos (by omega) _
  have hb256 : b < 256 := by
    have hk : (2 : ℕ) ^ (2 * m + 1) < 2 ^ 40 := Nat.pow_lt_pow_right (by decide) (by omega)
    by_contra! hge
    have hp := Nat.pow_le_pow_left hge 5
    norm_num at hp hk
    omega
  let i : Fin 9 := ⟨m - 11, by omega⟩
  let j : Fin 127 := ⟨(b - 3) / 2, by omega⟩
  have hi : i.val + 11 = m := by dsimp [i]; omega
  have hj : 2 * j.val + 3 = b := by dsimp [j]; omega
  have hd : 2 ^ (2 * m + 1) - b ^ 5 = a ^ 3 := by omega
  have ht := short_check i j
  dsimp only at ht
  rw [hi, hj, hd, Nat.nthRoot_pow (by decide : 3 ≠ 0)] at ht
  exact ht h3 h5 hpower rfl

private theorem reduce_power {M : Type*} [Monoid M] {x : M} {k j : ℕ}
    (h : x ^ j = 1) : x ^ k = x ^ (k % j) := by
  conv_lhs => rw [← Nat.mod_add_div k j]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

private theorem residue_nine :
    ∀ (a b : ZMod 9) (i : Fin 6), (i.val = 1 ∨ i.val = 5) →
      (a.val + b.val) % 3 = 2 → a ^ 3 + b ^ 5 = (2 : ZMod 9) ^ i.val →
      (a.val % 3 = 0 ∧ ((i.val = 1 ∧ b.val = 5) ∨ (i.val = 5 ∧ b.val = 2))) ∨
      (a.val % 3 = 1 ∧ ((i.val = 1 ∧ b.val = 1) ∨ (i.val = 5 ∧ b.val = 7))) := by
  decide

private theorem modular_three {a b m : ℕ} (h3 : ¬ 3 ∣ 2 * m + 1)
    (hab : (a + b) % 3 = 2) (he : a ^ 3 + b ^ 5 = 2 ^ (2 * m + 1)) :
    (3 ∣ a ∧ (((2 * m + 1) % 6 = 1 ∧ b % 9 = 5) ∨ ((2 * m + 1) % 6 = 5 ∧ b % 9 = 2))) ∨
    (a % 3 = 1 ∧ (((2 * m + 1) % 6 = 1 ∧ b % 9 = 1) ∨ ((2 * m + 1) % 6 = 5 ∧ b % 9 = 7))) := by
  let k := 2 * m + 1
  let i : Fin 6 := ⟨k % 6, Nat.mod_lt _ (by decide)⟩
  have hi : i.val = 1 ∨ i.val = 5 := by
    dsimp [i, k]
    omega
  have hmod : ((a : ZMod 9).val + (b : ZMod 9).val) % 3 = 2 := by
    simp only [ZMod.val_natCast]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), ← Nat.add_mod, hab]
  have hcast : (a : ZMod 9) ^ 3 + (b : ZMod 9) ^ 5 = (2 : ZMod 9) ^ k := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, k] using
      congrArg (fun a : ℕ => (a : ZMod 9)) he
  rw [reduce_power (by decide : (2 : ZMod 9) ^ 6 = 1)] at hcast
  have h := residue_nine a b i hi hmod hcast
  simpa only [i, k, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9),
    Nat.dvd_iff_mod_eq_zero] using h

private theorem cube_seven :
    ∀ (a : ZMod 7) (i : Fin 3), a ^ 3 = (2 : ZMod 7) ^ i.val → 3 ∣ i.val := by decide
private theorem cube_seventythree :
    ∀ (a : ZMod 73) (i : Fin 9), a ^ 3 = (2 : ZMod 73) ^ i.val → 3 ∣ i.val := by decide
private theorem fifth_eleven :
    ∀ (b : ZMod 11) (i : Fin 10), b ^ 5 = (2 : ZMod 11) ^ i.val → 5 ∣ i.val := by decide
private theorem fifth_thirtyone :
    ∀ (b : ZMod 31) (i : Fin 5), b ^ 5 = (2 : ZMod 31) ^ i.val → 5 ∣ i.val := by decide

private theorem support_test {n d l e f k x y : ℕ}
    (hperiod : (2 : ZMod n) ^ d = 1) (hd : l ∣ d) (hd0 : 0 < d)
    (hres : ∀ (z : ZMod n) (i : Fin d), z ^ e = (2 : ZMod n) ^ i.val → l ∣ i.val)
    (hneq : ¬ l ∣ k) (hf : 0 < f) (he : x ^ e + y ^ f = 2 ^ k) : ¬ n ∣ y := by
  intro h
  have hz : (y : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff y n).mpr h
  have hcast : (x : ZMod n) ^ e + (y : ZMod n) ^ f = (2 : ZMod n) ^ k := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun a : ℕ => (a : ZMod n)) he
  rw [hz, zero_pow hf.ne', add_zero, reduce_power hperiod] at hcast
  have hrem := hres x ⟨k % d, Nat.mod_lt _ hd0⟩ hcast
  apply hneq
  rw [← Nat.mod_add_div k d]
  exact dvd_add hrem (dvd_mul_of_dvd_left hd _)

/-- The cubic base is divisible by three and the fifth-power base has the corresponding residue. -/
def H1 : Prop :=
  ∀ a b m : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    20 ≤ m → ¬ 3 ∣ 2 * m + 1 → ¬ 5 ∣ 2 * m + 1 →
    a % 8 + b % 8 = 8 → (a ^ 3 + b ^ 5) % 512 = 0 →
    ¬ 7 ∣ b → ¬ 73 ∣ b → ¬ 11 ∣ a → ¬ 31 ∣ a →
    3 ∣ a →
    ((2 * m + 1) % 6 = 1 ∧ b % 9 = 5) ∨ ((2 * m + 1) % 6 = 5 ∧ b % 9 = 2) →
    a ^ 3 + b ^ 5 ≠ 2 * (2 ^ m) ^ 2

/-- The two bases are congruent to one modulo three, with the indicated refinement modulo nine. -/
def H2 : Prop :=
  ∀ a b m : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    20 ≤ m → ¬ 3 ∣ 2 * m + 1 → ¬ 5 ∣ 2 * m + 1 →
    a % 8 + b % 8 = 8 → (a ^ 3 + b ^ 5) % 512 = 0 →
    ¬ 7 ∣ b → ¬ 73 ∣ b → ¬ 11 ∣ a → ¬ 31 ∣ a →
    a % 3 = 1 →
    ((2 * m + 1) % 6 = 1 ∧ b % 9 = 1) ∨ ((2 * m + 1) % 6 = 5 ∧ b % 9 = 7) →
    a ^ 3 + b ^ 5 ≠ 2 * (2 ^ m) ^ 2

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 a b m ha hb hao hbo hcop hm h3 h5 hsum h8 h512 he
  have hp := (rhs m) ▸ he
  by_cases hm' : m < 20
  · exact no_short ha hb hbo hm hm' h3 h5 hp
  have h7 := support_test (by decide) (by decide) (by decide) cube_seven h3 (by decide) hp
  have h73 := support_test (by decide) (by decide) (by decide) cube_seventythree h3 (by decide) hp
  have hp' := (Nat.add_comm (a ^ 3) (b ^ 5)) ▸ hp
  have h11 := support_test (by decide) (by decide) (by decide) fifth_eleven h5 (by decide) hp'
  have h31 := support_test (by decide) (by decide) (by decide) fifth_thirtyone h5 (by decide) hp'
  rcases modular_three h3 hsum hp with ⟨hdiv, hres⟩ | ⟨ha1, hres⟩
  · exact h1 a b m ha hb hao hbo hcop (by omega) h3 h5 h8 h512 h7 h73 h11 h31 hdiv hres he
  · exact h2 a b m ha hb hao hbo hcop (by omega) h3 h5 h8 h512 h7 h73 h11 h31 ha1 hres he

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1_H3_R1
