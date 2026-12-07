import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1

-- Credit: @Cylonyx

/-!
Extend the short-height check for the (3,5) twice-square branch by taking
the natural cube root after subtracting the fifth power. At larger heights,
the cube residues modulo nine exclude a fifth-power base divisible by three.
Prime divisors of the fifth-power base that are one modulo three must
admit 2 as a cube. Prime divisors of the cubic base that are one modulo five
must admit 2 as a fifth power.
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

/-- The cubic base is divisible by three and the fifth-power base has the corresponding residue. -/
def H1 : Prop :=
  ∀ a b m : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    20 ≤ m → ¬ 3 ∣ 2 * m + 1 → ¬ 5 ∣ 2 * m + 1 →
    a % 8 + b % 8 = 8 → (a ^ 3 + b ^ 5) % 512 = 0 →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    3 ∣ a →
    ((2 * m + 1) % 6 = 1 ∧ b % 9 = 5) ∨ ((2 * m + 1) % 6 = 5 ∧ b % 9 = 2) →
    a ^ 3 + b ^ 5 ≠ 2 * (2 ^ m) ^ 2

/-- The two bases are congruent to one modulo three, with the indicated refinement modulo nine. -/
def H2 : Prop :=
  ∀ a b m : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    20 ≤ m → ¬ 3 ∣ 2 * m + 1 → ¬ 5 ∣ 2 * m + 1 →
    a % 8 + b % 8 = 8 → (a ^ 3 + b ^ 5) % 512 = 0 →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    a % 3 = 1 →
    ((2 * m + 1) % 6 = 1 ∧ b % 9 = 1) ∨ ((2 * m + 1) % 6 = 5 ∧ b % 9 = 7) →
    a ^ 3 + b ^ 5 ≠ 2 * (2 ^ m) ^ 2

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1.H3 := by
  intro h1 h2 a b m ha hb hao hbo hcop hm h3 h5 hsum h8 h512 he
  have hp := (rhs m) ▸ he
  by_cases hm' : m < 20
  · exact no_short ha hb hbo hm hm' h3 h5 hp
  have hcube (ℓ : ℕ) (hℓ : ℓ.Prime) (hbℓ : ℓ ∣ b) (hdegree : 3 ∣ ℓ - 1) :
      (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1 := by
    by_contra h
    exact h3 (prime_dvd_dyadic_height_of_nonpower
      (by decide : Nat.Prime 3) hℓ hdegree h (by decide) hbℓ hp)
  have hfifth (ℓ : ℕ) (hℓ : ℓ.Prime) (haℓ : ℓ ∣ a) (hdegree : 5 ∣ ℓ - 1) :
      (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1 := by
    by_contra h
    have hp' : b ^ 5 + a ^ 3 = 2 ^ (2 * m + 1) := by simpa only [Nat.add_comm] using hp
    exact h5 (prime_dvd_dyadic_height_of_nonpower
      (by decide : Nat.Prime 5) hℓ hdegree h (by decide) haℓ hp')
  rcases modular_three h3 hsum hp with ⟨hdiv, hres⟩ | ⟨ha1, hres⟩
  · exact h1 a b m ha hb hao hbo hcop (by omega) h3 h5 h8 h512 hcube hfifth hdiv hres he
  · exact h2 a b m ha hb hao hbo hcop (by omega) h3 h5 h8 h512 hcube hfifth ha1 hres he

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1_H3_R1
