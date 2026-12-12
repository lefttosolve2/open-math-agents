import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1

-- Credit: @Cylonyx

/-!
Extend the short-height check for the (3,5) twice-square branch by taking
the natural cube root after subtracting the fifth power. At larger heights,
the cube residues modulo nine exclude a fifth-power base divisible by three.
Prime divisors of the fifth-power base that are one modulo three must
admit 2 as a cube. Prime divisors of the cubic base that are one modulo five
must admit 2 as a fifth power. A finite check at two moduli then excludes
the case with all prime factors at most 13.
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

private theorem power_mod_mem_of_support {r n modulus : ℕ} {primes residues : List ℕ}
    (hone : 1 % modulus ∈ residues)
    (hclosed : primes.all (fun p => residues.all (fun z => decide ((p ^ r * z) % modulus ∈ residues))) = true)
    (hn : 0 < n) (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ primes) :
    n ^ r % modulus ∈ residues := by
  refine induction_on_primes (motive := fun n => 0 < n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∈ primes) → n ^ r % modulus ∈ residues)
    (by omega) (by intro _ _; simpa using hone) ?_ n hn hs
  intro p a hp ih hpa hs
  have ha : 0 < a := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hpa)
  have hp' := hs p hp (dvd_mul_right _ _)
  have har := ih ha (fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd _))
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hclosed p hp') _ har)
  rw [Nat.mul_mod (p ^ r) (a ^ r % modulus), Nat.mod_mod] at h
  rw [mul_pow, Nat.mul_mod]
  exact h

private theorem power_mod_bit_of_support {r n modulus mask : ℕ} {primes : List ℕ}
    (hm : 0 < modulus)
    (hone : mask.testBit (1 % modulus) = true)
    (hclosed : primes.all (fun p => (List.range modulus).all (fun z =>
      !mask.testBit z || mask.testBit ((p ^ r * z) % modulus))) = true)
    (hn : 0 < n) (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ primes) :
    mask.testBit (n ^ r % modulus) = true := by
  refine induction_on_primes (motive := fun n => 0 < n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∈ primes) → mask.testBit (n ^ r % modulus) = true)
    (by omega) (by intro _ _; simpa using hone) ?_ n hn hs
  intro p a hp ih hpa hs
  have ha : 0 < a := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hpa)
  have hp' := hs p hp (dvd_mul_right _ _)
  have har := ih ha (fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd _))
  have h := List.all_eq_true.mp (List.all_eq_true.mp hclosed p hp') (a ^ r % modulus)
    (List.mem_range.mpr (Nat.mod_lt (a ^ r) hm))
  simp only [har, Bool.not_true, Bool.false_or] at h
  rw [Nat.mul_mod (p ^ r) (a ^ r % modulus), Nat.mod_mod] at h
  rw [mul_pow, Nat.mul_mod]
  exact h

private theorem twice_square_reduce_height {m : ℕ} (hm : 20 ≤ m) :
    2 * (4 : ZMod 138600) ^ m = 2 * (4 : ZMod 138600) ^ (20 + (m - 20) % 30) := by
  have hperiod (t : ℕ) :
      (2 * (4 : ZMod 138600) ^ 20) * ((4 : ZMod 138600) ^ 30) ^ t =
        2 * (4 : ZMod 138600) ^ 20 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ ((4 : ZMod 138600) ^ 30) t, ← mul_assoc, ih]
      decide
  let t := m - 20
  have hmt : m = 20 + t := by dsimp [t]; omega
  have hexp : m = 20 + (t % 30 + 30 * (t / 30)) := by rw [Nat.mod_add_div, ← hmt]
  calc
    _ = (2 * (4 : ZMod 138600) ^ 20 * ((4 : ZMod 138600) ^ 30) ^ (t / 30)) *
        ((4 : ZMod 138600) ^ (t % 30)) := by
      rw [hexp, pow_add, pow_add, pow_mul]
      ac_rfl
    _ = _ := by rw [hperiod, pow_add, mul_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
-- The kernel checks closure of the residue lists and their finite combinations.
private theorem no_smooth_dyadic_twice_square {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : 20 ≤ m) (h3 : ¬ 3 ∣ 2 * m + 1) (h5 : ¬ 5 ∣ 2 * m + 1)
    (hap : ∀ p : ℕ, p.Prime → p ∣ a → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13)
    (hbp : ∀ p : ℕ, p.Prime → p ∣ b → p = 5 ∨ p = 11) :
    a ^ 3 + b ^ 5 ≠ 2 * (2 ^ m) ^ 2 := by
  -- Each mask starts at residue 1 and closes under multiplication by
  -- the cubes of 3, 5, 7, and 13. Bit i represents residue i.
  let cubes1 : ℕ := 0x408102000c18204002020608002041c1000e00102040c102040010302080020408100060838008081020408302040800206081000408102080010604101020408102000c104040c182000810004001020c08002040800206081020008182040018204080020408100000810204081020400101040800204081000608202000810204081020400006040810004081020018106040030206081000408100040c102080800204003020c0800204001020408182000818200001020608202041810004081020c081020400083040800704081000400302000810204083020008206060810404081000008106040018206082
  let cubes2 : ℕ := 0x80002000080002000080000000080002008000000000080000020080002000080000000000002020000002020000800000080000020080000020000000008000002000080002000080002000000800000000802028000802000080000000080202020080002000000002008080000000080000000080000000080800000080002020080000000000000020080002020000000000000802000080000000000000020080a02000080802000000002000000800000000802020000002000080000000080002000080002000000002000080800000080000000000002028080800020080002020080000000000000020000002000000000000000000020080800000000000000000802000080802000000002000080200000000002020000802008080000000080002020080202000000002000080800000080000000000000020080200020080002020080002000000000000000002020080800000000800000080802020000000020000802000080202000000002000000802000000002000000002000080200000080002000080002008000002000080800000080000000000000020080802008080002000080000000000200000000002000000802008000800020080800020080200020000002000080802000000002000000000000080a0200000080200008000200808000202
  let fifths : List ℕ := [
      1, 275, 1375, 3025, 3125, 6875, 15125, 22451, 25201, 27775, 28325, 29051, 33275, 34375, 50425,
      55451, 63625, 75625, 75725, 88825, 97801, 100925, 111001, 116425, 128525]
  let outputs : List ℕ := [
      128, 2048, 5672, 8192, 15248, 72608, 73112, 85808, 86312, 90752, 95288, 103952, 108488, 125528,
      131072, 133592]
  have ha1 : cubes1.testBit (a ^ 3 % 1925) = true := by
    apply power_mod_bit_of_support (primes := [3, 5, 7, 13]) (by decide) (by decide) (by decide) ha
    intro p hp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hap p hp hd
  have ha2 : cubes2.testBit (a ^ 3 % 3960) = true := by
    apply power_mod_bit_of_support (primes := [3, 5, 7, 13]) (by decide) (by decide) (by decide) ha
    intro p hp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hap p hp hd
  have hb5 : b ^ 5 % 138600 ∈ fifths := by
    apply power_mod_mem_of_support (primes := [5, 11]) (by decide) (by decide) hb
    intro p hp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hbp p hp hd
  have outputTable : ∀ i : Fin 30, ¬ 3 ∣ 2 * (20 + i.val) + 1 →
      ¬ 5 ∣ 2 * (20 + i.val) + 1 → (2 * 4 ^ (20 + i.val)) % 138600 ∈ outputs := by decide
  let i : Fin 30 := ⟨(m - 20) % 30, Nat.mod_lt _ (by decide)⟩
  have hheight : (2 * 4 ^ m : ℕ) ≡ 2 * 4 ^ (20 + (m - 20) % 30) [MOD 138600] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact twice_square_reduce_height hm
  have hout : (2 * 4 ^ m) % 138600 ∈ outputs := by
    rw [hheight]
    exact outputTable i (by dsimp [i]; omega) (by dsimp [i]; omega)
  let y := b ^ 5 % 138600
  let z := (2 * 4 ^ m) % 138600
  have table : outputs.all (fun z => fifths.all (fun y =>
      !(cubes1.testBit ((z + 138600 - y) % 1925) &&
        cubes2.testBit ((z + 138600 - y) % 3960)))) = true := by decide
  have hexcluded := List.all_eq_true.mp (List.all_eq_true.mp table z hout) y hb5
  intro he
  have he' : a ^ 3 + b ^ 5 = 2 * 4 ^ m := by
    simpa only [pow_right_comm (2 : ℕ) m 2, show (2 : ℕ) ^ 2 = 4 by decide] using he
  have hs : a ^ 3 + y ≡ z [MOD 138600] := by
    calc
      a ^ 3 + y ≡ a ^ 3 + b ^ 5 [MOD 138600] :=
        (Nat.ModEq.refl _).add (Nat.mod_modEq _ _)
      _ = 2 * 4 ^ m := he'
      _ ≡ z [MOD 138600] := (Nat.mod_modEq _ _).symm
  have hy : y ≤ z + 138600 := by
    have := Nat.mod_lt (b ^ 5) (by decide : 0 < (138600 : ℕ))
    dsimp [y, z]
    omega
  have hshift : z ≡ z + 138600 [MOD 138600] := by simp [Nat.ModEq]
  have hd : a ^ 3 ≡ z + 138600 - y [MOD 138600] := by
    apply Nat.ModEq.add_right_cancel' y
    rw [Nat.sub_add_cancel hy]
    exact hs.trans hshift
  have hd1 : a ^ 3 % 1925 = (z + 138600 - y) % 1925 :=
    hd.of_dvd (by decide)
  have hd2 : a ^ 3 % 3960 = (z + 138600 - y) % 3960 :=
    hd.of_dvd (by decide)
  rw [← hd1, ← hd2, ha1, ha2] at hexcluded
  contradiction

private theorem small_prime {q : ℕ} (hp : q.Prime) (hle : q ≤ 13) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  have table : ∀ i : Fin 14, i.val.Prime →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
  exact table ⟨q, by omega⟩ hp

/-- The cubic base is divisible by three and the fifth-power base has the corresponding residue. -/
def H1 : Prop :=
  ∀ a b m : ℕ, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    20 ≤ m → ¬ 3 ∣ 2 * m + 1 → ¬ 5 ∣ 2 * m + 1 →
    a % 8 + b % 8 = 8 → (a ^ 3 + b ^ 5) % 512 = 0 →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    3 ∣ a →
    ((2 * m + 1) % 6 = 1 ∧ b % 9 = 5) ∨ ((2 * m + 1) % 6 = 5 ∧ b % 9 = 2) →
    (∃ p : ℕ, p.Prime ∧ p ∣ a * b ∧ 13 < p) →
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
    (∃ p : ℕ, p.Prime ∧ p ∣ a * b ∧ 13 < p) →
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
  have hmod := modular_three h3 hsum hp
  by_cases hlarge : ∃ p : ℕ, p.Prime ∧ p ∣ a * b ∧ 13 < p
  · rcases hmod with ⟨hdiv, hres⟩ | ⟨ha1, hres⟩
    · exact h1 a b m ha hb hao hbo hcop (by omega) h3 h5 h8 h512 hcube hfifth hdiv hres hlarge he
    · exact h2 a b m ha hb hao hbo hcop (by omega) h3 h5 h8 h512 hcube hfifth ha1 hres hlarge he
  have hb3 : ¬ 3 ∣ b := by
    rcases hmod with ⟨_, hres⟩ | ⟨_, hres⟩ <;>
      rcases hres with ⟨_, hb9⟩ | ⟨_, hb9⟩ <;> omega
  have hs (p : ℕ) (hp : p.Prime) (hd : p ∣ a * b) :
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    apply small_prime hp
    by_contra! h
    exact hlarge ⟨p, hp, hd, h⟩
  have has : ∀ p : ℕ, p.Prime → p ∣ a → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by
    intro p hp hd
    rcases hs p hp (dvd_mul_of_dvd_left hd _) with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (by decide : (2 : ZMod 11) ^ ((11 - 1) / 5 : ℕ) ≠ 1) (hfifth 11 hp hd (by decide)) |>.elim
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hbs : ∀ p : ℕ, p.Prime → p ∣ b → p = 5 ∨ p = 11 := by
    intro p hp hd
    rcases hs p hp (dvd_mul_of_dvd_right hd _) with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact (hb3 hd).elim
    · exact Or.inl rfl
    · exact (by decide : (2 : ZMod 7) ^ ((7 - 1) / 3 : ℕ) ≠ 1) (hcube 7 hp hd (by decide)) |>.elim
    · exact Or.inr rfl
    · exact (by decide : (2 : ZMod 13) ^ ((13 - 1) / 3 : ℕ) ≠ 1) (hcube 13 hp hd (by decide)) |>.elim
  exact no_smooth_dyadic_twice_square (by omega) (by omega) (by omega) h3 h5 has hbs he

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H2_R1_H3_R1
