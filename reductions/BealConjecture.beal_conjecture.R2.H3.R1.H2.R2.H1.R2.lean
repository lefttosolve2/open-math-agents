import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2

-- Credit: @Cylonyx

/-! Check the short even heights. At larger heights, separate the cubic
and fifth-power outputs. At the other heights, prime support restrictions
and finite residue checks exclude the case in which all base primes are at most 17. -/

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

private theorem power_mem_of_support {r n : ℕ} {primes : List ℕ} {residues : List (ZMod 504)}
    (hone : (1 : ZMod 504) ∈ residues)
    (hclosed : primes.all (fun p => residues.all (fun z => decide ((p : ZMod 504) ^ r * z ∈ residues))) = true)
    (hn : 0 < n) (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ primes) :
    (n : ZMod 504) ^ r ∈ residues := by
  refine induction_on_primes (motive := fun n => 0 < n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∈ primes) → (n : ZMod 504) ^ r ∈ residues)
    (by omega) (by intro _ _; simpa using hone) ?_ n hn hs
  intro p a hp ih hpa hs
  have ha : 0 < a := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hpa)
  have hp' := hs p hp (dvd_mul_right _ _)
  have har := ih ha (fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd _))
  rw [Nat.cast_mul, mul_pow]
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hclosed p hp') _ har)

private theorem square_height_residue {m : ℕ} (hm : 2 ≤ m) (h3 : ¬ 3 ∣ m) :
    (4 : ZMod 504) ^ m = 16 ∨ (4 : ZMod 504) ^ m = 256 := by
  have hperiod (t : ℕ) : (4 : ZMod 504) ^ 2 * ((4 : ZMod 504) ^ 3) ^ t = 16 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ ((4 : ZMod 504) ^ 3) t, ← mul_assoc, ih]
      decide
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hre : (4 : ZMod 504) ^ (2 + t) = 16 * (4 : ZMod 504) ^ (t % 3) := by
    conv_lhs => rw [← Nat.mod_add_div t 3]
    rw [pow_add, pow_add, pow_mul]
    calc
      _ = ((4 : ZMod 504) ^ 2 * ((4 : ZMod 504) ^ 3) ^ (t / 3)) * (4 : ZMod 504) ^ (t % 3) := by
        ac_rfl
      _ = _ := by rw [hperiod]
  have hrem : t % 3 = 0 ∨ t % 3 = 2 := by omega
  rcases hrem with h | h <;> rw [hre, h] <;> decide

/-- In the noncubic square branch, these two prime supports are incompatible
with the equation modulo 504. -/
private theorem no_smooth_dyadic_square {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hm : 2 ≤ m) (h3 : ¬ 3 ∣ m)
    (hap : ∀ p : ℕ, p.Prime → p ∣ a → p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13)
    (hbp : ∀ p : ℕ, p.Prime → p ∣ b → p = 5 ∨ p = 11) :
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2 := by
  let cubes : List (ZMod 504) :=
    [1, 27, 35, 63, 91, 125, 161, 181, 189, 217, 225, 287, 315, 343, 351, 405, 413, 441, 449, 469]
  let fifths : List (ZMod 504) := [1, 5, 11, 25, 55, 101, 103, 121, 125, 275, 323, 367]
  have hac : (a : ZMod 504) ^ 3 ∈ cubes := by
    apply power_mem_of_support (primes := [3, 5, 7, 13]) (by decide) (by decide) ha
    intro p hp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hap p hp hd
  have hbf : (b : ZMod 504) ^ 5 ∈ fifths := by
    apply power_mem_of_support (primes := [5, 11]) (by decide) (by decide) hb
    intro p hp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hbp p hp hd
  have table : cubes.all (fun x => fifths.all (fun y => decide (x + y ≠ 16 ∧ x + y ≠ 256))) = true :=
    by decide
  have hne := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp table _ hac) _ hbf)
  intro he
  have hc := congrArg (fun n : ℕ => (n : ZMod 504)) he
  push_cast at hc
  rw [pow_right_comm, show (2 : ZMod 504) ^ 2 = 4 by decide] at hc
  exact (square_height_residue hm h3).elim (fun h => hne.1 (hc.trans h))
    (fun h => hne.2 (hc.trans h))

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


private theorem seeded_power_residue {r n modulus seed : ℕ} {ps rs : List ℕ}
    (hone : seed % modulus ∈ rs)
    (closed : ps.all (fun p => rs.all (fun x => rs.contains ((p ^ r * x) % modulus))) = true)
    (hn : 0 < n) (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ ps) :
    (seed * n ^ r) % modulus ∈ rs := by
  refine induction_on_primes (motive := fun n => 0 < n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∈ ps) → (seed * n ^ r) % modulus ∈ rs)
    (by omega) (by intro _ _; simpa using hone) ?_ n hn hs
  intro p a hp ih hpa hs
  have ha : 0 < a := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hpa)
  have hp' := hs p hp (dvd_mul_right _ _)
  have har := ih ha (fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd _))
  have h := List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp closed p hp') _ har)
  rw [Nat.mul_mod_mod] at h
  simpa only [mul_pow, mul_left_comm seed] using h

private theorem square_reduce_period {modulus period m : ℕ} (hm : 20 ≤ m)
    (hperiod : (4 : ZMod modulus) ^ 20 * (4 : ZMod modulus) ^ period = (4 : ZMod modulus) ^ 20) :
    (4 ^ m : ℕ) ≡ 4 ^ (20 + (m - 20) % period) [MOD modulus] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  have hpow (t : ℕ) : (4 : ZMod modulus) ^ 20 * ((4 : ZMod modulus) ^ period) ^ t =
      (4 : ZMod modulus) ^ 20 := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ ((4 : ZMod modulus) ^ period) t, ← mul_assoc, ih, hperiod]
  let t := m - 20
  have hmt : m = 20 + t := by dsimp [t]; omega
  have hexp : m = 20 + (t % period + period * (t / period)) := by rw [Nat.mod_add_div, ← hmt]
  calc
    _ = (4 : ZMod modulus) ^ 20 *
        ((4 : ZMod modulus) ^ (t % period) * ((4 : ZMod modulus) ^ period) ^ (t / period)) := by
      conv_lhs => rw [hexp, pow_add, pow_add, pow_mul]
    _ = (4 : ZMod modulus) ^ 20 *
        (((4 : ZMod modulus) ^ period) ^ (t / period) * (4 : ZMod modulus) ^ (t % period)) := by
      congr 1
      exact mul_comm _ _
    _ = _ := by rw [← mul_assoc, hpow, pow_add]

private theorem square_difference_mod {a b m modulus : ℕ} (hmod : 0 < modulus)
    (he : a ^ 3 + b ^ 5 = (2 ^ m) ^ 2) :
    a ^ 3 ≡ 4 ^ m % modulus + modulus - b ^ 5 % modulus [MOD modulus] := by
  let z := 4 ^ m % modulus
  let y := b ^ 5 % modulus
  have he' : a ^ 3 + b ^ 5 = 4 ^ m := by
    simpa only [pow_right_comm (2 : ℕ) m 2, show (2 : ℕ) ^ 2 = 4 by decide] using he
  have hs : a ^ 3 + y ≡ z [MOD modulus] := by
    calc
      a ^ 3 + y ≡ a ^ 3 + b ^ 5 [MOD modulus] :=
        (Nat.ModEq.refl _).add (Nat.mod_modEq _ _)
      _ = 4 ^ m := he'
      _ ≡ z [MOD modulus] := (Nat.mod_modEq _ _).symm
  have hy : y ≤ z + modulus := by
    have := Nat.mod_lt (b ^ 5) hmod
    dsimp [y, z]
    omega
  have hshift : z ≡ z + modulus [MOD modulus] := by simp [Nat.ModEq]
  apply Nat.ModEq.add_right_cancel' y
  rw [Nat.sub_add_cancel hy]
  exact hs.trans hshift

set_option maxRecDepth 22000 in
set_option maxHeartbeats 16000000 in
-- Kernel evaluation checks closure and compares the output and fifth-power residues.
private theorem no_dyadic_square_seventeen_in_cube {a b m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hm : 20 ≤ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m)
    (hs17 : 17 ∣ a)
    (haSupport : ∀ p : ℕ, p.Prime → p ∣ a → p ∈ [3, 5, 7, 13, 17])
    (hbSupport : ∀ p : ℕ, p.Prime → p ∣ b → p ∈ [5, 11]) :
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2 := by
  let outputs : List ℕ := [
      4, 16, 256, 319, 1024, 1276, 1339, 4351]
  have outputTable : ∀ i : Fin 60, ¬ 3 ∣ 20 + i.val → ¬ 5 ∣ 20 + i.val →
      4 ^ (20 + i.val) % 5355 ∈ outputs := by decide
  let i : Fin 60 := ⟨(m - 20) % 60, Nat.mod_lt _ (by decide)⟩
  have hz : 4 ^ m % 5355 ∈ outputs := by
    rw [square_reduce_period (period := 60) hm (by decide)]
    exact outputTable i (by dsimp [i]; omega) (by dsimp [i]; omega)
  let cubes : List ℕ := [
      0, 153, 476, 595, 748, 1071, 1394, 1547, 1666, 1700, 1989, 2142, 2295, 2465, 2584, 2618, 2737,
      2890, 3060, 3213, 3536, 3655, 3689, 3808, 3842, 4131, 4284, 4437, 4726, 4760, 4879, 4913, 5032]
  let fifths : List ℕ := [
      1, 5, 11, 25, 55, 71, 115, 121, 125, 151, 260, 275, 310, 320, 326, 355, 370, 386, 401, 515,
      575, 590, 605, 625, 631, 635, 641, 655, 755, 781, 820, 830, 890, 970, 985, 1031, 1096, 1135,
      1145, 1235, 1265, 1300, 1331, 1346, 1375, 1381, 1520, 1535, 1550, 1586, 1600, 1630, 1646, 1661,
      1696, 1726, 1775, 1850, 1865, 1885, 1891, 1901, 1930, 1961, 2005, 2041, 2165, 2206, 2216, 2245,
      2260, 2320, 2395, 2515, 2575, 2591, 2606, 2645, 2671, 2795, 2810, 2830, 2846, 2860, 2875, 2921,
      2950, 2956, 3025, 3125, 3155, 3175, 3205, 3236, 3265, 3275, 3340, 3410, 3440, 3460, 3466, 3520,
      3586, 3590, 3665, 3775, 3785, 3866, 3895, 3901, 3905, 3931, 3970, 4040, 4070, 4096, 4100, 4135,
      4150, 4246, 4285, 4295, 4355, 4405, 4411, 4415, 4435, 4450, 4481, 4531, 4610, 4670, 4685, 4736,
      4846, 4850, 4915, 4925, 5041, 5065, 5111, 5155, 5165, 5315]
  obtain ⟨a', rfl⟩ := hs17
  have ha' : 0 < a' := by omega
  have hac : (17 * a') ^ 3 % 5355 ∈ cubes := by
    rw [mul_pow]
    exact seeded_power_residue (by decide) (by decide) ha'
      (fun p hp hd => haSupport p hp (dvd_mul_of_dvd_right hd _))
  have hbf : b ^ 5 % 5355 ∈ fifths :=
    by simpa using (seeded_power_residue (seed := 1) (r := 5) (modulus := 5355)
      (rs := fifths) (by decide) (by decide) hb hbSupport)
  have table : outputs.all (fun z => fifths.all (fun y =>
      !cubes.contains ((z + 5355 - y) % 5355))) = true := by decide
  intro he
  have hd := square_difference_mod (by decide : 0 < 5355) he
  have hn := List.all_eq_true.mp (List.all_eq_true.mp table _ hz) _ hbf
  have hy : cubes.contains ((4 ^ m % 5355 + 5355 - b ^ 5 % 5355) % 5355) = true :=
    List.contains_iff_mem.mpr (hd ▸ hac)
  rw [hy] at hn
  contradiction

set_option maxRecDepth 22000 in
set_option maxHeartbeats 16000000 in
-- Kernel evaluation checks closure and compares the output and fifth-power residues.
private theorem no_dyadic_square_seventeen_in_fifth {a b m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hm : 20 ≤ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m)
    (hs17 : 17 ∣ b)
    (haSupport : ∀ p : ℕ, p.Prime → p ∣ a → p ∈ [3, 5, 7, 13])
    (hbSupport : ∀ p : ℕ, p.Prime → p ∣ b → p ∈ [5, 11, 17]) :
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2 := by
  let outputs : List ℕ := [
      16, 256, 16384, 65536, 149944, 171616, 277456, 342736, 448816, 514336, 686464, 729304, 791536,
      809944, 814984, 1135264, 1178104, 1258744, 1263784, 1522096, 1795264, 1799296, 1838104,
      1907656, 1923784, 1970896, 2057344, 2079016, 2184856, 2244064, 2248096, 2286904]
  have outputTable : ∀ i : Fin 60, ¬ 3 ∣ 20 + i.val → ¬ 5 ∣ 20 + i.val →
      4 ^ (20 + i.val) % 2356200 ∈ outputs := by decide
  let i : Fin 60 := ⟨(m - 20) % 60, Nat.mod_lt _ (by decide)⟩
  have hz : 4 ^ m % 2356200 ∈ outputs := by
    rw [square_reduce_period (period := 60) hm (by decide)]
    exact outputTable i (by dsimp [i]; omega) (by dsimp [i]; omega)
  let cubes1 : ℕ := 0xaa8a08a82208802aa0228aa28888a80a0280aa20228aa28828a80200802a28228aa28808aa0280a02a22228aa2880aa80220882a20a2aa
  have ha1 : cubes1.testBit (a ^ 3 % 440) = true :=
    power_mod_bit_of_support (by decide) (by decide) (by decide) ha haSupport
  let cubes2 : ℕ := 0x8020088208a00a0802022000082802882088020082aa20228a8802080a208a00a08000a220008280a8820800200828a20228a0a020028208a00a08000220000828828820820280828a20228a280a0008a08a00a28000220800828028820800202828a20228a08820008228a80a088022200208280288228002208a8a20a2aa
  have ha2 : cubes2.testBit (a ^ 3 % 1020) = true :=
    power_mod_bit_of_support (by decide) (by decide) (by decide) ha haSupport
  let cubes3 : ℕ := 0x408102000c18204002020608002041c1000e00102040c102040010302080020408100060838008081020408302040800206081000408102080010604101020408102000c104040c182000810004001020c08002040800206081020008182040018204080020408100000810204081020400101040800204081000608202000810204081020400006040810004081020018106040030206081000408100040c102080800204003020c0800204001020408182000818200001020608202041810004081020c081020400083040800704081000400302000810204083020008206060810404081000008106040018206082
  have ha3 : cubes3.testBit (a ^ 3 % 1925) = true :=
    power_mod_bit_of_support (by decide) (by decide) (by decide) ha haSupport
  let fifths : List ℕ := [
      2057, 4675, 10625, 17425, 23375, 36125, 51425, 54043, 59993, 67507, 70499, 73457, 79475, 88825,
      97801, 107525, 114257, 116875, 122825, 138601, 144925, 172975, 179707, 191675, 192049, 210001,
      216325, 232849, 257125, 260525, 304249, 328525, 331925, 372725, 397375, 416075, 425051, 434401,
      437393, 444125, 466225, 472175, 481525, 500225, 502843, 509575, 519299, 528649, 537251, 537625,
      552925, 563057, 565675, 571625, 578425, 584375, 628507, 631499, 649825, 661793, 724625, 727243,
      733193, 761651, 773993, 787457, 790075, 796025, 802825, 808775, 811801, 821525, 836825, 839443,
      852907, 855899, 864875, 874225, 883201, 892925, 899657, 902275, 906049, 908225, 930325, 958375,
      965107, 977075, 977449, 995401, 1001725, 1042525, 1045925, 1089649, 1113925, 1117325, 1148401,
      1158125, 1182775, 1201475, 1210451, 1219801, 1222793, 1229525, 1242649, 1251625, 1257575,
      1266925, 1285625, 1288243, 1294975, 1304699, 1314049, 1322651, 1323025, 1338325, 1348457,
      1351075, 1357025, 1363825, 1369775, 1413907, 1416899, 1419857, 1435225, 1447193, 1510025,
      1512643, 1547051, 1559393, 1572857, 1575475, 1581425, 1588225, 1594175, 1606925, 1622225,
      1624843, 1638307, 1641299, 1650275, 1659625, 1668601, 1678325, 1685057, 1687675, 1693625,
      1715725, 1743775, 1750507, 1756457, 1762475, 1762849, 1780801, 1787125, 1827925, 1831325,
      1875049, 1899325, 1902725, 1943525, 1968175, 1986875, 1995851, 2005201, 2008193, 2014925,
      2037025, 2042975, 2052325, 2071025, 2073643, 2079593, 2080375, 2090099, 2099449, 2108051,
      2108425, 2123725, 2133857, 2136475, 2142425, 2149225, 2155175, 2199307, 2202299, 2220625,
      2232593, 2295425, 2298043, 2332451, 2344793]
  obtain ⟨b', rfl⟩ := hs17
  have hb' : 0 < b' := by omega
  have hbf : (17 * b') ^ 5 % 2356200 ∈ fifths := by
    rw [mul_pow]
    exact seeded_power_residue (by decide) (by decide) hb'
      (fun p hp hd => hbSupport p hp (dvd_mul_of_dvd_right hd _))
  have table : outputs.all (fun z => fifths.all (fun y =>
      !(cubes1.testBit ((z + 2356200 - y) % 440) &&
        cubes2.testBit ((z + 2356200 - y) % 1020) &&
        cubes3.testBit ((z + 2356200 - y) % 1925)))) = true := by decide
  intro he
  have hd := square_difference_mod (by decide : 0 < 2356200) he
  have hn := List.all_eq_true.mp (List.all_eq_true.mp table _ hz) _ hbf
  have hd1 : a ^ 3 % 440 = (4 ^ m % 2356200 + 2356200 - (17 * b') ^ 5 % 2356200) % 440 :=
    hd.of_dvd (by decide)
  have hd2 : a ^ 3 % 1020 = (4 ^ m % 2356200 + 2356200 - (17 * b') ^ 5 % 2356200) % 1020 :=
    hd.of_dvd (by decide)
  have hd3 : a ^ 3 % 1925 = (4 ^ m % 2356200 + 2356200 - (17 * b') ^ 5 % 2356200) % 1925 :=
    hd.of_dvd (by decide)
  simp [← hd1, ← hd2, ← hd3, ha1, ha2, ha3] at hn

/-- Output that is an exact cube. -/
def H1 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → 3 ∣ m →
    (¬ 5 ∣ m → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

/-- Remaining heights with a base prime above 17. -/
def H2 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → ¬ 3 ∣ m → ¬ 5 ∣ m → ¬ 3 ∣ b →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ a → 5 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1) →
    (∃ q : ℕ, q.Prime ∧ q ∣ a * b ∧ 17 < q) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

/-- A fifth-power output at a height outside the cubic child. -/
def H3 : Prop :=
  ∀ {a b m : ℕ}, 1 < a → 1 < b → a % 2 = 1 → b % 2 = 1 → Nat.gcd a b = 1 →
    a % 8 + b % 8 = 8 → 20 ≤ m → ¬ 3 ∣ m → 5 ∣ m → ¬ 3 ∣ b →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → 3 ∣ ℓ - 1 → (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1) →
    a ^ 3 + b ^ 5 ≠ (2 ^ m) ^ 2

private theorem small_prime {q : ℕ} (hp : q.Prime) (hle : q ≤ 17) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
  have table : ∀ i : Fin 18, i.val.Prime →
      i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 := by decide
  exact table ⟨q, by omega⟩ hp

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2.H1 := by
  intro h1 h2 h3 a b m ha hb hao hbo hcop h8 he
  by_cases hm : m < 20
  · exact no_short ha hb hbo hm he
  have hm20 : 20 ≤ m := by omega
  have he' : a ^ 3 + b ^ 5 = (2 : ℕ) ^ (2 * m) := by
    simpa only [← pow_mul, Nat.mul_comm m 2] using he
  have hcube (hdiv : ¬ 3 ∣ m) (ℓ : ℕ) (hℓ : ℓ.Prime) (hbℓ : ℓ ∣ b) (hdeg : 3 ∣ ℓ - 1) :
      (2 : ZMod ℓ) ^ ((ℓ - 1) / 3) = 1 := by
    by_contra h
    have := prime_dvd_dyadic_height_of_nonpower
      (by decide : Nat.Prime 3) hℓ hdeg h (by decide) hbℓ he'
    omega
  have hfifth (hdiv5 : ¬ 5 ∣ m) (ℓ : ℕ) (hℓ : ℓ.Prime) (haℓ : ℓ ∣ a) (hdeg : 5 ∣ ℓ - 1) :
      (2 : ZMod ℓ) ^ ((ℓ - 1) / 5) = 1 := by
    by_contra h
    have he'' : b ^ 5 + a ^ 3 = (2 : ℕ) ^ (2 * m) := by
      simpa only [Nat.add_comm] using he'
    have := prime_dvd_dyadic_height_of_nonpower
      (by decide : Nat.Prime 5) hℓ hdeg h (by decide) haℓ he''
    omega
  by_cases hdiv : 3 ∣ m
  · exact h1 ha hb hao hbo hcop h8 hm20 hdiv hfifth he
  have hb3 : ¬ 3 ∣ b := fun hb' => hdiv (three_dvd_height hb' he)
  have hcube := hcube hdiv
  by_cases hdiv5 : 5 ∣ m
  · exact h3 ha hb hao hbo hcop h8 hm20 hdiv hdiv5 hb3 hcube he
  have hfifth := hfifth hdiv5
  by_cases hlarge : ∃ q : ℕ, q.Prime ∧ q ∣ a * b ∧ 17 < q
  · exact h2 ha hb hao hbo hcop h8 hm20 hdiv hdiv5 hb3 hcube hfifth hlarge he
  have hs : ∀ q : ℕ, q.Prime → q ∣ a * b →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
    intro q hp hq
    apply small_prime hp
    by_contra! h
    exact hlarge ⟨q, hp, hq, h⟩
  have hbs : ∀ q : ℕ, q.Prime → q ∣ b → q = 5 ∨ q = 11 ∨ q = 17 := by
    intro q hp hq
    rcases hs q hp (dvd_mul_of_dvd_right hq _) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact (hb3 hq).elim
    · exact Or.inl rfl
    · exact (by decide : (2 : ZMod 7) ^ ((7 - 1) / 3 : ℕ) ≠ 1) (hcube 7 hp hq (by decide)) |>.elim
    · exact Or.inr (Or.inl rfl)
    · exact (by decide : (2 : ZMod 13) ^ ((13 - 1) / 3 : ℕ) ≠ 1) (hcube 13 hp hq (by decide)) |>.elim
    · exact Or.inr (Or.inr rfl)
  have has : ∀ q : ℕ, q.Prime → q ∣ a → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 17 := by
    intro q hp hq
    rcases hs q hp (dvd_mul_of_dvd_left hq _) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (by decide : (2 : ZMod 11) ^ ((11 - 1) / 5 : ℕ) ≠ 1) (hfifth 11 hp hq (by decide)) |>.elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have h17 (ha17 : 17 ∣ a) (hb17 : 17 ∣ b) : False := by
    have h := Nat.dvd_gcd ha17 hb17
    rw [hcop] at h
    exact (by decide : ¬ 17 ∣ (1 : ℕ)) h
  by_cases ha17 : 17 ∣ a
  · have hbSupport : ∀ q : ℕ, q.Prime → q ∣ b → q ∈ [5, 11] := by
      intro q hp hd
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases hbs q hp hd with h | h | rfl
      · exact Or.inl h
      · exact Or.inr h
      · exact (h17 ha17 hd).elim
    apply no_dyadic_square_seventeen_in_cube (by omega) (by omega) hm20 hdiv hdiv5 ha17 _ hbSupport he
    intro q hp hd
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using has q hp hd
  have haSupport : ∀ q : ℕ, q.Prime → q ∣ a → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 := by
    intro q hp hd
    rcases has q hp hd with h | h | h | h | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact (ha17 hd).elim
  by_cases hb17 : 17 ∣ b
  · apply no_dyadic_square_seventeen_in_fifth (by omega) (by omega) hm20 hdiv hdiv5 hb17 _ _ he
    · intro q hp hd
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using haSupport q hp hd
    · intro q hp hd
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hbs q hp hd
  have hbSupport : ∀ q : ℕ, q.Prime → q ∣ b → q = 5 ∨ q = 11 := by
    intro q hp hd
    rcases hbs q hp hd with h | h | rfl
    · exact Or.inl h
    · exact Or.inr h
    · exact (hb17 hd).elim
  exact no_smooth_dyadic_square (by omega) (by omega) (by omega) hdiv haSupport hbSupport he

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R2_H1_R2
