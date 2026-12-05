import OMAStatements.S_oeis_a262375

-- Problem: A262375: Smallest prime factor of 4*n! - 1.
-- Upstream: formal-conjectures statements/oeis-a262375.lean:0 (declaration OMA.S_oeis_a262375.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Independent disproof at n = 25: 4*25! - 1 = 61651424911 * 1006381284177809 (both prime via Lucas certificates).

namespace A262375Disproof

open OMA.S_oeis_a262375

private def powModHex (a m : ℕ) : List ℕ → ℕ
  | [] => 1 % m
  | d :: ds =>
    let r := powModHex a m ds
    let r2 := (r * r) % m
    let r4 := (r2 * r2) % m
    let r8 := (r4 * r4) % m
    let r16 := (r8 * r8) % m
    (r16 * (a ^ d % m)) % m

private def hexVal : List ℕ → ℕ
  | [] => 0
  | d :: ds => 16 * hexVal ds + d

private lemma pow16_mod (x m : ℕ) :
    let x2 := (x * x) % m
    let x4 := (x2 * x2) % m
    let x8 := (x4 * x4) % m
    (x8 * x8) % m = x ^ 16 % m := by
  dsimp only
  rw [show x ^ 16 = (((x * x) * (x * x)) * ((x * x) * (x * x))) *
      (((x * x) * (x * x)) * ((x * x) * (x * x))) by ring]
  simp only [Nat.mul_mod, Nat.mod_mod]

private lemma powModHex_eq (a m : ℕ) (ds : List ℕ) :
    powModHex a m ds = a ^ hexVal ds % m := by
  induction ds with
  | nil => simp [powModHex, hexVal]
  | cons d ds ih =>
    simp only [powModHex, hexVal, ih]
    rw [pow16_mod, ← Nat.pow_mod, ← pow_mul, mul_comm (hexVal ds) 16]
    rw [← Nat.mul_mod, ← pow_add]

private lemma zmod_pow_eq_of_powModHex {p a r e : ℕ} (ds : List ℕ)
    (he : hexVal ds = e) (h : powModHex a p ds = r) :
    (a : ZMod p) ^ e = (r : ZMod p) := by
  rw [← he, ← h, powModHex_eq]
  rw [← Nat.cast_pow, ZMod.natCast_mod]

private lemma natCast_ne_one_zmod {p r : ℕ} (hp : 1 < p) (hr1 : 1 < r) (hrp : r < p) :
    (r : ZMod p) ≠ 1 := by
  have : Fact (1 < p) := ⟨hp⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrp, ZMod.val_one] at hval
  omega

private lemma zmod_pow_ne_one_of_powModHex {p a e : ℕ} (ds : List ℕ)
    (hp : 1 < p) (he : hexVal ds = e)
    (hr1 : 1 < powModHex a p ds) (hrp : powModHex a p ds < p) :
    (a : ZMod p) ^ e ≠ 1 := by
  rw [zmod_pow_eq_of_powModHex ds he rfl]
  exact natCast_ne_one_zmod hp hr1 hrp

private lemma prime_223837 : Nat.Prime 223837 := by
  apply lucas_primality 223837 (5 : ZMod 223837)
  · have h := zmod_pow_eq_of_powModHex (p := 223837) (a := 5) (r := 1) (e := 223836)
      [12, 5, 10, 6, 3] (by decide) (by decide)
    simpa using h
  · intro q hq hdvd
    have hfac : (223837 - 1 : ℕ) = 2 * 2 * 3 * 23 * 811 := by decide
    rw [hfac] at hdvd
    have hcases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 811 := by
      have h2 : Nat.Prime 2 := by norm_num
      have h3 : Nat.Prime 3 := by norm_num
      have h23 : Nat.Prime 23 := by norm_num
      have h811 : Nat.Prime 811 := by norm_num
      rcases hq.dvd_mul.mp hdvd with h1 | h1
      · rcases hq.dvd_mul.mp h1 with h1 | h1
        · rcases hq.dvd_mul.mp h1 with h1 | h1
          · rcases hq.dvd_mul.mp h1 with h1 | h1
            · left; exact (Nat.prime_dvd_prime_iff_eq hq h2).mp h1
            · left; exact (Nat.prime_dvd_prime_iff_eq hq h2).mp h1
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hq h3).mp h1
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq h23).mp h1
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq h811).mp h1
    rcases hcases with rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_powModHex [14, 2, 5, 11, 1] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [4, 7, 3, 2, 1] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [4, 0, 6, 2] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [4, 1, 1] (by decide) (by decide) (by decide) (by decide)

private def P : ℕ := 61651424911
private def Q : ℕ := 1006381284177809

private lemma prime_P : Nat.Prime P := by
  apply lucas_primality P (3 : ZMod P)
  · have h := zmod_pow_eq_of_powModHex (p := P) (a := 3) (r := 1) (e := P - 1)
      [14, 8, 6, 1, 6, 11, 10, 5, 14] (by decide) (by decide)
    simpa using h
  · intro q hq hdvd
    have hfac : P - 1 = 2 * 3 * 5 * 9181 * 223837 := by decide
    rw [hfac] at hdvd
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 9181 ∨ q = 223837 := by
      have h2 : Nat.Prime 2 := by norm_num
      have h3 : Nat.Prime 3 := by norm_num
      have h5 : Nat.Prime 5 := by norm_num
      have h9181 : Nat.Prime 9181 := by norm_num
      rcases hq.dvd_mul.mp hdvd with h1 | h1
      · rcases hq.dvd_mul.mp h1 with h1 | h1
        · rcases hq.dvd_mul.mp h1 with h1 | h1
          · rcases hq.dvd_mul.mp h1 with h1 | h1
            · left; exact (Nat.prime_dvd_prime_iff_eq hq h2).mp h1
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hq h3).mp h1
          · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq h5).mp h1
        · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq h9181).mp h1
      · right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq prime_223837).mp h1
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_powModHex [7, 4, 11, 0, 11, 5, 13, 2, 7] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [10, 13, 12, 5, 7, 14, 8, 12, 4] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [6, 11, 7, 3, 1, 15, 14, 13, 2] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [6, 14, 6, 7, 6, 6] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [6, 14, 3, 3, 4] (by decide) (by decide) (by decide) (by decide)

private lemma prime_Q : Nat.Prime Q := by
  apply lucas_primality Q (3 : ZMod Q)
  · have h := zmod_pow_eq_of_powModHex (p := Q) (a := 3) (r := 1) (e := Q - 1)
      [0, 9, 7, 11, 3, 15, 6, 6, 12, 4, 3, 9, 3] (by decide) (by decide)
    simpa using h
  · intro q hq hdvd
    have hfac : Q - 1 = 2 ^ 4 * 7 * 11 * 47 * 157 * 8219 * 13469 := by decide
    rw [hfac] at hdvd
    have hcases : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 47 ∨ q = 157 ∨ q = 8219 ∨ q = 13469 := by
      have h2 : Nat.Prime 2 := by norm_num
      have h7 : Nat.Prime 7 := by norm_num
      have h11 : Nat.Prime 11 := by norm_num
      have h47 : Nat.Prime 47 := by norm_num
      have h157 : Nat.Prime 157 := by norm_num
      have h8219 : Nat.Prime 8219 := by norm_num
      have h13469 : Nat.Prime 13469 := by norm_num
      rcases hq.dvd_mul.mp hdvd with h1 | h1
      · rcases hq.dvd_mul.mp h1 with h1 | h1
        · rcases hq.dvd_mul.mp h1 with h1 | h1
          · rcases hq.dvd_mul.mp h1 with h1 | h1
            · rcases hq.dvd_mul.mp h1 with h1 | h1
              · rcases hq.dvd_mul.mp h1 with h1 | h1
                · left; exact (Nat.prime_dvd_prime_iff_eq hq h2).mp (hq.dvd_of_dvd_pow h1)
                · right; left; exact (Nat.prime_dvd_prime_iff_eq hq h7).mp h1
              · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq h11).mp h1
            · right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq h47).mp h1
          · right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq h157).mp h1
        · right; right; right; right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq h8219).mp h1
      · right; right; right; right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq h13469).mp h1
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one_of_powModHex [8, 12, 11, 13, 9, 7, 3, 3, 6, 10, 9, 12, 1] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [0, 15, 7, 8, 0, 9, 5, 12, 1, 12, 2, 8] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [0, 11, 0, 1, 9, 11, 13, 7, 5, 3, 3, 5] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [0, 7, 13, 12, 2, 9, 4, 7, 9, 7, 3, 1] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [0, 13, 8, 9, 14, 0, 6, 7, 4, 13, 5] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [0, 11, 15, 3, 5, 5, 2, 8, 12, 1] (by decide) (by decide) (by decide) (by decide)
    · exact zmod_pow_ne_one_of_powModHex [0, 13, 8, 5, 15, 8, 5, 6, 1, 1] (by decide) (by decide) (by decide) (by decide)

private lemma value_25_eq : value 25 = P * Q := by
  decide

private lemma not_prime_value_25 : ¬ (value 25).Prime := by
  rw [value_25_eq]
  exact Nat.not_prime_mul (by decide) (by decide)

private lemma term_25_eq : term 25 = P := by
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd (by decide) ⟨Q, value_25_eq⟩
  · have hne1 : value 25 ≠ 1 := by rw [value_25_eq]; decide
    have hrp : (term 25).Prime := Nat.minFac_prime hne1
    have hrdvd : term 25 ∣ P * Q := value_25_eq ▸ Nat.minFac_dvd (value 25)
    rcases hrp.dvd_mul.mp hrdvd with h1 | h1
    · rw [(Nat.prime_dvd_prime_iff_eq hrp prime_P).mp h1]
    · rw [(Nat.prime_dvd_prime_iff_eq hrp prime_Q).mp h1]
      decide

private lemma term_le_P_of_le_11 {k : ℕ} (hk : k ≤ 11) : term k ≤ P := by
  have hfac : k.factorial ≤ (11 : ℕ).factorial := Nat.factorial_le hk
  have hpos : 0 < value k := by
    have hf : 1 ≤ k.factorial := Nat.factorial_pos k
    unfold value
    omega
  have hle1 : term k ≤ value k := Nat.minFac_le hpos
  have hle2 : value k ≤ value 11 := by
    unfold value
    omega
  have hle3 : value 11 ≤ P := by decide
  exact hle1.trans (hle2.trans hle3)

private lemma term_le_P_of_dvd {k d : ℕ} (hd2 : 2 ≤ d) (hdP : d ≤ P)
    (hmod : value k % d = 0) : term k ≤ P :=
  (Nat.minFac_le_of_dvd hd2 (Nat.dvd_of_mod_eq_zero hmod)).trans hdP

private lemma record_25 : ∀ k < 25, term k ≤ term 25 := by
  rw [term_25_eq]
  intro k hk
  by_cases h11 : k ≤ 11
  · exact term_le_P_of_le_11 h11
  · interval_cases k
    · exact term_le_P_of_dvd (d := 73) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 47) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 61) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 4993) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 43) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 455999) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 409) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 1562713) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 1249) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 59) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 50207) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 29) (by decide) (by decide) (by decide)
    · exact term_le_P_of_dvd (d := 71) (by decide) (by decide) (by decide)

end A262375Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262375.main) := by
  intro hmain
  exact A262375Disproof.not_prime_value_25 ((hmain 25).mp A262375Disproof.record_25)
