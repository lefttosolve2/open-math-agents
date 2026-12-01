import OMAStatements.S_oeis_a304177
import Mathlib

namespace OMA.A304177Proof

open OMA.S_oeis_a304177

private lemma vSeq_formula {R : Type*} [CommRing R] (x : ℤ) (w wc : R)
    (hw : w * wc = 1) (hx : (x : R) = w + wc) :
    ∀ k : ℕ, (vSeq x k : R) = w ^ (2 ^ k) + wc ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simpa [vSeq] using hx
  | succ k ih =>
    simp only [vSeq, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, ih]
    have hmul : (w ^ 2 ^ k) * (wc ^ 2 ^ k) = 1 := by
      rw [← mul_pow, hw, one_pow]
    calc (w ^ 2 ^ k + wc ^ 2 ^ k) ^ 2 - 2
        = (w ^ 2 ^ k) ^ 2 + (wc ^ 2 ^ k) ^ 2 + 2 * ((w ^ 2 ^ k) * (wc ^ 2 ^ k)) - 2 := by ring
      _ = w ^ (2 ^ (k + 1)) + wc ^ (2 ^ (k + 1)) := by
          rw [hmul, ← pow_mul, ← pow_mul, pow_succ]; ring

private lemma bSeq_formula {R : Type*} [CommRing R] (u uc : R)
    (hprod : u * uc = 1) (hsum : u + uc = 8) :
    ∀ n : ℕ, (bSeq n : R) = u ^ (2 * n + 1) + uc ^ (2 * n + 1) := by
  have hsq : u ^ 2 + uc ^ 2 = 62 := by
    linear_combination (u + uc + 8) * hsum - 2 * hprod
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa [bSeq] using hsum.symm
    | 1 =>
      simp only [bSeq, Int.cast_ofNat]
      linear_combination -61 * hsum - (u + uc) * hsq + (u + uc) * hprod
    | k + 2 =>
      simp only [bSeq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have h1 : u ^ (2 * (k + 2) + 1) = u ^ (2 * (k + 1) + 1) * u ^ 2 := by
        rw [← pow_add]; ring_nf
      have h2 : uc ^ (2 * (k + 2) + 1) = uc ^ (2 * (k + 1) + 1) * uc ^ 2 := by
        rw [← pow_add]; ring_nf
      have h3 : u ^ (2 * (k + 1) + 1) * uc ^ 2 = u ^ (2 * k + 1) := by
        calc u ^ (2 * (k + 1) + 1) * uc ^ 2
            = u ^ (2 * k + 1) * (u * uc) ^ 2 := by rw [mul_pow, ← mul_assoc, ← pow_add]; ring_nf
          _ = u ^ (2 * k + 1) := by rw [hprod, one_pow, mul_one]
      have h4 : uc ^ (2 * (k + 1) + 1) * u ^ 2 = uc ^ (2 * k + 1) := by
        calc uc ^ (2 * (k + 1) + 1) * u ^ 2
            = uc ^ (2 * k + 1) * (u * uc) ^ 2 := by
                rw [mul_pow, mul_comm (u ^ 2), ← mul_assoc, ← pow_add]; ring_nf
          _ = uc ^ (2 * k + 1) := by rw [hprod, one_pow, mul_one]
      rw [h1, h2]
      linear_combination -(u ^ (2 * (k + 1) + 1) + uc ^ (2 * (k + 1) + 1)) * hsq + h3 + h4

private lemma cSeq_formula {R : Type*} [CommRing R] (u uc : R)
    (hprod : u * uc = 1) (hsum : u + uc = 22) :
    ∀ n : ℕ, (cSeq n : R) = u ^ (2 * n + 1) + uc ^ (2 * n + 1) := by
  have hsq : u ^ 2 + uc ^ 2 = 482 := by
    linear_combination (u + uc + 22) * hsum - 2 * hprod
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa [cSeq] using hsum.symm
    | 1 =>
      simp only [cSeq, Int.cast_ofNat]
      linear_combination -481 * hsum - (u + uc) * hsq + (u + uc) * hprod
    | k + 2 =>
      simp only [cSeq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have h1 : u ^ (2 * (k + 2) + 1) = u ^ (2 * (k + 1) + 1) * u ^ 2 := by
        rw [← pow_add]; ring_nf
      have h2 : uc ^ (2 * (k + 2) + 1) = uc ^ (2 * (k + 1) + 1) * uc ^ 2 := by
        rw [← pow_add]; ring_nf
      have h3 : u ^ (2 * (k + 1) + 1) * uc ^ 2 = u ^ (2 * k + 1) := by
        calc u ^ (2 * (k + 1) + 1) * uc ^ 2
            = u ^ (2 * k + 1) * (u * uc) ^ 2 := by rw [mul_pow, ← mul_assoc, ← pow_add]; ring_nf
          _ = u ^ (2 * k + 1) := by rw [hprod, one_pow, mul_one]
      have h4 : uc ^ (2 * (k + 1) + 1) * u ^ 2 = uc ^ (2 * k + 1) := by
        calc uc ^ (2 * (k + 1) + 1) * u ^ 2
            = uc ^ (2 * k + 1) * (u * uc) ^ 2 := by
                rw [mul_pow, mul_comm (u ^ 2), ← mul_assoc, ← pow_add]; ring_nf
          _ = uc ^ (2 * k + 1) := by rw [hprod, one_pow, mul_one]
      rw [h1, h2]
      linear_combination -(u ^ (2 * (k + 1) + 1) + uc ^ (2 * (k + 1) + 1)) * hsq + h3 + h4

private lemma fermat_mod_16 (m : ℕ) (hm : 2 ≤ m) : (2 ^ 2 ^ m + 1) % 16 = 1 := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hdvd : 16 ∣ 2 ^ 2 ^ m := by
    have : 2 ^ 4 ∣ 2 ^ 2 ^ m := Nat.pow_dvd_pow 2 h4
    simpa using this
  omega

private lemma fermat_mod_3 (m : ℕ) (hm : 2 ≤ m) : (2 ^ 2 ^ m + 1) % 3 = 2 := by
  have heven : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  rcases heven with ⟨k, hk⟩
  rw [hk, pow_mul]
  have h4 : (2 ^ 2) ^ k % 3 = 1 := by
    have : 2 ^ 2 ≡ 1 [MOD 3] := by decide
    have hpow := this.pow k
    simpa [Nat.ModEq] using hpow
  omega

private lemma fermat_mod_5 (m : ℕ) (hm : 2 ≤ m) : (2 ^ 2 ^ m + 1) % 5 = 2 := by
  have h4 : 4 ∣ 2 ^ m := by
    have : 2 ^ 2 ∣ 2 ^ m := Nat.pow_dvd_pow 2 hm
    simpa using this
  rcases h4 with ⟨k, hk⟩
  rw [hk, pow_mul]
  have h16 : (2 ^ 4) ^ k % 5 = 1 := by
    have : 2 ^ 4 ≡ 1 [MOD 5] := by decide
    have hpow := this.pow k
    simpa [Nat.ModEq] using hpow
  omega

private lemma fermat_ge_17 (m : ℕ) (hm : 2 ≤ m) : 17 ≤ 2 ^ 2 ^ m + 1 := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have h16 : 16 ≤ 2 ^ 2 ^ m := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right (by omega) h4
  omega

private lemma fermat_legendre (m : ℕ) (hm : 2 ≤ m) (hp : Nat.Prime (2 ^ 2 ^ m + 1)) :
    (2 : ZMod (2 ^ 2 ^ m + 1)) ^ ((2 ^ 2 ^ m + 1) / 2) = 1 ∧
    (3 : ZMod (2 ^ 2 ^ m + 1)) ^ ((2 ^ 2 ^ m + 1) / 2) = -1 ∧
    (5 : ZMod (2 ^ 2 ^ m + 1)) ^ ((2 ^ 2 ^ m + 1) / 2) = -1 := by
  set p := 2 ^ 2 ^ m + 1
  have : Fact p.Prime := ⟨hp⟩
  have hm16 : p % 16 = 1 := fermat_mod_16 m hm
  have hm8 : p % 8 = 1 := by omega
  have hm4 : p % 4 = 1 := by omega
  have hm3 : p % 3 = 2 := fermat_mod_3 m hm
  have hm5 : p % 5 = 2 := fermat_mod_5 m hm
  have hge17 : 17 ≤ p := fermat_ge_17 m hm
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hp5 : p ≠ 5 := by omega
  have h2leg : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hm8, show p % 2 = 1 by omega]
  have h3leg : legendreSym p 3 = -1 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hqr := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) hm4 (by decide)
    change legendreSym p (3 : ℕ) = -1
    rw [← hqr]
    have hmod : (p : ZMod 3) = (2 : ZMod 3) := by
      rw [← ZMod.natCast_mod p 3, hm3]; rfl
    have heq : legendreSym 3 (p : ℤ) = legendreSym 3 2 := by
      simp [legendreSym, quadraticCharFun, hmod]
    rw [heq, legendreSym.at_two (by decide)]; rfl
  have h5leg : legendreSym p 5 = -1 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hqr := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 5) hm4 (by decide)
    change legendreSym p (5 : ℕ) = -1
    rw [← hqr]
    have hmod : (p : ZMod 5) = (2 : ZMod 5) := by
      rw [← ZMod.natCast_mod p 5, hm5]; rfl
    have heq : legendreSym 5 (p : ℤ) = legendreSym 5 2 := by
      simp [legendreSym, quadraticCharFun, hmod]
    rw [heq, legendreSym.at_two (by decide)]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := legendreSym.eq_pow p 2
    rw [h2leg] at h; simpa using h.symm
  · have h := legendreSym.eq_pow p 3
    rw [h3leg] at h; simpa using h.symm
  · have h := legendreSym.eq_pow p 5
    rw [h5leg] at h; simpa using h.symm

private lemma forward_helper (m n : ℕ) (hm : 2 ≤ m) (hp : Nat.Prime (2 ^ 2 ^ m + 1))
    (seq : ℕ → ℤ) (u uc : ZMod (2 ^ 2 ^ m + 1))
    (hprod : u * uc = 1)
    (hseq : (seq n : ZMod (2 ^ 2 ^ m + 1)) = u ^ (2 * n + 1) + uc ^ (2 * n + 1))
    (hpow : u ^ ((2 ^ 2 ^ m + 1) / 2) = -1) :
    ((2 ^ 2 ^ m + 1 : ℕ) : ℤ) ∣ vSeq (seq n) (2 ^ m - 2) := by
  haveI : Fact (Nat.Prime (2 ^ 2 ^ m + 1)) := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hv := vSeq_formula (seq n) (u ^ (2 * n + 1)) (uc ^ (2 * n + 1))
    (by rw [← mul_pow, hprod, one_pow]) hseq (2 ^ m - 2)
  rw [hv]
  have h4 : 2 ≤ 2 ^ m := by
    calc 2 ≤ 4 := by norm_num
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hexp : 2 ^ (2 ^ m - 2) * 2 = (2 ^ 2 ^ m + 1) / 2 := by
    have h1 : 2 ^ (2 ^ m - 2) * 2 = 2 ^ (2 ^ m - 1) := by
      rw [← pow_succ]; congr 1; omega
    have h2 : (2 ^ 2 ^ m + 1) / 2 = 2 ^ (2 ^ m - 1) := by
      have hp_eq : 2 ^ 2 ^ m = 2 * 2 ^ (2 ^ m - 1) := by
        rw [mul_comm, ← pow_succ]; congr 1; omega
      omega
    omega
  have hw_eq : (u ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2) *
      ((u ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2) + (uc ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2)) = 0 := by
    have h1 : (u ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2) * (u ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2) = -1 := by
      calc (u ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2) * (u ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2)
          = (u ^ (2 * n + 1)) ^ (2 ^ (2 ^ m - 2) * 2) := by
              rw [← pow_add, mul_two]
        _ = (u ^ ((2 ^ 2 ^ m + 1) / 2)) ^ (2 * n + 1) := by
              rw [hexp, ← pow_mul, mul_comm, pow_mul]
        _ = (-1 : ZMod (2 ^ 2 ^ m + 1)) ^ (2 * n + 1) := by rw [hpow]
        _ = -1 := by rw [Odd.neg_one_pow ⟨n, rfl⟩]
    have h2 : (u ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2) * (uc ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2) = 1 := by
      rw [← mul_pow, ← mul_pow, hprod, one_pow, one_pow]
    rw [mul_add, h1, h2, neg_add_cancel]
  have hu_ne : (u ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2) ≠ 0 := by
    intro h0
    have h1 : (u ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2) * (uc ^ (2 * n + 1)) ^ 2 ^ (2 ^ m - 2) = 1 := by
      rw [← mul_pow, ← mul_pow, hprod, one_pow, one_pow]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact (mul_eq_zero.mp hw_eq).resolve_left hu_ne

private lemma forward_bSeq (m n : ℕ) (hm : 2 ≤ m) (hp : Nat.Prime (2 ^ 2 ^ m + 1)) :
    ((2 ^ 2 ^ m + 1 : ℕ) : ℤ) ∣ vSeq (bSeq n) (2 ^ m - 2) := by
  set p := 2 ^ 2 ^ m + 1
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2, h3, h5⟩ := fermat_legendre m hm hp
  have hge17 : 17 ≤ p := fermat_ge_17 m hm
  have h15sq : IsSquare (15 : ZMod p) := by
    have h15pow : (15 : ZMod p) ^ (p / 2) = 1 := by
      have : (15 : ZMod p) = 3 * 5 := by norm_num
      rw [this, mul_pow, h3, h5]; norm_num
    have h15ne : (15 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 15 := (ZMod.natCast_eq_zero_iff 15 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact (ZMod.euler_criterion p h15ne).mpr h15pow
  rcases h15sq with ⟨r, hr⟩
  have hr2 : r ^ 2 = 15 := by rw [sq]; exact hr.symm
  set u : ZMod p := 4 + r
  set uc : ZMod p := 4 - r
  have hprod : u * uc = 1 := by
    change (4 + r) * (4 - r) = 1
    linear_combination -hr2
  have hsum : u + uc = 8 := by change (4 + r) + (4 - r) = 8; ring
  have h3r_ne : (3 + r : ZMod p) ≠ 0 := by
    intro h0
    have hr3 : r = -3 := eq_neg_of_add_eq_zero_right h0
    rw [hr3] at hr2
    have h6 : (6 : ZMod p) = 0 := by linear_combination -hr2
    have hd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h6)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have h3r_sq : (3 + r) ^ 2 = 6 * u := by
    change (3 + r) ^ 2 = 6 * (4 + r)
    linear_combination hr2
  have hdiv2 : 2 * (p / 2) = p - 1 := by
    have : p % 2 = 1 := by have := fermat_mod_16 m hm; omega
    omega
  have hpow : u ^ (p / 2) = -1 := by
    have h1 : ((3 + r) ^ 2) ^ (p / 2) = 1 := by
      rw [← pow_mul, hdiv2]
      exact ZMod.pow_card_sub_one_eq_one h3r_ne
    rw [h3r_sq, mul_pow] at h1
    have h6 : (6 : ZMod p) ^ (p / 2) = -1 := by
      have : (6 : ZMod p) = 2 * 3 := by norm_num
      rw [this, mul_pow, h2, h3]; norm_num
    rw [h6] at h1
    linear_combination -h1
  exact forward_helper m n hm hp bSeq u uc hprod (bSeq_formula u uc hprod hsum n) hpow

private lemma forward_cSeq (m n : ℕ) (hm : 2 ≤ m) (hp : Nat.Prime (2 ^ 2 ^ m + 1)) :
    ((2 ^ 2 ^ m + 1 : ℕ) : ℤ) ∣ vSeq (cSeq n) (2 ^ m - 2) := by
  set p := 2 ^ 2 ^ m + 1
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2, h3, h5⟩ := fermat_legendre m hm hp
  have hge17 : 17 ≤ p := fermat_ge_17 m hm
  have h30sq : IsSquare (30 : ZMod p) := by
    have h30pow : (30 : ZMod p) ^ (p / 2) = 1 := by
      have : (30 : ZMod p) = 2 * 3 * 5 := by norm_num
      rw [this, mul_pow, mul_pow, h2, h3, h5]; norm_num
    have h30ne : (30 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 30 := (ZMod.natCast_eq_zero_iff 30 p).mp (by simpa using h0)
      have hle := Nat.le_of_dvd (by norm_num) hd
      have hm16 := fermat_mod_16 m hm
      have hp17 : p = 17 := by omega
      rw [hp17] at hd; norm_num at hd
    exact (ZMod.euler_criterion p h30ne).mpr h30pow
  rcases h30sq with ⟨r, hr⟩
  have hr2 : r ^ 2 = 30 := by rw [sq]; exact hr.symm
  set u : ZMod p := 11 + 2 * r
  set uc : ZMod p := 11 - 2 * r
  have hprod : u * uc = 1 := by
    change (11 + 2 * r) * (11 - 2 * r) = 1
    linear_combination -4 * hr2
  have hsum : u + uc = 22 := by change (11 + 2 * r) + (11 - 2 * r) = 22; ring
  have h5r_ne : (5 + r : ZMod p) ≠ 0 := by
    intro h0
    have hr5 : r = -5 := eq_neg_of_add_eq_zero_right h0
    rw [hr5] at hr2
    have h5z : (5 : ZMod p) = 0 := by linear_combination -hr2
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h5z)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have h5r_sq : (5 + r) ^ 2 = 5 * u := by
    change (5 + r) ^ 2 = 5 * (11 + 2 * r)
    linear_combination hr2
  have hdiv2 : 2 * (p / 2) = p - 1 := by
    have : p % 2 = 1 := by have := fermat_mod_16 m hm; omega
    omega
  have hpow : u ^ (p / 2) = -1 := by
    have h1 : ((5 + r) ^ 2) ^ (p / 2) = 1 := by
      rw [← pow_mul, hdiv2]
      exact ZMod.pow_card_sub_one_eq_one h5r_ne
    rw [h5r_sq, mul_pow, h5] at h1
    linear_combination -h1
  exact forward_helper m n hm hp cSeq u uc hprod (cSeq_formula u uc hprod hsum n) hpow

private lemma quad_charP (q : ℕ) [Fact q.Prime] (D : ZMod q) :
    CharP (QuadraticAlgebra (ZMod q) D 0) q := by
  constructor
  intro n
  constructor
  · intro h
    have hre : ((n : QuadraticAlgebra (ZMod q) D 0)).re = 0 := by rw [h]; rfl
    simpa [ZMod.natCast_eq_zero_iff] using hre
  · intro h
    apply QuadraticAlgebra.ext
    · simpa [ZMod.natCast_eq_zero_iff] using h
    · simp

private lemma quad_frobenius (q : ℕ) [Fact q.Prime] (hqodd : q % 2 = 1) (D a b : ZMod q) :
    (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ q =
      ⟨a, b * D ^ (q / 2)⟩ := by
  haveI : CharP (QuadraticAlgebra (ZMod q) D 0) q := quad_charP q D
  have hsplit : (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) = ⟨a, 0⟩ + ⟨0, b⟩ := by
    apply QuadraticAlgebra.ext <;> simp
  rw [hsplit, add_pow_char]
  have hpow_re : ∀ k : ℕ, (⟨a, 0⟩ : QuadraticAlgebra (ZMod q) D 0) ^ k = ⟨a ^ k, 0⟩ := by
    intro k
    induction k with
    | zero => apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_mul]; simp
      · rw [QuadraticAlgebra.im_mul]; simp
  have hpow_im2 : ∀ k : ℕ, (⟨0, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ (2 * k) =
      ⟨(b ^ 2 * D) ^ k, 0⟩ := by
    intro k
    induction k with
    | zero => apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    | succ k ih =>
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, pow_add, ih, sq, pow_succ]
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_mul]; simp; ring
      · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul]; simp
  have hq_eq : q = 2 * (q / 2) + 1 := by omega
  have hpow_im : (⟨0, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ q =
      ⟨0, b ^ q * D ^ (q / 2)⟩ := by
    have hstep : (⟨0, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ q =
        (⟨0, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ (2 * (q / 2) + 1) :=
      congrArg ((⟨0, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ ·) hq_eq
    rw [hstep, pow_succ, hpow_im2 (q / 2)]
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul]; simp
    · rw [QuadraticAlgebra.im_mul]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      rw [mul_pow, ← pow_mul]
      have hbp : b ^ q = b ^ (2 * (q / 2) + 1) := congrArg (b ^ ·) hq_eq
      rw [hbp, pow_succ]
      ring
  rw [hpow_re q, hpow_im, ZMod.pow_card a, ZMod.pow_card b]
  apply QuadraticAlgebra.ext <;> simp

private lemma backward_helper (m n : ℕ) (hm : 2 ≤ m) (seq : ℕ → ℤ)
    (a b D : ℤ) (hnorm : a ^ 2 - D * b ^ 2 = 1)
    (hseq : ∀ (q : ℕ) [Fact q.Prime],
      (seq n : QuadraticAlgebra (ZMod q) (D : ZMod q) 0) =
        (⟨(a : ZMod q), (b : ZMod q)⟩ : QuadraticAlgebra (ZMod q) (D : ZMod q) 0) ^ (2 * n + 1) +
        (⟨(a : ZMod q), -(b : ZMod q)⟩ : QuadraticAlgebra (ZMod q) (D : ZMod q) 0) ^ (2 * n + 1))
    (hdvd : ((2 ^ 2 ^ m + 1 : ℕ) : ℤ) ∣ vSeq (seq n) (2 ^ m - 2)) :
    Nat.Prime (2 ^ 2 ^ m + 1) := by
  set F := 2 ^ 2 ^ m + 1
  have hF_ge17 : 17 ≤ F := fermat_ge_17 m hm
  have hF_odd : F % 2 = 1 := by have := fermat_mod_16 m hm; omega
  set q := F.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have hq_dvd_F : q ∣ F := Nat.minFac_dvd F
  have hq_le_F : q ≤ F := Nat.le_of_dvd (by omega) hq_dvd_F
  have hq_odd : q % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q := by omega
    have h2F : 2 ∣ F := dvd_trans h2 hq_dvd_F
    omega
  have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
  set R := QuadraticAlgebra (ZMod q) (D : ZMod q) 0
  set u : R := ⟨(a : ZMod q), (b : ZMod q)⟩
  set uc : R := ⟨(a : ZMod q), -(b : ZMod q)⟩
  have hu_prod : u * uc = 1 := by
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      have hcast : ((a ^ 2 - D * b ^ 2 : ℤ) : ZMod q) = (1 : ZMod q) := by
        rw [hnorm]; simp
      push_cast at hcast
      linear_combination hcast
    · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      ring
  set w : R := u ^ (2 * n + 1)
  set wc : R := uc ^ (2 * n + 1)
  have hw_prod : w * wc = 1 := by rw [← mul_pow, hu_prod, one_pow]
  have hwc_prod : wc * w = 1 := by rw [mul_comm, hw_prod]
  have hq_dvd_v : (q : ℤ) ∣ vSeq (seq n) (2 ^ m - 2) :=
    dvd_trans (Int.ofNat_dvd.mpr hq_dvd_F) hdvd
  have hv0 : (vSeq (seq n) (2 ^ m - 2) : R) = 0 := by
    have hz : (vSeq (seq n) (2 ^ m - 2) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd_v
    apply QuadraticAlgebra.ext
    · rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_zero]; exact hz
    · rw [QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_zero]
  have hv_form := vSeq_formula (seq n) w wc hw_prod (hseq q) (2 ^ m - 2)
  rw [hv0] at hv_form
  have h4 : 2 ≤ 2 ^ m := by
    calc 2 ≤ 4 := by norm_num
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hexp1 : 2 ^ (2 ^ m - 2) + 2 ^ (2 ^ m - 2) = 2 ^ (2 ^ m - 1) := by
    rw [← two_mul, mul_comm, ← pow_succ]; congr 1; omega
  have hw_neg1 : w ^ (2 ^ (2 ^ m - 1)) = -1 := by
    have hmul : w ^ (2 ^ (2 ^ m - 2)) * (w ^ (2 ^ (2 ^ m - 2)) + wc ^ (2 ^ (2 ^ m - 2))) = 0 := by
      rw [← hv_form, mul_zero]
    rw [mul_add, ← pow_add, hexp1, ← mul_pow, hw_prod, one_pow] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hw_one : w ^ (2 ^ 2 ^ m) = 1 := by
    have : 2 ^ 2 ^ m = 2 ^ (2 ^ m - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [this, pow_mul, hw_neg1]; norm_num
  have hneg1_ne_1 : (-1 : R) ≠ 1 := by
    intro heq
    have hre : (-1 : R).re = (1 : R).re := congrArg QuadraticAlgebra.re heq
    rw [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at hre
    have h2 : (2 : ZMod q) = 0 := by linear_combination -hre
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  let wu : Rˣ := ⟨w, wc, hw_prod, hwc_prod⟩
  have hwu_pow : ∀ k : ℕ, (wu ^ k : Rˣ).val = w ^ k := by
    intro k; simp [wu]
  have hord : orderOf wu = 2 ^ 2 ^ m := by
    have hd1 : orderOf wu ∣ 2 ^ 2 ^ m := by
      rw [orderOf_dvd_iff_pow_eq_one]
      apply Units.ext; rw [hwu_pow]; exact hw_one
    have hnd : ¬ orderOf wu ∣ 2 ^ (2 ^ m - 1) := by
      intro hd2
      rw [orderOf_dvd_iff_pow_eq_one] at hd2
      have hv1 : (wu ^ (2 ^ (2 ^ m - 1)) : Rˣ).val = 1 := by rw [hd2]; rfl
      rw [hwu_pow, hw_neg1] at hv1
      exact hneg1_ne_1 hv1
    rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd1 with ⟨j, hjle, hjeq⟩
    have hj_gt : 2 ^ m - 1 < j := by
      by_contra hle
      push Not at hle
      exact hnd (by rw [hjeq]; exact Nat.pow_dvd_pow 2 hle)
    have hj_eq : j = 2 ^ m := by omega
    rw [hjeq, hj_eq]
  have hfro := quad_frobenius q hq_odd (D : ZMod q) (a : ZMod q) (b : ZMod q)
  set d : ZMod q := (D : ZMod q) ^ (q / 2)
  have hd_cases : d = 0 ∨ d = 1 ∨ d = -1 := by
    by_cases hD0 : (D : ZMod q) = 0
    · left
      have hq2_pos : 0 < q / 2 := by omega
      simp [d, hD0, zero_pow (by omega : q / 2 ≠ 0)]
    · right
      have hd2 : d ^ 2 = 1 := by
        change ((D : ZMod q) ^ (q / 2)) ^ 2 = 1
        rw [← pow_mul]
        have : q / 2 * 2 = q - 1 := by omega
        rw [this]
        exact ZMod.pow_card_sub_one_eq_one hD0
      have hfac : (d - 1) * (d + 1) = 0 := by linear_combination hd2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact eq_neg_of_add_eq_zero_left h2
  rcases hd_cases with hd0 | hd1 | hdm1
  · exfalso
    have hD0 : (D : ZMod q) = 0 := by
      by_contra hne
      exact pow_ne_zero (q / 2) hne hd0
    have ha2 : (a : ZMod q) ^ 2 = 1 := by
      have hcast : ((a ^ 2 - D * b ^ 2 : ℤ) : ZMod q) = (1 : ZMod q) := by
        rw [hnorm]; simp
      push_cast at hcast
      rw [hD0, zero_mul, sub_zero] at hcast
      exact hcast
    have huq : u ^ q = ⟨(a : ZMod q), 0⟩ := by
      change (⟨(a : ZMod q), (b : ZMod q)⟩ : R) ^ q = _
      rw [hfro, hd0, mul_zero]
    have hu2q : u ^ (2 * q) = 1 := by
      rw [mul_comm, pow_mul, huq, sq]
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
        simp [← sq, ha2]
      · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
        simp
    have hw2q : wu ^ (2 * q) = 1 := by
      apply Units.ext
      rw [hwu_pow]
      change (u ^ (2 * n + 1)) ^ (2 * q) = 1
      calc (u ^ (2 * n + 1)) ^ (2 * q)
          = (u ^ (2 * q)) ^ (2 * n + 1) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 1 := by rw [hu2q, one_pow]
    have hdvd2q : 2 ^ 2 ^ m ∣ 2 * q := by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one hw2q
    have h4dvd : 4 ∣ 2 ^ 2 ^ m := by
      have : 2 ^ 2 ∣ 2 ^ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have h42q : 4 ∣ 2 * q := dvd_trans h4dvd hdvd2q
    omega
  · have huq : u ^ q = u := by
      change (⟨(a : ZMod q), (b : ZMod q)⟩ : R) ^ q = _
      rw [hfro, hd1, mul_one]
    have hwq : wu ^ (q - 1) = 1 := by
      have h1 : wu ^ q = wu := by
        apply Units.ext; rw [hwu_pow]
        change (u ^ (2 * n + 1)) ^ q = u ^ (2 * n + 1)
        calc (u ^ (2 * n + 1)) ^ q
            = (u ^ q) ^ (2 * n + 1) := by rw [← pow_mul, mul_comm, pow_mul]
          _ = u ^ (2 * n + 1) := by rw [huq]
      have h2 : wu ^ (q - 1) * wu = 1 * wu := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), h1, one_mul]
      exact mul_right_cancel h2
    have hdvd_qm1 : 2 ^ 2 ^ m ∣ q - 1 := by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one hwq
    have hle : 2 ^ 2 ^ m ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd_qm1
    have hFq : F = q := by omega
    rw [hFq]
    exact hq_prime
  · exfalso
    have huq : u ^ q = uc := by
      change (⟨(a : ZMod q), (b : ZMod q)⟩ : R) ^ q = _
      rw [hfro, hdm1, mul_neg_one]
    have hwqp1 : wu ^ (q + 1) = 1 := by
      apply Units.ext; rw [hwu_pow, pow_succ]
      change (u ^ (2 * n + 1)) ^ q * u ^ (2 * n + 1) = 1
      calc (u ^ (2 * n + 1)) ^ q * u ^ (2 * n + 1)
          = (u ^ q) ^ (2 * n + 1) * u ^ (2 * n + 1) := by
              rw [← pow_mul, mul_comm (2 * n + 1), pow_mul]
        _ = wc * w := by rw [huq]
        _ = 1 := hwc_prod
    have hdvd_qp1 : 2 ^ 2 ^ m ∣ q + 1 := by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one hwqp1
    rcases hdvd_qp1 with ⟨c, hc⟩
    have hc_pos : 1 ≤ c := by
      by_contra h0; push Not at h0
      have hc0 : c = 0 := by omega
      rw [hc0, mul_zero] at hc; omega
    by_cases hc1 : c = 1
    · rw [hc1, mul_one] at hc
      have hq_eq : q = 2 ^ 2 ^ m - 1 := by omega
      have h2_eq : F - q = 2 := by omega
      have hd2 : q ∣ 2 := by
        rw [← h2_eq]
        exact Nat.dvd_sub hq_dvd_F (dvd_refl q)
      have := Nat.le_of_dvd (by norm_num) hd2
      omega
    · have hc2 : 2 ≤ c := by omega
      have hbig : 2 * 2 ^ 2 ^ m ≤ q + 1 := by
        rw [hc, mul_comm (2 ^ 2 ^ m)]; exact Nat.mul_le_mul_right _ hc2
      omega

theorem main_proof : type_of% @OMA.S_oeis_a304177.main := by
  intro n
  constructor
  · intro m hm
    constructor
    · intro hp
      exact forward_bSeq m n hm hp
    · intro hdvd
      refine backward_helper m n hm bSeq 4 1 15 (by norm_num) ?_ hdvd
      intro q _
      refine bSeq_formula _ _ ?_ ?_ n
      · apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; push_cast; ring
        · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; push_cast; ring
      · apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_ofNat]; push_cast; norm_num
        · rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_ofNat]; push_cast; ring
  · intro m hm
    constructor
    · intro hp
      exact forward_cSeq m n hm hp
    · intro hdvd
      refine backward_helper m n hm cSeq 11 2 30 (by norm_num) ?_ hdvd
      intro q _
      refine cSeq_formula _ _ ?_ ?_ n
      · apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]; push_cast; ring
        · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]; push_cast; ring
      · apply QuadraticAlgebra.ext
        · rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_ofNat]; push_cast; norm_num
        · rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_ofNat]; push_cast; ring

end OMA.A304177Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a304177.main :=
  OMA.A304177Proof.main_proof
