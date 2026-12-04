import OMAReductions.R_oeis_a287217_R1

-- Proof of oeis-a287217.R1.H1
-- Credit: @walterreade

namespace OMA.P_oeis_a287217_R1_H1

open OMA.S_oeis_a287217

private def modPow2 : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | fuel + 1, e, m =>
    if e = 0 then 1 % m
    else
      let h := modPow2 fuel (e / 2) m
      let sq := h * h % m
      if e % 2 = 0 then sq else (sq + sq) % m

private lemma modPow2_eq (fuel e m : ℕ) (hfuel : e < 2 ^ fuel) :
    modPow2 fuel e m = 2 ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using hfuel
    subst he; simp [modPow2]
  | succ fuel ih =>
    unfold modPow2
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg he]
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ'] at hfuel; omega
      rw [ih (e / 2) hhalf]
      have hsq : (2 ^ (e / 2) % m) * (2 ^ (e / 2) % m) % m = 2 ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      dsimp only
      rw [hsq]
      by_cases hev : e % 2 = 0
      · rw [if_pos hev, show 2 * (e / 2) = e by omega]
      · rw [if_neg hev, ← two_mul, mul_comm 2, Nat.mod_mul_mod, ← pow_succ,
          show 2 * (e / 2) + 1 = e by omega]

private def checkOne (n : ℕ) : Bool :=
  n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 ||
  n % 11 == 0 || n % 13 == 0 || n == 1093 || n == 3511 ||
  modPow2 17 (n - 1) (n * n) != 1

private def checkBlock (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkOne (start + k) && checkBlock start k

private lemma checkBlock_sound (start len : ℕ) (h : checkBlock start len = true) :
    ∀ k < len, checkOne (start + k) = true := by
  induction len with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

private def checkBlocks (start : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => checkBlock (start + b * 100) 100 && checkBlocks start b

private lemma checkBlocks_sound (start cnt : ℕ) (h : checkBlocks start cnt = true) :
    ∀ n, start ≤ n → n < start + cnt * 100 → checkOne n = true := by
  induction cnt with
  | zero => intro n h1 h2; omega
  | succ b ih =>
    simp only [checkBlocks, Bool.and_eq_true] at h
    intro n hlo hhi
    by_cases hlt : n < start + b * 100
    · exact ih h.2 n hlo hlt
    · have h1 := checkBlock_sound (start + b * 100) 100 h.1 (n - (start + b * 100)) (by omega)
      rwa [Nat.add_sub_of_le (by omega)] at h1

private lemma chunk_0 : checkBlocks 0 100 = true := by decide +kernel
private lemma chunk_1 : checkBlocks 10000 100 = true := by decide +kernel
private lemma chunk_2 : checkBlocks 20000 100 = true := by decide +kernel
private lemma chunk_3 : checkBlocks 30000 100 = true := by decide +kernel
private lemma chunk_4 : checkBlocks 40000 100 = true := by decide +kernel
private lemma chunk_5 : checkBlocks 50000 100 = true := by decide +kernel
private lemma chunk_6 : checkBlocks 60000 100 = true := by decide +kernel
private lemma chunk_7 : checkBlocks 70000 100 = true := by decide +kernel
private lemma chunk_8 : checkBlocks 80000 100 = true := by decide +kernel
private lemma chunk_9 : checkBlocks 90000 100 = true := by decide +kernel

private lemma all_checkOne {p : ℕ} (hp : p < 100000) : checkOne p = true := by
  by_cases h1 : p < 10000
  · exact checkBlocks_sound 0 100 chunk_0 p (by omega) (by omega)
  by_cases h2 : p < 20000
  · exact checkBlocks_sound 10000 100 chunk_1 p (by omega) (by omega)
  by_cases h3 : p < 30000
  · exact checkBlocks_sound 20000 100 chunk_2 p (by omega) (by omega)
  by_cases h4 : p < 40000
  · exact checkBlocks_sound 30000 100 chunk_3 p (by omega) (by omega)
  by_cases h5 : p < 50000
  · exact checkBlocks_sound 40000 100 chunk_4 p (by omega) (by omega)
  by_cases h6 : p < 60000
  · exact checkBlocks_sound 50000 100 chunk_5 p (by omega) (by omega)
  by_cases h7 : p < 70000
  · exact checkBlocks_sound 60000 100 chunk_6 p (by omega) (by omega)
  by_cases h8 : p < 80000
  · exact checkBlocks_sound 70000 100 chunk_7 p (by omega) (by omega)
  by_cases h9 : p < 90000
  · exact checkBlocks_sound 80000 100 chunk_8 p (by omega) (by omega)
  exact checkBlocks_sound 90000 100 chunk_9 p (by omega) (by omega)

private lemma not_wief_le_13 {p : ℕ} (hp : p ≤ 13) : ¬ Wief p := by
  unfold Wief
  interval_cases p <;> decide

end OMA.P_oeis_a287217_R1_H1

theorem OMA.solution : OMA.R_oeis_a287217_R1.H1 := by
  intro p hle hw
  by_cases h13 : p ≤ 13
  · exact absurd hw (OMA.P_oeis_a287217_R1_H1.not_wief_le_13 h13)
  have hp_ne_100000 : p ≠ 100000 := by
    rintro rfl
    exact absurd hw.1 (by norm_num)
  have hlt : p < 100000 := by omega
  have hchk := OMA.P_oeis_a287217_R1_H1.all_checkOne hlt
  unfold OMA.P_oeis_a287217_R1_H1.checkOne at hchk
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hchk
  have hndvd : ∀ q : ℕ, q.Prime → q ≤ 13 → p % q ≠ 0 := by
    intro q hq hq13 hmod
    have hd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hw.1).mp hd
    omega
  have h2 := hndvd 2 (by norm_num) (by omega)
  have h3 := hndvd 3 (by norm_num) (by omega)
  have h5 := hndvd 5 (by norm_num) (by omega)
  have h7 := hndvd 7 (by norm_num) (by omega)
  have h11 := hndvd 11 (by norm_num) (by omega)
  have h13' := hndvd 13 (by norm_num) (by omega)
  have hmod1 : OMA.P_oeis_a287217_R1_H1.modPow2 17 (p - 1) (p * p) = 1 := by
    rw [OMA.P_oeis_a287217_R1_H1.modPow2_eq 17 (p - 1) (p * p) (by omega)]
    have hdvd : p * p ∣ 2 ^ (p - 1) - 1 := by simpa [sq] using hw.2
    obtain ⟨k, hk⟩ := hdvd
    have hpow : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
    have hpp : 1 < p * p := by nlinarith
    have heq : 2 ^ (p - 1) = p * p * k + 1 := by omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hpp]
  rcases hchk with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · exact absurd h h2
  · exact absurd h h3
  · exact absurd h h5
  · exact absurd h h7
  · exact absurd h h11
  · exact absurd h h13'
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd hmod1 h
