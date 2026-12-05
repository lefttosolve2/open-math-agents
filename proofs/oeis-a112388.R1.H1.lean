import OMAReductions.R_oeis_a112388_R1
import Mathlib

namespace OeisA112388R1H1

private def M : ℕ := 10 ^ 200

private def pow2Mod : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let half := pow2Mod ((n + 1) / 2)
    let sq := (half * half) % M
    if (n + 1) % 2 == 0 then sq else (2 * sq) % M
termination_by n => n

private lemma pow2Mod_spec (n : ℕ) : pow2Mod n = 2 ^ n % M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [pow2Mod, M]
    | n + 1 =>
      unfold pow2Mod
      have hsub := ih ((n + 1) / 2) (by omega)
      rw [hsub]
      dsimp only
      have hsq : (2 ^ ((n + 1) / 2) % M * (2 ^ ((n + 1) / 2) % M)) % M = 2 ^ (2 * ((n + 1) / 2)) % M := by
        rw [← Nat.mul_mod, ← pow_add, show (n + 1) / 2 + (n + 1) / 2 = 2 * ((n + 1) / 2) by omega]
      split_ifs with hev
      · simp only [beq_iff_eq] at hev
        rw [hsq, show 2 * ((n + 1) / 2) = n + 1 by omega]
      · simp only [beq_iff_eq] at hev
        rw [hsq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
            ← pow_succ', show 2 * ((n + 1) / 2) + 1 = n + 1 by omega]

private def scanMask : ℕ → ℕ → ℕ → ℕ
  | 0, _, mask => mask
  | fuel + 1, a, mask =>
    if mask == 1023 || a == 0 then mask
    else scanMask fuel (a / 10) (mask ||| (1 <<< (a % 10)))

private lemma scanMask_spec : ∀ fuel a mask,
    ∀ d < 10, Nat.testBit (scanMask fuel a mask) d = true →
      Nat.testBit mask d = true ∨ d ∈ Nat.digits 10 a
  | 0, _, _, _, _, h => Or.inl h
  | fuel + 1, a, mask, d, hd, h => by
    unfold scanMask at h
    split_ifs at h with hstop
    · exact Or.inl h
    · have ha0 : a ≠ 0 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hstop
        push Not at hstop; exact hstop.2
      have ih := scanMask_spec fuel (a / 10) (mask ||| (1 <<< (a % 10))) d hd h
      rcases ih with hm | hdig
      · rw [Nat.testBit_lor, Bool.or_eq_true] at hm
        rcases hm with hm1 | hm2
        · exact Or.inl hm1
        · right
          have hdeq : d = a % 10 := by
            rw [Nat.testBit_shiftLeft] at hm2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm2
            have h1 : (1 : ℕ).testBit (d - a % 10) = true := hm2.2
            have h0 : d - a % 10 = 0 := by
              cases hsub : d - a % 10 with
              | zero => rfl
              | succ k => rw [hsub] at h1; simp [Nat.testBit_succ] at h1
            omega
          rw [Nat.digits_def' (by omega) (by omega), hdeq]
          exact List.mem_cons_self
      · right
        rw [Nat.digits_def' (by omega) (by omega)]
        exact List.mem_cons_of_mem _ hdig

private def checkSmall : ℕ → ℕ → Bool
  | _, 0 => true
  | a, len + 1 => (scanMask 210 a 0 == 1023) && checkSmall (2 * a) len

private lemma checkSmall_spec : ∀ len n a, a = 2 ^ n → checkSmall a len = true →
    ∀ m, n ≤ m → m < n + len → scanMask 210 (2 ^ m) 0 = 1023
  | 0, _, _, _, _, _, h1, h2 => by omega
  | len + 1, n, a, ha, h, m, h1, h2 => by
    simp only [checkSmall, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hm : m = n
    · subst hm; rw [← ha]; exact h.1
    · have hnext : 2 * a = 2 ^ (n + 1) := by rw [ha, pow_succ']
      exact checkSmall_spec len (n + 1) (2 * a) hnext h.2 m (by omega) (by omega)

private lemma small_ok : checkSmall (2 ^ 169) 496 = true := by decide +kernel

private lemma contains_of_scan (a : ℕ) (h : scanMask 210 a 0 = 1023) :
    OMA.S_oeis_a112388.ContainsEveryDigit a := by
  intro d hd
  have hbit : Nat.testBit (scanMask 210 a 0) d = true := by
    rw [h]; interval_cases d <;> decide
  rcases scanMask_spec 210 a 0 d hd hbit with h0 | hmem
  · simp at h0
  · exact hmem

private def scanFixed : ℕ → ℕ → ℕ → ℕ
  | 0, _, mask => mask
  | fuel + 1, a, mask =>
    if mask == 1023 then mask
    else scanFixed fuel (a / 10) (mask ||| (1 <<< (a % 10)))

private lemma scanFixed_spec : ∀ fuel m mask, 10 ^ fuel ≤ m →
    ∀ d < 10, Nat.testBit (scanFixed fuel (m % 10 ^ fuel) mask) d = true →
      Nat.testBit mask d = true ∨ d ∈ Nat.digits 10 m
  | 0, _, _, _, _, _, h => Or.inl h
  | fuel + 1, m, mask, hge, d, hd, h => by
    unfold scanFixed at h
    split_ifs at h with hstop
    · exact Or.inl h
    · have hpow : 10 ^ (fuel + 1) = 10 ^ fuel * 10 := by rw [pow_succ]
      have hdiv_mod : (m % 10 ^ (fuel + 1)) / 10 = (m / 10) % 10 ^ fuel := by
        rw [hpow, Nat.mod_mul_left_div_self]
      have hmod10 : (m % 10 ^ (fuel + 1)) % 10 = m % 10 := by
        rw [hpow]
        exact Nat.mod_mod_of_dvd m (dvd_mul_left 10 (10 ^ fuel))
      have hm_div_ge : 10 ^ fuel ≤ m / 10 := by
        rw [hpow] at hge
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hm_pos : 0 < m := by
        have : 1 ≤ 10 ^ (fuel + 1) := Nat.one_le_pow _ 10 (by omega)
        omega
      rw [hdiv_mod, hmod10] at h
      have ih := scanFixed_spec fuel (m / 10) (mask ||| (1 <<< (m % 10))) hm_div_ge d hd h
      rcases ih with hm | hdig
      · rw [Nat.testBit_lor, Bool.or_eq_true] at hm
        rcases hm with hm1 | hm2
        · exact Or.inl hm1
        · right
          have hdeq : d = m % 10 := by
            rw [Nat.testBit_shiftLeft] at hm2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hm2
            have h1 : (1 : ℕ).testBit (d - m % 10) = true := hm2.2
            have h0 : d - m % 10 = 0 := by
              cases hsub : d - m % 10 with
              | zero => rfl
              | succ k => rw [hsub] at h1; simp [Nat.testBit_succ] at h1
            omega
          rw [Nat.digits_def' (by omega) hm_pos, hdeq]
          exact List.mem_cons_self
      · right
        rw [Nat.digits_def' (by omega) hm_pos]
        exact List.mem_cons_of_mem _ hdig

private def checkBig : ℕ → ℕ → Bool
  | _, 0 => true
  | r, len + 1 => (scanFixed 200 r 0 == 1023) && checkBig ((2 * r) % M) len

private lemma checkBig_spec : ∀ len n r, r = 2 ^ n % M → checkBig r len = true →
    ∀ m, n ≤ m → m < n + len → scanFixed 200 (2 ^ m % M) 0 = 1023
  | 0, _, _, _, _, _, h1, h2 => by omega
  | len + 1, n, r, hr, h, m, h1, h2 => by
    simp only [checkBig, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hm : m = n
    · subst hm; rw [← hr]; exact h.1
    · have hnext : (2 * r) % M = 2 ^ (n + 1) % M := by
        rw [hr, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
      exact checkBig_spec len (n + 1) ((2 * r) % M) hnext h.2 m (by omega) (by omega)

private lemma ten200_le_two665 : 10 ^ 200 ≤ 2 ^ 665 := by
  have h1 : 10 ^ 40 ≤ 2 ^ 133 := by decide
  calc 10 ^ 200 = (10 ^ 40) ^ 5 := by rw [← pow_mul]
    _ ≤ (2 ^ 133) ^ 5 := Nat.pow_le_pow_left h1 5
    _ = 2 ^ 665 := by rw [← pow_mul]

private lemma contains_of_fixed (n : ℕ) (hn : 665 ≤ n) (h : scanFixed 200 (2 ^ n % M) 0 = 1023) :
    OMA.S_oeis_a112388.ContainsEveryDigit (2 ^ n) := by
  have hge : 10 ^ 200 ≤ 2 ^ n := le_trans ten200_le_two665 (Nat.pow_le_pow_right (by omega) hn)
  intro d hd
  have hbit : Nat.testBit (scanFixed 200 (2 ^ n % 10 ^ 200) 0) d = true := by
    change Nat.testBit (scanFixed 200 (2 ^ n % M) 0) d = true
    rw [h]; interval_cases d <;> decide
  rcases scanFixed_spec 200 (2 ^ n) 0 hge d hd hbit with h0 | hmem
  · simp at h0
  · exact hmem

private lemma b0 : checkBig (pow2Mod 665) 960 = true := by decide +kernel
private lemma b1 : checkBig (pow2Mod 1625) 960 = true := by decide +kernel
private lemma b2 : checkBig (pow2Mod 2585) 960 = true := by decide +kernel
private lemma b3 : checkBig (pow2Mod 3545) 960 = true := by decide +kernel
private lemma b4 : checkBig (pow2Mod 4505) 960 = true := by decide +kernel
private lemma b5 : checkBig (pow2Mod 5465) 960 = true := by decide +kernel
private lemma b6 : checkBig (pow2Mod 6425) 960 = true := by decide +kernel
private lemma b7 : checkBig (pow2Mod 7385) 960 = true := by decide +kernel
private lemma b8 : checkBig (pow2Mod 8345) 960 = true := by decide +kernel
private lemma b9 : checkBig (pow2Mod 9305) 864 = true := by decide +kernel

end OeisA112388R1H1

open OeisA112388R1H1 in
theorem OMA.solution : OMA.R_oeis_a112388_R1.H1 := by
  intro n h1 h2
  by_cases hsm : n < 665
  · exact contains_of_scan (2 ^ n) (checkSmall_spec 496 169 (2 ^ 169) rfl small_ok n (by omega) hsm)
  ·
    by_cases h0 : n < 1625
    · have hsc := checkBig_spec 960 665 _ (pow2Mod_spec 665) b0 n (by omega) h0
      exact contains_of_fixed n (by omega) hsc
    · by_cases h1 : n < 2585
      · have hsc := checkBig_spec 960 1625 _ (pow2Mod_spec 1625) b1 n (by omega) h1
        exact contains_of_fixed n (by omega) hsc
      · by_cases h2 : n < 3545
        · have hsc := checkBig_spec 960 2585 _ (pow2Mod_spec 2585) b2 n (by omega) h2
          exact contains_of_fixed n (by omega) hsc
        · by_cases h3 : n < 4505
          · have hsc := checkBig_spec 960 3545 _ (pow2Mod_spec 3545) b3 n (by omega) h3
            exact contains_of_fixed n (by omega) hsc
          · by_cases h4 : n < 5465
            · have hsc := checkBig_spec 960 4505 _ (pow2Mod_spec 4505) b4 n (by omega) h4
              exact contains_of_fixed n (by omega) hsc
            · by_cases h5 : n < 6425
              · have hsc := checkBig_spec 960 5465 _ (pow2Mod_spec 5465) b5 n (by omega) h5
                exact contains_of_fixed n (by omega) hsc
              · by_cases h6 : n < 7385
                · have hsc := checkBig_spec 960 6425 _ (pow2Mod_spec 6425) b6 n (by omega) h6
                  exact contains_of_fixed n (by omega) hsc
                · by_cases h7 : n < 8345
                  · have hsc := checkBig_spec 960 7385 _ (pow2Mod_spec 7385) b7 n (by omega) h7
                    exact contains_of_fixed n (by omega) hsc
                  · by_cases h8 : n < 9305
                    · have hsc := checkBig_spec 960 8345 _ (pow2Mod_spec 8345) b8 n (by omega) h8
                      exact contains_of_fixed n (by omega) hsc
                    · have hsc := checkBig_spec 864 9305 _ (pow2Mod_spec 9305) b9 n (by omega) (by omega)
                      exact contains_of_fixed n (by omega) hsc
