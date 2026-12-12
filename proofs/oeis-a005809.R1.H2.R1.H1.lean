import OMAReductions.R_oeis_a005809_R1_H2_R1
import Mathlib

-- Step oeis-a005809.R1.H2.R1.H1
-- Credit: @fourthleaf987

/-!
Elementary proof of `oeis-a005809.R1.H2.R1.H1`:
for even `n ≥ 102`, if `3 ∣ n` or `n = 2^e`, then `¬ (Nat.choose (3 * n) n ≡ 3 [MOD n ^ 3])`.

- **Case `3 ∣ n`**: Since `3 * C(3n - 1, n - 1) = C(3n, n)` and `9 ∣ n^3`, congruence mod `n^3`
  would force `C(3n - 1, n - 1) ≡ 1 (mod 3)`. By Lucas's theorem modulo `3`,
  `C(3q + 1, q) % 3 ≠ 2` for all `q`, and hence `C(3m - 1, m - 1) % 3 ≠ 1` for every positive
  even `m`.
- **Case `n = 2^e`**: Splitting even and odd factors in `(2k)!` gives
  `C(6m, 2m) * ∏_{j<m} (2j + 1) = C(3m, m) * ∏_{j<m} (4m + 2j + 1)`.
  When `2 ∣ m`, `4m + 2j + 1 ≡ 2j + 1 (mod 8)` and the odd product is coprime to `8`, so
  `C(6m, 2m) ≡ C(3m, m) (mod 8)`. By induction, `C(3 * 2^e, 2^e) ≡ C(6, 2) ≡ 7 (mod 8)` for
  all `e ≥ 1`, contradicting `C(3n, n) ≡ 3 (mod 8)` since `8 ∣ n^3`.
-/

namespace OMA.OeisA005809R1H2R1H1

open Finset
open scoped Nat BigOperators

private lemma three_mul_choose_pred {n : ℕ} (hn : 0 < n) :
    3 * Nat.choose (3 * n - 1) (n - 1) = Nat.choose (3 * n) n := by
  have hc1 : Nat.choose (3 * n) n * n ! * (2 * n)! = (3 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
    have hsub : 3 * n - n = 2 * n := by omega
    rwa [hsub] at h
  have hc2 : Nat.choose (3 * n - 1) (n - 1) * (n - 1)! * (2 * n)! = (3 * n - 1)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 3 * n - 1 by omega)
    have hsub : 3 * n - 1 - (n - 1) = 2 * n := by omega
    rwa [hsub] at h
  have hfn : n ! = n * (n - 1)! := (Nat.mul_factorial_pred (Nat.ne_of_gt hn)).symm
  have hf3n : (3 * n)! = (3 * n) * (3 * n - 1)! :=
    (Nat.mul_factorial_pred (show 3 * n ≠ 0 by omega)).symm
  have hpos : 0 < n ! * (2 * n)! := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hmul : (3 * Nat.choose (3 * n - 1) (n - 1)) * (n ! * (2 * n)!) =
      Nat.choose (3 * n) n * (n ! * (2 * n)!) := by
    calc
      (3 * Nat.choose (3 * n - 1) (n - 1)) * (n ! * (2 * n)!)
        = (3 * n) * (Nat.choose (3 * n - 1) (n - 1) * (n - 1)! * (2 * n)!) := by
          rw [hfn]; ring
      _ = (3 * n) * (3 * n - 1)! := by rw [hc2]
      _ = (3 * n)! := hf3n.symm
      _ = Nat.choose (3 * n) n * (n ! * (2 * n)!) := by rw [← hc1]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private lemma choose_three_mul_mod_three_zero {r : ℕ} (hr : 0 < r) :
    Nat.choose (3 * r) r % 3 = 0 := by
  rw [← three_mul_choose_pred hr]
  omega

private lemma choose_three_mul_add_one_mod_three_ne_two :
    ∀ q : ℕ, Nat.choose (3 * q + 1) q % 3 ≠ 2 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := 3 * q + 1) (k := q)
    have hmod_n : (3 * q + 1) % 3 = 1 := by omega
    have hdiv_n : (3 * q + 1) / 3 = q := by omega
    rw [hmod_n, hdiv_n] at hlucas
    have hmod_eq : Nat.choose (3 * q + 1) q % 3 =
        (Nat.choose 1 (q % 3) * Nat.choose q (q / 3)) % 3 := hlucas
    have hr : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hr with h0 | h1 | h2
    · by_cases hq0 : q = 0
      · subst hq0; decide
      · set r := q / 3
        have hr_pos : 0 < r := by omega
        have hqeq : q = 3 * r := by omega
        rw [h0, Nat.choose_zero_right, one_mul] at hmod_eq
        rw [hmod_eq, hqeq, choose_three_mul_mod_three_zero hr_pos]
        decide
    · set r := q / 3
      have hqeq : q = 3 * r + 1 := by omega
      have hlt : r < q := by omega
      rw [h1, Nat.choose_self, one_mul] at hmod_eq
      rw [hmod_eq, hqeq]
      exact ih r hlt
    · rw [h2] at hmod_eq
      have hc : Nat.choose 1 2 = 0 := by decide
      rw [hc, zero_mul] at hmod_eq
      omega

private lemma choose_three_mul_pred_mod_three_ne_one :
    ∀ m : ℕ, 0 < m → m % 2 = 0 → Nat.choose (3 * m - 1) (m - 1) % 3 ≠ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm heven
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := 3 * m - 1) (k := m - 1)
    have hmod_n : (3 * m - 1) % 3 = 2 := by omega
    have hdiv_n : (3 * m - 1) / 3 = m - 1 := by omega
    rw [hmod_n, hdiv_n] at hlucas
    have hmod_eq : Nat.choose (3 * m - 1) (m - 1) % 3 =
        (Nat.choose 2 ((m - 1) % 3) * Nat.choose (m - 1) ((m - 1) / 3)) % 3 := hlucas
    have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hr with h0 | h1 | h2
    · set k := m / 3
      have hk_pos : 0 < k := by omega
      have hk_lt : k < m := by omega
      have hk_even : k % 2 = 0 := by omega
      have hkm : (m - 1) % 3 = 2 := by omega
      have hkd : (m - 1) / 3 = k - 1 := by omega
      have hm1 : m - 1 = 3 * k - 1 := by omega
      rw [hkm, hkd, Nat.choose_self, one_mul] at hmod_eq
      rw [hmod_eq, hm1]
      exact ih k hk_lt hk_pos hk_even
    · set q := m / 3
      have hq_pos : 0 < q := by omega
      have hqm : (m - 1) % 3 = 0 := by omega
      have hqd : (m - 1) / 3 = q := by omega
      have hm1 : m - 1 = 3 * q := by omega
      rw [hqm, hqd, Nat.choose_zero_right, one_mul] at hmod_eq
      rw [hmod_eq, hm1, choose_three_mul_mod_three_zero hq_pos]
      decide
    · set q := m / 3
      have hqm : (m - 1) % 3 = 1 := by omega
      have hqd : (m - 1) / 3 = q := by omega
      have hm1 : m - 1 = 3 * q + 1 := by omega
      have hc21 : Nat.choose 2 1 = 2 := by decide
      rw [hqm, hqd, hc21] at hmod_eq
      have hne2 := choose_three_mul_add_one_mod_three_ne_two q
      rw [hmod_eq, hm1]
      omega

private lemma factorial_two_mul (k : ℕ) :
    (2 * k)! = 2 ^ k * k ! * ∏ j ∈ range k, (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ, ih, prod_range_succ, pow_succ, Nat.factorial_succ]
    ring

private lemma choose_six_mul_identity (m : ℕ) :
    Nat.choose (6 * m) (2 * m) * (∏ j ∈ range m, (2 * j + 1)) =
      Nat.choose (3 * m) m * (∏ j ∈ range m, (4 * m + 2 * j + 1)) := by
  have hprod_split :
      (∏ j ∈ range (3 * m), (2 * j + 1)) =
        (∏ j ∈ range (2 * m), (2 * j + 1)) * (∏ j ∈ range m, (4 * m + 2 * j + 1)) := by
    have h3 : 3 * m = 2 * m + m := by omega
    rw [h3, prod_range_add]
    congr 1
    apply prod_congr rfl
    intro j _
    ring
  have hc1 : Nat.choose (6 * m) (2 * m) * (2 * m)! * (4 * m)! = (6 * m)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 6 * m by omega)
    have hsub : 6 * m - 2 * m = 4 * m := by omega
    rwa [hsub] at h
  have hc2 : Nat.choose (3 * m) m * m ! * (2 * m)! = (3 * m)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    have hsub : 3 * m - m = 2 * m := by omega
    rwa [hsub] at h
  have hf6 : (6 * m)! = 2 ^ (3 * m) * (3 * m)! * ∏ j ∈ range (3 * m), (2 * j + 1) := by
    simpa [show 2 * (3 * m) = 6 * m by omega] using factorial_two_mul (3 * m)
  have hf4 : (4 * m)! = 2 ^ (2 * m) * (2 * m)! * ∏ j ∈ range (2 * m), (2 * j + 1) := by
    simpa [show 2 * (2 * m) = 4 * m by omega] using factorial_two_mul (2 * m)
  have hf2 : (2 * m)! = 2 ^ m * m ! * ∏ j ∈ range m, (2 * j + 1) := factorial_two_mul m
  let K : ℕ := 2 ^ (3 * m) * m ! * (2 * m)! * ∏ j ∈ range (2 * m), (2 * j + 1)
  have hKpos : 0 < K := by
    dsimp [K]
    apply Nat.mul_pos
    · apply Nat.mul_pos
      · apply Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos _)
      · exact Nat.factorial_pos _
    · exact Finset.prod_pos fun j _ => by omega
  have hpow : 2 ^ m * 2 ^ (2 * m) = 2 ^ (3 * m) := by
    rw [← pow_add]
    congr 1
    omega
  have hmul :
      (Nat.choose (6 * m) (2 * m) * (∏ j ∈ range m, (2 * j + 1))) * K =
        (Nat.choose (3 * m) m * (∏ j ∈ range m, (4 * m + 2 * j + 1))) * K := by
    calc
      (Nat.choose (6 * m) (2 * m) * (∏ j ∈ range m, (2 * j + 1))) * K
        = Nat.choose (6 * m) (2 * m) *
            (2 ^ m * m ! * ∏ j ∈ range m, (2 * j + 1)) *
            (2 ^ (2 * m) * (2 * m)! * ∏ j ∈ range (2 * m), (2 * j + 1)) := by
          dsimp [K]
          rw [← hpow]
          ring
      _ = Nat.choose (6 * m) (2 * m) * (2 * m)! * (4 * m)! := by rw [← hf2, ← hf4]
      _ = (6 * m)! := hc1
      _ = 2 ^ (3 * m) * (3 * m)! *
            ((∏ j ∈ range (2 * m), (2 * j + 1)) * (∏ j ∈ range m, (4 * m + 2 * j + 1))) := by
          rw [hf6, hprod_split]
      _ = 2 ^ (3 * m) * (Nat.choose (3 * m) m * m ! * (2 * m)!) *
            ((∏ j ∈ range (2 * m), (2 * j + 1)) * (∏ j ∈ range m, (4 * m + 2 * j + 1))) := by
          rw [← hc2]
      _ = (Nat.choose (3 * m) m * (∏ j ∈ range m, (4 * m + 2 * j + 1))) * K := by
          dsimp [K]
          ring
  exact Nat.eq_of_mul_eq_mul_right hKpos hmul

private lemma prod_odd_coprime_eight (m : ℕ) :
    Nat.Coprime (∏ j ∈ range m, (2 * j + 1)) 8 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ]
    refine Nat.Coprime.mul_left ih ?_
    have h2 : Nat.Coprime (2 * m + 1) 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    simpa [show (8 : ℕ) = 2 ^ 3 by decide] using h2.pow_right 3

private lemma choose_six_mul_modEq_eight {m : ℕ} (hm : 2 ∣ m) :
    Nat.choose (6 * m) (2 * m) ≡ Nat.choose (3 * m) m [MOD 8] := by
  have hid := choose_six_mul_identity m
  have hprod :
      (∏ j ∈ range m, (4 * m + 2 * j + 1)) ≡ (∏ j ∈ range m, (2 * j + 1)) [MOD 8] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    obtain ⟨t, rfl⟩ := hm
    push_cast
    have h8 : (4 : ZMod 8) * (2 * (t : ZMod 8)) = 0 := by
      have h42 : (4 : ZMod 8) * 2 = 0 := by decide
      calc
        (4 : ZMod 8) * (2 * (t : ZMod 8)) = ((4 : ZMod 8) * 2) * (t : ZMod 8) := by ring
        _ = 0 := by rw [h42, zero_mul]
    rw [h8, zero_add]
  have hstep :
      Nat.choose (6 * m) (2 * m) * (∏ j ∈ range m, (2 * j + 1)) ≡
        Nat.choose (3 * m) m * (∏ j ∈ range m, (2 * j + 1)) [MOD 8] := by
    rw [hid]
    exact hprod.mul_left _
  exact Nat.ModEq.cancel_right_of_coprime (prod_odd_coprime_eight m).symm hstep

private lemma choose_pow_two_mod_eight :
    ∀ e : ℕ, 1 ≤ e → Nat.choose (3 * 2 ^ e) (2 ^ e) ≡ 7 [MOD 8] := by
  intro e he
  induction e with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have hk : 1 ≤ k' + 1 := by omega
      have h2dvd : 2 ∣ 2 ^ (k' + 1) := dvd_pow_self 2 (by omega)
      have hpow : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by ring
      have h3 : 3 * 2 ^ (k' + 2) = 6 * 2 ^ (k' + 1) := by omega
      rw [h3, hpow]
      exact (choose_six_mul_modEq_eight h2dvd).trans (ih hk)

theorem solution : OMA.R_oeis_a005809_R1_H2_R1.H1 := by
  intro n hn heven hcase hmod
  rcases hcase with h3 | ⟨e, rfl⟩
  · have h9dvd : 9 ∣ n ^ 3 := by
      obtain ⟨k, rfl⟩ := h3
      exact ⟨3 * k ^ 3, by ring⟩
    have hmod9 : Nat.choose (3 * n) n ≡ 3 [MOD 9] := hmod.of_dvd h9dvd
    rw [← three_mul_choose_pred (by omega : 0 < n)] at hmod9
    have hrem : (3 * Nat.choose (3 * n - 1) (n - 1)) % 9 = 3 := hmod9
    have h1 : Nat.choose (3 * n - 1) (n - 1) % 3 = 1 := by omega
    exact choose_three_mul_pred_mod_three_ne_one n (by omega) heven h1
  · have he1 : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      subst he0
      omega
    have h2dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    have h8dvd : 8 ∣ (2 ^ e) ^ 3 := by
      obtain ⟨k, hk⟩ := h2dvd
      exact ⟨k ^ 3, by rw [hk]; ring⟩
    have hmod8 : Nat.choose (3 * 2 ^ e) (2 ^ e) ≡ 3 [MOD 8] := hmod.of_dvd h8dvd
    have h7 : Nat.choose (3 * 2 ^ e) (2 ^ e) ≡ 7 [MOD 8] := choose_pow_two_mod_eight e he1
    have h37 : 3 ≡ 7 [MOD 8] := hmod8.symm.trans h7
    exact (by decide : ¬ (3 ≡ 7 [MOD 8])) h37

end OMA.OeisA005809R1H2R1H1

theorem OMA.solution : OMA.R_oeis_a005809_R1_H2_R1.H1 :=
  OMA.OeisA005809R1H2R1H1.solution
