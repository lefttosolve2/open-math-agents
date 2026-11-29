import OMAStatements.S_oeis_a372527
import Mathlib.Data.Finset.Range
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# OEIS A372527: Modulo 4 Congruence for a Power Series Functional Equation

This file proves Paul D. Hanna's conjecture (OEIS A372527): for the integer formal power series
`A(X)` with `A(0) = 0`, `[X^1] A(X) = 1`, and `A(A(X)^2) * (1 - 2 * A(X)) = X * A(X)`, every
coefficient `a(n)` with `n ≥ 2` satisfies `a(n) ≡ 2 (mod 4)` if `n = 2^k + 1` for some `k ≥ 0`,
and `a(n) ≡ 0 (mod 4)` otherwise.

The proof proceeds in three elementary steps:
1. Strong induction modulo 2 shows that `2 ∣ a(n)` for all `n ≥ 2`.
2. Writing `A = X + 2 * B`, reducing the functional equation modulo 4 yields a simple parity
   recurrence for the halved coefficients `b(n) = a(n) / 2`.
3. Strong induction on `n ≥ 2` identifies `b(n) mod 2` with the indicator of `{2^k + 1 | k ≥ 0}`.
-/

namespace OMA.P_oeis_a372527

open OMA.S_oeis_a372527

private lemma coeff_pow_eq_zero_of_lt {A : PowerSeries ℤ} (h0 : PowerSeries.constantCoeff A = 0) :
    ∀ k m : ℕ, m < k → PowerSeries.coeff m (A ^ k) = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    omega
  | succ k ih =>
    intro m hm
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma two_dvd_antidiagonal_symm (f : ℕ → ℤ) (m : ℕ)
    (hdiag : ∀ i : ℕ, i + i = m → 2 ∣ f i * f i) :
    2 ∣ ∑ p ∈ Finset.antidiagonal m, f p.1 * f p.2 := by
  classical
  have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal m)
    (fun p : ℕ × ℕ => p.1 < p.2) (fun p => f p.1 * f p.2)).symm
  rw [h1]
  have h2 := (Finset.sum_filter_add_sum_filter_not
    ((Finset.antidiagonal m).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2))
    (fun p : ℕ × ℕ => p.1 = p.2) (fun p => f p.1 * f p.2)).symm
  rw [h2]
  have hswap :
      ∑ p ∈ ((Finset.antidiagonal m).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2)).filter
        (fun p : ℕ × ℕ => ¬ p.1 = p.2), f p.1 * f p.2 =
      ∑ p ∈ (Finset.antidiagonal m).filter (fun p : ℕ × ℕ => p.1 < p.2), f p.1 * f p.2 := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      omega
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro q hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hq ⊢
      omega
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
  rw [hswap]
  have heq_diag :
      2 ∣ ∑ p ∈ ((Finset.antidiagonal m).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2)).filter
        (fun p : ℕ × ℕ => p.1 = p.2), f p.1 * f p.2 := by
    apply Finset.dvd_sum
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rw [hp.2]
    exact hdiag p.2 (by omega)
  have hpair :
      2 ∣ (∑ p ∈ (Finset.antidiagonal m).filter (fun p : ℕ × ℕ => p.1 < p.2), f p.1 * f p.2) +
          (∑ p ∈ (Finset.antidiagonal m).filter (fun p : ℕ × ℕ => p.1 < p.2), f p.1 * f p.2) := by
    refine ⟨∑ p ∈ (Finset.antidiagonal m).filter (fun p : ℕ × ℕ => p.1 < p.2), f p.1 * f p.2, ?_⟩
    ring
  rcases heq_diag with ⟨d, hd⟩
  rcases hpair with ⟨s, hs⟩
  refine ⟨s + d, ?_⟩
  linarith

private lemma coeff_two_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (2 * f) = 2 * PowerSeries.coeff n f := by
  have h2 : (2 : PowerSeries ℤ) = PowerSeries.C (2 : ℤ) := by
    simp
  rw [h2, PowerSeries.coeff_C_mul]

private lemma coeff_four_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (4 * f) = 4 * PowerSeries.coeff n f := by
  have h4 : (4 : PowerSeries ℤ) = PowerSeries.C (4 : ℤ) := by
    simp
  rw [h4, PowerSeries.coeff_C_mul]

private lemma coeff_X_mul_succ (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  simp [PowerSeries.coeff_succ_X_mul]

private lemma two_dvd_coeff_of_ge_two {A : PowerSeries ℤ}
    (h0 : PowerSeries.constantCoeff A = 0)
    (h1 : PowerSeries.coeff 1 A = 1)
    (heq : compPS A (A ^ 2) * (1 - 2 * A) = PowerSeries.X * A) :
    ∀ n : ℕ, 2 ≤ n → 2 ∣ PowerSeries.coeff n A := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hcoeff :
        PowerSeries.coeff (n + 1) (compPS A (A ^ 2) * (1 - 2 * A)) =
          PowerSeries.coeff (n + 1) (PowerSeries.X * A) := by
      rw [heq]
    rw [coeff_X_mul_succ] at hcoeff
    have hsplit :
        compPS A (A ^ 2) * (1 - 2 * A) =
          compPS A (A ^ 2) - 2 * (compPS A (A ^ 2) * A) := by
      ring
    rw [hsplit, map_sub, coeff_two_mul] at hcoeff
    have hcomp_dvd : 2 ∣ PowerSeries.coeff (n + 1) (compPS A (A ^ 2)) := by
      rw [compPS, PowerSeries.coeff_mk]
      apply Finset.dvd_sum
      intro k _
      rcases k with _ | _ | k
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, h0]
      · rw [h1, one_mul, pow_one, sq, PowerSeries.coeff_mul]
        apply two_dvd_antidiagonal_symm (fun i => PowerSeries.coeff i A)
        intro i hi
        have hdvd : 2 ∣ PowerSeries.coeff i A := ih i (by omega) (by omega)
        exact dvd_mul_of_dvd_left hdvd _
      · by_cases hlt : n + 1 < 2 * (k + 2)
        · have hzero : PowerSeries.coeff (n + 1) ((A ^ 2) ^ (k + 2)) = 0 := by
            rw [← pow_mul]
            exact coeff_pow_eq_zero_of_lt h0 (2 * (k + 2)) (n + 1) hlt
          rw [hzero, mul_zero]
          exact dvd_zero 2
        · have hdvd : 2 ∣ PowerSeries.coeff (k + 2) A := ih (k + 2) (by omega) (by omega)
          exact dvd_mul_of_dvd_left hdvd _
    rcases hcomp_dvd with ⟨c, hc⟩
    refine ⟨c - PowerSeries.coeff (n + 1) (compPS A (A ^ 2) * A), ?_⟩
    linarith

private lemma pow_add_four_mul (x y : PowerSeries ℤ) :
    ∀ k : ℕ, ∃ r : PowerSeries ℤ, (x + 4 * y) ^ k = x ^ k + 4 * r := by
  intro k
  induction k with
  | zero =>
    exact ⟨0, by ring⟩
  | succ k ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨x ^ k * y + r * x + 4 * r * y, ?_⟩
    rw [pow_succ, hr]
    ring

private lemma coeff_X_pow_eq (m k : ℕ) :
    PowerSeries.coeff m ((PowerSeries.X : PowerSeries ℤ) ^ k) = if m = k then 1 else 0 := by
  simp [PowerSeries.coeff_X_pow]

end OMA.P_oeis_a372527

open Classical in
open OMA.S_oeis_a372527 OMA.P_oeis_a372527 in
theorem OMA.solution : type_of% @OMA.S_oeis_a372527.main := by
  intro A h0 h1 heq
  have heven : ∀ n : ℕ, 2 ≤ n → 2 ∣ PowerSeries.coeff n A :=
    two_dvd_coeff_of_ge_two h0 h1 heq
  let b : ℕ → ℤ := fun n => if n ≤ 1 then 0 else PowerSeries.coeff n A / 2
  let B : PowerSeries ℤ := PowerSeries.mk b
  have hb_mul : ∀ n : ℕ, 2 ≤ n → PowerSeries.coeff n A = 2 * b n := by
    intro n hn
    have hnot : ¬ n ≤ 1 := by omega
    simp only [b, hnot, ite_false]
    have hdvd := heven n hn
    omega
  have hA : A = PowerSeries.X + 2 * B := by
    ext n
    rw [map_add, coeff_two_mul, PowerSeries.coeff_mk]
    rcases n with _ | _ | n
    · simp [b, PowerSeries.coeff_zero_eq_constantCoeff, h0]
    · simp [b, h1]
    · rw [PowerSeries.coeff_X, if_neg (by omega), zero_add]
      exact hb_mul (n + 2) (by omega)
  have hA2 : A ^ 2 = PowerSeries.X ^ 2 + 4 * (PowerSeries.X * B + B ^ 2) := by
    rw [hA]
    ring
  have hA2_pow : ∀ k : ℕ, ∃ r : PowerSeries ℤ, (A ^ 2) ^ k = PowerSeries.X ^ (2 * k) + 4 * r := by
    intro k
    rw [hA2]
    rcases pow_add_four_mul (PowerSeries.X ^ 2) (PowerSeries.X * B + B ^ 2) k with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [hr, ← pow_mul]
  let Beven : PowerSeries ℤ := PowerSeries.mk fun j => if 2 ∣ j then b (j / 2) else 0
  have hcomp_mod4 :
      ∀ m : ℕ, 4 ∣ PowerSeries.coeff m (compPS A (A ^ 2)) -
        PowerSeries.coeff m (PowerSeries.X ^ 2 + 2 * Beven) := by
    intro m
    have hsum_eq :
        ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff k A * PowerSeries.coeff m ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k)) =
        PowerSeries.coeff m (PowerSeries.X ^ 2 + 2 * Beven) := by
      simp_rw [coeff_X_pow_eq]
      rw [map_add, coeff_two_mul, coeff_X_pow_eq]
      dsimp only [Beven]
      rw [PowerSeries.coeff_mk]
      by_cases h2m : 2 ∣ m
      · rcases h2m with ⟨j, rfl⟩
        have hj_mem : j ∈ Finset.range (2 * j + 1) := by
          rw [Finset.mem_range]
          omega
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one, dvd_mul_right, Nat.mul_div_right _ (by omega : 0 < 2)]
          rcases j with _ | _ | j
          · simp [b, PowerSeries.coeff_zero_eq_constantCoeff, h0]
          · simp [b, h1]
          · rw [if_neg (by omega), zero_add]
            exact hb_mul (j + 2) (by omega)
        · intro k _ hkj
          rw [if_neg (by omega), mul_zero]
        · intro h
          exact absurd hj_mem h
      · have hm2 : m ≠ 2 := by
          intro h
          apply h2m
          rw [h]
        rw [if_neg hm2, if_neg h2m]
        simp only [mul_zero, add_zero]
        apply Finset.sum_eq_zero
        intro k _
        rw [if_neg (by intro h; apply h2m; exact ⟨k, h⟩), mul_zero]
    rw [← hsum_eq, compPS, PowerSeries.coeff_mk, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    rcases hA2_pow k with ⟨r, hr⟩
    rw [hr, map_add, coeff_four_mul, add_sub_cancel_left]
    exact ⟨PowerSeries.coeff k A * PowerSeries.coeff m r, by ring⟩
  let R : PowerSeries ℤ := PowerSeries.mk fun m =>
    (PowerSeries.coeff m (compPS A (A ^ 2)) -
      PowerSeries.coeff m (PowerSeries.X ^ 2 + 2 * Beven)) / 4
  have hcomp_eq : compPS A (A ^ 2) = PowerSeries.X ^ 2 + 2 * Beven + 4 * R := by
    ext m
    rw [map_add, coeff_four_mul]
    dsimp only [R]
    rw [PowerSeries.coeff_mk]
    have hdvd := hcomp_mod4 m
    omega
  let Q : PowerSeries ℤ :=
    R * (1 - 2 * PowerSeries.X - 4 * B) - PowerSeries.X * Beven -
      (PowerSeries.X ^ 2 + 2 * Beven) * B
  have hmain_eq :
      PowerSeries.X * A =
        PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3 + 2 * Beven + 4 * Q := by
    rw [← heq, hcomp_eq, hA]
    dsimp only [Q]
    ring
  have hb_rec :
      ∀ n : ℕ, 2 ≤ n →
        b n = -(if n = 2 then 1 else 0) +
          (if 2 ∣ (n + 1) then b ((n + 1) / 2) else 0) +
          2 * PowerSeries.coeff (n + 1) Q := by
    intro n hn
    have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hmain_eq
    rw [coeff_X_mul_succ, hb_mul n hn] at hcoeff
    simp only [map_add, map_sub, coeff_two_mul, coeff_four_mul, coeff_X_pow_eq] at hcoeff
    have hBeven : PowerSeries.coeff (n + 1) Beven =
        if 2 ∣ (n + 1) then b ((n + 1) / 2) else 0 := by
      dsimp only [Beven]
      rw [PowerSeries.coeff_mk]
    rw [hBeven] at hcoeff
    have hn2 : n + 1 ≠ 2 := by omega
    have hn3 : (n + 1 = 3) ↔ (n = 2) := by omega
    simp only [hn2, ↓reduceIte, hn3] at hcoeff
    omega
  have hb_mod2 :
      ∀ n : ℕ, 2 ≤ n →
        b n % 2 = if ∃ k : ℕ, n = 2 ^ k + 1 then 1 else 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hrec := hb_rec n hn
      by_cases hn2 : n = 2
      · subst hn2
        have hex : ∃ k : ℕ, (2 : ℕ) = 2 ^ k + 1 := ⟨0, by norm_num⟩
        simp only [↓reduceIte, hex] at hrec ⊢
        have hnot2 : ¬ 2 ∣ (3 : ℕ) := by omega
        simp only [hnot2, ↓reduceIte] at hrec
        omega
      · by_cases h2n : 2 ∣ n
        · have hnot_div : ¬ 2 ∣ (n + 1) := by omega
          have hnot_ex : ¬ ∃ k : ℕ, n = 2 ^ k + 1 := by
            rintro ⟨k, hk⟩
            rcases k with _ | k
            · norm_num at hk
              omega
            · have hodd : ¬ 2 ∣ (2 ^ (k + 1) + 1) := by
                rw [pow_succ]
                omega
              rw [← hk] at hodd
              exact hodd h2n
          simp only [hn2, hnot_div, hnot_ex, ↓reduceIte] at hrec ⊢
          omega
        · have hdiv : 2 ∣ (n + 1) := by omega
          let m := (n + 1) / 2
          have hm_ge : 2 ≤ m := by omega
          have hm_lt : m < n := by omega
          have hm_eq : 2 * m = n + 1 := by omega
          have hih := ih m hm_lt hm_ge
          have hiff : (∃ k : ℕ, n = 2 ^ k + 1) ↔ (∃ k : ℕ, m = 2 ^ k + 1) := by
            constructor
            · rintro ⟨k, hk⟩
              rcases k with _ | k
              · norm_num at hk
                omega
              · refine ⟨k, ?_⟩
                rw [pow_succ] at hk
                omega
            · rintro ⟨k, hk⟩
              refine ⟨k + 1, ?_⟩
              rw [pow_succ]
              omega
          simp only [hn2, hdiv, ↓reduceIte] at hrec
          have hmod_eq : b n % 2 = b m % 2 := by
            change b n % 2 = b ((n + 1) / 2) % 2
            omega
          rw [hmod_eq, hih, hiff]
  intro n hn
  have hmod := hb_mod2 n hn
  rw [hb_mul n hn]
  have hdiv2 : b n = 2 * (b n / 2) + b n % 2 := by omega
  have hcast : ((2 * b n : ℤ) : ZMod 4) = ((2 * (b n % 2) : ℤ) : ZMod 4) := by
    have h4 : (4 : ZMod 4) = 0 := rfl
    have heq4 : (2 * b n : ℤ) = 4 * (b n / 2) + 2 * (b n % 2) := by omega
    rw [heq4]
    push_cast
    rw [h4, zero_mul, zero_add]
  rw [hcast, hmod]
  split_ifs <;> norm_num
