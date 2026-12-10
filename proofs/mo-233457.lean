import OMAStatements.S_mo_233457
import Mathlib

open Finset

namespace OMA.mo233457

/-- Ratio `D (n+1) / D n`. -/
def R (q n : ℕ) : ℕ := q ^ n * (q ^ (n + 1) - 1)

def Dn (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => Dn q n * R q n

theorem R_pos (q n : ℕ) (hq : 2 ≤ q) : 1 ≤ R q n := by
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 ≤ q ^ (n + 1) := le_trans hq (by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : 1 ≤ q ^ (n + 1) - 1 := by omega
  unfold R
  calc 1 = 1 * 1 := rfl
    _ ≤ q ^ n * (q ^ (n + 1) - 1) := Nat.mul_le_mul h1 h3

theorem R_ge (q n : ℕ) (hq : 2 ≤ q) : 2 ^ n ≤ R q n := by
  have h1 : 2 ^ n ≤ q ^ n := Nat.pow_le_pow_left hq n
  have h2 : 2 ≤ q ^ (n + 1) := le_trans hq (by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : 1 ≤ q ^ (n + 1) - 1 := by omega
  unfold R
  calc 2 ^ n ≤ q ^ n := h1
    _ = q ^ n * 1 := (mul_one _).symm
    _ ≤ q ^ n * (q ^ (n + 1) - 1) := Nat.mul_le_mul_left _ h3

theorem R_mono (q : ℕ) (hq : 2 ≤ q) {n m : ℕ} (h : n ≤ m) : R q n ≤ R q m := by
  unfold R
  have h1 : q ^ n ≤ q ^ m := Nat.pow_le_pow_right (by omega) h
  have h2 : q ^ (n + 1) ≤ q ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_le_mul h1 (by omega)

theorem Dn_pos (q n : ℕ) (hq : 2 ≤ q) : 0 < Dn q n := by
  induction n with
  | zero => simp [Dn]
  | succ n ih => simp only [Dn]; exact Nat.mul_pos ih (R_pos q n hq)

theorem Dn_dvd (q : ℕ) {n N : ℕ} (h : n ≤ N) : Dn q n ∣ Dn q N := by
  induction N, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ N _ ih => exact ih.trans (Dvd.intro _ rfl)

theorem Dn_ge (q : ℕ) (hq : 2 ≤ q) (N : ℕ) : ∀ j, Dn q N * R q N ^ j ≤ Dn q (N + j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, Dn]
    exact Nat.mul_le_mul ih (R_mono q hq (by omega))

theorem Dn_cast (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    ((Dn q n : ℕ) : ℝ) = ∏ k ∈ range n, ((q : ℝ) ^ n - (q : ℝ) ^ k) := by
  induction n with
  | zero => simp [Dn]
  | succ n ih =>
    rw [prod_range_succ']
    have : ∀ k ∈ range n, ((q : ℝ) ^ (n + 1) - (q : ℝ) ^ (k + 1)) = (q : ℝ) * ((q : ℝ) ^ n - (q : ℝ) ^ k) :=
      fun k _ => by ring
    rw [prod_congr rfl this, prod_mul_distrib, prod_const, card_range, ← ih]
    have hq1 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow _ _ hq
    simp only [Dn, R, Nat.cast_mul, Nat.cast_pow]
    rw [Nat.cast_sub hq1]; push_cast; ring

end OMA.mo233457

open OMA.mo233457 in
theorem OMA.solution : type_of% @OMA.S_mo_233457.main := by
  intro q hq
  have hD : ∀ n, (∏ k ∈ range n, ((q : ℝ) ^ n - (q : ℝ) ^ k)) = (Dn q n : ℝ) := fun n => (Dn_cast q (by omega) n).symm
  simp only [hD]
  have hDpos : ∀ n, (0 : ℝ) < Dn q n := fun n => by exact_mod_cast Dn_pos q n hq
  -- summability: Dn q n ≥ 2^n / 2
  have hge : ∀ n, (2 : ℝ) ^ n ≤ 2 * Dn q n := by
    intro n
    induction n with
    | zero => simp [Dn]
    | succ n ih =>
      have hR : (1 : ℝ) ≤ R q n := by exact_mod_cast R_pos q n hq
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [Dn]; exact_mod_cast R_pos q 0 hq
      · have hR2 : (2 : ℝ) ≤ R q n := by
          have := R_ge q n hq
          have h2 : 2 ≤ 2 ^ n := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
          exact_mod_cast le_trans h2 this
        simp only [Dn, Nat.cast_mul, pow_succ]
        nlinarith [hDpos n]
  have hsum : Summable (fun n => 1 / (Dn q n : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => (one_div_pos.mpr (hDpos n)).le) (fun n => ?_)
      ((summable_geometric_two).mul_left 2)
    rw [div_le_iff₀ (hDpos n)]
    have := hge n
    calc (1 : ℝ) = (2 * (1 / 2) ^ n) * (2 ^ n / 2) := by
          rw [show (2 : ℝ) * (1 / 2) ^ n * (2 ^ n / 2) = ((1 / 2) * 2) ^ n by rw [mul_pow]; ring]
          norm_num
      _ ≤ (2 * (1 / 2) ^ n) * Dn q n := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  rw [irrational_iff_ne_rational]
  intro a b hb0 hab
  -- normalise the denominator
  obtain ⟨A, B, hB, hAB⟩ : ∃ (A : ℤ) (B : ℕ), 0 < B ∧
      (∑' n, 1 / (Dn q n : ℝ)) = (A : ℝ) / (B : ℝ) := by
    rcases lt_trichotomy b 0 with hb | hb | hb
    · refine ⟨-a, (-b).toNat, by omega, ?_⟩
      rw [hab]
      have : (((-b).toNat : ℕ) : ℝ) = -(b : ℝ) := by
        rw [show (((-b).toNat : ℕ) : ℝ) = (((-b).toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg (by omega)]
        push_cast; ring
      rw [this]; push_cast
      rw [neg_div_neg_eq]
    · exact absurd hb hb0
    · refine ⟨a, b.toNat, by omega, ?_⟩
      rw [hab]
      congr 1
      rw [show ((b.toNat : ℕ) : ℝ) = ((b.toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg hb.le]
  set N := B + 1 with hN
  set S := ∑ n ∈ range (N + 1), 1 / (Dn q n : ℝ) with hS
  set T := ∑' j, 1 / (Dn q (j + (N + 1)) : ℝ) with hT
  have hsplit : (∑' n, 1 / (Dn q n : ℝ)) = S + T := by
    rw [hS, hT]; exact (hsum.sum_add_tsum_nat_add (N + 1)).symm
  -- X = B * D_N * T is an integer
  set X := (B : ℝ) * Dn q N * T with hX
  have hXint : ∃ z : ℤ, X = z := by
    have e1 : (B : ℝ) * Dn q N * (S + T) = A * Dn q N := by
      rw [← hsplit, hAB]; field_simp
    have e2 : (B : ℝ) * Dn q N * S = ((∑ n ∈ range (N + 1), B * (Dn q N / Dn q n) : ℕ) : ℝ) := by
      rw [hS, mul_sum]
      push_cast
      refine sum_congr rfl (fun n hn => ?_)
      have hdvd := Dn_dvd q (Nat.lt_succ_iff.mp (mem_range.mp hn))
      rw [Nat.cast_div hdvd (by exact_mod_cast (hDpos n).ne')]
      field_simp
    refine ⟨A * Dn q N - ((∑ n ∈ range (N + 1), B * (Dn q N / Dn q n) : ℕ) : ℤ), ?_⟩
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← e2, ← e1, hX]
    ring
  -- bounds on X
  have hTpos : 0 < T := by
    have hs' := (summable_nat_add_iff (N + 1)).mpr hsum
    exact hs'.tsum_pos (fun n => (one_div_pos.mpr (hDpos _)).le) 0 (one_div_pos.mpr (hDpos _))
  have hXpos : 0 < X := by rw [hX]; have := hDpos N; positivity
  set r : ℝ := (R q N : ℝ) with hr
  have hrB : (B : ℝ) + 2 ≤ r := by
    have h1 := R_ge q N hq
    have h2 : B + 2 ≤ 2 ^ N := by
      rw [hN]
      have := Nat.lt_two_pow_self (n := B + 1)
      have h3 : 2 ≤ 2 ^ (B + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h4 := le_trans h2 h1
    rw [hr]
    exact_mod_cast h4
  have hr1 : 1 < r := by have : (0 : ℝ) ≤ B := by positivity
                         linarith
  have hTle : (Dn q N : ℝ) * T ≤ 1 / (r - 1) := by
    have hterm : ∀ j : ℕ, 1 / (Dn q (j + (N + 1)) : ℝ) ≤ (1 / Dn q N) * ((1 / r) * (1 / r) ^ j) := by
      intro j
      have hge' := Dn_ge q hq N (j + 1)
      have : (Dn q N : ℝ) * r ^ (j + 1) ≤ Dn q (j + (N + 1)) := by
        rw [hr]; rw [show j + (N + 1) = N + (j + 1) by ring]; exact_mod_cast hge'
      rw [div_le_iff₀ (hDpos _)]
      have hrp : 0 < r := by linarith
      have hD0 : (Dn q N : ℝ) ≠ 0 := (hDpos N).ne'
      have hr0 : r ≠ 0 := hrp.ne'
      calc (1 : ℝ) = ((1 / Dn q N) * Dn q N) * ((1 / r) * r) * ((1 / r) ^ j * r ^ j) := by
            rw [one_div_mul_cancel hD0, one_div_mul_cancel hr0, ← mul_pow, one_div_mul_cancel hr0,
              one_pow]; ring
        _ = (1 / Dn q N * (1 / r * (1 / r) ^ j)) * ((Dn q N : ℝ) * r ^ (j + 1)) := by ring
        _ ≤ (1 / Dn q N * (1 / r * (1 / r) ^ j)) * Dn q (j + (N + 1)) := by
            apply mul_le_mul_of_nonneg_left this; positivity
    have hgeo : HasSum (fun j : ℕ => (1 / Dn q N : ℝ) * ((1 / r) * (1 / r) ^ j))
        ((1 / Dn q N) * ((1 / r) * (1 - 1 / r)⁻¹)) := by
      refine HasSum.mul_left _ (HasSum.mul_left _ (hasSum_geometric_of_lt_one (by positivity) ?_))
      rw [div_lt_one (by linarith)]; exact hr1
    have := hasSum_le hterm ((summable_nat_add_iff (N + 1)).mpr hsum).hasSum hgeo
    rw [hT]
    calc (Dn q N : ℝ) * ∑' j, 1 / (Dn q (j + (N + 1)) : ℝ)
        ≤ (Dn q N : ℝ) * ((1 / Dn q N) * ((1 / r) * (1 - 1 / r)⁻¹)) :=
          mul_le_mul_of_nonneg_left this (hDpos N).le
      _ = 1 / (r - 1) := by
          have := (hDpos N).ne'
          have hr0 : r ≠ 0 := by linarith
          have hr1' : r - 1 ≠ 0 := by linarith
          field_simp
  have hXlt : X < 1 := by
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
    calc X = (B : ℝ) * ((Dn q N : ℝ) * T) := by rw [hX]; ring
      _ ≤ (B : ℝ) * (1 / (r - 1)) := mul_le_mul_of_nonneg_left hTle hB0.le
      _ < 1 := by
          rw [mul_one_div, div_lt_one (by linarith)]; linarith
  obtain ⟨z, hz⟩ := hXint
  rw [hz] at hXpos hXlt
  have h1 : (0 : ℤ) < z := by exact_mod_cast hXpos
  have h2 : z < 1 := by exact_mod_cast hXlt
  omega
