import OMAStatements.S_mo_141165
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-
Crux: For every k n i : Nat with 1 ≤ k, 2 * k + 1 ≤ n, and i ≤ n / 2,
  (Nat.choose i k + Nat.choose (n - i) k) *
    (Nat.choose (n / 2) (k + 1) + Nat.choose ((n + 1) / 2) (k + 1)) ≤
  (Nat.choose i (k + 1) + Nat.choose (n - i) (k + 1)) *
    (Nat.choose (n / 2) k + Nat.choose ((n + 1) / 2) k),
and the same inequality is strict if i = 0.
-/

open OMA.S_mo_141165
open scoped BigOperators

private theorem natChoose_eq (n k : ℕ) : natChoose n k = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [natChoose, Nat.choose_succ_succ, ih]

private def pairChoose (k a b : ℕ) : ℕ := a.choose k + b.choose k

private theorem choose_step_int (i k : ℕ) :
    ((k : ℤ) + 1) * (i.choose (k + 1) : ℤ) = ((i : ℤ) - k) * (i.choose k : ℤ) := by
  by_cases h : k ≤ i
  · have hs := Nat.choose_succ_right_eq i k
    zify [h] at hs
    linear_combination hs
  · have h₀ : i < k := by omega
    have h₁ : i < k + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt h₀, Nat.choose_eq_zero_of_lt h₁]

private theorem pair_comparison {k a b c d : ℕ}
    (hk : 1 ≤ k) (hkd : k ≤ d) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hsum : a + b = c + d) :
    pairChoose k a b * pairChoose (k + 1) c d ≤
      pairChoose (k + 1) a b * pairChoose k c d ∧
    (a = 0 → d < b → pairChoose k a b * pairChoose (k + 1) c d <
      pairChoose (k + 1) a b * pairChoose k c d) := by
  let p : ℤ := a.choose k
  let q : ℤ := b.choose k
  let x : ℤ := c.choose k
  let y : ℤ := d.choose k
  let A : ℤ := pairChoose (k + 1) c d
  let B : ℤ := pairChoose (k + 1) a b
  have hpx : p ≤ x := by
    dsimp only [p, x]
    exact_mod_cast Nat.choose_le_choose k hac
  have hyq : y ≤ q := by
    dsimp only [y, q]
    exact_mod_cast Nat.choose_le_choose k hdb
  have hpq : p ≤ q := by
    dsimp only [p, q]
    exact_mod_cast Nat.choose_le_choose k (hac.trans (hcd.trans hdb))
  have hxy : 0 < x + y := by
    have hy : 0 < y := by
      dsimp only [y]
      exact_mod_cast Nat.choose_pos hkd
    exact add_pos_of_nonneg_of_pos (by positivity) hy
  have hcross : p * y ≤ q * x := by
    calc
      p * y ≤ x * y := mul_le_mul_of_nonneg_right hpx (by positivity)
      _ ≤ x * q := mul_le_mul_of_nonneg_left hyq (by positivity)
      _ = q * x := mul_comm _ _
  have ht : 0 ≤ (c : ℤ) - a := sub_nonneg.mpr (by exact_mod_cast hac)
  have he : 0 ≤ (d : ℤ) - c := sub_nonneg.mpr (by exact_mod_cast hcd)
  have hsecond : 0 ≤ ((d : ℤ) - c) * (q * x - p * y) :=
    mul_nonneg he (sub_nonneg.mpr hcross)
  -- Expand the difference of the two weighted means after clearing denominators.
  have hdiff :
      ((k : ℤ) + 1) * (B * (x + y) - A * (p + q)) =
        ((c : ℤ) - a) * (q - p) * (x + y) + ((d : ℤ) - c) * (q * x - p * y) := by
    have ha := choose_step_int a k
    have hb := choose_step_int b k
    have hc := choose_step_int c k
    have hd := choose_step_int d k
    change _ = ((a : ℤ) - k) * p at ha
    change _ = ((b : ℤ) - k) * q at hb
    change _ = ((c : ℤ) - k) * x at hc
    change _ = ((d : ℤ) - k) * y at hd
    have hs : (a : ℤ) + b = (c : ℤ) + d := by exact_mod_cast hsum
    simp only [A, B, pairChoose, Nat.cast_add]
    linear_combination (x + y) * ha + (x + y) * hb - (p + q) * hc - (p + q) * hd +
      q * (x + y) * hs
  have hkpos : 0 < (k : ℤ) + 1 := by positivity
  constructor
  · have h : 0 ≤ ((k : ℤ) + 1) * (B * (x + y) - A * (p + q)) := by
      rw [hdiff]
      exact add_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hpq)) hxy.le) hsecond
    have hle := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hkpos).mp h)
    dsimp only [A, B, p, q, x, y, pairChoose] at hle
    rw [mul_comm (pairChoose k a b)]
    unfold pairChoose
    exact_mod_cast hle
  · intro ha hdb'
    have hac' : a < c := by omega
    have hqp : p < q := by
      dsimp [p, q]
      rw [ha, Nat.choose_eq_zero_of_lt (show 0 < k by omega)]
      exact_mod_cast Nat.choose_pos (hkd.trans hdb)
    have h : 0 < ((k : ℤ) + 1) * (B * (x + y) - A * (p + q)) := by
      rw [hdiff]
      exact add_pos_of_pos_of_nonneg
        (mul_pos (mul_pos (sub_pos.mpr (by exact_mod_cast hac')) (sub_pos.mpr hqp)) hxy)
        hsecond
    have hlt := sub_pos.mp ((mul_pos_iff_of_pos_left hkpos).mp h)
    dsimp only [A, B, p, q, x, y, pairChoose] at hlt
    rw [mul_comm (pairChoose k a b)]
    unfold pairChoose
    exact_mod_cast hlt

private theorem central_pair {k n i : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    (hi : i ≤ n / 2) :
    pairChoose k i (n - i) * pairChoose (k + 1) (n / 2) ((n + 1) / 2) ≤
      pairChoose (k + 1) i (n - i) * pairChoose k (n / 2) ((n + 1) / 2) ∧
    (i = 0 →
      pairChoose k i (n - i) * pairChoose (k + 1) (n / 2) ((n + 1) / 2) <
      pairChoose (k + 1) i (n - i) * pairChoose k (n / 2) ((n + 1) / 2)) := by
  obtain ⟨hle, hlt⟩ := pair_comparison hk (show k ≤ (n + 1) / 2 by omega)
    hi (show n / 2 ≤ (n + 1) / 2 by omega) (show (n + 1) / 2 ≤ n - i by omega)
    (show i + (n - i) = n / 2 + (n + 1) / 2 by omega)
  exact ⟨hle, fun hz => hlt hz (by omega)⟩

private theorem sumTo_eq_sum_range (n : ℕ) (f : ℕ → ℕ) :
    sumTo n f = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, Finset.sum_range_succ, ih]

private theorem sum_pairs {n : ℕ} (P : SimplePolytopeH n) (k : ℕ) :
    (∑ i ∈ Finset.range (n + 1), pairChoose k i (n - i) * P.h i) =
      2 * fVector n P k := by
  have hreflect :
      (∑ i ∈ Finset.range (n + 1), (n - i).choose k * P.h i) =
        ∑ i ∈ Finset.range (n + 1), i.choose k * P.h i := by
    calc
      _ = ∑ i ∈ Finset.range (n + 1), (n - i).choose k * P.h (n - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [P.h_symm i (by have := Finset.mem_range.mp hi; omega)]
      _ = _ := by
        simpa only [Nat.add_sub_cancel] using
          Finset.sum_range_reflect (fun i => i.choose k * P.h i) (n + 1)
  simp only [pairChoose, add_mul, Finset.sum_add_distrib, hreflect, fVector,
    sumTo_eq_sum_range, natChoose_eq, two_mul]

private theorem nikulinNum_eq (k n : ℕ) :
    nikulinNum k n = (n - k) * pairChoose k (n / 2) ((n + 1) / 2) := by
  simp only [nikulinNum, pairChoose, natChoose_eq]

private theorem nikulinDen_eq (k n : ℕ) :
    nikulinDen k n = pairChoose (k + 1) (n / 2) ((n + 1) / 2) := by
  simp only [nikulinDen, pairChoose, natChoose_eq]

private theorem den_pos {k n : ℕ} (hn : 2 * k + 1 ≤ n) : 0 < nikulinDen k n := by
  rw [nikulinDen_eq, pairChoose]
  have := Nat.choose_pos (show k + 1 ≤ (n + 1) / 2 by omega)
  omega

private theorem nikulin_lt {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n)
    (P : SimplePolytopeH n) :
    (n - k) * fVector n P k * nikulinDen k n <
      fVector n P (k + 1) * nikulinNum k n := by
  let A := pairChoose k (n / 2) ((n + 1) / 2)
  let B := pairChoose (k + 1) (n / 2) ((n + 1) / 2)
  have hpoint (i : ℕ) (hi : i ≤ n) :
      pairChoose k i (n - i) * B ≤ pairChoose (k + 1) i (n - i) * A := by
    by_cases hlo : i ≤ n / 2
    · exact (central_pair hk hn hlo).1
    · have hreflect := (central_pair hk hn (i := n - i) (by omega)).1
      simpa only [show n - (n - i) = i by omega, A, B, pairChoose, add_comm] using hreflect
  have hsum :
      (∑ i ∈ Finset.range (n + 1), (pairChoose k i (n - i) * P.h i) * B) <
        ∑ i ∈ Finset.range (n + 1), (pairChoose (k + 1) i (n - i) * P.h i) * A := by
    refine Finset.sum_lt_sum ?_ ⟨0, by simp, ?_⟩
    · intro i hi
      have hle := hpoint i (by have := Finset.mem_range.mp hi; omega)
      simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_right (P.h i) hle
    · simpa only [P.h_zero, mul_one] using
        (central_pair hk hn (i := 0) (by omega)).2 rfl
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_pairs, sum_pairs] at hsum
  have h : fVector n P k * B < fVector n P (k + 1) * A :=
    Nat.lt_of_mul_lt_mul_left (by simpa only [mul_assoc] using hsum)
  rw [nikulinNum_eq, nikulinDen_eq]
  calc
    _ = (n - k) * (fVector n P k * B) := mul_assoc _ _ _
    _ < (n - k) * (fVector n P (k + 1) * A) := Nat.mul_lt_mul_of_pos_left h (by omega)
    _ = _ := by dsimp only [A]; ac_rfl

private theorem choose_step_nat (i k : ℕ) :
    i.choose k * (i - k) = (k + 1) * i.choose (k + 1) := by
  simpa only [mul_comm] using (Nat.choose_succ_right_eq i k).symm

private theorem odd_pair_mul (m r : ℕ) (hr : r ≤ m + 1) :
    (m + 1) * pairChoose r m (m + 1) = (2 * m + 2 - r) * (m + 1).choose r := by
  calc
    _ = m.choose r * (m + 1) + (m + 1) * (m + 1).choose r := by
      unfold pairChoose
      ring
    _ = ((m + 1 - r) + (m + 1)) * (m + 1).choose r := by
      rw [Nat.choose_mul_succ_eq]
      ring
    _ = _ := by rw [show m + 1 - r + (m + 1) = 2 * m + 2 - r by omega]

private theorem parity_ratio {k m : ℕ} (hkm : k ≤ m) :
    nikulinNum k (2 * m + 1) * (m + 1 - k) =
      (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 1) ∧
    nikulinNum k (2 * m + 2) * (m + 1 - k) =
      (k + 1) * (2 * m + 2 - k) * nikulinDen k (2 * m + 2) := by
  have hc : (2 * m + 1) / 2 = m := by omega
  have hd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  have he : (2 * m + 2) / 2 = m + 1 := by omega
  have hf : (2 * m + 2 + 1) / 2 = m + 1 := by omega
  have hstep := choose_step_nat (m + 1) k
  constructor
  · simp only [nikulinNum_eq, nikulinDen_eq, hc, hd]
    have hA := odd_pair_mul m k (by omega)
    have hB := odd_pair_mul m (k + 1) (by omega)
    rw [show 2 * m + 2 - (k + 1) = 2 * m + 1 - k by omega] at hB
    apply Nat.mul_left_cancel (n := m + 1) (by omega)
    calc
      _ = ((m + 1) * pairChoose k m (m + 1)) * ((2 * m + 1 - k) * (m + 1 - k)) := by
        ac_rfl
      _ = (2 * m + 2 - k) * (2 * m + 1 - k) * ((k + 1) * (m + 1).choose (k + 1)) := by
        rw [hA, ← hstep]
        ac_rfl
      _ = ((m + 1) * pairChoose (k + 1) m (m + 1)) * ((k + 1) * (2 * m + 2 - k)) := by
        rw [hB]
        ac_rfl
      _ = _ := by ac_rfl
  · simp only [nikulinNum_eq, nikulinDen_eq, he, hf, pairChoose]
    calc
      _ = (2 * m + 2 - k) * (2 * ((m + 1).choose k * (m + 1 - k))) := by ring
      _ = _ := by rw [hstep]; ring

private theorem ratio_cross {a b c d u v x y : ℕ}
    (hu : 0 < u) (hv : 0 < v) (h₀ : a * u = x * b) (h₁ : c * v = y * d)
    (h : y * u ≤ x * v) : c * b ≤ a * d := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hu hv)
  calc
    c * b * (u * v) = (c * v) * (b * u) := by ac_rfl
    _ = (y * u) * (b * d) := by rw [h₁]; ac_rfl
    _ ≤ (x * v) * (b * d) := Nat.mul_le_mul_right _ h
    _ = (x * b) * (d * v) := by ac_rfl
    _ = _ := by rw [← h₀]; ac_rfl

private theorem nikulin_mono_step {k n : ℕ} (hn : 2 * k + 1 ≤ n) :
    nikulinNum k (n + 1) * nikulinDen k n ≤
      nikulinNum k n * nikulinDen k (n + 1) := by
  let m := (n - 1) / 2
  have hm : k ≤ m := by dsimp only [m]; omega
  have hpar : n = 2 * m + 1 ∨ n = 2 * m + 2 := by dsimp only [m]; omega
  rcases hpar with hodd | heven
  · have hs : n + 1 = 2 * m + 2 := by omega
    rw [hs, hodd]
    exact ratio_cross (by omega) (by omega) (parity_ratio hm).1 (parity_ratio hm).2 (le_refl _)
  · have hs : n + 1 = 2 * (m + 1) + 1 := by omega
    rw [hs, heven]
    have hnext := (parity_ratio (k := k) (m := m + 1) (by omega)).1
    apply ratio_cross (by omega) (by omega) (parity_ratio hm).2 hnext
    have h : (2 * (m + 1) + 2 - k) * (m + 1 - k) ≤ (2 * m + 2 - k) * (m + 1 + 1 - k) := by
      have h₀ : k ≤ m + 1 := by omega
      have h₁ : k ≤ m + 1 + 1 := by omega
      have h₂ : k ≤ 2 * m + 2 := by omega
      have h₃ : k ≤ 2 * (m + 1) + 2 := by omega
      zify [h₀, h₁, h₂, h₃]
      have hk : 0 ≤ (k : ℤ) := by positivity
      nlinarith only [hk]
    simpa only [← mul_assoc] using Nat.mul_le_mul_left (k + 1) h

private theorem num_bound_from {k start limit n : ℕ}
    (hstart : 2 * k + 1 ≤ start) (hbound : nikulinNum k start ≤ limit * nikulinDen k start)
    (hn : start ≤ n) : nikulinNum k n ≤ limit * nikulinDen k n := by
  refine Nat.le_induction hbound ?_ n hn
  intro r hr ih
  apply Nat.le_of_mul_le_mul_right _ (den_pos (k := k) (n := r) (by omega))
  calc
    nikulinNum k (r + 1) * nikulinDen k r ≤
      nikulinNum k r * nikulinDen k (r + 1) := nikulin_mono_step (by omega)
    _ ≤ (limit * nikulinDen k r) * nikulinDen k (r + 1) := Nat.mul_le_mul_right _ ih
    _ = _ := by ac_rfl

private theorem face_bound {k start limit n : ℕ} (hk : 1 ≤ k)
    (hstart : 2 * k + 1 ≤ start) (hbound : nikulinNum k start ≤ limit * nikulinDen k start)
    (hn : start ≤ n) (P : SimplePolytopeH n) :
    (n - k) * fVector n P k < limit * fVector n P (k + 1) := by
  apply Nat.lt_of_mul_lt_mul_right (a := nikulinDen k n)
  calc
    _ < fVector n P (k + 1) * nikulinNum k n := nikulin_lt hk (by omega) P
    _ ≤ fVector n P (k + 1) * (limit * nikulinDen k n) :=
      Nat.mul_le_mul_left _ (num_bound_from hstart hbound hn)
    _ = _ := by ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_141165.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k n hk hn
    exact ⟨den_pos hn, nikulin_lt hk hn⟩
  · intro k m _ hkm
    exact parity_ratio hkm
  · intro k n _ hn
    exact nikulin_mono_step hn
  · intro n hn P
    exact face_bound (k := 1) (start := 5) (limit := 5) (by decide) (by decide) (by decide) hn P
  · intro n hn P
    exact face_bound (k := 3) (start := 7) (limit := 24) (by decide) (by decide) (by decide) hn P
  · intro n hn P
    exact face_bound (k := 5) (start := 13) (limit := 27) (by decide) (by decide) (by decide) hn P
  · let P : SimplePolytopeH 3 :=
      { h := fun i => if i = 0 ∨ i = 3 then 1 else 9
        h_zero := rfl
        h_symm := by
          intro i hi
          have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases h with rfl | rfl | rfl | rfl <;> rfl }
    exact ⟨P, rfl, rfl, rfl, rfl⟩
  · let P : SimplePolytopeH 4 :=
      { h := fun i => if i = 0 ∨ i = 4 then 1 else if i = 2 then 366 else 116
        h_zero := rfl
        h_symm := by
          intro i hi
          have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl }
    refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [P, fVector, sumTo, natChoose]
