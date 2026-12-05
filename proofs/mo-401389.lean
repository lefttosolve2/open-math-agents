import OMAStatements.S_mo_401389
import Mathlib

open OMA.S_mo_401389

lemma OMA.aux_zero (x : ℝ) : hermite 0 x = 1 := rfl

lemma OMA.aux_one (x : ℝ) : hermite 1 x = 2 * x := rfl

lemma OMA.aux_succ (n : ℕ) (x : ℝ) :
    hermite (n + 1 + 1) x =
      2 * x * hermite (n + 1) x - 2 * ((n : ℝ) + 1) * hermite n x := by
  have h : hermite (n + 1 + 1) x =
      2 * x * hermite (n + 1) x - 2 * ((n + 1 : ℕ) : ℝ) * hermite n x := rfl
  rw [h]
  push_cast
  ring

/-- Christoffel-Darboux, off the diagonal. -/
lemma OMA.cd_ne (x y : ℝ) (hxy : x ≠ y) (n : ℕ) :
    (hermite (n + 1) x * hermite n y - hermite n x * hermite (n + 1) y) /
      (2 ^ (n + 1) * (n.factorial : ℝ) * (x - y)) =
    ∑ k ∈ Finset.range (n + 1),
      hermite k x * hermite k y / (2 ^ k * (k.factorial : ℝ)) := by
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, OMA.aux_zero, OMA.aux_one, Nat.factorial_zero,
      Nat.cast_one, pow_zero, pow_one, mul_one, one_mul]
    field_simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, OMA.aux_succ n x, OMA.aux_succ n y, Nat.factorial_succ]
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    generalize hermite (n + 1) x = a
    generalize hermite (n + 1) y = b
    generalize hermite n x = c
    generalize hermite n y = d
    push_cast
    field_simp
    ring

/-- Christoffel-Darboux, on the diagonal. -/
lemma OMA.cd_eq (x : ℝ) (n : ℕ) :
    (((n + 1 : ℕ) : ℝ) * hermite n x ^ 2 - (n : ℝ) * hermite (n - 1) x * hermite (n + 1) x) /
      (2 ^ n * (n.factorial : ℝ)) =
    ∑ k ∈ Finset.range (n + 1),
      hermite k x * hermite k x / (2 ^ k * (k.factorial : ℝ)) := by
  induction n with
  | zero =>
    simp [OMA.aux_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    rcases m with _ | k
    · have h2 : hermite (0 + 1 + 1) x = 4 * x ^ 2 - 2 := by
        rw [OMA.aux_succ 0 x, OMA.aux_one, OMA.aux_zero]
        push_cast
        ring
      rw [h2]
      simp only [zero_add, Nat.sub_self, OMA.aux_zero, OMA.aux_one, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, Nat.cast_zero, pow_zero, pow_one, mul_one, one_mul,
        zero_mul, sub_zero, Nat.reduceAdd, Nat.cast_ofNat]
      ring
    · have e1 : k + 1 + 1 - 1 = k + 1 := rfl
      have e2 : k + 1 - 1 = k := rfl
      rw [e1, e2, OMA.aux_succ (k + 1) x, OMA.aux_succ k x]
      simp only [Nat.factorial_succ]
      have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      generalize hermite (k + 1) x = a
      generalize hermite k x = b
      push_cast
      field_simp
      ring

/-- Abel summation. -/
lemma OMA.abel (a : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), t ^ n * a n =
      t ^ N * (∑ k ∈ Finset.range (N + 1), a k) +
        (1 - t) * ∑ n ∈ Finset.range N, t ^ n * ∑ k ∈ Finset.range (n + 1), a k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun n => t ^ n * ∑ k ∈ Finset.range (n + 1), a k),
      Finset.sum_range_succ a (N + 1)]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_401389.main := by
  intro N x y t
  have hb : ∀ n, boundary n x y =
      ∑ k ∈ Finset.range (n + 1),
        hermite k x * hermite k y / (2 ^ k * (k.factorial : ℝ)) := by
    intro n
    unfold boundary
    by_cases h : x = y
    · subst h
      rw [if_pos rfl]
      exact OMA.cd_eq x n
    · rw [if_neg h]
      exact OMA.cd_ne x y h n
  have key := OMA.abel
    (fun k => hermite k x * hermite k y / (2 ^ k * (k.factorial : ℝ))) t N
  simp only [hb]
  rw [← key]
  apply Finset.sum_congr rfl
  intro n _
  ring
