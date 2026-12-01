import OMAStatements.S_mo_335539
import Mathlib

private def step335539 (i : ℕ) (l : List ℤ) : List ℤ :=
  (List.range 10).map fun k => l.getD k 0 - if i ≤ k then l.getD (k - i) 0 else 0

private lemma step_getD_335539 (i : ℕ) (l : List ℤ) (k : ℕ) (hk : k < 10) :
    (step335539 i l).getD k 0 = l.getD k 0 - if i ≤ k then l.getD (k - i) 0 else 0 := by
  interval_cases k <;> rfl

private lemma mul_step_335539 (i : ℕ) (p : Polynomial ℤ) (l : List ℤ)
    (h : ∀ k < 10, p.coeff k = l.getD k 0) :
    ∀ k < 10, ((1 - Polynomial.X ^ i) * p).coeff k = (step335539 i l).getD k 0 := by
  intro k hk
  rw [step_getD_335539 i l k hk, sub_mul, one_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow_mul', h k hk]
  split_ifs with hik
  · rw [h (k - i) (by omega)]
  · rfl

private lemma mul_pow_335539 (m : ℕ) : ∀ (j : ℕ) (p : Polynomial ℤ) (l : List ℤ),
    (∀ k < 10, p.coeff k = l.getD k 0) →
    ∀ k < 10, (p * (1 - Polynomial.X ^ m) ^ j).coeff k = ((step335539 m)^[j] l).getD k 0 := by
  intro j
  induction j with
  | zero =>
    intro p l h k hk
    simpa using h k hk
  | succ j ih =>
    intro p l h k hk
    have e : p * (1 - Polynomial.X ^ m) ^ (j + 1) =
        (1 - Polynomial.X ^ m) * (p * (1 - Polynomial.X ^ m) ^ j) := by ring
    rw [e, Function.iterate_succ_apply']
    exact mul_step_335539 m _ _ (ih p l h) k hk

private lemma stage_335539 (n : ℕ) (l l' : List ℤ)
    (h : ∀ k < 10, (∏ i ∈ Finset.Icc 1 n, (1 - Polynomial.X ^ i) ^ i : Polynomial ℤ).coeff k =
      l.getD k 0)
    (hl : (step335539 (n + 1))^[n + 1] l = l') :
    ∀ k < 10, (∏ i ∈ Finset.Icc 1 (n + 1), (1 - Polynomial.X ^ i) ^ i : Polynomial ℤ).coeff k =
      l'.getD k 0 := by
  intro k hk
  rw [Finset.prod_Icc_succ_top (by omega), ← hl]
  exact mul_pow_335539 (n + 1) (n + 1) _ l h k hk

private lemma tail_335539 (m k : ℕ) (hmk : k < m) : ∀ (j : ℕ) (p : Polynomial ℤ),
    (p * (1 - Polynomial.X ^ m) ^ j).coeff k = p.coeff k := by
  intro j
  induction j with
  | zero =>
    intro p
    simp
  | succ j ih =>
    intro p
    have e : p * (1 - Polynomial.X ^ m) ^ (j + 1) =
        p * (1 - Polynomial.X ^ m) ^ j - p * (1 - Polynomial.X ^ m) ^ j * Polynomial.X ^ m := by
      ring
    rw [e, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow', if_neg (by omega), sub_zero, ih]

private lemma nine_335539 : ∀ k < 10,
    (∏ i ∈ Finset.Icc 1 9, (1 - Polynomial.X ^ i) ^ i : Polynomial ℤ).coeff k =
      ([1, -1, -2, -1, 0, 4, 4, 7, 3, -2] : List ℤ).getD k 0 := by
  have h0 : ∀ k < 10,
      (∏ i ∈ Finset.Icc 1 0, (1 - Polynomial.X ^ i) ^ i : Polynomial ℤ).coeff k =
        ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD k 0 := by
    intro k hk
    interval_cases k <;> simp [Polynomial.coeff_one]
  have h1 := stage_335539 0 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    [1, -1, 0, 0, 0, 0, 0, 0, 0, 0] h0 (by decide +kernel)
  have h2 := stage_335539 1 [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]
    [1, -1, -2, 2, 1, -1, 0, 0, 0, 0] h1 (by decide +kernel)
  have h3 := stage_335539 2 [1, -1, -2, 2, 1, -1, 0, 0, 0, 0]
    [1, -1, -2, -1, 4, 5, -3, -6, -3, 5] h2 (by decide +kernel)
  have h4 := stage_335539 3 [1, -1, -2, -1, 4, 5, -3, -6, -3, 5]
    [1, -1, -2, -1, 0, 9, 5, -2, -13, -21] h3 (by decide +kernel)
  have h5 := stage_335539 4 [1, -1, -2, -1, 0, 9, 5, -2, -13, -21]
    [1, -1, -2, -1, 0, 4, 10, 8, -8, -21] h4 (by decide +kernel)
  have h6 := stage_335539 5 [1, -1, -2, -1, 0, 4, 10, 8, -8, -21]
    [1, -1, -2, -1, 0, 4, 4, 14, 4, -15] h5 (by decide +kernel)
  have h7 := stage_335539 6 [1, -1, -2, -1, 0, 4, 4, 14, 4, -15]
    [1, -1, -2, -1, 0, 4, 4, 7, 11, -1] h6 (by decide +kernel)
  have h8 := stage_335539 7 [1, -1, -2, -1, 0, 4, 4, 7, 11, -1]
    [1, -1, -2, -1, 0, 4, 4, 7, 3, 7] h7 (by decide +kernel)
  have h9 := stage_335539 8 [1, -1, -2, -1, 0, 4, 4, 7, 3, 7]
    [1, -1, -2, -1, 0, 4, 4, 7, 3, -2] h8 (by decide +kernel)
  exact h9

theorem OMA.solution : type_of% @OMA.S_mo_335539.main := by
  intro N hN k hk
  have hN' : ∀ N, 9 ≤ N →
      (∏ i ∈ Finset.Icc 1 N, (1 - Polynomial.X ^ i) ^ i : Polynomial ℤ).coeff k =
        (∏ i ∈ Finset.Icc 1 9, (1 - Polynomial.X ^ i) ^ i : Polynomial ℤ).coeff k := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [Finset.prod_Icc_succ_top (by omega), tail_335539 (N + 1) k (by omega), ih]
  rw [hN' N hN, nine_335539 k (by omega)]
  rfl
