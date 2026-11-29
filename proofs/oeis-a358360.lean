import OMAStatements.S_oeis_a358360
import Mathlib

namespace OMA.S_oeis_a358360.Proof

open Finset

/-!
We prove all five conjectures of Ridouane Oudra (May 2026) on OEIS A358360,
the 3-adic valuation `a(n) = v_3(D(n))` of the central Delannoy numbers
`D(n) = ∑_{k=0}^n C(n, k)^2 * 2^k`.

1. Zeilberger creative telescoping proves `(n+2) D(n+2) - 3(2n+3) D(n+1) + (n+1) D(n) = 0`.
   Comparing with the term-by-term Legendre polynomial recurrence yields the exact identity
   `2^n * D(n) = ∑_{k=0}^{⌊n/2⌋} (-1)^k * C(n, k) * C(2n - 2k, n) * 3^(n - 2k)`.
2. Let `oudra(n) := ∑_{k=0}^n (⌊n / 3^k⌋ % 2)`. Using Legendre's formula `padicValNat_factorial`
   and a single-level floor inequality at every power `3^j`, the final term `k = ⌊n/2⌋` has
   3-adic valuation exactly `oudra(n)` while every earlier term `k < ⌊n/2⌋` has 3-adic
   valuation strictly greater than `oudra(n)`. Since `gcd(3, 2^n) = 1`, `v_3(D(n)) = oudra(n)`.
3. From `a(n) = oudra(n)`, all five identities follow directly:
   - Base-3 carry analysis from `n` to `n + 1` gives `oudra(n+1) - oudra(n) = (-1)^n * v_3(3(n+1))`.
   - `a(2n) = oudra(2n) = v_3(C(2n, n)) = A000989(n)`.
   - Strong induction gives `A254046(n+1) = 1 + v_3(2n+1)`, yielding `a(2n+1) = A000989(n) + A254046(n+1)`.
   - Lifting-the-exponent for `p = 3` gives `v_3(2^m - 1) = 0` for odd `m` and `1 + v_3(m)` for
     even `m ≥ 2`, yielding `a(n) = A000989((n+1)/2) + A168570(n+1)`.
-/

/-! ### Part 1: Zeilberger Recurrence for `D(n)` and Legendre Polynomial Identity -/

private def F (n k : ℕ) : ℚ :=
  ((n.choose k : ℚ)) ^ 2 * (2 : ℚ) ^ k

private lemma D_eq_sum_F (n : ℕ) : (D n : ℚ) = ∑ k ∈ Finset.range (n + 1), F n k := by
  unfold D F; push_cast; rfl

private lemma F_eq_zero_of_lt {n k : ℕ} (h : n < k) : F n k = 0 := by
  simp [F, Nat.choose_eq_zero_of_lt h]

private lemma D_eq_sum_F_extend (n M : ℕ) (hM : n + 1 ≤ M) :
    (D n : ℚ) = ∑ k ∈ Finset.range M, F n k := by
  rw [D_eq_sum_F]
  refine Finset.sum_subset (Finset.range_mono hM) ?_
  intro k _ hkn
  rw [Finset.mem_range] at hkn
  exact F_eq_zero_of_lt (by omega)

private lemma choose_step_nat (m k : ℕ) (h : k ≤ m) :
    (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
  have h1 : (m + 1).choose k = (m + 1).choose (m + 1 - k) :=
    (Nat.choose_symm (by omega)).symm
  have h2 : m.choose k = m.choose (m - k) := (Nat.choose_symm h).symm
  have h3 : m + 1 - k = (m - k) + 1 := by omega
  rw [h1, h2, h3]
  have h4 := Nat.add_one_mul_choose_eq m (m - k)
  linarith

private lemma choose_step_q (m k : ℕ) :
    ((m : ℚ) + 1) * (m.choose k : ℚ) = ((m : ℚ) + 1 - (k : ℚ)) * ((m + 1).choose k : ℚ) := by
  by_cases h : k ≤ m
  · have hnat := choose_step_nat m k h
    have hq := congrArg (Nat.cast (R := ℚ)) hnat
    have hle : k ≤ m + 1 := by omega
    push_cast [Nat.cast_sub hle] at hq
    linarith
  · by_cases h2 : k = m + 1
    · subst h2
      rw [Nat.choose_eq_zero_of_lt (by omega : m < m + 1)]
      push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < k),
          Nat.choose_eq_zero_of_lt (by omega : m + 1 < k)]
      simp

private lemma choose_succ_k_q (m k : ℕ) :
    ((k : ℚ) + 1) * (m.choose (k + 1) : ℚ) = ((m : ℚ) - (k : ℚ)) * (m.choose k : ℚ) := by
  by_cases h : k ≤ m
  · have hnat := Nat.choose_succ_right_eq m k
    have hq := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast [Nat.cast_sub h] at hq
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < k),
        Nat.choose_eq_zero_of_lt (by omega : m < k + 1)]
    simp

private lemma F_shift_n (m k : ℕ) :
    ((m : ℚ) + 1) ^ 2 * F m k = ((m : ℚ) + 1 - (k : ℚ)) ^ 2 * F (m + 1) k := by
  unfold F
  have hc := choose_step_q m k
  have hc2 : ((m : ℚ) + 1) ^ 2 * (m.choose k : ℚ) ^ 2 =
      ((m : ℚ) + 1 - (k : ℚ)) ^ 2 * ((m + 1).choose k : ℚ) ^ 2 := by
    linear_combination (((m : ℚ) + 1) * (m.choose k : ℚ) + ((m : ℚ) + 1 - k) * ((m + 1).choose k : ℚ)) * hc
  linear_combination (2 : ℚ) ^ k * hc2

private lemma F_shift_k (m k : ℕ) :
    ((k : ℚ) + 1) ^ 2 * F m (k + 1) = 2 * ((m : ℚ) - (k : ℚ)) ^ 2 * F m k := by
  unfold F
  have hc := choose_succ_k_q m k
  have hc2 : ((k : ℚ) + 1) ^ 2 * (m.choose (k + 1) : ℚ) ^ 2 =
      ((m : ℚ) - (k : ℚ)) ^ 2 * (m.choose k : ℚ) ^ 2 := by
    linear_combination (((k : ℚ) + 1) * (m.choose (k + 1) : ℚ) + ((m : ℚ) - k) * (m.choose k : ℚ)) * hc
  rw [pow_succ]
  linear_combination 2 * (2 : ℚ) ^ k * hc2

private def Gcert (n k : ℕ) : ℚ :=
  ((k : ℚ) ^ 2 - 2 * (k : ℚ) - 2 * (n : ℚ) ^ 2 - 5 * (n : ℚ) - 2) * (k : ℚ) ^ 2 /
    (((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 1)) * F (n + 2) k

private lemma Gcert_zero (n : ℕ) : Gcert n 0 = 0 := by simp [Gcert]

private lemma Gcert_top (n : ℕ) : Gcert n (n + 3) = 0 := by
  simp [Gcert, F_eq_zero_of_lt (by omega : n + 2 < n + 3)]

private lemma zeilberger_D_step (n k : ℕ) :
    ((n : ℚ) + 2) * F (n + 2) k - 3 * (2 * (n : ℚ) + 3) * F (n + 1) k +
      ((n : ℚ) + 1) * F n k =
    Gcert n (k + 1) - Gcert n k := by
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have hF1 : F (n + 1) k = ((n : ℚ) + 2 - k) ^ 2 / ((n : ℚ) + 2) ^ 2 * F (n + 2) k := by
    have h := F_shift_n (n + 1) k
    push_cast at h
    have h' : ((n : ℚ) + 2) ^ 2 * F (n + 1) k = ((n : ℚ) + 2 - k) ^ 2 * F (n + 2) k := by linarith
    field_simp [hn2]; linarith
  have hF0 : F n k = ((n : ℚ) + 2 - k) ^ 2 * ((n : ℚ) + 1 - k) ^ 2 /
      (((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 1) ^ 2) * F (n + 2) k := by
    have h := F_shift_n n k
    rw [hF1] at h
    field_simp [hn1, hn2] at h ⊢
    linarith
  have hGk1 : Gcert n (k + 1) =
      (((k : ℚ) + 1) ^ 2 - 2 * ((k : ℚ) + 1) - 2 * (n : ℚ) ^ 2 - 5 * (n : ℚ) - 2) *
        (2 * ((n : ℚ) + 2 - k) ^ 2) / (((n : ℚ) + 2) ^ 2 * ((n : ℚ) + 1)) * F (n + 2) k := by
    unfold Gcert
    have hfk := F_shift_k (n + 2) k
    push_cast at hfk ⊢
    have hfk' : ((k : ℚ) + 1) ^ 2 * F (n + 2) (k + 1) = 2 * ((n : ℚ) + 2 - k) ^ 2 * F (n + 2) k := by
      linarith
    field_simp [hn1, hn2]
    linear_combination (((k : ℚ) + 1) ^ 2 - 2 * ((k : ℚ) + 1) - 2 * (n : ℚ) ^ 2 - 5 * (n : ℚ) - 2) * hfk'
  rw [hF1, hF0, hGk1]
  unfold Gcert
  field_simp [hn1, hn2]
  ring

private lemma D_rec (n : ℕ) :
    ((n : ℚ) + 2) * (D (n + 2) : ℚ) - 3 * (2 * (n : ℚ) + 3) * (D (n + 1) : ℚ) +
      ((n : ℚ) + 1) * (D n : ℚ) = 0 := by
  rw [D_eq_sum_F_extend (n + 2) (n + 3) (by omega),
      D_eq_sum_F_extend (n + 1) (n + 3) (by omega),
      D_eq_sum_F_extend n (n + 3) (by omega)]
  have hsum :
      ((n : ℚ) + 2) * (∑ k ∈ Finset.range (n + 3), F (n + 2) k) -
        3 * (2 * (n : ℚ) + 3) * (∑ k ∈ Finset.range (n + 3), F (n + 1) k) +
        ((n : ℚ) + 1) * (∑ k ∈ Finset.range (n + 3), F n k) =
      ∑ k ∈ Finset.range (n + 3), (Gcert n (k + 1) - Gcert n k) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => zeilberger_D_step n k
  rw [hsum, Finset.sum_range_sub (Gcert n) (n + 3), Gcert_top, Gcert_zero, sub_self]

/-- The `k`-th term of the Legendre sum for `2^n * D(n)`. -/
private def Lterm (n k : ℕ) : ℕ :=
  n.choose k * (2 * n - 2 * k).choose n * 3 ^ (n - 2 * k)

private def R (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (-1 : ℤ) ^ k * (Lterm n k : ℤ)

private def Tq (n k : ℕ) : ℚ :=
  if 2 * k ≤ n then (-1 : ℚ) ^ k * (Lterm n k : ℚ) else 0

private lemma R_eq_sum_Tq (n M : ℕ) (hM : n / 2 + 1 ≤ M) :
    (R n : ℚ) = ∑ k ∈ Finset.range M, Tq n k := by
  unfold R
  push_cast
  have h1 : ∑ k ∈ Finset.range (n / 2 + 1), (-1 : ℚ) ^ k * (Lterm n k : ℚ) =
      ∑ k ∈ Finset.range (n / 2 + 1), Tq n k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
    simp [Tq, hk']
  rw [h1]
  refine Finset.sum_subset (Finset.range_mono hM) ?_
  intro k _ hkn
  rw [Finset.mem_range] at hkn
  simp [Tq, show ¬ 2 * k ≤ n by omega]

private lemma choose_L_identity (n k : ℕ) (hk : 2 * k ≤ n + 2) :
    ((n : ℚ) + 2) * (((n + 2).choose k : ℚ) * ((2 * (n + 2) - 2 * k).choose (n + 2) : ℚ)) -
      2 * (2 * (n : ℚ) + 3) * (((n + 1).choose k : ℚ) * ((2 * (n + 1) - 2 * k).choose (n + 1) : ℚ)) -
      4 * ((n : ℚ) + 1) * (if k = 0 then (0 : ℚ) else
        (n.choose (k - 1) : ℚ) * ((2 * n - 2 * (k - 1)).choose n : ℚ)) = 0 := by
  -- Clear factorials using `choose_mul_factorial_mul_factorial`!
  -- Multiply by `k! * (n + 2 - k)! * (n + 2 - 2k)!`:
  -- Wait: use direct rational factorial identity!
  have hfac : ∀ a b : ℕ, b ≤ a → (a.choose b : ℚ) = (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) := by
    intro a b hab
    have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hab)
    push_cast at h
    have hd : (b.factorial : ℚ) * ((a - b).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hd]; linarith
  have hsub_eq : 2 * (n + 2) - 2 * k - (n + 2) = n + 2 - 2 * k := by omega
  have h1 : ((n + 2).choose k : ℚ) * ((2 * (n + 2) - 2 * k).choose (n + 2) : ℚ) =
      ((2 * n + 4 - 2 * k).factorial : ℚ) /
        ((k.factorial : ℚ) * ((n + 2 - k).factorial : ℚ) * ((n + 2 - 2 * k).factorial : ℚ)) := by
    rw [hfac (n + 2) k (by omega), hfac (2 * (n + 2) - 2 * k) (n + 2) (by omega), hsub_eq,
        show 2 * (n + 2) - 2 * k = 2 * n + 4 - 2 * k by omega]
    have hne : ((n + 2).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hne]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.choose_zero_right, Nat.mul_zero, Nat.sub_zero, Nat.cast_one, one_mul, ↓reduceIte]
    rw [hfac (2 * (n + 2)) (n + 2) (by omega), hfac (2 * (n + 1)) (n + 1) (by omega)]
    rw [show 2 * (n + 2) - (n + 2) = n + 2 by omega, show 2 * (n + 1) - (n + 1) = n + 1 by omega,
        show 2 * (n + 2) = (2 * n + 3) + 1 by omega, Nat.factorial_succ,
        show 2 * n + 3 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * (n + 1) = 2 * n + 2 by omega, Nat.factorial_succ (n + 1)]
    have hne1 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    have hne2 : ((n : ℚ) + 2) ≠ 0 := by positivity
    push_cast; field_simp [hne1, hne2]; ring
  · by_cases htop : 2 * k = n + 2
    · -- Top boundary: 2k = n + 2, so 2*(n+1) - 2*k = n < n+1 (middle choose = 0!)
      have hmid : (2 * (n + 1) - 2 * k).choose (n + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hmid, Nat.cast_zero, mul_zero, mul_zero, sub_zero, if_neg hk0]
      have h1' : (2 * (n + 2) - 2 * k).choose (n + 2) = 1 := by
        rw [show 2 * (n + 2) - 2 * k = n + 2 by omega, Nat.choose_self]
      have h3' : (2 * n - 2 * (k - 1)).choose n = 1 := by
        rw [show 2 * n - 2 * (k - 1) = n by omega, Nat.choose_self]
      rw [h1', h3', Nat.cast_one, mul_one, mul_one]
      rw [hfac (n + 2) k (by omega), hfac n (k - 1) (by omega)]
      have heq1 : n + 2 - k = k := by omega
      have heq2 : n - (k - 1) = k - 1 := by omega
      rw [heq1, heq2, show k = (k - 1) + 1 by omega, Nat.factorial_succ (k - 1),
          Nat.factorial_succ (n + 1), Nat.factorial_succ n]
      have hk_cast : ((k - 1 : ℕ) : ℚ) + 1 = ((n : ℚ) + 2) / 2 := by
        have : 2 * ((k - 1) + 1) = n + 2 := by omega
        have hq := congrArg (Nat.cast (R := ℚ)) this
        push_cast at hq; linarith
      have hne : (((k - 1).factorial : ℚ)) ≠ 0 := by positivity
      have hne2 : ((k - 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      rw [hk_cast]
      field_simp [hne, hne2]; ring
    · -- General interior case: 1 ≤ k and 2*k ≤ n + 1
      rw [if_neg hk0, h1]
      have h2 : ((n + 1).choose k : ℚ) * ((2 * (n + 1) - 2 * k).choose (n + 1) : ℚ) =
          ((2 * n + 2 - 2 * k).factorial : ℚ) /
            ((k.factorial : ℚ) * ((n + 1 - k).factorial : ℚ) * ((n + 1 - 2 * k).factorial : ℚ)) := by
        rw [hfac (n + 1) k (by omega), hfac (2 * (n + 1) - 2 * k) (n + 1) (by omega),
            show 2 * (n + 1) - 2 * k - (n + 1) = n + 1 - 2 * k by omega,
            show 2 * (n + 1) - 2 * k = 2 * n + 2 - 2 * k by omega]
        have hne : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
        field_simp [hne]
      have h3 : (n.choose (k - 1) : ℚ) * ((2 * n - 2 * (k - 1)).choose n : ℚ) =
          ((2 * n + 2 - 2 * k).factorial : ℚ) /
            (((k - 1).factorial : ℚ) * ((n + 1 - k).factorial : ℚ) * ((n + 2 - 2 * k).factorial : ℚ)) := by
        rw [hfac n (k - 1) (by omega), hfac (2 * n - 2 * (k - 1)) n (by omega),
            show n - (k - 1) = n + 1 - k by omega,
            show 2 * n - 2 * (k - 1) - n = n + 2 - 2 * k by omega,
            show 2 * n - 2 * (k - 1) = 2 * n + 2 - 2 * k by omega]
        have hne : (n.factorial : ℚ) ≠ 0 := by positivity
        field_simp [hne]
      rw [h2, h3]
      -- Express all factorials in terms of (2n+2-2k)!, (k-1)!, (n+1-k)!, (n+1-2k)!
      have hfA : ((2 * n + 4 - 2 * k).factorial : ℚ) =
          (2 * (n : ℚ) + 4 - 2 * k) * (2 * (n : ℚ) + 3 - 2 * k) * ((2 * n + 2 - 2 * k).factorial : ℚ) := by
        rw [show 2 * n + 4 - 2 * k = (2 * n + 3 - 2 * k) + 1 by omega, Nat.factorial_succ,
            show 2 * n + 3 - 2 * k = (2 * n + 2 - 2 * k) + 1 by omega, Nat.factorial_succ]
        push_cast [Nat.cast_sub (by omega : 2 * k ≤ 2 * n + 2)]; ring
      have hfB : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
      have hfC : ((n + 2 - k).factorial : ℚ) = ((n : ℚ) + 2 - k) * ((n + 1 - k).factorial : ℚ) := by
        rw [show n + 2 - k = (n + 1 - k) + 1 by omega, Nat.factorial_succ]
        push_cast [Nat.cast_sub (by omega : k ≤ n + 1)]; ring
      have hfD : ((n + 2 - 2 * k).factorial : ℚ) = ((n : ℚ) + 2 - 2 * k) * ((n + 1 - 2 * k).factorial : ℚ) := by
        rw [show n + 2 - 2 * k = (n + 1 - 2 * k) + 1 by omega, Nat.factorial_succ]
        push_cast [Nat.cast_sub (by omega : 2 * k ≤ n + 1)]; ring
      rw [hfA, hfB, hfC, hfD]
      have hd1 : (k : ℚ) ≠ 0 := by exact_mod_cast hk0
      have hd2 : ((k - 1).factorial : ℚ) ≠ 0 := by positivity
      have hd3 : ((n + 1 - k).factorial : ℚ) ≠ 0 := by positivity
      have hd4 : ((n + 1 - 2 * k).factorial : ℚ) ≠ 0 := by positivity
      have hd5 : (n : ℚ) + 2 - k ≠ 0 := by
        have : (k : ℚ) ≤ (n : ℚ) + 1 := by exact_mod_cast (by omega : k ≤ n + 1)
        linarith
      have hd6 : (n : ℚ) + 2 - 2 * k ≠ 0 := by
        have : 2 * (k : ℚ) ≤ (n : ℚ) + 1 := by exact_mod_cast (by omega : 2 * k ≤ n + 1)
        linarith
      field_simp [hd1, hd2, hd3, hd4, hd5, hd6]
      ring

private lemma Tq_step (n k : ℕ) :
    ((n : ℚ) + 2) * Tq (n + 2) k - 6 * (2 * (n : ℚ) + 3) * Tq (n + 1) k +
      4 * ((n : ℚ) + 1) * (if k = 0 then 0 else Tq n (k - 1)) = 0 := by
  by_cases hk : 2 * k ≤ n + 2
  · have hid := choose_L_identity n k hk
    have hpow : ∀ (hk1 : 2 * k ≤ n + 1), (3 : ℚ) ^ (n + 2 - 2 * k) = 3 * (3 : ℚ) ^ (n + 1 - 2 * k) := by
      intro hk1
      rw [show n + 2 - 2 * k = (n + 1 - 2 * k) + 1 by omega, pow_succ']
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Tq, Lterm, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, mul_zero,
        add_zero, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      simp only [Nat.choose_zero_right, Nat.mul_zero, Nat.sub_zero, Nat.cast_one, one_mul,
        ↓reduceIte] at hid
      rw [Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul,
          pow_succ (3 : ℚ) (n + 1)]
      linear_combination 3 * (3 : ℚ) ^ (n + 1) * hid
    · by_cases hk1 : 2 * k ≤ n + 1
      · have hk_prev : 2 * (k - 1) ≤ n := by omega
        simp only [Tq, Lterm, if_pos hk, if_pos hk1, if_neg hk0, if_pos hk_prev,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [show n - 2 * (k - 1) = n + 2 - 2 * k by omega,
            show (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k - 1)) by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]; ring,
            hpow hk1]
        rw [if_neg hk0] at hid
        linear_combination -((-1 : ℚ) ^ (k - 1) * (3 : ℚ) ^ (n + 1 - 2 * k) * 3) * hid
      · -- 2*k = n + 2
        have htop : 2 * k = n + 2 := by omega
        have hk_prev : 2 * (k - 1) ≤ n := by omega
        simp only [Tq, Lterm, if_pos hk, if_neg hk1, if_neg hk0, if_pos hk_prev,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_zero, sub_zero]
        rw [show n + 2 - 2 * k = 0 by omega, show n - 2 * (k - 1) = 0 by omega, pow_zero, mul_one,
            mul_one, show (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k - 1)) by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]; ring]
        have hmid0 : (2 * (n + 1) - 2 * k).choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [if_neg hk0, hmid0, Nat.cast_zero, mul_zero, mul_zero, sub_zero] at hid
        linear_combination -((-1 : ℚ) ^ (k - 1)) * hid
  · have h1 : ¬ 2 * k ≤ n + 1 := by omega
    have h2 : ¬ 2 * (k - 1) ≤ n := by omega
    simp [Tq, hk, h1, h2]

private lemma R_rec (n : ℕ) :
    ((n : ℚ) + 2) * (R (n + 2) : ℚ) - 6 * (2 * (n : ℚ) + 3) * (R (n + 1) : ℚ) +
      4 * ((n : ℚ) + 1) * (R n : ℚ) = 0 := by
  have hM : (n + 2) / 2 + 1 ≤ n + 3 := by omega
  rw [R_eq_sum_Tq (n + 2) (n + 3) (by omega),
      R_eq_sum_Tq (n + 1) (n + 3) (by omega),
      R_eq_sum_Tq n (n + 2) (by omega)]
  have hshift : ∑ k ∈ Finset.range (n + 2), Tq n k =
      ∑ k ∈ Finset.range (n + 3), (if k = 0 then (0 : ℚ) else Tq n (k - 1)) := by
    symm
    rw [Finset.sum_range_succ']
    simp
  rw [hshift]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun k _ => Tq_step n k

private lemma two_pow_mul_D_eq_R (n : ℕ) : (2 : ℤ) ^ n * (D n : ℤ) = R n := by
  suffices h : ∀ m : ℕ, (2 : ℚ) ^ m * (D m : ℚ) = (R m : ℚ) ∧
      (2 : ℚ) ^ (m + 1) * (D (m + 1) : ℚ) = (R (m + 1) : ℚ) by
    exact_mod_cast (h n).1
  intro m
  induction m with
  | zero =>
    constructor <;> norm_num [D, R, Lterm, Finset.sum_range_succ, Nat.choose]
  | succ m ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, ?_⟩
    have hD := D_rec m
    have hR := R_rec m
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    have hmul : ((m : ℚ) + 2) * ((2 : ℚ) ^ (m + 2) * (D (m + 2) : ℚ) - (R (m + 2) : ℚ)) = 0 := by
      have hp1 : (2 : ℚ) ^ (m + 2) = 2 * (2 : ℚ) ^ (m + 1) := by rw [pow_succ']
      have hp2 : (2 : ℚ) ^ (m + 2) = 4 * (2 : ℚ) ^ m := by
        rw [show m + 2 = m + 1 + 1 by omega, pow_succ', pow_succ']; ring
      linear_combination (2 : ℚ) ^ (m + 2) * hD - hR +
        6 * (2 * (m : ℚ) + 3) * ih1 - 4 * ((m : ℚ) + 1) * ih0 +
        (3 * (2 * (m : ℚ) + 3) * (D (m + 1) : ℚ)) * hp1 -
        (((m : ℚ) + 1) * (D m : ℚ)) * hp2
    have := mul_eq_zero.mp hmul
    rcases this with h0 | h0
    · exact (hm2 h0).elim
    · linarith

/-! ### Part 2: 3-adic Valuation `a(n) = oudra(n)` via Legendre's Formula -/

private def oudra (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n / 3 ^ k) % 2

private lemma pow_three_gt (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]; omega

private lemma oudra_eq_sum_of_lt {n b : ℕ} (hb : n < 3 ^ b) :
    oudra n = ∑ k ∈ Finset.range b, (n / 3 ^ k) % 2 := by
  unfold oudra
  by_cases h : b ≤ n + 1
  · refine (Finset.sum_subset (Finset.range_mono h) ?_).symm
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    have hlt : n < 3 ^ k := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hk)
    rw [Nat.div_eq_of_lt hlt]; simp
  · refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    have hlt : n < 3 ^ k := lt_of_lt_of_le (pow_three_gt n) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt hlt]; simp

private lemma log3_lt_of_lt_pow {n b : ℕ} (hb : 0 < b) (h : n < 3 ^ b) :
    Nat.log 3 n < b := by
  by_cases h0 : n = 0
  · subst h0; simpa using hb
  · exact (Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr h

private lemma v3_factorial_lt_half (m : ℕ) (hm : 1 ≤ m) :
    2 * padicValNat 3 m.factorial < m := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hb : Nat.log 3 m < m := log3_lt_of_lt_pow (by omega) (pow_three_gt m)
  rw [padicValNat_factorial hb]
  -- Prove by induction on b: 2 * (∑ i ∈ Ico 1 b, m / 3^i) * 3^(b-1) ≤ m * (3^(b-1) - 1)
  have hsum : ∀ b : ℕ, 1 ≤ b →
      2 * (∑ i ∈ Finset.Ico 1 b, m / 3 ^ i) * 3 ^ (b - 1) ≤ m * (3 ^ (b - 1) - 1) := by
    intro b hb1
    induction b with
    | zero => omega
    | succ b ih =>
      cases b with
      | zero => simp
      | succ b =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ b + 1), Nat.add_sub_cancel]
        have hih := ih (by omega)
        rw [Nat.add_sub_cancel] at hih
        have hdiv : (m / 3 ^ (b + 1)) * 3 ^ (b + 1) ≤ m := Nat.div_mul_le_self m (3 ^ (b + 1))
        have hpow : (3 : ℤ) ^ (b + 1) = 3 * (3 : ℤ) ^ b := by rw [pow_succ']
        have h1 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by norm_num)
        have h2 : 1 ≤ 3 ^ (b + 1) := Nat.one_le_pow (b + 1) 3 (by norm_num)
        zify [h1, h2] at hih hdiv ⊢
        nlinarith [hpow]
  have h1 := hsum m hm
  have hpow_pos : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow (m - 1) 3 (by norm_num)
  zify [hpow_pos] at h1 ⊢
  nlinarith

private lemma v3_choose_mul (n k : ℕ) (hk : k ≤ n) :
    padicValNat 3 (n.choose k) + padicValNat 3 k.factorial + padicValNat 3 (n - k).factorial =
      padicValNat 3 n.factorial := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have hc : n.choose k ≠ 0 := Nat.choose_ne_zero hk
  have h1 : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have h2 : (n - k).factorial ≠ 0 := Nat.factorial_ne_zero (n - k)
  rw [← h, padicValNat.mul (mul_ne_zero hc h1) h2, padicValNat.mul hc h1]

private lemma v3_Lterm_eq (n k : ℕ) (hk : 2 * k ≤ n) :
    padicValNat 3 (Lterm n k) + padicValNat 3 k.factorial + padicValNat 3 (n - k).factorial +
        padicValNat 3 (n - 2 * k).factorial =
      (n - 2 * k) + padicValNat 3 (2 * n - 2 * k).factorial := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  unfold Lterm
  have hc1 : n.choose k ≠ 0 := Nat.choose_ne_zero (by omega)
  have hc2 : (2 * n - 2 * k).choose n ≠ 0 := Nat.choose_ne_zero (by omega)
  have hp3 : (3 : ℕ) ^ (n - 2 * k) ≠ 0 := by positivity
  rw [padicValNat.mul (mul_ne_zero hc1 hc2) hp3, padicValNat.mul hc1 hc2,
      padicValNat.prime_pow]
  have h1 := v3_choose_mul n k (by omega)
  have h2 := v3_choose_mul (2 * n - 2 * k) n (by omega)
  rw [show 2 * n - 2 * k - n = n - 2 * k by omega] at h2
  omega

private lemma v3_centralBinom_eq_oudra (m : ℕ) :
    padicValNat 3 ((2 * m).choose m) = oudra (2 * m) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h1 := v3_choose_mul (2 * m) m (by omega)
  rw [show 2 * m - m = m by omega] at h1
  set b : ℕ := 2 * m + 1
  have hb1 : 2 * m < 3 ^ b := lt_of_lt_of_le (pow_three_gt (2 * m)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb2 : m < 3 ^ b := lt_of_le_of_lt (by omega) hb1
  rw [padicValNat_factorial (log3_lt_of_lt_pow (by omega) hb1),
      padicValNat_factorial (log3_lt_of_lt_pow (by omega) hb2)] at h1
  rw [oudra_eq_sum_of_lt hb1]
  have h0 : (2 * m / 3 ^ 0) % 2 = 0 := by simp
  have hsplit : ∑ k ∈ Finset.range b, (2 * m / 3 ^ k) % 2 =
      ∑ k ∈ Finset.Ico 1 b, (2 * m / 3 ^ k) % 2 := by
    have hr : Finset.range b = insert 0 (Finset.Ico 1 b) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp), h0, zero_add]
  rw [hsplit]
  have hterm : ∀ k ∈ Finset.Ico 1 b,
      2 * (m / 3 ^ k) + (2 * m / 3 ^ k) % 2 = 2 * m / 3 ^ k := by
    intro k _
    have hq : 2 * m / 3 ^ k / 2 = m / 3 ^ k := by
      rw [Nat.div_div_eq_div_mul, mul_comm (3 ^ k) 2, ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel_left m (by norm_num)]
    have hmod := Nat.div_add_mod (2 * m / 3 ^ k) 2
    omega
  have hsum : 2 * (∑ k ∈ Finset.Ico 1 b, m / 3 ^ k) + ∑ k ∈ Finset.Ico 1 b, (2 * m / 3 ^ k) % 2 =
      ∑ k ∈ Finset.Ico 1 b, 2 * m / 3 ^ k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  omega

private lemma v3_succ_add_oudra_even (m : ℕ) :
    padicValNat 3 (m + 1) + oudra (2 * m + 2) + 1 = oudra (2 * m + 1) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set b : ℕ := 2 * m + 3
  have hb1 : 2 * m + 2 < 3 ^ b := lt_of_lt_of_le (pow_three_gt (2 * m + 2)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb2 : 2 * m + 1 < 3 ^ b := lt_of_lt_of_le (by omega) (le_of_lt hb1)
  rw [oudra_eq_sum_of_lt hb1, oudra_eq_sum_of_lt hb2]
  have h0a : ((2 * m + 2) / 3 ^ 0) % 2 = 0 := by simp
  have h0b : ((2 * m + 1) / 3 ^ 0) % 2 = 1 := by simp
  have hr : Finset.range b = insert 0 (Finset.Ico 1 b) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hr, Finset.sum_insert (by simp), Finset.sum_insert (by simp), h0a, h0b, zero_add]
  set v : ℕ := padicValNat 3 (m + 1)
  have hvb : v < b := by
    have h3v : 3 ^ v ≤ m + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hlt : 3 ^ v < 3 ^ b := lt_of_le_of_lt (by omega) hb1
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp hlt
  have hpoint : ∀ k ∈ Finset.Ico 1 b,
      ((2 * m + 1) / 3 ^ k) % 2 = ((2 * m + 2) / 3 ^ k) % 2 + if k ≤ v then 1 else 0 := by
    intro k hk
    by_cases hkv : k ≤ v
    · rw [if_pos hkv]
      have hdvd : 3 ^ k ∣ m + 1 := dvd_trans (Nat.pow_dvd_pow 3 hkv) pow_padicValNat_dvd
      rcases hdvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hq
      have h3pos : 0 < 3 ^ k := by positivity
      have h2m2 : 2 * m + 2 = 3 ^ k * (2 * q) := by linarith
      have hd1 : (2 * m + 2) / 3 ^ k = 2 * q := by
        rw [h2m2, Nat.mul_div_cancel_left _ h3pos]
      have hd2 : (2 * m + 1) / 3 ^ k = 2 * q - 1 := by
        have h1 : (2 * q - 1) * 3 ^ k ≤ 2 * m + 1 := by
          have : (2 * q - 1) * 3 ^ k + 3 ^ k = 2 * q * 3 ^ k := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
          nlinarith
        have h2 : 2 * m + 1 < (2 * q - 1 + 1) * 3 ^ k := by
          rw [Nat.sub_add_cancel (by omega)]; nlinarith
        exact Nat.div_eq_of_lt_le h1 h2
      rw [hd1, hd2]; omega
    · rw [if_neg hkv, add_zero]
      have hndvd : ¬ 3 ^ k ∣ m + 1 := by
        intro hd
        have hle : k ≤ v := (padicValNat_dvd_iff_le (by omega : m + 1 ≠ 0)).mp hd
        omega
      have hndvd2 : ¬ 3 ^ k ∣ 2 * m + 2 := by
        intro hd
        have hcop : Nat.Coprime (3 ^ k) 2 := (by decide : Nat.Coprime 3 2).pow_left k
        exact hndvd (hcop.dvd_of_dvd_mul_left (show 3 ^ k ∣ 2 * (m + 1) by
          rwa [show 2 * (m + 1) = 2 * m + 2 by omega]))
      have hmod_ne : (2 * m + 2) % 3 ^ k ≠ 0 := fun h => hndvd2 (Nat.dvd_of_mod_eq_zero h)
      have hdiv_eq : (2 * m + 1) / 3 ^ k = (2 * m + 2) / 3 ^ k := by
        set q := (2 * m + 2) / 3 ^ k
        have hmod : 3 ^ k * q + (2 * m + 2) % 3 ^ k = 2 * m + 2 := Nat.div_add_mod (2 * m + 2) (3 ^ k)
        have hlt := Nat.mod_lt (2 * m + 2) (by positivity : 0 < 3 ^ k)
        have hmod_pos : 1 ≤ (2 * m + 2) % 3 ^ k := Nat.pos_of_ne_zero hmod_ne
        have hcomm : q * 3 ^ k = 3 ^ k * q := Nat.mul_comm _ _
        exact Nat.div_eq_of_lt_le (by linarith) (by rw [Nat.add_one_mul]; linarith)
      rw [hdiv_eq]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
  have hsum_ite : (∑ k ∈ Finset.Ico 1 b, if k ≤ v then 1 else 0) = v := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Ico 1 b).filter (fun k => k ≤ v) = Finset.Ico 1 (v + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt]; simp
  rw [hsum_ite]; omega

private lemma v3_lead_eq_oudra (n : ℕ) : padicValNat 3 (Lterm n (n / 2)) = oudra n := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, show 2 * m / 2 = m by omega]
    unfold Lterm
    rw [show 2 * (2 * m) - 2 * m = 2 * m by omega, show 2 * m - 2 * m = 0 by omega,
        Nat.choose_self, pow_zero, mul_one, mul_one]
    exact v3_centralBinom_eq_oudra m
  · rw [show (2 * m + 1) / 2 = m by omega]
    unfold Lterm
    rw [show 2 * (2 * m + 1) - 2 * m = 2 * m + 2 by omega,
        show 2 * m + 1 - 2 * m = 1 by omega, pow_one]
    have hch : (2 * m + 1).choose m * (2 * m + 2).choose (2 * m + 1) =
        (m + 1) * (2 * m + 2).choose (m + 1) := by
      have h1 : (2 * m + 2).choose (2 * m + 1) = 2 * m + 2 := by
        rw [Nat.choose_succ_self_right]
      have h2 : (m + 1) * (2 * m + 2).choose (m + 1) = (2 * m + 2) * (2 * m + 1).choose m := by
        have := Nat.add_one_mul_choose_eq (2 * m + 1) m
        linarith
      rw [h1, h2]; ring
    rw [hch]
    have hne1 : m + 1 ≠ 0 := by omega
    have hne2 : (2 * m + 2).choose (m + 1) ≠ 0 := Nat.choose_ne_zero (by omega)
    rw [padicValNat.mul (mul_ne_zero hne1 hne2) (by norm_num),
        padicValNat.mul hne1 hne2, padicValNat.self (by norm_num),
        show 2 * m + 2 = 2 * (m + 1) by omega, v3_centralBinom_eq_oudra (m + 1),
        show 2 * (m + 1) = 2 * m + 2 by omega]
    exact v3_succ_add_oudra_even m

private lemma digit_ineq_even (q m t : ℕ) (hq : 0 < q) (htm : t ≤ m) :
    (2 * m) / q + (m - t) / q + (m + t) / q ≤ (2 * m + 2 * t) / q + 2 * (m / q) := by
  have hm : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
  have ht : t = q * (t / q) + t % q := (Nat.div_add_mod t q).symm
  set a := m / q; set r1 := m % q
  set b := t / q; set r2 := t % q
  have hr1 : r1 < q := Nat.mod_lt m hq
  have hr2 : r2 < q := Nat.mod_lt t hq
  have h1 : (2 * m) / q = 2 * a + (2 * r1) / q := by
    rw [show 2 * m = (2 * r1) + q * (2 * a) by linarith, Nat.add_mul_div_left _ _ hq]; omega
  have h2 : (m + t) / q = a + b + (r1 + r2) / q := by
    rw [show m + t = (r1 + r2) + q * (a + b) by linarith, Nat.add_mul_div_left _ _ hq]; omega
  have h3 : (2 * m + 2 * t) / q = 2 * a + 2 * b + (2 * r1 + 2 * r2) / q := by
    rw [show 2 * m + 2 * t = (2 * r1 + 2 * r2) + q * (2 * a + 2 * b) by linarith,
        Nat.add_mul_div_left _ _ hq]; omega
  by_cases hrr : r2 ≤ r1
  · have hab : b ≤ a := by nlinarith
    have h4' : (m - t) / q = a - b := by
      have hsub : m - t = (r1 - r2) + q * (a - b) := by
        zify [htm, hrr, hab]; linarith
      rw [hsub, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : r1 - r2 < q)]; omega
    rw [h1, h2, h3, h4']
    have hcore : (2 * r1) / q + (r1 + r2) / q ≤ (2 * r1 + 2 * r2) / q := by
      have d1 : (2 * r1) / q ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
      have d2 : (r1 + r2) / q ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
      by_cases hA : q ≤ 2 * r1
      · by_cases hB : q ≤ r1 + r2
        · have : 2 ≤ (2 * r1 + 2 * r2) / q := by rw [Nat.le_div_iff_mul_le hq]; omega
          omega
        · have : (r1 + r2) / q = 0 := Nat.div_eq_of_lt (by omega)
          have : 1 ≤ (2 * r1 + 2 * r2) / q := by rw [Nat.le_div_iff_mul_le hq]; omega
          omega
      · have : (2 * r1) / q = 0 := Nat.div_eq_of_lt (by omega)
        have : (r1 + r2) / q ≤ (2 * r1 + 2 * r2) / q := Nat.div_le_div_right (by omega)
        omega
    omega
  · have hab : b < a := by nlinarith
    have h4' : (m - t) / q = a - b - 1 := by
      have hsub : m - t = (q + r1 - r2) + q * (a - b - 1) := by
        zify [htm, show r2 ≤ q + r1 by omega, show b ≤ a by omega, show 1 ≤ a - b by omega]
        linarith
      rw [hsub, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : q + r1 - r2 < q)]; omega
    rw [h1, h2, h3, h4']
    have hcore : (2 * r1) / q + (r1 + r2) / q ≤ (2 * r1 + 2 * r2) / q + 1 := by
      have d1 : (2 * r1) / q ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
      have d2 : (r1 + r2) / q ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
      by_cases hA : q ≤ 2 * r1
      · have : 2 ≤ (2 * r1 + 2 * r2) / q := by rw [Nat.le_div_iff_mul_le hq]; omega
        omega
      · have : (2 * r1) / q = 0 := Nat.div_eq_of_lt (by omega)
        have : (r1 + r2) / q ≤ (2 * r1 + 2 * r2) / q := Nat.div_le_div_right (by omega)
        omega
    omega

private lemma digit_ineq_odd (q m t : ℕ) (hq : 0 < q) (htm : t ≤ m) :
    (2 * m + 2) / q + (m - t) / q + (m + t + 1) / q ≤
      (2 * m + 2 * t + 2) / q + m / q + (m + 1) / q := by
  have hM : m + 1 = q * ((m + 1) / q) + (m + 1) % q := (Nat.div_add_mod (m + 1) q).symm
  have ht : t = q * (t / q) + t % q := (Nat.div_add_mod t q).symm
  set a := (m + 1) / q; set r1 := (m + 1) % q
  set b := t / q; set r2 := t % q
  have hr1 : r1 < q := Nat.mod_lt (m + 1) hq
  have hr2 : r2 < q := Nat.mod_lt t hq
  have h2M : (2 * m + 2) / q = 2 * a + (2 * r1) / q := by
    rw [show 2 * m + 2 = (2 * r1) + q * (2 * a) by linarith, Nat.add_mul_div_left _ _ hq]; omega
  have hMt : (m + t + 1) / q = a + b + (r1 + r2) / q := by
    rw [show m + t + 1 = (r1 + r2) + q * (a + b) by linarith, Nat.add_mul_div_left _ _ hq]; omega
  have h2Mt : (2 * m + 2 * t + 2) / q = 2 * a + 2 * b + (2 * r1 + 2 * r2) / q := by
    rw [show 2 * m + 2 * t + 2 = (2 * r1 + 2 * r2) + q * (2 * a + 2 * b) by linarith,
        Nat.add_mul_div_left _ _ hq]; omega
  by_cases hr10 : r1 = 0
  · have ha1 : 1 ≤ a := by nlinarith
    have hm_div : m / q = a - 1 := by
      have hsub : m = (q - 1) + q * (a - 1) := by
        zify [show 1 ≤ q by omega, ha1]; linarith
      rw [hsub, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : q - 1 < q)]; omega
    have hab : b < a := by nlinarith
    have hmt_div : (m - t) / q = a - b - 1 := by
      have hsub : m - t = (q - 1 - r2) + q * (a - b - 1) := by
        zify [htm, show 1 ≤ q by omega, show r2 ≤ q - 1 by omega, show b ≤ a by omega,
          show 1 ≤ a - b by omega]
        linarith
      rw [hsub, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : q - 1 - r2 < q)]; omega
    rw [h2M, hMt, h2Mt, hm_div, hmt_div, hr10]
    simp only [mul_zero, zero_add, Nat.zero_div]
    have hr2div : r2 / q = 0 := Nat.div_eq_of_lt hr2
    set d := 2 * r2 / q
    change 2 * a + (a - b - 1) + (a + b + r2 / q) ≤ 2 * a + 2 * b + d + (a - 1) + a
    rw [hr2div]
    zify [ha1, show b ≤ a by omega, show 1 ≤ a - b by omega]
    have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg _
    have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg _
    linarith
  · have hm_div : m / q = a := by
      have hsub : m = (r1 - 1) + q * a := by
        zify [show 1 ≤ r1 by omega]; linarith
      rw [hsub, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : r1 - 1 < q)]; omega
    by_cases hrr : r2 < r1
    · have hab : b ≤ a := by nlinarith
      have hmt_div : (m - t) / q = a - b := by
        have hsub : m - t = (r1 - 1 - r2) + q * (a - b) := by
          zify [htm, show 1 ≤ r1 by omega, show r2 ≤ r1 - 1 by omega, hab]; linarith
        rw [hsub, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : r1 - 1 - r2 < q)]; omega
      rw [h2M, hMt, h2Mt, hm_div, hmt_div]
      change 2 * a + 2 * r1 / q + (a - b) + (a + b + (r1 + r2) / q) ≤
        2 * a + 2 * b + (2 * r1 + 2 * r2) / q + a + a
      have hcore : (2 * r1) / q + (r1 + r2) / q ≤ (2 * r1 + 2 * r2) / q := by
        have d1 : (2 * r1) / q ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
        have d2 : (r1 + r2) / q ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
        by_cases hA : q ≤ 2 * r1
        · by_cases hB : q ≤ r1 + r2
          · have : 2 ≤ (2 * r1 + 2 * r2) / q := by rw [Nat.le_div_iff_mul_le hq]; omega
            omega
          · have : (r1 + r2) / q = 0 := Nat.div_eq_of_lt (by omega)
            have : 1 ≤ (2 * r1 + 2 * r2) / q := by rw [Nat.le_div_iff_mul_le hq]; omega
            omega
        · have : (2 * r1) / q = 0 := Nat.div_eq_of_lt (by omega)
          have : (r1 + r2) / q ≤ (2 * r1 + 2 * r2) / q := Nat.div_le_div_right (by omega)
          omega
      omega
    · have hab : b < a := by nlinarith
      have hmt_div : (m - t) / q = a - b - 1 := by
        have hsub : m - t = (q + r1 - 1 - r2) + q * (a - b - 1) := by
          zify [htm, show 1 ≤ q + r1 by omega, show r2 ≤ q + r1 - 1 by omega,
            show b ≤ a by omega, show 1 ≤ a - b by omega]
          linarith
        rw [hsub, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega : q + r1 - 1 - r2 < q)]; omega
      rw [h2M, hMt, h2Mt, hm_div, hmt_div]
      change 2 * a + 2 * r1 / q + (a - b - 1) + (a + b + (r1 + r2) / q) ≤
        2 * a + 2 * b + (2 * r1 + 2 * r2) / q + a + a
      have hcore : (2 * r1) / q + (r1 + r2) / q ≤ (2 * r1 + 2 * r2) / q + 1 := by
        have d1 : (2 * r1) / q ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
        have d2 : (r1 + r2) / q ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred hq]; omega
        by_cases hA : q ≤ 2 * r1
        · have : 2 ≤ (2 * r1 + 2 * r2) / q := by rw [Nat.le_div_iff_mul_le hq]; omega
          omega
        · have : (2 * r1) / q = 0 := Nat.div_eq_of_lt (by omega)
          have : (r1 + r2) / q ≤ (2 * r1 + 2 * r2) / q := Nat.div_le_div_right (by omega)
          omega
      omega

private lemma v3_Lterm_gt_oudra (n k : ℕ) (hk : k < n / 2) :
    oudra n < padicValNat 3 (Lterm n k) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [← v3_lead_eq_oudra n]
  have hL1 := v3_Lterm_eq n k (by omega)
  have hL2 := v3_Lterm_eq n (n / 2) (by omega)
  set b : ℕ := 2 * n + 1
  have hlt_b : ∀ x ≤ 2 * n, Nat.log 3 x < b := fun x hx =>
    log3_lt_of_lt_pow (by omega)
      (lt_of_le_of_lt hx (lt_of_lt_of_le (pow_three_gt (2 * n)) (Nat.pow_le_pow_right (by norm_num) (by omega))))
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m + m = 2 * m := by omega
    rw [hm] at hk hL1 hL2 ⊢
    rw [show 2 * m / 2 = m by omega] at hk hL2 ⊢
    set t := m - k
    have ht1 : 1 ≤ t := by omega
    have hkm : k = m - t := by omega
    have h1 : 2 * m - k = m + t := by omega
    have h2 : 2 * m - 2 * k = 2 * t := by omega
    have h3 : 2 * (2 * m) - 2 * k = 2 * m + 2 * t := by omega
    have h4 : 2 * (2 * m) - 2 * m = 2 * m := by omega
    have h5 : 2 * m - 2 * m = 0 := by omega
    have h6 : 2 * m - m = m := by omega
    rw [h1, h2, h3] at hL1
    rw [hkm] at hL1 ⊢
    rw [h4, h5, h6] at hL2
    simp only [Nat.factorial_zero, padicValNat_one_right, add_zero, zero_add] at hL2
    rw [padicValNat_factorial (hlt_b (2 * m + 2 * t) (by omega)),
        padicValNat_factorial (hlt_b (m - t) (by omega)),
        padicValNat_factorial (hlt_b (m + t) (by omega))] at hL1
    rw [padicValNat_factorial (hlt_b (2 * m) (by omega)),
        padicValNat_factorial (hlt_b m (by omega))] at hL2
    have hsum : (∑ i ∈ Finset.Ico 1 b, 2 * m / 3 ^ i) + (∑ i ∈ Finset.Ico 1 b, (m - t) / 3 ^ i) +
        (∑ i ∈ Finset.Ico 1 b, (m + t) / 3 ^ i) ≤
        (∑ i ∈ Finset.Ico 1 b, (2 * m + 2 * t) / 3 ^ i) + 2 * (∑ i ∈ Finset.Ico 1 b, m / 3 ^ i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => digit_ineq_even (3 ^ i) m t (by positivity) (by omega)
    have hfac_lt : padicValNat 3 (2 * t).factorial < 2 * t := by
      have := v3_factorial_lt_half (2 * t) (by omega); omega
    omega
  · rw [show (2 * m + 1) / 2 = m by omega] at hk hL2 ⊢
    set t := m - k
    have ht1 : 1 ≤ t := by omega
    have hkm : k = m - t := by omega
    have h1 : 2 * m + 1 - k = m + t + 1 := by omega
    have h2 : 2 * m + 1 - 2 * k = 2 * t + 1 := by omega
    have h3 : 2 * (2 * m + 1) - 2 * k = 2 * m + 2 * t + 2 := by omega
    have h4 : 2 * (2 * m + 1) - 2 * m = 2 * m + 2 := by omega
    have h5 : 2 * m + 1 - 2 * m = 1 := by omega
    have h6 : 2 * m + 1 - m = m + 1 := by omega
    rw [h1, h2, h3] at hL1
    rw [hkm] at hL1 ⊢
    rw [h4, h5, h6] at hL2
    simp only [Nat.factorial_one, padicValNat_one_right, add_zero] at hL2
    rw [padicValNat_factorial (hlt_b (2 * m + 2 * t + 2) (by omega)),
        padicValNat_factorial (hlt_b (m - t) (by omega)),
        padicValNat_factorial (hlt_b (m + t + 1) (by omega))] at hL1
    rw [padicValNat_factorial (hlt_b (2 * m + 2) (by omega)),
        padicValNat_factorial (hlt_b m (by omega)),
        padicValNat_factorial (hlt_b (m + 1) (by omega))] at hL2
    have hsum : (∑ i ∈ Finset.Ico 1 b, (2 * m + 2) / 3 ^ i) + (∑ i ∈ Finset.Ico 1 b, (m - t) / 3 ^ i) +
        (∑ i ∈ Finset.Ico 1 b, (m + t + 1) / 3 ^ i) ≤
        (∑ i ∈ Finset.Ico 1 b, (2 * m + 2 * t + 2) / 3 ^ i) + (∑ i ∈ Finset.Ico 1 b, m / 3 ^ i) +
          (∑ i ∈ Finset.Ico 1 b, (m + 1) / 3 ^ i) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => digit_ineq_odd (3 ^ i) m t (by positivity) (by omega)
    have hfac_lt : padicValNat 3 (2 * t + 1).factorial < 2 * t := by
      have := v3_factorial_lt_half (2 * t + 1) (by omega); omega
    omega

private lemma D_pos (n : ℕ) : 0 < D n := by
  unfold D
  have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hle := Finset.single_le_sum (f := fun k => n.choose k ^ 2 * 2 ^ k) (fun _ _ => Nat.zero_le _) h0
  simp at hle
  omega

private lemma a_eq_oudra (n : ℕ) : a n = oudra n := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set v := oudra n
  have hlead_dvd : (3 : ℤ) ^ v ∣ (Lterm n (n / 2) : ℤ) := by
    have hnat : 3 ^ oudra n ∣ Lterm n (n / 2) := by
      rw [← v3_lead_eq_oudra n]; exact pow_padicValNat_dvd
    exact_mod_cast hnat
  have hlead_ndvd : ¬ (3 : ℤ) ^ (v + 1) ∣ (Lterm n (n / 2) : ℤ) := by
    intro hd
    have hd_nat : 3 ^ (v + 1) ∣ Lterm n (n / 2) := by exact_mod_cast hd
    have hne : Lterm n (n / 2) ≠ 0 := by
      unfold Lterm
      exact mul_ne_zero (mul_ne_zero (Nat.choose_ne_zero (by omega)) (Nat.choose_ne_zero (by omega))) (by positivity)
    have hle := (padicValNat_dvd_iff_le hne).mp hd_nat
    rw [v3_lead_eq_oudra n] at hle
    omega
  have hrest_dvd : (3 : ℤ) ^ (v + 1) ∣ ∑ k ∈ Finset.range (n / 2), (-1 : ℤ) ^ k * (Lterm n k : ℤ) := by
    refine Finset.dvd_sum fun k hk => ?_
    have hk' : k < n / 2 := Finset.mem_range.mp hk
    have hgt := v3_Lterm_gt_oudra n k hk'
    have hd_nat : 3 ^ (v + 1) ∣ Lterm n k :=
      dvd_trans (Nat.pow_dvd_pow 3 (by omega : v + 1 ≤ padicValNat 3 (Lterm n k))) pow_padicValNat_dvd
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd_nat) _
  have hR_split : R n = (∑ k ∈ Finset.range (n / 2), (-1 : ℤ) ^ k * (Lterm n k : ℤ)) +
      (-1 : ℤ) ^ (n / 2) * (Lterm n (n / 2) : ℤ) := by
    unfold R; rw [Finset.sum_range_succ]
  have hR_dvd : (3 : ℤ) ^ v ∣ R n := by
    rw [hR_split]
    exact dvd_add (dvd_trans (pow_dvd_pow 3 (by omega : v ≤ v + 1)) hrest_dvd) (dvd_mul_of_dvd_right hlead_dvd _)
  have hR_ndvd : ¬ (3 : ℤ) ^ (v + 1) ∣ R n := by
    intro hd
    rw [hR_split] at hd
    have hd_lead : (3 : ℤ) ^ (v + 1) ∣ (-1 : ℤ) ^ (n / 2) * (Lterm n (n / 2) : ℤ) :=
      (dvd_add_right hrest_dvd).mp hd
    have hunit : IsUnit ((-1 : ℤ) ^ (n / 2)) := isUnit_one.neg.pow _
    exact hlead_ndvd ((hunit.dvd_mul_left).mp hd_lead)
  rw [← two_pow_mul_D_eq_R n] at hR_dvd hR_ndvd
  have hD_dvd : 3 ^ v ∣ D n := by
    have hd_nat : 3 ^ v ∣ 2 ^ n * D n := by exact_mod_cast hR_dvd
    exact ((by decide : Nat.Coprime 3 2).pow v n).dvd_of_dvd_mul_left hd_nat
  have hD_ndvd : ¬ 3 ^ (v + 1) ∣ D n := fun hd =>
    hR_ndvd (dvd_mul_of_dvd_right (by exact_mod_cast hd) _)
  have hDne : D n ≠ 0 := ne_of_gt (D_pos n)
  have hge : v ≤ padicValNat 3 (D n) := (padicValNat_dvd_iff_le hDne).mp hD_dvd
  have hlt : ¬ v + 1 ≤ padicValNat 3 (D n) := fun h => hD_ndvd ((padicValNat_dvd_iff_le hDne).mpr h)
  unfold a; omega

/-! ### Part 3: All Five Conjectures from `a(n) = oudra(n)` -/

private lemma oudra_succ_sub (n : ℕ) :
    (oudra (n + 1) : ℤ) - (oudra n : ℤ) = (-1 : ℤ) ^ n * (A051064 (n + 1) : ℤ) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  set v := padicValNat 3 (n + 1)
  have hA : A051064 (n + 1) = v + 1 := by
    unfold A051064
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]; omega
  rw [hA]
  set b := n + 2
  have hb1 : n + 1 < 3 ^ b := lt_of_lt_of_le (pow_three_gt (n + 1)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb2 : n < 3 ^ b := lt_of_lt_of_le (by omega) (le_of_lt hb1)
  rw [oudra_eq_sum_of_lt hb1, oudra_eq_sum_of_lt hb2, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
  have hvb : v < b := by
    have h3v : 3 ^ v ≤ n + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hlt : 3 ^ v < 3 ^ b := lt_of_le_of_lt h3v hb1
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp hlt
  have h3odd_all : ∀ j : ℕ, 3 ^ j % 2 = 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
  have hterm : ∀ k ∈ Finset.range b,
      ((((n + 1) / 3 ^ k) % 2 : ℕ) : ℤ) - (((n / 3 ^ k) % 2 : ℕ) : ℤ) =
        if k ≤ v then (-1 : ℤ) ^ n else 0 := by
    intro k _
    by_cases hkv : k ≤ v
    · rw [if_pos hkv]
      have hdvd : 3 ^ k ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow 3 hkv) pow_padicValNat_dvd
      rcases hdvd with ⟨q, hq⟩
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hq
      have h3pos : 0 < 3 ^ k := by positivity
      have hd1 : (n + 1) / 3 ^ k = q := by rw [hq, Nat.mul_div_cancel_left q h3pos]
      have hd2 : n / 3 ^ k = q - 1 := by
        have h1 : (q - 1) * 3 ^ k ≤ n := by
          have : (q - 1) * 3 ^ k + 3 ^ k = q * 3 ^ k := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hq1]
          nlinarith
        have h2 : n < (q - 1 + 1) * 3 ^ k := by rw [Nat.sub_add_cancel hq1]; nlinarith
        exact Nat.div_eq_of_lt_le h1 h2
      have hpar : q % 2 = (n + 1) % 2 := by
        rw [hq, Nat.mul_mod, h3odd_all k]; omega
      rw [hd1, hd2]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hqodd : q % 2 = 1 := by omega
        have hqm : (q - 1) % 2 = 0 := by omega
        rw [hqodd, hqm, show (-1 : ℤ) ^ (m + m) = 1 by rw [← two_mul, pow_mul]; norm_num]
        norm_num
      · have hqeven : q % 2 = 0 := by omega
        have hqm : (q - 1) % 2 = 1 := by omega
        rw [hqeven, hqm, show (-1 : ℤ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
        norm_num
    · rw [if_neg hkv]
      have hndvd : ¬ 3 ^ k ∣ n + 1 := fun hd =>
        hkv ((padicValNat_dvd_iff_le (by omega : n + 1 ≠ 0)).mp hd)
      have hmod_ne : (n + 1) % 3 ^ k ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
      have hdiv_eq : n / 3 ^ k = (n + 1) / 3 ^ k := by
        have hmod := Nat.div_add_mod (n + 1) (3 ^ k)
        have hlt := Nat.mod_lt (n + 1) (by positivity : 0 < 3 ^ k)
        have hmod_pos : 1 ≤ (n + 1) % 3 ^ k := Nat.pos_of_ne_zero hmod_ne
        have hcomm : (n + 1) / 3 ^ k * 3 ^ k = 3 ^ k * ((n + 1) / 3 ^ k) := Nat.mul_comm _ _
        exact Nat.div_eq_of_lt_le (by linarith) (by rw [Nat.add_one_mul]; linarith)
      rw [hdiv_eq, sub_self]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.range b).filter (fun k => k ≤ v) = Finset.range (v + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

private lemma conj1 (n : ℕ) :
    (a n : ℤ) = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * (A051064 k : ℤ) := by
  rw [a_eq_oudra]
  induction n with
  | zero => simp [oudra]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ← ih]
    have hstep := oudra_succ_sub n
    have hsign : (-1 : ℤ) ^ (n + 1 + 1) = (-1 : ℤ) ^ n := by
      rw [pow_succ, pow_succ]; ring
    rw [hsign]; linarith

private lemma conj4 (n : ℕ) : a (2 * n) = A000989 n := by
  rw [a_eq_oudra, ← v3_centralBinom_eq_oudra n]; rfl

private lemma A254046_eq (n : ℕ) : A254046 (n + 1) = 1 + padicValNat 3 (2 * n + 1) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold A254046
    by_cases hmod : (n + 1) % 3 = 2
    · rw [if_pos hmod]
      set m := (n + 1) / 3
      have hn : n = 3 * m + 1 := by omega
      have hdiv : (n + 1 + 1) / 3 = m + 1 := by omega
      rw [hdiv, ih m (by omega),
          show 2 * n + 1 = 3 * (2 * m + 1) by omega,
          padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
    · rw [if_neg hmod]
      have hndvd : ¬ 3 ∣ 2 * n + 1 := by omega
      rw [padicValNat.eq_zero_of_not_dvd hndvd]

private lemma conj5 (n : ℕ) : a (2 * n + 1) = A000989 n + A254046 (n + 1) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hstep := oudra_succ_sub (2 * n)
  have hsign : (-1 : ℤ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  rw [hsign, one_mul] at hstep
  have hnat : oudra (2 * n + 1) = oudra (2 * n) + A051064 (2 * n + 1) := by omega
  rw [a_eq_oudra, hnat, ← v3_centralBinom_eq_oudra n, A254046_eq]
  unfold A000989 A051064
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]

private lemma v3_four_pow_sub_one (r : ℕ) (hr : 1 ≤ r) :
    padicValNat 3 (4 ^ r - 1) = 1 + padicValNat 3 r := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h4mod9 : ∀ j : ℕ, 4 ^ j % 9 = 1 ∨ 4 ^ j % 9 = 4 ∨ 4 ^ j % 9 = 7 := by
    intro j
    induction j with
    | zero => left; norm_num
    | succ j ihj =>
      rw [pow_succ, Nat.mul_mod]
      rcases ihj with h | h | h <;> rw [h] <;> decide
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hd : 3 ∣ r
    · rcases hd with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by omega
      have hfac : 4 ^ (3 * k) - 1 = (4 ^ k - 1) * (4 ^ (2 * k) + 4 ^ k + 1) := by
        have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
        have h2 : 1 ≤ 4 ^ (3 * k) := Nat.one_le_pow (3 * k) 4 (by norm_num)
        zify [h1, h2]
        rw [show (4 : ℤ) ^ (3 * k) = ((4 : ℤ) ^ k) ^ 3 by rw [mul_comm, pow_mul],
            show (4 : ℤ) ^ (2 * k) = ((4 : ℤ) ^ k) ^ 2 by rw [mul_comm, pow_mul]]
        ring
      have hmod9 : (4 ^ (2 * k) + 4 ^ k + 1) % 9 = 3 := by
        have h2k : 4 ^ (2 * k) = 4 ^ k * 4 ^ k := by rw [two_mul, pow_add]
        have hred : (4 ^ k * 4 ^ k + 4 ^ k + 1) % 9 =
            ((4 ^ k % 9) * (4 ^ k % 9) + 4 ^ k % 9 + 1) % 9 := by
          simp [Nat.add_mod, Nat.mul_mod]
        rw [h2k, hred]
        rcases h4mod9 k with h | h | h <;> rw [h]
      have hv3_fac : padicValNat 3 (4 ^ (2 * k) + 4 ^ k + 1) = 1 := by
        have hne : 4 ^ (2 * k) + 4 ^ k + 1 ≠ 0 := by omega
        have hd3 : 3 ^ 1 ∣ 4 ^ (2 * k) + 4 ^ k + 1 := by omega
        have hnd9 : ¬ 3 ^ 2 ∣ 4 ^ (2 * k) + 4 ^ k + 1 := by omega
        have hge := (padicValNat_dvd_iff_le hne).mp hd3
        have hlt : ¬ 2 ≤ padicValNat 3 (4 ^ (2 * k) + 4 ^ k + 1) := fun h =>
          hnd9 ((padicValNat_dvd_iff_le hne).mpr h)
        omega
      have hne1 : 4 ^ k - 1 ≠ 0 := by
        have : 4 ≤ 4 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)
        omega
      rw [hfac, padicValNat.mul hne1 (by omega), hv3_fac, ih k (by omega) hk1,
          padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hd, add_zero]
      have hmod9 : (4 ^ r - 1) % 9 = 3 ∨ (4 ^ r - 1) % 9 = 6 := by
        have hrm : r % 3 = 1 ∨ r % 3 = 2 := by omega
        have h4m : ∀ t : ℕ, 4 ^ t % 9 = if t % 3 = 0 then 1 else if t % 3 = 1 then 4 else 7 := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            rw [pow_succ, Nat.mul_mod, iht]
            have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
            rcases this with h | h | h
            · simp [h, show (t + 1) % 3 = 1 by omega]
            · simp [h, show (t + 1) % 3 = 2 by omega]
            · simp [h, show (t + 1) % 3 = 0 by omega]
        have h1 : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
        have h4r := h4m r
        rcases hrm with h | h
        · rw [if_neg (by omega), if_pos h] at h4r; left; omega
        · rw [if_neg (by omega), if_neg (by omega)] at h4r; right; omega
      have hne : 4 ^ r - 1 ≠ 0 := by
        have : 4 ≤ 4 ^ r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
        omega
      have hd3 : 3 ^ 1 ∣ 4 ^ r - 1 := by omega
      have hnd9 : ¬ 3 ^ 2 ∣ 4 ^ r - 1 := by omega
      have hge := (padicValNat_dvd_iff_le hne).mp hd3
      have hlt : ¬ 2 ≤ padicValNat 3 (4 ^ r - 1) := fun h => hnd9 ((padicValNat_dvd_iff_le hne).mpr h)
      omega

private lemma conj3 (n : ℕ) : a n = A000989 ((n + 1) / 2) + A168570 (n + 1) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, show (2 * m + 1) / 2 = m by omega, conj4]
    have hndvd : ¬ 3 ∣ 2 ^ (2 * m + 1) - 1 := by
      have h2m : 2 ^ (2 * m + 1) % 3 = 2 := by
        rw [pow_succ, show 2 ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num, Nat.mul_mod]
        have h4 : 4 ^ m % 3 = 1 := by
          induction m with
          | zero => simp
          | succ m ihm => rw [pow_succ, Nat.mul_mod, ihm]
        rw [h4]
      have h1 : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    unfold A168570
    rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, a_eq_oudra]
    unfold A000989 A168570
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        show 2 ^ (2 * (m + 1)) = 4 ^ (m + 1) by rw [pow_mul]; norm_num,
        v3_four_pow_sub_one (m + 1) (by omega),
        v3_centralBinom_eq_oudra (m + 1),
        show 2 * (m + 1) = 2 * m + 2 by omega]
    have := v3_succ_add_oudra_even m
    omega

theorem proof_main :
    (∀ n : ℕ, (a n : ℤ) = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k + 1) * (A051064 k : ℤ)) ∧
    (∀ n : ℕ, a n = ∑ k ∈ Finset.range (n + 1), (n / 3 ^ k) % 2) ∧
    (∀ n : ℕ, a n = A000989 ((n + 1) / 2) + A168570 (n + 1)) ∧
    (∀ n : ℕ, a (2 * n) = A000989 n) ∧
    (∀ n : ℕ, a (2 * n + 1) = A000989 n + A254046 (n + 1)) :=
  ⟨conj1, a_eq_oudra, conj3, conj4, conj5⟩

end OMA.S_oeis_a358360.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a358360.main :=
  OMA.S_oeis_a358360.Proof.proof_main
