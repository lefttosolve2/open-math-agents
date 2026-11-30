import OMAStatements.S_arxiv_2609_01562

/-!
Proof of the conjecture of arXiv:2609.01562 (Points of maximal traffic on a grid with obstruction):
For every `n ≥ 496` and antidiagonal obstruction `B = (b, n - b)` with `0 < b < n`, the unique
interior grid points maximizing the number `N n B A` of `B`-avoiding lattice paths from `(0,0)`
to `(n,n)` through `A` are `(1,1)` and `(n-1,n-1)`.

Proof structure:
1. By coordinate-swap `(x,y) ↦ (y,x)` and antidiagonal reflection `(x,y) ↦ (n-y, n-x)` (which
   fixes `B`), reduce to `2 * b ≤ n` and `a + c ≤ n` with `(a,c) ≠ (1,1)`, and show
   `N n B (a, c) < N n B (1, 1)`.
2. For `a + c ≥ 2`: pure natural-number combinatorics (unimodality + step-2 monotonicity of
   hypergeometric products `C(m,a) C(2n-m,n-a)` and 9 central terms of Vandermonde's identity)
   yields `N n B (a, c) ≤ (2/5) C(2n,n) < N n B (1, 1)`.
3. For `a + c = 1`: `N n B (0,1) ≤ N n B (1,0)`, and `N n B (1,0) < N n B (1,1)` reduces to
   `2(2n-1) b(n+1-2b) C(n,b)^2 < n(n-1) C(2n,n)`. Robbins' upper and lower Stirling bounds
   (derived from Mathlib's `Stirling`), the elementary entropy bound
   `(1-x)log(1-x) + (1+x)log(1+x) ≥ x^2 + x^4/6`, and `exp z ≥ 1 + z + z^2/2 + z^3/6` reduce
   this to an explicit polynomial inequality verified analytically for all `n ≥ 496` with zero
   finite case checks.
-/

namespace Arxiv260901562Proof

open scoped Nat
open OMA.S_arxiv_2609_01562 (paths N Inner)

/-! ### Part 1: Symmetries and exact formulas for `paths` and `N` -/

private lemma paths_nonneg (P Q : ℕ × ℕ) : 0 ≤ paths P Q := by
  unfold paths
  split_ifs <;> positivity

private lemma paths_swap (P Q : ℕ × ℕ) : paths (P.2, P.1) (Q.2, Q.1) = paths P Q := by
  unfold paths
  by_cases h : P.1 ≤ Q.1 ∧ P.2 ≤ Q.2
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h]
    norm_cast
    rw [add_comm (Q.2 - P.2) (Q.1 - P.1), Nat.choose_symm_add]
  · have h' : ¬ (P.2 ≤ Q.2 ∧ P.1 ≤ Q.1) := fun ⟨h2, h1⟩ => h ⟨h1, h2⟩
    rw [if_neg h', if_neg h]

private lemma N_swap (n b a c : ℕ) :
    N n (n - b, b) (c, a) = N n (b, n - b) (a, c) := by
  unfold N
  have h1 : paths (0, 0) (c, a) = paths (0, 0) (a, c) := paths_swap (0, 0) (a, c)
  have h2 : paths (c, a) (n, n) = paths (a, c) (n, n) := paths_swap (a, c) (n, n)
  have h3 : paths (c, a) (n - b, b) = paths (a, c) (b, n - b) := paths_swap (a, c) (b, n - b)
  have h4 : paths (n - b, b) (n, n) = paths (b, n - b) (n, n) := paths_swap (b, n - b) (n, n)
  have h5 : paths (0, 0) (n - b, b) = paths (0, 0) (b, n - b) := paths_swap (0, 0) (b, n - b)
  have h6 : paths (n - b, b) (c, a) = paths (b, n - b) (a, c) := paths_swap (b, n - b) (a, c)
  rw [h1, h2, h3, h4, h5, h6]

private lemma paths_reflect (n : ℕ) (P Q : ℕ × ℕ)
    (hP1 : P.1 ≤ n) (hP2 : P.2 ≤ n) (hQ1 : Q.1 ≤ n) (hQ2 : Q.2 ≤ n) :
    paths (n - Q.2, n - Q.1) (n - P.2, n - P.1) = paths P Q := by
  unfold paths
  have hiff : (n - Q.2 ≤ n - P.2 ∧ n - Q.1 ≤ n - P.1) ↔ (P.1 ≤ Q.1 ∧ P.2 ≤ Q.2) := by omega
  by_cases h : P.1 ≤ Q.1 ∧ P.2 ≤ Q.2
  · have h' : n - Q.2 ≤ n - P.2 ∧ n - Q.1 ≤ n - P.1 := hiff.mpr h
    rw [if_pos h', if_pos h]
    norm_cast
    have hd1 : n - P.2 - (n - Q.2) = Q.2 - P.2 := by omega
    have hd2 : n - P.1 - (n - Q.1) = Q.1 - P.1 := by omega
    rw [hd1, hd2, add_comm (Q.2 - P.2) (Q.1 - P.1), Nat.choose_symm_add]
  · have h' : ¬ (n - Q.2 ≤ n - P.2 ∧ n - Q.1 ≤ n - P.1) := fun hc => h (hiff.mp hc)
    rw [if_neg h', if_neg h]

private lemma N_reflect (n b a c : ℕ) (hb : b ≤ n) (ha : a ≤ n) (hc : c ≤ n) :
    N n (b, n - b) (n - c, n - a) = N n (b, n - b) (a, c) := by
  unfold N
  have hB : (n - (n - b), n - b) = (b, n - b) :=
    Prod.ext (by omega) rfl
  have h1 : paths (0, 0) (n - c, n - a) = paths (a, c) (n, n) := by
    have := paths_reflect n (a, c) (n, n) ha hc le_rfl le_rfl
    simpa only [Nat.sub_self] using this
  have h2 : paths (n - c, n - a) (n, n) = paths (0, 0) (a, c) := by
    have := paths_reflect n (0, 0) (a, c) (Nat.zero_le n) (Nat.zero_le n) ha hc
    simpa only [Nat.sub_zero] using this
  have h3 : paths (n - c, n - a) (b, n - b) = paths (b, n - b) (a, c) := by
    have := paths_reflect n (b, n - b) (a, c) hb (Nat.sub_le n b) ha hc
    rw [hB] at this
    exact this
  have h4 : paths (b, n - b) (n - c, n - a) = paths (a, c) (b, n - b) := by
    have := paths_reflect n (a, c) (b, n - b) ha hc hb (Nat.sub_le n b)
    rw [hB] at this
    exact this
  have h5 : paths (0, 0) (b, n - b) = paths (b, n - b) (n, n) := by
    have := paths_reflect n (b, n - b) (n, n) hb (Nat.sub_le n b) le_rfl le_rfl
    simpa only [Nat.sub_self, hB] using this
  rw [h1, h2, h3, h4, h5]
  ring

private lemma N_le_total (n : ℕ) (B A : ℕ × ℕ) :
    N n B A ≤ paths (0, 0) A * paths A (n, n) := by
  unfold N
  have h1 : 0 ≤ paths (0, 0) A * paths A B * paths B (n, n) :=
    mul_nonneg (mul_nonneg (paths_nonneg _ _) (paths_nonneg _ _)) (paths_nonneg _ _)
  have h2 : 0 ≤ paths (0, 0) B * paths B A * paths A (n, n) :=
    mul_nonneg (mul_nonneg (paths_nonneg _ _) (paths_nonneg _ _)) (paths_nonneg _ _)
  linarith

private lemma paths_origin (a c : ℕ) : paths (0, 0) (a, c) = ((a + c).choose a : ℤ) := by
  unfold paths
  simp

private lemma paths_to_end (n a c : ℕ) (ha : a ≤ n) (hc : c ≤ n) :
    paths (a, c) (n, n) = (((n - a) + (n - c)).choose (n - a) : ℤ) := by
  unfold paths
  rw [if_pos ⟨ha, hc⟩]

private lemma N_one_one (n b : ℕ) (hn : 4 ≤ n) (hb0 : 0 < b) (hbn : b < n) :
    N n (b, n - b) (1, 1) =
      (2 * (2 * n - 2).choose (n - 1) : ℤ) -
        2 * ((n - 2).choose (b - 1) : ℤ) * (n.choose b : ℤ) := by
  unfold N
  have h1 : paths (0, 0) (1, 1) = 2 := by
    rw [paths_origin]; decide
  have h2 : paths (1, 1) (n, n) = ((2 * n - 2).choose (n - 1) : ℤ) := by
    rw [paths_to_end n 1 1 (by omega) (by omega)]
    have : n - 1 + (n - 1) = 2 * n - 2 := by omega
    rw [this]
  have h3 : paths (1, 1) (b, n - b) = ((n - 2).choose (b - 1) : ℤ) := by
    unfold paths
    rw [if_pos (by omega)]
    have : b - 1 + (n - b - 1) = n - 2 := by omega
    rw [this]
  have h4 : paths (b, n - b) (n, n) = (n.choose b : ℤ) := by
    rw [paths_to_end n b (n - b) (by omega) (Nat.sub_le n b)]
    have hs1 : n - b + (n - (n - b)) = n := by omega
    rw [hs1, Nat.choose_symm (by omega)]
  have h5 : paths (b, n - b) (1, 1) = 0 := by
    unfold paths
    rw [if_neg (by omega)]
  rw [h1, h2, h3, h4, h5]
  ring

private lemma N_one_zero (n b : ℕ) (hn : 4 ≤ n) (hb0 : 0 < b) (hbn : b < n) :
    N n (b, n - b) (1, 0) =
      ((2 * n - 1).choose (n - 1) : ℤ) -
        ((n - 1).choose (b - 1) : ℤ) * (n.choose b : ℤ) := by
  unfold N
  have h1 : paths (0, 0) (1, 0) = 1 := by
    rw [paths_origin]; decide
  have h2 : paths (1, 0) (n, n) = ((2 * n - 1).choose (n - 1) : ℤ) := by
    rw [paths_to_end n 1 0 (by omega) (Nat.zero_le n)]
    have : n - 1 + (n - 0) = 2 * n - 1 := by omega
    rw [this]
  have h3 : paths (1, 0) (b, n - b) = ((n - 1).choose (b - 1) : ℤ) := by
    unfold paths
    rw [if_pos (by omega)]
    have : b - 1 + (n - b - 0) = n - 1 := by omega
    rw [this]
  have h4 : paths (b, n - b) (n, n) = (n.choose b : ℤ) := by
    rw [paths_to_end n b (n - b) (by omega) (Nat.sub_le n b)]
    have hs1 : n - b + (n - (n - b)) = n := by omega
    rw [hs1, Nat.choose_symm (by omega)]
  have h5 : paths (b, n - b) (1, 0) = 0 := by
    unfold paths
    rw [if_neg (by omega)]
  rw [h1, h2, h3, h4, h5]
  ring

private lemma N_zero_one_le_one_zero (n b : ℕ) (hn : 4 ≤ n) (hb0 : 0 < b) (h2b : 2 * b ≤ n) :
    N n (b, n - b) (0, 1) ≤ N n (b, n - b) (1, 0) := by
  have hbn : b < n := by omega
  rw [N_one_zero n b hn hb0 hbn]
  have h01 : N n (b, n - b) (0, 1) =
      ((2 * n - 1).choose (n - 1) : ℤ) - ((n - 1).choose b : ℤ) * (n.choose b : ℤ) := by
    unfold N
    have h1 : paths (0, 0) (0, 1) = 1 := by rw [paths_origin]; decide
    have h2 : paths (0, 1) (n, n) = ((2 * n - 1).choose (n - 1) : ℤ) := by
      rw [paths_to_end n 0 1 (Nat.zero_le n) (by omega)]
      have hs : n - 0 + (n - 1) = 2 * n - 1 := by omega
      rw [hs, Nat.sub_zero]
      norm_cast
      have h1' : (2 * n - 1) - n = n - 1 := by omega
      rw [← h1']
      exact (Nat.choose_symm (by omega)).symm
    have h3 : paths (0, 1) (b, n - b) = ((n - 1).choose b : ℤ) := by
      unfold paths
      rw [if_pos (by omega)]
      have : b - 0 + (n - b - 1) = n - 1 := by omega
      rw [this, Nat.sub_zero]
    have h4 : paths (b, n - b) (n, n) = (n.choose b : ℤ) := by
      rw [paths_to_end n b (n - b) (by omega) (Nat.sub_le n b)]
      have hs1 : n - b + (n - (n - b)) = n := by omega
      rw [hs1, Nat.choose_symm (by omega)]
    have h5 : paths (b, n - b) (0, 1) = 0 := by
      unfold paths
      rw [if_neg (by omega)]
    rw [h1, h2, h3, h4, h5]
    ring
  rw [h01]
  have hcle : (n - 1).choose (b - 1) ≤ (n - 1).choose b := by
    have hstep := Nat.choose_succ_right_eq (n - 1) (b - 1)
    have hb1 : b - 1 + 1 = b := by omega
    rw [hb1] at hstep
    have hle : b ≤ n - 1 - (b - 1) := by omega
    have hmul : (n - 1).choose (b - 1) * b ≤ (n - 1).choose b * b := by
      rw [hstep]
      exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right hmul hb0
  have hcast : ((n - 1).choose (b - 1) : ℤ) ≤ ((n - 1).choose b : ℤ) := Nat.cast_le.mpr hcle
  have hnn : (0 : ℤ) ≤ (n.choose b : ℤ) := Nat.cast_nonneg _
  nlinarith

/-! ### Part 2: Elementary binomial identities and the case `a + c ≥ 2` -/

private lemma two_mul_choose_two_n_sub_one (n : ℕ) (hn : 1 ≤ n) :
    2 * (2 * n - 1).choose (n - 1) = (2 * n).choose n := by
  have h1 : 2 * n = (2 * n - 1) + 1 := by omega
  have h2 : n = (n - 1) + 1 := by omega
  have hstep : (2 * n).choose n = (2 * n - 1).choose (n - 1) + (2 * n - 1).choose (n - 1 + 1) := by
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [h2]
    exact Nat.choose_succ_succ' (2 * n - 1) (n - 1)
  have hsym : (2 * n - 1).choose (n - 1 + 1) = (2 * n - 1).choose (n - 1) := by
    have : (2 * n - 1) - (n - 1) = n - 1 + 1 := by omega
    rw [← this]
    exact Nat.choose_symm (by omega)
  rw [hstep, hsym]
  ring

private lemma choose_two_n_sub_two_eq (n : ℕ) (hn : 2 ≤ n) :
    2 * (2 * n - 1) * (2 * n - 2).choose (n - 1) = n * (2 * n).choose n := by
  have hstep : (2 * n - 1) * (2 * n - 2).choose (n - 1) = n * (2 * n - 1).choose (n - 1) := by
    have hf1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * n - 2) (k := n - 1) (by omega)
    have hf2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * n - 1) (k := n - 1) (by omega)
    have hs1 : 2 * n - 2 - (n - 1) = n - 1 := by omega
    have hs2 : 2 * n - 1 - (n - 1) = n := by omega
    rw [hs1] at hf1
    rw [hs2] at hf2
    have hfac1 : (2 * n - 1)! = (2 * n - 1) * (2 * n - 2)! := by
      have h := Nat.factorial_succ (2 * n - 2)
      rwa [show 2 * n - 2 + 1 = 2 * n - 1 by omega] at h
    have hfac2 : n ! = n * (n - 1)! := by
      have h := Nat.factorial_succ (n - 1)
      rwa [show n - 1 + 1 = n by omega] at h
    have hprod : ((2 * n - 1) * (2 * n - 2).choose (n - 1)) * ((n - 1)! * (n - 1)!) =
        (n * (2 * n - 1).choose (n - 1)) * ((n - 1)! * (n - 1)!) := by
      calc
        ((2 * n - 1) * (2 * n - 2).choose (n - 1)) * ((n - 1)! * (n - 1)!)
            = (2 * n - 1) * ((2 * n - 2).choose (n - 1) * (n - 1)! * (n - 1)!) := by ring
        _ = (2 * n - 1) * (2 * n - 2)! := by rw [hf1]
        _ = (2 * n - 1)! := hfac1.symm
        _ = (2 * n - 1).choose (n - 1) * (n - 1)! * n ! := hf2.symm
        _ = (2 * n - 1).choose (n - 1) * (n - 1)! * (n * (n - 1)!) := by rw [hfac2]
        _ = (n * (2 * n - 1).choose (n - 1)) * ((n - 1)! * (n - 1)!) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hprod
  calc
    2 * (2 * n - 1) * (2 * n - 2).choose (n - 1)
        = 2 * ((2 * n - 1) * (2 * n - 2).choose (n - 1)) := by ring
    _ = 2 * (n * (2 * n - 1).choose (n - 1)) := by rw [hstep]
    _ = n * (2 * (2 * n - 1).choose (n - 1)) := by ring
    _ = n * (2 * n).choose n := by rw [two_mul_choose_two_n_sub_one n (by omega)]

private lemma choose_n_sub_one_eq (n b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) :
    n * (n - 1).choose (b - 1) = b * n.choose b := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (b - 1)
  have hn1 : (n - 1) + 1 = n := by omega
  have hb1 : (b - 1) + 1 = b := by omega
  rw [hn1, hb1] at h
  rw [h, mul_comm]

private lemma choose_n_sub_two_eq (n b : ℕ) (hb0 : 0 < b) (hbn : b < n) :
    n * (n - 1) * (n - 2).choose (b - 1) = b * (n - b) * n.choose b := by
  have hf1 := Nat.choose_mul_factorial_mul_factorial (n := n - 2) (k := b - 1) (by omega)
  have hf2 := Nat.choose_mul_factorial_mul_factorial (n := n) (k := b) (by omega)
  have hs1 : n - 2 - (b - 1) = n - b - 1 := by omega
  rw [hs1] at hf1
  have hfn : n ! = n * (n - 1) * (n - 2)! := by
    have h1 : n ! = n * (n - 1)! := by
      have h := Nat.factorial_succ (n - 1)
      rwa [show n - 1 + 1 = n by omega] at h
    have h2 : (n - 1)! = (n - 1) * (n - 2)! := by
      have h := Nat.factorial_succ (n - 2)
      rwa [show n - 2 + 1 = n - 1 by omega] at h
    rw [h1, h2]
    ring
  have hfb : b ! = b * (b - 1)! := by
    have h := Nat.factorial_succ (b - 1)
    rwa [show b - 1 + 1 = b by omega] at h
  have hfnb : (n - b)! = (n - b) * (n - b - 1)! := by
    have h := Nat.factorial_succ (n - b - 1)
    rwa [show n - b - 1 + 1 = n - b by omega] at h
  have hprod : (n * (n - 1) * (n - 2).choose (b - 1)) * ((b - 1)! * (n - b - 1)!) =
      (b * (n - b) * n.choose b) * ((b - 1)! * (n - b - 1)!) := by
    calc
      (n * (n - 1) * (n - 2).choose (b - 1)) * ((b - 1)! * (n - b - 1)!)
          = n * (n - 1) * ((n - 2).choose (b - 1) * (b - 1)! * (n - b - 1)!) := by ring
      _ = n * (n - 1) * (n - 2)! := by rw [hf1]
      _ = n ! := hfn.symm
      _ = n.choose b * b ! * (n - b)! := hf2.symm
      _ = n.choose b * (b * (b - 1)!) * ((n - b) * (n - b - 1)!) := by rw [hfb, hfnb]
      _ = (b * (n - b) * n.choose b) * ((b - 1)! * (n - b - 1)!) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hprod

private lemma six_mul_choose_sq_lt_central (n b : ℕ) (hn : 496 ≤ n) (hb : b ≤ n) :
    6 * (n.choose b) ^ 2 < (2 * n).choose n := by
  set k := n / 2 with hk_def
  have hmid : n.choose b ≤ n.choose k := Nat.choose_le_middle b n
  suffices h : 6 * (n.choose k) ^ 2 < (2 * n).choose n by
    have hsq : (n.choose b) ^ 2 ≤ (n.choose k) ^ 2 := by
      rw [sq, sq]
      exact Nat.mul_le_mul hmid hmid
    omega
  have hk_ge : 248 ≤ k := by omega
  have hk_le : k + 4 ≤ n := by omega
  have hstep_left : ∀ j : ℕ, k - 4 ≤ j → j < k → 95 * n.choose (j + 1) ≤ 100 * n.choose j := by
    intro j hj1 hj2
    have hsr := Nat.choose_succ_right_eq n j
    have h1 : 95 * (n - j) ≤ 100 * (j + 1) := by omega
    have hmul : 95 * (n.choose (j + 1) * (j + 1)) ≤ 100 * (n.choose j * (j + 1)) := by
      calc
        95 * (n.choose (j + 1) * (j + 1)) = 95 * (n.choose j * (n - j)) := by rw [hsr]
        _ = n.choose j * (95 * (n - j)) := by ring
        _ ≤ n.choose j * (100 * (j + 1)) := Nat.mul_le_mul_left _ h1
        _ = 100 * (n.choose j * (j + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using hmul) (Nat.succ_pos j)
  have hstep_right : ∀ j : ℕ, k ≤ j → j < k + 4 → 95 * n.choose j ≤ 100 * n.choose (j + 1) := by
    intro j hj1 hj2
    have hsr := Nat.choose_succ_right_eq n j
    have h1 : 95 * (j + 1) ≤ 100 * (n - j) := by omega
    have hmul : 95 * (n.choose j * (n - j)) ≤ 100 * (n.choose (j + 1) * (n - j)) := by
      calc
        95 * (n.choose j * (n - j)) = 95 * (n.choose (j + 1) * (j + 1)) := by rw [hsr]
        _ = n.choose (j + 1) * (95 * (j + 1)) := by ring
        _ ≤ n.choose (j + 1) * (100 * (n - j)) := Nat.mul_le_mul_left _ h1
        _ = 100 * (n.choose (j + 1) * (n - j)) := by ring
    exact Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using hmul) (by omega)
  have hl1 : 95 * n.choose k ≤ 100 * n.choose (k - 1) := by
    have := hstep_left (k - 1) (by omega) (by omega)
    rwa [show k - 1 + 1 = k by omega] at this
  have hl2 : 90 * n.choose k ≤ 100 * n.choose (k - 2) := by
    have h2 := hstep_left (k - 2) (by omega) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega] at h2
    nlinarith
  have hl3 : 85 * n.choose k ≤ 100 * n.choose (k - 3) := by
    have h3 := hstep_left (k - 3) (by omega) (by omega)
    rw [show k - 3 + 1 = k - 2 by omega] at h3
    nlinarith
  have hl4 : 80 * n.choose k ≤ 100 * n.choose (k - 4) := by
    have h4 := hstep_left (k - 4) (by omega) (by omega)
    rw [show k - 4 + 1 = k - 3 by omega] at h4
    nlinarith
  have hr1 : 95 * n.choose k ≤ 100 * n.choose (k + 1) := hstep_right k le_rfl (by omega)
  have hr2 : 90 * n.choose k ≤ 100 * n.choose (k + 2) := by
    have h2 := hstep_right (k + 1) (by omega) (by omega)
    nlinarith
  have hr3 : 85 * n.choose k ≤ 100 * n.choose (k + 3) := by
    have h3 := hstep_right (k + 2) (by omega) (by omega)
    nlinarith
  have hr4 : 80 * n.choose k ≤ 100 * n.choose (k + 4) := by
    have h4 := hstep_right (k + 3) (by omega) (by omega)
    nlinarith
  set S : Finset ℕ := {k - 4, k - 3, k - 2, k - 1, k, k + 1, k + 2, k + 3, k + 4}
  have hSsub : S ⊆ Finset.range (n + 1) := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have hsum_le : ∑ i ∈ S, (n.choose i) ^ 2 ≤ (2 * n).choose n := by
    rw [← Nat.sum_range_choose_sq n]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => Nat.zero_le _)
  have hsum_eq : ∑ i ∈ S, (n.choose i) ^ 2 =
      (n.choose (k - 4)) ^ 2 + (n.choose (k - 3)) ^ 2 + (n.choose (k - 2)) ^ 2 +
      (n.choose (k - 1)) ^ 2 + (n.choose k) ^ 2 + (n.choose (k + 1)) ^ 2 +
      (n.choose (k + 2)) ^ 2 + (n.choose (k + 3)) ^ 2 + (n.choose (k + 4)) ^ 2 := by
    simp only [S]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
        Finset.sum_singleton]
    ring
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  have hpos2 : 0 < (n.choose k) ^ 2 := by rw [sq]; exact Nat.mul_pos hpos hpos
  have hsq_le : ∀ a c : ℕ, a * n.choose k ≤ 100 * c → a ^ 2 * (n.choose k) ^ 2 ≤ 10000 * c ^ 2 := by
    intro a c hac
    have := Nat.mul_le_mul hac hac
    nlinarith
  have h1 := hsq_le 95 _ hl1
  have h2 := hsq_le 90 _ hl2
  have h3 := hsq_le 85 _ hl3
  have h4 := hsq_le 80 _ hl4
  have h5 := hsq_le 95 _ hr1
  have h6 := hsq_le 90 _ hr2
  have h7 := hsq_le 85 _ hr3
  have h8 := hsq_le 80 _ hr4
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8
  omega

private lemma N_one_one_gt_two_fifths (n b : ℕ) (hn : 496 ≤ n) (hb0 : 0 < b) (hbn : b < n) :
    2 * ((2 * n).choose n : ℤ) < 5 * N n (b, n - b) (1, 1) := by
  rw [N_one_one n b (by omega) hb0 hbn]
  have hmain : (2 * n).choose n ≤ 4 * (2 * n - 2).choose (n - 1) := by
    have h := choose_two_n_sub_two_eq n (by omega)
    have hle : (2 * n - 1) * (2 * n).choose n ≤ (2 * n - 1) * (4 * (2 * n - 2).choose (n - 1)) := by
      have : (2 * n - 1) * (4 * (2 * n - 2).choose (n - 1)) =
          2 * (2 * (2 * n - 1) * (2 * n - 2).choose (n - 1)) := by ring
      rw [this, h]
      have : 2 * n - 1 ≤ 2 * n := by omega
      nlinarith
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  have hsub : 10 * (n - 2).choose (b - 1) ≤ 3 * n.choose b := by
    have h := choose_n_sub_two_eq n b hb0 hbn
    have h4b : 4 * b * (n - b) ≤ n * n := by
      have hsubz : ((n - b : ℕ) : ℤ) = (n : ℤ) - b := by omega
      have hsq : 0 ≤ ((b : ℤ) - ((n - b : ℕ) : ℤ)) ^ 2 := sq_nonneg _
      have h4z : 4 * (b : ℤ) * ((n - b : ℕ) : ℤ) ≤ (n : ℤ) * n := by nlinarith
      exact_mod_cast h4z
    have h10 : 10 * (b * (n - b)) ≤ 3 * (n * (n - 1)) := by
      have hn1 : n * (n - 1) + n = n * n := by
        have hns : n = (n - 1) + 1 := by omega
        conv_rhs => arg 2; rw [hns]
        ring
      nlinarith
    have hmul : n * (n - 1) * (10 * (n - 2).choose (b - 1)) ≤ n * (n - 1) * (3 * n.choose b) := by
      calc
        n * (n - 1) * (10 * (n - 2).choose (b - 1))
            = 10 * (n * (n - 1) * (n - 2).choose (b - 1)) := by ring
        _ = 10 * (b * (n - b) * n.choose b) := by rw [h]
        _ = (10 * (b * (n - b))) * n.choose b := by ring
        _ ≤ (3 * (n * (n - 1))) * n.choose b := Nat.mul_le_mul_right _ h10
        _ = n * (n - 1) * (3 * n.choose b) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))
  have h6 := six_mul_choose_sq_lt_central n b hn (by omega)
  have h10sub : 20 * (n - 2).choose (b - 1) * n.choose b < (2 * n).choose n := by
    have hmul : 10 * (n - 2).choose (b - 1) * n.choose b ≤ 3 * (n.choose b) ^ 2 := by
      calc
        10 * (n - 2).choose (b - 1) * n.choose b
            ≤ (3 * n.choose b) * n.choose b := Nat.mul_le_mul_right _ hsub
        _ = 3 * (n.choose b) ^ 2 := by ring
    have hmul2 : 20 * (n - 2).choose (b - 1) * n.choose b ≤ 6 * (n.choose b) ^ 2 := by
      calc
        20 * (n - 2).choose (b - 1) * n.choose b
            = 2 * (10 * (n - 2).choose (b - 1) * n.choose b) := by ring
        _ ≤ 2 * (3 * (n.choose b) ^ 2) := Nat.mul_le_mul_left 2 hmul
        _ = 6 * (n.choose b) ^ 2 := by ring
    exact lt_of_le_of_lt hmul2 h6
  have hmain_z : ((2 * n).choose n : ℤ) ≤ 4 * ((2 * n - 2).choose (n - 1) : ℤ) := by exact_mod_cast hmain
  have h10sub_z : 20 * ((n - 2).choose (b - 1) : ℤ) * (n.choose b : ℤ) < ((2 * n).choose n : ℤ) := by
    exact_mod_cast h10sub
  linarith

private lemma hypergeom_unimodal_step (n m a : ℕ) (hm : m ≤ n) (ha : 2 * a + 1 ≤ m) :
    m.choose a * (2 * n - m).choose (n - a) ≤ m.choose (a + 1) * (2 * n - m).choose (n - (a + 1)) := by
  have h1 := Nat.choose_succ_right_eq m a
  have h2 := Nat.choose_succ_right_eq (2 * n - m) (n - (a + 1))
  have ha1 : n - (a + 1) + 1 = n - a := by omega
  have ha2 : 2 * n - m - (n - (a + 1)) = n - m + a + 1 := by omega
  rw [ha1, ha2] at h2
  have hcmp : (a + 1) * (n - m + a + 1) ≤ (m - a) * (n - a) := by
    have h1z : ((a + 1 : ℕ) : ℤ) * ((n - m + a + 1 : ℕ) : ℤ) ≤
        ((m - a : ℕ) : ℤ) * ((n - a : ℕ) : ℤ) := by
      have hma : ((m - a : ℕ) : ℤ) = (m : ℤ) - a := by omega
      have hna : ((n - a : ℕ) : ℤ) = (n : ℤ) - a := by omega
      have hnm : ((n - m + a + 1 : ℕ) : ℤ) = (n : ℤ) - m + a + 1 := by omega
      rw [hma, hna, hnm]
      push_cast
      nlinarith
    exact_mod_cast h1z
  have hmul : (m.choose a * (2 * n - m).choose (n - a)) * ((a + 1) * (n - a)) ≤
      (m.choose (a + 1) * (2 * n - m).choose (n - (a + 1))) * ((a + 1) * (n - a)) := by
    calc
      (m.choose a * (2 * n - m).choose (n - a)) * ((a + 1) * (n - a))
          = (m.choose a * (a + 1)) * ((2 * n - m).choose (n - a) * (n - a)) := by ring
      _ = (m.choose a * (a + 1)) * ((2 * n - m).choose (n - (a + 1)) * (n - m + a + 1)) := by rw [h2]
      _ = m.choose a * (2 * n - m).choose (n - (a + 1)) * ((a + 1) * (n - m + a + 1)) := by ring
      _ ≤ m.choose a * (2 * n - m).choose (n - (a + 1)) * ((m - a) * (n - a)) :=
        Nat.mul_le_mul_left _ hcmp
      _ = (m.choose a * (m - a)) * ((2 * n - m).choose (n - (a + 1)) * (n - a)) := by ring
      _ = (m.choose (a + 1) * (a + 1)) * ((2 * n - m).choose (n - (a + 1)) * (n - a)) := by rw [h1]
      _ = (m.choose (a + 1) * (2 * n - m).choose (n - (a + 1))) * ((a + 1) * (n - a)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by nlinarith)

private lemma hypergeom_le_middle (n m a : ℕ) (hm : m ≤ n) (ha : a ≤ m) :
    m.choose a * (2 * n - m).choose (n - a) ≤ m.choose (m / 2) * (2 * n - m).choose (n - m / 2) := by
  have hsym : ∀ x, x ≤ m → m.choose (m - x) * (2 * n - m).choose (n - (m - x)) =
      m.choose x * (2 * n - m).choose (n - x) := by
    intro x hx
    rw [Nat.choose_symm hx]
    have h1 : 2 * n - m - (n - x) = n - (m - x) := by omega
    rw [← h1, Nat.choose_symm (by omega)]
  suffices hleft : ∀ x, x ≤ m / 2 →
      m.choose x * (2 * n - m).choose (n - x) ≤ m.choose (m / 2) * (2 * n - m).choose (n - m / 2) by
    by_cases h : a ≤ m / 2
    · exact hleft a h
    · rw [← hsym a ha]
      exact hleft (m - a) (by omega)
  intro x hx
  have hrec : ∀ d, x + d ≤ m / 2 →
      m.choose x * (2 * n - m).choose (n - x) ≤
        m.choose (x + d) * (2 * n - m).choose (n - (x + d)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      calc
        m.choose x * (2 * n - m).choose (n - x)
            ≤ m.choose (x + d) * (2 * n - m).choose (n - (x + d)) := ih (by omega)
        _ ≤ m.choose (x + d + 1) * (2 * n - m).choose (n - (x + d + 1)) :=
          hypergeom_unimodal_step n m (x + d) hm (by omega)
  simpa only [Nat.add_sub_of_le hx] using hrec (m / 2 - x) (by omega)

private lemma hypergeom_middle_step2 (n m : ℕ) (hmn : m + 2 ≤ n) :
    (m + 2).choose ((m + 2) / 2) * (2 * n - (m + 2)).choose (n - (m + 2) / 2) ≤
      m.choose (m / 2) * (2 * n - m).choose (n - m / 2) := by
  set j := m / 2 with hj_def
  have hj1 : (m + 2) / 2 = j + 1 := by omega
  rw [hj1]
  have hf1 := Nat.choose_mul_factorial_mul_factorial (n := m + 2) (k := j + 1) (by omega)
  have hf2 := Nat.choose_mul_factorial_mul_factorial (n := m) (k := j) (by omega)
  have hg1 := Nat.choose_mul_factorial_mul_factorial (n := 2 * n - (m + 2)) (k := n - (j + 1)) (by omega)
  have hg2 := Nat.choose_mul_factorial_mul_factorial (n := 2 * n - m) (k := n - j) (by omega)
  -- Express both products with common factorial factorials and compare the integer ratio directly.
  have hm2 : (m + 2)! = (m + 2) * (m + 1) * m ! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hjf : (j + 1)! = (j + 1) * j ! := Nat.factorial_succ j
  have hmj : (m + 2 - (j + 1))! = (m + 1 - j) * (m - j)! := by
    have : m + 2 - (j + 1) = (m - j) + 1 := by omega
    rw [this, Nat.factorial_succ]
    have : m - j + 1 = m + 1 - j := by omega
    rw [this]
  have h2nm : (2 * n - m)! = (2 * n - m) * (2 * n - m - 1) * (2 * n - (m + 2))! := by
    have h1 : (2 * n - m)! = (2 * n - m) * (2 * n - m - 1)! := by
      have h := Nat.factorial_succ (2 * n - m - 1)
      rwa [show 2 * n - m - 1 + 1 = 2 * n - m by omega] at h
    have h2 : (2 * n - m - 1)! = (2 * n - m - 1) * (2 * n - (m + 2))! := by
      have h := Nat.factorial_succ (2 * n - (m + 2))
      rwa [show 2 * n - (m + 2) + 1 = 2 * n - m - 1 by omega] at h
    rw [h1, h2]; ring
  have hnj : (n - j)! = (n - j) * (n - (j + 1))! := by
    have h := Nat.factorial_succ (n - (j + 1))
    rwa [show n - (j + 1) + 1 = n - j by omega] at h
  have h2nj : (2 * n - m - (n - j))! = (n - m + j) * (2 * n - (m + 2) - (n - (j + 1)))! := by
    have h := Nat.factorial_succ (2 * n - (m + 2) - (n - (j + 1)))
    have h1 : 2 * n - (m + 2) - (n - (j + 1)) + 1 = 2 * n - m - (n - j) := by omega
    have h2 : 2 * n - m - (n - j) = n - m + j := by omega
    rw [h1] at h
    conv_rhs at h => arg 1; rw [h2]
    exact h
  -- Ratio check: (m+2)(m+1)(n-j)(n-m+j) ≤ (j+1)(m+1-j)(2n-m)(2n-m-1)
  have hratio : (m + 2) * (m + 1) * (n - j) * (n - m + j) ≤
      (j + 1) * (m + 1 - j) * (2 * n - m) * (2 * n - m - 1) := by
    have hpar : m = 2 * j ∨ m = 2 * j + 1 := by omega
    rcases hpar with hm | hm
    · set q1 := n - j - 1
      have hL : (m + 2) * (m + 1) * (n - j) * (n - m + j) =
          2 * (j + 1) * (2 * j + 1) * (q1 + 1) * (q1 + 1) := by
        have h1 : m + 2 = 2 * (j + 1) := by omega
        have h2 : m + 1 = 2 * j + 1 := by omega
        have h3 : n - j = q1 + 1 := by omega
        have h4 : n - m + j = q1 + 1 := by omega
        rw [h1, h2, h3, h4]
      have hR : (j + 1) * (m + 1 - j) * (2 * n - m) * (2 * n - m - 1) =
          (j + 1) * (j + 1) * (2 * (q1 + 1)) * (2 * q1 + 1) := by
        have h1 : 2 * n - m - 1 = 2 * q1 + 1 := by omega
        have h2 : m + 1 - j = j + 1 := by omega
        have h3 : 2 * n - m = 2 * (q1 + 1) := by omega
        rw [h1, h2, h3]
      rw [hL, hR]
      have hjq : j + 1 ≤ q1 := by omega
      have hcmp : (2 * j + 1) * (q1 + 1) ≤ (j + 1) * (2 * q1 + 1) := by nlinarith only [hjq]
      calc
        2 * (j + 1) * (2 * j + 1) * (q1 + 1) * (q1 + 1)
            = (2 * (j + 1) * (q1 + 1)) * ((2 * j + 1) * (q1 + 1)) := by ring
        _ ≤ (2 * (j + 1) * (q1 + 1)) * ((j + 1) * (2 * q1 + 1)) := Nat.mul_le_mul_left _ hcmp
        _ = (j + 1) * (j + 1) * (2 * (q1 + 1)) * (2 * q1 + 1) := by ring
    · set q1 := n - j - 1
      have hL : (m + 2) * (m + 1) * (n - j) * (n - m + j) =
          (2 * j + 3) * (2 * (j + 1)) * (q1 + 1) * q1 := by
        have h1 : m + 2 = 2 * j + 3 := by omega
        have h2 : m + 1 = 2 * (j + 1) := by omega
        have h3 : n - j = q1 + 1 := by omega
        have h4 : n - m + j = q1 := by omega
        rw [h1, h2, h3, h4]
      have hR : (j + 1) * (m + 1 - j) * (2 * n - m) * (2 * n - m - 1) =
          (j + 1) * (j + 2) * (2 * q1 + 1) * (2 * q1) := by
        have h1 : 2 * n - m - 1 = 2 * q1 := by omega
        have h2 : m + 1 - j = j + 2 := by omega
        have h3 : 2 * n - m = 2 * q1 + 1 := by omega
        rw [h1, h2, h3]
      rw [hL, hR]
      have hjq : j + 2 ≤ q1 := by omega
      have hcmp : (2 * j + 3) * (q1 + 1) ≤ (j + 2) * (2 * q1 + 1) := by nlinarith only [hjq]
      calc
        (2 * j + 3) * (2 * (j + 1)) * (q1 + 1) * q1
            = (2 * (j + 1) * q1) * ((2 * j + 3) * (q1 + 1)) := by ring
        _ ≤ (2 * (j + 1) * q1) * ((j + 2) * (2 * q1 + 1)) := Nat.mul_le_mul_left _ hcmp
        _ = (j + 1) * (j + 2) * (2 * q1 + 1) * (2 * q1) := by ring
  set D := j ! * (m - j)! * (n - (j + 1))! * (2 * n - (m + 2) - (n - (j + 1)))!
  have hDpos : 0 < D := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)) (Nat.factorial_pos _)
  set C := (j + 1) * (m + 1 - j) * (2 * n - m) * (2 * n - m - 1)
  have hCpos : 0 < C := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hLHS : ((m + 2).choose (j + 1) * (2 * n - (m + 2)).choose (n - (j + 1))) * (C * D) =
      (m + 2) * (m + 1) * (2 * n - m) * (2 * n - m - 1) * (m ! * (2 * n - (m + 2))!) := by
    calc
      ((m + 2).choose (j + 1) * (2 * n - (m + 2)).choose (n - (j + 1))) * (C * D)
          = ((m + 2).choose (j + 1) * ((j + 1) * j !) * ((m + 1 - j) * (m - j)!)) *
            ((2 * n - (m + 2)).choose (n - (j + 1)) * (n - (j + 1))! *
              (2 * n - (m + 2) - (n - (j + 1)))!) * ((2 * n - m) * (2 * n - m - 1)) := by
            simp only [C, D]; ring
      _ = ((m + 2).choose (j + 1) * (j + 1)! * (m + 2 - (j + 1))!) *
          ((2 * n - (m + 2)).choose (n - (j + 1)) * (n - (j + 1))! *
            (2 * n - (m + 2) - (n - (j + 1)))!) * ((2 * n - m) * (2 * n - m - 1)) := by
            rw [← hjf, ← hmj]
      _ = (m + 2)! * (2 * n - (m + 2))! * ((2 * n - m) * (2 * n - m - 1)) := by rw [hf1, hg1]
      _ = (m + 2) * (m + 1) * (2 * n - m) * (2 * n - m - 1) * (m ! * (2 * n - (m + 2))!) := by
            rw [hm2]; ring
  have hRHS : (m.choose j * (2 * n - m).choose (n - j)) * ((n - j) * (n - m + j) * D) =
      (2 * n - m) * (2 * n - m - 1) * (m ! * (2 * n - (m + 2))!) := by
    calc
      (m.choose j * (2 * n - m).choose (n - j)) * ((n - j) * (n - m + j) * D)
          = (m.choose j * j ! * (m - j)!) *
            ((2 * n - m).choose (n - j) * ((n - j) * (n - (j + 1))!) *
              ((n - m + j) * (2 * n - (m + 2) - (n - (j + 1)))!)) := by
            simp only [D]; ring
      _ = (m.choose j * j ! * (m - j)!) *
          ((2 * n - m).choose (n - j) * (n - j)! * (2 * n - m - (n - j))!) := by
            rw [← hnj, ← h2nj]
      _ = m ! * (2 * n - m)! := by rw [hf2, hg2]
      _ = (2 * n - m) * (2 * n - m - 1) * (m ! * (2 * n - (m + 2))!) := by
            rw [h2nm]; ring
  have hKpos : 0 < (n - j) * (n - m + j) * (C * D) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos hCpos hDpos)
  have hmul : ((m + 2).choose (j + 1) * (2 * n - (m + 2)).choose (n - (j + 1))) *
      ((n - j) * (n - m + j) * (C * D)) ≤
      (m.choose j * (2 * n - m).choose (n - j)) * ((n - j) * (n - m + j) * (C * D)) := by
    have hL : ((m + 2).choose (j + 1) * (2 * n - (m + 2)).choose (n - (j + 1))) *
        ((n - j) * (n - m + j) * (C * D)) =
        ((m + 2) * (m + 1) * (n - j) * (n - m + j)) *
          ((2 * n - m) * (2 * n - m - 1) * (m ! * (2 * n - (m + 2))!)) := by
      calc
        _ = ((m + 2).choose (j + 1) * (2 * n - (m + 2)).choose (n - (j + 1))) * (C * D) *
            ((n - j) * (n - m + j)) := by ring
        _ = (m + 2) * (m + 1) * (2 * n - m) * (2 * n - m - 1) * (m ! * (2 * n - (m + 2))!) *
            ((n - j) * (n - m + j)) := by rw [hLHS]
        _ = _ := by ring
    have hR : (m.choose j * (2 * n - m).choose (n - j)) * ((n - j) * (n - m + j) * (C * D)) =
        C * ((2 * n - m) * (2 * n - m - 1) * (m ! * (2 * n - (m + 2))!)) := by
      calc
        _ = C * ((m.choose j * (2 * n - m).choose (n - j)) * ((n - j) * (n - m + j) * D)) := by ring
        _ = _ := by rw [hRHS]
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ hratio
  exact Nat.le_of_mul_le_mul_right hmul hKpos

private lemma hypergeom_le_base34 (n m : ℕ) (hm3 : 3 ≤ m) (hmn : m ≤ n) :
    m.choose (m / 2) * (2 * n - m).choose (n - m / 2) ≤
      max (3 * (2 * n - 3).choose (n - 1)) (6 * (2 * n - 4).choose (n - 2)) := by
  revert hm3 hmn
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm3 hmn
    by_cases h3 : m = 3
    · subst h3
      have : (3 : ℕ).choose (3 / 2) = 3 := by decide
      rw [this]
      exact le_max_left _ _
    · by_cases h4 : m = 4
      · subst h4
        have : (4 : ℕ).choose (4 / 2) = 6 := by decide
        rw [this]
        exact le_max_right _ _
      · have hm5 : 5 ≤ m := by omega
        have hstep := hypergeom_middle_step2 n (m - 2) (by omega)
        rw [show m - 2 + 2 = m by omega] at hstep
        exact hstep.trans (ih (m - 2) (by omega) (by omega) (by omega))

private lemma paths_mul_le_two_fifths (n a c : ℕ) (hn : 496 ≤ n) (ha : a ≤ n) (hc : c ≤ n)
    (hm : 2 ≤ a + c) (hmn : a + c ≤ n) (hne : (a, c) ≠ (1, 1)) :
    5 * ((a + c).choose a * (2 * n - (a + c)).choose (n - a)) ≤ 2 * (2 * n).choose n := by
  by_cases hm2 : a + c = 2
  · have hcases : a = 2 ∨ a = 0 := by
      have : a ≠ 1 := fun h1 => hne (by ext <;> dsimp <;> omega)
      omega
    have hval : (a + c).choose a * (2 * n - (a + c)).choose (n - a) = (2 * n - 2).choose (n - 2) := by
      rw [hm2]
      rcases hcases with rfl | rfl
      · simp
      · simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
        have hsym : (2 * n - 2).choose (2 * n - 2 - (n - 2)) = (2 * n - 2).choose (n - 2) :=
          Nat.choose_symm (by omega)
        rwa [show 2 * n - 2 - (n - 2) = n by omega] at hsym
    rw [hval]
    -- Show 4 * C(2n-2, n-2) ≤ C(2n, n)
    have hsr := Nat.choose_succ_right_eq (2 * n - 2) (n - 2)
    have hs1 : n - 2 + 1 = n - 1 := by omega
    have hs2 : 2 * n - 2 - (n - 2) = n := by omega
    rw [hs1, hs2] at hsr
    have hle1 : (2 * n - 2).choose (n - 2) ≤ (2 * n - 2).choose (n - 1) := by
      have : (2 * n - 2).choose (n - 2) * (n - 1) ≤ (2 * n - 2).choose (n - 1) * (n - 1) := by
        rw [hsr]
        exact Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have h2 := choose_two_n_sub_two_eq n (by omega)
    have hle2 : 5 * (2 * (2 * n - 1) * (2 * n - 2).choose (n - 1)) ≤
        2 * (2 * (2 * n - 1) * (2 * n).choose n) := by
      rw [h2]
      have : 5 * n ≤ 4 * (2 * n - 1) := by omega
      nlinarith
    have hle3 : 5 * (2 * n - 2).choose (n - 1) ≤ 2 * (2 * n).choose n := by
      exact Nat.le_of_mul_le_mul_left (by nlinarith) (show 0 < 2 * (2 * n - 1) by omega)
    omega
  · have hm3 : 3 ≤ a + c := by omega
    have h1 := hypergeom_le_middle n (a + c) a hmn (by omega)
    have h2 := hypergeom_le_base34 n (a + c) hm3 hmn
    have h3 : 5 * (3 * (2 * n - 3).choose (n - 1)) ≤ 2 * (2 * n).choose n := by
      -- (2n - 3).choose (n - 1) = (1/2) * (2n - 2).choose (n - 1)
      have heq := two_mul_choose_two_n_sub_one (n - 1) (by omega)
      have h2n : 2 * (n - 1) = 2 * n - 2 := by omega
      have h2n1 : 2 * (n - 1) - 1 = 2 * n - 3 := by omega
      have hn1 : n - 1 - 1 = n - 2 := by omega
      rw [h2n1, h2n, hn1] at heq
      have hsym : (2 * n - 3).choose (n - 1) = (2 * n - 3).choose (n - 2) := by
        have : 2 * n - 3 - (n - 2) = n - 1 := by omega
        rw [← this]
        exact Nat.choose_symm (by omega)
      rw [hsym]
      have h2eq := choose_two_n_sub_two_eq n (by omega)
      have hmul' : 4 * (2 * n - 1) * (5 * (3 * (2 * n - 3).choose (n - 2))) ≤
          4 * (2 * n - 1) * (2 * (2 * n).choose n) := by
        calc
          4 * (2 * n - 1) * (5 * (3 * (2 * n - 3).choose (n - 2)))
              = 15 * (2 * (2 * n - 1) * (2 * (2 * n - 3).choose (n - 2))) := by ring
          _ = 15 * (2 * (2 * n - 1) * (2 * n - 2).choose (n - 1)) := by rw [heq]
          _ = 15 * (n * (2 * n).choose n) := by rw [h2eq]
          _ = (15 * n) * (2 * n).choose n := by ring
          _ ≤ (8 * (2 * n - 1)) * (2 * n).choose n := Nat.mul_le_mul_right _ (by omega)
          _ = 4 * (2 * n - 1) * (2 * (2 * n).choose n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul' (by omega)
    have h4 : 5 * (6 * (2 * n - 4).choose (n - 2)) ≤ 2 * (2 * n).choose n := by
      have h2a := choose_two_n_sub_two_eq (n - 1) (by omega)
      have h2b := choose_two_n_sub_two_eq n (by omega)
      have h2n2 : 2 * (n - 1) = 2 * n - 2 := by omega
      have h2n3 : 2 * (n - 1) - 1 = 2 * n - 3 := by omega
      have h2n4 : 2 * (n - 1) - 2 = 2 * n - 4 := by omega
      have hn2 : n - 1 - 1 = n - 2 := by omega
      rw [h2n4, h2n3, h2n2, hn2] at h2a
      have hmul : 4 * (2 * n - 1) * (2 * n - 3) * (5 * (6 * (2 * n - 4).choose (n - 2))) ≤
          4 * (2 * n - 1) * (2 * n - 3) * (2 * (2 * n).choose n) := by
        calc
          4 * (2 * n - 1) * (2 * n - 3) * (5 * (6 * (2 * n - 4).choose (n - 2)))
              = 30 * (2 * (2 * n - 1)) * (2 * (2 * n - 3) * (2 * n - 4).choose (n - 2)) := by ring
          _ = 30 * (2 * (2 * n - 1)) * ((n - 1) * (2 * n - 2).choose (n - 1)) := by rw [h2a]
          _ = 30 * (n - 1) * (2 * (2 * n - 1) * (2 * n - 2).choose (n - 1)) := by ring
          _ = 30 * (n - 1) * (n * (2 * n).choose n) := by rw [h2b]
          _ = (30 * n * (n - 1)) * (2 * n).choose n := by ring
          _ ≤ (8 * (2 * n - 1) * (2 * n - 3)) * (2 * n).choose n := by
            apply Nat.mul_le_mul_right
            set k := n - 2
            have hk : 494 ≤ k := by omega
            have hL : 30 * n * (n - 1) = 30 * (k + 2) * (k + 1) := by
              have h1 : n - 1 = k + 1 := by omega
              have h2 : n = k + 2 := by omega
              rw [h1, h2]
            have hR : 8 * (2 * n - 1) * (2 * n - 3) = 8 * (2 * k + 3) * (2 * k + 1) := by
              have h1 : 2 * n - 1 = 2 * k + 3 := by omega
              have h2 : 2 * n - 3 = 2 * k + 1 := by omega
              rw [h1, h2]
            rw [hL, hR]
            nlinarith only [hk]
          _ = 4 * (2 * n - 1) * (2 * n - 3) * (2 * (2 * n).choose n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    have hmax : 5 * max (3 * (2 * n - 3).choose (n - 1)) (6 * (2 * n - 4).choose (n - 2)) ≤
        2 * (2 * n).choose n := by
      rcases le_total (3 * (2 * n - 3).choose (n - 1)) (6 * (2 * n - 4).choose (n - 2)) with hle | hle
      · rw [max_eq_right hle]; exact h4
      · rw [max_eq_left hle]; exact h3
    calc
      5 * ((a + c).choose a * (2 * n - (a + c)).choose (n - a))
          ≤ 5 * ((a + c).choose ((a + c) / 2) * (2 * n - (a + c)).choose (n - (a + c) / 2)) :=
            Nat.mul_le_mul_left 5 h1
      _ ≤ 5 * max (3 * (2 * n - 3).choose (n - 1)) (6 * (2 * n - 4).choose (n - 2)) :=
            Nat.mul_le_mul_left 5 h2
      _ ≤ 2 * (2 * n).choose n := hmax

/-! ### Part 3: Robbins' Stirling bounds, entropy & exponential inequalities -/

private lemma log_stirlingSeq_sub_le (m : ℕ) (hm : 0 < m) :
    Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hstep : ∀ k : ℕ, Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k)) ≤
      1 / (12 * (m : ℝ)) := by
    intro k
    let f : ℕ → ℝ := fun j => Real.log (Stirling.stirlingSeq (m + j))
    let g : ℕ → ℝ := fun j => 1 / (12 * ((m + j : ℕ) : ℝ))
    have hfg : ∀ j ∈ Finset.range k, f j - f (j + 1) ≤ g j - g (j + 1) := by
      intro j _
      have hs := Stirling.log_stirlingSeq_sdiff_le (m + j)
      have hdiff : g j - g (j + 1) = 1 / (12 * ((m + j : ℕ) : ℝ) * (((m + j : ℕ) : ℝ) + 1)) := by
        simp only [g, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      rw [hdiff]
      simpa only [f, Nat.add_assoc] using hs
    have hsum := Finset.sum_le_sum hfg
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    simp only [f, g, Nat.add_zero] at hsum
    have hgk : 0 ≤ 1 / (12 * ((m + k : ℕ) : ℝ)) := by positivity
    linarith
  have htend : Filter.Tendsto
      (fun k : ℕ => Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k)))
      Filter.atTop (nhds (Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi))) := by
    have h1 : Filter.Tendsto (fun k : ℕ => Stirling.stirlingSeq (m + k))
        Filter.atTop (nhds (Real.sqrt Real.pi)) := by
      have := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat m)
      simpa only [Function.comp_def, add_comm] using this
    have h2 := (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp h1
    exact tendsto_const_nhds.sub h2
  exact le_of_tendsto htend (Filter.Eventually.of_forall hstep)

private lemma le_log_stirlingSeq_sub (m : ℕ) (hm : 0 < m) :
    1 / (12 * (m : ℝ) + 1) ≤ Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi) := by
  have hstep1 : ∀ j : ℕ, 1 ≤ j →
      1 / (12 * (j : ℝ) + 1) - 1 / (12 * ((j + 1 : ℕ) : ℝ) + 1) ≤
        Real.log (Stirling.stirlingSeq j) - Real.log (Stirling.stirlingSeq (j + 1)) := by
    intro j hj
    have hsum := Stirling.log_stirlingSeq_sdiff_hasSum (j - 1)
    have hj1 : j - 1 + 1 = j := by omega
    have hj2 : j - 1 + 2 = j + 1 := by omega
    rw [hj1, hj2] at hsum
    have hterm0 : (1 : ℝ) / (3 * (2 * (j : ℝ) + 1) ^ 2) ≤
        Real.log (Stirling.stirlingSeq j) - Real.log (Stirling.stirlingSeq (j + 1)) := by
      have h0 := sum_le_hasSum ({0} : Finset ℕ) (fun k _ => by positivity) hsum
      simp only [Finset.sum_singleton, zero_add, Nat.cast_one, pow_one] at h0
      have heq : (1 : ℝ) / (2 * 1 + 1) * (1 / (2 * (j : ℝ) + 1)) ^ 2 =
          1 / (3 * (2 * (j : ℝ) + 1) ^ 2) := by
        rw [div_pow, one_pow, div_mul_div_comm, one_mul]
        norm_num
      rwa [heq] at h0
    have halg : 1 / (12 * (j : ℝ) + 1) - 1 / (12 * ((j + 1 : ℕ) : ℝ) + 1) ≤
        1 / (3 * (2 * (j : ℝ) + 1) ^ 2) := by
      have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
      push_cast
      rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact halg.trans hterm0
  have htele : ∀ k : ℕ,
      1 / (12 * (m : ℝ) + 1) - 1 / (12 * ((m + k : ℕ) : ℝ) + 1) ≤
        Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k)) := by
    intro k
    let f : ℕ → ℝ := fun j => Real.log (Stirling.stirlingSeq (m + j))
    let g : ℕ → ℝ := fun j => 1 / (12 * ((m + j : ℕ) : ℝ) + 1)
    have hfg : ∀ j ∈ Finset.range k, g j - g (j + 1) ≤ f j - f (j + 1) := by
      intro j _
      simpa only [f, g, Nat.add_assoc] using hstep1 (m + j) (by omega)
    have hsum := Finset.sum_le_sum hfg
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    simpa only [f, g, Nat.add_zero] using hsum
  have htend_rhs : Filter.Tendsto
      (fun k : ℕ => Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + k)))
      Filter.atTop (nhds (Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi))) := by
    have h1 : Filter.Tendsto (fun k : ℕ => Stirling.stirlingSeq (m + k))
        Filter.atTop (nhds (Real.sqrt Real.pi)) := by
      have := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat m)
      simpa only [Function.comp_def, add_comm] using this
    have h2 := (Real.continuousAt_log (by positivity : Real.sqrt Real.pi ≠ 0)).tendsto.comp h1
    exact tendsto_const_nhds.sub h2
  have htend_lhs : Filter.Tendsto
      (fun k : ℕ => 1 / (12 * (m : ℝ) + 1) - 1 / (12 * ((m + k : ℕ) : ℝ) + 1))
      Filter.atTop (nhds (1 / (12 * (m : ℝ) + 1))) := by
    have hden : Filter.Tendsto (fun k : ℕ => 12 * ((m + k : ℕ) : ℝ) + 1)
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun k : ℕ => ((m + k : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat m)
        simpa only [Function.comp_def, add_comm] using this
      exact Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ)
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 12) h1)
    have hzero : Filter.Tendsto (fun k : ℕ => 1 / (12 * ((m + k : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall htele)

private lemma entropy_lower_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ^ 2 + x ^ 4 / 6 ≤ (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t - (2 / 3) * t ^ 3
  let h : ℝ → ℝ := fun t => (1 - t) * Real.log (1 - t) + (1 + t) * Real.log (1 + t) - t ^ 2 - t ^ 4 / 6
  have hg_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (2 * t ^ 4 / (1 - t ^ 2)) t := by
    intro t ⟨ht0, ht1⟩
    have h1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t :=
      ((hasDerivAt_id' t).const_add 1).log (by linarith)
    have h2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t :=
      ((hasDerivAt_id' t).const_sub 1).log (by linarith)
    have h3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have h4 : HasDerivAt (fun s : ℝ => (2 / 3) * s ^ 3) (2 * t ^ 2) t := by
      have hraw := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
      have hd : (2 / 3 : ℝ) * (((3 : ℕ) : ℝ) * t ^ (3 - 1)) = 2 * t ^ 2 := by norm_num; ring
      rwa [hd] at hraw
    have hall := ((h1.fun_sub h2).fun_sub h3).fun_sub h4
    have hd : 1 / (1 + t) - (-1 / (1 - t)) - 2 - 2 * t ^ 2 = 2 * t ^ 4 / (1 - t ^ 2) := by
      field_simp [show (1 : ℝ) + t ≠ 0 by linarith, show (1 : ℝ) - t ≠ 0 by linarith,
        show (1 : ℝ) - t ^ 2 ≠ 0 by nlinarith]
      ring
    rwa [hd] at hall
  have hg_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ g t := by
    have hmono : MonotoneOn g (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        positivity
    intro t ht
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hmono ⟨le_rfl, by norm_num⟩ ht ht.1
  have hh_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt h (g t) t := by
    intro t ⟨ht0, ht1⟩
    have h1 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s)) (-Real.log (1 - t) - 1) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
      have hb : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := ha.log (by linarith)
      have hraw := ha.fun_mul hb
      have hd : -1 * Real.log (1 - t) + (1 - t) * (-1 / (1 - t)) = -Real.log (1 - t) - 1 := by
        field_simp [show (1 : ℝ) - t ≠ 0 by linarith]
        ring
      rwa [hd] at hraw
    have h2 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s)) (Real.log (1 + t) + 1) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      have hb : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := ha.log (by linarith)
      have hraw := ha.fun_mul hb
      have hd : 1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t)) = Real.log (1 + t) + 1 := by
        field_simp [show (1 : ℝ) + t ≠ 0 by linarith]
      rwa [hd] at hraw
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      have hraw := hasDerivAt_pow 2 t
      have hd : ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t := by norm_num
      rwa [hd] at hraw
    have h4 : HasDerivAt (fun s : ℝ => s ^ 4 / 6) ((2 / 3) * t ^ 3) t := by
      have hraw := (hasDerivAt_pow 4 t).div_const (6 : ℝ)
      have hd : ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 6 = (2 / 3) * t ^ 3 := by norm_num; ring
      rwa [hd] at hraw
    have hall := ((h1.fun_add h2).fun_sub h3).fun_sub h4
    have hd : -Real.log (1 - t) - 1 + (Real.log (1 + t) + 1) - 2 * t - (2 / 3) * t ^ 3 = g t := by
      simp only [g]; ring
    rwa [hd] at hall
  have hh_mono : MonotoneOn h (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hh_deriv t ht').deriv]
      exact hg_nonneg t ht'
  have h0 : h 0 = 0 := by simp [h]
  have hxmem : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have hge := hh_mono ⟨le_rfl, by norm_num⟩ hxmem hx0
  rw [h0] at hge
  simp only [h] at hge
  linarith

private lemma poly3_le_exp (z : ℝ) : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 ≤ Real.exp z := by
  let f : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  let f' : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  have hf'_deriv : ∀ t : ℝ, HasDerivAt f' (Real.exp t - (1 + t)) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2) (1 + t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have hraw := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        have hd : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by norm_num
        rwa [hd] at hraw
      exact ha.fun_add hb
    exact h1.fun_sub h2
  have hf'_mono : Monotone f' := by
    apply monotone_of_deriv_nonneg (fun t => (hf'_deriv t).differentiableAt)
    intro t
    rw [(hf'_deriv t).deriv]
    linarith [Real.add_one_le_exp t]
  have hf'_zero : f' 0 = 0 := by simp [f']
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2 + s ^ 3 / 6) (1 + t + t ^ 2 / 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have hraw := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        have hd : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by norm_num
        rwa [hd] at hraw
      have hc : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
        have hraw := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
        have hd : ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 = t ^ 2 / 2 := by norm_num; ring
        rwa [hd] at hraw
      exact (ha.fun_add hb).fun_add hc
    exact h1.fun_sub h2
  have hf0 : f 0 = 0 := by simp [f]
  suffices 0 ≤ f z by simp only [f] at this; linarith
  by_cases hz : 0 ≤ z
  · have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hf_deriv t).deriv, ← hf'_zero]
        exact hf'_mono (Set.mem_Ici.mp (interior_subset ht))
    rw [← hf0]
    exact hmono (Set.mem_Ici.mpr le_rfl) hz hz
  · push Not at hz
    have hanti : AntitoneOn f (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
      · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hf_deriv t).deriv, ← hf'_zero]
        exact hf'_mono (Set.mem_Iic.mp (interior_subset ht))
    rw [← hf0]
    exact hanti hz.le (Set.mem_Iic.mpr le_rfl) hz.le

/-! ### Part 4: Pure polynomial positivity for `u ≥ 0` and `0 < t ≤ 107 / 2383` -/

private lemma poly_case_A (u t : ℝ) (hu : (17 : ℝ) / 20 ≤ u) (ht0 : 0 ≤ t) (ht1 : t ≤ 107 / 2383) :
    (3083 : ℝ) / 6582 * (4 + (4011 / 1000) * t ^ 2) * (u + t) ^ 2 <
      (1 + t * u) ^ 2 * (1 + (2 * u ^ 2 - 1) + (2 * u ^ 2 - 1) ^ 2 / 2 + (2 * u ^ 2 - 1) ^ 3 / 6) := by
  set z0 : ℝ := 2 * u ^ 2 - 1
  set v : ℝ := u - 17 / 20
  have hv : 0 ≤ v := by simp only [v]; linarith
  have hu_eq : u = 17 / 20 + v := by ring
  have hg_pos : 0 < 1 + z0 + z0 ^ 2 / 2 + z0 ^ 3 / 6 := by
    have hz0 : (0 : ℝ) < z0 := by simp only [z0]; nlinarith
    positivity
  have htu_nn : 0 ≤ t * u := mul_nonneg ht0 (by linarith)
  have h1tu : (1 : ℝ) ≤ (1 + t * u) ^ 2 := by nlinarith only [htu_nn]
  have hC : (3083 : ℝ) / 6582 * (4 + (4011 / 1000) * t ^ 2) ≤ 188 / 100 := by
    have ht2 : t ^ 2 ≤ (107 / 2383 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hut : (u + t) ^ 2 ≤ (u + 1 / 22) ^ 2 := by
    have h1 : t ≤ 1 / 22 := by linarith
    have h2 : 0 ≤ u + t := by linarith
    nlinarith
  have hdiff : (1 + z0 + z0 ^ 2 / 2 + z0 ^ 3 / 6) - (188 / 100 : ℝ) * (u + 1 / 22) ^ 2 =
      297615449 / 5808000000 + (8284027 / 4400000) * v + (76481 / 8000) * v ^ 2 +
      (4913 / 300) * v ^ 3 + (289 / 20) * v ^ 4 + (34 / 5) * v ^ 5 + (4 / 3) * v ^ 6 := by
    simp only [z0, hu_eq]
    ring
  have hstrict : (188 / 100 : ℝ) * (u + 1 / 22) ^ 2 < 1 + z0 + z0 ^ 2 / 2 + z0 ^ 3 / 6 := by
    have hpos : (0 : ℝ) < 297615449 / 5808000000 + (8284027 / 4400000) * v + (76481 / 8000) * v ^ 2 +
        (4913 / 300) * v ^ 3 + (289 / 20) * v ^ 4 + (34 / 5) * v ^ 5 + (4 / 3) * v ^ 6 := by
      positivity
    linarith
  have h1 : (3083 : ℝ) / 6582 * (4 + (4011 / 1000) * t ^ 2) * (u + t) ^ 2 ≤
      (188 / 100 : ℝ) * (u + 1 / 22) ^ 2 := by
    have hnn1 : 0 ≤ (u + t) ^ 2 := sq_nonneg _
    nlinarith
  have h2 : 1 + z0 + z0 ^ 2 / 2 + z0 ^ 3 / 6 ≤
      (1 + t * u) ^ 2 * (1 + z0 + z0 ^ 2 / 2 + z0 ^ 3 / 6) := by nlinarith
  linarith

private lemma poly_case_B2 (u : ℝ) (hu0 : 0 ≤ u) :
    let t_s : ℝ := 107 / 2383
    let K_s : ℝ := 3083 / 6582
    let z0 : ℝ := 2 * u ^ 2 - 1
    let gz0 : ℝ := 1 + z0 + z0 ^ 2 / 2 + z0 ^ 3 / 6
    let gpz0 : ℝ := 1 + z0 + z0 ^ 2 / 2
    let dz_c : ℝ := (2 * ((27 : ℝ) / 40) ^ 2 * u ^ 2 - ((27 : ℝ) / 40) ^ 4) / 3 + 749 / 1000
    0 < (1 + t_s * u) ^ 2 * gz0 + (1 + 2 * t_s * u) * gpz0 * dz_c * t_s ^ 2 -
        K_s * (4 + (4011 / 1000) * t_s ^ 2) * (u + t_s) ^ 2 := by
  intro t_s K_s z0 gz0 gpz0 dz_c
  set P_lb : ℝ :=
    660467 / 2000000 - (10828 / 78125) * u - (8764043 / 10000000) * u ^ 2 +
    (449151 / 5000000) * u ^ 3 + (11893 / 2500000) * u ^ 4 + (2461 / 10000000) * u ^ 5 +
    (13345581 / 10000000) * u ^ 6 + (119847 / 1000000) * u ^ 7 + (26881 / 10000000) * u ^ 8
  have hge_lb : P_lb ≤
      (1 + t_s * u) ^ 2 * gz0 + (1 + 2 * t_s * u) * gpz0 * dz_c * t_s ^ 2 -
        K_s * (4 + (4011 / 1000) * t_s ^ 2) * (u + t_s) ^ 2 := by
    have hexpand :
        ((1 + t_s * u) ^ 2 * gz0 + (1 + 2 * t_s * u) * gpz0 * dz_c * t_s ^ 2 -
          K_s * (4 + (4011 / 1000) * t_s ^ 2) * (u + t_s) ^ 2) - P_lb =
        ((1 / 3 + (749 / 1000 - (27 / 40) ^ 4 / 3) * t_s ^ 2 / 2 -
          K_s * (4 + 4011 / 1000 * t_s ^ 2) * t_s ^ 2) - 660467 / 2000000) +
        ((2 / 3 * t_s + (749 / 1000 - (27 / 40) ^ 4 / 3) * t_s ^ 3 -
          2 * K_s * (4 + 4011 / 1000 * t_s ^ 2) * t_s) + 10828 / 78125) * u +
        ((1 + 1 / 3 * t_s ^ 2 + (2 * (27 / 40) ^ 2 / 3) * t_s ^ 2 / 2 -
          K_s * (4 + 4011 / 1000 * t_s ^ 2)) + 8764043 / 10000000) * u ^ 2 +
        ((2 * t_s + (2 * (27 / 40) ^ 2 / 3) * t_s ^ 3) - 449151 / 5000000) * u ^ 3 +
        ((t_s ^ 2 + 2 * (749 / 1000 - (27 / 40) ^ 4 / 3) * t_s ^ 2) - 11893 / 2500000) * u ^ 4 +
        ((4 * (749 / 1000 - (27 / 40) ^ 4 / 3) * t_s ^ 3) - 2461 / 10000000) * u ^ 5 +
        ((4 / 3 + 2 * (2 * (27 / 40) ^ 2 / 3) * t_s ^ 2) - 13345581 / 10000000) * u ^ 6 +
        ((8 / 3 * t_s + 4 * (2 * (27 / 40) ^ 2 / 3) * t_s ^ 3) - 119847 / 1000000) * u ^ 7 +
        ((4 / 3 * t_s ^ 2) - 26881 / 10000000) * u ^ 8 := by
      simp only [t_s, K_s, z0, gz0, gpz0, dz_c, P_lb]
      ring
    have hc0 : (0 : ℝ) ≤ (1 / 3 + (749 / 1000 - (27 / 40) ^ 4 / 3) * t_s ^ 2 / 2 -
        K_s * (4 + 4011 / 1000 * t_s ^ 2) * t_s ^ 2) - 660467 / 2000000 := by
      simp only [t_s, K_s]; norm_num
    have hc1 : (0 : ℝ) ≤ (2 / 3 * t_s + (749 / 1000 - (27 / 40) ^ 4 / 3) * t_s ^ 3 -
        2 * K_s * (4 + 4011 / 1000 * t_s ^ 2) * t_s) + 10828 / 78125 := by
      simp only [t_s, K_s]; norm_num
    have hc2 : (0 : ℝ) ≤ (1 + 1 / 3 * t_s ^ 2 + (2 * (27 / 40) ^ 2 / 3) * t_s ^ 2 / 2 -
        K_s * (4 + 4011 / 1000 * t_s ^ 2)) + 8764043 / 10000000 := by
      simp only [t_s, K_s]; norm_num
    have hc3 : (0 : ℝ) ≤ (2 * t_s + (2 * (27 / 40) ^ 2 / 3) * t_s ^ 3) - 449151 / 5000000 := by
      simp only [t_s]; norm_num
    have hc4 : (0 : ℝ) ≤ (t_s ^ 2 + 2 * (749 / 1000 - (27 / 40) ^ 4 / 3) * t_s ^ 2) - 11893 / 2500000 := by
      simp only [t_s]; norm_num
    have hc5 : (0 : ℝ) ≤ 4 * (749 / 1000 - (27 / 40) ^ 4 / 3) * t_s ^ 3 - 2461 / 10000000 := by
      simp only [t_s]; norm_num
    have hc6 : (0 : ℝ) ≤ (4 / 3 + 2 * (2 * (27 / 40) ^ 2 / 3) * t_s ^ 2) - 13345581 / 10000000 := by
      simp only [t_s]; norm_num
    have hc7 : (0 : ℝ) ≤ (8 / 3 * t_s + 4 * (2 * (27 / 40) ^ 2 / 3) * t_s ^ 3) - 119847 / 1000000 := by
      simp only [t_s]; norm_num
    have hc8 : (0 : ℝ) ≤ 4 / 3 * t_s ^ 2 - 26881 / 10000000 := by
      simp only [t_s]; norm_num
    have hdiff_nn : 0 ≤ ((1 + t_s * u) ^ 2 * gz0 + (1 + 2 * t_s * u) * gpz0 * dz_c * t_s ^ 2 -
        K_s * (4 + (4011 / 1000) * t_s ^ 2) * (u + t_s) ^ 2) - P_lb := by
      rw [hexpand]
      positivity
    linarith
  have hlb_pos : 0 < P_lb := by
    have hident : P_lb =
        14545300808998372813799873261471 / 2374212879265535960883200000000000000 +
        (1 / 2) * (u - 31 / 46 + 1751481084396977 / 1089544143040000000) ^ 2 +
        (u - 31 / 46) ^ 2 * (
          21743633076412723 / 94742968960000000 +
          (1911599929417867 / 1029814880000000) * u +
          (88335201144737 / 44774560000000) * u ^ 2 +
          (239151868549 / 121670000000) * u ^ 3 +
          (31734783759 / 21160000000) * u ^ 4 +
          (28398121 / 230000000) * u ^ 5 +
          (26881 / 10000000) * u ^ 6) := by
      simp only [P_lb]
      ring
    rw [hident]
    positivity
  linarith

private lemma poly_main (u t : ℝ) (hu0 : 0 ≤ u) (ht0 : 0 < t) (ht1 : t ≤ 107 / 2383) :
    let K_s : ℝ := 3083 / 6582
    let z : ℝ := 2 * u ^ 2 - 1 + (u ^ 4 / 3 + 749 / 1000) * t ^ 2
    K_s * (4 + (4011 / 1000) * t ^ 2) * (u + t) ^ 2 <
      (1 + t * u) ^ 2 * (1 + z + z ^ 2 / 2 + z ^ 3 / 6) := by
  intro K_s z
  set z0 : ℝ := 2 * u ^ 2 - 1
  set gz0 : ℝ := 1 + z0 + z0 ^ 2 / 2 + z0 ^ 3 / 6
  set gpz0 : ℝ := 1 + z0 + z0 ^ 2 / 2
  set dz : ℝ := (u ^ 4 / 3 + 749 / 1000) * t ^ 2
  have hz_eq : z = z0 + dz := by simp only [z, z0, dz]
  have hdz_nn : 0 ≤ dz := by simp only [dz]; positivity
  have hg_step : gz0 + gpz0 * dz ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
    have hident : (1 + z + z ^ 2 / 2 + z ^ 3 / 6) - (gz0 + gpz0 * dz) =
        u ^ 2 * dz ^ 2 + dz ^ 3 / 6 := by
      rw [hz_eq]; simp only [gz0, gpz0, z0]; ring
    have hnn : 0 ≤ u ^ 2 * dz ^ 2 + dz ^ 3 / 6 := by positivity
    linarith
  by_cases hu : (17 : ℝ) / 20 ≤ u
  · have hA := poly_case_A u t hu ht0.le ht1
    have hgpz_nn : 0 ≤ gpz0 := by
      have : gpz0 = (z0 + 1) ^ 2 / 2 + 1 / 2 := by simp only [gpz0]; ring
      rw [this]; positivity
    have hmono : (1 + t * u) ^ 2 * gz0 ≤ (1 + t * u) ^ 2 * (1 + z + z ^ 2 / 2 + z ^ 3 / 6) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hgd : 0 ≤ gpz0 * dz := mul_nonneg hgpz_nn hdz_nn
      linarith only [hg_step, hgd]
    exact lt_of_lt_of_le hA hmono
  · push Not at hu
    set t_s : ℝ := 107 / 2383
    set dz_c : ℝ := (2 * ((27 : ℝ) / 40) ^ 2 * u ^ 2 - ((27 : ℝ) / 40) ^ 4) / 3 + 749 / 1000
    have hdz_ge : dz_c * t ^ 2 ≤ dz := by
      have hu4 : 2 * ((27 : ℝ) / 40) ^ 2 * u ^ 2 - ((27 : ℝ) / 40) ^ 4 ≤ u ^ 4 := by
        have : 0 ≤ (u ^ 2 - ((27 : ℝ) / 40) ^ 2) ^ 2 := sq_nonneg _
        linarith only [this]
      have h1 : dz_c ≤ u ^ 4 / 3 + 749 / 1000 := by simp only [dz_c]; linarith only [hu4]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
    have hdzc_pos : 0 < dz_c := by
      have h1 : (0 : ℝ) < 749 / 1000 - ((27 : ℝ) / 40) ^ 4 / 3 := by norm_num
      have h2 : (0 : ℝ) ≤ 2 * ((27 : ℝ) / 40) ^ 2 * u ^ 2 / 3 := by positivity
      simp only [dz_c]; linarith only [h1, h2]
    have hgpz_pos : 0 < gpz0 := by
      have : gpz0 = (z0 + 1) ^ 2 / 2 + 1 / 2 := by simp only [gpz0]; ring
      rw [this]; positivity
    have h1tu_ge : 1 + 2 * t * u ≤ (1 + t * u) ^ 2 := by nlinarith only [sq_nonneg (t * u)]
    have hrhs_ge : (1 + t * u) ^ 2 * gz0 + (1 + 2 * t * u) * gpz0 * dz_c * t ^ 2 ≤
        (1 + t * u) ^ 2 * (1 + z + z ^ 2 / 2 + z ^ 3 / 6) := by
      have h1 : (1 + 2 * t * u) * (gpz0 * (dz_c * t ^ 2)) ≤ (1 + t * u) ^ 2 * (gpz0 * dz) := by
        apply mul_le_mul h1tu_ge (mul_le_mul_of_nonneg_left hdz_ge hgpz_pos.le)
          (by positivity) (sq_nonneg _)
      have h2 : (1 + t * u) ^ 2 * (gz0 + gpz0 * dz) ≤
          (1 + t * u) ^ 2 * (1 + z + z ^ 2 / 2 + z ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left hg_step (sq_nonneg _)
      linarith only [h1, h2]
    have hlhs_le : K_s * (4 + (4011 / 1000) * t ^ 2) * (u + t) ^ 2 ≤
        K_s * (4 * (u + t) ^ 2 + (4011 / 1000) * t ^ 2 * (u + t_s) ^ 2) := by
      have h1 : (u + t) ^ 2 ≤ (u + t_s) ^ 2 := by nlinarith only [hu0, ht0, ht1]
      have h2 : 0 ≤ K_s * ((4011 / 1000) * t ^ 2) := by simp only [K_s]; positivity
      have h3 := mul_le_mul_of_nonneg_left h1 h2
      linarith only [h3]
    -- Define H(s) := (1 + s*u)^2 * gz0 + (1 + 2*s*u) * gpz0 * dz_c * s^2
    --                - K_s * (4 * (u + s)^2 + (4011/1000) * s^2 * (u + t_s)^2)
    -- Show H(t) ≥ H(t_s) > 0!
    set A : ℝ := gz0 - 4 * K_s * u ^ 2
    set B : ℝ := 2 * u * (gz0 - 4 * K_s)
    set D : ℝ := u ^ 2 * gz0 + gpz0 * dz_c - 4 * K_s - K_s * (4011 / 1000) * (u + t_s) ^ 2
    set E : ℝ := 2 * u * gpz0 * dz_c
    have hH_t : (1 + t * u) ^ 2 * gz0 + (1 + 2 * t * u) * gpz0 * dz_c * t ^ 2 -
        K_s * (4 * (u + t) ^ 2 + (4011 / 1000) * t ^ 2 * (u + t_s) ^ 2) =
        A + B * t + D * t ^ 2 + E * t ^ 3 := by
      simp only [A, B, D, E]; ring
    have hH_ts : (1 + t_s * u) ^ 2 * gz0 + (1 + 2 * t_s * u) * gpz0 * dz_c * t_s ^ 2 -
        K_s * (4 + (4011 / 1000) * t_s ^ 2) * (u + t_s) ^ 2 =
        A + B * t_s + D * t_s ^ 2 + E * t_s ^ 3 := by
      simp only [A, B, D, E]; ring
    have hB_le : B ≤ 0 := by
      have hz0_le : z0 ≤ 2 * (17 / 20 : ℝ) ^ 2 - 1 := by simp only [z0]; nlinarith only [hu0, hu]
      have hgz_le : gz0 ≤ 4 * K_s := by
        set z1 : ℝ := 2 * (17 / 20 : ℝ) ^ 2 - 1
        have hd : 0 ≤ z1 - z0 := by linarith only [hz0_le]
        have hstep : gz0 ≤ 1 + z1 + z1 ^ 2 / 2 + z1 ^ 3 / 6 := by
          have hfac : (1 + z1 + z1 ^ 2 / 2 + z1 ^ 3 / 6) - gz0 =
              (z1 - z0) * (1 + (z1 + z0) / 2 + (z1 ^ 2 + z1 * z0 + z0 ^ 2) / 6) := by
            simp only [gz0]; ring
          have hpos2 : 0 ≤ 1 + (z1 + z0) / 2 + (z1 ^ 2 + z1 * z0 + z0 ^ 2) / 6 := by
            have : 1 + (z1 + z0) / 2 + (z1 ^ 2 + z1 * z0 + z0 ^ 2) / 6 =
                ((z1 + 2) ^ 2 + (z0 + 2) ^ 2 + (z1 + z0 + 1) ^ 2 + 3) / 12 := by ring
            rw [this]; positivity
          have hprod := mul_nonneg hd hpos2
          linarith only [hfac, hprod]
        have hnum : (1 : ℝ) + z1 + z1 ^ 2 / 2 + z1 ^ 3 / 6 ≤ 4 * K_s := by
          simp only [z1, K_s]; norm_num
        exact hstep.trans hnum
      simp only [B]
      nlinarith only [hu0, hgz_le]
    have hM_pos : 0 < -D - 3 * t_s * E := by
      set y : ℝ := u ^ 2
      have hy0 : 0 ≤ y := sq_nonneg u
      have hy1 : y ≤ 3 / 4 := by
        have hsq : u ^ 2 ≤ (17 / 20 : ℝ) ^ 2 := by nlinarith only [hu0, hu]
        simp only [y]; linarith only [hsq]
      have hK_gt : (46 : ℝ) / 100 ≤ K_s := by simp only [K_s]; norm_num
      have h4K : (46 : ℝ) / 25 ≤ 4 * K_s := by linarith only [hK_gt]
      have hKC : (46 : ℝ) / 25 * y ≤ K_s * (4011 / 1000) * (u + t_s) ^ 2 := by
        have h1 : (46 : ℝ) / 25 ≤ K_s * (4011 / 1000) := by simp only [K_s]; norm_num
        have h2 : y ≤ (u + t_s) ^ 2 := by simp only [y, t_s]; nlinarith only [hu0]
        exact mul_le_mul h1 h2 hy0 (by simp only [K_s]; positivity)
      have hdzc_le : dz_c ≤ y / 3 + 7 / 10 := by
        simp only [dz_c, y]
        have h1 : 2 * ((27 : ℝ) / 40) ^ 2 / 3 ≤ 1 / 3 := by norm_num
        have h2 : 749 / 1000 - ((27 : ℝ) / 40) ^ 4 / 3 ≤ 7 / 10 := by norm_num
        nlinarith only [h1, h2, sq_nonneg u]
      have h6tu : 1 + 6 * t_s * u ≤ 5 / 4 := by simp only [t_s]; linarith only [hu]
      have hDE_le : D + 3 * t_s * E ≤
          y * gz0 + (5 / 4) * gpz0 * (y / 3 + 7 / 10) - 46 / 25 - (46 / 25) * y := by
        have hrew : D + 3 * t_s * E =
            y * gz0 + (1 + 6 * t_s * u) * gpz0 * dz_c - 4 * K_s -
            K_s * (4011 / 1000) * (u + t_s) ^ 2 := by
          simp only [D, E, y]; ring
        rw [hrew]
        have hprod : (1 + 6 * t_s * u) * gpz0 * dz_c ≤ (5 / 4) * gpz0 * (y / 3 + 7 / 10) := by
          have h1 : (1 + 6 * t_s * u) * gpz0 ≤ (5 / 4) * gpz0 :=
            mul_le_mul_of_nonneg_right h6tu hgpz_pos.le
          exact mul_le_mul h1 hdzc_le hdzc_pos.le (by positivity)
        linarith only [h4K, hKC, hprod]
      have hbern : 46 / 25 + (46 / 25) * y - y * gz0 - (5 / 4) * gpz0 * (y / 3 + 7 / 10) =
          (2992 / 675) * (3 / 4 - y) ^ 4 + (42136 / 2025) * y * (3 / 4 - y) ^ 3 +
          (20884 / 675) * y ^ 2 * (3 / 4 - y) ^ 2 + (434 / 27) * y ^ 3 * (3 / 4 - y) +
          (358 / 2025) * y ^ 4 := by
        simp only [gz0, gpz0, z0, y]
        ring
      have hbern_pos : 0 < (2992 / 675 : ℝ) * (3 / 4 - y) ^ 4 +
          (42136 / 2025) * y * (3 / 4 - y) ^ 3 + (20884 / 675) * y ^ 2 * (3 / 4 - y) ^ 2 +
          (434 / 27) * y ^ 3 * (3 / 4 - y) + (358 / 2025) * y ^ 4 := by
        have hs : 0 ≤ 3 / 4 - y := by linarith only [hy1]
        by_cases hyz : y = 0
        · rw [hyz]; norm_num
        · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
          positivity
      rw [← hbern] at hbern_pos
      have hneg : 0 < -(y * gz0 + (5 / 4) * gpz0 * (y / 3 + 7 / 10) - 46 / 25 - (46 / 25) * y) := by
        have heq : -(y * gz0 + (5 / 4) * gpz0 * (y / 3 + 7 / 10) - 46 / 25 - (46 / 25) * y) =
            46 / 25 + (46 / 25) * y - y * gz0 - (5 / 4) * gpz0 * (y / 3 + 7 / 10) := by ring
        rwa [heq]
      have hlt2 := lt_of_lt_of_le hneg (neg_le_neg hDE_le)
      rwa [show -(D + 3 * t_s * E) = -D - 3 * t_s * E by ring] at hlt2
    have hE_nn : 0 ≤ E := by simp only [E]; positivity
    have hD_neg : D < 0 := by
      have h3te : 0 ≤ 3 * t_s * E := by simp only [t_s]; positivity
      linarith only [hM_pos, h3te]
    have hmono_t : A + B * t_s + D * t_s ^ 2 + E * t_s ^ 3 ≤ A + B * t + D * t ^ 2 + E * t ^ 3 := by
      have hdiff : (A + B * t + D * t ^ 2 + E * t ^ 3) - (A + B * t_s + D * t_s ^ 2 + E * t_s ^ 3) =
          (t_s - t) * (-B - D * (t + t_s) - E * (t ^ 2 + t * t_s + t_s ^ 2)) := by ring
      rw [← sub_nonneg, hdiff]
      apply mul_nonneg (by linarith only [ht1])
      have h1 : t_s ≤ t + t_s := by linarith only [ht0]
      have h2 : -D * t_s ≤ -D * (t + t_s) := by nlinarith only [hD_neg, h1]
      have h3 : t ^ 2 + t * t_s + t_s ^ 2 ≤ 3 * t_s ^ 2 := by nlinarith only [ht0, ht1]
      have h4 : E * (t ^ 2 + t * t_s + t_s ^ 2) ≤ 3 * t_s ^ 2 * E := by nlinarith only [hE_nn, h3]
      have h5 : 0 < t_s * (-D - 3 * t_s * E) := mul_pos (by simp only [t_s]; norm_num) hM_pos
      linarith only [hB_le, h2, h4, h5]
    have hB2 : 0 < (1 + t_s * u) ^ 2 * gz0 + (1 + 2 * t_s * u) * gpz0 * dz_c * t_s ^ 2 -
        K_s * (4 + (4011 / 1000) * t_s ^ 2) * (u + t_s) ^ 2 := poly_case_B2 u hu0
    rw [hH_ts] at hB2
    linarith only [hrhs_ge, hlhs_le, hH_t, hmono_t, hB2]

/-! ### Part 5: Main Case `m = 1` (`N(1,0) < N(1,1)`) via Robbins' Stirling bounds -/

private lemma main_binom_ineq (n b : ℕ) (hn : 496 ≤ n) (hb0 : 0 < b) (h2b : 2 * b ≤ n) :
    2 * (2 * n - 1) * b * (n + 1 - 2 * b) * (n.choose b) ^ 2 < n * (n - 1) * (2 * n).choose n := by
  have hbn : b < n := by omega
  have hnb0 : 0 < n - b := by omega
  -- Cast to ℝ and express C(n,b)^2 / C(2n,n) via Stirling.stirlingSeq
  suffices hR : ((2 * (2 * n - 1) * b * (n + 1 - 2 * b) * (n.choose b) ^ 2 : ℕ) : ℝ) <
      ((n * (n - 1) * (2 * n).choose n : ℕ) : ℝ) by
    exact_mod_cast hR
  set nr : ℝ := (n : ℝ)
  set br : ℝ := (b : ℝ)
  set nbr : ℝ := ((n - b : ℕ) : ℝ)
  have hnr : (496 : ℝ) ≤ nr := by simp only [nr]; exact_mod_cast hn
  have hnr_pos : 0 < nr := by linarith only [hnr]
  have hnr1_pos : 0 < nr - 1 := by linarith only [hnr]
  have h2nr1_pos : 0 < 2 * nr - 1 := by linarith only [hnr]
  have hbr_pos : 0 < br := by simp only [br]; exact_mod_cast hb0
  have hnbr_pos : 0 < nbr := by simp only [nbr]; exact_mod_cast hnb0
  have hnbr_eq : nbr = nr - br := by
    simp only [nbr, nr, br, Nat.cast_sub hbn.le]
  have h2br : 2 * br ≤ nr := by simp only [br, nr]; exact_mod_cast h2b
  -- Factorial representation of C(n,b)^2 / C(2n,n)
  have hcb_fac : ((n.choose b : ℕ) : ℝ) = (n ! : ℝ) / ((b ! : ℝ) * ((n - b)! : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial hbn.le
    have hz : ((n.choose b : ℕ) : ℝ) * ((b ! : ℝ) * ((n - b)! : ℝ)) = (n ! : ℝ) := by
      have : ((n.choose b * b ! * (n - b)! : ℕ) : ℝ) = (n ! : ℝ) := by exact_mod_cast h
      simpa [mul_assoc] using this
    rw [eq_div_iff (by positivity)]
    exact hz
  have hc2n_fac : (((2 * n).choose n : ℕ) : ℝ) = ((2 * n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega] at h
    have hz : (((2 * n).choose n : ℕ) : ℝ) * ((n ! : ℝ) * (n ! : ℝ)) = ((2 * n)! : ℝ) := by
      have : (((2 * n).choose n * n ! * n ! : ℕ) : ℝ) = ((2 * n)! : ℝ) := by exact_mod_cast h
      simpa [mul_assoc] using this
    rw [eq_div_iff (by positivity)]
    exact hz
  have hfac_eq : ∀ m : ℕ, 0 < m →
      (m ! : ℝ) = Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    unfold Stirling.stirlingSeq
    have hden : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
    field_simp [hden]
  set x : ℝ := (nr - 2 * br) / nr
  have hx0 : 0 ≤ x := by simp only [x]; exact div_nonneg (by linarith) hnr_pos.le
  have hx1 : x < 1 := by
    simp only [x]
    rw [div_lt_one hnr_pos]
    linarith
  have h1mx : 1 - x = 2 * br / nr := by simp only [x]; field_simp; ring
  have h1px : 1 + x = 2 * nbr / nr := by simp only [x, hnbr_eq]; field_simp; ring
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1px_pos : 0 < 1 + x := by linarith
  set t : ℝ := 1 / Real.sqrt nr
  set u : ℝ := x * Real.sqrt nr
  have ht0 : 0 < t := by simp only [t]; positivity
  have hu0 : 0 ≤ u := by simp only [u]; positivity
  have htsq : t ^ 2 = 1 / nr := by
    simp only [t, one_div, inv_pow, Real.sq_sqrt hnr_pos.le]
  have ht1 : t ≤ 107 / 2383 := by
    have hsq : t ^ 2 ≤ (107 / 2383 : ℝ) ^ 2 := by
      rw [htsq]
      rw [div_le_iff₀ hnr_pos]
      have hnum : (496 : ℝ) * (107 / 2383 : ℝ) ^ 2 ≥ 1 := by norm_num
      nlinarith only [hnr, hnum]
    nlinarith only [hsq, ht0]
  -- Compute log of ratio R = 2(2n-1) b(n+1-2b) C(n,b)^2 / (n(n-1) C(2n,n))
  set R : ℝ := ((2 * (2 * n - 1) * b * (n + 1 - 2 * b) * (n.choose b) ^ 2 : ℕ) : ℝ) /
      ((n * (n - 1) * (2 * n).choose n : ℕ) : ℝ)
  have hden_pos : (0 : ℝ) < ((n * (n - 1) * (2 * n).choose n : ℕ) : ℝ) := by
    have : 0 < n * (n - 1) * (2 * n).choose n :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
    exact_mod_cast this
  suffices hR1 : R < 1 by
    simpa only [R, div_lt_one hden_pos] using hR1
  -- Express R using stirlingSeq
  have hs_n : 0 < Stirling.stirlingSeq n := by
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using Stirling.stirlingSeq'_pos (n - 1)
  have hs_2n : 0 < Stirling.stirlingSeq (2 * n) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ 2 * n by omega)] using Stirling.stirlingSeq'_pos (2 * n - 1)
  have hs_b : 0 < Stirling.stirlingSeq b := by
    simpa [Nat.sub_add_cancel hb0] using Stirling.stirlingSeq'_pos (b - 1)
  have hs_nb : 0 < Stirling.stirlingSeq (n - b) := by
    simpa [Nat.sub_add_cancel hnb0] using Stirling.stirlingSeq'_pos (n - b - 1)
  -- Stirling ratio bound: log (s_n^4 / (s_{2n} * s_b^2 * s_{n-b}^2)) ≤ -log √π + E(n)
  set En : ℝ := 1 / (3 * nr) - 1 / (24 * nr + 1) - 4 / (6 * nr + 1)
  have hstirling_log :
      4 * Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (2 * n)) -
      2 * Real.log (Stirling.stirlingSeq b) - 2 * Real.log (Stirling.stirlingSeq (n - b)) ≤
      -Real.log (Real.sqrt Real.pi) + En := by
    have h1 := log_stirlingSeq_sub_le n (by omega)
    have h2 := le_log_stirlingSeq_sub (2 * n) (by omega)
    have h3 := le_log_stirlingSeq_sub b hb0
    have h4 := le_log_stirlingSeq_sub (n - b) hnb0
    have hamhm : 4 / (6 * nr + 1) ≤ 2 / (12 * br + 1) + 2 / (12 * nbr + 1) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : 0 ≤ ((12 * br + 1) - (12 * nbr + 1)) ^ 2 := sq_nonneg _
      have hid : (2 * (12 * nbr + 1) + (12 * br + 1) * 2) * (6 * nr + 1) -
          4 * ((12 * br + 1) * (12 * nbr + 1)) = ((12 * br + 1) - (12 * nbr + 1)) ^ 2 := by
        rw [hnbr_eq]; ring
      linarith only [hid, hsq]
    have h1' : 4 * (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi)) ≤ 1 / (3 * nr) := by
      have heq : 4 * (1 / (12 * (n : ℝ))) = 1 / (3 * nr) := by
        change 4 * (1 / (12 * nr)) = 1 / (3 * nr)
        simp only [one_div, mul_inv]
        ring
      linarith only [h1, heq]
    have h2' : 1 / (24 * nr + 1) ≤ Real.log (Stirling.stirlingSeq (2 * n)) - Real.log (Real.sqrt Real.pi) := by
      have heq : (12 : ℝ) * ((2 * n : ℕ) : ℝ) + 1 = 24 * nr + 1 := by
        simp only [nr]; push_cast; ring
      rwa [heq] at h2
    change 1 / (12 * br + 1) ≤ _ at h3
    change 1 / (12 * nbr + 1) ≤ _ at h4
    rw [← mul_one_div (2 : ℝ) (12 * br + 1), ← mul_one_div (2 : ℝ) (12 * nbr + 1)] at hamhm
    simp only [En]
    linarith only [h1', h2', h3, h4, hamhm]
  have hstirling_ratio :
      Stirling.stirlingSeq n ^ 4 /
        (Stirling.stirlingSeq (2 * n) * Stirling.stirlingSeq b ^ 2 * Stirling.stirlingSeq (n - b) ^ 2) ≤
      Real.exp En / Real.sqrt Real.pi := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_exp, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  -- Power ratio: (n/e)^{4n} / ((2n/e)^{2n} (b/e)^{2b} ((n-b)/e)^{2(n-b)}) = exp(-n * ((1-x)log(1-x) + (1+x)log(1+x)))
  have hpow_eq :
      (nr / Real.exp 1) ^ (4 * n) /
        (((2 * nr) / Real.exp 1) ^ (2 * n) * (br / Real.exp 1) ^ (2 * b) *
          (nbr / Real.exp 1) ^ (2 * (n - b))) =
      Real.exp (-nr * ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x))) := by
    have hlog_eq : Real.log ((nr / Real.exp 1) ^ (4 * n) /
        (((2 * nr) / Real.exp 1) ^ (2 * n) * (br / Real.exp 1) ^ (2 * b) *
          (nbr / Real.exp 1) ^ (2 * (n - b)))) =
        -nr * ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) := by
      rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
          Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_exp, h1mx, h1px,
          Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
      have hn_cast : (n : ℝ) = nr := rfl
      have hb_cast : (b : ℝ) = br := rfl
      have hnb_cast : ((n - b : ℕ) : ℝ) = nbr := rfl
      push_cast
      rw [hn_cast, hb_cast, hnb_cast]
      have hsum' : nr = br + nbr := by rw [hnbr_eq]; ring
      field_simp [hnr_pos.ne']
      rw [hsum']
      ring
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (nr / Real.exp 1) ^ (4 * n) /
        (((2 * nr) / Real.exp 1) ^ (2 * n) * (br / Real.exp 1) ^ (2 * b) *
          (nbr / Real.exp 1) ^ (2 * (n - b)))), hlog_eq]
  -- Algebraic assembly of R
  have hR_eq : R =
      ((2 * nr - 1) / (nr - 1)) * (2 * (u + t) / (1 + t * u)) *
      (Stirling.stirlingSeq n ^ 4 /
        (Stirling.stirlingSeq (2 * n) * Stirling.stirlingSeq b ^ 2 * Stirling.stirlingSeq (n - b) ^ 2)) *
      Real.exp (-nr * ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x))) := by
    rw [← hpow_eq]
    have hR_cast : R =
        (2 * (2 * nr - 1) * br * (nr + 1 - 2 * br) * ((n.choose b : ℕ) : ℝ) ^ 2) /
        (nr * (nr - 1) * (((2 * n).choose n : ℕ) : ℝ)) := by
      simp only [R, nr, br]
      push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega), Nat.cast_sub (show 2 * b ≤ n + 1 by omega),
        Nat.cast_sub (show 1 ≤ n by omega)]
      ring
    have hfac_ratio :
        ((n.choose b : ℕ) : ℝ) ^ 2 / (((2 * n).choose n : ℕ) : ℝ) =
        (nr * Real.sqrt nr / (2 * br * nbr)) *
        (Stirling.stirlingSeq n ^ 4 /
          (Stirling.stirlingSeq (2 * n) * Stirling.stirlingSeq b ^ 2 * Stirling.stirlingSeq (n - b) ^ 2)) *
        ((nr / Real.exp 1) ^ (4 * n) /
          (((2 * nr) / Real.exp 1) ^ (2 * n) * (br / Real.exp 1) ^ (2 * b) *
            (nbr / Real.exp 1) ^ (2 * (n - b)))) := by
      rw [hcb_fac, hc2n_fac]
      have hfn : (n ! : ℝ) = Stirling.stirlingSeq n * Real.sqrt (2 * nr) * (nr / Real.exp 1) ^ n :=
        hfac_eq n (by omega)
      have hf2n := hfac_eq (2 * n) (by omega)
      have hfb : (b ! : ℝ) = Stirling.stirlingSeq b * Real.sqrt (2 * br) * (br / Real.exp 1) ^ b :=
        hfac_eq b hb0
      have hfnb : ((n - b)! : ℝ) =
          Stirling.stirlingSeq (n - b) * Real.sqrt (2 * nbr) * (nbr / Real.exp 1) ^ (n - b) :=
        hfac_eq (n - b) hnb0
      have h2n_cast : ((2 * n : ℕ) : ℝ) = 2 * nr := by push_cast; rfl
      rw [h2n_cast] at hf2n
      have hsq_n : Real.sqrt (2 * nr) ^ 4 = 4 * nr ^ 2 := by
        have : Real.sqrt (2 * nr) ^ 4 = (Real.sqrt (2 * nr) ^ 2) ^ 2 := by ring
        rw [this, Real.sq_sqrt (by positivity)]; ring
      have hsq_b : Real.sqrt (2 * br) ^ 2 = 2 * br := Real.sq_sqrt (by positivity)
      have hsq_nb : Real.sqrt (2 * nbr) ^ 2 = 2 * nbr := Real.sq_sqrt (by positivity)
      have hsq_2n : Real.sqrt (2 * (2 * nr)) = 2 * Real.sqrt nr := by
        rw [show 2 * (2 * nr) = 2 ^ 2 * nr by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]
      have hpow4 : ((nr / Real.exp 1) ^ n) ^ 4 = (nr / Real.exp 1) ^ (4 * n) := by
        rw [← pow_mul, mul_comm]
      have hpowb : ((br / Real.exp 1) ^ b) ^ 2 = (br / Real.exp 1) ^ (2 * b) := by
        rw [← pow_mul, mul_comm]
      have hpownb : ((nbr / Real.exp 1) ^ (n - b)) ^ 2 = (nbr / Real.exp 1) ^ (2 * (n - b)) := by
        rw [← pow_mul, mul_comm]
      have hsimp : ((n ! : ℝ) / ((b ! : ℝ) * ((n - b)! : ℝ))) ^ 2 /
          (((2 * n)! : ℝ) / ((n ! : ℝ) * (n ! : ℝ))) =
          (n ! : ℝ) ^ 4 / (((2 * n)! : ℝ) * (b ! : ℝ) ^ 2 * ((n - b)! : ℝ) ^ 2) := by
        field_simp
      rw [hsimp, hfn, hf2n, hfb, hfnb]
      have hnum : (Stirling.stirlingSeq n * Real.sqrt (2 * nr) * (nr / Real.exp 1) ^ n) ^ 4 =
          Stirling.stirlingSeq n ^ 4 * (4 * nr ^ 2) * (nr / Real.exp 1) ^ (4 * n) := by
        rw [mul_pow, mul_pow, hsq_n, hpow4]
      have hden1 : (Stirling.stirlingSeq b * Real.sqrt (2 * br) * (br / Real.exp 1) ^ b) ^ 2 =
          Stirling.stirlingSeq b ^ 2 * (2 * br) * (br / Real.exp 1) ^ (2 * b) := by
        rw [mul_pow, mul_pow, hsq_b, hpowb]
      have hden2 : (Stirling.stirlingSeq (n - b) * Real.sqrt (2 * nbr) * (nbr / Real.exp 1) ^ (n - b)) ^ 2 =
          Stirling.stirlingSeq (n - b) ^ 2 * (2 * nbr) * (nbr / Real.exp 1) ^ (2 * (n - b)) := by
        rw [mul_pow, mul_pow, hsq_nb, hpownb]
      rw [hnum, hden1, hden2, hsq_2n]
      have hsr_sq : Real.sqrt nr * Real.sqrt nr = nr := Real.mul_self_sqrt hnr_pos.le
      have hnr2 : (4 * nr ^ 2 : ℝ) = 4 * nr * (Real.sqrt nr * Real.sqrt nr) := by
        rw [hsr_sq]; ring
      rw [hnr2]
      have hsqn_ne : Real.sqrt nr ≠ 0 := (Real.sqrt_pos.mpr hnr_pos).ne'
      field_simp [hsqn_ne, hnr_pos.ne', hbr_pos.ne', hnbr_pos.ne',
        hs_n.ne', hs_2n.ne', hs_b.ne', hs_nb.ne']
      ring
    have hut_eq : 2 * (u + t) / (1 + t * u) = (nr + 1 - 2 * br) * Real.sqrt nr / nbr := by
      have htu : t * u = x := by
        simp only [t, u]
        field_simp [(Real.sqrt_pos.mpr hnr_pos).ne']
      have h1tu : 1 + t * u = 2 * nbr / nr := by rw [htu, h1px]
      have hu_plus_t : u + t = (nr + 1 - 2 * br) / Real.sqrt nr := by
        simp only [u, t, x]
        field_simp [(Real.sqrt_pos.mpr hnr_pos).ne', hnr_pos.ne']
        simp only [Real.sq_sqrt hnr_pos.le]
        ring
      rw [h1tu, hu_plus_t]
      field_simp [(Real.sqrt_pos.mpr hnr_pos).ne', hnr_pos.ne', hnbr_pos.ne']
      simp only [Real.sq_sqrt hnr_pos.le]
      ring
    have hsplit : (2 * (2 * nr - 1) * br * (nr + 1 - 2 * br) * ((n.choose b : ℕ) : ℝ) ^ 2) /
        (nr * (nr - 1) * (((2 * n).choose n : ℕ) : ℝ)) =
        (2 * (2 * nr - 1) * br * (nr + 1 - 2 * br) / (nr * (nr - 1))) *
        (((n.choose b : ℕ) : ℝ) ^ 2 / (((2 * n).choose n : ℕ) : ℝ)) := by
      rw [mul_div_mul_comm]
    rw [hR_cast, hsplit, hfac_ratio, hut_eq]
    field_simp [hnr_pos.ne', hnr1_pos.ne', hbr_pos.ne', hnbr_pos.ne']
  -- Now bound R using hstirling_ratio and entropy_lower_bound
  have hent := entropy_lower_bound x hx0 hx1
  have hu2 : u ^ 2 = nr * x ^ 2 := by
    simp only [u, mul_pow, Real.sq_sqrt hnr_pos.le]; ring
  have hu4 : u ^ 4 * t ^ 2 = nr * x ^ 4 := by
    rw [htsq]
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [this, hu2]
    field_simp [hnr_pos.ne']
  have hexp_le : Real.exp (-nr * ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x))) ≤
      Real.exp (-u ^ 2 - u ^ 4 * t ^ 2 / 6) := by
    apply Real.exp_le_exp.mpr
    have hmul : nr * (x ^ 2 + x ^ 4 / 6) = u ^ 2 + u ^ 4 * t ^ 2 / 6 := by
      rw [hu2, hu4]; ring
    nlinarith only [hent, hmul, hnr_pos]
  have hR_le : R ≤ ((2 * nr - 1) / (nr - 1)) * (2 * (u + t) / (1 + t * u)) / Real.sqrt Real.pi *
      Real.exp (En - u ^ 2 - u ^ 4 * t ^ 2 / 6) := by
    rw [hR_eq]
    have h1 : ((2 * nr - 1) / (nr - 1)) * (2 * (u + t) / (1 + t * u)) ≥ 0 := by positivity
    have h2 : Stirling.stirlingSeq n ^ 4 /
        (Stirling.stirlingSeq (2 * n) * Stirling.stirlingSeq b ^ 2 *
          Stirling.stirlingSeq (n - b) ^ 2) *
        Real.exp (-nr * ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x))) ≤
        (Real.exp En / Real.sqrt Real.pi) * Real.exp (-u ^ 2 - u ^ 4 * t ^ 2 / 6) :=
      mul_le_mul hstirling_ratio hexp_le (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 h1
    have hrew : ((2 * nr - 1) / (nr - 1)) * (2 * (u + t) / (1 + t * u)) *
        ((Real.exp En / Real.sqrt Real.pi) * Real.exp (-u ^ 2 - u ^ 4 * t ^ 2 / 6)) =
        ((2 * nr - 1) / (nr - 1)) * (2 * (u + t) / (1 + t * u)) / Real.sqrt Real.pi *
          Real.exp (En - u ^ 2 - u ^ 4 * t ^ 2 / 6) := by
      have hexp : Real.exp En * Real.exp (-u ^ 2 - u ^ 4 * t ^ 2 / 6) =
          Real.exp (En - u ^ 2 - u ^ 4 * t ^ 2 / 6) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp]; ring
    linarith only [h3, hrew]
  -- Square the RHS and compare with 1 using poly_main!
  set RHS : ℝ := ((2 * nr - 1) / (nr - 1)) * (2 * (u + t) / (1 + t * u)) / Real.sqrt Real.pi *
      Real.exp (En - u ^ 2 - u ^ 4 * t ^ 2 / 6)
  have hRHS_nn : 0 ≤ RHS := by simp only [RHS]; positivity
  suffices hRHS_sq : RHS ^ 2 < 1 by
    have hRHS_lt : RHS < 1 := by nlinarith only [hRHS_sq, hRHS_nn]
    exact lt_of_le_of_lt hR_le hRHS_lt
  have hpi_e : (4 : ℝ) / (Real.pi * Real.exp 1) ≤ 3083 / 6582 := by
    have hpi := Real.pi_gt_d20
    have he := Real.exp_one_gt_d9
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hpi, he]
  have hratio_n : ((2 * nr - 1) / (nr - 1)) ^ 2 ≤ 4 + (4011 / 1000) * t ^ 2 := by
    rw [htsq]
    have h1 : (2 * nr - 1) / (nr - 1) = 2 + 1 / (nr - 1) := by
      field_simp [hnr1_pos.ne']; ring
    rw [h1]
    have h2 : 1 / (nr - 1) ≤ (496 / 495) / nr := by
      rw [div_le_div_iff₀ hnr1_pos hnr_pos]; nlinarith only [hnr]
    have h3 : (2 + 1 / (nr - 1)) ^ 2 ≤ (2 + (496 / 495) / nr) ^ 2 := by
      have hnn : 0 ≤ 1 / (nr - 1) := by positivity
      nlinarith only [h2, hnn]
    have h4 : (2 + (496 / 495) / nr) ^ 2 ≤ 4 + (4011 / 1000) * (1 / nr) := by
      have hinv_pos : (0 : ℝ) < 1 / nr := by positivity
      have hsq : (1 / nr) ^ 2 ≤ (1 / 496) * (1 / nr) := by
        have hle : 1 / nr ≤ 1 / 496 := one_div_le_one_div_of_le (by norm_num) hnr
        nlinarith only [hle, hinv_pos]
      have hexp : (2 + (496 / 495) / nr) ^ 2 =
          4 + (4 * (496 / 495)) * (1 / nr) + (496 / 495) ^ 2 * (1 / nr) ^ 2 := by ring
      rw [hexp]
      nlinarith only [hsq, hinv_pos]
    linarith only [h3, h4]
  have hEn_lb : (749 / 1000 : ℝ) * t ^ 2 ≤ -2 * En := by
    rw [htsq]
    simp only [En]
    have h1 : 8 / (6 * nr + 1) + 2 / (24 * nr + 1) - 2 / (3 * nr) = -2 * (1 / (3 * nr) - 1 / (24 * nr + 1) - 4 / (6 * nr + 1)) := by ring
    rw [← h1]
    have ha : (8 / (6 + 1 / 496 : ℝ)) / nr ≤ 8 / (6 * nr + 1) := by
      rw [div_le_div_iff₀ hnr_pos (by positivity)]
      nlinarith only [hnr]
    have hb : (2 / (24 + 1 / 496 : ℝ)) / nr ≤ 2 / (24 * nr + 1) := by
      rw [div_le_div_iff₀ hnr_pos (by positivity)]
      nlinarith only [hnr]
    have hc : (749 / 1000 : ℝ) ≤ 8 / (6 + 1 / 496) + 2 / (24 + 1 / 496) - 2 / 3 := by norm_num
    have hcomb : (749 / 1000 : ℝ) * (1 / nr) ≤
        (8 / (6 + 1 / 496 : ℝ)) / nr + (2 / (24 + 1 / 496 : ℝ)) / nr - 2 / (3 * nr) := by
      have hrew : (8 / (6 + 1 / 496 : ℝ)) / nr + (2 / (24 + 1 / 496 : ℝ)) / nr - 2 / (3 * nr) =
          (8 / (6 + 1 / 496 : ℝ) + 2 / (24 + 1 / 496 : ℝ) - 2 / 3) * (1 / nr) := by
        field_simp [hnr_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    linarith only [ha, hb, hcomb]
  set z : ℝ := 2 * u ^ 2 - 1 + (u ^ 4 / 3 + 749 / 1000) * t ^ 2
  have hexp_sq : Real.exp (2 * (En - u ^ 2 - u ^ 4 * t ^ 2 / 6)) ≤ Real.exp (-1) * Real.exp (-z) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [z]
    linarith
  have hpoly := poly_main u t hu0 ht0 ht1
  have hz_exp : 1 + z + z ^ 2 / 2 + z ^ 3 / 6 ≤ Real.exp z := poly3_le_exp z
  have hRHS_sq_eq : RHS ^ 2 =
      ((2 * nr - 1) / (nr - 1)) ^ 2 * (4 / Real.pi) * ((u + t) / (1 + t * u)) ^ 2 *
        Real.exp (2 * (En - u ^ 2 - u ^ 4 * t ^ 2 / 6)) := by
    simp only [RHS, mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_nat_mul]
    push_cast
    ring
  rw [hRHS_sq_eq]
  have hstep1 : ((2 * nr - 1) / (nr - 1)) ^ 2 * (4 / Real.pi) * ((u + t) / (1 + t * u)) ^ 2 *
      Real.exp (2 * (En - u ^ 2 - u ^ 4 * t ^ 2 / 6)) ≤
      (4 + (4011 / 1000) * t ^ 2) * (4 / (Real.pi * Real.exp 1)) * ((u + t) / (1 + t * u)) ^ 2 *
        Real.exp (-z) := by
    have h1 : ((2 * nr - 1) / (nr - 1)) ^ 2 * (4 / Real.pi) * ((u + t) / (1 + t * u)) ^ 2 *
        Real.exp (2 * (En - u ^ 2 - u ^ 4 * t ^ 2 / 6)) ≤
        ((2 * nr - 1) / (nr - 1)) ^ 2 * (4 / Real.pi) * ((u + t) / (1 + t * u)) ^ 2 *
        (Real.exp (-1) * Real.exp (-z)) :=
      mul_le_mul_of_nonneg_left hexp_sq (by positivity)
    have h2 : ((2 * nr - 1) / (nr - 1)) ^ 2 * (4 / Real.pi) * ((u + t) / (1 + t * u)) ^ 2 *
        (Real.exp (-1) * Real.exp (-z)) =
        ((2 * nr - 1) / (nr - 1)) ^ 2 * (4 / (Real.pi * Real.exp 1)) *
          ((u + t) / (1 + t * u)) ^ 2 * Real.exp (-z) := by
      have hpe : (4 / Real.pi) * Real.exp (-1) = 4 / (Real.pi * Real.exp 1) := by
        rw [Real.exp_neg]
        field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
      calc
        ((2 * nr - 1) / (nr - 1)) ^ 2 * (4 / Real.pi) * ((u + t) / (1 + t * u)) ^ 2 *
            (Real.exp (-1) * Real.exp (-z))
            = ((2 * nr - 1) / (nr - 1)) ^ 2 * ((4 / Real.pi) * Real.exp (-1)) *
                ((u + t) / (1 + t * u)) ^ 2 * Real.exp (-z) := by ring
        _ = ((2 * nr - 1) / (nr - 1)) ^ 2 * (4 / (Real.pi * Real.exp 1)) *
              ((u + t) / (1 + t * u)) ^ 2 * Real.exp (-z) := by rw [hpe]
    have h3 : ((2 * nr - 1) / (nr - 1)) ^ 2 * (4 / (Real.pi * Real.exp 1)) *
          ((u + t) / (1 + t * u)) ^ 2 * Real.exp (-z) ≤
        (4 + (4011 / 1000) * t ^ 2) * (4 / (Real.pi * Real.exp 1)) *
          ((u + t) / (1 + t * u)) ^ 2 * Real.exp (-z) := by
      gcongr
    linarith
  have hstep2 : (4 + (4011 / 1000) * t ^ 2) * (4 / (Real.pi * Real.exp 1)) *
      ((u + t) / (1 + t * u)) ^ 2 * Real.exp (-z) ≤
      (4 + (4011 / 1000) * t ^ 2) * (3083 / 6582) * ((u + t) / (1 + t * u)) ^ 2 *
        Real.exp (-z) := by
    gcongr
  have hstep3 : (4 + (4011 / 1000) * t ^ 2) * (3083 / 6582) * ((u + t) / (1 + t * u)) ^ 2 *
      Real.exp (-z) < 1 := by
    have hrew : (4 + (4011 / 1000) * t ^ 2) * (3083 / 6582) * ((u + t) / (1 + t * u)) ^ 2 =
        ((3083 / 6582) * (4 + (4011 / 1000) * t ^ 2) * (u + t) ^ 2) / (1 + t * u) ^ 2 := by
      have h1 : ((u + t) / (1 + t * u)) ^ 2 = (u + t) ^ 2 / (1 + t * u) ^ 2 := div_pow _ _ _
      rw [h1]
      have h2 : (4 + (4011 / 1000) * t ^ 2) * (3083 / 6582) * ((u + t) ^ 2 / (1 + t * u) ^ 2) =
          ((4 + (4011 / 1000) * t ^ 2) * (3083 / 6582) * (u + t) ^ 2) / (1 + t * u) ^ 2 :=
        (mul_div_assoc _ _ _).symm
      rw [h2]
      congr 1
      ring
    rw [hrew, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos z), one_mul, div_lt_iff₀ (by positivity)]
    have hlt : (3083 : ℝ) / 6582 * (4 + (4011 / 1000) * t ^ 2) * (u + t) ^ 2 <
        (1 + t * u) ^ 2 * Real.exp z :=
      lt_of_lt_of_le hpoly (mul_le_mul_of_nonneg_left hz_exp (sq_nonneg _))
    rw [mul_comm (Real.exp z)]
    exact hlt
  linarith

private lemma N_one_zero_lt_one_one (n b : ℕ) (hn : 496 ≤ n) (hb0 : 0 < b) (h2b : 2 * b ≤ n) :
    N n (b, n - b) (1, 0) < N n (b, n - b) (1, 1) := by
  have hbn : b < n := by omega
  rw [N_one_zero n b (by omega) hb0 hbn, N_one_one n b (by omega) hb0 hbn]
  -- Multiply by 2 * (2*n - 1) * n * (n - 1) > 0 and substitute the 4 exact binomial identities!
  have h1 := two_mul_choose_two_n_sub_one n (by omega)
  have h2 := choose_two_n_sub_two_eq n (by omega)
  have h3 := choose_n_sub_one_eq n b hb0 hbn.le
  have h4 := choose_n_sub_two_eq n b hb0 hbn
  have hmain := main_binom_ineq n b hn hb0 h2b
  have hK : (0 : ℤ) < 2 * (2 * (n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) - 1) := by
    have hnz : (496 : ℤ) ≤ n := by exact_mod_cast hn
    have h1' : (0 : ℤ) < 2 * (n : ℤ) - 1 := by linarith
    have h2' : (0 : ℤ) < (n : ℤ) := by linarith
    have h3' : (0 : ℤ) < (n : ℤ) - 1 := by linarith
    positivity
  suffices hmul :
      2 * (2 * (n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) - 1) *
        (((2 * n - 1).choose (n - 1) : ℤ) - ((n - 1).choose (b - 1) : ℤ) * (n.choose b : ℤ)) <
      2 * (2 * (n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) - 1) *
        ((2 * (2 * n - 2).choose (n - 1) : ℤ) - 2 * ((n - 2).choose (b - 1) : ℤ) * (n.choose b : ℤ)) by
    exact lt_of_mul_lt_mul_left hmul hK.le
  have h1z : 2 * ((2 * n - 1).choose (n - 1) : ℤ) = ((2 * n).choose n : ℤ) := by exact_mod_cast h1
  have h2z : 2 * (2 * (n : ℤ) - 1) * ((2 * n - 2).choose (n - 1) : ℤ) =
      (n : ℤ) * ((2 * n).choose n : ℤ) := by
    have : ((2 * (2 * n - 1) * (2 * n - 2).choose (n - 1) : ℕ) : ℤ) =
        ((n * (2 * n).choose n : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega)] at this
    exact this
  have h3z : (n : ℤ) * ((n - 1).choose (b - 1) : ℤ) = (b : ℤ) * (n.choose b : ℤ) := by
    exact_mod_cast h3
  have h4z : (n : ℤ) * ((n : ℤ) - 1) * ((n - 2).choose (b - 1) : ℤ) =
      (b : ℤ) * ((n : ℤ) - (b : ℤ)) * (n.choose b : ℤ) := by
    have : ((n * (n - 1) * (n - 2).choose (b - 1) : ℕ) : ℤ) =
        ((b * (n - b) * n.choose b : ℕ) : ℤ) := by exact_mod_cast h4
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub hbn.le] at this
    exact this
  have hmain_z : 2 * (2 * (n : ℤ) - 1) * (b : ℤ) * ((n : ℤ) + 1 - 2 * (b : ℤ)) *
      ((n.choose b : ℤ) ^ 2) < (n : ℤ) * ((n : ℤ) - 1) * ((2 * n).choose n : ℤ) := by
    have : ((2 * (2 * n - 1) * b * (n + 1 - 2 * b) * (n.choose b) ^ 2 : ℕ) : ℤ) <
        ((n * (n - 1) * (2 * n).choose n : ℕ) : ℤ) := by exact_mod_cast hmain
    push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega), Nat.cast_sub (show 2 * b ≤ n + 1 by omega),
      Nat.cast_sub (show 1 ≤ n by omega)] at this
    exact this
  have hL : 2 * (2 * (n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) - 1) *
      (((2 * n - 1).choose (n - 1) : ℤ) - ((n - 1).choose (b - 1) : ℤ) * (n.choose b : ℤ)) =
      (2 * (n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) - 1) * ((2 * n).choose n : ℤ) -
      2 * (2 * (n : ℤ) - 1) * ((n : ℤ) - 1) * (b : ℤ) * ((n.choose b : ℤ) ^ 2) := by
    calc
      _ = (2 * (n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) - 1) * (2 * ((2 * n - 1).choose (n - 1) : ℤ)) -
          2 * (2 * (n : ℤ) - 1) * ((n : ℤ) - 1) *
            ((n : ℤ) * ((n - 1).choose (b - 1) : ℤ)) * (n.choose b : ℤ) := by ring
      _ = _ := by rw [h1z, h3z]; ring
  have hR : 2 * (2 * (n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) - 1) *
      ((2 * (2 * n - 2).choose (n - 1) : ℤ) - 2 * ((n - 2).choose (b - 1) : ℤ) * (n.choose b : ℤ)) =
      2 * (n : ℤ) * (n : ℤ) * ((n : ℤ) - 1) * ((2 * n).choose n : ℤ) -
      4 * (2 * (n : ℤ) - 1) * (b : ℤ) * ((n : ℤ) - (b : ℤ)) * ((n.choose b : ℤ) ^ 2) := by
    calc
      _ = 2 * (n : ℤ) * ((n : ℤ) - 1) * (2 * (2 * (n : ℤ) - 1) * ((2 * n - 2).choose (n - 1) : ℤ)) -
          4 * (2 * (n : ℤ) - 1) * ((n : ℤ) * ((n : ℤ) - 1) * ((n - 2).choose (b - 1) : ℤ)) *
            (n.choose b : ℤ) := by ring
      _ = _ := by rw [h2z, h4z]; ring
  rw [hL, hR]
  linarith

/-! ### Part 6: Putting everything together -/

private lemma strict_lt_one_one_reduced (n b a c : ℕ) (hn : 496 ≤ n) (hb0 : 0 < b) (h2b : 2 * b ≤ n)
    (ha : a ≤ n) (hc : c ≤ n) (hne0 : (a, c) ≠ (0, 0)) (hsum : a + c ≤ n)
    (hne1 : (a, c) ≠ (1, 1)) :
    N n (b, n - b) (a, c) < N n (b, n - b) (1, 1) := by
  have hbn : b < n := by omega
  by_cases hm1 : a + c = 1
  · have hcases : (a, c) = (1, 0) ∨ (a, c) = (0, 1) := by
      rcases a with _ | a
      · right; exact Prod.ext rfl (by omega)
      · left; exact Prod.ext (by omega) (by omega)
    rcases hcases with h | h
    · rw [h]; exact N_one_zero_lt_one_one n b hn hb0 h2b
    · rw [h]
      exact lt_of_le_of_lt (N_zero_one_le_one_zero n b (by omega) hb0 h2b)
        (N_one_zero_lt_one_one n b hn hb0 h2b)
  · have hm2 : 2 ≤ a + c := by
      have : a + c ≠ 0 := fun h0 => hne0 (Prod.ext (by omega) (by omega))
      omega
    have htot := N_le_total n (b, n - b) (a, c)
    rw [paths_origin a c, paths_to_end n a c ha hc] at htot
    have hsub_eq : (n - a) + (n - c) = 2 * n - (a + c) := by omega
    rw [hsub_eq] at htot
    have hle := paths_mul_le_two_fifths n a c hn ha hc hm2 hsum hne1
    have hle_z : 5 * (((a + c).choose a : ℤ) * ((2 * n - (a + c)).choose (n - a) : ℤ)) ≤
        2 * ((2 * n).choose n : ℤ) := by exact_mod_cast hle
    have hgt := N_one_one_gt_two_fifths n b hn hb0 hbn
    linarith

private lemma strict_lt_one_one (n b a c : ℕ) (hn : 496 ≤ n) (hb0 : 0 < b) (hbn : b < n)
    (hInner : Inner n (a, c)) (hne1 : (a, c) ≠ (1, 1)) (hnen : (a, c) ≠ (n - 1, n - 1)) :
    N n (b, n - b) (a, c) < N n (b, n - b) (1, 1) := by
  obtain ⟨ha, hc, hne0, hne_end⟩ := hInner
  -- Step 1: WLOG 2 * b ≤ n via coordinate swap
  suffices hred : ∀ b' a' c' : ℕ, 0 < b' → 2 * b' ≤ n → a' ≤ n → c' ≤ n →
      (a', c') ≠ (0, 0) → (a', c') ≠ (n, n) → (a', c') ≠ (1, 1) → (a', c') ≠ (n - 1, n - 1) →
      N n (b', n - b') (a', c') < N n (b', n - b') (1, 1) by
    by_cases h2b : 2 * b ≤ n
    · exact hred b a c hb0 h2b ha hc hne0 hne_end hne1 hnen
    · have hswap1 := N_swap n b a c
      have hswap2 := N_swap n b 1 1
      rw [← hswap1, ← hswap2]
      have hnb : n - (n - b) = b := by omega
      have hsub := hred (n - b) c a (by omega) (by omega) hc ha
        (fun h => hne0 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
        (fun h => hne_end (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
        (fun h => hne1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
        (fun h => hnen (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
      simpa only [hnb] using hsub
  -- Step 2: WLOG a' + c' ≤ n via antidiagonal reflection
  intro b' a' c' hb'0 h2b' ha' hc' hne0' hne_end' hne1' hnen'
  by_cases hsum : a' + c' ≤ n
  · exact strict_lt_one_one_reduced n b' a' c' hn hb'0 h2b' ha' hc' hne0' hsum hne1'
  · rw [← N_reflect n b' a' c' (by omega) ha' hc']
    exact strict_lt_one_one_reduced n b' (n - c') (n - a') hn hb'0 h2b'
      (Nat.sub_le n c') (Nat.sub_le n a')
      (fun h => hne_end' (by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        exact Prod.ext (by omega) (by omega)))
      (by omega)
      (fun h => hnen' (by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        exact Prod.ext (by omega) (by omega)))

end Arxiv260901562Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01562.main := by
  intro n b hn hb0 hbn A hInner hmax
  rcases A with ⟨a, c⟩
  by_contra h
  push Not at h
  have hlt := Arxiv260901562Proof.strict_lt_one_one n b a c hn hb0 hbn hInner h.1 h.2
  have h11 : OMA.S_arxiv_2609_01562.Inner n (1, 1) := by
    refine ⟨by omega, by omega, by decide, ?_⟩
    intro heq
    have := congrArg Prod.fst heq
    dsimp at this
    omega
  have hle := hmax (1, 1) h11
  omega
