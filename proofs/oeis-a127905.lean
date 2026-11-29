import OMAStatements.S_oeis_a127905
import Mathlib

/-!
# Proof of OEIS A127905

Proves R. J. Mathar's 4-term recurrence for `a(n)` (OEIS A127905) for all `n ≥ 3`
by Wilf-Zeilberger telescoping with certificate
`G(n, k) = -54 * k^2 * (3*k + 1) * C(n, 3*k + 1) * C(3*k, k)`.
-/

namespace OMA.OeisA127905Proof

private def termS (n k : ℕ) : ℚ :=
  (3 * (k : ℚ) + 1) * (n.choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) / (2 * (k : ℚ) + 1)

private def lhsL (n k : ℕ) : ℚ :=
  2 * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) ^ 2 * termS n k -
    2 * (n : ℚ) * (6 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5) * termS (n - 1) k +
    6 * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 3) * termS (n - 2) k -
    31 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * termS (n - 3) k

private def certG (n k : ℕ) : ℚ :=
  -54 * (k : ℚ) ^ 2 * (3 * (k : ℚ) + 1) * (n.choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ)

private lemma choose_pred_rat (m r : ℕ) (hm : 1 ≤ m) (hrm : r ≤ m) :
    (m : ℚ) * ((m - 1).choose r : ℚ) = ((m : ℚ) - (r : ℚ)) * (m.choose r : ℚ) := by
  have hnat : (m - 1).choose r * m = m.choose r * (m - r) := by
    simpa [Nat.sub_add_cancel hm] using Nat.choose_mul_succ_eq (m - 1) r
  have hq : ((m - 1).choose r : ℚ) * (m : ℚ) = (m.choose r : ℚ) * ((m - r : ℕ) : ℚ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hrm] at hq
  rw [mul_comm (m : ℚ), mul_comm ((m : ℚ) - (r : ℚ)), hq]

private lemma choose_pred2_rat (m r : ℕ) (hm : 2 ≤ m) (hrm : r ≤ m) :
    (m : ℚ) * ((m : ℚ) - 1) * ((m - 2).choose r : ℚ) =
      ((m : ℚ) - (r : ℚ)) * ((m : ℚ) - (r : ℚ) - 1) * (m.choose r : ℚ) := by
  by_cases hr1 : r ≤ m - 1
  · have h1 := choose_pred_rat (m - 1) r (by omega) hr1
    have hsub1 : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hsub1, show m - 1 - 1 = m - 2 by omega] at h1
    have h0 := choose_pred_rat m r (by omega) hrm
    calc
      (m : ℚ) * ((m : ℚ) - 1) * ((m - 2).choose r : ℚ)
          = (m : ℚ) * (((m : ℚ) - 1) * ((m - 2).choose r : ℚ)) := by ring
      _ = (m : ℚ) * (((m : ℚ) - 1 - (r : ℚ)) * ((m - 1).choose r : ℚ)) := by rw [h1]
      _ = ((m : ℚ) - 1 - (r : ℚ)) * ((m : ℚ) * ((m - 1).choose r : ℚ)) := by ring
      _ = ((m : ℚ) - 1 - (r : ℚ)) * (((m : ℚ) - (r : ℚ)) * (m.choose r : ℚ)) := by rw [h0]
      _ = ((m : ℚ) - (r : ℚ)) * ((m : ℚ) - (r : ℚ) - 1) * (m.choose r : ℚ) := by ring
  · have hr_eq : r = m := by omega
    rw [hr_eq, Nat.choose_eq_zero_of_lt (by omega : m - 2 < m)]
    simp

private lemma choose_pred3_rat (m r : ℕ) (hm : 3 ≤ m) (hrm : r ≤ m) :
    (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m - 3).choose r : ℚ) =
      ((m : ℚ) - (r : ℚ)) * ((m : ℚ) - (r : ℚ) - 1) * ((m : ℚ) - (r : ℚ) - 2) * (m.choose r : ℚ) := by
  by_cases hr2 : r ≤ m - 2
  · have h2 := choose_pred_rat (m - 2) r (by omega) hr2
    have hsub2 : ((m - 2 : ℕ) : ℚ) = (m : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ m)]
      norm_num
    rw [hsub2, show m - 2 - 1 = m - 3 by omega] at h2
    have h1 := choose_pred2_rat m r (by omega) hrm
    calc
      (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) * ((m - 3).choose r : ℚ)
          = (m : ℚ) * ((m : ℚ) - 1) * (((m : ℚ) - 2) * ((m - 3).choose r : ℚ)) := by ring
      _ = (m : ℚ) * ((m : ℚ) - 1) * (((m : ℚ) - 2 - (r : ℚ)) * ((m - 2).choose r : ℚ)) := by rw [h2]
      _ = ((m : ℚ) - 2 - (r : ℚ)) * ((m : ℚ) * ((m : ℚ) - 1) * ((m - 2).choose r : ℚ)) := by ring
      _ = ((m : ℚ) - 2 - (r : ℚ)) *
            (((m : ℚ) - (r : ℚ)) * ((m : ℚ) - (r : ℚ) - 1) * (m.choose r : ℚ)) := by rw [h1]
      _ = ((m : ℚ) - (r : ℚ)) * ((m : ℚ) - (r : ℚ) - 1) * ((m : ℚ) - (r : ℚ) - 2) *
            (m.choose r : ℚ) := by ring
  · have hrm_or : r = m ∨ r = m - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega : m - 3 < r)]
    rcases hrm_or with rfl | h
    · simp
    · have hm_eq : (m : ℚ) = (r : ℚ) + 1 := by
        exact_mod_cast (by omega : m = r + 1)
      rw [hm_eq]
      ring

private lemma choose_succ_rat (m s : ℕ) (hsm : s ≤ m) :
    ((s : ℚ) + 1) * (m.choose (s + 1) : ℚ) = ((m : ℚ) - (s : ℚ)) * (m.choose s : ℚ) := by
  have hnat : m.choose (s + 1) * (s + 1) = m.choose s * (m - s) :=
    Nat.choose_succ_right_eq m s
  have hq : (m.choose (s + 1) : ℚ) * ((s : ℚ) + 1) = (m.choose s : ℚ) * ((m - s : ℕ) : ℚ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hsm] at hq
  rw [mul_comm ((s : ℚ) + 1), mul_comm ((m : ℚ) - (s : ℚ)), hq]

private lemma choose_add3_rat (n r : ℕ) (hrn : r ≤ n) :
    ((r : ℚ) + 3) * ((r : ℚ) + 2) * ((r : ℚ) + 1) * (n.choose (r + 3) : ℚ) =
      ((n : ℚ) - (r : ℚ)) * ((n : ℚ) - (r : ℚ) - 1) * ((n : ℚ) - (r : ℚ) - 2) *
        (n.choose r : ℚ) := by
  by_cases hr2 : r + 2 ≤ n
  · have h0 := choose_succ_rat n r (by omega)
    have h1 := choose_succ_rat n (r + 1) (by omega)
    have h2 := choose_succ_rat n (r + 2) hr2
    push_cast at h1 h2
    calc
      ((r : ℚ) + 3) * ((r : ℚ) + 2) * ((r : ℚ) + 1) * (n.choose (r + 3) : ℚ)
          = ((r : ℚ) + 2) * ((r : ℚ) + 1) * (((r : ℚ) + 2 + 1) * (n.choose (r + 2 + 1) : ℚ)) := by
              rw [show r + 3 = r + 2 + 1 by ring]
              ring
      _ = ((r : ℚ) + 2) * ((r : ℚ) + 1) * (((n : ℚ) - ((r : ℚ) + 2)) * (n.choose (r + 2) : ℚ)) := by
              rw [h2]
      _ = ((n : ℚ) - (r : ℚ) - 2) * ((r : ℚ) + 1) *
            (((r : ℚ) + 1 + 1) * (n.choose (r + 1 + 1) : ℚ)) := by
              rw [show r + 2 = r + 1 + 1 by ring]
              ring
      _ = ((n : ℚ) - (r : ℚ) - 2) * ((r : ℚ) + 1) *
            (((n : ℚ) - ((r : ℚ) + 1)) * (n.choose (r + 1) : ℚ)) := by
              rw [h1]
      _ = ((n : ℚ) - (r : ℚ) - 2) * ((n : ℚ) - (r : ℚ) - 1) *
            (((r : ℚ) + 1) * (n.choose (r + 1) : ℚ)) := by ring
      _ = ((n : ℚ) - (r : ℚ) - 2) * ((n : ℚ) - (r : ℚ) - 1) *
            (((n : ℚ) - (r : ℚ)) * (n.choose r : ℚ)) := by rw [h0]
      _ = ((n : ℚ) - (r : ℚ)) * ((n : ℚ) - (r : ℚ) - 1) * ((n : ℚ) - (r : ℚ) - 2) *
            (n.choose r : ℚ) := by ring
  · have hrm_or : r = n ∨ (1 ≤ n ∧ r = n - 1) := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega : n < r + 3)]
    rcases hrm_or with hr_eq | ⟨hn1, h⟩
    · rw [hr_eq]
      simp
    · have hm_eq : (n : ℚ) = (r : ℚ) + 1 := by exact_mod_cast (by omega : n = r + 1)
      rw [hm_eq]
      ring

private lemma choose_3k_step (k : ℕ) :
    ((k : ℚ) + 1) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) * ((3 * k + 3).choose (k + 1) : ℚ) =
      (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1) * ((3 * k).choose k : ℚ) := by
  have h1 : (k + 1) * (3 * k + 3).choose (k + 1) = (3 * k + 3) * (3 * k + 2).choose k := by
    rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq (3 * k + 2) k]
  have h2 : (2 * k + 2) * (3 * k + 2).choose k = (3 * k + 2) * (3 * k + 1).choose k := by
    have ht := Nat.choose_mul_succ_eq (3 * k + 1) k
    rw [show 3 * k + 1 + 1 = 3 * k + 2 by omega,
      show 3 * k + 2 - k = 2 * k + 2 by omega] at ht
    linarith
  have h3 : (2 * k + 1) * (3 * k + 1).choose k = (3 * k + 1) * (3 * k).choose k := by
    have ht := Nat.choose_mul_succ_eq (3 * k) k
    rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at ht
    linarith
  have hnat :
      (k + 1) * (2 * k + 2) * (2 * k + 1) * (3 * k + 3).choose (k + 1) =
        (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).choose k := by
    calc
      (k + 1) * (2 * k + 2) * (2 * k + 1) * (3 * k + 3).choose (k + 1)
          = (2 * k + 2) * (2 * k + 1) * ((k + 1) * (3 * k + 3).choose (k + 1)) := by ring
      _ = (2 * k + 2) * (2 * k + 1) * ((3 * k + 3) * (3 * k + 2).choose k) := by rw [h1]
      _ = (3 * k + 3) * (2 * k + 1) * ((2 * k + 2) * (3 * k + 2).choose k) := by ring
      _ = (3 * k + 3) * (2 * k + 1) * ((3 * k + 2) * (3 * k + 1).choose k) := by rw [h2]
      _ = (3 * k + 3) * (3 * k + 2) * ((2 * k + 1) * (3 * k + 1).choose k) := by ring
      _ = (3 * k + 3) * (3 * k + 2) * ((3 * k + 1) * (3 * k).choose k) := by rw [h3]
      _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).choose k := by ring
  exact_mod_cast hnat

private lemma wz_step (n : ℕ) (hn : 3 ≤ n) (k : ℕ) :
    lhsL n k = certG n (k + 1) - certG n k := by
  by_cases hkn : 3 * k + 1 ≤ n
  · let D : ℚ :=
      (2 * (k : ℚ) + 1) * (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) *
        ((k : ℚ) + 1) * (2 * (k : ℚ) + 2)
    have hD_ne : D ≠ 0 := by
      dsimp only [D]
      positivity
    have hk2 : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
    have h1 := choose_pred_rat n (3 * k + 1) (by omega) hkn
    have h2 := choose_pred2_rat n (3 * k + 1) (by omega) hkn
    have h3 := choose_pred3_rat n (3 * k + 1) hn hkn
    have h4 := choose_add3_rat n (3 * k + 1) hkn
    have h5 := choose_3k_step k
    push_cast at h1 h2 h3 h4
    rw [show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring] at h4
    rw [show (3 * (k : ℚ) + 1 + 3) = 3 * (k : ℚ) + 4 by ring,
      show (3 * (k : ℚ) + 1 + 2) = 3 * (k : ℚ) + 3 by ring,
      show (3 * (k : ℚ) + 1 + 1) = 3 * (k : ℚ) + 2 by ring] at h4
    have hD_eq : D * lhsL n k = D * (certG n (k + 1) - certG n k) := by
      unfold lhsL termS certG
      simp only [Nat.cast_add, Nat.cast_one]
      have hs0 : (2 * (k : ℚ) + 1) *
          ((3 * (k : ℚ) + 1) * (n.choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) /
            (2 * (k : ℚ) + 1)) =
          (3 * (k : ℚ) + 1) * (n.choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) := by
        field_simp [hk2]
      have hs1 : (2 * (k : ℚ) + 1) *
          ((3 * (k : ℚ) + 1) * ((n - 1).choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) /
            (2 * (k : ℚ) + 1)) =
          (3 * (k : ℚ) + 1) * ((n - 1).choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) := by
        field_simp [hk2]
      have hs2 : (2 * (k : ℚ) + 1) *
          ((3 * (k : ℚ) + 1) * ((n - 2).choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) /
            (2 * (k : ℚ) + 1)) =
          (3 * (k : ℚ) + 1) * ((n - 2).choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) := by
        field_simp [hk2]
      have hs3 : (2 * (k : ℚ) + 1) *
          ((3 * (k : ℚ) + 1) * ((n - 3).choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) /
            (2 * (k : ℚ) + 1)) =
          (3 * (k : ℚ) + 1) * ((n - 3).choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) := by
        field_simp [hk2]
      have hG_next :
          ((3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2)) *
            (((k : ℚ) + 1) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) *
            ((n.choose (3 * (k + 1) + 1) : ℚ) * ((3 * (k + 1)).choose (k + 1) : ℚ)) =
          (((n : ℚ) - (3 * (k : ℚ) + 1)) * ((n : ℚ) - (3 * (k : ℚ) + 1) - 1) *
              ((n : ℚ) - (3 * (k : ℚ) + 1) - 2) * (n.choose (3 * k + 1) : ℚ)) *
            ((3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 1) *
              ((3 * k).choose k : ℚ)) := by
        rw [show 3 * (k + 1) = 3 * k + 3 by ring]
        calc
          ((3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2)) *
                (((k : ℚ) + 1) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1)) *
                ((n.choose (3 * (k + 1) + 1) : ℚ) * ((3 * k + 3).choose (k + 1) : ℚ))
              = ((3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) *
                    (n.choose (3 * (k + 1) + 1) : ℚ)) *
                  (((k : ℚ) + 1) * (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) *
                    ((3 * k + 3).choose (k + 1) : ℚ)) := by ring
          _ = _ := by rw [h4, h5]
      dsimp only [D]
      linear_combination
        (2 * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) ^ 2 *
          (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) *
          ((k : ℚ) + 1) * (2 * (k : ℚ) + 2)) * hs0 -
        (2 * (n : ℚ) * (6 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5) *
          (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) *
          ((k : ℚ) + 1) * (2 * (k : ℚ) + 2)) * hs1 +
        (6 * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 3) *
          (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) *
          ((k : ℚ) + 1) * (2 * (k : ℚ) + 2)) * hs2 -
        (31 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
          (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) *
          ((k : ℚ) + 1) * (2 * (k : ℚ) + 2)) * hs3 -
        (2 * (6 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5) * (3 * (k : ℚ) + 1) * ((3 * k).choose k : ℚ) *
          (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) *
          ((k : ℚ) + 1) * (2 * (k : ℚ) + 2)) * h1 +
        (6 * (2 * (n : ℚ) - 3) * (3 * (k : ℚ) + 1) * ((3 * k).choose k : ℚ) *
          (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) *
          ((k : ℚ) + 1) * (2 * (k : ℚ) + 2)) * h2 -
        (31 * (3 * (k : ℚ) + 1) * ((3 * k).choose k : ℚ) *
          (3 * (k : ℚ) + 4) * (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) *
          ((k : ℚ) + 1) * (2 * (k : ℚ) + 2)) * h3 +
        (54 * ((k : ℚ) + 1) ^ 2 * (3 * (k : ℚ) + 4)) * hG_next
    exact mul_left_cancel₀ hD_ne hD_eq
  · unfold lhsL termS certG
    rw [Nat.choose_eq_zero_of_lt (by omega : n < 3 * k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n - 1 < 3 * k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n - 2 < 3 * k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n - 3 < 3 * k + 1),
      Nat.choose_eq_zero_of_lt (by omega : n < 3 * (k + 1) + 1)]
    norm_num

private lemma a_eq_sum_range (m N : ℕ) (hN : m + 1 ≤ N) :
    OMA.S_oeis_a127905.a m = ∑ k ∈ Finset.range N, termS m k := by
  unfold OMA.S_oeis_a127905.a termS
  refine Finset.sum_subset (Finset.range_mono (by omega : (m - 1) / 3 + 1 ≤ N)) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  have hlt : m < 3 * k + 1 := by omega
  rw [Nat.choose_eq_zero_of_lt hlt]
  norm_num

private theorem main_proof : ∀ n : ℕ, 3 ≤ n →
    2 * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) ^ 2 * OMA.S_oeis_a127905.a n -
      2 * (n : ℚ) * (6 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5) * OMA.S_oeis_a127905.a (n - 1) +
      6 * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 3) * OMA.S_oeis_a127905.a (n - 2) -
      31 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * OMA.S_oeis_a127905.a (n - 3) = 0 := by
  intro n hn
  rw [a_eq_sum_range n (n + 1) (by omega),
    a_eq_sum_range (n - 1) (n + 1) (by omega),
    a_eq_sum_range (n - 2) (n + 1) (by omega),
    a_eq_sum_range (n - 3) (n + 1) (by omega)]
  have hsumL :
      ∑ k ∈ Finset.range (n + 1), lhsL n k =
        2 * (2 * (n : ℚ) + 1) * ((n : ℚ) - 1) ^ 2 * ∑ k ∈ Finset.range (n + 1), termS n k -
          2 * (n : ℚ) * (6 * (n : ℚ) ^ 2 - 12 * (n : ℚ) + 5) *
            ∑ k ∈ Finset.range (n + 1), termS (n - 1) k +
          6 * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 3) *
            ∑ k ∈ Finset.range (n + 1), termS (n - 2) k -
          31 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
            ∑ k ∈ Finset.range (n + 1), termS (n - 3) k := by
    unfold lhsL
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htel : ∑ k ∈ Finset.range (n + 1), lhsL n k = 0 := by
    calc
      ∑ k ∈ Finset.range (n + 1), lhsL n k
          = ∑ k ∈ Finset.range (n + 1), (certG n (k + 1) - certG n k) :=
              Finset.sum_congr rfl fun k _ => wz_step n hn k
      _ = certG n (n + 1) - certG n 0 := Finset.sum_range_sub (fun k => certG n k) (n + 1)
      _ = 0 := by
            unfold certG
            rw [Nat.choose_eq_zero_of_lt (by omega : n < 3 * (n + 1) + 1)]
            norm_num
  linarith

end OMA.OeisA127905Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a127905.main :=
  OMA.OeisA127905Proof.main_proof
