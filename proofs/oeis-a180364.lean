import OMAStatements.S_oeis_a180364
import Mathlib

-- Problem: OEIS A180364 monotonicity and limits of r(n) and s(n)
-- Credit: @kintonc

namespace ProofA180364

open Filter Topology
open OMA.S_oeis_a180364

def F (n k : ℕ) : ℤ := (n.choose k : ℤ) * ((n + k).choose k : ℤ)

def D (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), F n k

lemma F_eq_zero_of_lt {n k : ℕ} (h : n < k) : F n k = 0 := by
  simp [F, Nat.choose_eq_zero_of_lt h]

lemma add_one_mul_choose (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
        Nat.choose_succ_succ n k
      rw [h3] at h1
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      change (n + 2) * (n.choose k + n.choose (k + 1)) =
        (k + 2) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 2))
      rw [h3]
      linarith

lemma add_one_mul_choose_sub (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1 - k) * (n + 1).choose k := by
  rw [add_one_mul_choose, mul_comm ((k + 1)), Nat.choose_succ_right_eq, mul_comm]

def G1 (n j : ℕ) : ℤ :=
  if j = 0 then 0
  else -2 * (2 * n + 1) * (n.choose (j - 1) : ℤ) * ((n + j - 1).choose (j - 1) : ℤ)

def G2 (n j : ℕ) : ℤ :=
  if j = 0 then 0
  else -2 * (j : ℤ) * (n.choose j : ℤ) * ((n + j - 1).choose (j - 1) : ℤ)

lemma choose_rel_le (m j : ℕ) (hj : j ≤ m) :
    let A : ℚ := ((m + 1).choose j : ℚ)
    let B : ℚ := ((m + 1 + j).choose j : ℚ)
    ((m + 1).choose (j + 1) : ℚ) = ((m : ℚ) + 1 - j) / ((j : ℚ) + 1) * A ∧
    (m.choose j : ℚ) = ((m : ℚ) + 1 - j) / ((m : ℚ) + 1) * A ∧
    (m.choose (j + 1) : ℚ) = ((m : ℚ) - j) * ((m : ℚ) + 1 - j) / (((j : ℚ) + 1) * ((m : ℚ) + 1)) * A ∧
    ((m + 2).choose (j + 1) : ℚ) = ((m : ℚ) + 2) / ((j : ℚ) + 1) * A ∧
    ((m + 1 + (j + 1)).choose (j + 1) : ℚ) = ((m : ℚ) + 2 + j) / ((j : ℚ) + 1) * B ∧
    ((m + (j + 1)).choose (j + 1) : ℚ) = ((m : ℚ) + 1) / ((j : ℚ) + 1) * B ∧
    ((m + 2 + (j + 1)).choose (j + 1) : ℚ) = ((m : ℚ) + 3 + j) * ((m : ℚ) + 2 + j) / (((j : ℚ) + 1) * ((m : ℚ) + 2)) * B := by
  have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
  have h1 : ((m + 1).choose (j + 1) : ℚ) * ((j : ℚ) + 1) =
      ((m : ℚ) + 1 - j) * ((m + 1).choose j : ℚ) := by
    have hq : ((m + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
        ((m + 1).choose j : ℚ) * ((m + 1 - j : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq (m + 1) j
    rw [Nat.cast_sub (by omega)] at hq
    push_cast at hq
    linarith
  have h2 : ((m : ℚ) + 1) * (m.choose j : ℚ) =
      ((m : ℚ) + 1 - j) * ((m + 1).choose j : ℚ) := by
    have hq : ((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ) =
        ((m + 1 - j : ℕ) : ℚ) * ((m + 1).choose j : ℚ) := by
      exact_mod_cast add_one_mul_choose_sub m j
    rw [Nat.cast_sub (by omega)] at hq
    push_cast at hq
    linarith
  have h3 : (m.choose (j + 1) : ℚ) * ((j : ℚ) + 1) =
      ((m : ℚ) - j) * (m.choose j : ℚ) := by
    have hq : (m.choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
        (m.choose j : ℚ) * ((m - j : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq m j
    rw [Nat.cast_sub hj] at hq
    push_cast at hq
    linarith
  have h4 : ((m : ℚ) + 2) * ((m + 1).choose j : ℚ) =
      ((j : ℚ) + 1) * ((m + 2).choose (j + 1) : ℚ) := by
    exact_mod_cast add_one_mul_choose (m + 1) j
  have h5 : ((m : ℚ) + 2 + j) * ((m + 1 + j).choose j : ℚ) =
      ((j : ℚ) + 1) * ((m + 1 + (j + 1)).choose (j + 1) : ℚ) := by
    have hq : ((m + 1 + j + 1 : ℕ) : ℚ) * ((m + 1 + j).choose j : ℚ) =
        ((j + 1 : ℕ) : ℚ) * ((m + 1 + j + 1).choose (j + 1) : ℚ) := by
      exact_mod_cast add_one_mul_choose (m + 1 + j) j
    have ha : m + 1 + (j + 1) = m + 1 + j + 1 := by omega
    rw [ha]
    push_cast at hq
    linarith
  have h6 : ((m + (j + 1)).choose (j + 1) : ℚ) * ((j : ℚ) + 1) =
      ((m : ℚ) + 1) * ((m + 1 + j).choose j : ℚ) := by
    have hq : ((m + 1 + j).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
        ((m + 1 + j).choose j : ℚ) * ((m + 1 + j - j : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq (m + 1 + j) j
    have ha : m + (j + 1) = m + 1 + j := by omega
    have hsub : m + 1 + j - j = m + 1 := by omega
    rw [ha]
    rw [hsub] at hq
    push_cast at hq
    linarith
  have h7a : ((m : ℚ) + 3 + j) * ((m + 2 + j).choose j : ℚ) =
      ((j : ℚ) + 1) * ((m + 2 + j + 1).choose (j + 1) : ℚ) := by
    have hq : ((m + 2 + j + 1 : ℕ) : ℚ) * ((m + 2 + j).choose j : ℚ) =
        ((j + 1 : ℕ) : ℚ) * ((m + 2 + j + 1).choose (j + 1) : ℚ) := by
      exact_mod_cast add_one_mul_choose (m + 2 + j) j
    push_cast at hq
    linarith
  have h7b : ((m : ℚ) + 2 + j) * ((m + 1 + j).choose j : ℚ) =
      ((m : ℚ) + 2) * ((m + 2 + j).choose j : ℚ) := by
    have hq : ((m + 1 + j + 1 : ℕ) : ℚ) * ((m + 1 + j).choose j : ℚ) =
        ((m + 1 + j + 1 - j : ℕ) : ℚ) * ((m + 1 + j + 1).choose j : ℚ) := by
      exact_mod_cast add_one_mul_choose_sub (m + 1 + j) j
    have hsub : m + 1 + j + 1 - j = m + 2 := by omega
    have ha : m + 1 + j + 1 = m + 2 + j := by omega
    rw [hsub, ha] at hq
    push_cast at hq
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linear_combination ((m : ℚ) - j) * h2 + ((m : ℚ) + 1) * h3
  · field_simp; linarith
  · field_simp; linarith
  · field_simp; linarith
  · have ha : m + 2 + (j + 1) = m + 2 + j + 1 := by omega
    rw [ha]
    field_simp
    linear_combination -((m : ℚ) + 3 + j) * h7b - ((m : ℚ) + 2) * h7a

lemma two_mul_central_choose (m : ℕ) :
    ((m + 2 : ℤ)) * ((2 * m + 4).choose (m + 2) : ℤ) =
      2 * (2 * (m + 1) + 1) * ((2 * m + 2).choose (m + 1) : ℤ) := by
  have h1 : (2 * m + 4) * (2 * m + 3).choose (m + 1) =
      (m + 2) * (2 * m + 4).choose (m + 2) := by
    have h := add_one_mul_choose (2 * m + 3) (m + 1)
    have ha1 : 2 * m + 3 + 1 = 2 * m + 4 := by omega
    have ha2 : m + 1 + 1 = m + 2 := by omega
    rw [ha1, ha2] at h
    exact h
  have h2 : (2 * m + 3) * (2 * m + 2).choose (m + 1) =
      (m + 2) * (2 * m + 3).choose (m + 1) := by
    have h := add_one_mul_choose_sub (2 * m + 2) (m + 1)
    have ha : 2 * m + 2 + 1 = 2 * m + 3 := by omega
    have hs : 2 * m + 3 - (m + 1) = m + 2 := by omega
    rw [ha, hs] at h
    exact h
  have h3 : (m + 2) * ((m + 2) * (2 * m + 4).choose (m + 2)) =
      (m + 2) * (2 * (2 * m + 3) * (2 * m + 2).choose (m + 1)) := by
    calc (m + 2) * ((m + 2) * (2 * m + 4).choose (m + 2))
        = (m + 2) * ((2 * m + 4) * (2 * m + 3).choose (m + 1)) := by rw [h1]
      _ = (2 * m + 4) * ((m + 2) * (2 * m + 3).choose (m + 1)) := by ring
      _ = (2 * m + 4) * ((2 * m + 3) * (2 * m + 2).choose (m + 1)) := by rw [h2]
      _ = (m + 2) * (2 * (2 * m + 3) * (2 * m + 2).choose (m + 1)) := by ring
  have h4 : (m + 2) * (2 * m + 4).choose (m + 2) =
      2 * (2 * m + 3) * (2 * m + 2).choose (m + 1) :=
    Nat.eq_of_mul_eq_mul_left (by omega) h3
  exact_mod_cast (by
    calc (m + 2) * (2 * m + 4).choose (m + 2)
        = 2 * (2 * m + 3) * (2 * m + 2).choose (m + 1) := h4
      _ = 2 * (2 * (m + 1) + 1) * (2 * m + 2).choose (m + 1) := by ring)

lemma wz_delannoy (m k : ℕ) :
    ((m + 2 : ℤ)) * F (m + 2) k - 3 * (2 * (m + 1) + 1) * F (m + 1) k + (m + 1) * F m k =
      G1 (m + 1) (k + 1) - G1 (m + 1) k := by
  cases k with
  | zero =>
    simp [F, G1]
    ring
  | succ j =>
    by_cases hj : j ≤ m
    · have ha1 : m + 1 + (j + 2) - 1 = m + 1 + (j + 1) := by omega
      have ha2 : m + 1 + (j + 1) - 1 = m + 1 + j := by omega
      rw [← Int.cast_inj (α := ℚ)]
      simp only [G1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_one_sub_one, ha1, ha2, F]
      push_cast
      obtain ⟨c1, _, c3, c4, c5, c6, c7⟩ := choose_rel_le m j hj
      rw [c1, c3, c4, c5, c6, c7]
      have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    · by_cases hjm1 : j = m + 1
      · subst hjm1
        have hm1 : m < m + 2 := by omega
        simp [F, G1, Nat.choose_eq_zero_of_lt hm1]
        have ha1 : m + 2 + (m + 1 + 1) = 2 * m + 4 := by omega
        have ha2 : m + 1 + (m + 1) = 2 * m + 2 := by omega
        rw [ha1, ha2]
        have hc := two_mul_central_choose m
        linarith
      · have hm1 : m + 1 < j := by omega
        have hm : m < j + 1 := by omega
        have hm1' : m + 1 < j + 1 := by omega
        have hm2 : m + 2 < j + 1 := by omega
        simp [F, G1, Nat.choose_eq_zero_of_lt hm1, Nat.choose_eq_zero_of_lt hm,
          Nat.choose_eq_zero_of_lt hm1', Nat.choose_eq_zero_of_lt hm2]

lemma D_rec (m : ℕ) :
    ((m + 2 : ℤ)) * D (m + 2) - 3 * (2 * (m + 1) + 1) * D (m + 1) + (m + 1) * D m = 0 := by
  have hsum :
      ∑ k ∈ Finset.range (m + 3),
        (((m + 2 : ℤ)) * F (m + 2) k - 3 * (2 * (m + 1) + 1) * F (m + 1) k + (m + 1) * F m k) =
      ∑ k ∈ Finset.range (m + 3), (G1 (m + 1) (k + 1) - G1 (m + 1) k) := by
    refine Finset.sum_congr rfl fun k _ => wz_delannoy m k
  rw [Finset.sum_range_sub (fun k => G1 (m + 1) k) (m + 3)] at hsum
  have hg0 : G1 (m + 1) 0 = 0 := by simp [G1]
  have hgtop : G1 (m + 1) (m + 3) = 0 := by
    simp [G1]
  rw [hg0, hgtop, sub_zero] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hd2 : ∑ k ∈ Finset.range (m + 3), F (m + 2) k = D (m + 2) := rfl
  have hd1 : ∑ k ∈ Finset.range (m + 3), F (m + 1) k = D (m + 1) := by
    rw [Finset.sum_range_succ, F_eq_zero_of_lt (by omega)]
    simp [D]
  have hd0 : ∑ k ∈ Finset.range (m + 3), F m k = D m := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      F_eq_zero_of_lt (by omega), F_eq_zero_of_lt (by omega)]
    simp [D]
  rw [hd2, hd1, hd0] at hsum
  exact hsum

lemma wz_k (m k : ℕ) :
    4 * (k : ℤ) * F (m + 1) k - (m + 1 : ℤ) * (3 * F (m + 1) k - F m k) =
      G2 (m + 1) (k + 1) - G2 (m + 1) k := by
  cases k with
  | zero =>
    simp [F, G2]
    ring
  | succ j =>
    by_cases hj : j ≤ m
    · have ha1 : m + 1 + (j + 2) - 1 = m + 1 + (j + 1) := by omega
      have ha2 : m + 1 + (j + 1) - 1 = m + 1 + j := by omega
      rw [← Int.cast_inj (α := ℚ)]
      simp only [G2, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_one_sub_one, ha1, ha2, F]
      push_cast
      obtain ⟨c1, _, c3, _, c5, c6, _⟩ := choose_rel_le m j hj
      have c8 : ((m + 1).choose (j + 2) : ℚ) =
          ((m : ℚ) - j) / ((j : ℚ) + 2) * ((m + 1).choose (j + 1) : ℚ) := by
        have hq : ((m + 1).choose (j + 2) : ℚ) * ((j + 2 : ℕ) : ℚ) =
            ((m + 1).choose (j + 1) : ℚ) * ((m + 1 - (j + 1) : ℕ) : ℚ) := by
          exact_mod_cast Nat.choose_succ_right_eq (m + 1) (j + 1)
        have hsub : m + 1 - (j + 1) = m - j := by omega
        rw [hsub, Nat.cast_sub hj] at hq
        push_cast at hq
        have hj2 : (j : ℚ) + 2 ≠ 0 := by positivity
        field_simp; linarith
      rw [c8, c1, c3, c5, c6]
      have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
      have hj2 : (j : ℚ) + 2 ≠ 0 := by positivity
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · have hm : m < j + 1 := by omega
      have hm1 : m + 1 < j + 1 := by omega
      have hm2 : m + 1 < j + 2 := by omega
      simp [F, G2, Nat.choose_eq_zero_of_lt hm, Nat.choose_eq_zero_of_lt hm1,
        Nat.choose_eq_zero_of_lt hm2]

lemma k_sum_id (m : ℕ) :
    4 * (∑ k ∈ Finset.range (m + 2), (k : ℤ) * F (m + 1) k) =
      (m + 1 : ℤ) * (3 * D (m + 1) - D m) := by
  have hsum :
      ∑ k ∈ Finset.range (m + 2),
        (4 * (k : ℤ) * F (m + 1) k - (m + 1 : ℤ) * (3 * F (m + 1) k - F m k)) =
      ∑ k ∈ Finset.range (m + 2), (G2 (m + 1) (k + 1) - G2 (m + 1) k) :=
    Finset.sum_congr rfl fun k _ => wz_k m k
  rw [Finset.sum_range_sub (fun k => G2 (m + 1) k) (m + 2)] at hsum
  have hg0 : G2 (m + 1) 0 = 0 := by simp [G2]
  have hgtop : G2 (m + 1) (m + 2) = 0 := by
    simp [G2]
  rw [hg0, hgtop, sub_zero] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc] at hsum
  have hd1 : ∑ k ∈ Finset.range (m + 2), F (m + 1) k = D (m + 1) := rfl
  have hd0 : ∑ k ∈ Finset.range (m + 2), F m k = D m := by
    rw [Finset.sum_range_succ, F_eq_zero_of_lt (by omega)]
    simp [D]
  rw [hd1, hd0] at hsum
  linarith

lemma k_sq_term (m k : ℕ) :
    ((k + 1 : ℤ)) ^ 2 * F (m + 1) (k + 1) =
      (((m + 1) * (m + 2) : ℤ) - (k : ℤ) * (k + 1)) * F (m + 1) k := by
  by_cases hk : k ≤ m + 1
  · have h1 : (k + 1) * (m + 1).choose (k + 1) = (m + 1 - k) * (m + 1).choose k := by
      have h := Nat.choose_succ_right_eq (m + 1) k
      linarith
    have h2 : (k + 1) * (m + 1 + (k + 1)).choose (k + 1) =
        (m + 2 + k) * (m + 1 + k).choose k := by
      have h := add_one_mul_choose (m + 1 + k) k
      have ha1 : m + 1 + k + 1 = m + 2 + k := by omega
      have ha2 : m + 1 + (k + 1) = m + 2 + k := by omega
      rw [ha1] at h
      rw [ha2]
      linarith
    have h1z : ((k : ℤ) + 1) * ((m + 1).choose (k + 1) : ℤ) =
        ((m : ℤ) + 1 - k) * ((m + 1).choose k : ℤ) := by
      have hq : ((k + 1 : ℕ) : ℤ) * ((m + 1).choose (k + 1) : ℤ) =
          ((m + 1 - k : ℕ) : ℤ) * ((m + 1).choose k : ℤ) := by exact_mod_cast h1
      rw [Int.ofNat_sub hk] at hq
      push_cast at hq
      linarith
    have h2z : ((k : ℤ) + 1) * ((m + 1 + (k + 1)).choose (k + 1) : ℤ) =
        ((m : ℤ) + 2 + k) * ((m + 1 + k).choose k : ℤ) := by
      exact_mod_cast h2
    simp only [F]
    calc ((k : ℤ) + 1) ^ 2 * (((m + 1).choose (k + 1) : ℤ) * ((m + 1 + (k + 1)).choose (k + 1) : ℤ))
        = (((k : ℤ) + 1) * ((m + 1).choose (k + 1) : ℤ)) *
            (((k : ℤ) + 1) * ((m + 1 + (k + 1)).choose (k + 1) : ℤ)) := by ring
      _ = (((m : ℤ) + 1 - k) * ((m + 1).choose k : ℤ)) *
            (((m : ℤ) + 2 + k) * ((m + 1 + k).choose k : ℤ)) := by rw [h1z, h2z]
      _ = (((m + 1) * (m + 2) : ℤ) - (k : ℤ) * (k + 1)) *
            (((m + 1).choose k : ℤ) * ((m + 1 + k).choose k : ℤ)) := by push_cast; ring
  · have hm1 : m + 1 < k := by omega
    have hm2 : m + 1 < k + 1 := by omega
    simp [F_eq_zero_of_lt hm1, F_eq_zero_of_lt hm2]

lemma k_sq_sum_id (m : ℕ) :
    2 * (∑ k ∈ Finset.range (m + 2), (k : ℤ) ^ 2 * F (m + 1) k) +
      (∑ k ∈ Finset.range (m + 2), (k : ℤ) * F (m + 1) k) =
      ((m + 1) * (m + 2) : ℤ) * D (m + 1) := by
  have hshift :
      ∑ k ∈ Finset.range (m + 2), (k : ℤ) ^ 2 * F (m + 1) k =
        ∑ k ∈ Finset.range (m + 2), ((k + 1 : ℤ)) ^ 2 * F (m + 1) (k + 1) := by
    have h1 := Finset.sum_range_succ' (fun k => (k : ℤ) ^ 2 * F (m + 1) k) (m + 2)
    have h2 := Finset.sum_range_succ (fun k => ((k + 1 : ℤ)) ^ 2 * F (m + 1) (k + 1)) (m + 2)
    have hf : F (m + 1) (m + 2 + 1) = 0 := F_eq_zero_of_lt (by omega)
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero] at h1
    simp only [Nat.cast_add, Nat.cast_ofNat, hf, mul_zero, add_zero] at h2
    -- wait: h1 has range (m+3), h2 has range (m+3)
    have h3 : ∑ k ∈ Finset.range (m + 2), (k : ℤ) ^ 2 * F (m + 1) k +
        ((m + 2 : ℤ)) ^ 2 * F (m + 1) (m + 2) =
        ∑ k ∈ Finset.range (m + 3), (k : ℤ) ^ 2 * F (m + 1) k :=
      (Finset.sum_range_succ (fun k => (k : ℤ) ^ 2 * F (m + 1) k) (m + 2)).symm
    have h4 : ∑ k ∈ Finset.range (m + 3), (k : ℤ) ^ 2 * F (m + 1) k =
        ∑ k ∈ Finset.range (m + 2), ((k + 1 : ℤ)) ^ 2 * F (m + 1) (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [Nat.cast_add]
    have hf0 : F (m + 1) (m + 2) = 0 := F_eq_zero_of_lt (by omega)
    rw [hf0, mul_zero, add_zero] at h3
    exact h3.trans h4
  have hsum :
      ∑ k ∈ Finset.range (m + 2), ((k + 1 : ℤ)) ^ 2 * F (m + 1) (k + 1) =
        ∑ k ∈ Finset.range (m + 2),
          (((m + 1) * (m + 2) : ℤ) - (k : ℤ) * (k + 1)) * F (m + 1) k :=
    Finset.sum_congr rfl fun k _ => k_sq_term m k
  rw [← hshift] at hsum
  have hexp :
      ∑ k ∈ Finset.range (m + 2),
        (((m + 1) * (m + 2) : ℤ) - (k : ℤ) * (k + 1)) * F (m + 1) k =
      ((m + 1) * (m + 2) : ℤ) * D (m + 1) -
        ∑ k ∈ Finset.range (m + 2), (k : ℤ) ^ 2 * F (m + 1) k -
        ∑ k ∈ Finset.range (m + 2), (k : ℤ) * F (m + 1) k := by
    have hsub : ∀ k : ℕ, (((m + 1) * (m + 2) : ℤ) - (k : ℤ) * (k + 1)) * F (m + 1) k =
        ((m + 1) * (m + 2) : ℤ) * F (m + 1) k - (k : ℤ) ^ 2 * F (m + 1) k -
        (k : ℤ) * F (m + 1) k := fun k => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  linarith

lemma two_mul_a (m : ℕ) :
    2 * (a (m + 1) : ℤ) =
      (4 * (m + 1 : ℤ) ^ 2 + 7 * (m + 1 : ℤ) + 2) * D (m + 1) - (m + 1 : ℤ) * D m := by
  have ha : (a (m + 1) : ℤ) =
      ∑ k ∈ Finset.range (m + 2), F (m + 1) k * (2 * (k : ℤ) + 1) ^ 2 := by
    simp only [a, F]
    push_cast
    rfl
  have hexp : ∑ k ∈ Finset.range (m + 2), F (m + 1) k * (2 * (k : ℤ) + 1) ^ 2 =
      4 * (∑ k ∈ Finset.range (m + 2), (k : ℤ) ^ 2 * F (m + 1) k) +
      4 * (∑ k ∈ Finset.range (m + 2), (k : ℤ) * F (m + 1) k) + D (m + 1) := by
    have hterm : ∀ k : ℕ, F (m + 1) k * (2 * (k : ℤ) + 1) ^ 2 =
        4 * ((k : ℤ) ^ 2 * F (m + 1) k) + 4 * ((k : ℤ) * F (m + 1) k) + F (m + 1) k :=
      fun k => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hk1 := k_sum_id m
  have hk2 := k_sq_sum_id m
  linarith

-- Step 2: Inductive bounds on u n = D n / D (n - 1)

lemma D_pos (n : ℕ) : 0 < D n := by
  have h0 : (1 : ℤ) = F n 0 := by simp [F]
  have hle : F n 0 ≤ D n := by
    refine Finset.single_le_sum (fun k _ => ?_) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    simp only [F]
    positivity
  linarith

noncomputable def u (n : ℕ) : ℝ := (D n : ℝ) / (D (n - 1) : ℝ)

lemma u_rec (m : ℕ) :
    u (m + 2) = (6 * (m : ℝ) + 9) / ((m : ℝ) + 2) -
      ((m : ℝ) + 1) / (((m : ℝ) + 2) * u (m + 1)) := by
  have hd : ((m : ℝ) + 2) * (D (m + 2) : ℝ) -
      3 * (2 * ((m : ℝ) + 1) + 1) * (D (m + 1) : ℝ) +
      ((m : ℝ) + 1) * (D m : ℝ) = 0 := by
    exact_mod_cast D_rec m
  have hd1 : (D (m + 1) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast D_pos (m + 1))
  have hd0 : (D m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast D_pos m)
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  simp only [u]
  have hsub : m + 2 - 1 = m + 1 := rfl
  have hsub1 : m + 1 - 1 = m := rfl
  rw [hsub, hsub1]
  field_simp
  linarith

noncomputable def α : ℝ := 3 + 2 * Real.sqrt 2

lemma α_sq : α ^ 2 = 6 * α - 1 := by
  dsimp [α]
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination 4 * h

lemma α_cube : α ^ 3 = 35 * α - 6 := by
  calc α ^ 3 = α * α ^ 2 := by ring
    _ = α * (6 * α - 1) := by rw [α_sq]
    _ = 6 * α ^ 2 - α := by ring
    _ = 6 * (6 * α - 1) - α := by rw [α_sq]
    _ = 35 * α - 6 := by ring

lemma α_pow4 : α ^ 4 = 204 * α - 35 := by
  calc α ^ 4 = α * α ^ 3 := by ring
    _ = α * (35 * α - 6) := by rw [α_cube]
    _ = 35 * α ^ 2 - 6 * α := by ring
    _ = 35 * (6 * α - 1) - 6 * α := by rw [α_sq]
    _ = 204 * α - 35 := by ring

lemma α_bounds : (5828 / 1000 : ℝ) < α ∧ α < 5829 / 1000 := by
  have hs1 : (14142 / 10000 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2 : Real.sqrt 2 < (14143 / 10000 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  dsimp [α]
  constructor <;> linarith

noncomputable def L (n : ℕ) : ℝ := α - α / (2 * n) - 1 / (10 * (n : ℝ) ^ 2)

noncomputable def U (n : ℕ) : ℝ := α - α / (2 * n)

lemma L_pos {n : ℕ} (hn : 5 ≤ n) : 0 < L n := by
  have hx : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hα := α_bounds
  have hmul : 0 < (10 * (n : ℝ) ^ 2) * L n := by
    dsimp [L]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
    have h1 : 0 < α * ((n : ℝ) * 2 - 1) := by nlinarith [hα.1, hα.2]
    nlinarith [hα.1, hα.2]
  exact pos_of_mul_pos_right hmul (by positivity)

lemma D4_val : D 4 = 321 := by decide
lemma D5_val : D 5 = 1683 := by decide

lemma u_bounds (n : ℕ) (hn : 5 ≤ n) : L n < u n ∧ u n < U n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hu5 : u 5 = 1683 / 321 := by
      simp [u, D4_val, D5_val]
    have hα := α_bounds
    dsimp [L, U]
    rw [hu5]
    push_cast
    constructor <;> linarith
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hrec := u_rec m
    have hLpos : 0 < L (m + 1) := L_pos hn
    have hUpos : 0 < U (m + 1) := lt_trans ih.1 ih.2 |>.trans' hLpos
    have hinv1 : 1 / U (m + 1) < 1 / u (m + 1) := one_div_lt_one_div_of_lt (lt_trans hLpos ih.1) ih.2
    have hinv2 : 1 / u (m + 1) < 1 / L (m + 1) := one_div_lt_one_div_of_lt hLpos ih.1
    have hx : (5 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hn
    have hα := α_bounds
    have hsq := α_sq
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    constructor
    · have hstep1 : (6 * (m : ℝ) + 9) / ((m : ℝ) + 2) - ((m : ℝ) + 1) / (((m : ℝ) + 2) * L (m + 1)) <
          u (m + 2) := by
        rw [hrec]
        have h1 : ((m : ℝ) + 1) / ((m : ℝ) + 2) * (1 / u (m + 1)) <
            ((m : ℝ) + 1) / ((m : ℝ) + 2) * (1 / L (m + 1)) :=
          mul_lt_mul_of_pos_left hinv2 (by positivity)
        have heq1 : ((m : ℝ) + 1) / (((m : ℝ) + 2) * u (m + 1)) =
            ((m : ℝ) + 1) / ((m : ℝ) + 2) * (1 / u (m + 1)) := by field_simp
        have heq2 : ((m : ℝ) + 1) / (((m : ℝ) + 2) * L (m + 1)) =
            ((m : ℝ) + 1) / ((m : ℝ) + 2) * (1 / L (m + 1)) := by field_simp
        linarith
      have hstep2 : L (m + 1 + 1) <
          (6 * (m : ℝ) + 9) / ((m : ℝ) + 2) - ((m : ℝ) + 1) / (((m : ℝ) + 2) * L (m + 1)) := by
        rw [← sub_pos]
        set x : ℝ := (m : ℝ) + 1
        have hdenom : 0 < 10 * x ^ 2 * (x + 1) ^ 2 * L (m + 1) := by positivity
        suffices hnum : 0 < 10 * x ^ 2 * (x + 1) ^ 2 * L (m + 1) *
            ((6 * (m : ℝ) + 9) / ((m : ℝ) + 2) - ((m : ℝ) + 1) / (((m : ℝ) + 2) * L (m + 1)) -
              L (m + 1 + 1)) by
          exact pos_of_mul_pos_right hnum hdenom.le
        have hLnz : L (m + 1) ≠ 0 := ne_of_gt hLpos
        have hm2nz : (m : ℝ) + 2 ≠ 0 := ne_of_gt hm2pos
        field_simp
        dsimp [L]
        push_cast
        have xnz : x ≠ 0 := ne_of_gt hm1pos
        have x1nz : x + 1 ≠ 0 := by positivity
        field_simp
        set k : ℝ := x - 5
        have hk : 0 ≤ k := by dsimp [k]; linarith
        have hx_k : (m : ℝ) = k + 4 := by dsimp [k, x]; ring
        have hid :
            x ^ 2 * (x + 1) ^ 2 *
              (2 * 10 * ((10 * α * (m + 1) * (2 * (m + 1) - 1) - 2) * (m * 6 + 9) -
                  2 * 10 * (m + 1) ^ 3) * (m + 1 + 1) ^ 2 -
                (m + 2) * (10 * α * (m + 1) * (2 * (m + 1) - 1) - 2) *
                  (10 * α * (m + 1 + 1) * (2 * (m + 1 + 1) - 1) - 2)) =
            x ^ 2 * (x + 1) ^ 3 *
              ((80 * α - 340) * k ^ 2 + (840 * α - 3860) * k + (2220 * α - 10924)) := by
          have hx_eq : x = k + 5 := by dsimp [k]; ring
          rw [hx_k, hx_eq]
          ring_nf
          simp only [α_sq]
          ring
        rw [hid]
        have hc2 : 0 < 80 * α - 340 := by linarith [hα.1]
        have hc1 : 0 < 840 * α - 3860 := by linarith [hα.1]
        have hc0 : 0 < 2220 * α - 10924 := by linarith [hα.1]
        have hpoly : 0 < (80 * α - 340) * k ^ 2 + (840 * α - 3860) * k + (2220 * α - 10924) :=
          add_pos_of_nonneg_of_pos
            (add_nonneg (mul_nonneg hc2.le (sq_nonneg k)) (mul_nonneg hc1.le hk)) hc0
        have hpos : 0 < x ^ 2 * (x + 1) ^ 3 *
            ((80 * α - 340) * k ^ 2 + (840 * α - 3860) * k + (2220 * α - 10924)) :=
          mul_pos (by positivity) hpoly
        linarith
      linarith
    · have hstep1 : u (m + 2) <
          (6 * (m : ℝ) + 9) / ((m : ℝ) + 2) - ((m : ℝ) + 1) / (((m : ℝ) + 2) * U (m + 1)) := by
        rw [hrec]
        have h1 : ((m : ℝ) + 1) / ((m : ℝ) + 2) * (1 / U (m + 1)) <
            ((m : ℝ) + 1) / ((m : ℝ) + 2) * (1 / u (m + 1)) :=
          mul_lt_mul_of_pos_left hinv1 (by positivity)
        have heq1 : ((m : ℝ) + 1) / (((m : ℝ) + 2) * u (m + 1)) =
            ((m : ℝ) + 1) / ((m : ℝ) + 2) * (1 / u (m + 1)) := by field_simp
        have heq2 : ((m : ℝ) + 1) / (((m : ℝ) + 2) * U (m + 1)) =
            ((m : ℝ) + 1) / ((m : ℝ) + 2) * (1 / U (m + 1)) := by field_simp
        linarith
      have hstep2 :
          (6 * (m : ℝ) + 9) / ((m : ℝ) + 2) - ((m : ℝ) + 1) / (((m : ℝ) + 2) * U (m + 1)) <
            U (m + 1 + 1) := by
        rw [← sub_pos]
        set x : ℝ := (m : ℝ) + 1
        have hdenom : 0 < 2 * x * (x + 1) * U (m + 1) := by positivity
        suffices hnum : 0 < 2 * x * (x + 1) * U (m + 1) *
            (U (m + 1 + 1) - ((6 * (m : ℝ) + 9) / ((m : ℝ) + 2) -
              ((m : ℝ) + 1) / (((m : ℝ) + 2) * U (m + 1)))) by
          exact pos_of_mul_pos_right hnum hdenom.le
        have hUnz : U (m + 1) ≠ 0 := ne_of_gt hUpos
        have hm2nz : (m : ℝ) + 2 ≠ 0 := ne_of_gt hm2pos
        field_simp
        dsimp [U]
        push_cast
        have xnz : x ≠ 0 := ne_of_gt hm1pos
        have x1nz : x + 1 ≠ 0 := by positivity
        field_simp
        set k : ℝ := x - 5
        have hk : 0 ≤ k := by dsimp [k]; linarith
        have hx_k : (m : ℝ) = k + 4 := by dsimp [k, x]; ring
        have hid :
            x * (x + 1) *
              ((m + 2) * α ^ 2 * (2 * (m + 1) - 1) * (2 * (m + 1 + 1) - 1) -
                2 * (m + 1 + 1) * (α * (2 * (m + 1) - 1) * (m * 6 + 9) - 2 * (m + 1) ^ 2)) =
            x * (x + 1) ^ 2 := by
          have hx_eq : x = k + 5 := by dsimp [k]; ring
          rw [hx_k, hx_eq]
          ring_nf
          simp only [α_sq]
          ring
        rw [hid]
        have hpos : 0 < x * (x + 1) ^ 2 := by positivity
        linarith
      linarith

-- Step 3: Monotonicity and limit of r n

lemma a_pos (n : ℕ) : 0 < a n := by
  have h0 : 1 ≤ n.choose 0 * (n + 0).choose 0 * (2 * 0 + 1) ^ 2 := by simp
  have hle : n.choose 0 * (n + 0).choose 0 * (2 * 0 + 1) ^ 2 ≤ a n :=
    Finset.single_le_sum (f := fun k => n.choose k * (n + k).choose k * (2 * k + 1) ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  omega

lemma r_pos (n : ℕ) : 0 < r n := by
  dsimp [r]
  exact div_pos (by exact_mod_cast a_pos (n + 1)) (by exact_mod_cast a_pos n)

lemma u_tendsto : Tendsto u atTop (𝓝 α) := by
  have hL : Tendsto L atTop (𝓝 α) := by
    have h1 : Tendsto (fun n : ℕ => α / (2 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ => 1 / (10 * (n : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 10)
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
    have hlim : α - 0 - 0 = α := by ring
    rw [← hlim]
    exact (tendsto_const_nhds.sub h1).sub h2
  have hU : Tendsto U atTop (𝓝 α) := by
    have h1 : Tendsto (fun n : ℕ => α / (2 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
    have hlim : α - 0 = α := by ring
    rw [← hlim]
    exact tendsto_const_nhds.sub h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
    (eventually_atTop.mpr ⟨5, fun n hn => (u_bounds n hn).1.le⟩)
    (eventually_atTop.mpr ⟨5, fun n hn => (u_bounds n hn).2.le⟩)

noncomputable def P (x : ℝ) : ℝ := 4 * x ^ 2 + 7 * x + 2

lemma P_pos {x : ℝ} (hx : 0 ≤ x) : 0 < P x := by dsimp [P]; positivity

lemma five_lt_L {n : ℕ} (hn : 5 ≤ n) : (5 : ℝ) < L n := by
  have hx : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hα := α_bounds
  have hmul : (5 : ℝ) * (10 * (n : ℝ) ^ 2) < L n * (10 * (n : ℝ) ^ 2) := by
    dsimp [L]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
    have h1 : 0 < (10 * α - 50) * (n : ℝ) - 5 * α := by nlinarith [hα.1]
    nlinarith [hα.1]
  exact lt_of_mul_lt_mul_right hmul (by positivity)

lemma r_eq_u {n : ℕ} (hn : 1 ≤ n) :
    r n = (P ((n : ℝ) + 1) * u (n + 1) - ((n : ℝ) + 1)) / (P n - n / u n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have ha1 : 2 * (a (m + 1) : ℝ) =
      P ((m : ℝ) + 1) * (D (m + 1) : ℝ) - ((m : ℝ) + 1) * (D m : ℝ) := by
    dsimp [P]
    exact_mod_cast two_mul_a m
  have ha2 : 2 * (a (m + 2) : ℝ) =
      P ((m : ℝ) + 2) * (D (m + 2) : ℝ) - ((m : ℝ) + 2) * (D (m + 1) : ℝ) := by
    dsimp [P]
    have h : 2 * (a (m + 1 + 1) : ℝ) =
        (4 * ((m : ℝ) + 1 + 1) ^ 2 + 7 * ((m : ℝ) + 1 + 1) + 2) * (D (m + 1 + 1) : ℝ) -
          ((m : ℝ) + 1 + 1) * (D (m + 1) : ℝ) := by
      exact_mod_cast two_mul_a (m + 1)
    linarith
  have hd1 : (D (m + 1) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast D_pos (m + 1))
  have hd0 : (D m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast D_pos m)
  have hden : P ((m : ℝ) + 1) - ((m : ℝ) + 1) / u (m + 1) =
      2 * (a (m + 1) : ℝ) / (D (m + 1) : ℝ) := by
    simp only [u, show m + 1 - 1 = m from rfl]
    field_simp
    linarith
  have hnum : P ((m : ℝ) + 1 + 1) * u (m + 1 + 1) - ((m : ℝ) + 1 + 1) =
      2 * (a (m + 2) : ℝ) / (D (m + 1) : ℝ) := by
    simp only [u, show m + 1 + 1 - 1 = m + 1 from rfl]
    have hp : P ((m : ℝ) + 1 + 1) = P ((m : ℝ) + 2) := by dsimp [P]; ring
    rw [hp]
    field_simp
    linarith [ha2]
  rw [show m.succ = m + 1 from rfl]
  push_cast
  rw [hnum, hden]
  dsimp [r]
  push_cast
  field_simp

lemma r_tendsto : Tendsto r atTop (𝓝 α) := by
  have hr_ev : ∀ᶠ n : ℕ in atTop,
      r n = ((P ((n : ℝ) + 1) / (n : ℝ) ^ 2) * u (n + 1) - ((n : ℝ) + 1) / (n : ℝ) ^ 2) /
        (P n / (n : ℝ) ^ 2 - (n : ℝ) / ((n : ℝ) ^ 2 * u n)) := by
    refine eventually_atTop.mpr ⟨5, fun n hn => ?_⟩
    rw [r_eq_u (by omega)]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hu0 : u n ≠ 0 := ne_of_gt (lt_trans (by norm_num) (lt_trans (five_lt_L hn) (u_bounds n hn).1))
    field_simp
  rw [tendsto_congr' hr_ev]
  have hp1 : Tendsto (fun n : ℕ => P ((n : ℝ) + 1) / (n : ℝ) ^ 2) atTop (𝓝 4) := by
    have h : ∀ᶠ n : ℕ in atTop,
        P ((n : ℝ) + 1) / (n : ℝ) ^ 2 = 4 + 15 / (n : ℝ) + 13 / (n : ℝ) ^ 2 := by
      refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      dsimp [P]; field_simp; ring
    rw [tendsto_congr' h]
    have h15 : Tendsto (fun n : ℕ => (15 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h13 : Tendsto (fun n : ℕ => (13 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds.add h15).add h13
  have hp0 : Tendsto (fun n : ℕ => P n / (n : ℝ) ^ 2) atTop (𝓝 4) := by
    have h : ∀ᶠ n : ℕ in atTop,
        P n / (n : ℝ) ^ 2 = 4 + 7 / (n : ℝ) + 2 / (n : ℝ) ^ 2 := by
      refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      dsimp [P]; field_simp
    rw [tendsto_congr' h]
    have h7 : Tendsto (fun n : ℕ => (7 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds.add h7).add h2
  have hu1 : Tendsto (fun n : ℕ => u (n + 1)) atTop (𝓝 α) :=
    u_tendsto.comp (tendsto_add_atTop_nat 1)
  have hlin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have h : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) ^ 2 = 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
      refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [tendsto_congr' h]
    simpa [one_div] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
  have hden2 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) ^ 2 * u n)) atTop (𝓝 0) := by
    have h : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n : ℝ) ^ 2 * u n) = (1 / (n : ℝ)) / u n := by
      refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [tendsto_congr' h]
    have hα0 : α ≠ 0 := by linarith [α_bounds.1]
    have hdiv : Tendsto (fun n : ℕ => (1 / (n : ℝ)) / u n) atTop (𝓝 (0 / α)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div u_tendsto hα0
    rwa [zero_div] at hdiv
  have hnum := (hp1.mul hu1).sub hlin
  have hden := hp0.sub hden2
  have hlim : (4 * α - 0) / (4 - 0) = α := by ring
  rw [← hlim]
  exact hnum.div hden (by norm_num)

noncomputable def R_lo (n : ℕ) : ℝ :=
  (P ((n : ℝ) + 1) * L (n + 1) - ((n : ℝ) + 1)) / (P n - n / U n)

noncomputable def R_hi (n : ℕ) : ℝ :=
  (P ((n : ℝ) + 1) * U (n + 1) - ((n : ℝ) + 1)) / (P n - n / L n)

lemma r_bounds_ge5 {n : ℕ} (hn : 5 ≤ n) : R_lo n < r n ∧ r n < R_hi n := by
  have hn1 : 1 ≤ n := by omega
  have h5n : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hLn := five_lt_L hn
  have hLn1 := five_lt_L (by omega : 5 ≤ n + 1)
  have hu := u_bounds n hn
  have hu1 := u_bounds (n + 1) (by omega)
  have hUpos : 0 < U n := lt_trans (by norm_num) (lt_trans hLn (lt_trans hu.1 hu.2))
  have hLpos : 0 < L n := lt_trans (by norm_num) hLn
  have hupos : 0 < u n := lt_trans hLpos hu.1
  have hP1pos : 0 < P ((n : ℝ) + 1) := P_pos (by positivity)
  have hnum1 : P ((n : ℝ) + 1) * L (n + 1) - ((n : ℝ) + 1) <
      P ((n : ℝ) + 1) * u (n + 1) - ((n : ℝ) + 1) := by nlinarith
  have hnum2 : P ((n : ℝ) + 1) * u (n + 1) - ((n : ℝ) + 1) <
      P ((n : ℝ) + 1) * U (n + 1) - ((n : ℝ) + 1) := by nlinarith
  have hnum_pos : 0 < P ((n : ℝ) + 1) * L (n + 1) - ((n : ℝ) + 1) := by
    dsimp [P]; nlinarith
  have hdiv1 : (n : ℝ) / U n < n / u n := div_lt_div_of_pos_left (by positivity) hupos hu.2
  have hdiv2 : (n : ℝ) / u n < n / L n := div_lt_div_of_pos_left (by positivity) hLpos hu.1
  have hden1 : P n - n / L n < P n - n / u n := by linarith
  have hden2 : P n - n / u n < P n - n / U n := by linarith
  have hden_pos : 0 < P n - n / L n := by
    have : (n : ℝ) / L n < n / 5 := div_lt_div_of_pos_left (by positivity) (by norm_num) hLn
    dsimp [P]; nlinarith
  rw [r_eq_u hn1]
  dsimp [R_lo, R_hi]
  constructor
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [div_lt_div_iff₀ (by linarith) hden_pos]
    nlinarith

lemma R_lo_pos {n : ℕ} (hn : 5 ≤ n) : 0 < R_lo n := by
  have h5n : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hLn := five_lt_L hn
  have hLn1 := five_lt_L (by omega : 5 ≤ n + 1)
  have hu := u_bounds n hn
  have hUpos : 0 < U n := lt_trans (by norm_num) (lt_trans hLn (lt_trans hu.1 hu.2))
  have hnum_pos : 0 < P ((n : ℝ) + 1) * L (n + 1) - ((n : ℝ) + 1) := by
    dsimp [P]; nlinarith
  have hden_pos : 0 < P n - n / U n := by
    have : (n : ℝ) / U n < n / 5 := div_lt_div_of_pos_left (by positivity) (by norm_num) (lt_trans hLn (lt_trans hu.1 hu.2))
    dsimp [P]; nlinarith
  exact div_pos hnum_pos hden_pos

noncomputable def NL (x : ℝ) : ℝ := 10 * α * x ^ 2 - 5 * α * x - 1
noncomputable def NU (x : ℝ) : ℝ := α * (2 * x - 1)

noncomputable def num_lo (x : ℝ) : ℝ :=
  (P (x + 1) * NL (x + 1) - 10 * (x + 1) ^ 3) * NU x

noncomputable def den_lo (x : ℝ) : ℝ :=
  10 * (x + 1) ^ 2 * (P x * NU x - 2 * x ^ 2)

noncomputable def num_hi (x : ℝ) : ℝ :=
  (P (x + 1) * NU (x + 1) - 2 * (x + 1) ^ 2) * NL x

noncomputable def den_hi (x : ℝ) : ℝ :=
  2 * (x + 1) * (P x * NL x - 10 * x ^ 3)

lemma R_poly_pos {n : ℕ} (hn : 5 ≤ n) :
    0 < den_lo n ∧ 0 < den_hi n ∧ 0 < num_lo n ∧ 0 < P n - n / U n ∧ 0 < P n - n / L n := by
  have h5n : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hα := α_bounds.1
  have hL_gt : ∀ m : ℕ, 5 ≤ m → 5 < 10 * α * (m : ℝ) ^ 2 - 5 * α * m - 1 := by
    intro m hm; have : (5 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 0 < (10 * α - 50) * m - 5 * α := by nlinarith
    nlinarith
  have hNL_gt : ∀ m : ℕ, 5 ≤ m → 5 * (10 * (m : ℝ) ^ 2) < NL m := by
    intro m hm; have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [NL]
    have h1 : 0 < (10 * α - 50) * m - 5 * α := by nlinarith
    nlinarith
  have hNU_gt : ∀ m : ℕ, 5 ≤ m → 5 * (2 * (m : ℝ)) < NU m := by
    intro m hm; have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [NU]; nlinarith
  have h1 : 0 < P n * NU n - 2 * (n : ℝ) ^ 2 := by
    have := hNU_gt n hn; dsimp [P]; nlinarith
  have h2 : 0 < P n * NL n - 10 * (n : ℝ) ^ 3 := by
    have := hNL_gt n hn; dsimp [P]; nlinarith
  have h3 : 0 < P ((n : ℝ) + 1) * NL ((n : ℝ) + 1) - 10 * ((n : ℝ) + 1) ^ 3 := by
    have := hNL_gt (n + 1) (by omega); push_cast at this; dsimp [P]; nlinarith
  have hNU_pos : 0 < NU n := by dsimp [NU]; nlinarith
  have hLn := five_lt_L hn
  have hUn : (5 : ℝ) < U n := lt_trans hLn (lt_trans (u_bounds n hn).1 (u_bounds n hn).2)
  have hden1 : 0 < P n - n / U n := by
    have : (n : ℝ) / U n < n / 5 := div_lt_div_of_pos_left (by positivity) (by norm_num) hUn
    dsimp [P]; nlinarith
  have hden2 : 0 < P n - n / L n := by
    have : (n : ℝ) / L n < n / 5 := div_lt_div_of_pos_left (by positivity) (by norm_num) hLn
    dsimp [P]; nlinarith
  refine ⟨?_, ?_, ?_, hden1, hden2⟩
  · dsimp [den_lo]; positivity
  · dsimp [den_hi]; positivity
  · dsimp [num_lo]; positivity

lemma R_lo_eq {n : ℕ} (hn : 5 ≤ n) : R_lo n = num_lo n / den_lo n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h5n : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hNU : NU n ≠ 0 := by dsimp [NU]; have := α_bounds.1; nlinarith
  have hL1 : L (n + 1) = NL ((n : ℝ) + 1) / (10 * ((n : ℝ) + 1) ^ 2) := by
    dsimp [L, NL]; push_cast; field_simp; ring
  have hUn : U n = NU n / (2 * n) := by dsimp [U, NU]; field_simp
  obtain ⟨_, _, _, hden1, _⟩ := R_poly_pos hn
  have hden1' : P n - n / (NU n / (2 * n)) ≠ 0 := by rw [← hUn]; exact ne_of_gt hden1
  dsimp [R_lo, num_lo, den_lo]
  rw [hL1, hUn]
  field_simp

lemma R_hi_eq {n : ℕ} (hn : 5 ≤ n) : R_hi n = num_hi n / den_hi n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h5n : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hNL : NL n ≠ 0 := by
    dsimp [NL]; have := α_bounds.1
    have h1 : 0 < (10 * α - 50) * (n : ℝ) - 5 * α := by nlinarith
    have h2 : 5 * (10 * (n : ℝ) ^ 2) < 10 * α * (n : ℝ) ^ 2 - 5 * α * n - 1 := by nlinarith
    have h3 : (0 : ℝ) < 5 * (10 * (n : ℝ) ^ 2) := by positivity
    linarith
  have hLn : L n = NL n / (10 * (n : ℝ) ^ 2) := by dsimp [L, NL]; field_simp; ring
  have hU1 : U (n + 1) = NU ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1)) := by
    dsimp [U, NU]; push_cast; field_simp
  obtain ⟨_, _, _, _, hden2⟩ := R_poly_pos hn
  have hden2' : P n - n / (NL n / (10 * (n : ℝ) ^ 2)) ≠ 0 := by rw [← hLn]; exact ne_of_gt hden2
  dsimp [R_hi, num_hi, den_hi]
  rw [hLn, hU1]
  field_simp

lemma R_lo_hi_poly {n : ℕ} (hn : 5 ≤ n) :
    R_hi (n + 1) < R_lo n ∧ (n : ℝ) * ((n : ℝ) + 1) * (R_hi n / R_lo (n + 1) - 1) < 2 := by
  have hα := α_bounds.1
  have h5n : (5 : ℝ) ≤ n := by exact_mod_cast hn
  set k : ℝ := (n : ℝ) - 5
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have hx_k : (n : ℝ) = k + 5 := by dsimp [k]; ring
  obtain ⟨hdlo0, hdhi0, hnlo0, _, _⟩ := R_poly_pos hn
  obtain ⟨hdlo1, hdhi1, hnlo1, _, _⟩ := R_poly_pos (by omega : 5 ≤ n + 1)
  push_cast at hdlo1 hdhi1 hnlo1
  constructor
  · rw [R_lo_eq hn, R_hi_eq (by omega)]
    push_cast
    rw [div_lt_div_iff₀ hdhi1 hdlo0, ← sub_pos]
    have hid :
        num_lo (n : ℝ) * den_hi ((n : ℝ) + 1) - num_hi ((n : ℝ) + 1) * den_lo (n : ℝ) =
          (332160 * α - 56960) * k ^ 8 + (15868480 * α - 2721280) * k ^ 7 +
          (330858224 * α - 56740720) * k ^ 6 + (3932227976 * α - 674382480) * k ^ 5 +
          (29135835602 * α - 4996999850) * k ^ 4 + (137812314224 * α - 23636525640) * k ^ 3 +
          (406345807710 * α - 69695466990) * k ^ 2 + (682815443224 * α - 117118225560) * k +
          (500601523104 * α - 85866717240) := by
      dsimp [num_lo, den_lo, num_hi, den_hi, P, NL, NU]
      rw [hx_k]
      ring_nf
      simp only [α_cube, α_sq]
      ring
    rw [hid]
    have h8 : 0 < 332160 * α - 56960 := by linarith
    have h7 : 0 < 15868480 * α - 2721280 := by linarith
    have h6 : 0 < 330858224 * α - 56740720 := by linarith
    have h5 : 0 < 3932227976 * α - 674382480 := by linarith
    have h4 : 0 < 29135835602 * α - 4996999850 := by linarith
    have h3 : 0 < 137812314224 * α - 23636525640 := by linarith
    have h2 : 0 < 406345807710 * α - 69695466990 := by linarith
    have h1 : 0 < 682815443224 * α - 117118225560 := by linarith
    have h0 : 0 < 500601523104 * α - 85866717240 := by linarith
    nlinarith [pow_nonneg hk 8, pow_nonneg hk 7, pow_nonneg hk 6, pow_nonneg hk 5,
      pow_nonneg hk 4, pow_nonneg hk 3, pow_nonneg hk 2]
  · rw [R_hi_eq hn, R_lo_eq (by omega)]
    push_cast
    rw [← sub_pos]
    have hden_prod : 0 < den_hi (n : ℝ) * num_lo ((n : ℝ) + 1) := mul_pos hdhi0 hnlo1
    have hrew :
        2 - (n : ℝ) * ((n : ℝ) + 1) * (num_hi (n : ℝ) / den_hi (n : ℝ) /
          (num_lo ((n : ℝ) + 1) / den_lo ((n : ℝ) + 1)) - 1) =
        (2 * (den_hi (n : ℝ) * num_lo ((n : ℝ) + 1)) -
          (n : ℝ) * ((n : ℝ) + 1) * (num_hi (n : ℝ) * den_lo ((n : ℝ) + 1) -
            den_hi (n : ℝ) * num_lo ((n : ℝ) + 1))) /
          (den_hi (n : ℝ) * num_lo ((n : ℝ) + 1)) := by
      field_simp
    rw [hrew]
    refine div_pos ?_ hden_prod
    have hid :
        2 * (den_hi (n : ℝ) * num_lo ((n : ℝ) + 1)) -
          (n : ℝ) * ((n : ℝ) + 1) * (num_hi (n : ℝ) * den_lo ((n : ℝ) + 1) -
            den_hi (n : ℝ) * num_lo ((n : ℝ) + 1)) =
          (108160 * α - 18560) * k ^ 10 + (7750720 * α - 1329920) * k ^ 9 +
          (242385264 * α - 41588400) * k ^ 8 + (4388600040 * α - 752976080) * k ^ 7 +
          (51190947974 * α - 8782984330) * k ^ 6 + (403272654794 * α - 69190235430) * k ^ 5 +
          (2177935319562 * α - 373672093590) * k ^ 4 + (7975873120998 * α - 1368439553170) * k ^ 3 +
          (18979445616112 * α - 3256374140640) * k ^ 2 + (26526394092856 * α - 4551283144840) * k +
          (16548388927296 * α - 2839340915520) := by
      dsimp [num_lo, den_lo, num_hi, den_hi, P, NL, NU]
      rw [hx_k]
      ring_nf
      simp only [α_cube, α_sq]
      ring
    rw [hid]
    have h10 : 0 < 108160 * α - 18560 := by linarith
    have h9 : 0 < 7750720 * α - 1329920 := by linarith
    have h8 : 0 < 242385264 * α - 41588400 := by linarith
    have h7 : 0 < 4388600040 * α - 752976080 := by linarith
    have h6 : 0 < 51190947974 * α - 8782984330 := by linarith
    have h5 : 0 < 403272654794 * α - 69190235430 := by linarith
    have h4 : 0 < 2177935319562 * α - 373672093590 := by linarith
    have h3 : 0 < 7975873120998 * α - 1368439553170 := by linarith
    have h2 : 0 < 18979445616112 * α - 3256374140640 := by linarith
    have h1 : 0 < 26526394092856 * α - 4551283144840 := by linarith
    have h0 : 0 < 16548388927296 * α - 2839340915520 := by linarith
    nlinarith [pow_nonneg hk 10, pow_nonneg hk 9, pow_nonneg hk 8, pow_nonneg hk 7,
      pow_nonneg hk 6, pow_nonneg hk 5, pow_nonneg hk 4, pow_nonneg hk 3, pow_nonneg hk 2]

lemma r_strict_anti (n : ℕ) : r (n + 1) < r n := by
  by_cases hn : 5 ≤ n
  · have h1 := (r_bounds_ge5 (by omega : 5 ≤ n + 1)).2
    have h2 := (R_lo_hi_poly hn).1
    have h3 := (r_bounds_ge5 hn).1
    linarith
  · have hnat : a n * a (n + 2) < a (n + 1) ^ 2 := by
      interval_cases n <;> decide
    have hreal : (a n : ℝ) * (a (n + 2) : ℝ) < (a (n + 1) : ℝ) ^ 2 := by exact_mod_cast hnat
    dsimp [r]
    rw [div_lt_div_iff₀ (by exact_mod_cast a_pos (n + 1)) (by exact_mod_cast a_pos n)]
    linarith

lemma r_ratio_bound {n : ℕ} (hn : 5 ≤ n) :
    (n : ℝ) * ((n : ℝ) + 1) * (r n / r (n + 1) - 1) < 2 := by
  have h1 := (r_bounds_ge5 hn).2
  have h2 := (r_bounds_ge5 (by omega : 5 ≤ n + 1)).1
  have hlo : 0 < R_lo (n + 1) := R_lo_pos (by omega)
  have hdiv : r n / r (n + 1) < R_hi n / R_lo (n + 1) := by
    rw [div_lt_div_iff₀ (r_pos (n + 1)) hlo]
    nlinarith [r_pos n, r_pos (n + 1)]
  have hmul : (n : ℝ) * ((n : ℝ) + 1) * (r n / r (n + 1) - 1) <
      (n : ℝ) * ((n : ℝ) + 1) * (R_hi n / R_lo (n + 1) - 1) := by
    refine mul_lt_mul_of_pos_left (by linarith) (by positivity)
  exact lt_trans hmul (R_lo_hi_poly hn).2

-- Step 4: Strict monotonicity of s n for n ≥ 1

lemma s_pos {n : ℕ} : 0 < s n := by
  dsimp [s]
  exact div_pos (Real.rpow_pos_of_pos (by exact_mod_cast a_pos (n + 1)) _)
    (Real.rpow_pos_of_pos (by exact_mod_cast a_pos n) _)

lemma a_zero_val : a 0 = 1 := by decide
lemma a_two_val : a 2 = 205 := by decide
lemma a_five_val : a 5 = 114483 := by decide
lemma a_six_val : a 6 = 839917 := by decide

lemma log_a_eq_sum_log_r (n : ℕ) :
    Real.log (a n : ℝ) = ∑ k ∈ Finset.range n, Real.log (r k) := by
  induction n with
  | zero => simp [a_zero_val]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have ha1 : (a (n + 1) : ℝ) = r n * (a n : ℝ) := by
      dsimp [r]
      have ha0 : (a n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast a_pos n)
      field_simp
    rw [ha1, Real.log_mul (ne_of_gt (r_pos n)) (ne_of_gt (by exact_mod_cast a_pos n))]
    ring

lemma log_s_eq {n : ℕ} (_hn : 1 ≤ n) :
    Real.log (s n) = Real.log (a (n + 1) : ℝ) / ((n : ℝ) + 1) - Real.log (a n : ℝ) / (n : ℝ) := by
  dsimp [s]
  have ha0 : 0 < (a n : ℝ) := by exact_mod_cast a_pos n
  have ha1 : 0 < (a (n + 1) : ℝ) := by exact_mod_cast a_pos (n + 1)
  rw [Real.log_div (Real.rpow_pos_of_pos ha1 _).ne' (Real.rpow_pos_of_pos ha0 _).ne',
    Real.log_rpow ha1, Real.log_rpow ha0]
  ring

lemma s_strict_mono (n : ℕ) (hn : 1 ≤ n) : s n < s (n + 1) := by
  by_cases hn5 : 5 ≤ n
  · rw [← Real.log_lt_log_iff s_pos s_pos, ← sub_pos]
    have hmul_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
    suffices hgoal : 0 < (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) *
        (Real.log (s (n + 1)) - Real.log (s n)) by
      exact pos_of_mul_pos_right hgoal hmul_pos.le
    rw [log_s_eq (by omega), log_s_eq hn]
    rw [show n + 1 + 1 = n + 2 from rfl]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 from by ring]
    have ha1 : Real.log (a (n + 1) : ℝ) = Real.log (r n) + Real.log (a n : ℝ) := by
      rw [log_a_eq_sum_log_r (n + 1), Finset.sum_range_succ, ← log_a_eq_sum_log_r n]
      ring
    have ha2 : Real.log (a (n + 2) : ℝ) =
        Real.log (r (n + 1)) + Real.log (r n) + Real.log (a n : ℝ) := by
      rw [log_a_eq_sum_log_r (n + 2), Finset.sum_range_succ, ← log_a_eq_sum_log_r (n + 1), ha1]
      ring
    have hlog_ratio : Real.log (r n / r (n + 1)) = Real.log (r n) - Real.log (r (n + 1)) :=
      Real.log_div (r_pos n).ne' (r_pos (n + 1)).ne'
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hid :
        (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) *
          ((Real.log (a (n + 2) : ℝ) / ((n : ℝ) + 2) - Real.log (a (n + 1) : ℝ) / ((n : ℝ) + 1)) -
            (Real.log (a (n + 1) : ℝ) / ((n : ℝ) + 1) - Real.log (a n : ℝ) / (n : ℝ))) =
        2 * (Real.log (a n : ℝ) - (n : ℝ) * Real.log (r n)) -
          (n : ℝ) * ((n : ℝ) + 1) * Real.log (r n / r (n + 1)) := by
      rw [ha2, ha1, hlog_ratio]
      field_simp
      ring
    rw [hid]
    have hsum_id : Real.log (a n : ℝ) - (n : ℝ) * Real.log (r n) =
        ∑ k ∈ Finset.range n, Real.log (r k / r n) := by
      rw [log_a_eq_sum_log_r n]
      have hconst : (n : ℝ) * Real.log (r n) = ∑ _k ∈ Finset.range n, Real.log (r n) := by
        simp
      rw [hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (Real.log_div (r_pos k).ne' (r_pos n).ne').symm
    have hr_anti : StrictAnti r := strictAnti_nat_of_succ_lt r_strict_anti
    have hterm_nonneg : ∀ k ∈ Finset.range n, 0 ≤ Real.log (r k / r n) := by
      intro k hk
      have hkn : k ≤ n := (Finset.mem_range.mp hk).le
      have hrle : r n ≤ r k := hr_anti.antitone hkn
      exact Real.log_nonneg ((one_le_div (r_pos n)).mpr hrle)
    have hsub_ge : Real.log (r 0 / r n) + Real.log (r 1 / r n) ≤
        ∑ k ∈ Finset.range n, Real.log (r k / r n) := by
      have hpair : ({0, 1} : Finset ℕ) ⊆ Finset.range n := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]
        omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair fun k hk _ => hterm_nonneg k hk
      rw [Finset.sum_pair (by norm_num)] at hle
      exact hle
    have hr01 : r 0 * r 1 = 205 := by
      dsimp [r]
      have ha0 : (a 0 : ℝ) = 1 := by exact_mod_cast a_zero_val
      have ha2' : (a 2 : ℝ) = 205 := by exact_mod_cast a_two_val
      have ha1_nz : (a 1 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast a_pos 1)
      rw [ha0, ha2']
      field_simp
    have hcomb : Real.log (r 0 / r n) + Real.log (r 1 / r n) =
        Real.log (205 / (r n) ^ 2) := by
      rw [← Real.log_mul (div_pos (r_pos 0) (r_pos n)).ne' (div_pos (r_pos 1) (r_pos n)).ne']
      congr 1
      have hrn_nz : r n ≠ 0 := (r_pos n).ne'
      calc (r 0 / r n) * (r 1 / r n) = (r 0 * r 1) / (r n) ^ 2 := by ring
        _ = 205 / (r n) ^ 2 := by rw [hr01]
    have hrn_le_r5 : r n ≤ r 5 := hr_anti.antitone hn5
    have hr5_lt : r 5 < 8 := by
      dsimp [r]
      have ha5 : (a 5 : ℝ) = 114483 := by exact_mod_cast a_five_val
      have ha6 : (a 6 : ℝ) = 839917 := by exact_mod_cast a_six_val
      rw [ha5, ha6]
      norm_num
    have hgt1 : 1 < Real.log (205 / (r n) ^ 2) := by
      rw [← Real.log_exp 1]
      apply Real.log_lt_log (Real.exp_pos 1)
      have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hrn_pos : 0 < r n := r_pos n
      have hsq : (r n) ^ 2 < 64 := by nlinarith
      have h205 : (3 : ℝ) < 205 / (r n) ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hrn_pos)]
        linarith
      exact lt_trans hexp h205
    have hpart1 : 2 < 2 * (Real.log (a n : ℝ) - (n : ℝ) * Real.log (r n)) := by
      rw [hsum_id]
      linarith
    have hpart2 : (n : ℝ) * ((n : ℝ) + 1) * Real.log (r n / r (n + 1)) < 2 := by
      have hlog_le : Real.log (r n / r (n + 1)) ≤ r n / r (n + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (r_pos n) (r_pos (n + 1)))
      have hmul : (n : ℝ) * ((n : ℝ) + 1) * Real.log (r n / r (n + 1)) ≤
          (n : ℝ) * ((n : ℝ) + 1) * (r n / r (n + 1) - 1) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      exact lt_of_le_of_lt hmul (r_ratio_bound hn5)
    linarith
  · have hnat : a (n + 1) ^ (2 * n * (n + 2)) <
        a n ^ ((n + 1) * (n + 2)) * a (n + 2) ^ (n * (n + 1)) := by
      interval_cases n <;> decide
    have hreal : ((a (n + 1) : ℝ) ^ (2 * n * (n + 2))) <
        (a n : ℝ) ^ ((n + 1) * (n + 2)) * (a (n + 2) : ℝ) ^ (n * (n + 1)) := by
      exact_mod_cast hnat
    have ha0 : 0 < (a n : ℝ) := by exact_mod_cast a_pos n
    have ha1 : 0 < (a (n + 1) : ℝ) := by exact_mod_cast a_pos (n + 1)
    have ha2 : 0 < (a (n + 2) : ℝ) := by exact_mod_cast a_pos (n + 2)
    have hp : 0 < n * (n + 1) * (n + 2) := by positivity
    rw [← Real.rpow_lt_rpow_iff s_pos.le s_pos.le
      (by exact_mod_cast hp : (0 : ℝ) < (n * (n + 1) * (n + 2) : ℕ))]
    dsimp [s]
    rw [Real.div_rpow (Real.rpow_nonneg ha1.le _) (Real.rpow_nonneg ha0.le _),
      Real.div_rpow (Real.rpow_nonneg ha2.le _) (Real.rpow_nonneg ha1.le _),
      div_lt_div_iff₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha0 _) _)
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha1 _) _)]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have he1 : ((a (n + 1) : ℝ) ^ ((1 : ℝ) / (n + 1))) ^ ((n * (n + 1) * (n + 2) : ℕ) : ℝ) *
        ((a (n + 1) : ℝ) ^ ((1 : ℝ) / (n + 1))) ^ ((n * (n + 1) * (n + 2) : ℕ) : ℝ) =
        (a (n + 1) : ℝ) ^ (2 * n * (n + 2)) := by
      rw [← Real.rpow_mul ha1.le, ← Real.rpow_add ha1, ← Real.rpow_natCast]
      congr 1; push_cast; field_simp; ring
    have he2 : ((a (n + 2) : ℝ) ^ ((1 : ℝ) / (n + 1 + 1))) ^ ((n * (n + 1) * (n + 2) : ℕ) : ℝ) *
        ((a n : ℝ) ^ ((1 : ℝ) / n)) ^ ((n * (n + 1) * (n + 2) : ℕ) : ℝ) =
        (a n : ℝ) ^ ((n + 1) * (n + 2)) * (a (n + 2) : ℝ) ^ (n * (n + 1)) := by
      rw [← Real.rpow_mul ha2.le, ← Real.rpow_mul ha0.le,
        ← Real.rpow_natCast (a n : ℝ), ← Real.rpow_natCast (a (n + 2) : ℝ), mul_comm]
      congr 1
      · congr 1; push_cast; field_simp
      · congr 1; push_cast; field_simp; ring
    push_cast at he1 he2 ⊢
    rw [he1, he2]
    exact hreal

-- Step 5: Limit s n → 1

lemma cesaro_tendsto {x : ℕ → ℝ} {L : ℝ} (hx : Tendsto x atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, x k) / (n : ℝ)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hx (ε / 2) (by linarith)
  set C : ℝ := ∑ k ∈ Finset.range N, |x k - L|
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (N + 1) M, fun n hn => ?_⟩
  have hnN : N + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by
    have : 1 ≤ n := by omega
    positivity
  rw [Real.dist_eq]
  have hdiff : (∑ k ∈ Finset.range n, x k) / (n : ℝ) - L =
      (∑ k ∈ Finset.range n, (x k - L)) / (n : ℝ) := by
    have hL : L = (∑ _k ∈ Finset.range n, L) / (n : ℝ) := by
      simp [ne_of_gt hn_pos]
    conv_lhs => rhs; rw [hL]
    rw [← sub_div, Finset.sum_sub_distrib]
  rw [hdiff, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
  have hsplit : ∑ k ∈ Finset.range n, (x k - L) =
      (∑ k ∈ Finset.range N, (x k - L)) + ∑ k ∈ Finset.Ico N n, (x k - L) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : N ≤ n)]
  rw [hsplit]
  have h1 : |∑ k ∈ Finset.range N, (x k - L)| ≤ C := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ k ∈ Finset.Ico N n, (x k - L)| ≤ ((n - N : ℕ) : ℝ) * (ε / 2) := by
    calc |∑ k ∈ Finset.Ico N n, (x k - L)|
        ≤ ∑ k ∈ Finset.Ico N n, |x k - L| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico N n, (ε / 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN : N ≤ k := (Finset.mem_Ico.mp hk).1
          exact (hN k hkN).le
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
  have h3 : ((n - N : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n N
  have h4 : C < ε / 2 * n := by
    have hMn : (2 * C / ε) < n := lt_of_lt_of_le hM (by exact_mod_cast hnM)
    rw [div_lt_iff₀ hε] at hMn
    linarith
  calc |∑ k ∈ Finset.range N, (x k - L) + ∑ k ∈ Finset.Ico N n, (x k - L)|
      ≤ |∑ k ∈ Finset.range N, (x k - L)| + |∑ k ∈ Finset.Ico N n, (x k - L)| := abs_add_le _ _
    _ ≤ C + ((n - N : ℕ) : ℝ) * (ε / 2) := add_le_add h1 h2
    _ ≤ C + (n : ℝ) * (ε / 2) := by nlinarith
    _ < ε / 2 * (n : ℝ) + (n : ℝ) * (ε / 2) := by linarith
    _ = ε * (n : ℝ) := by ring

lemma s_tendsto : Tendsto s atTop (𝓝 1) := by
  have hα_pos : 0 < α := by linarith [α_bounds.1]
  have hlog_r : Tendsto (fun k : ℕ => Real.log (r k)) atTop (𝓝 (Real.log α)) :=
    (Real.continuousAt_log hα_pos.ne').tendsto.comp r_tendsto
  have hces := cesaro_tendsto hlog_r
  have hlog_a : Tendsto (fun n : ℕ => Real.log (a n : ℝ) / (n : ℝ)) atTop (𝓝 (Real.log α)) := by
    refine hces.congr fun n => ?_
    rw [log_a_eq_sum_log_r n]
  have hlog_a1 :
      Tendsto (fun n : ℕ => Real.log (a (n + 1) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (Real.log α)) := by
    have := hlog_a.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using this
  have hlog_s : Tendsto (fun n : ℕ => Real.log (s n)) atTop (𝓝 0) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        Real.log (s n) = Real.log (a (n + 1) : ℝ) / ((n : ℝ) + 1) - Real.log (a n : ℝ) / (n : ℝ) :=
      eventually_atTop.mpr ⟨1, fun n hn => log_s_eq hn⟩
    rw [tendsto_congr' hev]
    simpa using hlog_a1.sub hlog_a
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log (s n))) atTop (𝓝 (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog_s
  rw [Real.exp_zero] at hexp
  exact hexp.congr fun n => Real.exp_log s_pos

end ProofA180364

theorem OMA.solution : type_of% @OMA.S_oeis_a180364.main := by
  refine ⟨ProofA180364.r_strict_anti, ?_, ProofA180364.s_strict_mono, ProofA180364.s_tendsto⟩
  simpa [ProofA180364.α] using ProofA180364.r_tendsto
