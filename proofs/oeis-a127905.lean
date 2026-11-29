import OMAStatements.S_oeis_a127905
import Mathlib

namespace OMA.Helpers
open OMA.S_oeis_a127905 Finset

/-- The summand of `a`. -/
def F (n k : ℕ) : ℚ :=
  (3 * (k : ℚ) + 1) * (n.choose (3 * k + 1) : ℚ) * ((3 * k).choose k : ℚ) / (2 * (k : ℚ) + 1)

theorem a_eq (n K : ℕ) (h : n ≤ 3 * K) (hK : 1 ≤ K) : a n = ∑ k ∈ range K, F n k := by
  have e : a n = ∑ k ∈ range ((n - 1) / 3 + 1), F n k := rfl
  rw [e]
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k _ hk
    rw [Finset.mem_range] at hk
    have hz : n.choose (3 * k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    unfold F
    rw [hz]
    simp

theorem choose_rel (N r : ℕ) :
    (N.choose (r + 1) : ℚ) * ((r : ℚ) + 1) = (N.choose r : ℚ) * ((N : ℚ) - r) := by
  rcases Nat.lt_or_ge N r with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]
    simp
  · have h2 := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq N r)
    push_cast [Nat.cast_sub h] at h2
    linarith

theorem tri (k : ℕ) :
    ((3 * (k + 1)).choose (k + 1) : ℚ) * ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2))
      = ((3 * k).choose k : ℚ) * (3 * (3 * (k : ℚ) + 1) * (3 * (k : ℚ) + 2)) := by
  have h1 := Nat.add_one_mul_choose_eq (3 * k + 2) k
  have h2 := Nat.choose_mul_succ_eq (3 * k + 1) k
  have h3 := Nat.choose_mul_succ_eq (3 * k) k
  rw [show 3 * k + 1 + 1 - k = 2 * k + 2 by omega, show 3 * k + 1 + 1 = 3 * k + 2 from rfl] at h2
  rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at h3
  have q1 := congrArg (Nat.cast : ℕ → ℚ) h1
  have q2 := congrArg (Nat.cast : ℕ → ℚ) h2
  have q3 := congrArg (Nat.cast : ℕ → ℚ) h3
  push_cast at q1 q2 q3
  rw [show 3 * (k + 1) = 3 * k + 2 + 1 by ring]
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hk1
  linear_combination (-(2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2)) * q1
    - (2 * (k : ℚ) + 1) * (3 * (k : ℚ) + 3) * q2 - (3 * (k : ℚ) + 3) * (3 * (k : ℚ) + 2) * q3

theorem step (N k : ℕ) :
    2 * (2 * ((N : ℚ) + 3) + 1) * ((N : ℚ) + 3 - 1) ^ 2 * F (N + 3) (k + 1)
      - 2 * ((N : ℚ) + 3) * (6 * ((N : ℚ) + 3) ^ 2 - 12 * ((N : ℚ) + 3) + 5) * F (N + 2) (k + 1)
      + 6 * ((N : ℚ) + 3) * ((N : ℚ) + 3 - 1) * (2 * ((N : ℚ) + 3) - 3) * F (N + 1) (k + 1)
      - 4 * ((N : ℚ) + 3) * ((N : ℚ) + 3 - 1) * ((N : ℚ) + 3 - 2) * F N (k + 1)
      = 27 * ((N : ℚ) + 3) * ((N : ℚ) + 3 - 1) * ((N : ℚ) + 3 - 2) * F N k := by
  have p1 : (N + 1).choose (3 * k + 4) = N.choose (3 * k + 3) + N.choose (3 * k + 4) :=
    Nat.choose_succ_succ' _ _
  have p2 : (N + 1).choose (3 * k + 3) = N.choose (3 * k + 2) + N.choose (3 * k + 3) :=
    Nat.choose_succ_succ' _ _
  have p3 : (N + 1).choose (3 * k + 2) = N.choose (3 * k + 1) + N.choose (3 * k + 2) :=
    Nat.choose_succ_succ' _ _
  have p4 : (N + 2).choose (3 * k + 4) = (N + 1).choose (3 * k + 3) + (N + 1).choose (3 * k + 4) :=
    Nat.choose_succ_succ' _ _
  have p5 : (N + 2).choose (3 * k + 3) = (N + 1).choose (3 * k + 2) + (N + 1).choose (3 * k + 3) :=
    Nat.choose_succ_succ' _ _
  have p6 : (N + 3).choose (3 * k + 4) = (N + 2).choose (3 * k + 3) + (N + 2).choose (3 * k + 4) :=
    Nat.choose_succ_succ' _ _
  have h32 : 3 * (k : ℚ) + 2 ≠ 0 := by positivity
  have h33 : 3 * (k : ℚ) + 3 ≠ 0 := by positivity
  have h34 : 3 * (k : ℚ) + 4 ≠ 0 := by positivity
  have h21 : 2 * (k : ℚ) + 1 ≠ 0 := by positivity
  have h22 : 2 * (k : ℚ) + 2 ≠ 0 := by positivity
  have h23 : 2 * ((k : ℚ) + 1) + 1 ≠ 0 := by positivity
  have x1 : (N.choose (3 * k + 2) : ℚ)
      = (N.choose (3 * k + 1) : ℚ) * ((N : ℚ) - (3 * (k : ℚ) + 1)) / (3 * (k : ℚ) + 2) := by
    rw [eq_div_iff h32]
    have h := choose_rel N (3 * k + 1)
    rw [show 3 * k + 1 + 1 = 3 * k + 2 from rfl] at h
    push_cast at h
    linarith
  have x2 : (N.choose (3 * k + 3) : ℚ)
      = (N.choose (3 * k + 2) : ℚ) * ((N : ℚ) - (3 * (k : ℚ) + 2)) / (3 * (k : ℚ) + 3) := by
    rw [eq_div_iff h33]
    have h := choose_rel N (3 * k + 2)
    rw [show 3 * k + 2 + 1 = 3 * k + 3 from rfl] at h
    push_cast at h
    linarith
  have x3 : (N.choose (3 * k + 4) : ℚ)
      = (N.choose (3 * k + 3) : ℚ) * ((N : ℚ) - (3 * (k : ℚ) + 3)) / (3 * (k : ℚ) + 4) := by
    rw [eq_div_iff h34]
    have h := choose_rel N (3 * k + 3)
    rw [show 3 * k + 3 + 1 = 3 * k + 4 from rfl] at h
    push_cast at h
    linarith
  have tq : ((3 * (k + 1)).choose (k + 1) : ℚ)
      = ((3 * k).choose k : ℚ) * (3 * (3 * (k : ℚ) + 1) * (3 * (k : ℚ) + 2))
        / ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2)) := by
    rw [eq_div_iff (mul_ne_zero h21 h22)]
    exact tri k
  unfold F
  rw [show 3 * (k + 1) + 1 = 3 * k + 4 by ring, p6, p4, p5, p1, p2, p3]
  push_cast
  rw [x3, x2, x1, tq]
  field_simp
  ring

theorem zero (N : ℕ) :
    2 * (2 * ((N : ℚ) + 3) + 1) * ((N : ℚ) + 3 - 1) ^ 2 * F (N + 3) 0
      - 2 * ((N : ℚ) + 3) * (6 * ((N : ℚ) + 3) ^ 2 - 12 * ((N : ℚ) + 3) + 5) * F (N + 2) 0
      + 6 * ((N : ℚ) + 3) * ((N : ℚ) + 3 - 1) * (2 * ((N : ℚ) + 3) - 3) * F (N + 1) 0
      - 4 * ((N : ℚ) + 3) * ((N : ℚ) + 3 - 1) * ((N : ℚ) + 3 - 2) * F N 0 = 0 := by
  simp only [F, Nat.choose_one_right, Nat.choose_zero_right,
    Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, mul_one, one_mul, div_one]
  push_cast
  ring

end OMA.Helpers

open OMA.Helpers OMA.S_oeis_a127905 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a127905.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have e0 := a_eq (N + 3) (N + 4) (by omega) (by omega)
  have e1 := a_eq (N + 2) (N + 4) (by omega) (by omega)
  have e2 := a_eq (N + 1) (N + 4) (by omega) (by omega)
  have e3 := a_eq N (N + 4) (by omega) (by omega)
  have e3' := a_eq N (N + 3) (by omega) (by omega)
  rw [Finset.sum_range_succ'] at e0 e1 e2 e3
  have hs := Finset.sum_congr (s₁ := range (N + 3)) rfl (fun k _ => step N k)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hz := zero N
  rw [show N + 3 - 1 = N + 2 by omega, show N + 3 - 2 = N + 1 by omega,
    show N + 3 - 3 = N by omega]
  push_cast
  linear_combination
    2 * (2 * ((N : ℚ) + 3) + 1) * ((N : ℚ) + 3 - 1) ^ 2 * e0
    - 2 * ((N : ℚ) + 3) * (6 * ((N : ℚ) + 3) ^ 2 - 12 * ((N : ℚ) + 3) + 5) * e1
    + 6 * ((N : ℚ) + 3) * ((N : ℚ) + 3 - 1) * (2 * ((N : ℚ) + 3) - 3) * e2
    - 4 * ((N : ℚ) + 3) * ((N : ℚ) + 3 - 1) * ((N : ℚ) + 3 - 2) * e3
    - 27 * ((N : ℚ) + 3) * ((N : ℚ) + 3 - 1) * ((N : ℚ) + 3 - 2) * e3'
    + hs + hz
