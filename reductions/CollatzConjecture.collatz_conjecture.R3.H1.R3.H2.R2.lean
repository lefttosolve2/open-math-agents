import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R3.H2.R2 of step CollatzConjecture.collatz_conjecture.R3.H1.R3.H2
-- Credit: @devin

/-!
# Mixed-triple harmonic mass as oriented affine boundary mass

The mixed-triple events in `R3.H1.R3.H2` behave differently on even and odd indices.
For `n = 2x`, exact Collatz branch simplification gives
`b x ↔ b (3x+2)` together with failure of `b x ↔ b (3x+1)`.  For
`n = 2x+1`, it gives `b (3x+2) ↔ b (x+1)` together with failure of
`b (3x+2) ↔ b (9x+8)`.

This reduction separates the harmonic convergence problem into these even-index
and odd-index oriented affine boundary parts.  The parts are disjoint and their
sum is exactly the original mixed-triple reciprocal sum.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2

open CollatzConjecture
open Classical

/-- Bounded reciprocal mass of even-index oriented affine boundary events.
The exact parity analysis in this file shows that these events can only occur at
indices divisible by `4`, where they have the renormalized form below. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ,
    (∑ n ∈ Finset.range N,
      if n % 4 = 0 ∧
          ((∃ t : ℕ, collatzStep^[t] (n / 4) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (3 * (n / 4) + 1) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (n / 4) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (9 * (n / 4) + 2) = 1))
      then (1 : ℝ) / ((n : ℝ) + 1) else 0) ≤ C

/-- Bounded reciprocal mass of odd-index oriented affine boundary events. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ,
    (∑ n ∈ Finset.range N,
      if n % 2 = 1 ∧
          ((∃ t : ℕ, collatzStep^[t] (3 * (n / 2) + 2) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (n / 2 + 1) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (3 * (n / 2) + 2) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (9 * (n / 2) + 8) = 1))
      then (1 : ℝ) / ((n : ℝ) + 1) else 0) ≤ C

lemma even_mixed_iff (x : ℕ) :
    (((∃ t : ℕ, collatzStep^[t] (2 * x) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (2 * x + 1) = 1)) ∧
      ¬ ((∃ t : ℕ, collatzStep^[t] (2 * x) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (3 * (2 * x) + 2) = 1))) ↔
    (((∃ t : ℕ, collatzStep^[t] x = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (3 * x + 2) = 1)) ∧
      ¬ ((∃ t : ℕ, collatzStep^[t] x = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (3 * x + 1) = 1))) := by
  have hdouble := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_double_iff x
  have hodd := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_odd_iff x
  have hright0 := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_double_iff (3 * x + 1)
  have hright :
      (∃ t : ℕ, collatzStep^[t] (3 * (2 * x) + 2) = 1) ↔
        ∃ t : ℕ, collatzStep^[t] (3 * x + 1) = 1 := by
    rw [show 3 * (2 * x) + 2 = 2 * (3 * x + 1) by omega]
    exact hright0
  rw [hdouble, hodd, hright]

lemma odd_mixed_iff (x : ℕ) :
    (((∃ t : ℕ, collatzStep^[t] (2 * x + 1) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] ((2 * x + 1) + 1) = 1)) ∧
      ¬ ((∃ t : ℕ, collatzStep^[t] (2 * x + 1) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (3 * (2 * x + 1) + 2) = 1))) ↔
    (((∃ t : ℕ, collatzStep^[t] (3 * x + 2) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (x + 1) = 1)) ∧
      ¬ ((∃ t : ℕ, collatzStep^[t] (3 * x + 2) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (9 * x + 8) = 1))) := by
  have hself := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_odd_iff x
  have hnext0 := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_double_iff (x + 1)
  have hnext :
      (∃ t : ℕ, collatzStep^[t] ((2 * x + 1) + 1) = 1) ↔
        ∃ t : ℕ, collatzStep^[t] (x + 1) = 1 := by
    rw [show (2 * x + 1) + 1 = 2 * (x + 1) by omega]
    exact hnext0
  have hlong0 := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_odd_iff (3 * x + 2)
  have hlong :
      (∃ t : ℕ, collatzStep^[t] (3 * (2 * x + 1) + 2) = 1) ↔
        ∃ t : ℕ, collatzStep^[t] (9 * x + 8) = 1 := by
    rw [show 3 * (2 * x + 1) + 2 = 2 * (3 * x + 2) + 1 by omega]
    rw [show 3 * (3 * x + 2) + 2 = 9 * x + 8 by omega] at hlong0
    exact hlong0
  rw [hself, hnext, hlong]

lemma xodd_no_even_affine (y : ℕ) :
    ¬ (((∃ t : ℕ, collatzStep^[t] (2 * y + 1) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (3 * (2 * y + 1) + 2) = 1)) ∧
      ¬ ((∃ t : ℕ, collatzStep^[t] (2 * y + 1) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (3 * (2 * y + 1) + 1) = 1))) := by
  intro h
  have hleft := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_odd_iff y
  have hright0 := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_double_iff (3 * y + 2)
  have hright :
      (∃ t : ℕ, collatzStep^[t] (3 * (2 * y + 1) + 1) = 1) ↔
        ∃ t : ℕ, collatzStep^[t] (3 * y + 2) = 1 := by
    rw [show 3 * (2 * y + 1) + 1 = 2 * (3 * y + 2) by omega]
    exact hright0
  have hsame : (∃ t : ℕ, collatzStep^[t] (2 * y + 1) = 1) ↔
      ∃ t : ℕ, collatzStep^[t] (3 * (2 * y + 1) + 1) = 1 := by
    rw [hleft, hright]
  exact h.2 hsame

lemma xeven_even_affine_iff (y : ℕ) :
    (((∃ t : ℕ, collatzStep^[t] (2 * y) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (3 * (2 * y) + 2) = 1)) ∧
      ¬ ((∃ t : ℕ, collatzStep^[t] (2 * y) = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (3 * (2 * y) + 1) = 1))) ↔
    (((∃ t : ℕ, collatzStep^[t] y = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (3 * y + 1) = 1)) ∧
      ¬ ((∃ t : ℕ, collatzStep^[t] y = 1) ↔
        (∃ t : ℕ, collatzStep^[t] (9 * y + 2) = 1))) := by
  have hleft := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_double_iff y
  have hmid0 := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_double_iff (3 * y + 1)
  have hmid :
      (∃ t : ℕ, collatzStep^[t] (3 * (2 * y) + 2) = 1) ↔
        ∃ t : ℕ, collatzStep^[t] (3 * y + 1) = 1 := by
    rw [show 3 * (2 * y) + 2 = 2 * (3 * y + 1) by omega]
    exact hmid0
  have hright := OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.basin_odd_iff (3 * y)
  have hright' :
      (∃ t : ℕ, collatzStep^[t] (3 * (2 * y) + 1) = 1) ↔
        ∃ t : ℕ, collatzStep^[t] (9 * y + 2) = 1 := by
    rw [show 3 * (2 * y) + 1 = 2 * (3 * y) + 1 by omega]
    rw [show 3 * (3 * y) + 2 = 9 * y + 2 by omega] at hright
    exact hright
  rw [hleft, hmid, hright']

lemma mixed_split_pointwise (n : ℕ) :
    (if ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
        ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))
      then (1 : ℝ) / ((n : ℝ) + 1) else 0) =
    (if n % 4 = 0 ∧
          ((∃ t : ℕ, collatzStep^[t] (n / 4) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (3 * (n / 4) + 1) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (n / 4) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (9 * (n / 4) + 2) = 1))
      then (1 : ℝ) / ((n : ℝ) + 1) else 0) +
    (if n % 2 = 1 ∧
          ((∃ t : ℕ, collatzStep^[t] (3 * (n / 2) + 2) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (n / 2 + 1) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (3 * (n / 2) + 2) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (9 * (n / 2) + 8) = 1))
      then (1 : ℝ) / ((n : ℝ) + 1) else 0) := by
  by_cases heven : n % 2 = 0
  · have hnotodd : ¬ n % 2 = 1 := by omega
    by_cases h4 : n % 4 = 0
    · have hn2 : n = 2 * (2 * (n / 4)) := by omega
      have hm1 := even_mixed_iff (2 * (n / 4))
      rw [← hn2] at hm1
      have hm2 := xeven_even_affine_iff (n / 4)
      have hm := hm1.trans hm2
      have hcond : (((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
        ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))) ↔
      (n % 4 = 0 ∧
          ((∃ t : ℕ, collatzStep^[t] (n / 4) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (3 * (n / 4) + 1) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (n / 4) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (9 * (n / 4) + 2) = 1))) := by
        constructor
        · intro h
          exact ⟨h4, hm.mp h⟩
        · intro h
          exact hm.mpr h.2
      rw [if_congr hcond rfl rfl]
      simp [hnotodd]
    · have hxmod : (n / 2) % 2 = 1 := by omega
      have hn : n = 2 * (n / 2) := by omega
      have hm := even_mixed_iff (n / 2)
      rw [← hn] at hm
      have hxodd : n / 2 = 2 * ((n / 2) / 2) + 1 := by
        rw [← hxmod]
        exact (Nat.div_add_mod (n / 2) 2).symm
      have hno := xodd_no_even_affine ((n / 2) / 2)
      rw [← hxodd] at hno
      have hnotmix : ¬ (((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
        ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))) := by
        intro h
        exact hno (hm.mp h)
      have hcond : (((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
        ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))) ↔
      (n % 4 = 0 ∧
          ((∃ t : ℕ, collatzStep^[t] (n / 4) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (3 * (n / 4) + 1) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (n / 4) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (9 * (n / 4) + 2) = 1))) := by
        constructor
        · intro h
          exact False.elim (hnotmix h)
        · intro h
          exact False.elim (h4 h.1)
      rw [if_congr hcond rfl rfl]
      simp [hnotodd]
  · have hodd : n % 2 = 1 := by omega
    have hnot4 : ¬ n % 4 = 0 := by omega
    have hn : n = 2 * (n / 2) + 1 := by omega
    have hm := odd_mixed_iff (n / 2)
    rw [← hn] at hm
    have hcond : (((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
        ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))) ↔
      (n % 2 = 1 ∧
          ((∃ t : ℕ, collatzStep^[t] (3 * (n / 2) + 2) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (n / 2 + 1) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (3 * (n / 2) + 2) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (9 * (n / 2) + 8) = 1))) := by
      constructor
      · intro h
        exact ⟨hodd, hm.mp h⟩
      · intro h
        exact hm.mpr h.2
    rw [if_congr hcond rfl rfl]
    simp [heven, hnot4]


lemma mixed_split_sum (N : ℕ) :
    (∑ n ∈ Finset.range N,
      if ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (n + 1) = 1)) ∧
        ¬ ((∃ t : ℕ, collatzStep^[t] n = 1) ↔
          (∃ t : ℕ, collatzStep^[t] (3 * n + 2) = 1))
      then (1 : ℝ) / ((n : ℝ) + 1) else 0) =
    (∑ n ∈ Finset.range N,
      if n % 4 = 0 ∧
          ((∃ t : ℕ, collatzStep^[t] (n / 4) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (3 * (n / 4) + 1) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (n / 4) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (9 * (n / 4) + 2) = 1))
      then (1 : ℝ) / ((n : ℝ) + 1) else 0) +
    (∑ n ∈ Finset.range N,
      if n % 2 = 1 ∧
          ((∃ t : ℕ, collatzStep^[t] (3 * (n / 2) + 2) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (n / 2 + 1) = 1)) ∧
          ¬ ((∃ t : ℕ, collatzStep^[t] (3 * (n / 2) + 2) = 1) ↔
            (∃ t : ℕ, collatzStep^[t] (9 * (n / 2) + 8) = 1))
      then (1 : ℝ) / ((n : ℝ) + 1) else 0) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => mixed_split_pointwise n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.H2 := by
  intro heven hodd
  obtain ⟨Ce, hCe⟩ := heven
  obtain ⟨Co, hCo⟩ := hodd
  refine ⟨Ce + Co, fun N => ?_⟩
  rw [mixed_split_sum N]
  exact add_le_add (hCe N) (hCo N)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2
