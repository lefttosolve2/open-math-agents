import OMAReductions.R_Green36_green_36_R1_H2_R1

/-!
# Green 36, step `R1.H2.R1.H1`: `ℕ` integer-power bounds ⟹ real exponent bounds

The reduction `R1.H2.R1` replaces the real statements `|H| ≤ n ^ (2 + 1/d)` and
`n ^ (2 - 1/d) ≤ |A_i| * |B_i|` by the pure-`ℕ` integer-power statements
`|H| ^ d ≤ n ^ (2 * d + 1)` and `n ^ (2 * d - 1) ≤ (|A_i| * |B_i|) ^ d`.
This step proves the `⇐` direction: from the integer witnesses one gets the real bounds with the
same `n`, `H`, `A`, `B`, by taking `d`-th roots.

* `|H| = ((|H|)^d)^(1/d) ≤ (n^(2d+1))^(1/d) = n^((2d+1)/d) = n^(2+1/d)`;
* `n^(2-1/d) = (n^(2d-1))^(1/d) ≤ (((|A_i|*|B_i|))^d)^(1/d) = |A_i|*|B_i|`.
-/

namespace OMA.BGreen36Bridge

open Green36

/-- Integer-power witnesses give the real exponent bounds. -/
theorem bridge
    (h : ∀ d N : ℕ, 1 ≤ d →
      ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
          (Nat.card H) ^ d ≤ n ^ (2 * d + 1) ∧
          (∀ i : Fin n, n ^ (2 * d - 1) ≤ ((A i).card * (B i).card) ^ d) ∧
          Green36.Green36Property A B) :
    ∀ d N : ℕ, 1 ≤ d →
      ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
          (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) ∧
          (∀ i : Fin n, (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) ≤ ((A i).card : ℝ) * ((B i).card : ℝ)) ∧
          Green36.Green36Property A B := by
  intro d N hd
  obtain ⟨n, hN, hn1, H, hgrp, hfin, A, B, hcard, hprod, hprop⟩ := h d N hd
  refine ⟨n, hN, hn1, H, hgrp, hfin, A, B, ?_, ?_, hprop⟩
  · -- `|H| ≤ n ^ (2 + 1/d)`
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
    have hm0 : (0 : ℝ) ≤ (Nat.card H : ℝ) := by positivity
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hcastr : (Nat.card H : ℝ) ^ ((d : ℕ) : ℝ) ≤ (n : ℝ) ^ ((2 * d + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast hcard
    have hstep : ((Nat.card H : ℝ) ^ ((d : ℕ) : ℝ)) ^ (1 / (d : ℝ)) ≤
        ((n : ℝ) ^ ((2 * d + 1 : ℕ) : ℝ)) ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hcastr (by positivity)
    have e1 : ((Nat.card H : ℝ) ^ ((d : ℕ) : ℝ)) ^ (1 / (d : ℝ)) = (Nat.card H : ℝ) := by
      rw [← Real.rpow_mul hm0]
      have h1 : ((d : ℕ) : ℝ) * (1 / (d : ℝ)) = 1 := by
        field_simp
      rw [h1, Real.rpow_one]
    have e2 : ((n : ℝ) ^ ((2 * d + 1 : ℕ) : ℝ)) ^ (1 / (d : ℝ)) =
        (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) := by
      have hexp : ((2 * d + 1 : ℕ) : ℝ) * (1 / (d : ℝ)) = 2 + (1 : ℝ) / (d : ℝ) := by
        push_cast
        field_simp
        try ring
      rw [← Real.rpow_mul hn0, hexp]
    rw [e1, e2] at hstep
    exact hstep
  · -- `n ^ (2 - 1/d) ≤ |A_i| * |B_i|`
    intro i
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hAB : (0 : ℝ) ≤ ((A i).card : ℝ) * ((B i).card : ℝ) := by positivity
    have hcastr : (n : ℝ) ^ ((2 * d - 1 : ℕ) : ℝ) ≤
        (((A i).card : ℝ) * ((B i).card : ℝ)) ^ ((d : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast hprod i
    have hstep : ((n : ℝ) ^ ((2 * d - 1 : ℕ) : ℝ)) ^ (1 / (d : ℝ)) ≤
        ((((A i).card : ℝ) * ((B i).card : ℝ)) ^ ((d : ℕ) : ℝ)) ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hcastr (by positivity)
    have f1 : ((n : ℝ) ^ ((2 * d - 1 : ℕ) : ℝ)) ^ (1 / (d : ℝ)) =
        (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) := by
      have hexp : ((2 * d - 1 : ℕ) : ℝ) * (1 / (d : ℝ)) = 2 - (1 : ℝ) / (d : ℝ) := by
        have h2d : 1 ≤ 2 * d := by omega
        rw [Nat.cast_sub h2d]
        push_cast
        field_simp
        try ring
      rw [← Real.rpow_mul hn0, hexp]
    have f2 : ((((A i).card : ℝ) * ((B i).card : ℝ)) ^ ((d : ℕ) : ℝ)) ^ (1 / (d : ℝ)) =
        ((A i).card : ℝ) * ((B i).card : ℝ) := by
      rw [← Real.rpow_mul hAB]
      have h1 : ((d : ℕ) : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp
      rw [h1, Real.rpow_one]
    rw [f1, f2] at hstep
    exact hstep

end OMA.BGreen36Bridge

/- The step itself. -/
open OMA.BGreen36Bridge in
theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := bridge
