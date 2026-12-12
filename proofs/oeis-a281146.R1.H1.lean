import OMAReductions.R_oeis_a281146_R1
import Mathlib

-- Step oeis-a281146.R1.H1: hypothesis H1 of reduction oeis-a281146.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open PowerSeries
open OMA.S_oeis_a281146


namespace OMA.AuxStep
open OMA.S_oeis_a281146

def rad (n d : ℕ) : Bool :=
  decide (d = 0 ∨ (0 < n ∧ n < d) ∨ (d + 2 ≤ n ∧ d % 2 = 0))

lemma rule (c p q r s : Bool) :
    Nat.testBit 515 (c.toNat + 2 * (p.toNat + q.toNat + r.toNat + s.toNat)) = true ↔
    (p = false ∧ q = false ∧ r = false ∧ s = false) ∨
    (c = true ∧ p = true ∧ q = true ∧ r = true ∧ s = true) := by
  revert c p q r s
  decide

lemma neighbors (f : ℕ → Bool) (x y : ℤ) (b : Bool) :
    let d := x.natAbs + y.natAbs
    (f ((x-1).natAbs + y.natAbs) = b ∧ f ((x+1).natAbs + y.natAbs) = b ∧
     f (x.natAbs + (y-1).natAbs) = b ∧ f (x.natAbs + (y+1).natAbs) = b) ↔
    (f (if d = 0 then 1 else d-1) = b ∧ f (d+1) = b) := by
  dsimp only
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
    rcases lt_trichotomy y 0 with hy | hy | hy <;>
    split <;> first | omega | grind

lemma nextRad (n d : ℕ) :
    ((rad n (if d = 0 then 1 else d-1) = false ∧ rad n (d+1) = false) ∨
    (rad n d = true ∧ rad n (if d = 0 then 1 else d-1) = true ∧ rad n (d+1) = true)) ↔
    rad (n+1) d = true := by
  split <;> simp only [rad, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

lemma patternAt (n : ℕ) (x y : ℤ) :
    state n x y = rad n (x.natAbs + y.natAbs) := by
  induction n generalizing x y with
  | zero => simp [state, rad]
  | succ n ih =>
    apply Bool.eq_iff_iff.mpr
    rw [state, rule]
    simp only [ih, neighbors]
    exact nextRad _ _

lemma digits (k : ℕ) :
    99 * (∑ j ∈ Finset.range (2*k+1),
      if j % 2 = 0 then (10 : ℤ) ^ (2*k+2-j) else 0) =
    100 * (10 ^ (2*k+2) - 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2*k.succ+1 = 2*k+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, if_neg (by omega), if_pos (by omega),
      show 2*k.succ+2-(2*k+1+1) = 2 by omega, add_zero]
    have h : (∑ j ∈ Finset.range (2*k+1),
        if j % 2 = 0 then (10 : ℤ) ^ (2*k.succ+2-j) else 0) =
        (∑ j ∈ Finset.range (2*k+1),
        if j % 2 = 0 then (10 : ℤ) ^ (2*k+2-j) else 0) * 10^2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [Finset.mem_range] at hj
      split
      · rw [show 2*k.succ+2-j = 2*k+2-j+2 by omega, pow_add]
      · simp
    rw [h, show 2*k.succ+2 = 2*k+2+2 by omega, pow_add (10 : ℤ) (2*k+2)]
    linear_combination 100 * ih

lemma axis (k : ℕ) : 99 * a (2*k+2) = 100 * (10 ^ (2*k+2) - 1) := by
  unfold a
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have off (j : ℕ) (hj : 2*k+1 ≤ j) (hj' : j ≤ 2*k+2) :
      state (2*k+2) j 0 = false := by
    rw [patternAt]
    simp [rad]
    omega
  rw [off (2*k+2) (by omega) le_rfl, off (2*k+1) le_rfl (by omega)]
  simp only [Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero]
  rw [← digits k]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_range] at hj
  rw [patternAt]
  by_cases he : j % 2 = 0
  · simp [rad, he, show j + 2 ≤ 2*k+2 by omega]
  · simp [rad, he, show j ≠ 0 by omega, show ¬ 2*k+2 < j by omega]

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a281146_R1.H1 := by
  intro n hn he
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 2*k+2 := ⟨n/2-1, by omega⟩
  apply (eq_div_iff (by norm_num : (99 : ℚ) ≠ 0)).2
  rw [mul_comm]
  exact_mod_cast OMA.AuxStep.axis k
