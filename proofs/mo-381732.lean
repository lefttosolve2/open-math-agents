import OMAStatements.S_mo_381732
import Mathlib

open OMA.S_mo_381732

private def axis {n : ℕ} (j : Fin n) (i : Fin n) : ℝ := if i = j then 1 else 0

private lemma axisCone {n : ℕ} (j : Fin n) : cone n (axis j) := by
  intro i
  unfold axis
  split <;> norm_num

private lemma axisDot {n : ℕ} (j k : Fin n) : dot n (axis j) (axis k) = axis k j := by
  simp [dot, axis, ite_mul]
  grind

theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  constructor
  · intro x y hx hy
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
    refine ⟨axis a, axis b, axisCone a, axisCone b, ?_, ?_, ?_⟩ <;> simp [axisDot, axis, hab]
