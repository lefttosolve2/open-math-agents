import OMAStatements.S_mo_440333
import Mathlib

open OMA.S_mo_440333

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  let δ : ℕ → ℝ := fun s => if s = 0 then 1 else 0
  have hs : (Function.support δ).Finite := by
    apply (Set.finite_singleton 0).subset
    intro x hx
    by_contra h
    exact hx (by simp [δ, show x ≠ 0 from h])
  have hH : H δ = δ := by
    funext s
    rw [H, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [δ, hn]
  have hfix (k : ℕ) : H^[k] δ = δ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hH]
  constructor
  · intro h
    have he := h δ hs 3 (by decide) 0
    rw [hfix, tsum_eq_single 0] at he
    · norm_num [δ] at he
    · intro n hn
      simp [δ, hn]
  · intro h
    have he := h δ hs
    rw [hfix, hfix, hH, tsum_eq_single 0] at he
    · norm_num [δ] at he
    · intro n hn
      simp [δ, hn]
