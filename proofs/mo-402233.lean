import OMAStatements.S_mo_402233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  have hsq : OMA.S_mo_402233.φ ^ 2 = OMA.S_mo_402233.φ + 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    unfold OMA.S_mo_402233.φ
    linear_combination (1 / 4) * h5
  have key : ∀ m : ℕ, OMA.S_mo_402233.φ ^ (m + 1)
      = (Nat.fib (m + 1) : ℝ) * OMA.S_mo_402233.φ + (Nat.fib m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hfib : (Nat.fib (m + 2) : ℝ) = (Nat.fib m : ℝ) + (Nat.fib (m + 1) : ℝ) := by
        rw [Nat.fib_add_two]
        push_cast
        ring
      rw [show m + 1 + 1 = m + 2 from rfl, hfib]
      linear_combination OMA.S_mo_402233.φ * ih + (Nat.fib (m + 1) : ℝ) * hsq
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := h 1 le_rfl
    norm_num [OMA.S_mo_402233.F] at h1
  · intro k hk
    have hkey := key k
    unfold OMA.S_mo_402233.F
    rw [Nat.sub_add_cancel hk]
    exact hkey
