-- Adapted from lefttosolve2/open-math-agents#117665 (Apache-2.0); modified.
import OMAStatements.S_mo_467195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc hc' hx hx₁ hu₀ hu_le hu_gt n
  have hstep : ∀ m : ℕ, u m = (x - (m : ℝ) * c) - ⌈x - (m : ℝ) * c⌉ + 1 := by
    intro m
    induction m with
    | zero =>
        have e : x - ((0:ℕ):ℝ) * c = x := by simp
        have h1 : ⌈x⌉ = 1 := by
          rw [Int.ceil_eq_iff]
          constructor <;> push_cast <;> linarith
        rw [hu₀, e, h1]
        push_cast
        ring
    | succ m ih =>
        have e : x - ((m + 1 : ℕ) : ℝ) * c = (x - (m : ℝ) * c) - c := by
          push_cast
          ring
        rw [e]
        generalize x - (m : ℝ) * c = r at ih ⊢
        have h1 := Int.le_ceil r
        have h2 := Int.ceil_lt_add_one r
        by_cases h : u m ≤ c
        · rw [hu_le m h]
          have hk : ⌈r - c⌉ = ⌈r⌉ - 1 := by
            rw [Int.ceil_eq_iff]
            push_cast
            constructor <;> linarith
          rw [hk]
          push_cast
          linarith
        · have h' : c < u m := lt_of_not_ge h
          rw [hu_gt m h']
          have hk : ⌈r - c⌉ = ⌈r⌉ := by
            rw [Int.ceil_eq_iff]
            constructor <;> linarith
          rw [hk]
          linarith
  exact hstep n
