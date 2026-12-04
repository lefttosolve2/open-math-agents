import OMAStatements.S_mo_402233
import Mathlib

-- phi^2 = phi + 1 gives phi^(n+1) = fib (n+1) * phi + fib n by induction. The first (mis-indexed)
-- identity already fails at k = 1, where it would say phi = phi + 1.

open OMA.S_mo_402233 in
theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi : φ ^ 2 = φ + 1 := by
    unfold φ
    linear_combination (1 / 4 : ℝ) * h5
  have key : ∀ n : ℕ, φ ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * φ + (Nat.fib n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Nat.fib_add_two (n := n)]
      push_cast
      linear_combination (Nat.fib (n + 1) : ℝ) * hphi
  constructor
  · intro h
    have h1 := h 1 le_rfl
    simp [F] at h1
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := key (j + 1)
    simpa [F] using this
