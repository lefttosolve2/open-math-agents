import OMAStatements.S_mo_402233
import Mathlib

open OMA.S_mo_402233

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  have hp : φ^2 = φ+1 := by
    unfold φ
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    nlinarith
  constructor
  · intro h
    have h₁ := h 1 (by decide)
    norm_num [F, show Nat.fib 2 = 1 by decide, show Nat.fib 1 = 1 by decide] at h₁
  · intro k hk
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    clear hk
    induction n with
    | zero => simpa [F, show Nat.fib 2 = 1 by decide, show Nat.fib 1 = 1 by decide] using hp
    | succ n hn =>
      have hF : F (n+2) = F (n+1)+F n := by
        unfold F
        have h := (Nat.fib_add_two (n := n+1)).trans (Nat.add_comm _ _)
        exact_mod_cast h
      simp only [Nat.add_sub_cancel] at hn ⊢
      rw [show n+1+1+1 = (n+1+1)+1 by omega, pow_succ, hn, hF]
      linear_combination (F (n+1))*hp
