import OMAStatements.S_oeis_a257838
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

open OMA.S_oeis_a257838

theorem OMA.solution : type_of% @OMA.S_oeis_a257838.main := fun t => by
  let F (j : ℕ) : ℤ := Nat.fib j
  let B (a b : ℕ) : ℤ := a.choose b
  have fn (j : ℕ) : F (j + 2) = F j + F (j + 1) := by simpa [F] using congrArg (fun a : ℕ => (a : ℤ)) (Nat.fib_add_two (n := j))
  have ps a b : B (a + 1) (b + 1) = B a b + B a (b + 1) := by simp [B, Nat.choose_succ_succ']
  have st r j : partialSums (r + 1) (j + 1) = partialSums (r + 1) j + partialSums r (j + 1) := by
    rw [partialSums, Finset.sum_range_succ, partialSums]
  have fc r : partialSums r 0 = 0 ∧ partialSums r 1 = 1 ∧ partialSums r 2 = (r : ℤ) + 1 := by
    induction r with
    | zero => decide
    | succ r ih =>
      have h0 : partialSums (r + 1) 0 = 0 := by simp [partialSums, ih.1]
      have h1 := st r 0; have h2 := st r 1; simp only [zero_add, Nat.reduceAdd] at h1 h2; push_cast; omega
  let res r j : ℤ := partialSums (r + 2) (j + 2) - 4 * partialSums (r + 1) (j + 1) - partialSums r j
  have bdy j : partialSums 1 (j + 3) = F (j + 5) - 1 ∧ res 0 j = -(j : ℤ) - 1 := by
    induction j with
    | zero => decide
    | succ j ih =>
      refine ⟨by rw [st 0 (j + 3), ih.1]; exact (by change F (j + 5) - 1 + F (j + 4) = F (j + 6) - 1; linear_combination -(fn (j + 4))), ?_⟩
      have h := ih.2; dsimp [res] at h ⊢; rw [st 1 (j + 2), st 0 (j + 1), ih.1]
      have rz n : partialSums 0 n = F n := rfl
      simp only [rz, Nat.cast_succ] at h ⊢; linarith only [h, fn j, fn (j + 1), fn (j + 2), fn (j + 3)]
  have ai r j : res r j = B (r + j + 2) (r + 1) - 3 * B (r + j + 1) (r + 1) + B (r + j) (r + 1) := by
    induction r generalizing j with
    | zero => simp [(bdy j).2, B]; ring
    | succ r ih =>
      induction j with
      | zero => simp [res, (fc (r + 3)).2.2, (fc (r + 2)).2.1, (fc (r + 1)).1, B, Nat.choose_succ_self_right]; ring
      | succ j hj =>
        dsimp [res] at *; simp only [Nat.succ_add, Nat.add_succ] at *
        linear_combination hj + ih (j + 1) + st (r + 2) (j + 2) - 4 * st (r + 1) (j + 1) - st r j -
          ps (r + j + 3) (r + 1) + 3 * ps (r + j + 2) (r + 1) - ps (r + j + 1) (r + 1)
  have di n : diagonal (n + 2) - 4 * diagonal (n + 1) - diagonal n = -B (2 * n + 1) (n + 2) := by
    change res (n + 1) n = _; rw [ai]; simp only [show n + 1 + n = 2 * n + 1 by omega]
    have symm : B (2 * n + 1) n = B (2 * n + 1) (n + 1) := by dsimp [B]; rw [Nat.choose_symm_half]
    linear_combination ps (2 * n + 2) (n + 1) + ps (2 * n + 1) n - 2 * ps (2 * n + 1) (n + 1) + symm
  have bs (n : ℕ) : (n : ℤ) * (n + 3) * B (2 * (n + 1) + 1) (n + 1 + 2) = (2 * (n : ℤ) + 3) * (2 * n + 2) * B (2 * n + 1) (n + 2) := by
    have h1 := congrArg (fun a : ℕ => (a : ℤ)) (Nat.add_one_mul_choose_eq (2 * n + 1) (n + 2))
    have h2 := congrArg (fun a : ℕ => (a : ℤ)) (Nat.choose_mul_succ_eq (2 * n + 2) (n + 3))
    rw [show 2 * n + 2 + 1 - (n + 3) = n by omega] at h2; rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
    dsimp [B]; push_cast at h1 h2; linear_combination -(2 * (n : ℤ) + 3) * h1 - ((n : ℤ) + 3) * h2
  dsimp only; linear_combination (t : ℤ) * (t + 3) * di (t + 1) - (2 * (t : ℤ) + 3) * (2 * t + 2) * di t - bs t
