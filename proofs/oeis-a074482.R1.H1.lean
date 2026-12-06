import OMAReductions.R_oeis_a074482_R1

-- Step oeis-a074482.R1.H1
/-! For each `n ≤ 15` the listed index `j < 400` is a hit. The sequence `b n` is evaluated by iterating
the state `(k, b n (k + 1))`. -/
namespace OMA.P_oeis_a074482_R1_H1

open OMA.S_oeis_a074482

/-- One step of the recursion on the state `(k, b n (k + 1))`. -/
def stepB (n : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := (s.1 + 1, s.2 + s.2 % (s.1 + 1 + n))

theorem iter_eq (n : ℕ) : ∀ k, (stepB n)^[k] (0, 1) = (k, b n (k + 1)) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- The first hit index for `n = 0, …, 15`. -/
def W : List ℕ := [396, 395, 394, 3, 10, 9, 24, 23, 28, 13, 4, 25, 24, 9, 6, 15]

theorem table : ∀ n < 16, W.getD n 0 < 400 ∧
    ((stepB n)^[W.getD n 0] (0, 1)).2 % (W.getD n 0 + 1 + n) =
      ((stepB n)^[W.getD n 0] (0, 1)).2 / (W.getD n 0 + 1 + n) := by
  decide +kernel

end OMA.P_oeis_a074482_R1_H1

theorem OMA.solution : OMA.R_oeis_a074482_R1.H1 := by
  intro n hn
  have h := OMA.P_oeis_a074482_R1_H1.table n (by omega)
  rw [OMA.P_oeis_a074482_R1_H1.iter_eq] at h
  exact ⟨_, h.1, h.2⟩
