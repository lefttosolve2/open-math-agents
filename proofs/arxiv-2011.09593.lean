import OMAStatements.S_arxiv_2011_09593

open OMA.S_arxiv_2011_09593

private noncomputable def step : AddMonoidAlgebra ℤ (ZMod 5) :=
  AddMonoidAlgebra.single 1 1

private theorem row_eq (n : ℕ) (i : ZMod 5) :
    row n i = ((step + 1) ^ n).coeff i := by
  rw [add_pow, AddMonoidAlgebra.coeff_sum, row, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [step, Finsupp.single_apply, neg_add_eq_sub, sub_eq_zero, eq_comm]

private theorem row_succ (n : ℕ) (i : ZMod 5) :
    row (n + 1) i = row n i + row n (i - 1) := by
  simp only [row_eq, pow_succ, mul_add, mul_one, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, step, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
  simp [sub_eq_add_neg, add_comm]

private theorem centered_succ (n : ℕ) (i : ZMod 5) :
    centered (n + 1) i = centered n (i + 3) + centered n (i + 2) := by
  rw [centered, row_succ]
  simp only [centered, Nat.cast_add, Nat.cast_one]
  congr 1 <;> congr 1 <;> ring

private theorem centered_step (n : ℕ)
    (h₁ : centered n 1 = centered n 4) (h₂ : centered n 2 = centered n 3) :
    centered (n + 1) 0 = 2 * centered n 2 ∧
    centered (n + 1) 1 = centered n 1 + centered n 2 ∧
    centered (n + 1) 2 = centered n 0 + centered n 1 ∧
    centered (n + 1) 1 = centered (n + 1) 4 ∧
    centered (n + 1) 2 = centered (n + 1) 3 := by
  simp only [centered_succ,
    show (0 + 3 : ZMod 5) = 3 by decide, show (0 + 2 : ZMod 5) = 2 by decide,
    show (1 + 3 : ZMod 5) = 4 by decide, show (1 + 2 : ZMod 5) = 3 by decide,
    show (2 + 3 : ZMod 5) = 0 by decide, show (2 + 2 : ZMod 5) = 4 by decide,
    show (4 + 3 : ZMod 5) = 2 by decide, show (4 + 2 : ZMod 5) = 1 by decide,
    show (3 + 3 : ZMod 5) = 1 by decide, show (3 + 2 : ZMod 5) = 0 by decide,
    ← h₁, ← h₂]
  simp [two_mul, add_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09593.main := by
  intro n
  dsimp only
  induction n with
  | zero =>
    decide
  | succ n ih =>
    obtain ⟨h₁, h₂, hd₁, hd₂⟩ := ih
    obtain ⟨ha, hb, hc, hs₁, hs₂⟩ := centered_step (n + 1) h₁ h₂
    refine ⟨hs₁, hs₂, ?_, ?_⟩
    · rw [ha, hb, pow_succ]
      linear_combination -hd₂
    · rw [hb, hc, pow_succ, Nat.fib_add_two, Nat.cast_add]
      linear_combination -hd₁ - hd₂
