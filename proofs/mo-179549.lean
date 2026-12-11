import OMAStatements.S_mo_179549

open OMA.S_mo_179549 Fin

/-
On Fin 4, R u v joins i and j when (u or i + j > 1) and (v or i + j < 5): R 0 1 is K_{2,2} plus
the edge 2-3, R 1 0 is K_{2,2} plus the edge 0-1. Their meet is K_{2,2} (gap 2) and their join is
K_4 (gap 4), while both have gap 2, so 2 + 4 exceeds 2 + 2. The gap bound uses x 0 + ... + x 3 = 0
and the square of x 0 + x 1 - x 2 - x 3; one witness vector per case gives equality.
-/

abbrev R (u v : Fin 2) : SimpleGraph (Fin 4) :=
  .fromRel fun i j => (0 < u ∨ 1 < i.1 + j) ∧ (0 < v ∨ i.1 + j < 5)

theorem OMA.solution : type_of% @OMA.S_mo_179549.main := by
  have g (u v : Fin 2) : IsGap (R u v) (if u * v = 1 then 4 else 2) := by
    refine ⟨fun x h => ?_, if 0 < v then ![1, -1, 0, 0] else ![0, 0, 1, -1], ?_, ?_, ?_⟩ <;> fin_cases u <;> fin_cases v <;>
        simp [energy, sum_univ_four] at * <;> norm_num <;> nlinarith [sq_nonneg (x 0 + x 1 - x 2 - x 3)]
  intro h
  have i : R 0 1 ⊓ R 1 0 = R 0 0 := by ext; simp; omega
  linarith [h 4 (by decide) _ _ (i ▸ by decide) 2 2 2 4 (g 0 1) (g 1 0) (i ▸ g 0 0) (by convert g 1 1 using 2; ext; simp; omega; rfl)]
