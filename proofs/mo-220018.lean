import OMAStatements.S_mo_220018

open Matrix Polynomial OMA.S_mo_220018

private lemma dimension_reduction {ι : Type} [Fintype ι] [DecidableEq ι] (G D : Square ι) :
    (product G D).charpoly = X^(Fintype.card ι) * (reduced G D).charpoly := by
  have h : Fintype.card ι ≤ Fintype.card (ι ⊕ ι) := by simp
  unfold product
  rw [charpoly_mul_comm_of_le _ _ h, fromCols_mul_fromRows, Fintype.card_sum,
    Nat.add_sub_cancel_left]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_220018.main := by
  refine ⟨fun {_} _ _ => dimension_reduction, ?_⟩
  let d : Fin 2 → ℝ := ![1,0]
  let e : Fin 2 → ℝ := ![0,1]
  let D := diagonal d
  let E := diagonal e
  have hDE : 1 - D = E := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [D, E, d, e, diagonal_apply]
  have hED : 1 - E = D := by rw [← hDE, sub_sub_cancel]
  have hd : D.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [d]
  have he : E.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [e]
  have hp : D.charpoly = E.charpoly := by
    simp [D, E, charpoly_diagonal, Fin.prod_univ_two, d, e, mul_comm]
  let x : Fin 2 → ℝ := ![2,0]
  have hblocks : scalarBlocks 1 x = D := by
    apply congrArg diagonal
    funext j
    fin_cases j <;> norm_num [x, d]
  refine ⟨1, x, D, E, by norm_num, ?_, hd, hDE ▸ he, he, hED ▸ hd, hp, ?_⟩
  · intro j
    fin_cases j <;> norm_num [x]
  rw [hblocks, dimension_reduction, dimension_reduction]
  have hdd : reduced D D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reduced, hDE, D, E, d, e, diagonal_mul_diagonal, diagonal_apply]
  have hed : reduced E D = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [reduced, hED, hDE, D, E, d, e, diagonal_mul_diagonal, diagonal_apply]
  rw [hdd, hed, charpoly_one, charpoly_zero]
  intro eq
  have h0 := congrArg (Polynomial.eval (1 : ℝ)) eq
  norm_num at h0
