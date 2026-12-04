import OMAStatements.S_mo_339145

open OMA.S_mo_339145

theorem OMA.solution : type_of% @OMA.S_mo_339145.main := by
  intro n A x
  have hcost (v : Fin n → ℝ) :
      2 * rankOneCost A v = 2 * rankOneCost (symmetricPart A) v +
        ∑ i : Fin n, ∑ j : Fin n, (A i j - A j i)^2 / 2 := by
    have hswap : (∑ i : Fin n, ∑ j : Fin n, (A j i - v j * v i)^2) =
        ∑ i : Fin n, ∑ j : Fin n, (A i j - v i * v j)^2 :=
      Finset.sum_comm
    unfold rankOneCost
    calc
      _ = (∑ i : Fin n, ∑ j : Fin n, (A i j - v i * v j)^2) +
          (∑ i : Fin n, ∑ j : Fin n, (A j i - v j * v i)^2) := by
        rw [hswap]
        ring
      _ = _ := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        unfold symmetricPart
        ring
  constructor
  · intro h y
    linarith [h y, hcost x, hcost y]
  · intro h y
    linarith [h y, hcost x, hcost y]