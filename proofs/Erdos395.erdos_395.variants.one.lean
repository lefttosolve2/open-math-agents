import FormalConjectures.ErdosProblems.«395»

-- Original proof: @ldy985. Previous simplifications: PR #99638 and @uchiha-asha.
-- For the perpendicular unit vectors 1 and i, each of the four signed sums
-- has squared norm two.

open Complex

theorem OMA.solution : type_of% @Erdos395.erdos_395.variants.one := by
  rintro ⟨c, hc, h⟩
  let z : Fin 2 → ℂ := ![1, I]
  specialize h 2 (by decide) z (by simp [Fin.forall_fin_two, z])
  obtain ⟨ε, s, b⟩ := Set.nonempty_of_ncard_ne_zero
    (show Erdos395.signedSumCount z 1 ≠ 0 by
      contrapose! h
      simp [h, hc])
  rcases s 0 with a | a <;> rcases s 1 with d | d <;>
    norm_num [Fin.sum_univ_two, z, a, d, norm_def, normSq_apply] at b
