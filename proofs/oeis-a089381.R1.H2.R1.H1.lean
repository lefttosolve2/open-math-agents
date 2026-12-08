import OMAReductions.R_oeis_a089381_R1_H2_R1

-- Step oeis-a089381.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a089381.R1.H2.R1
-- Credit: @manolosake

open OMA.S_oeis_a089381

private theorem cycles : ∀ i : Fin 181, 30 < i.val → P^[20] i = P^[18] i := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a089381_R1_H2_R1.H1 := fun k lo hi =>
  ⟨18, 2, by decide, cycles ⟨k, by omega⟩ lo⟩
