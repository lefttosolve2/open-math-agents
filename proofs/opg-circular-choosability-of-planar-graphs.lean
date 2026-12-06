import OMAStatements.S_opg_circular_choosability_of_planar_graphs
import Mathlib

/-!
# Proof of OPG circular choosability of planar graphs (q = 1 case of K₄)

1. Given lists `L : Fin 4 → Finset (Fin p)` of size ≥ 4, greedily picking distinct
   `c 0 ∈ L 0`, `c 1 ∈ (L 1).erase (c 0)`, `c 2 ∈ ((L 2).erase (c 0)).erase (c 1)`,
   and `c 3 ∈ (((L 3).erase (c 0)).erase (c 1)).erase (c 2)` succeeds by cardinality.
2. There is no injection `Fin 4 → Fin 3` by `Fintype.card_le_of_injective`.
-/

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  constructor
  · intro p L hL
    have h0 : (L 0).Nonempty := Finset.card_pos.mp (by have := hL 0; omega)
    obtain ⟨c0, hc0⟩ := h0
    have h1 : ((L 1).erase c0).Nonempty := by
      refine Finset.card_pos.mp ?_
      have := Finset.card_erase_le (s := L 1) (a := c0)
      have hL1 := hL 1
      have : (L 1).card - 1 ≤ ((L 1).erase c0).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨c1, hc1⟩ := h1
    have h2 : (((L 2).erase c0).erase c1).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hL2 := hL 2
      have h_a : (L 2).card - 1 ≤ ((L 2).erase c0).card := Finset.pred_card_le_card_erase
      have h_b : ((L 2).erase c0).card - 1 ≤ (((L 2).erase c0).erase c1).card :=
        Finset.pred_card_le_card_erase
      omega
    obtain ⟨c2, hc2⟩ := h2
    have h3 : ((((L 3).erase c0).erase c1).erase c2).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hL3 := hL 3
      have h_a : (L 3).card - 1 ≤ ((L 3).erase c0).card := Finset.pred_card_le_card_erase
      have h_b : ((L 3).erase c0).card - 1 ≤ (((L 3).erase c0).erase c1).card :=
        Finset.pred_card_le_card_erase
      have h_c : (((L 3).erase c0).erase c1).card - 1 ≤
          ((((L 3).erase c0).erase c1).erase c2).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨c3, hc3⟩ := h3
    simp only [Finset.mem_erase] at hc1 hc2 hc3
    let c : Fin 4 → Fin p := ![c0, c1, c2, c3]
    refine ⟨c, ?_, ?_⟩
    · intro v
      fin_cases v <;> simp [c, hc0, hc1.2, hc2.2.2, hc3.2.2.2]
    · intro u v huv
      fin_cases u <;> fin_cases v <;>
        simp [c] at huv <;>
        first | rfl | exact absurd huv hc1.1.symm | exact absurd huv hc2.2.1.symm |
          exact absurd huv hc2.1.symm | exact absurd huv hc3.2.2.1.symm |
          exact absurd huv hc3.2.1.symm | exact absurd huv hc3.1.symm |
          exact absurd huv.symm hc1.1.symm | exact absurd huv.symm hc2.2.1.symm |
          exact absurd huv.symm hc2.1.symm | exact absurd huv.symm hc3.2.2.1.symm |
          exact absurd huv.symm hc3.2.1.symm | exact absurd huv.symm hc3.1.symm
  · rintro ⟨c, hc⟩
    have hle := Fintype.card_le_of_injective c hc
    simp at hle
