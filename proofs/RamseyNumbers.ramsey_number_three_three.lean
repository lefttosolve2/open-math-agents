import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Six vertices force a triangle in one color, and a five-cycle witnesses sharpness. -/

open RamseyNumbers SimpleGraph

theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_three_three := by
  rw [classicalRamsey_eq_sInf]
  apply (Nat.sInf_upward_closed_eq_succ_iff _ 5).2
  · constructor
    · classical
      rintro G ⟨h, hc⟩
      -- In either color the neighbors of 0 form a clique in the other color.
      have bound (H : SimpleGraph (Fin 6)) (h : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 3) :
          ¬ 3 ≤ H.degree 0 := fun hd => hc.mono hd (H.neighborFinset 0)
            ⟨by simpa [coe_neighborFinset] using H.isIndepSet_neighborSet_of_triangleFree h 0, rfl⟩
      have := bound G h hc
      have hd := bound Gᶜ hc (by simpa)
      rw [degree_compl, Fintype.card_fin] at hd
      omega
    · exact fun h => h (cycleGraph 5) (by unfold CliqueFree; decide)
  · exact fun _ _ hle =>
      monotone_nat_of_le_succ (f := (IsGraphRamsey · 3 3)) (IsGraphRamsey.succ · 3 3) hle
