import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

open RamseyNumbers SimpleGraph

theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_three_three := by
  rw [classicalRamsey_eq_sInf]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · classical
    rintro G ⟨hG, hC⟩
    have low (H : SimpleGraph (Fin 6)) (h : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 3) :
        H.degree 0 < 3 := by
      by_contra! hd
      exact hc.mono hd (H.neighborFinset 0)
        ⟨by rw [H.coe_neighborFinset, H.isClique_compl]; exact H.isIndepSet_neighborSet_of_triangleFree h 0, rfl⟩
    have := low G hG hC
    have hd := low Gᶜ hC (by simpa using hG)
    simp [G.degree_compl] at hd
    omega
  · intro n hn
    by_contra! hlt
    exact (monotone_nat_of_le_succ (f := fun m => IsGraphRamsey m 3 3) fun m => IsGraphRamsey.succ m 3 3)
      (by omega) hn (cycleGraph 5) (by unfold CliqueFree; decide)
