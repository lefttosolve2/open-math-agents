import OMAReductions.R_Erdos1174_erdos_1174_parts_ii_R1
import Mathlib

-- Step Erdos1174.erdos_1174.parts.ii.R1.H1: hypothesis H1 of reduction Erdos1174.erdos_1174.parts.ii.R1
-- Credit: @shenxicao
-- Take G = SimpleGraph.fromRel E (E is irreflexive and symmetric, so G.Adj x y is E x y). Cliques of G
-- are E-cliques, hence countable, so their cardinality is at most aleph0. For an edge colouring c, apply
-- the hypothesis to the symmetric colouring (x, y) => c s(x, y); the range of the injective sequence is
-- an infinite clique on which c is constant.

open Cardinal
open scoped Cardinal

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_ii_R1.H1 := by
  rintro ⟨V, E, hirr, hsymm, hcount, hram⟩
  refine ⟨V, SimpleGraph.fromRel E, fun S hS => ?_, fun c => ?_⟩
  · have : S.Countable := hcount S (fun x hx y hy hxy => by
      rcases (hS hx hy hxy).2 with h | h
      · exact h
      · exact hsymm y x h)
    exact Cardinal.mk_le_aleph0_iff.mpr this.to_subtype
  · obtain ⟨f, hinj, hadj, k, hk⟩ := hram (fun x y => c s(x, y)) (fun x y => by rw [Sym2.eq_swap])
    refine ⟨Set.range f, ?_, Set.infinite_range_of_injective hinj, k, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact ⟨hne, Or.inl (hadj i j (fun h => hne (by rw [h])))⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hk i j (fun h => hne (by rw [h]))
