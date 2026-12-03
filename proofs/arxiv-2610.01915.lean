import OMAStatements.S_arxiv_2610_01915
import Mathlib

/-!
In a finite partial order every element of `H` lies above a minimal element of `H`, so `H` is contained in
the union of the principal upper sets of its minimal elements. Conversely each such upper set is contained
in `H` because `H` is an upper set.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_01915.main := by
  intro V _ _ H hH
  ext x
  constructor
  · intro hx
    obtain ⟨m, hmx, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ H) x hx
    exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hmx⟩
  · intro hx
    obtain ⟨⟨m, hm⟩, hmx⟩ := Set.mem_iUnion.mp hx
    exact hH hmx hm.prop
