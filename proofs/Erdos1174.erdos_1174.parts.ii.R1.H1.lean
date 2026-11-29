import OMAReductions.R_Erdos1174_erdos_1174_parts_ii_R1
import Mathlib

open Cardinal in
theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_ii_R1.H1 := by
  rintro ⟨V, E, hirr, hsymm, hcount, hcol⟩
  have hadj : ∀ x y : V, (SimpleGraph.fromRel E).Adj x y ↔ x ≠ y ∧ E x y := by
    intro x y
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, h⟩
      · exact ⟨hne, hsymm _ _ h⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, Or.inl h⟩
  refine ⟨V, SimpleGraph.fromRel E, ?_, ?_⟩
  · intro S hS
    have hc : S.Countable := hcount S (fun x hx y hy hne => ((hadj x y).1 (hS hx hy hne)).2)
    exact Cardinal.le_aleph0_iff_set_countable.2 hc
  · intro c
    obtain ⟨f, hinj, hE, k, hk⟩ := hcol (fun x y => c s(x, y)) (fun x y => by
      show c s(x, y) = c s(y, x)
      rw [Sym2.eq_swap])
    refine ⟨Set.range f, ?_, Set.infinite_range_of_injective hinj, k, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact (hadj _ _).2 ⟨hne, hE i j hij⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact hk i j hij
