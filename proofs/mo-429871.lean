import OMAStatements.S_mo_429871

namespace D8Life
open OMA.S_mo_429871
lemma whole : ∀ C : Finset (ℤ × ℤ),C.card ≤ 2 → ∀ x : ℤ × ℤ,¬ IsAliveNext C x := by
  intro C hc x h
  have hn : liveNeighbours C x ≤ C.card := Finset.card_filter_le _ _
  have hn' (hx : x ∈ C) : liveNeighbours C x < C.card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _,?_⟩
    intro he
    have hm : x ∈ C.filter (fun y => y ≠ x ∧ |y.1-x.1| ≤ 1 ∧ |y.2-x.2| ≤ 1) := by
      rw [he]
      exact hx
    exact (Finset.mem_filter.mp hm).2.1 rfl
  rcases h with ⟨hx,he | he⟩ | ⟨hx,he⟩
  · have hh := hn' hx
    omega
  · omega
  · omega
end D8Life
theorem OMA.solution : type_of% @OMA.S_mo_429871.main := D8Life.whole
