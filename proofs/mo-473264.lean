import OMAStatements.S_mo_473264
import Mathlib

-- Problem: a step in the proof of Sagan's Proposition 2.6.3 (MathOverflow 473264)
-- Upstream: formal-conjectures statements/mo-473264.lean (declaration OMA.S_mo_473264.main)
-- σ ∈ C_t keeps every entry in its column, so in σ t the entries of A lie in column j and those
-- of B in column j + 1. Their rows are then rows of cells of column j (the diagram is closed to
-- the left), a set of at most |column j| < |A ∪ B| values; pigeonhole gives a ≠ b in one row.

open OMA.S_mo_473264 in
theorem OMA.solution : type_of% @OMA.S_mo_473264.main := by
  intro μ n t j A B hA hB hcard σ hσ
  have key : ∀ k, ∀ x ∈ column t k, σ.symm x ∈ column t k := by
    intro k x hx
    have : x ∈ (column t k).image σ := by rw [hσ k]; exact hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 this
    simpa using hy
  have hrow : ∀ x, rowOf (actOn σ t) x = rowOf t (σ.symm x) := fun x => rfl
  refine Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (column t j).image (rowOf t)) (lt_of_le_of_lt Finset.card_image_le hcard) ?_
  intro x hx
  rw [hrow]
  rcases Finset.mem_union.1 hx with hx | hx
  · exact Finset.mem_image_of_mem _ (key j x (hA hx))
  · have hy := key (j + 1) x (hB hx)
    generalize σ.symm x = y at hy ⊢
    have hy' : (t.symm y).1.2 = j + 1 := (Finset.mem_filter.1 hy).2
    have hc : ((t.symm y).1.1, (t.symm y).1.2) ∈ μ := (t.symm y).2
    have hmem : ((t.symm y).1.1, j) ∈ μ := μ.up_left_mem le_rfl (by omega) hc
    refine Finset.mem_image.2 ⟨t ⟨_, hmem⟩, ?_, ?_⟩
    · show t ⟨_, hmem⟩ ∈ column t j
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [colOf, cellOf]⟩
    · simp [rowOf, cellOf]
