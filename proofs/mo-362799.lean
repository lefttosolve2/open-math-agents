import OMAStatements.S_mo_362799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362799.main := by
  intro P _ _
  classical
  refine ⟨⟨fun p => Pi.single p 1, ?_⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro g _
    rw [← Finset.univ_sum_single g]
    refine AddSubmonoid.sum_mem _ fun i _ => ?_
    have : Pi.single i (g i) = g i • (Pi.single i 1 : P → ℕ) := by
      rw [← Pi.single_smul]; simp
    rw [this]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
  · intro a b
    constructor
    · intro h; exact ⟨b - a, (add_tsub_cancel_of_le h).symm⟩
    · rintro ⟨c, rfl⟩; exact le_self_add
  · refine ⟨OrderEmbedding.ofMapLEIff (fun x y => if y ≤ x then 1 else 0) ?_⟩
    intro x x'
    constructor
    · intro h
      have := h x
      simp only [le_refl, if_true] at this
      by_contra hx
      simp [hx] at this
    · intro h y
      by_cases hy : y ≤ x
      · simp [hy, hy.trans h]
      · simp [hy]
