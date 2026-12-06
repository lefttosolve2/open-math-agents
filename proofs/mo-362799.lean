import OMAStatements.S_mo_362799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362799.main := by
  intro P _ _
  classical
  refine ⟨⟨fun p => (Pi.single p 1 : P → ℕ), ?_⟩, fun a b => ⟨fun h => ⟨b - a, ?_⟩, ?_⟩, ⟨?_⟩⟩
  · rw [eq_top_iff]
    intro f _
    rw [← Finset.univ_sum_single f]
    refine AddSubmonoid.sum_mem _ fun p _ => ?_
    have e : (Pi.single p (f p) : P → ℕ) = f p • (Pi.single p 1 : P → ℕ) := by
      ext q
      by_cases h : q = p <;> simp [h]
    rw [e]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self p)) _
  · funext x
    have hx : a x ≤ b x := h x
    show b x = a x + (b x - a x)
    omega
  · rintro ⟨c, rfl⟩ x
    simp
  · exact OrderEmbedding.ofMapLEIff (fun p q => if q ≤ p then (1 : ℕ) else 0) fun p p' => by
      constructor
      · intro h
        have := h p
        simp only [le_refl, if_true] at this
        by_contra hc
        simp [hc] at this
      · intro h q
        dsimp only
        split_ifs with h1 h2 <;> first | omega | exact absurd (h1.trans h) h2

