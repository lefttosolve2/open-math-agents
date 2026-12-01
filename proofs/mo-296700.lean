import OMAStatements.S_mo_296700
import Mathlib

open OMA.S_mo_296700

theorem OMA.m296700_conn (A : Type) [TopologicalSpace A] (h : FixedPointProperty A) :
    ConnectedSpace A := by
  classical
  rw [connectedSpace_iff_clopen]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, _⟩ := h id continuous_id
    exact ⟨x⟩
  · intro s hs
    by_contra hne
    push_neg at hne
    obtain ⟨u, hu⟩ : s.Nonempty := by simpa [Set.nonempty_iff_ne_empty] using hne.1
    obtain ⟨v, hv⟩ : ∃ v, v ∉ s := by
      by_contra hh
      push_neg at hh
      exact hne.2 (Set.eq_univ_of_forall hh)
    have hfr : frontier s = ∅ := hs.frontier_eq
    have hf : Continuous (fun x : A => if x ∈ s then v else u) := by
      refine Continuous.if ?_ continuous_const continuous_const
      intro a ha
      have ha' : a ∈ frontier s := ha
      rw [hfr] at ha'
      simp at ha'
    obtain ⟨x, hx⟩ := h _ hf
    by_cases hxs : x ∈ s
    · simp only [hxs, if_true] at hx
      exact hv (hx ▸ hxs)
    · simp only [hxs, if_false] at hx
      exact hxs (hx ▸ hu)

theorem OMA.m296700_two (A : Type) [TopologicalSpace A]
    (h : ∀ C : Set A, IsClosed C → C.Nonempty → FixedPointProperty C)
    (C D : Set A) (hC : IsClosed C) (hD : IsClosed D) (hCne : C.Nonempty) (hDne : D.Nonempty) :
    (C ∩ D).Nonempty := by
  by_contra hdis
  rw [Set.not_nonempty_iff_eq_empty] at hdis
  obtain ⟨c, hc⟩ := hCne
  obtain ⟨d, hd⟩ := hDne
  have hE : IsClosed (C ∪ D) := hC.union hD
  have : ConnectedSpace (C ∪ D : Set A) :=
    OMA.m296700_conn _ (h _ hE ⟨c, Or.inl hc⟩)
  let C' : Set (C ∪ D : Set A) := Subtype.val ⁻¹' C
  have hcompl : C'ᶜ = Subtype.val ⁻¹' D := by
    ext ⟨x, hx⟩
    simp only [C', Set.mem_compl_iff, Set.mem_preimage]
    constructor
    · intro hxC
      rcases hx with hx | hx
      · exact absurd hx hxC
      · exact hx
    · intro hxD hxC
      have : x ∈ C ∩ D := ⟨hxC, hxD⟩
      rw [hdis] at this
      exact this
  have hclosed : IsClosed C' := hC.preimage continuous_subtype_val
  have hopen : IsOpen C' := by
    rw [← isClosed_compl_iff, hcompl]
    exact hD.preimage continuous_subtype_val
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with h0 | h1
  · have hmem : (⟨c, Or.inl hc⟩ : (C ∪ D : Set A)) ∈ C' := hc
    rw [h0] at hmem
    exact hmem
  · have hmem : (⟨d, Or.inr hd⟩ : (C ∪ D : Set A)) ∈ C' := by rw [h1]; trivial
    have : d ∈ C ∩ D := ⟨hmem, hd⟩
    rw [hdis] at this
    exact this

theorem OMA.solution : type_of% @OMA.S_mo_296700.main := by
  refine ⟨fun A _ h => OMA.m296700_conn A h, fun A _ h => OMA.m296700_two A h, ?_⟩
  intro A _ _ _ h
  let t : {C : Set A // IsClosed C ∧ C.Nonempty} → Set A := fun i => i.1
  have key : ∀ u : Finset {C : Set A // IsClosed C ∧ C.Nonempty},
      IsClosed (⋂ i ∈ u, t i) ∧ (⋂ i ∈ u, t i).Nonempty := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨a.2.1.inter ih.1, OMA.m296700_two A h _ _ a.2.1 ih.1 a.2.2 ih.2⟩
  have hne := isCompact_univ.inter_iInter_nonempty t (fun i => i.2.1)
    (fun u => by rw [Set.univ_inter]; exact (key u).2)
  rw [Set.univ_inter] at hne
  exact hne
