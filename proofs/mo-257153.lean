import OMAStatements.S_mo_257153
import Mathlib

/-!
First show that the inductive cover coincides with density: s is covered by U iff every
extension of s extends further to a word extending some element of U (one direction by
induction on the cover, the other by a single axiom built by choice). Transitivity,
localization and the saturation facts follow from the density description. For the absence of
points: given a point P, the complement of P is dense below the empty word (of the two one-letter
extensions of a word of P, at most one lies in P by directedness), so the point would meet it.
-/

open OMA.S_mo_257153 in
theorem OMA.solution : type_of% @OMA.S_mo_257153.main := by
  classical
  have h1 : ∀ s U, Cover s U ↔ DenseCover s U := by
    intro s U
    constructor
    · intro h
      induction h with
      | @mem s U hs => exact fun t hst => ⟨t, List.prefix_rfl, s, hs, hst⟩
      | @down s t U hst _ ih => exact fun t' ht' => ih t' (hst.trans ht')
      | @ax s U f _ ih =>
        intro t hst
        obtain ⟨w, hw, u, hu, huw⟩ := ih t hst (f.val t) List.prefix_rfl
        exact ⟨w, (f.property t hst).trans hw, u, hu, huw⟩
    · intro hd
      have hex : ∀ t, ∃ w, s <+: t → (t <+: w ∧ ∃ u ∈ U, u <+: w) := by
        intro t
        by_cases hst : s <+: t
        · obtain ⟨w, hw, hu⟩ := hd t hst
          exact ⟨w, fun _ => ⟨hw, hu⟩⟩
        · exact ⟨t, fun h => absurd h hst⟩
      choose g hg using hex
      let f : AxiomIndex s := Subtype.mk g (fun t hst => (hg t hst).1)
      refine Cover.ax f (fun t hst => ?_)
      obtain ⟨u, hu, huw⟩ := (hg t hst).2
      exact Cover.down huw (Cover.mem hu)
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro s U V hs hV
    rw [h1] at hs ⊢
    intro t hst
    obtain ⟨w, htw, u, hu, huw⟩ := hs t hst
    obtain ⟨w', hww', v, hv, hvw'⟩ := (h1 u V).1 (hV u hu) w huw
    exact ⟨w', htw.trans hww', v, hv, hvw'⟩
  · intro s t U hts ht
    rw [h1] at ht ⊢
    intro t' ht'
    obtain ⟨w, hw, u, hu, huw⟩ := ht t' (hts.trans ht')
    exact ⟨w, hw, w, ⟨u, hu, ht'.trans hw, huw⟩, List.prefix_rfl⟩
  · intro s hs
    obtain ⟨_, _, u, hu, _⟩ := (h1 s ∅).1 hs s List.prefix_rfl
    simp at hu
  · intro s _
    exact Set.mem_univ s
  · rintro ⟨P, hnil, hdir, hmeet⟩
    have hd : DenseCover [] {u | u ∉ P} := by
      intro t _
      by_cases ht : t ∈ P
      · have hb : ∃ b : Bool, t ++ [b] ∉ P := by
          by_contra hc
          simp only [not_exists, not_not] at hc
          obtain ⟨w, _, h1w, h2w⟩ := hdir _ _ (hc true) (hc false)
          have hlen : (t ++ [true]).length = (t ++ [false]).length := by simp
          rcases List.prefix_or_prefix_of_prefix h1w h2w with h | h
          · have := h.eq_of_length hlen
            simp at this
          · have := h.eq_of_length hlen.symm
            simp at this
        obtain ⟨b, hb⟩ := hb
        exact ⟨t ++ [b], List.prefix_append t [b], t ++ [b], hb, List.prefix_rfl⟩
      · exact ⟨t, List.prefix_rfl, t, ht, List.prefix_rfl⟩
    obtain ⟨u, huP, hu⟩ := hmeet [] _ hnil ((h1 _ _).2 hd)
    exact hu huP
