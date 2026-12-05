import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2

open MeasureTheory
open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

theorem OMA.solution :
    OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2.H3 := by
  classical
  intro d n hn x hx
  have hproper : ∀ s : Finset (Fin n), s.card = d →
      affineSpan ℝ ((s.image x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ≠ ⊤ := by
    intro s hs htop
    rcases s.eq_empty_or_nonempty with h | h
    · subst h
      rw [Finset.image_empty, Finset.coe_empty, AffineSubspace.span_empty] at htop
      exact bot_ne_top htop
    · obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 :=
        ⟨s.card - 1, by have := h.card_pos; omega⟩
      have h1 := finrank_vectorSpan_image_finset_le ℝ x s hm
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top, finrank_top,
        Module.finrank_fin_fun] at h1
      omega
  have hnull : volume (⋃ s ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      (affineSpan ℝ ((s.image x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) : Set (Fin d → ℝ))) = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_
    intro s hs
    exact Measure.addHaar_affineSubspace volume _ (hproper s (Finset.mem_powersetCard.mp hs).2)
  obtain ⟨p, hp⟩ : ∃ p : Fin d → ℝ, ∀ s : Finset (Fin n), s.card = d →
      p ∉ affineSpan ℝ ((s.image x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    by_contra hc
    have hu : (⋃ s ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        (affineSpan ℝ ((s.image x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) : Set (Fin d → ℝ)))
        = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro p
      by_contra h
      apply hc
      refine ⟨p, fun s hs hm => h ?_⟩
      exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩) hm
    rw [hu] at hnull
    exact (isOpen_univ.measure_ne_zero volume Set.univ_nonempty) hnull
  set x' : Fin (n + 1) → (Fin d → ℝ) := Fin.snoc x p with hx'
  have hcs : ∀ i : Fin n, x' i.castSucc = x i := fun i => by simp [hx']
  have hlast : x' (Fin.last n) = p := by simp [hx']
  refine ⟨x', ?_, hcs⟩
  intro s hs
  set t : Finset (Fin n) := Finset.univ.filter (fun i => i.castSucc ∈ s) with ht
  have hmemt : ∀ i, i ∈ t ↔ i.castSucc ∈ s := fun i => by simp [ht]
  have hsub : ∀ u : Finset (Fin n), u.card ≤ d + 1 → AffineIndependent ℝ (fun i : u => x i) := by
    intro u hu
    obtain ⟨v, huv, hv⟩ := Finset.exists_superset_card_eq hu (by simpa using hn)
    let e : u ↪ v := ⟨fun i => ⟨i.1, huv i.2⟩, fun a b h => by
      apply Subtype.ext
      exact congrArg (fun z : v => z.1) h⟩
    exact (hx v hv).comp_embedding e
  have hpre : ∀ j : Fin (n + 1), j ∈ s → j ≠ Fin.last n → ∃ i ∈ t, i.castSucc = j := by
    intro j hj hne
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact ⟨i, (hmemt i).mpr hj, rfl⟩
  have htcard : t.card ≤ s.card := by
    refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
    · intro i hi
      exact (hmemt i).mp hi
    · exact (Fin.castSucc_injective n).injOn
  by_cases hl : Fin.last n ∈ s
  · let i0 : s := ⟨Fin.last n, hl⟩
    have htd : t.card = d := by
      have himg : t.image Fin.castSucc = s.erase (Fin.last n) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨Fin.castSucc_ne_last i, (hmemt i).mp hi⟩
        · rintro ⟨h1, h2⟩
          exact hpre j h2 h1
      have := congrArg Finset.card himg
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n),
        Finset.card_erase_of_mem hl, hs] at this
      simpa using this
    have hne : ∀ j : {y : s // y ≠ i0}, j.1.1 ≠ Fin.last n := by
      intro j h
      exact j.2 (Subtype.ext h)
    choose g hg hgj using fun j : {y : s // y ≠ i0} => hpre j.1.1 j.1.2 (hne j)
    refine AffineIndependent.affineIndependent_of_notMem_span (i := i0) ?_ ?_
    · let e : {y : s // y ≠ i0} ↪ t := ⟨fun j => ⟨g j, hg j⟩, fun a b h => by
        have h' : g a = g b := congrArg (fun z : t => z.1) h
        apply Subtype.ext
        apply Subtype.ext
        rw [← hgj a, ← hgj b, h']⟩
      have := (hsub t (by omega)).comp_embedding e
      have heq : (fun y : {y : s // y ≠ i0} => x' y.1.1) = (fun i : t => x i) ∘ e := by
        funext j
        show x' j.1.1 = x (g j)
        rw [← hgj j, hcs]
      rw [heq]
      exact this
    · intro hm
      apply hp t htd
      have hss : (fun y : s => x' y.1) '' {y : s | y ≠ i0} ⊆
          ((t.image x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨i, hi, he⟩ := hpre y.1 y.2 (hne ⟨y, hy⟩)
        rw [Finset.coe_image]
        refine ⟨i, hi, ?_⟩
        show x i = x' y.1
        rw [← he, hcs]
      have h2 := affineSpan_mono ℝ hss hm
      have h3 : x' i0.1 = p := hlast
      rwa [h3] at h2
  · have hne : ∀ j : s, j.1 ≠ Fin.last n := fun j h => hl (h ▸ j.2)
    choose g hg hgj using fun j : s => hpre j.1 j.2 (hne j)
    let e : s ↪ t := ⟨fun j => ⟨g j, hg j⟩, fun a b h => by
      have h' : g a = g b := congrArg (fun z : t => z.1) h
      apply Subtype.ext
      rw [← hgj a, ← hgj b, h']⟩
    have := (hsub t (by omega)).comp_embedding e
    have heq : (fun i : s => x' i) = (fun i : t => x i) ∘ e := by
      funext j
      show x' j.1 = x (g j)
      rw [← hgj j, hcs]
    rw [heq]
    exact this
