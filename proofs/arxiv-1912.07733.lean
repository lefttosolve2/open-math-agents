import OMAStatements.S_arxiv_1912_07733
import Mathlib

/-!
Splice lemma: replacing a geodesic on a sub-interval by another path with the same endpoints
there gives a path, so the replaced part has no larger weight, with equality only if the paths
agree. Applying it both ways between the first and last common times of the two geodesics shows
that they coincide in between, and the intersection is the geodesic piece between them.
-/

open OMA.S_arxiv_1912_07733 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07733.main := by
  intro w a b c d p q hab hcd hp hq
  have split : ∀ f : ℤ → ℝ, ∀ x y z : ℤ, x ≤ y → y ≤ z →
      ∑ t ∈ Finset.Ico x z, f t = ∑ t ∈ Finset.Ico x y, f t + ∑ t ∈ Finset.Ico y z, f t := by
    intro f x y z hxy hyz
    rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive x y z),
      Finset.Ico_union_Ico_eq_Ico hxy hyz]
  have splice : ∀ (a b : ℤ) (p q : ℤ → ℤ) (s e : ℤ), a ≤ s → s ≤ e → e ≤ b → q s = p s →
      q e = p e → (∀ t ∈ Set.Ico s e, q (t + 1) = q t ∨ q (t + 1) = q t + 1) →
      IsGeodesic w a b (p a) (p b) p →
      (∑ t ∈ Finset.Ico s e, w (vertex q t) ≤ ∑ t ∈ Finset.Ico s e, w (vertex p t)) ∧
      (∑ t ∈ Finset.Ico s e, w (vertex q t) = ∑ t ∈ Finset.Ico s e, w (vertex p t) →
        ∀ t, s ≤ t → t ≤ e → q t = p t) := by
    intro a b p q s e has hse heb hqs hqe hqstep hgeo
    obtain ⟨⟨_, _, hpstep⟩, hopt⟩ := hgeo
    obtain ⟨p', hp'⟩ : ∃ p' : ℤ → ℤ, ∀ t, p' t = if s ≤ t ∧ t ≤ e then q t else p t :=
      ⟨_, fun _ => rfl⟩
    have hpath : IsPath a b (p a) (p b) p' := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hp']
        split_ifs with h
        · rw [show a = s by omega]
          exact hqs
        · rfl
      · rw [hp']
        split_ifs with h
        · rw [show b = e by omega]
          exact hqe
        · rfl
      · intro t ht
        have ht' := Set.mem_Ico.1 ht
        rw [hp', hp']
        split_ifs with h1 h2 h2
        · exact hqstep t (Set.mem_Ico.2 ⟨by omega, by omega⟩)
        · have hh : q (t + 1) = p (t + 1) := by
            rw [show t + 1 = s by omega]
            exact hqs
          rw [hh]
          exact hpstep t ht
        · have hh : q t = p t := by
            rw [show t = e by omega]
            exact hqe
          rw [hh]
          exact hpstep t ht
        · exact hpstep t ht
    have hv : ∀ t, p' t = p t → vertex p' t = vertex p t := by
      intro t h
      show (p' t, t - p' t) = (p t, t - p t)
      rw [h]
    have e1 : ∑ t ∈ Finset.Ico a b, w (vertex p' t) = ∑ t ∈ Finset.Ico a s, w (vertex p t) +
        (∑ t ∈ Finset.Ico s e, w (vertex q t) + ∑ t ∈ Finset.Ico e b, w (vertex p t)) := by
      rw [split _ a s b has (hse.trans heb), split _ s e b hse heb]
      refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_Ico] at ht
        rw [hv t (by rw [hp', if_neg (by omega)])]
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_Ico] at ht
        have hh : p' t = q t := by rw [hp', if_pos (by omega)]
        show w (p' t, t - p' t) = w (q t, t - q t)
        rw [hh]
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_Ico] at ht
        refine congrArg w (hv t ?_)
        rw [hp']
        split_ifs with h
        · rw [show t = e by omega]
          exact hqe
        · rfl
    have e2 : ∑ t ∈ Finset.Ico a b, w (vertex p t) = ∑ t ∈ Finset.Ico a s, w (vertex p t) +
        (∑ t ∈ Finset.Ico s e, w (vertex p t) + ∑ t ∈ Finset.Ico e b, w (vertex p t)) := by
      rw [split _ a s b has (hse.trans heb), split _ s e b hse heb]
    have hle := (hopt p' hpath).1
    unfold OMA.S_arxiv_1912_07733.score at hle
    rw [e1, e2] at hle
    refine ⟨by linarith, fun heq t hst hte => ?_⟩
    have hon := (hopt p' hpath).2 (by unfold OMA.S_arxiv_1912_07733.score; rw [e1, e2, heq])
    have h1 : p' t = p t := hon (Set.mem_Icc.2 ⟨by omega, by omega⟩)
    rw [hp', if_pos ⟨hst, hte⟩] at h1
    exact h1
  have hp0 := hp
  obtain ⟨⟨_, _, hpst⟩, _⟩ := hp0
  have hq0 := hq
  obtain ⟨⟨_, _, hqst⟩, _⟩ := hq0
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, ∀ t, t ∈ T ↔ (a ≤ t ∧ t ≤ b ∧ c ≤ t ∧ t ≤ d ∧ p t = q t) :=
    ⟨(Finset.Icc (max a c) (min b d)).filter (fun t => p t = q t), fun t => by
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro h
        omega
      · intro h
        omega⟩
  rcases T.eq_empty_or_nonempty with hE | hne
  · left
    refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
    simp only [OMA.S_arxiv_1912_07733.trace, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_Icc] at hz
    have hm := (hT (z.1 + z.2)).2
      ⟨hz.1.1.1, hz.1.1.2, hz.2.1.1, hz.2.1.2, by rw [hz.1.2, hz.2.2]⟩
    rw [hE] at hm
    simp at hm
  · have h1 := (hT _).1 (T.min'_mem hne)
    have h2 := (hT _).1 (T.max'_mem hne)
    have hb : ∀ t ∈ T, T.min' hne ≤ t ∧ t ≤ T.max' hne :=
      fun t ht => ⟨T.min'_le t ht, T.le_max' t ht⟩
    have h12 : T.min' hne ≤ T.max' hne := T.min'_le _ (T.max'_mem hne)
    generalize T.min' hne = t1 at h1 hb h12
    generalize T.max' hne = t2 at h2 hb h12
    have s1 := splice a b p q t1 t2 (by omega) h12 (by omega) h1.2.2.2.2.symm h2.2.2.2.2.symm
      (fun t ht => hqst t (by rw [Set.mem_Ico] at ht ⊢; omega)) hp
    have s2 := splice c d q p t1 t2 (by omega) h12 (by omega) h1.2.2.2.2 h2.2.2.2.2
      (fun t ht => hpst t (by rw [Set.mem_Ico] at ht ⊢; omega)) hq
    have hEq := s1.2 (le_antisymm s1.1 s2.1)
    refine Or.inr ⟨t1, t2, p, h12,
      ⟨⟨rfl, rfl, fun t ht => hpst t (by rw [Set.mem_Ico] at ht ⊢; omega)⟩, fun q' hq' => ?_⟩, ?_⟩
    · obtain ⟨hq1, hq2, hq3⟩ := hq'
      have hs := splice a b p q' t1 t2 (by omega) h12 (by omega) hq1 hq2 hq3 hp
      unfold OMA.S_arxiv_1912_07733.score
      exact ⟨hs.1, fun h t ht => hs.2 h t (Set.mem_Icc.1 ht).1 (Set.mem_Icc.1 ht).2⟩
    · ext z
      simp only [OMA.S_arxiv_1912_07733.trace, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨⟨ha, hb'⟩, hpz⟩, ⟨hc, hd⟩, hqz⟩
        have hm := hb _ ((hT _).2 ⟨ha, hb', hc, hd, by rw [hpz, hqz]⟩)
        exact ⟨⟨hm.1, hm.2⟩, hpz⟩
      · rintro ⟨⟨h3, h4⟩, hpz⟩
        have hh := hEq _ h3 h4
        exact ⟨⟨⟨by omega, by omega⟩, hpz⟩, ⟨by omega, by omega⟩, by rw [hh, hpz]⟩
