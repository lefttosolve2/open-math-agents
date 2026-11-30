import OMAStatements.S_arxiv_1904_10202
-- Credit: @Oceanswave

/-! Palindromic factor bound and unique palindromic suffix characterization of rich words. -/

open scoped Classical
open OMA.S_arxiv_1904_10202 (palFactors HasUniquePalSuffix)

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10202.main := by
  intro A _ w
  have hmem : ∀ {u p : List A}, p ∈ palFactors u ↔ p <:+: u ∧ p.reverse = p := fun {_ _} => by
    simp only [palFactors, Finset.mem_filter, List.mem_toFinset, List.mem_sublists,
      and_iff_right_iff_imp]
    exact fun h => h.1.sublist
  have hdrop : ∀ {s t u : List A} {a : A}, s ++ t = u ++ [a] → t ≠ [] → s ++ t.dropLast = u :=
    fun {s t u a} h ht => by
      have h1 := congr_arg List.dropLast (show (s ++ t.dropLast) ++ [t.getLast ht] = u ++ [a] by
        rw [List.append_assoc, List.dropLast_append_getLast ht, h])
      rwa [List.dropLast_concat, List.dropLast_concat] at h1
  have hinf_cat : ∀ {p u : List A} {a : A}, p <:+: u ++ [a] → p <:+: u ∨ p <:+ u ++ [a] := by
    rintro p u a ⟨s, t, h⟩; by_cases ht : t = []
    · subst ht; exact Or.inr ⟨s, by simpa only [List.append_nil] using h⟩
    · exact Or.inl ⟨s, t.dropLast, hdrop h ht⟩
  have hpref_cat : ∀ {v u : List A} {a : A}, v <+: u ++ [a] → v <+: u ∨ v = u ++ [a] := by
    rintro v u a ⟨t, h⟩; by_cases ht : t = []
    · subst ht; exact Or.inr (by simpa only [List.append_nil] using h)
    · exact Or.inl ⟨t.dropLast, hdrop h ht⟩
  have hstep : ∀ (u : List A) (a : A),
      (palFactors (u ++ [a])).card =
        (palFactors u).card + (palFactors (u ++ [a]) \ palFactors u).card ∧
      (palFactors (u ++ [a]) \ palFactors u).card ≤ 1 ∧
      ((palFactors (u ++ [a]) \ palFactors u).card = 1 ↔ HasUniquePalSuffix (u ++ [a])) := by
    intro u a
    let S := palFactors (u ++ [a]) \ palFactors u
    have hsub : palFactors u ⊆ palFactors (u ++ [a]) := fun p hp => by
      obtain ⟨⟨s, t, hst⟩, hrev⟩ := hmem.1 hp
      exact hmem.2 ⟨⟨s, t ++ [a], by rw [← List.append_assoc, hst]⟩, hrev⟩
    have hle1 : S.card ≤ 1 := Finset.card_le_one.2 fun p hp q hq => by
      have hord : ∀ {x y : List A}, x ∈ S → y ∈ S → x.length ≤ y.length → x = y := by
        intro x y hx hy hlen
        obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx; obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.1 hy
        obtain ⟨hx_inf, hx_rev⟩ := hmem.1 hx1; obtain ⟨hy_inf, hy_rev⟩ := hmem.1 hy1
        have hx_not : ¬ x <:+: u := fun h => hx2 (hmem.2 ⟨h, hx_rev⟩)
        obtain ⟨s1, hs1⟩ := (hinf_cat hx_inf).resolve_left hx_not
        obtain ⟨s2, hs2⟩ := (hinf_cat hy_inf).resolve_left fun h => hy2 (hmem.2 ⟨h, hy_rev⟩)
        have hlen_s : s2.length ≤ s1.length := by
          have := congr_arg List.length (hs1.trans hs2.symm)
          simp only [List.length_append] at this; omega
        have hsuf : s1.drop s2.length ++ x = y := by
          have := congr_arg (List.drop s2.length) (hs1.trans hs2.symm)
          rwa [List.drop_append_of_le_length hlen_s, List.drop_left] at this
        let r := s1.drop s2.length
        have hpref : x ++ r.reverse = y := by
          have := congr_arg List.reverse hsuf; rwa [List.reverse_append, hx_rev, hy_rev] at this
        by_cases hr : r = []
        · rw [show s1.drop s2.length = [] from hr, List.nil_append] at hsuf; exact hsuf
        · exfalso
          have hrr : r.reverse ≠ [] := fun h => hr (by
            have h' := congr_arg List.reverse h; rwa [List.reverse_reverse, List.reverse_nil] at h')
          have hcat : (s2 ++ x) ++ r.reverse = u ++ [a] := by rw [List.append_assoc, hpref, hs2]
          exact hx_not ⟨s2, r.reverse.dropLast, hdrop hcat hrr⟩
      exact (le_total p.length q.length).elim (hord hp hq) fun h => (hord hq hp h).symm
    refine ⟨by have := Finset.card_sdiff_add_card_eq_card hsub; omega, hle1,
      ⟨fun h1 => ?_, fun ⟨p, hp_suf, hp_rev, hp_not⟩ => ?_⟩⟩
    · obtain ⟨p, hp⟩ := Finset.card_pos.1 (by dsimp only [S] at h1 ⊢; omega : 0 < S.card)
      obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp; obtain ⟨hp_inf, hp_rev⟩ := hmem.1 hp1
      have hp_not : ¬ p <:+: u := fun h => hp2 (hmem.2 ⟨h, hp_rev⟩)
      exact ⟨p, (hinf_cat hp_inf).resolve_left hp_not, hp_rev, by rwa [List.dropLast_concat]⟩
    · have hpS : p ∈ S := Finset.mem_sdiff.2 ⟨hmem.2 ⟨hp_suf.isInfix, hp_rev⟩, fun h => by
        rw [List.dropLast_concat] at hp_not; exact hp_not (hmem.1 h).1⟩
      have hpos : 0 < S.card := Finset.card_pos.2 ⟨p, hpS⟩
      dsimp only [S] at hpos hle1 ⊢; omega
  refine List.reverseRecOn w ?_ ?_
  · have hnil : palFactors ([] : List A) = {[]} := by
      ext p; simp only [hmem, Finset.mem_singleton]
      exact ⟨fun ⟨⟨s, t, h⟩, _⟩ => List.eq_nil_of_length_eq_zero (by
        have := congr_arg List.length h; simp only [List.length_append, List.length_nil] at this
        omega), fun h => by subst h; exact ⟨⟨[], [], rfl⟩, rfl⟩⟩
    rw [hnil, Finset.card_singleton, List.length_nil]
    refine ⟨le_rfl, iff_of_true rfl fun v ⟨t, ht⟩ hne => (hne (List.eq_nil_of_length_eq_zero (by
      have := congr_arg List.length ht; simp only [List.length_append, List.length_nil] at this
      omega))).elim⟩
  · intro u a ⟨ih_le, ih_eq⟩
    obtain ⟨hcard, hle1, heq1⟩ := hstep u a
    simp only [List.length_append, List.length_singleton]
    refine ⟨by omega, ⟨fun h v hv hne => ?_, fun hall => ?_⟩⟩
    · rcases hpref_cat hv with hvu | rfl
      · exact ih_eq.1 (by omega) v hvu hne
      · exact heq1.1 (by omega)
    · have h1 := ih_eq.2 fun v hvu hne => hall v (hvu.trans (List.prefix_append u [a])) hne
      have h2 := heq1.2 (hall (u ++ [a]) (List.prefix_refl _) (by simp)); omega
