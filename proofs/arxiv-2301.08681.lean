import OMAStatements.S_arxiv_2301_08681

-- Gorsky and Williams, A structural view of maximal green sequences, Lemma 3.15.
-- The authors acknowledge Aran Tattar for help with the proof. Statement: @unbowedgod.
open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main := by
  intro Λ _ S h A B hAB hBA ns
  have := h.mono_f
  have := h.epi_g
  constructor
  · intro z
    exact ns ⟨0, by rw [Limits.zero_comp, ← cancel_epi S.g]; simp [z.eq_of_src S.g 0]⟩
  intro u
  obtain ⟨a, ha⟩ := h.exact.lift' (S.f ≫ u) (hAB _)
  obtain ⟨b, hb⟩ := h.exact.desc' (u ≫ S.g) (hAB _)
  rcases A.2 a with za | ia
  · have fu : S.f ≫ u = 0 := by simpa [za] using ha.symm
    obtain ⟨v, hv⟩ := h.exact.desc' u fu
    have vb : v ≫ S.g = b := by rw [← cancel_epi S.g, ← Category.assoc, hv, hb]
    rcases B.2 b with zb | ib
    · obtain ⟨w, hw⟩ := h.exact.lift' v (vb.trans zb)
      left
      simp [← hv, ← hw, hBA w]
    · exact (ns ⟨inv b ≫ v, by simp [Category.assoc, vb]⟩).elim
  · rcases B.2 b with zb | ib
    · have ug : u ≫ S.g = 0 := by simpa [zb] using hb.symm
      obtain ⟨r, hr⟩ := h.exact.lift' u ug
      have fr : S.f ≫ r = a := by rw [← cancel_mono S.f, Category.assoc, hr, ha]
      let split := ShortComplex.Splitting.ofExactOfRetraction S h.exact (r ≫ inv a)
        (by rw [← Category.assoc, fr]; simp) h.epi_g
      exact (ns ⟨split.s, split.s_g⟩).elim
    · let p : S ⟶ S := ⟨a, u, b, ha, hb.symm⟩
      exact Or.inr (ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' p h h ia ib)
