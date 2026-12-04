import OMAStatements.S_arxiv_2301_08681

namespace OMA.X_arxiv_2301_08681

open CategoryTheory CategoryTheory.Limits OMA.S_arxiv_2301_08681

theorem result : type_of% @OMA.S_arxiv_2301_08681.main := by
  intro Λ _ S hS hL hN hLN hNL hn
  have hm := hS.mono_f
  have he := hS.epi_g
  constructor
  · intro hz
    exact hL.1 (IsZero.of_mono_eq_zero S.f (hz.eq_of_tgt _ _))
  intro u
  have hq : S.f ≫ u ≫ S.g = 0 := hLN _
  obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (S.f ≫ u) (by simpa [Category.assoc] using hq)
  obtain ⟨b, hb⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel (u ≫ S.g) hq
  change a ≫ S.f = S.f ≫ u at ha
  change S.g ≫ b = u ≫ S.g at hb
  rcases hL.2 a with ha₀ | hai
  · have hz : S.f ≫ u = 0 := by simp [← ha, ha₀]
    obtain ⟨s, hs⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel u hz
    change S.g ≫ s = u at hs
    have hsg : s ≫ S.g = b := by
      apply (cancel_epi S.g).mp
      rw [← Category.assoc, hs, hb]
    rcases hN.2 b with hb₀ | hbi
    · obtain ⟨t, ht⟩ := KernelFork.IsLimit.lift' hS.fIsKernel s (hsg.trans hb₀)
      change t ≫ S.f = s at ht
      have hs₀ : s = 0 := by simp [← ht, hNL t]
      exact Or.inl (by simp [← hs, hs₀])
    · exact False.elim (hn ⟨inv b ≫ s, by simp [Category.assoc, hsg]⟩)
  · rcases hN.2 b with hb₀ | hbi
    · have hz : u ≫ S.g = 0 := by simp [← hb, hb₀]
      obtain ⟨r, hr⟩ := KernelFork.IsLimit.lift' hS.fIsKernel u hz
      change r ≫ S.f = u at hr
      have hfr : S.f ≫ r = a := by
        apply (cancel_mono S.f).mp
        rw [Category.assoc, hr, ha]
      have hret : S.f ≫ (r ≫ inv a) = 𝟙 S.X₁ := by
        rw [← Category.assoc, hfr, IsIso.hom_inv_id]
      let split := ShortComplex.Splitting.ofExactOfRetraction S hS.exact (r ≫ inv a) hret he
      exact False.elim (hn ⟨split.s, split.s_g⟩)
    · let ψ : S ⟶ S := ⟨a,u,b,ha,hb.symm⟩
      exact Or.inr (ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' ψ hS hS hai hbi)

end OMA.X_arxiv_2301_08681

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main := OMA.X_arxiv_2301_08681.result
