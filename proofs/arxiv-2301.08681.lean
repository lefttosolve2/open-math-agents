import OMAStatements.S_arxiv_2301_08681

namespace D8Brick
open CategoryTheory CategoryTheory.Limits

lemma whole : ∀ {R : Type*} [Ring R] (S : ShortComplex (ModuleCat R)),
    S.ShortExact → OMA.S_arxiv_2301_08681.IsBrick S.X₁ → OMA.S_arxiv_2301_08681.IsBrick S.X₃ →
    (∀ f : S.X₁ ⟶ S.X₃,f=0) → (∀ f : S.X₃ ⟶ S.X₁,f=0) →
    (¬ ∃ s : S.X₃ ⟶ S.X₂,s ≫ S.g=𝟙 S.X₃) → OMA.S_arxiv_2301_08681.IsBrick S.X₂ := by
  intro R _ S hS h1 h3 h13 h31 hn
  classical
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  have nret : ¬ ∃ r : S.X₂ ⟶ S.X₁,S.f ≫ r=𝟙 S.X₁ := by
    rintro ⟨r,hr⟩
    let sp := ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g
    exact hn ⟨sp.s,sp.s_g⟩
  refine ⟨?_,?_⟩
  · intro hz
    have hf : S.f=0 := hz.eq_of_tgt S.f 0
    have hid : 𝟙 S.X₁=0 := by
      apply (cancel_mono S.f).1
      simp [hf]
    exact h1.1 ((IsZero.iff_id_eq_zero S.X₁).2 hid)
  · intro u
    obtain ⟨a,ha⟩ := hS.exact.lift' (S.f ≫ u) (h13 _)
    obtain ⟨b,hb⟩ := hS.exact.desc' (u ≫ S.g) (h13 _)
    rcases h1.2 a with haz | hai
    · have hfu : S.f ≫ u=0 := by rw [← ha,haz,zero_comp]
      rcases h3.2 b with hbz | hbi
      · have hug : u ≫ S.g=0 := by rw [← hb,hbz,comp_zero]
        obtain ⟨t,ht⟩ := hS.exact.lift' u hug
        have hft : S.f ≫ t=0 := by
          apply (cancel_mono S.f).1
          rw [Category.assoc,ht,hfu,zero_comp]
        obtain ⟨w,hw⟩ := hS.exact.desc' t hft
        left
        calc
          u=t ≫ S.f := ht.symm
          _=(S.g ≫ w) ≫ S.f := by rw [hw]
          _=0 := by rw [h31 w]; simp
      · letI : IsIso b := hbi
        obtain ⟨v,hv⟩ := hS.exact.desc' u hfu
        have hvg : v ≫ S.g=b := by
          apply (cancel_epi S.g).1
          rw [← Category.assoc,hv]
          exact hb.symm
        exact (hn ⟨inv b ≫ v,by rw [Category.assoc,hvg]; simp⟩).elim
    · letI : IsIso a := hai
      rcases h3.2 b with hbz | hbi
      · have hug : u ≫ S.g=0 := by rw [← hb,hbz,comp_zero]
        obtain ⟨t,ht⟩ := hS.exact.lift' u hug
        have hft : S.f ≫ t=a := by
          apply (cancel_mono S.f).1
          rw [Category.assoc,ht]
          exact ha.symm
        exact (nret ⟨t ≫ inv a,by rw [← Category.assoc,hft]; simp⟩).elim
      · right
        exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃'
          (ShortComplex.homMk a u b ha hb.symm) hS hS hai hbi

end D8Brick

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main := D8Brick.whole
