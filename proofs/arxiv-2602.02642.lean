import OMAStatements.S_arxiv_2602_02642

open OMA.S_arxiv_2602_02642

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_02642.main := by
  intro n M σ ⟨s, j, hs, himg, hne, hM, hinj⟩
  set f : Fin n → Fin n := fun i => if i ∈ s then j i else σ i with hf
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      by_cases ha : a ∈ s
      · by_cases hb : b ∈ s
        · simp only [hf, if_pos ha, if_pos hb] at hab
          exact hinj ha hb hab
        · simp only [hf, if_pos ha, if_neg hb] at hab
          have h1 : j a ∈ s.image j := Finset.mem_image.mpr ⟨a, ha, rfl⟩
          rw [himg] at h1
          obtain ⟨c, hc, h_eq⟩ := Finset.mem_image.mp h1
          have hcb : c = b := σ.injective (h_eq.trans hab)
          subst hcb
          exact absurd hc hb
      · by_cases hb : b ∈ s
        · simp only [hf, if_neg ha, if_pos hb] at hab
          have h1 : j b ∈ s.image j := Finset.mem_image.mpr ⟨b, hb, rfl⟩
          rw [himg] at h1
          obtain ⟨c, hc, h_eq⟩ := Finset.mem_image.mp h1
          have hca : c = a := σ.injective (hab.trans h_eq.symm).symm
          subst hca
          exact absurd hc ha
        · simp only [hf, if_neg ha, if_neg hb] at hab
          exact σ.injective hab
    · intro y
      obtain ⟨b, hb⟩ := σ.surjective y
      by_cases hbs : b ∈ s
      · have h1 : y ∈ s.image σ := by
          rw [← hb]
          exact Finset.mem_image.mpr ⟨b, hbs, rfl⟩
        rw [← himg] at h1
        obtain ⟨a, ha, h_eq⟩ := Finset.mem_image.mp h1
        refine ⟨a, ?_⟩
        simp only [hf, if_pos ha, h_eq]
      · exact ⟨b, by simp only [hf, if_neg hbs, hb]⟩
  refine ⟨Equiv.ofBijective f hf_bij, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hs
    intro hcon
    have h1 : (Equiv.ofBijective f hf_bij) i = σ i := by rw [hcon]
    simp only [Equiv.ofBijective_apply, hf, if_pos hi] at h1
    exact hne i hi h1
  · have key : ∀ i : Fin n, M (f i) i = M (σ i) i := by
      intro i
      by_cases hi : i ∈ s
      · simp only [hf, if_pos hi]
        exact hM i hi
      · simp only [hf, if_neg hi]
    unfold selectedSum
    simp only [Equiv.ofBijective_apply]
    exact Finset.sum_congr rfl (fun i _ => key i)
