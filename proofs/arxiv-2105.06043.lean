import OMAStatements.S_arxiv_2105_06043

open Finset

private lemma sum_prod_filter_eq_one {S Λ : Type*} [Fintype S] [DecidableEq S]
    [Fintype Λ] [DecidableEq Λ] (ν : S → ℝ) (hν : ∑ s, ν s = 1)
    (A : Finset Λ) (g : Λ → S) :
    (∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ A, ξ x = g x), ∏ x ∈ Aᶜ, ν (ξ x)) = 1 := by
  have hprod : (∑ φ : {x : Λ // x ∈ Aᶜ} → S, ∏ x : {x : Λ // x ∈ Aᶜ}, ν (φ x)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {x : Λ // x ∈ Aᶜ}) (s : S) => ν s)]
    simp [hν]
  rw [← hprod]
  refine Finset.sum_bij (fun ξ _ x => ξ x.1) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro ξ₁ hξ₁ ξ₂ hξ₂ h
    rw [Finset.mem_filter] at hξ₁ hξ₂
    ext x
    by_cases hx : x ∈ A
    · exact (hξ₁.2 x hx).trans (hξ₂.2 x hx).symm
    · exact congr_fun h ⟨x, Finset.mem_compl.mpr hx⟩
  · intro φ _
    refine ⟨fun x => if hx : x ∈ A then g x else φ ⟨x, Finset.mem_compl.mpr hx⟩, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
      simp [hx]
    · ext ⟨x, hx⟩
      have hnx : x ∉ A := Finset.mem_compl.mp hx
      simp [hnx]
  · intro ξ _
    rw [← Finset.prod_attach Aᶜ (fun x => ν (ξ x))]
    rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06043.main := by
  intro S Λ _ _ _ _ ν _ hνsum Λ' Λ'' f
  ext η
  have hmove : ∀ (P : Prop) [Decidable P] (g : (Λ → S) → ℝ),
      (if P then ∑ i, g i else 0) = ∑ i, if P then g i else 0 := by
    intro P _ g
    split_ifs <;> simp
  simp only [OMA.S_arxiv_2105_06043.condExp, Finset.sum_filter, Finset.sum_mul,
    ite_mul, zero_mul, hmove]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  by_cases hζ : ∀ x ∈ Λ' ∩ Λ'', ζ x = η x
  · rw [if_pos hζ]
    have hcond : ∀ ξ : Λ → S,
        ((∀ x ∈ Λ', ξ x = η x) ∧ (∀ x ∈ Λ'', ζ x = ξ x)) ↔
        (∀ x ∈ Λ' ∪ Λ'', ξ x = if x ∈ Λ' then η x else ζ x) := by
      intro ξ
      constructor
      · rintro ⟨h1, h2⟩ x hx
        rw [Finset.mem_union] at hx
        rcases hx with hx' | hx''
        · simp [hx', h1 x hx']
        · by_cases hx' : x ∈ Λ'
          · simp [hx', h1 x hx']
          · simp [hx', (h2 x hx'').symm]
      · intro h
        refine ⟨fun x hx' => ?_, fun x hx'' => ?_⟩
        · have := h x (Finset.mem_union_left Λ'' hx')
          simpa [hx'] using this
        · have := h x (Finset.mem_union_right Λ' hx'')
          by_cases hx' : x ∈ Λ'
          · simp only [hx', ↓reduceIte] at this
            rw [this, hζ x (Finset.mem_inter.mpr ⟨hx', hx''⟩)]
          · simp only [hx', ↓reduceIte] at this
            exact this.symm
    have hsplit1 : Λ'ᶜ = (Λ'' \ Λ') ∪ (Λ' ∪ Λ'')ᶜ := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hdisj1 : Disjoint (Λ'' \ Λ') (Λ' ∪ Λ'')ᶜ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union] at hx1 hx2
      exact hx2 (Or.inr hx1.1)
    have hsplit2 : (Λ' ∩ Λ'')ᶜ = Λ''ᶜ ∪ (Λ'' \ Λ') := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hdisj2 : Disjoint Λ''ᶜ (Λ'' \ Λ') := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_compl, Finset.mem_sdiff] at hx1 hx2
      exact hx1 hx2.1
    have hinner : (∑ ξ : Λ → S,
        (if ∀ x ∈ Λ', ξ x = η x then
          if ∀ x ∈ Λ'', ζ x = ξ x then f ζ * (∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)
          else 0
        else 0)) =
        ∑ ξ : Λ → S,
          if ∀ x ∈ Λ' ∪ Λ'', ξ x = if x ∈ Λ' then η x else ζ x then
            (f ζ * ∏ x ∈ (Λ' ∩ Λ'')ᶜ, ν (ζ x)) * ∏ x ∈ (Λ' ∪ Λ'')ᶜ, ν (ξ x)
          else 0 := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hif : (if ∀ x ∈ Λ', ξ x = η x then
            if ∀ x ∈ Λ'', ζ x = ξ x then f ζ * (∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)
            else 0
          else 0) =
          if (∀ x ∈ Λ', ξ x = η x) ∧ (∀ x ∈ Λ'', ζ x = ξ x) then
            f ζ * (∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)
          else 0 := by
        split_ifs <;> tauto
      rw [hif]
      split_ifs with h1 h2
      · rw [hsplit1, Finset.prod_union hdisj1]
        have hprod_eq : (∏ x ∈ Λ'' \ Λ', ν (ξ x)) = ∏ x ∈ Λ'' \ Λ', ν (ζ x) := by
          refine Finset.prod_congr rfl fun x hx => ?_
          rw [Finset.mem_sdiff] at hx
          have := h2 x (Finset.mem_union_right Λ' hx.1)
          simp only [hx.2, ↓reduceIte] at this
          rw [this]
        rw [hprod_eq, hsplit2, Finset.prod_union hdisj2]
        ring
      · exact absurd ((hcond ξ).mp h1) (by assumption)
      · exact absurd ((hcond ξ).mpr (by assumption)) (by assumption)
      · rfl
    rw [hinner]
    have hfactor : (∑ ξ : Λ → S,
        if ∀ x ∈ Λ' ∪ Λ'', ξ x = if x ∈ Λ' then η x else ζ x then
          (f ζ * ∏ x ∈ (Λ' ∩ Λ'')ᶜ, ν (ζ x)) * ∏ x ∈ (Λ' ∪ Λ'')ᶜ, ν (ξ x)
        else 0) =
        (f ζ * ∏ x ∈ (Λ' ∩ Λ'')ᶜ, ν (ζ x)) *
          ∑ ξ ∈ univ.filter (fun ξ : Λ → S =>
            ∀ x ∈ Λ' ∪ Λ'', ξ x = if x ∈ Λ' then η x else ζ x),
            ∏ x ∈ (Λ' ∪ Λ'')ᶜ, ν (ξ x) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      split_ifs <;> ring
    rw [hfactor, sum_prod_filter_eq_one ν hνsum (Λ' ∪ Λ'') _, mul_one]
  · rw [if_neg hζ]
    refine Finset.sum_eq_zero fun ξ _ => ?_
    split_ifs with h1 h2
    · exfalso
      apply hζ
      intro x hx
      rw [Finset.mem_inter] at hx
      exact (h2 x hx.2).trans (h1 x hx.1)
    · rfl
    · rfl
