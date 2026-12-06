import OMAStatements.S_arxiv_2105_06043

open OMA.S_arxiv_2105_06043 Finset

private lemma prod_sum_eq_one {S Λ : Type*} [Fintype S] [Fintype Λ] [DecidableEq Λ]
    (ν : S → ℝ) (hsum : ∑ s, ν s = 1) (U : Finset Λ) :
    (∑ g : ↥U → S, ∏ x : ↥U, ν (g x)) = 1 := by
  rw [← Fintype.prod_sum (fun (x : ↥U) (s : S) => ν s)]
  simp [hsum]

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06043.main := by
  intro S Λ _ _ _ _ ν _ hsum Λ' Λ'' f
  ext η
  simp only [condExp]
  simp_rw [Finset.sum_mul]
  have hlhs_eq :
      (∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ Λ', ξ x = η x),
        ∑ ζ ∈ univ.filter (fun ζ : Λ → S => ∀ x ∈ Λ'', ζ x = ξ x),
          (f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)) =
      ∑ ζ : Λ → S,
        ∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ Λ', ξ x = η x),
          if ζ ∈ univ.filter (fun ζ' : Λ → S => ∀ x ∈ Λ'', ζ' x = ξ x) then
            (f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)
          else 0 := by
    have hstep : ∀ ξ : Λ → S,
        (∑ ζ ∈ univ.filter (fun ζ : Λ → S => ∀ x ∈ Λ'', ζ x = ξ x),
          (f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)) =
        ∑ ζ : Λ → S,
          if ζ ∈ univ.filter (fun ζ' : Λ → S => ∀ x ∈ Λ'', ζ' x = ξ x) then
            (f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)
          else 0 := by
      intro ξ
      rw [Finset.sum_filter]
      simp only [mem_filter, mem_univ, true_and]
    simp_rw [hstep]
    exact Finset.sum_comm
  rw [hlhs_eq]
  have hrhs_split : ∀ ζ : Λ → S,
      (∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ Λ', ξ x = η x),
        if ∀ x ∈ Λ'', ζ x = ξ x then
          (f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)
        else 0) =
      if ∀ x ∈ Λ' ∩ Λ'', ζ x = η x then
        (f ζ * ∏ x ∈ (Λ' ∩ Λ'')ᶜ, ν (ζ x))
      else 0 := by
    intro ζ
    by_cases hζ : ∀ x ∈ Λ' ∩ Λ'', ζ x = η x
    · rw [if_pos hζ]
      let U : Finset Λ := (Λ' ∪ Λ'')ᶜ
      let merge : (↥U → S) → (Λ → S) := fun g x =>
        if hx : x ∈ U then g ⟨x, hx⟩
        else if x ∈ Λ' then η x else ζ x
      have hmerge_inj : Function.Injective merge := by
        intro g₁ g₂ heq
        ext ⟨x, hx⟩
        have hx' := congrFun heq x
        dsimp [merge] at hx'
        simpa [hx] using hx'
      have hfilt_eq :
          (univ.filter (fun ξ : Λ → S =>
            (∀ x ∈ Λ', ξ x = η x) ∧ (∀ x ∈ Λ'', ζ x = ξ x))) =
          (univ.image merge) := by
        ext ξ
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨hξ1, hξ2⟩
          refine ⟨fun x => ξ x.1, funext fun x => ?_⟩
          dsimp [merge, U]
          split_ifs with hxU hx1
          · rfl
          · exact (hξ1 x hx1).symm
          · have hx2 : x ∈ Λ'' := by
              simp only [mem_compl, mem_union, not_or] at hxU
              tauto
            exact hξ2 x hx2
        · rintro ⟨g, rfl⟩
          refine ⟨fun x hx1 => ?_, fun x hx2 => ?_⟩
          · have hnot : x ∉ U := by simp [U, hx1]
            simp [merge, hnot, hx1]
          · have hnot : x ∉ U := by simp [U, hx2]
            by_cases hx1 : x ∈ Λ'
            · simp only [merge, hnot, ↓reduceDIte, hx1, ↓reduceIte]
              exact hζ x (mem_inter.mpr ⟨hx1, hx2⟩)
            · simp [merge, hnot, hx1]
      have hsum_ite :
          (∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ Λ', ξ x = η x),
            if ∀ x ∈ Λ'', ζ x = ξ x then
              (f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)
            else 0) =
          ∑ ξ ∈ univ.filter (fun ξ : Λ → S =>
            (∀ x ∈ Λ', ξ x = η x) ∧ (∀ x ∈ Λ'', ζ x = ξ x)),
            (f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ξ
        simp only [mem_filter, mem_univ, true_and]
      rw [hsum_ite, hfilt_eq, Finset.sum_image (fun g₁ _ g₂ _ h => hmerge_inj h)]
      have hsplit_compl : Λ'ᶜ = (Λ'' \ Λ') ∪ U := by
        ext x
        simp only [mem_compl, mem_union, mem_sdiff, U]
        tauto
      have hdisj_compl : Disjoint (Λ'' \ Λ') U := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_sdiff, mem_compl, mem_union, U] at hx1 hx2
        exact hx2 (Or.inr hx1.1)
      have hprod_split : ∀ g : ↥U → S,
          ∏ x ∈ Λ'ᶜ, ν (merge g x) =
            (∏ x ∈ Λ'' \ Λ', ν (ζ x)) * ∏ x : ↥U, ν (g x) := by
        intro g
        rw [hsplit_compl, Finset.prod_union hdisj_compl]
        congr 1
        · refine Finset.prod_congr rfl fun x hx => ?_
          have hnotU : x ∉ U := by
            simp only [mem_sdiff] at hx
            simp [U, hx.1]
          have hnot1 : x ∉ Λ' := (mem_sdiff.mp hx).2
          simp [merge, hnotU, hnot1]
        · rw [← Finset.prod_coe_sort U fun x => ν (merge g x)]
          refine Finset.prod_congr rfl fun ⟨x, hx⟩ _ => ?_
          simp [merge, hx]
      simp_rw [hprod_split]
      have hsum_pull :
          (∑ g : ↥U → S,
            (f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) *
              ((∏ x ∈ Λ'' \ Λ', ν (ζ x)) * ∏ x : ↥U, ν (g x))) =
          ((f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'' \ Λ', ν (ζ x)) *
            ∑ g : ↥U → S, ∏ x : ↥U, ν (g x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        ring
      rw [hsum_pull, prod_sum_eq_one ν hsum U, mul_one, mul_assoc]
      congr 1
      have hdisj_zeta : Disjoint Λ''ᶜ (Λ'' \ Λ') := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_compl, mem_sdiff] at hx1 hx2
        exact hx1 hx2.1
      have hunion_zeta : Λ''ᶜ ∪ (Λ'' \ Λ') = (Λ' ∩ Λ'')ᶜ := by
        ext x
        simp only [mem_union, mem_compl, mem_sdiff, mem_inter]
        tauto
      rw [← Finset.prod_union hdisj_zeta, hunion_zeta]
    · rw [if_neg hζ]
      refine Finset.sum_eq_zero fun ξ hξ => ?_
      rw [if_neg]
      intro hξ2
      apply hζ
      intro x hx
      rw [mem_inter] at hx
      rw [hξ2 x hx.2, (mem_filter.mp hξ).2 x hx.1]
  have hinner : ∀ ζ ∈ (univ : Finset (Λ → S)),
      (∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ Λ', ξ x = η x),
        if ζ ∈ univ.filter (fun ζ' : Λ → S => ∀ x ∈ Λ'', ζ' x = ξ x) then
          (f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)
        else 0) =
      if ∀ x ∈ Λ' ∩ Λ'', ζ x = η x then
        (f ζ * ∏ x ∈ (Λ' ∩ Λ'')ᶜ, ν (ζ x))
      else 0 := by
    intro ζ _
    simpa [mem_filter] using hrhs_split ζ
  calc
    (∑ ζ : Λ → S,
        ∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ Λ', ξ x = η x),
          if ζ ∈ univ.filter (fun ζ' : Λ → S => ∀ x ∈ Λ'', ζ' x = ξ x) then
            (f ζ * ∏ x ∈ Λ''ᶜ, ν (ζ x)) * ∏ x ∈ Λ'ᶜ, ν (ξ x)
          else 0) =
      ∑ ζ : Λ → S,
        if ∀ x ∈ Λ' ∩ Λ'', ζ x = η x then
          (f ζ * ∏ x ∈ (Λ' ∩ Λ'')ᶜ, ν (ζ x))
        else 0 := by
      refine Finset.sum_congr rfl fun ζ _ => hinner ζ (mem_univ ζ)
    _ = ∑ ζ ∈ univ.filter (fun ζ : Λ → S => ∀ x ∈ Λ' ∩ Λ'', ζ x = η x),
          f ζ * ∏ x ∈ (Λ' ∩ Λ'')ᶜ, ν (ζ x) := by
      rw [← Finset.sum_filter]
