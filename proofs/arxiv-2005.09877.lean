import OMAStatements.S_arxiv_2005_09877

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09877.main := by
  open OMA.S_arxiv_2005_09877 in
  intro l₁ l₂ m₁ m₂ n₁ n₂ n₃ _ _ _ _ _ _ _ htotal
  let lo := max (m₁-l₂) (max m₂ (max (n₁-l₁) (max (m₁-n₃) (max (n₂-l₂) (m₁+m₂-n₂)))))
  let hi := min m₁ (min (n₁-l₂) (m₁+m₂-n₃))
  have he : hiveInterior l₁ l₂ m₁ m₂ n₁ n₂ =
      ((Finset.Icc lo hi).image (fun x => x + l₁ + l₂) : Set ℤ) := by
    ext x
    simp only [hiveInterior,Set.mem_ofPred,Finset.mem_coe,Finset.mem_image,
      Finset.mem_Icc,lo,hi,max_le_iff,le_min_iff]
    constructor
    · intro hx
      refine ⟨x-l₁-l₂,?_,by omega⟩
      omega
    · rintro ⟨y,hy,rfl⟩
      omega
  change (hiveInterior l₁ l₂ m₁ m₂ n₁ n₂).ncard = (Finset.Icc lo hi).card
  rw [he,Set.ncard_coe_finset,Finset.card_image_of_injective]
  intro x y h
  change x+l₁+l₂ = y+l₁+l₂ at h
  omega
