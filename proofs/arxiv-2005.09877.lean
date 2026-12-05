import OMAStatements.S_arxiv_2005_09877

open OMA.S_arxiv_2005_09877

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09877.main := by
  intro l₁ l₂ m₁ m₂ n₁ n₂ n₃ _ _ _ _ _ _ _ hsize
  unfold lrCoefficient
  let lo := max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
    (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂)))))
  let hi := min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃))
  have hImage : (fun x : ℤ => x - (l₁ + l₂)) '' hiveInterior l₁ l₂ m₁ m₂ n₁ n₂ =
      (↑(Finset.Icc lo hi) : Set ℤ) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc, lo, hi,
      max_le_iff, le_min_iff, hiveInterior, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, rfl⟩
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by omega, by omega, by omega⟩
    · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h₇, h₈, h₉⟩
      exact ⟨y + (l₁ + l₂),
        ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega⟩, by omega⟩
  have hinj : Function.Injective (fun x : ℤ => x - (l₁ + l₂)) := by
    intro x y h
    change x - (l₁ + l₂) = y - (l₁ + l₂) at h
    omega
  rw [← Set.ncard_image_of_injective _ hinj, hImage, Set.ncard_coe_finset]
