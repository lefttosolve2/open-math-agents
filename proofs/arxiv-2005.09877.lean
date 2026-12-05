import OMAStatements.S_arxiv_2005_09877

namespace OMA.P_arxiv_2005_09877

open OMA.S_arxiv_2005_09877

theorem solution : type_of% @OMA.S_arxiv_2005_09877.main := by
  intro l₁ l₂ m₁ m₂ n₁ n₂ n₃ _ _ _ _ _ _ _ hsum
  let lo : ℤ := max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
    (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂)))))
  let hi : ℤ := min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃))
  have himg : hiveInterior l₁ l₂ m₁ m₂ n₁ n₂ =
      (fun y : ℤ => y + (l₁ + l₂)) '' (Finset.Icc lo hi : Set ℤ) := by
    ext x
    simp only [hiveInterior, Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_Icc,
      lo, hi, max_le_iff, le_min_iff]
    constructor
    · intro hx
      refine ⟨x - (l₁ + l₂), ?_, by ring⟩
      omega
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [lrCoefficient, himg, Set.ncard_image_of_injective _ (add_left_injective _),
    Set.ncard_coe_finset]

end OMA.P_arxiv_2005_09877

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09877.main :=
  OMA.P_arxiv_2005_09877.solution
