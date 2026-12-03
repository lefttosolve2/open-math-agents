import OMAStatements.S_arxiv_2005_09877

namespace OMA.S_arxiv_2005_09877

private lemma w_main :
    ∀ (l₁ l₂ m₁ m₂ n₁ n₂ n₃ : ℤ),
    0 ≤ l₂ → l₂ ≤ l₁ → 0 ≤ m₂ → m₂ ≤ m₁ →
    0 ≤ n₃ → n₃ ≤ n₂ → n₂ ≤ n₁ →
    n₁ + n₂ + n₃ = l₁ + l₂ + m₁ + m₂ →
    lrCoefficient l₁ l₂ m₁ m₂ n₁ n₂ =
      (Finset.Icc
        (max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
          (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂))))))
        (min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃)))).card := by
  intro l₁ l₂ m₁ m₂ n₁ n₂ n₃ _ _ _ _ _ _ _ hsum
  unfold lrCoefficient
  let lo : ℤ := max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
    (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂)))))
  let hi : ℤ := min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃))
  change (hiveInterior l₁ l₂ m₁ m₂ n₁ n₂).ncard = (Finset.Icc lo hi).card
  have heq : hiveInterior l₁ l₂ m₁ m₂ n₁ n₂ =
      (fun y : ℤ => y + (l₁ + l₂)) '' (Finset.Icc lo hi : Set ℤ) := by
    ext x
    simp only [hiveInterior, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_Icc,
      lo, hi, max_le_iff, le_min_iff]
    constructor
    · intro h
      refine ⟨x - (l₁ + l₂), ?_, by ring⟩
      omega
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [heq, Set.ncard_image_of_injective _ (add_left_injective (l₁ + l₂)), Set.ncard_coe_finset]

end OMA.S_arxiv_2005_09877

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09877.main := OMA.S_arxiv_2005_09877.w_main
