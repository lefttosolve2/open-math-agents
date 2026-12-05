import OMAStatements.S_arxiv_2005_09877
import Mathlib

/-!
Using the equality of total sizes, the nine hive inequalities say exactly that the interior label
minus `l₁ + l₂` lies in the stated integer interval. So the set of labels is the image of that
interval under a translation, which is injective, and the two cardinalities agree.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09877.main := by
  intro l₁ l₂ m₁ m₂ n₁ n₂ n₃ _ _ _ _ _ _ _ hsum
  unfold OMA.S_arxiv_2005_09877.lrCoefficient
  have hset : OMA.S_arxiv_2005_09877.hiveInterior l₁ l₂ m₁ m₂ n₁ n₂ =
      (fun y : ℤ => y + (l₁ + l₂)) '' (↑(Finset.Icc
        (max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
          (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂))))))
        (min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃)))) : Set ℤ) := by
    ext x
    simp only [OMA.S_arxiv_2005_09877.hiveInterior, Set.mem_ofPred_eq, Set.mem_image,
      Finset.coe_Icc, Set.mem_Icc, max_le_iff, le_min_iff]
    constructor
    · intro h
      refine ⟨x - (l₁ + l₂), ?_, by ring⟩
      omega
    · rintro ⟨y, hy, rfl⟩
      omega
  rw [hset, Set.ncard_image_of_injective _ (add_left_injective _), Set.ncard_coe_finset]
