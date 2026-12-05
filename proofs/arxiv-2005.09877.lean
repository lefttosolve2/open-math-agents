import OMAStatements.S_arxiv_2005_09877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09877.main := by
  intro l₁ l₂ m₁ m₂ n₁ n₂ n₃ h1 h2 h3 h4 h5 h6 h7 h8
  have hset : OMA.S_arxiv_2005_09877.hiveInterior l₁ l₂ m₁ m₂ n₁ n₂ =
      ((Finset.Icc
        (max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
          (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂))))) + (l₁ + l₂))
        (min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃)) + (l₁ + l₂)) : Finset ℤ) : Set ℤ) := by
    ext x
    simp only [OMA.S_arxiv_2005_09877.hiveInterior, Set.mem_setOf_eq, Finset.coe_Icc, Set.mem_Icc]
    omega
  unfold OMA.S_arxiv_2005_09877.lrCoefficient
  rw [hset, Set.ncard_coe_finset, Int.card_Icc, Int.card_Icc]
  congr 1
  ring
