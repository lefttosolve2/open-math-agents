import OMAStatements.S_arxiv_2005_09877
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2005.09877`: The rank-three Littlewood–Richardson interval

Under the total-size relation `n₁ + n₂ + n₃ = l₁ + l₂ + m₁ + m₂`, translating the unique interior
hive label `x` by `y = x - (l₁ + l₂)` converts the nine hive inequalities of `hiveInterior`
bijectively into the six lower bounds and three upper bounds defining the integer interval
`Finset.Icc lo hi`. Since translation `(· + (l₁ + l₂))` is injective on `ℤ`, the cardinality
`lrCoefficient` of `hiveInterior` equals `(Finset.Icc lo hi).card`.
-/

namespace OMA.S_arxiv_2005_09877.ProofAux

private lemma main_proof :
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
  set lo : ℤ := max (m₁ - l₂) (max m₂ (max (n₁ - l₁)
    (max (m₁ - n₃) (max (n₂ - l₂) (m₁ + m₂ - n₂)))))
  set hi : ℤ := min m₁ (min (n₁ - l₂) (m₁ + m₂ - n₃))
  have hset : hiveInterior l₁ l₂ m₁ m₂ n₁ n₂ =
      (fun y : ℤ => y + (l₁ + l₂)) '' ((Finset.Icc lo hi : Finset ℤ) : Set ℤ) := by
    ext x
    simp only [hiveInterior, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨x - (l₁ + l₂), ⟨?_, ?_⟩, sub_add_cancel x (l₁ + l₂)⟩
      · simp only [lo, max_le_iff]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [hi, le_min_iff]
        exact ⟨by omega, by omega, by omega⟩
    · rintro ⟨y, ⟨hlo, hhi⟩, rfl⟩
      simp only [lo, max_le_iff] at hlo
      simp only [hi, le_min_iff] at hhi
      rcases hlo with ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩
      rcases hhi with ⟨hu1, hu2, hu3⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega⟩
  unfold lrCoefficient
  rw [hset, Set.ncard_image_of_injective _ (add_left_injective (l₁ + l₂)), Set.ncard_coe_finset]

end OMA.S_arxiv_2005_09877.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09877.main :=
  OMA.S_arxiv_2005_09877.ProofAux.main_proof
