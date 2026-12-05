import OMAStatements.S_arxiv_2111_07630
import Mathlib

/-!
In coordinates both identities are polynomial identities modulo the two hypotheses: expanding,
`(a ∓ u × b) · (a ∓ u × b) = a · a ± 2 u · (a × b) + (u · u) (b · b) - (u · b) ^ 2`, so the
difference of the two sides is `-(b · b) (u · u - 1) + (u · b) (u · b)`.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07630.main := by
  intro u a b hu hb
  have hc : ∀ p q : Fin 3 → ℝ, (p ⨯₃ q) 0 = p 1 * q 2 - p 2 * q 1 ∧
      (p ⨯₃ q) 1 = p 2 * q 0 - p 0 * q 2 ∧ (p ⨯₃ q) 2 = p 0 * q 1 - p 1 * q 0 :=
    fun p q => ⟨rfl, rfl, rfl⟩
  obtain ⟨c0, c1, c2⟩ := hc a b
  obtain ⟨d0, d1, d2⟩ := hc u b
  rw [vec3_dotProduct] at hu hb
  constructor
  · simp only [vec3_dotProduct, Pi.sub_apply]
    rw [c0, c1, c2, d0, d1, d2]
    linear_combination (-(b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) * hu +
      (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hb
  · simp only [vec3_dotProduct, Pi.add_apply]
    rw [c0, c1, c2, d0, d1, d2]
    linear_combination (-(b 0 * b 0 + b 1 * b 1 + b 2 * b 2)) * hu +
      (u 0 * b 0 + u 1 * b 1 + u 2 * b 2) * hb
