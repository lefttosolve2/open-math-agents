import OMAStatements.S_arxiv_2110_14008

namespace OMA.P_arxiv_2110_14008

theorem solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π q hq
  have hsum_joint : q + ∑ ξ : V, joint.val (ξ, false) = 1 := by
    have htot := joint.2.2
    rw [Fintype.sum_prod_type] at htot
    have hsplit : ∀ ξ : V, ∑ b : Bool, joint.val (ξ, b) =
        joint.val (ξ, true) + joint.val (ξ, false) := fun ξ => by
      rw [Fintype.sum_bool]
    simp_rw [hsplit] at htot
    rw [Finset.sum_add_distrib] at htot
    exact htot
  have h1q : 1 - q = ∑ ξ : V, joint.val (ξ, false) := by linarith
  have h1q_nonneg : 0 ≤ 1 - q := by
    rw [h1q]
    exact Finset.sum_nonneg fun ξ _ => joint.2.1 (ξ, false)
  have hterm : ∀ ξ : V,
      max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0 ≤ (1 - q) * π.val ξ := by
    intro ξ
    rw [hq ξ, max_le_iff]
    refine ⟨?_, mul_nonneg h1q_nonneg (π.2.1 ξ)⟩
    have hf : 0 ≤ joint.val (ξ, false) := joint.2.1 (ξ, false)
    linarith
  calc ∑ ξ : V, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0
      ≤ ∑ ξ : V, (1 - q) * π.val ξ := Finset.sum_le_sum fun ξ _ => hterm ξ
    _ = (1 - q) * ∑ ξ : V, π.val ξ := (Finset.mul_sum _ _ _).symm
    _ = 1 - q := by rw [π.2.2, mul_one]
    _ = ∑ ξ : V, joint.val (ξ, false) := h1q

end OMA.P_arxiv_2110_14008

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main :=
  OMA.P_arxiv_2110_14008.solution
