import OMAStatements.S_mo_195862

/-!
# A counterexample to the relative-hook identity as printed

Credit: @grp06. Source: https://mathoverflow.net/questions/195862
The pair (2), (1) and b = 2 avoids every pole. The separated product gives
-1/9, the nested product gives -1/27, and the content formula gives -1/5.
Appendix B of https://arxiv.org/abs/hep-th/0310235 concerns the underlying
character identity with its own sign conventions.
-/

namespace MO195862
open OMA.S_mo_195862

private def A := YoungDiagram.ofRowLens [2] (by decide)
private def B := YoungDiagram.ofRowLens [1] (by decide)

private theorem cellsA : A.cells = {(0,0), (0,1)} := by decide +kernel
private theorem cellsB : B.cells = {(0,0)} := by decide +kernel
private theorem supportIndices : indices A B.transpose = {-1,0,1,2} := by decide +kernel

private theorem regularAtTwo : Regular A B 2 := by
  have hk (k : ℤ) : linearFactor 2 k ≠ 0 := by
    intro h
    unfold linearFactor at h
    have hh : (1 : ℤ) + 2 * k = 0 := by exact_mod_cast h
    omega
  exact ⟨fun s _ => hk _, fun t _ => hk _, fun k _ _ => hk _⟩

private theorem lhs : Z A B 2 = -1/27 := by
  have h0 : hook A B (0,0) = 2 := by decide +kernel
  have h1 : hook A B (0,1) = 0 := by decide +kernel
  have h2 : hook B A (0,0) = 1 := by decide +kernel
  norm_num [Z, cellsA, cellsB, h0, h1, h2, linearFactor]

private theorem rhs : predicted A B 2 = -1/5 := by
  have h0 : coefficient A B.transpose 0 = 1 := by decide +kernel
  have h1 : coefficient A B.transpose 1 = 0 := by decide +kernel
  have h2 : coefficient A B.transpose 2 = 1 := by decide +kernel
  have hm : coefficient A B.transpose (-1) = 1 := by decide +kernel
  norm_num [predicted, supportIndices, h0, h1, h2, hm, linearFactor]

/-- Giving each diagram its own product sign still leaves a sign discrepancy. -/
theorem separated_factors_disagree :
    (∏ s ∈ A.cells, (linearFactor 2 (-hook A B s))⁻¹) *
      (∏ t ∈ B.cells, (linearFactor 2 (hook B A t))⁻¹) ≠ predicted A B 2 := by
  have h0 : hook A B (0,0) = 2 := by decide +kernel
  have h1 : hook A B (0,1) = 0 := by decide +kernel
  have h2 : hook B A (0,0) = 1 := by decide +kernel
  norm_num [cellsA, cellsB, h0, h1, h2, linearFactor, rhs]

theorem counterexample : ¬ (type_of% @OMA.S_mo_195862.main) := by
  intro h
  have bad := h A B 2 regularAtTwo
  rw [lhs, rhs] at bad
  norm_num at bad

end MO195862

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195862.main) :=
  MO195862.counterexample
