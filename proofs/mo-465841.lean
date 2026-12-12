-- Upstream: statements/mo-465841.lean (declaration OMA.S_mo_465841.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_465841
import Mathlib

namespace OMA.S_mo_465841

theorem k1 (u v : Rat × Rat × Rat) :
    killingSL2 u v = 4 * tr2 (mul2 (sl2 u.1 u.2.1 u.2.2) (sl2 v.1 v.2.1 v.2.2)) := by
  obtain ⟨h1, x1, y1⟩ := u
  obtain ⟨h2, x2, y2⟩ := v
  simp only [killingSL2, tr2, mul2, sl2]
  ring

theorem q1 : comm2 (sl2 1 0 0) (sl2 0 1 0) = smul2 (-2) (sl2 0 0 1) ∧
     comm2 (sl2 1 0 0) (sl2 0 0 1) = smul2 (-2) (sl2 0 1 0) ∧
     comm2 (sl2 0 1 0) (sl2 0 0 1) = smul2 2 (sl2 1 0 0) ∧
     mul2 matJ matJ = (-1, 0, 0, -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [comm2, sub2, mul2, smul2, sl2, matJ, symMat] <;> ring
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [comm2, sub2, mul2, smul2, sl2, matJ, symMat] <;> ring
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [comm2, sub2, mul2, smul2, sl2, matJ, symMat] <;> ring
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [comm2, sub2, mul2, smul2, sl2, matJ, symMat] <;> ring

theorem q2 (a b ap bp : Rat) :
      mul2 matJ (symMat a b) = smul2 (-1) (mul2 (symMat a b) matJ) ∧
      mul2 (mul2 matJ (symMat a b)) (mul2 matJ (symMat ap bp)) =
        mul2 (symMat a b) (symMat ap bp) ∧
      comm2 (smul2 (-1) matJ) (symMat ap bp) = smul2 (-2) (mul2 matJ (symMat ap bp)) ∧
      tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp))) =
        -tr2 (mul2 (symMat a b) (mul2 matJ (symMat ap bp))) ∧
      tr2 (mul2 matJ (mul2 (symMat a b) (symMat ap bp))) = 2 * (a * bp - ap * b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [comm2, sub2, mul2, smul2, sl2, matJ, symMat] <;> ring
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [comm2, sub2, mul2, smul2, sl2, matJ, symMat] <;> ring
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [comm2, sub2, mul2, smul2, sl2, matJ, symMat] <;> ring
  · simp only [tr2, comm2, sub2, mul2, smul2, sl2, matJ, symMat, wpIntegrand, coframeWedgeTr, lcBochnerIntegrand]; ring
  · simp only [tr2, comm2, sub2, mul2, smul2, sl2, matJ, symMat, wpIntegrand, coframeWedgeTr, lcBochnerIntegrand]; ring

theorem q3 (a b ap bp : Rat) :
      wpIntegrand a b ap bp = (1 / 2) * (a * bp - ap * b) ∧
      coframeWedgeTr a b ap bp = (1 / 2) * wpIntegrand a b ap bp ∧
      4 * coframeWedgeTr a b ap bp = 2 * wpIntegrand a b ap bp ∧
      lcBochnerIntegrand a b ap bp = -2 * wpIntegrand a b ap bp ∧
      4 * lcBochnerIntegrand a b ap bp = -8 * wpIntegrand a b ap bp := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [tr2, comm2, sub2, mul2, smul2, sl2, matJ, symMat, wpIntegrand, coframeWedgeTr, lcBochnerIntegrand]; ring
  · simp only [tr2, comm2, sub2, mul2, smul2, sl2, matJ, symMat, wpIntegrand, coframeWedgeTr, lcBochnerIntegrand]; ring
  · simp only [tr2, comm2, sub2, mul2, smul2, sl2, matJ, symMat, wpIntegrand, coframeWedgeTr, lcBochnerIntegrand]; ring
  · simp only [tr2, comm2, sub2, mul2, smul2, sl2, matJ, symMat, wpIntegrand, coframeWedgeTr, lcBochnerIntegrand]; ring
  · simp only [tr2, comm2, sub2, mul2, smul2, sl2, matJ, symMat, wpIntegrand, coframeWedgeTr, lcBochnerIntegrand]; ring

end OMA.S_mo_465841

open OMA.S_mo_465841 in
theorem OMA.solution : type_of% @OMA.S_mo_465841.main :=
  ⟨⟨q1.1, q1.2.1, q1.2.2.1, q1.2.2.2, k1⟩, q2, q3⟩
