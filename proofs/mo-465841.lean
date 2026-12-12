import OMAStatements.S_mo_465841
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

open OMA.S_mo_465841

theorem OMA.solution : type_of% @OMA.S_mo_465841.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  case refine_1 | refine_2 | refine_3 | refine_4 =>
    change @Eq (Rat × Rat × Rat × Rat) _ _
    simp only [comm2, sub2, smul2, mul2, matJ, sl2, Prod.mk.injEq]
    (repeat' apply And.intro) <;> ring
  · rintro ⟨h, x, y⟩ ⟨hp, xp, yp⟩
    simp only [killingSL2, tr2, mul2, sl2]
    ring
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (try change @Eq (Rat × Rat × Rat × Rat) _ _) <;>
      simp only [comm2, sub2, smul2, tr2, mul2, matJ, symMat, sl2, Prod.mk.injEq] <;>
      (repeat' apply And.intro) <;> ring
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [wpIntegrand, coframeWedgeTr, lcBochnerIntegrand, comm2, sub2,
        smul2, tr2, mul2, matJ, symMat, sl2] <;> ring
