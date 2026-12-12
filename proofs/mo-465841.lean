import OMAStatements.S_mo_465841
import Mathlib

/-- All parts are polynomial identities over ℚ in the matrix entries, checked by `ring`. -/
theorem OMA.solution : type_of% @OMA.S_mo_465841.main := by
  open OMA.S_mo_465841 in
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [comm2, sl2, smul2, sub2, mul2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> norm_num
  · simp only [comm2, sl2, smul2, sub2, mul2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> norm_num
  · simp only [comm2, sl2, smul2, sub2, mul2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> norm_num
  · simp only [matJ, sl2, mul2]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> norm_num
  · rintro ⟨h1, x1, y1⟩ ⟨h2, x2, y2⟩
    simp only [killingSL2, tr2, sl2, mul2]; ring
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [matJ, symMat, sl2, smul2, mul2]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
    · simp only [matJ, symMat, sl2, smul2, mul2]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
    · simp only [comm2, sub2, matJ, symMat, sl2, smul2, mul2]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
    · simp only [tr2, matJ, symMat, sl2, smul2, mul2]; ring
    · simp only [tr2, matJ, symMat, sl2, smul2, mul2]; ring
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [wpIntegrand, coframeWedgeTr, lcBochnerIntegrand, comm2, sub2, tr2, matJ, symMat,
      sl2, smul2, mul2] <;> ring
