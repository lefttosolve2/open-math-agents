import OMAStatements.S_mo_465841
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_465841.x173w8_mat2_ext {A B : OMA.S_mo_465841.Mat2}
    (h1 : A.1 = B.1) (h2 : A.2.1 = B.2.1) (h3 : A.2.2.1 = B.2.2.1) (h4 : A.2.2.2 = B.2.2.2) :
    A = B := by
  obtain ⟨a1, a2, a3, a4⟩ := A
  obtain ⟨b1, b2, b3, b4⟩ := B
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

open OMA.S_mo_465841 in
theorem OMA.solution : type_of% @OMA.S_mo_465841.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply x173w8_mat2_ext <;> simp only [comm2, sub2, mul2, smul2, sl2] <;> norm_num
  · apply x173w8_mat2_ext <;> simp only [comm2, sub2, mul2, smul2, sl2] <;> norm_num
  · apply x173w8_mat2_ext <;> simp only [comm2, sub2, mul2, smul2, sl2] <;> norm_num
  · apply x173w8_mat2_ext <;> simp only [mul2, matJ, sl2] <;> norm_num
  · rintro ⟨h1, x1, y1⟩ ⟨h2, x2, y2⟩
    simp only [killingSL2, tr2, mul2, sl2]
    ring
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply x173w8_mat2_ext <;> simp only [comm2, sub2, mul2, smul2, sl2, matJ, symMat] <;> ring
    · apply x173w8_mat2_ext <;> simp only [comm2, sub2, mul2, smul2, sl2, matJ, symMat] <;> ring
    · apply x173w8_mat2_ext <;> simp only [comm2, sub2, mul2, smul2, sl2, matJ, symMat] <;> ring
    · simp only [mul2, sl2, matJ, symMat, tr2]; ring
    · simp only [mul2, sl2, matJ, symMat, tr2]; ring
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [wpIntegrand, coframeWedgeTr, lcBochnerIntegrand, comm2, sub2, mul2, smul2,
        sl2, matJ, symMat, tr2] <;> ring
