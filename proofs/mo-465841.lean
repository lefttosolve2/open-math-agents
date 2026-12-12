import OMAStatements.S_mo_465841
import Mathlib

/-!
All the claims are explicit polynomial identities between the entries of
`2 × 2` rational matrices stored as 4-tuples.  We split every matrix equality
into its four entries, unfold the definitions and close each entry by `ring`.
-/

open OMA.S_mo_465841 in
theorem OMA.solution : type_of% @OMA.S_mo_465841.main := by
  have ext4 : ∀ (A B : Rat × Rat × Rat × Rat), A.1 = B.1 → A.2.1 = B.2.1 →
      A.2.2.1 = B.2.2.1 → A.2.2.2 = B.2.2.2 → A = B :=
    fun A B h1 h2 h3 h4 => Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [comm2, sub2, mul2, smul2, sl2] <;> ring
  · refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [comm2, sub2, mul2, smul2, sl2] <;> ring
  · refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [comm2, sub2, mul2, smul2, sl2] <;> ring
  · refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [mul2, matJ, sl2] <;> ring
  · intro u v
    obtain ⟨h1, x1, y1⟩ := u
    obtain ⟨h2, x2, y2⟩ := v
    simp only [killingSL2, tr2, mul2, sl2]
    ring
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [mul2, smul2, matJ, symMat, sl2] <;> ring
    · refine ext4 _ _ ?_ ?_ ?_ ?_ <;> simp only [mul2, matJ, symMat, sl2] <;> ring
    · refine ext4 _ _ ?_ ?_ ?_ ?_ <;>
        simp only [comm2, sub2, mul2, smul2, matJ, symMat, sl2] <;> ring
    · simp only [tr2, mul2, matJ, symMat, sl2]
      ring
    · simp only [tr2, mul2, matJ, symMat, sl2]
      ring
  · intro a b ap bp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [wpIntegrand, tr2, mul2, matJ, symMat, sl2]
      ring
    · simp only [coframeWedgeTr, wpIntegrand, tr2, sub2, mul2, smul2, matJ, symMat, sl2]
      ring
    · simp only [coframeWedgeTr, wpIntegrand, tr2, sub2, mul2, smul2, matJ, symMat, sl2]
      ring
    · simp only [lcBochnerIntegrand, wpIntegrand, tr2, comm2, sub2, mul2, smul2, matJ,
        symMat, sl2]
      ring
    · simp only [lcBochnerIntegrand, wpIntegrand, tr2, comm2, sub2, mul2, smul2, matJ,
        symMat, sl2]
      ring
