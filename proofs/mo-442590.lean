import OMAStatements.S_mo_442590
import Mathlib

/-!
Part 1 is explicit 2 x 2 rational arithmetic. For part 2 the concrete sum `finSumQ` is
identified with the `Finset` sum, so the concrete bracket is the matrix commutator and the
weight additivity is the Jacobi identity in the matrix ring. Part 3 is a coefficientwise
computation (case split on the `y`-exponent) and the non-involutivity is seen by testing on
`f = z` at the origin. Part 4 compares the coefficient of `x y` in the two equations.
-/

open OMA.S_mo_442590 in
theorem OMA.solution : type_of% @OMA.S_mo_442590.main := by
  have hsum : ∀ (n : ℕ) (f : Fin n → ℚ), finSumQ n f = ∑ i, f i := by
    intro n
    induction n with
    | zero => intro f; simp [finSumQ]
    | succ n ih => intro f; rw [finSumQ, ih, Fin.sum_univ_succ]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2H, sl2X]
    ring_nf
  · simp only [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2H, sl2Y]
    ring_nf
  · simp only [mat2Bracket, mat2Sub, mat2Mul, sl2H, sl2X, sl2Y]
    ring_nf
  · intro a b
    simp only [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2X]
    ring_nf
  · intro a b
    simp only [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2Y]
    ring_nf
  · intro a1 a2 b1 b2
    refine ⟨2 * (a2 * b1 - a1 * b2), 0, ?_⟩
    simp only [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, mat2Add, sl2X, sl2H]
    ring_nf
  · intro a1 a2 b1 b2
    refine ⟨2 * (a1 * b2 - a2 * b1), 0, ?_⟩
    simp only [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, mat2Add, sl2Y, sl2H]
    ring_nf
  · rintro ⟨a, b, h⟩
    have h1 := congrArg (fun M : Mat2 => M.1.1) h
    norm_num [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, mat2Add, sl2X, sl2Y] at h1
  · intro n H A B lam mu hA hB
    refine ⟨?_, fun h1 h2 => by linarith, fun h1 h2 => by linarith,
      fun h1 h2 => by linarith, fun h1 h2 => by linarith⟩
    have hbr : ∀ (P Q : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n),
        matNBracket P Q i j = (P * Q - Q * P) i j := by
      intro P Q i j
      simp only [matNBracket, matNMul, hsum, Matrix.sub_apply, Matrix.mul_apply]
    have main2 : ∀ (HM AM BM : Matrix (Fin n) (Fin n) ℚ),
        (∀ i j, matNBracket HM AM i j = lam * AM i j) →
        (∀ i j, matNBracket HM BM i j = mu * BM i j) →
        ∀ i j, matNBracket HM (matNBracket AM BM) i j =
          (lam + mu) * matNBracket AM BM i j := by
      intro HM AM BM h1 h2 i j
      have e1 : HM * AM - AM * HM = lam • AM := by
        ext a b
        rw [← hbr, h1, Matrix.smul_apply, smul_eq_mul]
      have e2 : HM * BM - BM * HM = mu • BM := by
        ext a b
        rw [← hbr, h2, Matrix.smul_apply, smul_eq_mul]
      have hAB : matNBracket AM BM = (AM * BM - BM * AM : Matrix (Fin n) (Fin n) ℚ) := by
        funext a b
        exact hbr AM BM a b
      have key : HM * (AM * BM - BM * AM) - (AM * BM - BM * AM) * HM =
          (lam + mu) • (AM * BM - BM * AM) := by
        have e3 : HM * (AM * BM - BM * AM) - (AM * BM - BM * AM) * HM
            = (HM * AM - AM * HM) * BM + AM * (HM * BM - BM * HM)
              - (HM * BM - BM * HM) * AM - BM * (HM * AM - AM * HM) := by noncomm_ring
        rw [e3, e1, e2]
        simp only [smul_mul_assoc, mul_smul_comm]
        module
      rw [hAB, hbr, congrFun (congrFun key i) j, Matrix.smul_apply, smul_eq_mul]
    exact main2 H A B hA hB
  · intro f a b c
    cases b with
    | zero =>
      simp only [vfBracket, vf1, vf2, dx3, dy3, dz3, mulY3]
      push_cast
      ring
    | succ b =>
      simp only [vfBracket, vf1, vf2, dx3, dy3, dz3, mulY3]
      push_cast
      ring
  · intro f a b c
    exact sub_self _
  · intro f a b c
    exact sub_self _
  · rintro ⟨p, q, h⟩
    have h1 := h (fun a b c => if a = 0 ∧ b = 0 ∧ c = 1 then 1 else 0) 0 0 0
    simp [vfBracket, vf1, vf2, dx3, dy3, dz3, mulY3, fps3Mul, finSumQ] at h1
  · rintro ⟨phi, h1, h2⟩
    have e1 := congrFun (congrFun h1 0) 1
    have e2 := congrFun (congrFun h2 1) 0
    simp [dx2, coordY2] at e1
    simp [dy2] at e2
    linarith
