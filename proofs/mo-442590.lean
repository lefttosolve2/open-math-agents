import OMAStatements.S_mo_442590
import Mathlib
namespace OMA.S_mo_442590

theorem finSumQ_eq : ∀ (n : ℕ) (f : Fin n → ℚ), finSumQ n f = ∑ i, f i
  | 0, f => by simp [finSumQ]
  | n + 1, f => by rw [finSumQ, finSumQ_eq n, Fin.sum_univ_succ]

theorem br {n : ℕ} (A B : Fin n → Fin n → ℚ) :
    matNBracket A B = (Matrix.of A * Matrix.of B - Matrix.of B * Matrix.of A : Matrix (Fin n) (Fin n) ℚ) := by
  funext i j
  simp [matNBracket, matNMul, finSumQ_eq, Matrix.mul_apply]

end OMA.S_mo_442590

open OMA.S_mo_442590 in
/-- Explicit 2x2 bracket computations; the Jacobi identity gives additivity of ad-weights; coefficientwise computation of the vector-field bracket, a test at the origin with f = z, and the coefficient of xy for the potential. -/
theorem OMA.solution : type_of% @OMA.S_mo_442590.main := by
  have hb1 : ∀ f : FPS3, ∀ a b c, vfBracket vf1 vf2 f a b c = -(dz3 f a b c) := by
    intro f a b c
    cases b with
    | zero => simp [vfBracket, vf1, vf2, dx3, dy3, dz3, mulY3] <;> ring
    | succ b => simp [vfBracket, vf1, vf2, dx3, dy3, dz3, mulY3] <;> push_cast <;> ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨hb1, ?_, ?_, ?_⟩, ?_⟩
  · simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2H, sl2X]; norm_num
  · simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2H, sl2Y]; norm_num
  · simp [mat2Bracket, mat2Sub, mat2Mul, sl2H, sl2X, sl2Y]
  · intro a b
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2X] <;> ring
  · intro a b
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, sl2Y] <;> ring
  · intro a1 a2 b1 b2
    refine ⟨2 * a2 * b1 - 2 * a1 * b2, 0, ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, mat2Add, sl2X, sl2H] <;> ring
  · intro a1 a2 b1 b2
    refine ⟨2 * a1 * b2 - 2 * a2 * b1, 0, ?_⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, mat2Add, sl2Y, sl2H] <;> ring
  · rintro ⟨a, b, h⟩
    have := congrArg (fun M : Mat2 => M.1.1) h
    simp [mat2Bracket, mat2Sub, mat2Mul, mat2Smul, mat2Add, sl2X, sl2Y] at this
  · intro n H A B lam mu hA hB
    have mA : Matrix.of H * Matrix.of A - Matrix.of A * Matrix.of H = lam • Matrix.of A := by
      ext i j; have := hA i j; rw [br] at this; simpa using this
    have mB : Matrix.of H * Matrix.of B - Matrix.of B * Matrix.of H = mu • Matrix.of B := by
      ext i j; have := hB i j; rw [br] at this; simpa using this
    refine ⟨?_, fun h1 h2 => by linarith, fun h1 h2 => by linarith, fun h1 h2 => by linarith,
      fun h1 h2 => by linarith⟩
    intro i j
    set MH := Matrix.of H
    set MA := Matrix.of A
    set MB := Matrix.of B
    have key : MH * (MA * MB - MB * MA) - (MA * MB - MB * MA) * MH =
        (lam + mu) • (MA * MB - MB * MA) := by
      calc MH * (MA * MB - MB * MA) - (MA * MB - MB * MA) * MH
          = (MH * MA - MA * MH) * MB + MA * (MH * MB - MB * MH) -
              ((MH * MB - MB * MH) * MA + MB * (MH * MA - MA * MH)) := by noncomm_ring
        _ = (lam • MA) * MB + MA * (mu • MB) - ((mu • MB) * MA + MB * (lam • MA)) := by
            rw [mA, mB]
        _ = (lam + mu) • (MA * MB - MB * MA) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul]
            module
    rw [br H (matNBracket A B), br A B]
    exact congrFun (congrFun key i) j
  · intro f a b c; simp [vfBracket]
  · intro f a b c; simp [vfBracket]
  · rintro ⟨p, q, h⟩
    have := h (fun a b c => if a = 0 ∧ b = 0 ∧ c = 1 then 1 else 0) 0 0 0
    rw [hb1] at this
    simp [fps3Mul, finSumQ, vf1, vf2, dx3, dy3, dz3, mulY3] at this
  · rintro ⟨phi, h1, h2⟩
    have e1 := congrFun (congrFun h1 0) 1
    have e2 := congrFun (congrFun h2 1) 0
    simp [dx2, dy2, coordY2] at e1 e2
    rw [e2] at e1
    norm_num at e1
