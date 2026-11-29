import OMAStatements.S_mo_145622

-- Proof of mo-145622 (updating the inverse of a real symmetric matrix pencil).
-- Credit: @richardhazinski-create
-- Idea: evaluation at s is a ring hom, so it commutes with det and adjugate of XA+B;
-- then (sA+B)⁻¹ = adj/det.

open Polynomial Matrix

namespace OMA.Mo145622Proof
open OMA.S_mo_145622

theorem evalP (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix.map (fun i j => X * C (A i j) + C (B i j) : Matrix (Fin n) (Fin n) ℝ[X]) (Polynomial.eval s)
      = s • A + B := by
  ext i j
  show eval s (X * C (A i j) + C (B i j)) = _
  rw [eval_add, eval_mul, eval_X, eval_C, eval_C]
  rfl

theorem main_proof : type_of% @OMA.S_mo_145622.main := by
  intro n A B _ _ _ _ _ _ P s _
  have hdet : P.det.eval s = (s • A + B).det := by
    rw [← evalP n A B s, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    rfl
  have hadj : ∀ i j, (P.adjugate i j).eval s = (s • A + B).adjugate i j := by
    intro i j
    rw [← evalP n A B s, ← Polynomial.coe_evalRingHom]
    have := RingHom.map_adjugate (Polynomial.evalRingHom s) P
    exact congrFun (congrFun this i) j
  refine ⟨?_, ?_⟩
  · rw [hdet, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  · intro h i j
    rw [hdet] at h ⊢
    rw [hadj, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
      div_eq_mul_inv, mul_comm]

end OMA.Mo145622Proof

open Polynomial Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_145622.main := OMA.Mo145622Proof.main_proof
