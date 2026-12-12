import OMAStatements.S_mo_256434
import Mathlib

-- Problem: mo-256434
-- Upstream: https://mathoverflow.net/questions/256434
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_256434

open Matrix OMA.S_mo_256434
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]

theorem extend_value (T : Matrix ι ι K) (B : Border ι K) (b : Matrix ι Unit K) :
    (extend T B).value b = B.value (T * b) := by
  let ft := B.ft
  let de := B.de
  let C := B.L * T
  let U := b * B.R
  let E : Matrix (ι ⊕ B.idx) (ι ⊕ B.idx) K := fromBlocks 1 0 C 1
  let M : Matrix (ι ⊕ B.idx) (ι ⊕ B.idx) K := fromBlocks 1 U (-C) B.A
  have hL : (extend T B).L * b =
      (of fun i j => Sum.elim (fun a => b a j) (fun _ => 0) i) := by
    ext (i | i) j
    · simpa only [extend, mul_apply, of_apply, Sum.elim_inl] using
        congrArg (fun N : Matrix ι Unit K => N i j) (Matrix.one_mul b)
    · simp [mul_apply]
  have hM : (extend T B).A + (extend T B).L * b * (extend T B).R = M := by
    rw [hL]
    ext (i | i) (j | j) <;>
      simp [M, C, U, mul_apply, Matrix.add_apply]
  have hE : E.det = 1 := by
    simp [E]
  have hEM : E * M = fromBlocks 1 U 0 (B.A + B.L * (T * b) * B.R) := by
    simp [E, M, fromBlocks_multiply, C, U, Matrix.mul_assoc, add_comm]
  change ((extend T B).A + (extend T B).L * b * (extend T B).R).det = _
  rw [hM]
  calc
    M.det = (E * M).det := by rw [det_mul, hE, one_mul]
    _ = B.value (T * b) := by
      rw [hEM, det_fromBlocks_zero₂₁, det_one, one_mul]
      rfl

variable {d : YoungDiagram}

theorem blocks_value (q t : K) (xs : List K) (b : Matrix (Shape d) Unit K) :
    (blocks d q t xs).value b =
      ((of (fun (_ : Unit) u => skewP q t xs u) : Matrix Unit (Shape d) K) * b) () () := by
  induction xs generalizing b with
  | nil =>
      let L : Matrix Unit (Shape d) K := of fun _ u => skewP q t [] u
      change ((0 : Matrix Unit Unit K) + L * b * 1).det = (L * b) () ()
      rw [Matrix.mul_one, zero_add, det_eq_elem_of_subsingleton _ ()]
  | cons x xs ih =>
      rw [blocks, extend_value, ih, ← Matrix.mul_assoc]
      have hRow :
          (of (fun (_ : Unit) v => skewP q t xs v) : Matrix Unit (Shape d) K) *
              (of fun v u => strip q t x u v) =
            of (fun (_ : Unit) u => skewP q t (x :: xs) u) := by
        ext i u
        simp only [of_apply, skewP]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      exact congrArg (fun L : Matrix Unit (Shape d) K => (L * b) () ()) hRow

theorem skewP_eq_formula (q t : K) (xs : List K) (u : Shape d) :
    skewP q t xs u = formula q t xs u := by
  rw [formula, blocks_value, mul_apply]
  simp [mul_ite]

end OMA.Aux_mo_256434

theorem OMA.solution : type_of% @OMA.S_mo_256434.main := by
  intro F inst q t outer inner
  exact ⟨fun xs => OMA.Aux_mo_256434.skewP_eq_formula q t xs inner,
    fun n => OMA.Aux_mo_256434.skewP_eq_formula q t (OMA.S_mo_256434.principal t n) inner⟩
