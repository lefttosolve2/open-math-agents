import OMAStatements.S_mo_334984
import Mathlib

-- v(f - g) < 1 iff f - g lies in the maximal ideal iff the residues agree. The residue field is
-- finite-dimensional over F (its dimension is n > 0), hence algebraic, so it embeds into the
-- algebraic closure; embeddings are injective, so agreement under every embedding forces equality.

theorem OMA.solution : type_of% @OMA.S_mo_334984.main := by
  intro F _ _ E _ A _ _ _ κ n hn hdim f g
  constructor
  · have h := (A.valuation_lt_one_iff (f - g)).symm
    rw [show (f.val - g.val) = ((f - g : A) : E.FunctionField) by simp, h,
      ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  · constructor
    · intro h σ
      rw [h]
    · intro h
      have : Module.Finite F κ := Module.finite_of_finrank_pos (by omega)
      have : Algebra.IsAlgebraic F κ := Algebra.IsAlgebraic.of_finite F κ
      let σ : κ →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
      exact σ.toRingHom.injective (h σ)
