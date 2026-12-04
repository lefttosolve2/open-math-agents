import OMAStatements.S_mo_245086
import Mathlib

/-!
The integral closure B of A in L is a finite torsion-free module over the PID A, hence free.
Since L is algebraic over A, L is the fraction field of B and the inclusion B → L is a
localization of A-modules at the nonzero elements of A, so finrank A B = finrank A L, and
finrank A L = finrank K L because K is the fraction field of A. Reindex a basis of B.
-/

open scoped nonZeroDivisors in
theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have hfs : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr hinj
  have hfr : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension (A := A) (K := K) (L := L)
  have e1 : Module.finrank A L = Module.finrank A (integralClosure A L) :=
    IsLocalizedModule.finrank_eq (p := A⁰)
      (f := (IsScalarTower.toAlgHom A (integralClosure A L) L).toLinearMap) (hp := le_rfl)
  have e2 : Module.finrank K L = Module.finrank A L :=
    IsFractionRing.finrank_right_eq (R := A) (S := K) (N := L)
  exact ⟨Module.finBasisOfFinrankEq A (integralClosure A L) (e2.trans e1).symm⟩
