import OMAStatements.S_mo_360845
import Mathlib

open OMA.S_mo_360845
open scoped BigOperators KaehlerDifferential
open MvPolynomial

private theorem chain {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (x : Fin n → S) (p : MvPolynomial (Fin n) R) :
    KaehlerDifferential.D R S (aeval x p) =
    ∑ i, aeval x (pderiv i p) • KaehlerDifferential.D R S (x i) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp [Derivation.leibniz, hp, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul, pderiv_X, smul_eq_mul, mul_comm, Pi.single_apply, apply_ite, ite_smul, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_360845.main := by
  intro R S _ _ _
  constructor
  · exact ⟨⟨fun _ x i => KaehlerDifferential.D R S (x i), fun _ _ x p j => chain x (p j)⟩, fun _ _ _ => rfl⟩
  intro M _ _ w
  let d : S → M := fun a => w.app 1 (fun _ => a) 0
  have coord (n : ℕ) (x : Fin n → S) (i : Fin n) : d (x i) = w.app n x i := by
    simpa [d, pderiv_X, Pi.single_apply, apply_ite, ite_smul] using w.dinat n 1 x (fun _ => X i) 0
  have hadd (a b : S) : d (a+b) = d a + d b := by
    rw [show d a = w.app 2 ![a,b] 0 from coord 2 ![a,b] 0, show d b = w.app 2 ![a,b] 1 from coord 2 ![a,b] 1]
    have h := w.dinat 2 1 ![a,b] (fun _ => X 0 + X 1) 0
    simpa [d, aeval_def, map_add, Fin.sum_univ_two, pderiv_X, Pi.single_apply] using h
  have hmul (a b : S) : d (a*b) = a • d b + b • d a := by
    rw [show d a = w.app 2 ![a,b] 0 from coord 2 ![a,b] 0, show d b = w.app 2 ![a,b] 1 from coord 2 ![a,b] 1]
    have h := w.dinat 2 1 ![a,b] (fun _ => X 0 * X 1) 0
    simpa [d, aeval_def, pderiv_mul, Fin.sum_univ_two, pderiv_X, Pi.single_apply, add_comm] using h
  have hconst (r : R) : d (algebraMap R S r) = 0 := by
    simpa [d] using w.dinat 1 1 (fun _ => (0:S)) (fun _ => C r) 0
  letI : Module R M := Module.compHom M (algebraMap R S)
  letI : IsScalarTower R S M := IsScalarTower.of_compHom R S M
  let Dlin : S →ₗ[R] M :=
    { toFun := d
      map_add' := hadd
      map_smul' := by
        intro r a
        change d (r • a) = algebraMap R S r • d a
        rw [Algebra.smul_def, hmul, hconst, smul_zero, add_zero] }
  let D : Derivation R S M := Derivation.mk' Dlin hmul
  refine ⟨D.liftKaehlerDifferential, ?_, ?_⟩
  · intro n x i
    simpa [D, Dlin] using coord n x i
  · intro f hf
    ext a
    simpa [D, Dlin, d] using hf 1 (fun _ => a) 0
