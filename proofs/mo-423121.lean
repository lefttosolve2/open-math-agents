import OMAStatements.S_mo_423121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423121.main := by
  intro k _ n
  let f : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Fin n → MvPolynomial (Fin n) k) :=
    { toFun := fun D i => D (MvPolynomial.X i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hb : Function.Bijective f := by
    constructor
    · intro D1 D2 h
      exact MvPolynomial.derivation_ext (fun i => congrFun h i)
    · intro g
      exact ⟨MvPolynomial.mkDerivation k g, funext fun i => MvPolynomial.mkDerivation_X k g i⟩
  let e := LinearEquiv.ofBijective f hb
  haveI : Module.Free (MvPolynomial (Fin n) k) (Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) :=
    Module.Free.of_equiv e.symm
  haveI : Module.Finite (MvPolynomial (Fin n) k) (Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)) :=
    Module.Finite.equiv e.symm
  exact ⟨inferInstance, inferInstance⟩
