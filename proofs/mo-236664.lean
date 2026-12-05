import OMAStatements.S_mo_236664
import Mathlib

open OMA.S_mo_236664 MvPolynomial
open scoped TensorProduct

private noncomputable def polys : Fin 3 → S := ![X 0 * X 2, X 1, X 0 * X 3 + X 1 * X 4]

private noncomputable def E : S →+* ℂ := eval ![0,0,1,0,0]
private noncomputable def Z : R →+* ℂ := eval 0

private theorem comp_eq : E.comp (aeval polys).toRingHom = Z := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [E, Z]
  · intro i; fin_cases i <;> simp [E,Z,polys]

private theorem bad : (letI := (aeval polys : R →ₐ[ℂ] S).toRingHom.toAlgebra; ¬ Module.Flat R S) := by
  classical
  let algRS : Algebra R S := (aeval polys : R →ₐ[ℂ] S).toRingHom.toAlgebra
  letI := algRS
  let modRS : Module R S := algRS.toModule
  letI := modRS
  let algRC : Algebra R ℂ := Z.toAlgebra
  letI := algRC
  intro h
  let I := RingHom.ker Z
  let u (i : Fin 3) : I := ⟨X i, by change eval (0 : Fin 3 → ℂ) (X i) = 0; simp⟩
  let d : I →ₗ[R] ℂ := {
    toFun := fun a => Z (pderiv 2 a.val)
    map_add' := by intro a b; simp
    map_smul' := by
      intro r a
      change Z (pderiv 2 (r * a.val)) = Z r * Z (pderiv 2 a.val)
      have ha : Z a.val = 0 := a.property
      simp [ha, Algebra.smul_def, mul_comm] }
  let e : S →ₗ[R] ℂ := {
    toFun := E
    map_add' := E.map_add
    map_smul' := by
      intro r s
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg (· * E s) (DFunLike.congr_fun comp_eq r) }
  let test := TensorProduct.lift (LinearMap.compl₂ ((LinearMap.mul R ℂ).comp d) e)
  have inj := (Module.flat_iff R S).mp h I (IsNoetherian.noetherian I)
  have hh : u 2 ⊗ₜ[R] (X 2 : S) = u 0 ⊗ₜ[R] X 3 + u 1 ⊗ₜ[R] (X 2 * X 4) := by
    apply inj
    apply (TensorProduct.lid R S).injective
    simp only [map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    change aeval polys (X 2) * X 2 = aeval polys (X 0) * X 3 + aeval polys (X 1) * (X 2 * X 4)
    simp [polys]; ring
  have g := congrArg test hh
  simp only [map_add, test, TensorProduct.lift.tmul] at g
  change Z (pderiv 2 (X 2)) * E (X 2) = Z (pderiv 2 (X 0)) * E (X 3) + Z (pderiv 2 (X 1)) * E (X 2 * X 4) at g
  simp [E,Z,pderiv_X] at g

theorem OMA.solution : type_of% @OMA.S_mo_236664.main := by
  refine ⟨polys, ?_, ?_, bad⟩
  · intro y
    refine ⟨![1,y 1,y 0,y 2,0], Or.inl one_ne_zero, ?_⟩
    funext i
    fin_cases i <;> simp [pt, polys]
  · intro x hx y
    rcases hx with h | ⟨hb,hc⟩
    · refine ⟨![0,y 1,y 0 / x 0,(y 2 - x 4 * y 1) / x 0,0], ?_⟩
      funext i
      fin_cases i <;> simp [jac, polys, Fin.sum_univ_succ, pderiv_X] <;> field_simp <;> ring
    · refine ⟨![y 0 / x 2,y 1,0,0,(y 2 - x 3 * (y 0 / x 2) - x 4 * y 1) / x 1], ?_⟩
      funext i
      fin_cases i <;> simp [jac, polys, Fin.sum_univ_succ, pderiv_X] <;> field_simp <;> ring
