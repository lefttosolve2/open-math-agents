import OMAStatements.S_mo_80031

namespace CokernelFlat

open OMA.S_mo_80031
open scoped TensorProduct

universe u v

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable {M : Type u} [AddCommGroup M] [Module A M]

noncomputable def eval :
    ((M →ₗ[A] A) ⊗[A] B) →ₗ[A] (M →ₗ[A] B) :=
  (LinearMap.llcomp A M (A ⊗[A] B) B (TensorProduct.lid A B).toLinearMap).comp
    (alpha A B M A)

lemma eval_tmul (f : M →ₗ[A] A) (b : B) (m : M) :
    eval (f ⊗ₜ[A] b) m = f m • b := by
  simp [eval, alpha]

lemma eval_basis_expansion {ι : Type*} [Fintype ι] (basis : Module.Basis ι A M)
    (z : (M →ₗ[A] A) ⊗[A] B) :
    z = ∑ i, basis.coord i ⊗ₜ[A] eval z (basis i) := by
  classical
  induction z with
  | zero => simp
  | tmul f b =>
    have hf : (∑ i, f (basis i) • basis.coord i) = f := by
      apply basis.ext
      intro i
      simp
    simp_rw [eval_tmul, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, hf]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
    rw [← hp, ← hq]

lemma eval_surjective {ι : Type*} [Fintype ι] (basis : Module.Basis ι A M) :
    Function.Surjective (eval (A := A) (B := B) (M := M)) := by
  classical
  intro f
  refine ⟨∑ i, basis.coord i ⊗ₜ[A] f (basis i), basis.ext fun j => ?_⟩
  simp [eval_tmul, Module.Basis.coord_apply, Finsupp.single_apply]

lemma alpha_bijective_of_basis {ι : Type*} [Fintype ι] (basis : Module.Basis ι A M) :
    Function.Bijective (alpha A B M A) := by
  constructor
  · intro z z' hz
    have he : eval z = eval z' := by
      apply LinearMap.ext
      intro m
      change TensorProduct.lid A B (alpha A B M A z m) =
        TensorProduct.lid A B (alpha A B M A z' m)
      rw [hz]
    exact (eval_basis_expansion basis z).trans (by rw [he, ← eval_basis_expansion])
  · intro f
    obtain ⟨z, hz⟩ := eval_surjective basis ((TensorProduct.lid A B).toLinearMap.comp f)
    refine ⟨z, LinearMap.ext fun m => (TensorProduct.lid A B).injective ?_⟩
    exact LinearMap.congr_fun hz m

end CokernelFlat

open OMA.S_mo_80031 CokernelFlat
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_80031.main := by
  intro A B _ _ _ h
  apply Module.Flat.of_forall_isTrivialRelation
  intro l coeff value hrel
  let V := Fin l →₀ A
  let basis : Module.Basis (Fin l) A V := Finsupp.basisSingleOne
  let r : V := ∑ i, coeff i • basis i
  let f : A →ₗ[A] V := LinearMap.toSpanSingleton A V r
  let p : Submodule A V := LinearMap.range f
  let g : V →ₗ[A] B := basis.constr A value
  have hgr : g r = 0 := by
    simp only [r, map_sum, map_smul, g, Module.Basis.constr_basis]
    exact hrel
  let Q := V ⧸ p
  let q : V →ₗ[A] Q := p.mkQ
  have hk : p ≤ LinearMap.ker g := by
    rintro _ ⟨a, rfl⟩
    change g (a • r) = 0
    rw [map_smul, hgr, smul_zero]
  let gq : Q →ₗ[A] B := p.liftQ g hk
  have hgq (v : V) : gq (q v) = g v := rfl
  obtain ⟨z, hz⟩ := (h A A V f
    (alpha_bijective_of_basis (Module.Basis.singleton PUnit.{1} A))
    (alpha_bijective_of_basis basis)).2 ((TensorProduct.lid A B).symm.toLinearMap.comp gq)
  obtain ⟨k, forms, vals, hsum⟩ := TensorProduct.exists_sum_tmul_eq z
  refine ⟨k, fun i j => forms j (q (basis i)), vals, ?_, ?_⟩
  · intro i
    have he := congrArg (fun u : Q →ₗ[A] (A ⊗[A] B) =>
      TensorProduct.lid A B (u (q (basis i)))) hz
    rw [hsum] at he
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at he
    change eval (∑ j, forms j ⊗ₜ[A] vals j) (q (basis i)) = gq (q (basis i)) at he
    rw [hgq, show g (basis i) = value i from Module.Basis.constr_basis _ _ _ _] at he
    simpa only [map_sum, LinearMap.sum_apply, eval_tmul] using he.symm
  · intro j
    have hr : q r = 0 := by
      change (Submodule.Quotient.mk r : Q) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨1, LinearMap.toSpanSingleton_apply_one _ _ _⟩
    have he := congrArg (forms j) hr
    simp only [map_zero, r, map_sum, map_smul, smul_eq_mul] at he
    exact he
