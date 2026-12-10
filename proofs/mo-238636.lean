import OMAStatements.S_mo_238636
import Mathlib

-- Problem: mo-238636
-- Upstream: https://mathoverflow.net/questions/238636
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_238636

open OMA.S_mo_238636
open scoped TensorProduct

local instance (A : Type*) [Ring A] : LieRing A := LieRing.ofAssociativeRing

variable {G : Type*} [LieRing G] [LieAlgebra ℂ G]
variable {F N : Type*} [AddCommGroup F] [Module ℂ F]
  [AddCommGroup N] [Module ℂ N] [LieRingModule G N] [LieModule ℂ G N]

abbrev U := UniversalEnvelopingAlgebra ℂ G

def act : U (G := G) →ₐ[ℂ] Module.End ℂ N :=
  UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ G N)

lemma act_i (x : G) (v : N) :
    act (UniversalEnvelopingAlgebra.ι ℂ x) v = ⁅x, v⁆ := by
  rw [act, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

lemma bracket_tmul (x : G) (a : U (G := G)) (v : F) :
    ⁅x, a ⊗ₜ[ℂ] v⁆ = (UniversalEnvelopingAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] v := by
  change (UniversalEnvelopingAlgebra.ι ℂ x) • (a ⊗ₜ[ℂ] v) = _
  rfl

def tensorLinear (f : F →ₗ[ℂ] N) : (U (G := G) ⊗[ℂ] F) →ₗ[ℂ] N :=
  TensorProduct.lift ((LinearMap.llcomp ℂ F N N).flip f |>.comp
    (act (G := G) (N := N)).toLinearMap)

lemma tensorLinear_tmul (f : F →ₗ[ℂ] N) (a : U (G := G)) (v : F) :
    tensorLinear (G := G) f (a ⊗ₜ[ℂ] v) = act a (f v) := by
  simp [tensorLinear]

def tensorMap (f : F →ₗ[ℂ] N) : (U (G := G) ⊗[ℂ] F) →ₗ⁅ℂ,G⁆ N where
  toLinearMap := tensorLinear f
  map_lie' := by
    intro x t
    change tensorLinear f ⁅x,t⁆ = ⁅x, tensorLinear f t⁆
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      rw [bracket_tmul, tensorLinear_tmul, tensorLinear_tmul, map_mul,
        Module.End.mul_apply, act_i]
    | add t s ht hs =>
      simp only [lie_add, map_add, ht, hs]

lemma tensorMap_tmul (f : F →ₗ[ℂ] N) (a : U (G := G)) (v : F) :
    tensorMap (G := G) f (a ⊗ₜ[ℂ] v) = act a (f v) :=
  tensorLinear_tmul f a v

variable (d : ParabolicData G) [LieRingModule d.levi F]

def gen : F →ₗ[ℂ] GeneralizedVerma d F :=
  (LieSubmodule.Quotient.mk' (vermaRelations d F)).toLinearMap.comp
    (TensorProduct.mk ℂ (U (G := G)) F 1)

lemma gen_lie (x : d.levi) (v : F) :
    gen d ⁅x, v⁆ = ⁅((x : d.p) : G), gen d v⁆ := by
  let q := LieSubmodule.Quotient.mk' (vermaRelations d F)
  change q (1 ⊗ₜ[ℂ] ⁅x,v⁆) = ⁅((x : d.p) : G), q (1 ⊗ₜ[ℂ] v)⁆
  rw [← q.map_lie, bracket_tmul, mul_one]
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (LieSubmodule.Quotient.mk_eq_zero (vermaRelations d F)).2
  apply LieSubmodule.subset_lieSpan
  exact Or.inl ⟨(x,v), rfl⟩

lemma gen_nil (y : d.nilradical) (v : F) :
    ⁅((y : d.p) : G), gen d v⁆ = 0 := by
  let q := LieSubmodule.Quotient.mk' (vermaRelations d F)
  change ⁅((y : d.p) : G), q (1 ⊗ₜ[ℂ] v)⁆ = 0
  rw [← q.map_lie, bracket_tmul, mul_one]
  apply (LieSubmodule.Quotient.mk_eq_zero (vermaRelations d F)).2
  apply LieSubmodule.subset_lieSpan
  exact Or.inr ⟨(y,v), rfl⟩

def forward (H : GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N) :
    F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N where
  toLinearMap := (H.toLinearMap.comp (gen d)).codRestrict (zeroCohomology d N).toSubmodule
    (fun v y => by
      change ⁅((y : d.p) : G), H (gen d v)⁆ = 0
      rw [← H.map_lie, gen_nil, map_zero])
  map_lie' := by
    intro x v
    apply Subtype.ext
    change H (gen d ⁅x,v⁆) = ⁅((x : d.p) : G), H (gen d v)⁆
    rw [gen_lie, H.map_lie]


def forget (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) : F →ₗ[ℂ] N :=
  (zeroCohomology d N).toSubmodule.subtype.comp f.toLinearMap

lemma forget_apply (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) (v : F) :
    forget d f v = (f v : N) := rfl

lemma rel_ker (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) :
    vermaRelations d F ≤ (tensorMap (G := G) (forget d f)).ker := by
  apply LieSubmodule.lieSpan_le.mpr
  rintro t (⟨⟨x,v⟩,rfl⟩ | ⟨⟨y,v⟩,rfl⟩)
  · apply LieModuleHom.mem_ker.mpr
    rw [map_sub, tensorMap_tmul, tensorMap_tmul, act_i, map_one,
      Module.End.one_apply, sub_eq_zero]
    exact (congrArg Subtype.val (f.map_lie (x := x) (m := v))).symm
  · apply LieModuleHom.mem_ker.mpr
    rw [tensorMap_tmul, act_i, forget_apply]
    exact (f v).property y

def backwardLinear (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) :
    GeneralizedVerma d F →ₗ[ℂ] N :=
  (vermaRelations d F).toSubmodule.liftQ
    (tensorMap (G := G) (forget d f)).toLinearMap (rel_ker d f)

lemma backwardLinear_mk (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N)
    (t : U (G := G) ⊗[ℂ] F) :
    backwardLinear d f (LieSubmodule.Quotient.mk' (vermaRelations d F) t) =
      tensorMap (G := G) (forget d f) t := rfl

def backward (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) :
    GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N where
  toLinearMap := backwardLinear d f
  map_lie' := by
    intro x t
    obtain ⟨t,rfl⟩ := LieSubmodule.Quotient.surjective_mk' (vermaRelations d F) t
    change backwardLinear d f ⁅x, LieSubmodule.Quotient.mk' (vermaRelations d F) t⁆ =
      ⁅x, backwardLinear d f (LieSubmodule.Quotient.mk' (vermaRelations d F) t)⁆
    rw [← LieModuleHom.map_lie, backwardLinear_mk, backwardLinear_mk, LieModuleHom.map_lie]

lemma backward_mk (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N)
    (t : U (G := G) ⊗[ℂ] F) :
    backward d f (LieSubmodule.Quotient.mk' (vermaRelations d F) t) =
      tensorMap (G := G) (forget d f) t := rfl

lemma backward_gen (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) (v : F) :
    backward d f (gen d v) = (f v : N) := by
  change backward d f (LieSubmodule.Quotient.mk' (vermaRelations d F) (1 ⊗ₜ[ℂ] v)) = _
  rw [backward_mk, tensorMap_tmul, map_one, Module.End.one_apply, forget_apply]

lemma forward_apply (H : GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N) (v : F) :
    (forward d H v : N) = H (gen d v) := rfl

lemma forward_backward (f : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) :
    forward d (backward d f) = f := by
  ext v
  rw [forward_apply, backward_gen]


omit [LieRingModule d.levi F] in
lemma tensor_action (H : (U (G := G) ⊗[ℂ] F) →ₗ⁅ℂ,G⁆ N)
    (a : U (G := G)) : ∀ b : U (G := G), ∀ v : F,
      H ((a * b) ⊗ₜ[ℂ] v) = act a (H (b ⊗ₜ[ℂ] v)) := by
  obtain ⟨a, rfl⟩ : ∃ t : TensorAlgebra ℂ G,
      UniversalEnvelopingAlgebra.mkAlgHom ℂ G t = a := by
    exact RingCon.mkₐ_surjective (α := ℂ) _ a
  induction a using TensorAlgebra.induction with
  | algebraMap c =>
    intro b v
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, ← TensorProduct.smul_tmul', map_smul,
      Module.algebraMap_end_apply]
  | ι x =>
    intro b v
    change H ((UniversalEnvelopingAlgebra.ι ℂ x * b) ⊗ₜ[ℂ] v) =
      act (UniversalEnvelopingAlgebra.ι ℂ x) (H (b ⊗ₜ[ℂ] v))
    rw [← bracket_tmul, H.map_lie, act_i]
  | mul a c ha hc =>
    intro b v
    rw [map_mul, mul_assoc, ha, hc, map_mul, Module.End.mul_apply]
  | add a c ha hc =>
    intro b v
    rw [map_add, add_mul, TensorProduct.add_tmul, map_add, ha, hc,
      map_add, LinearMap.add_apply]

lemma hom_ext_gen (H K : GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N)
    (h : ∀ v : F, H (gen d v) = K (gen d v)) : H = K := by
  apply LieModuleHom.ext
  intro t
  obtain ⟨t,rfl⟩ := LieSubmodule.Quotient.surjective_mk' (vermaRelations d F) t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a v =>
    let q := LieSubmodule.Quotient.mk' (vermaRelations d F)
    change (H.comp q) (a ⊗ₜ[ℂ] v) = (K.comp q) (a ⊗ₜ[ℂ] v)
    rw [← mul_one a, tensor_action, tensor_action]
    exact congrArg (act a) (h v)

lemma backward_forward (H : GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N) :
    backward d (forward d H) = H := by
  apply hom_ext_gen d
  intro v
  rw [backward_gen, forward_apply]

def comparison :
    (GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N) ≃ₗ[ℂ]
      (F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) where
  toFun := forward d
  invFun := backward d
  left_inv := backward_forward d
  right_inv := forward_backward d
  map_add' H K := by
    ext v
    rw [forward_apply]
    rfl
  map_smul' c H := by
    ext v
    rw [forward_apply]
    rfl

end OMA.Aux_mo_238636

theorem OMA.solution : type_of% @OMA.S_mo_238636.main := by
  intro G _ _ _ _ d μ F _ _ _ _ _ _ hw N _ _ _ _ ho
  exact ⟨OMA.Aux_mo_238636.comparison d⟩
