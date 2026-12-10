import OMAStatements.S_mo_238636

open OMA.S_mo_238636
open scoped TensorProduct

namespace OMA.P_mo_238636

variable {G : Type*} [LieRing G] [LieAlgebra ℂ G]
variable (d : ParabolicData G)
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [LieRingModule d.levi F]
variable {N : Type*} [AddCommGroup N] [Module ℂ N] [LieRingModule G N] [LieModule ℂ G N]

abbrev U (G : Type*) [LieRing G] [LieAlgebra ℂ G] := UniversalEnvelopingAlgebra ℂ G

abbrev q := LieSubmodule.Quotient.mk' (vermaRelations d F)

abbrev j : F →ₗ[ℂ] GeneralizedVerma d F :=
  (q d).toLinearMap.comp (TensorProduct.mk ℂ (U G) F 1)

lemma act (x : G) (t : U G ⊗[ℂ] F) :
    ⁅x, t⁆ = UniversalEnvelopingAlgebra.ι ℂ x • t := rfl

lemma actT (x : G) (a : U G) (v : F) :
    ⁅x, a ⊗ₜ[ℂ] v⁆ = (UniversalEnvelopingAlgebra.ι ℂ x * a) ⊗ₜ[ℂ] v := by
  rw [act, TensorProduct.smul_tmul', smul_eq_mul]

lemma relL (x : d.levi) (v : F) :
    q d (UniversalEnvelopingAlgebra.ι ℂ ((x : d.p) : G) ⊗ₜ[ℂ] v) = j d ⁅x, v⁆ := by
  change q d (_ ⊗ₜ[ℂ] v) = q d (1 ⊗ₜ[ℂ] ⁅x,v⁆)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (LieSubmodule.Quotient.mk_eq_zero (vermaRelations d F)).mpr
  apply LieSubmodule.subset_lieSpan
  exact Or.inl ⟨(x,v), rfl⟩

lemma relN (x : d.nilradical) (v : F) :
    q d (UniversalEnvelopingAlgebra.ι ℂ ((x : d.p) : G) ⊗ₜ[ℂ] v) = 0 := by
  apply (LieSubmodule.Quotient.mk_eq_zero (vermaRelations d F)).mpr
  apply LieSubmodule.subset_lieSpan
  exact Or.inr ⟨(x,v), rfl⟩

variable [LieModule ℂ d.levi F]

def restr (f : GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N) :
    F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N where
  toLinearMap := ((f.toLinearMap).comp (j d)).codRestrict
    (zeroCohomology d N).toSubmodule (by
      intro v y
      change ⁅((y : d.p) : G), f (q d (1 ⊗ₜ[ℂ] v))⁆ = 0
      rw [← f.map_lie, ← (q d).map_lie, actT, mul_one, relN, map_zero])
  map_lie' := by
    intro x v
    apply Subtype.ext
    change f (j d ⁅x,v⁆) = ⁅((x : d.p) : G), f (q d (1 ⊗ₜ[ℂ] v))⁆
    rw [← relL, ← f.map_lie, ← (q d).map_lie, actT, mul_one]

def restrLin : (GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N) →ₗ[ℂ]
    (F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) where
  toFun := restr d
  map_add' f g := by ext v; rfl
  map_smul' c f := by ext v; rfl

abbrev rep : U G →ₐ[ℂ] Module.End ℂ N :=
  UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ G N)

lemma rep_i (x : G) (n : N) :
    rep (UniversalEnvelopingAlgebra.ι ℂ x) n = ⁅x,n⁆ := by
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

lemma commute (f : GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N) (a : U G)
    (t : U G ⊗[ℂ] F) :
    f (q d (a • t)) = rep a (f (q d t)) := by
  obtain ⟨a, rfl⟩ := (RingCon.mkₐ_surjective (α := ℂ) (UniversalEnvelopingAlgebra.ringCon ℂ G)) a
  change f (q d (UniversalEnvelopingAlgebra.mkAlgHom ℂ G a • t)) =
    rep (UniversalEnvelopingAlgebra.mkAlgHom ℂ G a) (f (q d t))
  induction a using TensorAlgebra.induction generalizing t with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul, map_smul, map_smul]
    rfl
  | ι x =>
    change f (q d (UniversalEnvelopingAlgebra.ι ℂ x • t)) = rep (UniversalEnvelopingAlgebra.ι ℂ x) (f (q d t))
    rw [← act, (q d).map_lie, f.map_lie, rep_i]
  | mul a b ha hb =>
    rw [map_mul, mul_smul, ha, hb, map_mul]
    rfl
  | add a b ha hb =>
    rw [map_add, add_smul, map_add, map_add, ha, hb, map_add]
    rfl

lemma restr_inj : Function.Injective (restrLin d (F := F) (N := N)) := by
  intro f g h
  ext z
  obtain ⟨t,rfl⟩ := LieSubmodule.Quotient.surjective_mk' (vermaRelations d F) z
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    have hv := congrArg (fun k : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N => (k v : N)) h
    change f (j d v) = g (j d v) at hv
    have ht : a ⊗ₜ[ℂ] v = a • (1 ⊗ₜ[ℂ] v) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, commute, commute]
    exact congrArg (rep a) hv
  | add a b ha hb => simp only [map_add, ha, hb]

def extendLin (k : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) :
    U G ⊗[ℂ] F →ₗ[ℂ] N :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun a v => rep a (k v : N))
    (by intros; simp) (by intros; simp)
    (by intros; simp) (by intros; simp))
@[simp] lemma extendLin_tmul (k : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) (a : U G) (v : F) :
    extendLin d k (a ⊗ₜ[ℂ] v) = rep a (k v : N) := rfl

def extendTensor (k : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) :
    U G ⊗[ℂ] F →ₗ⁅ℂ,G⁆ N where
  toLinearMap := extendLin d k
  map_lie' := by
    intro x t
    change extendLin d k ⁅x,t⁆ = ⁅x, extendLin d k t⁆
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      rw [actT]
      simp only [extendLin_tmul, map_mul, Module.End.mul_apply, rep_i]
    | add a b ha hb => simp only [lie_add, map_add, ha, hb]

@[simp] lemma extend_tmul (k : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) (a : U G) (v : F) :
    extendTensor d k (a ⊗ₜ[ℂ] v) = rep a (k v : N) := rfl

lemma extend_ker (k : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) :
    vermaRelations d F ≤ (extendTensor d k).ker := by
  apply LieSubmodule.lieSpan_le.mpr
  rintro t (⟨⟨x,v⟩,rfl⟩ | ⟨⟨y,v⟩,rfl⟩)
  · change extendTensor d k _ = 0
    simp only [map_sub, extend_tmul, rep_i, map_one, Module.End.one_apply, sub_eq_zero]
    exact (congrArg Subtype.val (k.map_lie x v)).symm
  · change extendTensor d k _ = 0
    rw [extend_tmul, rep_i]
    exact (k v).property y

def extend (k : F →ₗ⁅ℂ,d.levi⁆ zeroCohomology d N) :
    GeneralizedVerma d F →ₗ⁅ℂ,G⁆ N where
  toLinearMap := (vermaRelations d F).toSubmodule.liftQ (extendTensor d k).toLinearMap (extend_ker d k)
  map_lie' := by
    intro x t
    obtain ⟨t,rfl⟩ := LieSubmodule.Quotient.surjective_mk' (vermaRelations d F) t
    exact (extendTensor d k).map_lie x t

lemma restr_surj : Function.Surjective (restrLin d (F := F) (N := N)) := by
  intro k
  refine ⟨extend d k, ?_⟩
  ext v
  change extendTensor d k (1 ⊗ₜ[ℂ] v) = (k v : N)
  simp

end OMA.P_mo_238636

open OMA.P_mo_238636

theorem OMA.solution : type_of% @OMA.S_mo_238636.main := by
  intros
  exact ⟨LinearEquiv.ofBijective (restrLin _) ⟨restr_inj _, restr_surj _⟩⟩
