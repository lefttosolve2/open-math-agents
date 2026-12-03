import OMAStatements.S_mo_405008
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.SkewMonoidAlgebra.Single
import Mathlib.Algebra.SkewMonoidAlgebra.Support
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-
The skew-domain unique-product coefficient argument below adapts Mathlib's
Algebra/MonoidAlgebra/NoZeroDivisors.lean.
Copyright (c) 2022 Damiano Testa. Released under Apache 2.0.
The idealizer, split-module, and target counterexample are independently written.
-/
namespace ProjectiveIdealizer
variable {S : Type} [Ring S]

def idealizer (b : S) : Subring S where
  carrier := {r | ∃ t, r*b=b*t}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨1,by simp⟩
  add_mem' := by
    rintro r s ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [add_mul,hu,hv,mul_add]⟩
  neg_mem' := by
    rintro r ⟨u,hu⟩
    exact ⟨-u,by rw [neg_mul,hu,mul_neg]⟩
  mul_mem' := by
    rintro r s ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u*v,?_⟩
    calc
      (r*s)*b = r*(s*b) := mul_assoc _ _ _
      _ = r*(b*v) := by rw [hv]
      _ = (r*b)*v := (mul_assoc _ _ _).symm
      _ = b*(u*v) := by rw [hu,mul_assoc]

lemma b_mul_mem (b s : S) : b*s ∈ idealizer b := ⟨s*b,by rw [mul_assoc]⟩

noncomputable instance rightModule (b : S) : Module (idealizer b)ᵐᵒᵖ S :=
  Module.compHom S (idealizer b).subtype.op

def badIdeal (b : S) : Ideal (idealizer b) where
  carrier := {r | ∃ s : S, (r : S)=b*s}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro r s ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by simpa [mul_add] using congrArg₂ (·+·) hu hv⟩
  smul_mem' := by
    intro r s hs
    obtain ⟨u,hu⟩ := r.property
    obtain ⟨v,hv⟩ := hs
    refine ⟨u*v,?_⟩
    change (r : S)*(s : S)=b*(u*v)
    rw [hv,←mul_assoc,hu,mul_assoc]

lemma badIdeal_proper (b : S) (hb : ∀ s : S, b*s≠1) : badIdeal b≠⊤ := by
  intro h
  have hh : (1 : idealizer b) ∈ badIdeal b := h ▸ trivial
  obtain ⟨s,hs⟩ := hh
  exact hb s hs.symm

noncomputable def pack (b d : S) : S →ₗ[(idealizer b)ᵐᵒᵖ] (Fin 2 → (idealizer b)ᵐᵒᵖ) where
  toFun m := ![MulOpposite.op ⟨b*(-d*m),b_mul_mem b _⟩,MulOpposite.op ⟨b*m,b_mul_mem b _⟩]
  map_add' x y := by
    ext i
    fin_cases i <;> apply MulOpposite.unop_injective <;> apply Subtype.ext <;>
      change _ = _ <;> simp [mul_add]
  map_smul' r m := by
    ext i
    fin_cases i
    · apply MulOpposite.unop_injective
      apply Subtype.ext
      change b*(-d*(m*(r.unop : S)))=(b*(-d*m))*(r.unop : S)
      simp [mul_assoc]
    · apply MulOpposite.unop_injective
      apply Subtype.ext
      change b*(m*(r.unop : S))=(b*m)*(r.unop : S)
      rw [mul_assoc]

noncomputable def unpack (b d : S) : (Fin 2 → (idealizer b)ᵐᵒᵖ) →ₗ[(idealizer b)ᵐᵒᵖ] S where
  toFun v := (v 0).unop + d*(v 1).unop
  map_add' v w := by
    change (v 0).unop+(w 0).unop+d*((v 1).unop+(w 1).unop) =
      ((v 0).unop+d*(v 1).unop)+((w 0).unop+d*(w 1).unop)
    noncomm_ring
  map_smul' r v := by
    change (v 0).unop*(r.unop : S)+d*((v 1).unop*(r.unop : S)) =
      ((v 0).unop+d*(v 1).unop)*(r.unop : S)
    noncomm_ring

lemma projective (b d : S) (h : d*b-b*d=1) : Module.Projective (idealizer b)ᵐᵒᵖ S := by
  apply Module.Projective.of_split (pack b d) (unpack b d)
  ext m
  change b*(-d*m)+d*(b*m)=m
  calc
    b*(-d*m)+d*(b*m) = (d*b-b*d)*m := by noncomm_ring
    _ = m := by rw [h,one_mul]

def products (b : S) (I : Ideal (idealizer b)) : AddSubgroup S :=
  AddSubgroup.closure {z | ∃ (x : S) (r : idealizer b), r ∈ I ∧ z = MulOpposite.op r • x}

lemma products_top (b d : S) (h : d*b-b*d=1) : products b (badIdeal b)=⊤ := by
  apply top_unique
  intro m _
  let rb : idealizer b := ⟨b,⟨b,rfl⟩⟩
  let rbd : idealizer b := ⟨b*d,b_mul_mem b d⟩
  have h1 : (m*d)*b ∈ products b (badIdeal b) := by
    apply AddSubgroup.subset_closure
    exact ⟨m*d,rb,⟨1,by simp [rb]⟩,rfl⟩
  have h2 : (-m)*(b*d) ∈ products b (badIdeal b) := by
    apply AddSubgroup.subset_closure
    exact ⟨-m,rbd,⟨d,rfl⟩,rfl⟩
  have he : (m*d)*b+(-m)*(b*d)=m := by
    calc
      (m*d)*b+(-m)*(b*d) = m*(d*b-b*d) := by noncomm_ring
      _ = m := by rw [h,mul_one]
  have hh := (products b (badIdeal b)).add_mem h1 h2
  rwa [he] at hh


universe u v

noncomputable instance liftedModule (b : S) :
    Module (ULift.{u} (idealizer b))ᵐᵒᵖ (ULift.{v} S) :=
  Module.compHom (ULift.{v} S)
    (ULift.ringEquiv : ULift.{u} (idealizer b) ≃+* idealizer b).toRingHom.op

lemma lifted_projective (b d : S) (h : d*b-b*d=1) :
    Module.Projective (ULift.{u} (idealizer b))ᵐᵒᵖ (ULift.{v} S) := by
  letI := projective b d h
  let e : (idealizer b)ᵐᵒᵖ ≃+* (ULift.{u} (idealizer b))ᵐᵒᵖ :=
    RingEquiv.op (ULift.ringEquiv : ULift.{u} (idealizer b) ≃+* idealizer b).symm
  letI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  letI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let eN : LinearEquiv e.toRingHom (σ' := e.symm.toRingHom) S (ULift.{v} S) :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_equiv (σ := e.toRingHom) (σ' := e.symm.toRingHom) eN

def liftedIdeal (b : S) : Ideal (ULift.{u} (idealizer b)) :=
  (badIdeal b).comap (ULift.ringEquiv : ULift.{u} (idealizer b) ≃+* idealizer b).toRingHom

lemma liftedIdeal_proper (b : S) (hb : ∀ s : S, b*s≠1) : liftedIdeal.{u} b≠⊤ := by
  intro h
  have hh : (1 : ULift.{u} (idealizer b)) ∈ liftedIdeal b := h ▸ trivial
  obtain ⟨s,hs⟩ := hh
  exact hb s hs.symm

def liftedProducts (b : S) (I : Ideal (ULift.{u} (idealizer b))) : AddSubgroup (ULift.{v} S) :=
  AddSubgroup.closure {z | ∃ (x : ULift.{v} S) (r : ULift.{u} (idealizer b)),
    r ∈ I ∧ z = MulOpposite.op r • x}

lemma liftedProducts_top (b d : S) (h : d*b-b*d=1) :
    liftedProducts.{u,v} b (liftedIdeal b)=⊤ := by
  apply top_unique
  intro m _
  let rb : ULift.{u} (idealizer b) := ULift.up ⟨b,⟨b,rfl⟩⟩
  let rbd : ULift.{u} (idealizer b) := ULift.up ⟨b*d,b_mul_mem b d⟩
  have h1 : (ULift.up ((m.down*d)*b) : ULift.{v} S) ∈ liftedProducts b (liftedIdeal b) := by
    apply AddSubgroup.subset_closure
    exact ⟨ULift.up (m.down*d),rb,⟨1,by change b=b*1; rw [mul_one]⟩,rfl⟩
  have h2 : (ULift.up ((-m.down)*(b*d)) : ULift.{v} S) ∈ liftedProducts b (liftedIdeal b) := by
    apply AddSubgroup.subset_closure
    exact ⟨ULift.up (-m.down),rbd,⟨d,rfl⟩,rfl⟩
  have he0 : (m.down*d)*b+(-m.down)*(b*d)=m.down := by
    calc
      (m.down*d)*b+(-m.down)*(b*d) = m.down*(d*b-b*d) := by noncomm_ring
      _ = m.down := by rw [h,mul_one]
  have he : (ULift.up ((m.down*d)*b) : ULift.{v} S)+ULift.up ((-m.down)*(b*d))=m :=
    ULift.ext _ _ he0
  have hh := (liftedProducts b (liftedIdeal b)).add_mem h1 h2
  rwa [he] at hh

end ProjectiveIdealizer
namespace TranslationDomain
open SkewMonoidAlgebra

-- The unique-product argument adapts Damiano Testa's Mathlib
-- Algebra/MonoidAlgebra/NoZeroDivisors to the skew coefficient product.
lemma unique_coefficient {k G : Type} [Semiring k] [Group G] [MulSemiringAction G k]
    {f g : SkewMonoidAlgebra k G} {a b : G}
    (h : UniqueMul f.support g.support a b) :
    (f*g).coeff (a*b) = f.coeff a * (a • g.coeff b) := by
  classical
  simp_rw [SkewMonoidAlgebra.coeff_mul,SkewMonoidAlgebra.sum_def',←Finset.sum_product']
  refine (Finset.sum_eq_single (a,b) ?_ ?_).trans (if_pos rfl) <;> simp_rw [Finset.mem_product]
  · refine fun ab hab hne => if_neg (fun he => hne (Prod.ext ?_ ?_))
    exacts [(h hab.1 hab.2 he).1,(h hab.1 hab.2 he).2]
  · refine fun hn => ite_eq_right_iff.mpr (fun _ => ?_)
    rcases not_and_or.mp hn with ha | hb
    · rw [SkewMonoidAlgebra.notMem_support_iff.mp ha,zero_mul]
    · rw [SkewMonoidAlgebra.notMem_support_iff.mp hb,smul_zero,mul_zero]

lemma skew_noZero {k G : Type} [Semiring k] [NoZeroDivisors k] [Group G]
    [UniqueProds G] [MulSemiringAction G k] : NoZeroDivisors (SkewMonoidAlgebra k G) := by
  refine ⟨fun {f g} hfg => ?_⟩
  by_contra hn
  push_neg at hn
  have hf : f.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun he => hn.1 (SkewMonoidAlgebra.support_eq_empty.mp he))
  have hg : g.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun he => hn.2 (SkewMonoidAlgebra.support_eq_empty.mp he))
  obtain ⟨a,ha,b,hb,hu⟩ := UniqueProds.uniqueMul_of_nonempty hf hg
  have hzero : (f*g).coeff (a*b)=0 := by rw [hfg]; rfl
  rw [unique_coefficient hu] at hzero
  have hna := SkewMonoidAlgebra.mem_support_iff.mp ha
  have hnb : a • g.coeff b ≠ 0 := by
    intro h
    have hh := congrArg (fun x : k => a⁻¹ • x) h
    exact (SkewMonoidAlgebra.mem_support_iff.mp hb) (by simpa using hh)
  exact mul_ne_zero hna hnb hzero

abbrev P := Polynomial ℚ
abbrev M := Multiplicative ℤ
noncomputable def shift : RingAut P := (Polynomial.algEquivAevalXAddC (1 : ℚ)).toRingEquiv
noncomputable def shifts : M →* RingAut P where
  toFun n := shift ^ n.toAdd
  map_one' := by change shift^(0 : ℤ)=1; simp
  map_mul' n m := by change shift^(n.toAdd+m.toAdd)=shift^n.toAdd*shift^m.toAdd; rw [zpow_add]
noncomputable instance : MulSemiringAction M P := MulSemiringAction.compHom P shifts
abbrev S := SkewMonoidAlgebra P M
instance : NoZeroDivisors S := skew_noZero
instance : IsDomain S := (isDomain_iff_noZeroDivisors_and_nontrivial S).mpr ⟨inferInstance,inferInstance⟩
noncomputable def d : S := single (Multiplicative.ofAdd 1) 1
noncomputable def b : S := single (Multiplicative.ofAdd (-1)) Polynomial.X

lemma action_one_X : (Multiplicative.ofAdd 1 : M) • (Polynomial.X : P) = Polynomial.X+1 := by
  change (shift^(1 : ℤ)) Polynomial.X = _
  simp [shift]

lemma commutator : d*b-b*d=1 := by
  classical
  have h1 : (Multiplicative.ofAdd (1 : ℤ)) * Multiplicative.ofAdd (-1) = (1 : M) := rfl
  have h2 : (Multiplicative.ofAdd (-1 : ℤ)) * Multiplicative.ofAdd 1 = (1 : M) := rfl
  simp only [d,b,SkewMonoidAlgebra.single_mul_single,h1,h2,smul_one,mul_one,one_mul,action_one_X]
  rw [sub_eq_add_neg,←SkewMonoidAlgebra.single_neg,←SkewMonoidAlgebra.single_add]
  have hp : ((Polynomial.X : P)+1)+ -Polynomial.X=1 := by ring
  rw [hp]
  rfl

lemma proper (s : S) : b*s ≠ 1 := by
  intro h
  have hh := congrArg (fun q : S => (q.coeff 1).eval 0) h
  simp [b,SkewMonoidAlgebra.coeff_single_mul] at hh
end TranslationDomain

universe u v
instance ProjectiveIdealizer.liftedDomain {S : Type} [Ring S] [IsDomain S] (b : S) :
    IsDomain (ULift.{u} (ProjectiveIdealizer.idealizer b)) := by
  letI : NoZeroDivisors (ULift.{u} (ProjectiveIdealizer.idealizer b)) := ⟨by
    intro x y hxy
    have hh : x.down*y.down=0 := congrArg ULift.down hxy
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hh with hx | hy
    · exact Or.inl (ULift.ext _ _ hx)
    · exact Or.inr (ULift.ext _ _ hy)⟩
  exact (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨inferInstance,inferInstance⟩

theorem ProjectiveIdealizer.counterexample :
    ¬ (∀ (R : Type u) [Ring R] [IsDomain R] (N : Type v) [AddCommGroup N]
      [Module Rᵐᵒᵖ N] [Nontrivial N] [Module.Projective Rᵐᵒᵖ N],
      ∀ I : Ideal R, I ≠ ⊤ → OMA.S_mo_405008.rightProducts (N := N) I ≠ ⊤) := by
  letI : Module.Projective
      (ULift.{u} (ProjectiveIdealizer.idealizer TranslationDomain.b))ᵐᵒᵖ
      (ULift.{v} TranslationDomain.S) :=
    ProjectiveIdealizer.lifted_projective TranslationDomain.b TranslationDomain.d
      TranslationDomain.commutator
  intro h
  have hn := h (ULift.{u} (ProjectiveIdealizer.idealizer TranslationDomain.b))
    (ULift.{v} TranslationDomain.S)
    (ProjectiveIdealizer.liftedIdeal TranslationDomain.b)
    (ProjectiveIdealizer.liftedIdeal_proper TranslationDomain.b TranslationDomain.proper)
  apply hn
  change ProjectiveIdealizer.liftedProducts.{u,v} TranslationDomain.b
    (ProjectiveIdealizer.liftedIdeal TranslationDomain.b) = ⊤
  exact ProjectiveIdealizer.liftedProducts_top TranslationDomain.b TranslationDomain.d
    TranslationDomain.commutator

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405008.main) := by
  exact ProjectiveIdealizer.counterexample
