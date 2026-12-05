import OMAStatements.S_mo_99815
import Mathlib

/-! A closed complex operator algebra with a parity obstruction. The underlying
space consists of three copies of the bounded complex sequences. On a common
finite-codimensional subspace, operators in the dense subalgebra have diagonal
form with equal first and second blocks. One-sided perturbations of the shift
exist in both directions. A two-sided inverse near the shift would identify
finite-dimensional quotients of opposite parity. -/
namespace BanachParity
open BoundedContinuousFunction
noncomputable section
abbrev H := ℕ →ᵇ ℂ
abbrev W := H × H × H
abbrev Op := W →L[ℂ] W
abbrev O := H →L[ℂ] H

private def pad (t : ℂ × H) : H := ofNormedAddCommGroupDiscrete
    (fun n => Nat.casesOn n t.1 (fun k => t.2 k)) ‖t‖ (by
      intro n
      cases n with
      | zero => exact norm_fst_le t
      | succ n => exact (t.2.norm_coe_le_norm n).trans (norm_snd_le t))

private def tail (x : H) : H := x.compContinuous ⟨Nat.succ,continuous_of_discreteTopology⟩

private def insert : ℂ × H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := pad
      map_add' := by intro x y; ext n; cases n <;> rfl
      map_smul' := by intro c x; ext n; cases n <;> rfl } 1 (by
        intro x; rw [one_mul]; exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr
          (fun n => by cases n with
                       | zero => exact norm_fst_le x
                       | succ k => exact (x.2.norm_coe_le_norm k).trans (norm_snd_le x)))

private def remove : H →L[ℂ] ℂ × H :=
  LinearMap.mkContinuous
    { toFun := fun x => (x 0,tail x)
      map_add' := by intro x y; apply Prod.ext rfl; ext; rfl
      map_smul' := by intro c x; apply Prod.ext rfl; ext; rfl } 1 (by
        intro x
        change max ‖x 0‖ ‖tail x‖ ≤ 1 * ‖x‖
        rw [one_mul]
        exact max_le (x.norm_coe_le_norm 0) ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
          fun n => x.norm_coe_le_norm (n+1)))

def split : H ≃L[ℂ] ℂ × H :=
  { remove with
    invFun := insert
    left_inv := by intro x; ext n; cases n <;> rfl
    right_inv := by intro x; apply Prod.ext rfl; ext; rfl
    continuous_toFun := remove.continuous
    continuous_invFun := insert.continuous }


private abbrev Cofinite (D : Submodule ℂ H) := FiniteDimensional ℂ (H ⧸ D)

private theorem cofinite_ker {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (f : H →ₗ[ℂ] E) : Cofinite (LinearMap.ker f) :=
  Module.Finite.equiv f.quotKerEquivRange.symm

private theorem cofinite_inf {D F : Submodule ℂ H} (hD : Cofinite D) (hF : Cofinite F) :
    Cofinite (D ⊓ F) := by
  have h := cofinite_ker (D.mkQ.prod F.mkQ)
  simpa [LinearMap.ker_prod] using h

private theorem cofinite_pre {D : Submodule ℂ H} (hD : Cofinite D) (a : O) :
    Cofinite (D.comap a.toLinearMap) := by
  have h := cofinite_ker (D.mkQ.comp a.toLinearMap)
  simpa [LinearMap.ker_comp] using h

private theorem cofinite_top : Cofinite (⊤ : Submodule ℂ H) := by
  simp

def acts (u : Op) (a c : O) (D : Submodule ℂ H) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, u (x,y,z) = (a x,a y,c z)

private theorem acts_shrink {u a c D} (h : acts u a c D) {F : Submodule ℂ H} (hf : F ≤ D) :
    acts u a c F := fun x hx y hy z hz => h x (hf hx) y (hf hy) z (hf hz)

def core : Subalgebra ℂ Op where
  carrier := {u | ∃ (a c : O) (D : Submodule ℂ H), Cofinite D ∧ acts u a c D}
  algebraMap_mem' r := ⟨algebraMap ℂ O r,algebraMap ℂ O r,⊤,cofinite_top,fun _ _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨a,c,D,hD,hu⟩ ⟨b,e,F,hF,hv⟩
    refine ⟨a+b,c+e,D⊓F,cofinite_inf hD hF,?_⟩
    intro x hx y hy z hz
    change u _ + v _ = _
    rw [hu _ hx.1 _ hy.1 _ hz.1,hv _ hx.2 _ hy.2 _ hz.2]
    rfl
  mul_mem' := by
    rintro u v ⟨a,c,D,hD,hu⟩ ⟨b,e,F,hF,hv⟩
    let K := F ⊓ D.comap b.toLinearMap ⊓ D.comap e.toLinearMap
    refine ⟨a*b,c*e,K,cofinite_inf (cofinite_inf hF (cofinite_pre hD b)) (cofinite_pre hD e),?_⟩
    intro x hx y hy z hz
    change u (v _) = _
    rw [hv _ hx.1.1 _ hy.1.1 _ hz.1.1]
    exact hu (b x) hx.1.2 (b y) hy.1.2 (e z) hz.2

abbrev closedAlg := core.topologicalClosure
abbrev A := ↥closedAlg


def head : H →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ H).comp split.toContinuousLinearMap
def S : O := split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ ℂ H)
def B : O := (ContinuousLinearMap.snd ℂ ℂ H).comp split.toContinuousLinearMap
def P : O := (split.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ ℂ H)).comp head

@[simp] private theorem BS (x : H) : B (S x) = x := by
  change (split (split.symm (0,x))).2 = x
  simp
@[simp] private theorem PS (x : H) : P (S x) = 0 := by
  change split.symm ((split (split.symm (0,x))).1, (0:H)) = 0
  simp
@[simp] private theorem BP (x : H) : B (P x) = 0 := by
  change (split (split.symm ((split x).1,(0:H)))).2 = 0
  simp
@[simp] private theorem PP (x : H) : P (P x) = P x := by
  change split.symm ((split (split.symm ((split x).1,(0:H)))).1,0) = _
  simp; rfl
private theorem PSB (x : H) : P x + S (B x) = x := by
  apply split.injective
  change split (split.symm ((split x).1,0) + split.symm (0,(split x).2)) = _
  simp

private def block (a c v w : O) : Op :=
  let f := ContinuousLinearMap.fst ℂ H (H × H)
  let s := ContinuousLinearMap.snd ℂ H (H × H)
  let g := (ContinuousLinearMap.fst ℂ H H).comp s
  let h := (ContinuousLinearMap.snd ℂ H H).comp s
  (a.comp f + v.comp h).prod ((a.comp g).prod (w.comp f + c.comp h))

private theorem block_apply (a c v w : O) (x y z : H) :
    block a c v w (x,y,z) = (a x + v z, a y, w x + c z) := rfl

private theorem block_mem (a c : O) (v w : ℂ) : block a c (v • P) (w • P) ∈ core := by
  refine ⟨a,c,LinearMap.ker head.toLinearMap,cofinite_ker _,?_⟩
  intro x hx y _ z hz
  have hh (t : H) (ht : t ∈ LinearMap.ker head.toLinearMap) : P t = 0 := by
    change head t = 0 at ht
    change split.symm (head t,0) = 0
    simp [ht]
  simp [block_apply,hh x hx,hh z hz]

private def mkBlock (a c : O) (v w : ℂ) : A :=
  ⟨block a c (v • P) (w • P),core.le_topologicalClosure (block_mem a c v w)⟩

private theorem mb (a c : O) (v w : ℂ) (x y z : H) :
    (mkBlock a c v w : Op) (x,y,z) = (a x + v • P z, a y, w • P x + c z) := rfl

private def T : A := mkBlock 0 S 0 0
private def L : A := mkBlock 1 0 0 0
private def R : A := mkBlock B 0 0 1

private theorem left_approx (r : ℂ) (hr : r ≠ 0) :
    ∃ b : A, b * (T + r • L) = 1 := by
  refine ⟨mkBlock (r⁻¹ • 1) B 0 0,?_⟩
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  rintro ⟨x,y,z⟩
  change (mkBlock _ _ _ _ : Op) ((T : Op) (x,y,z) + r • (L : Op) (x,y,z)) = (x,y,z)
  simp [T,L,mb,hr,smul_smul]

private theorem right_approx (r : ℂ) (hr : r ≠ 0) :
    ∃ b : A, (T + r • R) * b = 1 := by
  refine ⟨mkBlock (r⁻¹ • S) B r⁻¹ 0,?_⟩
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  rintro ⟨x,y,z⟩
  change (T : Op) ((mkBlock _ _ _ _ : Op) (x,y,z)) +
    r • (R : Op) ((mkBlock _ _ _ _ : Op) (x,y,z)) = (x,y,z)
  simp [T,R,mb,hr,smul_smul,add_comm (S (B z)),PSB]

private theorem in_closure (v : A) (s : Set A)
    (hs : ∀ r : ℂ, r ≠ 0 → T + r • v ∈ s) : T ∈ closure s := by
  have h : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := by rw [closure_compl_singleton]; trivial
  have hc : Continuous (fun r : ℂ => T+r • v) := continuous_const.add (continuous_id.smul continuous_const)
  have hi := mem_closure_image hc.continuousAt h
  have result := closure_mono (Set.image_subset_iff.mpr (fun r hr => hs r hr)) hi
  simpa only [zero_smul,add_zero] using result

private theorem one_sided :
    T ∈ closure {a : A | ∃ b : A, b*a=1} ∩ closure {a : A | ∃ b : A, a*b=1} :=
  ⟨in_closure L _ left_approx,in_closure R _ right_approx⟩


/-- Quotienting a product by a product of subspaces keeps the two quotients. -/
private def quotientProd {E F : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (D : Submodule ℂ E) (K : Submodule ℂ F) :
    ((E × F) ⧸ D.prod K) ≃ₗ[ℂ] ((E ⧸ D) × (F ⧸ K)) := by
  let f := D.mkQ.prodMap K.mkQ
  have hk : LinearMap.ker f = D.prod K := by simp [f,LinearMap.ker_prodMap]
  have hf : Function.Surjective f := by
    rintro ⟨u,v⟩
    obtain ⟨x,rfl⟩ := D.mkQ_surjective u
    obtain ⟨y,rfl⟩ := K.mkQ_surjective v
    exact ⟨(x,y),rfl⟩
  exact (Submodule.quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hf)

/-- The domain and range quotients of an invertible map have equal dimension.
The two repeated blocks contribute even dimension, whereas the unmatched
scalar coordinate in the third block contributes one. -/
private theorem parity (e : W ≃ₗ[ℂ] (H × H × (ℂ × H))) (a : H →ₗ[ℂ] H)
    (D : Submodule ℂ H) (hD : Cofinite D)
    (he : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, e (x,y,z) = (a x,a y,(0,z))) : False := by
  let E := D.map a
  let Z : Submodule ℂ ℂ := ⊥
  let K := D.prod (D.prod D)
  let J := E.prod (E.prod (Z.prod D))
  have hj : K.map e.toLinearMap = J := by
    ext t
    constructor
    · rintro ⟨⟨x,y,z⟩,hx,rfl⟩
      change e (x,y,z) ∈ J
      rw [he _ hx.1 _ hx.2.1 _ hx.2.2]
      exact ⟨⟨x,hx.1,rfl⟩,⟨y,hx.2.1,rfl⟩,Submodule.zero_mem _,hx.2.2⟩
    · rintro ⟨⟨x,hx,h1⟩,⟨y,hy,h2⟩,hz,hw⟩
      refine ⟨(x,y,t.2.2.2),⟨hx,hy,hw⟩,?_⟩
      change e _ = t
      rw [he _ hx _ hy _ hw]
      change t.2.2.1 = 0 at hz
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext hz.symm rfl))
  let domain := (quotientProd D (D.prod D)).trans
    ((LinearEquiv.refl ℂ _).prodCongr (quotientProd D D))
  let target := (quotientProd E (E.prod (Z.prod D))).trans
    ((LinearEquiv.refl ℂ _).prodCongr ((quotientProd E (Z.prod D)).trans
      ((LinearEquiv.refl ℂ _).prodCongr ((quotientProd Z D).trans
        ((Z.quotEquivOfEqBot rfl).prodCongr (LinearEquiv.refl ℂ _))))))
  let q := domain.symm.trans ((Submodule.Quotient.equiv K J e hj).trans target)
  let : FiniteDimensional ℂ ((H ⧸ E) × (H ⧸ E) × ℂ × (H ⧸ D)) := Module.Finite.equiv q
  let : FiniteDimensional ℂ (H ⧸ E) := Module.Finite.of_surjective
    (LinearMap.fst ℂ (H ⧸ E) ((H ⧸ E) × ℂ × (H ⧸ D))) (fun x => ⟨(x,0),rfl⟩)
  have h := q.finrank_eq
  simp only [Module.finrank_prod,Module.finrank_self] at h
  omega


private def lastIn : H →L[ℂ] W :=
  (ContinuousLinearMap.inr ℂ H (H × H)).comp (ContinuousLinearMap.inr ℂ H H)
private def lastOut : W →L[ℂ] H :=
  (ContinuousLinearMap.snd ℂ H H).comp (ContinuousLinearMap.snd ℂ H (H × H))
private def third (u : Op) : O := lastOut.comp (u.comp lastIn)
private def correct (u : Op) : O := 1 + (third u-S)*B
private def neighborhood : Set Op := {u | IsUnit (correct u)}

private theorem correct_shift (u : Op) (x : H) : correct u (S x) = third u x := by
  change S x + (third u (B (S x)) - S (B (S x))) = _
  rw [BS]; abel

private theorem open_neighborhood : IsOpen neighborhood := by
  have h : Continuous correct := by unfold correct third; fun_prop
  exact (Units.isOpen (R := O)).preimage h

private theorem target_neighborhood : (T : Op) ∈ neighborhood := by
  have ht : third (T : Op) = S := by
    ext1 x
    change ((T : Op) ((0:H),(0:H),x)).2.2 = S x
    simp [T,mb]
  change IsUnit (1 + (third (T : Op)-S)*B)
  simp [ht]

private theorem excludes_core (u : Op) (hu : u ∈ core) (hn : u ∈ neighborhood) :
    ¬ IsUnit u := by
  intro hunit
  obtain ⟨a,c,D,hD,hacts⟩ := hu
  change IsUnit (correct u) at hn
  let g := ContinuousLinearEquiv.unitsEquiv ℂ H hn.unit
  let e := ContinuousLinearEquiv.unitsEquiv ℂ W hunit.unit
  let out := (LinearEquiv.refl ℂ H).prodCongr ((LinearEquiv.refl ℂ H).prodCongr
    (g.symm.toLinearEquiv.trans split.toLinearEquiv))
  apply parity (e.toLinearEquiv.trans out) a.toLinearMap D hD
  intro x hx y hy z hz
  change ((u (x,y,z)).1,(u (x,y,z)).2.1,split (g.symm ((u (x,y,z)).2.2))) = _
  rw [hacts _ hx _ hy _ hz]
  have hc : third u z = c z := congrArg (fun w : W => w.2.2) (hacts 0 D.zero_mem 0 D.zero_mem z hz)
  have hg : g (S z) = c z := (correct_shift u z).trans hc
  rw [← hg,g.symm_apply_apply]
  change (_,_,split (split.symm (0,z))) = _
  simp

private theorem excludes_units : T ∉ closure {v : A | IsUnit v} := by
  intro h
  have hn : (fun v : A => (v : Op)) ⁻¹' neighborhood ∈ nhds T :=
    (open_neighborhood.preimage continuous_subtype_val).mem_nhds target_neighborhood
  obtain ⟨v,hv,hunit⟩ := mem_closure_iff_nhds.mp h _ hn
  let U : Set Op := neighborhood ∩ {u | IsUnit u}
  have hm : (v : Op) ∈ U := ⟨hv,hunit.map closedAlg.val⟩
  have hopen : IsOpen U := open_neighborhood.inter (Units.isOpen (R := Op))
  have hcl : (v : Op) ∈ closure (core : Set Op) := v.2
  obtain ⟨u,hu,hcore⟩ := mem_closure_iff_nhds.mp hcl _ (hopen.mem_nhds hm)
  exact excludes_core u hcore hu.1 hu.2

theorem obstruction :
    closure {a : A | ∃ b : A, b*a=1} ∩ closure {a : A | ∃ b : A, a*b=1} ≠
    closure {a : A | IsUnit a} := fun h => excludes_units (h ▸ one_sided)

end
end BanachParity


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_99815.main) := by
  intro h
  let : CompleteSpace BanachParity.A :=
    BanachParity.core.isClosed_topologicalClosure.completeSpace_coe
  exact BanachParity.obstruction (h BanachParity.A)
