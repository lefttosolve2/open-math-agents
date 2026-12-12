import OMAStatements.S_oeis_a385355
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Module
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed


namespace Conjectures.BinaryNullity
open Module LinearMap
noncomputable section

abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F
abbrev End (n : ℕ) := Module.End F (V n)
abbrev Auto (n : ℕ) := V n ≃ₗ[F] V n
abbrev Nil (n : ℕ) := {a : End n // IsNilpotent a}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) F

def q0 {n : ℕ} (f : End n) := LinearMap.ker (f^n)
def q2 {n : ℕ} (f : End n) := LinearMap.range (f^n)

theorem q3 (n : ℕ) : finrank F (V n)=n := by simp [Module.finrank_fintype_fun_eq_card]

theorem qu {n : ℕ} (f : End n) (m : ℕ) : ker (f^m) ≤ q0 f := by
  simpa only [q0,q3] using Module.End.ker_pow_le_ker_pow_finrank f m

theorem qb {n : ℕ} (f : End n) :
    finrank F (q2 f)+finrank F (q0 f)=n := by
  exact ((f^n).finrank_range_add_finrank_ker).trans (q3 n)

theorem qn {n : ℕ} (f : End n) : IsCompl (q0 f) (q2 f) := by
  apply (Submodule.isCompl_iff_disjoint _ _ (by rw [q3,add_comm,qb])).mpr
  rw [Submodule.disjoint_def]
  rintro x hx ⟨y,rfl⟩
  change (f^n) ((f^n) y)=0 at hx
  have hy : y∈ker (f^(n+n)) := by rw [mem_ker,pow_add,Module.End.mul_apply];exact hx
  exact qu f _ hy

theorem qY {n : ℕ} (f : End n) : ∀ x∈q0 f, f x∈q0 f := by
  intro x hx
  change (f^n) x=0 at hx
  change (f^n) (f x)=0
  rw [← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply,hx,map_zero]

theorem qR {n : ℕ} (f : End n) : ∀ x∈q2 f, f x∈q2 f := by
  rintro _ ⟨y,rfl⟩
  refine ⟨f y,?_⟩
  rw [← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply]

def onKer {n : ℕ} (f : End n) : Module.End F (q0 f) := f.restrict (qY f)

def onIm {n : ℕ} (f : End n) : Module.End F (q2 f) := f.restrict (qR f)

theorem qW {n : ℕ} (f : End n) (m : ℕ) (x : q0 f) :
    (((onKer f)^m) x : V n)=(f^m) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',pow_succ' f,Module.End.mul_apply,Module.End.mul_apply]
    exact congrArg f ih

theorem qX {n : ℕ} (f : End n) : IsNilpotent (onKer f) := by
  refine ⟨n,LinearMap.ext fun x => Subtype.ext ?_⟩
  exact (qW f n x).trans x.property

theorem qz {n : ℕ} (f : End n) : Function.Bijective (onIm f) := by
  have inj : Function.Injective (onIm f) := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro x hx
    have hfx : f (x:V n)=0 := congrArg Subtype.val (show onIm f x=0 from hx)
    have hk := qu f 1 (x:=(x:V n)) (by simpa only [pow_one,mem_ker] using hfx)
    exact Subtype.ext ((Submodule.disjoint_def.mp (qn f).disjoint) _ hk x.property)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩

def qZ {n : ℕ} (f : End n) : q2 f ≃ₗ[F] q2 f :=
  LinearEquiv.ofBijective (onIm f) (qz f)

theorem qr {k : ℕ} (a : Nil k) {n : ℕ} (hk : k≤n) : a.val^n=0 := by
  obtain ⟨m,hm⟩ := a.property
  apply LinearMap.ext
  intro x
  have h : x∈ker (a.val^m) := by rw [hm];simp
  have h0 : (a.val^k) x=0 := qu a.val m h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm,pow_add,Module.End.mul_apply,h0,map_zero,LinearMap.zero_apply]

end
end Conjectures.BinaryNullity

namespace Conjectures.BinaryNullity
open Module LinearMap
noncomputable section

abbrev Chart (k l : ℕ) := (V k × V l) ≃ₗ[F] V (k+l)
abbrev Bases (k l : ℕ) (f : End (k+l)) :=
  (V k ≃ₗ[F] q0 f) × (V l ≃ₗ[F] q2 f)

def chart {k l : ℕ} {f : End (k+l)} (b : Bases k l f) : Chart k l :=
  (b.1.prodCongr b.2).trans ((q0 f).prodEquivOfIsCompl _ (qn f))

theorem qe {k l : ℕ} {f : End (k+l)} (b : Bases k l f) (x : V k) (y : V l) :
    chart b (x,y)=(b.1 x:V (k+l))+(b.2 y:V (k+l)) := rfl

def q9 {k l : ℕ} {f : End (k+l)} (b : Bases k l f) : Nil k :=
  ⟨b.1.symm.conjAlgEquiv F (onKer f), by
    obtain ⟨m,hm⟩ := qX f
    exact ⟨m,by rw [← map_pow,hm,map_zero]⟩⟩

def q7 {k l : ℕ} {f : End (k+l)} (b : Bases k l f) : Auto l :=
  (b.2.trans (qZ f)).trans b.2.symm

theorem qJ {k l : ℕ} {f : End (k+l)} (b : Bases k l f) (x : V k) (y : V l) :
    f (chart b (x,y))=chart b ((q9 b).val x,q7 b y) := by
  rw [qe,map_add,qe]
  congr 1
  · change f (b.1 x)=(b.1 (b.1.symm ((onKer f) (b.1 x))) : V (k+l))
    rw [b.1.apply_symm_apply]
    rfl
  · change f (b.2 y)=(b.2 (b.2.symm (qZ f (b.2 y))) : V (k+l))
    rw [b.2.apply_symm_apply]
    rfl

def q1 {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) : End (k+l) :=
  e.conj ((a.val).prodMap b.toLinearMap)

theorem q6 {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) (x : V k) (y : V l) :
    q1 e a b (e (x,y))=e (a.val x,b y) := by
  simp [q1,LinearEquiv.conj_apply_apply]

theorem qK {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) (m : ℕ) (x : V k) (y : V l) :
    (q1 e a b ^ m) (e (x,y))=e ((a.val^m) x,(b^m) y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,ih,q6,pow_succ',pow_succ']
    rfl

theorem qi {k l : ℕ} {f : End (k+l)} (b : Bases k l f) :
    q1 (chart b) (q9 b) (q7 b)=f := by
  apply LinearMap.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (chart b).surjective z
  exact (q6 _ _ _ x y).trans (qJ b x y).symm

private theorem qf {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) (x : V k) (y : V l) :
    (q1 e a b^(k+l)) (e (x,y))=e (0,(b^(k+l)) y) := by
  rw [qK,qr a (Nat.le_add_right k l),LinearMap.zero_apply]

theorem qa {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) (x : V k) (y : V l) :
    e (x,y) ∈ q0 (q1 e a b) ↔ y=0 := by
  change (q1 e a b^(k+l)) (e (x,y))=0 ↔ _
  rw [qf]
  simp

theorem qd {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) (x : V k) (y : V l) :
    e (x,y) ∈ q2 (q1 e a b) ↔ x=0 := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective z
    rw [qf] at h
    exact (congrArg Prod.fst (e.injective h)).symm
  · rintro rfl
    exact ⟨e (0,(b^(k+l)).symm y),by rw [qf,LinearEquiv.apply_symm_apply]⟩

end
end Conjectures.BinaryNullity

namespace Conjectures.BinaryNullity
open Module LinearMap
noncomputable section

def qM {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) :
    V k ≃ₗ[F] q0 (q1 e a b) :=
  let g := (e.toLinearMap.comp (LinearMap.inl F (V k) (V l))).codRestrict
    (q0 (q1 e a b)) (fun x => (qa _ _ _ x 0).mpr rfl)
  LinearEquiv.ofBijective g ⟨by
    intro x y h
    exact congrArg Prod.fst (e.injective (congrArg Subtype.val h)),by
    rintro ⟨z,hz⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    obtain rfl := (qa _ _ _ _ _).mp hz
    exact ⟨x,Subtype.ext rfl⟩⟩

def qS {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) :
    V l ≃ₗ[F] q2 (q1 e a b) :=
  let g := (e.toLinearMap.comp (LinearMap.inr F (V k) (V l))).codRestrict
    (q2 (q1 e a b)) (fun y => (qd _ _ _ 0 y).mpr rfl)
  LinearEquiv.ofBijective g ⟨by
    intro x y h
    exact congrArg Prod.snd (e.injective (congrArg Subtype.val h)),by
    rintro ⟨z,hz⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    obtain rfl := (qd _ _ _ _ _).mp hz
    exact ⟨y,Subtype.ext rfl⟩⟩

def qV {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) : Bases k l (q1 e a b) :=
  (qM e a b,qS e a b)

theorem qE {k l : ℕ} (e : Chart k l) (a : Nil k) (b : Auto l) :
    chart (qV e a b)=e := by
  apply LinearEquiv.ext
  intro z
  obtain ⟨x,y⟩ := z
  change e (x,0)+e (0,y)=e (x,y)
  rw [← map_add]
  simp

theorem qv {k l : ℕ} (f : End (k+l)) : Function.Injective (chart (f:=f) (k:=k) (l:=l)) := by
  intro c d h
  apply Prod.ext
  · apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    have e := congrArg (fun e : Chart k l => e (x,0)) h
    simpa [qe] using e
  · apply LinearEquiv.ext
    intro y
    apply Subtype.ext
    have e := congrArg (fun e : Chart k l => e (0,y)) h
    simpa [qe] using e

theorem qw {k l : ℕ} (e : Chart k l) {a a' : Nil k} {b b' : Auto l}
    (h : q1 e a b=q1 e a' b') : a=a' ∧ b=b' := by
  have eq (x : V k) (y : V l) : (a.val x,b y)=(a'.val x,b' y) := by
    apply e.injective
    rw [← q6,← q6,h]
  constructor
  · apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact congrArg Prod.fst (eq x 0)
  · apply LinearEquiv.ext
    intro y
    exact congrArg Prod.snd (eq 0 y)

def qU (k l : ℕ) : (Σ f : End (k+l), Bases k l f) ≃ Chart k l × Nil k × Auto l :=
  Equiv.ofBijective (fun z => (chart z.2,q9 z.2,q7 z.2)) ⟨by
    rintro ⟨f,c⟩ ⟨g,d⟩ h
    obtain ⟨ec,ea,eb⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    have fg : f=g := by
      rw [← qi c,← qi d,ec,ea,eb]
    subst g
    have baseEq : c=d := qv f ec
    subst d
    rfl,by
    rintro ⟨e,a,b⟩
    let c := qV e a b
    have ec : chart c=e := qE _ _ _
    have hw := qi c
    rw [ec] at hw
    have h := qw e hw
    exact ⟨⟨_,c⟩,Prod.ext ec (Prod.ext h.1 h.2)⟩⟩

end
end Conjectures.BinaryNullity

namespace Conjectures.BinaryNullity
open Finset Module LinearMap
noncomputable section

local instance finiteMap {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [Finite X] [Finite Y] : Finite (X →ₗ[F] Y) :=
  Finite.of_injective (fun f : X →ₗ[F] Y => (f : X → Y)) DFunLike.coe_injective

local instance finiteEquiv {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [Finite X] [Finite Y] : Finite (X ≃ₗ[F] Y) :=
  Finite.of_injective (fun e : X ≃ₗ[F] Y => (e : X → Y)) DFunLike.coe_injective

def gl (n : ℕ) := Nat.card (Auto n)
def qA (n : ℕ) := Nat.card (Nil n)
def count (n k : ℕ) := Nat.card {f : End n // finrank F (q0 f)=k}

theorem qH (n : ℕ) : 0<gl n := Nat.card_pos

def qI {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] (e : X ≃ₗ[F] Y) : (X ≃ₗ[F] Z) ≃ (Y ≃ₗ[F] Z) where
  toFun a := e.symm.trans a
  invFun b := e.trans b
  left_inv a := LinearEquiv.ext fun _ => by simp
  right_inv b := LinearEquiv.ext fun _ => by simp

def qk {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] (e : Y ≃ₗ[F] Z) : (X ≃ₗ[F] Y) ≃ (X ≃ₗ[F] Z) where
  toFun a := a.trans e
  invFun b := b.trans e.symm
  left_inv a := LinearEquiv.ext fun _ => by simp
  right_inv b := LinearEquiv.ext fun _ => by simp

theorem qP (k l : ℕ) (f : End (k+l)) : Nat.card (Bases k l f) =
    if finrank F (q0 f)=k then gl k*gl l else 0 := by
  classical
  by_cases e : finrank F (q0 f)=k
  · rw [if_pos e,Nat.card_prod]
    have ed := qb f
    have ku : finrank F (V k)=finrank F (q0 f) := (q3 k).trans e.symm
    have iv : finrank F (V l)=finrank F (q2 f) := by rw [q3];omega
    rw [Nat.card_congr (qk (X:=V k) (LinearEquiv.ofFinrankEq _ _ ku).symm),
      Nat.card_congr (qk (X:=V l) (LinearEquiv.ofFinrankEq _ _ iv).symm)]
    rfl
  · rw [if_neg e]
    letI : IsEmpty (Bases k l f) := ⟨fun b => e ((b.1.finrank_eq.symm).trans (q3 k))⟩
    exact Nat.card_of_isEmpty

theorem qO (k l : ℕ) : Nat.card (Chart k l)=gl (k+l) := by
  have e : finrank F (V k × V l)=finrank F (V (k+l)) := by rw [Module.finrank_prod];simp only [q3]
  exact Nat.card_congr (qI (Z:=V (k+l)) (LinearEquiv.ofFinrankEq _ _ e))

theorem qF (n k : ℕ) [Fintype (End n)] :
    count n k = ∑ f : End n, if finrank F (q0 f)=k then 1 else 0 := by
  classical
  rw [count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

theorem qN (k l : ℕ) : count (k+l) k*gl k=gl (k+l)*qA k := by
  classical
  letI := Fintype.ofFinite (End (k+l))
  have h := Nat.card_congr (qU k l)
  rw [Nat.card_sigma,Nat.card_prod,Nat.card_prod,qO] at h
  simp_rw [qP] at h
  change (∑ f : End (k+l), if finrank F (q0 f)=k then gl k*gl l else 0)=
    gl (k+l)*(qA k*gl l) at h
  apply Nat.eq_of_mul_eq_mul_right (qH l)
  rw [Nat.mul_assoc,Nat.mul_assoc,qF,Finset.sum_mul]
  simpa only [ite_mul,one_mul,zero_mul] using h

theorem qG (n : ℕ) : Nat.card (End n)=2^(n*n) := by
  have e : Mat n ≃ End n := Matrix.toLinAlgEquiv'.toEquiv
  rw [← Nat.card_congr e]
  simp [Mat,Matrix,Nat.card_fun,ZMod.card,pow_mul]

theorem qQ (n : ℕ) : ∑ k∈range (n+1),count n k=2^(n*n) := by
  classical
  letI := Fintype.ofFinite (End n)
  simp_rw [qF]
  rw [sum_comm]
  have each (f : End n) : (∑ k∈range (n+1), if finrank F (q0 f)=k then 1 else 0)=1 := by
    have le := (Submodule.finrank_le (q0 f)).trans_eq (q3 n)
    simp [mem_range.mpr (Nat.lt_succ_of_le le)]
  simp_rw [each]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id,Nat.card_eq_fintype_card] using qG n

end
end Conjectures.BinaryNullity

namespace Conjectures.BinaryNullity
open Finset Matrix
noncomputable section

def mass (n : ℕ) : ℝ := gl n/(2:ℝ)^(n*n)

def qm (j : ℕ) : ℝ := 1-1/(2:ℝ)^(j+1)

theorem qq (n : ℕ) : 0<mass n := div_pos (by exact_mod_cast qH n) (by positivity)

theorem qT (n : ℕ) : gl n = ∏ i : Fin n, ((2:ℕ)^n-2^i.val) := by
  have e : Matrix.GeneralLinearGroup (Fin n) F ≃ Auto n :=
    Matrix.GeneralLinearGroup.toLin.toEquiv.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv F (V n)).toEquiv
  rw [gl,← Nat.card_congr e,Matrix.card_GL_field,ZMod.card]

private theorem z0 (n : ℕ) (i : Fin n) :
    (((2:ℕ)^n-2^i.val : ℕ):ℝ)/2^n = qm i.rev.val := by
  have h : (2:ℕ)^i.val ≤ 2^n := Nat.pow_le_pow_right (by decide) i.isLt.le
  rw [Nat.cast_sub h]
  push_cast
  have ei : i.val+(i.rev.val+1)=n := by simp [Fin.rev];omega
  have ep : (2:ℝ)^i.val * 2^(i.rev.val+1)=2^n := by rw [← pow_add,ei]
  unfold qm
  field_simp
  nlinarith [congrArg (fun z : ℝ => z*2^(i.rev.val+1)) ep]

theorem q8 (n : ℕ) : mass n=∏ j∈range n,qm j := by
  have den : (∏ _ : Fin n,(2:ℝ)^n)=2^(n*n) := by simp [pow_mul]
  rw [mass,qT,Nat.cast_prod,← den,← prod_div_distrib]
  simp_rw [z0]
  calc
    _ = ∏ i : Fin n,qm i.val := Equiv.prod_comp Fin.revPerm (fun i : Fin n => qm i.val)
    _ = _ := Fin.prod_univ_eq_prod_range _ _

theorem qs : mass 0=1 := by simp [q8]

theorem qt (n : ℕ) : mass (n+1)=mass n*(1-1/(2:ℝ)^(n+1)) := by
  simp only [q8,prod_range_succ,qm]

export OMA.S_oeis_a385355 (qfactorial ratio)

theorem qy (k : ℕ) : 0<qfactorial k := by
  apply prod_pos
  intro j _
  have hj : 1<(2:ℕ)^(j+1) := one_lt_pow₀ (by decide) (by omega)
  omega

theorem qx (k : ℕ) : ratio k * (2:ℝ)^k * mass k=1 := by
  induction k with
  | zero => simp [ratio,qfactorial,qs]
  | succ k ih =>
    have hg : qfactorial (k+1)=qfactorial k*(2^(k+1)-1) := prod_range_succ _ _
    have hchoose : (k+1).choose 2=k.choose 2+k := by rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
    have hpow : 1<(2:ℕ)^(k+1) := one_lt_pow₀ (by decide) (by omega)
    have hQ : (qfactorial k:ℝ)≠0 := by exact_mod_cast (qy k).ne'
    have hc : ((2:ℝ)^(k+1)-1)≠0 := by exact_mod_cast (show (2:ℤ)^(k+1)-1≠0 by exact sub_ne_zero.mpr (by exact_mod_cast hpow.ne'))
    rw [ratio,hg,hchoose,pow_add,qt]
    push_cast [Nat.cast_sub hpow.le]
    unfold ratio at ih
    field_simp at ih ⊢
    exact ih

end
end Conjectures.BinaryNullity

namespace Conjectures.BinaryNullity
open Finset Module
noncomputable section

def q4 (k : ℕ) : ℝ := qA k/(gl k:ℝ)

theorem qo (n k : ℕ) (hk : k≤n) : (count n k:ℝ)=(gl n:ℝ)*q4 k := by
  unfold q4
  have hg : (gl k:ℝ)≠0 := by exact_mod_cast (qH k).ne'
  have h := qN k (n-k)
  rw [Nat.add_sub_of_le hk] at h
  field_simp
  exact_mod_cast h

theorem q5 (n : ℕ) : (∑ k∈range (n+1),q4 k)=(mass n)⁻¹ := by
  have h : (∑ k∈range (n+1),(count n k:ℝ))=(2:ℝ)^(n*n) := by exact_mod_cast qQ n
  rw [sum_congr rfl (fun k hk => qo n k (by have := mem_range.mp hk;omega)),
    ← mul_sum] at h
  have hg : (gl n:ℝ)≠0 := by exact_mod_cast (qH n).ne'
  rw [mass,inv_div]
  apply (eq_div_iff hg).mpr
  rwa [mul_comm]

theorem qj (k : ℕ) : q4 k*(2:ℝ)^k*mass k=1 := by
  cases k with
  | zero => simpa [qs] using q5 0
  | succ k =>
    have h := q5 (k+1)
    rw [sum_range_succ,q5] at h
    have hm := (qq k).ne'
    have hs := (qq (k+1)).ne'
    have e : q4 (k+1)=(mass (k+1))⁻¹-(mass k)⁻¹ := by linarith
    rw [e,sub_mul,sub_mul]
    have f : (mass (k+1))⁻¹*2^(k+1)*mass (k+1)=(2:ℝ)^(k+1) := by field_simp
    rw [f,qt]
    field_simp <;> ring

theorem qB (k : ℕ) : q4 k=ratio k := by
  have h := (qj k).trans (qx k).symm
  exact mul_right_cancel₀ (by positivity : (2:ℝ)^k≠0)
    (mul_right_cancel₀ (qq k).ne' h)

export OMA.S_oeis_a385355 (probability)

theorem qh (n k : ℕ) (hk : k≤n) : probability n k=ratio k*mass n := by
  let e : Mat n ≃ₐ[F] End n := Matrix.toLinAlgEquiv'
  have h (A : Mat n) : Matrix.toLin' (A^n)=(e A)^n := map_pow e A n
  have c := Nat.card_congr (Equiv.subtypeEquiv e.toEquiv (p:=fun A =>
      Module.finrank F (LinearMap.ker (Matrix.toLin' (A^n)))=k)
    (q:=fun f => Module.finrank F (q0 f)=k) (fun A => by rw [q0,h];rfl))
  unfold probability
  change _=ratio k*((gl n:ℝ)/2^(n*n))
  rw [c,← count,qo n k hk,qB]
  ring

end
end Conjectures.BinaryNullity

namespace Conjectures.BinaryNullity
open Finset Filter
open scoped Topology
noncomputable section

export OMA.S_oeis_a385355 (productLimit)

theorem qg (c : ℝ) :
    Tendsto (fun n => ∏ j∈range n,(1-c/(2:ℝ)^(j+1))) atTop (𝓝 (productLimit c)) := by
  have h : Summable (fun j : ℕ => (-c/2)*(1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have e (j : ℕ) : 1+(-c/2)*(1/2:ℝ)^j=1-c/2^(j+1) := by
    rw [div_pow,pow_succ,one_pow];field_simp;ring
  have prod := Real.multipliable_one_add_of_summable h
  simp_rw [e] at prod
  exact prod.hasProd.tendsto_prod_nat

theorem qp : Tendsto mass atTop (𝓝 (productLimit 1)) := by
  simpa only [funext q8,qm] using qg 1

theorem qc (k : ℕ) :
    Tendsto (fun n => probability n k) atTop (𝓝 (ratio k * productLimit 1)) := by
  apply (qp.const_mul (ratio k)).congr'
  filter_upwards [eventually_ge_atTop k] with n hn using (qh n k hn).symm

theorem qL (n : ℕ) : mass n ≤ 1 := by
  induction n with
  | zero => rw [qs]
  | succ n ih =>
    rw [qt]
    calc
      _ ≤ mass n*1 := mul_le_mul_of_nonneg_left (by linarith [show (0:ℝ)≤1/2^(n+1) by positivity]) (qq n).le
      _ ≤ 1 := by simpa using ih

theorem ql : ratio 4=64/315 := by norm_num [ratio,qfactorial,prod_range_succ,Nat.choose]

private theorem qC {c : ℝ} (hc : 0≤c) (hc' : c≤1) (n : ℕ) :
    1-c+c/(2:ℝ)^n ≤ ∏ j∈range n,(1-c/(2:ℝ)^(j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    have x : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have x' : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
    have hpos : 0≤1-c/(2:ℝ)^(n+1) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (hc'.trans x'))
    apply le_trans _ (mul_le_mul_of_nonneg_right ih hpos)
    rw [pow_succ]
    field_simp
    nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr x)]

theorem qD : ¬ Tendsto (fun n => probability n 4) atTop (𝓝 (productLimit (ratio 4))) := by
  intro h
  have e := tendsto_nhds_unique (qc 4) h
  have upper := le_of_tendsto' qp qL
  have lower : 1-ratio 4 ≤ productLimit (ratio 4) := by
    apply ge_of_tendsto' (qg (ratio 4))
    intro n
    have h₁ : 0≤ratio 4 := by rw [ql];norm_num
    have h₂ : ratio 4≤1 := by rw [ql];norm_num
    exact (le_add_of_nonneg_right (div_nonneg h₁ (by positivity))).trans (qC h₁ h₂ n)
  rw [ql] at e lower
  linarith

theorem main :
    (∀ n k : ℕ, k≤n → probability n k=ratio k*(∏ j∈range n,(1-1/(2:ℝ)^(j+1)))) ∧
    (∀ k : ℕ, Tendsto (fun n => probability n k) atTop (𝓝 (ratio k*productLimit 1))) ∧
    ¬ Tendsto (fun n => probability n 4) atTop (𝓝 (productLimit (ratio 4))) :=
  ⟨fun n k hk => (qh n k hk).trans (by rw [q8];rfl),qc,qD⟩

end
end Conjectures.BinaryNullity

theorem OMA.solution : type_of% @OMA.S_oeis_a385355.main := Conjectures.BinaryNullity.main
