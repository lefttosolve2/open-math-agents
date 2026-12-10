import OMAStatements.S_mo_331927
import Mathlib

open OMA.S_mo_331927

namespace OMA.P_mo_331927

lemma selfadd {k : KField} (V : KVec k) (a : V.Carrier)
    (h : V.add a a = a) : a = V.zero := by
  have h' := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h'
  exact h'

lemma zsmul {k : KField} (V : KVec k) (a : V.Carrier) : V.smul k.zero a = V.zero := by
  apply selfadd V
  rw [← V.add_smul, k.zero_add]

lemma smulz {k : KField} (V : KVec k) (c : k.Carrier) : V.smul c V.zero = V.zero := by
  apply selfadd V
  rw [← V.smul_add, V.zero_add]

def diag {k : KField} {r : Nat} (A : Fin r → KVec k) (c : Fin r → k.Carrier) :
    KLin (finDirectSum A) (finDirectSum A) where
  toFun x i := (A i).smul (c i) (x i)
  map_zero := funext fun i => smulz (A i) (c i)
  map_add x y := funext fun i => (A i).smul_add (c i) (x i) (y i)
  map_smul t x := funext fun i => by
    change (A i).smul (c i) ((A i).smul t (x i)) = (A i).smul t ((A i).smul (c i) (x i))
    rw [← (A i).mul_smul, ← (A i).mul_smul, k.mul_comm]

def comp {k : KField} {A B C : KVec k} (g : KLin B C) (f : KLin A B) : KLin A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add a b := by rw [f.map_add, g.map_add]
  map_smul c a := by rw [f.map_smul, g.map_smul]

def ident {k : KField} (A : KVec k) : KLin A A := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma scale {k : KField} {r : Nat} {A : Fin r → KVec k} {B : KVec k}
    (f g : (i : Fin r) → KLin (A i) B) (c : Fin r → k.Carrier)
    (hn : ∀ i, IsNonZeroLin (g i)) (hs : ∀ i, IsScalarMulLin (c i) (f i) (g i)) :
    (∀ i, c i ≠ k.zero) ∧
    (∃ D : KLinIso (finDirectSum A) (finDirectSum A),
      (∀ x, sumMapFun g x = sumMapFun f (D.toLin.toFun x)) ∧
      (∀ x, sumMapFun f x = sumMapFun g (D.invLin.toFun x))) ∧
    (∀ b, InImage (sumMapFun g) b ↔ InImage (sumMapFun f) b) := by
  have hc : ∀ i, c i ≠ k.zero := by
    intro i hi
    obtain ⟨a, ha⟩ := hn i
    exact ha ((hs i a).trans (hi ▸ zsmul B ((f i).toFun a)))
  let D : KLinIso (finDirectSum A) (finDirectSum A) :=
    ⟨diag A c, diag A (fun i => k.inv (c i)),
      fun x => funext fun i => by
        change (A i).smul (k.inv (c i)) ((A i).smul (c i) (x i)) = x i
        rw [← (A i).mul_smul, k.mul_comm, k.mul_inv_cancel _ (hc i), (A i).one_smul],
      fun x => funext fun i => by
        change (A i).smul (c i) ((A i).smul (k.inv (c i)) (x i)) = x i
        rw [← (A i).mul_smul, k.mul_inv_cancel _ (hc i), (A i).one_smul]⟩
  have h : ∀ x, sumMapFun g x = sumMapFun f (D.toLin.toFun x) := by
    intro x
    unfold sumMapFun
    congr 1
    funext i
    change (g i).toFun (x i) = (f i).toFun ((A i).smul (c i) (x i))
    rw [(f i).map_smul]
    exact hs i (x i)
  have h' : ∀ x, sumMapFun f x = sumMapFun g (D.invLin.toFun x) := by
    intro x
    rw [h, D.right_inv]
  refine ⟨hc, ⟨D, h, h'⟩, fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact ⟨D.toLin.toFun x, (h x).symm.trans hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨D.invLin.toFun x, (h' x).symm.trans hx⟩

lemma cokers {k : KField} {X : Type} {B : KVec k} {F G : X → B.Carrier}
    (h : ∀ b, InImage F b ↔ InImage G b) :
    Nonempty (Coker F ≃ Coker G) ∧
    (∀ (Q1 Q2 : KVec k) (C1 : UnivCoker F Q1) (C2 : UnivCoker G Q2),
      ∃ u : KLinIso Q1 Q2,
        (∀ b, u.toLin.toFun (C1.proj.toFun b) = C2.proj.toFun b) ∧
        (∀ b, u.invLin.toFun (C2.proj.toFun b) = C1.proj.toFun b)) := by
  constructor
  · refine ⟨⟨Quot.lift (Quot.mk _) (fun a b hab => Quot.sound ((h _).mp hab)),
      Quot.lift (Quot.mk _) (fun a b hab => Quot.sound ((h _).mpr hab)), ?_, ?_⟩⟩
    · intro q
      induction q using Quot.ind with | mk a => rfl
    · intro q
      induction q using Quot.ind with | mk a => rfl
  · intro Q1 Q2 C1 C2
    have h2 : ∀ x, C2.proj.toFun (F x) = Q2.zero := by
      intro x
      obtain ⟨y, hy⟩ := (h (F x)).mp ⟨x, rfl⟩
      rw [← hy, C2.comp_zero]
    have h1 : ∀ x, C1.proj.toFun (G x) = Q1.zero := by
      intro x
      obtain ⟨y, hy⟩ := (h (G x)).mpr ⟨x, rfl⟩
      rw [← hy, C1.comp_zero]
    let u := C1.desc Q2 C2.proj h2
    let v := C2.desc Q1 C1.proj h1
    have hu := C1.desc_comp Q2 C2.proj h2
    have hv := C2.desc_comp Q1 C1.proj h1
    refine ⟨⟨u, v, C1.uniq Q1 (comp v u) (ident Q1) ?_, C2.uniq Q2 (comp u v) (ident Q2) ?_⟩, hu, hv⟩
    · intro b
      change v.toFun (u.toFun (C1.proj.toFun b)) = C1.proj.toFun b
      rw [hu, hv]
    · intro b
      change u.toFun (v.toFun (C2.proj.toFun b)) = C2.proj.toFun b
      rw [hv, hu]

abbrev qfield : KField where
  Carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  zero_ne_one := zero_ne_one
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h

abbrev qvec (V : Type) [AddCommGroup V] [Module ℚ V] : KVec qfield where
  Carrier := V
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  one_smul := one_smul ℚ
  mul_smul := mul_smul
  smul_add := smul_add
  add_smul := add_smul

def qlin {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
    (f : V →ₗ[ℚ] W) : KLin (qvec V) (qvec W) :=
  ⟨f, f.map_zero, f.map_add, f.map_smul⟩

def qi : KLin (qvec ℚ) (qvec ℚ) := qlin LinearMap.id
def qm (c : ℚ) : KLin (qvec ℚ) (qvec ℚ) := qlin (c • LinearMap.id)
def ql : KLin (qvec ℚ) (qvec (ℚ × ℚ)) :=
  ⟨fun x => (x, 0), rfl, fun x y => by change (x+y, (0:ℚ)) = (x+y, 0+0); simp,
    fun c x => by change (c*x, (0:ℚ)) = (c*x, c*0); simp⟩
def qr : KLin (qvec ℚ) (qvec (ℚ × ℚ)) :=
  ⟨fun x => (0, x), rfl, fun x y => by change ((0:ℚ), x+y) = (0+0, x+y); simp,
    fun c x => by change ((0:ℚ), c*x) = (c*0, c*x); simp⟩

end OMA.P_mo_331927
open OMA.P_mo_331927

theorem OMA.solution : type_of% @OMA.S_mo_331927.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k A A' B B' phi psi f hn
    obtain ⟨a, ha⟩ := hn
    refine ⟨phi.toLin.toFun a, ?_⟩
    rw [phi.left_inv]
    intro h
    apply ha
    rw [← psi.left_inv (f.toFun a), h, psi.invLin.map_zero]
  · intro k r A B f g c hn hs
    exact scale f g c hn hs
  · intro k r A B f g c hn hs
    exact cokers (scale f g c hn hs).2.2
  · let A : Fin 2 → KVec qfield := fun _ => qvec ℚ
    have hn : ∀ i : Fin 2, IsNonZeroLin (qm 2 : KLin (A i) (qvec ℚ)) := by
      intro i
      refine ⟨1, ?_⟩
      change (2:ℚ) * 1 ≠ 0
      norm_num
    have hs : ∀ i : Fin 2, IsScalarMulLin (2 : ℚ) (qi : KLin (A i) (qvec ℚ)) (qm 2) := by
      intro i a
      rfl
    refine ⟨qfield, A, qvec ℚ, fun _ => qi, fun _ => qm 2, fun _ => 2, 1,
      hn, hs, ⟨fun _ => 1, ?_⟩, ?_, ⟨1, rfl⟩, ⟨1, rfl⟩,
      (scale (fun _ => qi) (fun _ => qm 2) (fun _ => 2) hn hs).2.2⟩
    · change (2:ℚ)*1 + (2*1+0) ≠ 1+(1+0)
      norm_num
    · change (1:ℚ) ≠ 0
      norm_num
  · refine ⟨qfield, fun _ => qvec ℚ, qvec ℚ, fun _ => qi, fun _ => qm 0, fun _ => 0, 1,
      fun _ a => by change (0:ℚ)*a = 0*a; rfl, rfl, ⟨fun i => if i.val = 0 then 1 else 0, ?_⟩, ?_⟩
    · change (1:ℚ) + (0+0) = 1
      norm_num
    · rintro ⟨x, hx⟩
      change (0:ℚ)*x 0 + (0*x 1+0) = 1 at hx
      norm_num at hx
  · refine ⟨qfield, qvec ℚ, qvec (ℚ × ℚ), ql, qr, (0, 1),
      fun a b h => congrArg Prod.fst h, fun a b h => congrArg Prod.snd h,
      ⟨1, ?_⟩, ⟨1, ?_⟩, ?_, ⟨1, rfl⟩, ?_⟩
    · intro h
      have h' : (1:ℚ) = 0 := congrArg Prod.fst h
      norm_num at h'
    · intro h
      have h' : (1:ℚ) = 0 := congrArg Prod.snd h
      norm_num at h'
    · intro c h
      have h' : (1:ℚ) = c * 0 := congrArg Prod.snd (h 1)
      norm_num at h'
    · rintro ⟨x, hx⟩
      have h' : (0:ℚ) = 1 := congrArg Prod.snd hx
      norm_num at h'
