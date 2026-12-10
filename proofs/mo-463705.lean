import OMAStatements.S_mo_463705
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace OMA.Aux463705
open OMA.S_mo_463705

lemma neg_zero' (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rwa [A.add_zero] at h

lemma abSub_zero (A : AbGroup) (y : A.Carrier) : abSub A y A.zero = y := by
  simp only [abSub, neg_zero', A.add_zero]

lemma ff0 (x y : (finFreeAb 0).Carrier) : x = y := funext fun i => Fin.elim0 i

def idH (A : AbGroup) : AbHom A A := ⟨id, fun _ _ => rfl, rfl, fun _ => rfl⟩

def inlH (A B : AbGroup) : AbHom A (abProd A B) where
  toFun a := (a, B.zero)
  map_add x y := Prod.ext rfl (B.zero_add B.zero).symm
  map_zero := rfl
  map_neg x := Prod.ext rfl (neg_zero' B).symm

def inrH (A B : AbGroup) : AbHom B (abProd A B) where
  toFun b := (A.zero, b)
  map_add x y := Prod.ext (A.zero_add A.zero).symm rfl
  map_zero := rfl
  map_neg x := Prod.ext (neg_zero' A).symm rfl

def fstH (A B : AbGroup) : AbHom (abProd A B) A := ⟨Prod.fst, fun _ _ => rfl, rfl, fun _ => rfl⟩
def sndH (A B : AbGroup) : AbHom (abProd A B) B := ⟨Prod.snd, fun _ _ => rfl, rfl, fun _ => rfl⟩

def zeroCM (X Y : ChainComplex) : ChainMap X Y where
  f n := zeroAbHom _ _
  comm n x := (Y.d n).map_zero

abbrev F1 := freeComplex 1
abbrev F0 := freeComplex 0

def P1 : ChainComplex := homotopyPushout (zeroCM F1 F1) (zeroCM F1 F0)
def P2 : ChainComplex := homotopyPushout (zeroCM sphere1Complex F1) (zeroCM sphere1Complex F0)

lemma z1 (y : (finFreeAb 1).Carrier) : (finFreeAb 1).add (finFreeAb 1).zero (finFreeAb 1).zero = (finFreeAb 1).zero := by
  funext j; simp [finFreeAb]

lemma n1 : (finFreeAb 1).neg (finFreeAb 1).zero = (finFreeAb 1).zero := neg_zero' _

def i1 : ChainMap sphere1Complex P1 where
  f n := match n with
    | 0 => inlH (finFreeAb 1) (finFreeAb 0)
    | 1 => inrH (abProd (finFreeAb 0) (finFreeAb 0)) (finFreeAb 1)
    | _ + 2 => zeroAbHom _ _
  comm n x := by
    rcases n with _ | _ | k
    · apply Prod.ext
      · funext j; simp [F1, F0, id_eq, P1, homotopyPushout, zeroCM, zeroAbHom, freeComplex, finFreeAb, inrH, inlH, sphere1Complex]
      · exact ff0 _ _
    · exact ((P1.d 1).map_zero)
    · exact Prod.ext (Prod.ext (ff0 _ _) (ff0 _ _)) (ff0 _ _)

def r1 : ChainMap P1 sphere1Complex where
  f n := match n with
    | 0 => fstH (finFreeAb 1) (finFreeAb 0)
    | 1 => sndH (abProd (finFreeAb 0) (finFreeAb 0)) (finFreeAb 1)
    | _ + 2 => zeroAbHom _ _
  comm n x := by
    rcases n with _ | _ | k
    · funext j; simp [F1, F0, id_eq, P1, homotopyPushout, zeroCM, zeroAbHom, freeComplex, finFreeAb, fstH, sndH, sphere1Complex]
    · funext j; simp [F1, F0, id_eq, P1, homotopyPushout, zeroCM, zeroAbHom, freeComplex, finFreeAb, fstH, sndH, sphere1Complex]
    · exact ff0 _ _

def i2 : ChainMap sphere2Complex P2 where
  f n := match n with
    | 0 => inlH (finFreeAb 1) (finFreeAb 0)
    | 1 => zeroAbHom _ _
    | 2 => inrH (abProd (finFreeAb 0) (finFreeAb 0)) (finFreeAb 1)
    | _ + 3 => zeroAbHom _ _
  comm n x := by
    rcases n with _ | _ | _ | k
    · exact ((P2.d 0).map_zero)
    · apply Prod.ext
      · exact Prod.ext (ff0 _ _) (ff0 _ _)
      · funext j; simp [F1, F0, id_eq, P2, homotopyPushout, zeroCM, zeroAbHom, freeComplex, finFreeAb, inrH, inlH, sphere1Complex, sphere2Complex, abProd]
    · exact ((P2.d 2).map_zero)
    · exact Prod.ext (Prod.ext (ff0 _ _) (ff0 _ _)) (ff0 _ _)

def r2 : ChainMap P2 sphere2Complex where
  f n := match n with
    | 0 => fstH (finFreeAb 1) (finFreeAb 0)
    | 1 => zeroAbHom _ _
    | 2 => sndH (abProd (finFreeAb 0) (finFreeAb 0)) (finFreeAb 1)
    | _ + 3 => zeroAbHom _ _
  comm n x := by
    rcases n with _ | _ | _ | k
    · funext j; simp [F1, F0, id_eq, P2, homotopyPushout, zeroCM, zeroAbHom, freeComplex, finFreeAb, fstH, sndH, sphere2Complex]
    · exact ff0 _ _
    · funext j; simp [F1, F0, id_eq, P2, homotopyPushout, zeroCM, zeroAbHom, freeComplex, finFreeAb, fstH, sndH, sphere1Complex, sphere2Complex]
    · exact ff0 _ _

lemma s1_closure : InPushoutClosure sphere1Complex := by
  refine InPushoutClosure.retract i1 r1 ?_ ?_
  · exact InPushoutClosure.pushout _ _ (.free 1) (.free 1) (.free 0)
  · intro n y
    rcases n with _ | _ | k
    · rfl
    · rfl
    · exact ff0 _ _

lemma s2_closure : InPushoutClosure sphere2Complex := by
  refine InPushoutClosure.retract i2 r2 ?_ ?_
  · exact InPushoutClosure.pushout _ _ s1_closure (.free 1) (.free 0)
  · intro n y
    rcases n with _ | _ | _ | k
    · rfl
    · exact ff0 _ _
    · rfl
    · exact ff0 _ _

def C11 : ChainComplex := coequalizerComplex 1 1 id id

lemma C11_d0 (x : (C11.obj 1).Carrier) : (C11.d 0).toFun x = (C11.obj 0).zero := by
  funext u
  simp [C11, coequalizerComplex, intFinSum, finFreeAb]

def phi3 : ChainMap C11 sphere1Complex where
  f n := match n with
    | 0 => idH (finFreeAb 1)
    | 1 => idH (finFreeAb 1)
    | _ + 2 => zeroAbHom _ _
  comm n x := by
    rcases n with _ | _ | k
    · exact (C11_d0 x).symm
    · rfl
    · exact ff0 _ _

lemma phi3_qiso : IsQuasiIso phi3 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨u, hu⟩
    refine ⟨(C11.obj 1).zero, ?_⟩
    rw [(C11.d 0).map_zero]
    exact hu
  · intro y
    refine ⟨y, (sphere1Complex.obj 1).zero, ?_⟩
    funext j; show (0 : ℤ) = y j + -(y j); omega
  · intro n
    rcases n with _ | k
    · refine ⟨?_, ?_⟩
      · rintro x hx ⟨u, hu⟩
        exact ⟨(C11.obj 2).zero, hu⟩
      · intro y hy
        refine ⟨y, (sphere1Complex.obj 2).zero, C11_d0 y, ?_⟩
        funext j; show (0 : ℤ) = y j + -(y j); omega
    · refine ⟨fun x _ _ => ⟨(C11.obj (k + 3)).zero, ff0 _ _⟩, fun y _ => ⟨(C11.obj (k + 2)).zero,
        (sphere1Complex.obj (k + 3)).zero, (C11.d (k + 1)).map_zero, ff0 _ _⟩⟩

end OMA.Aux463705

open OMA.S_mo_463705 OMA.Aux463705 in
/-- Coequalizers of free spaces have zero chain groups above degree 1, so quasi-isomorphic complexes have no higher homology, excluding S²; S¹ and S² are retracts of explicit homotopy pushouts with zero maps, and S¹ is quasi-isomorphic to the coequalizer of id,id : 1 ⇉ 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_463705.main := by
  have p1 : ∀ (v e : Nat) (s t : Fin e → Fin v) (X : ChainComplex)
      (phi : ChainMap (coequalizerComplex v e s t) X),
      IsQuasiIso phi →
      ∀ (k : Nat) (y : (X.obj (k + 2)).Carrier),
        (X.d (k + 1)).toFun y = (X.obj (k + 1)).zero →
        ∃ u : (X.obj (k + 3)).Carrier, (X.d (k + 2)).toFun u = y := by
    intro v e s t X phi hq k y hy
    obtain ⟨_, _, h⟩ := hq
    obtain ⟨x, u, _, hu⟩ := (h (k + 1)).2 y hy
    have hx : x = ((coequalizerComplex v e s t).obj (k + 2)).zero := ff0 _ _
    rw [hx, (phi.f (k + 1 + 1)).map_zero, abSub_zero] at hu
    exact ⟨u, hu⟩
  refine ⟨p1, ⟨s2_closure, fun v e s t phi hq => ?_, fun v e s t psi hq => ?_⟩,
    ⟨s1_closure, 1, 1, id, id, phi3, phi3_qiso⟩⟩
  · obtain ⟨u, hu⟩ := p1 v e s t sphere2Complex phi hq 0 (fun _ => 1) rfl
    have := congrFun hu 0
    simp [sphere2Complex, zeroAbHom, finFreeAb] at this
  · obtain ⟨_, _, h⟩ := hq
    obtain ⟨w, hw⟩ := (h 1).1 (fun _ => 1) rfl ⟨((coequalizerComplex v e s t).obj 3).zero, ff0 _ _⟩
    have := congrFun hw 0
    simp [sphere2Complex, zeroAbHom, finFreeAb] at this
