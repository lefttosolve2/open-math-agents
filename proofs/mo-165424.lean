import OMAStatements.S_mo_165424
import Mathlib.Tactic

open OMA.S_mo_165424

namespace OMA.P_mo_165424

theorem extFiber {I : Interval} {B C : PtSpace} {j : PtMap B C}
    {u v : Hofib I j} (hv : u.val = v.val) (hp : u.path = v.path) : u = v := by
  cases u
  cases v
  dsimp only at hv hp
  subst hv
  subst hp
  rfl

theorem criterion (I : Interval) (A B C A' B' C' : PtSpace)
    (i : PtMap A B) (j : PtMap B C) (i' : PtMap A' B') (j' : PtMap B' C')
    (H : Nullhomotopy I i j) (H' : Nullhomotopy I i' j')
    (L : SequenceLadder i j i' j') :
    (∀ a, (hofibMap I L.f1 L.f2 L.comm_right).toFun (comparisonMap I i j H a) =
      comparisonMap I i' j' H' (L.f0.toFun a)) ↔
    (∀ a t, L.f2.toFun (H.hom a t) = H'.hom (L.f0.toFun a) t) := by
  constructor
  · intro h a t
    exact congrArg (fun x : Hofib I j' => x.path t) (h a)
  · intro h a
    exact extFiber (L.comm_left a) (funext (h a))

theorem initial_eq (D : ZeroCat) (X Y : D.Obj) (h : X = D.zero)
    (f : D.Hom X Y) : HEq f (D.fromZero Y) := by
  subst X
  exact heq_of_eq (D.unique_fromZero f)

def P : PtSpace := ⟨Bool, false⟩

def I3 : Interval := ⟨Fin 3, 0, 2⟩

def ident : PtMap P P := ⟨fun x => x, rfl⟩

def ladder : SequenceLadder ident ident ident ident :=
  ⟨ident, ident, ident, fun _ => rfl, fun _ => rfl⟩

def contraction : Contraction I3 P where
  hom d (t : Fin 3) := if t = (2 : Fin 3) then d else false
  at_t0 d := by change (if (0 : Fin 3) = 2 then d else false) = false; rfl
  at_t1 d := by change (if (2 : Fin 3) = 2 then d else false) = d; simp

def factorization : GoodwillieFactorization I3 ident ident :=
  ⟨P, ident, ident, contraction, fun _ => rfl⟩

def goodLadder : GoodwillieLadder ladder factorization factorization :=
  ⟨ident, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

def alternate : Nullhomotopy I3 ident ident where
  hom a (t : Fin 3) := if t = (1 : Fin 3) then true else if t = (2 : Fin 3) then a else false
  at_t0 a := by
    change (if (0 : Fin 3) = 1 then true else if (0 : Fin 3) = 2 then a else false) = false
    rfl
  at_t1 a := by
    change (if (2 : Fin 3) = 1 then true else if (2 : Fin 3) = 2 then a else false) = a
    rfl

end OMA.P_mo_165424

open OMA.P_mo_165424

theorem OMA.solution : type_of% @OMA.S_mo_165424.main := by
  refine ⟨criterion, ?_, ?_, ?_⟩
  · intro I A B C A' B' C' i j i' j' L G G' gl
    have h : ∀ a t, L.f2.toFun (G.nullhomotopy.hom a t) =
        G'.nullhomotopy.hom (L.f0.toFun a) t := by
      intro a t
      change L.f2.toFun (G.k.toFun (G.contr.hom (G.q.toFun a) t)) =
        G'.k.toFun (G'.contr.hom (G'.q.toFun (L.f0.toFun a)) t)
      rw [GoodwillieLadder.comm_k gl, GoodwillieLadder.comm_contr gl, GoodwillieLadder.comm_q gl]
    exact ⟨h, (criterion I A B C A' B' C' i j i' j' _ _ L).mpr h⟩
  · intro C D F X
    exact initial_eq D (F.obj C.zero) (F.obj X) F.map_zero (F.map (C.fromZero X))
  · refine ⟨I3, P, P, P, P, P, P, ident, ident, ident, ident,
      ladder, factorization, factorization, goodLadder,
      comparisonMap I3 ident ident factorization.nullhomotopy false,
      comparisonMap I3 ident ident factorization.nullhomotopy true,
      alternate, false, ?_, ?_, ?_, ?_⟩
    · change (0 : Fin 3) ≠ 2
      decide
    · intro h
      have he : false = true := congrArg (fun x : Hofib I3 ident => x.val) h
      cases he
    · exact (criterion I3 P P P P P P ident ident ident ident _ _ ladder).mpr
        (fun _ _ => rfl)
    · intro h
      have he : false = true := congrArg (fun x : Hofib I3 ident =>
        x.path (1 : Fin 3)) h
      cases he
