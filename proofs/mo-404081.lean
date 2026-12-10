import OMAStatements.S_mo_404081
import Mathlib

-- Problem: mo-404081
-- Upstream: https://mathoverflow.net/questions/404081
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_404081
open OMA.S_mo_404081

instance grp (G : AbGroup) : AddCommGroup G.Carrier := by
  letI : Add G.Carrier := ⟨G.add⟩
  letI : Zero G.Carrier := ⟨G.zero⟩
  letI : Neg G.Carrier := ⟨G.neg⟩
  letI : AddGroup G.Carrier := AddGroup.ofLeftAxioms G.add_assoc G.zero_add
    (fun x => (G.add_comm (G.neg x) x).trans (G.add_neg x))
  exact { add_comm := G.add_comm }

def hom (G H : AbGroup) (f : AbHom G H) : G.Carrier →+ H.Carrier where
  toFun := f.toFun
  map_add' := f.map_add
  map_zero' := f.map_zero

def subHom {G H : AbGroup} (f g : AbHom G H) : AbHom G H where
  toFun x := abSub H (f.toFun x) (g.toFun x)
  map_add x y := by
    change (hom G H f) (x + y) - (hom G H g) (x + y) =
      ((hom G H f) x - (hom G H g) x) + ((hom G H f) y - (hom G H g) y)
    rw [map_add, map_add]
    abel
  map_zero := by
    change (hom G H f) 0 - (hom G H g) 0 = 0
    simp
  map_neg x := by
    change (hom G H f) (-x) - (hom G H g) (-x) = -((hom G H f) x - (hom G H g) x)
    rw [map_neg, map_neg]
    abel

def compHom {G H J : AbGroup} (f : AbHom H J) (g : AbHom G H) : AbHom G J where
  toFun x := f.toFun (g.toFun x)
  map_add x y := by rw [g.map_add, f.map_add]
  map_zero := by rw [g.map_zero, f.map_zero]
  map_neg x := by rw [g.map_neg, f.map_neg]

def pairHom {G H J : AbGroup} (f : AbHom G H) (g : AbHom G J) : AbHom G (abProd H J) where
  toFun x := (f.toFun x, g.toFun x)
  map_add x y := Prod.ext (f.map_add x y) (g.map_add x y)
  map_zero := Prod.ext f.map_zero g.map_zero
  map_neg x := Prod.ext (f.map_neg x) (g.map_neg x)

def zHom (G H : AbGroup) : AbHom G H where
  toFun := fun _ => H.zero
  map_add := fun _ _ => (H.zero_add _).symm
  map_zero := rfl
  map_neg := fun _ => by
    change (0 : H.Carrier) = -0
    simp

section General
variable {Y Z Y' Z' : ChainComplex} (g : ChainMap Y Z) (g' : ChainMap Y' Z')
  (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
  (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta))
  (delta : ChainMap (homotopyFiber g) (homotopyFiber g'))
  (tau : ChainHomotopy (compChainMap (fiberProj g') delta) (compChainMap beta (fiberProj g)))

theorem loopCycle (n : Int) (x : ((homotopyFiber g).obj (n + 1)).Carrier) :
    (Z'.obj (n + 1)).add
      ((Z'.d (n + 1)).toFun ((pastedLoop g g' beta gamma sigma delta tau (n + 1)).toFun x))
      ((pastedLoop g g' beta gamma sigma delta tau n).toFun (((homotopyFiber g).d n).toFun x)) =
    (Z'.obj (n + 1)).zero := by
  let A := fibInducedMap g g' beta gamma sigma
  let dx := ((homotopyFiber g).d n).toFun x
  have ha := congrArg Prod.snd (A.comm n x)
  have hb := congrArg Prod.snd (delta.comm n x)
  have ht := congrArg (g'.f (n+1)).toFun (tau.eq n x)
  dsimp only [homotopyFiber, abProd, abSub, compChainMap, fiberProj] at ha hb ht
  rw [(g'.f (n+1)).map_add, (g'.f (n+1)).map_add, (g'.f (n+1)).map_neg,
    ← g'.comm] at ht
  change (g'.f (n+1)).toFun ((A.f (n+1)).toFun x).1 -
    (Z'.d (n+1)).toFun ((A.f (n+1)).toFun x).2 = ((A.f n).toFun dx).2 at ha
  change (g'.f (n+1)).toFun ((delta.f (n+1)).toFun x).1 -
    (Z'.d (n+1)).toFun ((delta.f (n+1)).toFun x).2 = ((delta.f n).toFun dx).2 at hb
  change (Z'.d (n+1)).toFun ((g'.f (n+1+1)).toFun ((tau.h (n+1)).toFun x)) +
    (g'.f (n+1)).toFun ((tau.h n).toFun dx) =
    (g'.f (n+1)).toFun ((delta.f (n+1)).toFun x).1 -
    (g'.f (n+1)).toFun ((A.f (n+1)).toFun x).1 at ht
  change (Z'.d (n+1)).toFun ((Z'.obj (n+1+1)).add ((A.f (n+1)).toFun x).2
      (abSub _ ((g'.f (n+1+1)).toFun ((tau.h (n+1)).toFun x)) ((delta.f (n+1)).toFun x).2)) +
      (((A.f n).toFun dx).2 +
       ((g'.f (n+1)).toFun ((tau.h n).toFun dx) - ((delta.f n).toFun dx).2)) = 0
  rw [(Z'.d (n+1)).map_add]
  unfold abSub
  rw [(Z'.d (n+1)).map_add, (Z'.d (n+1)).map_neg]
  change (Z'.d (n+1)).toFun ((A.f (n+1)).toFun x).2 +
      ((Z'.d (n+1)).toFun ((g'.f (n+1+1)).toFun ((tau.h (n+1)).toFun x)) -
       (Z'.d (n+1)).toFun ((delta.f (n+1)).toFun x).2) +
      (((A.f n).toFun dx).2 +
       ((g'.f (n+1)).toFun ((tau.h n).toFun dx) - ((delta.f n).toFun dx).2)) = 0
  rw [← ha, ← hb]
  calc _ = ((g'.f (n+1)).toFun ((A.f (n+1)).toFun x).1 -
      (g'.f (n+1)).toFun ((delta.f (n+1)).toFun x).1) +
      ((Z'.d (n+1)).toFun ((g'.f (n+1+1)).toFun ((tau.h (n+1)).toFun x)) +
       (g'.f (n+1)).toFun ((tau.h n).toFun dx)) := by abel
    _ = 0 := by rw [ht]; abel

theorem fromNull (H : ChainTwoHomotopy
    (pastedLoop g g' beta gamma sigma delta tau) (zeroDeg1 (homotopyFiber g) Z')) :
    ∃ (k : ChainHomotopy delta (fibInducedMap g g' beta gamma sigma)),
      Nonempty (ChainTwoHomotopy (postCompDeg1 (fiberProj g') k.h) tau.h) := by
  let A := fibInducedMap g g' beta gamma sigma
  let k : ChainHomotopy delta A :=
    { h := fun n => pairHom (tau.h n) (H.H n)
      eq := fun n x => by
        apply Prod.ext
        · exact tau.eq n x
        · let dx := ((homotopyFiber g).d n).toFun x
          have h := H.eq n x
          change (Z'.d (n+1+1)).toFun ((H.H (n+1)).toFun x) -
              (H.H n).toFun dx =
              ((A.f (n+1)).toFun x).2 +
                ((g'.f (n+1+1)).toFun ((tau.h (n+1)).toFun x) -
                  ((delta.f (n+1)).toFun x).2) - 0 at h
          change ((g'.f (n+1+1)).toFun ((tau.h (n+1)).toFun x) -
              (Z'.d (n+1+1)).toFun ((H.H (n+1)).toFun x)) +
                (H.H n).toFun dx =
              ((delta.f (n+1)).toFun x).2 - ((A.f (n+1)).toFun x).2
          calc _ = (g'.f (n+1+1)).toFun ((tau.h (n+1)).toFun x) -
              ((Z'.d (n+1+1)).toFun ((H.H (n+1)).toFun x) -
                (H.H n).toFun dx) := by abel
            _ = _ := by rw [h]; abel }
  refine ⟨k, ⟨{ H := fun _ => zHom _ _, eq := ?_ }⟩⟩
  intro n x
  change abSub _ ((Y'.d (n+1+1)).toFun (Y'.obj (n+1+1+1)).zero)
    (Y'.obj (n+1+1)).zero = abSub _ ((tau.h (n+1)).toFun x) ((tau.h (n+1)).toFun x)
  rw [(Y'.d (n+1+1)).map_zero]
  change (0 : (Y'.obj (n+1+1)).Carrier) - 0 =
    (tau.h (n+1)).toFun x - (tau.h (n+1)).toFun x
  simp

def sndHom {G H J : AbGroup} (f : AbHom G (abProd H J)) : AbHom G J where
  toFun x := (f.toFun x).2
  map_add x y := congrArg Prod.snd (f.map_add x y)
  map_zero := congrArg Prod.snd f.map_zero
  map_neg x := congrArg Prod.snd (f.map_neg x)

theorem toNull (k : ChainHomotopy delta (fibInducedMap g g' beta gamma sigma))
    (K : ChainTwoHomotopy (postCompDeg1 (fiberProj g') k.h) tau.h) :
    Nonempty (ChainTwoHomotopy
      (pastedLoop g g' beta gamma sigma delta tau) (zeroDeg1 (homotopyFiber g) Z')) := by
  refine ⟨{ H := fun n => subHom (sndHom (k.h n)) (compHom (g'.f (n+1+1)) (K.H n))
            eq := fun n x => ?_ }⟩
  let A := fibInducedMap g g' beta gamma sigma
  let dx := ((homotopyFiber g).d n).toFun x
  have hk := congrArg Prod.snd (k.eq n x)
  change ((g'.f (n+1+1)).toFun ((k.h (n+1)).toFun x).1 -
          (Z'.d (n+1+1)).toFun ((k.h (n+1)).toFun x).2) +
            ((k.h n).toFun dx).2 =
          ((delta.f (n+1)).toFun x).2 - ((A.f (n+1)).toFun x).2 at hk
  have hK := congrArg (g'.f (n+1+1)).toFun (K.eq n x)
  dsimp only [abSub, postCompDeg1, fiberProj] at hK
  rw [(g'.f (n+1+1)).map_add, (g'.f (n+1+1)).map_add,
      (g'.f (n+1+1)).map_neg, (g'.f (n+1+1)).map_neg, ← g'.comm] at hK
  change (Z'.d (n+1+1)).toFun ((g'.f (n+1+1+1)).toFun ((K.H (n+1)).toFun x)) -
        (g'.f (n+1+1)).toFun ((K.H n).toFun dx) =
        (g'.f (n+1+1)).toFun ((k.h (n+1)).toFun x).1 -
          (g'.f (n+1+1)).toFun ((tau.h (n+1)).toFun x) at hK
  change abSub _ ((Z'.d (n+1+1)).toFun
      (abSub _ ((k.h (n+1)).toFun x).2 ((g'.f (n+1+1+1)).toFun ((K.H (n+1)).toFun x))))
      (abSub _ ((k.h n).toFun dx).2 ((g'.f (n+1+1)).toFun ((K.H n).toFun dx))) =
      abSub _ ((pastedLoop g g' beta gamma sigma delta tau (n+1)).toFun x) (Z'.obj (n+1+1)).zero
  unfold abSub
  rw [(Z'.d (n+1+1)).map_add, (Z'.d (n+1+1)).map_neg]
  change ((Z'.d (n+1+1)).toFun ((k.h (n+1)).toFun x).2 -
        (Z'.d (n+1+1)).toFun ((g'.f (n+1+1+1)).toFun ((K.H (n+1)).toFun x))) -
      (((k.h n).toFun dx).2 - (g'.f (n+1+1)).toFun ((K.H n).toFun dx)) =
        ((A.f (n+1)).toFun x).2 +
          ((g'.f (n+1+1)).toFun ((tau.h (n+1)).toFun x) -
            ((delta.f (n+1)).toFun x).2) - 0
  calc _ = (g'.f (n+1+1)).toFun ((k.h (n+1)).toFun x).1 -
        (((g'.f (n+1+1)).toFun ((k.h (n+1)).toFun x).1 -
          (Z'.d (n+1+1)).toFun ((k.h (n+1)).toFun x).2) + ((k.h n).toFun dx).2) -
        ((Z'.d (n+1+1)).toFun ((g'.f (n+1+1+1)).toFun ((K.H (n+1)).toFun x)) -
          (g'.f (n+1+1)).toFun ((K.H n).toFun dx)) := by abel
    _ = _ := by rw [hk, hK]; abel

end General
end OMA.Aux_mo_404081

namespace OMA.Aux_mo_404081
open OMA.S_mo_404081

abbrev intG : AbGroup where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_neg := add_neg_cancel
  add_comm := add_comm

abbrev I : ChainComplex where
  obj := fun _ => intG
  d := fun _ => zHom _ _
  d_sq := fun _ _ => rfl

def idHom (G : AbGroup) : AbHom G G where
  toFun := id
  map_add := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl

def zeroMap : ChainMap I I where
  f := fun _ => zHom _ _
  comm := fun _ _ => rfl

def idMap : ChainMap I I where
  f := fun _ => idHom _
  comm := fun _ _ => rfl

def fstHom (G H : AbGroup) : AbHom (abProd G H) G where
  toFun := Prod.fst
  map_add := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl

def witnessSigma (q : ChainMap I I) :
    ChainHomotopy (compChainMap zeroMap zeroMap) (compChainMap q zeroMap) where
  h := fun _ => zHom _ _
  eq := fun n x => by
    change intG.zero = abSub intG intG.zero ((q.f (n+1)).toFun intG.zero)
    rw [(q.f (n+1)).map_zero]
    rfl

def witnessDelta (q : ChainMap I I) :
    ChainMap (homotopyFiber zeroMap) (homotopyFiber q) where
  f := fun _ => pairHom (zHom _ _) (fstHom _ _)
  comm := fun n x => by
    apply Prod.ext
    · rfl
    · change abSub intG ((q.f (n+1)).toFun intG.zero) intG.zero = intG.zero
      rw [(q.f (n+1)).map_zero]
      rfl

def witnessTau (q : ChainMap I I) (h : AbHom (abProd intG intG) intG) :
    ChainHomotopy (compChainMap (fiberProj q) (witnessDelta q))
      (compChainMap zeroMap (fiberProj zeroMap)) where
  h := fun _ => h
  eq := fun n x => by
    change intG.add intG.zero (h.toFun (intG.zero, intG.zero)) = intG.zero
    have hz := h.map_zero
    change h.toFun (intG.zero, intG.zero) = intG.zero at hz
    rw [hz]
    rfl

theorem negWitness :
    let q := zeroMap
    let s := witnessSigma q
    let d := witnessDelta q
    let t := witnessTau q (zHom _ _)
    ¬ Nonempty (ChainTwoHomotopy (pastedLoop zeroMap q zeroMap zeroMap s d t)
        (zeroDeg1 (homotopyFiber zeroMap) I)) ∧
    ¬ Nonempty (ChainHomotopy d (fibInducedMap zeroMap q zeroMap zeroMap s)) := by
  dsimp only
  constructor
  · rintro ⟨H⟩
    have he := H.eq 0 ((1 : Int), (0 : Int))
    change abSub intG intG.zero ((H.H 0).toFun (intG.zero, intG.zero)) =
      abSub intG (abSub intG intG.zero (1 : Int)) intG.zero at he
    have hz := (H.H 0).map_zero
    change (H.H 0).toFun (intG.zero, intG.zero) = intG.zero at hz
    rw [hz] at he
    norm_num [abSub, intG] at he
  · rintro ⟨k⟩
    have he := congrArg Prod.snd (k.eq 0 ((1 : Int), (0 : Int)))
    change intG.add intG.zero ((k.h 0).toFun (intG.zero, intG.zero)).2 =
      abSub intG (1 : Int) intG.zero at he
    have hz := congrArg Prod.snd (k.h 0).map_zero
    change ((k.h 0).toFun (intG.zero, intG.zero)).2 = intG.zero at hz
    rw [hz] at he
    norm_num [abSub, intG] at he

theorem posWitness :
    let q := idMap
    let s := witnessSigma q
    let d := witnessDelta q
    let t := witnessTau q (fstHom _ _)
    (∃ (n : Int) (x : ((homotopyFiber zeroMap).obj n).Carrier),
      (d.f n).toFun x ≠ ((fibInducedMap zeroMap q zeroMap zeroMap s).f n).toFun x) ∧
    (∃ (n : Int) (x : ((homotopyFiber zeroMap).obj n).Carrier),
      (t.h n).toFun x ≠ (I.obj (n + 1)).zero) ∧
    Nonempty (ChainTwoHomotopy (pastedLoop zeroMap q zeroMap zeroMap s d t)
      (zeroDeg1 (homotopyFiber zeroMap) I)) ∧
    Nonempty (ChainHomotopy d (fibInducedMap zeroMap q zeroMap zeroMap s)) := by
  dsimp only
  refine ⟨⟨0, ((1 : Int), (0 : Int)), ?_⟩, ⟨0, ((1 : Int), (0 : Int)), ?_⟩, ?_, ?_⟩
  · intro h
    have he := congrArg Prod.snd h
    change (1 : Int) = 0 at he
    omega
  · change (1 : Int) ≠ 0
    omega
  · refine ⟨{ H := fun _ => zHom _ _, eq := ?_ }⟩
    intro n x
    change abSub intG intG.zero intG.zero =
      abSub intG (intG.add intG.zero (abSub intG x.1 x.1)) intG.zero
    change (0 : Int) - 0 = (0 + (x.1 - x.1)) - 0
    simp
  · have H : ChainTwoHomotopy
        (pastedLoop zeroMap idMap zeroMap zeroMap (witnessSigma idMap)
          (witnessDelta idMap) (witnessTau idMap (fstHom _ _)))
        (zeroDeg1 (homotopyFiber zeroMap) I) := by
      refine { H := fun _ => zHom _ _, eq := ?_ }
      intro n x
      change (0 : Int) - 0 = (0 + (x.1 - x.1)) - 0
      simp
    obtain ⟨k, _⟩ := fromNull zeroMap idMap zeroMap zeroMap (witnessSigma idMap)
      (witnessDelta idMap) (witnessTau idMap (fstHom _ _)) H
    exact ⟨k⟩

end OMA.Aux_mo_404081

open OMA.S_mo_404081 OMA.Aux_mo_404081 in
theorem OMA.solution : type_of% @OMA.S_mo_404081.main := by
  constructor
  · intro Y Z Y' Z' g g' beta gamma sigma delta tau
    refine ⟨loopCycle g g' beta gamma sigma delta tau, ?_⟩
    constructor
    · rintro ⟨k, ⟨K⟩⟩
      exact toNull g g' beta gamma sigma delta tau k K
    · rintro ⟨H⟩
      exact fromNull g g' beta gamma sigma delta tau H
  · constructor
    · exact ⟨I, I, I, I, zeroMap, zeroMap, zeroMap, zeroMap,
        witnessSigma zeroMap, witnessDelta zeroMap, witnessTau zeroMap (zHom _ _), negWitness⟩
    · exact ⟨I, I, I, I, zeroMap, idMap, zeroMap, zeroMap,
        witnessSigma idMap, witnessDelta idMap, witnessTau idMap (fstHom _ _), posWitness⟩
