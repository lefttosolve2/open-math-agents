import OMAStatements.S_mo_137246
import Mathlib
open OMA.S_mo_137246
open OMA.S_mo_137246.PlaneCircuit
private def tour {α : Type} (s : α → α) (x : α) : Nat → List α
  | 0 => []
  | n+1 => x :: tour s (s x) n
private def rl (d : Dart 3) : Dart 3 :=
  (d.1 + (if d.2.val < 2 then 1 else 2), 3 - d.2)
private def step {v : Nat} (r : Dart v → Dart v) (a : Fin 4) := fun d => turn (r d) a
private def pm (i s : Nat) (inv : Bool) :=
  if i = 0 then (if s = 0 then 1 else if s = 1 then 0 else 2) else
  if i = 1 then (if s = 1 then 2 else if s = 2 then 1 else 0) else
  (s + (if inv then 2 else 1)) % 3
private def small : PlaneCircuit 3 := ⟨rl, fun F =>
  if F.val = 0 then tour (step rl 1) (0,0) 3 else
  if F.val = 1 then tour (step rl 1) (0,2) 3 else
  tour (step rl 1) (Fin.ofNat 3 (F.val-2),1) 2,
  tour (step rl 2) (0,0) 6⟩
private def rk (d : Dart 9) : Dart 9 :=
  let i := d.1.val % 3
  let s := d.1.val / 3
  let j := (i + (if d.2.val < 2 then 1 else 2)) % 3
  let t := if d.2 = 1 then pm i s false else if d.2 = 2 then pm j s true else s
  (Fin.ofNat 9 (3*t+j), 3-d.2)
private def large : PlaneCircuit 9 := ⟨rk, fun F =>
  if F.val < 6 then tour (step rk 1)
    (Fin.ofNat 9 (3*(F.val%3)), if F.val < 3 then 0 else 2) 3 else
  let (x,n) := ([(0,4),(6,2),(4,4),(1,2),(2,6)] : List (Nat × Nat))[F.val-6]!
  tour (step rk 1) (Fin.ofNat 9 x,1) n,
  tour (step rk 2) (0,0) 18⟩
private def projMap : DartMap 9 3 := ⟨fun x => Fin.ofNat 3 x.val, Prod.snd⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137246.main) := by
  intro h
  have hK : large.IsPlaneEuler := by
    unfold IsPlaneEuler listsAllDarts follows edgeOnFace
    simp only [Prod.forall]
    by_contra h_c; push_neg at h_c
    tauto
  have hL : small.IsPlaneEuler := by
    unfold IsPlaneEuler listsAllDarts follows edgeOnFace
    simp only [Prod.forall]
    by_contra h_c; push_neg at h_c
    tauto
  have q := h large small hK hL 3 rfl projMap
    (by unfold DartMap.IsHom; simp only [Prod.forall]; decide)
    (by unfold Function.Surjective; decide)
    (by unfold DartMap.repeatsCircuit; decide)
    2 2 2 6 (by decide) (by decide) (by decide) (by decide)
  have hn : ¬ fourCommonVertices large := by unfold fourCommonVertices; decide
  exact hn q
