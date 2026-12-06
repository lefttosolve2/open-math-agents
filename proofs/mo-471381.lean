import OMAStatements.S_mo_471381
import Mathlib
open CategoryTheory OMA.S_mo_471381
private abbrev X3 := Fin 3
private abbrev X4 := Fin 4
private def v : X4 → X3 := ![0,1,1,2]
private def Q : X4 ⥤ X3 := (show Monotone v by decide).functor
private abbrev P := 𝟭 X3
private theorem pc {x y : X3} (f : x ⟶ y) : Cart P f := by
  intro z g h _; exact ⟨h, ⟨rfl, Subsingleton.elim ..⟩, fun _ _ => Subsingleton.elim ..⟩
private theorem po {x y : X3} (f : x ⟶ y) : Cocart P f := by
  intro z g h _; exact ⟨h, ⟨rfl, Subsingleton.elim ..⟩, fun _ _ => Subsingleton.elim ..⟩
private theorem qc {x y : X4} (f : x ⟶ y) (H : ∀ z, z ≤ y → v z ≤ v x → z ≤ x) : Cart Q f := by
  intro z g h _; exact ⟨homOfLE (H z g.le h.le), ⟨Subsingleton.elim .., Subsingleton.elim ..⟩, fun _ _ => Subsingleton.elim ..⟩
private theorem qo {x y : X4} (f : x ⟶ y) (H : ∀ z, x ≤ z → v y ≤ v z → y ≤ z) : Cocart Q f := by
  intro z g h _; exact ⟨homOfLE (H z g.le h.le), ⟨Subsingleton.elim .., Subsingleton.elim ..⟩, fun _ _ => Subsingleton.elim ..⟩
private def S : Sq P Q where
  base := (Functor.const _).obj 2
  top := (Functor.const _).obj 3
  comm := rfl
  cart := fun _ _ => qc _ (fun _ h _ => h)
  cocart := fun _ _ => qo _ (fun _ h _ => h)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471381.main) := by
  intro H
  have F : Fib Q := by
    intro y b h
    have T : ∀ (y : X4) (b : X3), b ≤ v y → ∃ x, v x = b ∧ x ≤ y ∧ ∀ z, z ≤ y → v z ≤ v x → z ≤ x := by decide
    obtain ⟨x,e,l,w⟩ := T y b h.le
    exact ⟨x,e,homOfLE l,Subsingleton.elim ..,qc _ w⟩
  have O : OpFib Q := by
    intro x b h
    have T : ∀ (x : X4) (b : X3), v x ≤ b → ∃ y, v y = b ∧ x ≤ y ∧ ∀ z, x ≤ z → v y ≤ v z → y ≤ z := by decide
    obtain ⟨y,e,l,w⟩ := T x b h.le
    exact ⟨y,e,homOfLE l,Subsingleton.elim ..,qo _ w⟩
  have HP : Fib P := by
    intro y b h
    exact ⟨b, rfl, h, Subsingleton.elim .., pc h⟩
  have HO : OpFib P := by
    intro x b h
    exact ⟨b, rfl, h, Subsingleton.elim .., po h⟩
  have K := (H (E := X3) (A := X3) (D := X4) (B := X3) P Q HP HO F O).1
  let a : P ⟶ S.base := { app := fun i => homOfLE ((show ∀ j : X3, j ≤ 2 by decide) i) }
  obtain ⟨s,e,_⟩ := K S P a
  have V (i : X3) : v (s.top.obj i) = i := (Functor.congr_obj s.comm i).trans (Functor.congr_obj e i)
  let f : (0 : X3) ⟶ 1 := homOfLE (by decide)
  let g : (1 : X3) ⟶ 2 := homOfLE (by decide)
  have A := s.cocart f (po f)
  have B := s.cart g (pc g)
  have l : s.top.obj 0 ≤ 1 := (show ∀ i : Fin 4, v i = 0 → i ≤ 1 by decide) _ (V 0)
  have r : 2 ≤ s.top.obj 2 := (show ∀ i : Fin 4, v i = 2 → 2 ≤ i by decide) _ (V 2)
  obtain ⟨k,_,_⟩ := A 1 (homOfLE l) (homOfLE (show v (s.top.obj 1) ≤ v 1 by rw [V]; decide)) (Subsingleton.elim ..)
  obtain ⟨j,_,_⟩ := B 2 (homOfLE r) (homOfLE (show v 2 ≤ v (s.top.obj 1) by rw [V]; decide)) (Subsingleton.elim ..)
  exact (by decide : ¬ (2 : Fin 4) ≤ 1) (j.le.trans k.le)
