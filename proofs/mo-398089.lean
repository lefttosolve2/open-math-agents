import OMAStatements.S_mo_398089
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace OMA.Aux398089
open OMA.S_mo_398089

lemma lift_fst' {C : SmallCat} {A B D : C.Obj} {f : C.Hom A D} {g : C.Hom B D} (pb : Pullback C f g)
    {Z W : C.Obj} (u : C.Hom Z A) (v : C.Hom Z B) (h : C.comp u f = C.comp v g) (k : C.Hom A W) :
    C.comp (pb.lift u v h) (C.comp pb.fst k) = C.comp u k := by
  rw [← C.comp_assoc, pb.lift_fst]

lemma lift_snd' {C : SmallCat} {A B D : C.Obj} {f : C.Hom A D} {g : C.Hom B D} (pb : Pullback C f g)
    {Z W : C.Obj} (u : C.Hom Z A) (v : C.Hom Z B) (h : C.comp u f = C.comp v g) (k : C.Hom B W) :
    C.comp (pb.lift u v h) (C.comp pb.snd k) = C.comp v k := by
  rw [← C.comp_assoc, pb.lift_snd]

lemma m_d0 {C : SmallCat} (E : InternalEquivRel C) {Z : C.Obj} (x : C.Hom Z E.pb.P) :
    C.comp x (C.comp E.m E.d0) = C.comp x (C.comp E.pb.fst E.d0) := by rw [E.trans_d0]

lemma m_d1 {C : SmallCat} (E : InternalEquivRel C) {Z : C.Obj} (x : C.Hom Z E.pb.P) :
    C.comp x (C.comp E.m E.d1) = C.comp x (C.comp E.pb.snd E.d1) := by rw [E.trans_d1]

lemma n_d0 {C : SmallCat} (E : InternalEquivRel C) {Z : C.Obj} (x : C.Hom Z E.X) :
    C.comp x (C.comp E.n E.d0) = x := by rw [E.refl_d0, C.comp_id]

lemma n_d1 {C : SmallCat} (E : InternalEquivRel C) {Z : C.Obj} (x : C.Hom Z E.X) :
    C.comp x (C.comp E.n E.d1) = x := by rw [E.refl_d1, C.comp_id]

lemma tau_d0 {C : SmallCat} (E : InternalEquivRel C) {Z : C.Obj} (x : C.Hom Z E.R) :
    C.comp x (C.comp E.tau E.d0) = C.comp x E.d1 := by rw [E.symm_d0]

lemma tau_d1 {C : SmallCat} (E : InternalEquivRel C) {Z : C.Obj} (x : C.Hom Z E.R) :
    C.comp x (C.comp E.tau E.d1) = C.comp x E.d0 := by rw [E.symm_d1]

def toGroupoid {C : SmallCat} (E : InternalEquivRel C) : InternalGroupoid C where
  X := E.X
  R := E.R
  d0 := E.d0
  d1 := E.d1
  n := E.n
  tau := E.tau
  pb := E.pb
  m := E.m
  g2_d0 := E.refl_d0
  g2_d1 := E.refl_d1
  g3_d0 := E.trans_d0
  g3_d1 := E.trans_d1
  g4_left h := by
    apply E.mono <;>
      simp only [C.comp_assoc, m_d0, m_d1, lift_fst', lift_snd', n_d0, n_d1, tau_d0, tau_d1,
        C.id_comp, C.comp_id, E.trans_d0, E.trans_d1, E.refl_d0, E.refl_d1, E.symm_d0, E.symm_d1]
  g4_right h := by
    apply E.mono <;>
      simp only [C.comp_assoc, m_d0, m_d1, lift_fst', lift_snd', n_d0, n_d1, tau_d0, tau_d1,
        C.id_comp, C.comp_id, E.trans_d0, E.trans_d1, E.refl_d0, E.refl_d1, E.symm_d0, E.symm_d1]
  g5_assoc u v w huv hvw hl hr := by
    apply E.mono <;>
      simp only [C.comp_assoc, m_d0, m_d1, lift_fst', lift_snd', n_d0, n_d1, tau_d0, tau_d1,
        C.id_comp, C.comp_id, E.trans_d0, E.trans_d1, E.refl_d0, E.refl_d1, E.symm_d0, E.symm_d1]
  g6_d0 := E.symm_d0
  g6_d1 := E.symm_d1
  g7_right h := by
    apply E.mono <;>
      simp only [C.comp_assoc, m_d0, m_d1, lift_fst', lift_snd', n_d0, n_d1, tau_d0, tau_d1,
        C.id_comp, C.comp_id, E.trans_d0, E.trans_d1, E.refl_d0, E.refl_d1, E.symm_d0, E.symm_d1]
  g7_left h := by
    apply E.mono <;>
      simp only [C.comp_assoc, m_d0, m_d1, lift_fst', lift_snd', n_d0, n_d1, tau_d0, tau_d1,
        C.id_comp, C.comp_id, E.trans_d0, E.trans_d1, E.refl_d0, E.refl_d1, E.symm_d0, E.symm_d1]

end OMA.Aux398089

open OMA.S_mo_398089 OMA.Aux398089 in
/-- All groupoid axioms and uniqueness statements follow from joint monicity of (d0, d1) by comparing both projections; in Set the relation is an equivalence so the quotient kernel pair is hit; bz2 has two loops on one point. -/
theorem OMA.solution : type_of% @OMA.S_mo_398089.main := by
  refine ⟨fun C E => ⟨toGroupoid E, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩,
    fun C E Z a u h0 h1 => ?_, fun E => ⟨?_, ?_⟩, mod2EquivRel.mono, ?_⟩
  · apply E.mono
    · rw [h0, C.comp_assoc, E.refl_d0, C.comp_id]
    · rw [h1, C.comp_assoc, E.refl_d1, C.comp_id]
  · intro r₁ r₂ h
    have h' := congrArg Subtype.val h
    replace h' : E.d0 r₁ = E.d0 r₂ ∧ E.d1 r₁ = E.d1 r₂ := ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
    have := @E.mono PUnit (fun _ => r₁) (fun _ => r₂) (funext fun _ => h'.1) (funext fun _ => h'.2)
    exact congrFun this PUnit.unit
  · rintro ⟨⟨x, y⟩, hxy⟩
    let Rel : E.X → E.X → Prop := fun a b => ∃ r : E.R, E.d0 r = a ∧ E.d1 r = b
    have hEq : Equivalence Rel := by
      refine ⟨fun a => ⟨E.n a, congrFun E.refl_d0 a, congrFun E.refl_d1 a⟩, ?_, ?_⟩
      · rintro a b ⟨r, h0, h1⟩
        exact ⟨E.tau r, (congrFun E.symm_d0 r).trans h1, (congrFun E.symm_d1 r).trans h0⟩
      · rintro a b c ⟨r, h0, h1⟩ ⟨s, g0, g1⟩
        have hc : setCat.comp (fun _ : PUnit => r) E.d1 = setCat.comp (fun _ : PUnit => s) E.d0 :=
          funext fun _ => h1.trans g0.symm
        let p := E.pb.lift (fun _ : PUnit => r) (fun _ : PUnit => s) hc PUnit.unit
        have pf : E.pb.fst p = r := congrFun (E.pb.lift_fst (fun _ : PUnit => r) (fun _ : PUnit => s) hc) PUnit.unit
        have ps : E.pb.snd p = s := congrFun (E.pb.lift_snd (fun _ : PUnit => r) (fun _ : PUnit => s) hc) PUnit.unit
        refine ⟨E.m p, ?_, ?_⟩
        · have := congrFun E.trans_d0 p
          simp only [setCat] at this
          rw [this, pf, h0]
        · have := congrFun E.trans_d1 p
          simp only [setCat] at this
          rw [this, ps, g1]
    have hg := Quot.eqvGen_exact hxy
    obtain ⟨r, h0, h1⟩ := (hEq.eqvGen_iff).mp hg
    refine ⟨r, ?_⟩
    apply Subtype.ext
    simp only [setEffectiveMap]
    rw [h0, h1]
  · intro h
    have := @h PUnit (fun _ => true) (fun _ => false) rfl rfl
    exact Bool.noConfusion (congrFun this PUnit.unit)
