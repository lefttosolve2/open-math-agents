import OMAStatements.S_mo_474817
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace OMA.Aux474817
open OMA.S_mo_474817

lemma fiberHom_ext {X Y : Groupoid} {F : GpdFunctor X Y} {y : Y.Obj} {p q : HomotopyFiber F y}
    (u v : FiberHom p q) (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

lemma cancel_right {Y : Groupoid} {a b c : Y.Obj} (x z : Y.Hom a b) (w : Y.Hom b c)
    (h : Y.comp x w = Y.comp z w) : x = z := by
  have := congrArg (fun t => Y.comp t (Y.inv w)) h
  simp only [Y.comp_assoc, Y.comp_inv, Y.comp_id] at this
  exact this

lemma mono_iff {X Y : Groupoid} (F : GpdFunctor X Y) : IsMono F ↔ IsEmbedding F := by
  constructor
  · intro hM a b g
    obtain ⟨u, hu⟩ := hM (F.obj b) ⟨a, g⟩ ⟨b, Y.id _⟩
    refine ⟨u.hom, ?_, fun f' hf' => ?_⟩
    · have := u.comm
      simp only [Y.comp_id] at this
      exact this
    · have := hu ⟨f', by simp only [Y.comp_id]; exact hf'⟩
      exact congrArg FiberHom.hom this
  · intro hE y p q
    obtain ⟨f, hf, huniq⟩ := hE p.src q.src (Y.comp p.path (Y.inv q.path))
    refine ⟨⟨f, ?_⟩, fun v => fiberHom_ext _ _ ?_⟩
    · rw [hf, Y.comp_assoc, Y.inv_comp, Y.comp_id]
    · apply huniq
      apply cancel_right _ _ q.path
      rw [v.comm, Y.comp_assoc, Y.inv_comp, Y.comp_id]

lemma tau0_mono {X Y : Groupoid} (F : GpdFunctor X Y)
    (hinj : ∀ x y : pi0 X, pi0Map F x = pi0Map F y → x = y) : IsMono (tau0Map F) := by
  intro y p q
  have e : p.src = q.src := hinj _ _ (p.path.down.trans q.path.down.symm)
  exact ⟨⟨⟨e⟩, rfl⟩, fun v => fiberHom_ext _ _ rfl⟩

end OMA.Aux474817

open OMA.S_mo_474817 OMA.Aux474817 in
/-- Fibers of F are contractible iff ap_F is bijective (path p·q⁻¹ trick); π₀ facts are quotient bookkeeping; τ₀ of a mono is injective on π₀ hence mono between discrete groupoids; the basepoint of B(Z/2) misses the nontrivial loop. -/
theorem OMA.solution : type_of% @OMA.S_mo_474817.main := by
  have p4 : ∀ (X Y : Groupoid) (F : GpdFunctor X Y), IsMono F →
      (∀ x y : pi0 X, pi0Map F x = pi0Map F y → x = y) ∧ IsMono (tau0Map F) := by
    intro X Y F hM
    have hE := (mono_iff F).mp hM
    have hinj : ∀ x y : pi0 X, pi0Map F x = pi0Map F y → x = y := by
      intro x y
      induction x using Quotient.ind
      induction y using Quotient.ind
      rename_i a b
      intro h
      have h' : Nonempty (Y.Hom (F.obj a) (F.obj b)) := Quotient.exact h
      obtain ⟨g⟩ := h'
      obtain ⟨f, _, _⟩ := hE a b g
      exact Quotient.sound ⟨f⟩
    exact ⟨hinj, tau0_mono F hinj⟩
  refine ⟨fun X Y F => mono_iff F, fun X a b => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩,
    fun X A G => ?_, p4, ?_, ?_, ?_, ?_⟩
  · let ho : pi0 X → A := Quotient.lift G.obj (fun a b ⟨f⟩ => (G.map f).down)
    let H : GpdFunctor (tau0Obj X) (discreteGpd A) :=
      { obj := ho
        map := fun f => ⟨congrArg ho f.down⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨H, rfl, fun H' hH' => ?_⟩
    obtain ⟨o', m', mi', mc'⟩ := H'
    have ho' : o' = ho := by
      funext x
      induction x using Quotient.ind
      rename_i a
      exact congrFun (congrArg GpdFunctor.obj hH') a
    subst ho'
    rfl
  · rw [mono_iff]
    intro a b g
    exact ⟨g, rfl, fun f' hf' => hf'⟩
  · exact (p4 _ _ _ (by rw [mono_iff]; intro a b g; exact ⟨g, rfl, fun f' hf' => hf'⟩)).2
  · rw [mono_iff]
    intro h
    obtain ⟨f, hf, _⟩ := h () () true
    exact Bool.noConfusion hf
  · apply tau0_mono
    intro x y _
    induction x using Quotient.ind
    induction y using Quotient.ind
    rfl
