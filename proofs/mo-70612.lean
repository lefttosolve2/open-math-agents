import OMAStatements.S_mo_70612
import Mathlib

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra OMA.S_mo_70612

theorem OMA.solution : type_of% @OMA.S_mo_70612.main := by
  classical
  intro P _ wf parents M _ _ F cof maps X Y p fib we t
  let L (b : P) := {l : F.obj b ⟶ X.obj b // l ≫ p.app b = t.app b}
  have step (b : P) (r : ∀ a, a < b → L a) : ∃ k : L b, ∀ a (h : Parent a b),
      F.map (homOfLE h.1.le) ≫ k.val = (r a h.1).val ≫ X.map (homOfLE h.1.le) := by
    by_cases hb : ∃ a, a < b
    · obtain ⟨a, ha⟩ := parents b hb
      let f := homOfLE ha.1.le
      have sq : CommSq ((r a ha.1).val ≫ X.map f) (F.map f) (p.app b) (t.app b) := by
        constructor
        rw [Category.assoc, p.naturality, ← Category.assoc, (r a ha.1).property, t.naturality]
      refine ⟨⟨sq.lift, sq.fac_right⟩, ?_⟩
      intro c hc
      have e : c = a := le_antisymm (ha.2 c hc.1) (hc.2 a ha.1)
      subst c
      exact sq.fac_left
    · have sq : CommSq (initial.to (X.obj b)) (initial.to (F.obj b)) (p.app b) (t.app b) := ⟨initial.hom_ext _ _⟩
      refine ⟨⟨sq.lift, sq.fac_right⟩, ?_⟩
      exact fun a ha => (hb ⟨a, ha.1⟩).elim
  let s (b : P) (r : ∀ a, a < b → L a) : L b := (step b r).choose
  let l : ∀ b, L b := wf.fix s
  have edge (a b : P) (h : Parent a b) : F.map (homOfLE h.1.le) ≫ (l b).val =
      (l a).val ≫ X.map (homOfLE h.1.le) := by
    have e : l b = s b (fun a _ => l a) := wf.fix_eq s b
    rw [e]
    exact (step b (fun a _ => l a)).choose_spec a h
  have nat (b : P) : ∀ a (h : a ≤ b), F.map (homOfLE h) ≫ (l b).val = (l a).val ≫ X.map (homOfLE h) := by
    induction b using wf.induction with
    | h b ih =>
      intro a h
      rcases lt_or_eq_of_le h with hab | rfl
      · obtain ⟨c, hc⟩ := parents b ⟨a, hab⟩
        let i := homOfLE (hc.2 a hab)
        let j := homOfLE hc.1.le
        have e : homOfLE h = i ≫ j := Subsingleton.elim _ _
        rw [e, F.map_comp, X.map_comp, Category.assoc, edge c b hc, ← Category.assoc, ih c hc.1 a (hc.2 a hab), Category.assoc]
      · have e : homOfLE h = 𝟙 a := Subsingleton.elim _ _
        simp [e]
  refine ⟨{ app := fun b => (l b).val, naturality := fun a b f => nat b a (leOfHom f) }, ?_⟩
  ext b
  exact (l b).property
