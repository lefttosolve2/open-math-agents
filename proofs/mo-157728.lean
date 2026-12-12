import OMAStatements.S_mo_157728
import Mathlib
-- Credit: @pankajarm
open CategoryTheory

theorem OMA.mo157728_from_empty : ∀ (X : Join Type Type)
    (f g : (Join.right PEmpty : Join Type Type) ⟶ X), f = g := by
  intro X f g
  cases X with
  | left x => exact (Join.false_of_right_to_left f).elim
  | right x =>
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    congr 1
    ext a
    exact PEmpty.elim a

theorem OMA.mo157728_to_empty : ∀ (Z : Join Type Type)
    (f g : Z ⟶ (Join.left PEmpty : Join Type Type)), f = g := by
  intro Z f g
  cases Z with
  | right z => exact (Join.false_of_right_to_left f).elim
  | left z =>
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    congr 1
    ext a
    exact PEmpty.elim (f a)

theorem OMA.solution : type_of% @OMA.S_mo_157728.main := by
  rintro ⟨⟨c⟩⟩
  have hO : ∃ d, c.Ω₀ = Join.right d := by
    rcases h : c.Ω₀ with x | d
    · have f := c.χ₀ (Join.right PUnit : Join Type Type)
      rw [h] at f
      exact (Join.false_of_right_to_left f).elim
    · exact ⟨d, rfl⟩
  obtain ⟨d, hd⟩ := hO
  let m : (Join.left PEmpty : Join Type Type) ⟶ Join.right PUnit := Join.edge _ _
  have : Mono m := ⟨fun g h _ => OMA.mo157728_to_empty _ g h⟩
  have hp := c.isPullback m
  let k : (Join.right PEmpty : Join Type Type) ⟶ c.Ω₀ := by
    rw [hd]
    exact ULift.up (TypeCat.ofHom (fun a : PEmpty.{1} => PEmpty.elim a))
  let h : (Join.right PEmpty : Join Type Type) ⟶ Join.right PUnit := ULift.up (TypeCat.ofHom (fun a : PEmpty.{1} => PEmpty.elim a))
  have l := hp.lift h k (OMA.mo157728_from_empty _ _ _)
  exact Join.false_of_right_to_left l
