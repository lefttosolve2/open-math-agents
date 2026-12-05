import OMAStatements.S_mo_42771
import Mathlib
open scoped BigOperators
open SimpleGraph
 theorem OMA.solution : type_of% @OMA.S_mo_42771.main := by
  classical
  intro V G I target htarget p hpath hdisj S hS
  have cross : ∀ {a b : V} (w : G.Walk a b), a ∈ S → b ∉ S → ∃ e, e ∈ w.edgeSet ∧ ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ e = s(x,y) := by
    intro a b w
    induction w with
    | nil => intro ha hb; exact False.elim (hb ha)
    | @cons a b c hab w ih =>
      intro ha hc
      by_cases hb : b ∈ S
      · obtain ⟨e, he, hx⟩ := ih hb hc
        exact ⟨e, by rw [Walk.edgeSet_cons]; exact Or.inr he, hx⟩
      · exact ⟨s(a,b), by rw [Walk.edgeSet_cons]; exact Or.inl rfl, ⟨a,ha,b,hb,hab,rfl⟩⟩
  choose edge hedge using fun v : S => cross (p ⟨v, hS v.property⟩) v.property
    (fun ht => htarget ⟨v, hS v.property⟩ (hS ht))
  let f : S → {e : Sym2 V // ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ e = s(a, b)} := fun v => ⟨edge v, (hedge v).2⟩
  refine ⟨f, ?_⟩
  intro v w heq
  by_contra hne
  have hv := (hedge v).1
  have hw := (hedge w).1
  have hed : edge v = edge w := congrArg Subtype.val heq
  have hneI : (⟨v, hS v.property⟩ : I) ≠ ⟨w, hS w.property⟩ := by
    intro h
    apply hne
    apply Subtype.ext
    exact congrArg (fun z : I => (z : V)) h
  have hd := hdisj hneI
  exact Set.disjoint_left.1 hd hv (by simpa [hed] using hw)
