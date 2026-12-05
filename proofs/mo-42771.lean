import OMAStatements.S_mo_42771
import Mathlib

/-- A walk starting inside `S` and ending outside `S` uses an edge leaving `S`. -/
theorem mo42771_exit_edge {V : Type*} (G : SimpleGraph V) (S : Set V) {u x : V}
    (w : G.Walk u x) (hu : u ∈ S) (hx : x ∉ S) :
    ∃ e ∈ w.edges, ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ e = s(a, b) := by
  induction w with
  | nil => exact absurd hu hx
  | @cons u v x h w' ih =>
    by_cases hv : v ∈ S
    · obtain ⟨e, he, hprop⟩ := ih hv hx
      exact ⟨e, by simp [he], hprop⟩
    · exact ⟨s(u, v), by simp, u, hu, v, hv, h, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_42771.main := by
  intro V G I target htarget p _ hdisj S hS
  have key : ∀ v : S, ∃ e : Sym2 V, e ∈ (p ⟨v.1, hS v.2⟩).edges ∧
      ∃ a ∈ S, ∃ b ∉ S, G.Adj a b ∧ e = s(a, b) := by
    intro v
    obtain ⟨e, he, h⟩ :=
      mo42771_exit_edge G S (p ⟨v.1, hS v.2⟩) v.2 (fun h => htarget _ (hS h))
    exact ⟨e, he, h⟩
  choose f hf1 hf2 using key
  refine ⟨⟨fun v => ⟨f v, hf2 v⟩, ?_⟩⟩
  intro v w hvw
  by_contra hne
  have hne' : (⟨v.1, hS v.2⟩ : I) ≠ ⟨w.1, hS w.2⟩ := by
    intro h
    apply hne
    have hval : v.1 = w.1 := Subtype.mk.inj h
    exact Subtype.ext hval
  have hd := hdisj hne'
  have hfvw : f v = f w := congrArg Subtype.val hvw
  have h1 : f v ∈ (p ⟨v.1, hS v.2⟩).edgeSet := hf1 v
  have h2 : f v ∈ (p ⟨w.1, hS w.2⟩).edgeSet := by
    rw [hfvw]
    exact hf1 w
  exact Set.disjoint_left.mp hd h1 h2
