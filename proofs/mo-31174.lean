import OMAStatements.S_mo_31174
import Mathlib

theorem OMA.gen (α : Type) [Nontrivial α] [Infinite α] :
    ¬ Set.Countable {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} := by
  classical
  intro h
  let F : Set α → {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} :=
    fun S => ⟨fun a b => if a ∈ S then a else b, by
      intro a b c
      by_cases ha : a ∈ S <;> simp [ha]⟩
  have hF : Function.Injective F := by
    intro S T hST
    ext a
    obtain ⟨b, hb⟩ := exists_ne a
    have := congrFun (congrFun (congrArg Subtype.val hST) a) b
    by_cases ha : a ∈ S <;> by_cases ha' : a ∈ T <;> simp_all [F, eq_comm]
  have : Countable {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} := h.to_subtype
  have : Countable (Set α) := hF.countable
  have h1 : Cardinal.mk (Set α) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_set] at h1
  have h2 : Cardinal.aleph0 ≤ Cardinal.mk α := Cardinal.aleph0_le_mk α
  have h3 := Cardinal.cantor (Cardinal.mk α)
  exact absurd (lt_of_lt_of_le h3 (h1.trans h2)) (lt_irrefl _)

theorem OMA.solution : type_of% @OMA.S_mo_31174.main := by
  exact ⟨OMA.gen ℕ, OMA.gen ℕ+⟩
