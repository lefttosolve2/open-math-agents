import OMAStatements.S_mo_31174
import Mathlib

private theorem uncountableAssoc {α : Type} (z : α) (e : ℕ → α) (he : Function.Injective e)
    (hz : ∀ n, e n ≠ z) :
    ¬ Set.Countable {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} := by
  classical
  intro hc
  let F : Set ℕ → α → α → α := fun S a _ => if a ∈ e '' S then a else z
  have hzS : ∀ S : Set ℕ, z ∉ e '' S := by
    rintro S ⟨n, _, hn⟩; exact hz n hn
  have hmem : ∀ S, F S ∈ {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} := by
    intro S a b c
    simp only [F]
    by_cases ha : a ∈ e '' S
    · simp [ha]
    · simp [ha, hzS S]
  have hinj : Function.Injective F := by
    intro S T hST
    ext n
    have h := congrFun (congrFun hST (e n)) (e n)
    simp only [F] at h
    have key : ∀ U : Set ℕ, e n ∈ e '' U ↔ n ∈ U := fun U => he.mem_set_image
    constructor
    · intro hn
      have h1 : e n ∈ e '' S := (key S).mpr hn
      rw [if_pos h1] at h
      by_contra hT
      rw [if_neg (fun h2 => hT ((key T).mp h2))] at h
      exact hz n h
    · intro hn
      have h1 : e n ∈ e '' T := (key T).mpr hn
      rw [if_pos h1] at h
      by_contra hS
      rw [if_neg (fun h2 => hS ((key S).mp h2))] at h
      exact hz n h.symm
  haveI := hc.to_subtype
  let G : Set ℕ → {op : α → α → α | ∀ a b c, op (op a b) c = op a (op b c)} :=
    fun S => ⟨F S, hmem S⟩
  have hG : Function.Injective G := fun S T h => hinj (congrArg Subtype.val h)
  haveI : Countable (Set ℕ) := hG.countable
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Set ℕ)
  exact Function.cantor_injective g hg

theorem OMA.solution : type_of% @OMA.S_mo_31174.main := by
  refine ⟨uncountableAssoc 0 Nat.succ Nat.succ_injective (fun n => Nat.succ_ne_zero n), ?_⟩
  refine uncountableAssoc 1 (fun n => ⟨n + 2, by omega⟩) ?_ ?_
  · intro m n h
    have := congrArg PNat.val h
    simp at this
    exact this
  · intro n h
    have := congrArg PNat.val h
    simp at this
