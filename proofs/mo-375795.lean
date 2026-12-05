import OMAStatements.S_mo_375795
import Mathlib

lemma pos_clause (a b c : Bool) :
    2 ≤ (a.toNat + b.toNat + c.toNat) ↔
      ((a || b) = true ∧ (a || c) = true ∧ (b || c) = true) := by
  cases a <;> cases b <;> cases c <;> decide

lemma neg_clause (a b c : Bool) :
    (a.toNat + b.toNat + c.toNat) ≤ 1 ↔
      ((!a || !b) = true ∧ (!a || !c) = true ∧ (!b || !c) = true) := by
  cases a <;> cases b <;> cases c <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  constructor
  · rintro ⟨b, hm, hw⟩
    refine ⟨b, ?_, ?_⟩
    · intro t ht
      exact (pos_clause (b t.1) (b t.2.1) (b t.2.2)).mp (hm t ht)
    · intro t ht
      exact (neg_clause (b t.1) (b t.2.1) (b t.2.2)).mp (hw t ht)
  · rintro ⟨b, hm, hw⟩
    refine ⟨b, ?_, ?_⟩
    · intro t ht
      exact (pos_clause (b t.1) (b t.2.1) (b t.2.2)).mpr (hm t ht)
    · intro t ht
      exact (neg_clause (b t.1) (b t.2.1) (b t.2.2)).mpr (hw t ht)
