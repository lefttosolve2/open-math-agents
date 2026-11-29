import OMAStatements.S_mo_83714
import Mathlib

open OMA.S_mo_83714

theorem OMA.solution : type_of% @OMA.S_mo_83714.main := by
  intro m₁ m₂ m₃ h12 h23
  have key : ∀ a ∈ Finset.range (m₁ + 1),
      (∑ b ∈ Finset.range (m₂ + 1), ∑ c ∈ Finset.range (m₃ + 1),
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) = m₂ * (m₃ - 1) := by
    intro a ha
    have ha2 : a < m₂ + 1 := by simp at ha; omega
    have inner : ∀ b ∈ Finset.range (m₂ + 1),
        (∑ c ∈ Finset.range (m₃ + 1), if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0)
          = if a ≠ b then m₃ - 1 else 0 := by
      intro b hb
      have hb2 : b < m₃ + 1 := by simp at hb; omega
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ne_eq, not_false_eq_true, true_and, if_true]
        rw [← Finset.card_filter]
        have : (Finset.range (m₃ + 1)).filter (fun c => ¬ a = c ∧ ¬ b = c)
            = ((Finset.range (m₃ + 1)).erase a).erase b := by
          ext c; simp; tauto
        have ha3 : a < m₃ + 1 := by omega
        rw [this, Finset.card_erase_of_mem (by simp; omega), Finset.card_erase_of_mem (by simp; omega)]
        simp
    rw [Finset.sum_congr rfl inner]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have : (Finset.range (m₂ + 1)).filter (fun b => a ≠ b) = (Finset.range (m₂ + 1)).erase a := by
      ext b; simp [eq_comm]; tauto
    rw [this, Finset.card_erase_of_mem (by simpa using ha2)]
    simp
  rw [Finset.card_filter]
  simp only [Finset.sum_product]
  rw [Finset.sum_congr rfl key]
  simp
  ring
