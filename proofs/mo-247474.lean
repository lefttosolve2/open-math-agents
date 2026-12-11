import OMAStatements.S_mo_247474

open OMA.S_mo_247474

namespace OMA.P_mo_247474

lemma delta_nonneg {α : Sort*} (a b : α) : 0 ≤ delta a b := by
  unfold delta; split_ifs <;> norm_num

lemma delta_eq_zero {α : Sort*} (a b : α) : delta a b = 0 ↔ a = b := by
  unfold delta; split_ifs with h <;> simp [h]

lemma delta_symm {α : Sort*} (a b : α) : delta a b = delta b a := by
  unfold delta; by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma delta_tri {α : Sort*} (a b c : α) : delta a c ≤ delta a b + delta b c := by
  unfold delta
  by_cases hac : a = c
  · rw [if_pos hac]; split_ifs <;> norm_num
  · rw [if_neg hac]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, if_neg hac]; norm_num
    · rw [if_neg hab]; split_ifs <;> norm_num

end OMA.P_mo_247474

open OMA.P_mo_247474 in
theorem OMA.solution : type_of% @OMA.S_mo_247474.main := by
  intro C _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    unfold distance
    have := delta_nonneg a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences
    have := delta_nonneg a.categoryWithCofibrations b.categoryWithCofibrations
    have := delta_nonneg a.categoryWithFibrations b.categoryWithFibrations
    linarith
  · intro a b
    constructor
    · intro h
      unfold distance at h
      have h1 := delta_nonneg a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences
      have h2 := delta_nonneg a.categoryWithCofibrations b.categoryWithCofibrations
      have h3 := delta_nonneg a.categoryWithFibrations b.categoryWithFibrations
      have e1 := (delta_eq_zero _ _).1 (by linarith : delta a.categoryWithWeakEquivalences
        b.categoryWithWeakEquivalences = 0)
      have e2 := (delta_eq_zero _ _).1 (by linarith : delta a.categoryWithCofibrations
        b.categoryWithCofibrations = 0)
      have e3 := (delta_eq_zero _ _).1 (by linarith : delta a.categoryWithFibrations
        b.categoryWithFibrations = 0)
      cases a; cases b
      simp only at e1 e2 e3
      subst e1 e2 e3
      rfl
    · rintro rfl
      unfold distance
      simp [delta]
  · intro a b
    unfold distance
    rw [delta_symm a.categoryWithWeakEquivalences, delta_symm a.categoryWithCofibrations,
      delta_symm a.categoryWithFibrations]
  · intro a b c
    unfold distance
    have := delta_tri a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences
      c.categoryWithWeakEquivalences
    have := delta_tri a.categoryWithCofibrations b.categoryWithCofibrations
      c.categoryWithCofibrations
    have := delta_tri a.categoryWithFibrations b.categoryWithFibrations
      c.categoryWithFibrations
    linarith
