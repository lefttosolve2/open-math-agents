import OMAStatements.S_mo_224341
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  intro a b
  have h : OMA.S_mo_224341.count a b
      = (if 0 ≤ 2*b then 1 else 0) + (if 0 ≤ -(2*b) then 1 else 0)
        + ((if 0 ≤ -(2*b) then 1 else 0) + (if 0 ≤ 2*b then 1 else 0)) := by
    unfold OMA.S_mo_224341.count
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [OMA.S_mo_224341.form, OMA.S_mo_224341.sign, if_true, Bool.false_eq_true,
      if_false]
    congr 3 <;> ring_nf
  rw [h]
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have h1 : ¬ (0 ≤ 2*b) := by linarith
    have h2 : 0 ≤ -(2*b) := by linarith
    simp only [h1, h2, if_true, if_false]
    exact ⟨by norm_num, fun _ => by norm_num⟩
  · subst hb
    norm_num
  · have h1 : 0 ≤ 2*b := by linarith
    have h2 : ¬ (0 ≤ -(2*b)) := by linarith
    simp only [h1, h2, if_true, if_false]
    exact ⟨by norm_num, fun _ => by norm_num⟩
