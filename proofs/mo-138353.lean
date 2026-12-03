import OMAStatements.S_mo_138353
import Mathlib

namespace OMA.X_mo_138353

open OMA.S_mo_138353

lemma span_mono {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) :
    Monotone (span_upto M) := by
  intro i j hij
  apply Submodule.span_mono
  rintro P ⟨l, h₁, h₂, rfl⟩
  exact ⟨l, h₁, h₂.trans hij, rfl⟩

lemma span_stabilizes {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) :
    ∃ j ≤ D ^ 2, span_upto M j = span_upto M (j + 1) := by
  by_contra! h
  have hdim (j : ℕ) (hj : j ≤ D ^ 2 + 1) :
      j ≤ Module.finrank ℂ (span_upto M j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hstrict := lt_of_le_of_ne (span_mono M (Nat.le_succ j)) (h j (by omega))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt hstrict))
  have hupper := Submodule.finrank_le (span_upto M (D ^ 2 + 1))
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← pow_two] at hupper
  have hlower := hdim (D ^ 2 + 1) le_rfl
  omega

lemma mul_stays {D n j : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ)
    (h : span_upto M j = span_upto M (j + 1)) (i : Fin n)
    (P : Matrix (Fin D) (Fin D) ℂ) (hP : P ∈ span_upto M j) :
    M i * P ∈ span_upto M j := by
  have hle : span_upto M j ≤ (span_upto M (j + 1)).comap (LinearMap.mulLeft ℂ (M i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, h₁, h₂, rfl⟩
    change M i * (l.map M).prod ∈ span_upto M (j + 1)
    exact Submodule.subset_span ⟨i :: l, by simp, by simpa using h₂, rfl⟩
  rw [h]
  exact hle hP

lemma nonempty_product {D n j : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ)
    (h : span_upto M j = span_upto M (j + 1)) (l : List (Fin n)) (hl : 1 ≤ l.length) :
    (l.map M).prod ∈ span_upto M j := by
  induction l with
  | nil => simp at hl
  | cons i l ih =>
    cases l with
    | nil =>
      rw [h]
      exact Submodule.subset_span ⟨[i], by simp, by simp, rfl⟩
    | cons k l =>
      exact mul_stays M h i _ (ih (by simp))

end OMA.X_mo_138353

open OMA.X_mo_138353

theorem OMA.solution : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  obtain ⟨j, hj, he⟩ := span_stabilizes M
  exact span_mono M hj (nonempty_product M he l hl)
