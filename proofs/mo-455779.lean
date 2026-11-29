import OMAStatements.S_mo_455779
import Mathlib

open OMA.S_mo_455779

namespace OMA.S_mo_455779.Aux

lemma isFib_iff (d : ℕ) : IsFib d ↔ ∃ k < d + 6, Nat.fib k = d := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h5 : 5 ≤ k
    · have := Nat.le_fib_self h5
      exact ⟨k, by omega, hk⟩
    · exact ⟨k, by omega, hk⟩
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩

instance (d : ℕ) : Decidable (∃ k < d + 6, Nat.fib k = d) := inferInstance

lemma c2 : ∀ i < 17, ∀ j < 17, i < j → ¬ (∃ k < L[j]! - L[i]! + 6, Nat.fib k = L[j]! - L[i]!) := by
  decide +kernel

lemma c3 : ∀ j < 17, ∀ x < 83, (1 ≤ j ∧ L[j - 1]! < x ∧ x < L[j]!) →
    ∃ i < j, ∃ k < x - L[i]! + 6, Nat.fib k = x - L[i]! := by
  intro j hj x hx h
  revert h
  revert x
  revert j
  decide +kernel

end OMA.S_mo_455779.Aux

open OMA.S_mo_455779.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_455779.main := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i j hij hj
    have hL : L.length = 17 := rfl
    rw [isFib_iff]
    exact c2 i (by omega) j (by omega) hij
  · intro j h1 hj x hx1 hx2
    have hL : L.length = 17 := rfl
    have hx : x < 83 := by
      have : L[j]! ≤ 82 := by
        have h17 : j < 17 := by omega
        interval_cases j <;> decide
      omega
    obtain ⟨i, hi, h⟩ := c3 j (by omega) x hx ⟨h1, hx1, hx2⟩
    exact ⟨i, hi, (isFib_iff _).2 h⟩
