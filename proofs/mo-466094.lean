import OMAStatements.S_mo_466094
import Mathlib

namespace OMA.P466094

open OMA.S_mo_466094

lemma ball_stable (j : ℕ) : ball 2 (4 + j) = ball 2 4 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show ball 2 (4 + j + 1) = _
    show ball 2 (4 + j) ∪ _ = _
    rw [ih]
    have h : ball 2 4 ∪ (ball 2 4).biUnion (fun g => (gens 2).toFinset.image (fun s => hmul g s)) = ball 2 4 := by
      decide +kernel
    exact h

lemma coeff_val (k : ℕ) : (1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
      Polynomial.X ^ 4 : Polynomial ℕ).coeff k = if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 2
        else if k = 3 then 2 else if k = 4 then 1 else 0 := by
  have e : (1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
      Polynomial.X ^ 4 : Polynomial ℕ) = Polynomial.C 1 + Polynomial.C 2 * Polynomial.X +
      Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 1 * Polynomial.X ^ 4 := by
    simp
  rw [e]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  split_ifs <;> omega

end OMA.P466094

theorem OMA.solution : type_of% @OMA.S_mo_466094.main := by
  intro k
  rw [OMA.P466094.coeff_val]
  by_cases hk : k ≤ 4
  · interval_cases k <;> decide +kernel
  · have h5 : ∃ j, k = 5 + j := ⟨k - 5, by omega⟩
    obtain ⟨j, rfl⟩ := h5
    have hs : OMA.S_mo_466094.sphere 2 (5 + j) = ∅ := by
      unfold OMA.S_mo_466094.sphere
      rw [if_neg (by omega), show 5 + j - 1 = 4 + j by omega, show 5 + j = 4 + (j + 1) by omega,
        OMA.P466094.ball_stable (j + 1), OMA.P466094.ball_stable j]
      simp
    rw [hs]
    simp only [Finset.card_empty]
    split_ifs <;> omega
