import OMAStatements.S_oeis_a265161
import Mathlib

-- Problem: A265161, Conjecture 2 A(n,k) = A191107(n)*3^k - 1 is false as stated.
-- Upstream: formal-conjectures statements/oeis-a265161.lean:0 (declaration OMA.S_oeis_a265161.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! At `n = k = 1`: `A005836(1) = 0` (0 has no base-3 digit 2), so `A(1,1) = 3 + 5 + 0 = 8`,
while `A191107(1) = 1` (every generated number is at least 1) gives `1 * 3 - 1 = 2`. -/

namespace A265161Aux

open OMA.S_oeis_a265161

theorem pos : ∀ x, InA191107 x → 1 ≤ x := by
  intro x hx
  induction hx with
  | base => exact le_rfl
  | step1 _ ih => omega
  | step2 _ ih => omega

theorem hB : A191107 1 = 1 := by
  unfold A191107
  rw [Nat.sub_self, Nat.nth_zero]
  exact le_antisymm (Nat.sInf_le InA191107.base) (le_csInf ⟨1, InA191107.base⟩ pos)

theorem hA : A 1 1 = 8 := by
  have h0 : A005836 1 = 0 := by
    unfold A005836
    exact Nat.nth_zero_of_zero (by simp)
  unfold A A265159
  rw [show 2 ^ (1 - 1) * (2 * 1 - 1) = 1 by norm_num, h0]
  norm_num

theorem solve :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k → (A n k : ℤ) = (A191107 n : ℤ) * 3 ^ k - 1) := by
  intro h
  have h1 := h 1 le_rfl 1 le_rfl
  rw [hA, hB] at h1
  norm_num at h1

end A265161Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a265161.main := A265161Aux.solve
