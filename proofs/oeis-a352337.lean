import OMAStatements.S_oeis_a352337
import Mathlib

/-!
# A352337: iterated deficiency chains reaching 1 (conditional remark)

AI-assisted (Claude). Credit: @timlantin.
OEIS A352337 author: Simon Wundling (Mar 13 2022), whose comment in the entry is the
argument formalized here. Statement by @Bondyboy2001.

Proof: take the least iterate index at which the chain equals 1. It is not the starting
index since m > 1. The preceding iterate y satisfies 2*y - sigma(y) = 1, is nonzero
(the truncated step sends 0 to 0) and is not 1 (minimality). The hypothesis gives
y = 2^r, and r > 0 since y is not 1.
-/

namespace OMA.P352337

theorem key
    (h : ∀ m : ℕ, 0 < m → 2 * m - ArithmeticFunction.sigma 1 m = 1 → ∃ r : ℕ, m = 2 ^ r)
    (m : ℕ) (hm : 1 < m)
    (ht : ∃ j : ℕ, 1 ≤ j ∧ (fun x : ℕ => 2 * x - ArithmeticFunction.sigma 1 x)^[j - 1] m = 1) :
    ∃ j r : ℕ, 1 ≤ j ∧ 0 < r ∧
      (fun x : ℕ => 2 * x - ArithmeticFunction.sigma 1 x)^[j - 1] m = 2 ^ r := by
  classical
  obtain ⟨j, _, hj1⟩ := ht
  have hex : ∃ k : ℕ, (fun x : ℕ => 2 * x - ArithmeticFunction.sigma 1 x)^[k] m = 1 :=
    ⟨j - 1, hj1⟩
  have hspec := Nat.find_spec hex
  have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
  generalize Nat.find hex = k0 at hspec hmin
  cases k0 with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hspec
    omega
  | succ n =>
    have hy1 := hmin n (Nat.lt_succ_self n)
    rw [Function.iterate_succ_apply'] at hspec
    generalize hy : (fun x : ℕ => 2 * x - ArithmeticFunction.sigma 1 x)^[n] m = y at hspec hy1
    have hspec' : 2 * y - ArithmeticFunction.sigma 1 y = 1 := hspec
    have hy0 : 0 < y := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · subst h0
        simp at hspec'
      · exact h0
    obtain ⟨r, hr⟩ := h y hy0 hspec'
    refine ⟨n + 1, r, by omega, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        simp at hr
        exact absurd hr hy1
      · exact h0
    · rw [Nat.add_sub_cancel, hy]
      exact hr

end OMA.P352337

theorem OMA.solution : type_of% @OMA.S_oeis_a352337.main := by
  intro h m hm ht
  exact OMA.P352337.key h m hm ht
