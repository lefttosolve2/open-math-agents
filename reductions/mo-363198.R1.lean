import OMAStatements.S_mo_363198

-- Reduction mo-363198.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_363198_R1

open OMA.S_mo_363198

def H1 : Prop := (Minimum 10 42 ∧ Minimum 11 55 ∧ Minimum 12 55 ∧ Minimum 13 55)

def H2 : Prop := (∀ {n m : ℕ} (c : Block n → Fin m), Good c → n.choose 4 ≤ m*(n*((n-1)/3)/4))

def H3 : Prop := (∀ {n m : ℕ}, 4≤n → ∀ (c : Block n → Fin m), Good c →
      (n % 3 = 0 → (n-1)*(n-2) ≤ 2*m) ∧ (n % 3 = 2 → (n-1)*(n-3) ≤ 2*m))

def H4 : Prop := (∀ {n : ℕ}, 4≤n → ∀ c : Block n → Fin ((n-2).choose 2),
      (Good c ↔ Large c) ∧ (Good c → n%12=1 ∨ n%12=4)) ∧ (∀ {N₀ : ℕ}, (∀ N, N₀ ≤ N → (N%12=1 ∨ N%12=4) → LargeAt N) →
      ∀ n, 4≤n → N₀≤n →
      (∃ m, Minimum n m ∧ (n-2).choose 2 ≤ m ∧ m ≤ (n+6).choose 2) ∧
      ((n%12=1 ∨ n%12=4) → Minimum n ((n-2).choose 2)) ∧
      ((n%12=0 ∨ n%12=3) → Minimum n ((n-1).choose 2))) ∧ (LargeAt 16 → Minimum 15 91 ∧ Minimum 16 91)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_363198.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_363198_R1
