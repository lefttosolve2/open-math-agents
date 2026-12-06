import OMAStatements.S_mo_323221

-- Reduction mo-323221.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_323221_R1

open OMA.S_mo_323221

def H1 : Prop := (∀ (a b p : ℕ) (A : ℕ → Set ℤ) (g : ℕ → ℕ),
      GreedyRun A g → (∀ n, -(a : ℤ) ∈ A n) → (∀ n, (b : ℤ) ∈ A n) →
      0 < p → Function.Periodic A p →
      ∃ q : ℕ, 0 < q ∧ AdditivePeriod g (p * q) ∧
        ∃ L : Multiset ℕ, L.sum ≤ a + b ∧ L.card ≤ min a b ∧
          0 < L.lcm ∧ q ∣ L.lcm)

def H2 : Prop := (∀ (a b p : ℕ) [NeZero p],
      (∀ (A : ℕ → Set ℤ) (g : ℕ → ℕ), GreedyRun A g →
        (∀ n, -(a : ℤ) ∈ A n) → (∀ n, (b : ℤ) ∈ A n) → Function.Periodic A p →
        ∃ k ≤ bandOptimum a b p, AdditivePeriod g k) ∧
      ∃ (F : Profile (a + b) p) (g : ℕ → ℕ), GreedyRun (profileAllowed F) g ∧
        AdditivePeriod g (bandOptimum a b p) ∧
        ∀ k, AdditivePeriod g k → bandOptimum a b p ≤ k)

def H3 : Prop := (∀ (a b p : ℕ) [NeZero p], 0 < a → 0 < b →
      (∀ (A : ℕ → Set ℤ) (g : ℕ → ℕ), GreedyRun A g →
        (∀ n, -(a : ℤ) ∈ A n) → (∀ n, (b : ℤ) ∈ A n) → Function.Periodic A p →
        HasExtrema A a b → ∃ k ≤ extremaOptimum a b p, AdditivePeriod g k) ∧
      ∃ (F : Profile (a + b) p) (g : ℕ → ℕ), GreedyRun (profileAllowed F) g ∧
        HasExtrema (profileAllowed F) a b ∧ AdditivePeriod g (extremaOptimum a b p) ∧
        ∀ k, AdditivePeriod g k → extremaOptimum a b p ≤ k)

def H4 : Prop := (∀ (a b : ℕ), 0 < a → 0 < b →
      ∃ g : ℕ → ℕ, GreedyRun (fun _ => {z | z ≤ -(a : ℤ) ∨ (b : ℤ) ≤ z}) g ∧
        AdditivePeriod g (a + b) ∧ ∀ k, AdditivePeriod g k → a + b ≤ k) ∧ (∀ (A : ℕ → Set ℤ) (g : ℕ → ℕ), GreedyRun A g → (∀ n, 0 ∈ A n) → g = id)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_323221.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_323221_R1
