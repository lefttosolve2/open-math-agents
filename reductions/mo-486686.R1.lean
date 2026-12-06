import OMAStatements.S_mo_486686

-- Reduction mo-486686.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_486686_R1

open OMA.S_mo_486686

def H1 : Prop := ∀ (n : ℕ), 0 < n → ∀ (U : Set (V n)), IsOpen U → ∀ p ∈ U,
  ∀ (g : V n → V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ),
  (∀ x y, ContDiffOn ℝ ∞ (fun q => g q x y) U) →
  (∀ q ∈ U, ∀ x y, g q x y = g q y x) →
  (∀ q ∈ U, ∀ x ≠ 0, 0 < g q x x) →
  (∀ q ∈ U, ∀ x y, g q (J x) (J y) = g q x y) →
  ∀ (C : V n →ₗ[ℂ] V n →ₗ[ℂ] V n) (L : V n →ₗ[ℝ] V n →ₗ[ℝ] V n),
  (∀ x y, L x y = L y x) →
  (∀ x y z, D (fun q => g q y z) p x = g p (C x y) z + g p y (C x z)) →
  (∀ x y z, D (fun q => g q y z) p x = g p (L x y) z + g p y (L x z)) →
  (∀ x y z, g p (C x y) z = g p (L x y) z - domega (fun q a b => g q a b) p (J x) y z / 2)

def H2 : Prop := ∀ (n : ℕ), ((∀ x y z, domega (fun q a b => g q a b) p x y z = 0) → ∀ x y, C x y = L x y)

def H3 : Prop := ∀ (n : ℕ), (∀ v w, gc (g p) (hol v) (hol w) = 0)

def H4 : Prop := ∀ (n : ℕ), (∀ v ≠ 0, gc (g p) (hol v) (v, J v) ≠ 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_486686.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_486686_R1
