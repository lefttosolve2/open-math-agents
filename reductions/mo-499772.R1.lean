import OMAStatements.S_mo_499772

-- Reduction mo-499772.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_499772_R1

open OMA.S_mo_499772

def H1 : Prop := (∀ (n : ℕ) (Q R : RMatrix n) (ρ : ℝ) (z : Fin n → ℤ), Qᵀ * Q = 1 →
      ((∑ i, (((Q * R) *ᵥ toRealVec z) i) ^ 2) ≤ ρ ∧
        (∀ i, 0 < ((Q * R) *ᵥ toRealVec z) i) ↔
      ∀ k ≤ n, KeepTail Q k ρ (R *ᵥ toRealVec z)))

def H2 : Prop := (∀ (n : ℕ) (Q R : RMatrix n) (ρ : ℝ) (k : ℕ) (z z' : Fin n → ℤ),
      UpperTriangular R → (∀ j : Fin n, k ≤ j.val → z j = z' j) →
      (KeepTail Q k ρ (R *ᵥ toRealVec z) ↔ KeepTail Q k ρ (R *ᵥ toRealVec z')))

def H3 : Prop := (∀ (n : ℕ) (R : RMatrix n) (ρ : ℝ) (k : Fin n) (z : Fin n → ℤ),
      UpperTriangular R → 0 < R k k →
      let u := R *ᵥ toRealVec z
      let c := tailDot R (k.val + 1) (toRealVec z) k
      let δ := Real.sqrt (ρ - tailCost (k.val + 1) u)
      (tailCost k.val u ≤ ρ ↔ tailCost (k.val + 1) u ≤ ρ ∧
        (-δ - c) / R k k ≤ (z k : ℝ) ∧ (z k : ℝ) ≤ (δ - c) / R k k))

def H4 : Prop := (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.det ≠ 0 →
      ∃ z : Fin n → ℤ, ∀ i, 0 < (A *ᵥ z) i)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_499772.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_499772_R1
