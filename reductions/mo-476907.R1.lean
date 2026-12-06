import OMAStatements.S_mo_476907

-- Reduction mo-476907.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_476907_R1

open OMA.S_mo_476907

def H1 : Prop := ∀ (φ L : ℝ) (hL : 0 < L) (_hφ : 0 < φ) (_hφ' : φ < Real.pi), IntegrableOn (logKernel φ L) (Ioi (0:ℝ))

def H2 : Prop := ∀ (φ L : ℝ) (hL : 0 < L) (_hφ : 0 < φ) (_hφ' : φ < Real.pi), Summable (spectralTerm φ L)

def H3 : Prop := ∀ (φ L : ℝ) (hL : 0 < L) (_hφ : 0 < φ) (_hφ' : φ < Real.pi), energy φ L = (∑' n, spectralTerm φ L n)/Real.pi

def H4 : Prop := ∀ (φ L : ℝ) (hL : 0 < L) (_hφ : 0 < φ) (_hφ' : φ < Real.pi), (∀ N : ℕ, 0 < N → |energy φ L - truncation φ L N| ≤ 1/(Real.pi*N)) ∧ ∀ k J : ℕ, 0 < k → (k:ℝ)*L < (J:ℝ)+1 →
        coefficientTruncation k L J ≤ coefficient k L ∧ coefficient k L ≤ coefficientTruncation k L J + coefficientError k L J

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_476907.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_476907_R1
