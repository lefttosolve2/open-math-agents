import OMAStatements.S_mo_250934

-- Reduction mo-250934.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_250934_R1

open OMA.S_mo_250934

def H1 : Prop := -- Part 1: Directed equitable spectral inclusion (arbitrary directed matrix `M`)
    (∀ (N m : ℕ) (π : Fin N → Fin m), Function.Surjective π →
      ∀ (M : Matrix (Fin N) (Fin N) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ),
      M * charMat π = charMat π * Q →
      Q = quotMat π (fun _ => 1) M ∧
      Q.charpoly ∣ M.charpoly ∧
      (∀ lam : ℝ, (Q - lam • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0 →
        (M - lam • (1 : Matrix (Fin N) (Fin N) ℝ)).det = 0) ∧
      (∀ lam : ℂ,
        (Q.map Complex.ofReal - lam • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 →
        (M.map Complex.ofReal - lam • (1 : Matrix (Fin N) (Fin N) ℂ)).det = 0) ∧
      (∀ (lam : ℝ) (x : Fin m → ℝ), x ≠ 0 → Q *ᵥ x = lam • x →
        charMat π *ᵥ x ≠ 0 ∧ M *ᵥ (charMat π *ᵥ x) = lam • (charMat π *ᵥ x)))

def H2 : Prop := -- Part 2: Reversible / symmetrizable directed graph interlacing (Haemers' quotient interlacing)
    (∀ (N m : ℕ) (π : Fin N → Fin m), Function.Surjective π →
      ∀ (w : Fin N → ℝ), (∀ v, 0 < w v) →
      ∀ (M : Matrix (Fin N) (Fin N) ℝ),
      Matrix.diagonal w * M = Mᵀ * Matrix.diagonal w →
      let H := Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
        Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)
      let B := symQuotMat π w M
      m ≤ N ∧
      (P_W π w)ᵀ * P_W π w = 1 ∧
      H.IsHermitian ∧
      B.IsHermitian ∧
      H.charpoly = M.charpoly ∧
      B.charpoly = (quotMat π w M).charpoly ∧
      (∀ (hH : H.IsHermitian) (hB : B.IsHermitian) (k : Fin m)
        (hk₁ : k.1 < N) (hk₂ : N - m + k.1 < N),
        sortedEigenvalues hH ⟨k.1, hk₁⟩ ≤ sortedEigenvalues hB k ∧
        sortedEigenvalues hB k ≤ sortedEigenvalues hH ⟨N - m + k.1, hk₂⟩))

def H3 : Prop := -- Part 3: Exact equitability criterion (Frobenius-norm / trace-square equality)
    (∀ (N m : ℕ) (π : Fin N → Fin m), Function.Surjective π →
      ∀ (w : Fin N → ℝ), (∀ v, 0 < w v) →
      ∀ (M : Matrix (Fin N) (Fin N) ℝ),
      Matrix.diagonal w * M = Mᵀ * Matrix.diagonal w →
      let H := Matrix.diagonal (fun v => Real.sqrt (w v)) * M *
        Matrix.diagonal (fun v => (Real.sqrt (w v))⁻¹)
      let P := P_W π w
      let B := symQuotMat π w M
      (B * B).trace ≤ (Pᵀ * H * H * P).trace ∧
      ((B * B).trace = (Pᵀ * H * H * P).trace ↔
        M * charMat π = charMat π * quotMat π w M))

def H4 : Prop := -- Part 4: Explicit 3-vertex directed counterexample with undirected quotient
    (Function.Surjective π₃ ∧
      A₃.charpoly = Polynomial.X ^ 3 ∧
      ((charMat π₃)ᵀ * A₃ * charMat π₃)ᵀ = (charMat π₃)ᵀ * A₃ * charMat π₃ ∧
      (quotMat π₃ (fun _ => 1) A₃).charpoly =
        (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ∧
      (∀ r : ℝ, A₃.charpoly.eval r = 0 → r = 0) ∧
      (quotMat π₃ (fun _ => 1) A₃).charpoly.eval (-(1 / 2 : ℝ)) = 0 ∧
      (quotMat π₃ (fun _ => 1) A₃).charpoly.eval (1 : ℝ) = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_250934.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_250934_R1
