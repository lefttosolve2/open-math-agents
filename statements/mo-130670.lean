import Mathlib

/-!
# Error bound on matrix-vector multiplication

Claim: for a symmetric positive definite real matrix `A`, a nonzero vector `p`,
and any perturbation `ΔA`, with `lam` the smallest eigenvalue of `A`,
`‖ΔA p‖₂ / ‖A p‖₂ ≤ (‖ΔA‖₂ ‖p‖₂) / (lam ‖p‖₂) ≤ ‖ΔA‖_F / lam`,
where `‖ΔA‖₂` is the spectral (operator 2-) norm and `‖ΔA‖_F` the Frobenius norm.

Source: https://mathoverflow.net/questions/130670

-- Credit: @max-otc
-/

namespace OMA.S_mo_130670

/-- Euclidean (2-) norm of a vector. -/
noncomputable def vecNorm2 {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, v i ^ 2)

/-- Spectral norm (operator norm induced by the Euclidean norm). -/
noncomputable def opNorm2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {c : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ c = vecNorm2 (M.mulVec x) / vecNorm2 x}

/-- Frobenius norm. -/
noncomputable def frobNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, M i j ^ 2)

theorem main :
    ∀ (n : ℕ) (A ΔA : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ)
      (hA : A.PosDef),
      p ≠ 0 →
      vecNorm2 (ΔA.mulVec p) / vecNorm2 (A.mulVec p) ≤
          (opNorm2 ΔA * vecNorm2 p) /
            ((⨅ i, hA.isHermitian.eigenvalues i) * vecNorm2 p) ∧
      (opNorm2 ΔA * vecNorm2 p) /
          ((⨅ i, hA.isHermitian.eigenvalues i) * vecNorm2 p) ≤
        frobNorm ΔA / (⨅ i, hA.isHermitian.eigenvalues i) := by
  sorry

end OMA.S_mo_130670
