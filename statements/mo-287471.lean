import Mathlib

/-! Source: https://mathoverflow.net/questions/287471 -/

namespace OMA.S_mo_287471

open Polynomial Matrix

noncomputable def specialize {n : ℕ} (x : ℝ)
    (a : Matrix (Fin n) (Fin n) ℂ[X]) : Matrix (Fin n) (Fin n) ℂ :=
  a.map (eval (x : ℂ))

noncomputable def posCount {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  (a.charpoly.roots.filter fun z => 0 < z.re).card

noncomputable def negCount {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  (a.charpoly.roots.filter fun z => z.re < 0).card

noncomputable def polyAdjoint {n : ℕ} (u : Matrix (Fin n) (Fin n) ℂ[X]) :
    Matrix (Fin n) (Fin n) ℂ[X] :=
  fun i j => (u j i).map (starRingEnd ℂ)

/-- Is pointwise dominance of both inertia counts sufficient for a polynomial
congruence to the prescribed diagonal polynomial matrix? -/
theorem main :
    ∀ (n : ℕ) (a : Matrix (Fin n) (Fin n) ℂ[X]) (d : Fin n → ℝ[X]),
      let diag := diagonal (fun i => (d i).map Complex.ofRealHom)
      (∀ x : ℝ, (specialize x a).IsHermitian) →
      (∀ x : ℝ,
        posCount (specialize x a) ≤ posCount (specialize x diag) ∧
        negCount (specialize x a) ≤ negCount (specialize x diag)) →
      ∃ u : Matrix (Fin n) (Fin n) ℂ[X], a = u * diag * polyAdjoint u := by sorry

end OMA.S_mo_287471
