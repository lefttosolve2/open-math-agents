import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fintype.CardEmbedding

/-!
Source: https://mathoverflow.net/questions/19486

For a rook board with a distinguished first row, fix that row to successive
colors before counting Latin rectangles. Each reduced count supplies an
interpolation sample after multiplication by a falling factorial. Colors
below the row width supply zero samples without enumeration.
-/
namespace OMA.S_mo_19486
abbrev Completion (n m q : ℕ) (b : Fin m ↪ Fin q) :=
  { f : Fin n → Fin m → Fin q //
    (∀ i, Function.Injective (f i)) ∧
    (∀ j, Function.Injective (fun i => f i j)) ∧ (∀ i j, f i j ≠ b j) }

noncomputable def sample (n m q : ℕ) : ℕ :=
  if h : m ≤ q then q.descFactorial m * Nat.card (Completion n m q (Fin.castLEEmb h)) else 0

theorem main : ∀ n m : ℕ,
    (∀ q, Nat.card (Σ b : Fin m ↪ Fin q, Completion n m q b) = sample n m q) ∧
    (∀ P : Polynomial ℚ, P.degree < ↑((n+1)*m+1) →
      (∀ q : ℕ, P.eval (q : ℚ) = (Nat.card (Σ b : Fin m ↪ Fin q, Completion n m q b) : ℚ)) →
      P = Lagrange.interpolate (Finset.range ((n+1)*m+1)) (fun q : ℕ => (q : ℚ))
        (fun q => (sample n m q : ℚ))) := by
  sorry
end OMA.S_mo_19486
