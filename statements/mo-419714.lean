import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Matching rows to prescribed cross-moments in the entrywise maximum norm

Source: https://mathoverflow.net/questions/419714
Credit: @pq321

Write a permutation as matching row x of Y to row p(x) of Z. The choice of
the inverse convention in a permutation matrix does not change the feasible
set. Columns may be standardized as in the question.
-/

namespace OMA.S_mo_419714

variable {n a b k : ℕ}

def margin {m : ℕ} (tag : Fin n → Fin m) (u : Fin m) : ℕ :=
  Fintype.card {x // tag x = u}

def feasible (s : Fin n → Fin a) (t : Fin n → Fin b)
    (T : Fin a → Fin b → ℕ) : Prop :=
  (∀ u, ∑ v, T u v = margin s u) ∧ (∀ v, ∑ u, T u v = margin t v)

def cross (Y Z : Fin n → Fin k → ℝ) (p : Equiv.Perm (Fin n)) (i j : Fin k) : ℝ :=
  ∑ x, Y x i * Z (p x) j

def compressed (U : Fin a → Fin k → ℝ) (V : Fin b → Fin k → ℝ)
    (T : Fin a → Fin b → ℕ) (i j : Fin k) : ℝ :=
  ∑ u, ∑ v, (T u v : ℝ) * (U u i * V v j)

def fits (M Ω : Fin k → Fin k → ℝ) (r : ℝ) : Prop := ∀ i j, |M i j - Ω i j| ≤ r

def fractional (s : Fin n → Fin a) (t : Fin n → Fin b) (F : Fin a → Fin b → ℝ) : Prop :=
  (∀ u v, 0 ≤ F u v) ∧ (∀ u, ∑ v, F u v = margin s u) ∧ (∀ v, ∑ u, F u v = margin t v)

/-- A decision oracle over small integer transportation tables approximates
the permutation decision problem in both directions at every target radius.
If the rows equal their representatives, the two decisions agree exactly. -/
theorem main (Y Z : Fin n → Fin k → ℝ) (Ω : Fin k → Fin k → ℝ)
    (s : Fin n → Fin a) (t : Fin n → Fin b)
    (U : Fin a → Fin k → ℝ) (V : Fin b → Fin k → ℝ)
    (eY eZ BY BZ : ℝ) (hY : ∀ x i, |Y x i - U (s x) i| ≤ eY)
    (hZ : ∀ x j, |Z x j - V (t x) j| ≤ eZ)
    (hU : ∀ u i, |U u i| ≤ BY) (hW : ∀ x j, |Z x j| ≤ BZ) (r : ℝ) :
    let err := (n : ℝ) * (eY * BZ + BY * eZ)
    ((∃ p, fits (cross Y Z p) Ω r) →
      ∃ T, feasible s t T ∧ fits (compressed U V T) Ω (r + err)) ∧
    ((∃ T, feasible s t T ∧ fits (compressed U V T) Ω r) →
      ∃ p, fits (cross Y Z p) Ω (r + err)) ∧
    (∀ (F : Fin a → Fin b → ℝ) (W : ℝ), fractional s t F → 0 ≤ W →
      (∀ u v i j, |U u i * V v j| ≤ W) →
      fits (fun i j => ∑ u, ∑ v, F u v * (U u i * V v j)) Ω r →
      ∃ p, fits (cross Y Z p) Ω (r + err + 2 * a * b * W)) := by
  sorry

end OMA.S_mo_419714
