import Mathlib

/-!
# Volume of a neighborhood of singular matrices

Source: https://mathoverflow.net/questions/311350
Credit: @marcusbuffett

The distance is the Euclidean (Frobenius) distance on matrix entries.
The volume is product Lebesgue measure. The grid parameter can be chosen
on the order of the reciprocal radius, giving a bound linear in the radius
as it tends to zero.
-/

namespace OMA.S_mo_311350

open MeasureTheory
open scoped ENNReal

def neighborhood (n : ℕ) (ε : ℝ) : Set (Fin n → Fin n → ℝ) :=
  {B | ∃ A : Matrix (Fin n) (Fin n) ℝ, A.det = 0 ∧
    (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) ∧
    dist (WithLp.toLp 2 (fun p : Fin n × Fin n => B p.1 p.2) :
      EuclideanSpace ℝ (Fin n × Fin n))
      (WithLp.toLp 2 (fun p : Fin n × Fin n => A p.1 p.2)) < ε}

theorem main : ∀ (n m : ℕ), 0 < m → ∀ ε : ℝ, 0 < ε →
    volume (neighborhood n ε) ≤
      (n : ℝ≥0∞) * (2 * (m : ℝ≥0∞) + 1) ^ (n * n - 1) *
        ENNReal.ofReal (2 * (ε + (2 * n + 1) / m)) ^ (n * n) := by
  sorry

end OMA.S_mo_311350
