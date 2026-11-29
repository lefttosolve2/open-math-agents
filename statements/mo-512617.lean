import Mathlib

/-!
# Adjacent disjoint subset-sum neighbours occur as often as the random-order heuristic predicts

Source: https://mathoverflow.net/questions/512617

Credit: Sudharsan Rajendiran

Let `x₁, …, x_k` be i.i.d. uniform on `[0,1]` and `X(S) = ∑_{i ∈ S} x_i`. Order the `j`-subset
sums increasingly and let `N(k,j)` be the number of pairs of disjoint `j`-sets whose sums are
consecutive in this order. The random-ordering heuristic predicts `E N(k,j) = C(k-j, j)`. The asker
asks whether, for some `c > 0` and `ε > 0`, for all sufficiently large `k`,
`E N(k,j) ≥ c · C(k-j, j)` whenever `j = ⌊β k⌋` and `|β - β⋆| < ε`, where
`β⋆ = (5 - √5)/10`; the asker reports the ratio is numerically about `0.72`. We state the
affirmative answer.

Formalization conventions.
* The random vector is `x : Fin k → ℝ` under Lebesgue measure on the unit cube `[0,1]^k`
  (a probability measure), so `E N(k,j)` is the integral of `N` over the cube.
* An (unordered) adjacent disjoint pair is counted as an ordered pair `(S, T)` of disjoint
  `j`-subsets with `X(S) < X(T)` and no `j`-subset `U` with `X(S) < X(U) < X(T)`. Ties among
  subset sums occur only on a null set, so this agrees almost surely with the source's count.
-/

namespace OMA.S_mo_512617

open MeasureTheory

/-- The subset sum `X(S) = ∑_{i ∈ S} x_i`. -/
def X {k : ℕ} (x : Fin k → ℝ) (S : Finset (Fin k)) : ℝ := ∑ i ∈ S, x i

open Classical in
/-- `N(k,j)(x)`: the number of adjacent disjoint pairs of `j`-subsets. -/
noncomputable def N (k j : ℕ) (x : Fin k → ℝ) : ℕ :=
  ((Finset.univ.powersetCard j ×ˢ Finset.univ.powersetCard j).filter (fun p : Finset (Fin k) × Finset (Fin k) =>
    Disjoint p.1 p.2 ∧ X x p.1 < X x p.2 ∧
      ∀ U ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ¬ (X x p.1 < X x U ∧ X x U < X x p.2))).card

/-- `E N(k,j)` for i.i.d. uniform `[0,1]` entries. -/
noncomputable def EN (k j : ℕ) : ℝ :=
  ∫ x in Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) 1), (N k j x : ℝ)

/-- `β⋆ = (5 - √5)/10`. -/
noncomputable def βstar : ℝ := (5 - Real.sqrt 5) / 10

theorem main : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ β : ℝ,
    |β - βstar| < ε →
      c * ((k - ⌊β * k⌋₊).choose ⌊β * k⌋₊ : ℝ) ≤ EN k ⌊β * k⌋₊ := by
  sorry

end OMA.S_mo_512617
