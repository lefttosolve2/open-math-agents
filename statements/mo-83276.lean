import Mathlib

/-!
# Linear relations with small coefficients

Source: https://mathoverflow.net/questions/83276
Credit: @bufoproover

For `1 ≤ i,j ≤ n`, let `e[i,j]` be the vector in `ℝ^(n²)` with a 1 in
entry `(n - 1)i + j` and zeros elsewhere. The entry numbering is one-based
and uses the formula as printed: a Lean coordinate `k` has entry number
`k.val + 1`. For `1 ≤ a < b ≤ n` and `1 ≤ c < d ≤ n`, let
`v[a,b,c,d] = e[a,c] + e[b,d] - e[a,d] - e[b,c]`.

Choose `M` distinct vectors of this form uniformly without replacement,
so each `M`-element subset of the set of resulting vectors is equally
likely. A sample succeeds if `v[1,2,1,2]` is exactly the sum of its
sampled vectors weighted by real coefficients in the closed interval
`[-10, 10]`, one coefficient per sampled vector.

The source asks how large `M` must be and, in particular, whether this is
already possible with high probability on the proposed basis scale
`n² log n`. The affirmative statement at that scale is that there is a
constant `C > 0` such that, for every natural-valued sample size sequence
`M(n)` that eventually satisfies `n ≥ 2`, `M(n)` at most the number of
available vectors, and `M(n) ≥ C n² log n`, the success probability tends
to one as `n` tends to infinity. The logarithm is natural. This does not
assert an optimal sample size. The source also asks more generally for a
theory of linear relations or bases with small coefficients; that broader
request is not a single proposition.
-/

namespace OMA.S_mo_83276

open Filter

abbrev Coordinates (n : ℕ) := Fin (n ^ 2) → ℝ

noncomputable def coordinateVector (n i j : ℕ) : Coordinates n :=
  fun k => if k.val + 1 = (n - 1) * i + j then 1 else 0

noncomputable def rectangleVector (n a b c d : ℕ) : Coordinates n :=
  coordinateVector n a c + coordinateVector n b d -
    coordinateVector n a d - coordinateVector n b c

noncomputable def rectangleFamily (n : ℕ) : Finset (Coordinates n) := by
  classical
  let indices := Finset.Icc (1 : ℕ) n
  let pairs := (indices.product indices).filter (fun p => p.1 < p.2)
  exact (pairs.product pairs).image (fun p =>
    rectangleVector n p.1.1 p.1.2 p.2.1 p.2.2)

def representsTarget (n : ℕ) (s : Finset (Coordinates n)) : Prop :=
  ∃ coeff : (↥s) → ℝ,
    (∀ v : ↥s, -10 ≤ coeff v ∧ coeff v ≤ 10) ∧
    rectangleVector n 1 2 1 2 = s.attach.sum (fun v => coeff v • v.val)

noncomputable def successProbability (n m : ℕ) : ℝ := by
  classical
  letI : MeasurableSpace (Finset (Coordinates n)) := ⊤
  let samples := (rectangleFamily n).powersetCard m
  exact (ProbabilityTheory.uniformOn
    (↑samples : Set (Finset (Coordinates n))) {s | representsTarget n s}).toReal

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ M : ℕ → ℕ,
        (∀ᶠ n in atTop,
          2 ≤ n ∧ M n ≤ (rectangleFamily n).card ∧
            C * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (M n : ℝ)) →
        Tendsto (fun n => successProbability n (M n)) atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_mo_83276
