import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Coprime.Basic

/-!
# A continued-fraction obstruction to the proposed Young–Fibonacci correspondence

Source: https://mathoverflow.net/questions/219943
Counterexample: https://mathoverflow.net/a/220344

The proposed correspondence assumes that every nonconstant period with entries 1 and 2 yields
a continued fraction with Lagrange number less than 3. We state the counterexample to this premise:
some such period admits, for a constant greater than 3, positive reduced rational approximants
with arbitrarily large denominators satisfying the defining Lagrange inequality.
-/

namespace OMA.S_mo_219943

/-- One application of the continued-fraction period to a real tail. -/
noncomputable def periodMap (word : List ℕ) (tail : ℝ) : ℝ :=
  word.foldr (fun (a : ℕ) x => 1 / ((a : ℝ) + x)) tail

theorem main :
    ∃ (word : List ℕ) (t L : ℝ),
      (∀ a ∈ word, a = 1 ∨ a = 2) ∧ 1 ∈ word ∧ 2 ∈ word ∧
      0 < t ∧ t = periodMap word t ∧ 3 < L ∧
      ∀ N : ℕ, ∃ p q : ℤ, 0 < p ∧ 0 < q ∧ (N : ℤ) ≤ q ∧ IsCoprime p q ∧
        |t - (p : ℝ) / (q : ℝ)| < 1 / (L * (q : ℝ) ^ 2) := by
  sorry

end OMA.S_mo_219943

