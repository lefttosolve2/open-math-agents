import Mathlib

/-!
# Erdos–Turan inequality for complex numbers

Source: https://mathoverflow.net/questions/414387
Credit: @zhoubobby

Each row has the point zero and N symmetric pairs. Frequencies are integers,
so angular distribution is modulo 2π. Weyl's criterion for the symmetric
angular multiset reduces to the vanishing of its normalized cosine sums.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_414387

theorem main :
    ∀ (height angle : (N : ℕ) → Fin N → ℝ) (M : ℕ → ℕ),
    (∀ N i, 0 < height N i) →
    (∀ N i, 0 < angle N i) →
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ N : ℕ in atTop, a * (N : ℝ) ≤ (M N : ℝ) ∧ (M N : ℝ) ≤ b * N) →
    (∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m < M N →
        |1 + 2 * ∑ i : Fin N,
          Real.exp (-(height N i * (m : ℝ))) * Real.cos (angle N i * m)| ≤
          C * Real.exp (-(m : ℝ))) →
    ∀ k : ℕ, 0 < k →
      Tendsto (fun N : ℕ =>
        (1 + 2 * ∑ i : Fin N, Real.cos (angle N i * (k : ℝ))) /
          (2 * (N : ℝ) + 1)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_414387
