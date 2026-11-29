import Mathlib

/-!
# A threshold iteration as a rotation

Source: https://mathoverflow.net/questions/467195

The explicit term formula gives the finite minimum by taking the minimum
of its first `N+1` values. The limiting share above or at the threshold
is `1-c`, plus the frequency of exact hits. Exact hits contribute
`1/p` if the orbit hits the threshold and `p` is the least positive
integer with `p*c` integral. The value `p = 0` covers irrational `c`.
-/

namespace OMA.S_mo_467195

open Filter
open scoped Topology

noncomputable def orbit (c x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => if orbit c x n ≤ c then orbit c x n + (1 - c) else orbit c x n - c

noncomputable def upwardSteps (c x : ℝ) (n : ℕ) : ℤ :=
  max 0 (min (n : ℤ) (1 - ⌈x - (n : ℝ) * c⌉))

noncomputable def share (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact (Nat.count P N : ℝ) / N

def integralPeriod (c : ℝ) (n : ℕ) : Prop :=
  ∃ z : ℤ, (n : ℝ) * c = z

theorem main : ∀ (c x : ℝ), 0 < c → c < 1 →
    (∀ n, orbit c x n = x - (n : ℝ) * c + upwardSteps c x n) ∧
    ∃ p : ℕ, (∀ n, integralPeriod c n ↔ p ∣ n) ∧
      Tendsto (share (fun n => c ≤ orbit c x n)) atTop
        (𝓝 (1 - c + (by classical exact if ∃ n, orbit c x n = c then 1 / (p : ℝ) else 0))) := by
  sorry

end OMA.S_mo_467195
