import Mathlib

/-!
# Independent measurement noise need not permit consistent distribution learning

MathOverflow question 232234 asks for a consistent learner from noisy
probability-vector reports. Answer 232632 points out the dependence on the
noise model. This tests universal consistency in an independent finite
measurement model, even when the learner receives the channel. Each report
is the normalized likelihood vector of a measurement outcome. Consistency
in probability of probability-vector estimates would imply convergence of
the expected first coordinate, since those estimates are bounded.
https://mathoverflow.net/questions/232234
-/

namespace OMA.S_mo_232234

open scoped BigOperators

abbrev Law := Fin 3 → ℚ
abbrev Channel := Fin 3 → Fin 2 → ℚ

def law (p : Law) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

def channel (K : Channel) : Prop :=
  (∀ i y, 0 < K i y) ∧ (∀ i, ∑ y, K i y = 1) ∧
    ∃ i j y, K i y ≠ K j y

def report (K : Channel) (y : Fin 2) : Law :=
  fun i => K i y / ∑ j, K j y

def outcomeMass (K : Channel) (p : Law) (y : Fin 2) : ℚ :=
  ∑ i, p i * K i y

noncomputable def expectedFirst (K : Channel) (p : Law)
    (learn : ∀ n : ℕ, (Fin n → Law) → Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ∑ s : Fin n → Fin 2,
    (↑(∏ j, outcomeMass K p (s j)) : ℝ) * learn n (fun j => report K (s j)) 0

theorem main :
    ∀ K : Channel, channel K →
      ∃ learn : ∀ n : ℕ, (Fin n → Law) → Fin 3 → ℝ,
        (∀ n reports, (∀ i, 0 ≤ learn n reports i) ∧ ∑ i, learn n reports i = 1) ∧
        ∀ p : Law, law p →
          Filter.Tendsto (expectedFirst K p learn) Filter.atTop (nhds (↑(p 0) : ℝ)) := by
  sorry

end OMA.S_mo_232234
