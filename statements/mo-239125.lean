import Mathlib

/-!
# The waste fraction in a uniformly scheduled queue network

https://mathoverflow.net/questions/239125

The question suggests that the expected finite-horizon waste fraction depends on
the two success probabilities only through their ratio. A slot is wasted when
its selected queue is empty after the arrival step and before the service step.
The probabilities are 1 − ε₁ for arrival and 1 − ε₂ for successful service.
The recursion averages each slot over independent arrival, queue and service choices.
-/

open scoped BigOperators

namespace OMA.S_mo_239125

noncomputable def expectedWasted {L : ℕ} (arrival service : ℝ) : ℕ → (Fin L → ℕ) → ℝ
  | 0, _ => 0
  | n + 1, queues =>
      let afterArrival (a : Option (Fin L)) (j : Fin L) :=
        queues j + if a = some j then 1 else 0
      let cost (a : Option (Fin L)) (i : Fin L) : ℝ :=
        (if afterArrival a i = 0 then 1 else 0) +
        (1 - service) * expectedWasted arrival service n (afterArrival a) +
        service * expectedWasted arrival service n
          (fun j => if j = i then afterArrival a j - 1 else afterArrival a j)
      (∑ i : Fin L, ((1 - arrival) * cost none i +
        (arrival / L) * ∑ j : Fin L, cost (some j) i)) / L

noncomputable def expectedFraction (L n : ℕ) (arrival service : ℝ) : ℝ :=
  expectedWasted arrival service n (fun _ : Fin L => 0) / n

theorem main :
    ∀ L n : ℕ, 0 < L → 0 < n →
      ∀ a b c d : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Ioc 0 1 →
        c ∈ Set.Icc 0 1 → d ∈ Set.Ioc 0 1 →
        a / b = c / d → expectedFraction L n a b = expectedFraction L n c d := by
  sorry

end OMA.S_mo_239125
