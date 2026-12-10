import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

namespace FibonacciLayerExamples

/-- The second level for seven has a unique inert payer. Both prime factors
pass the modulo-three test, while only the second one is four modulo five. -/
theorem seven_second_layer :
    Nat.fib 49 / Nat.fib 7 = 97*6168709 ∧
    Nat.Prime 97 ∧ Nat.Prime 6168709 ∧
    (∀ q : ℕ, q.Prime → q ∣ Nat.fib 49 / Nat.fib 7 →
      q%3=1 ∧ ((q%5=2 ∨ q%5=3) ↔ q=97) ∧ (49 ∣ q+1 ↔ q=97)) ∧
    (97:ℕ)+1=2*7^2 ∧ 6168709%5=4 := by
  have f : Nat.fib 49 / Nat.fib 7 = 97*6168709 := by decide +kernel
  have a : Nat.Prime 97 := by norm_num
  have b : Nat.Prime 6168709 := by norm_num
  refine ⟨f,a,b,?_,by decide,by decide⟩
  intro q qp div
  rw [f] at div
  rcases qp.dvd_mul.mp div with d|d
  · have e := a.eq_one_or_self_of_dvd q d
    rcases e with e|rfl
    · exact (qp.ne_one e).elim
    · decide
  · have e := b.eq_one_or_self_of_dvd q d
    rcases e with e|rfl
    · exact (qp.ne_one e).elim
    · decide

end FibonacciLayerExamples

#print axioms FibonacciLayerExamples.seven_second_layer
