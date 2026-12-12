import OMAStatements.S_mo_119611
import Mathlib

namespace OMA.P119611

open scoped ArithmeticFunction.sigma
open OMA.S_mo_119611

def sg (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

lemma sg_eq (n : ℕ) : σ 1 n = sg n := by
  simp [sg, ArithmeticFunction.sigma_apply]

set_option maxHeartbeats 4000000 in
lemma check : ∀ n ∈ Finset.range 301, 0 < n →
    (sg (sg n - n) = n ↔ (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128)) := by
  decide +kernel

end OMA.P119611

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n hn hle
  have := OMA.P119611.check n (Finset.mem_range.2 (by omega)) hn
  simpa [OMA.P119611.sg_eq] using this
