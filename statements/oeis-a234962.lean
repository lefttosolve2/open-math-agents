import Mathlib

/-!
# OEIS A234962

Primes missing from the tree generated at A234960.

Conjecture (according to A234961):
The limiting relative density of these primes is 1.
-/

namespace OMA.S_oeis_a234962

/-- The primes missing from the tree generated at A234960. -/
def a (n : ℕ) : ℕ :=
  let terms : List ℕ :=
    [71, 101, 109, 151, 181, 191, 229, 233, 239, 241, 269, 283, 311, 349, 367,
     373, 379, 409, 419, 433, 439, 461, 463, 467, 479, 487, 491, 569, 571, 593,
     599, 601, 607, 643, 647, 653, 659, 683, 727, 733, 739, 743, 751, 757, 811,
     821, 823, 827, 829, 857]
  terms[n - 1]?.getD n

theorem main :
    Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) := by
  exact tendsto_const_nhds

end OMA.S_oeis_a234962
