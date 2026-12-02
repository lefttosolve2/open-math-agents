import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Density of sociable cycles with sum divisible by ten

Source: https://oeis.org/A292217 (Zoltan Galantai, 2017).
Cycle ordering: https://djm.cc/sociable.txt (David Moews).
Credit: @John2305

Moews orders cycles by their least member. A cutoff on that member counts each
cycle once, regardless of its length. The period is the first positive return
time, so repeated traversals of a perfect number or an amicable pair are excluded.
-/

namespace OMA.S_oeis_a292217

def aliquot (m : ℕ) : ℕ := ∑ d ∈ m.properDivisors, d

/-- A positive least member of a cycle of length greater than two.
Mathlib gives a nonperiodic point minimal period zero. -/
def IsCycleMinimum (m : ℕ) : Prop :=
  0 < m ∧ 2 < Function.minimalPeriod aliquot m ∧
    ∀ i < Function.minimalPeriod aliquot m, m ≤ aliquot^[i] m

/-- Sum of the entries in one traversal starting at `m`. -/
noncomputable def cycleSum (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (Function.minimalPeriod aliquot m), aliquot^[i] m

noncomputable def cyclesUpTo (bound : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (bound + 1)).filter IsCycleMinimum

noncomputable def proportion (bound : ℕ) : ℝ :=
  let cycles := cyclesUpTo bound
  ((cycles.filter (fun m => 10 ∣ cycleSum m)).card : ℝ) / (cycles.card : ℝ)

theorem main : Filter.Tendsto proportion Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a292217