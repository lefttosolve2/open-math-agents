import Research.FixedBaseSolutionDensity
import Research.WeightedPrimeSieve

open Finset

namespace PrimeProductDecay

/-- Primes equal to one modulo any fixed D ≥ 2 supply arbitrarily large reciprocal mass. -/
theorem exists_one_mod_mass (D : ℕ) (hD : 2 ≤ D) (C : ℝ) :
    ∃ B : Finset Nat.Primes, (∀ q ∈ B, q.val % D = 1) ∧ C < ∑ q ∈ B, (1:ℝ)/q := by
  classical
  have : NeZero D := ⟨by omega⟩
  have big : ∃ N : ℕ, C < ∑ i ∈ range N,
      if i.Prime ∧ (i : ZMod D) = 1 then (1:ℝ)/i else 0 := by
    by_contra! bound
    apply A327468.prime_reciprocals_in_progression (1 : ZMod D) isUnit_one
    exact summable_of_sum_range_le (fun i => by split_ifs <;> positivity) bound
  obtain ⟨N,hN⟩ := big
  let S := (range N).filter fun i : ℕ => i.Prime ∧ (i : ZMod D) = 1
  have hs (i : S) : i.val.Prime ∧ (i.val : ZMod D) = 1 := (mem_filter.mp i.property).2
  let e : S ↪ Nat.Primes := ⟨fun i => ⟨i.val,(hs i).1⟩, fun i j h => Subtype.ext (congrArg (fun q : Nat.Primes => q.val) h)⟩
  refine ⟨S.attach.map e, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := mem_map.mp hq
    change i.val % D = 1
    simpa only [Nat.mod_eq_of_lt (show 1<D by omega)] using (ZMod.natCast_eq_natCast_iff' i.val 1 D).mp (by simpa only [Nat.cast_one] using (hs i).2)
  · rw [sum_map]
    change C < ∑ i ∈ S.attach, (1:ℝ)/i.val
    rw [sum_attach S (fun i => (1:ℝ)/i)]
    simpa [S, sum_filter] using hN

end PrimeProductDecay
