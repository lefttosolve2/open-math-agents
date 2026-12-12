import ResidualPrimePool

/-!
# The 147 named exceptions for x² + y² + 125z²

The list comes from the A187054 reduction by @perturbedmuffin and its finite
split by @AaronChapman (original PRs 130795 and 225835). We verify membership,
squarefreeness, the interval and the exact failure of representation for each
entry. The endpoint also has exactly 23 distinct inert primes of odd valuation
across the admissible odd third coordinates.
-/

namespace TernaryObstructions
open Finset

/-- Squarefree exceptions in the upstream finite interval, in increasing order. -/
def namedExceptions : List ℕ := [167, 191, 239, 263, 311, 335, 383, 391, 407, 447, 455, 479, 503, 527,
    543, 551, 559, 599, 623, 631, 671, 695, 719, 727, 743, 767, 807, 815,
    839, 887, 895, 911, 951, 959, 983, 1031, 1055, 1063, 1103, 1119, 1391, 1455,
    1551, 1559, 1599, 1623, 1631, 1895, 1951, 1959, 2063, 2071, 2103, 2127, 2287, 2391,
    2423, 2463, 2567, 2631, 2687, 2759, 2823, 2903, 2911, 2919, 3039, 3071, 3279, 3391,
    3407, 3743, 3783, 3839, 3911, 4127, 4391, 4415, 4759, 4799, 4863, 4919, 5039, 5063,
    5255, 5279, 5295, 5423, 5495, 5655, 5855, 6023, 6047, 6095, 6263, 6887, 7151, 7511,
    7607, 7759, 7799, 8255, 8295, 8447, 8495, 8687, 8927, 9023, 9143, 9551, 9743, 9791,
    9959, 9983, 10055, 11031, 11119, 11303, 11567, 12791, 13079, 14327, 14495, 15095, 17927, 17999,
    18143, 19055, 19295, 20303, 20639, 21455, 22751, 23663, 25583, 26855, 32871, 33647, 34831, 35495,
    40655, 43895, 45743, 47103, 79847, 85655, 211055]

private def primeObstructions (r : ℕ) : Finset ℕ :=
  r.primeFactors.filter fun p => p%4=3 ∧ Odd (padicValNat p r)

private def trials (n : ℕ) : Finset ℕ := (range ((n/125).sqrt+1)).filter Odd

private theorem mem_trials {n z : ℕ} : z ∈ trials n ↔ Odd z ∧ 125*z^2≤n := by
  rw [trials,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide : 0<125)]
  simp only [sq,mul_comm 125,and_comm]

private def verified (n : ℕ) : Prop :=
  119<n ∧ n≤211055 ∧ n%8=7 ∧ Squarefree n ∧
    ∀ z∈trials n, (primeObstructions (n-125*z^2)).Nonempty

private instance (n : ℕ) : Decidable (verified n) := by unfold verified; infer_instance

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem table_valid : ∀ n∈namedExceptions, verified n := by decide +kernel

/-- Every listed integer meets all conditions of the finite squarefree step and
fails representation by the ternary form. -/
theorem named_exception_spec {n : ℕ} (h : n∈namedExceptions) :
    119<n ∧ n≤211055 ∧ Squarefree n ∧ n%8=7 ∧ ¬∃ x y z : ℕ, n=x^2+y^2+125*z^2 := by
  obtain ⟨lo,hi,mod8,sf,certificate⟩ := table_valid n h
  refine ⟨lo,hi,sf,mod8,(nonrepresentation_iff_odd_obstructions mod8).mpr ?_⟩
  intro z odd fits
  obtain ⟨p,hp⟩ := certificate z (mem_trials.mpr ⟨odd,fits⟩)
  exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem named_exceptions_length : namedExceptions.length=147 ∧ namedExceptions.Nodup := by decide +kernel

theorem last_named_exception : IsGreatest {n : ℕ | n∈namedExceptions} 211055 :=
  ⟨by decide +kernel,fun _ h => (named_exception_spec h).2.1⟩

theorem last_not_represented : ¬∃ x y z : ℕ, 211055=x^2+y^2+125*z^2 :=
  (named_exception_spec last_named_exception.1).2.2.2.2

/-- The original finite coverage statement supplies the other direction of the
classification. Its list of hypotheses is explicit to keep the implication usable
independently of the catalog proof module. -/
theorem classify_given_finite_coverage
    (coverage : ∀ n : ℕ, 119<n → n≤211055 → Squarefree n → n%8=7 → n∉namedExceptions →
      ∃ x y z : ℕ, n=x^2+y^2+125*z^2)
    {n : ℕ} (lo : 119<n) (hi : n≤211055) (sf : Squarefree n) (mod8 : n%8=7) :
    (¬∃ x y z : ℕ, n=x^2+y^2+125*z^2) ↔ n∈namedExceptions := by
  constructor
  · intro bad
    by_contra h
    exact bad (coverage n lo hi sf mod8 h)
  · exact fun h => (named_exception_spec h).2.2.2.2

private theorem oddValuationPrimes_eq_by_trial (n : ℕ) :
    oddValuationPrimes n = (trials n).biUnion fun z => primeObstructions (n-125*z^2) := by
  ext p
  rw [mem_oddValuationPrimes,mem_biUnion]
  constructor
  · rintro ⟨pp,h3,z,odd,fits,ho⟩
    refine ⟨z,mem_trials.mpr ⟨odd,fits⟩,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,?_,?_⟩,h3,ho⟩⟩
    · by_contra no
      simp [padicValNat.eq_zero_of_not_dvd no] at ho
    · intro eq
      simp [eq,padicValNat_zero_right] at ho
  · rintro ⟨z,hz,h⟩
    obtain ⟨fact,h3,ho⟩ := mem_filter.mp h
    obtain ⟨odd,fits⟩ := mem_trials.mp hz
    exact ⟨Nat.prime_of_mem_primeFactors fact,h3,z,odd,fits,ho⟩

/-- The complete union over the 21 possible odd coordinates at the endpoint. -/
def endpointPrimes : Finset ℕ := {3,7,11,23,31,59,67,71,79,107,127,179,211,239,283,311,487,503,1663,1931,2999,4831,5531}

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem last_odd_valuation_primes : oddValuationPrimes 211055 = endpointPrimes := by
  rw [oddValuationPrimes_eq_by_trial]
  decide +kernel

theorem last_has_twenty_three_primes : (oddValuationPrimes 211055).card=23 := by
  rw [last_odd_valuation_primes]
  decide +kernel

end TernaryObstructions
