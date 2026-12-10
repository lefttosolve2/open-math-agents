import Research.CubefullVaryingExponents
import Research.UniformDensityNeighbors
import Research.WeightedPrimeSieve

/-!
# Sparse cubefull neighbors with varying prime support

Allow each base to choose any exponent having at most k distinct repeated
prime divisors. For a cubefull predecessor of a positive power, or a cubefull
successor of an odd power, the adjacent base has at most k+1 prime factors of
multiplicity one. Their identities can vary. A weighted sieve modulo prime
squares proves uniform upper density zero and gives arbitrarily long gaps.

The local weight is one half on the p−1 residue classes divisible by p exactly
once, and one on all other classes. The Chinese remainder theorem factors the
average over a complete block. Divergence of the sum of prime reciprocals
makes the product of local averages arbitrarily small.
-/

open Finset
open scoped BigOperators Function
namespace CubeCheck.Density

private def hits (p : ℕ) : Finset (ZMod (p^2)) :=
  (Ico 1 p).image fun j => (↑(p*j) : ZMod (p^2))

private theorem hits_card {p : ℕ} (prime : p.Prime) : (hits p).card=p-1 := by
  unfold hits
  rw [card_image_of_injOn]
  · simp
  intro a ha b hb eq
  have ab : p*a < p^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left (mem_Ico.mp ha).2 prime.pos
  have bb : p*b < p^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hb).2 prime.pos
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ab,Nat.mod_eq_of_lt bb] at eq
  exact Nat.eq_of_mul_eq_mul_left prime.pos eq

private theorem simple_of_hit {p n : ℕ} (prime : p.Prime) (hit : (n : ZMod (p^2))∈hits p) :
    p ∣ n ∧ ¬p^2 ∣ n := by
  obtain ⟨j,hj,eq⟩ := mem_image.mp hit
  obtain ⟨pos,small⟩ := mem_Ico.mp hj
  have pm := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  have modp := pm.of_dvd (dvd_pow_self _ (by decide : 2≠0))
  have pj : p ∣ p*j := dvd_mul_right _ _
  refine ⟨Nat.modEq_zero_iff_dvd.mp (modp.symm.trans (Nat.modEq_zero_iff_dvd.mpr pj)),?_⟩
  intro d
  have hd := Nat.modEq_zero_iff_dvd.mp (pm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  have high : p^2 ≤ p*j := Nat.le_of_dvd (Nat.mul_pos prime.pos pos) hd
  have low := Nat.mul_lt_mul_of_pos_left small prime.pos
  exact (not_le_of_gt low) (by simpa only [pow_two] using high)

/-- Integers whose prime divisors all occur at least twice, apart from at most
k exceptions. The exceptional primes may vary with the integer. -/
def FewSimple (k : ℕ) : Set ℕ := {n | ∃ P : Finset ℕ, P.card ≤ k ∧ SquarefullAway P n}

/-- The exceptional prime set can change at every integer. -/
theorem few_simple_zero_density (k : ℕ) : UniformBlockDensity.ZeroDensity (FewSimple k) := by
  apply WeightedPrimeSieve.zero_density (FewSimple k) (fun p => hits p.val) k
  · intro δ pos
    obtain ⟨B,small⟩ := PrimeProductDecay.exists_weighted_product_lt pos
    exact ⟨B,fun p _ => (hits_card p.property).ge,small⟩
  · rintro n ⟨P,size,away⟩
    refine ⟨P,size,fun p hit => ?_⟩
    obtain ⟨dvd,nd⟩ := simple_of_hit p.property hit
    by_contra absent
    have nz : n≠0 := by rintro rfl; exact nd (dvd_zero _)
    exact nd (away _ (Nat.mem_primeFactors.mpr ⟨p.property,dvd,nz⟩) absent)

/-- The exceptional primes here are precisely the prime squares dividing the exponent. -/
def repeatedPrimes (m : ℕ) : Finset ℕ := m.primeFactors.filter fun p => p^2∣m

/-- The exponent can be chosen independently for each base and is unrestricted
in size. Only the number of distinct prime squares dividing it is bounded. -/
def admissibleBases (k : ℕ) : Set ℕ := {a | 2≤a ∧ ∃ m : ℕ, 0 < m ∧
  (repeatedPrimes m).card≤k ∧ (Cubefull (a^m-1) ∨ (Odd m ∧ Cubefull (a^m+1)))}

private theorem subset_shifts (k : ℕ) : admissibleBases k ⊆
    {a : ℕ | 2≤a ∧ (a-1∈FewSimple (k+1) ∨ a+1∈FewSimple (k+1))} := by
  rintro a ⟨lo,m,mp,size,side⟩
  have support : ∀ q, q.Prime → q^2 ∣ m → q∈repeatedPrimes m := by
    intro q qp sq
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,(dvd_pow_self q (by decide : 2≠0)).trans sq,mp.ne'⟩,sq⟩
  refine ⟨lo,?_⟩
  rcases side with below | above
  · have card := card_insert_le 2 (repeatedPrimes m)
    exact Or.inl ⟨insert 2 (repeatedPrimes m),by omega,squarefull_away_below_of_positive (insert 2 (repeatedPrimes m)) lo mp
      (Or.inl (mem_insert_self _ _)) (fun q hq d => mem_insert_of_mem (support q hq d)) below⟩
  · exact Or.inr ⟨repeatedPrimes m,by omega,squarefull_away_above _ lo above.1 support above.2⟩

/-- For each fixed k the bases have uniform upper density zero, even when
both the exponent and all of its repeated prime factors change with the base. -/
theorem admissible_bases_zero_density (k : ℕ) :
    UniformBlockDensity.ZeroDensity (admissibleBases k) := by
  have neigh := UniformBlockDensity.zeroDensity_neighbors (few_simple_zero_density (k+1))
  intro ε pos
  obtain ⟨N,hn⟩ := neigh ε pos
  refine ⟨N,fun b n long => ?_⟩
  apply le_trans _ (hn b n long)
  exact_mod_cast UniformBlockDensity.count_mono_set (subset_shifts k) b n

/-- Arbitrarily long intervals, arbitrarily far out, exclude every admissible
power simultaneously. -/
theorem arbitrarily_long_gaps (k L lower : ℕ) :
    ∃ b ≥ lower, ∀ j<L, b+j∉admissibleBases k :=
  UniformBlockDensity.gaps_of_zero_density (admissible_bases_zero_density k) L lower

end CubeCheck.Density

#print axioms CubeCheck.Density.few_simple_zero_density
#print axioms CubeCheck.Density.admissible_bases_zero_density
#print axioms CubeCheck.Density.arbitrarily_long_gaps
