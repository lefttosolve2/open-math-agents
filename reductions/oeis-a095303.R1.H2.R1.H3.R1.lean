import OMAReductions.R_oeis_a095303_R1_H2_R1
import Mathlib

/-! Katz and Pratt, *On the Lebesgue–Nagell equation x² − 2 = yᵖ*,
arXiv:2507.12397v3, Theorems 1.2–1.4, restrict nontrivial prime exponents to
84 candidates. This alone does not bound composite exponents. The second input
is fixed-exponent finiteness: the integral points on each of the 84 curves
X² = Zᵖ + 2 are finite by Siegel's theorem (Zᵖ + 2 is squarefree and p ≥ 17).
Neither literature input is assumed as a Lean axiom; they are the two steps.
-/

namespace OMA.R_oeis_a095303_R1_H2_R1_H3_R1

def H1 : Prop := ∀ root base prime : ℕ, prime.Prime → Odd prime → base % 8 = 7 →
  root ^ 2 = base ^ prime + 2 → prime ∈ (Finset.Icc 17 911).filter
    (fun candidate : ℕ => candidate.Prime ∧ candidate % 24 ∈ ({13, 17, 19, 23} : Finset ℕ))

def H2 : Prop := ∀ prime ∈ (Finset.Icc 17 911).filter
    (fun candidate : ℕ => candidate.Prime ∧ candidate % 24 ∈ ({13, 17, 19, 23} : Finset ℕ)),
  Set.Finite {base : ℕ | base % 8 = 7 ∧ ∃ root : ℕ, root ^ 2 = base ^ prime + 2}

set_option maxRecDepth 4096 in
theorem candidate_count : ((Finset.Icc 17 911).filter (fun candidate : ℕ =>
    candidate.Prime ∧ candidate % 24 ∈ ({13, 17, 19, 23} : Finset ℕ))).card = 84 := by
  decide +kernel

theorem odd_power_mod_eight {base power : ℕ} (residue : base % 8 = 7) (odd : Odd power) :
    base ^ power % 8 = 7 := by
  obtain ⟨half, rfl⟩ := odd
  have baseCong : base ≡ 7 [MOD 8] := by simpa [Nat.ModEq] using residue
  have squareCong : base ^ 2 ≡ 1 [MOD 8] := (baseCong.pow 2).trans (by decide)
  simpa [Nat.ModEq, pow_succ, pow_mul, pow_two] using (squareCong.pow half).mul baseCong

theorem descend_at_divisor {root base exponent divisor : ℕ} (residue : base % 8 = 7)
    (odd : Odd exponent) (equation : root ^ 2 = base ^ exponent + 2) (factor : divisor ∣ exponent) :
    ∃ cofactor, exponent = divisor * cofactor ∧ Odd divisor ∧
      base ^ cofactor % 8 = 7 ∧ root ^ 2 = (base ^ cofactor) ^ divisor + 2 := by
  obtain ⟨cofactor, rfl⟩ := factor
  obtain ⟨oddDivisor, oddCofactor⟩ := Nat.odd_mul.mp odd
  refine ⟨cofactor, rfl, oddDivisor, odd_power_mod_eight residue oddCofactor, ?_⟩
  simpa only [← pow_mul, Nat.mul_comm cofactor divisor] using equation

theorem main : H1 → H2 → OMA.R_oeis_a095303_R1_H2_R1.H3 := by
  intro primeRestriction fixedFinite
  let primes := (Finset.Icc 17 911).filter (fun candidate : ℕ =>
    candidate.Prime ∧ candidate % 24 ∈ ({13, 17, 19, 23} : Finset ℕ))
  let bases := fun prime : ℕ => {base : ℕ | base % 8 = 7 ∧ ∃ root : ℕ, root ^ 2 = base ^ prime + 2}
  have finiteBases : (⋃ prime ∈ (primes : Set ℕ), bases prime).Finite :=
    primes.finite_toSet.biUnion (fun prime member => fixedFinite prime member)
  obtain ⟨height, bounded⟩ := finiteBases.bddAbove
  refine ⟨max 1 (911 * Nat.log 7 height), ?_⟩
  intro root base exponent _ residue odd equation
  by_cases trivial : exponent = 1
  · rw [trivial]
    exact le_max_left _ _
  obtain ⟨prime, primeProof, divides⟩ := Nat.exists_prime_and_dvd trivial
  obtain ⟨cofactor, factor, oddPrime, raisedResidue, raisedEq⟩ :=
    descend_at_divisor residue odd equation divides
  have member : prime ∈ primes := primeRestriction root _ prime primeProof oddPrime raisedResidue raisedEq
  have primeBound : prime ≤ 911 := (Finset.mem_Icc.mp (Finset.mem_filter.mp member).1).2
  have raisedMember : base ^ cofactor ∈ bases prime := ⟨raisedResidue, root, raisedEq⟩
  have raisedBound : base ^ cofactor ≤ height := bounded (Set.mem_iUnion₂.mpr ⟨prime, member, raisedMember⟩)
  have baseLower : 7 ≤ base := residue ▸ Nat.mod_le base 8
  have cofactorBound : cofactor ≤ Nat.log 7 height := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left baseLower cofactor).trans raisedBound)
  exact factor ▸ (Nat.mul_le_mul primeBound cofactorBound).trans (le_max_right _ _)

end OMA.R_oeis_a095303_R1_H2_R1_H3_R1
