import OMAReductions.R_oeis_a293660_R1

/-!
# Base-seven circular primes as multiplicative orbits
Write M = 7^L-1. Rotation is multiplication by seven or its inverse modulo M.
If a prime divisor of M divides a circular prime then it divides every rotation.
All rotations must then equal that same prime, forcing equal digits.
Consequently all nonconstant circular-prime words give all-prime orbits of units.
Credit: @billylubanski
-/
namespace OMA.R_oeis_a293660_R1_H2_R1
open OMA.S_oeis_a293660

/-- The canonical digit word yields an all-prime unit orbit in the interval [0,M). -/
def H1 : Prop :=
  ∀ n, IsCircularPrime n → ¬ HasEqualDigits n →
    ∃ L : ℕ, 0 < L ∧ n < 7^L-1 ∧ n.Coprime (7^L-1) ∧
      ∀ k : ℕ, ((7^k*n) % (7^L-1)).Prime

/-- The arithmetic question uses only least nonnegative residues of a cyclic subgroup coset.
Every such orbit with a representative above the proposed maximum must hit a nonprime. -/
def H2 : Prop :=
  ∀ (L x : ℕ), 0 < L → x < 7^L-1 → x.Coprime (7^L-1) → 13143449029 < x →
    ∃ k : ℕ, ¬ ((7^k*x) % (7^L-1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a293660_R1.H2 := by
  rintro orbit hit n ⟨prime, distinct⟩
  obtain ⟨L,hL,bound,unit,all⟩ := orbit n prime distinct
  by_contra! big
  obtain ⟨k,bad⟩ := hit L n hL bound unit big
  exact bad (all k)
end OMA.R_oeis_a293660_R1_H2_R1
