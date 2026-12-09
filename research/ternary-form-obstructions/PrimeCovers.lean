import TernarySharpCovers
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace TernaryObstructions.SharpCovers

/-- The nineteen-prime obstruction pattern persists for arbitrarily large
prime inputs. Every representation of such an input must pass the first
twenty-one odd choices of third coordinate. -/
theorem arbitrarily_large_primes_with_nineteen_obstructions (B : ℕ) :
    ∃ n > B, n.Prime ∧ n % 8 = 7 ∧
      (∀ i < 21, 2 ≤ (primeSet.filter (fun p =>
        Odd (padicValNat p (n - 125*(2*i+1)^2)))).card) ∧
      ∀ x y z : ℕ, n = x^2 + y^2 + 125*z^2 → 43 ≤ z := by
  have cop : offset.Coprime period := by decide +kernel
  obtain ⟨n, hn, prime, residue⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B offset) (q := period) (a := offset)
      (by decide) cop
  have hn' : offset ≤ n := (le_max_right B offset).trans hn.le
  obtain ⟨k, rfl⟩ := (Nat.modEq_iff_exists_eq_add hn').mp residue.symm
  obtain ⟨_, mod8, cover⟩ := nineteen_prime_progression.2.2.2 k
  exact ⟨_, (le_max_left B offset).trans_lt hn, prime, mod8, cover,
    progression_coordinate_bound k⟩

end TernaryObstructions.SharpCovers
