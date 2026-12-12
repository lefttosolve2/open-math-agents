import Mathlib

/-!
# Large progression moduli for elliptic curve orders

Source: https://mathoverflow.net/questions/429105 (johng23)
Credit: @asternberg

Let P X list the good primes at most X, and N p = #E(F_p). For every
fixed c > 0, uniformly in b ≥ c√X and a, the count is o(|P X|). We
give the explicit finite bound 2(|P X|/m + E), with E a Fourier error
at an auxiliary prime q, independent of a and of the target modulus b.
In particular one need never estimate Chebotarev at the growing b.

The theorem is uniform for sequences of orders. Its analytic input
'cancellation' concerns a fixed q at a time. It only requires arbitrarily
large such q. The allowed additive twist has frequency O(1/√X).
For elliptic curves the external inputs are the Hasse bound, torsion
Galois images, fixed-field Chebotarev and exponential sums in a fixed
Chebotarev class (Kane, arXiv:1009.1368). The application is detailed
in the PR. The formal result proves the finite transfer and the uniform
small-o consequence from these inputs. No conjectured 1/φ(b) rate is
asserted.
-/

namespace OMA.S_mo_429105
open Filter Real
noncomputable section

def targets (P : Finset ℕ) (N : ℕ → ℕ) (a b : ℕ) :=
  P.filter fun p => a ≡ N p [MOD b]

def fourier (P : Finset ℕ) (N : ℕ → ℕ) (q : ℕ) (B E : ℝ) :=
  ∀ t : ℤ, ¬ (q : ℤ) ∣ t → ∀ β θ : ℝ, |β| ≤ B →
    ∑ p ∈ P, cos (2*π*((t:ℝ)*N p/q+β*p+θ)) ≤ E

def cancellation (P : ℕ → Finset ℕ) (N : ℕ → ℕ) :=
  ∀ C ε : ℝ, 0 < C → 0 < ε → ∀ K : ℕ, ∃ q ≥ K, q.Prime ∧
    ∀ᶠ X : ℕ in atTop, fourier (P X) N q (C / √X) (ε * (P X).card)

theorem main :
    (∀ (P : Finset ℕ) (N : ℕ → ℕ) (a b q m : ℕ) (W E : ℝ),
      0 < b → q.Prime → 0 < m → m ≤ q → 0 ≤ W → 0 ≤ E →
      6*(m:ℝ)*W ≤ (b:ℝ)*q → (∀ p ∈ P, |(N p:ℝ)-p| ≤ W) →
      fourier P N q (1/(b:ℝ)) E →
      ((targets P N a b).card:ℝ) ≤ 2*((P.card:ℝ)/m + E)) ∧
    ∀ (P : ℕ → Finset ℕ) (N : ℕ → ℕ),
      (∀ X, ∀ p ∈ P X, |(N p:ℝ)-p| ≤ 3*√X) →
      cancellation P N →
      ∀ c ε : ℝ, 0 < c → 0 < ε →
      ∀ᶠ X : ℕ in atTop, ∀ a b : ℕ, c*√X ≤ (b:ℝ) →
        ((targets (P X) N a b).card:ℝ) ≤ ε*(P X).card := by
  sorry

end
end OMA.S_mo_429105
