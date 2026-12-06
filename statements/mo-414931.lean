import Mathlib

/-!
# Fourier-uniform subsets with excess four-term arithmetic progressions

The question asks how a cyclic set with small nonzero linear Fourier
coefficients can have many more four-term progressions than predicted from
density alone. Following the quadratic-phase construction discussed by Tao
and Gowers, we work directly in cyclic groups of prime order p.

Take all x such that the least residue of x² is less than 3 floor(δp/3).
For every fixed 0 < δ < 1/4, the set has limiting density δ, all its nonzero
normalized Fourier coefficients vanish uniformly, and its progression count
divided by p² tends to 8δ³/27. The count includes zero common differences.
The second conclusion gives a finite error bound at every odd prime.

The construction answers the cyclic-group question. In Tao's real-phase
exercise the coefficient of the quadratic is a fixed irrational number.
Here the phase is the canonical additive character of the prime field.

Question by Killua Zoldyck: https://mathoverflow.net/questions/414931
T. Tao, Higher Order Fourier Analysis, Exercises 1.3.4 and 1.3.5 (AMS, 2012).
W. T. Gowers, A new proof of Szemerédi's theorem for arithmetic
progressions of length four, Geom. Funct. Anal. 8 (1998), 529–551.
-/
noncomputable section
open Finset Filter
open scoped Topology
namespace OMA.S_mo_414931
variable {p : ℕ} [Fact p.Prime]

abbrev phase (x : ZMod p) : ℂ := ZMod.stdAddChar x

def mean {ι : Type*} [Fintype ι] (f : ι→ℂ) : ℂ :=
  (∑ x, f x) / (Fintype.card ι : ℂ)

def squareSet (p k : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun x => (x^2).val<k

/-- Pairs are (common difference, first term), including difference zero. -/
def progressions {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) : Finset (ZMod p × ZMod p) :=
  univ.filter fun v => v.2∈A ∧ v.2+v.1∈A ∧ v.2+2*v.1∈A ∧ v.2+3*v.1∈A

/-- Normalized additive Fourier coefficient. The positive sign in the character
just permutes the frequencies relative to the negative-sign convention. -/
def fourier (A : Finset (ZMod p)) (t : ZMod p) : ℂ :=
  mean fun x => if x∈A then phase (t*x) else 0

def width (δ : ℝ) (n : ℕ) := ⌊δ*n/3⌋₊

/-- The square-residue interval has asymptotic density δ. Every nonzero
normalized Fourier coefficient tends uniformly to zero along the primes.
The density of ordered four-term progressions tends to 8δ³/27. -/
def achieves (p : ℕ) [Fact p.Prime] (δ ε : ℝ) (A : Finset (ZMod p)) : Prop :=
    |(A.card:ℝ)/p-δ| < ε ∧
    (∀ t : ZMod p, t≠0 → ‖fourier A t‖<ε) ∧
    |((progressions A).card:ℝ)/(p:ℝ)^2-(8/27)*δ^3| < ε

theorem main :
    (∀ δ : ℝ, 0<δ → δ<1/4 →
      δ^4 < (8/27)*δ^3 ∧
      ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ p ≥ N, ∀ hp : Nat.Prime p,
        @achieves p ⟨hp⟩ δ ε (@squareSet p (3*width δ p) ⟨hp⟩)) ∧
    ∀ p : ℕ, ∀ hp : p.Prime, p ≠ 2 → ∀ m : ℕ, 12*m ≤ p →
      letI : Fact p.Prime := ⟨hp⟩
      |((progressions (squareSet p (3*m))).card:ℝ)/(p:ℝ)^2 -
        (8*(m:ℝ)^3+m)/(p:ℝ)^3| ≤ (3+2*Real.log p)^4*(Real.sqrt p)⁻¹ := by
  sorry

end OMA.S_mo_414931
