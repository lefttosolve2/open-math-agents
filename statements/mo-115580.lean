import Mathlib

/-!
# Asymptotic distribution of the signed prime-counting sum

Source: https://mathoverflow.net/questions/115580 (Mustafa Said, CC BY-SA 3.0)
Credit: @0u-Y

The question asks for estimates and asymptotic information about F as the
cutoff tends to infinity. It proposes no particular asymptotic equivalent.
We give two unconditional asymptotics and an exact criterion for pointwise
sublinear growth. The cutoff X is integral since real cutoffs have the same
sum as their floors.

Among 2 ≤ n ≤ X, every moving set of o(log X) integer values captures
only o(X) occurrences of F(n). In particular |F(n)| exceeds any nonnegative
integer threshold t(X) = o(log X) on a set of relative size tending to one.
At the same time, every moving residue class modulo q(X) captures
asymptotically X / q(X) occurrences whenever 1 ≤ q(X) = o(log X).
The statement includes finite error bounds for both estimates.

The final two clauses make precise the connection with alternating sums of
primes suggested in comments on the question. Credit to @gjervis-max
for the earlier cutoff identity and sign observation on Left to Solve
(desk note 642809). Whether F(X) = o(X) pointwise is left open.
-/

namespace OMA.S_mo_115580

open Filter Topology

def F (x : ℕ) : ℤ := ∑ n ∈ Finset.Icc 2 x, (-1 : ℤ) ^ n.primeCounting

def A (x : ℕ) : ℤ :=
  ∑ p ∈ (Finset.Icc 2 x).filter Nat.Prime, (-1 : ℤ) ^ p.primeCounting * p

def hits (x : ℕ) (s : Finset ℤ) : ℕ :=
  ((Finset.Icc 2 x).filter (fun n ↦ F n ∈ s)).card

def residues (x q : ℕ) (r : ℤ) : ℕ :=
  ((Finset.Icc 2 x).filter (fun n ↦ (q : ℤ) ∣ F n - r)).card

theorem main :
    (∀ (x : ℕ) (s : Finset ℤ), hits x s ≤ s.card * (x.primeCounting + 1)) ∧
    (∀ (s : ℕ → Finset ℤ),
      Tendsto (fun x ↦ ((s x).card : ℝ) / Real.log x) atTop (𝓝 0) →
      Tendsto (fun x ↦ (hits x (s x) : ℝ) / x) atTop (𝓝 0)) ∧
    (∀ (t : ℕ → ℕ),
      Tendsto (fun x ↦ (t x : ℝ) / Real.log x) atTop (𝓝 0) →
      Tendsto (fun x ↦ (hits x (Finset.Icc (-(t x : ℤ)) (t x)) : ℝ) / x) atTop (𝓝 0)) ∧
    (∀ (x q : ℕ) (r : ℤ), 1 ≤ x → 0 < q →
      |(q : ℤ) * residues x q r - ((x : ℤ) - 1)| ≤ ((x.primeCounting : ℤ) + 1) * q) ∧
    (∀ (q : ℕ → ℕ) (r : ℕ → ℤ), (∀ x, 0 < q x) →
      Tendsto (fun x ↦ (q x : ℝ) / Real.log x) atTop (𝓝 0) →
      Tendsto (fun x ↦ (q x : ℝ) * residues x (q x) (r x) / x) atTop (𝓝 1)) ∧
    (∀ n : ℕ, 1 ≤ n → F n = (-1 : ℤ) ^ n.primeCounting * (n + 1) - 2 - 2 * A n) ∧
    (Tendsto (fun x : ℕ ↦ (F x : ℝ) / x) atTop (𝓝 0) ↔
      Tendsto (fun x : ℕ ↦ 2 * |(A x : ℝ)| / x) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_115580
