import Mathlib

/-!
# Counting generators and all elements by coefficient height

Source: https://mathoverflow.net/questions/20798 (Dror Speiser)
Credit: @asternberg

The height is the maximum absolute coefficient of the primitive
integral minimal polynomial, not a separate maximum at each embedding.
For all elements the main constant sums over ALL intermediate fields,
including the rationals. For generators only the top field contributes.

The arithmetic argument uses the ordinary primitive-pair lattice sieve.
Its inputs are exposed in 'sieve'. On F of degree f the norm form of a
primitive pair representing x, after content removal, is the primitive
polynomial of x raised to f/[ℚ(x):ℚ]. Thus the sieve counts 'ambient',
including elements of smaller degree with the power inside the norm.

Index nonzero integral ideals by increasing norm, starting at 0. The
integer weights are ideal Möbius values. Lattice counts include the
fixed sum over ideal classes and division by the number of roots of
unity. For ideal i, the volume term is v X² / norm(i)². The standard
Lipschitz counting error has exponent s = 2−1/D for D ≥ max(2,[K:ℚ]).
The bound remains valid for large ideals where only the volume term
remains. One can use any common exponent 1 < s ≤ 2 for which the
inputs hold. The PR supplies the geometric argument for these inputs,
including boundedness of the archimedean region.

Lean proves the summation and the change of height at proper subfields,
giving both error bounds from the lattice data. In particular no
generator-counting asymptotic is assumed.
-/

namespace OMA.S_mo_20798
open Polynomial Module Real
open scoped IntermediateField
noncomputable section
variable {K : Type} [Field K] [NumberField K]
abbrev Sub (K : Type) [Field K] [NumberField K] := IntermediateField ℚ K
def poly (p : K → ℤ[X]) (a : K) := (p a).map (Int.castRingHom ℂ)
def primitive (p : K → ℤ[X]) :=
  ∀ a, (p a).IsPrimitive ∧ aeval a (p a) = 0 ∧ p a ≠ 0 ∧
    (p a).natDegree = finrank ℚ ℚ⟮a⟯
def allSmall (p : K → ℤ[X]) (x : ℝ) := {a | (poly p a).supNorm < x}
def gens (p : K → ℤ[X]) (F : Sub K) (x : ℝ) :=
  {a | ℚ⟮a⟯ = F ∧ (poly p a).supNorm < x}
def ambient (p : K → ℤ[X]) (F : Sub K) (x : ℝ) :=
  {a | ℚ⟮a⟯ ≤ F ∧ ∃ r : ℕ, 0 < r ∧ r * finrank ℚ ℚ⟮a⟯ = finrank ℚ F ∧
    ((poly p a)^r).supNorm < x}

def sieve (p : K → ℤ[X]) (F : Sub K) (s c : ℝ) :=
  ∃ (μ : ℕ → ℤ) (N : ℕ → ℕ) (L : ℕ → ℝ → ℝ) (v H : ℝ),
    0 < c ∧ 0 < v ∧ 0 ≤ H ∧ (∀ i, |(μ i:ℝ)| ≤ 1) ∧
    HasSum (fun i => (μ i:ℝ) * (v / (N i:ℝ)^2)) c ∧
    ∀ x : ℝ, 1 ≤ x → (ambient p F x).Finite ∧
      HasSum (fun i => (μ i:ℝ) * L i x) ((ambient p F x).ncard:ℝ) ∧
      ∀ i, |L i x - v / (N i:ℝ)^2 * x^2| ≤ H * (x / (i+1:ℝ))^s

theorem main : ∀ (K : Type) [Field K] [NumberField K] [Fintype (Sub K)]
    (p : K → ℤ[X]) (s : ℝ) (c : Sub K → ℝ),
    primitive p → 1 < s → s ≤ 2 → (∀ F, sieve p F s (c F)) →
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      (allSmall p x).Finite ∧
      |((allSmall p x).ncard:ℝ) - (∑ F, c F)*x^2| ≤ C*x^s ∧
      ∀ F, |((gens p F x).ncard:ℝ) - c F*x^2| ≤ C*x^s := by
  sorry

end
end OMA.S_mo_20798
