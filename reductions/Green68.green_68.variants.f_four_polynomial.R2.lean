import FormalConjectures.GreensOpenProblems.«68»

-- Reduction Green68.green_68.variants.f_four_polynomial.R2 of Ben Green's Open Problem 68 — f four polynomial
-- Credit: @eetswa7
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2

/-
Both steps remain hypotheses in this file. H1 asks for an inverse theorem
entirely in dimension three. H2 asks for a finite incidence estimate with
one absolute constant and no epsilon loss.

Why include cubics? For odd p take b with -b nonsquare and take all points
(s,x,x^2+b/s) with s a nonzero square. This is a cap of size p(p-1)/2.
Each fixed s gives a parabola. On a line with varying s write x=m*s+c.
Three intersections would give m^2 = -b/(s1*s2*s3) by divided differences.
Any nonzero quadric meets this cap in at most 6p points, by substituting
and clearing s^2. The result is nonzero since the graph has irreducible
equation s*z-s*x^2-b of degree three. So H1 with only quadrics is false.

Approach to H2. Write n = u*p^2. In each hyperplane choose the surface
giving the largest intersection, ignoring intersections of size O(p).
Work separately by degree. Join hyperplanes whose forms restrict to
proportional forms on their common plane with no rational line factor.
The intended edge bound is O(p^(15/2)). For nonproportional restrictions
a common neighbor gives a line factor of a member of their pencil, so
there are O(p^3) common neighbors. A denser graph should give a large
family of sections of a single global form by polynomial interpolation.
For the cubic case the two geometric singular points have different
tangent ranks, which constrains such a global form.

With that edge bound, use Cauchy-Schwarz over the points of the cap.
Ordinary pairs contribute O(1) points by Bezout. For exceptional pairs
use the second moment of the number of cap points on a random plane,
which has mean at most u and variance at most u. This suggests an average
intersection bound O(p*u^(3/4)) for u at least one, giving the fourth
power in both hypotheses.
-/

-- Inverse problem in dimension three. The exceptional surfaces include
-- the graphs z = x^2 + b/s and their images under projective transformations.
def H1 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime],
    ∀ B : Finset (Fin 3 → ZMod p), Green68.MeetsLinesInAtMost 2 B →
      (∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 →
         (F.totalDegree ≤ 2 ∨
           ∃ (s x z w : MvPolynomial (Fin 3) (ZMod p)) (b : ZMod p),
             b ≠ 0 ∧ s.totalDegree ≤ 1 ∧ x.totalDegree ≤ 1 ∧
             z.totalDegree ≤ 1 ∧ w.totalDegree ≤ 1 ∧
             (∀ i j k l : ZMod p, i • s + j • x + k • z + l • w = 0 →
               i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0) ∧
             F = s * z * w - s * x ^ 2 - MvPolynomial.C b * w ^ 3) →
         (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ K * p * B.card ^ 3) →
      (B.card : ℝ) ≤ C * (p : ℝ) ^ (1 + ε)

-- A large affine hyperplane section with limited concentration on each surface.
def H2 : Prop :=
  ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], ∀ A : Finset (Fin 4 → ZMod p),
    Green68.MeetsLinesInAtMost 2 A →
    ∃ (B : Finset (Fin 3 → ZMod p)) (φ : (Fin 3 → ZMod p) →ᵃ[ZMod p] (Fin 4 → ZMod p)),
      Function.Injective φ ∧ (∀ y, y ∈ B ↔ φ y ∈ A) ∧
      Green68.MeetsLinesInAtMost 2 B ∧ A.card ≤ 2 * p * B.card ∧
      ∀ F : MvPolynomial (Fin 3) (ZMod p), F ≠ 0 →
        (F.totalDegree ≤ 2 ∨
          ∃ (s x z w : MvPolynomial (Fin 3) (ZMod p)) (b : ZMod p),
            b ≠ 0 ∧ s.totalDegree ≤ 1 ∧ x.totalDegree ≤ 1 ∧
            z.totalDegree ≤ 1 ∧ w.totalDegree ≤ 1 ∧
            (∀ i j k l : ZMod p, i • s + j • x + k • z + l • w = 0 →
              i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0) ∧
            F = s * z * w - s * x ^ 2 - MvPolynomial.C b * w ^ 3) →
        (B.filter fun y => MvPolynomial.eval y F = 0).card ^ 4 ≤ K * p * B.card ^ 3

theorem main : H1 → H2 → type_of% @Green68.green_68.variants.f_four_polynomial := by
  rintro hinv ⟨K, hsec⟩ ε hε
  obtain ⟨C, hC⟩ := hinv K ε hε
  refine ⟨2 * C, ?_⟩
  intro p hp
  let S := {n : ℕ | ∃ A : Finset (Fin 4 → ZMod p),
    A.card = n ∧ Green68.MeetsLinesInAtMost 2 A}
  have hne : S.Nonempty := by
    refine ⟨0, ∅, rfl, ?_⟩
    intro s hs hcard
    have h := Finset.card_le_card hs
    rw [Finset.card_empty] at h
    omega
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card (Fin 4 → ZMod p), ?_⟩
    rintro _ ⟨A, rfl, _⟩
    exact Finset.card_le_univ A
  obtain ⟨A, hsize, hcap⟩ := Nat.sSup_mem hne hbdd
  obtain ⟨B, _, _, _, hB, hlarge, hsparse⟩ := hsec p A hcap
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  change (sSup S : ℕ) ≤ (2 * C) * (p : ℝ) ^ (2 + ε)
  rw [← hsize]
  calc
    (A.card : ℝ) ≤ 2 * (p : ℝ) * B.card := by exact_mod_cast hlarge
    _ ≤ 2 * (p : ℝ) * (C * (p : ℝ) ^ (1 + ε)) :=
      mul_le_mul_of_nonneg_left (hC p B hB hsparse) (by positivity)
    _ = (2 * C) * (p : ℝ) ^ (2 + ε) := by
      rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add hpos 1 (1 + ε), Real.rpow_one]
      ring

end OMA.R_Green68_green_68_variants_f_four_polynomial_R2
