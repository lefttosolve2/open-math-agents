import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# An abstract Lax pair with two operator domains
Source: https://mathoverflow.net/questions/288744
Motivation: P. Lax, Integrals of nonlinear equations of evolution and solitary waves.

Here is a sufficient formulation for the mathematical question at the end.
Give D and X their own Banach norms, with inclusions i and j into H.
L(t) has fixed domain D. P(t) with domain X generates the invertible
propagator U(t,0). We use only its uniqueness property for classical
trajectories. V is the restriction of U to D, a homeomorphism in the
domain norm. On a dense core transported by V require a derivative in D,
the evolution equation in H, and L'v = P Lv - L Pv. The two witnesses
a,b specify exactly where P is evaluated. In particular Pv has to be in D
along these trajectories. The hypotheses can be imposed on any time interval
[0,T], using differentiable extensions at the ends.

We get intertwining on all of D, transport of eigenvectors, and equality of
the spectra. For the last conclusion we test bijectivity D → H of L-λi.
By bounded inversion between Banach spaces the inverse is then bounded
into D, hence into H. This argument also applies without self-adjointness,
compact embedding or differentiability of P in operator norm.
-/

open Set

namespace OMA.S_mo_288744

theorem main : ∀ {H D X : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : ℝ) (i : D →L[ℂ] H) (j : X →L[ℂ] H)
    (L dL : ℝ → D →L[ℂ] H) (P : ℝ → X →L[ℂ] H)
    (U : ℝ → H ≃L[ℂ] H) (V : ℝ → D ≃L[ℂ] D) (core : Set D),
    Dense core →
    (∀ x, V 0 x = x) →
    (∀ t ∈ Icc 0 T, ∀ x, i (V t x) = U t (i x)) →
    (∀ w : ℝ → H, ContinuousOn w (Icc 0 T) →
      (∀ t ∈ Ioo 0 T, ∃ z, j z = w t ∧ HasDerivAt w (P t z) t) →
      ∀ t ∈ Icc 0 T, w t = U t (w 0)) →
    (∀ t ∈ Icc 0 T, HasDerivAt (fun s => (L s).restrictScalars ℝ)
      ((dL t).restrictScalars ℝ) t) →
    (∀ x ∈ core, ContinuousOn (fun s => V s x) (Icc 0 T)) →
    (∀ x ∈ core, ∀ t ∈ Ioo 0 T, ∃ (y : D) (a b : X),
      HasDerivAt (fun s => V s x) y t ∧ j a = i (V t x) ∧ i y = P t a ∧
      j b = L t (V t x) ∧ dL t (V t x) = P t b - L t y) →
    ∀ t ∈ Icc 0 T, (∀ x, L t (V t x) = U t (L 0 x)) ∧
      (∀ l : ℂ, ∀ x, L t (V t x) = l • i (V t x) ↔ L 0 x = l • i x) ∧
      (∀ l : ℂ, Function.Bijective (fun x => L t x - l • i x) ↔
        Function.Bijective (fun x => L 0 x - l • i x)) := by
  sorry

end OMA.S_mo_288744
