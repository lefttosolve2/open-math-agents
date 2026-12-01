import Mathlib

/-! # Density of smooth functions in the local Sobolev space (MathOverflow 152672)

Question: for every u in W^{k,p}_loc(Ω), is there a sequence u_n in C^∞(Ω) with
u_n → u in W^{k,p}(V) for every compact V ⊆ Ω?

Reading taken:
* Ω is an arbitrary open subset of ℝ^d, k is any natural number, functions are real valued.
* 1 ≤ p < ∞. The asker relies on the density of C^∞(Ω) in W^{k,p}(Ω), the Meyers-Serrin
  theorem, whose range of exponents is exactly this one.
* One sequence must work for all compact V at once.
* u in W^{k,p}_loc(Ω) means: for every list l of coordinate directions of length at most k
  there is a weak derivative g l on Ω which lies in L^p(V) for every compact V ⊆ Ω,
  with g [] = u. Ordered lists replace multi-indices.
* Convergence in W^{k,p}(V) means that every derivative of order at most k converges
  in L^p(V).
-/

namespace OMA.S_mo_152672

open MeasureTheory Filter
open scoped Topology ContDiff

/-- Iterated classical derivative of `f` along a list of coordinate directions. -/
noncomputable def coordD {d : ℕ} (l : List (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  l.foldr (fun i h x => fderiv ℝ h x (EuclideanSpace.single i 1)) f

/-- `g` is the weak derivative of `u` on `Ω` along the list of directions `l`. -/
def IsWeakDeriv {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (l : List (Fin d))
    (u g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω →
      ∫ x in Ω, u x * coordD l φ x = (-1 : ℝ) ^ l.length * ∫ x in Ω, g x * φ x

theorem main :
    ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))), IsOpen Ω →
    ∀ (k : ℕ) (p : ENNReal), 1 ≤ p → p ≠ ⊤ →
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : List (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      g [] = u →
      (∀ l : List (Fin d), l.length ≤ k →
        (∀ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V → V ⊆ Ω →
          MemLp (g l) p (volume.restrict V)) ∧ IsWeakDeriv Ω l u (g l)) →
      ∃ w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ n, ContDiffOn ℝ ∞ (w n) Ω) ∧
        ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V → V ⊆ Ω →
          ∀ l : List (Fin d), l.length ≤ k →
            Tendsto (fun n => eLpNorm (fun x => coordD l (w n) x - g l x) p (volume.restrict V))
              atTop (𝓝 0) := by
  sorry

end OMA.S_mo_152672
