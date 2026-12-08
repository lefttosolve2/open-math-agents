import Mathlib

/-!
# confusion about rational maps and Fatou components

Source: https://mathoverflow.net/questions/105046
Credit: @SirMacke

Source statement: "Let `f` be a rational map and let `U` be a connected but not simply connected
open subset of the Fatou set such that `f(U)` is simply connected and bounded away from infinity
as well. [...] Every component of `Ĉ - U` that intersects the Julia set must contain a pole."

Conventions (all on the Riemann sphere `Ĉ = OnePoint ℂ`):
* A rational map is a continuous self-map of `Ĉ` that agrees with some rational function
  `r ∈ ℂ(z)` at every finite point where the denominator of `r` does not vanish (the continuous
  extension is unique, and takes the value `∞` at the finite poles).
* The Fatou set is the largest open set on which the iterates `f^[n]` are equicontinuous
  (Beardon, *Iteration of Rational Functions*, Def. 3.1.3; equivalently, by Arzelà–Ascoli, form a
  normal family). Since `Ĉ` is compact Hausdorff, its unique compatible uniformity consists of the
  neighbourhoods of the diagonal, so equicontinuity (for the spherical metric) is stated with those.
  The Julia set is the complement of the Fatou set.
* A pole of `f` is a point of `Ĉ` that `f` sends to `∞`.
* "`f(U)` bounded away from infinity": `∞` is not in the closure of `f(U)`.
* A component of `Ĉ - U` is a connected component of the complement `Uᶜ`.
-/

namespace OMA.S_mo_105046

open Topology

/-- `f : Ĉ → Ĉ` is a rational map: it is continuous and agrees with a rational function
`r ∈ ℂ(z)` at every finite point where the denominator of `r` does not vanish. -/
def IsRationalMap (f : OnePoint ℂ → OnePoint ℂ) : Prop :=
  Continuous f ∧ ∃ r : RatFunc ℂ, ∀ z : ℂ, r.denom.eval z ≠ 0 →
    f (z : OnePoint ℂ) = ((r.eval (RingHom.id ℂ) z : ℂ) : OnePoint ℂ)

/-- The family of iterates of `f` is equicontinuous at `x` (with respect to the unique uniformity
of the compact Hausdorff space `Ĉ`, whose entourages are the neighbourhoods of the diagonal). -/
def IteratesEquicontinuousAt (f : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) : Prop :=
  ∀ W ∈ 𝓝ˢ (Set.diagonal (OnePoint ℂ)), ∃ V ∈ 𝓝 x, ∀ n : ℕ, ∀ y ∈ V, (f^[n] x, f^[n] y) ∈ W

/-- The Fatou set of `f`: the points having a neighbourhood on which the iterates of `f` are
equicontinuous. -/
def fatouSet (f : OnePoint ℂ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  {z | ∃ N ∈ 𝓝 z, ∀ x ∈ N, IteratesEquicontinuousAt f x}

/-- The Julia set of `f`: the complement of the Fatou set. -/
def juliaSet (f : OnePoint ℂ → OnePoint ℂ) : Set (OnePoint ℂ) :=
  (fatouSet f)ᶜ

theorem main : ∀ f : OnePoint ℂ → OnePoint ℂ, IsRationalMap f →
    ∀ U : Set (OnePoint ℂ), IsOpen U → U ⊆ fatouSet f →
      IsConnected U → ¬ SimplyConnectedSpace U →
      SimplyConnectedSpace (f '' U) → OnePoint.infty ∉ closure (f '' U) →
      ∀ x ∈ Uᶜ, (connectedComponentIn Uᶜ x ∩ juliaSet f).Nonempty →
        ∃ z ∈ connectedComponentIn Uᶜ x, f z = OnePoint.infty := by
  sorry

end OMA.S_mo_105046
