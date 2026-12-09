import Mathlib

/-!
# Classifications of projective representations of $SO(N)$ and $SO(N)\times Z_2^T$

Source: https://mathoverflow.net/questions/270375
Credit: @SirMacke

The question asks for $H^2(SO(N),U(1))$ and $H^2(SO(N)\times Z_2^T,U(1))$, where $Z_2^T = \{1, g\}$
and $g$ acts anti-unitarily, i.e. by complex conjugation on the coefficients $U(1)$.
Projective (unitary/anti-unitary) representations of a topological group are classified by
the measurable (Borel, Moore) cohomology group $H^2$ with coefficients in $U(1)$
(continuous cocycles do not suffice: e.g. the spinor class of $SO(3)$ has no continuous cocycle).
So we work with Borel-measurable cochains $G \times G \to U(1)$ (`Circle`), where an element `x` with
`σ x ≠ 1` acts on `U(1)` by complex conjugation `z ↦ z⁻¹` and all others act trivially.

Rather than building the quotient group, `H2IsoTo σ A` says that $H^2 \cong A$: there is a map
from cochains to `A` that is additive on cocycles, surjective from the cocycles, and whose kernel on
the cocycles is exactly the coboundaries (so it induces an isomorphism $Z^2/B^2 \cong A$).

The answer the asker arrives at (question and their follow-up comments; the first part is
attributed there to arXiv 1206.2642): $H^2(SO(N),U(1)) \cong \mathbb{Z}_2$ (the spinor class;
standard reading: $N \ge 3$, as $SO(1)$ is trivial and $SO(2) \cong U(1)$ has no spinor
representation) and $H^2(SO(N)\times Z_2^T,U(1)) \cong \mathbb{Z}_2^2$ (asserted known for $N = 2, 3$
in the question; stated here for every $N \ge 2$, including the even $N$ the question asks about).
`SO(N)` is `Matrix.specialOrthogonalGroup (Fin N) ℝ` with the Borel σ-algebra of its topology
as a matrix group, `U(1)` is `Circle` with its Borel σ-algebra; `Z_2^T` is `Multiplicative (ZMod 2)` with the discrete one.
-/

namespace OMA.S_mo_270375

noncomputable section

/-- `U(1)` carries its Borel σ-algebra. -/
instance : MeasurableSpace Circle := borel Circle

/-- `SO(N)` carries the Borel σ-algebra of its topology as a matrix group. -/
instance (N : ℕ) : MeasurableSpace (Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
  borel (Matrix.specialOrthogonalGroup (Fin N) ℝ)

/-- `x` acts on `U(1)` trivially if `σ x = 1` and by complex conjugation otherwise. -/
def act {G : Type*} [Group G] (σ : G →* Multiplicative (ZMod 2)) (x : G) (z : Circle) : Circle :=
  if σ x = 1 then z else z⁻¹

/-- A Borel-measurable 2-cocycle of `G` with coefficients in `U(1)` twisted by `σ`. -/
def IsCocycle {G : Type*} [Group G] [MeasurableSpace G] (σ : G →* Multiplicative (ZMod 2))
    (ω : G × G → Circle) : Prop :=
  Measurable ω ∧
    ∀ x y z : G, ω (x, y) * ω (x * y, z) = act σ x (ω (y, z)) * ω (x, y * z)

/-- A 2-coboundary of a Borel-measurable 1-cochain. -/
def IsCoboundary {G : Type*} [Group G] [MeasurableSpace G] (σ : G →* Multiplicative (ZMod 2))
    (ω : G × G → Circle) : Prop :=
  ∃ β : G → Circle, Measurable β ∧
    ∀ x y : G, ω (x, y) = β x * act σ x (β y) * (β (x * y))⁻¹

/-- The measurable cohomology group `H²(G, U(1)_σ)` is isomorphic to `A`. -/
def H2IsoTo {G : Type*} [Group G] [MeasurableSpace G] (σ : G →* Multiplicative (ZMod 2))
    (A : Type*) [AddCommGroup A] : Prop :=
  ∃ φ : (G × G → Circle) → A,
    (∀ ω ω', IsCocycle σ ω → IsCocycle σ ω' → φ (ω * ω') = φ ω + φ ω') ∧
    (∀ a : A, ∃ ω, IsCocycle σ ω ∧ φ ω = a) ∧
    (∀ ω, IsCocycle σ ω → (φ ω = 0 ↔ IsCoboundary σ ω))

/-- `Z_2^T` carries the discrete measurable structure. -/
instance : MeasurableSpace (Multiplicative (ZMod 2)) := ⊤

theorem main :
    (∀ N : ℕ, 3 ≤ N →
      H2IsoTo (G := Matrix.specialOrthogonalGroup (Fin N) ℝ) 1 (ZMod 2)) ∧
    (∀ N : ℕ, 2 ≤ N →
      H2IsoTo (G := Matrix.specialOrthogonalGroup (Fin N) ℝ × Multiplicative (ZMod 2))
        (MonoidHom.snd _ _) (ZMod 2 × ZMod 2)) := by
  sorry

end

end OMA.S_mo_270375
