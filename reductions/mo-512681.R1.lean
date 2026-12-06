import OMAStatements.S_mo_512681
import Mathlib

open scoped Manifold ContDiff

/-!
# Reduction `mo-512681.R1`: inscribed square + stability under smoothing

The original statement asks: every Jordan curve `γ` admits smooth Jordan curves
arbitrarily close to it (Fréchet distance below `ε`) which carry an inscribed
square of side `> 2 * ε`.

We split it into the two independent mathematical inputs.

* `H1` (Stromquist 1989, known): every Jordan curve has a non-degenerate
  inscribed square. This supplies the reference square and its positive side
  length `s = dist a b`.
* `H2` (stability/approximation core): given any non-degenerate inscribed
  square of `γ` with side `s > 0`, for all sufficiently small `ε > 0` there is a
  smooth embedding `η` within `ε` of `γ` (up to a homeomorphism of the circle)
  which still has an inscribed square of side `> 2 * ε`. Compactness of the
  configuration space of squares makes the inscribed square persist under small
  perturbations, while the side length only shrinks a little; taking `ε` below
  a fraction of `s` keeps the side above `2 * ε`.

`main` is a pure reassembly: `H1` gives the square with side `s > 0`, and `H2`
applied to that square gives the required `ε₀` and `η`.
-/

namespace OMA.R_mo_512681_R1

open OMA.S_mo_512681

/-- Stromquist's inscribed square theorem, in the diagonal form used by the
statement: a non-degenerate square with all four vertices on the curve. -/
def H1 : Prop :=
  ∀ (γ : Circle → Plane), Topology.IsEmbedding γ →
    ∃ a b c d : Plane,
      a ∈ Set.range γ ∧ b ∈ Set.range γ ∧ c ∈ Set.range γ ∧ d ∈ Set.range γ ∧
      a + c = b + d ∧ dist a c = dist b d ∧ dist a b = dist b c ∧
      0 < dist a b

/-- Stability of a non-degenerate inscribed square under small smooth
perturbations: the side stays larger than `2 * ε` once `ε` is small. -/
def H2 : Prop :=
  ∀ (γ : Circle → Plane), Topology.IsEmbedding γ →
    ∀ (a b c d : Plane),
      a ∈ Set.range γ → b ∈ Set.range γ → c ∈ Set.range γ → d ∈ Set.range γ →
      a + c = b + d → dist a c = dist b d → dist a b = dist b c → 0 < dist a b →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          ∃ η : Circle → Plane, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ η ∧
            (∃ h : Circle ≃ₜ Circle, ∀ t, dist (γ t) (η (h t)) < ε) ∧
            ∃ a' b' c' d' : Plane,
              a' ∈ Set.range η ∧ b' ∈ Set.range η ∧ c' ∈ Set.range η ∧ d' ∈ Set.range η ∧
              a' + c' = b' + d' ∧ dist a' c' = dist b' d' ∧ dist a' b' = dist b' c' ∧
              2 * ε < dist a' b'

theorem main : H1 → H2 → type_of% @OMA.S_mo_512681.main := by
  intro h1 h2 γ hγ
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum, hdiag, hside, hpos⟩ := h1 γ hγ
  exact h2 γ hγ a b c d ha hb hc hd hsum hdiag hside hpos

end OMA.R_mo_512681_R1
