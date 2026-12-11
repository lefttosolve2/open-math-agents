import Mathlib.Init

/-!
# Interior derivative of meromorphic 3-form w.r.t. complex null vector on twistor space (`mo-403814`)

We formalize the exact spinor and exterior-algebra derivation of the interior derivative
`ι_{χ̄} Ω = ⟨dπ, π⟩ ∧ (d w̄ ⟨μ, π⟩ - dz ⟨μ̂, π⟩) ⟨μ, π⟩ Φ` on twistor space `ℙ𝕋`:

1. **Spinor pairing & Schouten identity**: With `⟨u, v⟩ = ε^{AB} u_B v_A = u₁ v₀ - u₀ v₁`
   (`ε^{01} = 1`, `ε^{10} = -1`, inverse `ε_{01} = -1`, `ε_{10} = 1`), `⟨u, v⟩ = -⟨v, u⟩`,
   `⟨u, u⟩ = 0`, and for all spinors `μ, μ̂, π`,
   `⟨μ, μ̂⟩ · π = ⟨μ, π⟩ · μ̂ - ⟨μ̂, π⟩ · μ`.
2. **Double-null coordinates & complex null vectors**: On the 6D tangent space
   `(dπ₀, dπ₁; dx^{00}, dx^{01}, dx^{10}, dx^{11})`, the vectors
   `χ = κ̂^A μ̂^{A'} ∂_{AA'}` and `χ̄ = κ^A μ^{A'} ∂_{AA'}` are null (rank-1 `2 × 2` spacetime part,
   zero determinant) and satisfy `χ(z, w, w̄, z̄) = (1, 0, 0, 0)`, `χ̄(z, w, w̄, z̄) = (0, 0, 0, 1)`
   whenever `⟨κ, κ̂⟩ = 1` and `⟨μ, μ̂⟩ = 1` (so `χ = ∂_z` and `χ̄ = ∂_{z̄}`).
3. **Canonical twistor 3-form & interior derivative**: For
   `Ω = (1/2) ⟨dπ, π⟩ ∧ (ε_{AB} dx^{AA'} π_{A'} ∧ dx^{BB'} π_{B'}) Φ`, contracting with `χ̄`
   yields `Ω(χ̄, v, w) = Φ ⟨μ, π⟩ (⟨dπ, π⟩ ∧ dx^{BB'} κ_B π_{B'})(v, w)` (the graded-Leibniz
   sign from passing `ι_{χ̄}` past `⟨dπ, π⟩` cancels `ε_{01} = -1`), and substituting the Schouten
   identity with `⟨μ, μ̂⟩ = 1` produces
   `Ω(χ̄, v, w) = Φ ⟨μ, π⟩ (⟨dπ, π⟩ ∧ (d w̄ ⟨μ, π⟩ - dz ⟨μ̂, π⟩))(v, w)` for all `v, w`.
-/

namespace OMA.S_mo_403814

/-- Two-component spinor `(u₀, u₁)` with lowered indices. -/
abbrev Spinor := Rat × Rat

/-- Antisymmetric spinor pairing `⟨u, v⟩ = u^A v_A = u₁ v₀ - u₀ v₁` (`ε^{01} = 1, ε^{10} = -1`). -/
def spinorPair (u v : Spinor) : Rat :=
  u.2 * v.1 - u.1 * v.2

/-- Tangent vector or 1-form on the 6D coordinate space `(π₀, π₁; x^{00}, x^{01}, x^{10}, x^{11})`. -/
structure Vec6 where
  p0 : Rat
  p1 : Rat
  x00 : Rat
  x01 : Rat
  x10 : Rat
  x11 : Rat

/-- Pairing `ω(v)` of a 1-form `ω` with a tangent vector `v` in 6D. -/
def eval1 (ω v : Vec6) : Rat :=
  ω.p0 * v.p0 + ω.p1 * v.p1 + ω.x00 * v.x00 + ω.x01 * v.x01 + ω.x10 * v.x10 + ω.x11 * v.x11

/-- Exterior product `(ω₁ ∧ ω₂)(v, w)` of two 1-forms. -/
def wedge2 (ω₁ ω₂ v w : Vec6) : Rat :=
  eval1 ω₁ v * eval1 ω₂ w - eval1 ω₁ w * eval1 ω₂ v

/-- Exterior product `(ω₁ ∧ ω₂ ∧ ω₃)(u, v, w)` of three 1-forms as a `3 × 3` determinant. -/
def wedge3 (ω₁ ω₂ ω₃ u v w : Vec6) : Rat :=
  eval1 ω₁ u * (eval1 ω₂ v * eval1 ω₃ w - eval1 ω₂ w * eval1 ω₃ v) -
  eval1 ω₁ v * (eval1 ω₂ u * eval1 ω₃ w - eval1 ω₂ w * eval1 ω₃ u) +
  eval1 ω₁ w * (eval1 ω₂ u * eval1 ω₃ v - eval1 ω₂ v * eval1 ω₃ u)

/-- Linear combination `c₁ ω₁ - c₂ ω₂` of 1-forms. -/
def linSub6 (c₁ : Rat) (ω₁ : Vec6) (c₂ : Rat) (ω₂ : Vec6) : Vec6 :=
  { p0 := c₁ * ω₁.p0 - c₂ * ω₂.p0
    p1 := c₁ * ω₁.p1 - c₂ * ω₂.p1
    x00 := c₁ * ω₁.x00 - c₂ * ω₂.x00
    x01 := c₁ * ω₁.x01 - c₂ * ω₂.x01
    x10 := c₁ * ω₁.x10 - c₂ * ω₂.x10
    x11 := c₁ * ω₁.x11 - c₂ * ω₂.x11 }

/-- Spacetime 1-form `s · κ_A μ_{A'} dx^{AA'}`. -/
def nullForm (s : Rat) (κ μ : Spinor) : Vec6 :=
  { p0 := 0, p1 := 0
    x00 := s * κ.1 * μ.1
    x01 := s * κ.1 * μ.2
    x10 := s * κ.2 * μ.1
    x11 := s * κ.2 * μ.2 }

/-- Complex null vector `u^A v^{A'} ∂_{AA'}` with `u^0 = u₁, u^1 = -u₀`. -/
def nullVec (u v : Spinor) : Vec6 :=
  { p0 := 0, p1 := 0
    x00 := u.2 * v.2
    x01 := -(u.2 * v.1)
    x10 := -(u.1 * v.2)
    x11 := u.1 * v.1 }

/-- Minkowski/Euclidean null-norm determinant `x^{00} x^{11} - x^{01} x^{10}` of a vector's
spacetime part. -/
def spacetimeDet (v : Vec6) : Rat :=
  v.x00 * v.x11 - v.x01 * v.x10

/-- Fibre 1-form `⟨dπ, π⟩ = π₁ dπ₀ - π₀ dπ₁`. -/
def thetaPi (π : Spinor) : Vec6 :=
  { p0 := π.2, p1 := -π.1, x00 := 0, x01 := 0, x10 := 0, x11 := 0 }

/-- Twistor 1-form `α₀(π) = dx^{0 A'} π_{A'}`. -/
def alpha0 (π : Spinor) : Vec6 :=
  { p0 := 0, p1 := 0, x00 := π.1, x01 := π.2, x10 := 0, x11 := 0 }

/-- Twistor 1-form `α₁(π) = dx^{1 A'} π_{A'}`. -/
def alpha1 (π : Spinor) : Vec6 :=
  { p0 := 0, p1 := 0, x00 := 0, x01 := 0, x10 := π.1, x11 := π.2 }

/-- Canonical meromorphic twistor `(3,0)`-form
`Ω = (1/2) ⟨dπ, π⟩ ∧ (ε_{AB} dx^{AA'} π_{A'} ∧ dx^{BB'} π_{B'}) Φ` with `ε_{01} = -1, ε_{10} = 1`. -/
def omega3 (π : Spinor) (Φ : Rat) (u v w : Vec6) : Rat :=
  Φ * ((1 / 2) * (wedge3 (thetaPi π) (alpha1 π) (alpha0 π) u v w -
                  wedge3 (thetaPi π) (alpha0 π) (alpha1 π) u v w))

/-- Main theorem establishing the spinor Schouten identity, double-null duality, and the exact
interior derivative identity `ι_{χ̄} Ω = ⟨dπ, π⟩ ∧ (d w̄ ⟨μ, π⟩ - dz ⟨μ̂, π⟩) ⟨μ, π⟩ Φ`. -/
theorem main :
    (∀ u v : Spinor, spinorPair u v = -spinorPair v u ∧ spinorPair u u = 0) ∧
    (∀ μ μh π : Spinor,
      spinorPair μ μh * π.1 = spinorPair μ π * μh.1 - spinorPair μh π * μ.1 ∧
      spinorPair μ μh * π.2 = spinorPair μ π * μh.2 - spinorPair μh π * μ.2) ∧
    (∀ κ κh μ μh : Spinor,
      spacetimeDet (nullVec κh μh) = 0 ∧
      spacetimeDet (nullVec κ μ) = 0 ∧
      (spinorPair κ κh = 1 → spinorPair μ μh = 1 →
        let dz := nullForm 1 κ μ
        let dw := nullForm (-1) κh μ
        let dwb := nullForm 1 κ μh
        let dzb := nullForm 1 κh μh
        let χ := nullVec κh μh
        let χb := nullVec κ μ
        eval1 dz χ = 1 ∧ eval1 dw χ = 0 ∧ eval1 dwb χ = 0 ∧ eval1 dzb χ = 0 ∧
        eval1 dz χb = 0 ∧ eval1 dw χb = 0 ∧ eval1 dwb χb = 0 ∧ eval1 dzb χb = 1)) ∧
    (∀ κ μ π : Spinor, ∀ Φ : Rat, ∀ v w : Vec6,
      omega3 π Φ (nullVec κ μ) v w =
        Φ * spinorPair μ π * wedge2 (thetaPi π) (nullForm 1 κ π) v w) ∧
    (∀ κ μ μh π : Spinor, ∀ Φ : Rat, ∀ v w : Vec6,
      spinorPair μ μh = 1 →
      omega3 π Φ (nullVec κ μ) v w =
        Φ * spinorPair μ π *
          wedge2 (thetaPi π)
            (linSub6 (spinorPair μ π) (nullForm 1 κ μh) (spinorPair μh π) (nullForm 1 κ μ))
            v w) := by
  sorry

end OMA.S_mo_403814
