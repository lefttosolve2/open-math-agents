import Mathlib

/-!
# Determining a Toric GIT Quotient of A^6 by (C*)^3

Source: https://mathoverflow.net/questions/370959

Consider the action of `G = (ℂ*)^3` on `𝔸^6` with coordinates `(x_0, x_1, x_2, y_0, y_1, y_2)`
given by
  `(λ_0, λ_1, λ_2) · (x_0, x_1, x_2, y_0, y_1, y_2)`
    `= (λ_0 x_0, λ_1 x_1, λ_2 x_2, (λ_0^2 / (λ_1 λ_2)) y_0, (λ_1^2 / (λ_0 λ_2)) y_1,
        (λ_2^2 / (λ_0 λ_1)) y_2)`
and the unstable locus
  `Z = V(x_0, y_0) ∪ V(x_1, y_1) ∪ V(x_2, y_2) ∪ V(x_0, x_1, x_2)`.

`main` completely determines the affine GIT quotient, the linearized GIT quotient for the
positive character chamber `χ ∈ ℤ_{>0}^3`, the finite stabilizers on `𝔸^6 \ Z`, all seven
standard affine open charts of the geometric quotient `(𝔸^6 \ Z) / G`, its simplicial toric
fan `Σ` in `ℤ^3`, and the proper fibration `y_0 y_1 y_2 : (𝔸^6 \ Z) / G → 𝔸^1` with general
fiber `ℙ^2 / μ_3`:
1. The invariant ring is `ℂ[y_0 y_1 y_2] ≅ ℂ[T]`, so `𝔸^6 //_0 G ≅ 𝔸^1`.
2. For every `χ ∈ ℤ_{>0}^3`, the `χ`-semistable locus is exactly `𝔸^6 \ Z`, covered by the
   seven semi-invariant monomials `s0 = x_0 x_1 x_2`, `s1 i = x_{i+1}^3 x_{i+2}^3 y_i`, and
   `s2 i = x_i^3 y_{i+1} y_{i+2}`.
3. Every `p ∈ 𝔸^6 \ Z` has finite stabilizer: order 3 on the three lines `{x_{i+1} = x_{i+2} = 0}`,
   order 2 at the three isolated points `{x_i = y_{i+1} = y_{i+2} = 0}`, and trivial elsewhere.
4. The seven affine GIT charts `(R[s⁻¹])^G` are:
   - `D_+(s0) ≅ 𝔸^3` (smooth, `t = u_0 u_1 u_2`),
   - `D_+(s1 i) ≅ 𝔸^3 / μ_2` for `i = 0, 1, 2` (antipodal `μ_2`-quotient, `t = S_1 S_2`),
   - `D_+(s2 i) ≅ {u v = w^3} × 𝔸^1` for `i = 0, 1, 2` (`A_2 × 𝔸^1`, with `t` the `𝔸^1` coord).
5. The toric fan `Σ` has 6 rays `(-2,1,1), (1,-2,1), (1,1,-2), e_0, e_1, e_2` and 7 maximal
   3-cones with `|det| ∈ {1, 2, 2, 2, 3, 3, 3}`, satisfying the fan intersection axiom and
   having exact support `{v ∈ ℝ^3 | v_0 + v_1 + v_2 ≥ 0}` (proper over `𝔸^1`, not complete).
6. For every `t ≠ 0`, the fiber of `y_0 y_1 y_2` over `t` in `(𝔸^6 \ Z) / G` is canonically
   identified with `ℙ^2 / μ_3` under `[x_0 : x_1 : x_2] ↦ [x_0 : ω x_1 : ω^2 x_2]`.
-/

namespace OMA.S_mo_370959

/-- The 3-dimensional algebraic torus `G = (ℂ*)^3`. -/
abbrev G : Type := Fin 3 → ℂˣ

/-- Affine 6-space `𝔸^6` with coordinates `(x_0, x_1, x_2)` and `(y_0, y_1, y_2)`. -/
abbrev A6 : Type := (Fin 3 → ℂ) × (Fin 3 → ℂ)

/-- The `G`-action on `𝔸^6` from MO 370959. -/
noncomputable def torusAct (g : G) (p : A6) : A6 :=
  (fun i => (g i : ℂ) * p.1 i,
   fun i => ((g i : ℂ) ^ 2 / ((g (i + 1) : ℂ) * (g (i + 2) : ℂ))) * p.2 i)

/-- The non-stable locus `Z = V(x_0, y_0) ∪ V(x_1, y_1) ∪ V(x_2, y_2) ∪ V(x_0, x_1, x_2)`. -/
def Z : Set A6 :=
  {p | (∃ i : Fin 3, p.1 i = 0 ∧ p.2 i = 0) ∨ (∀ i : Fin 3, p.1 i = 0)}

/-- The 6 coordinate evaluation map for `p = (x, y) ∈ 𝔸^6`. -/
def coordA6 (p : A6) : Fin 6 → ℂ
  | ⟨0, _⟩ => p.1 0
  | ⟨1, _⟩ => p.1 1
  | ⟨2, _⟩ => p.1 2
  | ⟨3, _⟩ => p.2 0
  | ⟨4, _⟩ => p.2 1
  | ⟨5, _⟩ => p.2 2

/-- Coordinate variable `x_i` in `ℂ[x_0, x_1, x_2, y_0, y_1, y_2]`. -/
noncomputable def varX : Fin 3 → MvPolynomial (Fin 6) ℂ
  | ⟨0, _⟩ => MvPolynomial.X 0
  | ⟨1, _⟩ => MvPolynomial.X 1
  | ⟨2, _⟩ => MvPolynomial.X 2

/-- Coordinate variable `y_i` in `ℂ[x_0, x_1, x_2, y_0, y_1, y_2]`. -/
noncomputable def varY : Fin 3 → MvPolynomial (Fin 6) ℂ
  | ⟨0, _⟩ => MvPolynomial.X 3
  | ⟨1, _⟩ => MvPolynomial.X 4
  | ⟨2, _⟩ => MvPolynomial.X 5

/-- The basic `G`-invariant polynomial `t = y_0 y_1 y_2`. -/
noncomputable def tPoly : MvPolynomial (Fin 6) ℂ :=
  varY 0 * varY 1 * varY 2

/-- The seven `χ = (1,1,1)`-semi-invariant monomials covering `𝔸^6 \ Z`. -/
noncomputable def s0 : MvPolynomial (Fin 6) ℂ :=
  varX 0 * varX 1 * varX 2

noncomputable def s1 (i : Fin 3) : MvPolynomial (Fin 6) ℂ :=
  varX (i + 1) ^ 3 * varX (i + 2) ^ 3 * varY i

noncomputable def s2 (i : Fin 3) : MvPolynomial (Fin 6) ℂ :=
  varX i ^ 3 * varY (i + 1) * varY (i + 2)

/-- `f ∈ ℂ[x, y]` is a `G`-semi-invariant of weight `χ ∈ ℤ^3`. -/
def IsSemiInvariant (χ : Fin 3 → ℤ) (f : MvPolynomial (Fin 6) ℂ) : Prop :=
  ∀ (g : G) (p : A6),
    MvPolynomial.aeval (coordA6 (torusAct g p)) f =
      (∏ i : Fin 3, (g i : ℂ) ^ (χ i)) * MvPolynomial.aeval (coordA6 p) f

/-- `a ∈ R[s⁻¹]` belongs to the homogeneous degree-0 invariant chart `(R[s⁻¹])^G`. -/
def IsLocalizedInvariant (s : MvPolynomial (Fin 6) ℂ) (w : Fin 3 → ℤ)
    (a : Localization.Away s) : Prop :=
  ∃ (k : ℕ) (f : MvPolynomial (Fin 6) ℂ),
    IsSemiInvariant (fun i => (k : ℤ) * w i) f ∧
      a = Localization.mk (S := Submonoid.powers s) f ⟨s ^ k, ⟨k, rfl⟩⟩

/-- The antipodal `μ_2`-invariant subalgebra `ℂ[S_0, S_1, S_2]^{μ_2}` of `𝔸^3 / μ_2`. -/
noncomputable def mu2Inv : Subalgebra ℂ (MvPolynomial (Fin 3) ℂ) :=
  AlgHom.equalizer
    (MvPolynomial.aeval (fun j : Fin 3 => -(MvPolynomial.X j : MvPolynomial (Fin 3) ℂ)))
    (AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ))

/-- The coordinate ring `ℂ[u, v, w, t] / (u v - w^3)` of the chart `A_2 × 𝔸^1`. -/
abbrev A2xA1Ring : Type :=
  MvPolynomial (Fin 4) ℂ ⧸
    Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 3} :
      Set (MvPolynomial (Fin 4) ℂ))

/-- The 6 primitive rays of the toric fan `Σ` in `N = ℤ^3`. -/
def ray : Fin 6 → (Fin 3 → ℤ)
  | ⟨0, _⟩ => ![-2, 1, 1]
  | ⟨1, _⟩ => ![1, -2, 1]
  | ⟨2, _⟩ => ![1, 1, -2]
  | ⟨3, _⟩ => ![1, 0, 0]
  | ⟨4, _⟩ => ![0, 1, 0]
  | ⟨5, _⟩ => ![0, 0, 1]

/-- The 7 maximal 3-cones of `Σ`, indexed by subsets of the 6 rays. -/
def maxCones : Fin 7 → Finset (Fin 6)
  | ⟨0, _⟩ => {3, 4, 5}
  | ⟨1, _⟩ => {0, 4, 5}
  | ⟨2, _⟩ => {3, 1, 5}
  | ⟨3, _⟩ => {3, 4, 2}
  | ⟨4, _⟩ => {0, 1, 5}
  | ⟨5, _⟩ => {0, 4, 2}
  | ⟨6, _⟩ => {3, 1, 2}

/-- The 3×3 ray matrix of the `k`-th maximal cone of `Σ`. -/
def coneMat : Fin 7 → Matrix (Fin 3) (Fin 3) ℤ
  | ⟨0, _⟩ => Matrix.of ![ray 3, ray 4, ray 5]
  | ⟨1, _⟩ => Matrix.of ![ray 0, ray 4, ray 5]
  | ⟨2, _⟩ => Matrix.of ![ray 3, ray 1, ray 5]
  | ⟨3, _⟩ => Matrix.of ![ray 3, ray 4, ray 2]
  | ⟨4, _⟩ => Matrix.of ![ray 0, ray 1, ray 5]
  | ⟨5, _⟩ => Matrix.of ![ray 0, ray 4, ray 2]
  | ⟨6, _⟩ => Matrix.of ![ray 3, ray 1, ray 2]

/-- The polyhedral cone in `ℝ^3` generated by the rays in `S`. -/
def coneHull (S : Finset (Fin 6)) : Set (Fin 3 → ℝ) :=
  {v | ∃ c : Fin 6 → ℝ, (∀ j ∈ S, 0 ≤ c j) ∧ (∀ j ∉ S, c j = 0) ∧
    ∀ i : Fin 3, v i = ∑ j ∈ S, c j * (ray j i : ℝ)}

/-- Two points of `𝔸^6` lie in the same `G`-orbit. -/
def SameOrbit (p q : A6) : Prop :=
  ∃ g : G, torusAct g p = q

/-- The stabilizer subgroup (as a set) of `p ∈ 𝔸^6` in `G`. -/
def Stab (p : A6) : Set G :=
  {g | torusAct g p = p}

/-- Equivalence on `ℂ^3 \ {0}` defining `ℙ^2 / μ_3` via
`(x_0, x_1, x_2) ↦ (λ x_0, λ ω x_1, λ ω^2 x_2)`. -/
def P2Mu3Equiv (x x' : Fin 3 → ℂ) : Prop :=
  ∃ (lam : ℂˣ) (om : ℂ), om ^ 3 = 1 ∧
    x' 0 = (lam : ℂ) * x 0 ∧
    x' 1 = (lam : ℂ) * om * x 1 ∧
    x' 2 = (lam : ℂ) * om ^ 2 * x 2

/-- Complete determination of the toric GIT quotient `(𝔸^6 \ Z) / G` of MO 370959. -/
theorem main :
    -- (1) Group action and affine GIT quotient `𝔸^6 //_0 G ≅ 𝔸^1` via `t = y_0 y_1 y_2`
    ((∀ p : A6, torusAct 1 p = p) ∧
     (∀ (g h : G) (p : A6), torusAct (g * h) p = torusAct g (torusAct h p)) ∧
     (∃ φ : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 6) ℂ,
       Function.Injective φ ∧ φ Polynomial.X = tPoly ∧
       Set.range φ = {f | IsSemiInvariant 0 f})) ∧
    -- (2) Exact GIT semistable locus `𝔸^6 \ Z` for every `χ ∈ ℤ_{>0}^3` and 7-monomial cover
    ((∀ χ : Fin 3 → ℤ, (∀ i, 0 < χ i) → ∀ p : A6,
       p ∉ Z ↔ ∃ (k : ℕ) (f : MvPolynomial (Fin 6) ℂ),
         1 ≤ k ∧ IsSemiInvariant (fun i => (k : ℤ) * χ i) f ∧
         MvPolynomial.aeval (coordA6 p) f ≠ 0) ∧
     (∀ p : A6, p ∉ Z ↔
       MvPolynomial.aeval (coordA6 p) s0 ≠ 0 ∨
       (∃ i : Fin 3, MvPolynomial.aeval (coordA6 p) (s1 i) ≠ 0) ∨
       (∃ i : Fin 3, MvPolynomial.aeval (coordA6 p) (s2 i) ≠ 0))) ∧
    -- (3) Proper stability: exact finite stabilizer orders (1, 2, 3) on `𝔸^6 \ Z`
    (∀ p : A6, p ∉ Z →
      ((∃ i : Fin 3, p.1 (i + 1) = 0 ∧ p.1 (i + 2) = 0) →
        ∃ S : Finset G, (S : Set G) = Stab p ∧ S.card = 3) ∧
      ((∃ i : Fin 3, p.1 i = 0 ∧ p.1 (i + 1) ≠ 0 ∧ p.1 (i + 2) ≠ 0 ∧
          p.2 (i + 1) = 0 ∧ p.2 (i + 2) = 0) →
        ∃ S : Finset G, (S : Set G) = Stab p ∧ S.card = 2) ∧
      ((¬ ∃ i : Fin 3, p.1 (i + 1) = 0 ∧ p.1 (i + 2) = 0) →
       (¬ ∃ i : Fin 3, p.1 i = 0 ∧ p.1 (i + 1) ≠ 0 ∧ p.1 (i + 2) ≠ 0 ∧
          p.2 (i + 1) = 0 ∧ p.2 (i + 2) = 0) →
        Stab p = {1})) ∧
    -- (4) Exact coordinate rings of all 7 affine GIT charts, compatible with `t = y_0 y_1 y_2`
    ((∃ φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Localization.Away s0,
       Function.Injective φ ∧
       Set.range φ = {a | IsLocalizedInvariant s0 (fun _ => 1) a} ∧
       φ (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) =
         algebraMap (MvPolynomial (Fin 6) ℂ) (Localization.Away s0) tPoly) ∧
     (∀ i : Fin 3, ∃ φ : ↥mu2Inv →ₐ[ℂ] Localization.Away (s1 i),
       Function.Injective φ ∧
       Set.range φ = {a | IsLocalizedInvariant (s1 i) (fun _ => 2) a} ∧
       ∃ h : (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) ∈ mu2Inv,
         φ ⟨MvPolynomial.X 1 * MvPolynomial.X 2, h⟩ =
           algebraMap (MvPolynomial (Fin 6) ℂ) (Localization.Away (s1 i)) tPoly) ∧
     (∀ i : Fin 3, ∃ φ : A2xA1Ring →ₐ[ℂ] Localization.Away (s2 i),
       Function.Injective φ ∧
       Set.range φ = {a | IsLocalizedInvariant (s2 i) (fun _ => 1) a} ∧
       φ (Ideal.Quotient.mk _ (MvPolynomial.X 3)) =
         algebraMap (MvPolynomial (Fin 6) ℂ) (Localization.Away (s2 i)) tPoly)) ∧
    -- (5) Exact simplicial toric fan `Σ` in `ℤ^3`: determinants, fan axiom, and half-space support
    ((|(coneMat 0).det| = 1 ∧
      (∀ k ∈ ({1, 2, 3} : Finset (Fin 7)), |(coneMat k).det| = 2) ∧
      (∀ k ∈ ({4, 5, 6} : Finset (Fin 7)), |(coneMat k).det| = 3)) ∧
     (∀ a b : Fin 7,
       coneHull (maxCones a) ∩ coneHull (maxCones b) = coneHull (maxCones a ∩ maxCones b)) ∧
     ((⋃ k : Fin 7, coneHull (maxCones k)) = {v : Fin 3 → ℝ | 0 ≤ v 0 + v 1 + v 2})) ∧
    -- (6) Fibration `y_0 y_1 y_2 : (𝔸^6 \ Z) / G → 𝔸^1` with general fiber `ℙ^2 / μ_3`
    ((∀ (g : G) (p : A6),
       (torusAct g p).2 0 * (torusAct g p).2 1 * (torusAct g p).2 2 = p.2 0 * p.2 1 * p.2 2) ∧
     (∀ t : ℂ, t ≠ 0 →
       (∀ p : A6, p ∉ Z → p.2 0 * p.2 1 * p.2 2 = t →
         ∃ x : Fin 3 → ℂ, (∃ i : Fin 3, x i ≠ 0) ∧ SameOrbit p (x, ![1, 1, t])) ∧
       (∀ x x' : Fin 3 → ℂ, (∃ i : Fin 3, x i ≠ 0) → (∃ i : Fin 3, x' i ≠ 0) →
         (SameOrbit (x, ![1, 1, t]) (x', ![1, 1, t]) ↔ P2Mu3Equiv x x')))) := by
  sorry

end OMA.S_mo_370959
