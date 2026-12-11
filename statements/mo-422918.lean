import Mathlib

/-!
# Blowing up a smooth conic bundle along a non-reduced fiber

Source: https://mathoverflow.net/questions/422918

Let `X → ℙ²` be a smooth conic bundle with a non-reduced (double-line) fiber `F` over a base
point `p ∈ ℙ²`, and let `X̃ = Bl_F X` be the blow-up of `X` along the scheme-theoretic fiber `F`,
with exceptional divisor `E = F × ℙ¹`.

Locally over an affine neighborhood `𝔸²_{s,t} ⊂ ℙ²` of `p = (0, 0)` where the ambient `ℙ²`-bundle
trivializes, `X` is a hypersurface `Q(x, y, z; s, t) = 0` in `ℙ²_{[x:y:z]} × 𝔸²_{s,t}` of degree
`2` in `(x, y, z)`. Over an algebraically closed field `k` with `char(k) ≠ 2`, a linear change of
homogeneous coordinates on `ℙ²_{[x:y:z]}` puts any non-reduced central fiber `F` in the standard
double-line form `{x² = 0}`.

This formalization resolves both questions asked in MathOverflow 422918:
1. For every smooth conic bundle `X → ℙ²` with double-line fiber `F`, the singular locus `C` of
   `X̃ = Bl_F X` along `E_red = F_red × ℙ¹_{[S:T]} ≅ ℙ¹ × ℙ¹` is a smooth rational curve of
   bidegree `(2, 1)`: its first projection `C → F_red ≅ ℙ¹` is a bijection, while its second
   projection `C → ℙ¹_{[S:T]}` is a `2`-to-`1` branched cover with exactly two distinct branch
   points (the two tangent directions of the ordinary node of the discriminant curve at `p`).
2. The blow-up `Bl_{(x², y)} 𝔸³` of `𝔸³_{x, y, z}` along the double line `(x², y)` is singular
   precisely along `{(0, 0, z; [0 : 1]) | z ∈ k}`, which maps bijectively onto the base line
   `𝔸¹_z` and constantly to `[0 : 1] ∈ ℙ¹_{[U:V]}`.
3. Contrary to the worry in the second question, `Bl_{(x², y)} 𝔸³` is NOT restricted to a special
   type of conic bundle: around EVERY point of `F_red` in EVERY smooth conic bundle with a
   non-reduced fiber, there is a Zariski open neighborhood `D(R) ⊂ X_aff` on which an étale
   projection `X_aff → 𝔸³` identifies the fiber ideal `(s, t)` with `(x², c)` (for `c ∈ {s, t}`).
   The apparent contradiction disappears because changing generators of `I_F` from `(s, t)` to
   `(x², c)` acts on the exceptional `ℙ¹`-bundle by a base-dependent `PGL₂`-automorphism that
   flattens the global bidegree-`(2, 1)` singular curve `C` into the constant section
   `{[U : V] = [0 : 1]}` of the local model, mapping isomorphically onto `F_red ≅ ℙ¹`.
4. Non-vacuity: smooth conic bundles with a double-line fiber exist over every such field `k`.
-/

namespace OMA.S_mo_422918

open MvPolynomial

/-- The projective line `ℙ¹(k)` over a field `k`. -/
abbrev P1 (k : Type*) [Field k] : Type _ :=
  Projectivization k (Fin 2 → k)

/-- The point `[0 : 1] ∈ ℙ¹(k)`. -/
def p1ZeroOne (k : Type*) [Field k] : P1 k :=
  Projectivization.mk k ![0, 1] (fun h => one_ne_zero (congrFun h 1))

/-- The affine chart embedding `w ↦ [w : 1]` (`useZ = true`) or `[1 : w]` (`useZ = false`)
into `ℙ¹(k)`. -/
def p1ChartPoint {k : Type*} [Field k] (useZ : Bool) (w : k) : P1 k :=
  if useZ then
    Projectivization.mk k ![w, 1] (fun h => one_ne_zero (congrFun h 1))
  else
    Projectivization.mk k ![1, w] (fun h => one_ne_zero (congrFun h 0))

/-- Local data of a conic bundle `X → ℙ²` over an affine neighborhood `𝔸²_{s,t}` of `p = (0, 0)`:
the six coefficient polynomials in `k[s, t]` (`s = X 0`, `t = X 1`) of a homogeneous quadratic
form `Q(x, y, z; s, t)` in `(x, y, z)`. -/
structure ConicBundleLocal (k : Type*) [CommRing k] where
  cXX : MvPolynomial (Fin 2) k
  cXY : MvPolynomial (Fin 2) k
  cXZ : MvPolynomial (Fin 2) k
  cYY : MvPolynomial (Fin 2) k
  cYZ : MvPolynomial (Fin 2) k
  cZZ : MvPolynomial (Fin 2) k

namespace ConicBundleLocal

variable {k : Type*} [CommRing k]

/-- Embed a base polynomial in `(s, t)` into `k[x, y, z, s, t]` (`0=x, 1=y, 2=z, 3=s, 4=t`). -/
noncomputable def liftBase (p : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 5) k :=
  MvPolynomial.aeval ![X (3 : Fin 5), X (4 : Fin 5)] p

/-- The defining equation `Q(x, y, z, s, t) ∈ k[x, y, z, s, t]` of the conic bundle `X`. -/
noncomputable def poly (B : ConicBundleLocal k) : MvPolynomial (Fin 5) k :=
  liftBase B.cXX * X 0 ^ 2 +
  liftBase B.cXY * X 0 * X 1 +
  liftBase B.cXZ * X 0 * X 2 +
  liftBase B.cYY * X 1 ^ 2 +
  liftBase B.cYZ * X 1 * X 2 +
  liftBase B.cZZ * X 2 ^ 2

/-- The central fiber `F = π⁻¹(0, 0)` is the non-reduced double line `{x² = 0}`. -/
def HasDoubleLineFiber (B : ConicBundleLocal k) : Prop :=
  eval 0 B.cXX = 1 ∧
  eval 0 B.cXY = 0 ∧
  eval 0 B.cXZ = 0 ∧
  eval 0 B.cYY = 0 ∧
  eval 0 B.cYZ = 0 ∧
  eval 0 B.cZZ = 0

/-- Smoothness of `X` along the reduced central fiber `F_red = {[0 : y : z]} ≅ ℙ¹`:
at every point `(0, y, z, 0, 0)` with `(y, z) ≠ (0, 0)`, the Jacobian of `Q` is nonzero. -/
def IsSmoothAlongFiber (B : ConicBundleLocal k) : Prop :=
  ∀ y z : k, (y ≠ 0 ∨ z ≠ 0) →
    ∃ i : Fin 5, eval ![0, y, z, 0, 0] (pderiv i B.poly) ≠ 0

/-- The affine chart equation `Q_aff(x, w, s, t) ∈ k[x, w, s, t]` of `X` obtained by setting
`z = 1` (`useZ = true`, so `w = y`) or `y = 1` (`useZ = false`, so `w = z`). -/
noncomputable def affChart (B : ConicBundleLocal k) (useZ : Bool) : MvPolynomial (Fin 4) k :=
  if useZ then
    MvPolynomial.aeval ![X (0 : Fin 4), X 1, 1, X 2, X 3] B.poly
  else
    MvPolynomial.aeval ![X (0 : Fin 4), 1, X 1, X 2, X 3] B.poly

/-- The `S ≠ 0` chart equation `Q(x, y, z, s, τ s)` of `X̃ = Bl_F X` in `(x, y, z, s, τ)`. -/
noncomputable def blowupChartS (B : ConicBundleLocal k) : MvPolynomial (Fin 5) k :=
  MvPolynomial.aeval ![X (0 : Fin 5), X 1, X 2, X 3, X 3 * X 4] B.poly

/-- The `T ≠ 0` chart equation `Q(x, y, z, σ t, t)` of `X̃ = Bl_F X` in `(x, y, z, t, σ)`. -/
noncomputable def blowupChartT (B : ConicBundleLocal k) : MvPolynomial (Fin 5) k :=
  MvPolynomial.aeval ![X (0 : Fin 5), X 1, X 2, X 3 * X 4, X 3] B.poly

/-- A point `(p, q) ∈ F_red × ℙ¹_{[S:T]}` on the reduced exceptional divisor of `X̃ = Bl_F X`
is a singular point of `X̃` when all partial derivatives of the defining equation vanish on the
corresponding blow-up chart(s). -/
def IsSingOnExceptional {K : Type*} [Field K] (B : ConicBundleLocal K)
    (p q : P1 K) : Prop :=
  ∃ (v w : Fin 2 → K) (hv : v ≠ 0) (hw : w ≠ 0),
    p = Projectivization.mk K v hv ∧
    q = Projectivization.mk K w hw ∧
    (w 0 ≠ 0 → ∀ i : Fin 5,
      eval ![0, v 0, v 1, 0, w 1 / w 0] (pderiv i B.blowupChartS) = 0) ∧
    (w 1 ≠ 0 → ∀ i : Fin 5,
      eval ![0, v 0, v 1, 0, w 0 / w 1] (pderiv i B.blowupChartT) = 0)

end ConicBundleLocal

/-- The `U ≠ 0` chart equation `v x² - y = 0` of `Bl_{(x², y)} 𝔸³` in `(x, y, z, v)`. -/
noncomputable def localModelChartU (k : Type*) [CommRing k] : MvPolynomial (Fin 4) k :=
  X 3 * X 0 ^ 2 - X 1

/-- The `V ≠ 0` chart equation `x² - u y = 0` of `Bl_{(x², y)} 𝔸³` in `(x, y, z, u)`. -/
noncomputable def localModelChartV (k : Type*) [CommRing k] : MvPolynomial (Fin 4) k :=
  X 0 ^ 2 - X 3 * X 1

/-- A point `(x, y, z; q) ∈ 𝔸³ × ℙ¹_{[U:V]}` is a singular point of the local model
`Bl_{(x², y)} 𝔸³` when it satisfies the defining equation and all partial derivatives vanish on
the corresponding chart(s). -/
def IsSingLocalModel {k : Type*} [Field k] (x y z : k) (q : P1 k) : Prop :=
  ∃ (w : Fin 2 → k) (hw : w ≠ 0),
    q = Projectivization.mk k w hw ∧
    (w 0 ≠ 0 →
      eval ![x, y, z, w 1 / w 0] (localModelChartU k) = 0 ∧
      ∀ i : Fin 4, eval ![x, y, z, w 1 / w 0] (pderiv i (localModelChartU k)) = 0) ∧
    (w 1 ≠ 0 →
      eval ![x, y, z, w 0 / w 1] (localModelChartV k) = 0 ∧
      ∀ i : Fin 4, eval ![x, y, z, w 0 / w 1] (pderiv i (localModelChartV k)) = 0)

/-- The `4 × 4` Jacobian matrix of four polynomials `f₀, f₁, f₂, f₃ ∈ k[x, w, s, t]` at `a`. -/
noncomputable def jacobian4 {k : Type*} [CommRing k]
    (f₀ f₁ f₂ f₃ : MvPolynomial (Fin 4) k) (a : Fin 4 → k) : Matrix (Fin 4) (Fin 4) k :=
  Matrix.of fun i j => eval a (pderiv j (![f₀, f₁, f₂, f₃] i))

/-- Complete resolution of MathOverflow 422918 over every algebraically closed field `k` of
characteristic different from `2`. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k], (2 : k) ≠ 0 →
      -- (1) Global singular locus of `X̃ = Bl_F X` along `E_red = F_red × ℙ¹_{[S:T]}`
      (∀ B : ConicBundleLocal k,
        B.HasDoubleLineFiber → B.IsSmoothAlongFiber →
          -- (1a) First projection `C → F_red ≅ ℙ¹` is a bijection (isomorphism)
          (∀ p : P1 k, ∃! q : P1 k, B.IsSingOnExceptional p q) ∧
          -- (1b) Second projection `C → ℙ¹_{[S:T]}` is 2-to-1 with 2 distinct branch points
          (∃ b₁ b₂ : P1 k, b₁ ≠ b₂ ∧
            (∀ q : P1 k, q ≠ b₁ → q ≠ b₂ →
              ∃ p₁ p₂ : P1 k, p₁ ≠ p₂ ∧
                ∀ p : P1 k, B.IsSingOnExceptional p q ↔ p = p₁ ∨ p = p₂) ∧
            (∀ q : P1 k, (q = b₁ ∨ q = b₂) →
              ∃! p : P1 k, B.IsSingOnExceptional p q))) ∧
      -- (2) Exact singular locus of the local model `Bl_{(x², y)} 𝔸³`
      (∀ (x y z : k) (q : P1 k),
        IsSingLocalModel x y z q ↔ x = 0 ∧ y = 0 ∧ q = p1ZeroOne k) ∧
      -- (3) Universal local-model theorem & reconciliation for EVERY smooth conic bundle
      (∀ (B : ConicBundleLocal k),
        B.HasDoubleLineFiber → B.IsSmoothAlongFiber →
        ∀ (useZ : Bool) (w₀ : k),
          ∃ (swapST : Bool) (P R : MvPolynomial (Fin 4) k),
            let Q := B.affChart useZ
            let c : MvPolynomial (Fin 4) k := if swapST then X 3 else X 2
            let c' : MvPolynomial (Fin 4) k := if swapST then X 2 else X 3
            let mk : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 4) k ⧸ Ideal.span {Q} :=
              Ideal.Quotient.mk (Ideal.span {Q})
            let φ : MvPolynomial (Fin 4) k →+* Localization.Away (mk R) :=
              (algebraMap _ (Localization.Away (mk R))).comp mk
            -- (3a) Exact decomposition `Q = x² + c P + c' R` with `R(0, w₀, 0, 0) ≠ 0`
            Q = X 0 ^ 2 + c * P + c' * R ∧
            eval ![0, w₀, 0, 0] R ≠ 0 ∧
            -- (3b) Projection `(x, c, w) : X_aff → 𝔸³` is étale at `(0, w₀, 0, 0)`
            (jacobian4 Q (X 0) c (X 1) ![0, w₀, 0, 0]).det ≠ 0 ∧
            -- (3c) Scheme-theoretic fiber ideal `(s, t)` equals `(x², c)` on Zariski open `D(R)`
            Ideal.span ({φ (X 2), φ (X 3)} : Set (Localization.Away (mk R))) =
              Ideal.span ({φ (X 0) ^ 2, φ c} : Set (Localization.Away (mk R))) ∧
            -- (3d) Invertible blow-up equation transition on `D(R)`
            (∀ x w s t S T : k, eval ![x, w, s, t] Q = 0 →
              let S' := if swapST then T else S
              let T' := if swapST then S else T
              let cv := if swapST then t else s
              let cv' := if swapST then s else t
              let U := -(eval ![x, w, s, t] P) * S' - (eval ![x, w, s, t] R) * T'
              let V := S'
              V * x ^ 2 - U * cv = eval ![x, w, s, t] R * (cv * T' - cv' * S')) ∧
            -- (3e) Base-dependent `PGL₂`-automorphism on `E_red ∩ D(R)` maps global `C` to `[0:1]`
            (∀ w S T : k, eval ![0, w, 0, 0] R ≠ 0 →
              ∀ hST : (![S, T] : Fin 2 → k) ≠ 0,
              let S' := if swapST then T else S
              let T' := if swapST then S else T
              let U := -(eval ![0, w, 0, 0] P) * S' - (eval ![0, w, 0, 0] R) * T'
              let V := S'
              (![U, V] : Fin 2 → k) ≠ 0 ∧
              ∀ hUV : (![U, V] : Fin 2 → k) ≠ 0,
                B.IsSingOnExceptional (p1ChartPoint useZ w) (Projectivization.mk k ![S, T] hST) ↔
                  IsSingLocalModel 0 0 w (Projectivization.mk k ![U, V] hUV))) ∧
      -- (4) Non-vacuity: smooth conic bundles with a double-line fiber exist
      (∃ B : ConicBundleLocal k, B.HasDoubleLineFiber ∧ B.IsSmoothAlongFiber) := by
  sorry

end OMA.S_mo_422918
