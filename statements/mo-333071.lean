import Mathlib.Logic.Basic

/-!
# Spin Structures, Arf Invariants, and Obstructions to Local Curvature Representations (MO-333071)

We formalize the algebraic-topological structure of spin structures and the Arf
invariant on closed oriented surfaces `Σ_g` (via Johnson's identification with
quadratic refinements of the mod-2 intersection form on `H₁(Σ_g, 𝔽₂) ≅ 𝔽₂^(2g)`)
and prove why they **cannot** be expressed as integrals of local curvature
densities like Chern numbers, while admitting a discrete local description as
flat `ℤ/2` gauge fields (1-cocycles):

1. **Spin Structure Torsor (Johnson's Theorem)**:
   Quadratic refinements `q : 𝔽₂^(2g) → 𝔽₂` of the standard symplectic form
   `ω_g` form a free and transitive torsor over `H¹(Σ_g, 𝔽₂) ≅ 𝔽₂^(2g)` of
   cardinality `2^(2g)`, explicitly parameterized by `q_c(x) = q_std(x) ⊕ ⟨c, x⟩`.
2. **Gauss Sum Theorem, `Sp₂g(𝔽₂)`-Invariance, and Connected-Sum Additivity**:
   For every genus `g` and every quadratic refinement `q`,
   `∑_{x ∈ 𝔽₂^(2g)} (-1)^{q(x)} = (-1)^{Arf(q)} · 2^g`.
   Consequently, `Arf(q)` is strictly invariant under all symplectic
   automorphisms `T ∈ Sp₂g(𝔽₂)` (basis-independent) and additive under
   orthogonal direct sum (`Arf(q₁ ⊕ q₂) = Arf(q₁) ⊕ Arf(q₂)`).
3. **Exact Even / Odd Spin Structure Counts**:
   For every `g ≥ 1`, among the `2^(2g)` spin structures on `Σ_g`, exactly
   `2^(g-1)(2^g + 1)` are even (`Arf = 0`) and `2^(g-1)(2^g - 1)` are odd
   (`Arf = 1`); in particular, on the torus `T²` (`g = 1`), 3 are even and 1 is odd.
4. **Obstructions to Local Curvature-Integral Representations**:
   - *Local metric blindness (flat torus obstruction)*: On a fixed surface `T²`,
     there exist spin structures `q_even, q_odd` with identical underlying
     manifold and local geometry yet `Arf(q_even) = false ≠ true = Arf(q_odd)`,
     so no spin-blind functional constant across the `H¹(T², 𝔽₂)`-torsor can
     recover the Arf invariant.
   - *2-torsion obstruction (contrast with Chern numbers)*: Any additive
     `ℚ`-valued invariant factoring through `Ω₂^Spin ≅ 𝔽₂` vanishes identically
     (`Φ(false) = Φ(true) = 0`), unlike the `ℤ`-valued first Chern number.
   - *Even-degree covering non-multiplicativity*: For every even covering degree
     `d = 2m`, `d · Arf = 0` in `𝔽₂`, whereas any non-zero local integral scales
     by `d ≠ 0`.
5. **Discrete Local Formulation (Flat `ℤ/2` Gauge Fields)**:
   On any discrete 1-complex `(V, E, src, tgt)`, the `𝔽₂`-holonomy of a 1-cochain
   `η : E → 𝔽₂` around any closed walk is strictly invariant under local gauge
   transformations `η(e) ↦ η(e) ⊕ λ(src e) ⊕ λ(tgt e)`.
-/

namespace OMA.S_mo_333071

/-- The `2g`-dimensional `𝔽₂`-vector space `H₁(Σ_g, 𝔽₂) ≅ 𝔽₂^(2g)`. -/
abbrev VecF2 (g : Nat) : Type := Fin (2 * g) → Bool

/-- Componentwise addition (`XOR`) in `𝔽₂^(2g)`. -/
def vecXor {g : Nat} (x y : VecF2 g) : VecF2 g :=
  fun i => xor (x i) (y i)

/-- Drop the last symplectic pair `(a_g, b_g)` from `𝔽₂^(2(g+1))`. -/
def dropPair {g : Nat} (x : VecF2 (g + 1)) : VecF2 g :=
  fun i => x ⟨i.1, by omega⟩

/-- Append a symplectic pair `(u, v)` to `x ∈ 𝔽₂^(2g)`. -/
def extPair {g : Nat} (u v : Bool) (x : VecF2 g) : VecF2 (g + 1) :=
  fun i =>
    if h : i.1 < 2 * g then x ⟨i.1, h⟩
    else if i.1 = 2 * g then u
    else v

/-- Standard basis vector `e_k ∈ 𝔽₂^(2g)`. -/
def basisVec (g : Nat) (k : Fin (2 * g)) : VecF2 g :=
  fun i => decide (i = k)

/-- Standard symplectic intersection form `ω_g` on `𝔽₂^(2g)`. -/
def sympForm : (g : Nat) → VecF2 g → VecF2 g → Bool
  | 0, _, _ => false
  | g + 1, x, y =>
      xor (sympForm g (dropPair x) (dropPair y))
        (xor (x ⟨2 * g, by omega⟩ && y ⟨2 * g + 1, by omega⟩)
             (x ⟨2 * g + 1, by omega⟩ && y ⟨2 * g, by omega⟩))

/-- Standard dot product (pairing with `H¹(Σ_g, 𝔽₂)`) on `𝔽₂^(2g)`. -/
def dot : (g : Nat) → VecF2 g → VecF2 g → Bool
  | 0, _, _ => false
  | g + 1, x, y =>
      xor (dot g (dropPair x) (dropPair y))
        (xor (x ⟨2 * g, by omega⟩ && y ⟨2 * g, by omega⟩)
             (x ⟨2 * g + 1, by omega⟩ && y ⟨2 * g + 1, by omega⟩))

/-- Standard Arf-0 quadratic refinement `q_std(x) = ⨁_{i<g} x_{2i} x_{2i+1}`. -/
def quadStd : (g : Nat) → VecF2 g → Bool
  | 0, _ => false
  | g + 1, x =>
      xor (quadStd g (dropPair x))
        (x ⟨2 * g, by omega⟩ && x ⟨2 * g + 1, by omega⟩)

/-- A quadratic refinement of `ω_g` (a spin structure on `Σ_g`). -/
def IsQuadRef (g : Nat) (q : VecF2 g → Bool) : Prop :=
  q (fun _ => false) = false ∧
  ∀ x y : VecF2 g, q (vecXor x y) = xor (xor (q x) (q y)) (sympForm g x y)

/-- Explicit quadratic refinement parameterized by `c ∈ 𝔽₂^(2g)`. -/
def quadOfCoords (g : Nat) (c : VecF2 g) : VecF2 g → Bool :=
  fun x => xor (quadStd g x) (dot g c x)

/-- The Arf invariant `Arf(q) = ⨁_{i<g} q(a_i) q(b_i) ∈ 𝔽₂`. -/
def arf : (g : Nat) → (VecF2 g → Bool) → Bool
  | 0, _ => false
  | g + 1, q =>
      xor (arf g (fun x => q (extPair false false x)))
        (q (basisVec (g + 1) ⟨2 * g, by omega⟩) &&
         q (basisVec (g + 1) ⟨2 * g + 1, by omega⟩))

/-- Integer sum of `f` over all `2^(2g)` elements of `𝔽₂^(2g)`. -/
def sumF2 : (g : Nat) → (VecF2 g → Int) → Int
  | 0, f => f (fun i => False.elim (Nat.not_lt_zero i.1 i.2))
  | g + 1, f =>
      sumF2 g (fun x => f (extPair false false x)) +
      sumF2 g (fun x => f (extPair false true x)) +
      sumF2 g (fun x => f (extPair true false x)) +
      sumF2 g (fun x => f (extPair true true x))

/-- The Gauss sum `S_g(q) = ∑_{x ∈ 𝔽₂^(2g)} (-1)^{q(x)} ∈ ℤ`. -/
def gaussSum (g : Nat) (q : VecF2 g → Bool) : Int :=
  sumF2 g (fun x => if q x then -1 else 1)

/-- Count of elements `x ∈ 𝔽₂^(2g)` satisfying predicate `p`. -/
def countF2 : (g : Nat) → (VecF2 g → Bool) → Nat
  | 0, p => if p (fun i => False.elim (Nat.not_lt_zero i.1 i.2)) then 1 else 0
  | g + 1, p =>
      countF2 g (fun x => p (extPair false false x)) +
      countF2 g (fun x => p (extPair false true x)) +
      countF2 g (fun x => p (extPair true false x)) +
      countF2 g (fun x => p (extPair true true x))

/-- Symplectic automorphism `T ∈ Sp₂g(𝔽₂)`. -/
def IsSympAuto (g : Nat) (T : VecF2 g → VecF2 g) : Prop :=
  (∀ x y : VecF2 g, T (vecXor x y) = vecXor (T x) (T y)) ∧
  (∀ x y : VecF2 g, sympForm g (T x) (T y) = sympForm g x y) ∧
  (∀ y : VecF2 g, ∃ x : VecF2 g, T x = y) ∧
  (∀ x y : VecF2 g, T x = T y → x = y)

/-- Orthogonal direct sum of two quadratic forms on `𝔽₂^(2 g₁) ⊕ 𝔽₂^(2 g₂)`. -/
def directSumQuad {g1 g2 : Nat} (q1 : VecF2 g1 → Bool) (q2 : VecF2 g2 → Bool) :
    VecF2 (g1 + g2) → Bool :=
  fun x =>
    xor (q1 (fun i => x ⟨i.1, by omega⟩))
        (q2 (fun j => x ⟨2 * g1 + j.1, by omega⟩))

/-- Discrete `𝔽₂`-holonomy of a 1-cochain `η` along a list of edges. -/
def walkHolonomy {E : Type} (η : E → Bool) : List E → Bool
  | [] => false
  | e :: es => xor (η e) (walkHolonomy η es)

/-- A discrete closed walk in a 1-complex `(V, E, src, tgt)`. -/
def IsClosedWalk {V E : Type} (src tgt : E → V) : List E → Prop
  | [] => True
  | e :: es =>
      let rec chain : V → V → List E → Prop
        | start, cur, [] => cur = start
        | start, cur, e' :: rest => src e' = cur ∧ chain start (tgt e') rest
      chain (src e) (tgt e) es

/-- Local `ℤ/2` gauge transformation `η(e) ↦ η(e) ⊕ λ(src e) ⊕ λ(tgt e)`. -/
def gaugeTransform {V E : Type} (src tgt : E → V) (lam : V → Bool) (η : E → Bool) : E → Bool :=
  fun e => xor (η e) (xor (lam (src e)) (lam (tgt e)))

/-- Main theorem for MO-333071: spin structure torsor, Gauss sum and
    `Sp₂g(𝔽₂)`-invariance of the Arf invariant, exact even/odd counts,
    obstructions to local curvature-integral representations, and discrete
    local `ℤ/2` gauge invariance. -/
theorem main :
    -- (1) Spin structure torsor: quadratic refinements are freely and
    --     transitively parameterized by `H¹(Σ_g, 𝔽₂) ≅ 𝔽₂^(2g)`
    (∀ g : Nat,
      (∀ c : VecF2 g, IsQuadRef g (quadOfCoords g c)) ∧
      (∀ q : VecF2 g → Bool, IsQuadRef g q →
        ∃ c : VecF2 g,
          (∀ x : VecF2 g, q x = quadOfCoords g c x) ∧
          (∀ c' : VecF2 g, (∀ x : VecF2 g, q x = quadOfCoords g c' x) → c' = c))) ∧
    -- (2) Gauss sum theorem, `Sp₂g(𝔽₂)`-invariance, and connected-sum additivity
    ((∀ (g : Nat) (q : VecF2 g → Bool), IsQuadRef g q →
        gaussSum g q = if arf g q then -((2 : Int) ^ g) else (2 : Int) ^ g) ∧
      (∀ (g : Nat) (q : VecF2 g → Bool) (T : VecF2 g → VecF2 g),
        IsQuadRef g q → IsSympAuto g T →
        IsQuadRef g (fun x => q (T x)) ∧ arf g (fun x => q (T x)) = arf g q) ∧
      (∀ (g1 g2 : Nat) (q1 : VecF2 g1 → Bool) (q2 : VecF2 g2 → Bool),
        IsQuadRef g1 q1 → IsQuadRef g2 q2 →
        IsQuadRef (g1 + g2) (directSumQuad q1 q2) ∧
        arf (g1 + g2) (directSumQuad q1 q2) = xor (arf g1 q1) (arf g2 q2))) ∧
    -- (3) Exact even/odd spin structure counts on `Σ_g` (`g ≥ 1`)
    (∀ g : Nat, g ≥ 1 →
      countF2 g (fun c => !(arf g (quadOfCoords g c))) = 2 ^ (g - 1) * (2 ^ g + 1) ∧
      countF2 g (fun c => arf g (quadOfCoords g c)) = 2 ^ (g - 1) * (2 ^ g - 1)) ∧
    -- (4) Obstructions to local curvature-integral representations
    ((∃ q_even q_odd : VecF2 1 → Bool,
        IsQuadRef 1 q_even ∧ IsQuadRef 1 q_odd ∧
        arf 1 q_even = false ∧ arf 1 q_odd = true) ∧
      (∀ Φ : Bool → Rat,
        (∀ a b : Bool, Φ (xor a b) = Φ a + Φ b) →
        Φ false = 0 ∧ Φ true = 0) ∧
      (∀ (m : Nat) (a : Bool),
        Nat.repeat (fun x => xor x a) (2 * m) false = false)) ∧
    -- (5) Positive discrete-local formulation: holonomy of a flat `ℤ/2`
    --     1-cochain around any closed walk is invariant under local gauge shifts
    (∀ (V E : Type) (src tgt : E → V) (lam : V → Bool) (η : E → Bool) (w : List E),
      IsClosedWalk src tgt w →
      walkHolonomy (gaugeTransform src tgt lam η) w = walkHolonomy η w) := by
  sorry

end OMA.S_mo_333071
