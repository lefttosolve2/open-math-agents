import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Module.Defs

/-!
# Hybrid Algebras and Colored Lie Superalgebras (`mo-48219`)

Given an abelian group `Γ` and a Lie algebra `g`, a hybrid algebra over `(g, Γ)` is a
`Γ`-graded collection of `g`-modules `V_a` equipped with `g`-equivariant intertwining
brackets `V_a × V_b -> V_{a+b}`. A major class of examples is given by `Γ`-colored Lie
superalgebras (Scheunert's `ε`-Lie algebras), where `ε : Γ × Γ -> k` is a commutation
factor (skew-symmetric bicharacter).

This file formalizes:
1. Structural properties of commutation factors: `ε(0, a) = ε(a, 0) = 1`, `ε(a, a)^2 = 1`,
   and the canonical parity homomorphism `ε(a + b, a + b) = ε(a, a) * ε(b, b)`.
2. Hybrid algebra extraction: every `Γ`-colored Lie superalgebra `(L, H, ε, br)` is a
   hybrid algebra over `(L_0, Γ)` (degree-0 piece `L_0` is an ordinary Lie algebra, each
   `L_a` is an `L_0`-module, and each bracket component is `L_0`-equivariant).
3. Scheunert's 2-cocycle twist theorem: twisting the bracket by any invertible 2-cocycle
   `σ : Γ × Γ -> k` (`br_σ(x, y) = σ(a, b) • br(x, y)`) yields a `Γ`-graded
   `ε'`-Lie bracket with twisted factor `ε'(a, b) = ε(a, b) * σ(a, b) * σ(b, a)⁻¹`,
   preserving parity `ε'(a, a) = ε(a, a)` and skew-symmetry `ε'(a, b) * ε'(b, a) = 1`,
   and preserving the `(L_0, Γ)`-module action when `σ(0, a) = 1`.
4. Bicharacter specialization: every invertible bicharacter `σ` is a 2-cocycle whose
   twisted factor `ε'` is again a commutation factor.
-/

namespace OMA.S_mo_48219

/-- A commutation factor (skew-symmetric bicharacter) `ε : Γ × Γ -> k`. -/
def IsCommutationFactor {k Γ : Type} [CommRing k] [AddCommGroup Γ]
    (ε : Γ → Γ → k) : Prop :=
  (∀ a b c : Γ, ε (a + b) c = ε a c * ε b c) ∧
  (∀ a b c : Γ, ε a (b + c) = ε a b * ε a c) ∧
  (∀ a b : Γ, ε a b * ε b a = 1)

/-- An invertible 2-cocycle `(σ, σInv)` on `Γ` with values in `k`. -/
def IsTwoCocycle {k Γ : Type} [CommRing k] [AddCommGroup Γ]
    (σ σInv : Γ → Γ → k) : Prop :=
  (∀ a b : Γ, σ a b * σInv a b = 1) ∧
  (∀ a b c : Γ, σ a b * σ (a + b) c = σ a (b + c) * σ b c)

/-- A `Γ`-graded family of `k`-submodules inside a `k`-module `L`. -/
def IsGradedSubmodule (k : Type) {Γ L : Type} [CommRing k] [AddCommGroup Γ]
    [AddCommGroup L] [Module k L] (H : Γ → L → Prop) : Prop :=
  (∀ a : Γ, H a 0) ∧
  (∀ a : Γ, ∀ x y : L, H a x → H a y → H a (x + y)) ∧
  (∀ a : Γ, ∀ c : k, ∀ x : L, H a x → H a (c • x))

/-- A `Γ`-colored Lie superalgebra (`ε`-Lie algebra) over `k`. -/
def IsColoredLieAlgebra (k : Type) {Γ L : Type} [CommRing k] [AddCommGroup Γ]
    [AddCommGroup L] [Module k L] (H : Γ → L → Prop)
    (ε : Γ → Γ → k) (br : L → L → L) : Prop :=
  IsGradedSubmodule k H ∧
  (∀ x y z : L, br (x + y) z = br x z + br y z) ∧
  (∀ x y z : L, br x (y + z) = br x y + br x z) ∧
  (∀ c : k, ∀ x y : L, br (c • x) y = c • br x y) ∧
  (∀ c : k, ∀ x y : L, br x (c • y) = c • br x y) ∧
  (∀ a b : Γ, ∀ x y : L, H a x → H b y → H (a + b) (br x y)) ∧
  (∀ a b : Γ, ∀ x y : L, H a x → H b y → br x y = -(ε a b • br y x)) ∧
  (∀ a b : Γ, ∀ x y z : L, H a x → H b y →
    br x (br y z) = br (br x y) z + ε a b • br y (br x z))

/-- A hybrid algebra over `(L_0, Γ)`: `L_0` is an ordinary Lie algebra, each `L_a` is an
`L_0`-module, and each bracket `L_a × L_b -> L_{a+b}` is `L_0`-equivariant. -/
def IsHybridAlgebra (k : Type) {Γ L : Type} [CommRing k] [AddCommGroup Γ]
    [AddCommGroup L] [Module k L] (H : Γ → L → Prop) (br : L → L → L) : Prop :=
  (∀ x y : L, H 0 x → H 0 y → H 0 (br x y)) ∧
  (∀ x y : L, H 0 x → H 0 y → br x y = -(br y x)) ∧
  (∀ x y z : L, H 0 x → H 0 y → H 0 z →
    br x (br y z) = br (br x y) z + br y (br x z)) ∧
  (∀ a : Γ, ∀ x v : L, H 0 x → H a v → H a (br x v)) ∧
  (∀ a : Γ, ∀ x y v : L, H 0 x → H 0 y → H a v →
    br (br x y) v = br x (br y v) - br y (br x v)) ∧
  (∀ a b : Γ, ∀ x u v : L, H 0 x → H a u → H b v →
    br x (br u v) = br (br x u) v + br u (br x v))

/-- Twisted commutation factor `ε'(a, b) = ε(a, b) * σ(a, b) * σ(b, a)⁻¹`. -/
def twistedFactor {k Γ : Type} [CommRing k] (ε σ σInv : Γ → Γ → k) : Γ → Γ → k :=
  fun a b => ε a b * σ a b * σInv b a

/-- Twisted homogeneous bracket `br_σ(x, y) = σ(a, b) • br(x, y)` for `x ∈ H a, y ∈ H b`. -/
def twistedBr {k Γ L : Type} [CommRing k] [AddCommGroup L] [Module k L]
    (σ : Γ → Γ → k) (br : L → L → L) (a b : Γ) (x y : L) : L :=
  σ a b • br x y

/-- Main theorem: every `Γ`-colored Lie superalgebra gives a `(L_0, Γ)`-hybrid algebra,
its commutation factor induces a parity homomorphism `Γ -> {±1}`, and twisting by any
invertible 2-cocycle `σ` yields the Scheunert twisted `ε'`-Lie bracket (reducing colored
Lie superalgebras to ordinary graded Lie algebras and Lie superalgebras). -/
theorem main :
    ∀ {k Γ L : Type} [CommRing k] [AddCommGroup Γ] [AddCommGroup L] [Module k L]
      (H : Γ → L → Prop) (ε : Γ → Γ → k) (br : L → L → L),
    IsCommutationFactor ε →
    IsColoredLieAlgebra k H ε br →
    -- (1) Commutation factor unit and parity homomorphism properties
    ((∀ a : Γ, ε 0 a = 1 ∧ ε a 0 = 1) ∧
     (∀ a : Γ, ε a a * ε a a = 1) ∧
     (∀ a b : Γ, ε (a + b) (a + b) = ε a a * ε b b)) ∧
    -- (2) Extraction of a (L_0, Γ)-hybrid algebra structure
    IsHybridAlgebra k H br ∧
    -- (3) Scheunert 2-cocycle twist theorem
    (∀ σ σInv : Γ → Γ → k, IsTwoCocycle σ σInv →
      (∀ a : Γ, twistedFactor ε σ σInv a a = ε a a) ∧
      (∀ a b : Γ, twistedFactor ε σ σInv a b * twistedFactor ε σ σInv b a = 1) ∧
      (∀ a b : Γ, ∀ x y : L, H a x → H b y → H (a + b) (twistedBr σ br a b x y)) ∧
      (∀ a b : Γ, ∀ x y : L, H a x → H b y →
        twistedBr σ br a b x y =
          -(twistedFactor ε σ σInv a b • twistedBr σ br b a y x)) ∧
      (∀ a b c : Γ, ∀ x y z : L, H a x → H b y → H c z →
        twistedBr σ br a (b + c) x (twistedBr σ br b c y z) =
          twistedBr σ br (a + b) c (twistedBr σ br a b x y) z +
          twistedFactor ε σ σInv a b •
            twistedBr σ br b (a + c) y (twistedBr σ br a c x z)) ∧
      ((∀ a : Γ, σ 0 a = 1) →
        ∀ a : Γ, ∀ x v : L, twistedBr σ br 0 a x v = br x v)) ∧
    -- (4) Invertible bicharacters are 2-cocycles whose twisted factor is a commutation factor
    (∀ σ σInv : Γ → Γ → k,
      (∀ a b c : Γ, σ (a + b) c = σ a c * σ b c) →
      (∀ a b c : Γ, σ a (b + c) = σ a b * σ a c) →
      (∀ a b : Γ, σ a b * σInv a b = 1) →
      IsTwoCocycle σ σInv ∧ IsCommutationFactor (twistedFactor ε σ σInv)) := by
  sorry

end OMA.S_mo_48219
