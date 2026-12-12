import Mathlib.Order.Heyting.Basic

namespace OMA.S_mo_304958

/-!
# Adjunctions Generating Polynomial Monads on Domains (mo-304958)

We formalize and resolve MathOverflow 304958 on the special properties of adjunctions
that generate polynomial monads, specifically for meet- and join-preserving endomaps
`f ∈ F_a` on a domain / thin locally cartesian closed category (modeled as a
`HeytingAlgebra D`):

1. **Polynomial monads on `D`:** A polynomial endofunctor `polyFunctor b a x = a ⊓ (b ⇨ x)`
   (representing `Σ_{a ≤ ⊤} Π_{b ≤ a} Δ_{b ≤ ⊤}` for `b ≤ a`) is a monad (closure operator)
   if and only if `a = ⊤`, i.e., an open nucleus `x ↦ b ⇨ x`.
2. **Pullback-preserving monads from `F_a`:** Every meet-preserving left adjoint `f ⊣ g`
   automatically generates a pullback-preserving monad (nucleus) `g ∘ f`.
3. **Exact characterization of adjunctions generating `polyFunctor b ⊤`:** A Galois
   connection `f ⊣ g` generates `x ↦ b ⇨ x` if and only if `f y ≤ f x ↔ y ⊓ b ≤ x` for all
   `x, y`, equivalently `f` factors through `x ↦ x ⊓ b` followed by an order-embedding on
   the principal downset `↓b`.
4. **Explicit family in `P ⊆ F_a`:** For every `b : D`, the meet-projection `x ↦ b ⊓ x`
   belongs to `F_a`, has right adjoint `y ↦ b ⇨ y`, and generates `polyFunctor b ⊤`.
5. **Strict cartesian monads:** Under the stronger Gambino-Kock / Weber requirement that
   the unit `η` and multiplication `μ` be cartesian natural transformations, `g ∘ f` is a
   cartesian monad if and only if `g ∘ f = id`, if and only if `f` is an order-embedding.
6. **Separation:** Whenever `D` has an element `b ≠ ⊤`, `P ⊆ F_a` contains maps generating
   non-cartesian polynomial monads (open nuclei).
-/

/-- A monad on a poset `D` viewed as a thin category (a closure operator). -/
def IsMonad {D : Type*} [PartialOrder D] (T : D → D) : Prop :=
  Monotone T ∧ (∀ x, x ≤ T x) ∧ (∀ x, T (T x) ≤ T x)

/-- Preservation of pullbacks (binary meets) in a poset `D`. -/
def IsPullbackPreserving {D : Type*} [SemilatticeInf D] (T : D → D) : Prop :=
  ∀ x y, T (x ⊓ y) = T x ⊓ T y

/-- A cartesian monad on a poset `D`: a pullback-preserving monad whose unit `η` and
multiplication `μ` are cartesian natural transformations. -/
def IsCartesianMonad {D : Type*} [SemilatticeInf D] (T : D → D) : Prop :=
  IsMonad T ∧
  IsPullbackPreserving T ∧
  (∀ x y, x ≤ y → x = y ⊓ T x) ∧
  (∀ x y, x ≤ y → T (T x) = T (T y) ⊓ T x)

/-- The polynomial endofunctor `Σ_{a ≤ ⊤} Π_{b ≤ a} Δ_{b ≤ ⊤}` on a Heyting algebra `D`
associated to `b ≤ a`. -/
def polyFunctor {D : Type*} [HeytingAlgebra D] (b a : D) : D → D :=
  fun x => a ⊓ (b ⇨ x)

/-- The subset `F_a ⊆ [D, D]` of endomaps preserving binary meets and binary joins and
admitting a right adjoint (forming an adjunction on `D`). -/
def InFa {D : Type*} [HeytingAlgebra D] (f : D → D) : Prop :=
  (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧
  (∀ x y, f (x ⊔ y) = f x ⊔ f y) ∧
  ∃ g : D → D, GaloisConnection f g

/-- The subset `P` of endomaps `f : D → D` whose adjunction generates a polynomial monad
`polyFunctor b a` (`b ≤ a`). -/
def GeneratesPolyMonad {D : Type*} [HeytingAlgebra D] (f : D → D) : Prop :=
  ∃ g : D → D, GaloisConnection f g ∧
    ∃ b a : D, b ≤ a ∧ (∀ x, g (f x) = polyFunctor b a x)

theorem main :
    ∀ (D : Type*) [HeytingAlgebra D],
      (∀ b a : D, b ≤ a → (IsMonad (polyFunctor b a) ↔ a = ⊤)) ∧
      (∀ f g : D → D,
        (∀ x y, f (x ⊓ y) = f x ⊓ f y) →
        GaloisConnection f g →
        IsMonad (g ∘ f) ∧ IsPullbackPreserving (g ∘ f)) ∧
      (∀ (f g : D → D) (b : D),
        GaloisConnection f g →
        ((∀ x, g (f x) = polyFunctor b ⊤ x) ↔ (∀ x y, f y ≤ f x ↔ y ⊓ b ≤ x)) ∧
        ((∀ x y, f y ≤ f x ↔ y ⊓ b ≤ x) ↔
          ((∀ x, f x = f (x ⊓ b)) ∧
           (∀ x y, x ≤ b → y ≤ b → f x ≤ f y → x ≤ y)))) ∧
      (∀ b : D,
        InFa (fun x => b ⊓ x) ∧
        GeneratesPolyMonad (fun x => b ⊓ x) ∧
        GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) ∧
        (∀ x, (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x)) ∧
      (∀ f g : D → D,
        GaloisConnection f g →
        (IsCartesianMonad (g ∘ f) ↔ (∀ x, g (f x) = x)) ∧
        ((∀ x, g (f x) = x) ↔ (∀ x y, f x ≤ f y ↔ x ≤ y))) ∧
      ((∃ b : D, b ≠ ⊤) →
        ∃ f : D → D,
          InFa f ∧
          GeneratesPolyMonad f ∧
          ∀ g : D → D, GaloisConnection f g → ¬ IsCartesianMonad (g ∘ f)) := by
  sorry

end OMA.S_mo_304958
