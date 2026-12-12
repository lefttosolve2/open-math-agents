import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Separation.GDelta

/-!
# MathOverflow 408590: Softness of cellular acyclic Serre fibrations of finite CW complexes

Asked by misha gavrilovich on MathOverflow (https://mathoverflow.net/questions/408590): following
E. V. Shchepin, *Soft maps of manifolds*, Uspekhi Mat. Nauk 39:5 (1984), 209-224, Section 2, a
continuous map `g : Y₁ → Y₂` is called *soft* with respect to a pair `(X, A)` with `A ⊆ X` when the
inclusion `A ↪ X` has the left lifting property with respect to `g`. Is every acyclic Serre
fibration `g : Y₁ → Y₂` that is a cellular map of finite CW complexes necessarily soft for every
pair `(X, A)` where `A` is a closed subset of a hereditarily perfectly normal space `X`?
-/

namespace OMA.S_mo_408590

universe u v w

/-- A map `g : Y₁ → Y₂` between CW complexes is cellular when it is continuous and sends the
`n`-skeleton of `Y₁` into the `n`-skeleton of `Y₂` for every `n : ℕ`. -/
def IsCellularMap {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [T2Space Y₁] [T2Space Y₂]
    [Topology.CWComplex (Set.univ : Set Y₁)] [Topology.CWComplex (Set.univ : Set Y₂)]
    (g : Y₁ → Y₂) : Prop :=
  Continuous g ∧ ∀ n : ℕ,
    Set.MapsTo g (Topology.CWComplex.skeleton (Set.univ : Set Y₁) n : Set Y₁)
      (Topology.CWComplex.skeleton (Set.univ : Set Y₂) n : Set Y₂)

/-- A map `g : Y₁ → Y₂` is a Serre fibration when it is continuous and has the homotopy lifting
property with respect to every cube `I^n = Fin n → unitInterval` (`n : ℕ`). -/
def IsSerreFibration {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (g : Y₁ → Y₂) : Prop :=
  Continuous g ∧
    ∀ (n : ℕ) (f₀ : (Fin n → unitInterval) → Y₁)
      (H : (Fin n → unitInterval) × unitInterval → Y₂),
      Continuous f₀ → Continuous H → (∀ x, g (f₀ x) = H (x, 0)) →
      ∃ H' : (Fin n → unitInterval) × unitInterval → Y₁,
        Continuous H' ∧ (∀ x, H' (x, 0) = f₀ x) ∧ ∀ x t, g (H' (x, t)) = H (x, t)

/-- The map `π_0(Y₁) → π_0(Y₂)` on path components induced by a continuous map `g : Y₁ → Y₂`. -/
def inducedZerothHomotopy {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : Y₁ → Y₂} (hg : Continuous g) : ZerothHomotopy Y₁ → ZerothHomotopy Y₂ :=
  Quotient.map' g (fun _ _ h => Nonempty.elim h fun p => ⟨p.map hg⟩)

/-- The map `π_n(Y₁, y) → π_n(Y₂, g y)` on homotopy groups induced by a continuous map
`g : Y₁ → Y₂`. -/
def inducedHomotopyGroup {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : Y₁ → Y₂} (hg : Continuous g) (n : ℕ) (y : Y₁) :
    HomotopyGroup.Pi n Y₁ y → HomotopyGroup.Pi n Y₂ (g y) :=
  Quotient.map'
    (fun l => ⟨ContinuousMap.comp ⟨g, hg⟩ l.1, fun x hx => congr_arg g (l.2 x hx)⟩)
    (fun _ _ h => Nonempty.elim h fun H =>
      ⟨{ toContinuousMap := ContinuousMap.comp ⟨g, hg⟩ H.toContinuousMap
         map_zero_left := fun x => congr_arg g (H.map_zero_left x)
         map_one_left := fun x => congr_arg g (H.map_one_left x)
         prop' := fun t x hx => congr_arg g (H.prop' t x hx) }⟩)

/-- A map `g : Y₁ → Y₂` is a weak homotopy equivalence when it is continuous, induces a bijection
on path components `π_0(Y₁) → π_0(Y₂)`, and induces a bijection `π_n(Y₁, y) → π_n(Y₂, g y)` for
every `n ≥ 1` and every basepoint `y : Y₁`. -/
def IsWeakHomotopyEquivalence {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] (g : Y₁ → Y₂) : Prop :=
  ∃ hg : Continuous g,
    Function.Bijective (inducedZerothHomotopy hg) ∧
      ∀ (n : ℕ) (y : Y₁), Function.Bijective (inducedHomotopyGroup hg (n + 1) y)

/-- A map `g : Y₁ → Y₂` is an acyclic Serre fibration when it is both a Serre fibration and a weak
homotopy equivalence. -/
def IsAcyclicSerreFibration {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] (g : Y₁ → Y₂) : Prop :=
  IsSerreFibration g ∧ IsWeakHomotopyEquivalence g

/-- A map `g : Y₁ → Y₂` is soft (in the sense of Shchepin) with respect to a pair `(X, A)` when
every commutative square from the inclusion `A ↪ X` to `g` admits a continuous diagonal lift
`F : X → Y₁`. -/
def IsSoftForPair {Y₁ : Type u} {Y₂ : Type v} {X : Type w}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace X]
    (g : Y₁ → Y₂) (A : Set X) : Prop :=
  ∀ (f : A → Y₁) (h : X → Y₂), Continuous f → Continuous h →
    (∀ a : A, g (f a) = h a.1) →
    ∃ F : X → Y₁, Continuous F ∧ (∀ a : A, F a.1 = f a) ∧ ∀ x : X, g (F x) = h x

/-- MathOverflow 408590: every cellular acyclic Serre fibration between finite CW complexes is soft
with respect to every pair `(X, A)` where `A` is a closed subset of a hereditarily perfectly normal
topological space `X`. -/
theorem main :
    ∀ (Y₁ : Type u) (Y₂ : Type v) [TopologicalSpace Y₁] [TopologicalSpace Y₂]
      [T2Space Y₁] [T2Space Y₂]
      [Topology.CWComplex (Set.univ : Set Y₁)] [Topology.CWComplex (Set.univ : Set Y₂)]
      [Topology.CWComplex.Finite (Set.univ : Set Y₁)]
      [Topology.CWComplex.Finite (Set.univ : Set Y₂)]
      (g : Y₁ → Y₂),
      IsCellularMap g → IsAcyclicSerreFibration g →
      ∀ (X : Type w) [TopologicalSpace X],
        (∀ S : Set X, PerfectlyNormalSpace S) →
        ∀ (A : Set X), IsClosed A → IsSoftForPair g A := by
  sorry

end OMA.S_mo_408590
