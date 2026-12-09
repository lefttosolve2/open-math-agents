import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #216314: Does the $D$-property have universal objects?

A topological space $(X, \tau)$ is called a $D$-space if whenever one is given a
neighborhood $N(x)$ of $x$ for each $x \in X$, there is a closed discrete subset
$D \subseteq X$ such that $\{N(x) : x \in D\}$ covers $X$.

Question: Given any space $X$, is there a $D$-space $X_D$ and a continuous map
$\varepsilon_D : X \to X_D$ such that for every continuous map $f : X \to Z$ from $X$
to a $D$-space $Z$, there is a unique continuous map $f_D : X_D \to Z$ with
$f = f_D \circ \varepsilon_D$?

Answer: No.
-/

namespace OMA.S_mo_216314

universe u

/-- A topological space on a carrier type in universe `u`. -/
structure TopSpace where
  carrier : Type u
  IsOpen : (carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (F : (carrier → Prop) → Prop),
    (∀ U, F U → IsOpen U) → IsOpen (fun x => ∃ U, F U ∧ U x)

/-- A subset of `X` is closed if its complement is open. -/
def IsClosed (X : TopSpace.{u}) (A : X.carrier → Prop) : Prop :=
  X.IsOpen (fun x => ¬ A x)

/-- A subset `D` of `X` is discrete in the subspace topology if every point of `D`
is isolated in `D`. -/
def IsDiscrete (X : TopSpace.{u}) (D : X.carrier → Prop) : Prop :=
  ∀ x, D x → ∃ U, X.IsOpen U ∧ U x ∧ ∀ y, D y → U y → y = x

/-- A subset `S` of `X` is a neighborhood of `x` if it contains an open set containing `x`. -/
def IsNeighborhood (X : TopSpace.{u}) (x : X.carrier) (S : X.carrier → Prop) : Prop :=
  ∃ U, X.IsOpen U ∧ U x ∧ ∀ y, U y → S y

/-- A topological space `X` is a `D`-space if for every neighborhood assignment
`N : X → 𝒫(X)`, there is a closed discrete subset `D ⊆ X` such that `{N x | x ∈ D}`
covers `X`. -/
def IsDSpace (X : TopSpace.{u}) : Prop :=
  ∀ N : X.carrier → (X.carrier → Prop),
    (∀ x, IsNeighborhood X x (N x)) →
    ∃ D : X.carrier → Prop,
      IsClosed X D ∧ IsDiscrete X D ∧ ∀ y, ∃ x, D x ∧ N x y

/-- A map `f : X → Y` between topological spaces is continuous if the preimage of every
open set in `Y` is open in `X`. -/
def Continuous (X Y : TopSpace.{u}) (f : X.carrier → Y.carrier) : Prop :=
  ∀ U, Y.IsOpen U → X.IsOpen (fun x => U (f x))

/-- The category of `D`-spaces is not reflective in `Top`: there exists a topological
space `X` with no universal continuous map `ε_D : X → X_D` into a `D`-space `X_D`. -/
theorem main :
    ¬ (∀ X : TopSpace.{u},
        ∃ (XD : TopSpace.{u}) (eps : X.carrier → XD.carrier),
          IsDSpace XD ∧
          Continuous X XD eps ∧
          ∀ (Z : TopSpace.{u}), IsDSpace Z →
            ∀ (f : X.carrier → Z.carrier), Continuous X Z f →
              ∃! (fD : XD.carrier → Z.carrier),
                Continuous XD Z fD ∧ ∀ x, fD (eps x) = f x) := by
  sorry

end OMA.S_mo_216314
