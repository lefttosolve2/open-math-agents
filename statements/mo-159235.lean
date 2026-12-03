import Mathlib.Algebra.Quaternion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.KrullDimension

/-!
# Connections between Riemann hypothesis for curves over finite fields and Ramanujan property for graphs

Source: https://mathoverflow.net/questions/159235

The proposed equality is between the Ihara zeta function of the Davidoff–Sarnak–Valette
Cayley graph and the zeta function of a curve over the graph's base field. The parameters are
the distinct odd primes of the `PGL₂` case in Section 4.2, where `q > 2√p` and `p`
is a nonsquare modulo `q`. The projective group is represented by invertible Hamilton
quaternions modulo scalar units, using the split quaternion description in that section.

A curve is a separated integral scheme of finite type and dimension one over the field.
Equality of the two zeta functions is expressed via the coefficients of their formal
logarithms. In degree `n > 0`, multiplying the coefficient by `n` gives the number
of rooted, cyclically nonbacktracking closed walks on the graph, or the number of
points of the curve over the degree-`n` extension, respectively.
-/

namespace OMA.S_mo_159235

open AlgebraicGeometry CategoryTheory

def scalarUnits (q : ℕ) : Subgroup (Quaternion (ZMod q))ˣ :=
  (Units.map (algebraMap (ZMod q) (Quaternion (ZMod q))).toMonoidHom).range

instance (q : ℕ) : (scalarUnits q).Normal where
  conj_mem a ha b := by
    obtain ⟨r, rfl⟩ := ha
    have hcomm : b * Units.map (algebraMap (ZMod q) (Quaternion (ZMod q))).toMonoidHom r =
        Units.map (algebraMap (ZMod q) (Quaternion (ZMod q))).toMonoidHom r * b :=
      by
        apply Units.ext
        change b.val * (r.val : Quaternion (ZMod q)) = (r.val : Quaternion (ZMod q)) * b.val
        exact (Quaternion.coe_commutes r.val b.val).symm
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨r, rfl⟩

abbrev ProjectiveGroup (q : ℕ) := (Quaternion (ZMod q))ˣ ⧸ scalarUnits q

def reduceQuaternion (q : ℕ) (a : Quaternion ℤ) : Quaternion (ZMod q) :=
  ⟨a.re, a.imI, a.imJ, a.imK⟩

/-- Distinguished norm-`p` quaternions in Section 2.6. The two choices with zero real
coordinate represent the same generator after passing to the projective group. -/
def distinguished (p : ℕ) (a : Quaternion ℤ) : Prop :=
  Quaternion.normSq a = (p : ℤ) ∧ 0 ≤ a.re ∧
    ((a.re % 2 = 1 ∧ a.imI % 2 = 0 ∧ a.imJ % 2 = 0 ∧ a.imK % 2 = 0) ∨
     (a.re % 2 = 0 ∧ a.imI % 2 = 1 ∧ a.imJ % 2 = 1 ∧ a.imK % 2 = 1))

def generators (p q : ℕ) : Set (ProjectiveGroup q) :=
  { g | ∃ a : Quaternion ℤ, distinguished p a ∧
      ∃ u : (Quaternion (ZMod q))ˣ, ↑u = reduceQuaternion q a ∧
        QuotientGroup.mk' (scalarUnits q) u = g }

/-- The list gives the successive Cayley generators. The starting vertex marks the walk,
and appending the first generator tests the last-to-first nonbacktracking condition. -/
def RootedWalk {G : Type*} [Group G] (S : Set G) (n : ℕ) :=
  G × { w : List G // w.length = n ∧ w.prod = 1 ∧ (∀ s ∈ w, s ∈ S) ∧
    (w ++ w.take 1).IsChain (fun a b => a * b ≠ 1) }

noncomputable abbrev fieldSpec (K : Type) [Field K] : Scheme := Spec (CommRingCat.of K)

/-- Points over the degree-`n` extension, with the structure map to the base field fixed. -/
def ExtensionPoints (q : ℕ) [Fact q.Prime] {X : Scheme} (f : X ⟶ fieldSpec (ZMod q))
    (n : ℕ) :=
  { x : fieldSpec (GaloisField q n) ⟶ X //
    x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (ZMod q) (GaloisField q n))) }

theorem main : ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
    Odd p → Odd q → p ≠ q → 4 * p < q ^ 2 → ¬ IsSquare (p : ZMod q) →
    ∃ (X : Scheme) (f : X ⟶ fieldSpec (ZMod q)),
      IsIntegral X ∧ IsSeparated f ∧ LocallyOfFiniteType f ∧ CompactSpace X ∧
        topologicalKrullDim X = 1 ∧
        ∀ n : ℕ, 0 < n →
          Nat.card (RootedWalk (generators p q) n) = Nat.card (ExtensionPoints q f n) := by sorry

end OMA.S_mo_159235
