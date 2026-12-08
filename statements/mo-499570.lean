import Mathlib

/-!
# Relation between path components of two space of functions

Source: https://mathoverflow.net/questions/499570
Credit: @bufoproover

For a natural number `n ≥ 2`, let `V` be the real Stiefel manifold of ordered
orthonormal pairs in Euclidean `n`-space, with the Euclidean coordinates indexed
by `Fin n`. Let `a` negate both vectors, and let `p` be the projection to the
projective Stiefel manifold, the quotient by this simultaneous sign change.
The antipodal map `a` is freely homotopic to the identity.

Let `F` consist of the continuous self-maps `f` of `V` for which
`p (f (a x)) = p (f x)` for every `x`. This uses the pointwise orbit condition
in the question: on a connected domain it is equivalent to the global
disjunction `f ∘ a = f` or `f ∘ a = a ∘ f`, but in dimension two the choice
can differ between components. Let `Fhat` consist of the continuous self-maps
`f` for which `f ∘ a` is freely homotopic to `f` or to `a ∘ f`.

What is the relation between the path components of `F` and `Fhat`? Do they
agree, are there cases or conditions under which they agree, and how are their
groups of units related? Both spaces inherit the compact-open topology. The
identity singles out a component but does not restrict the set of components.
Multiplication is induced by composition, and a component is a unit when
both composites with an inverse representative can be joined to the identity
by paths in the same mapping space.

The affirmative formulation asks whether the inclusion gives a bijection on
path components in every dimension in the stated range. The bijection must
send each representative to the same self-map in `Fhat`. It thus respects
composition and the distinguished component, and identifies the unit groups.
-/

namespace OMA.S_mo_499570

abbrev V (n : ℕ) :=
  {v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) //
    ‖v.1‖ = 1 ∧ ‖v.2‖ = 1 ∧ inner ℝ v.1 v.2 = 0}

noncomputable def antipodal (n : ℕ) : ContinuousMap (V n) (V n) where
  toFun v := ⟨(-v.1.1, -v.1.2), by
    change ‖-v.1.1‖ = 1 ∧ ‖-v.1.2‖ = 1 ∧ inner ℝ (-v.1.1) (-v.1.2) = 0
    simpa only [norm_neg, inner_neg_left, inner_neg_right, neg_neg] using v.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h₁ : Continuous (fun v : V n => -v.1.1) :=
      (continuous_fst.comp continuous_subtype_val).neg
    have h₂ : Continuous (fun v : V n => -v.1.2) :=
      (continuous_snd.comp continuous_subtype_val).neg
    exact h₁.prodMk h₂

abbrev PV (n : ℕ) :=
  Quot (fun x y : V n => y = antipodal n x)

def p (n : ℕ) (x : V n) : PV n :=
  Quot.mk _ x

def F (n : ℕ) : Set (ContinuousMap (V n) (V n)) :=
  {f | ∀ x : V n, p n (f (antipodal n x)) = p n (f x)}

def Fhat (n : ℕ) : Set (ContinuousMap (V n) (V n)) :=
  {f | ContinuousMap.Homotopic (f.comp (antipodal n)) f ∨
    ContinuousMap.Homotopic (f.comp (antipodal n)) ((antipodal n).comp f)}

abbrev component {X : Type*} [TopologicalSpace X] (x : X) : ZerothHomotopy X := by
  first
  | exact ZerothHomotopy.mk x
  | exact Quotient.mk _ x
  | exact Quot.mk _ x

def IsUnitComponent {X : Type*} [TopologicalSpace X]
    (S : Set (ContinuousMap X X)) (c : ZerothHomotopy S) : Prop :=
  ∃ f g : S, component f = c ∧
    JoinedIn S (f.val.comp g.val) (ContinuousMap.id X) ∧
    JoinedIn S (g.val.comp f.val) (ContinuousMap.id X)

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ e : ZerothHomotopy (F n) ≃ ZerothHomotopy (Fhat n),
        (∀ f : F n, ∃ g : Fhat n,
          g.val = f.val ∧ e (component f) = component g) ∧
        (∀ c, IsUnitComponent (F n) c ↔ IsUnitComponent (Fhat n) (e c)) := by
  sorry

end OMA.S_mo_499570
