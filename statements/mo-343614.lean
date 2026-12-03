import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Sets.Opens

/-!
# Recovering continuous real functions by maps to the (C^p) real line

Source: https://mathoverflow.net/questions/343614

For every topological space equipped with its sheaf of continuous real-valued
functions, and for every (p), the comparison in the question is an isomorphism.
This gives a class of examples without any manifold hypothesis.

We use the concrete local-section model of these real locally ringed spaces.
A map consists of a continuous base map and real ring homomorphisms on opens
of the target, compatible with restriction. Locality on stalks is expressed by
preserving vanishing at points. Indeed, a germ in either function sheaf is a
unit exactly when its value at the point is nonzero: take the reciprocal on a
small open neighborhood where the representative is nonzero. The comparison
uses the identity coordinate on the real line as its section.
-/

open TopologicalSpace
open scoped ContDiff

namespace OMA.S_mo_343614

/-- Sections of the sheaf (C^p) on the given real open. Ambient extensions
are identified by restricting their values to the open. -/
noncomputable def sections (p : ℕ∞ω) (W : Opens ℝ) : Subring (W → ℝ) where
  carrier := {s | ∃ f : ℝ → ℝ, ContDiffOn ℝ p f W ∧ ∀ x : W, f x = s x}
  zero_mem' := ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩
  one_mem' := ⟨fun _ => 1, contDiffOn_const, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨f, hf, hfa⟩ ⟨g, hg, hgb⟩
    exact ⟨f + g, hf.add hg, fun x => congrArg₂ (· + ·) (hfa x) (hgb x)⟩
  mul_mem' := by
    rintro a b ⟨f, hf, hfa⟩ ⟨g, hg, hgb⟩
    exact ⟨f * g, hf.mul hg, fun x => congrArg₂ (· * ·) (hfa x) (hgb x)⟩
  neg_mem' := by
    rintro a ⟨f, hf, hfa⟩
    exact ⟨-f, hf.neg, fun x => congrArg Neg.neg (hfa x)⟩

noncomputable def constant (p : ℕ∞ω) (W : Opens ℝ) (c : ℝ) : sections p W :=
  ⟨fun _ => c, ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩⟩

noncomputable def coordinate (p : ℕ∞ω) : sections p (⊤ : Opens ℝ) :=
  ⟨fun x => x.val, ⟨id, contDiffOn_id, fun _ => rfl⟩⟩

noncomputable def restrictSection {p : ℕ∞ω} {V W : Opens ℝ} (h : V ≤ W)
    (s : sections p W) : sections p V :=
  ⟨fun x => s.val ⟨x.val, h x.property⟩, by
    obtain ⟨f, hf, hs⟩ := s.property
    exact ⟨f, hf.mono h, fun x => hs ⟨x.val, h x.property⟩⟩⟩

abbrev inverseOpen {X : Type*} [TopologicalSpace X] (t : C(X, ℝ)) (W : Opens ℝ) :=
  {x : X // t x ∈ W}

/-- A locally real-ringed-space map from the continuous-function space on
(X) to the (C^p) real line, expressed on sections of the target opens. -/
structure LocalPullback (p : ℕ∞ω) (X : Type*) [TopologicalSpace X] where
  base : C(X, ℝ)
  pull : ∀ W : Opens ℝ, sections p W →+* C(inverseOpen base W, ℝ)
  constants : ∀ W c x, pull W (constant p W c) x = c
  restriction : ∀ {V W : Opens ℝ} (h : V ≤ W) (s : sections p W) (x : inverseOpen base V),
    pull V (restrictSection h s) x = pull W s ⟨x.val, h x.property⟩
  local_on_germs : ∀ W s (x : inverseOpen base W),
    s.val ⟨base x.val, x.property⟩ = 0 → pull W s x = 0

noncomputable def comparison {p : ℕ∞ω} {X : Type*} [TopologicalSpace X]
    (g : LocalPullback p X) : C(X, ℝ) :=
  (g.pull ⊤ (coordinate p)).comp
    ⟨fun x => ⟨x, by trivial⟩, continuous_id.subtype_mk _⟩

/-- Pullback along a continuous map between continuous-function spaces.
For inclusions of opens this is the restriction map of the hom-sheaf. -/
noncomputable def precomp {p : ℕ∞ω} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (g : LocalPullback p X) (i : C(Y, X)) :
    LocalPullback p Y where
  base := g.base.comp i
  pull W :=
    { toFun := fun s => (g.pull W s).comp
        ⟨fun y => ⟨i y.val, y.property⟩,
          (i.continuous.comp continuous_subtype_val).subtype_mk _⟩
      map_zero' := by rw [map_zero]; rfl
      map_one' := by rw [map_one]; rfl
      map_add' := by intro a b; rw [map_add]; rfl
      map_mul' := by intro a b; rw [map_mul]; rfl }
  constants W c y := g.constants W c ⟨i y.val, y.property⟩
  restriction h s y := g.restriction h s ⟨i y.val, y.property⟩
  local_on_germs W s y h := g.local_on_germs W s ⟨i y.val, y.property⟩ h

theorem main : ∀ p : ℕ∞ω,
    (∀ (X : Type*) [TopologicalSpace X], Function.Bijective (comparison (p := p) (X := X))) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
      (g : LocalPullback p X) (i : C(Y, X)), comparison (precomp g i) = (comparison g).comp i) :=
  by sorry

end OMA.S_mo_343614
