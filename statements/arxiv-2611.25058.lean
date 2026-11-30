import Mathlib

/-!
# Symmetries of four components of a trilinear form

Source: https://arxiv.org/abs/2611.25058, Proposition 7.
Authors: Elisabeth Remm and Michel Goze.

The four components are signed sums over permutations of the arguments.
The first two are symmetric in the first pair of arguments, the other
two are antisymmetric, and each satisfies its corresponding three-term identity.
-/

namespace OMA.S_arxiv_2611_25058

abbrev Trilinear (V : Type) [AddCommGroup V] [Module ℝ V] :=
  MultilinearMap ℝ (fun _ : Fin 3 => V) ℝ

def eval {V : Type} [AddCommGroup V] [Module ℝ V] (f : Trilinear V) (x y z : V) : ℝ :=
  f ![x, y, z]

def u₁ {V : Type} [AddCommGroup V] [Module ℝ V] (f : Trilinear V) (x y z : V) : ℝ :=
  eval f x y z + eval f y x z - eval f x z y - eval f y z x

def u₂ {V : Type} [AddCommGroup V] [Module ℝ V] (f : Trilinear V) (x y z : V) : ℝ :=
  eval f x y z + eval f y x z - eval f z y x - eval f z x y

def u₃ {V : Type} [AddCommGroup V] [Module ℝ V] (f : Trilinear V) (x y z : V) : ℝ :=
  eval f x y z - eval f y x z + eval f x z y - eval f y z x

def u₄ {V : Type} [AddCommGroup V] [Module ℝ V] (f : Trilinear V) (x y z : V) : ℝ :=
  eval f x y z - eval f y x z + eval f z y x - eval f z x y

def symmetricIdentities {V : Type} (g : V → V → V → ℝ) : Prop :=
  ∀ x y z, g x y z - g y x z = 0 ∧ g x y z + g z y x + g x z y = 0

def antisymmetricIdentities {V : Type} (g : V → V → V → ℝ) : Prop :=
  ∀ x y z, g x y z + g y x z = 0 ∧ g x y z - g z y x - g x z y = 0

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (f : Trilinear V),
    symmetricIdentities (u₁ f) ∧ symmetricIdentities (u₂ f) ∧
    antisymmetricIdentities (u₃ f) ∧ antisymmetricIdentities (u₄ f) := by
  sorry

end OMA.S_arxiv_2611_25058