import Mathlib

/-!
# Flag-transitive compounds of regular polytopes

Source: https://mathoverflow.net/questions/381940 (Daniel Sebald)
Credit: @asternberg

Use distinct congruent full-dimensional classical regular components,
keeping flags in different components distinct at incidences. Centre
the finite compound, fix a reference flag, and identify isometric
copies of that flag with the corresponding orthogonal transformations.
Right cosets gW of the component symmetry group W give the components.

The first assertion applies in every dimension including the polygon case.
For the higher-dimensional count, G is the group of flags identified in
the first assertion and W the stabilizer of the reference component.
Its normal closure R in G is an irreducible reflection group of full rank.
We state the external Coxeter classification data explicitly in rows:
order of R and the diagram bound for its index in G. The signed coordinate
groups act on d axes with kernel of exponent two, and H₃ has exponent 30.
No list of subgroup inclusions is assumed. A simplex has a symmetric group,
in particular it contains a 4-cycle in dimension at least three.
-/

namespace OMA.S_mo_381940

open Subgroup Equiv

variable {G : Type} [Group G]

def regularFlags (C : Set G) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ a : G, a*x = y ∧ ∀ z : G, z ∈ C ↔ a*z ∈ C

def axes (R : Subgroup G) (d : ℕ) : Prop :=
  ∃ π : R →* Perm (Fin d), ∀ g, π g = 1 → g^2 = 1

def rows (R : Subgroup G) (d : ℕ) : Prop :=
  (Nat.card R = (d+1).factorial ∧ R.index ≤ 2) ∨
  (Nat.card R = 2^d * d.factorial ∧ R.index = 1 ∧ axes R d) ∨
  (4 ≤ d ∧ Nat.card R = 2^(d-1) * d.factorial ∧ R.index ≤ 6 ∧ axes R d) ∨
  (d = 3 ∧ Nat.card R = 120 ∧ R.index = 1 ∧ ∀ x : R, x^30 = 1) ∨
  (d = 4 ∧ Nat.card R = 1152 ∧ R.index ≤ 2) ∨
  (d = 4 ∧ Nat.card R = 14400 ∧ R.index = 1) ∨
  (d = 6 ∧ Nat.card R = 51840 ∧ R.index ≤ 2) ∨
  (d = 7 ∧ Nat.card R = 2903040 ∧ R.index = 1) ∨
  (d = 8 ∧ Nat.card R = 696729600 ∧ R.index = 1)

def simplex (W : Subgroup G) (d : ℕ) : Prop :=
  Nat.card W = (d+1).factorial ∧ (∃ x : W, x^30 ≠ 1) ∧
    Nonempty (Perm (Fin (d+1)) ≃* W)

theorem main :
    (∀ (H : Type) [Group H] (W : Subgroup H) (C : Set H),
      1 ∈ C → (∀ x ∈ C, ∀ w ∈ W, x*w ∈ C) →
      (regularFlags C ↔ ∃ K : Subgroup H, W ≤ K ∧ C = (K : Set H))) ∧
    ∀ (G : Type) [Group G] [Finite G] (W : Subgroup G) (d : ℕ),
      3 ≤ d → 1 < W.index → rows (normalClosure (W : Set G)) d →
      (simplex W d → W.index = 2 ∨ (d = 4 ∧ W.index = 120) ∨
          (d = 7 ∧ W.index = 72) ∨ (d = 8 ∧ W.index = 1920)) ∧
      (Nat.card W = 2^d * d.factorial → d = 4 ∧ (W.index = 3 ∨ W.index = 6)) ∧
      (d = 4 → Nat.card W = 1152 → W.index = 2) ∧
      (d = 3 → Nat.card W ≠ 120) ∧ (d = 4 → Nat.card W ≠ 14400) := by
  sorry

end OMA.S_mo_381940
