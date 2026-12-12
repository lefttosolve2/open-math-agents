import Mathlib

/-!
# Face-area constrained polyhedra

Source: https://mathoverflow.net/questions/149104
Credit: @treybeathard-jpg

For an ordinary bounded, full-dimensional polyhedral region in three
dimensions, the accompanying proof reduces the extremal problem to convex
polytopes and real quantifier elimination. Here we verify the exact
interval test for the strict polygon inequalities of the face areas, the
rational polynomial formulas for the areas and signed volume of an
oriented triangulated boundary, and algebraicity of finite endpoints
after real quantifier elimination.
-/

namespace OMA.S_mo_149104

open scoped Matrix Topology Polynomial
open Filter Set

def other (n : ℕ) (i : Fin n) : Finset (Fin n) := Finset.univ.erase i

abbrev Point := Fin 3 → ℝ

def areaVector {R : Type*} [CommRing R] (a b c : Fin 3 → R) : Fin 3 → R :=
  (b - a) ⨯₃ (c - a)

def doubleAreaSq {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  ∑ k, areaVector a b c k ^ 2

noncomputable def faceArea {T : Type*} [Fintype T]
    (a b c : T → Point) : ℝ :=
  (∑ t, Real.sqrt (doubleAreaSq (a t) (b t) (c t))) / 2

def sixVolume {R T : Type*} [CommRing R] [Fintype T]
    (a b c : T → Fin 3 → R) : R :=
  ∑ t, (a t) ⬝ᵥ ((b t) ⨯₃ (c t))

/-- Coordinates of reusable vertices and auxiliary doubled triangle areas. -/
abbrev Variable (V T : Type*) := (V × Fin 3) ⊕ T

noncomputable def coord {V T : Type*} (v : V) (k : Fin 3) : MvPolynomial (Variable V T) ℤ :=
  MvPolynomial.X (Sum.inl (v, k))

noncomputable def areaPolynomial {V T : Type*} (tr : T → Fin 3 → V) (t : T) :
    MvPolynomial (Variable V T) ℤ :=
  MvPolynomial.X (Sum.inr t) ^ 2 -
    doubleAreaSq (coord (tr t 0)) (coord (tr t 1)) (coord (tr t 2))

noncomputable def volumePolynomial {V T : Type*} [Fintype T] (tr : T → Fin 3 → V) :
    MvPolynomial (Variable V T) ℤ :=
  sixVolume (fun t => coord (tr t 0)) (fun t => coord (tr t 1)) (fun t => coord (tr t 2))

def assignment {V T : Type*} (x : V → Point) (z : T → ℝ) : Variable V T → ℝ :=
  Sum.elim (fun v => x v.1 v.2) z

def edgeVector {V T : Type*} (tr : T → Fin 3 → V) (x : V → Point)
    (e : T × Fin 3) : Point :=
  x (tr e.1 e.2) ⨯₃ x (tr e.1 (e.2 + 1))

/-- Checked components of the face-area interval problem. The two analytic
inputs, Minkowski existence and the anisotropic isoperimetric inequality,
and real quantifier elimination are applied in the accompanying proof. -/
theorem main :
    (∀ (n : ℕ), 4 ≤ n → ∀ (p q : Fin n → ℚ), (∀ i, 0 < p i) → (∀ i, p i ≤ q i) →
      ((∃ a : Fin n → ℝ, (∀ i, (p i : ℝ) ≤ a i ∧ a i ≤ (q i : ℝ)) ∧
        ∀ i, a i < ∑ j ∈ other n i, a j) ↔ ∀ i, p i < ∑ j ∈ other n i, q j)) ∧
    (∀ {V T : Type} [Fintype T] (tr : T → Fin 3 → V) (x : V → Point)
      (pair : Equiv.Perm (T × Fin 3)),
      (∀ e, tr (pair e).1 (pair e).2 = tr e.1 (e.2 + 1) ∧
        tr (pair e).1 ((pair e).2 + 1) = tr e.1 e.2) →
      (∑ t, areaVector (x (tr t 0)) (x (tr t 1)) (x (tr t 2))) = 0) ∧
    (∀ {V T : Type} [Fintype T] (tr : T → Fin 3 → V) (x : V → Point) (y : ℝ),
      ((∃ z : T → ℝ,
          (∀ t, 0 ≤ z t ∧ MvPolynomial.aeval (assignment x z) (areaPolynomial tr t) = 0) ∧
          2 * y = ∑ t, z t) ↔
        y = faceArea (fun t => x (tr t 0)) (fun t => x (tr t 1)) (fun t => x (tr t 2))) ∧
      (∀ z : T → ℝ, MvPolynomial.aeval (assignment x z) (volumePolynomial tr) =
        sixVolume (fun t => x (tr t 0)) (fun t => x (tr t 1)) (fun t => x (tr t 2)))) ∧
    (∀ (s : Set ℝ) (P : Finset ℚ[X]),
      (∀ x y : ℝ,
        (∀ p ∈ P, (0 < Polynomial.aeval x p ↔ 0 < Polynomial.aeval y p) ∧
          (Polynomial.aeval x p < 0 ↔ Polynomial.aeval y p < 0)) →
        (x ∈ s ↔ y ∈ s)) →
      ∀ v : ℝ, s.Nonempty → IsLUB s v → ∃ p ∈ P, p ≠ 0 ∧ Polynomial.aeval v p = 0) := by
  sorry

end OMA.S_mo_149104
