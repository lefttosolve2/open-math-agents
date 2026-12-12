import Mathlib

/-!
# The order of approximation changes under a projective reembedding

For the rational map `[X:Y:Z] ↦ [Z²:XZ:XY]` on the complex projective
plane, the chart `Z ≠ 0` gives the polynomial tuple `[1:x:xy]`. Approaching
`[1:0:1]` means that the Laurent coordinate `x` has zero constant term
and no negative terms, while `xy` has constant term one and no negative
terms. The first output coordinate is one throughout, so these are also
the normalized projective limit conditions.

Use the degree-`d+1` Veronese map on the same projective plane and use the
affine chart where `Z^(d+1) ≠ 0`. Coordinates are indexed by ordered
monomials to allow repetitions. The theorem records injectivity and the
polynomial description of the image on every standard diagonal chart and
the global homogeneous equations for the image,
and computes the least Laurent pole bound in these coordinates. It
equals `d+1`, giving different orders already in degrees one and two.

Source: https://mathoverflow.net/questions/249243/the-order-of-approximation-of-a-rational-map
-/

open scoped LinearAlgebra.Projectivization

namespace OMA.S_mo_249243

/-- Ordered monomials of degree `d + 1` in three homogeneous coordinates. -/
abbrev Word (d : ℕ) := Fin (d+1) → Fin 3

def monomials {K : Type*} [CommMonoid K] (d : ℕ) (v : Fin 3 → K) (w : Word d) : K :=
  ∏ i, v (w i)

def pureWord (d : ℕ) (j : Fin 3) : Word d := fun _ => j

def probeWord (d : ℕ) (j i : Fin 3) : Word d := Fin.cons i fun _ => j

/-- The degree-`d+1` Veronese map, with one coordinate for every ordered monomial. -/
noncomputable def veronese {K : Type*} [Field K] (d : ℕ) :
    ℙ K (Fin 3 → K) → ℙ K (Word d → K) :=
  Projectivization.lift (fun v => Projectivization.mk K (monomials d v.val) (by
    intro hz
    apply v.property
    funext j
    have h := congrFun hz (pureWord d j)
    simpa [monomials, pureWord, pow_eq_zero_iff] using h)) (by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ t h
    change u = t • v at h
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    refine ⟨t^(d+1), ?_⟩
    funext w
    simp [h, monomials, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib])

/-- Homogeneous equations cutting out the Veronese image with the ordered coordinates. -/
def ImageEquations (d : ℕ) (a : Word d → ℂ) : Prop :=
  (∀ w, a w ^ (d+1) = ∏ i, a (pureWord d (w i))) ∧
  (∀ j w, a w * (a (pureWord d j))^d = ∏ i, a (probeWord d j (w i)))

/-- The homogeneous coordinates of the rational map on the original projective plane. -/
def rationalCoordinates {K : Type*} [CommMonoid K] (v : Fin 3 → K) : Fin 3 → K :=
  ![v 2 ^ 2, v 0 * v 2, v 0 * v 1]

/-- A point of the common affine chart, in the representative with last coordinate one. -/
def chartPoint {K : Type*} [One K] (x y : K) : Fin 3 → K := ![x,y,1]

/-- The image in the affine part of the target where the first coordinate is one. -/
def chartMap (z : ℂ × ℂ) : ℂ × ℂ := (z.1, z.1*z.2)

/-- Specialization of the normalized projective image to `[1:0:1]`. -/
def Approaches (x y : LaurentSeries ℂ) : Prop :=
  (∀ i : ℤ, i ≤ 0 → x.coeff i = 0) ∧
  (∀ i : ℤ, i < 0 → (x*y).coeff i = 0) ∧ (x*y).coeff 0 = 1

/-- Feasible pole bounds in the common chart expressed via the Veronese coordinates. -/
def feasible (d : ℕ) : Set ℕ := {r | ∃ x y : LaurentSeries ℂ, Approaches x y ∧
  ∀ w : Word d, -(r : ℤ) ≤ (monomials d (chartPoint x y) w).order}

/-- The chosen map approaches an omitted point, and the least approximation order
of that same point grows with the degree of the projective reembedding. -/
theorem main :
    (∀ d : ℕ, Function.Injective (veronese (K := ℂ) d)) ∧
    (∀ (d : ℕ) (j : Fin 3) (a : Word d → ℂ), a (pureWord d j) = 1 →
      ((∃ v : Fin 3 → ℂ, v j = 1 ∧ monomials d v = a) ↔
        ∀ w, a w = ∏ i, a (probeWord d j (w i)))) ∧
    (∀ (d : ℕ) (a : Word d → ℂ) (ha : a ≠ 0),
      Projectivization.mk ℂ a ha ∈ Set.range (veronese d) ↔ ImageEquations d a) ∧
    (∀ (c : ℂ) (v : Fin 3 → ℂ), rationalCoordinates (c • v) = c^2 • rationalCoordinates v) ∧
    (∀ x y : LaurentSeries ℂ, rationalCoordinates (chartPoint x y) = ![1,x,x*y]) ∧
    ((0,1) ∈ closure (Set.range chartMap) ∧ (0,1) ∉ Set.range chartMap) ∧
    (∀ d : ℕ, IsLeast (feasible d) (d+1)) := by
  sorry

end OMA.S_mo_249243
