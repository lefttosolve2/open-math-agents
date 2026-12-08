import Mathlib

/-!
# Stabbing disks in space, or: Galactic alignment

Source: https://mathoverflow.net/questions/287933
Credit: @bufoproover

Take n unit-radius disks in Euclidean three-space, with centers chosen uniformly
by volume in the closed ball of radius R > 1 about the origin. Choose each disk
orientation by normalized surface area on the unit sphere of normals, independently
of its center and of the other disks. Opposite normals describe the same disk.

A line spears a hoop if it meets the filled disk bounded by that hoop, not only
if it meets the boundary circle. Contact at the rim counts, and a line lying in
the disk's plane counts if it meets the disk. The disks are indexed by Fin n, and
each index counts at most once. The lines are all affine lines, represented by a
point and a nonzero direction.

Q1. With R fixed, how does the expected maximum number of disks pierced by a
single line grow as n tends to infinity? The post initially expected sublinear
growth, but its update notes a linear lower bound. The stated rate is Θ(n).

Q2. Can one find a line attaining the maximum, without Plücker coordinates or
intersecting regions on the Grassmannian, even if the method is inefficient?
Here the computational convention is exact real arithmetic with a polynomial
feasibility routine that returns a real witness when feasible. The method tries
subsets in decreasing cardinality, testing in ordinary coordinates for a line
with a unit direction and one point in each selected disk. The first feasible
system must return a maximizing line. The input coordinates may be arbitrary
reals, and any maximizing line is an acceptable output.
-/

namespace OMA.S_mo_287933

open MeasureTheory
open scoped BigOperators

abbrev E3 := EuclideanSpace ℝ (Fin 3)

abbrev UnitNormal := ↥(Metric.sphere (0 : E3) 1)

abbrev DiskData := E3 × UnitNormal

def Pierces (d : DiskData) (a v : E3) : Prop :=
  ∃ t : ℝ,
    let p := a + t • v
    p ∈ Metric.closedBall d.1 1 ∧
      @Inner.inner ℝ E3 _ (p - d.1) (d.2 : E3) = 0

noncomputable def piercingCount {n : ℕ} (d : Fin n → DiskData) (a v : E3) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => Pierces (d i) a v)).card

noncomputable def maxPiercings {n : ℕ} (d : Fin n → DiskData) : ℕ :=
  sSup {k : ℕ | ∃ a v : E3, v ≠ 0 ∧ piercingCount d a v = k}

noncomputable def configurationLaw (R : ℝ) (n : ℕ) :
    Measure (Fin n → DiskData) :=
  let centers := ProbabilityTheory.cond (volume : Measure E3) (Metric.closedBall 0 R)
  let normals : Measure UnitNormal :=
    ProbabilityTheory.cond (volume : Measure E3).toSphere Set.univ
  Measure.pi (fun _ : Fin n => centers.prod normals)

noncomputable def expectedMax (R : ℝ) (n : ℕ) : ℝ :=
  ∫ d, (maxPiercings d : ℝ) ∂(configurationLaw R n)

abbrev LineVar (n : ℕ) := Fin 3 ⊕ (Fin 3 ⊕ Fin n)

abbrev LinePoly (n : ℕ) := MvPolynomial (LineVar n) ℝ

abbrev FeasibilitySolver (n : ℕ) :=
  List (LinePoly n) → List (LinePoly n) → Option (LineVar n → ℝ)

def Satisfies {n : ℕ} (eqs les : List (LinePoly n)) (x : LineVar n → ℝ) : Prop :=
  (∀ p ∈ eqs, MvPolynomial.eval x p = 0) ∧
  (∀ p ∈ les, MvPolynomial.eval x p ≤ 0)

def SolverCorrect {n : ℕ} (solve : FeasibilitySolver n) : Prop :=
  ∀ eqs les,
    match solve eqs les with
    | none => ¬ ∃ x, Satisfies eqs les x
    | some x => Satisfies eqs les x

noncomputable def piercingSystem {n : ℕ} (d : Fin n → DiskData) (s : List (Fin n)) :
    List (LinePoly n) × List (LinePoly n) :=
  let a (j : Fin 3) : LinePoly n := MvPolynomial.X (Sum.inl j)
  let v (j : Fin 3) : LinePoly n := MvPolynomial.X (Sum.inr (Sum.inl j))
  let t (i : Fin n) : LinePoly n := MvPolynomial.X (Sum.inr (Sum.inr i))
  let offset (i : Fin n) (j : Fin 3) : LinePoly n :=
    a j + t i * v j - MvPolynomial.C ((d i).1.ofLp j)
  let unitDirection : LinePoly n := (∑ j : Fin 3, (v j) ^ 2) - 1
  let plane (i : Fin n) : LinePoly n :=
    ∑ j : Fin 3, MvPolynomial.C (((d i).2 : E3).ofLp j) * offset i j
  let radius (i : Fin n) : LinePoly n :=
    (∑ j : Fin 3, (offset i j) ^ 2) - 1
  (unitDirection :: s.map plane, s.map radius)

noncomputable def searchLine {n : ℕ} (solve : FeasibilitySolver n)
    (d : Fin n → DiskData) : Option (E3 × E3) :=
  let subsets := (List.finRange n).sublists.mergeSort (fun s t => decide (t.length ≤ s.length))
  subsets.findSome? fun s =>
    let system := piercingSystem d s
    (solve system.1 system.2).map fun x =>
      (WithLp.toLp 2 (fun j : Fin 3 => x (Sum.inl j)),
       WithLp.toLp 2 (fun j : Fin 3 => x (Sum.inr (Sum.inl j))))

theorem main :
    ∀ R : ℝ, 1 < R →
      Asymptotics.IsTheta Filter.atTop (expectedMax R) (fun n : ℕ => (n : ℝ)) ∧
      (∀ (n : ℕ) (d : Fin n → DiskData),
        (∀ i, (d i).1 ∈ Metric.closedBall (0 : E3) R) →
        ∀ solve : FeasibilitySolver n, SolverCorrect solve →
          ∃ a v : E3, searchLine solve d = some (a, v) ∧
            v ≠ 0 ∧ piercingCount d a v = maxPiercings d) := by
  sorry

end OMA.S_mo_287933
