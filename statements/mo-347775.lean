import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Sheaf cohomology of the complement of a Schubert variety

Source: https://mathoverflow.net/questions/347775

Let `k` be a field (assumed algebraically closed of characteristic `0`) and `d, n ∈ ℕ` with
`1 ≤ d ≤ n`, and denote the Grassmannian of `d`-dimensional linear subspaces of `k^n` as a
projective scheme over `k` via the Plucker embedding `Gr(d, n) = Proj (k[p_I] / I_{d,n})`. Let
`W_{(d, n)}` be the set of permutations `w ∈ S_n` satisfying `w(0) < ... < w(d - 1)` and
`w(d) < ... < w(n - 1)`, and for `w ∈ W_{(d, n)}` let `X(w) ⊆ Gr(d, n)` be the corresponding
Schubert variety (cut out in `Gr(d, n)` by the vanishing of all Plucker coordinates `p_I` with
`¬ (I ≤ w)` in the Bruhat order), of codimension `∑_{r < d} (n - d + r - w(r))`.

The question asks whether `H^i(Gr(d, n) \ X(w), 𝒪) = 0` for all `d ≥ 1`, `w ∈ W_{(d, n)}`, and
`i ≥ codim(X(w))`.
-/

open scoped BigOperators

namespace OMA.S_mo_347775

universe u

/-- `d`-element subsets of `Fin n` indexing the Plucker coordinates of `Gr(d, n)`. -/
abbrev PluckerIdx (d n : ℕ) : Type :=
  {s : Finset (Fin n) // s.card = d}

/-- Evaluation of each Plucker variable on the corresponding `d × d` minor of a generic
`d × n` matrix over `k`. -/
noncomputable def pluckerEval (k : Type u) [CommRing k] (d n : ℕ) :
    MvPolynomial (PluckerIdx d n) k →ₐ[k] MvPolynomial (Fin d × Fin n) k :=
  MvPolynomial.aeval fun I =>
    Matrix.det (Matrix.of fun (r c : Fin d) =>
      MvPolynomial.X (r, I.1.orderEmbOfFin I.2 c))

/-- The homogeneous Plucker ideal cutting out `Gr(d, n)` inside projective space. -/
noncomputable def pluckerIdeal (k : Type u) [CommRing k] (d n : ℕ) :
    Ideal (MvPolynomial (PluckerIdx d n) k) :=
  RingHom.ker (pluckerEval k d n).toRingHom

/-- The homogeneous coordinate ring of the Grassmannian `Gr(d, n)` over `k`. -/
abbrev PluckerRing (k : Type u) [CommRing k] (d n : ℕ) : Type u :=
  MvPolynomial (PluckerIdx d n) k ⧸ pluckerIdeal k d n

/-- The standard `ℕ`-grading on `PluckerRing k d n` induced from total degree on `k[p_I]`. -/
noncomputable def pluckerGrading (k : Type u) [CommRing k] (d n : ℕ) (m : ℕ) :
    Submodule k (PluckerRing k d n) :=
  Submodule.map (Ideal.Quotient.mkₐ k (pluckerIdeal k d n)).toLinearMap
    (MvPolynomial.homogeneousSubmodule (PluckerIdx d n) k m)

/-- The Grassmannian `Gr(d, n)` over `k` as a projective scheme. -/
noncomputable def grassmannian (k : Type u) [CommRing k] (d n : ℕ)
    [GradedAlgebra (pluckerGrading k d n)] : AlgebraicGeometry.Scheme.{u} :=
  AlgebraicGeometry.Proj (pluckerGrading k d n)

/-- The set `W_{(d, n)}` of minimal coset representatives in `S_n`, strictly increasing on
`{0, ..., d - 1}` and on `{d, ..., n - 1}`. -/
def weylCoset (d n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {w | (∀ a b : Fin n, a < b → b.1 < d → w a < w b) ∧
    (∀ a b : Fin n, d ≤ a.1 → a < b → w a < w b)}

/-- Entrywise Bruhat order comparison `I ≤ w` between a Plucker index `I` of cardinality `d`
and the first `d` values of a permutation `w ∈ S_n`. -/
def pluckerLePerm {d n : ℕ} (I : PluckerIdx d n) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ (r : Fin d) (hr : r.1 < n), I.1.orderEmbOfFin I.2 r ≤ w ⟨r.1, hr⟩

/-- The `I`-th homogeneous Plucker coordinate in `PluckerRing k d n`. -/
noncomputable def pluckerCoord (k : Type u) [CommRing k] {d n : ℕ} (I : PluckerIdx d n) :
    PluckerRing k d n :=
  Ideal.Quotient.mk (pluckerIdeal k d n) (MvPolynomial.X I)

/-- The Zariski-open complement `Gr(d, n) \ X(w)` of the Schubert variety `X(w) ⊆ Gr(d, n)`. -/
noncomputable def schubertComplement (k : Type u) [CommRing k] (d : ℕ) {n : ℕ}
    [GradedAlgebra (pluckerGrading k d n)] (w : Equiv.Perm (Fin n)) :
    (grassmannian k d n).Opens :=
  ⨆ (I : PluckerIdx d n) (_ : ¬ pluckerLePerm I w),
    AlgebraicGeometry.Proj.basicOpen (pluckerGrading k d n) (pluckerCoord k I)

/-- The open subscheme `Gr(d, n) \ X(w)` with its induced scheme structure. -/
noncomputable def schubertComplementScheme (k : Type u) [CommRing k] (d : ℕ) {n : ℕ}
    [GradedAlgebra (pluckerGrading k d n)] (w : Equiv.Perm (Fin n)) :
    AlgebraicGeometry.Scheme.{u} :=
  (schubertComplement k d w).toScheme

/-- The structure sheaf `𝒪_X` of a scheme `X`, viewed as a sheaf of abelian groups on `X`. -/
noncomputable def structureSheafAb (X : AlgebraicGeometry.Scheme.{u}) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (CategoryTheory.sheafCompose (Opens.grothendieckTopology X)
    ((CategoryTheory.forget₂ CommRingCat.{u} RingCat.{u}).comp
      (CategoryTheory.forget₂ RingCat.{u} AddCommGrpCat.{u}))).obj X.sheaf

/-- The codimension `d (n - d) - dim X(w) = ∑_{r < d} (n - d + r - w(r))` of `X(w)` in
`Gr(d, n)` for `w ∈ W_{(d, n)}` and `d ≤ n`. -/
def schubertCodim {d n : ℕ} (hdn : d ≤ n) (w : Equiv.Perm (Fin n)) : ℕ :=
  ∑ r : Fin d, (n - d + r.1 - (w ⟨r.1, Nat.lt_of_lt_of_le r.2 hdn⟩).1)

/-- For every algebraically closed field `k` of characteristic `0`, integers `1 ≤ d ≤ n`, coset
representative `w ∈ W_{(d, n)}`, and cohomological degree `i ≥ codim(X(w))`, the structure-sheaf
cohomology `H^i(Gr(d, n) \ X(w), 𝒪)` vanishes. -/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (d n : ℕ) (_ : 1 ≤ d) (hdn : d ≤ n)
      [GradedAlgebra (pluckerGrading k d n)]
      (w : Equiv.Perm (Fin n)), w ∈ weylCoset d n →
      ∀ i : ℕ, schubertCodim hdn w ≤ i →
        Subsingleton
          (CategoryTheory.Sheaf.H.{u} (structureSheafAb (schubertComplementScheme k d w)) i) := by
  sorry

end OMA.S_mo_347775
