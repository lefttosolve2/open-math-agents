import Mathlib

/-!
# Monodromy along strata of a pushforward

Source: https://mathoverflow.net/questions/149912

Let `X` be a complex variety acted upon by a connected linear algebraic group `G` with finitely
many orbits `X = ⨆ i, X_i`, and let `f_i : X_i ↪ X` be the orbit inclusions (assumed affine).
The question asks whether, without imposing further conditions (such as on isotropy groups),
the cohomology sheaves `H^k(f_j^* R f_{i*} ℂ)` on the complex analytic site must always be
trivial (constant) local systems on `X_j`.

Since `f_j^*` is exact and `f_{i*}` is left-exact on sheaves of `ℂ`-vector spaces, the degree-0
cohomology sheaf `H^0(f_j^* R f_{i*} ℂ)` is canonically `f_j^* (f_{i*} ℂ)`. Restricting the
statement to smooth irreducible affine complex varieties, connected linear algebraic groups
with algebraic actions, affine orbit inclusions, and degree `k = 0` strengthens any refutation
`¬ main`.
-/

namespace OMA.S_mo_149912

open CategoryTheory TopologicalSpace

/-- The complex analytic zero locus in `ℂ^n` of an ideal of polynomials. -/
def affineLocus {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ p ∈ I, MvPolynomial.eval x p = 0}

/-- A smooth irreducible affine complex algebraic variety cut out by `r` equations with
full-rank Jacobian at every point. -/
def IsSmoothIrreducibleAffine {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) (r : ℕ) : Prop :=
  I.IsPrime ∧
  ∃ gens : Fin r → MvPolynomial (Fin n) ℂ,
    I = Ideal.span (Set.range gens) ∧
    ∀ x ∈ affineLocus I,
      LinearIndependent ℂ
        (fun i : Fin r => fun j : Fin n => MvPolynomial.eval x (MvPolynomial.pderiv j (gens i)))

/-- Coordinate evaluation of a matrix in `GL_m(ℂ)` together with its inverse determinant. -/
noncomputable def glCoords {m : ℕ} (g : Matrix.GeneralLinearGroup (Fin m) ℂ) :
    (Fin m × Fin m) ⊕ Unit → ℂ :=
  Sum.elim (fun ij => g.1 ij.1 ij.2) (fun _ => g.1.det⁻¹)

/-- A subgroup of `GL_m(ℂ)` is a connected linear algebraic group when it is cut out by
polynomial equations in the matrix entries and inverse determinant, and is connected in
the complex analytic topology. -/
def IsConnectedLinearAlgGroup {m : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)) : Prop :=
  (∃ S : Set (MvPolynomial ((Fin m × Fin m) ⊕ Unit) ℂ),
    ∀ g : Matrix.GeneralLinearGroup (Fin m) ℂ,
      g ∈ G ↔ ∀ p ∈ S, MvPolynomial.eval (glCoords g) p = 0) ∧
  IsConnected
    ((fun g : Matrix.GeneralLinearGroup (Fin m) ℂ => (g : Matrix (Fin m) (Fin m) ℂ)) ''
      (G : Set (Matrix.GeneralLinearGroup (Fin m) ℂ)))

/-- An algebraic (polynomial) group action of a linear algebraic group `G ≤ GL_m(ℂ)` on
the affine variety `affineLocus I ⊆ ℂ^n`. -/
def IsAlgebraicAction {m n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ))
    (I : Ideal (MvPolynomial (Fin n) ℂ))
    (act : G → affineLocus I → affineLocus I) : Prop :=
  (∀ x, act 1 x = x) ∧
  (∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x)) ∧
  ∃ coordPoly : Fin n → MvPolynomial (((Fin m × Fin m) ⊕ Unit) ⊕ Fin n) ℂ,
    ∀ (g : G) (x : affineLocus I) (k : Fin n),
      (act g x).val k = MvPolynomial.eval (Sum.elim (glCoords g.val) x.val) (coordPoly k)

/-- The orbit of a point `x₀` under the action `act`. -/
def orbitOf {m n : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)}
    {I : Ideal (MvPolynomial (Fin n) ℂ)}
    (act : G → affineLocus I → affineLocus I)
    (x₀ : affineLocus I) : Set (affineLocus I) :=
  {x | ∃ g : G, act g x₀ = x}

/-- `rep : Fin k → affineLocus I` indexes the distinct orbits of `act`, giving a finite
orbit decomposition `X = ⨆ i, orbitOf act (rep i)`. -/
def IsFiniteOrbitDecomposition {m n k : ℕ}
    {G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)}
    {I : Ideal (MvPolynomial (Fin n) ℂ)}
    (act : G → affineLocus I → affineLocus I)
    (rep : Fin k → affineLocus I) : Prop :=
  (∀ x : affineLocus I, ∃ i : Fin k, x ∈ orbitOf act (rep i)) ∧
  (∀ i j : Fin k, i ≠ j → rep j ∉ orbitOf act (rep i))

/-- A subset `O ⊆ affineLocus I` is an affine subvariety (hence its inclusion `O ↪ X` is
an affine morphism) when it is regularly isomorphic to a closed affine algebraic set
`affineLocus J ⊆ ℂ^M`. -/
def IsAffineSubvariety {n : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)}
    (O : Set (affineLocus I)) : Prop :=
  ∃ (M : ℕ) (J : Ideal (MvPolynomial (Fin M) ℂ))
    (φ : O → affineLocus J) (ψ : affineLocus J → O),
    Function.LeftInverse ψ φ ∧
    Function.RightInverse ψ φ ∧
    (∃ P : Fin n → MvPolynomial (Fin M) ℂ,
      ∀ (y : affineLocus J) (k : Fin n),
        (ψ y).val.val k = MvPolynomial.eval y.val (P k)) ∧
    (∃ (s : ℕ) (num : Fin s → Fin M → MvPolynomial (Fin n) ℂ)
      (den : Fin s → MvPolynomial (Fin n) ℂ),
      (∀ x : O, ∃ l : Fin s, MvPolynomial.eval x.val.val (den l) ≠ 0) ∧
      (∀ (l : Fin s) (x : O), MvPolynomial.eval x.val.val (den l) ≠ 0 →
        ∀ j : Fin M,
          (φ x).val j * MvPolynomial.eval x.val.val (den l) =
            MvPolynomial.eval x.val.val (num l j)))

/-- The constant sheaf of `ℂ`-vector spaces associated to `V` on a topological space `Y`. -/
noncomputable def constComplexSheaf (Y : TopCat.{0}) (V : ModuleCat.{0} ℂ) :
    TopCat.Sheaf (ModuleCat.{0} ℂ) Y :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℂ)).obj V

/-- The continuous inclusion of a subset `O` into `X` as a morphism in `TopCat.{0}`. -/
def subtypeInclusion {X : Type} [TopologicalSpace X] (O : Set X) :
    TopCat.of O ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Question of MO 149912 (restricted to smooth irreducible affine complex varieties,
connected linear algebraic groups, affine orbit inclusions, and degree `k = 0`): must
`f_j^* (f_{i*} ℂ)` always be a trivial (constant) sheaf of `ℂ`-vector spaces on `X_j`? -/
theorem main :
    ∀ (m n r k : ℕ)
      (I : Ideal (MvPolynomial (Fin n) ℂ))
      (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ))
      (act : G → affineLocus I → affineLocus I)
      (rep : Fin k → affineLocus I),
      IsSmoothIrreducibleAffine I r →
      IsConnectedLinearAlgGroup G →
      IsAlgebraicAction G I act →
      IsFiniteOrbitDecomposition act rep →
      (∀ i : Fin k, IsAffineSubvariety (orbitOf act (rep i))) →
      ∀ i j : Fin k,
        ∃ V : ModuleCat.{0} ℂ,
          Nonempty
            ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ)
                (subtypeInclusion (orbitOf act (rep j)))).obj
              ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ)
                  (subtypeInclusion (orbitOf act (rep i)))).obj
                (constComplexSheaf (TopCat.of (orbitOf act (rep i))) (ModuleCat.of ℂ ℂ))) ≅
              constComplexSheaf (TopCat.of (orbitOf act (rep j))) V) := by
  sorry

end OMA.S_mo_149912
