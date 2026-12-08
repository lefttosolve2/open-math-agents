import Mathlib

/-!
# density of unipotent flows in algebraic groups

Source: https://mathoverflow.net/questions/392306

Let `𝒢` be a reductive algebraic group over `ℚ` with a model `G` over `ℤ` such that `G(ℝ)` is
compact modulo centre, and let `T` be a maximal torus of `𝒢`. The question asks whether there
always exist a prime `p` and a non-trivial homomorphism of `p`-adic groups `φ_p : ℚ_p → G(ℚ_p)`
whose image is normalized by `T(ℚ_p)` such that `G(ℤ[1/p]) Im(φ_p)` is dense in `G(ℚ_p)`.

We formalize linear algebraic groups over `ℚ` and their flat affine group scheme models over `ℤ`
as closed group subschemes of `GL_n` (via their defining ideals in the coordinate ring
`k[X_{i,j}, D] / (det(X) D - 1)`), with connected reductivity defined by geometric integrality
and triviality of the geometric unipotent radical over `AlgebraicClosure ℚ`. Consistent with the
unipotent-flow setting of the source, we require `𝒢` to be non-abelian over `AlgebraicClosure ℚ`
so that trivial groups and tori (which contain no non-trivial unipotent elements) are excluded.
-/

namespace OMA.S_mo_392306

/-- Coordinate variables `(i, j)` for matrix entries and `()` for the inverse determinant in the
coordinate ring of `GL_n`. -/
abbrev GLVar (n : ℕ) : Type :=
  (Fin n × Fin n) ⊕ Unit

/-- The defining polynomial `det(X) * D - 1` of `GL_n` inside `𝔸^{n^2 + 1}`. -/
noncomputable def glDetRel (n : ℕ) (k : Type) [CommRing k] : MvPolynomial (GLVar n) k :=
  (Matrix.of fun i j : Fin n => MvPolynomial.X (Sum.inl (i, j))).det *
    MvPolynomial.X (Sum.inr ()) - 1

/-- Evaluation assignment on `GLVar n` associated to an element `g ∈ GL_n(R)`. -/
noncomputable def glEval {n : ℕ} {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) : GLVar n → R
  | Sum.inl (i, j) => g.val i j
  | Sum.inr () => (↑g.det⁻¹ : R)

/-- A closed affine group subscheme of `GL_{n, k}`, given by its defining ideal in the
coordinate ring of `GL_{n, k}` whose functor of points on commutative `k`-algebras is a
subgroup of `GL_n(R)`. -/
structure AffineGroupSubschemeGL (n : ℕ) (k : Type) [CommRing k] where
  ideal : Ideal (MvPolynomial (GLVar n) k)
  det_rel_mem : glDetRel n k ∈ ideal
  one_mem : ∀ (R : Type) [CommRing R] [Algebra k R],
    ∀ f ∈ ideal,
      MvPolynomial.aeval (glEval (1 : Matrix.GeneralLinearGroup (Fin n) R)) f = 0
  mul_mem : ∀ (R : Type) [CommRing R] [Algebra k R]
    (g h : Matrix.GeneralLinearGroup (Fin n) R),
    (∀ f ∈ ideal, MvPolynomial.aeval (glEval g) f = 0) →
    (∀ f ∈ ideal, MvPolynomial.aeval (glEval h) f = 0) →
    ∀ f ∈ ideal, MvPolynomial.aeval (glEval (g * h)) f = 0
  inv_mem : ∀ (R : Type) [CommRing R] [Algebra k R]
    (g : Matrix.GeneralLinearGroup (Fin n) R),
    (∀ f ∈ ideal, MvPolynomial.aeval (glEval g) f = 0) →
    ∀ f ∈ ideal, MvPolynomial.aeval (glEval g⁻¹) f = 0

/-- The subgroup `H(R) ≤ GL_n(R)` of `R`-valued points of `H`. -/
def AffineGroupSubschemeGL.points {n : ℕ} {k : Type} [CommRing k]
    (H : AffineGroupSubschemeGL n k) (R : Type) [CommRing R] [Algebra k R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) R) where
  carrier := {g | ∀ f ∈ H.ideal, MvPolynomial.aeval (glEval g) f = 0}
  one_mem' := H.one_mem R
  mul_mem' := fun hg hh => H.mul_mem R _ _ hg hh
  inv_mem' := fun hg => H.inv_mem R _ hg

/-- The defining ideal of the base change `H_K = H ×_{Spec k} Spec K`. -/
noncomputable def AffineGroupSubschemeGL.baseChangeIdeal {n : ℕ} {k : Type} [CommRing k]
    (H : AffineGroupSubschemeGL n k) (K : Type) [CommRing K] [Algebra k K] :
    Ideal (MvPolynomial (GLVar n) K) :=
  Ideal.map (MvPolynomial.map (algebraMap k K)) H.ideal

/-- A linear algebraic group `𝒢` over `ℚ` is (connected) reductive if its base change to
`AlgebraicClosure ℚ` is integral (smooth and connected) and has trivial unipotent radical, i.e.
every closed connected normal unipotent algebraic subgroup over `AlgebraicClosure ℚ` is
trivial. -/
def IsReductiveQ {n : ℕ} (𝒢 : AffineGroupSubschemeGL n ℚ) : Prop :=
  IsDomain (MvPolynomial (GLVar n) (AlgebraicClosure ℚ) ⧸
    𝒢.baseChangeIdeal (AlgebraicClosure ℚ)) ∧
  ∀ U : AffineGroupSubschemeGL n (AlgebraicClosure ℚ),
    IsDomain (MvPolynomial (GLVar n) (AlgebraicClosure ℚ) ⧸ U.ideal) →
    𝒢.baseChangeIdeal (AlgebraicClosure ℚ) ≤ U.ideal →
    (∀ g ∈ 𝒢.points (AlgebraicClosure ℚ), ∀ u ∈ U.points (AlgebraicClosure ℚ),
      g * u * g⁻¹ ∈ U.points (AlgebraicClosure ℚ)) →
    (∀ u ∈ U.points (AlgebraicClosure ℚ), IsNilpotent (u.val - 1)) →
    ∀ u ∈ U.points (AlgebraicClosure ℚ), u = 1

/-- `𝒢` is non-abelian over `AlgebraicClosure ℚ` (excluding the trivial group and tori). -/
def IsNonAbelianQ {n : ℕ} (𝒢 : AffineGroupSubschemeGL n ℚ) : Prop :=
  ∃ g h : 𝒢.points (AlgebraicClosure ℚ), g * h ≠ h * g

/-- `G` is a flat affine group scheme model of `𝒢` over `ℤ`: its coordinate ring is flat over `ℤ`
and its generic fiber over `ℚ` coincides with `𝒢`. -/
def IsZModel {n : ℕ} (G : AffineGroupSubschemeGL n ℤ)
    (𝒢 : AffineGroupSubschemeGL n ℚ) : Prop :=
  Module.Flat ℤ (MvPolynomial (GLVar n) ℤ ⧸ G.ideal) ∧
  𝒢.ideal = G.baseChangeIdeal ℚ

/-- A closed algebraic group `S` over `AlgebraicClosure ℚ` is a torus if its functor of points is
naturally isomorphic to `𝔾_m^r` for some `r : ℕ`. -/
def IsTorusAlgClosed {n : ℕ}
    (S : AffineGroupSubschemeGL n (AlgebraicClosure ℚ)) : Prop :=
  ∃ (r : ℕ)
    (e : ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure ℚ) R],
      (Fin r → Rˣ) ≃* S.points R),
    ∀ (R R' : Type) [CommRing R] [Algebra (AlgebraicClosure ℚ) R]
      [CommRing R'] [Algebra (AlgebraicClosure ℚ) R']
      (σ : R →ₐ[AlgebraicClosure ℚ] R') (u : Fin r → Rˣ),
      (e R' (fun i => Units.map σ.toRingHom.toMonoidHom (u i))).val =
        Matrix.GeneralLinearGroup.map σ.toRingHom (e R u).val

/-- A closed algebraic group `T` over `ℚ` is an algebraic torus if its base change to
`AlgebraicClosure ℚ` is isomorphic to `𝔾_m^r` for some `r : ℕ`. -/
def IsTorusQ {n : ℕ} (T : AffineGroupSubschemeGL n ℚ) : Prop :=
  ∃ (r : ℕ)
    (e : ∀ (R : Type) [CommRing R] [Algebra ℚ R] [Algebra (AlgebraicClosure ℚ) R]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) R], (Fin r → Rˣ) ≃* T.points R),
    ∀ (R R' : Type) [CommRing R] [Algebra ℚ R] [Algebra (AlgebraicClosure ℚ) R]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) R] [CommRing R'] [Algebra ℚ R']
      [Algebra (AlgebraicClosure ℚ) R'] [IsScalarTower ℚ (AlgebraicClosure ℚ) R']
      (σ : R →ₐ[AlgebraicClosure ℚ] R') (u : Fin r → Rˣ),
      (e R' (fun i => Units.map σ.toRingHom.toMonoidHom (u i))).val =
        Matrix.GeneralLinearGroup.map σ.toRingHom (e R u).val

/-- `T` is a maximal torus of `𝒢`: `T` is a closed `ℚ`-subgroup torus of `𝒢` whose base change to
`AlgebraicClosure ℚ` is not strictly contained in any closed torus of `𝒢_{AlgebraicClosure ℚ}`. -/
def IsMaximalTorusQ {n : ℕ} (T 𝒢 : AffineGroupSubschemeGL n ℚ) : Prop :=
  𝒢.ideal ≤ T.ideal ∧
  IsTorusQ T ∧
  ∀ S : AffineGroupSubschemeGL n (AlgebraicClosure ℚ),
    𝒢.baseChangeIdeal (AlgebraicClosure ℚ) ≤ S.ideal →
    IsTorusAlgClosed S →
    S.ideal ≤ T.baseChangeIdeal (AlgebraicClosure ℚ) →
    S.ideal = T.baseChangeIdeal (AlgebraicClosure ℚ)

/-- The canonical ring homomorphism `ℤ[1/p] →+* ℚ_p`. -/
noncomputable def zInvPToPadic (p : ℕ) [Fact p.Prime] :
    Localization.Away (p : ℤ) →+* ℚ_[p] :=
  IsLocalization.Away.lift (p : ℤ)
    (IsUnit.mk0 ((algebraMap ℤ ℚ_[p]) (p : ℤ))
      ((map_natCast (algebraMap ℤ ℚ_[p]) p).symm ▸
        (Nat.cast_ne_zero (R := ℚ_[p])).mpr (Fact.out : p.Prime).ne_zero))

/-- The image of `φ : ℚ_p → G(ℚ_p)` is normalized by `T(ℚ_p)`. -/
def IsNormalizedByTorus {n : ℕ} (G : AffineGroupSubschemeGL n ℤ)
    (T : AffineGroupSubschemeGL n ℚ) (p : ℕ) [Fact p.Prime]
    (φ : ℚ_[p] →+ Additive (G.points ℚ_[p])) : Prop :=
  ∀ t : Matrix.GeneralLinearGroup (Fin n) ℚ_[p], t ∈ T.points ℚ_[p] →
    ∀ x : ℚ_[p], ∃ y : ℚ_[p],
      t * (Additive.toMul (φ x)).val * t⁻¹ = (Additive.toMul (φ y)).val

/-- The product set `G(ℤ[1/p]) · Im(φ)` inside `G(ℚ_p)`. -/
def zInvPProductSet {n : ℕ} (G : AffineGroupSubschemeGL n ℤ)
    (p : ℕ) [Fact p.Prime] (φ : ℚ_[p] →+ Additive (G.points ℚ_[p])) :
    Set (G.points ℚ_[p]) :=
  {g | ∃ (γ : G.points (Localization.Away (p : ℤ))) (x : ℚ_[p]),
    g.val = Matrix.GeneralLinearGroup.map (zInvPToPadic p) γ.val *
      (Additive.toMul (φ x)).val}

theorem main :
    ∀ (n : ℕ) (𝒢 : AffineGroupSubschemeGL n ℚ) (G : AffineGroupSubschemeGL n ℤ)
      (T : AffineGroupSubschemeGL n ℚ),
      IsReductiveQ 𝒢 →
      IsNonAbelianQ 𝒢 →
      IsZModel G 𝒢 →
      CompactSpace (G.points ℝ ⧸ Subgroup.center (G.points ℝ)) →
      IsMaximalTorusQ T 𝒢 →
      ∃ (p : ℕ) (_ : Fact p.Prime) (φ : ℚ_[p] →+ Additive (G.points ℚ_[p])),
        Continuous (fun x : ℚ_[p] => Additive.toMul (φ x)) ∧
        (∃ x : ℚ_[p], Additive.toMul (φ x) ≠ 1) ∧
        IsNormalizedByTorus G T p φ ∧
        Dense (zInvPProductSet G p φ) := by
  sorry

end OMA.S_mo_392306
