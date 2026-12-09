import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# MathOverflow 62460: Possible Mumford-Tate groups

Source: https://mathoverflow.net/questions/62460

Asked by Eric Larson: consider an abelian variety `A` over a number field and
the representation of its Mumford-Tate group `MT(A)` on `H^1(A)`, restricted to
the commutator (derived) subgroup `[MT(A), MT(A)]`. Is it possible that every
element of this commutator subgroup preserves some nonzero element of `H^1(A)`,
without the representation containing a copy of the trivial representation
(analogously to the standard representation of `SO_3(ℝ)` on `ℝ^3`)?

For an abelian variety `A` of dimension `g` defined as a smooth projective group
variety over a number field `K` (embedded into `ℂ`), its complex points carry a
holomorphic group uniformization `ℂ^g / Λ ≅ A(ℂ)` with period lattice `Λ ≅ ℤ^{2g}`
and a Riemann polarization `E : Λ × Λ → ℤ`. Identifying rational first
cohomology `H^1(A(ℂ), ℚ) = Hom_ℤ(Λ, ℚ)` with `ℚ^{2g}` in the dual basis, the
Deligne torus `𝕊(ℝ) = ℂˣ` acts on `H^1(A(ℂ), ℝ)` with weight `1` via the
contragredient `z ↦ (α ↦ α ∘ z⁻¹)`. The Mumford-Tate group `MT(A) ⊆ GL(H^1(A))`
is the smallest algebraic `ℚ`-subgroup whose `ℝ`-points contain the image of
`𝕊(ℝ)`, and its commutator subgroup `[MT(A), MT(A)] ⊆ MT(A)` is the algebraic
derived `ℚ`-subgroup (the Zariski closure over `ℚ` of `[MT(A)(ℂ), MT(A)(ℂ)]`).
-/

namespace OMA.S_mo_62460

/-- Nonzero homogeneous coordinate vectors in `ℂ^{N+1}`. -/
abbrev NonzeroVec (N : ℕ) : Type := {z : Fin (N + 1) → ℂ // z ≠ 0}

/-- Projective equivalence on nonzero vectors in `ℂ^{N+1}`. -/
def projSetoid (N : ℕ) : Setoid (NonzeroVec N) where
  r u v := ∃ c : ℂ, c ≠ 0 ∧ v.1 = c • u.1
  iseqv :=
    { refl := fun u => ⟨1, one_ne_zero, (one_smul ℂ u.1).symm⟩
      symm := fun ⟨c, hc, h⟩ =>
        ⟨c⁻¹, inv_ne_zero hc, ((inv_smul_eq_iff₀ hc).mpr h).symm⟩
      trans := fun {u _ _} ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
        ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁,
          Eq.trans h₂ (Eq.trans (congrArg (c₂ • ·) h₁) (mul_smul c₂ c₁ u.1).symm)⟩ }

/-- Points of complex projective space `ℙ^N(ℂ)`. -/
def ProjSpace (N : ℕ) : Type := Quotient (projSetoid N)

/-- Evaluation of a polynomial over `K` at a complex tuple via `emb : K →+* ℂ`. -/
noncomputable def evalEmb {σ K : Type} [CommSemiring K] (emb : K →+* ℂ)
    (z : σ → ℂ) (P : MvPolynomial σ K) : ℂ :=
  MvPolynomial.eval₂ emb z P

/-- The complex projective zero locus of a set of homogeneous polynomials over `K`. -/
def projZeroLocus {K : Type} [CommSemiring K] (emb : K →+* ℂ) (N : ℕ)
    (eqs : Set (MvPolynomial (Fin (N + 1)) K)) : Set (ProjSpace N) :=
  {p | ∀ z : NonzeroVec N, Quotient.mk (projSetoid N) z = p →
    ∀ P ∈ eqs, evalEmb emb z.1 P = 0}

/-- A polynomial on `(N + 1) ⊕ (N + 1)` variables is bihomogeneous of bidegree
`(d₁, d₂)` over `K` (expressed via scaling under `emb : K →+* ℂ`). -/
def IsBihomogeneous {K : Type} [CommSemiring K] (emb : K →+* ℂ) (N d₁ d₂ : ℕ)
    (P : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) K) : Prop :=
  ∀ (c₁ c₂ : ℂ) (x y : Fin (N + 1) → ℂ),
    evalEmb emb (Sum.elim (c₁ • x) (c₂ • y)) P =
      c₁ ^ d₁ * c₂ ^ d₂ * evalEmb emb (Sum.elim x y) P

/-- An abelian variety `A` over a number field `K` (with a complex embedding
`emb : K →+* ℂ`): a projective group variety `A ⊆ ℙ^N_K` defined by homogeneous
equations over `K`, with `K`-rational identity, locally regular group operations
`add` and `neg` defined over `K`, complex analytic uniformization `ℂ^g / Λ ≅ A(ℂ)`
by a full period lattice `Λ = ℤ^{2g} ⊂ ℂ^g`, and a Riemann polarization on `Λ`. -/
structure AbelianVarietyOverNumberField where
  K : Type
  instField : Field K
  instNumberField : NumberField K
  emb : K →+* ℂ
  g : ℕ
  N : ℕ
  equations : Set (MvPolynomial (Fin (N + 1)) K)
  equations_homog : ∀ P ∈ equations, ∃ d : ℕ, P.IsHomogeneous d
  origin : Fin (N + 1) → K
  origin_ne_zero : emb ∘ origin ≠ 0
  origin_mem : ∀ P ∈ equations, MvPolynomial.eval origin P = 0
  add : projZeroLocus emb N equations → projZeroLocus emb N equations →
    projZeroLocus emb N equations
  neg : projZeroLocus emb N equations → projZeroLocus emb N equations
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a,
    ∀ h0 : Quotient.mk (projSetoid N) ⟨emb ∘ origin, origin_ne_zero⟩ ∈
      projZeroLocus emb N equations,
    add ⟨_, h0⟩ a = a
  add_zero : ∀ a,
    ∀ h0 : Quotient.mk (projSetoid N) ⟨emb ∘ origin, origin_ne_zero⟩ ∈
      projZeroLocus emb N equations,
    add a ⟨_, h0⟩ = a
  neg_add : ∀ a,
    ∀ h0 : Quotient.mk (projSetoid N) ⟨emb ∘ origin, origin_ne_zero⟩ ∈
      projZeroLocus emb N equations,
    add (neg a) a = ⟨_, h0⟩
  neg_regular : ∀ p : projZeroLocus emb N equations,
    ∃ (d dH : ℕ) (H : MvPolynomial (Fin (N + 1)) K)
      (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
      H.IsHomogeneous dH ∧ (∀ i, (F i).IsHomogeneous d) ∧
      (∀ z : NonzeroVec N, Quotient.mk (projSetoid N) z = p.1 →
        evalEmb emb z.1 H ≠ 0) ∧
      (∀ (q : projZeroLocus emb N equations) (z : NonzeroVec N),
        Quotient.mk (projSetoid N) z = q.1 → evalEmb emb z.1 H ≠ 0 →
        ∃ hF : (fun i => evalEmb emb z.1 (F i)) ≠ 0,
          (neg q).1 = Quotient.mk (projSetoid N) ⟨_, hF⟩)
  add_regular : ∀ p₁ p₂ : projZeroLocus emb N equations,
    ∃ (d₁ d₂ e₁ e₂ : ℕ)
      (H : MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) K)
      (F : Fin (N + 1) → MvPolynomial (Fin (N + 1) ⊕ Fin (N + 1)) K),
      IsBihomogeneous emb N e₁ e₂ H ∧
      (∀ i, IsBihomogeneous emb N d₁ d₂ (F i)) ∧
      (∀ z₁ z₂ : NonzeroVec N,
        Quotient.mk (projSetoid N) z₁ = p₁.1 →
        Quotient.mk (projSetoid N) z₂ = p₂.1 →
        evalEmb emb (Sum.elim z₁.1 z₂.1) H ≠ 0) ∧
      (∀ (q₁ q₂ : projZeroLocus emb N equations) (z₁ z₂ : NonzeroVec N),
        Quotient.mk (projSetoid N) z₁ = q₁.1 →
        Quotient.mk (projSetoid N) z₂ = q₂.1 →
        evalEmb emb (Sum.elim z₁.1 z₂.1) H ≠ 0 →
        ∃ hF : (fun i => evalEmb emb (Sum.elim z₁.1 z₂.1) (F i)) ≠ 0,
          (add q₁ q₂).1 = Quotient.mk (projSetoid N) ⟨_, hF⟩)
  periods : Fin (2 * g) → (Fin g → ℂ)
  periods_basis :
    Function.Bijective (fun r : Fin (2 * g) → ℝ => ∑ k, (r k : ℂ) • periods k)
  unif : (Fin g → ℂ) → projZeroLocus emb N equations
  unif_surjective : Function.Surjective unif
  unif_zero : (unif 0).1 = Quotient.mk (projSetoid N) ⟨emb ∘ origin, origin_ne_zero⟩
  unif_add : ∀ u v, unif (u + v) = add (unif u) (unif v)
  unif_eq_iff : ∀ u v, unif u = unif v ↔
    ∃ n : Fin (2 * g) → ℤ, u - v = ∑ k, (n k : ℂ) • periods k
  unif_holomorphic : ∀ u : Fin g → ℂ,
    ∃ (i₀ : Fin (N + 1)) (f : (Fin g → ℂ) → (Fin (N + 1) → ℂ)),
      f u i₀ = 1 ∧ DifferentiableAt ℂ f u ∧
      Function.Injective (fderiv ℂ f u) ∧
      ∀ᶠ v in nhds u, ∃ hf : f v ≠ 0,
        (unif v).1 = Quotient.mk (projSetoid N) ⟨f v, hf⟩
  riemannForm : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ
  riemannForm_skew : riemannForm.transpose = -riemannForm
  riemannForm_hodge : ∀ a b a' b' : Fin (2 * g) → ℝ,
    (∑ k, (a' k : ℂ) • periods k = Complex.I • ∑ k, (a k : ℂ) • periods k) →
    (∑ k, (b' k : ℂ) • periods k = Complex.I • ∑ k, (b k : ℂ) • periods k) →
    dotProduct a' ((riemannForm.map (Int.cast : ℤ → ℝ)).mulVec b') =
      dotProduct a ((riemannForm.map (Int.cast : ℤ → ℝ)).mulVec b)
  riemannForm_pos : ∀ a a' : Fin (2 * g) → ℝ, a ≠ 0 →
    (∑ k, (a' k : ℂ) • periods k = Complex.I • ∑ k, (a k : ℂ) • periods k) →
    0 < dotProduct a' ((riemannForm.map (Int.cast : ℤ → ℝ)).mulVec a)

/-- The rational first cohomology `H^1(A(ℂ), ℚ) = Hom_ℤ(Λ, ℚ) ≅ ℚ^{2g}` in the
basis dual to the period lattice `Λ`. -/
abbrev H1Rat (A : AbelianVarietyOverNumberField) : Type := Fin (2 * A.g) → ℚ

/-- Matrix of multiplication by `i` on `H_1(A(ℂ), ℝ) = Λ ⊗ ℝ ≅ ℂ^g` in the
period basis. -/
noncomputable def complexStruct (A : AbelianVarietyOverNumberField) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ :=
  fun k l => Function.surjInv A.periods_basis.2 (Complex.I • A.periods l) k

/-- Weight-`1` action of the Deligne torus `𝕊(ℝ) = ℂˣ` on `H^1(A(ℂ), ℝ)` in the
dual period basis: `h(z)` is the contragredient of multiplication by `z` on `ℂ^g`. -/
noncomputable def deligneTorusMat (A : AbelianVarietyOverNumberField) (z : ℂ) :
    Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ :=
  (z⁻¹).re • (1 : Matrix (Fin (2 * A.g)) (Fin (2 * A.g)) ℝ) +
    (z⁻¹).im • (complexStruct A).transpose

/-- Coordinate variables of the algebraic group `GL_n`: the `n²` matrix entries
`some (i, j)` together with the inverse determinant `none`. -/
abbrev GLVar (n : ℕ) : Type := Option (Fin n × Fin n)

/-- Evaluation of a polynomial in `ℚ[X_{ij}, det⁻¹]` at a matrix `M` and its
inverse determinant `dInv` over a commutative `ℚ`-algebra `R`. -/
noncomputable def evalGLCoord {n : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
    (M : Matrix (Fin n) (Fin n) R) (dInv : R)
    (P : MvPolynomial (GLVar n) ℚ) : R :=
  MvPolynomial.eval₂ (algebraMap ℚ R)
    (fun v => Option.casesOn v dInv (fun ij => M ij.1 ij.2)) P

/-- Evaluation of a polynomial in `ℚ[X_{ij}, det⁻¹]` at an element of `GL_n(R)`. -/
noncomputable def evalGL {n : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]
    (g : Matrix.GeneralLinearGroup (Fin n) R)
    (P : MvPolynomial (GLVar n) ℚ) : R :=
  evalGLCoord g.1 g.inv.det P

/-- Zero locus in `GL_n(R)` of a set `S` of regular functions in `ℚ[X_{ij}, det⁻¹]`. -/
def glZeroLocus {n : ℕ} (R : Type) [CommRing R] [Algebra ℚ R]
    (S : Set (MvPolynomial (GLVar n) ℚ)) :
    Set (Matrix.GeneralLinearGroup (Fin n) R) :=
  {g | ∀ P ∈ S, evalGL g P = 0}

/-- A set `S ⊆ ℚ[X_{ij}, det⁻¹]` cuts out an algebraic `ℚ`-subgroup of `GL_n` when
its zero locus in `GL_n(R)` is a subgroup for every commutative `ℚ`-algebra `R`. -/
def IsRatAlgSubgroup (n : ℕ) (S : Set (MvPolynomial (GLVar n) ℚ)) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra ℚ R],
    (1 : Matrix.GeneralLinearGroup (Fin n) R) ∈ glZeroLocus R S ∧
    (∀ g₁ ∈ glZeroLocus R S, ∀ g₂ ∈ glZeroLocus R S,
      g₁ * g₂ ∈ glZeroLocus R S) ∧
    (∀ g ∈ glZeroLocus R S, g⁻¹ ∈ glZeroLocus R S)

/-- `S` cuts out an algebraic `ℚ`-subgroup of `GL(H^1(A, ℚ))` whose `ℝ`-points
contain the Deligne torus image `h(ℂˣ)`. -/
def ContainsDeligneTorus (A : AbelianVarietyOverNumberField)
    (S : Set (MvPolynomial (GLVar (2 * A.g)) ℚ)) : Prop :=
  IsRatAlgSubgroup (2 * A.g) S ∧
  ∀ (z : ℂ) (g : Matrix.GeneralLinearGroup (Fin (2 * A.g)) ℝ),
    z ≠ 0 → g.1 = deligneTorusMat A z → g ∈ glZeroLocus ℝ S

/-- The `R`-points `MT(A)(R) ⊆ GL(H^1(A) ⊗ R)` of the Mumford-Tate group of `A`:
the smallest algebraic `ℚ`-subgroup of `GL(H^1(A, ℚ))` whose `ℝ`-points contain
the Deligne torus image `h(ℂˣ)`. -/
def mumfordTatePts (A : AbelianVarietyOverNumberField)
    (R : Type) [CommRing R] [Algebra ℚ R] :
    Set (Matrix.GeneralLinearGroup (Fin (2 * A.g)) R) :=
  {g | ∀ S : Set (MvPolynomial (GLVar (2 * A.g)) ℚ),
    ContainsDeligneTorus A S → g ∈ glZeroLocus R S}

/-- `S` cuts out an algebraic `ℚ`-subgroup of `GL(H^1(A, ℚ))` whose `ℂ`-points
contain every commutator `[a, b]` with `a, b ∈ MT(A)(ℂ)`. -/
def ContainsMTCommutators (A : AbelianVarietyOverNumberField)
    (S : Set (MvPolynomial (GLVar (2 * A.g)) ℚ)) : Prop :=
  IsRatAlgSubgroup (2 * A.g) S ∧
  ∀ a ∈ mumfordTatePts A ℂ, ∀ b ∈ mumfordTatePts A ℂ,
    a * b * a⁻¹ * b⁻¹ ∈ glZeroLocus ℂ S

/-- The `R`-points `[MT(A), MT(A)](R) ⊆ GL(H^1(A) ⊗ R)` of the algebraic
commutator (derived) subgroup of the Mumford-Tate group `MT(A)`. -/
def mumfordTateDerivedPts (A : AbelianVarietyOverNumberField)
    (R : Type) [CommRing R] [Algebra ℚ R] :
    Set (Matrix.GeneralLinearGroup (Fin (2 * A.g)) R) :=
  {g | ∀ S : Set (MvPolynomial (GLVar (2 * A.g)) ℚ),
    ContainsMTCommutators A S → g ∈ glZeroLocus R S}

/-- Is it possible for an abelian variety `A` over a number field that every
element of the commutator subgroup of `MT(A)` fixes some nonzero element of
`H^1(A)`, without `H^1(A)` containing a copy of the trivial representation? -/
theorem main :
    ∃ A : AbelianVarietyOverNumberField,
      (∀ g ∈ mumfordTateDerivedPts A ℚ,
        ∃ v : H1Rat A, v ≠ 0 ∧ g.1.mulVec v = v) ∧
      ¬ (∃ v : H1Rat A, v ≠ 0 ∧
        ∀ g ∈ mumfordTateDerivedPts A ℚ, g.1.mulVec v = v) := by
  sorry

end OMA.S_mo_62460
