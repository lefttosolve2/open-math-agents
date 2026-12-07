import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Lifting maps on the spectral sequence of a double complex to the derived category

Source: https://mathoverflow.net/questions/479597

Let `(C^{•,•}, d_→, d_↑)` be a cohomological double complex in an abelian category `𝒜`, and let
`({}_↑ E_r^{•,•}, d_r)` (with `d_r : E_r^{p, q} ⟶ E_r^{p + r, q - r + 1}` for `r ≥ 0`) be its
column-filtration spectral sequence constructed from the total complex `Tot(C)` with decreasing
column filtration `F^p Tot(C)^n = im(∐_{k : ℕ} C^{p + k, n - (p + k)} ⟶ Tot(C)^n)`.

For a fixed page `r ≥ 0` and base bidegree `(p₀, q₀) ∈ ℤ × ℤ`, the `r`-th page organizes into
cochain complexes `K^•` with terms `K^m ≅ E_r^{p₀ + r m, q₀ + (1 - r) m}` and differentials `d_r`,
whose cohomology in degree `m` identifies canonically with `E_{r + 1}^{p₀ + r m, q₀ + (1 - r) m}`.
Between the adjacent `r`-th page complexes `K^•` (through `(p₀, q₀)`) and `L^•` (through
`(p₀ + 1, q₀ - 1)`), shifted by `1` so that `(L^•⟦1⟧)^m ≅ E_r^{p_m + r + 1, q_m - r}`, the next-page
differentials `d_{r + 1} : E_{r + 1}^{p_m, q_m} ⟶ E_{r + 1}^{p_m + r + 1, q_m - r}` give morphisms
`H^m(K^•) ⟶ H^m(L^•⟦1⟧)` for all `m ∈ ℤ`.

The question asks whether these `(r + 1)`-th page differentials are induced by a morphism
`K^• ⟶ L^•⟦1⟧` in the derived category `D(𝒜)`. The theorem `main` states the affirmative answer
for every abelian category `𝒜`, every double complex `C` admitting a total complex and column-tail
coproducts, every page `r : ℕ`, and every adjacent pair of `r`-th page complexes.
-/

namespace OMA.S_mo_479597

universe w v u

open CategoryTheory CategoryTheory.Limits

section Definitions

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
variable (C : HomologicalComplex₂ 𝒜 (ComplexShape.up ℤ) (ComplexShape.up ℤ))
variable [C.HasTotal (ComplexShape.up ℤ)]

/-- Canonical map from the `p`-th column tail `∐_{k : ℕ} C^{p + k, n - (p + k)}` into `Tot(C)^n`. -/
noncomputable def colFiltMap (p n : ℤ)
    [HasCoproduct fun k : ℕ => (C.X (p + (k : ℤ))).X (n - (p + (k : ℤ)))] :
    (∐ fun k : ℕ => (C.X (p + (k : ℤ))).X (n - (p + (k : ℤ)))) ⟶
      (C.total (ComplexShape.up ℤ)).X n :=
  Sigma.desc fun k =>
    C.ιTotal (ComplexShape.up ℤ) (p + (k : ℤ)) (n - (p + (k : ℤ))) n
      (add_sub_cancel (p + (k : ℤ)) n)

variable [∀ p n : ℤ, HasCoproduct fun k : ℕ => (C.X (p + (k : ℤ))).X (n - (p + (k : ℤ)))]

/-- The decreasing column filtration `F^p Tot(C)^n` as a subobject of `Tot(C)^n`. -/
noncomputable def colFilt (p n : ℤ) : Subobject ((C.total (ComplexShape.up ℤ)).X n) :=
  imageSubobject (colFiltMap C p n)

/-- The `r`-cycles `Z_r^{p, n - p} = F^p Tot(C)^n ∩ d⁻¹(F^{p + r} Tot(C)^{n + 1})` in total degree
`n`. -/
noncomputable def specZN (r p n : ℤ) : Subobject ((C.total (ComplexShape.up ℤ)).X n) :=
  colFilt C p n ⊓
    (Subobject.pullback ((C.total (ComplexShape.up ℤ)).d n (n + 1))).obj
      (colFilt C (p + r) (n + 1))

/-- The `r`-boundaries `B_r^{p, n - p} = F^p Tot(C)^n ∩ d(F^{p - r + 1} Tot(C)^{n - 1})` in total
degree `n`. -/
noncomputable def specBN (r p n : ℤ) : Subobject ((C.total (ComplexShape.up ℤ)).X n) :=
  colFilt C p n ⊓
    imageSubobject
      ((colFilt C (p - r + 1) (n - 1)).arrow ≫ (C.total (ComplexShape.up ℤ)).d (n - 1) n)

/-- The `r`-cycles `Z_r^{p, q}` in bidegree `(p, q)`. -/
noncomputable abbrev specZ (r p q : ℤ) : Subobject ((C.total (ComplexShape.up ℤ)).X (p + q)) :=
  specZN C r p (p + q)

/-- The `r`-boundaries `B_r^{p, q}` in bidegree `(p, q)`. -/
noncomputable abbrev specB (r p q : ℤ) : Subobject ((C.total (ComplexShape.up ℤ)).X (p + q)) :=
  specBN C r p (p + q)

/-- The denominator subobject `Z_{r - 1}^{p + 1, q - 1} + B_r^{p, q}` in total degree `p + q`. -/
noncomputable def specD (r p q : ℤ) : Subobject ((C.total (ComplexShape.up ℤ)).X (p + q)) :=
  specZN C (r - 1) (p + 1) (p + q) ⊔ specBN C r p (p + q)

/-- The `r`-th page object `E_r^{p, q} = Z_r^{p, q} / (Z_r^{p, q} ∩ D_r^{p, q})`. -/
noncomputable def specE (r p q : ℤ) : 𝒜 :=
  cokernel (Subobject.ofLE (specZ C r p q ⊓ specD C r p q) (specZ C r p q) inf_le_left)

/-- The canonical projection `Z_r^{p, q} ⟶ E_r^{p, q}`. -/
noncomputable def specEπ (r p q : ℤ) : (specZ C r p q : 𝒜) ⟶ specE C r p q :=
  cokernel.π (Subobject.ofLE (specZ C r p q ⊓ specD C r p q) (specZ C r p q) inf_le_left)

/-- Predicate asserting that `δ : E_r^{p, q} ⟶ E_r^{p', q'}` (for `p' = p + r, q' = q - r + 1`) is
the differential `d_r` induced by the total differential `d : Tot(C)^{p + q} ⟶ Tot(C)^{p' + q'}`. -/
def IsSpecDiff (r p q p' q' : ℤ) (δ : specE C r p q ⟶ specE C r p' q') : Prop :=
  ∀ (W : 𝒜) (z : W ⟶ (specZ C r p q : 𝒜)) (z' : W ⟶ (specZ C r p' q' : 𝒜)),
    z ≫ (specZ C r p q).arrow ≫ (C.total (ComplexShape.up ℤ)).d (p + q) (p' + q') =
      z' ≫ (specZ C r p' q').arrow →
    z ≫ specEπ C r p q ≫ δ = z' ≫ specEπ C r p' q'

/-- Horizontal coordinate `p₀ + r m` along the `r`-th page complex through `(p₀, q₀)`. -/
def pAt (r p₀ m : ℤ) : ℤ := p₀ + r * m

/-- Vertical coordinate `q₀ + (1 - r) m` along the `r`-th page complex through `(p₀, q₀)`. -/
def qAt (r q₀ m : ℤ) : ℤ := q₀ + (1 - r) * m

/-- Predicate asserting that a cochain complex `K` in `𝒜`, equipped with levelwise isomorphisms
`e m : E_r^{p_m, q_m} ≅ K^m`, is the `r`-th page complex through `(p₀, q₀)` with differential
`d_r`. -/
def IsPageComplex (r p₀ q₀ : ℤ) (K : CochainComplex 𝒜 ℤ)
    (e : ∀ m : ℤ, specE C r (pAt r p₀ m) (qAt r q₀ m) ≅ K.X m) : Prop :=
  ∀ m : ℤ,
    IsSpecDiff C r (pAt r p₀ m) (qAt r q₀ m) (pAt r p₀ (m + 1)) (qAt r q₀ (m + 1))
      ((e m).hom ≫ K.d m (m + 1) ≫ (e (m + 1)).inv)

/-- Predicate asserting that `α : E_{r + 1}^{p_m, q_m} ≅ H^m(K)` is the canonical isomorphism
identifying the `(r + 1)`-th page term with the `m`-th cohomology of `(K, e)`. -/
def IsNextPageIso (r p₀ q₀ m : ℤ) (K : CochainComplex 𝒜 ℤ)
    (e : ∀ k : ℤ, specE C r (pAt r p₀ k) (qAt r q₀ k) ≅ K.X k)
    (α : specE C (r + 1) (pAt r p₀ m) (qAt r q₀ m) ≅ K.homology m) : Prop :=
  ∀ (W : 𝒜)
    (z₁ : W ⟶ (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m) : 𝒜))
    (z₀ : W ⟶ (specZ C r (pAt r p₀ m) (qAt r q₀ m) : 𝒜))
    (c : W ⟶ K.cycles m),
    z₁ ≫ (specZ C (r + 1) (pAt r p₀ m) (qAt r q₀ m)).arrow =
      z₀ ≫ (specZ C r (pAt r p₀ m) (qAt r q₀ m)).arrow →
    c ≫ K.iCycles m = z₀ ≫ specEπ C r (pAt r p₀ m) (qAt r q₀ m) ≫ (e m).hom →
    z₁ ≫ specEπ C (r + 1) (pAt r p₀ m) (qAt r q₀ m) ≫ α.hom = c ≫ K.homologyπ m

/-- The canonical shift isomorphism `H^m(L⟦1⟧) ≅ H^{m + 1}(L)` for a cochain complex `L`. -/
noncomputable def shiftOneHomologyIso (L : CochainComplex 𝒜 ℤ) (m : ℤ) :
    (L⟦(1 : ℤ)⟧).homology m ≅ L.homology (m + 1) :=
  ((HomologicalComplex.homologyFunctor 𝒜 (ComplexShape.up ℤ) 0).shiftIso
    (1 : ℤ) m (m + 1) (add_comm 1 m)).app L

end Definitions

/-- Every `(r + 1)`-th page differential between two adjacent `r`-th page complexes `K^•` and `L^•`
of the column-filtration spectral sequence of a double complex `C` in an abelian category `𝒜` is
induced on cohomology by a morphism `K^• ⟶ L^•⟦1⟧` in the derived category `D(𝒜)`. -/
theorem main :
    ∀ {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]
      (C : HomologicalComplex₂ 𝒜 (ComplexShape.up ℤ) (ComplexShape.up ℤ))
      [C.HasTotal (ComplexShape.up ℤ)]
      [∀ p n : ℤ, HasCoproduct fun k : ℕ => (C.X (p + (k : ℤ))).X (n - (p + (k : ℤ)))]
      (r : ℕ) (p₀ q₀ : ℤ),
      (∃ (K : CochainComplex 𝒜 ℤ)
          (eK : ∀ m : ℤ, specE C (r : ℤ) (pAt (r : ℤ) p₀ m) (qAt (r : ℤ) q₀ m) ≅ K.X m),
          IsPageComplex C (r : ℤ) p₀ q₀ K eK ∧
          ∀ m : ℤ,
            ∃ α : specE C ((r : ℤ) + 1) (pAt (r : ℤ) p₀ m) (qAt (r : ℤ) q₀ m) ≅ K.homology m,
              IsNextPageIso C (r : ℤ) p₀ q₀ m K eK α) ∧
      (∀ m : ℤ,
        ∃! δ :
          specE C ((r : ℤ) + 1) (pAt (r : ℤ) p₀ m) (qAt (r : ℤ) q₀ m) ⟶
            specE C ((r : ℤ) + 1)
              (pAt (r : ℤ) (p₀ + 1) (m + 1)) (qAt (r : ℤ) (q₀ - 1) (m + 1)),
          IsSpecDiff C ((r : ℤ) + 1)
            (pAt (r : ℤ) p₀ m) (qAt (r : ℤ) q₀ m)
            (pAt (r : ℤ) (p₀ + 1) (m + 1)) (qAt (r : ℤ) (q₀ - 1) (m + 1)) δ) ∧
      (∀ (K L : CochainComplex 𝒜 ℤ)
          (eK : ∀ m : ℤ, specE C (r : ℤ) (pAt (r : ℤ) p₀ m) (qAt (r : ℤ) q₀ m) ≅ K.X m)
          (eL : ∀ m : ℤ,
            specE C (r : ℤ) (pAt (r : ℤ) (p₀ + 1) m) (qAt (r : ℤ) (q₀ - 1) m) ≅ L.X m)
          (αK : ∀ m : ℤ,
            specE C ((r : ℤ) + 1) (pAt (r : ℤ) p₀ m) (qAt (r : ℤ) q₀ m) ≅ K.homology m)
          (αL : ∀ m : ℤ,
            specE C ((r : ℤ) + 1) (pAt (r : ℤ) (p₀ + 1) m) (qAt (r : ℤ) (q₀ - 1) m) ≅
              L.homology m)
          (δ : ∀ m : ℤ,
            specE C ((r : ℤ) + 1) (pAt (r : ℤ) p₀ m) (qAt (r : ℤ) q₀ m) ⟶
              specE C ((r : ℤ) + 1)
                (pAt (r : ℤ) (p₀ + 1) (m + 1)) (qAt (r : ℤ) (q₀ - 1) (m + 1))),
          IsPageComplex C (r : ℤ) p₀ q₀ K eK →
          IsPageComplex C (r : ℤ) (p₀ + 1) (q₀ - 1) L eL →
          (∀ m : ℤ, IsNextPageIso C (r : ℤ) p₀ q₀ m K eK (αK m)) →
          (∀ m : ℤ, IsNextPageIso C (r : ℤ) (p₀ + 1) (q₀ - 1) m L eL (αL m)) →
          (∀ m : ℤ,
            IsSpecDiff C ((r : ℤ) + 1)
              (pAt (r : ℤ) p₀ m) (qAt (r : ℤ) q₀ m)
              (pAt (r : ℤ) (p₀ + 1) (m + 1)) (qAt (r : ℤ) (q₀ - 1) (m + 1)) (δ m)) →
          ∃ φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj (L⟦(1 : ℤ)⟧),
            ∀ m : ℤ,
              (DerivedCategory.homologyFunctorFactors 𝒜 m).inv.app K ≫
                (DerivedCategory.homologyFunctor 𝒜 m).map φ ≫
                (DerivedCategory.homologyFunctorFactors 𝒜 m).hom.app (L⟦(1 : ℤ)⟧) =
              (αK m).inv ≫ δ m ≫ (αL (m + 1)).hom ≫ (shiftOneHomologyIso L m).inv) := by
  sorry

end OMA.S_mo_479597
