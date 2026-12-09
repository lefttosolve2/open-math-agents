import Mathlib

/-!
# Coxeter polynomials of Nakayama algebras

Source: https://mathoverflow.net/questions/279568
Credit: @SirMacke

Question: are two Nakayama algebras with a linear quiver derived equivalent if and only if
they have the same Coxeter polynomial?

Conventions.
* Linear quiver: `0 → 1 → ⋯ → n-1` (Mathlib's `Fin n`). Its path algebra over a field `k` is
  the algebra of upper triangular `n × n` matrices, the path `i → j` (`i ≤ j`) being the matrix
  unit `single i j 1`.
* A Nakayama algebra with this quiver is `kQ / I` for an admissible ideal `I`. Such an `I` is
  spanned by the paths it contains, and it is described by the Kupisch series `c`: the path
  `i → j` is nonzero in `kQ / I` iff `j < i + c i`. The conditions on `c` say that `c i ≥ 1`,
  that paths fit in the quiver (`i + c i ≤ n`), that `I` contains no arrow (`c i ≥ 2` when `i`
  is not the sink; this is admissibility, as the quiver of `kQ / I` must be the linear quiver),
  and that the nonzero paths are closed under taking subpaths (`i + c i` is monotone).
  Every admissible ideal of the linear quiver arises this way.
* Derived equivalent: there is a triangulated equivalence between the derived categories of
  (left) modules. For finite-dimensional algebras this is equivalent to a triangle
  equivalence of the bounded derived categories of finitely generated modules (Rickard,
  "Morita theory for derived categories", 1989), and to the same for right modules.
* Coxeter polynomial: the characteristic polynomial of the Coxeter matrix `Φ = -(Cᵀ)⁻¹ C`,
  where `C` is the Cartan matrix, `C i j = dim_k (e_i A e_j)`, which is `1` if the path
  `i → j` is nonzero and `0` otherwise. Since `det C = 1`, this equals `det (t Cᵀ + C)`,
  which is invariant under transposing `C`, so the other usual conventions give the same
  polynomial.
-/

open CategoryTheory

universe u

namespace OMA.S_mo_279568

/-- Kupisch series of a Nakayama algebra with linear quiver on `n` vertices. -/
structure KupischSeries (n : ℕ) where
  c : Fin n → ℕ
  pos : ∀ i, 1 ≤ c i
  fits : ∀ i : Fin n, i.val + c i ≤ n
  admissible : ∀ i : Fin n, i.val + 1 < n → 2 ≤ c i
  mono : ∀ i j : Fin n, i ≤ j → i.val + c i ≤ j.val + c j

/-- The path `i → j` (`i ≤ j`) is nonzero in the Nakayama algebra. -/
def KupischSeries.Nonzero {n : ℕ} (κ : KupischSeries n) (i j : Fin n) : Prop :=
  i ≤ j ∧ j.val < i.val + κ.c i

/-- The path algebra of the linear quiver on `n` vertices: upper triangular matrices. -/
abbrev PathAlgebra (k : Type u) [Field k] (n : ℕ) : Subalgebra k (Matrix (Fin n) (Fin n) k) :=
  Matrix.blockTriangularSubalgebra k k (id : Fin n → Fin n)

/-- The ideal of the path algebra spanned by the paths that vanish in the Nakayama algebra. -/
def pathIdeal (k : Type u) [Field k] {n : ℕ} (κ : KupischSeries n) :
    TwoSidedIdeal (PathAlgebra k n) :=
  TwoSidedIdeal.span {M | ∃ i j : Fin n, i ≤ j ∧ ¬ κ.Nonzero i j ∧
    (M : Matrix (Fin n) (Fin n) k) = Matrix.single i j 1}

/-- The Nakayama algebra `kQ / I` with linear quiver and Kupisch series `κ`. -/
abbrev Nakayama (k : Type u) [Field k] {n : ℕ} (κ : KupischSeries n) : Type u :=
  (pathIdeal k κ).ringCon.Quotient

/-- The Cartan matrix `C i j = dim_k (e_i A e_j)`. -/
noncomputable def cartan {n : ℕ} (κ : KupischSeries n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => by classical exact if κ.Nonzero i j then 1 else 0

/-- The Coxeter polynomial: the characteristic polynomial of `-(Cᵀ)⁻¹ C`. -/
noncomputable def coxeterPolynomial {n : ℕ} (κ : KupischSeries n) : Polynomial ℚ :=
  (-(Matrix.transpose (cartan κ))⁻¹ * cartan κ).charpoly

/-- Two algebras are derived equivalent: their derived categories of modules are
equivalent as triangulated categories. -/
def DerivedEquivalent (A B : Type u) [Ring A] [Ring B]
    [HasDerivedCategory (ModuleCat.{u} A)] [HasDerivedCategory (ModuleCat.{u} B)] : Prop :=
  ∃ (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    (_ : F.CommShift ℤ), F.IsTriangulated ∧ F.IsEquivalence

theorem main :
    ∀ (k : Type u) [Field k] (n m : ℕ) (κ : KupischSeries n) (μ : KupischSeries m),
      letI := HasDerivedCategory.standard (ModuleCat.{u} (Nakayama k κ))
      letI := HasDerivedCategory.standard (ModuleCat.{u} (Nakayama k μ))
      (DerivedEquivalent (Nakayama k κ) (Nakayama k μ) ↔
        coxeterPolynomial κ = coxeterPolynomial μ) := by
  sorry

end OMA.S_mo_279568
