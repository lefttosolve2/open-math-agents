import Mathlib

/-!
# Tilting objects and Koszul algebras

Source: https://mathoverflow.net/questions/140623

Asker text:
Let X be a smooth variety over a field, and T in D^b(Coh(X)) be a tilting object, i.e.
(1) Ext^i(T, T) = 0 for all i /= 0;
(2) Tilting algebra A := End(T) has finite global dimension;
(3) add-T generates D^b(Coh(X)), add-T is the category of direct summands of finite direct sums
of copies of T.
If X is also quasi-projective Calabi-Yau (CY), Ginzburg (arXiv:math/0612139) proved that A is
also CY. Bondal had considered for the full strongly exceptional collections, the tilting algebra
is Koszul algebra (See 'L. Hille: Consistent algebras and special tilting sequence' for proof!).
My question is: If X be a smooth quasi-projective CY variety, then A is Koszul algebra and
Artin-Schelter Gorenstein?

READING CHOICES:
- We formalize the claim in particular for smooth affine integral varieties X = Spec R of
  positive dimension over a field k (every smooth affine integral variety is quasi-projective,
  and Coh(Spec R) is equivalent to finitely generated R-modules). Any counterexample here
  directly refutes the universal claim over all smooth quasi-projective Calabi-Yau varieties.
- Calabi-Yau is formalized as trivial canonical bundle in positive dimension: there exists
  d > 0 such that the d-th exterior power alternating space Alt^d_R(Omega^1_{R/k}, R) is free
  of rank 1 over R.
- A tilting module T (finitely generated over R) satisfies:
  (1) Ext^i_R(T, T) is subsingleton for all i > 0;
  (2) Every finitely generated End_R(T)-module has projective dimension <= g for some uniform g : Nat
      (finite global dimension);
  (3) Every finitely generated R-module lies in the smallest thick exact subcategory GeneratedByAdd
      containing all direct summands of finite direct sums Fin n -> T (add-T generates D^b(Coh(X))).
- A Koszul algebra over k admits an N-grading GradedAlgebra A_n whose degree-0 component A_0 is a
  semisimple ring and which is generated over k by A_0 union A_1.
-/

namespace OMA.S_mo_140623

open CategoryTheory

/-- The smallest subcategory of finitely generated `R`-modules containing `add(T)`
(direct summands of finite direct sums of copies of `T`) and closed under `2`-out-of-`3`
for short exact sequences and isomorphisms in `ModuleCat.{0} R`. -/
inductive GeneratedByAdd (R : Type) [CommRing R] (T : Type) [AddCommGroup T] [Module R T] :
    ModuleCat.{0} R → Prop
  | of_summand (n : ℕ) (M Q : ModuleCat.{0} R)
      (_ : Nonempty ((M × Q) ≃ₗ[R] (Fin n → T))) : GeneratedByAdd R T M
  | of_iso {M N : ModuleCat.{0} R} (_ : Nonempty (M ≃ₗ[R] N)) :
      GeneratedByAdd R T M → GeneratedByAdd R T N
  | of_ext {S : ShortComplex (ModuleCat.{0} R)} (_ : S.ShortExact) :
      GeneratedByAdd R T S.X₁ → GeneratedByAdd R T S.X₃ → GeneratedByAdd R T S.X₂
  | of_ker {S : ShortComplex (ModuleCat.{0} R)} (_ : S.ShortExact) :
      GeneratedByAdd R T S.X₂ → GeneratedByAdd R T S.X₃ → GeneratedByAdd R T S.X₁
  | of_coker {S : ShortComplex (ModuleCat.{0} R)} (_ : S.ShortExact) :
      GeneratedByAdd R T S.X₁ → GeneratedByAdd R T S.X₂ → GeneratedByAdd R T S.X₃

/-- An affine variety `Spec R` over `k` has trivial canonical bundle in positive dimension
`d > 0` when `Alt^d_R(Ω¹_{R/k}, R)` is free of rank `1` over `R`. -/
def IsCalabiYauAffine (k R : Type) [Field k] [CommRing R] [Algebra k R] : Prop :=
  ∃ d : ℕ, 0 < d ∧ Nonempty ((Ω[R⁄k] [⋀^Fin d]→ₗ[R] R) ≃ₗ[R] R)

/-- `T` is a classical tilting module over `R`:
(1) `Ext^i_R(T, T) = 0` for all `i > 0`;
(2) `End_R(T)` has finite global dimension on finitely generated modules;
(3) `add(T)` generates finitely generated `R`-modules under direct summands and exact triangles. -/
def IsTiltingModule (R T : Type) [CommRing R] [AddCommGroup T] [Module R T] : Prop :=
  (∀ i : ℕ, 0 < i →
    Subsingleton (CategoryTheory.Abelian.Ext.{0} (ModuleCat.of R T) (ModuleCat.of R T) i)) ∧
  (∃ g : ℕ, ∀ (M : ModuleCat.{0} (Module.End R T)),
    Module.Finite (Module.End R T) M → HasProjectiveDimensionLE M g) ∧
  (∀ (M : ModuleCat.{0} R), Module.Finite R M → GeneratedByAdd R T M)

/-- `A` admits a Koszul `ℕ`-grading over `k`: an internal `ℕ`-grading with semisimple degree-`0`
component, generated as a `k`-algebra in degrees `0` and `1`. -/
def HasKoszulGrading (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ (𝒜 : ℕ → Submodule k A) (_ : GradedAlgebra 𝒜),
    IsSemisimpleRing (𝒜 0) ∧
    Algebra.adjoin k ((𝒜 0 : Set A) ∪ (𝒜 1 : Set A)) = ⊤

/-- If `X = Spec R` is a smooth integral affine Calabi-Yau variety over a field `k` and `T` is a
finitely generated tilting module over `R`, then `End_R(T)` admits a Koszul grading over `k`. -/
theorem main :
    ∀ (k : Type) [Field k]
      (R : Type) [CommRing R] [Algebra k R] [IsDomain R]
      [Algebra.FiniteType k R] [Algebra.Smooth k R],
      IsCalabiYauAffine k R →
      ∀ (T : Type) [AddCommGroup T] [Module R T] [Module.Finite R T]
        [Module k T] [IsScalarTower k R T] [SMulCommClass R k T],
        IsTiltingModule R T →
        HasKoszulGrading k (Module.End R T) := by
  sorry

end OMA.S_mo_140623
