import Mathlib

open scoped BigOperators

/-!
# MathOverflow 345199: Asymptotic stability of associated primes of graded local cohomology modules

Source: https://mathoverflow.net/questions/345199
Author: Fred Rohrer

Let `R = ⨁_{n ∈ ℕ} R_n` be a Noetherian homogeneous ring with irrelevant ideal
`R_+ = ⨁_{n > 0} R_n`, let `M` be a finitely generated `ℤ`-graded `R`-module, and let `i ∈ ℕ`.
Consider the sets `Ass_{R_0}(H^i_{R_+}(M)_n)` of associated primes of the degree-`n` graded
components of the `i`-th graded local cohomology module `H^i_{R_+}(M)` as `n → -∞`:

1. `Ass_{R_0}(H^i_{R_+}(M)_n)` is *asymptotically stable* for `n → -∞` if there exists `n₀ ∈ ℤ`
   such that `Ass_{R_0}(H^i_{R_+}(M)_n) = Ass_{R_0}(H^i_{R_+}(M)_{n - 1})` for every `n ≤ n₀`.
2. `Ass_{R_0}(H^i_{R_+}(M)_n)` is *asymptotically increasing* for `n → -∞` if there exists `n₀ ∈ ℤ`
   such that `Ass_{R_0}(H^i_{R_+}(M)_n) ⊆ Ass_{R_0}(H^i_{R_+}(M)_{n - 1})` for every `n ≤ n₀`.

Question: Are there examples where `Ass_{R_0}(H^i_{R_+}(M)_n)` is asymptotically increasing for
`n → -∞`, but not asymptotically stable for `n → -∞`?
-/

namespace OMA.S_mo_345199

/-- An `ℕ`-graded commutative ring `R = ⨁_{n ∈ ℕ} R_n` over its degree-`0` ring `R₀` (so
`algebraMap R₀ R` restricts to an isomorphism `R₀ ≅ R_0`) is homogeneous (standard graded) if `R`
is generated as an `R₀`-algebra by `R_1`. -/
def IsHomogeneousGradedRing {R₀ R : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    (𝒜 : ℕ → Submodule R₀ R) [GradedAlgebra 𝒜] : Prop :=
  Function.Injective (algebraMap R₀ R) ∧
    (𝒜 0 : Submodule R₀ R) = 1 ∧
    Algebra.adjoin R₀ (𝒜 1 : Set R) = ⊤

/-- Compatibility `R_d • M_n ⊆ M_{d + n}` making `M = ⨁_{n ∈ ℤ} M_n` a `ℤ`-graded `R`-module. -/
def IsZGradedModule {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    (𝒜 : ℕ → Submodule R₀ R) [AddCommGroup M] [Module R₀ M] [Module R M]
    (ℳ : ℤ → Submodule R₀ M) : Prop :=
  ∀ (d : ℕ) (n : ℤ) {a : R} {m : M}, a ∈ 𝒜 d → m ∈ ℳ n → a • m ∈ ℳ ((d : ℤ) + n)

/-- The irrelevant ideal `R_+ = ⨁_{n > 0} R_n` of an `ℕ`-graded commutative ring `R`. -/
def irrelevantIdeal {R₀ R : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    (𝒜 : ℕ → Submodule R₀ R) [GradedAlgebra 𝒜] : Ideal R :=
  (HomogeneousIdeal.irrelevant 𝒜).toIdeal

/-- A finite tuple `f : Fin r → R` of homogeneous elements of degree `1` generating `R_+`. -/
def IsDegOneGenTuple {R₀ R : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    (𝒜 : ℕ → Submodule R₀ R) [GradedAlgebra 𝒜] {r : ℕ} (f : Fin r → R) : Prop :=
  (∀ j : Fin r, f j ∈ 𝒜 1) ∧ Ideal.span (Set.range f) = irrelevantIdeal 𝒜

/-- Product `f_S = ∏_{j ∈ S} f_j` attached to a subset `S ⊆ Fin r`. -/
def prodGen {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → R) (S : Finset (Fin r)) : R :=
  ∏ j ∈ S, f j

/-- Localization `M_{f_S}` of an `R`-module `M` at the multiplicative submonoid of powers of
`f_S`. -/
abbrev locMod {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    {r : ℕ} (f : Fin r → R) (S : Finset (Fin r)) : Type _ :=
  LocalizedModule (Submonoid.powers (prodGen f S)) M

/-- Canonical `R`-linear localization map `M_{f_S} →ₗ[R] M_{f_T}` for `S ⊆ T`. -/
noncomputable def locRes {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    {r : ℕ} (f : Fin r → R) {S T : Finset (Fin r)} (hST : S ⊆ T) :
    locMod M f S →ₗ[R] locMod M f T :=
  let ρ := algebraMap R (Module.End R (locMod M f T))
  have hT : IsUnit (ρ (prodGen f T)) :=
    IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen f T)) M)
      ⟨prodGen f T, Submonoid.mem_powers (prodGen f T)⟩
  have hmul : ρ (prodGen f (T \ S)) * ρ (prodGen f S) = ρ (prodGen f T) :=
    (map_mul ρ (prodGen f (T \ S)) (prodGen f S)).symm.trans
      (congr_arg ρ (Finset.prod_sdiff (f := f) hST))
  have hprod : IsUnit (ρ (prodGen f (T \ S)) * ρ (prodGen f S)) := hmul.symm ▸ hT
  have hS : IsUnit (ρ (prodGen f S)) :=
    (((Commute.all (prodGen f (T \ S)) (prodGen f S)).map ρ).isUnit_mul_iff.mp hprod).2
  LocalizedModule.lift (Submonoid.powers (prodGen f S))
    (LocalizedModule.mkLinearMap (Submonoid.powers (prodGen f T)) M)
    (fun ⟨_, k, hk⟩ => hk ▸ (map_pow ρ (prodGen f S) k) ▸ hS.pow k)

/-- The `p`-th cochain module `C^p(f; M) = ∏_{|S| = p} M_{f_S}` of the Čech complex. -/
abbrev cechTerm {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    {r : ℕ} (f : Fin r → R) (p : ℕ) : Type _ :=
  ∀ S : {S : Finset (Fin r) // S.card = p}, locMod M f S.1

/-- The `p`-th alternating Čech differential `d^p : C^p(f; M) →ₗ[R] C^{p + 1}(f; M)`. -/
noncomputable def cechDiff {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    {r : ℕ} (f : Fin r → R) (p : ℕ) :
    cechTerm M f p →ₗ[R] cechTerm M f (p + 1) :=
  LinearMap.pi fun T =>
    ∑ j : T.1,
      ((-1 : ℤ) ^ (T.1.filter (· < j.1)).card) •
        (locRes M f (Finset.erase_subset j.1 T.1)).comp
          (LinearMap.proj (⟨T.1.erase j.1,
            (Finset.card_erase_of_mem j.2).trans
              ((congr_arg (· - 1) T.2).trans (Nat.add_sub_cancel p 1))⟩ :
              {S : Finset (Fin r) // S.card = p}))

/-- The degree-`n` `R₀`-submodule `(M_{f_S})_n` of `M_{f_S}`, consisting of homogeneous fractions
`m / f_S^k` with `m ∈ M_{n + k |S|}`. -/
noncomputable def gradedLocSubmodule {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) {r : ℕ} (f : Fin r → R) (S : Finset (Fin r)) (n : ℤ) :
    Submodule R₀ (locMod M f S) :=
  Submodule.span R₀
    {x | ∃ (k : ℕ) (m : M), m ∈ ℳ (n + ((k * S.card : ℕ) : ℤ)) ∧
      x = LocalizedModule.mk m
        ⟨prodGen f S ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers (prodGen f S)) k⟩}

/-- The degree-`n` `R₀`-submodule `C^p(f; M)_n = ∏_{|S| = p} (M_{f_S})_n` of `C^p(f; M)`. -/
noncomputable def gradedCechSubmodule {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) {r : ℕ} (f : Fin r → R) (p : ℕ) (n : ℤ) :
    Submodule R₀ (cechTerm M f p) :=
  Submodule.pi Set.univ fun S => gradedLocSubmodule ℳ f S.1 n

/-- Degree-`n` `i`-cocycles `Z^i(f; M)_n = C^i(f; M)_n ∩ ker d^i`. -/
noncomputable def gradedCechCocycles {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) {r : ℕ} (f : Fin r → R) (i : ℕ) (n : ℤ) :
    Submodule R₀ (cechTerm M f i) :=
  gradedCechSubmodule ℳ f i n ⊓ (LinearMap.ker (cechDiff M f i)).restrictScalars R₀

/-- Degree-`n` `i`-coboundaries `B^i(f; M)_n` (`0` for `i = 0`, `d^p(C^p(f; M)_n)` for
`i = p + 1`). -/
noncomputable def gradedCechCoboundaries {R₀ R M : Type*} [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) {r : ℕ} (f : Fin r → R) (i : ℕ) (n : ℤ) :
    Submodule R₀ (cechTerm M f i) :=
  match i with
  | 0 => ⊥
  | p + 1 =>
    Submodule.map ((cechDiff M f p).restrictScalars R₀) (gradedCechSubmodule ℳ f p n)

/-- The degree-`n` graded component `H^i_{R_+}(M)_n` of the `i`-th local cohomology module of `M`
with respect to `R_+` (as an `R₀`-module), computed via the graded Čech complex on a homogeneous
degree-`1` generating tuple `f` of `R_+`. -/
noncomputable abbrev gradedLocalCohomologyComp {R₀ R M : Type*} [CommRing R₀] [CommRing R]
    [Algebra R₀ R] [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]
    (ℳ : ℤ → Submodule R₀ M) {r : ℕ} (f : Fin r → R) (i : ℕ) (n : ℤ) : Type _ :=
  ↥(gradedCechCocycles ℳ f i n) ⧸
    (gradedCechCoboundaries ℳ f i n).comap (gradedCechCocycles ℳ f i n).subtype

/-- A family `S : ℤ → Set α` is asymptotically stable for `n → -∞` if there exists `n₀ ∈ ℤ` such
that `S n = S (n - 1)` for every `n ≤ n₀`. -/
def IsAsymptoticallyStable {α : Type*} (S : ℤ → Set α) : Prop :=
  ∃ n₀ : ℤ, ∀ n : ℤ, n ≤ n₀ → S n = S (n - 1)

/-- A family `S : ℤ → Set α` is asymptotically increasing for `n → -∞` if there exists `n₀ ∈ ℤ`
such that `S n ⊆ S (n - 1)` for every `n ≤ n₀`. -/
def IsAsymptoticallyIncreasing {α : Type*} (S : ℤ → Set α) : Prop :=
  ∃ n₀ : ℤ, ∀ n : ℤ, n ≤ n₀ → S n ⊆ S (n - 1)

/-- There exist a Noetherian homogeneous ring `R = ⨁_{n ∈ ℕ} R_n` (with degree-`0` ring `R₀`), a
finitely generated `ℤ`-graded `R`-module `M`, and `i ∈ ℕ` such that the sets
`Ass_{R_0}(H^i_{R_+}(M)_n)` of associated primes of the graded components of `H^i_{R_+}(M)` are
asymptotically increasing for `n → -∞`, but not asymptotically stable for `n → -∞`. -/
theorem main :
    ∃ (R₀ R : Type) (_ : CommRing R₀) (_ : CommRing R) (_ : IsNoetherianRing R)
      (_ : Algebra R₀ R) (𝒜 : ℕ → Submodule R₀ R) (_ : GradedAlgebra 𝒜)
      (_ : IsHomogeneousGradedRing 𝒜)
      (M : Type) (_ : AddCommGroup M) (_ : Module R₀ M) (_ : Module R M)
      (_ : IsScalarTower R₀ R M) (_ : Module.Finite R M)
      (ℳ : ℤ → Submodule R₀ M) (_ : DirectSum.Decomposition ℳ) (_ : IsZGradedModule 𝒜 ℳ)
      (i : ℕ),
      (∃ (r : ℕ) (f : Fin r → R), IsDegOneGenTuple 𝒜 f) ∧
      ∀ (r : ℕ) (f : Fin r → R), IsDegOneGenTuple 𝒜 f →
        IsAsymptoticallyIncreasing
          (fun n => associatedPrimes R₀ (gradedLocalCohomologyComp ℳ f i n)) ∧
        ¬ IsAsymptoticallyStable
          (fun n => associatedPrimes R₀ (gradedLocalCohomologyComp ℳ f i n)) := by sorry

end OMA.S_mo_345199
