import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Chern-Weil theory for coherent subsheaves

Let `(E, h)` be a holomorphic vector bundle with smooth Hermitian metric over a compact
complex manifold `X` that is a projective variety of complex dimension `n`, and let `S`
be a coherent subsheaf of `E` restricting to a holomorphic vector subbundle on `X \ Y`
for a closed complex subvariety `Y` of complex codimension at least `2`. Equipping
`S|_{X \ Y}` with the inherited Chern connection from `(E, h)` produces the Chern-Weil
forms `c_k` on `X \ Y`.

MathOverflow question 291893 asks:
1. For every closed smooth `(n - k, n - k)`-form `α` on `X`, is `c_k ∧ α` integrable on
   `X \ Y`?
2. If so, does the integral of `c_k ∧ α` over `X \ Y` equal the cohomological pairing
   `[c_k(S)] · [α]`, where the Chern classes of `S` are defined via a finite locally
   free resolution and the cup product?

Source: https://mathoverflow.net/questions/291893
-/

namespace OMA.S_mo_291893

/-- Model complex `n`-space. -/
abbrev ComplexSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- Standard holomorphic model with corners on `ComplexSpace n`. -/
noncomputable abbrev modelComplex (n : ℕ) :
    ModelWithCorners ℂ (ComplexSpace n) (ComplexSpace n) :=
  modelWithCornersSelf ℂ (ComplexSpace n)

/-- Underlying real smooth model with corners on `ComplexSpace n`. -/
noncomputable abbrev modelReal (n : ℕ) :
    ModelWithCorners ℝ (ComplexSpace n) (ComplexSpace n) :=
  modelWithCornersSelf ℝ (ComplexSpace n)

/-- Real coordinate map `ComplexSpace n → (Fin (2 * n) → ℝ)` in the canonical complex
orientation `(re z₀, im z₀, re z₁, im z₁, ...)`. -/
def complexToReal (n : ℕ) (z : ComplexSpace n) : Fin (2 * n) → ℝ :=
  fun k =>
    if k.1 % 2 = 0 then
      (z ⟨k.1 / 2, Nat.div_lt_of_lt_mul k.2⟩).re
    else
      (z ⟨k.1 / 2, Nat.div_lt_of_lt_mul k.2⟩).im

/-- Inverse map `(Fin (2 * n) → ℝ) → ComplexSpace n`. -/
noncomputable def realToComplex (n : ℕ) (x : Fin (2 * n) → ℝ) : ComplexSpace n :=
  (WithLp.equiv 2 (Fin n → ℂ)).symm fun j =>
    ⟨x ⟨2 * j.1, Nat.mul_lt_mul_of_pos_left j.2 Nat.zero_lt_two⟩,
     x ⟨2 * j.1 + 1, Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left Nat.one_lt_two (2 * j.1))
        ((Nat.mul_add 2 j.1 1).symm.trans_le
          (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt j.2)))⟩⟩

/-- Canonical complex-oriented real basis `(e₀, i e₀, e₁, i e₁, ...)` of `ComplexSpace n`. -/
noncomputable def stdComplexFrame (n : ℕ) (k : Fin (2 * n)) : ComplexSpace n :=
  if k.1 % 2 = 0 then
    EuclideanSpace.single ⟨k.1 / 2, Nat.div_lt_of_lt_mul k.2⟩ (1 : ℂ)
  else
    EuclideanSpace.single ⟨k.1 / 2, Nat.div_lt_of_lt_mul k.2⟩ Complex.I

/-- A complex manifold `X` of complex dimension `n` is projective if it admits a closed
holomorphic embedding onto the common zero locus in `ℂP^N` of finitely many homogeneous
complex polynomials. -/
def IsProjectiveComplexManifold (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] : Prop :=
  ∃ (N m : ℕ) (deg : Fin m → ℕ) (P : Fin m → MvPolynomial (Fin (N + 1)) ℂ)
    (emb : X → Projectivization ℂ (Fin (N + 1) → ℂ)),
    (∀ a : Fin m, (P a).IsHomogeneous (deg a)) ∧
    Function.Injective emb ∧
    Set.range emb =
      {p : Projectivization ℂ (Fin (N + 1) → ℂ) |
        ∀ a : Fin m, MvPolynomial.eval p.rep (P a) = 0} ∧
    ∀ j : Fin (N + 1),
      IsOpen {x : X | (emb x).rep j ≠ 0} ∧
      ContMDiffOn (modelComplex n) (modelWithCornersSelf ℂ (Fin N → ℂ)) (⊤ : ℕ∞)
        (fun x : X => fun l : Fin N => (emb x).rep (j.succAbove l) / (emb x).rep j)
        {x : X | (emb x).rep j ≠ 0} ∧
      ∀ x ∈ {x : X | (emb x).rep j ≠ 0},
        Function.Injective
          (mfderiv (modelComplex n) (modelWithCornersSelf ℂ (Fin N → ℂ))
            (fun y : X => fun l : Fin N => (emb y).rep (j.succAbove l) / (emb y).rep j) x)

/-- A subset `Z ⊆ X` is a locally closed complex submanifold of complex dimension `d`. -/
def IsComplexSubmanifoldOfDim (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (d : ℕ) (Z : Set X) : Prop :=
  ∀ z ∈ Z, ∃ (V : Set X) (W : Set (ComplexSpace n))
    (φ : X → ComplexSpace n) (ψ : ComplexSpace n → X),
    IsOpen V ∧ z ∈ V ∧ IsOpen W ∧
    Set.MapsTo φ V W ∧ Set.MapsTo ψ W V ∧
    (∀ x ∈ V, ψ (φ x) = x) ∧ (∀ w ∈ W, φ (ψ w) = w) ∧
    ContMDiffOn (modelComplex n) (modelComplex n) (⊤ : ℕ∞) φ V ∧
    ContMDiffOn (modelComplex n) (modelComplex n) (⊤ : ℕ∞) ψ W ∧
    φ '' (Z ∩ V) = {w ∈ W | ∀ j : Fin n, d ≤ j.1 → w j = 0}

/-- A closed complex analytic subvariety `Y ⊆ X` of complex codimension at least `2`. -/
def IsClosedSubvarietyCodimAtLeastTwo (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (Y : Set X) : Prop :=
  IsClosed Y ∧
  (∀ x : X, ∃ (U : Set X) (m : ℕ) (g : Fin m → X → ℂ),
    IsOpen U ∧ x ∈ U ∧
    (∀ a : Fin m, ContMDiffOn (modelComplex n) (modelWithCornersSelf ℂ ℂ) (⊤ : ℕ∞) (g a) U) ∧
    Y ∩ U = {y ∈ U | ∀ a : Fin m, g a y = 0}) ∧
  (∀ y ∈ Y, ∃ (U : Set X) (s : ℕ) (d : Fin s → ℕ) (Z : Fin s → Set X),
    IsOpen U ∧ y ∈ U ∧
    Y ∩ U = ⋃ i : Fin s, Z i ∧
    ∀ i : Fin s, d i + 2 ≤ n ∧ IsComplexSubmanifoldOfDim n X (d i) (Z i))

/-- Local coordinate representation of a `ℂ`-valued `m`-form in a chart `e`. -/
noncomputable def pullFormToModel (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X]
    (e : OpenPartialHomeomorph X (ComplexSpace n))
    (ω : ∀ x : X, TangentSpace (modelComplex n) x [⋀^Fin m]→L[ℝ] ℂ)
    (u : ComplexSpace n) : ComplexSpace n [⋀^Fin m]→L[ℝ] ℂ :=
  (ω (e.symm u)).compContinuousLinearMap
    (mfderiv (modelReal n) (modelReal n) e.symm u)

/-- A smooth (`C^∞`) complex-valued differential `m`-form on an open subset `U ⊆ X`. -/
structure SmoothFormOn (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (U : Set X) (m : ℕ) where
  toFun : ∀ x : X, TangentSpace (modelComplex n) x [⋀^Fin m]→L[ℝ] ℂ
  smooth_on : ∀ e ∈ atlas (ComplexSpace n) X,
    ContDiffOn ℝ (⊤ : ℕ∞) (pullFormToModel n X e toFun)
      (e.target ∩ e.symm ⁻¹' (U ∩ e.source))

/-- Global smooth complex-valued differential `m`-form on `X`. -/
abbrev SmoothForm (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (m : ℕ) : Type :=
  SmoothFormOn n X Set.univ m

/-- Restriction of a smooth `m`-form from `U` to a subset `V ⊆ U`. -/
def SmoothFormOn.restrict {n m : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] {U : Set X}
    (ω : SmoothFormOn n X U m) (V : Set X) (hVU : V ⊆ U) :
    SmoothFormOn n X V m where
  toFun := ω.toFun
  smooth_on e he := (ω.smooth_on e he).mono fun _ hu =>
    ⟨hu.1, hVU hu.2.1, hu.2.2⟩

/-- Pointwise shuffled wedge product value of a `p`-covector and a `q`-covector. -/
noncomputable def wedgeEval {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {p q : ℕ} (α : E [⋀^Fin p]→L[ℝ] ℂ) (β : E [⋀^Fin q]→L[ℝ] ℂ)
    (v : Fin (p + q) → E) : ℂ :=
  (((p.factorial * q.factorial : ℕ) : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (p + q)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (α (fun i : Fin p => v (σ (Fin.castAdd q i))) *
         β (fun j : Fin q => v (σ (Fin.natAdd p j))))

/-- Predicate asserting that `γ` is the wedge product `α ∧ β` of smooth forms on `U`. -/
def IsWedgeFormOn {n p q r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (U : Set X) (hpq : p + q = r)
    (α : SmoothFormOn n X U p) (β : SmoothFormOn n X U q)
    (γ : SmoothFormOn n X U r) : Prop :=
  ∀ x ∈ U, ∀ v : Fin r → TangentSpace (modelComplex n) x,
    γ.toFun x v = wedgeEval (α.toFun x) (β.toFun x) (fun i => v (Fin.cast hpq i))

/-- Pointwise wedge product of a finite list of `ℂ`-valued `1`-covectors on `E`. -/
noncomputable def wedgeOneForms {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (ℓ : Fin m → (E → ℂ)) (v : Fin m → E) : ℂ :=
  ∑ σ : Equiv.Perm (Fin m),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, ℓ i (v (σ i))

/-- A covector `η : E [⋀^Fin m]→L[ℝ] ℂ` on a complex topological vector space `E` is of
bidegree `(p, q)` (with `p + q = m`) if it is a finite sum of wedges of `p` `ℂ`-linear
continuous `1`-forms and `q` conjugate-linear continuous `1`-forms. -/
def IsBidegreeCovector {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [TopologicalSpace E] (p q m : ℕ) (η : E [⋀^Fin m]→L[ℝ] ℂ) : Prop :=
  ∃ hpq : p + q = m, ∃ (s : ℕ) (coeff : Fin s → ℂ)
    (α : Fin s → Fin p → (E →L[ℂ] ℂ)) (β : Fin s → Fin q → (E →L[ℂ] ℂ)),
    ∀ v : Fin m → E,
      η v = ∑ a : Fin s, coeff a *
        wedgeOneForms
          (Fin.addCases (fun i : Fin p => fun w : E => α a i w)
            (fun j : Fin q => fun w : E => starRingEnd ℂ (β a j w)))
          (fun i : Fin (p + q) => v (Fin.cast hpq i))

/-- A smooth `m`-form `ω` on `U` has Dolbeault bidegree `(p, q)`. -/
def SmoothFormOn.IsBidegree {n m : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] {U : Set X}
    (ω : SmoothFormOn n X U m) (p q : ℕ) : Prop :=
  ∀ x ∈ U, IsBidegreeCovector p q m (ω.toFun x)

/-- Cartan exterior derivative relation `dω = η` on an open subset `U ⊆ X`. -/
def IsExteriorDerivOn {n m : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (U : Set X)
    (ω : SmoothFormOn n X U m) (η : SmoothFormOn n X U (m + 1)) : Prop :=
  ∀ e ∈ atlas (ComplexSpace n) X,
    ∀ u ∈ e.target ∩ e.symm ⁻¹' (U ∩ e.source),
      ∀ v : Fin (m + 1) → ComplexSpace n,
        pullFormToModel n X e η.toFun u v =
          ∑ j : Fin (m + 1), ((-1 : ℤ) ^ j.1 : ℂ) *
            (fderiv ℝ (pullFormToModel n X e ω.toFun) u (v j)) (Fin.removeNth j v)

/-- A smooth `m`-form `ω` on `U` is closed if `dω = 0` on `U`. -/
def SmoothFormOn.IsClosed {n m : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] {U : Set X}
    (ω : SmoothFormOn n X U m) : Prop :=
  ∀ e ∈ atlas (ComplexSpace n) X,
    ∀ u ∈ e.target ∩ e.symm ⁻¹' (U ∩ e.source),
      ∀ v : Fin (m + 1) → ComplexSpace n,
        ∑ j : Fin (m + 1), ((-1 : ℤ) ^ j.1 : ℂ) *
          (fderiv ℝ (pullFormToModel n X e ω.toFun) u (v j)) (Fin.removeNth j v) = 0

/-- Exactness of a global smooth `m`-form on `X`. -/
def IsExactForm {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] : ∀ {m : ℕ}, SmoothForm n X m → Prop
  | 0, ω => ∀ x : X, ω.toFun x = 0
  | m + 1, ω => ∃ β : SmoothForm n X m, IsExteriorDerivOn Set.univ β ω

/-- Two global smooth `m`-forms on `X` are cohomologous in de Rham cohomology if their
difference is exact. -/
def AreCohomologous {n m : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (ω₁ ω₂ : SmoothForm n X m) : Prop :=
  ∃ δ : SmoothForm n X m,
    (∀ x : X, δ.toFun x = ω₁.toFun x - ω₂.toFun x) ∧ IsExactForm δ

/-- Local holomorphic frame trivialization of a rank-`r` vector bundle over `U ⊆ X`. -/
structure LocalFrame (X : Type) (Fiber : X → Type) (r : ℕ) where
  domain : Set X
  frame : ∀ x : X, Fin r → Fiber x

/-- A holomorphic vector bundle of rank `r` over an open subset `W ⊆ X`. -/
structure HolomorphicVectorBundle (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (W : Set X) (r : ℕ) where
  Fiber : X → Type
  instAddCommGroup : ∀ x : X, AddCommGroup (Fiber x)
  instModule : ∀ x : X,
    @Module ℂ (Fiber x) _ (@AddCommGroup.toAddCommMonoid _ (instAddCommGroup x))
  trivAtlas : Set (LocalFrame X Fiber r)
  domain_open : ∀ t ∈ trivAtlas, IsOpen t.domain
  domain_subset : ∀ t ∈ trivAtlas, t.domain ⊆ W
  cover : W ⊆ ⋃ t ∈ trivAtlas, t.domain
  is_basis : ∀ t ∈ trivAtlas, ∀ x ∈ t.domain,
    Function.Bijective fun c : Fin r → ℂ =>
      @Finset.sum (Fin r) (Fiber x) (@AddCommGroup.toAddCommMonoid _ (instAddCommGroup x))
        Finset.univ fun a =>
          @SMul.smul ℂ (Fiber x) (instModule x).toSMul (c a) (t.frame x a)
  holomorphic_transition : ∀ t₁ ∈ trivAtlas, ∀ t₂ ∈ trivAtlas,
    ∃ g : X → (Fin r → Fin r → ℂ),
      ContMDiffOn (modelComplex n)
        (modelWithCornersSelf ℂ (Fin r → Fin r → ℂ)) (⊤ : ℕ∞) g
        (t₁.domain ∩ t₂.domain) ∧
      ∀ x ∈ t₁.domain ∩ t₂.domain, ∀ a : Fin r,
        t₂.frame x a =
          @Finset.sum (Fin r) (Fiber x)
            (@AddCommGroup.toAddCommMonoid _ (instAddCommGroup x)) Finset.univ fun b =>
              @SMul.smul ℂ (Fiber x) (instModule x).toSMul (g x b a) (t₁.frame x b)

/-- Fiberwise finite `ℂ`-linear combination in a holomorphic vector bundle `E`. -/
def HolomorphicVectorBundle.linComb {n r : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (ComplexSpace n) X] {W : Set X}
    (E : HolomorphicVectorBundle n X W r) (x : X) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (f : ι → E.Fiber x) : E.Fiber x :=
  @Finset.sum ι (E.Fiber x) (@AddCommGroup.toAddCommMonoid _ (E.instAddCommGroup x))
    Finset.univ fun a => @SMul.smul ℂ (E.Fiber x) (E.instModule x).toSMul (c a) (f a)

/-- A section `s` of `E` is holomorphic on an open subset `U ⊆ W`. -/
def HolomorphicVectorBundle.IsHolomorphicSection {n r : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (ComplexSpace n) X] {W : Set X}
    (E : HolomorphicVectorBundle n X W r) (U : Set X) (s : ∀ x : X, E.Fiber x) : Prop :=
  U ⊆ W ∧ ∀ t ∈ E.trivAtlas, ∃ c : X → (Fin r → ℂ),
    ContMDiffOn (modelComplex n) (modelWithCornersSelf ℂ (Fin r → ℂ)) (⊤ : ℕ∞) c
      (U ∩ t.domain) ∧
    ∀ x ∈ U ∩ t.domain, s x = E.linComb x (c x) (t.frame x)

/-- A smooth (`C^∞`) positive-definite Hermitian metric on a holomorphic vector bundle
`E` over `W ⊆ X` (`ℂ`-linear in the first argument, conjugate-linear in the second). -/
structure SmoothHermitianMetric {n r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] {W : Set X}
    (E : HolomorphicVectorBundle n X W r) where
  inner : ∀ x : X, E.Fiber x → E.Fiber x → ℂ
  add_left : ∀ x ∈ W, ∀ u v w : E.Fiber x,
    inner x (@HAdd.hAdd _ _ _ (@instHAdd _ (E.instAddCommGroup x).toAdd) u v) w =
      inner x u w + inner x v w
  smul_left : ∀ x ∈ W, ∀ (c : ℂ) (v w : E.Fiber x),
    inner x (@SMul.smul ℂ (E.Fiber x) (E.instModule x).toSMul c v) w =
      c * inner x v w
  conj_symm : ∀ x ∈ W, ∀ v w : E.Fiber x,
    inner x w v = starRingEnd ℂ (inner x v w)
  pos_def : ∀ x ∈ W, ∀ v : E.Fiber x,
    (inner x v v).im = 0 ∧ 0 ≤ (inner x v v).re ∧
      (v ≠ @Zero.zero (E.Fiber x) (E.instAddCommGroup x).toZero →
        0 < (inner x v v).re)
  smooth_gram : ∀ t ∈ E.trivAtlas,
    ContMDiffOn (modelReal n)
      (modelWithCornersSelf ℝ (Fin r → Fin r → ℂ)) (⊤ : ℕ∞)
      (fun x : X => fun b a : Fin r => inner x (t.frame x a) (t.frame x b))
      t.domain

/-- A holomorphic vector subbundle of rank `q` of `E|_W` over an open subset `W ⊆ X`,
presented as a holomorphic bundle `sub` over `W` with a fiberwise injective holomorphic
bundle inclusion `incl` admitting local holomorphic complements in `E`. -/
structure HolomorphicSubbundleOn {n r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X]
    (E : HolomorphicVectorBundle n X Set.univ r) (W : Set X) (q : ℕ) where
  rank_le : q ≤ r
  sub : HolomorphicVectorBundle n X W q
  incl : ∀ x : X, sub.Fiber x → E.Fiber x
  incl_add : ∀ x ∈ W, ∀ u v : sub.Fiber x,
    incl x (@HAdd.hAdd _ _ _ (@instHAdd _ (sub.instAddCommGroup x).toAdd) u v) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (E.instAddCommGroup x).toAdd) (incl x u) (incl x v)
  incl_smul : ∀ x ∈ W, ∀ (c : ℂ) (v : sub.Fiber x),
    incl x (@SMul.smul ℂ (sub.Fiber x) (sub.instModule x).toSMul c v) =
      @SMul.smul ℂ (E.Fiber x) (E.instModule x).toSMul c (incl x v)
  incl_injective : ∀ x ∈ W, Function.Injective (incl x)
  incl_holomorphic : ∀ t ∈ sub.trivAtlas, ∀ a : Fin q,
    E.IsHolomorphicSection t.domain (fun x => incl x (t.frame x a))
  local_complement : ∀ x ∈ W, ∃ (U : Set X) (t : LocalFrame X sub.Fiber q)
    (comp : ∀ y : X, Fin (r - q) → E.Fiber y),
    IsOpen U ∧ x ∈ U ∧ t ∈ sub.trivAtlas ∧ U ⊆ t.domain ∧
    (∀ b : Fin (r - q), E.IsHolomorphicSection U (fun y => comp y b)) ∧
    ∀ y ∈ U,
      Function.Bijective fun c : Fin q ⊕ Fin (r - q) → ℂ =>
        E.linComb y c (Sum.elim (fun a => incl y (t.frame y a)) (comp y))

/-- Local Chern connection matrix `θ` of `(E, h)` in a holomorphic frame `t ∈ E.trivAtlas`:
each entry `θ b a` is a smooth `(1, 0)`-form on `t.domain` and `dH = H θ + θ* H` where
`H b a = h(e_a, e_b)`. -/
def IsLocalChernConnection {n r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] {W : Set X}
    (E : HolomorphicVectorBundle n X W r) (h : SmoothHermitianMetric E)
    (t : LocalFrame X E.Fiber r)
    (θ : Fin r → Fin r → SmoothFormOn n X t.domain 1) : Prop :=
  (∀ b a : Fin r, (θ b a).IsBidegree 1 0) ∧
  ∀ b a : Fin r, ∀ e ∈ atlas (ComplexSpace n) X,
    ∀ u ∈ e.target ∩ e.symm ⁻¹' (t.domain ∩ e.source),
      ∀ v : ComplexSpace n,
        fderiv ℝ (fun u' : ComplexSpace n =>
          h.inner (e.symm u') (t.frame (e.symm u') a) (t.frame (e.symm u') b)) u v =
        (∑ c : Fin r,
          h.inner (e.symm u) (t.frame (e.symm u) c) (t.frame (e.symm u) b) *
            pullFormToModel n X e (θ c a).toFun u (fun _ => v)) +
        (∑ c : Fin r,
          h.inner (e.symm u) (t.frame (e.symm u) a) (t.frame (e.symm u) c) *
            starRingEnd ℂ (pullFormToModel n X e (θ c b).toFun u (fun _ => v)))

/-- Local curvature matrix `Θ = dθ + θ ∧ θ` associated to a local Chern connection `θ`. -/
def IsLocalChernCurvature {n r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (U : Set X)
    (θ : Fin r → Fin r → SmoothFormOn n X U 1)
    (Θ : Fin r → Fin r → SmoothFormOn n X U 2) : Prop :=
  ∀ b a : Fin r, ∃ dθ : SmoothFormOn n X U 2,
    IsExteriorDerivOn U (θ b a) dθ ∧
    ∀ x ∈ U, ∀ v : Fin 2 → TangentSpace (modelComplex n) x,
      (Θ b a).toFun x v = dθ.toFun x v +
        ∑ c : Fin r, wedgeEval ((θ b c).toFun x) ((θ c a).toFun x) v

/-- Iterated pointwise wedge product of `k` two-forms evaluated on `2 * k` vectors. -/
noncomputable def wedgeTwoForms {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] :
    ∀ (k : ℕ), (Fin k → (E [⋀^Fin 2]→L[ℝ] ℂ)) → (Fin (2 * k) → E) → ℂ
  | 0, _, _ => 1
  | k + 1, ωs, v =>
      (((2 * (2 * k).factorial : ℕ) : ℂ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (2 * k + 2)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (wedgeTwoForms k (fun i : Fin k => ωs i.castSucc)
              (fun i : Fin (2 * k) => v (σ (Fin.castAdd 2 i))) *
             ωs (Fin.last k) (fun j : Fin 2 => v (σ (Fin.natAdd (2 * k) j))))

/-- The `k`-th Chern-Weil form `c_k(E, h)` on `W`, given in every holomorphic local frame
by the coefficient of `t^k` in `det(I + (i / (2π)) t Θ)`. -/
def IsChernWeilFormOn {n r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] {W : Set X}
    (E : HolomorphicVectorBundle n X W r) (h : SmoothHermitianMetric E)
    (k : ℕ) (cw : SmoothFormOn n X W (2 * k)) : Prop :=
  ∀ t ∈ E.trivAtlas,
    ∃ (θ : Fin r → Fin r → SmoothFormOn n X t.domain 1)
      (Θ : Fin r → Fin r → SmoothFormOn n X t.domain 2),
      IsLocalChernConnection E h t θ ∧
      IsLocalChernCurvature t.domain θ Θ ∧
      ∀ x ∈ t.domain, ∀ v : Fin (2 * k) → TangentSpace (modelComplex n) x,
        cw.toFun x v =
          (Complex.I / (2 * (Real.pi : ℂ))) ^ k *
            ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin r => StrictMono f),
              ∑ σ : Equiv.Perm (Fin k),
                ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                  wedgeTwoForms k (fun j : Fin k => (Θ (f j) (f (σ j))).toFun x) v

/-- Inherited `k`-th Chern-Weil form `c_k(Sreg, h|_{Sreg})` on `W` for a holomorphic
subbundle `Sreg ⊆ E|_W`. -/
def IsInheritedChernWeilFormOn {n r q : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X]
    (E : HolomorphicVectorBundle n X Set.univ r) (h : SmoothHermitianMetric E)
    (W : Set X) (Sreg : HolomorphicSubbundleOn E W q)
    (k : ℕ) (cw : SmoothFormOn n X W (2 * k)) : Prop :=
  ∃ hsub : SmoothHermitianMetric Sreg.sub,
    (∀ x ∈ W, ∀ v w : Sreg.sub.Fiber x,
      hsub.inner x v w = h.inner x (Sreg.incl x v) (Sreg.incl x w)) ∧
    IsChernWeilFormOn Sreg.sub hsub k cw

/-- An analytic subsheaf of `𝒪_X`-modules `S ⊆ 𝒪_X(E)` of a holomorphic vector bundle `E`. -/
structure AnalyticSubsheaf {n r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X]
    (E : HolomorphicVectorBundle n X Set.univ r) where
  sections : Set X → Set (∀ x : X, E.Fiber x)
  is_holomorphic : ∀ {U : Set X}, IsOpen U → ∀ s ∈ sections U,
    E.IsHolomorphicSection U s
  zero_mem : ∀ {U : Set X}, IsOpen U →
    (fun x : X => @Zero.zero (E.Fiber x) (E.instAddCommGroup x).toZero) ∈ sections U
  add_mem : ∀ {U : Set X}, IsOpen U → ∀ {s₁ s₂}, s₁ ∈ sections U → s₂ ∈ sections U →
    (fun x : X => @HAdd.hAdd _ _ _ (@instHAdd _ (E.instAddCommGroup x).toAdd)
      (s₁ x) (s₂ x)) ∈ sections U
  smul_mem : ∀ {U : Set X}, IsOpen U → ∀ (f : X → ℂ),
    ContMDiffOn (modelComplex n) (modelWithCornersSelf ℂ ℂ) (⊤ : ℕ∞) f U →
    ∀ {s}, s ∈ sections U →
      (fun x : X => @SMul.smul ℂ (E.Fiber x) (E.instModule x).toSMul (f x) (s x)) ∈
        sections U
  congr_mem : ∀ {U : Set X}, IsOpen U → ∀ {s₁ s₂},
    s₁ ∈ sections U → E.IsHolomorphicSection U s₂ →
    (∀ x ∈ U, s₁ x = s₂ x) → s₂ ∈ sections U
  res_mem : ∀ {U V : Set X}, IsOpen U → IsOpen V → V ⊆ U →
    ∀ {s}, s ∈ sections U → s ∈ sections V
  locality : ∀ {U : Set X}, IsOpen U → ∀ {s : ∀ x : X, E.Fiber x},
    E.IsHolomorphicSection U s →
    (∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ s ∈ sections V) →
    s ∈ sections U

/-- A subsheaf `S ⊆ 𝒪_X(E)` of the locally free sheaf `𝒪_X(E)` is coherent iff it is
locally finitely generated over `𝒪_X` (Oka coherence theorem). -/
def AnalyticSubsheaf.IsCoherent {n r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] {E : HolomorphicVectorBundle n X Set.univ r}
    (S : AnalyticSubsheaf E) : Prop :=
  ∀ x : X, ∃ (U : Set X) (m : ℕ) (gen : Fin m → ∀ y : X, E.Fiber y),
    IsOpen U ∧ x ∈ U ∧ (∀ a : Fin m, gen a ∈ S.sections U) ∧
    ∀ y ∈ U, ∀ (V : Set X), IsOpen V → y ∈ V → ∀ s ∈ S.sections V,
      ∃ (V' : Set X) (f : Fin m → X → ℂ),
        IsOpen V' ∧ y ∈ V' ∧ V' ⊆ U ∩ V ∧
        (∀ a : Fin m, ContMDiffOn (modelComplex n) (modelWithCornersSelf ℂ ℂ) (⊤ : ℕ∞) (f a) V') ∧
        ∀ z ∈ V', s z = E.linComb z (fun a => f a z) (fun a => gen a z)

/-- The subsheaf `S ⊆ 𝒪_X(E)` restricts on an open set `W ⊆ X` to the sheaf of holomorphic
sections of the holomorphic subbundle `Sreg ⊆ E|_W`. -/
def AnalyticSubsheaf.RestrictsToSubbundle {n r q : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] {E : HolomorphicVectorBundle n X Set.univ r}
    (S : AnalyticSubsheaf E) (W : Set X) (Sreg : HolomorphicSubbundleOn E W q) : Prop :=
  ∀ U : Set X, IsOpen U → U ⊆ W → ∀ s : ∀ x : X, E.Fiber x,
    E.IsHolomorphicSection U s →
    (s ∈ S.sections U ↔
      ∃ σ : ∀ x : X, Sreg.sub.Fiber x,
        Sreg.sub.IsHolomorphicSection U σ ∧ ∀ x ∈ U, Sreg.incl x (σ x) = s x)

/-- A holomorphic vector bundle morphism `F₁ → F₂` over `X`. -/
structure HolomorphicBundleHom {n r₁ r₂ : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X]
    (F₁ : HolomorphicVectorBundle n X Set.univ r₁)
    (F₂ : HolomorphicVectorBundle n X Set.univ r₂) where
  toFun : ∀ x : X, F₁.Fiber x → F₂.Fiber x
  map_add : ∀ x : X, ∀ u v : F₁.Fiber x,
    toFun x (@HAdd.hAdd _ _ _ (@instHAdd _ (F₁.instAddCommGroup x).toAdd) u v) =
      @HAdd.hAdd _ _ _ (@instHAdd _ (F₂.instAddCommGroup x).toAdd) (toFun x u) (toFun x v)
  map_smul : ∀ x : X, ∀ (c : ℂ) (v : F₁.Fiber x),
    toFun x (@SMul.smul ℂ (F₁.Fiber x) (F₁.instModule x).toSMul c v) =
      @SMul.smul ℂ (F₂.Fiber x) (F₂.instModule x).toSMul c (toFun x v)
  map_holomorphic : ∀ U : Set X, IsOpen U → ∀ s : ∀ x : X, F₁.Fiber x,
    F₁.IsHolomorphicSection U s → F₂.IsHolomorphicSection U (fun x => toFun x (s x))

/-- A finite locally free resolution `0 → F_len → ⋯ → F_1 → F_0 → S → 0` of a coherent
subsheaf `S ⊆ 𝒪_X(E)` on `X`. -/
structure FiniteLocallyFreeResolution {n r : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] {E : HolomorphicVectorBundle n X Set.univ r}
    (S : AnalyticSubsheaf E) where
  len : ℕ
  rk : Fin (len + 1) → ℕ
  bundle : ∀ i : Fin (len + 1), HolomorphicVectorBundle n X Set.univ (rk i)
  diff : ∀ j : Fin len, HolomorphicBundleHom (bundle j.succ) (bundle j.castSucc)
  aug : HolomorphicBundleHom (bundle 0) E
  aug_mem : ∀ U : Set X, IsOpen U → ∀ s : ∀ x : X, (bundle 0).Fiber x,
    (bundle 0).IsHolomorphicSection U s → (fun x => aug.toFun x (s x)) ∈ S.sections U
  aug_surj : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∀ s ∈ S.sections U,
    ∃ (V : Set X) (t : ∀ y : X, (bundle 0).Fiber y),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (bundle 0).IsHolomorphicSection V t ∧
      ∀ y ∈ V, aug.toFun y (t y) = s y
  aug_comp_diff : ∀ (h0 : 0 < len) (x : X) (v : (bundle ⟨1, Nat.succ_lt_succ h0⟩).Fiber x),
    aug.toFun x ((diff ⟨0, h0⟩).toFun x v) =
      @Zero.zero (E.Fiber x) (E.instAddCommGroup x).toZero
  diff_comp_diff : ∀ (j : Fin len) (hj : j.1 + 1 < len) (x : X)
    (v : (bundle (⟨j.1 + 1, hj⟩ : Fin len).succ).Fiber x),
    (diff j).toFun x ((diff ⟨j.1 + 1, hj⟩).toFun x v) =
      @Zero.zero ((bundle j.castSucc).Fiber x) ((bundle j.castSucc).instAddCommGroup x).toZero
  exact_zero : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
    ∀ t : ∀ y : X, (bundle 0).Fiber y, (bundle 0).IsHolomorphicSection U t →
    (∀ y ∈ U, aug.toFun y (t y) = @Zero.zero (E.Fiber y) (E.instAddCommGroup y).toZero) →
    (∀ h0 : 0 < len, ∃ (V : Set X) (u : ∀ y : X, (bundle ⟨1, Nat.succ_lt_succ h0⟩).Fiber y),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      (bundle ⟨1, Nat.succ_lt_succ h0⟩).IsHolomorphicSection V u ∧
      ∀ y ∈ V, (diff ⟨0, h0⟩).toFun y (u y) = t y) ∧
    (len = 0 → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V,
      t y = @Zero.zero ((bundle 0).Fiber y) ((bundle 0).instAddCommGroup y).toZero)
  exact_succ : ∀ (j : Fin len) (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∀ u : ∀ y : X, (bundle j.succ).Fiber y, (bundle j.succ).IsHolomorphicSection U u →
    (∀ y ∈ U, (diff j).toFun y (u y) =
      @Zero.zero ((bundle j.castSucc).Fiber y)
        ((bundle j.castSucc).instAddCommGroup y).toZero) →
    (∀ hj : j.1 + 1 < len,
      ∃ (V : Set X) (w : ∀ y : X, (bundle (⟨j.1 + 1, hj⟩ : Fin len).succ).Fiber y),
        IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        (bundle (⟨j.1 + 1, hj⟩ : Fin len).succ).IsHolomorphicSection V w ∧
        ∀ y ∈ V, (diff ⟨j.1 + 1, hj⟩).toFun y (w y) = u y) ∧
    (j.1 + 1 = len → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V,
      u y = @Zero.zero ((bundle j.succ).Fiber y) ((bundle j.succ).instAddCommGroup y).toZero)

/-- Graded cup-product relation `c = a * b` on sequences of closed even-degree forms
`d ↦ Ω^{2d}(X; ℂ)` up to exact forms for all `d ≤ n`. -/
def IsGradedChernProduct {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X]
    (a b c : ∀ d : ℕ, SmoothForm n X (2 * d)) : Prop :=
  ∀ d : ℕ, d ≤ n →
    ∃ prod : SmoothForm n X (2 * d),
      (∀ x : X, ∀ v : Fin (2 * d) → TangentSpace (modelComplex n) x,
        prod.toFun x v =
          ∑ pq ∈ (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).attach.filter
              (fun pq => pq.1.1 + pq.1.2 = d),
            if hpq : pq.1.1 + pq.1.2 = d then
              wedgeEval ((a pq.1.1).toFun x) ((b pq.1.2).toFun x)
                (fun i : Fin (2 * pq.1.1 + 2 * pq.1.2) =>
                  v (Fin.cast ((Nat.mul_add 2 pq.1.1 pq.1.2).symm.trans
                    (congrArg (2 * ·) hpq)) i))
            else 0) ∧
      AreCohomologous (c d) prod

/-- Inductive total Chern class product `acc m` of a finite family of total Chern forms
indexed by `Fin m`, filtered by parity `odd : Bool`. -/
def IsParityChernProduct {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (odd : Bool) :
    ∀ (m : ℕ), (Fin m → ∀ d : ℕ, SmoothForm n X (2 * d)) →
      (∀ d : ℕ, SmoothForm n X (2 * d)) → Prop
  | 0, _, out =>
      (∀ x : X, ∀ v : Fin 0 → TangentSpace (modelComplex n) x, (out 0).toFun x v = 1) ∧
      ∀ d : ℕ, 0 < d → d ≤ n → ∀ x : X, (out d).toFun x = 0
  | m + 1, cf, out =>
      ∃ prev : ∀ d : ℕ, SmoothForm n X (2 * d),
        IsParityChernProduct odd m (fun i : Fin m => cf i.castSucc) prev ∧
        if (m % 2 == 1) = odd then
          IsGradedChernProduct prev (cf (Fin.last m)) out
        else
          ∀ d : ℕ, d ≤ n → AreCohomologous (out d) (prev d)

/-- The sequence `cS` of closed `2d`-forms represents the total Chern class `c(S)` of `S`
computed from the finite locally free resolution `res` via
`(∏_{i odd} c(F_i)) · c(S) = ∏_{i even} c(F_i)` in `⨁_{d ≤ n} H^{2d}_dR(X; ℂ)`. -/
def FiniteLocallyFreeResolution.HasChernClasses {n r : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (ComplexSpace n) X]
    {E : HolomorphicVectorBundle n X Set.univ r} {S : AnalyticSubsheaf E}
    (res : FiniteLocallyFreeResolution S)
    (cS : ∀ d : ℕ, SmoothForm n X (2 * d)) : Prop :=
  (∀ d : ℕ, d ≤ n → (cS d).IsClosed) ∧
  ∃ (hm : ∀ i : Fin (res.len + 1), SmoothHermitianMetric (res.bundle i))
    (cf : Fin (res.len + 1) → ∀ d : ℕ, SmoothForm n X (2 * d))
    (cEven cOdd : ∀ d : ℕ, SmoothForm n X (2 * d)),
    (∀ i : Fin (res.len + 1), ∀ d : ℕ, d ≤ n →
      IsChernWeilFormOn (res.bundle i) (hm i) d (cf i d)) ∧
    IsParityChernProduct false (res.len + 1) cf cEven ∧
    IsParityChernProduct true (res.len + 1) cf cOdd ∧
    IsGradedChernProduct cOdd cS cEven

/-- A finite smooth partition of unity on `X` subordinate to holomorphic atlas charts. -/
structure SmoothChartPartitionOfUnity (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] where
  count : ℕ
  weight : Fin count → X → ℝ
  chart : Fin count → OpenPartialHomeomorph X (ComplexSpace n)
  chart_mem : ∀ a : Fin count, chart a ∈ atlas (ComplexSpace n) X
  weight_smooth : ∀ a : Fin count,
    ContMDiff (modelReal n) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (weight a)
  weight_nonneg : ∀ a : Fin count, ∀ x : X, 0 ≤ weight a x
  weight_supp : ∀ a : Fin count, tsupport (weight a) ⊆ (chart a).source
  weight_sum : ∀ x : X, ∑ a : Fin count, weight a x = 1

/-- Local Lebesgue domain in `ℝ^(2n)` of an open set `U ⊆ X` in chart `a`. -/
def SmoothChartPartitionOfUnity.localDomain {n : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (ComplexSpace n) X]
    (P : SmoothChartPartitionOfUnity n X) (a : Fin P.count) (U : Set X) :
    Set (Fin (2 * n) → ℝ) :=
  complexToReal n '' ((P.chart a) '' (U ∩ (P.chart a).source))

/-- Weighted local coordinate density of a top `2n`-form `ω` in chart `a` with respect to
the canonical complex orientation. -/
noncomputable def SmoothChartPartitionOfUnity.localDensity {n : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (ComplexSpace n) X] {U : Set X}
    (P : SmoothChartPartitionOfUnity n X) (a : Fin P.count)
    (ω : SmoothFormOn n X U (2 * n)) (x : Fin (2 * n) → ℝ) : ℂ :=
  let u : ComplexSpace n := realToComplex n x
  (P.weight a ((P.chart a).symm u) : ℂ) *
    pullFormToModel n X (P.chart a) ω.toFun u (stdComplexFrame n)

/-- A top form `ω` on `U ⊆ X` is integrable on `U` with respect to the canonical complex
orientation if it is Lebesgue-integrable in every smooth chart partition of unity. -/
def IsIntegrableTopForm (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (U : Set X)
    (ω : SmoothFormOn n X U (2 * n)) : Prop :=
  (∃ P : SmoothChartPartitionOfUnity n X,
    ∀ a : Fin P.count,
      MeasureTheory.Integrable (P.localDensity a ω)
        (MeasureTheory.volume.restrict (P.localDomain a U))) ∧
  ∀ P : SmoothChartPartitionOfUnity n X, ∀ a : Fin P.count,
    MeasureTheory.Integrable (P.localDensity a ω)
      (MeasureTheory.volume.restrict (P.localDomain a U))

/-- The top form `ω` is integrable on `U ⊆ X` and its integral over `U` equals `val`. -/
def HasTopFormIntegral (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] (U : Set X)
    (ω : SmoothFormOn n X U (2 * n)) (val : ℂ) : Prop :=
  IsIntegrableTopForm n X U ω ∧
  ∀ P : SmoothChartPartitionOfUnity n X,
    (∑ a : Fin P.count,
      ∫ x in P.localDomain a U, P.localDensity a ω x) = val

/-- The cohomological cup-product pairing `[β] · [α]` on `[X]` equals `val` (well-defined
across all de Rham representatives of `[β] ∈ H^{2k}(X)` and `[α] ∈ H^{2(n-k)}(X)`). -/
def IsCupPairingTop (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (ComplexSpace n) X] {k : ℕ} (hk : k ≤ n)
    (β : SmoothForm n X (2 * k)) (α : SmoothForm n X (2 * (n - k))) (val : ℂ) : Prop :=
  ∀ (β' : SmoothForm n X (2 * k)) (α' : SmoothForm n X (2 * (n - k)))
    (η : SmoothForm n X (2 * n)),
    AreCohomologous β' β → AreCohomologous α' α →
    IsWedgeFormOn Set.univ
      ((Nat.mul_add 2 k (n - k)).symm.trans (congrArg (2 * ·) (Nat.add_sub_of_le hk)))
      β' α' η →
    HasTopFormIntegral n X Set.univ η val

/-- MathOverflow 291893: For every compact projective complex manifold `X` of complex
dimension `n`, holomorphic Hermitian vector bundle `(E, h)` over `X`, coherent subsheaf
`S` of `E` restricting to a holomorphic vector subbundle `Sreg` outside a closed complex
subvariety `Y` of complex codimension at least `2`, degree `k ≤ n`, closed smooth
`(n - k, n - k)`-form `α` on `X`, and inherited Chern-Weil form `c_k` of `Sreg` on
`X \ Y`, the wedge product `c_k ∧ α` is integrable on `X \ Y` and its integral over
`X \ Y` agrees with `[c_k(S)] · [α]` defined from a finite locally free resolution of `S`
and the cup product. -/
theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [CompactSpace X]
      [ChartedSpace (ComplexSpace n) X] [IsManifold (modelComplex n) (⊤ : ℕ∞) X],
      IsProjectiveComplexManifold n X →
      ∀ (r : ℕ) (E : HolomorphicVectorBundle n X Set.univ r)
        (h : SmoothHermitianMetric E)
        (S : AnalyticSubsheaf E),
        S.IsCoherent →
        ∀ (Y : Set X),
          IsClosedSubvarietyCodimAtLeastTwo n X Y →
          ∀ (q : ℕ) (Sreg : HolomorphicSubbundleOn E (Set.univ \ Y) q),
            S.RestrictsToSubbundle (Set.univ \ Y) Sreg →
            ∀ (k : ℕ) (hk : k ≤ n)
              (cw : SmoothFormOn n X (Set.univ \ Y) (2 * k)),
              IsInheritedChernWeilFormOn E h (Set.univ \ Y) Sreg k cw →
              ∀ (α : SmoothForm n X (2 * (n - k))),
                α.IsClosed →
                α.IsBidegree (n - k) (n - k) →
                ∀ (ω : SmoothFormOn n X (Set.univ \ Y) (2 * n)),
                  IsWedgeFormOn (Set.univ \ Y)
                    ((Nat.mul_add 2 k (n - k)).symm.trans
                      (congrArg (2 * ·) (Nat.add_sub_of_le hk)))
                    cw (α.restrict (Set.univ \ Y) (Set.subset_univ (Set.univ \ Y))) ω →
                  IsIntegrableTopForm n X (Set.univ \ Y) ω ∧
                  ∀ (res : FiniteLocallyFreeResolution S)
                    (cS : ∀ d : ℕ, SmoothForm n X (2 * d))
                    (val : ℂ),
                    res.HasChernClasses cS →
                    IsCupPairingTop n X hk (cS k) α val →
                    HasTopFormIntegral n X (Set.univ \ Y) ω val := by
  sorry

end OMA.S_mo_291893
