import Mathlib

namespace OMA.S_mo_131433

/-!
# Mixed Hodge Polynomial vs. Logarithmic Hodge Polynomial (MO 131433)

Let `X` be a smooth projective algebraic variety over a field of characteristic zero
(here over `ℂ`), and let `U = X \ D` be the complement of a simple normal crossings
divisor `D ⊂ X`. For each degree `k`, Deligne's mixed Hodge structure on `H^k(U, ℂ)`
is computed by the hypercohomology `ℍ^k(X, Ω_X^•(log D))` of the logarithmic de Rham
complex equipped with the shifted weight filtration `W_m H^k(U) = Im(ℍ^k(W_{m-k} Ω^•(log D)))`
and the Hodge filtration `F^p H^k(U) = Im(ℍ^k(σ_{≥ p} Ω^•(log D)))`. Its Hodge numbers are
`h^{p, q}[H^k(U)] = dim_ℂ Gr_F^p Gr_{p+q}^W H^k(U, ℂ)`.

MO 131433 asks whether the mixed Hodge polynomial
`H(u, v) = ∑_{p, q, k ≥ 0} (-1)^k h^{p, q}[H^k(U)] u^p v^q`
equals the logarithmic Hodge polynomial
`L(u, v) = ∑_{k ≥ 0} (-1)^k ∑_{p + q = k} dim_ℂ H^q(X, Ω_X^p(log D)) u^p v^q`.
-/

/-- Homogeneous coordinate ring `ℂ[X_0, ..., X_N]` of projective space `ℙ^N_ℂ`. -/
abbrev HomogPoly (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) ℂ

/-- Degree-0 homogeneous rational functions on `X = V_+(I) ⊂ ℙ^N_ℂ`. -/
def funcFieldSet {N : ℕ} (I : Ideal (HomogPoly N)) [I.IsPrime] :
    Set (FractionRing (HomogPoly N ⧸ I)) :=
  { q | ∃ (m : ℕ) (f h : HomogPoly N),
      f.IsHomogeneous m ∧ h.IsHomogeneous m ∧ h ∉ I ∧
      q = algebraMap (HomogPoly N ⧸ I) (FractionRing (HomogPoly N ⧸ I))
            (Ideal.Quotient.mk I f) /
          algebraMap (HomogPoly N ⧸ I) (FractionRing (HomogPoly N ⧸ I))
            (Ideal.Quotient.mk I h) }

/-- The function field `K(X)` of an irreducible projective variety `X = V_+(I) ⊂ ℙ^N_ℂ`,
as an intermediate field of `Frac(ℂ[X_0, ..., X_N] / I)`. -/
noncomputable def funcFieldSub {N : ℕ} (I : Ideal (HomogPoly N)) [I.IsPrime] :
    IntermediateField ℂ (FractionRing (HomogPoly N ⧸ I)) :=
  IntermediateField.adjoin ℂ (funcFieldSet I)

/-- Opaque-to-unfolding wrapper around `funcFieldSub I` for fast typeclass synthesis. -/
def FuncField {N : ℕ} (I : Ideal (HomogPoly N)) [I.IsPrime] : Type :=
  ↥(funcFieldSub I)

noncomputable instance {N : ℕ} (I : Ideal (HomogPoly N)) [I.IsPrime] :
    Field (FuncField I) :=
  inferInstanceAs (Field ↥(funcFieldSub I))

noncomputable instance {N : ℕ} (I : Ideal (HomogPoly N)) [I.IsPrime] :
    Algebra ℂ (FuncField I) :=
  inferInstanceAs (Algebra ℂ ↥(funcFieldSub I))

/-- Embedding of `FuncField I` into `Frac(ℂ[X_0, ..., X_N] / I)`. -/
def funcFieldVal {N : ℕ} {I : Ideal (HomogPoly N)} [I.IsPrime] (q : FuncField I) :
    FractionRing (HomogPoly N ⧸ I) :=
  q.1

/-- Degree-0 homogeneous fractions with denominator a power of `g` of degree `e`. -/
def coordRingSet {N : ℕ} (I : Ideal (HomogPoly N)) [I.IsPrime]
    (g : HomogPoly N) (e : ℕ) : Set (FuncField I) :=
  { q | ∃ (m : ℕ) (f : HomogPoly N),
      f.IsHomogeneous (m * e) ∧
      funcFieldVal q =
        algebraMap (HomogPoly N ⧸ I) (FractionRing (HomogPoly N ⧸ I))
          (Ideal.Quotient.mk I f) /
        algebraMap (HomogPoly N ⧸ I) (FractionRing (HomogPoly N ⧸ I))
          (Ideal.Quotient.mk I (g ^ m)) }

/-- Coordinate ring `𝒪_X(X ∩ D_+(g))` of a principal affine open subset of `X = V_+(I)`. -/
noncomputable def coordRing {N : ℕ} (I : Ideal (HomogPoly N)) [I.IsPrime]
    (g : HomogPoly N) (e : ℕ) : Subalgebra ℂ (FuncField I) :=
  Algebra.adjoin ℂ (coordRingSet I g e)

/-- Rational `p`-forms on a field extension `K / ℂ`, as `K`-alternating maps on `Der_ℂ(K, K)`. -/
abbrev RationalForm (K : Type*) [Field K] [Algebra ℂ K] (p : ℕ) : Type _ :=
  AlternatingMap K (Derivation ℂ K K) K (Fin p)

/-- Constant rational `0`-form corresponding to `c ∈ K`. -/
noncomputable def constForm {K : Type*} [Field K] [Algebra ℂ K] (c : K) : RationalForm K 0 :=
  AlternatingMap.constOfIsEmpty K (Derivation ℂ K K) (Fin 0) c

/-- Wedge product `α ∧ β` of rational forms via the shuffle coproduct. -/
noncomputable def wedge {K : Type*} [Field K] [Algebra ℂ K] {p q : ℕ}
    (α : RationalForm K p) (β : RationalForm K q) : RationalForm K (p + q) :=
  ((LinearMap.mul' K K).compAlternatingMap (α.domCoprod β)).domDomCongr finSumFinEquiv

/-- Underlying function of the Lie bracket `[V, W](f) = V(W(f)) - W(V(f))` of derivations. -/
def lieBracketFun {K : Type*} [Field K] [Algebra ℂ K]
    (V W : Derivation ℂ K K) (f : K) : K :=
  V (W f) - W (V f)

/-- Lie bracket `[V, W]` of two `ℂ`-derivations of `K`. -/
noncomputable def lieBracket {K : Type*} [Field K] [Algebra ℂ K]
    (V W : Derivation ℂ K K) : Derivation ℂ K K :=
  open Classical in
  if h : ∃ D : Derivation ℂ K K, ⇑D = lieBracketFun V W then
    Classical.choose h
  else 0

/-- Cartan formula for the exterior derivative `dω` of a rational `p`-form `ω`. -/
noncomputable def extDerivFun {K : Type*} [Field K] [Algebra ℂ K] :
    ∀ {p : ℕ}, RationalForm K p → (Fin (p + 1) → Derivation ℂ K K) → K
  | 0, ω, V => V 0 (ω Fin.elim0)
  | p' + 1, ω, V =>
      (∑ i : Fin (p' + 2),
        ((-1 : K) ^ (i : ℕ)) * V i (ω (fun k => V (i.succAbove k)))) +
      (∑ i : Fin (p' + 2), ∑ j' : Fin (p' + 1),
        if (i : ℕ) ≤ (j' : ℕ) then
          ((-1 : K) ^ ((i : ℕ) + (j' : ℕ) + 1)) *
            ω (Fin.cons (lieBracket (V i) (V (i.succAbove j')))
                (fun k => V (i.succAbove (j'.succAbove k))))
        else 0)

/-- The exterior derivative `d : Ω^p_{K/ℂ} →ₗ[ℂ] Ω^{p+1}_{K/ℂ}` defined by Cartan's formula. -/
noncomputable def extDerivLM {K : Type*} [Field K] [Algebra ℂ K] (p : ℕ) :
    RationalForm K p →ₗ[ℂ] RationalForm K (p + 1) :=
  open Classical in
  if h : ∃ L : RationalForm K p →ₗ[ℂ] RationalForm K (p + 1),
      ∀ ω V, L ω V = extDerivFun ω V then
    Classical.choose h
  else 0

/-- Wedge product `df_0 ∧ ⋯ ∧ df_{p-1}` of differentials of elements of `K`. -/
noncomputable def wedgeList {K : Type*} [Field K] [Algebra ℂ K] :
    ∀ {p : ℕ}, (Fin p → K) → RationalForm K p
  | 0, _ => constForm 1
  | _ + 1, f =>
      wedge (wedgeList (fun i => f i.castSucc))
        (extDerivLM 0 (constForm (f (Fin.last _))))

/-- Regular `p`-forms `Ω^p_X(X ∩ D_+(g))` as a `ℂ`-submodule of `Ω^p_{K(X)/ℂ}`
(spanned over `𝒪_X(X ∩ D_+(g))` by wedge products `df_0 ∧ ⋯ ∧ df_{p-1}`). -/
noncomputable def regularForms {N : ℕ} (I : Ideal (HomogPoly N)) [I.IsPrime]
    (g : HomogPoly N) (e p : ℕ) : Submodule ℂ (RationalForm (FuncField I) p) :=
  Submodule.span ℂ
    { ω | ∃ (a : FuncField I) (f : Fin p → FuncField I),
        a ∈ coordRing I g e ∧ (∀ i, f i ∈ coordRing I g e) ∧ ω = a • wedgeList f }

/-- A smooth projective algebraic variety `X = V_+(I) ⊂ ℙ^N_ℂ` equipped with a finite
principal affine open cover and a simple normal crossings (SNC) divisor `D = ⋃_c D_c`. -/
structure SmoothProjLogPair where
  ambientDim : ℕ
  dim : ℕ
  dim_le : dim ≤ ambientDim
  ideal : Ideal (HomogPoly ambientDim)
  ideal_homog : ∀ f ∈ ideal, ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ ideal
  ideal_prime : ideal.IsPrime
  nonempty : ∃ i : Fin (ambientDim + 1), MvPolynomial.X i ∉ ideal
  smooth_jacobian : ∀ x : Fin (ambientDim + 1) → ℂ,
    x ≠ 0 → (∀ f ∈ ideal, MvPolynomial.eval x f = 0) →
    Module.finrank ℂ
      (Submodule.span ℂ
        { v : Fin (ambientDim + 1) → ℂ |
          ∃ f ∈ ideal, v = fun j => MvPolynomial.eval x (MvPolynomial.pderiv j f) }) =
      ambientDim - dim
  trdeg_der : @Module.finrank (@FuncField ambientDim ideal ideal_prime)
    (Derivation ℂ (@FuncField ambientDim ideal ideal_prime)
      (@FuncField ambientDim ideal ideal_prime))
    _ _ _ = dim
  numCharts : ℕ
  numCharts_pos : 0 < numCharts
  chartPoly : Fin numCharts → HomogPoly ambientDim
  chartDeg : Fin numCharts → ℕ
  chartDeg_pos : ∀ α, 0 < chartDeg α
  chartPoly_homog : ∀ α, (chartPoly α).IsHomogeneous (chartDeg α)
  chartPoly_not_mem : ∀ α, chartPoly α ∉ ideal
  cover_radical : ∀ i : Fin (ambientDim + 1),
    MvPolynomial.X i ∈ (ideal ⊔ Ideal.span (Set.range chartPoly)).radical
  chartCoords : Fin numCharts → Fin dim → @FuncField ambientDim ideal ideal_prime
  chartCoords_mem : ∀ α j,
    chartCoords α j ∈ @coordRing ambientDim ideal ideal_prime (chartPoly α) (chartDeg α)
  chartCoords_indep : ∀ α : Fin numCharts,
    @LinearIndependent (Fin dim) (@FuncField ambientDim ideal ideal_prime)
      (RationalForm (@FuncField ambientDim ideal ideal_prime) 1)
      (fun j => extDerivLM 0 (constForm (chartCoords α j))) _ _ _
  chartCoords_span : ∀ α : Fin numCharts,
    Submodule.span ℂ
      { ω : RationalForm (@FuncField ambientDim ideal ideal_prime) 1 |
        ∃ (a : @FuncField ambientDim ideal ideal_prime) (j : Fin dim),
          a ∈ @coordRing ambientDim ideal ideal_prime (chartPoly α) (chartDeg α) ∧
          ω = a • extDerivLM 0 (constForm (chartCoords α j)) } =
      @regularForms ambientDim ideal ideal_prime (chartPoly α) (chartDeg α) 1
  numComponents : ℕ
  compEq : Fin numComponents → Fin numCharts → @FuncField ambientDim ideal ideal_prime
  compEq_mem : ∀ c α,
    compEq c α ∈ @coordRing ambientDim ideal ideal_prime (chartPoly α) (chartDeg α)
  compEq_ne_zero : ∀ c α, compEq c α ≠ 0
  compEq_compat : ∀ c α β,
    compEq c α / compEq c β ∈
      @coordRing ambientDim ideal ideal_prime
        (chartPoly α * chartPoly β) (chartDeg α + chartDeg β) ∧
    compEq c β / compEq c α ∈
      @coordRing ambientDim ideal ideal_prime
        (chartPoly α * chartPoly β) (chartDeg α + chartDeg β)
  compEq_snc : ∀ α : Fin numCharts,
    ∃ idx : Fin numComponents → Option (Fin dim),
      (∀ c, idx c = none →
        (compEq c α)⁻¹ ∈
          @coordRing ambientDim ideal ideal_prime (chartPoly α) (chartDeg α)) ∧
      (∀ c j, idx c = some j →
        ∃ u : @FuncField ambientDim ideal ideal_prime,
          u ∈ @coordRing ambientDim ideal ideal_prime (chartPoly α) (chartDeg α) ∧
          u⁻¹ ∈ @coordRing ambientDim ideal ideal_prime (chartPoly α) (chartDeg α) ∧
          compEq c α = u * chartCoords α j) ∧
      (∀ c₁ c₂ j, idx c₁ = some j → idx c₂ = some j → c₁ = c₂)

instance (P : SmoothProjLogPair) : P.ideal.IsPrime := P.ideal_prime

/-- Strictly increasing `(q + 1)`-tuples of chart indices for ordered Čech cochains. -/
abbrev OrderedTuple (M q : ℕ) : Type :=
  { α : Fin (q + 1) → Fin M // StrictMono α }

/-- Product of chart polynomials on a Čech overlap `U_{α_0} ∩ ⋯ ∩ U_{α_q}`. -/
noncomputable def overlapPoly (P : SmoothProjLogPair) {q : ℕ}
    (α : OrderedTuple P.numCharts q) : HomogPoly P.ambientDim :=
  ∏ j : Fin (q + 1), P.chartPoly (α.1 j)

/-- Degree of the overlap polynomial on `U_{α_0} ∩ ⋯ ∩ U_{α_q}`. -/
def overlapDeg (P : SmoothProjLogPair) {q : ℕ} (α : OrderedTuple P.numCharts q) : ℕ :=
  ∑ j : Fin (q + 1), P.chartDeg (α.1 j)

/-- Local defining equation of the reduced SNC divisor `D` on the overlap `U_α`. -/
noncomputable def overlapDivEq (P : SmoothProjLogPair) {q : ℕ}
    (α : OrderedTuple P.numCharts q) : FuncField P.ideal :=
  ∏ c : Fin P.numComponents, P.compEq c (α.1 0)

/-- `ℂ`-linear scalar multiplication by `f ∈ K` on rational `p`-forms. -/
noncomputable def mulFormLM {K : Type*} [Field K] [Algebra ℂ K] (p : ℕ) (f : K) :
    RationalForm K p →ₗ[ℂ] RationalForm K p :=
  { toFun := fun ω => f • ω
    map_add' := fun ω₁ ω₂ => smul_add f ω₁ ω₂
    map_smul' := fun c ω => smul_comm f c ω }

/-- Logarithmic `p`-forms `Ω^p_X(log D)(U_α)`: rational `p`-forms `ω` with `f_α ω ∈ Ω^p(U_α)`
and `f_α dω ∈ Ω^{p+1}(U_α)` (Deligne, Hodge II §3.1.2; Saito). -/
noncomputable def logForms (P : SmoothProjLogPair) (p : ℕ) {q : ℕ}
    (α : OrderedTuple P.numCharts q) :
    Submodule ℂ (RationalForm (FuncField P.ideal) p) :=
  (regularForms P.ideal (overlapPoly P α) (overlapDeg P α) p).comap
      (mulFormLM p (overlapDivEq P α)) ⊓
  (regularForms P.ideal (overlapPoly P α) (overlapDeg P α) (p + 1)).comap
      ((mulFormLM (p + 1) (overlapDivEq P α)).comp (extDerivLM p))

/-- Deligne's weight filtration `W_r Ω^p_X(log D)(U_α)` (Deligne, Hodge II (3.1.5)):
`0` for `r < 0`, `Ω^p_X(U_α)` for `r = 0`, `Ω^{p-r}_X(U_α) ∧ Ω^r_X(log D)(U_α)` for `0 < r < p`,
and `Ω^p_X(log D)(U_α)` for `r ≥ p`. -/
noncomputable def weightForms (P : SmoothProjLogPair) (r : ℤ) (p : ℕ) {q : ℕ}
    (α : OrderedTuple P.numCharts q) :
    Submodule ℂ (RationalForm (FuncField P.ideal) p) :=
  if r < 0 then ⊥
  else if r = 0 then
    regularForms P.ideal (overlapPoly P α) (overlapDeg P α) p
  else if (p : ℤ) ≤ r then
    logForms P p α
  else
    Submodule.span ℂ
      { ω | ∃ (h : (p - r.toNat) + r.toNat = p)
          (η₁ : RationalForm (FuncField P.ideal) (p - r.toNat))
          (η₂ : RationalForm (FuncField P.ideal) r.toNat),
          η₁ ∈ regularForms P.ideal (overlapPoly P α) (overlapDeg P α) (p - r.toNat) ∧
          η₂ ∈ logForms P r.toNat α ∧
          ω = (wedge η₁ η₂).domDomCongr (finCongr h) }

/-- Ambient space of ordered Čech `q`-cochains with values in rational `p`-forms. -/
abbrev CechAmb (P : SmoothProjLogPair) (p q : ℕ) : Type _ :=
  OrderedTuple P.numCharts q → RationalForm (FuncField P.ideal) p

/-- Ordered Čech differential `δ^q : CechAmb p q →ₗ[ℂ] CechAmb p (q + 1)`. -/
noncomputable def cechDiff (P : SmoothProjLogPair) (p q : ℕ) :
    CechAmb P p q →ₗ[ℂ] CechAmb P p (q + 1) :=
  LinearMap.pi fun α =>
    ∑ j : Fin (q + 2),
      ((-1 : ℂ) ^ (j : ℕ)) •
        LinearMap.proj (R := ℂ) (φ := fun _ : OrderedTuple P.numCharts q =>
          RationalForm (FuncField P.ideal) p)
          ⟨α.1 ∘ j.succAbove, α.2.comp (Fin.strictMono_succAbove j)⟩

/-- Componentwise exterior derivative `d : CechAmb p q →ₗ[ℂ] CechAmb (p + 1) q`. -/
noncomputable def dRDiff (P : SmoothProjLogPair) (p q : ℕ) :
    CechAmb P p q →ₗ[ℂ] CechAmb P (p + 1) q :=
  LinearMap.pi fun α =>
    (extDerivLM p).comp
      (LinearMap.proj (R := ℂ) (φ := fun _ : OrderedTuple P.numCharts q =>
        RationalForm (FuncField P.ideal) p) α)

/-- Čech `q`-cochains of `Ω^p_X(log D)`. -/
noncomputable def logCochains (P : SmoothProjLogPair) (p q : ℕ) :
    Submodule ℂ (CechAmb P p q) :=
  ⨅ α : OrderedTuple P.numCharts q,
    (logForms P p α).comap
      (LinearMap.proj (R := ℂ) (φ := fun _ : OrderedTuple P.numCharts q =>
        RationalForm (FuncField P.ideal) p) α)

/-- Čech `q`-coboundaries of `Ω^p_X(log D)`. -/
noncomputable def logCoboundaries (P : SmoothProjLogPair) (p : ℕ) :
    ∀ q : ℕ, Submodule ℂ (CechAmb P p q)
  | 0 => ⊥
  | q' + 1 => (logCochains P p q').map (cechDiff P p q')

/-- Čech `q`-cochains of `W_r Ω^p_X(log D)`. -/
noncomputable def weightCochains (P : SmoothProjLogPair) (r : ℤ) (p q : ℕ) :
    Submodule ℂ (CechAmb P p q) :=
  ⨅ α : OrderedTuple P.numCharts q,
    (weightForms P r p α).comap
      (LinearMap.proj (R := ℂ) (φ := fun _ : OrderedTuple P.numCharts q =>
        RationalForm (FuncField P.ideal) p) α)

/-- Quotient of a `ℂ`-submodule `Z` by `B ∩ Z`. -/
abbrev SubQuot {V : Type*} [AddCommGroup V] [Module ℂ V] (Z B : Submodule ℂ V) : Type _ :=
  ↥Z ⧸ (B.comap Z.subtype)

/-- Canonical quotient map `Z →ₗ[ℂ] SubQuot Z B`. -/
def subQuotMk {V : Type*} [AddCommGroup V] [Module ℂ V] (Z B : Submodule ℂ V) :
    Z →ₗ[ℂ] SubQuot Z B :=
  Submodule.mkQ (B.comap Z.subtype)

/-- Sheaf cohomology `H^q(X, Ω^p_X(log D))` via ordered Čech cohomology. -/
noncomputable abbrev LogSheafCoh (P : SmoothProjLogPair) (p q : ℕ) : Type _ :=
  SubQuot (logCochains P p q ⊓ LinearMap.ker (cechDiff P p q)) (logCoboundaries P p q)

/-- Dimension `dim_ℂ H^q(X, Ω^p_X(log D))`. -/
noncomputable def logHodgeNumber (P : SmoothProjLogPair) (p q : ℕ) : ℕ :=
  Module.finrank ℂ (LogSheafCoh P p q)

/-- Ambient total `k`-cochain space `∏_{p=0}^k CechAmb p (k - p)`. -/
abbrev TotAmb (P : SmoothProjLogPair) (k : ℕ) : Type _ :=
  ∀ p : Fin (k + 1), CechAmb P (p : ℕ) (k - (p : ℕ))

/-- Transport of Čech cochains along equalities of bidegrees. -/
noncomputable def cechAmbCongr {P : SmoothProjLogPair} {p₁ p₂ q₁ q₂ : ℕ}
    (hp : p₁ = p₂) (hq : q₁ = q₂) :
    CechAmb P p₁ q₁ →ₗ[ℂ] CechAmb P p₂ q₂ :=
  hp ▸ hq ▸ LinearMap.id

/-- Total Čech–de Rham differential `D^k = δ + (-1)^q d : TotAmb k →ₗ[ℂ] TotAmb (k + 1)`. -/
noncomputable def totDiff (P : SmoothProjLogPair) (k : ℕ) :
    TotAmb P k →ₗ[ℂ] TotAmb P (k + 1) :=
  LinearMap.pi fun i =>
    (if h : (i : ℕ) ≤ k then
      let p : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le h⟩
      let hq : k - (p : ℕ) + 1 = k + 1 - (i : ℕ) := (Nat.sub_add_comm h).symm
      (cechAmbCongr rfl hq).comp ((cechDiff P (p : ℕ) (k - (p : ℕ))).comp
        (LinearMap.proj (R := ℂ) (φ := fun j : Fin (k + 1) =>
          CechAmb P (j : ℕ) (k - (j : ℕ))) p))
    else 0) +
    (if h : 0 < (i : ℕ) then
      let p : Fin (k + 1) :=
        ⟨(i : ℕ) - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h Nat.one_pos) (Nat.le_of_lt_succ i.isLt)⟩
      let hp : (p : ℕ) + 1 = (i : ℕ) := Nat.sub_add_cancel h
      let hq : k - (p : ℕ) = k + 1 - (i : ℕ) := Nat.sub_sub_right k h
      ((-1 : ℂ) ^ (k + 1 - (i : ℕ))) •
        ((cechAmbCongr hp hq).comp ((dRDiff P (p : ℕ) (k - (p : ℕ))).comp
          (LinearMap.proj (R := ℂ) (φ := fun j : Fin (k + 1) =>
            CechAmb P (j : ℕ) (k - (j : ℕ))) p)))
    else 0)

/-- Total `k`-cochains of `Ω^•_X(log D)`. -/
noncomputable def totLogCochains (P : SmoothProjLogPair) (k : ℕ) :
    Submodule ℂ (TotAmb P k) :=
  ⨅ p : Fin (k + 1),
    (logCochains P (p : ℕ) (k - (p : ℕ))).comap
      (LinearMap.proj (R := ℂ) (φ := fun j : Fin (k + 1) =>
        CechAmb P (j : ℕ) (k - (j : ℕ))) p)

/-- Total `k`-cocycles of `Ω^•_X(log D)`. -/
noncomputable def totLogZ (P : SmoothProjLogPair) (k : ℕ) :
    Submodule ℂ (TotAmb P k) :=
  totLogCochains P k ⊓ LinearMap.ker (totDiff P k)

/-- Total `k`-coboundaries of `Ω^•_X(log D)`. -/
noncomputable def totLogB (P : SmoothProjLogPair) :
    ∀ k : ℕ, Submodule ℂ (TotAmb P k)
  | 0 => ⊥
  | k' + 1 => (totLogCochains P k').map (totDiff P k')

/-- Hypercohomology `H^k(U, ℂ) ≅ ℍ^k(X, Ω^•_X(log D))`. -/
noncomputable abbrev HyperCoh (P : SmoothProjLogPair) (k : ℕ) : Type _ :=
  SubQuot (totLogZ P k) (totLogB P k)

/-- Quotient map from total `k`-cocycles to `ℍ^k(X, Ω^•_X(log D))`. -/
noncomputable def hyperCohMk (P : SmoothProjLogPair) (k : ℕ) :
    totLogZ P k →ₗ[ℂ] HyperCoh P k :=
  subQuotMk (totLogZ P k) (totLogB P k)

/-- Hodge filtration `F^p H^k(U, ℂ)` induced by stupid truncation `σ_{≥ p} Ω^•_X(log D)`. -/
noncomputable def hodgeFiltration (P : SmoothProjLogPair) (k p : ℕ) :
    Submodule ℂ (HyperCoh P k) :=
  (((totLogZ P k ⊓
      ⨅ i : Fin (k + 1),
        if (i : ℕ) < p then
          LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun j : Fin (k + 1) =>
            CechAmb P (j : ℕ) (k - (j : ℕ))) i)
        else ⊤).comap (totLogZ P k).subtype)).map (hyperCohMk P k)

/-- Deligne's shifted weight filtration `W_m H^k(U, ℂ) = Im(ℍ^k(W_{m-k} Ω^•_X(log D)))`. -/
noncomputable def weightFiltration (P : SmoothProjLogPair) (k : ℕ) (m : ℤ) :
    Submodule ℂ (HyperCoh P k) :=
  (((⨅ i : Fin (k + 1),
      (weightCochains P (m - (k : ℤ)) (i : ℕ) (k - (i : ℕ))).comap
        (LinearMap.proj (R := ℂ) (φ := fun j : Fin (k + 1) =>
          CechAmb P (j : ℕ) (k - (j : ℕ))) i)) ⊓
      LinearMap.ker (totDiff P k)).comap (totLogZ P k).subtype).map (hyperCohMk P k)

/-- Mixed Hodge number `h^{p, q}[H^k(U)] = dim_ℂ Gr_F^p Gr_{p+q}^W H^k(U, ℂ)`. -/
noncomputable def mixedHodgeNumber (P : SmoothProjLogPair) (k p q : ℕ) : ℕ :=
  let m : ℤ := (p : ℤ) + (q : ℤ)
  let num := hodgeFiltration P k p ⊓ weightFiltration P k m
  let den := (hodgeFiltration P k (p + 1) ⊓ weightFiltration P k m) ⊔
             (hodgeFiltration P k p ⊓ weightFiltration P k (m - 1))
  Module.finrank ℂ (SubQuot num den)

/-- The mixed Hodge polynomial `H(u, v) = ∑_{p, q, k ≥ 0} (-1)^k h^{p, q}[H^k(U)] u^p v^q`. -/
noncomputable def mixedHodgePoly (P : SmoothProjLogPair) : MvPolynomial (Fin 2) ℤ :=
  ∑ᶠ k : ℕ, ∑ᶠ p : ℕ, ∑ᶠ q : ℕ,
    ((-1 : ℤ) ^ k * (mixedHodgeNumber P k p q : ℤ)) •
      (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q)

/-- The logarithmic Hodge polynomial
`L(u, v) = ∑_{k ≥ 0} (-1)^k ∑_{p + q = k} dim_ℂ H^q(X, Ω_X^p(log D)) u^p v^q`. -/
noncomputable def logHodgePoly (P : SmoothProjLogPair) : MvPolynomial (Fin 2) ℤ :=
  ∑ᶠ k : ℕ, ∑ᶠ p : ℕ, ∑ᶠ q : ℕ,
    if p + q = k then
      ((-1 : ℤ) ^ k * (logHodgeNumber P p q : ℤ)) •
        (MvPolynomial.X 0 ^ p * MvPolynomial.X 1 ^ q)
    else 0

/-- MO 131433: For every smooth projective algebraic variety `X` over `ℂ` and simple normal
crossings divisor `D ⊂ X` with complement `U = X \ D`, does the mixed Hodge polynomial
`H(u, v)` equal the logarithmic Hodge polynomial `L(u, v)`? -/
theorem main : ∀ P : SmoothProjLogPair, mixedHodgePoly P = logHodgePoly P := by
  sorry

end OMA.S_mo_131433
