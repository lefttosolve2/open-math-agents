import Mathlib

/-!
# Will the transgression formula for superconnections give back
# the transgression formula of connections?

Source: https://mathoverflow.net/questions/296120

For a smooth complex vector bundle `E` over a smooth manifold `X` equipped with two smooth
connections `∇₁` and `∇₂`, Chern-Weil theory defines a transgression form `tch(E, ∇₁, ∇₂)` by
integrating `tr((∇₂ - ∇₁) ∧ exp(-F_{∇_s}))` over `s ∈ [0, 1]` along `∇_s = (1 - s)∇₁ + s∇₂`, so
that `ch(E, ∇₁) - ch(E, ∇₂) = d(tch(E, ∇₁, ∇₂))` for `ch(E, ∇) = tr(exp(-∇²))`. Treating `E ⊕ E`
as a superbundle with diagonal connection `∇ = diag(∇₁, ∇₂)` and odd endomorphism
`D = [[0, id_E], [id_E, 0]]`, the Quillen superconnection `𝔸_t = ∇ + √t D` (`t > 0`) yields the
transgression integrand `α(t) = str((d𝔸_t/dt) exp(-𝔸_t²))` (Berline-Getzler-Vergne, *Heat Kernels
and Dirac Operators*, Chapter 9) satisfying `ch(∇₁) - ch(∇₂) = d(∫_0^∞ α(t) dt)`. This file
formalizes whether the two transgression forms always coincide.
-/

open scoped Manifold ContDiff Bundle

namespace OMA.S_mo_296120

/-- The model Euclidean space `ℝ^n` for an `n`-dimensional smooth manifold. -/
abbrev Model (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A complex-valued `k`-cochain on tangent spaces of `X`. -/
abbrev ScalarForm (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model n) X]
    (k : ℕ) : Type :=
  (x : X) → (Fin k → TangentSpace 𝓘(ℝ, Model n) x) → ℂ

/-- A graded complex differential form on `X`, indexed by form degree `k : ℕ`. -/
abbrev GradedForm (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model n) X] : Type :=
  (k : ℕ) → ScalarForm n X k

/-- An `End_ℂ(E)`-valued `k`-form on `X`. -/
abbrev EndForm (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model n) X]
    (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] (k : ℕ) : Type :=
  (x : X) → (Fin k → TangentSpace 𝓘(ℝ, Model n) x) → (E x →ₗ[ℂ] E x)

/-- Multilinearity over `ℝ` and skew-symmetry under `Perm (Fin k)` for an `End_ℂ(E)`-valued
`k`-form. -/
def IsAlternatingEndForm {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (η : EndForm n X E k) : Prop :=
  (∀ (x : X) (v : Fin k → TangentSpace 𝓘(ℝ, Model n) x) (i : Fin k),
    (∀ u₁ u₂, η x (Function.update v i (u₁ + u₂)) =
      η x (Function.update v i u₁) + η x (Function.update v i u₂)) ∧
    (∀ (c : ℝ) u, η x (Function.update v i (c • u)) =
      (c : ℂ) • η x (Function.update v i u))) ∧
  ∀ (x : X) (v : Fin k → TangentSpace 𝓘(ℝ, Model n) x) (σ : Equiv.Perm (Fin k)),
    η x (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) • η x v

/-- A smooth vector field on `X`. -/
abbrev VectorField (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model n) X]
    [IsManifold 𝓘(ℝ, Model n) ∞ X] : Type :=
  { V : (x : X) → TangentSpace 𝓘(ℝ, Model n) x //
    ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, Model n).tangent ∞
      (fun x : X => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, Model n) X)) }

/-- The Lie bracket relation `B = [V, W]` of smooth vector fields, characterized by
`B(g) = V(W(g)) - W(V(g))` on all smooth real-valued functions `g`. -/
def IsLieBracket {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    [IsManifold 𝓘(ℝ, Model n) ∞ X]
    (V W B : VectorField n X) : Prop :=
  ∀ g : X → ℝ, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) ∞ g → ∀ x : X,
    let bg : ℝ := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) g x (B.1 x)
    let vwg : ℝ := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ)
      (fun y => (show ℝ from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) g y (W.1 y))) x (V.1 x)
    let wvg : ℝ := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ)
      (fun y => (show ℝ from mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) g y (V.1 y))) x (W.1 x)
    bg = vwg - wvg

/-- A smooth `ℂ`-linear Koszul connection on a smooth complex vector bundle `E → X`. -/
structure Connection (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model n) X]
    [IsManifold 𝓘(ℝ, Model n) ∞ X]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : X → Type) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] where
  covDeriv :
    ContMDiffSection 𝓘(ℝ, Model n) F ∞ E → (x : X) →
      TangentSpace 𝓘(ℝ, Model n) x →ₗ[ℝ] E x
  smooth_covDeriv :
    ∀ (s : ContMDiffSection 𝓘(ℝ, Model n) F ∞ E) (V : VectorField n X),
      ∃ sV : ContMDiffSection 𝓘(ℝ, Model n) F ∞ E, ∀ x, sV x = covDeriv s x (V.1 x)
  map_add :
    ∀ (s₁ s₂ : ContMDiffSection 𝓘(ℝ, Model n) F ∞ E) (x : X)
      (v : TangentSpace 𝓘(ℝ, Model n) x),
      covDeriv (s₁ + s₂) x v = covDeriv s₁ x v + covDeriv s₂ x v
  leibniz :
    ∀ (f : X → ℂ), ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞ f →
      ∀ (s fs : ContMDiffSection 𝓘(ℝ, Model n) F ∞ E),
        (∀ y, fs y = f y • s y) →
        ∀ (x : X) (v : TangentSpace 𝓘(ℝ, Model n) x),
          covDeriv fs x v =
            let df : ℂ := mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) f x v
            df • s x + f x • covDeriv s x v

/-- The curvature `2`-form relation `R(V, W) s = ∇_V(∇_W s) - ∇_W(∇_V s) - ∇_{[V, W]} s` for a
covariant derivative operator `D`. -/
def IsCurvatureOf {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    [IsManifold 𝓘(ℝ, Model n) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (D : ContMDiffSection 𝓘(ℝ, Model n) F ∞ E → (x : X) →
      TangentSpace 𝓘(ℝ, Model n) x →ₗ[ℝ] E x)
    (R : EndForm n X E 2) : Prop :=
  IsAlternatingEndForm R ∧
  ∀ (V W B : VectorField n X) (s sV sW : ContMDiffSection 𝓘(ℝ, Model n) F ∞ E),
    IsLieBracket V W B →
    (∀ y, sV y = D s y (V.1 y)) →
    (∀ y, sW y = D s y (W.1 y)) →
    ∀ x : X, R x ![V.1 x, W.1 x] (s x) = D sW x (V.1 x) - D sV x (W.1 x) - D s x (B.1 x)

/-- The curvature `2`-form `F_∇ = ∇² ∈ Ω²(X, End(E))` of a connection `∇`. -/
noncomputable def curvatureForm {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    [IsManifold 𝓘(ℝ, Model n) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (conn : Connection n X F E) : EndForm n X E 2 :=
  open Classical in
  if h : ∃ R, IsCurvatureOf conn.covDeriv R then h.choose else 0

/-- The curvature `2`-form `F_{∇_s}` of the affine interpolation `∇_s = (1 - s)∇₁ + s∇₂`. -/
noncomputable def affineCurvatureForm {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Model n) X] [IsManifold 𝓘(ℝ, Model n) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (conn₁ conn₂ : Connection n X F E) (s : ℝ) : EndForm n X E 2 :=
  open Classical in
  if h : ∃ R, IsCurvatureOf (fun σ x => (1 - s) • conn₁.covDeriv σ x + s • conn₂.covDeriv σ x) R
  then h.choose else 0

/-- The connection-difference `1`-form `A = ∇₂ - ∇₁ ∈ Ω¹(X, End(E))`. -/
noncomputable def connDiffForm {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    [IsManifold 𝓘(ℝ, Model n) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (conn₁ conn₂ : Connection n X F E) : EndForm n X E 1 :=
  open Classical in
  if h : ∃ A : EndForm n X E 1, IsAlternatingEndForm A ∧
    ∀ (σ : ContMDiffSection 𝓘(ℝ, Model n) F ∞ E) (x : X)
      (v : TangentSpace 𝓘(ℝ, Model n) x),
      A x ![v] (σ x) = conn₂.covDeriv σ x v - conn₁.covDeriv σ x v
  then h.choose else 0

/-- Wedge product of `End_ℂ(E)`-valued differential forms, combining form alternation with
endomorphism composition. -/
noncomputable def endWedge {n p q : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (α : EndForm n X E p) (β : EndForm n X E q) : EndForm n X E (p + q) :=
  fun x v =>
    (((p.factorial * q.factorial : ℕ) : ℂ))⁻¹ •
      ∑ σ : Equiv.Perm (Fin (p + q)),
        (Equiv.Perm.sign σ : ℤ) •
          ((α x (fun i => v (σ (Fin.castAdd q i)))).comp
            (β x (fun j => v (σ (Fin.natAdd p j)))))

/-- Iterated wedge power `α^{∧ m} ∈ Ω^{p m}(X, End(E))`. -/
noncomputable def endWedgePow {n p : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (α : EndForm n X E p) : (m : ℕ) → EndForm n X E (p * m)
  | 0 => fun _ _ => LinearMap.id
  | m + 1 => endWedge (endWedgePow α m) α

/-- Fiberwise complex trace `tr : Ω^k(X, End(E)) → Ω^k(X; ℂ)`. -/
noncomputable def traceForm {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (α : EndForm n X E k) : ScalarForm n X k :=
  fun x v => LinearMap.trace ℂ (E x) (α x v)

/-- The standard Chern-Weil transgression form
`tch(E, ∇₁, ∇₂) = ∫_0^1 tr((∇₂ - ∇₁) ∧ exp(-F_{∇_s})) ds` satisfying
`ch(E, ∇₁) - ch(E, ∇₂) = d(tch(E, ∇₁, ∇₂))`. -/
noncomputable def chernWeilTransgression {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Model n) X] [IsManifold 𝓘(ℝ, Model n) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (conn₁ conn₂ : Connection n X F E) : GradedForm n X :=
  fun k x v =>
    if h : 1 + 2 * (k / 2) = k then
      ∫ s in (0 : ℝ)..1,
        ((-1 : ℂ) ^ (k / 2) / ((k / 2).factorial : ℂ)) *
          traceForm
            (endWedge (connDiffForm conn₁ conn₂)
              (endWedgePow (affineCurvatureForm conn₁ conn₂ s) (k / 2)))
            x (fun i => v (Fin.cast h i))
    else 0

/-- A `ℤ/2`-graded `End_ℂ(E ⊕ E)`-valued form on the superbundle `E ⊕ E`, indexed by form degree
`k : ℕ` and `2 × 2` block indices `i, j : Fin 2` (`0` even, `1` odd). -/
abbrev SuperEndForm (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model n) X]
    (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] : Type :=
  (k : ℕ) → Fin 2 → Fin 2 → EndForm n X E k

/-- Koszul-signed product in the superalgebra `Ω•(X, End(E ⊕ E))`: moving a block `(i, l)` of odd
bundle parity (`i ≠ l`) past a `q`-form multiplies by `(-1)^q`. -/
noncomputable def superMul {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (Φ Ψ : SuperEndForm n X E) : SuperEndForm n X E :=
  fun k i j x v =>
    ∑ p : Fin (k + 1),
      ∑ l : Fin 2,
        (if i = l then (1 : ℂ) else (-1 : ℂ) ^ (k - p.1)) •
          endWedge (Φ p.1 i l) (Ψ (k - p.1) l j) x
            (fun idx => v (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ p.2)) idx))

/-- Multiplicative identity in `Ω•(X, End(E ⊕ E))`. -/
def superOne {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] : SuperEndForm n X E
  | 0, i, j => if i = j then fun _ _ => LinearMap.id else 0
  | _ + 1, _, _ => 0

/-- Pointwise negation in `Ω•(X, End(E ⊕ E))`. -/
def superNeg {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (Φ : SuperEndForm n X E) : SuperEndForm n X E :=
  fun k i j => -Φ k i j

/-- Iterated product `Φ^m` in `Ω•(X, End(E ⊕ E))`. -/
noncomputable def superPow {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (Φ : SuperEndForm n X E) : ℕ → SuperEndForm n X E
  | 0 => superOne
  | m + 1 => superMul (superPow Φ m) Φ

/-- Supertrace `str(Φ) = tr(Φ₀₀) - tr(Φ₁₁)` on `Ω•(X, End(E ⊕ E))`. -/
noncomputable def superTrace {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (Φ : SuperEndForm n X E) : GradedForm n X :=
  fun k x v => traceForm (Φ k 0 0) x v - traceForm (Φ k 1 1) x v

/-- Time derivative `d𝔸_t/dt = (1 / (2 √t)) D` of the Quillen superconnection
`𝔸_t = diag(∇₁, ∇₂) + √t D` for `t > 0`, where `D = [[0, id_E], [id_E, 0]]`. -/
noncomputable def superConnDeriv {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    (t : ℝ) : SuperEndForm n X E
  | 0, i, j => if i ≠ j then fun _ _ => (((2 * Real.sqrt t : ℝ) : ℂ))⁻¹ • LinearMap.id else 0
  | _ + 1, _, _ => 0

/-- Curvature `𝔸_t² = t · id_{E ⊕ E} + √t [∇, D] + ∇² ∈ Ω•(X, End(E ⊕ E))` of the Quillen
superconnection `𝔸_t = diag(∇₁, ∇₂) + √t D` (`t > 0`) on `E ⊕ E`, with supercommutator
`[∇, D] = [[0, -(∇₂ - ∇₁)], [∇₂ - ∇₁, 0]]` and `∇² = diag(F_{∇₁}, F_{∇₂})`. -/
noncomputable def superCurvature {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
    [IsManifold 𝓘(ℝ, Model n) ∞ X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (conn₁ conn₂ : Connection n X F E) (t : ℝ) : SuperEndForm n X E
  | 0, i, j => if i = j then fun _ _ => (t : ℂ) • LinearMap.id else 0
  | 1, i, j =>
    if i = 0 ∧ j = 1 then fun x v => (-(Real.sqrt t : ℂ)) • connDiffForm conn₁ conn₂ x v
    else if i = 1 ∧ j = 0 then fun x v => (Real.sqrt t : ℂ) • connDiffForm conn₁ conn₂ x v
    else 0
  | 2, i, j =>
    if i = 0 ∧ j = 0 then curvatureForm conn₁
    else if i = 1 ∧ j = 1 then curvatureForm conn₂
    else 0
  | _ + 3, _, _ => 0

/-- The superconnection transgression integrand
`α(t) = str((d𝔸_t/dt) exp(-𝔸_t²)) = ∑_{m ≥ 0} (1 / m!) str((d𝔸_t/dt) (-𝔸_t²)^m)`
as in Berline-Getzler-Vergne, *Heat Kernels and Dirac Operators*, Chapter 9. -/
noncomputable def superTransgressionIntegrand {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Model n) X] [IsManifold 𝓘(ℝ, Model n) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (conn₁ conn₂ : Connection n X F E) (t : ℝ) : GradedForm n X :=
  fun k x v =>
    ∑' m : ℕ, ((m.factorial : ℂ))⁻¹ *
      superTrace
        (superMul (superConnDeriv t) (superPow (superNeg (superCurvature conn₁ conn₂ t)) m))
        k x v

/-- The superconnection transgression form `∫_0^∞ α(t) dt` satisfying
`ch(E, ∇₁) - ch(E, ∇₂) = d(∫_0^∞ α(t) dt)`. -/
noncomputable def superTransgression {n : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Model n) X] [IsManifold 𝓘(ℝ, Model n) ∞ X]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : X → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (conn₁ conn₂ : Connection n X F E) : GradedForm n X :=
  fun k x v => ∫ t in Set.Ioi (0 : ℝ), superTransgressionIntegrand conn₁ conn₂ t k x v

/-- Do the standard Chern-Weil transgression form `tch(E, ∇₁, ∇₂)` and the Quillen superconnection
transgression form `∫_0^∞ α(t) dt` always coincide for every pair of smooth connections `∇₁, ∇₂`
on a smooth finite-rank complex vector bundle `E` over a smooth manifold `X`? -/
theorem main :
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Model n) X] [IsManifold 𝓘(ℝ, Model n) ∞ X]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (E : X → Type) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, Model n)]
    (conn₁ conn₂ : Connection n X F E),
    chernWeilTransgression conn₁ conn₂ = superTransgression conn₁ conn₂ := by
  sorry

end OMA.S_mo_296120
