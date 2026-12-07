import Mathlib

/-!
# Space of algebraic maps and quotient under finite group action

Source: https://mathoverflow.net/questions/426154
Author: user127776

For a smooth quasi-projective complex variety `X` (with a projective closure `Xbar`, where `X` may
be assumed affine) and a projective complex variety `Y`, endow the set of morphisms `Mor(X, Y)`
with the topology of convergence with bounded degree: a sequence of morphisms `f_i` converges to `f`
iff `f_i` converges to `f` as continuous maps in `Hom_cont(X^an, Y^an)` with the compact-open
topology and there is a finite upper bound on the degree of the closures of the graphs of `f_i` in
`Xbar × Y`. Given a finite group `G` acting on `Y` with quotient variety `Y_G`, we obtain a natural
post-composition map `q : Mor(X, Y) → Mor(X, Y_G)`.

We formalize the first binary question of the post: is `q` an open map?
-/

namespace OMA.S_mo_426154

/-- Complex projective `n`-space `ℙ^n(ℂ)`. -/
abbrev ProjSpace (n : ℕ) : Type :=
  Projectivization ℂ (Fin (n + 1) → ℂ)

/-- Classical complex-analytic quotient topology on `ℙ^n(ℂ)` induced from `ℂ^{n+1} \ {0}`. -/
noncomputable instance instTopologicalSpaceProjSpace (n : ℕ) : TopologicalSpace (ProjSpace n) :=
  TopologicalSpace.coinduced
    (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) inferInstance

/-- Homogeneous vanishing of `F ∈ ℂ[X_0, …, X_n]` at a point `x ∈ ℙ^n(ℂ)`. -/
def homogVanishes {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ) (x : ProjSpace n) : Prop :=
  ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = x → MvPolynomial.eval v F = 0

/-- A subset `Z ⊆ ℙ^n(ℂ)` is Zariski-closed if it is the common zero locus of a set of homogeneous
polynomials. -/
def IsZariskiClosed {n : ℕ} (Z : Set (ProjSpace n)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin (n + 1)) ℂ),
    (∀ F ∈ S, ∃ d : ℕ, F.IsHomogeneous d) ∧
    Z = {x | ∀ F ∈ S, homogVanishes F x}

/-- Zariski closure of a subset `A ⊆ ℙ^n(ℂ)`. -/
def zariskiClosure {n : ℕ} (A : Set (ProjSpace n)) : Set (ProjSpace n) :=
  ⋂₀ {Z : Set (ProjSpace n) | IsZariskiClosed Z ∧ A ⊆ Z}

/-- `U` is Zariski-open in `Z ⊆ ℙ^n(ℂ)`. -/
def IsZariskiOpenIn {n : ℕ} (Z U : Set (ProjSpace n)) : Prop :=
  U ⊆ Z ∧ ∃ C : Set (ProjSpace n), IsZariskiClosed C ∧ U = Z \ C

/-- A subset `V ⊆ ℙ^n(ℂ)` is nonempty and Zariski-irreducible. -/
def IsZariskiIrreducible {n : ℕ} (V : Set (ProjSpace n)) : Prop :=
  V.Nonempty ∧
  ∀ C₁ C₂ : Set (ProjSpace n),
    IsZariskiClosed C₁ → IsZariskiClosed C₂ → V ⊆ C₁ ∪ C₂ → V ⊆ C₁ ∨ V ⊆ C₂

/-- A quasi-projective complex variety embedded in `ℙ^n(ℂ)`: a nonempty irreducible Zariski-open
subset of a Zariski-closed subset of `ℙ^n(ℂ)`. -/
def IsQuasiProjectiveVariety {n : ℕ} (X : Set (ProjSpace n)) : Prop :=
  (∃ Z : Set (ProjSpace n), IsZariskiClosed Z ∧ IsZariskiOpenIn Z X) ∧
  IsZariskiIrreducible X

/-- A projective complex variety embedded in `ℙ^n(ℂ)`: a nonempty irreducible Zariski-closed subset
of `ℙ^n(ℂ)`. -/
def IsProjectiveVariety {n : ℕ} (Y : Set (ProjSpace n)) : Prop :=
  IsZariskiClosed Y ∧ IsZariskiIrreducible Y

/-- `Xbar` is a projective closure of `X` in `ℙ^m(ℂ)`. -/
def IsProjectiveClosure {m : ℕ} (Xbar X : Set (ProjSpace m)) : Prop :=
  IsProjectiveVariety Xbar ∧ IsZariskiOpenIn Xbar X ∧ zariskiClosure X = Xbar

/-- Submodule of degree-`d` homogeneous forms in `ℂ[X_0, …, X_N]` vanishing on `W ⊆ ℙ^N(ℂ)`. -/
noncomputable def homogVanishingSubmodule (N : ℕ) (W : Set (ProjSpace N)) (d : ℕ) :
    Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d) :=
  Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d).subtype
    { carrier := {F | ∀ x ∈ W, homogVanishes F x}
      add_mem' := fun {F₁ F₂} h₁ h₂ x hx v hv hmk =>
        (map_add (MvPolynomial.eval v) F₁ F₂).trans
          ((congrArg₂ (· + ·) (h₁ x hx v hv hmk) (h₂ x hx v hv hmk)).trans (add_zero 0))
      zero_mem' := fun _ _ v _ _ => map_zero (MvPolynomial.eval v)
      smul_mem' := fun c {F₁} h₁ x hx v hv hmk =>
        (Algebra.smul_def c F₁ ▸ map_mul (MvPolynomial.eval v) (MvPolynomial.C c) F₁).trans
          ((congrArg (_ * ·) (h₁ x hx v hv hmk)).trans (mul_zero _)) }

/-- Hilbert function `d ↦ dim_ℂ (ℂ[X_0, …, X_N]_d / I(W)_d)` of `W ⊆ ℙ^N(ℂ)`. -/
noncomputable def hilbertFunc (N : ℕ) (W : Set (ProjSpace N)) (d : ℕ) : ℕ :=
  Module.finrank ℂ
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ d ⧸ homogVanishingSubmodule N W d)

/-- `W ⊆ ℙ^N(ℂ)` has projective degree `deg` (Hartshorne, Ch. I, §7): its Hilbert polynomial
`P ∈ ℚ[X]` satisfies `(natDegree P)! * leadingCoeff P = deg`. -/
def HasProjectiveDegree {N : ℕ} (W : Set (ProjSpace N)) (deg : ℕ) : Prop :=
  ∃ P : Polynomial ℚ,
    (∀ᶠ k : ℕ in Filter.atTop, Polynomial.eval (k : ℚ) P = (hilbertFunc N W k : ℚ)) ∧
    (P.natDegree.factorial : ℚ) * P.leadingCoeff = (deg : ℚ)

/-- Coordinate vector of the `i`-th standard affine chart `ℂ^n → ℙ^n(ℂ)`. -/
def affineChartVec {n : ℕ} (i : Fin (n + 1)) (u : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  Fin.insertNth i 1 u

/-- Jacobian matrix `(∂(g a)/∂(X b))(u)` of `g : Fin s → ℂ[X_0, …, X_{n-1}]` at `u ∈ ℂ^n`. -/
noncomputable def jacobianAt {n s : ℕ} (g : Fin s → MvPolynomial (Fin n) ℂ)
    (u : Fin n → ℂ) : Matrix (Fin s) (Fin n) ℂ :=
  fun a b => MvPolynomial.eval u (MvPolynomial.pderiv b (g a))

/-- `X ⊆ ℙ^n(ℂ)` is a smooth quasi-projective complex variety of dimension `d` (Jacobian criterion,
Hartshorne, Ch. I, §5). -/
def IsSmoothOfDim {n : ℕ} (X : Set (ProjSpace n)) (d : ℕ) : Prop :=
  IsQuasiProjectiveVariety X ∧
  d ≤ n ∧
  (∃ P : Polynomial ℚ, P ≠ 0 ∧ P.natDegree = d ∧
    ∀ᶠ k : ℕ in Filter.atTop,
      Polynomial.eval (k : ℚ) P = (hilbertFunc n (zariskiClosure X) k : ℚ)) ∧
  ∀ x ∈ X, ∃ (i : Fin (n + 1)) (u₀ : Fin n → ℂ) (h₀ : affineChartVec i u₀ ≠ 0),
    Projectivization.mk ℂ (affineChartVec i u₀) h₀ = x ∧
    ∃ (W : Set (ProjSpace n)) (s : ℕ) (g : Fin s → MvPolynomial (Fin n) ℂ),
      IsZariskiOpenIn Set.univ W ∧ x ∈ W ∧
      (∀ (u : Fin n → ℂ) (hu : affineChartVec i u ≠ 0),
        Projectivization.mk ℂ (affineChartVec i u) hu ∈ W →
        (Projectivization.mk ℂ (affineChartVec i u) hu ∈ X ↔
          ∀ a : Fin s, MvPolynomial.eval u (g a) = 0)) ∧
      Matrix.rank (jacobianAt g u₀) = n - d

/-- Local representation of `f : X → Y` on `U ⊆ X` by homogeneous polynomials of degree `d`. -/
def RepresentsOn {m n : ℕ} {X : Set (ProjSpace m)} {Y : Set (ProjSpace n)}
    (f : X → Y) (U : Set (ProjSpace m)) (d : ℕ)
    (F : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ) : Prop :=
  (∀ j, (F j).IsHomogeneous d) ∧
  ∀ x : X, x.1 ∈ U →
    ∀ (v : Fin (m + 1) → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv = x.1 →
      ∃ hw : (fun j => MvPolynomial.eval v (F j)) ≠ 0,
        Projectivization.mk ℂ (fun j => MvPolynomial.eval v (F j)) hw = (f x).1

/-- Regular morphism `f : X → Y` between subsets of complex projective spaces. -/
def IsRegularMap {m n : ℕ} (X : Set (ProjSpace m)) (Y : Set (ProjSpace n)) (f : X → Y) : Prop :=
  ∀ x : X, ∃ (U : Set (ProjSpace m)) (d : ℕ)
    (F : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
    IsZariskiOpenIn X U ∧ x.1 ∈ U ∧ RepresentsOn f U d F

/-- The set `Mor(X, Y)` of algebraic morphisms from `X` to `Y`. -/
def Mor {m n : ℕ} (X : Set (ProjSpace m)) (Y : Set (ProjSpace n)) : Type :=
  {f : X → Y // IsRegularMap X Y f}

/-- Standard affine space `𝔸^r(ℂ) = {[1 : z_1 : … : z_r]} ⊆ ℙ^r(ℂ)`. -/
def stdAffineSpace (r : ℕ) : Set (ProjSpace r) :=
  {x | ¬ homogVanishes (MvPolynomial.X 0) x}

/-- `X ⊆ ℙ^m(ℂ)` is an affine complex variety if it is isomorphic to a Zariski-closed subvariety of
`𝔸^r(ℂ)` for some `r : ℕ`. -/
def IsAffineVariety {m : ℕ} (X : Set (ProjSpace m)) : Prop :=
  ∃ (r : ℕ) (Z : Set (ProjSpace r)),
    IsZariskiClosed Z ∧
    ∃ (φ : Mor X (Z ∩ stdAffineSpace r)) (ψ : Mor (Z ∩ stdAffineSpace r) X),
      (∀ x, ψ.1 (φ.1 x) = x) ∧ (∀ z, φ.1 (ψ.1 z) = z)

/-- Segre tensor coordinate vector `v ⊗ w ∈ ℂ^{(m+1)(n+1)}` (`(m+1)(n+1) = m*n + m + n + 1`). -/
def segreVec {m n : ℕ} (v : Fin (m + 1) → ℂ) (w : Fin (n + 1) → ℂ) :
    Fin (m * n + m + n + 1) → ℂ :=
  fun k =>
    let ij := finProdFinEquiv.symm (Fin.cast (Nat.succ_mul_succ m n).symm k)
    v ij.1 * w ij.2

/-- Segre embedding relation `z = Segre(x, y)` for `(x, y) ∈ ℙ^m(ℂ) × ℙ^n(ℂ)`. -/
def IsSegreImage {m n : ℕ} (x : ProjSpace m) (y : ProjSpace n)
    (z : ProjSpace (m * n + m + n)) : Prop :=
  ∃ (v : Fin (m + 1) → ℂ) (hv : v ≠ 0) (w : Fin (n + 1) → ℂ) (hw : w ≠ 0)
    (hvw : segreVec v w ≠ 0),
    Projectivization.mk ℂ v hv = x ∧
    Projectivization.mk ℂ w hw = y ∧
    Projectivization.mk ℂ (segreVec v w) hvw = z

/-- Zariski closure of the graph of `f : Mor(X, Y)` in `Xbar × Y ⊆ ℙ^m(ℂ) × ℙ^n(ℂ)` via Segre. -/
def graphClosure {m n : ℕ} {X : Set (ProjSpace m)} {Y : Set (ProjSpace n)}
    (f : Mor X Y) : Set (ProjSpace (m * n + m + n)) :=
  zariskiClosure {z | ∃ x : X, IsSegreImage x.1 (f.1 x).1 z}

/-- Sequential convergence with bounded degree on `Mor(X, Y)`: `fs i → f` in `C(X^an, Y^an)` with
the compact-open topology and the graph closures of `fs i` in `Xbar × Y` have bounded degree. -/
def SeqConverges {m n : ℕ} (X : Set (ProjSpace m)) (Y : Set (ProjSpace n))
    (fs : ℕ → Mor X Y) (f : Mor X Y) : Prop :=
  (∃ (cfs : ℕ → C(X, Y)) (cf : C(X, Y)),
    (∀ (i : ℕ) (x : X), cfs i x = (fs i).1 x) ∧
    (∀ x : X, cf x = f.1 x) ∧
    Filter.Tendsto cfs Filter.atTop (nhds cf)) ∧
  (∃ D : ℕ, ∀ i : ℕ, ∃ deg : ℕ, deg ≤ D ∧ HasProjectiveDegree (graphClosure (fs i)) deg)

/-- The topology of convergence with bounded degree on `Mor(X, Y)`. -/
abbrev boundedDegreeTopology {m n : ℕ} (X : Set (ProjSpace m)) (Y : Set (ProjSpace n)) :
    TopologicalSpace (Mor X Y) where
  IsOpen U :=
    ∀ (fs : ℕ → Mor X Y) (f : Mor X Y),
      f ∈ U → SeqConverges X Y fs f → ∀ᶠ i : ℕ in Filter.atTop, fs i ∈ U
  isOpen_univ := fun _ _ _ _ => Filter.Eventually.of_forall fun _ => trivial
  isOpen_inter := fun _ _ hs ht fs f hf hconv =>
    Filter.Eventually.and (hs fs f hf.1 hconv) (ht fs f hf.2 hconv)
  isOpen_sUnion := fun _ hS fs f ⟨t, htS, hft⟩ hconv =>
    Filter.Eventually.mono (hS t htS fs f hft hconv) fun _ h => ⟨t, htS, h⟩

/-- Algebraic action of a group `G` on `Y` by regular automorphisms. -/
def IsAlgebraicAction {n : ℕ} (G : Type) [Group G] (Y : Set (ProjSpace n))
    (act : G → Mor Y Y) : Prop :=
  (∀ y : Y, (act 1).1 y = y) ∧
  (∀ (g₁ g₂ : G) (y : Y), (act (g₁ * g₂)).1 y = (act g₁).1 ((act g₂).1 y))

/-- `(YG, π)` is the projective quotient variety of `Y` under the algebraic `G`-action `act`. -/
def IsQuotientVariety {n r : ℕ} {G : Type} [Group G] {Y : Set (ProjSpace n)}
    (act : G → Mor Y Y) (YG : Set (ProjSpace r)) (π : Mor Y YG) : Prop :=
  IsProjectiveVariety YG ∧
  (∀ (g : G) (y : Y), π.1 ((act g).1 y) = π.1 y) ∧
  ∀ (k : ℕ) (Z : Set (ProjSpace k)), IsQuasiProjectiveVariety Z →
    ∀ ψ : Mor Y Z, (∀ (g : G) (y : Y), ψ.1 ((act g).1 y) = ψ.1 y) →
      ∃! φ : Mor YG Z, ∀ y : Y, φ.1 (π.1 y) = ψ.1 y

/-- `q : Mor(X, Y) → Mor(X, YG)` is the natural map induced by post-composition with `π`. -/
def IsPostcompMap {m n r : ℕ} {X : Set (ProjSpace m)} {Y : Set (ProjSpace n)}
    {YG : Set (ProjSpace r)} (π : Mor Y YG) (q : Mor X Y → Mor X YG) : Prop :=
  ∀ (f : Mor X Y) (x : X), (q f).1 x = π.1 (f.1 x)

theorem main :
    ∀ (m n r : ℕ)
      (Xbar X : Set (ProjSpace m)) (dx : ℕ)
      (Y : Set (ProjSpace n))
      (G : Type) [Group G] [Finite G]
      (act : G → Mor Y Y)
      (YG : Set (ProjSpace r)) (π : Mor Y YG)
      (q : Mor X Y → Mor X YG),
      IsProjectiveClosure Xbar X →
      IsSmoothOfDim X dx →
      IsAffineVariety X →
      IsProjectiveVariety Y →
      IsAlgebraicAction G Y act →
      IsQuotientVariety act YG π →
      IsPostcompMap π q →
      @IsOpenMap (Mor X Y) (Mor X YG)
        (boundedDegreeTopology X Y) (boundedDegreeTopology X YG) q := by
  sorry

end OMA.S_mo_426154
