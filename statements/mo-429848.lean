import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.CompactOpen

/-!
# Pushing cycles out of singularity

Source: https://mathoverflow.net/questions/429848
Author: user127776 (2022-09-05)

Let `X` be a smooth complex quasi-projective variety and `Y` be a complex projective variety with
singular locus `Z`. Assume that `codim_Y(Z) >> dim(X)`, and let `f : X -> Y` be a morphism such
that `f^(-1)(Z)` is a codimension-1 subvariety of `X`.

Question: Is it always possible to find a sequence of morphisms `f_alpha : X -> Y` such that:
1. for each `alpha`, `f_alpha^(-1)(Z)` is either empty or a codimension `>= 2` subvariety of `X`,
2. `f_alpha` converges to `f` in the compact-open topology induced from the complex-analytic
   topology, and
3. the closures of the graphs of `f_alpha` in `Xbar x Y` have bounded projective degree, where
   `Xbar` is some projective closure of `X`?

Here `codim_Y(Z) >> dim(X)` is formalized uniformly as the existence of a threshold function
`C : Nat -> Nat` such that the conclusion holds whenever `codim_Y(Z) >= C(dim(X))`. Complex
projective spaces `CP^N` carry their quotient complex-analytic topology, varieties and subvarieties
are defined by homogeneous polynomial zero loci with exact Zariski Krull dimension, smoothness and
the singular locus `Z` are defined by the Jacobian affine-cone tangent-space dimension, regular
morphisms are locally represented by tuples of homogeneous polynomials of equal degree without
common zeros, and projective degree of the graph closure in `Xbar x Y` (embedded via the Segre
embedding) is bounded via generic codimension-`dim(X)` linear slices.
-/

namespace OMA.S_mo_429848

/-- Nonzero vectors in `C^(N + 1)`, forming the punctured affine cone over `CP^N`. -/
abbrev NonzeroVec (N : ℕ) : Type := {v : Fin (N + 1) → ℂ // v ≠ 0}

/-- Projective proportionality setoid on `C^(N + 1) \ {0}`. -/
def projSetoid (N : ℕ) : Setoid (NonzeroVec N) where
  r u v := ∃ c : ℂ, c ≠ 0 ∧ u.1 = c • v.1
  iseqv :=
    { refl := fun u => ⟨1, one_ne_zero, (one_smul ℂ u.1).symm⟩
      symm := fun {_ v} ⟨c, hc, h⟩ =>
        ⟨c⁻¹, inv_ne_zero hc, (inv_smul_smul₀ hc v.1).symm.trans (congrArg (c⁻¹ • ·) h).symm⟩
      trans := fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ =>
        ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂,
          h₁.trans ((congrArg (c₁ • ·) h₂).trans (mul_smul c₁ c₂ _).symm)⟩ }

/-- Complex projective space `CP^N` equipped with its quotient complex-analytic topology. -/
abbrev ProjSpace (N : ℕ) : Type := Quotient (projSetoid N)

/-- Canonical projection `(C^(N + 1) \ {0}) -> CP^N`. -/
def mkProj {N : ℕ} (v : NonzeroVec N) : ProjSpace N := Quotient.mk (projSetoid N) v

/-- Projective zero locus `V_+(S)` in `CP^N` of a set of polynomials in `N + 1` variables. -/
def projZeroLocus {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Set (ProjSpace N) :=
  {p : ProjSpace N | ∀ P ∈ S, ∀ v : NonzeroVec N, mkProj v = p → MvPolynomial.eval v.1 P = 0}

/-- A subset of `CP^N` is Zariski-closed if it is the common zero locus of a family of
homogeneous polynomials. -/
def IsProjZariskiClosed {N : ℕ} (Z : Set (ProjSpace N)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin (N + 1)) ℂ),
    (∀ P ∈ S, ∃ d : ℕ, P.IsHomogeneous d) ∧ Z = projZeroLocus S

/-- A subset of `CP^N` is Zariski-open if its complement is Zariski-closed. -/
def IsProjZariskiOpen {N : ℕ} (U : Set (ProjSpace N)) : Prop :=
  IsProjZariskiClosed Uᶜ

/-- Zariski closure of a subset `A` of `CP^N`. -/
def projZariskiClosure {N : ℕ} (A : Set (ProjSpace N)) : Set (ProjSpace N) :=
  ⋂₀ {Z : Set (ProjSpace N) | IsProjZariskiClosed Z ∧ A ⊆ Z}

/-- A subset `W` of `CP^N` is Zariski-irreducible if it is nonempty and cannot be covered by two
Zariski-closed subsets without being contained in one of them. -/
def IsProjIrreducible {N : ℕ} (W : Set (ProjSpace N)) : Prop :=
  W.Nonempty ∧ ∀ Z₁ Z₂ : Set (ProjSpace N),
    IsProjZariskiClosed Z₁ → IsProjZariskiClosed Z₂ → W ⊆ Z₁ ∪ Z₂ → W ⊆ Z₁ ∨ W ⊆ Z₂

/-- A complex projective variety in `CP^N`: a nonempty irreducible Zariski-closed subset. -/
def IsProjectiveVariety {N : ℕ} (Y : Set (ProjSpace N)) : Prop :=
  IsProjZariskiClosed Y ∧ IsProjIrreducible Y

/-- A complex quasi-projective variety in `CP^M`: a nonempty irreducible locally Zariski-closed
subset (open in a Zariski-closed subset). -/
def IsQuasiProjectiveVariety {M : ℕ} (X : Set (ProjSpace M)) : Prop :=
  IsProjIrreducible X ∧
    ∃ Z U : Set (ProjSpace M), IsProjZariskiClosed Z ∧ IsProjZariskiOpen U ∧ X = Z ∩ U

/-- A subset `V` is a Zariski-closed subvariety (irreducible relatively closed subset) of `W`. -/
def IsSubvarietyOf {N : ℕ} (W V : Set (ProjSpace N)) : Prop :=
  V ⊆ W ∧ IsProjIrreducible V ∧ ∃ Z : Set (ProjSpace N), IsProjZariskiClosed Z ∧ V = W ∩ Z

/-- Lower bound `dim(W) >= k` via a strict chain of `k + 1` closed subvarieties of `W`. -/
def HasKrullDimGe {N : ℕ} (W : Set (ProjSpace N)) (k : ℕ) : Prop :=
  ∃ chain : Fin (k + 1) → Set (ProjSpace N),
    (∀ i : Fin (k + 1), IsSubvarietyOf W (chain i)) ∧
    (∀ i j : Fin (k + 1), i < j → chain i ⊂ chain j)

/-- Exact Zariski Krull dimension `dim(W) = d` of a nonempty subset `W` of `CP^N`. -/
def HasKrullDim {N : ℕ} (W : Set (ProjSpace N)) (d : ℕ) : Prop :=
  HasKrullDimGe W d ∧ ∀ k : ℕ, HasKrullDimGe W k → k ≤ d

/-- Codimension lower bound `codim_V(W) >= c` inside a variety `V` of dimension `dV`. -/
def HasCodimAtLeast {N : ℕ} (dV : ℕ) (W : Set (ProjSpace N)) (c : ℕ) : Prop :=
  W = ∅ ∨ ∃ dW : ℕ, HasKrullDim W dW ∧ dW + c ≤ dV

/-- A subset `W` is a codimension-1 subvariety of a variety `X` of dimension `dX`. -/
def IsCodimOneSubvariety {M : ℕ} (X : Set (ProjSpace M)) (dX : ℕ)
    (W : Set (ProjSpace M)) : Prop :=
  IsSubvarietyOf X W ∧ ∃ dW : ℕ, HasKrullDim W dW ∧ dW + 1 = dX

/-- Affine cone in `C^(N + 1)` over a subset `V` of `CP^N`. -/
def affineCone {N : ℕ} (V : Set (ProjSpace N)) : Set (Fin (N + 1) → ℂ) :=
  {v : Fin (N + 1) → ℂ | v = 0 ∨ ∃ h : v ≠ 0, mkProj ⟨v, h⟩ ∈ V}

/-- Vanishing ideal in `C[X_0, ..., X_N]` of the affine cone over `V`. -/
noncomputable def coneIdeal {N : ℕ} (V : Set (ProjSpace N)) :
    Ideal (MvPolynomial (Fin (N + 1)) ℂ) where
  carrier := {P | ∀ v ∈ affineCone V, MvPolynomial.eval v P = 0}
  add_mem' ha hb v hv :=
    ((MvPolynomial.eval v).map_add _ _).trans
      ((congrArg₂ (· + ·) (ha v hv) (hb v hv)).trans (add_zero 0))
  zero_mem' v _ := (MvPolynomial.eval v).map_zero
  smul_mem' c _ hx v hv :=
    ((MvPolynomial.eval v).map_mul c _).trans
      ((congrArg (MvPolynomial.eval v c * ·) (hx v hv)).trans (mul_zero _))

/-- Zariski tangent space to the affine cone of `V` at `v in C^(N + 1) \ {0}`, cut out by the
Jacobian differentials of all polynomials in `coneIdeal V`. -/
def coneTangentSpace {N : ℕ} (V : Set (ProjSpace N)) (v : Fin (N + 1) → ℂ) :
    Set (Fin (N + 1) → ℂ) :=
  {u : Fin (N + 1) → ℂ | ∀ P ∈ coneIdeal V,
    ∑ i : Fin (N + 1), MvPolynomial.eval v (MvPolynomial.pderiv i P) * u i = 0}

/-- Jacobian criterion for smoothness at `p in V` on a `d`-dimensional (quasi-)projective variety
`V`: the affine cone tangent space has complex dimension `d + 1`. -/
def IsSmoothAt {N : ℕ} (V : Set (ProjSpace N)) (d : ℕ) (p : ProjSpace N) : Prop :=
  p ∈ V ∧ ∀ v : NonzeroVec N, mkProj v = p →
    ∃ T : Submodule ℂ (Fin (N + 1) → ℂ),
      (T : Set (Fin (N + 1) → ℂ)) = coneTangentSpace V v.1 ∧ Module.finrank ℂ T = d + 1

/-- A `d`-dimensional (quasi-)projective variety `V` is smooth if every point of `V` is smooth. -/
def IsSmoothVariety {N : ℕ} (V : Set (ProjSpace N)) (d : ℕ) : Prop :=
  ∀ p ∈ V, IsSmoothAt V d p

/-- Singular locus of a `d`-dimensional complex projective variety `Y`. -/
def singLocus {N : ℕ} (Y : Set (ProjSpace N)) (d : ℕ) : Set (ProjSpace N) :=
  {p ∈ Y | ¬ IsSmoothAt Y d p}

/-- Regular morphism `f : X -> Y` of complex quasi-projective varieties: locally around every
point of `X`, `f` is given by a tuple of homogeneous polynomials of a common degree without
simultaneous vanishing. -/
def IsVarietyMorphism {M N : ℕ} {X : Set (ProjSpace M)} {Y : Set (ProjSpace N)}
    (f : X → Y) : Prop :=
  ∀ x : X, ∃ (U : Set (ProjSpace M)) (e : ℕ) (Q : Fin (N + 1) → MvPolynomial (Fin (M + 1)) ℂ),
    IsProjZariskiOpen U ∧ x.1 ∈ U ∧ (∀ j : Fin (N + 1), (Q j).IsHomogeneous e) ∧
    ∀ (x' : X) (v : NonzeroVec M), x'.1 ∈ U → mkProj v = x'.1 →
      ∃ h : (fun j : Fin (N + 1) => MvPolynomial.eval v.1 (Q j)) ≠ 0,
        (f x').1 = mkProj ⟨fun j => MvPolynomial.eval v.1 (Q j), h⟩

/-- A morphism `iota : X -> Xbar` exhibits a projective variety `Xbar` as a projective closure of
`X` if it is an isomorphism onto a Zariski-open dense subset of `Xbar`. -/
def IsProjectiveClosure {M M' : ℕ} {X : Set (ProjSpace M)} {Xbar : Set (ProjSpace M')}
    (ι : X → Xbar) : Prop :=
  IsProjectiveVariety Xbar ∧ IsVarietyMorphism ι ∧ Function.Injective ι ∧
    projZariskiClosure (Subtype.val '' Set.range ι) = Xbar ∧
    ∃ (U : Set (ProjSpace M')) (hU : Subtype.val '' Set.range ι = Xbar ∩ U),
      IsProjZariskiOpen U ∧
      ∃ g : {q : ProjSpace M' // q ∈ Xbar ∩ U} → X,
        IsVarietyMorphism g ∧
        ∀ x : X, g ⟨(ι x).1, Eq.mp (congrArg ((ι x).1 ∈ ·) hU) ⟨ι x, ⟨x, rfl⟩, rfl⟩⟩ = x

/-- Bilinear product coordinate vector for the Segre embedding
`CP^M x CP^N -> CP^((M + 1)(N + 1) - 1)`. -/
noncomputable def segreVec {M N : ℕ} (u : Fin (M + 1) → ℂ) (v : Fin (N + 1) → ℂ) :
    Fin (M * N + M + N + 1) → ℂ :=
  fun k =>
    let i : ℕ := k.1 / (N + 1)
    let j : ℕ := k.1 % (N + 1)
    if hi : i < M + 1 then u ⟨i, hi⟩ * v ⟨j, Nat.mod_lt k.1 (Nat.succ_pos N)⟩ else 0

/-- Segre relation: `r in CP^((M + 1)(N + 1) - 1)` is the Segre image of `(p, q)`. -/
def IsSegreImage {M N : ℕ} (p : ProjSpace M) (q : ProjSpace N)
    (r : ProjSpace (M * N + M + N)) : Prop :=
  ∃ (u : NonzeroVec M) (v : NonzeroVec N) (h : segreVec u.1 v.1 ≠ 0),
    mkProj u = p ∧ mkProj v = q ∧ mkProj ⟨segreVec u.1 v.1, h⟩ = r

/-- Zariski closure in `Xbar x Y` (under Segre embedding) of the graph of `f : X -> Y`. -/
def graphClosure {M M' N : ℕ} {X : Set (ProjSpace M)} {Xbar : Set (ProjSpace M')}
    {Y : Set (ProjSpace N)} (ι : X → Xbar) (f : X → Y) :
    Set (ProjSpace (M' * N + M' + N)) :=
  projZariskiClosure
    {r : ProjSpace (M' * N + M' + N) | ∃ x : X, IsSegreImage (ι x).1 (f x).1 r}

/-- Common projective zero locus of `d` linear forms `H_0, ..., H_{d-1}` on `CP^L`. -/
def linearSlice {L d : ℕ} (H : Fin d → Fin (L + 1) → ℂ) : Set (ProjSpace L) :=
  {p : ProjSpace L | ∀ (a : Fin d) (v : NonzeroVec L), mkProj v = p →
    ∑ i : Fin (L + 1), H a i * v.1 i = 0}

/-- Nonempty Zariski-open subset of the space of `d`-tuples of linear forms on `CP^L`. -/
def IsNonemptyZariskiOpenLinear {L d : ℕ} (Ω : Set (Fin d → Fin (L + 1) → ℂ)) : Prop :=
  Ω.Nonempty ∧ ∃ S : Set (MvPolynomial (Fin d × Fin (L + 1)) ℂ),
    Ω = {H : Fin d → Fin (L + 1) → ℂ |
      ∃ P ∈ S, MvPolynomial.eval (fun ai => H ai.1 ai.2) P ≠ 0}

/-- Projective degree upper bound `deg(W) <= B` for a `d`-dimensional projective subvariety `W` of
`CP^L`: a generic codimension-`d` linear slice meets `W` in at most `B` points. -/
def HasProjDegreeAtMost {L : ℕ} (W : Set (ProjSpace L)) (d B : ℕ) : Prop :=
  ∃ Ω : Set (Fin d → Fin (L + 1) → ℂ),
    IsNonemptyZariskiOpenLinear Ω ∧
    ∀ H ∈ Ω, (W ∩ linearSlice H).Finite ∧ (W ∩ linearSlice H).ncard ≤ B

/-- Preimage of a subset `Z` of `CP^N` in `X` under `f : X -> Y`. -/
def morphPreimage {M N : ℕ} {X : Set (ProjSpace M)} {Y : Set (ProjSpace N)}
    (f : X → Y) (Z : Set (ProjSpace N)) : Set (ProjSpace M) :=
  {p ∈ X | ∃ hx : p ∈ X, (f ⟨p, hx⟩).1 ∈ Z}

/-- Convergence of a sequence `fseq` of morphisms `X -> Y` to `f` in the compact-open topology
induced from the complex-analytic topology on `CP^M` and `CP^N`. -/
def ConvergesCompactOpen {M N : ℕ} {X : Set (ProjSpace M)} {Y : Set (ProjSpace N)}
    (fseq : ℕ → X → Y) (f : X → Y) : Prop :=
  ∃ (hf : Continuous f) (hfs : ∀ α : ℕ, Continuous (fseq α)),
    Filter.Tendsto (fun α : ℕ => (⟨fseq α, hfs α⟩ : ContinuousMap X Y))
      Filter.atTop (nhds ⟨f, hf⟩)

theorem main :
    ∃ C : ℕ → ℕ,
      ∀ {M N dX dY : ℕ} (X : Set (ProjSpace M)) (Y : Set (ProjSpace N)) (f : X → Y),
        IsQuasiProjectiveVariety X →
        HasKrullDim X dX →
        IsSmoothVariety X dX →
        IsProjectiveVariety Y →
        HasKrullDim Y dY →
        HasCodimAtLeast dY (singLocus Y dY) (C dX) →
        IsVarietyMorphism f →
        IsCodimOneSubvariety X dX (morphPreimage f (singLocus Y dY)) →
        ∃ fseq : ℕ → X → Y,
          (∀ α : ℕ, IsVarietyMorphism (fseq α)) ∧
          (∀ α : ℕ,
            let W := morphPreimage (fseq α) (singLocus Y dY)
            W = ∅ ∨ (IsSubvarietyOf X W ∧ HasCodimAtLeast dX W 2)) ∧
          ConvergesCompactOpen fseq f ∧
          ∃ (M' : ℕ) (Xbar : Set (ProjSpace M')) (ι : X → Xbar) (B : ℕ),
            IsProjectiveClosure ι ∧
            ∀ α : ℕ, HasProjDegreeAtMost (graphClosure ι (fseq α)) dX B := by
  sorry

end OMA.S_mo_429848
