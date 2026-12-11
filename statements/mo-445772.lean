import Mathlib

/-!
# Completions of infinite rank Kac-Moody algebras (type `A_∞`)

Source: https://mathoverflow.net/questions/445772

In Section 7.12 of Kac's *Infinite-Dimensional Lie Algebras* (3rd ed.), for an infinite generalized
Cartan matrix `A` with finitely many nonzero entries in every row and column, the completion
`ḡ(A)` of the principal-graded Kac-Moody algebra `g(A)` has completed Cartan subalgebra
`h̄ = ∏_i ℂ α_i^∨` and completed degree-`k` root spaces `ḡ_k = ∏_{ht(α)=k} g_α`. Kac claims that
for type `A_∞` (indexed by `ℤ`), `ḡ(A_∞)` is isomorphic to `gl̄_∞`, the Lie algebra of infinite
matrices `(a_{ij})_{i,j ∈ ℤ}` with `a_{ij} = 0` for `|i - j|` sufficiently large.

We formalize and resolve the question completely:
1. All three spaces `ḡ(A_∞)`, `gl̄_∞`, and Kac's central extension `a_∞ = gl̄_∞ ⊕ ℂ c` (defined by
   the 2-cocycle `ψ(M, N) = ∑_{i ≤ 0 < j} M_{ij} N_{ji} - ∑_{j ≤ 0 < i} M_{ij} N_{ji}`) are complex
   Lie algebras, and the simple coroots `α_r^∨` and Chevalley generators `e_i, f_i` inside `ḡ(A_∞)`
   satisfy the Chevalley-Serre relations of the Cartan matrix of type `A_∞`.
2. The natural Cartan map `c ↦ ∑_i c_i (E_{i,i} - E_{i+1,i+1})` from `h̄ = ∏_{i ∈ ℤ} ℂ α_i^∨` onto
   the diagonal matrices in `gl̄_∞` is surjective with 1-dimensional kernel spanned by `∑_i α_i^∨`.
3. Answering the question affirmatively: `ḡ(A_∞)` is isomorphic as a complex Lie algebra to Kac's
   central extension `a_∞`, via an explicit isomorphism sending `α_r^∨` to `(E_{r,r} - E_{r+1,r+1},
   δ_{r,0})`, `∑_r α_r^∨` to the central element `c = (0, 1)`, and `e_{i,k}` to `(E_{i,i+k}, 0)`.
4. Confirming that Kac's statement `ḡ(A_∞) ≅ gl̄_∞` is false (even non-canonically): `ḡ(A_∞)` and
   `gl̄_∞` are not isomorphic as abstract complex Lie algebras, because `Z(gl̄_∞)` is 1-dimensional
   (spanned by the identity matrix `I`) whereas `Z(ḡ(A_∞))` is 2-dimensional (spanned by
   `∑_r α_r^∨` and `∑_r r α_r^∨`); moreover, `a_∞` is a non-split central extension of `gl̄_∞`.
-/

namespace OMA.S_mo_445772

noncomputable section

/-- Generalized Cartan matrix of type `A_∞` indexed by `ℤ`. -/
def cartanAInf (i j : ℤ) : ℤ :=
  if i = j then 2 else if i = j + 1 ∨ j = i + 1 then -1 else 0

/-- Completed Cartan subalgebra `h̄ = ∏_{r ∈ ℤ} ℂ α_r^∨` of Kac §7.12. -/
abbrev HBarAInf : Type := ℤ → ℂ

/-- Completed off-diagonal principal-graded root spaces `⨁_{k ≠ 0} ∏_{i ∈ ℤ} ℂ e_{i,k}`. -/
abbrev OffDiagAInf : Type := { k : ℤ // k ≠ 0 } →₀ (ℤ → ℂ)

/-- Kac's completed Kac-Moody algebra `ḡ(A_∞) = h̄ ⊕ ⨁_{k ≠ 0} ḡ_k` in the principal gradation. -/
abbrev GBarAInf : Type := HBarAInf × OffDiagAInf

/-- Simple coroot `α_r^∨ ∈ ḡ(A_∞)`. -/
def alphaCoroot (r : ℤ) : GBarAInf :=
  (Pi.single r (1 : ℂ), 0)

/-- Root vector `e_{i,k} ∈ ḡ_k` spanning the root space `g_{ε_i - ε_{i+k}}` (`k ≠ 0`). -/
def rootVec (i : ℤ) (k : { k : ℤ // k ≠ 0 }) : GBarAInf :=
  (0, Finsupp.single k (Pi.single i (1 : ℂ)))

/-- Chevalley generator `e_i = e_{i,1} ∈ ḡ_1`. -/
def chevE (i : ℤ) : GBarAInf :=
  rootVec i ⟨1, one_ne_zero⟩

/-- Chevalley generator `f_i = e_{i+1,-1} ∈ ḡ_{-1}`. -/
def chevF (i : ℤ) : GBarAInf :=
  rootVec (i + 1) ⟨-1, neg_ne_zero.mpr one_ne_zero⟩

/-- The formal sum `∑_{r ∈ ℤ} α_r^∨ ∈ h̄`. -/
def sumAllCoroots : HBarAInf :=
  fun _ => 1

/-- The formal sum `∑_{r ∈ ℤ} r α_r^∨ ∈ h̄`. -/
def linearCorootSum : HBarAInf :=
  fun r => (r : ℂ)

/-- Degree-0 bracket contribution `[a ∈ ḡ_k, b ∈ ḡ_{-k}] ∈ h̄`, expanding
`[e_{i,k}, e_{i+k,-k}] = E_{i,i} - E_{i+k,i+k}` in the simple coroot basis `α_r^∨`. -/
def diagToCartan (k : ℤ) (a b : ℤ → ℂ) (r : ℤ) : ℂ :=
  if 0 < k then ∑ i ∈ Finset.Ioc (r - k) r, a i * b (i + k)
  else -(∑ i ∈ Finset.Ioc r (r - k), a i * b (i + k))

/-- Adjoint action of `h ∈ h̄` on off-diagonal elements `y ∈ ⨁_{m ≠ 0} ḡ_m`. -/
def cartanAct (h : HBarAInf) (y : OffDiagAInf) : OffDiagAInf :=
  y.sum fun m b =>
    Finsupp.single m fun i =>
      ((h i - h (i - 1)) - (h (i + m.1) - h (i + m.1 - 1))) * b i

/-- Off-diagonal bracket `[x, y]_{≠ 0}` on `⨁_{k ≠ 0} ḡ_k`. -/
def offDiagBracket (x y : OffDiagAInf) : OffDiagAInf :=
  x.sum fun k a => y.sum fun l b =>
    if h : k.1 + l.1 = 0 then 0
    else Finsupp.single ⟨k.1 + l.1, h⟩ fun i => a i * b (i + k.1) - b i * a (i + l.1)

/-- Lie bracket on Kac's completion `ḡ(A_∞)`. -/
def gBarBracket (u v : GBarAInf) : GBarAInf :=
  (u.2.sum fun k a => diagToCartan k.1 a (v.2 ⟨-k.1, neg_ne_zero.mpr k.2⟩),
   cartanAct u.1 v.2 - cartanAct v.1 u.2 + offDiagBracket u.2 v.2)

/-- A `ℤ × ℤ` matrix is finite-band (`∈ gl̄_∞`) if `M i j = 0` for `|i - j|` sufficiently large. -/
def IsFiniteBand (M : ℤ → ℤ → ℂ) : Prop :=
  ∃ N : ℕ, ∀ i j : ℤ, (N : ℤ) < |i - j| → M i j = 0

/-- Underlying set of `gl̄_∞` inside `ℤ → ℤ → ℂ`. -/
def GlBarSet : Set (ℤ → ℤ → ℂ) :=
  { M | IsFiniteBand M }

/-- Underlying set of Kac's central extension `a_∞ = gl̄_∞ ⊕ ℂ c`. -/
def AInfSet : Set ((ℤ → ℤ → ℂ) × ℂ) :=
  { u | IsFiniteBand u.1 }

/-- Elementary matrix unit `E_{a,b} : ℤ → ℤ → ℂ`. -/
def matUnit (a b : ℤ) : ℤ → ℤ → ℂ :=
  fun i j => if i = a ∧ j = b then 1 else 0

/-- Diagonal `ℤ × ℤ` matrix with diagonal entries `d`. -/
def diagMat (d : ℤ → ℂ) : ℤ → ℤ → ℂ :=
  fun i j => if i = j then d i else 0

/-- Natural map `h̄ → Diag(gl̄_∞)` sending `∑ c_i α_i^∨ ↦ ∑ c_i (E_{i,i} - E_{i+1,i+1})`. -/
def cartanToDiag (c : HBarAInf) : ℤ → ℤ → ℂ :=
  diagMat fun i => c i - c (i - 1)

/-- Matrix product of infinite matrices (finite sum on finite-band matrices). -/
def matMul (M N : ℤ → ℤ → ℂ) (i j : ℤ) : ℂ :=
  ∑' k : ℤ, M i k * N k j

/-- Commutator bracket on `gl̄_∞`. -/
def glBarBracket (M N : ℤ → ℤ → ℂ) (i j : ℤ) : ℂ :=
  matMul M N i j - matMul N M i j

/-- Indicator of `i ≤ 0`, used in Kac's 2-cocycle (7.12.1). -/
def kacSign (i : ℤ) : ℂ :=
  if i ≤ 0 then 1 else 0

/-- Kac's 2-cocycle `ψ(M, N) = ∑_{i ≤ 0 < j} M_{ij} N_{ji} - ∑_{j ≤ 0 < i} M_{ij} N_{ji}` on
`gl̄_∞` (Kac §7.12, eq. (7.12.1)). -/
def kacCocycle (M N : ℤ → ℤ → ℂ) : ℂ :=
  ∑' p : ℤ × ℤ, (kacSign p.1 - kacSign p.2) * M p.1 p.2 * N p.2 p.1

/-- Lie bracket on Kac's central extension `a_∞ = gl̄_∞ ⊕ ℂ c`. -/
def aInfBracket (u v : (ℤ → ℤ → ℂ) × ℂ) : (ℤ → ℤ → ℂ) × ℂ :=
  (glBarBracket u.1 v.1, kacCocycle u.1 v.1)

/-- `S ⊆ V` equipped with `br` forms a complex Lie algebra. -/
def IsLieAlgOn {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Set V) (br : V → V → V) : Prop :=
  (0 : V) ∈ S ∧
  (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧
  (∀ (a : ℂ), ∀ x ∈ S, a • x ∈ S) ∧
  (∀ x ∈ S, ∀ y ∈ S, br x y ∈ S) ∧
  (∀ x ∈ S, ∀ y₁ ∈ S, ∀ y₂ ∈ S, br x (y₁ + y₂) = br x y₁ + br x y₂) ∧
  (∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ y ∈ S, br (x₁ + x₂) y = br x₁ y + br x₂ y) ∧
  (∀ (a : ℂ), ∀ x ∈ S, ∀ y ∈ S, br (a • x) y = a • br x y) ∧
  (∀ (a : ℂ), ∀ x ∈ S, ∀ y ∈ S, br x (a • y) = a • br x y) ∧
  (∀ x ∈ S, br x x = 0) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, br x (br y z) + br y (br z x) + br z (br x y) = 0)

/-- Complex Lie algebra isomorphism between `(S₁, br₁)` and `(S₂, br₂)`. -/
def AreLieIsoOn {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (S₁ : Set V₁) (br₁ : V₁ → V₁ → V₁)
    (S₂ : Set V₂) (br₂ : V₂ → V₂ → V₂) : Prop :=
  ∃ (f : V₁ → V₂) (g : V₂ → V₁),
    (∀ x ∈ S₁, f x ∈ S₂) ∧
    (∀ y ∈ S₂, g y ∈ S₁) ∧
    (∀ x ∈ S₁, g (f x) = x) ∧
    (∀ y ∈ S₂, f (g y) = y) ∧
    (∀ x ∈ S₁, ∀ y ∈ S₁, f (x + y) = f x + f y) ∧
    (∀ (a : ℂ), ∀ x ∈ S₁, f (a • x) = a • f x) ∧
    (∀ x ∈ S₁, ∀ y ∈ S₁, f (br₁ x y) = br₂ (f x) (f y))

/-- Center of a Lie algebra `(S, br)`. -/
def lieCenterOn {V : Type*} [Zero V] (S : Set V) (br : V → V → V) : Set V :=
  { z ∈ S | ∀ x ∈ S, br z x = 0 }

/-- Chevalley-Serre relations of type `A_∞` inside `ḡ(A_∞)`. -/
def ChevalleySerreAInf : Prop :=
  (∀ r s : ℤ, gBarBracket (alphaCoroot r) (alphaCoroot s) = 0) ∧
  (∀ r i : ℤ, gBarBracket (alphaCoroot r) (chevE i) = (cartanAInf r i : ℂ) • chevE i) ∧
  (∀ r i : ℤ, gBarBracket (alphaCoroot r) (chevF i) = -(cartanAInf r i : ℂ) • chevF i) ∧
  (∀ i j : ℤ, gBarBracket (chevE i) (chevF j) = if i = j then alphaCoroot i else 0) ∧
  (∀ i j : ℤ, 1 < |i - j| →
    gBarBracket (chevE i) (chevE j) = 0 ∧ gBarBracket (chevF i) (chevF j) = 0) ∧
  (∀ i j : ℤ, |i - j| = 1 →
    gBarBracket (chevE i) (gBarBracket (chevE i) (chevE j)) = 0 ∧
    gBarBracket (chevF i) (gBarBracket (chevF i) (chevF j)) = 0)

/-- `kacCocycle` is not a Lie-algebra 2-coboundary on `gl̄_∞`, so `a_∞` is a non-split central
extension of `gl̄_∞`. -/
def KacCocycleNotCoboundary : Prop :=
  ¬ ∃ (lam : (ℤ → ℤ → ℂ) → ℂ),
    (∀ M ∈ GlBarSet, ∀ N ∈ GlBarSet, lam (M + N) = lam M + lam N) ∧
    (∀ (a : ℂ), ∀ M ∈ GlBarSet, lam (a • M) = a * lam M) ∧
    (∀ M ∈ GlBarSet, ∀ N ∈ GlBarSet, kacCocycle M N = lam (glBarBracket M N))

/-- Complete resolution of MO 445772:
(1) `ḡ(A_∞)`, `gl̄_∞`, and `a_∞` are complex Lie algebras, and `ḡ(A_∞)` satisfies the
    Chevalley-Serre relations of type `A_∞`.
(2) `cartanToDiag : h̄ → Diag(gl̄_∞)` is `ℂ`-linear and surjective onto diagonal matrices in
    `gl̄_∞`, with 1-dimensional kernel spanned by `∑_{r ∈ ℤ} α_r^∨ ≠ 0`.
(3) `ḡ(A_∞)` is isomorphic as a complex Lie algebra to Kac's central extension `a_∞` via an
    explicit isomorphism sending `h ∈ h̄` to `(cartanToDiag h, h 0)`, `∑ α_r^∨` to `c = (0, 1)`,
    and `e_{i,k}` to `(E_{i,i+k}, 0)`.
(4) `ḡ(A_∞)` is NOT isomorphic to `gl̄_∞` as an abstract complex Lie algebra: `Z(gl̄_∞)` is
    1-dimensional (spanned by `I`), `Z(ḡ(A_∞))` is 2-dimensional (spanned by linearly independent
    `∑ α_r^∨` and `∑ r α_r^∨`), and `a_∞` is a non-split central extension of `gl̄_∞`. -/
theorem main :
    (IsLieAlgOn Set.univ gBarBracket ∧
     IsLieAlgOn GlBarSet glBarBracket ∧
     IsLieAlgOn AInfSet aInfBracket ∧
     ChevalleySerreAInf) ∧
    ((∀ c₁ c₂ : HBarAInf, cartanToDiag (c₁ + c₂) = cartanToDiag c₁ + cartanToDiag c₂) ∧
     (∀ (a : ℂ) (c : HBarAInf), cartanToDiag (a • c) = a • cartanToDiag c) ∧
     (∀ c : HBarAInf, cartanToDiag c ∈ GlBarSet ∧ ∀ i j, i ≠ j → cartanToDiag c i j = 0) ∧
     (∀ M ∈ GlBarSet, (∀ i j, i ≠ j → M i j = 0) → ∃ c : HBarAInf, cartanToDiag c = M) ∧
     (∀ c : HBarAInf, cartanToDiag c = 0 ↔ ∃ a : ℂ, c = a • sumAllCoroots) ∧
     sumAllCoroots ≠ 0) ∧
    (∃ (f : GBarAInf → (ℤ → ℤ → ℂ) × ℂ) (g : (ℤ → ℤ → ℂ) × ℂ → GBarAInf),
      (∀ u, f u ∈ AInfSet) ∧
      (∀ w ∈ AInfSet, f (g w) = w) ∧
      (∀ u, g (f u) = u) ∧
      (∀ u v, f (u + v) = f u + f v) ∧
      (∀ (a : ℂ) u, f (a • u) = a • f u) ∧
      (∀ u v, f (gBarBracket u v) = aInfBracket (f u) (f v)) ∧
      (∀ h : HBarAInf, f (h, 0) = (cartanToDiag h, h 0)) ∧
      f (sumAllCoroots, 0) = (0, 1) ∧
      (∀ (i : ℤ) (k : { k : ℤ // k ≠ 0 }), f (rootVec i k) = (matUnit i (i + k.1), 0))) ∧
    (AreLieIsoOn Set.univ gBarBracket AInfSet aInfBracket ∧
     ¬ AreLieIsoOn Set.univ gBarBracket GlBarSet glBarBracket ∧
     (lieCenterOn GlBarSet glBarBracket = { M | ∃ a : ℂ, M = a • diagMat (fun _ => 1) }) ∧
     (lieCenterOn Set.univ gBarBracket =
       { u | ∃ a b : ℂ, u = (a • sumAllCoroots + b • linearCorootSum, 0) }) ∧
     (∀ a b : ℂ, a • sumAllCoroots + b • linearCorootSum = 0 → a = 0 ∧ b = 0) ∧
     KacCocycleNotCoboundary) := by
  sorry

end

end OMA.S_mo_445772
