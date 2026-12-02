import Mathlib

/-!
# Covering the reals via F_σ-sets in second-order arithmetic

Source: https://mathoverflow.net/questions/515131 (Sam Sanders, 11 September 2026)
Credit: @sobrien032

Question (MathOverflow 515131, Sam Sanders, 11 September 2026):
"We work in the language of second-order arithmetic, i.e. closed sets are given via the usual codes
and an F_σ-set is given by a union over ℕ of such coded closed sets. Now consider the following
result from real analysis.

Let X_i for i = 0, ..., n be F_σ and suppose ⋃_{i ≤ n} X_i covers ℝ. Then there exist pairwise
disjoint F_σ-sets Y_i for i = 0, ..., n such that ⋃_{i ≤ n} Y_i covers ℝ and Y_i ⊆ X_i for i ≤ n.

Does ATR_0 prove this statement?"

`main` states the affirmative answer: every `L_2`-structure modeling `ATR_0` satisfies the
`F_σ` covering-reduction statement for `ℝ` (which is equivalent to syntactic provability in `ATR_0`
by Gödel's completeness theorem and the downward Löwenheim–Skolem theorem).

Conventions and definitions (following S. G. Simpson, *Subsystems of Second Order Arithmetic*):
* `L2Structure` is a two-sorted structure `(N, S, 0, 1, +, *, <)` for the language `L_2` of
  second-order arithmetic, with `N : Type` and nonempty `S ⊆ Set N` (Simpson, Definition I.2.2).
* `Term`, `Formula`, `evalTerm`, `evalFormula`, `IsDelta00`, `IsSigma01`, `IsPi01`, and
  `IsArithmetical` formalize the syntax, semantics, and arithmetical hierarchy of `L_2` (Simpson,
  Definition I.7.1). Bounded quantifiers `ballN` (`∀ v < t`) and `bexN` (`∃ v < t`) evaluate the
  bound term `t` in the enclosing environment, so `v` never captures occurrences in `t`.
* `ModelsRCA0` consists of the basic axioms of `L_2` (`ModelsBasic`, Simpson Definition I.2.4 /
  II.1.1), the `Σ⁰₁`-induction scheme (`ModelsSigma01Ind`), and the `Δ⁰₁`-comprehension scheme
  (`ModelsDelta01CA`), with arbitrary number and set parameters from the model.
* `ModelsATR0` adds the arithmetical transfinite recursion scheme (`ModelsATR`, Simpson
  Definitions V.1.1, V.2.1, V.2.4): for every arithmetical formula `θ(n, Z)` (with parameters) and
  every well-ordering `X ∈ M.S`, there exists a hierarchy `Y ∈ M.S` along `X` built by iterating
  `θ` on the predecessor sections `Y^j = {⟨n, i⟩ ∈ Y | i <_X j}`.
* Pairing uses the Cantor pairing relation `IsPair M a b p` (`2p = (a + b)(a + b + 1) + 2a`).
  Rationals `q : M.N` code `(a - b) / (c + 1)` via `IsTriple M a b c q`. Reals `IsReal M x` are
  coded sequences `x : M.N → ℚ_M` satisfying `|x(k) - x(k + m)| ≤ 1 / (k + 1)` (provably equivalent
  in `RCA_0` to rate `2^{-k}` in Simpson Definition II.4.4).
* An open set code `U ∈ M.S` is a set of rational pairs `⟨a, b⟩` representing
  `⋃_{⟨a, b⟩ ∈ U} (a, b)` (equivalent in `RCA_0` to rational open balls in Simpson Definition
  II.5.6). A closed set code `C` codes its open complement (`InClosed M x C := ¬ InOpen M x C`),
  an `F_σ`-set code `F` codes the union over `j : M.N` of the coded closed sets `Slice M F j`, and
  a finite sequence `(X_i)_{i ≤ n}` of `F_σ`-sets is coded by a single set `X ∈ M.S` via its slices
  `Slice M X i`.
* Dropped parts: the open-ended request "Computability-theoretic insights are also welcome!" and
  the informal edit "Does anyone know an elementary proof when the representations are not
  available, i.e. the sets are 'just closed'?" (which asks for an unspecified elementary proof
  outside the second-order coding framework) cannot be stated as a precise formal claim and are
  omitted.
-/

namespace OMA.S_mo_515131

/-- A two-sorted structure for the language `L_2` of second-order arithmetic
(Simpson, Definition I.2.2). -/
structure L2Structure where
  N : Type
  zero : N
  one : N
  add : N → N → N
  mul : N → N → N
  lt : N → N → Prop
  S : Set (Set N)
  S_nonempty : S.Nonempty

/-- Non-strict order `x ≤ y` in an `L_2`-structure. -/
def L2Structure.le (M : L2Structure) (x y : M.N) : Prop :=
  M.lt x y ∨ x = y

/-- First-order number terms of `L_2`. -/
inductive Term : Type
  | var : ℕ → Term
  | zero : Term
  | one : Term
  | add : Term → Term → Term
  | mul : Term → Term → Term

/-- Formulas of `L_2`, with explicit bounded number quantifiers `ballN` and `bexN`. -/
inductive Formula : Type
  | eq : Term → Term → Formula
  | lt : Term → Term → Formula
  | mem : Term → ℕ → Formula
  | bot : Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | ballN : ℕ → Term → Formula → Formula
  | bexN : ℕ → Term → Formula → Formula
  | exN : ℕ → Formula → Formula
  | allN : ℕ → Formula → Formula
  | exS : ℕ → Formula → Formula
  | allS : ℕ → Formula → Formula

/-- Evaluation of an `L_2`-term in `M` under a number-variable assignment `ν`. -/
def evalTerm (M : L2Structure) (ν : ℕ → M.N) : Term → M.N
  | .var k => ν k
  | .zero => M.zero
  | .one => M.one
  | .add t₁ t₂ => M.add (evalTerm M ν t₁) (evalTerm M ν t₂)
  | .mul t₁ t₂ => M.mul (evalTerm M ν t₁) (evalTerm M ν t₂)

/-- Satisfaction of an `L_2`-formula in `M` under number assignment `ν` and set assignment `σ`. -/
def evalFormula (M : L2Structure) (ν : ℕ → M.N) (σ : ℕ → Set M.N) : Formula → Prop
  | .eq t₁ t₂ => evalTerm M ν t₁ = evalTerm M ν t₂
  | .lt t₁ t₂ => M.lt (evalTerm M ν t₁) (evalTerm M ν t₂)
  | .mem t V => evalTerm M ν t ∈ σ V
  | .bot => False
  | .not φ => ¬ evalFormula M ν σ φ
  | .and φ ψ => evalFormula M ν σ φ ∧ evalFormula M ν σ ψ
  | .or φ ψ => evalFormula M ν σ φ ∨ evalFormula M ν σ ψ
  | .imp φ ψ => evalFormula M ν σ φ → evalFormula M ν σ ψ
  | .ballN v t φ =>
      ∀ a : M.N, M.lt a (evalTerm M ν t) → evalFormula M (Function.update ν v a) σ φ
  | .bexN v t φ =>
      ∃ a : M.N, M.lt a (evalTerm M ν t) ∧ evalFormula M (Function.update ν v a) σ φ
  | .exN v φ => ∃ a : M.N, evalFormula M (Function.update ν v a) σ φ
  | .allN v φ => ∀ a : M.N, evalFormula M (Function.update ν v a) σ φ
  | .exS V φ => ∃ A : Set M.N, A ∈ M.S ∧ evalFormula M ν (Function.update σ V A) φ
  | .allS V φ => ∀ A : Set M.N, A ∈ M.S → evalFormula M ν (Function.update σ V A) φ

/-- Bounded (`Δ⁰₀`) formulas: no unbounded number quantifiers and no set quantifiers. -/
def IsDelta00 : Formula → Prop
  | .eq _ _ => True
  | .lt _ _ => True
  | .mem _ _ => True
  | .bot => True
  | .not φ => IsDelta00 φ
  | .and φ ψ => IsDelta00 φ ∧ IsDelta00 ψ
  | .or φ ψ => IsDelta00 φ ∧ IsDelta00 ψ
  | .imp φ ψ => IsDelta00 φ ∧ IsDelta00 ψ
  | .ballN _ _ φ => IsDelta00 φ
  | .bexN _ _ φ => IsDelta00 φ
  | .exN _ _ => False
  | .allN _ _ => False
  | .exS _ _ => False
  | .allS _ _ => False

/-- `Σ⁰₁` formulas: a finite block of existential number quantifiers over a `Δ⁰₀` formula. -/
def IsSigma01 : Formula → Prop
  | .exN _ φ => IsSigma01 φ
  | φ => IsDelta00 φ

/-- `Π⁰₁` formulas: a finite block of universal number quantifiers over a `Δ⁰₀` formula. -/
def IsPi01 : Formula → Prop
  | .allN _ φ => IsPi01 φ
  | φ => IsDelta00 φ

/-- Arithmetical formulas: no second-order (set) quantifiers. -/
def IsArithmetical : Formula → Prop
  | .eq _ _ => True
  | .lt _ _ => True
  | .mem _ _ => True
  | .bot => True
  | .not φ => IsArithmetical φ
  | .and φ ψ => IsArithmetical φ ∧ IsArithmetical ψ
  | .or φ ψ => IsArithmetical φ ∧ IsArithmetical ψ
  | .imp φ ψ => IsArithmetical φ ∧ IsArithmetical ψ
  | .ballN _ _ φ => IsArithmetical φ
  | .bexN _ _ φ => IsArithmetical φ
  | .exN _ φ => IsArithmetical φ
  | .allN _ φ => IsArithmetical φ
  | .exS _ _ => False
  | .allS _ _ => False

/-- The basic arithmetic axioms of `L_2` (Simpson, Definition I.2.4 / II.1.1). -/
def ModelsBasic (M : L2Structure) : Prop :=
  (∀ n : M.N, M.add n M.one ≠ M.zero) ∧
  (∀ m n : M.N, M.add m M.one = M.add n M.one → m = n) ∧
  (∀ m : M.N, M.add m M.zero = m) ∧
  (∀ m n : M.N, M.add m (M.add n M.one) = M.add (M.add m n) M.one) ∧
  (∀ m : M.N, M.mul m M.zero = M.zero) ∧
  (∀ m n : M.N, M.mul m (M.add n M.one) = M.add (M.mul m n) m) ∧
  (∀ m : M.N, ¬ M.lt m M.zero) ∧
  (∀ m n : M.N, M.lt m (M.add n M.one) ↔ M.le m n)

/-- The `Σ⁰₁`-induction scheme with number and set parameters. -/
def ModelsSigma01Ind (M : L2Structure) : Prop :=
  ∀ (φ : Formula) (v : ℕ) (ν : ℕ → M.N) (σ : ℕ → Set M.N),
    (∀ i, σ i ∈ M.S) → IsSigma01 φ →
    evalFormula M (Function.update ν v M.zero) σ φ →
    (∀ n : M.N, evalFormula M (Function.update ν v n) σ φ →
      evalFormula M (Function.update ν v (M.add n M.one)) σ φ) →
    ∀ n : M.N, evalFormula M (Function.update ν v n) σ φ

/-- The `Δ⁰₁`-comprehension scheme with number and set parameters. -/
def ModelsDelta01CA (M : L2Structure) : Prop :=
  ∀ (φ ψ : Formula) (v : ℕ) (ν : ℕ → M.N) (σ : ℕ → Set M.N),
    (∀ i, σ i ∈ M.S) → IsSigma01 φ → IsPi01 ψ →
    (∀ n : M.N, evalFormula M (Function.update ν v n) σ φ ↔
      evalFormula M (Function.update ν v n) σ ψ) →
    {n : M.N | evalFormula M (Function.update ν v n) σ φ} ∈ M.S

/-- `M` is a model of `RCA_0` (Simpson, Definition II.1.1). -/
def ModelsRCA0 (M : L2Structure) : Prop :=
  ModelsBasic M ∧ ModelsSigma01Ind M ∧ ModelsDelta01CA M

/-- Cantor pairing relation `2 * p = (a + b) * (a + b + 1) + 2 * a` in `M`. -/
def IsPair (M : L2Structure) (a b p : M.N) : Prop :=
  let two := M.add M.one M.one
  M.mul two p = M.add (M.mul (M.add a b) (M.add (M.add a b) M.one)) (M.mul two a)

/-- The pair `⟨a, b⟩` belongs to `X`. -/
def PairIn (M : L2Structure) (a b : M.N) (X : Set M.N) : Prop :=
  ∃ p : M.N, IsPair M a b p ∧ p ∈ X

/-- Nested triple coding `⟨a, ⟨b, c⟩⟩ = p`. -/
def IsTriple (M : L2Structure) (a b c p : M.N) : Prop :=
  ∃ q : M.N, IsPair M b c q ∧ IsPair M a q p

/-- `f` codes a total function `M.N → M.N` as a set of pairs `⟨k, v⟩`. -/
def IsFunc (M : L2Structure) (f : Set M.N) : Prop :=
  ∀ k : M.N, ∃! v : M.N, PairIn M k v f

/-- `X` codes a reflexive linear ordering on its field `{i | ⟨i, i⟩ ∈ X}`
(Simpson, Definition V.1.1). -/
def IsLO (M : L2Structure) (X : Set M.N) : Prop :=
  (∀ i j : M.N, PairIn M i j X → PairIn M i i X ∧ PairIn M j j X) ∧
  (∀ i j : M.N, PairIn M i j X → PairIn M j i X → i = j) ∧
  (∀ i j k : M.N, PairIn M i j X → PairIn M j k X → PairIn M i k X) ∧
  (∀ i j : M.N, PairIn M i i X → PairIn M j j X → PairIn M i j X ∨ PairIn M j i X)

/-- Strict inequality `i <_X j` induced by a linear ordering `X`. -/
def StrictLt (M : L2Structure) (X : Set M.N) (i j : M.N) : Prop :=
  PairIn M i j X ∧ i ≠ j

/-- `X` codes a well-ordering in `M`: a linear ordering with no infinite descending sequence
in `M.S` (Simpson, Definition V.1.1). -/
def IsWO (M : L2Structure) (X : Set M.N) : Prop :=
  IsLO M X ∧
  ∀ f : Set M.N, f ∈ M.S → IsFunc M f →
    ¬ ∀ k : M.N, ∃ a b : M.N,
      PairIn M k a f ∧ PairIn M (M.add k M.one) b f ∧ StrictLt M X b a

/-- The predecessor section `Y^j = {⟨n, i⟩ ∈ Y | i <_X j}` (Simpson, Definition V.2.1). -/
def PredSection (M : L2Structure) (X Y : Set M.N) (j : M.N) : Set M.N :=
  {p : M.N | p ∈ Y ∧ ∃ n i : M.N, IsPair M n i p ∧ StrictLt M X i j}

/-- `Y` is a `θ`-hierarchy along `X` (Simpson, Definition V.2.1). -/
def IsHierarchy (M : L2Structure) (θ : Formula) (vn vZ : ℕ)
    (ν : ℕ → M.N) (σ : ℕ → Set M.N) (X Y : Set M.N) : Prop :=
  IsLO M X ∧
  ∀ n j : M.N,
    PairIn M n j Y ↔
      (PairIn M j j X ∧
       evalFormula M (Function.update ν vn n)
         (Function.update σ vZ (PredSection M X Y j)) θ)

/-- The arithmetical transfinite recursion scheme (Simpson, Definition V.2.4). -/
def ModelsATR (M : L2Structure) : Prop :=
  ∀ (θ : Formula) (vn vZ : ℕ) (ν : ℕ → M.N) (σ : ℕ → Set M.N) (X : Set M.N),
    (∀ i, σ i ∈ M.S) → IsArithmetical θ → X ∈ M.S → IsWO M X →
    ∃ Y : Set M.N, Y ∈ M.S ∧ IsHierarchy M θ vn vZ ν σ X Y

/-- `M` is a model of `ATR_0` (Simpson, Definition V.2.4). -/
def ModelsATR0 (M : L2Structure) : Prop :=
  ModelsRCA0 M ∧ ModelsATR M

/-- Rational codes: `q : M.N` codes `(a - b) / (c + 1)` when `IsTriple M a b c q`.
`RatDistLeInv M q₁ q₂ k` expresses `|q₁ - q₂| ≤ 1 / (k + 1)`. -/
def RatDistLeInv (M : L2Structure) (q₁ q₂ k : M.N) : Prop :=
  ∃ a₁ b₁ c₁ a₂ b₂ c₂ : M.N,
    IsTriple M a₁ b₁ c₁ q₁ ∧ IsTriple M a₂ b₂ c₂ q₂ ∧
    let d₁ := M.add c₁ M.one
    let d₂ := M.add c₂ M.one
    let L := M.add (M.mul a₁ d₂) (M.mul b₂ d₁)
    let R := M.add (M.mul a₂ d₁) (M.mul b₁ d₂)
    let D := M.mul d₁ d₂
    let kp := M.add k M.one
    M.le (M.mul L kp) (M.add (M.mul R kp) D) ∧
    M.le (M.mul R kp) (M.add (M.mul L kp) D)

/-- `RatAddInvLt M q₁ k q₂` expresses `q₁ + 1 / (k + 1) < q₂`. -/
def RatAddInvLt (M : L2Structure) (q₁ k q₂ : M.N) : Prop :=
  ∃ a₁ b₁ c₁ a₂ b₂ c₂ : M.N,
    IsTriple M a₁ b₁ c₁ q₁ ∧ IsTriple M a₂ b₂ c₂ q₂ ∧
    let d₁ := M.add c₁ M.one
    let d₂ := M.add c₂ M.one
    let L := M.add (M.mul a₁ d₂) (M.mul b₂ d₁)
    let R := M.add (M.mul a₂ d₁) (M.mul b₁ d₂)
    let D := M.mul d₁ d₂
    let kp := M.add k M.one
    M.lt (M.add (M.mul L kp) D) (M.mul R kp)

/-- A coded real number in `M`: a set `x ∈ M.S` coding a sequence `M.N → ℚ_M` such that
`|x(k) - x(k + m)| ≤ 1 / (k + 1)` for all `k, m : M.N`. -/
def IsReal (M : L2Structure) (x : Set M.N) : Prop :=
  x ∈ M.S ∧ IsFunc M x ∧
  ∀ k m q₁ q₂ : M.N,
    PairIn M k q₁ x → PairIn M (M.add k m) q₂ x → RatDistLeInv M q₁ q₂ k

/-- Strict inequality `q < x` between a coded rational `q` and a coded real `x`. -/
def RatLtReal (M : L2Structure) (q : M.N) (x : Set M.N) : Prop :=
  ∃ k r : M.N, PairIn M k r x ∧ RatAddInvLt M q k r

/-- Strict inequality `x < q` between a coded real `x` and a coded rational `q`. -/
def RealLtRat (M : L2Structure) (x : Set M.N) (q : M.N) : Prop :=
  ∃ k r : M.N, PairIn M k r x ∧ RatAddInvLt M r k q

/-- Membership of a coded real `x` in the open set coded by `U : Set M.N`
(representing `⋃_{⟨a, b⟩ ∈ U} (a, b)`). -/
def InOpen (M : L2Structure) (x U : Set M.N) : Prop :=
  ∃ a b : M.N, PairIn M a b U ∧ RatLtReal M a x ∧ RealLtRat M x b

/-- The `j`-th slice `{m | ⟨j, m⟩ ∈ F}` of a set `F`. -/
def Slice (M : L2Structure) (F : Set M.N) (j : M.N) : Set M.N :=
  {m : M.N | PairIn M j m F}

/-- Membership of a coded real `x` in the closed set coded by `C : Set M.N`
(a code for its open complement; Simpson, Definition II.5.6). -/
def InClosed (M : L2Structure) (x C : Set M.N) : Prop :=
  ¬ InOpen M x C

/-- Membership of a coded real `x` in the `F_σ`-set coded by `F : Set M.N`
(the union over `j : M.N` of the coded closed sets `Slice M F j`). -/
def InFSigma (M : L2Structure) (x F : Set M.N) : Prop :=
  ∃ j : M.N, InClosed M x (Slice M F j)

/-- The `F_σ` covering-reduction statement in an `L_2`-structure `M`: for every `n : M.N` and
every coded sequence `(X_i)_{i ≤ n}` of `F_σ`-sets covering `ℝ_M`, there exists a coded sequence
`(Y_i)_{i ≤ n}` of pairwise disjoint `F_σ`-sets covering `ℝ_M` with `Y_i ⊆ X_i` for all `i ≤ n`. -/
def FSigmaCoverReduction (M : L2Structure) : Prop :=
  ∀ (n : M.N) (X : Set M.N), X ∈ M.S →
    (∀ x : Set M.N, IsReal M x → ∃ i : M.N, M.le i n ∧ InFSigma M x (Slice M X i)) →
    ∃ Y : Set M.N, Y ∈ M.S ∧
      (∀ i j : M.N, M.le i n → M.le j n → i ≠ j →
        ∀ x : Set M.N, IsReal M x →
          ¬ (InFSigma M x (Slice M Y i) ∧ InFSigma M x (Slice M Y j))) ∧
      (∀ x : Set M.N, IsReal M x → ∃ i : M.N, M.le i n ∧ InFSigma M x (Slice M Y i)) ∧
      (∀ i : M.N, M.le i n → ∀ x : Set M.N, IsReal M x →
        InFSigma M x (Slice M Y i) → InFSigma M x (Slice M X i))

/-- `ATR_0` proves that every finite cover of `ℝ` by coded `F_σ`-sets refines to a pairwise
disjoint cover by coded `F_σ`-sets. -/
theorem main : ∀ M : L2Structure, ModelsATR0 M → FSigmaCoverReduction M := by
  sorry

end OMA.S_mo_515131
