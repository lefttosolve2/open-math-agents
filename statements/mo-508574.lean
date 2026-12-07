import Mathlib

/-!
# How strong can certain analogues of ZFC be?

Source: https://mathoverflow.net/questions/508574
Author: Noah Schweber

The post defines a `ZFC`-scheme as a first-order `{∈, U}`-sentence `Φ` (with `U` a unary predicate
symbol) such that for every two-variable first-order `{∈}`-formula `ψ(x, y)`, `ZFC` proves
`∀ y, Φ_{ψ/U}`, where `Φ_{ψ/U}` replaces each occurrence of `U(-)` in `Φ` with `ψ(-, y)`. A nice
logic `L` is a set-sized regular logic (in the sense of Barwise–Feferman, Ch. II, Defs. 1.1.1 and
1.2.1: isomorphism-invariant, closed under reduct/expansion and symbol renaming, of bounded
occurrence cardinal, containing `FOL`, and closed under negation, conjunction, existential
quantification, relativization, and substitution of definable functions) additionally admitting
unary predicate substitution: for every signature `Σ`, one-variable `φ ∈ L[Σ]`, and sentence
`ψ ∈ L[Σ ⊔ {U}]`, there is `ψ^U_φ ∈ L[Σ]` holding in `M` iff `M[U ↦ φ^M] ⊨ ψ`.

Given a `ZFC`-scheme `Φ` and a nice logic `L`, let `[Φ : L]` denote the class of ordinals `λ` such
that `(V_λ, ∈)` satisfies first-order `ZFC` together with the `L`-scheme asserting `Φ` for all
`L`-definable-with-parameters classes over `(V_λ, ∈)`. The question asks whether there exists a
`ZFC`-scheme `Φ` such that:
(i) for every nice logic `L`, `[Φ : L]` is unbounded in `Ord`, and
(ii) for every stationary class of ordinals `Λ`, there is a nice logic `L` with `[Φ : L] ⊆ Λ`.

Conventions: sets live in `ZFSet.{0}` with ordinals `Ordinal.{0}` and classes `Set _`, which models
Kelley–Morse class theory with class choice (`KM⁺`). Following Barwise–Feferman (Ch. II, Sec. 1.2),
formulas with free variables over a set-sized signature `τ : FirstOrder.Language.{0, 0}` are
represented as sentences over `τ` expanded by fresh constant symbols, and `ZFC ⊢ θ` is expressed by
semantic consequence from `zfcTheory` (equivalent by first-order completeness). Vopenka's principle
is not added as an unprovable premise to `main` so that both affirmation and refutation in the
ambient class universe are faithfully represented.
-/

namespace OMA.S_mo_508574

open Cardinal FirstOrder FirstOrder.Language
open scoped FirstOrder

/-- Relation symbols of the language `{∈}` of set theory: a single binary membership relation. -/
inductive SetRel : ℕ → Type 0
  | mem : SetRel 2

/-- The first-order language `{∈}` of set theory. -/
def setLang : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, SetRel⟩

/-- A single fresh `m`-ary symbol at arity `m`. -/
inductive FreshAt (m : ℕ) : ℕ → Type 0
  | sym : FreshAt m m

/-- Fresh constant symbols indexed by `Fin k` at arity `0`. -/
inductive FreshConsts (k : ℕ) : ℕ → Type 0
  | sym : Fin k → FreshConsts k 0

/-- Signature `τ` expanded by one fresh constant symbol. -/
def addConst (τ : FirstOrder.Language.{0, 0}) : FirstOrder.Language.{0, 0} :=
  ⟨fun n => τ.Functions n ⊕ FreshAt 0 n, τ.Relations⟩

/-- Signature `τ` expanded by `k` fresh constant symbols. -/
def addConsts (τ : FirstOrder.Language.{0, 0}) (k : ℕ) : FirstOrder.Language.{0, 0} :=
  ⟨fun n => τ.Functions n ⊕ FreshConsts k n, τ.Relations⟩

/-- Signature `τ` expanded by one fresh `m`-ary function symbol. -/
def addFunc (τ : FirstOrder.Language.{0, 0}) (m : ℕ) : FirstOrder.Language.{0, 0} :=
  ⟨fun n => τ.Functions n ⊕ FreshAt m n, τ.Relations⟩

/-- Signature `τ` expanded by one fresh unary predicate symbol `U`. -/
def addUnaryRel (τ : FirstOrder.Language.{0, 0}) : FirstOrder.Language.{0, 0} :=
  ⟨τ.Functions, fun n => τ.Relations n ⊕ FreshAt 1 n⟩

/-- The first-order language `{∈, U}` with one additional unary predicate symbol `U`. -/
abbrev setULang : FirstOrder.Language.{0, 0} :=
  addUnaryRel setLang

/-- Expansion of a `τ`-structure `M` interpreting the fresh constant as `a`. -/
abbrev withConst {τ : FirstOrder.Language.{0, 0}} (M : Type 0) [S : τ.Structure M] (a : M) :
    (addConst τ).Structure M where
  funMap
    | Sum.inl f, v => S.funMap f v
    | Sum.inr FreshAt.sym, _ => a
  RelMap r v := S.RelMap r v

/-- Expansion of a `τ`-structure `M` interpreting `k` fresh constants via `p : Fin k → M`. -/
abbrev withConsts {τ : FirstOrder.Language.{0, 0}} (M : Type 0) [S : τ.Structure M] {k : ℕ}
    (p : Fin k → M) : (addConsts τ k).Structure M where
  funMap
    | Sum.inl f, v => S.funMap f v
    | Sum.inr (FreshConsts.sym i), _ => p i
  RelMap r v := S.RelMap r v

/-- Expansion of a `τ`-structure `M` interpreting the fresh `m`-ary function symbol as `F`. -/
abbrev withFunc {τ : FirstOrder.Language.{0, 0}} (M : Type 0) [S : τ.Structure M] {m : ℕ}
    (F : (Fin m → M) → M) : (addFunc τ m).Structure M where
  funMap
    | Sum.inl f, v => S.funMap f v
    | Sum.inr FreshAt.sym, v => F v
  RelMap r v := S.RelMap r v

/-- Expansion of a `τ`-structure `M` interpreting the fresh unary predicate `U` as `A ⊆ M`. -/
abbrev withUnaryRel {τ : FirstOrder.Language.{0, 0}} (M : Type 0) [S : τ.Structure M]
    (A : Set M) : (addUnaryRel τ).Structure M where
  funMap f v := S.funMap f v
  RelMap
    | Sum.inl r, v => S.RelMap r v
    | Sum.inr FreshAt.sym, v => v 0 ∈ A

/-- Reduct of a `τ'`-structure `M` along a language morphism `f : τ →ᴸ τ'`. -/
abbrev reductStructure {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ') (M : Type 0)
    [S : τ'.Structure M] : τ.Structure M where
  funMap g v := S.funMap (f.onFunction g) v
  RelMap r v := S.RelMap (f.onRelation r) v

/-- A language morphism `f : τ →ᴸ τ'` is symbol-injective if it injects functions and relations. -/
def IsSymbolInjective {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ') : Prop :=
  (∀ n, Function.Injective (f.onFunction (n := n))) ∧
    (∀ n, Function.Injective (f.onRelation (n := n)))

/-- Inclusion morphism `τ →ᴸ addConsts τ k`. -/
def addConstsIncl (τ : FirstOrder.Language.{0, 0}) (k : ℕ) : τ →ᴸ addConsts τ k where
  onFunction _ g := Sum.inl g
  onRelation _ r := r

/-- Lift of a language morphism `f : τ →ᴸ τ'` to `addUnaryRel τ →ᴸ addUnaryRel τ'`. -/
def liftAddUnaryRel {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ') :
    addUnaryRel τ →ᴸ addUnaryRel τ' where
  onFunction _ g := f.onFunction g
  onRelation
    | _, Sum.inl r => Sum.inl (f.onRelation r)
    | _, Sum.inr u => Sum.inr u

/-- Total cardinality of the symbol set of a signature `τ`. -/
def symbolCard (τ : FirstOrder.Language.{0, 0}) : Cardinal.{0} :=
  Cardinal.sum (fun n : ℕ => #(τ.Functions n)) +
    Cardinal.sum (fun n : ℕ => #(τ.Relations n))

/-- A subset `D ⊆ M` is a relativization domain if nonempty and closed under `τ`-functions. -/
def IsRelDomain {τ : FirstOrder.Language.{0, 0}} (M : Type 0) [S : τ.Structure M]
    (D : Set M) : Prop :=
  D.Nonempty ∧
    ∀ (n : ℕ) (f : τ.Functions n) (v : Fin n → M), (∀ i, v i ∈ D) → S.funMap f v ∈ D

/-- Induced `τ`-structure on a relativization domain `D ⊆ M`. -/
abbrev relStructure {τ : FirstOrder.Language.{0, 0}} {M : Type 0} [S : τ.Structure M]
    {D : Set M} (hD : @IsRelDomain τ M S D) : τ.Structure D where
  funMap f v := ⟨S.funMap f (fun i => (v i).val), hD.2 _ f _ (fun i => (v i).property)⟩
  RelMap r v := S.RelMap r (fun i => (v i).val)

/-- A set-sized regular logic containing `FOL` with unary predicate substitution ("nice logic"). -/
structure NiceLogic where
  Sent : FirstOrder.Language.{0, 0} → Type 0
  Sat :
    ∀ {τ : FirstOrder.Language.{0, 0}} (M : Type 0) [Nonempty M] [τ.Structure M],
      Sent τ → Prop
  sat_iso :
    ∀ {τ : FirstOrder.Language.{0, 0}} {M N : Type 0} [Nonempty M] [Nonempty N]
      [τ.Structure M] [τ.Structure N], Nonempty (M ≃[τ] N) → ∀ φ : Sent τ,
      Sat N φ ↔ Sat M φ
  map :
    ∀ {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ'),
      IsSymbolInjective f → Sent τ → Sent τ'
  sat_map :
    ∀ {τ τ' : FirstOrder.Language.{0, 0}} (f : τ →ᴸ τ') (hf : IsSymbolInjective f)
      (M : Type 0) [Nonempty M] [τ'.Structure M] (φ : Sent τ),
      Sat M (map f hf φ) ↔ @Sat τ M _ (reductStructure f M) φ
  occurrence :
    ∃ κ : Cardinal.{0}, ℵ₀ ≤ κ ∧
      ∀ (τ : FirstOrder.Language.{0, 0}) (φ : Sent τ),
        ∃ (τ₀ : FirstOrder.Language.{0, 0}) (f : τ₀ →ᴸ τ)
          (hf : IsSymbolInjective f) (φ₀ : Sent τ₀),
          symbolCard τ₀ < κ ∧
            ∀ (M : Type 0) [Nonempty M] [τ.Structure M], Sat M φ ↔ Sat M (map f hf φ₀)
  hasFOL :
    ∀ {τ : FirstOrder.Language.{0, 0}} (θ : τ.Sentence),
      ∃ φ : Sent τ, ∀ (M : Type 0) [Nonempty M] [τ.Structure M], Sat M φ ↔ M ⊨ θ
  hasNot :
    ∀ {τ : FirstOrder.Language.{0, 0}} (φ : Sent τ),
      ∃ ψ : Sent τ, ∀ (M : Type 0) [Nonempty M] [τ.Structure M], Sat M ψ ↔ ¬ Sat M φ
  hasAnd :
    ∀ {τ : FirstOrder.Language.{0, 0}} (φ₁ φ₂ : Sent τ),
      ∃ ψ : Sent τ, ∀ (M : Type 0) [Nonempty M] [τ.Structure M],
        Sat M ψ ↔ Sat M φ₁ ∧ Sat M φ₂
  hasEx :
    ∀ {τ : FirstOrder.Language.{0, 0}} (φ : Sent (addConst τ)),
      ∃ ψ : Sent τ, ∀ (M : Type 0) [Nonempty M] [τ.Structure M],
        Sat M ψ ↔ ∃ a : M, @Sat (addConst τ) M _ (withConst M a) φ
  hasRelativize :
    ∀ {τ : FirstOrder.Language.{0, 0}} (θ : Sent (addConst τ)) (φ : Sent τ),
      ∃ ψ : Sent τ, ∀ (M : Type 0) [Nonempty M] [τ.Structure M]
        (hD : IsRelDomain M {a : M | @Sat (addConst τ) M _ (withConst M a) θ}),
        Sat M ψ ↔
          @Sat τ {a : M // @Sat (addConst τ) M _ (withConst M a) θ}
            hD.1.to_subtype (relStructure hD) φ
  hasSubstFunc :
    ∀ {τ : FirstOrder.Language.{0, 0}} (m : ℕ) (χ : Sent (addConsts τ (m + 1)))
      (φ : Sent (addFunc τ m)),
      ∃ ψ : Sent τ, ∀ (M : Type 0) [Nonempty M] [τ.Structure M]
        (F : (Fin m → M) → M),
        (∀ (v : Fin m → M) (y : M),
          @Sat (addConsts τ (m + 1)) M _ (withConsts M (Fin.snoc v y)) χ ↔ y = F v) →
        (Sat M ψ ↔ @Sat (addFunc τ m) M _ (withFunc M F) φ)
  hasSubstUnary :
    ∀ {τ : FirstOrder.Language.{0, 0}} (φ : Sent (addConst τ)) (ψ : Sent (addUnaryRel τ)),
      ∃ χ : Sent τ, ∀ (M : Type 0) [Nonempty M] [τ.Structure M],
        Sat M χ ↔
          @Sat (addUnaryRel τ) M _
            (withUnaryRel M {a : M | @Sat (addConst τ) M _ (withConst M a) φ}) ψ

/-- Atomic membership formula `t₁ ∈ t₂` in `setLang`. -/
def memF {α : Type 0} {n : ℕ} (t₁ t₂ : setLang.Term (α ⊕ Fin n)) :
    setLang.BoundedFormula α n :=
  BoundedFormula.rel SetRel.mem ![t₁, t₂]

/-- Bound variable `i` as a `setLang`-term. -/
def bv {α : Type 0} {n : ℕ} (i : Fin n) : setLang.Term (α ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Shift a `setLang`-term when substituting `u` for bound variable `0` at outer depth `k`. -/
def shiftSetTerm {α : Type 0} {k m : ℕ} (u : setLang.Term (α ⊕ Fin k)) :
    setLang.Term (α ⊕ Fin (1 + m)) → setLang.Term (α ⊕ Fin (k + m))
  | .var (Sum.inl a) => .var (Sum.inl a)
  | .var (Sum.inr ⟨0, _⟩) => u.relabel (Sum.map id (Fin.castAdd m))
  | .var (Sum.inr ⟨j + 1, hj⟩) =>
    .var (Sum.inr ⟨k + j,
      Nat.add_lt_add_left (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_eq hj (Nat.add_comm 1 m))) k⟩)
  | .func f _ => Empty.elim f

/-- Substitute `u` for the first bound variable of `ψ : setLang.BoundedFormula α (1 + m)`. -/
def substBound0 {α : Type 0} {k : ℕ} (u : setLang.Term (α ⊕ Fin k)) :
    ∀ {m : ℕ}, setLang.BoundedFormula α (1 + m) → setLang.BoundedFormula α (k + m)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (shiftSetTerm u t₁) (shiftSetTerm u t₂)
  | _, .rel r ts => .rel r (fun i => shiftSetTerm u (ts i))
  | _, .imp f₁ f₂ => .imp (substBound0 u f₁) (substBound0 u f₂)
  | m, .all f => .all (@substBound0 α k u (m + 1) f)

/-- Shift two bound variables `(0, 1)` into `u₀, u₁` at outer depth `k`. -/
def shiftSetTerm2 {α : Type 0} {k m : ℕ} (u₀ u₁ : setLang.Term (α ⊕ Fin k)) :
    setLang.Term (α ⊕ Fin (2 + m)) → setLang.Term (α ⊕ Fin (k + m))
  | .var (Sum.inl a) => .var (Sum.inl a)
  | .var (Sum.inr ⟨0, _⟩) => u₀.relabel (Sum.map id (Fin.castAdd m))
  | .var (Sum.inr ⟨1, _⟩) => u₁.relabel (Sum.map id (Fin.castAdd m))
  | .var (Sum.inr ⟨j + 2, hj⟩) =>
    .var (Sum.inr ⟨k + j,
      Nat.add_lt_add_left
        (Nat.lt_of_add_lt_add_right (Nat.lt_of_lt_of_eq hj (Nat.add_comm 2 m))) k⟩)
  | .func f _ => Empty.elim f

/-- Substitute `u₀, u₁` for the first two bound variables of `ψ`. -/
def substBound01 {α : Type 0} {k : ℕ} (u₀ u₁ : setLang.Term (α ⊕ Fin k)) :
    ∀ {m : ℕ}, setLang.BoundedFormula α (2 + m) → setLang.BoundedFormula α (k + m)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (shiftSetTerm2 u₀ u₁ t₁) (shiftSetTerm2 u₀ u₁ t₂)
  | _, .rel r ts => .rel r (fun i => shiftSetTerm2 u₀ u₁ (ts i))
  | _, .imp f₁ f₂ => .imp (substBound01 u₀ u₁ f₁) (substBound01 u₀ u₁ f₂)
  | m, .all f => .all (@substBound01 α k u₀ u₁ (m + 1) f)

/-- Universal closure over all `k` free parameter variables `Fin k`. -/
def closeParams : ∀ {k : ℕ}, setLang.Formula (Fin k) → setLang.Sentence
  | 0, φ => φ.relabel Fin.elim0
  | k + 1, φ =>
    closeParams (BoundedFormula.all
      (@BoundedFormula.relabel setLang (Fin (k + 1)) (Fin k) 1
        (Fin.lastCases (Sum.inr (0 : Fin 1)) (fun i => Sum.inl i)) 0 φ))

/-- Separation instance for `φ(x; p₁, …, p_k)`. -/
def zfcSep {k : ℕ} (φ : setLang.BoundedFormula (Fin k) 1) : setLang.Sentence :=
  closeParams (∀' ∃' ∀'
    (memF (bv (n := 3) 2) (bv 1) ⇔
      (memF (bv 2) (bv 0) ⊓ substBound0 (k := 3) (m := 0) (bv 2) φ)))

/-- Replacement instance for `φ(x, y; p₁, …, p_k)`. -/
def zfcRep {k : ℕ} (φ : setLang.BoundedFormula (Fin k) 2) : setLang.Sentence :=
  closeParams
    ((∀' ∀' ∀'
      (substBound01 (k := 3) (m := 0) (bv 0) (bv 1) φ ⟹
        (substBound01 (k := 3) (m := 0) (bv 0) (bv 2) φ ⟹ (bv (n := 3) 1 =' bv 2)))) ⟹
      ∀' ∃' ∀'
        (memF (bv (n := 3) 2) (bv 1) ⇔
          ∃' (memF (bv (n := 4) 3) (bv 0) ⊓ substBound01 (k := 4) (m := 0) (bv 3) (bv 2) φ)))

/-- Finite non-schema axioms of first-order `ZFC` in `{∈}` (extensionality, empty set, pairing,
union, power set, infinity, foundation, and choice). -/
def zfcBaseAxioms : setLang.Theory :=
  let axExt : setLang.Sentence :=
    ∀' ∀' ((∀' (memF (bv (n := 3) 2) (bv 0) ⇔ memF (bv 2) (bv 1))) ⟹ (bv (n := 2) 0 =' bv 1))
  let axEmpty : setLang.Sentence :=
    ∃' ∀' (BoundedFormula.not (memF (bv (n := 2) 1) (bv 0)))
  let axPair : setLang.Sentence :=
    ∀' ∀' ∃' ∀' (memF (bv (n := 4) 3) (bv 2) ⇔ ((bv 3 =' bv 0) ⊔ (bv 3 =' bv 1)))
  let axUnion : setLang.Sentence :=
    ∀' ∃' ∀' (memF (bv (n := 3) 2) (bv 1) ⇔
      ∃' (memF (bv (n := 4) 3) (bv 0) ⊓ memF (bv 2) (bv 3)))
  let axPow : setLang.Sentence :=
    ∀' ∃' ∀' (memF (bv (n := 3) 2) (bv 1) ⇔
      ∀' (memF (bv (n := 4) 3) (bv 2) ⟹ memF (bv 3) (bv 0)))
  let axInf : setLang.Sentence :=
    ∃' ((∃' ((∀' (BoundedFormula.not (memF (bv (n := 3) 2) (bv 1)))) ⊓
        memF (bv (n := 2) 1) (bv 0))) ⊓
      ∀' (memF (bv (n := 2) 1) (bv 0) ⟹
        ∃' ((∀' (memF (bv (n := 4) 3) (bv 2) ⇔ (memF (bv 3) (bv 1) ⊔ (bv 3 =' bv 1)))) ⊓
          memF (bv (n := 3) 2) (bv 0))))
  let axReg : setLang.Sentence :=
    ∀' ((∃' memF (bv (n := 2) 1) (bv 0)) ⟹
      ∃' (memF (bv (n := 2) 1) (bv 0) ⊓
        ∀' (memF (bv (n := 3) 2) (bv 1) ⟹ BoundedFormula.not (memF (bv 2) (bv 0)))))
  let axChoice : setLang.Sentence :=
    ∀' ((∀' (memF (bv (n := 2) 1) (bv 0) ⟹ ∃' memF (bv (n := 3) 2) (bv 1))) ⟹
      ((∀' ∀' (memF (bv (n := 3) 1) (bv 0) ⟹ (memF (bv 2) (bv 0) ⟹
        ((∃' (memF (bv (n := 4) 3) (bv 1) ⊓ memF (bv 3) (bv 2))) ⟹ (bv 1 =' bv 2))))) ⟹
        ∃' ∀' (memF (bv (n := 3) 2) (bv 0) ⟹
          ∃' (memF (bv (n := 4) 3) (bv 2) ⊓ memF (bv 3) (bv 1) ⊓
            ∀' ((memF (bv (n := 5) 4) (bv 2) ⊓ memF (bv 4) (bv 1)) ⟹ (bv 4 =' bv 3))))))
  {axExt, axEmpty, axPair, axUnion, axPow, axInf, axReg, axChoice}

/-- The standard first-order theory `ZFC` in `{∈}`. -/
def zfcTheory : setLang.Theory :=
  zfcBaseAxioms ∪
    {θ | ∃ (k : ℕ) (φ : setLang.BoundedFormula (Fin k) 1), θ = zfcSep φ} ∪
    {θ | ∃ (k : ℕ) (φ : setLang.BoundedFormula (Fin k) 2), θ = zfcRep φ}

/-- Reinterpret a closed `{∈, U}`-term as a `setLang`-term with parameter variable `Fin 1`. -/
def castSetUTerm {k : ℕ} :
    setULang.Term (Empty ⊕ Fin k) → setLang.Term (Fin 1 ⊕ Fin k)
  | .var (Sum.inl e) => Empty.elim e
  | .var (Sum.inr i) => .var (Sum.inr i)
  | .func f _ => Empty.elim f

/-- Replace each occurrence of `U(t)` in `Φ` with `ψ(t, y)` (parameter `y : Fin 1`). -/
def substUnaryFOL (ψ : setLang.BoundedFormula (Fin 1) 1) :
    ∀ {k : ℕ}, setULang.BoundedFormula Empty k → setLang.BoundedFormula (Fin 1) k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (castSetUTerm t₁) (castSetUTerm t₂)
  | _, .rel (Sum.inl r) ts => .rel r (fun i => castSetUTerm (ts i))
  | _, .rel (Sum.inr FreshAt.sym) ts => substBound0 (m := 0) (castSetUTerm (ts 0)) ψ
  | _, .imp f₁ f₂ => .imp (substUnaryFOL ψ f₁) (substUnaryFOL ψ f₂)
  | _, .all f => .all (substUnaryFOL ψ f)

/-- The `{∈}`-sentence `∀ y, Φ_{ψ(-, y)/U}` obtained from `Φ` and a two-variable formula `ψ`. -/
def schemeInstance (Φ : setULang.Sentence) (ψ : setLang.BoundedFormula (Fin 1) 1) :
    setLang.Sentence :=
  closeParams (substUnaryFOL ψ Φ)

/-- `Φ` is a `ZFC`-scheme if `ZFC ⊢ ∀ y, Φ_{ψ/U}` for every two-variable `{∈}`-formula `ψ`. -/
def IsZFCScheme (Φ : setULang.Sentence) : Prop :=
  ∀ ψ : setLang.BoundedFormula (Fin 1) 1,
    ∀ (M : Type 0) [Nonempty M] [setLang.Structure M],
      M ⊨ zfcTheory → M ⊨ schemeInstance Φ ψ

/-- Small carrier type representing the von Neumann hierarchy stage `V_λ`. -/
abbrev VStage (lam : Ordinal.{0}) : Type 0 :=
  Shrink.{0} (ZFSet.vonNeumann lam)

/-- Standard `{∈}`-structure on `V_λ`. -/
noncomputable abbrev vStageStructure (lam : Ordinal.{0}) : setLang.Structure (VStage lam) where
  funMap f := Empty.elim f
  RelMap
    | SetRel.mem, v =>
      ((equivShrink (ZFSet.vonNeumann lam)).symm (v 0)).val ∈
        ((equivShrink (ZFSet.vonNeumann lam)).symm (v 1)).val

/-- The class `[Φ : L]` of ordinals `λ` such that `(V_λ, ∈)` models `ZFC` plus the `L`-scheme `Φ`
for all `L`-definable-with-parameters classes. -/
def schemeLevels (Φ : setULang.Sentence) (L : NiceLogic) : Set Ordinal.{0} :=
  {lam : Ordinal.{0} |
    ∃ hne : Nonempty (VStage lam),
      @Theory.Model setLang (VStage lam) (vStageStructure lam) zfcTheory ∧
      ∀ (k : ℕ) (φ : L.Sent (addConst (addConsts setLang k)))
        (ψ : L.Sent setULang),
        (∀ (M : Type 0) [Nonempty M] [setULang.Structure M], L.Sat M ψ ↔ M ⊨ Φ) →
        ∀ (hf : IsSymbolInjective (liftAddUnaryRel (addConstsIncl setLang k)))
          (χ : L.Sent (addConsts setLang k)),
          (∀ (M : Type 0) [Nonempty M] [(addConsts setLang k).Structure M],
            L.Sat M χ ↔
              @NiceLogic.Sat L (addUnaryRel (addConsts setLang k)) M _
                (withUnaryRel M
                  {a : M | @NiceLogic.Sat L (addConst (addConsts setLang k)) M _
                    (withConst M a) φ})
                (L.map (liftAddUnaryRel (addConstsIncl setLang k)) hf ψ)) →
          ∀ p : Fin k → VStage lam,
            @NiceLogic.Sat L (addConsts setLang k) (VStage lam) hne
              (@withConsts setLang (VStage lam) (vStageStructure lam) k p) χ}

/-- A class of ordinals is unbounded in `Ord`. -/
def IsUnboundedClass (A : Set Ordinal.{0}) : Prop :=
  ∀ α : Ordinal.{0}, ∃ β ∈ A, α < β

/-- A class of ordinals is closed in `Ord` if it contains the supremum of every nonempty
set-bounded subclass. -/
def IsClosedClass (C : Set Ordinal.{0}) : Prop :=
  ∀ s : Set Ordinal.{0}, s.Nonempty → BddAbove s → s ⊆ C → sSup s ∈ C

/-- A club class of ordinals is a closed unbounded class. -/
def IsClubClass (C : Set Ordinal.{0}) : Prop :=
  IsClosedClass C ∧ IsUnboundedClass C

/-- A class of ordinals is stationary if it meets every club class of ordinals. -/
def IsStationaryClass (Λ : Set Ordinal.{0}) : Prop :=
  ∀ C : Set Ordinal.{0}, IsClubClass C → (C ∩ Λ).Nonempty

theorem main :
    ∃ Φ : setULang.Sentence,
      IsZFCScheme Φ ∧
      (∀ L : NiceLogic, IsUnboundedClass (schemeLevels Φ L)) ∧
      (∀ Λ : Set Ordinal.{0}, IsStationaryClass Λ →
        ∃ L : NiceLogic, schemeLevels Φ L ⊆ Λ) := by
  sorry

end OMA.S_mo_508574
