import Mathlib.Data.Set.Basic

/-!
# MathOverflow 488800

Source: https://mathoverflow.net/questions/488800

By `R` we mean the Dedekind real numbers, and by `X \ Y` we mean `{x in X : not (x in Y)}`.
Consider the following statements in constructive mathematics (without the law of excluded middle
and without the axiom of countable choice):

* `(WLLPO)` For every binary sequence `(alpha_n)` with at most one `1` and
  `not (forall n, alpha_n = 0)`, either `forall n, alpha_{2n} = 0` or
  `forall n, alpha_{2n+1} = 0`.
* `(A)` For every `x in R \ Q`, either `x <= 0` or `x >= 0`.
* `(B)` For every `x in R \ {0}`, either `x <= 0` or `x >= 0`.

Question: Does `WLLPO /\ A` constructively imply `B` (without LEM and without countable choice)?

We formalize constructive provability as intuitionistic first-order natural deduction over full
Intuitionistic Zermelo-Fraenkel set theory (`IZF`: Extensionality, Empty Set, Pairing, Union,
Infinity, Power Set, full Separation, full Collection, full Replacement, and Epsilon-Induction).
-/

namespace OMA.S_mo_488800

/-- First-order formulas in the language of set theory `{=, in}` with `n` free variables
represented by de Bruijn indices `Fin n`. -/
inductive Formula : ℕ → Type
  | eq {n : ℕ} (x y : Fin n) : Formula n
  | mem {n : ℕ} (x y : Fin n) : Formula n
  | bot {n : ℕ} : Formula n
  | and {n : ℕ} (φ ψ : Formula n) : Formula n
  | or {n : ℕ} (φ ψ : Formula n) : Formula n
  | imp {n : ℕ} (φ ψ : Formula n) : Formula n
  | all {n : ℕ} (φ : Formula (n + 1)) : Formula n
  | ex {n : ℕ} (φ : Formula (n + 1)) : Formula n

/-- Negation `¬φ`. -/
def Formula.not {n : ℕ} (φ : Formula n) : Formula n :=
  .imp φ .bot

/-- Biconditional `φ ↔ ψ`. -/
def Formula.iff {n : ℕ} (φ ψ : Formula n) : Formula n :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Bounded universal quantification `∀ x ∈ s, φ`. -/
def Formula.bAll {n : ℕ} (s : Fin n) (φ : Formula (n + 1)) : Formula n :=
  .all (.imp (.mem 0 s.succ) φ)

/-- Bounded existential quantification `∃ x ∈ s, φ`. -/
def Formula.bEx {n : ℕ} (s : Fin n) (φ : Formula (n + 1)) : Formula n :=
  .ex (.and (.mem 0 s.succ) φ)

/-- Lift a variable renaming under one quantifier binder. -/
def liftRen {n m : ℕ} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ m⟩
  | ⟨k + 1, hk⟩ => (ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).succ

/-- Capture-avoiding simultaneous variable renaming on formulas. -/
def Formula.rename {n m : ℕ} (ρ : Fin n → Fin m) : Formula n → Formula m
  | .eq x y => .eq (ρ x) (ρ y)
  | .mem x y => .mem (ρ x) (ρ y)
  | .bot => .bot
  | .and φ ψ => .and (φ.rename ρ) (ψ.rename ρ)
  | .or φ ψ => .or (φ.rename ρ) (ψ.rename ρ)
  | .imp φ ψ => .imp (φ.rename ρ) (ψ.rename ρ)
  | .all φ => .all (φ.rename (liftRen ρ))
  | .ex φ => .ex (φ.rename (liftRen ρ))

/-- Instantiate de Bruijn index `0` with `y : Fin n`. -/
def inst0 {n : ℕ} (y : Fin n) : Fin (n + 1) → Fin n
  | ⟨0, _⟩ => y
  | ⟨k + 1, hk⟩ => ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Universal closure of a formula with `n` free variables. -/
def closeAll : {n : ℕ} → Formula n → Formula 0
  | 0, φ => φ
  | _ + 1, φ => closeAll (.all φ)

/-- Renaming that fixes `0` and shifts all higher indices by `1`. -/
def skip1After0 {n : ℕ} : Fin (n + 1) → Fin (n + 2)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ (n + 1)⟩
  | ⟨k + 1, hk⟩ => ⟨k + 2, Nat.succ_lt_succ hk⟩

/-- Renaming that fixes `0` and shifts all higher indices by `2`. -/
def skip2After0 {n : ℕ} : Fin (n + 1) → Fin (n + 3)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ (n + 2)⟩
  | ⟨k + 1, hk⟩ => ⟨k + 3, Nat.succ_lt_succ (Nat.succ_lt_succ hk)⟩

/-- Renaming that fixes `0, 1` and shifts all higher indices by `1`. -/
def skip1After1 {n : ℕ} : Fin (n + 2) → Fin (n + 3)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ (n + 2)⟩
  | ⟨1, _⟩ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (n + 1))⟩
  | ⟨k + 2, hk⟩ => ⟨k + 3, Nat.succ_lt_succ hk⟩

/-- Renaming that fixes `0, 1` and shifts all higher indices by `2`. -/
def skip2After1 {n : ℕ} : Fin (n + 2) → Fin (n + 4)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ (n + 3)⟩
  | ⟨1, _⟩ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (n + 2))⟩
  | ⟨k + 2, hk⟩ => ⟨k + 4, Nat.succ_lt_succ (Nat.succ_lt_succ hk)⟩

/-- Renaming that fixes `0` (`y`), shifts `1` (`x`) to `2`, and maps `k + 2` to `k + 4`. -/
def swapRepl {n : ℕ} : Fin (n + 2) → Fin (n + 4)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ (n + 3)⟩
  | ⟨1, _⟩ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ (n + 1)))⟩
  | ⟨k + 2, hk⟩ => ⟨k + 4, Nat.succ_lt_succ (Nat.succ_lt_succ hk)⟩

/-- Renaming that maps `0` (`y`) to `1`, `1` (`x`) to `0`, and `k + 2` to `k + 4`. -/
def swapYX2 {n : ℕ} : Fin (n + 2) → Fin (n + 4)
  | ⟨0, _⟩ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ (n + 2))⟩
  | ⟨1, _⟩ => ⟨0, Nat.zero_lt_succ (n + 3)⟩
  | ⟨k + 2, hk⟩ => ⟨k + 4, Nat.succ_lt_succ (Nat.succ_lt_succ hk)⟩

/-- Intuitionistic first-order natural deduction with equality over a set of sentences `T`. -/
inductive IProvable (T : Set (Formula 0)) : {n : ℕ} → List (Formula n) → Formula n → Prop
  | ax {n : ℕ} {Γ : List (Formula n)} {ψ : Formula 0} :
      ψ ∈ T → IProvable T Γ (ψ.rename Fin.elim0)
  | hyp {n : ℕ} {Γ : List (Formula n)} {φ : Formula n} :
      φ ∈ Γ → IProvable T Γ φ
  | botElim {n : ℕ} {Γ : List (Formula n)} {φ : Formula n} :
      IProvable T Γ .bot → IProvable T Γ φ
  | andIntro {n : ℕ} {Γ : List (Formula n)} {φ ψ : Formula n} :
      IProvable T Γ φ → IProvable T Γ ψ → IProvable T Γ (.and φ ψ)
  | andElimL {n : ℕ} {Γ : List (Formula n)} {φ ψ : Formula n} :
      IProvable T Γ (.and φ ψ) → IProvable T Γ φ
  | andElimR {n : ℕ} {Γ : List (Formula n)} {φ ψ : Formula n} :
      IProvable T Γ (.and φ ψ) → IProvable T Γ ψ
  | orIntroL {n : ℕ} {Γ : List (Formula n)} {φ ψ : Formula n} :
      IProvable T Γ φ → IProvable T Γ (.or φ ψ)
  | orIntroR {n : ℕ} {Γ : List (Formula n)} {φ ψ : Formula n} :
      IProvable T Γ ψ → IProvable T Γ (.or φ ψ)
  | orElim {n : ℕ} {Γ : List (Formula n)} {φ ψ χ : Formula n} :
      IProvable T Γ (.or φ ψ) →
      IProvable T (φ :: Γ) χ →
      IProvable T (ψ :: Γ) χ →
      IProvable T Γ χ
  | impIntro {n : ℕ} {Γ : List (Formula n)} {φ ψ : Formula n} :
      IProvable T (φ :: Γ) ψ → IProvable T Γ (.imp φ ψ)
  | impElim {n : ℕ} {Γ : List (Formula n)} {φ ψ : Formula n} :
      IProvable T Γ (.imp φ ψ) → IProvable T Γ φ → IProvable T Γ ψ
  | allIntro {n : ℕ} {Γ : List (Formula n)} {φ : Formula (n + 1)} :
      IProvable T (Γ.map (Formula.rename Fin.succ)) φ → IProvable T Γ (.all φ)
  | allElim {n : ℕ} {Γ : List (Formula n)} {φ : Formula (n + 1)} (y : Fin n) :
      IProvable T Γ (.all φ) → IProvable T Γ (φ.rename (inst0 y))
  | exIntro {n : ℕ} {Γ : List (Formula n)} {φ : Formula (n + 1)} (y : Fin n) :
      IProvable T Γ (φ.rename (inst0 y)) → IProvable T Γ (.ex φ)
  | exElim {n : ℕ} {Γ : List (Formula n)} {φ : Formula (n + 1)} {ψ : Formula n} :
      IProvable T Γ (.ex φ) →
      IProvable T (φ :: Γ.map (Formula.rename Fin.succ)) (ψ.rename Fin.succ) →
      IProvable T Γ ψ
  | eqRefl {n : ℕ} {Γ : List (Formula n)} (x : Fin n) :
      IProvable T Γ (.eq x x)
  | eqSubst {n : ℕ} {Γ : List (Formula n)} (x y : Fin n) (φ : Formula (n + 1)) :
      IProvable T Γ (.eq x y) →
      IProvable T Γ (φ.rename (inst0 x)) →
      IProvable T Γ (φ.rename (inst0 y))

/-- `x = ∅`. -/
def isEmpty {n : ℕ} (x : Fin n) : Formula n :=
  .all (.not (.mem 0 x.succ))

/-- `x ⊆ y`. -/
def isSub {n : ℕ} (x y : Fin n) : Formula n :=
  .all (.imp (.mem 0 x.succ) (.mem 0 y.succ))

/-- `p = {a, b}`. -/
def isPair {n : ℕ} (p a b : Fin n) : Formula n :=
  .all (.iff (.mem 0 p.succ) (.or (.eq 0 a.succ) (.eq 0 b.succ)))

/-- `s = x ∪ {x}` (von Neumann successor). -/
def isSucc {n : ℕ} (s x : Fin n) : Formula n :=
  .all (.iff (.mem 0 s.succ) (.or (.mem 0 x.succ) (.eq 0 x.succ)))

/-- `p = (a, b) = {{a}, {a, b}}` (Kuratowski ordered pair). -/
def isOrdPair {n : ℕ} (p a b : Fin n) : Formula n :=
  .ex (.ex (
    let s1 : Fin (n + 2) := 1
    let s2 : Fin (n + 2) := 0
    let p2 := p.succ.succ
    let a2 := a.succ.succ
    let b2 := b.succ.succ
    .and (isPair s1 a2 a2) (.and (isPair s2 a2 b2) (isPair p2 s1 s2))))

/-- `(a, b) ∈ f`. -/
def isInOrdPair {n : ℕ} (f a b : Fin n) : Formula n :=
  .ex (.and (.mem 0 f.succ) (isOrdPair 0 a.succ b.succ))

/-- `w` is an inductive set: `∅ ∈ w ∧ ∀ x ∈ w, x ∪ {x} ∈ w`. -/
def isInductive {n : ℕ} (w : Fin n) : Formula n :=
  .and
    (.ex (.and (.mem 0 w.succ) (isEmpty 0)))
    (.bAll w (.ex (.and (.mem 0 w.succ.succ) (isSucc 0 1))))

/-- `w = ω` (the smallest inductive set). -/
def isOmega {n : ℕ} (w : Fin n) : Formula n :=
  .and (isInductive w) (.all (.imp (isInductive 0) (isSub w.succ 0)))

/-- Axiom of Extensionality. -/
def axExt : Formula 0 :=
  .all (.all (.imp (.all (.iff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

/-- Axiom of the Empty Set. -/
def axEmpty : Formula 0 :=
  .ex (isEmpty 0)

/-- Axiom of Pairing. -/
def axPair : Formula 0 :=
  .all (.all (.ex (isPair 0 2 1)))

/-- Axiom of Union. -/
def axUnion : Formula 0 :=
  .all (.ex (.all (.iff (.mem 0 1) (.bEx 2 (.mem 1 0)))))

/-- Axiom of Infinity. -/
def axInf : Formula 0 :=
  .ex (isInductive 0)

/-- Axiom of Power Set. -/
def axPow : Formula 0 :=
  .all (.ex (.all (.iff (.mem 0 1) (isSub 0 2))))

/-- Separation schema instance for `φ(z, p₁, ..., pₙ)`. -/
def axSep {n : ℕ} (φ : Formula (n + 1)) : Formula 0 :=
  closeAll (.all (.ex (.all (.iff (.mem 0 1) (.and (.mem 0 2) (φ.rename skip2After0))))))

/-- Collection schema instance for `φ(y, x, p₁, ..., pₙ)`. -/
def axColl {n : ℕ} (φ : Formula (n + 2)) : Formula 0 :=
  closeAll (.all (.imp
    (.bAll 0 (.ex (φ.rename skip1After1)))
    (.ex (.bAll 1 (.bEx 1 (φ.rename skip2After1))))))

/-- Replacement schema instance for `φ(y, x, p₁, ..., pₙ)`. -/
def axRepl {n : ℕ} (φ : Formula (n + 2)) : Formula 0 :=
  closeAll (.all (.imp
    (.bAll 0 (.ex (.and
      (φ.rename skip1After1)
      (.all (.imp (φ.rename swapRepl) (.eq 0 1))))))
    (.ex (.all (.iff (.mem 0 1) (.bEx 2 (φ.rename swapYX2)))))))

/-- Epsilon-induction (set induction) schema instance for `φ(x, p₁, ..., pₙ)`. -/
def axEpsInd {n : ℕ} (φ : Formula (n + 1)) : Formula 0 :=
  closeAll (.imp (.all (.imp (.bAll 0 (φ.rename skip1After0)) φ)) (.all φ))

/-- Full Intuitionistic Zermelo-Fraenkel set theory (`IZF`). -/
def izfAxioms : Set (Formula 0) :=
  {ψ | ψ = axExt ∨ ψ = axEmpty ∨ ψ = axPair ∨ ψ = axUnion ∨ ψ = axInf ∨ ψ = axPow ∨
    (∃ n, ∃ φ : Formula (n + 1), ψ = axSep φ) ∨
    (∃ n, ∃ φ : Formula (n + 2), ψ = axColl φ) ∨
    (∃ n, ∃ φ : Formula (n + 2), ψ = axRepl φ) ∨
    (∃ n, ∃ φ : Formula (n + 1), ψ = axEpsInd φ)}

/-- `f` is a function from `a` to `b` encoded as a set of Kuratowski pairs. -/
def isFunc {n : ℕ} (f a b : Fin n) : Formula n :=
  let allPairs :=
    .bAll f (.bEx a.succ (.bEx b.succ.succ (isOrdPair 2 1 0)))
  let total :=
    .bAll a (.bEx b.succ (isInOrdPair f.succ.succ 1 0))
  let unique :=
    .bAll a (.bAll b.succ (.bAll b.succ.succ (
      .imp (.and (isInOrdPair f.succ.succ.succ 2 1) (isInOrdPair f.succ.succ.succ 2 0))
        (.eq 1 0))))
  .and allPairs (.and total unique)

/-- `o = 1 = {∅}`. -/
def isOne {n : ℕ} (o : Fin n) : Formula n :=
  .ex (.and (isEmpty 0) (isSucc o.succ 0))

/-- `t = 2 = {∅, {∅}}`. -/
def isTwo {n : ℕ} (t : Fin n) : Formula n :=
  .ex (.ex (.and (isEmpty 1) (.and (isSucc 0 1) (isPair t.succ.succ 1 0))))

/-- Addition `x + y = z` in `w = ω` via recursion on `y`. -/
def isAdd {n : ℕ} (w x y z : Fin n) : Formula n :=
  .ex (
    let sy : Fin (n + 1) := 0
    let w1 := w.succ; let x1 := x.succ; let y1 := y.succ; let z1 := z.succ
    .and (isSucc sy y1) (.ex (
      let f : Fin (n + 2) := 0
      let sy2 := sy.succ
      let w2 := w1.succ; let x2 := x1.succ; let y2 := y1.succ; let z2 := z1.succ
      let base := .ex (.and (isEmpty 0) (isInOrdPair f.succ 0 x2.succ))
      let step :=
        .bAll y2 (.bAll w2.succ (
          let k : Fin (n + 4) := 1
          let sk : Fin (n + 4) := 0
          let f4 := f.succ.succ; let w4 := w2.succ.succ
          .imp (isSucc sk k)
            (.bAll w4 (.bAll w4.succ (
              let v : Fin (n + 6) := 1
              let sv : Fin (n + 6) := 0
              let k6 := k.succ.succ; let sk6 := sk.succ.succ; let f6 := f4.succ.succ
              .imp (isSucc sv v)
                (.imp (isInOrdPair f6 k6 v) (isInOrdPair f6 sk6 sv)))))))
      let evalY := isInOrdPair f y2 z2
      .and (isFunc f sy2 w2) (.and base (.and step evalY)))))

/-- Multiplication `x * y = z` in `w = ω` via recursion on `y`. -/
def isMul {n : ℕ} (w x y z : Fin n) : Formula n :=
  .ex (
    let sy : Fin (n + 1) := 0
    let w1 := w.succ; let x1 := x.succ; let y1 := y.succ; let z1 := z.succ
    .and (isSucc sy y1) (.ex (
      let f : Fin (n + 2) := 0
      let sy2 := sy.succ
      let w2 := w1.succ; let x2 := x1.succ; let y2 := y1.succ; let z2 := z1.succ
      let base := .ex (.and (isEmpty 0) (isInOrdPair f.succ 0 0))
      let step :=
        .bAll y2 (.bAll w2.succ (
          let k : Fin (n + 4) := 1
          let sk : Fin (n + 4) := 0
          let f4 := f.succ.succ; let w4 := w2.succ.succ; let x4 := x2.succ.succ
          .imp (isSucc sk k)
            (.bAll w4 (.bAll w4.succ (
              let v : Fin (n + 6) := 1
              let sv : Fin (n + 6) := 0
              let k6 := k.succ.succ; let sk6 := sk.succ.succ
              let f6 := f4.succ.succ; let w6 := w4.succ.succ; let x6 := x4.succ.succ
              .imp (isAdd w6 v x6 sv)
                (.imp (isInOrdPair f6 k6 v) (isInOrdPair f6 sk6 sv)))))))
      let evalY := isInOrdPair f y2 z2
      .and (isFunc f sy2 w2) (.and base (.and step evalY)))))

/-- `t = ((a, b), c)` with `a, b, c ∈ w`, representing the rational `(a - b) / (c + 1)`. -/
def isRatRep {n : ℕ} (w t : Fin n) : Formula n :=
  .bEx w (.bEx w.succ (.bEx w.succ.succ (.ex (
    let a : Fin (n + 4) := 3
    let b : Fin (n + 4) := 2
    let c : Fin (n + 4) := 1
    let ab : Fin (n + 4) := 0
    let t4 := t.succ.succ.succ.succ
    .and (isOrdPair ab a b) (isOrdPair t4 ab c)))))

/-- `t` is the nested Kuratowski triple `((a, b), c)`. -/
def isTriple {n : ℕ} (t a b c : Fin n) : Formula n :=
  .ex (.and (isOrdPair 0 a.succ b.succ) (isOrdPair t.succ 0 c.succ))

/-- Generic cross-multiplication comparison of rational representatives
`((a₁, b₁), c₁)` and `((a₂, b₂), c₂)`:
`cmp (a₁ * (c₂ + 1) + b₂ * (c₁ + 1)) (a₂ * (c₁ + 1) + b₁ * (c₂ + 1))`. -/
def ratCmp {n : ℕ} (w t1 t2 : Fin n) (cmp : ∀ {m : ℕ}, Fin m → Fin m → Formula m) :
    Formula n :=
  .bEx w (.bEx w.succ (.bEx w.succ.succ (
    .bEx w.succ.succ.succ (.bEx w.succ.succ.succ.succ (.bEx w.succ.succ.succ.succ.succ (
      let a1 : Fin (n + 6) := 5; let b1 : Fin (n + 6) := 4; let c1 : Fin (n + 6) := 3
      let a2 : Fin (n + 6) := 2; let b2 : Fin (n + 6) := 1; let c2 : Fin (n + 6) := 0
      let w6 := w.succ.succ.succ.succ.succ.succ
      let t1_6 := t1.succ.succ.succ.succ.succ.succ
      let t2_6 := t2.succ.succ.succ.succ.succ.succ
      .and (isTriple t1_6 a1 b1 c1) (.and (isTriple t2_6 a2 b2 c2) (
        .bEx w6 (.bEx w6.succ (
          let s1 : Fin (n + 8) := 1; let s2 : Fin (n + 8) := 0
          let w8 := w6.succ.succ
          let a1_8 := a1.succ.succ; let b1_8 := b1.succ.succ; let c1_8 := c1.succ.succ
          let a2_8 := a2.succ.succ; let b2_8 := b2.succ.succ; let c2_8 := c2.succ.succ
          .and (isSucc s1 c1_8) (.and (isSucc s2 c2_8) (
            .bEx w8 (.bEx w8.succ (.bEx w8.succ.succ (
              .bEx w8.succ.succ.succ (.bEx w8.succ.succ.succ.succ (
                .bEx w8.succ.succ.succ.succ.succ (
                  let p1 : Fin (n + 14) := 5; let p2 : Fin (n + 14) := 4
                  let p3 : Fin (n + 14) := 3; let p4 : Fin (n + 14) := 2
                  let lhs : Fin (n + 14) := 1; let rhs : Fin (n + 14) := 0
                  let w14 := w8.succ.succ.succ.succ.succ.succ
                  let a1_ := a1_8.succ.succ.succ.succ.succ.succ
                  let b1_ := b1_8.succ.succ.succ.succ.succ.succ
                  let a2_ := a2_8.succ.succ.succ.succ.succ.succ
                  let b2_ := b2_8.succ.succ.succ.succ.succ.succ
                  let s1_ := s1.succ.succ.succ.succ.succ.succ
                  let s2_ := s2.succ.succ.succ.succ.succ.succ
                  .and (isMul w14 a1_ s2_ p1)
                    (.and (isMul w14 b2_ s1_ p2)
                      (.and (isAdd w14 p1 p2 lhs)
                        (.and (isMul w14 a2_ s1_ p3)
                          (.and (isMul w14 b1_ s2_ p4)
                            (.and (isAdd w14 p3 p4 rhs)
                              (cmp lhs rhs))))))))))))))))))))))))

/-- Equivalence of rational representatives `(a₁ - b₁)/(c₁ + 1) = (a₂ - b₂)/(c₂ + 1)`. -/
def ratEq {n : ℕ} (w t1 t2 : Fin n) : Formula n :=
  ratCmp w t1 t2 Formula.eq

/-- Strict order of rational representatives `(a₁ - b₁)/(c₁ + 1) < (a₂ - b₂)/(c₂ + 1)`. -/
def ratLt {n : ℕ} (w t1 t2 : Fin n) : Formula n :=
  ratCmp w t1 t2 Formula.mem

/-- `q` is an equivalence class of rational representatives under `ratEq`. -/
def isRatClass {n : ℕ} (w q : Fin n) : Formula n :=
  .ex (
    let t : Fin (n + 1) := 0
    let w1 := w.succ; let q1 := q.succ
    .and (isRatRep w1 t)
      (.all (.iff (.mem 0 q1.succ) (.and (isRatRep w1.succ 0) (ratEq w1.succ 0 t.succ)))))

/-- `Q` is the set `ℚ` of all rational equivalence classes. -/
def isRatSet {n : ℕ} (w Q : Fin n) : Formula n :=
  .all (.iff (.mem 0 Q.succ) (isRatClass w.succ 0))

/-- Strict order `q₁ < q₂` on `ℚ`. -/
def ratClassLt {n : ℕ} (w q1 q2 : Fin n) : Formula n :=
  .bEx q1 (.bEx q2.succ (ratLt w.succ.succ 1 0))

/-- `q0` is the rational number `0 = [((0, 0), 0)]`. -/
def isRatZero {n : ℕ} (w q0 : Fin n) : Formula n :=
  .and (isRatClass w q0)
    (.ex (.and (isEmpty 0) (.ex (.and (isTriple 0 1 1 1) (.mem 0 q0.succ.succ)))))

/-- `(l, u)` is a two-sided constructive Dedekind cut of `Q = ℚ`:
subsets of `Q`, inhabited, rounded, disjoint, and located. -/
def isDedekindCut {n : ℕ} (w Q l u : Fin n) : Formula n :=
  let subs := .and (isSub l Q) (isSub u Q)
  let inhab := .and (.bEx Q (.mem 0 l.succ)) (.bEx Q (.mem 0 u.succ))
  let roundL :=
    .bAll Q (.iff (.mem 0 l.succ)
      (.bEx Q.succ (.and (ratClassLt w.succ.succ 1 0) (.mem 0 l.succ.succ))))
  let roundU :=
    .bAll Q (.iff (.mem 0 u.succ)
      (.bEx Q.succ (.and (ratClassLt w.succ.succ 0 1) (.mem 0 u.succ.succ))))
  let disj :=
    .bAll Q (.not (.and (.mem 0 l.succ) (.mem 0 u.succ)))
  let loc :=
    .bAll Q (.bAll Q.succ (
      .imp (ratClassLt w.succ.succ 1 0) (.or (.mem 1 l.succ.succ) (.mem 0 u.succ.succ))))
  .and subs (.and inhab (.and roundL (.and roundU (.and disj loc))))

/-- `x` is a Dedekind real number (a Kuratowski pair `(l, u)` forming a Dedekind cut). -/
def isDedekindReal {n : ℕ} (w Q x : Fin n) : Formula n :=
  .ex (.ex (.and (isOrdPair x.succ.succ 1 0) (isDedekindCut w.succ.succ Q.succ.succ 1 0)))

/-- `x` is the Dedekind real embedding of the rational `q ∈ Q`. -/
def isRatEmbed {n : ℕ} (w Q q x : Fin n) : Formula n :=
  .ex (.ex (
    let l : Fin (n + 2) := 1; let u : Fin (n + 2) := 0
    let w2 := w.succ.succ; let Q2 := Q.succ.succ; let q2 := q.succ.succ; let x2 := x.succ.succ
    .and (isOrdPair x2 l u)
      (.and (isSub l Q2)
        (.and (isSub u Q2)
          (.and
            (.bAll Q2 (.iff (.mem 0 l.succ) (ratClassLt w2.succ 0 q2.succ)))
            (.bAll Q2 (.iff (.mem 0 u.succ) (ratClassLt w2.succ q2.succ 0))))))))

/-- Strict order `x < y` on Dedekind reals: `∃ q ∈ Q, q ∈ u_x ∧ q ∈ l_y`. -/
def realLt {n : ℕ} (Q x y : Fin n) : Formula n :=
  .ex (.ex (.ex (.ex (
    let lx : Fin (n + 4) := 3; let ux : Fin (n + 4) := 2
    let ly : Fin (n + 4) := 1; let uy : Fin (n + 4) := 0
    let Q4 := Q.succ.succ.succ.succ
    let x4 := x.succ.succ.succ.succ
    let y4 := y.succ.succ.succ.succ
    .and (isOrdPair x4 lx ux)
      (.and (isOrdPair y4 ly uy)
        (.bEx Q4 (.and (.mem 0 ux.succ) (.mem 0 ly.succ))))))))

/-- Non-strict order `x ≤ y` on Dedekind reals: `¬(y < x)`. -/
def realLe {n : ℕ} (Q x y : Fin n) : Formula n :=
  .not (realLt Q y x)

/-- `(WLLPO)`: for every binary sequence `α : ω → {0, 1}` with at most one `1` and
`¬(∀ n ∈ ω, α(n) = 0)`, either `∀ n ∈ ω, α(2n) = 0` or `∀ n ∈ ω, α(2n + 1) = 0`. -/
def wllpoSentence : Formula 0 :=
  .all (.imp (isOmega 0) (
    .all (.imp (isTwo 0) (
      .all (.imp (isEmpty 0) (
        .all (.imp (isOne 0) (
          let w : Fin 4 := 3; let two : Fin 4 := 2; let z0 : Fin 4 := 1; let z1 : Fin 4 := 0
          .all (
            let α : Fin 5 := 0
            let w5 := w.succ; let two5 := two.succ; let z0_5 := z0.succ; let z1_5 := z1.succ
            let atMostOne :=
              .bAll w5 (.bAll w5.succ (
                .imp (isInOrdPair α.succ.succ 1 z1_5.succ.succ)
                  (.imp (isInOrdPair α.succ.succ 0 z1_5.succ.succ) (.eq 1 0))))
            let notAllZero :=
              .not (.bAll w5 (isInOrdPair α.succ 0 z0_5.succ))
            let evenZero :=
              .bAll w5 (.bAll w5.succ (
                .imp (isAdd w5.succ.succ 1 1 0) (isInOrdPair α.succ.succ 0 z0_5.succ.succ)))
            let oddZero :=
              .bAll w5 (.bAll w5.succ (
                .imp (isAdd w5.succ.succ 1 1 0)
                  (.bAll w5.succ.succ (
                    .imp (isSucc 0 1) (isInOrdPair α.succ.succ.succ 0 z0_5.succ.succ.succ)))))
            .imp (isFunc α w5 two5)
              (.imp atMostOne (.imp notAllZero (.or evenZero oddZero))))))))))))

/-- `(A)`: for every Dedekind real `x ∈ ℝ \ ℚ`, either `x ≤ 0` or `x ≥ 0`. -/
def aSentence : Formula 0 :=
  .all (.imp (isOmega 0) (
    .all (.imp (isRatSet 1 0) (
      .all (.imp (isRatZero 2 0) (
        .all (.imp (isRatEmbed 3 2 1 0) (
          let w : Fin 4 := 3; let Q : Fin 4 := 2; let r0 : Fin 4 := 0
          .all (
            let x : Fin 5 := 0
            let w5 := w.succ; let Q5 := Q.succ; let r0_5 := r0.succ
            .imp (isDedekindReal w5 Q5 x)
              (.imp (.not (.bEx Q5 (isRatEmbed w5.succ Q5.succ 0 x.succ)))
                (.or (realLe Q5 x r0_5) (realLe Q5 r0_5 x))))))))))))

/-- `(B)`: for every Dedekind real `x ∈ ℝ \ {0}`, either `x ≤ 0` or `x ≥ 0`. -/
def bSentence : Formula 0 :=
  .all (.imp (isOmega 0) (
    .all (.imp (isRatSet 1 0) (
      .all (.imp (isRatZero 2 0) (
        .all (.imp (isRatEmbed 3 2 1 0) (
          let w : Fin 4 := 3; let Q : Fin 4 := 2; let r0 : Fin 4 := 0
          .all (
            let x : Fin 5 := 0
            let w5 := w.succ; let Q5 := Q.succ; let r0_5 := r0.succ
            .imp (isDedekindReal w5 Q5 x)
              (.imp (.not (.eq x r0_5))
                (.or (realLe Q5 x r0_5) (realLe Q5 r0_5 x))))))))))))

/-- MathOverflow 488800: Does `WLLPO ∧ A` imply `B` constructively (in `IZF`, without the law of
excluded middle and without the axiom of countable choice)? -/
theorem main :
    IProvable izfAxioms [] (.imp (.and wllpoSentence aSentence) bSentence) := by
  sorry

end OMA.S_mo_488800
