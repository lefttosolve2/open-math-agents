import Mathlib.ModelTheory.Satisfiability

/-!
# Is existence of one step downshifting embeddings consistent with Stratified ZF?

Source: https://mathoverflow.net/questions/495057

Extend the first-order language `{=, ∈}` of set theory by a total unary function symbol `j`, and
adjoin to Stratified ZF (the overlap of ZF and NF, with existence of a Dedekind-infinite set, and
with `j` excluded from Separation and Replacement) the embedding axiom
`∀ x ∀ y, x ∈ y ↔ j(x) ∈ j(y)`, the axiom that every preordinal `α` (a transitive set strictly
linearly ordered by `∈`) has a cumulative hierarchy stage `V_α` (defined via a Kuratowski function
`f` with domain `α` satisfying `f(β) = {y | ∃ γ ∈ β, y ⊆ f(γ)}` and
`V_α = {y | ∃ β ∈ α, y ⊆ f(β)}`), and the downshifting axiom that there exists a preordinal `α`
with `j(α) ∈ α`. The question asks whether it is consistent with this theory to have a preordinal
`α` satisfying `j(α) + 1 = α`.
-/

namespace OMA.S_mo_495057

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

/-- The binary membership relation symbol `∈` of first-order set theory. -/
inductive SetRel : ℕ → Type
  | mem : SetRel 2

/-- The first-order language `{=, ∈}` of set theory. -/
def setLang : Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := SetRel

/-- The single unary function symbol `j` of the expanded language `{=, ∈, j}`. -/
inductive EmbFunc : ℕ → Type
  | j : EmbFunc 1

/-- The expanded first-order language `{=, ∈, j}`. -/
def embLang : Language.{0, 0} where
  Functions := EmbFunc
  Relations := SetRel

/-- Inclusion of `{=, ∈}` into `{=, ∈, j}`. -/
def setToEmb : setLang →ᴸ embLang where
  onFunction := fun {_} e => Empty.elim e
  onRelation := fun {_} r => r

/-- Bound variable `i : Fin k` as a term in `L.Term (α ⊕ Fin k)`. -/
def bvar {L : Language.{0, 0}} {α : Type} {k : ℕ} (i : Fin k) : L.Term (α ⊕ Fin k) :=
  Term.var (Sum.inr i)

/-- Lift `i : Fin k` to `Fin (k + d)`. -/
def wkFin {k : ℕ} (i : Fin k) (d : ℕ) : Fin (k + d) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k d)⟩

/-- Index `k + r` as an element of `Fin (k + d)` given `h : r < d`. -/
def addFin (k r d : ℕ) (h : r < d) : Fin (k + d) :=
  ⟨k + r, Nat.add_lt_add_left h k⟩

/-- Atomic membership formula `t₁ ∈ t₂`. -/
def memF {L : Language.{0, 0}} (mem : L.Relations 2) {α : Type} {k : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin k)) : L.BoundedFormula α k :=
  BoundedFormula.rel mem ![t₁, t₂]

/-- Atomic membership formula `bvar i ∈ bvar j` in `setLang`. -/
def smem {α : Type} {k : ℕ} (i j : Fin k) : setLang.BoundedFormula α k :=
  memF SetRel.mem (bvar i) (bvar j)

/-- Atomic equality formula `bvar i = bvar j` in `setLang`. -/
def seqF {α : Type} {k : ℕ} (i j : Fin k) : setLang.BoundedFormula α k :=
  Term.bdEqual (bvar i) (bvar j)

/-- Subset formula `∀ u, u ∈ bvar y → u ∈ bvar c` in `setLang`. -/
def isSubsetF {α : Type} {k : ℕ} (y c : Fin k) : setLang.BoundedFormula α k :=
  let u : Fin (k + 1) := addFin k 0 1 (Nat.succ_pos 0)
  ∀' (smem u (wkFin y 1) ⟹ smem u (wkFin c 1))

/-- Iterated universal closure of a bounded formula with `n` bound variables. -/
def forallN {L : Language.{0, 0}} : ∀ {n : ℕ}, L.BoundedFormula Empty n → L.Sentence
  | 0, φ => φ
  | _ + 1, φ => forallN (BoundedFormula.all φ)

/-- Type assigned by `τ` to a term of the function-free language `setLang`. -/
def termType {β : Type} (τ : β → ℕ) : setLang.Term β → ℕ
  | Term.var v => τ v
  | Term.func f _ => Empty.elim f

/-- Quine stratification of a bounded `{=, ∈}`-formula relative to a type assignment `τ`. -/
def IsStratifiedAux {α : Type} :
    ∀ {m : ℕ}, (α ⊕ Fin m → ℕ) → setLang.BoundedFormula α m → Prop
  | _, _, BoundedFormula.falsum => True
  | _, τ, BoundedFormula.equal t₁ t₂ => termType τ t₁ = termType τ t₂
  | _, τ, BoundedFormula.rel SetRel.mem ts => termType τ (ts 0) + 1 = termType τ (ts 1)
  | _, τ, BoundedFormula.imp φ₁ φ₂ => IsStratifiedAux τ φ₁ ∧ IsStratifiedAux τ φ₂
  | _, τ, BoundedFormula.all φ =>
      ∃ s : ℕ, IsStratifiedAux (Sum.elim (τ ∘ Sum.inl) (Fin.snoc (τ ∘ Sum.inr) s)) φ

/-- A formula of `{=, ∈}` is stratified if its free and bound variables admit a Quine type
assignment with `τ(u) = τ(v)` for each `u = v` and `τ(u) + 1 = τ(v)` for each `u ∈ v`. -/
def IsStratified {α : Type} (φ : setLang.Formula α) : Prop :=
  ∃ τ : α → ℕ, IsStratifiedAux (Sum.elim τ Fin.elim0) φ

/-- Kuratowski ordered-pair formula `p = {{x}, {x, y}}` in `setLang`. -/
def isKuratowskiPairF {α : Type} {k : ℕ} (x y p : Fin k) : setLang.BoundedFormula α k :=
  let u1 : Fin (k + 1) := addFin k 0 1 (Nat.succ_pos 0)
  let u2 : Fin (k + 2) := addFin k 0 2 (Nat.succ_pos 1)
  let z2 : Fin (k + 2) := addFin k 1 2 (Nat.lt_succ_self 1)
  ∀' (smem u1 (wkFin p 1) ⇔
    ((∀' (smem z2 u2 ⇔ seqF z2 (wkFin x 2))) ⊔
      (∀' (smem z2 u2 ⇔ (seqF z2 (wkFin x 2) ⊔ seqF z2 (wkFin y 2))))))

/-- Membership of a Kuratowski ordered pair `(x, y) ∈ f` in `setLang`. -/
def hasPairF {α : Type} {k : ℕ} (x y f : Fin k) : setLang.BoundedFormula α k :=
  let p : Fin (k + 1) := addFin k 0 1 (Nat.succ_pos 0)
  ∃' (smem p (wkFin f 1) ⊓ isKuratowskiPairF (wkFin x 1) (wkFin y 1) p)

/-- Formula asserting that `f` is a function (set of Kuratowski ordered pairs) with `dom(f) = d`. -/
def isFuncWithDomF {α : Type} {k : ℕ} (f d : Fin k) : setLang.BoundedFormula α k :=
  let h01 : 0 < 1 := Nat.succ_pos 0
  let h02 : 0 < 2 := Nat.succ_pos 1
  let h12 : 1 < 2 := Nat.lt_succ_self 1
  let h03 : 0 < 3 := Nat.succ_pos 2
  let h13 : 1 < 3 := Nat.succ_lt_succ (Nat.succ_pos 1)
  let h23 : 2 < 3 := Nat.lt_succ_self 2
  (∀' (smem (addFin k 0 1 h01) (wkFin f 1) ⟹
      ∃' ∃' isKuratowskiPairF (addFin k 1 3 h13) (addFin k 2 3 h23) (addFin k 0 3 h03))) ⊓
    (∀' ∀' ∀' (hasPairF (addFin k 0 3 h03) (addFin k 1 3 h13) (wkFin f 3) ⟹
      hasPairF (addFin k 0 3 h03) (addFin k 2 3 h23) (wkFin f 3) ⟹
      seqF (addFin k 1 3 h13) (addFin k 2 3 h23))) ⊓
    (∀' (smem (addFin k 0 1 h01) (wkFin d 1) ⇔
      ∃' hasPairF (addFin k 0 2 h02) (addFin k 1 2 h12) (wkFin f 2)))

/-- Axiom of Extensionality in `{=, ∈}`. -/
def extensionalityAx : setLang.Sentence :=
  ∀' ∀' ((∀' (smem 2 0 ⇔ smem 2 1)) ⟹ seqF 0 1)

/-- Axiom of Empty Set in `{=, ∈}`. -/
def emptySetAx : setLang.Sentence :=
  ∃' ∀' (∼(smem 1 0))

/-- Axiom of Pairing in `{=, ∈}`. -/
def pairingAx : setLang.Sentence :=
  ∀' ∀' ∃' ∀' (smem 3 2 ⇔ (seqF 3 0 ⊔ seqF 3 1))

/-- Axiom of Union in `{=, ∈}`. -/
def unionAx : setLang.Sentence :=
  ∀' ∃' ∀' (smem 2 1 ⇔ ∃' (smem 3 0 ⊓ smem 2 3))

/-- Axiom of Power Set in `{=, ∈}`. -/
def powersetAx : setLang.Sentence :=
  ∀' ∃' ∀' (smem 2 1 ⇔ ∀' (smem 3 2 ⟹ smem 3 0))

/-- Axiom asserting existence of a Dedekind-infinite set: a set `A` admitting an injective
Kuratowski function `f` with domain `A` whose range is a proper subset of `A`. -/
def dedekindInfinityAx : setLang.Sentence :=
  ∃' ∃' (isFuncWithDomF 1 0 ⊓
    (∀' ∀' ∀' (hasPairF 2 4 1 ⟹ hasPairF 3 4 1 ⟹ seqF 2 3)) ⊓
    (∀' ∀' (hasPairF 2 3 1 ⟹ smem 3 0)) ⊓
    (∃' (smem 2 0 ⊓ ∼(∃' hasPairF 3 2 1))))

/-- Reindex free variables of `φ : L.Formula α` into `β ⊕ Fin k`. -/
def instFormula {L : Language.{0, 0}} {α β : Type} {k : ℕ}
    (φ : L.Formula α) (vs : α → β ⊕ Fin k) : L.BoundedFormula β k :=
  BoundedFormula.relabel vs φ

/-- Axiom schema instance of Separation for `φ(x, w_0, ..., w_{k-1})` in `{=, ∈}`. -/
def separationAx (k : ℕ) (φ : setLang.Formula (Fin (k + 1))) : setLang.Sentence :=
  let aIdx : Fin (k + 3) := addFin k 0 3 (Nat.succ_pos 2)
  let bIdx : Fin (k + 3) := addFin k 1 3 (Nat.succ_lt_succ (Nat.succ_pos 1))
  let xIdx : Fin (k + 3) := addFin k 2 3 (Nat.lt_succ_self 2)
  let env : Fin (k + 1) → Empty ⊕ Fin (k + 3) :=
    Fin.cases (Sum.inr xIdx) (fun r => Sum.inr (wkFin r 3))
  forallN (∀' ∃' ∀' (smem xIdx bIdx ⇔ (smem xIdx aIdx ⊓ instFormula φ env)))

/-- Axiom schema instance of Replacement for `φ(x, y, w_0, ..., w_{k-1})` in `{=, ∈}`. -/
def replacementAx (k : ℕ) (φ : setLang.Formula (Fin (k + 2))) : setLang.Sentence :=
  let envAt : ∀ (d : ℕ), Fin (k + d) → Fin (k + d) → Fin (k + 2) → Empty ⊕ Fin (k + d) :=
    fun d x y => Fin.cases (Sum.inr x) (Fin.cases (Sum.inr y) (fun r => Sum.inr (wkFin r d)))
  let k0_3 : Fin (k + 3) := addFin k 0 3 (Nat.succ_pos 2)
  let k1_3 : Fin (k + 3) := addFin k 1 3 (Nat.succ_lt_succ (Nat.succ_pos 1))
  let k2_3 : Fin (k + 3) := addFin k 2 3 (Nat.lt_succ_self 2)
  let k0_4 : Fin (k + 4) := addFin k 0 4 (Nat.succ_pos 3)
  let k2_4 : Fin (k + 4) := addFin k 2 4 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)))
  let k3_4 : Fin (k + 4) := addFin k 3 4 (Nat.lt_succ_self 3)
  forallN
    ((∀' ∀' ∀' (instFormula φ (envAt 3 k0_3 k1_3) ⟹
        instFormula φ (envAt 3 k0_3 k2_3) ⟹ seqF k1_3 k2_3)) ⟹
      ∀' ∃' ∀' (smem k2_3 k1_3 ⇔
        ∃' (smem k3_4 k0_4 ⊓ instFormula φ (envAt 4 k3_4 k2_4))))

/-- Stratified ZF in `{=, ∈}`: Extensionality, Empty Set, Pairing, Union, Power Set, existence of
a Dedekind-infinite set, and Separation and Replacement restricted to stratified `{=, ∈}`-formulas
(excluding `j`). -/
def stratifiedZFTheory : setLang.Theory :=
  {extensionalityAx, emptySetAx, pairingAx, unionAx, powersetAx, dedekindInfinityAx} ∪
    {σ | ∃ (k : ℕ) (φ : setLang.Formula (Fin (k + 1))), IsStratified φ ∧ σ = separationAx k φ} ∪
    {σ | ∃ (k : ℕ) (φ : setLang.Formula (Fin (k + 2))), IsStratified φ ∧ σ = replacementAx k φ}

/-- Formula asserting that `bvar a` is a preordinal: a transitive set strictly linearly ordered by
`∈` (irreflexive, transitive, and trichotomous). -/
def isPreordinalF {α : Type} {k : ℕ} (a : Fin k) : setLang.BoundedFormula α k :=
  let x1 : Fin (k + 1) := addFin k 0 1 (Nat.succ_pos 0)
  let x2 : Fin (k + 2) := addFin k 0 2 (Nat.succ_pos 1)
  let y2 : Fin (k + 2) := addFin k 1 2 (Nat.lt_succ_self 1)
  let x3 : Fin (k + 3) := addFin k 0 3 (Nat.succ_pos 2)
  let y3 : Fin (k + 3) := addFin k 1 3 (Nat.succ_lt_succ (Nat.succ_pos 1))
  let z3 : Fin (k + 3) := addFin k 2 3 (Nat.lt_succ_self 2)
  (∀' (smem x1 (wkFin a 1) ⟹ ∀' (smem y2 x2 ⟹ smem y2 (wkFin a 2)))) ⊓
    (∀' (smem x1 (wkFin a 1) ⟹ ∼(smem x1 x1))) ⊓
    (∀' ∀' ∀' (smem x3 (wkFin a 3) ⟹ smem y3 (wkFin a 3) ⟹ smem z3 (wkFin a 3) ⟹
      smem x3 y3 ⟹ smem y3 z3 ⟹ smem x3 z3)) ⊓
    (∀' ∀' (smem x2 (wkFin a 2) ⟹ smem y2 (wkFin a 2) ⟹
      (smem x2 y2 ⊔ seqF x2 y2 ⊔ smem y2 x2)))

/-- Formula `v = V_α` for a preordinal `α` (as defined in MO 492803 with preordinal in place of
ordinal): `α` is a preordinal and there is a Kuratowski function `f` with `dom(f) = α` such that
`f(β) = {y | ∃ γ ∈ β, y ⊆ f(γ)}` for all `β ∈ α` and `v = {y | ∃ β ∈ α, y ⊆ f(β)}`. -/
def isVStageF {α : Type} {k : ℕ} (a v : Fin k) : setLang.BoundedFormula α k :=
  let h01 : 0 < 1 := Nat.succ_pos 0
  let h02 : 0 < 2 := Nat.succ_pos 1
  let h12 : 1 < 2 := Nat.lt_succ_self 1
  let h03 : 0 < 3 := Nat.succ_pos 2
  let h13 : 1 < 3 := Nat.succ_lt_succ h02
  let h23 : 2 < 3 := Nat.lt_succ_self 2
  let h04 : 0 < 4 := Nat.succ_pos 3
  let h14 : 1 < 4 := Nat.succ_lt_succ h03
  let h24 : 2 < 4 := Nat.succ_lt_succ h13
  let h34 : 3 < 4 := Nat.lt_succ_self 3
  let h06 : 0 < 6 := Nat.succ_pos 5
  let h36 : 3 < 6 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ h03))
  let h46 : 4 < 6 := Nat.succ_lt_succ (Nat.succ_lt_succ h24)
  let h56 : 5 < 6 := Nat.lt_succ_self 5
  isPreordinalF a ⊓
    ∃' (isFuncWithDomF (addFin k 0 1 h01) (wkFin a 1) ⊓
      (∀' (smem (addFin k 1 2 h12) (wkFin a 2) ⟹
        ∀' (hasPairF (addFin k 1 3 h13) (addFin k 2 3 h23) (addFin k 0 3 h03) ⟹
          ∀' (smem (addFin k 3 4 h34) (addFin k 2 4 h24) ⇔
            ∃' (smem (addFin k 4 5 (Nat.lt_succ_self 4))
                  (addFin k 1 5 (Nat.succ_lt_succ h04)) ⊓
              ∃' (hasPairF (addFin k 4 6 h46) (addFin k 5 6 h56) (addFin k 0 6 h06) ⊓
                isSubsetF (addFin k 3 6 h36) (addFin k 5 6 h56))))))) ⊓
      (∀' (smem (addFin k 1 2 h12) (wkFin v 2) ⇔
        ∃' (smem (addFin k 2 3 h23) (wkFin a 3) ⊓
          ∃' (hasPairF (addFin k 2 4 h24) (addFin k 3 4 h34) (addFin k 0 4 h04) ⊓
            isSubsetF (addFin k 1 4 h14) (addFin k 3 4 h34))))))

/-- Axiom asserting that for every preordinal `α` there exists a set `v = V_α`. -/
def preordinalHierarchyAx : setLang.Sentence :=
  ∀' (isPreordinalF 0 ⟹ ∃' isVStageF 0 1)

/-- Term `j(t)` in `embLang`. -/
def jTerm {α : Type} {k : ℕ} (t : embLang.Term (α ⊕ Fin k)) : embLang.Term (α ⊕ Fin k) :=
  Term.func EmbFunc.j ![t]

/-- Embedding axiom: `∀ x ∀ y, x ∈ y ↔ j(x) ∈ j(y)`. -/
def embeddingAx : embLang.Sentence :=
  ∀' ∀' (memF SetRel.mem (bvar 0) (bvar 1) ⇔
    memF SetRel.mem (jTerm (bvar 0)) (jTerm (bvar 1)))

/-- Downshifting axiom: `∃ α, preordinal(α) ∧ j(α) ∈ α`. -/
def downshiftingAx : embLang.Sentence :=
  ∃' (setToEmb.onBoundedFormula (isPreordinalF 0) ⊓
    memF SetRel.mem (jTerm (bvar 0)) (bvar 0))

/-- Full base theory of Stratified ZF with preordinal stages `V_α` and a downshifting external
embedding `j`. -/
def downshiftingStratZFTheory : embLang.Theory :=
  (setToEmb.onSentence '' stratifiedZFTheory) ∪
    {setToEmb.onSentence preordinalHierarchyAx, embeddingAx, downshiftingAx}

/-- One-step downshifting sentence: `∃ α, preordinal(α) ∧ j(α) + 1 = α`, where `β + 1 = β ∪ {β}`. -/
def oneStepDownshiftingAx : embLang.Sentence :=
  ∃' (setToEmb.onBoundedFormula (isPreordinalF 0) ⊓
    ∀' (memF SetRel.mem (bvar 1) (bvar 0) ⇔
      (memF SetRel.mem (bvar 1) (jTerm (bvar 0)) ⊔
        Term.bdEqual (bvar 1) (jTerm (bvar 0)))))

theorem main :
    (downshiftingStratZFTheory ∪ {oneStepDownshiftingAx}).IsSatisfiable := by
  sorry

end OMA.S_mo_495057
