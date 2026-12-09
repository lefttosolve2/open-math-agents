import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.RelIso.Basic

/-!
# MathOverflow 415596: A variant of infinitary equivalence

Let `Σ = {R}` consist of a single binary relation symbol `R`. An `L_{ω₁, ω}`-similarity notion
is an `L_{ω₁, ω}`-sentence `φ` in a finite relational language `Σ'` containing at least `Σ` and
two unary relation symbols `X, Y` that is elementarity-refining: whenever `M ⊨ φ` with
`X^M ↾ Σ ≅ A` and `Y^M ↾ Σ ≅ B`, one has `A ≡_{ω₁, ω} B`. Writing `A ~_φ B` when such an `M`
exists, let `≈_{ω₁, ω}` be the smallest equivalence relation on `Σ`-structures containing all
pairs `(A, B)` with `A ~_φ B` for some `L_{ω₁, ω}`-similarity notion `φ`.

Question: Is `≈_{ω₁, ω}` strictly finer than `≡_{ω₁, ω}`?
-/

namespace OMA.S_mo_415596

/-- A structure in the language `Σ = {R}` consisting of a single binary relation symbol `R`,
with nonempty underlying domain. -/
structure SigmaStruct where
  Carrier : Type
  nonempty : Nonempty Carrier
  rel : Carrier → Carrier → Prop

/-- Formulas of the infinitary logic `L_{ω₁, ω}(Σ)` with `n` free variables, closed under
atomic equality and `R`, Boolean connectives, countable conjunctions and disjunctions over a
fixed finite context of free variables, and single existential and universal quantification. -/
inductive SigmaLω1ωFormula : ℕ → Type
  | top {n : ℕ} : SigmaLω1ωFormula n
  | bot {n : ℕ} : SigmaLω1ωFormula n
  | eq {n : ℕ} : Fin n → Fin n → SigmaLω1ωFormula n
  | rel {n : ℕ} : Fin n → Fin n → SigmaLω1ωFormula n
  | not {n : ℕ} : SigmaLω1ωFormula n → SigmaLω1ωFormula n
  | and {n : ℕ} : SigmaLω1ωFormula n → SigmaLω1ωFormula n → SigmaLω1ωFormula n
  | or {n : ℕ} : SigmaLω1ωFormula n → SigmaLω1ωFormula n → SigmaLω1ωFormula n
  | iInf {n : ℕ} : (ℕ → SigmaLω1ωFormula n) → SigmaLω1ωFormula n
  | iSup {n : ℕ} : (ℕ → SigmaLω1ωFormula n) → SigmaLω1ωFormula n
  | ex {n : ℕ} : SigmaLω1ωFormula (n + 1) → SigmaLω1ωFormula n
  | all {n : ℕ} : SigmaLω1ωFormula (n + 1) → SigmaLω1ωFormula n

/-- A sentence of `L_{ω₁, ω}(Σ)` is a formula with no free variables. -/
abbrev SigmaLω1ωSentence : Type := SigmaLω1ωFormula 0

/-- Satisfaction of an `L_{ω₁, ω}(Σ)`-formula in a `Σ`-structure `A` under `v`. -/
def SigmaFormulaHolds (A : SigmaStruct) :
    {n : ℕ} → SigmaLω1ωFormula n → (Fin n → A.Carrier) → Prop
  | _, .top, _ => True
  | _, .bot, _ => False
  | _, .eq i j, v => v i = v j
  | _, .rel i j, v => A.rel (v i) (v j)
  | _, .not φ, v => ¬ SigmaFormulaHolds A φ v
  | _, .and φ ψ, v => SigmaFormulaHolds A φ v ∧ SigmaFormulaHolds A ψ v
  | _, .or φ ψ, v => SigmaFormulaHolds A φ v ∨ SigmaFormulaHolds A ψ v
  | _, .iInf φs, v => ∀ k : ℕ, SigmaFormulaHolds A (φs k) v
  | _, .iSup φs, v => ∃ k : ℕ, SigmaFormulaHolds A (φs k) v
  | _, .ex φ, v => ∃ x : A.Carrier, SigmaFormulaHolds A φ (Fin.snoc v x)
  | _, .all φ, v => ∀ x : A.Carrier, SigmaFormulaHolds A φ (Fin.snoc v x)

/-- Satisfaction `A ⊨ φ` of an `L_{ω₁, ω}(Σ)`-sentence `φ`. -/
def SigmaStruct.Models (A : SigmaStruct) (φ : SigmaLω1ωSentence) : Prop :=
  SigmaFormulaHolds A φ Fin.elim0

/-- Infinitary elementary equivalence `A ≡_{ω₁, ω} B` of `Σ`-structures. -/
def Lω1ωEquiv (A B : SigmaStruct) : Prop :=
  ∀ φ : SigmaLω1ωSentence, A.Models φ ↔ B.Models φ

/-- A finite relational language `Σ'` containing `Σ = {R}`, two unary relation symbols `X, Y`,
and `extraCount` additional relation symbols of prescribed finite arities. -/
structure ExtRelSig where
  extraCount : ℕ
  extraArity : Fin extraCount → ℕ

/-- A `Σ'`-structure `M` with nonempty underlying domain. -/
structure ExtStruct (sig : ExtRelSig) where
  Carrier : Type
  nonempty : Nonempty Carrier
  relR : Carrier → Carrier → Prop
  relX : Carrier → Prop
  relY : Carrier → Prop
  extraRel : (i : Fin sig.extraCount) → (Fin (sig.extraArity i) → Carrier) → Prop

/-- The relativized reduct isomorphism condition `X^M ↾ Σ ≅ A`. -/
def InducedXIso {sig : ExtRelSig} (M : ExtStruct sig) (A : SigmaStruct) : Prop :=
  Nonempty ((fun a b : { m : M.Carrier // M.relX m } => M.relR a.1 b.1) ≃r A.rel)

/-- The relativized reduct isomorphism condition `Y^M ↾ Σ ≅ B`. -/
def InducedYIso {sig : ExtRelSig} (M : ExtStruct sig) (B : SigmaStruct) : Prop :=
  Nonempty ((fun a b : { m : M.Carrier // M.relY m } => M.relR a.1 b.1) ≃r B.rel)

/-- Formulas of `L_{ω₁, ω}(Σ')` with `n` free variables. -/
inductive Lω1ωFormula (sig : ExtRelSig) : ℕ → Type
  | top {n : ℕ} : Lω1ωFormula sig n
  | bot {n : ℕ} : Lω1ωFormula sig n
  | eq {n : ℕ} : Fin n → Fin n → Lω1ωFormula sig n
  | relR {n : ℕ} : Fin n → Fin n → Lω1ωFormula sig n
  | relX {n : ℕ} : Fin n → Lω1ωFormula sig n
  | relY {n : ℕ} : Fin n → Lω1ωFormula sig n
  | extra {n : ℕ} (i : Fin sig.extraCount) :
      (Fin (sig.extraArity i) → Fin n) → Lω1ωFormula sig n
  | not {n : ℕ} : Lω1ωFormula sig n → Lω1ωFormula sig n
  | and {n : ℕ} : Lω1ωFormula sig n → Lω1ωFormula sig n → Lω1ωFormula sig n
  | or {n : ℕ} : Lω1ωFormula sig n → Lω1ωFormula sig n → Lω1ωFormula sig n
  | iInf {n : ℕ} : (ℕ → Lω1ωFormula sig n) → Lω1ωFormula sig n
  | iSup {n : ℕ} : (ℕ → Lω1ωFormula sig n) → Lω1ωFormula sig n
  | ex {n : ℕ} : Lω1ωFormula sig (n + 1) → Lω1ωFormula sig n
  | all {n : ℕ} : Lω1ωFormula sig (n + 1) → Lω1ωFormula sig n

/-- A sentence of `L_{ω₁, ω}(Σ')` is a formula with no free variables. -/
abbrev Lω1ωSentence (sig : ExtRelSig) : Type := Lω1ωFormula sig 0

/-- Satisfaction of an `L_{ω₁, ω}(Σ')`-formula in a `Σ'`-structure `M` under `v`. -/
def ExtFormulaHolds {sig : ExtRelSig} (M : ExtStruct sig) :
    {n : ℕ} → Lω1ωFormula sig n → (Fin n → M.Carrier) → Prop
  | _, .top, _ => True
  | _, .bot, _ => False
  | _, .eq i j, v => v i = v j
  | _, .relR i j, v => M.relR (v i) (v j)
  | _, .relX i, v => M.relX (v i)
  | _, .relY i, v => M.relY (v i)
  | _, .extra i f, v => M.extraRel i (fun j => v (f j))
  | _, .not φ, v => ¬ ExtFormulaHolds M φ v
  | _, .and φ ψ, v => ExtFormulaHolds M φ v ∧ ExtFormulaHolds M ψ v
  | _, .or φ ψ, v => ExtFormulaHolds M φ v ∨ ExtFormulaHolds M ψ v
  | _, .iInf φs, v => ∀ k : ℕ, ExtFormulaHolds M (φs k) v
  | _, .iSup φs, v => ∃ k : ℕ, ExtFormulaHolds M (φs k) v
  | _, .ex φ, v => ∃ x : M.Carrier, ExtFormulaHolds M φ (Fin.snoc v x)
  | _, .all φ, v => ∀ x : M.Carrier, ExtFormulaHolds M φ (Fin.snoc v x)

/-- Satisfaction `M ⊨ φ` of an `L_{ω₁, ω}(Σ')`-sentence `φ`. -/
def ExtStruct.Models {sig : ExtRelSig} (M : ExtStruct sig) (φ : Lω1ωSentence sig) : Prop :=
  ExtFormulaHolds M φ Fin.elim0

/-- The similarity relation `A ~_φ B`: there exists `M ⊨ φ` with `X^M ↾ Σ ≅ A` and
`Y^M ↾ Σ ≅ B`. -/
def SimRel {sig : ExtRelSig} (φ : Lω1ωSentence sig) (A B : SigmaStruct) : Prop :=
  ∃ M : ExtStruct sig, M.Models φ ∧ InducedXIso M A ∧ InducedYIso M B

/-- An `L_{ω₁, ω}`-similarity notion is an elementarity-refining `L_{ω₁, ω}(Σ')`-sentence `φ`:
whenever `A ~_φ B`, one has `A ≡_{ω₁, ω} B`. -/
def IsLω1ωSimilarityNotion {sig : ExtRelSig} (φ : Lω1ωSentence sig) : Prop :=
  ∀ A B : SigmaStruct, SimRel φ A B → Lω1ωEquiv A B

/-- One-step similarity through an `L_{ω₁, ω}`-similarity notion in some finite relational
extension `Σ'` of `Σ` with two unary relation symbols `X, Y`. -/
def Lω1ωSimStep (A B : SigmaStruct) : Prop :=
  ∃ (sig : ExtRelSig) (φ : Lω1ωSentence sig),
    IsLω1ωSimilarityNotion φ ∧ SimRel φ A B

/-- The equivalence relation `≈_{ω₁, ω}` on `Σ`-structures: the smallest equivalence relation
containing all pairs `(A, B)` with `A ~_φ B` for some `L_{ω₁, ω}`-similarity notion `φ`. -/
def Lω1ωApprox : SigmaStruct → SigmaStruct → Prop :=
  Relation.EqvGen Lω1ωSimStep

/-- `≈_{ω₁, ω}` refines `≡_{ω₁, ω}` and is strictly finer than `≡_{ω₁, ω}`. -/
theorem main :
    (∀ A B : SigmaStruct, Lω1ωApprox A B → Lω1ωEquiv A B) ∧
    ∃ A B : SigmaStruct, Lω1ωEquiv A B ∧ ¬ Lω1ωApprox A B := by
  sorry

end OMA.S_mo_415596
