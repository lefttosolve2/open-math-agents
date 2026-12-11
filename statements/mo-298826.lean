import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# $\omega_1$-like elementary chains from long countable elementary chains

Source: https://mathoverflow.net/questions/298826

For a countable first-order theory `T` and a proper elementary chain `{A_i}_{i < α}` of models of
`T` indexed by a nonzero countable ordinal `α`, form the expanded structure
`A_α* = (⋃_{i < α} A_i, ≤)` in `L ∪ {≤}` where `x ≤ y ↔ ∀ i < α, y ∈ A_i → x ∈ A_i`.
The question asks whether for every countable first-order theory `T` there exists a (nonzero)
countable ordinal `α_T` such that for every proper elementary chain `{A_i}_{i < α_T}` of
(countable) models of `T`, there exists an `ω₁`-like structure `B ≡ A_{α_T}*` (meaning `|B| = ℵ₁`
and `|{y ∈ B | B ⊨ y ≤ x}| = ℵ₀` for every `x ∈ B`).
-/

namespace OMA.S_mo_298826

open FirstOrder
open scoped FirstOrder

/-- The language `L` expanded by a new binary relation symbol `≤`. -/
abbrev withLe (L : FirstOrder.Language.{0, 0}) : FirstOrder.Language.{0, 0} :=
  L.sum FirstOrder.Language.order

/-- A proper elementary chain `{A_i}_{i < α}` of countable models of `T`, represented via its
ambient union `U = ⋃_{i < α} A_i` and elementary substructures `sub i ⪯ U`.
Restricting to countable models matches the title "long countable elementary chains" (and is
equivalent for countable `L` and countable `α` by Downward Löwenheim–Skolem). -/
structure ProperElementaryChain (L : FirstOrder.Language.{0, 0}) (T : L.Theory)
    (α : Ordinal.{0}) where
  /-- Ambient union `⋃_{i < α} A_i`. -/
  U : Type 0
  /-- Ambient `L`-structure on the union. -/
  instStructure : L.Structure U
  /-- The chain of elementary substructures `A_i ⪯ U` for `i < α`. -/
  sub : Set.Iio α → @FirstOrder.Language.ElementarySubstructure L U instStructure
  /-- Strict properness: `A_i ⊊ A_j` whenever `i < j < α`. -/
  strictMono : StrictMono sub
  /-- The chain covers the ambient union `U`. -/
  covers : (⋃ i : Set.Iio α, (sub i : Set U)) = Set.univ
  /-- Every stage `A_i` is a model of `T`. -/
  models : ∀ i : Set.Iio α,
    @FirstOrder.Language.Theory.Model L (sub i)
      (@FirstOrder.Language.ElementarySubstructure.inducedStructure L U instStructure (sub i)) T
  /-- Every stage `A_i` is countable. -/
  countable : ∀ i : Set.Iio α, Countable (sub i)

/-- The binary preorder `x ≤ y ↔ ∀ i < α, y ∈ A_i → x ∈ A_i` on the union of a chain. -/
def chainLe {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {α : Ordinal.{0}}
    (C : ProperElementaryChain L T α) (x y : C.U) : Prop :=
  ∀ i : Set.Iio α, y ∈ C.sub i → x ∈ C.sub i

/-- The `Language.order`-structure on `C.U` interpreting `≤` by `chainLe C`. -/
abbrev chainOrderStructure {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {α : Ordinal.{0}}
    (C : ProperElementaryChain L T α) : FirstOrder.Language.order.Structure C.U :=
  { funMap := fun f _ => Empty.elim f
    RelMap := fun {n} r x =>
      match n, r with
      | 2, .le => chainLe C (x 0) (x 1) }

/-- The expanded structure `A_α* = (⋃_{i < α} A_i, ≤)` in the language `withLe L`. -/
abbrev chainStarStructure {L : FirstOrder.Language.{0, 0}} {T : L.Theory} {α : Ordinal.{0}}
    (C : ProperElementaryChain L T α) : (withLe L).Structure C.U :=
  @FirstOrder.Language.sumStructure L FirstOrder.Language.order C.U
    C.instStructure (chainOrderStructure C)

/-- The interpretation of the new binary predicate `≤` in any `(withLe L)`-structure. -/
def leRel {L : FirstOrder.Language.{0, 0}} {B : Type 0}
    (S : (withLe L).Structure B) (x y : B) : Prop :=
  @FirstOrder.Language.Structure.RelMap (withLe L) B S 2
    (Sum.inr FirstOrder.Language.orderRel.le) ![x, y]

/-- A `(withLe L)`-structure `B` is `ω₁`-like if `|B| = ℵ₁` and every `≤`-initial segment
`{y ∈ B | B ⊨ y ≤ x}` has cardinality `ℵ₀`. -/
def IsOmega1Like {L : FirstOrder.Language.{0, 0}} (B : Type 0)
    (S : (withLe L).Structure B) : Prop :=
  Cardinal.mk B = Cardinal.aleph 1 ∧
    ∀ x : B, Cardinal.mk {y : B // leRel S y x} = Cardinal.aleph 0

theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
      ∃ α : Ordinal.{0}, 0 < α ∧ α.card ≤ Cardinal.aleph 0 ∧
        ∀ (C : ProperElementaryChain L T α),
          ∃ (B : Type 0) (S : (withLe L).Structure B),
            @FirstOrder.Language.ElementarilyEquivalent (withLe L) C.U B
              (chainStarStructure C) S ∧
            IsOmega1Like B S := by
  sorry

end OMA.S_mo_298826
