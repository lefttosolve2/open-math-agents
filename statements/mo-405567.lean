import Mathlib

namespace OMA.S_mo_405567

/-- The relation symbols of the first-order language of set theory: a single binary relation `∈`. -/
inductive SetRel : ℕ → Type
  | mem : SetRel 2

/-- The pure first-order language `{∈}` of `ZF` (without the partial function symbol `j`). -/
def LSet : FirstOrder.Language :=
  { Functions := fun _ => Empty
    Relations := SetRel }

/-- The membership relation of an `LSet`-structure `M`. -/
def Mem (M : Type*) [LSet.Structure M] (x y : M) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := LSet) SetRel.mem ![x, y]

/-- Subset relation inside `M`. -/
def IsSub (M : Type*) [LSet.Structure M] (x y : M) : Prop :=
  ∀ z : M, Mem M z x → Mem M z y

/-- `e` is the empty set in `M`. -/
def IsEmpty (M : Type*) [LSet.Structure M] (e : M) : Prop :=
  ∀ z : M, ¬ Mem M z e

/-- `p` is the unordered pair `{a, b}` in `M`. -/
def IsPair (M : Type*) [LSet.Structure M] (a b p : M) : Prop :=
  ∀ z : M, Mem M z p ↔ z = a ∨ z = b

/-- `s` is the singleton `{a}` in `M`. -/
def IsSing (M : Type*) [LSet.Structure M] (a s : M) : Prop :=
  ∀ z : M, Mem M z s ↔ z = a

/-- `p` is the Kuratowski ordered pair `(a, b) = {{a}, {a, b}}` in `M`. -/
def IsKPair (M : Type*) [LSet.Structure M] (a b p : M) : Prop :=
  ∃ s q : M, IsSing M a s ∧ IsPair M a b q ∧ IsPair M s q p

/-- `U` is the union `⋃ A` in `M`. -/
def IsUnion (M : Type*) [LSet.Structure M] (A U : M) : Prop :=
  ∀ z : M, Mem M z U ↔ ∃ x : M, Mem M x A ∧ Mem M z x

/-- `P` is the powerset `𝒫(A)` in `M`. -/
def IsPowerset (M : Type*) [LSet.Structure M] (A P : M) : Prop :=
  ∀ z : M, Mem M z P ↔ IsSub M z A

/-- `s` is the ordinal successor `x ∪ {x}` in `M`. -/
def IsSucc (M : Type*) [LSet.Structure M] (x s : M) : Prop :=
  ∀ z : M, Mem M z s ↔ Mem M z x ∨ z = x

/-- `x` is a transitive set in `M`. -/
def IsTransitive (M : Type*) [LSet.Structure M] (x : M) : Prop :=
  ∀ y z : M, Mem M z y → Mem M y x → Mem M z x

/-- `α` is a von Neumann ordinal in `M`. -/
def IsOrdinal (M : Type*) [LSet.Structure M] (α : M) : Prop :=
  IsTransitive M α ∧
    (∀ y : M, Mem M y α → IsTransitive M y) ∧
    (∀ y z : M, Mem M y α → Mem M z α → Mem M y z ∨ y = z ∨ Mem M z y)

/-- `α` is a limit ordinal in `M` (nonzero and without a greatest element). -/
def IsLimitOrdinal (M : Type*) [LSet.Structure M] (α : M) : Prop :=
  IsOrdinal M α ∧ (∃ x : M, Mem M x α) ∧ ∀ β : M, Mem M β α → ∃ γ : M, Mem M γ α ∧ Mem M β γ

/-- `F` is the cumulative hierarchy function `γ ↦ V_γ` on `{γ | γ ≤ α}` inside `M`. -/
def IsCumulFn (M : Type*) [LSet.Structure M] (α F : M) : Prop :=
  (∀ p : M, Mem M p F → ∃ γ v : M, (Mem M γ α ∨ γ = α) ∧ IsKPair M γ v p) ∧
  (∀ γ : M, (Mem M γ α ∨ γ = α) → ∃! v : M, ∃ p : M, Mem M p F ∧ IsKPair M γ v p) ∧
  (∀ γ v p : M, Mem M p F → IsKPair M γ v p →
    ∀ z : M, Mem M z v ↔ ∃ δ w q : M, Mem M δ γ ∧ Mem M q F ∧ IsKPair M δ w q ∧ IsSub M z w)

/-- `V` is the cumulative hierarchy stage `V_α` inside `M`. -/
def IsCumulStage (M : Type*) [LSet.Structure M] (α V : M) : Prop :=
  ∃ F p : M, IsCumulFn M α F ∧ Mem M p F ∧ IsKPair M α V p

/-- `M` satisfies all first-order axioms of `ZF` in the pure language `{∈}`. -/
def ModelsZF (M : Type*) [LSet.Structure M] : Prop :=
  (∀ x y : M, (∀ z : M, Mem M z x ↔ Mem M z y) → x = y) ∧
  (∃ e : M, IsEmpty M e) ∧
  (∀ a b : M, ∃ p : M, IsPair M a b p) ∧
  (∀ A : M, ∃ U : M, IsUnion M A U) ∧
  (∀ A : M, ∃ P : M, IsPowerset M A P) ∧
  (∃ I : M, (∃ e : M, IsEmpty M e ∧ Mem M e I) ∧
    ∀ x : M, Mem M x I → ∃ s : M, IsSucc M x s ∧ Mem M s I) ∧
  (∀ A : M, (∃ x : M, Mem M x A) →
    ∃ x : M, Mem M x A ∧ ∀ y : M, Mem M y x → ¬ Mem M y A) ∧
  (∀ (k : ℕ) (φ : LSet.BoundedFormula Empty (k + 1)) (p : Fin k → M) (A : M),
    ∃ B : M, ∀ x : M, Mem M x B ↔ Mem M x A ∧ φ.Realize Empty.elim (Fin.cons x p)) ∧
  (∀ (k : ℕ) (φ : LSet.BoundedFormula Empty (k + 2)) (p : Fin k → M) (A : M),
    (∀ x : M, Mem M x A → ∀ y₁ y₂ : M,
      φ.Realize Empty.elim (Fin.cons x (Fin.cons y₁ p)) →
      φ.Realize Empty.elim (Fin.cons x (Fin.cons y₂ p)) → y₁ = y₂) →
    ∃ B : M, ∀ y : M, Mem M y B ↔
      ∃ x : M, Mem M x A ∧ φ.Realize Empty.elim (Fin.cons x (Fin.cons y p)))

/-- MathOverflow 405567: Is it consistent to expand `ZF` (in the pure language `{∈}`, so `j`
does not appear in instances of Separation or Replacement) with a partial function `j` such that:
1. `∃ α`, `α` is a limit ordinal and `j : V_α → V_{α+1}` is a bijection;
2. `∀ A ∃ B, B = {{j(m), j(n)} | {n, m} ∈ A}`;
3. `∀ A ∃ B, B = {{n, m} | {j(m), j(n)} ∈ A}`? -/
theorem main :
    ∃ (M : Type) (_ : LSet.Structure M) (α α1 Vα Vα1 : M) (j : M → M),
      ModelsZF M ∧
      IsLimitOrdinal M α ∧
      IsSucc M α α1 ∧
      IsCumulStage M α Vα ∧
      IsCumulStage M α1 Vα1 ∧
      (∀ x : M, Mem M x Vα → Mem M (j x) Vα1) ∧
      (∀ x y : M, Mem M x Vα → Mem M y Vα → j x = j y → x = y) ∧
      (∀ y : M, Mem M y Vα1 → ∃ x : M, Mem M x Vα ∧ j x = y) ∧
      (∀ A : M, ∃ B : M, ∀ z : M, Mem M z B ↔
        ∃ m n p : M, Mem M m Vα ∧ Mem M n Vα ∧ IsPair M n m p ∧ Mem M p A ∧
          IsPair M (j m) (j n) z) ∧
      (∀ A : M, ∃ B : M, ∀ z : M, Mem M z B ↔
        ∃ m n q : M, Mem M m Vα ∧ Mem M n Vα ∧ IsPair M (j m) (j n) q ∧ Mem M q A ∧
          IsPair M n m z)
  := by
  sorry

end OMA.S_mo_405567
