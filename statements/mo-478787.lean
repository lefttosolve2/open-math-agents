import Mathlib.ModelTheory.Semantics

/-!
# Consistency of all sets being Dedekind-finite in ZF with weak infinity and unbounded cardinality

Source: https://mathoverflow.net/questions/478787

Start from the first-order axioms of `ZF` in the language `{∈}` (Extensionality, Empty Set,
Pairing, Union, Regularity, and the full Separation and Replacement schemas with parameters),
replace the Axiom of Infinity by an axiom asserting the existence of a set having no injection
into any von Neumann natural, and replace the Axiom of Power Set by the axiom of unbounded
cardinality asserting that for every set `x` there is a set `y` such that `x` injects into `y`
and `y` does not inject into `x`.

This states Question 1: it is consistent with this theory (satisfiable by a nonempty
first-order `{∈}`-structure) that every set is Dedekind-finite.

Not stated here: Question 2, whether the theory can interpret `ZFC` through `L`.
-/

namespace OMA.S_mo_478787

open FirstOrder

/-- The sole nonlogical symbol of first-order set theory is binary membership `∈`. -/
inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

/-- The first-order language `{∈}` of set theory. -/
def membershipLanguage : Language where
  Functions := fun _ => Empty
  Relations := MembershipSymbol

/-- Interpretation of the membership relation `x ∈ y` in a `membershipLanguage`-structure `M`. -/
def IsMem (M : Type) [membershipLanguage.Structure M] (x y : M) : Prop :=
  Language.Structure.RelMap (L := membershipLanguage) MembershipSymbol.mem ![x, y]

/-- `p` is the unordered pair `{a, b}` in `M`. -/
def IsUnorderedPair (M : Type) [membershipLanguage.Structure M] (p a b : M) : Prop :=
  ∀ z : M, IsMem M z p ↔ z = a ∨ z = b

/-- `q` is the Kuratowski ordered pair `{{a}, {a, b}}` in `M`. -/
def IsOrderedPair (M : Type) [membershipLanguage.Structure M] (q a b : M) : Prop :=
  ∃ s p : M, IsUnorderedPair M s a a ∧ IsUnorderedPair M p a b ∧ IsUnorderedPair M q s p

/-- `f` is (the Kuratowski graph of) an injective function from `x` into `y` in `M`. -/
def IsInjectionSet (M : Type) [membershipLanguage.Structure M] (f x y : M) : Prop :=
  (∀ q : M, IsMem M q f → ∃ a b : M, IsMem M a x ∧ IsMem M b y ∧ IsOrderedPair M q a b) ∧
  (∀ a : M, IsMem M a x → ∃ b : M, IsMem M b y ∧
    (∃ q : M, IsMem M q f ∧ IsOrderedPair M q a b) ∧
    (∀ b' q' : M, IsMem M q' f → IsOrderedPair M q' a b' → b' = b)) ∧
  (∀ a₁ a₂ b q₁ q₂ : M, IsMem M q₁ f → IsMem M q₂ f →
    IsOrderedPair M q₁ a₁ b → IsOrderedPair M q₂ a₂ b → a₁ = a₂)

/-- There exists an injection from `x` into `y` in `M`. -/
def InjectsInto (M : Type) [membershipLanguage.Structure M] (x y : M) : Prop :=
  ∃ f : M, IsInjectionSet M f x y

/-- `x` is Dedekind-finite in `M`: every injection `f : x → x` in `M` is surjective onto `x`. -/
def IsDedekindFiniteSet (M : Type) [membershipLanguage.Structure M] (x : M) : Prop :=
  ∀ f : M, IsInjectionSet M f x x →
    ∀ b : M, IsMem M b x → ∃ a q : M, IsMem M a x ∧ IsMem M q f ∧ IsOrderedPair M q a b

/-- `x` is a transitive set in `M`. -/
def IsTransitiveSet (M : Type) [membershipLanguage.Structure M] (x : M) : Prop :=
  ∀ y z : M, IsMem M y x → IsMem M z y → IsMem M z x

/-- `α` is a von Neumann ordinal in `M`: a transitive set whose elements are all transitive. -/
def IsVonNeumannOrdinal (M : Type) [membershipLanguage.Structure M] (α : M) : Prop :=
  IsTransitiveSet M α ∧ ∀ y : M, IsMem M y α → IsTransitiveSet M y

/-- `m` is the ordinal successor `k ∪ {k}` of `k` in `M`. -/
def IsSuccessorSet (M : Type) [membershipLanguage.Structure M] (m k : M) : Prop :=
  ∀ z : M, IsMem M z m ↔ IsMem M z k ∨ z = k

/-- `n` is a von Neumann natural (finite von Neumann ordinal) in `M`: a von Neumann ordinal such
that `n` and every element of `n` is either empty or a successor ordinal. -/
def IsVonNeumannNat (M : Type) [membershipLanguage.Structure M] (n : M) : Prop :=
  IsVonNeumannOrdinal M n ∧
    ∀ m : M, (m = n ∨ IsMem M m n) → (∃ z : M, IsMem M z m) →
      ∃ k : M, IsVonNeumannOrdinal M k ∧ IsSuccessorSet M m k

/-- Axiom of Extensionality. -/
def ModelsExtensionality (M : Type) [membershipLanguage.Structure M] : Prop :=
  ∀ x y : M, (∀ z : M, IsMem M z x ↔ IsMem M z y) → x = y

/-- Axiom of Empty Set. -/
def ModelsEmptySet (M : Type) [membershipLanguage.Structure M] : Prop :=
  ∃ e : M, ∀ z : M, ¬ IsMem M z e

/-- Axiom of Pairing. -/
def ModelsPairing (M : Type) [membershipLanguage.Structure M] : Prop :=
  ∀ a b : M, ∃ p : M, IsUnorderedPair M p a b

/-- Axiom of Union. -/
def ModelsUnion (M : Type) [membershipLanguage.Structure M] : Prop :=
  ∀ a : M, ∃ u : M, ∀ z : M, IsMem M z u ↔ ∃ b : M, IsMem M b a ∧ IsMem M z b

/-- Axiom of Regularity (Foundation). -/
def ModelsRegularity (M : Type) [membershipLanguage.Structure M] : Prop :=
  ∀ a : M, (∃ y : M, IsMem M y a) →
    ∃ y : M, IsMem M y a ∧ ∀ z : M, ¬ (IsMem M z y ∧ IsMem M z a)

/-- Axiom schema of Separation for all first-order `{∈}`-formulas with parameters. -/
def ModelsSeparation (M : Type) [membershipLanguage.Structure M] : Prop :=
  ∀ (k : ℕ) (φ : membershipLanguage.BoundedFormula Empty (k + 1)) (p : Fin k → M) (a : M),
    ∃ b : M, ∀ x : M, IsMem M x b ↔
      IsMem M x a ∧ φ.Realize Empty.elim (Fin.snoc p x)

/-- Axiom schema of Replacement for all first-order `{∈}`-formulas with parameters. -/
def ModelsReplacement (M : Type) [membershipLanguage.Structure M] : Prop :=
  ∀ (k : ℕ) (φ : membershipLanguage.BoundedFormula Empty (k + 2)) (p : Fin k → M) (a : M),
    (∀ x : M, IsMem M x a → ∀ y₁ y₂ : M,
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y₁) →
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y₂) → y₁ = y₂) →
    ∃ b : M, ∀ y : M, IsMem M y b ↔
      ∃ x : M, IsMem M x a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc p x) y)

/-- Replacement for the Axiom of Infinity: existence of a set with no injection into any von
Neumann natural. -/
def ModelsWeakInfinity (M : Type) [membershipLanguage.Structure M] : Prop :=
  ∃ x : M, ∀ n : M, IsVonNeumannNat M n → ¬ InjectsInto M x n

/-- Axiom of Unbounded Cardinality (replacing Power Set): for every set `x`, there is a set `y`
such that `x` injects into `y` and `y` does not inject into `x`. -/
def ModelsUnboundedCardinality (M : Type) [membershipLanguage.Structure M] : Prop :=
  ∀ x : M, ∃ y : M, InjectsInto M x y ∧ ¬ InjectsInto M y x

/-- The modified `ZF` theory obtained by replacing Infinity with `ModelsWeakInfinity` and
Power Set with `ModelsUnboundedCardinality`. -/
def ModelsModifiedZF (M : Type) [membershipLanguage.Structure M] : Prop :=
  ModelsExtensionality M ∧
  ModelsEmptySet M ∧
  ModelsPairing M ∧
  ModelsUnion M ∧
  ModelsRegularity M ∧
  ModelsSeparation M ∧
  ModelsReplacement M ∧
  ModelsWeakInfinity M ∧
  ModelsUnboundedCardinality M

/-- Every set in `M` is Dedekind-finite. -/
def ModelsAllDedekindFinite (M : Type) [membershipLanguage.Structure M] : Prop :=
  ∀ x : M, IsDedekindFiniteSet M x

theorem main :
    ∃ (M : Type) (_ : Nonempty M) (inst : membershipLanguage.Structure M),
      @ModelsModifiedZF M inst ∧ @ModelsAllDedekindFinite M inst := by
  sorry

end OMA.S_mo_478787
