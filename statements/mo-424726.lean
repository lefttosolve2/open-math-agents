import Mathlib.Data.Set.Basic

/-!
# Choicelessly assigning ordinals to fast growing functions
Source: Charles Wang, https://mathoverflow.net/questions/424726
Credit: @iliyaaa7

We follow the final edit (partial domain, strict separation of fibres).
"Choicelessly" asks whether ZF entails existence. We use the semantic
formulation over set-sized first-order models, including nonstandard ones.
By completeness and downward Lowenheim-Skolem, carriers in Type suffice.
All ordinals, natural numbers, functions and comparisons are internal.
-/

namespace OMA.S_mo_424726

variable {M : Type}

/-- Truth predicates of finite first-order formulas in the language of
membership. An environment supplies parameters via the other free slots. -/
inductive FormulaPred (E : M → M → Prop) : ((ℕ → M) → Prop) → Prop where
  | eqv (i j : ℕ) : FormulaPred E (fun s => s i = s j)
  | mem (i j : ℕ) : FormulaPred E (fun s => E (s i) (s j))
  | neg {p} : FormulaPred E p → FormulaPred E (fun s => ¬ p s)
  | conj {p q} : FormulaPred E p → FormulaPred E q → FormulaPred E (fun s => p s ∧ q s)
  | ex (i : ℕ) {p} : FormulaPred E p →
      FormulaPred E (fun s => ∃ x, p (Function.update s i x))

variable (E : M → M → Prop)

def Sub (a b : M) : Prop := ∀ x, E x a → E x b

def Succ (a b : M) : Prop := ∀ x, E x b ↔ E x a ∨ x = a

/-- First-order ZF with the separation and replacement schemes.
Foundation is internal and does not impose external well-foundedness. -/
structure ModelsZF : Prop where
  emptySet : ∃ a, ∀ x, ¬ E x a
  ext : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  pair : ∀ a b, ∃ c, ∀ x, E x c ↔ x = a ∨ x = b
  unionSet : ∀ a, ∃ b, ∀ x, E x b ↔ ∃ y, E y a ∧ E x y
  power : ∀ a, ∃ b, ∀ x, E x b ↔ Sub E x a
  infinity : ∃ a z, (∀ x, ¬ E x z) ∧ E z a ∧ ∀ x, E x a → ∃ y, Succ E x y ∧ E y a
  foundation : ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a
  sep : ∀ p, FormulaPred E p → ∀ (s : ℕ → M) a, ∃ b, ∀ x,
    E x b ↔ E x a ∧ p (Function.update s 0 x)
  repl : ∀ p, FormulaPred E p → ∀ (s : ℕ → M) a,
    (∀ x, E x a → ∃! y, p (Function.update (Function.update s 0 x) 1 y)) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ p (Function.update (Function.update s 0 x) 1 y)

def Ord (a : M) : Prop :=
  (∀ x, E x a → Sub E x a) ∧
  ∀ x y, E x a → E y a → x = y ∨ E x y ∨ E y x

def LimitOrd (a : M) : Prop :=
  Ord E a ∧ (∃ x, E x a) ∧ ∀ x, E x a → ∃ y, E y a ∧ E x y

def PairCode (p x y : M) : Prop :=
  ∀ z, E z p ↔ (∀ t, E t z ↔ t = x) ∨ (∀ t, E t z ↔ t = x ∨ t = y)

def AtVal (f x y : M) : Prop := ∃ p, E p f ∧ PairCode E p x y

def Func (f a b : M) : Prop :=
  (∀ p, E p f → ∃ x y, E x a ∧ E y b ∧ PairCode E p x y) ∧
  ∀ x, E x a → ∃! y, AtVal E f x y

def Counted (w a : M) : Prop :=
  ∃ f, Func E f a w ∧ ∀ x y z, AtVal E f x z → AtVal E f y z → x = y

def Earlier (w x y : M) : Prop :=
  ∃ k, E k w ∧ ∀ n, E n w → E k n →
    ∀ u v, AtVal E x n u → AtVal E y n v → E u v

def HasRanking : Prop :=
  ∃ w a D f, LimitOrd E w ∧ (∀ i, E i w → ¬ LimitOrd E i) ∧
    Ord E a ∧ ¬ Counted E w a ∧ (∀ i, E i a → Counted E w i) ∧
    (∀ x, E x D → Func E x w w) ∧ Func E f D a ∧
    (∀ i, E i a → ∃ x, E x D ∧ AtVal E f x i) ∧
    ∀ x y i j, AtVal E f x i → AtVal E f y j → E i j → Earlier E w x y

theorem main : ∀ (M : Type) (R : M → M → Prop), ModelsZF R → HasRanking R := by
  sorry

end OMA.S_mo_424726
