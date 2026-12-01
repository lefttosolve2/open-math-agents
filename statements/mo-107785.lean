import Mathlib

/-!
# Can a countable disjoint sum of rigid metrizable spaces fail to be metrizable in ZF?

Source: https://mathoverflow.net/questions/107785
Credit: @tomkimberlin

David Feldman explicitly asks for a model with this property. We state that
existence question relative to the existence of a model of ZF. Arbitrary sets, sequences of neighborhoods and maps are
coded inside a first-order membership model of ZF, which can be nonstandard.
The countably many summands are given as a sequence indexed by the model's ω.

We use the choice-free countable-uniformity criterion for metrizability:
symmetric entourages starting with the whole square, separated intersection,
and triple composition at level n+1 contained in level n. The induced
neighborhoods must give exactly the supplied topology. A metric gives these
relations using decreasing radii. Conversely, Frink's chain pseudometric
uses the infimum of dyadic costs of finite paths. The triple-composition
inequality bounds its balls between successive entourages, and separation
makes it a metric. This construction takes place in ZF separately for any
one given sequence. See A. H. Frink, *Distance functions and the metrization
problem*, Bull. Amer. Math. Soc. 43 (1937), 133–142.
-/

namespace OMA.S_mo_107785

variable {M : Type*}

/-- The arguments of `E` are the element and the containing set, in that order. -/
def Sub (E : M → M → Prop) (a b : M) : Prop := ∀ x, E x a → E x b

def Empty (E : M → M → Prop) (z : M) : Prop := ∀ x, ¬ E x z

/-- The von Neumann successor. -/
def Succ (E : M → M → Prop) (a s : M) : Prop :=
  ∀ x, E x s ↔ E x a ∨ x = a

def InductiveSet (E : M → M → Prop) (a : M) : Prop :=
  (∃ z, Empty E z ∧ E z a) ∧ ∀ x, E x a → ∃ s, Succ E x s ∧ E s a

def IsOmega (E : M → M → Prop) (w : M) : Prop :=
  InductiveSet E w ∧ ∀ a, InductiveSet E a → Sub E w a

def IsReal (E : M → M → Prop) (w x : M) : Prop := Sub E x w

def UnorderedPair (E : M → M → Prop) (a b p : M) : Prop :=
  ∀ z, E z p ↔ z = a ∨ z = b

/-- The Kuratowski ordered pair. -/
def Pair (E : M → M → Prop) (x y p : M) : Prop :=
  ∃ s t, UnorderedPair E x x s ∧ UnorderedPair E x y t ∧ UnorderedPair E s t p

def Eval (E : M → M → Prop) (f x y : M) : Prop := ∃ p, Pair E x y p ∧ E p f

def Cartesian (E : M → M → Prop) (a b c : M) : Prop :=
  ∀ p, E p c ↔ ∃ x y, E x a ∧ E y b ∧ Pair E x y p

def Power (E : M → M → Prop) (a b : M) : Prop :=
  ∀ x, E x b ↔ Sub E x a

def RelBetween (E : M → M → Prop) (r a b : M) : Prop :=
  ∀ p, E p r → ∃ x y, E x a ∧ E y b ∧ Pair E x y p

def RelOn (E : M → M → Prop) (r a : M) : Prop := RelBetween E r a a

/-- A set-coded total single-valued graph with the indicated domain and codomain. -/
def FunOn (E : M → M → Prop) (f a b : M) : Prop :=
  RelBetween E f a b ∧ ∀ x, E x a → ∃! y, E y b ∧ Eval E f x y

/-- Pure membership-language formulas with de Bruijn indices. A quantifier
inserts its variable at index zero and shifts the older variables. -/
inductive MemFormula
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | bot
  | imp (p q : MemFormula)
  | all (p : MemFormula)

def consAssignment (x : M) (ρ : ℕ → M) : ℕ → M
  | 0 => x
  | n + 1 => ρ n

def MemFormula.realizes (E : M → M → Prop) (ρ : ℕ → M) : MemFormula → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => E (ρ i) (ρ j)
  | .bot => False
  | .imp p q => p.realizes E ρ → q.realizes E ρ
  | .all p => ∀ x, p.realizes E (consAssignment x ρ)

/-- Separation and replacement apply to every ordinary first-order formula
with arbitrary model parameters. The remaining fields are the usual ZF axioms. -/
structure ModelsZF (E : M → M → Prop) : Prop where
  extensionality : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  empty : ∃ z, Empty E z
  pairing : ∀ a b, ∃ p, UnorderedPair E a b p
  union_set : ∀ a, ∃ u, ∀ x, E x u ↔ ∃ b, E b a ∧ E x b
  power_set : ∀ a, ∃ b, Power E a b
  infinity : ∃ a, InductiveSet E a
  regularity : ∀ a, (∃ x, E x a) → ∃ y, E y a ∧ ¬ ∃ z, E z a ∧ E z y
  separation : ∀ (p : MemFormula) (ρ : ℕ → M) a, ∃ b, ∀ x,
    E x b ↔ E x a ∧ p.realizes E (consAssignment x ρ)
  replacement : ∀ (p : MemFormula) (ρ : ℕ → M) a,
    (∀ x, E x a → ∃! y, p.realizes E (consAssignment x (consAssignment y ρ))) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ p.realizes E (consAssignment x (consAssignment y ρ))

/-- A function with the specified domain and some set-sized range. -/
def GraphOn (E : M → M → Prop) (f X : M) : Prop := ∃ Y, FunOn E f X Y

/-- Closure under arbitrary internal unions and binary intersections. -/
def IsTopology (E : M → M → Prop) (X T : M) : Prop :=
  (∀ U, E U T → Sub E U X) ∧ E X T ∧ (∃ z, Empty E z ∧ E z T) ∧
  (∀ U V, E U T → E V T → ∃ W, E W T ∧ ∀ x, E x W ↔ E x U ∧ E x V) ∧
  ∀ F, Sub E F T → ∃ W, E W T ∧ ∀ x, E x W ↔ ∃ U, E U F ∧ E x U

/-- A bijection from X to itself such that a set is open exactly when its preimage is open. -/
def IsSelfHomeomorphism (E : M → M → Prop) (X T h : M) : Prop :=
  FunOn E h X X ∧
  (∀ x y z, E x X → E y X → Eval E h x z → Eval E h y z → x = y) ∧
  (∀ y, E y X → ∃ x, E x X ∧ Eval E h x y) ∧
  ∀ V, Sub E V X → ∀ U,
    (∀ x, E x U ↔ E x X ∧ ∃ y, Eval E h x y ∧ E y V) → (E V T ↔ E U T)

def Rigid (E : M → M → Prop) (X T : M) : Prop :=
  ∀ h, IsSelfHomeomorphism E X T h → ∀ x, E x X → Eval E h x x

/-- A separated countable uniformity basis inducing precisely the given open sets. -/
def Metrizable (E : M → M → Prop) (w X T : M) : Prop :=
  ∃ u, GraphOn E u w ∧
    (∀ n R, E n w → Eval E u n R →
      RelOn E R X ∧ (∀ x, E x X → Eval E R x x) ∧
      (∀ x y, Eval E R x y → Eval E R y x)) ∧
    (∀ z R, Empty E z → Eval E u z R → Cartesian E X X R) ∧
    (∀ n m R S, E n w → Succ E n m → Eval E u n R → Eval E u m S →
      ∀ x y z t, Eval E S x y → Eval E S y z → Eval E S z t → Eval E R x t) ∧
    (∀ x y, E x X → E y X → (∀ n R, E n w → Eval E u n R → Eval E R x y) → x = y) ∧
    (∀ U, Sub E U X → (E U T ↔ ∀ x, E x U →
      ∃ n R, E n w ∧ Eval E u n R ∧ ∀ y, Eval E R x y → E y U))

/-- S contains the tagged pairs (i,x) and the open sets have open sections in every summand. -/
def IsSum (E : M → M → Prop) (w sets tops S T : M) : Prop :=
  (∀ p, E p S ↔ ∃ i X x, E i w ∧ Eval E sets i X ∧ E x X ∧ Pair E i x p) ∧
  IsTopology E S T ∧ ∀ U, Sub E U S →
    (E U T ↔ ∀ i X t, E i w → Eval E sets i X → Eval E tops i t →
      ∃ V, E V t ∧ ∀ x, E x V ↔ E x X ∧ ∃ p, Pair E i x p ∧ E p U)

/-- The requested model for the countable rigid-space question. -/
def HasRigidCountermodel : Prop :=
    ∃ (M : Type) (E : M → M → Prop) (w sets tops S T : M),
      ModelsZF E ∧ IsOmega E w ∧ GraphOn E sets w ∧ GraphOn E tops w ∧
      (∀ i X t, E i w → Eval E sets i X → Eval E tops i t →
        IsTopology E X t ∧ Metrizable E w X t ∧ Rigid E X t) ∧
      IsSum E w sets tops S T ∧ ¬ Metrizable E w S T

/-- Relative model existence, expressing the affirmative answer to the last
question. The statement does not name a forcing construction. -/
theorem main :
    (∃ (M : Type) (E : M → M → Prop), ModelsZF E) → HasRigidCountermodel := by
  sorry

end OMA.S_mo_107785
