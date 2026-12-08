import Mathlib.Data.Fin.Tuple.Basic

-- Open Problem: mo-426275
-- Strong determinacy principles (inconsistency of AD_{omega_1} and AD_{P(R)} with Zermelo set
-- theory Z without Replacement and without Choice)
-- Source: https://mathoverflow.net/questions/426275

namespace OMA.S_mo_426275

universe u

/-- Formulas of first-order logic in the signature `{=, in}` with `n` free de Bruijn variables. -/
inductive SetFormula : ℕ → Type
  | eq : ∀ {n : ℕ}, Fin n → Fin n → SetFormula n
  | mem : ∀ {n : ℕ}, Fin n → Fin n → SetFormula n
  | falsum : ∀ {n : ℕ}, SetFormula n
  | imp : ∀ {n : ℕ}, SetFormula n → SetFormula n → SetFormula n
  | all : ∀ {n : ℕ}, SetFormula (n + 1) → SetFormula n

/-- Standard Tarski satisfaction of a first-order set-theoretic formula in `(V, E)`. -/
def SetFormula.Holds {V : Type u} (E : V → V → Prop) :
    ∀ {n : ℕ}, SetFormula n → (Fin n → V) → Prop
  | _, .eq i j, env => env i = env j
  | _, .mem i j, env => E (env i) (env j)
  | _, .falsum, _ => False
  | _, .imp φ ψ, env => SetFormula.Holds E φ env → SetFormula.Holds E ψ env
  | _, .all φ, env => ∀ x : V, SetFormula.Holds E φ (Fin.cons x env)

/-- The empty-set predicate in `(V, E)`. -/
def IsEmptySet {V : Type u} (E : V → V → Prop) (e : V) : Prop :=
  ∀ z : V, ¬ E z e

/-- The subset relation in `(V, E)`. -/
def IsSubset {V : Type u} (E : V → V → Prop) (a b : V) : Prop :=
  ∀ z : V, E z a → E z b

/-- Unordered pair `p = {a, b}` in `(V, E)`. -/
def IsUnorderedPair {V : Type u} (E : V → V → Prop) (a b p : V) : Prop :=
  ∀ z : V, E z p ↔ z = a ∨ z = b

/-- Kuratowski ordered pair `op = {{a}, {a, b}}` in `(V, E)`. -/
def IsOrderedPair {V : Type u} (E : V → V → Prop) (a b op : V) : Prop :=
  ∃ s p : V, IsUnorderedPair E a a s ∧ IsUnorderedPair E a b p ∧ IsUnorderedPair E s p op

/-- Union `u = Union x` in `(V, E)`. -/
def IsUnionSet {V : Type u} (E : V → V → Prop) (x u : V) : Prop :=
  ∀ z : V, E z u ↔ ∃ y : V, E y x ∧ E z y

/-- Power set `p = P(x)` in `(V, E)`. -/
def IsPowerSet {V : Type u} (E : V → V → Prop) (x p : V) : Prop :=
  ∀ z : V, E z p ↔ IsSubset E z x

/-- Successor `sx = x union {x}` in `(V, E)`. -/
def IsSuccSet {V : Type u} (E : V → V → Prop) (x sx : V) : Prop :=
  ∀ z : V, E z sx ↔ E z x ∨ z = x

/-- Inductive set containing the empty set and closed under `x |-> x union {x}`. -/
def IsInductiveSet {V : Type u} (E : V → V → Prop) (w : V) : Prop :=
  (∃ e : V, IsEmptySet E e ∧ E e w) ∧
    ∀ x : V, E x w → ∃ sx : V, IsSuccSet E x sx ∧ E sx w

/-- First-order model of Zermelo set theory `Z` (Extensionality, Empty Set, Pairing, Union,
Power Set, the first-order `{=, in}`-Separation schema with parameters, Infinity, and Foundation;
without the Axiom Schema of Replacement and without the Axiom of Choice). -/
structure IsZermeloModel {V : Type u} (E : V → V → Prop) : Prop where
  extensionality : ∀ x y : V, (∀ z : V, E z x ↔ E z y) → x = y
  empty : ∃ e : V, IsEmptySet E e
  pairing : ∀ a b : V, ∃ p : V, IsUnorderedPair E a b p
  union : ∀ x : V, ∃ u : V, IsUnionSet E x u
  powerset : ∀ x : V, ∃ p : V, IsPowerSet E x p
  separation : ∀ (n : ℕ) (φ : SetFormula (n + 1)) (params : Fin n → V) (a : V),
    ∃ s : V, ∀ z : V, E z s ↔ E z a ∧ SetFormula.Holds E φ (Fin.cons z params)
  infinity : ∃ w : V, IsInductiveSet E w
  foundation : ∀ x : V, (∃ y : V, E y x) → ∃ y : V, E y x ∧ ∀ z : V, ¬ (E z y ∧ E z x)

/-- The finite von Neumann ordinal `omega` (smallest inductive set) in `(V, E)`. -/
def IsOmega {V : Type u} (E : V → V → Prop) (w : V) : Prop :=
  ∀ z : V, E z w ↔ ∀ i : V, IsInductiveSet E i → E z i

/-- Even elements of `omega` in `(V, E)` (smallest subset containing `0` and closed under `+ 2`). -/
def IsEvenInOmega {V : Type u} (E : V → V → Prop) (w n : V) : Prop :=
  E n w ∧ ∀ a : V,
    (∀ e : V, IsEmptySet E e → E e a) →
    (∀ k sk ssk : V, E k a → IsSuccSet E k sk → IsSuccSet E sk ssk → E ssk a) →
    E n a

/-- Membership of the ordered pair `(x, y)` in a relation or function `r`. -/
def RelHolds {V : Type u} (E : V → V → Prop) (r x y : V) : Prop :=
  ∃ op : V, IsOrderedPair E x y op ∧ E op r

/-- Set-theoretic function `f : a -> b` represented by its Kuratowski graph in `(V, E)`. -/
def IsFunc {V : Type u} (E : V → V → Prop) (f a b : V) : Prop :=
  (∀ p : V, E p f → ∃ x y : V, E x a ∧ E y b ∧ IsOrderedPair E x y p) ∧
    ∀ x : V, E x a → (∃ y : V, RelHolds E f x y) ∧
      ∀ y₁ y₂ : V, RelHolds E f x y₁ → RelHolds E f x y₂ → y₁ = y₂

/-- Surjective function `f : a ->> b` in `(V, E)`. -/
def IsSurjFunc {V : Type u} (E : V → V → Prop) (f a b : V) : Prop :=
  IsFunc E f a b ∧ ∀ y : V, E y b → ∃ x : V, E x a ∧ RelHolds E f x y

/-- A set `a` is countable (finite or countably infinite) in `(V, E)` if it is empty or admits a
surjection from `omega`. -/
def IsCountableSet {V : Type u} (E : V → V → Prop) (a : V) : Prop :=
  IsEmptySet E a ∨ ∃ w f : V, IsOmega E w ∧ IsSurjFunc E f w a

/-- Strict well-ordering `r` on a set `w` in `(V, E)`. -/
def IsStrictWellOrder {V : Type u} (E : V → V → Prop) (w r : V) : Prop :=
  (∀ p : V, E p r → ∃ x y : V, E x w ∧ E y w ∧ IsOrderedPair E x y p) ∧
    (∀ x : V, E x w → ¬ RelHolds E r x x) ∧
    (∀ x y z : V, E x w → E y w → E z w →
      RelHolds E r x y → RelHolds E r y z → RelHolds E r x z) ∧
    (∀ x y : V, E x w → E y w → RelHolds E r x y ∨ x = y ∨ RelHolds E r y x) ∧
    (∀ s : V, IsSubset E s w → (∃ x : V, E x s) →
      ∃ m : V, E m s ∧ ∀ x : V, E x s → m = x ∨ RelHolds E r m x)

/-- Von Neumann ordinal (transitive set strictly well-ordered by `E`) in `(V, E)`. -/
def IsVonNeumannOrdinal {V : Type u} (E : V → V → Prop) (a : V) : Prop :=
  (∀ x y : V, E x a → E y x → E y a) ∧
    (∀ x : V, E x a → ¬ E x x) ∧
    (∀ x y z : V, E x a → E y a → E z a → E x y → E y z → E x z) ∧
    (∀ x y : V, E x a → E y a → E x y ∨ x = y ∨ E y x) ∧
    (∀ s : V, IsSubset E s a → (∃ x : V, E x s) →
      ∃ m : V, E m s ∧ ∀ x : V, E x s → m = x ∨ E m x)

/-- The first uncountable von Neumann ordinal `omega_1` in `(V, E)`. -/
def IsFirstUncountableOrdinal {V : Type u} (E : V → V → Prop) (w1 : V) : Prop :=
  IsVonNeumannOrdinal E w1 ∧ ¬ IsCountableSet E w1 ∧ ∀ a : V, E a w1 → IsCountableSet E a

/-- A well-ordered set `(w, r)` of order type `omega_1` in `(V, E)`: uncountable and strictly
well-ordered by `r`, with every proper initial segment `{x in w : r(x, a)}` countable. -/
def IsOmegaOneWellOrder {V : Type u} (E : V → V → Prop) (w r : V) : Prop :=
  IsStrictWellOrder E w r ∧ ¬ IsCountableSet E w ∧
    ∀ a seg : V, E a w → (∀ x : V, E x seg ↔ E x w ∧ RelHolds E r x a) → IsCountableSet E seg

/-- Evaluation `(x, y) |-> z` of a binary operation represented as a function on `a x a`. -/
def BinOpHolds {V : Type u} (E : V → V → Prop) (op x y z : V) : Prop :=
  ∃ xy : V, IsOrderedPair E x y xy ∧ RelHolds E op xy z

/-- Cartesian product `prod = a x b` in `(V, E)`. -/
def IsCartesianProd {V : Type u} (E : V → V → Prop) (a b prod : V) : Prop :=
  ∀ p : V, E p prod ↔ ∃ x y : V, E x a ∧ E y b ∧ IsOrderedPair E x y p

/-- A Dedekind-complete ordered field `(r, add, mul, lt)` (a copy of the real numbers `R`) in
`(V, E)`. -/
def IsCompleteOrderedField {V : Type u} (E : V → V → Prop) (r add mul lt : V) : Prop :=
  (∃ rr : V, IsCartesianProd E r r rr ∧ IsFunc E add rr r ∧ IsFunc E mul rr r ∧
    IsSubset E lt rr) ∧
  (∀ x y z : V, E x r → E y r → BinOpHolds E add x y z → BinOpHolds E add y x z) ∧
  (∀ x y z xy yz s : V, E x r → E y r → E z r →
    BinOpHolds E add x y xy → BinOpHolds E add y z yz →
    BinOpHolds E add xy z s → BinOpHolds E add x yz s) ∧
  (∀ x y z : V, E x r → E y r → BinOpHolds E mul x y z → BinOpHolds E mul y x z) ∧
  (∀ x y z xy yz p : V, E x r → E y r → E z r →
    BinOpHolds E mul x y xy → BinOpHolds E mul y z yz →
    BinOpHolds E mul xy z p → BinOpHolds E mul x yz p) ∧
  (∀ x y z yz xy xz s : V, E x r → E y r → E z r →
    BinOpHolds E add y z yz → BinOpHolds E mul x y xy → BinOpHolds E mul x z xz →
    BinOpHolds E add xy xz s → BinOpHolds E mul x yz s) ∧
  (∀ x : V, E x r → ¬ RelHolds E lt x x) ∧
  (∀ x y z : V, E x r → E y r → E z r →
    RelHolds E lt x y → RelHolds E lt y z → RelHolds E lt x z) ∧
  (∀ x y : V, E x r → E y r → RelHolds E lt x y ∨ x = y ∨ RelHolds E lt y x) ∧
  (∀ x y z zx zy : V, E x r → E y r → E z r → RelHolds E lt x y →
    BinOpHolds E add z x zx → BinOpHolds E add z y zy → RelHolds E lt zx zy) ∧
  (∃ zero one : V, E zero r ∧ E one r ∧ zero ≠ one ∧
    (∀ x : V, E x r → BinOpHolds E add x zero x) ∧
    (∀ x : V, E x r → ∃ nx : V, E nx r ∧ BinOpHolds E add x nx zero) ∧
    (∀ x : V, E x r → BinOpHolds E mul x one x) ∧
    (∀ x : V, E x r → x ≠ zero → ∃ ix : V, E ix r ∧ BinOpHolds E mul x ix one) ∧
    (∀ x y xy : V, E x r → E y r → RelHolds E lt zero x → RelHolds E lt zero y →
      BinOpHolds E mul x y xy → RelHolds E lt zero xy)) ∧
  (∀ s : V, IsSubset E s r → (∃ x : V, E x s) →
    (∃ b : V, E b r ∧ ∀ x : V, E x s → x = b ∨ RelHolds E lt x b) →
    ∃ u : V, E u r ∧ (∀ x : V, E x s → x = u ∨ RelHolds E lt x u) ∧
      ∀ b : V, E b r → (∀ x : V, E x s → x = b ∨ RelHolds E lt x b) →
        u = b ∨ RelHolds E lt u b)

/-- The power set `P(R)` of the real numbers in `(V, E)`. -/
def IsPowerSetOfReals {V : Type u} (E : V → V → Prop) (pr : V) : Prop :=
  ∃ r add mul lt : V, IsCompleteOrderedField E r add mul lt ∧ IsPowerSet E r pr

/-- The set `x^omega` of infinite plays with moves in `x`, and restriction `s = f |_ n`. -/
def IsPlaySet {V : Type u} (E : V → V → Prop) (x plays : V) : Prop :=
  ∃ w : V, IsOmega E w ∧ ∀ f : V, E f plays ↔ IsFunc E f w x

/-- Restriction `s = f |_ n` of a function `f` to `n`. -/
def IsRestriction {V : Type u} (E : V → V → Prop) (f n s : V) : Prop :=
  ∀ p : V, E p s ↔ E p f ∧ ∃ k y : V, E k n ∧ IsOrderedPair E k y p

/-- Strategy for Player I (moving on even rounds `n in omega`) in `omega`-length games on `x`. -/
def IsPlayerIStrategy {V : Type u} (E : V → V → Prop) (w x σ : V) : Prop :=
  ∃ dom : V, (∀ s : V, E s dom ↔ ∃ n : V, IsEvenInOmega E w n ∧ IsFunc E s n x) ∧
    IsFunc E σ dom x

/-- Strategy for Player II (moving on odd rounds `n in omega`) in `omega`-length games on `x`. -/
def IsPlayerIIStrategy {V : Type u} (E : V → V → Prop) (w x τ : V) : Prop :=
  ∃ dom : V, (∀ s : V, E s dom ↔ ∃ n : V, E n w ∧ ¬ IsEvenInOmega E w n ∧ IsFunc E s n x) ∧
    IsFunc E τ dom x

/-- Winning strategy for Player I in the `omega`-length Gale-Stewart game on `x` with payoff `a`. -/
def IsWinningForI {V : Type u} (E : V → V → Prop) (w x a σ : V) : Prop :=
  IsPlayerIStrategy E w x σ ∧ ∀ f : V, IsFunc E f w x →
    (∀ n s y : V, IsEvenInOmega E w n → IsRestriction E f n s →
      RelHolds E σ s y → RelHolds E f n y) →
    E f a

/-- Winning strategy for Player II in the `omega`-length Gale-Stewart game on `x` with payoff `a`.
-/
def IsWinningForII {V : Type u} (E : V → V → Prop) (w x a τ : V) : Prop :=
  IsPlayerIIStrategy E w x τ ∧ ∀ f : V, IsFunc E f w x →
    (∀ n s y : V, E n w → ¬ IsEvenInOmega E w n → IsRestriction E f n s →
      RelHolds E τ s y → RelHolds E f n y) →
    ¬ E f a

/-- Determinacy principle `AD_x` in `(V, E)`: every `omega`-length two-player game of perfect
information with moves in `x` and payoff set `a subseteq x^omega` is determined. -/
def HoldsAD {V : Type u} (E : V → V → Prop) (x : V) : Prop :=
  ∀ plays a : V, IsPlaySet E x plays → IsSubset E a plays →
    ∃ w : V, IsOmega E w ∧
      ((∃ σ : V, IsWinningForI E w x a σ) ∨ (∃ τ : V, IsWinningForII E w x a τ))

/-- Both `AD_{omega_1}` (for the first uncountable von Neumann ordinal `omega_1` whenever it
exists, and unconditionally for the `omega_1`-well-ordering whose existence is provable in `Z`)
and `AD_{P(R)}` are inconsistent with first-order Zermelo set theory `Z` alone, without the Axiom
Schema of Replacement and without the Axiom of Choice. -/
theorem main :
    (∀ (V : Type u) (E : V → V → Prop), IsZermeloModel E →
      ∀ w1 : V, IsFirstUncountableOrdinal E w1 → ¬ HoldsAD E w1) ∧
    (∀ (V : Type u) (E : V → V → Prop), IsZermeloModel E →
      (∃ w r : V, IsOmegaOneWellOrder E w r) ∧
      ∀ w r : V, IsOmegaOneWellOrder E w r → ¬ HoldsAD E w) ∧
    (∀ (V : Type u) (E : V → V → Prop), IsZermeloModel E →
      (∃ pr : V, IsPowerSetOfReals E pr) ∧
      ∀ pr : V, IsPowerSetOfReals E pr → ¬ HoldsAD E pr) := by
  sorry

end OMA.S_mo_426275
