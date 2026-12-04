import Mathlib

/-!
# On necessary connectives in a structure

Source: https://mathoverflow.net/questions/474695
Credit: @bufoproover

For a clone C on the two truth values, let FOL^C be first-order logic with
the Boolean connectives restricted to those in C. Even if this fragment is
weaker than full first-order logic in general, it may define all the same
relations on a particular structure M, with parameters allowed in both
logics. Call such a clone M-strong, and let [M] be the intersection of all
M-strong clones.

Must [M] always be M-strong? The negative answer asserted here is that some
structure has a first-order definable relation that is not definable using
only the connectives in [M], even with parameters.

The language is arbitrary and single-sorted, with equality and a nonempty
domain. Relations and Boolean operations have finite arities indexed by
natural numbers, with coordinates indexed by `Fin n` starting at zero.
A clone contains all coordinate projections and is closed under simultaneous
composition. Nullary Boolean operations are permitted but are not required;
truth and falsity are not supplied as extra logical constants in the fragment.
Both existential and universal quantification remain available.

Parameters may be any elements of M, and the two definitions need not use
the same parameters. Each formula uses only finitely many of them. Restricted
definability is expressed by the least family of relations containing the
interpretations of atomic formulas with parameters and closed under pointwise
application of the allowed Boolean operations and quantification over the last
coordinate. Thus a relation belongs to this family exactly when it is the
interpretation of a finite formula of the fragment.
-/

namespace OMA.S_mo_474695

abbrev BoolOps : Type := ∀ n : ℕ, Set ((Fin n → Bool) → Bool)

def IsClone (C : BoolOps) : Prop :=
  (∀ (n : ℕ) (i : Fin n), (fun x : Fin n → Bool => x i) ∈ C n) ∧
  (∀ (k n : ℕ) (f : (Fin k → Bool) → Bool), f ∈ C k →
    ∀ (g : Fin k → (Fin n → Bool) → Bool), (∀ i, g i ∈ C n) →
      (fun x : Fin n → Bool => f (fun i => g i x)) ∈ C n)

def CloneDefinable (L : FirstOrder.Language) {M : Type _} [L.Structure M]
    (C : BoolOps) {n : ℕ} (s : Set (Fin n → M)) : Prop :=
  ∀ (D : ∀ m : ℕ, Set (Fin m → M) → Prop),
    (∀ (m : ℕ) (t u : L.Term (M ⊕ Fin m)),
      D m {x | t.realize (Sum.elim id x) = u.realize (Sum.elim id x)}) →
    (∀ (m k : ℕ) (r : L.Relations k) (t : Fin k → L.Term (M ⊕ Fin m)),
      D m {x | FirstOrder.Language.Structure.RelMap r
        (fun i => (t i).realize (Sum.elim id x))}) →
    (∀ (m k : ℕ) (f : (Fin k → Bool) → Bool), f ∈ C k →
      ∀ (R : Fin k → Set (Fin m → M)), (∀ i, D m (R i)) →
        D m {x | ∃ b : Fin k → Bool, f b = true ∧
          ∀ i, (b i = true ↔ x ∈ R i)}) →
    (∀ (m : ℕ) (R : Set (Fin (m + 1) → M)), D (m + 1) R →
      D m {x | ∀ a : M, Fin.snoc (α := fun _ => M) x a ∈ R}) →
    (∀ (m : ℕ) (R : Set (Fin (m + 1) → M)), D (m + 1) R →
      D m {x | ∃ a : M, Fin.snoc (α := fun _ => M) x a ∈ R}) →
    D n s

def Strong (L : FirstOrder.Language) (M : Type _) [L.Structure M]
    (C : BoolOps) : Prop :=
  ∀ (n : ℕ) (s : Set (Fin n → M)),
    Set.Definable (Set.univ : Set M) L s → CloneDefinable L C s

def strongIntersection (L : FirstOrder.Language) (M : Type _) [L.Structure M] :
    BoolOps :=
  fun n => {f | ∀ C : BoolOps, IsClone C → Strong L M C → f ∈ C n}

theorem main :
    ¬ (∀ (L : FirstOrder.Language) (M : Type _) [Nonempty M] [L.Structure M],
      Strong L M (strongIntersection L M)) := by
  sorry

end OMA.S_mo_474695
