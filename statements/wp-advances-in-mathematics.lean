import Mathlib

/-!
# Structure of Keisler's order

Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Model_theory_and_formal_languages
Credit: @itsreiji

Keisler's order compares complete first-order theories by saturation of ultrapowers:
`T₁ ⊴ T₂` when every regular ultrafilter `D` that saturates ultrapowers of models of `T₂`
(every `M^I/D` is `|I|⁺`-saturated) also saturates ultrapowers of models of `T₁`
(Keisler 1967, "Ultraproducts which are not saturated", J. Symb. Log. 32;
Malliaris–Shelah, "A dividing line within simple unstable theories", arXiv:1208.2140).
The open problem is to determine the structure of this order on countable complete
first-order theories.

## What is stated, and what is not

"Determine the structure" is a classification programme, not a single proposition, and the
source gives no conjectured answer (the early guesses that the order is finite or linear are
known to fail). Following the merged statements for other "determine `X`" problems
(`statements/wp-proof-theoretic-ordinal.lean`, `statements/aist-difference-bases-constant.lean`),
`main` records the structure established in the literature, over the notions of the source:
* there is a maximum class: one fixed countable complete theory is above every countable
  complete theory (Keisler 1967; Malliaris–Shelah, arXiv:1208.2140, show good ultrafilters
  capture it);
* there are incomparable classes (Ulrich, arXiv:1804.03254, in ZFC);
* there is an infinite strictly descending chain of classes (Malliaris–Shelah,
  arXiv:1503.08341, in ZFC; so the order is not a well-order).
A proof of `main` certifies this known structure; a disproof would mean one of those published
theorems is wrong. The exact determination of the order is not expressible without a
conjectured answer.

## Conventions

* Languages are `Language.{w}` in one fixed universe `w`; "countable" means `L.card ≤ ℵ₀`
  (countably many function and relation symbols) and `T.Countable`. "Complete" is Mathlib's
  `Theory.IsComplete` (satisfiable and deciding every sentence), as in
  `statements/wp-categorical.lean`.
* `M^I/D` is `(D : Filter I).Product (fun _ : I => M)`, the filter product, with the
  `L`-structure of Mathlib's `FirstOrder.Language.Ultraproduct.structure`; `|I|⁺` is
  `Order.succ (Cardinal.mk I)`, the cardinal successor.
* `IsRegularUltrafilter D`: `D` has a regularizing family, a family `X : I → Set I` of `D`-sets
  such that each point of `I` lies in only finitely many of them (Chang–Keisler, *Model
  Theory*; Malliaris–Shelah, arXiv:1204.1481, Definition 1.6).
* `IsKappaSaturated L P κ`: every set of fewer than `κ` formulas in one free variable, with
  parameters from a set `A ⊆ P` of fewer than `κ` elements, that is finitely satisfiable is
  realized. Formulas over `A` are `L[[A]]`-formulas, the language expanded by constants for
  `A` (as in `statements/mo-486766.lean`). For `κ > ℵ₀` this is the usual `κ`-saturation.
* `KeislerLe L₁ L₂ T₁ T₂` is the source's `T₁ ⊴ T₂`; the languages of the two theories may
  differ, as in the source (Keisler's order compares any two theories regardless of language).
-/

namespace OMA.S_wp_advances_in_mathematics

open FirstOrder FirstOrder.Language

universe w

/-- `D` is a regular ultrafilter on `I`: a family `X : I → Set I` of `D`-sets such that each
point of `I` belongs to only finitely many of them (a regularizing family). -/
def IsRegularUltrafilter {I : Type w} (D : Ultrafilter I) : Prop :=
  ∃ X : I → Set I, (∀ i : I, X i ∈ (D : Filter I)) ∧ ∀ t : I, {i : I | t ∈ X i}.Finite

/-- `P` is `κ`-saturated: every set of fewer than `κ` formulas in one free variable, with
parameters from a set `A ⊆ P` of fewer than `κ` elements, that is finitely satisfiable is
realized in `P`. -/
def IsKappaSaturated (L : Language.{w}) (P : Type w) [L.Structure P]
    (κ : Cardinal.{w}) : Prop :=
  ∀ (A : Set P), Cardinal.mk A < κ →
    ∀ (Φ : Set (L[[A]].Formula (Fin 1))),
      (∀ Δ : Finset (L[[A]].Formula (Fin 1)), (Δ : Set _) ⊆ Φ →
        ∃ x : P, ∀ φ ∈ Δ, φ.Realize (fun _ : Fin 1 => x)) →
      ∃ x : P, ∀ φ ∈ Φ, φ.Realize (fun _ : Fin 1 => x)

/-- The ultrafilter `D` on `I` saturates ultrapowers of models of `T`: every ultrapower
`M^I/D` of a nonempty model `M` of `T` is `|I|⁺`-saturated. -/
def SaturatesUltrapowers (L : Language.{w}) (T : L.Theory) (I : Type w)
    (D : Ultrafilter I) : Prop :=
  ∀ (M : Type w) [L.Structure M] [Nonempty M] (_ : M ⊨ T),
    IsKappaSaturated L ((D : Filter I).Product (fun _ : I => M))
      (Order.succ (Cardinal.mk I))

/-- Keisler's order: `T₁ ⊴ T₂` when every regular ultrafilter on an infinite index set that
saturates ultrapowers of models of `T₂` also saturates ultrapowers of models of `T₁`. The
languages of `T₁` and `T₂` may differ. -/
def KeislerLe (L₁ L₂ : Language.{w}) (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∀ (I : Type w) (D : Ultrafilter I), Cardinal.aleph0 ≤ Cardinal.mk I →
    IsRegularUltrafilter D →
      SaturatesUltrapowers L₂ T₂ I D → SaturatesUltrapowers L₁ T₁ I D

/-- `T` is a countable complete first-order theory: a countable language, countably many
sentences, and complete in Mathlib's sense. -/
def IsCountableCompleteTheory (L : Language.{w}) (T : L.Theory) : Prop :=
  L.card ≤ Cardinal.aleph0 ∧ T.Countable ∧ T.IsComplete

/-- The structure of Keisler's order on countable complete first-order theories, as far as
it is determined in ZFC: the order has a maximum class, incomparable classes, and an
infinite strictly descending chain of classes. -/
theorem main :
    (∃ (Lmax : Language.{w}) (Tmax : Lmax.Theory),
        IsCountableCompleteTheory Lmax Tmax ∧
          ∀ (L : Language.{w}) (T : L.Theory), IsCountableCompleteTheory L T →
            KeislerLe L Lmax T Tmax) ∧
      (∃ (L₁ : Language.{w}) (T₁ : L₁.Theory) (L₂ : Language.{w}) (T₂ : L₂.Theory),
        IsCountableCompleteTheory L₁ T₁ ∧ IsCountableCompleteTheory L₂ T₂ ∧
          ¬ KeislerLe L₁ L₂ T₁ T₂ ∧ ¬ KeislerLe L₂ L₁ T₂ T₁) ∧
        ∃ (L : ℕ → Language.{w}) (T : (n : ℕ) → (L n).Theory),
          (∀ n : ℕ, IsCountableCompleteTheory (L n) (T n)) ∧
            ∀ n : ℕ,
              KeislerLe (L (n + 1)) (L n) (T (n + 1)) (T n) ∧
                ¬ KeislerLe (L n) (L (n + 1)) (T n) (T (n + 1)) := by
  sorry

end OMA.S_wp_advances_in_mathematics
