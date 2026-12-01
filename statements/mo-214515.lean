import Mathlib

/-!
# Quasigroups extracted from the rational numbers and division

Source: https://mathoverflow.net/questions/214515
Credit: @marcusbuffett
-/

namespace OMA.S_mo_214515

open scoped BigOperators

universe u

/-- A term in the language with division as its sole operation. -/
inductive Term (α : Type*) where
  | var : α → Term α
  | div : Term α → Term α → Term α

def Term.eval {α Q : Type*} (op : Q → Q → Q) (v : α → Q) : Term α → Q
  | .var a => v a
  | .div a b => op (a.eval op v) (b.eval op v)

noncomputable def Term.exponents {α : Type*} : Term α → α →₀ ℤ
  | .var a => Finsupp.single a 1
  | .div a b => a.exponents - b.exponents

def IsQuasigroup {Q : Type*} (op : Q → Q → Q) : Prop :=
  (∀ y, Function.Bijective (fun x => op x y)) ∧
  (∀ x, Function.Bijective (op x))

def Ward {Q : Type*} (op : Q → Q → Q) : Prop :=
  ∀ x y z, op (op x y) (op z y) = op x z

def Exchange {Q : Type*} (op : Q → Q → Q) : Prop :=
  ∀ x y z, op (op x y) z = op (op x z) y

/-- Ward and exchange form an independent basis, relative to the quasigroup
laws. Equality of the signed exponent vectors decides which identities follow. -/
theorem main :
    (∀ (α : Type u) (a b : Term α),
      ((∀ v : α → ℚ, (∀ j, 0 < v j) → a.eval (· / ·) v = b.eval (· / ·) v) ↔
        a.exponents = b.exponents) ∧
      (a.exponents = b.exponents ↔ ∀ (Q : Type u) [Nonempty Q]
        (op : Q → Q → Q), IsQuasigroup op → Ward op → Exchange op →
        ∀ v : α → Q, a.eval op v = b.eval op v)) ∧
    (∃ (Q : Type) (_ : Nonempty Q) (op : Q → Q → Q),
      IsQuasigroup op ∧ Exchange op ∧ ¬ Ward op) ∧
    (∃ (Q : Type) (_ : Nonempty Q) (op : Q → Q → Q),
      IsQuasigroup op ∧ Ward op ∧ ¬ Exchange op) := by
  sorry

end OMA.S_mo_214515
