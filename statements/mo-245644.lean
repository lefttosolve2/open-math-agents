import Mathlib

/-!
# MathOverflow 245644: Finite Axiomatization of NBG and Foundation

Source: https://mathoverflow.net/questions/245644
Credit: @YevhenDiachenko0

The question asks whether the axiom of Regularity is needed to derive every instance of the class
comprehension schema of NBG from Mendelson's finite set of class existence axioms B1-B7
(Mendelson, Introduction to Mathematical Logic, 4th ed., p. 230). We state that it is not needed:
in every structure satisfying class Extensionality, set Pairing and B1-B7 (and no Regularity, nor
any other axiom), every instance of class comprehension holds. By the completeness theorem this is
the same as derivability; models are one-sorted as in Mendelson: everything is a class, a set is a
class that is a member of some class, lower-case variables range over sets. Ordered pairs are
Kuratowski pairs (x, y) = {{x}, {x, y}}, and (u, v, w) = ((u, v), w) as in Mendelson. A formula of
the comprehension schema may use set variables (de Bruijn indices, quantified over sets only),
class parameters, atomic formulas built with membership and equality, and the connectives
not, and, or, implies, exists, forall; all free set variables other than x are set parameters.
-/

namespace OMA.S_mo_245644

/-- Terms: a set variable (de Bruijn index) or a class parameter. -/
inductive Tm : Type
  | var : ℕ → Tm
  | cls : ℕ → Tm

/-- Formulas whose quantifiers range over sets only. -/
inductive Fml : Type
  | mem : Tm → Tm → Fml
  | eq : Tm → Tm → Fml
  | neg : Fml → Fml
  | and : Fml → Fml → Fml
  | or : Fml → Fml → Fml
  | imp : Fml → Fml → Fml
  | ex : Fml → Fml
  | all : Fml → Fml

/-- In the one-sorted presentation, a set is a class that belongs to some class. -/
def IsSet {U : Type} (mem : U → U → Prop) (x : U) : Prop := ∃ Y, mem x Y

/-- Extend a variable assignment by a new innermost variable. -/
def scons {U : Type} (y : U) (ρ : ℕ → U) : ℕ → U
  | 0 => y
  | n + 1 => ρ n

/-- Value of a term under set assignment `ρ` and class parameters `c`. -/
def Tm.val {U : Type} (ρ c : ℕ → U) : Tm → U
  | .var i => ρ i
  | .cls k => c k

/-- Truth of a formula; quantifiers range over sets. -/
def Fml.eval {U : Type} (mem : U → U → Prop) (c : ℕ → U) : (ℕ → U) → Fml → Prop
  | ρ, .mem s t => mem (s.val ρ c) (t.val ρ c)
  | ρ, .eq s t => s.val ρ c = t.val ρ c
  | ρ, .neg φ => ¬ Fml.eval mem c ρ φ
  | ρ, .and φ ψ => Fml.eval mem c ρ φ ∧ Fml.eval mem c ρ ψ
  | ρ, .or φ ψ => Fml.eval mem c ρ φ ∨ Fml.eval mem c ρ ψ
  | ρ, .imp φ ψ => Fml.eval mem c ρ φ → Fml.eval mem c ρ ψ
  | ρ, .ex φ => ∃ y, IsSet mem y ∧ Fml.eval mem c (scons y ρ) φ
  | ρ, .all φ => ∀ y, IsSet mem y → Fml.eval mem c (scons y ρ) φ

/-- `z = {x, y}`. -/
def IsUPair {U : Type} (mem : U → U → Prop) (z x y : U) : Prop :=
  ∀ w, mem w z ↔ (w = x ∨ w = y)

/-- `p = (x, y) = {{x}, {x, y}}`. -/
def IsOPair {U : Type} (mem : U → U → Prop) (p x y : U) : Prop :=
  ∃ a b, IsUPair mem a x x ∧ IsUPair mem b x y ∧ IsUPair mem p a b

/-- `(x, y) ∈ X`. -/
def PairIn {U : Type} (mem : U → U → Prop) (x y X : U) : Prop :=
  ∃ p, IsOPair mem p x y ∧ mem p X

/-- `(x, y, z) ∈ X`, where `(x, y, z) = ((x, y), z)`. -/
def TripIn {U : Type} (mem : U → U → Prop) (x y z X : U) : Prop :=
  ∃ p, IsOPair mem p x y ∧ PairIn mem p z X

/-- Class Extensionality, set Pairing and Mendelson's class existence axioms B1-B7. -/
structure MendelsonFinite {U : Type} (mem : U → U → Prop) : Prop where
  ext : ∀ X Y, (∀ z, mem z X ↔ mem z Y) → X = Y
  pairing : ∀ x y, IsSet mem x → IsSet mem y → ∃ z, IsSet mem z ∧ IsUPair mem z x y
  B1 : ∃ X, ∀ u v, IsSet mem u → IsSet mem v → (PairIn mem u v X ↔ mem u v)
  B2 : ∀ X Y, ∃ Z, ∀ u, IsSet mem u → (mem u Z ↔ mem u X ∧ mem u Y)
  B3 : ∀ X, ∃ Z, ∀ u, IsSet mem u → (mem u Z ↔ ¬ mem u X)
  B4 : ∀ X, ∃ Z, ∀ u, IsSet mem u → (mem u Z ↔ ∃ v, IsSet mem v ∧ PairIn mem u v X)
  B5 : ∀ X, ∃ Z, ∀ u v, IsSet mem u → IsSet mem v → (PairIn mem u v Z ↔ mem u X)
  B6 : ∀ X, ∃ Z, ∀ u v w, IsSet mem u → IsSet mem v → IsSet mem w →
    (TripIn mem u v w Z ↔ TripIn mem v w u X)
  B7 : ∀ X, ∃ Z, ∀ u v w, IsSet mem u → IsSet mem v → IsSet mem w →
    (TripIn mem u v w Z ↔ TripIn mem u w v X)

/-- Regularity is not needed: every instance of class comprehension holds in every model of
Extensionality, Pairing and B1-B7. -/
theorem main : ∀ (U : Type) (mem : U → U → Prop), MendelsonFinite mem →
    ∀ (φ : Fml) (c ρ : ℕ → U), (∀ i, IsSet mem (ρ i)) →
      ∃ A, ∀ x, IsSet mem x → (mem x A ↔ φ.eval mem c (scons x ρ)) := by
  sorry

end OMA.S_mo_245644
