import Mathlib

/-!
# The Schreyer order on module monomials

Source: https://arxiv.org/abs/2611.32272, Lemma 2.19, by Hoang Anh Tu and Huynh Viet Khanh.

A module monomial is given by its exponent vector and basis index.
Adding the leading exponent of the corresponding generator gives the
weight. Compare weights in the ground monomial order, breaking ties
by decreasing basis index. This defines a strict total well-order
preserved by multiplication by scalar monomials.
-/

namespace OMA.S_arxiv_2611_32272

abbrev Exponent (n : ℕ) := Fin n → ℕ
abbrev ModuleMonomial (n m : ℕ) := Exponent n × Fin m

def weight {n m : ℕ} (leading : Fin m → Exponent n) (u : ModuleMonomial n m) :
    Exponent n := u.1 + leading u.2

def schreyer {n m : ℕ} (r : Exponent n → Exponent n → Prop)
    (leading : Fin m → Exponent n) (u v : ModuleMonomial n m) : Prop :=
  r (weight leading u) (weight leading v) ∨
    weight leading u = weight leading v ∧ v.2 < u.2

def multiply {n m : ℕ} (c : Exponent n) (u : ModuleMonomial n m) :
    ModuleMonomial n m := (c + u.1, u.2)

theorem main :
    ∀ (n m : ℕ) (r : Exponent n → Exponent n → Prop),
      (∀ a, ¬ r a a) →
      (∀ a b c, r a b → r b c → r a c) →
      (∀ a b, r a b ∨ a = b ∨ r b a) →
      WellFounded r →
      (∀ c a b, r a b → r (c + a) (c + b)) →
      ∀ leading : Fin m → Exponent n,
        (∀ u, ¬ schreyer r leading u u) ∧
        (∀ u v w, schreyer r leading u v → schreyer r leading v w →
          schreyer r leading u w) ∧
        (∀ u v, schreyer r leading u v ∨ u = v ∨ schreyer r leading v u) ∧
        WellFounded (schreyer r leading) ∧
        (∀ c u v, schreyer r leading u v →
          schreyer r leading (multiply c u) (multiply c v)) := by
  sorry

end OMA.S_arxiv_2611_32272