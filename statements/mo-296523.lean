import Mathlib.Data.Nat.Basic

/-!
# Excluded middle does not collapse the single-succedent lax modality

Source: https://mathoverflow.net/questions/296523
Credit: @kent234535

This is question (2), with primitive implication, negation defined as
implication to falsity, and excluded middle expressed with additive
disjunction. The calculus includes exchange, additive disjunction rules
and falsity left. Contexts have neither weakening nor contraction.
-/

namespace OMA.S_mo_296523

inductive Formula
  | atom : ℕ → Formula
  | bot : Formula
  | impl : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | lax : Formula → Formula

def Formula.neg (a : Formula) : Formula := .impl a .bot

inductive Derives : List Formula → Formula → Prop
  | identity {a : Formula} : Derives [a] a
  | cut {Γ Δ : List Formula} {b c : Formula} : Derives Γ b → Derives (b :: Δ) c → Derives (Γ ++ Δ) c
  | exchange {Γ Δ : List Formula} {a b c : Formula} : Derives (Γ ++ a :: b :: Δ) c → Derives (Γ ++ b :: a :: Δ) c
  | impLeft {Γ Δ : List Formula} {a b c : Formula} : Derives Γ a → Derives (b :: Δ) c →
      Derives (.impl a b :: (Γ ++ Δ)) c
  | impRight {Γ : List Formula} {a b : Formula} : Derives (a :: Γ) b → Derives Γ (.impl a b)
  | laxRight {Γ : List Formula} {a : Formula} : Derives Γ a → Derives Γ (.lax a)
  | laxLeft {Γ : List Formula} {a b : Formula} : Derives (a :: Γ) (.lax b) → Derives (.lax a :: Γ) (.lax b)
  | botLeft {Γ : List Formula} {a : Formula} : Derives (.bot :: Γ) a
  | disjLeft {Γ : List Formula} {a b c : Formula} : Derives (a :: Γ) c → Derives (b :: Γ) c →
      Derives (.disj a b :: Γ) c
  | disjRight₁ {Γ : List Formula} {a b : Formula} : Derives Γ a → Derives Γ (.disj a b)
  | disjRight₂ {Γ : List Formula} {a b : Formula} : Derives Γ b → Derives Γ (.disj a b)
  | excludedMiddle {a : Formula} : Derives [] (.disj a a.neg)
  | consistentLax : Derives [] (Formula.lax .bot).neg

theorem main :
    (∀ a, Derives [a] (.lax a)) ∧
    ¬ Derives [.lax (.atom 0)] (.atom 0) := by
  sorry

end OMA.S_mo_296523
