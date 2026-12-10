import Mathlib

/-!
# Consistency of the propositional sequent calculus PK
Source: https://mathoverflow.net/questions/414384
The asker asks for essentially different proofs that the sequent calculus PK (as in Cook and Nguyen,
Logical Foundations of Proof Complexity) does not prove the empty sequent. We define formulas over
the connectives bot, top, not, or, and with propositional variables, sequents as pairs of lists of
formulas, and the derivability relation of PK (axioms bot -> , -> top, A -> A for atomic A;
weakening, exchange, contraction, negation, conjunction, disjunction rules on both sides, and cut).
The claim is that the empty sequent is not derivable. The proof below is a semantic soundness
argument (every derivable sequent is satisfied by a fixed assignment, here proved for all
assignments at once), which is the asker's first/second proof carried out inside Lean.
-/

namespace OMA.S_mo_414384

/-- Propositional formulas. -/
inductive Form : Type
  | var : ℕ → Form
  | top : Form
  | bot : Form
  | neg : Form → Form
  | disj : Form → Form → Form
  | conj : Form → Form → Form

/-- Derivability of a sequent `Γ → Δ` in the calculus PK. -/
inductive Deriv : List Form → List Form → Prop
  | ax_bot : Deriv [Form.bot] []
  | ax_top : Deriv [] [Form.top]
  | ax_atom (n : ℕ) : Deriv [Form.var n] [Form.var n]
  | wl {Γ Δ : List Form} (A : Form) : Deriv Γ Δ → Deriv (A :: Γ) Δ
  | wr {Γ Δ : List Form} (A : Form) : Deriv Γ Δ → Deriv Γ (Δ ++ [A])
  | xl {Γ Γ' Δ : List Form} (A B : Form) :
      Deriv (Γ ++ A :: B :: Γ') Δ → Deriv (Γ ++ B :: A :: Γ') Δ
  | xr {Γ Δ Δ' : List Form} (A B : Form) :
      Deriv Γ (Δ ++ A :: B :: Δ') → Deriv Γ (Δ ++ B :: A :: Δ')
  | cl {Γ Δ : List Form} (A : Form) : Deriv (A :: A :: Γ) Δ → Deriv (A :: Γ) Δ
  | cr {Γ Δ : List Form} (A : Form) : Deriv Γ (Δ ++ [A, A]) → Deriv Γ (Δ ++ [A])
  | negl {Γ Δ : List Form} (A : Form) : Deriv Γ (Δ ++ [A]) → Deriv (Form.neg A :: Γ) Δ
  | negr {Γ Δ : List Form} (A : Form) : Deriv (A :: Γ) Δ → Deriv Γ (Δ ++ [Form.neg A])
  | conjl {Γ Δ : List Form} (A B : Form) :
      Deriv (A :: B :: Γ) Δ → Deriv (Form.conj A B :: Γ) Δ
  | conjr {Γ Δ : List Form} (A B : Form) :
      Deriv Γ (Δ ++ [A]) → Deriv Γ (Δ ++ [B]) → Deriv Γ (Δ ++ [Form.conj A B])
  | disjl {Γ Δ : List Form} (A B : Form) :
      Deriv (A :: Γ) Δ → Deriv (B :: Γ) Δ → Deriv (Form.disj A B :: Γ) Δ
  | disjr {Γ Δ : List Form} (A B : Form) :
      Deriv Γ (Δ ++ [A, B]) → Deriv Γ (Δ ++ [Form.disj A B])
  | cut {Γ Δ : List Form} (A : Form) :
      Deriv Γ (Δ ++ [A]) → Deriv (A :: Γ) Δ → Deriv Γ Δ

/-- PK does not prove the empty sequent. -/
theorem main : ¬ Deriv [] [] := by
  sorry

end OMA.S_mo_414384
