import Mathlib

/-!
# Admissibility of Harrop's rule in IPC

Source: https://mathoverflow.net/questions/256795
-- Credit: @max-otc

Claim: Harrop's rule is admissible in intuitionistic propositional calculus (IPC). That is,
for all propositional formulas `A`, `B`, `C`, if IPC proves `¬A → B ∨ C`, then IPC proves
`(¬A → B) ∨ (¬A → C)`. The corresponding implication formula
`(¬A → B ∨ C) → ((¬A → B) ∨ (¬A → C))` is not a theorem of IPC, but the rule is admissible.

Conventions: formulas are built from propositional variables (indexed by `ℕ`), `⊥`, `∧`, `∨`
and `→`; `¬A` is `A → ⊥`. IPC is given by natural deduction, with `Deriv Γ φ` meaning
`Γ ⊢ φ`. The statement quantifies over all formulas `A B C`, and derivability is from the
empty context.
-/

namespace OMA.S_mo_256795

/-- Propositional formulas over variables indexed by `ℕ`. -/
inductive Form : Type
  | var : ℕ → Form
  | bot : Form
  | and : Form → Form → Form
  | or : Form → Form → Form
  | imp : Form → Form → Form

/-- Negation: `¬A := A → ⊥`. -/
def Form.neg (A : Form) : Form := Form.imp A Form.bot

/-- Natural deduction for intuitionistic propositional logic: `Deriv Γ φ` means `Γ ⊢ φ`. -/
inductive Deriv : List Form → Form → Prop
  | ax {Γ : List Form} {φ : Form} : φ ∈ Γ → Deriv Γ φ
  | botE {Γ : List Form} {φ : Form} : Deriv Γ Form.bot → Deriv Γ φ
  | andI {Γ : List Form} {φ ψ : Form} :
      Deriv Γ φ → Deriv Γ ψ → Deriv Γ (Form.and φ ψ)
  | andE1 {Γ : List Form} {φ ψ : Form} : Deriv Γ (Form.and φ ψ) → Deriv Γ φ
  | andE2 {Γ : List Form} {φ ψ : Form} : Deriv Γ (Form.and φ ψ) → Deriv Γ ψ
  | orI1 {Γ : List Form} {φ ψ : Form} : Deriv Γ φ → Deriv Γ (Form.or φ ψ)
  | orI2 {Γ : List Form} {φ ψ : Form} : Deriv Γ ψ → Deriv Γ (Form.or φ ψ)
  | orE {Γ : List Form} {φ ψ χ : Form} :
      Deriv Γ (Form.or φ ψ) → Deriv (φ :: Γ) χ → Deriv (ψ :: Γ) χ → Deriv Γ χ
  | impI {Γ : List Form} {φ ψ : Form} : Deriv (φ :: Γ) ψ → Deriv Γ (Form.imp φ ψ)
  | impE {Γ : List Form} {φ ψ : Form} :
      Deriv Γ (Form.imp φ ψ) → Deriv Γ φ → Deriv Γ ψ

/-- Harrop's rule is admissible in IPC. -/
theorem main : ∀ A B C : Form,
    Deriv [] (Form.imp (Form.neg A) (Form.or B C)) →
    Deriv [] (Form.or (Form.imp (Form.neg A) B) (Form.imp (Form.neg A) C)) := by
  sorry

end OMA.S_mo_256795
