import Mathlib

namespace OMA.S_mo_185143

/-- Bounded formulas in the language of membership. Index zero is the
new variable when evaluating the body of a bounded quantifier. -/
inductive BoundedFormula : ℕ → Type
  | falsum : {n : ℕ} → BoundedFormula n
  | equal : {n : ℕ} → Fin n → Fin n → BoundedFormula n
  | member : {n : ℕ} → Fin n → Fin n → BoundedFormula n
  | implies : {n : ℕ} → BoundedFormula n → BoundedFormula n → BoundedFormula n
  | boundedForall : {n : ℕ} → Fin n → BoundedFormula (n + 1) → BoundedFormula n

def BoundedFormula.holds {M : Type} (rel : M → M → Prop) :
    {n : ℕ} → BoundedFormula n → (Fin n → M) → Prop
  | _, .falsum, _ => False
  | _, .equal i j, env => env i = env j
  | _, .member i j, env => rel (env i) (env j)
  | _, .implies f g, env => f.holds rel env → g.holds rel env
  | _, .boundedForall i f, env => ∀ x, rel x (env i) → f.holds rel (Fin.cons x env)

def ModelsFlatRestrictedReplacement {M : Type} (rel : M → M → Prop) : Prop :=
  (∀ a b, (∀ x, rel x a ↔ rel x b) → a = b) ∧
  (∃ a, ∀ x, ¬ rel x a) ∧
  (∀ a b, ∃ c, ∀ x, rel x c ↔ x = a ∨ x = b) ∧
  (∀ a, ∃ b, ∀ x, rel x b ↔ ∃ y, rel y a ∧ rel x y) ∧
  ∀ (n : ℕ) (formula : BoundedFormula (n + 2)) (params : Fin n → M) (a c : M),
    let graph := fun x y =>
      formula.holds rel (Fin.cons x (Fin.cons y params)) ∧
        (∀ z, rel z y → rel z c)
    (∀ x, rel x a → ∃! y, graph x y) →
    ∃ b, ∀ y, rel y b ↔ ∃ x, rel x a ∧ graph x y

def IsOrderedPair {M : Type} (rel : M → M → Prop) (p a b : M) : Prop :=
  ∃ s t, (∀ x, rel x s ↔ x = a) ∧ (∀ x, rel x t ↔ x = a ∨ x = b) ∧
    (∀ x, rel x p ↔ x = s ∨ x = t)

def HasCartesianProducts {M : Type} (rel : M → M → Prop) : Prop :=
  ∀ a b, ∃ c, ∀ p,
    rel p c ↔ ∃ x y, rel x a ∧ rel y b ∧ IsOrderedPair rel p x y

/-- The proposed countermodel to Cartesian products in fReR₀.
Sources: https://mathoverflow.net/questions/185143 and §1 of Mathias,
"Weak systems of Gandy, Jensen and Devlin". -/
theorem main : ∃ (M : Type) (rel : M → M → Prop),
    ModelsFlatRestrictedReplacement rel ∧ ¬ HasCartesianProducts rel := by
  sorry

end OMA.S_mo_185143
