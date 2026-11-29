import Mathlib

namespace OMA.S_mo_464037

/-- Terms in the one-sorted language with countably many constants and unary function variables. -/
inductive Term
  | constant : ℕ → Term
  | variable : ℕ → Term
  | app : ℕ → Term → Term

/-- The positive second-order fragment needed for the counterexample. -/
inductive Formula
  | eq : Term → Term → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | all : ℕ → Formula → Formula
  | ex : ℕ → Formula → Formula
  | exFun : ℕ → Formula → Formula

def Term.eval {D : Type} (c v : ℕ → D) (f : ℕ → D → D) : Term → D
  | .constant i => c i
  | .variable i => v i
  | .app i t => f i (t.eval c v f)

def Formula.eval {D : Type} (c v : ℕ → D) (f : ℕ → D → D) : Formula → Prop
  | .eq a b => a.eval c v f = b.eval c v f
  | .conj a b => a.eval c v f ∧ b.eval c v f
  | .disj a b => a.eval c v f ∨ b.eval c v f
  | .all i a => ∀ x : D, a.eval c (Function.update v i x) f
  | .ex i a => ∃ x : D, a.eval c (Function.update v i x) f
  | .exFun i a => ∃ g : D → D, a.eval c v (Function.update f i g)

def Formula.Holds {D : Type} (c : ℕ → D) (φ : Formula) : Prop :=
  φ.eval c c (fun _ => id)

def separates (a b : Term) : Formula :=
  .exFun 1 (.conj (.eq (.app 1 a) (.constant 0)) (.eq (.app 1 b) (.constant 1)))

def premise (ij : ℕ × ℕ) : Formula :=
  if ij.1 < ij.2 then separates (.constant ij.1) (.constant ij.2)
  else .eq (.constant 0) (.constant 0)

def conclusion : Formula :=
  .disj (.eq (.constant 0) (.constant 1)) (.exFun 0 (.conj
    (.all 0 (.all 1 (.disj (.eq (.variable 0) (.variable 1))
      (separates (.app 0 (.variable 0)) (.app 0 (.variable 1))))))
    (.ex 1 (.all 0 (separates (.app 0 (.variable 0)) (.variable 1))))))

/-- A positive theory entails the conclusion under full semantics, but none of its
finite subtheories does. Only closed formulas with unary function quantification are used. -/
theorem main :
    (∀ (D : Type) (c : ℕ → D), (∀ ij, (premise ij).Holds c) → conclusion.Holds c) ∧
    (∀ S : Finset (ℕ × ℕ), ∃ (D : Type) (c : ℕ → D),
      (∀ ij ∈ S, (premise ij).Holds c) ∧ ¬ conclusion.Holds c) := by
  sorry

end OMA.S_mo_464037
