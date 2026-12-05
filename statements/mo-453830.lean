import Mathlib

/-!
# Which functions have all the common ∀∃-properties of continuous functions?
Source: https://mathoverflow.net/questions/453830

A finite list of continuous operations names the auxiliary function symbols
(including constants, of arity zero). The additional unary symbol is interpreted
by the tested function. A ∀∃ sentence has finite quantifier blocks and an
arbitrary Boolean combination of equations between terms as its matrix.
-/
namespace OMA.S_mo_453830

structure BasicOp where
  arity : ℕ
  fn : (Fin arity → ℝ) → ℝ
  continuous_fn : Continuous fn

inductive Term (σ : List BasicOp) (V : Type) where
  | var : V → Term σ V
  | basic : (i : Fin σ.length) → (Fin (σ.get i).arity → Term σ V) → Term σ V
  | distinguished : Term σ V → Term σ V

def Term.eval {σ : List BasicOp} {V : Type} (g : ℝ → ℝ) (ρ : V → ℝ) :
    Term σ V → ℝ
  | .var v => ρ v
  | .basic i ts => (σ.get i).fn (fun j => (ts j).eval g ρ)
  | .distinguished t => g (t.eval g ρ)

inductive Matrix (σ : List BasicOp) (V : Type) where
  | eq : Term σ V → Term σ V → Matrix σ V
  | and : Matrix σ V → Matrix σ V → Matrix σ V
  | or : Matrix σ V → Matrix σ V → Matrix σ V
  | not : Matrix σ V → Matrix σ V

def Matrix.eval {σ : List BasicOp} {V : Type} (g : ℝ → ℝ) (ρ : V → ℝ) :
    Matrix σ V → Prop
  | .eq t u => t.eval g ρ = u.eval g ρ
  | .and p q => p.eval g ρ ∧ q.eval g ρ
  | .or p q => p.eval g ρ ∨ q.eval g ρ
  | .not p => ¬ p.eval g ρ

structure UESentence (σ : List BasicOp) where
  universalArity : ℕ
  existentialArity : ℕ
  body : Matrix σ (Sum (Fin universalArity) (Fin existentialArity))

def UESentence.Holds {σ : List BasicOp} (s : UESentence σ) (g : ℝ → ℝ) : Prop :=
  ∀ x : Fin s.universalArity → ℝ,
    ∃ y : Fin s.existentialArity → ℝ,
      s.body.eval g (Sum.elim x y)

def Continuish (f : ℝ → ℝ) : Prop :=
  ∀ σ : List BasicOp, ∀ s : UESentence σ,
    (∀ g : ℝ → ℝ, Continuous g → s.Holds g) → s.Holds f

theorem main : ∀ f : ℝ → ℝ, Continuish f ↔ Continuous f := by sorry

end OMA.S_mo_453830
