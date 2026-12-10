import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Equivalence of simple reversible language programs

Original question: https://mathoverflow.net/questions/152248
Reference: Matos, Paolini, and Roversi, *On the Expressivity of Total Reversible
Programming Languages* (2020), https://pmc.ncbi.nlm.nih.gov/articles/PMC7345304/
Credit: @maxkrut

The question asks for an algorithm deciding whether two SRL programs induce
the same function on all integer register states. The cited paper gives a
negative answer. The register count is included in each program's code.
-/

namespace OMA.S_mo_152248

abbrev State (n : ℕ) := Fin n → ℤ

inductive Program (n : ℕ) where
  | increment (register : Fin n)
  | decrement (register : Fin n)
  | sequence (first second : Program n)
  | loop (register : Fin n) (body : Program n)

def Program.writes {n : ℕ} : Program n → Finset (Fin n)
  | .increment register => {register}
  | .decrement register => {register}
  | .sequence first second => first.writes ∪ second.writes
  | .loop _ body => body.writes

/-- A loop body may read its control register and may not alter it. -/
def Program.WellFormed {n : ℕ} : Program n → Prop
  | .increment _ => True
  | .decrement _ => True
  | .sequence first second => first.WellFormed ∧ second.WellFormed
  | .loop register body => register ∉ body.writes ∧ body.WellFormed

/-- Execute forwards, or execute the inverse when the second argument is true.
A negative loop count reverses the body's direction. -/
def Program.eval {n : ℕ} : Program n → Bool → State n → State n
  | .increment register, backwards, state =>
      Function.update state register (state register + if backwards then -1 else 1)
  | .decrement register, backwards, state =>
      Function.update state register (state register + if backwards then 1 else -1)
  | .sequence first second, false, state =>
      second.eval false (first.eval false state)
  | .sequence first second, true, state =>
      first.eval true (second.eval true state)
  | .loop register body, backwards, state =>
      let action := body.eval (if state register < 0 then !backwards else backwards)
      action^[(state register).natAbs] state

def Program.code {n : ℕ} : Program n → ℕ
  | .increment register => Nat.pair 0 register.val
  | .decrement register => Nat.pair 1 register.val
  | .sequence first second => Nat.pair 2 (Nat.pair first.code second.code)
  | .loop register body => Nat.pair 3 (Nat.pair register.val body.code)

theorem main :
    ¬ ∃ test : ℕ → ℕ → Bool, Computable₂ test ∧
      ∀ (n : ℕ) (p q : Program n), p.WellFormed → q.WellFormed →
        (test (Nat.pair n p.code) (Nat.pair n q.code) = true ↔
          ∀ state : State n, p.eval false state = q.eval false state) := by
  sorry

end OMA.S_mo_152248
