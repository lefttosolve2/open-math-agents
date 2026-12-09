import Mathlib

inductive Tm where
  | var (i : ℕ)
  | zero
  | one
  | add (a b : Tm)
  | mul (a b : Tm)

def Tm.eval (env : List ℕ) : Tm → ℕ
  | .var i => env.getD i 0
  | .zero => 0
  | .one => 1
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env

inductive Fm where
  | eq (a b : Tm)
  | ne (a b : Tm)
  | and (p q : Fm)
  | or (p q : Fm)
  | ex (p : Fm)
  | all (p : Fm)

def Sat : Fm → List ℕ → Prop
  | .eq a b, env => a.eval env = b.eval env
  | .ne a b, env => a.eval env ≠ b.eval env
  | .and p q, env => Sat p env ∧ Sat q env
  | .or p q, env => Sat p env ∨ Sat q env
  | .ex p, env => ∃ n, Sat p (n :: env)
  | .all p, env => ∀ n, Sat p (n :: env)

def Tracks : Fm → List ℕ → (ℕ → ℕ) → Prop
  | .eq a b, env, _ => a.eval env = b.eval env
  | .ne a b, env, _ => a.eval env ≠ b.eval env
  | .and p q, env, f => Tracks p env (fun x => f (2 * x)) ∧ Tracks q env (fun x => f (2 * x + 1))
  | .or p q, env, f =>
      (f 0 = 0 ∧ Tracks p env (fun x => f (x + 1))) ∨ (f 0 = 1 ∧ Tracks q env (fun x => f (x + 1)))
  | .ex p, env, f => Tracks p (f 0 :: env) (fun x => f (x + 1))
  | .all p, env, f => ∀ n, Tracks p (n :: env) (fun x => f (Nat.pair n x))

theorem main : ∀ (φ : Fm) (env : List ℕ), (∃ f : ℕ → ℕ, Tracks φ env f) ↔ Sat φ env := by
  sorry