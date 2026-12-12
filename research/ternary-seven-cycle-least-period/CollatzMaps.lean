import Lean

/-! Exact natural-number dynamics used by the Collatz experiments. -/

namespace LemmaPilot.Collatz

/-- The ordinary Collatz step. -/
def classicalStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- An odd shortcut combines multiplication with its first division by two. -/
def shortcutStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The map G in Manoharan's Ternary Seven-Cycle Conjecture. -/
def ternaryStep (n : Nat) : Nat :=
  if n % 3 = 0 then n / 3
  else if n % 3 = 1 then (4 * n + 8) / 3
  else (4 * n + 1) / 3

/-- The state after exactly k updates under step. -/
def orbit (step : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => step (orbit step k n)

/-- Every positive seed reaches 1 under ordinary Collatz iteration. -/
def classicalConjecture : Prop :=
  ∀ n : Nat, 0 < n → ∃ k : Nat, orbit classicalStep k n = 1

/-- Every positive seed reaches the distinguished ternary cycle at 4. -/
def ternaryEntryConjecture : Prop :=
  ∀ n : Nat, 0 < n → ∃ k : Nat, orbit ternaryStep k n = 4

theorem orbit_add (step : Nat → Nat) (i j n : Nat) :
    orbit step (i + j) n = orbit step j (orbit step i n) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg step ih

theorem classicalStep_pos (n : Nat) (hn : 0 < n) : 0 < classicalStep n := by
  unfold classicalStep
  split <;> omega

theorem ternaryStep_pos (n : Nat) (hn : 0 < n) : 0 < ternaryStep n := by
  unfold ternaryStep
  split
  · omega
  · split <;> omega

theorem orbit_pos {step : Nat → Nat} (step_pos : ∀ n, 0 < n → 0 < step n)
    (k n : Nat) (hn : 0 < n) : 0 < orbit step k n := by
  induction k with
  | zero => exact hn
  | succ k ih => exact step_pos _ ih

theorem classical_simulates_shortcut (n : Nat) :
    ∃ t, (t = 1 ∨ t = 2) ∧ orbit classicalStep t n = shortcutStep n := by
  by_cases he : n % 2 = 0
  · exact ⟨1, Or.inl rfl, by simp [orbit, classicalStep, shortcutStep, he]⟩
  · have he' : (3 * n + 1) % 2 = 0 := by omega
    exact ⟨2, Or.inr rfl, by simp [orbit, classicalStep, shortcutStep, he, he']⟩

end LemmaPilot.Collatz
