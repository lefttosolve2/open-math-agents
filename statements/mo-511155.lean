import Mathlib

/-!
# Are bounded-width refutations robust under polynomial-size definitional extensions?

Source: https://mathoverflow.net/questions/511155

The parameter `n` counts the available original variables. The statement takes
super-logarithmic width to mean growth in omega of log n for each polynomial-size
extension family. The source also asks about a stronger, polynomial lower bound.
-/

namespace OMA.S_mo_511155

abbrev Literal := ℕ × Bool
abbrev Clause := Finset Literal
abbrev CNF := Finset Clause

/-- An assignment satisfies a CNF if it makes a literal in every clause true. -/
def Satisfies (assignment : ℕ → Bool) (F : CNF) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, assignment l.1 = l.2

def UsesVariablesBelow (F : CNF) (k : ℕ) : Prop :=
  ∀ C ∈ F, ∀ l ∈ C, l.1 < k

/--
Definition clauses for the variable `k` express its equivalence to a Boolean
function of the preceding variables. The function has a circuit of size linear
in the number of literal occurrences and clauses, obtained by evaluating these
clauses with variable `k` set to true.
-/
def DefinesVariable (D : CNF) (k : ℕ) : Prop :=
  UsesVariablesBelow D (k + 1) ∧
    ∃ φ : (Fin k → Bool) → Bool, ∀ assignment : ℕ → Bool,
      Satisfies assignment D ↔ assignment k = φ (fun i => assignment i.val)

/-- Number of added variables, clauses, and literal occurrences. -/
def extensionSize {m : ℕ} (D : Fin m → CNF) : ℕ :=
  m + ∑ i, ∑ C ∈ D i, (C.card + 1)

/-- Resolution derivations in which every used clause has width at most `w`. -/
inductive Derives (F : CNF) (w : ℕ) : Clause → Prop
  | input {C : Clause} : C ∈ F → C.card ≤ w → Derives F w C
  | resolve {C D : Clause} {v : ℕ} :
      Derives F w C → Derives F w D →
      (v, true) ∈ C → (v, false) ∈ D →
      ((C.erase (v, true)) ∪ (D.erase (v, false))).card ≤ w →
      Derives F w ((C.erase (v, true)) ∪ (D.erase (v, false)))

theorem main :
    ∃ G : ℕ → CNF,
      (∀ n, UsesVariablesBelow (G n) n ∧
        (∀ C ∈ G n, C.card ≤ 3) ∧
        ¬ ∃ assignment : ℕ → Bool, Satisfies assignment (G n)) ∧
      ∀ (m : ℕ → ℕ) (D : (n : ℕ) → Fin (m n) → CNF),
        (∀ (n : ℕ) (i : Fin (m n)), DefinesVariable (D n i) (n + i.val)) →
        (∃ c d : ℕ, ∀ n, extensionSize (D n) ≤ c * (n + 1) ^ d) →
        ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : ℕ,
          Derives (G n ∪ Finset.univ.biUnion (D n)) w ∅ →
          c * Real.log ((n : ℝ) + 1) < (w : ℝ) := by
  sorry

end OMA.S_mo_511155

