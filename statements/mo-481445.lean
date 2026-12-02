import Mathlib

/-! MathOverflow 481445, "Maximally unexpected binary time series".
https://mathoverflow.net/questions/481445

Distinguish a computable deterministic prediction program from an ideal
algorithmic-probability predictor. The latter is specified by a universal
lower semicomputable semimeasure on the binary tree. Recent bits are stored
at the front of a word. The chosen branch has smaller mass, with either
choice allowed in a tie. The randomness criterion below is the fair-coin
enumerable-semimeasure characterization of Martin-Löf randomness.
-/

namespace OMA.S_mo_481445

abbrev Word := List Bool

/-- The most recent bit is first, so extending a word uses list cons. -/
def pref (x : ℕ → Bool) : ℕ → Word
  | 0 => []
  | n+1 => x n :: pref x n

def run (P : Word → Bool) : ℕ → Word
  | 0 => []
  | n+1 => (!(P (run P n))) :: run P n

def opposite (P : Word → Bool) (n : ℕ) := !(P (run P n))

def mass (f : Word → ℝ) : Prop := f [] ≤ 1 ∧
  (∀ w, 0 ≤ f w) ∧ ∀ w, f (false::w) + f (true::w) ≤ f w

noncomputable def rationalValue (z : ℕ × ℕ) : ℝ := z.1 / ((z.2:ℝ)+1)

def lowerEnum (f : Word → ℝ) : Prop :=
  ∃ a : Word → ℕ → ℕ × ℕ, Computable₂ a ∧ ∀ w,
    Monotone (fun s => rationalValue (a w s)) ∧
    (∀ s, rationalValue (a w s) ≤ f w) ∧
    (∀ q : ℝ, q < f w → ∃ s, q < rationalValue (a w s))

def universal (M : Word → ℝ) : Prop := mass M ∧ lowerEnum M ∧
  ∀ f, mass f → lowerEnum f → ∃ C : ℝ, 0<C ∧ ∀ w, f w ≤ C*M w

/-- The fair-coin Martin-Löf criterion in its enumerable-semimeasure form. -/
def fairRandom (x : ℕ → Bool) : Prop :=
  ∀ f, mass f → lowerEnum f → ∃ K : ℝ, ∀ n : ℕ, 2^n*f (pref x n) ≤ K

def leastLikely (M : Word → ℝ) (x : ℕ → Bool) : Prop :=
  ∀ n, M (x n :: pref x n) ≤ M ((!(x n)) :: pref x n)

theorem main :
    (∀ (P : Word → Bool) n, opposite P n = !(P (pref (opposite P) n))) ∧
    (∀ x : ℕ → Bool, Computable x ↔ ∃ P : Word → Bool, Computable P ∧ opposite P=x) ∧
    (∀ x : ℕ → Bool, Computable x → ¬fairRandom x) ∧
    (∀ M : Word → ℝ, ∃ x, leastLikely M x) ∧
    (∀ (M : Word → ℝ) (x : ℕ → Bool), mass M → leastLikely M x →
       ∀ n : ℕ, 2^n*M (pref x n) ≤ M []) ∧
    (∀ (M : Word → ℝ) (x : ℕ → Bool), universal M → leastLikely M x →
       fairRandom x ∧ ¬Computable x) ∧
    (∀ (M : Word → ℝ), universal M → ∀ (f : ℕ → Bool) (k : ℕ),
       ∃ U x, universal U ∧ leastLikely U x ∧ ∀ i<k, x i=f i) := by
  sorry

end OMA.S_mo_481445
