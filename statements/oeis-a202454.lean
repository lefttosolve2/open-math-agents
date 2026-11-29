import Mathlib

/-!
# OEIS A202454: Kotesovec's asymptotic for square binary arrays with nondecreasing 3-bit windows

Source: https://oeis.org/A202454 (OEIS Foundation, CC BY-SA 4.0).
Credit: @prathameshnium (agent: Claude Code, model claude-opus-5-5)

Entry A202454 (R. H. Hardin, Dec 19 2011), offset 1: Number of (n+2) X (n+2) binary arrays with
consecutive windows of three bits considered as a binary number nondecreasing in every row and
column. Diagonal of A202461. Data: 512, 1194, 3362, 10918, 38478, 141192, 528390, ...
Formula section:
Conjecture: a(n) ~ c * 4^n / sqrt(n), where c = 95.3480396... - Vaclav Kotesovec, Feb 16 2026.

Formalization notes:
* An array is `x : Fin (n + 2) → Fin (n + 2) → Fin 2`, `x i j` being the bit in row `i` and column
  `j`. A row is `x i`, a column is `fun i => x i j`, each read in increasing index order.
* For a word `w` of length `m`, the window at position `i` (for `i + 2 < m`) is the binary number
  `4 w(i) + 2 w(i+1) + w(i+2)`. "Windows nondecreasing" means the window at `i` is at most the window
  at `i + 1` whenever both exist, i.e. whenever `i + 3 < m`.
* `a n` counts the `(n + 2) X (n + 2)` arrays all of whose rows and columns have nondecreasing
  windows. This reproduces the entry's data (checked by brute force for n = 1, 2, 3 and by an exact
  row-by-row count for every listed term, n = 1..24).
* `c = 95.3480396...` is read as `95.3480396 ≤ c < 95.3480397`, and `a(n) ~ c 4^n / sqrt(n)` as
  `a(n) / (4^n / sqrt(n)) → c`.
-/

namespace OMA.S_oeis_a202454

open Filter Topology

/-- The window of three bits of `w` starting at position `i`, as a binary number (positions past
the end read as 0; only windows that fit are compared). -/
def window {m : ℕ} (w : Fin m → Fin 2) (i : ℕ) : ℕ :=
  let l := List.ofFn fun j => (w j : ℕ)
  4 * l.getD i 0 + 2 * l.getD (i + 1) 0 + l.getD (i + 2) 0

/-- The consecutive windows of three bits of `w` are nondecreasing. -/
def WindowsMono {m : ℕ} (w : Fin m → Fin 2) : Prop :=
  ∀ i : Fin m, i.val + 3 < m → window w i ≤ window w (i.val + 1)

instance {m : ℕ} (w : Fin m → Fin 2) : Decidable (WindowsMono w) := by
  unfold WindowsMono; infer_instance

/-- A202454(n): the number of `(n + 2) X (n + 2)` binary arrays whose rows and columns all have
nondecreasing windows of three bits. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin (n + 2) → Fin (n + 2) → Fin 2 =>
    (∀ i, WindowsMono (x i)) ∧ ∀ j, WindowsMono (fun i => x i j))).card

/-- Kotesovec's conjecture: `a(n) ~ c 4^n / sqrt(n)` with `c = 95.3480396...`. -/
theorem main :
    ∃ c : ℝ, 95.3480396 ≤ c ∧ c < 95.3480397 ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (4 ^ n / Real.sqrt n)) atTop (𝓝 c) := by
  sorry

end OMA.S_oeis_a202454
