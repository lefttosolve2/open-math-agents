import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Global minimization of a sum under a sigmoid constraint

Source: MathOverflow 321637, "Solving Mixed-Integer Non-Linear Optimization
Problem", A.Fadhil, https://mathoverflow.net/questions/321637 (CC BY-SA 4.0).

For each binary mask use finite meshes of width l/(k+1), allowing n mesh
widths of extra budget. A failed mesh certifies infeasibility. Otherwise
choose a minimum on every mesh. A subsequential limit is an exact optimum.
Compare these outputs over all allowed masks, or only the all-true mask
when the binary variables are omitted. This is a limit algorithm over
the reals, with no bound on the time to recover an exact minimizer.
-/

namespace OMA.S_mo_321637
noncomputable section
open Filter Topology
variable {n : ℕ}

def cost (x : Fin n → ℝ) := ∑ i, x i

def gain (q d a b c : ℝ) (s : Fin n → ℝ) (m : Fin n → Bool) (x : Fin n → ℝ) :=
  ∑ i, if m i then q / (d + d * Real.exp (a*b - a*s i*x i)) - c else 0

def width (l : ℝ) (k : ℕ) := l / ((k : ℝ) + 1)

def grid (n : ℕ) (l : ℝ) (k : ℕ) : Set (Fin n → ℝ) :=
  Set.range (fun j : Fin n → Fin (k+2) => fun i => (↑(j i).val : ℝ) * width l k)

def feasible (g : (Fin n → ℝ) → ℝ) (t l : ℝ) (x : Fin n → ℝ) :=
  (∀ i, 0 ≤ x i) ∧ t ≤ g x ∧ cost x ≤ l

def mesh (g : (Fin n → ℝ) → ℝ) (t l : ℝ) (k : ℕ) :=
  {x ∈ grid n l k | t ≤ g x ∧ cost x ≤ l + n * width l k}

def best (g : (Fin n → ℝ) → ℝ) (t l : ℝ) (k : ℕ) (x : Fin n → ℝ) :=
  x ∈ mesh g t l k ∧ ∀ y ∈ mesh g t l k, cost x ≤ cost y

def output (g : (Fin n → ℝ) → ℝ) (t l : ℝ) (z : Fin n → ℝ) :=
  ∃ u : ℕ → Fin n → ℝ, (∀ k, best g t l k (u k)) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z)

def allowed (binary : Bool) (m : Fin n → Bool) := binary = true ∨ ∀ i, m i = true

def solves (G : (Fin n → Bool) → (Fin n → ℝ) → ℝ) (t l : ℝ) (binary : Bool) :=
  ((∃ m, allowed binary m ∧ ∃ x, feasible (G m) t l x) ↔
    ∃ m, allowed binary m ∧ ∀ k, (mesh (G m) t l k).Nonempty) ∧
  ((∃ m, allowed binary m ∧ ∀ k, (mesh (G m) t l k).Nonempty) →
    ∃ m, allowed binary m ∧ ∃ z, output (G m) t l z ∧ feasible (G m) t l z ∧
      ∀ r, allowed binary r → ∀ y, feasible (G r) t l y → cost z ≤ cost y)

theorem main : ∀ {n : ℕ} (q d a b c t l : ℝ) (s : Fin n → ℝ)
    (hq : 0 < q) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) (hl : 0 < l) (hs : ∀ i, 0 < s i) (hord : StrictAnti s),
    ∀ binary, solves (gain q d a b c s) t l binary := by
  sorry

end
end OMA.S_mo_321637

