import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# When can pairwise observations identify a sparse binary factor?

Source: https://mathoverflow.net/questions/299771 (user135939).
Bill Bradley's answer gives a nonuniqueness example. We formalize a sharp
sparsity condition for the question about recovering the original wiring.
This addresses exact identifiability. The cost of fitting noisy data is a
separate question in the source.

A column of a binary matrix records its support, the set of outputs
connected to that hidden input. A wiring records each support's multiplicity,
so permuting hidden inputs has no effect. Unused inputs are excluded.
For a singleton T, overlap is the corresponding diagonal entry of AAᵀ.
For a pair T, it is the corresponding off-diagonal entry. The counts
are natural numbers even though the Gaussian model gives a real covariance.

Credit: @mrcoven94
-/
namespace OMA.S_mo_299771

abbrev Wiring (n : ℕ) := Finset (Fin n) → ℕ

def overlap {n : ℕ} (w : Wiring n) (t : Finset (Fin n)) : ℕ :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => t ⊆ s), w s

def sameReadings {n : ℕ} (a b : Wiring n) : Prop :=
  ∀ t : Finset (Fin n), 0 < t.card → t.card ≤ 2 → overlap a t = overlap b t

def bounded {n : ℕ} (k : ℕ) (w : Wiring n) : Prop :=
  ∀ s : Finset (Fin n), s.card = 0 ∨ k < s.card → w s = 0

theorem main :
    (∀ n : ℕ, ∀ a b : Wiring n, bounded 2 a → bounded 2 b → sameReadings a b → a = b) ∧
    (∃ a b : Wiring 6, bounded 3 a ∧ bounded 3 b ∧ sameReadings a b ∧ a ≠ b ∧
      (∑ s, a s) = 4 ∧ (∑ s, b s) = 4 ∧
      ∀ i : Fin 6, overlap a {i} = 2 ∧ overlap b {i} = 2) := by
  sorry

end OMA.S_mo_299771
