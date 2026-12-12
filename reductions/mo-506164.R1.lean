import OMAStatements.S_mo_506164

-- Credit: @Takagi-Keen
/-!
Separate the common matrix-tree theorem from the three spectral calculations.
The characteristic polynomial of the negative Laplacian is det(X I + L).
Taking its linear coefficient removes the trivial one-dimensional block and
evaluates each remaining factor at zero. This also works for a one-vertex graph.
-/

namespace OMA.R_mo_506164_R1

open OMA.S_mo_506164 Polynomial
open scoped BigOperators Classical

/-- Kirchhoff's tree count, in the normalization used by all three graphs. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
  (G : SimpleGraph V) [DecidableRel G.Adj],
  (-(G.lapMatrix ℝ)).charpoly.coeff 1 = (Fintype.card V : ℝ) * (treeCount G : ℝ)

/-- The regular representation splits into the Young blocks with their dimensions
as multiplicities. The factor X belongs to the one-row shape. -/
def H2 : Prop := ∀ n : ℕ,
  (-((permutohedron n).lapMatrix ℝ)).charpoly =
    X * ∏ w ∈ nontrivialShapes n,
      (-(∑ i : Fin n, ((1 : Matrix (Tableau w) (Tableau w) ℝ) - generator w i))).charpoly ^
        Nat.card (Tableau w)

/-- The Laplacian spectrum of the Johnson graph, including its multiplicities. -/
def H3 : Prop := ∀ n k : ℕ, 1 ≤ n → k ≤ n →
  (-((johnson n k).lapMatrix ℝ)).charpoly =
    X * ∏ j ∈ Finset.Icc 1 (min k (n-k)),
      (X + C ((j * (n + 1 - j) : ℕ) : ℝ)) ^ (n.choose j - n.choose (j-1))

/-- The k-subset representation contains one copy of each admissible two-row
block, including one trivial block. -/
def H4 : Prop := ∀ n k : ℕ, k ≤ n + 1 →
  (-((adjacentSubsetGraph n k).lapMatrix ℝ)).charpoly =
    X * ∏ j ∈ Finset.Icc 1 (min k (n + 1 - k)),
      (-(∑ i : Fin n, ((1 : Matrix (Tableau (twoRow (n+1) j))
        (Tableau (twoRow (n+1) j)) ℝ) - generator (twoRow (n+1) j) i))).charpoly

private theorem eval_block {n : ℕ} (w : Shape (n+1)) :
    (-(∑ i : Fin n, ((1 : Matrix (Tableau w) (Tableau w) ℝ) -
      generator w i))).charpoly.eval 0 = blockDet w := by
  let B := ∑ i : Fin n, ((1 : Matrix (Tableau w) (Tableau w) ℝ) - generator w i)
  change (-B).charpoly.eval 0 = B.det
  have h := Matrix.det_eq_sign_charpoly_coeff (-B)
  rw [Matrix.det_neg, Polynomial.coeff_zero_eq_eval_zero] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) h).symm

private theorem subset_card (n k : ℕ) :
    Fintype.card (SubsetOfSize n k) = n.choose k := by
  simp [SubsetOfSize]

private theorem subset_nonempty {n k : ℕ} (hk : k ≤ n) : Nonempty (SubsetOfSize n k) :=
  Fintype.card_pos_iff.mp (by rw [subset_card]; exact Nat.choose_pos hk)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_506164.main := by
  intro htree hperm hjohn hadj
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have h := htree _ (permutohedron n)
    rw [hperm n] at h
    rw [Polynomial.coeff_X_mul _ 0, Polynomial.coeff_zero_eq_eval_zero] at h
    simpa only [Polynomial.eval_prod, Polynomial.eval_pow, eval_block, Fintype.card_perm,
      Fintype.card_fin] using h.symm
  · intro n k hn hk
    let : Nonempty (SubsetOfSize n k) := subset_nonempty hk
    have h := htree _ (johnson n k)
    rw [hjohn n k hn hk] at h
    rw [Polynomial.coeff_X_mul _ 0, Polynomial.coeff_zero_eq_eval_zero] at h
    simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, subset_card] at h
    exact_mod_cast h.symm
  · intro n k hk
    let : Nonempty (SubsetOfSize (n+1) k) := subset_nonempty hk
    have h := htree _ (adjacentSubsetGraph n k)
    rw [hadj n k hk] at h
    rw [Polynomial.coeff_X_mul _ 0, Polynomial.coeff_zero_eq_eval_zero] at h
    simpa only [Polynomial.eval_prod, eval_block, subset_card] using h.symm

end OMA.R_mo_506164_R1
