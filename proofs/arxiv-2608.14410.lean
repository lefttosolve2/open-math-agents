import OMAStatements.S_arxiv_2608_14410
import Mathlib

open OMA.S_arxiv_2608_14410 in
theorem OMA.rodSum_succ {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    rodSum (k.val + 1) f = rodSum k.val f + 2 * f k := by
  unfold rodSum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  have h : ∀ i ∈ Finset.univ.erase k,
      (if i.val < k.val + 1 then f i else -f i) = (if i.val < k.val then f i else -f i) := by
    intro i hi
    have hne : i.val ≠ k.val := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
    by_cases h1 : i.val < k.val
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]
  rw [Finset.sum_congr rfl h]
  simp
  ring

open OMA.S_arxiv_2608_14410 in
theorem OMA.rodSum_lin {n : ℕ} (k : ℕ) (α z : Fin n → ℝ) (c : ℝ) :
    rodSum k (fun i => α i * (c - z i)) = c * rodSum k α - rodSum k (fun i => α i * z i) := by
  unfold rodSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> ring

open OMA.S_arxiv_2608_14410 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_14410.main := by
  intro n α z β k₁ k₂ k
  simp only [rodDirection, Matrix.det_fin_two_of]
  rw [OMA.rodSum_succ k α, OMA.rodSum_succ k (fun i => α i * z i),
    OMA.rodSum_succ k (fun i => α i * z i ^ 2), OMA.rodSum_lin]
  ring
