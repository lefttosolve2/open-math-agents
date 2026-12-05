import OMAStatements.S_arxiv_2502_04799
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2502.04799`: A telescoping bound for a sum of double logarithms

Since `a ≥ 3 > 1`, we have `log a > 0`. For each `j`, the hypothesis `2 * b (j + 1) ≤ a * b j`
ensures `a * b j / b (j + 1) ≥ 2 > 1`, so `log (a * b j / b (j + 1)) > 0`. Factoring out
`log a` gives
`log (a * b j / b (j + 1)) = log a * (1 + log (b j / b (j + 1)) / log a)`,
and applying `log u ≤ u - 1` to the positive second factor yields
`log (log (a * b j / b (j + 1))) ≤ log (log a) + (log (b j) - log (b (j + 1))) / log a`.

Summing over `j ∈ Finset.range k` telescopes the differences `log (b j) - log (b (j + 1))`
to `log (b 0) - log (b k) = log (b 0 / b k)`.
-/

namespace OMA.S_arxiv_2502_04799.ProofAux

private lemma sum_range_sub (f : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (f j - f (j + 1)) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma main_proof : ∀ (a : ℝ) (b : ℕ → ℝ) (k : ℕ),
    3 ≤ a → (∀ j, 0 < b j) → (∀ j, 2 * b (j + 1) ≤ a * b j) → 0 < k →
    (∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1)))) ≤
      (Real.log (b 0 / b k)) / Real.log a + (k : ℝ) * Real.log (Real.log a) := by
  intro a b k ha hb hrat _
  have ha_pos : 0 < a := by linarith
  have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hterm : ∀ j : ℕ,
      Real.log (Real.log (a * b j / b (j + 1))) ≤
        (Real.log (b j) - Real.log (b (j + 1))) / Real.log a + Real.log (Real.log a) := by
    intro j
    have hbj : 0 < b j := hb j
    have hbj1 : 0 < b (j + 1) := hb (j + 1)
    have hquot_ge : 2 ≤ a * b j / b (j + 1) := (le_div_iff₀ hbj1).2 (hrat j)
    have hlog_quot_pos : 0 < Real.log (a * b j / b (j + 1)) := Real.log_pos (by linarith)
    have hlog_split : Real.log (a * b j / b (j + 1)) =
        Real.log a + Real.log (b j / b (j + 1)) := by
      rw [mul_div_assoc, Real.log_mul ha_pos.ne' (div_pos hbj hbj1).ne']
    have hfactor : Real.log (a * b j / b (j + 1)) =
        Real.log a * (1 + Real.log (b j / b (j + 1)) / Real.log a) := by
      rw [hlog_split, mul_add, mul_one, mul_div_cancel₀ _ hloga_pos.ne']
    have hu_eq : 1 + Real.log (b j / b (j + 1)) / Real.log a =
        Real.log (a * b j / b (j + 1)) / Real.log a := by
      rw [hfactor, mul_div_cancel_left₀ _ hloga_pos.ne']
    have hu_pos : 0 < 1 + Real.log (b j / b (j + 1)) / Real.log a :=
      hu_eq.symm ▸ div_pos hlog_quot_pos hloga_pos
    have hlog_prod : Real.log (Real.log (a * b j / b (j + 1))) =
        Real.log (Real.log a) + Real.log (1 + Real.log (b j / b (j + 1)) / Real.log a) := by
      rw [hfactor, Real.log_mul hloga_pos.ne' hu_pos.ne']
    have hle1 : Real.log (1 + Real.log (b j / b (j + 1)) / Real.log a) ≤
        Real.log (b j / b (j + 1)) / Real.log a := by
      have h := Real.log_le_sub_one_of_pos hu_pos
      linarith
    rw [hlog_prod, ← Real.log_div hbj.ne' hbj1.ne']
    linarith
  calc ∑ j ∈ Finset.range k, Real.log (Real.log (a * b j / b (j + 1)))
      ≤ ∑ j ∈ Finset.range k,
          ((Real.log (b j) - Real.log (b (j + 1))) / Real.log a + Real.log (Real.log a)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j ∈ Finset.range k, (Real.log (b j) - Real.log (b (j + 1))) / Real.log a) +
          ∑ _j ∈ Finset.range k, Real.log (Real.log a) :=
        Finset.sum_add_distrib
    _ = (∑ j ∈ Finset.range k, (Real.log (b j) - Real.log (b (j + 1)))) / Real.log a +
          (k : ℝ) * Real.log (Real.log a) := by
        rw [← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (Real.log (b 0) - Real.log (b k)) / Real.log a +
          (k : ℝ) * Real.log (Real.log a) := by
        rw [sum_range_sub (fun j => Real.log (b j)) k]
    _ = (Real.log (b 0 / b k)) / Real.log a + (k : ℝ) * Real.log (Real.log a) := by
        rw [Real.log_div (hb 0).ne' (hb k).ne']

end OMA.S_arxiv_2502_04799.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_04799.main :=
  OMA.S_arxiv_2502_04799.ProofAux.main_proof
