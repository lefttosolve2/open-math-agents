import OMAStatements.S_mo_267503
import Mathlib.Analysis.PSeries

open Filter

-- The staged statement concerns summability of two real series.
-- The MathOverflow question concerns existence for an evolution equation.
theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  constructor
  · have hp := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    have hshift : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      hp.comp_injective (fun n m h => Nat.add_right_cancel h :
        Function.Injective (fun n : ℕ => n + 1))
    simpa only [Nat.cast_add, Nat.cast_one, div_pow, one_pow] using hshift
  · intro h
    have hsmall : ∀ᶠ n : ℕ in atTop, ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 < 1 / 4 :=
      h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    obtain ⟨n, hn, hn1⟩ := (hsmall.and hlarge).exists
    have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hdenom : 0 < (n : ℝ) + 1 := by linarith
    have hratio : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      apply (le_div_iff₀ hdenom).2
      linarith
    nlinarith [sq_nonneg ((n : ℝ) / ((n : ℝ) + 1) - 1 / 2)]
