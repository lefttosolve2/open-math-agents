import OMAStatements.S_mo_183138
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs hnn hant n
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  have hle1 : ((n : ℝ) + 1) * s n ≤ ∑ k ∈ Finset.range (n + 1), s k := by
    have hconst : ∑ k ∈ Finset.range (n + 1), s n ≤ ∑ k ∈ Finset.range (n + 1), s k :=
      Finset.sum_le_sum fun k hk => hant (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    simpa [Finset.sum_const, nsmul_eq_mul] using hconst
  have hle2 : ∑ k ∈ Finset.range (n + 1), s k ≤ ∑' k, s k :=
    hs.sum_le_tsum (Finset.range (n + 1)) (fun k _ => hnn k)
  linarith
