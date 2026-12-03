import OMAStatements.S_mo_183138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs h0 hanti n
  have hle : ∑ k ∈ Finset.range (n + 1), s k ≤ ∑' k, s k :=
    hs.sum_le_tsum _ (fun k _ => h0 k)
  have hlow : ∑ k ∈ Finset.range (n + 1), s n ≤ ∑ k ∈ Finset.range (n + 1), s k :=
    Finset.sum_le_sum (fun k hk => hanti (by simp at hk; omega))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlow
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  push_cast at hlow
  linarith
