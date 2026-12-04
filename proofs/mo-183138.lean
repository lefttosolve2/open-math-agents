import OMAStatements.S_mo_183138
import Mathlib

private lemma range_bound {s : ℕ → ℝ} (h : Antitone s) (n : ℕ) :
    s n * (n + 1) ≤ ∑ k ∈ Finset.range (n + 1), s k := by
  calc
    s n * (n + 1) = ∑ _k ∈ Finset.range (n + 1), s n := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun k hk => h (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs hn ha n
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).2
  exact (range_bound ha n).trans (hs.sum_le_tsum _ fun k _ => hn k)
