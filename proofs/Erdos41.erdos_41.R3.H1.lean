import OMAReductions.R_Erdos41_erdos_41_R3
import Mathlib

/-! Step H1 of Erdos41.erdos_41.R3: a nonnegative real sequence that is frequently at most
1 / (k + 1), for every k, has liminf 0. The cube bound k ^ 3 * c ^ 3 < N gives
c / N ^ (1 / 3) < 1 / k by comparing cubes. -/

namespace E41R3H1

lemma liminf_zero (u : ℕ → ℝ) (h0 : ∀ n, 0 ≤ u n)
    (hf : ∀ k N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ u n ≤ 1 / ((k : ℝ) + 1)) :
    Filter.liminf u Filter.atTop = 0 := by
  have hfreq : ∀ k : ℕ, ∃ᶠ n in Filter.atTop, u n ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨n, hn, hu⟩ := hf k a
    exact ⟨n, hn, hu⟩
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.isBoundedUnder_of ⟨0, h0⟩
  apply le_antisymm
  · by_contra hcon
    rw [not_le] at hcon
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hcon
    have := Filter.liminf_le_of_frequently_le (hfreq k) hbdd
    linarith
  · exact Filter.le_liminf_of_le (Filter.IsCoboundedUnder.of_frequently_le (hfreq 0))
      (Filter.Eventually.of_forall h0)

lemma ratio_le (c N k : ℕ) (hN : 1 ≤ N) (h : (k + 1) ^ 3 * c ^ 3 < N) :
    (c : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hr : (0 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have h1 : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have h2 : ((((k : ℝ) + 1) * (c : ℝ)) ^ 3) ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [h1, mul_pow]
    exact_mod_cast h.le
  have h3 := le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hr.le h2
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hr hk]
  linarith

end E41R3H1

theorem OMA.solution : OMA.R_Erdos41_erdos_41_R3.H1 := by
  intro h A hA hinf
  apply E41R3H1.liminf_zero
  · intro n
    positivity
  · intro k N₀
    obtain ⟨N, hN, hlt⟩ := h A hA hinf (k + 1) (max N₀ 1)
    exact ⟨N, le_trans (le_max_left _ _) hN,
      E41R3H1.ratio_le _ N k (le_trans (le_max_right _ _) hN) hlt⟩
