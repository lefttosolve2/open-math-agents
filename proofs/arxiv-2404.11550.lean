import OMAStatements.S_arxiv_2404_11550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11550.main := by
  intro A α h ε hε
  have hs := h (α + ε) (by linarith)
  have hpos : ∀ m : ℕ, (0 : ℝ) < ((m : ℝ) + 1) ^ (α + ε) := fun m =>
    Real.rpow_pos_of_pos (by positivity) _
  have hc0 : ∀ m : ℕ, 0 ≤ ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε) := fun m =>
    div_nonneg (norm_nonneg _) (hpos m).le
  constructor
  · rw [Asymptotics.isLittleO_iff_tendsto]
    · exact hs.tendsto_atTop_zero
    · intro m hm
      exact absurd hm (hpos m).ne'
  · refine Asymptotics.IsBigO.of_bound (∑' m : ℕ, ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε))
      (Filter.Eventually.of_forall fun N => ?_)
    have hNpos : (0 : ℝ) < ((N : ℝ) + 1) ^ max 0 (α + ε) :=
      Real.rpow_pos_of_pos (by positivity) _
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun m _ => norm_nonneg _),
      Real.norm_of_nonneg hNpos.le]
    have hterm : ∀ m ∈ Finset.range N,
        ‖A m‖ ≤ ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε) * ((N : ℝ) + 1) ^ max 0 (α + ε) := by
      intro m hm
      have hmN : (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have h1 : m < N := Finset.mem_range.mp hm
        have h2 : (m : ℝ) ≤ N := by exact_mod_cast h1.le
        linarith
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have h1 : ((m : ℝ) + 1) ^ (α + ε) ≤ ((m : ℝ) + 1) ^ max 0 (α + ε) :=
        Real.rpow_le_rpow_of_exponent_le hm1 (le_max_right _ _)
      have h2 : ((m : ℝ) + 1) ^ max 0 (α + ε) ≤ ((N : ℝ) + 1) ^ max 0 (α + ε) :=
        Real.rpow_le_rpow (by linarith) hmN (le_max_left _ _)
      have h3 := h1.trans h2
      calc ‖A m‖ = ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε) * ((m : ℝ) + 1) ^ (α + ε) :=
            (div_mul_cancel₀ _ (hpos m).ne').symm
        _ ≤ ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε) * ((N : ℝ) + 1) ^ max 0 (α + ε) :=
            mul_le_mul_of_nonneg_left h3 (hc0 m)
    calc ∑ m ∈ Finset.range N, ‖A m‖
        ≤ ∑ m ∈ Finset.range N,
            ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε) * ((N : ℝ) + 1) ^ max 0 (α + ε) :=
          Finset.sum_le_sum hterm
      _ = (∑ m ∈ Finset.range N, ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε))
            * ((N : ℝ) + 1) ^ max 0 (α + ε) := by rw [Finset.sum_mul]
      _ ≤ (∑' m : ℕ, ‖A m‖ / ((m : ℝ) + 1) ^ (α + ε)) * ((N : ℝ) + 1) ^ max 0 (α + ε) :=
          mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun m _ => hc0 m)) hNpos.le
