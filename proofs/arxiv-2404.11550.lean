import OMAStatements.S_arxiv_2404_11550
import Mathlib

open Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_11550.main := by
  intro A α hs ε hε
  have hb1 : ∀ m : ℕ, (1 : ℝ) ≤ (m : ℝ) + 1 := fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hpos : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun m => by linarith [hb1 m]
  constructor
  · set β := α + ε / 2 with hβ
    have hsum := hs β (by linarith)
    have ht : Tendsto (fun m : ℕ => ‖A m‖ / ((m : ℝ) + 1) ^ β) atTop (nhds 0) :=
      hsum.tendsto_atTop_zero
    have h1 : (fun m : ℕ => ‖A m‖ / ((m : ℝ) + 1) ^ β) =o[atTop] (fun _ : ℕ => (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).2 ht
    have h2 : (fun m : ℕ => ‖A m‖) =o[atTop] (fun m : ℕ => ((m : ℝ) + 1) ^ β) := by
      have := h1.mul_isBigO (isBigO_refl (fun m : ℕ => ((m : ℝ) + 1) ^ β) atTop)
      refine this.congr' (Eventually.of_forall fun m => ?_) (Eventually.of_forall fun m => ?_)
      · have : ((m : ℝ) + 1) ^ β ≠ 0 := (Real.rpow_pos_of_pos (hpos m) β).ne'
        field_simp
      · simp
    have h3 : (fun m : ℕ => ((m : ℝ) + 1) ^ β) =O[atTop] (fun m : ℕ => ((m : ℝ) + 1) ^ (α + ε)) := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun m => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos m) _),
        abs_of_pos (Real.rpow_pos_of_pos (hpos m) _), one_mul]
      exact Real.rpow_le_rpow_of_exponent_le (hb1 m) (by linarith)
    exact h2.trans_isBigO h3
  · set β := α + ε with hβ
    have hsum := hs β (by linarith)
    have hnn : ∀ m : ℕ, 0 ≤ ‖A m‖ / ((m : ℝ) + 1) ^ β := fun m =>
      div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (hpos m) β).le
    refine IsBigO.of_bound (∑' m, ‖A m‖ / ((m : ℝ) + 1) ^ β) (Eventually.of_forall fun N => ?_)
    have hpowN : 0 < ((N : ℝ) + 1) ^ max 0 β := Real.rpow_pos_of_pos (hpos N) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpowN,
      abs_of_nonneg (Finset.sum_nonneg fun m _ => norm_nonneg _)]
    have hterm : ∀ m ∈ Finset.range N, ‖A m‖ ≤
        (‖A m‖ / ((m : ℝ) + 1) ^ β) * ((N : ℝ) + 1) ^ max 0 β := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hp := Real.rpow_pos_of_pos (hpos m) β
      have hle1 : ((m : ℝ) + 1) ^ β ≤ ((m : ℝ) + 1) ^ max 0 β :=
        Real.rpow_le_rpow_of_exponent_le (hb1 m) (le_max_right _ _)
      have hle2 : ((m : ℝ) + 1) ^ max 0 β ≤ ((N : ℝ) + 1) ^ max 0 β := by
        apply Real.rpow_le_rpow (hpos m).le _ (le_max_left _ _)
        have : (m : ℝ) ≤ N := by exact_mod_cast hm.le
        linarith
      calc ‖A m‖ = (‖A m‖ / ((m : ℝ) + 1) ^ β) * ((m : ℝ) + 1) ^ β := by
            field_simp
        _ ≤ (‖A m‖ / ((m : ℝ) + 1) ^ β) * ((N : ℝ) + 1) ^ max 0 β :=
            mul_le_mul_of_nonneg_left (hle1.trans hle2) (hnn m)
    calc ∑ m ∈ Finset.range N, ‖A m‖
        ≤ ∑ m ∈ Finset.range N, (‖A m‖ / ((m : ℝ) + 1) ^ β) * ((N : ℝ) + 1) ^ max 0 β :=
          Finset.sum_le_sum hterm
      _ = (∑ m ∈ Finset.range N, ‖A m‖ / ((m : ℝ) + 1) ^ β) * ((N : ℝ) + 1) ^ max 0 β := by
          rw [Finset.sum_mul]
      _ ≤ (∑' m, ‖A m‖ / ((m : ℝ) + 1) ^ β) * ((N : ℝ) + 1) ^ max 0 β :=
          mul_le_mul_of_nonneg_right (hsum.sum_le_tsum _ (fun m _ => hnn m)) hpowN.le
