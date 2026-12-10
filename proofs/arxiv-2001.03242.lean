import OMAStatements.S_arxiv_2001_03242
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_03242.main := by
  intro ι _ e φ he hφ hsum
  classical
  have hnz : OMA.S_arxiv_2001_03242.nonzeroClasses φ = Finset.univ.filter (fun i => φ i ≠ 0) := by
    unfold OMA.S_arxiv_2001_03242.nonzeroClasses; congr
  rw [hnz]
  obtain ⟨i0, hi0⟩ : ∃ i, φ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (funext h)
  have hpos : 0 < ‖φ‖ := norm_pos_iff.2 hφ
  apply max_le
  · by_contra hc
    push Not at hc
    have hc1 : (Finset.univ.filter (fun i => φ i ≠ 0)).card ≤ 1 := by
      have : ((Finset.univ.filter (fun i => φ i ≠ 0)).card : ℝ) < 2 := hc
      exact_mod_cast (show (Finset.univ.filter (fun i => φ i ≠ 0)).card < 2 by exact_mod_cast this)
        |> Nat.lt_succ_iff.1
    have hmem : i0 ∈ Finset.univ.filter (fun i => φ i ≠ 0) := by simp [hi0]
    have hother : ∀ j, j ≠ i0 → φ j = 0 := by
      intro j hj
      by_contra hj'
      have hmj : j ∈ Finset.univ.filter (fun i => φ i ≠ 0) := by simp [hj']
      exact hj (Finset.card_le_one.1 hc1 j hmj i0 hmem)
    rw [Finset.sum_eq_single i0 (fun j _ hj => by rw [hother j hj, zero_div])
      (fun h => absurd (Finset.mem_univ i0) h)] at hsum
    have he0 : (e i0 : ℂ) ≠ 0 := by exact_mod_cast (he i0).ne'
    exact hi0 (by simpa [he0] using hsum)
  · rw [div_le_iff₀ (by positivity)]
    calc ∑ i, ‖φ i‖ ^ 2 / (e i : ℝ)
        = ∑ i ∈ Finset.univ.filter (fun i => φ i ≠ 0), ‖φ i‖ ^ 2 / (e i : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          split_ifs with h
          · rfl
          · push Not at h; simp [h]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => φ i ≠ 0), ‖φ‖ ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have h1 : (1 : ℝ) ≤ e i := by exact_mod_cast he i
          have h2 : ‖φ i‖ ^ 2 ≤ ‖φ‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm φ i) 2
          calc ‖φ i‖ ^ 2 / (e i : ℝ) ≤ ‖φ i‖ ^ 2 := div_le_self (by positivity) h1
            _ ≤ ‖φ‖ ^ 2 := h2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
