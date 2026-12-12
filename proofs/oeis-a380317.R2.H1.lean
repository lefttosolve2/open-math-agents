import OMAReductions.R_oeis_a380317_R2

open OMA.S_oeis_a380317 OMA.R_oeis_a380317_R2

theorem long_run_flat {seq : ℕ → ℕ} (valid : HasOwnRunLengths seq)
    {floor bound run : ℕ} (tail : ∀ i ≥ floor, 2 ≤ seq i ∧ seq i ≤ bound)
    (late : floor ≤ run) (long : bound ≤ seq run + 1) :
    firstDifference seq (runStart seq run) = 0 := by
  have start := late.trans (index_le_start valid run)
  have left := tail _ start
  have right := tail (runStart seq run + seq run) (by omega)
  have span := run_value valid run (seq run) le_rfl
  by_contra nonzero
  rcases lt_or_gt_of_ne nonzero with neg | pos
  · have slope : firstDifference seq (runStart seq run) ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left slope (show 0 ≤ (seq run : ℤ) by positivity)
    omega
  · have slope : 1 ≤ firstDifference seq (runStart seq run) := by omega
    have := mul_le_mul_of_nonneg_left slope (show 0 ≤ (seq run : ℤ) by positivity)
    omega

theorem OMA.solution : OMA.R_oeis_a380317_R2.H1 := by
  classical
  intro seq canonical bounded floor
  by_contra! noOne
  let eventual := fun cap : ℕ => ∃ k, ∀ i ≥ k, seq i ≤ cap
  have existsBound : ∃ cap, eventual cap := by
    obtain ⟨cap, h⟩ := bounded
    exact ⟨cap, 0, fun i _ => h i⟩
  let bound := Nat.find existsBound
  obtain ⟨k, upper⟩ : eventual bound := Nat.find_spec existsBound
  let cut := max floor k
  have tail : ∀ i ≥ cut, 2 ≤ seq i ∧ seq i ≤ bound := by
    intro i hi
    have hf := (le_max_left floor k).trans hi
    have hk := (le_max_right floor k).trans hi
    have hp := canonical.1.1 i
    have hn := noOne i hf
    exact ⟨by omega, upper i hk⟩
  have positive : 0 < bound := by have := tail cut le_rfl; omega
  have peak : ∃ i, cut < i ∧ seq i = bound := by
    by_contra! missing
    apply Nat.find_min existsBound (m := bound - 1) (by change bound - 1 < bound; omega)
    refine ⟨cut + 1, ?_⟩
    intro i hi
    have h := tail i (by omega)
    have ne := missing i (by omega)
    omega
  obtain ⟨i, late, atPeak⟩ := peak
  obtain ⟨run, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  change seq (run + 1) = bound at atPeak
  have rise := (canonical_unit_rises canonical).2 run
  have prev := long_run_flat canonical.1 tail (run := run) (by omega) (by omega)
  have curr := long_run_flat canonical.1 tail (run := run + 1) (by omega) (by omega)
  exact (canonical.1.2 run).2 (curr.trans prev.symm)
