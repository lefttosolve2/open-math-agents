import OMAReductions.R_oeis_a092938_R1_H2_R1
import Mathlib

private def rt (m : ℕ) : ℕ :=
  [8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1].foldl
    (fun r b => if (r + b) * (r + b) ≤ m then r + b else r) 0

private def pr (m : ℕ) : Bool :=
  2 < m && m % 2 != 0 && m < (rt m + 1) * (rt m + 1) &&
    (List.range (rt m / 2)).all fun i => m % (2 * i + 3) != 0

private lemma ps {m : ℕ} (h : pr m = true) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨h2, ho⟩, hm⟩, h⟩ := h
  refine ⟨by omega, fun d hd hs hdvd => ?_⟩
  have := Nat.le_sqrt.1 hs
  have z := Nat.mod_eq_zero_of_dvd hdvd
  by_cases e : d % 2 = 0
  · have := Nat.mod_mod_of_dvd m (Nat.dvd_of_mod_eq_zero e)
    omega
  · have l : d < rt m + 1 := by nlinarith
    have := h ((d - 3) / 2) (by omega)
    rw [show 2 * ((d - 3) / 2) + 3 = d by omega] at this
    exact this z

private abbrev A (j : ℕ) : Prop :=
  ∃ p < 174, pr p = true ∧ p < 6 * j + 5 ∧ pr (2 * (6 * j + 5) - p) = true

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a092938_R1_H2_R1.H1 := by
  have : ∀ a < 40, ∀ i < 100, A (a * 100 + i) := by
    intro a ha
    interval_cases a <;> decide +kernel
  intro q _ hq h6
  obtain ⟨j, rfl⟩ : ∃ j, q = 6 * j + 5 := ⟨q / 6, by omega⟩
  have h := this (j / 100) (by omega) (j % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod'] at h
  obtain ⟨p, -, a, b, c⟩ := h
  exact ⟨p, ps a, b, ps c⟩
