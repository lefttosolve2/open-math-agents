import OMAStatements.S_arxiv_2407_18678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_18678.main := by
  intro a r ha hr
  let t : ℤ := 8 * a - 1
  have ht : 1 < t := by dsimp [t]; omega
  have ha' : 0 < 4 * a - 1 := by omega
  have hr' : (4 * a - 1) * t ^ 2 ≤ 4 * r := hr
  have hr0 : 0 < r := by
    have hp : 0 < (4 * a - 1) * t ^ 2 := mul_pos ha' (by positivity)
    omega
  have hex : ∃ s : ℕ, r < a * (s : ℤ) ^ 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℤ) r)
    have hnr := (le_max_right (1 : ℤ) r).trans_lt hn
    have hn1 := (le_max_left (1 : ℤ) r).trans_lt hn
    refine ⟨n, hnr.trans_le ?_⟩
    have ha1 : 0 ≤ a - 1 := by omega
    have hn0 : 0 ≤ (n : ℤ) := by positivity
    nlinarith [mul_nonneg ha1 (sq_nonneg (n : ℤ)),
      mul_nonneg hn0 (show 0 ≤ (n : ℤ) - 1 by omega)]
  let s := Nat.find hex
  have hs : r < a * (s : ℤ) ^ 2 := Nat.find_spec hex
  have hs0 : 0 < s := by
    by_contra! h
    have h' : s = 0 := by omega
    simp [h'] at hs
    omega
  have hst : t ≤ (s : ℤ) := by
    by_contra! hn
    have hsle : (s : ℤ) ≤ t - 1 := by omega
    have hsq : (s : ℤ) ^ 2 ≤ (t - 1) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by omega)).mpr hsle
    have hcmp := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * a by omega)
    have hdiff : 4 * a * (t - 1) ^ 2 - (4 * a - 1) * t ^ 2 = 1 - 4 * a := by
      dsimp [t]
      ring
    nlinarith
  have hu : 4 * (s : ℤ) ^ 2 * a - 4 ≥ 4 * r := by
    have hle : r + 1 ≤ a * (s : ℤ) ^ 2 := by omega
    nlinarith
  refine ⟨s, hs0, hu, ?_⟩
  rw [show 4 * (s : ℤ) ^ 2 * a - (s : ℤ) ^ 2 = (4 * a - 1) * (s : ℤ) ^ 2 by ring]
  rcases eq_or_lt_of_le hst with h | h
  · simpa [← h] using hr'
  · have hn := Nat.find_min hex (m := s - 1) (by omega)
    change ¬ r < a * ((s - 1 : ℕ) : ℤ) ^ 2 at hn
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at hn
    have hdiff : 4 * a * ((s : ℤ) - 1) ^ 2 - (4 * a - 1) * (s : ℤ) ^ 2 =
        (s : ℤ) * ((s : ℤ) - 8 * a) + 4 * a := by ring
    have hp := mul_nonneg (by positivity : 0 ≤ (s : ℤ))
      (show 0 ≤ (s : ℤ) - 8 * a by dsimp [t] at h; omega)
    nlinarith
