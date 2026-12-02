import OMAStatements.S_mo_74976
import Mathlib

open OMA.S_mo_74976 MeasureTheory

theorem OMA.mo74976_step_mono (c a : ℝ) (ha : 0 ≤ a) :
    Monotone (fun s : ℝ => if c ≤ s then a else 0) := by
  intro x y hxy
  simp only
  split_ifs with h1 h2 h2
  · exact le_refl _
  · exact absurd (le_trans h1 hxy) h2
  · exact ha
  · exact le_refl _

theorem OMA.mo74976_step (c a t : ℝ) (hc0 : 0 ≤ c) (hct : c ≤ t) (ha : 0 ≤ a) :
    ∫ s in (0 : ℝ)..t, (if c ≤ s then a else 0) = (t - c) * a := by
  have hm := OMA.mo74976_step_mono c a ha
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := c)
    (hm.intervalIntegrable) (hm.intervalIntegrable)]
  have h1 : ∫ s in (0 : ℝ)..c, (if c ≤ s then a else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hc0, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ))
        (fun x hx => if_neg (not_le.mpr hx.2))]
    simp
  have h2 : ∫ s in c..t, (if c ≤ s then a else 0) = (t - c) * a := by
    rw [intervalIntegral.integral_congr (g := fun _ => a)]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le hct] at hx
      exact if_pos hx.1
  rw [h1, h2, zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_74976.main := by
  intro t ht
  set N := ⌊t⌋₊ with hN
  have hH : Monotone (fun s : ℝ => ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (1 : ℝ) / n) := by
    intro x y hxy
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)
    · intro i _ _; positivity
  unfold F f
  rw [intervalIntegral.integral_sub hH.intervalIntegrable intervalIntegral.intervalIntegrable_log', integral_log]
  have hcongr : ∫ s in (0 : ℝ)..t, ∑ n ∈ Finset.Icc 1 ⌊s⌋₊, (1 : ℝ) / n
      = ∫ s in (0 : ℝ)..t, ∑ n ∈ Finset.Icc 1 N, (if (n : ℝ) ≤ s then (1 : ℝ) / n else 0) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp only
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_Icc, Finset.mem_filter]
    have hfl : ⌊s⌋₊ ≤ N := Nat.floor_mono hs.2
    constructor
    · intro h
      have : n ≤ ⌊s⌋₊ := h.2
      refine ⟨⟨h.1, le_trans this hfl⟩, ?_⟩
      exact (Nat.le_floor_iff hs.1).mp this
    · intro h
      exact ⟨h.1.1, (Nat.le_floor_iff hs.1).mpr h.2⟩
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · have : ∀ n ∈ Finset.Icc 1 N,
        ∫ s in (0 : ℝ)..t, (if (n : ℝ) ≤ s then (1 : ℝ) / n else 0) = (t - n) / n := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hnt : (n : ℝ) ≤ t := by
        have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
        exact le_trans this (Nat.floor_le ht)
      rw [OMA.mo74976_step _ _ _ (by positivity) hnt (by positivity)]
      ring
    rw [Finset.sum_congr rfl this]
    simp
    ring
  · intro n _
    exact (OMA.mo74976_step_mono _ _ (by positivity)).intervalIntegrable
