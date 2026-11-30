import OMAStatements.S_mo_447167
import Mathlib

namespace OMA.P447167

open OMA.S_mo_447167

theorem line_cubic (c : Fin 10 → ℝ) (p v : ℝ × ℝ) :
    ∃ A B C D : ℝ, ∀ t : ℝ, cubic c (p + t • v) = A * t ^ 3 + B * t ^ 2 + C * t + D := by
  let g : ℝ → ℝ := fun t => cubic c (p + t • v)
  refine ⟨((g 2 - 4 * ((g 1 + g (-1)) / 2 - g 0) - g 0) - 2 * ((g 1 - g (-1)) / 2)) / 6,
    (g 1 + g (-1)) / 2 - g 0,
    (g 1 - g (-1)) / 2 - ((g 2 - 4 * ((g 1 + g (-1)) / 2 - g 0) - g 0)
      - 2 * ((g 1 - g (-1)) / 2)) / 6,
    g 0, ?_⟩
  intro t
  simp only [g, cubic, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem hd (A B C D x : ℝ) :
    HasDerivAt (fun t : ℝ => A * t ^ 3 + B * t ^ 2 + C * t + D)
      (3 * A * x ^ 2 + 2 * B * x + C) x := by
  have h := ((((hasDerivAt_pow 3 x).const_mul A).add ((hasDerivAt_pow 2 x).const_mul B)).add
    ((hasDerivAt_id' x).const_mul C)).add_const D
  refine h.congr_deriv ?_
  all_goals (try norm_num)
  all_goals (try ring)

theorem no_two (A B C D : ℝ)
    (h0 : ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ →
      A * 0 ^ 3 + B * 0 ^ 2 + C * 0 + D < A * t ^ 3 + B * t ^ 2 + C * t + D)
    (h1 : ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ →
      A * 1 ^ 3 + B * 1 ^ 2 + C * 1 + D < A * (1 + s) ^ 3 + B * (1 + s) ^ 2 + C * (1 + s) + D) :
    False := by
  obtain ⟨δ0, hδ0, H0⟩ := h0
  obtain ⟨δ1, hδ1, H1⟩ := h1
  set h : ℝ → ℝ := fun t => A * t ^ 3 + B * t ^ 2 + C * t + D with hh
  have m0 : IsLocalMin h 0 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨δ0, hδ0, fun t ht => ?_⟩
    by_cases ht0 : t = 0
    · rw [ht0]
    · have := H0 t ht0 (by simpa [Real.dist_eq] using ht)
      exact this.le
  have m1 : IsLocalMin h 1 := by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨δ1, hδ1, fun t ht => ?_⟩
    by_cases ht0 : t - 1 = 0
    · have : t = 1 := by linarith
      rw [this]
    · have := H1 (t - 1) ht0 (by simpa [Real.dist_eq] using ht)
      have e : 1 + (t - 1) = t := by ring
      rw [e] at this
      exact this.le
  have d0 := m0.hasDerivAt_eq_zero (hd A B C D 0)
  have d1 := m1.hasDerivAt_eq_zero (hd A B C D 1)
  have hC : C = 0 := by simpa using d0
  have hB : B = -3 * A / 2 := by
    rw [hC] at d1
    linarith
  rcases lt_trichotomy A 0 with hA | hA | hA
  · set s : ℝ := min (δ1 / 2) 1 with hs
    have hs0 : 0 < s := lt_min (by linarith) one_pos
    have hs1 : s < δ1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have H := H1 s (ne_of_gt hs0) (by rw [abs_of_pos hs0]; exact hs1)
    have key : A * (1 + s) ^ 3 + B * (1 + s) ^ 2 + C * (1 + s) + D
        - (A * 1 ^ 3 + B * 1 ^ 2 + C * 1 + D) = A * (s ^ 2 * (s + 3 / 2)) := by
      rw [hC, hB]
      ring
    have hpos : 0 < s ^ 2 * (s + 3 / 2) := by positivity
    have : A * (s ^ 2 * (s + 3 / 2)) < 0 := mul_neg_of_neg_of_pos hA hpos
    linarith
  · have H := H0 (δ0 / 2) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
    rw [hC, hB, hA] at H
    simp at H
  · set t : ℝ := min (δ0 / 2) 1 with ht
    have ht0 : 0 < t := lt_min (by linarith) one_pos
    have ht1 : t < δ0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht2 : t ≤ 1 := min_le_right _ _
    have H := H0 t (ne_of_gt ht0) (by rw [abs_of_pos ht0]; exact ht1)
    have key : A * t ^ 3 + B * t ^ 2 + C * t + D - (A * 0 ^ 3 + B * 0 ^ 2 + C * 0 + D)
        = A * (t ^ 2 * (t - 3 / 2)) := by
      rw [hC, hB]
      ring
    have hneg : t ^ 2 * (t - 3 / 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have : A * (t ^ 2 * (t - 3 / 2)) < 0 := mul_neg_of_pos_of_neg hA hneg
    linarith

end OMA.P447167

theorem OMA.solution : type_of% @OMA.S_mo_447167.main := by
  intro c p q hp hq
  by_contra hne
  set v : ℝ × ℝ := q - p with hv
  have hv0 : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  obtain ⟨A, B, C, D, hl⟩ := OMA.P447167.line_cubic c p v
  obtain ⟨ε, hε, Hp⟩ := hp
  obtain ⟨ε', hε', Hq⟩ := hq
  apply OMA.P447167.no_two A B C D
  · refine ⟨ε / ‖v‖, div_pos hε hnv, fun t ht0 ht => ?_⟩
    rw [← hl 0, ← hl t]
    have e0 : p + (0 : ℝ) • v = p := by simp
    rw [e0]
    apply Hp
    · intro h
      have : t • v = 0 := by
        have h' := congrArg (fun z => z - p) h
        simpa using h'
      rcases smul_eq_zero.mp this with h1 | h1
      · exact ht0 h1
      · exact hv0 h1
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      rw [lt_div_iff₀ hnv] at ht
      exact ht
  · refine ⟨ε' / ‖v‖, div_pos hε' hnv, fun s hs0 hs => ?_⟩
    rw [← hl 1, ← hl (1 + s)]
    have e1 : p + (1 : ℝ) • v = q := by
      rw [one_smul, hv]
      abel
    have e2 : p + (1 + s) • v = q + s • v := by
      rw [add_smul, one_smul, hv]
      abel
    rw [e1, e2]
    apply Hq
    · intro h
      have : s • v = 0 := by
        have h' := congrArg (fun z => z - q) h
        simpa using h'
      rcases smul_eq_zero.mp this with h1 | h1
      · exact hs0 h1
      · exact hv0 h1
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      rw [lt_div_iff₀ hnv] at hs
      exact hs
