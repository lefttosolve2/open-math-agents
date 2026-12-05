import OMAStatements.S_mo_338328
import Mathlib

open Filter Set Topology

lemma OMA.aux_mem (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1/2) :
    ((5/4 : ℝ) * x ∈ Set.range ((↑) : ℚ → ℝ) ↔ x ∈ Set.range ((↑) : ℚ → ℝ)) ∧
    ((5/4 : ℝ) * x / (1 - x) ∈ Set.range ((↑) : ℚ → ℝ) ↔ x ∈ Set.range ((↑) : ℚ → ℝ)) ∧
    ((5/4 : ℝ) * x / (1 + x) ∈ Set.range ((↑) : ℚ → ℝ) ↔ x ∈ Set.range ((↑) : ℚ → ℝ)) := by
  have h1 : (0:ℝ) < 1 - x := by linarith
  have h2 : (0:ℝ) < 1 + x := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq⟩
    refine ⟨q * (4/5), ?_⟩
    push_cast
    linarith
  · rintro ⟨q, hq⟩
    refine ⟨5/4 * q, ?_⟩
    push_cast
    rw [hq]
  · rintro ⟨q, hq⟩
    have hq' : (q:ℝ) * (1 - x) = 5/4 * x := by rw [hq]; field_simp
    have hqpos : (0:ℝ) < q := by rw [hq]; exact div_pos (mul_pos (by norm_num) hx0) h1
    refine ⟨q / (5/4 + q), ?_⟩
    push_cast
    rw [div_eq_iff (by linarith)]
    linear_combination hq'
  · rintro ⟨q, hq⟩
    refine ⟨5/4 * q / (1 - q), ?_⟩
    push_cast
    rw [hq]
  · rintro ⟨q, hq⟩
    have hq' : (q:ℝ) * (1 + x) = 5/4 * x := by rw [hq]; field_simp
    have hne : (5/4 : ℝ) - q ≠ 0 := by
      intro h
      have h3 : (q:ℝ) = 5/4 := by linarith
      rw [h3] at hq'
      linarith
    refine ⟨q / (5/4 - q), ?_⟩
    push_cast
    rw [div_eq_iff hne]
    linear_combination hq'
  · rintro ⟨q, hq⟩
    refine ⟨5/4 * q / (1 + q), ?_⟩
    push_cast
    rw [hq]

theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  refine ⟨5/4, Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ => 1),
    Set.indicator (Set.range ((↑) : ℚ → ℝ)) (fun _ => 1), by norm_num, by norm_num,
    ⟨fun x _ => rfl, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨h1, h2, h3⟩ := OMA.aux_mem x hx.1 hx.2
    by_cases hq : x ∈ Set.range ((↑) : ℚ → ℝ)
    · simp only [Set.indicator_of_mem hq, Set.indicator_of_mem (h1.2 hq),
        Set.indicator_of_mem (h2.2 hq), Set.indicator_of_mem (h3.2 hq)]
      ring
    · simp only [Set.indicator_of_notMem hq, Set.indicator_of_notMem (fun h => hq (h1.1 h)),
        Set.indicator_of_notMem (fun h => hq (h2.1 h)),
        Set.indicator_of_notMem (fun h => hq (h3.1 h))]
      ring
  · rintro ⟨L, hL⟩
    rw [Metric.tendsto_nhdsWithin_nhds] at hL
    obtain ⟨δ, hδ, h⟩ := hL (1/2) (by norm_num)
    obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
    obtain ⟨r, hr, hr0, hrδ⟩ := exists_irrational_btwn hδ
    have e1 := h (show (q:ℝ) ∈ Ioi 0 from hq0)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hq0]; exact hqδ)
    have e2 := h (show r ∈ Ioi 0 from hr0)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrδ)
    rw [Set.indicator_of_mem (Set.mem_range_self q), Real.dist_eq, abs_lt] at e1
    rw [Set.indicator_of_notMem hr, Real.dist_eq, abs_lt] at e2
    linarith [e1.1, e1.2, e2.1, e2.2]
