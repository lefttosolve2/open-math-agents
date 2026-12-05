import OMAStatements.S_mo_338328
import Mathlib
theorem hq2aux_338328_inv (x y : ℝ) (q1 q2 : ℚ) (hq1 : q1 ≠ 0)
    (h : y⁻¹ = (q1 : ℝ) * x⁻¹ + (q2 : ℝ)) : Irrational x ↔ Irrational y := by
  constructor
  · intro hx
    apply Irrational.of_inv
    rw [h]
    exact (hx.inv.ratCast_mul hq1).add_ratCast q2
  · intro hy
    have h1 := hy.inv
    rw [h] at h1
    exact (Irrational.of_ratCast_mul q1 (Irrational.of_add_ratCast q2 h1)).of_inv

open Filter Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_338328.main := by
  classical
  let f : ℝ → ℝ := fun x => if Irrational x then 0 else 1
  refine ⟨5 / 4, f, f, by norm_num, by norm_num, ⟨fun x _ => rfl, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨hx0, hx1⟩ := hx
    have hx0' : x ≠ 0 := hx0.ne'
    have hm : (1 : ℝ) - x ≠ 0 := by linarith
    have hp : (1 : ℝ) + x ≠ 0 := by linarith
    have e1 : Irrational x ↔ Irrational (5 / 4 * x) := by
      have : (5 / 4 : ℝ) = ((5 / 4 : ℚ) : ℝ) := by norm_num
      rw [this]
      exact ⟨fun h => h.ratCast_mul (by norm_num), fun h => Irrational.of_ratCast_mul _ h⟩
    have e2 : Irrational x ↔ Irrational (5 / 4 * x / (1 - x)) := by
      refine hq2aux_338328_inv x _ (4 / 5) (-4 / 5) (by norm_num) ?_
      push_cast
      field_simp
      ring
    have e3 : Irrational x ↔ Irrational (5 / 4 * x / (1 + x)) := by
      refine hq2aux_338328_inv x _ (4 / 5) (4 / 5) (by norm_num) ?_
      push_cast
      field_simp
    by_cases hi : Irrational x
    · simp only [f]
      rw [if_pos hi, if_pos (e1.1 hi), if_pos (e2.1 hi), if_pos (e3.1 hi)]
      ring
    · simp only [f]
      rw [if_neg hi, if_neg (fun h => hi (e1.2 h)), if_neg (fun h => hi (e2.2 h)),
        if_neg (fun h => hi (e3.2 h))]
      ring
  · rintro ⟨L, hL⟩
    have hev := hL (Metric.ball_mem_nhds L (by norm_num : (0:ℝ) < 1 / 2))
    obtain ⟨ε, hε, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε'
    obtain ⟨r, hr, hr0, hrε⟩ := exists_irrational_btwn hε'
    have h1 := hsub ⟨hq0, hqε⟩
    have h2 := hsub ⟨hr0, hrε⟩
    simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, f] at h1 h2
    rw [if_neg (Rat.not_irrational q)] at h1
    rw [if_pos hr] at h2
    rw [abs_lt] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
