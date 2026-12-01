import OMAStatements.S_mo_179128
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_179128.main := by
  rintro ⟨K, hK, h₀, v, hcomp, hnorm, hvq, hultra, -, hprod⟩
  have hex : ∀ n : ℕ, ∃ r : ℚ, Real.sqrt 2 < r ∧ (r : ℝ) < Real.sqrt 2 + 1 / ((n : ℝ) + 1) := by
    intro n
    exact exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose q hq1 hq2 using hex
  have hqt : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (Real.sqrt 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hq1 n).le) (fun n => (hq2 n).le)
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using tendsto_const_nhds.add this
  have hdist : ∀ a c : ℚ, dist (a : K) (c : K) = dist (a : ℝ) (c : ℝ) := by
    intro a c
    rw [dist_eq_norm, dist_eq_norm, ← Rat.cast_sub, ← Rat.cast_sub, hnorm]
  have hcs : CauchySeq (fun n => (q n : K)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hqt.cauchySeq ε hε
    exact ⟨N, fun n hn => by rw [hdist]; exact hN n hn⟩
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcs
  have hb2 : b ^ 2 = 2 := by
    have t1 : Tendsto (fun n => ‖(q n : K) ^ 2 - 2‖) atTop (𝓝 ‖b ^ 2 - 2‖) :=
      ((hb.pow 2).sub_const 2).norm
    have e1 : ∀ n, ‖(q n : K) ^ 2 - 2‖ = |(q n : ℝ) ^ 2 - 2| := by
      intro n
      have := hnorm (q n ^ 2 - 2)
      push_cast at this
      rw [this, Real.norm_eq_abs]
    have t2 : Tendsto (fun n => |(q n : ℝ) ^ 2 - 2|) atTop (𝓝 |Real.sqrt 2 ^ 2 - 2|) :=
      ((hqt.pow 2).sub_const 2).abs
    have := tendsto_nhds_unique (t1.congr e1) t2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sub_self, abs_zero, norm_eq_zero,
      sub_eq_zero] at this
    exact this
  have hb1 : ‖1 + b‖ = 1 + Real.sqrt 2 := by
    have t1 : Tendsto (fun n => ‖1 + (q n : K)‖) atTop (𝓝 ‖1 + b‖) :=
      (hb.const_add 1).norm
    have e1 : ∀ n, ‖1 + (q n : K)‖ = |1 + (q n : ℝ)| := by
      intro n
      have := hnorm (1 + q n)
      push_cast at this
      rw [this, Real.norm_eq_abs]
    have t2 : Tendsto (fun n => |1 + (q n : ℝ)|) atTop (𝓝 |1 + Real.sqrt 2|) :=
      (hqt.const_add 1).abs
    have := tendsto_nhds_unique (t1.congr e1) t2
    rw [this, abs_of_pos (by positivity)]
  have hv : ∀ p, v p (1 + b) = 1 := by
    intro p
    haveI : Fact (Nat.Prime p.val) := ⟨p.property⟩
    have hv2 : v p 2 ≤ 1 := by
      have h := hvq p 2
      push_cast at h
      rw [h]
      have := Padic.norm_int_le_one (p := p.val) 2
      simpa using this
    have hvb : v p b ≤ 1 := by
      have h : v p b ^ 2 = v p 2 := by rw [← map_pow, hb2]
      have h0 : 0 ≤ v p b := by positivity
      nlinarith
    have hm : v p (1 + b) * v p (1 - b) = 1 := by
      rw [← map_mul]
      have : (1 + b) * (1 - b) = -1 := by
        have : (1 + b) * (1 - b) = 1 - b ^ 2 := by ring
        rw [this, hb2]; norm_num
      rw [this, map_neg_eq_map, map_one]
    have hl1 : v p (1 + b) ≤ 1 := (hultra p 1 b).trans (max_le (by simp) hvb)
    have hl2 : v p (1 - b) ≤ 1 := by
      have := hultra p 1 (-b)
      rw [map_neg_eq_map, ← sub_eq_add_neg] at this
      exact this.trans (max_le (by simp) hvb)
    have n1 : 0 ≤ v p (1 + b) := by positivity
    have n2 : 0 ≤ v p (1 - b) := by positivity
    nlinarith
  have hne : (1 + b) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hb1
    have := Real.sqrt_nonneg 2
    linarith
  have hP := hprod (1 + b) hne
  have hfun : (fun p => v p (1 + b)) = fun _ => 1 := funext hv
  rw [hfun] at hP
  have := hP.unique hasProd_one
  rw [hb1] at this
  have hs : 0 < Real.sqrt 2 := by positivity
  have : (1 + Real.sqrt 2) = 1 := by
    have h' := congrArg (·⁻¹) this
    simpa using h'
  linarith
