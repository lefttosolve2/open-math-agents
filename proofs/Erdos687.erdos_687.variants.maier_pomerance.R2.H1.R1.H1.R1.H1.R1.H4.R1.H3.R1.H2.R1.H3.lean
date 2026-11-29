import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! # Convergence of the two radial integrals under compact cutoffs -/
-- Credit: @carterleffen

open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro v hv hdec
  obtain ⟨C,c,hC,hc,henv⟩ := hdec
  let χ (n : ℕ) (r : ℝ) := max 0 (min 1 ((n:ℝ)+1-r))
  have one (a : ℝ) (ha : 2 ≤ a) (P : ℝ → ℝ) (hP : Continuous P)
      (hPb : ∀ r ≥ a, |P r| ≤ r^2) (i : Bool) :
      Tendsto (fun n : ℕ => ∫ r in Ioi a, P r*(χ n r*v i r)) atTop (𝓝 (∫ r in Ioi a,P r*v i r)) := by
    have hχ (n : ℕ) : Continuous (χ n) := by dsimp [χ]; fun_prop
    have hι : Ioi a ⊆ Ici (2:ℝ) := fun r hr => ha.trans (le_of_lt hr)
    have hpos : Ioi a ⊆ Ioi (0:ℝ) := fun r hr => lt_of_lt_of_le (by norm_num) (ha.trans (le_of_lt hr))
    have hdom : IntegrableOn (fun r : ℝ => r^2*exp (-c*r)) (Ioi 0) := by
      simpa only [Real.rpow_one, Real.rpow_two,neg_mul] using
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (2:ℝ)) (p := (1:ℝ)) (b := c) (by norm_num) one_pos hc)
    have hfull := (hdom.mono_set hpos).const_mul C
    refine tendsto_integral_of_dominated_convergence (fun r : ℝ => C*(r^2*exp (-c*r))) ?_ hfull ?_ ?_
    · intro n
      exact (hP.continuousOn.mul ((hχ n).continuousOn.mul ((hv i).mono hι))).aestronglyMeasurable measurableSet_Ioi
    · intro n
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with r hr
      have hr' : a ≤ r := le_of_lt hr
      have hχa : |χ n r| ≤ 1 := by
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc
        _ ≤ r^2*(1*(C*exp (-c*r))) :=
          mul_le_mul (hPb r hr') (mul_le_mul hχa (henv r (ha.trans hr') i) (abs_nonneg _) zero_le_one)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
        _ = _ := by ring
    · apply ae_of_all
      intro r
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈r⌉₊] with n hn
      have hnr : r ≤ (n:ℝ) := (Nat.le_ceil r).trans (by exact_mod_cast hn)
      have he : χ n r = 1 := by
        dsimp [χ]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      simp [he]
  have he := one 4 (by norm_num) (fun r => r*(r/2-2)) (by fun_prop) (by
    intro r h
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith [sq_nonneg r]) false
  have ho := one 2 le_rfl (fun r => r^2/2-2*r+2) (by fun_prop) (by
    intro r h
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (r-2)])]
    nlinarith [sq_nonneg r]) true
  exact he.sub ho
