import OMAStatements.S_mo_457345
import Mathlib

open Set
open scoped NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457345.main) := by
  rintro ⟨C, hC⟩
  let k : ℝ := max 1 (Real.log ((C : ℝ) + 2))
  have hk_ge_one : (1 : ℝ) ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk_ge_one
  have hk_exp_ge : (C : ℝ) + 2 ≤ Real.exp k := by
    have hlog : Real.log ((C : ℝ) + 2) ≤ k := le_max_right _ _
    have hpos2 : (0 : ℝ) < (C : ℝ) + 2 := by positivity
    calc (C : ℝ) + 2 = Real.exp (Real.log ((C : ℝ) + 2)) := (Real.exp_log hpos2).symm
      _ ≤ Real.exp k := Real.exp_le_exp.mpr hlog
  let x0 : ℝ := Real.exp (-(2 * k)) / k
  have hx0_pos : 0 < x0 := div_pos (Real.exp_pos _) hk_pos
  let F : ℝ × ℝ → ℝ := fun p => p.2 * Real.exp (k * p.1)
  have hFlow : OMA.S_mo_457345.RegularFlow F := by
    refine ⟨?_, ?_, fun x => k * x, ?_, ?_⟩
    · intro x
      simp [F]
    · intro s t x
      simp only [F]
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    · exact contDiff_const.mul contDiff_id
    · intro t x
      have hd1 : HasDerivAt (fun r : ℝ => k * r) k t := by
        simpa using (hasDerivAt_id t).const_mul k
      have hd2 : HasDerivAt (fun r : ℝ => Real.exp (k * r)) (Real.exp (k * t) * k) t :=
        hd1.exp
      have hd3 : HasDerivAt (fun r : ℝ => x * Real.exp (k * r)) (x * (Real.exp (k * t) * k)) t :=
        hd2.const_mul x
      exact hd3.congr_deriv (by dsimp only [F]; ring)
  have hexp_lip : ∀ a b : ℝ, a ≤ b → b ≤ 2 →
      x0 * (Real.exp (k * b) - Real.exp (k * a)) ≤ b - a := by
    intro a b hab hb2
    have h1 : 1 - Real.exp (-(k * (b - a))) ≤ k * (b - a) := by
      have h := Real.add_one_le_exp (-(k * (b - a)))
      linarith
    have h2 : Real.exp (k * b) - Real.exp (k * a) =
        Real.exp (k * b) * (1 - Real.exp (-(k * (b - a)))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    have h3 : Real.exp (k * b) * (1 - Real.exp (-(k * (b - a)))) ≤
        Real.exp (k * b) * (k * (b - a)) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have h4 : Real.exp (k * b) ≤ Real.exp (2 * k) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h5 : Real.exp (k * b) * (k * (b - a)) ≤ Real.exp (2 * k) * (k * (b - a)) :=
      mul_le_mul_of_nonneg_right h4 (mul_nonneg hk_pos.le (sub_nonneg.mpr hab))
    have h6 : x0 * (Real.exp (2 * k) * (k * (b - a))) = b - a := by
      dsimp only [x0]
      have hexp_inv : Real.exp (-(2 * k)) * Real.exp (2 * k) = 1 := by
        rw [← Real.exp_add]
        simp
      calc Real.exp (-(2 * k)) / k * (Real.exp (2 * k) * (k * (b - a)))
          = (Real.exp (-(2 * k)) * Real.exp (2 * k)) * (k / k) * (b - a) := by ring
        _ = 1 * 1 * (b - a) := by rw [hexp_inv, div_self (ne_of_gt hk_pos)]
        _ = b - a := by ring
    calc x0 * (Real.exp (k * b) - Real.exp (k * a))
        = x0 * (Real.exp (k * b) * (1 - Real.exp (-(k * (b - a))))) := by rw [h2]
      _ ≤ x0 * (Real.exp (2 * k) * (k * (b - a))) :=
          mul_le_mul_of_nonneg_left (h3.trans h5) hx0_pos.le
      _ = b - a := h6
  have hLipF : LipschitzOnWith (1 : ℝ≥0) F (Icc (0 : ℝ) 2 ×ˢ ({x0} : Set ℝ)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro ⟨t1, y1⟩ ⟨ht1, hy1⟩ ⟨t2, y2⟩ ⟨ht2, hy2⟩
    simp only [mem_singleton_iff] at hy1 hy2
    subst hy1; subst hy2
    simp only [NNReal.coe_one, one_mul, F]
    have hdist_le : |t1 - t2| ≤ dist (t1, x0) (t2, x0) := by
      rw [Prod.dist_eq, Real.dist_eq]
      exact le_max_left _ _
    refine le_trans ?_ hdist_le
    rw [Real.dist_eq, ← mul_sub]
    rcases le_total t1 t2 with hle | hle
    · have hsub : 0 ≤ Real.exp (k * t2) - Real.exp (k * t1) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hk_pos.le))
      have hnonpos : x0 * (Real.exp (k * t1) - Real.exp (k * t2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hx0_pos.le (by linarith)
      rw [abs_of_nonpos hnonpos, abs_of_nonpos (sub_nonpos.mpr hle)]
      have hneg : -(x0 * (Real.exp (k * t1) - Real.exp (k * t2))) =
          x0 * (Real.exp (k * t2) - Real.exp (k * t1)) := by ring
      rw [hneg]
      have hneg2 : -(t1 - t2) = t2 - t1 := by ring
      rw [hneg2]
      exact hexp_lip t1 t2 hle ht2.2
    · have hsub : 0 ≤ Real.exp (k * t1) - Real.exp (k * t2) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hk_pos.le))
      rw [abs_of_nonneg (mul_nonneg hx0_pos.le hsub), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hexp_lip t2 t1 hle ht1.2
  obtain ⟨G, hEq, hSemi, hLipG⟩ :=
    hC ℝ 2 ({x0} : Set ℝ) 1 F (by norm_num) hFlow hLipF
  have hG0 : G (0, x0) = x0 := by
    have h := hEq (show (0, x0) ∈ Icc (0 : ℝ) 2 ×ˢ ({x0} : Set ℝ) by
      exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩)
    simpa [F] using h
  have hG1 : G (1, x0) = x0 * Real.exp k := by
    have h := hEq (show (1, x0) ∈ Icc (0 : ℝ) 2 ×ˢ ({x0} : Set ℝ) by
      exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩)
    simpa [F] using h
  have hG2 : G (2, x0) = x0 * Real.exp (2 * k) := by
    have h := hEq (show (2, x0) ∈ Icc (0 : ℝ) 2 ×ˢ ({x0} : Set ℝ) by
      exact ⟨⟨by norm_num, by norm_num⟩, rfl⟩)
    simpa [F, mul_comm] using h
  have hGG1 : G (1, G (1, x0)) = x0 * Real.exp (2 * k) := by
    have h := hSemi.2 1 1 (by norm_num) (by norm_num) (by norm_num) x0
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h
    rw [← h, hG2]
  have hGG0 : G (1, G (0, x0)) = x0 * Real.exp k := by
    rw [hG0, hG1]
  have hmem1 : (1, G (1, x0)) ∈ Icc (0 : ℝ) 2 ×ˢ (univ : Set ℝ) :=
    ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have hmem0 : (1, G (0, x0)) ∈ Icc (0 : ℝ) 2 ×ˢ (univ : Set ℝ) :=
    ⟨⟨by norm_num, by norm_num⟩, trivial⟩
  have hbound := (lipschitzOnWith_iff_dist_le_mul.mp hLipG) _ hmem1 _ hmem0
  rw [hGG1, hGG0, hG1, hG0, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hbound
  simp only [NNReal.coe_mul, NNReal.coe_one, mul_one, Real.dist_eq] at hbound
  have hexp_gt_one : (1 : ℝ) < Real.exp k := by
    have h := Real.add_one_le_exp k
    linarith
  have hexp_sub_pos : 0 < Real.exp k - 1 := sub_pos.mpr hexp_gt_one
  have hlhs : |x0 * Real.exp (2 * k) - x0 * Real.exp k| =
      x0 * Real.exp k * (Real.exp k - 1) := by
    have heq : x0 * Real.exp (2 * k) - x0 * Real.exp k =
        x0 * Real.exp k * (Real.exp k - 1) := by
      have h2k : Real.exp (2 * k) = Real.exp k * Real.exp k := by
        rw [← Real.exp_add]; ring_nf
      rw [h2k]; ring
    rw [heq, abs_of_pos (by positivity)]
  have hrhs : |x0 * Real.exp k - x0| = x0 * (Real.exp k - 1) := by
    have heq : x0 * Real.exp k - x0 = x0 * (Real.exp k - 1) := by ring
    rw [heq, abs_of_pos (by positivity)]
  rw [hlhs, hrhs] at hbound
  have hfactor_pos : 0 < x0 * (Real.exp k - 1) := mul_pos hx0_pos hexp_sub_pos
  have hfinal : Real.exp k ≤ (C : ℝ) := by
    nlinarith
  linarith
