import OMAStatements.S_mo_420260
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420260.main) := by
  intro H
  have hc : Continuous (fun t : ℝ => |(|t|) - 1|) := by fun_prop
  have hpk : OMA.S_mo_420260.StrictPeak (fun t : ℝ => |(|t|) - 1|) 0 := by
    refine ⟨1, one_pos, fun x h1 h2 => ?_⟩
    simp only [sub_zero] at h1 h2
    simp only [abs_zero, zero_sub, abs_neg, abs_one]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hpk2 : OMA.S_mo_420260.StrictPeak (fun t : ℝ => -|(|t|) - 1|) 1 := by
    refine ⟨1, one_pos, fun x h1 h2 => ?_⟩
    simp only [abs_one, sub_self, abs_zero, neg_zero, neg_lt_zero]
    have hx : 0 < x := by
      rcases abs_lt.mp h2 with ⟨h3, _⟩
      linarith
    rw [abs_of_pos hx]
    exact h1
  obtain ⟨η, hη, hH⟩ := H (fun t : ℝ => |(|t|) - 1|) 0 1 (fun _ _ => 0) hc hpk hpk2
    (fun _ => continuous_const) (fun d hd => ⟨1, one_pos, fun _ _ _ _ => by simpa using hd⟩)
    (1/2) (by norm_num)
  obtain ⟨p, hp, hs, -, -⟩ := hH (η/2) (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith)
  have hp1 : |p.1| < 1/2 := by
    have := (Prod.dist_eq (x := p) (y := ((0:ℝ), (1:ℝ)))) ▸ hp
    have h2 := (max_lt_iff.mp this).1
    simpa [Real.dist_eq] using h2
  -- restrict to the first coordinate
  have hl : HasFDerivAt (fun x : ℝ => ((x, p.2) : ℝ × ℝ))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hcomp := hs.comp p.1 hl
  simp only [ContinuousLinearMap.zero_comp] at hcomp
  have hd : HasDerivAt (fun x : ℝ => |(|x|) - 1| + |(|p.2|) - 1| + 0) 0 p.1 := by
    have := hcomp.hasDerivAt
    simpa [OMA.S_mo_420260.Perturbed, Function.comp_def] using this
  have hd2 : HasDerivAt (fun x : ℝ => |x|) 0 p.1 := by
    have h3 := hd.neg.add_const (|(|p.2|) - 1| + 1)
    rw [neg_zero] at h3
    apply h3.congr_of_eventuallyEq
    have : ∀ᶠ x in nhds p.1, |x| < 1 := by
      have : Continuous (fun x : ℝ => |x|) := continuous_abs
      exact this.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [this] with x hx
    have e1 : |(|x|) - 1| = 1 - |x| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    simp only [Pi.neg_apply, e1]
    ring
  rcases lt_trichotomy p.1 0 with h | h | h
  · have h4 : HasDerivAt (fun x : ℝ => |x|) (-1) p.1 := by
      have := (hasDerivAt_id p.1).neg
      apply this.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with x hx
      simp [abs_of_neg hx]
    have := hd2.unique h4
    norm_num at this
  · rw [h] at hd2
    exact not_differentiableAt_abs_zero hd2.differentiableAt
  · have h4 : HasDerivAt (fun x : ℝ => |x|) 1 p.1 := by
      have := (hasDerivAt_id p.1)
      apply this.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with x hx
      simp [abs_of_pos hx]
    have := hd2.unique h4
    norm_num at this
