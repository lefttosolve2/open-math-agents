import OMAStatements.S_mo_501362
import Mathlib.Tactic.Ring

open MeasureTheory Real OMA.S_mo_501362

theorem OMA.solution : type_of% @OMA.S_mo_501362.main := by
  classical
  intro Y _ μ w mw hw
  have ms : Measurable (fun y => √(w y)) := continuous_sqrt.measurable.comp mw
  constructor
  · intro u v
    constructor
    · intro h
      let f := fun y => √(w y) * u y
      have hf : MemLp f 2 μ := by
        apply ((Lp.memLp u).norm.add (Lp.memLp v).norm).mono'
          (ms.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
        filter_upwards [h] with y hy
        change ‖√(w y) * u y‖ ≤ ‖u y‖ + ‖v y‖
        rw [hy, norm_mul, norm_mul, Real.norm_of_nonneg (hw y),
          Real.norm_of_nonneg (sqrt_nonneg _)]
        have le : √(w y) ≤ 1 + w y := by nlinarith [sq_sqrt (hw y),sq_nonneg (√(w y)-1)]
        exact (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans_eq (by ring)
      refine ⟨hf.toLp f,hf.coeFn_toLp,?_⟩
      filter_upwards [hf.coeFn_toLp,h] with y he hy
      rw [he,hy]
      unfold f
      rw [← mul_assoc, ← sq, sq_sqrt (hw y)]
    · rintro ⟨z,hz,hv⟩
      filter_upwards [hz,hv] with y h k
      rw [k,h,← mul_assoc,← sq,sq_sqrt (hw y)]
  · have existsP (t : ℝ) (ht : 0 ≤ t) (u : Lp ℝ 2 μ) :
        ∃ v, Graph (fun y => exp (-t*√(w y))) u v ∧ ‖v‖ ≤ ‖u‖ := by
      let f := fun y => exp (-t*√(w y)) * u y
      have le : ∀ᵐ y ∂μ, ‖f y‖ ≤ ‖u y‖ := by
        filter_upwards with y
        unfold f
        rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sqrt_nonneg _)))
      have hm : Measurable (fun y => exp (-t*√(w y))) :=
        continuous_exp.measurable.comp (measurable_const.mul ms)
      have hf : MemLp f 2 μ := (Lp.memLp u).of_le
        (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) le
      refine ⟨hf.toLp f,hf.coeFn_toLp,Lp.norm_le_norm_of_ae_le ?_⟩
      filter_upwards [hf.coeFn_toLp,le] with y he hy
      rwa [he]
    choose p hp using existsP
    let P := fun t u => if h : 0 ≤ t then p t h u else u
    have sol (t) (ht : 0 ≤ t) (u) :
        Graph (fun y => exp (-t*√(w y))) u (P t u) ∧ ‖P t u‖ ≤ ‖u‖ := by
      simpa only [P, dif_pos ht] using hp t ht u
    refine ⟨P,?_,sol,?_⟩
    · intro u
      apply Lp.ext
      filter_upwards [(sol 0 le_rfl u).1] with y he
      simpa using he
    · intro s hs t ht u
      apply Lp.ext
      filter_upwards [(sol (s+t) (add_nonneg hs ht) u).1,(sol s hs (P t u)).1,
        (sol t ht u).1] with y ha hb hc
      rw [ha,hb,hc,show -(s+t)*√(w y) = -s*√(w y) + -t*√(w y) by ring,
        exp_add, mul_assoc]
