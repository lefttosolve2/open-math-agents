import OMAStatements.S_arxiv_2608_09327
import Mathlib

open OMA.S_arxiv_2608_09327

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327.main := by
  intro d
  have hmargin : ConcaveOn ℝ Set.univ (margin (d := d)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb _
    simp only [margin, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
    have hnorm : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ := by
      calc ‖a • x.1 + b • y.1‖ ≤ ‖a • x.1‖ + ‖b • y.1‖ := norm_add_le _ _
        _ = a * ‖x.1‖ + b * ‖y.1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith
  refine ⟨hmargin, ?_, ?_⟩
  · have hcont0 : Continuous (fun U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => U.1 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp continuous_fst
    have hcontm : Continuous (margin (d := d)) :=
      continuous_snd.sub continuous_fst.norm
    exact (isOpen_Ioi.preimage hcont0).inter (isOpen_Ioi.preimage hcontm)
  · intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hxm⟩
    rcases hy with ⟨hy0, hym⟩
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le ha with ha' | h0
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx0) (mul_nonneg hb hy0.le)
      · rw [← h0, zero_add] at hab
        rw [← h0, hab, zero_mul, zero_add, one_mul]
        exact hy0
    · have hc := hmargin.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      simp only [smul_eq_mul] at hc
      have hpos : 0 < a * margin x + b * margin y := by
        rcases lt_or_eq_of_le ha with ha' | h0
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' hxm) (mul_nonneg hb hym.le)
        · rw [← h0, zero_add] at hab
          rw [← h0, hab, zero_mul, zero_add, one_mul]
          exact hym
      linarith
