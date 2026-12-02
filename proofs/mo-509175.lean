import OMAStatements.S_mo_509175
import Mathlib
open Set OMA.S_mo_509175

theorem OMA.solution : type_of% @OMA.S_mo_509175.main := by
  intro k hc
  letI : TopologicalSpace (chartDomain (k+2)) := TopologicalSpace.induced Subtype.val inferInstance
  letI : TopologicalSpace (Junction (k+2)) := enlarged _
  let t (r : ℝ) := min |r| (1/2)
  let v (r : ℝ) : Fin (k+2+1) → ℝ := Fin.cons (1-t r) (Fin.cons (t r) 0)
  let p (r : ℝ) : chartDomain (k+2) := ⟨v r, by
    have ht : 0 ≤ t r := le_min (abs_nonneg _) (by norm_num)
    have hu : t r ≤ 1/2 := min_le_right _ _
    refine ⟨?_, ?_, ⟨(0 : Fin (k+1)).succ.succ, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [v] using (show 0 ≤ 1-t r by linarith)
      | succ j => cases j using Fin.cases <;> simp [v, ht]
    · rw [Fin.sum_univ_succ]
      simp [v, Fin.sum_univ_succ]
    · simp [v]
      aesop
    · simpa [v] using (show 0 < 1-t r by linarith)⟩
  have hp : Continuous p := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => change Continuous (fun r : ℝ => 1 - min |r| (1/2)); fun_prop
    | succ j => cases j using Fin.cases with
                | zero => change Continuous (fun r : ℝ => min |r| (1/2)); fun_prop
                | succ a => exact continuous_const
  have hf : IsOpen (face (k+2) 0) := by
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨0, univ, isOpen_univ, by ext x; exact ⟨fun hx => ⟨hx, trivial⟩, And.left⟩⟩
  have ho := hf.preimage (hc.comp hp)
  have hz : (0 : ℝ) ∈ (project (k+2) ∘ p) ⁻¹' face (k+2) 0 := by
    change min |(0:ℝ)| (1/2) = 0
    norm_num
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.mp ho 0 hz
  have hin : e/2 ∈ Metric.ball (0:ℝ) e := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hh := hb hin
  change min |e/2| (1/2) = 0 at hh
  have : 0 < min |e/2| (1/2:ℝ) := lt_min (abs_pos.mpr (by positivity)) (by norm_num)
  linarith
