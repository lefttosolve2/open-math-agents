import OMAStatements.S_mo_244449
import Mathlib
open Filter Topology
open OMA.S_mo_244449
theorem OMA.solution : type_of% @OMA.S_mo_244449.main := by
  refine ⟨fun p => (p.2.2.1, -p.2.1, 0, 0), fun p => |p.2.1|, fun t => (t, Real.exp (-t), 1, 0), fun t => (t, 0, 1, 0), fun a => (a, 0, 0, 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro a ε he
    refine ⟨a + ε/2, by linarith, ?_⟩
    simp [Prod.dist_eq, abs_of_pos he] <;> linarith
  · intro p; exact abs_nonneg _
  · intro p h h0 h1
    change |p.2.1 + h * -p.2.1| ≤ |p.2.1|
    rw [show p.2.1 + h * -p.2.1 = (1-h)*p.2.1 by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
    nlinarith [mul_nonneg h0 (abs_nonneg p.2.1)]
  · intro t
    have hd : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by simpa using ((hasDerivAt_id t).neg.exp)
    exact (hasDerivAt_id t).prodMk (hd.prodMk ((hasDerivAt_const t (1:ℝ)).prodMk (hasDerivAt_const t (0:ℝ))))
  · intro t
    simp only [neg_zero]
    exact (hasDerivAt_id t).prodMk ((hasDerivAt_const t (0:ℝ)).prodMk ((hasDerivAt_const t (1:ℝ)).prodMk (hasDerivAt_const t (0:ℝ))))
  · simp
  · simp [Real.exp_pos]
  · simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos (Real.exp_pos _), (Real.exp_pos _).le] using Real.tendsto_exp_neg_atTop_nhds_zero
  · rintro ⟨p,hp⟩
    have h := (continuous_fst.tendsto p).comp hp
    change Tendsto (fun t : ℝ => t) atTop (𝓝 p.1) at h
    exact not_tendsto_atTop_of_tendsto_nhds h tendsto_id
  · exact ⟨0,1, by simp⟩