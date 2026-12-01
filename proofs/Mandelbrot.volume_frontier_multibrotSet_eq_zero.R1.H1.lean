import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1

-- Credit: @eltociear
-- n = 0: the orbit of 0 is eventually the constant 1 + c, so it never tends to infinity; the set is ℂ and its frontier is empty. n = 1: the orbit is k·c, whose norm k‖c‖ → ∞ for c ≠ 0; the set lies in {0}, so its frontier lies in {0}, a null set.

namespace EltQ_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1

open Filter MeasureTheory Bornology Mandelbrot

theorem keyM : ∀ n : ℕ, n ≤ 1 → volume (frontier (multibrotSet n)) = 0 := by
  intro n hn
  interval_cases n
  · -- n = 0 : every parameter stays bounded, the set is univ
    have huniv : multibrotSet 0 = Set.univ := by
      ext c
      simp only [multibrotSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h
      have h' := (tendsto_norm_atTop_iff_cobounded.mpr h).eventually_gt_atTop (‖(1 : ℂ) + c‖)
      obtain ⟨N, hN⟩ := eventually_atTop.mp h'
      have := hN (N + 1) (by omega)
      rw [Function.iterate_succ_apply'] at this
      simp at this
    rw [huniv, frontier_univ, measure_empty]
  · -- n = 1 : only c = 0 stays bounded
    have hsub : multibrotSet 1 ⊆ {0} := by
      intro c hc
      by_contra hne
      apply hc
      have hit : ∀ k : ℕ, (fun z : ℂ ↦ z ^ 1 + c)^[k] 0 = (k : ℂ) * c := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
      simp_rw [hit]
      apply tendsto_norm_atTop_iff_cobounded.mp
      simp_rw [norm_mul, Complex.norm_natCast]
      exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hne)
    have hfr : frontier (multibrotSet 1) ⊆ {0} :=
      frontier_subset_closure.trans ((closure_mono hsub).trans closure_singleton.subset)
    exact measure_mono_null hfr (measure_singleton 0)

end EltQ_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1.H1 := EltQ_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R1.keyM
