import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1

namespace OMA

open Filter Topology Bornology

lemma mandel_not_tendsto_const (x : ℂ) :
    ¬ Tendsto (fun _ : ℕ => x) atTop (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  exact not_tendsto_const_atTop _ _

lemma mandel_zero : Mandelbrot.multibrotSet 0 = Set.univ := by
  ext c
  simp only [Mandelbrot.multibrotSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  intro h
  apply mandel_not_tendsto_const (1 + c)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_succ_apply']
  simp

lemma mandel_one_orbit (c : ℂ) (k : ℕ) : (fun z : ℂ => z ^ 1 + c)^[k] 0 = (k : ℂ) * c := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring

lemma mandel_one : Mandelbrot.multibrotSet 1 = {0} := by
  ext c
  simp only [Mandelbrot.multibrotSet, Set.mem_setOf_eq, Set.mem_singleton_iff, mandel_one_orbit]
  constructor
  · intro h
    by_contra hc
    apply h
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    simp only [norm_mul, Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hpos
  · rintro rfl
    simpa using mandel_not_tendsto_const 0

end OMA

theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R1.H1 := by
  intro n hn
  interval_cases n
  · rw [OMA.mandel_zero]
    exact isOpen_univ.locallyConnectedSpace
  · rw [OMA.mandel_one]
    haveI : Subsingleton ({0} : Set ℂ) := Set.subsingleton_singleton.coe_sort
    haveI : DiscreteTopology ({0} : Set ℂ) := inferInstance
    infer_instance
