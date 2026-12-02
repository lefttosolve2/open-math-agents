import OMAStatements.S_mo_432787
import Mathlib
open OMA.S_mo_432787 Set Complex MeasureTheory
private noncomputable def g (z : ℂ) := Complex.exp (z^2)
private lemma val (x y : ℝ) : ‖g (x + y * I)‖ = Real.exp (x^2) * Real.exp (-1 * y^2) := by
  rw [g, norm_exp, ← Real.exp_add]; congr 1; simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
private lemma mv (x : ℝ) : mass g x = Real.exp (x^2) * Real.sqrt Real.pi := by
  simp only [mass, val, integral_const_mul, integral_gaussian]; norm_num
private lemma geom {a b : ℝ} (hab : a < b) : IsConnected {z : ℂ | a < z.re ∧ z.re < b} := by
  apply Convex.isConnected _
  · refine ⟨((a+b)/2 : ℝ), ?_⟩; change a < (a+b)/2 ∧ (a+b)/2 < b; constructor <;> linarith
  · exact (convex_halfSpace_gt Complex.reLm.isLinear a).inter (convex_halfSpace_lt Complex.reLm.isLinear b)
theorem OMA.solution : type_of% @OMA.S_mo_432787.main := by
  refine ⟨g, by unfold g; fun_prop, isOpen_lt continuous_const continuous_re, (convex_halfSpace_gt Complex.reLm.isLinear 0).isConnected ⟨1, by change 0 < (1:ℂ).re; norm_num⟩, (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const), geom (by norm_num), ?_, ?_, ?_, ?_⟩
  · ext z; simp only [frontier, mem_inter_iff, mem_diff, mem_setOf_eq]; constructor
    · rintro ⟨⟨h,k⟩,_⟩; unfold U at k; rw [(isOpen_lt continuous_const continuous_re : IsOpen U).interior_eq] at k
      have h' := (isClosed_le continuous_const continuous_re).closure_subset_iff.mpr (show U ⊆ {w : ℂ | 0 ≤ w.re} from fun w hw => (show 0 ≤ w.re from (show 0 < w.re from hw).le)) h
      exact le_antisymm (le_of_not_gt k) h'
    · intro hz
      have lim (s : ℝ) : Filter.Tendsto (fun t : ℝ => z + (s*t : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds z) := by
        have h : Continuous (fun t : ℝ => z + (s*t : ℝ)) := by fun_prop
        simpa [ContinuousWithinAt] using h.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
      constructor
      · constructor
        · apply mem_closure_of_tendsto (lim 1); filter_upwards [self_mem_nhdsWithin] with t ht; simpa [U,hz] using ht
        · intro hi; have := interior_subset hi; change 0 < z.re at this; linarith
      · constructor
        · apply mem_closure_of_tendsto (lim (-1)); filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'; change -1 < _ ∧ _ < 0; simp [hz]; constructor <;> linarith [show 0 < t from ht, show t < 1 from ht']
        · intro hi; have h := (interior_subset hi).2; linarith
  · intro x; simp only [val]; exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).const_mul _
  · refine ⟨Real.exp 1 * Real.sqrt Real.pi, ?_⟩; intro x hx; rw [mv]; apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _); nlinarith [hx.1,hx.2,mul_nonneg (show 0 ≤ x+1 by linarith [hx.1]) (show 0 ≤ 1-x by linarith [hx.2])]
  · rintro ⟨C,h⟩
    let x := |C|+1
    have hx : 0 < x := by dsimp [x]; positivity
    specialize h x hx; rw [mv] at h
    have hs : 1 ≤ Real.sqrt Real.pi := (Real.one_le_sqrt).2 (by linarith [Real.pi_gt_three])
    have he := Real.add_one_le_exp (x^2)
    have hm := mul_le_mul_of_nonneg_left hs (Real.exp_pos (x^2)).le
    dsimp [x] at *; nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg |C|]
