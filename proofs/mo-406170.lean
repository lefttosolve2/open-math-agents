import OMAStatements.S_mo_406170

open OMA.S_mo_406170 MeasureTheory Filter Topology
open scoped ContDiff
variable {d : ℕ}

private theorem combine {A : Matrix (Fin d) (Fin d) ℝ} {b : Space d → Space d}
    {v w f h : Space d → ℝ} (hv : Spatial A b v f) (hw : Spatial A b w h)
    (a e : ℝ) :
    Spatial A b (fun x => a * v x + e * w x) (fun x => a * f x + e * h x) := by
  obtain ⟨g,q,hg,hq,hf⟩ := hv
  obtain ⟨k,p,hk,hp,hh⟩ := hw
  refine ⟨fun x i => a * g x i + e * k x i, fun x i => a * q x i + e * p x i,
    fun x i => ((hg x i).const_mul a).add ((hk x i).const_mul e), ?_, ?_⟩
  · intro x i
    have eq : flux A b (fun x => a * v x + e * w x)
        (fun x j => a * g x j + e * k x j) i =
        fun y => a * flux A b v g i y + e * flux A b w k i y := by
      funext y
      simp only [flux, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
        mul_left_comm (A i _) a, mul_left_comm (A i _) e]
      ring
    rw [eq]
    exact ((hq x i).const_mul a).add ((hp x i).const_mul e)
  · intro x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf, hh]

private theorem estimate {v w a : ℝ} (hv : 0 < v) (hw : 0 < w) (ha : 0 < a)
    (hb : a ≤ 1) :
    let z := a * v + (1-a) * w
    0 < z ∧ ‖z * Real.log z‖ ≤ (v+w) * (|Real.log v| + |Real.log w|) := by
  intro z
  have he : 0 ≤ 1-a := sub_nonneg.mpr hb
  have hz : 0 < z := add_pos_of_pos_of_nonneg (mul_pos ha hv) (mul_nonneg he hw.le)
  refine ⟨hz, ?_⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hz]
  apply mul_le_mul _ _ (abs_nonneg _) (add_pos hv hw).le
  · dsimp [z]
    nlinarith
  · have step : ∀ {x y : ℝ}, 0 < x → x ≤ z → z ≤ y →
        |Real.log z| ≤ |Real.log x| + |Real.log y| := by
      intro x y hx l r
      have h₁ := Real.log_le_log hx l
      have h₂ := Real.log_le_log hz r
      exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log x), abs_nonneg (Real.log y)],
        by linarith [le_abs_self (Real.log y), abs_nonneg (Real.log x)]⟩
    rcases le_total v w with h | h
    · apply step hv <;> dsimp [z] <;> nlinarith
    · rw [add_comm]
      apply step hw <;> dsimp [z] <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_406170.main := by
  intro d A b v u hv sv hu unique test
  obtain ⟨c,w,hc,hw,sw,lv,lw,hm⟩ := test
  let a := fun t : ℝ => Real.exp (-c*t)
  let z := fun t x => a t * v x + (1-a t) * w x
  have ha (t : ℝ) : 0 < a t := Real.exp_pos _
  have hb (t : ℝ) (ht : 0 ≤ t) : a t ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht)
  have z0 : z 0 = v := by ext; simp [z,a]
  have sa : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have sz : ContDiff ℝ ∞ (fun p : ℝ × Space d => z p.1 p.2) := by
    unfold z
    fun_prop
  have pos (t) (ht : 0 ≤ t) (x) : 0 < z t x :=
    (estimate (hv.1 x) (hw.1 x) (ha t) (hb t ht)).1
  have trace : Tendsto (fun t => ∫ x, |z t x - v x|) (𝓝[>] 0) (𝓝 0) := by
    have eq (t : ℝ) : (∫ x, |z t x - v x|) = |1-a t| * ∫ x, |w x - v x| := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [← abs_mul]
      congr 1
      dsimp [z]
      ring
    simp_rw [eq]
    have h : Continuous (fun t => |1-a t| * ∫ x, |w x - v x|) := by
      have := sa.continuous
      fun_prop
    simpa [ContinuousWithinAt, a] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have sol : Solves A b v z := by
    refine ⟨z0, trace, sz.contDiffOn, ?_⟩
    intro t ht
    have i := hv.2.1.const_mul (a t)
    have j := hw.2.1.const_mul (1-a t)
    refine ⟨⟨pos t ht.le, i.add j, ?_⟩, _, combine lv lw (a t) (1-a t), ?_⟩
    · unfold z
      rw [integral_add i j, integral_const_mul, integral_const_mul, hv.2.2, hw.2.2]
      ring
    · intro x
      have da : HasDerivAt a (a t * -c) t := by
        simpa [a] using ((hasDerivAt_id' t).const_mul (-c)).exp
      have deq : a t * (c * (w x - v x)) + (1-a t) * 0 =
          a t * -c * v x + -(a t * -c) * w x := by ring
      rw [deq]
      exact (da.mul_const (v x)).add ((da.const_sub 1).mul_const (w x))
  have eq (t) (ht : 0 ≤ t) : u t = z t := by
    rcases ht.eq_or_lt with h|h
    · rw [← h, hu.1, z0]
    exact unique z sol t h
  have bd (t) (ht : 0 ≤ t) (x) :
      ‖u t x * Real.log (u t x)‖ ≤ (v x + w x) * (|Real.log (v x)| + |Real.log (w x)|) := by
    rw [eq t ht]
    exact (estimate (hv.1 x) (hw.1 x) (ha t) (hb t ht)).2
  have integ (t) (ht : 0 ≤ t) : Integrable (fun x => u t x * Real.log (u t x)) := by
    have ct : Continuous (u t) := by
      rw [eq t ht]
      exact sz.continuous.comp (continuous_const.prodMk continuous_id)
    exact hm.mono' (ct.measurable.mul ct.measurable.log).aestronglyMeasurable
      (Eventually.of_forall (bd t ht))
  refine ⟨integ, tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hm ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (integ t (le_of_lt ht)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Eventually.of_forall (bd t (le_of_lt ht))
  · filter_upwards with x
    have ct : Continuous (fun t => z t x) :=
      sz.continuous.comp (continuous_id.prodMk continuous_const)
    have lim : Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (v x)) := by
      have l : Tendsto (fun t => z t x) (𝓝[>] 0) (𝓝 (z 0 x)) :=
        ct.continuousWithinAt
      rw [z0] at l
      apply l.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [eq t (le_of_lt ht)]
    exact lim.mul (lim.log (hv.1 x).ne')
