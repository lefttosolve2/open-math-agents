import OMAStatements.S_mo_406170
import Mathlib

-- Problem: mo-406170
-- Upstream: https://mathoverflow.net/questions/406170
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Filter Topology
open scoped ContDiff


namespace OMA.Aux_mo_406170

open OMA.S_mo_406170

variable {d : ℕ}

private theorem spatial_mix {A : Matrix (Fin d) (Fin d) ℝ} {b : Space d → Space d}
    {v w h k : Space d → ℝ} (hv : Spatial A b v h) (hw : Spatial A b w k)
    (a e : ℝ) :
    Spatial A b (fun x => a * v x + e * w x) (fun x => a * h x + e * k x) := by
  obtain ⟨gv, qv, dgv, dqv, sqv⟩ := hv
  obtain ⟨gw, qw, dgw, dqw, sqw⟩ := hw
  refine ⟨fun x i => a * gv x i + e * gw x i,
    fun x i => a * qv x i + e * qw x i, ?_, ?_, ?_⟩
  · intro x i
    exact ((dgv x i).const_mul a).add ((dgw x i).const_mul e)
  · intro x i
    have hflux : flux A b (fun y => a * v y + e * w y)
        (fun y j => a * gv y j + e * gw y j) i =
        fun y => a * flux A b v gv i y + e * flux A b w gw i y := by
      funext y
      have pull (r : ℝ) (g : Space d) :
          (∑ j, A i j * (r * g j)) = r * ∑ j, A i j * g j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [flux, mul_add, Finset.sum_add_distrib, pull]
      ring
    rw [Partial, hflux]
    exact ((dqv x i).const_mul a).add ((dqw x i).const_mul e)
  · intro x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sqv, sqw]

private noncomputable def decay (c t : ℝ) : ℝ := Real.exp (-c * t)

private noncomputable def mix (v w : Space d → ℝ) (c t : ℝ) (x : Space d) : ℝ :=
  decay c t * v x + (1 - decay c t) * w x

private theorem decay_zero (c : ℝ) : decay c 0 = 1 := by simp [decay]

private theorem decay_le_one {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    decay c t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)

private theorem mix_zero (v w : Space d → ℝ) (c : ℝ) : mix v w c 0 = v := by
  funext x
  simp [mix, decay_zero]

private theorem mix_pos {v w : Space d → ℝ} {c t : ℝ}
    (hv : Density v) (hw : Density w) (hc : 0 < c) (ht : 0 ≤ t) (x : Space d) :
    0 < mix v w c t x :=
  add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) (hv.1 x))
    (mul_nonneg (sub_nonneg.mpr (decay_le_one hc ht)) (hw.1 x).le)

private theorem mix_smooth {v w : Space d → ℝ} (c : ℝ)
    (sv : ContDiff ℝ ∞ v) (sw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun p : ℝ × Space d => mix v w c p.1 p.2) := by
  have hd : ContDiff ℝ ∞ (fun p : ℝ × Space d => decay c p.1) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  exact (hd.mul (sv.comp contDiff_snd)).add
    ((contDiff_const.sub hd).mul (sw.comp contDiff_snd))

private theorem mix_solves {A : Matrix (Fin d) (Fin d) ℝ} {b : Space d → Space d}
    {v w : Space d → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : Density v) (hw : Density w) (sv : ContDiff ℝ ∞ v) (sw : ContDiff ℝ ∞ w)
    (lv : Spatial A b v (fun x => c * (w x - v x)))
    (lw : Spatial A b w (fun _ => 0)) :
    Solves A b v (mix v w c) := by
  refine ⟨mix_zero v w c, ?_, (mix_smooth c sv sw).contDiffOn, ?_⟩
  · have hcont : ContinuousAt (fun t => |1 - decay c t| *
        (∫ x, |w x - v x|)) 0 :=
      (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul continuousAt_id))).abs.mul continuousAt_const
    have heq (t : ℝ) : (∫ x, |mix v w c t x - v x|) =
        |1 - decay c t| * (∫ x, |w x - v x|) := by
      rw [← integral_const_mul]
      congr 1
      funext x
      rw [← abs_mul]
      congr 1
      unfold mix
      ring
    simpa only [heq, decay_zero, sub_self, abs_zero, zero_mul] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  · intro t ht
    refine ⟨⟨mix_pos hv hw hc ht.le, ?_, ?_⟩,
      (fun x => decay c t * (c * (w x - v x)) + (1 - decay c t) * 0),
      spatial_mix lv lw _ _, ?_⟩
    · exact (hv.2.1.const_mul _).add (hw.2.1.const_mul _)
    · unfold mix
      rw [integral_add (hv.2.1.const_mul _) (hw.2.1.const_mul _),
        integral_const_mul, integral_const_mul, hv.2.2, hw.2.2]
      ring
    · intro x
      have hd : HasDerivAt (decay c) ((-c) * decay c t) t := by
        have h := ((hasDerivAt_id t).const_mul (-c)).exp
        change HasDerivAt (fun s => Real.exp (-c * s)) _ t
        simpa [decay, mul_comm, Function.comp_def] using h
      convert (hd.mul_const (v x)).add
        (((hasDerivAt_const t (1 : ℝ)).sub hd).mul_const (w x)) using 1 <;> first | rfl | ring

private theorem abs_log_bound {a b y : ℝ} (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (hl : min a b ≤ y) (hu : y ≤ max a b) :
    |Real.log y| ≤ |Real.log a| + |Real.log b| := by
  have lower {l : ℝ} (hp : 0 < l) (hle : l ≤ y) : -Real.log y ≤ |Real.log l| :=
    (neg_le_neg ((Real.log_le_log_iff hp hy).mpr hle)).trans (neg_le_abs _)
  have upper {r : ℝ} (hp : 0 < r) (hle : y ≤ r) : Real.log y ≤ |Real.log r| :=
    ((Real.log_le_log_iff hy hp).mpr hle).trans (le_abs_self _)
  apply abs_le.mpr
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hl
    rw [max_eq_right hab] at hu
    have h₁ := lower ha hl
    have h₂ := upper hb hu
    constructor <;> linarith [abs_nonneg (Real.log a), abs_nonneg (Real.log b)]
  · rw [min_eq_right hba] at hl
    rw [max_eq_left hba] at hu
    have h₁ := lower hb hl
    have h₂ := upper ha hu
    constructor <;> linarith [abs_nonneg (Real.log a), abs_nonneg (Real.log b)]

private theorem mix_entropy {v w : Space d → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : Density v) (hw : Density w) (sv : ContDiff ℝ ∞ v) (sw : ContDiff ℝ ∞ w)
    (hbound : Integrable (fun x => (v x + w x) *
      (|Real.log (v x)| + |Real.log (w x)|))) :
    (∀ t, 0 ≤ t → Integrable (fun x => mix v w c t x * Real.log (mix v w c t x))) ∧
    Tendsto (fun t => ∫ x, mix v w c t x * Real.log (mix v w c t x)) (𝓝[>] 0)
      (𝓝 (∫ x, v x * Real.log (v x))) := by
  have hm := (mix_smooth c sv sw).continuous
  have hmeas (t : ℝ) :
      AEStronglyMeasurable (fun x => mix v w c t x * Real.log (mix v w c t x))
        (volume : Measure (Space d)) := by
    have hf : Continuous (mix v w c t) := hm.comp (continuous_const.prodMk continuous_id)
    exact (hf.measurable.mul (Real.measurable_log.comp hf.measurable)).aestronglyMeasurable
  have bound (t : ℝ) (ht : 0 ≤ t) (x : Space d) :
      ‖mix v w c t x * Real.log (mix v w c t x)‖ ≤
        (v x + w x) * (|Real.log (v x)| + |Real.log (w x)|) := by
    have hpos := mix_pos hv hw hc ht x
    have ha : 0 ≤ decay c t := (Real.exp_pos _).le
    have he : 0 ≤ 1 - decay c t := sub_nonneg.mpr (decay_le_one hc ht)
    have hlow : min (v x) (w x) ≤ mix v w c t x := by
      have h₁ := mul_le_mul_of_nonneg_left (min_le_left (v x) (w x)) ha
      have h₂ := mul_le_mul_of_nonneg_left (min_le_right (v x) (w x)) he
      unfold mix
      linarith
    have hhigh : mix v w c t x ≤ max (v x) (w x) := by
      have h₁ := mul_le_mul_of_nonneg_left (le_max_left (v x) (w x)) ha
      have h₂ := mul_le_mul_of_nonneg_left (le_max_right (v x) (w x)) he
      unfold mix
      linarith
    have hsum : max (v x) (w x) ≤ v x + w x :=
      max_le (by linarith [hw.1 x]) (by linarith [hv.1 x])
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos hpos] using
      mul_le_mul (hhigh.trans hsum) (abs_log_bound hpos (hv.1 x) (hw.1 x) hlow hhigh)
        (abs_nonneg _) (add_nonneg (hv.1 x).le (hw.1 x).le)
  refine ⟨fun t ht => hbound.mono' (hmeas t) (ae_of_all _ (bound t ht)), ?_⟩
  have htime : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hmeas)
    (htime.mono fun t ht => ae_of_all _ (bound t ht.le)) hbound (ae_of_all _ fun x => ?_)
  have hf : Tendsto (fun t => mix v w c t x) (𝓝[>] 0) (𝓝 (v x)) := by
    have h : Continuous (fun t => mix v w c t x) := hm.comp (continuous_id.prodMk continuous_const)
    simpa only [mix_zero] using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact hf.mul ((Real.continuousAt_log (hv.1 x).ne').tendsto.comp hf)

end OMA.Aux_mo_406170

open OMA.Aux_mo_406170 in
theorem OMA.solution : type_of% @OMA.S_mo_406170.main := by
  intro d A b v u hv sv hu unique test
  obtain ⟨c, w, hc, hw, sw, lv, lw, hbound⟩ := test
  have hsolve := mix_solves hc hv hw sv sw lv lw
  have hpos := unique _ hsolve
  have eq_at (t : ℝ) (ht : 0 ≤ t) : u t = mix v w c t := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hu.1.trans (mix_zero v w c).symm
    · exact hpos t ht
  obtain ⟨hint, hlim⟩ := mix_entropy hc hv hw sv sw hbound
  refine ⟨fun t ht => ?_, hlim.congr' ?_⟩
  · rw [eq_at t ht]
    exact hint t ht
  · have htime : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    exact htime.mono fun t ht => by
      dsimp only
      rw [eq_at t ht.le]
