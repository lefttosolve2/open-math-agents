import OMAStatements.S_mo_406170
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Filter Topology
open scoped ContDiff

namespace OMA.S_mo_406170

lemma spatial_comb {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Space d → Space d)
    (v w hv hw : Space d → ℝ) (α β : ℝ) (H1 : Spatial A b v hv) (H2 : Spatial A b w hw) :
    Spatial A b (fun x => α * v x + β * w x) (fun x => α * hv x + β * hw x) := by
  obtain ⟨g1, q1, p1, f1, s1⟩ := H1
  obtain ⟨g2, q2, p2, f2, s2⟩ := H2
  refine ⟨fun x => α • g1 x + β • g2 x, fun x => α • q1 x + β • q2 x, ?_, ?_, ?_⟩
  · intro x i
    have := ((p1 x i).const_mul α).fun_add ((p2 x i).const_mul β)
    unfold Partial
    exact this.congr_deriv (by simp)
  · intro x i
    have hf : flux A b (fun x => α * v x + β * w x) (fun x => α • g1 x + β • g2 x) i =
        fun y => α * flux A b v g1 i y + β * flux A b w g2 i y := by
      funext y
      simp only [flux, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      have e1 : ∀ j, A i j * (α * g1 y j) = α * (A i j * g1 y j) := fun j => by ring
      have e2 : ∀ j, A i j * (β * g2 y j) = β * (A i j * g2 y j) := fun j => by ring
      simp only [e1, e2]
      ring
    rw [hf]
    have := ((f1 x i).const_mul α).fun_add ((f2 x i).const_mul β)
    unfold Partial
    exact this.congr_deriv (by simp)
  · intro x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      s1, s2]

lemma log_bound (v w α : ℝ) (hv : 0 < v) (hw : 0 < w) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    |(α * v + (1 - α) * w) * Real.log (α * v + (1 - α) * w)| ≤
      (v + w) * (|Real.log v| + |Real.log w|) := by
  set z := α * v + (1 - α) * w with hz
  have hb1 : min v w ≤ z := by
    rcases le_total v w with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hb2 : z ≤ max v w := by
    rcases le_total v w with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hzpos : 0 < z := lt_of_lt_of_le (lt_min hv hw) hb1
  have hzle : z ≤ v + w := hb2.trans (max_le (by linarith) (by linarith))
  have hlog : |Real.log z| ≤ |Real.log v| + |Real.log w| := by
    rw [abs_le]
    have l1 : Real.log (min v w) ≤ Real.log z := Real.log_le_log (lt_min hv hw) hb1
    have l2 : Real.log z ≤ Real.log (max v w) := Real.log_le_log hzpos hb2
    have av := neg_abs_le (Real.log v)
    have aw := neg_abs_le (Real.log w)
    have bv := le_abs_self (Real.log v)
    have bw := le_abs_self (Real.log w)
    have av' := abs_nonneg (Real.log v)
    have aw' := abs_nonneg (Real.log w)
    rcases le_total v w with h | h
    · rw [min_eq_left h] at l1
      rw [max_eq_right h] at l2
      constructor <;> linarith
    · rw [min_eq_right h] at l1
      rw [max_eq_left h] at l2
      constructor <;> linarith
  rw [abs_mul, abs_of_pos hzpos]
  exact mul_le_mul hzle hlog (abs_nonneg _) (by linarith)

theorem sol406170 :
    ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (b : Space d → Space d)
    (v : Space d → ℝ) (u : ℝ → Space d → ℝ)
    (hv : Density v) (sv : ContDiff ℝ ∞ v)
    (hu : Solves A b v u)
    (unique : ∀ z, Solves A b v z → ∀ t, 0 < t → u t = z t)
    (test : ∃ (c : ℝ) (w : Space d → ℝ), 0 < c ∧ Density w ∧ ContDiff ℝ ∞ w ∧
      Spatial A b v (fun x => c * (w x - v x)) ∧ Spatial A b w (fun _ => 0) ∧
      Integrable (fun x => (v x + w x) * (|Real.log (v x)| + |Real.log (w x)|))),
    (∀ t, 0 ≤ t → Integrable (fun x => u t x * Real.log (u t x))) ∧
    Tendsto (fun t => ∫ x, u t x * Real.log (u t x)) (𝓝[>] 0)
      (𝓝 (∫ x, v x * Real.log (v x))) := by
  intro d A b v u hv sv hu unique test
  obtain ⟨c, w, hc, hw, sw, Sv, Sw, hint⟩ := test
  set Z : ℝ → Space d → ℝ := fun t x =>
    Real.exp (-(c * t)) * v x + (1 - Real.exp (-(c * t))) * w x with hZ
  have hZ0 : Z 0 = v := by funext x; simp [hZ]
  have hsol : Solves A b v Z := by
    refine ⟨hZ0, ?_, ?_, ?_⟩
    · have e : (fun t => ∫ x, |Z t x - v x|) =
          fun t => |1 - Real.exp (-(c * t))| * ∫ x, |w x - v x| := by
        funext t
        rw [← integral_const_mul]
        congr 1
        funext x
        rw [← abs_mul]
        congr 1
        simp only [hZ]
        ring
      rw [e]
      have hcont : Continuous fun t : ℝ => |1 - Real.exp (-(c * t))| * ∫ x, |w x - v x| := by
        fun_prop
      have := hcont.tendsto 0
      simp only [mul_zero, neg_zero, Real.exp_zero, sub_self, abs_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · apply ContDiff.contDiffOn
      simp only [hZ]
      have h1 : ContDiff ℝ ∞ (fun p : ℝ × Space d => v p.2) := sv.comp contDiff_snd
      have h2 : ContDiff ℝ ∞ (fun p : ℝ × Space d => w p.2) := sw.comp contDiff_snd
      have h3 : ContDiff ℝ ∞ (fun p : ℝ × Space d => Real.exp (-(c * p.1))) :=
        Real.contDiff_exp.comp ((contDiff_const.mul contDiff_fst).neg)
      exact (h3.mul h1).add ((contDiff_const.sub h3).mul h2)
    · intro t ht
      have ha0 : 0 < Real.exp (-(c * t)) := Real.exp_pos _
      have ha1 : Real.exp (-(c * t)) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro x
        have := hv.1 x
        have := hw.1 x
        simp only [hZ]
        have : 0 < 1 - Real.exp (-(c * t)) := by linarith
        positivity
      · exact (hv.2.1.const_mul _).add (hw.2.1.const_mul _)
      · simp only [hZ]
        rw [integral_add (hv.2.1.const_mul _) (hw.2.1.const_mul _), integral_const_mul,
          integral_const_mul, hv.2.2, hw.2.2]
        ring
      · refine ⟨_, spatial_comb A b v w _ _ (Real.exp (-(c * t))) (1 - Real.exp (-(c * t)))
          Sv Sw, ?_⟩
        intro x
        have hα : HasDerivAt (fun s => Real.exp (-(c * s))) (Real.exp (-(c * t)) * (-c)) t := by
          have := (((hasDerivAt_id t).const_mul c).neg).exp
          simpa using this
        have := (hα.mul_const (v x)).fun_add ((hα.const_sub 1).mul_const (w x))
        exact this.congr_deriv (by ring)
  have huZ : ∀ t, 0 ≤ t → u t = Z t := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · exact unique Z hsol t h
    · subst h; rw [hu.1, hZ0]
  have hcontZ : ∀ t, Continuous (Z t) := by
    intro t
    simp only [hZ]
    exact (continuous_const.mul sv.continuous).add (continuous_const.mul sw.continuous)
  have hmeas : ∀ t, AEStronglyMeasurable (fun x => Z t x * Real.log (Z t x)) := fun t =>
    (Real.continuous_mul_log.comp (hcontZ t)).aestronglyMeasurable
  have hbound : ∀ t, 0 ≤ t → ∀ x, ‖Z t x * Real.log (Z t x)‖ ≤
      (v x + w x) * (|Real.log (v x)| + |Real.log (w x)|) := by
    intro t ht x
    rw [Real.norm_eq_abs]
    have h1 : Real.exp (-(c * t)) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
    exact log_bound (v x) (w x) _ (hv.1 x) (hw.1 x) (Real.exp_pos _).le h1
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [huZ t ht]
    exact hint.mono' (hmeas t) (Eventually.of_forall (hbound t ht))
  · have hev : (fun t => ∫ x, Z t x * Real.log (Z t x)) =ᶠ[𝓝[>] 0]
        (fun t => ∫ x, u t x * Real.log (u t x)) :=
      eventually_nhdsWithin_of_forall fun t ht => by
        dsimp only
        rw [huZ t (le_of_lt (Set.mem_Ioi.mp ht))]
    refine Tendsto.congr' hev ?_
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hmeas)
      (eventually_nhdsWithin_of_forall fun t ht =>
        Eventually.of_forall (hbound t (le_of_lt ht))) hint ?_
    refine Eventually.of_forall fun x => ?_
    have hc' : Continuous fun t => Z t x * Real.log (Z t x) := by
      refine Real.continuous_mul_log.comp ?_
      simp only [hZ]
      fun_prop
    have := hc'.tendsto 0
    rw [hZ0] at this
    exact this.mono_left nhdsWithin_le_nhds

end OMA.S_mo_406170

theorem OMA.solution : type_of% @OMA.S_mo_406170.main := OMA.S_mo_406170.sol406170
