import OMAStatements.S_mo_492260
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set OMA.S_mo_492260
open scoped Topology

private lemma vanish {e : ℝ → ℝ} (hc : Continuous e) (hp : ∀ s, 0 ≤ e s)
    (T K : ℝ) (ht : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 T, e t ≤ K * ∫ s in (0 : ℝ)..t, e s) : e T = 0 := by
  let F := fun t => ∫ s in (0 : ℝ)..t, e s
  have der (t : ℝ) : HasDerivAt F (e t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have c : Continuous F := continuous_iff_continuousAt.mpr fun x => (der x).continuousAt
  have hz : F T = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f' := e) (K := K) (a := 0) (b := T) c.continuousOn
      (fun x _ => (der x).hasDerivWithinAt) (by simp [F]) ?_ T ⟨ht,le_rfl⟩
    intro x hx
    have pos : 0 ≤ F x := intervalIntegral.integral_nonneg_of_forall hx.1 hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp x), abs_of_nonneg pos]
    exact h x ⟨hx.1,hx.2.le⟩
  have hb : e T ≤ K * F T := h T ⟨ht,le_rfl⟩
  rw [hz,mul_zero] at hb
  exact le_antisymm hb (hp T)

private lemma extend_right {E : Type} [NormedAddCommGroup E] (X Y : ℝ → E)
    (h : ∀ q : ℚ, 0 ≤ (q : ℝ) → X q = Y q)
    (t : ℝ) (ht : 0 ≤ t) (hx : ContinuousWithinAt X (Ici t) t)
    (hy : ContinuousWithinAt Y (Ici t) t) : X t = Y t := by
  by_contra hn
  let d := dist (X t) (Y t)
  have hp : 0 < d / 2 := half_pos (dist_pos.mpr hn)
  obtain ⟨a,ha,ua⟩ := Metric.continuousWithinAt_iff.mp hx _ hp
  obtain ⟨b,hb,ub⟩ := Metric.continuousWithinAt_iff.mp hy _ hp
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right t (lt_min ha hb))
  have small : dist (q : ℝ) t < min a b := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
    linarith
  have u := ua hq.le (lt_min_iff.mp small).1
  have v := ub hq.le (lt_min_iff.mp small).2
  rw [h q (ht.trans hq.le), dist_comm] at u
  have hle : d ≤ dist (X t) (Y q) + dist (Y q) (Y t) := dist_triangle _ _ _
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_492260.main := by
  intro Ω E Z _ _ _ P _ ν b a X Y τ hl hb hs hex hrc
  have stopped (n : ℕ) (T : ℝ) (hT : 0 ≤ T) :
      ∀ᵐ ω ∂P, gap X Y (τ n) T ω = 0 := by
    let d := gap X Y (τ n)
    let e := fun t => ∫ ω, ‖d t ω‖ ^ 2 ∂P
    let g := active (cost ν b a) X Y (τ n)
    let G := fun t => ∫ ω, g t ω ∂P
    obtain ⟨L,hL,lip⟩ := hl n
    obtain ⟨hc,est⟩ := hs n
    change Continuous e at hc
    have hp (s : ℝ) : 0 ≤ e s := integral_nonneg fun _ => sq_nonneg _
    have cmp (s : ℝ) (hs : 0 ≤ s) : G s ≤ L * e s := by
      obtain ⟨hd,hg,_⟩ := est s hs
      unfold G e
      rw [← integral_const_mul]
      refine integral_mono_ae hg (hd.const_mul _) ?_
      filter_upwards [hb n s hs] with ω hω
      simp only [g,active,d,gap]
      split
      · rename_i h
        rw [min_eq_left h.le]
        exact lip _ _ (hω h).1 (hω h).2
      · exact mul_nonneg hL (sq_nonneg _)
    have hz : e T = 0 := by
      apply vanish hc hp T (2 * (T+1) * L) hT
      intro t ht
      obtain ⟨hi,_,hg,D,J,he,hD,hJ,h₁,h₂⟩ := est t ht.1
      have hw : (∫ s in (0 : ℝ)..t, G s) ≤ L * ∫ s in (0 : ℝ)..t, e s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on ht.1 hg
          (continuous_const.mul hc |>.intervalIntegrable _ _) (fun s h => cmp s h.1)
      have bound : e t ≤ ∫ ω, 2 * (‖D ω‖ ^ 2 + ‖J ω‖ ^ 2) ∂P := by
        refine integral_mono_ae hi ((hD.add hJ).const_mul _) ?_
        filter_upwards [he] with ω hω
        change ‖gap X Y (τ n) t ω‖ ^ 2 ≤ 2 * (‖D ω‖ ^ 2 + ‖J ω‖ ^ 2)
        rw [hω]
        nlinarith [sq_nonneg (‖D ω‖ - ‖J ω‖),
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (D ω) (J ω)) 2]
      rw [integral_const_mul, integral_add hD hJ] at bound
      have hu := mul_le_mul_of_nonneg_left hw ht.1
      have hv := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hL
        (intervalIntegral.integral_nonneg_of_forall (μ := volume) ht.1 hp))
      change (∫ ω, ‖D ω‖ ^ 2 ∂P) ≤ t * ∫ s in (0 : ℝ)..t, G s at h₁
      change (∫ ω, ‖J ω‖ ^ 2 ∂P) ≤ ∫ s in (0 : ℝ)..t, G s at h₂
      linarith
    have hz' := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (est T hT).1).mp hz
    filter_upwards [hz'] with ω h
    simpa using h
  have each (q : ℚ) : ∀ᵐ ω ∂P, 0 ≤ (q : ℝ) → X q ω = Y q ω := by
    by_cases h : 0 ≤ (q : ℝ)
    · filter_upwards [hex, ae_all_iff.mpr (fun n => stopped n q h)] with ω ho he
      obtain ⟨n,hn⟩ := ho q
      exact fun _ => sub_eq_zero.mp (by simpa [gap,min_eq_left hn] using he n)
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hrc, ae_all_iff.mpr each] with ω hw he
  intro t ht
  exact extend_right (fun s => X s ω) (fun s => Y s ω) he t ht (hw t ht).1 (hw t ht).2
