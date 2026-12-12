import OMAStatements.S_mo_439662
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Set OMA.S_mo_439662
open scoped Topology Classical

private noncomputable def q : ℝ := 1/2
private noncomputable def scale (n : ℕ) : ℝ := q^(n^2+n)
private noncomputable def band (n : ℕ) := Ioo (q^((n+1)^2)) (q^(n^2))
private noncomputable def g (x : ℝ) := if |x| ∈ ⋃ k : ℕ, band (2*k) then (1:ℝ) else 0

private theorem gm : Measurable g := by
  have h : MeasurableSet (⋃ k : ℕ, band (2*k)) :=
    MeasurableSet.iUnion fun _ => measurableSet_Ioo
  exact Measurable.ite (h.preimage (continuous_abs : Continuous fun x : ℝ => |x|).measurable) measurable_const measurable_const

private theorem gb (x : ℝ) : g x ∈ Icc (0:ℝ) 1 := by
  unfold g
  split <;> simp

private theorem normG (x : ℝ) : ‖g x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (gb x).1]
  exact (gb x).2

private theorem cq : Tendsto (fun n : ℕ => q^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [q]) (by norm_num [q])

private theorem cs : Tendsto scale atTop (𝓝[>] 0) := by
  have h : Tendsto (fun n : ℕ => n^2+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (n^2)) tendsto_id
  exact tendsto_nhdsWithin_iff.mpr ⟨cq.comp h, Eventually.of_forall fun n => by
    change 0 < scale n
    unfold scale q
    positivity⟩

private theorem inside (x : ℝ) (hx : x ≠ 0) :
    ∀ᶠ n in atTop, |scale n * x| ∈ band n := by
  have h : Tendsto (fun n : ℕ => q^n * |x|) atTop (𝓝 0) := by
    simpa using cq.mul_const |x|
  filter_upwards [cq.eventually (gt_mem_nhds (abs_pos.mpr hx)),
    h.eventually (gt_mem_nhds zero_lt_one)] with n hl hu
  have hp : 0 < q := by norm_num [q]
  rw [abs_mul, abs_of_pos (show 0 < scale n from pow_pos hp _)]
  constructor
  · rw [show (n+1)^2 = n^2+n+(n+1) by ring, pow_add]
    exact mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (pow_le_pow_of_le_one hp.le (by norm_num [q]) (Nat.le_succ n)) hl)
      (pow_pos hp _)
  · unfold scale
    rw [pow_add, mul_assoc]
    exact mul_lt_of_lt_one_right (pow_pos hp _) hu

private theorem uniqueBand {n m : ℕ} {a : ℝ} (hn : a ∈ band n) (hm : a ∈ band m) :
    n = m := by
  have h (i j : ℕ) (hij : i < j) : q^(j^2) ≤ q^((i+1)^2) :=
    pow_le_pow_of_le_one (by norm_num [q]) (by norm_num [q])
      (Nat.pow_le_pow_left hij 2)
  rcases lt_trichotomy n m with e|e|e
  · exact False.elim ((not_lt_of_ge (h n m e)) (hn.1.trans hm.2))
  · exact e
  · exact False.elim ((not_lt_of_ge (h m n e)) (hm.1.trans hn.2))

private theorem measV {Ω : Type} [MeasurableSpace Ω]
    (W : Ω → ℝ → ℝ × ℝ) (hW : Measurable (Function.uncurry W)) (ε : ℝ) :
    Measurable (fun ω => (path g ε (W ω) 1).2) := by
  have h : Measurable (fun z : Ω × ℝ => g (ε * (W z.1 z.2).1)) :=
    gm.comp (measurable_const.mul hW.fst)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 1))).measurable.add
    (measurable_const.mul (hW.comp (measurable_id.prodMk measurable_const)).snd)

private theorem cclip : Continuous clip :=
  continuous_const.min (continuous_const.max continuous_id)

private theorem estimate (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem subseq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Ω → ℝ → ℝ × ℝ)
    (hW : Measurable (Function.uncurry W))
    (h0 : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), (W ω t).1 ≠ 0)
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop) (b : ℝ)
    (h : ∀ n y, |y| ∈ band (r n) → g y = b) :
    Tendsto (fun n => ∫ ω, clip (path g (scale (r n)) (W ω) 1).2 ∂P) atTop (𝓝 (clip b)) := by
  have hp : ∀ᵐ ω ∂P, Tendsto (fun n => (path g (scale (r n)) (W ω) 1).2)
      atTop (𝓝 b) := by
    filter_upwards [h0] with ω hw
    let μ := volume.restrict (Ioc (0:ℝ) 1)
    have hme : Measurable (fun s => (W ω s).1) :=
      (hW.comp (measurable_const.prodMk measurable_id)).fst
    have hc : Tendsto (fun n => ∫ s, g (scale (r n) * (W ω s).1) ∂μ) atTop
        (𝓝 (∫ _s, b ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun _ => (gm.comp (measurable_const.mul hme)).aestronglyMeasurable)
        (integrable_const _) (fun _ => ae_of_all _ fun _ => normG _) ?_
      filter_upwards [hw] with s hs
      apply tendsto_const_nhds.congr'
      filter_upwards [hr.eventually (inside _ hs)] with n hn
      exact (h n _ hn).symm
    have hz := ((tendsto_nhdsWithin_iff.mp cs).1.comp hr).mul_const (W ω 1).2
    simpa [path, μ, Function.comp_def, Real.volume_real_Ioc] using hc.add hz
  have hc : Tendsto (fun n => ∫ ω, clip (path g (scale (r n)) (W ω) 1).2 ∂P)
      atTop (𝓝 (∫ _ω, clip b ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun _ => (cclip.measurable.comp (measV W hW _)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (estimate _).1]
      exact (estimate _).2
    · exact hp.mono fun ω hω => (cclip.tendsto b).comp hω
  simpa using hc

theorem OMA.solution : type_of% @OMA.S_mo_439662.main := by
  refine ⟨g, gm, gb, ?_, cclip, estimate, ?_⟩
  · intro ε w hw h0
    have hi : IntegrableOn (fun s => g (ε * (w s).1)) (Icc (0:ℝ) 1) := by
      exact (integrable_const (1:ℝ)).mono'
        (gm.comp (measurable_const.mul hw.fst.measurable)).aestronglyMeasurable
        (ae_of_all _ fun _ => normG _)
    exact ⟨by simp [path,h0], (continuous_const.mul hw.fst).continuousOn.prodMk
      ((intervalIntegral.continuousOn_primitive hi).add
      (continuous_const.mul hw.snd).continuousOn), fun _ => rfl⟩
  · intro Ω _ P _ W hW h0
    have ha : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), (W ω t).1 ≠ 0 := by
      rw [Measure.ae_ae_comm (p := fun ω t => (W ω t).1 ≠ 0)
        (measurableSet_eq_fun hW.fst (measurable_const (a := (0:ℝ)))).compl]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => h0 t ht.1
    rintro ⟨L,hL⟩
    have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
    have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
    have e : L = clip 1 := by
      refine tendsto_nhds_unique (hL.comp (cs.comp he)) (subseq P W hW ha _ he 1 ?_)
      exact fun n y hy => if_pos (mem_iUnion.mpr ⟨n,hy⟩)
    have o : L = clip 0 := by
      refine tendsto_nhds_unique (hL.comp (cs.comp ho)) (subseq P W hW ha _ ho 0 ?_)
      intro n y hy
      apply if_neg
      intro h
      obtain ⟨m,hm⟩ := mem_iUnion.mp h
      have := uniqueBand hy hm
      omega
    simpa [clip] using e.symm.trans o
