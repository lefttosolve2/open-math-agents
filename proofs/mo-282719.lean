import OMAStatements.S_mo_282719

open MeasureTheory Filter Topology OMA.S_mo_282719

namespace OMA.P_mo_282719

def shift (t : ℝ) : G := ⟨(((1, 0), (0, 1)), (t, 0)), by norm_num⟩

noncomputable def step (t : ℝ) (x : X) : ℂ :=
  if x.2 ≠ 0 ∧ 0 ≤ x.1.1 / x.2 + t then 1 else 0

theorem step_meas (t : ℝ) : Measurable (step t) := by
  have hz : Measurable (fun x : X => x.2) := measurable_snd
  have hx : Measurable (fun x : X => x.1.1 / x.2 + t) :=
    (measurable_fst.comp measurable_fst |>.div hz).add measurable_const
  exact Measurable.ite
    ((measurableSet_eq_fun hz measurable_const).compl.inter
      (measurableSet_le measurable_const hx)) measurable_const measurable_const

theorem step_lp (μ : Measure X) [IsFiniteMeasure μ] (t : ℝ) : ProjectiveL2 μ (step t) := by
  refine ⟨?_, MemLp.of_bound (step_meas t).aestronglyMeasurable 1 ?_⟩
  · intro r hr x
    have hz : r * x.2 ≠ 0 ↔ x.2 ≠ 0 := by simp [hr]
    change (if r * x.2 ≠ 0 ∧ 0 ≤ (r * x.1.1) / (r * x.2) + t then 1 else 0) = _
    simp only [step, hz, mul_div_mul_left _ _ hr]
  · exact ae_of_all _ fun x => by unfold step; split <;> simp

theorem step_comp (t : ℝ) : step 0 ∘ act (shift t) = step t := by
  funext x
  by_cases h : x.2 = 0
  · simp [Function.comp_def, step, act, shift, h]
  · have hh : (x.1.1 + t * x.2) / x.2 = x.1.1 / x.2 + t := by
      rw [add_div, mul_div_cancel_right₀ _ h]
    simp [Function.comp_def, step, act, shift, hh]

theorem sub_lp {μ : Measure X} {f h : X → ℂ}
    (hf : ProjectiveL2 μ f) (hh : ProjectiveL2 μ h) : ProjectiveL2 μ (f - h) := by
  refine ⟨fun r hr x => ?_, hf.2.sub hh.2⟩
  simp only [Pi.sub_apply, hf.1 r hr x, hh.1 r hr x]

theorem fixed_or_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : G → V →L[ℂ] V} (hA : Irred A) {u : V} (hu : ∀ g, A g u = u) :
    u = 0 ∨ ∀ g v, A g v = v := by
  let W : Submodule ℂ V :=
    { carrier := {v | ∀ g, A g v = v}
      zero_mem' := fun g => map_zero (A g)
      add_mem' := fun ha hb g => by rw [map_add, ha g, hb g]
      smul_mem' := fun c v hv g => by rw [map_smul, hv g] }
  have hW : IsClosed (W : Set V) := by
    rw [show (W : Set V) = ⋂ g, {v | A g v = v} by ext v; simp [W]]
    exact isClosed_iInter fun g => isClosed_eq (A g).continuous continuous_id
  rcases hA.2 W hW (fun g v hv => by
    change ∀ g', A g' v = v at hv
    rwa [hv g]) with h | h
  · left
    have hm : u ∈ W := hu
    simpa [h] using hm
  · right
    intro g v
    have hm : v ∈ W := by rw [h]; trivial
    exact hm g

end OMA.P_mo_282719

open OMA.P_mo_282719

theorem OMA.solution : type_of% @OMA.S_mo_282719.main := by
  classical
  intro μ _ hμ hz I _ ν V _ _ A T C hA hbound hsub hact
  let one : X → ℂ := fun _ => 1
  have hone : ProjectiveL2 μ one := ⟨fun _ _ _ => rfl, memLp_const 1⟩
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense G
  letI : Countable s := hs.to_subtype
  have hfix : ∀ᵐ i ∂ν, T one i = 0 ∨ ∀ g v, A i g v = v := by
    have h : ∀ᵐ i ∂ν, ∀ g : s, A i g (T one i) = T one i :=
      ae_all_iff.2 fun g => (hact (g : G) one hone hone).mono fun i hi => hi.symm
    filter_upwards [h, hA] with i hi hir
    refine fixed_or_zero hir fun g => ?_
    have hc : IsClosed {a | A i a (T one i) = T one i} :=
      isClosed_eq (hir.1 _) continuous_const
    apply (hc.closure_subset_iff.mpr (fun a ha => hi ⟨a, ha⟩))
    rw [hd.closure_eq]
    trivial
  let d (n : ℕ) := step (n : ℝ) - step (-(n : ℝ))
  let e (n : ℕ) := one - d n
  have hdLp (n : ℕ) : ProjectiveL2 μ (d n) := sub_lp (step_lp μ _) (step_lp μ _)
  have heLp (n : ℕ) : ProjectiveL2 μ (e n) := sub_lp hone (hdLp n)
  have hstep (t : ℝ) : ∀ᵐ i ∂ν, T (step t) i = A i (shift t) (T (step 0) i) := by
    simpa only [step_comp] using hact (shift t) (step 0)
      (step_lp μ 0) (by rw [step_comp]; exact step_lp μ t)
  have hle (n : ℕ) : (∫ i, ‖T one i‖ ^ 2 ∂ν) ≤ C * ∫ x, ‖e n x‖ ^ 2 ∂μ := by
    refine (integral_mono_ae (hbound one hone).1 (hbound (e n) (heLp n)).1 ?_).trans
      (hbound (e n) (heLp n)).2
    filter_upwards [hfix, hstep (n : ℝ), hstep (-(n : ℝ)),
      hsub (step (n : ℝ)) (step (-(n : ℝ))) (step_lp μ _) (step_lp μ _),
      hsub one (d n) hone (hdLp n)] with i hi hp hm hdiff herr
    rcases hi with hzero | hall
    · simp [hzero]
    · have heq : T (e n) i = T one i := by
        change T (e n) i = _
        rw [herr, show T (d n) i = 0 by
          change T (step (n : ℝ) - step (-(n : ℝ))) i = 0
          rw [hdiff, hp, hm, hall, hall, sub_self], sub_zero]
      simp [heq]
  have hlim : Tendsto (fun n : ℕ => ∫ x, ‖e n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (F := fun n x => ‖e n x‖ ^ 2)
        (f := fun _ => 0) (fun _ => 4)
        (fun n => (((measurable_const.sub ((step_meas _).sub (step_meas _))).norm).pow_const 2
          |>.aestronglyMeasurable))
        (integrable_const _) (fun n => ae_of_all _ fun x => by
          dsimp [e, d, one, step]
          split <;> split <;> norm_num) (by
          filter_upwards [hz] with x hx
          obtain ⟨N, hN⟩ := exists_nat_gt |x.1.1 / x.2|
          apply tendsto_const_nhds.congr'
          refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
          have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hp : 0 ≤ x.1.1 / x.2 + (n : ℝ) := by linarith [neg_abs_le (x.1.1 / x.2)]
          have hm : ¬ 0 ≤ x.1.1 / x.2 + -(n : ℝ) := by linarith [le_abs_self (x.1.1 / x.2)]
          simp [e, d, one, step, hx, hp, hm]))
  have hi0 : (∫ i, ‖T one i‖ ^ 2 ∂ν) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    exact ge_of_tendsto' (by simpa using tendsto_const_nhds.mul hlim) hle
  have hzero : ∀ᵐ i ∂ν, T one i = 0 := by
    have hh := (integral_eq_zero_iff_of_nonneg (fun i => sq_nonneg ‖T one i‖)
      (hbound one hone).1).mp hi0
    filter_upwards [hh] with i hi
    simpa using hi
  refine ⟨hzero, ?_⟩
  intro ⟨R, hR, hinv⟩
  have hconst : ∀ᵐ x ∂μ, (1 : ℂ) = 0 := by
    filter_upwards [hinv one hone, hinv (fun _ => 0) ⟨fun _ _ _ => rfl, memLp_const 0⟩,
      hR (T one) (T (fun _ => 0)) (by
        filter_upwards [hzero, hsub one one hone hone] with i hi hs
        have heq : one - one = (fun _ => 0) := sub_self one
        rw [heq, hi, sub_zero] at hs
        exact hi.trans hs.symm)] with x h1 h0 he
    exact h1.symm.trans (he.trans h0)
  haveI : (ae μ).NeBot := ae_neBot.mpr hμ
  exact (one_ne_zero (α := ℂ)) hconst.exists.choose_spec
