import OMAStatements.S_mo_282719

open MeasureTheory Filter Topology
namespace OMA.S_mo_282719
noncomputable section

private def shift (r : ℝ) : G := ⟨(((1,0),(0,1)),(r,0)), by norm_num⟩

private def half (r : ℝ) (x : X) : ℂ :=
  if x.2 ≠ 0 ∧ 0 < x.1.1 / x.2 + r then 1 else 0

private theorem half_shift_eq (r : ℝ) : half 0 ∘ act (shift r) = half r := by
  funext x
  by_cases h : x.2 = 0
  · simp [half, act, shift, h]
  · simp [half, act, shift, h, add_div]

variable {μ : Measure X} [IsFiniteMeasure μ]

private theorem half_mem (r : ℝ) : ProjectiveL2 μ (half r) := by
  constructor
  · intro c hc x
    simp [half, smul_eq_mul, hc, mul_div_mul_left _ _ hc]
  · have hs : MeasurableSet {x : X | x.2 ≠ 0 ∧ 0 < x.1.1 / x.2 + r} :=
      (measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        (measurableSet_lt (show Measurable (fun _ : X => (0 : ℝ)) from measurable_const)
          (show Measurable (fun x : X => x.1.1 / x.2 + r) by fun_prop))
    have hm := (memLp_const (μ := μ) (p := 2) (1 : ℂ)).indicator hs
    have eq : half r = Set.indicator {x : X | x.2 ≠ 0 ∧ 0 < x.1.1 / x.2 + r}
        (fun _ => (1 : ℂ)) := by
      funext x
      by_cases hx : x.2 ≠ 0 ∧ 0 < x.1.1 / x.2 + r
      · rw [Set.indicator_of_mem (show x ∈ {y : X | y.2 ≠ 0 ∧ 0 < y.1.1 / y.2 + r} from hx)]
        unfold half
        split <;> first | rfl | contradiction
      · rw [Set.indicator_of_notMem (show x ∉ {y : X | y.2 ≠ 0 ∧ 0 < y.1.1 / y.2 + r} from hx)]
        unfold half
        split <;> first | rfl | contradiction
    rw [eq]
    exact hm

omit [IsFiniteMeasure μ] in
private theorem diff_mem {f h : X → ℂ} (hf : ProjectiveL2 μ f) (hh : ProjectiveL2 μ h) :
    ProjectiveL2 μ (f - h) :=
  ⟨fun c hc x => by simp [hf.1 c hc x, hh.1 c hc x], hf.2.sub hh.2⟩

private def err (n : ℕ) : X → ℂ := (fun _ => 1) - (half n - half (-(n : ℝ)))

private theorem err_mem (n : ℕ) : ProjectiveL2 μ (err n) :=
  diff_mem ⟨fun _ _ _ => rfl, memLp_const _⟩ (diff_mem (half_mem _) (half_mem _))

private theorem vanish (hz : ∀ᵐ x ∂μ, x.2 ≠ 0) :
    Tendsto (fun n => ∫ x, ‖err n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ‖err n x‖ ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (4 : ℝ))
    (fun n => (err_mem n).2.aestronglyMeasurable.norm.pow 2) (integrable_const _)
  have hb : ∀ n, ∀ᵐ x ∂μ, ‖‖err n x‖ ^ 2‖ ≤ (4 : ℝ) := by
    intro n
    filter_upwards with x
    simp only [err, Pi.sub_apply, half]
    split_ifs <;> norm_num [show (1 : ℂ) - -1 = 2 by norm_num]
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => ‖err n x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hz] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop |x.1.1 / x.2|)] with n hn
    obtain ⟨ha, hb'⟩ := abs_lt.mp hn
    simp [err, half, hx, show 0 < x.1.1 / x.2 + (n : ℝ) by linarith,
      show ¬ 0 < x.1.1 / x.2 + -(n : ℝ) by linarith]
  simpa using h hb hl

private theorem fixed {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : G → V →L[ℂ] V} (hi : Irred A) {v : V} (hv : v ≠ 0)
    (hf : ∀ g, A g v = v) (g : G) (w : V) : A g w = w := by
  let W := Submodule.span ℂ {v}
  have he : ∀ a, ∀ u ∈ W, A a u = u := by
    intro a u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, hf]
  rcases hi.2 W W.closed_of_finiteDimensional
    (fun a u hu => by rwa [he a u hu]) with h | h
  · have hm : v ∈ W := Submodule.subset_span (Set.mem_singleton v)
    exact (hv (by simpa [h] using hm)).elim
  · exact he g w (by simp [h])

end
end OMA.S_mo_282719

open OMA.S_mo_282719

theorem OMA.solution : type_of% @OMA.S_mo_282719.main := by
  intro μ _ hμ hz I _ ν V _ _ A T C hi hb hs ht
  let one : X → ℂ := fun _ => 1
  have ho : ProjectiveL2 μ one := ⟨fun _ _ _ => rfl, memLp_const _⟩
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense G
  have hD : ∀ᵐ i ∂ν, ∀ g ∈ D, A i g (T one i) = T one i := by
    apply (ae_ball_iff hc).mpr
    intro g _
    filter_upwards [ht g one ho ho] with i h
    exact h.symm
  have hshift (r : ℝ) : ∀ᵐ i ∂ν, T (half r) i = A i (shift r) (T (half 0) i) := by
    rw [← half_shift_eq r]
    exact ht _ _ (half_mem _) (by rw [half_shift_eq]; exact half_mem _)
  have lower (n : ℕ) : (∫ i, ‖T one i‖ ^ 2 ∂ν) ≤ C * ∫ x, ‖err n x‖ ^ 2 ∂μ := by
    refine le_trans (integral_mono_ae (hb one ho).1 (hb _ (err_mem n)).1 ?_)
      (hb _ (err_mem n)).2
    filter_upwards [hi, hD, hshift n, hshift (-(n : ℝ)),
      hs one _ ho (diff_mem (half_mem n) (half_mem (-(n : ℝ)))),
      hs _ _ (half_mem n) (half_mem (-(n : ℝ)))] with i hir hfix hp hm he hdif
    change ‖T one i‖ ^ 2 ≤ ‖T (one - (half n - half (-(n : ℝ)))) i‖ ^ 2
    by_cases hv : T one i = 0
    · rw [hv, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    have hall : ∀ g, A i g (T one i) = T one i :=
      fun g => congrFun (Continuous.ext_on hd (hir.1 (T one i)) continuous_const hfix) g
    rw [he, hdif, hp, hm, fixed hir hv hall, fixed hir hv hall, sub_self, sub_zero]
  have hle : (∫ i, ‖T one i‖ ^ 2 ∂ν) ≤ 0 := by
    simpa using ge_of_tendsto ((vanish hz).const_mul C) (Eventually.of_forall lower)
  have heq := le_antisymm hle (integral_nonneg fun i => sq_nonneg _)
  have zero : ∀ᵐ i ∂ν, T one i = 0 := by
    have ha := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun i => sq_nonneg _) (hb one ho).1).mp heq
    filter_upwards [ha] with i h
    simpa using h
  refine ⟨zero, ?_⟩
  rintro ⟨R, hR, hr⟩
  have zh : ProjectiveL2 μ (one - one) := diff_mem ho ho
  have same : ∀ᵐ i ∂ν, T one i = T (one - one) i := by
    filter_upwards [zero, hs one one ho ho] with i h h'
    rw [h', sub_self, h]
  have bad := (hr one ho).symm.trans ((hR _ _ same).trans (hr _ zh))
  have := ae_neBot.mpr hμ
  obtain ⟨x, hx⟩ := bad.exists
  simp [one] at hx

