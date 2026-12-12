import OMAStatements.S_mo_454050
namespace OMAProof_mo_454050
open OMA.S_mo_454050 MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section

lemma volterra (f : ℝ → ℝ) (C M T : ℝ) (hc : 0 < C) (hm : 0 ≤ M) (ht : 0 ≤ T)
    (hn : ∀ t, 0 ≤ f t) (hb : ∀ t ∈ Icc 0 T, f t ≤ M)
    (he : ∀ t ∈ Icc 0 T, f t ≤ C * ∫ s in Icc (0:ℝ) t, f s) :
    f T = 0 := by
  let k := 2*C
  have hk : 0 < k := by unfold k; positivity
  have step (n : ℕ) : ∀ t ∈ Icc 0 T, f t ≤ (1/2:ℝ)^n * M * Real.exp (k*t) := by
    induction n with
    | zero =>
      intro t hh
      rw [pow_zero,one_mul]
      exact (hb t hh).trans (le_mul_of_one_le_right hm
        (Real.one_le_exp_iff.mpr (mul_nonneg hk.le hh.1)))
    | succ n ih =>
      intro t hh
      have hi : IntegrableOn (fun s => (1/2:ℝ)^n * M * Real.exp (k*s)) (Icc 0 t) :=
        ContinuousOn.integrableOn_Icc (by fun_prop)
      have hle := integral_mono_of_nonneg (μ := volume.restrict (Icc (0:ℝ) t))
        (f := f) (Eventually.of_forall hn) hi (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact ih s ⟨hs.1,hs.2.trans hh.2⟩)
      refine (he t hh).trans ((mul_le_mul_of_nonneg_left hle hc.le).trans ?_)
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hh.1, intervalIntegral.integral_comp_mul_left
          Real.exp hk.ne',integral_exp,mul_zero,Real.exp_zero,smul_eq_mul]
      rw [pow_succ, show k = 2*C from rfl]
      have e : 0 ≤ (1/2:ℝ)^n * M := by positivity
      field_simp
      nlinarith
  have htend := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const M).mul_const (Real.exp (k*T))
  simp only [zero_mul] at htend
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun n =>
    step n T ⟨ht,le_rfl⟩)) (hn T)

variable {Ω H : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H]

lemma restrictedMeas [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (K : ℝ≥0 → ℝ → H → H)
    (hK : Measurable (fun p : ℝ≥0 × ℝ × H => K p.1 p.2.1 p.2.2))
    (T : ℝ≥0) (v : Iic T × Ω → H) (hv : StronglyMeasurable v) :
    StronglyMeasurable (fun z : Iic T × Ω =>
      ∫ s in Icc (0:ℝ) (z.1.val:ℝ), K z.1 s (v (⟨min s.toNNReal T,mem_Iic.mpr (min_le_right _ _)⟩,z.2))) := by
  let q := fun p : (Iic T × Ω) × ℝ =>
    K p.1.1.val p.2 (v (⟨min p.2.toNNReal T,mem_Iic.mpr (min_le_right _ _)⟩,p.1.2))
  have hq : Measurable q := by
    apply hK.comp (f := fun p : (Iic T × Ω) × ℝ =>
      (p.1.1.val,p.2,v (⟨min p.2.toNNReal T,mem_Iic.mpr (min_le_right _ _)⟩,p.1.2)))
    have hv' := hv.measurable
    fun_prop
  let S := {p : (Iic T × Ω) × ℝ | p.2 ∈ Icc (0:ℝ) (p.1.1.val:ℝ)}
  have hm : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
  have hi := (hq.indicator hm).stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hi using 1
  funext z
  rw [← integral_indicator measurableSet_Icc]
  congr 1


lemma progress [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (F : Filtration ℝ≥0 m) (K : ℝ≥0 → ℝ → H → H)
    (hK : Measurable (fun p : ℝ≥0 × ℝ × H => K p.1 p.2.1 p.2.2))
    (u : Proc Ω H) (hu : IsStronglyProgressive F u) :
    IsStronglyProgressive F (drift K u) := by
  intro T
  have h := restrictedMeas (m := F T) K hK T _ (hu T)
  convert h using 1
  · rfl
  funext z
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hst : s.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hs.1]
    exact hs.2.trans (NNReal.coe_le_coe.mpr z.1.property)
  simp [min_eq_left hst]

variable {μ : Measure Ω}

omit [NormedSpace ℝ H] [CompleteSpace H] in
lemma square (x y : H) : ‖x-y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  nlinarith [norm_sub_le x y, norm_nonneg (x-y), sq_nonneg (‖x‖ - ‖y‖)]

omit [NormedSpace ℝ H] [CompleteSpace H] in
lemma sqint {f : Ω → H} (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖^2) μ :=
  MemLp.integrable_norm_pow (p := 2) (by simpa using hf) (by norm_num)

omit [NormedSpace ℝ H] [CompleteSpace H] in
lemma boundEnergy (u v : Proc Ω H) (hu : Good μ u) (hv : Good μ v) (T : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, energy μ u v t ≤ M := by
  obtain ⟨a,ha⟩ := hu.2 T
  obtain ⟨b,hb⟩ := hv.2 T
  refine ⟨max 0 (2*a+2*b),le_max_left _ _,fun t ht => ?_⟩
  have fi := (sqint (hu.1 t)).const_mul (2:ℝ)
  have gi := (sqint (hv.1 t)).const_mul (2:ℝ)
  unfold energy
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (fi.add gi) (Eventually.of_forall fun ω => square (u t ω) (v t ω))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add fi gi,integral_const_mul,integral_const_mul]
  exact le_max_of_le_right (by linarith [ha t ht,hb t ht])

lemma unique {F : Filtration ℝ≥0 m} {K : ℝ≥0 → ℝ → H → H}
    {A u v : Proc Ω H} {W : Proc Ω H → Proc Ω H}
    (h : Estimates μ F K W) (pu : IsStronglyProgressive F u) (pv : IsStronglyProgressive F v)
    (hu : Mild μ A K W u) (hv : Mild μ A K W v) (T : ℝ≥0) :
    u T =ᵐ[μ] v T := by
  obtain ⟨C,hc,hcvg⟩ := h T
  obtain ⟨M,hm,hM⟩ := boundEnergy u v hu.1 hv.1 T
  have step (t : ℝ≥0) (ht : t ≤ T) :
      energy μ u v t ≤ (4*C) * ∫ s in Icc (0:ℝ) (t:ℝ), energy μ u v s.toNNReal := by
    obtain ⟨hi,hj,hd,hs⟩ := hcvg u v hu.1 hv.1 pu pv t ht
    obtain ⟨hi',hj',_,_⟩ := hcvg v u hv.1 hu.1 pv pu t ht
    have fi := (sqint (hi.sub hi')).const_mul (2:ℝ)
    have gi := (sqint (hj.sub hj')).const_mul (2:ℝ)
    unfold energy at hd hs ⊢
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (fi.add gi) ?_).trans ?_
    · filter_upwards [hu.2 t,hv.2 t] with ω h1 h2
      simp only [Pi.add_apply,Pi.sub_apply,h1,h2]
      rw [show (A t ω + drift K u t ω + W u t ω) - (A t ω + drift K v t ω + W v t ω)
          = (drift K u t ω - drift K v t ω) + (W u t ω - W v t ω) by abel]
      simpa only [sub_neg_eq_add,norm_neg] using square (drift K u t ω - drift K v t ω) (-(W u t ω - W v t ω))
    · simp only [Pi.add_apply]
      rw [integral_add fi gi,integral_const_mul,integral_const_mul]
      simp only [Pi.sub_apply]
      linarith
  have eq := volterra (fun t => energy μ u v t.toNNReal) (4*C) M T (by positivity) hm T.2
    (fun t => integral_nonneg fun _ => sq_nonneg _)
    (fun t ht => hM t.toNNReal (NNReal.coe_le_coe.mp (by
      rw [Real.coe_toNNReal _ ht.1];exact ht.2)))
    (fun t ht => by
      have hl := step t.toNNReal (NNReal.coe_le_coe.mp (by
        rw [Real.coe_toNNReal _ ht.1];exact ht.2))
      rw [Real.coe_toNNReal _ ht.1] at hl
      exact hl)
  rw [Real.toNNReal_coe] at eq
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (sqint ((hu.1.1 T).sub (hv.1.1 T)))).mp eq
  filter_upwards [hae] with ω hw
  simpa [sub_eq_zero] using hw

end
end OMAProof_mo_454050

open OMA.S_mo_454050 OMAProof_mo_454050 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_454050.main := by
  intro Ω H m _ _ _ _ _ _ μ _ F A K W hA hK
  have hd := progress F K hK
  refine ⟨hd,?_,?_⟩
  · intro u pu hu
    refine ⟨_,(pu.sub hA).sub (hd u pu),fun t => ?_⟩
    filter_upwards [hu.2 t] with ω h
    rw [h]
    abel
  · rintro h ⟨u,hp,hu⟩
    have pu := hp.isStronglyProgressive
    exact ⟨u,pu,hu,fun _ pv hv => unique h pu pv hu hv⟩

