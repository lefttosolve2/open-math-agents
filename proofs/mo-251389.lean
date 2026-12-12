import OMAStatements.S_mo_251389
namespace OMAProof_mo_251389
open OMA.S_mo_251389 MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section

variable {Ω H K : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace K]

lemma contraction (μ : Measure Ω) (Y X : Ω → H) (φ : H → K) (hφ : Measurable φ) :
    KL μ (φ ∘ Y) (φ ∘ X) ≤ KL μ Y X := by
  refine iSup_le fun f => iSup_le fun ⟨hf,c,hc⟩ =>
    le_iSup_of_le (f ∘ φ) (le_iSup_of_le ⟨hf.comp hφ,c,fun x => hc (φ x)⟩ le_rfl)

lemma invariant (μ : Measure Ω) (Y X : Ω → H) (φ : H ≃ᵐ K) :
    KL μ (φ ∘ Y) (φ ∘ X) = KL μ Y X := by
  refine le_antisymm (contraction μ Y X φ φ.measurable) ?_
  simpa [Function.comp_def] using
    contraction μ (φ ∘ Y) (φ ∘ X) φ.symm φ.symm.measurable

lemma tailMeas (r : ℝ) : MeasurableSet (tail r) :=
  measurableSet_lt measurable_const continuous_id.abs.measurable

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma positive (ht : ∀ r : ℝ, 0 < μ.real (tail r))
    (φ : ℝ ≃ᵐ ℝ) (g : ℝ → ℝ) (h : allowed μ φ g) : 0 < cost μ φ g := by
  obtain ⟨r,hr⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.image
    h.1.continuous.abs).bddAbove
  have bound : ∀ᵐ x ∂μ, |g x| ≤ r := by
    filter_upwards [h.2.2] with x hx
    unfold penalty at hx
    have h1 := expNegInvGlue.zero_iff_nonpos.mp
      (le_antisymm hx (expNegInvGlue.nonneg _))
    refine hr ⟨φ.symm (g x), ⟨?_,?_⟩,by simp⟩
    · nlinarith [sq_nonneg (φ.symm (g x) + 1)]
    · nlinarith [sq_nonneg (φ.symm (g x) - 1)]
  let f : ℝ → ℝ := (tail r).indicator fun _ => -1
  have hf : Measurable f ∧ ∃ c : ℝ, ∀ x, |f x| ≤ c := by
    refine ⟨measurable_const.indicator (tailMeas r), 1, fun x => ?_⟩
    by_cases hx : x ∈ tail r <;> simp [f,hx]
  have eq : (∫ x, (f (g x) + 1 - Real.exp (f x)) ∂μ) =
      μ.real (tail r) * (1 - Real.exp (-1)) := by
    rw [← smul_eq_mul, ← integral_indicator_const _ (tailMeas r)]
    apply integral_congr_ae
    filter_upwards [bound] with x hx
    have hg : g x ∉ tail r := not_lt.mpr hx
    by_cases hb : x ∈ tail r <;> simp [f,hg,hb]
  have pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  unfold cost
  change 0 < KL μ (φ ∘ g) (φ ∘ (id : ℝ → ℝ)) ^ 2
  rw [invariant]
  refine pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt ?_))
  refine lt_of_lt_of_le ?_ (le_iSup_of_le f (le_iSup_of_le hf le_rfl))
  exact ENNReal.ofReal_pos.mpr (eq.symm ▸ mul_pos (ht r) pos)

omit [IsProbabilityMeasure μ] in
lemma dilate (r : ℝ) (hr : 0 < r) :
    allowed μ (MeasurableEquiv.mulLeft₀ r hr.ne') (foldTail r) := by
  refine ⟨?_, Measurable.ite (tailMeas r) measurable_const measurable_id, ?_⟩
  · change ContDiff ℝ 2 (fun x : ℝ => r * x)
    exact contDiff_const.mul contDiff_id
  apply Eventually.of_forall
  intro x
  change expNegInvGlue ((r⁻¹ * foldTail r x)^2 - 1) ≤ 0
  apply le_of_eq
  apply expNegInvGlue.zero_of_nonpos
  have h : |foldTail r x| ≤ r := by
    unfold foldTail
    split_ifs with hx
    · simpa using hr.le
    · exact le_of_not_gt hx
  have b : |r⁻¹ * foldTail r x| ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
    exact h
  nlinarith [sq_abs (r⁻¹ * foldTail r x),abs_nonneg (r⁻¹ * foldTail r x)]

lemma expTwice (a : ℝ) : 2*a ≤ Real.exp a := by
  have ha : Real.exp a = (Real.exp (a/2))^2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [ha]
  nlinarith [Real.add_one_le_exp (a/2),sq_nonneg (Real.exp (a/2) - 2)]


lemma upper (r : ℝ) (hr : 0 < r) (ht : μ.real (tail r) ≤ μ.real {0}) :
    KL μ (foldTail r) id ≤ ENNReal.ofReal (2 * μ.real (tail r)) := by
  refine iSup_le fun f => iSup_le fun _ => ENNReal.ofReal_le_ofReal ?_
  let F : ℝ → ℝ := fun x => f (foldTail r x) + 1 - Real.exp (f x)
  change (∫ x, F x ∂μ) ≤ _
  have tm := tailMeas r
  have zm : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
  let d := max (f 0 - 1) 0
  have hd : 0 ≤ d := le_max_right _ _
  have hub : f 0 + 1 ≤ 2 + d := by linarith [show f 0 - 1 ≤ d from le_max_left _ _]
  have hgap : f 0 + 1 - Real.exp (f 0) ≤ -d := by
    rw [le_neg]
    exact max_le (by linarith [expTwice (f 0)]) (by linarith [Real.add_one_le_exp (f 0)])
  have hm : F ≤ (tail r).indicator (fun _ => 2 + d) - ({0} : Set ℝ).indicator (fun _ => d) := by
    intro x
    simp only [Pi.sub_apply, F]
    by_cases h : r < |x|
    · have hx : x ≠ 0 := by intro he; simp [he] at h; linarith
      rw [indicator_of_mem (show x ∈ tail r from h), indicator_of_notMem (show x ∉ ({0} : Set ℝ) from hx)]
      simp only [foldTail, if_pos h]
      linarith [Real.exp_pos (f x)]
    · rw [indicator_of_notMem (show x ∉ tail r from h)]
      simp only [foldTail, if_neg h]
      by_cases hx : x = 0
      · simpa [hx] using hgap
      · rw [indicator_of_notMem (show x ∉ ({0} : Set ℝ) from hx)]
        linarith [Real.add_one_le_exp (f x)]
  by_cases hi : Integrable F μ
  · have ha := (integrable_const (μ := μ) (2 + d)).indicator tm
    have hb := (integrable_const (μ := μ) d).indicator zm
    refine (integral_mono hi (ha.sub hb) hm).trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub ha hb, integral_indicator_const _ tm, integral_indicator_const _ zm,
        smul_eq_mul, smul_eq_mul]
    nlinarith
  · rw [integral_undef hi]
    exact mul_nonneg (by norm_num) measureReal_nonneg

lemma vanish : Tendsto (fun n : ℕ => μ.real (tail n)) atTop (𝓝 0) := by
  have hmono : Antitone (fun n : ℕ => tail n) := by
    intro i j hij x hx
    exact lt_of_le_of_lt (show (i:ℝ) ≤ (j:ℝ) from Nat.cast_le.mpr hij) (show (j:ℝ) < |x| from hx)
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun n : ℕ => (tailMeas n).nullMeasurableSet) hmono ⟨0,measure_ne_top _ _⟩
  have empty : (⋂ n : ℕ, tail n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact (not_lt.mpr hn.le) (mem_iInter.mp hx n)
  rw [empty,measure_empty] at h
  simpa [Measure.real,Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp h

end
end OMAProof_mo_251389

open OMAProof_mo_251389 OMA.S_mo_251389 MeasureTheory Filter
open scoped ENNReal Topology ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_251389.main := by
  refine ⟨?_, expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const), ?_⟩
  · intro Ω H K mΩ mH mK μ _ X A
    apply le_antisymm
    · refine le_iInf fun g => le_iInf fun ⟨φ,h⟩ =>
        iInf_le_of_le φ (iInf_le_of_le g (iInf_le_of_le h ?_))
      rw [invariant]
    · refine le_iInf fun φ => le_iInf fun g => le_iInf fun h =>
        iInf_le_of_le g (iInf_le_of_le ⟨φ,h⟩ ?_)
      rw [invariant]
  intro μ _ h0 ht
  have seq : ∀ r : ℝ, ∀ hr : 0 < r, μ.real (tail r) ≤ μ.real {0} →
      allowed μ (MeasurableEquiv.mulLeft₀ r hr.ne') (foldTail r) ∧
      cost μ (MeasurableEquiv.mulLeft₀ r hr.ne') (foldTail r) ≤
        (ENNReal.ofReal (2 * μ.real (tail r))) ^ 2 := by
    intro r hr hb
    refine ⟨dilate μ r hr,?_⟩
    let φ := MeasurableEquiv.mulLeft₀ r hr.ne'
    change KL μ (φ ∘ foldTail r) (φ ∘ (id : ℝ → ℝ)) ^ 2 ≤ _
    rw [invariant]
    exact pow_le_pow_left' (upper μ r hr hb) _
  refine ⟨positive μ ht,seq,le_antisymm ?_ bot_le⟩
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * μ.real (tail n)) ^ 2) atTop (𝓝 0) := by
    have eq : ∀ n : ℕ, ENNReal.ofReal (2 * μ.real (tail n)) ^ 2 =
        ENNReal.ofReal ((2 * μ.real (tail n)) ^ 2) := by
      intro n
      exact (ENNReal.ofReal_pow (mul_nonneg (by norm_num) measureReal_nonneg) 2).symm
    simp_rw [eq]
    simpa using ENNReal.tendsto_ofReal (((vanish μ).const_mul 2).pow 2)
  apply ge_of_tendsto hlim
  filter_upwards [(vanish μ).eventually (gt_mem_nhds h0),eventually_gt_atTop 0] with n hn hn0
  obtain ⟨h,h'⟩ := seq n (by exact_mod_cast hn0) (le_of_lt hn)
  exact iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le h h'))

