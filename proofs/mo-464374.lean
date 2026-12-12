import OMAStatements.S_mo_464374
open MeasureTheory Filter Topology Set OMA.S_mo_464374

private lemma zeroAvg {X : Type} [MeasurableSpace X] (μ : Measure X)
    (S : ℕ → Set X) (hp : ∀ n, 0 < μ.real (S n)) (hf : ∀ n, μ (S n) ≠ ⊤)
    (ht : Tendsto (fun n => μ.real (S n)) atTop atTop)
    (g : X → ℝ) (hg : Measurable g) (B : ℝ) (hb : 0 ≤ B)
    (hu : ∀ᵐ x ∂μ, |g x| ≤ B)
    (hl : ∀ s : ℝ, 0 < s → μ {x | s < |g x|} < ⊤) :
    Tendsto (fun n => avg μ g (S n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b h
    exact Eventually.of_forall (fun n => h.trans_le
      (div_nonneg (integral_nonneg fun _ => abs_nonneg _) (hp n).le))
  intro b h
  let T := {x | b/2 < |g x|}
  have hT : MeasurableSet T := measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
  have htf : μ T ≠ ⊤ := (hl _ (half_pos h)).ne
  filter_upwards [ht.eventually (eventually_gt_atTop (μ.real T * B / (b/2)))] with n hn
  have hB : Integrable (fun _ => B) (μ.restrict (S n)) :=
    integrableOn_const (hf n)
  have hi : Integrable (fun x => |g x|) (μ.restrict (S n)) := by
    apply hB.mono' (continuous_abs.measurable.comp hg).aestronglyMeasurable
    simpa only [Function.comp_apply,Real.norm_eq_abs, abs_abs] using (ae_restrict_of_ae (s := S n) hu)
  have hconst : Integrable (fun _ => b/2) (μ.restrict (S n)) :=
    integrableOn_const (hf n)
  have hle := integral_mono_ae hi (hconst.add (hB.indicator hT))
  have hupp : (∫ x in S n, |g x| ∂μ) ≤
      (∫ x in S n, b/2 + T.indicator (fun _ => B) x ∂μ) := by
    apply hle
    filter_upwards [ae_restrict_of_ae hu] with x hx
    change |g x| ≤ b/2 + T.indicator (fun _ => B) x
    by_cases hx' : x ∈ T
    · rw [indicator_of_mem hx']
      linarith
    rw [indicator_of_notMem hx',add_zero]
    exact le_of_not_gt hx'
  rw [integral_add hconst (hB.indicator hT),setIntegral_const,
    integral_indicator_const B hT,smul_eq_mul,smul_eq_mul] at hupp
  have hrestrict : (μ.restrict (S n)).real T ≤ μ.real T := by
    rw [measureReal_def,Measure.restrict_apply hT]
    exact measureReal_mono inter_subset_left htf
  apply (div_lt_iff₀ (hp n)).mpr
  have hlt := (div_lt_iff₀ (half_pos h)).mp hn
  linarith [mul_le_mul_of_nonneg_right hrestrict hb]

theorem OMA.solution : type_of% @OMA.S_mo_464374.main := by
  intro X _ μ E hE hp hf ht q hq
  constructor
  · intro A ρ ha f hm θ C _ hθ hk t _
    apply Set.Subset.antisymm
    · rintro r ⟨a,hA,B,hB,hb,_,h⟩
      exact ⟨a,hA,B,hB,hb,trivial,h⟩
    rintro r ⟨a,hA,B,hB,hb,_,h⟩
    refine ⟨a,hA,B,hB,hb,?_,h⟩
    let g := fun x => f x - a x
    have hl (s : ℝ) (hs : 0 < s) : μ {x | s < |g x|} < ⊤ := by
      have hlim : Tendsto (fun v : ℝ => C * v ^ (θ-1)) atTop (𝓝 0) := by
        rw [show θ - 1 = -(1-θ) by ring]
        simpa using (tendsto_rpow_neg_atTop (y := 1-θ) (by linarith)).const_mul C
      obtain ⟨v,hv,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
        ((tendsto_order.mp hlim).2 (s/3) (by linarith))).exists
      obtain ⟨u,hu,D,_,hd,_,hh⟩ := hk v hv
      rw [Real.rpow_sub_one hv.ne',← mul_div_assoc,div_lt_iff₀ hv] at he
      have hd' : D < s/3 := by
        apply lt_of_mul_lt_mul_left _ hv.le
        linarith [(ha _ hu).2.1]
      refine lt_of_le_of_lt (measure_mono_ae ?_)
        (measure_union_lt_top ((ha _ hA).2.2 (s/3) (by linarith))
          ((ha _ hu).2.2 (s/3) (by linarith)))
      filter_upwards [hd] with x hx
      change s < |f x - a x| → s/3 < |a x| ∨ s/3 < |u x|
      intro hbad
      by_contra! hc
      have htri : |f x - a x| ≤ |f x - u x| + |u x| + |a x| := by
        refine (abs_sub _ _).trans (add_le_add_left ?_ _)
        simpa using abs_add_le (f x - u x) (u x)
      linarith [hc.1,hc.2]
    have hz (j : ℕ) : profile μ E g j = 0 :=
      (zeroAvg μ (E j) (hp j) (hf j) (ht j) g (hm.sub (ha _ hA).1) B hB hb hl).limsup_eq
    change extra μ E q g B
    simp only [extra,hz,Real.zero_rpow hq.ne',tsum_zero]
    exact ⟨summable_zero,Real.rpow_nonneg hB _⟩
  intro g c he B
  have hval (j : ℕ) : profile μ E g j = |c j| := by
    have eq (n : ℕ) : avg μ g (E j n) = |c j| := by
      unfold avg
      rw [setIntegral_congr_fun (hE j n) (show EqOn (fun x => |g x|)
        (fun _ => |c j|) (E j n) from fun x hx => congrArg abs (he j n x hx)),
        setIntegral_const,smul_eq_mul,mul_div_cancel_left₀ _ (hp j n).ne']
    exact (tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (eq n).symm))).limsup_eq
  simp only [extra,hval]



