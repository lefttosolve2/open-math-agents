import OMAStatements.S_mo_99036

open Set MeasureTheory intervalIntegral Filter
open scoped ContDiff Topology

namespace OMA.S_mo_99036

lemma sin_pos_interval {a b x : ℝ} (ha : 0 < a) (hb : b < Real.pi)
    (hx : x ∈ Icc a b) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hx.1) (hx.2.trans_lt hb)

noncomputable def weight (x : ℝ) : ℝ := 1 / Real.sin x ^ 2

noncomputable def integrand (a b : ℝ) (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / (Real.sin x ^ 2 * Real.sqrt (1 + (derivWithin r (Icc a b) x / r x) ^ 2))

lemma weight_cont {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi) :
    ContinuousOn weight (Icc a b) :=
  continuousOn_const.div (Real.continuous_sin.continuousOn.pow 2)
    fun _ hx => pow_ne_zero _ (sin_pos_interval ha hb hx).ne'

lemma weight_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    (∫ x in a..b, weight x) = Real.cot a - Real.cot b := by
  have hs : ∀ x ∈ uIcc a b, 0 < Real.sin x := by
    rw [uIcc_of_le hab]
    exact fun x hx => sin_pos_interval ha hb hx
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y => -(Real.cos y / Real.sin y)) (weight x) x := by
    intro x hx
    have hx' := (hs x hx).ne'
    have he : -((-Real.sin x * Real.sin x - Real.cos x * Real.cos x) / Real.sin x ^ 2) = weight x := by
      unfold weight
      rw [← neg_div]
      congr 1
      nlinarith [Real.sin_sq_add_cos_sq x]
    rw [← he]
    exact (((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx').neg)
  have hc : ContinuousOn weight (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact weight_cont ha hb
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [Real.cot_eq_cos_div_sin]
  ring

lemma integrand_cont {h a b : ℝ} {r : ℝ → ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < Real.pi) (hr : r ∈ admissible h a b) :
    ContinuousOn (integrand a b r) (Icc a b) := by
  rcases hr with ⟨hs, _, _, hp, _⟩
  have hs1 : ContDiffOn ℝ 1 r (Icc a b) := hs.of_le (by simp)
  have hd := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hs1).2
  have hq := hd.div hs.continuousOn (fun x hx => (hp x hx).ne')
  unfold integrand
  refine continuousOn_const.div ((Real.continuous_sin.continuousOn.pow 2).mul
    ((continuousOn_const.add (hq.pow 2)).sqrt)) ?_
  intro x hx
  have hh := sin_pos_interval ha hb hx
  positivity

lemma sqrt_ratio_ge (z : ℝ) : 1 ≤ Real.sqrt (1 + z ^ 2) := by
  simpa using Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg z) : (1 : ℝ) ≤ 1 + z ^ 2)

lemma integrand_le {a b : ℝ} {r : ℝ → ℝ} (x : ℝ) (hs : 0 < Real.sin x) :
    integrand a b r x ≤ weight x := by
  have hsq : 0 < Real.sin x ^ 2 := by positivity
  unfold integrand weight
  apply div_le_div_of_nonneg_left zero_le_one hsq
  simpa using mul_le_mul_of_nonneg_left (sqrt_ratio_ge (derivWithin r (Icc a b) x / r x)) hsq.le

lemma strict_objective {h a b : ℝ} {r : ℝ → ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b < Real.pi) (hr : r ∈ admissible h a b) :
    objective a b r < ∫ x in a..b, weight x := by
  have hs : ∀ x ∈ Icc a b, 0 < Real.sin x := fun x hx => sin_pos_interval ha hb hx
  change (∫ x in a..b, integrand a b r x) < _
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    (integrand_cont ha hab hb hr) (weight_cont ha hb)
    (fun x hx => integrand_le x (hs x (Ioc_subset_Icc_self hx))) ?_
  rcases hr with ⟨hc, hea, heb, hp, hbar⟩
  have hex : ∃ x ∈ Icc a b, derivWithin r (Icc a b) x ≠ 0 := by
    by_contra! hz
    have hd : DifferentiableOn ℝ r (Icc a b) := hc.differentiableOn (by simp)
    have hconst : ∀ y ∈ Icc a b, r y = r a := by
      intro y hy
      rcases hy.1.eq_or_lt with hy' | hy'
      · simp [← hy']
      have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc le_rfl hy.2
      have hD : ∀ x ∈ Ioo a y, HasDerivAt r (derivWithin r (Icc a b) x) x := by
        intro x hx
        have hin : x ∈ Ioo a b := ⟨hx.1, hx.2.trans_le hy.2⟩
        exact ((hd x (Ioo_subset_Icc_self hin)).hasDerivWithinAt).hasDerivAt
          (mem_of_superset (Ioo_mem_nhds hin.1 hin.2) Ioo_subset_Icc_self)
      obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope r (derivWithin r (Icc a b)) hy'
        (hc.continuousOn.mono hsub) hD
      rw [hz x (hsub (Ioo_subset_Icc_self hx)), eq_comm, div_eq_zero_iff] at he
      exact sub_eq_zero.mp (he.resolve_right (sub_ne_zero.mpr hy'.ne'))
    let m := (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b
    have hm : m ∈ Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hsa : a ∈ Icc 0 Real.pi := ⟨ha.le, hab.le.trans hb.le⟩
    have hsb : b ∈ Icc 0 Real.pi := ⟨ha.le.trans hab.le, hb.le⟩
    have hsm : (1 / 2 : ℝ) * Real.sin a + (1 / 2 : ℝ) * Real.sin b < Real.sin m :=
      strictConcaveOn_sin_Icc.2 hsa hsb hab.ne (by norm_num) (by norm_num) (by norm_num)
    rw [hconst b (right_mem_Icc.mpr hab.le)] at heb
    have hba := hbar m hm
    rw [hconst m hm] at hba
    have hm' := mul_lt_mul_of_pos_left hsm (hp a (left_mem_Icc.mpr hab.le))
    linarith [show r a * ((1 / 2 : ℝ) * Real.sin a + (1 / 2 : ℝ) * Real.sin b) = h by
      rw [mul_add, ← mul_left_comm (1 / 2 : ℝ), mul_left_comm (r a), hea, heb]
      ring]
  obtain ⟨x, hx, hd⟩ := hex
  refine ⟨x, hx, ?_⟩
  have hsq : 0 < Real.sin x ^ 2 := pow_pos (hs x hx) 2
  have hq := sq_pos_of_ne_zero (div_ne_zero hd (hp x hx).ne')
  have hrt : 1 < Real.sqrt (1 + (derivWithin r (Icc a b) x / r x) ^ 2) := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (lt_add_of_pos_right 1 hq)
  unfold integrand weight
  apply div_lt_div_of_pos_left zero_lt_one hsq
  simpa using mul_lt_mul_of_pos_left hrt hsq

lemma flat_curve {h a b δ : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hab : a < b) (hb : b < Real.pi) (hd : 0 < δ) :
    ∃ r ∈ admissible h a b, ∀ x ∈ Icc (a + δ) (b - δ),
      integrand a b r x = weight x := by
  let p (x : ℝ) := Real.smoothTransition ((x - a) / (δ / 2)) *
    Real.smoothTransition ((b - x) / (δ / 2))
  let r (x : ℝ) := (1 - p x) * (h / Real.sin x) + p x * (h / 2)
  have hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := fun x =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), by
      simpa only [one_mul] using mul_le_mul (Real.smoothTransition.le_one ((x - a) / (δ / 2)))
        (Real.smoothTransition.le_one ((b - x) / (δ / 2))) (Real.smoothTransition.nonneg _)
        (zero_le_one : (0 : ℝ) ≤ 1)⟩
  have hpa : p a = 0 := by simp [p]
  have hpb : p b = 0 := by simp [p]
  have hs : ∀ x ∈ Icc a b, 0 < Real.sin x := fun x hx => sin_pos_interval ha hb hx
  have hs' : ∀ x ∈ Icc a b, h / Real.sin x * Real.sin x = h :=
    fun x hx => div_mul_cancel₀ _ (hs x hx).ne'
  have hpD : ContDiff ℝ ∞ p := by
    apply ContDiff.mul <;> apply Real.smoothTransition.contDiff.comp <;> fun_prop
  have hR : ContDiffOn ℝ ∞ r (Icc a b) := by
    have hq : ContDiffOn ℝ ∞ (fun x => h / Real.sin x) (Icc a b) :=
      contDiffOn_const.div Real.contDiff_sin.contDiffOn (fun x hx => (hs x hx).ne')
    exact ((contDiffOn_const.sub hpD.contDiffOn).mul hq).add
      (hpD.contDiffOn.mul contDiffOn_const)
  refine ⟨r, ⟨hR, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [r, hpa] using hs' a (left_mem_Icc.mpr hab.le)
  · simpa [r, hpb] using hs' b (right_mem_Icc.mpr hab.le)
  · intro x hx
    have hq : 0 < h / Real.sin x := div_pos hh (hs x hx)
    rcases (hp x).1.eq_or_lt with he | he
    · simpa [r, ← he] using hq
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hp x).2) hq.le)
        (mul_pos he (half_pos hh))
  · intro x hx
    have hhalf : h / 2 * Real.sin x ≤ h := by
      calc
        _ ≤ h / 2 * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one x) (by positivity)
        _ ≤ h := by linarith
    calc
      r x * Real.sin x = (1 - p x) * (h / Real.sin x * Real.sin x) +
          p x * (h / 2 * Real.sin x) := by dsimp [r]; ring
      _ ≤ (1 - p x) * h + p x * h := by
        rw [hs' x hx]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hhalf (hp x).1)
      _ = h := by ring
  · intro x hx
    have hm : Ioo (a + δ / 2) (b - δ / 2) ∈ 𝓝 x :=
      Ioo_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    have hEq : r =ᶠ[𝓝 x] fun _ => h / 2 := by
      filter_upwards [hm] with y hy
      have hleft : 1 ≤ (y - a) / (δ / 2) := (le_div_iff₀ (half_pos hd)).mpr (by linarith [hy.1])
      have hright : 1 ≤ (b - y) / (δ / 2) := (le_div_iff₀ (half_pos hd)).mpr (by linarith [hy.2])
      simp [r, p, Real.smoothTransition.one_of_one_le hleft,
        Real.smoothTransition.one_of_one_le hright]
    have hz : derivWithin r (Icc a b) x = 0 := by
      rw [hEq.derivWithin_eq_of_nhds]
      simp
    simp [integrand, weight, hz]

lemma approx_objective {h a b ε : ℝ} (hh : 0 < h) (ha : 0 < a)
    (hab : a < b) (hb : b < Real.pi) (he : 0 < ε) :
    ∃ r ∈ admissible h a b, (∫ x in a..b, weight x) - ε < objective a b r := by
  have hw := weight_cont ha (a := a) (b := b) hb
  obtain ⟨m, hm⟩ := (isCompact_Icc.image_of_continuousOn hw).bddAbove
  let M := max 1 m
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hW : ∀ x ∈ Icc a b, weight x ≤ M := fun x hx =>
    (hm (mem_image_of_mem weight hx)).trans (le_max_right _ _)
  let δ := min ((b - a) / 4) (ε / (4 * M))
  have hd : 0 < δ := lt_min (by linarith) (div_pos he (by positivity))
  have hd' : δ ≤ (b - a) / 4 := min_le_left _ _
  have hε : δ * (4 * M) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let c := a + δ
  let d := b - δ
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have hdb : d ≤ b := by dsimp [d]; linarith
  obtain ⟨r, hr, hf⟩ := flat_curve hh ha hab hb hd
  refine ⟨r, hr, ?_⟩
  let g := integrand a b r
  change (∫ x in a..b, weight x) - ε < ∫ x in a..b, g x
  have hg : ContinuousOn g (Icc a b) := integrand_cont ha hab hb hr
  have hInt (f : ℝ → ℝ) (hF : ContinuousOn f (Icc a b)) {u v : ℝ}
      (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) : IntervalIntegrable f volume u v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hF.mono (Icc_subset_Icc hu hv)
  have hsplit (f : ℝ → ℝ) (hF : ContinuousOn f (Icc a b)) :
      (∫ x in a..c, f x) + (∫ x in c..d, f x) + (∫ x in d..b, f x) = ∫ x in a..b, f x := by
    rw [integral_add_adjacent_intervals (hInt f hF le_rfl (hcd.trans hdb) hac)
      (hInt f hF hac hdb hcd), integral_add_adjacent_intervals
      (hInt f hF le_rfl hdb (hac.trans hcd)) (hInt f hF (hac.trans hcd) le_rfl hdb)]
  have hcore : (∫ x in c..d, g x) = ∫ x in c..d, weight x := by
    apply integral_congr
    rw [uIcc_of_le hcd]
    exact hf
  have hnon (u v : ℝ) (huv : u ≤ v) : 0 ≤ ∫ x in u..v, g x :=
    integral_nonneg huv (fun _ _ => by unfold g integrand; positivity)
  have hbound (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :
      (∫ x in u..v, weight x) ≤ (v - u) * M := by
    simpa using integral_mono_on huv (hInt weight hw hu hv huv)
      (continuous_const.intervalIntegrable u v : IntervalIntegrable (fun _ => M) volume u v)
      (fun x hx => hW x (Icc_subset_Icc hu hv hx))
  have hL := hbound a c le_rfl (hcd.trans hdb) hac
  have hR := hbound d b (hac.trans hcd) le_rfl hdb
  have hc' : c - a = δ := by dsimp [c]; ring
  have hd'' : b - d = δ := by dsimp [d]; ring
  rw [hc'] at hL
  rw [hd''] at hR
  linarith [hsplit weight hw, hsplit g hg, hcore, hnon a c hac, hnon d b hdb]

end OMA.S_mo_99036

open OMA.S_mo_99036

theorem OMA.solution : type_of% @OMA.S_mo_99036.main := by
  intro h a b hh ha hab hb
  dsimp only
  let V := objective a b '' admissible h a b
  change sSup V = Real.cot a - Real.cot b ∧ sSup V ∉ V
  have hu : ∀ v ∈ V, v < Real.cot a - Real.cot b := by
    rintro _ ⟨r, hr, rfl⟩
    rw [← weight_integral ha hab.le hb]
    exact strict_objective ha hab hb hr
  have hB : BddAbove V := ⟨_, fun v hv => (hu v hv).le⟩
  have hn : V.Nonempty := by
    obtain ⟨r, hr, _⟩ := approx_objective hh ha hab hb (zero_lt_one : (0 : ℝ) < 1)
    exact ⟨_, r, hr, rfl⟩
  have hS : sSup V = Real.cot a - Real.cot b := by
    apply le_antisymm (csSup_le hn fun v hv => (hu v hv).le)
    by_contra! hf
    obtain ⟨r, hr, hlt⟩ := approx_objective hh ha hab hb (half_pos (sub_pos.mpr hf))
    have hrV : objective a b r ∈ V := ⟨r, hr, rfl⟩
    have hm := le_csSup hB hrV
    rw [weight_integral ha hab.le hb] at hlt
    linarith
  exact ⟨hS, fun hm => (hu _ hm).ne hS⟩
