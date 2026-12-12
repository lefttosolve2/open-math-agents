import OMAStatements.S_mo_423301

namespace OMA.S_mo_423301
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff

private noncomputable def cutoff (k x : ℝ) : ℝ := 1 - Real.exp (-k * x)

private theorem deriv_cutoff (k x : ℝ) :
    deriv (cutoff k) x = k * Real.exp (-k * x) := by
  have h : HasDerivAt (fun y : ℝ => -k * y) (-k) x := by
    simpa using (hasDerivAt_id x).const_mul (-k)
  have h' := (h.exp.const_sub 1).deriv
  change deriv (cutoff k) x = _
  rw [show cutoff k = (fun y : ℝ => 1 - Real.exp (-k * y)) from rfl, h']
  ring

private theorem deriveriv_cutoff (k x : ℝ) :
    deriv (deriv (cutoff k)) x = -(k ^ 2) * Real.exp (-k * x) := by
  have h : HasDerivAt (fun y : ℝ => -k * y) (-k) x := by
    simpa using (hasDerivAt_id x).const_mul (-k)
  rw [show deriv (cutoff k) = (fun y => k * Real.exp (-k * y)) from funext (deriv_cutoff k),
    (h.exp.const_mul k).deriv]
  ring

private theorem cutoff_bounds {k x : ℝ} (hk : 0 ≤ k) (hx : 0 < x) :
    0 ≤ cutoff k x ∧ cutoff k x ≤ 1 := by
  have he : Real.exp (-k * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact ⟨sub_nonneg.mpr he, sub_le_self 1 (Real.exp_nonneg _)⟩

private theorem cutoff_test {k : ℝ} (hk : 0 ≤ k) : Test (cutoff k) := by
  refine ⟨?_, by simp [cutoff], 1 + k + k ^ 2, ?_⟩
  · have hc : ContDiff ℝ 2 (cutoff k) := by unfold cutoff; fun_prop
    exact hc.contDiffOn
  intro x hx
  have he : Real.exp (-k * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h₁ := mul_le_of_le_one_right hk he
  have h₂ := mul_le_of_le_one_right (sq_nonneg k) he
  rw [deriv_cutoff, deriveriv_cutoff, abs_of_nonneg (cutoff_bounds hk hx).1,
    abs_of_nonneg (by positivity : 0 ≤ k * Real.exp (-k * x)),
    abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k), abs_of_pos (Real.exp_pos _)]
  exact ⟨by linarith [(cutoff_bounds hk hx).2, sq_nonneg k], by linarith [sq_nonneg k], by linarith⟩

theorem mass_le_one {a b : ℝ → ℝ → ℝ} {ρ : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hρ : Integrable ρ spatial) (hρ₀ : ∀ x > 0, 0 ≤ ρ x) (hρ₁ : ∫ x, ρ x ∂spatial = 1)
    (hp : Weak a b ρ p) {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (ha : ∀ s ≥ 0, ∀ x > 0, α ≤ a s x) (hb : ∀ s ≥ 0, ∀ x > 0, b s x ≤ B)
    {t : ℝ} (ht : 0 ≤ t) : (∫⁻ x, ENNReal.ofReal (p t x) ∂spatial) ≤ 1 := by
  have hsp : ∀ᵐ x ∂spatial, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hti : ∀ᵐ s ∂volume.restrict (Ioc 0 t), 0 ≤ s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => hs.1.le
  let k (n : ℕ) := (B + 1) / α + n
  have hk (n : ℕ) : 0 ≤ k n := by dsimp [k]; positivity
  have hBk (n : ℕ) : B ≤ α * k n := by
    dsimp [k]
    have hcancel : α * ((B + 1) / α) = B + 1 := by field_simp
    rw [mul_add, hcancel]
    nlinarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n)]
  let F (n : ℕ) (x : ℝ) := ENNReal.ofReal (cutoff (k n) x * p t x)
  have hmeas (n : ℕ) : AEMeasurable (F n) spatial := by
    have hm : Measurable (p t) := hp.1.comp (measurable_const.prodMk measurable_id)
    have hc : Continuous (cutoff (k n)) := by unfold cutoff; fun_prop
    exact (hc.measurable.mul hm).ennreal_ofReal.aemeasurable
  have hFm : ∀ᵐ x ∂spatial, Monotone (fun n => F n x) := by
    filter_upwards [hsp] with x hx
    intro i j hij
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (hp.2.1 t ht x hx)
    have hki : k i ≤ k j := by dsimp [k]; exact add_le_add_right (Nat.cast_le.mpr hij) _
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
  have hFl : ∀ᵐ x ∂spatial, Tendsto (fun n => F n x) atTop (𝓝 (ENNReal.ofReal (p t x))) := by
    filter_upwards [hsp] with x hx
    have hkn : Tendsto k atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have hlin : Tendsto (fun n : ℕ => -k n * x) atTop atBot := by
      simpa [neg_mul, mul_neg] using hkn.atTop_mul_const_of_neg (neg_lt_zero.mpr hx)
    have he := Real.tendsto_exp_atBot.comp hlin
    have hcut : Tendsto (fun n => cutoff (k n) x) atTop (𝓝 1) := by
      simpa [cutoff, Function.comp_def] using tendsto_const_nhds.sub he (a := (1 : ℝ))
    simpa [F, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hcut.mul_const (p t x))
  have hbound (n : ℕ) : (∫⁻ x, F n x ∂spatial) ≤ 1 := by
    obtain ⟨hit, hia, _, hweak⟩ := hp.2.2 t ht (cutoff (k n)) (cutoff_test (hk n))
    have hnonpos : (∫ s in Ioc 0 t, ∫ x, act a b (cutoff (k n)) s x * p s x ∂spatial) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hti] with s hs
      apply integral_nonpos_of_ae
      filter_upwards [hsp] with x hx
      apply mul_nonpos_of_nonpos_of_nonneg _ (hp.2.1 s hs x hx)
      unfold act
      rw [deriv_cutoff, deriveriv_cutoff]
      have hba : b s x ≤ a s x * k n :=
        (hb s hs x hx).trans ((hBk n).trans (mul_le_mul_of_nonneg_right (ha s hs x hx) (hk n)))
      rw [show b s x * (k n * Real.exp (-k n * x)) +
          a s x * (-(k n ^ 2) * Real.exp (-k n * x)) =
          (b s x - a s x * k n) * (k n * Real.exp (-k n * x)) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba) (by positivity [hk n])
    have hiref : Integrable (fun x => cutoff (k n) x * ρ x) spatial := by
      apply hρ.mono'
      · have hc : Continuous (cutoff (k n)) := by unfold cutoff; fun_prop
        exact hc.aestronglyMeasurable.mul hρ.aestronglyMeasurable
      · filter_upwards [hsp] with x hx
        have hcut := cutoff_bounds (hk n) hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcut.1 (hρ₀ x hx))]
        simpa using mul_le_of_le_one_left (hρ₀ x hx) hcut.2
    have href : (∫ x, cutoff (k n) x * ρ x ∂spatial) ≤ 1 := by
      rw [← hρ₁]
      apply integral_mono_ae hiref hρ
      filter_upwards [hsp] with x hx
      exact mul_le_of_le_one_left (hρ₀ x hx) (cutoff_bounds (hk n) hx).2
    have hreal : (∫ x, cutoff (k n) x * p t x ∂spatial) ≤ 1 := by
      linarith
    have hnn : 0 ≤ᵐ[spatial] fun x => cutoff (k n) x * p t x := by
      filter_upwards [hsp] with x hx
      exact mul_nonneg (cutoff_bounds (hk n) hx).1 (hp.2.1 t ht x hx)
    simpa [F, ← ofReal_integral_eq_lintegral_ofReal hit hnn] using
      (ENNReal.ofReal_le_ofReal hreal)
  exact le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone hmeas hFm hFl)
    (Eventually.of_forall hbound)

private theorem integrable_of_mass {p : ℝ → ℝ → ℝ} {t : ℝ}
    (hm : Measurable (Function.uncurry p)) (hn : ∀ x > 0, 0 ≤ p t x)
    (hs : (∫⁻ x, ENNReal.ofReal (p t x) ∂spatial) ≤ 1) :
    Integrable (p t) spatial ∧ (∫ x, p t x ∂spatial) ≤ 1 := by
  have hmeas : Measurable (p t) := hm.comp (measurable_const.prodMk measurable_id)
  have hnn : 0 ≤ᵐ[spatial] p t :=
    (ae_restrict_mem measurableSet_Ioi).mono hn
  have hi : Integrable (p t) spatial :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2
      (lt_of_le_of_lt hs ENNReal.one_lt_top)⟩
  have hle : ENNReal.ofReal (∫ x, p t x ∂spatial) ≤ ENNReal.ofReal 1 := by
    simpa [ofReal_integral_eq_lintegral_ofReal hi hnn] using hs
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hle⟩

private theorem bounded_pairing {f p : ℝ → ℝ} {C : ℝ}
    (hfm : AEStronglyMeasurable f spatial) (hp : Integrable p spatial)
    (hp₀ : 0 ≤ᵐ[spatial] p) (hp₁ : (∫ x, p x ∂spatial) ≤ 1)
    (hC : 0 ≤ C) (hf : ∀ᵐ x ∂spatial, |f x| ≤ C) :
    |∫ x, f x * p x ∂spatial| ≤ C := by
  have hi : Integrable (fun x => f x * p x) spatial := by
    apply (hp.const_mul C).mono' (hfm.mul hp.aestronglyMeasurable)
    filter_upwards [hp₀, hf] with x hpx hfx
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpx] using
      mul_le_mul_of_nonneg_right hfx hpx
  calc
    |∫ x, f x * p x ∂spatial| ≤ ∫ x, |f x * p x| ∂spatial :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x, C * p x ∂spatial := by
      apply integral_mono_ae hi.abs (hp.const_mul C)
      filter_upwards [hp₀, hf] with x hx hfx
      simpa [abs_mul, abs_of_nonneg hx] using mul_le_mul_of_nonneg_right hfx hx
    _ ≤ C := by
      rw [integral_const_mul]
      nlinarith

private theorem tests_separate {u v : ℝ → ℝ}
    (hu : Integrable u spatial) (hv : Integrable v spatial)
    (h : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
      (∫ x, g x * u x ∂spatial) = ∫ x, g x * v x ∂spatial) : u =ᵐ[spatial] v := by
  have hzero : LocallyIntegrableOn (u - v) (Ioi 0) volume := (show IntegrableOn (u - v) (Ioi 0) volume from hu.sub hv).locallyIntegrableOn
  have hz : ∀ᵐ x ∂volume, x ∈ Ioi (0 : ℝ) → (u - v) x = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hzero
    intro g hgs hgc hgsupp
    have hg0 (x : ℝ) (hx : x ∉ Ioi (0 : ℝ)) : g x = 0 := by
      by_contra hn
      exact hx (hgsupp (subset_closure (by simpa [Function.mem_support] using hn)))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
      (fun x hx => by simp [hg0 x hx])]
    change (∫ x, g x * (u x - v x) ∂spatial) = 0
    have h₁ := hu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hgs.continuous hgc
    have h₂ := hv.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hgs.continuous hgc
    simp only [smul_eq_mul] at h₁ h₂
    simp_rw [mul_sub]
    rw [integral_sub h₁ h₂, h g hgs hgc hgsupp, sub_self]
  change ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), u x = v x
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hz] with x hx hpos using sub_eq_zero.mp (hx hpos)

private theorem smooth_test {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgsupp : tsupport g ⊆ Ioi 0) : Test g := by
  have hd : ContDiff ℝ ∞ (deriv g) := ContDiff.deriv' (n := ∞) (by simpa using hg)
  have hdd : ContDiff ℝ ∞ (deriv (deriv g)) := ContDiff.deriv' (n := ∞) (by simpa using hd)
  obtain ⟨C₀, hC₀⟩ := hgc.exists_bound_of_continuous hg.continuous
  obtain ⟨C₁, hC₁⟩ := hgc.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨C₂, hC₂⟩ := hgc.deriv.deriv.exists_bound_of_continuous hdd.continuous
  refine ⟨(hg.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by decide)).contDiffOn, ?_, max C₀ (max C₁ C₂), fun x _ => ?_⟩
  · by_contra hn
    exact (lt_irrefl (0 : ℝ)) (hgsupp (subset_closure (by simpa [Function.mem_support] using hn)))
  exact ⟨le_trans (hC₀ x) (le_max_left _ _),
    le_trans (hC₁ x) (le_trans (le_max_left _ _) (le_max_right _ _)),
    le_trans (hC₂ x) (le_trans (le_max_right _ _) (le_max_right _ _))⟩

theorem weak_unique {a b : ℝ → ℝ → ℝ}
    (hac : ∀ s ≥ 0, ContinuousOn (a s) (Ici 0))
    (hbc : ∀ s ≥ 0, ContinuousOn (b s) (Ici 0))
    {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B)
    (ha : ∀ s ≥ 0, ∀ x > 0, α ≤ a s x) (hb : ∀ s ≥ 0, ∀ x > 0, b s x ≤ B)
    (hback : BackwardTests a b) (hmove : MovingFormula a b)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ spatial)
    (hρ₀ : ∀ x > 0, 0 ≤ ρ x) (hρ₁ : ∫ x, ρ x ∂spatial = 1)
    {p q : ℝ → ℝ → ℝ} (hp : Weak a b ρ p) (hq : Weak a b ρ q) :
    ∀ t ≥ 0, p t =ᵐ[spatial] q t := by
  have hm {d : ℝ → ℝ → ℝ} (hd : Weak a b ρ d) (s : ℝ) (hs : 0 ≤ s) :
      Integrable (d s) spatial ∧ (∫ x, d s x ∂spatial) ≤ 1 :=
    integrable_of_mass hd.1 (hd.2.1 s hs) (mass_le_one hρ hρ₀ hρ₁ hd hα hB ha hb hs)
  intro t ht
  apply tests_separate (hm hp t ht).1 (hm hq t ht).1
  intro g hgs hgc hgsupp
  rcases ht.eq_or_lt with rfl | ht'
  · have htest := smooth_test hgs hgc hgsupp
    have hp0 := (hp.2.2 0 (by rfl) g htest).2.2.2
    have hq0 := (hq.2.2 0 (by rfl) g htest).2.2.2
    simp only [Ioc_self, setIntegral_empty] at hp0 hq0
    linarith
  apply eq_of_abs_sub_nonpos
  by_contra hne
  have hpos := lt_of_not_ge hne
  let D := |(∫ x, g x * p t x ∂spatial) - (∫ x, g x * q t x ∂spatial)|
  let ε := D / (4 * t)
  have hD : 0 < D := hpos
  have hε : 0 < ε := div_pos hD (by positivity)
  obtain ⟨v, w, hv, hfinal, hres⟩ := hback t ht' g hgs hgc hgsupp ε hε
  have herror {d : ℝ → ℝ → ℝ} (hd : Weak a b ρ d) :
      |(∫ x, g x * d t x ∂spatial) - (∫ x, v 0 x * ρ x ∂spatial)| ≤ ε * t := by
    rw [← hfinal, hmove ρ d hρ hd (hm hd) t ht' v w hv]
    have H : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        ‖∫ x, (w s x + act a b (v s) s x) * d s x ∂spatial‖ ≤ ε := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hst : s ∈ Icc 0 t := ⟨hs.1.le, hs.2⟩
      have hcont : ContinuousOn (fun x => w s x + act a b (v s) s x) (Ioi 0) := by
        have hmap : MapsTo (fun x : ℝ => (s, x)) (Ioi 0) (Icc 0 t ×ˢ Ici 0) :=
          fun x hx => ⟨hst, Ioi_subset_Ici_self hx⟩
        have hmapc : ContinuousOn (fun x : ℝ => (s, x)) (Ioi 0) :=
          (continuous_const.prodMk continuous_id).continuousOn
        exact (hv.contTime.comp hmapc hmap).add
          ((((hbc s hs.1.le).mono Ioi_subset_Ici_self).mul (hv.contSpace.comp hmapc hmap)).add
            (((hac s hs.1.le).mono Ioi_subset_Ici_self).mul (hv.contSpace2.comp hmapc hmap)))
      have hsp : ∀ᵐ x ∂spatial, 0 < x := ae_restrict_mem measurableSet_Ioi
      rw [Real.norm_eq_abs]
      exact bounded_pairing (hcont.aestronglyMeasurable measurableSet_Ioi) (hm hd s hs.1.le).1
        (hsp.mono (hd.2.1 s hs.1.le)) (hm hd s hs.1.le).2 hε.le (hsp.mono (hres s hs))
    simpa [Real.norm_eq_abs, measureReal_restrict_apply_univ,
      Real.volume_real_Ioc_of_le ht'.le] using norm_integral_le_of_norm_le_const H
  have hA := herror hp
  have hB' := herror hq
  have htri :
      D ≤ |(∫ x, g x * p t x ∂spatial) - (∫ x, v 0 x * ρ x ∂spatial)| +
        |(∫ x, g x * q t x ∂spatial) - (∫ x, v 0 x * ρ x ∂spatial)| := by
    dsimp [D]
    simpa only [abs_sub_comm (∫ x, v 0 x * ρ x ∂spatial)] using
      abs_sub_le (∫ x, g x * p t x ∂spatial) (∫ x, v 0 x * ρ x ∂spatial)
        (∫ x, g x * q t x ∂spatial)
  have heq : ε * t = D / 4 := by dsimp [ε]; field_simp
  linarith

/-- Change the density and the diffusion flux by a compactly supported perturbation. -/
theorem weak_flux_perturb {ρ φ ψ k : ℝ → ℝ} {a q p : ℝ → ℝ → ℝ}
    (hq : Weak (fun _ _ => 1 / 2) (fun _ _ => 0) ρ q)
    (hpm : Measurable (Function.uncurry p)) (hp₀ : ∀ t ≥ 0, ∀ x > 0, 0 ≤ p t x)
    (hp : ∀ t ≥ 0, ∀ x > 0, p t x = q t x + k t * ψ x)
    (hflux : ∀ t ≥ 0, ∀ x > 0, a t x * p t x = q t x / 2 + deriv k t * φ x)
    (hk : ContDiff ℝ 1 k) (hk₀ : k 0 = 0)
    (hψ : Integrable ψ spatial) (hφ : Integrable φ spatial)
    (hibp : ∀ f, Test f →
      (∫ x, f x * ψ x ∂spatial) = ∫ x, deriv (deriv f) x * φ x ∂spatial) :
    Weak a (fun _ _ => 0) ρ p := by
  refine ⟨hpm, hp₀, ?_⟩
  intro t ht f hf
  let G (x : ℝ) := deriv (deriv f) x * φ x
  let A (s x : ℝ) := act (fun _ _ => 1 / 2) (fun _ _ => 0) f s x * q s x
  let P (s x : ℝ) := act a (fun _ _ => 0) f s x * p s x
  obtain ⟨hqt, hqa, hqs, hweak⟩ := hq.2.2 t ht f hf
  have hsp : ∀ᵐ x ∂spatial, 0 < x := ae_restrict_mem measurableSet_Ioi
  have haec : ∀ᵐ s ∂volume.restrict (Ioc 0 t), 0 ≤ s :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => hs.1.le
  obtain ⟨C, hC⟩ := hf.2.2
  have hIψ : Integrable (fun x => f x * ψ x) spatial := by
    apply (hψ.abs.const_mul C).mono'
      ((hf.1.continuousOn.mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi |>.mul hψ.aestronglyMeasurable)
    filter_upwards [hsp] with x hx
    change ‖f x * ψ x‖ ≤ C * |ψ x|
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC x hx).1 (abs_nonneg _)
  have hIG : Integrable G spatial := by
    apply (hφ.abs.const_mul C).mono' ((measurable_deriv (deriv f)).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    filter_upwards [hsp] with x hx
    dsimp [G]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hC x hx).2.2 (abs_nonneg _)
  have hleft : (fun x => f x * p t x) =ᵐ[spatial]
      fun x => f x * q t x + k t * (f x * ψ x) := by
    filter_upwards [hsp] with x hx
    rw [hp t ht x hx]
    ring
  have hright {s : ℝ} (hs : 0 ≤ s) : P s =ᵐ[spatial]
      fun x => A s x + deriv k s * G x := by
    filter_upwards [hsp] with x hx
    dsimp [P, A, G, act]
    linear_combination deriv (deriv f) x * hflux s hs x hx
  have hqA : ∀ᵐ s ∂volume.restrict (Ioc 0 t), Integrable (A s) spatial := hqa
  have hpA : ∀ᵐ s ∂volume.restrict (Ioc 0 t), Integrable (P s) spatial := by
    filter_upwards [hqa, haec] with s hsi hs
    exact (hsi.add (hIG.const_mul (deriv k s))).congr (hright hs).symm
  have hpS : (fun s => ∫ x, P s x ∂spatial) =ᵐ[volume.restrict (Ioc 0 t)]
      fun s => (∫ x, A s x ∂spatial) + deriv k s * (∫ x, G x ∂spatial) := by
    filter_upwards [hqA, haec] with s hsi hs
    rw [integral_congr_ae (hright hs), integral_add hsi (hIG.const_mul (deriv k s)),
      integral_const_mul]
  have hkI : IntegrableOn (deriv k) (Ioc 0 t) :=
    (hk.continuous_deriv_one.continuousOn.intervalIntegrable).1
  have hkB : (∫ s in Ioc 0 t, deriv k s) = k t := by
    rw [← intervalIntegral.integral_of_le ht]
    rw [intervalIntegral.integral_deriv_eq_sub (fun s hs => hk.differentiable (by simp) s)
      (hk.continuous_deriv_one.intervalIntegrable 0 t), hk₀, sub_zero]
  have hrightInt : IntegrableOn (fun s => ∫ x, P s x ∂spatial) (Ioc 0 t) :=
    (hqs.add (hkI.mul_const _)).congr hpS.symm
  refine ⟨(hqt.add (hIψ.const_mul (k t))).congr hleft.symm, hpA, hrightInt, ?_⟩
  rw [integral_congr_ae hleft, integral_add hqt (hIψ.const_mul (k t)), integral_const_mul,
    integral_congr_ae hpS, integral_add hqs (hkI.mul_const _), integral_mul_const, hkB,
    hibp f hf]
  linarith

theorem cusp_not_differentiable {p q : ℝ → ℝ} {z c : ℝ}
    (hq : DifferentiableAt ℝ q z) (hc : c ≠ 0)
    (he : p =ᶠ[𝓝 z] fun x => q x + c * |x - z|) :
    ¬ DifferentiableAt ℝ p z := by
  intro hp
  have hsum : DifferentiableAt ℝ (fun x => q x + c * |x - z|) z := hp.congr_of_eventuallyEq he.symm
  have habs : DifferentiableAt ℝ (fun x => |x - z|) z := by
    have H := (hsum.sub hq).const_mul c⁻¹
    have heq : (fun x => c⁻¹ * ((fun y => q y + c * |y - z|) - q) x) =
        (fun x => |x - z|) := by
      funext x
      change c⁻¹ * (q x + c * |x - z| - q x) = |x - z|
      rw [show q x + c * |x - z| - q x = c * |x - z| by ring,
        ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [← heq]
    exact H
  have hshift : DifferentiableAt ℝ (fun x : ℝ => x + z) 0 :=
    (differentiableAt_id (𝕜 := ℝ) (x := (0 : ℝ))).add_const z
  have H := (show DifferentiableAt ℝ (fun x => |x - z|) ((fun x : ℝ => x + z) 0) by
    simpa using habs).comp 0 hshift
  exact not_differentiableAt_abs_zero (by simpa [Function.comp_def] using H)

theorem compact_bump_ibp {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hsupp : tsupport φ ⊆ Ioo (1 / 2) (3 / 2))
    {f : ℝ → ℝ} (hf : Test f) :
    (∫ x, f x * deriv (deriv φ) x ∂spatial) =
      ∫ x, deriv (deriv f) x * φ x ∂spatial := by
  let l : ℝ := 1 / 4
  let r : ℝ := 2
  have hlr : l ≤ r := by norm_num [l, r]
  have hJ : uIcc l r ⊆ Ioi 0 := by simpa [uIcc_of_le hlr] using
    (show Icc l r ⊆ Ioi 0 from fun x hx => lt_of_lt_of_le (by norm_num [l] : 0 < l) hx.1)
  have hfd : ContDiffOn ℝ 1 (deriv f) (Ioi 0) :=
    (hf.1.mono Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hfdd : ContinuousOn (deriv (deriv f)) (Ioi 0) :=
    (hfd.deriv_of_isOpen (m := 0) isOpen_Ioi (by norm_num)).continuousOn
  have hφd : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' hφ
  have H (x : ℝ) (hx : x ∈ uIcc l r) : HasDerivAt f (deriv f x) x :=
    ((hf.1.contDiffAt (Ici_mem_nhds (hJ hx))).differentiableAt (by norm_num)).hasDerivAt
  have H' (x : ℝ) (hx : x ∈ uIcc l r) : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hfd.contDiffAt (Ioi_mem_nhds (hJ hx))).differentiableAt (by norm_num)).hasDerivAt
  have hsupp' := tsupport_deriv_subset (f := φ) |>.trans hsupp
  have hφ₀ (x : ℝ) (hx : x ∉ Ioo (1 / 2) (3 / 2)) : φ x = 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsupp h)) |>.eq_of_nhds
  have hφ₁ (x : ℝ) (hx : x ∉ Ioo (1 / 2) (3 / 2)) : deriv φ x = 0 :=
    deriv_of_notMem_tsupport (fun h => hx (hsupp h))
  have hφ₂ (x : ℝ) (hx : x ∉ Ioo (1 / 2) (3 / 2)) : deriv (deriv φ) x = 0 :=
    deriv_of_notMem_tsupport (fun h => hx (hsupp' h))
  have ib₀ := intervalIntegral.integral_mul_deriv_eq_deriv_mul H
    (fun x _ => (hφd.differentiable (by norm_num) x).hasDerivAt)
    (hfd.continuousOn.mono hJ |>.intervalIntegrable)
    (hφd.continuous_deriv_one.intervalIntegrable l r)
  have ib₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul H'
    (fun x _ => (hφ.differentiable (by norm_num) x).hasDerivAt)
    (hfdd.mono hJ |>.intervalIntegrable)
    (hφd.continuous.intervalIntegrable l r)
  have hl : l ∉ Ioo (1 / 2 : ℝ) (3 / 2) := by norm_num [l]
  have hr : r ∉ Ioo (1 / 2 : ℝ) (3 / 2) := by norm_num [r]
  simp only [hφ₀ l hl, hφ₀ r hr, hφ₁ l hl, hφ₁ r hr, mul_zero, sub_self,
    zero_sub] at ib₀ ib₁
  have hlr' : Ioc l r ⊆ Ioi (0 : ℝ) := fun x hx =>
    lt_trans (by norm_num [l]) hx.1
  have hnot (x : ℝ) (hx : x ∈ Ioi (0 : ℝ) \ Ioc l r) :
      x ∉ Ioo (1 / 2 : ℝ) (3 / 2) := by
    intro hi
    exact hx.2 ⟨lt_trans (by norm_num [l]) hi.1, hi.2.le.trans (by norm_num [r])⟩
  unfold spatial
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun x => f x * deriv (deriv φ) x)
      measurableSet_Ioi hlr' (fun x hx => by rw [hφ₂ x (hnot x hx), mul_zero]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun x => deriv (deriv f) x * φ x)
      measurableSet_Ioi hlr' (fun x hx => by rw [hφ₀ x (hnot x hx), mul_zero]),
    ← intervalIntegral.integral_of_le hlr, ← intervalIntegral.integral_of_le hlr, ib₀, ib₁,
    neg_neg]

/-- Boundedness of the quotient in the compact region where the diffusion changes. -/
private theorem ratio_bounds {u v m : ℝ} (hm : 0 < m) (hu : |u| ≤ m / 4)
    (hv : |v| ≤ m / 4) {q : ℝ} (hq : m ≤ q) :
    1 / 4 ≤ (q + u) / (2 * (q + v)) ∧ (q + u) / (2 * (q + v)) ≤ 1 := by
  have hd : 0 < 2 * (q + v) := by linarith [(abs_le.mp hv).1]
  exact ⟨(le_div_iff₀ hd).2 (by linarith [(abs_le.mp hu).1, (abs_le.mp hv).2]),
    (div_le_iff₀ hd).2 (by linarith [(abs_le.mp hu).2, (abs_le.mp hv).1])⟩

private theorem ratio_lipschitz {X : Type*} [MetricSpace X] {S : Set X}
    {P Q : X → ℝ} {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hP : ∀ x ∈ S, m ≤ P x) (hQ : ∀ x ∈ S, |Q x| ≤ M)
    {KP KQ : ℝ≥0} (hPl : LipschitzOnWith KP P S) (hQl : LipschitzOnWith KQ Q S) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x => Q x / P x) S := by
  let C : ℝ := KQ / m + M * KP / m ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C.toNNReal, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hPx : 0 < P x := hm.trans_le (hP x hx)
  have hPy : 0 < P y := hm.trans_le (hP y hy)
  have hpp : m ^ 2 ≤ P x * P y := by
    simpa [pow_two] using mul_le_mul (hP x hx) (hP y hy) hm.le hPx.le
  have hq := hQl.dist_le_mul x hx y hy
  have hp := hPl.dist_le_mul x hx y hy
  rw [Real.dist_eq] at hq hp ⊢
  rw [Real.coe_toNNReal _ hC]
  calc
    |Q x / P x - Q y / P y| =
        |(Q x - Q y) / P x + (P y - P x) * Q y / (P x * P y)| := by
          congr 1
          field_simp
          ring
    _ ≤ |(Q x - Q y) / P x| + |(P y - P x) * Q y / (P x * P y)| := abs_add_le ..
    _ ≤ (KQ * dist x y) / m + (KP * dist x y * M) / m ^ 2 := by
      rw [abs_div, abs_of_pos hPx, abs_div, abs_mul, abs_of_pos (mul_pos hPx hPy),
        abs_sub_comm (P y) (P x)]
      apply add_le_add
      · exact (div_le_div_of_nonneg_left (abs_nonneg _) hm (hP x hx)).trans
          (div_le_div_of_nonneg_right hq hm.le)
      · exact (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (sq_pos_of_pos hm) hpp).trans
          (div_le_div_of_nonneg_right (mul_le_mul hp (hQ y hy) (abs_nonneg _)
            (by positivity)) (sq_nonneg _))
    _ = C * dist x y := by dsimp [C]; ring

private noncomputable def clamp (lo hi x : ℝ) : ℝ := max lo (min x hi)

private theorem clamp_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clamp lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

private theorem clamp_eq {lo hi x : ℝ} (hx : x ∈ Icc lo hi) : clamp lo hi x = x := by
  simp [clamp, min_eq_left hx.2, max_eq_right hx.1]

private theorem clamp_open {lo hi x : ℝ} (h : lo ≤ hi) (hx : x ∉ Icc lo hi) :
    clamp lo hi x ∉ Ioo lo hi := by
  intro hx'
  rcases lt_or_ge x lo with hlt | hge
  · have he : clamp lo hi x = lo := by simp [clamp, min_eq_left (hlt.le.trans h), max_eq_left hlt.le]
    exact (not_lt_of_ge (le_of_eq he)) hx'.1
  · have hgt : hi < x := lt_of_not_ge fun hle => hx ⟨hge, hle⟩
    have he : clamp lo hi x = hi := by simp [clamp, min_eq_right hgt.le, max_eq_right h]
    exact (not_lt_of_ge (le_of_eq he.symm)) hx'.2

theorem lipschitz_counterexample (D : PerturbationData) :
    ∃ (a : ℝ → ℝ → ℝ) (ρ : ℝ → ℝ) (p : ℝ → ℝ → ℝ),
      Integrable ρ spatial ∧ (∀ x > 0, 0 ≤ ρ x) ∧ (∫ x, ρ x ∂spatial) = 1 ∧
      (∃ K : ℝ≥0, LipschitzWith K (Function.uncurry a)) ∧
      (∀ t x, 1 / 4 ≤ a t x ∧ a t x ≤ 1) ∧
      Weak a (fun _ _ => 0) ρ p ∧ p 0 = ρ ∧ (∀ t ≥ 0, p t 0 = 0) ∧
      ¬ HasClassicalDensity p := by
  obtain ⟨δ, m, M, hδ, hm, hM, hsmall⟩ := D.smallScale
  let R : Set (ℝ × ℝ) := Icc 0 2 ×ˢ Icc (1 / 2) (3 / 2)
  let p (t x : ℝ) := D.q t x + δ * D.k t * D.ψ x
  let Q (t x : ℝ) := D.q t x / 2 + δ * deriv D.k t * D.φ x
  let r (z : ℝ × ℝ) := (clamp 0 2 z.1, clamp (1 / 2) (3 / 2) z.2)
  let a (t x : ℝ) := Q (r (t, x)).1 (r (t, x)).2 / p (r (t, x)).1 (r (t, x)).2
  have hr (z : ℝ × ℝ) : r z ∈ R :=
    ⟨clamp_mem (by norm_num) z.1, clamp_mem (by norm_num) z.2⟩
  have hre (z : ℝ × ℝ) (hz : z ∈ R) : r z = z := by
    exact Prod.ext (clamp_eq hz.1) (clamp_eq hz.2)
  have hrl : LipschitzWith 1 r := by
    have h₁ : LipschitzWith 1 (clamp 0 2) :=
      (LipschitzWith.id.min_const _).const_max _
    have h₂ : LipschitzWith 1 (clamp (1 / 2) (3 / 2)) :=
      (LipschitzWith.id.min_const _).const_max _
    simpa only [r, Function.comp_def, mul_one, max_self] using
      (h₁.comp LipschitzWith.prod_fst).prodMk (h₂.comp LipschitzWith.prod_snd)
  have hdata {z : ℝ × ℝ} (hz : z ∈ R) := hsmall z.1 hz.1 z.2 hz.2
  have hposR {z : ℝ × ℝ} (hz : z ∈ R) : m / 2 ≤ p z.1 z.2 := by
    have h := hdata hz
    dsimp [p]
    linarith [(abs_le.mp h.2.1).1]
  have hbnd {z : ℝ × ℝ} (hz : z ∈ R) : |Q z.1 z.2| ≤ M + m := by
    have h := hdata hz
    dsimp [Q]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [(abs_le.mp h.2.2.1).1]
    · linarith [(abs_le.mp h.2.2.1).2, h.2.2.2]
  obtain ⟨KP, KQ, hpL, hqL⟩ := D.fluxLip δ
  obtain ⟨K, hK⟩ := ratio_lipschitz (show 0 < m / 2 by positivity)
    (show 0 ≤ M + m by positivity) (fun _ hz => hposR hz) (fun _ hz => hbnd hz) hpL hqL
  have hal : LipschitzWith K (Function.uncurry a) := by
    intro x y
    change edist ((fun z : ℝ × ℝ => Q z.1 z.2 / p z.1 z.2) (r x))
      ((fun z : ℝ × ℝ => Q z.1 z.2 / p z.1 z.2) (r y)) ≤ (K : ℝ≥0∞) * edist x y
    apply (hK (hr x) (hr y)).trans
    gcongr
    simpa using hrl x y
  have ha (t x : ℝ) : 1 / 4 ≤ a t x ∧ a t x ≤ 1 := by
    let z := r (t, x)
    have h := hdata (hr (t, x))
    have H := ratio_bounds hm h.2.2.1 h.2.1 h.1
    have he : Q z.1 z.2 / p z.1 z.2 =
        (D.q z.1 z.2 + 2 * δ * deriv D.k z.1 * D.φ z.2) / (2 * p z.1 z.2) := by
      dsimp [Q]
      have h0 : p z.1 z.2 ≠ 0 := ((by positivity : 0 < m / 2).trans_le (hposR (hr (t, x)))).ne'
      field_simp
    change 1 / 4 ≤ Q z.1 z.2 / p z.1 z.2 ∧ Q z.1 z.2 / p z.1 z.2 ≤ 1
    rw [he]
    exact H
  have hOutside (z : ℝ × ℝ) (hz : z ∉ Ioo 0 2 ×ˢ Ioo (1 / 2) (3 / 2)) :
      δ * D.k z.1 * D.ψ z.2 = 0 ∧ δ * deriv D.k z.1 * D.φ z.2 = 0 := by
    by_cases ht : z.1 ∈ Ioo (0 : ℝ) 2
    · have hx : z.2 ∉ Ioo (1 / 2 : ℝ) (3 / 2) := fun hx => hz ⟨ht, hx⟩
      have h := D.phiSupp _ hx
      simp [h.1, h.2]
    · have h := D.kSupp _ ht
      simp [h.1, h.2]
  have hWeakOutside (z : ℝ × ℝ) (hz : z ∉ R) :
      r z ∉ Ioo 0 2 ×ˢ Ioo (1 / 2) (3 / 2) := by
    intro hi
    apply hz
    exact ⟨by_contra fun h => clamp_open (by norm_num) h hi.1,
      by_contra fun h => clamp_open (by norm_num) h hi.2⟩
  have hp0 (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : 0 < x) : 0 ≤ p t x := by
    by_cases hR : (t, x) ∈ R
    · exact (by positivity : 0 ≤ m / 2).trans (hposR hR)
    · have hh := hOutside (t, x) (fun hi => hR ⟨Ioo_subset_Icc_self hi.1, Ioo_subset_Icc_self hi.2⟩)
      simpa [p, hh.1] using (D.positive t ht x hx).le
  have hflux (t : ℝ) (ht : 0 ≤ t) (x : ℝ) (hx : 0 < x) : a t x * p t x = Q t x := by
    by_cases hR : (t, x) ∈ R
    · have h0 : p t x ≠ 0 := ((by positivity : 0 < m / 2).trans_le (hposR hR)).ne'
      simp [a, hre (t, x) hR, div_mul_cancel₀ _ h0]
    · have hh := hOutside (t, x) (fun hi => hR ⟨Ioo_subset_Icc_self hi.1, Ioo_subset_Icc_self hi.2⟩)
      have hz := hOutside (r (t, x)) (hWeakOutside (t, x) hR)
      have hb : D.q (r (t, x)).1 (r (t, x)).2 ≠ 0 :=
        (hm.trans_le (hdata (hr (t, x))).1).ne'
      have hae : a t x = 1 / 2 := by
        dsimp [a, p, Q]
        rw [hz.1, hz.2, add_zero, add_zero]
        field_simp
      dsimp [p, Q]
      rw [hae, hh.1, hh.2]
      ring
  have hpm : Measurable (Function.uncurry p) := by
    exact D.weak.1.add ((measurable_const.mul (D.kSmooth.continuous.measurable.comp measurable_fst)).mul
      (D.psiCont.measurable.comp measurable_snd))
  have hkp : ContDiff ℝ 1 (fun t => δ * D.k t) := (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => δ)).mul D.kSmooth
  have hd (t : ℝ) : deriv (fun s => δ * D.k s) t = δ * deriv D.k t :=
    deriv_const_mul _ (D.kSmooth.differentiable (by simp) t)
  have hw : Weak a (fun _ _ => 0) (D.q 0) p := by
    refine weak_flux_perturb D.weak hpm hp0 (fun _ _ _ _ => rfl) ?_ hkp
      (by simp [D.kZero]) D.psiInt D.phiInt ?_
    · intro t ht x hx
      rw [hd, hflux t ht x hx]
    · intro f hf
      rw [D.psiFormula]
      exact compact_bump_ibp D.phiSmooth D.phiTSupp hf
  refine ⟨a, D.q 0, p, D.normalized.1, fun x hx => (D.positive 0 (by rfl) x hx).le,
    D.normalized.2, ⟨K, hal⟩, ha, hw, by funext x; simp [p, D.kZero], ?_, ?_⟩
  · intro t ht
    simp [p, D.boundary t ht, (D.phiSupp 0 (by norm_num)).2]
  rintro ⟨u, hu, hud⟩
  have hpe : p 1 =ᶠ[𝓝 (1 : ℝ)] fun x => D.q 1 x + (δ * D.k 1 * 6) * |x - 1| := by
    filter_upwards [D.cusp] with x hx
    dsimp [p]
    rw [hx]
    ring
  have hnd := cusp_not_differentiable D.qDiff
    (mul_ne_zero (mul_ne_zero hδ.ne' D.kPos.ne') (by norm_num)) hpe
  have hup : ContinuousOn (u 1) (Ioi 0) := fun x hx =>
    (hud 1 (by norm_num) x hx).continuousAt.continuousWithinAt
  have hpp : ContinuousOn (p 1) (Ioi 0) :=
    ((D.qCont 1 (by norm_num)).mono Ioi_subset_Ici_self).add
      ((continuous_const.mul D.psiCont).continuousOn)
  have heq : EqOn (u 1) (p 1) (Ioi 0) := by
    exact Measure.eqOn_open_of_ae_eq (hu 1 (by norm_num)).symm isOpen_Ioi hup hpp
  have he : p 1 =ᶠ[𝓝 (1 : ℝ)] u 1 :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).mono fun x hx => (heq hx).symm
  exact hnd ((hud 1 (by norm_num) 1 (by norm_num)).congr_of_eventuallyEq he)

end OMA.S_mo_423301

open OMA.S_mo_423301 MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_423301.main := by
  constructor
  · intro a b ρ hcoef hρ hρ₀ hρ₁
    obtain ⟨α, A, B, hα, hB, hbnd⟩ := hcoef.bounds
    have ha (s : ℝ) (hs : 0 ≤ s) (x : ℝ) (hx : 0 < x) : α ≤ a s x :=
      (hbnd s hs x hx.le).1
    have hb (s : ℝ) (hs : 0 ≤ s) (x : ℝ) (hx : 0 < x) : b s x ≤ B :=
      (hbnd s hs x hx.le).2.2.2
    refine ⟨fun p hp t ht => mass_le_one hρ hρ₀ hρ₁ hp hα hB ha hb ht, ?_⟩
    intro hback hmove p q hp hq
    apply weak_unique _ _ hα hB ha hb hback hmove hρ hρ₀ hρ₁ hp hq
    · intro s hs
      obtain ⟨_, _, hL, _⟩ := hcoef.lip s hs
      exact hL.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨⟨hs, le_rfl⟩, hx⟩)
    · intro s hs
      obtain ⟨_, _, _, hL⟩ := hcoef.lip s hs
      exact hL.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨⟨hs, le_rfl⟩, hx⟩)
  · intro D
    obtain ⟨a, ρ, p, hρ, hρ₀, hρ₁, ⟨K, hK⟩, ha, hp, hinit, hbd, hnon⟩ :=
      lipschitz_counterexample D
    refine ⟨a, fun _ _ => 0, ρ, p, ?_, hρ, hρ₀, hρ₁, hp, hinit, hbd, hnon, ?_⟩
    · exact ⟨⟨1 / 4, 1, 0, by norm_num, by norm_num, fun t _ x _ =>
        ⟨(ha t x).1, (ha t x).2, le_rfl, le_rfl⟩⟩,
        fun _ _ => ⟨K, 0, hK.lipschitzOnWith, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩⟩
    · rintro ⟨u, hu, hpu⟩
      exact hnon ⟨u, hpu, fun t ht x hx => ((hu.2.2.2 t ht x hx).2.1.differentiableAt
        (by norm_num))⟩
