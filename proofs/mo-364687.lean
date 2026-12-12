import OMAStatements.S_mo_364687
import Mathlib

open MeasureTheory Filter Topology Set
open scoped ENNReal BigOperators

/-! ### Section 1: Exponents, conjugate exponents, and mixed-norm primitives -/

private noncomputable def invR (t : ℝ≥0∞) : ℝ := t⁻¹.toReal

private noncomputable def conjExp (t : ℝ≥0∞) : ℝ≥0∞ := (1 - t⁻¹)⁻¹

private lemma ennreal_inv_le_one {t : ℝ≥0∞} (ht : 1 ≤ t) : t⁻¹ ≤ 1 := by
  simpa using ENNReal.inv_le_inv.mpr ht

private lemma inv_ne_top_of_one_le {t : ℝ≥0∞} (ht : 1 ≤ t) : t⁻¹ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ennreal_inv_le_one ht)

private lemma invR_nonneg (t : ℝ≥0∞) : 0 ≤ invR t := ENNReal.toReal_nonneg

private lemma invR_le_one {t : ℝ≥0∞} (ht : 1 ≤ t) : invR t ≤ 1 := by
  unfold invR
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (ennreal_inv_le_one ht)
  simpa using h

private lemma invR_top : invR ⊤ = 0 := by simp [invR]

private lemma invR_one : invR 1 = 1 := by simp [invR]

private lemma ofReal_invR {t : ℝ≥0∞} (ht : 1 ≤ t) : ENNReal.ofReal (invR t) = t⁻¹ :=
  ENNReal.ofReal_toReal (inv_ne_top_of_one_le ht)

private lemma invR_eq_inv_toReal {t : ℝ≥0∞} :
    invR t = (t.toReal)⁻¹ := by
  unfold invR
  rw [ENNReal.toReal_inv]

private lemma invR_pos {t : ℝ≥0∞} (ht : 1 ≤ t) (ht' : t ≠ ⊤) : 0 < invR t := by
  rw [invR_eq_inv_toReal]
  have h1 : (1 : ℝ) ≤ t.toReal := by
    have := ENNReal.toReal_mono ht' ht
    simpa using this
  positivity

private lemma toReal_ge_one {t : ℝ≥0∞} (ht : 1 ≤ t) (ht' : t ≠ ⊤) : 1 ≤ t.toReal := by
  have := ENNReal.toReal_mono ht' ht
  simpa using this

private lemma toReal_pos_of_one_le {t : ℝ≥0∞} (ht : 1 ≤ t) (ht' : t ≠ ⊤) : 0 < t.toReal :=
  lt_of_lt_of_le zero_lt_one (toReal_ge_one ht ht')

private lemma conjExp_inv (t : ℝ≥0∞) : (conjExp t)⁻¹ = 1 - t⁻¹ := by
  simp [conjExp]

private lemma one_le_conjExp (t : ℝ≥0∞) : 1 ≤ conjExp t := by
  unfold conjExp
  have h : 1 - t⁻¹ ≤ 1 := tsub_le_self
  simp [h]

private lemma conjExp_one : conjExp 1 = ⊤ := by simp [conjExp]

private lemma conjExp_top : conjExp ⊤ = 1 := by simp [conjExp]

private lemma conjExp_eq_top_iff {t : ℝ≥0∞} (ht : 1 ≤ t) : conjExp t = ⊤ ↔ t = 1 := by
  constructor
  · intro h
    have hinv : (conjExp t)⁻¹ = 0 := by simp [h]
    rw [conjExp_inv] at hinv
    have hle : 1 ≤ t⁻¹ := tsub_eq_zero_iff_le.mp hinv
    have heq : t⁻¹ = 1 := le_antisymm (ennreal_inv_le_one ht) hle
    simpa using congrArg Inv.inv heq
  · rintro rfl; exact conjExp_one

private lemma conjExp_eq_one_iff {t : ℝ≥0∞} (ht : 1 ≤ t) : conjExp t = 1 ↔ t = ⊤ := by
  constructor
  · intro h
    have hinv : (conjExp t)⁻¹ = 1 := by simp [h]
    rw [conjExp_inv] at hinv
    have h0 : t⁻¹ = 0 := by
      have := congrArg (· + t⁻¹) hinv
      rw [tsub_add_cancel_of_le (ennreal_inv_le_one ht)] at this
      have h1 : (1 : ℝ≥0∞) + 0 = 1 + t⁻¹ := by simpa using this
      exact ((ENNReal.add_right_inj ENNReal.one_ne_top).mp h1).symm
    exact ENNReal.inv_eq_zero.mp h0
  · rintro rfl; exact conjExp_top

private lemma inv_add_conjExp_inv {t : ℝ≥0∞} (ht : 1 ≤ t) : t⁻¹ + (conjExp t)⁻¹ = 1 := by
  rw [conjExp_inv, add_tsub_cancel_of_le (ennreal_inv_le_one ht)]

private lemma invR_conjExp {t : ℝ≥0∞} (ht : 1 ≤ t) : invR (conjExp t) = 1 - invR t := by
  unfold invR
  rw [conjExp_inv, ENNReal.toReal_sub_of_le (ennreal_inv_le_one ht) ENNReal.one_ne_top]
  simp

private lemma holderConjugate_conjExp {t : ℝ≥0∞} (ht1 : 1 < t) (ht2 : t ≠ ⊤) :
    t.toReal.HolderConjugate (conjExp t).toReal := by
  have ht : 1 ≤ t := le_of_lt ht1
  have h1 : 1 < t.toReal := by
    have := ENNReal.toReal_strict_mono ht2 ht1
    simpa using this
  have hsum : (t.toReal)⁻¹ + ((conjExp t).toReal)⁻¹ = 1 := by
    rw [← invR_eq_inv_toReal, ← invR_eq_inv_toReal, invR_conjExp ht]
    ring
  exact Real.holderConjugate_iff.mpr ⟨h1, hsum⟩

private lemma one_le_of_interp {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {p₀ p₁ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hp : OMA.S_mo_364687.IsInterpExp θ p₀ p₁ p) : 1 ≤ p := by
  have hle : p⁻¹ ≤ 1 := by
    rw [hp]
    calc ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹
        ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 := by
          gcongr
          · exact ennreal_inv_le_one hp₀
          · exact ennreal_inv_le_one hp₁
      _ = ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ := by simp
      _ = ENNReal.ofReal ((1 - θ) + θ) := (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ = 1 := by simp
  simpa using ENNReal.inv_le_inv.mpr hle

private lemma interp_eq_top_iff {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {p₀ p₁ p : ℝ≥0∞} (hp : OMA.S_mo_364687.IsInterpExp θ p₀ p₁ p) :
    p = ⊤ ↔ p₀ = ⊤ ∧ p₁ = ⊤ := by
  have h0 : ENNReal.ofReal (1 - θ) ≠ 0 := by simp; linarith
  have h1 : ENNReal.ofReal θ ≠ 0 := by simp; linarith
  rw [← ENNReal.inv_eq_zero, hp, add_eq_zero, mul_eq_zero, mul_eq_zero]
  simp [h0, h1, ENNReal.inv_eq_zero]

private lemma interp_invR {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {p₀ p₁ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hp : OMA.S_mo_364687.IsInterpExp θ p₀ p₁ p) :
    invR p = (1 - θ) * invR p₀ + θ * invR p₁ := by
  unfold invR
  rw [hp, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (inv_ne_top_of_one_le hp₀))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (inv_ne_top_of_one_le hp₁)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]

private lemma interp_conjExp {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {p₀ p₁ p : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁)
    (hp : OMA.S_mo_364687.IsInterpExp θ p₀ p₁ p) :
    OMA.S_mo_364687.IsInterpExp θ (conjExp p₀) (conjExp p₁) (conjExp p) := by
  have hp1 : 1 ≤ p := one_le_of_interp hθ0 hθ1 hp₀ hp₁ hp
  unfold OMA.S_mo_364687.IsInterpExp
  have h1 : invR (conjExp p) = (1 - θ) * invR (conjExp p₀) + θ * invR (conjExp p₁) := by
    rw [invR_conjExp hp1, invR_conjExp hp₀, invR_conjExp hp₁, interp_invR hθ0 hθ1 hp₀ hp₁ hp]
    ring
  rw [← ofReal_invR (one_le_conjExp p), h1,
    ENNReal.ofReal_add (mul_nonneg (by linarith) (invR_nonneg _)) (mul_nonneg (by linarith) (invR_nonneg _)),
    ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by linarith),
    ofReal_invR (one_le_conjExp p₀), ofReal_invR (one_le_conjExp p₁)]

/-! ### Section 2: `ellNorm` and `mixedNorm` basic properties, Hölder, and duality -/

private lemma ellNorm_eq_lintegral {s : ℝ≥0∞} (hs : s ≠ ⊤) (v : ℕ → ℂ) :
    OMA.S_mo_364687.ellNorm s v = (∫⁻ j, ‖v j‖ₑ ^ s.toReal ∂Measure.count) ^ (1 / s.toReal) := by
  simp [OMA.S_mo_364687.ellNorm, hs, lintegral_count]

private lemma ellNorm_zero {s : ℝ≥0∞} (hs : 1 ≤ s) : OMA.S_mo_364687.ellNorm s 0 = 0 := by
  unfold OMA.S_mo_364687.ellNorm
  split_ifs with h
  · simp
  · have hpos : 0 < s.toReal := toReal_pos_of_one_le hs h
    simp [ENNReal.zero_rpow_of_pos hpos, hpos]

private lemma ellNorm_single {s : ℝ≥0∞} (hs : 1 ≤ s) (c : ℂ) :
    OMA.S_mo_364687.ellNorm s (fun j : ℕ => if j = 0 then c else 0) = ‖c‖ₑ := by
  unfold OMA.S_mo_364687.ellNorm
  split_ifs with htop
  · refine le_antisymm (iSup_le fun k => ?_)
      (le_iSup (fun k => ‖(if k = 0 then c else 0)‖ₑ) 0)
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  · have hspos : 0 < s.toReal := toReal_pos_of_one_le hs htop
    rw [tsum_eq_single 0 (fun k hk => by simp [hk, ENNReal.zero_rpow_of_pos hspos])]
    dsimp only
    rw [if_pos rfl, ← ENNReal.rpow_mul,
      show s.toReal * (1 / s.toReal) = 1 by field_simp, ENNReal.rpow_one]

private lemma ellNorm_smul {s : ℝ≥0∞} (hs : 1 ≤ s) (c : ℂ) (v : ℕ → ℂ) :
    OMA.S_mo_364687.ellNorm s (fun j => c * v j) = ‖c‖ₑ * OMA.S_mo_364687.ellNorm s v := by
  unfold OMA.S_mo_364687.ellNorm
  split_ifs with h
  · simp only [enorm_mul]
    exact (ENNReal.mul_iSup ‖c‖ₑ (fun j => ‖v j‖ₑ)).symm
  · have hpos : 0 < s.toReal := toReal_pos_of_one_le hs h
    simp only [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hpos), ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr (le_of_lt hpos)),
      ← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hpos), ENNReal.rpow_one]

private lemma ellNorm_mono {s : ℝ≥0∞} (hs : 1 ≤ s) {v w : ℕ → ℂ} (h : ∀ j, ‖v j‖ₑ ≤ ‖w j‖ₑ) :
    OMA.S_mo_364687.ellNorm s v ≤ OMA.S_mo_364687.ellNorm s w := by
  unfold OMA.S_mo_364687.ellNorm
  split_ifs with htop
  · exact iSup_mono h
  · have hpos : 0 ≤ s.toReal := le_of_lt (toReal_pos_of_one_le hs htop)
    exact ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun j => ENNReal.rpow_le_rpow (h j) hpos)
      (one_div_nonneg.mpr hpos)

private lemma enorm_le_ellNorm {s : ℝ≥0∞} (hs : 1 ≤ s) (v : ℕ → ℂ) (j : ℕ) :
    ‖v j‖ₑ ≤ OMA.S_mo_364687.ellNorm s v := by
  unfold OMA.S_mo_364687.ellNorm
  split_ifs with htop
  · exact le_iSup (fun k => ‖v k‖ₑ) j
  · have hpos : 0 < s.toReal := toReal_pos_of_one_le hs htop
    calc ‖v j‖ₑ = (‖v j‖ₑ ^ s.toReal) ^ (1 / s.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hpos), ENNReal.rpow_one]
      _ ≤ (∑' k, ‖v k‖ₑ ^ s.toReal) ^ (1 / s.toReal) := by
          gcongr
          exact ENNReal.le_tsum j

private lemma ellNorm_eq_zero_iff {s : ℝ≥0∞} (hs : 1 ≤ s) (v : ℕ → ℂ) :
    OMA.S_mo_364687.ellNorm s v = 0 ↔ ∀ j, v j = 0 := by
  constructor
  · intro h j
    have hj := enorm_le_ellNorm hs v j
    rw [h, nonpos_iff_eq_zero, enorm_eq_zero] at hj
    exact hj
  · intro h
    have : v = 0 := funext h
    rw [this]; exact ellNorm_zero hs

private lemma ellNorm_measurable {X : Type*} [MeasurableSpace X] {s : ℝ≥0∞}
    {g : ℕ → X → ℂ} (hg : ∀ j, Measurable (g j)) :
    Measurable (fun x => OMA.S_mo_364687.ellNorm s (fun j => g j x)) := by
  unfold OMA.S_mo_364687.ellNorm
  split_ifs with htop
  · exact Measurable.iSup fun j => (hg j).enorm
  · exact (Measurable.tsum fun j => ((hg j).enorm).pow_const _).pow_const _

private lemma mixedNorm_mono {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s) {f g : ℕ → X → ℂ}
    (h : ∀ j x, ‖f j x‖ₑ ≤ ‖g j x‖ₑ) :
    OMA.S_mo_364687.mixedNorm μ q s f ≤ OMA.S_mo_364687.mixedNorm μ q s g := by
  unfold OMA.S_mo_364687.mixedNorm
  split_ifs with htop
  · exact essSup_mono_ae (Filter.Eventually.of_forall fun x => ellNorm_mono hs fun j => h j x)
  · have hpos : 0 ≤ q.toReal := le_of_lt (toReal_pos_of_one_le hq htop)
    exact ENNReal.rpow_le_rpow
      (lintegral_mono fun x => ENNReal.rpow_le_rpow (ellNorm_mono hs fun j => h j x) hpos)
      (one_div_nonneg.mpr hpos)

private lemma mixedNorm_smul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s) (c : ℂ) (f : ℕ → X → ℂ) :
    OMA.S_mo_364687.mixedNorm μ q s (fun j x => c * f j x) =
      ‖c‖ₑ * OMA.S_mo_364687.mixedNorm μ q s f := by
  unfold OMA.S_mo_364687.mixedNorm
  simp_rw [ellNorm_smul hs c]
  split_ifs with htop
  · by_cases hc : c = 0
    · subst hc
      simp only [enorm_zero, zero_mul]
      exact le_antisymm (essSup_le_of_ae_le (0 : ℝ≥0∞) (Filter.Eventually.of_forall fun _ => le_rfl))
        (by positivity)
    · exact ENNReal.essSup_const_mul
  · have hpos : 0 < q.toReal := toReal_pos_of_one_le hq htop
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hpos)]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hpos) enorm_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr (le_of_lt hpos)),
      ← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hpos), ENNReal.rpow_one]

private lemma mixedNorm_eq_zero_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s) {f : ℕ → X → ℂ} (hf : ∀ j, Measurable (f j)) :
    OMA.S_mo_364687.mixedNorm μ q s f = 0 ↔ ∀ᵐ x ∂μ, ∀ j, f j x = 0 := by
  unfold OMA.S_mo_364687.mixedNorm
  have hm : Measurable (fun x => OMA.S_mo_364687.ellNorm s (fun j => f j x)) :=
    ellNorm_measurable hf
  split_ifs with htop
  · constructor
    · intro h
      filter_upwards [ae_le_essSup (μ := μ) (f := fun x => OMA.S_mo_364687.ellNorm s (fun j => f j x))] with x hx
      rw [h, nonpos_iff_eq_zero] at hx
      exact (ellNorm_eq_zero_iff hs _).mp hx
    · intro hae
      refine le_antisymm ?_ (by positivity)
      refine essSup_le_of_ae_le (0 : ℝ≥0∞) ?_
      filter_upwards [hae] with x hx
      rw [(ellNorm_eq_zero_iff hs _).mpr hx]
  · have hpos : 0 < q.toReal := toReal_pos_of_one_le hq htop
    rw [ENNReal.rpow_eq_zero_iff]
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, hneg⟩)
      · rw [lintegral_eq_zero_iff (hm.pow_const _)] at h0
        filter_upwards [h0] with x hx
        have hx0 : OMA.S_mo_364687.ellNorm s (fun j => f j x) = 0 := by
          rcases (ENNReal.rpow_eq_zero_iff).mp hx with ⟨h, _⟩ | ⟨_, hneg⟩
          · exact h
          · linarith
        exact (ellNorm_eq_zero_iff hs _).mp hx0
      · linarith [one_div_pos.mpr hpos]
    · intro hae
      left
      refine ⟨?_, one_div_pos.mpr hpos⟩
      rw [lintegral_eq_zero_iff (hm.pow_const _)]
      filter_upwards [hae] with x hx
      simp [(ellNorm_eq_zero_iff hs _).mpr hx, ENNReal.zero_rpow_of_pos hpos]

/-- Discrete Hölder inequality for `ellNorm`. -/
private lemma tsum_mul_le_ellNorm {s : ℝ≥0∞} (hs : 1 ≤ s) (v w : ℕ → ℂ) :
    ∑' j : ℕ, ‖v j‖ₑ * ‖w j‖ₑ ≤
      OMA.S_mo_364687.ellNorm s v * OMA.S_mo_364687.ellNorm (conjExp s) w := by
  by_cases hs1 : s = 1
  · subst hs1
    simp only [OMA.S_mo_364687.ellNorm, conjExp_one, ↓reduceIte, ENNReal.toReal_one,
      ENNReal.rpow_one, div_one, ENNReal.one_ne_top]
    calc ∑' j, ‖v j‖ₑ * ‖w j‖ₑ
        ≤ ∑' j, ‖v j‖ₑ * (⨆ k, ‖w k‖ₑ) :=
          ENNReal.tsum_le_tsum fun j => mul_le_mul_of_nonneg_left (le_iSup (fun k => ‖w k‖ₑ) j) (by positivity)
      _ = (∑' j, ‖v j‖ₑ) * (⨆ k, ‖w k‖ₑ) := ENNReal.tsum_mul_right
  · by_cases hstop : s = ⊤
    · subst hstop
      simp only [OMA.S_mo_364687.ellNorm, conjExp_top, ↓reduceIte, ENNReal.toReal_one,
        ENNReal.rpow_one, div_one, ENNReal.one_ne_top]
      calc ∑' j, ‖v j‖ₑ * ‖w j‖ₑ
          ≤ ∑' j, (⨆ k, ‖v k‖ₑ) * ‖w j‖ₑ :=
            ENNReal.tsum_le_tsum fun j => mul_le_mul_of_nonneg_right (le_iSup (fun k => ‖v k‖ₑ) j) (by positivity)
        _ = (⨆ k, ‖v k‖ₑ) * (∑' j, ‖w j‖ₑ) := ENNReal.tsum_mul_left
    · have hsgt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
      have hc : s.toReal.HolderConjugate (conjExp s).toReal := holderConjugate_conjExp hsgt hstop
      have hctop : conjExp s ≠ ⊤ := mt (conjExp_eq_top_iff hs).mp hs1
      rw [ellNorm_eq_lintegral hstop, ellNorm_eq_lintegral hctop, ← lintegral_count]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq Measure.count hc
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable

/-- Scalar Hölder inequality for `lintegral` / `essSup`. -/
private lemma lintegral_mul_le_scalar {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {F G : Y → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    ∫⁻ y, F y * G y ∂ν ≤
      (if q = ⊤ then essSup F ν else (∫⁻ y, F y ^ q.toReal ∂ν) ^ (1 / q.toReal)) *
      (if conjExp q = ⊤ then essSup G ν
        else (∫⁻ y, G y ^ (conjExp q).toReal ∂ν) ^ (1 / (conjExp q).toReal)) := by
  by_cases hq1 : q = 1
  · subst hq1
    simp only [conjExp_one, ↓reduceIte, ENNReal.toReal_one, ENNReal.rpow_one, div_one,
      ENNReal.one_ne_top]
    calc ∫⁻ y, F y * G y ∂ν
        ≤ ∫⁻ y, F y * essSup G ν ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_le_essSup (μ := ν) (f := G)] with y hy
          exact mul_le_mul_of_nonneg_left hy (by positivity)
      _ = (∫⁻ y, F y ∂ν) * essSup G ν := lintegral_mul_const _ hF
  · by_cases hqtop : q = ⊤
    · subst hqtop
      simp only [conjExp_top, ↓reduceIte, ENNReal.toReal_one, ENNReal.rpow_one, div_one,
        ENNReal.one_ne_top]
      calc ∫⁻ y, F y * G y ∂ν
          ≤ ∫⁻ y, essSup F ν * G y ∂ν := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_le_essSup (μ := ν) (f := F)] with y hy
            exact mul_le_mul_of_nonneg_right hy (by positivity)
        _ = essSup F ν * (∫⁻ y, G y ∂ν) := lintegral_const_mul _ hG
    · have hqgt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
      have hc : q.toReal.HolderConjugate (conjExp q).toReal := holderConjugate_conjExp hqgt hqtop
      have hctop : conjExp q ≠ ⊤ := mt (conjExp_eq_top_iff hq).mp hq1
      simp only [hqtop, hctop, ↓reduceIte]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq ν hc hF.aemeasurable hG.aemeasurable

/-- Mixed-norm Hölder inequality. -/
private lemma lintegral_tsum_mul_le_mixedNorm {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s)
    {g h : ℕ → Y → ℂ} (hg : ∀ j, Measurable (g j)) (hh : ∀ j, Measurable (h j)) :
    ∫⁻ y, (∑' j : ℕ, ‖g j y‖ₑ * ‖h j y‖ₑ) ∂ν ≤
      OMA.S_mo_364687.mixedNorm ν q s g *
        OMA.S_mo_364687.mixedNorm ν (conjExp q) (conjExp s) h := by
  calc ∫⁻ y, (∑' j : ℕ, ‖g j y‖ₑ * ‖h j y‖ₑ) ∂ν
      ≤ ∫⁻ y, OMA.S_mo_364687.ellNorm s (fun j => g j y) *
          OMA.S_mo_364687.ellNorm (conjExp s) (fun j => h j y) ∂ν :=
        lintegral_mono fun y => tsum_mul_le_ellNorm hs _ _
    _ ≤ OMA.S_mo_364687.mixedNorm ν q s g *
          OMA.S_mo_364687.mixedNorm ν (conjExp q) (conjExp s) h :=
        lintegral_mul_le_scalar ν hq (ellNorm_measurable hg) (ellNorm_measurable hh)

/-! ### Section 3: Measurable Complex Hahn–Banach on `Fin m → ℂ` -/

/-- One inductive step of measurable real Hahn–Banach on a finite tuple of vectors. -/
private lemma measurable_hahn_banach_step {Y E : Type*} [MeasurableSpace Y]
    [AddCommGroup E] [Module ℝ E]
    (p : Y → E → ℝ)
    (hp_add : ∀ y u v, p y (u + v) ≤ p y u + p y v)
    (hp_smul : ∀ y (t : ℝ) u, p y (t • u) = |t| * p y u)
    (hp_meas : ∀ u, Measurable (fun y => p y u))
    {k : ℕ} (u : Fin k → E) (coeff : Y → Fin k → ℝ)
    (hcoeff_meas : ∀ i, Measurable (fun y => coeff y i))
    (hcoeff_le : ∀ y (x : Fin k → ℝ), ∑ i, x i * coeff y i ≤ p y (∑ i, x i • u i))
    (w : E) :
    ∃ c : Y → ℝ, Measurable c ∧
      ∀ y (x : Fin k → ℝ) (t : ℝ),
        (∑ i, x i * coeff y i) + t * c y ≤ p y ((∑ i, x i • u i) + t • w) := by
  let g : (Fin k → ℚ) → Y → EReal := fun q y =>
    (((∑ i, (q i : ℝ) * coeff y i) - p y ((∑ i, (q i : ℝ) • u i) - w) : ℝ) : EReal)
  let c : Y → ℝ := fun y => (⨆ q : Fin k → ℚ, g q y).toReal
  refine ⟨c, ?_, ?_⟩
  · refine Measurable.ereal_toReal (Measurable.iSup fun q => ?_)
    refine Measurable.coe_real_ereal ?_
    exact (Finset.measurable_sum _ fun i _ => measurable_const.mul (hcoeff_meas i)).sub
      (hp_meas _)
  · intro y x t
    have hupper : ∀ x' : Fin k → ℝ, ∀ q : Fin k → ℚ,
        (∑ i, (q i : ℝ) * coeff y i) - p y ((∑ i, (q i : ℝ) • u i) - w) ≤
          p y ((∑ i, x' i • u i) + w) - ∑ i, x' i * coeff y i := by
      intro x' q
      have h1 := hcoeff_le y (fun i => (q i : ℝ) + x' i)
      have hsum : (∑ i, ((q i : ℝ) + x' i) • u i) =
          ((∑ i, (q i : ℝ) • u i) - w) + ((∑ i, x' i • u i) + w) := by
        simp only [add_smul, Finset.sum_add_distrib]
        abel
      have hsum2 : (∑ i, ((q i : ℝ) + x' i) * coeff y i) =
          (∑ i, (q i : ℝ) * coeff y i) + ∑ i, x' i * coeff y i := by
        simp only [add_mul, Finset.sum_add_distrib]
      rw [hsum, hsum2] at h1
      have h2 := hp_add y ((∑ i, (q i : ℝ) • u i) - w) ((∑ i, x' i • u i) + w)
      linarith
    have h_bdd_top : (⨆ q : Fin k → ℚ, g q y) ≠ ⊤ := by
      have hle : (⨆ q : Fin k → ℚ, g q y) ≤ ((p y w : ℝ) : EReal) := by
        refine iSup_le fun q => ?_
        have h0 := hupper 0 q
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, zero_mul, sub_zero] at h0
        exact EReal.coe_le_coe_iff.mpr h0
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    have h_bdd_bot : (⨆ q : Fin k → ℚ, g q y) ≠ ⊥ := by
      have hge : ((- p y (-w) : ℝ) : EReal) ≤ (⨆ q : Fin k → ℚ, g q y) := by
        refine le_iSup_of_le 0 ?_
        simp [g]
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hge
    have h_eq_coe : ((c y : ℝ) : EReal) = ⨆ q : Fin k → ℚ, g q y :=
      EReal.coe_toReal h_bdd_top h_bdd_bot
    -- Upper bound: c y ≤ p y (∑ x' i • u i + w) - ∑ x' i * coeff y i
    have hc_le : ∀ x' : Fin k → ℝ,
        c y ≤ p y ((∑ i, x' i • u i) + w) - ∑ i, x' i * coeff y i := by
      intro x'
      rw [← EReal.coe_le_coe_iff, h_eq_coe]
      exact iSup_le fun q => EReal.coe_le_coe_iff.mpr (hupper x' q)
    -- Lower bound: ∑ x' i * coeff y i - p y (∑ x' i • u i - w) ≤ c y
    -- via density of ℚ^k in ℝ^k and Lipschitz continuity in x'
    have hc_ge : ∀ x' : Fin k → ℝ,
        (∑ i, x' i * coeff y i) - p y ((∑ i, x' i • u i) - w) ≤ c y := by
      intro x'
      -- Bound for any ε > 0 by approximating each x' i by q i ∈ ℚ
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hp_nonneg : ∀ v, 0 ≤ p y v := fun v => by
        have h0 := hp_smul y 0 v
        have h1 := hp_add y v (-v)
        have hneg : p y (-v) = p y v := by
          simpa using hp_smul y (-1) v
        simp only [zero_smul, abs_zero, zero_mul] at h0
        rw [add_neg_cancel, h0, hneg] at h1
        linarith
      let M : ℝ := 1 + ∑ i : Fin k, (|coeff y i| + p y (u i))
      have hM_pos : 0 < M := by
        have hsum : 0 ≤ ∑ i : Fin k, (|coeff y i| + p y (u i)) :=
          Finset.sum_nonneg fun i _ => add_nonneg (abs_nonneg _) (hp_nonneg _)
        linarith
      let δ : ℝ := ε / (2 * M)
      have hδ : 0 < δ := div_pos hε (by linarith)
      have hq_ex : ∀ i : Fin k, ∃ q : ℚ, |x' i - (q : ℝ)| < δ := fun i => by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (x' i) hδ)
        refine ⟨q, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> linarith
      choose q hq using hq_ex
      have hgq : (∑ i, (q i : ℝ) * coeff y i) - p y ((∑ i, (q i : ℝ) • u i) - w) ≤ c y := by
        rw [← EReal.coe_le_coe_iff, h_eq_coe]
        exact le_iSup (fun q' => g q' y) q
      have hdiff1 : (∑ i, x' i * coeff y i) - (∑ i, (q i : ℝ) * coeff y i) ≤
          δ * ∑ i : Fin k, |coeff y i| := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sub_mul]
        calc (x' i - (q i : ℝ)) * coeff y i ≤ |(x' i - (q i : ℝ)) * coeff y i| := le_abs_self _
          _ = |x' i - (q i : ℝ)| * |coeff y i| := abs_mul _ _
          _ ≤ δ * |coeff y i| := mul_le_mul_of_nonneg_right (le_of_lt (hq i)) (abs_nonneg _)
      have hdiff2 : p y ((∑ i, (q i : ℝ) • u i) - w) - p y ((∑ i, x' i • u i) - w) ≤
          δ * ∑ i : Fin k, p y (u i) := by
        have htri : p y ((∑ i, (q i : ℝ) • u i) - w) ≤
            p y ((∑ i, x' i • u i) - w) + p y (∑ i, ((q i : ℝ) - x' i) • u i) := by
          have heq : (∑ i, (q i : ℝ) • u i) - w =
              ((∑ i, x' i • u i) - w) + ∑ i, ((q i : ℝ) - x' i) • u i := by
            simp only [sub_smul, Finset.sum_sub_distrib]; abel
          rw [heq]; exact hp_add y _ _
        have hsum_p : p y (∑ i, ((q i : ℝ) - x' i) • u i) ≤
            ∑ i : Fin k, p y (((q i : ℝ) - x' i) • u i) := by
          clear htri hdiff1 hgq hq M hM_pos δ hδ ε hε
          induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
          | empty =>
            simp only [Finset.sum_empty]
            have h0 := hp_smul y 0 (0 : E)
            simp at h0; linarith
          | cons a s ha ih =>
            simp only [Finset.sum_cons]
            exact (hp_add y _ _).trans (add_le_add_right ih _)
        have hterm : ∑ i : Fin k, p y (((q i : ℝ) - x' i) • u i) ≤
            δ * ∑ i : Fin k, p y (u i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hp_smul y, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (le_of_lt (hq i)) (hp_nonneg _)
        linarith
      have hδM : δ * (∑ i : Fin k, |coeff y i| + ∑ i : Fin k, p y (u i)) ≤ ε := by
        have hle : ∑ i : Fin k, |coeff y i| + ∑ i : Fin k, p y (u i) ≤ M := by
          rw [← Finset.sum_add_distrib]; linarith
        calc δ * (∑ i : Fin k, |coeff y i| + ∑ i : Fin k, p y (u i))
            ≤ δ * M := mul_le_mul_of_nonneg_left hle (le_of_lt hδ)
          _ = ε / 2 := by unfold δ; field_simp
          _ ≤ ε := by linarith
      linarith
    -- Now conclude for all t : ℝ
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have ht' : 0 < -t := neg_pos.mpr ht
      have h1 := hc_ge (fun i => (-t)⁻¹ * x i)
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt ht')
      have hlhs : (-t) * ((∑ i, ((-t)⁻¹ * x i) * coeff y i) -
          p y ((∑ i, ((-t)⁻¹ * x i) • u i) - w)) =
          (∑ i, x i * coeff y i) - p y ((∑ i, x i • u i) + t • w) := by
        rw [mul_sub, Finset.mul_sum]
        have hA : ∑ i : Fin k, (-t) * ((-t)⁻¹ * x i * coeff y i) = ∑ i, x i * coeff y i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnt : t ≠ 0 := ne_of_lt ht
          field_simp [hnt]
        have hB : (-t) * p y ((∑ i, ((-t)⁻¹ * x i) • u i) - w) =
            p y ((∑ i, x i • u i) + t • w) := by
          have := hp_smul y (-t) ((∑ i, ((-t)⁻¹ * x i) • u i) - w)
          rw [abs_of_pos ht'] at this
          rw [← this]
          congr 1
          rw [smul_sub, Finset.smul_sum]
          have hC : ∑ i : Fin k, (-t) • (((-t)⁻¹ * x i) • u i) = ∑ i, x i • u i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul]; congr 1
            have hnt : t ≠ 0 := ne_of_lt ht
            field_simp [hnt]
          rw [hC, neg_smul, sub_neg_eq_add]
        rw [hA, hB]
      linarith
    · simpa using hcoeff_le y x
    · have h1 := hc_le (fun i => t⁻¹ * x i)
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt ht)
      have hrhs : t * (p y ((∑ i, (t⁻¹ * x i) • u i) + w) - ∑ i, (t⁻¹ * x i) * coeff y i) =
          p y ((∑ i, x i • u i) + t • w) - ∑ i, x i * coeff y i := by
        rw [mul_sub, Finset.mul_sum]
        have hA : ∑ i : Fin k, t * (t⁻¹ * x i * coeff y i) = ∑ i, x i * coeff y i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [ne_of_gt ht]
        have hB : t * p y ((∑ i, (t⁻¹ * x i) • u i) + w) =
            p y ((∑ i, x i • u i) + t • w) := by
          have := hp_smul y t ((∑ i, (t⁻¹ * x i) • u i) + w)
          rw [abs_of_pos ht] at this
          rw [← this]
          congr 1
          rw [smul_add, Finset.smul_sum]
          have hC : ∑ i : Fin k, t • ((t⁻¹ * x i) • u i) = ∑ i, x i • u i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul]; congr 1; field_simp [ne_of_gt ht]
          rw [hC]
        rw [hA, hB]
      linarith

/-- Measurable Complex Hahn–Banach on `Fin m → ℂ`. -/
private lemma measurable_complex_hahn_banach {Y : Type*} [MeasurableSpace Y] {m : ℕ}
    (p : Y → (Fin m → ℂ) → ℝ)
    (hp_add : ∀ y u v, p y (u + v) ≤ p y u + p y v)
    (hp_smul : ∀ y (α : ℂ) u, p y (α • u) = ‖α‖ * p y u)
    (hp_meas : ∀ u, Measurable (fun y => p y u))
    (v₀ : Fin m → ℂ) :
    ∃ lam : Y → Fin m → ℂ,
      (∀ a, Measurable (fun y => lam y a)) ∧
      (∀ y (c : Fin m → ℂ), ‖∑ a, c a * lam y a‖ ≤ p y c) ∧
      (∀ y, ∑ a, v₀ a * lam y a = (p y v₀ : ℂ)) := by
  have hp_rsmul : ∀ y (t : ℝ) (u : Fin m → ℂ), p y (t • u) = |t| * p y u := by
    intro y t u
    have heq : (t • u : Fin m → ℂ) = ((t : ℂ) • u) := by ext a; simp [Complex.real_smul]
    rw [heq, hp_smul y (t : ℂ) u, Complex.norm_real, Real.norm_eq_abs]
  -- Extend inductively from a 1-vector family [v₀] by adding all 2m real basis vectors
  have hrec : ∀ (n : ℕ) (ws : Fin n → (Fin m → ℂ)),
      ∃ coeff : Y → Fin (n + 1) → ℝ,
        (∀ i, Measurable (fun y => coeff y i)) ∧
        (∀ y, coeff y ⟨0, by omega⟩ = p y v₀) ∧
        (∀ y (x : Fin (n + 1) → ℝ),
          ∑ i, x i * coeff y i ≤
            p y (∑ i : Fin (n + 1), x i •
              (if h : i.1 = 0 then v₀ else ws ⟨i.1 - 1, by omega⟩))) := by
    intro n
    induction n with
    | zero =>
      intro ws
      refine ⟨fun y _ => p y v₀, fun _ => hp_meas v₀, fun _ => rfl, ?_⟩
      intro y x
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      have h0 : (0 : Fin 1).1 = 0 := rfl
      simp only [h0, ↓reduceDIte]
      rw [hp_rsmul]
      have hp0 : 0 ≤ p y v₀ := by
        have h := hp_rsmul y 0 v₀
        have h1 := hp_add y v₀ (-v₀)
        have hneg : p y (-v₀) = p y v₀ := by simpa using hp_rsmul y (-1) v₀
        simp at h; rw [add_neg_cancel, h, hneg] at h1; linarith
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hp0
    | succ n ih =>
      intro ws
      obtain ⟨coeff, hcm, hc0, hcle⟩ := ih (fun j => ws j.castSucc)
      let u : Fin (n + 1) → (Fin m → ℂ) := fun i =>
        if h : i.1 = 0 then v₀ else ws ⟨i.1 - 1, by omega⟩
      obtain ⟨c, hc_meas, hc_le⟩ := measurable_hahn_banach_step p hp_add hp_rsmul hp_meas
        u coeff hcm hcle (ws (Fin.last n))
      let coeff' : Y → Fin ((n + 1) + 1) → ℝ := fun y i =>
        if h : i.1 < n + 1 then coeff y ⟨i.1, h⟩ else c y
      refine ⟨coeff', ?_, ?_, ?_⟩
      · intro i
        dsimp [coeff']
        split_ifs with h
        · exact hcm ⟨i.1, h⟩
        · exact hc_meas
      · intro y
        exact hc0 y
      · intro y x
        have hsum1 : ∑ i : Fin (n + 1), x i.castSucc * coeff' y i.castSucc =
            ∑ i : Fin (n + 1), x i.castSucc * coeff y i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [coeff']
          rw [if_pos i.2]
        have hlast1 : x (Fin.last (n + 1)) * coeff' y (Fin.last (n + 1)) =
            x (Fin.last (n + 1)) * c y := by
          dsimp [coeff']
          simp
        have hsum2 : ∑ i : Fin (n + 1), x i.castSucc •
            (if h : i.castSucc.1 = 0 then v₀ else ws ⟨i.castSucc.1 - 1, by omega⟩) =
            ∑ i : Fin (n + 1), x i.castSucc • u i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [u]
        have hlast2 : x (Fin.last (n + 1)) •
            (if h : (Fin.last (n + 1)).1 = 0 then v₀
              else ws ⟨(Fin.last (n + 1)).1 - 1, by omega⟩) =
            x (Fin.last (n + 1)) • ws (Fin.last n) := by
          have hne : (Fin.last (n + 1)).1 ≠ 0 := by simp
          simp only [hne, ↓reduceDIte]
          congr 2
        rw [Fin.sum_univ_castSucc (n := n + 1), hsum1, hlast1,
          Fin.sum_univ_castSucc (n := n + 1), hsum2, hlast2]
        exact hc_le y (fun i => x i.castSucc) (x (Fin.last (n + 1)))
  -- Apply hrec to the 2m standard real basis vectors of Fin m → ℂ
  let eR : Fin m → (Fin m → ℂ) := fun a b => if b = a then 1 else 0
  let eI : Fin m → (Fin m → ℂ) := fun a b => if b = a then Complex.I else 0
  let ws : Fin (m + m) → (Fin m → ℂ) := fun j =>
    if h : j.1 < m then eR ⟨j.1, h⟩ else eI ⟨j.1 - m, by omega⟩
  obtain ⟨coeff, hcm, hc0, hcle⟩ := hrec (m + m) ws
  let reC : Y → Fin m → ℝ := fun y a => coeff y ⟨a.1 + 1, by omega⟩
  let imC : Y → Fin m → ℝ := fun y a => coeff y ⟨m + a.1 + 1, by omega⟩
  let lam : Y → Fin m → ℂ := fun y a => (reC y a : ℂ) - Complex.I * (imC y a : ℂ)
  -- Helper: real linear functional ℓ_y c = ∑ a, c.re * reC + c.im * imC ≤ p y c
  have hell_le : ∀ y (c : Fin m → ℂ),
      ∑ a : Fin m, ((c a).re * reC y a + (c a).im * imC y a) ≤ p y c := by
    intro y c
    let x : Fin ((m + m) + 1) → ℝ := fun i =>
      if h0 : i.1 = 0 then 0
      else if h1 : i.1 - 1 < m then (c ⟨i.1 - 1, h1⟩).re
      else (c ⟨i.1 - 1 - m, by omega⟩).im
    have h := hcle y x
    have hL : ∑ i : Fin ((m + m) + 1), x i * coeff y i =
        ∑ a : Fin m, ((c a).re * reC y a + (c a).im * imC y a) := by
      rw [Fin.sum_univ_succ]
      have hx0 : x 0 = 0 := by simp [x]
      rw [hx0, zero_mul, zero_add, Fin.sum_univ_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        have h3 : (Fin.castAdd m a).succ = ⟨a.1 + 1, by omega⟩ := by ext; simp
        rw [h3]
        simp [x, reC, a.2]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have h3 : (Fin.natAdd m a).succ = ⟨m + a.1 + 1, by omega⟩ := by ext; simp; omega
        rw [h3]
        simp [x, imC]
    have hR : (∑ i : Fin ((m + m) + 1), x i •
        (if h : i.1 = 0 then v₀ else ws ⟨i.1 - 1, by omega⟩)) = c := by
      ext b
      simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
      rw [Fin.sum_univ_succ]
      have hx0 : x 0 = 0 := by simp [x]
      simp only [hx0, Complex.ofReal_zero, zero_mul, zero_add]
      rw [Fin.sum_univ_add]
      have hA : ∑ a : Fin m, (x (Fin.castAdd m a).succ : ℂ) *
          (if h : (Fin.castAdd m a).succ.1 = 0 then v₀ else ws ⟨(Fin.castAdd m a).succ.1 - 1, by omega⟩) b =
          ((c b).re : ℂ) := by
        rw [Finset.sum_eq_single b]
        · simp [x, ws, eR, b.2]
        · intro a _ hab
          simp [ws, eR, a.2, Ne.symm hab]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      have hB : ∑ a : Fin m, (x (Fin.natAdd m a).succ : ℂ) *
          (if h : (Fin.natAdd m a).succ.1 = 0 then v₀ else ws ⟨(Fin.natAdd m a).succ.1 - 1, by omega⟩) b =
          ((c b).im : ℂ) * Complex.I := by
        rw [Finset.sum_eq_single b]
        · simp [x, ws, eI]
        · intro a _ hab
          simp [ws, eI, Ne.symm hab]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hA, hB, Complex.re_add_im]
    rw [hL, hR] at h
    exact h
  -- Also check equality at v₀: ∑ a, ((v₀ a).re * reC y a + (v₀ a).im * imC y a) = p y v₀
  have hell_v0 : ∀ y, ∑ a : Fin m, ((v₀ a).re * reC y a + (v₀ a).im * imC y a) = p y v₀ := by
    intro y
    refine le_antisymm (hell_le y v₀) ?_
    let x : Fin ((m + m) + 1) → ℝ := fun i =>
      if h0 : i.1 = 0 then 1
      else if h1 : i.1 - 1 < m then - (v₀ ⟨i.1 - 1, h1⟩).re
      else - (v₀ ⟨i.1 - 1 - m, by omega⟩).im
    have h := hcle y x
    have hL : ∑ i : Fin ((m + m) + 1), x i * coeff y i =
        p y v₀ - ∑ a : Fin m, ((v₀ a).re * reC y a + (v₀ a).im * imC y a) := by
      rw [Fin.sum_univ_succ]
      have hx0 : x 0 = 1 := by simp [x]
      have h0c : coeff y 0 = p y v₀ := hc0 y
      rw [hx0, one_mul, h0c, Fin.sum_univ_add]
      have hA : ∑ a : Fin m, x (Fin.castAdd m a).succ * coeff y (Fin.castAdd m a).succ =
          - ∑ a : Fin m, (v₀ a).re * reC y a := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h3 : (Fin.castAdd m a).succ = ⟨a.1 + 1, by omega⟩ := by ext; simp
        rw [h3]
        simp [x, reC, a.2]
      have hB : ∑ a : Fin m, x (Fin.natAdd m a).succ * coeff y (Fin.natAdd m a).succ =
          - ∑ a : Fin m, (v₀ a).im * imC y a := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h3 : (Fin.natAdd m a).succ = ⟨m + a.1 + 1, by omega⟩ := by ext; simp; omega
        rw [h3]
        simp [x, imC]
      rw [hA, hB, Finset.sum_add_distrib]
      ring
    have hR : (∑ i : Fin ((m + m) + 1), x i •
        (if h : i.1 = 0 then v₀ else ws ⟨i.1 - 1, by omega⟩)) = 0 := by
      ext b
      simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Pi.zero_apply]
      rw [Fin.sum_univ_succ]
      have hx0 : x 0 = 1 := by simp [x]
      simp only [hx0, Complex.ofReal_one, one_mul, Fin.val_zero, ↓reduceDIte]
      rw [Fin.sum_univ_add]
      have hA : ∑ a : Fin m, (x (Fin.castAdd m a).succ : ℂ) *
          (if h : (Fin.castAdd m a).succ.1 = 0 then v₀ else ws ⟨(Fin.castAdd m a).succ.1 - 1, by omega⟩) b =
          - ((v₀ b).re : ℂ) := by
        rw [Finset.sum_eq_single b]
        · simp [x, ws, eR, b.2]
        · intro a _ hab
          simp [ws, eR, a.2, Ne.symm hab]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      have hB : ∑ a : Fin m, (x (Fin.natAdd m a).succ : ℂ) *
          (if h : (Fin.natAdd m a).succ.1 = 0 then v₀ else ws ⟨(Fin.natAdd m a).succ.1 - 1, by omega⟩) b =
          - (((v₀ b).im : ℂ) * Complex.I) := by
        rw [Finset.sum_eq_single b]
        · simp [x, ws, eI]
        · intro a _ hab
          simp [ws, eI, Ne.symm hab]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hA, hB]
      have hreim := Complex.re_add_im (v₀ b)
      linear_combination -hreim
    have hp0 : p y 0 = 0 := by
      have := hp_rsmul y 0 0; simpa using this
    rw [hL, hR, hp0] at h
    linarith
  -- Helper: Re (∑ a, c a * lam y a) = ∑ a, ((c a).re * reC y a + (c a).im * imC y a)
  have hre : ∀ y (c : Fin m → ℂ),
      (∑ a, c a * lam y a).re = ∑ a : Fin m, ((c a).re * reC y a + (c a).im * imC y a) := by
    intro y c
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [lam, Complex.mul_re]
  have hnorm_bound : ∀ y (c : Fin m → ℂ), ‖∑ a, c a * lam y a‖ ≤ p y c := by
    intro y c
    set z : ℂ := ∑ a, c a * lam y a
    by_cases hz : z = 0
    · rw [hz, norm_zero]
      have h0 := hp_rsmul y 0 c
      have h1 := hp_add y c (-c)
      have hneg : p y (-c) = p y c := by simpa using hp_rsmul y (-1) c
      simp at h0; rw [add_neg_cancel, h0, hneg] at h1; linarith
    · let u : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hnz, div_self (ne_of_gt hnz)]
      have huz : (u * z).re = ‖z‖ := by
        have h1 : u * z = (‖z‖ : ℂ) := by
          dsimp [u]
          rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq,
            Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hnz))]
        rw [h1, Complex.ofReal_re]
      have hmul : u * z = ∑ a, (u • c) a * lam y a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [mul_assoc]
      calc ‖z‖ = (∑ a, (u • c) a * lam y a).re := by rw [← hmul, huz]
        _ ≤ p y (u • c) := by rw [hre]; exact hell_le y (u • c)
        _ = p y c := by rw [hp_smul, hu_norm, one_mul]
  refine ⟨lam, ?_, hnorm_bound, ?_⟩
  · intro a
    exact (Complex.continuous_ofReal.measurable.comp (hcm ⟨a.1 + 1, by omega⟩)).sub
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hcm ⟨m + a.1 + 1, by omega⟩)))
  · intro y
    set z : ℂ := ∑ a, v₀ a * lam y a
    have hre_z : z.re = p y v₀ := by rw [hre]; exact hell_v0 y
    have hnorm_z : ‖z‖ ≤ p y v₀ := hnorm_bound y v₀
    have him_z : z.im = 0 := by
      have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        have hns := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply] at hns
        linarith [sq z.re, sq z.im]
      have hle : ‖z‖ ^ 2 ≤ (p y v₀) ^ 2 := by
        nlinarith [norm_nonneg z]
      have him2 : z.im ^ 2 ≤ 0 := by
        rw [hre_z] at hsq
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm him2 (sq_nonneg _))
    exact Complex.ext (by simp [hre_z]) (by simp [him_z])

/-! ### Section 4: Duality for `mixedNorm` via simple dual test functions -/

private lemma enorm_ofReal_toReal {u : ℝ≥0∞} (hu : u ≠ ⊤) :
    ‖(u.toReal : ℂ)‖ₑ = u := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hu]

private lemma ellNorm_ofReal_eq {s : ℝ≥0∞} (u : ℕ → ℝ≥0∞) (hu : ∀ j, u j ≠ ⊤) :
    OMA.S_mo_364687.ellNorm s (fun j => ((u j).toReal : ℂ)) =
      if s = ⊤ then ⨆ j : ℕ, u j
      else (∑' j : ℕ, (u j) ^ s.toReal) ^ (1 / s.toReal) := by
  have hnorm : ∀ j, ‖((u j).toReal : ℂ)‖ₑ = u j := fun j => enorm_ofReal_toReal (hu j)
  simp only [OMA.S_mo_364687.ellNorm, hnorm]

private lemma holder_sub_one_mul {a b : ℝ} (h : a.HolderConjugate b) :
    (a - 1) * b = a := by
  have h1 := h.inv_add_inv_eq_one
  have ha : a ≠ 0 := ne_of_gt h.pos
  have hb : b ≠ 0 := ne_of_gt h.symm.pos
  field_simp [ha, hb] at h1
  linarith

private lemma lintegral_dual_meas_of_simple
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {q s : ℝ≥0∞} {N : ℕ} {g : ℕ → Y → ℂ} (hgM : ∀ j, Measurable (g j))
    (C : ℝ≥0∞)
    (hdual : ∀ h : ℕ → Y → ℂ,
      OMA.S_mo_364687.IsFiniteSimpleSeq ν h →
      (∀ j, N ≤ j → h j = 0) →
      (∀ j y, (h j y).im = 0 ∧ 0 ≤ (h j y).re) →
      OMA.S_mo_364687.mixedNorm ν (conjExp q) (conjExp s) h ≤ 1 →
      ∫⁻ y, (∑ j ∈ Finset.range N, ‖g j y‖ₑ * ‖h j y‖ₑ) ∂ν ≤ C)
    (E : Set Y) (hEm : MeasurableSet E) (hEfin : ν E < ⊤)
    (H : ℕ → Y → ℝ≥0∞)
    (hHm : ∀ j, Measurable (H j))
    (hHN : ∀ j, N ≤ j → H j = 0)
    (hHE : ∀ j y, y ∉ E → H j y = 0)
    (hHtop : ∀ j y, H j y ≠ ⊤)
    (hHnorm : OMA.S_mo_364687.mixedNorm ν (conjExp q) (conjExp s)
      (fun j y => ((H j y).toReal : ℂ)) ≤ 1) :
    ∫⁻ y, (∑ j ∈ Finset.range N, ‖g j y‖ₑ * H j y) ∂ν ≤ C := by
  classical
  let Hn : ℕ → ℕ → Y → ℝ≥0∞ := fun m j y =>
    if j < N ∧ y ∈ E then SimpleFunc.eapprox (H j) m y else 0
  have hHn_le : ∀ m j y, Hn m j y ≤ H j y := by
    intro m j y
    dsimp [Hn]
    split_ifs
    · calc SimpleFunc.eapprox (H j) m y
          ≤ ⨆ n, SimpleFunc.eapprox (H j) n y := le_iSup (fun n => SimpleFunc.eapprox (H j) n y) m
        _ = H j y := SimpleFunc.iSup_eapprox_apply (hHm j) y
    · exact bot_le
  have hHn_top : ∀ m j y, Hn m j y ≠ ⊤ := fun m j y =>
    ne_top_of_le_ne_top (hHtop j y) (hHn_le m j y)
  have hHn_mono : ∀ j y, Monotone (fun m => Hn m j y) := by
    intro j y m₁ m₂ hm
    dsimp [Hn]
    split_ifs
    · exact SimpleFunc.monotone_eapprox (H j) hm y
    · exact le_rfl
  have hHn_sup : ∀ j y, (⨆ m, Hn m j y) = H j y := by
    intro j y
    by_cases h : j < N ∧ y ∈ E
    · simp only [Hn, h, and_self, ↓reduceIte]
      exact SimpleFunc.iSup_eapprox_apply (hHm j) y
    · have h0 : H j y = 0 := by
        by_cases hj : j < N
        · exact hHE j y (fun hy => h ⟨hj, hy⟩)
        · rw [hHN j (not_lt.mp hj)]; rfl
      simp [Hn, h, h0]
  have hstep : ∀ m, ∫⁻ y, (∑ j ∈ Finset.range N, ‖g j y‖ₑ * Hn m j y) ∂ν ≤ C := by
    intro m
    let h : ℕ → Y → ℂ := fun j y => ((Hn m j y).toReal : ℂ)
    have hh_enorm : ∀ j y, ‖h j y‖ₑ = Hn m j y := fun j y =>
      enorm_ofReal_toReal (hHn_top m j y)
    have hh_simp : OMA.S_mo_364687.IsFiniteSimpleSeq ν h := by
      refine ⟨⟨N, fun j hj => ?_⟩, fun j => ?_⟩
      · ext y
        have hnot : ¬ (j < N ∧ y ∈ E) := fun ⟨h1, _⟩ => by omega
        simp [h, Hn, hnot]
      · have hmeas : Measurable (h j) := by
          refine Complex.continuous_ofReal.measurable.comp (ENNReal.measurable_toReal.comp ?_)
          by_cases hj : j < N
          · have : Hn m j = E.indicator (SimpleFunc.eapprox (H j) m) := by
              ext y; by_cases hy : y ∈ E <;> simp [Hn, hj, hy]
            rw [this]
            exact (SimpleFunc.eapprox (H j) m).measurable.indicator hEm
          · have : Hn m j = 0 := by ext y; simp [Hn, hj]
            rw [this]; exact measurable_const
        have hfin : (Set.range (h j)).Finite := by
          have hsub : Set.range (h j) ⊆
              (fun z : ℝ≥0∞ => (z.toReal : ℂ)) ''
                (insert 0 (Set.range (SimpleFunc.eapprox (H j) m))) := by
            rintro _ ⟨y, rfl⟩
            dsimp [h, Hn]
            split_ifs
            · exact ⟨_, Or.inr ⟨y, rfl⟩, rfl⟩
            · exact ⟨0, Or.inl rfl, rfl⟩
          exact (((SimpleFunc.eapprox (H j) m).finite_range.insert 0).image _).subset hsub
        have hsupp : ν (Function.support (h j)) < ⊤ := by
          refine lt_of_le_of_lt (measure_mono ?_) hEfin
          intro y hy
          by_contra hyE
          have hnot : ¬ (j < N ∧ y ∈ E) := fun ⟨_, h2⟩ => hyE h2
          simp [Function.mem_support, h, Hn, hnot] at hy
        exact ⟨hmeas, hfin, hsupp⟩
    have hh_N : ∀ j, N ≤ j → h j = 0 := fun j hj => by
      ext y
      have hnot : ¬ (j < N ∧ y ∈ E) := fun ⟨h1, _⟩ => by omega
      simp [h, Hn, hnot]
    have hh_re : ∀ j y, (h j y).im = 0 ∧ 0 ≤ (h j y).re := fun j y => by
      simp [h, ENNReal.toReal_nonneg]
    have hh_norm : OMA.S_mo_364687.mixedNorm ν (conjExp q) (conjExp s) h ≤ 1 := by
      refine (mixedNorm_mono (one_le_conjExp q) (one_le_conjExp s) fun j y => ?_).trans hHnorm
      rw [hh_enorm j y, enorm_ofReal_toReal (hHtop j y)]
      exact hHn_le m j y
    have hres := hdual h hh_simp hh_N hh_re hh_norm
    simpa only [hh_enorm] using hres
  have hsum_iSup : ∀ (S : Finset ℕ) (f : ℕ → ℕ → ℝ≥0∞),
      (∀ j, Monotone (f j)) →
      (∑ j ∈ S, ⨆ m, f j m) = ⨆ m, ∑ j ∈ S, f j m := by
    intro S f hf
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons, ih]
      refine le_antisymm ?_
        (iSup_le fun m => add_le_add (le_iSup (fun m' => f a m') m)
          (le_iSup (fun m' => ∑ j ∈ s, f j m') m))
      rw [ENNReal.iSup_add]
      refine iSup_le fun m₁ => ?_
      rw [ENNReal.add_iSup]
      refine iSup_le fun m₂ => ?_
      refine le_iSup_of_le (max m₁ m₂) ?_
      exact add_le_add (hf a (le_max_left _ _))
        (Finset.sum_le_sum fun j _ => hf j (le_max_right _ _))
  have hsup_eq : (fun y => ∑ j ∈ Finset.range N, ‖g j y‖ₑ * H j y) =
      fun y => ⨆ m, ∑ j ∈ Finset.range N, ‖g j y‖ₑ * Hn m j y := by
    ext y
    have h1 : ∀ j, ‖g j y‖ₑ * H j y = ⨆ m, ‖g j y‖ₑ * Hn m j y := fun j => by
      rw [← hHn_sup j y, ENNReal.mul_iSup]
    simp_rw [h1]
    exact hsum_iSup (Finset.range N) (fun j m => ‖g j y‖ₑ * Hn m j y)
      (fun j m₁ m₂ hm => mul_le_mul_of_nonneg_left (hHn_mono j y hm) (by positivity))
  rw [hsup_eq, lintegral_iSup]
  · exact iSup_le hstep
  · intro m
    refine Finset.measurable_sum _ fun j _ => (hgM j).enorm.mul ?_
    by_cases hj : j < N
    · have : Hn m j = E.indicator (SimpleFunc.eapprox (H j) m) := by
        ext y; by_cases hy : y ∈ E <;> simp [Hn, hj, hy]
      rw [this]
      exact (SimpleFunc.eapprox (H j) m).measurable.indicator hEm
    · have : Hn m j = 0 := by ext y; simp [Hn, hj]
      rw [this]; exact measurable_const
  · intro m₁ m₂ hm y
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hHn_mono j y hm) (by positivity)

private lemma ellNorm_dual_witness
    {Y : Type*} [MeasurableSpace Y]
    {s : ℝ≥0∞} (hs : 1 ≤ s) {N : ℕ}
    (E : Set Y) (hEm : MeasurableSet E)
    (u : ℕ → Y → ℝ≥0∞)
    (hu_meas : ∀ j, Measurable (u j))
    (hu_N : ∀ j, N ≤ j → u j = 0)
    (hu_E : ∀ j y, y ∉ E → u j y = 0)
    (hu_top : ∀ j y, u j y ≠ ⊤) :
    ∃ w : ℕ → Y → ℝ≥0∞,
      (∀ j, Measurable (w j)) ∧
      (∀ j, N ≤ j → w j = 0) ∧
      (∀ j y, y ∉ E → w j y = 0) ∧
      (∀ j y, w j y ≤ 1) ∧
      (∀ y, OMA.S_mo_364687.ellNorm (conjExp s) (fun j => ((w j y).toReal : ℂ)) ≤ 1) ∧
      (∀ y, ∑ j ∈ Finset.range N, u j y * w j y =
        OMA.S_mo_364687.ellNorm s (fun j => ((u j y).toReal : ℂ))) := by
  classical
  let v : Y → ℝ≥0∞ := fun y => OMA.S_mo_364687.ellNorm s (fun j => ((u j y).toReal : ℂ))
  have hv_eq : ∀ y, v y = if s = ⊤ then ⨆ j : ℕ, u j y
      else (∑' j : ℕ, (u j y) ^ s.toReal) ^ (1 / s.toReal) := fun y =>
    ellNorm_ofReal_eq (fun j => u j y) (fun j => hu_top j y)
  have hv_fin_sum : ∀ y, v y = if s = ⊤ then ⨆ j : Fin N, u j.1 y
      else (∑ j ∈ Finset.range N, (u j y) ^ s.toReal) ^ (1 / s.toReal) := by
    intro y
    rw [hv_eq y]
    split_ifs with hstop
    · refine le_antisymm (iSup_le fun j => ?_) (iSup_le fun j => le_iSup (fun n => u n y) j.1)
      by_cases hj : j < N
      · exact le_iSup (fun i : Fin N => u i.1 y) ⟨j, hj⟩
      · simp [hu_N j (not_lt.mp hj)]
    · congr 1
      rw [tsum_eq_sum]
      intro j hj
      have hpos : 0 < s.toReal := toReal_pos_of_one_le hs hstop
      rw [Finset.mem_range, not_lt] at hj
      simp [hu_N j hj, ENNReal.zero_rpow_of_pos hpos]
  have hv_meas : Measurable v :=
    ellNorm_measurable fun j => Complex.continuous_ofReal.measurable.comp
      (ENNReal.measurable_toReal.comp (hu_meas j))
  have hv_zero_out : ∀ y, y ∉ E → v y = 0 := fun y hy => by
    have : (fun j => ((u j y).toReal : ℂ)) = 0 := by ext j; simp [hu_E j y hy]
    dsimp [v]; rw [this]; exact ellNorm_zero hs
  have hv_bdd : ∀ y, v y ≠ ⊤ := by
    intro y
    rw [hv_fin_sum y]
    split_ifs with hstop
    · by_cases hN0 : N = 0
      · subst hN0; simp
      · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin N => u i.1 y) hne
        exact ne_top_of_le_ne_top (hu_top i₀.1 y) (iSup_le fun i => hi₀ i (Finset.mem_univ _))
    · have hpos : 0 ≤ s.toReal := le_of_lt (toReal_pos_of_one_le hs hstop)
      refine ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpos) ?_
      exact (ENNReal.sum_lt_top.mpr fun j _ =>
        lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hpos (hu_top j y))).ne
  by_cases hs1 : s = 1
  · subst hs1
    let w : ℕ → Y → ℝ≥0∞ := fun j y => if j < N ∧ y ∈ E then 1 else 0
    refine ⟨w, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j < N
      · have : w j = E.indicator 1 := by ext y; by_cases hy : y ∈ E <;> simp [w, hj, hy]
        rw [this]; exact measurable_const.indicator hEm
      · have : w j = 0 := by ext y; simp [w, hj]
        rw [this]; exact measurable_const
    · intro j hj; ext y; simp [w, not_lt.mpr hj]
    · intro j y hy; simp [w, hy]
    · intro j y; dsimp [w]; split_ifs <;> simp
    · intro y
      rw [ellNorm_ofReal_eq _ (fun j => by dsimp [w]; split_ifs <;> simp)]
      simp only [conjExp_one, ↓reduceIte]
      exact iSup_le fun j => by dsimp [w]; split_ifs <;> simp
    · intro y
      change ∑ j ∈ Finset.range N, u j y * w j y = v y
      by_cases hy : y ∈ E
      · rw [hv_fin_sum y]
        simp only [ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one, ENNReal.rpow_one, div_one]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp [w, hj, hy]
      · simp [hu_E _ y hy, hv_zero_out y hy]
  · by_cases hstop : s = ⊤
    · subst hstop
      let w : ℕ → Y → ℝ≥0∞ := fun j y =>
        if j < N ∧ y ∈ E ∧ u j y = v y ∧ ∀ i < j, u i y ≠ v y then 1 else 0
      have hw_meas : ∀ j, Measurable (w j) := fun j => by
        let S : Set Y := {y | j < N ∧ y ∈ E ∧ u j y = v y ∧ ∀ i < j, u i y ≠ v y}
        have hSm : MeasurableSet S := by
          have h1 : MeasurableSet {y : Y | j < N} := MeasurableSet.const _
          have h3 : MeasurableSet {y : Y | u j y = v y} :=
            measurableSet_eq_fun (hu_meas j) hv_meas
          have h4 : MeasurableSet {y : Y | ∀ i < j, u i y ≠ v y} := by
            have : {y : Y | ∀ i < j, u i y ≠ v y} =
                ⋂ i ∈ Finset.range j, {y : Y | u i y ≠ v y} := by
              ext y; simp [Finset.mem_range]
            rw [this]
            exact Finset.measurableSet_biInter _ fun i _ =>
              (measurableSet_eq_fun (hu_meas i) hv_meas).compl
          exact h1.inter (hEm.inter (h3.inter h4))
        have : w j = S.indicator 1 := by
          ext y
          by_cases hy : y ∈ S
          · rw [Set.indicator_of_mem hy]; exact if_pos hy
          · rw [Set.indicator_of_notMem hy]; exact if_neg hy
        rw [this]; exact measurable_const.indicator hSm
      refine ⟨w, hw_meas, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; ext y; simp [w, not_lt.mpr hj]
      · intro j y hy; simp [w, hy]
      · intro j y; dsimp [w]; split_ifs <;> simp
      · intro y
        rw [ellNorm_ofReal_eq _ (fun j => by dsimp [w]; split_ifs <;> simp)]
        simp only [conjExp_top, ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one,
          ENNReal.rpow_one, div_one]
        by_cases hex : ∃ j, w j y = 1
        · obtain ⟨j₀, hj₀⟩ := hex
          rw [tsum_eq_single j₀]
          · rw [hj₀]
          · intro j hne
            by_contra h0
            have hj : w j y = 1 := by
              dsimp [w] at h0 ⊢; split_ifs at h0 ⊢ <;> simp_all
            have hA : u j₀ y = v y ∧ ∀ i < j₀, u i y ≠ v y := by
              dsimp [w] at hj₀; split_ifs at hj₀ with hc; exact ⟨hc.2.2.1, hc.2.2.2⟩; simp at hj₀
            have hB : u j y = v y ∧ ∀ i < j, u i y ≠ v y := by
              dsimp [w] at hj; split_ifs at hj with hc; exact ⟨hc.2.2.1, hc.2.2.2⟩; simp at hj
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hA.2 j hlt hB.1
            · exact hB.2 j₀ hgt hA.1
        · have h0 : ∀ j, w j y = 0 := fun j => by
            have hne : w j y ≠ 1 := fun h1 => hex ⟨j, h1⟩
            dsimp [w] at hne ⊢; split_ifs at hne ⊢ <;> simp_all
          simp [h0]
      · intro y
        change ∑ j ∈ Finset.range N, u j y * w j y = v y
        by_cases hN0 : N = 0
        · subst hN0; rw [hv_fin_sum y]; simp
        · by_cases hy : y ∈ E
          · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
              ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
            obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ
              (fun i : Fin N => u i.1 y) hne
            have hv_att : u i_max.1 y = v y := by
              rw [hv_fin_sum y]; simp only [↓reduceIte]
              exact le_antisymm (le_iSup (fun i : Fin N => u i.1 y) i_max)
                (iSup_le fun i => hi_max i (Finset.mem_univ _))
            let P : ℕ → Prop := fun j => j < N ∧ u j y = v y
            have hPex : ∃ j, P j := ⟨i_max.1, i_max.2, hv_att⟩
            let j₀ := Nat.find hPex
            have hj₀P : P j₀ := Nat.find_spec hPex
            have hj₀_min : ∀ i < j₀, u i y ≠ v y := fun i hi heq =>
              Nat.find_min hPex hi ⟨lt_trans hi hj₀P.1, heq⟩
            rw [Finset.sum_eq_single j₀]
            · have hw1 : w j₀ y = 1 := if_pos ⟨hj₀P.1, hy, hj₀P.2, hj₀_min⟩
              rw [hw1, mul_one, hj₀P.2]
            · intro j _ hne'
              have hw0 : w j y = 0 := by
                dsimp [w]; split_ifs with hc
                · exfalso
                  rcases lt_or_gt_of_ne hne' with hlt | hgt
                  · exact hj₀_min j hlt hc.2.2.1
                  · exact hc.2.2.2 j₀ hgt hj₀P.2
                · rfl
              rw [hw0, mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr hj₀P.1) hnot
          · simp [hu_E _ y hy, hv_zero_out y hy]
    · -- Case 1 < s < ⊤
      have hsgt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
      have hspos : 0 < s.toReal := toReal_pos_of_one_le hs hstop
      have hsgt1 : 1 < s.toReal := by
        have := ENNReal.toReal_strict_mono hstop hsgt; simpa using this
      have hc : s.toReal.HolderConjugate (conjExp s).toReal := holderConjugate_conjExp hsgt hstop
      have hctop : conjExp s ≠ ⊤ := mt (conjExp_eq_top_iff hs).mp hs1
      let α : ℝ := s.toReal - 1
      have hαpos : 0 < α := sub_pos.mpr hsgt1
      let w : ℕ → Y → ℝ≥0∞ := fun j y =>
        if j < N ∧ y ∈ E ∧ v y ≠ 0 then (u j y / v y) ^ α else 0
      have hw_le1 : ∀ j y, w j y ≤ 1 := fun j y => by
        dsimp [w]; split_ifs with h
        · have hule : u j y ≤ v y := by
            have := enorm_le_ellNorm hs (fun i => ((u i y).toReal : ℂ)) j
            rwa [enorm_ofReal_toReal (hu_top j y)] at this
          have hdiv : u j y / v y ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hule)
          calc (u j y / v y) ^ α ≤ 1 ^ α := ENNReal.rpow_le_rpow hdiv (le_of_lt hαpos)
            _ = 1 := ENNReal.one_rpow _
        · exact bot_le
      have hw_meas : ∀ j, Measurable (w j) := fun j => by
        let S : Set Y := {y | j < N ∧ y ∈ E ∧ v y ≠ 0}
        have hSm : MeasurableSet S :=
          (MeasurableSet.const _).inter
            (hEm.inter (measurableSet_eq_fun hv_meas measurable_const).compl)
        have : w j = S.indicator (fun y => (u j y / v y) ^ α) := by
          ext y
          by_cases hy : y ∈ S
          · rw [Set.indicator_of_mem hy]; exact if_pos hy
          · rw [Set.indicator_of_notMem hy]; exact if_neg hy
        rw [this]
        exact ((hu_meas j).div hv_meas).pow_const α |>.indicator hSm
      refine ⟨w, hw_meas, ?_, ?_, hw_le1, ?_, ?_⟩
      · intro j hj; ext y; simp [w, not_lt.mpr hj]
      · intro j y hy; simp [w, hy]
      · intro y
        rw [ellNorm_ofReal_eq _ (fun j => ne_top_of_le_ne_top ENNReal.one_ne_top (hw_le1 j y))]
        simp only [hctop, ↓reduceIte]
        by_cases hvy : y ∈ E ∧ v y ≠ 0
        · have htsum : ∑' j : ℕ, (w j y) ^ (conjExp s).toReal = 1 := by
            rw [tsum_eq_sum (s := Finset.range N)]
            · have hαc : α * (conjExp s).toReal = s.toReal := holder_sub_one_mul hc
              have hterm : ∀ j ∈ Finset.range N,
                  (w j y) ^ (conjExp s).toReal = (u j y) ^ s.toReal * ((v y) ^ s.toReal)⁻¹ := by
                intro j hj
                rw [Finset.mem_range] at hj
                have hwj : w j y = (u j y / v y) ^ α := if_pos ⟨hj, hvy.1, hvy.2⟩
                rw [hwj, ← ENNReal.rpow_mul, hαc,
                  ENNReal.div_rpow_of_nonneg _ _ (le_of_lt hspos), div_eq_mul_inv]
              rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
              have hvpow : (v y) ^ s.toReal = ∑ j ∈ Finset.range N, (u j y) ^ s.toReal := by
                rw [hv_fin_sum y, if_neg hstop, ← ENNReal.rpow_mul,
                  one_div_mul_cancel (ne_of_gt hspos), ENNReal.rpow_one]
              rw [← hvpow]
              exact ENNReal.mul_inv_cancel
                (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hvy.2) (hv_bdd y)).ne'
                (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hspos) (hv_bdd y))
            · intro j hj
              rw [Finset.mem_range, not_lt] at hj
              simp [w, not_lt.mpr hj, ENNReal.zero_rpow_of_pos hc.symm.pos]
          rw [htsum, ENNReal.one_rpow]
        · have hw0 : ∀ j, w j y = 0 := fun j => by
            dsimp [w]; split_ifs with h
            · exact absurd ⟨h.2.1, h.2.2⟩ hvy
            · rfl
          have h1 : (∑' j : ℕ, (w j y) ^ (conjExp s).toReal) = 0 := by
            simp [hw0, ENNReal.zero_rpow_of_pos hc.symm.pos]
          rw [h1, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hc.symm.pos)]
          exact bot_le
      · intro y
        change ∑ j ∈ Finset.range N, u j y * w j y = v y
        by_cases hvy : y ∈ E ∧ v y ≠ 0
        · have hterm : ∀ j ∈ Finset.range N,
              u j y * w j y = (u j y) ^ s.toReal * ((v y) ^ α)⁻¹ := by
            intro j hj
            rw [Finset.mem_range] at hj
            have hwj : w j y = (u j y / v y) ^ α := if_pos ⟨hj, hvy.1, hvy.2⟩
            rw [hwj, ENNReal.div_rpow_of_nonneg _ _ (le_of_lt hαpos), div_eq_mul_inv,
              ← mul_assoc]
            congr 1
            have hexp : s.toReal = 1 + α := by dsimp [α]; ring
            rw [hexp, ENNReal.rpow_add_of_nonneg 1 α zero_le_one (le_of_lt hαpos),
              ENNReal.rpow_one]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
          have hvpow : ∑ j ∈ Finset.range N, (u j y) ^ s.toReal = (v y) ^ s.toReal := by
            rw [hv_fin_sum y, if_neg hstop, ← ENNReal.rpow_mul,
              one_div_mul_cancel (ne_of_gt hspos), ENNReal.rpow_one]
          rw [hvpow]
          have hsplit : (v y) ^ s.toReal = v y * (v y) ^ α := by
            have hexp : s.toReal = 1 + α := by dsimp [α]; ring
            rw [hexp, ENNReal.rpow_add_of_nonneg 1 α zero_le_one (le_of_lt hαpos),
              ENNReal.rpow_one]
          rw [hsplit, mul_assoc,
            ENNReal.mul_inv_cancel
              (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hvy.2) (hv_bdd y)).ne'
              (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hαpos) (hv_bdd y)),
            mul_one]
        · by_cases hy : y ∈ E
          · have hv0 : v y = 0 := by tauto
            have hu0 : ∀ j, u j y = 0 := fun j => by
              have h := enorm_le_ellNorm hs (fun i => ((u i y).toReal : ℂ)) j
              rw [enorm_ofReal_toReal (hu_top j y)] at h
              exact nonpos_iff_eq_zero.mp (h.trans hv0.le)
            simp [hu0, hv0]
          · simp [hu_E _ y hy, hv_zero_out y hy]

private lemma ennreal_iSup_rpow {ι : Type*} (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (⨆ i, f i) ^ r = ⨆ i, (f i) ^ r :=
  (ENNReal.orderIsoRpow r hr).map_iSup f

/-- Duality upper bound for `mixedNorm` on finitely many coordinates over a `σ`-finite space. -/
private lemma mixedNorm_le_of_forall_simple_dual
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s)
    {N : ℕ} {g : ℕ → Y → ℂ} (hgN : ∀ j, N ≤ j → g j = 0) (hgM : ∀ j, Measurable (g j))
    (C : ℝ≥0∞)
    (hdual : ∀ h : ℕ → Y → ℂ,
      OMA.S_mo_364687.IsFiniteSimpleSeq ν h →
      (∀ j, N ≤ j → h j = 0) →
      (∀ j y, (h j y).im = 0 ∧ 0 ≤ (h j y).re) →
      OMA.S_mo_364687.mixedNorm ν (conjExp q) (conjExp s) h ≤ 1 →
      ∫⁻ y, (∑ j ∈ Finset.range N, ‖g j y‖ₑ * ‖h j y‖ₑ) ∂ν ≤ C) :
    OMA.S_mo_364687.mixedNorm ν q s g ≤ C := by
  classical
  let E : ℕ → Set Y := spanningSets ν
  have hE_meas : ∀ k, MeasurableSet (E k) := measurableSet_spanningSets ν
  have hE_fin : ∀ k, ν (E k) < ⊤ := measure_spanningSets_lt_top ν
  have hE_mono : Monotone E := monotone_spanningSets ν
  have hE_univ : (⋃ k, E k) = Set.univ := iUnion_spanningSets ν
  let uk : ℕ → ℕ → Y → ℝ≥0∞ := fun k j y =>
    if y ∈ E k then min ‖g j y‖ₑ (k : ℝ≥0∞) else 0
  have huk_le : ∀ k j y, uk k j y ≤ ‖g j y‖ₑ := fun k j y => by
    dsimp [uk]; split_ifs
    · exact min_le_left _ _
    · exact bot_le
  have huk_top : ∀ k j y, uk k j y ≠ ⊤ := fun k j y =>
    ne_top_of_le_ne_top enorm_ne_top (huk_le k j y)
  have huk_N : ∀ k j, N ≤ j → uk k j = 0 := fun k j hj => by
    ext y; simp [uk, hgN j hj]
  have huk_meas : ∀ k j, Measurable (uk k j) := fun k j => by
    have : uk k j = (E k).indicator (fun y => min ‖g j y‖ₑ (k : ℝ≥0∞)) := by
      ext y; by_cases hy : y ∈ E k <;> simp [uk, hy]
    rw [this]
    exact ((hgM j).enorm.min measurable_const).indicator (hE_meas k)
  have huk_mono : ∀ j y, Monotone (fun k => uk k j y) := by
    intro j y k₁ k₂ hk
    dsimp [uk]
    split_ifs with h1 h2
    · exact min_le_min_left _ (Nat.cast_le.mpr hk)
    · exact absurd (hE_mono hk h1) h2
    · exact bot_le
    · exact le_rfl
  have huk_sup : ∀ j y, (⨆ k, uk k j y) = ‖g j y‖ₑ := by
    intro j y
    refine le_antisymm (iSup_le fun k => huk_le k j y) ?_
    have hy : y ∈ ⋃ k, E k := by rw [hE_univ]; trivial
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hy
    obtain ⟨k₁, hk₁⟩ := exists_nat_ge ‖g j y‖
    let k := max k₀ k₁
    refine le_iSup_of_le k ?_
    have hyk : y ∈ E k := hE_mono (le_max_left _ _) hk₀
    simp only [uk, hyk, ↓reduceIte, le_min_iff, le_refl, true_and]
    calc ‖g j y‖ₑ = ENNReal.ofReal ‖g j y‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (k₁ : ℝ) := ENNReal.ofReal_le_ofReal hk₁
      _ = (k₁ : ℝ≥0∞) := by simp
      _ ≤ (k : ℝ≥0∞) := Nat.cast_le.mpr (le_max_right _ _)
  -- Step 3: prove the bound for each truncated uk k
  have htrunc : ∀ k, OMA.S_mo_364687.mixedNorm ν q s
      (fun j y => ((uk k j y).toReal : ℂ)) ≤ C := by
    intro k
    let u : ℕ → Y → ℝ≥0∞ := uk k
    let v : Y → ℝ≥0∞ := fun y => OMA.S_mo_364687.ellNorm s (fun j => ((u j y).toReal : ℂ))
    have hv_meas : Measurable v :=
      ellNorm_measurable fun j => Complex.continuous_ofReal.measurable.comp
        (ENNReal.measurable_toReal.comp (huk_meas k j))
    have hv_zero_out : ∀ y, y ∉ E k → v y = 0 := fun y hy => by
      have : (fun j => ((u j y).toReal : ℂ)) = 0 := by ext j; simp [u, uk, hy]
      dsimp [v]; rw [this]; exact ellNorm_zero hs
    obtain ⟨w, hw_meas, hw_N, _hw_E, hw_le1, hw_norm, hw_pair⟩ :=
      ellNorm_dual_witness hs (E k) (hE_meas k) u (huk_meas k) (huk_N k)
        (fun j y hy => by simp [u, uk, hy]) (huk_top k)
    have hv_le_M : ∀ y, v y ≤ (N : ℝ≥0∞) * (k : ℝ≥0∞) := fun y => by
      dsimp [v]
      rw [← hw_pair y]
      calc ∑ j ∈ Finset.range N, u j y * w j y
          ≤ ∑ _j ∈ Finset.range N, (k : ℝ≥0∞) * 1 :=
            Finset.sum_le_sum fun j _ => mul_le_mul'
              (by dsimp [u, uk]; split_ifs; exact min_le_right _ _; exact bot_le) (hw_le1 j y)
        _ = (N : ℝ≥0∞) * (k : ℝ≥0∞) := by simp
    have hv_bdd : ∀ y, v y ≠ ⊤ := fun y =>
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.natCast_ne_top k))
        (hv_le_M y)
    have hphi_bound : ∀ (φ : Y → ℝ≥0∞), Measurable φ →
        (∀ y, y ∉ E k → φ y = 0) →
        (∀ y, φ y ≠ ⊤) →
        (if conjExp q = ⊤ then essSup φ ν
          else (∫⁻ y, φ y ^ (conjExp q).toReal ∂ν) ^ (1 / (conjExp q).toReal)) ≤ 1 →
        ∫⁻ y, v y * φ y ∂ν ≤ C := by
      intro φ hφm hφE hφtop hφnorm
      let H : ℕ → Y → ℝ≥0∞ := fun j y => φ y * w j y
      have hH_top : ∀ j y, H j y ≠ ⊤ := fun j y =>
        ENNReal.mul_ne_top (hφtop y) (ne_top_of_le_ne_top ENNReal.one_ne_top (hw_le1 j y))
      have hH_norm : OMA.S_mo_364687.mixedNorm ν (conjExp q) (conjExp s)
          (fun j y => ((H j y).toReal : ℂ)) ≤ 1 := by
        have hell_le : ∀ y, OMA.S_mo_364687.ellNorm (conjExp s)
            (fun j => ((H j y).toReal : ℂ)) ≤ φ y := by
          intro y
          have hmul : (fun j => ((H j y).toReal : ℂ)) =
              fun j => ((φ y).toReal : ℂ) * ((w j y).toReal : ℂ) := by
            ext j; dsimp [H]; rw [ENNReal.toReal_mul, Complex.ofReal_mul]
          rw [hmul, ellNorm_smul (one_le_conjExp s), enorm_ofReal_toReal (hφtop y)]
          calc φ y * OMA.S_mo_364687.ellNorm (conjExp s) (fun j => ((w j y).toReal : ℂ))
              ≤ φ y * 1 := mul_le_mul_of_nonneg_left (hw_norm y) (by positivity)
            _ = φ y := mul_one _
        unfold OMA.S_mo_364687.mixedNorm
        split_ifs with hctop
        · simp only [hctop, ↓reduceIte] at hφnorm
          exact (essSup_mono_ae (Filter.Eventually.of_forall hell_le)).trans hφnorm
        · simp only [hctop, ↓reduceIte] at hφnorm
          have hpos : 0 ≤ (conjExp q).toReal :=
            le_of_lt (toReal_pos_of_one_le (one_le_conjExp q) hctop)
          refine (ENNReal.rpow_le_rpow
            (lintegral_mono fun y => ENNReal.rpow_le_rpow (hell_le y) hpos)
            (one_div_nonneg.mpr hpos)).trans hφnorm
      have h1 := lintegral_dual_meas_of_simple ν hgM C hdual (E k) (hE_meas k) (hE_fin k) H
        (fun j => hφm.mul (hw_meas j))
        (fun j hj => by ext y; simp [H, hw_N j hj])
        (fun j y hy => by simp [H, hφE y hy])
        hH_top hH_norm
      calc ∫⁻ y, v y * φ y ∂ν
          = ∫⁻ y, (∑ j ∈ Finset.range N, u j y * (φ y * w j y)) ∂ν := by
            refine lintegral_congr fun y => ?_
            dsimp [v]
            rw [← hw_pair y, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∫⁻ y, (∑ j ∈ Finset.range N, ‖g j y‖ₑ * H j y) ∂ν :=
            lintegral_mono fun y => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (huk_le k j y) (by positivity)
        _ ≤ C := h1
    show OMA.S_mo_364687.mixedNorm ν q s (fun j y => ((u j y).toReal : ℂ)) ≤ C
    change (if q = ⊤ then essSup v ν else (∫⁻ y, (v y) ^ q.toReal ∂ν) ^ (1 / q.toReal)) ≤ C
    by_cases hq1 : q = 1
    · subst hq1
      simp only [ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one, ENNReal.rpow_one, div_one]
      let φ : Y → ℝ≥0∞ := (E k).indicator 1
      have hres := hphi_bound φ (measurable_const.indicator (hE_meas k))
        (fun y hy => Set.indicator_of_notMem hy _)
        (fun y => by by_cases hy : y ∈ E k <;> simp [φ, hy])
        (by
          simp only [conjExp_one, ↓reduceIte]
          exact essSup_le_of_ae_le 1 (Filter.Eventually.of_forall fun y => by
            by_cases hy : y ∈ E k <;> simp [φ, hy]))
      have heq : ∫⁻ y, v y ∂ν = ∫⁻ y, v y * φ y ∂ν := by
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ E k
        · simp [φ, hy]
        · simp [φ, hy, hv_zero_out y hy]
      rw [heq]; exact hres
    · by_cases hqtop : q = ⊤
      · subst hqtop
        simp only [↓reduceIte]
        refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
        let A : Set Y := {y | y ∈ E k ∧ c < v y}
        have hAm : MeasurableSet A :=
          (hE_meas k).inter (measurableSet_lt measurable_const hv_meas)
        have hAfin : ν A < ⊤ := lt_of_le_of_lt (measure_mono fun y hy => hy.1) (hE_fin k)
        have hApos : 0 < ν A := by
          by_contra h0
          rw [not_lt, nonpos_iff_eq_zero] at h0
          have hle : essSup v ν ≤ c := by
            refine essSup_le_of_ae_le c ?_
            have hae : ∀ᵐ y ∂ν, y ∉ A := by rw [ae_iff]; simpa using h0
            filter_upwards [hae] with y hy
            by_cases hyE : y ∈ E k
            · exact not_lt.mp fun hlt => hy ⟨hyE, hlt⟩
            · rw [hv_zero_out y hyE]; exact bot_le
          exact not_le_of_gt hc hle
        let φ : Y → ℝ≥0∞ := A.indicator (fun _ => (ν A)⁻¹)
        have hφ_int : ∫⁻ y, φ y ∂ν = 1 := by
          rw [lintegral_indicator hAm, setLIntegral_const,
            ENNReal.inv_mul_cancel (ne_of_gt hApos) hAfin.ne]
        have hres := hphi_bound φ (measurable_const.indicator hAm)
          (fun y hy => Set.indicator_of_notMem (fun hA => hy hA.1) _)
          (fun y => by
            by_cases hyA : y ∈ A
            · simp [φ, hyA, ENNReal.inv_ne_top.mpr (ne_of_gt hApos)]
            · simp [φ, hyA])
          (by
            simp only [conjExp_top, ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one,
              ENNReal.rpow_one, div_one, hφ_int, le_rfl])
        calc c = c * ∫⁻ y, φ y ∂ν := by rw [hφ_int, mul_one]
          _ = ∫⁻ y, c * φ y ∂ν := (lintegral_const_mul c (measurable_const.indicator hAm)).symm
          _ ≤ ∫⁻ y, v y * φ y ∂ν := by
            refine lintegral_mono fun y => ?_
            by_cases hyA : y ∈ A
            · exact mul_le_mul_of_nonneg_right (le_of_lt hyA.2) (by positivity)
            · simp [φ, hyA]
          _ ≤ C := hres
      · have hqgt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
        have hqpos : 0 < q.toReal := toReal_pos_of_one_le hq hqtop
        have hqgt1 : 1 < q.toReal := by
          have := ENNReal.toReal_strict_mono hqtop hqgt; simpa using this
        have hc : q.toReal.HolderConjugate (conjExp q).toReal := holderConjugate_conjExp hqgt hqtop
        have hctop : conjExp q ≠ ⊤ := mt (conjExp_eq_top_iff hq).mp hq1
        simp only [hqtop, ↓reduceIte]
        set L : ℝ≥0∞ := (∫⁻ y, (v y) ^ q.toReal ∂ν) ^ (1 / q.toReal)
        by_cases hL0 : L = 0
        · rw [hL0]; exact bot_le
        · have hLfin : L ≠ ⊤ := by
            refine ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr (le_of_lt hqpos)) ?_
            have hint : ∫⁻ y, (v y) ^ q.toReal ∂ν ≤
                ((N : ℝ≥0∞) * (k : ℝ≥0∞)) ^ q.toReal * ν (E k) := by
              calc ∫⁻ y, (v y) ^ q.toReal ∂ν
                  ≤ ∫⁻ y, (E k).indicator (fun _ => ((N : ℝ≥0∞) * (k : ℝ≥0∞)) ^ q.toReal) y ∂ν := by
                    refine lintegral_mono fun y => ?_
                    by_cases hy : y ∈ E k
                    · simp only [Set.indicator_of_mem hy]
                      exact ENNReal.rpow_le_rpow (hv_le_M y) (le_of_lt hqpos)
                    · simp [hy, hv_zero_out y hy, ENNReal.zero_rpow_of_pos hqpos]
                _ = ((N : ℝ≥0∞) * (k : ℝ≥0∞)) ^ q.toReal * ν (E k) := by
                    rw [lintegral_indicator (hE_meas k), setLIntegral_const]
            refine ne_top_of_le_ne_top ?_ hint
            exact ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hqpos)
                (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.natCast_ne_top k)))
              (hE_fin k).ne
          let β : ℝ := q.toReal - 1
          have hβpos : 0 < β := sub_pos.mpr hqgt1
          let φ : Y → ℝ≥0∞ := fun y => (v y / L) ^ β
          have hφ_int : (∫⁻ y, φ y ^ (conjExp q).toReal ∂ν) ^ (1 / (conjExp q).toReal) = 1 := by
            have hβc : β * (conjExp q).toReal = q.toReal := holder_sub_one_mul hc
            have h1 : ∀ y, φ y ^ (conjExp q).toReal = (v y) ^ q.toReal * (L ^ q.toReal)⁻¹ := fun y => by
              dsimp [φ]
              rw [← ENNReal.rpow_mul, hβc,
                ENNReal.div_rpow_of_nonneg _ _ (le_of_lt hqpos), div_eq_mul_inv]
            simp_rw [h1]
            rw [lintegral_mul_const _ (hv_meas.pow_const _)]
            have hLq : L ^ q.toReal = ∫⁻ y, (v y) ^ q.toReal ∂ν := by
              dsimp [L]
              rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hqpos), ENNReal.rpow_one]
            rw [← hLq, ENNReal.mul_inv_cancel
              (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hL0) hLfin).ne'
              (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hqpos) hLfin),
              ENNReal.one_rpow]
          have hres := hphi_bound φ ((hv_meas.div measurable_const).pow_const β)
            (fun y hy => by simp [φ, hv_zero_out y hy, ENNReal.zero_rpow_of_pos hβpos])
            (fun y => ENNReal.rpow_ne_top_of_nonneg (le_of_lt hβpos)
              (ENNReal.div_ne_top (hv_bdd y) hL0))
            (by simp only [hctop, ↓reduceIte, hφ_int, le_rfl])
          have hpair : ∫⁻ y, v y * φ y ∂ν = L := by
            have h1 : ∀ y, v y * φ y = (v y) ^ q.toReal * (L ^ β)⁻¹ := fun y => by
              dsimp [φ]
              rw [ENNReal.div_rpow_of_nonneg _ _ (le_of_lt hβpos), div_eq_mul_inv, ← mul_assoc]
              congr 1
              have hexp : q.toReal = 1 + β := by dsimp [β]; ring
              rw [hexp, ENNReal.rpow_add_of_nonneg 1 β zero_le_one (le_of_lt hβpos),
                ENNReal.rpow_one]
            simp_rw [h1]
            rw [lintegral_mul_const _ (hv_meas.pow_const _)]
            have hLq : ∫⁻ y, (v y) ^ q.toReal ∂ν = L ^ q.toReal := by
              dsimp [L]
              rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hqpos), ENNReal.rpow_one]
            rw [hLq]
            have hsplit : L ^ q.toReal = L * L ^ β := by
              have hexp : q.toReal = 1 + β := by dsimp [β]; ring
              rw [hexp, ENNReal.rpow_add_of_nonneg 1 β zero_le_one (le_of_lt hβpos),
                ENNReal.rpow_one]
            rw [hsplit, mul_assoc, ENNReal.mul_inv_cancel
              (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hL0) hLfin).ne'
              (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hβpos) hLfin), mul_one]
          rwa [hpair] at hres
  -- Step 4: pass from truncated uk k to g as k → ∞
  let vk : ℕ → Y → ℝ≥0∞ := fun k y =>
    OMA.S_mo_364687.ellNorm s (fun j => ((uk k j y).toReal : ℂ))
  let vfull : Y → ℝ≥0∞ := fun y => OMA.S_mo_364687.ellNorm s (fun j => g j y)
  have hvk_mono : ∀ y, Monotone (fun k => vk k y) := fun y k₁ k₂ hk => by
    refine ellNorm_mono hs fun j => ?_
    rw [enorm_ofReal_toReal (huk_top k₁ j y), enorm_ofReal_toReal (huk_top k₂ j y)]
    exact huk_mono j y hk
  have hvk_sup : ∀ y, (⨆ k, vk k y) = vfull y := by
    intro y
    have h1 : ∀ k, vk k y = if s = ⊤ then ⨆ j : ℕ, uk k j y
        else (∑' j : ℕ, (uk k j y) ^ s.toReal) ^ (1 / s.toReal) := fun k =>
      ellNorm_ofReal_eq (fun j => uk k j y) (fun j => huk_top k j y)
    simp_rw [h1]
    dsimp [vfull, OMA.S_mo_364687.ellNorm]
    split_ifs with hstop
    · rw [iSup_comm]
      congr 1; ext j; exact huk_sup j y
    · have hspos : 0 < s.toReal := toReal_pos_of_one_le hs hstop
      rw [← ennreal_iSup_rpow _ (one_div_pos.mpr hspos)]
      congr 1
      have htsum_eq : ∀ k, ∑' j : ℕ, (uk k j y) ^ s.toReal =
          ∫⁻ j, (uk k j y) ^ s.toReal ∂Measure.count := fun k => (lintegral_count _).symm
      simp_rw [htsum_eq]
      rw [← lintegral_iSup (fun k => measurable_of_countable _)
        (fun k₁ k₂ hk j => ENNReal.rpow_le_rpow (huk_mono j y hk) (le_of_lt hspos)),
        lintegral_count]
      congr 1; ext j
      rw [← ennreal_iSup_rpow _ hspos, huk_sup j y]
  unfold OMA.S_mo_364687.mixedNorm
  split_ifs with hqtop
  · refine essSup_le_of_ae_le C ?_
    have hae_k : ∀ k, ∀ᵐ y ∂ν, vk k y ≤ C := fun k => by
      have hk := htrunc k
      simp only [OMA.S_mo_364687.mixedNorm, hqtop, ↓reduceIte] at hk
      filter_upwards [ae_le_essSup (μ := ν) (f := vk k)] with y hy
      exact hy.trans hk
    filter_upwards [ae_all_iff.mpr hae_k] with y hy
    change vfull y ≤ C
    rw [← hvk_sup y]
    exact iSup_le hy
  · have hqpos : 0 < q.toReal := toReal_pos_of_one_le hq hqtop
    have hsup_q : (fun y => (vfull y) ^ q.toReal) = fun y => ⨆ k, (vk k y) ^ q.toReal := by
      ext y
      rw [← hvk_sup y, ennreal_iSup_rpow _ hqpos]
    have hvk_meas : ∀ k, Measurable (fun y => (vk k y) ^ q.toReal) := fun k =>
      (ellNorm_measurable fun j => Complex.continuous_ofReal.measurable.comp
        (ENNReal.measurable_toReal.comp (huk_meas k j))).pow_const _
    change (∫⁻ y, (vfull y) ^ q.toReal ∂ν) ^ (1 / q.toReal) ≤ C
    rw [hsup_q, lintegral_iSup hvk_meas
      (fun k₁ k₂ hk y => ENNReal.rpow_le_rpow (hvk_mono y hk) (le_of_lt hqpos)),
      ennreal_iSup_rpow _ (one_div_pos.mpr hqpos)]
    refine iSup_le fun k => ?_
    have hk := htrunc k
    simp only [OMA.S_mo_364687.mixedNorm, hqtop, ↓reduceIte] at hk
    exact hk

/-! ### Section 5: Disjoint positive-measure partition, analytic family, and Part 1 -/

private lemma mixedNorm_congr_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q s : ℝ≥0∞} {f g : ℕ → X → ℂ} (h : ∀ j, f j =ᵐ[μ] g j) :
    OMA.S_mo_364687.mixedNorm μ q s f = OMA.S_mo_364687.mixedNorm μ q s g := by
  have hae : ∀ᵐ x ∂μ, OMA.S_mo_364687.ellNorm s (fun j => f j x) =
      OMA.S_mo_364687.ellNorm s (fun j => g j x) := by
    filter_upwards [ae_all_iff.mpr h] with x hx
    congr 1; ext j; exact hx j
  unfold OMA.S_mo_364687.mixedNorm
  split_ifs with hqtop
  · exact essSup_congr_ae hae
  · congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]

private lemma finite_simple_seq_partition
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {N : ℕ} {f : ℕ → X → ℂ}
    (hfN : ∀ j, N ≤ j → f j = 0)
    (hfS : ∀ j, Measurable (f j) ∧ (Set.range (f j)).Finite ∧ μ (Function.support (f j)) < ⊤) :
    ∃ (m : ℕ) (E : Fin m → Set X) (c : ℕ → Fin m → ℂ),
      (∀ a, MeasurableSet (E a)) ∧
      (∀ a, 0 < μ (E a)) ∧
      (∀ a, μ (E a) < ⊤) ∧
      Pairwise (fun a b => Disjoint (E a) (E b)) ∧
      (∀ j, N ≤ j → ∀ a, c j a = 0) ∧
      (∀ j a, (∃ x ∈ E a, f j x = c j a)) ∧
      (∀ j, f j =ᵐ[μ] fun x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x) := by
  classical
  let ψ : X → (Fin N → ℂ) := fun x i => f i.1 x
  have hψ_fin : (Set.range ψ).Finite := by
    refine (Set.Finite.pi fun i : Fin N => (hfS i.1).2.1).subset ?_
    rintro _ ⟨x, rfl⟩ i _
    exact ⟨x, rfl⟩
  let R : Finset (Fin N → ℂ) := hψ_fin.toFinset
  let S : Finset (Fin N → ℂ) := R.filter fun v => v ≠ 0 ∧ 0 < μ (ψ ⁻¹' {v})
  let m : ℕ := S.card
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let E : Fin m → Set X := fun a => ψ ⁻¹' {(e a).1}
  let c : ℕ → Fin m → ℂ := fun j a => if h : j < N then (e a).1 ⟨j, h⟩ else 0
  have hEa_mem : ∀ a, (e a).1 ∈ R ∧ (e a).1 ≠ 0 ∧ 0 < μ (E a) := fun a => by
    have hmem := (e a).2
    simp only [S, Finset.mem_filter] at hmem
    exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
  have hfib_meas : ∀ v : Fin N → ℂ, MeasurableSet (ψ ⁻¹' {v}) := fun v => by
    have heq : ψ ⁻¹' {v} = ⋂ i : Fin N, (f i.1) ⁻¹' {v i} := by
      ext x; simp [ψ, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i => (hfS i.1).1 (measurableSet_singleton _)
  refine ⟨m, E, c, fun a => hfib_meas _, fun a => (hEa_mem a).2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have hne : (e a).1 ≠ 0 := (hEa_mem a).2.1
    have hex : ∃ i : Fin N, (e a).1 i ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    obtain ⟨i, hi⟩ := hex
    refine lt_of_le_of_lt (measure_mono ?_) (hfS i.1).2.2
    intro x hx
    simp only [E, Set.mem_preimage, Set.mem_singleton_iff] at hx
    have hxi : f i.1 x = (e a).1 i := congrFun hx i
    simp [Function.mem_support, hxi, hi]
  · intro a b hab
    refine Set.disjoint_left.mpr fun x hxa hxb => ?_
    simp only [E, Set.mem_preimage, Set.mem_singleton_iff] at hxa hxb
    have heq : (e a).1 = (e b).1 := hxa.symm.trans hxb
    exact hab (e.injective (Subtype.ext heq))
  · intro j hj a; simp [c, not_lt.mpr hj]
  · intro j a
    have hmem : (e a).1 ∈ Set.range ψ := hψ_fin.mem_toFinset.mp (hEa_mem a).1
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, hx, ?_⟩
    by_cases hj : j < N
    · simp only [c, hj, ↓reduceDIte]
      exact congrFun hx ⟨j, hj⟩
    · simp only [c, hj, ↓reduceDIte]
      rw [hfN j (not_lt.mp hj)]; rfl
  · -- Show f j =ᵐ[μ] ∑ a, c j a * (E a).indicator 1
    let bad : Set X := ⋃ v ∈ R.filter (fun v => v ≠ 0 ∧ μ (ψ ⁻¹' {v}) = 0), ψ ⁻¹' {v}
    have hbad_zero : μ bad = 0 := by
      refine le_antisymm ?_ bot_le
      calc μ bad ≤ ∑ v ∈ R.filter (fun v => v ≠ 0 ∧ μ (ψ ⁻¹' {v}) = 0), μ (ψ ⁻¹' {v}) :=
            measure_biUnion_finset_le _ _
        _ = 0 := Finset.sum_eq_zero fun v hv => (Finset.mem_filter.mp hv).2.2
    have hae_not_bad : ∀ᵐ x ∂μ, x ∉ bad := by
      rw [ae_iff]; simpa using hbad_zero
    intro j
    filter_upwards [hae_not_bad] with x hx
    by_cases hψ0 : ψ x = 0
    · have hfx0 : f j x = 0 := by
        by_cases hj : j < N
        · exact congrFun hψ0 ⟨j, hj⟩
        · rw [hfN j (not_lt.mp hj)]; rfl
      have hnotE : ∀ a : Fin m, x ∉ E a := fun a hxa => by
        simp only [E, Set.mem_preimage, Set.mem_singleton_iff] at hxa
        exact (hEa_mem a).2.1 (hxa.symm.trans hψ0)
      rw [hfx0]
      symm
      exact Finset.sum_eq_zero fun a _ => by simp [Set.indicator_of_notMem (hnotE a)]
    · have hψR : ψ x ∈ R := hψ_fin.mem_toFinset.mpr ⟨x, rfl⟩
      have hpos : 0 < μ (ψ ⁻¹' {ψ x}) := by
        by_contra h0
        rw [not_lt, nonpos_iff_eq_zero] at h0
        apply hx
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hψR, hψ0, h0⟩) rfl
      have hψS : ψ x ∈ S := Finset.mem_filter.mpr ⟨hψR, hψ0, hpos⟩
      let a₀ : Fin m := e.symm ⟨ψ x, hψS⟩
      have ha₀_eq : (e a₀).1 = ψ x := by simp [a₀]
      have hxEa₀ : x ∈ E a₀ := by simp [E, ha₀_eq]
      rw [Finset.sum_eq_single a₀]
      · simp only [Set.indicator_of_mem hxEa₀, Pi.one_apply, mul_one]
        by_cases hj : j < N
        · simp [c, hj, ha₀_eq, ψ]
        · simp [c, hj, hfN j (not_lt.mp hj)]
      · intro a _ hne
        have hxna : x ∉ E a := fun hxa => by
          simp only [E, Set.mem_preimage, Set.mem_singleton_iff] at hxa
          exact hne (e.injective (Subtype.ext (hxa.symm.trans ha₀_eq.symm)))
        simp [Set.indicator_of_notMem hxna]
      · intro hnot; exact absurd (Finset.mem_univ a₀) hnot

/-- The analytic Riesz–Thorin family on a finite disjoint positive-measure partition. -/
private lemma analytic_family_properties
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p₀ p₁ r₀ r₁ p r : ℝ≥0∞} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    (hp : OMA.S_mo_364687.IsInterpExp θ p₀ p₁ p)
    (hr : OMA.S_mo_364687.IsInterpExp θ r₀ r₁ r)
    {N m : ℕ} (E : Fin m → Set X) (c : ℕ → Fin m → ℂ)
    (hEm : ∀ a, MeasurableSet (E a))
    (hEpos : ∀ a, 0 < μ (E a))
    (_hEfin : ∀ a, μ (E a) < ⊤)
    (hEdisj : Pairwise (fun a b => Disjoint (E a) (E b)))
    (hcN : ∀ j, N ≤ j → ∀ a, c j a = 0)
    (hnorm : OMA.S_mo_364687.mixedNorm μ p r
      (fun j x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x) ≤ 1) :
    ∃ cz : ℂ → ℕ → Fin m → ℂ,
      (∀ z j, N ≤ j → ∀ a, cz z j a = 0) ∧
      (∀ j a, Differentiable ℂ (fun z => cz z j a)) ∧
      (∀ j a, ∃ B : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ‖cz z j a‖ ≤ B) ∧
      (∀ j a, cz (θ : ℂ) j a = c j a) ∧
      (∀ z : ℂ, z.re = 0 → OMA.S_mo_364687.mixedNorm μ p₀ r₀
        (fun j x => ∑ a : Fin m, cz z j a * (E a).indicator (1 : X → ℂ) x) ≤ 1) ∧
      (∀ z : ℂ, z.re = 1 → OMA.S_mo_364687.mixedNorm μ p₁ r₁
        (fun j x => ∑ a : Fin m, cz z j a * (E a).indicator (1 : X → ℂ) x) ≤ 1) := by
  have hp1 : 1 ≤ p := one_le_of_interp hθ0 hθ1 hp₀ hp₁ hp
  have hr1 : 1 ≤ r := one_le_of_interp hθ0 hθ1 hr₀ hr₁ hr
  -- R a := ellNorm r (c · a) (always finite since c j a = 0 for j ≥ N)
  let Re : Fin m → ℝ≥0∞ := fun a => OMA.S_mo_364687.ellNorm r (fun j => c j a)
  have hRe_ne_top : ∀ a, Re a ≠ ⊤ := fun a => by
    unfold Re OMA.S_mo_364687.ellNorm
    split_ifs with hrtop
    · by_cases hN0 : N = 0
      · have h0 : ∀ j, c j a = 0 := fun j => hcN j (by omega) a
        simp [h0]
      · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
          (fun i : Fin N => ‖c i.1 a‖ₑ) hne
        refine ne_top_of_le_ne_top (enorm_ne_top (x := c i₀.1 a)) (iSup_le fun j => ?_)
        by_cases hj : j < N
        · exact hi₀ ⟨j, hj⟩ (Finset.mem_univ _)
        · simp [hcN j (not_lt.mp hj) a]
    · have hrpos : 0 < r.toReal := toReal_pos_of_one_le hr1 hrtop
      refine ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr (le_of_lt hrpos)) ?_
      rw [tsum_eq_sum (s := Finset.range N)]
      · exact (ENNReal.sum_lt_top.mpr fun j _ =>
          lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hrpos) enorm_ne_top)).ne
      · intro j hj
        rw [Finset.mem_range, not_lt] at hj
        simp [hcN j hj a, ENNReal.zero_rpow_of_pos hrpos]
  let R : Fin m → ℝ := fun a => (Re a).toReal
  have hR_nonneg : ∀ a, 0 ≤ R a := fun a => ENNReal.toReal_nonneg
  have hR_ofReal : ∀ a, ENNReal.ofReal (R a) = Re a := fun a => ENNReal.ofReal_toReal (hRe_ne_top a)
  have hR_pos_of_ne : ∀ j a, c j a ≠ 0 → 0 < R a := fun j a hc => by
    have hle : ‖c j a‖ₑ ≤ Re a := enorm_le_ellNorm hr1 (fun i => c i a) j
    have hpos : 0 < ‖c j a‖ₑ := enorm_pos.mpr hc
    have hRpos : 0 < Re a := lt_of_lt_of_le hpos hle
    exact ENNReal.toReal_pos hRpos.ne' (hRe_ne_top a)
  have hnorm_le_R : ∀ j a, ‖c j a‖ ≤ R a := fun j a => by
    have hle : ‖c j a‖ₑ ≤ Re a := enorm_le_ellNorm hr1 (fun i => c i a) j
    rw [← ofReal_norm, ← hR_ofReal a] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (hR_nonneg a)).mp hle
  -- Value of f_c on E a is constant: ellNorm r (f_c · x) = Re a
  let fc : ℕ → X → ℂ := fun j x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x
  have hfc_on : ∀ a, ∀ x ∈ E a, ∀ j, fc j x = c j a := fun a x hx j => by
    dsimp [fc]
    rw [Finset.sum_eq_single a]
    · simp [Set.indicator_of_mem hx]
    · intro b _ hba
      have hxb : x ∉ E b := Set.disjoint_left.mp (hEdisj hba.symm) hx
      simp [Set.indicator_of_notMem hxb]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hfc_out : ∀ x, (∀ a, x ∉ E a) → ∀ j, fc j x = 0 := fun x hx j =>
    Finset.sum_eq_zero fun a _ => by simp [Set.indicator_of_notMem (hx a)]
  -- Extract the exact mixedNorm bound on Re a from hnorm
  have hR_sum_le : (p ≠ ⊤ → ∑ a : Fin m, μ (E a) * (Re a) ^ p.toReal ≤ 1) ∧
      (p = ⊤ → ∀ a : Fin m, Re a ≤ 1) := by
    constructor
    · intro hptop
      have hppos : 0 < p.toReal := toReal_pos_of_one_le hp1 hptop
      have hint : (∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => fc j x)) ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ 1 := by
        simpa [OMA.S_mo_364687.mixedNorm, hptop] using hnorm
      have hint1 : ∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => fc j x)) ^ p.toReal ∂μ ≤ 1 := by
        calc ∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => fc j x)) ^ p.toReal ∂μ
            = ((∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => fc j x)) ^ p.toReal ∂μ) ^ (1 / p.toReal)) ^ p.toReal := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hppos), ENNReal.rpow_one]
          _ ≤ 1 ^ p.toReal := ENNReal.rpow_le_rpow hint (le_of_lt hppos)
          _ = 1 := ENNReal.one_rpow _
      have heq_sum : ∑ a : Fin m, μ (E a) * (Re a) ^ p.toReal =
          ∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => fc j x)) ^ p.toReal ∂μ := by
        have hstep : ∀ x, (OMA.S_mo_364687.ellNorm r (fun j => fc j x)) ^ p.toReal =
            ∑ a : Fin m, (E a).indicator (fun _ => (Re a) ^ p.toReal) x := by
          intro x
          by_cases hex : ∃ a : Fin m, x ∈ E a
          · obtain ⟨a₀, ha₀⟩ := hex
            rw [Finset.sum_eq_single a₀]
            · simp only [Set.indicator_of_mem ha₀]
              congr 1; exact congrArg (OMA.S_mo_364687.ellNorm r) (funext (hfc_on a₀ x ha₀))
            · intro b _ hba
              exact Set.indicator_of_notMem (Set.disjoint_left.mp (hEdisj hba.symm) ha₀) _
            · intro h; exact absurd (Finset.mem_univ a₀) h
          · push Not at hex
            have h0 : (fun j => fc j x) = 0 := funext (hfc_out x hex)
            rw [h0, ellNorm_zero hr1, ENNReal.zero_rpow_of_pos hppos]
            symm
            exact Finset.sum_eq_zero fun a _ => Set.indicator_of_notMem (hex a) _
        simp_rw [hstep]
        rw [lintegral_finsetSum _ fun a _ => measurable_const.indicator (hEm a)]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [lintegral_indicator (hEm a), setLIntegral_const, mul_comm]
      rw [heq_sum]; exact hint1
    · intro hptop a
      have hess : essSup (fun x => OMA.S_mo_364687.ellNorm r (fun j => fc j x)) μ ≤ 1 := by
        simpa [OMA.S_mo_364687.mixedNorm, hptop] using hnorm
      have hae : ∀ᵐ x ∂μ, OMA.S_mo_364687.ellNorm r (fun j => fc j x) ≤ 1 := by
        filter_upwards [ae_le_essSup (μ := μ)
          (f := fun x => OMA.S_mo_364687.ellNorm r (fun j => fc j x))] with x hx
        exact hx.trans hess
      -- Since μ (E a) > 0, there exists x ∈ E a where the a.e. inequality holds!
      have hne : (E a ∩ {x | OMA.S_mo_364687.ellNorm r (fun j => fc j x) ≤ 1}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : E a ⊆ {x | ¬ OMA.S_mo_364687.ellNorm r (fun j => fc j x) ≤ 1} := fun x hx hle =>
          Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hle⟩
        have h0 : μ (E a) = 0 :=
          measure_mono_null hsub (ae_iff.mp hae)
        exact (ne_of_gt (hEpos a)) h0
      obtain ⟨x, hxE, hxle⟩ := hne
      have heq : OMA.S_mo_364687.ellNorm r (fun j => fc j x) = Re a :=
        congrArg (OMA.S_mo_364687.ellNorm r) (funext (hfc_on a x hxE))
      change OMA.S_mo_364687.ellNorm r (fun j => fc j x) ≤ 1 at hxle
      rwa [heq] at hxle
  -- Define affine complex exponents pExp z and rExp z
  let pExp : ℂ → ℂ := fun z =>
    if p = ⊤ then 1
    else (p.toReal : ℂ) * ((1 - z) * (invR p₀ : ℂ) + z * (invR p₁ : ℂ))
  let rExp : ℂ → ℂ := fun z =>
    if r = ⊤ then 1
    else (r.toReal : ℂ) * ((1 - z) * (invR r₀ : ℂ) + z * (invR r₁ : ℂ))
  let cz : ℂ → ℕ → Fin m → ℂ := fun z j a =>
    if c j a = 0 then 0
    else (c j a / (‖c j a‖ : ℂ)) * ((R a : ℂ) ^ pExp z) * (((‖c j a‖ / R a : ℝ) : ℂ) ^ rExp z)
  have hpExp_diff : Differentiable ℂ pExp := by
    dsimp [pExp]; split_ifs
    · exact differentiable_const _
    · exact differentiable_const _ |>.mul
        (((differentiable_const 1).sub differentiable_id).mul (differentiable_const _) |>.add
          (differentiable_id.mul (differentiable_const _)))
  have hrExp_diff : Differentiable ℂ rExp := by
    dsimp [rExp]; split_ifs
    · exact differentiable_const _
    · exact differentiable_const _ |>.mul
        (((differentiable_const 1).sub differentiable_id).mul (differentiable_const _) |>.add
          (differentiable_id.mul (differentiable_const _)))
  have hpExp_re : ∀ z : ℂ, (pExp z).re =
      if p = ⊤ then 1 else p.toReal * ((1 - z.re) * invR p₀ + z.re * invR p₁) := fun z => by
    dsimp [pExp]; split_ifs <;> simp
  have hrExp_re : ∀ z : ℂ, (rExp z).re =
      if r = ⊤ then 1 else r.toReal * ((1 - z.re) * invR r₀ + z.re * invR r₁) := fun z => by
    dsimp [rExp]; split_ifs <;> simp
  -- Core norm computation at Re z = 0 or Re z = 1
  have hbound_side : ∀ (p' r' : ℝ≥0∞) (hp' : 1 ≤ p') (hr' : 1 ≤ r') (z : ℂ),
      (p = ⊤ → p' = ⊤) → (r = ⊤ → r' = ⊤) →
      (p ≠ ⊤ → (pExp z).re = p.toReal * invR p') →
      (r ≠ ⊤ → (rExp z).re = r.toReal * invR r') →
      OMA.S_mo_364687.mixedNorm μ p' r'
        (fun j x => ∑ a : Fin m, cz z j a * (E a).indicator (1 : X → ℂ) x) ≤ 1 := by
    intro p' r' hp' hr' z hp_imp hr_imp hp_re hr_re
    -- First compute norm of cz z j a
    have hcz_norm : ∀ j a, ‖cz z j a‖ =
        if c j a = 0 then 0 else (R a) ^ (pExp z).re * (‖c j a‖ / R a) ^ (rExp z).re := by
      intro j a
      dsimp [cz]; split_ifs with hc0
      · simp
      · have hRpos : 0 < R a := hR_pos_of_ne j a hc0
        have hupos : 0 < ‖c j a‖ / R a := div_pos (norm_pos_iff.mpr hc0) hRpos
        have hunit : ‖c j a / (‖c j a‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hc0),
            div_self (ne_of_gt (norm_pos_iff.mpr hc0))]
        rw [norm_mul, norm_mul, hunit, one_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hRpos,
          Complex.norm_cpow_eq_rpow_re_of_pos hupos]
    -- Compute ellNorm r' (cz z · a) ≤ (Re a) ^ (pExp z).re
    have hell_le : ∀ a : Fin m,
        OMA.S_mo_364687.ellNorm r' (fun j => cz z j a) ≤
          if Re a = 0 then 0 else (Re a) ^ (pExp z).re := by
      intro a
      by_cases hRa0 : Re a = 0
      · have hc0 : ∀ j, c j a = 0 := (ellNorm_eq_zero_iff hr1 _).mp hRa0
        have hcz0 : (fun j => cz z j a) = 0 := by ext j; simp [cz, hc0 j]
        rw [hcz0, ellNorm_zero hr', if_pos hRa0]
      · rw [if_neg hRa0]
        have hRpos : 0 < R a := ENNReal.toReal_pos hRa0 (hRe_ne_top a)
        have hpExp_nn : 0 ≤ (pExp z).re := by
          by_cases hptop : p = ⊤
          · rw [hpExp_re, if_pos hptop]; positivity
          · rw [hp_re hptop]; exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
        have hRp_eq : ENNReal.ofReal ((R a) ^ (pExp z).re) = (Re a) ^ (pExp z).re := by
          rw [← hR_ofReal a, ENNReal.ofReal_rpow_of_pos hRpos]
        unfold OMA.S_mo_364687.ellNorm
        split_ifs with hr'top
        · refine iSup_le fun j => ?_
          rw [← ofReal_norm, hcz_norm j a]
          split_ifs with hc0
          · simp
          · have hule1 : ‖c j a‖ / R a ≤ 1 := (div_le_one hRpos).mpr (hnorm_le_R j a)
            have hrExp_nn : 0 ≤ (rExp z).re := by
              by_cases hrtop : r = ⊤
              · rw [hrExp_re, if_pos hrtop]; positivity
              · rw [hr_re hrtop]; exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
            have hupow : (‖c j a‖ / R a) ^ (rExp z).re ≤ 1 :=
              Real.rpow_le_one (div_nonneg (norm_nonneg _) (le_of_lt hRpos)) hule1 hrExp_nn
            calc ENNReal.ofReal (R a ^ (pExp z).re * (‖c j a‖ / R a) ^ (rExp z).re)
                ≤ ENNReal.ofReal (R a ^ (pExp z).re * 1) :=
                  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hupow (Real.rpow_nonneg (le_of_lt hRpos) _))
              _ = (Re a) ^ (pExp z).re := by rw [mul_one, hRp_eq]
        · -- r' ≠ ⊤ implies r ≠ ⊤
          have hrtop : r ≠ ⊤ := fun ht => hr'top (hr_imp ht)
          have hr'pos : 0 < r'.toReal := toReal_pos_of_one_le hr' hr'top
          have hrpos : 0 < r.toReal := toReal_pos_of_one_le hr1 hrtop
          have hrexp_eq : (rExp z).re * r'.toReal = r.toReal := by
            rw [hr_re hrtop, invR_eq_inv_toReal]
            field_simp [ne_of_gt hr'pos]
          -- Compute ∑' j, ‖cz z j a‖ₑ ^ r'.toReal = (Re a) ^ ((pExp z).re * r'.toReal)
          have hterm : ∀ j, ‖cz z j a‖ₑ ^ r'.toReal =
              ((Re a) ^ (pExp z).re) ^ r'.toReal * ((‖c j a‖ₑ ^ r.toReal) * ((Re a) ^ r.toReal)⁻¹) := by
            intro j
            rw [← ofReal_norm, hcz_norm j a]
            split_ifs with hc0
            · simp [hc0, ENNReal.zero_rpow_of_pos hr'pos, ENNReal.zero_rpow_of_pos hrpos]
            · have hupos : 0 < ‖c j a‖ / R a := div_pos (norm_pos_iff.mpr hc0) hRpos
              rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hRpos) _), hRp_eq,
                ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hr'pos)]
              congr 1
              rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hupos _),
                ← Real.rpow_mul (le_of_lt hupos), hrexp_eq,
                Real.div_rpow (norm_nonneg _) (le_of_lt hRpos),
                ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hRpos _),
                ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (le_of_lt hrpos),
                ← ENNReal.ofReal_rpow_of_pos hRpos, ofReal_norm, hR_ofReal a, div_eq_mul_inv]
          simp_rw [hterm]
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
          have hsum_r : ∑' j, ‖c j a‖ₑ ^ r.toReal = (Re a) ^ r.toReal := by
            dsimp [Re, OMA.S_mo_364687.ellNorm]
            rw [if_neg hrtop, ← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hrpos), ENNReal.rpow_one]
          rw [hsum_r, ENNReal.mul_inv_cancel
            (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hRa0) (hRe_ne_top a)).ne'
            (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hrpos) (hRe_ne_top a)),
            mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hr'pos), ENNReal.rpow_one]
    -- Now compute mixedNorm μ p' r' fz ≤ 1
    let fz : ℕ → X → ℂ := fun j x => ∑ a : Fin m, cz z j a * (E a).indicator (1 : X → ℂ) x
    have hfz_on : ∀ a, ∀ x ∈ E a, ∀ j, fz j x = cz z j a := fun a x hx j => by
      dsimp [fz]
      rw [Finset.sum_eq_single a]
      · simp [Set.indicator_of_mem hx]
      · intro b _ hba
        simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hEdisj hba.symm) hx)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hfz_out : ∀ x, (∀ a, x ∉ E a) → ∀ j, fz j x = 0 := fun x hx j =>
      Finset.sum_eq_zero fun a _ => by simp [Set.indicator_of_notMem (hx a)]
    show OMA.S_mo_364687.mixedNorm μ p' r' fz ≤ 1
    unfold OMA.S_mo_364687.mixedNorm
    split_ifs with hp'top
    · refine essSup_le_of_ae_le 1 (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hex : ∃ a : Fin m, x ∈ E a
      · obtain ⟨a₀, ha₀⟩ := hex
        have heq : OMA.S_mo_364687.ellNorm r' (fun j => fz j x) =
            OMA.S_mo_364687.ellNorm r' (fun j => cz z j a₀) :=
          congrArg (OMA.S_mo_364687.ellNorm r') (funext (hfz_on a₀ x ha₀))
        rw [heq]
        refine (hell_le a₀).trans ?_
        split_ifs with hRa0
        · exact bot_le
        · by_cases hptop : p = ⊤
          · rw [hpExp_re, if_pos hptop, ENNReal.rpow_one]
            exact hR_sum_le.2 hptop a₀
          · rw [hp_re hptop, hp'top, invR_top, mul_zero, ENNReal.rpow_zero]
      · push Not at hex
        have h0 : (fun j => fz j x) = 0 := funext (hfz_out x hex)
        rw [h0, ellNorm_zero hr']; exact bot_le
    · -- p' ≠ ⊤ implies p ≠ ⊤
      have hptop : p ≠ ⊤ := fun ht => hp'top (hp_imp ht)
      have hp'pos : 0 < p'.toReal := toReal_pos_of_one_le hp' hp'top
      have hppos : 0 < p.toReal := toReal_pos_of_one_le hp1 hptop
      have hpexp_eq : (pExp z).re * p'.toReal = p.toReal := by
        rw [hp_re hptop, invR_eq_inv_toReal]
        field_simp [ne_of_gt hp'pos]
      have hpt_le : ∀ x, (OMA.S_mo_364687.ellNorm r' (fun j => fz j x)) ^ p'.toReal ≤
          ∑ a : Fin m, (E a).indicator (fun _ => (Re a) ^ p.toReal) x := by
        intro x
        by_cases hex : ∃ a : Fin m, x ∈ E a
        · obtain ⟨a₀, ha₀⟩ := hex
          rw [Finset.sum_eq_single a₀]
          · simp only [Set.indicator_of_mem ha₀]
            have heq : OMA.S_mo_364687.ellNorm r' (fun j => fz j x) =
                OMA.S_mo_364687.ellNorm r' (fun j => cz z j a₀) :=
              congrArg (OMA.S_mo_364687.ellNorm r') (funext (hfz_on a₀ x ha₀))
            rw [heq]
            calc (OMA.S_mo_364687.ellNorm r' (fun j => cz z j a₀)) ^ p'.toReal
                ≤ (if Re a₀ = 0 then 0 else (Re a₀) ^ (pExp z).re) ^ p'.toReal :=
                  ENNReal.rpow_le_rpow (hell_le a₀) (le_of_lt hp'pos)
              _ = (Re a₀) ^ p.toReal := by
                  split_ifs with hRa0
                  · rw [hRa0, ENNReal.zero_rpow_of_pos hp'pos, ENNReal.zero_rpow_of_pos hppos]
                  · rw [← ENNReal.rpow_mul, hpexp_eq]
          · intro b _ hba
            exact Set.indicator_of_notMem (Set.disjoint_left.mp (hEdisj hba.symm) ha₀) _
          · intro h; exact absurd (Finset.mem_univ a₀) h
        · push Not at hex
          have h0 : (fun j => fz j x) = 0 := funext (hfz_out x hex)
          rw [h0, ellNorm_zero hr', ENNReal.zero_rpow_of_pos hp'pos]; exact bot_le
      have hint_le : ∫⁻ x, (OMA.S_mo_364687.ellNorm r' (fun j => fz j x)) ^ p'.toReal ∂μ ≤ 1 := by
        calc ∫⁻ x, (OMA.S_mo_364687.ellNorm r' (fun j => fz j x)) ^ p'.toReal ∂μ
            ≤ ∫⁻ x, (∑ a : Fin m, (E a).indicator (fun _ => (Re a) ^ p.toReal) x) ∂μ :=
              lintegral_mono hpt_le
          _ = ∑ a : Fin m, μ (E a) * (Re a) ^ p.toReal := by
              rw [lintegral_finsetSum _ fun a _ => measurable_const.indicator (hEm a)]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [lintegral_indicator (hEm a), setLIntegral_const, mul_comm]
          _ ≤ 1 := hR_sum_le.1 hptop
      calc (∫⁻ x, (OMA.S_mo_364687.ellNorm r' (fun j => fz j x)) ^ p'.toReal ∂μ) ^ (1 / p'.toReal)
          ≤ 1 ^ (1 / p'.toReal) := ENNReal.rpow_le_rpow hint_le (one_div_nonneg.mpr (le_of_lt hp'pos))
        _ = 1 := ENNReal.one_rpow _
  refine ⟨cz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z j hj a; simp [cz, hcN j hj a]
  · intro j a
    dsimp [cz]
    by_cases hc0 : c j a = 0
    · simp [hc0]
    · simp only [hc0, ↓reduceIte]
      have hRpos : 0 < R a := hR_pos_of_ne j a hc0
      have hupos : 0 < ‖c j a‖ / R a := div_pos (norm_pos_iff.mpr hc0) hRpos
      have h1 : Differentiable ℂ (fun z => ((R a : ℂ) ^ pExp z)) :=
        hpExp_diff.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hRpos)))
      have h2 : Differentiable ℂ (fun z => (((‖c j a‖ / R a : ℝ) : ℂ) ^ rExp z)) :=
        hrExp_diff.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hupos)))
      exact ((differentiable_const _).mul h1).mul h2
  · intro j a
    by_cases hc0 : c j a = 0
    · refine ⟨0, fun z _ => by simp [cz, hc0]⟩
    · have hRpos : 0 < R a := hR_pos_of_ne j a hc0
      have hupos : 0 < ‖c j a‖ / R a := div_pos (norm_pos_iff.mpr hc0) hRpos
      -- On 0 ≤ z.re ≤ 1, (pExp z).re and (rExp z).re lie in [0, M]
      let Mp : ℝ := max 1 (p.toReal * max (invR p₀) (invR p₁))
      let Mr : ℝ := max 1 (r.toReal * max (invR r₀) (invR r₁))
      let B : ℝ := max 1 (R a ^ Mp) * max 1 ((‖c j a‖ / R a) ^ Mr)
      refine ⟨B, fun z hz => ?_⟩
      have hz0 : 0 ≤ z.re := hz.1
      have hz1 : z.re ≤ 1 := hz.2
      have hunit : ‖c j a / (‖c j a‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hc0),
          div_self (ne_of_gt (norm_pos_iff.mpr hc0))]
      have hnorm_eq : ‖cz z j a‖ = (R a) ^ (pExp z).re * (‖c j a‖ / R a) ^ (rExp z).re := by
        dsimp [cz]; rw [if_neg hc0, norm_mul, norm_mul, hunit, one_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hRpos,
          Complex.norm_cpow_eq_rpow_re_of_pos hupos]
      have hp_range : 0 ≤ (pExp z).re ∧ (pExp z).re ≤ Mp := by
        rw [hpExp_re]; split_ifs
        · exact ⟨zero_le_one, le_max_left _ _⟩
        · constructor
          · exact mul_nonneg ENNReal.toReal_nonneg
              (add_nonneg (mul_nonneg (by linarith) (invR_nonneg _))
                (mul_nonneg hz0 (invR_nonneg _)))
          · refine le_trans ?_ (le_max_right _ _)
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have h1 : (1 - z.re) * invR p₀ ≤ (1 - z.re) * max (invR p₀) (invR p₁) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
            have h2 : z.re * invR p₁ ≤ z.re * max (invR p₀) (invR p₁) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hz0
            linarith
      have hr_range : 0 ≤ (rExp z).re ∧ (rExp z).re ≤ Mr := by
        rw [hrExp_re]; split_ifs
        · exact ⟨zero_le_one, le_max_left _ _⟩
        · constructor
          · exact mul_nonneg ENNReal.toReal_nonneg
              (add_nonneg (mul_nonneg (by linarith) (invR_nonneg _))
                (mul_nonneg hz0 (invR_nonneg _)))
          · refine le_trans ?_ (le_max_right _ _)
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have h1 : (1 - z.re) * invR r₀ ≤ (1 - z.re) * max (invR r₀) (invR r₁) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
            have h2 : z.re * invR r₁ ≤ z.re * max (invR r₀) (invR r₁) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hz0
            linarith
      have hrpow_le : ∀ (t x M : ℝ), 0 < t → 0 ≤ x → x ≤ M → t ^ x ≤ max 1 (t ^ M) := by
        intro t x M ht hx hle
        by_cases ht1 : 1 ≤ t
        · exact (Real.rpow_le_rpow_of_exponent_le ht1 hle).trans (le_max_right _ _)
        · push Not at ht1
          exact (Real.rpow_le_one (le_of_lt ht) (le_of_lt ht1) hx).trans (le_max_left _ _)
      rw [hnorm_eq]
      exact mul_le_mul (hrpow_le _ _ _ hRpos hp_range.1 hp_range.2)
        (hrpow_le _ _ _ hupos hr_range.1 hr_range.2)
        (Real.rpow_nonneg (le_of_lt hupos) _) (le_trans zero_le_one (le_max_left _ _))
  · intro j a
    dsimp [cz]; split_ifs with hc0
    · exact hc0.symm
    · have hp_th : pExp (θ : ℂ) = 1 := by
        dsimp [pExp]; split_ifs with hptop
        · rfl
        · have h1 : ((1 - (θ : ℂ)) * (invR p₀ : ℂ) + (θ : ℂ) * (invR p₁ : ℂ)) = (invR p : ℂ) := by
            rw [interp_invR hθ0 hθ1 hp₀ hp₁ hp]; push_cast; ring
          rw [h1, invR_eq_inv_toReal]
          have hpos : p.toReal ≠ 0 := ne_of_gt (toReal_pos_of_one_le hp1 hptop)
          push_cast; field_simp [hpos]
      have hr_th : rExp (θ : ℂ) = 1 := by
        dsimp [rExp]; split_ifs with hrtop
        · rfl
        · have h1 : ((1 - (θ : ℂ)) * (invR r₀ : ℂ) + (θ : ℂ) * (invR r₁ : ℂ)) = (invR r : ℂ) := by
            rw [interp_invR hθ0 hθ1 hr₀ hr₁ hr]; push_cast; ring
          rw [h1, invR_eq_inv_toReal]
          have hpos : r.toReal ≠ 0 := ne_of_gt (toReal_pos_of_one_le hr1 hrtop)
          push_cast; field_simp [hpos]
      rw [hp_th, hr_th, Complex.cpow_one, Complex.cpow_one]
      have hRne : (R a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hR_pos_of_ne j a hc0))
      have hnne : (‖c j a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hc0))
      push_cast; field_simp [hRne, hnne]
  · intro z hz0
    exact hbound_side p₀ r₀ hp₀ hr₀ z
      (fun ht => ((interp_eq_top_iff hθ0 hθ1 hp).mp ht).1)
      (fun ht => ((interp_eq_top_iff hθ0 hθ1 hr).mp ht).1)
      (fun hptop => by rw [hpExp_re, if_neg hptop, hz0]; ring)
      (fun hrtop => by rw [hrExp_re, if_neg hrtop, hz0]; ring)
  · intro z hz1
    exact hbound_side p₁ r₁ hp₁ hr₁ z
      (fun ht => ((interp_eq_top_iff hθ0 hθ1 hp).mp ht).2)
      (fun ht => ((interp_eq_top_iff hθ0 hθ1 hr).mp ht).2)
      (fun hptop => by rw [hpExp_re, if_neg hptop, hz1]; ring)
      (fun hrtop => by rw [hrExp_re, if_neg hrtop, hz1]; ring)

/-! ### Section 6: Part 1 — sublinear vector-valued Riesz–Thorin on finite simple sequences -/

private lemma mixedNorm_mono_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s) {f g : ℕ → X → ℂ}
    (h : ∀ᵐ x ∂μ, ∀ j, ‖f j x‖ₑ ≤ ‖g j x‖ₑ) :
    OMA.S_mo_364687.mixedNorm μ q s f ≤ OMA.S_mo_364687.mixedNorm μ q s g := by
  unfold OMA.S_mo_364687.mixedNorm
  split_ifs with htop
  · exact essSup_mono_ae (h.mono fun x hx => ellNorm_mono hs hx)
  · have hpos : 0 ≤ q.toReal := le_of_lt (toReal_pos_of_one_le hq htop)
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (one_div_nonneg.mpr hpos)
    exact h.mono fun x hx => ENNReal.rpow_le_rpow (ellNorm_mono hs hx) hpos

private lemma isFiniteSimpleSeq_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : ℕ → X → ℂ} (hf : OMA.S_mo_364687.IsFiniteSimpleSeq μ f)
    (hg : OMA.S_mo_364687.IsFiniteSimpleSeq μ g) :
    OMA.S_mo_364687.IsFiniteSimpleSeq μ (fun j x => f j x - g j x) := by
  obtain ⟨Nf, hNf⟩ := hf.1
  obtain ⟨Ng, hNg⟩ := hg.1
  refine ⟨⟨max Nf Ng, fun j hj => ?_⟩, fun j => ?_⟩
  · ext x
    have h1 : f j = 0 := hNf j (le_trans (le_max_left _ _) hj)
    have h2 : g j = 0 := hNg j (le_trans (le_max_right _ _) hj)
    simp [h1, h2]
  · obtain ⟨hmf, hrf, hsf⟩ := hf.2 j
    obtain ⟨hmg, hrg, hsg⟩ := hg.2 j
    refine ⟨hmf.sub hmg, ?_, ?_⟩
    · refine ((hrf.prod hrg).image (fun p : ℂ × ℂ => p.1 - p.2)).subset ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨(f j x, g j x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
    · refine lt_of_le_of_lt (measure_mono ?_)
        (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨hsf, hsg⟩))
      intro x hx
      simp only [Function.mem_support] at hx ⊢
      by_contra h
      simp only [Set.mem_union, not_or, Function.mem_support, not_not] at h
      exact hx (by rw [h.1, h.2, sub_self])

private lemma mixedNorm_eq_zero_of_ae_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s) {g : ℕ → X → ℂ}
    (hg : ∀ j, Measurable (g j)) (hae : ∀ᵐ x ∂μ, ∀ j, g j x = 0) :
    OMA.S_mo_364687.mixedNorm μ q s g = 0 :=
  (mixedNorm_eq_zero_iff hq hs hg).mpr hae

private lemma sublinear_map_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {M : (X → ℂ) → (Y → ℂ)} (hM : OMA.S_mo_364687.IsSublinear M) : M 0 = 0 := by
  funext y
  have h := hM.2.1 (0 : ℂ) (0 : X → ℂ) y
  have h' : ‖M (fun x => (0 : ℂ) * (0 : X → ℂ) x) y‖ = 0 := by simpa using h
  have hfun : (fun x => (0 : ℂ) * (0 : X → ℂ) x) = (0 : X → ℂ) := by funext x; simp
  rw [hfun] at h'
  exact norm_eq_zero.mp h'

/-- `M` respects `μ`-a.e. equality on finite simple sequences, in the pointwise norm sense. -/
private lemma ae_map_le_of_ae_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {p₀ q₀ r₀ s₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀) (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀)
    {A₀ : ℝ} {M : (X → ℂ) → (Y → ℂ)} (hM : OMA.S_mo_364687.IsSublinear M)
    (hM₀ : ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤
        ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ f)
    {f g : ℕ → X → ℂ} (hf : OMA.S_mo_364687.IsFiniteSimpleSeq μ f)
    (hg : OMA.S_mo_364687.IsFiniteSimpleSeq μ g) (hae : ∀ j, f j =ᵐ[μ] g j) :
    ∀ᵐ y ∂ν, ∀ j, ‖M (fun x => f j x) y‖ₑ ≤ ‖M (fun x => g j x) y‖ₑ := by
  have hu : OMA.S_mo_364687.IsFiniteSimpleSeq μ (fun j x => f j x - g j x) := isFiniteSimpleSeq_sub hf hg
  have huae : ∀ᵐ x ∂μ, ∀ j, f j x - g j x = 0 := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [hae j] with x hx
    simp [hx]
  have hnormu : OMA.S_mo_364687.mixedNorm μ p₀ r₀ (fun j x => f j x - g j x) = 0 :=
    (mixedNorm_eq_zero_iff hp₀ hr₀ (fun j => (hu.2 j).1)).mpr huae
  have hMu : OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (fun x => f j x - g j x)) = 0 := by
    refine le_antisymm ?_ (by positivity)
    calc OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (fun x => f j x - g j x))
        ≤ ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ (fun j x => f j x - g j x) :=
          hM₀ _ hu
      _ = 0 := by rw [hnormu, mul_zero]
  have hMuae : ∀ᵐ y ∂ν, ∀ j, M (fun x => f j x - g j x) y = 0 :=
    (mixedNorm_eq_zero_iff hq₀ hs₀ (fun j => hM.2.2 _ (hu.2 j).1)).mp hMu
  filter_upwards [hMuae] with y hy j
  have hpt : ‖M (fun x => (f j x - g j x) + g j x) y‖ ≤
      ‖M (fun x => f j x - g j x) y‖ + ‖M (fun x => g j x) y‖ := hM.1 _ _ y
  have h0 : ‖M (fun x => f j x - g j x) y‖ = 0 := by simpa using hy j
  have hfin : ‖M (fun x => (f j x - g j x) + g j x) y‖ ≤ ‖M (fun x => g j x) y‖ := by
    simpa [h0] using hpt
  have heq : (fun x => (f j x - g j x) + g j x) = (fun x => f j x) := by
    funext x; ring
  rw [heq] at hfin
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hfin

private lemma mixedNorm_map_congr_ae
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {p₀ q₀ r₀ s₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀) (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀)
    {A₀ : ℝ} {M : (X → ℂ) → (Y → ℂ)} (hM : OMA.S_mo_364687.IsSublinear M)
    (hM₀ : ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤
        ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ f)
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s)
    {f g : ℕ → X → ℂ} (hf : OMA.S_mo_364687.IsFiniteSimpleSeq μ f)
    (hg : OMA.S_mo_364687.IsFiniteSimpleSeq μ g) (hae : ∀ j, f j =ᵐ[μ] g j) :
    OMA.S_mo_364687.mixedNorm ν q s (fun j => M (f j)) =
      OMA.S_mo_364687.mixedNorm ν q s (fun j => M (g j)) := by
  refine le_antisymm ?_ ?_
  · exact mixedNorm_mono_ae hq hs (ae_map_le_of_ae_eq hp₀ hq₀ hr₀ hs₀ hM hM₀ hf hg hae)
  · exact mixedNorm_mono_ae hq hs
      (ae_map_le_of_ae_eq hp₀ hq₀ hr₀ hs₀ hM hM₀ hg hf fun j => (hae j).symm)

/-- A single structured block in slot `j₀` is a finite simple sequence. -/
private lemma isFiniteSimpleSeq_block {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : ℕ} {E : Fin m → Set X} (hEm : ∀ a, MeasurableSet (E a))
    (hEfin : ∀ a, μ (E a) < ⊤) (j₀ : ℕ) (u : Fin m → ℂ) :
    OMA.S_mo_364687.IsFiniteSimpleSeq μ
      (fun i x => if i = j₀ then ∑ a : Fin m, u a * (E a).indicator (1 : X → ℂ) x else 0) := by
  classical
  refine ⟨⟨j₀ + 1, fun i hi => ?_⟩, fun i => ?_⟩
  · ext x
    simp [show i ≠ j₀ by omega]
  · by_cases hi : i = j₀
    · subst hi
      dsimp only
      have hEq : (fun x => if i = i then ∑ a : Fin m, u a * (E a).indicator (1 : X → ℂ) x else 0)
          = (fun x => ∑ a : Fin m, u a * (E a).indicator (1 : X → ℂ) x) := by
        funext x; simp
      rw [hEq]
      refine ⟨?_, ?_, ?_⟩
      · exact Finset.measurable_sum _ fun a _ =>
          measurable_const.mul (measurable_const.indicator (hEm a))
      · refine (Set.Finite.image (fun S : Finset (Fin m) => ∑ a ∈ S, u a) Set.finite_univ).subset ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨Finset.univ.filter (fun a => x ∈ E a), Set.mem_univ _, by
          change ∑ a ∈ Finset.univ.filter (fun a => x ∈ E a), u a
            = ∑ a : Fin m, u a * (E a).indicator (1 : X → ℂ) x
          rw [Finset.sum_filter]
          exact (Finset.sum_congr rfl fun a _ => by
            by_cases ha : x ∈ E a <;>
              simp [Set.indicator_of_mem, Set.indicator_of_notMem, ha])⟩
      · refine lt_of_le_of_lt (measure_mono ?_)
          (lt_of_le_of_lt (measure_biUnion_finset_le (Finset.univ : Finset (Fin m)) E)
            (ENNReal.sum_lt_top.mpr fun a _ => hEfin a))
        intro x hx
        simp only [Function.mem_support] at hx
        by_contra h
        simp only [Set.mem_iUnion, not_exists] at h
        refine hx (Finset.sum_eq_zero fun a _ => ?_)
        rw [Set.indicator_of_notMem (h a (Finset.mem_univ a))]
        simp
    · dsimp only
      have hEq : (fun x => if i = j₀ then ∑ a : Fin m, u a * (E a).indicator (1 : X → ℂ) x else 0)
          = (fun _ => (0 : ℂ)) := by funext x; simp [if_neg hi]
      rw [hEq]
      exact ⟨measurable_const,
        (Set.finite_singleton (0 : ℂ)).subset (by rintro _ ⟨x, rfl⟩; rfl), by simp⟩

/-- A finite-simple real-nonnegative sequence is constant on the classes of a finite measurable
partition of the whole space; classes carrying a nonzero value have finite measure. -/
private lemma finite_simple_lattice
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {N : ℕ} {h : ℕ → Y → ℂ}
    (_hN : ∀ j, N ≤ j → h j = 0)
    (hmeas : ∀ j, Measurable (h j))
    (hfin : ∀ j, (Set.range (h j)).Finite)
    (hre : ∀ j y, (h j y).im = 0 ∧ 0 ≤ (h j y).re)
    (hsupp : ∀ j, ν (Function.support (h j)) < ⊤) :
    ∃ (K : ℕ) (A : Fin K → Set Y) (H : Fin K → Fin N → ℝ),
      (∀ c, MeasurableSet (A c)) ∧
      (⋃ c, A c) = Set.univ ∧
      (∀ c c', c ≠ c' → Disjoint (A c) (A c')) ∧
      (∀ c (y : Y), y ∈ A c → ∀ i : Fin N, h i.1 y = (H c i : ℂ)) ∧
      (∀ c, 0 ≤ H c) ∧
      (∀ c, (∃ i : Fin N, H c i ≠ 0) → ν (A c) < ⊤) := by
  classical
  let ψ : Y → (Fin N → ℂ) := fun y i => h i.1 y
  have hψ_fin : (Set.range ψ).Finite := by
    refine (Set.Finite.pi fun i : Fin N => hfin i.1).subset ?_
    rintro _ ⟨x, rfl⟩ i _
    exact ⟨x, rfl⟩
  let R : Finset (Fin N → ℂ) := hψ_fin.toFinset
  let K : ℕ := R.card
  let e : Fin K ≃ R := (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm
  let A : Fin K → Set Y := fun c => ψ ⁻¹' {(e c).1}
  let H : Fin K → Fin N → ℝ := fun c i => ((e c).1 i).re
  have hA_meas : ∀ c, MeasurableSet (A c) := by
    intro c
    have heq : A c = ⋂ i : Fin N, (h i.1) ⁻¹' {(e c).1 i} := by
      ext y; simp [A, ψ, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i => (hmeas i.1) (measurableSet_singleton _)
  have hA_union : (⋃ c, A c) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hmem : ψ y ∈ R := hψ_fin.mem_toFinset.mpr ⟨y, rfl⟩
    exact ⟨e.symm ⟨ψ y, hmem⟩, by simp [A]⟩
  have hA_disj : ∀ c c', c ≠ c' → Disjoint (A c) (A c') := by
    intro c c' hne
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff] at hy hy'
    exact hne (e.injective (Subtype.ext (hy.symm.trans hy')))
  have hA_eq : ∀ c (y : Y), y ∈ A c → ψ y = (e c).1 := by
    intro c y hy
    simpa [A] using hy
  have hconst : ∀ c (y : Y), y ∈ A c → ∀ i : Fin N, h i.1 y = (H c i : ℂ) := by
    intro c y hy i
    have h1 : h i.1 y = (e c).1 i := congrFun (hA_eq c y hy) i
    have h2 : ((e c).1 i).im = 0 := by rw [← h1]; exact (hre i.1 y).1
    rw [h1]
    exact Complex.ext rfl (by simp [H, h2])
  have hA_nonempty : ∀ c, (A c).Nonempty := by
    intro c
    obtain ⟨y, hy⟩ := hψ_fin.mem_toFinset.mp (e c).2
    exact ⟨y, by simp [A, hy.symm]⟩
  have hH_nonneg : ∀ c, 0 ≤ H c := by
    intro c i
    obtain ⟨y, hy⟩ := hA_nonempty c
    have h1 : h i.1 y = (H c i : ℂ) := hconst c y hy i
    have h2 : 0 ≤ (h i.1 y).re := (hre i.1 y).2
    rw [h1] at h2
    simpa using h2
  refine ⟨K, A, H, hA_meas, hA_union, hA_disj, hconst, hH_nonneg, ?_⟩
  intro c hex
  obtain ⟨i, hi⟩ := hex
  refine lt_of_le_of_lt (measure_mono ?_) (hsupp i.1)
  intro y hy
  simp only [Function.mem_support]
  rw [hconst c y hy i]
  simpa [Complex.ofReal_eq_zero] using hi

/-! #### Scaffolding for the dual-side family (definitions only; proofs in Section 7) -/

/-- The constant class sequence attached to the lattice values `H c`. -/
private noncomputable def dualClassSeq {K N : ℕ} (H : Fin K → Fin N → ℝ) (c : Fin K) : ℕ → ℂ :=
  fun i => if hi : i < N then ((H c ⟨i, hi⟩ : ℝ) : ℂ) else 0

/-- The `ℓ^s` norm of the class sequence. -/
private noncomputable def classNorm {K N : ℕ} (s : ℝ≥0∞) (H : Fin K → Fin N → ℝ)
    (c : Fin K) : ℝ≥0∞ :=
  OMA.S_mo_364687.ellNorm s (dualClassSeq H c)

/-- The affine complex exponent multiplying `log` of the class norm. -/
private noncomputable def qExpF (q q₀ q₁ : ℝ≥0∞) : ℂ → ℂ := fun z =>
  if q = ⊤ then 1 else (q.toReal : ℂ) * ((1 - z) * (invR q₀ : ℂ) + z * (invR q₁ : ℂ))

/-- The dual-side class family: modulus `St^(qExp z) * (|v|/St)^(sExp z)`. -/
private noncomputable def classFun {K N : ℕ} (H : Fin K → Fin N → ℝ)
    (qc q0c q1c sc s0c s1c : ℝ≥0∞) (c : Fin K) (z : ℂ) (i : ℕ) : ℂ :=
  if dualClassSeq H c i = 0 then 0
  else
    (dualClassSeq H c i / (‖dualClassSeq H c i‖ : ℂ)) *
      ((classNorm sc H c).toReal : ℂ) ^ qExpF qc q0c q1c z *
        (((‖dualClassSeq H c i‖ / (classNorm sc H c).toReal : ℝ) : ℂ) ^ qExpF sc s0c s1c z)

private lemma classNorm_ne_top {K N : ℕ} (s : ℝ≥0∞) (hs : 1 ≤ s)
    (H : Fin K → Fin N → ℝ) (c : Fin K) : classNorm s H c ≠ ⊤ := by
  classical
  unfold classNorm OMA.S_mo_364687.ellNorm
  split_ifs with hstop
  · by_cases hN0 : N = 0
    · have h0 : ∀ i : ℕ, dualClassSeq H c i = 0 := by
        intro i
        have : ¬ i < N := by omega
        simp [dualClassSeq, this]
      simp [h0]
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin N => ‖dualClassSeq H c i.1‖ₑ)
        ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
      refine ne_top_of_le_ne_top (enorm_ne_top (x := dualClassSeq H c i₀.1)) (iSup_le fun i => ?_)
      by_cases hi : i < N
      · exact (hi₀ ⟨i, hi⟩ (Finset.mem_univ _)).trans (le_of_eq rfl)
      · simp [dualClassSeq, hi]
  · have hspos : 0 < s.toReal := toReal_pos_of_one_le hs hstop
    refine ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr (le_of_lt hspos)) ?_
    rw [tsum_eq_sum (s := Finset.range N)]
    · exact (ENNReal.sum_lt_top.mpr fun i _ => lt_top_iff_ne_top.mpr
        (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hspos)
          (enorm_ne_top (x := dualClassSeq H c i)))).ne
    · intro i hi
      rw [Finset.mem_range, not_lt] at hi
      have h0 : dualClassSeq H c i = 0 := by simp [dualClassSeq, hi]
      rw [h0, enorm_zero, ENNReal.zero_rpow_of_pos hspos]

private lemma classNorm_pos {K N : ℕ} (s : ℝ≥0∞) (hs : 1 ≤ s)
    (H : Fin K → Fin N → ℝ) (c : Fin K) (h : dualClassSeq H c ≠ 0) :
    0 < (classNorm s H c).toReal := by
  have hne : classNorm s H c ≠ 0 := by
    intro h0
    exact h (funext ((ellNorm_eq_zero_iff hs (dualClassSeq H c)).mp h0))
  exact ENNReal.toReal_pos hne (classNorm_ne_top s hs H c)

private lemma classNorm_ge {K N : ℕ} (s : ℝ≥0∞) (hs : 1 ≤ s)
    (H : Fin K → Fin N → ℝ) (c : Fin K) (i : ℕ) :
    ‖dualClassSeq H c i‖ ≤ (classNorm s H c).toReal := by
  have h1 : ‖dualClassSeq H c i‖ₑ ≤ classNorm s H c :=
    enorm_le_ellNorm hs (dualClassSeq H c) i
  have h2 : classNorm s H c ≠ ⊤ := classNorm_ne_top s hs H c
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1

private lemma qExpF_theta {qc q0c q1c : ℝ≥0∞} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hq0c : 1 ≤ q0c) (hq1c : 1 ≤ q1c)
    (hqc : OMA.S_mo_364687.IsInterpExp θ q0c q1c qc) :
    qExpF qc q0c q1c (θ : ℂ) = 1 := by
  dsimp [qExpF]
  split_ifs with htop
  · rfl
  · have hqc1 : 1 ≤ qc := one_le_of_interp hθ0 hθ1 hq0c hq1c hqc
    have h1 : ((1 - (θ : ℂ)) * (invR q0c : ℂ) + (θ : ℂ) * (invR q1c : ℂ)) = (invR qc : ℂ) := by
      rw [interp_invR hθ0 hθ1 hq0c hq1c hqc]; push_cast; ring
    rw [h1, invR_eq_inv_toReal]
    have hpos : qc.toReal ≠ 0 := ne_of_gt (toReal_pos_of_one_le hqc1 htop)
    push_cast
    field_simp [hpos]

private lemma classFun_theta {K N : ℕ} (H : Fin K → Fin N → ℝ) {qc q0c q1c sc s0c s1c : ℝ≥0∞}
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hq0c : 1 ≤ q0c) (hq1c : 1 ≤ q1c) (hs0c : 1 ≤ s0c) (hs1c : 1 ≤ s1c)
    (hqc : OMA.S_mo_364687.IsInterpExp θ q0c q1c qc)
    (hsc : OMA.S_mo_364687.IsInterpExp θ s0c s1c sc) :
    ∀ c i, classFun H qc q0c q1c sc s0c s1c c (θ : ℂ) i = dualClassSeq H c i := by
  intro c i
  unfold classFun
  split_ifs with hv0
  · exact hv0.symm
  · have hq : qExpF qc q0c q1c (θ : ℂ) = 1 := qExpF_theta hθ0 hθ1 hq0c hq1c hqc
    have hsr : 1 ≤ sc := one_le_of_interp hθ0 hθ1 hs0c hs1c hsc
    have hs : qExpF sc s0c s1c (θ : ℂ) = 1 := qExpF_theta hθ0 hθ1 hs0c hs1c hsc
    have hne0 : dualClassSeq H c ≠ 0 := fun h0 => hv0 (congrFun h0 i)
    have hSt : (classNorm sc H c).toReal ≠ 0 :=
      ne_of_gt (classNorm_pos sc hsr H c hne0)
    have hvne : ‖dualClassSeq H c i‖ ≠ 0 := by
      simp only [ne_eq, norm_eq_zero]; exact hv0
    rw [hq, hs, Complex.cpow_one, Complex.cpow_one]
    push_cast
    field_simp [hSt, hvne]
/-- Pointwise modulus of the dual-side class family. -/
private lemma classFun_norm {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c : ℝ≥0∞} (hsc : 1 ≤ sc) (c : Fin K) (z : ℂ) (i : ℕ) :
    ‖classFun H qc q0c q1c sc s0c s1c c z i‖ =
      if dualClassSeq H c i = 0 then 0
      else (classNorm sc H c).toReal ^ (qExpF qc q0c q1c z).re *
        (‖dualClassSeq H c i‖ / (classNorm sc H c).toReal) ^ (qExpF sc s0c s1c z).re := by
  unfold classFun
  split_ifs with hv0
  · simp
  · have hne0 : dualClassSeq H c ≠ 0 := fun h0 => hv0 (congrFun h0 i)
    have hRpos : 0 < (classNorm sc H c).toReal := classNorm_pos sc hsc H c hne0
    have hupos : 0 < ‖dualClassSeq H c i‖ / (classNorm sc H c).toReal :=
      div_pos (norm_pos_iff.mpr hv0) hRpos
    have hunit : ‖dualClassSeq H c i / (‖dualClassSeq H c i‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hv0),
        div_self (ne_of_gt (norm_pos_iff.mpr hv0))]
    rw [norm_mul, norm_mul, hunit, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hRpos,
      Complex.norm_cpow_eq_rpow_re_of_pos hupos]

private lemma qExpF_diff {q q0 q1 : ℝ≥0∞} : Differentiable ℂ (qExpF q q0 q1) := by
  unfold qExpF
  split_ifs
  · exact differentiable_const _
  · refine (differentiable_const _).mul ?_
    exact ((differentiable_const 1).sub differentiable_id).mul (differentiable_const _) |>.add
      (differentiable_id.mul (differentiable_const _))

private lemma classFun_diff {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c : ℝ≥0∞} (hsc : 1 ≤ sc) (c : Fin K) (i : ℕ) :
    Differentiable ℂ (fun z => classFun H qc q0c q1c sc s0c s1c c z i) := by
  unfold classFun
  by_cases hv0 : dualClassSeq H c i = 0
  · simp only [hv0, ↓reduceIte]
    exact differentiable_const _
  · simp only [hv0, ↓reduceIte]
    have hne0 : dualClassSeq H c ≠ 0 := fun h0 => hv0 (congrFun h0 i)
    have hRpos : 0 < (classNorm sc H c).toReal := classNorm_pos sc hsc H c hne0
    have hupos : 0 < ‖dualClassSeq H c i‖ / (classNorm sc H c).toReal :=
      div_pos (norm_pos_iff.mpr hv0) hRpos
    have h1 : Differentiable ℂ
        (fun z => ((classNorm sc H c).toReal : ℂ) ^ qExpF qc q0c q1c z) :=
      qExpF_diff.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hRpos)))
    have h2 : Differentiable ℂ
        (fun z => (((‖dualClassSeq H c i‖ / (classNorm sc H c).toReal : ℝ) : ℂ)
          ^ qExpF sc s0c s1c z)) :=
      qExpF_diff.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hupos)))
    exact ((differentiable_const _).mul h1).mul h2

private lemma qExpF_re {q q0 q1 : ℝ≥0∞} (z : ℂ) :
    (qExpF q q0 q1 z).re =
      if q = ⊤ then 1 else q.toReal * ((1 - z.re) * invR q0 + z.re * invR q1) := by
  unfold qExpF
  split_ifs <;> simp

private lemma classFun_bdd {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c : ℝ≥0∞} (hsc : 1 ≤ sc) (c : Fin K) (i : ℕ) :
    ∃ B : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      ‖classFun H qc q0c q1c sc s0c s1c c z i‖ ≤ B := by
  by_cases hv0 : dualClassSeq H c i = 0
  · refine ⟨0, fun z _ => ?_⟩
    unfold classFun
    simp [hv0]
  · have hne0 : dualClassSeq H c ≠ 0 := fun h0 => hv0 (congrFun h0 i)
    have hRpos : 0 < (classNorm sc H c).toReal := classNorm_pos sc hsc H c hne0
    have hupos : 0 < ‖dualClassSeq H c i‖ / (classNorm sc H c).toReal :=
      div_pos (norm_pos_iff.mpr hv0) hRpos
    have hRle : ‖dualClassSeq H c i‖ / (classNorm sc H c).toReal ≤ 1 :=
      (div_le_one hRpos).mpr (classNorm_ge sc hsc H c i)
    refine ⟨max 1 ((classNorm sc H c).toReal ^ (max 1 (qc.toReal * max (invR q0c) (invR q1c)))) *
      max 1 ((‖dualClassSeq H c i‖ / (classNorm sc H c).toReal)
        ^ (max 1 (sc.toReal * max (invR s0c) (invR s1c)))), fun z hz => ?_⟩
    have hz0 : 0 ≤ z.re := hz.1
    have hz1 : z.re ≤ 1 := hz.2
    have hrpow_le : ∀ (t x M : ℝ), 0 < t → 0 ≤ x → x ≤ M → t ^ x ≤ max 1 (t ^ M) := by
      intro t x M ht hx hle
      by_cases ht1 : 1 ≤ t
      · exact (Real.rpow_le_rpow_of_exponent_le ht1 hle).trans (le_max_right _ _)
      · push Not at ht1
        exact (Real.rpow_le_one (le_of_lt ht) (le_of_lt ht1) hx).trans (le_max_left _ _)
    have hp_range : 0 ≤ (qExpF qc q0c q1c z).re ∧
        (qExpF qc q0c q1c z).re ≤ max 1 (qc.toReal * max (invR q0c) (invR q1c)) := by
      rw [qExpF_re]
      split_ifs with htop
      · exact ⟨zero_le_one, le_max_left _ _⟩
      · constructor
        · exact mul_nonneg ENNReal.toReal_nonneg
            (add_nonneg (mul_nonneg (by linarith) (invR_nonneg _))
              (mul_nonneg hz0 (invR_nonneg _)))
        · refine le_trans ?_ (le_max_right _ _)
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 : (1 - z.re) * invR q0c ≤ (1 - z.re) * max (invR q0c) (invR q1c) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
          have h2 : z.re * invR q1c ≤ z.re * max (invR q0c) (invR q1c) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hz0
          linarith
    have hr_range : 0 ≤ (qExpF sc s0c s1c z).re ∧
        (qExpF sc s0c s1c z).re ≤ max 1 (sc.toReal * max (invR s0c) (invR s1c)) := by
      rw [qExpF_re]
      split_ifs with htop
      · exact ⟨zero_le_one, le_max_left _ _⟩
      · constructor
        · exact mul_nonneg ENNReal.toReal_nonneg
            (add_nonneg (mul_nonneg (by linarith) (invR_nonneg _))
              (mul_nonneg hz0 (invR_nonneg _)))
        · refine le_trans ?_ (le_max_right _ _)
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 : (1 - z.re) * invR s0c ≤ (1 - z.re) * max (invR s0c) (invR s1c) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
          have h2 : z.re * invR s1c ≤ z.re * max (invR s0c) (invR s1c) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hz0
          linarith
    rw [classFun_norm H hsc c z i, if_neg hv0]
    exact mul_le_mul (hrpow_le _ _ _ hRpos hp_range.1 hp_range.2)
      (hrpow_le _ _ _ hupos hr_range.1 hr_range.2)
      (Real.rpow_nonneg (le_of_lt hupos) _) (le_trans zero_le_one (le_max_left _ _))

/-- A finite-dimen\-sional structured sequence (constant coefficient row per time index, weight
supported on finitely many finite-measure sets) is a finite simple sequence. -/
private lemma isFiniteSimpleSeq_struct {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : ℕ} {E : Fin m → Set X} (hEm : ∀ a, MeasurableSet (E a))
    (hEfin : ∀ a, μ (E a) < ⊤) (N : ℕ) (u : ℕ → Fin m → ℂ) :
    OMA.S_mo_364687.IsFiniteSimpleSeq μ
      (fun j x => if j < N then ∑ a : Fin m, u j a * (E a).indicator (1 : X → ℂ) x else 0) := by
  classical
  refine ⟨⟨N, fun j hj => ?_⟩, fun j => ?_⟩
  · ext x
    have : ¬ j < N := not_lt.mpr hj
    simp [this]
  · by_cases hj : j < N
    · simp only [hj, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · exact Finset.measurable_sum _ fun a _ =>
          measurable_const.mul (measurable_const.indicator (hEm a))
      · refine (Set.Finite.image (fun S : Finset (Fin m) => ∑ a ∈ S, u j a)
          Set.finite_univ).subset ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨Finset.univ.filter (fun a => x ∈ E a), Set.mem_univ _, by
          change ∑ a ∈ Finset.univ.filter (fun a => x ∈ E a), u j a
            = ∑ a : Fin m, u j a * (E a).indicator (1 : X → ℂ) x
          rw [Finset.sum_filter]
          exact (Finset.sum_congr rfl fun a _ => by
            by_cases ha : x ∈ E a <;>
              simp [Set.indicator_of_mem, Set.indicator_of_notMem, ha])⟩
      · refine lt_of_le_of_lt (measure_mono ?_)
          (lt_of_le_of_lt (measure_biUnion_finset_le (Finset.univ : Finset (Fin m)) E)
            (ENNReal.sum_lt_top.mpr fun a _ => hEfin a))
        intro x hx
        simp only [Function.mem_support] at hx
        by_contra h
        simp only [Set.mem_iUnion, not_exists] at h
        refine hx (Finset.sum_eq_zero fun a _ => ?_)
        rw [Set.indicator_of_notMem (h a (Finset.mem_univ a))]
        simp
    · simp only [hj, ↓reduceIte]
      exact ⟨measurable_const,
        (Set.finite_singleton (0 : ℂ)).subset (by rintro _ ⟨x, rfl⟩; rfl), by simp⟩

/-- Power law for `ellNorm` on nonnegative sequences: for `b * s = t`,
`ellNorm s (u^b) = (ellNorm t u)^b`. -/
private lemma ellNorm_pow {s t : ℝ≥0∞} (hs : 1 ≤ s) (hstop : s ≠ ⊤)
    (ht : 1 ≤ t) (httop : t ≠ ⊤) {u : ℕ → ℝ≥0∞} (hu : ∀ i, u i ≠ ⊤) {b : ℝ}
    (hb : b * s.toReal = t.toReal) (hb0 : 0 ≤ b) :
    OMA.S_mo_364687.ellNorm s (fun i => (((u i) ^ b).toReal : ℂ)) =
      (OMA.S_mo_364687.ellNorm t (fun i => ((u i).toReal : ℂ))) ^ b := by
  have hspos : 0 < s.toReal := toReal_pos_of_one_le hs hstop
  have htpos : 0 < t.toReal := toReal_pos_of_one_le ht httop
  have hterm : ∀ i, ((u i) ^ b) ^ s.toReal = (u i) ^ t.toReal := fun i => by
    rw [← ENNReal.rpow_mul]
    exact congrArg (fun r => (u i) ^ r) hb
  have hsv : OMA.S_mo_364687.ellNorm s (fun i => (((u i) ^ b).toReal : ℂ)) =
      (∑' i, (u i) ^ t.toReal) ^ (1 / s.toReal) := by
    rw [ellNorm_ofReal_eq (fun i => (u i) ^ b)
      (fun i => ENNReal.rpow_ne_top_of_nonneg hb0 (hu i)), if_neg hstop]
    simp_rw [hterm]
  have htv : OMA.S_mo_364687.ellNorm t (fun i => ((u i).toReal : ℂ)) =
      (∑' i, (u i) ^ t.toReal) ^ (1 / t.toReal) := by
    rw [ellNorm_ofReal_eq u hu, if_neg httop]
  have hexp : 1 / t.toReal * b = 1 / s.toReal := by
    have hb' : b = t.toReal / s.toReal := by
      rw [eq_div_iff (ne_of_gt hspos)]
      exact hb
    rw [hb', one_div, one_div]
    field_simp
  rw [hsv, htv, ← ENNReal.rpow_mul, hexp]

/-- `ellNorm` only depends on the pointwise norms. -/
private lemma ellNorm_congr {s : ℝ≥0∞} {f g : ℕ → ℂ} (h : ∀ i, ‖f i‖ₑ = ‖g i‖ₑ) :
    OMA.S_mo_364687.ellNorm s f = OMA.S_mo_364687.ellNorm s g := by
  unfold OMA.S_mo_364687.ellNorm
  simp only [h]

/-- Hadamard three lines in the form used below. -/
private lemma three_lines_le {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hB : BddAbove ((norm ∘ G) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1))
    {a b : ℝ} (ha : ∀ z ∈ Complex.re ⁻¹' {0}, ‖G z‖ ≤ a)
    (hb : ∀ z ∈ Complex.re ⁻¹' {1}, ‖G z‖ ≤ b)
    {θ : ℝ} (hθ : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖G (θ : ℂ)‖ ≤ a ^ (1 - θ) * b ^ θ :=
  Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' G hθ
    hG.diffContOnCl hB ha hb

/-- A finite sum of functions bounded on the strip has bounded norm there. -/
private lemma bddAbove_norm_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hB : ∀ i ∈ s, BddAbove ((norm ∘ F i) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1)) :
    BddAbove ((norm ∘ fun z => ∑ i ∈ s, F i z) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, ?_⟩
    rintro _ ⟨z, -, rfl⟩
    simp
  | cons a s ha ih =>
    have h1 := hB a (Finset.mem_cons_self a s)
    have h2 := ih fun i hi => hB i (Finset.mem_cons_of_mem hi)
    obtain ⟨Ba, hBa⟩ := h1
    obtain ⟨Bs, hBs⟩ := h2
    refine ⟨Ba + Bs, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply]
    rw [Finset.sum_cons]
    calc ‖F a z + ∑ i ∈ s, F i z‖ ≤ ‖F a z‖ + ‖∑ i ∈ s, F i z‖ := norm_add_le _ _
      _ ≤ Ba + Bs := add_le_add (hBa ⟨z, hz, rfl⟩) (hBs ⟨z, hz, rfl⟩)

/-- Pointwise comparison of the dual-side class family with `St^(a-b) * ‖v‖^b`. -/
private lemma classFun_pointwise_le {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c : ℝ≥0∞} (hsc1 : 1 ≤ sc) (c : Fin K) {z : ℂ}
    (hSt : 0 < (classNorm sc H c).toReal) (i : ℕ) :
    ‖classFun H qc q0c q1c sc s0c s1c c z i‖ ≤
      (classNorm sc H c).toReal ^
          ((qExpF qc q0c q1c z).re - (qExpF sc s0c s1c z).re) *
        ‖dualClassSeq H c i‖ ^ (qExpF sc s0c s1c z).re := by
  rw [classFun_norm H hsc1 c z i]
  by_cases hv0 : dualClassSeq H c i = 0
  · simp only [hv0, ↓reduceIte]
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hSt) _) (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [if_neg hv0]
    have hpos : (0:ℝ) < ‖dualClassSeq H c i‖ := norm_pos_iff.mpr hv0
    have h1 : (‖dualClassSeq H c i‖ / (classNorm sc H c).toReal) ^
        (qExpF sc s0c s1c z).re = ‖dualClassSeq H c i‖ ^ (qExpF sc s0c s1c z).re /
          (classNorm sc H c).toReal ^ (qExpF sc s0c s1c z).re :=
      Real.div_rpow (le_of_lt hpos) (le_of_lt hSt) _
    have h2 : (classNorm sc H c).toReal ^
        ((qExpF qc q0c q1c z).re - (qExpF sc s0c s1c z).re) =
        (classNorm sc H c).toReal ^ (qExpF qc q0c q1c z).re /
          (classNorm sc H c).toReal ^ (qExpF sc s0c s1c z).re :=
      Real.rpow_sub hSt _ _
    refine le_of_eq ?_
    rw [h1, h2, div_eq_mul_inv, div_eq_mul_inv]
    ring

/-- `ellNorm` bound for the dual-side class family: `≤ St^(a-b) * (classNorm sc)^b`. -/
private lemma classFun_ellNorm_le {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c sx : ℝ≥0∞} (hsc1 : 1 ≤ sc) (hsctop : sc ≠ ⊤)
    (hsx1 : 1 ≤ sx) (hsxtop : sx ≠ ⊤)
    (c : Fin K) {z : ℂ} (hSt : 0 < (classNorm sc H c).toReal)
    (hb0 : 0 ≤ (qExpF sc s0c s1c z).re)
    (hbsc : (qExpF sc s0c s1c z).re * sx.toReal = sc.toReal) :
    OMA.S_mo_364687.ellNorm sx (classFun H qc q0c q1c sc s0c s1c c z ·) ≤
      ENNReal.ofReal ((classNorm sc H c).toReal ^
        ((qExpF qc q0c q1c z).re - (qExpF sc s0c s1c z).re)) *
        (classNorm sc H c) ^ (qExpF sc s0c s1c z).re := by
  have hSvtop : classNorm sc H c ≠ ⊤ := classNorm_ne_top sc hsc1 H c
  set C : ℝ := (classNorm sc H c).toReal ^
    ((qExpF qc q0c q1c z).re - (qExpF sc s0c s1c z).re) with hC
  have hCnn : 0 ≤ C := Real.rpow_nonneg (le_of_lt hSt) _
  have hCtop : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnn : ∀ i, ENNReal.ofReal C * ‖dualClassSeq H c i‖ₑ ^ (qExpF sc s0c s1c z).re ≠ ⊤ :=
    fun i => ENNReal.mul_ne_top hCtop (ENNReal.rpow_ne_top_of_nonneg hb0 enorm_ne_top)
  have hb_eq : (fun i => ((ENNReal.ofReal C * ‖dualClassSeq H c i‖ₑ ^
        (qExpF sc s0c s1c z).re).toReal : ℂ))
      = (fun i => (C : ℂ) * (((‖dualClassSeq H c i‖ₑ) ^
        (qExpF sc s0c s1c z).re).toReal : ℂ)) := by
    funext i
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCnn]
    push_cast
    ring
  calc OMA.S_mo_364687.ellNorm sx (classFun H qc q0c q1c sc s0c s1c c z ·)
      ≤ OMA.S_mo_364687.ellNorm sx (fun i => ((ENNReal.ofReal C * ‖dualClassSeq H c i‖ₑ ^
          (qExpF sc s0c s1c z).re).toReal : ℂ)) := by
        refine ellNorm_mono hsx1 fun i => ?_
        have hR : ENNReal.ofReal C * ‖dualClassSeq H c i‖ₑ ^ (qExpF sc s0c s1c z).re
            = ENNReal.ofReal (C * ‖dualClassSeq H c i‖ ^ (qExpF sc s0c s1c z).re) := by
          rw [← ofReal_norm (x := dualClassSeq H c i),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hb0, ← ENNReal.ofReal_mul hCnn]
        rw [← ofReal_norm (x := classFun H qc q0c q1c sc s0c s1c c z i),
          enorm_ofReal_toReal (hnn i), hR, hC]
        exact ENNReal.ofReal_le_ofReal (classFun_pointwise_le (qc := qc) (q0c := q0c)
          (q1c := q1c) (s0c := s0c) (s1c := s1c) (z := z) H hsc1 c hSt i)
    _ = ENNReal.ofReal C * OMA.S_mo_364687.ellNorm sx (fun i =>
          (((‖dualClassSeq H c i‖ₑ) ^ (qExpF sc s0c s1c z).re).toReal : ℂ)) := by
        rw [hb_eq, ellNorm_smul hsx1 (C : ℂ), ← ofReal_norm, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hCnn]
    _ = ENNReal.ofReal C * (classNorm sc H c) ^ (qExpF sc s0c s1c z).re := by
        rw [ellNorm_pow (s := sx) (t := sc) hsx1 hsxtop hsc1 hsctop
            (u := fun i => ‖dualClassSeq H c i‖ₑ) (hu := fun i => enorm_ne_top)
            (b := (qExpF sc s0c s1c z).re) hbsc hb0,
          ellNorm_congr (s := sc) (g := dualClassSeq H c)
            (fun i => enorm_ofReal_toReal (enorm_ne_top (x := dualClassSeq H c i)))]
        rfl

/-- Final exponentiation step of the dual-side endpoint bound. -/
private lemma classFun_pow_final {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c qx : ℝ≥0∞} (hqc1 : 1 ≤ qc) (hqx1 : 1 ≤ qx) (hsc1 : 1 ≤ sc)
    (hqctop : qc ≠ ⊤) (hqxtop : qx ≠ ⊤)
    (c : Fin K) {z : ℂ} (hSt : 0 < (classNorm sc H c).toReal)
    (hb0 : 0 ≤ (qExpF sc s0c s1c z).re)
    (haqc : (qExpF qc q0c q1c z).re * qx.toReal = qc.toReal) :
    (ENNReal.ofReal ((classNorm sc H c).toReal ^
        ((qExpF qc q0c q1c z).re - (qExpF sc s0c s1c z).re)) *
      (classNorm sc H c) ^ (qExpF sc s0c s1c z).re) ^ qx.toReal
      = (classNorm sc H c) ^ qc.toReal := by
  have hSvtop : classNorm sc H c ≠ ⊤ := classNorm_ne_top sc hsc1 H c
  have hqxpos : 0 < qx.toReal := toReal_pos_of_one_le hqx1 hqxtop
  have hqcpos : 0 < qc.toReal := toReal_pos_of_one_le hqc1 hqctop
  set St : ℝ := (classNorm sc H c).toReal with hStdef
  set a : ℝ := (qExpF qc q0c q1c z).re with hadef
  set b : ℝ := (qExpF sc s0c s1c z).re with hbdef
  have hStpos : 0 < St := hSt
  have hSt_of : ENNReal.ofReal St = classNorm sc H c := by
    rw [hStdef]; exact ENNReal.ofReal_toReal hSvtop
  have haqc' : a * qx.toReal = qc.toReal := haqc
  have hb_of : (classNorm sc H c) ^ b = ENNReal.ofReal (St ^ b) := by
    rw [← hSt_of, ENNReal.ofReal_rpow_of_nonneg (le_of_lt hStpos) hb0]
  rw [hb_of, ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hStpos) (a - b))]
  have hsum : St ^ (a - b) * St ^ b = St ^ a := by
    rw [← Real.rpow_add hStpos]; ring_nf
  rw [hsum, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (le_of_lt hStpos) a) hqxpos.le,
    ← Real.rpow_mul (le_of_lt hStpos), haqc']
  rw [← hSt_of, ← ENNReal.ofReal_rpow_of_nonneg (le_of_lt hStpos) hqcpos.le]

/-- Endpoint `ℓ`-norm bound for the dual-side class family: on the line `re z = x`,
`(ellNorm s_x (classFun z ·)) ^ q_x ≤ (classNorm sc) ^ qc`. -/
private lemma classFun_ellNorm_pow_le {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c qx sx : ℝ≥0∞}
    (hqc1 : 1 ≤ qc) (hqx1 : 1 ≤ qx) (hsc1 : 1 ≤ sc) (hsx1 : 1 ≤ sx)
    (hsxtop : sx ≠ ⊤) (hqctop : qc ≠ ⊤) (hqxtop : qx ≠ ⊤) (hsctop : sc ≠ ⊤)
    (c : Fin K) {z : ℂ}
    (hq : (qExpF qc q0c q1c z).re = qc.toReal * invR qx)
    (hs : (qExpF sc s0c s1c z).re = sc.toReal * invR sx) :
    (OMA.S_mo_364687.ellNorm sx (classFun H qc q0c q1c sc s0c s1c c z ·)) ^ qx.toReal
      ≤ (classNorm sc H c) ^ qc.toReal := by
  have hspos : 0 < sx.toReal := toReal_pos_of_one_le hsx1 hsxtop
  have hqxpos : 0 < qx.toReal := toReal_pos_of_one_le hqx1 hqxtop
  have hqcpos : 0 < qc.toReal := toReal_pos_of_one_le hqc1 hqctop
  have hb0 : 0 ≤ (qExpF sc s0c s1c z).re := by
    rw [hs]; exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
  have hbsc : (qExpF sc s0c s1c z).re * sx.toReal = sc.toReal := by
    rw [hs, invR_eq_inv_toReal]
    field_simp
  have haqc : (qExpF qc q0c q1c z).re * qx.toReal = qc.toReal := by
    rw [hq, invR_eq_inv_toReal]
    field_simp
  rcases eq_or_ne (classNorm sc H c) 0 with h0 | h0
  · have hv0 : ∀ i, dualClassSeq H c i = 0 :=
      (ellNorm_eq_zero_iff hsc1 (dualClassSeq H c)).mp h0
    have hF0 : (fun i => classFun H qc q0c q1c sc s0c s1c c z i) = 0 := by
      funext i; unfold classFun; simp [hv0 i]
    rw [hF0, ellNorm_zero hsx1, h0, ENNReal.zero_rpow_of_pos hqxpos,
      ENNReal.zero_rpow_of_pos hqcpos]
  · have hSt : 0 < (classNorm sc H c).toReal :=
      ENNReal.toReal_pos h0 (classNorm_ne_top sc hsc1 H c)
    have hle := classFun_ellNorm_le (qc := qc) (q0c := q0c) (q1c := q1c)
      (s0c := s0c) (s1c := s1c) (sx := sx) H hsc1 hsctop hsx1 hsxtop c hSt hb0 hbsc
    calc (OMA.S_mo_364687.ellNorm sx (classFun H qc q0c q1c sc s0c s1c c z ·)) ^ qx.toReal
        ≤ (ENNReal.ofReal ((classNorm sc H c).toReal ^
            ((qExpF qc q0c q1c z).re - (qExpF sc s0c s1c z).re)) *
            (classNorm sc H c) ^ (qExpF sc s0c s1c z).re) ^ qx.toReal :=
          ENNReal.rpow_le_rpow hle hqxpos.le
      _ = (classNorm sc H c) ^ qc.toReal :=
          classFun_pow_final (s0c := s0c) (s1c := s1c) (qx := qx) H hqc1 hqx1 hsc1
            hqctop hqxtop c hSt hb0 haqc

set_option maxHeartbeats 1000000 in
/-- From `essSup f ≤ c` (with `c ≠ ⊤`) deduce `f ≤ c` a.e. -/
private lemma ae_le_of_essSup_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : essSup f ν ≤ c) :
    ∀ᵐ y ∂ν, f y ≤ c := by
  have hle : ∀ x : ℝ≥0∞, c < x → ∀ᵐ a ∂ν, f a ≤ x := by
    intro x hx
    have h' := (Filter.limsup_le_iff' (u := f) (f := MeasureTheory.ae ν) (x := c)).mp
      (show Filter.limsup f (MeasureTheory.ae ν) ≤ c from h)
    exact h' x hx
  have hy : ∀ n : ℕ, ∀ᵐ a ∂ν, f a ≤ c + (n : ℝ≥0∞)⁻¹ := by
    intro n
    apply hle
    refine ENNReal.lt_add_right hc ?_
    simp
  have hy' : ∀ᵐ a ∂ν, ∀ n : ℕ, f a ≤ c + (n : ℝ≥0∞)⁻¹ := MeasureTheory.ae_all_iff.mpr hy
  filter_upwards [hy'] with a ha
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, hcy, hya⟩ := exists_between hlt
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hcy).ne'
  have h1 : c + (n : ℝ≥0∞)⁻¹ < y := by
    have h2 := ENNReal.add_lt_add_left hc hn
    rwa [add_tsub_cancel_of_le hcy.le] at h2
  exact absurd (ha n) (not_le.mpr (h1.trans hya))

/-- Upper bound of the `⊤`-endpoint class norm when the `s`-family degenerates (`s0c = ⊤`, `B = 0`):
`ellNorm ⊤ (classFun) ≤ (classNorm sc)^Q`. -/
private lemma classFun_ellNorm_top_zero_le {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c : ℝ≥0∞} (hsc1 : 1 ≤ sc) (c : Fin K) {z : ℂ}
    (hQnn : 0 ≤ (qExpF qc q0c q1c z).re)
    (hB0 : (qExpF sc s0c s1c z).re = 0) :
    OMA.S_mo_364687.ellNorm ⊤ (classFun H qc q0c q1c sc s0c s1c c z ·)
      ≤ (classNorm sc H c) ^ (qExpF qc q0c q1c z).re := by
  have hSvtop : classNorm sc H c ≠ ⊤ := classNorm_ne_top sc hsc1 H c
  set St : ℝ := (classNorm sc H c).toReal with hStdef
  have hStnn : 0 ≤ St := ENNReal.toReal_nonneg
  rw [OMA.S_mo_364687.ellNorm, if_pos rfl]
  have hRHS : (classNorm sc H c) ^ (qExpF qc q0c q1c z).re
      = ENNReal.ofReal (St ^ (qExpF qc q0c q1c z).re) := by
    rw [← ENNReal.ofReal_toReal hSvtop, ENNReal.ofReal_rpow_of_nonneg hStnn hQnn]
  rw [hRHS]
  refine iSup_le fun i => ?_
  rw [← ofReal_norm, classFun_norm H hsc1 c z i, hB0, Real.rpow_zero, mul_one]
  by_cases hv : dualClassSeq H c i = 0
  · simp only [hv, ↓reduceIte, ENNReal.ofReal_zero]; exact zero_le
  · rw [if_neg hv]

/-- Upper bound of the `⊤`-endpoint class norm when `sc = ⊤` (`B = 1`):
`ellNorm ⊤ (classFun) ≤ (classNorm ⊤)^Q`. -/
private lemma classFun_ellNorm_top_one_le {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c s1c : ℝ≥0∞} (c : Fin K) {z : ℂ}
    (hQnn : 0 ≤ (qExpF qc q0c q1c z).re)
    (hB1 : (qExpF ⊤ ⊤ s1c z).re = 1) :
    OMA.S_mo_364687.ellNorm ⊤ (classFun H qc q0c q1c ⊤ ⊤ s1c c z ·)
      ≤ (classNorm ⊤ H c) ^ (qExpF qc q0c q1c z).re := by
  have hSvtop : classNorm ⊤ H c ≠ ⊤ := classNorm_ne_top ⊤ le_top H c
  set St : ℝ := (classNorm ⊤ H c).toReal with hStdef
  have hStnn : 0 ≤ St := ENNReal.toReal_nonneg
  rw [OMA.S_mo_364687.ellNorm, if_pos rfl]
  have hRHS : (classNorm ⊤ H c) ^ (qExpF qc q0c q1c z).re
      = ENNReal.ofReal (St ^ (qExpF qc q0c q1c z).re) := by
    rw [← ENNReal.ofReal_toReal hSvtop, ENNReal.ofReal_rpow_of_nonneg hStnn hQnn]
  rw [hRHS]
  refine iSup_le fun i => ?_
  rw [← ofReal_norm, classFun_norm H le_top c z i, hB1, Real.rpow_one]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hv : dualClassSeq H c i = 0
  · simp only [hv, ↓reduceIte]; exact Real.rpow_nonneg hStnn _
  · rw [if_neg hv]
    have hle : ‖dualClassSeq H c i‖ ≤ St := classNorm_ge ⊤ le_top H c i
    have hStpos : 0 < St := lt_of_lt_of_le (norm_pos_iff.mpr hv) hle
    have hdiv : ‖dualClassSeq H c i‖ / St ≤ 1 := (div_le_one hStpos).mpr hle
    calc St ^ (qExpF qc q0c q1c z).re * (‖dualClassSeq H c i‖ / St)
        ≤ St ^ (qExpF qc q0c q1c z).re * 1 := by
          gcongr
      _ = St ^ (qExpF qc q0c q1c z).re := mul_one _

/-- In the degenerate case `qExpF ≡ 0` on a line, the `⊤`-norm of the class family is at most `1`. -/
private lemma classFun_ellNorm_top_le_one {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c : ℝ≥0∞} (hsc1 : 1 ≤ sc) (c : Fin K) {z : ℂ}
    (hQnn : 0 ≤ (qExpF qc q0c q1c z).re)
    (hQ0 : (qExpF qc q0c q1c z).re = 0)
    (hB0 : (qExpF sc s0c s1c z).re = 0) :
    OMA.S_mo_364687.ellNorm ⊤ (classFun H qc q0c q1c sc s0c s1c c z ·) ≤ 1 :=
  (classFun_ellNorm_top_zero_le (qc := qc) (q0c := q0c) (q1c := q1c) (sc := sc)
    (s0c := s0c) (s1c := s1c) H hsc1 c hQnn hB0).trans
    (by rw [hQ0, ENNReal.rpow_zero])

/-- In the degenerate case `sc = ⊤` (so `s = 1`) with `qExpF ≡ 0`, the class family has `⊤`-norm
at most `1`. -/
private lemma classFun_ellNorm_top_one_le_one {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c s1c : ℝ≥0∞} (c : Fin K) {z : ℂ}
    (hQnn : 0 ≤ (qExpF qc q0c q1c z).re)
    (hQ0 : (qExpF qc q0c q1c z).re = 0)
    (hB1 : (qExpF ⊤ ⊤ s1c z).re = 1) :
    OMA.S_mo_364687.ellNorm ⊤ (classFun H qc q0c q1c ⊤ ⊤ s1c c z ·) ≤ 1 :=
  (classFun_ellNorm_top_one_le (qc := qc) (q0c := q0c) (q1c := q1c) (s1c := s1c)
    H c hQnn hB1).trans (by rw [hQ0, ENNReal.rpow_zero])

/-- In the degenerate case `qExpF ≡ 0` on a line, the finite `s₀`-norm of the class family is
`≤ 1`. -/
private lemma classFun_ellNorm_le_one {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c sx : ℝ≥0∞} (hsc1 : 1 ≤ sc) (hsctop : sc ≠ ⊤)
    (hsx1 : 1 ≤ sx) (hsxtop : sx ≠ ⊤) (c : Fin K) {z : ℂ}
    (hQ0 : (qExpF qc q0c q1c z).re = 0)
    (hb0 : 0 ≤ (qExpF sc s0c s1c z).re)
    (hbsc : (qExpF sc s0c s1c z).re * sx.toReal = sc.toReal) :
    OMA.S_mo_364687.ellNorm sx (classFun H qc q0c q1c sc s0c s1c c z ·) ≤ 1 := by
  rcases eq_or_ne (classNorm sc H c) 0 with h0 | h0
  · have hv0 : ∀ i, dualClassSeq H c i = 0 :=
      (ellNorm_eq_zero_iff hsc1 (dualClassSeq H c)).mp h0
    have hF0 : (fun i => classFun H qc q0c q1c sc s0c s1c c z i) = 0 := by
      funext i; unfold classFun; simp [hv0 i]
    rw [hF0, ellNorm_zero hsx1]
    exact zero_le
  · have hSttop : classNorm sc H c ≠ ⊤ := classNorm_ne_top sc hsc1 H c
    set St : ℝ := (classNorm sc H c).toReal with hStdef
    have hSt : 0 < St := ENNReal.toReal_pos h0 hSttop
    have hStnn : 0 ≤ St := le_of_lt hSt
    have hcn : classNorm sc H c = ENNReal.ofReal St := by
      rw [hStdef]; exact (ENNReal.ofReal_toReal hSttop).symm
    refine (classFun_ellNorm_le (qc := qc) (q0c := q0c) (q1c := q1c)
      (s0c := s0c) (s1c := s1c) (sx := sx) H hsc1 hsctop hsx1 hsxtop
      c (by rw [← hStdef]; exact hSt) hb0 hbsc).trans ?_
    have hpow : (classNorm sc H c) ^ (qExpF sc s0c s1c z).re
        = ENNReal.ofReal (St ^ (qExpF sc s0c s1c z).re) := by
      rw [hcn, ENNReal.ofReal_rpow_of_nonneg hStnn hb0]
    rw [hpow, ← ENNReal.ofReal_mul (Real.rpow_nonneg hStnn _)]
    have hcomb : St ^ ((qExpF qc q0c q1c z).re - (qExpF sc s0c s1c z).re) *
        St ^ (qExpF sc s0c s1c z).re = St ^ (qExpF qc q0c q1c z).re := by
      rw [← Real.rpow_add hSt]
      rw [show (qExpF qc q0c q1c z).re - (qExpF sc s0c s1c z).re +
        (qExpF sc s0c s1c z).re = (qExpF qc q0c q1c z).re by ring]
    rw [hcomb, hQ0, Real.rpow_zero, ENNReal.ofReal_one]

/-- In the degenerate case `qExpF ≡ 1` on a line, the finite `s`-norm of the class family is at
most the class norm. -/
private lemma classFun_ellNorm_le_classNorm {K N : ℕ} (H : Fin K → Fin N → ℝ)
    {qc q0c q1c sc s0c s1c sx : ℝ≥0∞} (hsc1 : 1 ≤ sc) (hsctop : sc ≠ ⊤)
    (hsx1 : 1 ≤ sx) (hsxtop : sx ≠ ⊤) (c : Fin K) {z : ℂ}
    (hQ1 : (qExpF qc q0c q1c z).re = 1)
    (hb0 : 0 ≤ (qExpF sc s0c s1c z).re)
    (hbsc : (qExpF sc s0c s1c z).re * sx.toReal = sc.toReal) :
    OMA.S_mo_364687.ellNorm sx (classFun H qc q0c q1c sc s0c s1c c z ·) ≤ classNorm sc H c := by
  rcases eq_or_ne (classNorm sc H c) 0 with h0 | h0
  · have hv0 : ∀ i, dualClassSeq H c i = 0 :=
      (ellNorm_eq_zero_iff hsc1 (dualClassSeq H c)).mp h0
    have hF0 : (fun i => classFun H qc q0c q1c sc s0c s1c c z i) = 0 := by
      funext i; unfold classFun; simp [hv0 i]
    rw [hF0, ellNorm_zero hsx1]
    exact zero_le
  · have hSttop : classNorm sc H c ≠ ⊤ := classNorm_ne_top sc hsc1 H c
    set St : ℝ := (classNorm sc H c).toReal with hStdef
    have hSt : 0 < St := ENNReal.toReal_pos h0 hSttop
    have hStnn : 0 ≤ St := le_of_lt hSt
    have hcn : classNorm sc H c = ENNReal.ofReal St := by
      rw [hStdef]; exact (ENNReal.ofReal_toReal hSttop).symm
    refine (classFun_ellNorm_le (qc := qc) (q0c := q0c) (q1c := q1c)
      (s0c := s0c) (s1c := s1c) (sx := sx) H hsc1 hsctop hsx1 hsxtop
      c (by rw [← hStdef]; exact hSt) hb0 hbsc).trans ?_
    have hpow : (classNorm sc H c) ^ (qExpF sc s0c s1c z).re
        = ENNReal.ofReal (St ^ (qExpF sc s0c s1c z).re) := by
      rw [hcn, ENNReal.ofReal_rpow_of_nonneg hStnn hb0]
    rw [hpow, ← ENNReal.ofReal_mul (Real.rpow_nonneg hStnn _)]
    have hcomb : St ^ ((qExpF qc q0c q1c z).re - (qExpF sc s0c s1c z).re) *
        St ^ (qExpF sc s0c s1c z).re = St := by
      rw [← Real.rpow_add hSt]
      rw [show (qExpF qc q0c q1c z).re - (qExpF sc s0c s1c z).re +
        (qExpF sc s0c s1c z).re = 1 by rw [hQ1]; ring, Real.rpow_one]
    rw [hcomb, hcn]

/-- Generic endpoint bound: on a single line, the assembled dual family `G z` has
mixed norm `≤ 1`, reduced to the per-class exponent identity and the `h`-side bound. -/
private lemma dual_endpoint_aux
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {K N : ℕ} (A : Fin K → Set Y) (H : Fin K → Fin N → ℝ)
    {h : ℕ → Y → ℂ} {G : ℂ → ℕ → Y → ℂ}
    (w : Fin K → ℂ → ℕ → ℂ)
    {qc sc qxc sxc : ℝ≥0∞}
    (hA_meas : ∀ c, MeasurableSet (A c)) (hA_union : (⋃ c, A c) = Set.univ)
    (hA_disj : ∀ c c', c ≠ c' → Disjoint (A c) (A c'))
    (hconsth : ∀ c (y : Y), y ∈ A c → (fun j => h j y) = dualClassSeq H c)
    (hsingleG : ∀ (z : ℂ) (j : ℕ) (y : Y) (c0 : Fin K), y ∈ A c0 → G z j y = w c0 z j)
    (hqxctop : qxc ≠ ⊤)
    (hclass : ∀ c, (OMA.S_mo_364687.ellNorm sxc (w c z)) ^ qxc.toReal
      ≤ (classNorm sc H c) ^ qc.toReal)
    (hnorm_le : ∫⁻ y, (OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ^ qc.toReal ∂ν ≤ 1) :
    OMA.S_mo_364687.mixedNorm ν qxc sxc (G z) ≤ 1 := by
  classical
  have hA_cover : ∀ y : Y, ∃ c, y ∈ A c := fun y => by
    have hmem : y ∈ ⋃ c, A c := by rw [hA_union]; exact Set.mem_univ y
    simpa only [Set.mem_iUnion] using hmem
  have hhint : ∑ c, ν (A c) * (classNorm sc H c) ^ qc.toReal
      = ∫⁻ y, (OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ^ qc.toReal ∂ν := by
    have hpoint : ∀ y, (OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ^ qc.toReal
        = ∑ c, (A c).indicator (fun _ => (classNorm sc H c) ^ qc.toReal) y := by
      intro y
      obtain ⟨c0, hc0⟩ := hA_cover y
      rw [hconsth c0 y hc0]
      symm
      rw [Finset.sum_eq_single c0]
      · rw [Set.indicator_of_mem hc0]; rfl
      · intro c _ hne
        have hy : y ∉ A c := fun hh' => (Set.disjoint_left.mp (hA_disj c c0 hne)) hh' hc0
        rw [Set.indicator_of_notMem hy]
      · intro hh'; exact absurd (Finset.mem_univ c0) hh'
    calc ∑ c, ν (A c) * (classNorm sc H c) ^ qc.toReal
        = ∑ c, ∫⁻ y, (A c).indicator (fun _ => (classNorm sc H c) ^ qc.toReal) y ∂ν := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [lintegral_indicator_const (hA_meas c)]; ring
      _ = ∫⁻ y, ∑ c, (A c).indicator (fun _ => (classNorm sc H c) ^ qc.toReal) y ∂ν := by
          rw [lintegral_finsetSum]
          intro c _; exact measurable_const.indicator (hA_meas c)
      _ = ∫⁻ y, (OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ^ qc.toReal ∂ν := by
          simp_rw [hpoint]
  have hint : ∫⁻ y, (OMA.S_mo_364687.ellNorm sxc (fun j => G z j y)) ^ qxc.toReal ∂ν
      = ∑ c, ν (A c) * (OMA.S_mo_364687.ellNorm sxc
          (w c z)) ^ qxc.toReal := by
    have hpoint : ∀ y, (OMA.S_mo_364687.ellNorm sxc (fun j => G z j y)) ^ qxc.toReal
        = ∑ c, (A c).indicator (fun _ =>
            (OMA.S_mo_364687.ellNorm sxc (w c z))
              ^ qxc.toReal) y := by
      intro y
      obtain ⟨c0, hc0⟩ := hA_cover y
      have hfun : (fun j => G z j y) = w c0 z := by
        funext j; exact hsingleG z j y c0 hc0
      rw [hfun]
      symm
      rw [Finset.sum_eq_single c0]
      · rw [Set.indicator_of_mem hc0]
      · intro c _ hne
        have hy : y ∉ A c := fun hh' => (Set.disjoint_left.mp (hA_disj c c0 hne)) hh' hc0
        rw [Set.indicator_of_notMem hy]
      · intro hh'; exact absurd (Finset.mem_univ c0) hh'
    calc ∫⁻ y, (OMA.S_mo_364687.ellNorm sxc (fun j => G z j y)) ^ qxc.toReal ∂ν
        = ∫⁻ y, ∑ c, (A c).indicator (fun _ =>
            (OMA.S_mo_364687.ellNorm sxc (w c z))
              ^ qxc.toReal) y ∂ν := by simp_rw [hpoint]
      _ = ∑ c, ∫⁻ y, (A c).indicator (fun _ =>
            (OMA.S_mo_364687.ellNorm sxc (w c z))
              ^ qxc.toReal) y ∂ν := by
          rw [lintegral_finsetSum]; intro c _; exact measurable_const.indicator (hA_meas c)
      _ = ∑ c, ν (A c) * (OMA.S_mo_364687.ellNorm sxc
            (w c z)) ^ qxc.toReal := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [lintegral_indicator_const (hA_meas c)]; ring
  have hInt_le_one : ∫⁻ y, (OMA.S_mo_364687.ellNorm sxc (fun j => G z j y)) ^ qxc.toReal ∂ν ≤ 1 := by
    rw [hint]
    calc ∑ c, ν (A c) * (OMA.S_mo_364687.ellNorm sxc
          (w c z)) ^ qxc.toReal
        ≤ ∑ c, ν (A c) * (classNorm sc H c) ^ qc.toReal := by
          refine Finset.sum_le_sum fun c _ => ?_
          exact mul_le_mul_right (hclass c) (ν (A c))
      _ = ∫⁻ y, (OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ^ qc.toReal ∂ν := hhint
      _ ≤ 1 := hnorm_le
  rw [OMA.S_mo_364687.mixedNorm, if_neg hqxctop]
  calc (∫⁻ y, (OMA.S_mo_364687.ellNorm sxc (fun j => G z j y)) ^ qxc.toReal ∂ν)
        ^ (1 / qxc.toReal)
      ≤ 1 ^ (1 / qxc.toReal) := ENNReal.rpow_le_rpow hInt_le_one (by positivity)
    _ = 1 := ENNReal.one_rpow _

/-- The dual-side family assembled from the lattice partition, with its endpoint mixed-norm
bounds and its value at `θ` reproducing `h`. -/
private lemma dual_family_endpoint
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
    {q0 q1 s0 s1 q s : ℝ≥0∞} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hq0 : 1 ≤ q0) (hq1 : 1 ≤ q1) (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1)
    (hq : OMA.S_mo_364687.IsInterpExp θ q0 q1 q)
    (hs : OMA.S_mo_364687.IsInterpExp θ s0 s1 s)
    {N K : ℕ} {h : ℕ → Y → ℂ} {A : Fin K → Set Y} {H : Fin K → Fin N → ℝ}
    (hN : ∀ j, N ≤ j → h j = 0)
    (hA_meas : ∀ c, MeasurableSet (A c)) (hA_union : (⋃ c, A c) = Set.univ)
    (hA_disj : ∀ c c', c ≠ c' → Disjoint (A c) (A c'))
    (hconst : ∀ c (y : Y), y ∈ A c → ∀ i : Fin N, h i.1 y = (H c i : ℂ))
    (hnorm : OMA.S_mo_364687.mixedNorm ν (conjExp q) (conjExp s) h ≤ 1) :
    ∃ G : ℂ → ℕ → Y → ℂ,
      (∀ z j, Measurable (G z j)) ∧
      (∀ j y, G (θ : ℂ) j y = h j y) ∧
      (∀ j y, Differentiable ℂ (fun z => G z j y)) ∧
      (∀ z j c (y y' : Y), y ∈ A c → y' ∈ A c → G z j y = G z j y') ∧
      (∀ j, ∃ B : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1, ∀ y, ‖G z j y‖ ≤ B) ∧
      (∀ z, z.re = 0 → OMA.S_mo_364687.mixedNorm ν (conjExp q0) (conjExp s0) (G z) ≤ 1) ∧
      (∀ z, z.re = 1 → OMA.S_mo_364687.mixedNorm ν (conjExp q1) (conjExp s1) (G z) ≤ 1) := by
  classical
  let qc : ℝ≥0∞ := conjExp q
  let sc : ℝ≥0∞ := conjExp s
  let q0c : ℝ≥0∞ := conjExp q0
  let q1c : ℝ≥0∞ := conjExp q1
  let s0c : ℝ≥0∞ := conjExp s0
  let s1c : ℝ≥0∞ := conjExp s1
  have hq0c1 : 1 ≤ q0c := one_le_conjExp q0
  have hq1c1 : 1 ≤ q1c := one_le_conjExp q1
  have hs0c1 : 1 ≤ s0c := one_le_conjExp s0
  have hs1c1 : 1 ≤ s1c := one_le_conjExp s1
  have hsc1 : 1 ≤ sc := one_le_conjExp s
  have hqc1 : 1 ≤ qc := one_le_conjExp q
  have hqc : OMA.S_mo_364687.IsInterpExp θ q0c q1c qc := interp_conjExp hθ0 hθ1 hq0 hq1 hq
  have hsc : OMA.S_mo_364687.IsInterpExp θ s0c s1c sc := interp_conjExp hθ0 hθ1 hs0 hs1 hs
  let G : ℂ → ℕ → Y → ℂ := fun z j y =>
    ∑ c : Fin K, (A c).indicator
      (fun _ => classFun H qc q0c q1c sc s0c s1c c z j) y
  have hA_cover : ∀ y : Y, ∃ c, y ∈ A c := fun y => by
    have hmem : y ∈ ⋃ c, A c := by rw [hA_union]; exact Set.mem_univ y
    simpa only [Set.mem_iUnion] using hmem
  have hsingle : ∀ (z : ℂ) (j : ℕ) (y : Y) (c0 : Fin K), y ∈ A c0 →
      G z j y = classFun H qc q0c q1c sc s0c s1c c0 z j := by
    intro z j y c0 hc0
    dsimp [G]
    rw [Finset.sum_eq_single c0]
    · rw [Set.indicator_of_mem hc0]
    · intro c _ hne
      have hy : y ∉ A c := fun hmem => (Set.disjoint_left.mp (hA_disj c c0 hne)) hmem hc0
      rw [Set.indicator_of_notMem hy]
    · intro h; exact absurd (Finset.mem_univ c0) h
  have hGmeas : ∀ z j, Measurable (G z j) := by
    intro z j
    dsimp [G]
    exact Finset.measurable_sum _ fun c _ => measurable_const.indicator (hA_meas c)
  have hGtheta : ∀ j y, G (θ : ℂ) j y = h j y := by
    intro j y
    obtain ⟨c0, hc0⟩ := hA_cover y
    rw [hsingle (θ : ℂ) j y c0 hc0, classFun_theta H hθ0 hθ1 hq0c1 hq1c1 hs0c1 hs1c1 hqc hsc c0 j]
    dsimp [dualClassSeq]
    by_cases hj : j < N
    · rw [dif_pos hj]
      exact (hconst c0 y hc0 ⟨j, hj⟩).symm
    · rw [dif_neg hj, hN j (not_lt.mp hj)]
      rfl
  have hGdiff : ∀ j y, Differentiable ℂ (fun z => G z j y) := by
    intro j y
    have hfun : (fun z => G z j y) = fun z =>
        ∑ c : Fin K, if y ∈ A c then classFun H qc q0c q1c sc s0c s1c c z j else 0 := by
      funext z
      dsimp only [G]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hy : y ∈ A c
      · rw [Set.indicator_of_mem hy, if_pos hy]
      · rw [Set.indicator_of_notMem hy, if_neg hy]
    rw [hfun]
    refine Differentiable.fun_sum (u := Finset.univ) fun c _ => ?_
    by_cases hy : y ∈ A c
    · simp only [if_pos hy]; exact classFun_diff H hsc1 c j
    · simp only [if_neg hy]; exact differentiable_const 0
  have hconsth : ∀ c (y : Y), y ∈ A c → (fun j => h j y) = dualClassSeq H c := by
    intro c y hy
    funext j
    dsimp [dualClassSeq]
    by_cases hj : j < N
    · rw [dif_pos hj]; exact hconst c y hy ⟨j, hj⟩
    · rw [dif_neg hj, hN j (not_lt.mp hj)]; rfl
  have hAle : qc ≠ ⊤ →
      ∫⁻ y, (OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ^ qc.toReal ∂ν ≤ 1 := by
    intro hqctop0
    have hqcpos0 : 0 < qc.toReal := toReal_pos_of_one_le hqc1 hqctop0
    have h1 : (∫⁻ y, (OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ^ qc.toReal ∂ν)
        ^ (1 / qc.toReal) ≤ 1 := by
      have hqc' : conjExp q ≠ ⊤ := hqctop0
      simpa [OMA.S_mo_364687.mixedNorm, hqc'] using hnorm
    calc ∫⁻ y, (OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ^ qc.toReal ∂ν
        = ((∫⁻ y, (OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ^ qc.toReal ∂ν)
            ^ (1 / qc.toReal)) ^ qc.toReal := by
          rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (ne_of_gt hqcpos0),
            ENNReal.rpow_one]
      _ ≤ 1 ^ qc.toReal := ENNReal.rpow_le_rpow h1 hqcpos0.le
      _ = 1 := ENNReal.one_rpow _
  have hGconst : ∀ z j c (y y' : Y), y ∈ A c → y' ∈ A c → G z j y = G z j y' := by
    intro z j c y y' hy hy'
    rw [hsingle z j y c hy, hsingle z j y' c hy']
  have hGbdd : ∀ j, ∃ B : ℝ, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      ∀ y, ‖G z j y‖ ≤ B := by
    intro j
    choose Bc hBc using fun c => classFun_bdd (H := H) (qc := qc) (q0c := q0c) (q1c := q1c)
      (sc := sc) (s0c := s0c) (s1c := s1c) hsc1 c j
    refine ⟨∑ c : Fin K, max (Bc c) 0, ?_⟩
    intro z hz y
    obtain ⟨c0, hc0⟩ := hA_cover y
    rw [hsingle z j y c0 hc0]
    exact (hBc c0 z hz).trans ((le_max_left _ _).trans (Finset.single_le_sum
      (f := fun c => max (Bc c) 0) (fun c _ => le_max_right _ _) (Finset.mem_univ c0)))
  refine ⟨G, hGmeas, hGtheta, hGdiff, hGconst, hGbdd, ?_, ?_⟩
  · -- endpoint at `z.re = 0`
    intro z hz
    by_cases hqctop : qc = ⊤
    · -- `qc = ⊤` (= `q = 1`): then `q0c = q1c = ⊤`, and the target is an `essSup`
      obtain ⟨hq0ctop, hq1ctop⟩ := (interp_eq_top_iff hθ0 hθ1 hqc).mp hqctop
      have hQ1 : (qExpF qc q0c q1c z).re = 1 := by
        rw [qExpF_re, if_pos hqctop]
      have hh : essSup (fun y => OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ν ≤ 1 := by
        have h1 := hnorm
        rw [OMA.S_mo_364687.mixedNorm, if_pos hqctop] at h1
        exact h1
      have hae : ∀ᵐ y ∂ν, OMA.S_mo_364687.ellNorm sc (fun j => h j y) ≤ 1 :=
        ae_le_of_essSup_le ENNReal.one_ne_top hh
      have hpoint : ∀ c, OMA.S_mo_364687.ellNorm s0c
          (classFun H qc q0c q1c sc s0c s1c c z ·) ≤ classNorm sc H c := by
        intro c
        by_cases hsctop : sc = ⊤
        · have hs0ctop : s0c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).1
          have hs1ctop : s1c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).2
          rw [hs0ctop, hsctop, hs1ctop]
          refine (classFun_ellNorm_top_one_le (qc := qc) (q0c := q0c) (q1c := q1c)
            (s1c := ⊤) H c (by rw [hQ1]; norm_num) (by rw [qExpF_re]; simp)).trans ?_
          rw [hQ1, ENNReal.rpow_one]
        · by_cases hs0ctop : s0c = ⊤
          · have hB0 : (qExpF sc ⊤ s1c z).re = 0 := by
              rw [qExpF_re, if_neg hsctop, hz, invR_top]; ring
            rw [hs0ctop]
            refine (classFun_ellNorm_top_zero_le (qc := qc) (q0c := q0c) (q1c := q1c)
              (sc := sc) (s0c := ⊤) (s1c := s1c) H hsc1 c
              (by rw [hQ1]; norm_num) hB0).trans ?_
            rw [hQ1, ENNReal.rpow_one]
          · have hB0 : 0 ≤ (qExpF sc s0c s1c z).re := by
              rw [qExpF_re, if_neg hsctop, hz]
              simp only [sub_zero, one_mul, zero_mul, add_zero]
              exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
            have hbsc : (qExpF sc s0c s1c z).re * s0c.toReal = sc.toReal := by
              rw [qExpF_re, if_neg hsctop, hz]
              simp only [sub_zero, one_mul, zero_mul, add_zero]
              rw [invR_eq_inv_toReal]
              have hne : s0c.toReal ≠ 0 := ne_of_gt (toReal_pos_of_one_le hs0c1 hs0ctop)
              field_simp
            exact classFun_ellNorm_le_classNorm (qc := qc) (q0c := q0c) (q1c := q1c)
              (sx := s0c) H hsc1 hsctop hs0c1 hs0ctop c hQ1 hB0 hbsc
      rw [OMA.S_mo_364687.mixedNorm, if_pos hq0ctop]
      refine essSup_le_of_ae_le 1 ?_
      filter_upwards [hae] with y hy
      obtain ⟨c0, hc0⟩ := hA_cover y
      rw [show (fun j => G z j y) = fun j => classFun H qc q0c q1c sc s0c s1c c0 z j from
        funext fun j => hsingle z j y c0 hc0]
      exact (hpoint c0).trans (by rw [classNorm, ← hconsth c0 y hc0]; exact hy)
    by_cases hq0ctop : q0c = ⊤
    · -- `q0c = ⊤`: on `z.re = 0` the exponent has real part `0`, so the class norms are `≤ 1`
      have hQ0 : (qExpF qc q0c q1c z).re = 0 := by
        rw [qExpF_re, if_neg hqctop, hz, hq0ctop, invR_top]; ring
      have hpoint : ∀ c, OMA.S_mo_364687.ellNorm s0c
          (classFun H qc q0c q1c sc s0c s1c c z ·) ≤ 1 := by
        intro c
        by_cases hsctop : sc = ⊤
        · have hs0ctop : s0c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).1
          have hs1ctop : s1c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).2
          rw [hs0ctop, hsctop, hs1ctop]
          exact classFun_ellNorm_top_one_le_one (qc := qc) (q0c := q0c) (q1c := q1c)
            (s1c := ⊤) H c (by rw [hQ0]) hQ0 (by rw [qExpF_re]; simp)
        · by_cases hs0ctop : s0c = ⊤
          · have hB0 : (qExpF sc ⊤ s1c z).re = 0 := by
              rw [qExpF_re, if_neg hsctop, hz, invR_top]; ring
            rw [hs0ctop]
            exact classFun_ellNorm_top_le_one (qc := qc) (q0c := q0c) (q1c := q1c)
              (sc := sc) (s0c := ⊤) (s1c := s1c) H hsc1 c (by rw [hQ0]) hQ0 hB0
          · have hB0 : 0 ≤ (qExpF sc s0c s1c z).re := by
              rw [qExpF_re, if_neg hsctop, hz]
              simp only [sub_zero, one_mul, zero_mul, add_zero]
              exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
            have hbsc : (qExpF sc s0c s1c z).re * s0c.toReal = sc.toReal := by
              rw [qExpF_re, if_neg hsctop, hz]
              simp only [sub_zero, one_mul, zero_mul, add_zero]
              rw [invR_eq_inv_toReal]
              have hne : s0c.toReal ≠ 0 := ne_of_gt (toReal_pos_of_one_le hs0c1 hs0ctop)
              field_simp
            exact classFun_ellNorm_le_one (qc := qc) (q0c := q0c) (q1c := q1c)
              (s0c := s0c) (s1c := s1c) H hsc1 hsctop hs0c1 hs0ctop c hQ0 hB0 hbsc
      rw [OMA.S_mo_364687.mixedNorm, if_pos hq0ctop]
      refine essSup_le_of_ae_le 1 (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      obtain ⟨c0, hc0⟩ := hA_cover y
      rw [show (fun j => G z j y) = fun j => classFun H qc q0c q1c sc s0c s1c c0 z j from
        funext fun j => hsingle z j y c0 hc0]
      exact hpoint c0
    by_cases hsctop : sc = ⊤
    · have hs0ctop : s0c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).1
      have hs1ctop : s1c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).2
      have hQ : (qExpF qc q0c q1c z).re = qc.toReal * invR q0c := by
        rw [qExpF_re, if_neg hqctop, hz]; ring
      have hQnn : 0 ≤ (qExpF qc q0c q1c z).re := by
        rw [hQ]; exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
      have hB1 : (qExpF ⊤ ⊤ ⊤ z).re = 1 := by rw [qExpF_re]; simp
      have hq0cpos : 0 < q0c.toReal := toReal_pos_of_one_le hq0c1 hq0ctop
      have hQq : (qExpF qc q0c q1c z).re * q0c.toReal = qc.toReal := by
        rw [hQ, invR_eq_inv_toReal]; field_simp
      have hclass : ∀ c, (OMA.S_mo_364687.ellNorm s0c
          (classFun H qc q0c q1c sc s0c s1c c z ·)) ^ q0c.toReal
          ≤ (classNorm sc H c) ^ qc.toReal := by
        intro c
        rw [hs0ctop, hsctop, hs1ctop]
        calc (OMA.S_mo_364687.ellNorm ⊤ (classFun H qc q0c q1c ⊤ ⊤ ⊤ c z ·)) ^ q0c.toReal
            ≤ ((classNorm ⊤ H c) ^ (qExpF qc q0c q1c z).re) ^ q0c.toReal :=
              ENNReal.rpow_le_rpow
                (classFun_ellNorm_top_one_le (qc := qc) (q0c := q0c) (q1c := q1c) (s1c := ⊤)
                  H c hQnn hB1) hq0cpos.le
          _ = (classNorm ⊤ H c) ^ qc.toReal := by
              rw [← ENNReal.rpow_mul, hQq]
      exact dual_endpoint_aux (w := fun c z' j => classFun H qc q0c q1c sc s0c s1c c z' j)
        (qxc := q0c) (sxc := s0c)
        ν A H hA_meas hA_union hA_disj hconsth hsingle hq0ctop hclass
        (by simpa only [] using hAle hqctop)
    by_cases hs0ctop : s0c = ⊤
    · have hQ : (qExpF qc q0c q1c z).re = qc.toReal * invR q0c := by
        rw [qExpF_re, if_neg hqctop, hz]; ring
      have hQnn : 0 ≤ (qExpF qc q0c q1c z).re := by
        rw [hQ]; exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
      have hB0 : (qExpF sc ⊤ s1c z).re = 0 := by
        rw [qExpF_re, if_neg hsctop, hz, invR_top]; ring
      have hq0cpos : 0 < q0c.toReal := toReal_pos_of_one_le hq0c1 hq0ctop
      have hQq : (qExpF qc q0c q1c z).re * q0c.toReal = qc.toReal := by
        rw [hQ, invR_eq_inv_toReal]; field_simp
      have hclass : ∀ c, (OMA.S_mo_364687.ellNorm s0c
          (classFun H qc q0c q1c sc s0c s1c c z ·)) ^ q0c.toReal
          ≤ (classNorm sc H c) ^ qc.toReal := by
        intro c
        rw [hs0ctop]
        calc (OMA.S_mo_364687.ellNorm ⊤ (classFun H qc q0c q1c sc ⊤ s1c c z ·)) ^ q0c.toReal
            ≤ ((classNorm sc H c) ^ (qExpF qc q0c q1c z).re) ^ q0c.toReal :=
              ENNReal.rpow_le_rpow
                (classFun_ellNorm_top_zero_le (qc := qc) (q0c := q0c) (q1c := q1c) (sc := sc)
                  (s1c := s1c) H hsc1 c hQnn hB0) hq0cpos.le
          _ = (classNorm sc H c) ^ qc.toReal := by
              rw [← ENNReal.rpow_mul, hQq]
      exact dual_endpoint_aux (w := fun c z' j => classFun H qc q0c q1c sc s0c s1c c z' j)
        (qxc := q0c) (sxc := s0c)
        ν A H hA_meas hA_union hA_disj hconsth hsingle hq0ctop hclass
        (by simpa only [] using hAle hqctop)
    have hQ : (qExpF qc q0c q1c z).re = qc.toReal * invR q0c := by
      rw [qExpF_re, if_neg hqctop, hz]; ring
    have hB : (qExpF sc s0c s1c z).re = sc.toReal * invR s0c := by
      rw [qExpF_re, if_neg hsctop, hz]; ring
    exact dual_endpoint_aux ν A H (fun c z' j => classFun H qc q0c q1c sc s0c s1c c z' j)
      hA_meas hA_union hA_disj hconsth hsingle
      (qxc := q0c) (sxc := s0c) hq0ctop
      (fun c => classFun_ellNorm_pow_le (qc := qc) (q0c := q0c) (q1c := q1c) (sc := sc)
        (s0c := s0c) (s1c := s1c) (qx := q0c) (sx := s0c) H hqc1 hq0c1 hsc1 hs0c1
        hs0ctop hqctop hq0ctop hsctop c hQ hB)
      (by simpa only [] using hAle hqctop)
  · -- endpoint at `z.re = 1`
    intro z hz
    by_cases hqctop : qc = ⊤
    · -- `qc = ⊤` (= `q = 1`): then `q0c = q1c = ⊤`, and the target is an `essSup`
      obtain ⟨hq0ctop, hq1ctop⟩ := (interp_eq_top_iff hθ0 hθ1 hqc).mp hqctop
      have hQ1 : (qExpF qc q0c q1c z).re = 1 := by
        rw [qExpF_re, if_pos hqctop]
      have hh : essSup (fun y => OMA.S_mo_364687.ellNorm sc (fun j => h j y)) ν ≤ 1 := by
        have h1 := hnorm
        rw [OMA.S_mo_364687.mixedNorm, if_pos hqctop] at h1
        exact h1
      have hae : ∀ᵐ y ∂ν, OMA.S_mo_364687.ellNorm sc (fun j => h j y) ≤ 1 :=
        ae_le_of_essSup_le ENNReal.one_ne_top hh
      have hpoint : ∀ c, OMA.S_mo_364687.ellNorm s1c
          (classFun H qc q0c q1c sc s0c s1c c z ·) ≤ classNorm sc H c := by
        intro c
        by_cases hsctop : sc = ⊤
        · have hs0ctop : s0c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).1
          have hs1ctop : s1c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).2
          rw [hs1ctop, hsctop, hs0ctop]
          refine (classFun_ellNorm_top_one_le (qc := qc) (q0c := q0c) (q1c := q1c)
            (s1c := ⊤) H c (by rw [hQ1]; norm_num) (by rw [qExpF_re]; simp)).trans ?_
          rw [hQ1, ENNReal.rpow_one]
        · by_cases hs1ctop : s1c = ⊤
          · have hB0 : (qExpF sc s0c ⊤ z).re = 0 := by
              rw [qExpF_re, if_neg hsctop, hz, invR_top]; ring
            rw [hs1ctop]
            refine (classFun_ellNorm_top_zero_le (qc := qc) (q0c := q0c) (q1c := q1c)
              (sc := sc) (s0c := s0c) (s1c := ⊤) H hsc1 c
              (by rw [hQ1]; norm_num) hB0).trans ?_
            rw [hQ1, ENNReal.rpow_one]
          · have hB0 : 0 ≤ (qExpF sc s0c s1c z).re := by
              rw [qExpF_re, if_neg hsctop, hz]
              simp only [sub_self, zero_mul, zero_add, one_mul]
              exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
            have hbsc : (qExpF sc s0c s1c z).re * s1c.toReal = sc.toReal := by
              rw [qExpF_re, if_neg hsctop, hz]
              simp only [sub_self, zero_mul, zero_add, one_mul]
              rw [invR_eq_inv_toReal]
              have hne : s1c.toReal ≠ 0 := ne_of_gt (toReal_pos_of_one_le hs1c1 hs1ctop)
              field_simp
            exact classFun_ellNorm_le_classNorm (qc := qc) (q0c := q0c) (q1c := q1c)
              (sx := s1c) H hsc1 hsctop hs1c1 hs1ctop c hQ1 hB0 hbsc
      rw [OMA.S_mo_364687.mixedNorm, if_pos hq1ctop]
      refine essSup_le_of_ae_le 1 ?_
      filter_upwards [hae] with y hy
      obtain ⟨c0, hc0⟩ := hA_cover y
      rw [show (fun j => G z j y) = fun j => classFun H qc q0c q1c sc s0c s1c c0 z j from
        funext fun j => hsingle z j y c0 hc0]
      exact (hpoint c0).trans (by rw [classNorm, ← hconsth c0 y hc0]; exact hy)
    by_cases hq1ctop : q1c = ⊤
    · -- `q1c = ⊤`: on `z.re = 1` the exponent has real part `0`, so the class norms are `≤ 1`
      have hQ0 : (qExpF qc q0c q1c z).re = 0 := by
        rw [qExpF_re, if_neg hqctop, hz, hq1ctop, invR_top]; ring
      have hpoint : ∀ c, OMA.S_mo_364687.ellNorm s1c
          (classFun H qc q0c q1c sc s0c s1c c z ·) ≤ 1 := by
        intro c
        by_cases hsctop : sc = ⊤
        · have hs0ctop : s0c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).1
          have hs1ctop : s1c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).2
          rw [hs1ctop, hsctop, hs0ctop]
          exact classFun_ellNorm_top_one_le_one (qc := qc) (q0c := q0c) (q1c := q1c)
            (s1c := ⊤) H c (by rw [hQ0]) hQ0 (by rw [qExpF_re]; simp)
        · by_cases hs1ctop : s1c = ⊤
          · have hB0 : (qExpF sc s0c ⊤ z).re = 0 := by
              rw [qExpF_re, if_neg hsctop, hz, invR_top]; ring
            rw [hs1ctop]
            exact classFun_ellNorm_top_le_one (qc := qc) (q0c := q0c) (q1c := q1c)
              (sc := sc) (s0c := s0c) (s1c := ⊤) H hsc1 c (by rw [hQ0]) hQ0 hB0
          · have hB0 : 0 ≤ (qExpF sc s0c s1c z).re := by
              rw [qExpF_re, if_neg hsctop, hz]
              simp only [sub_self, zero_mul, zero_add, one_mul]
              exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
            have hbsc : (qExpF sc s0c s1c z).re * s1c.toReal = sc.toReal := by
              rw [qExpF_re, if_neg hsctop, hz]
              simp only [sub_self, zero_mul, zero_add, one_mul]
              rw [invR_eq_inv_toReal]
              have hne : s1c.toReal ≠ 0 := ne_of_gt (toReal_pos_of_one_le hs1c1 hs1ctop)
              field_simp
            exact classFun_ellNorm_le_one (qc := qc) (q0c := q0c) (q1c := q1c)
              (sx := s1c) H hsc1 hsctop hs1c1 hs1ctop c hQ0 hB0 hbsc
      rw [OMA.S_mo_364687.mixedNorm, if_pos hq1ctop]
      refine essSup_le_of_ae_le 1 (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      obtain ⟨c0, hc0⟩ := hA_cover y
      rw [show (fun j => G z j y) = fun j => classFun H qc q0c q1c sc s0c s1c c0 z j from
        funext fun j => hsingle z j y c0 hc0]
      exact hpoint c0
    by_cases hsctop : sc = ⊤
    · have hs0ctop : s0c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).1
      have hs1ctop : s1c = ⊤ := ((interp_eq_top_iff hθ0 hθ1 hsc).mp hsctop).2
      have hQ : (qExpF qc q0c q1c z).re = qc.toReal * invR q1c := by
        rw [qExpF_re, if_neg hqctop, hz]; ring
      have hQnn : 0 ≤ (qExpF qc q0c q1c z).re := by
        rw [hQ]; exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
      have hB1 : (qExpF ⊤ ⊤ ⊤ z).re = 1 := by rw [qExpF_re]; simp
      have hq1cpos : 0 < q1c.toReal := toReal_pos_of_one_le hq1c1 hq1ctop
      have hQq : (qExpF qc q0c q1c z).re * q1c.toReal = qc.toReal := by
        rw [hQ, invR_eq_inv_toReal]; field_simp
      have hclass : ∀ c, (OMA.S_mo_364687.ellNorm s1c
          (classFun H qc q0c q1c sc s0c s1c c z ·)) ^ q1c.toReal
          ≤ (classNorm sc H c) ^ qc.toReal := by
        intro c
        rw [hs1ctop, hsctop, hs0ctop]
        calc (OMA.S_mo_364687.ellNorm ⊤ (classFun H qc q0c q1c ⊤ ⊤ ⊤ c z ·)) ^ q1c.toReal
            ≤ ((classNorm ⊤ H c) ^ (qExpF qc q0c q1c z).re) ^ q1c.toReal :=
              ENNReal.rpow_le_rpow
                (classFun_ellNorm_top_one_le (qc := qc) (q0c := q0c) (q1c := q1c) (s1c := ⊤)
                  H c hQnn hB1) hq1cpos.le
          _ = (classNorm ⊤ H c) ^ qc.toReal := by
              rw [← ENNReal.rpow_mul, hQq]
      exact dual_endpoint_aux (w := fun c z' j => classFun H qc q0c q1c sc s0c s1c c z' j)
        (qxc := q1c) (sxc := s1c)
        ν A H hA_meas hA_union hA_disj hconsth hsingle hq1ctop hclass
        (by simpa only [] using hAle hqctop)
    by_cases hs1ctop : s1c = ⊤
    · have hQ : (qExpF qc q0c q1c z).re = qc.toReal * invR q1c := by
        rw [qExpF_re, if_neg hqctop, hz]; ring
      have hQnn : 0 ≤ (qExpF qc q0c q1c z).re := by
        rw [hQ]; exact mul_nonneg ENNReal.toReal_nonneg (invR_nonneg _)
      have hB0 : (qExpF sc s0c ⊤ z).re = 0 := by
        rw [qExpF_re, if_neg hsctop, hz, invR_top]; ring
      have hq1cpos : 0 < q1c.toReal := toReal_pos_of_one_le hq1c1 hq1ctop
      have hQq : (qExpF qc q0c q1c z).re * q1c.toReal = qc.toReal := by
        rw [hQ, invR_eq_inv_toReal]; field_simp
      have hclass : ∀ c, (OMA.S_mo_364687.ellNorm s1c
          (classFun H qc q0c q1c sc s0c s1c c z ·)) ^ q1c.toReal
          ≤ (classNorm sc H c) ^ qc.toReal := by
        intro c
        rw [hs1ctop]
        calc (OMA.S_mo_364687.ellNorm ⊤ (classFun H qc q0c q1c sc s0c ⊤ c z ·)) ^ q1c.toReal
            ≤ ((classNorm sc H c) ^ (qExpF qc q0c q1c z).re) ^ q1c.toReal :=
              ENNReal.rpow_le_rpow
                (classFun_ellNorm_top_zero_le (qc := qc) (q0c := q0c) (q1c := q1c) (sc := sc)
                  (s1c := ⊤) H hsc1 c hQnn hB0) hq1cpos.le
          _ = (classNorm sc H c) ^ qc.toReal := by
              rw [← ENNReal.rpow_mul, hQq]
      exact dual_endpoint_aux (w := fun c z' j => classFun H qc q0c q1c sc s0c s1c c z' j)
        (qxc := q1c) (sxc := s1c)
        ν A H hA_meas hA_union hA_disj hconsth hsingle hq1ctop hclass
        (by simpa only [] using hAle hqctop)
    have hQ : (qExpF qc q0c q1c z).re = qc.toReal * invR q1c := by
      rw [qExpF_re, if_neg hqctop, hz]; ring
    have hB : (qExpF sc s0c s1c z).re = sc.toReal * invR s1c := by
      rw [qExpF_re, if_neg hsctop, hz]; ring
    exact dual_endpoint_aux ν A H (fun c z' j => classFun H qc q0c q1c sc s0c s1c c z' j)
      hA_meas hA_union hA_disj hconsth hsingle
      (qxc := q1c) (sxc := s1c) hq1ctop
      (fun c => classFun_ellNorm_pow_le (qc := qc) (q0c := q0c) (q1c := q1c) (sc := sc)
        (s0c := s0c) (s1c := s1c) (qx := q1c) (sx := s1c) H hqc1 hq1c1 hsc1 hs1c1
        hs1ctop hqctop hq1ctop hsctop c hQ hB)
      (by simpa only [] using hAle hqctop)

/-! ### Section 7a: Pointwise Hahn–Banach dual witness for the structured input -/

/-- Pointwise Hahn–Banach dual witness: for the sublinear operator `M` and a measurable partition
`E`, and a structured vector `v₀`, there is a measurable family `lam y : Fin m → ℂ` with
`‖∑ a, c a * lam y a‖ ≤ ‖M (∑ a, c a · 1_{E a}) y‖` for every `c`, and achieving the norm at `v₀`. -/
private lemma sublinear_dual_witness {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : ℕ} (M : (X → ℂ) → (Y → ℂ)) (hM : OMA.S_mo_364687.IsSublinear M)
    (E : Fin m → Set X) (hEm : ∀ a, MeasurableSet (E a)) (v₀ : Fin m → ℂ) :
    ∃ lam : Y → Fin m → ℂ,
      (∀ a, Measurable (fun y => lam y a)) ∧
      (∀ y (c : Fin m → ℂ), ‖∑ a, c a * lam y a‖ ≤
        ‖M (fun x => ∑ a, c a * (E a).indicator (1 : X → ℂ) x) y‖) ∧
      (∀ y, ∑ a, v₀ a * lam y a =
        (‖M (fun x => ∑ a, v₀ a * (E a).indicator (1 : X → ℂ) x) y‖ : ℂ)) := by
  classical
  let F : (Fin m → ℂ) → X → ℂ := fun c x => ∑ a, c a * (E a).indicator (1 : X → ℂ) x
  have hF_meas : ∀ c, Measurable (F c) := by
    intro c
    exact Finset.measurable_sum _ fun a _ =>
      measurable_const.mul (measurable_const.indicator (hEm a))
  let p : Y → (Fin m → ℂ) → ℝ := fun y c => ‖M (F c) y‖
  have hp_add : ∀ y u v, p y (u + v) ≤ p y u + p y v := by
    intro y u v
    have hF : F (u + v) = F u + F v := by
      funext x
      simp only [F, Pi.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [p, hF]
    exact hM.1 (F u) (F v) y
  have hp_smul : ∀ y (α : ℂ) u, p y (α • u) = ‖α‖ * p y u := by
    intro y α u
    have hF : F (α • u) = fun x => α * F u x := by
      funext x
      simp only [F, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    simp only [p, hF]
    exact hM.2.1 α (F u) y
  have hp_meas : ∀ u, Measurable (fun y => p y u) := fun u =>
    (hM.2.2 (F u) (hF_meas u)).norm
  obtain ⟨lam, hlam_meas, hlam_le, hlam_v0⟩ :=
    measurable_complex_hahn_banach p hp_add hp_smul hp_meas v₀
  exact ⟨lam, hlam_meas, by simpa only [p, F] using hlam_le, by simpa only [p, F] using hlam_v0⟩

/-- The single-slot indicator has finite mixed norm. -/
private lemma mixedNorm_single_indicator_lt_top {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) {E : Set X} (hE : MeasurableSet E)
    (hEfin : μ E < ⊤) :
    OMA.S_mo_364687.mixedNorm μ p r
      (fun k x => if k = 0 then (E.indicator (1 : X → ℂ)) x else 0) < ⊤ := by
  classical
  have hell : ∀ x, OMA.S_mo_364687.ellNorm r
      (fun k => if k = 0 then (E.indicator (1 : X → ℂ)) x else 0) = (E.indicator (1 : X → ℝ≥0∞)) x := by
    intro x
    rw [ellNorm_single hr]
    by_cases hx : x ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [OMA.S_mo_364687.mixedNorm]
  split_ifs with hptop
  · refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
    refine essSup_le_of_ae_le 1 (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hell x]
    by_cases hx : x ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  · have hppos : 0 < p.toReal := toReal_pos_of_one_le hp hptop
    simp_rw [hell]
    have hbase : ∫⁻ x, (E.indicator (1 : X → ℝ≥0∞)) x ^ p.toReal ∂μ = μ E := by
      rw [show (fun x => (E.indicator (1 : X → ℝ≥0∞)) x ^ p.toReal) = E.indicator (1 : X → ℝ≥0∞) from by
        funext x
        by_cases hx : x ∈ E
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hppos]]
      rw [lintegral_indicator hE]; simp only [Pi.one_apply]
      rw [setLIntegral_const, one_mul]
    rw [hbase]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hEfin.ne

/-- The coordinate bound from the pointwise Hahn–Banach witness: choosing the unit vector at `a` in
`hlam_le` gives `‖lam y a‖ ≤ ‖M 1_{E a} y‖`. -/
private lemma sublinear_dual_component {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : ℕ} (M : (X → ℂ) → (Y → ℂ)) (E : Fin m → Set X)
    {lam : Y → Fin m → ℂ}
    (hlam_le : ∀ (y : Y) (c : Fin m → ℂ),
      ‖∑ a, c a * lam y a‖ ≤ ‖M (fun x => ∑ a, c a * (E a).indicator (1 : X → ℂ) x) y‖)
    (y : Y) (a : Fin m) :
    ‖lam y a‖ ≤ ‖M ((E a).indicator (1 : X → ℂ)) y‖ := by
  have hsum : (∑ a', (if a' = a then (1 : ℂ) else 0) * lam y a') = lam y a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hfun : (fun x => ∑ a', (if a' = a then (1 : ℂ) else 0) * (E a').indicator (1 : X → ℂ) x)
      = (E a).indicator (1 : X → ℂ) := by
    funext x
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  calc ‖lam y a‖ = ‖∑ a', (if a' = a then (1 : ℂ) else 0) * lam y a'‖ := by rw [hsum]
    _ ≤ ‖M (fun x => ∑ a', (if a' = a then (1 : ℂ) else 0) * (E a').indicator (1 : X → ℂ) x) y‖ :=
        hlam_le y _
    _ = ‖M ((E a).indicator (1 : X → ℂ)) y‖ := by rw [hfun]

/-- If `‖f y‖ ≤ g y` with `g` finite, measurable, and with finite integral on `A`, then `f` is
integrable on `A`. -/
private lemma integrableOn_of_enorm_le {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {A : Set Y} {f : Y → ℂ} (hf : Measurable f)
    {g : Y → ℝ≥0∞} (hg : Measurable g) (hgtop : ∀ y, g y ≠ ⊤)
    (hle : ∀ y, ‖f y‖ₑ ≤ g y) (hint : ∫⁻ y in A, g y ∂ν < ⊤) :
    IntegrableOn f A ν := by
  have hint' : ∫⁻ y, g y ∂(ν.restrict A) < ⊤ := hint
  have hIntG : Integrable (fun y => (g y).toReal) (ν.restrict A) :=
    integrable_toReal_of_lintegral_ne_top hg.aemeasurable (ne_of_lt hint')
  refine hIntG.mono' hf.aestronglyMeasurable ?_
  filter_upwards with y
  have h := hle y
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (hgtop y)).mp h

/-- The single-slot indicator is a finite simple sequence. -/
private lemma isFiniteSimpleSeq_single_indicator {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {E : Set X} (hE : MeasurableSet E) (hEfin : μ E < ⊤) :
    OMA.S_mo_364687.IsFiniteSimpleSeq μ
      (fun k x => if k = 0 then (E.indicator (1 : X → ℂ)) x else 0) := by
  constructor
  · refine ⟨1, fun k hk => ?_⟩
    ext x
    simp only [if_neg (show k ≠ 0 by omega)]
    rfl
  · intro k
    by_cases hk : k = 0
    · have hfun : (fun x => if k = 0 then (E.indicator (1 : X → ℂ)) x else 0)
          = (E.indicator (1 : X → ℂ)) := by
        funext x; rw [if_pos hk]
      simp only [hfun]
      refine ⟨measurable_const.indicator hE, ?_, ?_⟩
      · refine Set.Finite.subset ((Set.finite_singleton (1 : ℂ)).insert 0) ?_
        rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx]; simp
        · rw [Set.indicator_of_notMem hx]; simp
      · refine lt_of_le_of_lt (measure_mono ?_) hEfin
        intro x hx
        simp only [Function.mem_support] at hx
        by_contra h
        exact hx (Set.indicator_of_notMem h (1 : X → ℂ))
    · have hfun : (fun x => if k = 0 then (E.indicator (1 : X → ℂ)) x else 0)
          = (fun _ => 0) := by
        funext x; rw [if_neg hk]
      simp only [hfun]
      exact ⟨measurable_const, Set.Finite.subset (Set.finite_singleton (0 : ℂ))
        (by rintro _ ⟨x, rfl⟩; rfl), by simp⟩

/-! ### Section 7a: local integrability of a coordinate of an `L^q(ℓ^s)` sequence -/

/-- On a finite-measure set, a single coordinate of an `L^q(ν; ℓ^s)` sequence is integrable. This is
the finiteness input for the Bochner integral `Λ_{c,j,a} = ∫_{A c} λ_{j,y,a}`. -/
private lemma lintegral_indicator_enorm_lt_top {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s)
    {g : ℕ → Y → ℂ} (hg : ∀ j, Measurable (g j))
    (hfin : OMA.S_mo_364687.mixedNorm ν q s g < ⊤) (j : ℕ)
    {A : Set Y} (hA : MeasurableSet A) (hAfin : ν A < ⊤) :
    ∫⁻ y in A, ‖g j y‖ₑ ∂ν < ⊤ := by
  classical
  have hEl : Measurable (fun y => OMA.S_mo_364687.ellNorm s (fun k => g k y)) := ellNorm_measurable hg
  have hstep1 : ∫⁻ y in A, ‖g j y‖ₑ ∂ν
      ≤ ∫⁻ y in A, OMA.S_mo_364687.ellNorm s (fun k => g k y) ∂ν :=
    lintegral_mono fun y => enorm_le_ellNorm hs (fun k => g k y) j
  have hstep2 : ∫⁻ y in A, OMA.S_mo_364687.ellNorm s (fun k => g k y) ∂ν
      = ∫⁻ y, OMA.S_mo_364687.ellNorm s (fun k => g k y) * (A.indicator (1 : Y → ℝ≥0∞)) y ∂ν := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
  have hholder := lintegral_mul_le_scalar ν hq hEl (measurable_const.indicator hA)
    (F := fun y => OMA.S_mo_364687.ellNorm s (fun k => g k y))
    (G := (A.indicator (1 : Y → ℝ≥0∞)))
  have hfirst : (if q = ⊤ then essSup (fun y => OMA.S_mo_364687.ellNorm s (fun k => g k y)) ν
      else (∫⁻ y, (OMA.S_mo_364687.ellNorm s (fun k => g k y)) ^ q.toReal ∂ν) ^ (1 / q.toReal))
      = OMA.S_mo_364687.mixedNorm ν q s g := by
    rw [OMA.S_mo_364687.mixedNorm]
  have hsecond_lt : (if conjExp q = ⊤ then essSup (A.indicator (1 : Y → ℝ≥0∞)) ν
      else (∫⁻ y, (A.indicator (1 : Y → ℝ≥0∞)) y ^ (conjExp q).toReal ∂ν) ^
        (1 / (conjExp q).toReal)) < ⊤ := by
    by_cases hc : conjExp q = ⊤
    · rw [if_pos hc]
      refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
      refine essSup_le_of_ae_le 1 (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ A <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
    · rw [if_neg hc]
      have hcpos : 0 < (conjExp q).toReal := toReal_pos_of_one_le (one_le_conjExp q) hc
      have hbase : ∫⁻ y, (A.indicator (1 : Y → ℝ≥0∞)) y ^ (conjExp q).toReal ∂ν = ν A := by
        rw [show (fun y => (A.indicator (1 : Y → ℝ≥0∞)) y ^ (conjExp q).toReal)
            = A.indicator (1 : Y → ℝ≥0∞) from by
          funext y
          by_cases hy : y ∈ A
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hcpos]]
        rw [lintegral_indicator hA]
        simp only [Pi.one_apply]
        rw [setLIntegral_const, one_mul]
      rw [hbase]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hAfin.ne
  calc ∫⁻ y in A, ‖g j y‖ₑ ∂ν
      ≤ ∫⁻ y, OMA.S_mo_364687.ellNorm s (fun k => g k y) * (A.indicator (1 : Y → ℝ≥0∞)) y ∂ν :=
        hstep1.trans (le_of_eq hstep2)
    _ ≤ _ := hholder
    _ = OMA.S_mo_364687.mixedNorm ν q s g *
          (if conjExp q = ⊤ then essSup (A.indicator (1 : Y → ℝ≥0∞)) ν
            else (∫⁻ y, (A.indicator (1 : Y → ℝ≥0∞)) y ^ (conjExp q).toReal ∂ν) ^
              (1 / (conjExp q).toReal)) := by rw [hfirst]
    _ < ⊤ := ENNReal.mul_lt_top hfin hsecond_lt

/-- The `M`-image of the single-slot indicator has finite local integral on any finite-measure set,
by feeding it to the endpoint hypothesis `hM₀`. -/
private lemma lintegral_indicator_M_single_lt_top {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    {p₀ q₀ r₀ s₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀) (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀)
    {A₀ : ℝ} (M : (X → ℂ) → (Y → ℂ)) (hM : OMA.S_mo_364687.IsSublinear M)
    (hM₀ : ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤
        ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ f)
    {m : ℕ} (E : Fin m → Set X) (hEm : ∀ a, MeasurableSet (E a))
    (hEfin : ∀ a, μ (E a) < ⊤) (a : Fin m) {A : Set Y} (hA : MeasurableSet A)
    (hAfin : ν A < ⊤) :
    ∫⁻ y in A, ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ ∂ν < ⊤ := by
  set f : ℕ → X → ℂ := fun k x => if k = 0 then (E a).indicator (1 : X → ℂ) x else 0 with hfdef
  have hfss : OMA.S_mo_364687.IsFiniteSimpleSeq μ f :=
    isFiniteSimpleSeq_single_indicator μ (hEm a) (hEfin a)
  have hfinμ : OMA.S_mo_364687.mixedNorm μ p₀ r₀ f < ⊤ :=
    mixedNorm_single_indicator_lt_top μ hp₀ hr₀ (hEm a) (hEfin a)
  have hfinν : OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (f j)) < ⊤ :=
    lt_of_le_of_lt (hM₀ f hfss) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinμ)
  have hg : ∀ j, Measurable (fun y => M (f j) y) := fun j => hM.2.2 (f j) (hfss.2 j).1
  have h0 := lintegral_indicator_enorm_lt_top ν hq₀ hs₀ (g := fun j => M (f j)) hg hfinν 0 hA hAfin
  have hf0 : f 0 = (E a).indicator (1 : X → ℂ) := by funext x; simp [f]
  simpa only [hf0] using h0

/-- Each coordinate `y ↦ lam y a` of the Hahn--Banach witness is integrable on a finite-measure set,
because it is dominated by the (locally integrable) image of a single indicator. -/
private lemma integrableOn_lam_component {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    {p₀ q₀ r₀ s₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀) (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀)
    {A₀ : ℝ} (M : (X → ℂ) → (Y → ℂ)) (hM : OMA.S_mo_364687.IsSublinear M)
    (hM₀ : ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤
        ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ f)
    {m : ℕ} (E : Fin m → Set X) (hEm : ∀ a, MeasurableSet (E a))
    (hEfin : ∀ a, μ (E a) < ⊤)
    {lam : Y → Fin m → ℂ} (hlam_meas : ∀ a, Measurable (fun y => lam y a))
    (hlam_le : ∀ (y : Y) (c : Fin m → ℂ),
      ‖∑ a, c a * lam y a‖ ≤
        ‖M (fun x => ∑ a, c a * (E a).indicator (1 : X → ℂ) x) y‖)
    (a : Fin m) {A : Set Y} (hA : MeasurableSet A) (hAfin : ν A < ⊤) :
    IntegrableOn (fun y => lam y a) A ν := by
  refine integrableOn_of_enorm_le ν (hlam_meas a)
    (g := fun y => ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ)
    (hM.2.2 _ (measurable_const.indicator (hEm a))).enorm
    (fun y => enorm_ne_top) ?_ ?_
  · intro y
    have h := sublinear_dual_component M E hlam_le y a
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h
  · exact lintegral_indicator_M_single_lt_top μ ν hp₀ hq₀ hr₀ hs₀ M hM hM₀ E hEm hEfin a hA hAfin

/-- Subadditivity and homogeneity of `M` on a finite linear combination of indicators. -/
private lemma sublinear_image_sum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : ℕ} (M : (X → ℂ) → (Y → ℂ)) (hM : OMA.S_mo_364687.IsSublinear M)
    (u : Fin m → ℂ) (E : Fin m → Set X) (y : Y) :
    ‖M (fun x => ∑ a, u a * (E a).indicator (1 : X → ℂ) x) y‖ ≤
      ∑ a, ‖u a‖ * ‖M ((E a).indicator (1 : X → ℂ)) y‖ := by
  classical
  have key : ∀ S : Finset (Fin m),
      ‖M (fun x => ∑ a ∈ S, u a * (E a).indicator (1 : X → ℂ) x) y‖
        ≤ ∑ a ∈ S, ‖u a‖ * ‖M ((E a).indicator (1 : X → ℂ)) y‖ := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have h0 : (fun x => ∑ a ∈ (∅ : Finset (Fin m)), u a * (E a).indicator (1 : X → ℂ) x)
          = (0 : X → ℂ) := by funext x; simp
      rw [h0, sublinear_map_zero hM]
      simp
    | insert a S ha ih =>
      have hsplit : (fun x => ∑ b ∈ insert a S, u b * (E b).indicator (1 : X → ℂ) x)
          = (fun x => u a * (E a).indicator (1 : X → ℂ) x)
            + (fun x => ∑ b ∈ S, u b * (E b).indicator (1 : X → ℂ) x) := by
        funext x
        simp only [Finset.sum_insert ha, Pi.add_apply]
      rw [hsplit]
      refine (hM.1 _ _ y).trans ?_
      rw [hM.2.1 (u a) ((E a).indicator (1 : X → ℂ)) y, Finset.sum_insert ha]
      exact add_le_add le_rfl ih
  simpa using key Finset.univ


private lemma part1_dual_step {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
    {p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s : ℝ≥0∞} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀) (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀) (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁)
    (hp : OMA.S_mo_364687.IsInterpExp θ p₀ p₁ p) (hq : OMA.S_mo_364687.IsInterpExp θ q₀ q₁ q)
    (hr : OMA.S_mo_364687.IsInterpExp θ r₀ r₁ r) (hs : OMA.S_mo_364687.IsInterpExp θ s₀ s₁ s)
    (A₀ A₁ : ℝ) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (M : (X → ℂ) → (Y → ℂ)) (hM : OMA.S_mo_364687.IsSublinear M)
    (hM₀ : ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤
        ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ f)
    (hM₁ : ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (f j)) ≤
        ENNReal.ofReal A₁ * OMA.S_mo_364687.mixedNorm μ p₁ r₁ f)
    {N m : ℕ} (E : Fin m → Set X) (c : ℕ → Fin m → ℂ)
    (hEm : ∀ a, MeasurableSet (E a)) (hEpos : ∀ a, 0 < μ (E a)) (hEfin : ∀ a, μ (E a) < ⊤)
    (hEdisj : Pairwise (fun a b => Disjoint (E a) (E b)))
    (hcN : ∀ j, N ≤ j → ∀ a, c j a = 0)
    (hnormfc : OMA.S_mo_364687.mixedNorm μ p r
      (fun j x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x) ≤ 1)
    {h : ℕ → Y → ℂ} (hh : OMA.S_mo_364687.IsFiniteSimpleSeq ν h)
    (hhN : ∀ j, N ≤ j → h j = 0) (hre : ∀ j y, (h j y).im = 0 ∧ 0 ≤ (h j y).re)
    (hnormh : OMA.S_mo_364687.mixedNorm ν (conjExp q) (conjExp s) h ≤ 1) :
    ∫⁻ y, (∑ j ∈ Finset.range N,
        ‖M (fun x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x) y‖ₑ * ‖h j y‖ₑ) ∂ν
      ≤ ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) := by
  classical
  rcases isEmpty_or_nonempty Y with hempty | hne
  · have _h : IsEmpty Y := hempty
    have hν0 : ν = 0 := Subsingleton.elim _ _
    rw [hν0]
    simp
  obtain ⟨K, A, Hh, hA_meas, hA_union, hA_disj, hA_const, hH_nonneg, hA_fin⟩ :=
    finite_simple_lattice ν hhN (fun j => (hh.2 j).1) (fun j => (hh.2 j).2.1) hre
      (fun j => (hh.2 j).2.2)
  obtain ⟨cz, hczN, hczdiff, hczbdd, hczθ, hcznorm0, hcznorm1⟩ :=
    analytic_family_properties μ hθ0 hθ1 hp₀ hp₁ hr₀ hr₁ hp hr E c hEm hEpos hEfin hEdisj hcN
      hnormfc
  obtain ⟨G, hGmeas, hGθ, hGdiff, hGconst, hGbdd, hGnorm0, hGnorm1⟩ :=
    dual_family_endpoint ν hθ0 hθ1 hq₀ hq₁ hs₀ hs₁ hq hs hhN hA_meas hA_union hA_disj
      hA_const hnormh
  choose lam hlam_meas hlam_le hlam_v0 using fun j => sublinear_dual_witness M hM E hEm (c j)
  let Fz : ℂ → ℕ → X → ℂ := fun z j x => ∑ a : Fin m, cz z j a * (E a).indicator (1 : X → ℂ) x
  have hFz_fss : ∀ z, OMA.S_mo_364687.IsFiniteSimpleSeq μ (Fz z) := by
    intro z
    have h1 := isFiniteSimpleSeq_struct (μ := μ) hEm hEfin N (fun j a => cz z j a)
    have h2 : (fun j x => ∑ a : Fin m, cz z j a * (E a).indicator (1 : X → ℂ) x)
        = (fun j x => if j < N then ∑ a : Fin m, cz z j a * (E a).indicator (1 : X → ℂ) x
            else 0) := by
      funext j x
      by_cases hj : j < N
      · rw [if_pos hj]
      · rw [if_neg hj]
        simp [hczN z j (not_lt.mp hj)]
    rw [show Fz z = fun j x => ∑ a : Fin m, cz z j a * (E a).indicator (1 : X → ℂ) x from rfl,
      h2]
    exact h1
  have hFz_meas : ∀ z j, Measurable (Fz z j) := fun z j => (hFz_fss z).2 j |>.1
  have hdom : ∀ (j : ℕ) (y : Y),
      ‖M (Fz (θ : ℂ) j) y‖ₑ ≤
        ∑ a, ‖cz (θ : ℂ) j a‖ₑ * ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ := by
    intro j y
    have h := sublinear_image_sum M hM (fun a => cz (θ : ℂ) j a) E y
    calc ‖M (Fz (θ : ℂ) j) y‖ₑ
        = ENNReal.ofReal ‖M (Fz (θ : ℂ) j) y‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (∑ a, ‖cz (θ : ℂ) j a‖ * ‖M ((E a).indicator (1 : X → ℂ)) y‖) :=
          ENNReal.ofReal_le_ofReal h
      _ = ∑ a, ‖cz (θ : ℂ) j a‖ₑ * ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact Finset.sum_congr rfl fun a _ => by
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  have hTfin : ∀ c : Fin K, (∑ i : Fin N, ∑ a : Fin m,
      (ENNReal.ofReal (Hh c i) * ‖cz (θ : ℂ) i.1 a‖ₑ) *
        ∫⁻ y in A c, ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ ∂ν) < ⊤ := by
    intro c
    refine ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun a _ => ?_
    by_cases hc : ∃ i, Hh c i ≠ 0
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr enorm_ne_top))
        (lintegral_indicator_M_single_lt_top μ ν hp₀ hq₀ hr₀ hs₀ M hM hM₀ E hEm hEfin a
          (hA_meas c) (hA_fin c hc))
    · have hzero : Hh c i = 0 := by by_contra h; exact hc ⟨i, h⟩
      rw [hzero, ENNReal.ofReal_zero, zero_mul, zero_mul]
      exact ENNReal.zero_lt_top
  have hHhe : ∀ (c : Fin K) (i : Fin N), ‖((Hh c i : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (Hh c i) := by
    intro c i
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hH_nonneg c i)]
  have hclass_int : ∀ c : Fin K,
      ∫⁻ y in A c, (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν
        ≤ ∑ i : Fin N, ∑ a : Fin m,
            (ENNReal.ofReal (Hh c i) * ‖cz (θ : ℂ) i.1 a‖ₑ) *
              ∫⁻ y in A c, ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ ∂ν := by
    intro c
    simp only [Finset.sum_range]
    have hmeasA : ∀ i : Fin N, Measurable (fun y => ∑ a : Fin m,
        (ENNReal.ofReal (Hh c i) * ‖cz (θ : ℂ) i.1 a‖ₑ) *
          ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ) := fun i =>
      Finset.measurable_sum _ fun a _ => measurable_const.mul
        (hM.2.2 _ (measurable_const.indicator (hEm a))).enorm
    have step1 : ∫⁻ y in A c, (∑ i : Fin N, ‖M (Fz (θ : ℂ) i.1) y‖ₑ * ‖h i.1 y‖ₑ) ∂ν
        ≤ ∫⁻ y in A c, (∑ i : Fin N, (∑ a, ‖cz (θ : ℂ) i.1 a‖ₑ *
            ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ) * ‖h i.1 y‖ₑ) ∂ν :=
      lintegral_mono fun y => Finset.sum_le_sum fun i _ => mul_le_mul' (hdom i.1 y) le_rfl
    have step2 : (∫⁻ y in A c, (∑ i : Fin N, (∑ a, ‖cz (θ : ℂ) i.1 a‖ₑ *
          ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ) * ‖h i.1 y‖ₑ) ∂ν)
        = ∫⁻ y in A c, (∑ i : Fin N, ∑ a, ‖cz (θ : ℂ) i.1 a‖ₑ *
            ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ * ‖h i.1 y‖ₑ) ∂ν :=
      lintegral_congr fun y => Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
    have step3 : (∫⁻ y in A c, (∑ i : Fin N, ∑ a, ‖cz (θ : ℂ) i.1 a‖ₑ *
          ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ * ‖h i.1 y‖ₑ) ∂ν)
        = ∫⁻ y in A c, (∑ i : Fin N, ∑ a, (ENNReal.ofReal (Hh c i) *
            ‖cz (θ : ℂ) i.1 a‖ₑ) * ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (hA_meas c)] with y hy
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hA_const c y hy i, hHhe c i]
      ring
    have heq : (∫⁻ y in A c, (∑ i : Fin N, ∑ a, (ENNReal.ofReal (Hh c i) *
          ‖cz (θ : ℂ) i.1 a‖ₑ) * ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ) ∂ν)
        = ∑ i : Fin N, ∑ a : Fin m, (ENNReal.ofReal (Hh c i) * ‖cz (θ : ℂ) i.1 a‖ₑ) *
            ∫⁻ y in A c, ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ ∂ν := by
      rw [lintegral_finsetSum (f := fun i y => ∑ a : Fin m, (ENNReal.ofReal (Hh c i) *
          ‖cz (θ : ℂ) i.1 a‖ₑ) * ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ) Finset.univ
        (fun i _ => hmeasA i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_finsetSum (f := fun a y => (ENNReal.ofReal (Hh c i) *
          ‖cz (θ : ℂ) i.1 a‖ₑ) * ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ) Finset.univ
        (fun a _ => measurable_const.mul (hM.2.2 _ (measurable_const.indicator (hEm a))).enorm)]
      exact Finset.sum_congr rfl fun a _ => by
        exact lintegral_const_mul (ENNReal.ofReal (Hh c i) * ‖cz (θ : ℂ) i.1 a‖ₑ)
          (hM.2.2 _ (measurable_const.indicator (hEm a))).enorm
    refine step1.trans ?_
    rw [step2, step3]
    exact le_of_eq heq
  have hIntFinite :
      ∫⁻ y, (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν < ⊤ := by
    have hpart : ∫⁻ y, (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν
        = ∑ c : Fin K, ∫⁻ y in A c,
            (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν := by
      have h1 : ∫⁻ y, (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν
          = ∫⁻ y in ⋃ c, A c,
              (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν := by
        rw [hA_union, Measure.restrict_univ]
      rw [h1, lintegral_iUnion hA_meas hA_disj]
      rw [tsum_fintype]
    rw [hpart]
    exact ENNReal.sum_lt_top.mpr fun c _ => lt_of_le_of_lt (hclass_int c) (hTfin c)
  let yrep : Fin K → Y := fun c => if hc : (A c).Nonempty then hc.choose else hne.some
  have hyrep_mem : ∀ c, (A c).Nonempty → yrep c ∈ A c := by
    intro c hc
    have h1 : yrep c = hc.choose := by
      simp only [yrep]
      exact dif_pos hc
    rw [h1]
    exact hc.choose_spec
  have hyrep_Geq : ∀ c (y : Y), y ∈ A c → ∀ z j, G z j (yrep c) = G z j y := by
    intro c y hy z j
    by_cases hc : (A c).Nonempty
    · exact hGconst z j c (yrep c) y (hyrep_mem c hc) hy
    · exact absurd ⟨y, hy⟩ hc
  let Lam : Fin K → ℕ → Fin m → ℂ := fun c j a =>
    if (∃ i, Hh c i ≠ 0) then ∫ y in A c, lam j y a ∂ν else 0
  have hLam_pos : ∀ c j a, (∃ i, Hh c i ≠ 0) → Lam c j a = ∫ y in A c, lam j y a ∂ν := by
    intro c j a hc
    simp only [Lam]
    rw [if_pos hc]
  have hLam_neg : ∀ c j a, ¬ (∃ i, Hh c i ≠ 0) → Lam c j a = 0 := by
    intro c j a hc
    simp only [Lam]
    rw [if_neg hc]
  have hclass_bound : ∀ z (c : Fin K) (j : ℕ), j < N →
      ‖G z j (yrep c) * ∑ a : Fin m, cz z j a * Lam c j a‖ₑ
        ≤ ∫⁻ y in A c, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ ∂ν := by
    intro z c j hj
    rw [enorm_mul]
    have hLambound : ‖∑ a : Fin m, cz z j a * Lam c j a‖ₑ
        ≤ ∫⁻ y in A c, ‖M (Fz z j) y‖ₑ ∂ν := by
      by_cases hc : ∃ i, Hh c i ≠ 0
      · have hAfin : ν (A c) < ⊤ := hA_fin c hc
        have hint : ∀ a : Fin m, IntegrableOn (fun y => lam j y a) (A c) ν := fun a =>
          integrableOn_lam_component μ ν hp₀ hq₀ hr₀ hs₀ M hM hM₀ E hEm hEfin (hlam_meas j)
            (hlam_le j) a (hA_meas c) hAfin
        have hsum_int : ∫ y in A c, (∑ a : Fin m, cz z j a * lam j y a) ∂ν
            = ∑ a : Fin m, cz z j a * ∫ y in A c, lam j y a ∂ν := by
          rw [integral_finsetSum]
          · exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
          · intro a _; exact (hint a).const_mul _
        have hLamall : (∑ a : Fin m, cz z j a * Lam c j a)
            = ∑ a : Fin m, cz z j a * ∫ y in A c, lam j y a ∂ν :=
          Finset.sum_congr rfl fun a _ => by rw [hLam_pos c j a hc]
        rw [hLamall, ← hsum_int]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        refine lintegral_mono fun y => ?_
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hlam_le j y fun a => cz z j a)
      · have hzero : ∀ a : Fin m, Lam c j a = 0 := fun a => hLam_neg c j a hc
        simp only [hzero, mul_zero, Finset.sum_const_zero, enorm_zero]
        exact zero_le
    calc ‖G z j (yrep c)‖ₑ * ‖∑ a : Fin m, cz z j a * Lam c j a‖ₑ
        ≤ ‖G z j (yrep c)‖ₑ * ∫⁻ y in A c, ‖M (Fz z j) y‖ₑ ∂ν :=
          mul_le_mul' le_rfl hLambound
      _ = ∫⁻ y in A c, ‖G z j (yrep c)‖ₑ * ‖M (Fz z j) y‖ₑ ∂ν :=
          (lintegral_const_mul (‖G z j (yrep c)‖ₑ) (hM.2.2 _ (hFz_meas z j)).enorm).symm
      _ = ∫⁻ y in A c, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (hA_meas c)] with y hy
          rw [hyrep_Geq c y hy]
  have hclass_bound_all : ∀ z (c : Fin K),
      ‖∑ j ∈ Finset.range N, G z j (yrep c) * ∑ a : Fin m, cz z j a * Lam c j a‖ₑ
        ≤ ∫⁻ y in A c, ∑ j ∈ Finset.range N, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ ∂ν := by
    intro z c
    refine (enorm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j hj =>
      hclass_bound z c j (Finset.mem_range.mp hj)).trans ?_
    exact le_of_eq (lintegral_finsetSum (Finset.range N) (fun j _ =>
      (hGmeas z j).enorm.mul (hM.2.2 _ (hFz_meas z j)).enorm)).symm
  let Hz : ℂ → ℂ := fun z =>
    ∑ c : Fin K, ∑ j ∈ Finset.range N, G z j (yrep c) * ∑ a : Fin m, cz z j a * Lam c j a
  have hHz_le_integral : ∀ z, ‖Hz z‖ₑ
      ≤ ∫⁻ y, ∑ j ∈ Finset.range N, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ ∂ν := by
    intro z
    have h1 : ‖Hz z‖ₑ ≤ ∑ c : Fin K, ∫⁻ y in A c,
        ∑ j ∈ Finset.range N, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ ∂ν := by
      refine (enorm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun c _ => hclass_bound_all z c
    have h2 : (∑ c : Fin K, ∫⁻ y in A c,
        ∑ j ∈ Finset.range N, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ ∂ν)
        = ∫⁻ y, ∑ j ∈ Finset.range N, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ ∂ν := by
      rw [show ∫⁻ y, (∑ j ∈ Finset.range N, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ) ∂ν
          = ∫⁻ y in ⋃ c, A c, (∑ j ∈ Finset.range N, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ) ∂ν from by
        rw [hA_union, Measure.restrict_univ]]
      rw [lintegral_iUnion hA_meas hA_disj]
      rw [tsum_fintype]
    rw [h2] at h1
    exact h1
  have hHz_diff : Differentiable ℂ Hz := by
    dsimp only [Hz]
    refine Differentiable.fun_sum (u := Finset.univ) fun c _ => ?_
    refine Differentiable.fun_sum (u := Finset.range N) fun j _ => ?_
    refine Differentiable.mul (hGdiff j (yrep c)) ?_
    refine Differentiable.fun_sum (u := Finset.univ) fun a _ => ?_
    exact (hczdiff j a).mul (differentiable_const (Lam c j a))
  have hHz_bdd : BddAbove ((norm ∘ Hz) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    choose Bg hBg using hGbdd
    choose Bcz hBcz using hczbdd
    refine ⟨∑ c : Fin K, ∑ j ∈ Finset.range N,
      max (Bg j) 0 * ∑ a : Fin m, max (Bcz j a) 0 * ‖Lam c j a‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only [Function.comp, Hz]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ((hBg j z hz (yrep c)).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul (hBcz j a z hz |>.trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
  have hboundary0 : ∀ z, z.re = 0 → ‖Hz z‖ ≤ A₀ := by
    intro z hz
    have h1 : ‖Hz z‖ₑ ≤ OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (Fz z j)) *
        OMA.S_mo_364687.mixedNorm ν (conjExp q₀) (conjExp s₀) (G z) := by
      refine (hHz_le_integral z).trans ?_
      rw [show (fun y => ∑ j ∈ Finset.range N, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ)
          = fun y => ∑ j ∈ Finset.range N, ‖M (Fz z j) y‖ₑ * ‖G z j y‖ₑ from
        funext fun y => Finset.sum_congr rfl fun j _ => mul_comm _ _]
      refine (lintegral_mono fun y => ENNReal.sum_le_tsum (Finset.range N)).trans ?_
      · exact lintegral_tsum_mul_le_mixedNorm ν hq₀ hs₀ (fun j => hM.2.2 _ (hFz_meas z j)) (hGmeas z)
    have h2 : OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (Fz z j)) ≤ ENNReal.ofReal A₀ := by
      calc OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (Fz z j))
          ≤ ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ (Fz z) := hM₀ (Fz z) (hFz_fss z)
        _ ≤ ENNReal.ofReal A₀ * 1 := mul_le_mul' le_rfl (hcznorm0 z hz)
        _ = ENNReal.ofReal A₀ := mul_one _
    have h4 : ‖Hz z‖ₑ ≤ ENNReal.ofReal A₀ := by
      refine h1.trans ?_
      calc OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (Fz z j)) *
            OMA.S_mo_364687.mixedNorm ν (conjExp q₀) (conjExp s₀) (G z)
          ≤ ENNReal.ofReal A₀ * 1 := mul_le_mul' h2 (hGnorm0 z hz)
        _ = ENNReal.ofReal A₀ := mul_one _
    have h5 : ENNReal.ofReal ‖Hz z‖ ≤ ENNReal.ofReal A₀ := by
      rw [ofReal_norm]; exact h4
    have h6 := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp h5
    rwa [ENNReal.toReal_ofReal hA₀] at h6
  have hboundary1 : ∀ z, z.re = 1 → ‖Hz z‖ ≤ A₁ := by
    intro z hz
    have h1 : ‖Hz z‖ₑ ≤ OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (Fz z j)) *
        OMA.S_mo_364687.mixedNorm ν (conjExp q₁) (conjExp s₁) (G z) := by
      refine (hHz_le_integral z).trans ?_
      rw [show (fun y => ∑ j ∈ Finset.range N, ‖G z j y‖ₑ * ‖M (Fz z j) y‖ₑ)
          = fun y => ∑ j ∈ Finset.range N, ‖M (Fz z j) y‖ₑ * ‖G z j y‖ₑ from
        funext fun y => Finset.sum_congr rfl fun j _ => mul_comm _ _]
      refine (lintegral_mono fun y => ENNReal.sum_le_tsum (Finset.range N)).trans ?_
      · exact lintegral_tsum_mul_le_mixedNorm ν hq₁ hs₁ (fun j => hM.2.2 _ (hFz_meas z j)) (hGmeas z)
    have h2 : OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (Fz z j)) ≤ ENNReal.ofReal A₁ := by
      calc OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (Fz z j))
          ≤ ENNReal.ofReal A₁ * OMA.S_mo_364687.mixedNorm μ p₁ r₁ (Fz z) := hM₁ (Fz z) (hFz_fss z)
        _ ≤ ENNReal.ofReal A₁ * 1 := mul_le_mul' le_rfl (hcznorm1 z hz)
        _ = ENNReal.ofReal A₁ := mul_one _
    have h4 : ‖Hz z‖ₑ ≤ ENNReal.ofReal A₁ := by
      refine h1.trans ?_
      calc OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (Fz z j)) *
            OMA.S_mo_364687.mixedNorm ν (conjExp q₁) (conjExp s₁) (G z)
          ≤ ENNReal.ofReal A₁ * 1 := mul_le_mul' h2 (hGnorm1 z hz)
        _ = ENNReal.ofReal A₁ := mul_one _
    have h5 : ENNReal.ofReal ‖Hz z‖ ≤ ENNReal.ofReal A₁ := by
      rw [ofReal_norm]; exact h4
    have h6 := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp h5
    rwa [ENNReal.toReal_ofReal hA₁] at h6
  have hJfin : ∀ (c : Fin K) (i : Fin N),
      ENNReal.ofReal (Hh c i) * (∫⁻ y in A c, ‖M (Fz (θ : ℂ) i.1) y‖ₑ ∂ν) < ⊤ := by
    intro c i
    by_cases hnz : ∃ i', Hh c i' ≠ 0
    · refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      refine lt_of_le_of_lt (lintegral_mono fun y => hdom i.1 y) ?_
      rw [lintegral_finsetSum (f := fun a y => ‖cz (θ : ℂ) i.1 a‖ₑ *
          ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ) Finset.univ (fun a _ => measurable_const.mul
          (hM.2.2 _ (measurable_const.indicator (hEm a))).enorm)]
      exact ENNReal.sum_lt_top.mpr fun a _ => by
        have hcc : ∫⁻ y in A c, ‖cz (θ : ℂ) i.1 a‖ₑ *
              ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ ∂ν
            = ‖cz (θ : ℂ) i.1 a‖ₑ *
              ∫⁻ y in A c, ‖M ((E a).indicator (1 : X → ℂ)) y‖ₑ ∂ν :=
          lintegral_const_mul (μ := ν.restrict (A c)) _
            (hM.2.2 _ (measurable_const.indicator (hEm a))).enorm
        rw [hcc]
        exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr enorm_ne_top)
          (lintegral_indicator_M_single_lt_top μ ν hp₀ hq₀ hr₀ hs₀ M hM hM₀ E hEm hEfin a
            (hA_meas c) (hA_fin c hnz))
    · have hHh0 : Hh c i = 0 := by by_contra h; exact hnz ⟨i, h⟩
      rw [hHh0, ENNReal.ofReal_zero, zero_mul]
      exact ENNReal.zero_lt_top
  have hA_theta : Hz (θ : ℂ) = ∑ c : Fin K, ∑ i : Fin N,
      (Hh c i : ℂ) * ((∫⁻ y in A c, ‖M (Fz (θ : ℂ) i.1) y‖ₑ ∂ν).toReal : ℂ) := by
    dsimp only [Hz]
    simp only [Finset.sum_range]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hc : (A c).Nonempty
    · have hyc : yrep c ∈ A c := hyrep_mem c hc
      have hGv : G (θ : ℂ) i.1 (yrep c) = (Hh c i : ℂ) := by
        rw [hGθ i.1 (yrep c), hA_const c (yrep c) hyc i]
      have hIntEq : ∫ y in A c, (‖M (Fz (θ : ℂ) i.1) y‖ : ℂ) ∂ν
          = ((∫⁻ y in A c, ‖M (Fz (θ : ℂ) i.1) y‖ₑ ∂ν).toReal : ℂ) := by
        have hio : ∫ y in A c, (‖M (Fz (θ : ℂ) i.1) y‖ : ℂ) ∂ν
            = Complex.ofReal (∫ y in A c, ‖M (Fz (θ : ℂ) i.1) y‖ ∂ν) :=
          integral_ofReal (μ := ν.restrict (A c)) (𝕜 := ℂ) (f := fun y => ‖M (Fz (θ : ℂ) i.1) y‖)
        rw [hio]
        congr 1
        have hreal : (∫ y in A c, ‖M (Fz (θ : ℂ) i.1) y‖ ∂ν)
            = ∫ y in A c, (‖M (Fz (θ : ℂ) i.1) y‖ₑ).toReal ∂ν :=
          integral_congr_ae (Filter.Eventually.of_forall fun y => by
            show ‖M (Fz (θ : ℂ) i.1) y‖ = (‖M (Fz (θ : ℂ) i.1) y‖ₑ).toReal
            rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)])
        rw [hreal]
        exact integral_toReal (μ := ν.restrict (A c))
          (hM.2.2 _ (hFz_meas _ _)).enorm.aemeasurable
          (Filter.Eventually.of_forall fun y => lt_top_iff_ne_top.mpr enorm_ne_top)
      by_cases hnz : ∃ i', Hh c i' ≠ 0
      · have hAfin : ν (A c) < ⊤ := hA_fin c hnz
        have hint : ∀ a : Fin m, IntegrableOn (fun y => lam i.1 y a) (A c) ν := fun a =>
          integrableOn_lam_component μ ν hp₀ hq₀ hr₀ hs₀ M hM hM₀ E hEm hEfin (hlam_meas i.1)
            (hlam_le i.1) a (hA_meas c) hAfin
        have hsum_int : ∫ y in A c, (∑ a : Fin m, cz (θ : ℂ) i.1 a * lam i.1 y a) ∂ν
            = ∑ a : Fin m, cz (θ : ℂ) i.1 a * ∫ y in A c, lam i.1 y a ∂ν := by
          rw [integral_finsetSum]
          · exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _
          · intro a _; exact (hint a).const_mul _
        have hstep : (∑ a : Fin m, cz (θ : ℂ) i.1 a * Lam c i.1 a)
            = ∫ y in A c, (‖M (Fz (θ : ℂ) i.1) y‖ : ℂ) ∂ν := by
          have h1 : (∑ a : Fin m, cz (θ : ℂ) i.1 a * Lam c i.1 a)
              = ∑ a : Fin m, cz (θ : ℂ) i.1 a * ∫ y in A c, lam i.1 y a ∂ν :=
            Finset.sum_congr rfl fun a _ => by rw [hLam_pos c i.1 a hnz]
          rw [h1, ← hsum_int]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only [Fz, hczθ i.1]
          exact hlam_v0 i.1 y
        rw [hGv, hstep, hIntEq]
      · have hzero : ∀ a : Fin m, Lam c i.1 a = 0 := fun a => hLam_neg c i.1 a hnz
        have hHh0 : Hh c i = 0 := by by_contra h; exact hnz ⟨i, h⟩
        rw [show (∑ a : Fin m, cz (θ : ℂ) i.1 a * Lam c i.1 a) = 0 from by
          rw [Finset.sum_eq_zero fun a _ => by rw [hzero a, mul_zero]]]
        rw [mul_zero, hHh0, Complex.ofReal_zero, zero_mul]
    · have hAempty : A c = ∅ := Set.not_nonempty_iff_eq_empty.mp hc
      have hzero : ∀ a : Fin m, Lam c i.1 a = 0 := by
        intro a
        by_cases hnz : ∃ i', Hh c i' ≠ 0
        · rw [hLam_pos c i.1 a hnz, hAempty]; simp
        · exact hLam_neg c i.1 a hnz
      rw [show (∑ a : Fin m, cz (θ : ℂ) i.1 a * Lam c i.1 a) = 0 from by
        rw [Finset.sum_eq_zero fun a _ => by rw [hzero a, mul_zero]]]
      rw [mul_zero]
      have hI0 : (∫⁻ y in A c, ‖M (Fz (θ : ℂ) i.1) y‖ₑ ∂ν) = 0 := by
        rw [hAempty]; simp
      rw [hI0, ENNReal.toReal_zero, Complex.ofReal_zero, mul_zero]
  have hW_toReal : (∫⁻ y, (∑ j ∈ Finset.range N,
        ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν).toReal
      = ∑ c : Fin K, ∑ i : Fin N,
          Hh c i * (∫⁻ y in A c, ‖M (Fz (θ : ℂ) i.1) y‖ₑ ∂ν).toReal := by
    have hpart : ∫⁻ y, (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν
        = ∑ c : Fin K, ∫⁻ y in A c,
            (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν := by
      have h1 : ∫⁻ y, (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν
          = ∫⁻ y in ⋃ c, A c,
              (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν := by
        rw [hA_union, Measure.restrict_univ]
      rw [h1, lintegral_iUnion hA_meas hA_disj]
      rw [tsum_fintype]
    have hclass_eq : ∀ c : Fin K, (∫⁻ y in A c,
          (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν)
        = ∑ i : Fin N, ENNReal.ofReal (Hh c i) *
            (∫⁻ y in A c, ‖M (Fz (θ : ℂ) i.1) y‖ₑ ∂ν) := by
      intro c
      have hstep2 : (∫⁻ y in A c,
            (∑ j ∈ Finset.range N, ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν)
          = ∫⁻ y in A c,
              (∑ i : Fin N, ‖M (Fz (θ : ℂ) i.1) y‖ₑ * ENNReal.ofReal (Hh c i)) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem (hA_meas c)] with y hy
        rw [Finset.sum_range]
        exact Finset.sum_congr rfl fun i _ => by rw [hA_const c y hy i, hHhe c i]
      rw [hstep2]
      rw [lintegral_finsetSum (f := fun i y => ‖M (Fz (θ : ℂ) i.1) y‖ₑ *
          ENNReal.ofReal (Hh c i)) Finset.univ
        (fun i _ => (hM.2.2 _ (hFz_meas _ _)).enorm.mul_const _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (fun y => ‖M (Fz (θ : ℂ) i.1) y‖ₑ * ENNReal.ofReal (Hh c i))
          = fun y => ENNReal.ofReal (Hh c i) * ‖M (Fz (θ : ℂ) i.1) y‖ₑ from
        funext fun y => mul_comm _ _]
      exact lintegral_const_mul (ENNReal.ofReal (Hh c i)) (hM.2.2 _ (hFz_meas _ _)).enorm
    rw [hpart]
    rw [ENNReal.toReal_sum (fun c _ => ?_)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [hclass_eq c]
      rw [ENNReal.toReal_sum (fun i _ => (hJfin c i).ne)]
      exact Finset.sum_congr rfl fun i _ => by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hH_nonneg c i)]
    · rw [hclass_eq c]
      exact (ENNReal.sum_lt_top.mpr fun i _ => hJfin c i).ne
  have hHz_theta : Hz (θ : ℂ) = ((∫⁻ y, (∑ j ∈ Finset.range N,
        ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν).toReal : ℂ) := by
    rw [hA_theta, hW_toReal]
    push_cast
    ring
  have hstrip : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc]
    exact ⟨le_of_lt hθ0, le_of_lt hθ1⟩
  have hmain : ‖Hz (θ : ℂ)‖ ≤ A₀ ^ (1 - θ) * A₁ ^ θ :=
    three_lines_le hHz_diff hHz_bdd (fun z hz => hboundary0 z (by simpa using hz))
      (fun z hz => hboundary1 z (by simpa using hz)) hstrip
  have hrealbound : (∫⁻ y, (∑ j ∈ Finset.range N,
        ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν).toReal ≤ A₀ ^ (1 - θ) * A₁ ^ θ := by
    rw [hHz_theta] at hmain
    rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hmain
    exact hmain
  have htarget : (∫⁻ y, (∑ j ∈ Finset.range N,
        ‖M (Fz (θ : ℂ) j) y‖ₑ * ‖h j y‖ₑ) ∂ν)
      = ∫⁻ y, (∑ j ∈ Finset.range N,
        ‖M (fun x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x) y‖ₑ * ‖h j y‖ₑ) ∂ν := by
    refine lintegral_congr fun y => Finset.sum_congr rfl fun j _ => ?_
    rw [show M (Fz (θ : ℂ) j)
        = M (fun x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x) from by
      congr 1
      funext x
      simp only [Fz, hczθ j]]
  rw [← htarget, ← ENNReal.ofReal_toReal (ne_of_lt hIntFinite)]
  exact ENNReal.ofReal_le_ofReal hrealbound


/-- A finite linear combination of indicators with eventually-zero coefficients is a finite simple
sequence. -/
private lemma isFiniteSimpleSeq_sum_indicator {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : ℕ} {E : Fin m → Set X} (hEm : ∀ a, MeasurableSet (E a)) (hEfin : ∀ a, μ (E a) < ⊤)
    {N : ℕ} {c : ℕ → Fin m → ℂ} (hcN : ∀ j, N ≤ j → ∀ a, c j a = 0) :
    OMA.S_mo_364687.IsFiniteSimpleSeq μ
      (fun j x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x) := by
  have h1 := isFiniteSimpleSeq_struct (μ := μ) hEm hEfin N c
  have h2 : (fun j x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x)
      = (fun j x => if j < N then ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x
          else 0) := by
    funext j x
    by_cases hj : j < N
    · rw [if_pos hj]
    · rw [if_neg hj]
      simp [hcN j (not_lt.mp hj)]
  rw [h2]
  exact h1

/-- The mixed norm only depends on the pointwise norms of the sequence. -/
private lemma mixedNorm_congr_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q s : ℝ≥0∞} {f g : ℕ → X → ℂ} (h : ∀ j x, ‖f j x‖ₑ = ‖g j x‖ₑ) :
    OMA.S_mo_364687.mixedNorm μ q s f = OMA.S_mo_364687.mixedNorm μ q s g := by
  have hell : ∀ x, OMA.S_mo_364687.ellNorm s (fun j => f j x)
      = OMA.S_mo_364687.ellNorm s (fun j => g j x) := fun x =>
    ellNorm_congr (fun j => h j x)
  unfold OMA.S_mo_364687.mixedNorm
  by_cases hq : q = ⊤
  · rw [if_pos hq, if_pos hq]
    congr 1
    funext x
    exact hell x
  · rw [if_neg hq, if_neg hq]
    congr 1
    exact lintegral_congr fun x => by rw [hell x]

/-- Homogeneity of the mixed norm of `M` applied to a scaled sequence. -/
private lemma mixedNorm_map_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (M : (X → ℂ) → (Y → ℂ)) (hM : OMA.S_mo_364687.IsSublinear M) (c : ℂ)
    (f : ℕ → X → ℂ) :
    OMA.S_mo_364687.mixedNorm ν q s (fun j => M (fun x => c * f j x)) =
      ‖c‖ₑ * OMA.S_mo_364687.mixedNorm ν q s (fun j => M (f j)) := by
  rw [← mixedNorm_smul (μ := ν) hq hs c (fun j => M (f j))]
  refine mixedNorm_congr_norm fun j y => ?_
  rw [← ofReal_norm, ← ofReal_norm, hM.2.1 c (f j) y, norm_mul]

/-- `part1_core`: the Riesz--Thorin interpolation bound for a `1`-normalised structured input. -/
private lemma part1_core {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
    {p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s : ℝ≥0∞} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀) (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀) (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁)
    (hp : OMA.S_mo_364687.IsInterpExp θ p₀ p₁ p) (hq : OMA.S_mo_364687.IsInterpExp θ q₀ q₁ q)
    (hr : OMA.S_mo_364687.IsInterpExp θ r₀ r₁ r) (hs : OMA.S_mo_364687.IsInterpExp θ s₀ s₁ s)
    (A₀ A₁ : ℝ) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (M : (X → ℂ) → (Y → ℂ)) (hM : OMA.S_mo_364687.IsSublinear M)
    (hM₀ : ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤
        ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ f)
    (hM₁ : ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (f j)) ≤
        ENNReal.ofReal A₁ * OMA.S_mo_364687.mixedNorm μ p₁ r₁ f)
    {N m : ℕ} (E : Fin m → Set X) (c : ℕ → Fin m → ℂ)
    (hEm : ∀ a, MeasurableSet (E a)) (hEpos : ∀ a, 0 < μ (E a)) (hEfin : ∀ a, μ (E a) < ⊤)
    (hEdisj : Pairwise (fun a b => Disjoint (E a) (E b)))
    (hcN : ∀ j, N ≤ j → ∀ a, c j a = 0)
    (hnorm : OMA.S_mo_364687.mixedNorm μ p r
      (fun j x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x) ≤ 1) :
    OMA.S_mo_364687.mixedNorm ν q s
        (fun j => M (fun x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x)) ≤
      ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) := by
  have hgN : ∀ j, N ≤ j →
      (fun j => M (fun x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x)) j = 0 := by
    intro j hj
    have h0 : (fun x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x) = (0 : X → ℂ) := by
      funext x
      exact Finset.sum_eq_zero fun a _ => by rw [hcN j hj a, zero_mul]
    show M (fun x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x) = 0
    rw [h0, sublinear_map_zero hM]
  have hgM : ∀ j, Measurable
      ((fun j => M (fun x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x)) j) := by
    intro j
    exact hM.2.2 _ (Finset.measurable_sum _ fun a _ =>
      measurable_const.mul (measurable_const.indicator (hEm a)))
  have hq1 : 1 ≤ q := one_le_of_interp hθ0 hθ1 hq₀ hq₁ hq
  have hs1 : 1 ≤ s := one_le_of_interp hθ0 hθ1 hs₀ hs₁ hs
  exact mixedNorm_le_of_forall_simple_dual ν hq1 hs1 hgN hgM _
    (fun h hh hhN hhre hnormh =>
      part1_dual_step μ ν hθ0 hθ1 hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁ hp hq hr hs A₀ A₁ hA₀ hA₁
        M hM hM₀ hM₁ E c hEm hEpos hEfin hEdisj hcN hnorm hh hhN hhre hnormh)

/-- `part1`: the Riesz--Thorin interpolation bound for arbitrary finite simple sequences. -/
private lemma part1 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
    {p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s : ℝ≥0∞} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀) (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀) (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁)
    (hp : OMA.S_mo_364687.IsInterpExp θ p₀ p₁ p) (hq : OMA.S_mo_364687.IsInterpExp θ q₀ q₁ q)
    (hr : OMA.S_mo_364687.IsInterpExp θ r₀ r₁ r) (hs : OMA.S_mo_364687.IsInterpExp θ s₀ s₁ s)
    (A₀ A₁ : ℝ) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (M : (X → ℂ) → (Y → ℂ)) (hM : OMA.S_mo_364687.IsSublinear M)
    (hM₀ : ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤
        ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ f)
    (hM₁ : ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (f j)) ≤
        ENNReal.ofReal A₁ * OMA.S_mo_364687.mixedNorm μ p₁ r₁ f) :
    ∀ f, OMA.S_mo_364687.IsFiniteSimpleSeq μ f →
      OMA.S_mo_364687.mixedNorm ν q s (fun j => M (f j)) ≤
        ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) * OMA.S_mo_364687.mixedNorm μ p r f := by
  intro f hf
  obtain ⟨N, hfN⟩ := hf.1
  obtain ⟨m, E, c, hEm, hEpos, hEfin, hEdisj, hcN, _hval, hae⟩ :=
    finite_simple_seq_partition μ hfN hf.2
  set F : ℕ → X → ℂ := fun j x => ∑ a : Fin m, c j a * (E a).indicator (1 : X → ℂ) x with hFdef
  have hF_fss : OMA.S_mo_364687.IsFiniteSimpleSeq μ F :=
    isFiniteSimpleSeq_sum_indicator hEm hEfin hcN
  have hp1 : 1 ≤ p := one_le_of_interp hθ0 hθ1 hp₀ hp₁ hp
  have hq1 : 1 ≤ q := one_le_of_interp hθ0 hθ1 hq₀ hq₁ hq
  have hr1 : 1 ≤ r := one_le_of_interp hθ0 hθ1 hr₀ hr₁ hr
  have hs1 : 1 ≤ s := one_le_of_interp hθ0 hθ1 hs₀ hs₁ hs
  rw [mixedNorm_map_congr_ae hp₀ hq₀ hr₀ hs₀ hM hM₀ hq1 hs1 hf hF_fss hae,
    mixedNorm_congr_ae hae]
  set C : ℝ≥0∞ := ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) with hCdef
  set t : ℝ≥0∞ := OMA.S_mo_364687.mixedNorm μ p r F with htdef
  rcases eq_or_ne C 0 with hC0 | hC0
  · -- `C = 0`, so one of the endpoint constants vanishes
    have hA0 : A₀ = 0 ∨ A₁ = 0 := by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨hA0ne, hA1ne⟩ := hcon
      have hp1' : 0 < A₀ := lt_of_le_of_ne hA₀ (Ne.symm hA0ne)
      have hp2 : 0 < A₁ := lt_of_le_of_ne hA₁ (Ne.symm hA1ne)
      have hprod : 0 < A₀ ^ (1 - θ) * A₁ ^ θ :=
        mul_pos (Real.rpow_pos_of_pos hp1' _) (Real.rpow_pos_of_pos hp2 _)
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr hprod)) hC0
    have hLHS0 : OMA.S_mo_364687.mixedNorm ν q s (fun j => M (F j)) = 0 := by
      rcases hA0 with h0 | h0
      · have hz : OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (F j)) = 0 := by
          refine le_antisymm ?_ (zero_le)
          have hle := hM₀ F hF_fss
          rw [h0, ENNReal.ofReal_zero, zero_mul] at hle
          exact hle
        exact mixedNorm_eq_zero_of_ae_zero hq1 hs1 (fun j => hM.2.2 _ (hF_fss.2 j).1)
          ((mixedNorm_eq_zero_iff hq₀ hs₀ (fun j => hM.2.2 _ (hF_fss.2 j).1)).mp hz)
      · have hz : OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (F j)) = 0 := by
          refine le_antisymm ?_ (zero_le)
          have hle := hM₁ F hF_fss
          rw [h0, ENNReal.ofReal_zero, zero_mul] at hle
          exact hle
        exact mixedNorm_eq_zero_of_ae_zero hq1 hs1 (fun j => hM.2.2 _ (hF_fss.2 j).1)
          ((mixedNorm_eq_zero_iff hq₁ hs₁ (fun j => hM.2.2 _ (hF_fss.2 j).1)).mp hz)
    rw [hLHS0, hC0, zero_mul]
  rcases eq_or_ne t ⊤ with htT | htT
  · rw [show C * t = ⊤ from by rw [htT, ENNReal.mul_top hC0]]
    exact le_top
  rcases eq_or_ne t 0 with ht0 | ht0
  · have hFz : ∀ᵐ x ∂μ, ∀ j, F j x = 0 :=
      (mixedNorm_eq_zero_iff hp1 hr1 (fun j => (hF_fss.2 j).1)).mp ht0
    have hMae : ∀ᵐ y ∂ν, ∀ j, M (F j) y = 0 := by
      have h0fss : OMA.S_mo_364687.IsFiniteSimpleSeq μ (fun _ => (0 : X → ℂ)) := by
        refine ⟨⟨0, fun j _ => rfl⟩, fun j => ⟨measurable_const, ?_, by simp⟩⟩
        exact Set.Finite.subset (Set.finite_singleton 0) (by rintro _ ⟨x, rfl⟩; rfl)
      have hle := ae_map_le_of_ae_eq hp₀ hq₀ hr₀ hs₀ hM hM₀ hF_fss h0fss
        (fun j => hFz.mono fun x hx => hx j)
      filter_upwards [hle] with y hy
      intro j
      have hMz : ‖M (fun _ : X => (0 : ℂ)) y‖ₑ = 0 := by
        change ‖M (0 : X → ℂ) y‖ₑ = 0
        rw [sublinear_map_zero hM]; simp
      have hz : ‖M (F j) y‖ₑ = 0 := le_antisymm (by rw [← hMz]; exact hy j) zero_le
      refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
      have hz' := hz
      rw [← ofReal_norm, ENNReal.ofReal_eq_zero] at hz'
      exact hz'
    have hLHS0 : OMA.S_mo_364687.mixedNorm ν q s (fun j => M (F j)) = 0 :=
      mixedNorm_eq_zero_of_ae_zero hq1 hs1 (fun j => hM.2.2 _ (hF_fss.2 j).1) hMae
    rw [hLHS0, ht0, mul_zero]
  -- `0 < t < ⊤`: scale to norm `1` and apply `part1_core`
  have htpos : 0 < t.toReal := ENNReal.toReal_pos ht0 htT
  set c' : ℂ := (((t.toReal)⁻¹ : ℝ) : ℂ) with hc'def
  have hcnorm : ‖c'‖ₑ = t⁻¹ := by
    rw [hc'def, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos htpos,
      ENNReal.ofReal_toReal htT]
  have hscaled : OMA.S_mo_364687.mixedNorm μ p r
      (fun j x => ∑ a : Fin m, (c' * c j a) * (E a).indicator (1 : X → ℂ) x) ≤ 1 := by
    rw [show (fun j x => ∑ a : Fin m, (c' * c j a) * (E a).indicator (1 : X → ℂ) x)
        = fun j x => c' * F j x from by
      funext j x
      rw [hFdef]
      simp only [Finset.mul_sum, mul_assoc]]
    rw [mixedNorm_smul (μ := μ) hp1 hr1 c' F]
    rw [show OMA.S_mo_364687.mixedNorm μ p r F = t from rfl, hcnorm,
      ENNReal.inv_mul_cancel ht0 htT]
  have hcore := part1_core μ ν hθ0 hθ1 hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁ hp hq hr hs A₀ A₁ hA₀ hA₁
    M hM hM₀ hM₁ E (fun j a => c' * c j a) hEm hEpos hEfin hEdisj
    (fun j hj a => by rw [hcN j hj a, mul_zero]) hscaled
  have hrel : OMA.S_mo_364687.mixedNorm ν q s
      (fun j => M (fun x => ∑ a : Fin m, (c' * c j a) * (E a).indicator (1 : X → ℂ) x))
      = t⁻¹ * OMA.S_mo_364687.mixedNorm ν q s (fun j => M (F j)) := by
    rw [show (fun j => M (fun x => ∑ a : Fin m, (c' * c j a) * (E a).indicator (1 : X → ℂ) x))
        = fun j => M (fun x => c' * F j x) from by
      funext j
      exact congrArg M (by
        funext x
        rw [hFdef]
        simp only [Finset.mul_sum, mul_assoc])]
    rw [mixedNorm_map_smul hq1 hs1 M hM c' F, hcnorm]
  rw [hrel] at hcore
  rw [hCdef]
  calc OMA.S_mo_364687.mixedNorm ν q s (fun j => M (F j))
      = 1 * OMA.S_mo_364687.mixedNorm ν q s (fun j => M (F j)) := (one_mul _).symm
    _ = (t * t⁻¹) * OMA.S_mo_364687.mixedNorm ν q s (fun j => M (F j)) := by
        rw [ENNReal.mul_inv_cancel ht0 htT]
    _ = t * (t⁻¹ * OMA.S_mo_364687.mixedNorm ν q s (fun j => M (F j))) := by rw [mul_assoc]
    _ ≤ t * ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) := mul_le_mul' le_rfl hcore
    _ = ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) * t := mul_comm _ _


/-- Fatou/monotone-limit form of the mixed-norm bound: if `u k j x` increases to `‖g j x‖ₑ`, the
mixed norms of the corresponding real-valued truncations are bounded by `C`, then so is `g`. -/
private lemma mixedNorm_iSup_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s)
    {g : ℕ → X → ℂ} {u : ℕ → ℕ → X → ℝ≥0∞}
    (hu_top : ∀ k j x, u k j x ≠ ⊤) (hu_meas : ∀ k j, Measurable (u k j))
    (hu_mono : ∀ j x, Monotone (fun k => u k j x))
    (hu_sup : ∀ j x, (⨆ k, u k j x) = ‖g j x‖ₑ)
    (C : ℝ≥0∞)
    (h : ∀ k, OMA.S_mo_364687.mixedNorm μ q s (fun j x => ((u k j x).toReal : ℂ)) ≤ C) :
    OMA.S_mo_364687.mixedNorm μ q s g ≤ C := by
  classical
  let vk : ℕ → X → ℝ≥0∞ := fun k x =>
    OMA.S_mo_364687.ellNorm s (fun j => ((u k j x).toReal : ℂ))
  let vfull : X → ℝ≥0∞ := fun x => OMA.S_mo_364687.ellNorm s (fun j => g j x)
  have hvk_mono : ∀ x, Monotone (fun k => vk k x) := fun x k₁ k₂ hk => by
    refine ellNorm_mono hs fun j => ?_
    rw [enorm_ofReal_toReal (hu_top k₁ j x), enorm_ofReal_toReal (hu_top k₂ j x)]
    exact hu_mono j x hk
  have hvk_sup : ∀ x, (⨆ k, vk k x) = vfull x := by
    intro x
    have h1 : ∀ k, vk k x = if s = ⊤ then ⨆ j : ℕ, u k j x
        else (∑' j : ℕ, (u k j x) ^ s.toReal) ^ (1 / s.toReal) := fun k =>
      ellNorm_ofReal_eq (fun j => u k j x) (fun j => hu_top k j x)
    simp_rw [h1]
    dsimp [vfull, OMA.S_mo_364687.ellNorm]
    split_ifs with hstop
    · rw [iSup_comm]
      congr 1; ext j; exact hu_sup j x
    · have hspos : 0 < s.toReal := toReal_pos_of_one_le hs hstop
      rw [← ennreal_iSup_rpow _ (one_div_pos.mpr hspos)]
      congr 1
      have htsum_eq : ∀ k, ∑' j : ℕ, (u k j x) ^ s.toReal =
          ∫⁻ j, (u k j x) ^ s.toReal ∂Measure.count := fun k => (lintegral_count _).symm
      simp_rw [htsum_eq]
      rw [← lintegral_iSup (fun k => measurable_of_countable _)
        (fun k₁ k₂ hk j => ENNReal.rpow_le_rpow (hu_mono j x hk) (le_of_lt hspos)),
        lintegral_count]
      congr 1; ext j
      rw [← ennreal_iSup_rpow _ hspos, hu_sup j x]
  have hvk_meas : ∀ k, Measurable (vk k) := fun k =>
    ellNorm_measurable fun j => Complex.continuous_ofReal.measurable.comp
      (ENNReal.measurable_toReal.comp (hu_meas k j))
  unfold OMA.S_mo_364687.mixedNorm
  split_ifs with hqtop
  · refine essSup_le_of_ae_le C ?_
    have hae_k : ∀ k, ∀ᵐ x ∂μ, vk k x ≤ C := fun k => by
      have hk := h k
      simp only [OMA.S_mo_364687.mixedNorm, hqtop, ↓reduceIte] at hk
      filter_upwards [ae_le_essSup (μ := μ) (f := vk k)] with x hx
      exact hx.trans hk
    filter_upwards [ae_all_iff.mpr hae_k] with x hx
    change vfull x ≤ C
    rw [← hvk_sup x]
    exact iSup_le hx
  · have hqpos : 0 < q.toReal := toReal_pos_of_one_le hq hqtop
    have hsup_q : (fun x => (vfull x) ^ q.toReal) = fun x => ⨆ k, (vk k x) ^ q.toReal := by
      ext x
      rw [← hvk_sup x, ennreal_iSup_rpow _ hqpos]
    have hvk_meas_q : ∀ k, Measurable (fun x => (vk k x) ^ q.toReal) := fun k =>
      (hvk_meas k).pow_const _
    change (∫⁻ x, (vfull x) ^ q.toReal ∂μ) ^ (1 / q.toReal) ≤ C
    rw [hsup_q, lintegral_iSup hvk_meas_q
      (fun k₁ k₂ hk x => ENNReal.rpow_le_rpow (hvk_mono x hk) (le_of_lt hqpos)),
      ennreal_iSup_rpow _ (one_div_pos.mpr hqpos)]
    refine iSup_le fun k => ?_
    have hk := h k
    simp only [OMA.S_mo_364687.mixedNorm, hqtop, ↓reduceIte] at hk
    exact hk


/-- `ellNorm r` of a sequence converging to `0` coordinatewise tends to `0`, under a dominated bound. -/
private lemma ellNorm_tendsto_zero {r : ℝ≥0∞} (hr : 1 ≤ r) (hrto : r ≠ ⊤)
    {e : ℕ → ℕ → ℂ} {e0 : ℕ → ℂ} {c : ℝ≥0∞}
    (he : ∀ j, Tendsto (fun k => e k j) atTop (𝓝 0))
    (hdom : ∀ k j, ‖e k j‖ₑ ≤ c * ‖e0 j‖ₑ) (hc : c ≠ ⊤)
    (hfin : OMA.S_mo_364687.ellNorm r e0 ≠ ⊤) :
    Tendsto (fun k => OMA.S_mo_364687.ellNorm r (e k)) atTop (𝓝 0) := by
  classical
  have hrpos : 0 < r.toReal := toReal_pos_of_one_le hr hrto
  have hI0 : ∫⁻ j, ‖e0 j‖ₑ ^ r.toReal ∂Measure.count ≠ ⊤ := by
    have h : OMA.S_mo_364687.ellNorm r e0
        = (∫⁻ j, ‖e0 j‖ₑ ^ r.toReal ∂Measure.count) ^ (1 / r.toReal) := by
      unfold OMA.S_mo_364687.ellNorm
      rw [if_neg hrto, lintegral_count]
    rw [h] at hfin
    intro hc'
    exact hfin (by rw [hc']; exact ENNReal.top_rpow_of_pos (one_div_pos.mpr hrpos))
  have hIbound : ∫⁻ j, (c * ‖e0 j‖ₑ) ^ r.toReal ∂Measure.count ≠ ⊤ := by
    have heq : ∫⁻ j, (c * ‖e0 j‖ₑ) ^ r.toReal ∂Measure.count
        = c ^ r.toReal * ∫⁻ j, ‖e0 j‖ₑ ^ r.toReal ∂Measure.count := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hrpos)]
      rw [lintegral_const_mul _ (measurable_of_countable _)]
    rw [heq]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hrpos) hc) hI0
  have hFmeas : ∀ k, Measurable (fun j : ℕ => ‖e k j‖ₑ ^ r.toReal) :=
    fun k => measurable_of_countable _
  have hbound : ∀ k, (fun j : ℕ => ‖e k j‖ₑ ^ r.toReal)
      ≤ᵐ[Measure.count] (fun j => (c * ‖e0 j‖ₑ) ^ r.toReal) := fun k =>
    Filter.Eventually.of_forall fun j => ENNReal.rpow_le_rpow (hdom k j) (le_of_lt hrpos)
  have hconvF : ∀ᵐ j ∂Measure.count,
      Tendsto (fun k => ‖e k j‖ₑ ^ r.toReal) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun j => ?_
    have h1 : Tendsto (fun k => ‖e k j‖ₑ) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k => ‖e k j‖) atTop (𝓝 0) := by
        simpa using (he j).norm
      have h3 := (ENNReal.continuous_ofReal).tendsto (0 : ℝ)
      simpa only [Function.comp_def, ofReal_norm, ENNReal.ofReal_zero] using h3.comp h2
    have h4 := (ENNReal.continuous_rpow_const (y := r.toReal)).tendsto (0 : ℝ≥0∞)
    have h5 := h4.comp h1
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hrpos] using h5
  have hmain : Tendsto (fun k => ∫⁻ j, ‖e k j‖ₑ ^ r.toReal ∂Measure.count) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
      (F := fun k j => ‖e k j‖ₑ ^ r.toReal) (f := fun _ => 0)
      (fun j => (c * ‖e0 j‖ₑ) ^ r.toReal) hFmeas hbound hIbound
      (by simpa using hconvF)
    simpa using h
  have hell : ∀ k, OMA.S_mo_364687.ellNorm r (e k)
      = (∫⁻ j, ‖e k j‖ₑ ^ r.toReal ∂Measure.count) ^ (1 / r.toReal) := by
    intro k
    unfold OMA.S_mo_364687.ellNorm
    rw [if_neg hrto, lintegral_count]
  simp_rw [hell]
  have hcont := (ENNReal.continuous_rpow_const (y := 1 / r.toReal)).tendsto (0 : ℝ≥0∞)
  have h2 := hcont.comp hmain
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hrpos)] using h2

/-- Convergence to zero of the mixed norm of a difference, from a dominated pointwise approximation. -/
private lemma mixedNorm_tendsto_sub {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (hrto : r ≠ ⊤) (hpto : p ≠ ⊤)
    {f : ℕ → X → ℂ} (hfmeas : ∀ j, Measurable (f j))
    (hf : OMA.S_mo_364687.mixedNorm μ p r f < ⊤)
    {fk : ℕ → ℕ → X → ℂ} (hfkmeas : ∀ k j, Measurable (fk k j))
    (hconv : ∀ᵐ x ∂μ, ∀ j, Tendsto (fun k => fk k j x) atTop (𝓝 (f j x)))
    (hdom : ∀ k j x, ‖fk k j x‖ₑ ≤ 3 * ‖f j x‖ₑ) :
    Tendsto (fun k => OMA.S_mo_364687.mixedNorm μ p r (fun j x => fk k j x - f j x))
      atTop (𝓝 0) := by
  classical
  have hpT : 0 < p.toReal := toReal_pos_of_one_le hp hpto
  have hrpos : 0 < r.toReal := toReal_pos_of_one_le hr hrto
  -- a.e. finiteness of the pointwise `ellNorm`
  have hIfin : ∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal ∂μ < ⊤ := by
    by_contra hcon
    rw [not_lt] at hcon
    have htop : (∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal ∂μ) = ⊤ :=
      top_le_iff.mp hcon
    have h1 : OMA.S_mo_364687.mixedNorm μ p r f = ⊤ := by
      rw [OMA.S_mo_364687.mixedNorm, if_neg hpto, htop]
      exact ENNReal.top_rpow_of_pos (one_div_pos.mpr hpT)
    rw [h1] at hf
    exact lt_irrefl _ hf
  have hfine : ∀ᵐ x ∂μ, OMA.S_mo_364687.ellNorm r (fun j => f j x) ≠ ⊤ := by
    have h1 : ∀ᵐ x ∂μ, (OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal ≠ ⊤ :=
      (ae_lt_top ((ellNorm_measurable hfmeas).pow_const _) hIfin.ne).mono
        fun x hx => ne_of_lt hx
    filter_upwards [h1] with x hx
    intro htop
    exact hx (by rw [htop]; exact ENNReal.top_rpow_of_pos hpT)
  -- pointwise convergence of the `ellNorm`
  have hE : ∀ᵐ x ∂μ,
      Tendsto (fun k => OMA.S_mo_364687.ellNorm r (fun j => fk k j x - f j x)) atTop (𝓝 0) := by
    filter_upwards [hconv, hfine] with x hx hxf
    refine ellNorm_tendsto_zero hr hrto (c := 4) (e0 := fun j => f j x) (fun j => ?_)
      (fun k j => ?_) (by norm_num) hxf
    · simpa using (hx j).sub_const (f j x)
    · calc ‖fk k j x - f j x‖ₑ ≤ ‖fk k j x‖ₑ + ‖f j x‖ₑ := enorm_sub_le
        _ ≤ 3 * ‖f j x‖ₑ + ‖f j x‖ₑ := by exact add_le_add (hdom k j x) le_rfl
        _ = 4 * ‖f j x‖ₑ := by ring
  -- DCT on `(ellNorm)^p`
  have hFmeas : ∀ k, Measurable (fun x =>
      (OMA.S_mo_364687.ellNorm r (fun j => fk k j x - f j x)) ^ p.toReal) := fun k =>
    (ellNorm_measurable fun j => (hfkmeas k j).sub (hfmeas j)).pow_const _
  have h4ell : ∀ x, OMA.S_mo_364687.ellNorm r (fun j => (4 : ℂ) * f j x)
      = 4 * OMA.S_mo_364687.ellNorm r (fun j => f j x) := by
    intro x
    rw [ellNorm_smul hr]
    congr 1
    rw [← ofReal_norm]
    norm_num
  have hbound : ∀ k, (fun x =>
      (OMA.S_mo_364687.ellNorm r (fun j => fk k j x - f j x)) ^ p.toReal)
      ≤ᵐ[μ] (fun x => (4 * OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal) := by
    intro k
    refine Filter.Eventually.of_forall fun x => ?_
    have hm : OMA.S_mo_364687.ellNorm r (fun j => fk k j x - f j x)
        ≤ OMA.S_mo_364687.ellNorm r (fun j => (4 : ℂ) * f j x) :=
      ellNorm_mono hr fun j => by
        calc ‖fk k j x - f j x‖ₑ ≤ ‖fk k j x‖ₑ + ‖f j x‖ₑ := enorm_sub_le
          _ ≤ 3 * ‖f j x‖ₑ + ‖f j x‖ₑ := by exact add_le_add (hdom k j x) le_rfl
          _ = 4 * ‖f j x‖ₑ := by ring
          _ = ‖(4 : ℂ) * f j x‖ₑ := by
              rw [enorm_mul]
              congr 1
              rw [← ofReal_norm]
              norm_num
    rw [h4ell x] at hm
    exact ENNReal.rpow_le_rpow hm (le_of_lt hpT)
  have hbound_int : ∫⁻ x, (4 * OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal ∂μ ≠ ⊤ := by
    have heq : ∫⁻ x, (4 * OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal ∂μ
        = 4 ^ p.toReal * ∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal ∂μ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hpT)]
      rw [lintegral_const_mul _ (ellNorm_measurable hfmeas |>.pow_const _)]
    rw [heq]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (le_of_lt hpT) (by norm_num))
      hIfin.ne
  have hconvF : ∀ᵐ x ∂μ, Tendsto (fun k =>
      (OMA.S_mo_364687.ellNorm r (fun j => fk k j x - f j x)) ^ p.toReal) atTop (𝓝 0) := by
    filter_upwards [hE] with x hx
    have h := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto (0 : ℝ≥0∞)
    have h2 := h.comp hx
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hpT] using h2
  have hmain : Tendsto (fun k => ∫⁻ x,
      (OMA.S_mo_364687.ellNorm r (fun j => fk k j x - f j x)) ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun k x => (OMA.S_mo_364687.ellNorm r (fun j => fk k j x - f j x)) ^ p.toReal)
      (f := fun _ => 0)
      (fun x => (4 * OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal)
      hFmeas hbound hbound_int (by simpa using hconvF)
    simpa using h
  have hmixed : ∀ k, OMA.S_mo_364687.mixedNorm μ p r (fun j x => fk k j x - f j x)
      = (∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => fk k j x - f j x)) ^ p.toReal ∂μ)
        ^ (1 / p.toReal) := by
    intro k
    rw [OMA.S_mo_364687.mixedNorm, if_neg hpto]
  simp_rw [hmixed]
  have hcont := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto (0 : ℝ≥0∞)
  have h2 := hcont.comp hmain
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpT)] using h2


/-- If the mixed norm is finite, then almost everywhere every coordinate is finite. -/
private lemma mixedNorm_ae_finite {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s) {g : ℕ → X → ℂ}
    (hgm : ∀ j, Measurable (g j)) (h : OMA.S_mo_364687.mixedNorm μ q s g < ⊤) :
    ∀ᵐ x ∂μ, ∀ j, ‖g j x‖ₑ < ⊤ := by
  classical
  let F : X → ℝ≥0∞ := fun x => OMA.S_mo_364687.ellNorm s (fun j => g j x)
  have hFm : Measurable F := ellNorm_measurable hgm
  have hFfin : ∀ᵐ x ∂μ, F x < ⊤ := by
    by_cases hqtop : q = ⊤
    · have hh : OMA.S_mo_364687.mixedNorm μ q s g = essSup F μ := by
        rw [OMA.S_mo_364687.mixedNorm, if_pos hqtop]
      rw [hh] at h
      have := ae_le_essSup (μ := μ) (f := F)
      filter_upwards [this] with x hx
      exact lt_of_le_of_lt hx h
    · have hqpos : 0 < q.toReal := toReal_pos_of_one_le hq hqtop
      have hval : OMA.S_mo_364687.mixedNorm μ q s g
          = (∫⁻ x, (F x) ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
        rw [OMA.S_mo_364687.mixedNorm, if_neg hqtop]
      have hI : ∫⁻ x, (F x) ^ q.toReal ∂μ < ⊤ := by
        by_contra hcon
        rw [not_lt] at hcon
        have htop : ∫⁻ x, (F x) ^ q.toReal ∂μ = ⊤ := top_le_iff.mp hcon
        rw [hval, htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hqpos)] at h
        exact absurd h (not_lt.mpr le_top)
      have := ae_lt_top (hFm.pow_const _) hI.ne
      filter_upwards [this] with x hx
      by_contra hcon
      rw [not_lt] at hcon
      have htopF : F x = ⊤ := top_le_iff.mp hcon
      have htop : F x ^ q.toReal = ⊤ := by rw [htopF, ENNReal.top_rpow_of_pos hqpos]
      exact absurd hx (not_lt.mpr (le_of_eq htop.symm))
  filter_upwards [hFfin] with x hx
  intro j
  exact lt_of_le_of_lt (enorm_le_ellNorm hs (fun j => g j x) j) hx

/-- Along a subsequence, an `ℝ≥0∞`-valued sequence whose integrals tend to `0` tends to `0`
almost everywhere. -/
private lemma exists_subseq_tendsto_ae_zero {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {F : ℕ → Y → ℝ≥0∞} (hF : ∀ k, Measurable (F k))
    (h : Tendsto (fun k => ∫⁻ y, F k y ∂ν) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ y ∂ν, Tendsto (fun n => F (φ n) y) atTop (𝓝 0) := by
  classical
  have hgeo : ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric_add_one]
    norm_num
  have hex : ∀ n : ℕ, ∃ k, n ≤ k ∧
      ∫⁻ y, F k y ∂ν < (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
      ENNReal.pow_pos (by norm_num) _
    have hev : ∀ᶠ k in atTop, ∫⁻ y, F k y ∂ν < (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
      h.eventually (eventually_lt_nhds hpos)
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop n))
    exact ⟨k, (hk k le_rfl).2, (hk k le_rfl).1⟩
  choose φ hφge hφlt using hex
  have hφtop : Tendsto φ atTop atTop := tendsto_atTop_mono hφge tendsto_id
  refine ⟨φ, hφtop, ?_⟩
  have hsum : ∑' n : ℕ, ∫⁻ y, F (φ n) y ∂ν ≤
      ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
    ENNReal.tsum_le_tsum fun n => le_of_lt (hφlt n)
  have htsum_ne : ∑' n : ℕ, ∫⁻ y, F (φ n) y ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top hgeo hsum
  have hlint : ∫⁻ y, ∑' n, F (φ n) y ∂ν = ∑' n, ∫⁻ y, F (φ n) y ∂ν :=
    lintegral_tsum fun n => (hF (φ n)).aemeasurable
  have hae : ∀ᵐ y ∂ν, (∑' n, F (φ n) y) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun n => hF (φ n)) ?_
    rw [hlint]
    exact htsum_ne
  filter_upwards [hae] with y hy
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne

/-- Along a subsequence, if a mixed norm tends to `0`, then the pointwise `ellNorm`s tend to `0`
almost everywhere. -/
private lemma exists_subseq_ellNorm_tendsto_zero {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s)
    {K : ℕ → ℕ → Y → ℂ} (hKm : ∀ k j, Measurable (K k j))
    (h : Tendsto (fun k => OMA.S_mo_364687.mixedNorm ν q s (K k)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ y ∂ν, ∀ j, Tendsto (fun n => ‖K (φ n) j y‖ₑ) atTop (𝓝 0) := by
  classical
  let F : ℕ → Y → ℝ≥0∞ := fun k y => OMA.S_mo_364687.ellNorm s (fun j => K k j y)
  have hFm : ∀ k, Measurable (F k) := fun k => ellNorm_measurable fun j => hKm k j
  have hcoord : ∀ (φ : ℕ → ℕ), (∀ᵐ y ∂ν, Tendsto (fun n => F (φ n) y) atTop (𝓝 0)) →
      ∀ᵐ y ∂ν, ∀ j, Tendsto (fun n => ‖K (φ n) j y‖ₑ) atTop (𝓝 0) := by
    intro φ hφ
    filter_upwards [hφ] with y hy
    intro j
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy
      (zero_le) (fun n => enorm_le_ellNorm hs (fun j => K (φ n) j y) j)
  by_cases hqtop : q = ⊤
  · have hFtop : ∀ k, OMA.S_mo_364687.mixedNorm ν q s (K k) = essSup (F k) ν := by
      intro k
      rw [OMA.S_mo_364687.mixedNorm, if_pos hqtop]
    rw [funext hFtop] at h
    have hex : ∀ n : ℕ, ∃ k, n ≤ k ∧ essSup (F k) ν ≤ (1 / 2 : ℝ≥0∞) ^ n := by
      intro n
      have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ n := ENNReal.pow_pos (by norm_num) n
      have hev : ∀ᶠ k in atTop, essSup (F k) ν < (1 / 2 : ℝ≥0∞) ^ n :=
        h.eventually (eventually_lt_nhds hpos)
      obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hev.and (Filter.eventually_ge_atTop n))
      exact ⟨k, (hk k le_rfl).2, le_of_lt (hk k le_rfl).1⟩
    choose ψ hψge hψle using hex
    have hψtop : Tendsto ψ atTop atTop := tendsto_atTop_mono hψge tendsto_id
    refine ⟨ψ, hψtop, hcoord ψ ?_⟩
    have hb : ∀ᵐ y ∂ν, ∀ n, F (ψ n) y ≤ (1 / 2 : ℝ≥0∞) ^ n := by
      have hall : ∀ n, ∀ᵐ y ∂ν, F (ψ n) y ≤ (1 / 2 : ℝ≥0∞) ^ n := fun n =>
        (ae_le_essSup (μ := ν) (f := F (ψ n))).mono fun y hy => hy.trans (hψle n)
      exact ae_all_iff.mpr hall
    have hgeo2 : ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n ≠ ⊤ := by
      rw [ENNReal.tsum_geometric]
      norm_num
    filter_upwards [hb] with y hy
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top
      (ne_top_of_le_ne_top hgeo2 (ENNReal.tsum_le_tsum hy))
  · have hqpos : 0 < q.toReal := toReal_pos_of_one_le hq hqtop
    have hval : ∀ k, OMA.S_mo_364687.mixedNorm ν q s (K k)
        = (∫⁻ y, (F k y) ^ q.toReal ∂ν) ^ (1 / q.toReal) := by
      intro k
      rw [OMA.S_mo_364687.mixedNorm, if_neg hqtop]
    have h' : Tendsto (fun k => (∫⁻ y, (F k y) ^ q.toReal ∂ν) ^ (1 / q.toReal)) atTop (𝓝 0) := by
      simpa [hval] using h
    clear h
    have hrw : ∀ k, ((∫⁻ y, (F k y) ^ q.toReal ∂ν) ^ (1 / q.toReal)) ^ q.toReal
        = ∫⁻ y, (F k y) ^ q.toReal ∂ν := by
      intro k
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hqpos), ENNReal.rpow_one]
    have h2 : Tendsto (fun k => (∫⁻ y, (F k y) ^ q.toReal ∂ν)) atTop (𝓝 0) := by
      have hcont := (ENNReal.continuous_rpow_const (y := q.toReal)).tendsto (0 : ℝ≥0∞)
      have h3 := hcont.comp h'
      rw [ENNReal.zero_rpow_of_pos hqpos] at h3
      simpa only [Function.comp_def, hrw] using h3
    obtain ⟨φ, hφtop, hφae⟩ := exists_subseq_tendsto_ae_zero ν
      (fun k => (hFm k).pow_const _) h2
    refine ⟨φ, hφtop, hcoord φ ?_⟩
    have h4 : ∀ᵐ y ∂ν, Tendsto (fun n => ((F (φ n) y) ^ q.toReal) ^ q.toReal⁻¹)
        atTop (𝓝 0) := by
      have hcont := (ENNReal.continuous_rpow_const (y := q.toReal⁻¹)).tendsto (0 : ℝ≥0∞)
      filter_upwards [hφae] with y hy
      have h5 := hcont.comp hy
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hqpos)] using h5
    filter_upwards [h4] with y hy
    have hrw2 : ∀ n, ((F (φ n) y) ^ q.toReal) ^ q.toReal⁻¹ = F (φ n) y := by
      intro n
      rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (ne_of_gt hqpos), ENNReal.rpow_one]
    simpa only [hrw2] using hy

/-- Pointwise liminf bound: if `a ≤ b n + e n` for all `n` and `e n → 0`, then `a` is bounded by the
monotone sup of the eventual infima of `min (b n) a`. -/
private lemma le_iSup_iInf_min {a : ℝ≥0∞} (ha : a ≠ ⊤) {b e : ℕ → ℝ≥0∞}
    (he : Tendsto e atTop (𝓝 0)) (hbe : ∀ n, a ≤ b n + e n) :
    a ≤ ⨆ k, ⨅ n, ⨅ (_ : k ≤ n), min (b n) a := by
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨c', hcc', hc'a⟩ := exists_between hc
  have hcfin : c' ≠ ⊤ := ne_top_of_lt hc'a
  have hlt : 0 < a.toReal - c'.toReal := by
    have h1 : c'.toReal < a.toReal := (ENNReal.toReal_lt_toReal hcfin ha).mpr hc'a
    exact sub_pos.mpr h1
  have hev : ∀ᶠ n in atTop, c' ≤ min (b n) a := by
    have hsmall : ∀ᶠ n in atTop, e n < ENNReal.ofReal (a.toReal - c'.toReal) :=
      he.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr hlt))
    refine hsmall.mono fun n hn => ?_
    have key : c' ≤ b n := by
      by_contra hcon
      rw [not_le] at hcon
      have hsum : c' + ENNReal.ofReal (a.toReal - c'.toReal) = a := by
        have h1 : ENNReal.ofReal c'.toReal = c' := ENNReal.ofReal_toReal hcfin
        have h2 : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal ha
        calc c' + ENNReal.ofReal (a.toReal - c'.toReal)
            = ENNReal.ofReal c'.toReal + ENNReal.ofReal (a.toReal - c'.toReal) := by rw [h1]
          _ = ENNReal.ofReal (c'.toReal + (a.toReal - c'.toReal)) := by
              rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (le_of_lt hlt)]
          _ = ENNReal.ofReal a.toReal := by
              rw [show c'.toReal + (a.toReal - c'.toReal) = a.toReal from by ring]
          _ = a := h2
      have hlt2 : b n + e n < c' + ENNReal.ofReal (a.toReal - c'.toReal) :=
        ENNReal.add_lt_add hcon hn
      rw [hsum] at hlt2
      exact absurd (hbe n) (not_le.mpr hlt2)
    exact le_min key hc'a.le
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev
  exact lt_of_lt_of_le hcc' ((le_iInf fun n => le_iInf fun hkn => hk n hkn).trans
    (le_iSup (fun k => ⨅ n, ⨅ (_ : k ≤ n), min (b n) a) k))


/-- Snapping a real number towards zero to the grid of mesh `1/k`. -/
private noncomputable def snapCoord (k : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then (⌊(k : ℝ) * x⌋ : ℝ) / (k : ℝ)
  else -((⌊(k : ℝ) * (-x)⌋ : ℝ) / (k : ℝ))

/-- Snapping a complex number towards zero to the grid of mesh `1/k`. -/
private noncomputable def snapC (k : ℕ) (z : ℂ) : ℂ :=
  (snapCoord k z.re : ℂ) + (snapCoord k z.im : ℂ) * Complex.I

/-- The finite set of grid values reachable from `‖z‖ ≤ k`. -/
private noncomputable def snapBox (k : ℕ) : Finset ℂ :=
  ((Finset.Icc (-(((k : ℤ) * (k : ℤ)) + 1)) (((k : ℤ) * (k : ℤ)) + 1)).product
    (Finset.Icc (-(((k : ℤ) * (k : ℤ)) + 1)) (((k : ℤ) * (k : ℤ)) + 1))).image
    (fun p : ℤ × ℤ => ((p.1 : ℝ) / (k : ℝ) : ℂ) + ((p.2 : ℝ) / (k : ℝ) : ℂ) * Complex.I)

private lemma snapCoord_abs_le (k : ℕ) (x : ℝ) : |snapCoord k x| ≤ |x| := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [snapCoord]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hx : 0 ≤ x
  · rw [snapCoord, if_pos hx]
    have h1 : (0 : ℝ) ≤ ((⌊(k : ℝ) * x⌋ : ℤ) : ℝ) := by
      exact_mod_cast (Int.floor_nonneg.mpr (mul_nonneg hkpos.le hx) : (0 : ℤ) ≤ ⌊(k : ℝ) * x⌋)
    have h2 : ((⌊(k : ℝ) * x⌋ : ℤ) : ℝ) ≤ (k : ℝ) * x := Int.floor_le _
    rw [abs_of_nonneg (div_nonneg h1 hkpos.le), abs_of_nonneg hx, div_le_iff₀ hkpos]
    linarith
  · rw [snapCoord, if_neg hx]
    have hxneg : x < 0 := not_le.mp hx
    have hy : 0 ≤ -x := by linarith
    have h1 : (0 : ℝ) ≤ ((⌊(k : ℝ) * (-x)⌋ : ℤ) : ℝ) := by
      exact_mod_cast (Int.floor_nonneg.mpr (mul_nonneg hkpos.le hy) : (0 : ℤ) ≤ ⌊(k : ℝ) * (-x)⌋)
    have h2 : ((⌊(k : ℝ) * (-x)⌋ : ℤ) : ℝ) ≤ (k : ℝ) * (-x) := Int.floor_le _
    rw [abs_neg, abs_of_nonneg (div_nonneg h1 hkpos.le), abs_of_neg hxneg, div_le_iff₀ hkpos]
    linarith

private lemma snapCoord_sub_le (k : ℕ) (x : ℝ) (hk : 1 ≤ k) :
    |snapCoord k x - x| ≤ 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk)
    exact this
  by_cases hx : 0 ≤ x
  · rw [snapCoord, if_pos hx]
    have h1 := Int.floor_le ((k : ℝ) * x)
    have h2 := (Int.lt_floor_add_one ((k : ℝ) * x)).le
    have hb : |((⌊(k : ℝ) * x⌋ : ℤ) : ℝ) - (k : ℝ) * x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [show ((⌊(k : ℝ) * x⌋ : ℤ) : ℝ) / (k : ℝ) - x
        = (((⌊(k : ℝ) * x⌋ : ℤ) : ℝ) - (k : ℝ) * x) / (k : ℝ) from by field_simp]
    rw [abs_div, abs_of_pos hkpos]
    exact div_le_div_of_nonneg_right hb hkpos.le
  · rw [snapCoord, if_neg hx]
    have hxneg : x < 0 := not_le.mp hx
    have h1 := Int.floor_le ((k : ℝ) * (-x))
    have h2 := (Int.lt_floor_add_one ((k : ℝ) * (-x))).le
    have hb : |((⌊(k : ℝ) * (-x)⌋ : ℤ) : ℝ) - (k : ℝ) * (-x)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [show -(((⌊(k : ℝ) * (-x)⌋ : ℤ) : ℝ) / (k : ℝ)) - x
        = -((((⌊(k : ℝ) * (-x)⌋ : ℤ) : ℝ) - (k : ℝ) * (-x)) / (k : ℝ)) from by
      field_simp
      ring]
    rw [abs_neg, abs_div, abs_of_pos hkpos]
    exact div_le_div_of_nonneg_right hb hkpos.le

private lemma snapC_re (k : ℕ) (z : ℂ) : (snapC k z).re = snapCoord k z.re := by
  simp [snapC]

private lemma snapC_im (k : ℕ) (z : ℂ) : (snapC k z).im = snapCoord k z.im := by
  simp [snapC]

private lemma snapC_norm_le (k : ℕ) (z : ℂ) : ‖snapC k z‖ ≤ ‖z‖ := by
  have hs : Complex.normSq (snapC k z) ≤ Complex.normSq z := by
    rw [Complex.normSq_apply, Complex.normSq_apply, snapC_re, snapC_im]
    have h1 := snapCoord_abs_le k z.re
    have h2 := snapCoord_abs_le k z.im
    have h1' : (snapCoord k z.re) ^ 2 ≤ (z.re) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2' : (snapCoord k z.im) ^ 2 ≤ (z.im) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith
  rw [Complex.norm_def, Complex.norm_def]
  exact Real.sqrt_le_sqrt hs

private lemma snapCoord_tendsto (x : ℝ) : Tendsto (fun k : ℕ => snapCoord k x) atTop (𝓝 x) := by
  have h := squeeze_zero_norm' (f := fun k : ℕ => snapCoord k x - x)
    (a := fun k : ℕ => 1 / (k : ℝ)) (t₀ := atTop) ?_ ?_
  · simpa [sub_add_cancel] using h.add (tendsto_const_nhds (x := x))
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    simpa [Real.norm_eq_abs] using snapCoord_sub_le k x hk
  · have := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using this

private lemma snapC_tendsto (z : ℂ) : Tendsto (fun k : ℕ => snapC k z) atTop (𝓝 z) := by
  have hre : Tendsto (fun k : ℕ => ((snapCoord k z.re : ℝ) : ℂ)) atTop (𝓝 ((z.re : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (z.re)).comp (snapCoord_tendsto z.re)
  have him : Tendsto (fun k : ℕ => ((snapCoord k z.im : ℝ) : ℂ) * Complex.I) atTop
      (𝓝 (((z.im : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto (z.im)).comp (snapCoord_tendsto z.im)).mul_const _
  have h := hre.add him
  have hz : ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I = z := Complex.re_add_im z
  simpa [snapC, hz] using h

private lemma measurable_snapCoord (k : ℕ) : Measurable (snapCoord k) := by
  have hcast : Measurable ((↑) : ℤ → ℝ) := measurable_of_countable _
  have h1 : Measurable fun x : ℝ => ((⌊(k : ℝ) * x⌋ : ℤ) : ℝ) :=
    hcast.comp (Measurable.floor (by fun_prop))
  have h2 : Measurable fun x : ℝ => ((⌊(k : ℝ) * (-x)⌋ : ℤ) : ℝ) :=
    hcast.comp (Measurable.floor (by fun_prop))
  unfold snapCoord
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (h1.div_const _) (h2.div_const _).neg

private lemma measurable_snapC (k : ℕ) : Measurable (snapC k) := by
  have h1 : Measurable fun z : ℂ => ((snapCoord k z.re : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_snapCoord k).comp Complex.measurable_re)
  have h2 : Measurable fun z : ℂ => ((snapCoord k z.im : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_snapCoord k).comp Complex.measurable_im)).mul_const _
  exact h1.add h2

private lemma mem_snapBox_floor (k : ℕ) {y : ℝ} (hy : |y| ≤ (k : ℝ)) :
    ⌊(k : ℝ) * y⌋ ∈ Finset.Icc (-(((k : ℤ) * (k : ℤ)) + 1)) (((k : ℤ) * (k : ℤ)) + 1) := by
  have hknn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hy1 : -((k : ℝ)) ≤ y := (abs_le.mp hy).1
  have hy2 : y ≤ (k : ℝ) := (abs_le.mp hy).2
  rw [Finset.mem_Icc]
  constructor
  · have h1 : -((k : ℤ) * (k : ℤ)) ≤ ⌊(k : ℝ) * y⌋ := by
      rw [Int.le_floor]
      push_cast
      have hmul : (k : ℝ) * (-(k : ℝ)) ≤ (k : ℝ) * y := mul_le_mul_of_nonneg_left hy1 hknn
      nlinarith
    omega
  · have h2 : ⌊(k : ℝ) * y⌋ ≤ ((k : ℤ) * (k : ℤ)) := by
      rw [← Int.cast_le (R := ℝ)]
      push_cast
      have h := Int.floor_le ((k : ℝ) * y)
      have hmul : (k : ℝ) * y ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_left hy2 hknn
      nlinarith
    omega

private lemma snapCoord_int_mem (k : ℕ) {x : ℝ} (hx : |x| ≤ (k : ℝ)) :
    (if 0 ≤ x then ⌊(k : ℝ) * x⌋ else -⌊(k : ℝ) * (-x)⌋) ∈
      Finset.Icc (-(((k : ℤ) * (k : ℤ)) + 1)) (((k : ℤ) * (k : ℤ)) + 1) := by
  by_cases h : 0 ≤ x
  · rw [if_pos h]
    exact mem_snapBox_floor k hx
  · rw [if_neg h]
    have hneg : x < 0 := not_le.mp h
    have h2 : |(-x)| ≤ (k : ℝ) := by rw [abs_neg]; exact hx
    have hmem := mem_snapBox_floor k h2
    rw [Finset.mem_Icc] at hmem ⊢
    constructor <;> omega

private lemma snapCoord_eq_div (k : ℕ) (x : ℝ) :
    snapCoord k x = ((if 0 ≤ x then ⌊(k : ℝ) * x⌋ else -⌊(k : ℝ) * (-x)⌋ : ℤ) : ℝ) / (k : ℝ) := by
  by_cases h : 0 ≤ x
  · rw [if_pos h, snapCoord, if_pos h]
  · rw [if_neg h, snapCoord, if_neg h]
    push_cast
    rw [neg_div]

private lemma snapC_mem_snapBox (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ (k : ℝ)) : snapC k z ∈ snapBox k := by
  have hre : |z.re| ≤ (k : ℝ) := le_trans (Complex.abs_re_le_norm z) hz
  have him : |z.im| ≤ (k : ℝ) := le_trans (Complex.abs_im_le_norm z) hz
  refine Finset.mem_image.mpr ⟨((if 0 ≤ z.re then ⌊(k : ℝ) * z.re⌋ else -⌊(k : ℝ) * (-z.re)⌋),
    (if 0 ≤ z.im then ⌊(k : ℝ) * z.im⌋ else -⌊(k : ℝ) * (-z.im)⌋)), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨snapCoord_int_mem k hre, snapCoord_int_mem k him⟩
  · by_cases h1 : 0 ≤ z.re <;> by_cases h2 : 0 ≤ z.im <;>
      simp [snapC, snapCoord, h1, h2] <;> ring


/-- A version of the monotone-limit bound where the pointwise domination holds only almost
everywhere, and where `g` is pointwise bounded by the limit. -/
private lemma mixedNorm_iSup_le' {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s)
    {g : ℕ → X → ℂ} {u : ℕ → ℕ → X → ℝ≥0∞}
    (hu_top : ∀ k j x, u k j x ≠ ⊤) (hu_meas : ∀ k j, Measurable (u k j))
    (hu_mono : ∀ j x, Monotone (fun k => u k j x))
    (hgfin : ∀ j x, ‖g j x‖ₑ ≠ ⊤)
    (hu_ub : ∀ k j x, u k j x ≤ ‖g j x‖ₑ)
    (hu_sup : ∀ᵐ x ∂μ, ∀ j, ‖g j x‖ₑ ≤ ⨆ k, u k j x)
    (C : ℝ≥0∞)
    (h : ∀ k, OMA.S_mo_364687.mixedNorm μ q s (fun j x => ((u k j x).toReal : ℂ)) ≤ C) :
    OMA.S_mo_364687.mixedNorm μ q s g ≤ C := by
  have hsupfin : ∀ j x, (⨆ k, u k j x) ≠ ⊤ := fun j x =>
    ne_top_of_le_ne_top (hgfin j x) (iSup_le fun k => hu_ub k j x)
  have hmix : OMA.S_mo_364687.mixedNorm μ q s g ≤
      OMA.S_mo_364687.mixedNorm μ q s (fun j x => (((⨆ k, u k j x)).toReal : ℂ)) := by
    refine mixedNorm_mono_ae hq hs ?_
    filter_upwards [hu_sup] with x hx
    intro j
    rw [enorm_ofReal_toReal (hsupfin j x)]
    exact hx j
  refine hmix.trans ?_
  refine mixedNorm_iSup_le μ hq hs hu_top hu_meas hu_mono ?_ C h
  intro j x
  exact (enorm_ofReal_toReal (hsupfin j x)).symm

private lemma mixedNorm_le_of_ae_sub {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {q s : ℝ≥0∞} (hq : 1 ≤ q) (hs : 1 ≤ s) (C : ℝ≥0∞)
    {g : ℕ → Y → ℂ} {gk E : ℕ → ℕ → Y → ℂ}
    (hgm : ∀ j, Measurable (g j)) (hgkm : ∀ k j, Measurable (gk k j))
    (hbound : ∀ k, OMA.S_mo_364687.mixedNorm ν q s (gk k) ≤ C) (hCfin : C < ⊤)
    (hconv : ∀ᵐ y ∂ν, ∀ j, Tendsto (fun k => ‖E k j y‖ₑ) atTop (𝓝 0))
    (hsub : ∀ k j y, ‖g j y‖ₑ ≤ ‖gk k j y‖ₑ + ‖E k j y‖ₑ) :
    OMA.S_mo_364687.mixedNorm ν q s g ≤ C := by
  classical
  have hgk_ae : ∀ᵐ y ∂ν, ∀ k j, ‖gk k j y‖ₑ < ⊤ :=
    ae_all_iff.mpr fun k => mixedNorm_ae_finite ν hq hs (hgkm k) (lt_of_le_of_lt (hbound k) hCfin)
  have hE_ae : ∀ᵐ y ∂ν, ∀ j, ∃ K, ∀ k ≥ K, ‖E k j y‖ₑ < ⊤ := by
    have h1 : ∀ j, ∀ᵐ y ∂ν, ∃ K, ∀ k ≥ K, ‖E k j y‖ₑ < ⊤ := fun j => by
      have h2 : ∀ᵐ y ∂ν, Tendsto (fun k => ‖E k j y‖ₑ) atTop (𝓝 0) :=
        hconv.mono fun y hy => hy j
      filter_upwards [h2] with y hy
      have hev : ∀ᶠ k in atTop, ‖E k j y‖ₑ < ⊤ :=
        (hy.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))).mono
          fun k hk => lt_trans hk ENNReal.one_lt_top
      exact Filter.eventually_atTop.mp hev
    exact ae_all_iff.mpr h1
  have hfin_g : ∀ᵐ y ∂ν, ∀ j, ‖g j y‖ₑ < ⊤ := by
    filter_upwards [hgk_ae, hE_ae] with y h1 h2
    intro j
    obtain ⟨K, hK⟩ := h2 j
    exact lt_of_le_of_lt (hsub K j y)
      (ENNReal.add_lt_top.mpr ⟨h1 K j, hK K le_rfl⟩)
  let g' : ℕ → Y → ℂ := fun j y => if ‖g j y‖ₑ < ⊤ then g j y else 0
  let gk' : ℕ → ℕ → Y → ℂ := fun k j y => if ‖gk k j y‖ₑ < ⊤ then gk k j y else 0
  have hg'_fin : ∀ j y, ‖g' j y‖ₑ < ⊤ := by
    intro j y
    simp only [g']
    split_ifs with h
    · exact h
    · simp
  have hgk'_fin : ∀ k j y, ‖gk' k j y‖ₑ < ⊤ := by
    intro k j y
    simp only [gk']
    split_ifs with h
    · exact h
    · simp
  have hg'_meas : ∀ j, Measurable (g' j) := by
    intro j
    simp only [g']
    exact Measurable.ite (measurableSet_lt (hgm j).enorm measurable_const) (hgm j) measurable_const
  have hgk'_meas : ∀ k j, Measurable (gk' k j) := by
    intro k j
    simp only [gk']
    exact Measurable.ite (measurableSet_lt (hgkm k j).enorm measurable_const) (hgkm k j)
      measurable_const
  have hg'_eq : ∀ j, g' j =ᵐ[ν] g j := by
    intro j
    filter_upwards [hfin_g] with y hy
    simp only [g', if_pos (hy j)]
  have hgk'_eq : ∀ k j, gk' k j =ᵐ[ν] gk k j := by
    intro k j
    filter_upwards [hgk_ae] with y hy
    simp only [gk', if_pos (hy k j)]
  let u : ℕ → ℕ → Y → ℝ≥0∞ := fun k j y =>
    ⨅ n, ⨅ (_ : k ≤ n), min (‖gk' n j y‖ₑ) ‖g' j y‖ₑ
  have hu_top : ∀ k j y, u k j y ≠ ⊤ := by
    intro k j y
    refine ne_top_of_le_ne_top (ne_of_lt (hg'_fin j y)) ?_
    refine (iInf_le (fun n => ⨅ (_ : k ≤ n), min (‖gk' n j y‖ₑ) ‖g' j y‖ₑ) k).trans ?_
    rw [iInf_pos le_rfl]
    exact min_le_right _ _
  have hu_meas : ∀ k j, Measurable (u k j) := by
    intro k j
    refine Measurable.iInf fun n => ?_
    by_cases h : k ≤ n
    · have heq : (fun y => ⨅ (_ : k ≤ n), min (‖gk' n j y‖ₑ) ‖g' j y‖ₑ)
          = fun y => min (‖gk' n j y‖ₑ) ‖g' j y‖ₑ := by
        funext y; simp [h]
      rw [heq]
      exact Measurable.min (hgk'_meas n j).enorm (hg'_meas j).enorm
    · have heq : (fun y => ⨅ (_ : k ≤ n), min (‖gk' n j y‖ₑ) ‖g' j y‖ₑ) = fun _ => ⊤ := by
        funext y; simp [h]
      rw [heq]
      exact measurable_const
  have hu_mono : ∀ j y, Monotone (fun k => u k j y) := by
    intro j y k k' hkk'
    refine iInf_mono fun n => ?_
    by_cases h : k' ≤ n
    · have h2 : k ≤ n := le_trans hkk' h
      simp [h, h2]
    · have hz : (⨅ (_ : k' ≤ n), min (‖gk' n j y‖ₑ) ‖g' j y‖ₑ) = ⊤ := by simp [h]
      rw [hz]
      exact le_top
  have hu_ub : ∀ k j y, u k j y ≤ ‖g' j y‖ₑ := fun k j y =>
    (iInf_le (fun n => ⨅ (_ : k ≤ n), min (‖gk' n j y‖ₑ) ‖g' j y‖ₑ) k).trans
      (by rw [iInf_pos le_rfl]; exact min_le_right _ _)
  have hu_sup : ∀ᵐ y ∂ν, ∀ j, ‖g' j y‖ₑ ≤ ⨆ k, u k j y := by
    have hsub' : ∀ᵐ y ∂ν, ∀ k j, ‖g' j y‖ₑ ≤ ‖gk' k j y‖ₑ + ‖E k j y‖ₑ := by
      have h1 : ∀ᵐ y ∂ν, ∀ j, g' j y = g j y := ae_all_iff.mpr hg'_eq
      have h2 : ∀ᵐ y ∂ν, ∀ k j, gk' k j y = gk k j y :=
        ae_all_iff.mpr fun k => ae_all_iff.mpr (hgk'_eq k)
      filter_upwards [h1, h2] with y hy1 hy2
      intro k j
      rw [hy1 j, hy2 k j]
      exact hsub k j y
    filter_upwards [hsub', hconv] with y hy1 hy2
    intro j
    have h := le_iSup_iInf_min (a := ‖g' j y‖ₑ) (b := fun n => ‖gk' n j y‖ₑ)
      (e := fun n => ‖E n j y‖ₑ) (ne_of_lt (hg'_fin j y)) (hy2 j)
      (fun n => hy1 n j)
    simpa [u] using h
  have hbound' : ∀ k, OMA.S_mo_364687.mixedNorm ν q s
      (fun j y => ((u k j y).toReal : ℂ)) ≤ C := by
    intro k
    have h1 : OMA.S_mo_364687.mixedNorm ν q s (fun j y => ((u k j y).toReal : ℂ))
        ≤ OMA.S_mo_364687.mixedNorm ν q s (fun j y => ((‖gk' k j y‖ₑ).toReal : ℂ)) := by
      refine mixedNorm_mono hq hs fun j y => ?_
      rw [enorm_ofReal_toReal (hu_top k j y), enorm_ofReal_toReal (ne_of_lt (hgk'_fin k j y))]
      refine ((iInf_le (fun n => ⨅ (_ : k ≤ n), min (‖gk' n j y‖ₑ) ‖g' j y‖ₑ) k).trans ?_)
      rw [iInf_pos le_rfl]
      exact min_le_left _ _
    have h2 : OMA.S_mo_364687.mixedNorm ν q s (fun j y => ((‖gk' k j y‖ₑ).toReal : ℂ))
        = OMA.S_mo_364687.mixedNorm ν q s (gk' k) :=
      mixedNorm_congr_norm fun j y => enorm_ofReal_toReal (ne_of_lt (hgk'_fin k j y))
    have h3 : OMA.S_mo_364687.mixedNorm ν q s (gk' k) = OMA.S_mo_364687.mixedNorm ν q s (gk k) :=
      mixedNorm_congr_ae (hgk'_eq k)
    rw [h2, h3] at h1
    exact h1.trans (hbound k)
  have hfinal := mixedNorm_iSup_le' ν hq hs hu_top hu_meas hu_mono
    (fun j x => ne_of_lt (hg'_fin j x)) hu_ub hu_sup C hbound'
  rwa [mixedNorm_congr_ae hg'_eq] at hfinal


/-! ### Section 8: Part 2 tooling — general exhaustion, `U`-approximation, and limit passage -/

/-- If the mixed norm is finite (with finite outer exponent), then so is the underlying integral. -/
private lemma lintegral_ellNorm_rpow_lt_top {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) {f : ℕ → X → ℂ}
    (hf : OMA.S_mo_364687.mixedNorm μ p r f < ⊤) :
    ∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal ∂μ < ⊤ := by
  classical
  have hpT : 0 < p.toReal := toReal_pos_of_one_le hp hptop
  have hval : OMA.S_mo_364687.mixedNorm μ p r f
      = (∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal ∂μ)
        ^ (1 / p.toReal) := by
    rw [OMA.S_mo_364687.mixedNorm, if_neg hptop]
  rw [hval] at hf
  by_contra hcon
  rw [not_lt] at hcon
  have htop : (∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal ∂μ) = ⊤ :=
    top_le_iff.mp hcon
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpT)] at hf
  exact absurd hf (not_lt.mpr le_top)

/-- For any nonzero extended nonnegative real there is a natural `n` with `(n+1)⁻¹ < a`. -/
private lemma exists_inv_nat_succ_lt {a : ℝ≥0∞} (ha : a ≠ 0) :
    ∃ n : ℕ, ((↑(n + 1) : ℝ≥0∞))⁻¹ < a := by
  classical
  rcases eq_or_ne a ⊤ with htop | htop
  · exact ⟨0, by rw [htop]; simp⟩
  · have hapos : 0 < a.toReal := ENNReal.toReal_pos ha htop
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hapos
    refine ⟨n, ?_⟩
    have hcast : ((↑(n + 1) : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_num [one_div]
    rw [hcast, ← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hn

/-- The finite-measure exhaustion generated by the pointwise `ellNorm` of `f`. -/
private lemma exists_finite_measure_exhaustion {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) (hr : 1 ≤ r) {f : ℕ → X → ℂ}
    (hfmeas : ∀ j, Measurable (f j)) (hf : OMA.S_mo_364687.mixedNorm μ p r f < ⊤) :
    ∃ U : ℕ → Set X, (∀ k, MeasurableSet (U k)) ∧ (∀ k, μ (U k) < ⊤) ∧ Monotone U ∧
      (∀ x, (∀ j, f j x = 0) ∨ x ∈ ⋃ k, U k) := by
  classical
  have hpT : 0 < p.toReal := toReal_pos_of_one_le hp hptop
  have hInt := lintegral_ellNorm_rpow_lt_top μ hp hptop hf
  set T : ℕ → Set X :=
    fun n => {x : X | ((↑(n + 1) : ℝ≥0∞))⁻¹ < OMA.S_mo_364687.ellNorm r (fun j => f j x)}
    with hTdef
  have hTmeas : ∀ n, MeasurableSet (T n) := fun n =>
    measurableSet_lt measurable_const (ellNorm_measurable hfmeas)
  have hellmeas : Measurable fun x => (OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal :=
    (ellNorm_measurable hfmeas).pow_const _
  have hTfin : ∀ n, μ (T n) < ⊤ := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ((↑(n + 1) : ℝ≥0∞))⁻¹ := by
      rw [ENNReal.inv_pos]
      simp
    have hntop : ((↑(n + 1) : ℝ≥0∞))⁻¹ ≠ ⊤ := by
      rw [ENNReal.inv_ne_top]
      simp
    have hconst : ∫⁻ x in T n, (((↑(n + 1) : ℝ≥0∞))⁻¹) ^ p.toReal ∂μ
        = (((↑(n + 1) : ℝ≥0∞))⁻¹) ^ p.toReal * μ (T n) := MeasureTheory.setLIntegral_const _ _
    have hle : ∫⁻ x in T n, (((↑(n + 1) : ℝ≥0∞))⁻¹) ^ p.toReal ∂μ
        ≤ ∫⁻ x, (OMA.S_mo_364687.ellNorm r (fun j => f j x)) ^ p.toReal ∂μ := by
      refine (MeasureTheory.setLIntegral_mono hellmeas fun x hx => ?_).trans
        (MeasureTheory.setLIntegral_le_lintegral _ _)
      exact ENNReal.rpow_le_rpow hx.le (le_of_lt hpT)
    have hfin : (((↑(n + 1) : ℝ≥0∞))⁻¹) ^ p.toReal * μ (T n) < ⊤ := by
      rw [← hconst]
      exact lt_of_le_of_lt hle hInt
    have hcpos : (0 : ℝ≥0∞) < (((↑(n + 1) : ℝ≥0∞))⁻¹) ^ p.toReal :=
      ENNReal.rpow_pos hpos hntop
    by_contra hcon
    rw [not_lt] at hcon
    have htopT : μ (T n) = ⊤ := top_le_iff.mp hcon
    rw [htopT, ENNReal.mul_top (ne_of_gt hcpos)] at hfin
    exact absurd hfin (not_lt.mpr le_top)
  refine ⟨Set.accumulate T, ?_, ?_, Set.monotone_accumulate, ?_⟩
  · intro k
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hTmeas n
  · intro k
    have hacc : Set.accumulate T k = ⋃ n ∈ Set.Iic k, T n := by
      ext x
      simp only [Set.mem_accumulate, Set.mem_iUnion, Set.mem_Iic, exists_prop]
    rw [hacc]
    exact measure_biUnion_lt_top (Set.finite_Iic k) fun n _ => hTfin n
  · intro x
    by_cases hzero : ∀ j, f j x = 0
    · exact Or.inl hzero
    · refine Or.inr ?_
      rw [Set.iUnion_accumulate]
      have hne : OMA.S_mo_364687.ellNorm r (fun j => f j x) ≠ 0 := by
        intro h0
        exact hzero ((ellNorm_eq_zero_iff hr _).mp h0)
      obtain ⟨n, hn⟩ := exists_inv_nat_succ_lt hne
      exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- The finite-range, `≤ ‖f‖`-dominated approximation of a measurable sequence by finite simple
sequences on a prescribed finite-measure exhaustion, snapped towards zero on the grid `1/k`. -/
private noncomputable def finApproxU {X : Type*} [MeasurableSpace X] (U : ℕ → Set X)
    (f : ℕ → X → ℂ) (k j : ℕ) (x : X) : ℂ := by
  classical
  exact if j < k ∧ x ∈ U k ∧ ‖f j x‖ ≤ (k : ℝ) then snapC k (f j x) else 0

private lemma measurable_finApproxU {X : Type*} [MeasurableSpace X] (U : ℕ → Set X)
    (hU : ∀ k, MeasurableSet (U k)) {f : ℕ → X → ℂ} (hf : ∀ j, Measurable (f j)) :
    ∀ k j, Measurable (finApproxU U f k j) := by
  intro k j
  unfold finApproxU
  refine Measurable.ite ?_ ((measurable_snapC k).comp (hf j)) measurable_const
  by_cases hjk : j < k
  · have hset : {x : X | j < k ∧ x ∈ U k ∧ ‖f j x‖ ≤ (k : ℝ)}
        = {x : X | x ∈ U k ∧ ‖f j x‖ ≤ (k : ℝ)} := by
      ext x
      simp [hjk]
    rw [hset]
    exact (hU k).inter (measurableSet_le (hf j).norm measurable_const)
  · have hset : {x : X | j < k ∧ x ∈ U k ∧ ‖f j x‖ ≤ (k : ℝ)} = (∅ : Set X) := by
      ext x
      simp [hjk]
    rw [hset]
    exact MeasurableSet.empty

private lemma range_finApproxU_finite {X : Type*} [MeasurableSpace X] (U : ℕ → Set X)
    (f : ℕ → X → ℂ) (k j : ℕ) : (Set.range (finApproxU U f k j)).Finite := by
  refine Set.Finite.subset (Set.Finite.insert 0 (Finset.finite_toSet (snapBox k))) ?_
  rintro _ ⟨x, rfl⟩
  unfold finApproxU
  split_ifs with h
  · refine Set.mem_insert_iff.mpr (Or.inr ?_)
    simp only [Finset.mem_coe]
    exact snapC_mem_snapBox k h.2.2
  · exact Set.mem_insert_iff.mpr (Or.inl rfl)

private lemma support_finApproxU {X : Type*} [MeasurableSpace X] (U : ℕ → Set X)
    (f : ℕ → X → ℂ) (k j : ℕ) : Function.support (finApproxU U f k j) ⊆ U k := by
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hcon
  apply hx
  unfold finApproxU
  rw [if_neg]
  rintro ⟨-, hxB, -⟩
  exact hcon hxB

private lemma isFiniteSimpleSeq_finApproxU {X : Type*} [MeasurableSpace X] (U : ℕ → Set X)
    (μ : Measure X) (hU : ∀ k, MeasurableSet (U k)) (hUfin : ∀ k, μ (U k) < ⊤)
    {f : ℕ → X → ℂ} (hf : ∀ j, Measurable (f j)) (k : ℕ) :
    OMA.S_mo_364687.IsFiniteSimpleSeq μ (finApproxU U f k) := by
  refine ⟨⟨k, fun j hj => ?_⟩, fun j => ⟨measurable_finApproxU U hU hf k j,
    range_finApproxU_finite U f k j, ?_⟩⟩
  · funext x
    unfold finApproxU
    rw [if_neg (by rintro ⟨h1, -⟩; omega)]
    rfl
  · exact lt_of_le_of_lt (measure_mono (support_finApproxU U f k j)) (hUfin k)

private lemma norm_finApproxU_le {X : Type*} [MeasurableSpace X] (U : ℕ → Set X)
    (f : ℕ → X → ℂ) (k j : ℕ) (x : X) : ‖finApproxU U f k j x‖ₑ ≤ ‖f j x‖ₑ := by
  unfold finApproxU
  split_ifs with h
  · rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (snapC_norm_le k (f j x))
  · simp

private lemma finApproxU_tendsto {X : Type*} [MeasurableSpace X] (U : ℕ → Set X)
    (hUmono : Monotone U) {f : ℕ → X → ℂ}
    (hcov : ∀ x, (∀ j, f j x = 0) ∨ x ∈ ⋃ k, U k) :
    ∀ x j, Tendsto (fun k : ℕ => finApproxU U f k j x) atTop (𝓝 (f j x)) := by
  intro x j
  rcases hcov x with hzero | hmem
  · have hfun : (fun k : ℕ => finApproxU U f k j x) = fun _ => (0 : ℂ) := by
      funext k
      unfold finApproxU
      by_cases hc : j < k ∧ x ∈ U k ∧ ‖f j x‖ ≤ (k : ℝ)
      · rw [if_pos hc, hzero j]
        simp [snapC, snapCoord]
      · rw [if_neg hc]
    rw [hfun, hzero j]
    exact tendsto_const_nhds
  · obtain ⟨k0, hk0⟩ := Set.mem_iUnion.mp hmem
    have hx : ∀ᶠ k : ℕ in atTop, j < k ∧ x ∈ U k ∧ ‖f j x‖ ≤ (k : ℝ) := by
      have h1 : ∀ᶠ k : ℕ in atTop, j < k := Filter.eventually_gt_atTop j
      have h2 : ∀ᶠ k : ℕ in atTop, x ∈ U k :=
        Filter.eventually_atTop.mpr ⟨k0, fun k hk => hUmono hk hk0⟩
      have h3 : ∀ᶠ k : ℕ in atTop, ‖f j x‖ ≤ (k : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop ‖f j x‖)
      exact h1.and (h2.and h3)
    have heq : (fun k : ℕ => snapC k (f j x)) =ᶠ[atTop]
        (fun k : ℕ => finApproxU U f k j x) := by
      filter_upwards [hx] with k hk
      unfold finApproxU
      rw [if_pos hk]
    exact Tendsto.congr' heq (snapC_tendsto (f j x))

/-- Part 2 of the Riesz–Thorin interpolation theorem: the endpoint bounds extend from finite simple
sequences to all measurable sequences, by dominated finite-simple approximation. -/
private lemma part2 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
    {p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s : ℝ≥0∞} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀) (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    (hr₀ : 1 ≤ r₀) (hs₀ : 1 ≤ s₀) (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁)
    (hp₀_top : p₀ ≠ ⊤) (_hp₁_top : p₁ ≠ ⊤) (hr₀_top : r₀ ≠ ⊤) (_hr₁_top : r₁ ≠ ⊤)
    (hp : OMA.S_mo_364687.IsInterpExp θ p₀ p₁ p) (hq : OMA.S_mo_364687.IsInterpExp θ q₀ q₁ q)
    (hr : OMA.S_mo_364687.IsInterpExp θ r₀ r₁ r) (hs : OMA.S_mo_364687.IsInterpExp θ s₀ s₁ s)
    (A₀ A₁ : ℝ) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (M : (X → ℂ) → (Y → ℂ)) (hM : OMA.S_mo_364687.IsSublinear M)
    (hM₀ : ∀ f, (∀ j, Measurable (f j)) →
      OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤
        ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ f)
    (hM₁ : ∀ f, (∀ j, Measurable (f j)) →
      OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (f j)) ≤
        ENNReal.ofReal A₁ * OMA.S_mo_364687.mixedNorm μ p₁ r₁ f) :
    ∀ f, (∀ j, Measurable (f j)) →
      OMA.S_mo_364687.mixedNorm μ p₀ r₀ f < ⊤ →
      OMA.S_mo_364687.mixedNorm μ p₁ r₁ f < ⊤ →
      OMA.S_mo_364687.mixedNorm ν q s (fun j => M (f j)) ≤
        ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) * OMA.S_mo_364687.mixedNorm μ p r f := by
  intro f hfmeas hf₀fin hf₁fin
  have hp1 : 1 ≤ p := one_le_of_interp hθ0 hθ1 hp₀ hp₁ hp
  have hq1 : 1 ≤ q := one_le_of_interp hθ0 hθ1 hq₀ hq₁ hq
  have hr1 : 1 ≤ r := one_le_of_interp hθ0 hθ1 hr₀ hr₁ hr
  have hs1 : 1 ≤ s := one_le_of_interp hθ0 hθ1 hs₀ hs₁ hs
  have hM₀' : ∀ g, OMA.S_mo_364687.IsFiniteSimpleSeq μ g →
      OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (g j)) ≤
        ENNReal.ofReal A₀ * OMA.S_mo_364687.mixedNorm μ p₀ r₀ g :=
    fun g hg => hM₀ g fun j => (hg.2 j).1
  have hM₁' : ∀ g, OMA.S_mo_364687.IsFiniteSimpleSeq μ g →
      OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (g j)) ≤
        ENNReal.ofReal A₁ * OMA.S_mo_364687.mixedNorm μ p₁ r₁ g :=
    fun g hg => hM₁ g fun j => (hg.2 j).1
  rcases eq_or_ne (ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ)) 0 with hC0 | hC0
  · -- vanishing constant: one endpoint estimate forces the output to vanish
    have hA0 : A₀ = 0 ∨ A₁ = 0 := by
      by_contra hcon
      rw [not_or] at hcon
      obtain ⟨hA0ne, hA1ne⟩ := hcon
      have hp1' : 0 < A₀ := lt_of_le_of_ne hA₀ (Ne.symm hA0ne)
      have hp2 : 0 < A₁ := lt_of_le_of_ne hA₁ (Ne.symm hA1ne)
      have hprod : 0 < A₀ ^ (1 - θ) * A₁ ^ θ :=
        mul_pos (Real.rpow_pos_of_pos hp1' _) (Real.rpow_pos_of_pos hp2 _)
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr hprod)) hC0
    have hLHS0 : OMA.S_mo_364687.mixedNorm ν q s (fun j => M (f j)) = 0 := by
      rcases hA0 with h0 | h0
      · have hz : OMA.S_mo_364687.mixedNorm ν q₀ s₀ (fun j => M (f j)) = 0 := by
          refine le_antisymm ?_ (zero_le)
          have hle := hM₀ f hfmeas
          rw [h0, ENNReal.ofReal_zero, zero_mul] at hle
          exact hle
        exact mixedNorm_eq_zero_of_ae_zero hq1 hs1 (fun j => hM.2.2 _ (hfmeas j))
          ((mixedNorm_eq_zero_iff hq₀ hs₀ (fun j => hM.2.2 _ (hfmeas j))).mp hz)
      · have hz : OMA.S_mo_364687.mixedNorm ν q₁ s₁ (fun j => M (f j)) = 0 := by
          refine le_antisymm ?_ (zero_le)
          have hle := hM₁ f hfmeas
          rw [h0, ENNReal.ofReal_zero, zero_mul] at hle
          exact hle
        exact mixedNorm_eq_zero_of_ae_zero hq1 hs1 (fun j => hM.2.2 _ (hfmeas j))
          ((mixedNorm_eq_zero_iff hq₁ hs₁ (fun j => hM.2.2 _ (hfmeas j))).mp hz)
    rw [hLHS0, hC0, zero_mul]
  rcases eq_or_ne (OMA.S_mo_364687.mixedNorm μ p r f) ⊤ with htT | htT
  · rw [show ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) * OMA.S_mo_364687.mixedNorm μ p r f = ⊤
        from by rw [htT, ENNReal.mul_top hC0]]
    exact le_top
  -- main case: build the finite-simple approximation and pass to the limit
  obtain ⟨U, hUmeas, hUfin, hUmono, hUcov⟩ :=
    exists_finite_measure_exhaustion (p := p₀) (r := r₀) μ hp₀ hp₀_top hr₀ hfmeas hf₀fin
  set fk : ℕ → ℕ → X → ℂ := fun k j x => finApproxU U f k j x with hfkdef
  have hfkmeas : ∀ k j, Measurable (fk k j) := fun k j =>
    measurable_finApproxU U hUmeas hfmeas k j
  have hfktendsto : ∀ᵐ x ∂μ, ∀ j, Tendsto (fun k => fk k j x) atTop (𝓝 (f j x)) :=
    Filter.Eventually.of_forall fun x => finApproxU_tendsto U hUmono hUcov x
  have hfk_le : ∀ k j x, ‖fk k j x‖ₑ ≤ ‖f j x‖ₑ := fun k j x => norm_finApproxU_le U f k j x
  have hbound : ∀ k, OMA.S_mo_364687.mixedNorm ν q s (fun j => M (fk k j)) ≤
      ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) * OMA.S_mo_364687.mixedNorm μ p r f := by
    intro k
    have h1 := part1 μ ν hθ0 hθ1 hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁ hp hq hr hs A₀ A₁ hA₀ hA₁
      M hM hM₀' hM₁' (fk k) (isFiniteSimpleSeq_finApproxU U μ hUmeas hUfin hfmeas k)
    exact h1.trans (mul_le_mul' le_rfl (mixedNorm_mono hp1 hr1 (fun j x => hfk_le k j x)))
  set E : ℕ → ℕ → Y → ℂ := fun k j y => M (fun x => fk k j x - f j x) y with hEdef
  have hEmeas : ∀ k j, Measurable (E k j) := fun k j =>
    hM.2.2 _ ((hfkmeas k j).sub (hfmeas j))
  have hmix0 : Tendsto (fun k =>
      OMA.S_mo_364687.mixedNorm μ p₀ r₀ (fun j x => fk k j x - f j x)) atTop (𝓝 0) :=
    mixedNorm_tendsto_sub μ hp₀ hr₀ hr₀_top hp₀_top hfmeas hf₀fin hfkmeas hfktendsto
      (fun k j x => (hfk_le k j x).trans (by
        calc ‖f j x‖ₑ = 1 * ‖f j x‖ₑ := (one_mul _).symm
          _ ≤ 3 * ‖f j x‖ₑ := by gcongr; norm_num))
  have hlim : Tendsto (fun k => OMA.S_mo_364687.mixedNorm ν q₀ s₀ (E k)) atTop (𝓝 0) := by
    have hb : Tendsto (fun k => ENNReal.ofReal A₀ *
        OMA.S_mo_364687.mixedNorm μ p₀ r₀ (fun j x => fk k j x - f j x)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hmix0
        (Or.inr (ENNReal.ofReal_ne_top (r := A₀)))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun k => zero_le) fun k => ?_
    exact hM₀ (fun j x => fk k j x - f j x) fun j => (hfkmeas k j).sub (hfmeas j)
  obtain ⟨φ, hφmono, hφconv⟩ := exists_subseq_ellNorm_tendsto_zero ν hq₀ hs₀ hEmeas hlim
  refine mixedNorm_le_of_ae_sub ν hq1 hs1
    (ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) * OMA.S_mo_364687.mixedNorm μ p r f)
    (fun j => hM.2.2 _ (hfmeas j)) (fun n j => hM.2.2 _ (hfkmeas (φ n) j))
    (fun n => hbound (φ n)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr htT))
    (E := fun n j y => E (φ n) j y) hφconv
    (fun n j y => ?_)
  have h1 := hM.1 (fk (φ n) j) (fun x => f j x - fk (φ n) j x) y
  have h2 : (fk (φ n) j + fun x => f j x - fk (φ n) j x) = f j := by
    funext x
    simp only [Pi.add_apply]
    ring
  rw [h2] at h1
  have hsign' : ‖M (fun x => f j x - fk (φ n) j x) y‖ =
      ‖M (fun x => fk (φ n) j x - f j x) y‖ := by
    have h3 := hM.2.1 (-1 : ℂ) (fun x => fk (φ n) j x - f j x) y
    have h4 : (fun x => (-1 : ℂ) * (fk (φ n) j x - f j x))
        = fun x => f j x - fk (φ n) j x := by
      funext x
      ring
    rw [h4] at h3
    simpa using h3
  have hsign : ‖M (fun x => f j x - fk (φ n) j x) y‖ₑ = ‖E (φ n) j y‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, hsign', hEdef]
  calc ‖M (f j) y‖ₑ = ENNReal.ofReal ‖M (f j) y‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖M (fk (φ n) j) y‖ +
          ‖M (fun x => f j x - fk (φ n) j x) y‖) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal ‖M (fk (φ n) j) y‖ +
          ENNReal.ofReal ‖M (fun x => f j x - fk (φ n) j x) y‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ = ‖M (fk (φ n) j) y‖ₑ + ‖E (φ n) j y‖ₑ := by simp only [ofReal_norm, hsign]

/-! ### Section 9: Assembly of the vector-valued Riesz–Thorin interpolation theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_364687.main := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ μ ν _ p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s θ hθ0 hθ1
      hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁ hp hq hr hs A₀ A₁ hA₀ hA₁ M hM hM₀ hM₁
    exact part1 μ ν hθ0 hθ1 hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁ hp hq hr hs A₀ A₁ hA₀ hA₁
      M hM hM₀ hM₁
  · intro X Y _ _ μ ν _ p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s θ hθ0 hθ1
      hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁ hp₀_top hp₁_top hr₀_top hr₁_top hp hq hr hs
      A₀ A₁ hA₀ hA₁ M hM hM₀ hM₁
    exact part2 μ ν hθ0 hθ1 hp₀ hq₀ hp₁ hq₁ hr₀ hs₀ hr₁ hs₁ hp₀_top hp₁_top hr₀_top
      hr₁_top hp hq hr hs A₀ A₁ hA₀ hA₁ M hM hM₀ hM₁
