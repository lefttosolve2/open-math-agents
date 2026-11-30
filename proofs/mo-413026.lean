import OMAStatements.S_mo_413026

open OMA.S_mo_413026 MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace EntropyBregman

lemma entropyBregman_of_ne_zero (p q : ℝ≥0) (hq : q ≠ 0) :
    entropyBregman p q = (q : ℝ≥0∞) * ENNReal.ofReal (klFun ((p / q : ℝ≥0) : ℝ)) := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [entropyBregman, if_neg hq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (p := (q : ℝ)) q.2]
  unfold entropyDensity klFun
  rw [Real.deriv_mul_log hqr, NNReal.coe_div]
  congr 1
  by_cases hp : p = 0
  · simp [hp]; ring
  · rw [Real.log_div (by exact_mod_cast hp) hqr]
    field_simp
    ring

lemma entropyBregman_measurable {α : Type*} [MeasurableSpace α] {p q : α → ℝ≥0}
    (hp : Measurable p) (hq : Measurable q) : Measurable (fun x ↦ entropyBregman (p x) (q x)) := by
  have h :
      (fun x ↦ entropyBregman (p x) (q x)) =
        fun x ↦ if q x = 0 then (if p x = 0 then 0 else ∞)
          else (q x : ℝ≥0∞) * ENNReal.ofReal (klFun (((p x / q x : ℝ≥0)) : ℝ)) := by
    funext x
    by_cases hx : q x = 0
    · simp [entropyBregman, hx]
    · simpa only [if_neg hx] using entropyBregman_of_ne_zero (p x) (q x) hx
  rw [h]
  exact Measurable.ite (hq (measurableSet_singleton 0)) (Measurable.ite
    (hp (measurableSet_singleton 0)) measurable_const measurable_const) (by fun_prop)

end EntropyBregman

open EntropyBregman

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_413026.main := by
  intro α _ base p q hp hq hp₁ hq₁
  let P : α → ℝ≥0∞ := fun x ↦ p x
  let Q : α → ℝ≥0∞ := fun x ↦ q x
  let ratio : α → ℝ≥0∞ := fun x ↦ (p x / q x : ℝ≥0)
  let μ := base.withDensity P
  let ν := base.withDensity Q
  have hp' : Measurable P := by dsimp [P]; fun_prop
  have hq' : Measurable Q := by dsimp [Q]; fun_prop
  have hratio : Measurable ratio := by dsimp [ratio]; fun_prop
  have support (hs : ∀ᵐ x ∂base, p x ≠ 0 → q x ≠ 0) :
      ν.withDensity ratio = μ := by
    change (base.withDensity Q).withDensity ratio = base.withDensity P
    rw [← withDensity_mul base hq' hratio]
    apply withDensity_congr_ae
    filter_upwards [hs] with x hx
    have h : q x * (p x / q x) = p x := by
      by_cases he : q x = 0
      · have : p x = 0 := by by_contra h; exact hx h he
        simp [he, this]
      · rw [mul_comm, div_mul_cancel₀ _ he]
    simp only [Pi.mul_apply, Q, P, ratio, ← ENNReal.coe_mul, h]
  have : IsFiniteMeasure μ := ⟨by simpa [μ, P, withDensity_apply] using hp₁.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure ν := ⟨by simpa [ν, Q, withDensity_apply] using hq₁.trans_lt ENNReal.one_lt_top⟩
  change klDiv μ ν = _
  by_cases hac : μ ≪ ν
  · have hnzν : ∀ᵐ x ∂ν, q x ≠ 0 :=
      (ae_withDensity_iff' hq'.aemeasurable).mpr (ae_of_all _ (by simp [Q]))
    have hnzμ : ∀ᵐ x ∂μ, q x ≠ 0 := hac.ae_le hnzν
    have hs : ∀ᵐ x ∂base, p x ≠ 0 → q x ≠ 0 := by
      simpa [P] using (ae_withDensity_iff' hp'.aemeasurable).mp hnzμ
    have hrn : μ.rnDeriv ν =ᵐ[ν] ratio := by
      rw [← support hs]
      exact Measure.rnDeriv_withDensity ν hratio
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (klFun (ratio x).toReal) ∂ν :=
        by
          apply lintegral_congr_ae
          filter_upwards [hrn] with x hx
          rw [hx]
      _ = ∫⁻ x, Q x * ENNReal.ofReal (klFun (ratio x).toReal) ∂base :=
        lintegral_withDensity_eq_lintegral_mul base hq' (by fun_prop)
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hs] with x hx
        by_cases he : q x = 0
        · have : p x = 0 := by by_contra h; exact hx h he
          simp [Q, entropyBregman, he, this]
        · simpa [Q, ratio] using (entropyBregman_of_ne_zero (p x) (q x) he).symm
  · rw [klDiv_of_not_ac hac]
    symm
    apply lintegral_eq_top_of_measure_eq_top_ne_zero
      (entropyBregman_measurable hp hq).aemeasurable
    intro hzero
    apply hac
    have hs : ∀ᵐ x ∂base, p x ≠ 0 → q x ≠ 0 := by
      apply ae_iff.mpr
      apply measure_mono_null _ hzero
      intro x hx
      have hpz : p x ≠ 0 := fun h ↦ hx (fun hh ↦ (hh h).elim)
      have hqz : q x = 0 := by
        by_contra h
        exact hx (fun _ ↦ h)
      simp [entropyBregman, hpz, hqz]
    rw [← support hs]
    exact withDensity_absolutelyContinuous ν ratio
