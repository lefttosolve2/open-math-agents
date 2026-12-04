import OMAStatements.S_mo_122273

open MeasureTheory

namespace OMA.X_mo_122273


def Amap (P₁ P₂ : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P₁ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight P₂

lemma Amap_apply (P₁ P₂ p : ℝ × ℝ) : Amap P₁ P₂ p = p.1 • P₁ + p.2 • P₂ := by
  simp [Amap]

lemma Amap_det (P₁ P₂ : ℝ × ℝ) : (Amap P₁ P₂).det = P₁.1 * P₂.2 - P₁.2 * P₂.1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Amap]
  ring

def simplex : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

lemma triangle_eq (P₁ P₂ : ℝ × ℝ) : OMA.S_mo_122273.triangle P₁ P₂ = Amap P₁ P₂ '' simplex := by
  ext x; simp only [OMA.S_mo_122273.triangle, simplex, Set.mem_ofPred_eq, Set.mem_image, Amap_apply, Prod.exists]
  constructor
  · rintro ⟨s, t, h1, h2, h3, rfl⟩; exact ⟨s, t, ⟨h1, h2, h3⟩, rfl⟩
  · rintro ⟨s, t, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨s, t, h1, h2, h3, rfl⟩


lemma simplex_closed : IsClosed simplex := by
  apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
  exact IsClosed.inter (isClosed_le continuous_const continuous_snd)
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

lemma simplex_sub : simplex ⊆ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
  rintro ⟨s, t⟩ ⟨h1, h2, h3⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩

lemma simplex_compact : IsCompact simplex :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset simplex_closed simplex_sub

lemma integral_simplex (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    ∫ p in simplex, f p = ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..(1 - s), f (s, t) := by
  have hm : MeasurableSet simplex := simplex_closed.measurableSet
  have hint : IntegrableOn f simplex := hf.continuousOn.integrableOn_compact simplex_compact
  rw [← integral_indicator hm, Measure.volume_eq_prod,
    integral_prod _ ((integrable_indicator_iff hm).2 hint)]
  have key : (fun s => ∫ t, simplex.indicator f (s, t)) =
      (Set.Icc (0:ℝ) 1).indicator (fun s => ∫ t in (0:ℝ)..(1 - s), f (s, t)) := by
    funext s
    by_cases hs : s ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have h : (fun t => simplex.indicator f (s, t)) =
          (Set.Icc (0:ℝ) (1 - s)).indicator (fun t => f (s, t)) := by
        funext t
        by_cases ht : t ∈ Set.Icc (0:ℝ) (1 - s)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem]
          exact ⟨hs.1, ht.1, by linarith [ht.2]⟩
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
          rintro ⟨_, h2, h3⟩
          exact ht ⟨h2, by simp only at h3; linarith⟩
      rw [h, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith [hs.2]),
        integral_Icc_eq_integral_Ioc]
    · rw [Set.indicator_of_notMem hs]
      have : ∀ t, simplex.indicator f (s, t) = 0 := by
        intro t
        apply Set.indicator_of_notMem
        rintro ⟨h1, h2, h3⟩
        exact hs ⟨h1, by simp only at h3; linarith⟩
      simp [this]
  rw [key, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

lemma inner_int (A B C s : ℝ) :
    ∫ t in (0:ℝ)..(1 - s), (A * s ^ 2 + B * s * t + C * t ^ 2) =
      A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => A * s ^ 2 * t + B * s * (t ^ 2 / 2) + C * (t ^ 3 / 3))]
  · ring
  · intro t _
    have h1 := (hasDerivAt_id t).const_mul (A * s ^ 2)
    have h2 := ((hasDerivAt_pow 2 t).div_const 2).const_mul (B * s)
    have h3 := ((hasDerivAt_pow 3 t).div_const 3).const_mul C
    convert (h1.add h2).add h3 using 1
    all_goals (try funext y); all_goals (simp; try ring)
  · apply Continuous.intervalIntegrable; fun_prop

lemma outer_int (A B C : ℝ) :
    ∫ s in (0:ℝ)..1, (A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3) =
      A / 12 + B / 24 + C / 12 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => A * (s ^ 3 / 3 - s ^ 4 / 4) + B / 2 * (s ^ 2 / 2 - 2 * (s ^ 3 / 3) + s ^ 4 / 4)
      - C / 3 * ((1 - s) ^ 4 / 4))]
  · ring
  · intro s _
    have h1 := (((hasDerivAt_pow 3 s).div_const 3).sub ((hasDerivAt_pow 4 s).div_const 4)).const_mul A
    have h2 := ((((hasDerivAt_pow 2 s).div_const 2).sub (((hasDerivAt_pow 3 s).div_const 3).const_mul 2)).add
      ((hasDerivAt_pow 4 s).div_const 4)).const_mul (B / 2)
    have h3 := ((((hasDerivAt_id s).const_sub 1).pow 4).div_const 4).const_mul (C / 3)
    convert (h1.add h2).sub h3 using 1
    all_goals (try funext y); all_goals (simp; try ring)
  · apply Continuous.intervalIntegrable; fun_prop

end OMA.X_mo_122273

open OMA.X_mo_122273 in
theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by
  intro P₁ P₂
  rw [triangle_eq]
  by_cases hc : P₁.1 * P₂.2 - P₁.2 * P₂.1 = 0
  · have h0 : volume (Amap P₁ P₂ '' simplex) = 0 := by
      rw [Measure.addHaar_image_continuousLinearMap]
      have : LinearMap.det ((Amap P₁ P₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 0 := by
        rw [← ContinuousLinearMap.det, Amap_det, hc]
      simp [this]
    rw [setIntegral_measure_zero _ h0, hc]
    simp
  · have hinj : Set.InjOn (Amap P₁ P₂) simplex := by
      intro p _ q _ hpq
      rw [Amap_apply, Amap_apply] at hpq
      have e1 := congrArg Prod.fst hpq
      have e2 := congrArg Prod.snd hpq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
      have k1 : (p.1 - q.1) * (P₁.1 * P₂.2 - P₁.2 * P₂.1) = 0 := by linear_combination P₂.2 * e1 - P₂.1 * e2
      have k2 : (p.2 - q.2) * (P₁.1 * P₂.2 - P₁.2 * P₂.1) = 0 := by linear_combination P₁.1 * e2 - P₁.2 * e1
      have := (mul_eq_zero.1 k1).resolve_right hc
      have := (mul_eq_zero.1 k2).resolve_right hc
      exact Prod.ext (by linarith) (by linarith)
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume simplex_closed.measurableSet
      (fun x _ => (Amap P₁ P₂).hasFDerivAt.hasFDerivWithinAt) hinj, Amap_det]
    simp only [smul_eq_mul]
    rw [integral_const_mul, integral_simplex _ (by
      simp only [Amap_apply]; fun_prop)]
    have hrw : ∀ s, ∫ t in (0:ℝ)..(1 - s), ((Amap P₁ P₂ (s, t)).1 ^ 2 + (Amap P₁ P₂ (s, t)).2 ^ 2) =
        ∫ t in (0:ℝ)..(1 - s), ((P₁.1 ^ 2 + P₁.2 ^ 2) * s ^ 2 + 2 * (P₁.1 * P₂.1 + P₁.2 * P₂.2) * s * t
          + (P₂.1 ^ 2 + P₂.2 ^ 2) * t ^ 2) := by
      intro s
      congr 1; funext t
      simp only [Amap_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    simp only [hrw, inner_int, outer_int]
    ring
