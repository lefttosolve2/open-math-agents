import OMAStatements.S_arxiv_2601_06715
import Mathlib

open MeasureTheory

namespace OMA.S_arxiv_2601_06715_aux

lemma pair_integral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {n : ℕ} (h : Y → ℝ) (i j : Fin n) :
    ∫ s, h (s i) * h (s j) ∂(Measure.pi fun _ : Fin n => μ) =
      if i = j then ∫ y, h y * h y ∂μ else (∫ y, h y ∂μ) * (∫ y, h y ∂μ) := by
  classical
  let F : Fin n → Y → ℝ := fun k y => (if k = i then h y else 1) * (if k = j then h y else 1)
  have hprod : ∀ s : Fin n → Y, ∏ k, F k (s k) = h (s i) * h (s j) := by
    intro s
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true,
      Finset.prod_const_one, mul_one]
  have := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ) F
  simp only [hprod] at this
  rw [this]
  split_ifs with hij
  · subst hij
    rw [Finset.prod_eq_single i]
    · simp [F]
    · intro k _ hk; simp [F, hk]
    · simp
  · have hk : ∀ k, ∫ y, F k y ∂μ =
        (if k = i then ∫ y, h y ∂μ else 1) * (if k = j then ∫ y, h y ∂μ else 1) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [F, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [F, hki]
        · simp [F, hki, hkj]
    rw [Finset.prod_congr rfl (fun k _ => hk k), Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp

end OMA.S_arxiv_2601_06715_aux

open MeasureTheory OMA.S_arxiv_2601_06715 OMA.S_arxiv_2601_06715_aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main := by
  intro d n hn t ht μ _ x p est
  set Z := gaussianNormalizer d t with hZ
  have hZpos : 0 < Z := Real.rpow_pos_of_pos (by positivity) _
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun y => gaussianKernel d t (y - x) with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => div_nonneg (Real.exp_pos _).le hZpos.le
  have hg1 : ∀ y, g y ≤ 1 / Z := by
    intro y
    refine div_le_div_of_nonneg_right ?_ hZpos.le
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ‖y - x‖ ^ 2 / (2 * t) := by positivity
    rw [neg_div]; linarith
  have hgc : Continuous g := by
    simp only [hg, gaussianKernel]
    fun_prop
  have hgi : Integrable g μ := Integrable.of_bound hgc.aestronglyMeasurable (1 / Z)
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 y)]; exact hg1 y)
  have hp : p = ∫ y, g y ∂μ := rfl
  have hp0 : 0 ≤ p := integral_nonneg hg0
  have hp1 : p ≤ 1 / Z := by
    calc p = ∫ y, g y ∂μ := rfl
      _ ≤ ∫ _y, 1 / Z ∂μ := integral_mono hgi (integrable_const _) hg1
      _ = 1 / Z := by simp
  set h : EuclideanSpace ℝ (Fin d) → ℝ := fun y => g y - p with hh
  have hhc : Continuous h := hgc.sub continuous_const
  have hhb : ∀ y, |h y| ≤ 1 / Z := by
    intro y; rw [abs_le]; constructor <;> linarith [hg0 y, hg1 y]
  have hhi : ∫ y, h y ∂μ = 0 := by
    rw [integral_sub hgi (integrable_const p)]; simp [hp]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ s : Fin n → EuclideanSpace ℝ (Fin d), (est s - p) ^ 2 =
      (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, h (s i) * h (s j) := by
    intro s
    have e : est s - p = (n : ℝ)⁻¹ * ∑ i, h (s i) := by
      simp only [est, hh, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
      rfl
    rw [e, mul_pow, sq (∑ i, h (s i)), Finset.sum_mul_sum]
  have hint2 : ∀ i j : Fin n, Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) =>
      h (s i) * h (s j)) (Measure.pi fun _ : Fin n => μ) := by
    intro i j
    refine Integrable.of_bound ((hhc.comp (continuous_apply i)).mul
      (hhc.comp (continuous_apply j))).aestronglyMeasurable (1 / Z * (1 / Z))
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hhb _) (hhb _) (abs_nonneg _) (by positivity)
  simp only [hpt]
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hint2 i j)]
  simp only [fun i => integral_finset_sum (Finset.univ) (fun j _ => hint2 i j), pair_integral, hhi,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  set A := ∫ y, h y * h y ∂μ with hA
  have hAle : A ≤ p / Z := by
    have hb : ∀ y, h y * h y ≤ g y / Z - 2 * p * g y + p ^ 2 := by
      intro y
      have : g y * g y ≤ g y / Z := by
        rw [le_div_iff₀ hZpos]
        have h1 : g y * Z ≤ 1 := by
          have := hg1 y
          rw [le_div_iff₀ hZpos] at this
          exact this
        nlinarith [mul_le_mul_of_nonneg_left h1 (hg0 y)]
      simp only [hh]; nlinarith
    calc A ≤ ∫ y, (g y / Z - 2 * p * g y + p ^ 2) ∂μ :=
          integral_mono (Integrable.of_bound (hhc.mul hhc).aestronglyMeasurable (1 / Z * (1 / Z))
            (Filter.Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hhb _) (hhb _) (abs_nonneg _) (by positivity)))
            (((hgi.div_const Z).sub (hgi.const_mul (2 * p))).add (integrable_const _)) hb
      _ = p / Z - 2 * p * p + p ^ 2 := by
          have i1 : Integrable (fun y => g y / Z - 2 * p * g y) μ :=
            (hgi.div_const Z).sub (hgi.const_mul (2 * p))
          rw [integral_add i1 (integrable_const _),
            integral_sub (hgi.div_const Z) (hgi.const_mul (2 * p)), integral_div,
            integral_const_mul, ← hp]
          simp
      _ ≤ p / Z := by nlinarith
  have hA0 : 0 ≤ A := integral_nonneg fun y => mul_self_nonneg _
  rw [show (n : ℝ)⁻¹ ^ 2 * (n * A) = A / n by field_simp]
  rw [div_le_div_iff₀ hnpos (by positivity)]
  rw [le_div_iff₀ hZpos] at hAle
  nlinarith
