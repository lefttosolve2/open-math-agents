import OMAStatements.S_mo_419359
import Mathlib

open MeasureTheory

namespace MO419359

noncomputable def φ (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹
noncomputable def f (t : ℝ) : ℝ := (1 + t ^ 2)⁻¹
noncomputable def f' (t : ℝ) : ℝ := -(2 * t) / (1 + t ^ 2) ^ 2
noncomputable def g (t : ℝ) : ℝ := t * (1 + t ^ 2)⁻¹
noncomputable def g' (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2) ^ 2

lemma pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

lemma φ_nonneg (t : ℝ) : 0 ≤ φ t := by unfold φ; positivity

lemma φ_eq (t : ℝ) : φ t = 1 / (1 + t ^ 2) := by unfold φ; rw [one_div]

lemma hasDeriv_f (t : ℝ) : HasDerivAt f (f' t) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  exact h1.inv (pos t).ne'

lemma hasDeriv_g (t : ℝ) : HasDerivAt g (g' t) t := by
  have := (hasDerivAt_id t).mul (hasDeriv_f t)
  have hg : g = fun y => id y * f y := by funext y; rfl
  rw [hg]
  refine this.congr_deriv ?_
  have := (pos t).ne'
  simp only [g', f, f', id]
  field_simp
  ring

lemma cd_f : ContDiff ℝ (⊤ : ℕ∞) f := by
  unfold f
  exact (contDiff_const.add (contDiff_id.pow 2)).inv (fun t => (pos t).ne')

lemma cd_g : ContDiff ℝ (⊤ : ℕ∞) g := by
  have : g = fun t => t * f t := by funext t; rfl
  rw [this]
  exact contDiff_id.mul cd_f

lemma b_f (t : ℝ) : f t ^ 2 ≤ φ t := by
  have ha := pos t
  rw [show f t ^ 2 = 1 / (1 + t ^ 2) ^ 2 by unfold f; rw [inv_pow, one_div], φ_eq,
    div_le_div_iff₀ (by positivity) ha]
  nlinarith

lemma b_f' (t : ℝ) : f' t ^ 2 ≤ φ t := by
  have ha := pos t
  rw [show f' t ^ 2 = (2 * t) ^ 2 / ((1 + t ^ 2) ^ 2) ^ 2 by unfold f'; rw [div_pow, neg_sq], φ_eq,
    div_le_div_iff₀ (by positivity) ha]
  nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 2 - 1), mul_pos ha ha]

lemma b_g (t : ℝ) : g t ^ 2 ≤ φ t := by
  have ha := pos t
  rw [show g t ^ 2 = t ^ 2 / (1 + t ^ 2) ^ 2 by unfold g; rw [mul_pow, inv_pow, div_eq_mul_inv], φ_eq,
    div_le_div_iff₀ (by positivity) ha]
  nlinarith [sq_nonneg t]

lemma b_g' (t : ℝ) : g' t ^ 2 ≤ φ t := by
  have ha := pos t
  rw [show g' t ^ 2 = (1 - t ^ 2) ^ 2 / ((1 + t ^ 2) ^ 2) ^ 2 by unfold g'; rw [div_pow], φ_eq,
    div_le_div_iff₀ (by positivity) ha]
  have h1 : (1 - t ^ 2) ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
  have h2 : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
  have h3 : (1 + t ^ 2) ^ 2 * (1 + t ^ 2) ≤ ((1 + t ^ 2) ^ 2) ^ 2 := by
    have : (1 + t ^ 2) ≤ (1 + t ^ 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 + t ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_right h1 ha.le]

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def P (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i

lemma P_apply (i : Fin 3) (y : E) : P i y = y i := by simp [P]

lemma norm_P (i : Fin 3) : ‖P i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by
    rw [P_apply, one_mul]; simpa using PiLp.norm_apply_le y i)

noncomputable def u (x : E) : ℝ := f (x 0) * f (x 1) * g (x 2)

noncomputable def Φ (x : E) : ℝ := φ (x 0) * φ (x 1) * φ (x 2)

lemma intΦ : Integrable Φ := by
  have hφ : Integrable φ := by
    have : φ = fun t : ℝ => (1 + t ^ 2)⁻¹ := by funext t; rfl
    rw [this]; exact integrable_inv_one_add_sq
  have hP : Integrable (fun y : Fin 3 → ℝ => ∏ i, φ (y i)) (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (f := fun _ => φ) (fun _ => hφ)
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
  have := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hP
  have hΦ : Φ = (fun y : Fin 3 → ℝ => ∏ i, φ (y i)) ∘ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm := by
    funext x; simp [Φ, Fin.prod_univ_three, mul_assoc]
  rw [hΦ]; exact this

lemma coord (k : ℝ → ℝ) (k' : ℝ) (i : Fin 3) (x : E) (h : HasDerivAt k k' (x i)) :
    HasFDerivAt (fun y : E => k (y i)) (k' • P i) x := by
  have := h.comp_hasFDerivAt x (P i).hasFDerivAt
  have e : (fun y : E => k (y i)) = k ∘ P i := by funext y; simp [P_apply]
  rw [e]; exact this

lemma hasFD (x : E) : HasFDerivAt u
    ((f' (x 0) * f (x 1) * g (x 2)) • P 0 + (f (x 0) * f' (x 1) * g (x 2)) • P 1 +
      (f (x 0) * f (x 1) * g' (x 2)) • P 2) x := by
  have h0 := coord f (f' (x 0)) 0 x (hasDeriv_f _)
  have h1 := coord f (f' (x 1)) 1 x (hasDeriv_f _)
  have h2 := coord g (g' (x 2)) 2 x (hasDeriv_g _)
  have := (h0.mul h1).mul h2
  show HasFDerivAt (fun y : E => f (y 0) * f (y 1) * g (y 2)) _ x
  refine this.congr_fderiv ?_
  ext v
  simp
  ring

lemma sq3 {p q r a b c : ℝ} (hp : p ^ 2 ≤ a) (hq : q ^ 2 ≤ b) (hr : r ^ 2 ≤ c) :
    (p * q * r) ^ 2 ≤ a * b * c := by
  rw [mul_pow, mul_pow]
  have ha : 0 ≤ a := le_trans (sq_nonneg _) hp
  have hb : 0 ≤ b := le_trans (sq_nonneg _) hq
  exact mul_le_mul (mul_le_mul hp hq (sq_nonneg _) ha) hr (sq_nonneg _) (mul_nonneg ha hb)

lemma grad_bound (x : E) : ‖fderiv ℝ u x‖ ^ 2 ≤ 9 * Φ x := by
  rw [(hasFD x).fderiv]
  set a := f' (x 0) * f (x 1) * g (x 2)
  set b := f (x 0) * f' (x 1) * g (x 2)
  set c := f (x 0) * f (x 1) * g' (x 2)
  have hn : ‖a • P 0 + b • P 1 + c • P 2‖ ≤ |a| + |b| + |c| := by
    have k : ∀ (s : ℝ) (i : Fin 3), ‖s • P i‖ ≤ |s| := fun s i => by
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖P i‖ ≤ |s| * 1 := mul_le_mul_of_nonneg_left (norm_P i) (abs_nonneg s)
        _ = |s| := mul_one _
    calc _ ≤ ‖a • P 0 + b • P 1‖ + ‖c • P 2‖ := norm_add_le _ _
      _ ≤ ‖a • P 0‖ + ‖b • P 1‖ + ‖c • P 2‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr <;> exact k _ _
  have ha : a ^ 2 ≤ Φ x := sq3 (b_f' _) (b_f _) (b_g _)
  have hb : b ^ 2 ≤ Φ x := sq3 (b_f _) (b_f' _) (b_g _)
  have hc : c ^ 2 ≤ Φ x := sq3 (b_f _) (b_f _) (b_g' _)
  have h0 : 0 ≤ ‖a • P 0 + b • P 1 + c • P 2‖ := norm_nonneg _
  have e1 := sq_abs a; have e2 := sq_abs b; have e3 := sq_abs c
  have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg c
  nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|b| - |c|), sq_nonneg (|a| - |c|),
    mul_le_mul hn hn h0 (by positivity)]

lemma cd_u : ContDiff ℝ (⊤ : ℕ∞) u := by
  have hc : ∀ (k : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) k → ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y : E => k (y i)) :=
    fun k hk i => by
      have := hk.comp (P i).contDiff
      have e : (fun y : E => k (y i)) = k ∘ P i := by funext y; simp [P_apply]
      rw [e]; exact this
  exact ((hc f cd_f 0).mul (hc f cd_f 1)).mul (hc g cd_g 2)

lemma u_bound (x : E) : u x ^ 2 ≤ Φ x := sq3 (b_f _) (b_f _) (b_g _)

lemma int_u : Integrable (fun x => u x ^ 2) := by
  refine intΦ.mono' (cd_u.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact u_bound x

lemma int_grad : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
  refine (intΦ.const_mul 9).mono'
    ((cd_u.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]; exact grad_bound x

lemma u_single (r : ℝ) : u (EuclideanSpace.single 2 r) = g r := by
  simp [u, f]

theorem disproof : ¬ (∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
    MeasureTheory.Integrable (fun x => u x ^ 2) →
    MeasureTheory.Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) →
      ∃ v : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
        MeasureTheory.MemLp v 2 ∧ ∀ x, |u x| ≤ |v x|) := by
  intro H
  obtain ⟨v, hrad, hv, hmaj⟩ := H u cd_u int_u int_grad
  have hv2 : Integrable (fun x => ‖v x‖ ^ 2) := hv.integrable_norm_pow (p := 2) (by norm_num)
  have hpt : ∀ x : E, g ‖x‖ ^ 2 ≤ ‖v x‖ ^ 2 := fun x => by
    have hn : ‖x‖ = ‖(EuclideanSpace.single 2 ‖x‖ : E)‖ := by
      rw [EuclideanSpace.norm_single, Real.norm_of_nonneg (norm_nonneg _)]
    have := hmaj (EuclideanSpace.single 2 ‖x‖)
    rw [u_single, ← hrad _ _ hn] at this
    rw [Real.norm_eq_abs, ← sq_abs (g _)]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hgc : Continuous g := cd_g.continuous
  have hint : Integrable (fun x : E => (fun r => g r ^ 2) ‖x‖) := by
    refine hv2.mono' ((hgc.comp continuous_norm).pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x
  replace hint := (integrable_fun_norm_addHaar volume (f := fun r => g r ^ 2)).mp hint
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hint
  have h1 : IntegrableOn (fun y : ℝ => y ^ 2 * g y ^ 2) (Set.Ioi 1) :=
    hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have h2 : IntegrableOn (fun _ : ℝ => (1 / 4 : ℝ)) (Set.Ioi 1) := by
    refine h1.mono' (aestronglyMeasurable_const) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y (hy : 1 < y) => ?_)
    have ha := pos y
    rw [Real.norm_of_nonneg (by norm_num),
      show y ^ 2 * g y ^ 2 = y ^ 4 / (1 + y ^ 2) ^ 2 by unfold g; field_simp,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_pos (by linarith : (0:ℝ) < y - 1) (by linarith : (0:ℝ) < y + 1), sq_nonneg y]
  rw [integrableOn_const_iff] at h2
  simp at h2

end MO419359

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419359.main) := MO419359.disproof
