import OMAStatements.S_mo_368066
import Mathlib

namespace OMA.W269A

variable {F Ω : Type*} [Field F] [NormedField Ω]

open Classical in
noncomputable def acoef (e : LaurentSeries F →+* Ω) (i : ℤ) (x : Ω) : F :=
  if h : ∃ f : LaurentSeries F, ‖x - e f‖ < (2 : ℝ) ^ (-i) then (Classical.choose h).coeff i else 0

lemma usub (U : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖) (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  have := U a (-b)
  rwa [norm_neg, ← sub_eq_add_neg] at this

lemma uniq (e : LaurentSeries F →+* Ω) (U : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (H : ∀ (f : LaurentSeries F) (m : ℤ), ‖e f‖ < (2 : ℝ) ^ (-m) ↔ ∀ i : ℤ, i ≤ m → f.coeff i = 0)
    (x : Ω) (i : ℤ) (f f' : LaurentSeries F) (h1 : ‖x - e f‖ < (2 : ℝ) ^ (-i))
    (h2 : ‖x - e f'‖ < (2 : ℝ) ^ (-i)) : f.coeff i = f'.coeff i := by
  have h3 : ‖e (f - f')‖ < (2 : ℝ) ^ (-i) := by
    have : e (f - f') = (x - e f') - (x - e f) := by rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (usub U _ _) (max_lt h2 h1)
  have := (H (f - f') i).1 h3 i le_rfl
  rw [HahnSeries.coeff_sub, sub_eq_zero] at this
  exact this

lemma acoef_e (e : LaurentSeries F →+* Ω) (U : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (H : ∀ (f : LaurentSeries F) (m : ℤ), ‖e f‖ < (2 : ℝ) ^ (-m) ↔ ∀ i : ℤ, i ≤ m → f.coeff i = 0)
    (i : ℤ) (f : LaurentSeries F) : acoef e i (e f) = f.coeff i := by
  have hf : ‖e f - e f‖ < (2 : ℝ) ^ (-i) := by rw [sub_self, norm_zero]; positivity
  have h : ∃ g : LaurentSeries F, ‖e f - e g‖ < (2 : ℝ) ^ (-i) := ⟨f, hf⟩
  unfold acoef
  rw [dif_pos h]
  exact uniq e U H _ i _ _ (Classical.choose_spec h) hf

lemma acoef_loc (e : LaurentSeries F →+* Ω) (U : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (H : ∀ (f : LaurentSeries F) (m : ℤ), ‖e f‖ < (2 : ℝ) ^ (-m) ↔ ∀ i : ℤ, i ≤ m → f.coeff i = 0)
    (i : ℤ) (x z : Ω) (hz : ‖z - x‖ < (2 : ℝ) ^ (-i)) : acoef e i z = acoef e i x := by
  have tr : ∀ x z : Ω, ‖z - x‖ < (2 : ℝ) ^ (-i) → ∀ f : LaurentSeries F,
      ‖x - e f‖ < (2 : ℝ) ^ (-i) → ‖z - e f‖ < (2 : ℝ) ^ (-i) := by
    intro x z hz f hf
    have : z - e f = (z - x) + (x - e f) := by ring
    rw [this]
    exact lt_of_le_of_lt (U _ _) (max_lt hz hf)
  have hz' : ‖x - z‖ < (2 : ℝ) ^ (-i) := by rwa [norm_sub_rev]
  unfold acoef
  by_cases hx : ∃ f : LaurentSeries F, ‖x - e f‖ < (2 : ℝ) ^ (-i)
  · have hzz : ∃ f : LaurentSeries F, ‖z - e f‖ < (2 : ℝ) ^ (-i) :=
      ⟨_, tr x z hz _ (Classical.choose_spec hx)⟩
    rw [dif_pos hx, dif_pos hzz]
    exact uniq e U H z i _ _ (Classical.choose_spec hzz) (tr x z hz _ (Classical.choose_spec hx))
  · have hzz : ¬ ∃ f : LaurentSeries F, ‖z - e f‖ < (2 : ℝ) ^ (-i) := by
      rintro ⟨f, hf⟩
      exact hx ⟨f, tr z x hz' f hf⟩
    rw [dif_neg hx, dif_neg hzz]

lemma acoef_zero (e : LaurentSeries F →+* Ω) (U : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (H : ∀ (f : LaurentSeries F) (m : ℤ), ‖e f‖ < (2 : ℝ) ^ (-m) ↔ ∀ i : ℤ, i ≤ m → f.coeff i = 0)
    (k : ℕ) (x : Ω) (hx : ‖x‖ < (2 : ℝ) ^ (k : ℤ)) (i : ℤ) (hi : i ≤ -k) :
    acoef e i x = 0 := by
  unfold acoef
  split_ifs with h
  · have hs := Classical.choose_spec h
    have hk : (2 : ℝ) ^ (k : ℤ) ≤ (2 : ℝ) ^ (-i) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : ‖e (Classical.choose h)‖ < (2 : ℝ) ^ (-i) := by
      have : e (Classical.choose h) = x - (x - e (Classical.choose h)) := by ring
      rw [this]
      exact lt_of_le_of_lt (usub U _ _) (max_lt (lt_of_lt_of_le hx hk) hs)
    exact (H _ i).1 this i le_rfl
  · rfl

lemma bound_C (e : LaurentSeries F →+* Ω)
    (H : ∀ (f : LaurentSeries F) (m : ℤ), ‖e f‖ < (2 : ℝ) ^ (-m) ↔ ∀ i : ℤ, i ≤ m → f.coeff i = 0)
    (a : F) : ‖e (algebraMap F (LaurentSeries F) a)‖ ≤ 2 := by
  have := (H (algebraMap F (LaurentSeries F) a) (-1)).2 (by
    intro i hi
    have hi0 : i ≠ 0 := by omega
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hi0])
  norm_num at this
  exact this.le

lemma zpow_bd (t ρ R : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ t) (h2 : t ≤ R) (m : ℤ) :
    t ^ m ≤ R ^ m + ρ ^ m := by
  have ht : 0 < t := lt_of_lt_of_le hρ h1
  have hR : 0 < R := lt_of_lt_of_le ht h2
  rcases le_or_gt 0 m with hm | hm
  · have := zpow_le_zpow_left₀ hm ht.le h2
    have : 0 ≤ ρ ^ m := zpow_nonneg hρ.le m
    linarith
  · have h3 : ρ ^ (-m) ≤ t ^ (-m) := zpow_le_zpow_left₀ (by omega) hρ.le h1
    have h4 : t ^ m ≤ ρ ^ m := by
      rw [zpow_neg, zpow_neg] at h3
      exact (inv_le_inv₀ (zpow_pos hρ _) (zpow_pos ht _)).1 h3
    have : 0 ≤ R ^ m := zpow_nonneg hR.le m
    linarith

end OMA.W269A

open OMA.W269A in
theorem OMA.solution : type_of% @OMA.S_mo_368066.main := by
  intro F Ω _ _ _ _ j _ U e H
  refine ⟨fun p => ∑' i : ℤ, e (algebraMap F (LaurentSeries F) (acoef e i p.1)) * (p.2.1) ^ (-i),
    ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨x0, y0⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖x0‖ < (2 : ℝ) ^ (k : ℤ) := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x0‖ (by norm_num : (1 : ℝ) < 2)
      exact ⟨k, by simpa using hk⟩
    have hy0 : 1 < ‖y0.1‖ := y0.2
    set ρ : ℝ := (1 + ‖y0.1‖) / 2 with hρ
    set R : ℝ := ‖y0.1‖ + 1 with hR
    let s : Set (Ω × {y : Ω // 1 < ‖y‖}) :=
      {p | ‖p.1‖ < (2 : ℝ) ^ (k : ℤ) ∧ ρ < ‖p.2.1‖ ∧ ‖p.2.1‖ < R}
    have hs : IsOpen s := by
      have c1 : Continuous fun p : Ω × {y : Ω // 1 < ‖y‖} => ‖p.1‖ :=
        continuous_norm.comp continuous_fst
      have c2 : Continuous fun p : Ω × {y : Ω // 1 < ‖y‖} => ‖p.2.1‖ :=
        continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
      exact IsOpen.inter (isOpen_lt c1 continuous_const) (IsOpen.inter
        (isOpen_lt continuous_const c2) (isOpen_lt c2 continuous_const))
    have hmem : (x0, y0) ∈ s := ⟨hk, by simp only; linarith, by simp only; linarith⟩
    refine ContinuousOn.continuousAt ?_ (hs.mem_nhds hmem)
    let u : ℤ → ℝ := fun i => if i ≤ -(k : ℤ) then 0 else 2 * (R ^ (-i) + ρ ^ (-i))
    have hρ1 : 1 < ρ := by rw [hρ]; linarith
    have hR1 : 1 < R := by rw [hR]; linarith
    refine continuousOn_tsum (u := u) ?_ ?_ ?_
    · intro i
      apply Continuous.continuousOn
      apply Continuous.mul
      · apply IsLocallyConstant.continuous
        refine IsLocallyConstant.comp (f := fun p : Ω × {y : Ω // 1 < ‖y‖} => acoef e i p.1) ?_
          (fun a => e (algebraMap F (LaurentSeries F) a))
        rw [IsLocallyConstant.iff_eventually_eq]
        intro p
        have : ∀ᶠ q in nhds p, ‖q.1 - p.1‖ < (2 : ℝ) ^ (-i) := by
          have hc : Continuous fun q : Ω × {y : Ω // 1 < ‖y‖} => ‖q.1 - p.1‖ :=
            continuous_norm.comp (continuous_fst.sub continuous_const)
          exact hc.continuousAt.eventually (gt_mem_nhds (by simp; positivity))
        filter_upwards [this] with q hq
        exact acoef_loc e U H i _ _ hq
      · apply Continuous.zpow₀ (continuous_subtype_val.comp continuous_snd)
        intro q
        left
        intro h0
        have := q.2.2
        simp only [Function.comp_apply] at h0
        rw [h0, norm_zero] at this
        linarith
    · rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · refine Summable.of_nonneg_of_le (f := fun n : ℕ => 2 * ((R⁻¹) ^ n + (ρ⁻¹) ^ n))
          (fun n => ?_) (fun n => ?_) ?_
        · simp only [u]; split_ifs
          · exact le_rfl
          · positivity
        · simp only [u]; split_ifs
          · positivity
          · simp [zpow_neg, inv_pow]
        · apply Summable.mul_left
          apply Summable.add
          · exact summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR1)
          · exact summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ1)
      · apply summable_of_ne_finset_zero (s := Finset.range k)
        intro n hn
        simp only [Finset.mem_range, not_lt] at hn
        simp only [u]
        rw [if_pos (by omega)]
    · rintro i ⟨x, y⟩ ⟨hx, hy1, hy2⟩
      simp only at hx hy1 hy2 ⊢
      simp only [u]
      split_ifs with hi
      · rw [acoef_zero e U H k x hx i hi, map_zero, map_zero, zero_mul, norm_zero]
      · rw [norm_mul, norm_zpow]
        have hb := bound_C e H (acoef e i x)
        have hz := zpow_bd ‖y.1‖ ρ R (by linarith) hy1.le hy2.le (-i)
        have : 0 ≤ ‖y.1‖ ^ (-i) := zpow_nonneg (norm_nonneg _) _
        nlinarith [norm_nonneg (e (algebraMap F (LaurentSeries F) (acoef e i x)))]
  · intro f g hg
    simp only [acoef_e e U H]
