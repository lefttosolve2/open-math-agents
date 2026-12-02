import OMAStatements.S_mo_48026
import Mathlib

open Real Finset Set
open OMA.S_mo_48026

namespace Mo48026Proof

private lemma not_max_of_k_zero {m : ℕ} (a : Fin m → ℝ) (b : Fin 0 → ℝ)
    (ha : ∀ i, 0 < a i) (hm : 0 < m) : ¬ ∃ s, Maximizes (likelihood a b) s := by
  rintro ⟨s, hs_pos, hmax⟩
  have hlt : likelihood a b s < likelihood a b (2 * s) := by
    unfold likelihood
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, ← Real.exp_sum]
    refine Real.exp_lt_exp.mpr ?_
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
    have hai := ha i
    have h1 : a i / (2 * s) < a i / s := by
      rw [div_lt_div_iff₀ (by positivity) hs_pos]
      nlinarith
    rw [neg_div, neg_div]
    linarith
  linarith [hmax (2 * s) (by positivity)]

private lemma not_max_of_m_zero {k : ℕ} (a : Fin 0 → ℝ) (b : Fin k → ℝ)
    (hb : ∀ j, 0 < b j) (hk : 0 < k) : ¬ ∃ s, Maximizes (likelihood a b) s := by
  rintro ⟨s, hs_pos, hmax⟩
  have hpos1 : ∀ j : Fin k, 0 < 1 - Real.exp (-b j / s) := fun j => by
    have hbj := hb j
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hbj hs_pos)))
  have hpos2 : ∀ j : Fin k, 0 < 1 - Real.exp (-b j / (s / 2)) := fun j => by
    have hbj := hb j
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hbj (by positivity))))
  have hlt : likelihood a b s < likelihood a b (s / 2) := by
    unfold likelihood
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have h1 : ∏ j : Fin k, (1 - Real.exp (-b j / s)) =
        Real.exp (∑ j : Fin k, Real.log (1 - Real.exp (-b j / s))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => (Real.exp_log (hpos1 j)).symm
    have h2 : ∏ j : Fin k, (1 - Real.exp (-b j / (s / 2))) =
        Real.exp (∑ j : Fin k, Real.log (1 - Real.exp (-b j / (s / 2)))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => (Real.exp_log (hpos2 j)).symm
    rw [h1, h2]
    refine Real.exp_lt_exp.mpr ?_
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    refine Finset.sum_lt_sum_of_nonempty hne fun j _ => ?_
    refine Real.log_lt_log (hpos1 j) ?_
    have hbj := hb j
    have hdiv : -b j / (s / 2) < -b j / s := by
      rw [div_lt_div_iff₀ (by positivity) hs_pos]
      nlinarith
    linarith [Real.exp_lt_exp.mpr hdiv]
  linarith [hmax (s / 2) (by positivity)]

private lemma odds_strictAntiOn {k : ℕ} (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) (hk : 0 < k) :
    StrictAntiOn (odds b) (Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hu1 : 0 < u₁ := hu₁
  have hu2 : 0 < u₂ := hu₂
  unfold odds
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun j _ => ?_
  have hbj := hb j
  have he1 : 0 < Real.exp (b j * u₁) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have he2 : Real.exp (b j * u₁) - 1 < Real.exp (b j * u₂) - 1 :=
    sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hbj)) 1
  exact div_lt_div_of_pos_left hbj he1 he2

private lemma odds_continuousOn {k : ℕ} (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) :
    ContinuousOn (odds b) (Ioi 0) := by
  unfold odds
  refine continuousOn_finsetSum Finset.univ fun j _ => ?_
  refine continuousOn_const.div ?_ fun u hu => ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).continuousOn
  · have hu0 : 0 < u := hu
    have hbj := hb j
    exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'

private noncomputable def logLik {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ) (u : ℝ) : ℝ :=
  -(∑ i, a i) * u + ∑ j, Real.log (1 - Real.exp (-(b j * u)))

private lemma exp_logLik {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ)
    (hb : ∀ j, 0 < b j) {u : ℝ} (hu : 0 < u) :
    Real.exp (logLik a b u) = likelihood a b u⁻¹ := by
  unfold logLik likelihood
  rw [Real.exp_add, Real.exp_sum]
  congr 1
  · have hsum : -(∑ i : Fin m, a i) * u = ∑ i : Fin m, (-a i / u⁻¹) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by field_simp
    rw [hsum, Real.exp_sum]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hbj := hb j
    have hpos : 0 < 1 - Real.exp (-(b j * u)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos hbj hu]))
    rw [Real.exp_log hpos]
    congr 2; field_simp

private lemma hasDerivAt_logLik {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ)
    (hb : ∀ j, 0 < b j) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (logLik a b) (odds b u - ∑ i, a i) u := by
  unfold logLik odds
  have h1 : HasDerivAt (fun x : ℝ => -(∑ i, a i) * x) (-(∑ i, a i)) u := by
    simpa using (hasDerivAt_id u).const_mul (-(∑ i, a i))
  have h2 : HasDerivAt (fun x : ℝ => ∑ j, Real.log (1 - Real.exp (-(b j * x))))
      (∑ j, b j / (Real.exp (b j * u) - 1)) u := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hbj := hb j
    have h1sub_pos : 0 < 1 - Real.exp (-(b j * u)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [mul_pos hbj hu]))
    have harg : HasDerivAt (fun x : ℝ => -(b j * x)) (-b j) u := by
      have h0 : HasDerivAt (fun x : ℝ => (-b j) * x) (-b j) u := by
        simpa using (hasDerivAt_id u).const_mul (-b j)
      have heq : (fun x : ℝ => (-b j) * x) = fun x => -(b j * x) := by ext x; ring
      rwa [heq] at h0
    have hinner : HasDerivAt (fun x : ℝ => 1 - Real.exp (-(b j * x)))
        (-(Real.exp (-(b j * u)) * (-b j))) u :=
      harg.exp.const_sub 1
    have hlog := hinner.log h1sub_pos.ne'
    refine hlog.congr_deriv ?_
    have hden1 : 1 - Real.exp (-(b j * u)) ≠ 0 := h1sub_pos.ne'
    have hden2 : Real.exp (b j * u) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
    have hmul1 : Real.exp (-(b j * u)) * Real.exp (b j * u) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [div_eq_div_iff hden1 hden2]
    calc -(Real.exp (-(b j * u)) * -b j) * (Real.exp (b j * u) - 1)
        = b j * (Real.exp (-(b j * u)) * Real.exp (b j * u)) - b j * Real.exp (-(b j * u)) := by ring
      _ = b j * 1 - b j * Real.exp (-(b j * u)) := by rw [hmul1]
      _ = b j * (1 - Real.exp (-(b j * u))) := by ring
  simpa [sub_eq_add_neg, add_comm] using h1.fun_add h2

private lemma exists_unique_root_and_max {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hm : 0 < m) (hk : 0 < k) :
    ∃! u : ℝ, 0 < u ∧ odds b u = ∑ i, a i ∧ Maximizes (likelihood a b) u⁻¹ := by
  let A : ℝ := ∑ i, a i
  have hA_pos : 0 < A := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ => ha i) hne
  let j0 : Fin k := ⟨0, hk⟩
  have hbj0 : 0 < b j0 := hb j0
  let u_lo : ℝ := Real.log (1 + b j0 / (A + 1)) / b j0
  have hu_lo_pos : 0 < u_lo := by
    have hgt : 1 < 1 + b j0 / (A + 1) := by linarith [div_pos hbj0 (by linarith : 0 < A + 1)]
    exact div_pos (Real.log_pos hgt) hbj0
  have hodds_lo : A < odds b u_lo := by
    have hterm : b j0 / (Real.exp (b j0 * u_lo) - 1) = A + 1 := by
      have harg : b j0 * u_lo = Real.log (1 + b j0 / (A + 1)) := mul_div_cancel₀ _ hbj0.ne'
      rw [harg, Real.exp_log (by positivity : 0 < 1 + b j0 / (A + 1))]
      have hA1 : A + 1 ≠ 0 := by linarith
      have hbj0' : b j0 ≠ 0 := hbj0.ne'
      rw [add_sub_cancel_left]
      field_simp
    have hle : b j0 / (Real.exp (b j0 * u_lo) - 1) ≤ odds b u_lo := by
      unfold odds
      exact Finset.single_le_sum (f := fun j => b j / (Real.exp (b j * u_lo) - 1))
        (fun j _ => div_nonneg (hb j).le
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (hb j).le hu_lo_pos.le))))
        (Finset.mem_univ j0)
    linarith
  let u_hi : ℝ := max (u_lo + 1) (((k : ℝ) + 1) / A)
  have hu_lo_lt_hi : u_lo < u_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hu_hi_pos : 0 < u_hi := lt_trans hu_lo_pos hu_lo_lt_hi
  have hodds_hi : odds b u_hi < A := by
    have hbound : odds b u_hi ≤ (k : ℝ) / u_hi := by
      unfold odds
      calc ∑ j : Fin k, b j / (Real.exp (b j * u_hi) - 1)
          ≤ ∑ _j : Fin k, 1 / u_hi := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hbj := hb j
            have hexp : b j * u_hi ≤ Real.exp (b j * u_hi) - 1 := by
              linarith [Real.add_one_le_exp (b j * u_hi)]
            calc b j / (Real.exp (b j * u_hi) - 1)
                ≤ b j / (b j * u_hi) := div_le_div_of_nonneg_left hbj.le (by positivity) hexp
              _ = 1 / u_hi := by field_simp
        _ = (k : ℝ) / u_hi := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    have hge : ((k : ℝ) + 1) / A ≤ u_hi := le_max_right _ _
    have hlt : (k : ℝ) / u_hi < A := by
      rw [div_lt_iff₀ hu_hi_pos]
      have h1 : (k : ℝ) + 1 ≤ A * u_hi := by
        have := (div_le_iff₀ hA_pos).mp hge
        linarith
      linarith
    linarith
  have hcont_Icc : ContinuousOn (odds b) (Icc u_lo u_hi) :=
    (odds_continuousOn b hb).mono fun u hu => lt_of_lt_of_le hu_lo_pos hu.1
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hu_lo_lt_hi.le hcont_Icc
    ⟨hodds_hi.le, hodds_lo.le⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hu_lo_pos hu_mem.1
  have hanti := odds_strictAntiOn b hb hk
  have hmax_u : Maximizes (likelihood a b) u⁻¹ := by
    refine ⟨inv_pos.mpr hu_pos, fun t ht => ?_⟩
    have hv_pos : 0 < t⁻¹ := inv_pos.mpr ht
    have hlik_t : likelihood a b t = Real.exp (logLik a b t⁻¹) := by
      rw [exp_logLik a b hb hv_pos, inv_inv]
    rw [hlik_t, ← exp_logLik a b hb hu_pos]
    refine Real.exp_le_exp.mpr ?_
    rcases lt_trichotomy t⁻¹ u with hlt | heq | hgt
    · have hcontL : ContinuousOn (logLik a b) (Icc t⁻¹ u) := fun x hx =>
        (hasDerivAt_logLik a b hb (lt_of_lt_of_le hv_pos hx.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (logLik a b) (fun x => odds b x - A)
        hlt hcontL (fun x hx => hasDerivAt_logLik a b hb (lt_trans hv_pos hx.1))
      have hc_pos : 0 < c := lt_trans hv_pos hc.1
      have hodds_c : A < odds b c := by
        rw [← hu_eq]; exact hanti hc_pos hu_pos hc.2
      have hpos : 0 < (logLik a b u - logLik a b t⁻¹) / (u - t⁻¹) := by linarith
      have hnum : 0 < logLik a b u - logLik a b t⁻¹ := (div_pos_iff_of_pos_right (by linarith)).mp hpos
      linarith
    · rw [heq]
    · have hcontL : ContinuousOn (logLik a b) (Icc u t⁻¹) := fun x hx =>
        (hasDerivAt_logLik a b hb (lt_of_lt_of_le hu_pos hx.1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (logLik a b) (fun x => odds b x - A)
        hgt hcontL (fun x hx => hasDerivAt_logLik a b hb (lt_trans hu_pos hx.1))
      have hc_pos : 0 < c := lt_trans hu_pos hc.1
      have hodds_c : odds b c < A := by
        rw [← hu_eq]; exact hanti hu_pos hc_pos hc.1
      have hneg : (logLik a b t⁻¹ - logLik a b u) / (t⁻¹ - u) < 0 := by linarith
      have hnum : logLik a b t⁻¹ - logLik a b u < 0 := (div_neg_iff.mp hneg).elim
        (fun h => by linarith) (fun h => h.1)
      linarith
  refine ⟨u, ⟨hu_pos, hu_eq, hmax_u⟩, ?_⟩
  rintro u' ⟨hu'_pos, hu'_eq, _⟩
  exact hanti.injOn hu'_pos hu_pos (hu'_eq.trans hu_eq.symm)

end Mo48026Proof

theorem OMA.solution : type_of% @OMA.S_mo_48026.main := by
  intro m k a b ha hb hmk
  constructor
  · constructor
    · intro hex
      by_cases hm : 0 < m
      · by_cases hk : 0 < k
        · exact ⟨hm, hk⟩
        · have hk0 : k = 0 := by omega
          subst hk0
          exact absurd hex (Mo48026Proof.not_max_of_k_zero a b ha hm)
      · have hm0 : m = 0 := by omega
        have hk : 0 < k := by omega
        subst hm0
        exact absurd hex (Mo48026Proof.not_max_of_m_zero a b hb hk)
    · rintro ⟨hm, hk⟩
      obtain ⟨u, ⟨_, _, hmax⟩, _⟩ := Mo48026Proof.exists_unique_root_and_max a b ha hb hm hk
      exact ⟨u⁻¹, hmax⟩
  · intro hm hk
    exact Mo48026Proof.exists_unique_root_and_max a b ha hb hm hk
