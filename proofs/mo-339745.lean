import OMAStatements.S_mo_339745
import Mathlib

namespace OMA.D339745

open Real

noncomputable def tm (n : ℕ) (s : ℝ) : ℝ := (1/3 : ℝ)^n * (1 - |cos (π * 9^n * s)|)

noncomputable def e (s : ℝ) : ℝ := ∑' n, tm n s

lemma tm_nonneg (n : ℕ) (s : ℝ) : 0 ≤ tm n s := by
  unfold tm
  have h := abs_cos_le_one (π * 9^n * s)
  exact mul_nonneg (by positivity) (by linarith)

lemma tm_le (n : ℕ) (s : ℝ) : tm n s ≤ (1/3 : ℝ)^n := by
  unfold tm
  have h := abs_nonneg (cos (π * 9^n * s))
  have h3 : (0:ℝ) ≤ (1/3:ℝ)^n := by positivity
  nlinarith

lemma tm_summable (s : ℝ) : Summable (fun n => tm n s) :=
  Summable.of_nonneg_of_le (fun n => tm_nonneg n s) (fun n => tm_le n s)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

lemma e_continuous : Continuous e := by
  unfold e
  refine continuous_tsum (u := fun n => (1/3:ℝ)^n) (fun n => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun n x => ?_)
  · unfold tm; fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (tm_nonneg n x)]; exact tm_le n x

lemma e_nonneg (s : ℝ) : 0 ≤ e s := tsum_nonneg (fun n => tm_nonneg n s)

lemma e_zero : e 0 = 0 := by
  unfold e tm
  simp

lemma cos_pow_zero (y : ℝ) (h : cos (π * y) = 0) (i : ℕ) : cos (π * (9^i * y)) = 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have h1 : π * (9^(i+1) * y) = 3 * (3 * (π * (9^i * y))) := by ring
    rw [h1, cos_three_mul, cos_three_mul, ih]; ring

lemma tm_lip (j : ℕ) (s s' : ℝ) : |tm j s - tm j s'| ≤ π * 3^j * |s - s'| := by
  unfold tm
  have h1 : |(|cos (π * 9^j * s')| - |cos (π * 9^j * s)|)| ≤ |π * 9^j * s' - π * 9^j * s| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_cos_sub_cos_le _ _)
  have h2 : |π * 9^j * s' - π * 9^j * s| = π * 9^j * |s - s'| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity), abs_sub_comm]
  have h3 : (1/3:ℝ)^j * (1 - |cos (π * 9^j * s)|) - (1/3:ℝ)^j * (1 - |cos (π * 9^j * s')|)
      = (1/3:ℝ)^j * (|cos (π * 9^j * s')| - |cos (π * 9^j * s)|) := by ring
  rw [h3, abs_mul, abs_of_pos (by positivity)]
  have h4 : (1/3:ℝ)^j * 9^j = 3^j := by rw [← mul_pow]; norm_num
  calc (1/3:ℝ)^j * |(|cos (π * 9^j * s')| - |cos (π * 9^j * s)|)|
      ≤ (1/3:ℝ)^j * (π * 9^j * |s - s'|) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) (by positivity)
    _ = π * 3^j * |s - s'| := by rw [← h4]; ring

lemma head_bound (s s' : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, |tm j s - tm j s'| ≤ π / 2 * 3^n * |s - s'| := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := tm_lip n s s'
    have h2 : π / 2 * 3^(n+1) * |s - s'| = π / 2 * 3^n * |s - s'| + π * 3^n * |s - s'| := by ring
    linarith

lemma corner (n : ℕ) (s₀ s : ℝ) (h0 : cos (π * 9^n * s₀) = 0) (hs : |s - s₀| ≤ 1 / (2 * 9^n)) :
    2 * 9^n * |s - s₀| ≤ |cos (π * 9^n * s)| := by
  have h9 : (0:ℝ) < 9^n := by positivity
  have hsplit : π * 9^n * s = π * 9^n * s₀ + π * (9^n * (s - s₀)) := by ring
  have hsin : |sin (π * 9^n * s₀)| = 1 := by
    have h1 := sin_sq_add_cos_sq (π * 9^n * s₀)
    rw [h0] at h1
    have h2 : |sin (π * 9^n * s₀)| ^ 2 = 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (sin (π * 9^n * s₀))]
  rw [hsplit, cos_add, h0, zero_mul, zero_sub, abs_neg, abs_mul, hsin, one_mul]
  have hy' : |9^n * (s - s₀)| = 9^n * |s - s₀| := by rw [abs_mul, abs_of_pos h9]
  have hy2 : |9^n * (s - s₀)| ≤ 1/2 := by
    rw [hy']
    calc 9^n * |s - s₀| ≤ 9^n * (1 / (2 * 9^n)) := mul_le_mul_of_nonneg_left hs h9.le
      _ = 1/2 := by field_simp
  have hpiy : |π * (9^n * (s - s₀))| = π * |9^n * (s - s₀)| := by
    rw [abs_mul, abs_of_pos pi_pos]
  have habs : |sin (π * (9^n * (s - s₀)))| = sin (π * |9^n * (s - s₀)|) := by
    rw [← hpiy]
    apply abs_sin_eq_sin_abs_of_abs_le_pi
    rw [hpiy]
    nlinarith [pi_pos]
  rw [habs]
  have hj := mul_le_sin (x := π * |9^n * (s - s₀)|) (by positivity) (by nlinarith [pi_pos])
  have h5 : 2 / π * (π * |9^n * (s - s₀)|) = 2 * 9^n * |s - s₀| := by
    rw [hy']; field_simp
  linarith

lemma leaf_lt (n : ℕ) (s₀ s : ℝ) (h0 : cos (π * 9^n * s₀) = 0) (hne : s ≠ s₀)
    (hs : |s - s₀| ≤ 1 / (2 * 9^n)) : e s < e s₀ := by
  have hsum := (tm_summable s₀).sub (tm_summable s)
  have hD : ∑' j, (tm j s₀ - tm j s) = e s₀ - e s := (tm_summable s₀).tsum_sub (tm_summable s)
  rw [← Summable.sum_add_tsum_nat_add (n+1) hsum] at hD
  have htail : 0 ≤ ∑' i, (tm (i + (n+1)) s₀ - tm (i + (n+1)) s) := by
    apply tsum_nonneg
    intro i
    have hz : cos (π * 9^(i + (n+1)) * s₀) = 0 := by
      have h1 := cos_pow_zero (9^n * s₀) (by rw [← mul_assoc]; exact h0) (i+1)
      rw [← h1]; congr 1; ring
    have h2 : tm (i + (n+1)) s₀ = (1/3:ℝ)^(i+(n+1)) := by unfold tm; rw [hz]; simp
    rw [h2]; linarith [tm_le (i + (n+1)) s]
  rw [Finset.sum_range_succ] at hD
  have hhead := head_bound s₀ s n
  have hhead2 : - (π / 2 * 3^n * |s₀ - s|) ≤ ∑ j ∈ Finset.range n, (tm j s₀ - tm j s) := by
    have h1 : - ∑ j ∈ Finset.range n, |tm j s₀ - tm j s|
        ≤ ∑ j ∈ Finset.range n, (tm j s₀ - tm j s) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun j _ => neg_abs_le _)
    linarith
  have hcorner := corner n s₀ s h0 hs
  have hn : tm n s₀ - tm n s = (1/3:ℝ)^n * |cos (π * 9^n * s)| := by
    unfold tm; rw [h0]; simp; ring
  have h4 : (1/3:ℝ)^n * 9^n = 3^n := by rw [← mul_pow]; norm_num
  have hpos : 0 < |s - s₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h3 : (0:ℝ) < 3^n := by positivity
  have hn2 : 2 * 3^n * |s - s₀| ≤ tm n s₀ - tm n s := by
    rw [hn]
    calc 2 * 3^n * |s - s₀| = (1/3:ℝ)^n * (2 * 9^n * |s - s₀|) := by rw [← h4]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcorner (by positivity)
  have hpi : π < 4 := pi_lt_four
  rw [abs_sub_comm s₀ s] at hhead2
  nlinarith [mul_pos (sub_pos.mpr hpi) (mul_pos h3 hpos)]

lemma leaf_between (n : ℕ) (s₀ : ℝ) (h0 : cos (π * 9^n * s₀) = 0) (s : ℝ) (hne : s ≠ s₀) :
    ∃ u ∈ Set.uIcc s₀ s, e u < e s₀ := by
  have hδ : (0:ℝ) < 1 / (2 * 9^n) := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨max s (s₀ - 1 / (2 * 9^n)), ?_, leaf_lt n s₀ _ h0 ?_ ?_⟩
    · rw [Set.uIcc_of_ge h.le]; exact ⟨le_max_left _ _, max_le h.le (by linarith)⟩
    · exact (max_lt h (by linarith)).ne
    · rw [abs_le]; constructor
      · have := le_max_right s (s₀ - 1 / (2 * 9^n)); linarith
      · have := max_lt h (by linarith : s₀ - 1 / (2 * 9^n) < s₀); linarith
  · refine ⟨min s (s₀ + 1 / (2 * 9^n)), ?_, leaf_lt n s₀ _ h0 ?_ ?_⟩
    · rw [Set.uIcc_of_le h.le]; exact ⟨le_min h.le (by linarith), min_le_left _ _⟩
    · exact (lt_min h (by linarith)).ne'
    · rw [abs_le]; constructor
      · have := lt_min h (by linarith : s₀ < s₀ + 1 / (2 * 9^n)); linarith
      · have := min_le_right s (s₀ + 1 / (2 * 9^n)); linarith

lemma leaf_dense (O : Set ℝ) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ n : ℕ, ∃ s₀ ∈ O, cos (π * 9^n * s₀) = 0 := by
  obtain ⟨l, hl⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO l hl
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/9:ℝ) < 1)
  have h9 : (0:ℝ) < 9^n := by positivity
  have h1 := Int.floor_le (9^n * l)
  have h2 := Int.lt_floor_add_one (9^n * l)
  refine ⟨n, (2 * (⌊9^n * l⌋ : ℝ) + 1) / (2 * 9^n), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    have h3 : (2 * (⌊9^n * l⌋ : ℝ) + 1) / (2 * 9^n) - l
        = ((⌊9^n * l⌋ : ℝ) + 1/2 - 9^n * l) / 9^n := by field_simp
    rw [h3, abs_div, abs_of_pos h9, div_lt_iff₀ h9]
    have h4 : |(⌊9^n * l⌋ : ℝ) + 1/2 - 9^n * l| ≤ 1/2 := by
      rw [abs_le]; constructor <;> linarith
    have h5 : (1:ℝ) < ε * 9^n := by
      have h6 : (1/9:ℝ)^n * 9^n = 1 := by rw [← mul_pow]; norm_num
      nlinarith
    linarith
  · rw [cos_eq_zero_iff]
    exact ⟨⌊9^n * l⌋, by field_simp⟩


noncomputable def mm (t s : ℝ) : ℝ := sInf ((fun l : ℝ => e (t + l * (s - t))) '' Set.Icc 0 1)

lemma mm_continuous : Continuous (fun p : ℝ × ℝ => mm p.1 p.2) := by
  have h := IsCompact.continuous_sInf
    (f := fun (p : ℝ × ℝ) (l : ℝ) => e (p.1 + l * (p.2 - p.1)))
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) (by
      show Continuous (fun q : (ℝ × ℝ) × ℝ => e (q.1.1 + q.2 * (q.1.2 - q.1.1)))
      exact e_continuous.comp (by fun_prop))
  exact h

lemma mm_le {t s u : ℝ} (htu : t ≤ u) (hus : u ≤ s) : mm t s ≤ e u := by
  unfold mm
  have hc : Continuous (fun l : ℝ => e (t + l * (s - t))) := e_continuous.comp (by fun_prop)
  apply csInf_le (isCompact_Icc.image hc).bddBelow
  rcases eq_or_lt_of_le (htu.trans hus) with h | h
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have h1 : u = t := le_antisymm (by linarith) htu
    simp [h1]
  · have h1 : s - t ≠ 0 := by linarith
    refine ⟨(u - t) / (s - t), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    show e (t + (u - t) / (s - t) * (s - t)) = e u
    rw [div_mul_cancel₀ _ h1]; ring_nf

lemma mm_attained {t s : ℝ} (hts : t ≤ s) : ∃ u ∈ Set.Icc t s, mm t s = e u := by
  have hc : Continuous (fun l : ℝ => e (t + l * (s - t))) := e_continuous.comp (by fun_prop)
  have hmem := (isCompact_Icc.image hc).sInf_mem
    ((Set.nonempty_Icc.mpr (zero_le_one (α := ℝ))).image _)
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hmem
  exact ⟨t + l * (s - t), ⟨by nlinarith, by nlinarith⟩, hl.symm⟩

lemma mm_anti {t s₁ s₂ : ℝ} (h1 : t ≤ s₁) (h12 : s₁ ≤ s₂) : mm t s₂ ≤ mm t s₁ := by
  obtain ⟨v, hv, hmv⟩ := mm_attained h1
  rw [hmv]; exact mm_le hv.1 (hv.2.trans h12)

noncomputable def G (s a : ℝ) : ℝ := ∫ t in (0:ℝ)..s, max (a - mm t s) 0

lemma phi_cont (s a : ℝ) : Continuous (fun t : ℝ => max (a - mm t s) 0) := by
  have h := mm_continuous.comp (f := fun t : ℝ => (t, s)) (by fun_prop)
  exact (continuous_const.sub h).max continuous_const

lemma G_continuous : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := by
  unfold G
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) (t : ℝ) => max (p.2 - mm t p.1) 0)
  · show Continuous (fun q : (ℝ × ℝ) × ℝ => max (q.1.2 - mm q.2 q.1.1) 0)
    have h := mm_continuous.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1)) (by fun_prop)
    exact ((continuous_snd.comp continuous_fst).sub h).max continuous_const
  · exact continuous_fst

lemma G_eq {s₁ s₂ a : ℝ} (h0 : 0 ≤ s₁) (h12 : s₁ ≤ s₂) (h : ∀ u ∈ Set.Icc s₁ s₂, a ≤ e u) :
    G s₁ a = G s₂ a := by
  unfold G
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((phi_cont s₂ a).intervalIntegrable 0 s₁) ((phi_cont s₂ a).intervalIntegrable s₁ s₂)]
  have hz : ∫ t in s₁..s₂, max (a - mm t s₂) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le h12] at ht
    obtain ⟨u, hu, hmu⟩ := mm_attained ht.2
    have h1 := h u ⟨ht.1.trans hu.1, hu.2⟩
    show max (a - mm t s₂) 0 = 0
    rw [hmu]; exact max_eq_right (by linarith)
  rw [hz, add_zero]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le h0] at ht
  show max (a - mm t s₁) 0 = max (a - mm t s₂) 0
  obtain ⟨u, hu, hmu⟩ := mm_attained (ht.2.trans h12)
  have hle : mm t s₂ ≤ mm t s₁ := mm_anti ht.2 h12
  rcases le_or_gt u s₁ with hu1 | hu1
  · have h1 : mm t s₁ ≤ mm t s₂ := by rw [hmu]; exact mm_le hu.1 hu1
    rw [le_antisymm h1 hle]
  · have h1 := h u ⟨hu1.le, hu.2⟩
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]

lemma G_lt {s₁ s₂ a u : ℝ} (h0 : 0 ≤ s₁) (h12 : s₁ < s₂) (hu : u ∈ Set.Icc s₁ s₂)
    (hlt : e u < a) : G s₁ a < G s₂ a := by
  unfold G
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((phi_cont s₂ a).intervalIntegrable 0 s₁) ((phi_cont s₂ a).intervalIntegrable s₁ s₂)]
  have h1 : ∫ t in (0:ℝ)..s₁, max (a - mm t s₁) 0 ≤ ∫ t in (0:ℝ)..s₁, max (a - mm t s₂) 0 := by
    apply intervalIntegral.integral_mono_on h0 ((phi_cont s₁ a).intervalIntegrable 0 s₁)
      ((phi_cont s₂ a).intervalIntegrable 0 s₁)
    intro t ht
    have hle : mm t s₂ ≤ mm t s₁ := mm_anti ht.2 h12.le
    exact max_le_max (by linarith) le_rfl
  have h2 : 0 < ∫ t in s₁..s₂, max (a - mm t s₂) 0 := by
    apply intervalIntegral.integral_pos h12 (phi_cont s₂ a).continuousOn
      (fun t _ => le_max_right _ _)
    refine ⟨s₁, Set.left_mem_Icc.mpr h12.le, ?_⟩
    have h3 := mm_le hu.1 hu.2
    exact lt_max_of_lt_left (by linarith)
  linarith

lemma chord_left {s a : ℝ} (hs : 0 ≤ s) (ha0 : 0 ≤ a) (ha : a ≤ e s) :
    ∃ l ∈ Set.Icc 0 s, e l = a ∧ ∀ u ∈ Set.Icc l s, a ≤ e u := by
  have hSc : IsClosed (Set.Icc 0 s ∩ e ⁻¹' Set.Iic a) :=
    isClosed_Icc.inter (isClosed_Iic.preimage e_continuous)
  have hSne : (Set.Icc 0 s ∩ e ⁻¹' Set.Iic a).Nonempty :=
    ⟨0, ⟨le_rfl, hs⟩, by simp [e_zero, ha0]⟩
  have hSb : BddAbove (Set.Icc 0 s ∩ e ⁻¹' Set.Iic a) := ⟨s, fun u hu => hu.1.2⟩
  have hl := hSc.csSup_mem hSne hSb
  have hgt : ∀ u ∈ Set.Icc (sSup (Set.Icc 0 s ∩ e ⁻¹' Set.Iic a)) s,
      u ≠ sSup (Set.Icc 0 s ∩ e ⁻¹' Set.Iic a) → a < e u := by
    intro u hu hne
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : u ∈ Set.Icc 0 s ∩ e ⁻¹' Set.Iic a := ⟨⟨hl.1.1.trans hu.1, hu.2⟩, hcon⟩
    have h2 := le_csSup hSb h1
    exact hne (le_antisymm h2 hu.1)
  have hla : e (sSup (Set.Icc 0 s ∩ e ⁻¹' Set.Iic a)) = a := by
    apply le_antisymm hl.2
    by_contra hcon
    rw [not_le] at hcon
    have hIVT := intermediate_value_Icc hl.1.2 e_continuous.continuousOn
    obtain ⟨u, hu, hue⟩ := hIVT ⟨hcon.le, ha⟩
    have hne : u ≠ sSup (Set.Icc 0 s ∩ e ⁻¹' Set.Iic a) := by
      intro h1; rw [h1] at hue; linarith
    have h2 := hgt u hu hne
    linarith
  refine ⟨_, hl.1, hla, fun u hu => ?_⟩
  rcases eq_or_ne u (sSup (Set.Icc 0 s ∩ e ⁻¹' Set.Iic a)) with h1 | hne
  · rw [h1]; exact hla.ge
  · exact (hgt u hu hne).le

noncomputable def sc (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (x 0 + 1) / 2

noncomputable def th (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 - (|x 1| + max (-(x 2)) 0) / 2

noncomputable def fval (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (e (sc x) * th x, G (sc x) (e (sc x) * th x))

lemma sc_continuous : Continuous sc := by unfold sc; fun_prop

lemma th_continuous : Continuous th := by unfold th; fun_prop

lemma fval_continuous : Continuous fval := by
  unfold fval
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => e (sc x) * th x) :=
    (e_continuous.comp sc_continuous).mul th_continuous
  exact h1.prodMk (G_continuous.comp (sc_continuous.prodMk h1))

noncomputable def f : C(OMA.S_mo_339745.Sphere, ℝ × ℝ) :=
  ⟨fun x => fval x.1, fval_continuous.comp continuous_subtype_val⟩

lemma sph_sq (x : OMA.S_mo_339745.Sphere) : (x.1 0)^2 + (x.1 1)^2 + (x.1 2)^2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm] at h
  have h2 : ‖x.1‖^2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h2
  exact h2

lemma sc_mem (x : OMA.S_mo_339745.Sphere) : sc x.1 ∈ Set.Icc (0:ℝ) 1 := by
  have h := sph_sq x
  have h1 : |x.1 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
    (by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2)])
  have h2 := abs_le.mp h1
  unfold sc
  constructor <;> linarith [h2.1, h2.2]

lemma th_mem (x : OMA.S_mo_339745.Sphere) : 0 ≤ th x.1 ∧ th x.1 ≤ 1 := by
  have h := sph_sq x
  have h1 : |x.1 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
    (by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 2)])
  have h2 : |x.1 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp
    (by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)])
  have h3 : max (-(x.1 2)) 0 ≤ 1 := max_le (by linarith [(abs_le.mp h2).1]) zero_le_one
  have h4 : 0 ≤ max (-(x.1 2)) 0 := le_max_right _ _
  have h5 := abs_nonneg (x.1 1)
  unfold th
  constructor <;> linarith

lemma uniq (n : ℕ) (s₀ : ℝ) (h0 : cos (π * 9^n * s₀) = 0) (hs0 : 0 ≤ s₀)
    (x : OMA.S_mo_339745.Sphere) (hx : fval x.1 = (e s₀, G s₀ (e s₀))) :
    x.1 0 = 2 * s₀ - 1 ∧ x.1 1 = 0 ∧ 0 ≤ x.1 2 := by
  have hpos : 0 < e s₀ := by
    obtain ⟨u, _, hu⟩ := leaf_between n s₀ h0 (s₀ + 1) (by linarith)
    exact lt_of_le_of_lt (e_nonneg u) hu
  unfold fval at hx
  have ha : e (sc x.1) * th x.1 = e s₀ := congrArg Prod.fst hx
  have hG : G (sc x.1) (e (sc x.1) * th x.1) = G s₀ (e s₀) := congrArg Prod.snd hx
  rw [ha] at hG
  have hsc : sc x.1 = s₀ := by
    by_contra hne
    obtain ⟨u, hu, hue⟩ := leaf_between n s₀ h0 (sc x.1) hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Set.uIcc_of_ge h.le] at hu
      exact (G_lt (sc_mem x).1 h hu hue).ne hG
    · rw [Set.uIcc_of_le h.le] at hu
      exact (G_lt hs0 h hu hue).ne' hG
  rw [hsc] at ha
  have hth : th x.1 = 1 := by
    have h1 : e s₀ * th x.1 = e s₀ * 1 := by rw [ha, mul_one]
    exact mul_left_cancel₀ hpos.ne' h1
  unfold th at hth
  unfold sc at hsc
  have h3 : 0 ≤ max (-(x.1 2)) 0 := le_max_right _ _
  have h4 := abs_nonneg (x.1 1)
  have h5 : |x.1 1| = 0 := by linarith
  have h6 := le_max_left (-(x.1 2)) 0
  exact ⟨by linarith, abs_eq_zero.mp h5, by linarith⟩

lemma sph_ext (a b : OMA.S_mo_339745.Sphere) (c : ℝ)
    (ha : a.1 0 = c ∧ a.1 1 = 0 ∧ 0 ≤ a.1 2) (hb : b.1 0 = c ∧ b.1 1 = 0 ∧ 0 ≤ b.1 2) :
    a = b := by
  have h1 := sph_sq a
  have h2 := sph_sq b
  rw [ha.1, ha.2.1] at h1
  rw [hb.1, hb.2.1] at h2
  have h3 : a.1 2 = b.1 2 := (sq_eq_sq₀ ha.2.2 hb.2.2).mp (by linarith)
  apply Subtype.ext
  ext i
  fin_cases i
  · show a.1 0 = b.1 0
    rw [ha.1, hb.1]
  · show a.1 1 = b.1 1
    rw [ha.2.1, hb.2.1]
  · exact h3

noncomputable def top (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * s - 1, 0, Real.sqrt (1 - (2 * s - 1)^2)]

lemma top_mem (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    top s ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h1 : (0:ℝ) ≤ 1 - (2 * s - 1)^2 := by nlinarith [hs.1, hs.2]
  simp [top, Real.sq_sqrt h1]

lemma fval_top (s : ℝ) : fval (top s) = (e s, G s (e s)) := by
  have h1 : sc (top s) = s := by
    simp [sc, top]
  have h2 : th (top s) = 1 := by
    simp [th, top]
  unfold fval
  rw [h1, h2, mul_one]

lemma key (V : Set (Set.range f)) (hne : V.Nonempty) (hVo : IsOpen V) :
    ∃ y ∈ V, ∀ a b : OMA.S_mo_339745.Sphere, f a = y.val → f b = y.val → a = b := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨U, hUo, hUV⟩ := isOpen_induced_iff.mp hVo
  obtain ⟨x, hx⟩ := y.2
  have hyU : fval x.1 ∈ U := by
    have h1 : y ∈ Subtype.val ⁻¹' U := by rw [hUV]; exact hy
    have h2 : y.1 ∈ U := h1
    rw [← hx] at h2
    exact h2
  have hs := sc_mem x
  have hth := th_mem x
  obtain ⟨l, hl, hla, hlu⟩ := chord_left hs.1 (mul_nonneg (e_nonneg _) hth.1)
    (mul_le_of_le_one_right (e_nonneg _) hth.2)
  have hGl : G l (e (sc x.1) * th x.1) = G (sc x.1) (e (sc x.1) * th x.1) :=
    G_eq hl.1 hl.2 hlu
  have hg : Continuous (fun r : ℝ => (e r, G r (e r))) :=
    e_continuous.prodMk (G_continuous.comp (continuous_id.prodMk e_continuous))
  have hgl : (e l, G l (e l)) = fval x.1 := by
    unfold fval
    rw [hla, hGl]
  have hlc : l ∈ closure (Set.Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨hl.1, hl.2.trans hs.2⟩
  have hOne := mem_closure_iff.mp hlc _ (hUo.preimage hg)
    (by show (e l, G l (e l)) ∈ U; rw [hgl]; exact hyU)
  obtain ⟨n, s₀, hs₀, hcos⟩ := leaf_dense _ ((hUo.preimage hg).inter isOpen_Ioo) hOne
  have hmem := top_mem s₀ ⟨hs₀.2.1.le, hs₀.2.2.le⟩
  refine ⟨⟨f ⟨top s₀, hmem⟩, ⟨top s₀, hmem⟩, rfl⟩, ?_, ?_⟩
  · have h1 : (⟨f ⟨top s₀, hmem⟩, ⟨top s₀, hmem⟩, rfl⟩ : Set.range f) ∈ Subtype.val ⁻¹' U := by
      show fval (top s₀) ∈ U
      rw [fval_top]
      exact hs₀.1
    rw [hUV] at h1
    exact h1
  · intro a b ha hb
    have ha' : fval a.1 = (e s₀, G s₀ (e s₀)) := by rw [← fval_top]; exact ha
    have hb' : fval b.1 = (e s₀, G s₀ (e s₀)) := by rw [← fval_top]; exact hb
    exact sph_ext a b _ (uniq n s₀ hcos hs₀.2.1.le a ha') (uniq n s₀ hcos hs₀.2.1.le b hb')

end OMA.D339745

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339745.main) := by
  intro h
  obtain ⟨V, hne, hVo, hV⟩ := h OMA.D339745.f
  obtain ⟨y, hy, huniq⟩ := OMA.D339745.key V hne hVo
  obtain ⟨a, b, hab, ha, hb⟩ := hV y hy
  exact hab (huniq a b ha hb)
