import OMAStatements.S_mo_272457
import Mathlib

open scoped BigOperators

namespace OMA.P272457

open OMA.S_mo_272457

section hockey

variable {G : Type*} [Fintype G] [AddCommGroup G]

lemma overlap_shift (r : G → ℝ) (x x' : G) :
    ∑ y, min (r (y - x)) (r (y - x')) = overlap r (x - x') := by
  unfold overlap
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  congr 2
  abel

lemma sum_shift (r : G → ℝ) (x : G) : ∑ y, r (y - x) = ∑ y, r y :=
  Equiv.sum_comp (Equiv.subRight x) r

lemma R_diff (r : G → ℝ) (hr : IsPMF r) (a : ℝ) (ha : ∀ g, a ≤ overlap r g) (S : Finset G)
    (x x' : G) : ∑ y ∈ S, r (y - x) - ∑ y ∈ S, r (y - x') ≤ 1 - a := by
  have h1 : ∑ y ∈ S, r (y - x) - ∑ y ∈ S, r (y - x') ≤
      ∑ y, (r (y - x) - min (r (y - x)) (r (y - x'))) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ y ∈ S, (r (y - x) - r (y - x'))
        ≤ ∑ y ∈ S, (r (y - x) - min (r (y - x)) (r (y - x'))) :=
          Finset.sum_le_sum fun y _ => by
            have := min_le_right (r (y - x)) (r (y - x')); linarith
      _ ≤ ∑ y, (r (y - x) - min (r (y - x)) (r (y - x'))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => by
            have := min_le_left (r (y - x)) (r (y - x')); linarith
  rw [Finset.sum_sub_distrib, sum_shift, hr.2, overlap_shift] at h1
  linarith [ha (x - x')]

lemma hockey (r : G → ℝ) (hr : IsPMF r) (a : ℝ) (ha : ∀ g, a ≤ overlap r g) (ν : G → ℝ)
    (hν : ∑ x, ν x ≤ 0) :
    ∑ y, max (convolution ν r y) 0 ≤ (1 - a) * ∑ x, max (ν x) 0 := by
  classical
  set S := Finset.univ.filter (fun y => 0 < convolution ν r y) with hS
  set R : G → ℝ := fun x => ∑ y ∈ S, r (y - x) with hRdef
  have hR0 : ∀ x, 0 ≤ R x := fun x => Finset.sum_nonneg fun y _ => hr.1 _
  have hL : ∑ y, max (convolution ν r y) 0 = ∑ x, ν x * R x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => 0 < convolution ν r y)]
    have h1 : ∑ y ∈ Finset.univ.filter (fun y => ¬ 0 < convolution ν r y),
        max (convolution ν r y) 0 = 0 :=
      Finset.sum_eq_zero fun y hy => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
        exact max_eq_right hy
    rw [h1, add_zero, ← hS]
    rw [Finset.sum_congr rfl fun y hy => max_eq_left (Finset.mem_filter.1 hy).2.le]
    unfold convolution
    rw [Finset.sum_comm]
    simp only [hRdef, Finset.mul_sum]
  set α := ∑ x, max (ν x) 0 with hα
  set β := ∑ x, max (-ν x) 0 with hβ
  set S1 := ∑ x, max (ν x) 0 * R x with hS1
  set S2 := ∑ x, max (-ν x) 0 * R x with hS2
  have hsplit : ∑ x, ν x * R x = S1 - S2 := by
    rw [hS1, hS2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hαβ : α - β = ∑ x, ν x := by
    rw [hα, hβ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => max_zero_sub_max_neg_zero_eq_self _
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun x _ => le_max_right _ _
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun x _ => le_max_right _ _
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun x _ => mul_nonneg (le_max_right _ _) (hR0 x)
  have hkey : β * S1 - α * S2 ≤ α * β * (1 - a) := by
    have e1 : β * S1 - α * S2 =
        ∑ x, ∑ x', max (ν x) 0 * max (-ν x') 0 * (R x - R x') := by
      rw [hβ, hS1, hα, hS2, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ)
        (t := Finset.univ) (f := fun x' x => max (-ν x') 0 * (max (ν x) 0 * R x)),
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x' _
      ring
    have e2 : α * β * (1 - a) = ∑ x, ∑ x', max (ν x) 0 * max (-ν x') 0 * (1 - a) := by
      rw [hα, hβ, Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
    rw [e1, e2]
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro x' _
    exact mul_le_mul_of_nonneg_left (R_diff r hr a ha S x x')
      (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  rw [hL, hsplit]
  rcases hβ0.lt_or_eq with hβp | hβz
  · have h3 : β * (S1 - S2) ≤ β * ((1 - a) * α) := by nlinarith
    exact le_of_mul_le_mul_left h3 hβp
  · have hαz : α = 0 := by linarith
    have hS1z : S1 = 0 := by
      rw [hS1]
      apply Finset.sum_eq_zero
      intro x _
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => le_max_right (ν x) 0)).1 hαz x
        (Finset.mem_univ _)
      rw [this, zero_mul]
    rw [hS1z, hαz]
    linarith

end hockey

section integrals

lemma uIcc_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Set.uIcc a b ⊆ Set.Ioi 0 := by
  intro x hx
  rcases Set.mem_uIcc.1 hx with h | h
  · exact lt_of_lt_of_le ha h.1
  · exact lt_of_lt_of_le hb h.1

lemma H1_cont (P Q : ℝ) : ContinuousOn (fun γ : ℝ => max (P - γ * Q) 0 / γ) (Set.Ioi 0) :=
  ContinuousOn.div (by fun_prop) continuousOn_id fun x hx => (ne_of_gt hx)

lemma H1_int (P Q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun γ : ℝ => max (P - γ * Q) 0 / γ) MeasureTheory.volume a b :=
  ((H1_cont P Q).mono (uIcc_pos ha hb)).intervalIntegrable

lemma H2_int (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => max (s * Q - P) 0 / s) MeasureTheory.volume a b := by
  apply IntervalIntegrable.mono_fun' (g := fun _ => Q) intervalIntegrable_const
  · exact (by fun_prop : Measurable (fun s : ℝ => max (s * Q - P) 0 / s)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun s => ?_
    simp only [Real.norm_eq_abs]
    rcases lt_trichotomy s 0 with hs | hs | hs
    · have : max (s * Q - P) 0 = 0 := max_eq_right (by nlinarith)
      rw [this, zero_div, abs_zero]; exact hQ
    · rw [hs, div_zero, abs_zero]; exact hQ
    · rw [abs_of_nonneg (div_nonneg (le_max_right _ _) hs.le), div_le_iff₀ hs]
      apply max_le (by nlinarith) (by nlinarith)

lemma int1 (P Q Γ : ℝ) (hP : 0 ≤ P) (hQ : 0 < Q) (hΓ1 : 1 ≤ Γ) (hΓ : P / Q ≤ Γ) :
    ∫ γ in (1 : ℝ)..Γ, max (P - γ * Q) 0 / γ =
      if Q ≤ P then P * Real.log (P / Q) - P + Q else 0 := by
  split_ifs with h
  · have hc : 1 ≤ P / Q := by rw [le_div_iff₀ hQ]; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := P / Q)
      (H1_int P Q one_pos (by linarith)) (H1_int P Q (by linarith) (by linarith))]
    have e1 : ∫ γ in (1 : ℝ)..P / Q, max (P - γ * Q) 0 / γ =
        ∫ γ in (1 : ℝ)..P / Q, (P * γ⁻¹ - Q) := by
      apply intervalIntegral.integral_congr
      intro γ hγ
      rw [Set.uIcc_of_le hc] at hγ
      have hγ0 : 0 < γ := by linarith [hγ.1]
      have : P - γ * Q ≥ 0 := by
        have := hγ.2; rw [le_div_iff₀ hQ] at this; linarith
      simp only
      rw [max_eq_left this]
      field_simp
    have e2 : ∫ γ in P / Q..Γ, max (P - γ * Q) 0 / γ = ∫ γ in P / Q..Γ, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro γ hγ
      rw [Set.uIcc_of_le hΓ] at hγ
      have : P - γ * Q ≤ 0 := by
        have := hγ.1; rw [div_le_iff₀ hQ] at this; linarith
      simp only
      rw [max_eq_right this, zero_div]
    rw [e1, e2, intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith),
      intervalIntegral.integral_const, div_one]
    · simp only [smul_eq_mul]
      field_simp
      ring
    · exact (intervalIntegral.intervalIntegrable_inv (fun x hx => (ne_of_gt
        (uIcc_pos one_pos (by linarith) hx))) continuousOn_id).const_mul P
    · exact intervalIntegrable_const
  · push Not at h
    have : ∫ γ in (1 : ℝ)..Γ, max (P - γ * Q) 0 / γ = ∫ γ in (1 : ℝ)..Γ, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro γ hγ
      rw [Set.uIcc_of_le hΓ1] at hγ
      have : P - γ * Q ≤ 0 := by nlinarith [hγ.1]
      simp only
      rw [max_eq_right this, zero_div]
    rw [this, intervalIntegral.integral_zero]

lemma int2 (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 < Q) :
    ∫ s in (0 : ℝ)..1, max (s * Q - P) 0 / s =
      if Q ≤ P then 0 else P * Real.log (P / Q) - P + Q := by
  split_ifs with h
  · have : ∫ s in (0 : ℝ)..1, max (s * Q - P) 0 / s = ∫ s in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have : s * Q - P ≤ 0 := by nlinarith [hs.2]
      simp only
      rw [max_eq_right this, zero_div]
    rw [this, intervalIntegral.integral_zero]
  · push Not at h
    rcases hP.lt_or_eq with hP0 | hP0
    · have hc0 : 0 < P / Q := div_pos hP0 hQ
      have hc1 : P / Q ≤ 1 := by rw [div_le_iff₀ hQ]; linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := P / Q)
        (H2_int P Q hP hQ.le _ _) (H2_int P Q hP hQ.le _ _)]
      have e1 : ∫ s in (0 : ℝ)..P / Q, max (s * Q - P) 0 / s = ∫ s in (0 : ℝ)..P / Q, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hc0.le] at hs
        have : s * Q - P ≤ 0 := by
          have := hs.2; rw [le_div_iff₀ hQ] at this; linarith
        simp only
        rw [max_eq_right this, zero_div]
      have e2 : ∫ s in P / Q..1, max (s * Q - P) 0 / s = ∫ s in P / Q..1, (Q - P * s⁻¹) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le hc1] at hs
        have hs0 : 0 < s := by linarith [hs.1]
        have : s * Q - P ≥ 0 := by
          have := hs.1; rw [div_le_iff₀ hQ] at this; linarith
        simp only
        rw [max_eq_left this]
        field_simp
      rw [e1, e2, intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, integral_inv_of_pos hc0 one_pos,
        intervalIntegral.integral_const]
      · simp only [smul_eq_mul]
        rw [one_div_div, Real.log_div hQ.ne' hP0.ne', Real.log_div hP0.ne' hQ.ne']
        field_simp
        ring
      · exact intervalIntegrable_const
      · exact (intervalIntegral.intervalIntegrable_inv (fun x hx => (ne_of_gt
          (uIcc_pos hc0 one_pos hx))) continuousOn_id).const_mul P
    · subst hP0
      have : ∫ s in (0 : ℝ)..1, max (s * Q - 0) 0 / s = ∫ s in (0 : ℝ)..1, Q := by
        apply intervalIntegral.integral_congr_ae
        refine Filter.Eventually.of_forall fun s hs => ?_
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hs0 : 0 < s := hs.1
        rw [sub_zero, max_eq_left (by positivity)]
        field_simp
      rw [this, intervalIntegral.integral_const]
      simp

lemma int_sum (P Q Γ : ℝ) (hP : 0 ≤ P) (hQ : 0 < Q) (hΓ1 : 1 ≤ Γ) (hΓ : P / Q ≤ Γ) :
    (∫ γ in (1 : ℝ)..Γ, max (P - γ * Q) 0 / γ) + ∫ s in (0 : ℝ)..1, max (s * Q - P) 0 / s =
      P * Real.log (P / Q) - P + Q := by
  rw [int1 P Q Γ hP hQ hΓ1 hΓ, int2 P Q hP hQ]
  split_ifs <;> ring

end integrals

section main1

variable {G : Type*} [Fintype G] [AddCommGroup G]

lemma sum_shift' (r : G → ℝ) (z : G) : ∑ x, r (z - x) = ∑ y, r y :=
  Equiv.sum_comp (Equiv.subLeft z) r

lemma conv_pmf (p r : G → ℝ) (hp : IsPMF p) (hr : IsPMF r) : IsPMF (convolution p r) := by
  constructor
  · intro z
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (hr.1 _)
  · unfold convolution
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [sum_shift, hr.2, hp.2]

lemma conv_pos (q r : G → ℝ) (hq : ∀ x, 0 < q x) (hr : IsPMF r) (z : G) :
    0 < convolution q r z := by
  unfold convolution
  obtain ⟨x, -, hx⟩ : ∃ x ∈ Finset.univ, (0 : ℝ) < r (z - x) := by
    apply Finset.exists_lt_of_sum_lt
    simp [sum_shift', hr.2]
  exact Finset.sum_pos' (fun x _ => mul_nonneg (hq x).le (hr.1 _))
    ⟨x, Finset.mem_univ _, mul_pos (hq x) hx⟩

lemma conv_lin (p q r : G → ℝ) (c : ℝ) (y : G) :
    convolution (fun x => p x - c * q x) r y = convolution p r y - c * convolution q r y := by
  unfold convolution
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma conv_lin' (p q r : G → ℝ) (c : ℝ) (y : G) :
    convolution (fun x => c * q x - p x) r y = c * convolution q r y - convolution p r y := by
  unfold convolution
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma sum_int {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  have := IntervalIntegrable.sum s h
  rwa [Finset.sum_fn] at this

lemma kl_rep (P Q : G → ℝ) (hP : IsPMF P) (hQ : IsPMF Q) (hQpos : ∀ x, 0 < Q x) (Γ : ℝ)
    (hΓ1 : 1 ≤ Γ) (hΓ : ∀ x, P x / Q x ≤ Γ) :
    kl P Q = (∫ γ in (1 : ℝ)..Γ, ∑ x, max (P x - γ * Q x) 0 / γ) +
      ∫ s in (0 : ℝ)..1, ∑ x, max (s * Q x - P x) 0 / s := by
  rw [intervalIntegral.integral_finsetSum (fun x _ => H1_int (P x) (Q x) one_pos (by linarith)),
    intervalIntegral.integral_finsetSum (fun x _ => H2_int (P x) (Q x) (hP.1 x) (hQpos x).le _ _),
    ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun x _ => int_sum (P x) (Q x) Γ (hP.1 x) (hQpos x) hΓ1 (hΓ x)]
  unfold kl
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hP.2, hQ.2]
  ring

lemma part1 (p q r : G → ℝ) (hp : IsPMF p) (hq : IsPMF q) (hr : IsPMF r)
    (hqpos : ∀ x, 0 < q x) (a : ℝ) (ha : ∀ g, a ≤ overlap r g) :
    kl (convolution p r) (convolution q r) ≤ (1 - a) * kl p q := by
  have hp' := conv_pmf p r hp hr
  have hq' := conv_pmf q r hq hr
  have hq'pos := conv_pos q r hqpos hr
  have hle1 : ∀ (P : G → ℝ), IsPMF P → ∀ x, P x ≤ 1 := fun P hP x =>
    hP.2 ▸ Finset.single_le_sum (fun y _ => hP.1 y) (Finset.mem_univ x)
  set Γ := 1 + ∑ x, (q x)⁻¹ + ∑ y, (convolution q r y)⁻¹ with hΓdef
  have hs1 : 0 ≤ ∑ x, (q x)⁻¹ := Finset.sum_nonneg fun x _ => (inv_pos.2 (hqpos x)).le
  have hs2 : 0 ≤ ∑ y, (convolution q r y)⁻¹ :=
    Finset.sum_nonneg fun y _ => (inv_pos.2 (hq'pos y)).le
  have hΓ1 : 1 ≤ Γ := by linarith
  have hΓq : ∀ x, p x / q x ≤ Γ := fun x => by
    have h1 : p x / q x ≤ (q x)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_pos.2 (hqpos x)).le (hle1 p hp x)
    have h2 : (q x)⁻¹ ≤ ∑ x, (q x)⁻¹ :=
      Finset.single_le_sum (fun y _ => (inv_pos.2 (hqpos y)).le) (Finset.mem_univ x)
    linarith
  have hΓq' : ∀ y, convolution p r y / convolution q r y ≤ Γ := fun y => by
    have h1 : convolution p r y / convolution q r y ≤ (convolution q r y)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_pos.2 (hq'pos y)).le (hle1 _ hp' y)
    have h2 : (convolution q r y)⁻¹ ≤ ∑ y, (convolution q r y)⁻¹ :=
      Finset.single_le_sum (fun y _ => (inv_pos.2 (hq'pos y)).le) (Finset.mem_univ y)
    linarith
  rw [kl_rep _ _ hp' hq' hq'pos Γ hΓ1 hΓq', kl_rep p q hp hq hqpos Γ hΓ1 hΓq, mul_add,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply add_le_add
  · apply intervalIntegral.integral_mono_on hΓ1
    · exact sum_int _ _ _ _ fun y _ => H1_int _ _ one_pos (by linarith)
    · exact (sum_int _ _ _ _ fun y _ => H1_int _ _ one_pos (by linarith)).const_mul _
    · intro γ hγ
      have hγ0 : 0 < γ := by linarith [hγ.1]
      rw [← Finset.sum_div, ← Finset.sum_div, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hγ0.le
      have hconv : ∀ y, convolution p r y - γ * convolution q r y =
          convolution (fun x => p x - γ * q x) r y := fun y => (conv_lin p q r γ y).symm
      simp_rw [hconv]
      apply hockey r hr a ha
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hq.2]
      nlinarith [hγ.1]
  · apply intervalIntegral.integral_mono_on zero_le_one
    · exact sum_int _ _ _ _ fun y _ => H2_int _ _ (hp'.1 y) (hq'pos y).le _ _
    · exact (sum_int _ _ _ _ fun y _ => H2_int _ _ (hp.1 y) (hqpos y).le _ _).const_mul _
    · intro s hs
      rw [← Finset.sum_div, ← Finset.sum_div, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hs.1
      have hconv : ∀ y, s * convolution q r y - convolution p r y =
          convolution (fun x => s * q x - p x) r y := fun y => (conv_lin' p q r s y).symm
      simp_rw [hconv]
      apply hockey r hr a ha
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hq.2]
      nlinarith [hs.2]

end main1

section part2

open Filter Topology

noncomputable def pp : ZMod 2 → ℝ := fun x => if x = 0 then 1 / 4 else 3 / 4
noncomputable def qq : ZMod 2 → ℝ := fun _ => 1 / 2
noncomputable def rr (t : ℝ) : ZMod 2 → ℝ := fun x => if x = 0 then 1 - t else t

lemma univ2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma sum2 (f : ZMod 2 → ℝ) : ∑ x, f x = f 0 + f 1 := by
  rw [univ2, Finset.sum_pair (by decide)]

lemma one_ne : (1 : ZMod 2) ≠ 0 := by decide
lemma zs1 : (0 : ZMod 2) - 1 = 1 := by decide
lemma os0 : (1 : ZMod 2) - 0 = 1 := by decide
lemma os1 : (1 : ZMod 2) - 1 = 0 := by decide

noncomputable def F (t : ℝ) : ℝ :=
  (1 / 4 + t / 2) * Real.log ((1 / 4 + t / 2) / (1 / 2)) +
    (3 / 4 - t / 2) * Real.log ((3 / 4 - t / 2) / (1 / 2))

lemma klF (t : ℝ) : kl (convolution pp (rr t)) (convolution qq (rr t)) = F t := by
  have c0 : convolution pp (rr t) 0 = 1 / 4 + t / 2 := by
    simp only [convolution, sum2, pp, rr, sub_zero, zs1, if_pos, one_ne, if_false]
    norm_num; ring
  have c1 : convolution pp (rr t) 1 = 3 / 4 - t / 2 := by
    simp only [convolution, sum2, pp, rr, os0, os1, if_pos, one_ne, if_false]
    norm_num; ring
  have d : ∀ z, convolution qq (rr t) z = 1 / 2 := by
    intro z
    simp only [convolution, qq]
    rw [← Finset.mul_sum, sum_shift' (rr t) z, sum2]
    simp only [rr, one_ne, if_false, if_true]
    norm_num
  rw [kl, sum2, c0, c1, d 0, d 1]
  rfl

lemma klpq : kl pp qq = F 0 := by
  simp only [kl, sum2, pp, qq, F, one_ne, if_false]
  norm_num

lemma F0_pos : 0 < F 0 := by
  have h : F 0 = 3 / 4 * Real.log 3 - Real.log 2 := by
    simp only [F]
    norm_num
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
    ring
  rw [h]
  have h27 : Real.log 16 < Real.log 27 := Real.log_lt_log (by norm_num) (by norm_num)
  have e1 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have e2 : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
  linarith

lemma F_cont : ContinuousAt F 0 := by
  unfold F
  fun_prop (disch := norm_num)

lemma part2 (c : ℝ) (hc : c < 1) :
    ∃ p q r : ZMod 2 → ℝ, IsPMF p ∧ IsPMF q ∧ IsPMF r ∧
      (∀ x, 0 < p x ∧ 0 < q x ∧ 0 < r x) ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      c * kl p q < kl (convolution p r) (convolution q r) := by
  have h0 : c * F 0 < F 0 := by nlinarith [F0_pos]
  have hev := F_cont.eventually (lt_mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t := min (ε / 2) (1 / 8) with htdef
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t ≤ 1 / 8 := min_le_right _ _
  have htε : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hFt := hball htε
  refine ⟨pp, qq, rr t, ⟨fun x => ?_, ?_⟩, ⟨fun x => ?_, ?_⟩, ⟨fun x => ?_, ?_⟩, fun x => ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [pp]; split_ifs <;> norm_num
  · rw [sum2]; simp only [pp, one_ne, if_false, if_true]; norm_num
  · simp only [qq]; norm_num
  · rw [sum2]; simp only [qq]; norm_num
  · simp only [rr]; split_ifs <;> linarith
  · rw [sum2]; simp only [rr, one_ne, if_false, if_true]; ring
  · simp only [pp, qq, rr]
    refine ⟨by split_ifs <;> norm_num, by norm_num, by split_ifs <;> linarith⟩
  · intro h
    have := congrFun h 0
    simp only [pp, qq, if_true] at this
    norm_num at this
  · intro h
    have := congrFun h 0
    simp only [pp, rr, if_true] at this
    linarith
  · intro h
    have := congrFun h 0
    simp only [qq, rr, if_true] at this
    linarith
  · rw [klpq, klF]
    exact hFt

end part2

end OMA.P272457

theorem OMA.solution : type_of% @OMA.S_mo_272457.main := by
  refine ⟨fun G _ _ p q r hp hq hr hqpos a _ ha => OMA.P272457.part1 p q r hp hq hr hqpos a ha,
    fun c hc => OMA.P272457.part2 c hc⟩
