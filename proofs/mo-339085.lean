import OMAStatements.S_mo_339085
import Mathlib

namespace OMA

lemma l339085_odd_of_coprime {r M : ℤ} (h : IsCoprime r M) (hM : 2 ∣ M) :
    ∃ k, r = 2 * k + 1 := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' r
  · exfalso
    have : IsUnit (2 : ℤ) := h.isUnit_of_dvd' ⟨k, hk⟩ hM
    rw [Int.isUnit_iff] at this
    omega
  · exact ⟨k, hk⟩

lemma l339085_ne_zero {r t m : ℤ} (hr : 1 < r) (hrM : IsCoprime r (2 * m)) :
    m ^ 2 - r * t ≠ 0 := by
  intro h0
  have hrm : IsCoprime r m := hrM.of_mul_right_right
  have hrm2 : IsCoprime r (m ^ 2) := hrm.pow_right
  have hdvd : r ∣ m ^ 2 := ⟨t, by linarith⟩
  have : IsUnit r := hrm2.isUnit_of_dvd' (dvd_refl r) hdvd
  rw [Int.isUnit_iff] at this
  omega

lemma l339085_case_odd (r t j : ℤ) :
    IsGreatest {T : ℤ | 0 < T ∧ ∃ x : ℤ, T ∣ (x ^ 2 - r * t) ∧ T ∣ (2 * x + (2 * j + 1))}
      |(2 * j + 1) ^ 2 - 4 * r * t| := by
  have hD : (2 * j + 1) ^ 2 - 4 * r * t ≠ 0 := by
    have : (2 * j + 1) ^ 2 - 4 * r * t = 2 * (2 * j ^ 2 + 2 * j - 2 * r * t) + 1 := by ring
    rw [this]
    generalize (2 * j ^ 2 + 2 * j - 2 * r * t) = w
    omega
  constructor
  · refine ⟨abs_pos.mpr hD, 2 * j ^ 2 + j - 2 * r * t, ?_, ?_⟩
    · rw [abs_dvd]
      exact ⟨j ^ 2 - r * t, by ring⟩
    · rw [abs_dvd]
      exact ⟨1, by ring⟩
  · rintro T ⟨hT, x, h1, h2⟩
    apply Int.le_of_dvd (abs_pos.mpr hD)
    rw [dvd_abs]
    have : (2 * j + 1) ^ 2 - 4 * r * t
        = (2 * x + (2 * j + 1)) * ((2 * j + 1) - 2 * x) + 4 * (x ^ 2 - r * t) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right h1 _)

lemma l339085_case_even_odd (r t m : ℤ) (ha : ¬ 2 ∣ |m ^ 2 - r * t|) :
    IsGreatest {T : ℤ | 0 < T ∧ ∃ x : ℤ, T ∣ (x ^ 2 - r * t) ∧ T ∣ (2 * x + 2 * m)}
      (2 * |m ^ 2 - r * t|) := by
  rw [dvd_abs] at ha
  obtain ⟨b, hb⟩ : ∃ b, m ^ 2 - r * t = 2 * b + 1 := by
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (m ^ 2 - r * t)
    · exact absurd ⟨k, hk⟩ ha
    · exact ⟨k, hk⟩
  have hs0 : m ^ 2 - r * t ≠ 0 := by rw [hb]; omega
  have hpos : 0 < 2 * |m ^ 2 - r * t| := by
    have := abs_pos.mpr hs0
    linarith
  have h2abs : 2 * |m ^ 2 - r * t| = |2 * (m ^ 2 - r * t)| := by
    rw [abs_mul]; norm_num
  constructor
  · refine ⟨hpos, m ^ 2 - r * t - m, ?_, ?_⟩
    · rw [h2abs, abs_dvd]
      exact ⟨b - m + 1, by linear_combination (m ^ 2 - r * t) * hb⟩
    · rw [h2abs, abs_dvd]
      exact ⟨1, by ring⟩
  · rintro T ⟨hT, x, h1, h2⟩
    apply Int.le_of_dvd hpos
    rw [h2abs, dvd_abs]
    have : 2 * (m ^ 2 - r * t) = 2 * (x ^ 2 - r * t) - (x - m) * (2 * x + 2 * m) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

lemma l339085_case_even_even (r t m : ℤ) (hr : 1 < r) (hrM : IsCoprime r (2 * m))
    (htM : IsCoprime t (2 * m)) (ha : 2 ∣ |m ^ 2 - r * t|) :
    IsGreatest {T : ℤ | 0 < T ∧ ∃ x : ℤ, T ∣ (x ^ 2 - r * t) ∧ T ∣ (2 * x + 2 * m)}
      |m ^ 2 - r * t| := by
  have hs0 : m ^ 2 - r * t ≠ 0 := l339085_ne_zero hr hrM
  rw [dvd_abs] at ha
  obtain ⟨r1, hr1⟩ := l339085_odd_of_coprime hrM (dvd_mul_right 2 m)
  obtain ⟨t1, ht1⟩ := l339085_odd_of_coprime htM (dvd_mul_right 2 m)
  obtain ⟨m1, hm1⟩ : ∃ m1, m = 2 * m1 + 1 := by
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
    · exfalso
      have : m ^ 2 - r * t = 2 * (2 * k ^ 2 - 2 * r1 * t1 - r1 - t1 - 1) + 1 := by
        rw [hk, hr1, ht1]; ring
      rw [this] at ha
      generalize (2 * k ^ 2 - 2 * r1 * t1 - r1 - t1 - 1) = w at ha
      omega
    · exact ⟨k, hk⟩
  constructor
  · refine ⟨abs_pos.mpr hs0, -m, ?_, ?_⟩
    · rw [abs_dvd]; exact ⟨1, by ring⟩
    · rw [abs_dvd]; exact ⟨0, by ring⟩
  · rintro T ⟨hT, x, h1, h2⟩
    apply Int.le_of_dvd (abs_pos.mpr hs0)
    rw [dvd_abs]
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' x
    · have hodd : x ^ 2 - r * t = 2 * (2 * k ^ 2 - 2 * r1 * t1 - r1 - t1 - 1) + 1 := by
        rw [hk, hr1, ht1]; ring
      obtain ⟨j, hj | hj⟩ := Int.even_or_odd' T
      · exfalso
        have h2T : (2:ℤ) ∣ T := ⟨j, hj⟩
        have h3 := dvd_trans h2T h1
        rw [hodd] at h3
        generalize (2 * k ^ 2 - 2 * r1 * t1 - r1 - t1 - 1) = w at h3
        omega
      · have h3 : T ∣ x + m := by
          have : x + m = T * (x + m) - j * (2 * x + 2 * m) := by rw [hj]; ring
          rw [this]
          exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h2 _)
        have : m ^ 2 - r * t = (x ^ 2 - r * t) - (x - m) * (x + m) := by ring
        rw [this]
        exact dvd_sub h1 (dvd_mul_of_dvd_right h3 _)
    · have : m ^ 2 - r * t = (x ^ 2 - r * t) - (k - m1) * (2 * x + 2 * m) := by
        rw [hk, hm1]; ring
      rw [this]
      exact dvd_sub h1 (dvd_mul_of_dvd_right h2 _)

lemma l339085_core (r t M : ℤ) (hr : 1 < r) (hrM : IsCoprime r M) (htM : IsCoprime t M) :
    IsGreatest {T : ℤ | 0 < T ∧ ∃ x : ℤ, T ∣ (x ^ 2 - r * t) ∧ T ∣ (2 * x + M)}
      (if 2 ∣ M then (if 2 ∣ |(M / 2) ^ 2 - r * t| then |(M / 2) ^ 2 - r * t|
        else 2 * |(M / 2) ^ 2 - r * t|) else |M ^ 2 - 4 * r * t|) := by
  by_cases hM : 2 ∣ M
  · rw [if_pos hM]
    obtain ⟨m, rfl⟩ := hM
    have hm : 2 * m / 2 = m := by omega
    rw [hm]
    by_cases ha : 2 ∣ |m ^ 2 - r * t|
    · rw [if_pos ha]
      exact l339085_case_even_even r t m hr hrM htM ha
    · rw [if_neg ha]
      exact l339085_case_even_odd r t m ha
  · rw [if_neg hM]
    obtain ⟨j, hj⟩ : ∃ j, M = 2 * j + 1 := by
      obtain ⟨k, hk | hk⟩ := Int.even_or_odd' M
      · exact absurd ⟨k, hk⟩ hM
      · exact ⟨k, hk⟩
    subst hj
    exact l339085_case_odd r t j

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_339085.main := by
  intro ε c C hε hc hcC
  have he0 : (0:ℝ) < 1 / 4 + ε := by linarith
  refine ⟨(2 / c) ^ ((1:ℝ) / 4 + ε)⁻¹, by positivity, ?_⟩
  intro K hK u v r t M hrt hrM htM hr ht hM a
  have hu : 2 / c ≤ K ^ ((1:ℝ) / 4 + ε) := by
    have h1 : ((2 / c) ^ ((1:ℝ) / 4 + ε)⁻¹) ^ ((1:ℝ) / 4 + ε) ≤ K ^ ((1:ℝ) / 4 + ε) :=
      Real.rpow_le_rpow (by positivity) hK he0.le
    rwa [Real.rpow_inv_rpow (by positivity) he0.ne'] at h1
  have hr1 : (1:ℤ) < r := by
    have h2 : c * (2 / c) ≤ (r:ℝ) := le_trans (mul_le_mul_of_nonneg_left hu hc.le) hr.1
    have h3 : c * (2 / c) = 2 := by field_simp
    have h4 : (1:ℝ) < r := by linarith
    exact_mod_cast h4
  exact OMA.l339085_core r t M hr1 hrM htM
