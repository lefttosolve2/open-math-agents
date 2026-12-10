import OMAStatements.S_mse_4263930

open OMA.S_mse_4263930

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  have hA : 0 < (2 : ℤ)^r := by positivity
  rcases le_total ((2 : ℤ)^r) t with hAt | hAt
  · have hmin : min ((2 : ℤ)^r) t = (2 : ℤ)^r := min_eq_left hAt
    have hmax : max ((2 : ℤ)^r) t = t := max_eq_right hAt
    have habs : |(2 : ℤ)^r - t| = t - (2 : ℤ)^r := by
      rw [abs_of_nonpos (sub_nonpos.mpr hAt)]
      ring
    rw [hmin, hmax] at hm
    rw [hmin, habs]
    have h₁ : 0 ≤ t - m - 1 := by omega
    have h₂ : 0 ≤ m + (2 : ℤ)^r := by omega
    nlinarith [mul_nonneg h₁ h₂]
  · have hmin : min ((2 : ℤ)^r) t = t := min_eq_right hAt
    have hmax : max ((2 : ℤ)^r) t = (2 : ℤ)^r := max_eq_left hAt
    have habs : |(2 : ℤ)^r - t| = (2 : ℤ)^r - t :=
      abs_of_nonneg (sub_nonneg.mpr hAt)
    rw [hmin, hmax] at hm
    rw [hmin, habs]
    have h₁ : 0 ≤ (2 : ℤ)^r - m - 1 := by omega
    have h₂ : 0 ≤ m + t := by omega
    nlinarith [mul_nonneg h₁ h₂]
