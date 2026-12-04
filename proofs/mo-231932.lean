import OMAStatements.S_mo_231932
import Mathlib

open OMA.S_mo_231932 in
theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp hp1
  have h1p : 0 < 1 - p := by linarith
  have h1p' : 1 - p ≠ 0 := h1p.ne'
  have hp' : p ≠ 0 := hp.ne'
  refine ⟨?_, ?_⟩
  · intro x hx0 hx1
    by_cases hx : x < p
    · have he : enc p x = (true, x / p) := by
        unfold enc
        exact if_pos hx
      rw [he]
      refine ⟨div_nonneg hx0 hp.le, (div_lt_one hp).mpr hx, ?_⟩
      have hd : dec p true (x / p) = p * (x / p) := by
        unfold dec
        exact if_pos rfl
      show dec p true (x / p) = x
      rw [hd]
      field_simp
    · have he : enc p x = (false, (x - p) / (1 - p)) := by
        unfold enc
        exact if_neg hx
      rw [he]
      have hxp : p ≤ x := not_lt.mp hx
      refine ⟨div_nonneg (by linarith) h1p.le, (div_lt_one h1p).mpr (by linarith), ?_⟩
      have hd : dec p false ((x - p) / (1 - p)) = p + (1 - p) * ((x - p) / (1 - p)) := by
        unfold dec
        exact if_neg (by simp)
      show dec p false ((x - p) / (1 - p)) = x
      rw [hd]
      have hc : (1 - p) * ((x - p) / (1 - p)) = x - p := by
        field_simp
      rw [hc]
      ring
  · intro b u hu0 hu1
    cases b
    · have hd : dec p false u = p + (1 - p) * u := by
        unfold dec
        exact if_neg (by simp)
      rw [hd]
      have hnn : 0 ≤ (1 - p) * u := mul_nonneg h1p.le hu0
      have hlt : (1 - p) * u < 1 - p := by
        nlinarith [mul_pos h1p (sub_pos.mpr hu1)]
      refine ⟨by linarith, by linarith, ?_⟩
      have hn : ¬ (p + (1 - p) * u < p) := by linarith
      have he : enc p (p + (1 - p) * u) = (false, (p + (1 - p) * u - p) / (1 - p)) := by
        unfold enc
        exact if_neg hn
      rw [he]
      have hc : (p + (1 - p) * u - p) / (1 - p) = u := by
        have h2 : p + (1 - p) * u - p = u * (1 - p) := by ring
        rw [h2]
        exact mul_div_cancel_right₀ u h1p'
      rw [hc]
    · have hd : dec p true u = p * u := by
        unfold dec
        exact if_pos rfl
      rw [hd]
      have hnn : 0 ≤ p * u := mul_nonneg hp.le hu0
      have hlt : p * u < p := by
        nlinarith [mul_pos hp (sub_pos.mpr hu1)]
      refine ⟨hnn, by linarith, ?_⟩
      have he : enc p (p * u) = (true, p * u / p) := by
        unfold enc
        exact if_pos hlt
      rw [he]
      have hc : p * u / p = u := by
        rw [mul_comm]
        exact mul_div_cancel_right₀ u hp'
      rw [hc]
