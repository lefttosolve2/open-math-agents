import OMAStatements.S_mo_231932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp0 hp1
  have hq : 0 < 1 - p := by linarith
  refine ⟨fun x hx0 hx1 => ?_, fun b u hu0 hu1 => ?_⟩
  · by_cases hxp : x < p
    · simp only [OMA.S_mo_231932.enc, hxp, if_true, OMA.S_mo_231932.dec]
      refine ⟨div_nonneg hx0 hp0.le, (div_lt_one hp0).mpr hxp, ?_⟩
      field_simp
    · simp only [OMA.S_mo_231932.enc, hxp, if_false, OMA.S_mo_231932.dec]
      replace hxp := not_lt.mp hxp
      refine ⟨div_nonneg (by linarith) hq.le, (div_lt_one hq).mpr (by linarith), ?_⟩
      simp only [Bool.false_eq_true, if_false]
      field_simp
      ring
  · cases b
    · simp only [OMA.S_mo_231932.dec, Bool.false_eq_true, if_false]
      have h1 : 0 ≤ (1 - p) * u := mul_nonneg hq.le hu0
      have h2 : (1 - p) * u < 1 - p := by nlinarith
      refine ⟨by linarith, by linarith, ?_⟩
      have hn : ¬ (p + (1 - p) * u < p) := by linarith
      simp only [OMA.S_mo_231932.enc, hn, if_false, Prod.mk.injEq, true_and]
      field_simp
      ring
    · simp only [OMA.S_mo_231932.dec, if_true]
      have h2 : p * u < p := by nlinarith
      refine ⟨mul_nonneg hp0.le hu0, by linarith, ?_⟩
      simp only [OMA.S_mo_231932.enc, h2, if_true, Prod.mk.injEq, true_and]
      field_simp
