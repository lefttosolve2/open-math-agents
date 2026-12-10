import OMAStatements.S_arxiv_1802_08750
import Mathlib

open OMA.S_arxiv_1802_08750

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08750.main := by
  intro A B c₀ hA hAB hB hc
  apply csSup_le
  · exact ⟨_, ⟨(0, c₀), ⟨le_refl 0, by simp [abs_of_pos hc]⟩, rfl⟩⟩
  · rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    unfold spectralRatio
    have hq : 0 < |p.2| := lt_of_lt_of_le hc hp2
    have hden : 0 < (1 + B * p.1) * |p.2| := by positivity
    rw [div_le_iff₀ hden]
    have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ p.1 + |p.2| := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_abs p.2, abs_nonneg p.2]
    have h1 : 1 ≤ |p.2| / c₀ := by rw [le_div_iff₀ hc]; linarith
    have e : (A + 1 / c₀) * ((1 + B * p.1) * |p.2|) =
        A * |p.2| + A * B * p.1 * |p.2| + |p.2| / c₀ + B * p.1 * (|p.2| / c₀) := by
      field_simp; ring
    rw [e]
    have ha := mul_le_mul_of_nonneg_left hsq hA
    have hb : A * p.1 ≤ B * p.1 := mul_le_mul_of_nonneg_right hAB hp1
    have hc' : B * p.1 ≤ B * p.1 * (|p.2| / c₀) :=
      le_mul_of_one_le_right (by positivity) h1
    have hd : 0 ≤ A * B * p.1 * |p.2| := by positivity
    nlinarith
