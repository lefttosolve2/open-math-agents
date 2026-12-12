import OMAStatements.S_mo_440562
import Mathlib.Tactic.Linarith

open MeasureTheory InformationTheory Set OMA.S_mo_440562

theorem OMA.solution : type_of% @OMA.S_mo_440562.main := by
  intro Ω m P Q _ _
  refine ⟨fun h => klDiv_of_not_ac h, ?_⟩
  intro T X b₁ b₂ σ F M hT hPQ hm h0 hi hd
  let A := energy T X b₁ b₂ σ
  have he : llr P Q =ᵐ[P] fun ω => A ω / 2 - M T ω := by
    filter_upwards [neg_llr hPQ, hd] with ω hω h
    change -llr P Q ω = Real.log (Q.rnDeriv P ω).toReal at hω
    rw [h, Real.log_exp] at hω
    change llr P Q ω = energy T X b₁ b₂ σ ω / 2 - M T ω
    linarith
  have hz : (∫ ω, M T ω ∂P) = 0 := by
    have hs := hm.setIntegral_eq hT (s := univ) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ, integral_congr_ae h0] at hs
    simpa using hs.symm
  have ha : Integrable (fun ω => A ω / 2) P := hi.div_const _
  have hl := (ha.sub (hm.integrable T)).congr he.symm
  rw [klDiv_of_ac_of_integrable hPQ hl, integral_congr_ae he,
    integral_sub ha (hm.integrable T), hz, integral_div]
  simp [A]
