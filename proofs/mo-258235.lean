import OMAStatements.S_mo_258235

open MeasureTheory ProbabilityTheory Set

namespace OMA.Helpers

lemma cdf_one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : cdf (betaMeasure a b) 1 = 1 := by
  have := isProbabilityMeasureBeta ha hb
  rw [cdf_eq_real]
  have h0 : betaMeasure a b (Ioi 1) = 0 := by
    unfold betaMeasure
    rw [withDensity_apply _ measurableSet_Ioi,
      setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0)
        (fun x hx => betaPDF_eq_zero_of_one_le (le_of_lt hx)), lintegral_zero]
  have h1 : betaMeasure a b (Iic 1) = 1 := by
    rw [← compl_Ioi]; exact (prob_compl_eq_one_iff measurableSet_Ioi).mpr h0
  simp [measureReal_def, h1]

lemma q_mem (a b t : ℝ) : OMA.S_mo_258235.quantile a b t ∈ Icc (0:ℝ) 1 := by
  unfold OMA.S_mo_258235.quantile
  set S := {x : ℝ | x ∈ Icc 0 1 ∧ t ≤ cdf (betaMeasure a b) x}
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_csInf h fun x hx => hx.1.1,
      (csInf_le ⟨0, fun x hx => hx.1.1⟩ h.some_mem).trans h.some_mem.1.2⟩

lemma q_mono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    MonotoneOn (OMA.S_mo_258235.quantile a b) (Icc 0 1) := by
  intro s _ t ht hst
  unfold OMA.S_mo_258235.quantile
  apply csInf_le_csInf ⟨0, fun x hx => hx.1.1⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [cdf_one a b ha hb]; exact ht.2⟩
  · intro x hx; exact ⟨hx.1, hst.trans hx.2⟩

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_258235.main := by
  intro a₁ b₁ a₂ b₂ n ha₁ hb₁ ha₂ hb₂ hn f L R
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have fmono : MonotoneOn f (Icc 0 1) := by
    intro s hs t ht hst
    exact mul_le_mul (q_mono a₁ b₁ ha₁ hb₁ hs ht hst) (q_mono a₂ b₂ ha₂ hb₂ hs ht hst)
      (q_mem _ _ _).1 (q_mem _ _ _).1
  set g : ℝ → ℝ := fun s => f (s / n) with hg
  have gmono : MonotoneOn g (Icc 0 (0 + (n:ℕ))) := by
    intro s hs t ht hst
    simp only [zero_add, mem_Icc] at hs ht
    apply fmono
    · exact ⟨div_nonneg hs.1 hnr.le, (div_le_one hnr).2 hs.2⟩
    · exact ⟨div_nonneg ht.1 hnr.le, (div_le_one hnr).2 ht.2⟩
    · exact div_le_div_of_nonneg_right hst hnr.le
  have hint : ∫ x in (0:ℝ)..0 + (n:ℕ), g x = n * ∫ t in (0:ℝ)..1, f t := by
    rw [hg, intervalIntegral.integral_comp_div (fun x => f x) hnr.ne']
    simp [hnr.ne']
  have h1 := gmono.sum_le_integral
  have h2 := gmono.integral_le_sum
  rw [hint] at h1 h2
  simp only [hg, zero_add] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hnr, mul_comm]; exact h1
  · rw [le_div_iff₀ hnr, mul_comm]; push_cast at h2; exact h2
  · have : ∑ i ∈ Finset.range n, f (((i : ℝ) + 1) / n) - ∑ i ∈ Finset.range n, f ((i : ℝ) / n)
        = f 1 - f 0 := by
      rw [← Finset.sum_sub_distrib]
      have := Finset.sum_range_sub (fun i : ℕ => f ((i : ℝ) / n)) n
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div, div_self hnr.ne'] at this
      exact this
    have hf1 : f 1 ≤ 1 := mul_le_one₀ (q_mem _ _ _).2 (q_mem _ _ _).1 (q_mem _ _ _).2
    have hf0 : 0 ≤ f 0 := mul_nonneg (q_mem _ _ _).1 (q_mem _ _ _).1
    show _ / _ - _ / _ ≤ _
    rw [← sub_div, this]
    exact div_le_div_of_nonneg_right (by linarith) hnr.le
