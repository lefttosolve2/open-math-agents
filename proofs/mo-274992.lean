import OMAStatements.S_mo_274992
open OMA.S_mo_274992
open Set MeasureTheory
open scoped ZeroAtInfty
namespace OMAAux_S_mo_274992
open Set MeasureTheory
open scoped ZeroAtInfty
theorem main_aux : ∀ (K : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (r : ℝ),
    0 ≤ r → r < 1 →
    IntegrableOn b (Ioi (0 : ℝ)) →
    (∀ q, IntegrableOn (K q) (Ioi (0 : ℝ))) →
    (∀ q, (∫ p in Ioi (0 : ℝ), |K q p - a q * b p|) ≤ r) →
    ∀ f g : C₀(ℝ, ℝ), fixed K f → fixed K g → f ≠ 0 →
      ∃ c : ℝ, g = c • f  := by
  intro K a b r hr0 hr1 hb hK hR f g hf hg f0
  have bnd : ∀ h : C₀(ℝ, ℝ), ∃ M : ℝ, 0 ≤ M ∧ (∀ p, ‖h p‖ ≤ M) ∧ ∀ C, (∀ p, ‖h p‖ ≤ C) → M ≤ C := by
    intro h
    refine ⟨‖h.toBCF‖, norm_nonneg _, fun p => h.toBCF.norm_coe_le_norm p, fun C hC => ?_⟩
    exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hC 0))).mpr hC
  have prod : ∀ (h : C₀(ℝ, ℝ)) (k : ℝ → ℝ), IntegrableOn k (Ioi (0 : ℝ)) →
      IntegrableOn (fun p => k p * h p) (Ioi (0 : ℝ)) := by
    intro h k hk
    obtain ⟨M, _, hM, _⟩ := bnd h
    exact Integrable.mul_bdd hk (map_continuous h).aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have diff : ∀ q, IntegrableOn (fun p => K q p - a q * b p) (Ioi (0 : ℝ)) := fun q =>
    (hK q).sub (hb.const_mul (a q))
  have vanish : ∀ h : C₀(ℝ, ℝ), (∀ q, h q = ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p) → h = 0 := by
    intro h hh
    obtain ⟨M, M0, hM, hmin⟩ := bnd h
    have : ∀ q, ‖h q‖ ≤ r * M := by
      intro q
      rw [hh q]
      refine (norm_integral_le_integral_norm _).trans ?_
      have le : ∫ p in Ioi (0 : ℝ), ‖(K q p - a q * b p) * h p‖ ≤ ∫ p in Ioi (0 : ℝ), |K q p - a q * b p| * M := by
        refine integral_mono (prod h _ (diff q)).norm ((diff q).norm.mul_const M) fun p => ?_
        show ‖(K q p - a q * b p) * h p‖ ≤ |K q p - a q * b p| * M
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM p) (abs_nonneg _)
      rw [integral_mul_const] at le
      exact le.trans (mul_le_mul_of_nonneg_right (hR q) M0)
    have : M ≤ r * M := hmin _ this
    have M00 : M = 0 := by nlinarith
    ext q
    have := hM q
    rw [M00] at this
    exact norm_le_zero_iff.mp this
  have split : ∀ h : C₀(ℝ, ℝ), OMA.S_mo_274992.fixed K h → ∀ q,
      h q = a q * (∫ p in Ioi (0 : ℝ), b p * h p) + ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p := by
    intro h hh q
    rw [← hh q, ← integral_const_mul, ← integral_add ((prod h b hb).const_mul (a q)) (prod h _ (diff q))]
    congr 1
    funext p
    ring
  set B : C₀(ℝ, ℝ) → ℝ := fun h => ∫ p in Ioi (0 : ℝ), b p * h p with hBdef
  have Bf : B f ≠ 0 := by
    intro h0
    apply f0
    refine vanish f fun q => ?_
    have := split f hf q
    change f q = a q * B f + _ at this
    rwa [h0, mul_zero, zero_add] at this
  refine ⟨B g / B f, ?_⟩
  let h : C₀(ℝ, ℝ) := g - (B g / B f) • f
  have hz : h = 0 := by
    refine vanish h fun q => ?_
    have e : ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * h p =
        (∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * g p) -
          (B g / B f) * ∫ p in Ioi (0 : ℝ), (K q p - a q * b p) * f p := by
      rw [← integral_const_mul, ← integral_sub (prod g _ (diff q)) ((prod f _ (diff q)).const_mul _)]
      congr 1
      funext p
      show (K q p - a q * b p) * (g p - (B g / B f) * f p) = _
      ring
    rw [e]
    show g q - (B g / B f) * f q = _
    have s1 := split g hg q
    have s2 := split f hf q
    change g q = a q * B g + _ at s1
    change f q = a q * B f + _ at s2
    have c : (B g / B f) * (a q * B f) = a q * B g := by
      field_simp
    linear_combination s1 - (B g / B f) * s2 - c
  exact sub_eq_zero.mp hz
end OMAAux_S_mo_274992

theorem OMA.solution : type_of% @OMA.S_mo_274992.main := by exact @OMAAux_S_mo_274992.main_aux
