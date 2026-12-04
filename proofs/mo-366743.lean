import OMAStatements.S_mo_366743
open OMA.S_mo_366743
open MeasureTheory
open scoped ENNReal BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_366743.main := by
  classical
  intro G _ _ h μ _ S T hT
  have overlap : ∀ f ∈ S, ∀ g ∈ S, ∀ (ρ : Measure (Image G)) (p q : Image G → ℝ≥0∞),
      Measurable p → Measurable q →
      obs h μ f = ρ.withDensity p → obs h μ g = ρ.withDensity q →
      edist f g * (∫⁻ y, min (p y) (q y) ∂ρ) ≤ 2 * risk h μ S T := by
    intro f hf g hg ρ p q hp hq hfp hgq
    have hmf : Measurable (fun y => edist (T y) f) := hT.edist measurable_const
    have hmg : Measurable (fun y => edist (T y) g) := hT.edist measurable_const
    have hfR : (∫⁻ y, p y * edist (T y) f ∂ρ) ≤ risk h μ S T := by
      change (∫⁻ y, (p * fun y => edist (T y) f) y ∂ρ) ≤ _
      rw [← lintegral_withDensity_eq_lintegral_mul ρ hp hmf, ← hfp]
      exact le_iSup (fun x : S => ∫⁻ y, edist (T y) x.1 ∂(obs h μ x.1)) ⟨f, hf⟩
    have hgR : (∫⁻ y, q y * edist (T y) g ∂ρ) ≤ risk h μ S T := by
      change (∫⁻ y, (q * fun y => edist (T y) g) y ∂ρ) ≤ _
      rw [← lintegral_withDensity_eq_lintegral_mul ρ hq hmg, ← hgq]
      exact le_iSup (fun x : S => ∫⁻ y, edist (T y) x.1 ∂(obs h μ x.1)) ⟨g, hg⟩
    rw [← lintegral_const_mul _ (hp.min hq)]
    calc
      _ ≤ ∫⁻ y, p y * edist (T y) f + q y * edist (T y) g ∂ρ := by
        apply lintegral_mono
        intro y
        calc
          _ ≤ (edist (T y) f + edist (T y) g) * min (p y) (q y) := by
            apply mul_le_mul' _ le_rfl
            simpa only [edist_comm f (T y)] using edist_triangle f (T y) g
          _ = min (p y) (q y) * edist (T y) f +
              min (p y) (q y) * edist (T y) g := by rw [mul_comm _ (min _ _), mul_add]
          _ ≤ _ := add_le_add
            (mul_le_mul' (min_le_left _ _) le_rfl)
            (mul_le_mul' (min_le_right _ _) le_rfl)
      _ = (∫⁻ y, p y * edist (T y) f ∂ρ) +
          (∫⁻ y, q y * edist (T y) g ∂ρ) := lintegral_add_left (hp.mul hmf) _
      _ ≤ _ := by simpa only [two_mul] using add_le_add hfR hgR
  refine ⟨overlap, ?_⟩
  rintro ⟨v, hv, hb, hvS⟩
  have bsmul (a : ℝ) : blur h (a • v) = a • blur h v := by
    ext p
    change (∑ q : G, (a * v q) * h (p - q)) = a * ∑ q : G, v q * h (p - q)
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  have ho (a : ℝ) : obs h μ (a • v) = μ.withDensity (fun _ => 1) := by
    rw [obs, bsmul, hb, smul_zero]
    change _ = μ.withDensity 1
    simp
  have bound (a : ℝ) : edist (a • v) ((0 : ℝ) • v) ≤ 2 * risk h μ S T := by
    simpa using overlap (a • v) (hvS a) ((0 : ℝ) • v) (hvS 0) μ
      (fun _ => 1) (fun _ => 1) measurable_const measurable_const (ho a) (ho 0)
  by_contra ht
  have hfinite : 2 * risk h μ S T ≠ ∞ := ENNReal.mul_ne_top (by norm_num) ht
  let r := (2 * risk h μ S T).toReal
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let a := (r + 1) / ‖v‖
  have hapos : 0 ≤ a := div_nonneg (by positivity) hvpos.le
  have ha := ENNReal.toReal_mono hfinite (bound a)
  change (edist (a • v) ((0 : ℝ) • v)).toReal ≤ r at ha
  rw [zero_smul, edist_dist, ENNReal.toReal_ofReal dist_nonneg, dist_zero_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hapos] at ha
  have he : a * ‖v‖ = r + 1 := div_mul_cancel₀ _ hvpos.ne'
  linarith
