import OMAStatements.S_mo_366743

/-!
# Image restoration quality general lower bounds (MO 366743)

Proves both claims of `OMA.S_mo_366743.main`:
1. A two-image Le Cam / triangle-inequality lower bound:
   `edist f g * ∫⁻ y, min (p y) (q y) ∂ρ ≤ 2 * risk h μ S T`
   whenever `obs h μ f = ρ.withDensity p` and `obs h μ g = ρ.withDensity q`.
2. Infinite worst-case error when `S` contains a nonzero nullspace line `ℝ • v` of `blur h`,
   since `obs h μ (a • v) = μ` for all `a : ℝ` so testing `(a • v, (-a) • v)` forces
   `2 * risk h μ S T ≥ ENNReal.ofReal (2 * a * ‖v‖)` for every `a > 0`.
-/

open MeasureTheory
open scoped ENNReal BigOperators

open OMA.S_mo_366743

theorem OMA.solution : type_of% @OMA.S_mo_366743.main := by
  intro G _ _ h μ _ S T hT
  have hbound : ∀ f ∈ S, ∀ g ∈ S, ∀ (ρ : Measure (Image G)) (p q : Image G → ℝ≥0∞),
      Measurable p → Measurable q →
      obs h μ f = ρ.withDensity p → obs h μ g = ρ.withDensity q →
      edist f g * (∫⁻ y, min (p y) (q y) ∂ρ) ≤ 2 * risk h μ S T := by
    intro f hf g hg ρ p q hp hq hobsf hobsg
    have hmin_meas : Measurable (fun y => min (p y) (q y)) := hp.min hq
    have hmul_lhs : edist f g * (∫⁻ y, min (p y) (q y) ∂ρ) =
        ∫⁻ y, edist f g * min (p y) (q y) ∂ρ :=
      (lintegral_const_mul _ hmin_meas).symm
    have hpt : ∀ y : Image G, edist f g * min (p y) (q y) ≤
        edist (T y) f * p y + edist (T y) g * q y := by
      intro y
      have htri : edist f g ≤ edist (T y) f + edist (T y) g := by
        rw [edist_comm (T y) f]
        exact edist_triangle f (T y) g
      calc edist f g * min (p y) (q y)
          ≤ (edist (T y) f + edist (T y) g) * min (p y) (q y) :=
              mul_le_mul_of_nonneg_right htri zero_le
        _ = edist (T y) f * min (p y) (q y) + edist (T y) g * min (p y) (q y) := add_mul _ _ _
        _ ≤ edist (T y) f * p y + edist (T y) g * q y :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le)
                (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le)
    have hmeas_f : Measurable (fun y => edist (T y) f) :=
      continuous_edist.measurable.comp (hT.prodMk measurable_const)
    have hmeas_g : Measurable (fun y => edist (T y) g) :=
      continuous_edist.measurable.comp (hT.prodMk measurable_const)
    have hint_le : (∫⁻ y, edist f g * min (p y) (q y) ∂ρ) ≤
        (∫⁻ y, edist (T y) f * p y ∂ρ) + (∫⁻ y, edist (T y) g * q y ∂ρ) := by
      calc (∫⁻ y, edist f g * min (p y) (q y) ∂ρ)
          ≤ ∫⁻ y, edist (T y) f * p y + edist (T y) g * q y ∂ρ := lintegral_mono hpt
        _ = (∫⁻ y, edist (T y) f * p y ∂ρ) + (∫⁻ y, edist (T y) g * q y ∂ρ) :=
              lintegral_add_left (hmeas_f.mul hp) _
    have hIntF : (∫⁻ y, edist (T y) f * p y ∂ρ) = ∫⁻ y, edist (T y) f ∂(obs h μ f) := by
      rw [hobsf, lintegral_withDensity_eq_lintegral_mul ρ hp hmeas_f]
      refine lintegral_congr fun y => mul_comm _ _
    have hIntG : (∫⁻ y, edist (T y) g * q y ∂ρ) = ∫⁻ y, edist (T y) g ∂(obs h μ g) := by
      rw [hobsg, lintegral_withDensity_eq_lintegral_mul ρ hq hmeas_g]
      refine lintegral_congr fun y => mul_comm _ _
    have hRf : (∫⁻ y, edist (T y) f ∂(obs h μ f)) ≤ risk h μ S T :=
      le_iSup (fun x : S => ∫⁻ y, edist (T y) x.1 ∂(obs h μ x.1)) ⟨f, hf⟩
    have hRg : (∫⁻ y, edist (T y) g ∂(obs h μ g)) ≤ risk h μ S T :=
      le_iSup (fun x : S => ∫⁻ y, edist (T y) x.1 ∂(obs h μ x.1)) ⟨g, hg⟩
    rw [hmul_lhs]
    calc (∫⁻ y, edist f g * min (p y) (q y) ∂ρ)
        ≤ (∫⁻ y, edist (T y) f * p y ∂ρ) + (∫⁻ y, edist (T y) g * q y ∂ρ) := hint_le
      _ = (∫⁻ y, edist (T y) f ∂(obs h μ f)) + (∫⁻ y, edist (T y) g ∂(obs h μ g)) := by
            rw [hIntF, hIntG]
      _ ≤ risk h μ S T + risk h μ S T := add_le_add hRf hRg
      _ = 2 * risk h μ S T := (two_mul _).symm
  refine ⟨hbound, ?_⟩
  rintro ⟨v, hv0, hbv, hvS⟩
  have hblur_smul : ∀ a : ℝ, blur h (a • v) = 0 := by
    intro a
    ext i
    dsimp [blur]
    have hsum : (∑ q : G, a * v.ofLp q * h.ofLp (i - q)) = a * ∑ q : G, v.ofLp q * h.ofLp (i - q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hbv_i : (∑ q : G, v.ofLp q * h.ofLp (i - q)) = 0 := by
      have := congrArg (fun x : Image G => x i) hbv
      simpa [blur] using this
    change (∑ q : G, a * v.ofLp q * h.ofLp (i - q)) = 0
    rw [hsum, hbv_i, mul_zero]
  have hobs_smul : ∀ a : ℝ, obs h μ (a • v) = μ := by
    intro a
    dsimp [obs]
    rw [hblur_smul a]
    simp
  have hone : μ.withDensity (fun _ : Image G => (1 : ℝ≥0∞)) = μ := withDensity_one
  have hint1 : (∫⁻ _ : Image G, min (1 : ℝ≥0∞) 1 ∂μ) = 1 := by
    simp [min_self, measure_univ]
  by_contra hne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let R : ℝ := (risk h μ S T).toReal
  let a : ℝ := (R + 1) / ‖v‖
  have ha_pos : 0 < a := by
    have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
    exact div_pos (by linarith) hv_pos
  have hle := hbound (a • v) (hvS a) ((-a) • v) (hvS (-a)) μ
    (fun _ => 1) (fun _ => 1) measurable_const measurable_const
    (by rw [hobs_smul, hone]) (by rw [hobs_smul, hone])
  rw [hint1, mul_one] at hle
  have hed : edist (a • v) ((-a) • v) = ENNReal.ofReal (2 * (R + 1)) := by
    rw [edist_dist, dist_eq_norm]
    have hdiff : a • v - (-a) • v = (2 * a) • v := by
      rw [neg_smul, sub_neg_eq_add, ← add_smul]
      congr 1
      ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith)]
    congr 1
    dsimp [a]
    field_simp [hv_pos.ne']
  have hrhs : 2 * risk h μ S T = ENNReal.ofReal (2 * R) := by
    have htop : risk h μ S T = ENNReal.ofReal R := (ENNReal.ofReal_toReal hne).symm
    rw [htop, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  rw [hed, hrhs, ENNReal.ofReal_le_ofReal_iff (by have : 0 ≤ R := ENNReal.toReal_nonneg; linarith)] at hle
  linarith
