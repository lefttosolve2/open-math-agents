import OMAStatements.S_burdzy_efficient_coupling_acute_triangles

/-!
Construct inward unit normals explicitly for the three sides. The remaining
hypotheses separate the estimate on the reflected transition laws from its
realization as a coupling estimate. A constant prefactor in the latter
estimate can be absorbed by the loss in the exponential rate.
-/

namespace OMA.R_burdzy_efficient_coupling_acute_triangles_R1

open OMA.S_burdzy_efficient_coupling_acute_triangles MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal RealInnerProductSpace

private theorem inward_normals (v : Fin 3 → Plane) (hv : IsAcute v) :
    ∃ n : Fin 3 → Plane, InwardNormals v n := by
  have hside (i : Fin 3) : ∃ n : Plane, ‖n‖ = 1 ∧
      0 < ⟪n, v i - v (i + 1)⟫ ∧ ⟪n, v (i + 2) - v (i + 1)⟫ = 0 := by
    let a := v i - v (i + 1)
    let b := v (i + 2) - v (i + 1)
    have h₀ : i ≠ i + 1 := by revert i; decide
    have h₁ : i ≠ i + 2 := by revert i; decide
    have h₂ : i + 1 ≠ i + 2 := by revert i; decide
    have hp : 0 < ⟪a,b⟫ := hv (i + 1) i (i + 2) h₀.symm h₂ h₁
    have hpa : ⟪a,b⟫ < ⟪a,a⟫ := by
      have ht := hv i (i + 1) (i + 2) h₀ h₁ h₂
      have he₁ : v (i + 1) - v i = -a := by dsimp [a]; abel
      have he₂ : v (i + 2) - v i = b - a := by dsimp [a,b]; abel
      rw [he₁, he₂, inner_sub_right, inner_neg_left, inner_neg_left] at ht
      linarith
    have hpb : ⟪a,b⟫ < ⟪b,b⟫ := by
      have ht := hv (i + 2) (i + 1) i h₂.symm h₁.symm h₀.symm
      have he₁ : v (i + 1) - v (i + 2) = -b := by dsimp [b]; abel
      have he₂ : v i - v (i + 2) = a - b := by dsimp [a,b]; abel
      rw [he₁, he₂, inner_sub_right, inner_neg_left, inner_neg_left, real_inner_comm a b] at ht
      linarith
    have hb : 0 < ⟪b,b⟫ := hp.trans hpb
    let w := a - (⟪a,b⟫ / ⟪b,b⟫) • b
    have hwb : ⟪w,b⟫ = 0 := by
      dsimp [w]
      rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hb.ne', sub_self]
    have hwa : 0 < ⟪w,a⟫ := by
      dsimp [w]
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm a b]
      apply sub_pos.mpr
      calc
        ⟪a,b⟫ / ⟪b,b⟫ * ⟪a,b⟫ < 1 * ⟪a,b⟫ :=
          mul_lt_mul_of_pos_right ((div_lt_one hb).2 hpb) hp
        _ < ⟪a,a⟫ := by simpa only [one_mul] using hpa
    have hw : 0 < ‖w‖ := norm_pos_iff.mpr fun h => by simp [h] at hwa
    refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw), inv_mul_cancel₀ hw.ne']
    · rw [real_inner_smul_left]
      exact mul_pos (inv_pos.2 hw) hwa
    · rw [real_inner_smul_left, hwb, mul_zero]
  choose n hn using hside
  exact ⟨n, hn⟩

/-- Establish the Neumann spectral-gap estimate on the time marginals of
reflected Brownian motions started at two distinct points. -/
def H1 : Prop := ∀ v n : Fin 3 → Plane, IsAcute v → InwardNormals v n →
  let K := convexHull ℝ (range v)
  0 < neumannGap (interior K) ∧ ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
  ∃ (B W X Y : ℝ≥0 → Ω → Plane) (Lx Ly : Ω → Fin 3 → StieltjesFunction ℝ),
    IsPlanarBrownian μ B ∧ IsPlanarBrownian μ W ∧
    (∀ t, Measurable (X t) ∧ Measurable (Y t)) ∧
    (∀ᵐ ω ∂μ, Reflects v n x (fun t => B t ω) (fun t => X t ω) (Lx ω) ∧
      Reflects v n y (fun t => W t ω) (fun t => Y t ω) (Ly ω)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ≥0) (A : Set Plane), MeasurableSet A →
      |(μ (X t ⁻¹' A)).toReal - (μ (Y t ⁻¹' A)).toReal| ≤
        C * Real.exp (-neumannGap (interior K) * (t : ℝ))

/-- Realize a uniform bound on the difference of the reflected time marginals
as a bound on the meeting time of a coupling of the two reflected laws. -/
def H2 : Prop := ∀ (v n : Fin 3 → Plane) (x y : Plane),
  IsAcute v → InwardNormals v n → ∀ bound : ℝ≥0 → ℝ,
  (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ (B W X Y : ℝ≥0 → Ω → Plane) (Lx Ly : Ω → Fin 3 → StieltjesFunction ℝ),
    IsPlanarBrownian μ B ∧ IsPlanarBrownian μ W ∧
    (∀ t, Measurable (X t) ∧ Measurable (Y t)) ∧
    (∀ᵐ ω ∂μ, Reflects v n x (fun t => B t ω) (fun t => X t ω) (Lx ω) ∧
      Reflects v n y (fun t => W t ω) (fun t => Y t ω) (Ly ω)) ∧
    ∀ (t : ℝ≥0) (A : Set Plane), MeasurableSet A →
      |(μ (X t ⁻¹' A)).toReal - (μ (Y t ⁻¹' A)).toReal| ≤ bound t) →
  Tendsto bound atTop (nhds 0) →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ (B W X Y : ℝ≥0 → Ω → Plane) (Lx Ly : Ω → Fin 3 → StieltjesFunction ℝ),
    IsPlanarBrownian μ B ∧ IsPlanarBrownian μ W ∧
    (∀ t, Measurable (X t) ∧ Measurable (Y t)) ∧
    (∀ᵐ ω ∂μ, Reflects v n x (fun t => B t ω) (fun t => X t ω) (Lx ω) ∧
      Reflects v n y (fun t => W t ω) (fun t => Y t ω) (Ly ω) ∧ ∃ t, X t ω = Y t ω) ∧
    ∀ t, μ {ω | ∀ s ≤ t, X s ω ≠ Y s ω} ≤ ENNReal.ofReal (bound t)

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_efficient_coupling_acute_triangles.main := by
  intro hspectrum hcouple v hv
  obtain ⟨n, hn⟩ := inward_normals v hv
  let K := convexHull ℝ (range v)
  let gap := neumannGap (interior K)
  obtain ⟨hgap, x, hx, y, hy, hxy, Ω, m, μ, hμ, B, W, X, Y, Lx, Ly, hB, hW, hm, hreflect, C, hC, hbound⟩ :=
    hspectrum v n hv hn
  let bound (t : ℝ≥0) := C * Real.exp (-gap * (t : ℝ))
  have hlimit : Tendsto bound atTop (nhds 0) := by
    have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
    have hneg : -gap < 0 := neg_neg_of_pos hgap
    simpa only [bound, Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg hneg)).const_mul C
  obtain ⟨Ω', m', μ', hμ', B', W', X', Y', Lx', Ly', hB', hW', hm', hreflect', htail⟩ :=
    hcouple v n x y hv hn bound ⟨Ω, m, μ, hμ, B, W, X, Y, Lx, Ly, hB, hW, hm, hreflect, hbound⟩ hlimit
  refine ⟨n, hn, x, hx, y, hy, hxy, Ω', m', μ', hμ', B', W', X', Y', Lx', Ly', hB', hW', hm', hreflect', ?_⟩
  intro ε hε
  have hlarge : ∀ᶠ t : ℝ≥0 in atTop, Real.log C / ε ≤ (t : ℝ) :=
    (eventually_ge_atTop (Real.log C / ε).toNNReal).mono fun t ht =>
      (Real.le_coe_toNNReal _).trans (show ((Real.log C / ε).toNNReal : ℝ) ≤ t from ht)
  filter_upwards [hlarge] with t ht
  refine (htail t).trans (ENNReal.ofReal_le_ofReal ?_)
  have ht' : Real.log C ≤ ε * (t : ℝ) := by
    simpa only [mul_comm ε] using (div_le_iff₀ hε).1 ht
  calc
    bound t ≤ Real.exp (ε * (t : ℝ)) * Real.exp (-gap * (t : ℝ)) := by
      exact mul_le_mul_of_nonneg_right (by rwa [← Real.exp_log hC, Real.exp_le_exp]) (Real.exp_nonneg _)
    _ = Real.exp (-(gap - ε) * (t : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

end OMA.R_burdzy_efficient_coupling_acute_triangles_R1
