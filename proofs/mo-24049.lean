import OMAStatements.S_mo_24049
open OMA.S_mo_24049
open MeasureTheory
namespace OMAAux_S_mo_24049

theorem main_aux :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : Ω → ℝ) (swap neg : Ω ≃ᵐ Ω) (β : ℝ),
      MeasurePreserving swap μ μ → MeasurePreserving neg μ μ →
      (∀ w, X (swap w) = Y w ∧ Y (swap w) = X w) →
      (∀ w, X (neg w) = -X w ∧ Y (neg w) = -Y w) →
      1 ≤ β →
      let u : ℝ → ℝ := fun z => if 0 < z then z ^ 2 else -β * z ^ 2
      (∀ a : ℝ, Integrable (fun w => u (a * X w + (1 - a) * Y w)) μ) →
      ∀ a : ℝ, (∫ w, u (a * X w + (1 - a) * Y w) ∂μ) ≤
        ∫ w, u ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ∂μ  := by
  intro Ω _ μ _ X Y swap neg β hswap hneg hs hn hβ u hint a
  have hβ0 : 0 < β := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → Ω → ℝ, ∀ a w, Z a w = a * X w + (1 - a) * Y w := ⟨_, fun _ _ => rfl⟩
  have hint' : ∀ a, Integrable (fun w => u (Z a w)) μ := fun a => by simp only [hZ]; exact hint a
  simp only [← hZ]
  have hsq : ∀ z : ℝ, z ^ 2 = max (u z) (-(u z) / β) := by
    intro z
    by_cases h : 0 < z
    · have e : u z = z ^ 2 := if_pos h
      rw [e, max_eq_left]
      have : -(z^2)/β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hβ0.le
      nlinarith [sq_nonneg z]
    · have e : u z = -β * z ^ 2 := if_neg h
      have e2 : -(-β * z^2)/β = z^2 := by field_simp
      rw [e, e2, max_eq_right]
      nlinarith [sq_nonneg z]
  have hI2 : ∀ a, Integrable (fun w => (Z a w)^2) μ := by
    intro a
    have : (fun w => (Z a w)^2) = fun w => max (u (Z a w)) (-(u (Z a w)) / β) := funext fun w => hsq _
    rw [this]
    exact (hint' a).sup ((hint' a).neg.div_const β)
  have hsum : ∀ z, u z + u (-z) = (1-β) * z^2 := by
    intro z
    rcases lt_trichotomy z 0 with h | h | h
    · have e1 : u z = -β * z ^ 2 := if_neg (not_lt.mpr h.le)
      have e2 : u (-z) = (-z) ^ 2 := if_pos (neg_pos.mpr h)
      rw [e1, e2]; ring
    · have e1 : u 0 = -β * 0 ^ 2 := if_neg (lt_irrefl 0)
      rw [h, neg_zero, e1]; ring
    · have e1 : u z = z ^ 2 := if_pos h
      have e2 : u (-z) = -β * (-z) ^ 2 := if_neg (show ¬ 0 < -z by linarith)
      rw [e1, e2]; ring
  have hform : ∀ a, 2 * ∫ w, u (Z a w) ∂μ = (1-β) * ∫ w, (Z a w)^2 ∂μ := by
    intro a
    have h2 : ∀ w, Z a (neg w) = -Z a w := fun w => by rw [hZ, hZ, (hn w).1, (hn w).2]; ring
    have h1 : ∫ w, u (Z a (neg w)) ∂μ = ∫ w, u (Z a w) ∂μ :=
      hneg.integral_comp neg.measurableEmbedding (fun w => u (Z a w))
    simp only [h2] at h1
    have h3 : Integrable (fun w => u (-Z a w)) μ := by
      have h4 := (hneg.integrable_comp_emb neg.measurableEmbedding).mpr (hint' a)
      refine h4.congr (Filter.Eventually.of_forall fun w => ?_)
      show u (Z a (neg w)) = u (-Z a w)
      rw [h2]
    have h5 : ∫ w, (u (Z a w) + u (-Z a w)) ∂μ = ∫ w, (1-β) * (Z a w)^2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun w => hsum _)
    rw [integral_add (hint' a) h3, integral_const_mul, h1] at h5
    rw [two_mul]; exact h5
  have hswapI : ∀ a, ∫ w, (Z (1-a) w)^2 ∂μ = ∫ w, (Z a w)^2 ∂μ := by
    intro a
    have h1 : ∫ w, (Z a (swap w))^2 ∂μ = ∫ w, (Z a w)^2 ∂μ :=
      hswap.integral_comp swap.measurableEmbedding (fun w => (Z a w)^2)
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show (Z (1-a) w)^2 = (Z a (swap w))^2
    rw [hZ, hZ, (hs w).1, (hs w).2]; ring
  have hmin : ∫ w, (Z (1/2) w)^2 ∂μ ≤ ∫ w, (Z a w)^2 ∂μ := by
    have h1 : ∫ w, (Z (1/2) w)^2 ∂μ ≤ ∫ w, ((Z a w)^2 + (Z (1-a) w)^2)/2 ∂μ := by
      refine integral_mono (hI2 _) (((hI2 a).add (hI2 (1-a))).div_const 2) (fun w => ?_)
      have : Z (1/2) w = (Z a w + Z (1-a) w)/2 := by rw [hZ, hZ, hZ]; ring
      show (Z (1/2) w)^2 ≤ ((Z a w)^2 + (Z (1-a) w)^2)/2
      rw [this]; nlinarith [sq_nonneg (Z a w - Z (1-a) w)]
    rw [integral_div, integral_add (hI2 a) (hI2 (1-a)), hswapI] at h1
    linarith
  have e1 := hform a
  have e2 := hform (1/2)
  nlinarith [mul_le_mul_of_nonpos_left hmin (show 1 - β ≤ 0 by linarith)]
end OMAAux_S_mo_24049

theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by exact @OMAAux_S_mo_24049.main_aux
