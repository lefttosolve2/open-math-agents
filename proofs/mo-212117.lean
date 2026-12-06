import OMAStatements.S_mo_212117
import Mathlib

/-!
# Proof for MO 212117: Quotient ODE identity in a complete normed algebra

If `X' = A X`, `Y' = B Y`, and `Y t` is a unit in a complete normed `ℝ`-algebra `R`, we prove
`HasDerivAt (fun s => Ring.inverse (Y s)) (-Ring.inverse (Y t) * (B t * Y t) * Ring.inverse (Y t)) t`
via openness of `IsUnit` and the algebraic resolvent identity, and apply `HasDerivAt.mul`.
-/

private lemma ringInverse_sub_ringInverse {R : Type*} [Ring R] {x y : R}
    (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse y - Ring.inverse x = -Ring.inverse x * (y - x) * Ring.inverse y := by
  rcases hx with ⟨ux, rfl⟩
  rcases hy with ⟨uy, rfl⟩
  rw [Ring.inverse_unit ux, Ring.inverse_unit uy]
  calc
    (↑uy⁻¹ : R) - (↑ux⁻¹ : R)
        = (↑ux⁻¹ : R) * (↑ux : R) * (↑uy⁻¹ : R) - (↑ux⁻¹ : R) * (↑uy : R) * (↑uy⁻¹ : R) := by
            simp [mul_assoc]
    _ = -((↑ux⁻¹ : R)) * ((↑uy : R) - (↑ux : R)) * (↑uy⁻¹ : R) := by noncomm_ring

private lemma hasDerivAt_ringInverse_comp {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {Y : ℝ → R} {Y' : R} {t : ℝ}
    (hY : HasDerivAt Y Y' t) (hu : IsUnit (Y t)) :
    HasDerivAt (fun s => Ring.inverse (Y s)) (-Ring.inverse (Y t) * Y' * Ring.inverse (Y t)) t := by
  set u : R := Ring.inverse (Y t)
  have hcont : ContinuousAt Y t := hY.continuousAt
  have hunit : ∀ᶠ s in nhds t, IsUnit (Y s) :=
    hcont.preimage_mem_nhds (Units.isOpen.mem_nhds hu)
  have hsub_tendsto : Filter.Tendsto (fun s => Y s - Y t) (nhds t) (nhds 0) := by
    have h := hcont.tendsto.sub (tendsto_const_nhds (x := Y t))
    simpa only [sub_self] using h
  have hsmall : ∀ᶠ s in nhds t, ‖u‖ * ‖Y s - Y t‖ ≤ (1 / 2 : ℝ) := by
    have htend : Filter.Tendsto (fun s => ‖u‖ * ‖Y s - Y t‖) (nhds t) (nhds 0) := by
      have := Filter.Tendsto.const_mul ‖u‖ hsub_tendsto.norm
      simpa only [norm_zero, mul_zero] using this
    exact htend.eventually (Iic_mem_nhds (by norm_num))
  have hbound : ∀ᶠ s in nhds t, ‖Ring.inverse (Y s)‖ ≤ 2 * ‖u‖ := by
    filter_upwards [hunit, hsmall] with s hs hs_small
    have hid : Ring.inverse (Y s) = u + -u * (Y s - Y t) * Ring.inverse (Y s) := by
      have hsub := ringInverse_sub_ringInverse hu hs
      calc
        Ring.inverse (Y s) = u + (Ring.inverse (Y s) - u) := by abel
        _ = u + -u * (Y s - Y t) * Ring.inverse (Y s) := by rw [hsub]
    have hnorm : ‖Ring.inverse (Y s)‖ ≤ ‖u‖ + ‖u‖ * ‖Y s - Y t‖ * ‖Ring.inverse (Y s)‖ := by
      calc
        ‖Ring.inverse (Y s)‖ = ‖u + -u * (Y s - Y t) * Ring.inverse (Y s)‖ := by nth_rw 1 [hid]
        _ ≤ ‖u‖ + ‖-u * (Y s - Y t) * Ring.inverse (Y s)‖ := norm_add_le _ _
        _ ≤ ‖u‖ + ‖-u * (Y s - Y t)‖ * ‖Ring.inverse (Y s)‖ := by
            gcongr; exact norm_mul_le _ _
        _ ≤ ‖u‖ + ‖-u‖ * ‖Y s - Y t‖ * ‖Ring.inverse (Y s)‖ := by
            gcongr; exact norm_mul_le _ _
        _ = ‖u‖ + ‖u‖ * ‖Y s - Y t‖ * ‖Ring.inverse (Y s)‖ := by rw [norm_neg]
    have hhalf : ‖u‖ * ‖Y s - Y t‖ * ‖Ring.inverse (Y s)‖ ≤ (1 / 2 : ℝ) * ‖Ring.inverse (Y s)‖ :=
      mul_le_mul_of_nonneg_right hs_small (norm_nonneg _)
    linarith
  have hdiff_tendsto : Filter.Tendsto (fun s => Ring.inverse (Y s) - u) (nhds t) (nhds 0) := by
    have hbound_diff : ∀ᶠ s in nhds t, ‖Ring.inverse (Y s) - u‖ ≤ (2 * ‖u‖ ^ 2) * ‖Y s - Y t‖ := by
      filter_upwards [hunit, hbound] with s hs hbd
      rw [ringInverse_sub_ringInverse hu hs]
      calc
        ‖-u * (Y s - Y t) * Ring.inverse (Y s)‖
            ≤ ‖-u * (Y s - Y t)‖ * ‖Ring.inverse (Y s)‖ := norm_mul_le _ _
        _ ≤ (‖-u‖ * ‖Y s - Y t‖) * (2 * ‖u‖) :=
            mul_le_mul (norm_mul_le _ _) hbd (norm_nonneg _) (by positivity)
        _ = (2 * ‖u‖ ^ 2) * ‖Y s - Y t‖ := by rw [norm_neg]; ring
    have hzero : Filter.Tendsto (fun s => (2 * ‖u‖ ^ 2) * ‖Y s - Y t‖) (nhds t) (nhds 0) := by
      have := Filter.Tendsto.const_mul (2 * ‖u‖ ^ 2) hsub_tendsto.norm
      simpa only [norm_zero, mul_zero] using this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hbound_diff hzero
  rw [hasDerivAt_iff_isLittleO]
  have hoY : (fun s => Y s - Y t - (s - t) • Y') =o[nhds t] (fun s => s - t) :=
    hasDerivAt_iff_isLittleO.mp hY
  have ho1 :
      (fun s => -u * (Y s - Y t - (s - t) • Y') * Ring.inverse (Y s)) =o[nhds t] (fun s => s - t) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hc' : 0 < c / (2 * ‖u‖ ^ 2 + 1) := by positivity
    filter_upwards [hbound, (Asymptotics.isLittleO_iff.mp hoY) hc'] with s hbd hYle
    have hle :
        ‖-u * (Y s - Y t - (s - t) • Y') * Ring.inverse (Y s)‖ ≤
          (2 * ‖u‖ ^ 2 + 1) * ‖Y s - Y t - (s - t) • Y'‖ := by
      calc
        ‖-u * (Y s - Y t - (s - t) • Y') * Ring.inverse (Y s)‖
            ≤ ‖-u * (Y s - Y t - (s - t) • Y')‖ * ‖Ring.inverse (Y s)‖ := norm_mul_le _ _
        _ ≤ (‖-u‖ * ‖Y s - Y t - (s - t) • Y'‖) * (2 * ‖u‖) :=
            mul_le_mul (norm_mul_le _ _) hbd (norm_nonneg _) (by positivity)
        _ = (2 * ‖u‖ ^ 2) * ‖Y s - Y t - (s - t) • Y'‖ := by rw [norm_neg]; ring
        _ ≤ (2 * ‖u‖ ^ 2 + 1) * ‖Y s - Y t - (s - t) • Y'‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    calc
      ‖-u * (Y s - Y t - (s - t) • Y') * Ring.inverse (Y s)‖
          ≤ (2 * ‖u‖ ^ 2 + 1) * ‖Y s - Y t - (s - t) • Y'‖ := hle
      _ ≤ (2 * ‖u‖ ^ 2 + 1) * ((c / (2 * ‖u‖ ^ 2 + 1)) * ‖s - t‖) :=
          mul_le_mul_of_nonneg_left hYle (by positivity)
      _ = c * ‖s - t‖ := by field_simp
  have ho2 :
      (fun s => (s - t) • (u * Y' * (Ring.inverse (Y s) - u))) =o[nhds t] (fun s => s - t) := by
    have htend : Filter.Tendsto (fun s => u * Y' * (Ring.inverse (Y s) - u)) (nhds t) (nhds 0) := by
      have := Filter.Tendsto.const_mul (u * Y') hdiff_tendsto
      simpa only [mul_zero] using this
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlt := htend.eventually (Metric.ball_mem_nhds 0 hc)
    filter_upwards [hlt] with s hs
    rw [dist_zero_right] at hs
    rw [norm_smul]
    nlinarith [norm_nonneg (s - t)]
  refine (ho1.sub ho2).congr' ?_ (Filter.Eventually.of_forall fun _ => rfl)
  filter_upwards [hunit] with s hs
  set g : R := Ring.inverse (Y s)
  set dy : R := (s - t) • Y'
  have h1 : (s - t) • (u * Y' * (g - u)) = u * dy * (g - u) := by
    dsimp only [dy]
    rw [← smul_mul_assoc, ← mul_smul_comm]
  have h2 : (s - t) • (-u * Y' * u) = -u * dy * u := by
    dsimp only [dy]
    rw [← smul_mul_assoc, ← mul_smul_comm]
  have hsub : g - u = -u * (Y s - Y t) * g := ringInverse_sub_ringInverse hu hs
  calc
    -u * (Y s - Y t - dy) * g - (s - t) • (u * Y' * (g - u))
        = -u * (Y s - Y t - dy) * g - u * dy * (g - u) := by rw [h1]
    _ = -u * (Y s - Y t) * g - -u * dy * u := by noncomm_ring
    _ = (g - u) - -u * dy * u := by rw [← hsub]
    _ = (g - u) - (s - t) • (-u * Y' * u) := by rw [h2]

/-- Proof of `OMA.S_mo_212117.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  have hinv := hasDerivAt_ringInverse_comp hY hu
  have hmul := hX.mul hinv
  have hcancel : Y t * Ring.inverse (Y t) = 1 := by
    rcases hu with ⟨u, hu_eq⟩
    rw [← hu_eq, Ring.inverse_unit u]
    exact Units.mul_inv u
  have hderiv :
      A t * X t * Ring.inverse (Y t) + X t * (-Ring.inverse (Y t) * (B t * Y t) * Ring.inverse (Y t)) =
        A t * (X t * Ring.inverse (Y t)) - X t * Ring.inverse (Y t) * B t := by
    calc
      A t * X t * Ring.inverse (Y t) +
          X t * (-Ring.inverse (Y t) * (B t * Y t) * Ring.inverse (Y t))
          = A t * (X t * Ring.inverse (Y t)) -
              X t * Ring.inverse (Y t) * B t * (Y t * Ring.inverse (Y t)) := by noncomm_ring
      _ = A t * (X t * Ring.inverse (Y t)) - X t * Ring.inverse (Y t) * B t := by
          rw [hcancel, mul_one]
  exact hderiv ▸ hmul
