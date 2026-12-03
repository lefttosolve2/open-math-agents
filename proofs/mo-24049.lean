import OMAStatements.S_mo_24049

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y swap neg β hs hn hswap hneg hb
  let u (z : ℝ) := if 0 < z then z^2 else -β * z^2
  let z (a : ℝ) (w : Ω) := a * X w + (1-a) * Y w
  let F (a : ℝ) (w : Ω) := u (z a w)
  change (∀ a, Integrable (F a) μ) → ∀ a, (∫ w, F a w ∂μ) ≤ ∫ w, F (1/2) w ∂μ
  intro hi a
  have hU (x : ℝ) : u x + u (-x) = (1-β) * x^2 := by
    unfold u
    by_cases h : 0 < x
    · rw [if_pos h, if_neg (by linarith)]
      ring
    · by_cases he : x = 0
      · subst x
        simp
      · rw [if_neg h, if_pos (by have := lt_of_le_of_ne (le_of_not_gt h) he; linarith)]
        ring
  have hN (b : ℝ) (w : Ω) : z b (neg w) = -z b w := by
    simp [z, (hneg w).1, (hneg w).2]
    ring
  have hS (w : Ω) : z a (swap w) = z (1-a) w := by
    simp [z, (hswap w).1, (hswap w).2]
    ring
  let G (b : ℝ) (w : Ω) := F b w + F b (neg w)
  have hG (b : ℝ) (w : Ω) : G b w = (1-β) * (z b w)^2 := by
    change u (z b w) + u (z b (neg w)) = _
    rw [hN]
    exact hU _
  have hiG (b : ℝ) : Integrable (G b) μ :=
    (hi b).add (hn.integrable_comp_of_integrable (hi b))
  have hGI (b : ℝ) : (∫ w, G b w ∂μ) = 2 * (∫ w, F b w ∂μ) := by
    unfold G
    have hInt : Integrable (fun w => F b (neg w)) μ := hn.integrable_comp_of_integrable (hi b)
    rw [integral_add (hi b) hInt, hn.integral_comp', two_mul]
  have hSI : (∫ w, F (1-a) w ∂μ) = ∫ w, F a w ∂μ := by
    rw [← hs.integral_comp' (F a)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => (congrArg u (hS w)).symm)
  have hp (w : Ω) : G a w + G (1-a) w ≤ G (1/2) w + G (1/2) w := by
    simp only [hG]
    have he : z a w + z (1-a) w = 2 * z (1/2) w := by unfold z; ring
    have hq : 2 * (z (1/2) w)^2 ≤ (z a w)^2 + (z (1-a) w)^2 := by
      nlinarith [sq_nonneg (z a w - z (1-a) w), congrArg (fun t : ℝ => t^2) he]
    have hh := mul_le_mul_of_nonpos_left hq (by linarith : 1-β ≤ 0)
    linarith
  have H := integral_mono ((hiG a).add (hiG (1-a))) ((hiG (1/2)).add (hiG (1/2))) hp
  change (∫ w, G a w + G (1-a) w ∂μ) ≤ ∫ w, G (1/2) w + G (1/2) w ∂μ at H
  rw [integral_add (hiG a) (hiG (1-a)), integral_add (hiG (1/2)) (hiG (1/2)),
    hGI, hGI, hGI, hSI] at H
  linarith
