import OMAStatements.S_mo_382695
import Mathlib

/-!
Each Bellman step v ↦ r + α Q v is an α-contraction for the sup distance (Q has nonnegative
entries and row sums ≤ 1). The stationary operator then has a unique fixed point (Banach).
For the time-dependent operators, the N-step composition is α^N-Lipschitz and consecutive
horizons differ by at most D α^N, so the iterates form a Cauchy sequence whose limit does
not depend on the starting vector.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_382695.main := by
  intro S _ _ α hα0 hα1 r Q hQ0 hQ1 hr v
  have step : ∀ (Q' : S → S → ℝ) (r' : S → ℝ), (∀ s s', 0 ≤ Q' s s') →
      (∀ s, ∑ s', Q' s s' ≤ 1) → ∀ v w : S → ℝ,
      dist (fun s => r' s + α * ∑ s', Q' s s' * v s')
        (fun s => r' s + α * ∑ s', Q' s s' * w s') ≤ α * dist v w := by
    intro Q' r' h0 h1 v w
    have hd : 0 ≤ dist v w := dist_nonneg
    refine (dist_pi_le_iff (mul_nonneg hα0 hd)).2 fun s => ?_
    rw [Real.dist_eq]
    have e : r' s + α * ∑ s', Q' s s' * v s' - (r' s + α * ∑ s', Q' s s' * w s')
        = α * ∑ s', Q' s s' * (v s' - w s') := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e, abs_mul, abs_of_nonneg hα0]
    refine mul_le_mul_of_nonneg_left ?_ hα0
    calc |∑ s', Q' s s' * (v s' - w s')| ≤ ∑ s', |Q' s s' * (v s' - w s')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s', Q' s s' * dist v w := Finset.sum_le_sum fun s' _ => by
          rw [abs_mul, abs_of_nonneg (h0 s s')]
          refine mul_le_mul_of_nonneg_left ?_ (h0 s s')
          rw [← Real.dist_eq]
          exact dist_le_pi_dist v w s'
      _ = (∑ s', Q' s s') * dist v w := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * dist v w := mul_le_mul_of_nonneg_right (h1 s) hd
      _ = dist v w := one_mul _
  refine ⟨?_, ?_⟩
  · obtain ⟨B, hB⟩ := hr
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 (Classical.arbitrary S))
    have L : ∀ N start (v w : S → ℝ), dist (OMA.S_mo_382695.finiteHorizonFrom α r Q start N v)
        (OMA.S_mo_382695.finiteHorizonFrom α r Q start N w) ≤ α ^ N * dist v w := by
      intro N
      induction N with
      | zero =>
        intro start v w
        simp only [OMA.S_mo_382695.finiteHorizonFrom, pow_zero, one_mul, le_refl]
      | succ N ih =>
        intro start v w
        show dist (OMA.S_mo_382695.Ht α r Q start
            (OMA.S_mo_382695.finiteHorizonFrom α r Q (start + 1) N v))
          (OMA.S_mo_382695.Ht α r Q start
            (OMA.S_mo_382695.finiteHorizonFrom α r Q (start + 1) N w)) ≤ α ^ (N + 1) * dist v w
        calc _ ≤ α * dist (OMA.S_mo_382695.finiteHorizonFrom α r Q (start + 1) N v)
              (OMA.S_mo_382695.finiteHorizonFrom α r Q (start + 1) N w) :=
              step (Q start) (r start) (hQ0 start) (hQ1 start) _ _
          _ ≤ α * (α ^ N * dist v w) := mul_le_mul_of_nonneg_left (ih _ _ _) hα0
          _ = α ^ (N + 1) * dist v w := by ring
    have Shift : ∀ N start (v : S → ℝ),
        OMA.S_mo_382695.finiteHorizonFrom α r Q start (N + 1) v =
          OMA.S_mo_382695.finiteHorizonFrom α r Q start N (OMA.S_mo_382695.Ht α r Q (start + N) v) := by
      intro N
      induction N with
      | zero =>
        intro start v
        rfl
      | succ N ih =>
        intro start v
        show OMA.S_mo_382695.Ht α r Q start
            (OMA.S_mo_382695.finiteHorizonFrom α r Q (start + 1) (N + 1) v) =
          OMA.S_mo_382695.Ht α r Q start (OMA.S_mo_382695.finiteHorizonFrom α r Q (start + 1) N
            (OMA.S_mo_382695.Ht α r Q (start + (N + 1)) v))
        have h : start + 1 + N = start + (N + 1) := by omega
        rw [ih, h]
    have hD : ∀ t, dist v (OMA.S_mo_382695.Ht α r Q t v) ≤ ‖v‖ + B + α * ‖v‖ := by
      intro t
      have h0 : dist (0 : S → ℝ) (OMA.S_mo_382695.Ht α r Q t 0) ≤ B := by
        refine (dist_pi_le_iff hB0).2 fun s => ?_
        have e : OMA.S_mo_382695.Ht α r Q t 0 s = r t s := by
          simp [OMA.S_mo_382695.Ht]
        rw [Real.dist_eq, e, Pi.zero_apply, zero_sub, abs_neg]
        exact hB t s
      have h1 : dist (OMA.S_mo_382695.Ht α r Q t 0) (OMA.S_mo_382695.Ht α r Q t v) ≤
          α * dist 0 v := step (Q t) (r t) (hQ0 t) (hQ1 t) _ _
      rw [dist_zero_left] at h1
      have h2 := dist_triangle4 v 0 (OMA.S_mo_382695.Ht α r Q t 0) (OMA.S_mo_382695.Ht α r Q t v)
      rw [dist_zero_right] at h2
      linarith
    have hstep : ∀ N, dist (OMA.S_mo_382695.finiteHorizon α r Q N v)
        (OMA.S_mo_382695.finiteHorizon α r Q (N + 1) v) ≤ (‖v‖ + B + α * ‖v‖) * α ^ N := by
      intro N
      show dist (OMA.S_mo_382695.finiteHorizonFrom α r Q 0 N v)
        (OMA.S_mo_382695.finiteHorizonFrom α r Q 0 (N + 1) v) ≤ _
      rw [Shift N 0 v, zero_add]
      calc _ ≤ α ^ N * dist v (OMA.S_mo_382695.Ht α r Q N v) := L N 0 _ _
        _ ≤ α ^ N * (‖v‖ + B + α * ‖v‖) := mul_le_mul_of_nonneg_left (hD N) (pow_nonneg hα0 N)
        _ = (‖v‖ + B + α * ‖v‖) * α ^ N := mul_comm _ _
    obtain ⟨V, hV⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric α _ hα1 hstep)
    refine ⟨V, hV, fun w => hV.congr_dist ?_⟩
    have ht : Tendsto (fun N : ℕ => α ^ N * dist v w) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const (dist v w)
      rwa [zero_mul] at this
    exact squeeze_zero (fun N => dist_nonneg) (fun N => L N 0 v w) ht
  · intro r0 Q0 h0 h1
    have hc : ContractingWith ⟨α, hα0⟩ (OMA.S_mo_382695.H α r0 Q0) := by
      refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => step Q0 r0 h0 h1 x y⟩
      have h : ((⟨α, hα0⟩ : NNReal) : ℝ) < ((1 : NNReal) : ℝ) := hα1
      exact NNReal.coe_lt_coe.mp h
    exact ⟨ContractingWith.fixedPoint _ hc, hc.fixedPoint_isFixedPt,
      fun W hW => hc.fixedPoint_unique hW⟩
