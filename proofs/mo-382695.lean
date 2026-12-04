import OMAStatements.S_mo_382695
import Mathlib
open OMA.S_mo_382695
theorem OMA.solution : type_of% @OMA.S_mo_382695.main := by
  classical
  intro S _ _ α hα0 hα1 r Q hQ0 hQ1 hr v
  have hcontract : ∀ (r0 : S → ℝ) (Q0 : S → S → ℝ),
      (∀ s s', 0 ≤ Q0 s s') →
      (∀ s, Finset.univ.sum (fun s' => Q0 s s') ≤ 1) →
      ∀ u w : S → ℝ,
        ‖H α r0 Q0 u - H α r0 Q0 w‖ ≤ α * ‖u - w‖ := by
    intro r0 Q0 hQnonneg hQsum u w
    have hsum (s : S) :
        Finset.univ.sum (fun s' => Q0 s s' * u s') -
            Finset.univ.sum (fun s' => Q0 s s' * w s') =
          Finset.univ.sum (fun s' => Q0 s s' * (u s' - w s')) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s' _
      ring
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hα0 (norm_nonneg _))).2
    intro s
    calc
      ‖(H α r0 Q0 u - H α r0 Q0 w) s‖ =
          |α * Finset.univ.sum (fun s' => Q0 s s' * (u s' - w s'))| := by
        simp only [H, Pi.sub_apply, Real.norm_eq_abs]
        rw [show
          r0 s + α * Finset.univ.sum (fun s' => Q0 s s' * u s') -
              (r0 s + α * Finset.univ.sum (fun s' => Q0 s s' * w s')) =
            α * (Finset.univ.sum (fun s' => Q0 s s' * u s') -
              Finset.univ.sum (fun s' => Q0 s s' * w s')) by
          ring]
        rw [hsum s]
      _ = α * |Finset.univ.sum (fun s' => Q0 s s' * (u s' - w s'))| := by
        rw [abs_mul, abs_of_nonneg hα0]
      _ ≤ α * Finset.univ.sum
          (fun s' => |Q0 s s' * (u s' - w s')|) := by
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hα0
      _ = α * Finset.univ.sum
          (fun s' => Q0 s s' * |u s' - w s'|) := by
        apply congrArg (fun x : ℝ => α * x)
        apply Finset.sum_congr rfl
        intro s' _
        rw [abs_mul, abs_of_nonneg (hQnonneg s s')]
      _ ≤ α * ‖u - w‖ := by
        apply mul_le_mul_of_nonneg_left _ hα0
        calc
          Finset.univ.sum (fun s' => Q0 s s' * |u s' - w s'|) ≤
              Finset.univ.sum (fun s' => Q0 s s' * ‖u - w‖) := by
            apply Finset.sum_le_sum
            intro s' _
            apply mul_le_mul_of_nonneg_left _ (hQnonneg s s')
            simpa only [Pi.sub_apply, Real.norm_eq_abs] using
              (norm_le_pi_norm (u - w) s')
          _ = Finset.univ.sum (fun s' => Q0 s s') * ‖u - w‖ := by
            rw [Finset.sum_mul]
          _ ≤ 1 * ‖u - w‖ :=
            mul_le_mul_of_nonneg_right (hQsum s) (norm_nonneg _)
          _ = ‖u - w‖ := one_mul _
  have hconverge : ∀ (r : ℕ → S → ℝ) (Q : ℕ → S → S → ℝ),
      (∀ t s s', 0 ≤ Q t s s') →
      (∀ t s, Finset.univ.sum (fun s' => Q t s s') ≤ 1) →
      (∃ B : ℝ, ∀ t s, |r t s| ≤ B) →
      ∀ u : S → ℝ,
        ∃ U : S → ℝ,
          Filter.Tendsto (fun N => finiteHorizon α r Q N u)
            Filter.atTop (nhds U) ∧
          ∀ w : S → ℝ,
            Filter.Tendsto (fun N => finiteHorizon α r Q N w)
              Filter.atTop (nhds U) := by
    intro r Q hQ0 hQ1 hr u
    have hHt (t : ℕ) (u w : S → ℝ) :
        ‖Ht α r Q t u - Ht α r Q t w‖ ≤ α * ‖u - w‖ := by
      exact hcontract (r t) (Q t) (hQ0 t) (hQ1 t) u w
    obtain ⟨B, hB⟩ := hr
    have hB0 : 0 ≤ B := by
      exact le_trans (abs_nonneg (r 0 (Classical.arbitrary S))) (hB 0 _)
    have hHt_zero (t : ℕ) : Ht α r Q t (0 : S → ℝ) = r t := by
      ext s
      simp [Ht]
    have hfirst (u : S → ℝ) (t : ℕ) :
        ‖Ht α r Q t u - r t‖ ≤ α * ‖u‖ := by
      have h := hHt t u (0 : S → ℝ)
      rw [hHt_zero, sub_zero] at h
      exact h
    have hsecond (u : S → ℝ) (t : ℕ) :
        ‖r t - u‖ ≤ B + ‖u‖ := by
      apply (pi_norm_le_iff_of_nonneg (add_nonneg hB0 (norm_nonneg _))).2
      intro s
      calc
        ‖(r t - u) s‖ = ‖r t s - u s‖ := rfl
        _ ≤ ‖r t s‖ + ‖u s‖ := norm_sub_le _ _
        _ ≤ B + ‖u‖ := by
          apply add_le_add
          · simpa only [Real.norm_eq_abs] using hB t s
          · exact norm_le_pi_norm u s
    have hstep0 (u : S → ℝ) (t : ℕ) :
        ‖Ht α r Q t u - u‖ ≤ B + (α + 1) * ‖u‖ := by
      calc
        ‖Ht α r Q t u - u‖ = ‖(Ht α r Q t u - r t) + (r t - u)‖ := by
          congr 1
          abel
        _ ≤ ‖Ht α r Q t u - r t‖ + ‖r t - u‖ := norm_add_le _ _
        _ ≤ α * ‖u‖ + (B + ‖u‖) := add_le_add (hfirst u t) (hsecond u t)
        _ = B + (α + 1) * ‖u‖ := by ring
    have hstep : ∀ (u : S → ℝ) (start N : ℕ),
        ‖finiteHorizonFrom α r Q start (N + 1) u -
            finiteHorizonFrom α r Q start N u‖ ≤
          α ^ N * (B + (α + 1) * ‖u‖) := by
      intro u start N
      induction N generalizing start with
      | zero =>
          simpa only [finiteHorizonFrom, pow_zero, one_mul] using hstep0 u start
      | succ N ih =>
          change ‖Ht α r Q start (finiteHorizonFrom α r Q (start + 1) (N + 1) u) -
              Ht α r Q start (finiteHorizonFrom α r Q (start + 1) N u)‖ ≤
            α ^ (N + 1) * (B + (α + 1) * ‖u‖)
          calc
            ‖Ht α r Q start (finiteHorizonFrom α r Q (start + 1) (N + 1) u) -
                Ht α r Q start (finiteHorizonFrom α r Q (start + 1) N u)‖ ≤
                α * ‖finiteHorizonFrom α r Q (start + 1) (N + 1) u -
                  finiteHorizonFrom α r Q (start + 1) N u‖ :=
              hHt start _ _
            _ ≤ α * (α ^ N * (B + (α + 1) * ‖u‖)) :=
              mul_le_mul_of_nonneg_left (ih (start + 1)) hα0
            _ = α ^ (N + 1) * (B + (α + 1) * ‖u‖) := by
              rw [pow_succ]
              ring
    have hCauchy (u : S → ℝ) :
        CauchySeq (fun N => finiteHorizon α r Q N u) := by
      refine cauchySeq_of_le_geometric (r := α)
        (C := B + (α + 1) * ‖u‖) hα1 ?_
      intro N
      change dist (finiteHorizonFrom α r Q 0 N u)
        (finiteHorizonFrom α r Q 0 (N + 1) u) ≤
          (B + (α + 1) * ‖u‖) * α ^ N
      calc
        dist (finiteHorizonFrom α r Q 0 N u)
            (finiteHorizonFrom α r Q 0 (N + 1) u) =
            ‖finiteHorizonFrom α r Q 0 (N + 1) u -
              finiteHorizonFrom α r Q 0 N u‖ := by
          rw [dist_eq_norm, norm_sub_rev]
        _ ≤ α ^ N * (B + (α + 1) * ‖u‖) := hstep u 0 N
        _ = (B + (α + 1) * ‖u‖) * α ^ N := mul_comm _ _
    have hlim (u : S → ℝ) :
        ∃ U : S → ℝ,
          Filter.Tendsto (fun N => finiteHorizon α r Q N u)
            Filter.atTop (nhds U) :=
      cauchySeq_tendsto_of_complete (hCauchy u)
    have htri : ∀ (start N : ℕ) (u w : S → ℝ),
        ‖finiteHorizonFrom α r Q start N u -
            finiteHorizonFrom α r Q start N w‖ ≤ α ^ N * ‖u - w‖ := by
      intro start N
      induction N generalizing start with
      | zero =>
          intro u w
          simp [finiteHorizonFrom]
      | succ N ih =>
          intro u w
          change ‖Ht α r Q start (finiteHorizonFrom α r Q (start + 1) N u) -
              Ht α r Q start (finiteHorizonFrom α r Q (start + 1) N w)‖ ≤
            α ^ (N + 1) * ‖u - w‖
          calc
            ‖Ht α r Q start (finiteHorizonFrom α r Q (start + 1) N u) -
                Ht α r Q start (finiteHorizonFrom α r Q (start + 1) N w)‖ ≤
                α * ‖finiteHorizonFrom α r Q (start + 1) N u -
                  finiteHorizonFrom α r Q (start + 1) N w‖ :=
              hHt start _ _
            _ ≤ α * (α ^ N * ‖u - w‖) :=
              mul_le_mul_of_nonneg_left (ih (start + 1) u w) hα0
            _ = α ^ (N + 1) * ‖u - w‖ := by
              rw [pow_succ]
              ring
    obtain ⟨U, hU⟩ := hlim u
    refine ⟨U, hU, ?_⟩
    intro w
    obtain ⟨W, hW⟩ := hlim w
    have hgeom : Filter.Tendsto (fun N : ℕ => α ^ N * ‖u - w‖)
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const ‖u - w‖
    have hzero : Filter.Tendsto
        (fun N => dist (finiteHorizon α r Q N u) (finiteHorizon α r Q N w))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ : ℕ => dist_nonneg) ?_ hgeom
      intro N
      change dist (finiteHorizonFrom α r Q 0 N u)
        (finiteHorizonFrom α r Q 0 N w) ≤ α ^ N * ‖u - w‖
      rw [dist_eq_norm]
      exact htri 0 N u w
    have hUWdist : Filter.Tendsto
        (fun N => dist (finiteHorizon α r Q N u) (finiteHorizon α r Q N w))
        Filter.atTop (nhds (dist U W)) := hU.dist hW
    have hdist : dist U W = 0 := tendsto_nhds_unique hUWdist hzero
    have hUW : U = W := dist_eq_zero.mp hdist
    simpa only [hUW] using hW
  constructor
  · exact hconverge r Q hQ0 hQ1 hr v
  · intro r0 Q0 hQnonneg hQsum
    let rc : ℕ → S → ℝ := fun _ => r0
    let Qc : ℕ → S → S → ℝ := fun _ => Q0
    have hrc : ∃ B : ℝ, ∀ t s, |rc t s| ≤ B := by
      refine ⟨‖r0‖, ?_⟩
      intro _ s
      simp only [rc]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm r0 s
    obtain ⟨V, hV, -⟩ := hconverge rc Qc
      (fun _ s s' => hQnonneg s s') (fun _ s => hQsum s) hrc (0 : S → ℝ)
    have hstart : ∀ (a b N : ℕ),
        finiteHorizonFrom α rc Qc a N (0 : S → ℝ) =
          finiteHorizonFrom α rc Qc b N (0 : S → ℝ) := by
      intro a b N
      induction N generalizing a b with
      | zero => rfl
      | succ N ih =>
          calc
            finiteHorizonFrom α rc Qc a (N + 1) (0 : S → ℝ) =
                Ht α rc Qc a
                  (finiteHorizonFrom α rc Qc (a + 1) N (0 : S → ℝ)) := rfl
            _ = Ht α rc Qc a
                (finiteHorizonFrom α rc Qc (b + 1) N (0 : S → ℝ)) :=
              congrArg (Ht α rc Qc a) (ih (a + 1) (b + 1))
            _ = finiteHorizonFrom α rc Qc b (N + 1) (0 : S → ℝ) := rfl
    have hiter (N : ℕ) :
        finiteHorizon α rc Qc (N + 1) (0 : S → ℝ) =
          H α r0 Q0 (finiteHorizon α rc Qc N (0 : S → ℝ)) := by
      change Ht α rc Qc 0 (finiteHorizonFrom α rc Qc 1 N (0 : S → ℝ)) =
        H α r0 Q0 (finiteHorizonFrom α rc Qc 0 N (0 : S → ℝ))
      calc
        Ht α rc Qc 0 (finiteHorizonFrom α rc Qc 1 N (0 : S → ℝ)) =
            Ht α rc Qc 0 (finiteHorizonFrom α rc Qc 0 N (0 : S → ℝ)) := by
          rw [hstart 1 0 N]
        _ = H α r0 Q0 (finiteHorizonFrom α rc Qc 0 N (0 : S → ℝ)) := rfl
    have hshift : Filter.Tendsto (fun N : ℕ => N + 1)
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.2 ?_
      intro b
      refine ⟨b, ?_⟩
      intro a ha
      omega
    have hVshift : Filter.Tendsto
        (fun N => finiteHorizon α rc Qc (N + 1) (0 : S → ℝ))
        Filter.atTop (nhds V) := hV.comp hshift
    have hcont : Continuous (H α r0 Q0) := by
      unfold H
      fun_prop
    have hVH : Filter.Tendsto
        (fun N => H α r0 Q0 (finiteHorizon α rc Qc N (0 : S → ℝ)))
        Filter.atTop (nhds (H α r0 Q0 V)) :=
      hcont.continuousAt.tendsto.comp hV
    have hshiftH : Filter.Tendsto
        (fun N => finiteHorizon α rc Qc (N + 1) (0 : S → ℝ))
        Filter.atTop (nhds (H α r0 Q0 V)) := by
      simpa only [hiter] using hVH
    have hfix : H α r0 Q0 V = V := tendsto_nhds_unique hshiftH hVshift
    refine ⟨V, hfix, ?_⟩
    intro W hW
    have hdist : dist W V ≤ α * dist W V := by
      calc
        dist W V = dist (H α r0 Q0 W) (H α r0 Q0 V) := by rw [hW, hfix]
        _ = ‖H α r0 Q0 W - H α r0 Q0 V‖ := dist_eq_norm _ _
        _ ≤ α * ‖W - V‖ := hcontract r0 Q0 hQnonneg hQsum W V
        _ = α * dist W V := by rw [dist_eq_norm]
    have hdist_zero : dist W V = 0 := by
      apply le_antisymm ?_ dist_nonneg
      by_contra hd
      have hdpos : 0 < dist W V := lt_of_not_ge hd
      have hlt : α * dist W V < dist W V := by
        calc
          α * dist W V < 1 * dist W V := mul_lt_mul_of_pos_right hα1 hdpos
          _ = dist W V := one_mul _
      exact (not_lt_of_ge hdist) hlt
    exact dist_eq_zero.mp hdist_zero
