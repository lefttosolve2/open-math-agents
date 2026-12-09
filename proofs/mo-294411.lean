import OMAStatements.S_mo_294411

open MeasureTheory Module Set Metric
open scoped Pointwise ENNReal

/-
Crux:
  ∀ (d : ℕ) (B : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
    (∀ v ∈ Submodule.span ℤ (Set.range B), v ≠ 0 → 2 ≤ ‖v‖) →
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume (ZSpan.fundamentalDomain B)
-/

private theorem packing (d : ℕ)
    (B : Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (hmin : ∀ v ∈ Submodule.span ℤ (Set.range B), v ≠ 0 → 2 ≤ ‖v‖) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      volume (ZSpan.fundamentalDomain B) := by
  classical
  let : VAddInvariantMeasure (Submodule.span ℤ (Set.range B))
      (EuclideanSpace ℝ (Fin d)) volume :=
    inferInstanceAs <| VAddInvariantMeasure (Submodule.span ℤ (Set.range B)).toAddSubgroup
      (EuclideanSpace ℝ (Fin d)) volume
  refine (ZSpan.isAddFundamentalDomain B volume).measure_le_of_pairwise_disjoint
    measurableSet_ball.nullMeasurableSet (Pairwise.aedisjoint ?_)
  intro g h hgh
  refine Set.disjoint_left.mpr ?_
  intro z hzg hzh
  obtain ⟨x, hx, rfl⟩ := hzg.1
  obtain ⟨y, hy, heq⟩ := hzh.1
  change (h : EuclideanSpace ℝ (Fin d)) + y = (g : EuclideanSpace ℝ (Fin d)) + x at heq
  have hdiff : (g : EuclideanSpace ℝ (Fin d)) - (h : EuclideanSpace ℝ (Fin d)) = y - x := calc
    _ = ((g : EuclideanSpace ℝ (Fin d)) + x) - ((h : EuclideanSpace ℝ (Fin d)) + x) := by abel
    _ = _ := by rw [← heq]; abel
  have hsep := hmin _ (Submodule.sub_mem _ g.property h.property)
    (sub_ne_zero.mpr (fun he => hgh (Subtype.ext he)))
  rw [hdiff] at hsep
  have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  linarith [norm_sub_le y x]

private theorem unit_ball_volume_lower_bound :
    (1 / 16 : ℝ) ^ 768 ≤
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 768)) 1)).toReal := by
  let cube : Set (Fin 768 → ℝ) :=
    Set.univ.pi (fun _ => Ioo (-(1 / 32 : ℝ)) (1 / 32 : ℝ))
  have hcube_meas : MeasurableSet cube :=
    (measurableSet_pi Set.countable_univ).2
      (Or.inl fun _ _ => measurableSet_Ioo)
  have hcube_vol : (volume cube).toReal = (1 / 16 : ℝ) ^ 768 := by
    have hwidth : (1 / 32 : ℝ) - -(1 / 32 : ℝ) = 1 / 16 := by norm_num
    rw [show cube = Set.univ.pi
      (fun _ : Fin 768 => Ioo (-(1 / 32 : ℝ)) (1 / 32 : ℝ)) from rfl,
      volume_pi, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [Real.volume_Ioo, hwidth, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 16),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsubset : WithLp.ofLp ⁻¹' cube ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 768)) 1 := by
    intro x hx
    have hnorm : ‖x‖ ^ 2 < 1 := calc
      ‖x‖ ^ 2 = ∑ i, x.ofLp i ^ 2 := EuclideanSpace.real_norm_sq_eq x
      _ ≤ ∑ _i : Fin 768, (1 / 32 : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi : x.ofLp i ∈ Ioo (-(1 / 32 : ℝ)) (1 / 32 : ℝ) :=
          Set.mem_pi.mp hx i (Set.mem_univ i)
        have habs : |x.ofLp i| ≤ 1 / 32 := abs_le.mpr ⟨hi.1.le, hi.2.le⟩
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (768 : ℝ) * (1 / 32 : ℝ) ^ 2 := by simp [nsmul_eq_mul]
      _ < 1 := by norm_num
    have hlt : ‖x‖ < 1 := by nlinarith [norm_nonneg x]
    simpa [Metric.mem_ball, dist_zero_right] using hlt
  rw [← hcube_vol, ← (PiLp.volume_preserving_ofLp (Fin 768)).measure_preimage
    hcube_meas.nullMeasurableSet]
  exact ENNReal.toReal_mono (isBounded_ball.measure_lt_top.ne) (measure_mono hsubset)

theorem OMA.solution : type_of% @OMA.S_mo_294411.main := by
  intro lam b hzero hvol hmin hrec
  have hperiod : ∀ k : ℕ, lam (24 * (k + 1)) =
      1 / (2 : ℝ) ^ (12 * k * (k + 1)) := by
    intro k
    induction k with
    | zero => simpa [hzero] using hrec 0
    | succ k ih =>
      have hdim : 24 * (k + 1 + 1) = 24 * (k + 1) + 24 := by omega
      have hexp : 12 * (k + 1) * (k + 1 + 1) =
          12 * k * (k + 1) + 24 * (k + 1) := by ring
      rw [hdim, hrec, ih, hexp, pow_add, div_div]
  have hupper : lam 768 = 1 / (2 : ℝ) ^ 11904 := hperiod 31
  have hdet : (1 / 16 : ℝ) ^ 768 ≤ (volume (ZSpan.fundamentalDomain (b 744))).toReal :=
    unit_ball_volume_lower_bound.trans <| ENNReal.toReal_mono
      (ZSpan.fundamentalDomain_isBounded (b 744)).measure_lt_top.ne
      (packing 768 (b 744) (hmin 744))
  have hlower : ((1 / 16 : ℝ) ^ 768) ^ 2 ≤ lam 768 := by
    rw [show (768 : ℕ) = 744 + 24 by rfl, hvol 744]
    exact pow_le_pow_left₀ (by positivity) hdet 2
  have hstrict : 1 / (2 : ℝ) ^ 11904 < ((1 / 16 : ℝ) ^ 768) ^ 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, div_pow, one_pow, ← pow_mul]
    exact one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num) (by decide))
  rw [hupper] at hlower
  exact (not_lt_of_ge hlower) hstrict
