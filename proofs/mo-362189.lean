import OMAStatements.S_mo_362189

open UnitAddTorus Filter Topology OMA.S_mo_362189

private theorem sample_cover {d : ℕ} (r : ℝ) (hr : 0 < r) :
    ∃ S : Finset (Fin d → ℚ), ∃ ρ : PartitionOfUnity S (UnitAddTorus (Fin d)),
      ρ.IsSubordinate (fun y : S => Metric.ball (samplePoint y) r) := by
  classical
  have hq : DenseRange (fun q : ℚ => ((q : ℝ) : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.mk_surjective.denseRange.comp Rat.denseRange_cast (AddCircle.continuous_mk' 1)
  have hd : DenseRange (samplePoint (d := d)) :=
    DenseRange.piMap (fun _ : Fin d => hq)
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun y : Fin d → ℚ => Metric.ball (samplePoint y) r) (fun _ => Metric.isOpen_ball) (by
      intro x _
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (hd x) r hr
      exact Set.mem_iUnion.mpr ⟨y, Metric.mem_ball.mpr (by simpa [dist_comm] using hy)⟩)
  refine ⟨S, PartitionOfUnity.exists_isSubordinate isClosed_univ _
    (fun _ => Metric.isOpen_ball) ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hS hx)
  obtain ⟨hys, hyx⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨⟨y, hys⟩, hyx⟩

private theorem approx_trig {d : ℕ} (g : C(UnitAddTorus (Fin d), ℂ))
    {ε : ℝ} (hε : 0 < ε) : ∃ a, dist g (trig a) < ε := by
  have hg : g ∈ closure (Submodule.span ℂ
      (Set.range (mFourier (d := Fin d))) : Set C(UnitAddTorus (Fin d), ℂ)) := by
    change g ∈ ((Submodule.span ℂ
      (Set.range (mFourier (d := Fin d)))).topologicalClosure :
        Set C(UnitAddTorus (Fin d), ℂ))
    rw [span_mFourier_closure_eq_top]
    trivial
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.mp hg ε hε
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  classical
  let η := (ε - dist g (Finsupp.linearCombination ℂ mFourier a)) /
    ((a.support.card : ℝ) + 1)
  have hη : 0 < η := div_pos (sub_pos.mpr hd) (by positivity)
  have hc : DenseRange coefficient :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
      Complex.equivRealProdCLM.symm.continuous
  have hac (j : Fin d → ℤ) : ∃ q, dist (a j) (coefficient q) < η := by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.mp (hc (a j)) η hη
    exact ⟨q, hq⟩
  choose c hcc using hac
  let b := Finsupp.onFinset a.support (fun j => if j ∈ a.support then c j else 0)
    (by intro j hj; by_contra hn; simp [hn] at hj)
  have hcoef0 : coefficient 0 = 0 := by simp [coefficient]
  have htrig : trig b = ∑ j ∈ a.support, coefficient (c j) • mFourier j := by
    unfold trig
    have hsub : b.support ⊆ a.support := by
      intro j hj
      by_contra hn
      have hne := Finsupp.mem_support_iff.mp hj
      apply hne
      change (if j ∈ a.support then c j else 0) = 0
      rw [if_neg hn]
    rw [Finsupp.sum_of_support_subset b hsub
      (fun j q => coefficient q • mFourier j) (fun j _ => by rw [hcoef0]; exact zero_smul ℂ (mFourier j))]
    apply Finset.sum_congr rfl
    intro j hj
    change coefficient (if j ∈ a.support then c j else 0) • mFourier j = _
    rw [if_pos hj]
  refine ⟨b, (dist_triangle g (Finsupp.linearCombination ℂ mFourier a) (trig b)).trans_lt ?_⟩
  have herr : dist (Finsupp.linearCombination ℂ mFourier a) (trig b) ≤
      (a.support.card : ℝ) * η := by
    rw [htrig, dist_eq_norm, Finsupp.linearCombination_apply]
    change ‖(∑ j ∈ a.support, a j • mFourier j) -
      (∑ j ∈ a.support, coefficient (c j) • mFourier j)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ a.support, ‖a j • mFourier j - coefficient (c j) • mFourier j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j ∈ a.support, η := by
        apply Finset.sum_le_sum
        intro j _
        calc
          _ = ‖(a j - coefficient (c j)) • mFourier j‖ := by
            congr 1
            exact (sub_smul (a j) (coefficient (c j)) (mFourier j)).symm
          _ = dist (a j) (coefficient (c j)) := by
            rw [norm_smul, mFourier_norm, mul_one, dist_eq_norm]
          _ ≤ η := (hcc j).le
      _ = _ := by simp [nsmul_eq_mul]
  have hstrict : (a.support.card : ℝ) * η < ε -
      dist g (Finsupp.linearCombination ℂ mFourier a) := by
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hpos : 0 < ε - dist g (Finsupp.linearCombination ℂ mFourier a) := sub_pos.mpr hd
    nlinarith only [hpos]
  linarith [herr.trans_lt hstrict]

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_362189.main := by
  classical
  intro d
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa [r, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  choose S ρ hρ using fun n => sample_cover (d := d) (r n) (hr n)
  let g (n : ℕ) (y : S n) : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun x => (ρ n y x : ℂ), Complex.continuous_ofReal.comp (ρ n y).continuous⟩
  have ht (n : ℕ) : 0 < r n / ((S n).card + 1) := by positivity
  choose w hw using fun n (y : S n) => approx_trig (g n y) (ht n)
  let a (n : ℕ) : ℕ :=
    ((S n).attach.sup fun y => (w n y).support.sup fun j =>
      (Finset.univ : Finset (Fin d)).sup fun i => (j i).natAbs)
  let b (n : ℕ) := (Finset.range (n + 1)).sup a
  refine ⟨S, w, b, ?_, ?_, ?_⟩
  · intro n m hnm
    exact Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hnm))
  · intro n y j hj i
    exact (Finset.le_sup (f := fun i : Fin d => (j i).natAbs) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := fun j => Finset.univ.sup fun i => (j i).natAbs) hj).trans
      ((Finset.le_sup (f := fun y => (w n y).support.sup fun j =>
        Finset.univ.sup fun i => (j i).natAbs) (Finset.mem_attach _ y)).trans
      (Finset.le_sup (f := a) (Finset.mem_range.mpr (Nat.lt_succ_self n)))))
  · intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hf := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous)
    obtain ⟨δ, hδ, hδf⟩ := hf (ε / 4) (by positivity)
    have hev := (Metric.tendsto_atTop.mp hlim)
      (min δ (ε / (4 * (‖f‖ + 1)))) (by positivity)
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn => ?_⟩
    have hrb : r n < min δ (ε / (4 * (‖f‖ + 1))) := by
      simpa [Real.dist_eq, abs_of_pos (hr n)] using hN n hn
    apply lt_of_le_of_lt (ContinuousMap.dist_le (show 0 ≤ ε / 2 by positivity) |>.mpr ?_)
      (by linarith)
    intro x
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, dist_eq_norm]
    have hsum : ∑ y : S n, ρ n y x = 1 := by
      simpa [finsum_eq_sum_of_fintype] using (ρ n).sum_eq_one (Set.mem_univ x)
    have hsumC : ∑ y : S n, g n y x = 1 := by
      change (∑ y : S n, ((ρ n y x : ℝ) : ℂ)) = 1
      exact_mod_cast hsum
    have hp (y : S n) : ‖trig (w n y) x - g n y x‖ ≤ r n / ((S n).card + 1) := by
      rw [← dist_eq_norm, dist_comm]
      exact (ContinuousMap.dist_apply_le_dist x).trans (le_of_lt (hw n y))
    have hloc (y : S n) :
        ‖f (samplePoint y) - f x‖ * ρ n y x ≤ (ε / 4) * ρ n y x := by
      by_cases hy : ρ n y x = 0
      · simp [hy]
      · apply mul_le_mul_of_nonneg_right _ ((ρ n).nonneg y x)
        rw [← dist_eq_norm]
        apply le_of_lt (hδf ?_)
        have hx : x ∈ Metric.ball (samplePoint y) (r n) :=
          hρ n y (subset_tsupport _ (show x ∈ Function.support (ρ n y) from hy))
        rw [dist_comm]
        exact (Metric.mem_ball.mp hx).trans_le ((le_of_lt hrb).trans (min_le_left _ _))
    have hnorm : ∑ y : S n, ‖f (samplePoint y)‖ * (r n / ((S n).card + 1)) ≤ ε / 4 := by
      calc
        _ ≤ ∑ _y : S n, ‖f‖ * (r n / ((S n).card + 1)) := by
          exact Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f (samplePoint y)) (ht n).le
        _ ≤ ‖f‖ * r n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          have hcap : 0 ≤ ((S n).card : ℝ) := by positivity
          calc
            _ = ‖f‖ * (((S n).card : ℝ) * (r n / ((S n).card + 1))) := by ring
            _ ≤ ‖f‖ * r n := by
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
              rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
              nlinarith [(hr n).le]
        _ ≤ ε / 4 := by
          have h := (lt_of_lt_of_le hrb (min_le_right _ _)).le
          have hh := (le_div_iff₀ (show 0 < 4 * (‖f‖ + 1) by positivity)).mp h
          nlinarith [(hr n).le]
    have heq :
        (∑ y : S n, f (samplePoint y) * trig (w n y) x) - f x =
          ∑ y : S n, (f (samplePoint y) * (trig (w n y) x - g n y x) + (f (samplePoint y) - f x) * g n y x) := by
      simp_rw [mul_sub, sub_mul, sub_add_sub_cancel, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsumC, mul_one]
    rw [heq]
    calc
      _ ≤ ∑ y : S n, ‖f (samplePoint y) * (trig (w n y) x - g n y x) + (f (samplePoint y) - f x) * g n y x‖ :=
        norm_sum_le _ _
      _ ≤ ∑ y : S n, (‖f (samplePoint y)‖ * (r n / ((S n).card + 1)) + (ε / 4) * ρ n y x) := by
        apply Finset.sum_le_sum
        intro y _
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        change ‖f (samplePoint y)‖ * ‖trig (w n y) x - g n y x‖ +
          ‖f (samplePoint y) - f x‖ * ‖((ρ n y x : ℝ) : ℂ)‖ ≤ _
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((ρ n).nonneg y x)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hp y) (norm_nonneg _)) (hloc y)
      _ ≤ ε / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one]
        linarith
