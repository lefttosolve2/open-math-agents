import OMAStatements.S_mo_391976

open Filter Set
open scoped Topology unitInterval BigOperators

namespace OMA.S_mo_391976.Proof

private noncomputable def extension (n : ℕ) (h : C(I, ℂ)) (z : ℂ) : ℂ :=
  ∑ k : Fin (n + 1),
    ((n.choose k : ℂ) * (z / 7) ^ (k : ℕ) * (1 - z / 7) ^ (n - k)) *
      h (bernstein.z k)

private theorem extension_differentiable (n : ℕ) (h : C(I, ℂ)) :
    Differentiable ℂ (extension n h) := by
  unfold extension
  fun_prop

private theorem extension_real (n : ℕ) (h : C(I, ℂ)) (x : I) :
    extension n h (↑(7 * (x : ℝ)) : ℂ) = bernsteinApproximation n h x := by
  rw [bernsteinApproximation.apply]
  unfold extension
  apply Finset.sum_congr rfl
  intro k _
  rw [bernstein_apply, Complex.real_smul]
  push_cast
  ring

private theorem extension_small (m : ℕ) (h : C(I, ℂ))
    (hh : ∀ x : I, (x : ℝ) ≤ 1 / 2 → h x = 0)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖extension (2 * m) h z‖ ≤ (32 / 49 : ℝ) ^ m * ‖h‖ := by
  let n := 2 * m
  change ‖extension n h z‖ ≤ _
  have ha : ‖z / (7 : ℂ)‖ ≤ 1 / 7 := by
    rw [norm_div]
    norm_num
    linarith
  have hb : ‖1 - z / (7 : ℂ)‖ ≤ 8 / 7 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  calc
    ‖extension n h z‖ ≤ ∑ k : Fin (n + 1),
        ‖((n.choose k : ℂ) * (z / 7) ^ (k : ℕ) * (1 - z / 7) ^ (n - k)) *
          h (bernstein.z k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k : Fin (n + 1), (n.choose k : ℝ) * ((8 / 49 : ℝ) ^ m * ‖h‖) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : (k : ℕ) ≤ m
      · have hx : (bernstein.z k : ℝ) ≤ 1 / 2 := by
          simp only [bernstein.z]
          by_cases hm : m = 0
          · simp [n, hm]
          · apply (div_le_iff₀ (by dsimp [n]; positivity)).2
            have hk' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
            dsimp [n]
            push_cast
            linarith
        rw [hh _ hx, mul_zero, norm_zero]
        positivity
      · have hk₁ : m ≤ (k : ℕ) := by omega
        have hk₂ : (k : ℕ) ≤ n := k.is_le
        have hsplit : (k : ℕ) = m + ((k : ℕ) - m) := by omega
        have hsplit' : n - (k : ℕ) = m - ((k : ℕ) - m) := by
          dsimp [n] at *
          omega
        have hexp : (k : ℕ) - m + (m - ((k : ℕ) - m)) = m := by
          dsimp [n] at *
          omega
        have hweights : (1 / 7 : ℝ) ^ (k : ℕ) * (8 / 7) ^ (n - k) ≤
            (8 / 49 : ℝ) ^ m := by
          calc
            _ = (1 / 7 : ℝ) ^ m * ((1 / 7) ^ ((k : ℕ) - m) *
                (8 / 7) ^ (m - ((k : ℕ) - m))) := by
              rw [hsplit', ← mul_assoc, ← pow_add _ m, ← hsplit]
            _ ≤ (1 / 7 : ℝ) ^ m * ((8 / 7) ^ ((k : ℕ) - m) *
                (8 / 7) ^ (m - ((k : ℕ) - m))) := by
              gcongr; norm_num
            _ = _ := by rw [← pow_add, hexp, ← mul_pow]; norm_num
        simp only [norm_mul, norm_pow, Complex.norm_natCast]
        calc
          _ ≤ (n.choose k : ℝ) * (1 / 7) ^ (k : ℕ) * (8 / 7) ^ (n - k) * ‖h‖ := by
            gcongr
            exact ContinuousMap.norm_coe_le_norm _ _
          _ = (n.choose k : ℝ) * (((1 / 7) ^ (k : ℕ) * (8 / 7) ^ (n - k)) * ‖h‖) := by
            ring
          _ ≤ _ := by gcongr
    _ = _ := by
      rw [← Finset.sum_mul]
      have hsum : (∑ k : Fin (n + 1), (n.choose k : ℝ)) = 2 ^ n := by
        exact_mod_cast (by simpa [Finset.sum_range] using Nat.sum_range_choose n :
          (∑ k : Fin (n + 1), n.choose k) = 2 ^ n)
      rw [hsum]
      dsimp [n]
      rw [pow_mul, ← mul_assoc, ← mul_pow]
      norm_num

private theorem taylor_near (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 4))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, ‖z‖ ≤ 7 / 2 → ‖g z - f z‖ < δ := by
  have hclosed : DifferentiableOn ℂ f (Metric.closedBall 0 (↑(31 / 8 : NNReal))) :=
    hf.mono (Metric.closedBall_subset_ball (by norm_num))
  have hp := hclosed.hasFPowerSeriesOnBall (by norm_num : (0 : NNReal) < 31 / 8)
  have hr : ((15 / 4 : NNReal) : ENNReal) < ((31 / 8 : NNReal) : ENNReal) :=
    ENNReal.coe_lt_coe.mpr (by norm_num)
  have hu := hp.tendstoUniformlyOn hr
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hu δ hδ).exists
  refine ⟨(cauchyPowerSeries f 0 ↑(31 / 8 : NNReal)).partialSum j, ?_, ?_⟩
  · let p := cauchyPowerSeries f 0 ↑(31 / 8 : NNReal)
    change Differentiable ℂ (p.partialSum j)
    unfold FormalMultilinearSeries.partialSum
    apply Differentiable.fun_sum
    intro k _
    have he (z : ℂ) : p k (fun _ => z) = z ^ k * p k (fun _ => 1) := by
      simpa only [smul_eq_mul, mul_one, Fin.prod_const] using
        (p k).map_smul_univ (fun _ => z) (fun _ => 1)
    rw [funext he]
    exact (differentiable_id.pow k).mul_const _
  · intro z hz
    have hz' : z ∈ Metric.ball (0 : ℂ) (↑(15 / 4 : NNReal)) :=
      mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num))
    simpa [dist_eq_norm, norm_sub_rev] using hj z hz'

end OMA.S_mo_391976.Proof

open OMA.S_mo_391976.Proof

theorem OMA.solution : type_of% @OMA.S_mo_391976.main := by
  intro f hf hd ε hε
  obtain ⟨g, hg, hnear⟩ := taylor_near f hd (show 0 < ε / 4 by positivity)
  let H : C(I, ℂ) :=
    ⟨fun x => (f (↑(7 * max (x : ℝ) (1 / 2 : ℝ)) : ℂ) -
      g (↑(7 * max (x : ℝ) (1 / 2 : ℝ)) : ℂ)) -
      (f (7 / 2) - g (7 / 2)), by
        have := hg.continuous
        fun_prop⟩
  have Hzero (x : I) (hx : (x : ℝ) ≤ 1 / 2) : H x = 0 := by
    change f _ - g _ - _ = _
    rw [max_eq_right hx]
    push_cast
    norm_num
  have hnorm :
      ∀ᶠ m : ℕ in atTop, (32 / 49 : ℝ) ^ m * ‖H‖ < ε / 4 := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 32 / 49)
      (by norm_num : (32 / 49 : ℝ) < 1)).mul_const ‖H‖
    exact ht.eventually_lt_const (by simpa using (show 0 < ε / 4 by positivity))
  have hunif : ∀ᶠ m : ℕ in atTop, ‖bernsteinApproximation (2 * m) H - H‖ < ε / 4 := by
    have hmul : Tendsto (fun m : ℕ => 2 * m) atTop atTop := by
      refine tendsto_atTop_mono (fun m => ?_) tendsto_id
      change m ≤ 2 * m
      omega
    have he := (Metric.tendsto_nhds.mp ((bernsteinApproximation_uniform H).comp hmul))
      (ε / 4) (by positivity)
    simpa only [Function.comp_apply, dist_eq_norm] using he
  obtain ⟨m, hm, hma⟩ := (hnorm.and hunif).exists
  refine ⟨fun z => g z + extension (2 * m) H z, hg.add (extension_differentiable _ _), ?_⟩
  intro z hz
  rcases hz with hz | ⟨x, hx, rfl⟩
  · have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1 := hnear z (by linarith)
    have h2 := (extension_small m H Hzero hz'.le).trans_lt hm
    calc
      _ = ‖(g z - f z) + extension (2 * m) H z‖ := by ring_nf
      _ ≤ ‖g z - f z‖ + ‖extension (2 * m) H z‖ := norm_add_le _ _
      _ < ε := by linarith
  · let t : I := ⟨x / 7, by constructor <;> linarith [hx.1, hx.2]⟩
    have ht : (7 * (t : ℝ)) = x := by dsimp [t]; ring
    have ha : ‖extension (2 * m) H (x : ℂ) - H t‖ < ε / 4 := by
      rw [← ht, extension_real]
      exact (ContinuousMap.norm_coe_le_norm (bernsteinApproximation (2 * m) H - H) t).trans_lt hma
    have hb : ‖g (x : ℂ) + H t - f (x : ℂ)‖ < ε / 4 := by
      by_cases hxt : (t : ℝ) ≤ 1 / 2
      · rw [Hzero t hxt, add_zero]
        apply hnear
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
        change x / 7 ≤ 1 / 2 at hxt
        linarith
      · have he : H t = (f (x : ℂ) - g (x : ℂ)) - (f (7 / 2) - g (7 / 2)) := by
          change f _ - g _ - _ = _
          rw [max_eq_left (le_of_not_ge hxt), ht]
        rw [he]
        convert hnear (7 / 2) (by norm_num) using 2; ring
    calc
      _ = ‖(g (x : ℂ) + H t - f (x : ℂ)) + (extension (2 * m) H (x : ℂ) - H t)‖ := by
        ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith
