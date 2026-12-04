import OMAStatements.S_mo_73015

namespace OMA.P_mo_73015

open OMA.S_mo_73015 MeasureTheory

private lemma taylor_bound_pt {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (m x M : ℝ)
    (hM : ∀ t ∈ Set.uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  by_cases hmx_eq : m = x
  · subst hmx_eq
    simp [quadraticTaylor]
  have hud : UniqueDiffOn ℝ (Set.uIcc m x) := uniqueDiffOn_Icc (by
    rcases lt_or_gt_of_ne hmx_eq with h | h <;> simp [h, h.le])
  have hdiff2 : DifferentiableOn ℝ (iteratedDerivWithin 2 g (Set.uIcc m x)) (Set.uIoo m x) := by
    refine (hg.differentiable_iteratedDeriv 2 (by norm_cast)).differentiableOn.congr fun t ht => ?_
    exact iteratedDerivWithin_eq_iteratedDeriv hud (hg.contDiffAt.of_le (by norm_cast))
      (Set.Ioo_subset_Icc_self ht)
  obtain ⟨c, hc, hrem⟩ := taylor_mean_remainder_lagrange (f := g) (x := x) (x₀ := m) (n := 2)
    hmx_eq (hg.of_le (by norm_cast)).contDiffOn hdiff2
  have hEq : taylorWithinEval g 2 (Set.uIcc m x) m x = quadraticTaylor g m x := by
    unfold quadraticTaylor
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hm : m ∈ Set.uIcc m x := Set.left_mem_uIcc
    have h0 : iteratedDerivWithin 0 g (Set.uIcc m x) m = g m := by
      simp [iteratedDerivWithin_zero]
    have h1 : iteratedDerivWithin 1 g (Set.uIcc m x) m = deriv g m := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud (hg.contDiffAt.of_le (by norm_cast)) hm,
        iteratedDeriv_one]
    have h2 : iteratedDerivWithin 2 g (Set.uIcc m x) m = iteratedDeriv 2 g m :=
      iteratedDerivWithin_eq_iteratedDeriv hud (hg.contDiffAt.of_le (by norm_cast)) hm
    rw [h0, h1, h2]
    simp [Nat.factorial]
    ring
  have hc_mem : c ∈ Set.uIcc m x := Set.Ioo_subset_Icc_self hc
  have hd3 : iteratedDerivWithin 3 g (Set.uIcc m x) c = iteratedDeriv 3 g c :=
    iteratedDerivWithin_eq_iteratedDeriv hud (hg.contDiffAt.of_le (by norm_cast)) hc_mem
  rw [hEq, hd3] at hrem
  have hfact : ((Nat.factorial (2 + 1) : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hrem, hfact, abs_div, abs_mul, abs_pow, show |(6 : ℝ)| = 6 by norm_num]
  have hMc : |iteratedDeriv 3 g c| ≤ M := hM c hc_mem
  have hpow : 0 ≤ |x - m| ^ 3 := by positivity
  nlinarith

theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ), MemLp X 3 μ → ∀ (g : ℝ → ℝ), ContDiff ℝ ⊤ g → ∀ M : ℝ,
    (∀ᵐ ω ∂μ, ∀ t ∈ Set.uIcc (∫ z, X z ∂μ) (X ω), |iteratedDeriv 3 g t| ≤ M) →
    let m := ∫ z, X z ∂μ
    |(∫ ω, g (X ω) ∂μ) - (∫ ω, quadraticTaylor g m (X ω) ∂μ)| ≤
      M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ := by
  intro Ω _ μ _ X hX3 g hg M hM
  dsimp only
  let m : ℝ := ∫ z, X z ∂μ
  have hX1 : MemLp X 1 μ := hX3.mono_exponent (by norm_num)
  have hX2 : MemLp X 2 μ := hX3.mono_exponent (by norm_num)
  have hXm3 : MemLp (fun ω => X ω - m) 3 μ := hX3.sub (memLp_const m)
  have hint_abs3 : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    have h1 := hXm3.integrable_norm_rpow (by norm_num : (3 : ENNReal) ≠ 0) (by norm_num)
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using h1
  have hint_qt : Integrable (fun ω => quadraticTaylor g m (X ω)) μ := by
    unfold quadraticTaylor
    have hint1 : Integrable (fun ω => X ω - m) μ := (hX1.sub (memLp_const m)).integrable le_rfl
    have hint2 : Integrable (fun ω => (X ω - m) ^ 2) μ := by
      have h := (hX2.sub (memLp_const m)).integrable_sq
      simpa using h
    exact ((integrable_const (g m)).add (hint1.const_mul (deriv g m))).add
      (hint2.const_mul (iteratedDeriv 2 g m / 2))
  have hae_bd : ∀ᵐ ω ∂μ, |g (X ω) - quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 := by
    filter_upwards [hM] with ω hω
    exact taylor_bound_pt hg m (X ω) M hω
  have hint_diff : Integrable (fun ω => g (X ω) - quadraticTaylor g m (X ω)) μ := by
    refine Integrable.mono' (hint_abs3.const_mul (M / 6)) ?_ ?_
    · have hmeas_g : AEStronglyMeasurable (fun ω => g (X ω)) μ :=
        hg.continuous.comp_aestronglyMeasurable hX3.aestronglyMeasurable
      exact hmeas_g.sub hint_qt.aestronglyMeasurable
    · filter_upwards [hae_bd] with ω hω
      simpa [Real.norm_eq_abs] using hω
  have hint_g : Integrable (fun ω => g (X ω)) μ :=
    (hint_diff.add hint_qt).congr (Filter.Eventually.of_forall fun ω => by simp)
  rw [← integral_sub hint_g hint_qt]
  calc |∫ ω, (g (X ω) - quadraticTaylor g m (X ω)) ∂μ|
      ≤ ∫ ω, |g (X ω) - quadraticTaylor g m (X ω)| ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω => g (X ω) - quadraticTaylor g m (X ω))
    _ ≤ ∫ ω, (M / 6 * |X ω - m| ^ 3) ∂μ :=
        integral_mono_ae hint_diff.abs (hint_abs3.const_mul (M / 6)) hae_bd
    _ = M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ := integral_const_mul _ _

end OMA.P_mo_73015

theorem OMA.solution : type_of% @OMA.S_mo_73015.main := @OMA.P_mo_73015.solution
