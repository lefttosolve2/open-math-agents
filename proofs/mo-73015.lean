import OMAStatements.S_mo_73015
import Mathlib

open MeasureTheory

theorem OMA.aux_taylor (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (m x M : ℝ)
    (h : ∀ t ∈ Set.uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - OMA.S_mo_73015.quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  rcases eq_or_ne m x with rfl | hne
  · simp [OMA.S_mo_73015.quadraticTaylor]
  · have hu : UniqueDiffOn ℝ (Set.uIcc m x) := uniqueDiffOn_uIcc hne
    have hm : m ∈ Set.uIcc m x := Set.left_mem_uIcc
    obtain ⟨x', hx', e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne
      (hg.of_le le_top).contDiffOn
    have hk : ∀ k : ℕ, iteratedDerivWithin k g (Set.uIcc m x) m = iteratedDeriv k g m :=
      fun k => iteratedDerivWithin_eq_iteratedDeriv hu (hg.of_le le_top).contDiffAt hm
    have hT : taylorWithinEval g 2 (Set.uIcc m x) m x =
        OMA.S_mo_73015.quadraticTaylor g m x := by
      rw [taylor_within_apply]
      simp only [hk]
      simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
        OMA.S_mo_73015.quadraticTaylor, Nat.factorial]
      ring
    have e' : g x - OMA.S_mo_73015.quadraticTaylor g m x =
        iteratedDeriv 3 g x' * (x - m) ^ 3 / 6 := by
      rw [← hT, e]
      norm_num [Nat.factorial]
    have hb : |iteratedDeriv 3 g x'| ≤ M := h x' (Set.uIoo_subset_uIcc_self hx')
    rw [e', abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have := mul_le_mul_of_nonneg_right hb (pow_nonneg (abs_nonneg (x - m)) 3)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM
  intro m
  have hgc : Continuous g := hg.continuous
  have hTc : Continuous (fun x => OMA.S_mo_73015.quadraticTaylor g m x) := by
    unfold OMA.S_mo_73015.quadraticTaylor
    fun_prop
  have hXm : AEStronglyMeasurable X μ := hX.aestronglyMeasurable
  have hX1 : Integrable X μ := hX.integrable (by norm_num)
  have hXs : MemLp (fun ω => X ω - m) 3 μ := hX.sub (memLp_const m)
  have hX2 : MemLp (fun ω => X ω - m) 2 μ := hXs.mono_exponent (by norm_num)
  have hX3 : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    have h3 : MemLp (fun ω => X ω - m) ((3 : ℕ) : ENNReal) μ := by exact_mod_cast hXs
    exact h3.integrable_norm_pow (by norm_num)
  have hTi : Integrable (fun ω => OMA.S_mo_73015.quadraticTaylor g m (X ω)) μ := by
    unfold OMA.S_mo_73015.quadraticTaylor
    exact ((integrable_const (g m)).add ((hX1.sub (integrable_const m)).const_mul
      (deriv g m))).add (hX2.integrable_sq.const_mul (iteratedDeriv 2 g m / 2))
  have hpt : ∀ᵐ ω ∂μ, ‖g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)‖ ≤
      M / 6 * |X ω - m| ^ 3 := by
    filter_upwards [hM] with ω hω
    exact OMA.aux_taylor g hg m (X ω) M hω
  have hdm : AEStronglyMeasurable
      (fun ω => g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)) μ :=
    (hgc.comp_aestronglyMeasurable hXm).sub (hTc.comp_aestronglyMeasurable hXm)
  have hdi : Integrable (fun ω => g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)) μ :=
    (hX3.const_mul (M / 6)).mono' hdm hpt
  have hgi : Integrable (fun ω => g (X ω)) μ :=
    (hdi.add hTi).congr (Filter.Eventually.of_forall (fun ω => by simp))
  calc |(∫ ω, g (X ω) ∂μ) - ∫ ω, OMA.S_mo_73015.quadraticTaylor g m (X ω) ∂μ|
      = ‖∫ ω, (g (X ω) - OMA.S_mo_73015.quadraticTaylor g m (X ω)) ∂μ‖ := by
        rw [integral_sub hgi hTi, Real.norm_eq_abs]
    _ ≤ ∫ ω, M / 6 * |X ω - m| ^ 3 ∂μ := norm_integral_le_of_norm_le (hX3.const_mul _) hpt
    _ = M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ := integral_const_mul _ _
