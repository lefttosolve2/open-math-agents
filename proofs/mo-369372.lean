import OMAStatements.S_mo_369372
import Mathlib.Analysis.Fourier.PoissonSummation

open Filter Topology Asymptotics ContinuousMap
open scoped Real

private theorem period_one {g : ℝ → ℝ} (hg : Continuous g) {p : ℝ} (hp : 1 < p)
    (hdecay : g =O[cocompact ℝ] fun x : ℝ => |x| ^ (-p)) :
    Continuous (fun x : ℝ => ∑' n : ℤ, g (x + n)) := by
  let G : C(ℝ, ℝ) := ⟨g, hg⟩
  have hsum : Summable (fun n : ℤ => G.comp (ContinuousMap.addRight (n : ℝ))) :=
    summable_of_locally_summable_norm (fun K =>
      summable_of_isBigO (Real.summable_abs_int_rpow hp)
        ((isBigO_norm_restrict_cocompact G (by linarith) hdecay K).comp_tendsto
          Int.tendsto_coe_cofinite))
  convert (∑' n : ℤ, G.comp (ContinuousMap.addRight (n : ℝ))).continuous using 1
  funext x
  exact ContinuousMap.tsum_apply hsum x

theorem OMA.solution : type_of% @OMA.S_mo_369372.main := by
  intro T hT f hf p hp C hbound
  have hTp : 0 < T ^ p := Real.rpow_pos_of_pos hT p
  let g (x : ℝ) := f (T * x)
  have hg : Continuous g := hf.comp (continuous_const.mul continuous_id)
  have hzero : ∀ᶠ x : ℝ in cocompact ℝ, x ≠ 0 := by
    simpa using (isCompact_singleton : IsCompact ({0} : Set ℝ)).compl_mem_cocompact
  have hdecay : g =O[cocompact ℝ] fun x : ℝ => |x| ^ (-p) := by
    apply Asymptotics.IsBigO.of_bound (C / T ^ p)
    filter_upwards [hzero] with x hx
    have hxp : 0 < |x| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hx) p
    have hnorm : ‖(|x| ^ (-p) : ℝ)‖ = (|x| ^ p)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.rpow_neg (abs_nonneg _)]
    rw [hnorm, Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ hxp, le_div_iff₀ hTp]
    have hh := hbound (T * x)
    rw [abs_mul, abs_of_pos hT, Real.mul_rpow hT.le (abs_nonneg _)] at hh
    simpa [g, mul_comm, mul_left_comm, mul_assoc] using hh
  have hcont := (period_one hg hp hdecay).comp (continuous_id.div_const T)
  convert hcont using 1
  funext t
  change (∑' n : ℤ, f (t - n * T)) = ∑' n : ℤ, g (t / T + n)
  calc
    (∑' n : ℤ, f (t - n * T)) = ∑' n : ℤ, f (t - (-n : ℤ) * T) :=
      ((Equiv.neg ℤ).tsum_eq (fun n : ℤ => f (t - n * T))).symm
    _ = ∑' n : ℤ, g (t / T + n) := by
      congr 1
      funext n
      congr 1
      push_cast
      field_simp
      ring
