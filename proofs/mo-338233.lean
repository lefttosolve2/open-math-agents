import OMAStatements.S_mo_338233
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Topology Set OMA.S_mo_338233

theorem OMA.solution : type_of% @OMA.S_mo_338233.main := by
  intro X _ μ _
  constructor
  · intro T hT hconv f
    have hd : Dense (Lp.simpleFunc ℝ 1 μ : Set (Lp ℝ 1 μ)) :=
      Lp.simpleFunc.dense (by simp)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ := ε / (3 * (1 + ‖mean μ‖))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨g, hgf, hg⟩ := Metric.dense_iff.mp hd f δ hδ
    let s : Lp.simpleFunc ℝ 1 μ := ⟨g, hg⟩
    have hg2 : MemLp (g : X → ℝ) 2 μ := by
      apply (memLp_congr_ae (Lp.simpleFunc.toSimpleFunc_eq_toFun s)).mp
      exact (Lp.simpleFunc.toSimpleFunc s).memLp_of_finite_measure_preimage 2
        (fun _ _ => measure_lt_top _ _)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv g hg2) (ε / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hgδ : ‖g - f‖ < δ  := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hgf
    have hfgδ : ‖f - g‖ < δ := by rwa [norm_sub_rev]
    have hTfg : ‖T n f - T n g‖ ≤ ‖f - g‖ := by
      rw [← map_sub]
      exact ((T n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hT n))
    have hPgf : ‖mean μ g - mean μ f‖ ≤ ‖mean μ‖ * ‖g - f‖ := by
      rw [← map_sub]
      exact (mean μ).le_opNorm _
    have hmiddle : ‖T n g - mean μ g‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN n hn
    have hbudget : (1 + ‖mean μ‖) * δ = ε / 3 := by
      apply (eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)).mpr
      dsimp [δ]
      field_simp
    rw [dist_eq_norm]
    calc
      _ ≤ dist (T n f) (T n g) + dist (T n g) (mean μ g) +
          dist (mean μ g) (mean μ f) := by
        rw [← dist_eq_norm]
        exact dist_triangle4 _ _ _ _
      _ < δ + ε / 3 + ‖mean μ‖ * δ := by
        simp only [dist_eq_norm]
        have hlast := hPgf.trans (mul_le_mul_of_nonneg_left hgδ.le (norm_nonneg _))
        linarith
      _ < ε := by linarith
  · intro _ _ size hsize point
    classical
    let S : Set X := Set.range (fun p : Σ n, Fin (size n) => point p.1 p.2)
    have hS : S.Countable := Set.countable_range _
    let f : X → ℝ := S.indicator (fun _ => 1)
    have hf : f =ᵐ[μ] 0 := (hS.ae_notMem μ).mono fun _ hx => indicator_of_notMem hx _
    refine ⟨f, measurable_const.indicator hS.measurableSet,
      (memLp_congr_ae hf).mpr MemLp.zero, ?_, ?_⟩
    · rw [integral_congr_ae hf]
      simp
    · intro n
      have hp (j : Fin (size n)) : f (point n j) = 1 := by
        have hj : point n j ∈ S := ⟨⟨n, j⟩, rfl⟩
        exact indicator_of_mem hj _
      simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      exact div_self (Nat.cast_ne_zero.mpr (hsize n).ne')
