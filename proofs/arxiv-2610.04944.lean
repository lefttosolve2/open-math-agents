import OMAStatements.S_arxiv_2610_04944
import Mathlib

theorem OMA.X2610.fcont : Continuous (fun u : ℝ => u ^ 2 * (u - 1) / (1 + u ^ 2)) := by
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x; positivity

theorem OMA.X2610.hpd (t : ℝ) : HasDerivAt OMA.S_arxiv_2610_04944.potential
    (120 * (t ^ 2 * (t - 1) / (1 + t ^ 2))) t := by
  have := (OMA.X2610.fcont.integral_hasStrictDerivAt 1 t).hasDerivAt
  exact this.const_mul 120

theorem OMA.X2610.dP : deriv OMA.S_arxiv_2610_04944.potential =
    fun t => 120 * (t ^ 2 * (t - 1) / (1 + t ^ 2)) := by
  funext t; exact (OMA.X2610.hpd t).deriv

theorem OMA.X2610.hdd (t : ℝ) : HasDerivAt (fun t : ℝ => 120 * (t ^ 2 * (t - 1) / (1 + t ^ 2)))
    (120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)) t := by
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have hn : HasDerivAt (fun x : ℝ => x ^ 2 * (x - 1)) (2 * t * (t - 1) + t ^ 2) t :=
    ((hasDerivAt_pow 2 t).mul ((hasDerivAt_id' t).sub_const 1)).congr_deriv (by norm_num <;> ring)
  have hd : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t :=
    ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num <;> ring)
  refine ((hn.div hd h1).const_mul 120).congr_deriv ?_
  field_simp
  ring

theorem OMA.X2610.p0 : OMA.S_arxiv_2610_04944.potential 0 ≤ 10 := by
  show 120 * ∫ u : ℝ in (1:ℝ)..0, u ^ 2 * (u - 1) / (1 + u ^ 2) ≤ 10
  rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  have hle : ∫ u : ℝ in (0:ℝ)..1, -(u ^ 2 * (u - 1) / (1 + u ^ 2)) ≤
      ∫ u : ℝ in (0:ℝ)..1, (u ^ 2 - u ^ 3) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (OMA.X2610.fcont.neg).intervalIntegrable _ _
    · exact (by fun_prop : Continuous (fun u : ℝ => u ^ 2 - u ^ 3)).intervalIntegrable _ _
    · intro u hu
      have hu1 : u ≤ 1 := hu.2
      have hpos : 0 < 1 + u ^ 2 := by positivity
      have : u ^ 2 * (u - 1) ≤ u ^ 2 * (u - 1) / (1 + u ^ 2) := by
        rw [le_div_iff₀ hpos]
        have : u ^ 4 * (u - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        nlinarith
      nlinarith
  have hval : ∫ u : ℝ in (0:ℝ)..1, (u ^ 2 - u ^ 3) = 1 / 12 := by
    rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable _ _)
      ((continuous_pow 3).intervalIntegrable _ _), integral_pow, integral_pow]
    norm_num
  linarith

theorem OMA.X2610.pnn (t : ℝ) : 0 ≤ OMA.S_arxiv_2610_04944.potential t := by
  show 0 ≤ 120 * ∫ u : ℝ in (1:ℝ)..t, u ^ 2 * (u - 1) / (1 + u ^ 2)
  rcases le_total 1 t with h | h
  · have : 0 ≤ ∫ u : ℝ in (1:ℝ)..t, u ^ 2 * (u - 1) / (1 + u ^ 2) := by
      apply intervalIntegral.integral_nonneg h
      intro u hu
      have : 1 ≤ u := hu.1
      apply div_nonneg _ (by positivity)
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    have : 0 ≤ ∫ u : ℝ in t..1, -(u ^ 2 * (u - 1) / (1 + u ^ 2)) := by
      apply intervalIntegral.integral_nonneg h
      intro u hu
      have : u ≤ 1 := hu.2
      rw [← neg_div]
      apply div_nonneg _ (by positivity)
      have : u ^ 2 * (u - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    linarith

theorem OMA.X2610.bd (t : ℝ) : |120 * (1 - (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2)| ≤ 360 := by
  have hpos : 0 < (1 + t ^ 2) ^ 2 := by positivity
  have a1 : (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg (t - 1), sq_nonneg (t ^ 2), sq_nonneg t]
  have a2 : -2 ≤ (1 - t ^ 2 + 2 * t) / (1 + t ^ 2) ^ 2 := by
    rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg (t + 1), sq_nonneg (t ^ 2), sq_nonneg t]
  rw [abs_le]; constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04944.main := by
  refine ⟨?_, OMA.X2610.p0, ?_, ?_, fun t => ⟨OMA.X2610.pnn t, OMA.X2610.hpd t, ?_, ?_⟩⟩
  · show 120 * ∫ u : ℝ in (1:ℝ)..1, u ^ 2 * (u - 1) / (1 + u ^ 2) = 0
    simp
  · rw [OMA.X2610.dP]; norm_num
  · rw [OMA.X2610.dP]; norm_num
  · rw [OMA.X2610.dP]; exact OMA.X2610.hdd t
  · rw [OMA.X2610.dP, (OMA.X2610.hdd t).deriv]; exact OMA.X2610.bd t
