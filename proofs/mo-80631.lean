import OMAStatements.S_mo_80631
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_80631 Set Filter Topology

private lemma abelId {z : ℝ} {f g : ℝ → ℝ} (hf : Sol z f) (hg : Sol z g)
    (x : ℝ) : observed f g x = observed f g 0 := by
  have zero (t : ℝ) : HasDerivAt (observed f g) 0 t := by
    obtain ⟨df, ddf⟩ := hf t
    obtain ⟨dg, ddg⟩ := hg t
    have de := (((((hasDerivAt_id' t).mul (hasDerivAt_id' t))).neg).div_const 2).exp
    have h := de.mul ((df.mul ddg).sub (ddf.mul dg))
    convert h using 1 <;> first | rfl | (simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]; ring)
  exact is_const_of_deriv_eq_zero (fun t => (zero t).differentiableAt)
    (fun t => (zero t).deriv) x 0

private lemma scaleSol {z : ℝ} {f : ℝ → ℝ} (hf : Sol z f) (c : ℝ) :
    Sol z (fun x => c * f x) := by
  have df : deriv (fun x => c * f x) = fun x => c * deriv f x := by
    ext t
    exact ((hf t).1.const_mul c).deriv
  intro x
  rw [df]
  refine ⟨(hf x).1.const_mul c, ?_⟩
  convert (hf x).2.const_mul c using 1 <;> first | rfl | ring

theorem OMA.solution : type_of% @OMA.S_mo_80631.main := by
  intro A B Y unique shoot ana exit x _
  have factor (z : ℝ) (f : ℝ → ℝ) (hf : Sol z f) (h0 : f 0 = 0) :
      f = fun t => deriv f 0 * Y z t := by
    obtain ⟨hy, hy0, hy1⟩ := shoot z
    apply unique z _ _ hf (scaleSol hy _)
    · simp [h0, hy0]
    · rw [((hy 0).1.const_mul (deriv f 0)).deriv, hy1, mul_one]
  have det (z : ℝ) (hz : z < 0) : observed (A z) (B z) x * Y z 1 = 1 := by
    obtain ⟨ha, ha0, _, hb, hb0, hb1⟩ := exit z hz
    rw [abelId ha hb]
    have h := congrFun (factor z _ hb hb0) 1
    simpa [observed, ha0, hb0, hb1] using h.symm
  have identify (D : ℝ → ℝ) (hD : AnalyticOnNhd ℝ D univ)
      (hd : ∀ z, z < 0 → observed (A z) (B z) x * D z = 1) :
      D = fun z => Y z 1 := by
    apply hD.eq_of_eventuallyEq ana (z₀ := -1)
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with z hz
    have hn : observed (A z) (B z) x ≠ 0 := left_ne_zero_of_mul_eq_one (det z hz)
    exact mul_left_cancel₀ hn ((hd z hz).trans (det z hz).symm)
  refine ⟨⟨_, ⟨ana, det⟩, fun D h => identify D h.1 h.2⟩, ?_⟩
  intro D hD hd z
  rw [identify D hD hd]
  constructor
  · rintro ⟨f, hf, hf0, hf1, hn⟩
    have h := congrFun (factor z _ hf hf0) 1
    rw [hf1] at h
    rcases mul_eq_zero.mp h.symm with e | e
    · exact (hn ((factor z _ hf hf0).trans (funext fun t => by simp [e]))).elim
    · exact e
  · intro hz
    obtain ⟨hy, hy0, hy1⟩ := shoot z
    refine ⟨Y z, hy, hy0, hz, ?_⟩
    intro zero
    simp [zero] at hy1


