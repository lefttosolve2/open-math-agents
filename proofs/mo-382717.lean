import OMAStatements.S_mo_382717
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Forward Euler convergence near the true orbit. A uniform local Lipschitz
estimate is needed only in a tube around that orbit. This allows the polar
field to have its singularity elsewhere. The consistency estimate comes
from uniform continuity of the velocity, without a global derivative bound.
-/

open OMA.S_mo_382717 Set Filter Metric Topology
noncomputable section
namespace Duffing382717

/-- Compactness makes the radius and Lipschitz bound uniform across the orbit. -/
lemma localControl (F : State → State) (K : Set State) (h : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 F x) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ x ∈ K, ∀ y,
      ‖y - x‖ < r → ‖F y - F x‖ ≤ C * ‖y - x‖ := by
  refine h.induction_on (p := fun s => ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
    ∀ x ∈ s, ∀ y, ‖y - x‖ < r → ‖F y - F x‖ ≤ C * ‖y - x‖) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, one_pos, one_pos, fun _ hx => (notMem_empty _ hx).elim⟩
  · rintro s t hst ⟨C, r, hc, hr, hv⟩
    exact ⟨C, r, hc, hr, fun x hx => hv x (hst hx)⟩
  · rintro s t ⟨C, r, hc, hr, hv⟩ ⟨D, q, hd, hq, hw⟩
    refine ⟨max C D, min r q, hc.trans_le (le_max_left _ _), lt_min hr hq, ?_⟩
    rintro x (hx | hx) y hy
    · exact (hv x hx y (lt_of_lt_of_le hy (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hw x hx y (lt_of_lt_of_le hy (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro x hx
    obtain ⟨C, s, hs, hL⟩ := (hf x hx).exists_lipschitzOnWith
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨ball x (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hr)),
      (C : ℝ) + 1, r / 2, by positivity, half_pos hr, ?_⟩
    intro u hu v hv
    rw [mem_ball] at hu
    rw [← dist_eq_norm_sub] at hv
    have hu' : u ∈ s := hb (mem_ball.mpr (hu.trans (half_lt_self hr)))
    have hv' : v ∈ s := hb (mem_ball.mpr ((dist_triangle v u x).trans_lt (by linarith)))
    exact (hL.norm_sub_le hv' hu').trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- A single step starting on the solution has defect at most ηh whenever
the velocity varies by at most η over that step. -/
lemma consistency (F : State → State) (z : ℝ → State) {s h η : ℝ} (hh : 0 ≤ h)
    (hz : ∀ t ∈ Icc s (s+h), HasDerivAt z (F (z t)) t)
    (hb : ∀ t ∈ Ico s (s+h), ‖F (z t) - F (z s)‖ ≤ η) :
    ‖step F h (z s) - z (s+h)‖ ≤ η * h := by
  let g := fun t : ℝ => z t - (t - s) • F (z s)
  have hg : ∀ t ∈ Icc s (s+h),
      HasDerivWithinAt g (F (z t) - F (z s)) (Icc s (s+h)) t := by
    intro t ht
    have h1 := ((hasDerivAt_id' t).sub_const s).smul_const (F (z s))
    rw [one_smul] at h1
    exact ((hz t ht).sub h1).hasDerivWithinAt
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' hg hb (s+h)
    ⟨le_add_of_nonneg_right hh, le_rfl⟩
  simp only [g, add_sub_cancel_left, sub_self, zero_smul, sub_zero] at h2
  rw [norm_sub_rev, step, add_comm (z s), ← sub_sub]
  exact h2

lemma stability (F : State → State) (x y : State) {C h : ℝ} (hh : 0 ≤ h)
    (hl : ‖F y - F x‖ ≤ C * ‖y - x‖) :
    ‖step F h y - step F h x‖ ≤ Real.exp (C * h) * ‖y - x‖ := by
  rw [step, step, add_sub_add_comm, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
  calc
    _ ≤ ‖y-x‖ + h * (C * ‖y-x‖) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hh)
    _ = (C*h+1) * ‖y-x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)

def budget (C η t : ℝ) := Real.exp (C * t) * (η * t)

lemma budget_mono {C η s t : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hs : 0 ≤ s) (hst : s ≤ t) : budget C η s ≤ budget C η t :=
  mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hC.le))
    (mul_le_mul_of_nonneg_left hst hη.le) (mul_nonneg hη.le hs) (Real.exp_pos _).le

lemma budget_step {C η s h : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hs : 0 ≤ s) (hh : 0 ≤ h) :
    Real.exp (C*h) * budget C η s + η*h ≤ budget C η (s+h) := by
  have h1 := Real.one_le_exp (mul_nonneg hC.le (add_nonneg hs hh))
  have h2 := le_mul_of_one_le_left (mul_nonneg hη.le hh) h1
  refine (add_le_add le_rfl h2).trans_eq ?_
  unfold budget
  rw [mul_add C s h, Real.exp_add]
  ring

/-- Bootstrap the error bound. It keeps the numerical solution in the tube
where the local Lipschitz estimate applies, even for a singular field. -/
lemma accumulated (F : State → State) (z : ℝ → State) {T C r η h : ℝ}
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F (z t)) t)
    (hC : 0 < C) (hη : 0 < η) (hh : 0 ≤ h) (hsmall : budget C η T < r)
    (hl : ∀ t ∈ Icc 0 T, ∀ y, ‖y - z t‖ < r → ‖F y - F (z t)‖ ≤ C * ‖y - z t‖)
    (hv : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist t s ≤ h → ‖F (z t) - F (z s)‖ ≤ η)
    (k : ℕ) (hk : (k : ℝ) * h ≤ T) :
    ‖(step F h)^[k] (z 0) - z (k * h)‖ ≤ budget C η (k * h) := by
  induction k with
  | zero => simp [budget]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hk ⊢
    let s : ℝ := k * h
    have hs : 0 ≤ s := by unfold s; positivity
    have hsT : s ≤ T := (le_add_of_nonneg_right hh).trans hk
    have hsub : Icc s (s+h) ⊆ Icc 0 T := Icc_subset_Icc hs hk
    have hb := consistency F z (s := s) (η := η) hh (fun t ht => hz t (hsub ht)) (by
      intro t ht
      apply hv s ⟨hs, hsT⟩ t (hsub (Ico_subset_Icc_self ht))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact sub_le_iff_le_add'.mpr ht.2.le)
    let y := (step F h)^[k] (z 0)
    have hi : ‖y - z s‖ ≤ budget C η s := ih hsT
    have hnear := hi.trans_lt ((budget_mono hC hη hs hsT).trans_lt hsmall)
    have hstep := stability F (z s) y hh (hl s ⟨hs, hsT⟩ y hnear)
    rw [Function.iterate_succ_apply']
    have tri := dist_triangle (step F h y) (step F h (z s)) (z (s+h))
    simp only [dist_eq_norm_sub] at tri
    exact tri.trans
      ((add_le_add (hstep.trans (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le)) hb).trans
        (budget_step hC hη hs hh))

lemma euler_limit (F : State → State) (z : ℝ → State) (T : ℝ) (hT : 0 ≤ T)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F (z t)) t)
    (hf : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 F (z t)) :
    Tendsto (fun n => approx F (z 0) T n) atTop (𝓝 (z T)) := by
  have hc : ContinuousOn z (Icc 0 T) :=
    fun t ht => (hz t ht).continuousAt.continuousWithinAt
  obtain ⟨C, r, hC, hr, hl⟩ := localControl F _ (isCompact_Icc.image_of_continuousOn hc)
    (by rintro _ ⟨t, ht, rfl⟩; exact hf t ht)
  have hu : UniformContinuousOn (fun t => F (z t)) (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (fun t ht => ((hf t ht).continuousAt.comp (hz t ht).continuousAt).continuousWithinAt)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let η := min r ε / (Real.exp (C*T) * (T+1))
  have hη : 0 < η := by unfold η; positivity
  have hbudget : budget C η T < min r ε := by
    calc
      _ < Real.exp (C*T) * (η * (T+1)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith) hη) (Real.exp_pos _)
      _ = min r ε := by
        have ha := (Real.exp_pos (C*T)).ne'
        have htp : (T+1) ≠ 0 := by positivity
        unfold η
        field_simp
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  have hh : Tendsto (fun n : ℕ => T / ((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  apply (hh.eventually (gt_mem_nhds hδ)).mono
  intro n hn
  let h : ℝ := T / ((n : ℝ)+1)
  have h0 : 0 ≤ h := by unfold h; positivity
  have htime : ((n+1 : ℕ) : ℝ) * h = T := by
    rw [Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel₀ T (by positivity)
  have hbound := accumulated F z hz hC hη h0 (hbudget.trans_le (min_le_left _ _))
    (fun t ht => hl (z t) (mem_image_of_mem z ht))
    (fun s hs t ht hts => by
      rw [← dist_eq_norm_sub]
      exact (hd t ht s hs (hts.trans_lt hn)).le)
    (n+1) htime.le
  rw [htime] at hbound
  rw [dist_eq_norm_sub]
  exact hbound.trans_lt (hbudget.trans_le (min_le_right _ _))

lemma duffing_smooth (ω γ β f Ω : ℝ) (u : State) :
    ContDiffAt ℝ 1 (duffing ω γ β f Ω) u := by
  have h : ContDiffAt ℝ 1 (fun x : State => x) u := contDiffAt_id
  apply contDiffAt_const.prodMk
  apply h.snd.snd.prodMk
  exact (((contDiffAt_const.mul (contDiffAt_const.mul h.fst).cos).sub
    (contDiffAt_const.mul h.snd.fst)).sub (contDiffAt_const.mul h.snd.snd)).sub
      (contDiffAt_const.mul (h.snd.fst.pow 3))

lemma polar_smooth (ω₀ γ β f Ω : ℝ) (u : State) (hw : ω₀ ≠ 0) (ha : u.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (polar ω₀ γ β f Ω) u := by
  have h : ContDiffAt ℝ 1 (fun x : State => x) u := contDiffAt_id
  have hd : ContDiffAt ℝ 1 (fun x : State => f / (2 * ω₀ * x.2.1)) u :=
    contDiffAt_const.div (contDiffAt_const.mul h.snd.fst)
      (mul_ne_zero (mul_ne_zero (by norm_num) hw) ha)
  apply contDiffAt_const.prodMk
  apply ContDiffAt.prodMk
  · exact (contDiffAt_const.mul h.snd.fst).add (contDiffAt_const.mul h.snd.snd.sin)
  · exact (contDiffAt_const.add ((contDiffAt_const.mul (h.snd.fst.pow 2)).div_const _)).sub
      (hd.mul h.snd.snd.cos)

end Duffing382717
open Duffing382717

theorem OMA.solution : type_of% @OMA.S_mo_382717.main := by
  intro ω ω₀ γ β f Ω T hT
  constructor
  · intro x v h
    have ht := euler_limit (duffing ω γ β f Ω) (fun t => (t, x t, v t)) T hT
      (fun t h' => (hasDerivAt_id' t).prodMk ((h t h').1.prodMk (h t h').2))
      (fun _ _ => duffing_smooth _ _ _ _ _ _)
    exact (continuous_snd.tendsto _).comp ht
  · intro hw a ψ h
    have ht := euler_limit (polar ω₀ γ β f Ω) (fun t => (t, a t, ψ t)) T hT
      (fun t h' => (hasDerivAt_id' t).prodMk ((h t h').2.1.prodMk (h t h').2.2))
      (fun t h' => polar_smooth _ _ _ _ _ _ hw (h t h').1)
    have hm : Continuous (motion Ω T) :=
      continuous_snd.fst.mul (Real.continuous_cos.comp (continuous_const.sub continuous_snd.snd))
    exact (hm.tendsto _).comp ht
