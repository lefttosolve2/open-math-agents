import OMAReductions.R_mo_405919_R1
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
For `s = sqrt k`, the two profiles are `sech (s t)` and `tanh (s t)` with
`t = x + y + 1`. Both are bounded on an entire coordinate line. The analytic
identity theorem excludes any local polynomial representation on that line.
-/

namespace Mo405919Analytic

open OMA.S_mo_405919 Set Filter
open scoped Topology

private noncomputable def A (s t : ℝ) : ℝ := 1 / Real.cosh (s * t)
private noncomputable def B (s t : ℝ) : ℝ := Real.sinh (s * t) / Real.cosh (s * t)
private noncomputable def coordinate (z : Point) : ℝ := z.1 + z.2 + 1
private noncomputable def α (s : ℝ) (z : Point) : ℝ := A s (coordinate z)
private noncomputable def β (s : ℝ) (z : Point) : ℝ := B s (coordinate z)

private theorem A_pos (s t : ℝ) : 0 < A s t :=
  div_pos zero_lt_one (Real.cosh_pos _)

private theorem B_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 < B s t :=
  div_pos (Real.sinh_pos_iff.mpr (mul_pos hs ht)) (Real.cosh_pos _)

private theorem A_deriv (s t : ℝ) : HasDerivAt (A s) (-s * A s t * B s t) t := by
  have linear : HasDerivAt (fun x : ℝ => s * x) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have hc := (Real.hasDerivAt_cosh (s * t)).comp t linear
  have hd : HasDerivAt (A s)
      ((0 * Real.cosh (s * t) - 1 * (Real.sinh (s * t) * s)) / Real.cosh (s * t)^2) t :=
    (hasDerivAt_const t (1 : ℝ)).fun_div hc (Real.cosh_pos (s * t)).ne'
  have he : (0 * Real.cosh (s * t) - 1 * (Real.sinh (s * t) * s)) / Real.cosh (s * t)^2 =
      -s * A s t * B s t := by
    unfold A B
    field_simp [(Real.cosh_pos (s * t)).ne']
    ring
  exact he ▸ hd

private theorem B_deriv (s t : ℝ) : HasDerivAt (B s) (s * (A s t)^2) t := by
  have linear : HasDerivAt (fun x : ℝ => s * x) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have hc := (Real.hasDerivAt_cosh (s * t)).comp t linear
  have hh := (Real.hasDerivAt_sinh (s * t)).comp t linear
  have hd : HasDerivAt (B s)
      (((Real.cosh (s * t) * s) * Real.cosh (s * t) -
        Real.sinh (s * t) * (Real.sinh (s * t) * s)) / Real.cosh (s * t)^2) t :=
    hh.fun_div hc (Real.cosh_pos (s * t)).ne'
  have he : ((Real.cosh (s * t) * s) * Real.cosh (s * t) -
      Real.sinh (s * t) * (Real.sinh (s * t) * s)) / Real.cosh (s * t)^2 = s * (A s t)^2 := by
    unfold A
    field_simp [(Real.cosh_pos (s * t)).ne']
    nlinarith [congrArg (s * ·) (Real.cosh_sq_sub_sinh_sq (s * t))]
  exact he ▸ hd

private theorem coordinate_x (x y : ℝ) :
    HasDerivAt (fun u : ℝ => coordinate (u, y)) 1 x :=
  ((hasDerivAt_id x).add_const y).add_const 1

private theorem coordinate_y (x y : ℝ) :
    HasDerivAt (fun u : ℝ => coordinate (x, u)) 1 y := by
  simpa only [coordinate, id, add_comm x] using ((hasDerivAt_id y).add_const x).add_const 1

private theorem A_x (s : ℝ) (z : Point) :
    HasDerivAt (fun u : ℝ => α s (u, z.2)) (-s * α s z * β s z) z.1 := by
  simpa only [α, β, mul_one, Function.comp_def] using
    (A_deriv s (coordinate z)).comp z.1 (coordinate_x z.1 z.2)

private theorem A_y (s : ℝ) (z : Point) :
    HasDerivAt (fun u : ℝ => α s (z.1, u)) (-s * α s z * β s z) z.2 := by
  simpa only [α, β, mul_one, Function.comp_def] using
    (A_deriv s (coordinate z)).comp z.2 (coordinate_y z.1 z.2)

private theorem B_x (s : ℝ) (z : Point) :
    HasDerivAt (fun u : ℝ => β s (u, z.2)) (s * (α s z)^2) z.1 := by
  simpa only [α, β, mul_one, Function.comp_def] using
    (B_deriv s (coordinate z)).comp z.1 (coordinate_x z.1 z.2)

private theorem A_analytic (s t : ℝ) : AnalyticAt ℝ (A s) t := by
  have hl : AnalyticAt ℝ (fun x : ℝ => s * x) t := analyticAt_const.mul analyticAt_id
  exact analyticAt_const.div (Real.analyticAt_cosh.comp hl) (Real.cosh_pos _).ne'

private theorem B_analytic (s t : ℝ) : AnalyticAt ℝ (B s) t := by
  have hl : AnalyticAt ℝ (fun x : ℝ => s * x) t := analyticAt_const.mul analyticAt_id
  exact (Real.analyticAt_sinh.comp hl).div (Real.analyticAt_cosh.comp hl) (Real.cosh_pos _).ne'

private theorem α_analytic (s : ℝ) (z : Point) : AnalyticAt ℝ (α s) z := by
  have h : AnalyticAt ℝ coordinate z := (analyticAt_fst.add analyticAt_snd).add analyticAt_const
  exact (A_analytic s (coordinate z)).comp h

private theorem β_analytic (s : ℝ) (z : Point) : AnalyticAt ℝ (β s) z := by
  have h : AnalyticAt ℝ coordinate z := (analyticAt_fst.add analyticAt_snd).add analyticAt_const
  exact (B_analytic s (coordinate z)).comp h

private theorem noPolyOfSlice {f : Point → ℝ} {h : ℝ} (hh : 0 < h)
    (ha : AnalyticOnNhd ℝ (fun x : ℝ => f (x, 0)) univ)
    (hb : ∀ x : ℝ, |f (x, 0)| ≤ 1) (hne : f (0, 0) ≠ f (-1, 0)) :
    NonPolynomialOn f (square h) := by
  rintro ⟨p, hp⟩
  let v : Fin 2 → Polynomial ℝ := ![Polynomial.X, 0]
  let q : Polynomial ℝ := p.eval₂ Polynomial.C v
  have heval (x : ℝ) : q.eval x = MvPolynomial.eval ![x, 0] p := by
    change (Polynomial.evalRingHom x) (p.eval₂ Polynomial.C v) = _
    rw [MvPolynomial.hom_eval₂]
    change p.eval₂ ((Polynomial.evalRingHom x).comp Polynomial.C) _ =
      p.eval₂ (RingHom.id ℝ) _
    congr 1
    · ext a
      simp
    · funext i
      fin_cases i <;> simp [v]
  have hz : (0 : ℝ) ∈ axisInterval h := ⟨by linarith, hh⟩
  have hn : axisInterval h ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds hz
  have he : (fun x : ℝ => f (x, 0)) =ᶠ[𝓝 (0 : ℝ)] (fun x => q.eval x) := by
    filter_upwards [hn] with x hx
    exact (hp (x, 0) ⟨hx, hz⟩).trans (heval x).symm
  have hq : AnalyticOnNhd ℝ (fun x => q.eval x) univ :=
    AnalyticOnNhd.eval_polynomial q
  have eq := ha.eq_of_eventuallyEq hq he
  have hd : q.degree ≤ 0 := by
    by_contra! hpos
    have ht := (Polynomial.abs_tendsto_atTop_iff (P := q)).2 hpos
    obtain ⟨x, hx⟩ := ((tendsto_atTop.1 ht) 2).exists
    have hm := hb x
    rw [congrFun eq x] at hm
    linarith
  have consteq := Polynomial.eq_C_of_degree_le_zero hd
  apply hne
  rw [congrFun eq 0, congrFun eq (-1), consteq]
  simp

private theorem analytic_solution : OMA.R_mo_405919_R1.H2 := by
  intro k hk
  let s := Real.sqrt k
  have hs : 0 < s := Real.sqrt_pos.2 hk
  have hsq : s ^ 2 = k := Real.sq_sqrt hk.le
  have ha : AnalyticOnNhd ℝ (α s) (square (1 / 4)) := fun z _ => α_analytic s z
  have hb : AnalyticOnNhd ℝ (β s) (square (1 / 4)) := fun z _ => β_analytic s z
  refine ⟨1 / 4, α s, β s, by norm_num, ⟨ha.contDiffOn_of_completeSpace,
    hb.contDiffOn_of_completeSpace, ?_⟩, ha, hb, ?_, ?_⟩
  · intro z hz
    rcases hz with ⟨hx, hy⟩
    have ht : 0 < coordinate z := by
      have hxl := hx.1
      have hyl := hy.1
      dsimp [coordinate, axisInterval] at hxl hyl ⊢
      linarith
    refine ⟨A_pos _ _, B_pos hs ht, ?_, ?_⟩
    · have hcont : Continuous fun y : ℝ => coordinate (z.1, y) := by
        unfold coordinate; fun_prop
      have hp : ∀ᶠ y in 𝓝 z.2, 0 < coordinate (z.1, y) :=
        (isOpen_lt continuous_const hcont).mem_nhds ht
      have he : (fun y : ℝ => dy (α s) (z.1, y) / β s (z.1, y)) =ᶠ[𝓝 z.2]
          (fun y : ℝ => -s * α s (z.1, y)) := by
        filter_upwards [hp] with y hy
        change deriv (fun u : ℝ => α s (z.1, u)) y / β s (z.1, y) = _
        rw [(A_y s (z.1, y)).deriv]
        exact mul_div_cancel_right₀ _ (B_pos hs hy).ne'
      change deriv (fun y : ℝ => dy (α s) (z.1, y) / β s (z.1, y)) z.2 = _
      rw [(((A_y s z).const_mul (-s)).congr_of_eventuallyEq he).deriv]
      rw [← hsq]
      ring
    · have he : (fun x : ℝ => dx (β s) (x, z.2) / α s (x, z.2)) =
          (fun x : ℝ => s * α s (x, z.2)) := by
        funext x
        change deriv (fun u : ℝ => β s (u, z.2)) x / α s (x, z.2) = _
        rw [(B_x s (x, z.2)).deriv, pow_two, ← mul_assoc]
        exact mul_div_cancel_right₀ _ (A_pos s _).ne'
      change deriv (fun x : ℝ => dx (β s) (x, z.2) / α s (x, z.2)) z.1 = _
      rw [he, ((A_x s z).const_mul s).deriv, ← hsq]
      ring
  · refine noPolyOfSlice (by norm_num) (fun x _ => ?_) (fun x => ?_) ?_
    · have hlin : AnalyticAt ℝ (fun y : ℝ => (y, (0 : ℝ))) x := analyticAt_id.prod analyticAt_const
      exact (α_analytic s (x, 0)).comp (f := fun y : ℝ => (y, (0 : ℝ))) (x := x) hlin
    · change |A s (coordinate (x, 0))| ≤ 1
      rw [abs_of_pos (A_pos s (coordinate (x, 0))), A]
      exact (div_le_one (Real.cosh_pos _)).2 (Real.one_le_cosh _)
    · have hp : A s 1 < 1 := by
        unfold A
        rw [mul_one]
        exact (div_lt_one (Real.cosh_pos _)).2 (Real.one_lt_cosh.2 hs.ne')
      simpa [α, coordinate, A] using hp.ne
  · refine noPolyOfSlice (by norm_num) (fun x _ => ?_) (fun x => ?_) ?_
    · have hlin : AnalyticAt ℝ (fun y : ℝ => (y, (0 : ℝ))) x := analyticAt_id.prod analyticAt_const
      exact (β_analytic s (x, 0)).comp (f := fun y : ℝ => (y, (0 : ℝ))) (x := x) hlin
    · let u := s * coordinate (x, 0)
      change |Real.sinh u / Real.cosh u| ≤ 1
      rw [abs_div, abs_of_pos (Real.cosh_pos u)]
      apply (div_le_one (Real.cosh_pos u)).2
      exact abs_le_of_sq_le_sq (by linarith [Real.cosh_sq_sub_sinh_sq u]) (Real.cosh_pos u).le
    · have hp := B_pos hs (show (0 : ℝ) < 1 by norm_num)
      simpa [β, coordinate, B] using hp.ne'

end Mo405919Analytic

theorem OMA.solution : OMA.R_mo_405919_R1.H2 := Mo405919Analytic.analytic_solution
