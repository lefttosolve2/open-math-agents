import OMAStatements.S_mo_270246
import Mathlib
open OMA.S_mo_270246 Set Filter
open scoped Topology ContDiff
private lemma zerojet {u : ℝ → ℝ} {x : ℝ} (h : u =ᶠ[𝓝 x] fun _ => 0) : jet u x = jet (fun _ => 0) x := by
  funext i; exact h.iteratedDeriv_eq i

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270246.main) := by
  intro H
  obtain ⟨N,r,hr,F,hpos,hD⟩ := H 0 (fun v => v 0) (contDiff_apply ℝ ℝ 0)
  let b : ContDiffBump (0 : ℝ) := ⟨r/8,r/4,by positivity,by linarith⟩
  let I := Icc (-(r/2)) (r/2)
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have bound (i : ℕ) : ∃ C : ℝ, ∀ x ∈ I, ‖iteratedDeriv i (b : ℝ → ℝ) x‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn (hb.continuous_iteratedDeriv i ENat.LEInfty.out).continuousOn
  choose C hC using bound
  let M := ∑ i ∈ Finset.range N, |C i|
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let a := r/(M+1)
  have ha : 0 < a := div_pos hr (by linarith)
  let u := fun t => a * b t
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul hb
  have hin (x) (hx : x ∈ I) : inside N r x (jet u x) := by
    obtain ⟨hl,hh⟩ := hx
    refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
    intro i hi
    have hi' : |C i| ≤ M := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_range.mpr hi)
    have Hm := hC i x ⟨hl,hh⟩
    rw [Real.norm_eq_abs] at Hm
    change |iteratedDeriv i (fun t => a * b t) x| < r
    rw [iteratedDeriv_const_mul _ (hb.contDiffAt.of_le ENat.LEInfty.out), abs_mul, abs_of_pos ha]
    calc
      _ ≤ a * M := mul_le_mul_of_nonneg_left (Hm.trans ((le_abs_self _).trans hi')) ha.le
      _ < a * (M+1) := by nlinarith
      _ = r := div_mul_cancel₀ _ (by linarith)
  let f := fun t => F t (jet u t)
  have hd (x) (hx : x ∈ I) : HasDerivAt f (u x * f x) x := by simpa [f,jet] using hD u hu x (hin x hx)
  have hmono : MonotoneOn f I := monotoneOn_of_deriv_nonneg (convex_Icc ..) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) (by intro x hx; rw [(hd _ (interior_subset hx)).deriv]; exact mul_nonneg (mul_nonneg ha.le b.nonneg) (hpos _ _ (hin _ (interior_subset hx))).le)
  let z := fun _ : ℝ => (0 : ℝ)
  have hz (x) (hx : x ∈ I) : inside N r x (jet z x) := by
    refine ⟨(hin _ hx).1,?_⟩; intro i _; simpa [jet,z,iteratedDeriv_const] using hr
  let g := fun t => F t (jet z t)
  have hg (x) (hx : x ∈ I) : HasDerivAt g 0 x := by simpa [g,z,jet] using hD z contDiff_const x (hz x hx)
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope g (show -(r/2) < r/2 by linarith) (fun x hx => (hg x hx).continuousAt.continuousWithinAt) (fun x hx => (hg x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
  rw [(hg _ (Ioo_subset_Icc_self hc)).deriv] at he
  have eqend : g (r/2) = g (-(r/2)) := by field_simp at he; linarith
  have off (x : ℝ) (hx : r/4 < |x|) : f x = g x := by
    apply congrArg (F x); apply zerojet
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    have hy' : y ∉ Function.support (b : ℝ → ℝ) := by rw [b.support_eq,Metric.mem_ball,Real.dist_eq,sub_zero]; exact not_lt.mpr hy.le
    simp [u,Function.notMem_support.mp hy']
  rw [← off _ (by rw [abs_of_pos (by positivity)]; linarith), ← off _ (by rw [abs_neg,abs_of_pos (by positivity)]; linarith)] at eqend
  have localconst : f =ᶠ[𝓝 0] fun _ => f (-(r/2)) := by
    filter_upwards [Ioo_mem_nhds (show -(r/2)<0 by linarith) (show 0<r/2 by linarith)] with x hx
    apply le_antisymm
    · rw [← eqend]; exact hmono (Ioo_subset_Icc_self hx) ⟨by linarith,le_rfl⟩ hx.2.le
    · exact hmono ⟨le_rfl,by linarith⟩ (Ioo_subset_Icc_self hx) hx.1.le
  have h0 : (0:ℝ) ∈ I := ⟨by linarith,by linarith⟩
  have hn := (hd 0 h0).deriv
  rw [localconst.deriv_eq,deriv_const] at hn
  have hp := hpos _ _ (hin 0 h0)
  have bone : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  exact (mul_pos (show 0 < u 0 by simpa [u,bone] using ha) hp).ne hn
