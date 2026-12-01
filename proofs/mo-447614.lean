import OMAStatements.S_mo_447614
import Mathlib

open Set Filter Topology
noncomputable section
private def D (t : ℝ) (u w : ℂ) := 2*(1-w)+(t:ℂ)*(1+w)*(1-u)
private def G (t : ℝ) (u w : ℂ) := 1-2*(1-w)*(1-u)/D t u w
private lemma posC (u : ℂ) (hu : ‖u‖ ≤ 1) : 0 ≤ ((1+u)/(1-u)).re := by
  rw [Complex.div_re, ← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have h := Complex.sq_norm u
  simp [Complex.normSq_apply] at h ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1+‖u‖ by positivity)]
private lemma good (t : ℝ) (ht : 0<t) (u w : ℂ) (hu : ‖u‖<1) (hw : ‖w‖≤1) : D t u w ≠ 0 ∧ ‖G t u w‖ ≤ 1 := by
  have U : 1-u ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hu)
  by_cases W : 1-w = 0
  · have := sub_eq_zero.mp W; subst w; simp [D,G, U,ht.ne']
  let v := (1+u)/(1-u)+(t:ℂ)*((1+w)/(1-w))
  have hv : 0 ≤ v.re := by simpa [v,Complex.add_re,Complex.mul_re] using add_nonneg (posC u hu.le) (mul_nonneg ht.le (posC w hw))
  have V : v+1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have eqD : D t u w = (v+1)*(1-u)*(1-w) := by dsimp [D,v]; field_simp; ring
  refine ⟨eqD ▸ mul_ne_zero (mul_ne_zero V U) W, ?_⟩
  have eqG : G t u w = (v-1)/(v+1) := by rw [G,eqD]; field_simp; ring
  rw [eqG,norm_div,div_le_one (norm_pos_iff.mpr V)]
  have a := Complex.sq_norm (v-1); have b := Complex.sq_norm (v+1)
  simp [Complex.normSq_apply] at a b
  nlinarith [norm_nonneg (v+1),norm_nonneg (v-1)]

private lemma cG {X : Type*} [TopologicalSpace X] {x : X} {t : X → ℝ} {u w : X → ℂ} (ht : ContinuousAt t x) (hu : ContinuousAt u x) (hw : ContinuousAt w x) (hd : D (t x) (u x) (w x) ≠ 0) : ContinuousAt (fun y => G (t y) (u y) (w y)) x := by unfold G; unfold D at *; fun_prop (disch := assumption)
private lemma aG {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X} {t : ℝ} {u w : X → ℂ} (hu : AnalyticAt ℂ u x) (hw : AnalyticAt ℂ w x) (hd : D t (u x) (w x) ≠ 0) : AnalyticAt ℂ (fun y => G t (u y) (w y)) x := by unfold G; unfold D at *; fun_prop (disch := assumption)

theorem OMA.solution : type_of% @OMA.S_mo_447614.main := by
  intro n f hf hb K hK hsub ε hε
  let E := EuclideanSpace ℂ (Fin (n+2))
  let w := EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin (n+2)) 0
  let u := fun (t : ℝ) (z : E) => ((1-t:ℝ):ℂ)*f (((1-t:ℝ):ℂ) • z)
  let g := fun (t : ℝ) (z : E) => G t (u t z) (w z)
  have hw (z : E) : ‖w z‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
  have happ : {p : ℝ × E | ‖g p.1 p.2 - f p.2‖ < ε} ∈ 𝓝 (0:ℝ) ×ˢ 𝓝ˢ K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro z hz
    rw [← nhds_prod_eq]
    have hfz := (hf z (hsub hz)).continuousAt
    have hW : 1-w z ≠ 0 := sub_ne_zero.mpr (by intro h; have h1 := hw z; rw [← h] at h1; have h2 := hsub hz; simp [Metric.mem_ball] at h1 h2; linarith)
    have hc' : ContinuousAt (fun p : ℝ × E => f (((1-p.1:ℝ):ℂ) • p.2)) (0,z) := by
      apply ContinuousAt.comp (g := f) (by simpa using hfz); fun_prop
    have hcu : ContinuousAt (fun p : ℝ × E => u p.1 p.2) (0,z) := ContinuousAt.mul (by fun_prop) hc'
    have hc := cG (x := ((0:ℝ),z)) (t := Prod.fst) continuousAt_fst hcu (w.continuous.continuousAt.comp continuousAt_snd) (by simp [D,hW])
    apply (hc.sub (hfz.comp continuousAt_snd)).norm.eventually_lt continuousAt_const
    change ‖g 0 z - f z‖ < ε
    have heq : g 0 z = f z := by simp [g,G,D,u]; field_simp; ring
    simpa [heq] using hε
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp happ
  obtain ⟨t,htA,ht,ht1⟩ := Filter.nonempty_of_mem (Filter.inter_mem (nhdsWithin_le_nhds hA) (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)))
  have hr : ‖((1-t:ℝ):ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le)]; linarith
  have hin (z : E) (hz : z ∈ Metric.closedBall 0 1) : ((1-t:ℝ):ℂ) • z ∈ Metric.ball 0 1 := by simpa [Metric.mem_ball,norm_smul] using mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hr (by simpa [Metric.mem_closedBall] using hz : ‖z‖ ≤ 1)
  have hu (z : E) (hz : z ∈ Metric.closedBall 0 1) : ‖u t z‖ < 1 := by change ‖_ * _‖ < 1; rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hr (hb _ (hin z hz))
  have H (z : E) (hz : z ∈ Metric.closedBall 0 1) := good t ht (u t z) (w z) (hu z hz) ((hw z).trans (by simpa [Metric.mem_closedBall] using hz))
  have ha : AnalyticOnNhd ℂ (g t) (Metric.closedBall 0 1) := by
    intro z hz
    apply aG _ (w.analyticAt z) (H z hz).1
    have hs : AnalyticAt ℂ (fun y : E => ((1-t:ℝ):ℂ) • y) z := by fun_prop
    exact analyticAt_const.mul ((hf _ (hin z hz)).comp hs)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn (f := fderiv ℂ (g t)) (fun z hz => ((ha z hz).contDiffAt.continuousAt_fderiv (n := 1) (by decide)).continuousWithinAt)
  refine ⟨g t, C.toNNReal,ha.mono Metric.ball_subset_closedBall,Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun z hz => (ha z hz).differentiableAt) (fun z hz => ?_) (convex_closedBall _ _),fun z hz => (H z hz).2,?_,fun z hz => hAB (a := (t,z)) ⟨htA, subset_of_mem_nhdsSet hB hz⟩⟩
  · exact_mod_cast (hC z hz).trans (Real.le_coe_toNNReal C)
  · simp [g,G,w]
