import OMAStatements.S_mo_418206

open OMA.S_mo_418206 Filter
open scoped Topology InnerProductSpace

namespace HilbertNets

private abbrev E := lp (fun _ : ℕ => ℝ) 2

/- Apply the weak convergence hypothesis to the functional defined by the limit itself. -/
private theorem hilbertBound {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : σ ≤ 1)
    (h : 1-τ^2 ≤ (1-σ)^2) : NetCondition (Metric.closedBall (0:E) 1) τ σ := by
  intro I _ _ _ u x hu hw sep
  have hi : Tendsto (fun i => ⟪x,u i⟫_ℝ) atTop (𝓝 (‖x‖^2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using hw (innerSL ℝ x)
  have hh : 2*‖x‖^2 ≤ 1+‖x‖^2-τ^2 := by
    apply le_of_tendsto (hi.const_mul 2)
    apply Filter.Eventually.of_forall
    intro i
    have hb : ‖u i‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hu i
    have h1 := sq_le_sq₀ (norm_nonneg (u i)) (show (0:ℝ) ≤ 1 by norm_num) |>.mpr hb
    have h2 := (sq_le_sq₀ hτ (norm_nonneg (u i-x))).mpr (sep i)
    rw [norm_sub_sq_real,real_inner_comm x (u i)] at h2
    linarith
  exact (sq_le_sq₀ (norm_nonneg x) (sub_nonneg.mpr hσ)).mp (by linarith)

private def unitVector (n : ℕ) : E := lp.single 2 n 1

private theorem unitNorm (n : ℕ) : ‖unitVector n‖=1 := by
  rw [unitVector,lp.norm_single (by norm_num)]
  norm_num

private theorem weakZero (φ : E →L[ℝ] ℝ) :
    Tendsto (fun n => φ (unitVector n)) atTop (𝓝 (φ 0)) := by
  let y := (InnerProductSpace.toDual ℝ E).symm φ
  have hs : Summable (fun n => (y n)^2) := by
    simpa only [Real.inner_apply, ←sq] using lp.summable_inner (𝕜:=ℝ) y y
  have hn : Tendsto (fun n => y n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hs.tendsto_atTop_zero
  have eval (n : ℕ) : φ (unitVector n) = y n := by
    rw [←InnerProductSpace.toDual_symm_apply]
    change ⟪y,lp.single 2 n (1:ℝ)⟫_ℝ = _
    simp [lp.inner_single_right]
  simpa only [eval,map_zero] using hn

theorem result : ¬ (type_of% @OMA.S_mo_418206.main) := by
  rintro ⟨b,a,hb,hb1,ha,model⟩
  have ha0 : 0 < a := by linarith
  obtain ⟨σ,hs0,hs1⟩ := exists_between (inv_lt_one_of_one_lt₀ ha)
  have hs : 0<σ := (inv_pos.mpr ha0).trans hs0
  have has : 1 < a*σ := by
    have h := mul_lt_mul_of_pos_left hs0 ha0
    simpa [ha0.ne'] using h
  let τ := 1 - (1-σ)^2/2
  have hd : 0 < 1-σ := sub_pos.mpr hs1
  have ht : 0 < τ := by dsimp only [τ]; nlinarith [mul_pos hs hd]
  have ht1 : τ < 1 := by dsimp only [τ]; nlinarith [sq_pos_of_pos hd]
  have hnorm : 1-τ^2 ≤ (1-σ)^2 := by
    dsimp only [τ]
    nlinarith [sq_nonneg ((1-σ)^2)]
  let K := Metric.closedBall (0:E) 1
  have hull : closure (convexHull ℝ K) = K := by
    rw [(convex_closedBall (0:E) 1).convexHull_eq,Metric.isClosed_closedBall.closure_eq]
  have rhs := (model E K (by rfl) hull τ σ ht ht1 hs hs1).mp (hilbertBound ht.le hs1.le hnorm)
  have bnd := rhs ℕ unitVector 0 (fun n => by simp [K,Metric.mem_closedBall,unitNorm]) weakZero
    (fun n => by rw [sub_zero,unitNorm]; exact (mul_lt_one_of_nonneg_of_lt_one_left hb.le hb1 ht1.le).le)
  rw [norm_zero] at bnd
  linarith

end HilbertNets

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206.main) := HilbertNets.result
