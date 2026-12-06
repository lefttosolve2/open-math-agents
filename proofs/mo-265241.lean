import OMAStatements.S_mo_265241

namespace OMA.S_mo_265241_Proof

open Set OMA.S_mo_265241

private lemma rotation_isBiholomorphism {n : ℕ} {G : Set (Space n)} {z : Space n}
    (hrot : ∀ a : ℂ, ‖a‖ = 1 → MapsTo (rotation z a) G G)
    {a : ℂ} (ha : ‖a‖ = 1) : IsBiholomorphism G (rotation z a) := by
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at ha
    norm_num at ha
  have hainv : ‖a⁻¹‖ = 1 := by simp [ha]
  have hdiff : ∀ c : ℂ, DifferentiableOn ℂ (rotation z c) G := fun c =>
    ((differentiable_const z).add
      (differentiable_const c |>.smul (differentiable_id.sub (differentiable_const z)))).differentiableOn
  refine ⟨hrot a ha, hdiff a, rotation z a⁻¹, hrot a⁻¹ hainv, hdiff a⁻¹, ?_, ?_⟩
  · intro x _
    simp [OMA.S_mo_265241.rotation, smul_smul, inv_mul_cancel₀ ha0]
  · intro x _
    simp [OMA.S_mo_265241.rotation, smul_smul, mul_inv_cancel₀ ha0]

private lemma rotation_fix {n : ℕ} (z : Space n) (a : ℂ) :
    OMA.S_mo_265241.rotation z a z = z := by
  simp [OMA.S_mo_265241.rotation]

end OMA.S_mo_265241_Proof

/-- Proof of `OMA.S_mo_265241.main`: circle rotations around `z` are biholomorphisms
fixing `z`, so `f (z + w • (x - z)) = f x` on `‖w‖ = 1`; for `x` in a ball around `z` inside `G`,
the maximum modulus / frontier identity theorem on the unit disk gives `f x = f z`, and the
identity principle on the preconnected open domain `G` yields `f x = f z` on all of `G`. -/
theorem OMA.solution : type_of% @OMA.S_mo_265241.main := by
  intro n G z hG_open hG_conn _ hz _ hrot f hf_ana hf_inv
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hG_open z hz
  have hf_diff : DifferentiableOn ℂ f G := hf_ana.differentiableOn
  have hlocal : ∀ x ∈ Metric.ball z r, f x = f z := by
    intro x hx
    have hdist : dist x z < r := Metric.mem_ball.mp hx
    let φ : ℂ → OMA.S_mo_265241.Space n := fun w => z + w • (x - z)
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const z).add
        ((differentiable_id : Differentiable ℂ (fun w : ℂ => w)).smul (differentiable_const (x - z)))
    have hφ_maps : Set.MapsTo φ (Metric.closedBall (0 : ℂ) 1) G := by
      intro w hw
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm]
      have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hxz : ‖x - z‖ < r := by simpa [dist_eq_norm] using hdist
      calc
        ‖φ w - z‖ = ‖w • (x - z)‖ := by simp [φ]
        _ = ‖w‖ * ‖x - z‖ := norm_smul _ _
        _ ≤ 1 * ‖x - z‖ := mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
        _ < r := by linarith
    let g : ℂ → ℂ := f ∘ φ
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) 1) :=
      hf_diff.comp hφ_diff.differentiableOn hφ_maps
    have hg_cl : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) 1) :=
      ⟨hg_diff.mono Metric.ball_subset_closedBall,
        hg_diff.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have hconst_cl : DiffContOnCl ℂ (fun _ : ℂ => f x) (Metric.ball (0 : ℂ) 1) :=
      differentiableOn_const (f x) |>.diffContOnCl
    have hfrontier : Set.EqOn g (fun _ : ℂ => f x) (frontier (Metric.ball (0 : ℂ) 1)) := by
      intro w hw
      have hw_sph : w ∈ Metric.sphere (0 : ℂ) 1 := Metric.frontier_ball_subset_sphere hw
      have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
      have hxG : x ∈ G := hr_sub hx
      have hbih := OMA.S_mo_265241_Proof.rotation_isBiholomorphism hrot hw_norm
      have hfix := OMA.S_mo_265241_Proof.rotation_fix z w
      exact hf_inv (OMA.S_mo_265241.rotation z w) hbih hfix x hxG
    have heq_ball : Set.EqOn g (fun _ : ℂ => f x) (Metric.ball (0 : ℂ) 1) :=
      Complex.eqOn_of_eqOn_frontier Metric.isBounded_ball hg_cl hconst_cl hfrontier
    have h0 := heq_ball (Metric.mem_ball_self zero_lt_one)
    simpa [g, φ] using h0.symm
  have hev : f =ᶠ[nhds z] (fun _ => f z) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds z hr_pos) hlocal
  exact hf_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hG_conn hz hev
