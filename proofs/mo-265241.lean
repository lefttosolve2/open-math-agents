import OMAStatements.S_mo_265241

open Set Metric Complex

namespace OMA.S_mo_265241

lemma rot_inv {n : ℕ} (z : Space n) (a : ℂ) (ha : a ≠ 0) (x : Space n) :
    rotation z a⁻¹ (rotation z a x) = x := by
  unfold OMA.S_mo_265241.rotation
  simp [smul_smul, inv_mul_cancel₀ ha]

lemma rot_diff {n : ℕ} (z : Space n) (a : ℂ) : Differentiable ℂ (rotation z a) := by
  unfold OMA.S_mo_265241.rotation
  fun_prop

lemma rot_biholo {n : ℕ} (G : Set (Space n)) (z : Space n)
    (hrot : ∀ a : ℂ, ‖a‖ = 1 → MapsTo (rotation z a) G G) (a : ℂ) (ha : ‖a‖ = 1) :
    IsBiholomorphism G (rotation z a) := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  refine ⟨hrot a ha, (rot_diff z a).differentiableOn, rotation z a⁻¹,
    hrot a⁻¹ (by simp [ha]), (rot_diff z a⁻¹).differentiableOn,
    fun x _ => rot_inv z a ha0 x, fun x _ => ?_⟩
  have := rot_inv z a⁻¹ (inv_ne_zero ha0) x
  simpa using this

end OMA.S_mo_265241

open OMA.S_mo_265241 in
theorem OMA.solution : type_of% @OMA.S_mo_265241.main := by
  intro n G z hG hGc _ hz _ hrot f hf hinv
  have key : ∀ a : ℂ, ‖a‖ = 1 → ∀ x ∈ G, f (rotation z a x) = f x := fun a ha =>
    hinv _ (rot_biholo G z hrot a ha) (by simp [OMA.S_mo_265241.rotation])
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG z hz
  have local_eq : ∀ x ∈ ball z ε, f x = f z := by
    intro x hx
    set g : ℂ → ℂ := fun s => f (rotation z s x) with hg
    have hmem : ∀ s ∈ closedBall (0:ℂ) 1, rotation z s x ∈ G := by
      intro s hs
      apply hball
      rw [mem_ball, dist_eq_norm]
      unfold OMA.S_mo_265241.rotation
      rw [add_sub_cancel_left, norm_smul]
      rw [mem_closedBall, dist_zero_right] at hs
      rw [mem_ball, dist_eq_norm] at hx
      calc ‖s‖ * ‖x - z‖ ≤ 1 * ‖x - z‖ := by gcongr
        _ < ε := by simpa using hx
    have hd : DifferentiableOn ℂ g (closedBall 0 1) := by
      intro s hs
      have h1 : DifferentiableAt ℂ f (rotation z s x) :=
        (hf _ (hmem s hs)).differentiableAt
      have h2 : DifferentiableAt ℂ (fun s : ℂ => rotation z s x) s := by
        unfold OMA.S_mo_265241.rotation; fun_prop
      exact (h1.comp s h2).differentiableWithinAt
    have hC := hd.circleIntegral_sub_inv_smul (c := 0) (w := 0) (R := 1) (by simp)
    have hcongr : (∮ s in C(0, 1), (s - 0)⁻¹ • g s) = ∮ s in C(0, 1), (s - 0)⁻¹ • f x := by
      apply circleIntegral.integral_congr zero_le_one
      intro s hs
      simp only
      congr 1
      rw [hg]
      exact key s (by simpa using hs) x (hball hx)
    rw [hcongr, circleIntegral.integral_smul_const, circleIntegral.integral_sub_center_inv 0 one_ne_zero] at hC
    have h0 : g 0 = f z := by simp only [hg, OMA.S_mo_265241.rotation]; simp
    rw [h0] at hC
    have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    exact smul_right_injective _ hne hC
  have hev : f =ᶠ[nhds z] (fun _ => f z) :=
    Filter.eventually_of_mem (ball_mem_nhds z hε) local_eq
  intro x hx
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hGc hz hev hx
