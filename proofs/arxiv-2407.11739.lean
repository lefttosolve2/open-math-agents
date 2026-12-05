import OMAStatements.S_arxiv_2407_11739
import Mathlib

namespace OMA.P240711739

open OMA.S_arxiv_2407_11739

noncomputable def phi (ψ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, ψ s

noncomputable def e0 (d : ℕ) : Vec d := EuclideanSpace.single 0 1

noncomputable def F (d : ℕ) (ψ : ℝ → ℝ) (y : Vec d) : ℝ := phi ψ (y 0)

theorem phi_hasDerivAt {ψ : ℝ → ℝ} (hc : Continuous ψ) (t : ℝ) :
    HasDerivAt (phi ψ) (ψ t) t := by
  unfold phi
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem F_hasFDerivAt {d : ℕ} {ψ : ℝ → ℝ} (hc : Continuous ψ) (y : Vec d) :
    HasFDerivAt (F d ψ) (ψ (y 0) • (EuclideanSpace.proj 0 : Vec d →L[ℝ] ℝ)) y := by
  have h1 : HasFDerivAt (fun z : Vec d => z 0) (EuclideanSpace.proj 0 : Vec d →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj 0 : Vec d →L[ℝ] ℝ).hasFDerivAt
  exact (phi_hasDerivAt hc (y 0)).comp_hasFDerivAt y h1

theorem F_differentiable {d : ℕ} {ψ : ℝ → ℝ} (hc : Continuous ψ) :
    Differentiable ℝ (F d ψ) := fun y => (F_hasFDerivAt hc y).differentiableAt

theorem F_gradient {d : ℕ} {ψ : ℝ → ℝ} (hc : Continuous ψ) (y : Vec d) :
    gradient (F d ψ) y = ψ (y 0) • e0 d := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := F_hasFDerivAt (d := d) hc y
  have key : InnerProductSpace.toDual ℝ (Vec d) (ψ (y 0) • e0 d) =
      ψ (y 0) • (EuclideanSpace.proj 0 : Vec d →L[ℝ] ℝ) := by
    ext z
    simp [e0, InnerProductSpace.toDual_apply_apply, inner_smul_left,
      EuclideanSpace.inner_single_left]
  rw [key]
  exact h

theorem phi_convex {ψ : ℝ → ℝ} (hc : Continuous ψ) (hm : Monotone ψ) :
    ConvexOn ℝ Set.univ (phi ψ) := by
  have hd : Differentiable ℝ (phi ψ) := fun t => (phi_hasDerivAt hc t).differentiableAt
  have hderiv : deriv (phi ψ) = ψ := funext fun t => (phi_hasDerivAt hc t).deriv
  apply Monotone.convexOn_univ_of_deriv hd
  rw [hderiv]
  exact hm

theorem F_convex {d : ℕ} {ψ : ℝ → ℝ} (hc : Continuous ψ) (hm : Monotone ψ) :
    ConvexOn ℝ Set.univ (F d ψ) := by
  have h := (phi_convex hc hm).comp_linearMap
    ((EuclideanSpace.proj 0 : Vec d →L[ℝ] ℝ).toLinearMap)
  exact h

theorem e0_norm (d : ℕ) : ‖e0 d‖ = 1 := by
  simp [e0]

theorem e0_smul_apply (d : ℕ) (t : ℝ) : (t • e0 d) 0 = t := by
  simp [e0]

theorem F_grad_lip {d : ℕ} {ψ : ℝ → ℝ} (hl : LipschitzWith 1 ψ) :
    LipschitzWith 1 (gradient (F d ψ)) := by
  have hg : gradient (F d ψ) = fun y => ψ (y 0) • e0 d :=
    funext fun y => F_gradient hl.continuous y
  rw [hg]
  apply LipschitzWith.mk_one
  intro y y'
  have h1 : dist (ψ (y 0) • e0 d) (ψ (y' 0) • e0 d) = dist (ψ (y 0)) (ψ (y' 0)) := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, e0_norm, mul_one, dist_eq_norm]
  rw [h1]
  calc dist (ψ (y 0)) (ψ (y' 0)) ≤ dist (y 0) (y' 0) := by
        simpa using hl.dist_le_mul (y 0) (y' 0)
    _ = ‖(y - y') 0‖ := by rw [dist_eq_norm]; simp
    _ ≤ ‖y - y'‖ := PiLp.norm_apply_le (y - y') 0
    _ = dist y y' := (dist_eq_norm _ _).symm

theorem phi_zero (ψ : ℝ → ℝ) : phi ψ 0 = 0 := by
  unfold phi
  exact intervalIntegral.integral_same

theorem phi_nonneg {ψ : ℝ → ℝ} (hm : Monotone ψ) (h0 : ψ 0 = 0) (t : ℝ) : 0 ≤ phi ψ t := by
  unfold phi
  rcases le_total 0 t with ht | ht
  · apply intervalIntegral.integral_nonneg ht
    intro u hu
    have := hm hu.1
    rw [h0] at this
    exact this
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg ht
    intro u hu
    have := hm hu.2
    rw [h0] at this
    linarith

theorem step_eq {d : ℕ} {ψ : ℝ → ℝ} (hc : Continuous ψ) (h t : ℝ) :
    (t • e0 d) - h • gradient (F d ψ) (t • e0 d) = (t - h * ψ t) • e0 d := by
  rw [F_gradient hc, e0_smul_apply, smul_smul, sub_smul]

theorem iter_eq {d : ℕ} {ψ : ℝ → ℝ} (hc : Continuous ψ) (h : ℝ) (n : ℕ) (T : ℕ → ℝ)
    (hT0 : T 0 = 1) (hT : ∀ k, k < n → T (k + 1) = T k - h * ψ (T k)) :
    ∀ k, k ≤ n →
      (fun y : Vec d => y - h • gradient (F d ψ) y)^[k] (e0 d) = T k • e0 d := by
  intro k
  induction k with
  | zero => intro _; simp [hT0]
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), step_eq hc, hT k (by omega)]

theorem construct {d : ℕ} {ψ : ℝ → ℝ} (hl : LipschitzWith 1 ψ) (hm : Monotone ψ)
    (h0 : ψ 0 = 0) (n : ℕ) (h c : ℝ) (T : ℕ → ℝ) (hT0 : T 0 = 1)
    (hT : ∀ k, k < n → T (k + 1) = T k - h * ψ (T k)) (hval : c ≤ phi ψ (T n)) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      c ≤ f (iterate f h x n) - f minimizer := by
  have hc : Continuous ψ := hl.continuous
  have hF0 : F d ψ 0 = 0 := by
    unfold F
    simp [phi_zero]
  refine ⟨F d ψ, e0 d, 0, F_differentiable hc, F_convex hc hm, F_grad_lip hl, ?_, ?_, ?_⟩
  · intro y
    rw [hF0]
    exact phi_nonneg hm h0 _
  · rw [sub_zero, e0_norm]
  · rw [hF0, sub_zero]
    unfold iterate
    rw [iter_eq hc h n T hT0 hT n le_rfl]
    unfold F
    rw [e0_smul_apply]
    exact hval

theorem phi_id (t : ℝ) : phi id t = t ^ 2 / 2 := by
  unfold phi
  simp [integral_id]

theorem phi_clamp {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    phi (fun s => max (-δ) (min δ s)) t = δ ^ 2 / 2 + δ * (t - δ) := by
  unfold phi
  have hc : Continuous (fun s : ℝ => max (-δ) (min δ s)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 δ)
    (hc.intervalIntegrable δ t)]
  have h1 : ∫ s in (0:ℝ)..δ, max (-δ) (min δ s) = ∫ s in (0:ℝ)..δ, s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hδ.le] at hs
    simp only
    rw [min_eq_right hs.2, max_eq_right (by linarith [hs.1])]
  have h2 : ∫ s in δ..t, max (-δ) (min δ s) = ∫ s in δ..t, δ := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    simp only
    rw [min_eq_left hs.1, max_eq_right (by linarith)]
  rw [h1, h2, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem caseA (d n : ℕ) (α h : ℝ) (hα : 1 ≤ α)
    (hEq : (1 - α) ^ (2 * n) / 2 = 1 / (2 * (2 * (n : ℝ) * α + 1)))
    (hh : h ≤ 0 ∨ α ≤ h) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ f (iterate f h x n) - f minimizer := by
  apply construct (ψ := id) LipschitzWith.id monotone_id rfl n h _ (fun k => (1 - h) ^ k)
    (by simp) (by intro k _; simp only [id, pow_succ]; ring)
  rw [phi_id]
  rcases hh with hh | hh
  · have h1 : (1:ℝ) ≤ (1 - h) ^ n := one_le_pow₀ (by linarith)
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : (1:ℝ) ≤ 2 * (n:ℝ) * α + 1 := by nlinarith
    have h3 : 1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  · rw [← hEq]
    have h1 : (1 - α) ^ (2 * n) = ((1 - α) ^ 2) ^ n := pow_mul _ _ _
    have h2 : ((1 - h) ^ n) ^ 2 = ((1 - h) ^ 2) ^ n := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h1, h2]
    have h3 : (1 - α) ^ 2 ≤ (1 - h) ^ 2 := by nlinarith
    have h4 := pow_le_pow_left₀ (sq_nonneg (1 - α)) h3 n
    linarith

theorem caseB (d n : ℕ) (α h : ℝ) (h0 : 0 < h) (hh : h ≤ α) :
    ∃ (f : Vec d → ℝ) (x minimizer : Vec d),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 (gradient f) ∧
      (∀ y, f minimizer ≤ f y) ∧ ‖x - minimizer‖ ≤ 1 ∧
      1 / (2 * (2 * (n : ℝ) * α + 1)) ≤ f (iterate f h x n) - f minimizer := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < 2 * (n:ℝ) * h + 1 := by positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (2 * (n:ℝ) * h + 1) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ * (2 * (n:ℝ) * h + 1) = 1 := by rw [hδdef]; field_simp
  have hl : LipschitzWith 1 (fun s : ℝ => max (-δ) (min δ s)) :=
    (LipschitzWith.id.const_min δ).const_max (-δ)
  have hm : Monotone (fun s : ℝ => max (-δ) (min δ s)) :=
    fun a b hab => max_le_max le_rfl (min_le_min le_rfl hab)
  have hz : (fun s : ℝ => max (-δ) (min δ s)) 0 = 0 := by
    simp only
    rw [min_eq_right hδ.le, max_eq_right (by linarith)]
  apply construct hl hm hz n h _ (fun k => 1 - (k:ℝ) * h * δ) (by simp)
  · intro k hk
    have hkn : (k:ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hp : 0 ≤ δ * h * (2 * (n:ℝ) - k) :=
      mul_nonneg (mul_pos hδ h0).le (by linarith)
    have hle : δ ≤ 1 - (k:ℝ) * h * δ := by nlinarith
    show 1 - ((k + 1 : ℕ) : ℝ) * h * δ =
      (1 - (k:ℝ) * h * δ) - h * max (-δ) (min δ (1 - (k:ℝ) * h * δ))
    rw [min_eq_left hle, max_eq_right (by linarith)]
    push_cast
    ring
  · have hp : 0 ≤ δ * h * (n:ℝ) := mul_nonneg (mul_pos hδ h0).le hn
    have hle : δ ≤ 1 - (n:ℝ) * h * δ := by nlinarith
    rw [phi_clamp hδ hle]
    have hv : δ ^ 2 / 2 + δ * (1 - (n:ℝ) * h * δ - δ) = 1 / (2 * (2 * (n:ℝ) * h + 1)) := by
      rw [hδdef]
      field_simp
      ring
    rw [hv]
    apply one_div_le_one_div_of_le (by positivity)
    have := mul_le_mul_of_nonneg_left hh hn
    linarith

end OMA.P240711739

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_11739.main := by
  intro d n α h hα hEq
  rcases le_or_gt h 0 with h0 | h0
  · exact OMA.P240711739.caseA d n α h hα hEq (Or.inl h0)
  · rcases le_or_gt α h with h1 | h1
    · exact OMA.P240711739.caseA d n α h hα hEq (Or.inr h1)
    · exact OMA.P240711739.caseB d n α h h0 h1.le
