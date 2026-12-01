import OMAStatements.S_mo_345205
import Mathlib

namespace W161b
open Complex Metric Filter Topology

def X : Set (Fin 2 → ℂ) := {x | x 1 ≠ 0 ∨ ‖x 0‖ ≠ 1}

noncomputable def L (x y : Fin 2 → ℂ) : ℂ := (1 - x 0 * star (y 0)) ^ 2 + x 1 * star (y 1)

lemma X_open : IsOpen X := by
  have h1 : IsOpen {x : Fin 2 → ℂ | x 1 ≠ 0} := isOpen_ne_fun (continuous_apply 1) continuous_const
  have h2 : IsOpen {x : Fin 2 → ℂ | ‖x 0‖ ≠ 1} :=
    isOpen_ne_fun ((continuous_apply 0).norm) continuous_const
  exact h1.union h2

lemma seg_coord {a b z : Fin 2 → ℂ} (hz : z ∈ segment ℝ a b) (i : Fin 2) (c : ℂ)
    (ha : a i = c) (hb : b i = c) : z i = c := by
  obtain ⟨s, t, _, _, hst, rfl⟩ := hz
  simp only [Pi.add_apply, Pi.smul_apply, ha, hb, ← add_smul, hst, one_smul]

lemma X_conn : IsConnected X := by
  apply IsPathConnected.isConnected
  refine ⟨![0, 1], Or.inl (by simp), fun {y} hy => ?_⟩
  by_cases h1 : y 1 ≠ 0
  · refine JoinedIn.trans (y := ![0, y 1]) ?_ ?_
    · apply JoinedIn.of_segment_subset
      intro z hz
      right
      rw [seg_coord hz 0 0 (by simp) (by simp)]
      simp
    · apply JoinedIn.of_segment_subset
      intro z hz
      left
      rw [seg_coord hz 1 (y 1) (by simp) rfl]
      exact h1
  · rw [not_not] at h1
    have h0 : ‖y 0‖ ≠ 1 := by
      rcases hy with hy | hy
      · exact absurd h1 hy
      · exact hy
    refine JoinedIn.trans (y := ![y 0, 1]) ?_ ?_
    · apply JoinedIn.of_segment_subset
      intro z hz
      left
      rw [seg_coord hz 1 1 (by simp) (by simp)]
      simp
    · apply JoinedIn.of_segment_subset
      intro z hz
      right
      rw [seg_coord hz 0 (y 0) (by simp) rfl]
      exact h0

lemma L_self (x : Fin 2 → ℂ) :
    L x x = (((1 - normSq (x 0)) ^ 2 + normSq (x 1) : ℝ) : ℂ) := by
  simp only [L, Complex.star_def, Complex.mul_conj]
  push_cast
  ring

lemma L_pos : ∀ x ∈ X, 0 < (L x x).re := by
  intro x hx
  rw [L_self, Complex.ofReal_re]
  rcases hx with hx | hx
  · have := Complex.normSq_pos.mpr hx
    positivity
  · have h : normSq (x 0) ≠ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      intro h'
      apply hx
      have h0 := norm_nonneg (x 0)
      nlinarith
    have : 0 < (1 - normSq (x 0)) ^ 2 := by
      have h2 : 1 - normSq (x 0) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      positivity
    have := Complex.normSq_nonneg (x 1)
    linarith


lemma L_herm : ∀ x ∈ X, ∀ y ∈ X, L y x = star (L x y) := by
  intro x _ y _
  simp only [L, star_add, star_pow, star_sub, star_one, star_mul', star_star]
  ring

lemma vec2_diff {a b : ℂ → ℂ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b) :
    Differentiable ℂ (fun t => ![a t, b t]) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

lemma vec2_cont {α : Type} [TopologicalSpace α] {a b : α → ℂ} (ha : Continuous a)
    (hb : Continuous b) : Continuous (fun t => ![a t, b t]) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using ha
  · simpa using hb

lemma L_diff : ∀ y ∈ X, DifferentiableOn ℂ (fun x => L x y) X := by
  intro y _
  apply Differentiable.differentiableOn
  unfold L
  fun_prop

end W161b

open Complex Metric Filter Topology W161b in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345205.main) := by
  intro h
  obtain ⟨H, i1, i2, hc, f, hf, hne, horth⟩ := h 2 X L X_open X_conn L_pos L_herm L_diff
  have hmemX : ∀ z b : ℂ, b ≠ 0 → ![z, b] ∈ X := fun z b hb => Or.inl (by simpa using hb)
  have hmemX' : ∀ z b : ℂ, ‖z‖ ≠ 1 → ![z, b] ∈ X := fun z b hz => Or.inr (by simpa using hz)
  have fda : ∀ x ∈ X, DifferentiableAt ℂ f x := fun x hx =>
    (hf x hx).differentiableAt (X_open.mem_nhds hx)
  let u : ℂ → H := fun z => (2 * (Real.pi : ℂ) * I)⁻¹ • ∮ β in C(0, 1), (β - 0)⁻¹ • f ![z, β]
  have u_eq : ∀ z : ℂ, ‖z‖ ≠ 1 → u z = f ![z, 0] := by
    intro z hz
    have hd : Differentiable ℂ (fun β => f ![z, β]) := fun β =>
      (fda _ (hmemX' z β hz)).comp β
        ((vec2_diff (differentiable_const z) differentiable_id) β)
    exact hd.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (by simp : (0:ℂ) ∈ ball (0:ℂ) 1)
  have u_cont : Continuous u := by
    apply Continuous.const_smul
    simp only [circleIntegral, deriv_circleMap, sub_zero]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hc1 : Continuous (fun θ : ℝ => circleMap 0 1 θ) := continuous_circleMap 0 1
    have hne0 : ∀ θ, circleMap 0 1 θ ≠ 0 := fun θ => circleMap_ne_center one_ne_zero
    have hf2 : Continuous (fun p : ℂ × ℝ => f ![p.1, circleMap 0 1 p.2]) := by
      apply (hf.continuousOn).comp_continuous
        (vec2_cont continuous_fst (hc1.comp continuous_snd))
      intro p; exact hmemX _ _ (hne0 _)
    have hinv : Continuous (fun p : ℂ × ℝ => (circleMap 0 1 p.2)⁻¹) :=
      (hc1.comp continuous_snd).inv₀ (fun p => hne0 _)
    exact ((hc1.comp continuous_snd).mul continuous_const).smul (hinv.smul hf2)
  -- u vanishes on the unit circle
  have u_circ : ∀ z₀ : ℂ, ‖z₀‖ = 1 → u z₀ = 0 := by
    intro z₀ hz₀
    have hz0ne : z₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hz₀; exact zero_ne_one hz₀
    let g : ℝ → ℂ := fun t => inner ℂ (u ((t : ℂ) * z₀)) (u (z₀ / (t : ℂ)))
    have gc : ContinuousAt g 1 := by
      have h1 : ContinuousAt (fun t : ℝ => u ((t : ℂ) * z₀)) 1 :=
        (u_cont.comp (continuous_ofReal.mul continuous_const)).continuousAt
      have h2 : ContinuousAt (fun t : ℝ => u (z₀ / (t : ℂ))) 1 := by
        apply u_cont.continuousAt.comp
        apply ContinuousAt.div continuousAt_const continuous_ofReal.continuousAt
        simp
      exact h1.inner h2
    have gev : g =ᶠ[𝓝[<] (1:ℝ)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
      obtain ⟨ht0, ht1⟩ := ht
      have n1 : ‖(t : ℂ) * z₀‖ ≠ 1 := by
        rw [norm_mul, hz₀, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        exact ht1.ne
      have n2 : ‖z₀ / (t : ℂ)‖ ≠ 1 := by
        rw [norm_div, hz₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
        intro h'
        rw [div_eq_one_iff_eq ht0.ne'] at h'
        exact ht1.ne h'.symm
      show inner ℂ (u ((t : ℂ) * z₀)) (u (z₀ / (t : ℂ))) = 0
      rw [u_eq _ n1, u_eq _ n2]
      rw [horth _ (hmemX' _ _ n1) _ (hmemX' _ _ n2)]
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hn : z₀ * (starRingEnd ℂ) z₀ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz₀]; norm_num
      simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero,
        mul_zero, add_zero, Complex.star_def, map_div₀, Complex.conj_ofReal]
      have : (t : ℂ) * z₀ * ((starRingEnd ℂ) z₀ / (t : ℂ)) = 1 := by
        rw [← hn]; field_simp
      rw [this]; ring
    have h1 : g 1 = 0 :=
      tendsto_nhds_unique (gc.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' gev.symm)
    have : g 1 = inner ℂ (u z₀) (u z₀) := by simp [g]
    rw [this] at h1
    exact inner_self_eq_zero.mp h1
  -- maximum modulus on the unit disk
  have hd : DiffContOnCl ℂ u (ball (0:ℂ) 1) := by
    refine ⟨?_, u_cont.continuousOn⟩
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hev : (fun w => f ![w, 0]) =ᶠ[𝓝 z] u := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have : ‖w‖ < 1 := by simpa using hw
      exact (u_eq w this.ne).symm
    have hda : DifferentiableAt ℂ (fun w => f ![w, 0]) z :=
      (fda _ (hmemX' z 0 hz1.ne)).comp z
        ((vec2_diff differentiable_id (differentiable_const 0)) z)
    exact (hda.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (C := 0) isBounded_ball hd
    (by
      intro z hz
      rw [frontier_ball (0:ℂ) one_ne_zero] at hz
      rw [u_circ z (by simpa using hz), norm_zero])
    (subset_closure (mem_ball_self one_pos))
  have h0 : u 0 = 0 := norm_le_zero_iff.mp hmax
  rw [u_eq 0 (by simp)] at h0
  exact hne _ (hmemX' 0 0 (by simp)) h0
