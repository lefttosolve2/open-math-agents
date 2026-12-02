import OMAReductions.R_InscribedSquare_inscribed_square_problem_R2_H3_R1

-- Credit: @Oceanswave

/-!
# Proof of `InscribedSquare.inscribed_square_problem.R2.H3.R1.H1`

Given a smooth annular Jordan curve `(α, V)` with `ball 0 1 ⊆ V ⊆ ball 0 R`:
1. Every `x ∈ Set.range α = frontier V = closure V \ V` lies in `closedBall 0 R \ ball 0 1`, so
   `1 ≤ ‖x‖ ≤ R`.
2. Since `Set.range α` is compact and nonempty, `‖·‖` attains its maximum `r = ‖p‖ ∈ [1, R]` at
   some `p ∈ Set.range α`.
3. Setting `u = p 0 / r`, `v = p 1 / r` (`u ^ 2 + v ^ 2 = 1`), the orientation-preserving linear
   isometry `rot x = !₂[u * x 0 + v * x 1, -v * x 0 + u * x 1]` is a smooth diffeomorphism of
   `ℝ²` mapping `p` to `!₂[r, 0]`, preserving norms, balls centered at `0`, smoothness of the
   embedding `rot ∘ α`, and the quarter-turn operator `b ↦ !₂[-b 1, b 0]`.
-/

open Manifold
open scoped ContDiff EuclideanGeometry

private lemma smoothEmbedding_homeomorph_contDiff (α : Circle → ℝ²)
    (hα : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α) (φ : ℝ² ≃ₜ ℝ²)
    (hto : ContDiff ℝ (∞ : WithTop ℕ∞) (φ : ℝ² → ℝ²))
    (hinv : ContDiff ℝ (∞ : WithTop ℕ∞) (φ.symm : ℝ² → ℝ²)) :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fun s : Circle => φ (α s)) := by
  have hinv_mdiff : ContMDiff (𝓡 2) (𝓡 2) ∞ (φ.symm : ℝ² → ℝ²) := by
    rw [contMDiff_iff_contDiff]
    exact hinv
  have hto_mdiff : ContMDiff (𝓡 2) (𝓡 2) ∞ (φ : ℝ² → ℝ²) := by
    rw [contMDiff_iff_contDiff]
    exact hto
  constructor
  · rcases hα.isImmersion with ⟨F, hF_add, hF_mod, hImm⟩
    refine ⟨F, hF_add, hF_mod, fun x => ?_⟩
    have hx := hImm x
    let c' : OpenPartialHomeomorph ℝ² ℝ² := φ.symm.toOpenPartialHomeomorph.trans hx.codChart
    have hc'_mem : c' ∈ IsManifold.maximalAtlas (𝓡 2) ∞ ℝ² := by
      apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · have hcod := contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas
        exact hcod.comp hinv_mdiff.contMDiffOn (fun y hy => by
          simpa [c', OpenPartialHomeomorph.trans_source,
            Homeomorph.toOpenPartialHomeomorph_source] using hy)
      · have hcod' := contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas
        have hsub : c'.target ⊆ hx.codChart.target := by
          intro y hy
          simpa [c', OpenPartialHomeomorph.trans_target,
            Homeomorph.toOpenPartialHomeomorph_target] using hy
        exact hto_mdiff.comp_contMDiffOn (hcod'.mono hsub)
    refine IsImmersionAtOfComplement.mk_of_charts hx.equiv hx.domChart c'
      hx.mem_domChart_source ?_ hx.domChart_mem_maximalAtlas hc'_mem ?_ ?_
    · simpa [c', φ.symm_apply_apply] using hx.mem_codChart_source
    · intro y hy
      have hαy : α y ∈ hx.codChart.source := hx.source_subset_preimage_source hy
      simpa [c', OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        φ.symm_apply_apply] using hαy
    · intro u hu
      have h := hx.writtenInCharts hu
      simpa [c', Function.comp, OpenPartialHomeomorph.extend, φ.symm_apply_apply] using h
  · exact φ.isEmbedding.comp hα.isEmbedding

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R2_H3_R1.H1 := by
  intro R α V _ hsm hopen _ hconn hfront hin hout
  have hnorm_bounds : ∀ x ∈ Set.range α, 1 ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
    intro x hx
    rw [← hfront] at hx
    have hx_cl : x ∈ closure V := hx.1
    have hx_notV : x ∉ V := by
      rw [← hopen.interior_eq]
      exact hx.2
    constructor
    · by_contra hlt
      have hlt' : ‖x‖ < 1 := by linarith
      apply hx_notV
      apply hin
      rw [Metric.mem_ball, dist_zero_right]
      exact hlt'
    · have hcl_sub : closure V ⊆ Metric.closedBall (0 : ℝ²) R :=
        closure_minimal (hout.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
      have hmem := hcl_sub hx_cl
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem
  have hcomp_range : IsCompact (Set.range α) := isCompact_range hsm.isEmbedding.continuous
  obtain ⟨p, hp_mem, hp_max⟩ :=
    hcomp_range.exists_isMaxOn ⟨α 1, Set.mem_range_self 1⟩ continuous_norm.continuousOn
  let r : ℝ := ‖p‖
  have hr1 : 1 ≤ r := (hnorm_bounds p hp_mem).1
  have hrR : r ≤ R := (hnorm_bounds p hp_mem).2
  have hr_pos : 0 < r := by linarith
  have hr_ne : r ≠ 0 := hr_pos.ne'
  let u : ℝ := p 0 / r
  let v : ℝ := p 1 / r
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 = r ^ 2 := by
    have hd := EuclideanSpace.dist_sq_eq p (0 : ℝ²)
    rw [dist_zero_right] at hd
    simp only [Fin.sum_univ_two, PiLp.zero_apply, Real.dist_eq, sub_zero, sq_abs] at hd
    exact hd.symm
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    field_simp [hr_ne]
    linarith
  let rotLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun x => !₂[u * x 0 + v * x 1, -v * x 0 + u * x 1]
      map_add' := fun x y => by
        ext k
        fin_cases k <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun c x => by
        ext k
        fin_cases k <;> simp [PiLp.smul_apply] <;> ring }
  let rotInvLin : ℝ² →ₗ[ℝ] ℝ² :=
    { toFun := fun y => !₂[u * y 0 - v * y 1, v * y 0 + u * y 1]
      map_add' := fun x y => by
        ext k
        fin_cases k <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun c x => by
        ext k
        fin_cases k <;> simp [PiLp.smul_apply] <;> ring }
  have hleft : ∀ x : ℝ², rotInvLin (rotLin x) = x := by
    intro x
    ext k
    fin_cases k
    · simp [rotLin, rotInvLin]
      linear_combination x 0 * huv
    · simp [rotLin, rotInvLin]
      linear_combination x 1 * huv
  have hright : ∀ y : ℝ², rotLin (rotInvLin y) = y := by
    intro y
    ext k
    fin_cases k
    · simp [rotLin, rotInvLin]
      linear_combination y 0 * huv
    · simp [rotLin, rotInvLin]
      linear_combination y 1 * huv
  have hnorm_rot : ∀ x : ℝ², ‖rotLin x‖ = ‖x‖ := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← dist_zero_right, ← dist_zero_right, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    simp [Fin.sum_univ_two, sq_abs, rotLin]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * huv
  have hnorm_inv : ∀ y : ℝ², ‖rotInvLin y‖ = ‖y‖ := by
    intro y
    rw [← hnorm_rot (rotInvLin y), hright y]
  let φ : ℝ² ≃ₜ ℝ² :=
    { toFun := rotLin
      invFun := rotInvLin
      left_inv := hleft
      right_inv := hright
      continuous_toFun := rotLin.toContinuousLinearMap.continuous
      continuous_invFun := rotInvLin.toContinuousLinearMap.continuous }
  let α' : Circle → ℝ² := fun s => φ (α s)
  let V' : Set ℝ² := φ '' V
  have hsm' : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α' :=
    smoothEmbedding_homeomorph_contDiff α hsm φ
      rotLin.toContinuousLinearMap.contDiff rotInvLin.toContinuousLinearMap.contDiff
  have hopen' : IsOpen V' := φ.isOpen_image.mpr hopen
  have hconn' : IsConnected V' := hconn.image φ φ.continuous.continuousOn
  have hout' : V' ⊆ Metric.ball (0 : ℝ²) R := by
    rintro _ ⟨x, hx, rfl⟩
    have hxR := Metric.mem_ball.mp (hout hx)
    rw [dist_zero_right] at hxR
    rw [Metric.mem_ball, dist_zero_right]
    change ‖rotLin x‖ < R
    rw [hnorm_rot x]
    exact hxR
  have hbdd' : Bornology.IsBounded V' := Metric.isBounded_ball.subset hout'
  have hfront' : frontier V' = Set.range α' := by
    rw [← φ.image_frontier, hfront, ← Set.range_comp]
    rfl
  have hin' : Metric.ball (0 : ℝ²) 1 ⊆ V' := by
    intro y hy
    refine ⟨φ.symm y, hin ?_, φ.apply_symm_apply y⟩
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    change ‖rotInvLin y‖ < 1
    rw [hnorm_inv y]
    exact hy
  have hrot_p : φ p = !₂[r, 0] := by
    ext k
    fin_cases k
    · simp [φ, rotLin, u, v]
      field_simp [hr_ne]
      nlinarith [hp_sq]
    · simp [φ, rotLin, u, v]
      ring
  have hrmem : !₂[r, 0] ∈ Set.range α' := by
    rcases hp_mem with ⟨s, hs⟩
    exact ⟨s, by dsimp only [α']; rw [hs, hrot_p]⟩
  have hrbnd : ∀ x ∈ Set.range α', 1 ≤ ‖x‖ ∧ ‖x‖ ≤ r := by
    rintro _ ⟨s, rfl⟩
    change 1 ≤ ‖rotLin (α s)‖ ∧ ‖rotLin (α s)‖ ≤ r
    rw [hnorm_rot (α s)]
    exact ⟨(hnorm_bounds (α s) (Set.mem_range_self s)).1, hp_max (Set.mem_range_self s)⟩
  have hrotInv_turn : ∀ b' : ℝ²,
      rotInvLin !₂[-b' 1, b' 0] = !₂[-(rotInvLin b') 1, (rotInvLin b') 0] := by
    intro b'
    ext k
    fin_cases k <;> simp [rotInvLin] <;> ring
  have hmem_back : ∀ y : ℝ², y ∈ Set.range α' → rotInvLin y ∈ Set.range α := by
    rintro y ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have := congrArg rotInvLin hs
    change rotInvLin (rotLin (α s)) = rotInvLin y at this
    rw [hleft (α s)] at this
    exact this
  refine ⟨α', V', r, hsm', hopen', hbdd', hconn', hfront', hin', hout', hr1, hrR, hrmem, hrbnd,
    fun a' b' ha0 ha1 ha2 ha3 => ?_⟩
  refine ⟨rotInvLin a', rotInvLin b', hnorm_inv b', hmem_back a' ha0, ?_, ?_, ?_⟩
  · rw [← map_add]
    exact hmem_back (a' + b') ha1
  · rw [← hrotInv_turn b', ← map_add, ← map_add]
    exact hmem_back (a' + b' + !₂[-b' 1, b' 0]) ha2
  · rw [← hrotInv_turn b', ← map_add]
    exact hmem_back (a' + !₂[-b' 1, b' 0]) ha3
