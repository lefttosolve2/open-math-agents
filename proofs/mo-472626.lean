import OMAStatements.S_mo_472626
import Mathlib

open OMA.S_mo_472626 Metric

theorem OMA.solution : type_of% @OMA.S_mo_472626.main := by
  intro a γ ha hγ K hK
  classical
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
  set R := max ρ 0 + 1 with hRdef
  have hR : 0 < R := by positivity
  have hρR : ρ < R := by rw [hRdef]; linarith [le_max_left ρ 0]
  set C := Real.exp (a * R ^ γ) with hCdef
  have hC1 : 1 ≤ C := Real.one_le_exp (by positivity)
  refine ⟨C, by positivity, fun f g hf hg ⟨c1, hc1, hf'⟩ ⟨c2, hc2, hg'⟩ => ?_⟩
  set h := f - g with hdef
  let v : ℂ → ℝ := fun z => Real.exp (-(a * ‖z‖ ^ γ)) * ‖(restrictZero K f - restrictZero K g) z‖
  have hv : ∀ z, z ∉ K → v z = Real.exp (-(a * ‖z‖ ^ γ)) * ‖h z‖ := by
    intro z hz
    simp only [v, restrictZero, Pi.sub_apply, if_neg hz, hdef]
  have hbound : ∀ z, Real.exp (-(a * ‖z‖ ^ γ)) * ‖h z‖ ≤ c1 + c2 := by
    intro z
    have e : Real.exp (-(a * ‖z‖ ^ γ)) * Real.exp (a * ‖z‖ ^ γ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos := Real.exp_pos (-(a * ‖z‖ ^ γ))
    calc Real.exp (-(a * ‖z‖ ^ γ)) * ‖h z‖
        ≤ Real.exp (-(a * ‖z‖ ^ γ)) * ((c1 + c2) * Real.exp (a * ‖z‖ ^ γ)) := by
          gcongr
          calc ‖h z‖ = ‖f z - g z‖ := rfl
            _ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
            _ ≤ c1 * Real.exp (a * ‖z‖ ^ γ) + c2 * Real.exp (a * ‖z‖ ^ γ) := add_le_add (hf' z) (hg' z)
            _ = _ := by ring
      _ = c1 + c2 := by rw [mul_comm, mul_assoc, mul_comm (Real.exp _), e, mul_one]
  have hv0 : ∀ z, 0 ≤ v z := fun z => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hbdd : BddAbove (Set.range v) := by
    refine ⟨c1 + c2, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ K
    · simp only [v, restrictZero, Pi.sub_apply, if_pos hz, sub_self, norm_zero, mul_zero]
      linarith
    · rw [hv z hz]; exact hbound z
  have hW : ∀ z, v z ≤ weightedNorm a γ (restrictZero K f - restrictZero K g) :=
    fun z => le_ciSup hbdd z
  have hW0 : 0 ≤ weightedNorm a γ (restrictZero K f - restrictZero K g) := le_trans (hv0 0) (hW 0)
  unfold weightedNorm
  apply ciSup_le
  intro z
  set W := weightedNorm a γ (restrictZero K f - restrictZero K g)
  by_cases hz : z ∈ K
  · have hzR : z ∈ closure (ball (0 : ℂ) R) := by
      rw [closure_ball _ hR.ne']
      have := hρ hz
      rw [mem_closedBall] at this ⊢
      linarith
    have hmax : ‖h z‖ ≤ C * W := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (hf.sub hg).diffContOnCl _ hzR
      intro w hw
      rw [frontier_ball _ hR.ne', mem_sphere, dist_zero_right] at hw
      have hwK : w ∉ K := by
        intro hwK
        have := hρ hwK
        rw [mem_closedBall, dist_zero_right] at this
        linarith
      have h1 := hW w
      rw [hv w hwK, hw] at h1
      have e : Real.exp (a * R ^ γ) * Real.exp (-(a * R ^ γ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc ‖h w‖ = Real.exp (a * R ^ γ) * (Real.exp (-(a * R ^ γ)) * ‖h w‖) := by
            rw [← mul_assoc, e, one_mul]
        _ ≤ C * W := by rw [hCdef]; gcongr
    have hle1 : Real.exp (-(a * ‖z‖ ^ γ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ a * ‖z‖ ^ γ := by positivity
      linarith
    calc Real.exp (-(a * ‖z‖ ^ γ)) * ‖(f - g) z‖ ≤ 1 * (C * W) := by
          gcongr
      _ = C * W := one_mul _
  · have := hW z
    rw [hv z hz] at this
    calc Real.exp (-(a * ‖z‖ ^ γ)) * ‖(f - g) z‖ ≤ W := this
      _ ≤ C * W := le_mul_of_one_le_left hW0 hC1
