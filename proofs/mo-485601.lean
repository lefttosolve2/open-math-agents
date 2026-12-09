import OMAStatements.S_mo_485601
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_485601.main := by
  intro V _ _ _ d hdd δ L
  have sq (x : V) : d (d x) = 0 := by
    simpa using LinearMap.congr_fun hdd x
  have lap (x : V) : L x = d (δ x) + δ (d x) := rfl
  have adj (x y : V) : ⟪d x, y⟫_ℝ = ⟪x, δ y⟫_ℝ :=
    (LinearMap.adjoint_inner_right d x y).symm
  refine ⟨LinearMap.ext fun x => ?_, fun z hz => by simp [lap, hz], ?_⟩
  · simp only [LinearMap.comp_apply]
    simp [lap, map_add, sq]
  · intro z hz
    obtain ⟨_, ⟨y, rfl⟩, h, hh, rfl⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range d) z
    have hd : d h = 0 := by simpa [map_add, sq] using hz
    have ha : δ h = 0 := inner_self_eq_zero.mp (by
      rw [← adj]
      rw [Submodule.mem_orthogonal] at hh
      exact hh _ (LinearMap.mem_range_self d _))
    refine ⟨h, ⟨by simp [lap, hd, ha], y, add_comm ..⟩, ?_⟩
    rintro k ⟨hk, u, hu⟩
    have e : ⟪δ k, δ k⟫_ℝ + ⟪d k, d k⟫_ℝ = 0 := by
      rw [← adj, ← LinearMap.adjoint_inner_left d, ← inner_add_left, ← lap, hk, inner_zero_left]
    have hk' : ⟪δ k, δ k⟫_ℝ = 0 := by
      linarith [real_inner_self_nonneg (x := d k), real_inner_self_nonneg (x := δ k)]
    have w : k - h = d (y - u) := by
      rw [map_sub, sub_eq_sub_iff_add_eq_add]
      exact hu.symm
    have z : ⟪k - h, k - h⟫_ℝ = 0 := by
      nth_rw 1 [w]
      rw [adj, map_sub, inner_self_eq_zero.mp hk', ha, sub_zero, inner_zero_right]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp z)
