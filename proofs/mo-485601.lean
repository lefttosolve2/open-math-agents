import OMAStatements.S_mo_485601
import Mathlib

/-!
Pointwise, L v = d (δ v) + δ (d v), and d (d v) = 0 gives the first two parts. If L u = 0 then
⟪L u, u⟫ = ‖δ u‖² + ‖d u‖² = 0, so δ u = 0 and d u = 0. For a cocycle z, split z along the
range of d and its orthogonal complement: z = d y + h; h is orthogonal to the range of d so
δ h = 0, and d h = 0, hence L h = 0. Uniqueness: the difference u of two such h is a
coboundary d w with δ u = 0, so ⟪u, u⟫ = ⟪δ u, w⟫ = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_485601.main := by
  intro V _ _ _ d hd δ L
  have hdd : ∀ v, d (d v) = 0 := fun v => LinearMap.congr_fun hd v
  have hLv : ∀ v, L v = d (δ v) + δ (d v) := fun v => rfl
  have hadjL : ∀ x y, inner ℝ (δ y) x = inner ℝ y (d x) :=
    fun x y => LinearMap.adjoint_inner_left d x y
  have hadjR : ∀ x y, inner ℝ x (δ y) = inner ℝ (d x) y :=
    fun x y => LinearMap.adjoint_inner_right d x y
  have hH : ∀ u, L u = 0 → δ u = 0 ∧ d u = 0 := by
    intro u hu
    have h0 : inner ℝ (L u) u = 0 := by rw [hu, inner_zero_left]
    rw [hLv, inner_add_left, hadjL u (d u), ← hadjR (δ u) u] at h0
    have h1 := real_inner_self_nonneg (x := δ u)
    have h2 := real_inner_self_nonneg (x := d u)
    have h3 : inner ℝ (δ u) (δ u) = 0 := by linarith
    have h4 : inner ℝ (d u) (d u) = 0 := by linarith
    exact ⟨inner_self_eq_zero.mp h3, inner_self_eq_zero.mp h4⟩
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    show d (L v) = L (d v)
    rw [hLv, hLv, map_add, hdd, hdd, map_zero, zero_add, add_zero]
  · intro z hz
    rw [hLv, hz, map_zero, add_zero]
  · intro z hz
    obtain ⟨p, hp, h, hh, hzph⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range d) z
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hp
    have hδh : δ h = 0 := by
      have h3 : inner ℝ (δ h) (δ h) = 0 := by
        rw [hadjL]
        exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self d (δ h)) hh
      exact inner_self_eq_zero.mp h3
    have hdh : d h = 0 := by
      have h4 := congrArg d hzph
      rw [hz, map_add, hdd, zero_add] at h4
      exact h4.symm
    have hLh : L h = 0 := by rw [hLv, hδh, hdh, map_zero, map_zero, add_zero]
    refine ⟨h, ⟨hLh, y, ?_⟩, ?_⟩
    · rw [hzph, add_comm]
    · rintro h' ⟨hL', y', hz'⟩
      have hu : L (h' - h) = 0 := by rw [map_sub, hL', hLh, sub_zero]
      have e1 : h' = d y + h - d y' := by rw [← hzph, hz', add_sub_cancel_right]
      have hu2 : h' - h = d (y - y') := by
        rw [map_sub, e1]
        abel
      have hδu := (hH _ hu).1
      have h5 : inner ℝ (h' - h) (d (y - y')) = 0 := by
        rw [← hadjL, hδu, inner_zero_left]
      rw [← hu2] at h5
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h5)
