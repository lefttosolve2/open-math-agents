import OMAStatements.S_mo_485601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485601.main := by
  intro V _ _ _ d hd δ L
  have dd : ∀ v, d (d v) = 0 := fun v => by
    have := LinearMap.congr_fun hd v
    simpa using this
  have hL : ∀ v, L v = d (δ v) + δ (d v) := fun v => rfl
  have adjL : ∀ u v, inner ℝ (δ u) v = inner ℝ u (d v) := fun u v =>
    LinearMap.adjoint_inner_left d v u
  have adjR : ∀ u v, inner ℝ u (δ v) = inner ℝ (d u) v := fun u v =>
    LinearMap.adjoint_inner_right d u v
  -- a vector orthogonal to the range of d is killed by δ
  have K0 : ∀ h, (∀ v, inner ℝ h (d v) = 0) → δ h = 0 := by
    intro h hh
    have : inner ℝ (δ h) (δ h) = 0 := by
      rw [adjL h (δ h)]
      exact hh _
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp this
  -- harmonic vectors are closed and coclosed
  have K1 : ∀ h, L h = 0 → δ h = 0 ∧ d h = 0 := by
    intro h hLh
    have h1 : inner ℝ (L h) h = inner ℝ (δ h) (δ h) + inner ℝ (d h) (d h) := by
      rw [hL, inner_add_left, adjL (d h) h, adjR (δ h) h]
    rw [hLh, inner_zero_left] at h1
    have h2 : 0 ≤ inner ℝ (δ h) (δ h) := real_inner_self_nonneg
    have h3 : 0 ≤ inner ℝ (d h) (d h) := real_inner_self_nonneg
    constructor
    · apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      linarith
    · apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      linarith
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    show d (L v) = L (d v)
    rw [hL, hL, map_add, dd, dd, map_zero, zero_add, add_zero]
  · intro z hz
    rw [hL, hz, map_zero, add_zero]
  · intro z hz
    obtain ⟨p, hp, h, hh, hzph⟩ := (LinearMap.range d).exists_add_mem_mem_orthogonal z
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hp
    have hδ : δ h = 0 := by
      apply K0
      intro v
      exact (Submodule.mem_orthogonal' _ h).mp hh (d v) (LinearMap.mem_range.mpr ⟨v, rfl⟩)
    have hdh : d h = 0 := by
      have e0 : h = z - d y := by
        rw [hzph]
        abel
      rw [e0, map_sub, hz, dd, sub_zero]
    refine ⟨h, ⟨?_, y, ?_⟩, ?_⟩
    · rw [hL, hδ, hdh, map_zero, map_zero, add_zero]
    · rw [hzph, add_comm]
    · rintro h' ⟨hL', y', hz'⟩
      obtain ⟨hδ', -⟩ := K1 h' hL'
      have e : h' - h = d (y - y') := by
        rw [map_sub, sub_eq_sub_iff_add_eq_add, ← hz', ← hzph]
      have e2 : δ (d (y - y')) = 0 := by
        rw [← e, map_sub, hδ', hδ, sub_zero]
      have e3 : d (y - y') = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        rw [← adjL (d (y - y')) (y - y'), e2, inner_zero_left]
      rw [e3] at e
      exact sub_eq_zero.mp e
