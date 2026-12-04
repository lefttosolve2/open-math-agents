import OMAStatements.S_mo_489709
import Mathlib

/-!
For k at most 1 the map to the zero vector works. For k at least 2 we embed the points isometrically
in Fin (k-1) with the sup distance, using the distances to the first k-1 points (Frechet embedding).
-/

theorem OMA.solution : type_of% @OMA.S_mo_489709.main := by
  intro X _ k hk u hu D hD
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hsub : Subsingleton (Fin k) :=
      ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
    refine ⟨1, Nat.one_pos, le_max_left _ _, fun _ _ => 0, fun a b _ => Subsingleton.elim a b,
      fun x y => ?_⟩
    rw [Subsingleton.elim x y, dist_self, dist_self, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : Fin k → (Fin (k - 1) → ℝ), ∀ x j,
        φ x j = dist (u x) (u ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le k 1)⟩) :=
      ⟨_, fun _ _ => rfl⟩
    have upper : ∀ x y, dist (φ x) (φ y) ≤ dist (u x) (u y) := by
      intro x y
      rw [dist_pi_le_iff dist_nonneg]
      intro b
      rw [hφ, hφ, Real.dist_eq]
      exact abs_dist_sub_le _ _ _
    have key : ∀ x y, dist (u x) (u y) ≤ dist (φ x) (φ y) := by
      intro x y
      by_cases hxy : x = y
      · rw [hxy, dist_self]
        exact dist_nonneg
      have hlt : x.val < k - 1 ∨ y.val < k - 1 := by
        have := x.isLt
        have := y.isLt
        have : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        omega
      rcases hlt with h | h
      · have h1 : dist (φ x ⟨x.val, h⟩) (φ y ⟨x.val, h⟩) ≤ dist (φ x) (φ y) :=
          dist_le_pi_dist _ _ _
        have e1 : φ x ⟨x.val, h⟩ = 0 := (hφ _ _).trans (dist_self _)
        have e2 : φ y ⟨x.val, h⟩ = dist (u x) (u y) := (hφ _ _).trans (dist_comm _ _)
        rw [e1, e2, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h1
        exact h1
      · have h1 : dist (φ x ⟨y.val, h⟩) (φ y ⟨y.val, h⟩) ≤ dist (φ x) (φ y) :=
          dist_le_pi_dist _ _ _
        have e1 : φ x ⟨y.val, h⟩ = dist (u x) (u y) := hφ _ _
        have e2 : φ y ⟨y.val, h⟩ = 0 := (hφ _ _).trans (dist_self _)
        rw [e1, e2, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
        exact h1
    refine ⟨k - 1, by omega, le_max_right _ _, φ, fun x y hxy => ?_,
      fun x y => ⟨key x y, (upper x y).trans (le_mul_of_one_le_left dist_nonneg hD.le)⟩⟩
    apply hu
    apply dist_le_zero.mp
    have := key x y
    rw [hxy, dist_self] at this
    exact this
