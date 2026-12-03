import OMAStatements.S_mo_96275
import Mathlib

/-!
Let `W` be the range of `i`; it is invariant under `A` because `A ∘ i = i ∘ B`, and so is `Wᗮ`
because `A` is symmetric. If `B y = r y` with `y ≠ 0` then `A (i y) = r (i y)` with `i y ≠ 0`, so
`r` is an eigenvalue of `A`. If `A x = s x`, write `x = w + z` with `w ∈ W`, `z ∈ Wᗮ`; then
`A w - s w = s z - A z` lies in `W ∩ Wᗮ`, so `A w = s w` and `A z = s z`. If `z ≠ 0` the hypothesis
gives `r ≤ s`; otherwise `x = i y'` and `B y' = s y'` (injectivity), so `r ≤ s` by minimality for
`B`. The converse direction is immediate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hA hi hcomm r hr hrmin
  have hAi : ∀ y, A (i y) = i (B y) := fun y => LinearMap.congr_fun hcomm y
  constructor
  · rintro ⟨_, hmin⟩ s x _ hx0 hAx
    exact hmin s (show ∃ x : E, x ≠ 0 ∧ A x = s • x from ⟨x, hx0, hAx⟩)
  · intro h
    obtain ⟨y, hy0, hBy⟩ := hr
    have hr' : ∃ x : E, x ≠ 0 ∧ A x = r • x :=
      ⟨i y, fun h0 => hy0 (hi (by rw [h0, map_zero])), by rw [hAi, hBy, map_smul]⟩
    refine ⟨hr', ?_⟩
    rintro s ⟨x, hx0, hAx⟩
    obtain ⟨w, hw, z, hz, hxwz⟩ := (LinearMap.range i).exists_add_mem_mem_orthogonal x
    have h1 : A w + A z = s • w + s • z := by
      rw [← map_add, ← smul_add, ← hxwz, hAx]
    have hAz : A z ∈ (LinearMap.range i)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro u ⟨y', rfl⟩
      rw [← hA (i y') z, hAi]
      exact (Submodule.mem_orthogonal _ _).mp hz _ (LinearMap.mem_range_self i (B y'))
    have hAw : A w ∈ LinearMap.range i := by
      obtain ⟨y', rfl⟩ := hw
      exact ⟨B y', (hAi y').symm⟩
    have hu1 : A w - s • w ∈ LinearMap.range i :=
      Submodule.sub_mem _ hAw (Submodule.smul_mem _ s hw)
    have hu2 : A w - s • w ∈ (LinearMap.range i)ᗮ := by
      have e : A w - s • w = s • z - A z := by
        rw [sub_eq_sub_iff_add_eq_add, h1, add_comm]
      rw [e]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ s hz) hAz
    have hu0 : A w - s • w = 0 :=
      inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal (𝕜 := ℝ) hu1 hu2)
    have hAz' : A z = s • z := by
      have h2 := h1
      rw [sub_eq_zero.mp hu0] at h2
      exact add_left_cancel h2
    by_cases hz0 : z = 0
    · obtain ⟨y', hy'⟩ := hw
      have hx : x = i y' := by rw [hxwz, hz0, add_zero, hy']
      refine hrmin s (show ∃ v : F, v ≠ 0 ∧ B v = s • v from
        ⟨y', fun h0 => hx0 (by rw [hx, h0, map_zero]), hi ?_⟩)
      rw [← hAi, map_smul, ← hx, hAx]
    · exact h s z hz hz0 hAz'
