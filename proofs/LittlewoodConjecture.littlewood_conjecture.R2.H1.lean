import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R2
import Mathlib

-- READY step LittlewoodConjecture.littlewood_conjecture.R2.H1 | PR 115624 | by LB1 (claude-code, claude-opus-5-5)

open Filter

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R2.H1 := by
  intro h α β
  set g : ℕ → ℝ := fun n => n * distToNearestInt (n * α) * distToNearestInt (n * β) with hg
  have g0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [hg, distToNearestInt]; positivity
  have freq : ∀ m : ℕ, ∃ᶠ n in atTop, g n ≤ 1 / ((m : ℝ) + 1) := fun m => by
    refine Filter.frequently_atTop.2 (fun N₀ => ?_)
    obtain ⟨n, hn, hle⟩ := h α β m N₀
    refine ⟨n, hn, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    simpa [hg, mul_comm, mul_assoc, mul_left_comm] using hle
  have hbdd : IsBoundedUnder (· ≥ ·) atTop g := ⟨0, Filter.eventually_map.2 (Eventually.of_forall g0)⟩
  have hcob : IsCoboundedUnder (· ≥ ·) atTop g := by
    refine ⟨1, fun a ha => ?_⟩
    rw [Filter.eventually_map] at ha
    obtain ⟨x, hx1, hx2⟩ := (ha.and_frequently (freq 0)).exists
    simp at hx2
    show 1 ≥ a
    linarith
  apply le_antisymm
  · by_contra hpos
    push Not at hpos
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    have := Filter.liminf_le_of_frequently_le (freq m) hbdd
    linarith
  · exact Filter.le_liminf_of_le hcob (Eventually.of_forall g0)
