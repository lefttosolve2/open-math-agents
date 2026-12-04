import OMAStatements.S_mo_440333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, ∀ n, δ n = if n = 0 then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hδ0 : δ 0 = 1 := by rw [hδ, if_pos rfl]
  have hδn : ∀ n : ℕ, n ≠ 0 → δ n = 0 := fun n hn => by rw [hδ, if_neg hn]
  have hfin : (Function.support δ).Finite := by
    refine (Set.finite_singleton 0).subset ?_
    intro n hn
    by_contra h0
    exact hn (hδn n h0)
  have hH : OMA.S_mo_440333.H δ = δ := by
    funext s
    unfold OMA.S_mo_440333.H
    rw [tsum_eq_single 0]
    · rfl
    · intro n hn
      exact hδn _ (by omega)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h δ hfin 3 (by norm_num) 0
    rw [Function.iterate_fixed hH, tsum_eq_single 0] at h1
    · rw [hδ0] at h1
      norm_num [hδ0] at h1
    · intro n hn
      rw [hδn (0 + n) (by omega), mul_zero]
  · have h1 := h δ hfin
    rw [Function.iterate_fixed hH, Function.iterate_fixed hH, hH, tsum_eq_single 0] at h1
    · rw [hδ0] at h1
      norm_num at h1
    · intro n hn
      rw [hδn n hn, mul_zero]
