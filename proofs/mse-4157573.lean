import OMAStatements.S_mse_4157573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have h1 : m ^ 2 % 4 = 1 := by
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    have e : (2 * t + 1) ^ 2 = 1 + 4 * (t ^ 2 + t) := by ring
    rw [e, Int.add_mul_emod_self_left]
    norm_num
  have h2 : ∀ j : ℕ, p ^ j % 4 = 1 := by
    intro j
    induction j with
    | zero => simp
    | succ n ih => rw [pow_succ, Int.mul_emod, ih, hp]; norm_num
  have h3 : (m ^ 2 - p ^ k) % 4 = 0 := by
    rw [Int.sub_emod, h1, h2]
    norm_num
  refine ⟨h3, fun h => ?_⟩
  rw [h] at h3
  norm_num at h3
