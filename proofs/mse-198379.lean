import OMAStatements.S_mse_198379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_198379.main := by
  refine ⟨fun n => n - 1, fun n => n + 1, ?_, ?_, ?_⟩
  · have hid : (fun n : ℕ => n - 1) ∘ (fun n : ℕ => n + 1) = id := by
      funext n
      simp
    rw [hid]
    exact Function.bijective_id
  · intro hf
    have h01 := hf.1 (show (fun n : ℕ => n - 1) 0 = (fun n : ℕ => n - 1) 1 from rfl)
    exact absurd h01 (by norm_num)
  · intro hg
    obtain ⟨n, hn⟩ := hg.2 0
    simp at hn
