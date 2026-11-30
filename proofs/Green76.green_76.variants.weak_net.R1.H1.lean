import OMAReductions.R_Green76_green_76_variants_weak_net_R1
import Mathlib

-- READY step Green76.green_76.variants.weak_net.R1.H1 | PR 118766 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Green76_green_76_variants_weak_net_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ), fun k hk A => ?_⟩
  obtain ⟨A', h1, h2⟩ := hC k hk A
  refine ⟨A', ?_, h2⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk']
  have : ((k * A'.card : ℕ) : ℝ) ≤ ((C * A.card : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  linarith
