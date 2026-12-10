import OMAStatements.S_mse_903936
import Mathlib

open OMA.S_mse_903936

theorem OMA903936_conv {V : Type} (precedence : V → V → Prop) (duration : V → ℝ) (deadline : ℝ)
    (lo hi : V → ℝ) (hlo : feasible precedence duration deadline lo)
    (hhi : feasible precedence duration deadline hi) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    feasible precedence duration deadline (fun w => (1 - t) * lo w + t * hi w) := by
  obtain ⟨l1, l2⟩ := hlo
  obtain ⟨h1, h2⟩ := hhi
  refine ⟨fun w => ⟨?_, ?_⟩, fun u w huw => ?_⟩
  · have := (l1 w).1; have := (h1 w).1; nlinarith
  · have := (l1 w).2; have := (h1 w).2; nlinarith
  · have := l2 u w huw; have := h2 u w huw; nlinarith

theorem OMA.solution : type_of% @OMA.S_mse_903936.main := by
  refine ⟨?_, by decide, by decide⟩
  intro V precedence duration deadline v lo hi hlo hhi hb delay
  constructor
  · rintro ⟨s, hs, hsv⟩
    have := hb s hs
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h0, h1⟩
    rcases eq_or_lt_of_le (le_trans h0 h1 : 0 ≤ hi v - lo v) with he | hlt
    · refine ⟨lo, hlo, by linarith⟩
    · set t := delay / (hi v - lo v) with htdef
      have ht0 : 0 ≤ t := div_nonneg h0 hlt.le
      have ht1 : t ≤ 1 := by rw [htdef, div_le_one hlt]; exact h1
      refine ⟨_, OMA903936_conv precedence duration deadline lo hi hlo hhi t ht0 ht1, ?_⟩
      show (1 - t) * lo v + t * hi v = lo v + delay
      have : t * (hi v - lo v) = delay := by rw [htdef]; field_simp
      linarith
