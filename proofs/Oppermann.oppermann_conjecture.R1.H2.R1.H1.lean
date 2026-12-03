import OMAReductions.R_Oppermann_oppermann_conjecture_R1_H2_R1
import Mathlib.Tactic
-- Step Oppermann.oppermann_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Oppermann.oppermann_conjecture.R1.H2.R1
-- Credit: @ehsanmok
-- Apply the hypothesis at m = x - 1 >= 1000: the prime m(m+1) + d with 1 <= d <= m lies in (x(x-1), x^2), and the
-- prime (m+1)^2 + d with 1 <= d <= m lies in (x^2, x(x+1)).

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1.H1 := by
  intro h x hx
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  obtain ⟨⟨d, hd1, hdm, -, hp⟩, ⟨e, he1, hem, -, hq⟩⟩ := h m (by omega)
  rw [Nat.add_sub_cancel]
  refine ⟨⟨_, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hp⟩, ⟨_, Finset.mem_Ioo.mpr ⟨?_, ?_⟩, hq⟩⟩ <;> nlinarith
