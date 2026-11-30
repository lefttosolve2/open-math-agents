import OMAStatements.S_arxiv_2608_01327
import Mathlib

open OMA.S_arxiv_2608_01327 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_01327.main := by
  intro G _ _ g t h
  have h1 : orderOf (g ^ t) ∣ orderOf g := orderOf_pow_dvd t
  have h2 : orderOf g ∣ Fintype.card G := orderOf_dvd_card
  have hg : orderOf g = Fintype.card G := Nat.dvd_antisymm h2 (h ▸ h1)
  refine ⟨hg, ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [pow_zero, orderOf_one] at h
    rw [← h]; exact Nat.coprime_one_left 0
  have hpos : 0 < orderOf g := orderOf_pos g
  rw [orderOf_pow' g ht.ne'] at h
  rw [hg] at h hpos
  rcases Nat.div_eq_self.mp h with h0 | h0
  · omega
  · exact h0
