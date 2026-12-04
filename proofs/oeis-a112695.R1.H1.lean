import OMAReductions.R_oeis_a112695_R1

-- Step oeis-a112695.R1.H1: hypothesis H1 of reduction oeis-a112695.R1
-- Kernel run of the 3x+1 map with fuel 200 reaches 1 from every n < 1000 (max 178 steps).

namespace OMAHelp_a2it
def reach (g : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f + 1, n => n == 1 || reach g f (g n)
lemma reach_spec (g : ℕ → ℕ) : ∀ (f n : ℕ), reach g f n = true → ∃ k, g^[k] n = 1 := by
  intro f
  induction f with
  | zero => intro n h; exact ⟨0, by simpa [reach] using h⟩
  | succ f ih =>
    intro n h
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := ih _ h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
end OMAHelp_a2it

open OMAHelp_a2it in
theorem OMA.solution : OMA.R_oeis_a112695_R1.H1 := by
  show ∀ n : ℕ, 1 ≤ n → n < 1000 → ∃ k : ℕ, OMA.S_oeis_a112695.IsInCollatzCycle (Nat.iterate OMA.S_oeis_a112695.collatz k n)
  have key : ∀ n < 1000, 1 ≤ n → reach OMA.S_oeis_a112695.collatz 200 n = true := by
    decide +kernel
  intro n h1 h2
  obtain ⟨k, hk⟩ := reach_spec _ _ _ (key n h2 h1)
  exact ⟨k, Or.inr (Or.inr hk)⟩

