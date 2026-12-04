import OMAReductions.R_Erdos10_erdos_10_R1_H2_R1

-- Step Erdos10.erdos_10.R1.H2.R1.H1: hypothesis H1 of reduction Erdos10.erdos_10.R1.H2.R1
-- Credit: @GuangyongFu
-- H1 := (∃ k M : ℕ, ∀ m : ℕ, M ≤ m →     ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧       ∃ S : Finset ℕ, S ⊆ Finset.range (Nat.log 2 m + 1) ∧ S.card ≤ k ∧         2 * m + 1 = p + 2 * ∑ e ∈ S, 2 ^ e) →   (     ∃ k N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →       ∃ p : ℕ, p.Prime ∧ ∃ S : Finset ℕ, S.card ≤ k ∧ n = p + ∑ e ∈ S, 2 ^ e   )

theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1_H2_R1.H1 := by
  intro ⟨k, M, hM⟩
  refine ⟨k, 2 * M + 1, fun n hn hn_odd => ?_⟩
  obtain ⟨m, rfl⟩ := hn_odd
  obtain ⟨p, hp, -, S, -, hSk, heq⟩ := hM m (by omega)
  refine ⟨p, hp, S.image (· + 1), ?_, ?_⟩
  · rw [Finset.card_image_of_injective S (fun a b h => by omega)]
    exact hSk
  · rw [Finset.sum_image (fun a _ b _ h => by omega)]
    have key : ∑ e ∈ S, 2 ^ (e + 1) = 2 * ∑ e ∈ S, 2 ^ e := by
      simp_rw [pow_succ, ← Finset.sum_mul]; ring
    linarith

