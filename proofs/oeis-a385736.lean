import OMAStatements.S_oeis_a385736
import Mathlib.Tactic

open OMA.S_oeis_a385736

theorem OMA.solution : type_of% @OMA.S_oeis_a385736.main := fun n => by
  have ht (m : ℕ) : 2 * triangular m = m * (m + 1) := by
    unfold triangular; induction m with
    | zero => rfl
    | succ m ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]; ring
  have sm : ∀ m : Fin 11, ¬ exceptional (triangular m) → ∃ i j k : Fin 7, fits (triangular m) i j k := by
    unfold exceptional fits triangular; decide
  have im : ∀ m : Fin 11, exceptional (triangular m) → ∀ i j k : Fin 7, ¬ fits (triangular m) i j k := by
    unfold exceptional fits triangular; decide
  refine ⟨fun hn => by_contra fun he => hn ?_, fun he ⟨i, j, k, hs, hk, hj, hi⟩ => ?_⟩
  · by_cases hsm : n ≤ 10
    · obtain ⟨i, j, k, h⟩ := sm ⟨n, by omega⟩ he; exact ⟨i, j, k, h⟩
    · obtain ⟨m, hm⟩ : ∃ m, n = 3 * m + 11 ∨ n = 3 * m + 12 ∨ n = 3 * m + 13 := ⟨(n - 11) / 3, by omega⟩
      rcases hm with rfl | rfl | rfl
      · have := ht (2 * m + 7); have := ht (m + 4); have := ht (3 * m + 11)
        exact ⟨2 * m + 7, 2 * m + 7, m + 4, by unfold fits; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩⟩
      · have := ht (2 * m + 8); have := ht (m + 3); have := ht (3 * m + 12)
        exact ⟨2 * m + 8, 2 * m + 8, m + 3, by unfold fits; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩⟩
      · have := ht (2 * m + 8); have := ht (2 * m + 9); have := ht (m + 4); have := ht (3 * m + 13)
        exact ⟨2 * m + 8, 2 * m + 9, m + 4, by unfold fits; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩⟩
  · have : triangular n ≤ 55 := by rcases he with h | h | h | h | h | h <;> omega
    have hn : n ≤ 10 := by have := ht n; nlinarith
    have := ht n; have := ht i; have := ht j; have := ht k
    exact im ⟨n, by omega⟩ he ⟨i, by nlinarith⟩ ⟨j, by nlinarith⟩ ⟨k, by nlinarith⟩ ⟨hs, hk, hj, hi⟩
