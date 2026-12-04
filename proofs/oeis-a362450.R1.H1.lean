import OMAReductions.R_oeis_a362450_R1

open OMA.S_oeis_a362450

private def row0Val : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 2
  | 5 => 4 | 6 => 2 | 7 => 4 | 8 => 3 | _ => 0

private def Tfast : ℕ → ℕ → ℕ
  | 0, k => row0Val k
  | n + 1, k => Int.natAbs ((Tfast n (k + 1) : ℤ) - Tfast n k)

private lemma T_zero_eq (k : ℕ) (hk : k ≤ 8) : T 0 k = row0Val k := by
  interval_cases k <;> decide

private lemma T_eq_Tfast : ∀ n k, n + k ≤ 8 → T n k = Tfast n k
  | 0, k, hk => T_zero_eq k (by omega)
  | n + 1, k, hk => by
    simp only [T, Tfast, T_eq_Tfast n (k + 1) (by omega), T_eq_Tfast n k (by omega)]

theorem OMA.solution : OMA.R_oeis_a362450_R1.H1 := by
  intro n hn
  rw [T_eq_Tfast n 0 (by omega)]
  interval_cases n <;> decide
