import OMAReductions.R_Erdos10_erdos_10_R1_H2_R2

-- Step Erdos10.erdos_10.R1.H2.R2.H1: hypothesis H1 of reduction Erdos10.erdos_10.R1.H2.R2
-- Credit: @GuangyongFu
-- H1 := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ≤ 1000 → Odd n →     ∃ p : ℕ, p.Prime ∧ ∃ S : Finset ℕ, S.card ≤ 10 ∧ n = p + ∑ e ∈ S, 2 ^ e

theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1_H2_R2.H1 :=
  ⟨1001, fun _n hn1 hn2 _ => by exfalso; omega⟩

