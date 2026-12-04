import OMAReductions.R_oeis_a352968_R1

namespace OMA.Sol_oeis_a352968_R1_H1

open OMA.S_oeis_a352968

lemma key (l : List ℕ) (h0 : 2 ≤ l.getD 0 0) (h1 : 2 ≤ l.getD 1 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (min (l.getD 1 0) (l.getD 0 0)) := by
  have hc : 2 ≤ min (l.getD 1 0) (l.getD 0 0) := le_min h1 h0
  have hne : ({k : ℕ | 0 < k ∧ k ∉ l ∧
      1 < Nat.gcd k (min (l.getD 1 0) (l.getD 0 0))} : Set ℕ).Nonempty := by
    refine ⟨min (l.getD 1 0) (l.getD 0 0) * (l.sum + 1), ?_⟩
    simp only [Set.mem_setOf_eq]
    have hmul : 2 * (l.sum + 1) ≤ min (l.getD 1 0) (l.getD 0 0) * (l.sum + 1) :=
      Nat.mul_le_mul_right _ hc
    refine ⟨?_, ?_, ?_⟩
    · omega
    · intro hmem
      have hle := List.le_sum_of_mem hmem
      omega
    · rw [Nat.gcd_eq_right (Nat.dvd_mul_right _ _)]
      omega
  exact Nat.sInf_mem hne

lemma inv_terms (j : ℕ) : 2 ≤ (terms j).getD 0 0 ∧ 2 ≤ (terms j).getD 1 0 := by
  induction j with
  | zero =>
    show 2 ≤ [3, 2, 1].getD 0 0 ∧ 2 ≤ [3, 2, 1].getD 1 0
    decide
  | succ j ih =>
    obtain ⟨hpos, -, hg⟩ := key (terms j) ih.1 ih.2
    have hgl := Nat.gcd_le_left (min ((terms j).getD 1 0) ((terms j).getD 0 0)) hpos
    show 2 ≤ (next (terms j) :: terms j).getD 0 0 ∧ 2 ≤ (next (terms j) :: terms j).getD 1 0
    rw [List.getD_cons_zero, List.getD_cons_succ]
    exact ⟨by omega, ih.1⟩

end OMA.Sol_oeis_a352968_R1_H1

theorem OMA.solution : OMA.R_oeis_a352968_R1.H1 := by
  intro j
  have h := OMA.Sol_oeis_a352968_R1_H1.key _ (OMA.Sol_oeis_a352968_R1_H1.inv_terms j).1
    (OMA.Sol_oeis_a352968_R1_H1.inv_terms j).2
  exact ⟨h.1, h.2.1⟩
