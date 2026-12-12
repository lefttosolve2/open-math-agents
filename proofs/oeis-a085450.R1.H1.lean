import OMAReductions.R_oeis_a085450_R1
import Mathlib

namespace OMA.Sol_a085450
open OMA.S_oeis_a085450

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

theorem tab : ∀ i < 25, (P.getD i 0).Prime ∧ Nat.count Nat.Prime (P.getD i 0) = i := by
  decide +kernel

theorem pv (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 25) : pr m = P.getD (m - 1) 0 := by
  obtain ⟨hp, hc⟩ := tab (m - 1) (by omega)
  unfold pr
  conv_lhs => rw [← hc]
  exact Nat.nth_count hp

theorem red (n m : ℕ) (hm : m ≤ 25)
    (h : m ∣ ∑ k ∈ Finset.Icc 1 m, P.getD (k - 1) 0 ^ n) :
    m ∣ ∑ k ∈ Finset.Icc 1 m, pr k ^ n := by
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [pv k (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega)])]
  exact h

end OMA.Sol_a085450

open OMA.Sol_a085450 in
theorem OMA.solution : OMA.R_oeis_a085450_R1.H1 := by
  intro n h1 h3
  interval_cases n
  · exact ⟨23, by norm_num, red 1 23 (by norm_num) (by decide +kernel)⟩
  · exact ⟨19, by norm_num, red 2 19 (by norm_num) (by decide +kernel)⟩
  · exact ⟨25, by norm_num, red 3 25 (by norm_num) (by decide +kernel)⟩
