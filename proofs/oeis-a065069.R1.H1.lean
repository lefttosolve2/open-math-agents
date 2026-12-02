import OMAReductions.R_oeis_a065069_R1

private theorem notSquarefreeFib (n p : ℕ) (hp : p.Prime) (hd : p * p ∣ Nat.fib n) :
    ¬ Squarefree (Nat.fib n) :=
  fun h => Nat.squarefree_iff_prime_squarefree.mp h p hp hd

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a065069_R1.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact notSquarefreeFib 6 2 (by decide) (by norm_num)
  · exact notSquarefreeFib 25 5 (by decide) (by norm_num)
  · exact notSquarefreeFib 56 7 (by decide) (by norm_num)
  · exact notSquarefreeFib 91 13 (by decide) (by norm_num)
  · exact notSquarefreeFib 110 11 (by decide) (by norm_num)
  · exact notSquarefreeFib 153 17 (by decide) (by norm_num)
  · exact notSquarefreeFib 406 29 (by decide) (by norm_num)
  · exact notSquarefreeFib 703 37 (by decide) (by norm_num)
  · exact notSquarefreeFib 752 47 (by decide) (by norm_num)
  · exact notSquarefreeFib 820 41 (by decide) (by norm_num)
  · exact notSquarefreeFib 915 61 (by decide) (by norm_num)
  · exact notSquarefreeFib 979 89 (by decide) (by norm_num)
  · exact notSquarefreeFib 1431 53 (by decide) (by norm_num)
  · exact notSquarefreeFib 1892 43 (by decide) (by norm_num)
  · exact notSquarefreeFib 2147 113 (by decide) (by norm_num)
  · exact notSquarefreeFib 2701 73 (by decide) (by norm_num)
  · exact notSquarefreeFib 2943 109 (by decide) (by norm_num)
  · exact notSquarefreeFib 3029 233 (by decide) (by norm_num)
  · exact notSquarefreeFib 3422 59 (by decide) (by norm_num)
  · exact notSquarefreeFib 4378 199 (by decide) (by norm_num)
  · exact notSquarefreeFib 4556 67 (by decide) (by norm_num)
  · exact notSquarefreeFib 4753 97 (by decide) (by norm_num)
  · exact notSquarefreeFib 4970 71 (by decide) (by norm_num)
  · exact notSquarefreeFib 5513 149 (by decide) (by norm_num)
  · exact notSquarefreeFib 6394 139 (by decide) (by norm_num)
  · exact notSquarefreeFib 7868 281 (by decide) (by norm_num)
  · exact notSquarefreeFib 8841 421 (by decide) (by norm_num)
  · exact notSquarefreeFib 9453 137 (by decide) (by norm_num)
  · exact notSquarefreeFib 10712 103 (by decide) (by norm_num)
  · exact notSquarefreeFib 12403 157 (by decide) (by norm_num)
  · exact notSquarefreeFib 13508 307 (by decide) (by norm_num)
  · exact notSquarefreeFib 13546 521 (by decide) (by norm_num)
  · exact notSquarefreeFib 15051 173 (by decide) (by norm_num)
  · exact notSquarefreeFib 16256 127 (by decide) (by norm_num)
  · exact notSquarefreeFib 17030 131 (by decide) (by norm_num)
  · exact notSquarefreeFib 17267 557 (by decide) (by norm_num)
  · exact notSquarefreeFib 18023 269 (by decide) (by norm_num)
  · exact notSquarefreeFib 18721 193 (by decide) (by norm_num)
  · exact notSquarefreeFib 19503 197 (by decide) (by norm_num)
  · exact notSquarefreeFib 20827 353 (by decide) (by norm_num)
  · exact notSquarefreeFib 21206 461 (by decide) (by norm_num)
