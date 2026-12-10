import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R1
import Mathlib


/-! Each `n ≤ 4000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R1.H1 := by
  intro n h0 h1 hN
  interval_cases n
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, 3, squarefree_one, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, 4, squarefree_one, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 3, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, 5, squarefree_one, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨37, 2, (Nat.prime_iff.mp (by norm_num : Nat.Prime 37)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, 6, squarefree_one, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨73, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨89, 3, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨97, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨89, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, 7, squarefree_one, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨73, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨89, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨97, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨113, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 113)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨181, 2, (Nat.prime_iff.mp (by norm_num : Nat.Prime 181)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨191, 1, (Nat.prime_iff.mp (by norm_num : Nat.Prime 191)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨73, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨193, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 193)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨89, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨97, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨229, 2, (Nat.prime_iff.mp (by norm_num : Nat.Prime 229)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨113, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 113)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨233, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 233)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, 8, squarefree_one, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨137, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 137)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨277, 2, (Nat.prime_iff.mp (by norm_num : Nat.Prime 277)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨257, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 257)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨241, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 241)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨281, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 281)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨193, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 193)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨73, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨209, 7, (by rw [show (209 : ℕ) = 11 * (19) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 11)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 19)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨89, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨97, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨233, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 233)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨113, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 113)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨313, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 313)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨257, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 257)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨137, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 137)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨337, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 337)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨281, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 281)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨353, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 353)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨409, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 409)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨401, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 401)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨313, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 313)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨193, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 193)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨449, 3, (Nat.prime_iff.mp (by norm_num : Nat.Prime 449)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨337, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 337)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨409, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 409)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨353, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 353)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨233, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 233)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨241, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 241)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨503, 1, (Nat.prime_iff.mp (by norm_num : Nat.Prime 503)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, 9, squarefree_one, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨457, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 457)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨281, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 281)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨541, 2, (Nat.prime_iff.mp (by norm_num : Nat.Prime 541)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨433, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨313, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 313)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨449, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 449)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨73, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨337, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 337)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨89, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨97, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨601, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 601)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨113, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 113)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨569, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 569)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨577, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 577)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨137, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 137)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨401, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 401)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨409, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 409)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨641, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 641)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨617, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 617)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨433, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨569, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 569)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨193, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 193)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨457, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 457)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨593, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 593)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨601, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 601)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨673, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 673)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨233, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 233)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨241, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 241)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨757, 2, (Nat.prime_iff.mp (by norm_num : Nat.Prime 757)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨257, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 257)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨521, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 521)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨769, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 769)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨281, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 281)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨673, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 673)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨553, 8, (by rw [show (553 : ℕ) = 7 * (79) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 7)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 79)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨809, 3, (Nat.prime_iff.mp (by norm_num : Nat.Prime 809)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨313, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 313)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨577, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 577)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨809, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 809)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨337, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 337)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨601, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 601)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨353, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 353)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨617, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 617)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨877, 2, (Nat.prime_iff.mp (by norm_num : Nat.Prime 877)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨761, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 761)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨641, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 641)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨393, 9, (by rw [show (393 : ℕ) = 3 * (131) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 131)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨401, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 401)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨409, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 409)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨673, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 673)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨809, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 809)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨433, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨937, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 937)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨449, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 449)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨457, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 457)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨721, 8, (by rw [show (721 : ℕ) = 7 * (103) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 7)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 103)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨857, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 857)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨929, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 929)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨937, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 937)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨881, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 881)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨761, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 761)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, 10, squarefree_one, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨521, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 521)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1033, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1033)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨929, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 929)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1009, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1009)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨569, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 569)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨577, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 577)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨73, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨593, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 593)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨89, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨97, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨617, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 617)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨113, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 113)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1129, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1129)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨641, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 641)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨137, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 137)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1153, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1153)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1049, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1049)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨673, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 673)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨937, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 937)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1193, 3, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1193)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨953, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 953)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨193, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 193)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1097, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1097)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨977, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 977)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1237, 2, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1237)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1217, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1217)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨233, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 233)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨241, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 241)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨761, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 761)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨257, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 257)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1033, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1033)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1289, 3, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1289)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨281, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 281)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1249, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1249)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨809, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 809)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1201, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1201)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨313, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 313)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1217, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1217)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1097, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1097)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨337, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 337)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨857, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 857)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨353, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 353)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1129, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1129)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨881, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 881)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1399, 1, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1399)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1153, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1153)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1289, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1289)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨401, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 401)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨409, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 409)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨929, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 929)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨937, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 937)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨433, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨953, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 953)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨449, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 449)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨457, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 457)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨977, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 977)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1433, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1249, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1249)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1481, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1481)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1009, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1009)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨505, 10, (by rw [show (505 : ℕ) = 5 * (101) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 5)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 101)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1409, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1409)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨521, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 521)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1297, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1297)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1049, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1049)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1553, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1553)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1321, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1321)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1553, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1553)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨569, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 569)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨577, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 577)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1097, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1097)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨593, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 593)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨601, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 601)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1601, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1601)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨617, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 617)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1137, 9, (by rw [show (1137 : ℕ) = 3 * (379) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 379)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨633, 10, (by rw [show (633 : ℕ) = 3 * (211) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 211)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨641, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 641)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1609, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1609)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1553, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1553)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1433, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨673, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 673)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1193, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1193)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1201, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1201)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1657, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1657)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1217, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1217)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1481, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1481)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1489, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1489)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1721, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1721)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1249, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1249)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1753, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1753)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨753, 10, (by rw [show (753 : ℕ) = 3 * (251) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 251)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨761, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 761)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨769, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 769)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1289, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1289)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1297, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1297)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1753, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1753)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1697, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1697)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨809, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 809)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1777, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1777)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1721, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1721)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1601, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1601)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1609, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1609)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1361, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1361)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨857, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 857)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1873, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1873)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1889, 3, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1889)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨881, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 881)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1657, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1657)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1409, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1409)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1801, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1801)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1873, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1873)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1433, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨929, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 929)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨937, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 937)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1457, 9, (by rw [show (1457 : ℕ) = 31 * (47) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 31)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 47)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨953, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 953)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1473, 9, (by rw [show (1473 : ℕ) = 3 * (491) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 491)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1481, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1481)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨977, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 977)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1753, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1753)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1889, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1889)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1993, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1993)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1009, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1009)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1913, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1913)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1, 11, squarefree_one, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1033, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1033)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨17, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1049, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1049)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2017, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2017)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨41, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 41)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2081, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2081)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2089, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2089)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1601, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1601)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨73, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 73)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1873, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1873)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨89, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 89)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨97, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1129, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1129)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨113, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 113)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1657, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1657)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1153, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1153)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨137, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 137)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2129, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2129)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2137, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2137)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1697, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1697)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1193, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1193)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1201, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1201)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1721, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1721)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨193, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 193)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1993, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1993)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2129, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2129)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1753, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1753)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1249, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1249)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨233, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 233)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨241, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 241)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2281, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2281)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨257, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 257)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1289, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1289)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1297, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1297)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨281, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 281)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2081, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2081)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1321, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1321)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2351, 1, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2351)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨313, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 313)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2113, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2113)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨329, 11, (by rw [show (329 : ℕ) = 7 * (47) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 7)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 47)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨337, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 337)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2137, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2137)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨353, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 353)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2153, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2153)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2161, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2161)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1913, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1913)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1409, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1409)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2377, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2377)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨401, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 401)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨409, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 409)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨417, 11, (by rw [show (417 : ℕ) = 3 * (139) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 139)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2441, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2441)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨433, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2473, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2473)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨449, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 449)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨457, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 457)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1489, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1489)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2393, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2393)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2017, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2017)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2281, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2281)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2417, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2417)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2297, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2297)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2557, 2, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2557)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨521, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 521)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1553, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1553)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2521, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2521)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2081, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2081)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2089, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2089)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2593, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2593)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨569, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 569)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨577, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 577)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1609, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1609)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨593, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 593)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨601, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 601)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2593, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2593)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨617, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 617)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2161, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2161)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1657, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1657)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨641, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 641)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2441, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2441)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2689, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2689)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2711, 1, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2711)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨673, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 673)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2473, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2473)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2609, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2609)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1721, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1721)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2689, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2689)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2633, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2633)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2753, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2753)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1753, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1753)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2273, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2273)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2281, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2281)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1777, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1777)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨761, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 761)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨769, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 769)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1801, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1801)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2801, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2801)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2713, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2713)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2593, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2593)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨809, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 809)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2609, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2609)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2617, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2617)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2753, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2753)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2377, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2377)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1873, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1873)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨857, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 857)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1889, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1889)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2857, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2857)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨881, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 881)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1913, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1913)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2689, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2689)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2441, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2441)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2833, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2833)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2713, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2713)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨929, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 929)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨937, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 937)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1969, 10, (by rw [show (1969 : ℕ) = 11 * (179) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 11)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 179)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨953, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 953)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2753, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2753)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1993, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1993)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨977, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 977)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2521, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2521)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2017, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2017)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3041, 3, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3041)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1009, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1009)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3001, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3001)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3041, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3041)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1033, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1033)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2833, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2833)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1049, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1049)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2081, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2081)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2089, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2089)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2609, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2609)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2617, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2617)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2113, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2113)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1097, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1097)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2129, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2129)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2137, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2137)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2657, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2657)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1129, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1129)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2161, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2161)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3191, 1, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3191)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1153, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1153)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2953, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2953)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3089, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3089)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2713, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2713)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3169, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3169)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1193, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1193)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1201, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1201)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3001, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3001)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1217, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1217)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3209, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3209)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3217, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3217)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2777, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2777)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1249, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1249)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2281, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2281)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2801, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2801)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2297, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2297)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3313, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3313)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1289, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1289)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1297, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1297)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2329, 10, (by rw [show (2329 : ℕ) = 17 * (137) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 137)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3329, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3329)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1321, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1321)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3121, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3121)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3257, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3257)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3137, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3137)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2377, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2377)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1361, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1361)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2393, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2393)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3169, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3169)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1385, 11, (by rw [show (1385 : ℕ) = 5 * (277) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 5)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 277)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2417, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2417)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3433, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1409, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1409)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2441, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2441)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3217, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3217)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1433, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3361, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3361)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2473, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2473)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1457, 11, (by rw [show (1457 : ℕ) = 31 * (47) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 31)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 47)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3001, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3001)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3457, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3457)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1481, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1481)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1489, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1489)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2521, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2521)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3041, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3041)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3049, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3049)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3313, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3313)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3449, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3449)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3329, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3329)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3529, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3529)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1553, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1553)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3593, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3593)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2593, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2593)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3593, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3593)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2609, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2609)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2617, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2617)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1601, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1601)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1609, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1609)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2641, 10, (by rw [show (2641 : ℕ) = 19 * (139) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 19)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 139)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3671, 1, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3671)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2657, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2657)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3433, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1649, 11, (by rw [show (1649 : ℕ) = 17 * (97) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 17)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 97)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1657, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1657)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2689, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2689)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3209, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3209)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3217, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3217)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2713, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2713)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1697, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1697)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2729, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2729)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3697, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3697)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1721, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1721)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2753, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2753)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3529, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3529)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3761, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3761)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1753, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1753)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3793, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3793)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1769, 11, (by rw [show (1769 : ℕ) = 29 * (61) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 29)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 61)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1777, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1777)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3769, 6, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3769)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3329, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3329)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1801, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1801)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2833, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2833)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3833, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3833)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3361, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3361)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2857, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2857)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3761, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3761)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3769, 7, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3769)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3889, 4, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3889)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3881, 5, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3881)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1873, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1873)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3673, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3673)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1889, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1889)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3433, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3433)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3697, 8, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3697)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1913, 11, (Nat.prime_iff.mp (by norm_num : Nat.Prime 1913)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨3457, 9, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3457)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2953, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2953)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨1937, 11, (by rw [show (1937 : ℕ) = 13 * (149) by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (Nat.prime_iff.mp (by norm_num : Nat.Prime 13)).squarefree, (Nat.prime_iff.mp (by norm_num : Nat.Prime 149)).squarefree⟩), by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨2969, 10, (Nat.prime_iff.mp (by norm_num : Nat.Prime 2969)).squarefree, by norm_num⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
