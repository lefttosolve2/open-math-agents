import OMAReductions.R_oeis_a337121_R1

open OMA.S_oeis_a337121

private def primeList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

private def p1List : List ℕ :=
  [0, 0, 0, 0, 5, 7, 11, 11, 17, 13, 17, 23, 23, 23, 29, 31, 31, 31, 41, 41, 43, 47, 47, 43, 47,
   53, 59, 59, 67, 59, 61, 71, 73, 71, 83, 79, 83, 89, 89, 97, 97, 103, 101, 113, 107, 101, 107,
   113, 137, 127, 127, 127, 137, 131, 151, 131, 139, 139, 163, 149, 151, 149, 157, 173, 163, 167,
   163, 173, 173, 191, 179, 181, 181, 191, 197, 239, 193, 197, 211, 211, 233, 223, 233, 223, 233,
   269, 239, 227, 233, 233, 239, 241, 241, 251, 263, 263, 269, 271, 271, 269, 281]

private def p2List : List ℕ :=
  [0, 0, 0, 0, 3, 5, 3, 7, 5, 11, 13, 11, 17, 19, 17, 19, 23, 29, 23, 29, 31, 29, 37, 41, 43, 47,
   43, 47, 43, 53, 53, 59, 61, 67, 59, 71, 71, 71, 79, 73, 79, 79, 83, 83, 89, 97, 97, 101, 89,
   103, 107, 109, 107, 113, 103, 127, 127, 131, 113, 131, 137, 137, 139, 137, 151, 149, 157, 163,
   167, 163, 173, 173, 179, 179, 179, 151, 191, 193, 191, 193, 179, 199, 193, 211, 211, 173, 211,
   223, 227, 229, 227, 229, 239, 239, 233, 239, 239, 239, 257, 257, 263]

private lemma nextPrime_step :
    ∀ k : Fin 99, nextPrime (primeList.getD k.val 0) = primeList.getD (k.val + 1) 0 := by
  decide +kernel

private lemma prime0_eq (k : ℕ) (hk : k < 100) :
    prime0 k = primeList.getD k 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change nextPrime (prime0 m) = primeList.getD (m + 1) 0
    rw [ih (by omega)]
    exact nextPrime_step ⟨m, by omega⟩

private lemma check_witness :
    ∀ n : Fin 101, 4 ≤ n.val →
      let p1 := p1List.getD n.val 0
      let p2 := p2List.getD n.val 0
      let pn := primeList.getD (n.val - 1) 0
      p1 < pn ∧ p2 < pn ∧ Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 ≠ 2 ∧ p2 ≠ 2 ∧
        p2 < p1 ∧ p2 < p1 + M (p1 - p2) ∧ p1 + p2 = pn + M (p1 - p2) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a337121_R1.H1 := by
  intro n hlo hhi
  have hpr : pr n = primeList.getD (n - 1) 0 := prime0_eq (n - 1) (by omega)
  have hw := check_witness ⟨n, by omega⟩ hlo
  dsimp only at hw
  rcases hw with ⟨hp1lt, hp2lt, hp1, hp2, hne1, hne2, hlt, hltM, heq⟩
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨(p1List.getD n 0, p2List.getD n 0), ?_⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range, hpr]
  exact ⟨⟨hp1lt, hp2lt⟩, hp1, hp2, hne1, hne2, hlt, hltM, heq⟩
