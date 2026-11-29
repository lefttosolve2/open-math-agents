import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro n z hn hz hzm hs ha he
  obtain ⟨hzn,hsi⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz2 := ((hs z).mpr rfl).2.1
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) hz2 hsi
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hk : ∀ q : ℕ, q.Prime → q ∣ z ^ n.factorization z → q ∈ ({z} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨edge,_,_,_,_,_,seed,_⟩ := facts hP hk E
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
  obtain ⟨_,_,no5,only5⟩ := setup5 hP hz (by omega) E ha
  have root (k q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hne : q ≠ z)
      (hd : q ∣ 1+z^k) (h : n.factorization z % (2*k) = k) : q ∈ P :=
    seed q hq h2 (by simpa using hne) (hd.trans (one_add_pow_dvd_of_odd_mul h))
  have child (p q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hne : q ≠ z)
      (hd : q ∣ p+1) (h : p ∈ P) : q ∈ P := edge q hq h2 (by simpa using hne) p h hd
  rcases hzm with rfl | rfl | rfl
  · change 64 ∣ n.factorization 11
    by_contra h
    have hp := root 32 257 (by norm_num) (by decide) (by decide) (by decide) (by omega)
    have := only5 257 hp (by decide)
    omega
  · simp only [show (17 : ℕ) ≠ 11 by decide, if_false]
    by_contra h
    rcases (show n.factorization 17 % 64 = 32 ∨ n.factorization 17 % 128 = 64 ∨ n.factorization 17 % 256 = 128 by omega) with h | h | h
    · have hp := root 32 1409 (by norm_num) (by decide) (by decide) (by decide) (by omega)
      exact no5 _ hp (by decide)
    · have hp := root 64 769 (by norm_num) (by decide) (by decide) (by decide) (by omega)
      exact no5 _ hp (by decide)
    · have hp := root 128 3329 (by norm_num) (by decide) (by decide) (by decide) (by omega)
      exact no5 _ hp (by decide)
  · simp only [show (19 : ℕ) ≠ 11 by decide, if_false]
    by_contra h
    rcases (show n.factorization 19 % 64 = 32 ∨ n.factorization 19 % 128 = 64 ∨ n.factorization 19 % 256 = 128 by omega) with h | h | h
    · have hp := root 32 151681 (by norm_num) (by decide) (by decide) (by decide) (by omega)
      have hq := child 151681 149 (by norm_num) (by decide) (by decide) (by decide) hp
      exact no5 _ hq (by decide)
    · have hp := root 64 36097 (by norm_num) (by decide) (by decide) (by decide) (by omega)
      have hq := child 36097 18049 (by norm_num) (by decide) (by decide) (by decide) hp
      exact no5 _ hq (by decide)
    · have hp := root 128 257 (by norm_num) (by decide) (by decide) (by decide) (by omega)
      have := only5 257 hp (by decide)
      omega
