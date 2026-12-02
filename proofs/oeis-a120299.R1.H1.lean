import OMAReductions.R_oeis_a120299_R1
-- Step oeis-a120299.R1.H1: hypothesis H1 of reduction oeis-a120299.R1
-- Credit: @ehsanmok
-- For 2 <= n <= 20, b n = c n * g with g dividing (n - 1)!, and c n has a prime factor q >= n.
-- The primes of g are below n, so the greatest prime factor of b n is that of c n.

namespace OMA.Aoeis_a120299Tab

open OMA.S_oeis_a120299

theorem key (B C q n : ℕ) (hC : 0 < C) (hg0 : 0 < B / C) (hB : C * (B / C) = B)
    (hg : (n - 1).factorial % (B / C) = 0) (hq : q.Prime) (hqC : C % q = 0) (hnq : n ≤ q) :
    gpf B = gpf C := by
  unfold gpf
  rw [← hB, Nat.primeFactors_mul hC.ne' hg0.ne', Finset.sup_union]
  apply sup_eq_left.mpr
  have hle : (B / C).primeFactors.sup id ≤ n - 1 := by
    apply Finset.sup_le
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ (n - 1).factorial :=
      (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mod_eq_zero hg)
    exact (hpp.dvd_factorial).mp hpd
  have hqle : q ≤ C.primeFactors.sup id :=
    Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq, Nat.dvd_of_mod_eq_zero hqC, hC.ne'⟩)
  omega

end OMA.Aoeis_a120299Tab

open OMA.S_oeis_a120299 OMA.Aoeis_a120299Tab

theorem OMA.solution : OMA.R_oeis_a120299_R1.H1 := by
  intro n h2 h20
  interval_cases n
  · show gpf (b 2) = gpf (c 2)
    rw [show b 2 = 3 by decide +kernel, show c 2 = 3 by decide +kernel]
  · show gpf (b 3) = gpf (c 3)
    rw [show b 3 = 11 by decide +kernel, show c 3 = 11 by decide +kernel]
  · show gpf (b 4) = gpf (c 4)
    rw [show b 4 = 50 by decide +kernel, show c 4 = 25 by decide +kernel]
    exact key 50 25 5 4 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 5) = gpf (c 5)
    rw [show b 5 = 274 by decide +kernel, show c 5 = 137 by decide +kernel]
    exact key 274 137 137 5 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 6) = gpf (c 6)
    rw [show b 6 = 1764 by decide +kernel, show c 6 = 147 by decide +kernel]
    exact key 1764 147 7 6 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 7) = gpf (c 7)
    rw [show b 7 = 13068 by decide +kernel, show c 7 = 363 by decide +kernel]
    exact key 13068 363 11 7 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 8) = gpf (c 8)
    rw [show b 8 = 109584 by decide +kernel, show c 8 = 761 by decide +kernel]
    exact key 109584 761 761 8 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 9) = gpf (c 9)
    rw [show b 9 = 1026576 by decide +kernel, show c 9 = 7129 by decide +kernel]
    exact key 1026576 7129 7129 9 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 10) = gpf (c 10)
    rw [show b 10 = 10628640 by decide +kernel, show c 10 = 7381 by decide +kernel]
    exact key 10628640 7381 11 10 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 11) = gpf (c 11)
    rw [show b 11 = 120543840 by decide +kernel, show c 11 = 83711 by decide +kernel]
    exact key 120543840 83711 97 11 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 12) = gpf (c 12)
    rw [show b 12 = 1486442880 by decide +kernel, show c 12 = 86021 by decide +kernel]
    exact key 1486442880 86021 13 12 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 13) = gpf (c 13)
    rw [show b 13 = 19802759040 by decide +kernel, show c 13 = 1145993 by decide +kernel]
    exact key 19802759040 1145993 29 13 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 14) = gpf (c 14)
    rw [show b 14 = 283465647360 by decide +kernel, show c 14 = 1171733 by decide +kernel]
    exact key 283465647360 1171733 1049 14 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 15) = gpf (c 15)
    rw [show b 15 = 4339163001600 by decide +kernel, show c 15 = 1195757 by decide +kernel]
    exact key 4339163001600 1195757 29 15 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 16) = gpf (c 16)
    rw [show b 16 = 70734282393600 by decide +kernel, show c 16 = 2436559 by decide +kernel]
    exact key 70734282393600 2436559 17 16 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 17) = gpf (c 17)
    rw [show b 17 = 1223405590579200 by decide +kernel, show c 17 = 42142223 by decide +kernel]
    exact key 1223405590579200 42142223 37 17 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 18) = gpf (c 18)
    rw [show b 18 = 22376988058521600 by decide +kernel, show c 18 = 42822903 by decide +kernel]
    exact key 22376988058521600 42822903 19 18 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 19) = gpf (c 19)
    rw [show b 19 = 431565146817638400 by decide +kernel, show c 19 = 275295799 by decide +kernel]
    exact key 431565146817638400 275295799 37 19 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
  · show gpf (b 20) = gpf (c 20)
    rw [show b 20 = 8752948036761600000 by decide +kernel, show c 20 = 279175675 by decide +kernel]
    exact key 8752948036761600000 279175675 11167027 20 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
