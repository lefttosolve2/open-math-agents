import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R4.H1.R1.H1.R1.H2: powers of distinct primes, each at most M, have a product dividing M! (each divides M! and they are pairwise coprime)
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H1_R1.H2 := by
  intro M E e hp hle
  induction E using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    have hq : q.Prime := hp q (Finset.mem_insert_self q s)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro q' hq'
      have hq'p : q'.Prime := hp q' (Finset.mem_insert_of_mem hq')
      have hne : q ≠ q' := fun h => hqs (h ▸ hq')
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hq'p).mpr hne)
    · exact Nat.dvd_factorial (pow_pos hq.pos _) (hle q (Finset.mem_insert_self q s))
    · exact ih (fun q' hq' => hp q' (Finset.mem_insert_of_mem hq'))
        (fun q' hq' => hle q' (Finset.mem_insert_of_mem hq'))
