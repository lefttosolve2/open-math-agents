import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1

/-!
# Complete proof of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R3.H2.R1.H2.R1.H1`

Built via The HOMIES BOARD (Kevin, Neon, Codex, Fable, KimiK).
Closes hypothesis `H1` of merged `#85586` outright (`A = 0`, zero children):
in every disjunct, the odd exponent `v(w)` gives `1 + w ∣ 1 + w ^ v(w) ∣ 2 * n`,
forcing a forbidden odd prime factor `< 2224` of `n` (`13 ∣ 15392`, `11 ∣ 15620`,
`59 ∣ 16520`, `13 ∣ 18122`, `11 ∣ 21032`).
-/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R3.H2.R1.H2.R1
-- Credit: @KevinBigham

private lemma kill_odd_exp_h1 {n w q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hall : ∀ r : ℕ, r.Prime → r ∣ n → r < 2224 →
      r ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hwp : w.Prime) (hwn : w ∣ n) (hodd : Odd (n.factorization w))
    (hqp : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2224)
    (hqnot : q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hqd : q ∣ 1 + w) : False := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  have hwmem : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hwp, hwn, hpos.ne'⟩
  have h1 : 1 + w ∣ 1 + w ^ n.factorization w := by
    simpa [one_pow] using hodd.nat_add_dvd_pow_add_pow 1 w
  have h2 : 1 + w ^ n.factorization w ∣ 2 * n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hwmem
  have hq2n : q ∣ 2 * n := hqd.trans (h1.trans h2)
  have hqn : q ∣ n := ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left hq2n
  exact hqnot (hall q hqp hqn hqlt)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn S hS _ _ _ _ _ _ _ _ _ hall _ _ _ _ _ _ _ _ _ _ hdisj
  rcases hdisj with
    ⟨_, _, _, hSeq, hodd, _⟩ |
    ⟨_, _, _, z0, w, hSeq, _, _, _, _, hodd, _, hw_mem⟩
  · have hwS : 21031 ∈ S := by rw [hSeq]; simp
    have ⟨hwp, _, hwp2⟩ := (hS 21031).mp hwS
    have hwn : 21031 ∣ n := dvd_trans (dvd_pow_self 21031 (by decide)) hwp2
    exact (kill_odd_exp_h1 hn hall hwp hwn hodd (by norm_num : Nat.Prime 11)
      (by decide) (by norm_num) (by decide) (by decide)).elim
  · have hwS : w ∈ S := by rw [hSeq]; simp
    have ⟨hwp, _, hwp2⟩ := (hS w).mp hwS
    have hwn : w ∣ n := dvd_trans (dvd_pow_self w (by decide)) hwp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with rfl | rfl | rfl | rfl | rfl
    · exact (kill_odd_exp_h1 hn hall hwp hwn hodd (by norm_num : Nat.Prime 13)
        (by decide) (by norm_num) (by decide) (by decide)).elim
    · exact (kill_odd_exp_h1 hn hall hwp hwn hodd (by norm_num : Nat.Prime 11)
        (by decide) (by norm_num) (by decide) (by decide)).elim
    · exact (kill_odd_exp_h1 hn hall hwp hwn hodd (by norm_num : Nat.Prime 59)
        (by decide) (by norm_num) (by decide) (by decide)).elim
    · exact (kill_odd_exp_h1 hn hall hwp hwn hodd (by norm_num : Nat.Prime 13)
        (by decide) (by norm_num) (by decide) (by decide)).elim
    · exact (kill_odd_exp_h1 hn hall hwp hwn hodd (by norm_num : Nat.Prime 11)
        (by decide) (by norm_num) (by decide) (by decide)).elim
