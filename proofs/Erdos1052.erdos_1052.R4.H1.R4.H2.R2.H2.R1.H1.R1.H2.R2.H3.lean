import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R2

/-! Count exceptional edges by their source in a chain of odd primes. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1_H2_R2.H3 := by
  intro l
  induction l with
  | nil => simp
  | cons p t ih =>
    intro primes chain
    cases t with
    | nil => simp
    | cons q t =>
      have hp := primes p (by simp)
      have hq := primes q (by simp)
      have oddp := hp.1.eq_two_or_odd.resolve_left hp.2
      have double : p + 1 = 2 * ((p + 1) / 2) := by omega
      have hd : q ∣ p + 1 := (List.isChain_cons_cons.mp chain).1
      have bound := ih (fun r hr => primes r (List.mem_cons_of_mem p hr))
        (List.isChain_cons_cons.mp chain).2
      have charge (he : p + 1 ≠ 2 * q) :
          p % 4 = 3 ∨ (p % 4 = 1 ∧ ¬ Nat.Prime ((p + 1) / 2)) := by
        by_cases h : p % 4 = 3
        · exact Or.inl h
        refine Or.inr ⟨by omega, ?_⟩
        intro half
        rw [double] at hd
        rcases hq.1.dvd_mul.mp hd with htwo | hhalf
        · exact hq.2 ((Nat.prime_dvd_prime_iff_eq hq.1 Nat.prime_two).mp htwo)
        · have eq := (Nat.prime_dvd_prime_iff_eq hq.1 half).mp hhalf
          exact he (by omega)
      change (((p, q) :: (q :: t).zip t).filter _).length ≤
        ((p :: q :: t).filter _).length + ((p :: q :: t).filter _).length
      rw [List.filter_cons, List.filter_cons, List.filter_cons]
      clear double
      split_ifs <;> simp only [List.length_cons, decide_eq_true_eq,
        decide_not, Bool.not_eq_true', decide_eq_false_iff_not, List.tail_cons] at * <;> grind
