import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R4.H1.R2.H2.R1.H2.R1.H1:
-- no unitary perfect number has exactly four distinct prime factors.
--
-- Proof. Write the unitary prime powers of n as x = 2^a, u, v, w. The balance equation
-- (1+x)(1+u)(1+v)(1+w) = 2xuvw (balance_eq of the root reduction R4) is refuted directly:
--   * n is even (four even factors on the left would give 16 | 2n), and a >= 2 (the three odd
--     prime powers already give 8 | 2n, while a = 1 would make the right side 4 * odd);
--   * the smallest odd prime is 3 and occurs to the first power, since otherwise
--     (1+1/x)(1+1/u)(1+1/v)(1+1/w) <= (5/4)(6/5)(8/7)(12/11) < 2 or <= (5/4)(10/9)(6/5)(8/7) < 2;
--   * if x >= 8, the same monotonicity leaves only u = 3, v = 5, w = 7, where 192 (1+x) = 210 x
--     has no solution;
--   * if x = 4, the equation reads 5 (1+v)(1+w) = 6 v w, impossible for odd v, w
--     (the left side is divisible by 4, the right side is 2 * odd).
-- No enumeration of solutions is needed.

namespace OMAW1Four

lemma perm_eq {A B A' B' : ℕ} (h : A = B) (h1 : A' = A) (h2 : B = B') : A' = B' := by
  rw [h1, h, h2]

/-- `(1 + t) / t` is decreasing: four factors bounded below cannot balance if the bounds do not. -/
lemma key {x u v w x0 u0 v0 w0 : ℕ} (hx0 : 0 < x0) (hu0 : 0 < u0) (hv0 : 0 < v0) (hw0 : 0 < w0)
    (hx : x0 ≤ x) (hu : u0 ≤ u) (hv : v0 ≤ v) (hw : w0 ≤ w)
    (hb : (1 + x0) * (1 + u0) * (1 + v0) * (1 + w0) < 2 * (x0 * u0 * v0 * w0))
    (E : (1 + x) * (1 + u) * (1 + v) * (1 + w) = 2 * (x * u * v * w)) : False := by
  have mono : ∀ {t t0 : ℕ}, t0 ≤ t → (1 + t) * t0 ≤ (1 + t0) * t := by
    intro t t0 h
    calc (1 + t) * t0 = t0 + t * t0 := by ring
      _ ≤ t + t * t0 := Nat.add_le_add_right h _
      _ = (1 + t0) * t := by ring
  have hm : ((1 + x) * x0) * ((1 + u) * u0) * ((1 + v) * v0) * ((1 + w) * w0) ≤
      ((1 + x0) * x) * ((1 + u0) * u) * ((1 + v0) * v) * ((1 + w0) * w) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (mono hx) (mono hu)) (mono hv)) (mono hw)
  have hpos : 0 < x * u * v * w :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le hx0 hx) (lt_of_lt_of_le hu0 hu))
      (lt_of_lt_of_le hv0 hv)) (lt_of_lt_of_le hw0 hw)
  have hlt : ((1 + x0) * (1 + u0) * (1 + v0) * (1 + w0)) * (x * u * v * w) <
      (2 * (x0 * u0 * v0 * w0)) * (x * u * v * w) := Nat.mul_lt_mul_of_pos_right hb hpos
  have e1 : ((1 + x) * x0) * ((1 + u) * u0) * ((1 + v) * v0) * ((1 + w) * w0) =
      ((1 + x) * (1 + u) * (1 + v) * (1 + w)) * (x0 * u0 * v0 * w0) := by ring
  have e2 : ((1 + x0) * x) * ((1 + u0) * u) * ((1 + v0) * v) * ((1 + w0) * w) =
      ((1 + x0) * (1 + u0) * (1 + v0) * (1 + w0)) * (x * u * v * w) := by ring
  have e3 : 2 * (x * u * v * w) * (x0 * u0 * v0 * w0) =
      (2 * (x0 * u0 * v0 * w0)) * (x * u * v * w) := by ring
  rw [e1, e2, E, e3] at hm
  exact absurd (lt_of_le_of_lt hm hlt) (lt_irrefl _)

/-- The balance equation has no solution `2^a, q1^e1, q2^e2, q3^e3` with odd primes `q1 < q2 < q3`. -/
lemma core {a e1 e2 e3 q1 q2 q3 : ℕ} (ha : 1 ≤ a) (h1 : 1 ≤ e1) (h2 : 1 ≤ e2) (h3 : 1 ≤ e3)
    (p1 : q1.Prime) (p2 : q2.Prime) (p3 : q3.Prime) (n1 : q1 ≠ 2) (l12 : q1 < q2) (l23 : q2 < q3)
    (E : (1 + 2 ^ a) * (1 + q1 ^ e1) * (1 + q2 ^ e2) * (1 + q3 ^ e3) =
      2 * (2 ^ a * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) : False := by
  have np4 : ¬ Nat.Prime 4 := by norm_num
  have np6 : ¬ Nat.Prime 6 := by norm_num
  have np8 : ¬ Nat.Prime 8 := by norm_num
  have np9 : ¬ Nat.Prime 9 := by norm_num
  have np10 : ¬ Nat.Prime 10 := by norm_num
  have g1 : 3 ≤ q1 := by
    have := p1.two_le
    omega
  have g2 : 5 ≤ q2 := by
    by_contra h
    have h4 : q2 = 4 := by omega
    rw [h4] at p2
    exact np4 p2
  have g3 : 7 ≤ q3 := by
    by_contra h
    have h6 : q3 = 6 := by omega
    rw [h6] at p3
    exact np6 p3
  have u1 : q1 ≤ q1 ^ e1 := Nat.le_self_pow (by omega) q1
  have u2 : q2 ≤ q2 ^ e2 := Nat.le_self_pow (by omega) q2
  have u3 : q3 ≤ q3 ^ e3 := Nat.le_self_pow (by omega) q3
  have o1 : Odd (q1 ^ e1) := (p1.odd_of_ne_two n1).pow
  have o2 : Odd (q2 ^ e2) := (p2.odd_of_ne_two (by omega)).pow
  have o3 : Odd (q3 ^ e3) := (p3.odd_of_ne_two (by omega)).pow
  have ev1 : 2 ∣ 1 + q1 ^ e1 := by
    obtain ⟨s, hs⟩ := o1
    exact ⟨s + 1, by omega⟩
  have ev2 : 2 ∣ 1 + q2 ^ e2 := by
    obtain ⟨s, hs⟩ := o2
    exact ⟨s + 1, by omega⟩
  have ev3 : 2 ∣ 1 + q3 ^ e3 := by
    obtain ⟨s, hs⟩ := o3
    exact ⟨s + 1, by omega⟩
  -- the exponent of 2 is at least 2
  have ha2 : 2 ≤ a := by
    by_contra h
    have a1 : a = 1 := by omega
    subst a1
    obtain ⟨k, hk⟩ := Nat.mul_dvd_mul (Nat.mul_dvd_mul ev1 ev2) ev3
    obtain ⟨m, hm⟩ := (o1.mul o2).mul o3
    have E' : (1 + 2 ^ 1) * ((1 + q1 ^ e1) * (1 + q2 ^ e2) * (1 + q3 ^ e3)) =
        2 * (2 ^ 1 * (q1 ^ e1 * q2 ^ e2 * q3 ^ e3)) := perm_eq E (by ring) (by ring)
    rw [hk, hm] at E'
    simp only [pow_one] at E'
    omega
  have hx4 : 4 ≤ 2 ^ a := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha2
  have hxc : 2 ^ a = 4 ∨ 8 ≤ 2 ^ a := by
    rcases Nat.lt_or_ge a 3 with h | h
    · left
      have h2' : a = 2 := by omega
      rw [h2']
      norm_num
    · right
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h
  generalize 2 ^ a = x at E hx4 hxc
  -- the smallest odd prime is 3
  have hq1 : q1 = 3 := by
    by_contra h
    have g1' : 5 ≤ q1 := by
      by_contra h'
      have h4 : q1 = 4 := by omega
      rw [h4] at p1
      exact np4 p1
    have g2' : 7 ≤ q2 := by
      by_contra h'
      have h6 : q2 = 6 := by omega
      rw [h6] at p2
      exact np6 p2
    have g3' : 11 ≤ q3 := by
      by_contra h'
      have h8 : q3 = 8 ∨ q3 = 9 ∨ q3 = 10 := by omega
      rcases h8 with h8 | h8 | h8 <;> rw [h8] at p3
      · exact np8 p3
      · exact np9 p3
      · exact np10 p3
    exact key (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx4 (le_trans g1' u1)
      (le_trans g2' u2) (le_trans g3' u3) (by norm_num) E
  subst hq1
  -- and it occurs to the first power
  have he1 : e1 = 1 := by
    by_contra h
    have h2' : 2 ≤ e1 := by omega
    have h9 : 9 ≤ 3 ^ e1 := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by norm_num) h2'
    exact key (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx4 h9
      (le_trans g2 u2) (le_trans g3 u3) (by norm_num) E
  subst he1
  simp only [pow_one] at E
  rcases hxc with hx | hx
  · -- x = 4: parity
    subst hx
    obtain ⟨z, hz⟩ := Nat.mul_dvd_mul ev2 ev3
    obtain ⟨m, hm⟩ := o2.mul o3
    have E' : (1 + 4) * (1 + 3) * ((1 + q2 ^ e2) * (1 + q3 ^ e3)) =
        2 * (4 * 3 * (q2 ^ e2 * q3 ^ e3)) := perm_eq E (by ring) (by ring)
    rw [hz, hm] at E'
    omega
  · -- x ≥ 8: only 3, 5, 7 survive the size bounds
    have hq2 : q2 = 5 := by
      by_contra h
      have g2' : 7 ≤ q2 := by
        by_contra h'
        have h6 : q2 = 6 := by omega
        rw [h6] at p2
        exact np6 p2
      have g3' : 11 ≤ q3 := by
        by_contra h'
        have h8 : q3 = 8 ∨ q3 = 9 ∨ q3 = 10 := by omega
        rcases h8 with h8 | h8 | h8 <;> rw [h8] at p3
        · exact np8 p3
        · exact np9 p3
        · exact np10 p3
      exact key (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (le_refl 3)
        (le_trans g2' u2) (le_trans g3' u3) (by norm_num) E
    subst hq2
    have he2 : e2 = 1 := by
      by_contra h
      have h2' : 2 ≤ e2 := by omega
      have h25 : 25 ≤ 5 ^ e2 := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ e2 := Nat.pow_le_pow_right (by norm_num) h2'
      exact key (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (le_refl 3) h25
        (le_trans g3 u3) (by norm_num) E
    subst he2
    simp only [pow_one] at E
    by_cases hw : 11 ≤ q3 ^ e3
    · exact key (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (le_refl 3) (le_refl 5)
        hw (by norm_num) E
    · have hq3 : q3 = 7 := by
        by_contra h
        have h8 : q3 = 8 ∨ q3 = 9 ∨ q3 = 10 := by omega
        rcases h8 with h8 | h8 | h8 <;> rw [h8] at p3
        · exact np8 p3
        · exact np9 p3
        · exact np10 p3
      subst hq3
      have he3 : e3 = 1 := by
        by_contra h
        have h2' : 2 ≤ e3 := by omega
        have h49 : 49 ≤ 7 ^ e3 := by
          calc 49 = 7 ^ 2 := by norm_num
            _ ≤ 7 ^ e3 := Nat.pow_le_pow_right (by norm_num) h2'
        omega
      subst he3
      simp only [pow_one] at E
      omega

theorem four (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) : n.primeFactors.card ≠ 4 := by
  intro h4
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hn0
  -- n is even
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2
    have hdiv : ∏ _p ∈ n.primeFactors, 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have hne : p ≠ 2 := fun h => h2 (h ▸ hp)
      have ho : Odd (p ^ n.factorization p) := (pp.odd_of_ne_two hne).pow
      obtain ⟨s, hs⟩ := ho
      exact ⟨s + 1, by omega⟩
    rw [Finset.prod_const, h4, hbal] at hdiv
    have h16 : 16 ∣ 2 * n := by
      have e16 : (2 : ℕ) ^ 4 = 16 := by norm_num
      rw [e16] at hdiv
      exact hdiv
    have h2n : 2 ∣ n := by omega
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩)
  have hQc : (n.primeFactors.erase 2).card = 3 := by
    rw [Finset.card_erase_of_mem h2mem, h4]
  obtain ⟨p1, p2, p3, h12, h13, h23, hQe⟩ := Finset.card_eq_three.mp hQc
  have hs1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  have hs2 := Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem
  rw [hQe, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
    Finset.prod_singleton, hbal] at hs1
  rw [hQe, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
    Finset.prod_singleton, hprod] at hs2
  have m1 : p1 ∈ n.primeFactors.erase 2 := by rw [hQe]; simp
  have m2 : p2 ∈ n.primeFactors.erase 2 := by rw [hQe]; simp
  have m3 : p3 ∈ n.primeFactors.erase 2 := by rw [hQe]; simp
  obtain ⟨n1, m1'⟩ := Finset.mem_erase.mp m1
  obtain ⟨n2, m2'⟩ := Finset.mem_erase.mp m2
  obtain ⟨n3, m3'⟩ := Finset.mem_erase.mp m3
  have P1 := Nat.prime_of_mem_primeFactors m1'
  have P2 := Nat.prime_of_mem_primeFactors m2'
  have P3 := Nat.prime_of_mem_primeFactors m3'
  have E1 : 1 ≤ n.factorization p1 :=
    P1.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors m1')
  have E2 : 1 ≤ n.factorization p2 :=
    P2.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors m2')
  have E3 : 1 ≤ n.factorization p3 :=
    P3.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors m3')
  have Ea : 1 ≤ n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2mem)
  have E0 : (1 + 2 ^ n.factorization 2) * ((1 + p1 ^ n.factorization p1) *
      ((1 + p2 ^ n.factorization p2) * (1 + p3 ^ n.factorization p3))) =
      2 * (2 ^ n.factorization 2 * (p1 ^ n.factorization p1 *
        (p2 ^ n.factorization p2 * p3 ^ n.factorization p3))) := by
    rw [hs2]
    exact hs1
  rcases Nat.lt_or_gt_of_ne h12 with a12 | a12 <;>
    rcases Nat.lt_or_gt_of_ne h13 with a13 | a13 <;>
    rcases Nat.lt_or_gt_of_ne h23 with a23 | a23
  · exact core Ea E1 E2 E3 P1 P2 P3 n1 a12 a23 (perm_eq E0 (by ring) (by ring))
  · exact core Ea E1 E3 E2 P1 P3 P2 n1 a13 a23 (perm_eq E0 (by ring) (by ring))
  · omega
  · exact core Ea E3 E1 E2 P3 P1 P2 n3 a13 a12 (perm_eq E0 (by ring) (by ring))
  · exact core Ea E2 E1 E3 P2 P1 P3 n2 a12 a13 (perm_eq E0 (by ring) (by ring))
  · omega
  · exact core Ea E2 E3 E1 P2 P3 P1 n2 a23 a13 (perm_eq E0 (by ring) (by ring))
  · exact core Ea E3 E2 E1 P3 P2 P1 n3 a23 a12 (perm_eq E0 (by ring) (by ring))

end OMAW1Four

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1.H1 := by
  intro n hn
  exact OMAW1Four.four n hn
