import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H1_R1

/-! Locate the factor supplying q and cancel it from the residual balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H1_R1_H2_R1

-- Choose a prime divisor of the fixed numerator for this exponent.
-- After division, the equation has no q factor on the denominator side.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ (a d p r k : ℕ) (T : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      let q := u / d
      5 ≤ a → d ∣ u → q.Prime → 1 + q = k * (p * r) →
      T.Nonempty → (∀ s ∈ T, s.Prime ∧ ¬ s ∣ b) →
      p.Prime → r.Prime → p ≠ r → p < q → r < q →
      ¬ p ∣ b → ¬ r ∣ b → ¬ q ∣ b → p ∉ T → r ∉ T → q ∉ T →
      k = 2 ^ (1 + q).factorization 2 →
      d * k * (1 + p) * (1 + r) * (∏ s ∈ T, (1 + s)) =
        (2 * b) * ∏ s ∈ T, s → min p r ≤ B

-- Contract a further support prime t = m*q - 1 along the edge t to q.
-- V omits t as well as the original triple.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ (a m p r k : ℕ) (V : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      let q := k * (p * r) - 1
      let t := m * q - 1
      5 ≤ a → 0 < m → t.Prime → ¬ t ∣ b → t ∉ V →
      (∀ s ∈ V, s.Prime ∧ ¬ s ∣ b) → p.Prime → r.Prime → q.Prime →
      p ≠ r → p < q → r < q → ¬ p ∣ b → ¬ r ∣ b → ¬ q ∣ b →
      p ∉ insert t V → r ∉ insert t V → q ∉ insert t V →
      ¬ q ∣ u → k = 2 ^ (1 + q).factorization 2 →
      u * k * (1 + p) * (1 + r) * m * (∏ s ∈ V, (1 + s)) =
        (2 * b) * t * ∏ s ∈ V, s → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H1_R1.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨B, hB⟩ := h1 c hc hpow
  obtain ⟨C, hC⟩ := h2 c hc hpow
  refine ⟨max B C, ?_⟩
  intro a T p r k b u q ha hne hsub hT hp hr hq hpr hpq hrq hqu hpb hrb hqb
    hpT hrT hqT hk _ _ _ _ _ he
  have hkp : 0 < k := hk ▸ pow_pos (by decide) _
  have hprod : 0 < k * (p * r) := Nat.mul_pos hkp (Nat.mul_pos hp.pos hr.pos)
  have hshift : 1 + q = k * (p * r) := by dsimp [q]; omega
  by_cases hu : q ∣ u
  · obtain ⟨d, hd⟩ := hu
    have hu0 : 0 < u := lt_of_lt_of_le hq.pos hqu
    have hd0 : 0 < d := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hd; omega
    have hdiv : u / d = q := by rw [hd, Nat.mul_div_cancel _ hd0]
    have hh := hB a d p r k T
    dsimp only at hh
    rw [hdiv] at hh
    have hdu : d ∣ u := hd.symm ▸ dvd_mul_left d q
    apply le_trans (hh ha hdu hq hshift hne hT hp hr hpr hpq hrq
      hpb hrb hqb hpT hrT hqT hk ?_) (le_max_left _ _)
    change d * k * (1 + p) * (1 + r) * (∏ s ∈ T, (1 + s)) = 2 * b * ∏ s ∈ T, s
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [hd] at he
    calc
      _ = q * d * k * (1 + p) * (1 + r) * (∏ s ∈ T, (1 + s)) := by ac_rfl
      _ = _ := he.trans (by ac_rfl)
  · have hq2 : q ≠ 2 := by have := hp.two_le; omega
    have hqk : ¬ q ∣ k := by
      rw [hk]
      exact fun h => hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h)).symm
    have hsmall (x : ℕ) (hx : x.Prime) (hlt : x < q) : ¬ q ∣ 1 + x := by
      intro hd
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + x) hd
      have heq : q = 1 + x := by omega
      have hx2 : x ≠ 2 := by
        intro hx2
        have hq3 : q = 3 := by omega
        have := hp.two_le
        have := hr.two_le
        omega
      have hoe := hx.odd_of_ne_two hx2
      have hoq := hq.odd_of_ne_two hq2
      obtain ⟨i, hi⟩ := hoe
      obtain ⟨j, hj⟩ := hoq
      omega
    have hd : q ∣ u * k * (1 + p) * (1 + r) * (∏ s ∈ T, (1 + s)) := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
    simp only [hq.dvd_mul, hu, hqk, hsmall p hp hpq, hsmall r hr hrq, false_or] at hd
    obtain ⟨t, ht, m, hm⟩ := (hq.prime.dvd_finsetProd_iff (fun s : ℕ => 1 + s)).mp hd
    have hm' : m * q = 1 + t := (Nat.mul_comm ..).trans hm.symm
    have hmt : m * q - 1 = t := by omega
    have hm0 : 0 < m := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hm'; omega
    have hh := hC a m p r k (T.erase t)
    dsimp only at hh
    change m * (k * (p * r) - 1) - 1 = t at hmt
    rw [hmt, Finset.insert_erase ht] at hh
    apply le_trans (hh ha hm0 (hT t ht).1 (hT t ht).2 (Finset.notMem_erase t T)
      (fun s hs => hT s (Finset.mem_of_mem_erase hs)) hp hr hq hpr hpq hrq hpb hrb hqb
      hpT hrT hqT hu hk ?_) (le_max_right _ _)
    rw [← Finset.mul_prod_erase T (fun s : ℕ => 1 + s) ht,
      ← Finset.mul_prod_erase T (fun s : ℕ => s) ht] at he
    rw [hm] at he
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    change q * (u * k * (1 + p) * (1 + r) * m * (∏ s ∈ T.erase t, (1 + s))) =
      q * (2 * b * t * ∏ s ∈ T.erase t, s)
    calc
      _ = u * k * (1 + p) * (1 + r) * (q * m * ∏ s ∈ T.erase t, (1 + s)) := by ac_rfl
      _ = _ := he.trans (by ac_rfl)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H1_R1_H2_R1
