import OMAReductions.R_Erdos382_erdos_382_parts_i_R2

/-!
A repeated largest prime forces the whole interval into a single gap between
consecutive primes. We measure the gap at its left endpoint so that the bound
transfers without any loss in the exponent.
-/

namespace OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1

/-- The elementary obstruction to a prime lying in the interval. -/
def H1 : Prop :=
  ∀ u v : ℕ, Erdos382.LargestPrimeRepeated u v →
    ∀ q : ℕ, u ≤ q → q ≤ v → ¬ q.Prime

/-- Subpower gaps between consecutive primes, measured at the smaller prime. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ B : ℕ, ∀ p q : ℕ, B ≤ p → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → (q - p) ^ m ≤ p

/-- Adapt the uniqueness-of-the-multiple argument from
`Erdos382.lt_two_mul_of_largestPrimeRepeated` to any prime in the interval. -/
theorem prime_free : H1 := by
  intro u v h q huq hqv hq
  have hvu := Erdos382.lt_two_mul_of_largestPrimeRepeated h
  obtain ⟨hu, _, _, hdvd⟩ := h
  let s := Finset.Icc u v
  let P := ∏ i ∈ s, i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => by
    have := (Finset.mem_Icc.mp hi).1
    omega
  have hqP : q ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨huq, hqv⟩)
  let p := P.maxPrimeFac
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt P
    (hq.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hqP))
  have hqp : q ≤ p := Nat.le_maxPrimeFac hP hq hqP
  have unique : ∀ i ∈ s, p ∣ i → i = p := by
    rintro i hi ⟨k, rfl⟩
    have hi' := Finset.mem_Icc.mp hi
    by_cases hk : 2 ≤ k
    · have := Nat.mul_le_mul_left p hk
      omega
    · interval_cases k <;> simp_all only [Nat.mul_zero, Nat.mul_one] <;> omega
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp
    (Nat.maxPrimeFac_dvd (n := ∏ j ∈ s, j))
  have hps : p ∈ s := unique i hi hpi ▸ hi
  change p ^ 2 ∣ ∏ j ∈ s, j at hdvd
  rw [pow_two, ← Finset.mul_prod_erase _ _ hps] at hdvd
  obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp
    ((mul_dvd_mul_iff_left hp.ne_zero).mp hdvd)
  exact (Finset.mem_erase.mp hj).1 (unique j (Finset.mem_of_mem_erase hj) hpj)

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_i_R2.H2 := by
  intro free gaps m hm
  obtain ⟨B, hB⟩ := gaps m hm
  obtain ⟨a, ha, hap⟩ := Nat.exists_infinite_primes B
  refine ⟨a, ?_⟩
  intro v hv u h
  let s := (Finset.range (v + 1)).filter Nat.Prime
  have has : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hap⟩
  have hs : s.Nonempty := ⟨a, has⟩
  let p := s.max' hs
  have hpa : a ≤ p := Finset.le_max' s a has
  obtain ⟨hpv', hp⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  have hpv : p ≤ v := Nat.le_of_lt_succ (Finset.mem_range.mp hpv')
  have hpu : p < u := lt_of_not_ge fun hut => free u v h p hut hpv hp
  have ex : ∃ q : ℕ, v < q ∧ q.Prime := Nat.exists_infinite_primes (v + 1)
  let q := Nat.find ex
  have hq : v < q ∧ q.Prime := Nat.find_spec ex
  have consecutive : ∀ r : ℕ, p < r → r < q → ¬ r.Prime := by
    intro r hpr hrq hr
    by_cases hrv : r ≤ v
    · exact hpr.not_ge (Finset.le_max' s r (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hr⟩))
    · exact hrq.not_ge (Nat.find_min' ex ⟨by omega, hr⟩)
  exact (Nat.pow_le_pow_left (show v - u ≤ q - p by omega) m).trans
    ((hB p q (ha.trans hpa) hp hq.2 (hpv.trans_lt hq.1) consecutive).trans hpv)

end OMA.R_Erdos382_erdos_382_parts_i_R2_H2_R1
