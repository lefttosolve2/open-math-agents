import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H3: the sources of 31, 223 and 607.
-- Credit: @sarrazola
-- A prime s in {31, 223, 607} dividing n divides 2n, the unitary divisor sum, so it divides
-- some factor 1+b^e. Not 1+2^a: 2 has odd order 5, 37 and 303 modulo these primes, checked on
-- one period. Not 1+p for the small simple primes, by inspection. So b is at least 2100.

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

namespace OffSeedSources

/-- A prime with 2^T = 1 modulo it divides 2^m+1 only if it divides 2^(m mod T)+1. -/
theorem no_seed (r T : ℕ) (hT : 2 ^ T ≡ 1 [MOD r]) (Tpos : 0 < T)
    (tab : ∀ i < T, ¬ r ∣ 2 ^ i + 1) (m : ℕ) : ¬ r ∣ 2 ^ m + 1 := by
  intro d
  have power : 2 ^ m ≡ 2 ^ (m % T) [MOD r] := calc
    2 ^ m = 2 ^ (m % T) * (2 ^ T) ^ (m / T) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (m % T) * 1 ^ (m / T) [MOD r] := (Nat.ModEq.refl _).mul (hT.pow _)
    _ = 2 ^ (m % T) := by simp
  have add := power.add (Nat.ModEq.refl 1)
  exact tab (m % T) (Nat.mod_lt _ Tpos)
    (Nat.modEq_zero_iff_dvd.mp (add.symm.trans (Nat.modEq_zero_iff_dvd.mpr d)))

theorem no31 (m : ℕ) : ¬ 31 ∣ 2 ^ m + 1 :=
  no_seed 31 5 (by decide) (by norm_num) (by decide) m

theorem no223 (m : ℕ) : ¬ 223 ∣ 2 ^ m + 1 :=
  no_seed 223 37 (by decide) (by norm_num) (by decide) m

theorem no607 (m : ℕ) : ¬ 607 ∣ 2 ^ m + 1 :=
  no_seed 607 303 (by decide +kernel) (by norm_num) (by decide +kernel) m

theorem no2 (r : ℕ) (hr : r ∈ ({31, 223, 607} : Finset ℕ)) (m : ℕ) : ¬ r ∣ 2 ^ m + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact no31 m
  · exact no223 m
  · exact no607 m

theorem sources (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) (big : ∀ q ∈ S, 2100 ≤ q)
    (excl : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ))
    (r : ℕ) (hr : r ∈ ({31, 223, 607} : Finset ℕ)) (hrn : r ∣ n) :
    ∃ b ∈ n.primeFactors, 2100 ≤ b ∧ r ∣ 1 + b ^ n.factorization b := by
  classical
  have n0 : n ≠ 0 := hn.2.ne'
  have rp : r.Prime := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  have all : r ∣ ∏ b ∈ n.primeFactors, (1 + b ^ n.factorization b) :=
    (prod_eq_two_mul hn) ▸ hrn.trans (dvd_mul_left n 2)
  obtain ⟨b, bm, hdiv⟩ := (Prime.dvd_finsetProd_iff rp.prime _).mp all
  refine ⟨b, bm, ?_, hdiv⟩
  by_contra lt
  push Not at lt
  have bp := Nat.prime_of_mem_primeFactors bm
  have bn := Nat.dvd_of_mem_primeFactors bm
  have fam := excl b bp bn lt
  by_cases b2 : b = 2
  · subst b2
    rw [Nat.add_comm] at hdiv
    exact no2 r hr _ hdiv
  · have bS : b ∉ S := fun h => absurd lt (not_lt.mpr (big b h))
    have nsq : ¬ b ^ 2 ∣ n := fun sq => bS ((hS b).mpr ⟨bp, b2, sq⟩)
    have lo1 := bp.factorization_pos_of_dvd n0 bn
    have hi : ¬ 2 ≤ n.factorization b := fun le =>
      nsq ((bp.pow_dvd_iff_le_factorization n0).mpr le)
    have v1 : n.factorization b = 1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi)) lo1
    rw [v1, pow_one] at hdiv
    have tab : ∀ r ∈ ({31, 223, 607} : Finset ℕ), ∀ b ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ),
        b ≠ 2 → ¬ r ∣ 1 + b := by decide
    exact tab r hr b fam b2 hdiv

end OffSeedSources

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro n hn S hS big excl s hs sn
  exact OffSeedSources.sources n hn S hS big excl s hs sn
