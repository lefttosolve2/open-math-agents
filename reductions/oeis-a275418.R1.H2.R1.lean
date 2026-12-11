import OMAReductions.R_oeis_a275418_R1

-- Reduction oeis-a275418.R1.H2.R1 of step oeis-a275418.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a275418_R1_H2_R1

open OMA.S_oeis_a275418

private theorem c_two_pow_mul (k m : ℕ) (hm : Odd m) : c (2 ^ k * m) = c m := by
  have hm0 : m ≠ 0 := by
    rw [Nat.odd_iff] at hm
    omega
  unfold c
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hodd⟩
    exact ⟨⟨(hodd.coprime_two_right.pow_right k).dvd_of_dvd_mul_left hd, hm0⟩, hodd⟩
  · rintro ⟨⟨hd, _⟩, hodd⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd _, mul_ne_zero (pow_ne_zero _ (by decide)) hm0⟩,
      hodd⟩

private theorem prime_of_odd_c_eq_two {m : ℕ} (hm : Odd m) (hc : c m = 2) :
    m.Prime := by
  have hm₂ : 2 ≤ m := by
    have hone : c 1 = 1 := by decide +kernel
    by_contra! h
    rw [Nat.odd_iff] at hm
    have h₁ : m = 1 := by omega
    rw [h₁, hone] at hc
    omega
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hp : ({1, m} : Finset ℕ) = m.divisors.filter Odd := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with hd | hd
      · subst d
        exact Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm0, by decide⟩
      · subst d
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors_self m hm0, hm⟩
    · change c m ≤ ({1, m} : Finset ℕ).card
      simp [hc, Ne.symm hm1]
  apply Nat.prime_def.mpr
  refine ⟨hm₂, fun d hd => ?_⟩
  have hodd : Odd d := by
    rcases Nat.even_or_odd d with he | ho
    · exact (hm.not_two_dvd_nat (he.two_dvd.trans hd)).elim
    · exact ho
  have hmem : d ∈ m.divisors.filter Odd :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hm0⟩, hodd⟩
  simpa [← hp] using hmem

private theorem three_mul_pow_of_c_eq_two {m : ℕ} (hm : 0 < m)
    (h₃ : 3 ∣ m) (hc : c m = 2) : ∃ k : ℕ, m = 3 * 2 ^ k := by
  obtain ⟨k, p, hodd, hpm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hm)
  rw [hpm, c_two_pow_mul k p hodd] at hc
  have hp := prime_of_odd_c_eq_two hodd hc
  have hdiv : 3 ∣ p := by
    rw [hpm] at h₃
    exact ((by decide : (3 : ℕ).Coprime 2).pow_right k).dvd_of_dvd_mul_left h₃
  rcases hp.eq_one_or_self_of_dvd 3 hdiv with h | h
  · omega
  · exact ⟨k, by simpa [← h, mul_comm] using hpm⟩

private theorem odd_neighbors (t : ℕ) : Odd (3 * 2 ^ (t + 1) - 1) ∧
    Odd (3 * 2 ^ (t + 1) + 1) := by
  have ht : 0 < 2 ^ t := pow_pos (by decide) _
  simp only [Nat.odd_iff, pow_succ]
  omega

def H1 : Prop :=
  {k : ℕ | (3 * 2 ^ (k + 2) - 1).Prime ∧ (3 * 2 ^ (k + 2) + 1).Prime}.Finite

def H2 : Prop :=
  {k : ℕ | (3 * 2 ^ (k + 1) + 1).Prime ∧ (3 * 2 ^ (k + 2) + 1).Prime}.Finite

def H3 : Prop :=
  {k : ℕ | (3 * 2 ^ (k + 1) - 1).Prime ∧ (3 * 2 ^ (k + 2) - 1).Prime}.Finite

theorem main : H1 → H2 → H3 → OMA.R_oeis_a275418_R1.H2 := by
  intro h₁ h₂ h₃
  unfold H1 at h₁
  unfold H2 at h₂
  unfold H3 at h₃
  have hEven := h₁.image (fun k => 3 * 2 ^ (k + 2))
  have hPlus := h₂.image (fun k => 3 * 2 ^ (k + 2) + 1)
  have hMinus := h₃.image (fun k => 3 * 2 ^ (k + 2) - 1)
  have hSmall : (Set.Iic (7 : ℕ)).Finite := Set.finite_Iic _
  apply (((hSmall.union hEven).union hPlus).union hMinus).subset
  intro n hn
  change 1 < n ∧ c (n - 1) = 2 ∧ c n = 2 ∧ c (n + 1) = 2 at hn
  rcases hn with ⟨hn, hleft, hmid, hright⟩
  by_cases hsmall : n ≤ 7
  · exact Or.inl (Or.inl (Or.inl hsmall))
  have hthree : 3 ∣ n ∨ 3 ∣ n - 1 ∨ 3 ∣ n + 1 := by omega
  rcases hthree with h | h | h
  · obtain ⟨k, hk⟩ := three_mul_pow_of_c_eq_two (by omega) h hmid
    have hk₂ : 2 ≤ k := by
      by_contra! hklt
      interval_cases k <;> norm_num at hk <;> omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hOdd := odd_neighbors (j + 1)
    rw [hk] at hleft hright
    exact Or.inl (Or.inl (Or.inr ⟨j, ⟨prime_of_odd_c_eq_two hOdd.1 hleft,
      prime_of_odd_c_eq_two hOdd.2 hright⟩, hk.symm⟩))
  · obtain ⟨k, hk⟩ := three_mul_pow_of_c_eq_two (by omega) h hleft
    have hk₂ : 2 ≤ k := by
      by_contra! hklt
      interval_cases k <;> norm_num at hk <;> omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hn_eq : n = 3 * 2 ^ (j + 2) + 1 := by omega
    have hnext : n + 1 = 2 * (3 * 2 ^ (j + 1) + 1) := by
      rw [hn_eq, show j + 2 = (j + 1) + 1 by rfl, pow_succ]
      omega
    rw [hn_eq] at hmid
    have hstrip := c_two_pow_mul 1 _ (odd_neighbors j).2
    rw [pow_one] at hstrip
    rw [hnext, hstrip] at hright
    exact Or.inl (Or.inr ⟨j, ⟨prime_of_odd_c_eq_two (odd_neighbors j).2 hright,
      prime_of_odd_c_eq_two (odd_neighbors (j + 1)).2 hmid⟩, hn_eq.symm⟩)
  · obtain ⟨k, hk⟩ := three_mul_pow_of_c_eq_two (by omega) h hright
    have hk₂ : 2 ≤ k := by
      by_contra! hklt
      interval_cases k <;> norm_num at hk <;> omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hn_eq : n = 3 * 2 ^ (j + 2) - 1 := by omega
    have hprev : n - 1 = 2 * (3 * 2 ^ (j + 1) - 1) := by
      have hpow : 0 < (2 : ℕ) ^ (j + 1) := pow_pos (by decide) _
      rw [hn_eq, show j + 2 = (j + 1) + 1 by rfl, pow_succ]
      omega
    rw [hn_eq] at hmid
    have hstrip := c_two_pow_mul 1 _ (odd_neighbors j).1
    rw [pow_one] at hstrip
    rw [hprev, hstrip] at hleft
    exact Or.inr ⟨j, ⟨prime_of_odd_c_eq_two (odd_neighbors j).1 hleft,
      prime_of_odd_c_eq_two (odd_neighbors (j + 1)).1 hmid⟩, hn_eq.symm⟩

end OMA.R_oeis_a275418_R1_H2_R1
