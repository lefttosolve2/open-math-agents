import OMAReductions.R_Erdos1052_erdos_1052_R17_H2_R1

-- Credit: @jaredwilder

open Finset

namespace OMA.P_U1052

/-- The `S`-part of `n`: the product of the full prime powers of `n` over `S`. -/
noncomputable def part (n : ℕ) (S : Finset ℕ) : ℕ :=
  (n.factorization.filter (· ∈ S)).prod (· ^ ·)

lemma part_factorization (n : ℕ) (S : Finset ℕ) :
    (part n S).factorization = n.factorization.filter (· ∈ S) := by
  unfold part
  apply Nat.prod_pow_factorization_eq_self
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

lemma part_primeFactors (n : ℕ) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (part n S).primeFactors = S := by
  rw [← Nat.support_factorization, part_factorization, Finsupp.support_filter,
    Nat.support_factorization]
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩

lemma part_pos (n : ℕ) (S : Finset ℕ) : 0 < part n S := by
  unfold part
  rw [Finsupp.prod]
  apply Finset.prod_pos
  intro p hp
  rw [Finsupp.support_filter, Finset.mem_filter, Nat.support_factorization] at hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp.1).pos _

lemma part_eq_prod (n : ℕ) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    part n S = ∏ p ∈ S, p ^ n.factorization p := by
  unfold part
  rw [Finsupp.prod, Finsupp.support_filter, Nat.support_factorization]
  have : n.primeFactors.filter (· ∈ S) = S := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  rw [this]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Finsupp.filter_apply_pos _ _ hp]

lemma part_dvd (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) : part n S ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (part_pos n S).ne' hn, part_factorization]
  intro p
  by_cases h : p ∈ S
  · rw [Finsupp.filter_apply_pos _ _ h]
  · rw [Finsupp.filter_apply_neg _ _ h]; exact Nat.zero_le _

lemma part_coprime (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) :
    (part n S).Coprime (n / part n S) := by
  have hd := part_dvd n hn S
  have hpos := part_pos n S
  have hq : n / part n S ≠ 0 := by
    intro h; rw [Nat.div_eq_zero_iff] at h
    rcases h with h | h
    · omega
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (not_le.mpr h)
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have h1 : p ∣ part n S := hpd.trans (Nat.gcd_dvd_left _ _)
  have h2 : p ∣ n / part n S := hpd.trans (Nat.gcd_dvd_right _ _)
  have hf1 : 0 < (part n S).factorization p := hp.factorization_pos_of_dvd hpos.ne' h1
  have hf2 : 0 < (n / part n S).factorization p := hp.factorization_pos_of_dvd hq h2
  have hsplit : n.factorization p = (part n S).factorization p + (n / part n S).factorization p := by
    have := Nat.factorization_mul hpos.ne' hq
    rw [Nat.mul_div_cancel' hd] at this
    rw [this, Finsupp.add_apply]
  rw [part_factorization] at hf1 hsplit
  have hS : p ∈ S := by
    by_contra h; rw [Finsupp.filter_apply_neg _ _ h] at hf1; omega
  rw [Finsupp.filter_apply_pos _ _ hS] at hsplit
  omega

/-- A unitary divisor of `n` is the part of `n` over its own prime factors. -/
lemma eq_part (n : ℕ) (hn : n ≠ 0) {d : ℕ} (hd : d ∣ n) (hc : d.Coprime (n / d)) :
    part n d.primeFactors = d := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hn hd
  have hq : n / d ≠ 0 := by
    intro h; rw [Nat.div_eq_zero_iff] at h
    rcases h with h | h
    · exact hd0 h
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (not_le.mpr h)
  apply Nat.eq_of_factorization_eq (part_pos _ _).ne' hd0
  intro p
  rw [part_factorization]
  have hsplit : n.factorization p = d.factorization p + (n / d).factorization p := by
    have := Nat.factorization_mul hd0 hq
    rw [Nat.mul_div_cancel' hd] at this
    rw [this, Finsupp.add_apply]
  by_cases hp : p ∈ d.primeFactors
  · rw [Finsupp.filter_apply_pos _ _ hp, hsplit]
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have : (n / d).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h2
      have h3 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hpd h2
      rw [hc.gcd_eq_one] at h3
      exact hpp.one_lt.ne' (Nat.dvd_one.mp h3)
    omega
  · rw [Finsupp.filter_apply_neg _ _ hp]
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
    exact hp.symm

lemma sum_unitary (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  refine Finset.sum_nbij' (fun d => d.primeFactors) (fun S => part n S) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    simp only [Finset.mem_coe, Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powerset] at hS
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨part_dvd n hn S, hn⟩, part_coprime n hn S⟩
  · intro d hd
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    exact eq_part n hn hd.1.1 hd.2
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_powerset] at hS
    exact part_primeFactors n hS
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    conv_lhs => rw [← eq_part n hn hd.1.1 hd.2]
    exact part_eq_prod n (Nat.primeFactors_mono hd.1.1 hn)

theorem main : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n
  unfold Erdos1052.IsUnitaryPerfect Erdos1052.properUnitaryDivisors
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  have hn : n ≠ 0 := hpos.ne'
  rw [← sum_unitary n hn]
  have hsplit : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n ((Finset.Ico 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d))) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hpos hd).lt_or_eq with h | h
      · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, h⟩, hd, hc⟩
      · exact Or.inl h
    · rintro (rfl | ⟨-, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn⟩, by simp [Nat.div_self hpos]⟩
      · exact ⟨⟨hd, hn⟩, hc⟩
  rw [hsplit, Finset.sum_insert (by simp)]
  constructor
  · rintro ⟨h, -⟩; exact ⟨hpos, by omega⟩
  · rintro ⟨-, h⟩; exact ⟨by omega, hpos⟩

end OMA.P_U1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R17_H2_R1.H1 := by
  exact OMA.P_U1052.main
