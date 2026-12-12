import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1

/- A sufficient fixed family of prime correlations. Use only layers 2 to 6.
The possible witnesses are among 31 affine forms, and a successful prime
is counted only once per layer. Check only right endpoints 4m+3. -/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < 16384 →
    6 * (4*m+3) / (m.log2 + 3)^2 - 4 ≤
      ∑ k ∈ Icc 2 6, ((range (m / 2^(k-2) + 1)).filter fun p =>
        2 < p ∧ p.Prime ∧ ∃ d ∈ range (k-1), ∃ j ∈ range (2^d),
          (2^(d+1)*p - (2*j+1)).Prime).card

def H2 : Prop :=
  ∀ m : ℕ, 16384 ≤ m →
    6 * (4*m+3) / (m.log2 + 3)^2 - 4 ≤
      ∑ k ∈ Icc 2 6, ((range (m / 2^(k-2) + 1)).filter fun p =>
        2 < p ∧ p.Prime ∧ ∃ d ∈ range (k-1), ∃ j ∈ range (2^d),
          (2^(d+1)*p - (2*j+1)).Prime).card

lemma log_quarter (N : ℕ) (h : 4 ≤ N) : N.log2 = (N / 4).log2 + 2 := by
  have hpos : 2 ≤ N.log2 := (Nat.le_log2 (by omega : N ≠ 0)).mpr h
  rw [Nat.log2_eq_log_two] at hpos
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, show 4 = 2^2 by rfl, Nat.log_div_base_pow]
  omega

lemma witness {p k d j : ℕ} (hp : 2 < p) (hd : d < k-1) (hj : j < 2^d)
    (hq : (2^(d+1)*p - (2*j+1)).Prime) :
    ∃ e ∈ Ico 1 k, ∃ q ∈ (2^e*p).primesLE, 2^e*(p-1) < q ∧ q < 2^e*p := by
  refine ⟨d+1, mem_Ico.mpr ⟨by omega, by omega⟩, _, Nat.mem_primesLE.mpr
    ⟨Nat.sub_le _ _, hq⟩, ?_, ?_⟩
  · rw [Nat.mul_sub, mul_one]
    have hle := Nat.le_mul_of_pos_right (2^(d+1)) (by omega : 0 < p)
    have := pow_succ (2 : ℕ) d
    omega
  · exact Nat.sub_lt (by positivity) (by omega)

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1.H2 := by
  intro small large N hN
  by_cases hn : N < 4
  · have : 1 ≤ N.log2 := (Nat.le_log2 (by omega : N ≠ 0)).mpr hN
    have : 4 ≤ (N.log2+1)^2 := by nlinarith
    have ht : 6*N / (N.log2+1)^2 ≤ 4 := by
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega))
    simp only [Nat.sub_eq_zero_of_le ht, Nat.zero_le]
  let m := N / 4
  let B := fun k : ℕ => (range (m / 2^(k-2) + 1)).filter fun p =>
    2 < p ∧ p.Prime ∧ ∃ d ∈ range (k-1), ∃ j ∈ range (2^d),
      (2^(d+1)*p - (2*j+1)).Prime
  have hm : 1 ≤ m := by dsimp [m]; omega
  have count : 6*(4*m+3)/(m.log2+3)^2 - 4 ≤ ∑ k ∈ Icc 2 6, (B k).card := by
    rcases lt_or_ge m 16384 with h | h
    · exact small m hm h
    · exact large m h
  apply le_trans _ (le_trans count _)
  · rw [log_quarter N (by omega), Nat.add_assoc]
    exact Nat.sub_le_sub_right (Nat.div_le_div_right (by dsimp [m]; omega)) _
  rw [← card_sigma]
  apply card_le_card
  rintro ⟨k,p⟩ h
  obtain ⟨hk, hp⟩ := mem_sigma.mp h
  obtain ⟨hk2, _⟩ := mem_Icc.mp hk
  obtain ⟨hpr, hpt, hprime, d, hd, j, hj, hq⟩ := mem_filter.mp hp
  have hpm : p * 2^(k-2) ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mp
    (Nat.le_of_lt_succ (mem_range.mp hpr))
  have hpn : p * 2^k ≤ N := by
    have he : 2^k = 2^(k-2) * 4 := by
      rw [show (4 : ℕ) = 2^2 by rfl, ← pow_add, Nat.sub_add_cancel hk2]
    rw [he, ← mul_assoc]
    exact (Nat.mul_le_mul_right 4 hpm).trans (Nat.div_mul_le_self _ _)
  have hkn := k.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_left _ hprime.pos).trans hpn)
  exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨by omega, hkn⟩,
    mem_erase.mpr ⟨hpt.ne', Nat.mem_primesLE.mpr
      ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr hpn, hprime⟩⟩⟩,
    witness hpt (mem_range.mp hd) (mem_range.mp hj) hq⟩

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H1_R1_H1_R1_H2_R1
