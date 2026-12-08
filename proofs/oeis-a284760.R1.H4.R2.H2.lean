import OMAReductions.R_oeis_a284760_R1_H4_R2

/-!
Even power sum modulo p cubed via Faulhaber's formula.

Applies Faulhaber's formula to the (p - 3)-th power sum up to p - 1, uses odd
Bernoulli vanishing at p - 4 and von Staudt-Clausen to clear p-coprime
denominators, and extracts the congruence modulo p cubed.
-/

namespace OMA.Oeis284760H2

open Finset Nat

private theorem bernoulli_den_coprime {p j : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hj : j ≤ p - 3) : p.Coprime (bernoulli j).den := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [bernoulli_zero]
  rcases eq_or_ne j 1 with rfl | hj1
  · have hp2 : p ≠ 2 := by omega
    have hden : (bernoulli 1).den = 2 := by norm_num [bernoulli_one]
    rw [hden]
    exact (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | hodd
  · have h2k : j = 2 * k := by omega
    rw [h2k]
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    have heq :
        bernoulli (2 * k) =
          (z : ℚ) -
            ∑ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k),
              (1 : ℚ) / q :=
      eq_sub_of_add_eq hz.symm
    have hden :
        (bernoulli (2 * k)).den ∣
          ((z : ℚ) -
            ∑ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k),
              (1 : ℚ) / q).den := by
      rw [heq]
    have hdvd := hden.trans (Rat.sub_den_dvd (z : ℚ) _)
    rw [Rat.den_intCast, one_mul] at hdvd
    have hdvd2 := hdvd.trans (Rat.den_sum_dvd_prod_den _ _)
    refine Nat.Coprime.coprime_dvd_right hdvd2 (Nat.Coprime.prod_right fun q hq => ?_)
    simp only [mem_filter, mem_range] at hq
    obtain ⟨hq_lt, hq_prime, _⟩ := hq
    have hq_den : ((1 : ℚ) / (q : ℚ)).den = q := by simp [hq_prime.ne_zero]
    rw [hq_den]
    exact (Nat.coprime_primes hp hq_prime).mpr (by omega)
  · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp

private theorem mul_den_eq_num (q : ℚ) : (q.den : ℚ) * q = (q.num : ℚ) := by
  conv_lhs => rhs; rw [← q.num_div_den]
  exact mul_div_cancel₀ _ (by exact_mod_cast q.den_ne_zero)

private theorem even_power_sum_congr {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (p : ℤ) ^ 3 ∣
      (bernoulli (p - 3)).den * (∑ i ∈ Ico 1 p, (i : ℤ) ^ (p - 3)) -
        (p : ℤ) * (bernoulli (p - 3)).num := by
  let S : ℤ := ∑ i ∈ Ico 1 p, (i : ℤ) ^ (p - 3)
  let d : ℕ := (bernoulli (p - 3)).den
  let n : ℤ := (bernoulli (p - 3)).num
  let D : ℕ := ∏ i ∈ range (p - 4), (bernoulli i).den
  have hS_rat : (S : ℚ) = ∑ i ∈ range p, (i : ℚ) ^ (p - 3) := by
    simp only [S, Int.cast_sum, Int.cast_pow, Int.cast_natCast]
    rw [Finset.sum_range_eq_add_Ico _ hp.one_le, Nat.cast_zero,
      zero_pow (by omega : p - 3 ≠ 0), zero_add]
  have hfaul := sum_range_pow p (p - 3)
  have hp2_nat : p - 3 + 1 = p - 2 := by omega
  have hp2_rat : ((p - 3 : ℕ) : ℚ) + 1 = ((p - 2 : ℕ) : ℚ) := by exact_mod_cast hp2_nat
  rw [hp2_nat, hp2_rat, ← sum_div] at hfaul
  have hp2_ne : ((p - 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p - 2 ≠ 0)
  have hmul_faul :
      ((p - 2 : ℕ) : ℚ) * (S : ℚ) =
        ∑ i ∈ range (p - 2), bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 2 - i) := by
    rw [hS_rat, hfaul, mul_div_cancel₀ _ hp2_ne]
  have hsplit :
      (∑ i ∈ range (p - 2), bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 2 - i)) =
        (∑ i ∈ range (p - 4), bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 2 - i)) +
          bernoulli (p - 4) * ((p - 2).choose (p - 4) : ℚ) * (p : ℚ) ^ (p - 2 - (p - 4)) +
          bernoulli (p - 3) * ((p - 2).choose (p - 3) : ℚ) * (p : ℚ) ^ (p - 2 - (p - 3)) := by
    conv_lhs => rw [show p - 2 = (p - 4) + 1 + 1 by omega, sum_range_succ, sum_range_succ]
    simp only [show (p - 4) + 1 = p - 3 by omega, show p - 3 + 1 = p - 2 by omega]
  rw [hsplit] at hmul_faul
  have hlast :
      bernoulli (p - 3) * ((p - 2).choose (p - 3) : ℚ) * (p : ℚ) ^ (p - 2 - (p - 3)) =
        ((p - 2 : ℕ) : ℚ) * (p : ℚ) * bernoulli (p - 3) := by
    rw [show p - 2 = (p - 3) + 1 by omega, Nat.choose_succ_self_right,
      show (p - 3) + 1 - (p - 3) = 1 by omega, pow_one]
    push_cast
    ring
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hodd4 : Odd (p - 4) := by
    obtain ⟨t, ht⟩ := hp_odd
    exact ⟨t - 2, by omega⟩
  have hmid :
      bernoulli (p - 4) * ((p - 2).choose (p - 4) : ℚ) * (p : ℚ) ^ (p - 2 - (p - 4)) = 0 := by
    rw [bernoulli_eq_zero_of_odd hodd4 (by omega), zero_mul, zero_mul]
  have hrest :
      (∑ i ∈ range (p - 4), bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 2 - i)) =
        (∑ i ∈ range (p - 4), bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 5 - i)) *
          (p : ℚ) ^ 3 := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show p - 2 - i = (p - 5 - i) + 3 by omega, pow_add]
    ring
  rw [hlast, hmid, add_zero, hrest] at hmul_faul
  have hsub :
      ((p - 2 : ℕ) : ℚ) * ((S : ℚ) - (p : ℚ) * bernoulli (p - 3)) =
        (∑ i ∈ range (p - 4), bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 5 - i)) *
          (p : ℚ) ^ 3 := by
    linarith
  let R_int : ℤ :=
    ∑ i ∈ range (p - 4),
      ((D / (bernoulli i).den : ℕ) : ℤ) * (bernoulli i).num * ((p - 2).choose i : ℤ) *
        (p : ℤ) ^ (p - 5 - i)
  have hR_rat :
      (D : ℚ) * ∑ i ∈ range (p - 4), bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 5 - i) =
        (R_int : ℚ) := by
    rw [mul_sum]
    simp only [R_int, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    refine sum_congr rfl fun i hi => ?_
    have hdvd : (bernoulli i).den ∣ D := Finset.dvd_prod_of_mem _ hi
    have hden_ne : ((bernoulli i).den : ℚ) ≠ 0 := by exact_mod_cast (bernoulli i).den_ne_zero
    have hD_eq : (D : ℚ) = ((D / (bernoulli i).den : ℕ) : ℚ) * ((bernoulli i).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hq_eq : (D : ℚ) * bernoulli i = ((D / (bernoulli i).den : ℕ) : ℚ) * ((bernoulli i).num : ℚ) := by
      rw [hD_eq, mul_assoc, mul_den_eq_num (bernoulli i)]
    calc
      (D : ℚ) * (bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 5 - i)) =
          ((D : ℚ) * bernoulli i) * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 5 - i) := by ring
      _ = ((D / (bernoulli i).den : ℕ) : ℚ) * ((bernoulli i).num : ℚ) *
            ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 5 - i) := by rw [hq_eq]
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (bernoulli (p - 3)).den_ne_zero
  have hd_mul : (d : ℚ) * bernoulli (p - 3) = (n : ℚ) :=
    mul_den_eq_num (bernoulli (p - 3))
  have hscaled := congr_arg ((D : ℚ) * (d : ℚ) * ·) hsub
  have hlhs :
      (D : ℚ) * (d : ℚ) * (((p - 2 : ℕ) : ℚ) * ((S : ℚ) - (p : ℚ) * bernoulli (p - 3))) =
        ((((D * (p - 2) : ℕ) : ℤ) * ((d : ℤ) * S - (p : ℤ) * n) : ℤ) : ℚ) := by
    calc
      (D : ℚ) * (d : ℚ) * (((p - 2 : ℕ) : ℚ) * ((S : ℚ) - (p : ℚ) * bernoulli (p - 3))) =
          ((D : ℚ) * ((p - 2 : ℕ) : ℚ)) * ((d : ℚ) * (S : ℚ) - (p : ℚ) * ((d : ℚ) * bernoulli (p - 3))) := by
        ring
      _ = ((D : ℚ) * ((p - 2 : ℕ) : ℚ)) * ((d : ℚ) * (S : ℚ) - (p : ℚ) * (n : ℚ)) := by rw [hd_mul]
      _ = ((((D * (p - 2) : ℕ) : ℤ) * ((d : ℤ) * S - (p : ℤ) * n) : ℤ) : ℚ) := by
        push_cast
        ring
  have hrhs :
      (D : ℚ) * (d : ℚ) *
          ((∑ i ∈ range (p - 4), bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 5 - i)) *
            (p : ℚ) ^ 3) =
        (((p : ℤ) ^ 3 * ((d : ℤ) * R_int) : ℤ) : ℚ) := by
    calc
      (D : ℚ) * (d : ℚ) *
          ((∑ i ∈ range (p - 4), bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 5 - i)) *
            (p : ℚ) ^ 3) =
          (p : ℚ) ^ 3 * ((d : ℚ) *
            ((D : ℚ) * ∑ i ∈ range (p - 4),
              bernoulli i * ((p - 2).choose i : ℚ) * (p : ℚ) ^ (p - 5 - i))) := by
        ring
      _ = (p : ℚ) ^ 3 * ((d : ℚ) * (R_int : ℚ)) := by rw [hR_rat]
      _ = (((p : ℤ) ^ 3 * ((d : ℤ) * R_int) : ℤ) : ℚ) := by
        push_cast
        ring
  rw [hlhs, hrhs] at hscaled
  have hint : ((D * (p - 2) : ℕ) : ℤ) * ((d : ℤ) * S - (p : ℤ) * n) = (p : ℤ) ^ 3 * ((d : ℤ) * R_int) :=
    Rat.intCast_injective hscaled
  have hdvd_mul : (p : ℤ) ^ 3 ∣ ((D * (p - 2) : ℕ) : ℤ) * ((d : ℤ) * S - (p : ℤ) * n) :=
    ⟨(d : ℤ) * R_int, hint⟩
  have hcopD : p.Coprime D := by
    refine Nat.Coprime.prod_right fun i hi => ?_
    rw [mem_range] at hi
    exact bernoulli_den_coprime hp hp7 (by omega)
  have hcop2 : p.Coprime (p - 2) := hp.coprime_iff_not_dvd.mpr fun hd =>
    (not_le_of_gt (show p - 2 < p by omega)) (Nat.le_of_dvd (by omega) hd)
  have hcopInt : IsCoprime ((p : ℤ) ^ 3) ((D * (p - 2) : ℕ) : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr ((hcopD.mul_right hcop2).pow_left 3)
  exact hcopInt.dvd_of_dvd_mul_left hdvd_mul

end OMA.Oeis284760H2

theorem OMA.solution : OMA.R_oeis_a284760_R1_H4_R2.H2 := by
  intro p hp hp7
  exact OMA.Oeis284760H2.even_power_sum_congr hp hp7
