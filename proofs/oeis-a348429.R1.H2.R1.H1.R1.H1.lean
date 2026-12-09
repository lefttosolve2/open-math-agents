import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1

namespace OMA.P_a348429_even_offset

open OMA.S_oeis_a348429
open scoped BigOperators

private theorem leading_one (N s : ℕ) (hlo : 10^s ≤ N) (hhi : N < 2*10^s) :
    (Nat.digits 10 N).reverse.head! = 1 := by
  let r := N-10^s
  have hr : r < 10^s := by dsimp [r]; omega
  have hlen : (Nat.digits 10 r).length ≤ s :=
    (Nat.digits_length_le_iff (b := 10) (k := s) (by decide) r).2 hr
  let z := s-(Nat.digits 10 r).length
  have hsum : (Nat.digits 10 r).length+z=s := by omega
  have heq : r+10^s = N := by dsimp [r]; omega
  have hd := Nat.digits_append_zeroes_append_digits
    (b := 10) (k := z) (m := 1) (n := r) (by decide) (by decide)
  rw [hsum,mul_one,heq] at hd
  rw [← hd, List.reverse_append, show Nat.digits 10 1 = [1] by decide]
  simp

private theorem upper_power {b r k : ℕ} (hb : 1 ≤ b) (hk : 0 < k)
    (hsmall : (1+r)^k < b) : (b+r)^k < 2*b^k := by
  have hsum : (∑ i ∈ Finset.range k, r^(k-i) * k.choose i) ≤ (1+r)^k := by
    calc
      _ ≤ ∑ i ∈ Finset.range (k+1), r^(k-i) * k.choose i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ k))
          (fun _ _ _ => Nat.zero_le _)
      _ = (1+r)^k := by rw [add_pow]; simp
  have hbound :
      (∑ i ∈ Finset.range k, b^i * r^(k-i) * k.choose i) ≤ b^(k-1)*(1+r)^k := by
    calc
      _ ≤ ∑ i ∈ Finset.range k, b^(k-1) * (r^(k-i) * k.choose i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hindex : i ≤ k-1 := by have := Finset.mem_range.mp hi; omega
        simpa only [mul_assoc] using
          Nat.mul_le_mul_right (r^(k-i) * k.choose i) (pow_le_pow_right₀ hb hindex)
      _ = b^(k-1)*(∑ i ∈ Finset.range k, r^(k-i) * k.choose i) := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hsum
  have hpos : 0 < b^(k-1) := pow_pos (by omega) _
  have hprod : b^(k-1)*b = b^k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hstrict : b^(k-1)*(1+r)^k < b^k := by
    rw [← hprod]
    exact Nat.mul_lt_mul_of_pos_left hsmall hpos
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  change (∑ i ∈ Finset.range k, b^i * r^(k-i) * k.choose i) + b^k < 2*b^k
  have hn := hbound.trans_lt hstrict
  omega

theorem excluded : OMA.R_oeis_a348429_R1_H2_R1_H1_R1.H1 := by
  intro j k r hk hj hr he pal
  have hlow : 10^(j*k) ≤ (10^j+r)^k := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  have hsmall : (1+r)^k < (10:ℕ)^j := by
    have hc : (1+r)^k < (10:ℕ)^k :=
      pow_lt_pow_left₀ (by omega : 1+r < (10:ℕ)) (Nat.zero_le _) (by omega)
    exact hc.trans_le (pow_le_pow_right₀ (by decide) hj)
  have hhi : (10^j+r)^k < 2*10^(j*k) := by
    rw [pow_mul]
    exact upper_power (Nat.one_le_pow _ _ (by decide)) (by omega) hsmall
  have hhead := leading_one _ _ hlow hhi
  change (Nat.digits 10 ((10^j+r)^k)).reverse = Nat.digits 10 ((10^j+r)^k) at pal
  rw [pal, Nat.head!_digits (by decide)] at hhead
  have hb : Even ((10:ℕ)^j) := (show Even (10:ℕ) by decide).pow_of_ne_zero (by omega)
  obtain ⟨q,hq⟩ := (hb.add he).pow_of_ne_zero (show k ≠ 0 by omega)
  have hdiv := Nat.mod_add_div ((10^j+r)^k) 10
  omega

end OMA.P_a348429_even_offset

theorem OMA.solution : OMA.R_oeis_a348429_R1_H2_R1_H1_R1.H1 :=
  OMA.P_a348429_even_offset.excluded


