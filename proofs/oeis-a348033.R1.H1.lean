import OMAReductions.R_oeis_a348033_R1
import Mathlib

-- Step oeis-a348033.R1.H1: hypothesis H1 of reduction oeis-a348033.R1
-- Credit: @nerd27dk
-- H1 := ∀ x : ℕ, 1 < x → Even x → sigma 1 (sigma 1 x) = 2 * x → ∃ k : ℕ, x = 2 ^ k
--
-- Proof idea: write x = 2^r * m with m odd. If m > 1, then with s = 2^(r+1)-1,
-- t = σ(m), u = s*t = σ(x), the hypothesis gives σ(u)*s < u*(s+1), i.e. the
-- abundancy of u is below 1 + 1/s. But u is composite, so σ(u) ≥ u + u/d + 1
-- where d is the least prime factor of u, forcing d > s. Then a prime factor
-- of s (which divides u) is smaller than d — contradiction.

open ArithmeticFunction
open OMA.R_oeis_a348033_R1

lemma v_eq_one_of_lt_two_ne_zero {v : ℕ} (h : v < 2) (hne : v ≠ 0) : v = 1 := by
  omega

theorem OMA.solution : OMA.R_oeis_a348033_R1.H1 := by
  intro x hx1 heven hsig
  obtain ⟨r, m, hm_odd, hxm⟩ := factor_two_pow x (by omega)
  have hr1 : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    subst hr0
    rw [pow_zero, one_mul] at hxm
    rw [hxm] at heven
    rcases hm_odd with ⟨a, rfl⟩
    rcases heven with ⟨b, hb⟩
    omega
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨r, ?_⟩
    rw [hxm, mul_one]
  · have hmpos : 0 < m := by
      rcases hm_odd with ⟨a, ha⟩
      omega
    have hmgt : 1 < m := by omega
    set s := 2 ^ (r + 1) - 1 with hs
    set t := sigma 1 m with ht
    set u := s * t with hu
    have h4 : 4 ≤ 2 ^ (r + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hs3 : 3 ≤ s := by omega
    have hs1 : s + 1 = 2 ^ (r + 1) := by omega
    have hs0 : 0 ≤ s := Nat.zero_le s
    have htm : m + 1 ≤ t := by
      rw [ht]
      exact sigma_gt_self hmgt
    have hmt : m < t := by omega
    have hm3 : 3 ≤ m := by
      rcases hm_odd with ⟨a, ha⟩
      omega
    have ht4 : 4 ≤ t := by omega
    have hcop : Nat.Coprime (2 ^ r) m :=
      Nat.Coprime.pow_left r (Nat.coprime_two_left.mpr hm_odd)
    have hsigx : sigma 1 x = s * t := by
      rw [hxm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_two_pow, hs, ht]
    have hsig2 : sigma 1 u = 2 ^ (r + 1) * m := by
      have h1 : sigma 1 (sigma 1 x) = sigma 1 u := by rw [hsigx, hu]
      have h2 : sigma 1 u = 2 * x := by rw [← h1]; exact hsig
      have hx2 : 2 * x = 2 ^ (r + 1) * m := by rw [hxm, pow_succ]; ring
      exact h2.trans hx2
    have hkey : sigma 1 u * s < u * (s + 1) := by
      rw [hsig2, hu, hs1]
      have hpos : 0 < 2 ^ (r + 1) * s := Nat.mul_pos (by positivity) (by omega)
      have e1 : (2 ^ (r + 1) * m) * s = (2 ^ (r + 1) * s) * m := by ring
      have e2 : (s * t) * (2 ^ (r + 1)) = (2 ^ (r + 1) * s) * t := by ring
      rw [e1, e2]
      exact mul_lt_mul_of_pos_left hmt hpos
    have hu12 : 12 ≤ u := by
      rw [hu]
      have h34 : (3 : ℕ) * 4 ≤ s * 4 :=
        mul_le_mul_of_nonneg_right hs3 (Nat.zero_le 4)
      have h4t : s * 4 ≤ s * t := by
        rw [mul_comm s 4, mul_comm s t]
        exact mul_le_mul_of_nonneg_right ht4 hs0
      calc (12 : ℕ) = 3 * 4 := by norm_num
        _ ≤ s * 4 := h34
        _ ≤ s * t := h4t
    have hucomp : ¬ Nat.Prime u := by
      intro hp
      have hs_dvd : s ∣ u := by rw [hu]; exact dvd_mul_right s t
      rcases hp.eq_one_or_self_of_dvd s hs_dvd with h | h
      · omega
      · have hsu : s = s * t := h.trans hu
        have hs_ne : s ≠ 0 := by omega
        have h2 : s * t = s * 1 := by rw [mul_one]; exact hsu.symm
        have ht1 : t = 1 := mul_left_cancel₀ hs_ne h2
        omega
    set d := u.minFac with hd
    have hdp : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ u := Nat.minFac_dvd u
    have hd2 : 2 ≤ d := hdp.two_le
    set v := u / d with hv
    have huv : u = d * v := by
      rw [hv]
      exact (Nat.mul_div_cancel' hd_dvd).symm
    have hv2 : 2 ≤ v := by
      by_contra h
      have hvnz : v ≠ 0 := by
        intro hz
        have h0 : u = 0 := by rw [huv, hz, mul_zero]
        omega
      have hlt2 : v < 2 := lt_of_not_ge h
      have hv1 : v = 1 := v_eq_one_of_lt_two_ne_zero hlt2 hvnz
      have hdu : u = d := by rw [huv, hv1, mul_one]
      rw [hdu] at hucomp
      exact hucomp hdp
    have hvu : v < u := by
      have h1 : v * 1 < v * d := mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [mul_one] at h1
      rw [huv, mul_comm d v]
      exact h1
    have hvdvd : v ∣ u := ⟨d, by rw [huv]; ring⟩
    have hsig_ge : u + v + 1 ≤ sigma 1 u := by
      rw [sigma_one_eq_sum]
      have hu0 : u ≠ 0 := by omega
      have hsub : ({1, v, u} : Finset ℕ) ⊆ u.divisors := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact Nat.one_mem_divisors.mpr hu0
        · exact Nat.mem_divisors.mpr ⟨hvdvd, hu0⟩
        · exact Nat.mem_divisors_self u hu0
      have hle : ∑ x ∈ ({1, v, u} : Finset ℕ), x ≤ ∑ x ∈ u.divisors, x :=
        Finset.sum_le_sum_of_subset hsub
      have hsum : ∑ x ∈ ({1, v, u} : Finset ℕ), x = 1 + v + u := by
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_singleton]
        ring
      rw [hsum] at hle
      omega
    have hds : s < d := by
      by_contra hcon
      have hle : d ≤ s := le_of_not_gt hcon
      have hle2 : (u + v + 1) * s ≤ sigma 1 u * s :=
        mul_le_mul_of_nonneg_right hsig_ge hs0
      have h1 : (u + v + 1) * s < u * (s + 1) := lt_of_le_of_lt hle2 hkey
      have e1 : (u + v + 1) * s = u * s + (v * s + s) := by ring
      have e2 : u * (s + 1) = u * s + u := by ring
      have h1' : u * s + (v * s + s) < u * s + u := by rw [← e1, ← e2]; exact h1
      have h2 : v * s + s < u := by
        have := h1'
        omega
      rw [huv] at h2
      have hv0 : 0 ≤ v := Nat.zero_le v
      have h3 : d * v ≤ s * v := mul_le_mul_of_nonneg_right hle hv0
      have h4 : v * s + s < s * v := lt_of_lt_of_le h2 h3
      have e3 : v * s = s * v := by ring
      omega
    have hr0p : s.minFac.Prime := Nat.minFac_prime (by omega)
    have hr0_dvd_s : s.minFac ∣ s := Nat.minFac_dvd s
    have hr0_le : s.minFac ≤ s := Nat.minFac_le_of_dvd (by omega) (dvd_refl s)
    have hr0_dvd_u : s.minFac ∣ u :=
      dvd_trans hr0_dvd_s (by rw [hu]; exact dvd_mul_right s t)
    have hd_le : d ≤ s.minFac := Nat.minFac_le_of_dvd hr0p.two_le hr0_dvd_u
    omega
