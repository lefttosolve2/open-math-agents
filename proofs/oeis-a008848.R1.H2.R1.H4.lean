import OMAReductions.R_oeis_a008848_R1_H2_R1
import Mathlib

/-! Prime-power repunits of odd length have prime length: if the length factors as `u * v`
with `u, v ≥ 2`, the repunit splits as `R_u(p) * R_v(p^u)`, both factors are powers of `q`,
`q ∣ p^u - 1`, and lifting the exponent bounds the second factor by `v`, which is absurd. -/

namespace OMASolA008848

open Finset

lemma odd_geom (p : ℕ) : ∀ e : ℕ, Odd (∑ i ∈ range (2 * e + 1), p ^ i)
  | 0 => by simp
  | (e+1) => by
    have ih := odd_geom p e
    rw [show 2 * (e + 1) + 1 = 2 * e + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, add_assoc]
    refine ih.add_even ?_
    have : p ^ (2 * e + 1) + p ^ (2 * e + 1 + 1) = p ^ (2 * e) * (p * (p + 1)) := by ring
    rw [this]
    exact (Nat.even_mul_succ_self p).mul_left _

end OMASolA008848

open OMASolA008848 Finset in
theorem OMA.solution : OMA.R_oeis_a008848_R1_H2_R1.H4 := by
  intro p q e a hp hq he h
  rw [OMA.R_oeis_a008848_R1_H2_R1.sigma_prime_pow_eq hp] at h
  by_contra hnp
  obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v, 2 ≤ u ∧ 2 ≤ v ∧ 2 * e + 1 = u * v := by
    have hn1 : 2 * e + 1 ≠ 1 := by omega
    have hmp := Nat.minFac_prime hn1
    have hd := Nat.minFac_dvd (2 * e + 1)
    obtain ⟨v, hv⟩ := hd
    refine ⟨(2 * e + 1).minFac, v, hmp.two_le, ?_, hv⟩
    by_contra hlt
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · omega
    · rw [mul_one] at hv
      exact hnp (hv ▸ hmp)
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 2 ≤ p := hp.two_le
  have hY1 : 1 ≤ p ^ u := Nat.one_le_pow _ _ hp.pos
  have hY2 : 2 ≤ p ^ u := le_trans hp2 (Nat.le_self_pow (by omega) p)
  set X := ∑ i ∈ range u, p ^ i with hXdef
  set T := ∑ j ∈ range v, (p ^ u) ^ j with hTdef
  have hX : X * (p - 1) + 1 = p ^ u := by
    have := geom_sum_mul_add (p - 1) u
    rwa [Nat.sub_add_cancel hp1] at this
  have hT : T * (p ^ u - 1) + 1 = (p ^ u) ^ v := by
    have := geom_sum_mul_add (p ^ u - 1) v
    rwa [Nat.sub_add_cancel hY1] at this
  have hS : (∑ i ∈ range (2 * e + 1), p ^ i) * (p - 1) + 1 = p ^ (2 * e + 1) := by
    have := geom_sum_mul_add (p - 1) (2 * e + 1)
    rwa [Nat.sub_add_cancel hp1] at this
  have hXe : p ^ u - 1 = X * (p - 1) := by omega
  have hprod : ∑ i ∈ range (2 * e + 1), p ^ i = T * X := by
    have h1 : (∑ i ∈ range (2 * e + 1), p ^ i) * (p - 1) = T * X * (p - 1) := by
      have e1 : (∑ i ∈ range (2 * e + 1), p ^ i) * (p - 1) + 1 = T * (X * (p - 1)) + 1 := by
        rw [hS, huv, pow_mul, ← hT, hXe]
      rw [mul_assoc]
      exact Nat.add_right_cancel e1
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  have hX3 : 3 ≤ X := by
    have h1 : ∑ i ∈ range 2, p ^ i ≤ X := sum_le_sum_of_subset (range_mono hu)
    simp [sum_range_succ] at h1
    omega
  have hTv : v < T := by
    have h1 : ∑ _j ∈ range v, 1 < T :=
      sum_lt_sum (fun j _ => Nat.one_le_pow _ _ (by omega))
        ⟨1, mem_range.2 (by omega), by rw [pow_one]; omega⟩
    simpa using h1
  -- both factors are powers of q
  obtain ⟨α, -, hα⟩ := (Nat.dvd_prime_pow hq).1 (show X ∣ q ^ a from ⟨T, by rw [← h, hprod, mul_comm]⟩)
  obtain ⟨β, -, hβ⟩ := (Nat.dvd_prime_pow hq).1 (show T ∣ q ^ a from ⟨X, by rw [← h, hprod]⟩)
  have hα0 : α ≠ 0 := by
    rintro rfl
    simp at hα
    omega
  have hqX : q ∣ X := by rw [hα]; exact dvd_pow_self q hα0
  have hqY : q ∣ p ^ u - 1 := by rw [hXe]; exact hqX.mul_right _
  have hqnY : ¬ q ∣ p ^ u := by
    intro hd
    have := Nat.dvd_sub hd hqY
    rw [show p ^ u - (p ^ u - 1) = 1 by omega] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd' with rfl | ho
    · exfalso
      have hodd := odd_geom p e
      rw [hprod, hα] at hodd
      have : Even (T * 2 ^ α) := (even_two.pow_of_ne_zero hα0).mul_left _
      exact (Nat.not_even_iff_odd.mpr hodd) this
    · exact ho
  have : Fact q.Prime := ⟨hq⟩
  have hlte := padicValNat.pow_sub_pow (p := q) (x := p ^ u) (y := 1) hqodd (by omega) hqY hqnY
    (n := v) (by omega)
  rw [one_pow, show (p ^ u) ^ v - 1 = T * (p ^ u - 1) by omega,
    padicValNat.mul (by omega) (by omega), hβ, padicValNat.prime_pow] at hlte
  have hβv : β = padicValNat q v := by omega
  have hdvd : q ^ β ∣ v := hβv ▸ pow_padicValNat_dvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega
