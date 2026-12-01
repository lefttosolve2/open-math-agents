import OMAReductions.R_oeis_a309132_R2
import Mathlib

namespace A5A309132

open OMA.S_oeis_a309132 OMA.R_oeis_a309132_R2 Finset

theorem giuga_step (n k : ℕ) (hnk : n = 2 * k + 1) (p : ℕ) (hp : p.Prime) (hpn : p ∣ n)
    (hpk : (p - 1) ∣ 2 * k) (ha : a n = 1) : p ∣ (n / p - 1) := by
  have hn1 : n - 1 = 2 * k := by omega
  obtain ⟨z, hz2⟩ : ∃ z : ℤ, (bernoulli (2 * k)).num * (n : ℤ) + ((bernoulli (2 * k)).den : ℤ) =
      z * (n : ℤ) ^ 2 := by
    unfold a at ha
    have hz := Rat.coe_int_num_of_den_eq_one ha
    set z := (F n).num
    unfold F at hz
    rw [hn1] at hz
    refine ⟨z, ?_⟩
    have hn0 : (n : ℚ) ≠ 0 := by rw [hnk]; positivity
    have h1 : (((bernoulli (2 * k)).num * (n : ℤ) + ((bernoulli (2 * k)).den : ℤ) : ℤ) : ℚ) =
        ((z * (n : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hz]
      field_simp
    exact_mod_cast h1
  obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
  set s := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k) with hs
  have hps : p ∈ s := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp, hpk⟩
    have := Nat.le_of_dvd (by omega) hpn
    omega
  rw [← Finset.add_sum_erase s _ hps] at hI
  set t := s.erase p with ht
  have htp : ∀ q ∈ t, q.Prime ∧ q ≠ p := by
    intro q hq
    rw [ht, Finset.mem_erase] at hq
    exact ⟨(Finset.mem_filter.mp hq.2).2.1, hq.1⟩
  have hD : (∏ q ∈ t, (q : ℚ)) * ∑ q ∈ t, (1 : ℚ) / q =
      ((∑ q ∈ t, ∏ r ∈ t.erase q, r : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (htp q hq).1.ne_zero
    rw [← Finset.mul_prod_erase t (fun r => (r : ℚ)) hq]
    field_simp
  set x : ℚ := bernoulli (2 * k) with hx
  set M : ℕ := ∑ q ∈ t, ∏ r ∈ t.erase q, r
  set Q : ℕ := ∏ q ∈ t, q with hQdef
  have hpQ : ¬ p ∣ Q := by
    intro h
    rw [hQdef] at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact (htp q hq).2 ((Nat.prime_dvd_prime_iff_eq hp (htp q hq).1).mp hpq).symm
  have hpQZ : ¬ (p : ℤ) ∣ (Q : ℤ) := fun h => hpQ (Int.natCast_dvd_natCast.mp h)
  set U : ℤ := p * Q * I - Q - p * M with hU
  have hxU : x * ((p : ℚ) * Q) = (U : ℚ) := by
    have hB : x = I - 1 / (p : ℚ) - ∑ q ∈ t, (1 : ℚ) / q := by rw [hx, hI]; ring
    have hQc : (Q : ℚ) = ∏ q ∈ t, (q : ℚ) := by rw [hQdef]; push_cast; rfl
    have hP0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hB, hU]
    push_cast
    rw [← hD, ← hQc]
    field_simp
  set m : ℤ := x.num
  set d : ℤ := (x.den : ℤ) with hd
  have heq : m * ((p : ℤ) * Q) = U * d := by
    have h1 : (m : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have : (m : ℚ) * ((p : ℚ) * Q) = (U : ℚ) * x.den := by
      rw [h1, ← hxU]; ring
    exact_mod_cast this
  have hpPZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpU : ¬ (p : ℤ) ∣ U := by
    intro h
    apply hpQZ
    have : (Q : ℤ) = p * (Q * I - M) - U := by rw [hU]; ring
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) h
  have hpd : (p : ℤ) ∣ d := by
    have : (p : ℤ) ∣ U * d := heq ▸ (Dvd.dvd.mul_left (dvd_mul_right _ _) m)
    rcases hpPZ.dvd_or_dvd this with h | h
    · exact absurd h hpU
    · exact h
  have hcop : IsCoprime d m := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [hd, Int.gcd] using x.reduced
  have hdPQ : d ∣ (p : ℤ) * Q := by
    have : d ∣ ((p : ℤ) * Q) * m := ⟨U, by rw [mul_comm _ m, heq]; ring⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨d', hd'⟩ := hpd
  have hP0Z : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpd' : ¬ (p : ℤ) ∣ d' := by
    rintro ⟨e, he⟩
    apply hpQZ
    rw [hd', he] at hdPQ
    have : (p : ℤ) * (p * e) ∣ p * Q := hdPQ
    have h2 := (mul_dvd_mul_iff_left hP0Z).mp this
    exact (dvd_mul_right _ _).trans h2
  have heq2 : m * Q = U * d' := by
    have : (p : ℤ) * (m * Q) = p * (U * d') := by
      rw [hd'] at heq; linear_combination heq
    exact mul_left_cancel₀ hP0Z this
  obtain ⟨r, hr⟩ := hpn
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, mul_zero] at hr; omega
    · exact h
  have hrn : n / p = r := by rw [hr]; exact Nat.mul_div_cancel_left r hp.pos
  rw [hrn]
  have hz3 : m * ((p : ℤ) * r) + p * d' = z * ((p : ℤ) * r) ^ 2 := by
    have h := hz2
    rw [hd', hr] at h
    push_cast at h
    exact h
  have h4 : m * r + d' = z * p * r ^ 2 := by
    have : (p : ℤ) * (m * r + d') = p * (z * p * r ^ 2) := by linear_combination hz3
    exact mul_left_cancel₀ hP0Z this
  obtain ⟨e, he⟩ : (r : ℤ) ∣ d' := ⟨z * p * r - m, by linear_combination h4⟩
  have hr0Z : (r : ℤ) ≠ 0 := by exact_mod_cast hr0.ne'
  have h5 : m + e = z * p * r := by
    have : (r : ℤ) * (m + e) = r * (z * p * r) := by rw [he] at h4; linear_combination h4
    exact mul_left_cancel₀ hr0Z this
  have h6 : (Q : ℤ) * (m + r * e) = p * ((Q * I - M) * r * e) := by
    rw [he, hU] at heq2
    linear_combination heq2
  have h7 : (p : ℤ) ∣ m + r * e := by
    have : (p : ℤ) ∣ (Q : ℤ) * (m + r * e) := ⟨_, h6⟩
    rcases hpPZ.dvd_or_dvd this with h | h
    · exact absurd h hpQZ
    · exact h
  have h8 : (p : ℤ) ∣ m + e := ⟨z * r, by rw [h5]; ring⟩
  have h9 : (p : ℤ) ∣ e * ((r : ℤ) - 1) := by
    have := dvd_sub h7 h8
    have e1 : m + r * e - (m + e) = e * ((r : ℤ) - 1) := by ring
    rwa [e1] at this
  have hpe : ¬ (p : ℤ) ∣ e := by
    intro h
    apply hpd'
    rw [he]
    exact Dvd.dvd.mul_left h _
  have h10 : (p : ℤ) ∣ (r : ℤ) - 1 := by
    rcases hpPZ.dvd_or_dvd h9 with h | h
    · exact absurd h hpe
    · exact h
  have h11 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
  rw [← h11] at h10
  exact Int.natCast_dvd_natCast.mp h10

end A5A309132

theorem OMA.solution : OMA.R_oeis_a309132_R2.H1 := by
  intro n hn hnp hsq hcar ha p hp hpn
  rcases Nat.even_or_odd n with he | ho
  · exfalso
    have hdvd := OMA.R_oeis_a309132_R2.dvd_den_of_a n hn ha
    have h4 : 4 ≤ n := by
      obtain ⟨j, hj⟩ := he
      by_contra h
      have : n = 2 := by omega
      exact hnp (this ▸ Nat.prime_two)
    have hodd1 : Odd (n - 1) := by obtain ⟨j, hj⟩ := he; exact ⟨j - 1, by omega⟩
    rw [bernoulli_eq_zero_of_odd hodd1 (by omega)] at hdvd
    have : n ∣ 1 := by simpa using hdvd
    have := Nat.le_of_dvd one_pos this
    omega
  · obtain ⟨k, hk⟩ := ho
    have hpk : (p - 1) ∣ 2 * k := by
      have := hcar p hp hpn
      rwa [show n - 1 = 2 * k by omega] at this
    exact A5A309132.giuga_step n k hk p hp hpn hpk ha
