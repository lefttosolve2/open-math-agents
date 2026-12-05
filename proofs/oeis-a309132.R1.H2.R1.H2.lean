import OMAReductions.R_oeis_a309132_R1_H2_R1
import Mathlib

/-!
# oeis-a309132.R1.H2.R1.H2

If a prime `p` divides `den B_{2k}`, then `den B_{2k} = p * b` with `p ∤ b` and
`p ∣ num B_{2k} + b`.

By Mathlib's von Staudt–Clausen theorem, `B_{2k} + ∑_{q ∈ Q} 1/q = z ∈ ℤ` with `Q` the primes `q`
such that `(q - 1) ∣ 2k`. Clearing denominators gives `den B_{2k} ∣ D = ∏ Q`, so `p ∈ Q` and
`D = p * E` with `E = ∏ (Q \ {p})` prime to `p`. Hence `p² ∤ den`, i.e. `p ∤ b`. Writing
`S' = ∑_{q ∈ Q \ {p}} 1/q` (so `S' * E ∈ ℤ`), the identity `num/(p b) + 1/p + S' = z` multiplied
by `p b E` gives `(num + b) * E = p * b * (z E - S' E)`, and `p ∤ E` yields `p ∣ num + b`.
-/

namespace OMAa309132H2

/-- `(∑ 1/q) * ∏ q` is an integer. -/
lemma sum_inv_mul_prod (T : Finset ℕ) (hT : ∀ q ∈ T, q ≠ 0) :
    ∃ m : ℤ, (∑ q ∈ T, (1 : ℚ) / q) * (∏ q ∈ T, (q : ℚ)) = m := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a T ha ih =>
    obtain ⟨m, hm⟩ := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hT a (Finset.mem_insert_self a T))
    refine ⟨(∏ q ∈ T, (q : ℤ)) + a * m, ?_⟩
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    push_cast
    rw [← hm]
    field_simp

/-- If `x * D` is an integer then the denominator of `x` divides `D`. -/
lemma den_dvd_of_mul_eq (x : ℚ) (D : ℕ) (n : ℤ) (h : x * D = n) : x.den ∣ D := by
  have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have h1 : (x.num : ℚ) * D = n * x.den := by
    have h2 : (x.num : ℚ) / x.den * D = n := by rw [Rat.num_div_den]; exact h
    rw [← h2]
    field_simp
  have h3 : x.num * (D : ℤ) = n * x.den := by exact_mod_cast h1
  have h4 : x.den ∣ D * x.num.natAbs := by
    have h5 : (x.den : ℤ) ∣ x.num * D := ⟨n, by rw [h3]; ring⟩
    have h6 := Int.natAbs_dvd_natAbs.mpr h5
    simpa [Int.natAbs_mul, mul_comm] using h6
  exact x.reduced.symm.dvd_of_dvd_mul_right h4

/-- The denominator of `x` divides `∏ Q` when `x + ∑_{q ∈ Q} 1/q` is an integer. -/
lemma den_dvd_prod (x : ℚ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (z : ℤ)
    (hz : (z : ℚ) = x + ∑ q ∈ Q, (1 : ℚ) / q) : x.den ∣ ∏ q ∈ Q, q := by
  obtain ⟨m, hm⟩ := sum_inv_mul_prod Q (fun q hq => (hQ q hq).ne_zero)
  refine den_dvd_of_mul_eq x _ (z * (∏ q ∈ Q, (q : ℤ)) - m) ?_
  push_cast
  rw [← hm, hz]
  ring

lemma alg (x n p b S E z m : ℚ) (hp : p ≠ 0) (hb : b ≠ 0) (hx : x = n / (p * b))
    (hz : z = x + (1 / p + S)) (hm : S * E = m) : (n + b) * E = p * (b * (z * E - m)) := by
  subst hx
  rw [hz, ← hm]
  field_simp
  ring

lemma core (x : ℚ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (z : ℤ)
    (hz : (z : ℚ) = x + ∑ q ∈ Q, (1 : ℚ) / q) (p : ℕ) (hp : p.Prime) (hpd : p ∣ x.den) :
    ∃ b : ℕ, x.den = p * b ∧ ¬ p ∣ b ∧ (p : ℤ) ∣ x.num + (b : ℤ) := by
  classical
  have hden : x.den ∣ ∏ q ∈ Q, q := den_dvd_prod x Q hQ z hz
  have hpQ : p ∈ Q := by
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp (hpd.trans hden)
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp (hQ q hq)).mp hpq
    exact hpq' ▸ hq
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ∏ q ∈ Q.erase p, q := ⟨_, rfl⟩
  have hDE : ∏ q ∈ Q, q = p * E := by
    rw [hE]
    exact (Finset.mul_prod_erase Q (fun q => q) hpQ).symm
  have hpE : ¬ p ∣ E := by
    intro h
    rw [hE] at h
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    have hpq' : p = q :=
      (Nat.prime_dvd_prime_iff_eq hp (hQ q (Finset.mem_of_mem_erase hq))).mp hpq
    exact (Finset.ne_of_mem_erase hq) hpq'.symm
  obtain ⟨b, hb⟩ := hpd
  refine ⟨b, hb, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h1 : p * (p * c) ∣ p * E := by
      rw [← hDE, ← hc, ← hb]
      exact hden
    have h2 : p * c ∣ E := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
    exact hpE (dvd_of_mul_right_dvd h2)
  · obtain ⟨m, hm⟩ := sum_inv_mul_prod (Q.erase p)
      (fun q hq => (hQ q (Finset.mem_of_mem_erase hq)).ne_zero)
    have hS : ∑ q ∈ Q, (1 : ℚ) / q = 1 / p + ∑ q ∈ Q.erase p, (1 : ℚ) / q :=
      (Finset.add_sum_erase Q (fun q => (1 : ℚ) / q) hpQ).symm
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hb0 : (b : ℚ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr ?_
      rintro rfl
      rw [Nat.mul_zero] at hb
      exact x.den_nz hb
    have hx : x = (x.num : ℚ) / ((p : ℚ) * b) := by
      rw [← Nat.cast_mul, ← hb, Rat.num_div_den]
    have hmE : (∑ q ∈ Q.erase p, (1 : ℚ) / q) * (E : ℚ) = m := by
      rw [hE]
      push_cast
      exact hm
    have key := alg x x.num p b _ E z m hp0 hb0 hx (hS ▸ hz) hmE
    have keyZ : (x.num + (b : ℤ)) * (E : ℤ) = (p : ℤ) * ((b : ℤ) * (z * (E : ℤ) - m)) := by
      exact_mod_cast key
    have hdvd : (p : ℤ) ∣ (x.num + (b : ℤ)) * (E : ℤ) := ⟨_, keyZ⟩
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h | h
    · exact h
    · exact absurd (Int.natCast_dvd_natCast.mp h) hpE

end OMAa309132H2

theorem OMA.solution : OMA.R_oeis_a309132_R1_H2_R1.H2 := by
  intro k p _ hp hpd
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  exact OMAa309132H2.core _ _ (fun q hq => (Finset.mem_filter.mp hq).2.1) z hz p hp hpd
