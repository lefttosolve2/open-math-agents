import OMAStatements.S_arxiv_2502_02143
import Mathlib

/-!
Lemma 4.2 of arXiv:2502.02143.

Put `N = k² d - r s > 0`, `M = N (r² - 1) ≠ 0`, `u = k + r t` and `Q = s + 2 k t d + r t² d`, so
that `N = d u² - r Q`. Take `t` to be the product of the primes that divide `M` but not `k`.
Then a prime `p` dividing `M` but not `r` does not divide `u`: if `p ∣ k` then `p ∤ t`, so
`p ∤ r t`; if `p ∤ k` then `p ∣ t`, so `u ≡ k` modulo `p`.

Now let `p` be a prime dividing `u`. If `p ∣ r` then `p ∣ k`, so `p ∤ s` by the hypothesis; hence
`p ∤ r² - 1` and `p ∤ Q` (as `Q ≡ s`). If `p ∤ r` then `p ∤ M`, so `p ∤ r² - 1` and `p ∤ N`, and
`p ∤ Q` because `N = d u² - r Q`.
-/

namespace AX250202143

theorem gcd_eq_one_of_forall_prime (x y : ℤ)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ y → False) : Int.gcd x y = 1 := by
  rw [Int.gcd_eq_natAbs]
  exact Nat.coprime_of_dvd (fun p hp h1 h2 =>
    h p hp (Int.natCast_dvd.mpr h1) (Int.natCast_dvd.mpr h2))

theorem lemma42 (r k s d : ℤ) (h1 : Int.gcd (Int.gcd r k : ℤ) s = 1) (hr1 : r ≠ 1)
    (hr2 : r ≠ -1) (hN : 0 < k ^ 2 * d - r * s) :
    ∃ t : ℤ, Int.gcd ((r ^ 2 - 1) * (s + 2 * k * t * d + r * t ^ 2 * d)) (k + r * t) = 1 := by
  classical
  have hr : r ^ 2 - 1 ≠ 0 := by
    intro h
    have h2 : (r - 1) * (r + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hr1 (by linarith)
    · exact hr2 (by linarith)
  have hM : (k ^ 2 * d - r * s) * (r ^ 2 - 1) ≠ 0 := mul_ne_zero hN.ne' hr
  -- `t` is the product of the primes dividing `M = (k² d - r s)(r² - 1)` that do not divide `k`
  let F : Finset ℕ :=
    ((k ^ 2 * d - r * s) * (r ^ 2 - 1)).natAbs.primeFactors.filter (fun p => ¬ (p : ℤ) ∣ k)
  let t : ℤ := ∏ p ∈ F, (p : ℤ)
  -- a prime dividing `M` but not `r` does not divide `k + r t`
  have key : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k ^ 2 * d - r * s) * (r ^ 2 - 1) → ¬ (p : ℤ) ∣ r →
      ¬ (p : ℤ) ∣ k + r * t := by
    intro p hp hpM hpr hpu
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_cases hpk : (p : ℤ) ∣ k
    · have h3 : (p : ℤ) ∣ r * t := (dvd_add_right hpk).mp hpu
      rcases hp'.dvd_or_dvd h3 with h4 | h4
      · exact hpr h4
      · obtain ⟨q, hqF, hpq⟩ := (Prime.dvd_finsetProd_iff hp' _).mp h4
        have hq := Finset.mem_filter.mp hqF
        have hqp : q.Prime := (Nat.mem_primeFactors.mp hq.1).1
        have hpq' : p = q :=
          (Nat.prime_dvd_prime_iff_eq hp hqp).mp (Int.natCast_dvd_natCast.mp hpq)
        exact hq.2 (hpq' ▸ hpk)
    · have hpF : p ∈ F :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨hp, Int.natCast_dvd.mp hpM, Int.natAbs_ne_zero.mpr hM⟩, hpk⟩
      have h3 : (p : ℤ) ∣ t := Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ)) hpF
      have h4 : (p : ℤ) ∣ r * t := Dvd.dvd.mul_left h3 r
      exact hpk ((dvd_add_left h4).mp hpu)
  refine ⟨t, gcd_eq_one_of_forall_prime _ _ ?_⟩
  intro p hp hpQ hpu
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hpr : (p : ℤ) ∣ r
  · -- `p ∣ r`, hence `p ∣ k`, hence `p ∤ s`
    have hpk : (p : ℤ) ∣ k := (dvd_add_left (Dvd.dvd.mul_right hpr t)).mp hpu
    have hps : ¬ (p : ℤ) ∣ s := by
      intro hps
      have h3 : (p : ℤ) ∣ ((Int.gcd r k : ℕ) : ℤ) := Int.dvd_coe_gcd hpr hpk
      have h4 : (p : ℤ) ∣ ((Int.gcd (Int.gcd r k : ℤ) s : ℕ) : ℤ) := Int.dvd_coe_gcd h3 hps
      rw [h1] at h4
      have h5 : p ∣ 1 := Int.natCast_dvd_natCast.mp h4
      exact hp.one_lt.ne' (Nat.dvd_one.mp h5)
    rcases hp'.dvd_or_dvd hpQ with h3 | h3
    · have h4 : (p : ℤ) ∣ r ^ 2 := dvd_pow hpr two_ne_zero
      have h5 : (p : ℤ) ∣ 1 := by
        have h6 := dvd_sub h4 h3
        have h7 : r ^ 2 - (r ^ 2 - 1) = 1 := by ring
        rwa [h7] at h6
      exact hp'.not_dvd_one h5
    · apply hps
      have h4 : (p : ℤ) ∣ 2 * k * t * d + r * t ^ 2 * d :=
        dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpk 2) t) d)
          (Dvd.dvd.mul_right (Dvd.dvd.mul_right hpr _) d)
      have h5 : s = (s + 2 * k * t * d + r * t ^ 2 * d) - (2 * k * t * d + r * t ^ 2 * d) := by
        ring
      rw [h5]
      exact dvd_sub h3 h4
  · -- `p ∤ r`: then `p ∤ M`
    have hpM : ¬ (p : ℤ) ∣ (k ^ 2 * d - r * s) * (r ^ 2 - 1) := fun h => key p hp h hpr hpu
    rcases hp'.dvd_or_dvd hpQ with h3 | h3
    · exact hpM (Dvd.dvd.mul_left h3 _)
    · apply hpM
      apply Dvd.dvd.mul_right
      have h4 : k ^ 2 * d - r * s =
          d * (k + r * t) ^ 2 - r * (s + 2 * k * t * d + r * t ^ 2 * d) := by ring
      rw [h4]
      exact dvd_sub (Dvd.dvd.mul_left (dvd_pow hpu two_ne_zero) d) (Dvd.dvd.mul_left h3 r)

end AX250202143

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02143.main := by
  intro r k s d h1 hr1 hr2 hN
  exact AX250202143.lemma42 r k s d h1 hr1 hr2 hN
