import OMAStatements.S_arxiv_2502_02143
import Mathlib

-- Credit: @Oceanswave

/-!
# Solution to arXiv:2502.02143 (Lemma 4.2)

Elementary proof without Dirichlet's theorem or CRT. If `r = 0`, then `t = 0` works directly.
If `r ≠ 0`, write `g = gcd(r, k)` with `r = g r'`, `k = g k'`, set `N = |(r² - 1)(k² d - r s)|`,
and take `t` to be the product of all primes dividing `N` that do not divide `k'`. Any prime `p`
dividing both `(r² - 1)(s + 2ktd + rt²d)` and `k + rt` cannot divide `g` (by primitivity), so it
divides both `N` and `k' + r't`, yielding a contradiction whether or not `p ∣ k'`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02143.main := by
  intro r k s d hprim hr1 hrm1 hpos
  by_cases hr0 : r = 0
  · refine ⟨0, ?_⟩
    subst hr0
    rw [show ((0 : ℤ) ^ 2 - 1) * (s + 2 * k * 0 * d + 0 * 0 ^ 2 * d) = -s by ring,
        show k + (0 : ℤ) * 0 = k by ring]
    change (-s).natAbs.gcd k.natAbs = 1
    rw [Int.natAbs_neg, Nat.gcd_comm]
    simpa only [Int.gcd, Int.natAbs_zero, Nat.gcd_zero_left, Int.natAbs_natCast] using hprim
  · classical
    let g : ℕ := Int.gcd r k
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h => hr0 (Int.gcd_eq_zero_iff.mp h).1
    obtain ⟨r', hr'⟩ : (g : ℤ) ∣ r := Int.gcd_dvd_left r k
    obtain ⟨k', hk'⟩ : (g : ℤ) ∣ k := Int.gcd_dvd_right r k
    have hM_ne : (r ^ 2 - 1) * (k ^ 2 * d - r * s) ≠ 0 := by
      refine mul_ne_zero (fun h => ?_) (ne_of_gt hpos)
      rcases mul_eq_zero.mp (show (r - 1) * (r + 1) = 0 by linear_combination h) with h1 | h2
      · exact hr1 (by linarith)
      · exact hrm1 (by linarith)
    let N : ℕ := ((r ^ 2 - 1) * (k ^ 2 * d - r * s)).natAbs
    let S : Finset ℕ := N.primeFactors.filter (fun q => ¬ ((q : ℤ) ∣ k'))
    let t : ℤ := ∏ q ∈ S, (q : ℤ)
    refine ⟨t, ?_⟩
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpA : (p : ℤ) ∣ (r ^ 2 - 1) * (s + 2 * k * t * d + r * t ^ 2 * d) :=
      (Int.natCast_dvd_natCast.mpr hpdvd).trans (Int.gcd_dvd_left ..)
    have hpB : (p : ℤ) ∣ k + r * t :=
      (Int.natCast_dvd_natCast.mpr hpdvd).trans (Int.gcd_dvd_right ..)
    by_cases hpg : (p : ℤ) ∣ (g : ℤ)
    · have hpr : (p : ℤ) ∣ r := hpg.trans (hr' ▸ dvd_mul_right _ _)
      have hpk : (p : ℤ) ∣ k := hpg.trans (hk' ▸ dvd_mul_right _ _)
      rcases hpZ.dvd_or_dvd hpA with h1 | h2
      · exact hpZ.not_dvd_one <| by
          rw [show (1 : ℤ) = r * r - (r ^ 2 - 1) by ring]; exact dvd_sub (hpr.mul_right r) h1
      · have hps : (p : ℤ) ∣ s := by
          rw [show s = (s + 2 * k * t * d + r * t ^ 2 * d) -
              (k * (2 * t * d) + r * (t ^ 2 * d)) by ring]
          exact dvd_sub h2 (dvd_add (hpk.mul_right _) (hpr.mul_right _))
        have h1 : p ∣ Int.gcd (g : ℤ) s :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hpg) (Int.natCast_dvd.mp hps)
        exact hp.not_dvd_one (hprim ▸ h1)
    · have hpM : (p : ℤ) ∣ (r ^ 2 - 1) * (k ^ 2 * d - r * s) := by
        rcases hpZ.dvd_or_dvd hpA with h1 | h2
        · exact h1.mul_right _
        · have h3 : (p : ℤ) ∣ k ^ 2 * d - r * s := by
            rw [show k ^ 2 * d - r * s = (k + r * t) * ((k + r * t) * d) -
                r * (s + 2 * k * t * d + r * t ^ 2 * d) by ring]
            exact dvd_sub (hpB.mul_right _) (h2.mul_left r)
          exact h3.mul_left _
      have hpN : p ∈ N.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hpM, Int.natAbs_ne_zero.mpr hM_ne⟩
      have hp_lin : (p : ℤ) ∣ k' + r' * t := by
        have hB' : (p : ℤ) ∣ (g : ℤ) * (k' + r' * t) := by
          rwa [show (g : ℤ) * (k' + r' * t) = k + r * t by rw [hk', hr']; ring]
        exact (hpZ.dvd_or_dvd hB').resolve_left hpg
      by_cases hpk' : (p : ℤ) ∣ k'
      · have hprt : (p : ℤ) ∣ r' * t := by
          rw [show r' * t = (k' + r' * t) - k' by ring]; exact dvd_sub hp_lin hpk'
        rcases hpZ.dvd_or_dvd hprt with hpr' | hpt
        · have hgp : g * p ∣ g := Nat.dvd_gcd
            (Int.natCast_dvd.mp (by rw [hr', Nat.cast_mul]; exact mul_dvd_mul_left _ hpr'))
            (Int.natCast_dvd.mp (by rw [hk', Nat.cast_mul]; exact mul_dvd_mul_left _ hpk'))
          have hle := Nat.le_of_dvd hg_pos hgp
          have hlt := lt_mul_of_one_lt_right hg_pos hp.one_lt
          omega
        · obtain ⟨q, hqS, hpq⟩ := (hpZ.dvd_finsetProd_iff (fun q : ℕ => (q : ℤ))).mp hpt
          obtain ⟨hqN, hq_ndvd⟩ := Finset.mem_filter.mp hqS
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp
            (Nat.prime_of_mem_primeFactors hqN)).mp (Int.natCast_dvd_natCast.mp hpq)
          exact hq_ndvd (heq ▸ hpk')
      · have hpt : (p : ℤ) ∣ t :=
          Finset.dvd_prod_of_mem (fun q : ℕ => (q : ℤ)) (Finset.mem_filter.mpr ⟨hpN, hpk'⟩)
        exact hpk' <| by
          rw [show k' = (k' + r' * t) - r' * t by ring]; exact dvd_sub hp_lin (hpt.mul_left r')
