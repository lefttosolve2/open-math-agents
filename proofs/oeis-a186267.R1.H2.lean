import OMAReductions.R_oeis_a186267_R1

/-! Coprimality in three residue classes excludes a small divisor of each candidate. -/

-- Credit: @Suaffeng

namespace OMA.A186267PrimeTriple

open OMA.S_oeis_a186267

private lemma phase_shift (k s : ℕ)
    (hs : (s = 0 ∧ k % 3 = 1) ∨ (s = 2 ∧ k % 3 = 2) ∨
      (s = 6 ∧ k % 3 = 0)) : f k + 1 = (s : ℤ) := by
  rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hm : (k + 2) % 3 = 0 := by omega
    simp [f, hm, Matrix.cons_val_zero]
  · have hm : (k + 2) % 3 = 1 := by omega
    norm_num [f, hm, Matrix.cons_val_succ]
  · have hm : (k + 2) % 3 = 2 := by omega
    norm_num [f, hm, Matrix.cons_val_succ]

private lemma phase_index (t p r : ℕ) (hp : 0 < p) (hp3 : p % 3 ≠ 0)
    (hr : r < 3) (ht : 3 * p < t) :
    ∃ j, 1 ≤ j ∧ j ≤ 3 * p ∧ p ∣ j ∧ (t - j + 1) % 3 = r := by
  rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with hp1 | hp2
  all_goals
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with h0 | h1 | h2
  all_goals interval_cases r
  all_goals
    first
    | refine ⟨p, ?_, ?_, dvd_rfl, ?_⟩ <;> omega
    | refine ⟨2 * p, ?_, ?_, dvd_mul_left _ _, ?_⟩ <;> omega
    | refine ⟨3 * p, ?_, le_rfl, dvd_mul_left _ _, ?_⟩ <;> omega

theorem step : OMA.R_oeis_a186267_R1.H2 := by
  intro t ht hlen htest
  have rejects {p j s : ℕ} (hp : 2 ≤ p) (hj : 1 ≤ j)
      (hjlen : j ≤ 3 * Nat.sqrt (t + 6)) (hdj : p ∣ j) (hds : p ∣ t + s)
      (hs : (s = 0 ∧ (t - j + 1) % 3 = 1) ∨ (s = 2 ∧ (t - j + 1) % 3 = 2) ∨
        (s = 6 ∧ (t - j + 1) % 3 = 0)) : False := by
    have hshift := phase_shift (t - j + 1) s hs
    have hval : ((t - j + 1 : ℕ) : ℤ) + f (t - j + 1) = ((t + s - j : ℕ) : ℤ) := by
      omega
    have hcop := htest j hj hjlen
    rw [hval, Int.natAbs_natCast] at hcop
    have hg : p ∣ j.gcd (t + s - j) := Nat.dvd_gcd hdj (Nat.dvd_sub hds hdj)
    rw [hcop.gcd_eq_one] at hg
    have hpone := Nat.dvd_one.mp hg
    omega
  have hsqrt : 3 ≤ Nat.sqrt (t + 6) := Nat.le_sqrt.mpr (by omega)
  have htmod : t % 3 = 2 := by
    by_contra hmod
    rcases (show t % 3 = 0 ∨ t % 3 = 1 by omega) with h0 | h1
    · exact rejects (p := 3) (j := 3) (s := 0) (by decide) (by decide) (by omega)
        dvd_rfl (by omega) (Or.inl ⟨rfl, by omega⟩)
    · exact rejects (p := 3) (j := 3) (s := 2) (by decide) (by decide) (by omega)
        dvd_rfl (by omega) (Or.inr (Or.inl ⟨rfl, by omega⟩))
  have candidate (s r : ℕ)
      (hs : (s = 0 ∧ r = 1) ∨ (s = 2 ∧ r = 2) ∨ (s = 6 ∧ r = 0)) : (t + s).Prime := by
    by_contra hn
    let p := (t + s).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hdp : p ∣ t + s := Nat.minFac_dvd _
    have hsle : s ≤ 6 := by omega
    have hpbound : p ≤ Nat.sqrt (t + 6) := Nat.le_sqrt'.mpr
      ((Nat.minFac_sq_le_self (by omega) hn).trans (by omega))
    have hp3 : p % 3 ≠ 0 := by
      intro hz
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
      rcases (Nat.dvd_prime hp).mp h3p with h | h
      · omega
      · rw [← h] at hdp
        omega
    obtain ⟨j, hj, hjp, hdj, hjr⟩ := phase_index t p r hp.pos hp3 (by omega) (by omega)
    apply rejects hp.two_le hj (by omega) hdj hdp
    rwa [hjr]
  exact ⟨by simpa using candidate 0 1 (by decide),
    candidate 2 2 (by decide), candidate 6 0 (by decide)⟩

end OMA.A186267PrimeTriple

theorem OMA.solution : OMA.R_oeis_a186267_R1.H2 :=
  OMA.A186267PrimeTriple.step
