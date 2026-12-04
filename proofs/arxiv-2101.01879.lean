import OMAStatements.S_arxiv_2101_01879
import Mathlib

theorem sumden_2101 (p : ℕ) (hp : p.Prime) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ q ≠ p) :
    ¬ p ∣ (∑ q ∈ S, (1 : ℚ) / q).den := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.ne_one]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have ih' := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have haP := hS a (Finset.mem_insert_self a S)
    have hden : ((1 : ℚ) / a).den = a := by
      rw [one_div, Rat.inv_natCast_den, if_neg haP.1.ne_zero]
    intro hdiv
    have h1 := dvd_trans hdiv (Rat.add_den_dvd ((1 : ℚ) / a) (∑ q ∈ S, (1 : ℚ) / q))
    rw [hden] at h1
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp haP.1).mp h
      exact haP.2 this.symm
    · exact ih' h

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01879.main := by
  intro p hp k hk4 hkev hp1 hpk
  obtain ⟨k', rfl⟩ := hkev
  have hp2 : p ≠ 2 := by
    intro h
    apply hp1
    rw [h]
    exact one_dvd _
  set B := bernoulli (k' + k') with hB
  have hB0 : B = bernoulli (k' + k') := hB
  have vs := Bernoulli.vonStaudt_clausen k'
  rw [← two_mul] at hB
  obtain ⟨z, hz⟩ := vs
  set S := (Finset.range (2 * k' + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k') with hS
  have hSp : ∀ q ∈ S, q.Prime ∧ q ≠ p := by
    intro q hq
    rw [hS, Finset.mem_filter] at hq
    refine ⟨hq.2.1, fun h => hp1 ?_⟩
    rw [← h, ← two_mul]
    exact hq.2.2
  have hden1 := sumden_2101 p hp S hSp
  have hBeq : B = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by
    rw [hB, hz]
    ring
  have hBden : ¬ p ∣ B.den := by
    intro hdiv
    rw [hBeq, sub_eq_add_neg] at hdiv
    have h1 := dvd_trans hdiv (Rat.add_den_dvd (z : ℚ) (-(∑ q ∈ S, (1 : ℚ) / q)))
    have hz1 : ((z : ℚ)).den = 1 := by simp
    rw [hz1, one_mul, Rat.neg_den] at h1
    exact hden1 h1
  set n : ℕ := 2 * (k' + k') with hn
  have hn0 : n ≠ 0 := by omega
  refine ⟨-(B * (n : ℚ)⁻¹), ?_, ?_⟩
  · intro hdiv
    rw [Rat.neg_den] at hdiv
    have h1 := dvd_trans hdiv (Rat.mul_den_dvd B ((n : ℚ)⁻¹))
    rw [Rat.inv_natCast_den, if_neg hn0] at h1
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
    · exact hBden h
    · rw [hn] at h
      rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
      · exact hpk h'
  · have hk1 : ((1 : ℂ) - ((k' + k' : ℕ) : ℂ)) = -(((k' + k' - 1 : ℕ) : ℕ) : ℂ) := by
      have : 1 ≤ k' + k' := by omega
      push_cast [Nat.cast_sub this]
      ring
    rw [hk1, riemannZeta_neg_nat_eq_bernoulli']
    have hk2 : k' + k' - 1 + 1 = k' + k' := by omega
    rw [hk2, ← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    rw [hn, hB0]
    have hkc : ((k' + k' - 1 : ℕ) : ℂ) + 1 = ((k' + k' : ℕ) : ℂ) := by
      have : 1 ≤ k' + k' := by omega
      push_cast [Nat.cast_sub this]
      ring
    rw [hkc]
    have hk0 : ((k' + k' : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k' + k' ≠ 0 by omega)
    push_cast
    field_simp
