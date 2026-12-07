import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1

-- Hecke recursion from the divisor-sum form of the weight-two Hecke product:
-- specialize the product identity at coprime indices and at (p^(r+1), p).
open scoped Classical

namespace OMA

private theorem hecke_rec (a : ℕ → ℂ) (N : ℕ) (ha : a 1 = 1)
    (hH : ∀ m n : ℕ, a m * a n = ∑ d ∈ (m.gcd n).divisors,
      if d.Coprime N then (d : ℂ) * a (m * n / d ^ 2) else 0) :
    (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
    (∀ p r : ℕ, p.Prime → ¬ p ∣ N →
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - p * a (p ^ r)) ∧
    (∀ p r : ℕ, p.Prime → p ∣ N → a (p ^ (r + 2)) = a p * a (p ^ (r + 1))) := by
  have hsum : ∀ (p : ℕ) (hp : p.Prime) (F : ℕ → ℂ),
      ∑ d ∈ p.divisors, F d = F 1 + F p := by
    intro p hp F
    rw [hp.divisors, Finset.sum_insert (by simp [hp.ne_one.symm])]
    simp [add_comm]
  have h1 : Nat.Coprime 1 N := Nat.coprime_one_left N
  refine ⟨?_, ?_, ?_⟩
  · intro m n hmn
    have h := hH m n
    rw [hmn.gcd_eq_one] at h
    simp [Nat.divisors_one] at h
    exact h.symm
  · intro p r hp hpN
    have h := hH (p ^ (r + 1)) p
    rw [Nat.gcd_eq_right (dvd_pow_self p (Nat.succ_ne_zero r))] at h
    rw [hsum p hp] at h
    have hp2 : Nat.Coprime p N := hp.coprime_iff_not_dvd.2 hpN
    rw [if_pos h1, if_pos hp2] at h
    simp only [Nat.cast_one, one_mul] at h
    have e1 : (p ^ (r + 1) * p : ℕ) / p ^ 2 = p ^ r := by
      have h1' : p ^ (r + 1) * p = p ^ (r + 2) := by rw [pow_succ]; ring_nf
      rw [h1', Nat.pow_div (by omega) hp.pos, show r + 2 - 2 = r by omega]
    have e2 : (p ^ (r + 1) * p : ℕ) / 1 ^ 2 = p ^ (r + 2) := by
      have h1' : p ^ (r + 1) * p = p ^ (r + 2) := by rw [pow_succ]; ring_nf
      rw [h1']; simp
    rw [e1, e2] at h
    linear_combination -h
  · intro p r hp hpN
    have h := hH (p ^ (r + 1)) p
    rw [Nat.gcd_eq_right (dvd_pow_self p (Nat.succ_ne_zero r))] at h
    rw [hsum p hp] at h
    have hp2 : ¬ Nat.Coprime p N := by
      rw [hp.coprime_iff_not_dvd]; exact not_not_intro hpN
    rw [if_pos h1, if_neg hp2] at h
    simp only [Nat.cast_one, one_mul] at h
    have e2 : (p ^ (r + 1) * p : ℕ) / 1 ^ 2 = p ^ (r + 2) := by
      have h1' : p ^ (r + 1) * p = p ^ (r + 2) := by rw [pow_succ]; ring_nf
      rw [h1']; simp
    rw [e2] at h
    linear_combination -h

end OMA

/-- Hecke multiplicativity and the p-power recurrences of a normalized weight-two
Hecke eigenform, deduced from the divisor-sum form of the Hecke product. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H3_R1.H2 :=
  fun a N ha hH => OMA.hecke_rec a N ha hH
