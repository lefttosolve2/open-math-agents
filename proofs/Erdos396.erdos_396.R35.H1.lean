import OMAReductions.R_Erdos396_erdos_396_R35
import Mathlib

-- Step Erdos396.erdos_396.R35.H1: hypothesis H1 of reduction Erdos396.erdos_396.R35
-- Credit: @ryanchard

lemma r35_ident (k n : ℕ) (hk : k < n) :
    ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) =
      n.centralBinom * (n.descFactorial (k + 1)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.centralBinom]
  have h1 : (n + k + 1).choose (k + 1) = (n + k + 1).choose n :=
    Nat.choose_symm_of_eq_add (by ring)
  have h2 := @Nat.choose_mul (2 * n) (n + k + 1) n (by omega)
  have e1 : 2 * n - n = n := by omega
  have e2 : n + k + 1 - n = k + 1 := by omega
  rw [e1, e2] at h2
  rw [h1]
  calc (2 * n).choose (n + k + 1) * ((k + 1).factorial * (n + k + 1).choose n)
      = (k + 1).factorial * ((2 * n).choose (n + k + 1) * (n + k + 1).choose n) := by ring
    _ = (k + 1).factorial * ((2 * n).choose n * n.choose (k + 1)) := by rw [h2]
    _ = (2 * n).choose n * ((k + 1).factorial * n.choose (k + 1)) := by ring

lemma r35_far (k n p : ℕ) (hk : k < n) (hp : p.Prime) (hkp : 2 * k + 1 < p)
    (hd : p ∣ n.descFactorial (k + 1)) : ¬ p ∣ (n + k + 1).descFactorial (k + 1) := by
  intro he
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finset_prod_iff] at hd he
  obtain ⟨i, hi, hpi⟩ := hd
  obtain ⟨j, hj, hpj⟩ := he
  rw [Finset.mem_range] at hi hj
  have hsub : n + k + 1 - j - (n - i) = k + 1 - j + i := by omega
  have hdiv : p ∣ k + 1 - j + i := by
    rw [← hsub]
    exact Nat.dvd_sub hpj hpi
  have hle : k + 1 - j + i ≤ 2 * k + 1 := by omega
  have hpos2 : 0 < k + 1 - j + i := by omega
  have := Nat.le_of_dvd hpos2 hdiv
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R35.H1 := by
  intro k n hk
  have hI := r35_ident k n hk
  have hdpos : 0 < n.descFactorial (k + 1) := Nat.descFactorial_pos.mpr (by omega)
  refine ⟨hI, ?_, ?_⟩
  · rw [hI, pow_two]
    constructor
    · intro h
      exact Nat.mul_dvd_mul_right h _
    · intro h
      exact (Nat.mul_dvd_mul_iff_right hdpos).mp h
  · intro p hp hkp hd
    have hfar := r35_far k n p hk hp hkp hd
    refine ⟨hfar, ?_⟩
    intro hdc
    have hcop : Nat.Coprime (p ^ 2) ((n + k + 1).descFactorial (k + 1)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hfar)
    have h1 : (n.descFactorial (k + 1)) ^ 2 ∣
        ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) := by
      rw [hI, pow_two]
      exact Nat.mul_dvd_mul_right hdc _
    have h2 : p ^ 2 ∣ ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) :=
      (pow_dvd_pow_of_dvd hd 2).trans h1
    exact hcop.dvd_of_dvd_mul_right h2
