import OMAStatements.S_mo_420531
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.Content

/-!
# Proof of mo-420531

Characterizes when `(gcd P Q) % R = gcd (P % R) (Q % R)` for polynomials `P, Q, R` over a field `K`.
-/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_420531.main := by
  intro K _ _ _ P Q R
  dsimp only
  set d := gcd P Q % R
  set p := P % R
  set q := Q % R
  constructor
  · intro hd
    by_cases hpq : p = 0 ∧ q = 0
    · left
      exact ⟨EuclideanDomain.mod_eq_zero.mp hpq.1, EuclideanDomain.mod_eq_zero.mp hpq.2⟩
    · right
      have hgcd_ne : gcd p q ≠ 0 := fun h0 =>
        hpq ⟨zero_dvd_iff.mp (h0 ▸ gcd_dvd_left p q), zero_dvd_iff.mp (h0 ▸ gcd_dvd_right p q)⟩
      have hd_monic : d.Monic := by
        rw [hd, ← normalize_gcd p q]
        exact monic_normalize hgcd_ne
      have hdp : d ∣ p := hd ▸ gcd_dvd_left p q
      have hdq : d ∣ q := hd ▸ gcd_dvd_right p q
      have hcop : IsCoprime (p / d) (q / d) := by
        rw [hd]
        exact isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hgcd_ne
      exact ⟨hd_monic, hdp, hdq, hcop⟩
  · rintro (⟨hRP, hRQ⟩ | ⟨hd_monic, hdp, hdq, hcop⟩)
    · have hp0 : p = 0 := EuclideanDomain.mod_eq_zero.mpr hRP
      have hq0 : q = 0 := EuclideanDomain.mod_eq_zero.mpr hRQ
      have hd0 : d = 0 := EuclideanDomain.mod_eq_zero.mpr (dvd_gcd hRP hRQ)
      rw [hd0, hp0, hq0, gcd_zero_left, normalize_zero]
    · have hd_ne : d ≠ 0 := hd_monic.ne_zero
      have h1 : d ∣ gcd p q := dvd_gcd hdp hdq
      have h2 : gcd p q ∣ d := by
        obtain ⟨u, v, huv⟩ := hcop
        have hp_eq : d * (p / d) = p := EuclideanDomain.mul_div_cancel' hd_ne hdp
        have hq_eq : d * (q / d) = q := EuclideanDomain.mul_div_cancel' hd_ne hdq
        have hcomb : u * p + v * q = d := by
          calc
            u * p + v * q = u * (d * (p / d)) + v * (d * (q / d)) := by rw [hp_eq, hq_eq]
            _ = d * (u * (p / d) + v * (q / d)) := by ring
            _ = d * 1 := by rw [huv]
            _ = d := mul_one d
        rw [← hcomb]
        exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left p q) u)
          (dvd_mul_of_dvd_right (gcd_dvd_right p q) v)
      calc
        d = normalize d := hd_monic.normalize_eq_self.symm
        _ = normalize (gcd p q) := normalize_eq_normalize h1 h2
        _ = gcd p q := normalize_gcd p q
