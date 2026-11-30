import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H1_R1.H2 := by
  intro a N _ h
  have hrec (p r : ℕ) (hp : p.Prime) :
      a p * a (p^(r+1)) = a (p^(r+2)) + (if p.Coprime N then (p : ℂ) * a (p^r) else 0) := by
    have hg : p.gcd (p^(r+1)) = p := Nat.gcd_eq_left (dvd_pow_self _ (by omega))
    have he : p * p ^ (r+1) = p ^ (r+2) := by ring
    have he' : p^(r+2) / p^2 = p^r := by
      rw [pow_add, Nat.mul_div_cancel _ (pow_pos hp.pos 2)]
    simpa [hg, hp.divisors, hp.ne_one.symm, he, he'] using h p (p^(r+1))
  refine ⟨?_, ?_, ?_⟩
  · intro m n hmn
    simpa [hmn.gcd_eq_one] using (h m n).symm
  · intro p r hp hn
    have hh := hrec p r hp
    rw [if_pos (hp.coprime_iff_not_dvd.mpr hn)] at hh
    linear_combination -hh
  · intro p r hp hn
    have hh := hrec p r hp
    simpa [hp.coprime_iff_not_dvd, hn] using hh.symm
