import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H1`

If `P` is squarefree, `c.Coprime P`, and `x ^ 2 ∣ c * P`, then `Nat.gcd x P` has square
dividing `c * P` and coprime to `c`, so `(Nat.gcd x P) ^ 2 ∣ P`, forcing `Nat.gcd x P = 1`
and hence `x ^ 2 ∣ c`. Applying this to `x = Nat.gcd F Q` and `x = d` yields both conclusions.
-/

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3
-- Credit: @mjsechrest2

private lemma sq_dvd_of_sq_dvd_mul_squarefree {x c P : ℕ}
    (hP : Squarefree P) (hcop : c.Coprime P) (hdvd : x ^ 2 ∣ c * P) :
    x ^ 2 ∣ c := by
  let r := Nat.gcd x P
  have hr_x : r ∣ x := Nat.gcd_dvd_left x P
  have hr_P : r ∣ P := Nat.gcd_dvd_right x P
  have hr2_cP : r ^ 2 ∣ c * P := dvd_trans (pow_dvd_pow_of_dvd hr_x 2) hdvd
  have hcop_rc : Nat.Coprime (r ^ 2) c := (hcop.symm.coprime_dvd_left hr_P).pow_left 2
  have hr2_P : r ^ 2 ∣ P := hcop_rc.dvd_of_dvd_mul_left hr2_cP
  have hr1 : IsUnit r := hP r (by simpa [sq] using hr2_P)
  have hrx : r = 1 := Nat.isUnit_iff.mp hr1
  have hcop_xP : Nat.Coprime (x ^ 2) P := Nat.Coprime.pow_left 2 hrx
  exact hcop_xP.dvd_of_dvd_mul_right hdvd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hP hcop hFQ
  constructor
  · have hg2 : (Nat.gcd F Q) ^ 2 ∣ F * Q := by
      rw [sq]
      exact mul_dvd_mul (Nat.gcd_dvd_left F Q) (Nat.gcd_dvd_right F Q)
    exact sq_dvd_of_sq_dvd_mul_squarefree hP hcop (dvd_trans hg2 hFQ)
  · intro d hd
    have hd2 : d ^ 2 ∣ c * P := dvd_trans hd (dvd_trans (dvd_mul_right F Q) hFQ)
    exact dvd_trans (dvd_pow_self d (by norm_num)) (sq_dvd_of_sq_dvd_mul_squarefree hP hcop hd2)
