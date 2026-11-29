import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R1

namespace OMALegA6de

theorem balance (p n : ℕ) :
    n.centralBinom.factorization p + n.factorial.factorization p +
      n.factorial.factorization p = (2 * n).factorial.factorization p := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h
  change n.centralBinom * n.factorial * n.factorial = (2 * n).factorial at h
  have hn := (Nat.centralBinom_pos n).ne'
  rw [← h, Nat.factorization_mul (mul_ne_zero hn n.factorial_ne_zero) n.factorial_ne_zero,
    Nat.factorization_mul hn n.factorial_ne_zero]
  rfl

theorem legendre_digits (p m : ℕ) (hp : p.Prime) :
    (p - 1) * m.centralBinom.factorization p + (p.digits (2 * m)).sum =
      2 * (p.digits m).sum := by
  haveI := Fact.mk hp
  have h1 := sub_one_mul_padicValNat_factorial (p := p) (2 * m)
  have h2 := sub_one_mul_padicValNat_factorial (p := p) m
  rw [← Nat.factorization_def _ hp] at h1 h2
  have s1 := Nat.digit_sum_le p (2 * m)
  have s2 := Nat.digit_sum_le p m
  have hb := balance p m
  have hb' : (p - 1) * (2 * m).factorial.factorization p =
      (p - 1) * m.centralBinom.factorization p + 2 * ((p - 1) * m.factorial.factorization p) := by
    rw [← hb]; ring
  omega

end OMALegA6de

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2_H2_R1.H1 :=
  fun p m hp => OMALegA6de.legendre_digits p m hp
