import OMAReductions.R_oeis_a248189_R1_H2_R1

namespace A248189ScalingBound

open ArithmeticFunction

private theorem sigma_prime_power_unit {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ¬ p ∣ sigma 1 (p^e) := by
  have hdiv : p ∣ ∑ i ∈ Finset.range e, p^(i+1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self p (Nat.succ_ne_zero i)
  have hsum : sigma 1 (p^e) = (∑ i ∈ Finset.range e, p^(i+1)) + 1 := by
    rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ']
    simp [add_comm]
  intro h
  have hsub := Nat.dvd_sub h hdiv
  rw [hsum, Nat.add_sub_cancel_left] at hsub
  exact hp.ne_one (Nat.dvd_one.mp hsub)

private theorem sigma_scale_val {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (j : ℕ) :
    (sigma 1 (p^j*N)).factorization p = (sigma 1 N).factorization p := by
  let e := N.factorization p
  let r := ordCompl[p] N
  have hN_eq : p^e*r = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hr : r ≠ 0 := (Nat.ordCompl_pos p hN.ne').ne'
  have hcop : p.Coprime r := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hN.ne')
  have hv (i : ℕ) : (sigma 1 (p^i*r)).factorization p = (sigma 1 r).factorization p := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left i)]
    rw [Nat.factorization_mul (sigma_pos _ _ (pow_ne_zero _ hp.ne_zero)).ne' (sigma_pos _ _ hr).ne']
    simp [Nat.factorization_eq_zero_of_not_dvd (sigma_prime_power_unit hp i)]
  calc
    (sigma 1 (p^j*N)).factorization p = (sigma 1 (p^(j+e)*r)).factorization p := by
      rw [pow_add,mul_assoc,hN_eq]
    _ = (sigma 1 r).factorization p := hv (j+e)
    _ = (sigma 1 N).factorization p := by rw [← hv e,hN_eq]

private theorem scale_bound (p k a b : ℕ) (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hw : (p^k*a)*(p^k*b) ∣ sigma 1 ((p^k*a)^2+(p^k*b)^2)) :
    p^(2*k+(a*b).factorization p) ∣ sigma 1 (a^2+b^2) := by
  have hsq : p^(2*k) = (p^k)^2 := by rw [Nat.mul_comm, pow_mul]
  have hdom : p^(2*k+(a*b).factorization p) ∣ (p^k*a)*(p^k*b) := by
    rw [pow_add, show (p^k*a)*(p^k*b) = p^(2*k)*(a*b) by rw [hsq]; ring]
    exact Nat.mul_dvd_mul (dvd_refl _) (Nat.ordProj_dvd (a*b) p)
  have hS : 0 < a^2+b^2 := by positivity
  have hbig : 0 < p^(2*k)*(a^2+b^2) := Nat.mul_pos (pow_pos hp.pos _) hS
  have hs : (p^k*a)^2+(p^k*b)^2 = p^(2*k)*(a^2+b^2) := by rw [hsq]; ring
  have hdiv := hdom.trans hw
  rw [hs] at hdiv
  have hl := (hp.pow_dvd_iff_le_factorization (sigma_pos _ _ hbig.ne').ne').mp hdiv
  rw [sigma_scale_val hS hp] at hl
  exact (hp.pow_dvd_iff_le_factorization (sigma_pos _ _ hS.ne').ne').mpr hl

private theorem no_diagonal (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ¬ p^k*p^k ∣ sigma 1 ((p^k)^2+(p^k)^2) := by
  intro h
  have hw := scale_bound p k 1 1 hp (by decide) (by decide) (by simpa using h)
  have hσ : sigma 1 2 = 3 := by
    rw [← pow_one (2 : ℕ),sigma_one_apply_prime_pow Nat.prime_two]
    decide
  norm_num [hσ] at hw
  have hd := Nat.le_of_dvd (by decide : 0 < 3) hw
  have h4 : 4 ≤ p^(2*k) := calc
    4 = 2^2 := rfl
    _ ≤ p^2 := Nat.pow_le_pow_left hp.two_le _
    _ ≤ p^(2*k) := Nat.pow_le_pow_right hp.pos (by omega)
  omega

theorem solution : OMA.R_oeis_a248189_R1_H2_R1.H1 := ⟨scale_bound,no_diagonal⟩

end A248189ScalingBound

theorem OMA.solution : OMA.R_oeis_a248189_R1_H2_R1.H1 :=
  A248189ScalingBound.solution
