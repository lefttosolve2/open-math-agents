import OMAReductions.R_three_consecutive_integral_fibonacci_means_R2

namespace FibPowerH2

open scoped QuadraticAlgebra
private abbrev R := QuadraticAlgebra ℤ 1 1

private def x : R := QuadraticAlgebra.omega

private theorem xx : x^2 = x+1 := by
  rw [pow_two]
  unfold x
  rw [QuadraticAlgebra.omega_mul_omega_eq_add]
  simp [add_comm]

private theorem im_x (t : ℕ) : (x^t).im = (Nat.fib t:ℤ) := by
  induction t using Nat.twoStepInduction with
  | zero => simp
  | one => simp [x]
  | more t h h' =>
    rw [pow_add,xx,mul_add,mul_one,← pow_succ,QuadraticAlgebra.im_add,h',h,Nat.fib_add_two]
    push_cast
    ring

private theorem coord {p e : ℕ} {a b : R} (h : (p:R)^e ∣ a-b) :
    (p:ℤ)^e ∣ a.im - b.im := by
  have d : algebraMap ℤ R ((p:ℤ)^e) ∣ a-b := by simpa using h
  simpa using (QuadraticAlgebra.algebraMap_dvd_iff.mp d).2

private theorem five_step (t e : ℕ) (h : 5^e ∣ t) :
    (5:ℤ)^(e+1) ∣ (Nat.fib (5*t+2):ℤ) - 3^t := by
  have q : (5:R) ∣ x^5 - 3 := by
    refine ⟨x,?_⟩
    linear_combination (x^3+x^2+2*x+3)*xx
  obtain ⟨v,rfl⟩ := h
  have g : ((5:ℕ):R) ∣ x^5 - 3 := by norm_num;exact q
  have d := (dvd_sub_pow_of_dvd_sub g e).trans (sub_dvd_pow_sub_pow _ _ v)
  have mult := dvd_mul_of_dvd_right d (x^2)
  rw [mul_sub,← pow_mul,← pow_mul,← pow_mul] at mult
  have i := coord mult
  rw [← pow_add,im_x] at i
  have re : x^2 * 3^(5^e*v) = (algebraMap ℤ R ((3:ℤ)^(5^e*v))) * x^2 := by
    simp [mul_comm]
  rw [re] at i
  simp only [QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im] at i
  simpa [im_x,Nat.add_comm] using i

private theorem base (m : ℕ) : (5:ℤ) ∣ 3^m-1 ↔ 4 ∣ m := by
  have h : ((3:ℤ)^m-1)%5 = (3^(m%4)-1:ℤ)%5 := by
    have z : (3:ℤ)^m ≡ 3^(m%4) [ZMOD 5] := by
      calc
        _ = 3^(m%4) * ((3:ℤ)^4)^(m/4) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
        _ ≡ 3^(m%4) * (1:ℤ)^(m/4) [ZMOD 5] :=
          Int.ModEq.mul_left _ ((show (3:ℤ)^4 ≡ 1 [ZMOD 5] by decide).pow _)
        _ = _ := by simp
    exact z.sub_right 1
  rw [Int.dvd_iff_emod_eq_zero,h,Nat.dvd_iff_mod_eq_zero]
  have h4 : m%4 ≤ 3 := by omega
  interval_cases m%4 <;> decide

end FibPowerH2

open FibPowerH2

theorem OMA.solution : OMA.R_three_consecutive_integral_fibonacci_means_R2.H2 := by
  intro m e hd
  obtain ⟨v,hv⟩ := hd
  rw [pow_succ',mul_assoc] at hv
  subst m
  have eq := five_step (5^e*v) e (dvd_mul_right _ _)
  rw [dvd_iff_dvd_of_dvd_sub (show (5:ℤ)^(e+1) ∣
      ((Nat.fib (5*(5^e*v)+2):ℤ)-1) - (3^(5^e*v)-1) by
    rw [sub_sub_sub_cancel_right];exact eq)]
  constructor
  · intro h
    exact dvd_mul_of_dvd_right ((base _).mp ((dvd_pow_self (5:ℤ) (by omega : e+1≠0)).trans h)) _
  intro h
  have cop : Nat.Coprime 4 (5*5^e) :=
    (show Nat.Coprime 4 5 by decide).mul_right ((show Nat.Coprime 4 5 by decide).pow_right e)
  rw [← mul_assoc] at h
  have d := cop.dvd_of_dvd_mul_left h
  have he := (base _).mpr d
  have hd := dvd_sub_pow_of_dvd_sub (p:=5) (a:=(3:ℤ)^v) (b:=1) (by norm_num; exact he) e
  rw [← pow_mul,one_pow,Nat.mul_comm] at hd
  norm_num at hd
  exact hd
