import OMAReductions.R_three_consecutive_integral_fibonacci_means_R2

namespace FibPowerH1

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

private def y : R := 1-x

private theorem xy : x+y = 1 := by unfold y;ring

private theorem yy : y^2 = y+1 := by
  unfold y
  linear_combination xx

private theorem diff_sq : (x-y)^2 = 5 := by
  unfold y
  linear_combination 4*xx

private theorem im_y (t : ℕ) :
    (y^t * x^2).im = (Nat.fib (t+1):ℤ) - 2*Nat.fib t := by
  induction t using Nat.twoStepInduction with
  | zero => simp [im_x]
  | one =>
    have h : y*x^2 = -x := by unfold y;linear_combination -x*xx
    rw [pow_one,h]
    simp [x]
  | more t h h' =>
    rw [pow_add,yy,mul_add,mul_one,← pow_succ,add_mul,QuadraticAlgebra.im_add,h',h,
      Nat.fib_add_two (n:=t+1),Nat.fib_add_two (n:=t)]
    push_cast
    ring

private theorem signs (p : ℕ) (hp : p.Prime) (hne : p ≠ 5) (ho : p ≠ 2) :
    (5^ (p/2) % p = 1 ∧ (p:R) ∣ (5:R)^(p/2)-1) ∨
    (5^ (p/2) % p ≠ 1 ∧ (p:R) ∣ (5:R)^(p/2)+1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have nz : (5:ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 5 := fun d => hne ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d)
    simpa using (mt (ZMod.natCast_eq_zero_iff 5 p).mp h)
  have two : p/2*2=p-1 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two ho);omega
  have h : ((5:ZMod p)^(p/2))^2 = 1 := by
    rw [← pow_mul,two,ZMod.pow_card_sub_one_eq_one nz]
  have one : 5^(p/2)%p=1 ↔ (5:ZMod p)^(p/2)=1 := by
    have eq := ZMod.natCast_eq_natCast_iff (5^(p/2)) 1 p
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] using eq.symm
  by_cases a : 5^(p/2)%p=1
  · left
    refine ⟨a,?_⟩
    have d : (p:ℤ) ∣ (5:ℤ)^(p/2)-1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast;rw [one.mp a,sub_self])
    simpa using (map_dvd (algebraMap ℤ R) d)
  · right
    refine ⟨a,?_⟩
    have ne := (sq_eq_one_iff.mp h).resolve_left (mt one.mpr a)
    have d : (p:ℤ) ∣ (5:ℤ)^(p/2)+1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast;rw [ne,neg_add_cancel])
    simpa using (map_dvd (algebraMap ℤ R) d)

private theorem frobenius (p : ℕ) (hp : p.Prime) (hne : p ≠ 5) :
    (p:R) ∣ x^p - (if p ≠ 2 ∧ 5^(p/2)%p=1 then x else y) := by
  by_cases ho : p=2
  · subst p
    simp only [Nat.cast_ofNat,ne_eq,not_true_eq_false,false_and,if_false,xx]
    exact ⟨x, by unfold y;ring⟩
  have odd := hp.odd_of_ne_two ho
  have pos : p=2*(p/2)+1 := by have := Nat.odd_iff.mp odd;omega
  have pos' : (p:R) = 2*((p/2:ℕ):R)+1 := by exact_mod_cast pos
  have cop : IsCoprime (p:R) 2 := ⟨1,-((p/2:ℕ):R),by linear_combination pos'⟩
  obtain ⟨a,ha⟩ := exists_add_pow_prime_eq hp x y
  obtain ⟨b,hb⟩ := exists_add_pow_prime_eq hp x (-y)
  rw [xy,one_pow] at ha
  rw [odd.neg_pow,← sub_eq_add_neg] at hb
  have hpow : (x-y)^p = (5:R)^(p/2)*(x-y) := by
    conv => lhs;rw [pos,pow_succ,pow_mul,diff_sq]
  rw [hpow] at hb
  apply cop.dvd_of_dvd_mul_left
  rcases signs p hp hne ho with ⟨h,c,hc⟩|⟨h,c,hc⟩
  · rw [if_pos ⟨ho,h⟩]
    refine ⟨-x*y*a+x*y*b+c*(x-y),?_⟩
    linear_combination -ha - hb + (x-y)*hc - xy
  · rw [if_neg (fun t => h t.2)]
    refine ⟨-x*y*a+x*y*b+c*(x-y),?_⟩
    linear_combination -ha - hb + (x-y)*hc - xy

end FibPowerH1

open FibPowerH1

theorem OMA.solution : OMA.R_three_consecutive_integral_fibonacci_means_R2.H1 := by
  intro p t e hp hne hd
  let z := if p ≠ 2 ∧ 5^(p/2)%p=1 then x else y
  have g : (p:R) ∣ x^p-z := frobenius p hp hne
  have d := dvd_sub_pow_of_dvd_sub g e
  obtain ⟨v,rfl⟩ := hd
  have m := d.trans (sub_dvd_pow_sub_pow _ _ v)
  have a := dvd_mul_of_dvd_right m (x^2)
  rw [mul_sub,← pow_mul,← pow_mul,← pow_mul,← pow_add,Nat.add_comm 2,mul_comm (x^2)] at a
  have i := coord a
  rw [im_x] at i
  unfold z at i
  by_cases h : p ≠ 2 ∧ 5^(p/2)%p=1
  · rw [if_pos h,← pow_add,im_x] at i
    rwa [if_pos h]
  · rw [if_neg h,im_y] at i
    rwa [if_neg h]
