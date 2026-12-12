import OMAReductions.R_three_consecutive_integral_fibonacci_means_R3

/-! For odd m, Cassini gives S(S+2) = F(m+1) F(m+3), with S the sum through m.
Among Fibonacci numbers divisible by p at indices coprime to p, divisibility
by p^k is independent of the index. For this, raise to a p-power in the
quadratic algebra and use the strong divisibility of F. -/

namespace FibTransfer

open Nat Finset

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

private lemma lift_index (p a e : ℕ) (ha : p ∣ fib a) :
    p^(e+1) ∣ fib (a*p^e) := by
  let r := algebraMap ℤ R (x^a).re
  have h : (p:R) ∣ x^a - r := by
    have d : algebraMap ℤ R (p:ℤ) ∣ x^a - r := by
      apply QuadraticAlgebra.algebraMap_dvd_iff.mpr
      simp [r, im_x]
      exact_mod_cast ha
    simpa using d
  have v := dvd_sub_pow_of_dvd_sub h e
  rw [← _root_.pow_mul] at v
  have d : algebraMap ℤ R ((p:ℤ)^(e+1)) ∣ x^(a*p^e) - r^(p^e) := by simpa using v
  have k := (QuadraticAlgebra.algebraMap_dvd_iff.mp d).2
  unfold r at k
  rw [← map_pow,QuadraticAlgebra.im_sub,QuadraticAlgebra.algebraMap_im,sub_zero,im_x] at k
  exact_mod_cast k

private lemma transfer {p a b e : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b)
    (ha : p ∣ fib a) (h : p^(e+1) ∣ fib b) : p^(e+1) ∣ fib a := by
  let g := Nat.gcd b (a*p^e)
  have hg : p^(e+1) ∣ fib g := by
    unfold g
    rw [fib_gcd]
    exact Nat.dvd_gcd h (lift_index p a e ha)
  have hc : Nat.Coprime g (p^e) :=
    ((hp.coprime_iff_not_dvd.mpr (fun d => hb (d.trans (Nat.gcd_dvd_left b (a*p^e))))).symm).pow_right _
  have d : g ∣ a := hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)
  exact hg.trans (fib_dvd g a d)

private lemma sum_plus (m : ℕ) : (∑ j ∈ Icc 1 m, fib j) + 1 = fib (m+2) := by
  have h : range (m+1) = insert 0 (Icc 1 m) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [fib_succ_eq_succ_sum (m+1), h, sum_insert (by simp), fib_zero, zero_add]

private lemma cassini (k : ℕ) :
    fib (2*k+1)^2 = fib (2*k)*(fib (2*k)+fib (2*k+1)) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, show 2*k+2+1 = 2*k+1+2 by omega,
      fib_add_two (n:=2*k+1), fib_add_two (n:=2*k)]
    nlinarith only [ih]

private lemma identity (m : ℕ) (hm : Odd m) :
    let s := ∑ i ∈ Icc 1 m, fib i
    s * (s+2) = fib (m+1) * fib (m+3) := by
  dsimp only
  obtain ⟨k,rfl⟩ := hm
  have c := cassini (k+1)
  rw [show 2*(k+1) = 2*k+1+1 by omega] at c
  have h := sum_plus (2*k+1)
  rw [show 2*k+1+3 = (2*k+1+1)+2 by omega,fib_add_two (n:=2*k+1+1)]
  rw [← h] at c ⊢
  nlinarith only [c]

private lemma minus (p m a : ℕ) (h : p ∣ m) (ha : 0 < a) (hb : a < p) :
    ¬ p ∣ m+a := by
  rw [Nat.dvd_add_right h]
  exact Nat.not_dvd_of_pos_of_lt ha hb

private lemma single {p t e s a b : ℕ} (hp : p.Prime) (hl : 5 < p)
    (ha : ¬ p ∣ a) (hc : ¬ p ∣ fib b) (hd : p ∣ fib a) (he : p ∣ s)
    (h : s * (s+2) = fib a * fib b) (ht : ¬ p ∣ t) (hf : p ∣ fib t) :
    p^(e+1) ∣ s ↔ p^(e+1) ∣ fib t := by
  have cop := (hp.coprime_iff_not_dvd.mpr hc).pow_left (e+1)
  have cs := (hp.coprime_iff_not_dvd.mpr (minus p s 2 he (by omega) (by omega))).pow_left (e+1)
  constructor
  · intro d
    apply transfer hp ha hf
    apply cop.dvd_of_dvd_mul_right
    rw [← h]
    exact dvd_mul_of_dvd_left d _
  intro d
  apply cs.dvd_of_dvd_mul_right
  rw [h]
  exact dvd_mul_of_dvd_left (transfer hp ht hd d) _

end FibTransfer

open Nat Finset FibTransfer

theorem OMA.solution : OMA.R_three_consecutive_integral_fibonacci_means_R3.H2 := by
  intro m p t e hm hp hl hpm ht hf
  let s := ∑ i ∈ Icc 1 m, fib i
  have d : p ∣ p^(e+1) := dvd_pow_self p (by omega)
  suffices aux : p ∣ s → (p^(e+1) ∣ s ↔ p^(e+1) ∣ fib t) from
    ⟨fun v => ⟨d.trans v,(aux (d.trans v)).mp v⟩,fun v => (aux v.1).mpr v.2⟩
  intro h
  have id : s * (s+2) = fib (m+1) * fib (m+3) := FibTransfer.identity m hm
  have distinct (a : p ∣ fib (m+1)) (b : p ∣ fib (m+3)) : False := by
    have c : Nat.Coprime (fib (m+1)) (fib (m+3)) := by
      rw [show m+3=m+1+2 by omega,fib_add_two (n:=m+1)]
      rw [add_comm (fib (m+1))]
      exact (Nat.coprime_add_self_right.mpr (fib_coprime_fib_succ (m+1)))
    exact hp.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd a b)
  have pair := dvd_mul_of_dvd_left h (s+2)
  rw [id] at pair
  rcases hp.dvd_mul.mp pair with a|b
  · exact FibTransfer.single hp hl (minus p m 1 hpm (by omega) (by omega))
      (distinct a) a h id ht hf
  rw [mul_comm (fib (m+1))] at id
  exact FibTransfer.single hp hl (minus p m 3 hpm (by omega) (by omega))
    (fun a => distinct a b) b h id ht hf
