import OMAReductions.R_mo_135608_R1_H2_R1

/-!
# Exact least primes along quadratic sequences
Credit: @Topgrace

Take j=ys-d-1, n=T(j)+xs and p=4xs+1. At index j+i the candidate is
  4(x-iy)s + 1 + 2i(2d+1-i).
For 1 ≤ i ≤ d its constant term is a proper divisor if s is a multiple
of a suitable factorial. Larger i give a triangular number exceeding n.
Infinitely many primes congruent to 1 modulo 4x times this factorial
supply the desired s. No simultaneous primality assumption is needed.
-/

namespace EulerRays135608

open OMA.R_mo_135608_R1_H2_R1

private theorem top (x y d s j : ℕ) (hhi : x < (d+1)*y)
    (hs : (d+1)^2 < s) (hj : j+d+1 = y*s) :
    j*(j+1)+2*(x*s) < y*s*(y*s+1) := by
  have e : y*s*(y*s+1)+(d+1)^2 = j*(j+1)+2*((d+1)*y*s)+(d+1) := by
    rw [mul_assoc (d+1) y s, ← hj]; ring
  have h := Nat.mul_le_mul_right s (show x+1 ≤ (d+1)*y by omega)
  rw [add_mul,one_mul] at h
  omega

private theorem sieve (x y d s j i p : ℕ) (hlo : d*y < x)
    (hs : 0 < s) (hfac : (1+2*d*(2*d+1)).factorial ∣ s)
    (hj : j+d+1 = y*s) (hi : 0 < i) (hid : i ≤ d)
    (eq : p + 2*((j+i)*(j+i+1)) = 4*(x*s)+1+2*(j*(j+1))) : ¬ p.Prime := by
  let c := 1+2*i*(2*d+1-i)
  have hpos : 0 < 2*d+1-i := by omega
  have hc : 1 < c := by
    unfold c
    have : 0 < 2*i*(2*d+1-i) := by positivity
    omega
  have hbound : c ≤ 1+2*d*(2*d+1) :=
    Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.sub_le _ _)) _
  have hd : c ∣ s := dvd_trans (Nat.dvd_factorial (by omega) hbound) hfac
  have hl : i*y < x := lt_of_le_of_lt (Nat.mul_le_mul_right _ hid) hlo
  have h : 0 < x-i*y := by omega
  have he : p = 4*((x-i*y)*s)+c := by
    have h1 : (x-i*y)*s + i*(y*s) = x*s := by
      rw [← mul_assoc, ← add_mul, Nat.sub_add_cancel hl.le]
    have h2 : 2*i*(2*d+1-i) + 2*i*i = 2*i*(2*d+1) := by
      rw [← mul_add, Nat.sub_add_cancel (by omega : i ≤ 2*d+1)]
    rw [← hj] at h1
    unfold c
    nlinarith only [h1,h2,eq]
  rw [he]
  have hd' : c ∣ 4*((x-i*y)*s) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  exact Nat.not_prime_of_dvd_of_ne (dvd_add hd' (dvd_refl c)) hc.ne'
    (by have : 0 < 4*((x-i*y)*s) := by positivity
        omega)

theorem exact_rays : OMA.R_mo_135608_R1_H2_R1.H1 := by
  intro x y d M hlo hhi
  let F := (1+2*d*(2*d+1)).factorial
  let L := M+(d+1)^2
  have hF : 0 < F := Nat.factorial_pos _
  have hx : 0 < x := by omega
  obtain ⟨p,hp,hpbig,hmod⟩ := Nat.exists_prime_gt_modEq_one (4*(x*L)+1)
      (show 4*x*F ≠ 0 by positivity)
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
  let s := F*w
  have ep : p = 4*(x*s)+1 := by unfold s; rw [← mul_assoc, ← mul_assoc, ← hw]; omega
  have hs : L < s := by
    by_contra! h
    have := Nat.mul_le_mul_left x h
    omega
  unfold L at hs
  have hy : 0 < y := by by_contra! h; rw [show y=0 by omega,mul_zero] at hhi; omega
  have hlim : d+1 ≤ (d+1)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hsy := Nat.le_mul_of_pos_left s hy
  let j := y*s-(d+1)
  let n := j*(j+1)/2+x*s
  have hj : j+d+1 = y*s := by unfold j; omega
  have ev : j*(j+1)%2=0 := by
    rw [Nat.mul_mod]
    rcases (show j%2 = 0 ∨ (j+1)%2 = 0 by omega) with h | h <;> simp [h]
  have e : 8*n+3 = (2*(j+1)-1)^2 + 2*(4*(x*s)+1) := by
    unfold n
    rw [show 2*(j+1)-1 = 2*j+1 by omega, show (2*j+1)^2 = 4*(j*(j+1))+1 by ring]
    omega
  refine ⟨s,j,n,by omega,hj,rfl,ep ▸ hp,e,?_⟩
  intro k q hk hq he
  let u := k-1
  have eq : q+2*(u*(u+1)) = 4*(x*s)+1+2*(j*(j+1)) := by
    rw [show 2*k-1 = 2*u+1 by unfold u; omega,
      show (2*u+1)^2 = 4*(u*(u+1))+1 by ring] at he
    unfold n at he
    omega
  by_contra! lt
  have hju : j < u := by
    by_contra! le
    have := Nat.mul_le_mul le (Nat.add_le_add_right le 1)
    omega
  have hua : u < y*s := by
    by_contra! ge
    have := Nat.mul_le_mul ge (Nat.add_le_add_right ge 1)
    have := top x y d s j hhi (by omega) hj
    omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hju.le
  rw [hi] at eq
  exact sieve x y d s j i q hlo (by omega) (dvd_mul_right F w) hj
    (by omega) (by omega) eq hq

/-- Each rational mesh interval (a/b,(a+1)/b) contains the normalized
least prime p/√(32n) for arbitrarily large represented n. -/
theorem mesh (a b M : ℕ) (hb : 0 < b) :
    ∃ n k p : ℕ, M < n ∧ 0 < k ∧ p.Prime ∧ 8*n+3 = (2*k-1)^2+2*p ∧
    (∀ u q : ℕ, 0 < u → q.Prime → 8*n+3 = (2*u-1)^2+2*q → p ≤ q) ∧
    a^2*(32*n) < (b*p)^2 ∧ (b*p)^2 < (a+1)^2*(32*n) := by
  let d := a/b
  let x := 2*a+1
  let y := 2*b
  have hl : d*y < x := by
    have : d*b ≤ a := Nat.div_mul_le_self a b
    unfold x y
    nlinarith only [this]
  have hh : x < (d+1)*y := by
    have : a < (d+1)*b := by
      have e := Nat.mod_add_div a b
      have h := Nat.mod_lt a hb
      change a < (a/b+1)*b
      rw [add_mul,mul_comm (a/b),one_mul]
      omega
    unfold x y
    nlinarith only [this]
  obtain ⟨s,j,n,hs,hj,hn,hp,eq,least⟩ :=
    exact_rays x y d (M+(d+1)^2+4*(a+1)*(d+1)+b+a) hl hh
  have hnx := Nat.le_mul_of_pos_left s (show 0 < x by omega)
  refine ⟨n,j+1,_,by omega,by omega,hp,eq,least,?_⟩
  have htop := top x y d s j hh (by omega) hj
  have he : j*(j+1)%2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show j%2 = 0 ∨ (j+1)%2 = 0 by omega) with h | h <;> simp [h]
  have hu : 2*n ≤ (y*s+1)^2 := by
    rw [show (y*s+1)^2 = y*s*(y*s+1)+y*s+1 by ring]
    omega
  have hd : j^2 ≤ 2*n := by
    rw [show j*(j+1)=j^2+j by ring] at hn he
    omega
  have hbs := Nat.le_mul_of_pos_left s hb
  have h1 : 4*a*(y*s+1) < b*(4*(x*s)+1) := by
    have h : a < b*s := by omega
    unfold x y
    nlinarith only [h, hb]
  have h2 : b*(4*(x*s)+1) < 4*(a+1)*j := by
    have h : 4*(a+1)*(d+1)+b < b*s := by omega
    have heq := congrArg (fun z : ℕ => 4*(a+1)*z) hj
    unfold x y at *
    nlinarith only [h, heq, hbs, Nat.zero_le s]
  constructor
  · calc
      a^2*(32*n) = (4*a)^2*(2*n) := by ring
      _ ≤ (4*a)^2*(y*s+1)^2 := Nat.mul_le_mul_left _ hu
      _ = (4*a*(y*s+1))^2 := (mul_pow _ _ _).symm
      _ < _ := Nat.pow_lt_pow_left h1 (by decide)
  · calc
      _ < (4*(a+1)*j)^2 := Nat.pow_lt_pow_left h2 (by decide)
      _ = (4*(a+1))^2*j^2 := mul_pow _ _ _
      _ ≤ (4*(a+1))^2*(2*n) := Nat.mul_le_mul_left _ hd
      _ = _ := by ring

/-- On indices where Euler's representation exists, its least prime
divided by √(32n) visits every positive open interval infinitely often. -/
theorem density (A B : ℝ) (hA : 0 ≤ A) (hAB : A < B) (M : ℕ) :
    ∃ n k p : ℕ, M < n ∧ 0 < k ∧ p.Prime ∧ 8*n+3 = (2*k-1)^2+2*p ∧
    (∀ u q : ℕ, 0 < u → q.Prime → 8*n+3 = (2*u-1)^2+2*q → p ≤ q) ∧
    A < p / Real.sqrt (32*n) ∧ p / Real.sqrt (32*n) < B := by
  have hd : 0 < B-A := by linarith
  obtain ⟨b,hb⟩ := exists_nat_gt (2/(B-A))
  have hbp : 0 < (b : ℝ) := lt_trans (by positivity) hb
  have hgap : 2 < (b : ℝ)*(B-A) := (div_lt_iff₀ hd).mp hb
  let a := ⌊A*b⌋₊+1
  have ha : A*b < (a : ℝ) := by
    unfold a
    push_cast
    exact Nat.lt_floor_add_one _
  have hhi : (a : ℝ)+1 < B*b := by
    have := Nat.floor_le (show 0 ≤ A*b by positivity)
    unfold a
    push_cast
    nlinarith
  obtain ⟨n,k,p,hn,hk,hp,e,least,h1,h2⟩ := mesh a b M (by exact_mod_cast hbp)
  refine ⟨n,k,p,hn,hk,hp,e,least,?_⟩
  let z := Real.sqrt (32*n)
  have hn0 : 0 < n := by omega
  have hz : 0 < z := by unfold z; positivity
  have hz2 : z^2 = 32*(n : ℝ) := Real.sq_sqrt (by positivity)
  have l : (a : ℝ)*z < b*p := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,hz2]
    exact_mod_cast h1
  have u : (b : ℝ)*p < ((a : ℝ)+1)*z := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow ((a : ℝ)+1),hz2]
    exact_mod_cast h2
  change A < p/z ∧ p/z < B
  rw [lt_div_iff₀ hz, div_lt_iff₀ hz]
  constructor
  · apply lt_of_mul_lt_mul_left _ hbp.le
    rw [← mul_assoc,mul_comm (b : ℝ) A]
    exact (mul_lt_mul_of_pos_right ha hz).trans l
  · apply lt_of_mul_lt_mul_left _ hbp.le
    rw [← mul_assoc,mul_comm (b : ℝ) B]
    exact u.trans (mul_lt_mul_of_pos_right hhi hz)

end EulerRays135608

theorem OMA.solution : OMA.R_mo_135608_R1_H2_R1.H1 := EulerRays135608.exact_rays
