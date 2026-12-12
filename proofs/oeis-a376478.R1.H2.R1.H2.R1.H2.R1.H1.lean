import OMAReductions.R_oeis_a376478_R1_H2_R1_H2_R1_H2_R1

/-! The geometric sums for two prime powers in an odd Graham solution are
bounded independently of their exponents. In the final square case, Vieta's formulas
force an integer root to lie strictly between 2 and 4, contradicting modulo 3.
Credit: @Tina-Sprant
-/

namespace GrahamTwoPowers
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private theorem scaled_bounds {B q r x y K T U : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hT : 0 < T) (hU : 0 < U) (hk : 0 < K)
    (hq : q=B+x+1) (hr : r=B+y+1) (qr : q < r)
    (coeff : K+x*y = B*(B+1)) (balance : K*T*U=x*T+y*U)
    (jump : U=1 ∨ r+1 ≤ U) : U ≤ x*T ∧ T < r ∧ r < q^2 := by
  have xpos := Nat.mul_pos hx hT
  have ypos := Nat.mul_pos hy hU
  have kty : y < K*T := by
    by_contra! low
    have := Nat.mul_le_mul_right U low
    nlinarith only [this,balance,xpos]
  have ux : U ≤ x*T := by
    have := Nat.mul_le_mul_right U (show y+1 ≤ K*T by omega)
    nlinarith only [this,balance]
  have kuy : x < K*U := by
    by_contra! low
    have := Nat.mul_le_mul_right T low
    nlinarith only [this,balance,ypos]
  have tr : T < r := by
    rcases jump with eq | large
    · subst U
      have kk : x+1 ≤ K := by simpa using kuy
      have := Nat.mul_le_mul_right T kk
      nlinarith
    · have xle : x ≤ U := by omega
      have rem := Nat.sub_add_cancel xle
      have unt := congrArg (fun n : ℕ => n*T) rem
      have uny := congrArg (fun n : ℕ => n*y) rem
      have one := Nat.mul_le_mul_right (T*U) (show 1 ≤ K by omega)
      have upper : (U-x)*T ≤ y*U := by nlinarith only [balance,unt,one]
      have small := Nat.mul_le_mul_left B (show B+1 ≤ U-x by omega)
      have strict : x*y < B*(U-x) := by nlinarith only [small,coeff,hk]
      by_contra! high
      have middle := Nat.mul_le_mul_left (U-x) (show y+B ≤ T by omega)
      nlinarith only [upper,strict,middle,uny]
  have ysmall := Nat.mul_le_mul_right y (show 1 ≤ x by omega)
  have rsq : r < (B+1)^2 := by nlinarith only [ysmall,coeff,hk,hr]
  have sq := Nat.pow_le_pow_left (show B+1 ≤ q by omega) 2
  exact ⟨ux,tr,rsq.trans_le sq⟩

def geom (p e : ℕ) : ℕ := ∑ i ∈ Finset.range e, p^i

private theorem geom_two (p : ℕ) : geom p 2 = p+1 := by
  simp [geom,Finset.sum_range_succ,Nat.add_comm]

private theorem geom_three (p : ℕ) : geom p 3 = 1+p+p^2 := by
  simp [geom,Finset.sum_range_succ]

private theorem geom_mono (p : ℕ) : Monotone (geom p) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [geom,Finset.sum_range_succ]

theorem exponent_bound {B q r x y K b c : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hk : 0 < K) (hb : 0 < b) (hc : 0 < c)
    (hq : q=B+x+1) (hr : r=B+y+1) (qr : q < r) (coeff : K+x*y = B*(B+1))
    (balance : K*geom q b*geom r c=x*geom q b+y*geom r c) : b ≤ 2 ∧ c ≤ 2 := by
  have hT := geom_mono q (show 1 ≤ b by omega)
  have hU := geom_mono r (show 1 ≤ c by omega)
  have jump : geom r c = 1 ∨ r+1 ≤ geom r c := by
    by_cases h : c=1
    · left; simp [h,geom]
    · right
      have h' := geom_mono r (show 2 ≤ c by omega)
      simpa only [geom_two] using h'
  have tpos : 0 < geom q b := by
    have first : geom q 1 = 1 := by simp [geom]
    rw [first] at hT
    omega
  have upos : 0 < geom r c := by
    have first : geom r 1 = 1 := by simp [geom]
    rw [first] at hU
    omega
  obtain ⟨ux,tr,rq⟩ := scaled_bounds hx hy tpos upos hk hq hr qr coeff balance jump
  have ble : b ≤ 2 := by
    by_contra! hb3
    have := geom_mono q (show 3 ≤ b by omega)
    rw [geom_three] at this
    nlinarith only [this,tr,rq]
  have ttop := geom_mono q ble
  have tcap : geom q b ≤ q+1 := by
    simpa only [geom_two] using ttop
  have rcap : geom r c < q^2 := by
    have he := Nat.mul_le_mul_left x tcap
    have hxq : x+1 ≤ q := by omega
    have comp := Nat.mul_le_mul_left q hxq
    nlinarith
  refine ⟨ble,?_⟩
  by_contra! hc3
  have h' := geom_mono r (show 3 ≤ c by omega)
  rw [geom_three] at h'
  have pow := Nat.pow_le_pow_left qr.le 2
  nlinarith only [h',rcap,pow]

private theorem power_sum {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p-1)*geom p e+1=p^e ∧ σ 1 (p^e)=p*geom p e+1 := by
  have geomEq := geom_sum_mul_add (p-1) e
  rw [Nat.sub_add_cancel hp.one_le] at geomEq
  have first : (p-1)*geom p e+1=p^e := by simpa [geom,mul_comm] using geomEq
  refine ⟨first,?_⟩
  rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ]
  change geom p e + p^e = p*geom p e+1
  have pred := congrArg (fun n : ℕ => n*geom p e) (Nat.sub_add_cancel hp.one_le)
  nlinarith only [first,pred]

private theorem balance_exists {B q r b c : ℕ} (qprime : q.Prime) (rprime : r.Prime)
    (qr : q < r) (qlo : B+1 < q) (hb : 0 < b) (hc : 0 < c)
    (eqn : B*σ 1 (q^b*r^c)+1=(B+1)*(q^b*r^c)) :
    ∃ x y K : ℕ, 0 < x ∧ 0 < y ∧ 0 < K ∧ q=B+x+1 ∧ r=B+y+1 ∧
      K+x*y=B*(B+1) ∧ K*geom q b*geom r c=x*geom q b+y*geom r c := by
  let x := q-(B+1)
  let y := r-(B+1)
  let T := geom q b
  let U := geom r c
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [y]; omega
  have qform : q=B+x+1 := by dsimp [x]; omega
  have rform : r=B+y+1 := by dsimp [y]; omega
  have hT : 0 < T := by
    have h : 1 ≤ T := by simpa [T,geom] using geom_mono q (show 1 ≤ b by omega)
    omega
  have hU : 0 < U := by
    have h : 1 ≤ U := by simpa [U,geom] using geom_mono r (show 1 ≤ c by omega)
    omega
  obtain ⟨qpow,qs⟩ := power_sum qprime b
  obtain ⟨rpow,rs⟩ := power_sum rprime c
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes qprime rprime).mpr qr.ne).pow b c),qs,rs,← qpow,← rpow] at eqn
  change B*((q*T+1)*(r*U+1))+1=(B+1)*(((q-1)*T+1)*((r-1)*U+1)) at eqn
  have balanced : B*(B+1)*T*U=(x*y)*T*U+x*T+y*U := by
    rw [qform,rform] at eqn
    simp only [Nat.add_sub_cancel] at eqn
    nlinarith only [eqn]
  have dpos : x*y < B*(B+1) := by
    by_contra! contrary
    have h := Nat.mul_le_mul_right (T*U) contrary
    nlinarith only [h,balanced,Nat.mul_pos hx hT]
  let K := B*(B+1)-x*y
  have hk : 0 < K := Nat.sub_pos_of_lt dpos
  have coeff : K+x*y=B*(B+1) := Nat.sub_add_cancel dpos.le
  have mult := congrArg (fun n : ℕ => n*T*U) coeff
  have balance : K*T*U=x*T+y*U := by nlinarith only [mult,balanced]
  exact ⟨x,y,K,hx,hy,hk,qform,rform,coeff,balance⟩

private theorem square_vieta {C K P R : ℤ} (cpos : 1 < C) (kpos : 0 < K) (kle : K ≤ C)
    (big : 4 < P+R) (c3 : (C : ZMod 3)=0) (p3 : (P : ZMod 3)=0) (r3 : (R : ZMod 3)=0)
    (first : K-C*(C-1)+(P-(C+1))*(R-(C+1))=0)
    (second : K*P*R-P*(P-(C+1))-R*(R-(C+1))=0) : False := by
  let S := P+R
  let T := (C+1)*(K+3)-S
  have root : S^2-(C+1)*(K+3)*S+(K+2)*(K+3*C+1)=0 := by
    dsimp [S]
    linear_combination (K+2)*first-second
  have at2 : (S-2)*(T-2)=K*(K+C+1) := by
    dsimp [T]
    linear_combination -root
  have at4 : (S-4)*(T-4)=K*(K-(C+1))-6*C+6 := by
    dsimp [T]
    linear_combination -root
  have above : 2 < T := by
    by_contra! weak
    have sign := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ S-2 by dsimp [S]; omega)
      (show T-2 ≤ 0 by omega)
    nlinarith only [at2,sign,mul_pos kpos (show 0 < K+C+1 by omega)]
  have below : T < 4 := by
    by_contra! weak
    have sign := mul_nonneg (show 0 ≤ S-4 by dsimp [S]; omega) (show 0 ≤ T-4 by omega)
    have rhs := mul_nonpos_of_nonneg_of_nonpos kpos.le (show K-(C+1) ≤ 0 by omega)
    nlinarith only [at4,sign,rhs,cpos]
  have other : T=3 := by omega
  have f := congrArg (fun n : ℤ => (n : ZMod 3)) first
  have t := congrArg (fun n : ℤ => (n : ZMod 3)) other
  dsimp [T,S] at t
  push_cast at f t
  rw [c3,p3,r3] at f t
  have forbidden : ∀ k : ZMod 3,
      k-0*(0-1)+(0-(0+1))*(0-(0+1))=0 → (0+1)*(k+3)-(0+0)≠3 := by decide
  exact forbidden _ f t

private theorem square_excludes {B q r x y K : ℕ} (bn : B%3=2)
    (q3 : (q : ZMod 3)=2) (r3 : (r : ZMod 3)=2) (qr : q < r)
    (hx : 0 < x) (hy : 0 < y) (hk : 0 < K) (qform : q=B+x+1) (rform : r=B+y+1)
    (coeff : K+x*y=B*(B+1))
    (raw : K*geom q 2*geom r 2=x*geom q 2+y*geom r 2) : False := by
  have balance : K*(q+1)*(r+1)=x*(q+1)+y*(r+1) := by
    simpa only [geom_two] using raw
  have ysmall : y < B*(B+1) := by
    have small := Nat.mul_le_mul_right y (show 1 ≤ x by omega)
    nlinarith only [small,coeff,hk]
  have ylim := ysmall.le.trans (Nat.mul_le_mul_left B (show B+1 ≤ q+1 by omega))
  have kle : K ≤ B+1 := by
    by_contra! large
    have hi := Nat.mul_lt_mul_of_pos_right large (show 0<(q+1)*(r+1) by positivity)
    have xu := Nat.mul_le_mul_right (q+1) (show x ≤ r+1 by omega)
    have yu := Nat.mul_le_mul_right (r+1) ylim
    nlinarith only [hi,xu,yu,balance]
  have b3 : (B : ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff B 2 3).mpr bn
  have qz : (q:ℤ) = B+x+1 := by exact_mod_cast qform
  have rz : (r:ℤ) = B+y+1 := by exact_mod_cast rform
  have kz : (K:ℤ)+(x:ℤ)*y=B*(B+1) := by exact_mod_cast coeff
  have bz : (K:ℤ)*(q+1)*(r+1)=x*(q+1)+y*(r+1) := by exact_mod_cast balance
  push_cast at qz rz kz bz
  apply square_vieta (C := (B:ℤ)+1) (K := K) (P := (q:ℤ)+1) (R := (r:ℤ)+1)
  · exact_mod_cast (show 1 < B+1 by omega)
  · exact_mod_cast hk
  · exact_mod_cast kle
  · exact_mod_cast (show 4<(q+1)+(r+1) by omega)
  · push_cast; rw [b3] <;> decide
  · push_cast; rw [q3] <;> decide
  · push_cast; rw [r3] <;> decide
  · rw [qz,rz]
    linear_combination kz
  · rw [qz,rz] at bz ⊢
    linear_combination bz

private theorem short_one {p : ℕ} (hp : p.Prime) :
    (σ 1 (p^1) : ZMod 3) = (p:ZMod 3)+1 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ,add_comm]

private theorem short_two {p : ℕ} (hp : p.Prime) :
    (σ 1 (p^2) : ZMod 3) = (p:ZMod 3)^2+p+1 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ] <;> ring

theorem excluded {B q r b c : ℕ} (bn : B%3=2) (qp : q.Prime) (rp : r.Prime)
    (qr : q < r) (qlo : B+1 < q) (hb : 0 < b) (hc : 0 < c) (notPair : ¬(b=1 ∧ c=1)) :
    B*σ 1 (q^b*r^c)+1 ≠ (B+1)*(q^b*r^c) := by
  intro eqn
  obtain ⟨x,y,K,hx,hy,hk,qform,rform,coeff,balance⟩ := balance_exists qp rp qr qlo hb hc eqn
  obtain ⟨ble,cle⟩ := exponent_bound hx hy hk hb hc qform rform qr coeff balance
  rw [isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_primes qp rp).mpr qr.ne).pow b c)] at eqn
  have cast := congrArg (fun n : ℕ => (n:ZMod 3)) eqn
  push_cast at cast
  have b3 : (B : ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff B 2 3).mpr bn
  rw [b3] at cast
  have select : ∀ u v : ZMod 3, 2*u+1=(2+1)*v → u=1 := by decide
  have sigOne := select _ _ cast
  have nonzero {p : ℕ} (hp : p.Prime) (big : 3 < p) : (p:ZMod 3) ≠ 0 := by
    intro hz
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp ((ZMod.natCast_eq_zero_iff p 3).mp hz)
    omega
  have qnz := nonzero qp (by omega : 3 < q)
  have rnz := nonzero rp (by omega : 3 < r)
  have cross : ∀ u v : ZMod 3, u≠0 → v≠0 → (u+1)*(v^2+v+1)≠1 := by decide
  have both : ∀ u v : ZMod 3, u≠0 → v≠0 → (u^2+u+1)*(v^2+v+1)=1 → u=2 ∧ v=2 := by decide
  obtain rfl|rfl : b=1 ∨ b=2 := by omega
  · obtain rfl|rfl : c=1 ∨ c=2 := by omega
    · exact notPair ⟨rfl,rfl⟩
    · rw [short_one qp,short_two rp] at sigOne
      exact cross _ _ qnz rnz sigOne
  · obtain rfl|rfl : c=1 ∨ c=2 := by omega
    · rw [short_two qp,short_one rp,mul_comm] at sigOne
      exact cross _ _ rnz qnz sigOne
    · rw [short_two qp,short_two rp] at sigOne
      obtain ⟨qq,rr⟩ := both _ _ qnz rnz sigOne
      exact square_excludes bn qq rr qr hx hy hk qform rform coeff balance

end GrahamTwoPowers

theorem OMA.solution : OMA.R_oeis_a376478_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B q r b c bn qp rp qr qlo hb hc hnot
  exact GrahamTwoPowers.excluded bn qp rp qr qlo hb hc hnot
