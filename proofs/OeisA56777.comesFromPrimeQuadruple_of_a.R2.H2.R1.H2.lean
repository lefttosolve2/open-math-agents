import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1
import Mathlib.Tactic

/-! An odd squarefree product of three primes cannot have a fourth-power
partner satisfying the prescribed gap, totient, and divisor-sum equations. -/

open Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace A056777FourthPower
private theorem odd_prime_ge_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have := hp.two_le
  have := Nat.odd_iff.mp ho
  omega

private theorem triple_formulas {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ((a*b*c).totient : ℚ) = ((a:ℚ)-1)*(b-1)*(c-1) ∧
    (σ 1 (a*b*c) : ℚ) = ((a:ℚ)+1)*(b+1)*(c+1) := by
  have h₁ := (Nat.coprime_primes ha hb).mpr hab
  have h₂ := ((Nat.coprime_primes ha hc).mpr hac).mul_left ((Nat.coprime_primes hb hc).mpr hbc)
  have sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
    simpa using sigma_one_apply_prime_pow (i:=1) hp
  rw [Nat.totient_mul h₂, Nat.totient_mul h₁, Nat.totient_prime ha, Nat.totient_prime hb,
    Nat.totient_prime hc, isMultiplicative_sigma.map_mul_of_coprime h₂,
    isMultiplicative_sigma.map_mul_of_coprime h₁, sigma_prime ha, sigma_prime hb, sigma_prime hc]
  push_cast [ha.one_lt.le, hb.one_lt.le, hc.one_lt.le]
  exact ⟨rfl, rfl⟩


private theorem fourth_power_cubic_core (r s a b c δ : ℤ)
    (hr : 23≤r) (hs : 11 ≤ s) (hrs : 2*s<r) (hso : s%2=1)
    (ha : 3≤a) (hab : a+2≤b) (hbc : b≤c) (hao : a%2=1) (hbo : b%2=1)
    (hgap₁ : -12≤δ) (hgap₂ : δ≤12)
    (hprod : a*b*c=r^4*s+δ)
    (hsum : 2*(a+b+c)=(r^2+r+1)*(s+1)+2*r^3)
    (hpair : a*b+a*c+b*c+1=r^3*(r+s-1)+(a+b+c)) : False := by
  let L := a+b+c
  let z := a+b
  let w := a*b
  have hL : 0<L := by dsimp [L]; omega
  have hz : 8≤z := by dsimp [z]; omega
  have hz0 : 0≤z := by omega
  have hw0 : 0≤w := mul_nonneg (by omega : 0≤a) (by omega : 0≤b)
  have hzEven : z%2=0 := by dsimp [z]; omega
  have hwOdd : w%2=1 := by dsimp [w]; rw [Int.mul_emod,hao,hbo]; decide
  have hr2 : 529≤r^2 := by
    have hh := pow_le_pow_left₀ (by decide : (0:ℤ)≤23) hr 2
    norm_num at hh
    exact hh
  change 2*L=(r^2+r+1)*(s+1)+2*r^3 at hsum
  have hLlow : r^3≤L := by
    have h := mul_nonneg (show 0≤r^2+r+1 by nlinarith only [sq_nonneg r,hr]) (show 0 ≤ s+1 by omega)
    nlinarith only [hsum,h]
  have hLhigh : 3*L≤4*r^3 := by
    have h := mul_le_mul_of_nonneg_right (show 2*(s+1)≤r+1 by omega)
      (show 0≤r^2+r+1 by nlinarith only [sq_nonneg r,hr])
    have h₁ := mul_nonneg (show 0≤r-23 by omega) (show 0≤r^2 by positivity)
    have h₂ := mul_nonneg (show 0≤r-23 by omega) (show 0≤r by omega)
    nlinarith only [h,h₁,h₂,hr,hsum]
  have hsl : 4*(s+1)≤L := by
    have h := mul_nonneg (show 0≤r^2+r+1-8 by nlinarith only [sq_nonneg r,hr]) (show 0 ≤ s+1 by omega)
    nlinarith only [hsum,h,show 0≤r^3 by positivity]
  have hVL : r^3*(r+s-1)=(2*r-2)*L-r^4+s+1 := by
    linear_combination -(r-1)*hsum
  have hbound : 4*(r^3*(r+s-1))≤(8*r-7)*L := by
    nlinarith only [hVL,hsl,show 0≤r^4 by positivity]
  have hT : 4*(a*b+a*c+b*c)<(8*r-3)*L := by nlinarith only [hbound,hpair]
  have hzc : L*z≤3*(a*b+a*c+b*c) := by
    have hh := mul_nonneg (show 0≤3*c-L by dsimp [L]; omega) hz0
    dsimp [L,z,w] at hh hw0 ⊢
    nlinarith only [hh,hw0]
  have hzpre : z≤6*r := by
    have h₁ := mul_lt_mul_of_pos_left hT (by decide : (0:ℤ)<3)
    have h₂ := mul_le_mul_of_nonneg_left hzc (by decide : (0:ℤ)≤4)
    have hm : (4*z)*L < (24*r)*L := by nlinarith only [h₁,h₂,hL]
    have hh := lt_of_mul_lt_mul_right hm hL.le
    omega
  have heq : L*(z-1)=r^3*(r+s-1)+z^2-w-1 := by
    dsimp [L,z,w] at hpair ⊢
    linear_combination hpair
  have hzsmall : 3*z≤4*r := by
    have hSq := pow_le_pow_left₀ hz0 hzpre 2
    have h₁ := mul_le_mul_of_nonneg_left hLhigh (show 0≤r by omega)
    have h₂ := mul_le_mul_of_nonneg_left hLlow (show 0≤r by omega)
    have h₃ := mul_le_mul_of_nonneg_right hr2 (sq_nonneg r)
    have hs' : 12*s≤6*r^2 := by nlinarith only [hrs,mul_nonneg (show 0≤r-1 by omega) (show 0≤r by omega)]
    have hErr : 12*(s+z^2)≤r*L := by nlinarith only [hSq,h₂,h₃,hs']
    have hh : L*(3*z)≤L*(4*r) := by nlinarith only [hL,heq,hVL,h₁,hErr,hw0]
    exact le_of_mul_le_mul_left hh hL
  have hzlarge : r+1≤z := by
    have hrvl : (r-1)*L<r^3*(r+s-1) := by
      have hh := mul_pos (show 0<r^3 by positivity) (show 0 < s-1 by omega)
      nlinarith only [hVL,(mul_nonneg (show 0≤r^2+r+1 by positivity) (show 0 ≤ s+1 by omega)),
        hsum, hh,show 0 ≤ s+1 by omega]
    have hw : 4*w≤z^2 := by dsimp [w,z]; nlinarith only [sq_nonneg (a-b)]
    have hzsq := pow_le_pow_left₀ (by decide : (0:ℤ)≤8) hz 2
    have hmul : L*r<L*z := by nlinarith only [heq,hrvl,hw,hzsq,hw0]
    have hh := lt_of_mul_lt_mul_left hmul hL.le
    omega
  let E := w-(2*r-1)*z+2*r^2-2*r+1
  have hLW : L*w=r^4*s+δ+z*w := by dsimp [L,z,w]; linear_combination hprod
  have hE : L*E=(z+2*r-1)*w-(2*r-1)*z^2+(2*r-1)+δ-(r-1)*(s+1) := by
    dsimp [E]
    linear_combination hLW-(2*r-1)*heq-(r-1)*hVL
  have hElo : -4*L<L*E := by
    have hSq := pow_le_pow_left₀ (by positivity : 0≤3*z) hzsmall 2
    have hh := mul_le_mul_of_nonneg_left hSq (show 0≤2*r-1 by omega)
    have h₁ := mul_le_mul_of_nonneg_left (show s+1≤r by omega) (show 0≤r-1 by omega)
    have h₂ := mul_nonneg (show 0≤z+2*r-1 by omega) hw0
    have h₃ := mul_nonneg (show 0≤r-23 by omega) (sq_nonneg r)
    nlinarith only [hh,hE,hLlow,h₁,h₂,h₃,hgap₁,hr2,hr]
  have hEhi : L*E<0 := by
    have hw : 4*w≤z^2 := by dsimp [w,z]; nlinarith only [sq_nonneg (a-b)]
    have hh : z+2*r-1≤2*(2*r-1) := by omega
    have hp := mul_le_mul_of_nonneg_right hh hw0
    have hq := mul_le_mul_of_nonneg_left hw (show 0≤2*r-1 by omega)
    have hSq := pow_le_pow_left₀ (by decide : (0:ℤ)≤8) hz 2
    have hm := mul_le_mul_of_nonneg_left hSq (show 0≤2*r-1 by omega)
    have hn := mul_nonneg (show 0≤r-1 by omega) (show 0 ≤ s+1 by omega)
    nlinarith only [hE,hp,hq,hm,hn,hgap₂,hr]
  have hEpar : E%2=0 := by
    have hm : ((2*r-1)*z)%2=0 := by rw [Int.mul_emod,hzEven]; simp
    dsimp [E]
    omega
  have hEeq : E = -2 := by
    have h₁ : -4 < E := lt_of_mul_lt_mul_left (by linarith : L*(-4)<L*E) hL.le
    have h₂ : E < 0 := lt_of_mul_lt_mul_left (by simpa using hEhi : L*E<L*0) hL.le
    omega
  let H := 2*r-s-2*z-7
  let R := (2*r+2)*z+6*r-2*s-4-δ
  have hfinal : r^2*H+R=0 := by
    have hh : L*E=-2*L := by rw [hEeq]; ring
    dsimp [E] at hEeq
    dsimp [H,R]
    linear_combination hE-hh+hsum+(z+2*r-1)*hEeq
  have hH : H%2=0 := by dsimp [H]; omega
  have hRlo : 2*r^2<R := by
    have hh := mul_le_mul_of_nonneg_left hzlarge (show 0≤2*r+2 by omega)
    dsimp [R]
    nlinarith only [hh,hrs,hgap₂,hr]
  have hRhi : R<4*r^2 := by
    have hh := mul_le_mul_of_nonneg_left hzsmall (show 0≤2*r+2 by omega)
    have hp := mul_nonneg (show 0≤r-23 by omega) (show 0≤r by omega)
    dsimp [R]
    nlinarith only [hh,hp,hs,hgap₁,hr]
  have h₁ : -4<H := by
    apply lt_of_mul_lt_mul_left (a:=r^2) _ (sq_nonneg r)
    nlinarith only [hfinal,hRhi]
  have h₂ : H < -2 := by
    apply lt_of_mul_lt_mul_left (a:=r^2) _ (sq_nonneg r)
    nlinarith only [hfinal,hRlo]
  omega

private theorem no_three_distinct_vs_fourth_power {a b c r s : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hr : r.Prime) (hs : s.Prime)
    (hoa : Odd a) (hob : Odd b) (hos : Odd s)
    (hab : a<b) (hbc : b<c) (hrs : r ≠ s) (hs11 : 11 ≤ s) (hrlarge : 2*s<r)
    (hg : a*b*c+12=r^4*s ∨ r^4*s+12=a*b*c)
    (hphi : (a*b*c).totient+r^4*s=(r^4*s).totient+a*b*c)
    (hsigma : σ 1 (a*b*c)+r^4*s=σ 1 (r^4*s)+a*b*c) : False := by
  have hcop := ((Nat.coprime_primes hr hs).mpr hrs).pow_left 4
  have hsm : σ 1 (r^4*s)=(r^4+r^3+r^2+r+1)*(s+1) := by
    have hs' : σ 1 s=s+1 := by simpa using sigma_one_apply_prime_pow (i:=1) hs
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,hs',sigma_one_apply_prime_pow hr]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,zero_add]
    ring
  have htm : (r^4*s).totient=r^3*(r-1)*(s-1) := by
    rw [Nat.totient_mul hcop,Nat.totient_prime_pow_succ hr 3,Nat.totient_prime hs]
  obtain ⟨ht,hs'⟩ := triple_formulas ha hb hc hab.ne (hab.trans hbc).ne hbc.ne
  have hphi' : ((a*b*c).totient:ℚ)+(r:ℚ)^4*s=((r^4*s).totient:ℚ)+(a:ℚ)*b*c := by exact_mod_cast hphi
  have hsig' : (σ 1 (a*b*c):ℚ)+(r:ℚ)^4*s=(σ 1 (r^4*s):ℚ)+(a:ℚ)*b*c := by exact_mod_cast hsigma
  rw [ht,htm] at hphi'
  rw [hs',hsm] at hsig'
  push_cast [hr.one_lt.le,hs.one_lt.le] at hphi' hsig'
  have hsumQ : 2*((a:ℚ)+b+c)=((r:ℚ)^2+r+1)*((s:ℚ)+1)+2*(r:ℚ)^3 := by linear_combination hphi'+hsig'
  have hpairQ : (a:ℚ)*b+(a:ℚ)*c+(b:ℚ)*c+1=(r:ℚ)^3*((r:ℚ)+s-1)+((a:ℚ)+b+c) := by
    linear_combination -hphi'
  have hsumZ : 2*((a:ℤ)+b+c)=((r:ℤ)^2+r+1)*((s:ℤ)+1)+2*(r:ℤ)^3 := by exact_mod_cast hsumQ
  have hpairZ : (a:ℤ)*b+(a:ℤ)*c+(b:ℤ)*c+1=(r:ℤ)^3*((r:ℤ)+s-1)+((a:ℤ)+b+c) := by exact_mod_cast hpairQ
  have hab' : (a:ℤ)+2 ≤ b := by have := Nat.odd_iff.mp hoa; have := Nat.odd_iff.mp hob; omega
  have hh (δ : ℤ) (hl : -12≤δ) (hu : δ≤12) (hh : (a:ℤ)*b*c=(r:ℤ)^4*s+δ) : False :=
    fourth_power_cubic_core r s a b c δ (by omega) (by exact_mod_cast hs11) (by exact_mod_cast hrlarge)
      (by have := Nat.odd_iff.mp hos; omega) (by exact_mod_cast odd_prime_ge_three ha hoa)
      hab' (by exact_mod_cast hbc.le) (by have := Nat.odd_iff.mp hoa; omega)
      (by have := Nat.odd_iff.mp hob; omega) hl hu hh hsumZ hpairZ
  rcases hg with h | h
  · have htZ : (a:ℤ)*b*c+12=(r:ℤ)^4*s := by exact_mod_cast h
    exact hh (-12) (by decide) (by decide) (by linear_combination htZ)
  · have htZ : (r:ℤ)^4*s+12=(a:ℤ)*b*c := by exact_mod_cast h
    exact hh 12 (by decide) (by decide) htZ.symm

/-- The squarefree triple branch with the remaining fourth-power partner. -/
theorem no_squarefree_three_vs_fourth_power {n r s : ℕ} (hn : n.primeFactorsList.length=3)
    (hns : Squarefree n) (hno : Odd n) (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (hso : Odd s) (hs11 : 11 ≤ s) (hrlarge : 2*s<r)
    (hg : n+12=r^4*s ∨ r^4*s+12=n)
    (hphi : n.totient+r^4*s=(r^4*s).totient+n)
    (hsigma : σ 1 n+r^4*s=σ 1 (r^4*s)+n) : False := by
  have hn0 := hns.ne_zero
  obtain ⟨a,b,c,hlist⟩ := List.length_eq_three.mp hn
  have hsize : n=a*b*c := by simpa [hlist,mul_assoc] using (Nat.prod_primeFactorsList hn0).symm
  have ha := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=a) (by simp [hlist])
  have hb := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=b) (by simp [hlist])
  have hc := Nat.prime_of_mem_primeFactorsList (n:=n) (p:=c) (by simp [hlist])
  have hnodup := hns.nodup_primeFactorsList
  rw [hlist] at hnodup
  have hab : a ≠ b := by have := (List.nodup_cons.mp hnodup).1; simp at this; tauto
  have hbc : b ≠ c := by have := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1; simpa using this
  have hsrt := (Nat.primeFactorsList_sorted n).pairwise
  rw [hlist] at hsrt
  have hab' : a < b := lt_of_le_of_ne ((List.pairwise_cons.mp hsrt).1 _ (by simp)) hab
  have hbc' : b < c := lt_of_le_of_ne ((List.pairwise_cons.mp (List.pairwise_cons.mp hsrt).2).1 _ (by simp)) hbc
  have ⟨⟨hoa,hob⟩,_⟩ := Nat.odd_mul.mp (hsize ▸ hno) |>.imp Nat.odd_mul.mp id
  rw [hsize] at hg hphi hsigma
  exact no_three_distinct_vs_fourth_power ha hb hc hr hs hoa hob hso hab' hbc' hrs hs11 hrlarge hg hphi hsigma

/-- Exact statement of the H2.R1.H2 desk problem, with the inherited definition unfolded. -/
theorem fourth_power_desk_solution :
    ∀ n m : ℕ, n.primeFactorsList.length = 3 → m.primeFactorsList.length = 5 →
    Odd n → Squarefree n → m + 12 = n →
    n.totient + m = m.totient + n → σ 1 n + m = σ 1 m + n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p % 4 = 3 ∧ q % 8 = 3 ∧ 11 ≤ q ∧ 2*q < p ∧ p % 3 ≠ q % 3 ∧ p^2 < q^3 ∧
      (p % 5 = 2 ∨ p % 5 = 3) ∧ q % 5 = 2 ∧ m = p^4*q) → False := by
  intro n m hn _ ho hsq hg hphi hsig hshape
  obtain ⟨p,q,hp,hq,hpq,_,hoq,hq11,hpq2,_,_,_,_,rfl⟩ := hshape
  exact no_squarefree_three_vs_fourth_power hn hsq ho hp hq hpq
    (Nat.odd_iff.mpr (by omega)) hq11 hpq2 (.inr hg) hphi hsig

end A056777FourthPower

theorem OMA.solution : OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R2_H2_R1.H2 :=
  A056777FourthPower.fourth_power_desk_solution
