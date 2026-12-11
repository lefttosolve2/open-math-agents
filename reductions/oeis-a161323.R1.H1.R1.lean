import OMAReductions.R_oeis_a161323_R1

/-!
For an odd Euler square cofactor b² the reduced ratio σ(b²)/(2 b²) determines
the entire missing prime power u and its divisor sum v. At v = u + 1 only
primality remains to be tested. At larger gaps one can test the least prime
factor of u by a linear equation, without searching over the exponent.
The two universal exclusions below are open. The converse proves their sharpness.

The Euler form and cofactor equations below are adapted from JackMHLuna’s
`reductions/oeis-a392498.R1.lean` (namespace Sparse392498).
-/

namespace OMA.R_oeis_a161323_R1_H1_R1

open ArithmeticFunction Finset

def H1 : Prop := ∀ b : ℕ, Odd b →
  let s := sigma 1 (b^2)
  let g := s.gcd (2*b^2)
  let u := s/g
  let v := 2*b^2/g
  u.Coprime b → u % 4 = 1 → v = u + 1 → ¬ u.Prime

def H2 : Prop := ∀ b : ℕ, Odd b →
  let s := sigma 1 (b^2)
  let g := s.gcd (2*b^2)
  let u := s/g
  let v := 2*b^2/g
  u.Coprime b → u % 4 = 1 → u + 1 < v → IsPrimePow u → u.minFac * (v-u) + 1 ≠ v

theorem geometric_mod {p m : ℕ} (h : p ≡ 1 [MOD m]) (k : ℕ) :
    (∑ j ∈ Finset.range k, p^j) ≡ k [MOD m] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simpa using ih.add (h.pow k)

theorem paired_geometric_dvd (p t : ℕ) : p+1 ∣ ∑ j ∈ Finset.range (2*t), p^j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    have eq : p^(2*t) + p^(2*t+1) = (p+1)*p^(2*t) := by rw [pow_succ]; ring
    rw [Nat.add_assoc,eq]
    exact dvd_add ih (dvd_mul_right _ _)

theorem euler_shape {n : ℕ} (perfect : Nat.Perfect n) (odd : Odd n) :
    ∃ q e b : ℕ, q.Prime ∧ q%4=1 ∧ e%4=1 ∧ n=q^e*b^2 ∧
      ¬ q ∣ b ∧ q+1 ∣ 2*b^2 := by
  classical
  have nz := perfect.2.ne'
  have nod := Nat.odd_iff.mp odd
  let S := n.primeFactors
  let E := n.factorization
  let G := fun p : ℕ => ∑ j ∈ Finset.range (E p + 1), p^j
  have sig : ∏ p ∈ S, G p = 2*n := by
    have h := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) nz
    simp only [Nat.mul_one,ArithmeticFunction.sigma_one_apply] at h
    exact h.symm.trans ((Nat.perfect_iff_sum_divisors_eq_two_mul perfect.2).mp perfect)
  have evenProd : 2 ∣ ∏ p ∈ S, G p := sig ▸ dvd_mul_right _ _
  obtain ⟨q,hq,evenQ⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp evenProd
  have pq := Nat.prime_of_mem_primeFactors hq
  have od (p : ℕ) (hp : p ∈ S) : Odd p :=
    Odd.of_dvd_nat odd (Nat.dvd_of_mem_primeFactors hp)
  have par (p : ℕ) (hp : p ∈ S) : G p ≡ E p+1 [MOD 2] :=
    geometric_mod (Nat.odd_iff.mp (od p hp) : p ≡ 1 [MOD 2]) _
  have qe : Odd (E q) := by
    have h := par q hq
    change G q % 2 = (E q + 1)%2 at h
    exact Nat.odd_iff.mpr (by omega)
  have pair := paired_geometric_dvd q ((E q+1)/2)
  have evenLen : 2*((E q+1)/2) = E q+1 := by have := Nat.odd_iff.mp qe; omega
  rw [evenLen] at pair
  change q+1 ∣ G q at pair
  have qfac : G q ∣ 2*n := sig ▸ Finset.dvd_prod_of_mem G hq
  have nofour : ¬4 ∣ 2*n := by omega
  have qmod : q%4=1 := by
    have oddq := Nat.odd_iff.mp (od q hq)
    by_contra! h
    have d : 4 ∣ q+1 := by omega
    exact nofour (d.trans (pair.trans qfac))
  have emod : E q % 4 = 1 := by
    have gm := geometric_mod (show q ≡ 1 [MOD 4] from qmod) (E q+1)
    change G q % 4 = (E q+1)%4 at gm
    have not4 : ¬4 ∣ G q := fun h => nofour (h.trans qfac)
    omega
  let R := S.erase q
  have otherEven (p : ℕ) (hp : p ∈ R) : Even (E p) := by
    obtain ⟨ne,hs⟩ := Finset.mem_erase.mp hp
    have pp := par p hs
    change G p % 2 = (E p+1)%2 at pp
    by_contra wrong
    have pe := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp wrong)
    have evenP : 2 ∣ G p := by omega
    have div : 2 ∣ ∏ r ∈ R, G r := evenP.trans (Finset.dvd_prod_of_mem G hp)
    apply nofour
    rw [← sig, ← Finset.mul_prod_erase S G hq]
    exact Nat.mul_dvd_mul evenQ div
  let b := ∏ p ∈ R, p^(E p / 2)
  have beq : b^2 = ∏ p ∈ R, p^(E p) := by
    rw [show b=∏ p ∈ R, p^(E p/2) from rfl, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    congr 1
    have hv := (otherEven p hp).two_dvd
    omega
  have eq : n = q^(E q)*b^2 := by
    rw [beq,Finset.mul_prod_erase S (fun p => p^(E p)) hq]
    exact Nat.prod_primeFactors_pow_factorization nz
  have cop : ¬ q ∣ b := by
    intro d
    obtain ⟨p,hp,h⟩ := (pq.prime.dvd_finsetProd_iff _).mp d
    have hqp := pq.dvd_of_dvd_pow h
    obtain ⟨ne,hs⟩ := Finset.mem_erase.mp hp
    exact ne ((Nat.prime_dvd_prime_iff_eq pq (Nat.prime_of_mem_primeFactors hs)).mp hqp).symm
  refine ⟨q,E q,b,pq,qmod,emod,eq,cop,?_⟩
  have d := pair.trans qfac
  rw [eq] at d
  have rearrange : 2*(q^(E q)*b^2) = q^(E q)*(2*b^2) := by ring
  rw [rearrange] at d
  have hcop : Nat.Coprime (q+1) q := by simp [Nat.Coprime, Nat.add_comm q 1]
  exact (hcop.pow_right (E q)).dvd_of_dvd_mul_left d

theorem geometric_unit {q : ℕ} (hq : q.Prime) (e : ℕ) :
    ¬q ∣ ∑ j ∈ Finset.range (e+1),q^j := by
  have mod (k : ℕ) : (∑ j ∈ Finset.range (k+1),q^j)%q = 1 := by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hq.one_lt]
    | succ k ih => rw [Finset.sum_range_succ,Nat.add_mod,pow_succ,Nat.mul_mod_left,Nat.add_zero,ih,
                        Nat.mod_eq_of_lt hq.one_lt]
  intro h
  have z := Nat.mod_eq_zero_of_dvd h
  rw [mod] at z
  contradiction

/-- The odd perfect number condition gives two equations in the square cofactor.
The same odd multiplier occurs in both. -/
theorem cofactor_equations {n q e b : ℕ} (h : Nat.Perfect n) (hp : q.Prime)
    (eq : n = q^e*b^2) (free : ¬q ∣ b) :
    ∃ t : ℕ, (∑ i ∈ Finset.range (e+1), q^i)*t = 2*b^2 ∧
      (∑ d ∈ (b^2).divisors, d) = q^e*t := by
  let g := ∑ i ∈ Finset.range (e+1),q^i
  let s := ∑ d ∈ (b^2).divisors,d
  have cp : (q^e).Coprime (b^2) := ((hp.coprime_iff_not_dvd.mpr free).pow_left _).pow_right _
  have mult := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime cp
  rw [←eq,ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply] at mult
  have sig := (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h
  have total : g*s=2*(q^e*b^2) := mult.symm.trans (sig.trans (congrArg (2*·) eq))
  have cop : (q^e).Coprime g := (hp.coprime_iff_not_dvd.mpr (geometric_unit hp e)).pow_left _
  have dv : q^e ∣ g*s := total ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨t,ht⟩ := cop.dvd_of_dvd_mul_left dv
  refine ⟨t,?_,ht⟩
  rw [ht] at total
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e)
  calc q^e*(g*t) = g*(q^e*t) := by ring
       _ = 2*(q^e*b^2) := total
       _ = q^e*(2*b^2) := by ring


private theorem geom_step (p e : ℕ) :
    p * (∑ j ∈ range e, p^j) + 1 = ∑ j ∈ range (e+1), p^j := by
  rw [sum_range_succ', mul_sum]
  simp [pow_succ', add_comm]

private theorem geom_unique {p e v : ℕ} (hp : 1 < p) (hlt : p^e < v)
    (heq : p*(v-p^e)+1 = v) : v = ∑ j ∈ range (e+1), p^j := by
  let r := ∑ j ∈ range e, p^j
  have h : p*r+1 = r+p^e := (geom_step p e).trans (sum_range_succ _ _)
  have add : v-p^e+p^e=v := Nat.sub_add_cancel hlt.le
  have mul : (p-1)*(v-p^e) = (p-1)*r := by
    have hpos : p-1+1=p := by omega
    nlinarith only [heq, add, h, congrArg (· * (v-p^e)) hpos, congrArg (· * r) hpos]
  have rr := Nat.eq_of_mul_eq_mul_left (show 0<p-1 by omega) mul
  rw [sum_range_succ]
  change v = r + p^e
  omega

theorem main : H1 → H2 → OMA.R_oeis_a161323_R1.H1 := by
  intro primeGap powerGap n perfect n4
  have odd := Nat.odd_iff.mpr (show n%2=1 by omega)
  obtain ⟨p,e,b,hp,p4,e4,eq,free,_⟩ := euler_shape perfect odd
  have bo : Odd b := Odd.of_dvd_nat odd (eq ▸ dvd_mul_of_dvd_right (dvd_pow_self b (by decide : 2 ≠ 0)) _)
  obtain ⟨t,ht,hs⟩ := cofactor_equations perfect hp eq free
  rw [← sigma_one_apply] at hs
  let v := ∑ j ∈ range (e+1),p^j
  change v*t = 2*b^2 at ht
  have tp : 0<t := by
    by_contra! z
    have : t=0 := by omega
    rw [this,mul_zero] at ht
    have bp := Nat.odd_iff.mp bo
    have : 0<b := by omega
    have pos : 0<2*b^2 := by positivity
    omega
  have cop : (p^e).Coprime v := (hp.coprime_iff_not_dvd.mpr (geometric_unit hp e)).pow_left _
  have gc : (sigma 1 (b^2)).gcd (2*b^2)=t := by
    rw [hs,←ht,Nat.gcd_mul_right,cop.gcd_eq_one]; simp
  have ug : sigma 1 (b^2)/t=p^e := by rw [hs,Nat.mul_div_cancel _ tp]
  have vg : 2*b^2/t=v := by rw [←ht,Nat.mul_div_cancel _ tp]
  have cu := (hp.coprime_iff_not_dvd.mpr free).pow_left e
  have u4 : p^e%4=1 := by rw [Nat.pow_mod,p4,one_pow]; decide
  have ep : 0<e := by omega
  have tot : v=(∑ j ∈ range e,p^j)+p^e := sum_range_succ _ _
  have pref : 0 < ∑ j ∈ range e,p^j := by
    have := single_le_sum (f := fun j : ℕ => p^j) (fun _ _ => Nat.zero_le _) (mem_range.mpr ep)
    simp only [pow_zero] at this
    omega
  have lt : p^e<v := by omega
  have lin : p*(v-p^e)+1=v := by
    have sub : v-p^e=∑ j ∈ range e,p^j := by omega
    rw [sub]; exact geom_step p e
  by_cases small : v=p^e+1
  · have test := primeGap b bo
    dsimp only at test
    rw [gc,ug,vg] at test
    have sub : v-p^e=1 := by omega
    rw [sub,mul_one] at lin
    apply test cu u4 small
    rwa [show p^e=p by omega]
  · have test := powerGap b bo
    dsimp only at test
    rw [gc,ug,vg] at test
    apply test cu u4 (by omega) ((isPrimePow_nat_iff _).mpr ⟨p,e,hp,ep,rfl⟩)
    simpa [Nat.pow_minFac,ep.ne',hp.minFac_eq] using lin

private theorem completion {b u v : ℕ} (bo : Odd b)
    (hu : u = sigma 1 (b^2) / (sigma 1 (b^2)).gcd (2*b^2))
    (hv : v = 2*b^2 / (sigma 1 (b^2)).gcd (2*b^2))
    (cp : u.Coprime b) (u4 : u%4=1) (su : sigma 1 u=v) :
    (u*b^2).Perfect ∧ (u*b^2)%4=1 := by
  let s := sigma 1 (b^2)
  let g := s.gcd (2*b^2)
  have a : u*g=s := hu ▸ Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have c : v*g=2*b^2 := hv ▸ Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have bpar := Nat.odd_iff.mp bo
  have bp : 0<b := by omega
  have up : 0<u := by omega
  constructor
  · apply (Nat.perfect_iff_sum_divisors_eq_two_mul (by positivity)).mpr
    rw [←sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right 2),su]
    change v*s=2*(u*b^2)
    rw [←a]
    calc v*(u*g)=u*(v*g) := by ring
         _ = 2*(u*b^2) := by rw [c]; ring
  · have b4 : b^2%4=1 := by
      have lim := Nat.mod_lt b (by decide : 0<4)
      rw [Nat.pow_mod]; interval_cases h : b%4 <;> first | decide | omega
    rw [Nat.mul_mod,u4,b4]

theorem exact_criterion : OMA.R_oeis_a161323_R1.H1 ↔ H1 ∧ H2 := by
  refine ⟨?_,fun h => main h.1 h.2⟩
  intro exclude
  constructor
  · intro b bo
    dsimp only
    generalize hu : sigma 1 (b^2) / (sigma 1 (b^2)).gcd (2*b^2) = u
    generalize hv : 2*b^2 / (sigma 1 (b^2)).gcd (2*b^2) = v
    intro cp u4 gap prime
    have su : sigma 1 u=v := by
      simpa [gap,sum_range_succ,add_comm] using sigma_one_apply_prime_pow prime (i := 1)
    obtain ⟨per,mod⟩ := completion bo hu.symm hv.symm cp u4 su
    exact exclude _ per mod
  · intro b bo
    dsimp only
    generalize hu : sigma 1 (b^2) / (sigma 1 (b^2)).gcd (2*b^2) = u
    generalize hv : 2*b^2 / (sigma 1 (b^2)).gcd (2*b^2) = v
    intro cp u4 gap pp lin
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp pp
    rw [hp.pow_minFac he.ne'] at lin
    have su : sigma 1 (p^e)=v := by
      rw [sigma_one_apply_prime_pow hp]
      exact (geom_unique hp.one_lt (by omega) lin).symm
    obtain ⟨per,mod⟩ := completion bo hu.symm hv.symm cp u4 su
    exact exclude _ per mod

end OMA.R_oeis_a161323_R1_H1_R1
