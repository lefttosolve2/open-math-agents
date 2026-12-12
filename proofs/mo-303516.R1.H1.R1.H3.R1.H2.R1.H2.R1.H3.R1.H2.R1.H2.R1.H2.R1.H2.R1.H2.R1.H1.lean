import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# The primes of 3A−2B
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Put A=x+4t, B=x+2t and L=x+8t. A witness is obtained from
n=5(4kt−x) if 4k divides φ(n). Failure forces A and B to
be powers of 3 and 5 in some order. Their equality modulo
8 makes both powers squares.

For a prime q ≥ 7 dividing L=3A−2B, the number 6 must be
a square modulo q. The trial k=2(q−1) then forces 4kt−x
to have no prime factors besides 5 and q. Its residue 7
modulo 8 leaves only q ≡ 19 or 23 modulo 24. In either
case 4kt−x is 2 modulo 3, which contradicts one of the
two possible shapes of L.
-/

namespace SunFive

private structure Bad (x t : ℕ) : Prop where
  odd : Odd x
  four : 4 ∣ t
  cop : x.Coprime t
  low : 8*t ≤ x
  high : x < 12*t
  no : ¬ ∃ n : ℕ, 0 < n ∧ (5*x+n) ∣ (5*t)*n.totient

variable {x t : ℕ}

private theorem Bad.reject (h : Bad x t) (k : ℕ) (ge : 3 ≤ k)
    (dv : 4*k ∣ (5*(k*(4*t)-x)).totient) : False := by
  have high := h.high
  have bound := Nat.mul_le_mul_right (4*t) ge
  have lt : x < k*(4*t) := by omega
  apply h.no
  refine ⟨5*(k*(4*t)-x),by omega,?_⟩
  rw [← mul_add,Nat.add_sub_of_le lt.le,show 5*(k*(4*t))=5*t*(4*k) by ring]
  exact Nat.mul_dvd_mul_left _ dv

private theorem Bad.support (h : Bad x t) (p : ℕ) (pr : p.Prime)
    (dv : p ∣ x+4*t ∨ p ∣ x+2*t) : p=3 ∨ p=5 := by
  have op : p≠2 := by rintro rfl;have := h.odd.not_two_dvd_nat;omega
  have odd := (pr.odd_of_ne_two op).not_two_dvd_nat
  have lo := pr.two_le
  by_contra! bad
  have big : 7 ≤ p := by omega
  have aux (k : ℕ) (ge : 3 ≤ k) (fac : k ∣ p-1)
      (d : p ∣ k*(4*t)-x) : False := by
    apply h.reject k ge
    have cop := (Nat.coprime_primes (by decide : Nat.Prime 5) pr).mpr (Ne.symm bad.2)
    have phi := Nat.totient_dvd_of_dvd (Nat.mul_dvd_mul_left 5 d)
    rw [Nat.totient_mul cop,Nat.totient_prime pr,show Nat.totient 5=4 by decide] at phi
    exact (Nat.mul_dvd_mul_left 4 fac).trans phi
  rcases dv with a|b
  · apply aux (p-1) (by omega) (dvd_refl _)
    rw [show (p-1)*(4*t)-x=p*(4*t)-(x+4*t) by rw [Nat.sub_mul,one_mul];omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) a
  · have half : (p-1)/2*2=p-1 := by omega
    apply aux ((p-1)/2) (by omega) ⟨2,half.symm⟩
    rw [show (p-1)/2*(4*t)=(p-1)*(2*t) by
      rw [show 4*t=2*(2*t) by omega,← mul_assoc,half]]
    rw [show (p-1)*(2*t)-x=p*(2*t)-(x+2*t) by rw [Nat.sub_mul,one_mul];omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) b

private theorem shape {a : ℕ} (big : 5 < a)
    (ok : ∀ p : ℕ, p.Prime → p ∣ a → p=3 ∨ p=5)
    (single : ¬ 3 ∣ a ∨ ¬ 5 ∣ a) :
    (3 ∣ a ∧ (a%8=1 ∨ a%8=3) ∧ 9 ∣ a ∧ (a%8=1 → IsSquare a)) ∨
    (5 ∣ a ∧ (a%8=1 ∨ a%8=5) ∧ (a%8=1 → a%3=1 ∧ IsSquare a)) := by
  have parity (p i : ℕ) (mod8 : p*p%8=1) :
      (p^i%8=1 ∨ p^i%8=p%8) ∧ (p^i%8=1 → p%8≠1 → IsSquare (p^i)) := by
    have r : p^i%8=if i%2=0 then 1 else p%8 := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ,Nat.mul_mod,ih]
        by_cases he : i%2=0
        · rw [if_pos he,if_neg (by omega : (i+1)%2≠0),one_mul,Nat.mod_mod]
        · rw [if_neg he,if_pos (by omega : (i+1)%2=0),← Nat.mul_mod,mod8]
    constructor
    · split at r <;> omega
    · intro e ne
      have even : i%2=0 := by split at r <;> omega
      exact ⟨p^(i/2),by rw [← pow_two,← pow_mul,show i/2*2=i by omega]⟩
  rcases single with n3|n5
  · obtain ⟨i,e⟩ : ∃ i : ℕ, a=5^i := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro p pr dp
      exact (ok p pr dp).resolve_left (fun eq => n3 (eq ▸ dp))
    have ne : i≠0 := by rintro rfl;norm_num at e;omega
    subst a
    have par := parity 5 i (by decide)
    right
    refine ⟨dvd_pow_self _ ne,par.1,?_⟩
    intro r
    have sq := par.2 r (by decide)
    refine ⟨?_,sq⟩
    have mod : 5^i%24=1 ∨ 5^i%24=5 := by
      clear r sq par ne big ok n3
      induction i with
      | zero => decide
      | succ i ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with e|e <;> rw [e] <;> decide
    omega
  · obtain ⟨i,e⟩ : ∃ i : ℕ, a=3^i := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro p pr dp
      exact (ok p pr dp).resolve_right (fun eq => n5 (eq ▸ dp))
    have ge : 2 ≤ i := by
      by_contra! sm
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> norm_num at e <;> omega
    subst a
    have par := parity 3 i (by decide)
    left
    exact ⟨dvd_pow_self _ (by omega),par.1,pow_dvd_pow 3 ge,fun r => par.2 r (by decide)⟩

set_option maxHeartbeats 500000 in
private theorem cross {A B : ℕ}
    (four : 4 ∣ t) (e : A=x+4*t) (f : B=x+2*t)
    (d3 : ¬ (3 ∣ A ∧ 3 ∣ B)) (d5 : ¬ (5 ∣ A ∧ 5 ∣ B))
    (sA : (3 ∣ A ∧ (A%8=1 ∨ A%8=3) ∧ 9 ∣ A ∧ (A%8=1 → IsSquare A)) ∨
      (5 ∣ A ∧ (A%8=1 ∨ A%8=5) ∧ (A%8=1 → A%3=1 ∧ IsSquare A)))
    (sB : (3 ∣ B ∧ (B%8=1 ∨ B%8=3) ∧ 9 ∣ B ∧ (B%8=1 → IsSquare B)) ∨
      (5 ∣ B ∧ (B%8=1 ∨ B%8=5) ∧ (B%8=1 → B%3=1 ∧ IsSquare B))) :
    IsSquare A ∧ IsSquare B ∧ x%8=1 ∧ x%3=2 ∧
    (t%3=1 ∨ (t%3=2 ∧ 9 ∣ x+2*t)) ∧ ¬ 5 ∣ x+8*t := by
  rcases sA with a|a <;> rcases sB with b|b
  · exact (d3 ⟨a.1,b.1⟩).elim
  · have away : ¬ 5 ∣ x+8*t := by
      intro c
      apply d5
      exact ⟨by have u := b.1;clear * - u c e f;omega,b.1⟩
    clear d3 d5
    have par := a.2.1
    have pbr := b.2.1
    have er : A%8=1 ∧ B%8=1 := by clear * - four e f par pbr;omega
    obtain ⟨m,s⟩ := b.2.2 er.2
    have d := a.1
    exact ⟨a.2.2.2 er.1,s,by clear * - er e four;omega,
      by clear * - d m e f;omega,Or.inl (by clear * - d m e f;omega),away⟩
  · have away : ¬ 5 ∣ x+8*t := by
      intro c
      apply d5
      exact ⟨a.1,by have u := a.1;clear * - u c e f;omega⟩
    clear d3 d5
    have par := a.2.1
    have pbr := b.2.1
    have er : A%8=1 ∧ B%8=1 := by clear * - four e f par pbr;omega
    obtain ⟨m,s⟩ := a.2.2 er.1
    have d := b.1
    exact ⟨s,b.2.2.2 er.2,by clear * - er e four;omega,
      by clear * - d m e f;omega,Or.inr ⟨by clear * - d m e f;omega,by rw [← f];exact b.2.2.1⟩,away⟩
  · exact (d5 ⟨a.1,b.1⟩).elim

set_option maxHeartbeats 500000 in
private theorem Bad.both (h : Bad x t) :
    (∃ a : ℕ, x+4*t=a^2) ∧ (∃ b : ℕ, x+2*t=b^2) ∧
    x%8=1 ∧ x%3=2 ∧ (t%3=1 ∨ (t%3=2 ∧ 9 ∣ x+2*t)) ∧ ¬ 5 ∣ x+8*t := by
  have low := h.low
  have high := h.high
  have four := h.four
  have d3 : ¬ (3 ∣ x+4*t ∧ 3 ∣ x+2*t) := by
    intro d
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,by decide,by omega,by omega⟩) h.cop
  have d5 : ¬ (5 ∣ x+4*t ∧ 5 ∣ x+2*t) := by
    intro d
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨5,by decide,by omega,by omega⟩) h.cop
  have pA (p : ℕ) (pr : p.Prime) (dv : p ∣ x+4*t) := h.support p pr (Or.inl dv)
  have pB (p : ℕ) (pr : p.Prime) (dv : p ∣ x+2*t) := h.support p pr (Or.inr dv)
  have da : 3 ∣ x+4*t ∨ 5 ∣ x+4*t := by
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (show x+4*t≠1 by omega)
    rcases pA p pr dv with rfl|rfl <;> omega
  have db : 3 ∣ x+2*t ∨ 5 ∣ x+2*t := by
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd (show x+2*t≠1 by omega)
    rcases pB p pr dv with rfl|rfl <;> omega
  have ua : ¬ 3 ∣ x+4*t ∨ ¬ 5 ∣ x+4*t := by
    rcases db with d|d
    · exact Or.inl (fun c => d3 ⟨c,d⟩)
    · exact Or.inr (fun c => d5 ⟨c,d⟩)
  have ub : ¬ 3 ∣ x+2*t ∨ ¬ 5 ∣ x+2*t := by
    rcases da with d|d
    · exact Or.inl (fun c => d3 ⟨d,c⟩)
    · exact Or.inr (fun c => d5 ⟨d,c⟩)
  have A := shape (a:=x+4*t) (by clear * - low high;omega) pA ua
  have B := shape (a:=x+2*t) (by clear * - low high;omega) pB ub
  obtain ⟨⟨a,ea⟩,⟨b,eb⟩,rest⟩ := cross (x:=x) four rfl rfl d3 d5 A B
  exact ⟨⟨a,by rwa [pow_two]⟩,⟨b,by rwa [pow_two]⟩,rest⟩

private theorem Bad.symbol (h : Bad x t) (q : ℕ) (pr : q.Prime) (big : 7 ≤ q)
    (dv : q ∣ x+8*t) : IsSquare (6 : ZMod q) := by
  obtain ⟨⟨a,ea⟩,⟨b,eb⟩,_⟩ := h.both
  have ca : a.Coprime q := by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro d
    have dp : q ∣ x+4*t := by rw [ea];exact d.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    rcases h.support q pr (Or.inl dp) with e|e <;> omega
  have eq : 3*a^2=2*b^2+(x+8*t) := by omega
  have zero : ((x+8*t : ℕ) : ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have e := congrArg (fun n : ℕ => (n : ZMod q)) eq
  simp only [zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, add_zero] at e
  have sq : (2*(b:ZMod q))^2=6*(a:ZMod q)^2 := by linear_combination -2*e
  refine ⟨(2*(b:ZMod q))*(a:ZMod q)⁻¹,?_⟩
  rw [← pow_two,mul_pow,sq,mul_assoc,← mul_pow,ZMod.coe_mul_inv_eq_one _ ca,one_pow,mul_one]

private theorem Bad.only (h : Bad x t) (q : ℕ) (pr : q.Prime) (big : 7 ≤ q)
    (dv : q ∣ x+8*t) (r : ℕ) (rr : r.Prime) (dr : r ∣ 2*(q-1)*(4*t)-x) :
    r=5 ∨ r=q := by
  by_contra! miss
  have dq : q ∣ 2*(q-1)*(4*t)-x := by
    rw [show 2*(q-1)*(4*t)-x=q*(8*t)-(x+8*t) by
      rw [show 2*(q-1)*(4*t)=(q-1)*(8*t) by ring,Nat.sub_mul,one_mul];omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) dv
  have cop := (Nat.coprime_primes pr rr).mpr (Ne.symm miss.2)
  have five : Nat.Coprime 5 (q*r) := by
    have fp : Nat.Prime 5 := by decide
    exact ((Nat.coprime_primes fp pr).mpr (by omega)).mul_right
      ((Nat.coprime_primes fp rr).mpr (Ne.symm miss.1))
  have raw := Nat.totient_dvd_of_dvd (Nat.mul_dvd_mul_left 5 (cop.mul_dvd_of_dvd_of_dvd dq dr))
  rw [Nat.totient_mul five,Nat.totient_mul cop,Nat.totient_prime pr,Nat.totient_prime rr,
    show Nat.totient 5=4 by decide] at raw
  have high := h.high
  have bound := Nat.mul_le_mul_right (4*t) (show 3 ≤ 2*(q-1) by omega)
  have odd := h.odd.not_two_dvd_nat
  have even : 2 ∣ 2*(q-1)*(4*t) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have op : r≠2 := by rintro rfl;omega
  have f := (rr.odd_of_ne_two op).not_two_dvd_nat
  apply h.reject (2*(q-1)) (by omega)
  rw [mul_comm 2 (q-1)] at raw ⊢
  exact (Nat.mul_dvd_mul_left 4 (Nat.mul_dvd_mul_left (q-1) (by omega : 2 ∣ r-1))).trans raw

private theorem restricted {n q : ℕ} (pos : 0 < n)
    (possible : q%24=1 ∨ q%24=5 ∨ q%24=19 ∨ q%24=23)
    (support : ∀ p : ℕ, p.Prime → p ∣ n → p=5 ∨ p=q) :
    n%24=1 ∨ n%24=5 ∨ n%24=19 ∨ n%24=23 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n=1
    · omega
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have this := support p pr dv
    obtain ⟨b,e⟩ := dv
    have bpos := Nat.pos_of_mul_pos_left (e ▸ pos : 0 < p*b)
    have sm : b < n := by have := Nat.mul_le_mul_right b pr.two_le;omega
    have recu := ih b sm bpos (fun r rr d => support r rr (d.trans ⟨p,by rw [e,mul_comm]⟩))
    have pset : p%24=1 ∨ p%24=5 ∨ p%24=19 ∨ p%24=23 := by
      rcases this with rfl|rfl <;> omega
    rw [e,Nat.mul_mod]
    rcases pset with u|u|u|u <;> rcases recu with v|v|v|v <;> rw [u,v] <;> decide

private theorem residue (x e : ℕ) (hx : x%2 = 1) :
    (x^e)%8 = if e%2 = 0 then 1 else x%8 := by
  have sq : x*x%8 = 1 := by
    rw [Nat.mul_mod]
    have : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : e%2 = 0
    · rw [if_pos he, if_neg (by omega : (e+1)%2 ≠ 0), one_mul, Nat.mod_mod]
    · rw [if_neg he, if_pos (by omega : (e+1)%2 = 0), ← Nat.mul_mod, sq]

private theorem factor_mod_eight (w r : ℕ) (pos : 0 < w) (odd : r%2=1)
    (same : ∀ p : ℕ, p.Prime → p ∣ w → p%8=r%8) :
    w%8=1 ∨ w%8=r%8 := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases one : w=1
    · exact Or.inl (by omega)
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have rem := same p pr dv
    obtain ⟨t,e⟩ := dv
    rw [e] at pos
    have tp : 0 < t := Nat.pos_of_mul_pos_left pos
    have tl : t < w := by rw [e]; simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt tp
    have rest := ih t tl tp (fun q hq d => same q hq (by rw [e]; exact dvd_mul_of_dvd_right d _))
    rw [e,Nat.mul_mod,rem]
    rcases rest with a | a
    · exact Or.inr (by rw [a,mul_one,Nat.mod_mod])
    · left
      rw [a,← Nat.mul_mod,← pow_two,residue r 2 odd,if_pos (by decide : 2%2=0)]

set_option maxHeartbeats 900000 in
private theorem Bad.q (h : Bad x t) (q : ℕ) (pr : q.Prime) (big : 7 ≤ q)
    (dv : q ∣ x+8*t) : t%3=2 ∧ q%8=7 := by
  have qr := pr.odd_of_ne_two (by omega)
  have odd := qr.not_two_dvd_nat
  have n3 : ¬ 3 ∣ q := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp d
    omega
  have possible : q%24=1 ∨ q%24=5 ∨ q%24=19 ∨ q%24=23 := by
    by_contra! no
    have chi : jacobiSym 6 q = -1 := by
      rw [jacobiSym.mod_right _ qr]
      change jacobiSym 6 (q%24) = -1
      rcases (show q%24=7 ∨ q%24=11 ∨ q%24=13 ∨ q%24=17 by omega) with e|e|e|e <;>
        rw [e] <;> norm_num
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one chi
    simpa using h.symbol q pr big dv
  obtain ⟨_,_,xs,xr,tt,_⟩ := h.both
  have high := h.high
  have bound := Nat.mul_le_mul_right (4*t) (show 3 ≤ 2*(q-1) by omega)
  have pos : 0 < 2*(q-1)*(4*t)-x := by omega
  have rem := restricted pos possible (h.only q pr big dv)
  have even : 8 ∣ 2*(q-1)*(4*t) := ⟨(q-1)*t,by ring⟩
  have p3 : 2*(q-1)*(4*t)%3=1 := by omega
  rw [Nat.mul_mod (2*(q-1)),Nat.mul_mod 2,Nat.mul_mod 4] at p3
  have qmod : (q-1)%3=1 := by
    by_contra! no
    rw [show (q-1)%3=0 by omega] at p3
    norm_num at p3
  have tmod : t%3=2 := by
    by_contra! bad
    rw [qmod,show t%3=1 by omega] at p3
    norm_num at p3
  refine ⟨tmod,?_⟩
  by_contra! miss
  have u : q%8=5 := by omega
  have par := factor_mod_eight _ 5 pos (by decide) (by
    intro p pp dp
    rcases h.only q pr big dv p pp dp with rfl|rfl <;> omega)
  omega

theorem close : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x t odd four cop low high
  by_contra no
  let h : Bad x t := ⟨odd,four,cop,low,high,no⟩
  obtain ⟨_,_,xs,xr,tt,n5⟩ := h.both
  have prime (q : ℕ) (pr : q.Prime) (dv : q ∣ x+8*t) (n3 : q≠3) :
      t%3=2 ∧ q%8=7 := by
    have n2 : q≠2 := by rintro rfl;omega
    have op := (pr.odd_of_ne_two n2).not_two_dvd_nat
    have ne : q≠5 := by rintro rfl;exact n5 dv
    have := pr.two_le
    exact h.q q pr (by omega) dv
  have nine : 9 ∣ x+2*t := by
    rcases tt with a|a
    · obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (show x+8*t≠1 by omega)
      have := prime q pr dv (by rintro rfl;omega)
      omega
    exact a.2
  have d3 : 3 ∣ x+8*t := by omega
  obtain ⟨v,e⟩ := d3
  have par := factor_mod_eight v 7 (by omega) (by decide) (by
    intro q pr dv
    have d : q ∣ x+8*t := dv.trans ⟨3,by rw [e,mul_comm]⟩
    exact (prime q pr d (by rintro rfl;omega)).2)
  omega

end SunFive

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := SunFive.close
