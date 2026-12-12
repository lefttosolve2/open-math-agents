import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
# Doubling the bound for all pairs of primes greater than three
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Strip the powers of two and let m,F denote the odd input and
effective totient. Write x=m/(pq) and t=φ(pq)F/(2pq). Failure
forces Y=x+2t and Z=4t−x to have no prime factors outside p,q.
A repeated p or q in m would already give a direct witness.

If 3 divides φ(pq), then x+t is supported on p,q as well.
As in the shared-3 argument, at least two of the three terms
are powers of p. This contradicts their sizes or their sum
modulo p−1.

Otherwise p and q are both 2 modulo 3. Since Y+Z is divisible
by 24, YZ is −1 modulo 24. Of the exponents of p and q in YZ,
one is even and the other odd. The odd exponent corresponds
to a prime r that is 7 modulo 8. As Y,Z are coprime, reducing
their sum modulo r−1 would make −1 a square modulo (r−1)/2.
The latter is 3 modulo 4, giving the final contradiction.
-/

namespace SunPair

private theorem smooth (A B w : ℕ) (positive : 0 < w)
    (factors : ∀ p : ℕ, p.Prime → p ∣ w → p = A ∨ p = B) :
    ∃ b c : ℕ, w = A^b*B^c := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases one : w = 1
    · exact ⟨0, 0, by simpa⟩
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd one
    have dich := factors p hp dvd
    obtain ⟨t, rfl⟩ := dvd
    have pos : 0 < t := Nat.pos_of_mul_pos_left positive
    have lt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pos
    obtain ⟨b, c, he⟩ := ih t lt pos (fun q hq d => factors q hq (dvd_mul_of_dvd_right d _))
    rcases dich with e | e
    · exact ⟨b+1, c, by rw [he, e, pow_succ]; ring⟩
    · exact ⟨b, c+1, by rw [he, e, pow_succ]; ring⟩


private def Smooth (p q u : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ∣ u → r=p ∨ r=q

private theorem Smooth.power {p q u : ℕ} (s : Smooth p q u) (pos : 0<u) (no : ¬ q ∣ u) :
    ∃ a : ℕ, u=p^a := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro r pr dv
  exact (s r pr dv).resolve_right (fun e => no (e ▸ dv))

private theorem modOne (p i : ℕ) (big : 5≤p) : p^i ≡ 1 [MOD p-1] := by
  have h : 1+(p-1) ≡ 1 [MOD p-1] := Nat.add_modEq_left_iff.mpr (dvd_refl _)
  rw [show 1+(p-1)=p by omega] at h
  simpa using h.pow i

private theorem noSum {p a b : ℕ} (big : 5 ≤ p) (d : p-1 ∣ p^a+p^b) : False := by
  have e := (modOne p a big).add (modOne p b big)
  have two := Nat.modEq_zero_iff_dvd.mp (e.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  have := Nat.le_of_dvd (by decide : 0 < 1+1) two
  omega

private theorem threeTerms {p q x t : ℕ} (hp : 5 ≤ p) (qr : q.Prime) (hq : 7 ≤ q)
    (no : ¬ q ∣ x) (dv : p-1 ∣ t) (lt : x < 4*t) (a : Smooth p q (x+t))
    (b : Smooth p q (x+2*t)) (c : Smooth p q (4*t-x)) : False := by
  have nxy (d : q ∣ x+t) (e : q ∣ x+2*t) : False := by
    have dd := Nat.dvd_sub (dvd_mul_of_dvd_right d 2) e
    exact no (by rwa [show 2*(x+t)-(x+2*t)=x by omega] at dd)
  by_cases dx : q ∣ x+t
  · have dy := nxy dx
    have dz : ¬ q ∣ 4*t-x := by
      intro dz
      have dd := dvd_add dz (dvd_mul_of_dvd_right dx 6)
      rw [show 4*t-x+6*(x+t)=5*(x+2*t) by omega] at dd
      have n5 : ¬ q ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide : 0<5) h; omega
      exact dy ((qr.dvd_mul.mp dd).resolve_left n5)
    obtain ⟨i,hi⟩ := b.power (by omega) dy
    obtain ⟨j,hj⟩ := c.power (by omega) dz
    apply noSum (a:=i) (b:=j) hp
    rw [show p^i+p^j=6*t by omega]
    exact dvd_mul_of_dvd_right dv _
  obtain ⟨i,hi⟩ := a.power (by omega) dx
  by_cases dy : q ∣ x+2*t
  · have dz : ¬ q ∣ 4*t-x := by
      intro dz
      have dd := Nat.dvd_sub (dvd_mul_of_dvd_right dy 5) dz
      rw [show 5*(x+2*t)-(4*t-x)=6*(x+t) by omega] at dd
      have n6 : ¬ q ∣ 6 := fun h => by have := Nat.le_of_dvd (by decide : 0<6) h; omega
      exact dx ((qr.dvd_mul.mp dd).resolve_left n6)
    obtain ⟨j,hj⟩ := c.power (by omega) dz
    apply noSum (a:=i) (b:=j) hp
    rw [show p^i+p^j=5*t by omega]
    exact dvd_mul_of_dvd_right dv _
  obtain ⟨j,hj⟩ := b.power (by omega) dy
  have u : i<j := by
    by_contra! le
    have := Nat.pow_le_pow_right (by omega : 0 < p) le
    omega
  have := Nat.pow_le_pow_right (by omega : 0 < p) (show i+1 ≤ j from u)
  rw [pow_succ] at this
  have s := Nat.mul_le_mul_left (p^i) hp
  omega

private theorem noNegOne {p w : ℕ} (rem : p%8=7) (dv : p-1 ∣ 1+w^2) : False := by
  let a := (p-1)/2
  have r : a%4=3 := by dsimp [a]; omega
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  have chi : jacobiSym (-1) a = -1 := by
    rw [jacobiSym.mod_right _ odd]
    change jacobiSym (-1) (a%4) = -1
    rw [r]
    norm_num
  have d : a ∣ 1+w^2 := dvd_trans (by exact ⟨2,by dsimp [a]; omega⟩) dv
  have e : (1 : ZMod a)+(w:ZMod a)^2=0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ a).mpr d
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one chi
  refine ⟨(w:ZMod a),?_⟩
  rw [← pow_two]
  push_cast
  linear_combination -e

private theorem parity24 (v n : ℕ) (odd : ¬ 2 ∣ v) (nz : ¬ 3 ∣ v) :
    v^n%24 = if n%2=0 then 1 else v%24 := by
  have sq : v*v%24=1 := by
    have tab : ∀ i : Fin 24, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val*i.val%24=1 := by decide
    rw [Nat.mul_mod]
    exact tab ⟨v%24,by omega⟩ (by change ¬ 2 ∣ v%24; omega) (by change ¬ 3 ∣ v%24; omega)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    by_cases r : n%2=0
    · rw [if_pos r,if_neg (by omega : (n+1)%2≠0),one_mul,Nat.mod_mod]
    · rw [if_neg r,if_pos (by omega : (n+1)%2=0),← Nat.mul_mod,sq]

private theorem remainder {p q i j : ℕ} (op : ¬ 2 ∣ p) (oq : ¬ 2 ∣ q)
    (rp : p%3=2) (rq : q%3=2) (e : (p^i*q^j)%24=23) :
    (p%8=7 ∧ j%2=0) ∨ (q%8=7 ∧ i%2=0) := by
  rw [Nat.mul_mod,parity24 p _ op (by omega),parity24 q _ oq (by omega)] at e
  split_ifs at e
  · norm_num at e
  · rw [one_mul,Nat.mod_mod] at e
    omega
  · rw [mul_one,Nat.mod_mod] at e
    omega
  · rw [← Nat.mul_mod] at e
    have a : p*q%3=1 := by rw [Nat.mul_mod,rp,rq]
    omega

private theorem cancel {p q x t i j k l : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q) (qr : q.Prime)
    (no : ¬ q ∣ x) (dv : p-1 ∣ t) (lt : x < 4*t)
    (a : x+2*t=p^i*q^j) (b : 4*t-x=p^k*q^l)
    (rem : p%8=7) (par : (j+l)%2=0) : False := by
  have split : j=0 ∨ l=0 := by
    by_contra! ne
    have left : q ∣ x+2*t := by rw [a];exact dvd_mul_of_dvd_right (dvd_pow_self _ ne.1) _
    have right : q ∣ 4*t-x := by rw [b];exact dvd_mul_of_dvd_right (dvd_pow_self _ ne.2) _
    have d := Nat.dvd_sub (dvd_mul_of_dvd_right left 2) right
    rw [show 2*(x+2*t)-(4*t-x)=3*x by omega] at d
    have n3 : ¬ q ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega
    exact no ((qr.dvd_mul.mp d).resolve_left n3)
  have e := ((modOne p i hp).mul_right (q^j)).add ((modOne p k hp).mul_right (q^l))
  rw [← a,← b,one_mul,one_mul,show x+2*t+(4*t-x)=6*t by omega] at e
  have d := Nat.modEq_zero_iff_dvd.mp (e.symm.trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dv 6)))
  apply noNegOne (w:=q^((j+l)/2)) rem
  rw [← pow_mul,show (j+l)/2*2=j+l by omega]
  rcases split with rfl|rfl
  · simpa using d
  · simpa [add_comm] using d

private theorem forbidTwo {p q x t : ℕ} (pr : p.Prime) (qr : q.Prime)
    (hp : 5 ≤ p) (hq : 7 ≤ q) (np : ¬ p ∣ x) (nq : ¬ q ∣ x)
    (four : 4 ∣ t) (lt : x < 4*t) (dp : p-1 ∣ t) (dq : q-1 ∣ t)
    (rp : p%3=2) (rq : q%3=2)
    (a : Smooth p q (x+2*t)) (b : Smooth p q (4*t-x)) : False := by
  obtain ⟨i,j,h⟩ := smooth p q (x+2*t) (by omega) a
  obtain ⟨k,l,e⟩ := smooth p q (4*t-x) (by omega) b
  have op := (pr.odd_of_ne_two (by omega)).not_two_dvd_nat
  have oq := (qr.odd_of_ne_two (by omega)).not_two_dvd_nat
  have u : ¬ 2 ∣ x+2*t := by
    rw [h];intro d
    rcases Nat.prime_two.dvd_mul.mp d with d|d
    · exact op (Nat.prime_two.dvd_of_dvd_pow d)
    · exact oq (Nat.prime_two.dvd_of_dvd_pow d)
  have v : ¬ 3 ∣ x+2*t := by
    rw [h];intro d
    rcases (by decide : Nat.Prime 3).dvd_mul.mp d with d|d
    · have := (by decide : Nat.Prime 3).dvd_of_dvd_pow d;omega
    · have := (by decide : Nat.Prime 3).dvd_of_dvd_pow d;omega
  have r : (p^(i+k)*q^(j+l))%24 = 23 := by
    have a1 := parity24 (x+2*t) 2 u v
    rw [if_pos (by decide : 2%2=0),pow_two] at a1
    have div : 24 ∣ (x+2*t)*((4*t-x)+(x+2*t)) := by
      rw [show (4*t-x)+(x+2*t)=6*t by omega]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left 6 four) _
    rw [mul_add] at div
    rw [pow_add,pow_add,mul_mul_mul_comm,← h,← e]
    omega
  rcases remainder op oq rp rq r with ⟨rem,par⟩|⟨rem,par⟩
  · exact cancel hp (by omega) qr nq dp lt h e rem par
  · rw [mul_comm (p^i)] at h
    rw [mul_comm (p^k)] at e
    exact cancel (by omega) hp pr np dq lt h e rem par

private theorem repeated {p q m F : ℕ} (pr : p.Prime) (qr : q.Prime) (ne : p≠q)
    (big : 5 ≤ p) (df : p*q ∣ F) (lt : m < 2*((p-1)*(q-1))*F) (dm : p^2*q ∣ m) :
    ∃ n : ℕ, 0 < n ∧ (m+n) ∣ F*n.totient := by
  have cop := ((Nat.coprime_primes pr qr).mpr ne).pow_left 2
  let k := p*((p-1)*(q-1))
  have h : m < k*F := lt.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2 ≤ p)))
  have dv : p^2*q ∣ k*F := by
    obtain ⟨v,rfl⟩ := df
    refine ⟨(p-1)*(q-1)*v,?_⟩
    dsimp [k]
    ring
  have eq : (p^2*q).totient=k := by
    rw [Nat.totient_mul cop,Nat.totient_prime qr,Nat.totient_prime_pow_succ pr 1,pow_one,mul_assoc]
  have phi := Nat.totient_dvd_of_dvd (Nat.dvd_sub dv dm)
  rw [eq] at phi
  refine ⟨k*F-m,by omega,?_⟩
  rw [Nat.add_sub_of_le h.le,mul_comm k F]
  exact Nat.mul_dvd_mul_left _ (by rwa [mul_comm F k])


private structure Bad (m F p q : ℕ) : Prop where
  pr : p.Prime
  qr : q.Prime
  hp : 5 ≤ p
  hq : 7 ≤ q
  ne : p≠q
  odd : Odd m
  even : 2 ∣ F
  lt : m < 2*((p-1)*(q-1))*F
  dm : p*q ∣ m
  df : p*q ∣ F
  none : ¬ ∃ n : ℕ, 0 < n ∧ (m+n) ∣ F*n.totient

variable {m F p q : ℕ}

private theorem Bad.reject (h : Bad m F p q) {k : ℕ} (lt : m < k*F)
    (dv : k ∣ (k*F-m).totient) : False := by
  apply h.none
  refine ⟨k*F-m,by omega,?_⟩
  rw [Nat.add_sub_of_le lt.le,mul_comm k F]
  exact Nat.mul_dvd_mul_left _ (by rwa [mul_comm F k])

private theorem phi (pr : p.Prime) (qr : q.Prime) (ne : p≠q) :
    (p*q).totient=(p-1)*(q-1) := by
  rw [Nat.totient_mul ((Nat.coprime_primes pr qr).mpr ne),Nat.totient_prime pr,Nat.totient_prime qr]

private theorem Bad.common (h : Bad m F p q) {r n : ℕ} (pr : r.Prime) (np : r≠p) (nq : r≠q)
    (dv : r ∣ n) (dn : p*q ∣ n) : (r-1)*((p-1)*(q-1)) ∣ n.totient := by
  have cop := ((Nat.coprime_primes pr h.pr).mpr np).mul_right
    ((Nat.coprime_primes pr h.qr).mpr nq)
  have raw := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd dv dn)
  rwa [Nat.totient_mul cop,Nat.totient_prime pr,phi h.pr h.qr h.ne] at raw

private theorem Bad.third (h : Bad m F p q) (d : 3 ∣ (p-1)*(q-1)) : ¬ 3 ∣ m := by
  intro dm
  have hp := h.hp
  have hq := h.hq
  have cp := (Nat.coprime_primes (by decide : Nat.Prime 3) h.pr).mpr (by omega)
  have cq := (Nat.coprime_primes (by decide : Nat.Prime 3) h.qr).mpr (by omega)
  have dn := Nat.dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d 2) F) dm
  have dq := Nat.dvd_sub (dvd_mul_of_dvd_right h.df (2*((p-1)*(q-1)))) h.dm
  exact h.reject h.lt (h.common (by decide : Nat.Prime 3) (by omega) (by omega) dn dq)

private theorem Bad.positive (h : Bad m F p q) {k : ℕ}
    (small : k ∣ (p-1)*(q-1))
    (large : k=(p-1)*(q-1) ∨ ((p-1)*(q-1)=2*k ∧ 3 ∣ k)) : Smooth p q (m+k*F) := by
  intro r pr dv
  by_contra! ne
  have odd := h.odd.not_two_dvd_nat
  have even : 2 ∣ k*F := dvd_mul_of_dvd_right h.even k
  have np : ¬ 2 ∣ r := fun e => (by omega : ¬ 2 ∣ m+k*F) (e.trans dv)
  have low := pr.two_le
  have high : 2*((p-1)*(q-1)) ≤ (r-1)*k := by
    rcases large with rfl|⟨e,d⟩
    · exact Nat.mul_le_mul_right _ (by omega)
    have n3 : r≠3 := by
      rintro rfl
      apply h.third (by rw [e];exact dvd_mul_of_dvd_right d _)
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left d _)).mp dv
    rw [e,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have lt := h.lt.trans_le (Nat.mul_le_mul_right F high)
  apply h.reject lt
  have dm : p*q ∣ (r-1)*k*F-m := Nat.dvd_sub (dvd_mul_of_dvd_right h.df _) h.dm
  have dn : r ∣ (r-1)*k*F-m := by
    have raw := Nat.dvd_sub (dvd_mul_right r (k*F)) dv
    rwa [show (r-1)*k*F-m=r*(k*F)-(m+k*F) by rw [mul_assoc,Nat.sub_mul,one_mul]; omega]
  exact (Nat.mul_dvd_mul_left (r-1) small).trans (h.common pr ne.1 ne.2 dn dm)

private theorem Bad.negative (h : Bad m F p q) : Smooth p q (2*((p-1)*(q-1))*F-m) := by
  intro r pr dv
  by_contra! ne
  have odd := h.odd.not_two_dvd_nat
  have lt := h.lt
  have even : 2 ∣ 2*((p-1)*(q-1))*F := dvd_mul_of_dvd_right h.even _
  have np : ¬ 2 ∣ r := fun e => (by omega : ¬ 2 ∣ 2*((p-1)*(q-1))*F-m) (e.trans dv)
  have dn : p*q ∣ 2*((p-1)*(q-1))*F-m := Nat.dvd_sub (dvd_mul_of_dvd_right h.df _) h.dm
  apply h.reject lt
  exact (Nat.mul_dvd_mul (by omega : 2 ∣ r-1) (dvd_refl _)).trans (h.common pr ne.1 ne.2 dv dn)

private theorem even (pr : p.Prime) (big : 5 ≤ p) : 2 ∣ p-1 := by
  have := (pr.odd_of_ne_two (by omega)).not_two_dvd_nat
  omega

private theorem mod3 (pr : p.Prime) (big : 5 ≤ p) (no : ¬ 3 ∣ p-1) : p%3=2 := by
  have n3 : ¬ 3 ∣ p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp d
    omega
  omega

set_option maxHeartbeats 1100000 in
private theorem impossible (h : Bad m F p q) : False := by
  have pr := h.pr
  have qr := h.qr
  have hp := h.hp
  have hq := h.hq
  obtain ⟨x,hx⟩ := h.dm
  obtain ⟨y,hy⟩ := h.df
  have np : ¬ p ∣ x := by
    intro dp
    apply h.none
    apply repeated pr qr h.ne hp h.df h.lt
    rw [hx,pow_two,mul_right_comm p p q]
    exact Nat.mul_dvd_mul_left _ dp
  have nq : ¬ q ∣ x := by
    intro dq
    apply h.none
    apply repeated qr pr h.ne.symm (by omega)
      (by rw [mul_comm]; exact h.df) (by rw [mul_comm (q-1)];exact h.lt)
    rw [hx,pow_two,mul_right_comm q q p,mul_comm q p]
    exact Nat.mul_dvd_mul_left _ dq
  have oc := (pr.odd_of_ne_two (by omega)).coprime_two_left.mul_right
    (qr.odd_of_ne_two (by omega)).coprime_two_left
  have ey := oc.dvd_of_dvd_mul_left (by rw [← hy];exact h.even : 2 ∣ p*q*y)
  obtain ⟨a,ha⟩ := even pr hp
  obtain ⟨b,hb⟩ := even qr (by omega : 5≤q)
  let k := (p-1)*b
  let t := k*y
  have half : (p-1)*(q-1)=2*k := by dsimp [k];rw [hb];ring
  have dp : p-1 ∣ t := dvd_mul_of_dvd_left (dvd_mul_right _ b) _
  have dq : q-1 ∣ t := by
    refine ⟨a*y,?_⟩
    dsimp [t,k]
    rw [ha,hb]
    ring
  have four : 4 ∣ t := Nat.mul_dvd_mul (dvd_mul_of_dvd_left (even pr hp) b) ey
  have eq (r : ℕ) : r*k*F=p*q*(r*t) := by rw [hy];dsimp [t];ring
  have e : 2*((p-1)*(q-1))*F=p*q*(4*t) := by rw [half,← mul_assoc];exact eq 4
  have lt : x<4*t := lt_of_mul_lt_mul_left
    (by rw [← hx,← e]; exact h.lt : p*q*x<p*q*(4*t)) (Nat.zero_le _)
  have down {u v : ℕ} (s : Smooth p q u) (r : u=p*q*v) : Smooth p q v := by
    subst u
    exact fun l pl dv => s l pl (dvd_mul_of_dvd_right dv _)
  have sy : Smooth p q (x+2*t) := by
    apply down (h.positive (dvd_refl _) (Or.inl rfl))
    rw [hx,half,eq 2,mul_add]
  have sz : Smooth p q (4*t-x) := by
    apply down h.negative
    rw [hx,e,Nat.mul_sub]
  by_cases d3 : 3 ∣ (p-1)*(q-1)
  · apply threeTerms hp qr hq nq dp lt _ sy sz
    have dk : k ∣ (p-1)*(q-1) := by rw [half];exact dvd_mul_left _ _
    apply down (h.positive dk (Or.inr ⟨half,by omega⟩))
    rw [hx,hy];dsimp [t];ring
  · exact forbidTwo pr qr hp hq np nq four lt dp dq
      (mod3 pr hp (fun d => d3 (dvd_mul_of_dvd_left d _)))
      (mod3 qr (by omega) (fun d => d3 (dvd_mul_of_dvd_right d _))) sy sz

private theorem lift {s F : ℕ} (phi : (2*s).totient=2*F)
    (w : ∃ n : ℕ, 0 < n ∧ (s+n) ∣ F*n.totient) :
    ∃ n : ℕ, 0 < n ∧ (2*s+n) ∣ (2*s).totient*n.totient := by
  obtain ⟨n,hn,dv⟩ := w
  refine ⟨2*n,by omega,?_⟩
  rw [phi,← Nat.mul_add,mul_assoc]
  exact Nat.mul_dvd_mul_left 2 (dv.trans (Nat.mul_dvd_mul_left F
    (Nat.totient_dvd_of_dvd (dvd_mul_left n 2))))

private theorem four {s : ℕ} (pr : p.Prime) (qr : q.Prime) (hp : 5 ≤ p) (lt : p<q)
    (d : p*q ∣ s) : 4 ∣ s.totient := by
  have dv := Nat.totient_dvd_of_dvd d
  rw [phi pr qr lt.ne] at dv
  exact dvd_trans (Nat.mul_dvd_mul (even pr hp) (even qr (by omega))) dv

theorem close : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p q pr qr hp pq dm df lt
    have odd := qr.odd_of_ne_two (by omega)
    have hq : 7 ≤ q := by have := odd.not_two_dvd_nat;omega
    have cop := (pr.odd_of_ne_two (by omega)).coprime_two_right.mul_left odd.coprime_two_right
    rcases Nat.even_or_odd m with he|ho
    · obtain ⟨s,rfl⟩ := he.two_dvd
      have ds := cop.dvd_of_dvd_mul_left dm
      rcases Nat.even_or_odd s with se|so
      · have phi := Nat.totient_two_mul_of_even se
        rw [phi] at df lt
        have ne : s ≠ 0 := by intro e; subst s; simp at lt
        apply lift phi
        apply ih s (by omega) p q pr qr hp pq ds (cop.dvd_of_dvd_mul_left df)
        rw [mul_left_comm] at lt
        omega
      · have phi := Nat.totient_two_mul_of_odd so
        have d := four pr qr hp pq ds
        have half : (2*s).totient=2*(s.totient/2) := by omega
        rw [half] at df lt
        rw [mul_left_comm] at lt
        apply lift half
        by_contra none
        exact impossible (m:=s) (F:=s.totient/2) (p:=p) (q:=q)
          ⟨pr,qr,hp,hq,pq.ne,so,by omega,by omega,ds,cop.dvd_of_dvd_mul_left df,none⟩
    · have d := four pr qr hp pq dm
      by_contra none
      exact impossible (m:=m) (F:=m.totient) (p:=p) (q:=q)
        ⟨pr,qr,hp,hq,pq.ne,ho,by omega,lt,dm,df,none⟩

end SunPair

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  SunPair.close
