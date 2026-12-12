import OMAReductions.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
# Doubling the single prime threshold with a shared factor 3
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

For the odd input m and effective totient F put x=m/p
and t=(p−1)F/p. Failure leaves only the primes 3 and p
in X=x+t, Y=x+2t and Z=4t−x. Here 4 divides t, and p cannot
divide x since a repeated factor p gives a direct witness.

The relation Z+6X=5Y then prevents p from dividing more than
one of X,Y,Z. Two of these are powers of 3. For X,Y this
contradicts 1<Y/X<2. For X,Z the sum is a multiple of 20,
and for Y,Z a multiple of 8. Neither can occur.
-/

namespace SunTriple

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

private def Smooth (p u : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ u → q=3 ∨ q=p

private theorem Smooth.power {p u : ℕ} (s : Smooth p u) (pos : 0<u) (no : ¬ p ∣ u) :
    ∃ a : ℕ, u=3^a := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro q pr dv
  exact (s q pr dv).resolve_right (fun e => no (e ▸ dv))

private theorem no20 (a b : ℕ) : ¬ 20 ∣ (3:ℕ)^a+3^b := by
  have table : ∀ i j : Fin 4, ¬ 20 ∣ (3:ℕ)^i.val+3^j.val := by decide
  have per (n : ℕ) : 3^(n%4) ≡ 3^n [MOD 20] := by
    have r := (((by decide : (3:ℕ)^4 ≡ 1 [MOD 20]).pow (n/4)).symm).mul_left (3^(n%4))
    rwa [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at r
  intro d
  exact table ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ (Nat.modEq_zero_iff_dvd.mp
    (((per a).add (per b)).trans (Nat.modEq_zero_iff_dvd.mpr d)))

private theorem no8 (a b : ℕ) : ¬ 8 ∣ (3:ℕ)^a+3^b := by
  have r := residue 3 a (by decide)
  have s := residue 3 b (by decide)
  split_ifs at r s <;> norm_num at r s <;> omega

private theorem incompatible {p x t : ℕ} (pr : p.Prime) (big : 7 ≤ p)
    (no : ¬ p ∣ x) (four : 4 ∣ t) (lt : x < 4*t)
    (a : Smooth p (x+t)) (b : Smooth p (x+2*t)) (c : Smooth p (4*t-x)) : False := by
  have nxy (d : p ∣ x+t) (e : p ∣ x+2*t) : False := by
    have dv := Nat.dvd_sub (dvd_mul_of_dvd_right d 2) e
    exact no (by rwa [show 2*(x+t)-(x+2*t)=x by omega] at dv)
  by_cases dx : p ∣ x+t
  · have dy := nxy dx
    have dz : ¬ p ∣ 4*t-x := by
      intro dz
      have dv := dvd_add dz (dvd_mul_of_dvd_right dx 6)
      rw [show 4*t-x+6*(x+t)=5*(x+2*t) by omega] at dv
      have n5 : ¬ p ∣ 5 := fun h => by have := Nat.le_of_dvd (by decide : 0<5) h; omega
      exact dy ((pr.dvd_mul.mp dv).resolve_left n5)
    obtain ⟨i,hi⟩ := b.power (by omega) dy
    obtain ⟨j,hj⟩ := c.power (by omega) dz
    apply no8 i j
    omega
  obtain ⟨i,hi⟩ := a.power (by omega) dx
  by_cases dy : p ∣ x+2*t
  · have dz : ¬ p ∣ 4*t-x := by
      intro dz
      have dv := Nat.dvd_sub (dvd_mul_of_dvd_right dy 5) dz
      rw [show 5*(x+2*t)-(4*t-x)=6*(x+t) by omega] at dv
      have n6 : ¬ p ∣ 6 := fun h => by have := Nat.le_of_dvd (by decide : 0<6) h; omega
      exact dx ((pr.dvd_mul.mp dv).resolve_left n6)
    obtain ⟨j,hj⟩ := c.power (by omega) dz
    apply no20 i j
    omega
  obtain ⟨j,hj⟩ := b.power (by omega) dy
  have u : i<j := by
    by_contra! le
    have := Nat.pow_le_pow_right (by decide : 0 < 3) le
    omega
  have := Nat.pow_le_pow_right (by decide : 0 < 3) (show i+1 ≤ j from u)
  rw [pow_succ] at this
  omega

private theorem phi {p : ℕ} (pr : p.Prime) (big : 7 ≤ p) :
    (3*p).totient=2*(p-1) := by
  have cop := (Nat.coprime_primes (by decide : Nat.Prime 3) pr).mpr (by omega)
  rw [Nat.totient_mul cop,Nat.totient_prime pr,show Nat.totient 3=2 by decide]


private structure Bad (m F p : ℕ) : Prop where
  pr : p.Prime
  big : 7 ≤ p
  odd : Odd m
  even : 2 ∣ F
  lt : m < 4*(p-1)*F
  dm : 3*p ∣ m
  df : 3*p ∣ F
  none : ¬ ∃ n : ℕ, 0 < n ∧ (m+n) ∣ F*n.totient

variable {m F p : ℕ}

private theorem Bad.reject (h : Bad m F p) {k : ℕ} (lt : m < k*F)
    (dv : k ∣ (k*F-m).totient) : False := by
  apply h.none
  refine ⟨k*F-m,by omega,?_⟩
  rw [Nat.add_sub_of_le lt.le,mul_comm k F]
  exact Nat.mul_dvd_mul_left _ (by rwa [mul_comm F k])

private theorem Bad.common (h : Bad m F p) {q n : ℕ} (pr : q.Prime) (n3 : q≠3) (np : q≠p)
    (dv : q ∣ n) (dn : 3*p ∣ n) : (q-1)*(2*(p-1)) ∣ n.totient := by
  have cop : q.Coprime (3*p) :=
    ((Nat.coprime_primes pr (by decide : Nat.Prime 3)).mpr n3).mul_right
      ((Nat.coprime_primes pr h.pr).mpr np)
  have raw := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd dv dn)
  rwa [Nat.totient_mul cop,Nat.totient_prime pr,phi h.pr h.big] at raw

private theorem Bad.positive (h : Bad m F p) {k : ℕ} (large : p-1 ≤ k) (small : k ∣ 2*(p-1)) :
    Smooth p (m+k*F) := by
  intro q pr dv
  by_contra! ne
  have odd := h.odd.not_two_dvd_nat
  have even : 2 ∣ k*F := dvd_mul_of_dvd_right h.even k
  have np : ¬ 2 ∣ q := fun e => (by omega : ¬ 2 ∣ m+k*F) (e.trans dv)
  have low := pr.two_le
  have high : 4 ≤ q-1 := by omega
  have lt := h.lt.trans_le (Nat.mul_le_mul_right F (Nat.mul_le_mul high large))
  apply h.reject lt
  have dm : 3*p ∣ (q-1)*k*F-m := Nat.dvd_sub (dvd_mul_of_dvd_right h.df _) h.dm
  have dn : q ∣ (q-1)*k*F-m := by
    have raw := Nat.dvd_sub (dvd_mul_right q (k*F)) dv
    rwa [show (q-1)*k*F-m=q*(k*F)-(m+k*F) by rw [mul_assoc,Nat.sub_mul,one_mul]; omega]
  exact (Nat.mul_dvd_mul_left (q-1) small).trans (h.common pr ne.1 ne.2 dn dm)

private theorem Bad.negative (h : Bad m F p) : Smooth p (4*(p-1)*F-m) := by
  intro q pr dv
  by_contra! ne
  have odd := h.odd.not_two_dvd_nat
  have lt := h.lt
  have even : 2 ∣ 4*(p-1)*F := dvd_mul_of_dvd_right h.even _
  have np : ¬ 2 ∣ q := fun e => (by omega : ¬ 2 ∣ 4*(p-1)*F-m) (e.trans dv)
  have dn : 3*p ∣ 4*(p-1)*F-m := Nat.dvd_sub (dvd_mul_of_dvd_right h.df _) h.dm
  apply h.reject lt
  have low : 2 ∣ q-1 := by omega
  have d := (Nat.mul_dvd_mul low (dvd_refl (2*(p-1)))).trans (h.common pr ne.1 ne.2 dv dn)
  rwa [← mul_assoc,show 2*2=(4:ℕ) by decide] at d

private theorem Bad.square (h : Bad m F p) : ¬ p^2 ∣ m := by
  intro d
  have pf := dvd_trans (dvd_mul_left p 3) h.df
  have dp : p^2 ∣ p*(p-1)*F := by
    rw [pow_two,mul_assoc]
    exact Nat.mul_dvd_mul_left p (dvd_mul_of_dvd_right pf _)
  have raw := Nat.totient_dvd_of_dvd (Nat.dvd_sub dp d)
  rw [Nat.totient_prime_pow_succ h.pr 1,pow_one] at raw
  refine h.reject ?_ raw
  have big := h.big
  exact h.lt.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

set_option maxHeartbeats 800000 in
private theorem impossible (h : Bad m F p) : False := by
  have dm := dvd_trans (dvd_mul_left p 3) h.dm
  have df := dvd_trans (dvd_mul_left p 3) h.df
  obtain ⟨x,hx⟩ := dm
  obtain ⟨y,hy⟩ := df
  have big := h.big
  have odd := (h.pr.odd_of_ne_two (by omega)).not_two_dvd_nat
  have ey := (h.pr.odd_of_ne_two (by omega)).coprime_two_left.dvd_of_dvd_mul_left
    (by rw [← hy]; exact h.even : 2 ∣ p*y)
  let t := (p-1)*y
  have four : 4 ∣ t := Nat.mul_dvd_mul (by omega : 2 ∣ p-1) ey
  have no : ¬ p ∣ x := by
    intro d
    apply h.square
    rw [hx,pow_two]
    exact Nat.mul_dvd_mul_left _ d
  have eq (k : ℕ) : k*(p-1)*F=p*(k*t) := by rw [hy];dsimp [t];ring
  have lt : x<4*t := lt_of_mul_lt_mul_left
    (by rw [← hx,← eq]; exact h.lt : p*x<p*(4*t)) (Nat.zero_le _)
  have down {a b : ℕ} (s : Smooth p a) (e : a=p*b) : Smooth p b := by
    subst a
    exact fun q pr dv => s q pr (dvd_mul_of_dvd_right dv _)
  apply incompatible h.pr big no four lt
  · apply down (h.positive (k:=p-1) (le_refl _) (dvd_mul_left _ _))
    rw [hx,hy];dsimp [t];ring
  · apply down (h.positive (k:=2*(p-1)) (by omega) (dvd_refl _))
    rw [hx,eq 2,mul_add]
  · apply down h.negative
    rw [hx,eq 4,Nat.mul_sub]

private theorem lift {s F : ℕ} (phi : (2*s).totient=2*F)
    (w : ∃ n : ℕ, 0 < n ∧ (s+n) ∣ F*n.totient) :
    ∃ n : ℕ, 0 < n ∧ (2*s+n) ∣ (2*s).totient*n.totient := by
  obtain ⟨n,hn,dv⟩ := w
  refine ⟨2*n,by omega,?_⟩
  rw [phi,← Nat.mul_add,mul_assoc]
  exact Nat.mul_dvd_mul_left 2 (dv.trans (Nat.mul_dvd_mul_left F
    (Nat.totient_dvd_of_dvd (dvd_mul_left n 2))))

private theorem four {s : ℕ} (pr : p.Prime) (big : 7 ≤ p) (d : 3*p ∣ s) :
    4 ∣ s.totient := by
  have dv := Nat.totient_dvd_of_dvd d
  rw [phi pr big] at dv
  have odd := (pr.odd_of_ne_two (by omega)).not_two_dvd_nat
  exact dvd_trans (Nat.mul_dvd_mul_left 2 (by omega : 2 ∣ p-1)) dv

theorem close : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p pr big dm df lt
    have cop := ((by decide : Nat.Coprime 3 2).mul_left
      (pr.odd_of_ne_two (by omega)).coprime_two_right)
    rcases Nat.even_or_odd m with he|ho
    · obtain ⟨s,rfl⟩ := he.two_dvd
      have ds := cop.dvd_of_dvd_mul_left dm
      rcases Nat.even_or_odd s with se|so
      · have phi := Nat.totient_two_mul_of_even se
        rw [phi] at df lt
        have ne : s ≠ 0 := by intro e; subst s; simp at lt
        apply lift phi
        apply ih s (by omega) p pr big ds (cop.dvd_of_dvd_mul_left df)
        rw [mul_left_comm] at lt
        omega
      · have phi := Nat.totient_two_mul_of_odd so
        have d := four pr big ds
        have half : (2*s).totient=2*(s.totient/2) := by omega
        rw [half] at df lt
        rw [mul_left_comm] at lt
        apply lift half
        by_contra none
        exact impossible (m:=s) (F:=s.totient/2) (p:=p)
          ⟨pr,big,so,by omega,by omega,ds,cop.dvd_of_dvd_mul_left df,none⟩
    · have d := four pr big dm
      by_contra none
      exact impossible (m:=m) (F:=m.totient) (p:=p)
        ⟨pr,big,ho,by omega,lt,dm,df,none⟩

end SunTriple

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  SunTriple.close
