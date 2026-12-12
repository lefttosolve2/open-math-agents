import OMAReductions.R_oeis_a191363_R1_H1_R2

/- A finite divisor-pair test on the smaller cofactor.
Credit: @billylubanski. The factor-pair identity is from @NotAnonymous33,
desk note 2405288. Here it also treats exponent one. -/

namespace OMA.R_oeis_a191363_R1_H1_R2_H1_R1
open ArithmeticFunction

/-- Positive slope. Every positive pair D,Z determines p and q^e uniquely.
The prime p is strictly below q times the divisor sum. -/
def H1 : Prop := ∀ b q : ℕ, 1 < b → Odd b → q.Prime → Odd q → q < b.minFac →
    (∀ r f : ℕ, r.Prime → 0 < f → b ≠ r^f) →
    let s := sigma 1 b
    let A := 2*b*(q-1) - q*s
    0 < A → ∀ D Z : ℕ, 0 < D → 0 < Z → D*Z + 4*b*(q-1) = 2*(b+q)*s →
    ∀ p e : ℕ, p.Prime → Odd p → p.Coprime (q*b) → p < q*s → 0 < e →
      Z + A*p = q*s → (q-1)*D ≠ s + A*q^e

/-- Negative slope. Now q^e itself is smaller than the divisor sum. -/
def H2 : Prop := ∀ b q : ℕ, 1 < b → Odd b → q.Prime → Odd q → q < b.minFac →
    (∀ r f : ℕ, r.Prime → 0 < f → b ≠ r^f) →
    let s := sigma 1 b
    let A := q*s - 2*b*(q-1)
    0 < A → ∀ D Z : ℕ, 0 < D → 0 < Z → D*Z + 4*b*(q-1) = 2*(b+q)*s →
    ∀ p e : ℕ, p.Prime → Odd p → p.Coprime (q*b) → q^e < s → 0 < e →
      Z = q*s + A*p → (q-1)*D + A*q^e ≠ s



lemma geom {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q-1) * sigma 1 (q^e) + 1 = q * q^e := by
  have h := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_le] at h
  rw [sigma_one_apply_prime_pow hq, Nat.mul_comm (q-1), h, pow_succ']

private lemma upper {a q X S : ℕ} (ha : a ≤ q-1) (hq2 : 2 ≤ q) (hX : 1 ≤ X)
    (h : (q-1)*S+1 = q*X) : a*S+1 ≤ (a+1)*X := by
  have hq : 1 ≤ q := by omega
  have h' : (q-1)*S+1 = (q-1)*X+X := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]; exact h
  have hx : X ≤ S := by
    by_contra! hs
    have hm := Nat.mul_le_mul_left (q-1) (show S+1 ≤ X by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  nlinarith only [h', mul_le_mul_of_nonneg_left (show (0:ℤ) ≤ (S:ℤ)-X by omega)
    (show (0:ℤ) ≤ ((q-1:ℕ):ℤ)-a by omega)]

private lemma five_mod (f : ℕ) : 5^f % 3 = 1 ∨ 5^f % 3 = 2 := by
  induction f with
  | zero => decide
  | succ f ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

private lemma mod_three {p X Y S T : ℕ} (hp : p.Prime) (hne : p ≠ 3)
    (hS : 2*S+1=3*X)
    (h : S*T*(p+1)+2=2*X*Y*p) (hx : 3 ∣ X) :
    p%3 = 1 ∧ T%3 = 2 := by
  have hp0 : p%3 ≠ 0 := by
    intro hc
    exact hne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero hc)).symm
  have h0 : (S*T*(p+1)+2)%3 = 0 := by
    rw [h]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx 2) Y) p)
  have hs : S%3=1 := by omega
  rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod S,hs,Nat.add_mod p] at h0
  have ht := Nat.mod_lt T (by decide : 0 < 3)
  have hpp := Nat.mod_lt p (by decide : 0 < 3)
  generalize T%3=t at *
  generalize p%3=j at *
  interval_cases j <;> interval_cases t <;> norm_num at *

theorem no_three {q r p e f : ℕ} (hq : q.Prime) (hr : r.Prime) (hp : p.Prime)
    (hqo : Odd q) (hro : Odd r) (hpo : Odd p)
    (hqr : q < r) (hpq : p ≠ q) (hpr : p ≠ r) (he : 0 < e) (hf : 0 < f) :
    sigma 1 (q^e * r^f * p) + 2 ≠ 2 * (q^e * r^f * p) := by
  have hc := ((Nat.coprime_primes hq hr).mpr hqr.ne).pow e f
  have hcp := (((Nat.coprime_primes hq hp).mpr (Ne.symm hpq)).pow_left e).mul_left
    (((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)).pow_left f)
  have hsp : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using (show sigma 1 (p^1) = _ from sigma_one_apply_prime_pow hp)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcp,
      isMultiplicative_sigma.map_mul_of_coprime hc, hsp]
  let X := q^e
  let Y := r^f
  let S := sigma 1 X
  let T := sigma 1 Y
  have hx : q ≤ X := Nat.le_self_pow he.ne' _
  have hy : r ≤ Y := Nat.le_self_pow hf.ne' _
  have hq3 : 3 ≤ q := by have := hq.two_le; obtain ⟨a,ha⟩ := hqo; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨a,ha⟩ := hpo; omega
  have hS : (q-1)*S+1=q*X := geom hq e
  have hT : (r-1)*T+1=r*Y := geom hr f
  have ht : Y ≤ T := by

    by_contra! h
    have hm := Nat.mul_le_mul_left (r-1) (show T+1 ≤ Y by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    nlinarith only [hm,hT,congrArg (fun v => v*Y) (Nat.sub_add_cancel (show 1 ≤ r by omega)),
      show 1 < r-1 by omega,show 0 ≤ Y by omega]
  intro h
  change S*T*(p+1)+2=2*(X*Y*p) at h
  have heq : S*T*(p+1)+2=2*X*Y*p := by rw [h];ring
  obtain ⟨a,ha⟩ := hro
  obtain ⟨b,hb⟩ := hpo
  obtain ⟨c,hc'⟩ := hqo
  by_cases hh : q = 3
  · subst hh
    have hs : 2*S+1=3*X := hS
    have h3x : 3 ∣ X := dvd_pow_self 3 he.ne'
    obtain ⟨hpm,htm⟩ := mod_three hp hpq hs heq h3x
    have hp7 : 7 ≤ p := by omega
    have hr7 : 7 ≤ r := by
      by_contra! hsmall
      have hr5 : r = 5 := by omega
      have hp5 : 5^(f+1)%3 = 1 ∨ 5^(f+1)%3 = 2 := five_mod _
      have hh5 : 4*T+1=5^(f+1) := by simpa only [Y,hr5,show 5-1=4 by decide,pow_succ'] using hT
      omega
    have hu := upper (a:=6) (by omega) (by omega) (by omega) hT
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (le_of_eq hs) (show 6*T ≤ 7*Y by omega))
      (show 7*(p+1) ≤ 8*p by omega)
    have hmin := Nat.mul_le_mul (show 7 ≤ T by omega) (show 8 ≤ p+1 by omega)
    nlinarith only [hm,heq,hmin]
  · have hq5 : 5 ≤ q := by omega
    have hr7 : 7 ≤ r := by omega
    have hs := upper (a:=4) (by omega) (by omega) (by omega) hS
    have hu := upper (a:=6) (by omega) (by omega) (by omega) hT
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hs (show 6*T ≤ 7*Y by omega))
      (show 3*(p+1) ≤ 4*p by omega)
    have hmin := Nat.mul_le_mul (show 7 ≤ T by omega) (show 4 ≤ p+1 by omega)
    nlinarith only [hm,heq,hmin,Nat.zero_le (X*Y*p)]

private theorem no_single {q E p S D : ℕ} (hq : 3 ≤ q) (hp : 3 ≤ p)
    (hc : p ≠ q) (hE : 1 < E) (hd : 0 < D)
    (geom : (q-1)*S+1 = q*E) (defn : D+S = 2*E) (ratio : D*p = S+2) : False := by
  have hq' : q-1+1 = q := by omega
  have hbound : 2*S+1 ≤ 3*E := by
    apply le_of_mul_le_mul_left _ (show 0 < q-1 by omega)
    have he : q-3+3=q := by omega
    nlinarith only [geom,congrArg (fun x => x*E) hq',hq',he,
      congrArg (fun x => x*E) he,Nat.le_mul_of_pos_right (q-3) (show 0 < E by omega)]
  have h3 := Nat.mul_le_mul_left D hp
  have hpeq : p = 3 := Nat.eq_of_mul_eq_mul_left hd (by omega)
  have hs : 2*S+1 = 3*E := by omega
  have he : q*E+3 = 3*E+q := by
    nlinarith only [geom,congrArg (fun x => x*E) hq',hq',congrArg (fun x => (q-1)*x) hs]
  have heq : q = 3 := by
    by_contra h
    have ht : 3 < q := by omega
    nlinarith
  exact hc (by omega)

/-- Factor out the smallest prime power q^e, leaving b. The remaining
divisor sum is s. Elimination of E=q^e and p gives the positive pair. -/
theorem factor_pair {q b E p s D : ℕ} (hb : q ≤ b) (hs : b ≤ s) (hq : 3 ≤ q)
    (_hd : 0 < D) (hlin : (q-1)*D+q*s*E = 2*b*(q-1)*E+s)
    (hprod : D*(p+1)=2*b*E+2) :
    ∃ Z : ℕ, 0 < Z ∧ D*Z + 4*b*(q-1) = 2*(b+q)*s ∧ Z+2*b*(q-1)*p=q*s+q*s*p := by
  have hpair : D*(q*s+q*s*p)+4*b*(q-1) = 2*(b+q)*s+D*(2*b*(q-1)*p) := by
    nlinarith only [congrArg (fun v => 2*b*v) hlin,
      congrArg (fun v => q*s*v) hprod,congrArg (fun v => 2*b*(q-1)*v) hprod]
  have hpos : 4*b*(q-1) < 2*(b+q)*s := by
    have hmul := Nat.mul_lt_mul_of_pos_right (show 2*(q-1) < b+q by omega)
      (show 0 < 2*b by omega)
    nlinarith only [hmul,Nat.mul_le_mul_left (2*(b+q)) hs]
  have hlt : 2*b*(q-1)*p < q*s+q*s*p := by
    apply lt_of_mul_lt_mul_left' (a := D)
    omega
  obtain ⟨Z,hz⟩ := Nat.exists_eq_add_of_le hlt.le
  exact ⟨Z,by omega,by nlinarith only [hpair,congrArg (fun v => D*v) hz],by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R2.H1 := by
  intro pos neg m hm ho
  let S := sigma 1 m
  let D := 2*m-S
  let p := (S+2)/D
  change 0 < D → p.Prime → Odd p → Nat.Coprime p m → ¬D ∣ S+2
  intro hd hp hpo hcop hdvd
  have hratio : D*p = S+2 := Nat.mul_div_cancel' hdvd
  have hdef : D+S = 2*m := by dsimp [D] at *; omega
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hqo := hq.odd_of_ne_two (fun h => ho.not_two_dvd_nat (h ▸ hqm))
  have hq3 : 3 ≤ q := by have := hq.two_le; have := Nat.odd_iff.mp hqo; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hpo; omega
  let e := m.factorization q
  let b := ordCompl[q] m
  let E := q^e
  have he : 0 < e := hq.factorization_pos_of_dvd (by omega) hqm
  have hE : 1 < E := Nat.one_lt_pow he.ne' hq.one_lt
  have hfac : E*b=m := Nat.ordProj_mul_ordCompl_eq_self m q
  have hc : Nat.Coprime q b := Nat.coprime_ordCompl hq (by omega)
  have hob : Odd b := (Nat.odd_mul.mp (hfac.symm ▸ ho)).2
  let s := sigma 1 b
  have hgeom : (q-1)*S+s=q*E*s := by
    have ht : (q-1)*(∑ i ∈ Finset.range (e+1), q^i)+1=q*E := by
      have hh := geom_sum_mul_add (q-1) (e+1)
      rw [Nat.sub_add_cancel hq.one_le] at hh
      rw [Nat.mul_comm (q-1),hh,pow_succ']
    have hs : S=(∑ i ∈ Finset.range (e+1), q^i)*s := by
      unfold S
      rw [← hfac,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e),
        sigma_one_apply_prime_pow hq]
    rw [hs]
    nlinarith only [congrArg (fun v => v*s) ht]
  have hb : 1 < b := by
    have hb0 := hob.pos
    by_contra! h
    have hb1 : b = 1 := by omega
    have hs1 : s = 1 := by simp [s,hb1]
    rw [hs1,mul_one] at hgeom
    rw [hb1,mul_one] at hfac
    have hpq : p ≠ q := fun h => (hp.coprime_iff_not_dvd.mp hcop) (h.symm ▸ hqm)
    exact no_single hq3 hp3 hpq hE hd hgeom (by rw [hfac]; exact hdef) hratio
  have hqb : q < b.minFac := by
    have hdv : b ∣ m := ⟨E,by rw [Nat.mul_comm,hfac]⟩
    have hle : q ≤ b.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      ((Nat.minFac_dvd b).trans hdv)
    exact hle.lt_of_ne (fun h => (hq.coprime_iff_not_dvd.mp hc) (h.symm ▸ Nat.minFac_dvd b))
  have hnot : ∀ r f : ℕ, r.Prime → 0 < f → b ≠ r^f := by
    intro r f hr hf hrf
    have hrb : r ∣ b := hrf.symm ▸ dvd_pow_self r hf.ne'
    have hqr : q < r := hqb.trans_le (Nat.minFac_le_of_dvd hr.two_le hrb)
    have hro : Odd r := hr.odd_of_ne_two (by omega)
    have hrm : r ∣ m := hrb.trans ⟨E,by rw [Nat.mul_comm,hfac]⟩
    have hpq : p ≠ q := fun h => (hp.coprime_iff_not_dvd.mp hcop) (h.symm ▸ hqm)
    have hpr : p ≠ r := fun h => (hp.coprime_iff_not_dvd.mp hcop) (h.symm ▸ hrm)
    apply no_three hq hr hp hqo hro hpo hqr hpq hpr he hf
    have hfac' : q^e * r^f = m := by rw [← hrf]; exact hfac
    have hsp : sigma 1 p = p+1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using (show sigma 1 (p^1) = _ from sigma_one_apply_prime_pow hp)
    rw [hfac', isMultiplicative_sigma.map_mul_of_coprime hcop.symm, hsp]
    change S*(p+1)+2=2*(m*p)
    nlinarith only [hratio,congrArg (fun v => v*p) hdef]
  have hsmall := hqb.le.trans (Nat.minFac_le (by omega : 0 < b))
  have hs : b ≤ s := by
    unfold s
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self b (by omega))
  have hlin : (q-1)*D+q*s*E = 2*b*(q-1)*E+s := by
    nlinarith only [hgeom,congrArg (fun v => (q-1)*v) hdef,congrArg (fun v => 2*(q-1)*v) hfac]
  have hprod : D*(p+1)=2*b*E+2 := by nlinarith only [hratio,hdef,hfac]
  obtain ⟨Z,hz,hpair,hzid⟩ := factor_pair hsmall hs hq3 hd hlin hprod
  have hcp : p.Coprime (q*b) := hcop.of_dvd_right (hfac ▸ Nat.mul_dvd_mul_right (dvd_pow_self q he.ne') b)
  rcases lt_trichotomy (q*s) (2*b*(q-1)) with h|h|h
  · let A := 2*b*(q-1)-q*s
    have ha : 0 < A := Nat.sub_pos_of_lt h
    have heq : A+q*s = 2*b*(q-1) := Nat.sub_add_cancel h.le
    have hz' : Z+A*p=q*s := by nlinarith only [hzid,congrArg (fun v => v*p) heq]
    have hp' : p < q*s := by have := Nat.le_mul_of_pos_left p ha; omega
    apply pos b q hb hob hq hqo hqb hnot ha D Z hd hz hpair p e hp hpo hcp hp' he hz'
    change (q-1)*D = s+A*E
    nlinarith only [hlin,congrArg (fun v => v*E) heq]
  · have hdv : q ∣ 2*b*(q-1) := ⟨s,h.symm⟩
    rcases hq.dvd_mul.mp hdv with h1|h2
    · rcases hq.dvd_mul.mp h1 with h3|h4
      · have := Nat.le_of_dvd (by decide : 0 < 2) h3; omega
      · exact (hq.coprime_iff_not_dvd.mp hc) h4
    · have := Nat.le_of_dvd (by omega : 0 < q-1) h2; omega
  · let A := q*s-2*b*(q-1)
    have ha : 0 < A := Nat.sub_pos_of_lt h
    have heq : A+2*b*(q-1) = q*s := Nat.sub_add_cancel h.le
    have hz' : Z=q*s+A*p := by nlinarith only [hzid,congrArg (fun v => v*p) heq]
    have hd' : (q-1)*D+A*E=s := by nlinarith only [hlin,congrArg (fun v => v*E) heq]
    have hlt : E < s := by
      have := Nat.le_mul_of_pos_left E ha
      have := Nat.mul_pos (show 0 < q-1 by omega) hd
      omega
    exact neg b q hb hob hq hqo hqb hnot ha D Z hd hz hpair p e hp hpo hcp hlt he hz' hd'

end OMA.R_oeis_a191363_R1_H1_R2_H1_R1

