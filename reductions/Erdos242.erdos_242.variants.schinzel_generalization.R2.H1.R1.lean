import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2

-- Reduction Erdos242.erdos_242.variants.schinzel_generalization.R2.H1.R1 of step Erdos242.erdos_242.variants.schinzel_generalization.R2.H1
-- Credit: @0thomas

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1

/-!
For each positive shift t below p, examine the three integers (p+t)/m,
(pt+1)/m and (t+1)/m when defined. Intersections among translates of
their divisor residues give strictly ordered representations. For the
remaining primes we isolate a finite group question and a purely
arithmetic question.

Related approaches include the Type I and II parameters of Elsholtz and Tao
(arXiv:1107.1010), Pomerance and Weingartner (arXiv:2511.16817), and the
stabilizer and difference sets in Dahan (arXiv:2611.08717).
-/

private lemma clear_denoms {m p x y z : ℕ}
    (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (m / p : ℚ) = 1 / x + 1 / y + 1 / z ↔
      m*x*y*z = p*y*z + p*x*z + p*x*y := by
  have hp' : (p : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  field_simp

private lemma below {m p A B : ℕ} (hm : 4 ≤ m) (hA : 0 < A) (h : m*A*B < 2*p) :
    B < p ∧ B < p*A := by
  have h4 : 4 ≤ m*A := hm.trans (Nat.le_mul_of_pos_right _ hA)
  have hB : B < p := by
    have := Nat.mul_le_mul_right B h4
    omega
  exact ⟨hB, hB.trans_le (Nat.le_mul_of_pos_right _ hA)⟩

private lemma typeI {m p A B f v : ℕ} (hm : 4 ≤ m) (hp : 0 < p)
    (hA : 0 < A) (hB : 0 < B) (hsmall : m*A*B < 2*p)
    (_hf : 0 < f) (hfv : f*v = p*A+B) (hd : m*A*B ∣ p+f) (hlt : f < p) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (m / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨d,hd⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ Nat.add_pos_left hp f : 0 < m*A*B*d)
  have hav : A < v := by
    apply Nat.lt_of_mul_lt_mul_left (a := f)
    exact (Nat.mul_lt_mul_of_pos_right hlt hA).trans
      (hfv.symm ▸ Nat.lt_add_of_pos_right hB : p*A < f*v)
  have hv := hA.trans hav
  have hbp := (below hm hA hsmall).2
  have hid : m*A*B*d*v = p*v+p*A+B := by
    rw [← hd, add_mul, hfv, add_assoc]
  refine ⟨A*B*d,v*B*d,p*A*v*d, Nat.succ_le_of_lt (by positivity), ?_, ?_, ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hav hB) hd0
  · rw [mul_comm v B]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hbp hv) hd0
  · apply (clear_denoms hp (by positivity) (by positivity) (by positivity)).2
    exact (by
      have hh := congrArg (fun t : ℕ => p*A*B*v*d^2*t) hid
      linarith only [hh])

private lemma typeII {m p A B f v : ℕ} (hm : 4 ≤ m) (hp : 0 < p)
    (hA : 0 < A) (hB : 0 < B) (hsmall : m*A*B < 2*p)
    (hfv : f*v = p*A+B) (hd : m*A*B ∣ 1+f) (hlt : B < v) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (m / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨d,hd⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ (by omega : 0 < 1+f) : 0 < m*A*B*d)
  have hv := hB.trans hlt
  have hbp := (below hm hA hsmall).2
  have h3 : 3 ≤ f := by
    have h4 : 4 ≤ m*A*B*d := hm.trans ((Nat.le_mul_of_pos_right _ hA).trans
      ((Nat.le_mul_of_pos_right _ hB).trans (Nat.le_mul_of_pos_right _ hd0)))
    omega
  have hvp : v < p*A := by
    have := Nat.mul_le_mul_right v h3
    omega
  have hid : m*A*B*d*v = v+p*A+B := by
    rw [← hd, add_mul, one_mul, hfv, add_assoc]
  refine ⟨B*v*d,p*A*B*d,p*A*v*d, Nat.succ_le_of_lt (by positivity), ?_, ?_, ?_⟩
  · rw [mul_comm B v]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hvp hB) hd0
  · exact Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hp hA)) hd0
  · apply (clear_denoms hp (by positivity) (by positivity) (by positivity)).2
    have hh := congrArg (fun t : ℕ => p^2*A*B*v*d^2*t) hid
    linarith only [hh]

private lemma easy_cases {m p : ℕ} (hm : 4 ≤ m) (hp : p.Prime) (hmp : m < p)
    (h : m ∣ p+1 ∨ m ∣ p+2 ∨ m ∣ p*2+1) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (m / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  rcases h with h | h | ⟨x,hx⟩
  · exact typeI (A := 1) (B := 1) (f := 1) (v := p+1) hm hp.pos
      (by decide) (by decide) (by simp; omega) (by decide) (by simp)
      (by simpa using h) (by omega)
  · have h2 : 2 ∣ p+1 := by have := hp.eq_two_or_odd; omega
    obtain ⟨v,hv⟩ := h2
    exact typeI (A := 1) (B := 1) (f := 2) (v := v) hm hp.pos
      (by decide) (by decide) (by simp; omega) (by decide) (by simpa using hv.symm)
      (by simpa using h) (by omega)
  · have h1 : 1 < x := by
      by_contra hlo
      have := Nat.mul_le_mul_left m (by omega : x ≤ 1)
      omega
    have h2 : 2 ∣ x+1 := by
      by_contra hn
      have hd : 2 ∣ x := by omega
      have := dvd_mul_of_dvd_right hd m
      omega
    obtain ⟨u,hu⟩ := h2
    have hu0 : 0 < u := by omega
    have hux : u < p := by
      have := Nat.mul_le_mul_right x hm
      omega
    refine ⟨u,u*x,p*x,hu0,?_,Nat.mul_lt_mul_of_pos_right hux (by omega),?_⟩
    · simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left h1 hu0
    · apply (clear_denoms hp.pos hu0 (Nat.mul_pos hu0 (by omega)) (Nat.mul_pos hp.pos (by omega))).mpr
      have h3 := congrArg (fun w : ℕ => p*u^2*x*w) hx
      have h4 := congrArg (fun w : ℕ => p^2*u*x*w) hu
      linarith only [h3,h4]

/-- At a prime denominator p > m ≥ 4, every representation involving
a repetition forces one of three elementary congruences. -/
private lemma repetition {m p x z : ℕ} (hm : 4 ≤ m) (hp : p.Prime) (hmp : m < p)
    (hx : 0 < x) (hz : 0 < z)
    (he : (m / p : ℚ) = 1 / x + 1 / x + 1 / z) :
    m ∣ p+1 ∨ m ∣ p+2 ∨ m ∣ p*2+1 := by
  have hc := (clear_denoms hp.pos hx hx hz).mp he
  have hid : m*x*z = p*x + 2*p*z := by
    apply Nat.eq_of_mul_eq_mul_left hx
    linarith only [hc]
  have hpm := hp.coprime_iff_not_dvd.mpr fun h =>
    hmp.not_ge (Nat.le_of_dvd (by omega : 0 < m) h)
  by_cases hpz : p ∣ z
  · obtain ⟨w,rfl⟩ := hpz
    have hw := Nat.pos_of_mul_pos_left hz
    have hw1 := hm.trans (Nat.le_mul_of_pos_right _ hw)
    obtain ⟨k,hk⟩ : ∃ k : ℕ, m*w = k+1 := ⟨m*w-1,by omega⟩
    have heq : k*x = w*(p*2) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      have hh := congrArg (fun t : ℕ => p*x*t) hk
      linarith only [hid,hh]
    have hcw : k.Coprime w := by
      have h := (Nat.coprime_self_add_right (m := k)).mpr (Nat.coprime_one_right k)
      rw [← hk] at h
      exact Nat.Coprime.of_dvd_right (dvd_mul_left _ _) h
    have hdk : k ∣ p*2 := hcw.dvd_of_dvd_mul_left ⟨x,heq.symm⟩
    have hpk : p ∣ k := by
      by_contra hn
      have h2 := (hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hdk
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    obtain ⟨u,rfl⟩ := hpk
    have hu := Nat.dvd_of_mul_dvd_mul_left hp.pos hdk
    rcases (Nat.dvd_prime Nat.prime_two).mp hu with rfl | rfl
    · exact Or.inl ⟨w,by simpa using hk.symm⟩
    · exact Or.inr (Or.inr ⟨w,hk.symm⟩)
  · have hcz := (hp.coprime_iff_not_dvd.mpr hpz).symm
    have hzx : z ∣ x := hcz.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left
      (dvd_mul_left z (2*p))).mpr (by rw [← hid]; exact dvd_mul_left _ _))
    have hpx : p ∣ x := (hp.coprime_iff_not_dvd.mpr hpz).dvd_of_dvd_mul_right
      (hpm.dvd_of_dvd_mul_left (by
        rw [← mul_assoc,hid]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)))
    obtain ⟨k,hk⟩ := hcz.symm.mul_dvd_of_dvd_of_dvd hpx hzx
    have hid' : m*z*k = p*k+2 := by
      rw [hk] at hid
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hz)
      linarith only [hid]
    have hdk : k ∣ 2 := (Nat.dvd_add_iff_right (dvd_mul_left k p)).mpr
      (by rw [← hid']; exact dvd_mul_left _ _)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdk with rfl | rfl
    · exact Or.inr (Or.inl ⟨z,by simpa using hid'.symm⟩)
    · exact Or.inl ⟨z,by omega⟩

/-- A weak representation at a large prime suffices for the strict version. -/
private lemma weak_strict {m p : ℕ} (hm : 4 ≤ m) (hp : p.Prime) (hmp : m < p)
    (h : (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (m / p : ℚ) = 1 / x + 1 / y + 1 / z)) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (m / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := h
  by_cases hxy : x = y
  · subst y
    exact easy_cases hm hp hmp (repetition hm hp hmp hx hz h)
  by_cases hxz : x = z
  · subst z
    exact easy_cases hm hp hmp (repetition hm hp hmp hx hy (h.trans (by ac_rfl)))
  by_cases hyz : y = z
  · subst z
    exact easy_cases hm hp hmp (repetition hm hp hmp hy hx (h.trans (by ac_rfl)))
  rcases lt_or_gt_of_ne hxy with hxy | hxy
  · rcases lt_or_gt_of_ne hyz with hyz | hyz
    · exact ⟨x,y,z,hx,hxy,hyz,h⟩
    · rcases lt_or_gt_of_ne hxz with hxz | hxz
      · exact ⟨x,z,y,hx,hxz,hyz,h.trans (by ac_rfl)⟩
      · exact ⟨z,x,y,hz,hxz,hxy,h.trans (by ac_rfl)⟩
  · rcases lt_or_gt_of_ne hxz with hxz | hxz
    · exact ⟨y,x,z,hy,hxy,hxz,h.trans (by ac_rfl)⟩
    · rcases lt_or_gt_of_ne hyz with hyz | hyz
      · exact ⟨y,z,x,hy,hyz,hxz,h.trans (by ac_rfl)⟩
      · exact ⟨z,y,x,hz,hyz,hxy,h.trans (by ac_rfl)⟩

-- Write x=(p+f)/m, r=x²/s. The two remaining denominators
-- are (px+s)/f and (px+p²r)/f. The second divisibility follows
-- by multiplying the first shifted square by r.
private lemma square_weak {m p : ℕ} (hm : 4 ≤ m) (hp : p.Prime) (hmp : m < p)
    (h : (∃ s f : ℕ, 0 < s ∧ f ∣ p^2+m*s ∧ m^2*s ∣ (p+f)^2)) : (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (m / p : ℚ) = 1 / x + 1 / y + 1 / z) := by
  obtain ⟨s,f,hs,hdiv,hpow⟩ := h
  have hp0 := hp.pos
  have hm0 : 0 < m := by omega
  have hf : 0 < f := Nat.pos_of_dvd_of_pos hdiv (by positivity)
  have hmx := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (dvd_trans (dvd_mul_right (m^2) s) hpow)
  obtain ⟨x,hx⟩ := hmx
  have hx0 : 0 < x := Nat.pos_of_mul_pos_left (hx ▸ Nat.add_pos_left hp0 f : 0 < m*x)
  rw [hx,mul_pow] at hpow
  obtain ⟨r,hr⟩ := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < m^2) hpow
  have hcp : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun h =>
    hmp.not_ge (Nat.le_of_dvd hm0 h)
  have hcf : f.Coprime m := by
    let g := f.gcd m
    have hgf : g ∣ f := Nat.gcd_dvd_left _ _
    have hgm : g ∣ m := Nat.gcd_dvd_right _ _
    have hgp : g ∣ p := (Nat.dvd_add_iff_left hgf).mpr (by
      rw [hx]
      exact dvd_mul_of_dvd_left hgm x)
    exact Nat.eq_one_of_dvd_coprimes hcp hgp hgm
  have hfy : f ∣ p*x+s := by
    apply hcf.dvd_of_dvd_mul_left
    rw [show m*(p*x+s) = p^2 + m*s + p*f by
      have hh := congrArg (fun w : ℕ => p*w) hx
      linarith only [hh]]
    exact dvd_add hdiv (dvd_mul_left _ _)
  have hfz : f ∣ p*x+p^2*r := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right f x)).mpr
    rw [show p*x+p^2*r+f*x = (p^2+m*s)*r by
      have hh := congrArg (fun w : ℕ => x*w) hx
      have hh' := congrArg (fun w : ℕ => m*w) hr
      linarith only [hh,hh']]
    exact dvd_mul_of_dvd_left hdiv _
  obtain ⟨y,hy⟩ := hfy
  obtain ⟨z,hz⟩ := hfz
  have hy0 := Nat.pos_of_mul_pos_left (hy ▸ Nat.add_pos_right (p*x) hs : 0 < f*y)
  have hz0 := Nat.pos_of_mul_pos_left (hz ▸ Nat.add_pos_left (Nat.mul_pos hp0 hx0) _ : 0 < f*z)
  have hid : f*y*z = p*x*(y+z) := by
    apply Nat.eq_of_mul_eq_mul_left hf
    calc
      f*(f*y*z) = (p*x+s)*(p*x+p^2*r) := by rw [hy,hz]; ring
      _ = p*x*((p*x+s)+(p*x+p^2*r)) := by
        have h1 := congrArg (fun w : ℕ => p^2*w) hr
        linarith only [h1]
      _ = f*(p*x*(y+z)) := by rw [hy,hz]; ring
  refine ⟨x,y,z,hx0,hy0,hz0,(clear_denoms hp0 hx0 hy0 hz0).mpr ?_⟩
  rw [← hx]
  linarith only [hid]

private lemma opposite {m p t x a b d : ℕ} (ht : 0 < t) (htp : t < p)
    (hx : m*x = p+t) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hprod : x = a*b*d) (hs : t ∣ a+b) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (m / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨c,hc⟩ := hs
  have hc0 := Nat.pos_of_mul_pos_left (hc ▸ Nat.add_pos_left ha b : 0 < t*c)
  have hp := ht.trans htp
  have hb := ha.trans hab
  have hv : b < p*c := by
    have := Nat.mul_lt_mul_of_pos_right htp hc0
    omega
  have hx0 : 0 < x := by rw [hprod]; positivity
  have hxy : x < p*a*c*d := by
    rw [hprod]
    apply Nat.mul_lt_mul_of_pos_right _ hd
    rw [mul_comm p a,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hv ha
  have hyz := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hab hp) hc0) hd
  refine ⟨x,p*a*c*d,p*b*c*d,hx0,hxy,hyz,?_⟩
  apply (clear_denoms hp hx0 (hx0.trans hxy) ((hx0.trans hxy).trans hyz)).2
  rw [hx,hprod]
  have hid := congrArg (fun w : ℕ => p^2*a*b*c*d^2*w) hc
  linarith only [hid]

-- Common divisors can be cancelled because the shift is a unit modulo x.
private lemma reduce_pair {t x u v r : ℕ} (hx : 0 < x) (hcx : t.Coprime x)
    (hu : u ∣ x) (hv : v ∣ x) (hs : t ∣ r*u+v) :
    ∃ a b d : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ x = a*b*d ∧ t ∣ r*a+b := by
  obtain ⟨a,b,hab,he,hf⟩ := Nat.exists_coprime u v
  have ha := Nat.pos_of_mul_pos_right (he ▸ Nat.pos_of_dvd_of_pos hu hx : 0 < a*u.gcd v)
  have hb := Nat.pos_of_mul_pos_right (hf ▸ Nat.pos_of_dvd_of_pos hv hx : 0 < b*u.gcd v)
  have had : a ∣ x := (show a ∣ u from ⟨_,he⟩).trans hu
  have hbd : b ∣ x := (show b ∣ v from ⟨_,hf⟩).trans hv
  obtain ⟨d,hprod⟩ := hab.mul_dvd_of_dvd_of_dvd had hbd
  have hd := Nat.pos_of_mul_pos_left (hprod ▸ hx : 0 < a*b*d)
  have hcop := Nat.Coprime.of_dvd_right ((Nat.gcd_dvd_left u v).trans hu) hcx
  exact ⟨a,b,d,ha,hb,hd,hprod,hcop.dvd_of_dvd_mul_right
    (by rw [add_mul,mul_assoc,← he,← hf]; exact hs)⟩

private lemma order_pair {t x u v : ℕ} (ht : 3 ≤ t) (hx : 0 < x) (hcx : t.Coprime x)
    (hu : u ∣ x) (hv : v ∣ x) (hs : t ∣ u+v) :
    ∃ a b d : ℕ, 0 < a ∧ a < b ∧ 0 < d ∧ x = a*b*d ∧ t ∣ a+b := by
  obtain ⟨a,b,d,ha,hb,hd,hprod,h⟩ :=
    reduce_pair (r := 1) hx hcx hu hv (by simpa using hs)
  rw [one_mul] at h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact ⟨a,b,d,ha,hlt,hd,hprod,h⟩
  · have had : a ∣ x := ⟨b*d,by rw [hprod,mul_assoc]⟩
    have h2 : t ∣ 2 := (Nat.Coprime.of_dvd_right had hcx).dvd_of_dvd_mul_right
      (by rw [two_mul]; rwa [← heq] at h)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · rw [mul_comm a b] at hprod
    exact ⟨b,a,d,hb,hgt,hd,hprod,by rw [add_comm]; exact h⟩

private lemma pair_solution {m p t x u v : ℕ} (hm : 4 ≤ m) (ht : 3 ≤ t) (htp : t < p)
    (hx : m*x = p+t) (htx : t.Coprime x) (hu : u ∣ x) (hv : v ∣ x)
    (h : t ∣ u+v ∨ t ∣ p*u+v) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (m / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hp : 0 < p := by omega
  have hx0 : 0 < x := Nat.pos_of_mul_pos_left (hx.symm ▸ Nat.add_pos_left hp t : 0 < m*x)
  rcases h with h | h
  · obtain ⟨a,b,d,ha,hab,hd,hprod,hs⟩ := order_pair ht hx0 htx hu hv h
    exact opposite (by omega) htp hx ha hab hd hprod hs
  · obtain ⟨a,b,d,ha,hb,hd,hprod,⟨c,hc⟩⟩ := reduce_pair hx0 htx hu hv h
    have heq : p+t = m*a*b*d := by rw [← hx,hprod]; ring
    have hprod' : m*a*b < 2*p := by
      have := Nat.le_mul_of_pos_right (m*a*b) hd
      omega
    exact typeI hm hp ha hb hprod' (by omega) hc.symm ⟨d,heq⟩ htp

-- The dual shift m*x = p*t+1 gives the first chart after interchanging
-- the roles of the cofactor b and the sum quotient c.
private lemma dual_chart {m p t x a b d : ℕ} (hm : 4 ≤ m) (hp : 0 < p)
    (hx : m*x = p*t+1) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hprod : x = a*b*d) (hs : t ∣ a+b) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (m / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨c,hc⟩ := hs
  have hc0 := Nat.pos_of_mul_pos_left (hc ▸ Nat.add_pos_left ha b : 0 < t*c)
  have hb := ha.trans hab
  have hlow : 4*b ≤ m*x := calc
    _ ≤ m*(a*b*d) := Nat.mul_le_mul hm
      ((Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_right _ hd))
    _ = _ := by rw [hprod]
  have hcp : c < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := t)
    rw [mul_comm t p]
    omega
  have heq : m*a*c*d*b = p*b+(p*a+c) := by
    calc
      _ = (m*x)*c := by rw [hprod]; ring
      _ = _ := by rw [hx]; have hh := congrArg (fun w : ℕ => p*w) hc; linarith only [hh]
  have hlo : p < m*a*c*d := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [heq]
    omega
  obtain ⟨f,hf⟩ : ∃ f, m*a*c*d = p+f := ⟨m*a*c*d-p,by omega⟩
  rw [hf,add_mul] at heq
  have hfb : f*b = p*a+c := by omega
  have hfp : f < p := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [hfb]
    have := Nat.mul_le_mul_left p (show a+1 ≤ b from hab)
    rw [Nat.mul_succ] at this
    omega
  have hprod' : m*a*c < 2*p := by
    have := Nat.le_mul_of_pos_right (m*a*c) hd
    omega
  exact typeI hm hp ha hc0 hprod' (by omega) hfb ⟨d,hf.symm⟩ hfp

-- For t=m*x-1 the p-scaled opposite pair gives the second chart.
private lemma fixed_solution {m p t x u v : ℕ} (hm : 4 ≤ m) (hp : p.Prime)
    (ht : 3 ≤ t) (htp : t < p) (hx : m*x = t+1)
    (htx : t.Coprime x) (hu : u ∣ x) (hv : v ∣ x) (h : t ∣ p*u+v) : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (m / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hx0 : 0 < x := Nat.pos_of_mul_pos_left (hx.symm ▸ Nat.succ_pos t : 0 < m*x)
  obtain ⟨a,b,d,ha,hb,hd,hprod,⟨c,hc⟩⟩ := reduce_pair hx0 htx hu hv h
  have hc0 := Nat.pos_of_mul_pos_left (hc ▸ Nat.add_pos_right (p*a) hb : 0 < t*c)
  have heq : m*a*b*d = 1+t := by rw [← add_comm t,← hx,hprod]; ring
  have hsmall : m*a*b < 2*p := by
    have := Nat.le_mul_of_pos_right (m*a*b) hd
    omega
  rcases lt_trichotomy b c with hlt | he | hgt
  · exact typeII hm hp.pos ha hb hsmall hc.symm ⟨d,heq.symm⟩ hlt
  · rw [← he] at hc
    have hdiv : p ∣ (t-1)*b := ⟨a,by rw [Nat.sub_mul,one_mul]; omega⟩
    rcases hp.dvd_mul.mp hdiv with h1 | h2
    · have := Nat.le_of_dvd (by omega : 0 < t-1) h1
      omega
    · exact (below hm ha hsmall).1.not_ge (Nat.le_of_dvd hb h2) |>.elim
  · have h4 : 4 ≤ m*a*c*d := hm.trans ((Nat.le_mul_of_pos_right _ ha).trans
      ((Nat.le_mul_of_pos_right _ hc0).trans (Nat.le_mul_of_pos_right _ hd)))
    obtain ⟨f,hf⟩ : ∃ f, m*a*c*d = 1+f := ⟨m*a*c*d-1, by omega⟩
    have heq' : f*b = p*a+c := by
      have h1 := congrArg (fun w : ℕ => w*c) heq
      have h2 := congrArg (fun w : ℕ => w*b) hf
      linarith only [h1,h2,hc]
    have hsmall' := (Nat.mul_le_mul_left (m*a) hgt.le).trans_lt hsmall
    exact typeII hm hp.pos ha hc0 hsmall' heq' ⟨d,hf.symm⟩ hgt

private lemma shift_coprime {t x y m : ℕ} (h : m*x = y*t+1) : t.Coprime x := by
  have hu : t.Coprime (m*x) := by
    rw [h,add_comm]
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right t)
  exact (Nat.coprime_mul_iff_right.mp hu).2

-- An inverse theorem for the residues of divisors, with multiplicity.
-- H can be taken to be the stabilizer of the divisor residues S.
-- The extra coset comes from -pS when p does not stabilize S.
def H1 : Prop :=
  ∀ t x p : ℕ, 3 ≤ t → 0 < x → t.Coprime x → t.Coprime p →
    (∀ u v : ℕ, u ∣ x → v ∣ x → ¬ t ∣ u+v ∧ ¬ t ∣ p*u+v) →
    ∃ H : Finset ℕ,
      1 ∈ H ∧ (∀ a ∈ H, a < t ∧ t.Coprime a) ∧
      (∀ a ∈ H, ∀ b ∈ H, a*b%t ∈ H) ∧
      t-1 ∉ H ∧ (t-1)*p%t ∉ H ∧
      (2 * ((x.primeFactorsList.filter (fun q => decide (q%t ∉ H))).length + 1) +
        (if p%t ∈ H then 0 else 1)) * H.card ≤ Nat.totient t

-- The arithmetic question only concerns primes exhibiting concentration in
-- each of three families. Here r indexes the excluded translate -r*S.
-- For the third family, where x itself is small, retain exact divisor
-- tests up to the square of the binary length of p. They detect solutions
-- even when the singleton subgroup already satisfies the bound.
-- A single divisor f of a shifted square suffices in both types. The
-- conclusion is expressed entirely in terms of natural divisibility.
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    (∀ t x r : ℕ, 0 < t → t < p →
      ((m*x = p+t ∧ r = p) ∨ (m*x = p*t+1 ∧ r = 1) ∨ (m*x = t+1 ∧ r = p)) →
      3 ≤ t ∧ ∃ H : Finset ℕ,
        1 ∈ H ∧ (∀ a ∈ H, a < t ∧ t.Coprime a) ∧
        (∀ a ∈ H, ∀ b ∈ H, a*b%t ∈ H) ∧
        t-1 ∉ H ∧ (t-1)*r%t ∉ H ∧
        (2 * ((x.primeFactorsList.filter (fun q => decide (q%t ∉ H))).length + 1) +
          (if r%t ∈ H then 0 else 1)) * H.card ≤ Nat.totient t) →
    (∀ t x u v : ℕ, 0 < t → t < p → t ≤ (Nat.log 2 p + 1)^2 →
      m*x = t+1 → u ∣ x → v ∣ x → ¬ t ∣ p*u+v) →
    ∃ s f : ℕ, 0 < s ∧ f ∣ p^2+m*s ∧ m^2*s ∣ (p+f)^2

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2.H1 := by
  intro h1 h2 m hm
  obtain ⟨P,hP⟩ := h2 m hm
  refine ⟨max P (m+1),?_⟩
  intro p hp hlarge
  obtain ⟨hpP,hpm⟩ := max_le_iff.mp hlarge
  by_contra hn
  have hit := hP p hp hpP
  apply hn
  apply weak_strict hm hp hpm
  apply square_weak hm hp hpm
  refine hit ?_ ?_
  case refine_2 =>
    intro t x u v ht htp _ hx hu hv h
    have h4 := Nat.mul_le_mul_right x hm
    have ht3 : 3 ≤ t := by
      have hx0 : 0 < x := Nat.pos_of_mul_pos_left (hx.symm ▸ Nat.succ_pos t : 0 < m*x)
      omega
    have hcx : t.Coprime x := shift_coprime (y := 1) (by simpa using hx)
    exact hn (fixed_solution hm hp ht3 htp hx hcx hu hv h)
  intro t x r ht htp hcase
  rcases hcase with ⟨hx,hr⟩ | ⟨hx,hr⟩ | ⟨hx,hr⟩ <;> subst r
  · have hx0 : 0 < x := Nat.pos_of_mul_pos_left (hx.symm ▸ Nat.add_pos_left hp.pos t : 0 < m*x)
    have ht3 : 3 ≤ t := by
      by_contra hlow
      have hd : t ∣ p+1 := by
        have := hp.eq_two_or_odd
        rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl <;> omega
      obtain ⟨v,hv⟩ := hd
      apply hn
      apply typeI (A := 1) (B := 1) (v := v) hm hp.pos (by decide) (by decide)
        (by simp; omega) ht (by simpa using hv.symm) _ htp
      exact ⟨x,by simpa using hx.symm⟩
    have hcp : t.Coprime p := (hp.coprime_iff_not_dvd.mpr fun h =>
      htp.not_ge (Nat.le_of_dvd ht h)).symm
    have hxp : x < p := by
      have := Nat.mul_le_mul_right x hm
      omega
    have hcx : t.Coprime x := by
      have hpx : p.Coprime x := hp.coprime_iff_not_dvd.mpr fun h =>
        hxp.not_ge (Nat.le_of_dvd hx0 h)
      let g := t.gcd x
      have hgt : g ∣ t := Nat.gcd_dvd_left _ _
      have hgx : g ∣ x := Nat.gcd_dvd_right _ _
      have hgp : g ∣ p := (Nat.dvd_add_iff_left hgt).mpr (by
        rw [← hx]
        exact dvd_mul_of_dvd_right hgx m)
      exact Nat.eq_one_of_dvd_coprimes hpx hgp hgx
    refine ⟨ht3,h1 t x p ht3 hx0 hcx hcp ?_⟩
    intro u v hu hv
    exact ⟨fun h => hn (pair_solution hm ht3 htp hx hcx hu hv (Or.inl h)),
      fun h => hn (pair_solution hm ht3 htp hx hcx hu hv (Or.inr h))⟩
  · have hx0 : 0 < x := Nat.pos_of_mul_pos_left (hx.symm ▸ Nat.succ_pos (p*t) : 0 < m*x)
    have ht3 : 3 ≤ t := by
      by_contra hlo
      have hxt : 1 < x := by
        have := Nat.le_mul_of_pos_right p ht
        by_contra hle
        rw [show x = 1 by omega,mul_one] at hx
        omega
      have hdiv : t ∣ 1+x := by
        rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
        · exact one_dvd _
        · have hnot : ¬ 2 ∣ x := fun h => by
            have := dvd_mul_of_dvd_right h m
            rw [hx] at this
            omega
          omega
      exact hn (dual_chart hm hp.pos hx (by decide : 0 < 1) hxt (by decide : 0 < 1)
        (by simp) hdiv)
    have hcx := shift_coprime hx
    refine ⟨ht3,h1 t x 1 ht3 hx0 hcx (Nat.coprime_one_right t) ?_⟩
    intro u v hu hv
    have hno : ¬ t ∣ u+v := by
      intro h
      obtain ⟨a,b,d,ha,hab,hd,hprod,hs⟩ := order_pair ht3 hx0 hcx hu hv h
      exact hn (dual_chart hm hp.pos hx ha hab hd hprod hs)
    exact ⟨hno,by simpa using hno⟩
  · have hx0 : 0 < x := Nat.pos_of_mul_pos_left (hx.symm ▸ Nat.succ_pos t : 0 < m*x)
    have h4 := Nat.mul_le_mul_right x hm
    have ht3 : 3 ≤ t := by omega
    have hcp : t.Coprime p := (hp.coprime_iff_not_dvd.mpr fun h =>
      htp.not_ge (Nat.le_of_dvd ht h)).symm
    have hcx : t.Coprime x := shift_coprime (y := 1) (by simpa using hx)
    refine ⟨ht3,h1 t x p ht3 hx0 hcx hcp ?_⟩
    intro u v hu hv
    refine ⟨?_,fun h => hn (fixed_solution hm hp ht3 htp hx hcx hu hv h)⟩
    intro hd
    have hu0 := Nat.pos_of_dvd_of_pos hu hx0
    have := Nat.le_of_dvd (Nat.add_pos_left hu0 v) hd
    have hu' := Nat.le_of_dvd hx0 hu
    have hv' := Nat.le_of_dvd hx0 hv
    omega

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1
