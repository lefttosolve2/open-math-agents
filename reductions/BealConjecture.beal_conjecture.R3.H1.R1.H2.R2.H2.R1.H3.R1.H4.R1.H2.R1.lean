import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1
import Mathlib

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H2_R1

private theorem shared_cubic_gap_prime {a s q : ℕ} (hcop : a.Coprime s)
    (hq : q.Prime) (hs : q ∣ s) (hf : q ∣ 3*a^2+3*a*s+s^2) : q = 3 := by
  have rem : q ∣ 3*a*s + s^2 := dvd_add (dvd_mul_of_dvd_right hs _) (dvd_pow hs (by decide))
  have hd := (Nat.dvd_add_left rem).mp (by simpa only [add_assoc] using hf)
  rcases hq.dvd_mul.mp hd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
  · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, hq.dvd_of_dvd_pow h, hs⟩) hcop)

private theorem fourth_roots_of_product {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^4) :
    ∃ u v : ℕ, s=u^4 ∧ f=v^4 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (4:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

/-- The two quartic factorizations, with exactly one 3 in the quadratic
factor in the ramified branch. The signs in the difference of cubes make
the statement apply directly to a mixed (3,4,3) Beal signature. -/
theorem cube_gap_quartic_descent {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
      ((¬ 3 ∣ c-a ∧ c-a = u^4 ∧ c^2+c*a+a^2 = v^4 ∧ b=u*v) ∨
       (3 ∣ c-a ∧ c-a = 27*u^4 ∧ c^2+c*a+a^2 = 3*v^4 ∧ b=3*u*v ∧ ¬ 3 ∣ v)) := by
  have hac : a < c := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 3
    have pos := Nat.pow_pos hb (n := 4)
    omega
  let s := c-a
  have hs : 0 < s := Nat.sub_pos_of_lt hac
  have cform : c = a+s := by dsimp [s]; omega
  let F := 3*a^2+3*a*s+s^2
  have hf : F = c^2+c*a+a^2 := by rw [cform]; dsimp [F]; ring
  have fac : s*F=b^4 := by
    dsimp [F]
    rw [cform] at eqn
    nlinarith
  have hcop' : a.Coprime s := by
    by_contra h
    obtain ⟨q,hq,hqa,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,cform ▸ dvd_add hqa hqs⟩) hcop
  by_cases h3 : 3 ∣ s
  · obtain ⟨k,hk⟩ := h3
    have h3 : 3 ∣ s := ⟨k,hk⟩
    let G := a^2+3*a*k+3*k^2
    have hg : F=3*G := by dsimp [F,G]; rw [hk]; ring
    have h3a : ¬ 3 ∣ a := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h h3) hcop'
    have h3g : ¬ 3 ∣ G := by
      intro h
      have rem : 3 ∣ 3*a*k+3*k^2 := by use a*k+k^2; ring
      have hd := (Nat.dvd_add_left rem).mp (by simpa [G, add_assoc] using h)
      exact h3a ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
    have cg : (3*s).Coprime G := by
      by_contra h
      obtain ⟨q,hq,hq3s,hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply h3g
      have eq : q=3 := by
        rcases hq.dvd_mul.mp hq3s with hd | hd
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd
        · have hqF : q ∣ F := hg ▸ dvd_mul_of_dvd_right hqg 3
          exact shared_cubic_gap_prime hcop' hq hd hqF
      exact eq ▸ hqg
    have fac' : (3*s)*G=b^4 := by rw [← fac,hg]; ring
    obtain ⟨U,v,hs4,hv,hb'⟩ := fourth_roots_of_product cg fac'
    have h3U : 3 ∣ U := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hs4 ▸ dvd_mul_right 3 s)
    obtain ⟨u,hu⟩ := h3U
    have hs' : s=27*u^4 := by rw [hu] at hs4; nlinarith
    have hF' : F = 3*v^4 := hg.trans (congrArg (fun z => 3*z) hv)
    have cop : u.Coprime v := by
      by_contra h
      obtain ⟨q,hq,hqu,hqv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hqU : q ∣ U := hu ▸ dvd_mul_of_dvd_right hqu 3
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq, hs4 ▸ dvd_pow hqU (by decide),
        hv ▸ dvd_pow hqv (by decide)⟩) cg
    have hb'' : b=3*u*v := by rw [hb',hu]
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inr ⟨h3,hs',hf.symm.trans hF',hb'',
      fun h => h3g (hv ▸ dvd_pow h (by decide))⟩⟩
  · have cg : s.Coprime F := by
      by_contra h
      obtain ⟨q,hq,hqs,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact h3 (shared_cubic_gap_prime hcop' hq hqs hqf ▸ hqs)
    obtain ⟨u,v,hu,hv,hb'⟩ := fourth_roots_of_product cg fac
    have cop : u.Coprime v := by
      rw [hu,hv] at cg
      simpa only [Nat.coprime_pow_left_iff (by decide : 0 < 4),
        Nat.coprime_pow_right_iff (by decide : 0 < 4)] using cg
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inl ⟨h3,hu,hf.symm.trans hv,hb'⟩⟩

private theorem no_even_unramified_quartic_cover {k v t : ℕ} (ht : 0 < t)
    (hcop : k.Coprime v) (hvo : Odd v) (hk3 : ¬ 3 ∣ k) :
    v^4 ≠ (8*k^4)^2 + 3*t^2 := by
  intro eqn
  let M := 8*k^4
  have lt : M < v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    dsimp [M] at h
    nlinarith
  let f := v^2-M
  let g := v^2+M
  have sub : f+M=v^2 := Nat.sub_add_cancel lt.le
  have sum : f+g=2*v^2 := by dsimp [g]; omega
  have diff : f+2*M=g := by dsimp [g]; omega
  have prod : f*g=3*t^2 := by
    change f*(v^2+M)=_
    change v^4=M^2+3*t^2 at eqn
    nlinarith [congrArg (fun x : ℕ => x*(v^2+M)) sub]
  have copfg : f.Coprime g := by
    by_contra h
    obtain ⟨q,hq,hf,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have dsum : q ∣ 2*v^2 := sum ▸ dvd_add hf hg
    have ddiff : q ∣ 2*M := (Nat.dvd_add_iff_right hf).mpr (diff ▸ hg)
    by_cases q2 : q ∣ 2
    · have qeq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp q2
      subst q
      have em : 2 ∣ M := ⟨4*k^4, by dsimp [M]; ring⟩
      exact (hvo.pow (n := 2)).not_two_dvd_nat ((Nat.dvd_add_left em).mp hg)
    · have hqv := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp dsum).resolve_left q2)
      have hqm : q ∣ M := (hq.dvd_mul.mp ddiff).resolve_left q2
      have hq8 : ¬ q ∣ 8 := fun h => q2 (hq.dvd_of_dvd_pow (n := 3) h)
      have hqk := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hqm).resolve_left hq8)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqk,hqv⟩) hcop
  have kunit : (k : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k 3).mp hk3
  have sq_unit : ∀ w : ZMod 3, w ≠ 0 → w^2=1 := by decide
  have km4 : (k : ZMod 3)^4=1 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, sq_unit _ kunit, one_pow]
  have hM : (M : ZMod 3)=2 := by dsimp [M]; push_cast; rw [km4]; decide
  have zz := congrArg (fun n : ℕ => (n : ZMod 3)) eqn
  push_cast at zz
  rw [km4] at zz
  have vv : (v : ZMod 3) ≠ 0 := by
    intro hv
    rw [hv] at zz
    norm_num at zz
    revert zz
    generalize (t : ZMod 3) = z
    decide +revert
  have hfg := congrArg (fun n : ℕ => (n : ZMod 3)) sub
  push_cast at hfg
  rw [hM, sq_unit _ vv] at hfg
  have f2 : (f : ZMod 3) = 2 :=
    (by decide : ∀ z : ZMod 3, z+2=1 → z=2) _ hfg
  have g3 : 3 ∣ g := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (((v^2+M : ℕ) : ZMod 3)) = 0
    push_cast
    rw [hM, sq_unit _ vv]
    decide
  obtain ⟨G,hG⟩ := g3
  have cop' : f.Coprime G := copfg.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have he : f*G=t^2 := by rw [hG] at prod; nlinarith
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop'.gcd_eq_one) he
  rw [hw] at f2
  push_cast at f2
  exact (by decide : ∀ z : ZMod 3, z^2 ≠ 2) _ f2

/-- A positive primitive even unramified quartic cover is impossible. -/
theorem even_unramified_quartic_factor_impossible {k v t : ℕ} (ht : 0<t)
    (cop : k.Coprime v) (vo : Odd v) (k3 : ¬3∣k) :
    v^4 ≠ (8*k^4)^2+3*t^2 :=
  no_even_unramified_quartic_cover ht cop vo k3

/-- If the primitive endpoints have even difference, the ramified branch
is compulsory. This follows by factoring the unramified quartic cover
over the integers and using the impossible square class 2 modulo 3. -/
theorem even_cube_gap_forces_three {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) (heven : 2 ∣ c-a) : 3 ∣ c-a := by
  obtain ⟨u,v,hu,hv,hcopuv,h | h⟩ := cube_gap_quartic_descent hb hcop eqn
  · obtain ⟨hn,hs,hf,_⟩ := h
    have eu := Nat.prime_two.dvd_of_dvd_pow (hs ▸ heven : 2 ∣ u^4)
    obtain ⟨k,hk⟩ := eu
    have he' : 2 ∣ u := ⟨k,hk⟩
    have vo : Odd v := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) he' (even_iff_two_dvd.mp he)) hcopuv
    have k3 : ¬ 3 ∣ k := fun hd => hn (hs ▸ dvd_pow (hk ▸ dvd_mul_of_dvd_right hd 2) (by decide))
    have ac : a < c := by
      by_contra! hh
      have hle := Nat.pow_le_pow_left hh 3
      have pos := Nat.pow_pos hb (n := 4)
      omega
    have cf : c=a+u^4 := by omega
    have pos : 0 < a+8*k^4 := by
      have kk : 0 < k := by omega
      positivity
    apply False.elim
    apply no_even_unramified_quartic_cover pos
      (hcopuv.coprime_dvd_left (hk ▸ dvd_mul_left _ _)) vo k3
    rw [cf, hk] at hf
    nlinarith
  · exact h.1

/-- Exact descent to two binary quartic covers. The auxiliary integer
c+a must have the displayed square, so a point on a cover retains the
original scale and recovers the candidate equation in the reverse direction. -/
theorem cube_gap_quartic_covers_iff {a b c : ℕ} (hb : 0 < b) (hac : a < c)
    (hcop : a.Coprime c) : a^3+b^4=c^3 ↔
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
    ((Odd u ∧ ¬ 3 ∣ u ∧ c-a=u^4 ∧ 4*v^4=u^8+3*(c+a)^2 ∧ b=u*v) ∨
     (¬ 3 ∣ v ∧ c-a=27*u^4 ∧ 4*v^4=(c+a)^2+243*u^8 ∧ b=3*u*v)) := by
  constructor
  · intro he
    obtain ⟨u,v,hu,hv,cop,branches⟩ := cube_gap_quartic_descent hb hcop he
    refine ⟨u,v,hu,hv,cop,?_⟩
    rcases branches with ⟨h3,hs,hf,hm⟩ | ⟨_,hs,hf,hm,h3⟩
    · have hodd : Odd u := by
        apply Nat.not_even_iff_odd.mp
        intro e
        exact h3 (even_cube_gap_forces_three hb hcop he
          (hs ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)))
      have cf : c=a+u^4 := by omega
      exact Or.inl ⟨hodd,fun h => h3 (hs ▸ dvd_pow h (by decide)),hs,by
        rw [cf] at hf ⊢; nlinarith,hm⟩
    · have cf : c=a+27*u^4 := by omega
      exact Or.inr ⟨h3,hs,by rw [cf] at hf ⊢; nlinarith,hm⟩
  · rintro ⟨u,v,_,_,_,(⟨_,_,hs,hf,hb'⟩ | ⟨_,hs,hf,hb'⟩)⟩
    · have cf : c=a+u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]
    · have cf : c=a+27*u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]

private theorem separate_coprime_octics {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^8) :
    ∃ u v : ℕ, s=u^8 ∧ f=v^8 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (8:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

lemma three_twisted_octics {x y u : ℕ} (hcop : x.Coprime y) (h3 : ¬ 3 ∣ x)
    (he : x*y = 243*u^8) :
    ∃ s t : ℕ, x=s^8 ∧ y=243*t^8 ∧ u=s*t ∧ s.Coprime t := by
  have cop3 : x.Coprime 3 := Nat.Coprime.symm ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3)
  have cop' : x.Coprime (27*y) := (cop3.pow_right 3).mul_right hcop
  have adj : x*(27*y)=(3*u)^8 := by nlinarith [congrArg (fun n : ℕ => 27*n) he]
  obtain ⟨s,T,hx,hy,hu⟩ := separate_coprime_octics cop' adj
  have dd : 3 ∣ T := (by decide : Nat.Prime 3).dvd_of_dvd_pow
    (hy ▸ show 3 ∣ 27*y from ⟨9*y,by ring⟩)
  obtain ⟨t, ht⟩ := dd
  rw [ht] at hy hu
  have hy' : y=243*t^8 := by nlinarith
  refine ⟨s,t,hx,hy',by nlinarith,?_⟩
  by_contra bad
  obtain ⟨q,hq,hqs,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hx ▸ dvd_pow hqs (by decide),
    hy' ▸ dvd_mul_of_dvd_right (dvd_pow hqt (by decide)) 243⟩) hcop

/-- On the odd ramified branch, coprime factorization of the quartic
produces a binary octic, including the square class of its scale. -/
theorem odd_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (huo : Odd u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v)
    (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
      ((2*v^2-d=s^8 ∧ 2*v^2+d=243*t^8) ∨ (2*v^2+d=s^8 ∧ 2*v^2-d=243*t^8)) := by
  have lt : d<2*v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos hu (n := 8)
    nlinarith
  let L := 2*v^2-d
  let R := 2*v^2+d
  have sub : L+d=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have prod : L*R=243*u^8 := by
    change L*(2*v^2+d)=_
    nlinarith [congrArg (fun n : ℕ => n*(2*v^2+d)) sub]
  have copLR : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sum ▸ dvd_add hL hR
    have hd' : q ∣ 243*u^8 := prod ▸ dvd_mul_of_dvd_left hL R
    rcases hq.dvd_mul.mp hd with h4 | hv
    · have h2 : q ∣ 2 := hq.dvd_of_dvd_pow (n := 2) h4
      have qe := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
      subst q
      exact ((by decide : Odd 243).mul (huo.pow (n:=8))).not_two_dvd_nat hd'
    · have hqv := hq.dvd_of_dvd_pow hv
      rcases hq.dvd_mul.mp hd' with h243 | hqu
      · have h3' : q ∣ 3 := hq.dvd_of_dvd_pow (n:=5) h243
        exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h3' ▸ hqv)
      · exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨q,hq,hq.dvd_of_dvd_pow hqu,hqv⟩) hc
  have build {x y : ℕ} (co : x.Coprime y) (hx3 : ¬ 3 ∣ x)
      (fac : x*y=243*u^8) (su : x+y=4*v^2) :
      ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
        x=s^8 ∧ y=243*t^8 := by
    obtain ⟨s,t,hs,ht,hu',cst⟩ := three_twisted_octics co hx3 fac
    have pos : 0<s ∧ 0<t := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨s,t,pos.1,pos.2,cst,hu',by rw [← hs,← ht,su]; ring,hs,ht⟩
  by_cases hL : 3 ∣ L
  · have hR : ¬ 3 ∣ R := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) hL h) copLR
    obtain ⟨s,t,hs,ht,cst,eq,he,hR',hL'⟩ := build copLR.symm hR
      ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inr ⟨hR',hL'⟩⟩
  · obtain ⟨s,t,hs,ht,cst,eq,he,hL',hR'⟩ := build copLR hL prod sum
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inl ⟨hL',hR'⟩⟩

/-- At the odd ramified primitive gaps the rational square X=(s/t)² lies
on the explicit genus-two quotient Y²=X⁵+243X of a binary octic. Both
coordinates are reconstructed from the integer factors. -/
theorem odd_ramified_gap_genus_two {a b c : ℕ} (hb : 0<b) (hcop : a.Coprime c)
    (he : a^3+b^4=c^3) (h3 : 3 ∣ c-a) (ho : Odd (c-a)) :
    ∃ s t v : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ c-a=27*(s*t)^4 ∧ b=3*(s*t)*v ∧
      (2*v)^2=s^8+243*t^8 ∧
      let X := ((s:ℚ)/t)^2
      let Y := ((s:ℚ)/t)*(2*(v:ℚ)/t^4)
      Y^2=X^5+243*X := by
  have ac : a<c := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 3
    have pos := Nat.pow_pos hb (n:=4)
    omega
  obtain ⟨u,v,hu,_,cop,h | ⟨hv3,hs,curve,bval⟩⟩ := (cube_gap_quartic_covers_iff hb ac hcop).mp he
  · exact False.elim (h.2.1 ((by decide : Nat.Prime 3).dvd_of_dvd_pow (h.2.2.1 ▸ h3)))
  have uodd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact ho.not_two_dvd_nat (hs ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 27)
  obtain ⟨s,t,hs0,ht0,cst,hu',octic,_⟩ := odd_ramified_cube_gap_octic hu uodd hv3 cop curve
  refine ⟨s,t,v,hs0,ht0,cst,hu' ▸ hs,hu' ▸ bval,octic,?_⟩
  have hq : (2*(v:ℚ))^2=(s:ℚ)^8+243*(t:ℚ)^8 := by exact_mod_cast octic
  have t0 : (t:ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
  dsimp only
  field_simp [t0]
  linear_combination hq



private theorem even_twisted_octic_factors {E O k v : ℕ} (cop : E.Coprime O)
    (ho : Odd O) (fac : E*O=3888*k^8) (sum : E+O=v^2) :
    ∃ s t : ℕ, s.Coprime t ∧ k=s*t ∧ v^2=s^8+3888*t^8 := by
  have cop16 : (16:ℕ).Coprime O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).pow_left 4
  have ed : 16 ∣ E := cop16.dvd_of_dvd_mul_right
    (fac ▸ show 16 ∣ 3888*k^8 from ⟨243*k^8,by ring⟩)
  obtain ⟨W,hW⟩ := ed
  have copW : W.Coprime O := cop.coprime_dvd_left (hW ▸ dvd_mul_left _ _)
  have prod : W*O=243*k^8 := by rw [hW] at fac; nlinarith
  by_cases h3 : 3 ∣ W
  · have no3 : ¬ 3 ∣ O := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h) copW
    obtain ⟨s,t,hs,ht,hk,hct⟩ := three_twisted_octics copW.symm no3 ((mul_comm ..).trans prod)
    exact ⟨s,t,hct,hk,by rw [hW,hs,ht] at sum; nlinarith⟩
  · obtain ⟨s,t,hs,ht,hk,_⟩ := three_twisted_octics copW h3 prod
    have tOdd : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact ho.not_two_dvd_nat (ht ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 243)
    obtain ⟨j,hj⟩ := tOdd
    have sq := congrArg (fun n : ℕ => (n : ZMod 16)) sum
    rw [hW,hs,ht,hj] at sq
    push_cast at sq
    rw [show (16:ZMod 16)=0 by decide,zero_mul,zero_add] at sq
    exact False.elim ((by decide : ∀ j v : ZMod 16, 243*(2*j+1)^8 ≠ v^2) _ _ sq)

/-- The ramified cover with even u has a second binary octic, with a
different coefficient at 2. The other possible distribution of the factors
2 and 3 is impossible modulo 16. -/
theorem even_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (heven : 2 ∣ u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v) (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=2*(s*t) ∧ v^2=s^8+3888*t^8 := by
  obtain ⟨k,hk⟩ := heven
  have hku : k ∣ u := hk ▸ dvd_mul_left _ _
  have hvodd : Odd v := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ⟨k,hk⟩ (even_iff_two_dvd.mp e)) hc
  have hd2 : 2 ∣ d := by
    apply Nat.prime_two.dvd_of_dvd_pow (n:=2)
    have evenU : 2 ∣ 243*u^8 := dvd_mul_of_dvd_right (dvd_pow (show 2 ∣ u from ⟨k,hk⟩) (by decide)) 243
    exact (Nat.dvd_add_left evenU).mp (eqn ▸ show 2 ∣ 4*v^4 from ⟨2*v^4,by ring⟩)
  obtain ⟨W,hW⟩ := hd2
  have hQ : v^4=W^2+15552*k^8 := by rw [hk,hW] at eqn; nlinarith
  have Wodd : Odd W := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have two : 2 ∣ W^2 := dvd_pow (even_iff_two_dvd.mp e) (by decide)
    have fac : 2 ∣ 15552*k^8 := ⟨7776*k^8,by ring⟩
    exact (hvodd.pow (n:=4)).not_two_dvd_nat (hQ ▸ dvd_add two fac)
  have le : W ≤ v^2 := by
    by_contra! lt
    have hlt := Nat.pow_lt_pow_left lt (by decide : (2:ℕ)≠0)
    rw [← pow_mul] at hlt
    change v^4<W^2 at hlt
    omega
  have odd1 := Nat.odd_iff.mp Wodd
  have odd2 := Nat.odd_iff.mp (hvodd.pow (n:=2))
  have evenGap : 2 ∣ v^2-W := by omega
  obtain ⟨L,hL⟩ := evenGap
  let R := L+W
  have sum : L+R=v^2 := by dsimp [R]; omega
  have prod : L*R=3888*k^8 := by dsimp [R]; dsimp [R] at sum; nlinarith [congrArg (fun n : ℕ => n^2) sum]
  have cop : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hqL,hqR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hqv := hq.dvd_of_dvd_pow (sum ▸ dvd_add hqL hqR : q ∣ v^2)
    have hd : q ∣ 3888*k^8 := prod ▸ dvd_mul_of_dvd_left hqL R
    rcases hq.dvd_mul.mp hd with h3888 | hqk
    · change q ∣ 2^4*3^5 at h3888
      rcases hq.dvd_mul.mp h3888 with h2 | h3'
      · have qt := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        exact hvodd.not_two_dvd_nat (qt ▸ hqv)
      · have qt := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h3')
        exact h3 (qt ▸ hqv)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,(hq.dvd_of_dvd_pow hqk).trans hku,hqv⟩) hc
  have found : ∃ s t : ℕ, s.Coprime t ∧ k=s*t ∧ v^2=s^8+3888*t^8 := by
    by_cases hO : Odd R
    · exact even_twisted_octic_factors cop hO prod sum
    · have oddR : ¬R%2=1 := fun h => hO (Nat.odd_iff.mpr h)
      have oddL : Odd L := Nat.odd_iff.mpr (by omega)
      exact even_twisted_octic_factors cop.symm oddL ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
  obtain ⟨s,t,copST,hk',octic⟩ := found
  have pos : 0<s ∧ 0<t := by
    constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
  exact ⟨s,t,pos.1,pos.2,copST,hk ▸ hk' ▸ rfl,octic⟩

private theorem bruin_point_of_octic {s t z k : ℕ} (hs : 0<s) (ht : 0<t)
    (hz : 0<z) (hk : 0<k) (eqn : z^2=s^8+3*k^4*t^8) :
    ∃ X Y : ℚ, 0<X ∧ 0<Y ∧ Y^2=(k:ℚ)*X*(X^4+3) := by
  let U : ℚ := (s:ℚ)/t
  let V : ℚ := (z:ℚ)/t^4
  have t0 : (t:ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have k0 : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have uv : V^2=U^8+3*(k:ℚ)^4 := by
    dsimp [V,U]
    field_simp [t0]
    exact_mod_cast (show z^2 = s^8+t^8*3*k^4 by rw [eqn]; ring)
  have u0 : 0<U := by dsimp [U]; positivity
  have v0 : 0<V := by dsimp [V]; positivity
  refine ⟨U^2/k,U*V/k^2,by positivity,by positivity,?_⟩
  rw [div_pow,mul_pow,uv]
  field_simp [k0]

/-- Every solution in the 3-divisible branch gives a positive affine point
on one of Bruin's two genus-two curves C₁, C₂, from section 3 of
"On Powers as Sums of Two Cubes" (ANTS 2000). His global determination
of the rational points is a separate result. -/
theorem ramified_cube_gap_bruin_curve {a b c : ℕ} (hb : 0<b) (hc : a.Coprime c)
    (eqn : a^3+b^4=c^3) (h3 : 3 ∣ c-a) :
    ∃ k : ℕ, (k=3 ∨ k=6) ∧ ∃ X Y : ℚ, 0<X ∧ 0<Y ∧ Y^2=(k:ℚ)*X*(X^4+3) := by
  have ac : a<c := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 3
    have pos := Nat.pow_pos hb (n:=4)
    omega
  obtain ⟨u,v,hu,hv,cop,h | ⟨hv3,_,curve,_⟩⟩ := (cube_gap_quartic_covers_iff hb ac hc).mp eqn
  · exact False.elim (h.2.1 ((by decide : Nat.Prime 3).dvd_of_dvd_pow (h.2.2.1 ▸ h3)))
  by_cases uodd : Odd u
  · obtain ⟨s,t,hs,ht,_,_,octic,_⟩ := odd_ramified_cube_gap_octic hu uodd hv3 cop curve
    refine ⟨3,Or.inl rfl,bruin_point_of_octic hs ht (by omega : 0<2*v) (by decide : 0<3) ?_⟩
    convert octic using 1
    norm_num
  · have even := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp uodd)
    obtain ⟨s,t,hs,ht,_,_,octic⟩ := even_ramified_cube_gap_octic hu even hv3 cop curve
    refine ⟨6,Or.inr rfl,bruin_point_of_octic hs ht hv (by decide : 0<6) ?_⟩
    convert octic using 1
    norm_num

private theorem no_negative_sextic_integral {m n w : ℤ} (primitive : ¬ (2 ∣ m ∧ 2 ∣ n)) :
    w^2 ≠ 20*m^3*n^3+8*n^6-m^6 := by
  intro he
  rcases Int.even_or_odd m with hm | ⟨j,hj⟩
  · obtain ⟨j,hj⟩ := even_iff_two_dvd.mp hm
    have hn : Odd n := by
      rcases Int.even_or_odd n with hn | hn
      · exact False.elim (primitive ⟨⟨j,hj⟩,even_iff_two_dvd.mp hn⟩)
      · exact hn
    obtain ⟨l,hl⟩ := hn
    have localEq := congrArg (fun z : ℤ => (z : ZMod 16)) he
    rw [hj,hl] at localEq
    push_cast at localEq
    have value : ∀ j l : ZMod 16,
        20*(2*j)^3*(2*l+1)^3+8*(2*l+1)^6-(2*j)^6=8 := by decide
    rw [value] at localEq
    exact (by decide : ∀ w : ZMod 16, w^2 ≠ 8) _ localEq
  · have localEq := congrArg (fun z : ℤ => (z : ZMod 4)) he
    rw [hj] at localEq
    push_cast at localEq
    have value : ∀ j n : ZMod 4,
        20*(2*j+1)^3*n^3+8*n^6-(2*j+1)^6=3 := by decide
    rw [value] at localEq
    exact (by decide : ∀ w : ZMod 4, w^2 ≠ 3) _ localEq

/-- Bruin's negative sextic C₄ has no affine rational point. -/
theorem bruin_negative_sextic_empty (x y : ℚ) : y^2 ≠ 20*x^3+8-x^6 := by
  intro he
  let m := x.num
  let n : ℤ := x.den
  have n0 : (n:ℚ) ≠ 0 := by dsimp [n]; exact_mod_cast x.den_ne_zero
  have hx : (m : ℚ)/n=x := by simpa [m,n] using x.num_div_den
  let S := 20*m^3*n^3+8*n^6-m^6
  have hsq : IsSquare (S:ℚ) := by
    use y*(n:ℚ)^3
    rw [← hx] at he
    field_simp [n0] at he
    dsimp [S]
    push_cast
    linear_combination -he
  obtain ⟨w,hw⟩ := Rat.isSquare_intCast_iff.mp hsq
  apply no_negative_sextic_integral (m:=m) (n:=n) (w:=w) _ (by simpa [S,pow_two] using hw.symm)
  rintro ⟨hm,hn⟩
  have hm' : 2 ∣ x.num.natAbs := by
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hm
  have hn' : 2 ∣ x.den := by
    change (2:ℤ) ∣ (x.den:ℤ) at hn
    exact_mod_cast hn
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) hm' hn') x.reduced



/-- No rational affine point on Bruin's positive sextic C₃ can have even
order-five contact with a cubic polynomial. The four displayed equations
are the nonconstant coefficients through degree four after translation
at the putative point and squaring the cubic Taylor polynomial. -/
theorem bruin_positive_sextic_no_five_contact (x y a b c : ℚ)
    (point : y^2=x^6-20*x^3-8) :
    ¬ (2*y*a=6*x^5-60*x^2 ∧ 2*y*b+a^2=15*x^4-60*x ∧
       2*y*c+2*a*b=20*x^3-20 ∧ b^2+2*a*c=15*x^2) := by
  rintro ⟨h1,h2,h3,h4⟩
  let F : ℚ := x^6-20*x^3-8
  let D1 : ℚ := 6*x^5-60*x^2
  let D2 : ℚ := 15*x^4-60*x
  let D3 : ℚ := 20*x^3-20
  let D4 : ℚ := 15*x^2
  let B : ℚ := 4*F*D2-D1^2
  let C : ℚ := 8*F^2*D3-D1*B
  have B' : B=8*y^3*b := by
    dsimp [B,F,D2,D1]; rw [← point, ← h1, ← h2]; ring
  have C' : C=16*y^5*c := by
    dsimp only [C]
    rw [B',show F=y^2 from point.symm, show D3=2*y*c+2*a*b from h3.symm,
      show D1=2*y*a from h1.symm]
    ring
  have vanish : 64*F^3*D4-B^2-4*D1*C=0 := by
    rw [B',C',show F=y^2 from point.symm,show D4=b^2+2*a*c from h4.symm,
      show D1=2*y*a from h1.symm]
    ring
  have factor : 64*F^3*D4-B^2-4*D1*C =
      -103680*(x*(x-1)*(x+2)*(x^2-2*x+4)*(x^2+x+1))^2 := by
    dsimp [F,D1,D2,D3,D4,B,C]
    ring
  rw [factor] at vanish
  have f1 : x^2-2*x+4≠0 := by nlinarith [sq_nonneg (x-1)]
  have f2 : x^2+x+1≠0 := by nlinarith [sq_nonneg (2*x+1)]
  have zero : x*(x-1)*(x+2)*(x^2-2*x+4)*(x^2+x+1)=0 := by
    simpa using (mul_eq_zero.mp vanish).resolve_left (by norm_num)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right f2)).resolve_right f1)
    with h | h
  · rcases mul_eq_zero.mp h with h | h
    · subst x; norm_num at point; nlinarith [sq_nonneg y]
    · have ex : x=1 := by linarith
      rw [ex] at point; norm_num at point; nlinarith [sq_nonneg y]
  · have ex : x= -2 := by linarith
    rw [ex] at point
    norm_num at point
    exact (by norm_num : ¬ IsSquare (216:ℚ)) ⟨y, by simpa only [pow_two] using point.symm⟩

private theorem unramified_quartic_conic {u v d : ℕ} (hd : 0<d) (hu : Odd u)
    (h3 : ¬ 3 ∣ u) (hc : u.Coprime v) (he : 4*v^4=u^8+3*d^2) :
    ∃ P Q : ℕ, Odd P ∧ Odd Q ∧ ¬ 3 ∣ P ∧ P.Coprime (u^2) ∧
      P^2+2*(u^2)^2=3*Q^2 ∧ P^2+(u^2)^2=2*v^2 := by
  have lt : u^4<2*v^2 := by
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    nlinarith [Nat.pow_pos hd (n:=2)]
  let L := 2*v^2-u^4
  let R := 2*v^2+u^4
  have sub : L+u^4=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have diff : L+2*u^4=R := by dsimp [R]; omega
  have prod : L*R=3*d^2 := by
    dsimp [R]
    nlinarith [congrArg (fun z : ℕ => z*(2*v^2+u^4)) sub]
  have rOdd : Odd R := by
    obtain ⟨n,hn⟩ := hu.pow (n:=4)
    exact ⟨v^2+n,by dsimp [R]; omega⟩
  have cp : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have d1 := sum ▸ dvd_add hL hR
    have d2 := (Nat.dvd_add_iff_right hL).mpr (diff ▸ hR)
    have q2 : ¬ q ∣ 2 := fun h => rOdd.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hR)
    have q4 : ¬ q ∣ 4 := fun h => q2 (hq.dvd_of_dvd_pow (n:=2) h)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d2).resolve_left q2),
      hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d1).resolve_left q4)⟩) hc
  have u0 : (u:ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h3
  have u4 := (by decide : ∀ z : ZMod 3, z≠0 → z^4=1) _ u0
  have v0 : (v:ZMod 3) ≠ 0 := by
    intro ez
    have e := congrArg (fun z : ℕ => (z:ZMod 3)) he
    push_cast at e
    rw [ez,show (3:ZMod 3)=0 by decide,zero_mul,add_zero] at e
    exact u0 (by simpa using e.symm)
  have v2 := (by decide : ∀ z : ZMod 3, z≠0 → z^2=1) _ v0
  have r3 : 3 ∣ R := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [R]; push_cast; rw [u4,v2]; decide
  obtain ⟨G,hG⟩ := r3
  have cop : L.Coprime G := cp.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have fac : L*G=d^2 := by rw [hG] at prod; nlinarith
  obtain ⟨P,hP⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) fac
  obtain ⟨Q,hQ⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one)
    ((mul_comm ..).trans fac)
  have Rq : R=3*Q^2 := hG.trans (congrArg (fun z : ℕ => 3*z) hQ)
  have pOdd : Odd P := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have dL : 2 ∣ L := hP ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)
    exact (hu.pow (n:=4)).not_two_dvd_nat ((Nat.dvd_add_iff_right dL).mpr (sub ▸ dvd_mul_right 2 _))
  have qOdd : Odd Q := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact rOdd.not_two_dvd_nat (Rq ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 3)
  have p3 : ¬ 3 ∣ P := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3)
    (hP ▸ dvd_pow h (by decide)) (Rq ▸ dvd_mul_right 3 _)) cp
  have pcu : P.Coprime u := by
    by_contra h
    obtain ⟨q,hq,hp,hh⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sub ▸ dvd_add (hP ▸ dvd_pow hp (by decide)) (dvd_pow hh (by decide : (4:ℕ)≠0))
    have q2 : ¬ q ∣ 2 := fun h => hu.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hh)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hh,hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hd).resolve_left q2)⟩) hc
  refine ⟨P,Q,pOdd,qOdd,p3,pcu.pow_right 2,?_,?_⟩
  · rw [← hP, ← Rq]; nlinarith
  · rw [← hP]; nlinarith

private theorem split_twice_square {E O t : ℕ} (hO : Odd O) (cop : E.Coprime O)
    (eqn : E*O=2*t^2) : ∃ m n : ℕ, O=m^2 ∧ E=2*n^2 ∧ t=m*n := by
  have h2 : 2 ∣ E := (Nat.prime_two.coprime_iff_not_dvd.mpr hO.not_two_dvd_nat).dvd_of_dvd_mul_right
    (eqn ▸ dvd_mul_right 2 _)
  obtain ⟨K,hK⟩ := h2
  have cg := cop.coprime_dvd_left (hK ▸ dvd_mul_left _ _ : K ∣ E)
  have fac : K*O=t^2 := by rw [hK] at eqn; nlinarith
  obtain ⟨n,hn⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cg.gcd_eq_one) fac
  obtain ⟨m,hm⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cg.symm.gcd_eq_one)
    ((mul_comm ..).trans fac)
  refine ⟨m,n,hm,hK.trans (congrArg (fun z : ℕ => 2*z) hn),?_⟩
  apply (Nat.pow_left_inj (by decide : (2:ℕ)≠0)).mp
  rw [mul_pow, ← hm, ← hn, mul_comm, fac]

private theorem primitive_norm_parameters {K T Q : ℕ} (ko : Odd K) (qo : Odd Q) (tv : 2 ∣ T)
    (cop : K.Coprime Q) (eqn : Q^2=K^2+2*T^2) :
    ∃ m n : ℕ, Q=m^2+2*n^2 ∧ T=2*m*n ∧ ((K:ℤ)^2=((m:ℤ)^2-2*(n:ℤ)^2)^2) := by
  have le : K≤Q := by
    by_contra! lt
    have hh := Nat.pow_lt_pow_left lt (by decide : (2:ℕ)≠0)
    omega
  have e1 := Nat.odd_iff.mp ko
  have e2 := Nat.odd_iff.mp qo
  obtain ⟨L,hL⟩ := (show 2 ∣ Q-K by omega)
  let R := L+K
  have sum : L+R=Q := by dsimp [R]; omega
  obtain ⟨t,ht⟩ := tv
  have prod : L*R=2*t^2 := by
    dsimp [R] at sum ⊢
    rw [ht, ← sum] at eqn
    nlinarith
  have cp : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hl,hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,(Nat.dvd_add_iff_right hl).mpr hr,sum ▸ dvd_add hl hr⟩) cop
  by_cases ro : Odd R
  · obtain ⟨m,n,hm,hn,hp⟩ := split_twice_square ro cp prod
    refine ⟨m,n,by rw [← hm,← hn,← sum,add_comm],by rw [ht,hp]; ring,?_⟩
    have p : (m:ℤ)^2 = 2*(n:ℤ)^2+K := by exact_mod_cast (hm ▸ hn ▸ rfl : m^2=2*n^2+K)
    rw [p]; ring
  · have lo : Odd L := Nat.odd_iff.mpr (by have := mt Nat.odd_iff.mpr ro; omega)
    obtain ⟨m,n,hm,hn,hp⟩ := split_twice_square lo cp.symm ((mul_comm ..).trans prod)
    refine ⟨m,n,by rw [← hm,← hn,← sum],by rw [ht,hp]; ring,?_⟩
    have p : 2*(n:ℤ)^2=(m:ℤ)^2+K := by exact_mod_cast (hn ▸ hm ▸ rfl : 2*n^2=m^2+K)
    rw [p]; ring



private theorem signed_conic_parameters {P S Q : ℕ} (po : Odd P) (so : Odd S) (qo : Odd Q)
    (p3 : ¬ 3 ∣ P) (s3 : ¬ 3 ∣ S) (hc : P.Coprime S) (eqn : P^2+2*S^2=3*Q^2) :
    ∃ m n R T : ℤ, R^2=(P:ℤ)^2 ∧ T^2=(S:ℤ)^2 ∧
      R=m^2+4*m*n-2*n^2 ∧ T=m^2-2*m*n-2*n^2 := by
  have ps : ¬ (3:ℤ) ∣ P := by exact_mod_cast p3
  have ss : ¬ (3:ℤ) ∣ S := by exact_mod_cast s3
  obtain ⟨s,sign,hdiv⟩ : ∃ s : ℤ, (s=S ∨ s= -(S:ℤ)) ∧ 3 ∣ (P:ℤ)-s := by
    by_cases hd : (3:ℤ) ∣ (P:ℤ)-S
    · exact ⟨S,Or.inl rfl,hd⟩
    · refine ⟨-(S:ℤ),Or.inr rfl,?_⟩
      have pRem : (P:ℤ)%3=1 ∨ (P:ℤ)%3=2 := by omega
      have sRem : (S:ℤ)%3=1 ∨ (S:ℤ)%3=2 := by omega
      rcases pRem with hp|hp <;> rcases sRem with hs|hs <;> omega
  obtain ⟨V,Vdef⟩ := hdiv
  let U := s+V
  have pval : (P:ℤ)=U+2*V := by dsimp [U]; omega
  have sval : s=U-V := by dsimp [U]; ring
  have sSq : s^2=(S:ℤ)^2 := by rcases sign with h|h <;> rw [h] <;> ring
  have norm : (Q:ℤ)^2=U^2+2*V^2 := by
    have e : (P:ℤ)^2+2*(S:ℤ)^2=3*(Q:ℤ)^2 := by exact_mod_cast eqn
    rw [← sSq,sval,pval] at e; nlinarith
  have eqNat : Q^2=U.natAbs^2+2*V.natAbs^2 := by
    exact_mod_cast (show (Q:ℤ)^2=(U.natAbs:ℤ)^2+2*(V.natAbs:ℤ)^2 by simpa using norm)
  have toInt {q : ℕ} {z : ℤ} (dvd : q ∣ z.natAbs) : (q:ℤ) ∣ z :=
    Int.natAbs_dvd_natAbs.mp (by simpa using dvd)
  have quo : U.natAbs.Coprime Q := by
    by_contra h
    obtain ⟨q,hq,hd,hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have vdiv : q ∣ 2*V.natAbs^2 := (Nat.dvd_add_iff_right (dvd_pow hd (by decide : (2:ℕ)≠0))).mpr
      (eqNat ▸ dvd_pow hqQ (by decide))
    have q2 : ¬ q ∣ 2 := fun h =>
      qo.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hqQ)
    have qiV := toInt (hq.dvd_of_dvd_pow ((hq.dvd_mul.mp vdiv).resolve_left q2))
    have qiU := toInt hd
    have dp : (q:ℤ) ∣ (P:ℤ) := pval ▸ dvd_add qiU (dvd_mul_of_dvd_right qiV 2)
    have ds : (q:ℤ) ∣ s := sval ▸ dvd_sub qiU qiV
    have ds' : (q:ℤ) ∣ (S:ℤ) := by rcases sign with h | h <;> simpa [h] using ds
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,by exact_mod_cast dp,by exact_mod_cast ds'⟩) hc
  have po' : (P:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp po
  have so' : (S:ℤ)%2=1 := by exact_mod_cast Nat.odd_iff.mp so
  have v2 : (2:ℤ) ∣ V := by rcases sign with h | h <;> omega
  have V2 : 2 ∣ V.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr v2
  have uo : Odd U.natAbs := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have d := toInt (even_iff_two_dvd.mp e)
    exact (show ¬ (2:ℤ) ∣ P by omega) (pval ▸ dvd_add d (dvd_mul_right 2 V))
  obtain ⟨m,n,_,tv,uk⟩ := primitive_norm_parameters uo qo V2 quo eqNat
  have mEq : U^2=((m:ℤ)^2-2*(n:ℤ)^2)^2 := by simpa using uk
  have nEq : V^2=(2*(m:ℤ)*(n:ℤ))^2 := by
    have absEq : (V.natAbs:ℤ)=2*(m:ℤ)*(n:ℤ) := by exact_mod_cast tv
    have equal := congrArg (fun z : ℤ => z^2) absEq
    change (V.natAbs:ℤ)^2=(2*(m:ℤ)*(n:ℤ))^2 at equal
    rw [Int.natCast_natAbs, sq_abs] at equal
    exact equal
  have give (A B R T : ℤ) (rr : R^2=(P:ℤ)^2) (tt : T^2=(S:ℤ)^2)
      (pform : R=(A^2-2*B^2)+2*(2*A*B)) (sform : T=(A^2-2*B^2)-(2*A*B)) :
      ∃ m n R T : ℤ, R^2=(P:ℤ)^2 ∧ T^2=(S:ℤ)^2 ∧
        R=m^2+4*m*n-2*n^2 ∧ T=m^2-2*m*n-2*n^2 :=
    ⟨A,B,R,T,rr,tt,by rw [pform]; ring,by rw [sform]; ring⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp mEq with eU | eU <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp nEq with eV | eV
  · exact give m n P s rfl sSq (by rw [pval,eU,eV]) (by rw [sval,eU,eV])
  · exact give m (-n) P s rfl sSq (by rw [pval,eU,eV]; ring) (by rw [sval,eU,eV]; ring)
  · exact give m (-n) (-(P:ℤ)) (-s) (by ring) (by simpa using sSq)
      (by rw [pval,eU,eV]; ring) (by rw [sval,eU,eV]; ring)
  · exact give m n (-(P:ℤ)) (-s) (by ring) (by simpa using sSq)
      (by rw [pval,eU,eV]; ring) (by rw [sval,eU,eV]; ring)



set_option maxHeartbeats 600000 in
/-- A formal coordinate map from the primitive unramified (3,4,3) branch
lands on Bruin's positive sextic C₃. The opposite sign is eliminated by
the two-adic obstruction. The map uses coprime splitting, which fixes the
integer scale in both conic parametrizations. -/
theorem unramified_cube_gap_bruin_positive {a b c : ℕ} (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime c) (eqn : a^3+b^4=c^3) (h3 : ¬ 3 ∣ c-a) :
    ∃ x y : ℚ, y ≠ 0 ∧ y^2=x^6-20*x^3-8 := by
  have ac : a<c := by
    by_contra! le
    have hh := Nat.pow_le_pow_left le 3
    have pos := Nat.pow_pos hb (n:=4)
    omega
  obtain ⟨u,v,hu,_,cop,⟨uo,u3,gap,curve,bval⟩ | other⟩ :=
    (cube_gap_quartic_covers_iff hb ac hc).mp eqn
  swap
  · exact False.elim (h3 (other.2.1 ▸ show 3 ∣ 27*u^4 from ⟨9*u^4,by ring⟩))
  obtain ⟨P,Q,Po,Qo,P3,Cop,conic,norm⟩ :=
    unramified_quartic_conic (by omega : 0<c+a) uo u3 cop curve
  have ss3 : ¬3 ∣ u^2 := fun h => u3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  obtain ⟨m,n,R,T,R2,T2,Rf,Tf⟩ :=
    signed_conic_parameters Po (uo.pow (n:=2)) Qo P3 ss3 Cop conic
  have n0 : n ≠ 0 := by
    rintro rfl
    simp at Rf Tf
    have same : P^2=(u^2)^2 := by
      rw [Rf] at R2
      rw [Tf] at T2
      exact_mod_cast (R2.symm.trans T2)
    have v2 : v^2=u^4 := by nlinarith
    have cf : c=a+u^4 := by omega
    rw [show v^4=(v^2)^2 by ring,v2,cf] at curve
    nlinarith [Nat.mul_pos ha (Nat.pow_pos hu (n:=4))]
  have normZ : R^2+T^2=2*(v:ℤ)^2 := R2 ▸ T2 ▸ (by exact_mod_cast norm)
  let F := m^6-20*m^3*n^3-8*n^6
  have id : 2*F=T*(R^2+T^2) := by dsimp [F]; rw [Rf,Tf]; ring
  have id' : F=T*(v:ℤ)^2 := by rw [normZ] at id; nlinarith
  have bZ : (b:ℤ)=(u:ℤ)*(v:ℤ) := by exact_mod_cast bval
  have Fsign : F=(b:ℤ)^2 ∨ F= -(b:ℤ)^2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp T2 with e | e
    · left; rw [id',e,bZ]; push_cast; ring
    · right; rw [id',e,bZ]; push_cast; ring
  let x : ℚ := (m:ℚ)/n
  let y : ℚ := (b:ℚ)/(n:ℚ)^3
  have nz : (n:ℚ) ≠ 0 := by exact_mod_cast n0
  have by0 : y ≠ 0 := div_ne_zero (by exact_mod_cast hb.ne') (pow_ne_zero _ nz)
  refine ⟨x,y,by0,?_⟩
  rcases Fsign with hi | hi
  · have z : (m:ℚ)^6-20*m^3*n^3-8*n^6=(b:ℚ)^2 := by exact_mod_cast hi
    dsimp [x,y]
    field_simp [nz]; linear_combination -z
  · apply False.elim (bruin_negative_sextic_empty x y ?_)
    have z : (m:ℚ)^6-20*m^3*n^3-8*n^6= -(b:ℚ)^2 := by exact_mod_cast hi
    dsimp [x,y]
    field_simp [nz]; linear_combination z

/-- In the ramified odd branch both coprime octic roots are odd.
Their eighth powers force the square residue 20 modulo 32, ruling out
the entire branch without computing rational points on a Jacobian. -/
theorem odd_ramified_cube_gap_impossible {a b c : ℕ} (hb : 0<b) (hc : a.Coprime c)
    (h3 : 3 ∣ c-a) (ho : Odd (c-a)) : a^3+b^4≠c^3 := by
  intro eqn
  obtain ⟨s,t,v,hs,ht,cop,gap,_,octic,_⟩ := odd_ramified_gap_genus_two hb hc eqn h3 ho
  have stOdd : Odd (s*t) := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact ho.not_two_dvd_nat (gap ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 27)
  obtain ⟨hso,hto⟩ := Nat.odd_mul.mp stOdd
  obtain ⟨i,hi⟩ := hso
  obtain ⟨j,hj⟩ := hto
  have he := congrArg (fun n : ℕ => (n:ZMod 32)) octic
  rw [hi,hj] at he
  push_cast at he
  have pow8 : ∀ u : ZMod 32, (2*u+1)^8=1 := by decide
  rw [pow8,pow8] at he
  exact (by decide : ∀ w : ZMod 32, w^2≠1+243*1) _ he

/-- All positive normalized (3,4,3) candidates now satisfy one of two
explicit positive rational curve conditions. The third octic possibility
and the negative sextic have already been proved impossible. -/
theorem cubic_quartic_signature_two_curves {a b c : ℕ} (ha : 0<a) (hb : 0<b)
    (hc : a.Coprime c) (eqn : a^3+b^4=c^3) :
    (3 ∣ c-a ∧ 2 ∣ c-a ∧
      ∃ s t v : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ c-a=27*(2*(s*t))^4 ∧
        b=3*(2*(s*t))*v ∧ v^2=s^8+3888*t^8) ∨
    (¬ 3 ∣ c-a ∧ Odd (c-a) ∧ ∃ x y : ℚ, y≠0 ∧ y^2=x^6-20*x^3-8) := by
  by_cases h3 : 3 ∣ c-a
  · have ev : 2 ∣ c-a := by
      by_contra h
      exact odd_ramified_cube_gap_impossible hb hc h3
        (Nat.not_even_iff_odd.mp (fun e => h (even_iff_two_dvd.mp e))) eqn
    have ac : a<c := by
      by_contra! le
      have h := Nat.pow_le_pow_left le 3
      have pos := Nat.pow_pos hb (n:=4)
      omega
    obtain ⟨u,v,hu,_,cop,h | ⟨hv3,gap,curve,out⟩⟩ := (cube_gap_quartic_covers_iff hb ac hc).mp eqn
    · exact False.elim (h.2.1 ((by decide : Nat.Prime 3).dvd_of_dvd_pow (h.2.2.1 ▸ h3)))
    have ud : 2 ∣ u := Nat.prime_two.dvd_of_dvd_pow ((Nat.prime_two.dvd_mul.mp (gap ▸ ev)).resolve_left (by decide : ¬ 2 ∣ 27))
    obtain ⟨s,t,hs,ht,co,uk,oct⟩ := even_ramified_cube_gap_octic hu ud hv3 cop curve
    exact Or.inl ⟨h3,ev,s,t,v,hs,ht,co,uk ▸ gap,uk ▸ out,oct⟩
  · exact Or.inr ⟨h3,Nat.not_even_iff_odd.mp (fun e => h3 (even_cube_gap_forces_three hb hc eqn (even_iff_two_dvd.mp e))),
      unramified_cube_gap_bruin_positive ha hb hc eqn h3⟩

private theorem odd_fourth_mod16 {w : ℕ} (h : Odd w) : (w:ZMod 16)^4=1 := by
  obtain ⟨j,hj⟩ := h
  rw [hj]; push_cast
  exact (by decide : ∀ z : ZMod 16, (2*z+1)^4=1) _

private theorem odd_eighth_mod16 {w : ℕ} (h : Odd w) : (w:ZMod 16)^8=1 := by
  rw [show (8:ℕ)=4*2 by decide,pow_mul,odd_fourth_mod16 h,one_pow]

private theorem even_eighth_mod16 {w : ℕ} (h : Even w) : (w:ZMod 16)^8=0 := by
  obtain ⟨j,hj⟩ := even_iff_two_dvd.mp h
  rw [hj]; push_cast
  exact (by decide : ∀ z : ZMod 16, (2*z)^8=0) _

private theorem same_primes_orientation {s m n : ℕ} (so : Odd s) (no : Odd n)
    (h : 972*m^8+s^4=n^8 ∨ n^8+s^4=972*m^8) :
    s^4+972*m^8=n^8 ∧ Even m := by
  rcases h with h | h
  · refine ⟨(add_comm ..).trans h,?_⟩
    by_contra ne
    have mo := Nat.not_even_iff_odd.mp ne
    have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 mo,odd_fourth_mod16 so,odd_eighth_mod16 no] at e
    exact (by decide : ¬((972:ZMod 16)*1+1=1)) e
  · have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 no,odd_fourth_mod16 so] at e
    exact False.elim ((by decide : ∀ w : ZMod 16, 1+1≠972*w^8) _ e)

private theorem split_primes_orientation {s m n : ℕ} (so : Odd s) (no : Odd n)
    (h : 4*m^8+s^4=243*n^8 ∨ 243*n^8+s^4=4*m^8) :
    s^4+243*n^8=4*m^8 ∧ Odd m := by
  rcases h with h | h
  · have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_fourth_mod16 so,odd_eighth_mod16 no] at e
    exact False.elim ((by decide : ∀ w : ZMod 16, 4*w^8+1≠243*1) _ e)
  · refine ⟨(add_comm ..).trans h,?_⟩
    by_contra ne
    have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 no,odd_fourth_mod16 so,even_eighth_mod16 (Nat.not_odd_iff_even.mp ne)] at e
    exact (by decide : ¬((243:ZMod 16)*1+1=4*0)) e

/-- Splitting (v−s⁴)/2 and (v+s⁴)/2 gives two exclusive orientations.
Each retains t=mn, the coprime factors, the parity of both roots, and v. -/
theorem even_ramified_octic_second_split {s t v : ℕ} (ts : 0<t) (so : Odd s)
    (sv : s.Coprime v) (eqn : v^2=s^8+3888*t^8) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ t=m*n ∧ Odd n ∧
      ((Even m ∧ ¬ 3 ∣ n ∧ s^4+972*m^8=n^8 ∧ v=n^8+972*m^8) ∨
       (Odd m ∧ ¬ 3 ∣ m ∧ s^4+243*n^8=4*m^8 ∧ v=4*m^8+243*n^8)) := by
  have lt : s^4<v := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos ts (n:=8)
    nlinarith
  have vo : Odd v := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have hd := dvd_pow (even_iff_two_dvd.mp e) (by decide : (2:ℕ)≠0)
    have hd' : 2 ∣ 3888*t^8 := ⟨1944*t^8,by ring⟩
    exact (so.pow (n:=8)).not_two_dvd_nat ((Nat.dvd_add_left hd').mp (eqn ▸ hd))
  have o := Nat.odd_iff.mp vo
  have os := Nat.odd_iff.mp (so.pow (n:=4))
  obtain ⟨L,hL⟩ := (show 2 ∣ v-s^4 by omega)
  let R := L+s^4
  have sum : L+R=v := by dsimp [R]; omega
  have mul : L*R=972*t^8 := by dsimp [R] at sum ⊢; rw [←sum] at eqn; nlinarith
  have cop : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hl,hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_right hl).mpr hr),sum ▸ dvd_add hl hr⟩) sv
  obtain ⟨E,O,co,hO,prod,total,dirs⟩ : ∃ E O : ℕ, E.Coprime O ∧ Odd O ∧
      E*O=972*t^8 ∧ E+O=v ∧ (E+s^4=O ∨ O+s^4=E) := by
    by_cases oddR : Odd R
    · exact ⟨L,R,cop,oddR,mul,sum,Or.inl rfl⟩
    · have eo := mt Nat.odd_iff.mpr oddR
      exact ⟨R,L,cop.symm,Nat.odd_iff.mpr (by omega),(mul_comm ..).trans mul,
        (add_comm ..).trans sum,Or.inr rfl⟩
  have cop4 : (4:ℕ).Coprime O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hO.not_two_dvd_nat).pow_left 2
  obtain ⟨W,hW⟩ := cop4.dvd_of_dvd_mul_right
    (prod ▸ show 4 ∣ 972*t^8 from ⟨243*t^8,by ring⟩)
  have cp := co.coprime_dvd_left (hW ▸ dvd_mul_left _ _ : W ∣ E)
  have fac : W*O=243*t^8 := by rw [hW] at prod; nlinarith
  by_cases h3 : 3 ∣ W
  · have n3 : ¬3 ∣ O := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h) cp
    obtain ⟨n,m,On,Wm,tnm,nm⟩ := three_twisted_octics cp.symm n3 ((mul_comm ..).trans fac)
    have no : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact hO.not_two_dvd_nat (On ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide))
    have Em : E=972*m^8 := by rw [hW,Wm]; ring
    rw [Em,On] at dirs total
    have orien := same_primes_orientation so no dirs
    have pos : 0 < m ∧ 0 < n := by constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨m,n,pos.1,pos.2,nm.symm,tnm.trans (mul_comm ..),no,Or.inl ⟨orien.2,
      fun d => n3 (On ▸ dvd_pow d (by decide)),orien.1,by omega⟩⟩
  · obtain ⟨m,n,Wm,On,tmn,mn⟩ := three_twisted_octics cp h3 fac
    have no : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact hO.not_two_dvd_nat (On ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 243)
    have Em : E=4*m^8 := hW.trans (congrArg (fun n => 4*n) Wm)
    rw [Em,On] at dirs total
    have orien := split_primes_orientation so no dirs
    have pos : 0 < m ∧ 0 < n := by constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨m,n,pos.1,pos.2,mn,tmn,no,Or.inr ⟨orien.2,
      fun d => h3 (Wm ▸ dvd_pow d (by decide)),orien.1,total.symm⟩⟩

/-- Every ramified primitive cubic gap produces either a fourth-power gap
equal to three times a square, or a positive nondiagonal point on
X⁴+3Y⁴=4Z⁴ with 3 dividing Y and not X. -/
theorem ramified_cube_gap_diagonal_alternatives {a b c : ℕ} (hb : 0<b) (hc : a.Coprime c)
    (eqn : a^3+b^4=c^3) (h3 : 3 ∣ c-a) :
    ∃ s m n : ℕ, 0<s ∧ 0 < m ∧ 0 < n ∧ m.Coprime n ∧ Odd s ∧ Odd n ∧ ¬ 3 ∣ s ∧
      c-a=432*(s*m*n)^4 ∧
      ((Even m ∧ ¬ 3 ∣ n ∧ s^4+3*(18*m^4)^2=(n^2)^4) ∨
       (Odd m ∧ ¬ 3 ∣ m ∧ s^4+3*(3*n^2)^4=4*(m^2)^4)) := by
  have ac : a<c := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 3
    have pos := Nat.pow_pos hb (n:=4)
    omega
  have ev : 2 ∣ c-a := by
    by_contra h
    exact odd_ramified_cube_gap_impossible hb hc h3
      (Nat.not_even_iff_odd.mp (fun e => h (even_iff_two_dvd.mp e))) eqn
  obtain ⟨u,v,hu,_,cop,h | ⟨hv3,gap,curve,_⟩⟩ := (cube_gap_quartic_covers_iff hb ac hc).mp eqn
  · exact False.elim (h.2.1 ((by decide : Nat.Prime 3).dvd_of_dvd_pow (h.2.2.1 ▸ h3)))
  have ud : 2 ∣ u := Nat.prime_two.dvd_of_dvd_pow
    ((Nat.prime_two.dvd_mul.mp (gap ▸ ev)).resolve_left (by decide : ¬ 2 ∣ 27))
  obtain ⟨s,t,hs,ht,_,uk,oct⟩ := even_ramified_cube_gap_octic hu ud hv3 cop curve
  have sv : s.Coprime v := cop.coprime_dvd_left
    (uk ▸ dvd_mul_of_dvd_right (dvd_mul_right s t) 2)
  have vo : Odd v := Nat.not_even_iff_odd.mp (fun e =>
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ud (even_iff_two_dvd.mp e)) cop)
  have so : Odd s := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have d := dvd_pow (even_iff_two_dvd.mp e) (by decide : (8:ℕ)≠0)
    exact (vo.pow (n:=2)).not_two_dvd_nat
      (oct ▸ dvd_add d (show 2 ∣ 3888*t^8 from ⟨1944*t^8,by ring⟩))
  have s3 : ¬3 ∣ s := by
    intro h
    apply hv3 ((by decide : Nat.Prime 3).dvd_of_dvd_pow (n:=2) ?_)
    exact oct ▸ dvd_add (dvd_pow h (by decide)) (show 3 ∣ 3888*t^8 from ⟨1296*t^8,by ring⟩)
  obtain ⟨m,n,mp,np,mn,tmn,no,branches⟩ := even_ramified_octic_second_split ht so sv oct
  refine ⟨s,m,n,hs,mp,np,mn,so,no,s3,by rw [gap,uk,tmn]; ring,?_⟩
  rcases branches with ⟨em,n3,eq,_⟩ | ⟨mo,m3,eq,_⟩
  · exact Or.inl ⟨em,n3,by nlinarith [eq]⟩
  · exact Or.inr ⟨mo,m3,by nlinarith [eq]⟩

def H1 : Prop := ∀ X Y Z : ℕ, 0<X → 0<Y → 0<Z → Y^4+3*Z^2≠X^4

def H2 : Prop := ∀ s m n : ℕ, 0<n → m.Coprime n → Odd s → ¬3∣m → ¬3∣s →
    s^4+3*(3*n^2)^4≠4*(m^2)^4

def H3 : Prop := ∀ x y : ℚ, y≠0 → y^2≠x^6-20*x^3-8

def H4 : Prop := ∀ A B C : ℕ, 0<A → 0<B → A.Coprime B → A^3+B^3≠C^4

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1.H2 := by
  intro gap diag sextic sum A B C ha hb
  refine ⟨?_,sum A B C ha hb⟩
  intro hc eqn
  by_cases h : 3 ∣ C-A
  · obtain ⟨s,m,n,hs,hm,hn,mn,os,_,s3,_,⟨_,_,eq⟩ | ⟨_,m3,eq⟩⟩ :=
      ramified_cube_gap_diagonal_alternatives hb hc eqn h
    · exact gap (n^2) s (18*m^4) (by positivity) hs (by positivity) eq
    · exact diag s m n hn mn os m3 s3 eq
  · obtain ⟨x,y,hy,point⟩ := unramified_cube_gap_bruin_positive ha hb hc eqn h
    exact sextic x y hy point

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H2_R1
