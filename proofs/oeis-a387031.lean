import OMAStatements.S_oeis_a387031

/-! A closed primitive triangular-lattice walk needs at least five directions.
Each prime divisor of its step length contributes at most two choices of slope. -/

namespace Hohn
open OMA.S_oeis_a387031
private theorem denom {a b k p : ℕ} (eqn : a^2+a*b+b^2=k^2)
    (primitive : (a.gcd b).gcd k=1) (hp : p.Prime) (hk : p ∣ k) : ¬ p ∣ b := by
  intro hb
  have : Fact p.Prime := ⟨hp⟩
  have hb' := (ZMod.natCast_eq_zero_iff b p).2 hb
  have hk' := (ZMod.natCast_eq_zero_iff k p).2 hk
  have h : (a : ZMod p)^2+a*b+b^2=k^2 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) eqn
  rw [hb', hk'] at h
  have ha' : (a : ZMod p) = 0 := by simpa using h
  have hpk := Nat.dvd_gcd (Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).1 ha') hb) hk
  exact hp.not_dvd_one (primitive ▸ hpk)

private theorem prime_six {a b k p : ℕ} (eqn : a^2+a*b+b^2=k^2)
    (primitive : (a.gcd b).gcd k=1) (hp : p.Prime) (hk : p ∣ k) : p%6=1 := by
  have hpb := denom eqn primitive hp hk
  have h3 : p ≠ 3 := by
    rintro rfl
    obtain ⟨d, rfl⟩ := hk
    have h : (a : ZMod 9)^2+a*b+b^2=0 := by
      have he := congrArg (Nat.cast : ℕ → ZMod 9) eqn
      push_cast at he
      rw [he, mul_pow]
      rw [show (3:ZMod 9)^2=0 by decide, zero_mul]
    have all9 : ∀ a b : ZMod 9, a^2+a*b+b^2=0 → (3:ZMod 9)*b=0 := by decide
    have hb := (all9 _ _ h)
    have hd : 9 ∣ 3*b := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; exact hb)
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hb : (b : ZMod p) ≠ 0 := fun h => hpb ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have hz := congrArg (Nat.cast : ℕ → ZMod p) eqn
  push_cast at hz
  rw [(ZMod.natCast_eq_zero_iff _ _).2 hk] at hz
  let t : ZMod p := a/b
  have ht : t^2+t+1=0 := by
    dsimp [t]
    field_simp
    linear_combination hz
  have ht0 : t ≠ 0 := by intro he; simp [he] at ht
  have ht1 : t ≠ 1 := by
    intro he
    have hthree : (3 : ZMod p) = 0 := by rw [he] at ht; linear_combination ht
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).1 hthree
    have hs := (Nat.dvd_prime (by decide : Nat.Prime 3)).1 hd
    have := hp.two_le
    omega
  have hcube : t^3=1 := by linear_combination (t-1)*ht
  have ho : orderOf t=3 := orderOf_eq_prime hcube ht1
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ht0)
  rw [ho] at hd
  have hodd := hp.odd_of_ne_two (by rintro rfl; norm_num at hd)
  obtain ⟨x,hx⟩ := hodd
  omega
end Hohn

namespace Hohn
open OMA.S_oeis_a387031

private noncomputable def zeta : ℂ := ⟨1/2, Real.sqrt 3/2⟩
private theorem zeta_sq : zeta^2=zeta-1 := by
  apply Complex.ext <;> simp [zeta, pow_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
private theorem zeta_star : star zeta=1-zeta := by
  apply Complex.ext <;> norm_num [zeta, Complex.star_def]
private noncomputable def emb (v : Vec) : ℂ := v.1+zeta*v.2
private theorem emb_inj : Function.Injective emb := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have him := congrArg Complex.im he
  have hre := congrArg Complex.re he
  simp [emb, zeta, Complex.mul_im, Complex.mul_re] at him hre
  have hbd : (b:ℝ) = d := by exact_mod_cast him
  have hac : (a:ℝ) = c := by linarith
  exact Prod.ext (by exact_mod_cast hac) (by exact_mod_cast hbd)
private theorem emb_rot (v : Vec) : emb (rot v)=zeta*emb v := by
  simp [emb, rot]
  linear_combination -(v.2:ℂ)*zeta_sq
private theorem emb_norm (v : Vec) : star (emb v)*emb v=(normSq v:ℂ) := by
  simp [emb, normSq, zeta_star, star_add, star_mul]
  linear_combination -(v.2:ℂ)^2*zeta_sq
private theorem norm_rot (v : Vec) : normSq (rot v)=normSq v := by simp [rot, normSq]; ring
private theorem norm_flip (v : Vec) : normSq (flip v)=normSq v := by simp [OMA.S_oeis_a387031.flip, normSq]; ring
private theorem norm_iter (i : ℕ) (v : Vec) : normSq (rot^[i] v)=normSq v := by
  induction i with
  | zero => rfl
  | succ i hi => rw [Function.iterate_succ_apply', norm_rot, hi]
private theorem norm_step {v : Vec} {k : ℕ} (h : Step k v) : normSq v=(k:ℤ)^2 := by
  obtain ⟨⟨a,b⟩, ⟨_,_,he,_⟩, i, ho⟩ := h
  have hc : normSq (castVec (a,b))=(k:ℤ)^2 := by
    dsimp [normSq,castVec]
    exact_mod_cast he
  rcases ho with rfl|rfl
  · rwa [norm_iter]
  · rwa [norm_iter, norm_flip]
private theorem rot_congr {u v : Vec} (i : Fin 6) (he : emb v=zeta^i.val*emb u) : Congruent u v := by
  have hi (n : ℕ) : emb (rot^[n] u)=zeta^n*emb u := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', emb_rot, ih, pow_succ]; ring
  exact ⟨u, ⟨0, Or.inl rfl⟩, ⟨i, Or.inl (emb_inj (he.trans (hi _).symm))⟩⟩
private theorem opp_congr {u v : Vec} (he : emb u+emb v=0) : Congruent u v := by
  apply rot_congr (3 : Fin 6)
  change emb v=zeta^3*emb u
  linear_combination he - (zeta+1)*emb u*zeta_sq

private theorem triangle {z w c R : ℂ} (hr : R≠0)
    (hz : star z*z=R) (hw : star w*w=R) (hc : star c*c=R) (hs : z+w+c=0) :
    w=zeta^2*z ∨ w=zeta^4*z := by
  have hj := congrArg star hs
  simp only [star_add, star_zero] at hj
  have ht : R*(z*w+z*c+w*c)=0 := by
    linear_combination z*w*c*hj-w*c*hz-z*c*hw-z*w*hc
  have hp := (mul_eq_zero.mp ht).resolve_left hr
  have hquad : w^2+w*z+z^2=0 := by linear_combination (z+w)*hs-hp
  have hz4 : zeta^4= -zeta := by linear_combination (zeta^2+zeta)*zeta_sq
  have hfac : (w-zeta^2*z)*(w-zeta^4*z)=0 := by
    rw [hz4,zeta_sq]
    linear_combination hquad-z^2*zeta_sq
  simpa only [mul_eq_zero, sub_eq_zero] using hfac

private theorem quad {z w v d R : ℂ} (hr : R≠0)
    (hz : star z*z=R) (hw : star w*w=R) (hv : star v*v=R) (hd : star d*d=R)
    (hs : z+w+v+d=0) : z+w=0 ∨ z+v=0 ∨ w+v=0 := by
  have hj := congrArg star hs
  simp only [star_add, star_zero] at hj
  have ht : R*(z*w*v+z*w*d+z*v*d+w*v*d)=0 := by
    linear_combination z*w*v*d*hj-w*v*d*hz-z*v*d*hw-z*w*d*hv-z*w*v*hd
  have hp := (mul_eq_zero.mp ht).resolve_left hr
  have hfac : (z+w)*(z+v)*(w+v)=0 := by linear_combination (z*w+z*v+w*v)*hs-hp
  simpa only [mul_eq_zero, or_assoc] using hfac

end Hohn

namespace Hohn
open OMA.S_oeis_a387031
private theorem emb_zero : emb 0=0 := by simp [emb]
private theorem emb_add (u v : Vec) : emb (u+v)=emb u+emb v := by simp [emb]; ring

private theorem walk_length {k : ℕ} {w : List Vec} (hk : 0<k) (hne : w≠[])
    (step : ∀ v ∈ w, Step k v) (pair : w.Pairwise (fun u v => ¬Congruent u v))
    (hs : w.sum=0) : 5≤w.length := by
  let R : ℂ := (k:ℂ)^2
  have hr : R≠0 := by exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk.ne')
  have hn (v) (hv : v∈w) : star (emb v)*emb v=R := by
    rw [emb_norm,norm_step (step v hv)]
    simp [R]
  have hsum := congrArg emb hs
  rw [emb_zero] at hsum
  cases w with
  | nil => contradiction
  | cons a w =>
    cases w with
    | nil =>
      have hh := hn a (by simp)
      simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
      simp [hsum] at hh
      exact (hr hh.symm).elim
    | cons b w =>
      cases w with
      | nil =>
        simp only [List.sum_cons, List.sum_nil, add_zero, emb_add] at hsum
        have hab := opp_congr hsum
        simp_all [List.pairwise_cons]
      | cons c w =>
        cases w with
        | nil =>
          simp only [List.sum_cons,List.sum_nil,add_zero,emb_add] at hsum
          have hh := triangle hr (hn a (by simp)) (hn b (by simp)) (hn c (by simp))
            (by simpa [add_assoc] using hsum)
          have hab : Congruent a b := by
            rcases hh with h|h
            · exact rot_congr (2 : Fin 6) h
            · exact rot_congr (4 : Fin 6) h
          simp_all [List.pairwise_cons]
        | cons d w =>
          cases w with
          | nil =>
            simp only [List.sum_cons,List.sum_nil,add_zero,emb_add] at hsum
            have hh := quad hr (hn a (by simp)) (hn b (by simp)) (hn c (by simp)) (hn d (by simp))
              (by simpa [add_assoc] using hsum)
            rcases hh with h|h|h <;> have hc := opp_congr h <;> simp_all [List.pairwise_cons]
          | cons e w => simp
end Hohn

namespace Hohn
private def Root {R : Type*} [CommRing R] (t : R) := t^2+t+1=0

private theorem two_roots {p e : ℕ} (hp : p.Prime) (he : e≠0) (h3 : p≠3)
    {r t : ZMod (p^e)} (hr : Root r) (ht : Root t) : t=r ∨ t= -1-r := by
  have : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (dvd_pow_self p he) (ZMod p)
  have hu (x : ZMod (p^e)) (hx : f x≠0) : IsUnit x := by
    have hv : (x.val : ZMod (p^e)) = x := ZMod.natCast_zmod_val x
    rw [←hv] at hx ⊢
    rw [map_natCast] at hx
    exact (ZMod.isUnit_iff_coprime _ _).2 ((((hp.coprime_iff_not_dvd).2
      (fun h => hx ((ZMod.natCast_eq_zero_iff _ _).2 h))).symm).pow_right e)
  have hprod : (t-r)*(t+r+1)=0 := by
    unfold Root at hr ht
    linear_combination ht-hr
  by_cases h : f (t-r)=0
  · have hnu : f (t+r+1)≠0 := by
      intro hf
      have hr' := congrArg f hr
      unfold Root at hr
      change f (r^2+r+1)=f 0 at hr'
      simp only [map_add,map_sub,map_one,map_zero,map_pow] at h hf hr'
      have hbad : (3:ZMod p)=0 := by
        linear_combination 4*hr'-(2*f r+1)*(hf-h)
      have hd := (ZMod.natCast_eq_zero_iff 3 p).1 hbad
      have := (Nat.dvd_prime (by decide : Nat.Prime 3)).1 hd
      have := hp.two_le
      omega
    have hz : t-r=0 := (hu _ hnu).mul_left_cancel (by simpa [mul_comm] using hprod)
    exact Or.inl (sub_eq_zero.mp hz)
  · have hz : t+r+1=0 := (hu _ h).mul_right_cancel (by simpa [mul_comm] using hprod)
    right
    linear_combination hz

private theorem root_embedding {n : ℕ} (hn : n≠0)
    (h3 : ∀ p ∈ n.primeFactors, p≠3) (r : ZMod n) (hr : Root r) :
    ∃ F : {t : ZMod n // Root t} → (n.primeFactors → Bool), Function.Injective F := by
  classical
  let E := ZMod.equivPi n hn
  let F (t : {t : ZMod n // Root t}) (p : n.primeFactors) := decide (E t.val p=E r p)
  refine ⟨F, ?_⟩
  intro t s h
  apply Subtype.ext
  apply E.injective
  funext p
  let f := (Pi.evalRingHom _ p).comp E.toRingHom
  have roots {x : ZMod n} (hx : Root x) : Root (E x p) := by
    have he := congrArg f hx
    change f (x^2+x+1)=f 0 at he
    change f x^2+f x+1=0
    simpa only [map_add,map_pow,map_one,map_zero] using he
  have he : n.factorization p ≠ 0 := by
    exact Finsupp.mem_support_iff.mp p.property
  have ht := two_roots (Nat.mem_primeFactors.mp p.property).1 he (h3 _ p.property) (roots hr) (roots t.property)
  have hs := two_roots (Nat.mem_primeFactors.mp p.property).1 he (h3 _ p.property) (roots hr) (roots s.property)
  have hb := congrFun h p
  change decide (E t.val p=E r p)=decide (E s.val p=E r p) at hb
  grind
end Hohn

namespace Hohn
open OMA.S_oeis_a387031
private def Prim (k : ℕ) (v : ℕ × ℕ) :=
  0<v.1 ∧ 0<v.2 ∧ v.1^2+v.1*v.2+v.2^2=k^2 ∧ (v.1.gcd v.2).gcd k=1
private theorem toPrim {k : ℕ} {v : ℕ × ℕ} (hv : Good k v) : Prim k v :=
  ⟨hv.1, lt_of_lt_of_le hv.1 hv.2.1, hv.2.2⟩
private theorem swapPrim {k : ℕ} {v : ℕ × ℕ} (h : Prim k v) : Prim k v.swap := by
  obtain ⟨ha,hb,he,hp⟩ := h
  exact ⟨hb,ha,by dsimp; nlinarith, by simpa [Nat.gcd_comm v.1 v.2] using hp⟩
private theorem bounds {k a b : ℕ} (h : Prim k (a,b)) : a<k ∧ b<k := by
  obtain ⟨ha,hb,he,_⟩ := h
  dsimp at *
  constructor
  · by_contra! hf
    nlinarith [Nat.pow_le_pow_left hf 2, Nat.mul_pos ha hb]
  · by_contra! hf
    nlinarith [Nat.pow_le_pow_left hf 2, Nat.mul_pos ha hb]
private noncomputable def slope (k : ℕ) (v : ℕ × ℕ) : ZMod (k^2) := v.1*(v.2:ZMod (k^2))⁻¹
private theorem slope_mul {k a b : ℕ} (h : Prim k (a,b)) : slope k (a,b)*b=a := by
  have hc : b.Coprime k := by
    by_contra hc
    obtain ⟨p,hp,hb,hk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact denom h.2.2.1 h.2.2.2 hp hk hb
  have hu := (ZMod.isUnit_iff_coprime b (k^2)).2 (hc.pow_right 2)
  have hi := ZMod.mul_inv_of_unit (b:ZMod (k^2)) hu
  dsimp [slope]
  linear_combination (a:ZMod (k^2))*hi
private theorem slope_root {k a b : ℕ} (h : Prim k (a,b)) : Root (slope k (a,b)) := by
  have ha := slope_mul h
  have he := congrArg (Nat.cast : ℕ → ZMod (k^2)) h.2.2.1
  change ((a^2+a*b+b^2:ℕ):ZMod (k^2))=((k^2:ℕ):ZMod (k^2)) at he
  rw [ZMod.natCast_self] at he
  push_cast at he
  have hc : b.Coprime k := by
    by_contra hc
    obtain ⟨p,hp,hb,hk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact denom h.2.2.1 h.2.2.2 hp hk hb
  have hu := ((ZMod.isUnit_iff_coprime b (k^2)).2 (hc.pow_right 2)).pow 2
  unfold Root
  apply hu.mul_left_cancel
  rw [mul_zero]
  linear_combination he+(slope k (a,b)*(b:ZMod (k^2))+a+b)*ha

private theorem slope_inj {k a b c d : ℕ} (h : Prim k (a,b)) (g : Prim k (c,d))
    (hs : slope k (a,b)=slope k (c,d)) : (a,b)=(c,d) := by
  have hx := slope_mul h
  have hy := slope_mul g
  rw [←hs] at hy
  have hc : ((a*d:ℕ):ZMod (k^2))=((c*b:ℕ):ZMod (k^2)) := by
    push_cast
    linear_combination (b:ZMod (k^2))*hy-(d:ZMod (k^2))*hx
  obtain ⟨hak,hbk⟩ := bounds h
  obtain ⟨hck,hdk⟩ := bounds g
  have had : a*d<k^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_lt_of_lt hak hdk
  have hcb : c*b<k^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_lt_of_lt hck hbk
  have hd : a*d=c*b := by simpa [Nat.mod_eq_of_lt had,Nat.mod_eq_of_lt hcb] using
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
  have he1 := h.2.2.1
  have he2 := g.2.2.1
  dsimp at he1 he2
  have hid : (a^2+a*b+b^2)*d^2=(c^2+c*d+d^2)*b^2 := by
    calc
      _=(a*d)^2+(a*d)*(b*d)+(b*d)^2 := by ring
      _=_ := by rw [hd]; ring
  rw [he1,he2] at hid
  have hk : 0<k := by omega
  have hpow : d^2=b^2 := Nat.eq_of_mul_eq_mul_left (pow_pos hk _) hid
  have hdb : d=b := by nlinarith [sq_nonneg ((d:ℤ)-b)]
  subst d
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right g.2.1 hd) rfl

private theorem strictGood {k a b : ℕ} (h : Good k (a,b)) : a<b := by
  have hh := h.2.1
  by_contra! hn
  have ha : a=b := by change a≤b at hh; omega
  subst b
  have he := h.2.2.1
  change a^2+a*a+a^2=k^2 at he
  have hd : 3 ∣ k^2 := ⟨a^2, by nlinarith⟩
  have hk := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd
  have hf := prime_six he h.2.2.2 (by decide : Nat.Prime 3) hk
  contradiction
end Hohn

namespace Hohn
open OMA.S_oeis_a387031

private def ordered (i : Bool) (v : ℕ × ℕ) : ℕ × ℕ := if i then v.swap else v

private theorem ordered_inj {a b : ℕ × ℕ} {i j : Bool}
    (ha : a.1<a.2) (hb : b.1<b.2) (he : ordered i a=ordered j b) : a=b ∧ i=j := by
  obtain ⟨a₁,a₂⟩ := a
  obtain ⟨b₁,b₂⟩ := b
  cases i <;> cases j <;> simp_all [ordered, Prod.ext_iff, Prod.swap] <;> omega

private theorem result : ∀ k : ℕ, HasWalk k →
    4 ≤ k.primeFactors.card ∧ ∀ p ∈ k.primeFactors, p%6=1 := by
  classical
  rintro k ⟨w,hw,hstep,hpair,hsum⟩
  have getStep (i : Fin w.length) := hstep (w.get i) (List.get_mem w i)
  choose base hgood ho using getStep
  have base_inj : Function.Injective base := by
    intro i j h
    have impossible (u v : Fin w.length) (huv : u<v) (hbase : base u=base v) : False := by
      apply List.pairwise_iff_get.mp hpair u v huv
      exact ⟨castVec (base v),hbase ▸ ho u, ho v⟩
    rcases lt_trichotomy i j with hi|hi|hi
    · exact (impossible _ _ hi h).elim
    · exact hi
    · exact (impossible _ _ hi h.symm).elim
  have hwpos : 0<w.length := List.length_pos_iff.mpr hw
  let i₀ : Fin w.length := ⟨0,hwpos⟩
  have hp := toPrim (hgood i₀)
  have hk : 0<k := lt_of_le_of_lt (Nat.zero_le _) (bounds hp).1
  have hlen := walk_length hk hw hstep hpair hsum
  have hmod (p) (h : p∈k.primeFactors) : p%6=1 := by
    have hm := Nat.mem_primeFactors.mp h
    exact prime_six hp.2.2.1 hp.2.2.2 hm.1 hm.2.1
  refine ⟨?_,hmod⟩
  have hf : (k^2).primeFactors = k.primeFactors := Nat.primeFactors_pow k (by decide)
  have h3 (p) (h : p∈(k^2).primeFactors) : p≠3 := by
    rw [hf] at h
    have := hmod p h
    omega
  obtain ⟨F,hF⟩ := root_embedding (pow_ne_zero 2 hk.ne') h3 _ (slope_root hp)
  let point (ix : Fin w.length × Bool) := ordered ix.2 (base ix.1)
  have valid (ix) : Prim k (point ix) := by
    rcases ix with ⟨i,b⟩
    cases b
    · exact toPrim (hgood i)
    · exact swapPrim (toPrim (hgood i))
  let code (ix : Fin w.length × Bool) := F ⟨slope k (point ix),slope_root (valid ix)⟩
  have hc : Function.Injective code := by
    intro ix jx hx
    have hval := congrArg Subtype.val (hF hx)
    have he := slope_inj (valid ix) (valid jx) hval
    have h := ordered_inj (strictGood (hgood ix.1)) (strictGood (hgood jx.1)) he
    exact Prod.ext (base_inj h.1) h.2
  have hcard := Fintype.card_le_of_injective _ hc
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_fun,
    Fintype.card_coe,hf] at hcard
  by_contra! hs
  have hh : 2^k.primeFactors.card ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
  omega
end Hohn

theorem OMA.solution : type_of% @OMA.S_oeis_a387031.main := Hohn.result
