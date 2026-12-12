import OMAReductions.R_oeis_a349537_R3


open Finset
namespace DiscriminatorCollision

def f {K : Type*} [Field K] (x : K) := x^2*(x^3+1)

section Ratio
variable {K : Type*} [Field K] [DecidableEq K]
abbrev Pair (K : Type*) [Field K] := {z : K×K // z.1 ≠ z.2 ∧ f z.1 = f z.2}

omit [DecidableEq K] in
lemma equation {x r : K} (hx : x≠0) :
    f x = f (r*x) ↔ (r^5-1)*x^3=1-r^2 := by
  have E : x^2*((r^5-1)*x^3-(1-r^2))=f (r*x)-f x := by unfold f; ring
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hx)
    rw [E,h,sub_self]
  · intro h
    rw [h,sub_self,mul_zero] at E
    exact (sub_eq_zero.mp E.symm).symm

omit [DecidableEq K] in
lemma cube_at_zero (hc : Function.Injective (fun x : K => x^3))
    {y : K} (hy : y≠0) (h : f 0=f y) : y=-1 := by
  have H : y^3+1=0 := (mul_eq_zero.mp (by simpa [f] using h.symm)).resolve_left (pow_ne_zero 2 hy)
  apply hc
  change y^3=(-1:K)^3
  linear_combination H

def ratio (z : Pair K) : K := if z.val.1=0 then -1 else z.val.2/z.val.1

lemma ratio_info (hneg : (-1:K)≠1) (z : Pair K) (hx : z.val.1≠0) :
    let r := ratio z
    z.val.2=r*z.val.1 ∧ r≠-1 ∧ r^5≠1 ∧ (r^5-1)*z.val.1^3=1-r^2 := by
  dsimp only
  have hy : z.val.2=ratio z*z.val.1 := by simp [ratio,hx]
  have E := (equation hx).mp (hy ▸ z.property.2)
  have h1 : ratio z ≠1 := by intro h; rw [h,one_mul] at hy; exact z.property.1 hy.symm
  have hn : ratio z ≠ -1 := by
    intro h
    rw [h] at E
    norm_num at E
    have two := E.resolve_right hx
    exact hneg (by linear_combination -two)
  refine ⟨hy,hn,?_,E⟩
  intro h
  have hs : (ratio z)^2=1 := by rw [h] at E; linear_combination E
  exact (sq_ne_one_iff.mpr ⟨h1,hn⟩) hs

lemma ratio_bijective (hneg : (-1:K)≠1) (hc : Function.Bijective (fun x : K => x^3)) :
    ∃ e : Pair K ≃ {r : K // r^5≠1}, ∀ z, (e z).val=ratio z := by
  have hpow : (-1:K)^5≠1 := by rw [show (-1:K)^5=-1 by ring]; exact hneg
  let g (z : Pair K) : {r : K // r^5≠1} :=
    ⟨ratio z,by by_cases h : z.val.1=0
                · simpa [ratio,h] using hpow
                · exact (ratio_info hneg z h).2.2.1⟩
  have hbij : Function.Bijective g := by
    constructor
    · intro a b hab
      have hr : ratio a=ratio b := congrArg Subtype.val hab
      apply Subtype.ext
      apply Prod.ext
      · by_cases ha : a.val.1=0
        · have hb : b.val.1=0 := by
            by_contra hb
            exact (ratio_info hneg b hb).2.1 (by simpa [ratio,ha] using hr.symm)
          exact ha.trans hb.symm
        · have hb : b.val.1≠0 := by
            intro hb
            exact (ratio_info hneg a ha).2.1 (by simpa [ratio,hb] using hr)
          have A := ratio_info hneg a ha
          have B := ratio_info hneg b hb
          apply hc.1
          have eq := A.2.2.2
          rw [hr] at eq
          exact mul_left_cancel₀ (sub_ne_zero.mpr B.2.2.1) (eq.trans B.2.2.2.symm)
      · by_cases ha : a.val.1=0
        · have hb : b.val.1=0 := by
            by_contra hb
            exact (ratio_info hneg b hb).2.1 (by simpa [ratio,ha] using hr.symm)
          have unique (z : Pair K) (hz : z.val.1=0) : z.val.2=-1 :=
            cube_at_zero hc.1 (by have := z.property.1; simpa [hz,ne_comm] using this) (hz ▸ z.property.2)
          exact (unique a ha).trans (unique b hb).symm
        · have hb : b.val.1≠0 := by
            intro hb
            exact (ratio_info hneg a ha).2.1 (by simpa [ratio,hb] using hr)
          obtain ⟨ha',_,_,A⟩ := ratio_info hneg a ha
          obtain ⟨hb',_,hr',B⟩ := ratio_info hneg b hb
          rw [hr] at A ha'
          have eq := hc.1 (mul_left_cancel₀ (sub_ne_zero.mpr hr') (A.trans B.symm))
          rw [ha',hb',eq]
    · rintro ⟨r,h5⟩
      by_cases hm : r=-1
      · have ne : (0:K) ≠ -1 := by simp
        refine ⟨⟨(0,-1),ne,by unfold f; dsimp; ring⟩,Subtype.ext ?_⟩
        simp [g,ratio,hm]
      · have hr : r≠1 := by intro h; simp [h] at h5
        have hsq := sq_ne_one_iff.mpr ⟨hr,hm⟩
        have hd := sub_ne_zero.mpr h5
        obtain ⟨x,hx⟩ := hc.2 ((1-r^2)/(r^5-1))
        change x^3=(1-r^2)/(r^5-1) at hx
        have hx0 : x≠0 := by
          intro h
          have hh := div_ne_zero (sub_ne_zero.mpr (Ne.symm hsq)) hd
          simp [h] at hx
          exact hh hx.symm
        have hne : x≠r*x := by
          intro h
          exact hr (mul_right_cancel₀ hx0 (h.symm.trans (one_mul x).symm))
        have eq : f x=f (r*x) := (equation hx0).mpr (by rw [hx]; field_simp)
        refine ⟨⟨(x,r*x),hne,eq⟩,Subtype.ext ?_⟩
        simp [g,ratio,hx0]
  exact ⟨Equiv.ofBijective g hbij,fun _ => rfl⟩

end Ratio

lemma cube_bij {p : ℕ} [Fact p.Prime] (hp : p%3=2) :
    Function.Bijective (fun x : ZMod p => x^3) := by
  let e := (2*p-1)/3
  have he : 3*e=(p-1)*2+1 := by dsimp [e]; omega
  have inverse (x : ZMod p) : x^(3*e)=x := by
    by_cases h : x=0
    · rw [h,he]
      simp
    · rw [he,pow_succ,pow_mul,ZMod.pow_card_sub_one_eq_one h,one_pow,one_mul]
  constructor
  · intro x y h
    simpa only [← pow_mul,inverse] using congrArg (fun z : ZMod p => z^e) h
  · intro x
    exact ⟨x^e,by change (x^e)^3=x; rw [← pow_mul,Nat.mul_comm,inverse]⟩

open Polynomial in
lemma fifth_count {p : ℕ} [Fact p.Prime] :
    (univ.filter (fun r : ZMod p => r^5=1)).card = Nat.gcd 5 (p-1) := by
  let S := univ.filter (fun r : ZMod p => r^5=1)
  change S.card=_
  have hS : S = nthRootsFinset 5 (1 : ZMod p) := by ext r; simp [S,mem_nthRootsFinset]
  by_cases hd : 5 ∣ p-1
  · have H : 5 ∣ Nat.card (ZMod p)ˣ := by rwa [Nat.card_eq_fintype_card,ZMod.card_units]
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := (ZMod p)ˣ) 5 H
    have root : IsPrimitiveRoot (u : ZMod p) 5 := IsPrimitiveRoot.iff_orderOf.mpr (by rwa [orderOf_units])
    rw [hS,root.card_nthRootsFinset,Nat.gcd_eq_left hd]
  · have hc : Nat.Coprime 5 (p-1) := Nat.prime_five.coprime_iff_not_dvd.mpr hd
    have hs : S={1} := by
      ext r
      simp only [S,mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro h
        have h0 : r≠0 := by intro hh; simp [hh] at h
        have dvd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h)
          (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0))
        rw [hc.gcd_eq_one] at dvd
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp dvd)
      · rintro rfl; simp
    rw [hs,card_singleton,hc.gcd_eq_one]

/-- Number of ordered, distinct collision pairs (including zero arguments). -/
theorem count_collisions {p : ℕ} [Fact p.Prime] (hp : p%3=2) (hodd : 2<p) :
    Fintype.card (Pair (ZMod p)) + Nat.gcd 5 (p-1) = p := by
  have hn : (-1:ZMod p)≠1 := by
    intro h
    have ht : (2:ZMod p)=0 := by linear_combination -h
    have hd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp ht
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hodd) hd
  obtain ⟨e,_⟩ := ratio_bijective hn (cube_bij hp)
  rw [Fintype.card_congr e,Fintype.card_subtype,← fifth_count (p:=p)]
  simpa only [Finset.card_univ,ZMod.card,not_not] using
    Finset.card_filter_add_card_filter_not (s:=univ) (p:=fun x : ZMod p => x^5≠1)

open Polynomial
noncomputable def diffPoly {K : Type*} [Field K] (d : K) : K[X] :=
  C 5*X^4+C (10*d)*X^3+C (10*d^2)*X^2+C (5*d^3+2)*X+C (d^4+d)

lemma diffPoly_eval {K : Type*} [Field K] (d x : K) :
    d*(diffPoly d).eval x=f (x+d)-f x := by simp [diffPoly,f]; ring

lemma diffPoly_ne {K : Type*} [Field K] (d : K) (h2 : (2:K)≠0) : diffPoly d≠0 := by
  intro h
  have H := congrArg (fun P : K[X] => P.coeff 4) h
  have h5 : (5:K)=0 := by
    simp only [diffPoly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at H
    simpa using H
  have I := congrArg (fun P : K[X] => P.coeff 1) h
  apply h2
  simp only [diffPoly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at I
  simpa [h5] using I

lemma diff_count {p : ℕ} [Fact p.Prime] (hp : 2<p) {d : ZMod p} (hd : d≠0) :
    (univ.filter (fun x : ZMod p => f x=f (x+d))).card ≤ 4 := by
  have h2 : (2:ZMod p)≠0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hn := diffPoly_ne d h2
  have deg : (diffPoly d).natDegree ≤ 4 := by unfold diffPoly; compute_degree
  apply le_trans (card_le_degree_of_subset_roots (p:=diffPoly d) ?_) deg
  intro x hx
  rw [mem_roots hn,IsRoot]
  have H := (mem_filter.mp hx).2
  exact (mul_eq_zero.mp (show d*(diffPoly d).eval x=0 by rw [diffPoly_eval,H,sub_self])).resolve_left hd

def gap {p : ℕ} [Fact p.Prime] (z : Pair (ZMod p)) := z.val.2-z.val.1

def gaps (p : ℕ) [Fact p.Prime] := univ.image (gap (p:=p))

theorem gap_count {p : ℕ} [Fact p.Prime] (hp : p%3=2) (hodd : 2<p) :
    p ≤ 4*(gaps p).card + Nat.gcd 5 (p-1) := by
  have bound (d : ZMod p) (hd : d ∈ gaps p) :
      (univ.filter (fun z : Pair (ZMod p) => gap z=d)).card ≤ 4 := by
    obtain ⟨z,_,hz⟩ := mem_image.mp hd
    have dn : d≠0 := by
      intro h
      exact z.property.1 (sub_eq_zero.mp (hz.trans h)).symm
    apply le_trans (card_le_card_of_injOn (fun z : Pair (ZMod p) => z.val.1) ?_ ?_)
      (diff_count hodd dn)
    · intro a ha
      have ha' := (mem_filter.mp ha).2
      have eq : a.val.2=a.val.1+d := by change a.val.2-a.val.1=d at ha'; linear_combination ha'
      exact mem_filter.mpr ⟨mem_univ _,eq ▸ a.property.2⟩
    · intro a ha b hb heq
      have A : a.val.2-a.val.1=d := (mem_filter.mp ha).2
      have B : b.val.2-b.val.1=d := (mem_filter.mp hb).2
      exact Subtype.ext (Prod.ext heq (by change a.val.1=b.val.1 at heq; linear_combination A-B+heq))
  have fiber := card_eq_sum_card_fiberwise (s:=univ) (t:=gaps p) (f:=gap)
                  (fun z hz => mem_image_of_mem gap hz)
  have H : (∑ d ∈ gaps p, (univ.filter (fun z : Pair (ZMod p) => gap z=d)).card)
      ≤ ∑ _d ∈ gaps p, (4:ℕ) := Finset.sum_le_sum bound
  have B : Fintype.card (Pair (ZMod p)) ≤ 4*(gaps p).card := by
    calc
      _ = _ := card_univ.symm.trans fiber
      _ ≤ _ := H
      _ = _ := by simp [Nat.mul_comm]
  exact (count_collisions hp hodd).symm.trans_le (Nat.add_le_add_right B _)

/-- Lift a usable prime-field gap k*a to a collision modulo a*p. -/
theorem lift_gap {p a k : ℕ} [Fact p.Prime] (ha : 0<a) (hk : 0<k)
    (hc : a.Coprime p) (hgap : ((k*a:ℕ):ZMod p) ∈ gaps p) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ p ∧ i < i+k*a ∧
      33*i^2*(i^3+1) ≡ 33*(i+k*a)^2*((i+k*a)^3+1) [MOD a*p] := by
  obtain ⟨z,_,hz⟩ := mem_image.mp hgap
  let i := (z.val.1-1).val+1
  have hi : (i:ZMod p)=z.val.1 := by simp [i]
  have hi_le : i ≤ p := Nat.succ_le_of_lt (ZMod.val_lt (z.val.1-1))
  have hz' : z.val.2=z.val.1+(k*a:ℕ) := by change z.val.2-z.val.1=_ at hz; linear_combination hz
  have he : f (i:ZMod p)=f ((i+k*a:ℕ):ZMod p) := by
    rw [Nat.cast_add i (k*a),hi,← hz']; exact z.property.2
  have eqp : 33*i^2*(i^3+1) ≡ 33*(i+k*a)^2*((i+k*a)^3+1) [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    unfold f at he
    push_cast at he
    linear_combination 33*he
  have eqi : i ≡ i+k*a [MOD a] := by simp [Nat.ModEq,Nat.add_mod]
  have eqa := ((Nat.ModEq.refl 33).mul (eqi.pow 2)).mul ((eqi.pow 3).add (Nat.ModEq.refl 1))
  exact ⟨i,by dsimp [i]; omega,hi_le,Nat.lt_add_of_pos_right (Nat.mul_pos hk ha),(Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨eqa,eqp⟩⟩

lemma gap_nonzero {p : ℕ} [Fact p.Prime] {d : ZMod p} (h : d∈gaps p) : d≠0 := by
  obtain ⟨z,_,hz⟩ := mem_image.mp h
  exact fun H => z.property.1 (sub_eq_zero.mp (hz.trans H)).symm

lemma neg_gap {p : ℕ} [Fact p.Prime] {d : ZMod p} (h : d∈gaps p) : -d∈gaps p := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  let z' : Pair (ZMod p) := ⟨(z.val.2,z.val.1),z.property.1.symm,z.property.2.symm⟩
  exact mem_image.mpr ⟨z',mem_univ _,by dsimp [gap,z']; abel⟩

/-- Symmetry of the usable gaps gives one in a short initial interval of
multiples of each nonzero cofactor. -/
theorem short_shift {p a : ℕ} [Fact p.Prime] (hp : p%3=2) (hodd : 2<p) (hc : a.Coprime p) :
    ∃ k : ℕ, 0<k ∧ 8*k ≤ 3*p+4+Nat.gcd 5 (p-1) ∧ ((k*a:ℕ):ZMod p) ∈ gaps p := by
  have ha : (a:ZMod p)≠0 := by
    intro hh
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hc.symm
      ((ZMod.natCast_eq_zero_iff a p).mp hh)
  let scale (d : ZMod p) := (d/(a:ZMod p)).val
  have inj : Function.Injective scale := fun x y h =>
    (div_left_inj' ha).mp (ZMod.val_injective p h)
  let S := (gaps p).image scale
  have hnon : (gaps p).Nonempty := by
    have ne : (0:ZMod p) ≠ -1 := by simp
    exact ⟨_,mem_image_of_mem gap (mem_univ (⟨(0,-1),ne,by unfold f; dsimp; ring⟩ : Pair (ZMod p)))⟩
  have hs : S.Nonempty := hnon.image scale
  let k := S.min' hs
  have hk : k ∈ S := min'_mem S hs
  obtain ⟨d,hd,hdk⟩ := mem_image.mp hk
  have d0 := gap_nonzero hd
  have hk0 : 0<k := by
    have df := div_ne_zero d0 ha
    have nz : scale d≠0 := by simpa [scale] using df
    omega
  have lower (e : ZMod p) (h : e∈gaps p) : k ≤ scale e := min'_le S _ (mem_image_of_mem scale h)
  have interval : S ⊆ Icc k (p-k) := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    refine mem_Icc.mpr ⟨lower e he,?_⟩
    have hh := lower (-e) (neg_gap he)
    let : NeZero (e/(a:ZMod p)) := ⟨div_ne_zero (gap_nonzero he) ha⟩
    dsimp [scale] at hh ⊢
    rw [neg_div,ZMod.val_neg_of_ne_zero] at hh
    have := ZMod.val_lt (e/(a:ZMod p))
    omega
  have size := card_le_card interval
  rw [Nat.card_Icc,show S.card=(gaps p).card from card_image_of_injective _ inj] at size
  have lo := mem_Icc.mp (interval hk)
  have bound := gap_count hp hodd
  refine ⟨k,hk0,by omega,?_⟩
  rw [← hdk,Nat.cast_mul]
  simpa [scale,ha] using hd

end DiscriminatorCollision

open DiscriminatorCollision in
theorem OMA.solution : OMA.R_oeis_a349537_R3.H1 := by
  intro n m admissible p a hprime hp hodd ha hc hm
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨k,hk,hb,hd⟩ := short_shift hp hodd hc
  obtain ⟨i,hi,hip,hij,he⟩ := lift_gap ha hk hc hd
  have bound : k≤(3*p+4+Nat.gcd 5 (p-1))/8 := by omega
  by_contra! h
  have hle : i+k*a ≤ n := (Nat.add_le_add hip (Nat.mul_le_mul_right a bound)).trans h
  exact admissible.2 i (i+k*a) hi hij hle (hm ▸ he)
