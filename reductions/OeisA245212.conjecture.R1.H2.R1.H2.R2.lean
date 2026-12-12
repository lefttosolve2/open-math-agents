import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1

/-! Strip two coprime odd primes of exponent one at once. For a fixed odd
core the dyadic exponent has a bound independent of both primes, and a
single integer factorization recovers the unordered prime pairs. -/
namespace OMA.R_OeisA245212_conjecture_R1_H2_R1_H2_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Credit: @DomTheDeveloper, for the quotient criterion and the divisor-moment identities.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99fadacd13a361230271adf615f194aaa5de7da2/reductions/OeisA245212.conjecture.R1.H2.R1.lean (via LTS Wiki)
open private OMA.R_OeisA245212_conjecture_R1_H2_R1.moment_mul
  OMA.R_OeisA245212_conjecture_R1_H2_R1.moment_at_power
  OMA.R_OeisA245212_conjecture_R1_H2_R1.linear_criterion
  OMA.R_OeisA245212_conjecture_R1_H2_R1.equality_nat
  from OMAReductions.R_OeisA245212_conjecture_R1_H2_R1

private lemma Wmul {u v : ℕ} (h : u.Coprime v) : (∑ d ∈ (u*v).divisors, d*d.divisors.card)=(∑ d ∈ u.divisors, d*d.divisors.card)*(∑ d ∈ v.divisors, d*d.divisors.card) := OMA.R_OeisA245212_conjecture_R1_H2_R1.moment_mul u v h
private lemma Smul {u v : ℕ} (h : u.Coprime v) : σ 1 (u*v)=σ 1 u*σ 1 v :=
  isMultiplicative_sigma.map_mul_of_coprime h
private lemma Tmul {u v : ℕ} (h : u.Coprime v) : (u*v)*(u*v).divisors.card=(u*u.divisors.card)*(v*v.divisors.card) := by
  simp only [h.card_divisors_mul]; ring
private lemma prime_values {p : ℕ} (hp : p.Prime) :
  let W (u : ℕ) := ∑ d ∈ u.divisors, d*d.divisors.card
  let S (u : ℕ) := σ 1 u
  let T (u : ℕ) := u*u.divisors.card
  W p=1+2*p ∧ S p=1+p ∧ T p=2*p := by
  intro W S T
  have hw := OMA.R_OeisA245212_conjecture_R1_H2_R1.moment_at_power p 1 hp
  have hs := sigma_apply_prime_pow (k:=1) hp (i:=1)
  simp [sum_range_succ] at hw
  refine ⟨?_,?_,?_⟩
  · unfold W; linarith
  · simpa [S,sum_range_succ] using hs
  · have hc := congrArg Finset.card (Nat.divisors_prime_pow hp 1)
    simp at hc
    simp [T,hc,Nat.mul_comm]

private lemma dyadic (k : ℕ) :
  let W (u : ℕ) := ∑ d ∈ u.divisors, d*d.divisors.card
  let T (u : ℕ) := u*u.divisors.card
  W (2^k)=k*2^(k+1)+1 ∧ T (2^k)=(k+1)*2^k := by
  intro W T
  constructor
  · unfold W
    rw [OMA.R_OeisA245212_conjecture_R1_H2_R1.moment_at_power _ _ Nat.prime_two]
    induction k with
    | zero => norm_num
    | succ k ih => rw [sum_range_succ,ih,pow_succ (2:ℕ) (k+1)]; ring
  · simp [T,Nat.divisors_prime_pow Nat.prime_two,Nat.mul_comm]

private lemma endpoint_le (u : ℕ) (hu : 0<u) : u*u.divisors.card ≤ ∑ d ∈ u.divisors, d*d.divisors.card :=
  single_le_sum (f:=fun d : ℕ => d*d.divisors.card) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self _ hu.ne')

private lemma endpoint_lt (u : ℕ) (hu : 1<u) :
  let W (u : ℕ) := ∑ d ∈ u.divisors, d*d.divisors.card
  let T (u : ℕ) := u*u.divisors.card
  T u < W u := by
  intro W T
  have hsub : ({1,u} : Finset ℕ) ⊆ u.divisors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have he := sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => d*d.divisors.card)
    hsub (fun _ _ _ => Nat.zero_le _)
  have ne : 1≠u := by omega
  simp only [sum_insert (show 1∉({u}:Finset ℕ) by simpa using ne),sum_singleton,
    Nat.divisors_one,card_singleton,mul_one] at he
  unfold T W; omega

/-- If v consists of the stripped primes, their weighted moment is odd and
their divisor sum even. The dyadic bound then depends on u alone. -/
private lemma screen {k u v : ℕ} (hu : Odd u) (hv : Odd v) (hc : u.Coprime v)
    (hw : Odd (∑ d ∈ v.divisors, d*d.divisors.card)) (hs : Even (σ 1 v)) (hk : 0<k)
    (heq : OeisA245212.a (2^k*(u*v)) = (σ 1 (2^k*(u*v)) : ℤ)) :
  let W (u : ℕ) := ∑ d ∈ u.divisors, d*d.divisors.card
  let S (u : ℕ) := σ 1 u
  let T (u : ℕ) := u*u.divisors.card
  1<u ∧ Even (W u) ∧ k ∈ Icc 1 (T u/(W u-T u)) ∧ k*(W u-T u)<T u := by
  intro W S T
  have wm {x y : ℕ} (h : x.Coprime y) : W (x*y)=W x*W y := Wmul h
  have sm {x y : ℕ} (h : x.Coprime y) : S (x*y)=S x*S y := Smul h
  have tm {x y : ℕ} (h : x.Coprime y) : T (x*y)=T x*T y := Tmul h
  change Odd (W v) at hw
  change Even (S v) at hs
  have powVals : W (2^k)=k*2^(k+1)+1 ∧ T (2^k)=(k+1)*2^k := dyadic k
  have hcop := (Nat.coprime_two_left.mpr (hu.mul hv)).pow_left k
  have hpos := Nat.mul_pos hu.pos hv.pos
  have he := (OMA.R_OeisA245212_conjecture_R1_H2_R1.equality_nat _ (Nat.mul_ne_zero (by positivity) hpos.ne')).mp heq
  change W (2^k*(u*v))+S (2^k*(u*v))=2*(2^k*(u*v))*(2^k*(u*v)).divisors.card at he
  rw [show 2*(2^k*(u*v))*(2^k*(u*v)).divisors.card = 2*T (2^k*(u*v)) by unfold T; ring,
    wm hcop,sm hcop,tm hcop,wm hc,sm hc,tm hc,powVals.1,powVals.2] at he
  have ws : Even (W u) := by
    by_contra hn
    have huodd := Nat.not_even_iff_odd.mp hn
    have hd : Odd (k*2^(k+1)+1) := by
      exact ⟨k*2^k,by rw [pow_succ]; ring⟩
    have bad := (hd.mul (huodd.mul hw)).add_even ((hs.mul_left (S u)).mul_left (S (2^k)))
    rw [he] at bad
    exact bad.not_two_dvd_nat (dvd_mul_right _ _)
  have hu1 : 1<u := by
    by_contra! h
    obtain rfl : u=1 := by have := hu.pos; omega
    simp [W] at ws
  have hTv : 0<T v := Nat.mul_pos hv.pos (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hv.pos.ne'⟩)
  have hWu : 0<W u := by have hl : T u<W u := endpoint_lt u hu1; omega
  have hWv : 0<W v := lt_of_lt_of_le hTv (endpoint_le v hv.pos)
  have htwo : 0<2^(k+1) := by positivity
  have exp := pow_succ (2:ℕ) k
  have hstrict : 2^(k+1)*(k*W u*T v) < 2^(k+1)*((k+1)*T u*T v) := by
    have hb := Nat.mul_le_mul_left (k*2^(k+1)*W u) (show T v≤W v from endpoint_le v hv.pos)
    have hposW := Nat.mul_pos hWu hWv
    nlinarith only [he,hb,hposW,Nat.zero_le (S (2^k)*(S u*S v)),exp,
      congrArg (fun z : ℕ => z*((k+1)*T u*T v)) exp]
  have hcan := (Nat.mul_lt_mul_right hTv).mp ((Nat.mul_lt_mul_left htwo).mp hstrict)
  have hdiff : W u-T u+T u=W u := Nat.sub_add_cancel (endpoint_le u hu.pos)
  have hbound : k*(W u-T u)<T u := by nlinarith only [hcan,congrArg (fun z : ℕ => k*z) hdiff]
  exact ⟨hu1,ws,mem_Icc.mpr ⟨hk,Nat.le_div_iff_mul_le (by have hl : T u<W u := endpoint_lt u hu1; omega) |>.mpr hbound.le⟩,hbound⟩

private lemma pair_equation {c p q : ℕ} (hc : 0<c) (hp : p.Prime) (hq : q.Prime)
    (hpc : p.Coprime c) (hqc : q.Coprime c) (hpq : p.Coprime q)
    (heq : OeisA245212.a (c*(p*q))=(σ 1 (c*(p*q)) : ℤ)) :
  let W (u : ℕ) := ∑ d ∈ u.divisors, d*d.divisors.card
  let S (u : ℕ) := σ 1 u
  let T (u : ℕ) := u*u.divisors.card
  let N (u : ℕ) := W u+S u
  let A (c : ℕ) := 8*T c-(4*W c+S c)
  let B (c : ℕ) := 2*W c+S c
  0<A c ∧ A c*p*q=B c*(p+q)+N c := by
  intro W S T N A B
  have wm {x y : ℕ} (h : x.Coprime y) : W (x*y)=W x*W y := Wmul h
  have sm {x y : ℕ} (h : x.Coprime y) : S (x*y)=S x*S y := Smul h
  have tm {x y : ℕ} (h : x.Coprime y) : T (x*y)=T x*T y := Tmul h
  have vP : W p=1+2*p ∧ S p=1+p ∧ T p=2*p := prime_values hp
  have vQ : W q=1+2*q ∧ S q=1+q ∧ T q=2*q := prime_values hq
  have hn := (OMA.R_OeisA245212_conjecture_R1_H2_R1.equality_nat _ (Nat.mul_ne_zero hc.ne' (Nat.mul_ne_zero hp.ne_zero hq.ne_zero))).mp heq
  change W (c*(p*q))+S (c*(p*q))=2*(c*(p*q))*(c*(p*q)).divisors.card at hn
  have hc' := hpc.symm.mul_right hqc.symm
  rw [show 2*(c*(p*q))*(c*(p*q)).divisors.card=2*T (c*(p*q)) by unfold T; ring,
    wm hc',sm hc',tm hc',wm hpq,sm hpq,tm hpq,
    vP.1,vP.2.1,vP.2.2,
    vQ.1,vQ.2.1,vQ.2.2] at hn
  have posT : 0<T c := Nat.mul_pos hc (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hc.ne'⟩)
  have wpos : 0<W c := posT.trans_le (endpoint_le c hc)
  have aux : (4*W c+S c)*(p*q)+(B c*(p+q)+N c)=8*T c*(p*q) := by
    unfold B N; nlinarith only [hn]
  have lt : 4*W c+S c<8*T c := by
    by_contra! h
    have := Nat.mul_le_mul_right (p*q) h
    dsimp [N,B] at aux; omega
  have hA := Nat.sub_add_cancel lt.le
  refine ⟨Nat.sub_pos_of_lt lt,?_⟩
  change (8*T c-(4*W c+S c))*p*q=_
  nlinarith only [aux,congrArg (fun z : ℕ => z*(p*q)) hA]

private lemma factors {a b s p q : ℕ} (ha : 0<a) (hs : 0<s)
    (eqn : a*p*q=b*(p+q)+s) :
    ∃ d ∈ (b^2+a*s).divisors,
      let e := (b^2+a*s)/d
      d+b=a*p ∧ e+b=a*q := by
  have hleft : b<a*p := by
    by_contra! h
    nlinarith only [eqn,Nat.mul_le_mul_right q h,Nat.zero_le (b*p),hs]
  have hright : b<a*q := by
    by_contra! h
    nlinarith only [eqn,Nat.mul_le_mul_right p h,Nat.zero_le (b*q),hs]
  let d := a*p-b
  let e := a*q-b
  have hd : d+b=a*p := Nat.sub_add_cancel hleft.le
  have he : e+b=a*q := Nat.sub_add_cancel hright.le
  have prod : d*e=b^2+a*s := by
    have h := congrArg (fun z : ℕ => a*z) eqn
    nlinarith only [h,congrArg₂ (·*·) hd he,congrArg (fun z : ℕ => b*z) hd,
      congrArg (fun z : ℕ => b*z) he]
  have pos : 0<b^2+a*s := by positivity
  refine ⟨d,Nat.mem_divisors.mpr ⟨⟨e,prod.symm⟩,pos.ne'⟩,hd,?_⟩
  have hdpos : 0<d := Nat.sub_pos_of_lt hleft
  rwa [←prod,Nat.mul_div_cancel_left _ hdpos]

/-- The only single-prime tests left have a powerful odd cofactor. For each
such cofactor both the dyadic exponent range and the quotient are explicit. -/
def H1 : Prop :=
  let W (u : ℕ) := ∑ d ∈ u.divisors, d*d.divisors.card
  let S (u : ℕ) := σ 1 u
  let T (u : ℕ) := u*u.divisors.card
  let N (u : ℕ) := W u+S u
  let D (u : ℕ) := 4*u*u.divisors.card-(2*W u+S u)
  ∀ u : ℕ, Odd u → 1 < u → Even (W u) →
  (∀ q v : ℕ, q.Prime → q.Coprime v → u ≠ q*v) →
  ∀ k ∈ Icc 1 (T u / (W u-T u)), k*(W u-T u) < T u →
    let b := 2^k*u
    let p := N b/D b
    ¬(0<D b ∧ D b ∣ N b ∧ p.Prime ∧ Odd p ∧ p.Coprime b)

/-- With two simple odd primes stripped, enumerate divisors of K. Both
candidate primes are recovered from one divisor, including the divisibility
and coprimality filters needed by the original equation. -/
def H2 : Prop :=
  let W (u : ℕ) := ∑ d ∈ u.divisors, d*d.divisors.card
  let S (u : ℕ) := σ 1 u
  let T (u : ℕ) := u*u.divisors.card
  let N (u : ℕ) := W u+S u
  let A (c : ℕ) := 8*T c-(4*W c+S c)
  let B (c : ℕ) := 2*W c+S c
  let K (c : ℕ) := B c^2+A c*N c
  ∀ u : ℕ, Odd u → 1 < u → Even (W u) →
  ∀ k ∈ Icc 1 (T u / (W u-T u)), k*(W u-T u) < T u →
    let c := 2^k*u
    ∀ d ∈ (K c).divisors,
      let e := K c/d
      let p := (d+B c)/A c
      let q := (e+B c)/A c
      ¬(0<A c ∧ A c ∣ d+B c ∧ A c ∣ e+B c ∧
        p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p≠q ∧ p.Coprime c ∧ q.Coprime c)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R1.H2 := by
  let W (u : ℕ) := ∑ d ∈ u.divisors, d*d.divisors.card
  let S (u : ℕ) := σ 1 u
  let T (u : ℕ) := u*u.divisors.card
  let N (u : ℕ) := W u+S u
  let D (u : ℕ) := 4*u*u.divisors.card-(2*W u+S u)
  let A (c : ℕ) := 8*T c-(4*W c+S c)
  let B (c : ℕ) := 2*W c+S c
  let K (c : ℕ) := B c^2+A c*N c
  intro single pair b hb hbe
  let p := N b/D b
  change ¬(0<D b ∧ D b∣N b ∧ p.Prime ∧ Odd p ∧ p.Coprime b)
  rintro h
  obtain ⟨hD,hdvd,hp,hop,hpb⟩ := h
  have hlin : N b = p*D b := (Nat.div_mul_cancel hdvd).symm
  have eqn := (OMA.R_OeisA245212_conjecture_R1_H2_R1.linear_criterion p b hp hb hpb).mpr ⟨hD,hlin⟩
  obtain ⟨k,w,hw,rep⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb.ne' 2 (by decide)
  have how := Nat.not_even_iff_odd.mp (fun he => hw (even_iff_two_dvd.mp he))
  have hk : 0<k := by
    by_contra! h
    have z : k=0 := by omega
    rw [rep,z,pow_zero,one_mul] at hbe
    exact hw (even_iff_two_dvd.mp hbe)
  have hpw : p.Coprime w := (rep ▸ hpb).of_dvd_right (dvd_mul_left _ _)
  have vp : W p=1+2*p ∧ S p=1+p ∧ T p=2*p := prime_values hp
  have hwp : Odd (W p) := by rw [vp.1]; exact ⟨p,by omega⟩
  have hsp : Even (S p) := by rw [vp.2.1]; obtain ⟨i,hi⟩ := hop; exact ⟨i+1,by omega⟩
  by_cases peel : ∃ q v : ℕ, q.Prime ∧ q.Coprime v ∧ w=q*v
  · obtain ⟨q,u,hq,hqu,hwu⟩ := peel
    have hquodd : Odd (q*u) := hwu ▸ how
    obtain ⟨hoq,hou⟩ := Nat.odd_mul.mp hquodd
    have hpqu : p.Coprime (q*u) := hwu ▸ hpw
    have hpq := hpqu.of_dvd_right (dvd_mul_right q u)
    have hpu := hpqu.of_dvd_right (dvd_mul_left u q)
    have hpair : W q=1+2*q ∧ S q=1+q ∧ T q=2*q := prime_values hq
    have hwq : Odd (W q) := by rw [hpair.1]; exact ⟨q,by omega⟩
    have hWV : Odd (W (p*q)) := by
      rw [show W (p*q)=W p*W q from Wmul hpq]; exact hwp.mul hwq
    have hSV : Even (S (p*q)) := by
      rw [show S (p*q)=S p*S q from Smul hpq]; exact hsp.mul_right _
    have repr : p*b=2^k*(u*(p*q)) := by rw [rep,hwu]; ring
    obtain ⟨gu,eu,ik,bound⟩ := screen hou (hop.mul hoq) (hpu.symm.mul_right hqu.symm)
      hWV hSV hk (repr ▸ eqn)
    let c := 2^k*u
    have cp : p.Coprime c := ((Nat.coprime_two_right.mpr hop).pow_right k).mul_right hpu
    have cq : q.Coprime c := ((Nat.coprime_two_right.mpr hoq).pow_right k).mul_right hqu
    have hc : 0<c := Nat.mul_pos (by positivity) hou.pos
    have repr' : p*b=c*(p*q) := by dsimp [c]; rw [rep,hwu]; ring
    obtain ⟨hA,he⟩ := pair_equation hc hp hq cp cq hpq (repr' ▸ eqn)
    have hT : 0<T c := Nat.mul_pos hc (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hc.ne'⟩)
    have hN : 0<N c := by have hW : 0<W c := hT.trans_le (endpoint_le c hc); exact Nat.add_pos_left hW _
    obtain ⟨d,hd,df,ef⟩ := factors hA hN he
    change d ∈ (K c).divisors at hd
    change K c/d+B c=A c*q at ef
    have rem := pair u hou gu eu k ik bound d hd
    change ¬(0<A c ∧ A c∣d+B c ∧ A c∣K c/d+B c ∧ _ ∧ _) at rem
    rw [df,ef,Nat.mul_div_cancel_left _ hA,Nat.mul_div_cancel_left _ hA] at rem
    exact rem ⟨hA,dvd_mul_right _ _,dvd_mul_right _ _,hp,hq,hop,hoq,
      fun e => (hp.coprime_iff_not_dvd.mp hpq) (e ▸ dvd_refl q),cp,cq⟩
  · have repr : p*b=2^k*(w*p) := by rw [rep]; ring
    obtain ⟨gw,ew,ik,bound⟩ := screen how hop hpw.symm hwp hsp hk (repr ▸ eqn)
    have rem := single w how gw ew (fun q v hq hc eq => peel ⟨q,v,hq,hc,eq⟩) k ik bound
    dsimp only at rem
    rw [←rep] at rem
    exact rem ⟨hD,hdvd,hp,hop,hpb⟩

end OMA.R_OeisA245212_conjecture_R1_H2_R1_H2_R2
