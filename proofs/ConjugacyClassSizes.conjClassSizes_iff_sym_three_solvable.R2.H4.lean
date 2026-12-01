import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
-- Credit: @inhuszar
namespace OMA.ConjugacyClassSizesR2H4
open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
lemma YP {G:Type*}[Group G]{N:Subgroup G}[N.Normal](x:G):(x:G⧸N)=1<->x∈N:=QuotientGroup.eq_one_iff x
lemma YQ {G:Type*}[Group G](N:Subgroup G)[N.Normal]:Function.Surjective (QuotientGroup.mk' N):=QuotientGroup.mk'_surjective N
lemma YR {α:Sort*}{p:α->Prop}{a b:Subtype p}(h:a.1=b.1):a=b:=Subtype.ext h
lemma YS {G:Type*}[Mul G](f g:MulAut G)(x:G):(f*g) x=f (g x):=rfl
lemma YT {G:Type*}[Mul G](x:G):(1:MulAut G) x=x:=rfl
lemma YU {G:Type*}[Group G]{z:G}:z∈Subgroup.center G<->∀g,g*z=z*g:=Subgroup.mem_center_iff
lemma YV {G:Type*}[Group G]{x y:G}:y∈Subgroup.centralizer ({x}:Set G)<->y*x=x*y:=Subgroup.mem_centralizer_singleton_iff
lemma YW {G:Type*}[Group G](s:Subgroup G):Nat.card G=Nat.card (G⧸s)*Nat.card s:=Subgroup.card_eq_card_quotient_mul_card_subgroup s
lemma YX {G:Type*}[Group G](x:G):x∈(⊤:Subgroup G):=Subgroup.mem_top x
lemma YY {G:Type*}[Group G]:Nat.card (⊤:Subgroup G)=Nat.card G:=Subgroup.card_top
lemma YZ {G:Type*}[Group G]{H K:Subgroup G}[Finite K](h1:H≤K)(h2:Nat.card K≤Nat.card H):H=K:=Subgroup.eq_of_le_of_card_ge h1 h2
lemma Z2:Nat.Prime 3:=Nat.prime_three
lemma Z3:Nat.Prime 2:=Nat.prime_two
lemma Z4 {G:Type*}[Group G](a:G):Nat.card (Subgroup.zpowers a)=orderOf a:=Nat.card_zpowers a
lemma Z5 {α:Type*}[Fintype α]:Nat.card α=Fintype.card α:=Nat.card_eq_fintype_card
lemma Z6 {α β:Type*}[Finite β](f:α->β)(hf:Function.Injective f):Nat.card α≤Nat.card β:=Nat.card_le_card_of_injective f hf
lemma Z7 {G H:Type*}[Group G][Group H]{f:G→*H}{x:G}:x∈f.ker<->f x=1:=MonoidHom.mem_ker
lemma Z8 {G H:Type*}[Group G][Group H]{f:G→*H}:f.range=⊤<->Function.Surjective f:=MonoidHom.range_eq_top
lemma Z9 {G:Type*}[Group G]{S:Set G}{g:G}:g∈Subgroup.centralizer S<->∀h∈S,h*g=g*h:=Subgroup.mem_centralizer_iff
lemma Za {G:Type*}[Group G]{a:G}{H:Subgroup G}:Subgroup.zpowers a≤H<->a∈H:=Subgroup.zpowers_le
lemma Zb {G:Type*}[Group G]{H K:Subgroup G}{a b:G}(ha:a∈H)(hb:b∈K):a*b*a⁻¹*b⁻¹∈⁅H,K⁆:=Subgroup.commutator_mem_commutator ha hb
lemma Zc {G:Type*}[Group G]{H K L:Subgroup G}:⁅H,K⁆≤L<->∀h∈H,∀k∈K,h*k*h⁻¹*k⁻¹∈L:=Subgroup.commutator_le
lemma Zd {α:Type*}[Finite α]:1<Nat.card α<->Nontrivial α:=Finite.one_lt_card_iff_nontrivial
lemma Ze {G:Type*}[Group G]{H:Subgroup G}(a:G)(ha:a∈H):orderOf (⟨a,ha⟩:H)=orderOf a:=Subgroup.orderOf_mk a ha
lemma Zf {G:Type*}[Group G](a:G):a∈Subgroup.zpowers a:=Subgroup.mem_zpowers a
lemma Zg {G:Type*}[Group G]{H K:Subgroup G}(h:H≤K):Nat.card H∣Nat.card K:=Subgroup.card_dvd_of_le h
lemma Zh {G:Type*}[Group G](H:Subgroup G)(h:Nat.card H=1):H=⊥:=Subgroup.eq_bot_of_card_eq H h
lemma Zi {G:Type*}[Group G][Finite G](H:Subgroup G)(h:Nat.card H=Nat.card G):H=⊤:=Subgroup.eq_top_of_card_eq H h
lemma Zj {G:Type*}[Group G]{H K:Subgroup G}[Finite K](h:H≤K):Nat.card H≤Nat.card K:=Subgroup.card_le_of_le h
lemma Zk {G H:Type*}[Group G][Group H](f:G→*H):f.ker.index=Nat.card f.range:=Subgroup.index_ker f
lemma Zl {α:Type*}[Nonempty α][Finite α]:0<Nat.card α:=Nat.card_pos
lemma Zm {α:Type*}:Nat.card α=1<->Subsingleton α/\Nonempty α:=Nat.card_eq_one_iff_unique
lemma Zn {G:Type*}[Group G]{s:Set G}:s⊆Subgroup.closure s:=Subgroup.subset_closure
lemma Zo {G:Type*}[Group G]{s:Set G}{H:Subgroup G}:Subgroup.closure s≤H<->s⊆H:=@Subgroup.closure_le G _ H s
lemma Zp {G:Type*}[Group G]{x:G}:x∈(⊥:Subgroup G)<->x=1:=Subgroup.mem_bot
lemma Zq {G:Type*}[Group G]{H:Subgroup G}(x:H)(n:ℕ):((x^n:H):G)=(x:G)^n:=Subgroup.coe_pow _ x n
lemma Zr {G:Type*}[Monoid G]{a:G}{n:ℕ}(h:a^n=1):orderOf a∣n:=orderOf_dvd_of_pow_eq_one h
lemma Zs {G:Type*}[Group G]{a b c:G}:a*b⁻¹=c<->a=c*b:=mul_inv_eq_iff_eq_mul
lemma Zt {G:Type*}[Monoid G]{a:G}:orderOf a=1<->a=1:=orderOf_eq_one_iff
lemma Zu {G:Type*}[Monoid G](a:G):a^orderOf a=1:=pow_orderOf_eq_one a
lemma Zv {α β:Sort*}(f:α->β){a₁ a₂:α}(h:a₁=a₂):f a₁=f a₂:=congrArg f h
lemma Zw {F M N:Type*}[Mul M][Mul N][FunLike F M N][MulHomClass F M N](f:F)(x y:M):f (x*y)=f x*f y:=map_mul f x y
lemma Zx {F G H:Type*}[Group G][Group H][FunLike F G H][MonoidHomClass F G H](f:F)(x:G):f x⁻¹=(f x)⁻¹:=map_inv f x
lemma Zy {F M N:Type*}[One M][One N][FunLike F M N][OneHomClass F M N](f:F):f 1=1:=map_one f
lemma Zz {F M N:Type*}[Monoid M][Monoid N][FunLike F M N][MonoidHomClass F M N](f:F)(x:M)(n:ℕ):f (x^n)=f x^n:=map_pow f x n
lemma ZA {G:Type*}[Semigroup G](a b c:G):a*b*c=a*(b*c):=mul_assoc a b c
lemma ZB {G:Type*}[CommMagma G](a b:G):a*b=b*a:=mul_comm a b
lemma ZC {G:Type*}[Monoid G](a:G):a^2=a*a:=pow_two a
lemma ZD {G:Type*}[Monoid G](a:G)(n:ℕ):a^(n+1)=a^n*a:=pow_succ a n
lemma ZE {G:Type*}[Monoid G](a:G)(n:ℕ):a^(n+1)=a*a^n:=pow_succ' a n
lemma ZF {G:Type*}[MulOneClass G](a:G):1*a=a:=one_mul a
lemma ZG {G:Type*}[MulOneClass G](a:G):a*1=a:=mul_one a
lemma ZH {G:Type*}[Group G](a:G):a*a⁻¹=1:=mul_inv_cancel a
lemma ZI {G:Type*}[Group G](a:G):a⁻¹*a=1:=inv_mul_cancel a
lemma ZJ {G:Type*}[Group G](a b:G):a*b⁻¹*b=a:=inv_mul_cancel_right a b
lemma ZK {G:Type*}[Group G](a b:G):a*b*b⁻¹=a:=mul_inv_cancel_right a b
lemma ZL {G:Type*}[InvolutiveInv G](a:G):a⁻¹⁻¹=a:=inv_inv a
lemma ZM {G:Type*}[Monoid G](a:G)(m n:ℕ):a^(m+n)=a^m*a^n:=pow_add a m n
lemma ZN {G:Type*}[Monoid G](a:G):a^1=a:=pow_one a
lemma ZO {G:Type*}[Monoid G](a:G)(m n:ℕ):a^(m*n)=(a^m)^n:=pow_mul a m n
lemma ZP {G:Type*}[DivInvMonoid G](a:G)(n:ℕ):a^(n:ℤ)=a^n:=zpow_natCast a n
lemma ZQ {G:Type*}[Group G](a:G)(m n:ℤ):a^(m+n)=a^m*a^n:=zpow_add a m n
lemma ZR {G:Type*}[DivInvMonoid G](a:G):a^(1:ℤ)=a:=zpow_one a
lemma ZS {G:Type*}[Group G]{a b:G}(h:a*b=1):a⁻¹=b:=inv_eq_of_mul_eq_one_right h
lemma ZT {G:Type*}[Group G]{a b:G}(h:a*b=1):b⁻¹=a:=inv_eq_of_mul_eq_one_left h
lemma ZU {G:Type*}[Group G]{a b:G}(h:a*b=1):b=a⁻¹:=eq_inv_of_mul_eq_one_right h
lemma ZV {G:Type*}[Group G]{a b:G}(h:a*b=1):a=b⁻¹:=eq_inv_of_mul_eq_one_left h
lemma ZW {G:Type*}[Group G]{a b:G}:a*b⁻¹=1<->a=b:=mul_inv_eq_one
lemma ZX {G:Type*}[Group G](x:G):orderOf x∣Nat.card G:=orderOf_dvd_natCard x
lemma ZY {α:Type*}:¬Nontrivial α<->Subsingleton α:=not_nontrivial_iff_subsingleton
lemma ZZ {G:Type*}[Monoid G](n:ℕ):(1:G)^n=1:=one_pow n
lemma Q1 {G:Type*}[Monoid G](a:G):a^0=1:=pow_zero a
lemma Q2 {α:Type*}[PartialOrder α]{a b:α}(h1:a≤b)(h2:a≠b):a<b:=lt_of_le_of_ne h1 h2
lemma Q5 {G:Type*}[DivisionMonoid G](a b:G):(a*b)⁻¹=b⁻¹*a⁻¹:=mul_inv_rev a b
lemma Q6 {G:Type*}[DivisionMonoid G](a:G)(n:ℕ):a⁻¹^n=(a^n)⁻¹:=inv_pow a n
lemma Q7 {p m:ℕ}(hp:Nat.Prime p):m∣p<->m=1\/m=p:=Nat.dvd_prime hp
lemma Q8 {p n m:ℕ}(hp:Nat.Prime p):n∣p^m<->∃i≤ m,n=p^i:=Nat.dvd_prime_pow hp
lemma Q9 {n:ℕ}:n∣1<->n=1:=Nat.dvd_one
lemma Qa {m n:ℕ}(h1:0<n)(h2:m∣n):m≤n:=Nat.le_of_dvd h1 h2
lemma Qb (m k:ℕ):k*(m/k)+m%k=m:=Nat.div_add_mod m k
lemma Qc {α β:Type*}(e:α≃β):Nat.card α=Nat.card β:=Nat.card_congr e
lemma Qd {α β:Type*}:Nat.card (α×β)=Nat.card α*Nat.card β:=Nat.card_prod α β
lemma Qe {k m n:ℕ}(h1:k∣m)(h2:k∣n):k∣m.gcd n:=Nat.dvd_gcd h1 h2
lemma Qf {α:Type*}[PartialOrder α]{a b:α}(h1:a≤b)(h2:b≤a):a=b:=le_antisymm h1 h2
lemma Qg {G:Type*}[Group G]{H K:Subgroup G}{x:G}(h:x∈H):x∈H⊔K:=Subgroup.mem_sup_left h
lemma Qh {G:Type*}[Group G]{H K:Subgroup G}{x:G}(h:x∈K):x∈H⊔K:=Subgroup.mem_sup_right h
lemma Qi {α:Type*}[Fintype α](x:α):x∈(Finset.univ:Finset α):=Finset.mem_univ x
lemma Qj {α:Sort*}{p:α->Prop}(h:∃x,p x):p (Classical.choose h):=Classical.choose_spec h
lemma Qk {G:Type*}[Group G]{N:Subgroup G}(hN:N.Normal)(n:G)(hn:n∈N)(g:G):g*n*g⁻¹∈N:=hN.conj_mem n hn g
abbrev Ql {a b:Prop}:=@Or.inl a b
abbrev Qn {a b:Prop}:=@Or.inr a b
abbrev Qo (G:Type*)[Group G]:=Subgroup G
abbrev Qp (G:Type*)[Mul G]:=MulAut G
abbrev Qq (α:Type*):=Fintype α
abbrev Qr (α:Type*):=Nontrivial α
abbrev Qs {G:Type*}[Mul G]:=@Commute G _
abbrev Qt:=Nat.Prime
abbrev Qu:=Nat.Coprime
section Rationality
abbrev Xd (Q:Type*)[Group Q]:Prop :=
 ∀(x:Q) (k:ℕ),k.Coprime (orderOf x)->IsConj x (x^k)
lemma YM {G:Type*}[Group G][Qq G](h:HasDistinctConjClassSizes G):Xd G :=
 λx _ hk=>isConj_pow_of_coprime h x hk
lemma Yz {Q:Type*}[Group Q][Finite Q](hr:Xd Q)(x:Q):IsConj x x⁻¹:=by
 by_cases hx:x=1
 . subst hx;simp
 have hpos:0<orderOf x:=orderOf_pos x;have hne1:orderOf x≠1:=mt Zt.mp hx
 have hcop:(orderOf x-1).Coprime (orderOf x):=by
  rw[Nat.coprime_comm];have heq:orderOf x=(orderOf x-1)+1:=by omega
  conv_lhs=>rw[heq]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
 have hpow:x^(orderOf x-1)=x⁻¹:=by
  apply mul_right_cancel (b:=x)
  rw[<-ZD,show orderOf x-1+1=orderOf x by omega,Zu,
   ZI]
 exact hpow▸hr x (orderOf x-1) hcop
lemma XF {Q:Type*}[Group Q][Finite Q](hr:Xd Q)(K:Qo Q)[K.Normal]:Xd (Q⧸K):=by
 classical
 intro q k hk;obtain⟨x,rfl⟩:=YQ K q;let f:=QuotientGroup.mk' K;let d:=orderOf (f x);let n:=orderOf x;have hd_pos:0<d:=orderOf_pos (f x);have V:0<n:=orderOf_pos x;have hdn:d∣n:=orderOf_map_dvd f x;let S:=n.primeFactors.filter (λp=>¬p∣d);let m:=∏ p∈S,p
 have L:d.Coprime m:=by refine Nat.coprime_prod_right_iff.mpr λp hp=>?_;have Y:=(Finset.mem_filter.mp hp).1;have hnd:=(Finset.mem_filter.mp hp).2;exact(Nat.prime_of_mem_primeFactors Y).coprime_iff_not_dvd.mpr hnd |>.symm
 let r:=Nat.chineseRemainder L k 1;have E:r.1 ≡ k [MOD d]:=r.2.1;have J:r.1 ≡ 1 [MOD m]:=r.2.2
 have U:r.1.Coprime n:=by
  rw[Nat.coprime_iff_gcd_eq_one];by_contra hne;obtain⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hne;have W:p∣r.1:=hpd.trans (Nat.gcd_dvd_left _ _);have a0:p∣n:=hpd.trans (Nat.gcd_dvd_right _ _);by_cases hpd':p∣d
  . have a1:p∣k:=(Nat.ModEq.dvd_iff (E.of_dvd hpd') dvd_rfl).mp W
    have X:p∣k.gcd d:=Qe a1 hpd';rw[hk] at X;exact hp.not_dvd_one X
  . have a2:p∈S:=Finset.mem_filter.mpr
     ⟨Nat.mem_primeFactors.mpr ⟨hp,a0,V.ne'⟩,hpd'⟩
    have hpm:p∣m:=Finset.dvd_prod_of_mem id a2;have a3:p∣1:=(Nat.ModEq.dvd_iff (J.of_dvd hpm) dvd_rfl).mp W;exact hp.not_dvd_one a3
 have hconj:=f.map_isConj (hr x r.1 U);rw[Zz] at hconj;have hpow:(f x)^r.1=(f x)^k:=pow_eq_pow_iff_modEq.mpr E;exact hpow▸hconj
lemma Y5 {Q:Type*}[Group Q][Finite Q](hr:Xd Q){x y:Q}(hxy:Subgroup.zpowers x=Subgroup.zpowers y):IsConj x y:=by
 have L:y∈Subgroup.zpowers x:=hxy▸Zf y;have hxy':x∈Subgroup.zpowers y:=hxy.symm▸Zf x;obtain⟨i,hi⟩:=L;have hpos:0<orderOf x:=orderOf_pos x;let k:ℕ:=(i % (orderOf x:ℤ)).toNat
 have E:x^k=y:=by rw[<-hi,<-ZP,Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))];exact zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq i (orderOf x))
 obtain⟨j,hj⟩:=hxy';have hposy:0<orderOf y:=orderOf_pos y;let l:ℕ:=(j % (orderOf y:ℤ)).toNat
 have J:y^l=x:=by rw[<-hj,<-ZP,Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))];exact zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq j (orderOf y))
 have U:x^(k*l)=x^1:=by rw[ZO,E,J,ZN]
 have hmod:k*l ≡ 1 [MOD orderOf x]:=pow_eq_pow_iff_modEq.mp U
 have hcop:k.Coprime (orderOf x):=by
  rw[Nat.coprime_iff_gcd_eq_one];apply Q9.mp
  have h1:Nat.gcd k (orderOf x)∣k*l :=
   (Nat.gcd_dvd_left k (orderOf x)).trans (dvd_mul_right k l)
  exact(Nat.ModEq.dvd_iff (hmod.of_dvd (Nat.gcd_dvd_right k (orderOf x))) dvd_rfl).mp h1
 exact E▸hr x k hcop
lemma XQ {Q:Type*}[Group Q][Finite Q](hr:Xd Q)(x:Q):Function.Surjective (Subgroup.zpowers x).normalizerMonoidHom:=by
 let A:=Subgroup.zpowers x;let a:A:=⟨x,Zf x⟩
 have gen (y:A):∃i:ℤ,a^i=y:=by obtain⟨i,hi⟩:=y.2;exact⟨i,YR hi⟩
 intro e;let z:Q:=e a
 have hgen:Subgroup.zpowers z=A:=by
  refine Qf (Za.mpr (e a).2) ?_;intro y hy;obtain⟨i,hi⟩:=gen (e.symm ⟨y,hy⟩)
  exact⟨i,Zv Subtype.val (show (e a)^i=⟨y,hy⟩ by
   rw[<-map_zpow,hi,e.apply_symm_apply])⟩
 obtain⟨g,hg⟩:=isConj_iff.mp (Y5 hr hgen.symm)
 have hgN:g∈Subgroup.normalizer (A:Set Q):=by rw[Subgroup.mem_normalizer_iff_map_conj_eq];change(Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom=A;rw[MonoidHom.map_zpowers];change Subgroup.zpowers (g*x*g⁻¹)=A;rwa[hg]
 refine⟨⟨g,hgN⟩,?_⟩;apply MulEquiv.ext;intro y;obtain⟨i,rfl⟩:=gen y;simp only[map_zpow];exact Zv (λb:A=>b^i) (YR hg)
lemma Xo {Q:Type*}[Group Q][Finite Q](hr:Xd Q)(x:Q):orderOf x*(orderOf x).totient∣Nat.card Q:=by
 let A:=Subgroup.zpowers x;let N:=Subgroup.normalizer (A:Set Q);let f:=A.normalizerMonoidHom
 have hker:A.subgroupOf N≤f.ker:=by change A.subgroupOf N≤A.normalizerMonoidHom.ker;rw[Subgroup.normalizerMonoidHom_ker];intro y hy;exact A.le_centralizer hy
 have hi:f.ker.index=(orderOf x).totient:=by
  rw[Zk,Z8.mpr (XQ hr x),
   YY,IsCyclic.card_mulAut,Z4]
 have E:(orderOf x).totient∣A.index:=by rw[<-hi];exact(Subgroup.index_dvd_of_le hker).trans (Subgroup.relIndex_dvd_index_of_le A.le_normalizer)
 rw[<-A.card_mul_index,Z4];exact Nat.mul_dvd_mul_left _ E
end Rationality
section GroupTools
lemma Xc {G:Type*}[Group G](H K:Qo G)[H.Normal]{x:G}(hx:x∈H⊔K):∃h∈H,∃k∈K,x=h*k:=by
 let S:Qo G :=
  { carrier:={g|∃h∈H,∃k∈K,g=h*k}
    one_mem':=⟨1,H.one_mem,1,K.one_mem,by simp⟩
    mul_mem':=by
     rintro _ _ ⟨h1,hh1,k1,hk1,rfl⟩ ⟨h2,hh2,k2,hk2,rfl⟩
     refine⟨h1*(k1*h2*k1⁻¹),H.mul_mem hh1 (Qk ‹_› h2 hh2 k1),
      k1*k2,K.mul_mem hk1 hk2,?_⟩
     group
    inv_mem':=by
     rintro _ ⟨h,hh,k,hk,rfl⟩;refine⟨k⁻¹*h⁻¹*k,?_,k⁻¹,K.inv_mem hk,by group⟩
     simpa[ZL] using Qk ‹_› h⁻¹ (H.inv_mem hh) k⁻¹ }
 have hle:H⊔K≤S:=sup_le (λh hh=>⟨h,hh,1,K.one_mem,by simp⟩)
  (λk hk=>⟨1,H.one_mem,k,hk,by simp⟩)
 exact hle hx
lemma XT {G:Type*}[Group G](H K:Qo G)[hH:H.Normal][hK:K.Normal]:(H⊔K).Normal:=by
 constructor;intro x hx g;obtain⟨h,hh,k,hk,rfl⟩:=Xc H K hx;have heq:g*(h*k)*g⁻¹=(g*h*g⁻¹)*(g*k*g⁻¹):=by group
 rw[heq]
 exact Subgroup.mul_mem _ (Qg (hH.conj_mem h hh g))
  (Qh (hK.conj_mem k hk g))
lemma XX {G:Type*}[Group G][Finite G](H K:Qo G)[H.Normal]:Nat.card (H⊔K:Qo G)∣Nat.card H*Nat.card K:=by
 classical
 let M:=H⊔K;let J:Qo M:=H.subgroupOf M;have:J.Normal:=Subgroup.normal_subgroupOf;let q:=QuotientGroup.mk' J;let U:K→*M⧸J:=q.comp (Subgroup.inclusion (le_sup_right:K≤M))
 have hsurj:Function.Surjective U:=by
  intro y;obtain⟨m,rfl⟩:=YQ J y;obtain⟨h,hh,k,hk,L⟩:=Xc H K m.2;refine⟨⟨k,hk⟩,?_⟩;change q ⟨k,Qh hk⟩=q m;apply eq_of_inv_mul_eq_one;rw[<-Zx,<-Zw]
  have hinv:(⟨k,Qh hk⟩:M)⁻¹*m=⟨k⁻¹*(h*k),by
   rw[<-L];exact M.mul_mem (M.inv_mem (Qh hk)) m.2⟩ :=
   YR (by simp[L])
  rw[hinv];apply(YP _).mpr;change k⁻¹*(h*k)∈H;have hconj:k⁻¹*(h*k)=k⁻¹*h*(k⁻¹)⁻¹:=(by group);rw[hconj];exact Qk ‹_› h hh k⁻¹
 have V:Nat.card (M⧸J)∣Nat.card K:=by have h1:=U.ker.card_mul_index;rw[Zk,Z8.mpr hsurj,YY] at h1;exact⟨Nat.card U.ker,by rw[ZB,h1]⟩
 have E:Nat.card J=Nat.card H:=by
  apply Qc
  exact
   { toFun:=λx=>⟨x.1.1,x.2⟩
     invFun:=λx=>⟨⟨x.1,Qg x.2⟩,x.2⟩
     left_inv:=λ_=>rfl
     right_inv:=λ_=>rfl }
 have W:=YW J;rw[E] at W;rw[W,ZB];exact Nat.mul_dvd_mul_left _ V
lemma XK {G:Type*}[Group G][Finite G]{p:ℕ}[Fact p.Prime]{H K:Qo G}[H.Normal](hH:IsPGroup p H)(hK:IsPGroup p K):IsPGroup p (H⊔K:Qo G):=by obtain⟨a,ha⟩:=hH.exists_card_eq;obtain⟨b,hb⟩:=hK.exists_card_eq;have hd:=XX H K;rw[ha,hb,<-ZM] at hd;obtain⟨k,_,hk⟩:=(Q8 Fact.out).mp hd;exact IsPGroup.of_card hk
lemma YA {G:Type*}[Group G][Finite G]{p:ℕ}(hp:p.Prime){H K:Qo G}[H.Normal](hH:¬p∣Nat.card H)(hK:¬p∣Nat.card K):¬p∣Nat.card (H⊔K:Qo G):=by
 intro hd;have hm:=hd.trans (XX H K);rcases hp.dvd_mul.mp hm with h1|h2
 . exact hH h1
 . exact hK h2
noncomputable def X1 (G:Type*)[Group G](p:ℕ):Qo G :=
 sSup {N:Qo G|N.Normal/\IsPGroup p N}
lemma Yw {G:Type*}[Group G][Finite G](p:ℕ)[Fact p.Prime]:(X1 G p).Normal/\IsPGroup p (X1 G p):=by
 classical
 let S:Finset (Qo G):=Set.Finite.toFinset (Set.toFinite {N:Qo G|N.Normal/\IsPGroup p N})
 have E:X1 G p=S.sup id:=by change sSup {N:Qo G|N.Normal/\IsPGroup p N}=S.sup id;rw[Finset.sup_id_eq_sSup];congr 1;ext N;simp[S]
 rw[E]
 have hmem:∀N∈S,N.Normal/\IsPGroup p N:=λN hN=>by
  simpa[S] using hN
 refine Finset.induction_on S ?_ ?_ hmem
 . intro _
   simp only[Finset.sup_empty];exact⟨inferInstance,IsPGroup.of_bot⟩
 . intro A T hAT ih hmem'
   rw[Finset.sup_insert,id_eq];have hA:=hmem' A (Finset.mem_insert_self A T);have hT:=ih (λN hN=>hmem' N (Finset.mem_insert_of_mem hN));have:A.Normal:=hA.1;have:(T.sup id).Normal:=hT.1;exact⟨XT A (T.sup id),XK hA.2 hT.2⟩
lemma X5 {G:Type*}[Group G][Finite G](p:ℕ)[Fact p.Prime]:(X1 G p).Normal:=(Yw p).1
lemma X7 {G:Type*}[Group G][Finite G](p:ℕ)[Fact p.Prime]:IsPGroup p (X1 G p):=(Yw p).2
lemma Xy {G:Type*}[Group G]{p:ℕ}{N:Qo G}(hN:N.Normal)(hpN:IsPGroup p N):N≤X1 G p :=
 le_sSup ⟨hN,hpN⟩
lemma Xm {G:Type*}[Group G][Finite G](p:ℕ)[Fact p.Prime]:haveI:=X5 (G:=G) p
 X1 (G⧸X1 G p) p=⊥:=by
 classical
 let M:=X1 G p;have:M.Normal:=X5 p;let q:=QuotientGroup.mk' M;let J:=X1 (G⧸M) p;have:J.Normal:=X5 p;have X:IsPGroup p J:=X7 p;let E:=J.comap q;have U:E.Normal:=inferInstance
 have V:IsPGroup p E:=by
  have Y:IsPGroup p M:=X7 p;obtain⟨a,ha⟩:=Y.exists_card_eq;obtain⟨b,hb⟩:=X.exists_card_eq;let W:Qo E:=M.subgroupOf E;have:W.Normal:=Subgroup.normal_subgroupOf
  have L:Nat.card W=Nat.card M:=by
   apply Qc
   exact
    { toFun:=λx=>⟨x.1.1,x.2⟩
      invFun:=λx=>⟨⟨x.1,by
       change q x.1∈J;have a0:q x.1=1:=(YP x.1).mpr x.2
       rw[a0];exact J.one_mem⟩,x.2⟩
      left_inv:=λ_=>rfl
      right_inv:=λ_=>rfl }
  let φ:E→*J :=
   { toFun:=λx=>⟨q x.1,x.2⟩
     map_one':=YR (Zy q)
     map_mul':=λx y=>YR (Zw q x.1 y.1) }
  have hsurj:Function.Surjective φ:=(by intro y;obtain⟨g,hg⟩:=YQ M y.1;refine⟨⟨g,?_⟩,YR hg⟩;change q g∈J;rw[show q g=y.1 from hg];exact y.2);have hker:φ.ker=W:=by ext x;rw[Z7,Subtype.ext_iff];exact YP x.1
  have hcard:Nat.card E=p^(a+b):=by
   have h1:=φ.ker.card_mul_index
   rw[Zk,Z8.mpr hsurj,YY,
    hker,L,ha,hb,<-ZM] at h1
   exact h1.symm
  exact IsPGroup.of_card hcard
 have hle:E≤M:=Xy U V;apply eq_bot_iff.mpr;intro y hy;obtain⟨g,rfl⟩:=YQ M y;exact(YP g).mpr (hle hy)
noncomputable def X2 (G:Type*)[Group G](p:ℕ):Qo G :=
 sSup {N:Qo G|N.Normal/\¬p∣Nat.card N}
lemma Y9 {G:Type*}[Group G][Finite G]{p:ℕ}(hp:p.Prime):(X2 G p).Normal/\¬p∣Nat.card (X2 G p):=by
 classical
 let S:Finset (Qo G) :=
  Set.Finite.toFinset (Set.toFinite {N:Qo G|N.Normal/\¬p∣Nat.card N})
 have E:X2 G p=S.sup id:=by change sSup {N:Qo G|N.Normal/\¬p∣Nat.card N}=S.sup id;rw[Finset.sup_id_eq_sSup];congr 1;ext N;simp[S]
 rw[E]
 have hmem:∀N∈S,N.Normal/\¬p∣Nat.card N:=λN hN=>by
  simpa[S] using hN
 refine Finset.induction_on S ?_ ?_ hmem
 . intro _
   simp only[Finset.sup_empty];exact⟨inferInstance,by rw[Subgroup.card_bot];exact hp.not_dvd_one⟩
 . intro A T hAT ih hmem'
   rw[Finset.sup_insert,id_eq];have hA:=hmem' A (Finset.mem_insert_self A T);have hT:=ih (λN hN=>hmem' N (Finset.mem_insert_of_mem hN));have:A.Normal:=hA.1;have:(T.sup id).Normal:=hT.1;exact⟨XT A (T.sup id),YA hp hA.2 hT.2⟩
lemma Xn {G:Type*}[Group G][Finite G]{p:ℕ}(hp:p.Prime):(X2 G p).Normal:=(Y9 hp).1
lemma Xw {G:Type*}[Group G][Finite G]{p:ℕ}(hp:p.Prime):¬p∣Nat.card (X2 G p):=(Y9 hp).2
lemma XG {G:Type*}[Group G]{p:ℕ}{N:Qo G}(hN:N.Normal)(hnd:¬p∣Nat.card N):N≤X2 G p :=
 le_sSup ⟨hN,hnd⟩
lemma Y4 {G:Type*}[Group G][Finite G]{p:ℕ}(hp:p.Prime):haveI:=Xn (G:=G) hp
 X2 (G⧸X2 G p) p=⊥:=by
 classical
 let M:=X2 G p;have:M.Normal:=Xn hp;let q:=QuotientGroup.mk' M;let J:=X2 (G⧸M) p;have:J.Normal:=Xn hp;have X:¬p∣Nat.card J:=Xw hp;let E:=J.comap q;have V:E.Normal:=inferInstance
 have L:¬p∣Nat.card E:=by
  let W:Qo E:=M.subgroupOf E
  have U:Nat.card W=Nat.card M:=by
   apply Qc
   exact
    { toFun:=λx=>⟨x.1.1,x.2⟩
      invFun:=λx=>⟨⟨x.1,by
       change q x.1∈J;have Y:q x.1=1:=(YP x.1).mpr x.2
       rw[Y];exact J.one_mem⟩,x.2⟩
      left_inv:=λ_=>rfl
      right_inv:=λ_=>rfl }
  let φ:E→*J :=
   { toFun:=λx=>⟨q x.1,x.2⟩
     map_one':=YR (Zy q)
     map_mul':=λx y=>YR (Zw q x.1 y.1) }
  have hsurj:Function.Surjective φ:=(by intro y;obtain⟨g,hg⟩:=YQ M y.1;refine⟨⟨g,?_⟩,YR hg⟩;change q g∈J;rw[show q g=y.1 from hg];exact y.2);have hker:φ.ker=W:=by ext x;rw[Z7,Subtype.ext_iff];exact YP x.1
  have hcard:Nat.card E=Nat.card M*Nat.card J:=by
   have h1:=φ.ker.card_mul_index
   rw[Zk,Z8.mpr hsurj,YY,
    hker,U] at h1
   exact h1.symm
  rw[hcard];intro hd;rcases hp.dvd_mul.mp hd with h1|h2
  . exact Xw hp h1
  . exact X h2
 have hle:E≤M:=XG V L;apply eq_bot_iff.mpr;intro y hy;obtain⟨g,rfl⟩:=YQ M y;exact(YP g).mpr (hle hy)
lemma XA {G:Type*}[Group G][Finite G][Group.IsSolvable G]:∃n,derivedSeries G n=⊥:=by
 have E (k:ℕ):derivedSeries G (k+1)≤derivedSeries G k:=by
  rw[derivedSeries_succ]
  exact Zc.mpr λa ha b hb =>
   (derivedSeries G k).mul_mem
    ((derivedSeries G k).mul_mem ((derivedSeries G k).mul_mem ha hb) ((derivedSeries G k).inv_mem ha))
    ((derivedSeries G k).inv_mem hb)
 have U:∀a b,a≤b->derivedSeries G b≤derivedSeries G a:=by
  intro a b hab
  induction hab with
  | refl=>exact le_refl _
  | @step m _ ih=>exact(E m).trans ih
 by_contra! hall
 have J:∀k,Nat.card (derivedSeries G (k+1))<Nat.card (derivedSeries G k):=by
  intro k;have hle:=Zj (E k);refine Q2 hle λheq=>?_
  have V:derivedSeries G (k+1)=derivedSeries G k :=
   YZ (E k) heq.ge
  have L:∀m,derivedSeries G (k+m)=derivedSeries G k:=by
   intro m
   induction m with
   | zero=>simp
   | succ m ih =>
    rw[Nat.add_succ,derivedSeries_succ,ih,<-derivedSeries_succ,V]
  have:Qr (derivedSeries G k):=(derivedSeries G k).nontrivial_iff_ne_bot.mpr (hall k);obtain⟨x,hx1⟩:=exists_ne (1:derivedSeries G k);apply not_isSolvable_of_mem_derivedSeries (λh=>hx1 (YR h)) _ inferInstance;intro m;by_cases hmk:m≤k
  . exact U m k hmk x.2
  . have:m=k+(m-k):=by omega
    rw[this,L (m-k)];exact x.2
 have W:∀k,Nat.card (derivedSeries G k)+k≤Nat.card G:=by
  intro k
  induction k with
  | zero=>simp[derivedSeries_zero]
  | succ k ih =>
   have:=J k;omega
 have hbad:=W (Nat.card G);have hpos:0<Nat.card (derivedSeries G (Nat.card G)):=Zl;omega
lemma XL {G:Type*}[Group G][Finite G][Group.IsSolvable G][Qr G]:∃A:Qo G,A.Normal/\IsMulCommutative A/\A≠⊥:=by
 classical
 have hex:∃n,derivedSeries G n≠⊥/\derivedSeries G (n+1)=⊥:=by
  by_contra! hall
  have hne:∀k,derivedSeries G k≠⊥:=λk=>by
   induction k with
   | zero =>
    rw[derivedSeries_zero];intro htop;obtain⟨x,hx⟩:=exists_ne (1:G);exact hx (by simpa[htop] using YX x)
   | succ k ih=>exact hall k ih
  obtain⟨m,hm⟩:=XA (G:=G);exact hne m hm
 obtain⟨n,hne,hbot⟩:=hex;refine⟨derivedSeries G n,derivedSeries_normal G n,?_,hne⟩;exact Subgroup.commutator_self_eq_bot_iff.mp hbot
lemma Xt {G:Type*}[Group G](H:Qo G)[hH:H.Normal]:(Subgroup.centralizer (H:Set G)).Normal:=by
 constructor;intro c hc g;rw[Z9];intro h hh
 have h1:=Z9.mp hc (g⁻¹*h*g) (by
  simpa[ZL] using hH.conj_mem h hh g⁻¹)
 calc h*(g*c*g⁻¹)=g*((g⁻¹*h*g)*c)*g⁻¹:=by group
  _=g*(c*(g⁻¹*h*g))*g⁻¹:=by rw[h1]
  _=g*c*g⁻¹*h:=by group
lemma XB {M:Type*}[Group M][Finite M][Group.IsSolvable M](h3:3∣Nat.card M)(h9:¬9∣Nat.card M):haveI:=Xn (G:=M) Z2
 Nat.card (M⧸X2 M 3)∣6:=by
 classical
 let L:=X2 M 3;have:L.Normal:=Xn Z2;let U:=M⧸L;have b7:¬3∣Nat.card L:=Xw Z2;have a1:=YW L;have b1:3∣Nat.card U:=(Nat.prime_three.dvd_mul.mp (a1▸h3)).resolve_right b7;have a6:¬9∣Nat.card U:=λhd=>h9 (a1▸dvd_mul_of_dvd_left hd _);have hbot:X2 U 3=⊥:=Y4 Z2
 have:Qr U:=Zd.mp (by
  have:=Qa Zl b1;omega)
 obtain⟨A,hAn,hAc,c3⟩:=XL (G:=U)
 have c5:3∣Nat.card A:=by by_contra hnd;have hle:A≤X2 U 3:=XG hAn hnd;rw[hbot] at hle;exact c3 (le_bot_iff.mp hle)
 let:Fact (Qt 3):=⟨Z2⟩;obtain⟨a0,c4⟩:=exists_prime_orderOf_dvd_card' (G:=A) 3 c5
 have b2:IsPGroup 3 (Subgroup.zpowers a0) :=
  IsPGroup.of_card (n:=1) (by rw[Z4,c4,ZN])
 obtain⟨P3,d4⟩:=b2.exists_le_sylow
 have hP3char:(P3:Qo A).Characteristic :=
  P3.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
 let S3:Qo U:=(P3:Qo A).map A.subtype;have hS3n:S3.Normal:=inferInstance
 have V:Nat.card S3=3:=by
  have b8:IsPGroup 3 S3:=P3.isPGroup'.map A.subtype;obtain⟨k,hk⟩:=b8.exists_card_eq
  have b9:3∣Nat.card S3:=by
   have:=Zg (Subgroup.map_mono (f:=A.subtype) d4)
   rw[show Nat.card ((Subgroup.zpowers a0).map A.subtype)=3 by
    rw[Qc (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv,
     Z4,c4]] at this
   exact this
  have hk0:k≠0:=by rintro rfl;rw[hk,Q1] at b9;exact(by decide:¬3∣1) b9
  have hklt:k<2:=by
   by_contra! h2
   have c6:9∣Nat.card S3:=(by rw[hk];exact(show 3^2∣3^k from pow_dvd_pow 3 h2));exact a6 (c6.trans S3.card_subgroup_dvd_card)
  rw[hk,show k=1 by omega,ZN]
 let E:=Subgroup.centralizer (S3:Set U);have a2:E.Normal:=Xt S3
 have a7:S3≤E:=by have hS3c:IsMulCommutative S3:=inferInstanceAs (IsMulCommutative ((P3:Qo A).map A.subtype));intro s hs;rw[Z9];intro t ht;exact setLike_mul_comm ht hs
 let ψ:U→*Qp S3 :=
  { toFun:=λg=>MulAut.conjNormal (H:=S3) g
    map_one':=Zy _
    map_mul':=λg1 g2=>Zw _ g1 g2 }
 have a8:ψ.ker=E:=by
  ext g;constructor
  . intro hg
    rw[Z9];intro s hs;have h1:MulAut.conjNormal (H:=S3) g ⟨s,hs⟩=⟨s,hs⟩:=(by change ψ g ⟨s,hs⟩=⟨s,hs⟩;rw[Z7.mp hg];rfl);exact(Zs.mp (Zv Subtype.val h1)).symm
  . intro hg
    apply Z7.mpr;ext s;change g*s.1*g⁻¹=s.1;exact Zs.mpr (Z9.mp hg s.1 s.2).symm
 have b3:E.index∣2:=by
  rw[<-a8,Zk];have hS3cyc:IsCyclic S3:=isCyclic_of_prime_card V;have c0:Nat.card (Qp S3)=2:=(by rw[IsCyclic.card_mulAut,V];decide);exact c0▸ψ.range.card_subgroup_dvd_card
 let W:Qo E:=S3.subgroupOf E
 have J:Nat.card W=3:=by
  rw[<-V];apply Qc
  exact
   { toFun:=λx=>⟨x.1.1,x.2⟩
     invFun:=λx=>⟨⟨x.1,a7 x.2⟩,x.2⟩
     left_inv:=λ_=>rfl
     right_inv:=λ_=>rfl }
 have a3:W≤Subgroup.center E:=by intro s hs;apply YU.mpr;intro c;exact YR (Z9.mp c.2 s.1 hs).symm
 have hS3C_n:W.Normal:=⟨λs hs c=>by
  have c7:=YU.mp (a3 hs) c
  rwa[c7,ZK]⟩
 have Y:¬3∣W.index:=by
  intro d5;have c8:9∣Nat.card E:=(by rw[<-W.card_mul_index,J];exact Nat.mul_dvd_mul_left 3 d5);exact a6 (c8.trans E.card_subgroup_dvd_card)
 have hcop:(Nat.card W).Coprime W.index:=by rw[J];exact Nat.prime_three.coprime_iff_not_dvd.mpr Y
 obtain⟨B,hB⟩:=Subgroup.exists_right_complement'_of_coprime (N:=W) hcop;have a4:Nat.card B=W.index:=hB.symm.index_eq_card.symm;have c1:¬3∣Nat.card B:=a4▸Y
 have a5:∀c:E,c∈B<->c^Nat.card B=1:=by
  intro c;constructor
  . intro hc
    exact Zv Subtype.val (pow_card_eq_one' (x:=(⟨c,hc⟩:B)))
  . intro hc
    obtain⟨⟨s,b⟩,hsb⟩:=hB.2 c;change s.1*b.1=c at hsb;have hcomm:Qs s.1 b.1:=(YU.mp (a3 s.2) b.1).symm;have b4:b.1^Nat.card B=1:=Zv Subtype.val (pow_card_eq_one' (x:=b));have b5:s.1^Nat.card B=1:=(by have h1:(s.1*b.1)^Nat.card B=1:=hsb.symm▸hc;rw[hcomm.mul_pow,b4,ZG] at h1;exact h1);have c9:s.1^3=1:=(by have hpow:s^Nat.card W=1:=pow_card_eq_one' (x:=s);rw[J] at hpow;exact Zv Subtype.val hpow);have hs1:s.1=1:=(by have d0:orderOf s.1∣3:=Zr c9;have d1:orderOf s.1∣Nat.card B:=Zr b5;have hd:orderOf s.1∣Nat.gcd 3 (Nat.card B):=Qe d0 d1;have d2:Nat.gcd 3 (Nat.card B)=1:=Nat.prime_three.coprime_iff_not_dvd.mpr c1;rw[d2] at hd;exact Zt.mp (Q9.mp hd));rw[<-hsb,hs1,ZF];exact b.2
 let BM:Qo U:=B.map E.subtype
 have c2:BM.Normal:=by
  constructor;rintro _ ⟨b,hb,rfl⟩ g;refine⟨⟨g*b.1*g⁻¹,a2.conj_mem b.1 b.2 g⟩,?_,rfl⟩;change(⟨g*b.1*g⁻¹,a2.conj_mem b.1 b.2 g⟩:E)∈B;rw[a5];apply YR;change(g*b.1*g⁻¹)^Nat.card B=1
  rw[conj_pow,show b.1^Nat.card B=1 from Zv Subtype.val ((a5 b).mp hb),
   ZG,ZH]
 have b6:¬3∣Nat.card BM:=by
  have X:Nat.card BM=Nat.card B :=
   Qc (Subgroup.equivMapOfInjective B E.subtype Subtype.val_injective).symm.toEquiv
  rwa[X]
 have a9:BM=⊥:=le_bot_iff.mp ((XG c2 b6).trans_eq hbot)
 have d3:Nat.card B=1:=by
  have X:Nat.card B=Nat.card BM :=
   Qc (Subgroup.equivMapOfInjective B E.subtype Subtype.val_injective).toEquiv
  rw[X,a9,Subgroup.card_bot]
 have b0:Nat.card E=3:=by rw[<-W.card_mul_index,J,<-a4,d3,ZG]
 rw[<-E.card_mul_index,b0];exact Nat.mul_dvd_mul_left 3 b3
lemma Xp {G:Type*}[Group G][Finite G][Group.IsSolvable G](b0:∀p:ℕ,p.Prime->p∣Nat.card G->p=2\/p=3\/p=5)(d1:X1 G 2=⊥):Subgroup.centralizer ((X1 G 3⊔X1 G 5:Qo G):Set G)≤X1 G 3⊔X1 G 5:=by
 classical
 let:Fact (Qt 3):=⟨Z2⟩;let:Fact (Qt 5):=⟨by decide⟩;let U:=X1 G 3;let V:=X1 G 5;have:U.Normal:=X5 3;have:V.Normal:=X5 5;let F:=U⊔V;have:F.Normal:=XT U V;let C:=Subgroup.centralizer (F:Set G);have:C.Normal:=Xt F;by_contra hnot;let qF:=QuotientGroup.mk' F;let E:=C.map qF;have:E.Normal:=Subgroup.Normal.map ‹_› qF (YQ F)
 have a7:E≠⊥:=by
  intro hbot;apply hnot;intro c hc;have h1:qF c=1:=(by have:qF c∈E:=⟨c,hc,rfl⟩;rwa[hbot] at this);exact(YP c).mp h1
 have:Qr E:=E.nontrivial_iff_ne_bot.mpr a7
 obtain⟨A0,_,hA0c,c6⟩:∃A0:Qo E,A0.Characteristic/\IsMulCommutative A0/\A0≠⊥:=by
  have hex:∃n,derivedSeries E n≠⊥/\derivedSeries E (n+1)=⊥:=by
   by_contra! hall
   have hne:∀k,derivedSeries E k≠⊥:=λk=>by
    induction k with
    | zero =>
     rw[derivedSeries_zero];intro htop;obtain⟨x,hx⟩:=exists_ne (1:E);exact hx (by simpa[htop] using YX x)
    | succ k ih=>exact hall k ih
   obtain⟨m,hm⟩:=XA (G:=E);exact hne m hm
  obtain⟨n,hne,hbot⟩:=hex;refine⟨derivedSeries E n,inferInstance,?_,hne⟩;exact Subgroup.commutator_self_eq_bot_iff.mp hbot
 let J:Qo (G⧸F):=A0.map E.subtype;have:J.Normal:=inferInstance;have:IsMulCommutative J:=inferInstanceAs (IsMulCommutative (A0.map E.subtype))
 have a8:J≠⊥:=by intro hb;apply c6;rw[eq_bot_iff];intro x hx;have:(x:G⧸F)∈J:=⟨x,hx,rfl⟩;rw[hb] at this;exact YR this
 have Y:1<Nat.card J:=J.one_lt_card_iff_ne_bot.mpr a8;obtain⟨p,hp,d0⟩:=Nat.exists_prime_and_dvd Y.ne';let:Fact p.Prime:=⟨hp⟩;obtain⟨a0,c7⟩:=exists_prime_orderOf_dvd_card' (G:=J) p d0
 have b9:IsPGroup p (Subgroup.zpowers a0) :=
  IsPGroup.of_card (n:=1) (by rw[Z4,c7,ZN])
 obtain⟨Pp,e6⟩:=b9.exists_le_sylow
 have hPp_char:(Pp:Qo J).Characteristic :=
  Pp.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
 let L:Qo (G⧸F):=(Pp:Qo J).map J.subtype;have:L.Normal:=inferInstance;have b1:IsPGroup p L:=Pp.isPGroup'.map J.subtype
 have a9:L≠⊥:=by intro hb;have hmem:(a0:G⧸F)∈L:=⟨a0,e6 (Zf a0),rfl⟩;rw[hb] at hmem;have h1:a0=1:=YR hmem;rw[h1,orderOf_one] at c7;exact hp.ne_one c7.symm
 have a1:L≤E:=by rintro _ ⟨a,_,rfl⟩;obtain⟨c,_,hc⟩:=a.2;change(a:G⧸F)∈E;rw[<-hc];exact c.2
 let D:Qo G:=L.comap qF⊓C;have:D.Normal:=Subgroup.normal_inf_normal _ _
 have c0:D.map qF=L:=by
  apply Qf
  . rintro _ ⟨d,hd,rfl⟩;exact hd.1
  . intro y hy
    obtain⟨c,e7,rfl⟩:=a1 hy;exact⟨c,⟨hy,e7⟩,rfl⟩
 let X:Qo D:=F.subgroupOf D
 have a3:X≤Subgroup.center D:=by intro d hd;apply YU.mpr;intro e;exact YR (Z9.mp e.2.2 d.1 hd).symm
 have a2:∀a∈X,∀b∈X,a*b=b*a:=λa ha b _ =>
  (YU.mp (a3 ha) b).symm
 let R:Qo D :=
  { carrier:={d|d∈X/\(orderOf d).Coprime p}
    one_mem':=⟨X.one_mem,by simp⟩
    mul_mem':=λ{a b} ha hb=>by
     refine⟨X.mul_mem ha.1 hb.1,?_⟩;have hcomm:Qs a b:=a2 a ha.1 b hb.1;exact(ha.2.mul_left hb.2).coprime_dvd_left (hcomm.orderOf_mul_dvd_mul_orderOf)
    inv_mem':=λ{a} ha=>⟨X.inv_mem ha.1,by rw[orderOf_inv];exact ha.2⟩ }
 have c8:R≤Subgroup.center D:=λr hr=>a3 hr.1
 have hRn:R.Normal:=⟨λr hr d=>by
  have d2:=YU.mp (c8 hr) d
  rwa[d2,ZK]⟩
 have c1:(Nat.card R).Coprime p:=by
  rw[Nat.coprime_comm,hp.coprime_iff_not_dvd];intro e8;obtain⟨r,hr⟩:=exists_prime_orderOf_dvd_card' (G:=R) p e8;have a4:(orderOf (r:D)).Coprime p:=r.2.2;rw[Subgroup.orderOf_coe,hr] at a4;have d3:p=1:=(by simpa[Qu] using a4);exact hp.ne_one d3
 have b2:IsPGroup p (D⧸R):=by
  rw[IsPGroup.iff_orderOf];intro y;obtain⟨d,rfl⟩:=YQ R y;have d4:qF d.1∈L:=d.2.1;obtain⟨k,hk⟩:=b1.exists_card_eq;have c2:d^p^k∈X:=(by change(d^p^k).1∈F;rw[Zq];apply(YP _).mp;change qF (d.1^p^k)=1;rw[Zz,<-hk];exact Zv Subtype.val (pow_card_eq_one' (x:=(⟨qF d.1,d4⟩:L))));let w:D:=d^p^k;let r:=(orderOf w).factorization p;have b3:p^r∣orderOf w:=Nat.ordProj_dvd (orderOf w) p;let m:=orderOf w / p^r;have b7:m.Coprime p:=(by rw[Nat.coprime_comm,hp.coprime_iff_not_dvd];exact Nat.not_dvd_ordCompl hp (orderOf_pos w).ne');have d5:orderOf (w^p^r)=m:=(by rw[orderOf_pow_of_dvd (pow_ne_zero r hp.ne_zero) b3]);have d6:w^p^r∈R:=⟨X.pow_mem c2 _,d5.symm▸b7⟩
  have c3:(QuotientGroup.mk' R d)^p^(k+r)=1:=by
   have h1:(QuotientGroup.mk' R d)^p^(k+r)=QuotientGroup.mk' R (w^p^r):=(by rw[ZM,ZO,<-Zz,<-Zz]);rw[h1];exact(YP _).mpr d6
  obtain⟨e,_,he⟩:=(Q8 hp).mp (Zr c3);exact⟨e,he⟩
 have W:(Nat.card R).Coprime R.index:=by obtain⟨e,he⟩:=b2.exists_card_eq;change(Nat.card R).Coprime (Nat.card (D⧸R));rw[he];exact c1.pow_right e
 obtain⟨S,hS⟩:=Subgroup.exists_right_complement'_of_coprime (N:=R) W;have a5:Nat.card S=R.index:=hS.symm.index_eq_card.symm
 have d7:IsPGroup p S:=by obtain⟨e,he⟩:=b2.exists_card_eq;exact IsPGroup.of_card (a5.trans he)
 have a6:∀d:D,d∈S<->d^Nat.card S=1:=by
  intro d;constructor
  . intro hd
    exact Zv Subtype.val (pow_card_eq_one' (x:=(⟨d,hd⟩:S)))
  . intro hd
    obtain⟨⟨r,s⟩,hrs⟩:=hS.2 d;change r.1*s.1=d at hrs;have hcomm:Qs r.1 s.1:=(YU.mp (c8 r.2) s.1).symm;have c4:s.1^Nat.card S=1:=Zv Subtype.val (pow_card_eq_one' (x:=s));have c5:r.1^Nat.card S=1:=(by have h1:(r.1*s.1)^Nat.card S=1:=hrs.symm▸hd;rw[hcomm.mul_pow,c4,ZG] at h1;exact h1);have d8:r.1^Nat.card R=1:=Zv Subtype.val (pow_card_eq_one' (x:=r));have d9:r.1=1:=(by have e0:orderOf r.1∣Nat.card R:=Zr d8;have e4:orderOf r.1∣Nat.card S:=Zr c5;have hd0:orderOf r.1∣Nat.gcd (Nat.card R) (Nat.card S):=Qe e0 e4;rw[a5,show Nat.gcd (Nat.card R) R.index=1 from W] at hd0;exact Zt.mp (Q9.mp hd0));rw[<-hrs,d9,ZF];exact s.2
 let SG:Qo G:=S.map D.subtype
 have b4:SG.Normal:=by
  constructor;rintro _ ⟨s,hs,rfl⟩ g;refine⟨⟨g*s.1*g⁻¹,Qk ‹D.Normal› s.1 s.2 g⟩,?_,rfl⟩;change(⟨g*s.1*g⁻¹,Qk ‹D.Normal› s.1 s.2 g⟩:D)∈S;rw[a6];apply YR;change(g*s.1*g⁻¹)^Nat.card S=1
  rw[conj_pow,show s.1^Nat.card S=1 from Zv Subtype.val ((a6 s).mp hs),
   ZG,ZH]
 have b5:IsPGroup p SG:=d7.map D.subtype
 have hpG:p∣Nat.card G :=
  d0.trans (J.card_subgroup_dvd_card.trans F.card_quotient_dvd_card)
 have b6:SG≤F:=by
  rcases b0 p hp hpG with rfl|rfl|rfl
  . have hle:=Xy b4 b5
    rw[d1] at hle;exact le_trans hle bot_le
  . exact(Xy b4 b5).trans le_sup_left
  . exact(Xy b4 b5).trans le_sup_right
 have b8:D≤F:=by intro d hd;obtain⟨⟨r,s⟩,hrs⟩:=hS.2 ⟨d,hd⟩;have c9:r.1.1*s.1.1=d:=Zv Subtype.val hrs;rw[<-c9];exact F.mul_mem r.2.1 (b6 ⟨s.1,s.2,rfl⟩)
 apply a9;rw[<-c0,eq_bot_iff];rintro _ ⟨d,hd,rfl⟩;exact(YP d).mpr (b8 hd)
lemma XZ {H V:Type*}[Group H][CommGroup V][Finite V](c0:¬2∣Nat.card V)(act:H→*Qp V)(b3:Function.Injective act){y e1:H}(c1:y^3=1)(c8:∀v:V,act y v=v->v=1)(b4:e1≠1)(U:e1^2=1)(hcomm:Qs e1 (y*e1*y⁻¹))(hprod:e1*(y*e1*y⁻¹)*(y^2*e1*(y^2)⁻¹)=1):False:=by
 let e2:H:=y*e1*y⁻¹;let e3:H:=y^2*e1*(y^2)⁻¹
 have Y:e2^2=1:=by dsimp[e2];rw[conj_pow,U,ZG,ZH]
 have b5:e3^2=1:=by dsimp[e3];rw[conj_pow,U,ZG,ZH]
 have J:e3=e1*e2:=by
  have h1:e1*e2*e3=1:=hprod;have h2:e3=(e1*e2)⁻¹:=ZU h1;have h3:(e1*e2)^2=1:=(by rw[hcomm.mul_pow,U,Y,ZF]);rw[h2];exact ZT (by simpa[ZC] using h3)
 have a2:e1*e2=e2*e1:=hcomm.eq;have a8:Qs e1 e3:=by rw[J];exact Commute.mul_right (Commute.refl e1) hcomm
 have a9:Qs e2 e3:=by rw[J];exact Commute.mul_right hcomm.symm (Commute.refl e2)
 have hy_e1:y*e1*y⁻¹=e2:=rfl;have c2:y*e2*y⁻¹=e3:=by dsimp[e2,e3];rw[ZC];group
 have b0:y*e3*y⁻¹=e1:=by
  dsimp[e3];have h1:y*(y^2*e1*(y^2)⁻¹)*y⁻¹=y^3*e1*(y^3)⁻¹:=(by rw[show y^3=y*y^2 by rw[ZE]];group);rw[h1,c1];group
 have W (v:V) (hv:v^2=1):v=1:=by
  have c9:=Zr hv;have d0:=ZX v;rcases(Q7 Z3).mp c9 with h1|h2
  . exact Zt.mp h1
  . exact(c0 (h2▸d0)).elim
 have a0:∀v:V,act e3 v=v:=by
  intro v
  have h1 (u:V):u*act e1 u=act e2 u*act e3 u:=by
   let L:V:=u*act e1 u*(act e2 u)⁻¹*(act e3 u)⁻¹;have E (a b:H) (z:V):act (a*b) z=act a (act b z):=(by rw[Zw];rfl);have a1 (a:H) (ha:a^2=1) (z:V):act a (act a z)=z:=(by rw[<-E,<-ZC,ha,Zy];rfl);have a3 (z:V):act e1 (act e2 z)=act e3 z:=(by rw[<-E,<-J]);have a4 (z:V):act e1 (act e3 z)=act e2 z:=(by rw[<-E,J,<-ZA,<-ZC,U,ZF]);have a5 (z:V):act e2 (act e1 z)=act e3 z:=by rw[<-E,<-a2,<-J]
   have X (z:V):act e2 (act e3 z)=act e1 z:=by
    have h:e2*e3=e1:=by
     calc e2*e3=e2*(e1*e2):=by rw[J]
      _=e2*(e2*e1):=by rw[a2]
      _=e2^2*e1:=by rw[<-ZA,ZC]
      _=e1:=by rw[Y,ZF]
    rw[<-E,h]
   have a6 (z:V):act e3 (act e1 z)=act e2 z:=(by rw[<-E,<-a8.eq,J,<-ZA,<-ZC,U,ZF]);have a7 (z:V):act e3 (act e2 z)=act e1 z:=by rw[<-E,<-a9.eq,E,X]
   have b6:act e1 L=L:=by
    dsimp[L];simp only[Zw,Zx,a1 e1 U,a3,a4]
    ac_rfl
   have b7:act e2 L=L⁻¹:=by
    dsimp[L];simp only[Zw,Zx,a1 e2 Y,a5,X,Q5,ZL]
    ac_rfl
   have b8:act e3 L=L⁻¹:=by
    dsimp[L];simp only[Zw,Zx,a1 e3 b5,a6,a7,Q5,ZL]
    ac_rfl
   have hsum:L*act y L*act (y^2) L=1:=by
    apply c8
    simp only[Zw,<-E,show y*y=y^2 from (ZC y).symm,
     show y*y^2=y^3 from (ZE y 2).symm,c1,Zy,YT]
    ac_rfl
   have c3:y⁻¹=y^2:=ZS (by rw[<-ZE,c1]);have b9:(y^2)⁻¹=y:=by rw[<-c3,ZL]
   have c7:e1*y=y*e3:=by
    calc e1*y=y*(y⁻¹*e1*y):=by group
     _=y*(y^2*e1*(y^2)⁻¹):=by rw[c3,b9]
     _=y*e3:=rfl
   have c4:e1*y^2=y^2*e2:=by
    calc e1*y^2=y^2*((y^2)⁻¹*e1*y^2):=by group
     _=y^2*(y*e1*y⁻¹):=by rw[b9,<-c3]
     _=y^2*e2:=rfl
   have c5:L*(act y L)⁻¹*(act (y^2) L)⁻¹=1:=by
    have h0:=Zv (act e1) hsum
    rw[Zy,Zw,Zw,b6,<-E,c7,E,b8,Zx,
     <-E,c4,E,b7,Zx] at h0
    exact h0
   have c6:L^2=1:=by
    have hmul:(L*act y L*act (y^2) L) *
     (L*(act y L)⁻¹*(act (y^2) L)⁻¹)=1:=by
     rw[hsum,c5,ZF]
    rw[ZC]
    calc L*L=(L*L)*(act y L*(act y L)⁻¹)*(act (y^2) L*(act (y^2) L)⁻¹):=by rw[ZH,ZH,ZG,ZG]
     _=(L*act y L*act (y^2) L)*(L*(act y L)⁻¹*(act (y^2) L)⁻¹):=by ac_rfl
     _=1:=hmul
   have b1:L=1:=W L c6;dsimp[L] at b1
   calc u*act e1 u=(u*act e1 u)*((act e2 u)⁻¹*act e2 u)*((act e3 u)⁻¹*act e3 u):=by rw[ZI,ZI,ZG,ZG]
    _=(u*act e1 u*(act e2 u)⁻¹*(act e3 u)⁻¹)*(act e2 u*act e3 u):=by ac_rfl
    _=1*(act e2 u*act e3 u):=by rw[b1]
    _=act e2 u*act e3 u:=ZF _
  have ha:=h1 v
  have hb:v*act e2 v=act e3 v*act e1 v:=by
   have h0:=Zv (act y) (h1 (act y⁻¹ v));have E (a b:H) (z:V):act (a*b) z=act a (act b z):=by rw[Zw];rfl
   rw[Zw,Zw,<-E,<-E,<-E,<-E,<-E,<-E,
    <-E] at h0
   have hy1:y*y⁻¹=1:=ZH y;have hy2:y*e1*y⁻¹=e2:=rfl;rw[hy1,hy2,c2,b0,Zy,YT] at h0;exact h0
  have hsq:(v*(act e3 v)⁻¹)^2=1:=by
   have hmul:(v*act e1 v)*(v*act e2 v)=(act e2 v*act e3 v)*(act e3 v*act e1 v):=by rw[ha,hb]
   have hv2:v^2=(act e3 v)^2:=by
    apply mul_right_cancel (b:=act e1 v*act e2 v);rw[ZC,ZC]
    calc v*v*(act e1 v*act e2 v)=(v*act e1 v)*(v*act e2 v):=by ac_rfl
     _=(act e2 v*act e3 v)*(act e3 v*act e1 v):=hmul
     _=act e3 v*act e3 v*(act e1 v*act e2 v):=by ac_rfl
   rw[mul_pow,Q6,hv2,ZH]
  exact(ZW.mp (W _ hsq)).symm
 have b2:e3=1:=b3 (by
  ext v;rw[Zy,YT]
  exact a0 v)
 apply b4;rw[<-b0,b2,ZG,ZH]
end GroupTools
section RationalTwoThree
lemma Yf {H:Type*}[Group H][Finite H](R:Qo H)[R.Normal](g0:IsPGroup 2 R){J E:H}(b1:orderOf J=2)(f0:orderOf E=3)(U:J∈Subgroup.center H)(c7:J∈R)(f1:∀r∈R,E*r*E⁻¹=r->r∈Subgroup.zpowers J)(b6:∀e1:H,e1≠1->e1^2=1->Qs e1 (E*e1*E⁻¹)->e1*(E*e1*E⁻¹)*(E^2*e1*(E^2)⁻¹)=1->False)(W:Qo R)(f4:(⟨J,c7⟩:R)∈W)(hW_gt:2<Nat.card W)(b7:∀w∈W,(⟨E*w.1*E⁻¹,Qk ‹R.Normal› w.1 w.2 E⟩:R)∈W):∃a∈W,a.1^2=J/\let b:H:=E*a.1*E⁻¹
 let c:H:=E^2*a.1*(E^2)⁻¹
 a.1*b*a.1⁻¹*b⁻¹=J/\(a.1*b=c\/a.1*b=c*J) ∧
 (a.1*b*c=1\/a.1*b*c=J) ∧
 (∀w∈W,w.1*a.1*w.1⁻¹=a.1\/w.1*a.1*w.1⁻¹=a.1*J) ∧
 (∀w∈W,w.1*b*w.1⁻¹=b\/w.1*b*w.1⁻¹=b*J):=by
 classical
 have ht2:J^2=1:=b1▸Zu J;have e0:E^3=1:=f0▸Zu E;let TW:Qo W:=Subgroup.zpowers ⟨⟨J,c7⟩,f4⟩
 have e4:TW≤Subgroup.center W:=Za.mpr (by
  apply YU.mpr;intro w
  exact YR (YR (YU.mp U w.1.1)))
 have hTW_n:TW.Normal:=⟨λa ha w=>by
  have:=YU.mp (e4 ha) w;rwa[this,ZK]⟩
 have c0:Nat.card TW=2:=by rw[Z4,Ze,Ze,b1]
 let a6:=W⧸TW;let qW:=QuotientGroup.mk' TW
 have:Qr a6:=Zd.mp (by
  change 1<Nat.card (W⧸TW);have h1:=YW TW
  rw[c0] at h1;omega)
 have g3:IsPGroup 2 W:=g0.to_subgroup W;have b8:IsPGroup 2 a6:=g3.to_quotient TW;have b4:Qr (Subgroup.center a6):=b8.center_nontrivial
 have g4:2∣Nat.card (Subgroup.center a6) :=
  (b8.to_subgroup (Subgroup.center a6)).card_eq_or_dvd.resolve_left
   (λh1=>(ZY.mpr (Zm.mp h1).1) b4)
 obtain⟨a5,b9⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center a6) 2 g4;obtain⟨a,d3⟩:=YQ TW a5.1
 have b2:a∉TW:=by intro f9;have h1:a5.1=1:=d3▸(YP a).mpr f9;have h2:a5=1:=YR h1;rw[h2,orderOf_one] at b9;omega
 have c1:a^2∈TW:=(YP _).mp (by
  change qW (a^2)=1;rw[Zz,d3]
  exact Zv Subtype.val (b9▸Zu a5))
 let L:W:=⟨⟨E*a.1.1*E⁻¹,Qk ‹R.Normal› a.1.1 a.1.2 E⟩,b7 a.1 a.2⟩
 let V:W:=⟨⟨E^2*a.1.1*(E^2)⁻¹,Qk ‹R.Normal› a.1.1 a.1.2 (E^2)⟩,by
  have h1:=b7 L.1 L.2;have heq:E*(E*a.1.1*E⁻¹)*E⁻¹=E^2*a.1.1*(E^2)⁻¹:=by rw[ZC];group
  convert h1 using 1;exact YR heq.symm⟩
 have c8:∀w:W,w*a*w⁻¹*a⁻¹∈TW:=λw=>(YP _).mp (by
  change qW (w*a*w⁻¹*a⁻¹)=1
  rw[Zw,Zw,Zw,Zx,Zx,d3,
   YU.mp a5.2 (qW w)];group)
 have d8:∀w:W,w*L*w⁻¹*L⁻¹∈TW:=λw=>by
  let w0:W:=⟨⟨E⁻¹*w.1.1*E,by
   simpa[ZL] using Qk ‹R.Normal› w.1.1 w.1.2 E⁻¹⟩,by
   have g5:E⁻¹=E^2:=ZS (by simpa[ZE] using e0);have h1:=b7 w.1 w.2;have h2:=b7 _ h1
   have heq:E*(E*w.1.1*E⁻¹)*E⁻¹=E⁻¹*w.1.1*E:=by
    have h3:E*(E*w.1.1*E⁻¹)*E⁻¹=E^2*w.1.1*(E^2)⁻¹:=(by rw[ZC];group);rw[h3,<-g5,ZL]
   convert h2 using 1;exact YR heq.symm⟩
  obtain⟨i,hi⟩:=c8 w0;refine⟨i,?_⟩;apply YR;apply YR;have c9:=Zv (λu:W=>E*u.1.1*E⁻¹) hi;have e6:E*J^i*E⁻¹=J^i:=by rw[(show Qs E J from YU.mp U E).zpow_right i,ZK]
  have e7:E*(w0.1.1*a.1.1*w0.1.1⁻¹*a.1.1⁻¹)*E⁻¹ =
   w.1.1*L.1.1*w.1.1⁻¹*L.1.1⁻¹:=by dsimp[w0,L];group
  simpa[e6,e7] using c9
 have b5:∀w:W,E*w.1.1*E⁻¹*w.1.1⁻¹∈Subgroup.zpowers J->w∈TW:=by
  intro w hw;obtain⟨i,hi⟩:=hw;let z:=J^i;have hi':J^i=E*w.1.1*E⁻¹*w.1.1⁻¹:=hi;have a8:E*w.1.1*E⁻¹=z*w.1.1:=(by dsimp[z];rw[hi'];group);have b3:Qs E z:=(show Qs E J from YU.mp U E).zpow_right i
  have hz3:z^3=1:=by
   have d0 (u:H) (hu:E*u*E⁻¹=z*u):E*(z*u)*E⁻¹=z*(z*u):=by
    calc E*(z*u)*E⁻¹=(E*z*E⁻¹)*(E*u*E⁻¹):=by group
     _=z*(z*u):=by rw[b3.eq,ZK,hu]
   have h1:w.1.1=z^3*w.1.1:=by
    calc w.1.1=E^3*w.1.1*(E^3)⁻¹:=by rw[e0];group
     _=E*(E*(E*w.1.1*E⁻¹)*E⁻¹)*E⁻¹:=by rw[ZD,ZC];group
     _=E*(E*(z*w.1.1)*E⁻¹)*E⁻¹:=by rw[a8]
     _=E*(z*(z*w.1.1))*E⁻¹:=by rw[d0 w.1.1 a8]
     _=(E*z*E⁻¹)*(E*(z*w.1.1)*E⁻¹):=by group
     _=z*(z*(z*w.1.1)):=by rw[b3.eq,ZK,d0 w.1.1 a8]
     _=z^3*w.1.1:=by rw[ZD,ZC];group
   exact mul_right_cancel (b:=w.1.1) (by simpa using h1.symm)
  have g6:z^2=1:=by dsimp[z];rw[<-ZP,<-zpow_mul,ZB,zpow_mul,ZP,ht2,one_zpow]
  have hz1:z=1:=by calc z=z^3*(z^2)⁻¹:=by group
   _=1:=by rw[hz3,g6];group
  have hfix:E*w.1.1*E⁻¹=w.1.1:=(by rw[a8,hz1,ZF]);obtain⟨j,hj⟩:=f1 w.1.1 w.1.2 hfix;exact⟨j,YR (YR hj)⟩
 have d1:a*L*V∈TW:=by
  apply b5 (a*L*V)
  have h1:E*(a.1.1*L.1.1*V.1.1)*E⁻¹=L.1.1*V.1.1*a.1.1:=by
   have g7:E*V.1.1*E⁻¹=a.1.1:=by
    dsimp[V];have h3:E*(E^2*a.1.1*(E^2)⁻¹)*E⁻¹=E^3*a.1.1*(E^3)⁻¹:=(by rw[show E^3=E*E^2 by rw[ZE]];group);rw[h3,e0];group
   have g8:E*L.1.1*E⁻¹=V.1.1:=by dsimp[L,V];rw[ZC];group
   calc E*(a.1.1*L.1.1*V.1.1)*E⁻¹=(E*a.1.1*E⁻¹)*(E*L.1.1*E⁻¹)*(E*V.1.1*E⁻¹):=by group
    _=L.1.1*V.1.1*a.1.1:=by rw[g8,g7]
  obtain⟨i,hi⟩:=c8 (L*V);refine⟨i,?_⟩
  have c9:L.1.1*V.1.1*a.1.1*(a.1.1*L.1.1*V.1.1)⁻¹=J^i:=by
   have h0:=Zv (λu:W=>u.1.1) hi
   have heq:L.1.1*V.1.1*a.1.1*(a.1.1*L.1.1*V.1.1)⁻¹ =
    (L.1.1*V.1.1)*a.1.1*(L.1.1*V.1.1)⁻¹*a.1.1⁻¹:=by group
   rw[heq];exact h0.symm
  change J^i=E*(a.1.1*L.1.1*V.1.1)*E⁻¹*(a.1.1*L.1.1*V.1.1)⁻¹;rw[h1];exact c9.symm
 have d2 (z:H) (hz:z∈Subgroup.zpowers J):z=1\/z=J :=
  eq_one_or_eq_of_mem_of_card_eq_two (by rw[Z4,b1]) (Zf J)
   (λh1=>by rw[h1,orderOf_one] at b1;omega) hz
 have X (w:W) (hw:w∈TW):w.1.1=1\/w.1.1=J:=by obtain⟨i,hi⟩:=hw;exact d2 w.1.1 ⟨i,Zv (λu:W=>u.1.1) hi⟩
 have a0:a.1.1*L.1.1*V.1.1=1\/a.1.1*L.1.1*V.1.1=J:=X _ d1;have c2:a.1.1^2=1\/a.1.1^2=J:=X _ c1
 have Y:a.1.1^2=J:=by
  rcases c2 with ha1|j3
  . exfalso
    have hb1:L.1.1^2=1:=(by dsimp[L];rw[conj_pow,ha1,ZG,ZH]);have hc1:V.1.1^2=1:=(by dsimp[V];rw[conj_pow,ha1,ZG,ZH]);have htinv:J⁻¹=J:=ZT (by simpa[ZC] using ht2);have a2:V.1.1⁻¹=V.1.1:=ZT (by simpa[ZC] using hc1)
    have d4:(a.1.1*L.1.1)^2=1:=by
     rcases a0 with h1|ht
     . have hab:a.1.1*L.1.1=V.1.1:=by
        calc a.1.1*L.1.1=(a.1.1*L.1.1*V.1.1)*V.1.1⁻¹:=by group
         _=V.1.1:=by rw[h1,ZF,a2]
       rw[hab,hc1]
     . have hab:a.1.1*L.1.1=V.1.1*J:=by
        have c3:Qs J V.1.1:=(YU.mp U V.1.1).symm
        calc a.1.1*L.1.1=(a.1.1*L.1.1*V.1.1)*V.1.1⁻¹:=by group
         _=J*V.1.1:=by rw[ht,a2]
         _=V.1.1*J:=c3.eq
       rw[hab,(show Qs V.1.1 J from YU.mp U V.1.1).mul_pow,
        hc1,ht2,ZF]
    have a7:Qs a.1.1 L.1.1:=by
     have h1:a.1.1*L.1.1=(a.1.1*L.1.1)⁻¹ :=
      (ZT (by simpa[ZC] using d4)).symm
     rw[Q5,ZT (by simpa[ZC] using hb1),
      ZT (by simpa[ZC] using ha1)] at h1
     exact h1
    rcases a0 with h1|ht
    . have d5:a.1.1≠1:=λh0=>b2 (by
       have:a=1:=YR (YR h0);rw[this];exact TW.one_mem)
      exact b6 a.1.1 d5 ha1 a7 h1
    . let e1:=a.1.1*J
      have d6:e1≠1:=λh0=>b2 (by
       have:a.1.1=J:=(mul_eq_one_iff_eq_inv.mp h0).trans htinv
       exact⟨1,YR (YR (by simpa using this.symm))⟩)
      have a9:Qs a.1.1 J:=YU.mp U a.1.1;have d7:e1^2=1:=by dsimp[e1];rw[a9.mul_pow,ha1,ht2,ZF]
      have d9:E*e1*E⁻¹=L.1.1*J:=by
       dsimp[e1,L];have g9':E*J*E⁻¹=J:=Zs.mpr (YU.mp U E)
       calc E*(a.1.1*J)*E⁻¹=(E*a.1.1*E⁻¹)*(E*J*E⁻¹):=by group
        _=L.1.1*J:=by rw[g9']
      have e8:E^2*e1*(E^2)⁻¹=V.1.1*J:=by
       dsimp[e1,V]
       have f6:E^2*J*(E^2)⁻¹=J :=
        Zs.mpr (YU.mp U (E^2))
       calc E^2*(a.1.1*J)*(E^2)⁻¹=(E^2*a.1.1*(E^2)⁻¹)*(E^2*J*(E^2)⁻¹):=by group
        _=V.1.1*J:=by rw[f6]
      have c4:Qs e1 (E*e1*E⁻¹):=by
       rw[d9];have a3:Qs L.1.1 J:=YU.mp U L.1.1;change(a.1.1*J)*(L.1.1*J)=(L.1.1*J)*(a.1.1*J)
       calc a.1.1*J*(L.1.1*J)=a.1.1*(J*L.1.1)*J:=by group
        _=a.1.1*(L.1.1*J)*J:=by rw[a3.eq.symm]
        _=(a.1.1*L.1.1)*(J*J):=by group
        _=(L.1.1*a.1.1)*(J*J):=by rw[a7.eq]
        _=L.1.1*(a.1.1*J)*J:=by group
        _=L.1.1*(J*a.1.1)*J:=by rw[a9.eq]
        _=(L.1.1*J)*(a.1.1*J):=by group
      have c5:e1*(E*e1*E⁻¹)*(E^2*e1*(E^2)⁻¹)=1:=by
       rw[d9,e8];have a3:Qs L.1.1 J:=YU.mp U L.1.1
       calc (a.1.1*J)*(L.1.1*J)*(V.1.1*J)=a.1.1*(J*L.1.1)*J*(V.1.1*J):=by group
        _=a.1.1*(L.1.1*J)*J*(V.1.1*J):=by rw[a3.eq.symm]
        _=a.1.1*L.1.1*J^2*(V.1.1*J):=by rw[ZC];group
        _=a.1.1*L.1.1*V.1.1*J:=by rw[ht2];group
        _=J*J:=by rw[ht]
        _=1:=by rw[<-ZC,ht2]
      exact b6 e1 d6 d7 c4 c5
  . exact j3
 have c6:L.1.1^2=J:=by dsimp[L];rw[conj_pow,Y,Zs.mpr (YU.mp U E)]
 have a1:V.1.1^2=J:=by dsimp[V];rw[conj_pow,Y,Zs.mpr (YU.mp U (E^2))]
 have a4:a.1.1*L.1.1=V.1.1\/a.1.1*L.1.1=V.1.1*J:=by
  have e9:Qs V.1.1 J:=YU.mp U V.1.1;have a2:V.1.1⁻¹=V.1.1*J:=(by apply mul_left_cancel (a:=V.1.1);rw[ZH,<-ZA,<-ZC,a1,<-ZC,ht2]);rcases a0 with h1|ht
  . right
    calc a.1.1*L.1.1=(a.1.1*L.1.1*V.1.1)*V.1.1⁻¹:=by group
     _=V.1.1*J:=by rw[h1,ZF,a2]
  . left
    calc a.1.1*L.1.1=(a.1.1*L.1.1*V.1.1)*V.1.1⁻¹:=by group
     _=J*(V.1.1*J):=by rw[ht,a2]
     _=V.1.1*(J*J):=by rw[<-ZA,e9.eq.symm,ZA]
     _=V.1.1:=by rw[<-ZC,ht2,ZG]
 have b0:a.1.1*L.1.1*a.1.1⁻¹*L.1.1⁻¹=J:=by
  rcases X _ (d8 a) with h1|ht
  . exfalso
    have j0:Qs a.1.1 L.1.1:=by
     have h0:a.1.1*L.1.1*a.1.1⁻¹*L.1.1⁻¹=1:=h1
     calc a.1.1*L.1.1=(a.1.1*L.1.1*a.1.1⁻¹*L.1.1⁻¹)*(L.1.1*a.1.1):=by group
      _=L.1.1*a.1.1:=by rw[h0,ZF]
    have f7:(a.1.1*L.1.1)^2=1:=by rw[j0.mul_pow,Y,c6,<-ZC,ht2]
    have f8:(a.1.1*L.1.1)^2=J:=by
     rcases a4 with h|h
     . rw[h,a1]
     . rw[h,(show Qs V.1.1 J from YU.mp U V.1.1).mul_pow,
        a1,ht2,ZG]
    have ht1:J=1:=f8.symm.trans f7;rw[ht1,orderOf_one] at b1;omega
  . exact ht
 have j1:∀w∈W,w.1*a.1.1*w.1⁻¹=a.1.1\/w.1*a.1.1*w.1⁻¹=a.1.1*J:=by
  intro w hw;rcases X _ (c8 ⟨w,hw⟩) with h1|ht
  . left;exact ZW.mp h1
  . right
    have a9:Qs a.1.1 J:=YU.mp U a.1.1;have ht':w.1*a.1.1*w.1⁻¹*a.1.1⁻¹=J:=ht
    calc w.1*a.1.1*w.1⁻¹=(w.1*a.1.1*w.1⁻¹*a.1.1⁻¹)*a.1.1:=by group
     _=J*a.1.1:=by rw[ht']
     _=a.1.1*J:=a9.eq.symm
 have j2:∀w∈W,w.1*L.1.1*w.1⁻¹=L.1.1\/w.1*L.1.1*w.1⁻¹=L.1.1*J:=by
  intro w hw;rcases X _ (d8 ⟨w,hw⟩) with h1|ht
  . left;exact ZW.mp h1
  . right
    have a3:Qs L.1.1 J:=YU.mp U L.1.1;have ht':w.1*L.1.1*w.1⁻¹*L.1.1⁻¹=J:=ht
    calc w.1*L.1.1*w.1⁻¹=(w.1*L.1.1*w.1⁻¹*L.1.1⁻¹)*L.1.1:=by group
     _=J*L.1.1:=by rw[ht']
     _=L.1.1*J:=a3.eq.symm
 exact⟨a.1,a.2,Y,b0,a4,a0,j1,j2⟩
lemma Yl {H:Type*}[Group H][Qq H](k6:Xd H)(R:Qo H)[R.Normal](m1:IsPGroup 2 R){U J a:H}(g4:orderOf U=2)(d8:orderOf J=3)(g9:U∈Subgroup.center H)(k7:Nat.card (H⧸R)∣6)(_h3H:3∣Nat.card H)(j0:¬3∣Nat.card R)(d4:a∈R)(X:a^2=U)(d5:a*(J*a*J⁻¹)*a⁻¹*(J*a*J⁻¹)⁻¹=U)(c0:a*(J*a*J⁻¹)=J^2*a*(J^2)⁻¹\/a*(J*a*J⁻¹)=J^2*a*(J^2)⁻¹*U)(a9:∀r∈R,r=1\/r=U\/r=a\/r=a*U\/r=J*a*J⁻¹\/r=J*a*J⁻¹*U\/r=a*(J*a*J⁻¹)\/r=a*(J*a*J⁻¹)*U)(c1:Nat.card R=8):False:=by
 classical
 let b:H:=J*a*J⁻¹;let c:H:=J^2*a*(J^2)⁻¹;let c':H:=a*b;have ht2:U^2=1:=g4▸Zu U;have a5:U≠1:=λh1=>by rw[h1,orderOf_one] at g4;omega
 have htinv:U⁻¹=U:=ZT (by simpa[ZC] using ht2);have m2:J^3=1:=d8▸Zu J;have hct (u:H):Qs u U:=YU.mp g9 u
 have b3:b^2=U:=by dsimp[b];rw[conj_pow,X,Zs.mpr (hct J)]
 have d9:c^2=U:=by dsimp[c];rw[conj_pow,X,Zs.mpr (hct (J^2))]
 have a4:c'^2=U:=by
  rcases c0 with h|h
  . change(a*b)^2=U;rw[h,d9]
  . change(a*b)^2=U;rw[h,(hct c).mul_pow,d9,ht2,ZG]
 have f6:b*a=c'*U:=by
  dsimp[c']
  have h1:a*b=U*(b*a):=by
   calc a*b=(a*b*a⁻¹*b⁻¹)*(b*a):=by group
    _=U*(b*a):=by rw[d5]
  calc b*a=U*(U*(b*a)):=by rw[<-ZA,<-ZC,ht2,ZF]
   _=U*(a*b):=by rw[<-h1]
   _=(a*b)*U:=(hct (a*b)).eq.symm
 have j3':a*c'=b*U:=by dsimp[c'];rw[<-ZA,<-ZC,X,(hct b).eq.symm]
 have k8:c'*a=b:=by dsimp[c'];rw[ZA,f6];dsimp[c'];rw[<-ZA,<-ZA,<-ZC,X,(hct b).eq.symm,ZA,<-ZC,ht2,ZG]
 have hbc':b*c'=a:=by
  calc b*c'=(b*a)*b:=by dsimp[c'];group
   _=(a*b)*(U*b):=by rw[f6];dsimp[c'];group
   _=(a*b)*(b*U):=by rw[(hct b).eq.symm]
   _=a*(b^2*U):=by rw[ZC];group
   _=a*U^2:=by rw[b3,ZC]
   _=a:=by rw[ht2,ZG]
 have k9:c'*b=a*U:=by dsimp[c'];rw[ZA,<-ZC,b3]
 have L (u:H) (hu:u^2=U):(u*U)^2=U:=by rw[(hct u).mul_pow,hu,ht2,ZG]
 have a6:b≠c'/\b≠c'*U:=by
  constructor
  . intro hbc
    have d3:a=U:=(by rw[<-hbc',hbc,<-ZC,a4]);rw[d3,ht2] at X;exact a5 X.symm
  . intro hbc
    have d3:a=1:=by
     calc a=b*c':=hbc'.symm
      _=(c'*U)*c':=by rw[hbc]
      _=c'*(c'*U):=by rw[ZA,(hct c').eq.symm]
      _=c'^2*U:=by rw[<-ZA,<-ZC]
      _=1:=by rw[a4,<-ZC,ht2]
    rw[d3,ZZ] at X;exact a5 X.symm
 let E:=QuotientGroup.mk' R
 have b0:orderOf (E J)=3:=by
  have hd:=orderOf_map_dvd E J;rw[d8] at hd;refine((Q7 Z2).mp hd).resolve_left λh1=>?_;have m3:J∈R:=(YP J).mp (Zt.mp h1);have m4:3∣Nat.card R:=(by have:=ZX (⟨J,m3⟩:R);rwa[Ze,d8] at this);exact j0 m4
 have l0:3∣Nat.card (H⧸R):=b0▸ZX (E J)
 have a7:¬∀u v:H⧸R,u*v=v*u:=by
  intro hcomm;obtain⟨w,hw⟩:=isConj_iff.mp (E.map_isConj (Yz k6 J));rw[hcomm w (E J),ZK,Zx] at hw;have h2:(E J)^2=1:=(by rw[ZC];exact mul_eq_one_iff_eq_inv.mpr hw);have hd:=Zr h2;rw[b0] at hd;omega
 have Y:Nat.card (H⧸R)=6:=by
  have hpos:0<Nat.card (H⧸R):=Zl;have hle:=Qa (by decide:0<6) k7;obtain⟨k,hk⟩:=l0;have hk2:k=1\/k=2:=(by omega);rcases hk2 with rfl|rfl
  . exfalso
    have:IsCyclic (H⧸R):=isCyclic_of_prime_card (by simpa using hk);exact a7 (λu v=>mul_comm' u v)
  . simpa using hk
 have c2:Nat.card H=48:=by rw[YW R,Y,c1]
 obtain⟨S,n1⟩:=m1.exists_le_sylow
 have c8:Nat.card (S:Qo H)=16:=by
  obtain⟨k,hk⟩:=S.isPGroup'.exists_card_eq;have e0:2^k∣48:=c2▸hk▸S.1.card_subgroup_dvd_card;have e4:16∣2^k:=hk▸S.pow_dvd_card_of_pow_dvd_card (n:=4) (c2▸(by decide:2^4∣48));have hle1:16≤2^k:=Qa (by positivity) e4
  have hlt5:k<5:=by
   by_contra! h5
   exact(by decide:¬32∣48) ((show 2^5∣2^k from pow_dvd_pow 2 h5).trans e0)
  have hge4:4≤k:=by
   by_contra! h4
   have:2^k≤2^3:=Nat.pow_le_pow_right (by decide) (by omega);norm_num at this;omega
  rw[hk,show k=4 by omega];rfl
 have j4:∃g∈(S:Qo H),g∉R:=by
  by_contra! hall
  have hle:(S:Qo H)≤R:=hall;have:=Zj hle;rw[c8,c1] at this;omega
 obtain⟨g,k2,d2⟩:=j4
 have a8:g^2∈R:=by
  have c3:(R.subgroupOf S).index=2:=by
   have f7:Nat.card (R.subgroupOf S)=8:=(by rw[<-c1];apply Qc;exact { toFun:=λu=>⟨u.1.1,u.2⟩,invFun:=λu=>⟨⟨u.1,n1 u.2⟩,u.2⟩,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl });have h1:=(R.subgroupOf S).card_mul_index;rw[f7,c8] at h1;omega
  have:(R.subgroupOf S).Normal:=Subgroup.normal_of_index_eq_two c3;have l1:(QuotientGroup.mk' (R.subgroupOf S) ⟨g,k2⟩)^2=1:=(by have:=pow_card_eq_one' (x:=QuotientGroup.mk' (R.subgroupOf S) ⟨g,k2⟩);rwa[show Nat.card (S⧸R.subgroupOf S)=2 from c3] at this);rw[<-Zz] at l1;have hmem:(⟨g,k2⟩:S)^2∈R.subgroupOf S:=(YP _).mp l1;exact hmem
 have j5:∃z:H,z∉R/\z^2∈R/\orderOf z=8:=by
  have V (z:H) (hzsq:(z^2)^2=U):orderOf z=8:=by
   have l2:z^4=U:=(by rw[show (4:ℕ)=2*2 by rfl,ZO,hzsq]);have m5:z^8=1:=(by rw[show (8:ℕ)=4*2 by rfl,ZO,l2,ht2]);have hd:=Zr m5;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_two (m:=3)).mp hd
   have m6:k=3:=by
    by_contra hne;have l3:k≤2:=(by omega);have hd4:orderOf z∣4:=hk▸pow_dvd_pow 2 l3;have h1:z^4=1:=orderOf_dvd_iff_pow_eq_one.mp hd4;exact a5 (l2.symm.trans h1)
   rw[hk,m6];rfl
  have a0 (hg2_t:g^2=1\/g^2=U) :
   ∃z:H,z∉R/\z^2∈R/\orderOf z=8:=by
   have e6:E g*E J*(E g)⁻¹=(E J)⁻¹:=by
    have f8:orderOf (E g)=2:=by
     have h2:(E g)^2=1:=by rw[<-Zz];exact(YP _).mpr a8
     exact((Q7 Z3).mp (Zr h2)).resolve_left
      (λh1=>d2 ((YP g).mp (Zt.mp h1)))
    have f9:(Subgroup.zpowers (E J)).index=2:=(by have h1:=(Subgroup.zpowers (E J)).card_mul_index;rw[Z4,b0,Y] at h1;omega);have l4:(Subgroup.zpowers (E J)).Normal:=Subgroup.normal_of_index_eq_two f9;obtain⟨i,hi⟩:=l4.conj_mem _ (Zf _) (E g);let r:=(i % 3).toNat;have b5:(E J)^r=E g*E J*(E g)⁻¹:=(by rw[<-hi,<-ZP,Int.toNat_of_nonneg (Int.emod_nonneg i (by decide))];exact zpow_eq_zpow_iff_modEq.mpr (by rw[b0];exact Int.mod_modEq i 3));have hrlt:r<3:=(by dsimp[r];omega);interval_cases r
    . exfalso;simp only[Q1] at b5
      have:E J=1:=by
       calc E J=(E g)⁻¹*(E g*E J*(E g)⁻¹)*E g:=by group
        _=1:=by rw[<-b5];group
      rw[this,orderOf_one] at b0;omega
    . exfalso;simp only[ZN] at b5
      have c6:Qs (E g) (E J):=Zs.mp b5.symm
      have htop:Subgroup.zpowers (E J)⊔Subgroup.zpowers (E g)=⊤:=by
       apply Zi;have e0:3∣Nat.card (Subgroup.zpowers (E J)⊔Subgroup.zpowers (E g):Qo (H⧸R)):=(by have:=Zg (le_sup_left:Subgroup.zpowers (E J)≤Subgroup.zpowers (E J)⊔Subgroup.zpowers (E g));rwa[Z4,b0] at this);have e4:2∣Nat.card (Subgroup.zpowers (E J)⊔Subgroup.zpowers (E g):Qo (H⧸R)):=(by have:=Zg (le_sup_right:Subgroup.zpowers (E g)≤Subgroup.zpowers (E J)⊔Subgroup.zpowers (E g));rwa[Z4,f8] at this);rw[Y]
       exact Nat.dvd_antisymm (by rw[<-Y];exact Subgroup.card_subgroup_dvd_card _)
        ((by decide:Qu 3 2).mul_dvd_of_dvd_of_dvd e0 e4)
      apply a7;intro u v;obtain⟨u1,k3,u2,hu2,rfl⟩:=Xc (Subgroup.zpowers (E J)) (Subgroup.zpowers (E g)) (htop.symm▸YX u);obtain⟨v1,k4,v2,hv2,rfl⟩:=Xc (Subgroup.zpowers (E J)) (Subgroup.zpowers (E g)) (htop.symm▸YX v);obtain⟨a1,rfl⟩:=k3;obtain⟨a2,rfl⟩:=hu2;obtain⟨b1,rfl⟩:=k4;obtain⟨b2,rfl⟩:=hv2;have hc1:=c6.zpow_zpow a2 b1;have hc2:=c6.symm.zpow_zpow a1 b2;have hc3:(E J)^a1*(E J)^b1=(E J)^b1*(E J)^a1:=(by rw[<-ZQ,<-ZQ,add_comm]);have hc4:(E g)^a2*(E g)^b2=(E g)^b2*(E g)^a2:=by rw[<-ZQ,<-ZQ,add_comm]
      calc (E J)^a1*(E g)^a2*((E J)^b1*(E g)^b2)=(E J)^a1*((E g)^a2*(E J)^b1)*(E g)^b2:=by group
       _=(E J)^a1*((E J)^b1*(E g)^a2)*(E g)^b2:=by rw[hc1.eq]
       _=((E J)^a1*(E J)^b1)*((E g)^a2*(E g)^b2):=by group
       _=((E J)^b1*(E J)^a1)*((E g)^b2*(E g)^a2):=by rw[hc3,hc4]
       _=(E J)^b1*((E J)^a1*(E g)^b2)*(E g)^a2:=by group
       _=(E J)^b1*((E g)^b2*(E J)^a1)*(E g)^a2:=by rw[hc2.eq]
       _=(E J)^b1*(E g)^b2*((E J)^a1*(E g)^a2):=by group
    . rw[<-b5];apply mul_right_cancel (b:=E J)
      rw[<-ZD,show (2:ℕ)+1=3 by rfl,ZI,<-b0,Zu]
   have c5:¬((g*a*g⁻¹=a\/g*a*g⁻¹=a*U) ∧
    (g*b*g⁻¹=b\/g*b*g⁻¹=b*U)):=by
    rintro⟨f4,hgb⟩
    have e7:(g*J*g⁻¹)*J∈R:=(YP _).mp (by
     change E ((g*J*g⁻¹)*J)=1
     rw[Zw,Zw,Zw,Zx,e6,ZI])
    let r0:=(g*J*g⁻¹)*J;have m7:J⁻¹=J^2:=ZS (by rw[<-ZE,m2]);have g0:g*J*g⁻¹=r0*J^2:=by dsimp[r0];rw[<-m7];group
    have e8:(g*J*g⁻¹)*a*(g*J*g⁻¹)⁻¹=b ∨
     (g*J*g⁻¹)*a*(g*J*g⁻¹)⁻¹=b*U:=by
     have d6:g⁻¹*a*g=a\/g⁻¹*a*g=a*U:=by
      rcases f4 with h|h
      . left;calc g⁻¹*a*g=g⁻¹*(g*a*g⁻¹)*g:=by rw[h]
         _=a:=by group
      . right;calc g⁻¹*a*g=g⁻¹*(g*a*g⁻¹*U)*g:=by rw[h,ZA a U U,<-ZC,ht2,ZG]
         _=a*(g⁻¹*U*g):=by group
         _=a*U:=by rw[show g⁻¹*U*g=U from by rw[(hct g⁻¹).eq,ZJ]]
     have heq:(g*J*g⁻¹)*a*(g*J*g⁻¹)⁻¹=g*(J*(g⁻¹*a*g)*J⁻¹)*g⁻¹:=(by group);rw[heq];rcases d6 with h1|h1
     . rw[h1];exact hgb
     . rw[h1]
       have l5:J*(a*U)*J⁻¹=b*U:=by
        calc J*(a*U)*J⁻¹=(J*a*J⁻¹)*(J*U*J⁻¹):=by group
         _=b*U:=by rw[Zs.mpr (hct J)]
       rw[l5];have l6:g*U*g⁻¹=U:=Zs.mpr (hct g);rcases hgb with h2|h2
       . right;calc g*(b*U)*g⁻¹=(g*b*g⁻¹)*(g*U*g⁻¹):=by group
          _=b*U:=by rw[h2,l6]
       . left;calc g*(b*U)*g⁻¹=(g*b*g⁻¹)*(g*U*g⁻¹):=by group
          _=b*U*U:=by rw[h2,l6]
          _=b:=by rw[ZA,<-ZC,ht2,ZG]
    have j6:r0*c*r0⁻¹=c'\/r0*c*r0⁻¹=c'*U:=by
     have j7:c=c'\/c=c'*U:=by
      rcases c0 with h|h
      . left;exact h.symm
      . right;calc c=(c*U)*U:=by rw[ZA,<-ZC,ht2,ZG]
         _=c'*U:=by rw[<-h]
     have c9' (r:H) (hr:r∈R):r*c'*r⁻¹=c'\/r*c'*r⁻¹=c'*U:=by
      have c4 (u:H) (hu:u*c'*u⁻¹=c'\/u*c'*u⁻¹=c'*U) :
       (u*U)*c'*(u*U)⁻¹=c'\/(u*U)*c'*(u*U)⁻¹=c'*U:=by
       have:(u*U)*c'*(u*U)⁻¹=u*c'*u⁻¹:=by
        calc (u*U)*c'*(u*U)⁻¹=u*(U*c')*U⁻¹*u⁻¹:=by group
         _=u*(c'*U)*U⁻¹*u⁻¹:=by rw[(hct c').eq.symm]
         _=u*c'*u⁻¹:=by group
       rwa[this]
      have g5':a*c'*a⁻¹=c'*U:=by
       apply mul_right_cancel (b:=a)
       calc a*c'*a⁻¹*a=a*c':=ZJ _ _
        _=b*U:=j3'
        _=c'*a*U:=by rw[k8]
        _=c'*(a*U):=ZA _ _ _
        _=c'*(U*a):=by rw[(hct a).eq]
        _=c'*U*a:=(ZA _ _ _).symm
      have g6':b*c'*b⁻¹=c'*U:=by
       rw[hbc'];apply mul_right_cancel (b:=b)
       rw[ZJ,ZA,(hct b).eq.symm,<-ZA,k9,
        ZA,<-ZC,ht2,ZG]
      have e9':c'*c'*c'⁻¹=c':=(by group);rcases a9 r hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      . left;group
      . left;exact Zs.mpr (hct c').symm
      . right;exact g5'
      . exact c4 a (Qn g5')
      . right;exact g6'
      . exact c4 b (Qn g6')
      . left;exact e9'
      . exact c4 c' (Ql e9')
     rcases j7 with h|h
     . rw[h];exact c9' r0 e7
     . rw[h]
       have l7:r0*U*r0⁻¹=U:=Zs.mpr (hct r0);rcases c9' r0 e7 with h2|h2
       . right;calc r0*(c'*U)*r0⁻¹=(r0*c'*r0⁻¹)*(r0*U*r0⁻¹):=by group
          _=c'*U:=by rw[h2,l7]
       . left;calc r0*(c'*U)*r0⁻¹=(r0*c'*r0⁻¹)*(r0*U*r0⁻¹):=by group
          _=c'*U*U:=by rw[h2,l7]
          _=c':=by rw[ZA,<-ZC,ht2,ZG]
    have m8:(g*J*g⁻¹)*a*(g*J*g⁻¹)⁻¹=r0*c*r0⁻¹:=(by rw[g0];dsimp[c];group);rw[m8] at e8;rcases e8 with h1|h1<;>rcases j6 with h2|h2
    . exact a6.1 (h1.symm.trans h2)
    . exact a6.2 (h1.symm.trans h2)
    . exact a6.2 (by calc b=(b*U)*U:=by rw[ZA,<-ZC,ht2,ZG]
       _=c'*U:=by rw[<-h1,h2])
    . exact a6.1 (mul_right_cancel (b:=U) (h1.symm.trans h2))
   have W (v w:H) (hvR:v∈R) (hgv:g*v*g⁻¹=w) (hvw:(v*w)^2=U) :
    ∃z:H,z∉R/\z^2∈R/\orderOf z=8:=by
    refine⟨v*g,λhvgR=>d2 (by
     have:g=v⁻¹*(v*g):=by group
     rw[this];exact R.mul_mem (R.inv_mem hvR) hvgR),?_,?_⟩
    . have heq:(v*g)^2=v*(g*v*g⁻¹)*g^2:=by rw[ZC];group
      rw[heq];exact R.mul_mem (R.mul_mem hvR (Qk ‹R.Normal› v hvR g)) a8
    . apply V
      have heq:(v*g)^2=(v*w)*g^2:=(by rw[ZC,<-hgv];group);rw[heq];rcases hg2_t with h1|ht
      . rw[h1,ZG,hvw]
      . rw[ht];exact L (v*w) hvw
   have f0:b∈R:=Qk ‹R.Normal› a d4 J;by_cases f4:g*a*g⁻¹=a\/g*a*g⁻¹=a*U
   . have d0:¬(g*b*g⁻¹=b\/g*b*g⁻¹=b*U):=λhgb=>c5 ⟨f4,hgb⟩
     have l8:g*b*g⁻¹∈R:=Qk ‹R.Normal› b f0 g;have b8:(g*b*g⁻¹)^2=U:=(by rw[conj_pow,b3,Zs.mpr (hct g)]);rcases a9 (g*b*g⁻¹) l8 with h|h|h|h|h|h|h|h
     . exfalso;rw[h,ZZ] at b8;exact a5 b8.symm
     . exfalso;rw[h,ht2] at b8;exact a5 b8.symm
     . exact W b a f0 h (by rw[f6];exact L c' a4)
     . exact W b (a*U) f0 h (by
        rw[<-ZA,f6,ZA,<-ZC,ht2,ZG,a4])
     . exact(d0 (Ql h)).elim
     . exact(d0 (Qn h)).elim
     . exact W b c' f0 h (by rw[hbc',X])
     . exact W b (c'*U) f0 h (by
        rw[<-ZA,hbc'];exact L a X)
   . have l9:g*a*g⁻¹∈R:=Qk ‹R.Normal› a d4 g
     have b9:(g*a*g⁻¹)^2=U:=(by rw[conj_pow,X,Zs.mpr (hct g)]);rcases a9 (g*a*g⁻¹) l9 with h|h|h|h|h|h|h|h
     . exfalso;rw[h,ZZ] at b9;exact a5 b9.symm
     . exfalso;rw[h,ht2] at b9;exact a5 b9.symm
     . exact(f4 (Ql h)).elim
     . exact(f4 (Qn h)).elim
     . exact W a b d4 h a4
     . exact W a (b*U) d4 h (by rw[<-ZA];exact L c' a4)
     . exact W a c' d4 h (by rw[j3'];exact L b b3)
     . exact W a (c'*U) d4 h (by
        rw[<-ZA,j3',ZA,<-ZC,ht2,ZG,b3])
  rcases a9 (g^2) a8 with b4|b4|b4|b4|b4|b4|b4|b4
  . exact a0 (Ql b4)
  . exact a0 (Qn b4)
  . exact⟨g,d2,a8,V g (b4.symm▸X)⟩
  . exact⟨g,d2,a8,V g (b4.symm▸L a X)⟩
  . exact⟨g,d2,a8,V g (b4.symm▸b3)⟩
  . exact⟨g,d2,a8,V g (b4.symm▸L b b3)⟩
  . exact⟨g,d2,a8,V g (b4.symm▸a4)⟩
  . exact⟨g,d2,a8,V g (b4.symm▸L c' a4)⟩
 obtain⟨z,n2,g8,k5⟩:=j5
 have f1:orderOf (E z)=2:=by
  have h2:(E z)^2=1:=by rw[<-Zz];exact(YP _).mpr g8
  exact((Q7 Z3).mp (Zr h2)).resolve_left
   (λh1=>n2 ((YP z).mp (Zt.mp h1)))
 have b6:E J*E z≠E z*E J:=by
  intro hcomm;have c7:Qs (E J) (E z):=hcomm
  have htop:Subgroup.zpowers (E J)⊔Subgroup.zpowers (E z)=⊤:=by
   apply Zi;have e0:3∣Nat.card (Subgroup.zpowers (E J)⊔Subgroup.zpowers (E z):Qo (H⧸R)):=(by have:=Zg (le_sup_left:Subgroup.zpowers (E J)≤Subgroup.zpowers (E J)⊔Subgroup.zpowers (E z));rwa[Z4,b0] at this);have e4:2∣Nat.card (Subgroup.zpowers (E J)⊔Subgroup.zpowers (E z):Qo (H⧸R)):=(by have:=Zg (le_sup_right:Subgroup.zpowers (E z)≤Subgroup.zpowers (E J)⊔Subgroup.zpowers (E z));rwa[Z4,f1] at this);rw[Y]
   exact Nat.dvd_antisymm (by rw[<-Y];exact Subgroup.card_subgroup_dvd_card _)
    ((by decide:Qu 3 2).mul_dvd_of_dvd_of_dvd e0 e4)
  have:(Subgroup.zpowers (E J)).Normal:=Subgroup.normal_of_index_eq_two (by
   have h1:=(Subgroup.zpowers (E J)).card_mul_index
   rw[Z4,b0,Y] at h1;omega)
  apply a7;intro u v;obtain⟨u1,k3,u2,hu2,rfl⟩:=Xc (Subgroup.zpowers (E J)) (Subgroup.zpowers (E z)) (htop.symm▸YX u);obtain⟨v1,k4,v2,hv2,rfl⟩:=Xc (Subgroup.zpowers (E J)) (Subgroup.zpowers (E z)) (htop.symm▸YX v);obtain⟨a1,rfl⟩:=k3;obtain⟨a2,rfl⟩:=hu2;obtain⟨b1,rfl⟩:=k4;obtain⟨b2,rfl⟩:=hv2;have hc1:=c7.symm.zpow_zpow a2 b1;have hc2:=c7.zpow_zpow a1 b2;have hc3:(E J)^a1*(E J)^b1=(E J)^b1*(E J)^a1:=(by rw[<-ZQ,<-ZQ,add_comm]);have hc4:(E z)^a2*(E z)^b2=(E z)^b2*(E z)^a2:=by rw[<-ZQ,<-ZQ,add_comm]
  calc (E J)^a1*(E z)^a2*((E J)^b1*(E z)^b2)=(E J)^a1*((E z)^a2*(E J)^b1)*(E z)^b2:=by group
   _=(E J)^a1*((E J)^b1*(E z)^a2)*(E z)^b2:=by rw[hc1.eq]
   _=((E J)^a1*(E J)^b1)*((E z)^a2*(E z)^b2):=by group
   _=((E J)^b1*(E J)^a1)*((E z)^b2*(E z)^a2):=by rw[hc3,hc4]
   _=(E J)^b1*((E J)^a1*(E z)^b2)*(E z)^a2:=by group
   _=(E J)^b1*((E z)^b2*(E J)^a1)*(E z)^a2:=by rw[hc2.eq]
   _=(E J)^b1*(E z)^b2*((E J)^a1*(E z)^a2):=by group
 have d1:Function.Injective (λi:Fin 3=>(E J)^(i:ℕ)*E z*((E J)^(i:ℕ))⁻¹):=by
  intro i j b7
  have a3 (k:ℕ) (hk:(E J)^k*E z=E z*(E J)^k) (hk1:k=1\/k=2):False:=by
   rcases hk1 with rfl|rfl
   . exact b6 (by simpa using hk)
   . apply b6
     have h4:(E J)^4*E z=E z*(E J)^4:=(by have:=(show Qs ((E J)^2) (E z) from hk).pow_left 2;simpa[<-ZO] using this.eq);have m9:(E J)^4=E J:=(by rw[show (4:ℕ)=3+1 by rfl,ZD,<-b0,Zu,ZF]);rwa[m9] at h4
  have h12 (h:E J*E z*(E J)⁻¹=(E J)^2*E z*((E J)^2)⁻¹):False:=by
   have h1:E J*E z*(E J)⁻¹=E z:=by
    calc E J*E z*(E J)⁻¹=(E J)⁻¹*((E J)^2*E z*((E J)^2)⁻¹)*E J:=by rw[ZC];group
     _=(E J)⁻¹*(E J*E z*(E J)⁻¹)*E J:=by rw[<-h]
     _=E z:=by group
   exact a3 1 (by simpa using Zs.mp h1) (Ql rfl)
  fin_cases i<;>fin_cases j
  . rfl
  . exfalso;simp only[Q1,ZN,inv_one,ZF,ZG] at b7
    exact a3 1 (by simpa using Zs.mp b7.symm) (Ql rfl)
  . exfalso;simp only[Q1,inv_one,ZF,ZG] at b7
    exact a3 2 (Zs.mp b7.symm) (Qn rfl)
  . exfalso;simp only[Q1,ZN,inv_one,ZF,ZG] at b7
    exact a3 1 (by simpa using Zs.mp b7) (Ql rfl)
  . rfl
  . exfalso;simp only[ZN] at b7;exact h12 b7
  . exfalso;simp only[Q1,inv_one,ZF,ZG] at b7
    exact a3 2 (Zs.mp b7) (Qn rfl)
  . exfalso;simp only[ZN] at b7;exact h12 b7.symm
  . rfl
 let m0:Fin 3 × Fin 4->(ConjClasses.mk z).carrier:=λ⟨i,j⟩ =>
  ⟨J^(i:ℕ)*z^(2*(j:ℕ)+1)*(J^(i:ℕ))⁻¹,by
   have hcop:(2*(j:ℕ)+1).Coprime (orderOf z):=(by rw[k5];fin_cases j<;>decide);have h1:IsConj z (z^(2*(j:ℕ)+1)):=k6 z (2*(j:ℕ)+1) hcop
   have h2:IsConj (z^(2*(j:ℕ)+1)) (J^(i:ℕ)*z^(2*(j:ℕ)+1)*(J^(i:ℕ))⁻¹) :=
    isConj_iff.mpr ⟨J^(i:ℕ),rfl⟩
   exact h1.trans h2⟩
 have d7:Function.Injective m0:=by
  rintro⟨i1,j1⟩ ⟨i2,j2⟩ he
  have g7:J^(i1:ℕ)*z^(2*(j1:ℕ)+1)*(J^(i1:ℕ))⁻¹ =
   J^(i2:ℕ)*z^(2*(j2:ℕ)+1)*(J^(i2:ℕ))⁻¹:=Zv Subtype.val he
  have g3 (j:Fin 4):E (z^(2*(j:ℕ)+1))=E z:=by
   rw[ZD,ZO,Zw,Zz,show E (z^2)=1 from (YP (z^2)).mpr g8,
    ZZ,ZF]
  have j8:(E J)^(i1:ℕ)*E z*((E J)^(i1:ℕ))⁻¹ =
   (E J)^(i2:ℕ)*E z*((E J)^(i2:ℕ))⁻¹:=by
   have h0:=Zv E g7;simpa only [Zw,Zx,Zz,g3] using h0
  have hi:i1=i2:=d1 j8;subst hi;have j9:z^(2*(j1:ℕ)+1)=z^(2*(j2:ℕ)+1):=(by have h1:=Zv (λu=>(J^(i1:ℕ))⁻¹*u*J^(i1:ℕ)) g7;simpa[ZA] using h1);have hmod:=pow_eq_pow_iff_modEq.mp j9;rw[k5] at hmod;have k0:2*(j1:ℕ)+1<8:=(by omega);have k1:2*(j2:ℕ)+1<8:=(by omega);have hj_eq:2*(j1:ℕ)+1=2*(j2:ℕ)+1:=(by have:=hmod;rwa[Nat.ModEq,Nat.mod_eq_of_lt k0,Nat.mod_eq_of_lt k1] at this);exact Prod.ext rfl (Fin.ext (by dsimp only;omega))
 have h12:12≤conjClassCard (ConjClasses.mk z):=by have hle:=Z6 m0 d7;rw[Qd,Nat.card_fin,Nat.card_fin] at hle;exact hle
 have hprod:=conjClassCard_mk_mul_card_centralizer z;rw[c2] at hprod
 have n0:8≤Nat.card (Subgroup.centralizer ({z}:Set H)):=by
  have hd:=Zg (Za.mpr
   (show z∈Subgroup.centralizer ({z}:Set H) from YV.mpr rfl))
  rw[Z4,k5] at hd;exact Qa Zl hd
 have hmul:12*8≤conjClassCard (ConjClasses.mk z)*Nat.card (Subgroup.centralizer ({z}:Set H)) :=
  Nat.mul_le_mul h12 n0
 omega
lemma XC {H:Type*}[Group H][Qq H][Group.IsSolvable H](m1:Xd H){J E:H}(X:orderOf J=2)(b1:orderOf E=3)(a0:J∈Subgroup.center H)(e7:8∣Nat.card H)(m2:¬9∣Nat.card H)(m3:¬5∣Nat.card H)(d6:∀p:ℕ,p.Prime->p∣Nat.card H->p=2\/p=3\/p=5)(k9:Nat.card (Subgroup.centralizer ({E}:Set H))∣6)(a3:∀e1:H,e1≠1->e1^2=1->Qs e1 (E*e1*E⁻¹)->e1*(E*e1*E⁻¹)*(E^2*e1*(E^2)⁻¹)=1->False):False:=by
 classical
 have l0:3∣Nat.card H:=b1▸ZX E;let R:=X2 H 3;have:R.Normal:=Xn Z2;have c0:¬3∣Nat.card R:=Xw Z2
 have j5:Nat.card (H⧸R)∣6 :=
  XB l0 m2
 have c1:IsPGroup 2 R:=by
  apply IsPGroup.iff_card.mpr
  have d7:∀p:ℕ,p.Prime->p∣Nat.card R->p=2:=by
   intro p hp k8;rcases d6 p hp (k8.trans R.card_subgroup_dvd_card) with rfl|rfl|rfl
   . rfl
   . exact(c0 k8).elim
   . exact(m3 (k8.trans R.card_subgroup_dvd_card)).elim
  have hpow:∀n:ℕ,n≠0->(∀p:ℕ,p.Prime->p∣n->p=2)->∃k:ℕ,n=2^k:=by
   intro n
   induction n using Nat.strong_induction_on with
   | _ n ih =>
    intro hn m0;by_cases h1:n=1
    . exact⟨0,h1⟩
    . have hp2:n.minFac=2:=m0 n.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd n)
      have h2n:2∣n:=hp2▸Nat.minFac_dvd n;obtain⟨m,rfl⟩:=h2n;have hm0:m≠0:=(by intro h0;subst h0;exact hn rfl);obtain⟨k,hk⟩:=ih m (by omega) hm0 (λp hp hpm=>m0 p hp (dvd_mul_of_dvd_right hpm 2));exact⟨k+1,by rw[hk,ZE]⟩
  exact hpow (Nat.card R) Nat.card_pos.ne' d7
 have U:J∈R:=by
  have m4:(Subgroup.zpowers J).Normal:=⟨λa ha g=>by
   obtain⟨i,rfl⟩:=ha;rw[(show Qs g J from YU.mp a0 g).zpow_right i,ZK]
   exact⟨i,rfl⟩⟩
  exact XG m4 (by rw[Z4,X];decide) (Zf J)
 have l1:4∣Nat.card R:=by
  have g5:=YW R;rw[g5] at e7;have j6:¬4∣Nat.card (H⧸R):=λh4=>(by decide:¬4∣6) (h4.trans j5);obtain⟨k,hk⟩:=c1.exists_card_eq;by_contra h4not;have l2:k<2:=(by by_contra! h2;exact h4not (hk▸pow_dvd_pow 2 h2));rcases k with _|k
  . rw[hk,Q1,ZG] at e7;exact j6 ((by decide:4∣8).trans e7)
  . have hk1:k=0:=by omega
    rw[hk,hk1,zero_add,ZN] at e7;exact j6 (Nat.dvd_of_mul_dvd_mul_right (by decide:0<2) e7)
 have j7:∀r∈R,E*r*E⁻¹=r->r∈Subgroup.zpowers J:=by
  let b2:Qo R :=
   { carrier:={r|E*r.1*E⁻¹=r.1}
     one_mem':=by simp
     mul_mem':=λ{a b} ha hb=>by
      change E*(a.1*b.1)*E⁻¹=a.1*b.1
      calc E*(a.1*b.1)*E⁻¹=(E*a.1*E⁻¹)*(E*b.1*E⁻¹):=by group
       _=a.1*b.1:=by rw[ha,hb]
     inv_mem':=λ{a} ha=>by
      change E*a.1⁻¹*E⁻¹=a.1⁻¹
      calc E*a.1⁻¹*E⁻¹=(E*a.1*E⁻¹)⁻¹:=by group
       _=a.1⁻¹:=by rw[ha] }
  have c2:Nat.card b2∣6:=by
   let φ:b2→*Subgroup.centralizer ({E}:Set H) :=
    { toFun:=λr=>⟨r.1.1,YV.mpr
       (Zs.mp r.2).symm⟩
      map_one':=rfl,map_mul':=λ_ _=>rfl }
   have hinj:Function.Injective φ:=λa b he=>by
    have l3:(φ a).1=(φ b).1:=Zv Subtype.val he;exact YR (YR l3)
   rw[<-Qc (Equiv.ofInjective φ hinj).symm];exact(MonoidHom.range φ).card_subgroup_dvd_card.trans k9
  have d8:¬3∣Nat.card b2:=λh3d=>c0 (h3d.trans b2.card_subgroup_dvd_card)
  have c3:Nat.card b2∣2 :=
   (Nat.prime_three.coprime_iff_not_dvd.mpr d8).symm.dvd_of_dvd_mul_right c2
  have k0:(⟨J,U⟩:R)∈b2 :=
   Zs.mpr (YU.mp a0 E)
  have e8:b2=Subgroup.zpowers (⟨J,U⟩:R) :=
   (YZ (Za.mpr k0) (by
    rw[Z4,Ze,X]
    exact Qa (by decide) c3)).symm
  intro r hr hfix;obtain⟨i,hi⟩:=(e8▸(hfix:(⟨r,hr⟩:R)∈b2):(⟨r,hr⟩:R)∈Subgroup.zpowers (⟨J,U⟩:R));exact⟨i,Zv Subtype.val hi⟩
 have g6:2<Nat.card (⊤:Qo R):=by rw[YY];have:=Qa Zl l1;omega
 obtain⟨aR,_,V,a8,L,f9,e4,e6⟩ :=
  Yf R c1 X b1 a0 U j7 a3 ⊤ (YX _) g6
   (λ_ _=>YX _)
 let a:H:=aR.1;let b:H:=E*a*E⁻¹;let c:H:=E^2*a*(E^2)⁻¹;let c':H:=a*b;have ht2:J^2=1:=X▸Zu J;have a9:J≠1:=λh1=>by rw[h1,orderOf_one] at X;omega
 have hct (u:H):Qs u J:=YU.mp a0 u;have g7:b∈R:=Qk ‹R.Normal› a aR.2 E;have j8:c'∈R:=R.mul_mem aR.2 g7
 have e9:b^2=J:=by dsimp[b];rw[conj_pow,V,Zs.mpr (hct E)]
 have f0:c^2=J:=by dsimp[c];rw[conj_pow,V,Zs.mpr (hct (E^2))]
 have hc'_sq:c'^2=J:=by
  rcases L with h|h
  . change(a*b)^2=J;rw[h,f0]
  . change(a*b)^2=J;rw[h,(hct c).mul_pow,f0,ht2,ZG]
 have a2:b*a=c'*J:=by
  dsimp[c']
  have h1:a*b=J*(b*a):=by
   calc a*b=(a*b*a⁻¹*b⁻¹)*(b*a):=by group
    _=J*(b*a):=by rw[a8]
  calc b*a=J*(J*(b*a)):=by rw[<-ZA,<-ZC,ht2,ZF]
   _=J*(a*b):=by rw[<-h1]
   _=(a*b)*J:=(hct (a*b)).eq.symm
 have m5':a*c'=b*J:=by dsimp[c'];rw[<-ZA,<-ZC,V,(hct b).eq.symm]
 have l4:c'*a=b:=by dsimp[c'];rw[ZA,a2];dsimp[c'];rw[<-ZA,<-ZA,<-ZC,V,(hct b).eq.symm,ZA,<-ZC,ht2,ZG]
 have hbc':b*c'=a:=by
  calc b*c'=(b*a)*b:=by dsimp[c'];group
   _=(a*b)*(J*b):=by rw[a2];dsimp[c'];group
   _=(a*b)*(b*J):=by rw[(hct b).eq.symm]
   _=a*(b^2*J):=by rw[ZC];group
   _=a*J^2:=by rw[e9,ZC]
   _=a:=by rw[ht2,ZG]
 have l5:c'*b=a*J:=by dsimp[c'];rw[ZA,<-ZC,e9]
 let C0:Qo R :=
  { carrier:={r|r.1*a=a*r.1/\r.1*b=b*r.1}
    one_mem':=⟨by simp,by simp⟩
    mul_mem':=λ{u v} hu hv=>⟨by
     change(u.1*v.1)*a=a*(u.1*v.1);rw[ZA,hv.1,<-ZA,hu.1,ZA],
     by change(u.1*v.1)*b=b*(u.1*v.1)
        rw[ZA,hv.2,<-ZA,hu.2,ZA]⟩
    inv_mem':=λ{u} hu=>⟨by
     change u.1⁻¹*a=a*u.1⁻¹
     calc u.1⁻¹*a=u.1⁻¹*(a*u.1)*u.1⁻¹:=by group
      _=u.1⁻¹*(u.1*a)*u.1⁻¹:=by rw[hu.1]
      _=a*u.1⁻¹:=by group,
     by change u.1⁻¹*b=b*u.1⁻¹
        calc u.1⁻¹*b=u.1⁻¹*(b*u.1)*u.1⁻¹:=by group
         _=u.1⁻¹*(u.1*b)*u.1⁻¹:=by rw[hu.2]
         _=b*u.1⁻¹:=by group⟩ }
 have j9:(⟨J,U⟩:R)∈C0:=⟨(hct a).eq.symm,(hct b).eq.symm⟩
 have c4:∀r∈C0,(⟨E*r.1*E⁻¹,Qk ‹R.Normal› r.1 r.2 E⟩:R)∈C0:=by
  intro r hr;have hrc':r.1*c'=c'*r.1:=by dsimp[c'];rw[<-ZA,hr.1,ZA,hr.2,<-ZA]
  have hrc:r.1*c=c*r.1:=by
   have L':c'=c\/c'=c*J:=L;rcases L' with h|h
   . rw[<-h];exact hrc'
   . have b3:c=c'*J:=by
      calc c=(c*J)*J:=by rw[ZA,<-ZC,ht2,ZG]
       _=c'*J:=by rw[<-h]
     rw[b3,<-ZA,hrc',ZA,(hct r.1).eq,<-ZA]
  have l6:E*c*E⁻¹=a:=by
   dsimp[c];have h1:E*(E^2*a*(E^2)⁻¹)*E⁻¹=E^3*a*(E^3)⁻¹:=(by rw[show E^3=E*E^2 by rw[ZE]];group);rw[h1,show E^3=1 from b1▸Zu E];group
  refine⟨?_,?_⟩
  . change(E*r.1*E⁻¹)*a=a*(E*r.1*E⁻¹)
    calc (E*r.1*E⁻¹)*a=E*(r.1*c)*E⁻¹:=by rw[<-l6];group
     _=E*(c*r.1)*E⁻¹:=by rw[hrc]
     _=a*(E*r.1*E⁻¹):=by rw[<-l6];group
  . change(E*r.1*E⁻¹)*b=b*(E*r.1*E⁻¹)
    calc (E*r.1*E⁻¹)*b=E*(r.1*a)*E⁻¹:=by dsimp[b];group
     _=E*(a*r.1)*E⁻¹:=by rw[hr.1]
     _=b*(E*r.1*E⁻¹):=by dsimp[b];group
 have f1:Nat.card C0≤2:=by
  by_contra! hC0_gt2
  obtain⟨j3,d2,j4,b8,_,b9,_,_⟩ :=
   Yf R c1 X b1 a0 U j7 a3 C0 j9 hC0_gt2 c4
  let a':H:=j3.1;let b':H:=E*a'*E⁻¹;let c'':H:=E^2*a'*(E^2)⁻¹;have c5:(⟨b',Qk ‹R.Normal› a' j3.2 E⟩:R)∈C0:=c4 j3 d2
  have d3:(⟨c'',Qk ‹R.Normal› a' j3.2 (E^2)⟩:R)∈C0:=by
   have h1:=c4 _ c5;have heq:E*(E*a'*E⁻¹)*E⁻¹=E^2*a'*(E^2)⁻¹:=by rw[ZC];group
   convert h1 using 1;exact YR heq.symm
  have c6:Qs a' a:=d2.1;have a1:Qs a' b:=d2.2;have c7:Qs b' a:=c5.1;have f4:Qs b' b:=c5.2;have hc''_a:Qs c'' a:=d3.1;have hc''_b:Qs c'' b:=d3.2
  have k1:Qs a' c:=by
   have L':c'=c\/c'=c*J:=L;rcases L' with h|h
   . rw[<-h];exact c6.mul_right a1
   . have b3:c=c'*J:=by
      calc c=(c*J)*J:=by rw[ZA,<-ZC,ht2,ZG]
       _=c'*J:=by rw[<-h]
     rw[b3];exact(c6.mul_right a1).mul_right (hct a')
  have k2:Qs b' c:=by
   have L':c'=c\/c'=c*J:=L;rcases L' with h|h
   . rw[<-h];exact c7.mul_right f4
   . have b3:c=c'*J:=by
      calc c=(c*J)*J:=by rw[ZA,<-ZC,ht2,ZG]
       _=c'*J:=by rw[<-h]
     rw[b3];exact(c7.mul_right f4).mul_right (hct b')
  let e1:H:=a*a'
  have d4:e1≠1/\e1≠J:=by
   have b4:a*b≠b*a:=λh=>by
    rw[a2] at h;have h':c'=c'*J:=h;exact a9 (mul_left_cancel (a:=c') (by simpa using h'.symm))
   constructor
   . intro h0
     have b0:a'=a*J:=(by have:a'=a⁻¹:=ZU h0;rw[this];apply mul_left_cancel (a:=a);rw[ZH,<-ZA,<-ZC,V,<-ZC,ht2]);have a2':a'*b=b*a':=a1.eq;rw[b0,ZA,(hct b).eq.symm,<-ZA,<-ZA b a J] at a2';exact b4 (mul_right_cancel (b:=J) a2')
   . intro h0
     have b0:a'=a:=(by apply mul_left_cancel (a:=a);rw[<-ZC,V];exact h0);exact b4 (b0▸a1.eq)
  have d5:e1^2=1:=(by dsimp[e1];rw[c6.symm.mul_pow,V,j4,<-ZC,ht2]);have b5:E*e1*E⁻¹=b*b':=(by dsimp[e1,b,b'];group);have c8:E^2*e1*(E^2)⁻¹=c*c'':=by dsimp[e1,c,c''];group
  have a6:Qs e1 (E*e1*E⁻¹):=by
   rw[b5];dsimp[e1]
   have a2':b'*a'=a'*b'*J:=by
    have h1:a'*b'=J*(b'*a'):=by
     calc a'*b'=(a'*b'*a'⁻¹*b'⁻¹)*(b'*a'):=by group
      _=J*(b'*a'):=by rw[b8]
    calc b'*a'=J*(J*(b'*a')):=by rw[<-ZA,<-ZC,ht2,ZF]
     _=J*(a'*b'):=by rw[<-h1]
     _=(a'*b')*J:=(hct (a'*b')).eq.symm
   change(a*a')*(b*b')=(b*b')*(a*a')
   calc (a*a')*(b*b')=a*(a'*b)*b':=by group
    _=a*(b*a')*b':=by rw[a1.eq]
    _=(a*b)*(a'*b'):=by group
    _=(b*a*J)*(b'*a'*J):=by
     rw[a2,a2'];dsimp[c']
     rw[ZA (a*b) J J,<-ZC,ht2,ZG,
      ZA (a'*b') J J,<-ZC,ht2,ZG]
    _=(b*a)*(b'*a')*(J*J):=by
     calc (b*a*J)*(b'*a'*J)=(b*a)*(J*(b'*a'))*J:=by group
      _=(b*a)*((b'*a')*J)*J:=by rw[(hct (b'*a')).eq.symm]
      _=(b*a)*(b'*a')*(J*J):=by group
    _=b*(a*b')*a':=by rw[<-ZC,ht2,ZG];group
    _=b*(b'*a)*a':=by rw[c7.eq.symm]
    _=(b*b')*(a*a'):=by group
  have d9:e1*(E*e1*E⁻¹)*(E^2*e1*(E^2)⁻¹) =
   (a*b*c)*(a'*b'*c''):=by
   rw[b5,c8];dsimp[e1]
   calc (a*a')*(b*b')*(c*c'')=a*(a'*b)*b'*c*c'':=by group
    _=a*(b*a')*b'*c*c'':=by rw[a1.eq]
    _=a*b*a'*(b'*c)*c'':=by group
    _=a*b*a'*(c*b')*c'':=by rw[k2.eq]
    _=a*b*(a'*c)*b'*c'':=by group
    _=a*b*(c*a')*b'*c'':=by rw[k1.eq]
    _=(a*b*c)*(a'*b'*c''):=by group
  have e0:e1*(E*e1*E⁻¹)*(E^2*e1*(E^2)⁻¹)=1 ∨
   e1*(E*e1*E⁻¹)*(E^2*e1*(E^2)⁻¹)=J:=by
   rw[d9];rcases f9 with h1|h1<;>rcases b9 with h2|h2
   . left;rw[h1,h2,ZF]
   . right;rw[h1,h2,ZF]
   . right;rw[h1,h2,ZG]
   . left;rw[h1,h2,<-ZC,ht2]
  rcases e0 with n0|hpt
  . exact a3 e1 d4.1 d5 a6 n0
  . let e1':=e1*J
    have f6:e1'≠1:=λh0=>d4.2 (by
     have htinv:J⁻¹=J:=ZT (by simpa[ZC] using ht2)
     exact(mul_eq_one_iff_eq_inv.mp h0).trans htinv)
    have f7:e1'^2=1:=by dsimp[e1'];rw[(hct e1).mul_pow,d5,ht2,ZF]
    have b5':E*e1'*E⁻¹=(E*e1*E⁻¹)*J:=by
     dsimp[e1']
     calc E*(e1*J)*E⁻¹=(E*e1*E⁻¹)*(E*J*E⁻¹):=by group
      _=(E*e1*E⁻¹)*J:=by rw[Zs.mpr (hct E)]
    have c8':E^2*e1'*(E^2)⁻¹=(E^2*e1*(E^2)⁻¹)*J:=by
     dsimp[e1']
     calc E^2*(e1*J)*(E^2)⁻¹=(E^2*e1*(E^2)⁻¹)*(E^2*J*(E^2)⁻¹):=by group
      _=(E^2*e1*(E^2)⁻¹)*J:=by rw[Zs.mpr (hct (E^2))]
    have c9:Qs e1' (E*e1'*E⁻¹):=by
     rw[b5'];dsimp[e1'];change(e1*J)*((E*e1*E⁻¹)*J)=((E*e1*E⁻¹)*J)*(e1*J)
     calc (e1*J)*((E*e1*E⁻¹)*J)=e1*(J*(E*e1*E⁻¹))*J:=by group
      _=e1*((E*e1*E⁻¹)*J)*J:=by rw[(hct _).eq.symm]
      _=(e1*(E*e1*E⁻¹))*(J*J):=by group
      _=((E*e1*E⁻¹)*e1)*(J*J):=by rw[a6.eq]
      _=(E*e1*E⁻¹)*(e1*J)*J:=by group
      _=(E*e1*E⁻¹)*(J*e1)*J:=by rw[(hct e1).eq]
      _=((E*e1*E⁻¹)*J)*(e1*J):=by group
    have d0:e1'*(E*e1'*E⁻¹)*(E^2*e1'*(E^2)⁻¹)=1:=by
     rw[b5',c8'];dsimp[e1']
     calc (e1*J)*((E*e1*E⁻¹)*J)*((E^2*e1*(E^2)⁻¹)*J)=e1*(J*(E*e1*E⁻¹))*J*((E^2*e1*(E^2)⁻¹)*J):=by group
      _=e1*((E*e1*E⁻¹)*J)*J*((E^2*e1*(E^2)⁻¹)*J):=by rw[(hct _).eq.symm]
      _=e1*(E*e1*E⁻¹)*J^2*((E^2*e1*(E^2)⁻¹)*J):=by rw[ZC J];group
      _=(e1*(E*e1*E⁻¹)*(E^2*e1*(E^2)⁻¹))*J:=by rw[ht2];group
      _=1:=by rw[hpt,<-ZC,ht2]
    exact a3 e1' f6 f7 c9 d0
 have Y (r:R) (hr:r∈C0):r.1=1\/r.1=J:=by
  have g8:C0=Subgroup.zpowers (⟨J,U⟩:R) :=
   (YZ (Za.mpr j9) (by
    rw[Z4,Ze,X];exact f1)).symm
  have hmem:r∈Subgroup.zpowers (⟨J,U⟩:R):=g8▸hr;obtain⟨i,hi⟩:=hmem
  exact eq_one_or_eq_of_mem_of_card_eq_two (by rw[Z4,X]) (Zf J)
   a9 ⟨i,Zv Subtype.val hi⟩
 have a7:∀r∈R,r=1\/r=J\/r=a\/r=a*J ∨
  r=b\/r=b*J\/r=c'\/r=c'*J:=by
  intro r hr;let rR:R:=⟨r,hr⟩
  have d1:b*a*b⁻¹=a*J:=by
   apply mul_right_cancel (b:=b)
   calc b*a*b⁻¹*b=b*a:=ZJ _ _
    _=a*b*J:=a2
    _=a*(b*J):=ZA _ _ _
    _=a*(J*b):=by rw[(hct b).eq]
    _=a*J*b:=(ZA _ _ _).symm
  have a4:a*b*a⁻¹=b*J:=by
   apply mul_right_cancel (b:=a)
   calc a*b*a⁻¹*a=a*b:=ZJ _ _
    _=c':=rfl
    _=c'*J*J:=by rw[ZA,<-ZC,ht2,ZG]
    _=b*a*J:=by rw[<-a2]
    _=b*(a*J):=ZA _ _ _
    _=b*(J*a):=by rw[(hct a).eq]
    _=b*J*a:=(ZA _ _ _).symm
  have b6:c'*a*c'⁻¹=a*J:=(by rw[l4];apply mul_right_cancel (b:=c');rw[ZJ,ZA,(hct c').eq.symm,<-ZA,m5',ZA,<-ZC,ht2,ZG]);have b7:c'*b*c'⁻¹=b*J:=by rw[l5];apply mul_right_cancel (b:=c');rw[ZJ,ZA,(hct c').eq.symm,<-ZA,hbc']
  rcases e4 rR (YX rR) with g3|g3 <;>
   rcases e6 rR (YX rR) with g4|g4
  . have a5:rR∈C0:=⟨Zs.mp g3,Zs.mp g4⟩
    rcases Y rR a5 with h1|ht
    . exact Ql h1
    . exact Qn (Ql ht)
  . have a5:aR⁻¹*rR∈C0:=by
     refine⟨?_,?_⟩
     . change(a⁻¹*r)*a=a*(a⁻¹*r)
       have h1:=Zs.mp g3
       calc a⁻¹*r*a=a⁻¹*(r*a):=ZA _ _ _
        _=a⁻¹*(a*r):=by rw[h1]
        _=a*(a⁻¹*r):=by group
     . change(a⁻¹*r)*b=b*(a⁻¹*r)
       have h1:r*b=b*J*r:=Zs.mp g4;have h2:a*b=b*J*a:=Zs.mp a4;apply mul_left_cancel (a:=a)
       calc a*(a⁻¹*r*b)=r*b:=by group
        _=b*J*r:=h1
        _=(a*b*a⁻¹)*r:=by rw[a4]
        _=a*(b*(a⁻¹*r)):=by group
    rcases Y (aR⁻¹*rR) a5 with h1|ht
    . right;right;left
      have h0:a⁻¹*r=1:=h1
      calc r=a*(a⁻¹*r):=by group
       _=a:=by rw[h0,ZG]
    . right;right;right;left
      have h0:a⁻¹*r=J:=ht
      calc r=a*(a⁻¹*r):=by group
       _=a*J:=by rw[h0]
  . have a5:(⟨b,g7⟩:R)⁻¹*rR∈C0:=by
     refine⟨?_,?_⟩
     . change(b⁻¹*r)*a=a*(b⁻¹*r)
       have h1:r*a=a*J*r:=Zs.mp g3;apply mul_left_cancel (a:=b)
       calc b*(b⁻¹*r*a)=r*a:=by group
        _=a*J*r:=h1
        _=(b*a*b⁻¹)*r:=by rw[d1]
        _=b*(a*(b⁻¹*r)):=by group
     . change(b⁻¹*r)*b=b*(b⁻¹*r)
       have h1:=Zs.mp g4
       calc b⁻¹*r*b=b⁻¹*(r*b):=ZA _ _ _
        _=b⁻¹*(b*r):=by rw[h1]
        _=b*(b⁻¹*r):=by group
    rcases Y ((⟨b,g7⟩:R)⁻¹*rR) a5 with h1|ht
    . right;right;right;right;left
      have h0:b⁻¹*r=1:=h1
      calc r=b*(b⁻¹*r):=by group
       _=b:=by rw[h0,ZG]
    . right;right;right;right;right;left
      have h0:b⁻¹*r=J:=ht
      calc r=b*(b⁻¹*r):=by group
       _=b*J:=by rw[h0]
  . have a5:(⟨c',j8⟩:R)⁻¹*rR∈C0:=by
     refine⟨?_,?_⟩
     . change(c'⁻¹*r)*a=a*(c'⁻¹*r)
       have h1:r*a=a*J*r:=Zs.mp g3;apply mul_left_cancel (a:=c')
       calc c'*(c'⁻¹*r*a)=r*a:=by group
        _=a*J*r:=h1
        _=(c'*a*c'⁻¹)*r:=by rw[b6]
        _=c'*(a*(c'⁻¹*r)):=by group
     . change(c'⁻¹*r)*b=b*(c'⁻¹*r)
       have h1:r*b=b*J*r:=Zs.mp g4;apply mul_left_cancel (a:=c')
       calc c'*(c'⁻¹*r*b)=r*b:=by group
        _=b*J*r:=h1
        _=(c'*b*c'⁻¹)*r:=by rw[b7]
        _=c'*(b*(c'⁻¹*r)):=by group
    rcases Y ((⟨c',j8⟩:R)⁻¹*rR) a5 with h1|ht
    . right;right;right;right;right;right;left
      have h0:c'⁻¹*r=1:=h1
      calc r=c'*(c'⁻¹*r):=by group
       _=c':=by rw[h0,ZG]
    . right;right;right;right;right;right;right
      have h0:c'⁻¹*r=J:=ht
      calc r=c'*(c'⁻¹*r):=by group
       _=c'*J:=by rw[h0]
 have g9:Nat.card R≤8:=by
  let S:Finset H:={1,J,a,a*J,b,b*J,c',c'*J};have k3:S.card≤8:=by refine(Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1);refine(Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1);refine(Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1);refine(Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1);refine(Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1);refine(Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1);exact(Finset.card_insert_le _ _).trans (by simp)
  let f:R->S:=λr=>⟨r.1,by
   dsimp[S];simp only[Finset.mem_insert,Finset.mem_singleton]
   exact a7 r.1 r.2⟩
  have j0:Function.Injective f:=λa b he=>YR (show (f a).1=(f b).1 from Zv Subtype.val he);exact(Z6 f j0).trans (by simpa[Nat.card_coe_set_eq] using k3)
 have j1:Nat.card R≠4:=by
  intro h4
  have j2:∀u v:R,u*v=v*u:=by
   have:Qr R:=Zd.mp (by omega);have m6:=c1.center_nontrivial
   have m7:2∣Nat.card (Subgroup.center R) :=
    (c1.to_subgroup (Subgroup.center R)).card_eq_or_dvd.resolve_left
     (λh1=>(ZY.mpr (Zm.mp h1).1) m6)
   have hQZ:Nat.card (R⧸Subgroup.center R)≤2:=by
    have h1:=YW (Subgroup.center R);rw[h4] at h1;have h2:2≤Nat.card (Subgroup.center R):=Qa Zl m7
    by_contra! hgt
    have hmul:3*2≤Nat.card (R⧸Subgroup.center R)*Nat.card (Subgroup.center R) :=
     Nat.mul_le_mul hgt h2
    omega
   have:IsCyclic (R⧸Subgroup.center R):=by
    have hpos:0<Nat.card (R⧸Subgroup.center R):=Zl;rcases(show Nat.card (R⧸Subgroup.center R)=1\/Nat.card (R⧸Subgroup.center R)=2 by omega) with h1|h2
    . have:Subsingleton (R⧸Subgroup.center R):=(Zm.mp h1).1
      exact⟨1,λx=>⟨0,Subsingleton.elim _ _⟩⟩
    . exact isCyclic_of_prime_card h2
   obtain⟨g0,l8⟩:=IsCyclic.exists_generator (α:=R⧸Subgroup.center R);obtain⟨W,l9⟩:=YQ (Subgroup.center R) g0;intro u v;obtain⟨iu,k4⟩:=l8 (QuotientGroup.mk' (Subgroup.center R) u);obtain⟨iv,k5⟩:=l8 (QuotientGroup.mk' (Subgroup.center R) v);have k4':g0^iu=QuotientGroup.mk' (Subgroup.center R) u:=k4;have k5':g0^iv=QuotientGroup.mk' (Subgroup.center R) v:=k5
   have l7:(W^iu)⁻¹*u∈Subgroup.center R:=(YP _).mp (by
    change QuotientGroup.mk' (Subgroup.center R) ((W^iu)⁻¹*u)=1
    rw[Zw,Zx,map_zpow,l9,k4',ZI])
   have m8:(W^iv)⁻¹*v∈Subgroup.center R:=(YP _).mp (by
    change QuotientGroup.mk' (Subgroup.center R) ((W^iv)⁻¹*v)=1
    rw[Zw,Zx,map_zpow,l9,k5',ZI])
   let zu:=(W^iu)⁻¹*u;let zv:=(W^iv)⁻¹*v;have k6:u=W^iu*zu:=(by dsimp[zu];group);have k7:v=W^iv*zv:=(by dsimp[zv];group);have h1:W^iu*W^iv=W^iv*W^iu:=(by rw[<-ZQ,<-ZQ,add_comm]);have h2:=YU.mp l7 (W^iv);have h3:=YU.mp m8 (W^iu);have h4:=YU.mp l7 zv;rw[k6,k7]
   calc W^iu*zu*(W^iv*zv)=W^iu*(zu*W^iv)*zv:=by group
    _=W^iu*(W^iv*zu)*zv:=by rw[h2.symm]
    _=(W^iu*W^iv)*(zu*zv):=by group
    _=(W^iv*W^iu)*(zv*zu):=by rw[h1,h4.symm]
    _=W^iv*(W^iu*zv)*zu:=by group
    _=W^iv*(zv*W^iu)*zu:=by rw[h3]
    _=W^iv*zv*(W^iu*zu):=by group
  have hab:=Zv Subtype.val (j2 aR ⟨b,g7⟩);change a*b=b*a at hab;rw[a2] at hab;have hab':c'=c'*J:=hab;exact a9 (mul_left_cancel (a:=c') (by simpa using hab'.symm))
 have f8:Nat.card R=8:=by
  obtain⟨k,hk⟩:=c1.exists_card_eq;have h4:4≤2^k:=hk▸Qa Zl l1;have h8:2^k≤8:=hk▸g9
  have m9:k=3:=by
   have l2:k<4:=by
    by_contra! hge
    have:16≤2^k:=le_trans (by decide:16≤2^4) (Nat.pow_le_pow_right (by decide) hge);omega
   have hkge:2≤k:=by
    by_contra! hlt
    interval_cases k<;>omega
   rcases(show k=2\/k=3 by omega) with rfl|rfl
   . exfalso;exact j1 (by simpa using hk)
   . rfl
  rw[hk,m9];rfl
 exact Yl m1 R c1 X b1 a0 j5 l0 c0
  aR.2 V a8 L a7 f8
end RationalTwoThree
section ExtraTools
lemma Xz {K:Type*}[Group K][Finite K](a:Qp K)(ha3:∀k:K,a (a (a k))=k)(hfpf:∀k:K,a k=k->k=1)(k:K):k*a k*a (a k)=1:=by
 let E:K->K:=λu=>u⁻¹*a u
 have hinj:Function.Injective E:=by
  intro u v huv
  have h1:v*u⁻¹=a (v*u⁻¹):=by
   rw[Zw,Zx];have h2:u⁻¹*a u=v⁻¹*a v:=huv
   calc v*u⁻¹=v*(u⁻¹*a u)*(a u)⁻¹:=by group
    _=v*(v⁻¹*a v)*(a u)⁻¹:=by rw[h2]
    _=a v*(a u)⁻¹:=by group
  have h2:v*u⁻¹=1:=hfpf _ h1.symm;exact(ZW.mp h2).symm
 have hsurj:Function.Surjective E:=Finite.injective_iff_surjective.mp hinj;obtain⟨u,rfl⟩:=hsurj k;change(u⁻¹*a u)*a (u⁻¹*a u)*a (a (u⁻¹*a u))=1;simp only[Zw,Zx,ha3];group
lemma Ya {G:Type*}[Group G][Finite G](H K:Qo G)[hHn:H.Normal]:Nat.card (H⊔K:Qo G)*Nat.card (H⊓K:Qo G)=Nat.card H*Nat.card K:=by
 classical
 let M:=H⊔K;let L:Qo M:=H.subgroupOf M;haveI:L.Normal:=Subgroup.normal_subgroupOf;let q:=QuotientGroup.mk' L;let U:K→*M⧸L:=q.comp (Subgroup.inclusion (le_sup_right:K≤M))
 have hsurj:Function.Surjective U:=by intro y;obtain⟨m,rfl⟩:=YQ L y;obtain⟨h,hh,k,hk,V⟩:=Xc H K m.2;refine⟨⟨k,hk⟩,?_⟩;change q ⟨k,Qh hk⟩=q m;apply eq_of_inv_mul_eq_one;rw[<-Zx,<-Zw];apply(YP _).mpr;change k⁻¹*m.1∈H;rw[V,show k⁻¹*(h*k)=k⁻¹*h*(k⁻¹)⁻¹ by group];exact hHn.conj_mem h hh k⁻¹
 have E:Nat.card U.ker=Nat.card (H⊓K:Qo G):=by
  apply Qc
  exact
   { toFun:=λx=>⟨x.1.1,(YP (⟨x.1.1,Qh x.1.2⟩:M)).mp x.2,x.1.2⟩
     invFun:=λx=>⟨⟨x.1,x.2.2⟩,(YP (⟨x.1,Qh x.2.2⟩:M)).mpr x.2.1⟩
     left_inv:=λ_=>rfl
     right_inv:=λ_=>rfl }
 have J:Nat.card L=Nat.card H:=by
  apply Qc
  exact
   { toFun:=λx=>⟨x.1.1,x.2⟩
     invFun:=λx=>⟨⟨x.1,Qg x.2⟩,x.2⟩
     left_inv:=λ_=>rfl
     right_inv:=λ_=>rfl }
 have h1:=U.ker.card_mul_index;rw[Zk,Z8.mpr hsurj,YY,E] at h1;have h2:=YW L;rw[J] at h2
 calc Nat.card M*Nat.card (H⊓K:Qo G)=(Nat.card (M⧸L)*Nat.card H)*Nat.card (H⊓K:Qo G):=by rw[h2]
  _=Nat.card H*(Nat.card (H⊓K:Qo G)*Nat.card (M⧸L)):=by ring
  _=Nat.card H*Nat.card K:=by rw[h1]
lemma Xg {Q:Type*}[Group Q][Finite Q]{p:ℕ}[hp:Fact p.Prime](U:IsPGroup p Q)(K:Qo Q)[hKn:K.Normal](hKne:K≠⊥):K⊓Subgroup.center Q≠⊥:=by
 classical
 letI:MulAction Q K :=
  { smul:=λg k=>⟨g*k.1*g⁻¹,hKn.conj_mem k.1 k.2 g⟩
    one_smul:=λk=>YR (by change(1:Q)*k.1*1⁻¹=k.1;simp)
    mul_smul:=λg1 g2 k=>YR (by change(g1*g2)*k.1*(g1*g2)⁻¹=g1*(g2*k.1*g2⁻¹)*g1⁻¹;group) }
 have hmod:Nat.card K ≡ Nat.card (MulAction.fixedPoints Q K) [MOD p] :=
  U.card_modEq_card_fixedPoints K
 have V:p∣Nat.card K :=
  (U.to_subgroup K).card_eq_or_dvd.resolve_left (λh1=>hKne (Zh K h1))
 have W:p∣Nat.card (MulAction.fixedPoints Q K) :=
  (Nat.ModEq.dvd_iff hmod dvd_rfl).mp V
 have E:(1:K)∈MulAction.fixedPoints Q K:=λg =>
  YR (by change g*1*g⁻¹=1;simp)
 haveI:Nonempty (MulAction.fixedPoints Q K):=⟨⟨1,E⟩⟩;have J:0<Nat.card (MulAction.fixedPoints Q K):=Zl
 have L:1<Nat.card (MulAction.fixedPoints Q K) :=
  lt_of_lt_of_le hp.out.one_lt (Qa J W)
 haveI:Qr (MulAction.fixedPoints Q K):=Zd.mp L;obtain⟨⟨k,hk⟩,hkne⟩:=exists_ne (⟨1,E⟩:MulAction.fixedPoints Q K);have hk1:k.1≠1:=λh0=>hkne (YR (YR h0))
 have X:k.1∈Subgroup.center Q:=YU.mpr λg=>by
  have hg:=Zv Subtype.val (hk g);change g*k.1*g⁻¹=k.1 at hg;exact Zs.mp hg
 intro hbot;have hmem:k.1∈(K⊓Subgroup.center Q:Qo Q):=⟨k.2,X⟩;rw[hbot] at hmem;exact hk1 hmem
lemma XD {Q:Type*}[Group Q][Finite Q](hQ3:IsPGroup 3 Q)(x:Q)(hc:Nat.card (Subgroup.centralizer ({x}:Set Q))≤9)(K:Qo Q)[K.Normal]:Nat.card (Subgroup.centralizer ({QuotientGroup.mk' K x}:Set (Q⧸K)))≤9 :=
 by haveI:Qq Q:=Fintype.ofFinite Q;exact(card_centralizer_quotient_le K x).trans hc
lemma Xh {Q:Type*}[Group Q][Finite Q](E:IsPGroup 3 Q)(x:Q)(hc:Nat.card (Subgroup.centralizer ({x}:Set Q))≤9):Nat.card (Q⧸commutator Q)≤9:=by
 have hle:=XD E x hc (commutator Q)
 have htop:Subgroup.centralizer ({QuotientGroup.mk' (commutator Q) x}:Set (Q⧸commutator Q))=⊤:=by
  rw[Subgroup.centralizer_eq_top_iff_subset];intro y hy;rw[Set.mem_singleton_iff] at hy;subst hy;refine YU.mpr λg=>?_;obtain⟨a,rfl⟩:=YQ (commutator Q) g
  have h1:QuotientGroup.mk' (commutator Q) (a*x*a⁻¹*x⁻¹)=1 :=
   (YP _).mpr (Zb (YX a) (YX x))
  simp only[Zw,Zx] at h1;exact Zs.mp (ZW.mp h1)
 rwa[htop,YY] at hle
end ExtraTools
section Step0
lemma Yv (G:Type)[Group G][Qq G][Group.IsSolvable G][Qr G](h:HasDistinctConjClassSizes G)(hs:∃a b c:ℕ,Nat.card G=2^a*3^b*5^c)(h3600:3600∣Nat.card G){x:G}(hcx:Nat.card (Subgroup.centralizer ({x}:Set G))=9):∃(H V:Type) (_:Group H) (_:Qq H) (_:Group.IsSolvable H) (_:CommGroup V) (_:Qq V) (_:Qr V) (act:H→*Qp V) (xbar:H),Xd H/\(∀p:ℕ,p.Prime->p∣Nat.card H->p=2\/p=3)/\8∣Nat.card H/\(∀v:V,v^5=1)/\Function.Injective act/\(∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)/\(orderOf xbar=3\/orderOf xbar=9)/\Nat.card (Subgroup.centralizer ({xbar}:Set H))≤9/\(∀v:V,act xbar v=v->v=1)/\(∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2):=by
 classical
 have k5:Xd G:=YM h
 have c6:∀p:ℕ,p.Prime->p∣Nat.card G->p=2\/p=3\/p=5:=by
  obtain⟨a,b,c,k2⟩:=hs;intro p hp hpd;rw[k2] at hpd;rcases hp.dvd_mul.mp hpd with h23|h5
  . rcases hp.dvd_mul.mp h23 with h2|h3
    . exact Ql ((Nat.prime_dvd_prime_iff_eq hp Z3).mp (hp.dvd_of_dvd_pow h2))
    . exact Qn (Ql ((Nat.prime_dvd_prime_iff_eq hp Z2).mp (hp.dvd_of_dvd_pow h3)))
  . exact Qn (Qn ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h5)))
 have h5G:5∣Nat.card G:=(by decide:5∣3600).trans h3600;let e7:Set (Qo G):={N:Qo G|N.Normal/\5∣N.index};have d3:e7.Nonempty:=⟨⊥,inferInstance,by rw[Subgroup.index_bot];exact h5G⟩;let b2:Finset (Qo G):=Set.Finite.toFinset (Set.toFinite e7)
 have b3:b2.Nonempty:=by obtain⟨N,hN⟩:=d3;exact⟨N,Set.Finite.mem_toFinset _ |>.mpr hN⟩
 obtain⟨L,g8,g9⟩:=Finset.exists_max_image b2 (λN:Qo G=>Nat.card N) b3
 have c1:L.Normal/\5∣L.index:=by have hmem:L∈e7:=(Set.Finite.mem_toFinset _).mp g8;exact hmem
 haveI:L.Normal:=c1.1;let J:=G⧸L;let qL:=QuotientGroup.mk' L;haveI:Qq J:=Fintype.ofFinite J;have b1:Xd J:=XF k5 L;have a1:5∣Nat.card J:=c1.2
 have a5:∀p:ℕ,p.Prime->p∣Nat.card J->p=2\/p=3\/p=5:=λp hp hpd =>
  c6 p hp (hpd.trans L.card_quotient_dvd_card)
 haveI:Qr J:=Zd.mp (by
  have:=Qa Zl a1;omega)
 let e8:Set (Qo J):={N:Qo J|N.Normal/\N≠⊥};have d4:e8.Nonempty:=⟨⊤,inferInstance,top_ne_bot⟩;let a3:Finset (Qo J):=Set.Finite.toFinset (Set.toFinite e8)
 have b4:a3.Nonempty:=by obtain⟨N,hN⟩:=d4;exact⟨N,(Set.Finite.mem_toFinset _).mpr hN⟩
 obtain⟨E,j0,j1⟩:=Finset.exists_min_image a3 (λN:Qo J=>Nat.card N) b4
 have a2:E.Normal/\E≠⊥:=by have h0:E∈e8:=(Set.Finite.mem_toFinset _).mp j0;exact h0
 haveI:E.Normal:=a2.1
 have a0:∀K:Qo J,K.Normal->K≤E->K=⊥\/K=E:=by
  intro K hKn k4;by_cases hKbot:K=⊥
  . exact Ql hKbot
  . right
    have e9:K∈a3:=(Set.Finite.mem_toFinset _).mpr ⟨hKn,hKbot⟩;exact YZ k4 (j1 K e9)
 have X:IsMulCommutative E:=by
  haveI:Qr E:=E.nontrivial_iff_ne_bot.mpr a2.2
  have hex:∃n,derivedSeries E n≠⊥/\derivedSeries E (n+1)=⊥:=by
   by_contra! hall
   have hne:∀k,derivedSeries E k≠⊥:=λk=>by
    induction k with
    | zero =>
     rw[derivedSeries_zero];intro ht;obtain⟨v,hv⟩:=exists_ne (1:E);exact hv (by simpa[ht] using YX v)
    | succ k ih=>exact hall k ih
   obtain⟨m,hm⟩:=XA (G:=E);exact hne m hm
  obtain⟨n,hne,hbot⟩:=hex;let A0:=derivedSeries E n;haveI:A0.Characteristic:=inferInstance;let AG:Qo J:=A0.map E.subtype;have j3:AG.Normal:=inferInstance;have f0:AG≤E:=(by rintro _ ⟨a,_,rfl⟩;exact a.2);have f1:AG≠⊥:=(by intro hb;apply hne;rw[eq_bot_iff];intro a ha;have:(a:J)∈AG:=⟨a,ha,rfl⟩;rw[hb] at this;exact YR this);have f4:AG=E:=(a0 AG j3 f0).resolve_left f1;have c2:A0=⊤:=(by rw[eq_top_iff];intro v _;have:(v:J)∈AG:=f4.symm▸v.2;obtain⟨a,ha,l4⟩:=this;rwa[YR l4.symm]);have d5:IsMulCommutative A0:=Subgroup.commutator_self_eq_bot_iff.mp hbot
  exact⟨⟨λa b=>by
   have ha:a∈A0:=c2.symm▸YX a;have hb:b∈A0:=c2.symm▸YX b
   exact Zv Subtype.val (d5.1.1 ⟨a,ha⟩ ⟨b,hb⟩)⟩⟩
 have W:¬5∣Nat.card (J⧸E):=by
  intro l5;let L':=E.comap qL;have j4:L'.Normal:=inferInstance
  have e4:L≤L':=λg hg=>by
   change QuotientGroup.mk g∈E;rw[(YP g).mpr hg];exact E.one_mem
  have hLlt:Nat.card L<Nat.card L':=by apply Q2 (Zj e4);intro heq;have k6:L=L':=YZ e4 heq.ge;apply a2.2;rw[eq_bot_iff];intro y hy;obtain⟨g,rfl⟩:=YQ L y;exact(YP g).mpr (k6.symm▸hy)
  have k7':5∣L'.index:=by
   let k8:G⧸L'≃*J⧸E :=
    MulEquiv.ofBijective
     (QuotientGroup.lift L' ((QuotientGroup.mk' E).comp qL) (λg hg =>
      (YP (qL g)).mpr hg))
     ⟨by
      rw[injective_iff_map_eq_one];intro z hz;obtain⟨g,rfl⟩:=YQ L' z;exact(YP g).mpr ((YP (qL g)).mp hz),
      by
       intro z;obtain⟨y,rfl⟩:=YQ E z;obtain⟨g,rfl⟩:=YQ L y
       exact⟨QuotientGroup.mk' L' g,rfl⟩⟩
   change 5∣Nat.card (G⧸L');rw[Qc k8.toEquiv];exact l5
  have hle:=g9 L' ((Set.Finite.mem_toFinset _).mpr ⟨j4,k7'⟩);omega
 have k9:5∣Nat.card E:=by have hc:=YW E;rw[hc] at a1;exact((by decide:Qt 5).dvd_mul.mp a1).resolve_left W
 have Y:∀v:E,v^5=1:=by
  let V5:Qo J :=
   { carrier:={g|g∈E/\g^5=1}
     one_mem':=⟨E.one_mem,ZZ 5⟩
     mul_mem':=λ{a b} ha hb=>by
      refine⟨E.mul_mem ha.1 hb.1,?_⟩;have l0:Qs a b:=Zv Subtype.val (X.1.1 ⟨a,ha.1⟩ ⟨b,hb.1⟩);rw[l0.mul_pow,ha.2,hb.2,ZG]
     inv_mem':=λ{a} ha=>⟨E.inv_mem ha.1,by rw[Q6,ha.2,inv_one]⟩ }
  have j5:V5.Normal:=⟨λa ha g=>⟨Qk ‹E.Normal› a ha.1 g,by
   rw[conj_pow,ha.2,ZG,ZH]⟩⟩
  have f6:V5≤E:=λ_ ha=>ha.1
  have f7:V5≠⊥:=by
   letI:Fact (Qt 5):=⟨by decide⟩;obtain⟨v0,k3⟩:=exists_prime_orderOf_dvd_card' (G:=E) 5 k9;intro hb
   have hmem:v0.1∈V5:=⟨v0.2,by
    have:=Zv Subtype.val (k3▸Zu v0)
    simpa using this⟩
   rw[hb] at hmem;have h1:v0=1:=YR hmem;rw[h1,orderOf_one] at k3;omega
  have f8:V5=E:=(a0 V5 j5 f6).resolve_left f7;intro v;apply YR;have:v.1∈V5:=f8.symm▸v.2;simpa using this.2
 letI hVcommGrp:CommGroup E :=
  { (inferInstance:Group E) with mul_comm:=X.1.1 }
 let C:=Subgroup.centralizer (E:Set J);haveI:C.Normal:=Xt E
 have f9:E≤C:=λv hv=>Z9.mpr λw hw =>
  Zv Subtype.val (X.1.1 ⟨w,hw⟩ ⟨v,hv⟩)
 let H:=J⧸C;let qC:=QuotientGroup.mk' C;haveI:Qq H:=Fintype.ofFinite H;have j6:Xd H:=XF b1 C
 have a6:¬5∣Nat.card H:=by
  let φ:J⧸E→*H:=QuotientGroup.lift E qC (λv hv =>
   (YP v).mpr (f9 hv))
  have hsurj:Function.Surjective φ:=(by intro h0;obtain⟨g,rfl⟩:=YQ C h0;exact⟨QuotientGroup.mk' E g,rfl⟩);have hd:Nat.card H∣Nat.card (J⧸E):=(by have h1:=φ.ker.card_mul_index;rw[Zk,Z8.mpr hsurj,YY] at h1;exact⟨Nat.card φ.ker,by rw[ZB,h1]⟩);exact λh5=>W (h5.trans hd)
 have a7:∀p:ℕ,p.Prime->p∣Nat.card H->p=2\/p=3:=by
  intro p hp hpd;rcases a5 p hp (hpd.trans C.card_quotient_dvd_card) with rfl|rfl|rfl
  . exact Ql rfl
  . exact Qn rfl
  . exact(a6 hpd).elim
 let b7:J→*Qp E :=
  { toFun:=λg=>MulAut.conjNormal (H:=E) g
    map_one':=Zy _
    map_mul':=λg1 g2=>Zw _ g1 g2 }
 have a4:b7.ker=C:=by
  ext g;constructor
  . intro hg
    rw[Z9];intro v hv
    have h1:=Zv Subtype.val (show b7 g ⟨v,hv⟩=⟨v,hv⟩ by
     rw[Z7.mp hg];rfl)
    exact(Zs.mp h1).symm
  . intro hg
    apply Z7.mpr;ext v;exact Zs.mpr (Z9.mp hg v.1 v.2).symm
 let act:H→*Qp E:=QuotientGroup.lift C b7 (λg hg =>
  Z7.mp (a4.symm▸hg))
 have d6:Function.Injective act:=by rw[injective_iff_map_eq_one];intro h0 g6;obtain⟨g,rfl⟩:=YQ C h0;have hgC:g∈C:=a4▸Z7.mpr g6;exact(YP g).mpr hgC
 have d7:∀S:Qo E,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤:=by
  intro S j2;let SG:Qo J:=S.map E.subtype
  have j7:SG.Normal:=⟨by
   rintro _ ⟨v,hv,rfl⟩ g
   refine⟨act (qC g) v,j2 (qC g) v hv,rfl⟩⟩
  have g0:SG≤E:=(by rintro _ ⟨v,_,rfl⟩;exact v.2);rcases a0 SG j7 g0 with hbot|htop
  . left;rw[eq_bot_iff];intro v hv
    have:v.1∈SG:=⟨v,hv,rfl⟩;rw[hbot] at this;exact YR this
  . right;rw[eq_top_iff];intro v _
    have:v.1∈SG:=htop.symm▸v.2;obtain⟨u,hu,huv⟩:=this;rwa[YR huv.symm]
 let U:J:=qL x;let xbar:H:=qC U
 have b5:Nat.card (Subgroup.centralizer ({U}:Set J))≤9 :=
  hcx▸card_centralizer_quotient_le L x
 have d1:Nat.card (Subgroup.centralizer ({xbar}:Set H))≤9 :=
  (card_centralizer_quotient_le C U).trans b5
 have a8:orderOf x∣9:=by
  have hd:=Zg (Za.mpr
   (show x∈Subgroup.centralizer ({x}:Set G) from YV.mpr rfl))
  rwa[Z4,hcx] at hd
 have c7:20∣Nat.card J:=by letI:Fact (Qt 5):=⟨by decide⟩;obtain⟨w,hw⟩:=exists_prime_orderOf_dvd_card' (G:=J) 5 a1;have hd:=Xo b1 w;rw[hw,Nat.totient_prime (by decide:Qt 5)] at hd;exact hd
 have b8:U≠1:=by
  intro h1;have htop:Subgroup.centralizer ({U}:Set J)=⊤:=(by rw[h1,Subgroup.centralizer_eq_top_iff_subset];simp);rw[htop,YY] at b5;have:=Qa Zl c7;omega
 have c8:3∣Nat.card (Subgroup.centralizer ({U}:Set J)):=by
  have g3:orderOf U∣9:=(orderOf_map_dvd qL x).trans a8;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp g3;have d8:k≠0:=(by rintro rfl;rw[Q1] at hk;exact b8 (Zt.mp hk));have g4:3∣orderOf U:=by rw[hk];obtain⟨k',rfl⟩:=Nat.exists_eq_succ_of_ne_zero d8;rw[ZE];exact dvd_mul_right 3 _
  have d9:=Zg (Za.mpr
   (show U∈Subgroup.centralizer ({U}:Set J) from YV.mpr rfl))
  rw[Z4] at d9;exact g4.trans d9
 have a9:∀v:E,act xbar v=v->v=1:=by
  intro v hv;by_contra hv1
  have g5:orderOf v.1=5:=by
   have h5:=Zv Subtype.val (Y v);have hv1':v.1≠1:=λh0=>hv1 (YR h0)
   exact((Q7 (by decide:Qt 5)).mp (Zr (by simpa using h5))).resolve_left
    (λh1=>hv1' (Zt.mp h1))
  have l1:v.1∈Subgroup.centralizer ({U}:Set J):=(by apply YV.mpr;have h1:U*v.1*U⁻¹=v.1:=Zv Subtype.val hv;exact(Zs.mp h1).symm);have l2:5∣Nat.card (Subgroup.centralizer ({U}:Set J)):=by have hd:=Zg (Za.mpr l1);rwa[Z4,g5] at hd
  have j8:15∣Nat.card (Subgroup.centralizer ({U}:Set J)) :=
   (by decide:Qu 3 5).mul_dvd_of_dvd_of_dvd c8 l2
  have:=Qa Zl j8;omega
 haveI:Qr E:=E.nontrivial_iff_ne_bot.mpr a2.2
 have b9:xbar≠1:=by intro h1;obtain⟨v,hv1⟩:=exists_ne (1:E);apply hv1;apply a9 v;rw[h1,Zy];rfl
 have e0:orderOf xbar=3\/orderOf xbar=9:=by
  have hd:orderOf xbar∣9:=(orderOf_map_dvd qC U).trans ((orderOf_map_dvd qL x).trans a8);obtain⟨k,hk2,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd;interval_cases k
  . exact(b9 (Zt.mp (by simpa using hk))).elim
  . exact Ql (by simpa using hk)
  . exact Qn (by simpa using hk)
 have c3:∀v:E,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2:=by
  intro v hv1
  have g5:orderOf v.1=5:=by
   have h5:=Zv Subtype.val (Y v);have hv1':v.1≠1:=λh0=>hv1 (YR h0)
   exact((Q7 (by decide:Qt 5)).mp (Zr (by simpa using h5))).resolve_left
    (λh1=>hv1' (Zt.mp h1))
  have hconj:=b1 v.1 2 (by rw[g5];decide);obtain⟨g,hg⟩:=isConj_iff.mp hconj;let h0:H:=qC g;have g6:act h0 v=v^2:=YR (by change g*v.1*g⁻¹=(v^2).1;simpa using hg)
  have b0:∀m:ℕ,act (h0^m) v=v^(2^m):=by
   intro m
   induction m with
   | zero=>simp
   | succ m ih =>
    rw[ZE,Zw,YS,ih,Zz,g6,<-ZO,ZB 2 (2^m),ZD]
  have j9:∃k m:ℕ,orderOf h0=2^k*3^m:=by
   have d2:∀n:ℕ,n≠0->(∀p:ℕ,p.Prime->p∣n->p=2\/p=3)->∃k m:ℕ,n=2^k*3^m:=by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
     intro hn hp;by_cases h1:n=1
     . exact⟨0,0,by simp[h1]⟩
     . rcases hp n.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd n) with h2|h3
       . obtain⟨r,hr⟩:=h2▸Nat.minFac_dvd n
         have g7:r≠0:=(by rintro rfl;exact hn (by simpa using hr));obtain⟨k,m,d0⟩:=ih r (by omega) g7 (λp hp' d2=>hp p hp' (hr▸dvd_mul_of_dvd_right d2 2));exact⟨k+1,m,by rw[hr,d0,ZE];ring⟩
       . obtain⟨r,hr⟩:=h3▸Nat.minFac_dvd n
         have g7:r≠0:=(by rintro rfl;exact hn (by simpa using hr));obtain⟨k,m,d0⟩:=ih r (by omega) g7 (λp hp' d2=>hp p hp' (hr▸dvd_mul_of_dvd_right d2 3));exact⟨k,m+1,by rw[hr,d0,ZE];ring⟩
   exact d2 (orderOf h0) (orderOf_pos h0).ne' (λp hp hpd=>a7 p hp (hpd.trans (ZX h0)))
  obtain⟨k,m,d0⟩:=j9;let c0:H:=h0^(3^m)
  have e6:orderOf c0=2^k:=by
   dsimp[c0]
   rw[orderOf_pow_of_dvd (pow_ne_zero m (by decide)) (d0▸dvd_mul_left (3^m) (2^k)),d0,
    Nat.mul_div_cancel _ (pow_pos (by decide:0<3) m)]
  have c9:∀j:ℕ,2^(3^j) % 5=2\/2^(3^j) % 5=3:=by
   intro j
   induction j with
   | zero=>left;decide
   | succ j ih =>
    rw[ZD,ZO,Nat.pow_mod];rcases ih with h2|h3
    . right;rw[h2]
    . left;rw[h3]
  have c5 (r:ℕ):v^r=v^(r % 5):=by
   have hdiv:=Qb r 5
   conv_lhs=>rw[<-hdiv,ZM,ZO,Y v,ZZ,ZF]
  rcases c9 m with h2|h3
  . refine⟨c0,⟨k,e6⟩,?_⟩
    rw[show act c0 v=v^(2^(3^m)) from b0 (3^m),c5,h2]
  . refine⟨c0⁻¹,⟨k,by rw[orderOf_inv];exact e6⟩,?_⟩
    have k0:act c0 v=v^3:=(by rw[show act c0 v=v^(2^(3^m)) from b0 (3^m),c5,h3]);have h1:act c0 (v^2)=v:=(by rw[Zz,k0,<-ZO,show 3*2=5+1 by rfl,ZM,Y v,ZF,ZN]);have h2:=Zv (act c0⁻¹) h1;rw[<-YS,<-Zw,ZI,Zy,YT] at h2;exact h2.symm
 have l3:8∣Nat.card H:=by
  obtain⟨v,hv1⟩:=exists_ne (1:E);obtain⟨c,⟨k,hck⟩,hcv⟩:=c3 v hv1
  have b6:c^2≠1:=by
   intro hc2;have h1:act (c^2) v=v:=(by rw[hc2,Zy];rfl);have h2:act (c^2) v=v^4:=(by rw[ZC,Zw,YS,hcv,Zz,hcv,<-ZO]);have h3:v^3=1:=(by apply mul_left_cancel (a:=v);rw[<-ZE,show 3+1=4 by rfl,<-h2,h1,ZG]);have hv5:=Y v;have hv1':v=1:=(by have g3:=Zr h3;have d9:=Zr hv5;exact Zt.mp (Q9.mp (Qe g3 d9)));exact hv1 hv1'
  have hkge2:2≤k:=by
   by_contra! hlt
   interval_cases k
   . rw[Q1] at hck;exact b6 (by rw[Zt.mp hck,ZZ])
   . rw[ZN] at hck;exact b6 (hck▸Zu c)
  let c4:H:=c^(2^(k-2))
  have k1:orderOf c4=4:=by
   dsimp[c4];have hd:2^(k-2)∣orderOf c:=hck▸pow_dvd_pow 2 (Nat.sub_le k 2)
   rw[orderOf_pow_of_dvd (pow_ne_zero _ (by decide)) hd,hck,
    Nat.pow_div (Nat.sub_le k 2) (by decide:0<2),show k-(k-2)=2 by omega]
  have h8:=Xo j6 c4;rw[k1] at h8;exact h8
 exact⟨H,E,inferInstance,inferInstance,inferInstance,hVcommGrp,inferInstance,inferInstance,
  act,xbar,j6,a7,l3,Y,d6,d7,e0,d1,a9,c3⟩
end Step0
section Branch1
lemma YN {H V:Type*}[Group H][CommGroup V][Qr V](act:H→*Qp V)(U:Function.Injective act)(a3:∀v:V,v^5=1){x b:H}(hcomm:Qs x b)(hx3:x^3=1)(hb3:b^3=1)(hb1:b≠1)(a4:∀v:V,act x v=v->v=1)(a5:∀v:V,act (x*b) v=v->v=1)(Y:∀v:V,act (x*b^2) v=v->v=1):False:=by
 have E (a c:H) (z:V):act (a*c) z=act a (act c z):=by rw[Zw];rfl
 have J (g:H) (hg3:g^3=1) (hCg:∀v:V,act g v=v->v=1) (v:V) :
  v*act g v*act (g^2) v=1:=by
  apply hCg
  simp only[Zw,<-E,show g*g=g^2 from (ZC g).symm,
   show g*g^2=g^3 from (ZE g 2).symm,hg3,Zy,YT]
  ac_rfl
 have a6:(x*b)^3=1:=by rw[hcomm.mul_pow,hx3,hb3,ZF]
 have W:(x*b^2)^3=1:=by rw[(hcomm.pow_right 2).mul_pow,hx3,<-ZO,ZB 2 3,ZO,hb3,ZZ,ZF]
 have X:(x*b)^2=x^2*b^2:=hcomm.mul_pow 2
 have L:(x*b^2)^2=x^2*b:=by rw[(hcomm.pow_right 2).mul_pow,<-ZO,show 2*2=3+1 by rfl,ZM,hb3,ZF,ZN]
 have a0:∀v:V,act b v=v:=by
  intro v;have a9:v*act x v*act (x^2) v=1:=J x hx3 a4 v;have hp2:v*act (x*b) v*act (x^2*b^2) v=1:=(by rw[<-X];exact J (x*b) a6 a5 v);have hp3:v*act (x*b^2) v*act (x^2*b) v=1:=by rw[<-L];exact J (x*b^2) W Y v
  have b0:(v*act b v*act (b^2) v) *
   (act x v*act (x*b) v*act (x*b^2) v) *
   (act (x^2) v*act (x^2*b) v*act (x^2*b^2) v)=1:=by
   let w:=v*act b v*act (b^2) v;have h0:=J x hx3 a4 w;dsimp[w] at h0
   rw[Zw (act x),Zw (act x),Zw (act (x^2)),Zw (act (x^2)),
    <-E,<-E,<-E,<-E] at h0
   exact h0
  have hpm:v^3 *
   (act x v*act (x*b) v*act (x*b^2) v) *
   (act (x^2) v*act (x^2*b) v*act (x^2*b^2) v)=1:=by
   have a7:(v*act x v*act (x^2) v) *
    (v*act (x*b) v*act (x^2*b^2) v) *
    (v*act (x*b^2) v*act (x^2*b) v)=1:=by
    rw[a9,hp2,hp3,ZF,ZF]
   rw[show v^3=v*v*v by rw[ZD,ZC]]
   calc v*v*v*(act x v*act (x*b) v*act (x*b^2) v)*(act (x^2) v*act (x^2*b) v*act (x^2*b^2) v)=(v*act x v*act (x^2) v)*(v*act (x*b) v*act (x^2*b^2) v)*(v*act (x*b^2) v*act (x^2*b) v):=by ac_rfl
    _=1:=a7
  have a8:v*act b v*act (b^2) v=v^3:=by
   apply mul_right_cancel (b:=(act x v*act (x*b) v*act (x*b^2) v) *
    (act (x^2) v*act (x^2*b) v*act (x^2*b^2) v))
   rw[<-ZA,b0,<-ZA,hpm]
  have b1:act b v*act (b^2) v=v^2:=by apply mul_left_cancel (a:=v);rw[<-ZA,a8,show v^3=v*v^2 by rw[ZE]]
  have a1:act (b^2) v*v=(act b v)^2:=by
   have h0:=Zv (act b) b1
   rw[Zw (act b),<-E,show b*b=b^2 from (ZC b).symm,
    <-E,show b*b^2=b^3 from (ZE b 2).symm,
    hb3,Zy,YT,Zz (act b)] at h0
   exact h0
  have a2:(act b v)^3=v^3:=by
   calc (act b v)^3=act b v*(act b v)^2:=ZE _ 2
    _=act b v*(act (b^2) v*v):=by rw[a1]
    _=v*act b v*act (b^2) v:=by ac_rfl
    _=v^3:=a8
  have h6:=Zv (λu:V=>u^2) a2
  rw[<-ZO,<-ZO,show 3*2=5+1 by rfl,ZM,ZM,
   a3 (act b v),a3 v,ZF,ZF,ZN,ZN] at h6
  exact h6
 exact hb1 (U (by ext v;rw[Zy,YT];exact a0 v))
lemma YD {H V:Type*}[Group H][Qq H][Group.IsSolvable H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(E:H)(u7:Xd H)(b2:∀p:ℕ,p.Prime->p∣Nat.card H->p=2\/p=3)(j4:8∣Nat.card H)(f8:∀v:V,v^5=1)(e7:Function.Injective act)(hox:orderOf E=3)(a4:Nat.card (Subgroup.centralizer ({E}:Set H))≤9)(c6:∀v:V,act E v=v->v=1)(l9:∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2):False:=by
 classical
 letI:Fact (Qt 2):=⟨Z3⟩;letI:Fact (Qt 3):=⟨Z2⟩;letI:Fact (Qt 5):=⟨by decide⟩;have hx3:E^3=1:=hox▸Zu E
 have o0:¬2∣Nat.card V:=by intro h2;obtain⟨v,hv⟩:=exists_prime_orderOf_dvd_card' (G:=V) 2 h2;have h1:=Zr (f8 v);rw[hv] at h1;omega
 have r2:¬5∣Nat.card H:=λh5=>by
  rcases b2 5 (by decide) h5 with h|h<;>omega
 by_cases hO2:X1 H 2=⊥
 ·
  have u8:X1 H 5=⊥:=by
   by_contra hne
   have h5:=(X7 (G:=H) 5).card_eq_or_dvd.resolve_left
    (λh1=>hne (Zh _ h1))
   exact r2 (h5.trans (X1 H 5).card_subgroup_dvd_card)
  let P:=X1 H 3;haveI:P.Normal:=X5 3;have c2:IsPGroup 3 P:=X7 3
  have a9:Subgroup.centralizer (P:Set H)≤P:=by
   have r3:=Xp
    (λp hp hpd=>(b2 p hp hpd).elim Ql (λh=>Qn (Ql h))) hO2
   simpa[P,u8] using r3
  have n4:P≠⊥:=by
   intro hbot;have htop:Subgroup.centralizer (P:Set H)=⊤:=(by rw[hbot,Subgroup.centralizer_eq_top_iff_subset];simp);rw[htop,hbot] at a9;have h1:Nat.card H=1:=(by have f9:(⊤:Qo H)=⊥:=le_bot_iff.mp a9;rw[<-YY,f9];exact Subgroup.card_bot);have:=Qa Zl j4;omega
  let A:Qo H :=
   { carrier:={g|g∈P/\(∀p∈P,p*g=g*p)/\g^3=1}
     one_mem':=⟨P.one_mem,λ_ _=>by simp,ZZ 3⟩
     mul_mem':=λ{a b} ha hb=>⟨P.mul_mem ha.1 hb.1,
      λp hp=>by rw[<-ZA,ha.2.1 p hp,ZA,hb.2.1 p hp,<-ZA],
      by rw[(show Qs a b from hb.2.1 a ha.1).mul_pow,ha.2.2,hb.2.2,ZF]⟩
     inv_mem':=λ{a} ha=>⟨P.inv_mem ha.1,λp hp=>by
      calc p*a⁻¹=a⁻¹*(a*p)*a⁻¹:=by group
       _=a⁻¹*(p*a)*a⁻¹:=by rw[ha.2.1 p hp]
       _=a⁻¹*p:=by group,
      by rw[Q6,ha.2.2,inv_one]⟩ }
  haveI hAn:A.Normal:=⟨λa ha g=>⟨Qk ‹P.Normal› a ha.1 g,
   λp hp=>by
    have hp':g⁻¹*p*g∈P:=(by simpa[ZL] using Qk ‹P.Normal› p hp g⁻¹);have h1:=ha.2.1 (g⁻¹*p*g) hp'
    calc p*(g*a*g⁻¹)=g*((g⁻¹*p*g)*a)*g⁻¹:=by group
     _=g*(a*(g⁻¹*p*g))*g⁻¹:=by rw[h1]
     _=g*a*g⁻¹*p:=by group,
   by rw[conj_pow,ha.2.2,ZG,ZH]⟩⟩
  have a0:A≤P:=λ_ ha=>ha.1;have L:∀a∈A,∀b∈A,a*b=b*a:=λa ha b hb=>hb.2.1 a ha.1
  have r4:A≠⊥:=by
   haveI:Qr P:=P.nontrivial_iff_ne_bot.mpr n4;have o1:=c2.center_nontrivial
   have o2:3∣Nat.card (Subgroup.center P) :=
    (c2.to_subgroup (Subgroup.center P)).card_eq_or_dvd.resolve_left
     (λh1=>(ZY.mpr (Zm.mp h1).1) o1)
   obtain⟨z,hz⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center P) 3 o2;intro hbot
   have r5:z.1.1∈A:=⟨z.1.2,λp hp =>
    Zv Subtype.val (YU.mp z.2 ⟨p,hp⟩),
    by have:=Zv (λu:Subgroup.center P=>u.1.1) (hz▸Zu z);simpa using this⟩
   rw[hbot] at r5;have hz1:z=1:=YR (YR r5);rw[hz1,orderOf_one] at hz;omega
  have b0:∀g:H,let b:=E*g*E⁻¹*g⁻¹
   b∈A->Qs E b->Qs g b->b=1:=by
   intro g b c7 g4 o5;by_contra hb1;have hb3:b^3=1:=c7.2.2;have u9:b⁻¹=b^2:=ZS (by rw[<-ZE,hb3])
   have g3:g*E*g⁻¹=E*b^2:=by
    have h1:E*g*E⁻¹=b*g:=by dsimp[b];group
    have h2:g*E⁻¹*g⁻¹=E⁻¹*b:=by
     calc g*E⁻¹*g⁻¹=E⁻¹*(E*g*E⁻¹)*g⁻¹:=by group
      _=E⁻¹*(b*g)*g⁻¹:=by rw[h1]
      _=E⁻¹*b:=by group
    have h3:g*E*g⁻¹=b⁻¹*E:=(by have:=Zv Inv.inv h2;simpa[Q5,ZA] using this);rw[h3,u9,(g4.pow_right 2).eq]
   have r6:g^2*E*(g^2)⁻¹=E*b:=by
    have r7:g*b^2*g⁻¹=b^2:=Zs.mpr (o5.pow_right 2).eq
    calc g^2*E*(g^2)⁻¹=g*(g*E*g⁻¹)*g⁻¹:=by rw[ZC];group
     _=g*(E*b^2)*g⁻¹:=by rw[g3]
     _=(g*E*g⁻¹)*(g*b^2*g⁻¹):=by group
     _=(E*b^2)*b^2:=by rw[g3,r7]
     _=E*(b^3*b):=by rw[show b^2=b*b from ZC b,show b^3=b*b*b by rw[ZD,ZC]];group
     _=E*b:=by rw[hb3,ZF]
   have j5 (h0:H) (hconj:IsConj E h0):∀v:V,act h0 v=v->v=1:=by
    obtain⟨u,rfl⟩:=isConj_iff.mp hconj;intro v hv;have J (a c:H) (z:V):act (a*c) z=act a (act c z):=(by rw[Zw];rfl);have h1:act E (act u⁻¹ v)=act u⁻¹ v:=(by have:=Zv (act u⁻¹) hv;rw[<-J,show u⁻¹*(u*E*u⁻¹)=E*u⁻¹ by group,J] at this;exact this);have h2:=c6 _ h1;have h3:=Zv (act u) h2;rw[<-J,ZH,Zy,YT,Zy] at h3;exact h3
   exact YN act e7 f8 g4 hx3 hb3 hb1 c6
    (j5 (E*b) (isConj_iff.mpr ⟨g^2,r6⟩))
    (j5 (E*b^2) (isConj_iff.mpr ⟨g,g3⟩))
  have a7:A≤Subgroup.centralizer ({E}:Set H):=by
   let φ:A→*A :=
    { toFun:=λa=>⟨E*a.1*E⁻¹*a.1⁻¹,
       A.mul_mem (hAn.conj_mem a.1 a.2 E) (A.inv_mem a.2)⟩
      map_one':=YR (by simp)
      map_mul':=λa1 a2=>Subtype.ext (by
       have d4:=L (E*a2.1*E⁻¹) (hAn.conj_mem a2.1 a2.2 E) a1.1⁻¹ (A.inv_mem a1.2)
       change E*(a1.1*a2.1)*E⁻¹*(a1.1*a2.1)⁻¹ =
        (E*a1.1*E⁻¹*a1.1⁻¹)*(E*a2.1*E⁻¹*a2.1⁻¹)
       calc E*(a1.1*a2.1)*E⁻¹*(a1.1*a2.1)⁻¹=(E*a1.1*E⁻¹)*((E*a2.1*E⁻¹)*a2.1⁻¹)*a1.1⁻¹:=by group
        _=(E*a1.1*E⁻¹)*(E*a2.1*E⁻¹)*a1.1⁻¹*a2.1⁻¹:=by
         have h2:=L a2.1⁻¹ (A.inv_mem a2.2) a1.1⁻¹ (A.inv_mem a1.2)
         calc (E*a1.1*E⁻¹)*((E*a2.1*E⁻¹)*a2.1⁻¹)*a1.1⁻¹=(E*a1.1*E⁻¹)*(E*a2.1*E⁻¹)*(a2.1⁻¹*a1.1⁻¹):=by group
          _=(E*a1.1*E⁻¹)*(E*a2.1*E⁻¹)*(a1.1⁻¹*a2.1⁻¹):=by rw[h2]
          _=(E*a1.1*E⁻¹)*(E*a2.1*E⁻¹)*a1.1⁻¹*a2.1⁻¹:=by group
        _=(E*a1.1*E⁻¹)*((E*a2.1*E⁻¹)*a1.1⁻¹)*a2.1⁻¹:=by group
        _=(E*a1.1*E⁻¹)*(a1.1⁻¹*(E*a2.1*E⁻¹))*a2.1⁻¹:=by rw[d4]
        _=(E*a1.1*E⁻¹*a1.1⁻¹)*(E*a2.1*E⁻¹*a2.1⁻¹):=by group) }
   by_contra hnot
   have o3:φ.range≠⊥:=by
    intro hb;apply hnot;intro a ha;have h1:φ ⟨a,ha⟩=1:=by have:φ ⟨a,ha⟩∈φ.range:=⟨⟨a,ha⟩,rfl⟩;rwa[hb] at this
    exact YV.mpr
     ((Zs.mp (ZW.mp (Zv Subtype.val h1))).symm)
   let I:Qo H:=φ.range.map A.subtype;have r8:I≠⊥:=by intro hb;apply o3;rw[eq_bot_iff];intro a ha;have:a.1∈I:=⟨a,ha,rfl⟩;rw[hb] at this;exact YR this
   have v0:∀g∈I,E*g*E⁻¹∈I:=by
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩;refine⟨φ ⟨E*a.1*E⁻¹,hAn.conj_mem a.1 a.2 E⟩,⟨_,rfl⟩,?_⟩
    change E*(E*a.1*E⁻¹)*E⁻¹*(E*a.1*E⁻¹)⁻¹ =
     E*(E*a.1*E⁻¹*a.1⁻¹)*E⁻¹
    group
   let Q:=I⊔Subgroup.zpowers E
   have U:∀(k:ℤ) (u:H),u∈I->E^k*u*(E^k)⁻¹∈I:=by
    intro k u hu
    have r9:∀m:ℕ,∀w∈I,E^m*w*(E^m)⁻¹∈I:=λm=>by
     induction m with
     | zero=>intro w hw;simpa using hw
     | succ m ih =>
      intro w hw;have h1:=v0 _ (ih w hw);simpa[ZE,ZA] using h1
    let r:=(k % 3).toNat;have hr:E^k=E^r:=(by rw[<-ZP,Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))];exact zpow_eq_zpow_iff_modEq.mpr (by rw[hox];exact(Int.mod_modEq k 3).symm));rw[hr];exact r9 r u hu
   have b4:∀q∈Q,∃i∈I,∃z∈Subgroup.zpowers E,q=i*z:=by
    let S:Qo H :=
     { carrier:={h|∃i∈I,∃z∈Subgroup.zpowers E,h=i*z}
       one_mem':=⟨1,I.one_mem,1,Subgroup.one_mem _,by simp⟩
       mul_mem':=by
        rintro _ _ ⟨i1,hi1,z1,⟨k1,rfl⟩,rfl⟩ ⟨i2,hi2,z2,⟨k2,rfl⟩,rfl⟩
        exact⟨i1*(E^k1*i2*(E^k1)⁻¹),I.mul_mem hi1 (U k1 i2 hi2),
         E^(k1+k2),⟨k1+k2,rfl⟩,by rw[ZQ];group⟩
       inv_mem':=by
        rintro _ ⟨i,hi,z,⟨k,rfl⟩,rfl⟩;have h1:=U (-k) i⁻¹ (I.inv_mem hi);rw[zpow_neg,ZL] at h1
        exact⟨(E^k)⁻¹*i⁻¹*E^k,h1,E^(-k),⟨-k,rfl⟩,by rw[zpow_neg];group⟩ }
    have hle:Q≤S:=sup_le (λi hi=>⟨i,hi,1,Subgroup.one_mem _,by simp⟩)
     (λz hz=>⟨1,I.one_mem,z,hz,by simp⟩)
    exact λq hq=>hle hq
   have hI_normQ:(I.subgroupOf Q).Normal:=⟨λa ha g=>by
    obtain⟨i,hi,z,⟨k,rfl⟩,hgz⟩:=b4 g.1 g.2;change g.1*a.1*g.1⁻¹∈I;rw[hgz,show (i*E^k)*a.1*(i*E^k)⁻¹=i*(E^k*a.1*(E^k)⁻¹)*i⁻¹ by group]
    exact I.mul_mem (I.mul_mem hi (U k a.1 ha)) (I.inv_mem hi)⟩
   have o4:IsPGroup 3 Q:=by
    have j6:∀u∈I,u∈P:=λu ⟨a,_,ha⟩=>ha▸a0 a.2
    let s0:I.subgroupOf Q→*P :=
     { toFun:=λu=>⟨u.1.1,j6 u.1.1 u.2⟩
       map_one':=rfl
       map_mul':=λ_ _=>rfl }
    have v1:IsPGroup 3 (I.subgroupOf Q) :=
     c2.of_injective s0 (λa b h=>YR (YR
      (show a.1.1=b.1.1 from Zv (λu:P=>u.1) h)))
    let f:Subgroup.zpowers E→*Q⧸I.subgroupOf Q :=
     (QuotientGroup.mk' (I.subgroupOf Q)).comp (Subgroup.inclusion le_sup_right)
    have hsurj:Function.Surjective f:=by
     intro y;obtain⟨q,rfl⟩:=YQ (I.subgroupOf Q) y;obtain⟨i,hi,z,⟨k,rfl⟩,hqz⟩:=b4 q.1 q.2;refine⟨⟨E^k,⟨k,rfl⟩⟩,?_⟩
     change QuotientGroup.mk' (I.subgroupOf Q) ⟨E^k,Qh ⟨k,rfl⟩⟩ =
      QuotientGroup.mk' (I.subgroupOf Q) q
     apply eq_of_inv_mul_eq_one;rw[<-Zx,<-Zw];apply(YP _).mpr;change(E^k)⁻¹*q.1∈I;rw[hqz,show (E^k)⁻¹*(i*E^k)=E^(-k)*i*(E^(-k))⁻¹ by rw[zpow_neg,ZL,ZA]];exact U (-k) i hi
    have v2:Nat.card (Q⧸I.subgroupOf Q)∣3:=by
     have h1:=f.ker.card_mul_index
     rw[Zk,Z8.mpr hsurj,YY,
      Z4,hox] at h1
     exact⟨Nat.card f.ker,by rw[ZB,h1]⟩
    obtain⟨a,ha⟩:=v1.exists_card_eq;have m0:Nat.card Q∣3^(a+1):=(by rw[YW (I.subgroupOf Q),ha,ZD,ZB];exact Nat.mul_dvd_mul_left _ v2);obtain⟨b,_,hb⟩:=(Q8 Z2).mp m0;exact IsPGroup.of_card hb
   have m1:I.subgroupOf Q≠⊥:=(by intro hb;apply r8;rw[eq_bot_iff];intro i hi;have:(⟨i,Qg hi⟩:Q)∈I.subgroupOf Q:=hi;rw[hb] at this;exact Zv Subtype.val this);have b1:=Xg o4 (I.subgroupOf Q) m1
   have:Qr (I.subgroupOf Q⊓Subgroup.center Q:Qo Q) :=
    (I.subgroupOf Q⊓Subgroup.center Q).nontrivial_iff_ne_bot.mpr b1
   obtain⟨bQ,n3⟩:=exists_ne (1:(I.subgroupOf Q⊓Subgroup.center Q:Qo Q));have v3:bQ.1.1∈I:=bQ.2.1;obtain⟨w,⟨u,r0⟩,hbu⟩:=v3;have c3:E*u.1*E⁻¹*u.1⁻¹=bQ.1.1:=(by have:=Zv Subtype.val r0;exact this.trans hbu);have c7:bQ.1.1∈A:=hbu▸w.2
   have g4:Qs E bQ.1.1:=Zv Subtype.val
    (YU.mp bQ.2.2 ⟨E,Qh (Zf E)⟩)
   have v4:Qs u.1 bQ.1.1:=L u.1 u.2 bQ.1.1 c7;have hb1:=b0 u.1 (c3.symm▸c7) (c3.symm▸g4) (c3.symm▸v4);exact n3 (YR (YR (c3.symm.trans hb1)))
  have j7:Nat.card A=3\/Nat.card A=9:=by
   have j8:IsPGroup 3 A:=c2.of_injective (Subgroup.inclusion a0) (Subgroup.inclusion_injective a0);obtain⟨k,hk⟩:=j8.exists_card_eq;have s1:3^k≤9:=hk▸(Zj a7).trans a4;have s4:1<3^k:=hk▸A.one_lt_card_iff_ne_bot.mpr r4
   have s6:k<3:=by
    by_contra! h3
    have:27≤3^k:=le_trans (by decide:27≤3^3) (Nat.pow_le_pow_right (by decide) h3);omega
   interval_cases k
   . omega
   . exact Ql (by simpa using hk)
   . exact Qn (by simpa using hk)
  rcases j7 with j8|e6
  ·
   have b5:∀g∈P,E*g*E⁻¹*g⁻¹∈A->E*g=g*E:=by
    intro g hg c7
    have g4:Qs E (E*g*E⁻¹*g⁻¹) :=
     (YV.mp (a7 c7)).symm
    have o5:Qs g (E*g*E⁻¹*g⁻¹):=c7.2.1 g hg;exact Zs.mp (ZW.mp (b0 g c7 g4 o5))
   by_cases hxA:E∈A
   ·
    have m2:P≤Subgroup.centralizer ({E}:Set H):=λp hp =>
     YV.mpr (hxA.2.1 p hp)
    have hPcard:Nat.card P=3\/Nat.card P=9:=by
     obtain⟨k,hk⟩:=c2.exists_card_eq;have s1:3^k≤9:=hk▸(Zj m2).trans a4;have s4:1<3^k:=hk▸P.one_lt_card_iff_ne_bot.mpr n4
     have s6:k<3:=by
      by_contra! h3
      have:27≤3^k:=le_trans (by decide:27≤3^3) (Nat.pow_le_pow_right (by decide) h3);omega
     interval_cases k
     . omega
     . exact Ql (by simpa using hk)
     . exact Qn (by simpa using hk)
    have o6:IsCyclic P:=by
     rcases hPcard with h3|h9
     . exact isCyclic_of_prime_card h3
     . by_contra hnc
       have m3:∀u v:P,u*v=v*u:=by
        haveI:Qr P:=Zd.mp (by omega);have o1:=c2.center_nontrivial
        have o2:3∣Nat.card (Subgroup.center P) :=
         (c2.to_subgroup (Subgroup.center P)).card_eq_or_dvd.resolve_left
          (λh1=>(ZY.mpr (Zm.mp h1).1) o1)
        have m4:Nat.card (P⧸Subgroup.center P)≤3:=by
         have h1:=YW (Subgroup.center P);rw[h9] at h1;have j9:=Qa Zl o2
         by_contra! hgt
         have:=Nat.mul_le_mul hgt j9;omega
        have hQZ_cyc:IsCyclic (P⧸Subgroup.center P):=by
         have hd:Nat.card (P⧸Subgroup.center P)∣9:=h9▸(Subgroup.center P).card_quotient_dvd_card;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd;interval_cases k
         . have:Subsingleton (P⧸Subgroup.center P):=(Zm.mp (by simpa using hk)).1
           exact⟨1,λy=>⟨0,Subsingleton.elim _ _⟩⟩
         . exact isCyclic_of_prime_card (by simpa using hk)
         . rw[hk] at m4;omega
        obtain⟨g0,u0⟩:=IsCyclic.exists_generator (α:=P⧸Subgroup.center P);obtain⟨x0,u3⟩:=YQ (Subgroup.center P) g0;intro u v;obtain⟨iu,o7⟩:=u0 (QuotientGroup.mk' (Subgroup.center P) u);obtain⟨iv,o8⟩:=u0 (QuotientGroup.mk' (Subgroup.center P) v);have o7':g0^iu=QuotientGroup.mk' (Subgroup.center P) u:=o7;have o8':g0^iv=QuotientGroup.mk' (Subgroup.center P) v:=o8
        have s7:(x0^iu)⁻¹*u∈Subgroup.center P:=(YP _).mp (by
         change QuotientGroup.mk' (Subgroup.center P) ((x0^iu)⁻¹*u)=1
         rw[Zw,Zx,map_zpow,u3,o7',ZI])
        have v5:(x0^iv)⁻¹*v∈Subgroup.center P:=(YP _).mp (by
         change QuotientGroup.mk' (Subgroup.center P) ((x0^iv)⁻¹*v)=1
         rw[Zw,Zx,map_zpow,u3,o8',ZI])
        let zu:=(x0^iu)⁻¹*u;let zv:=(x0^iv)⁻¹*v;have hu:u=x0^iu*zu:=(by dsimp[zu];group);have hv:v=x0^iv*zv:=(by dsimp[zv];group);rw[hu,hv];have h1:x0^iu*x0^iv=x0^iv*x0^iu:=(by rw[<-ZQ,<-ZQ,add_comm]);have h2:=YU.mp s7 (x0^iv);have h3:=YU.mp v5 (x0^iu);have h4:=YU.mp s7 zv
        calc x0^iu*zu*(x0^iv*zv)=x0^iu*(zu*x0^iv)*zv:=by group
         _=x0^iu*(x0^iv*zu)*zv:=by rw[h2.symm]
         _=(x0^iu*x0^iv)*(zu*zv):=by group
         _=(x0^iv*x0^iu)*(zv*zu):=by rw[h1,h4.symm]
         _=x0^iv*(x0^iu*zv)*zu:=by group
         _=x0^iv*(zv*x0^iu)*zu:=by rw[h3]
         _=x0^iv*zv*(x0^iu*zu):=by group
       have m5:∀u:P,u^3=1:=by
        intro u;have hd:=h9▸ZX u;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd;interval_cases k
        . have o9:u=1:=Zt.mp (by simpa using hk)
          rw[o9,ZZ]
        . exact(by simpa using hk)▸Zu u
        . exfalso;apply hnc
          refine⟨u,λv=>?_⟩
          have htop:Subgroup.zpowers u=⊤:=Zi _ (by
           rw[Z4,hk,h9];rfl)
          exact(htop.symm▸YX v:v∈Subgroup.zpowers u)
       have p0:P≤A:=λp hp=>⟨hp,λq hq=>Zv Subtype.val (m3 ⟨q,hq⟩ ⟨p,hp⟩),
        by simpa using Zv Subtype.val (m5 ⟨p,hp⟩)⟩
       have:=Zj p0;rw[h9,j8] at this;omega
    let ψ:H→*Qp P :=
     { toFun:=λg=>MulAut.conjNormal (H:=P) g
       map_one':=Zy _
       map_mul':=λg1 g2=>Zw _ g1 g2 }
    have hker:ψ.ker≤P:=(by intro g hg;apply a9;rw[Z9];intro p hp;have h1:=Zv Subtype.val (show ψ g ⟨p,hp⟩=⟨p,hp⟩ by rw[Z7.mp hg];rfl);exact(Zs.mp h1).symm);have a3:Nat.card H∣Nat.card P*Nat.card (Qp P):=(by have h1:=ψ.ker.card_mul_index;rw[Zk] at h1;rw[<-h1];exact Nat.mul_dvd_mul (Zg hker) ψ.range.card_subgroup_dvd_card);rw[IsCyclic.card_mulAut] at a3;rcases hPcard with h3|h9
    . rw[h3] at a3;exact(by decide:¬8∣3*Nat.totient 3) (j4.trans a3)
    . rw[h9] at a3;exact(by decide:¬8∣9*Nat.totient 9) (j4.trans a3)
   ·
    have g5:Nat.card (A⊔Subgroup.zpowers E:Qo H)=9:=by
     have b1:A⊓Subgroup.zpowers E=⊥:=by
      apply eq_bot_iff.mpr;intro g ⟨l8,g3⟩;have hd:orderOf g∣3:=(by have:=ZX (⟨g,g3⟩:Subgroup.zpowers E);rwa[Ze,Z4,hox] at this);rcases(Q7 Z2).mp hd with h1|h3
      . exact Zt.mp h1
      . exfalso;apply hxA
        have hge:Subgroup.zpowers g=Subgroup.zpowers E :=
         YZ (Za.mpr g3)
          (by rw[Z4,Z4,h3,hox])
        have p1:E∈Subgroup.zpowers g:=hge.symm▸Zf E;exact Za.mpr l8 p1
     have hmul:Nat.card (A⊔Subgroup.zpowers E:Qo H) *
      Nat.card (A⊓Subgroup.zpowers E:Qo H) =
      Nat.card A*Nat.card (Subgroup.zpowers E) :=
      Ya A (Subgroup.zpowers E)
     rw[b1,Subgroup.card_bot,ZG,j8,Z4,hox] at hmul;exact hmul
    have e8:Subgroup.centralizer ({E}:Set H)=A⊔Subgroup.zpowers E :=
     (YZ
      (sup_le a7 (Za.mpr (YV.mpr rfl)))
      (a4.trans g5.ge)).symm
    by_cases hxP:E∈P
    ·
     let PA:=P⧸A.subgroupOf P;haveI:(A.subgroupOf P).Normal:=Subgroup.normal_subgroupOf;let qA:=QuotientGroup.mk' (A.subgroupOf P);have hPA_nt:Qr PA:=(by refine⟨qA ⟨E,hxP⟩,1,λh1=>hxA ((YP (⟨E,hxP⟩:P)).mp h1)⟩);have s8:IsPGroup 3 PA:=c2.to_quotient (A.subgroupOf P);have hZPA:=s8.center_nontrivial;obtain⟨zA,n9⟩:=exists_ne (1:Subgroup.center PA);obtain⟨g,hg⟩:=YQ (A.subgroupOf P) zA.1;have c8:g.1∉A:=λhA=>n9 (YR (hg▸(YP g).mpr hA))
     have m6:∀p:P,g.1*p.1*g.1⁻¹*p.1⁻¹∈A:=λp=>by
      have hc':qA g*qA p=qA p*qA g:=(by rw[hg];exact(YU.mp zA.2 (qA p)).symm);have h1:qA (g*p*g⁻¹*p⁻¹)=1:=(by rw[Zw,Zw,Zw,Zx,Zx,hc'];group);exact(YP (g*p*g⁻¹*p⁻¹)).mp h1
     have k0:E*g.1*E⁻¹*g.1⁻¹∈A:=by
      have h1:=m6 ⟨E,hxP⟩;have hinv:=A.inv_mem h1;have heq:(g.1*E*g.1⁻¹*E⁻¹)⁻¹=E*g.1*E⁻¹*g.1⁻¹:=(by group);rwa[heq] at hinv
     have c9:g.1∈Subgroup.centralizer ({E}:Set H) :=
      YV.mpr (b5 g.1 g.2 k0).symm
     rw[e8] at c9;obtain⟨a,ha,z,hz,f7⟩:=Xc A (Subgroup.zpowers E) c9;obtain⟨k,rfl⟩:=hz
     have d5:qA ⟨E,hxP⟩∈Subgroup.center PA:=by
      have n5:qA g=qA (⟨E,hxP⟩^k):=(by apply eq_of_inv_mul_eq_one;rw[<-Zx,<-Zw];apply(YP (g⁻¹*(⟨E,hxP⟩:P)^k)).mpr;change g.1⁻¹*E^k∈A;rw[f7,show (a*E^k)⁻¹*E^k=(E^k)⁻¹*a⁻¹*((E^k)⁻¹)⁻¹ by group];exact hAn.conj_mem a⁻¹ (A.inv_mem ha) _);have e9:qA ⟨E,hxP⟩^k≠1:=(by rw[<-map_zpow,<-n5,hg];exact λh0=>n9 (YR h0));have d6:qA ⟨E,hxP⟩^k∈Subgroup.center PA:=(by rw[<-map_zpow,<-n5,hg];exact zA.2);let r:=(k % 3).toNat;have hr:(⟨E,hxP⟩:P)^k=(⟨E,hxP⟩:P)^r:=(by rw[<-ZP,Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))];exact zpow_eq_zpow_iff_modEq.mpr (by rw[Ze,hox];exact(Int.mod_modEq k 3).symm));rw[<-map_zpow,hr,Zz] at d6 e9;have hrlt:r<3:=(by dsimp[r];omega);interval_cases r
      . exfalso;exact e9 (Q1 _)
      . simpa using d6
      . have h4:=Subgroup.pow_mem (Subgroup.center PA) d6 2
        rw[<-ZO,show 2*2=3+1 by rfl,ZM,<-Zz,
         show (⟨E,hxP⟩:P)^3=1 from YR hx3,Zy,ZF,ZN] at h4
        exact h4
     have k3:E∈A:=⟨hxP,λp hp=>by
      let xP:P:=⟨E,hxP⟩;let pP:P:=⟨p,hp⟩
      have h1:qA xP*qA pP=qA pP*qA xP :=
       (YU.mp d5 (qA pP)).symm
      have h2:E*p*E⁻¹*p⁻¹∈A:=(YP (xP*pP*xP⁻¹*pP⁻¹)).mp (by
       change qA (xP*pP*xP⁻¹*pP⁻¹)=1
       rw[Zw,Zw,Zw,Zx,Zx,h1];group)
      exact(b5 p hp h2).symm,hx3⟩
     exact hxA k3
    ·
     have p4:P=A:=by
      by_contra hne;let Q:=P⊔Subgroup.zpowers E
      have o4:IsPGroup 3 Q:=by
       have v6:IsPGroup 3 (Subgroup.zpowers E) :=
        IsPGroup.of_card (n:=1) (by rw[Z4,hox,ZN])
       exact XK c2 v6
      haveI:(A.subgroupOf Q).Normal:=Subgroup.normal_subgroupOf;let qA:=QuotientGroup.mk' (A.subgroupOf Q);let PQ:Qo (Q⧸A.subgroupOf Q):=(P.subgroupOf Q).map qA;haveI:PQ.Normal:=Subgroup.Normal.map Subgroup.normal_subgroupOf qA (YQ _);have p6:PQ≠⊥:=(by intro hb;apply hne;apply Qf _ a0;intro p hp;have:qA ⟨p,Qg hp⟩∈PQ:=⟨⟨p,Qg hp⟩,hp,rfl⟩;rw[hb] at this;exact(YP (⟨p,Qg hp⟩:Q)).mp this);have b1:=Xg (o4.to_quotient (A.subgroupOf Q)) PQ p6
      have:Qr (PQ⊓Subgroup.center (Q⧸A.subgroupOf Q):Qo (Q⧸A.subgroupOf Q)) :=
       (PQ⊓Subgroup.center (Q⧸A.subgroupOf Q)).nontrivial_iff_ne_bot.mpr b1
      obtain⟨z,hz1⟩:=exists_ne (1:(PQ⊓Subgroup.center (Q⧸A.subgroupOf Q):Qo (Q⧸A.subgroupOf Q)));obtain⟨g,hgP,hgz⟩:=z.2.1;have c8:g.1∉A:=λhA=>hz1 (YR (hgz▸(YP g).mpr hA))
      have k0:E*g.1*E⁻¹*g.1⁻¹∈A:=by
       let xQ:Q:=⟨E,Qh (Zf E)⟩;have h1:=YU.mp z.2.2 (qA xQ);rw[<-hgz] at h1
       exact(YP (xQ*g*xQ⁻¹*g⁻¹)).mp (by
        change qA (xQ*g*xQ⁻¹*g⁻¹)=1
        rw[Zw,Zw,Zw,Zx,Zx,h1];group)
      have c9:g.1∈Subgroup.centralizer ({E}:Set H) :=
       YV.mpr (b5 g.1 hgP k0).symm
      rw[e8] at c9;obtain⟨a,ha,z0,w9,f7⟩:=Xc A (Subgroup.zpowers E) c9
      have f0:z0∈P:=by
       have:z0=a⁻¹*g.1:=(by rw[f7];group);rw[this];exact P.mul_mem (P.inv_mem (a0 ha)) hgP
      have b6:z0≠1:=λh1=>c8 (by rw[f7,h1,ZG];exact ha);obtain⟨k,rfl⟩:=w9;let r:=(k % 3).toNat;have hr:E^k=E^r:=(by rw[<-ZP,Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))];exact zpow_eq_zpow_iff_modEq.mpr (by rw[hox];exact(Int.mod_modEq k 3).symm));change E^k∈P at f0;change E^k≠1 at b6;rw[hr] at f0 b6;have hrlt:r<3:=(by dsimp[r];omega);interval_cases r
      . exact b6 (Q1 E)
      . exact hxP (by simpa using f0)
      . have:E∈P:=by
         have h4:=P.pow_mem f0 2;rw[<-ZO,show 2*2=3+1 by rfl,ZM,hx3,ZF,ZN] at h4;exact h4
        exact hxP this
     have d0:Nat.card P=3:=p4▸j8;have o6:IsCyclic P:=isCyclic_of_prime_card d0
     let ψ:H→*Qp P :=
      { toFun:=λg=>MulAut.conjNormal (H:=P) g
        map_one':=Zy _
        map_mul':=λg1 g2=>Zw _ g1 g2 }
     have hker:ψ.ker≤P:=λg hg=>a9 (Z9.mpr λp hp=>by
      have h1:=Zv Subtype.val (show ψ g ⟨p,hp⟩=⟨p,hp⟩ by rw[Z7.mp hg];rfl)
      exact(Zs.mp h1).symm)
     have a3:Nat.card H∣3*Nat.totient 3:=(by have h1:=ψ.ker.card_mul_index;rw[Zk] at h1;rw[<-h1,<-d0,<-IsCyclic.card_mulAut (G:=P)];exact Nat.mul_dvd_mul (Zg hker) ψ.range.card_subgroup_dvd_card);exact(by decide:¬8∣3*Nat.totient 3) (j4.trans a3)
  ·
   have c0:A=Subgroup.centralizer ({E}:Set H) :=
    YZ a7 (a4.trans e6.ge)
   have hxA:E∈A:=c0.symm▸YV.mpr rfl
   have k4:P≤A:=λp hp =>
    c0.symm▸YV.mpr (hxA.2.1 p hp)
   have k5:P=A:=Qf k4 a0;have g6:Subgroup.centralizer (A:Set H)≤A:=k5▸a9
   have p7:∃y∈A,y∉Subgroup.zpowers E:=by
    by_contra! hall
    have:=Zj (show A≤Subgroup.zpowers E from hall);rw[e6,Z4,hox] at this;omega
   obtain⟨y,l7,r1⟩:=p7;have k6:y^3=1:=l7.2.2;have hxy:Qs E y:=L E hxA y l7
   have k7:∃g∈A,g≠1/\∃w:V,w≠1/\act g w=w:=by
    obtain⟨v,x1⟩:=exists_ne (1:V);have J (a b:H) (z:V):act (a*b) z=act a (act b z):=(by rw[Zw];rfl);let f (g:H):V:=v*act g v*act (g^2) v
    have hfx:f E=1:=by
     apply c6;dsimp[f]
     simp only[Zw,<-J,show E*E=E^2 from (ZC E).symm,
      show E*E^2=E^3 from (ZE E 2).symm,hx3,Zy,YT]
     ac_rfl
    have g7:(v*act y v*act (y^2) v) *
     (act E v*act (E*y) v*act (E*y^2) v) *
     (act (E^2) v*act (E^2*y) v*act (E^2*y^2) v)=1:=by
     let u:=v*act y v*act (y^2) v
     have hu:u*act E u*act (E^2) u=1:=by
      apply c6
      simp only[Zw,<-J,show E*E=E^2 from (ZC E).symm,
       show E*E^2=E^3 from (ZE E 2).symm,hx3,Zy,YT]
      ac_rfl
     dsimp[u] at hu
     rw[Zw (act E),Zw (act E),Zw (act (E^2)),Zw (act (E^2)),
      <-J,<-J,<-J,<-J] at hu
     exact hu
    have hprod:f E*f y*f (E*y)*f (E*y^2)=v^3:=by
     have s9:(E*y)^2=E^2*y^2:=hxy.mul_pow 2;have m7:(E*y^2)^2=E^2*y:=(by rw[(hxy.pow_right 2).mul_pow,<-ZO,show 2*2=3+1 by rfl,ZM,k6,ZF,ZN]);dsimp[f];rw[s9,m7]
     calc (v*act E v*act (E^2) v)*(v*act y v*act (y^2) v)*(v*act (E*y) v*act (E^2*y^2) v)*(v*act (E*y^2) v*act (E^2*y) v)=(v*v*v)*((v*act y v*act (y^2) v)*(act E v*act (E*y) v*act (E*y^2) v)*(act (E^2) v*act (E^2*y) v*act (E^2*y^2) v)):=by ac_rfl
      _=v^3:=by rw[g7,ZG,ZD,ZC]
    rw[hfx,ZF] at hprod;have k8:v^3≠1:=by intro h3;have hd:=Qe (Zr h3) (Zr (f8 v));exact x1 (Zt.mp (Q9.mp hd))
    have b7 (g:H) (hg3:g^3=1):act g (f g)=f g:=by
     dsimp[f]
     simp only[Zw,<-J,show g*g=g^2 from (ZC g).symm,
      show g*g^2=g^3 from (ZE g 2).symm,hg3,Zy,YT]
     ac_rfl
    by_cases h1:f y≠1
    . exact⟨y,l7,λh0=>r1 (h0▸Subgroup.one_mem _),f y,h1,b7 y k6⟩
    by_cases h2:f (E*y)≠1
    . refine⟨E*y,A.mul_mem hxA l7,λh0=>r1 ?_,f (E*y),h2,
       b7 (E*y) (by rw[hxy.mul_pow,hx3,k6,ZF])⟩
      have:y=E⁻¹:=ZU h0;rw[this];exact Subgroup.inv_mem _ (Zf E)
    . have h3:f (E*y^2)≠1:=by
       intro h3;push_neg at h1 h2;rw[h1,h2,h3,ZF,ZF] at hprod;exact k8 hprod.symm
      refine⟨E*y^2,A.mul_mem hxA (A.pow_mem l7 2),λh0=>r1 ?_,f (E*y^2),h3,
       b7 (E*y^2) (by rw[(hxy.pow_right 2).mul_pow,hx3,<-ZO,ZB 2 3,ZO,k6,ZZ,ZF])⟩
      have p8:y=E:=by
       have h4:y^2=E⁻¹:=ZU h0;have h5:y=(y^2)^2:=(by rw[<-ZO,show 2*2=3+1 by rfl,ZM,k6,ZF,ZN]);rw[h5,h4,Q6];apply ZT;rw[<-ZE,hx3]
      rw[p8];exact Zf E
   obtain⟨g,l8,hg1,w,hw1,hgw⟩:=k7;have hg3:g^3=1:=l8.2.2
   have p9:orderOf g=3:=((Q7 Z2).mp (Zr hg3)).resolve_left
    (λh1=>hg1 (Zt.mp h1))
   obtain⟨c,⟨k,hck⟩,hcw⟩:=l9 w hw1;let K:=Subgroup.zpowers g;have X:K≤A:=Za.mpr l8
   let a8:Qo A :=
    { carrier:={a|act a.1 w=w}
      one_mem':=by simp
      mul_mem':=λ{a b} ha hb=>by change act (a.1*b.1) w=w;rw[Zw,YS,hb,ha]
      inv_mem':=λ{a} ha=>by
       change act a.1⁻¹ w=w;have:=Zv (act a.1⁻¹) ha
       simpa[<-YS,<-Zw] using this.symm }
   have a5:∀a∈A,act a w=w<->a∈K:=by
    have k9:K.subgroupOf A≤a8:=λa ha=>by
     obtain⟨i,hi⟩:=ha;have v7:g^i=a.1:=hi;change act a.1 w=w;rw[<-v7,map_zpow]
     have:∀j:ℤ,((act g)^j) w=w:=λj=>by
      have h1:act g w=w:=hgw;have hi1:(act g)⁻¹ w=w:=by have h2:=Zv (act g).symm h1;rw[MulEquiv.symm_apply_apply] at h2;exact h2.symm
      induction j using Int.induction_on with
      | zero=>rw[zpow_zero];rfl
      | succ n ih=>rw[ZQ,ZR,YS,h1,ih]
      | pred n ih=>rw[zpow_sub,ZR,YS,hi1,ih]
     exact this i
    have hStab_lt:Nat.card a8<9:=by
     by_contra! hge
     have htop:a8=⊤:=Zi _
      (Qf (e6▸Qa (by decide:0<9) (e6▸a8.card_subgroup_dvd_card)) (e6▸hge))
     have:(⟨E,hxA⟩:A)∈a8:=htop.symm▸YX _;exact hw1 (c6 w this)
    have d1:Nat.card (K.subgroupOf A)=3:=by
     rw[<-show Nat.card K=3 by rw[Z4,p9]];apply Qc
     exact
      { toFun:=λa=>⟨a.1.1,a.2⟩
        invFun:=λa=>⟨⟨a.1,X a.2⟩,a.2⟩
        left_inv:=λ_=>rfl
        right_inv:=λ_=>rfl }
    have m8:Nat.card a8=3:=(by have hd:Nat.card a8∣9:=e6▸a8.card_subgroup_dvd_card;obtain⟨m,_,hm⟩:=(Q8 Nat.prime_three (m:=2)).mp hd;have j9:=d1▸Zj k9;interval_cases m<;>omega);have heq:K.subgroupOf A=a8:=YZ k9 (m8.trans_le d1.ge);intro a ha;change(⟨a,ha⟩:A)∈a8<->(⟨a,ha⟩:A)∈K.subgroupOf A;rw[heq]
   have l0:c*g*c⁻¹∈K:=by
    have q0:c*g*c⁻¹∈A:=hAn.conj_mem g l8 c;rw[<-a5 _ q0];have J (a b:H) (z:V):act (a*b) z=act a (act b z):=by rw[Zw];rfl
    have h1:(act (c*g*c⁻¹) w)^2=w^2:=by
     calc (act (c*g*c⁻¹) w)^2=act (c*g*c⁻¹) (w^2):=(Zz _ _ 2).symm
      _=act (c*g*c⁻¹) (act c w):=by rw[hcw]
      _=act c (act g w):=by rw[<-J,show c*g*c⁻¹*c=c*g by group,J]
      _=w^2:=by rw[hgw,hcw]
    have h2:=Zv (λu:V=>u^3) h1
    rw[<-ZO,<-ZO,show 2*3=5+1 by rfl,ZM,ZM,
     f8 _,f8 _,ZF,ZF,ZN,ZN] at h2
    exact h2
   have d7:c^2*g*(c^2)⁻¹=g:=by
    obtain⟨i,hi⟩:=l0;change g^i=c*g*c⁻¹ at hi;let r:=(i % 3).toNat;have hr:g^i=g^r:=(by rw[<-ZP,Int.toNat_of_nonneg (Int.emod_nonneg i (by decide))];exact zpow_eq_zpow_iff_modEq.mpr (by rw[p9];exact(Int.mod_modEq i 3).symm));rw[hr] at hi;have hrlt:r<3:=(by dsimp[r];omega);interval_cases r
    . exfalso;simp only[Q1] at hi
      have:g=1:=by calc g=c⁻¹*(c*g*c⁻¹)*c:=by group
       _=1:=by rw[<-hi];group
      exact hg1 this
    . simp only[ZN] at hi
      rw[ZC];calc c*c*g*(c*c)⁻¹=c*(c*g*c⁻¹)*c⁻¹:=by group
       _=c*g*c⁻¹:=by conv_lhs=>rw[<-hi]
       _=g:=hi.symm
    . rw[ZC];calc c*c*g*(c*c)⁻¹=c*(c*g*c⁻¹)*c⁻¹:=by group
       _=c*g^2*c⁻¹:=by conv_lhs=>rw[<-hi]
       _=(c*g*c⁻¹)^2:=by rw[conj_pow]
       _=(g^2)^2:=by rw[<-hi]
       _=g:=by rw[<-ZO,show 2*2=3+1 by rfl,ZM,hg3,ZF,ZN]
   have f1:A=K⊔Subgroup.zpowers E:=by
    have hxK:E∉K:=λhK=>hw1 (c6 w ((a5 E hxA).mpr hK))
    have b1:K⊓Subgroup.zpowers E=⊥:=by
     apply eq_bot_iff.mpr;intro u ⟨b3,hux⟩;have hd:orderOf u∣3:=(by have:=ZX (⟨u,hux⟩:Subgroup.zpowers E);rwa[Ze,Z4,hox] at this);rcases(Q7 Z2).mp hd with h1|h3
     . exact Zt.mp h1
     . exfalso;apply hxK
       have hge:Subgroup.zpowers u=Subgroup.zpowers E :=
        YZ (Za.mpr hux)
         (by rw[Z4,Z4,h3,hox])
       exact Za.mpr b3 (hge.symm▸Zf E)
    let l1:K × Subgroup.zpowers E->(K⊔Subgroup.zpowers E:Qo H) :=
     λp=>⟨p.1.1*p.2.1,Subgroup.mul_mem _ (Qg p.1.2) (Qh p.2.2)⟩
    have hinj:Function.Injective l1:=by
     rintro⟨k1,z1⟩ ⟨k2,z2⟩ he;have d2:k1.1*z1.1=k2.1*z2.1:=Zv Subtype.val he
     have hmem:k2.1⁻¹*k1.1∈K⊓Subgroup.zpowers E :=
      ⟨K.mul_mem (K.inv_mem k2.2) k1.2,by
       have:k2.1⁻¹*k1.1=z2.1*z1.1⁻¹:=by
        calc k2.1⁻¹*k1.1=k2.1⁻¹*(k1.1*z1.1)*z1.1⁻¹:=by group
         _=k2.1⁻¹*(k2.1*z2.1)*z1.1⁻¹:=by rw[d2]
         _=z2.1*z1.1⁻¹:=by group
       rw[this];exact(Subgroup.zpowers E).mul_mem z2.2 ((Subgroup.zpowers E).inv_mem z1.2)⟩
     rw[b1] at hmem;have hk:k1=k2:=YR (inv_mul_eq_one.mp hmem).symm;subst hk;exact Prod.ext rfl (YR (mul_left_cancel d2))
    have n6:9≤Nat.card (K⊔Subgroup.zpowers E:Qo H):=by have:=Z6 l1 hinj;rwa[Qd,Z4,p9,Z4,hox] at this
    exact(YZ (sup_le X (Za.mpr hxA))
     (e6.trans_le n6)).symm
   have q1:∃u∈K,c^2*E*(c^2)⁻¹=E*u:=by
    have n7:c*E*c⁻¹∈A:=hAn.conj_mem E hxA c;rw[f1] at n7
    have d3:∃u∈K,∃i:ℤ,c*E*c⁻¹=u*E^i:=by
     let S:Qo H :=
      { carrier:={h|∃u∈K,∃i:ℤ,h=u*E^i}
        one_mem':=⟨1,K.one_mem,0,by simp⟩
        mul_mem':=by
         rintro _ _ ⟨u1,o9,i1,rfl⟩ ⟨u2,hu2,i2,rfl⟩;have d4:Qs (E^i1) u2:=(show Qs E u2 from L E hxA u2 (X hu2)).zpow_left i1;refine⟨u1*u2,K.mul_mem o9 hu2,i1+i2,?_⟩
         rw[ZQ];calc u1*E^i1*(u2*E^i2)=u1*(E^i1*u2)*E^i2:=by group
          _=u1*(u2*E^i1)*E^i2:=by rw[d4.eq]
          _=u1*u2*(E^i1*E^i2):=by group
        inv_mem':=by
         rintro _ ⟨u,hu,i,rfl⟩;have d4:Qs (E^(-i)) u⁻¹:=((show Qs E u from L E hxA u (X hu)).zpow_left (-i)).inv_right;refine⟨u⁻¹,K.inv_mem hu,-i,?_⟩
         rw[Q5,<-zpow_neg,d4.eq] }
     have hle:K⊔Subgroup.zpowers E≤S:=sup_le (λu hu=>⟨u,hu,0,by simp⟩)
      (λx ⟨i,hi⟩=>⟨1,K.one_mem,i,by simpa using hi.symm⟩)
     exact hle n7
    obtain⟨u,b3,i,Y⟩:=d3;let r:=(i % 3).toNat;have hr:E^i=E^r:=(by rw[<-ZP,Int.toNat_of_nonneg (Int.emod_nonneg i (by decide))];exact zpow_eq_zpow_iff_modEq.mpr (by rw[hox];exact(Int.mod_modEq i 3).symm));rw[hr] at Y;have f4:c*u*c⁻¹∈K:=(by obtain⟨j,hj⟩:=b3;change g^j=u at hj;rw[<-hj,<-conj_zpow];exact K.zpow_mem l0 j);have hrlt:r<3:=(by dsimp[r];omega);interval_cases r
    . exfalso;simp only[Q1,ZG] at Y
      have:E∈K:=by
       have h1:c⁻¹*(c*E*c⁻¹)*c=E:=(by group);rw[<-h1,Y];obtain⟨j,hj⟩:=b3;change g^j=u at hj;rw[<-hj]
       have l2:c⁻¹*g*c∈K:=by
        have:c⁻¹*g*c=c*g*c⁻¹:=by
         calc c⁻¹*g*c=c⁻¹*(c^2*g*(c^2)⁻¹)*c:=by rw[d7]
          _=c*g*c⁻¹:=by rw[ZC];group
        rw[this];exact l0
       have l3:c⁻¹*g^j*c=(c⁻¹*g*c)^j:=(by have h0:=(conj_zpow (a:=c⁻¹) (b:=g) (i:=j)).symm;simpa[ZL] using h0);rw[l3];exact K.zpow_mem l2 j
      exact hw1 (c6 w ((a5 E hxA).mpr this))
    . simp only[ZN] at Y
      refine⟨(c*u*c⁻¹)*u,K.mul_mem f4 b3,?_⟩;have d4:=L E hxA ((c*u*c⁻¹)*u) (X (K.mul_mem f4 b3));rw[ZC]
      calc c*c*E*(c*c)⁻¹=c*(c*E*c⁻¹)*c⁻¹:=by group
       _=c*(u*E)*c⁻¹:=by rw[Y]
       _=(c*u*c⁻¹)*(c*E*c⁻¹):=by group
       _=(c*u*c⁻¹)*(u*E):=by rw[Y]
       _=((c*u*c⁻¹)*u)*E:=by group
       _=E*((c*u*c⁻¹)*u):=d4.symm
    . refine⟨(c*u*c⁻¹)*u^2,K.mul_mem f4 (K.pow_mem b3 2),?_⟩
      have t1:Qs u E:=(L E hxA u (X b3)).symm;have t2:=L E hxA ((c*u*c⁻¹)*u^2) (X (K.mul_mem f4 (K.pow_mem b3 2)));rw[ZC c]
      calc c*c*E*(c*c)⁻¹=c*(c*E*c⁻¹)*c⁻¹:=by group
       _=c*(u*E^2)*c⁻¹:=by rw[Y]
       _=(c*u*c⁻¹)*(c*E^2*c⁻¹):=by group
       _=(c*u*c⁻¹)*(c*E*c⁻¹)^2:=by rw[conj_pow]
       _=(c*u*c⁻¹)*(u*E^2)^2:=by rw[Y]
       _=(c*u*c⁻¹)*(u^2*(E^2)^2):=by rw[(t1.pow_right 2).mul_pow]
       _=(c*u*c⁻¹)*u^2*E:=by rw[<-ZO,show 2*2=3+1 by rfl,ZM,hx3,ZF,ZN];group
       _=E*((c*u*c⁻¹)*u^2):=t2.symm
   obtain⟨u,b3,u4⟩:=q1;have q2:c^2*u*(c^2)⁻¹=u:=by obtain⟨j,hj⟩:=b3;change g^j=u at hj;rw[<-hj,<-conj_zpow,d7]
   have q3:(c^2)^3*E*((c^2)^3)⁻¹=E:=by
    have d8 (m:ℕ):(c^2)^m*E*((c^2)^m)⁻¹=E*u^m:=by
     induction m with
     | zero=>simp
     | succ m ih =>
      rw[ZE]
      calc c^2*(c^2)^m*E*(c^2*(c^2)^m)⁻¹=c^2*((c^2)^m*E*((c^2)^m)⁻¹)*(c^2)⁻¹:=by group
       _=c^2*(E*u^m)*(c^2)⁻¹:=by rw[ih]
       _=(c^2*E*(c^2)⁻¹)*(c^2*u^m*(c^2)⁻¹):=by group
       _=(E*u)*u^m:=by rw[u4,<-conj_pow,q2]
       _=E*u^(m+1):=by rw[ZE,ZA]
    rw[d8 3,(X b3).2.2,ZG]
   have q4:(c^2)^3*g*((c^2)^3)⁻¹=g:=by
    have d8 (m:ℕ):(c^2)^m*g*((c^2)^m)⁻¹=g:=by
     induction m with
     | zero=>simp
     | succ m ih =>
      rw[ZE]
      calc c^2*(c^2)^m*g*(c^2*(c^2)^m)⁻¹=c^2*((c^2)^m*g*((c^2)^m)⁻¹)*(c^2)⁻¹:=by group
       _=c^2*g*(c^2)⁻¹:=by rw[ih]
       _=g:=d7
    exact d8 3
   have d9:(c^2)^3∈Subgroup.centralizer (A:Set H):=by
    rw[Z9]
    have hle:A≤Subgroup.centralizer ({(c^2)^3}:Set H):=by
     rw[f1]
     exact sup_le
      (Za.mpr (YV.mpr (Zs.mp q4).symm))
      (Za.mpr (YV.mpr (Zs.mp q3).symm))
    intro a ha;exact YV.mp (hle ha)
   have g8:(c^2)^3∈A:=g6 d9
   have l4:(c^2)^3=1:=by
    have q5:orderOf ((c^2)^3)∣3:=Zr g8.2.2
    have q6:orderOf ((c^2)^3)∣2^k:=by
     rw[<-hck];exact Zr (by
      rw[<-ZO,<-ZO,show 2*(3*orderOf c)=orderOf c*6 by ring,ZO,Zu,ZZ])
    have hcop:Qu 3 (2^k):=(by decide:Qu 3 2).pow_right k;exact Zt.mp (Q9.mp (hcop▸Qe q5 q6))
   have l5:c^2=1:=by
    have q5:orderOf (c^2)∣3:=Zr l4;have q6:orderOf (c^2)∣2^k:=(by rw[<-hck];exact Zr (by rw[<-ZO,ZB,ZO,Zu,ZZ]));have hcop:Qu 3 (2^k):=(by decide:Qu 3 2).pow_right k;exact Zt.mp (Q9.mp (hcop▸Qe q5 q6))
   have hbad:w^4=w:=by
    calc w^4=(w^2)^2:=by rw[<-ZO]
     _=act c (act c w):=by rw[hcw,Zz,hcw]
     _=act (c^2) w:=by rw[ZC,Zw,YS]
     _=w:=by rw[l5,Zy];rfl
   have v8:w^3=1:=(by apply mul_left_cancel (a:=w);rw[<-ZE,show 3+1=4 by rfl,hbad,ZG]);exact hw1 (Zt.mp (Q9.mp (Qe (Zr v8) (Zr (f8 w)))))
 ·
  let N:=X1 H 2;haveI:N.Normal:=X5 2;have q7:IsPGroup 2 N:=X7 2;haveI:Qr N:=N.nontrivial_iff_ne_bot.mpr hO2
  let W:Qo H :=
   { carrier:={g|g∈N/\(∀n∈N,n*g=g*n)/\g^2=1}
     one_mem':=⟨N.one_mem,λ_ _=>by simp,ZZ 2⟩
     mul_mem':=λ{a b} ha hb=>⟨N.mul_mem ha.1 hb.1,
      λn hn=>by rw[<-ZA,ha.2.1 n hn,ZA,hb.2.1 n hn,<-ZA],
      by rw[(show Qs a b from hb.2.1 a ha.1).mul_pow,ha.2.2,hb.2.2,ZF]⟩
     inv_mem':=λ{a} ha=>⟨N.inv_mem ha.1,λn hn=>by
      calc n*a⁻¹=a⁻¹*(a*n)*a⁻¹:=by group
       _=a⁻¹*(n*a)*a⁻¹:=by rw[ha.2.1 n hn]
       _=a⁻¹*n:=by group,
      by rw[Q6,ha.2.2,inv_one]⟩ }
  haveI hWn:W.Normal:=⟨λa ha g=>⟨Qk ‹N.Normal› a ha.1 g,
   λn hn=>by
    have hn':g⁻¹*n*g∈N:=(by simpa[ZL] using Qk ‹N.Normal› n hn g⁻¹);have h1:=ha.2.1 (g⁻¹*n*g) hn'
    calc n*(g*a*g⁻¹)=g*((g⁻¹*n*g)*a)*g⁻¹:=by group
     _=g*(a*(g⁻¹*n*g))*g⁻¹:=by rw[h1]
     _=g*a*g⁻¹*n:=by group,
   by rw[conj_pow,ha.2.2,ZG,ZH]⟩⟩
  have a6:∀a∈W,∀b∈W,a*b=b*a:=λa ha b hb=>hb.2.1 a ha.1
  have n8:W≠⊥:=by
   have v9:=q7.center_nontrivial
   have w0:2∣Nat.card (Subgroup.center N) :=
    (q7.to_subgroup (Subgroup.center N)).card_eq_or_dvd.resolve_left
     (λh1=>(ZY.mpr (Zm.mp h1).1) v9)
   obtain⟨z,hz⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center N) 2 w0;intro hbot
   have t3:z.1.1∈W:=⟨z.1.2,λn hn =>
    Zv Subtype.val (YU.mp z.2 ⟨n,hn⟩),
    by have:=Zv (λu:Subgroup.center N=>u.1.1) (hz▸Zu z);simpa using this⟩
   rw[hbot] at t3;have hz1:z=1:=YR (YR t3);rw[hz1,orderOf_one] at hz;omega
  have f6:∀e1:H,e1≠1->e1^2=1 →
   Qs e1 (E*e1*E⁻¹) →
   e1*(E*e1*E⁻¹)*(E^2*e1*(E^2)⁻¹)=1->False :=
   λe1 h1 h2 h3 h4=>XZ o0 act e7 hx3 c6 h1 h2 h3 h4
  have g9:W≤Subgroup.centralizer ({E}:Set H):=by
   intro w hw;by_contra hnot;have hne:E*w*E⁻¹≠w:=λh=>hnot (YV.mpr (Zs.mp h).symm);let w1:=E*w*E⁻¹;let w2:=E^2*w*(E^2)⁻¹;have b8:w1∈W:=hWn.conj_mem w hw E;have l6:w2∈W:=hWn.conj_mem w hw (E^2);let e1:=w*w1
   have m9:e1≠1:=λh0=>hne (by
    have hinv:E*w*E⁻¹=w⁻¹:=ZU h0
    rw[hinv];exact ZT (by simpa[ZC] using hw.2.2))
   have n0:e1^2=1:=(by dsimp[e1];rw[(show Qs w w1 from a6 w hw w1 b8).mul_pow,hw.2.2,b8.2.2,ZF]);have t4:E*e1*E⁻¹=w1*w2:=by dsimp[e1,w1,w2];rw[ZC];group
   have q8:E^2*e1*(E^2)⁻¹=w2*w:=by
    dsimp[e1,w1,w2];have h3:E^2*(E*w*E⁻¹)*(E^2)⁻¹=E^3*w*(E^3)⁻¹:=by rw[show E^3=E^2*E by rw[ZD]];group
    calc E^2*(w*(E*w*E⁻¹))*(E^2)⁻¹=(E^2*w*(E^2)⁻¹)*(E^2*(E*w*E⁻¹)*(E^2)⁻¹):=by group
     _=(E^2*w*(E^2)⁻¹)*(E^3*w*(E^3)⁻¹):=by rw[h3]
     _=(E^2*w*(E^2)⁻¹)*w:=by rw[hx3];group
   have j0:Qs e1 (E*e1*E⁻¹) :=
    a6 e1 (W.mul_mem hw b8) _ (hWn.conj_mem e1 (W.mul_mem hw b8) E)
   have j1:e1*(E*e1*E⁻¹)*(E^2*e1*(E^2)⁻¹)=1:=by
    rw[t4,q8];dsimp[e1];have c01:=a6 w hw w1 b8;have c02:=a6 w hw w2 l6;have c12:=a6 w1 b8 w2 l6
    calc (w*w1)*(w1*w2)*(w2*w)=w*(w1*w1)*(w2*w2)*w:=by group
     _=w*1*1*w:=by rw[<-ZC,b8.2.2,<-ZC,l6.2.2]
     _=w^2:=by rw[ZG,ZG,ZC]
     _=1:=hw.2.2
   exact f6 e1 m9 n0 j0 j1
  have w3:IsPGroup 2 W:=q7.of_injective (Subgroup.inclusion (λ_ h=>h.1)) (Subgroup.inclusion_injective _);obtain⟨kw,u5⟩:=w3.exists_card_eq
  have t5:3∣Nat.card (Subgroup.centralizer ({E}:Set H)):=by
   have hd:=Zg (Za.mpr
    (show E∈Subgroup.centralizer ({E}:Set H) from YV.mpr rfl))
   rwa[Z4,hox] at hd
  have n1:(Nat.card W).Coprime 3:=by rw[u5];exact(by decide:Qu 2 3).pow_left kw
  have e0:Nat.card W*3∣Nat.card (Subgroup.centralizer ({E}:Set H)) :=
   n1.mul_dvd_of_dvd_of_dvd (Zg g9) t5
  have n2:1<Nat.card W:=W.one_lt_card_iff_ne_bot.mpr n8
  have c1:Nat.card W=2:=by
   have hle:=(Qa Zl e0).trans a4;rw[u5] at n2 hle ⊢
   have t6:kw=1:=by
    cases kw with
    | zero=>omega
    | succ k' =>
     cases k' with
     | zero=>rfl
     | succ k'' =>
      have:4≤2^(k''+2):=le_trans (by decide:4≤2^2) (Nat.pow_le_pow_right (by decide:0<2) (by omega));omega
   rw[t6,ZN]
  have b9:Nat.card (Subgroup.centralizer ({E}:Set H))=6:=by
   rw[c1] at e0;obtain⟨r,hr⟩:=e0
   have hrpos:0<r:=by
    by_contra h0;push Not at h0
    have w4:r=0:=(by omega);rw[w4,mul_zero] at hr;exact(Nat.card_pos (α:=Subgroup.centralizer ({E}:Set H))).ne' hr
   have w5:r=1:=(by omega);rw[hr,w5,ZG]
  have:Qr W:=W.nontrivial_iff_ne_bot.mpr n8;obtain⟨tW,u6⟩:=exists_ne (1:W);let tH:H:=tW.1;have c4:tH≠1:=λh0=>u6 (YR h0)
  have t7:orderOf tH=2 :=
   ((Q7 Z3).mp (Zr tW.2.2.2)).resolve_left
    (λh1=>c4 (Zt.mp h1))
  have q9:tH∈Subgroup.center H:=YU.mpr λg=>by
   have hmem:g*tH*g⁻¹∈W:=hWn.conj_mem tH tW.2 g
   have t8:g*tH*g⁻¹≠1:=λh0=>c4 (by
    calc tH=g⁻¹*(g*tH*g⁻¹)*g:=by group
     _=1:=by rw[h0];group)
   have heq:=(eq_one_or_eq_of_mem_of_card_eq_two c1 tW.2 c4 hmem).resolve_left t8;exact Zs.mp heq
  have w6:¬9∣Nat.card H:=by
   intro h9
   have w7:IsPGroup 3 (Subgroup.zpowers E) :=
    IsPGroup.of_card (n:=1) (by rw[Z4,hox,ZN])
   obtain⟨S,x2⟩:=w7.exists_le_sylow;have t9:9∣Nat.card (S:Qo H):=S.pow_dvd_card_of_pow_dvd_card (n:=2) h9
   have:Qr S:=Zd.mp (by
    have:=Qa Zl t9;omega)
   have w8:=S.isPGroup'.center_nontrivial;let c5:Qo H:=(Subgroup.center S).map (S:Qo H).subtype
   have j2:3∣Nat.card c5:=by
    rw[Qc (Subgroup.equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv]
    exact(S.isPGroup'.to_subgroup (Subgroup.center S)).card_eq_or_dvd.resolve_left
     (λh1=>(ZY.mpr (Zm.mp h1).1) w8)
   have hxS:E∈(S:Qo H):=x2 (Zf E)
   have e4:c5≤Subgroup.centralizer ({E}:Set H):=by
    rintro _ ⟨z,hz,rfl⟩
    exact YV.mpr
     (Zv Subtype.val (YU.mp hz ⟨E,hxS⟩)).symm
   by_cases hxZ:E∈c5
   . obtain⟨z,hz,x3⟩:=hxZ
     have j3:(S:Qo H)≤Subgroup.centralizer ({E}:Set H):=λs hs =>
      YV.mpr (by
       rw[<-x3];exact Zv Subtype.val (YU.mp hz ⟨s,hs⟩))
     have hd:=t9.trans (Zg j3);rw[b9] at hd;omega
   . have b1:c5⊓Subgroup.zpowers E=⊥:=by
      apply eq_bot_iff.mpr;intro u ⟨x4,hux⟩;have hd:orderOf u∣3:=(by have:=ZX (⟨u,hux⟩:Subgroup.zpowers E);rwa[Ze,Z4,hox] at this);rcases(Q7 Z2).mp hd with h1|h3
      . exact Zt.mp h1
      . exfalso;apply hxZ
        have hge:Subgroup.zpowers u=Subgroup.zpowers E :=
         YZ (Za.mpr hux)
          (by rw[Z4,Z4,h3,hox])
        exact Za.mpr x4 (hge.symm▸Zf E)
     let l1:c5 × Subgroup.zpowers E->Subgroup.centralizer ({E}:Set H) :=
      λp=>⟨p.1.1*p.2.1,(Subgroup.centralizer ({E}:Set H)).mul_mem (e4 p.1.2)
       (Za.mpr (YV.mpr rfl) p.2.2)⟩
     have hinj:Function.Injective l1:=by
      rintro⟨z1,u1⟩ ⟨z2,u2⟩ he;have d2:z1.1*u1.1=z2.1*u2.1:=Zv Subtype.val he
      have hmem:z2.1⁻¹*z1.1∈c5⊓Subgroup.zpowers E :=
       ⟨c5.mul_mem (c5.inv_mem z2.2) z1.2,by
        have:z2.1⁻¹*z1.1=u2.1*u1.1⁻¹:=by
         calc z2.1⁻¹*z1.1=z2.1⁻¹*(z1.1*u1.1)*u1.1⁻¹:=by group
          _=z2.1⁻¹*(z2.1*u2.1)*u1.1⁻¹:=by rw[d2]
          _=u2.1*u1.1⁻¹:=by group
        rw[this];exact(Subgroup.zpowers E).mul_mem u2.2 ((Subgroup.zpowers E).inv_mem u1.2)⟩
      rw[b1] at hmem;have hz:z1=z2:=YR (inv_mul_eq_one.mp hmem).symm;subst hz;exact Prod.ext rfl (YR (mul_left_cancel d2))
     have n6:9≤Nat.card (Subgroup.centralizer ({E}:Set H)):=(by have hle:=Z6 l1 hinj;rw[Qd,Z4,hox] at hle;have j9:3≤Nat.card c5:=Qa Zl j2;omega);omega
  exact XC u7 t7 hox q9 j4 w6 r2
   (λp hp hpd=>(b2 p hp hpd).elim Ql (λh=>Qn (Ql h)))
   (b9▸dvd_rfl) f6
end Branch1
section Branch2_1
lemma Xk {V:Type*}[CommGroup V](E:∀v:V,v^5=1){v:V}(hv2:v^2=1):v=1:=by
 have J:v^4=1:=by rw[show (4:ℕ)=2*2 by rfl,ZO,hv2,ZZ]
 have h5:=E v;rw[show (5:ℕ)=4+1 by rfl,ZD,J,ZF] at h5;exact h5
lemma Xs {V:Type*}[CommGroup V](E:∀v:V,v^5=1){v:V}{k:ℕ}(h:v^(2^k)=1):v=1:=by
 induction k generalizing v with
 | zero=>simpa using h
 | succ k ih =>
  rw[ZD,ZO] at h;exact ih (Xk E h)
lemma X3 (u:ℤˣ):(u:ℤ)=1\/(u:ℤ) = -1 :=
 (Int.units_eq_one_or u).elim (λh=>Ql (by simp[h])) (λh=>Qn (by simp[h]))
lemma Xb (u:ℤˣ):(u:ℤ)*(u:ℤ)=1:=by rcases X3 u with h|h<;>simp[h]
lemma XR {H V:Type*}[Group H][CommGroup V][Finite V](act:H→*Qp V)(c8:∀v:V,v^5=1)(U:Qo H)[Finite U](Y:∀a∈U,∀b∈U,a*b=b*a)(W:∀u∈U,u^2=1)(S:Qo V)(b7:S≠⊥)(a3:∀u∈U,∀v∈S,act u v∈S):∃χ:U→*ℤˣ,∃v∈S,v≠1/\∀u:U,act u.1 v=v^(χ u:ℤ):=by
 classical
 let P (K:Qo U):Prop :=
  ∃χ:K→*ℤˣ,∃v∈S,v≠1/\∀u:K,act u.1.1 v=v^(χ u:ℤ)
 have a9:P ⊥:=by have:Qr S:=S.nontrivial_iff_ne_bot.mpr b7;obtain⟨v,a8⟩:=exists_ne (1:S);refine⟨1,v.1,v.2,λh0=>a8 (YR h0),λu=>?_⟩;have c9:u.1.1=1:=Zv Subtype.val (Zp.mp u.2);rw[c9,Zy];simp
 let F:Finset (Qo U):=Set.Finite.toFinset (Set.toFinite {K:Qo U|P K});have b8:F.Nonempty:=⟨⊥,(Set.Finite.mem_toFinset _).mpr a9⟩;obtain⟨K,b5,b6⟩:=Finset.exists_max_image F (λK:Qo U=>Nat.card K) b8;obtain⟨χ,v,a5,a8,a0⟩:=(Set.Finite.mem_toFinset _).mp b5;by_cases hKtop:K=⊤
 . let e:U≃*K :=
    { toFun:=λu=>⟨u,hKtop.symm▸YX u⟩
      invFun:=λu=>u.1
      left_inv:=λ_=>rfl
      right_inv:=λ_=>rfl
      map_mul':=λ_ _=>rfl }
   refine⟨χ.comp e.toMonoidHom,v,a5,a8,λu=>a0 (e u)⟩
 . exfalso
   have hex:∃u0:U,u0∉K:=(by by_contra! hall;exact hKtop (eq_top_iff.mpr λu _=>hall u));obtain⟨u0,c5⟩:=hex;have X:u0^2=1:=YR (W u0.1 u0.2);have J:∀a b:U,a*b=b*a:=λa b=>YR (Y a.1 a.2 b.1 b.2);let K':=K⊔Subgroup.zpowers u0
   have E:∀x:U,x∈K'<->x∈K\/x*u0∈K:=by
    intro x;constructor
    . intro hx
      let T:Qo U :=
       { carrier:={y|y∈K\/y*u0∈K}
         one_mem':=Ql K.one_mem
         mul_mem':=λ{a b} ha hb=>by
          rcases ha with ha|ha<;>rcases hb with hb|hb
          . exact Ql (K.mul_mem ha hb)
          . right;rw[ZA];exact K.mul_mem ha hb
          . right
            have:a*b*u0=(a*u0)*b:=(by rw[ZA,J b u0,<-ZA]);rw[this];exact K.mul_mem ha hb
          . left
            have:a*b=(a*u0)*(b*u0):=by
             calc a*b=a*b*1:=(ZG _).symm
              _=a*b*(u0*u0):=by rw[<-ZC,X]
              _=a*(b*u0)*u0:=by group
              _=a*(u0*b)*u0:=by rw[J b u0]
              _=(a*u0)*(b*u0):=by group
            rw[this];exact K.mul_mem ha hb
         inv_mem':=λ{a} ha=>by
          have ha2:a^2=1:=YR (W a.1 a.2);have b0:a⁻¹=a:=ZT (by simpa[ZC] using ha2)
          rwa[b0] }
      have hle:K'≤T:=sup_le (λk hk=>Ql hk) (Za.mpr (Qn (by
       rw[<-ZC,X];exact K.one_mem)))
      exact hle hx
    . rintro (hx|hx)
      . exact Qg hx
      . have:x=(x*u0)*u0:=by rw[ZA,<-ZC,X,ZG]
        rw[this];exact K'.mul_mem (Qg hx) (Qh (Zf u0))
   have hK_lt:Nat.card K<Nat.card K':=(by apply Q2 (Zj le_sup_left);intro heq;have d0:K=K':=YZ le_sup_left heq.ge;exact c5 (d0.symm▸Qh (Zf u0)));let vp:=v*act u0.1 v;let vm:=v*(act u0.1 v)⁻¹;have b9:vp∈S:=S.mul_mem a5 (a3 u0.1 u0.2 v a5);have c0:vm∈S:=S.mul_mem a5 (S.inv_mem (a3 u0.1 u0.2 v a5));have L (w:V):act u0.1 (act u0.1 w)=w:=(by rw[<-YS,<-Zw,<-ZC,W u0.1 u0.2,Zy,YT]);have a6:act u0.1 vp=vp:=(by dsimp[vp];rw[Zw,L,ZB]);have a7:act u0.1 vm=vm⁻¹:=by dsimp[vm];rw[Zw,Zx,L,Q5,ZL,ZB]
   have b1 (a:K):act a.1.1 vp=vp^(χ a:ℤ):=by
    dsimp[vp];have b2:a.1.1*u0.1=u0.1*a.1.1:=Y a.1.1 a.1.2 u0.1 u0.2;have h1:act a.1.1 (act u0.1 v)=(act u0.1 v)^(χ a:ℤ):=(by rw[<-YS,<-Zw,b2,Zw,YS,a0 a,map_zpow]);rw[Zw,a0 a,h1,mul_zpow]
   have b3 (a:K):act a.1.1 vm=vm^(χ a:ℤ):=by
    dsimp[vm];have b2:a.1.1*u0.1=u0.1*a.1.1:=Y a.1.1 a.1.2 u0.1 u0.2;have h1:act a.1.1 (act u0.1 v)=(act u0.1 v)^(χ a:ℤ):=(by rw[<-YS,<-Zw,b2,Zw,YS,a0 a,map_zpow]);rw[Zw,Zx,a0 a,h1,<-inv_zpow,mul_zpow]
   have b4:∃(ε:ℤˣ) (w:V),w∈S/\w≠1/\act u0.1 w=w^(ε:ℤ) ∧
    ∀a:K,act a.1.1 w=w^(χ a:ℤ):=by
    by_cases hvp1:vp≠1
    . exact⟨1,vp,b9,hvp1,by simpa using a6,b1⟩
    . have hvp1':vp=1:=not_ne_iff.mp hvp1
      have c1:vm≠1:=by
       intro h0
       have hsq:v^2=1:=by
        calc v^2=v*v*(act u0.1 v*(act u0.1 v)⁻¹):=by rw[ZH,ZG,ZC]
         _=vp*vm:=by dsimp[vp,vm];ac_rfl
         _=1:=by rw[hvp1',h0,ZF]
       exact a8 (Xk c8 hsq)
      exact⟨-1,vm,c0,c1,by simpa using a7,b3⟩
   obtain⟨ε,w,d2,hw1,c6,c7⟩:=b4
   let χ':K'→*ℤˣ :=
    { toFun:=λx=>if hx:x.1∈K then χ ⟨x.1,hx⟩
       else χ ⟨x.1*u0,((E x.1).mp x.2).resolve_left hx⟩*ε
      map_one':=by have h1:((1:K'):U)∈K:=K.one_mem;simp only[h1,↓reduceDIte];exact Zy χ
      map_mul':=λa b=>by
       by_cases ha:a.1∈K<;>by_cases hb:b.1∈K
       . have hab:(a*b).1∈K:=K.mul_mem ha hb
         simp only[hab,ha,hb,↓reduceDIte];exact Zw χ ⟨a.1,ha⟩ ⟨b.1,hb⟩
       . have hab:¬(a*b).1∈K:=λh=>hb (by
          have:b.1=a.1⁻¹*(a.1*b.1):=by group
          rw[this];exact K.mul_mem (K.inv_mem ha) h)
         simp only[hab,ha,hb,↓reduceDIte];have a1:=((E b.1).mp b.2).resolve_left hb
         have heq:(⟨(a*b).1*u0,((E (a*b).1).mp (a*b).2).resolve_left hab⟩:K) =
          ⟨a.1,ha⟩*⟨b.1*u0,a1⟩:=YR (by change a.1*b.1*u0=a.1*(b.1*u0);group)
         rw[heq,Zw,ZA]
       . have hab:¬(a*b).1∈K:=λh=>ha (by
          have:a.1=(a.1*b.1)*b.1⁻¹:=by group
          rw[this];exact K.mul_mem h (K.inv_mem hb))
         simp only[hab,ha,hb,↓reduceDIte];have a2:=((E a.1).mp a.2).resolve_left ha
         have heq:(⟨(a*b).1*u0,((E (a*b).1).mp (a*b).2).resolve_left hab⟩:K) =
          ⟨a.1*u0,a2⟩*⟨b.1,hb⟩:=YR (by
           change a.1*b.1*u0=a.1*u0*b.1;rw[ZA,J b.1 u0,<-ZA])
         rw[heq,Zw];ac_rfl
       . have a2:=((E a.1).mp a.2).resolve_left ha
         have a1:=((E b.1).mp b.2).resolve_left hb
         have hab:(a*b).1∈K:=by
          have:a.1*b.1=(a.1*u0)*(b.1*u0):=by
           calc a.1*b.1=a.1*b.1*1:=(ZG _).symm
            _=a.1*b.1*(u0*u0):=by rw[<-ZC,X]
            _=a.1*(b.1*u0)*u0:=by group
            _=a.1*(u0*b.1)*u0:=by rw[J b.1 u0]
            _=(a.1*u0)*(b.1*u0):=by group
          change a.1*b.1∈K;rw[this];exact K.mul_mem a2 a1
         simp only[hab,ha,hb,↓reduceDIte]
         have heq:(⟨(a*b).1,hab⟩:K)=⟨a.1*u0,a2⟩*⟨b.1*u0,a1⟩:=YR (by
          change a.1*b.1=(a.1*u0)*(b.1*u0)
          calc a.1*b.1=a.1*b.1*1:=(ZG _).symm
           _=a.1*b.1*(u0*u0):=by rw[<-ZC,X]
           _=a.1*(b.1*u0)*u0:=by group
           _=a.1*(u0*b.1)*u0:=by rw[J b.1 u0]
           _=(a.1*u0)*(b.1*u0):=by group)
         have c2:ε*ε=1:=Units.ext (Xb ε);rw[heq,Zw]
         calc χ ⟨a.1*u0,a2⟩*χ ⟨b.1*u0,a1⟩=χ ⟨a.1*u0,a2⟩*χ ⟨b.1*u0,a1⟩*(ε*ε):=by rw[c2,ZG]
          _=χ ⟨a.1*u0,a2⟩*ε*(χ ⟨b.1*u0,a1⟩*ε):=by ac_rfl }
   have d1':P K':=by
    refine⟨χ',w,d2,hw1,λx=>?_⟩;by_cases hx:x.1∈K
    . have a4:χ' x=χ ⟨x.1,hx⟩:=by dsimp[χ'];simp only[hx,↓reduceDIte]
      rw[a4];exact c7 ⟨x.1,hx⟩
    . have c3:=((E x.1).mp x.2).resolve_left hx
      have a4:χ' x=χ ⟨x.1*u0,c3⟩*ε:=(by dsimp[χ'];simp only[hx,↓reduceDIte]);rw[a4,Units.val_mul];have c4:x.1.1=(x.1*u0).1*u0.1:=(by change x.1.1=(x.1.1*u0.1)*u0.1;rw[ZA,<-ZC,W u0.1 u0.2,ZG]);rw[c4,Zw,YS,c6,map_zpow,c7 ⟨x.1*u0,c3⟩,<-zpow_mul,ZB]
   have hle:=b6 K' ((Set.Finite.mem_toFinset _).mpr d1');omega
lemma XM {H V:Type*}[Group H][CommGroup V][Finite V](act:H→*Qp V)(a1:∀v:V,v^5=1)(U:Qo H)[Qq U](E X:U→*ℤˣ)(hne:E≠X){v:V}(hv:∀u:U,act u.1 v=v^(X u:ℤ)):∏ u:U,(act u.1 v)^(E u:ℤ)=1:=by
 have hex:∃u0:U,E u0≠X u0:=by by_contra! hall;exact hne (MonoidHom.ext hall)
 obtain⟨u0,a0⟩:=hex
 have J:(X u0:ℤ)*(E u0:ℤ) = -1:=by
  rcases X3 (E u0) with h1|h1 <;>
   rcases X3 (X u0) with h2|h2
  . exact(a0 (Units.ext (h1.trans h2.symm))).elim
  . rw[h1,h2];norm_num
  . rw[h1,h2];norm_num
  . exact(a0 (Units.ext (h1.trans h2.symm))).elim
 let P:V:=∏ u:U,(act u.1 v)^(E u:ℤ)
 have W:P=P⁻¹:=by
  have L:P=∏ u:U,(act (u*u0).1 v)^(E (u*u0):ℤ) :=
   (Equiv.prod_comp (Equiv.mulRight u0) (λu:U=>(act u.1 v)^(E u:ℤ))).symm
  conv_lhs=>rw[L]
  have hterm (u:U):(act (u*u0).1 v)^(E (u*u0):ℤ)=((act u.1 v)^(E u:ℤ))⁻¹:=by
   rw[Subgroup.coe_mul,Zw,YS,hv u0,map_zpow,Zw,Units.val_mul,
    <-zpow_mul,show (X u0:ℤ)*((E u:ℤ)*(E u0:ℤ))=(E u:ℤ)*((X u0:ℤ)*(E u0:ℤ)) by ring,
    J,mul_neg_one,zpow_neg]
  simp_rw[hterm]
  exact Finset.prod_inv_distrib (λu:U=>(act u.1 v)^(E u:ℤ))
 have Y:P^2=1:=by rw[ZC];conv_rhs=>rw[<-ZH P];rw[<-W]
 exact Xk a1 Y
lemma Y3 {H V:Type*}[Group H][CommGroup V](act:H→*Qp V)(U:Qo H)[Qq U](E:U→*ℤˣ){v:V}(hv:∀u:U,act u.1 v=v^(E u:ℤ)):∏ u:U,(act u.1 v)^(E u:ℤ)=v^Fintype.card U:=by
 have hterm (u:U):(act u.1 v)^(E u:ℤ)=v:=by rw[hv u,<-zpow_mul,Xb,ZR]
 simp_rw[hterm,Finset.prod_const,Finset.card_univ]
lemma Y7 {H V:Type*}[Group H][CommGroup V][Finite V]
 (act:H→*Qp V) (a5:∀v:V,v^5=1)
 (U:Qo H) [Qq U] (a6:IsPGroup 2 U)
 {g:H} (W:∀u∈U,g⁻¹*u*g∈U)
 {m:ℕ} (hm:0< m)
 (X:U→*ℤˣ) {v:V} (a7:v≠1) (hv:∀u:U,act u.1 v=v^(X u:ℤ))
 (a1:∀k:ℕ,0<k->k< m →
  ∃u:U,X ⟨g⁻¹^k*u.1*g^k,by
   have hnat:∀j:ℕ,∀w∈U,g⁻¹^j*w*g^j∈U:=λj=>by
    induction j with
    | zero=>intro w hw;simpa using hw
    | succ j ih =>
     intro w hw;have h1:=W _ (ih w hw);rw[ZE,ZD];simpa[ZA] using h1
   exact hnat k u.1 u.2⟩≠X u) :
 ∏ k:Fin m,act (g^(k:ℕ)) v≠1:=by
 intro hprod1
 have J:∀j:ℕ,∀w∈U,g⁻¹^j*w*g^j∈U:=λj=>by
  induction j with
  | zero=>intro w hw;simpa using hw
  | succ j ih =>
   intro w hw;have h1:=W _ (ih w hw);rw[ZE,ZD];simpa[ZA] using h1
 let a2 (k:ℕ):U→*ℤˣ :=
  { toFun:=λu=>X ⟨g⁻¹^k*u.1*g^k,J k u.1 u.2⟩
    map_one':=by
     have heq:(⟨g⁻¹^k*(1:U).1*g^k,J k (1:U).1 U.one_mem⟩:U)=1 :=
      YR (by change g⁻¹^k*1*g^k=1;rw[ZG,Q6,ZI])
     rw[heq,Zy]
    map_mul':=λa b=>by
     rw[<-Zw];congr 1;apply YR;change g⁻¹^k*(a.1*b.1)*g^k=(g⁻¹^k*a.1*g^k)*(g⁻¹^k*b.1*g^k);have hgg:g^k*g⁻¹^k=1:=by rw[Q6,ZH]
     calc g⁻¹^k*(a.1*b.1)*g^k=g⁻¹^k*a.1*(g^k*g⁻¹^k)*b.1*g^k:=by rw[hgg,ZG];group
      _=(g⁻¹^k*a.1*g^k)*(g⁻¹^k*b.1*g^k):=by group }
 have a0 (k:ℕ) (u:U):act u.1 (act (g^k) v)=(act (g^k) v)^(a2 k u:ℤ):=by
  have hconj:u.1*g^k=g^k*(g⁻¹^k*u.1*g^k):=by rw[Q6];group
  rw[<-YS,<-Zw,hconj,Zw,YS,
   hv ⟨g⁻¹^k*u.1*g^k,J k u.1 u.2⟩,map_zpow]
  rfl
 have E:∏ u:U,(act u.1 (∏ k:Fin m,act (g^(k:ℕ)) v))^(X u:ℤ)=1:=by rw[hprod1];simp only[Zy,one_zpow,Finset.prod_const_one]
 have L:∏ u:U,(act u.1 (∏ k:Fin m,act (g^(k:ℕ)) v))^(X u:ℤ) =
  ∏ k:Fin m,∏ u:U,(act u.1 (act (g^(k:ℕ)) v))^(X u:ℤ):=by
  have a3 (u:U):(act u.1 (∏ k:Fin m,act (g^(k:ℕ)) v))^(X u:ℤ) =
   ∏ k:Fin m,(act u.1 (act (g^(k:ℕ)) v))^(X u:ℤ):=by
   rw[map_prod];rcases X3 (X u) with h|h
   . simp[h]
   . simp[h,Finset.prod_inv_distrib]
  simp_rw[a3]
  exact Finset.prod_comm
 rw[L] at E
 have hzero:∏ u:U,(act u.1 (act (g^(0:ℕ)) v))^(X u:ℤ)=v^Fintype.card U:=by rw[Q1,Zy,YT];exact Y3 act U X hv
 have Y:∀k:Fin m,k≠⟨0,hm⟩ →
  ∏ u:U,(act u.1 (act (g^(k:ℕ)) v))^(X u:ℤ)=1:=by
  intro k hk;have a4:0<(k:ℕ):=Nat.pos_of_ne_zero (λh0=>hk (Fin.ext h0));obtain⟨u,hu⟩:=a1 k a4 k.2
  have hne:X≠a2 k:=λheq=>hu (by
   have:=Zv (λf:U→*ℤˣ=>f u) heq
   exact this.symm)
  exact XM act a5 U X (a2 k) hne (a0 k)
 rw[Finset.prod_eq_single ⟨0,hm⟩ (λk _ hk=>Y k hk) (λh=>(h (Qi _)).elim)] at E;rw[hzero] at E;obtain⟨r,hr⟩:=a6.exists_card_eq;rw[<-Z5,hr] at E;exact a7 (Xs a5 E)
lemma Xv {H V:Type*}[Group H][CommGroup V][Finite V](act:H→*Qp V)(X:Function.Injective act)(a5:∀v:V,v^5=1)(U:Qo H)[Qq U](b3:IsPGroup 2 U)(a9:U≠⊥)(Y:∀a∈U,∀b∈U,a*b=b*a)(J:∀u∈U,u^2=1):∃χ:U→*ℤˣ,χ≠1/\∃v:V,v≠1/\∀u:U,act u.1 v=v^(χ u:ℤ):=by
 have E (a b:H) (z:V):act (a*b) z=act a (act b z):=by rw[Zw];rfl
 let S:Qo V :=
  { carrier:={v|∏ u:U,act u.1 v=1}
    one_mem':=by simp
    mul_mem':=λ{a b} ha hb=>by
     change ∏ u:U,act u.1 (a*b)=1
     simp_rw[Zw]
     rw[Finset.prod_mul_distrib,ha,hb,ZF]
    inv_mem':=λ{a} ha=>by
     change ∏ u:U,act u.1 a⁻¹=1
     simp_rw[Zx]
     rw[Finset.prod_inv_distrib,ha,inv_one] }
 have a6:∀u∈U,∀v∈S,act u v∈S:=by
  intro u hu v hv;change ∏ a:U,act a.1 (act u v)=1;have h1:∏ a:U,act a.1 (act u v)=∏ a:U,act ((Equiv.mulRight (⟨u,hu⟩:U) a).1) v:=(by refine Finset.prod_congr rfl λa _=>?_;change act a.1 (act u v)=act (a.1*u) v;exact(E a.1 u v).symm);rw[h1,Equiv.prod_comp (Equiv.mulRight (⟨u,hu⟩:U)) (λa:U=>act a.1 v)];exact hv
 have b0:S≠⊥:=by
  have:Qr U:=U.nontrivial_iff_ne_bot.mpr a9;obtain⟨u0,b4⟩:=exists_ne (1:U);have W:act u0.1≠1:=λh1=>b4 (YR (X (h1.trans (Zy act).symm)));have a7:∃v0:V,act u0.1 v0≠v0:=(by by_contra! hall;exact W (MulEquiv.ext hall));obtain⟨v0,b5⟩:=a7;let L:=v0*(act u0.1 v0)⁻¹;have a0:L≠1:=λh=>b5 (ZW.mp h).symm
  have a1:act u0.1 L=L⁻¹:=by
   dsimp[L]
   rw[Zw,Zx,<-E,<-ZC,J u0.1 u0.2,
    Zy,YT,Q5,ZL,ZB]
  have a3:L∈S:=by
   change ∏ a:U,act a.1 L=1;let P:=∏ a:U,act a.1 L
   have a8:P=P⁻¹:=by
    have h1:P=∏ a:U,act (a*u0).1 L :=
     (Equiv.prod_comp (Equiv.mulRight u0) (λa:U=>act a.1 L)).symm
    conv_lhs=>rw[h1]
    have hterm (a:U):act (a*u0).1 L=(act a.1 L)⁻¹:=by rw[Subgroup.coe_mul,E,a1,Zx]
    simp_rw[hterm]
    exact Finset.prod_inv_distrib (λa:U=>act a.1 L)
   have hsq:P^2=1:=(by rw[ZC];conv_rhs=>rw[<-ZH P];rw[<-a8]);exact Xk a5 hsq
  intro hb;rw[hb] at a3;exact a0 a3
 obtain⟨χ,v,a2,b1,a4⟩:=XR act a5 U Y J S b0 a6;refine⟨χ,?_,v,b1,a4⟩;intro b2
 have hprod:∏ u:U,act u.1 v=v^Fintype.card U:=by
  have hterm (u:U):act u.1 v=v:=by rw[a4 u,b2];simp
  simp_rw[hterm,Finset.prod_const,Finset.card_univ]
 have a2':v^Fintype.card U=1:=hprod.symm.trans a2;obtain⟨r,hr⟩:=b3.exists_card_eq;rw[<-Z5,hr] at a2';exact b1 (Xs a5 a2')
def X0 (L:Type*)[Group L](p:ℕ):Qo L :=
 Subgroup.closure ({g:L|∃l:L,g=l^p} ∪ {g:L|∃a b:L,g=a*b*a⁻¹*b⁻¹})
lemma Xj {L:Type*}[Group L](p:ℕ)(l:L):l^p∈X0 L p :=
 Zn (Ql ⟨l,rfl⟩)
lemma Xe {L:Type*}[Group L](p:ℕ)(a b:L):a*b*a⁻¹*b⁻¹∈X0 L p :=
 Zn (Qn ⟨a,b,rfl⟩)
lemma X6 {L:Type*}[Group L](p:ℕ)(e:Qp L){x:L}(hx:x∈X0 L p):e x∈X0 L p:=by
 have hle:X0 L p≤(X0 L p).comap e.toMonoidHom:=by
  rw[X0,Zo];rintro _ (⟨l,rfl⟩|⟨a,b,rfl⟩)
  . change e (l^p)∈X0 L p
    rw[Zz];exact Xj p (e l)
  . change e (a*b*a⁻¹*b⁻¹)∈X0 L p
    simp only[Zw,Zx];exact Xe p (e a) (e b)
 exact hle hx
lemma X9 (L:Type*)[Group L](p:ℕ):(X0 L p).Normal :=
 ⟨λx hx g=>X6 p (MulAut.conj g) hx⟩
lemma Xa {L:Type*}[Group L](p:ℕ):haveI:=X9 L p
 ∀y:L⧸X0 L p,y^p=1:=by
 haveI:=X9 L p;intro y;obtain⟨l,rfl⟩:=YQ (X0 L p) y;rw[<-Zz];exact(YP _).mpr (Xj p l)
lemma Xi {L:Type*}[Group L](p:ℕ):haveI:=X9 L p
 ∀y1 y2:L⧸X0 L p,y1*y2=y2*y1:=by
 haveI:=X9 L p;intro y1 y2;obtain⟨a,rfl⟩:=YQ (X0 L p) y1;obtain⟨b,rfl⟩:=YQ (X0 L p) y2
 have h1:QuotientGroup.mk' (X0 L p) (a*b*a⁻¹*b⁻¹)=1 :=
  (YP _).mpr (Xe p a b)
 simp only[Zw,Zx] at h1;exact Zs.mp (ZW.mp h1)
lemma Yc:∀n:ℕ,∀(L:Type*) [Group L] [Finite L] {p:ℕ} [Fact p.Prime],Nat.card L=n->IsPGroup p L->∀H:Qo L,H≠⊤->H<Subgroup.normalizer (H:Set L):=by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  intro L _ _ p hp hn a2 H U
  classical
  have:Qr L:=(by by_contra hnt;rw[ZY] at hnt;apply U;rw[eq_top_iff];intro l _;rw[Subsingleton.elim l 1];exact H.one_mem);let Z:=Subgroup.center L;have W:Qr Z:=a2.center_nontrivial;by_cases hZle:Z≤H
  . let E:=QuotientGroup.mk' Z
    let H1:Qo (L⧸Z):=H.map E
    have V:H1≠⊤:=by
     intro ht;apply U;rw[eq_top_iff];intro l _;have:E l∈H1:=ht.symm▸YX _;obtain⟨h,a5,a6⟩:=this
     have hd:h⁻¹*l∈Z:=(YP _).mp (by
      change E (h⁻¹*l)=1;rw[Zw,Zx,a6,ZI])
     have:l=h*(h⁻¹*l):=(by group);rw[this];exact H.mul_mem a5 (hZle hd)
    have X:Nat.card (L⧸Z)<n:=(by have h1:=YW Z;have hZgt1:1<Nat.card Z:=Zd.mpr W;have hQpos:0<Nat.card (L⧸Z):=Zl;rw[hn] at h1;nlinarith);have Y:=ih (Nat.card (L⧸Z)) X (L⧸Z) rfl (a2.to_quotient Z) H1 V;have hex:∃y∈Subgroup.normalizer (H1:Set (L⧸Z)),y∉H1:=(by by_contra! hsub;exact Y.ne (Qf H1.le_normalizer hsub));obtain⟨y,a0,a1⟩:=hex;obtain⟨g,rfl⟩:=YQ Z y
    have hgN:g∈Subgroup.normalizer (H:Set L):=by
     rw[Subgroup.mem_normalizer_iff];intro h;constructor
     . intro hh
       have hmem:E (g*h*g⁻¹)∈H1:=(by rw[Zw,Zw,Zx];exact(Subgroup.mem_normalizer_iff.mp a0 (E h)).mp ⟨h,hh,rfl⟩);obtain⟨h',hh',J⟩:=hmem
       have hd:h'⁻¹*(g*h*g⁻¹)∈Z:=(YP _).mp (by
        change E (h'⁻¹*(g*h*g⁻¹))=1;rw[Zw,Zx,J,ZI])
       have:g*h*g⁻¹=h'*(h'⁻¹*(g*h*g⁻¹)):=(by group);rw[this];exact H.mul_mem hh' (hZle hd)
     . intro hh
       have hmem:E h∈H1:=by
        have h1:E g*E h*(E g)⁻¹∈H1:=(by rw[<-Zx,<-Zw,<-Zw];exact⟨g*h*g⁻¹,hh,rfl⟩);exact(Subgroup.mem_normalizer_iff.mp a0 (E h)).mpr h1
       obtain⟨h',hh',J⟩:=hmem
       have hd:h'⁻¹*h∈Z:=(YP _).mp (by
        change E (h'⁻¹*h)=1;rw[Zw,Zx,J,ZI])
       have:h=h'*(h'⁻¹*h):=(by group);rw[this];exact H.mul_mem hh' (hZle hd)
    have a3:g∉H:=λhg=>a1 ⟨g,hg,rfl⟩;exact Q2 H.le_normalizer (λheq=>a3 (heq.symm▸hgN))
  . have hex:∃z∈Z,z∉H:=by by_contra! hsub;exact hZle hsub
    obtain⟨z,a7,hzH⟩:=hex;have a4:z∈Subgroup.normalizer (H:Set L):=(by rw[Subgroup.mem_normalizer_iff];intro h;rw[Zs.mpr (YU.mp a7 h).symm]);exact Q2 H.le_normalizer (λheq=>hzH (heq.symm▸a4))
lemma Xx {L:Type*}[Group L][Finite L]{p:ℕ}[hp:Fact p.Prime](a3:IsPGroup p L)(K:Qo L)(hsurj:∀l:L,∃k∈K,k⁻¹*l∈X0 L p):K=⊤:=by
 classical
 by_contra hne;let S:Finset (Qo L):=Set.Finite.toFinset (Set.toFinite {H:Qo L|K≤H/\H≠⊤});have a4:S.Nonempty:=⟨K,(Set.Finite.mem_toFinset _).mpr ⟨le_rfl,hne⟩⟩;obtain⟨H,a2,V⟩:=Finset.exists_max_image S (λH:Qo L=>Nat.card H) a4
 have E:K≤H/\H≠⊤:=by have h0:H∈{H:Qo L|K≤H/\H≠⊤}:=(Set.Finite.mem_toFinset _).mp a2;exact h0
 have hH_norm:H.Normal:=by
  have hN:H<Subgroup.normalizer (H:Set L):=Yc (Nat.card L) L rfl a3 H E.2
  have Y:Subgroup.normalizer (H:Set L)=⊤:=by
   by_contra hNne
   have a0:Subgroup.normalizer (H:Set L)∈S :=
    (Set.Finite.mem_toFinset _).mpr ⟨E.1.trans H.le_normalizer,hNne⟩
   have hle:=V _ a0;have hlt:Nat.card H<Nat.card (Subgroup.normalizer (H:Set L)):=(by apply Q2 (Zj H.le_normalizer);intro heq;exact hN.ne (YZ H.le_normalizer heq.ge));omega
  exact Subgroup.normalizer_eq_top_iff.mp Y
 have J:Nat.card (L⧸H)=p:=by
  let Q:=L⧸H;have a5:IsPGroup p Q:=a3.to_quotient H;have:Qr Q:=QuotientGroup.nontrivial_iff.mpr E.2;have a7:=a5.center_nontrivial
  have hpZ:p∣Nat.card (Subgroup.center Q) :=
   (a5.to_subgroup (Subgroup.center Q)).card_eq_or_dvd.resolve_left
    (λh1=>(ZY.mpr (Zm.mp h1).1) a7)
  obtain⟨z,hz⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center Q) p hpZ;let Z1:Qo Q:=Subgroup.zpowers z.1;let H1:Qo L:=Z1.comap (QuotientGroup.mk' H)
  have U:H≤H1:=λh hh=>by
   change QuotientGroup.mk' H h∈Z1;have h1:QuotientGroup.mk' H h=1:=(YP h).mpr hh;rw[h1];exact Z1.one_mem
  have hHlt1:Nat.card H<Nat.card H1:=by
   apply Q2 (Zj U);intro heq;have a8:H=H1:=YZ U heq.ge;obtain⟨g,hg⟩:=YQ H z.1;have a6:g∈H1:=(by change QuotientGroup.mk' H g∈Z1;rw[hg];exact Zf z.1);have a9:g∈H:=a8.symm▸a6;have hz1:z.1=1:=hg▸(YP g).mpr a9;have:z=1:=YR hz1;rw[this,orderOf_one] at hz;exact hp.out.ne_one hz.symm
  have W:H1=⊤:=(by by_contra hne1;have hle:=V H1 ((Set.Finite.mem_toFinset _).mpr ⟨E.1.trans U,hne1⟩);omega);have X:Z1=⊤:=(by rw[eq_top_iff];intro y _;obtain⟨g,rfl⟩:=YQ H y;exact(W.symm▸YX g:g∈H1));rw[<-YY,<-X,Z4];exact(Subgroup.orderOf_coe z).trans hz
 have hQcyc:IsCyclic (L⧸H):=isCyclic_of_prime_card J
 have a1:X0 L p≤H:=by
  rw[X0,Zo];rintro _ (⟨l,rfl⟩|⟨a,b,rfl⟩)
  . apply(YP (l^p)).mp
    change QuotientGroup.mk' H (l^p)=1;rw[Zz,<-J];exact pow_card_eq_one'
  . apply(YP (a*b*a⁻¹*b⁻¹)).mp
    change QuotientGroup.mk' H (a*b*a⁻¹*b⁻¹)=1;simp only[Zw,Zx];rw[mul_comm' (QuotientGroup.mk' H a) (QuotientGroup.mk' H b)];group
 apply E.2;rw[eq_top_iff];intro l _;obtain⟨k,b0,b1⟩:=hsurj l;have h1:l=k*(k⁻¹*l):=by group
 rw[h1];exact H.mul_mem (E.1 b0) (a1 b1)
lemma XE {L:Type*}[Group L][Finite L][Qr L]{p:ℕ}[Fact p.Prime](E:IsPGroup p L):X0 L p≠⊤:=by
 intro htop
 have hbot:(⊥:Qo L)=⊤:=Xx E ⊥ (λl =>
  ⟨1,Subgroup.one_mem ⊥,htop.symm▸YX _⟩)
 obtain⟨x,hx⟩:=exists_ne (1:L);exact hx (Zp.mp (hbot.symm▸YX x))
lemma Y2 {H V:Type*}[Group H][Qq H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(E:H)(c3:∀v:V,v^5=1)(b6:Function.Injective act)(hox:orderOf E=9)(d1:∀v:V,act E v=v->v=1)(N:Qo H)(d2:IsPGroup 2 N)(U:Qo H)(d3:U≤N)(b7:∀u∈U,E*u*E⁻¹∈U)(L:∀a∈U,∀b∈U,a*b=b*a)(a4:∀u∈U,u^2=1):∀u∈U,E^3*u=u*E^3:=by
 classical
 let z:H:=E^3;have hx9:E^9=1:=hox▸Zu E;have hz3:z^3=1:=by dsimp[z];rw[<-ZO];exact hx9
 have hxz:E*z=z*E:=by dsimp[z];rw[<-ZE,<-ZD]
 have a8:∀u∈U,z*u*z⁻¹∈U:=λu hu=>by
  dsimp[z];rw[show E^3=E*(E*E) by rw[ZE,ZC]];have h1:=b7 u hu;have h2:=b7 _ h1;have h3:=b7 _ h2;simpa[ZA] using h3
 let φ:U→*U :=
  { toFun:=λu=>⟨z*u.1*z⁻¹*u.1⁻¹,U.mul_mem (a8 u.1 u.2) (U.inv_mem u.2)⟩
    map_one':=YR (by simp)
    map_mul':=λa b=>Subtype.ext (by
     have c4:=L (z*b.1*z⁻¹) (a8 b.1 b.2) a.1⁻¹ (U.inv_mem a.2);have a9:=L b.1⁻¹ (U.inv_mem b.2) a.1⁻¹ (U.inv_mem a.2)
     change z*(a.1*b.1)*z⁻¹*(a.1*b.1)⁻¹ =
      (z*a.1*z⁻¹*a.1⁻¹)*(z*b.1*z⁻¹*b.1⁻¹)
     calc z*(a.1*b.1)*z⁻¹*(a.1*b.1)⁻¹=(z*a.1*z⁻¹)*(z*b.1*z⁻¹)*(b.1⁻¹*a.1⁻¹):=by group
      _=(z*a.1*z⁻¹)*(z*b.1*z⁻¹)*(a.1⁻¹*b.1⁻¹):=by rw[a9]
      _=(z*a.1*z⁻¹)*((z*b.1*z⁻¹)*a.1⁻¹)*b.1⁻¹:=by group
      _=(z*a.1*z⁻¹)*(a.1⁻¹*(z*b.1*z⁻¹))*b.1⁻¹:=by rw[c4]
      _=(z*a.1*z⁻¹*a.1⁻¹)*(z*b.1*z⁻¹*b.1⁻¹):=by group) }
 let X:Qo H:=φ.range.map U.subtype;have J:X≤U:=by rintro _ ⟨u,_,rfl⟩;exact u.2
 have b0:X=⊥:=by
  by_contra hU1ne;haveI:Qq X:=Fintype.ofFinite X
  have b1:IsPGroup 2 X:=d2.of_injective (Subgroup.inclusion (J.trans d3))
   (Subgroup.inclusion_injective _)
  have b8:∀u∈X,E*u*E⁻¹∈X:=by
   rintro _ ⟨_,⟨u,rfl⟩,rfl⟩;refine⟨φ ⟨E*u.1*E⁻¹,b7 u.1 u.2⟩,⟨_,rfl⟩,?_⟩
   change z*(E*u.1*E⁻¹)*z⁻¹*(E*u.1*E⁻¹)⁻¹ =
    E*(z*u.1*z⁻¹*u.1⁻¹)*E⁻¹
   calc z*(E*u.1*E⁻¹)*z⁻¹*(E*u.1*E⁻¹)⁻¹=(z*E)*u.1*(z*E)⁻¹*(E*u.1⁻¹*E⁻¹):=by group
    _=(E*z)*u.1*(E*z)⁻¹*(E*u.1⁻¹*E⁻¹):=by rw[hxz]
    _=E*(z*u.1*z⁻¹*u.1⁻¹)*E⁻¹:=by group
  have a1:∀u∈X,E⁻¹*u*E∈X:=by
   intro u hu
   have b2:∀m:ℕ,∀w∈X,E^m*w*(E^m)⁻¹∈X:=λm=>by
    induction m with
    | zero=>intro w hw;simpa using hw
    | succ m ih=>intro w hw;simpa[ZE,ZA] using b8 _ (ih w hw)
   have d4:E⁻¹=E^8:=ZS (by rw[<-ZE,hx9]);have h1:=b2 8 u hu;rwa[<-d4,ZL] at h1
  have a6:∀w∈X,z*w*z⁻¹=w->w=1:=by
   rintro _ ⟨_,⟨u,rfl⟩,rfl⟩ hfix;let w:H:=z*u.1*z⁻¹*u.1⁻¹;have hw1:z*w*z⁻¹=w:=hfix
   have hw2:z^2*w*(z^2)⁻¹=w:=by
    rw[ZC];calc z*z*w*(z*z)⁻¹=z*(z*w*z⁻¹)*z⁻¹:=by group
     _=w:=by rw[hw1,hw1]
   have hprod1:w*(z*w*z⁻¹)*(z^2*w*(z^2)⁻¹)=1:=by
    let u0:=u.1;let u1:=z*u0*z⁻¹;let Y:=z^2*u0*(z^2)⁻¹;have b9:u1∈U:=a8 u0 u.2
    have hu2:Y∈U:=by
     have h1:z*u1*z⁻¹∈U:=a8 u1 b9;have heq:z*u1*z⁻¹=Y:=(by dsimp[u1,Y];rw[ZC];group);rwa[<-heq]
    have d5:z*w*z⁻¹=Y*u1⁻¹:=by dsimp[w,u0,u1,Y];rw[ZC];group
    have c5:z^2*w*(z^2)⁻¹=u0*Y⁻¹:=by
     dsimp[w,u0,Y];have h3:z^2*(z*u0*z⁻¹)*(z^2)⁻¹=z^3*u0*(z^3)⁻¹:=by rw[show z^3=z^2*z by rw[ZD]];group
     calc z^2*(z*u0*z⁻¹*u0⁻¹)*(z^2)⁻¹=(z^2*(z*u0*z⁻¹)*(z^2)⁻¹)*(z^2*u0*(z^2)⁻¹)⁻¹:=by group
      _=u0*Y⁻¹:=by rw[h3,hz3];dsimp[Y];group
    rw[d5,c5];change(u1*u0⁻¹)*(Y*u1⁻¹)*(u0*Y⁻¹)=1;have d6:=L Y hu2 u1⁻¹ (U.inv_mem b9);have d7:=L (u0⁻¹) (U.inv_mem u.2) (Y*u1⁻¹) (U.mul_mem hu2 (U.inv_mem b9))
    calc (u1*u0⁻¹)*(Y*u1⁻¹)*(u0*Y⁻¹)=u1*(u0⁻¹*(Y*u1⁻¹))*u0*Y⁻¹:=by group
     _=u1*((Y*u1⁻¹)*u0⁻¹)*u0*Y⁻¹:=by rw[d7]
     _=u1*(Y*u1⁻¹)*Y⁻¹:=by group
     _=u1*(u1⁻¹*Y)*Y⁻¹:=by rw[d6]
     _=1:=by group
   rw[hw1,hw2,<-ZC,<-ZD] at hprod1;have c6:w^2=1:=a4 w (U.mul_mem (a8 u.1 u.2) (U.inv_mem u.2))
   calc w=w^3*(w^2)⁻¹:=by group
    _=1:=by rw[hprod1,c6];group
  obtain⟨χ,c9,v,d9,d0⟩:=Xv act b6 c3 X b1 hU1ne
   (λa ha b hb=>L a (J ha) b (J hb)) (λu hu=>a4 u (J hu))
  have W:∀u∈X,z⁻¹*u*z∈X:=by
   intro u hu;have d8:z⁻¹=E^6:=ZS (by dsimp[z];rw[<-ZM,hx9])
   have b2:∀m:ℕ,∀w∈X,E^m*w*(E^m)⁻¹∈X:=λm=>by
    induction m with
    | zero=>intro w hw;simpa using hw
    | succ m ih=>intro w hw;simpa[ZE,ZA] using b8 _ (ih w hw)
   have h1:=b2 6 u hu;rwa[<-d8,ZL] at h1
  have a0:∀r:ℕ,∀w∈X,E⁻¹^r*w*E^r∈X:=λr=>by
   induction r with
   | zero=>intro w hw;simpa using hw
   | succ r ih =>
    intro w hw;have h1:=a1 _ (ih w hw);rw[ZE,ZD];simpa[ZA] using h1
  have c0:∀k:ℕ,0<k->k<9 →
   ∃u:X,χ ⟨E⁻¹^k*u.1*E^k,a0 k u.1 u.2⟩≠χ u:=by
   intro k hk0 hk9
   by_contra! hall
   have c1:∀j:ℕ,∀u:X,χ ⟨E⁻¹^(k*j)*u.1*E^(k*j),a0 (k*j) u.1 u.2⟩=χ u:=by
    intro j
    induction j with
    | zero=>intro u;simp
    | succ j ih =>
     intro u;have b3:=hall ⟨E⁻¹^(k*j)*u.1*E^(k*j),a0 (k*j) u.1 u.2⟩;rw[ih u] at b3
     convert b3 using 2;apply YR
     change E⁻¹^(k*(j+1))*u.1*E^(k*(j+1)) =
      E⁻¹^k*(E⁻¹^(k*j)*u.1*E^(k*j))*E^k
     have a2:E⁻¹^(k*j)*E⁻¹^k=E⁻¹^k*E⁻¹^(k*j):=(by rw[<-ZM,<-ZM,add_comm]);rw[mul_add,ZG,ZM,ZM,a2];group
   have c2:∃j:ℕ,(k*j) % 9=3:=by
    interval_cases k
    . exact⟨3,by decide⟩
    . exact⟨6,by decide⟩
    . exact⟨1,by decide⟩
    . exact⟨3,by decide⟩
    . exact⟨6,by decide⟩
    . exact⟨2,by decide⟩
    . exact⟨3,by decide⟩
    . exact⟨6,by decide⟩
   obtain⟨j,hj⟩:=c2
   have a5:E^(k*j)=z:=by
    dsimp[z];have hdiv:=Qb (k*j) 9
    conv_lhs=>rw[<-hdiv,ZM,ZO,hx9,ZZ,ZF,hj]
   have b4:E⁻¹^(k*j)=z⁻¹:=by rw[Q6,a5]
   have a3:∀u:X,χ ⟨z⁻¹*u.1*z,W u.1 u.2⟩=χ u:=by
    intro u;have h0:=c1 j u
    convert h0 using 2;apply YR;change z⁻¹*u.1*z=E⁻¹^(k*j)*u.1*E^(k*j);rw[a5,b4]
   let ψ:X->X:=λu=>⟨z⁻¹*u.1*z*u.1⁻¹,X.mul_mem (W u.1 u.2) (X.inv_mem u.2)⟩
   have b5:Function.Injective ψ:=by
    intro a b hab;have c7:z⁻¹*a.1*z*a.1⁻¹=z⁻¹*b.1*z*b.1⁻¹:=Zv Subtype.val hab
    have hfix:z*(a.1*b.1⁻¹)*z⁻¹=a.1*b.1⁻¹:=by
     have h1:z⁻¹*(a.1*b.1⁻¹)*z=a.1*b.1⁻¹:=by
      have a9:=L (b.1⁻¹*a.1) (U.mul_mem (U.inv_mem (J b.2)) (J a.2))
       (z⁻¹*b.1*z)⁻¹ (U.inv_mem (J (W b.1 b.2)))
      calc z⁻¹*(a.1*b.1⁻¹)*z=(z⁻¹*a.1*z*a.1⁻¹)*a.1*(z⁻¹*b.1⁻¹*z):=by group
       _=(z⁻¹*b.1*z*b.1⁻¹)*a.1*(z⁻¹*b.1⁻¹*z):=by rw[c7]
       _=(z⁻¹*b.1*z)*(b.1⁻¹*a.1)*(z⁻¹*b.1*z)⁻¹:=by group
       _=(z⁻¹*b.1*z)*(z⁻¹*b.1*z)⁻¹*(b.1⁻¹*a.1):=by rw[ZA,a9,<-ZA]
       _=b.1⁻¹*a.1:=by group
       _=a.1*b.1⁻¹:=L b.1⁻¹ (U.inv_mem (J b.2)) a.1 (J a.2)
     calc z*(a.1*b.1⁻¹)*z⁻¹=z*(z⁻¹*(a.1*b.1⁻¹)*z)*z⁻¹:=by rw[h1]
      _=a.1*b.1⁻¹:=by group
    have h1:=a6 (a.1*b.1⁻¹) (X.mul_mem a.2 (X.inv_mem b.2)) hfix;exact YR (ZW.mp h1)
   have a7:=Finite.injective_iff_surjective.mp b5;apply c9;ext u;obtain⟨a,rfl⟩:=a7 u;have heq:ψ a=⟨z⁻¹*a.1*z,W a.1 a.2⟩*a⁻¹:=YR rfl;rw[heq,Zw,a3 a,Zx,ZH];rfl
  have c8:=Y7 act c3 X b1 a1 (by decide:0<9) χ d9 d0 c0;apply c8;apply d1;rw[map_prod]
  have hterm (k:Fin 9):act E (act (E^(k:ℕ)) v)=act (E^(((k+1:Fin 9):ℕ))) v:=by
   rw[<-YS,<-Zw,<-ZE];have hk:((k+1:Fin 9):ℕ)=((k:ℕ)+1) % 9:=rfl;rw[hk];by_cases hlt:(k:ℕ)+1<9
   . rw[Nat.mod_eq_of_lt hlt]
   . have heq:(k:ℕ)+1=9:=by omega
     rw[heq,Nat.mod_self,hx9,Q1]
  simp_rw[hterm]
  exact Equiv.prod_comp (Equiv.addRight (1:Fin 9)) (λk:Fin 9=>act (E^(k:ℕ)) v)
 intro u hu;have hmem:z*u*z⁻¹*u⁻¹∈X:=⟨φ ⟨u,hu⟩,⟨⟨u,hu⟩,rfl⟩,rfl⟩;rw[b0] at hmem;exact Zs.mp (ZW.mp hmem)
lemma Ye {H V:Type*}[Group H][Qq H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(E:H)(a9:∀v:V,v^5=1)(X:Function.Injective act)(a6:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(hox:orderOf E=9)(a1:Nat.card (Subgroup.centralizer ({E}:Set H))≤9)(b4:∀v:V,act E v=v->v=1)(N:Qo H)[hNn:N.Normal](a2:IsPGroup 2 N)(b5:N≠⊥):∀v:V,act (E^3) v=v->v=1:=by
 classical
 let z:H:=E^3;have hx9:E^9=1:=hox▸Zu E
 have a7:Subgroup.centralizer ({E}:Set H)=Subgroup.zpowers E :=
  (YZ
   (Za.mpr (YV.mpr rfl))
   (by rw[Z4,hox];exact a1)).symm
 have b6:∀n∈N,E*n*E⁻¹=n->n=1:=by
  intro n hn hfix
  have b7:n∈Subgroup.centralizer ({E}:Set H) :=
   YV.mpr (Zs.mp hfix).symm
  rw[a7] at b7;have c9:orderOf n∣9:=(by have:=ZX (⟨n,b7⟩:Subgroup.zpowers E);rwa[Ze,Z4,hox] at this);obtain⟨r,hr⟩:=a2.exists_card_eq;have d0:orderOf n∣2^r:=(by have:=ZX (⟨n,hn⟩:N);rwa[Ze,hr] at this);have hcop:Qu 9 (2^r):=(by decide:Qu 9 2).pow_right r;exact Zt.mp (Q9.mp (hcop▸Qe c9 d0))
 have:Qr N:=N.nontrivial_iff_ne_bot.mpr b5
 let W:Qo H :=
  { carrier:={g|g∈N/\(∀n∈N,n*g=g*n)/\g^2=1}
    one_mem':=⟨N.one_mem,λ_ _=>by simp,ZZ 2⟩
    mul_mem':=λ{a b} ha hb=>⟨N.mul_mem ha.1 hb.1,
     λn hn=>by rw[<-ZA,ha.2.1 n hn,ZA,hb.2.1 n hn,<-ZA],
     by rw[(show Qs a b from hb.2.1 a ha.1).mul_pow,ha.2.2,hb.2.2,ZF]⟩
    inv_mem':=λ{a} ha=>⟨N.inv_mem ha.1,λn hn=>by
     calc n*a⁻¹=a⁻¹*(a*n)*a⁻¹:=by group
      _=a⁻¹*(n*a)*a⁻¹:=by rw[ha.2.1 n hn]
      _=a⁻¹*n:=by group,
     by rw[Q6,ha.2.2,inv_one]⟩ }
 have b0:W.Normal:=⟨λa ha g=>⟨hNn.conj_mem a ha.1 g,
  λn hn=>by
   have hn':g⁻¹*n*g∈N:=(by simpa[ZL] using hNn.conj_mem n hn g⁻¹);have h1:=ha.2.1 (g⁻¹*n*g) hn'
   calc n*(g*a*g⁻¹)=g*((g⁻¹*n*g)*a)*g⁻¹:=by group
    _=g*(a*(g⁻¹*n*g))*g⁻¹:=by rw[h1]
    _=g*a*g⁻¹*n:=by group,
  by rw[conj_pow,ha.2.2,ZG,ZH]⟩⟩
 have L:∀a∈W,∀b∈W,a*b=b*a:=λa ha b hb=>hb.2.1 a ha.1
 have b8:W≠⊥:=by
  have d1:=a2.center_nontrivial;letI:Fact (Qt 2):=⟨Z3⟩
  have d2:2∣Nat.card (Subgroup.center N) :=
   (a2.to_subgroup (Subgroup.center N)).card_eq_or_dvd.resolve_left
    (λh1=>(ZY.mpr (Zm.mp h1).1) d1)
  obtain⟨w0,c6⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center N) 2 d2;intro hb
  have b9:w0.1.1∈W:=⟨w0.1.2,λn hn =>
   Zv Subtype.val (YU.mp w0.2 ⟨n,hn⟩),
   by have:=Zv (λu:Subgroup.center N=>u.1.1) (c6▸Zu w0);simpa using this⟩
  rw[hb] at b9;have:w0=1:=YR (YR b9);rw[this,orderOf_one] at c6;omega
 have c0:∀w∈W,z*w=w*z :=
  Y2 act E a9 X hox b4 N a2 W (λ_ h=>h.1)
   (λw hw=>b0.conj_mem w hw E) L (λ_ h=>h.2.2)
 have a3:∀v:V,(∀w∈W,act w v=v)->v=1:=by
  let S:Qo V :=
   { carrier:={v|∀w∈W,act w v=v}
     one_mem':=λ_ _=>Zy _
     mul_mem':=λ{a b} ha hb w hw=>by rw[Zw,ha w hw,hb w hw]
     inv_mem':=λ{a} ha w hw=>by rw[Zx,ha w hw] }
  have b1:∀g:H,∀v∈S,act g v∈S:=by
   intro g v hv w hw;have h1:g⁻¹*w*g∈W:=(by simpa[ZL] using b0.conj_mem w hw g⁻¹);have h2:=hv _ h1;have h3:w*g=g*(g⁻¹*w*g):=(by group);rw[<-YS,<-Zw,h3,Zw,YS,h2]
  rcases a6 S b1 with hbot|htop
  . intro v hv;exact Zp.mp (hbot▸(hv:v∈S))
  . exfalso
    have:Qr W:=W.nontrivial_iff_ne_bot.mpr b8;obtain⟨w,hw1⟩:=exists_ne (1:W);apply hw1;apply YR;apply X;ext v;have h1:act w.1 v=v:=(htop.symm▸YX v:v∈S) w.1 w.2;rw[OneMemClass.coe_one,Zy];exact h1
 let Cz:Qo V :=
  { carrier:={v|act z v=v}
    one_mem':=Zy _
    mul_mem':=λ{a b} ha hb=>by change act z (a*b)=a*b;rw[Zw,ha,hb]
    inv_mem':=λ{a} ha=>by change act z a⁻¹=a⁻¹;rw[Zx,ha] }
 have a4:Cz=⊥:=by
  by_contra hCzne;have b2:∀w∈W,∀v∈Cz,act w v∈Cz:=(by intro w hw v hv;change act z (act w v)=act w v;rw[<-YS,<-Zw,c0 w hw,Zw,YS,hv]);obtain⟨χ,v,c7,c8,a8⟩:=XR act a9 W L (λ_ h=>h.2.2) Cz hCzne b2;have c1:χ≠1:=(by intro h1;apply c8;apply a3 v;intro w hw;have:=a8 ⟨w,hw⟩;rw[h1] at this;simpa using this);haveI:Qq W:=Fintype.ofFinite W;have d3:IsPGroup 2 W:=a2.of_injective (Subgroup.inclusion (λ_ h=>h.1)) (Subgroup.inclusion_injective _)
  have J:∀w∈W,E⁻¹*w*E∈W:=λw hw=>by
   simpa[ZL] using b0.conj_mem w hw E⁻¹
  have Y:∀j:ℕ,∀w∈W,E⁻¹^j*w*E^j∈W:=λj=>by
   induction j with
   | zero=>intro w hw;simpa using hw
   | succ j ih =>
    intro w hw;have h1:=J _ (ih w hw);rw[ZE,ZD];simpa[ZA] using h1
  have b3:∀k:ℕ,0<k->k<3 →
   ∃u:W,χ ⟨E⁻¹^k*u.1*E^k,Y k u.1 u.2⟩≠χ u:=by
   intro k hk0 hk3
   by_contra! hall
   have U:∀u:W,χ ⟨E⁻¹*u.1*E,J u.1 u.2⟩=χ u:=by
    interval_cases k
    . intro u;simpa using hall u
    . intro u
      have h1:=hall u;have h2:=hall ⟨E⁻¹^2*u.1*E^2,Y 2 u.1 u.2⟩;rw[h1] at h2
      convert h2 using 2;apply YR
      have c2:E⁻¹^4*u.1*E^4=E⁻¹*u.1*E:=by
       rw[Q6,show E^4=z*E by dsimp[z];rw[ZD]]
       calc (z*E)⁻¹*u.1*(z*E)=E⁻¹*(z⁻¹*u.1*z)*E:=by group
        _=E⁻¹*u.1*E:=by
         have:z⁻¹*u.1*z=u.1:=by
          calc z⁻¹*u.1*z=z⁻¹*(u.1*z):=by group
           _=z⁻¹*(z*u.1):=by rw[c0 u.1 u.2]
           _=u.1:=by group
         rw[this]
      change E⁻¹*u.1*E=E⁻¹^2*(E⁻¹^2*u.1*E^2)*E^2;rw[<-c2,show (4:ℕ)=2+2 by rfl,ZM,ZM];group
   let ψ:W->W:=λu=>⟨E⁻¹*u.1*E*u.1⁻¹,W.mul_mem (J u.1 u.2) (W.inv_mem u.2)⟩
   have a5:Function.Injective ψ:=by
    intro a b hab;have c3:E⁻¹*a.1*E*a.1⁻¹=E⁻¹*b.1*E*b.1⁻¹:=Zv Subtype.val hab
    have hfix:E*(a.1*b.1⁻¹)*E⁻¹=a.1*b.1⁻¹:=by
     have h1:E⁻¹*(a.1*b.1⁻¹)*E=a.1*b.1⁻¹:=by
      have c4:=L (b.1⁻¹*a.1) (W.mul_mem (W.inv_mem b.2) a.2)
       (E⁻¹*b.1*E)⁻¹ (W.inv_mem (J b.1 b.2))
      calc E⁻¹*(a.1*b.1⁻¹)*E=(E⁻¹*a.1*E*a.1⁻¹)*a.1*(E⁻¹*b.1⁻¹*E):=by group
       _=(E⁻¹*b.1*E*b.1⁻¹)*a.1*(E⁻¹*b.1⁻¹*E):=by rw[c3]
       _=(E⁻¹*b.1*E)*(b.1⁻¹*a.1)*(E⁻¹*b.1*E)⁻¹:=by group
       _=(E⁻¹*b.1*E)*(E⁻¹*b.1*E)⁻¹*(b.1⁻¹*a.1):=by rw[ZA,c4,<-ZA]
       _=b.1⁻¹*a.1:=by group
       _=a.1*b.1⁻¹:=L b.1⁻¹ (W.inv_mem b.2) a.1 a.2
     calc E*(a.1*b.1⁻¹)*E⁻¹=E*(E⁻¹*(a.1*b.1⁻¹)*E)*E⁻¹:=by rw[h1]
      _=a.1*b.1⁻¹:=by group
    exact YR (ZW.mp (b6 (a.1*b.1⁻¹) (N.mul_mem a.2.1 (N.inv_mem b.2.1)) hfix))
   have a0:=Finite.injective_iff_surjective.mp a5;apply c1;ext u;obtain⟨a,rfl⟩:=a0 u;have heq:ψ a=⟨E⁻¹*a.1*E,J a.1 a.2⟩*a⁻¹:=YR rfl;rw[heq,Zw,U a,Zx,ZH];rfl
  have c5:=Y7 act a9 W d3 J (by decide:0<3) χ c8 a8 b3;apply c5;apply b4;rw[map_prod]
  have hterm (k:Fin 3):act E (act (E^(k:ℕ)) v)=act (E^(((k+1:Fin 3):ℕ))) v:=by
   rw[<-YS,<-Zw,<-ZE];have hk:((k+1:Fin 3):ℕ)=((k:ℕ)+1) % 3:=rfl;rw[hk];fin_cases k
   . rfl
   . rfl
   . change act z v=act (E^0) v
     rw[Q1,Zy,YT];exact c7
  simp_rw[hterm]
  exact Equiv.prod_comp (Equiv.addRight (1:Fin 3)) (λk:Fin 3=>act (E^(k:ℕ)) v)
 intro v hv;exact Zp.mp (a4▸(hv:v∈Cz))
lemma XV {A:Type*}[Group A][Qq A][Qr A](ax az:Qp A)(a8:∀y:A,ax (ax (ax y))=az y)(a3:∀y:A,az (az (az y))=y)(V:∀y:A,az y=y->y=1):9∣Nat.card A-1:=by
 have E:ax^3=az:=by ext y;rw[show (3:ℕ)=1+(1+1) by rfl,ZM,ZM,ZN,YS,YS];exact a8 y
 have a9:ax^9=1:=by
  ext y;rw[show (9:ℕ)=3*3 by rfl,ZO,E,
   show (3:ℕ)=1+(1+1) by rfl,ZM,ZM,ZN,YS,YS]
  exact a3 y
 have W:az≠1:=by intro h1;obtain⟨y,hy1⟩:=exists_ne (1:A);exact hy1 (V y (by rw[h1];rfl))
 have L:orderOf ax=9:=by
  have hd:orderOf ax∣9:=Zr a9;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd;interval_cases k
  . exfalso;apply W
    have h1:ax=1:=Zt.mp (by simpa using hk);rw[<-E,h1,ZZ]
  . exfalso;apply W
    rw[<-E];exact(by simpa using hk)▸Zu ax
  . simpa using hk
 let X:=Subgroup.zpowers ax;let J:={y:A // y≠1}
 letI:MulAction X J :=
  { smul:=λg y=>⟨g.1 y.1,λh0=>y.2 (by
     have:=Zv g.1.symm h0;simpa using this)⟩
    one_smul:=λy=>YR rfl
    mul_smul:=λg1 g2 y=>YR rfl }
 have a4:∀y:J,MulAction.stabilizer X y=⊥:=by
  intro y;rw[eq_bot_iff];intro g hg;by_contra hg1;have a5:orderOf g∣9:=by have:=ZX g;rwa[Z4,L] at this
  have a6:3∣orderOf g:=by
   obtain⟨m,_,hm⟩:=(Q8 Nat.prime_three (m:=2)).mp a5
   cases m with
   | zero=>exact(hg1 (Zt.mp (by simpa using hm))).elim
   | succ m'=>rw[hm,ZE];exact dvd_mul_right 3 _
  obtain⟨j,hj⟩:=a6;let g3:=g^j;have a1:g3∈MulAction.stabilizer X y:=Subgroup.pow_mem _ hg j
  have Y:orderOf g3=3:=by
   have b0:j≠0:=λh0=>by rw[h0,mul_zero] at hj;exact(orderOf_pos g).ne' hj
   dsimp[g3];rw[orderOf_pow_of_dvd b0 (hj▸dvd_mul_left j 3),hj,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero b0)]
  obtain⟨i,hi⟩:=g3.2;change ax^i=g3.1 at hi;let r:=(i % 9).toNat;have hr:ax^i=ax^r:=(by rw[<-ZP,Int.toNat_of_nonneg (Int.emod_nonneg i (by decide))];exact zpow_eq_zpow_iff_modEq.mpr (by rw[L];exact(Int.mod_modEq i 9).symm));rw[hr] at hi;have a7:ax^(3*r)=1:=(by rw[ZB,ZO,hi];exact Zv Subtype.val (Y▸Zu g3));have h9div:9∣3*r:=L▸Zr a7;have hrlt:r<9:=(by dsimp[r];omega);have U:g3.1 y.1=y.1:=Zv Subtype.val a1
  have a2:az y.1=y.1:=by
   interval_cases r<;>try omega
   . exfalso;simp only[Q1] at hi
     have:g3=1:=YR hi.symm;rw[this,orderOf_one] at Y;omega
   . rw[<-hi,E] at U;exact U
   . rw[<-hi,show (6:ℕ)=3+3 by rfl,ZM,E,YS] at U
     have h0:=Zv az U;rw[a3] at h0;exact h0.symm
  exact y.2 (V y.1 a2)
 classical
 haveI:Qq X:=Fintype.ofFinite X;haveI:Qq J:=Fintype.ofFinite J;haveI:Qq (MulAction.orbitRel.Quotient X J):=Fintype.ofFinite _
 have a0:Fintype.card J=Nat.card A-1:=by
  rw[Fintype.card_subtype_compl,show Fintype.card {y:A // y=1}=1 from Fintype.card_unique,
   Z5]
 rw[<-a0,<-Finset.card_univ]
 have hsum:=Finset.card_eq_sum_card_fiberwise (f:=Quotient.mk (MulAction.orbitRel X J))
  (s:=(Finset.univ:Finset J)) (t:=Finset.univ) (λ_ _=>Qi _)
 have b1:∀q:MulAction.orbitRel.Quotient X J,
  (Finset.univ.filter (λy:J=>Quotient.mk (MulAction.orbitRel X J) y=q)).card=9:=by
  intro q;obtain⟨y0,rfl⟩:=Quotient.exists_rep q
  let e:{y:J // Quotient.mk (MulAction.orbitRel X J) y=Quotient.mk (MulAction.orbitRel X J) y0} ≃
   MulAction.orbit X y0 :=
   { toFun:=λy=>⟨y.1,Quotient.exact y.2⟩
     invFun:=λy=>⟨y.1,Quotient.sound y.2⟩
     left_inv:=λ_=>rfl
     right_inv:=λ_=>rfl }
  have h1:(Finset.univ.filter (λy:J=>Quotient.mk (MulAction.orbitRel X J) y =
   Quotient.mk (MulAction.orbitRel X J) y0)).card=Nat.card (MulAction.orbit X y0):=by
   rw[<-Fintype.card_subtype,<-Z5,Qc e]
  rw[h1,Qc (MulAction.orbitEquivQuotientStabilizer X y0),a4 y0];have h2:=YW (⊥:Qo X);rw[Subgroup.card_bot,ZG,Z4,L] at h2;exact h2.symm
 rw[hsum]
 simp_rw[b1,Finset.sum_const,Finset.card_univ,smul_eq_mul]
 exact dvd_mul_left 9 _
lemma Ym {H V:Type*}[Group H][Qq H][CommGroup V][Qq V](act:H→*Qp V)(z:H)(hz3:z^3=1)(j3:∀v:V,v^5=1)(j4:∀v:V,act z v=v->v=1)(L:Qo H)(j5:∀l∈L,z*l*z⁻¹∈L)(M0:Qo L)[hM0n:M0.Normal](f8:M0=X0 L 2)(M:Qo H)(g7:M=M0.map L.subtype)(k5:∀m∈M,z*m=m*z)(b5:∀m∈M,∀l∈L,l*m=m*l)(c0:∀a b:L⧸M0,a*b=b*a)(E:Qp L)(a9:∀l:L,(E l).1=z*l.1*z⁻¹)(az:Qp (L⧸M0))(b9:∀l:L,az (QuotientGroup.mk' M0 l)=QuotientGroup.mk' M0 (E l))(e6:∀y:L⧸M0,az y=y->y=1)(L':Qo H)(χ:L'→*ℤˣ)(Y:Qo V)(e7:Y≠⊥)(a3:∀l∈L,∀v∈Y,act l v∈Y)(b2:∀v∈Y,act z v∈Y)(a6:∀v∈Y,∀c:L',act c.1 v=v^(χ c:ℤ))(a1:L->L->L')(a2:∀u v:L,(a1 u v).1=u.1*v.1*u.1⁻¹*v.1⁻¹)(B:L->L->ℤˣ)(b3:∀u v:L,B u v=χ (a1 u v))(c1:∀u:L,B u u=1)(U:∀u1 u2 v:L,B (u1*u2) v=B u1 v*B u2 v)(a0:∀u v:L,B u v=B v u)(W:∀u v1 v2:L,B u (v1*v2)=B u v1*B u v2)(d4:∀u v:L,B (E u) (E v)=B u v)(c2:∃u v:L,B u v≠1)(R0:Qo L)(X:∀u:L,u∈R0<->∀v:L,B u v=1)(a7:M0≤R0)(d5:4<Nat.card (L⧸R0)):False:=by
 let qM:=QuotientGroup.mk' M0
 have g6:∀u:L,E (E (E u))=u:=λu=>YR (by
  rw[a9,a9,a9];have h1:z*(z*(z*u.1*z⁻¹)*z⁻¹)*z⁻¹=z^3*u.1*(z^3)⁻¹:=by rw[ZD,ZC];group
  rw[h1,hz3];group)
 have b0 (w:L):w*E w*E (E w)∈M0:=by
  apply(YP _).mp;apply e6;change az (qM (w*E w*E (E w)))=qM (w*E w*E (E w));rw[Zw,Zw,Zw,Zw,b9,b9,b9,g6]
  calc qM (E w)*qM (E (E w))*qM w=qM w*(qM (E w)*qM (E (E w))):=c0 _ _
   _=qM w*qM (E w)*qM (E (E w)):=by group
 have b6 (v:L):B 1 v=1:=by rw[b3];have:a1 1 v=1:=YR (by rw[a2];simp);rw[this,Zy]
 have b7 (u:L):B u 1=1:=by rw[a0,b6]
 have a4 (x y:L):B x⁻¹ y=(B x y)⁻¹:=by
  have h0:B (x*x⁻¹) y=1:=(by rw[ZH,b6]);rw[U] at h0;exact ZU h0
 have b8 (x y:L):B x y⁻¹=(B x y)⁻¹:=by rw[a0,a4,a0]
 have g8:∃u:L,u∉R0/\B u (E u)=1:=by
  by_contra! hall
  have a5:∀u:L,u∉R0->B u (E u) = -1:=λu hu =>
   (Int.units_eq_one_or (B u (E u))).resolve_left (hall u hu)
  obtain⟨u1,v1,j2⟩:=c2;have j6:u1∉R0:=λh=>j2 ((X u1).mp h v1)
  let ψ:L→*ℤˣ × ℤˣ :=
   { toFun:=λw=>(B u1 w,B (E u1) w)
     map_one':=Prod.ext (b7 u1) (b7 (E u1))
     map_mul':=λa b=>Prod.ext (W u1 a b) (W (E u1) a b) }
  have b1:R0≤ψ.ker:=λw hw=>by
   apply Z7.mpr
   exact Prod.ext
    (by change B u1 w=1;rw[a0];exact(X w).mp hw u1)
    (by change B (E u1) w=1;rw[a0];exact(X w).mp hw (E u1))
  have hker_idx:Nat.card (L⧸ψ.ker)≤4:=by
   change ψ.ker.index≤4;rw[Zk];have hd:=Qa Zl ψ.range.card_subgroup_dvd_card
   have h4:Nat.card (ℤˣ × ℤˣ)=4:=by
    rw[Qd]
    have h2:Nat.card ℤˣ=2:=by
     let e:ℤˣ≃Bool :=
      { toFun:=λu=>decide (u=1)
        invFun:=λb=>if b then 1 else -1
        left_inv:=λu=>by rcases Int.units_eq_one_or u with rfl|rfl<;>decide
        right_inv:=λb=>by cases b<;>decide }
     rw[Qc e,Z5];decide
    rw[h2]
   exact hd.trans h4.le
  have c3:R0<ψ.ker:=Q2 b1 λheq=>by
   rw[heq] at d5;omega
  have f9:∃u2∈ψ.ker,u2∉R0:=(by by_contra! hsub;exact c3.ne (Qf b1 hsub));obtain⟨u2,c6,d3⟩:=f9;have j7:B u1 u2=1:=Zv Prod.fst c6;have c7:B (E u1) u2=1:=Zv Prod.snd c6
  have g9:B u1 (E u2)=1:=by
   have h1:B (E (E u1)) u2=1:=by have h0:B (u1*E u1*E (E u1)) u2=1:=(X _).mp (a7 (b0 u1)) u2;rw[U,U,j7,c7,ZF,ZF] at h0;exact h0
   calc B u1 (E u2)=B (E (E (E u1))) (E u2):=by rw[g6]
    _=B (E (E u1)) u2:=d4 _ _
    _=1:=h1
  have c4:u1*u2∉R0:=λhR=>by
   have h0:=(X _).mp hR (E u1);rw[U,a5 u1 j6,a0 u2 (E u1),c7,ZG] at h0;exact(by decide:(-1:ℤˣ)≠1) h0
  have h0:=a5 (u1*u2) c4
  rw[Zw,U,W,W,a5 u1 j6,g9,
   a0 u2 (E u1),c7,a5 u2 d3] at h0
  exact(by decide:(-1:ℤˣ)*1*(1*-1)≠-1) h0
 obtain⟨u,e4,b4⟩:=g8;let a:L:=u⁻¹*E u
 have d6:a∉R0:=by
  intro k7
  have c8:∀v:L,B u v=B (E u) v:=λv=>by
   have h1:=(X _).mp k7 v;rw[U,a4] at h1;exact inv_mul_eq_one.mp h1
  apply e4;rw[X];intro v;have h0:B (u*E u*E (E u)) v=1:=(X _).mp (a7 (b0 u)) v
  have h2:B (E (E u)) v=B u v:=by
   calc B (E (E u)) v=B (E (E u)) (E (E.symm v)):=by rw[E.apply_symm_apply]
    _=B (E u) (E.symm v):=d4 (E u) (E.symm v)
    _=B u (E.symm v):=(c8 _).symm
    _=B (E u) (E (E.symm v)):=(d4 u (E.symm v)).symm
    _=B (E u) v:=by rw[E.apply_symm_apply]
    _=B u v:=(c8 v).symm
  rw[U,U,<-c8 v,h2] at h0;have hsq:B u v*B u v=1:=Units.ext (Xb (B u v));rw[hsq,ZF] at h0;exact h0
 have J (g1 g2:H) (w:V):act (g1*g2) w=act g1 (act g2 w):=by rw[Zw];rfl
 let c9 (g:H) (hg:∀v∈Y,act g v∈Y) (hgi:∀v∈Y,act g⁻¹ v∈Y):Qp Y :=
  { toFun:=λv=>⟨act g v.1,hg v.1 v.2⟩
    invFun:=λv=>⟨act g⁻¹ v.1,hgi v.1 v.2⟩
    left_inv:=λv=>YR (by change act g⁻¹ (act g v.1)=v.1;rw[<-J,ZI,Zy];rfl)
    right_inv:=λv=>YR (by change act g (act g⁻¹ v.1)=v.1;rw[<-J,ZH,Zy];rfl)
    map_mul':=λv1 v2=>YR (Zw (act g) v1.1 v2.1) }
 have c5:∀v∈Y,act z⁻¹ v∈Y:=by intro v hv;have k6:z⁻¹=z^2:=ZS (by rw[<-ZE,hz3]);rw[k6,ZC,J];exact b2 _ (b2 v hv)
 let yA:Qp Y:=c9 z b2 c5;let a8:Qp Y:=c9 a.1 (a3 a.1 a.2) (a3 a.1⁻¹ (L.inv_mem a.2))
 have d7:¬2∣Nat.card Y:=by intro h2;haveI:Fact (Qt 2):=⟨Z3⟩;obtain⟨v,hv⟩:=exists_prime_orderOf_dvd_card' (G:=Y) 2 h2;have h5:v^5=1:=YR (j3 v.1);have h1:=Zr h5;rw[hv] at h1;omega
 have j8:yA^3=1:=by ext v;change(act z) ((act z) ((act z) v.1))=v.1;rw[<-J,<-J,<-ZC,<-ZD,hz3,Zy];rfl
 have j9:∀v:Y,yA v=v->v=1:=λv hv=>YR (j4 v.1 (Zv Subtype.val hv))
 have e8:a8≠1:=by
  intro h1
  have j0:∃w:L,B a w = -1:=by
   by_contra! hall
   apply d6;rw[X];intro w;exact(Int.units_eq_one_or (B a w)).resolve_right (hall w)
  obtain⟨w,hw⟩:=j0;let wA:Qp Y:=c9 w.1 (a3 w.1 w.2) (a3 w.1⁻¹ (L.inv_mem w.2));have g0:a8*wA*a8⁻¹*wA⁻¹=1:=by rw[h1];group
  have d0:∀v:Y,act (a1 a w).1 v.1=v.1:=λv=>by
   have h0:=Zv (λf:Qp Y=>(f v).1) g0;rw[a2,J,J,J];exact h0
  have:Qr Y:=Y.nontrivial_iff_ne_bot.mpr e7;obtain⟨v,j2⟩:=exists_ne (1:Y);have e9:=d0 v;rw[a6 v.1 v.2 (a1 a w),show (χ (a1 a w):ℤ) = -1 from Zv Units.val (b3 a w▸hw),zpow_neg_one] at e9;have hsq:v.1^2=1:=(by rw[ZC];conv_rhs=>rw[<-ZH v.1];rw[e9]);exact j2 (YR (Xk j3 hsq))
 have f0:a8^2=1:=by
  have ha2:a.1^2=(a1 u (E u)).1:=by
   rw[a2];change(u.1⁻¹*(E u).1)^2=u.1*(E u).1*u.1⁻¹*(E u).1⁻¹;rw[a9];have f1:u.1^2∈M:=g7.symm▸⟨u^2,f8.symm▸Xj 2 u,rfl⟩;have k0:z*u.1^2*z⁻¹=u.1^2:=Zs.mpr (k5 _ f1)
   have d8:(z*u.1*z⁻¹)*u.1^2=u.1^2*(z*u.1*z⁻¹) :=
    b5 _ f1 _ (j5 u.1 u.2)
   have k1:(z*u.1*z⁻¹)^2=u.1^2:=(by rw[conj_pow,k0]);have g3:u.1⁻¹=u.1*(u.1^2)⁻¹:=(by rw[ZC];group);have f4:(z*u.1*z⁻¹)⁻¹=(z*u.1*z⁻¹)*(u.1^2)⁻¹:=by rw[<-k1,ZC];group
   calc (u.1⁻¹*(z*u.1*z⁻¹))^2=u.1⁻¹*(z*u.1*z⁻¹)*u.1⁻¹*(z*u.1*z⁻¹):=by rw[ZC];group
    _=(u.1*(u.1^2)⁻¹)*(z*u.1*z⁻¹)*u.1⁻¹*((z*u.1*z⁻¹)⁻¹*u.1^2):=by rw[<-g3];congr 1;rw[f4];group
    _=u.1*((u.1^2)⁻¹*(z*u.1*z⁻¹))*u.1⁻¹*(z*u.1*z⁻¹)⁻¹*u.1^2:=by group
    _=u.1*((z*u.1*z⁻¹)*(u.1^2)⁻¹)*u.1⁻¹*(z*u.1*z⁻¹)⁻¹*u.1^2:=by
     have:(u.1^2)⁻¹*(z*u.1*z⁻¹)=(z*u.1*z⁻¹)*(u.1^2)⁻¹:=by
      calc (u.1^2)⁻¹*(z*u.1*z⁻¹)=(u.1^2)⁻¹*((z*u.1*z⁻¹)*u.1^2)*(u.1^2)⁻¹:=by group
       _=(u.1^2)⁻¹*(u.1^2*(z*u.1*z⁻¹))*(u.1^2)⁻¹:=by rw[d8]
       _=(z*u.1*z⁻¹)*(u.1^2)⁻¹:=by group
     rw[this]
    _=u.1*(z*u.1*z⁻¹)*u.1⁻¹*(z*u.1*z⁻¹)⁻¹:=by
     have hc1:=b5 (u.1^2) f1 (u.1⁻¹*(z*u.1*z⁻¹)⁻¹) (L.mul_mem (L.inv_mem u.2) (L.inv_mem (j5 u.1 u.2)))
     calc u.1*((z*u.1*z⁻¹)*(u.1^2)⁻¹)*u.1⁻¹*(z*u.1*z⁻¹)⁻¹*u.1^2=u.1*(z*u.1*z⁻¹)*(u.1^2)⁻¹*((u.1⁻¹*(z*u.1*z⁻¹)⁻¹)*u.1^2):=by group
      _=u.1*(z*u.1*z⁻¹)*(u.1^2)⁻¹*(u.1^2*(u.1⁻¹*(z*u.1*z⁻¹)⁻¹)):=by rw[hc1]
      _=u.1*(z*u.1*z⁻¹)*u.1⁻¹*(z*u.1*z⁻¹)⁻¹:=by group
  ext v;change(act a.1) ((act a.1) v.1)=v.1
  rw[<-J,<-ZC,ha2,a6 v.1 v.2 (a1 u (E u)),
   show (χ (a1 u (E u)):ℤ)=1 from Zv Units.val (b3 u (E u)▸b4),ZR]
 have d1:Qs a8 (yA*a8*yA⁻¹):=by
  have g4:B a (E a)=1:=by
   have f6:B u (E (E u))=1:=by
    have h0:B u (u*E u*E (E u))=1:=(by rw[a0];exact(X _).mp (a7 (b0 u)) u);rw[W,W,c1,b4,ZF,ZF] at h0;exact h0
   have d9:B (E u) (E (E u))=1:=(d4 u (E u)).trans b4
   dsimp[a];rw[Zw,Zx,U,W,W,
    a4,b8,a4,b8,b4,f6,c1,d9]
   decide
  ext v;change(act a.1) ((act z) ((act a.1) ((act z⁻¹) v.1)))=(act z) ((act a.1) ((act z⁻¹) ((act a.1) v.1)));rw[<-J,<-J,<-J,<-J,<-J,<-J];have e0:a.1*z*a.1*z⁻¹=(a1 a (E a)).1*(z*a.1*z⁻¹*a.1):=(by rw[a2,a9];group);rw[e0,J];have j1:act (z*a.1*z⁻¹*a.1) v.1∈Y:=(by rw[J,J,J];exact b2 _ (a3 a.1 a.2 _ (c5 _ (a3 a.1 a.2 v.1 v.2))));rw[a6 _ j1 (a1 a (E a)),show (χ (a1 a (E a)):ℤ)=1 from Zv Units.val (b3 a (E a)▸g4),ZR]
 have d2:a8*(yA*a8*yA⁻¹)*(yA^2*a8*(yA^2)⁻¹)=1:=by
  have f7:a.1*(z*a.1*z⁻¹)*(z^2*a.1*(z^2)⁻¹)=1:=by
   have g5:a.1=u.1⁻¹*(z*u.1*z⁻¹):=(by change u.1⁻¹*(E u).1=_;rw[a9]);rw[g5];have k2:z*(z*u.1*z⁻¹)*z⁻¹=z^2*u.1*(z^2)⁻¹:=by rw[ZC];group
   have k3:z^2*(z*u.1*z⁻¹)*(z^2)⁻¹=u.1:=by
    have h1:z^2*(z*u.1*z⁻¹)*(z^2)⁻¹=z^3*u.1*(z^3)⁻¹:=(by rw[show z^3=z^2*z by rw[ZD]];group);rw[h1,hz3];group
   calc (u.1⁻¹*(z*u.1*z⁻¹))*(z*(u.1⁻¹*(z*u.1*z⁻¹))*z⁻¹)*(z^2*(u.1⁻¹*(z*u.1*z⁻¹))*(z^2)⁻¹)=u.1⁻¹*(z*u.1*z⁻¹)*(z*u.1⁻¹*z⁻¹)*(z*(z*u.1*z⁻¹)*z⁻¹)*(z^2*u.1⁻¹*(z^2)⁻¹)*(z^2*(z*u.1*z⁻¹)*(z^2)⁻¹):=by group
    _=u.1⁻¹*(z*u.1*z⁻¹)*(z*u.1⁻¹*z⁻¹)*(z^2*u.1*(z^2)⁻¹) *
     (z^2*u.1⁻¹*(z^2)⁻¹)*u.1:=by rw[k2,k3]
    _=1:=by group
  ext v
  have k4:((a8*(yA*a8*yA⁻¹)*(yA^2*a8*(yA^2)⁻¹)) v).1 =
   act (a.1*(z*a.1*z⁻¹)*(z^2*a.1*(z^2)⁻¹)) v.1:=by
   change act a.1 (act z (act a.1 (act z⁻¹ (act z (act z (act a.1 (act z⁻¹ (act z⁻¹ v.1))))))))=_;rw[<-J,<-J,<-J,<-J,<-J,<-J,<-J,<-J];congr 1;rw[ZC];group
  change((a8*(yA*a8*yA⁻¹)*(yA^2*a8*(yA^2)⁻¹)) v).1=v.1;rw[k4,f7,Zy];rfl
 exact XZ d7 (MonoidHom.id (Qp Y)) Function.injective_id
  j8 j9 e8 f0 d1 d2
lemma Y6 {H V:Type*}[Group H][Qq H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(E:H)(j6:∀v:V,v^5=1)(c4:Function.Injective act)(j7:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(hox:orderOf E=9)(c9:Nat.card (Subgroup.centralizer ({E}:Set H))≤9)(n0:∀v:V,act E v=v->v=1)(N:Qo H)[hNn:N.Normal](e7:IsPGroup 2 N):let z:=E^3
 (∀n∈N,z*n=n*z)/\(N≠⊥->∀v:V,act z v=v->v=1):=by
 classical
 let z:H:=E^3;have hx9:E^9=1:=hox▸Zu E;have hz3:z^3=1:=by dsimp[z];rw[<-ZO];exact hx9
 have hxz:E*z=z*E:=by dsimp[z];rw[<-ZE,<-ZD]
 have j8:Subgroup.centralizer ({E}:Set H)=Subgroup.zpowers E :=
  (YZ
   (Za.mpr (YV.mpr rfl))
   (by rw[Z4,hox];exact c9)).symm
 have n1:∀n∈N,E*n*E⁻¹=n->n=1:=by
  intro n hn hfix
  have n2:n∈Subgroup.centralizer ({E}:Set H) :=
   YV.mpr (Zs.mp hfix).symm
  rw[j8] at n2;have l4:orderOf n∣9:=(by have:=ZX (⟨n,n2⟩:Subgroup.zpowers E);rwa[Ze,Z4,hox] at this);obtain⟨r,hr⟩:=e7.exists_card_eq;have l5:orderOf n∣2^r:=(by have:=ZX (⟨n,hn⟩:N);rwa[Ze,hr] at this);have hcop:Qu 9 (2^r):=(by decide:Qu 9 2).pow_right r;exact Zt.mp (Q9.mp (hcop▸Qe l4 l5))
 have e8:∀U:Qo H,U≤N->(∀u∈U,E*u*E⁻¹∈U) →
  (∀a∈U,∀b∈U,a*b=b*a)->(∀u∈U,u^2=1)->∀u∈U,z*u=u*z :=
  λU h1 h2 h3 h4=>Y2 act E j6 c4 hox n0 N e7 U h1 h2 h3 h4
 have g5:N≠⊥->∀v:V,act z v=v->v=1 :=
  λhNne=>Ye act E j6 c4 j7 hox c9 n0 N e7 hNne
 refine⟨?_,g5⟩;by_contra hnot
 push Not at hnot
 have hNne:N≠⊥:=by obtain⟨n,hnN,hne⟩:=hnot;intro hb;rw[hb] at hnN;exact hne (by rw[Zp.mp hnN,ZG,ZF])
 have n3:∀v:V,act z v=v->v=1:=g5 hNne;letI:Fact (Qt 2):=⟨Z3⟩
 let g6:Set (Qo H) :=
  {L|L≤N/\(∀l∈L,E*l*E⁻¹∈L)/\∃l∈L,z*l≠l*z}
 have j9:N∈g6:=⟨le_rfl,λn hn=>hNn.conj_mem n hn E,hnot⟩;let g7:Finset (Qo H):=Set.Finite.toFinset (Set.toFinite g6);have hCne:g7.Nonempty:=⟨N,(Set.Finite.mem_toFinset _).mpr j9⟩;obtain⟨L,m5,m6⟩:=Finset.exists_min_image g7 (λK:Qo H=>Nat.card K) hCne;have c5:L∈g6:=(Set.Finite.mem_toFinset _).mp m5;have d5:L≤N:=c5.1;have b5:∀l∈L,E*l*E⁻¹∈L:=c5.2.1;have c6:∃l∈L,z*l≠l*z:=c5.2.2
 have e9:∀l∈L,z*l*z⁻¹∈L:=λl hl=>by
  dsimp[z];rw[show E^3=E*(E*E) by rw[ZE,ZC]];simpa[ZA] using b5 _ (b5 _ (b5 l hl))
 have b2:∀l∈L,E⁻¹*l*E∈L:=λl hl=>by
  have n4:∀m:ℕ,∀w∈L,E^m*w*(E^m)⁻¹∈L:=λm=>by
   induction m with
   | zero=>intro w hw;simpa using hw
   | succ m ih=>intro w hw;simpa[ZE,ZA] using b5 _ (ih w hw)
  have p8:E⁻¹=E^8:=ZS (by rw[<-ZE,hx9]);have h1:=n4 8 l hl;rwa[<-p8,ZL] at h1
 have f0:IsPGroup 2 L:=e7.of_injective (Subgroup.inclusion d5) (Subgroup.inclusion_injective d5)
 have n5:L≠⊥:=by obtain⟨l,hl,hne⟩:=c6;intro hb;rw[hb] at hl;exact hne (by rw[Zp.mp hl,ZG,ZF])
 have:Qr L:=L.nontrivial_iff_ne_bot.mpr n5
 have a6:∀K:Qo H,K<L->(∀k∈K,E*k*E⁻¹∈K)->∀k∈K,z*k=k*z:=by
  intro K e6 l9;by_contra hKbad;push Not at hKbad
  have l6:K∈g7:=(Set.Finite.mem_toFinset _).mpr ⟨e6.le.trans d5,l9,hKbad⟩;have hle:=m6 K l6;have hlt:Nat.card K<Nat.card L:=(by apply Q2 (Zj e6.le);intro heq;exact e6.ne (YZ e6.le heq.ge));omega
 let M0:Qo L:=X0 L 2;haveI:M0.Normal:=X9 L 2;let M:Qo H:=M0.map L.subtype
 have f1:M<L:=Q2 (by rintro _ ⟨m,_,rfl⟩;exact m.2) λheq=>by
  apply XE f0;rw[eq_top_iff];intro l _;have:l.1∈M:=heq.symm▸l.2;obtain⟨m,hm,r9⟩:=this;rwa[YR r9.symm]
 have p9:∀m∈M,E*m*E⁻¹∈M:=by
  rintro _ ⟨m,hm,rfl⟩
  let ex:Qp L :=
   { toFun:=λl=>⟨E*l.1*E⁻¹,b5 l.1 l.2⟩
     invFun:=λl=>⟨E⁻¹*l.1*E,b2 l.1 l.2⟩
     left_inv:=λl=>YR (by group)
     right_inv:=λl=>YR (by group)
     map_mul':=λa b=>YR (by change E*(a.1*b.1)*E⁻¹=(E*a.1*E⁻¹)*(E*b.1*E⁻¹);group) }
  exact⟨ex m,X6 2 ex hm,rfl⟩
 have d0:∀m∈M,z*m=m*z:=a6 M f1 p9
 have b3:∀l∈L,z*l*z⁻¹*l⁻¹∈M->z*l=l*z:=by
  intro l hl hm;let m:=z*l*z⁻¹*l⁻¹;have l7:z*l*z⁻¹=m*l:=(by dsimp[m];group);have n6:z*m*z⁻¹=m:=Zs.mpr (d0 m hm)
  have g8 (u:H) (hu:z*u*z⁻¹=m*u):z*(m*u)*z⁻¹=m*(m*u):=by
   calc z*(m*u)*z⁻¹=(z*m*z⁻¹)*(z*u*z⁻¹):=by group
    _=m*(m*u):=by rw[n6,hu]
  have q0:l=m^3*l:=by
   calc l=z^3*l*(z^3)⁻¹:=by rw[hz3];group
    _=z*(z*(z*l*z⁻¹)*z⁻¹)*z⁻¹:=by rw[ZD,ZC];group
    _=z*(z*(m*l)*z⁻¹)*z⁻¹:=by rw[l7]
    _=z*(m*(m*l))*z⁻¹:=by rw[g8 l l7]
    _=(z*m*z⁻¹)*(z*(m*l)*z⁻¹):=by group
    _=m*(m*(m*l)):=by rw[n6,g8 l l7]
    _=m^3*l:=by rw[ZD,ZC];group
  have q1:m^3=1:=mul_right_cancel (b:=l) (by simpa using q0.symm);obtain⟨r,hr⟩:=e7.exists_card_eq;have l5:orderOf m∣2^r:=by have q2:m∈N:=d5 (f1.le hm);have:=ZX (⟨m,q2⟩:N);rwa[Ze,hr] at this
  have hm1:m=1:=Zt.mp (Q9.mp
   (((by decide:Qu 3 2).pow_right r)▸Qe (Zr q1) l5))
  exact Zs.mp (ZW.mp hm1)
 let a3:=L⧸M0;let qM:=QuotientGroup.mk' M0;have b8 (y:a3):y^2=1:=Xa 2 y;have a2 (a b:a3):a*b=b*a:=Xi 2 a b
 let X:Qp L :=
  { toFun:=λl=>⟨z*l.1*z⁻¹,e9 l.1 l.2⟩
    invFun:=λl=>⟨z⁻¹*l.1*z,by
     have h1:z*(z*l.1*z⁻¹)*z⁻¹∈L:=e9 _ (e9 l.1 l.2);have q3:z⁻¹=z^2:=ZS (by rw[<-ZE,hz3])
     have heq:z*(z*l.1*z⁻¹)*z⁻¹=z⁻¹*l.1*z:=by
      have:z*(z*l.1*z⁻¹)*z⁻¹=z^2*l.1*(z^2)⁻¹:=(by rw[ZC];group);rw[this,<-q3,ZL]
     rwa[<-heq]⟩
    left_inv:=λl=>YR (by group)
    right_inv:=λl=>YR (by group)
    map_mul':=λa b=>YR (by change z*(a.1*b.1)*z⁻¹=(z*a.1*z⁻¹)*(z*b.1*z⁻¹);group) }
 let W:Qp a3 :=
  MulEquiv.ofBijective
   (QuotientGroup.lift M0 (qM.comp X.toMonoidHom) (λm hm =>
    (YP (X m)).mpr (X6 2 X hm)))
   ⟨by
    rw[injective_iff_map_eq_one];intro y hy;obtain⟨l,rfl⟩:=YQ M0 y;have h1:X l∈M0:=(YP (X l)).mp hy;have h2:X.symm (X l)∈M0:=X6 2 X.symm h1;rw[X.symm_apply_apply] at h2;exact(YP l).mpr h2,
    by
     intro y;obtain⟨l,rfl⟩:=YQ M0 y
     exact⟨qM (X.symm l),by change qM (X (X.symm l))=qM l;rw[X.apply_symm_apply]⟩⟩
 have a7 (l:L):W (qM l)=qM (X l):=rfl
 have e4 (y:a3):W (W (W y))=y:=by
  obtain⟨l,rfl⟩:=YQ M0 y;rw[a7,a7,a7];congr 1;apply YR;change z*(z*(z*l.1*z⁻¹)*z⁻¹)*z⁻¹=l.1;have h1:z*(z*(z*l.1*z⁻¹)*z⁻¹)*z⁻¹=z^3*l.1*(z^3)⁻¹:=(by rw[ZD,ZC];group);rw[h1,hz3];group
 let b6:a3→*a3 :=
  { toFun:=λy=>W y*y⁻¹
    map_one':=by simp
    map_mul':=λa b=>by
     rw[Zw,Q5]
     calc W a*W b*(b⁻¹*a⁻¹)=W a*(W b*b⁻¹)*a⁻¹:=by group
      _=W a*(a⁻¹*(W b*b⁻¹)):=by rw[ZA,a2 (W b*b⁻¹) a⁻¹]
      _=W a*a⁻¹*(W b*b⁻¹):=by group }
 have b4:b6.range=⊤:=by
  let K:Qo H:=((b6.range.comap qM).map L.subtype);have l8:K≤L:=by rintro _ ⟨l,_,rfl⟩;exact l.2
  have l9:∀k∈K,E*k*E⁻¹∈K:=by
   rintro _ ⟨l,⟨y,hy⟩,rfl⟩;obtain⟨a,rfl⟩:=YQ M0 y;refine⟨⟨E*l.1*E⁻¹,b5 l.1 l.2⟩,⟨qM ⟨E*a.1*E⁻¹,b5 a.1 a.2⟩,?_⟩,rfl⟩;have h1:qM (X a*a⁻¹)=qM l:=hy
   have h2:(X a*a⁻¹)⁻¹*l∈M0:=(YP _).mp (by
    change qM ((X a*a⁻¹)⁻¹*l)=1
    rw[Zw,Zx,h1,ZI])
   let ex:Qp L :=
    { toFun:=λu=>⟨E*u.1*E⁻¹,b5 u.1 u.2⟩
      invFun:=λu=>⟨E⁻¹*u.1*E,b2 u.1 u.2⟩
      left_inv:=λu=>YR (by group)
      right_inv:=λu=>YR (by group)
      map_mul':=λu v=>YR (by change E*(u.1*v.1)*E⁻¹=(E*u.1*E⁻¹)*(E*v.1*E⁻¹);group) }
   have h3:ex ((X a*a⁻¹)⁻¹*l)∈M0:=X6 2 ex h2;apply eq_of_inv_mul_eq_one;change(qM (X (ex a))*(qM (ex a))⁻¹)⁻¹*qM (ex l)=1;rw[<-Zx,<-Zw,<-Zx,<-Zw];apply(YP _).mpr
   convert h3 using 1;apply YR
   change(z*(E*a.1*E⁻¹)*z⁻¹*(E*a.1*E⁻¹)⁻¹)⁻¹*(E*l.1*E⁻¹) =
    E*((z*a.1*z⁻¹*a.1⁻¹)⁻¹*l.1)*E⁻¹
   calc (z*(E*a.1*E⁻¹)*z⁻¹*(E*a.1*E⁻¹)⁻¹)⁻¹*(E*l.1*E⁻¹)=(E*a.1*E⁻¹)*(z*E)*a.1⁻¹*(z*E)⁻¹*(E*l.1*E⁻¹):=by group
    _=(E*a.1*E⁻¹)*(E*z)*a.1⁻¹*(E*z)⁻¹*(E*l.1*E⁻¹):=by rw[hxz]
    _=E*((z*a.1*z⁻¹*a.1⁻¹)⁻¹*l.1)*E⁻¹:=by group
  have c7:¬(∀k∈K,z*k=k*z):=by
   intro s6;obtain⟨l0,d4,m7⟩:=c6;let k0:L:=X ⟨l0,d4⟩*⟨l0,d4⟩⁻¹;have n7:k0.1∈K:=⟨k0,⟨qM ⟨l0,d4⟩,rfl⟩,rfl⟩;have n8:z*k0.1*z⁻¹=k0.1:=Zs.mpr (s6 k0.1 n7);have b1:W (qM k0)=qM k0:=by rw[a7];congr 1;exact YR n8
   have q4:qM k0^3=1:=by
    have hprod:qM k0*W (qM k0)*W (W (qM k0))=1:=by
     let y:=qM ⟨l0,d4⟩;have q5:qM k0=W y*y⁻¹:=rfl;rw[q5,Zw,Zx,Zw,Zx,e4];have c1:=a2 y⁻¹ (W (W y)*(W y)⁻¹);have c2:=a2 (W (W y)) (W y)⁻¹
     calc W y*y⁻¹*(W (W y)*(W y)⁻¹)*(y*(W (W y))⁻¹)=W y*(y⁻¹*(W (W y)*(W y)⁻¹))*y*(W (W y))⁻¹:=by group
      _=W y*((W (W y)*(W y)⁻¹)*y⁻¹)*y*(W (W y))⁻¹:=by rw[c1]
      _=W y*((W y)⁻¹*W (W y))*(W (W y))⁻¹:=by rw[c2];group
      _=1:=by group
    rwa[b1,b1,<-ZC,<-ZD] at hprod
   have q6:qM k0=1:=by
    calc qM k0=qM k0^3*(qM k0^2)⁻¹:=by group
     _=1:=by rw[q4,b8];group
   have n9:z*l0*z⁻¹*l0⁻¹∈M:=⟨k0,(YP k0).mp q6,rfl⟩;exact m7 (b3 l0 d4 n9)
  have m1:K=L:=(by by_contra hne;exact c7 (a6 K (Q2 l8 hne) l9));rw[eq_top_iff];intro y _;obtain⟨l,rfl⟩:=YQ M0 y;have:l.1∈K:=m1.symm▸l.2;obtain⟨l',hl',s0'⟩:=this;rwa[YR s0'.symm]
 have b0:∀y:a3,W y=y->y=1:=by
  intro y hy;have m2:y∈b6.range:=b4.symm▸YX y;obtain⟨a,rfl⟩:=m2
  have hprod:b6 a*W (b6 a)*W (W (b6 a))=1:=by
   change(W a*a⁻¹)*W (W a*a⁻¹)*W (W (W a*a⁻¹))=1;rw[Zw,Zx,Zw,Zx,e4];have c1:=a2 a⁻¹ (W (W a)*(W a)⁻¹);have c2:=a2 (W (W a)) (W a)⁻¹
   calc W a*a⁻¹*(W (W a)*(W a)⁻¹)*(a*(W (W a))⁻¹)=W a*(a⁻¹*(W (W a)*(W a)⁻¹))*a*(W (W a))⁻¹:=by group
    _=W a*((W (W a)*(W a)⁻¹)*a⁻¹)*a*(W (W a))⁻¹:=by rw[c1]
    _=W a*((W a)⁻¹*W (W a))*(W (W a))⁻¹:=by rw[c2];group
    _=1:=by group
  rw[hy,hy,<-ZC,<-ZD] at hprod
  calc b6 a=b6 a^3*(b6 a^2)⁻¹:=by group
   _=1:=by rw[hprod,b8];group
 have a1:∀m∈M,∀l∈L,l*m=m*l:=by
  intro m hm
  let k1:Qo L :=
   { carrier:={l|l.1*m=m*l.1}
     one_mem':=by simp
     mul_mem':=λ{a b} ha hb=>by
      change(a.1*b.1)*m=m*(a.1*b.1);rw[ZA,hb,<-ZA,ha,ZA]
     inv_mem':=λ{a} ha=>by
      change a.1⁻¹*m=m*a.1⁻¹
      calc a.1⁻¹*m=a.1⁻¹*(m*a.1)*a.1⁻¹:=by group
       _=a.1⁻¹*(a.1*m)*a.1⁻¹:=by rw[ha]
       _=m*a.1⁻¹:=by group }
  have d1:∀a:L,X a*a⁻¹∈k1:=by
   intro a;obtain⟨m0,hm0,rfl⟩:=hm
   have o0:a⁻¹*m0*a*m0⁻¹∈M0:=M0.mul_mem
    (by simpa[ZL] using Qk ‹M0.Normal› m0 hm0 a⁻¹) (M0.inv_mem hm0)
   have q7:z*(a.1⁻¹*m0.1*a.1*m0.1⁻¹)*z⁻¹=a.1⁻¹*m0.1*a.1*m0.1⁻¹ :=
    Zs.mpr (d0 _ ⟨_,o0,rfl⟩)
   have o1:z*m0.1*z⁻¹=m0.1:=Zs.mpr (d0 _ ⟨m0,hm0,rfl⟩)
   have f4:(z*a.1*z⁻¹)⁻¹*m0.1*(z*a.1*z⁻¹)=a.1⁻¹*m0.1*a.1:=by
    have h1:z*(a.1⁻¹*m0.1*a.1)*z⁻¹=a.1⁻¹*m0.1*a.1:=by
     calc z*(a.1⁻¹*m0.1*a.1)*z⁻¹=(z*(a.1⁻¹*m0.1*a.1*m0.1⁻¹)*z⁻¹)*(z*m0.1*z⁻¹):=by group
      _=(a.1⁻¹*m0.1*a.1*m0.1⁻¹)*m0.1:=by rw[q7,o1]
      _=a.1⁻¹*m0.1*a.1:=by group
    calc (z*a.1*z⁻¹)⁻¹*m0.1*(z*a.1*z⁻¹)=z*(a.1⁻¹*(z⁻¹*m0.1*z)*a.1)*z⁻¹:=by group
     _=z*(a.1⁻¹*m0.1*a.1)*z⁻¹:=by
      have:z⁻¹*m0.1*z=m0.1:=by
       calc z⁻¹*m0.1*z=z⁻¹*(z*m0.1*z⁻¹)*z:=by rw[o1]
        _=m0.1:=by group
      rw[this]
     _=a.1⁻¹*m0.1*a.1:=h1
   change(z*a.1*z⁻¹*a.1⁻¹)*m0.1=m0.1*(z*a.1*z⁻¹*a.1⁻¹)
   calc (z*a.1*z⁻¹*a.1⁻¹)*m0.1=(z*a.1*z⁻¹)*(a.1⁻¹*m0.1*a.1)*a.1⁻¹:=by group
    _=(z*a.1*z⁻¹)*((z*a.1*z⁻¹)⁻¹*m0.1*(z*a.1*z⁻¹))*a.1⁻¹:=by rw[f4]
    _=m0.1*(z*a.1*z⁻¹*a.1⁻¹):=by group
  have g9:k1=⊤:=Xx f0 k1 λl=>by
   have:qM l∈b6.range:=b4.symm▸YX _;obtain⟨y,hy⟩:=this;obtain⟨a,rfl⟩:=YQ M0 y;refine⟨X a*a⁻¹,d1 a,?_⟩
   exact(YP _).mp (by
    change qM ((X a*a⁻¹)⁻¹*l)=1
    rw[Zw,Zx,show qM (X a*a⁻¹)=qM l from hy,ZI])
  intro l hl;exact(g9.symm▸YX (⟨l,hl⟩:L):(⟨l,hl⟩:L)∈k1)
 let L':Qo H:=(commutator L).map L.subtype
 have Y:L'≤M:=by rintro _ ⟨c,hc,rfl⟩;refine⟨c,?_,rfl⟩;have hle:commutator L≤M0:=Zc.mpr λa _ b _=>Xe 2 a b;exact hle hc
 have k2:L'≠⊥:=by
  intro hbot
  have c8:∀a∈L,∀b∈L,a*b=b*a:=λa ha b hb=>by
   have h1:a*b*a⁻¹*b⁻¹∈L':=⟨⟨a,ha⟩*⟨b,hb⟩*⟨a,ha⟩⁻¹*⟨b,hb⟩⁻¹,
    Zb (YX _) (YX _),rfl⟩
   rw[hbot] at h1;exact Zs.mp (ZW.mp h1)
  let L1:Qo H :=
   { carrier:={l|l∈L/\l^2=1}
     one_mem':=⟨L.one_mem,ZZ 2⟩
     mul_mem':=λ{a b} ha hb=>⟨L.mul_mem ha.1 hb.1,by
      rw[(show Qs a b from c8 a ha.1 b hb.1).mul_pow,ha.2,hb.2,ZF]⟩
     inv_mem':=λ{a} ha=>⟨L.inv_mem ha.1,by rw[Q6,ha.2,inv_one]⟩ }
  have o2:∀w∈L1,z*w=w*z:=e8 L1 (λ_ h=>d5 h.1)
   (λl hl=>⟨b5 l hl.1,by rw[conj_pow,hl.2,ZG,ZH]⟩)
   (λa ha b hb=>c8 a ha.1 b hb.1) (λ_ h=>h.2)
  obtain⟨l,e0,p1⟩:=c6;let w:=z*l*z⁻¹*l⁻¹;have k3:w∈L:=L.mul_mem (e9 l e0) (L.inv_mem e0);have o3:l^2∈M:=⟨(⟨l,e0⟩:L)^2,Xj 2 (⟨l,e0⟩:L),rfl⟩;have hw2:w^2=1:=(by dsimp[w];have j0:Qs (z*l*z⁻¹) l⁻¹:=c8 _ (e9 l e0) _ (L.inv_mem e0);rw[j0.mul_pow,conj_pow,Q6,Zs.mpr (d0 (l^2) o3),ZH]);have q8:z*w*z⁻¹=w:=Zs.mpr (o2 w ⟨k3,hw2⟩);have b1:W (qM ⟨w,k3⟩)=qM ⟨w,k3⟩:=(by rw[a7];congr 1;exact YR q8);have q9:w∈M:=⟨⟨w,k3⟩,(YP _).mp (b0 _ b1),rfl⟩;exact p1 (b3 l e0 q9)
 have b9:∀a∈L',∀b∈L',a*b=b*a:=λa ha b hb =>
  a1 b (Y hb) a (f1.le (Y ha))
 have f6:∀c∈L',c^2=1:=by
  let S:Qo L :=
   { carrier:={x:L|x∈commutator L/\x^2=1}
     one_mem':=⟨Subgroup.one_mem _,ZZ 2⟩
     mul_mem':=λ{a b} ha hb=>by
      refine⟨Subgroup.mul_mem _ ha.1 hb.1,?_⟩;have j0:Qs a b:=YR (b9 a.1 ⟨a,ha.1,rfl⟩ b.1 ⟨b,hb.1,rfl⟩);rw[j0.mul_pow,ha.2,hb.2,ZF]
     inv_mem':=λ{a} ha=>⟨Subgroup.inv_mem _ ha.1,by rw[Q6,ha.2,inv_one]⟩ }
  have hle:commutator L≤S:=by
   apply Zc.mpr;intro a _ b _;refine⟨Zb (YX a) (YX b),?_⟩;apply YR;change(a.1*b.1*a.1⁻¹*b.1⁻¹)^2=1;have r0:a.1*b.1*a.1⁻¹*b.1⁻¹∈M:=⟨a*b*a⁻¹*b⁻¹,Xe 2 a b,rfl⟩;have o4:a.1^2∈M:=⟨a^2,Xj 2 a,rfl⟩
   have f7:a.1*(a.1*b.1*a.1⁻¹*b.1⁻¹)=(a.1*b.1*a.1⁻¹*b.1⁻¹)*a.1 :=
    a1 _ r0 a.1 a.2
   have d6:b.1*a.1^2=a.1^2*b.1:=a1 _ o4 b.1 b.2
   calc (a.1*b.1*a.1⁻¹*b.1⁻¹)^2=((a.1*b.1*a.1⁻¹*b.1⁻¹)*a.1)*b.1*a.1⁻¹*b.1⁻¹:=by rw[ZC];group
    _=(a.1*(a.1*b.1*a.1⁻¹*b.1⁻¹))*b.1*a.1⁻¹*b.1⁻¹:=by rw[<-f7]
    _=a.1^2*b.1*(a.1^2)⁻¹*b.1⁻¹:=by rw[ZC];group
    _=1:=by rw[<-d6];group
  rintro _ ⟨c,hc,rfl⟩;exact Zv Subtype.val (hle hc).2
 haveI:Qq L':=Fintype.ofFinite L'
 have m3:IsPGroup 2 L':=e7.of_injective (Subgroup.inclusion (Y.trans (f1.le.trans d5)))
  (Subgroup.inclusion_injective _)
 obtain⟨χ,p4,v0,j4,m8⟩:=Xv act c4 j6 L' m3 k2 b9 f6
 let f8:Qo V :=
  { carrier:={v|∀c:L',act c.1 v=v^(χ c:ℤ)}
    one_mem':=λc=>by simp
    mul_mem':=λ{a b} ha hb c=>by rw[Zw,ha c,hb c,mul_zpow]
    inv_mem':=λ{a} ha c=>by rw[Zx,ha c,inv_zpow] }
 have j1:f8≠⊥:=λhb=>j4 (Zp.mp (hb▸m8))
 have k4:∀l∈L,∀v∈f8,act l v∈f8:=by intro l hl v hv c;have hcl:c.1*l=l*c.1:=(a1 c.1 (Y c.2) l hl).symm;rw[<-YS,<-Zw,hcl,Zw,YS,hv c,map_zpow]
 have k5:∀v∈f8,act z v∈f8:=by intro v hv c;have r1:c.1*z=z*c.1:=(d0 c.1 (Y c.2)).symm;rw[<-YS,<-Zw,r1,Zw,YS,hv c,map_zpow]
 let J (u v:L):L' :=
  ⟨u.1*v.1*u.1⁻¹*v.1⁻¹,⟨u*v*u⁻¹*v⁻¹,
   Zb (YX u) (YX v),rfl⟩⟩
 let B (u v:L):ℤˣ:=χ (J u v)
 have d2 (u:L):B u u=1:=by dsimp[B];have h1:J u u=1:=YR (by change u.1*u.1*u.1⁻¹*u.1⁻¹=1;group);rw[h1,Zy]
 have a0 (u1 u2 v:L):B (u1*u2) v=B u1 v*B u2 v:=by
  dsimp[B];rw[<-Zw];congr 1;apply YR
  change(u1.1*u2.1)*v.1*(u1.1*u2.1)⁻¹*v.1⁻¹ =
   (u1.1*v.1*u1.1⁻¹*v.1⁻¹)*(u2.1*v.1*u2.1⁻¹*v.1⁻¹)
  have j0:=a1 (u2.1*v.1*u2.1⁻¹*v.1⁻¹) (Y (J u2 v).2) u1.1 u1.2
  have o5:=a1 (u2.1*v.1*u2.1⁻¹*v.1⁻¹) (Y (J u2 v).2)
   (u1.1*v.1*u1.1⁻¹*v.1⁻¹) (f1.le (Y (J u1 v).2))
  calc (u1.1*u2.1)*v.1*(u1.1*u2.1)⁻¹*v.1⁻¹=u1.1*((u2.1*v.1*u2.1⁻¹*v.1⁻¹)*v.1)*u1.1⁻¹*v.1⁻¹:=by group
   _=(u1.1*(u2.1*v.1*u2.1⁻¹*v.1⁻¹))*v.1*u1.1⁻¹*v.1⁻¹:=by group
   _=((u2.1*v.1*u2.1⁻¹*v.1⁻¹)*u1.1)*v.1*u1.1⁻¹*v.1⁻¹:=by rw[j0]
   _=(u2.1*v.1*u2.1⁻¹*v.1⁻¹)*(u1.1*v.1*u1.1⁻¹*v.1⁻¹):=by group
   _=(u1.1*v.1*u1.1⁻¹*v.1⁻¹)*(u2.1*v.1*u2.1⁻¹*v.1⁻¹):=o5.symm
 have a5 (u v:L):B u v=B v u:=by
  dsimp[B]
  have hinv:J u v=(J v u)⁻¹:=YR (by
   change u.1*v.1*u.1⁻¹*v.1⁻¹=(v.1*u.1*v.1⁻¹*u.1⁻¹)⁻¹;group)
  rw[hinv,Zx];exact ZT (Units.ext (Xb (χ (J v u))))
 have a8 (u v1 v2:L):B u (v1*v2)=B u v1*B u v2:=by rw[a5,a0,a5 v1 u,a5 v2 u]
 have o6 (u v:L):B (X u) (X v)=B u v:=by
  dsimp[B];congr 1;apply YR
  change(z*u.1*z⁻¹)*(z*v.1*z⁻¹)*(z*u.1*z⁻¹)⁻¹*(z*v.1*z⁻¹)⁻¹ =
   u.1*v.1*u.1⁻¹*v.1⁻¹
  have heq:(z*u.1*z⁻¹)*(z*v.1*z⁻¹)*(z*u.1*z⁻¹)⁻¹*(z*v.1*z⁻¹)⁻¹ =
   z*(u.1*v.1*u.1⁻¹*v.1⁻¹)*z⁻¹:=by group
  rw[heq,Zs.mpr (d0 _ (Y (J u v).2))]
 have a4:∃u v:L,B u v≠1:=by
  by_contra! hall
  let o7:Qo L :=
   { carrier:={x:L|∃hx:x.1∈L',χ ⟨x.1,hx⟩=1}
     one_mem':=⟨L'.one_mem,Zy χ⟩
     mul_mem':=λ{a b} ⟨ha,hca⟩ ⟨hb,hcb⟩=>⟨L'.mul_mem ha hb,by
      have:(⟨(a*b).1,L'.mul_mem ha hb⟩:L')=⟨a.1,ha⟩*⟨b.1,hb⟩:=rfl
      rw[this,Zw,hca,hcb,ZG]⟩
     inv_mem':=λ{a} ⟨ha,hca⟩=>⟨L'.inv_mem ha,by
      have:(⟨a⁻¹.1,L'.inv_mem ha⟩:L')=(⟨a.1,ha⟩:L')⁻¹:=rfl
      rw[this,Zx,hca,inv_one]⟩ }
  have hle:commutator L≤o7:=Zc.mpr λa _ b _ =>
   ⟨(J a b).2,hall a b⟩
  apply p4;ext c;obtain⟨c0,hc0,s1⟩:=c.2;obtain⟨hc',p6⟩:=hle hc0;have heq:c=⟨c0.1,hc'⟩:=YR s1.symm;rw[heq,p6];rfl
 let R0:Qo L :=
  { carrier:={u|∀v:L,B u v=1}
    one_mem':=λv=>by
     dsimp[B];have:J 1 v=1:=YR (by simp[J]);rw[this,Zy]
    mul_mem':=λ{a b} ha hb v=>by rw[a0,ha v,hb v,ZG]
    inv_mem':=λ{a} ha v=>by
     have h1:B (a*a⁻¹) v=1:=by rw[ZH];dsimp[B];have:J 1 v=1:=YR (by simp[J]);rw[this,Zy]
     rw[a0,ha v,ZF] at h1;exact h1 }
 have a9:M0≤R0:=λm hm v=>by
  dsimp[B]
  have h1:J m v=1:=YR (by
   change m.1*v.1*m.1⁻¹*v.1⁻¹=1
   rw[<-a1 m.1 ⟨m,hm,rfl⟩ v.1 v.2];group)
  rw[h1,Zy]
 haveI hR0n:R0.Normal:=⟨λu hu g v=>by
  rw[a0,a0,hu v,ZG]
  have hinv:B g⁻¹ v=(B g v)⁻¹:=by
   have h1:B (g*g⁻¹) v=1:=(by rw[ZH];dsimp[B];have:J 1 v=1:=YR (by simp[J]);rw[this,Zy]);rw[a0] at h1;exact ZU h1
  rw[hinv,ZH]⟩
 have f9:4<Nat.card (L⧸R0):=by
  have r2:IsPGroup 2 (L⧸R0):=f0.to_quotient R0;obtain⟨k,hk⟩:=r2.exists_card_eq
  by_contra! hle4
  rw[hk] at hle4
  have hklt:k<3:=by
   by_contra! h3
   have:8≤2^k:=le_trans (by decide:8≤2^3) (Nat.pow_le_pow_right (by decide) h3);omega
  interval_cases k
  . have k6:R0=⊤:=Subgroup.index_eq_one.mp (by change Nat.card (L⧸R0)=1;simpa using hk)
    obtain⟨u,v,huv⟩:=a4;exact huv ((k6.symm▸YX u:u∈R0) v)
  . obtain⟨u,v,huv⟩:=a4
    have r3:u∉R0:=λh=>huv (h v);have r4:v∉R0:=λh=>huv (by rw[a5];exact h u);have o8:QuotientGroup.mk' R0 u≠1:=λh=>r3 ((YP u).mp h);have hne2:QuotientGroup.mk' R0 v≠1:=λh=>r4 ((YP v).mp h);have k7:Nat.card (L⧸R0)=2:=by simpa using hk
    have heq:QuotientGroup.mk' R0 u=QuotientGroup.mk' R0 v:=by
     have h1:=eq_one_or_eq_of_mem_of_card_eq_two (G:=L⧸R0) (H:=⊤) (by rw[YY];exact k7)
      (YX (QuotientGroup.mk' R0 u)) o8 (YX (QuotientGroup.mk' R0 v))
     exact(h1.resolve_left hne2).symm
    have o9:u⁻¹*v∈R0:=(YP _).mp (by
     change QuotientGroup.mk' R0 (u⁻¹*v)=1;rw[Zw,Zx,heq,ZI])
    have:B u v=1:=by
     calc B u v=B u (u*(u⁻¹*v)):=by congr 1;group
      _=B u u*B u (u⁻¹*v):=a8 u u (u⁻¹*v)
      _=1:=by rw[d2,a5 u (u⁻¹*v),o9 u,ZG]
    exact huv this
  . let ex:Qp L :=
     { toFun:=λl=>⟨E*l.1*E⁻¹,b5 l.1 l.2⟩
       invFun:=λl=>⟨E⁻¹*l.1*E,b2 l.1 l.2⟩
       left_inv:=λl=>YR (by group)
       right_inv:=λl=>YR (by group)
       map_mul':=λa b=>YR (by change E*(a.1*b.1)*E⁻¹=(E*a.1*E⁻¹)*(E*b.1*E⁻¹);group) }
    have c3 (u v:L):(J (ex u) (ex v)).1=E*(J u v).1*E⁻¹:=by
     change(E*u.1*E⁻¹)*(E*v.1*E⁻¹)*(E*u.1*E⁻¹)⁻¹*(E*v.1*E⁻¹)⁻¹ =
      E*(u.1*v.1*u.1⁻¹*v.1⁻¹)*E⁻¹
     group
    have p0:∀c∈L',E*c*E⁻¹∈L':=by
     rintro _ ⟨c,hc,rfl⟩;refine⟨ex c,?_,rfl⟩
     have hle:commutator L≤(commutator L).comap ex.toMonoidHom :=
      Zc.mpr λa _ b _=>by
       change ex (a*b*a⁻¹*b⁻¹)∈commutator L;simp only[Zw,Zx];exact Zb (YX _) (YX _)
     exact hle hc
    have g0:∀c∈L',E⁻¹*c*E∈L':=by
     rintro _ ⟨c,hc,rfl⟩;refine⟨ex.symm c,?_,rfl⟩
     have hle:commutator L≤(commutator L).comap ex.symm.toMonoidHom :=
      Zc.mpr λa _ b _=>by
       change ex.symm (a*b*a⁻¹*b⁻¹)∈commutator L;simp only[Zw,Zx];exact Zb (YX _) (YX _)
     exact hle hc
    let b7':Qp L' :=
     { toFun:=λc=>⟨E*c.1*E⁻¹,p0 c.1 c.2⟩
       invFun:=λc=>⟨E⁻¹*c.1*E,g0 c.1 c.2⟩
       left_inv:=λc=>YR (by group)
       right_inv:=λc=>YR (by group)
       map_mul':=λa b=>YR (by change E*(a.1*b.1)*E⁻¹=(E*a.1*E⁻¹)*(E*b.1*E⁻¹);group) }
    have j2' (c:L'):c*b7' c*b7' (b7' c)=1 :=
     Xz b7'
      (λc=>YR (by
       change E*(E*(E*c.1*E⁻¹)*E⁻¹)*E⁻¹=c.1;have h1:E*(E*(E*c.1*E⁻¹)*E⁻¹)*E⁻¹=z*c.1*z⁻¹:=by dsimp[z];rw[ZD,ZC];group
       rw[h1,Zs.mpr (d0 c.1 (Y c.2))]))
      (λc hc=>YR (n1 c.1 (d5 (f1.le (Y c.2))) (Zv Subtype.val hc))) c
    let R1:Qo L:=R0.map ex.toMonoidHom;let K0:Qo L:=R0⊓R1
    have k8:∀u∈K0,ex u∈K0:=by
     intro u ⟨p7,hu1⟩;refine⟨?_,⟨u,p7,rfl⟩⟩;intro v;obtain⟨u0,m9,j5⟩:=hu1;let c0:L':=J u0 (ex.symm (ex.symm v))
     have hc1:b7' c0=J u (ex.symm v):=YR (by
      change E*(J u0 (ex.symm (ex.symm v))).1*E⁻¹=(J u (ex.symm v)).1;change ex u0=u at j5
      rw[<-c3,j5,ex.apply_symm_apply])
     have hc2:b7' (b7' c0)=J (ex u) v:=YR (by
      rw[hc1];change E*(J u (ex.symm v)).1*E⁻¹=(J (ex u) v).1
      rw[<-c3,ex.apply_symm_apply])
     have h1:χ c0*χ (b7' c0)*χ (b7' (b7' c0))=1:=(by rw[<-Zw,<-Zw,j2' c0,Zy]);rw[hc2] at h1;rw[hc1] at h1;have ha:χ c0=1:=m9 (ex.symm (ex.symm v));have hb:χ (J u (ex.symm v))=1:=p7 (ex.symm v);rw[ha,hb,ZF,ZF] at h1;exact h1
    have k9:K0.map L.subtype<L:=Q2 (by rintro _ ⟨u,_,rfl⟩;exact u.2) λheq=>by
     obtain⟨u,v,huv⟩:=a4;have:u.1∈K0.map L.subtype:=heq.symm▸u.2;obtain⟨u',hu',s4⟩:=this;exact huv ((YR s4.symm▸hu'.1:u∈R0) v)
    have g3:∀k∈K0.map L.subtype,z*k=k*z:=a6 _ k9 (by
     rintro _ ⟨u,hu,rfl⟩;exact⟨ex u,k8 u hu,rfl⟩)
    have d7:K0≤M0:=λu hu=>by
     have r5:z*u.1*z⁻¹=u.1:=Zs.mpr (g3 u.1 ⟨u,hu,rfl⟩);have b1:W (qM u)=qM u:=(by rw[a7];congr 1;exact YR r5);exact(YP u).mp (b0 _ b1)
    have d8:M0≤K0:=λm hm=>⟨a9 hm,
     ⟨ex.symm m,a9 (X6 2 ex.symm hm),ex.apply_symm_apply m⟩⟩
    have d9:K0=M0:=Qf d7 d8;haveI:R1.Normal:=Subgroup.Normal.map hR0n ex.toMonoidHom ex.surjective
    let φ:L⧸K0->(L⧸R0) × (L⧸R1):=λy =>
     let l:=Classical.choose (YQ K0 y)
     (QuotientGroup.mk' R0 l,QuotientGroup.mk' R1 l)
    have j3:Function.Injective φ:=by
     intro y1 y2 he;let l1:=Classical.choose (YQ K0 y1);let l2:=Classical.choose (YQ K0 y2);have r6:QuotientGroup.mk' K0 l1=y1:=Qj (YQ K0 y1);have r7:QuotientGroup.mk' K0 l2=y2:=Qj (YQ K0 y2);have h0:QuotientGroup.mk' R0 l1=QuotientGroup.mk' R0 l2:=Zv Prod.fst he;have h1:QuotientGroup.mk' R1 l1=QuotientGroup.mk' R1 l2:=Zv Prod.snd he
     have hd0:l1⁻¹*l2∈R0:=(YP _).mp (by
      change QuotientGroup.mk' R0 (l1⁻¹*l2)=1;rw[Zw,Zx,h0,ZI])
     have l4:l1⁻¹*l2∈R1:=(YP _).mp (by
      change QuotientGroup.mk' R1 (l1⁻¹*l2)=1;rw[Zw,Zx,h1,ZI])
     rw[<-r6,<-r7];apply eq_of_inv_mul_eq_one;rw[<-Zx,<-Zw];exact(YP _).mpr ⟨hd0,l4⟩
    have g4:Nat.card (L⧸R1)=4:=by
     let r8:L⧸R0≃*L⧸R1 :=
      MulEquiv.ofBijective
       (QuotientGroup.lift R0 ((QuotientGroup.mk' R1).comp ex.toMonoidHom)
        (λr hr=>(YP (ex r)).mpr ⟨r,hr,rfl⟩))
       ⟨by
        rw[injective_iff_map_eq_one];intro y hy;obtain⟨l,rfl⟩:=YQ R0 y;obtain⟨r,hr,hrl⟩:=(YP (ex l)).mp hy;exact(YP l).mpr ((ex.injective hrl).symm▸hr),
        by
         intro y;obtain⟨l,rfl⟩:=YQ R1 y
         exact⟨QuotientGroup.mk' R0 (ex.symm l),by
          change QuotientGroup.mk' R1 (ex (ex.symm l))=QuotientGroup.mk' R1 l
          rw[ex.apply_symm_apply]⟩⟩
     rw[<-Qc r8.toEquiv,hk];rfl
    have d3:Nat.card a3≤16:=by have hle:=Z6 φ j3;rw[Qd,hk,g4,d9] at hle;exact hle
    let ax:Qp a3 :=
     MulEquiv.ofBijective
      (QuotientGroup.lift M0 (qM.comp ex.toMonoidHom) (λm hm =>
       (YP (ex m)).mpr (X6 2 ex hm)))
      ⟨by
       rw[injective_iff_map_eq_one];intro y hy;obtain⟨l,rfl⟩:=YQ M0 y;have h1:=X6 2 ex.symm ((YP (ex l)).mp hy);rw[ex.symm_apply_apply] at h1;exact(YP l).mpr h1,
       by
        intro y;obtain⟨l,rfl⟩:=YQ M0 y
        exact⟨qM (ex.symm l),by change qM (ex (ex.symm l))=qM l;rw[ex.apply_symm_apply]⟩⟩
    have l3 (y:a3):ax (ax (ax y))=W y:=by obtain⟨l,rfl⟩:=YQ M0 y;change qM (ex (ex (ex l)))=qM (X l);congr 1;apply YR;change E*(E*(E*l.1*E⁻¹)*E⁻¹)*E⁻¹=z*l.1*z⁻¹;dsimp[z];rw[ZD,ZC];group
    have hax9:ax^(9:ℤ)=1:=by
     ext w;change(ax^(9:ℕ)) w=w
     have h3':∀u,(ax^3) u=W u:=λu=>by
      rw[show (3:ℕ)=1+(1+1) by rfl,ZM,ZM,ZN,YS,YS];exact l3 u
     rw[show (9:ℕ)=3+(3+3) by rfl,ZM,ZM,YS,YS,
      h3',h3',h3',e4]
    have m4:9∣Nat.card a3-1:=by
     haveI:Qr a3:=(by by_contra hsub;rw[ZY] at hsub;apply XE f0;rw[eq_top_iff];intro l _;exact(YP l).mp (Subsingleton.elim _ _));exact XV ax W l3 e4 b0
    obtain⟨r,hr⟩:=(f0.to_quotient M0).exists_card_eq;change Nat.card a3=2^r at hr;rw[hr] at d3 m4
    have hrlt:r<5:=by
     by_contra! h5
     have:32≤2^r:=le_trans (by decide:32≤2^5) (Nat.pow_le_pow_right (by decide) h5);omega
    have hr0:r≠0:=by
     rintro rfl;have h1:Nat.card a3=1:=(by simpa using hr);haveI:Subsingleton a3:=(Zm.mp h1).1;apply XE f0;rw[eq_top_iff];intro l _;exact(YP l).mp (Subsingleton.elim _ _)
    interval_cases r<;>omega
 exact Ym act z hz3 j6 n3 L e9 M0 rfl M rfl d0 a1 a2
  X (λ_=>rfl) W a7 b0 L' χ f8 j1 k4 k5 (λ_ hv c=>hv c)
  J (λ_ _=>rfl) B (λ_ _=>rfl) d2 a0 a5 a8 o6 a4
  R0 (λ_=>Iff.rfl) a9 f9
end Branch2_1
section Branch2_2A
lemma XH {K:Type*}[Group K][Finite K](a2:IsPGroup 3 K)(g:Qp K){m:ℕ}(a3:g^(2^m)=1)(htriv:∀k:K,k⁻¹*g k∈X0 K 3):g=1:=by
 classical
 haveI:Fact (Qt 3):=⟨Z2⟩;haveI:Fact (Qt 2):=⟨Z3⟩;haveI:(X0 K 3).Normal:=X9 K 3
 let C:Qo K :=
  { carrier:={k|g k=k}
    one_mem':=Zy g
    mul_mem':=λ{a b} ha hb=>by change g (a*b)=a*b;rw[Zw,ha,hb]
    inv_mem':=λ{a} ha=>by change g a⁻¹=a⁻¹;rw[Zx,ha] }
 have X:C=⊤:=Xx a2 C λk=>by
  let S:={y:K // k⁻¹*y∈X0 K 3}
  have J:∀y:K,k⁻¹*y∈X0 K 3->k⁻¹*g y∈X0 K 3:=λy hy=>by
   have heq:k⁻¹*g y=(k⁻¹*g k)*g (k⁻¹*y):=(by rw[Zw,Zx];group);rw[heq];exact(X0 K 3).mul_mem (htriv k) (X6 3 g hy)
  have V:∀y:K,k⁻¹*y∈X0 K 3->k⁻¹*g.symm y∈X0 K 3:=λy hy=>by
   have h1:g (k⁻¹*g.symm y)∈X0 K 3:=by
    have heq:g (k⁻¹*g.symm y)=(k⁻¹*g k)⁻¹*(k⁻¹*y):=(by rw[Zw,Zx,g.apply_symm_apply];group);rw[heq];exact(X0 K 3).mul_mem ((X0 K 3).inv_mem (htriv k)) hy
   simpa using X6 3 g.symm h1
  have L:∀n:ℤ,∀y:K,k⁻¹*y∈X0 K 3->k⁻¹*(g^n) y∈X0 K 3:=λn=>by
   induction n using Int.induction_on with
   | zero=>intro y hy;simpa using hy
   | succ n ih =>
    intro y hy;rw[add_comm (n:ℤ) 1,ZQ,ZR,YS];exact J _ (ih y hy)
   | pred n ih =>
    intro y hy;rw[sub_eq_add_neg,add_comm,ZQ,zpow_neg_one,YS];exact V _ (ih y hy)
  let Y:=Subgroup.zpowers g;have a0:IsPGroup 2 Y:=by have hd:orderOf g∣2^m:=Zr a3;obtain⟨r,_,hr⟩:=(Q8 Z3).mp hd;exact IsPGroup.of_card (by rw[Z4,hr])
  letI:MulAction Y S :=
   { smul:=λa y=>⟨a.1 y.1,by obtain⟨n,hn⟩:=a.2;rw[<-hn];exact L n y.1 y.2⟩
     one_smul:=λy=>YR rfl
     mul_smul:=λa b y=>YR rfl }
  have U:Nat.card S=Nat.card (X0 K 3):=by
   apply Qc
   exact
    { toFun:=λy=>⟨k⁻¹*y.1,y.2⟩
      invFun:=λf=>⟨k*f.1,by simpa using f.2⟩
      left_inv:=λy=>YR (by group)
      right_inv:=λf=>YR (by group) }
  have hmod:=a0.card_modEq_card_fixedPoints (α:=S)
  have hodd_S:Nat.card S % 2=1:=by
   rw[U];obtain⟨r,hr⟩:=(a2.to_subgroup (X0 K 3)).exists_card_eq;rw[hr];clear hr;induction r with
   | zero=>rfl
   | succ r ih=>rw[ZD,Nat.mul_mod,ih]
  have hodd_fix:Nat.card (MulAction.fixedPoints Y S) % 2=1:=(by change Nat.card S % 2=Nat.card (MulAction.fixedPoints Y S) % 2 at hmod;omega);have E:0<Nat.card (MulAction.fixedPoints Y S):=(by omega);haveI:Nonempty (MulAction.fixedPoints Y S):=Nat.card_pos_iff.mp E |>.1;obtain⟨⟨c,W⟩⟩:=‹Nonempty (MulAction.fixedPoints Y S)›;have a4:g c.1=c.1:=by have h1:=W ⟨g,Zf g⟩;exact Zv Subtype.val h1
  have a1:c.1⁻¹*k∈X0 K 3:=by
   have h1:=(X0 K 3).inv_mem c.2;have heq:(k⁻¹*c.1)⁻¹=c.1⁻¹*k:=(by group);rwa[heq] at h1
  exact⟨c.1,a4,a1⟩
 ext k;exact(X.symm▸YX k:k∈C)
lemma XI {K:Type*}[Group K][Finite K][Group.IsSolvable K](a8:∀p:ℕ,p.Prime->p∣Nat.card K->p=2\/p=3)(d6:X1 K 3=⊥):Subgroup.centralizer ((X1 K 2:Qo K):Set K)≤X1 K 2:=by
 classical
 haveI:Fact (Qt 2):=⟨Z3⟩;haveI:Fact (Qt 3):=⟨Z2⟩;let M:=X1 K 2;haveI:M.Normal:=X5 2;have c4:IsPGroup 2 M:=X7 2;let C:=Subgroup.centralizer (M:Set K);haveI:C.Normal:=Xt M;by_contra hnot;let qM:=QuotientGroup.mk' M;let Y:Qo (K⧸M):=C.map qM;haveI:Y.Normal:=Subgroup.Normal.map ‹C.Normal› qM (YQ M)
 have a6:Y≠⊥:=by intro hb;apply hnot;intro c hc;have hmem:qM c∈Y:=⟨c,hc,rfl⟩;rw[hb] at hmem;exact(YP c).mp hmem
 let c5:Set (Qo (K⧸M)):={N|N.Normal/\N≤Y/\N≠⊥};have X:c5.Finite:=Set.toFinite _;let b7:=X.toFinset;have hCne:b7.Nonempty:=⟨Y,X.mem_toFinset.mpr ⟨inferInstance,le_rfl,a6⟩⟩;obtain⟨E,c2,c3⟩:=Finset.exists_min_image b7 (λN=>Nat.card N) hCne;have J:=X.mem_toFinset.mp c2;haveI:E.Normal:=J.1
 have W:∀N:Qo (K⧸M),N.Normal->N≤E->N=⊥\/N=E:=λN hNn hNle=>by
  by_cases hbot:N=⊥
  . exact Ql hbot
  . right
    have hle:=c3 N (X.mem_toFinset.mpr ⟨hNn,hNle.trans J.2.1,hbot⟩);exact YZ hNle hle
 have V:∀a∈E,∀b∈E,a*b=b*a:=by
  have c6:Group.IsSolvable E:=inferInstance;obtain⟨n,hn⟩:=c6.solvable
  have a9:commutator E<⊤:=by
   haveI:Qr E:=E.nontrivial_iff_ne_bot.mpr J.2.2;refine lt_top_iff_ne_top.mpr λhtop=>?_
   have hall:∀k:ℕ,derivedSeries E k=⊤:=λk=>by
    induction k with
    | zero=>exact derivedSeries_zero E
    | succ k ih=>rw[derivedSeries_succ,ih];exact Qf le_top (htop.ge)
   have hbot:(⊤:Qo E)=⊥:=(hall n).symm.trans hn;obtain⟨u,d8⟩:=exists_ne (1:E);exact d8 (Zp.mp (hbot▸YX u))
  let D:Qo (K⧸M):=(commutator E).map E.subtype
  have hDn:D.Normal:=⟨by
   rintro _ ⟨u,hu,rfl⟩ g
   let eg:Qp E :=
    { toFun:=λa=>⟨g*a.1*g⁻¹,‹E.Normal›.conj_mem a.1 a.2 g⟩
      invFun:=λa=>⟨g⁻¹*a.1*g,by simpa[ZL] using ‹E.Normal›.conj_mem a.1 a.2 g⁻¹⟩
      left_inv:=λa=>YR (by group)
      right_inv:=λa=>YR (by group)
      map_mul':=λa b=>YR (by change g*(a.1*b.1)*g⁻¹=(g*a.1*g⁻¹)*(g*b.1*g⁻¹);group) }
   have hle:commutator E≤(commutator E).comap eg.toMonoidHom :=
    Zc.mpr λa _ b _=>by
     change eg (a*b*a⁻¹*b⁻¹)∈commutator E;simp only[Zw,Zx];exact Zb (YX _) (YX _)
   exact⟨eg u,hle hu,rfl⟩⟩
  have c7:D≤E:=by rintro _ ⟨u,_,rfl⟩;exact u.2
  have a7:D≠E:=λheq=>a9.ne (by
   rw[eq_top_iff];intro u _;have:u.1∈D:=heq.symm▸u.2;obtain⟨v,hv,d9⟩:=this
   rwa[YR d9.symm])
  have b8:D=⊥:=(W D hDn c7).resolve_right a7;intro a ha b hb
  have hmem:a*b*a⁻¹*b⁻¹∈D :=
   ⟨⟨a,ha⟩*⟨b,hb⟩*⟨a,ha⟩⁻¹*⟨b,hb⟩⁻¹,Zb (YX _) (YX _),rfl⟩
  rw[b8] at hmem;exact Zs.mp (ZW.mp hmem)
 have hAbar_gt1:1<Nat.card E:=E.one_lt_card_iff_ne_bot.mpr J.2.2;have a1:Nat.card E∣Nat.card K:=E.card_subgroup_dvd_card.trans M.card_quotient_dvd_card;let p:=(Nat.card E).minFac;have U:p.Prime:=Nat.minFac_prime (by omega);have a5:p∣Nat.card E:=Nat.minFac_dvd _;have c8:p=2\/p=3:=a8 p U (a5.trans a1)
 let Ap:Qo (K⧸M) :=
  { carrier:={x|x∈E/\x^p=1}
    one_mem':=⟨E.one_mem,ZZ p⟩
    mul_mem':=λ{a b} ha hb=>⟨E.mul_mem ha.1 hb.1,by
     rw[(show Qs a b from V a ha.1 b hb.1).mul_pow,ha.2,hb.2,ZF]⟩
    inv_mem':=λ{a} ha=>⟨E.inv_mem ha.1,by rw[Q6,ha.2,inv_one]⟩ }
 have c9:Ap.Normal:=⟨λa ha g=>⟨‹E.Normal›.conj_mem a ha.1 g,by
  rw[conj_pow,ha.2,ZG,ZH]⟩⟩
 have b9:Ap≠⊥:=by
  haveI:Fact p.Prime:=⟨U⟩;obtain⟨u,hu⟩:=exists_prime_orderOf_dvd_card' (G:=E) p a5;intro hb
  have hmem:u.1∈Ap:=⟨u.2,by
   have h0:(u^p).1=1:=Zv Subtype.val (hu▸Zu u)
   simpa[Zq] using h0⟩
  rw[hb] at hmem;have:u=1:=YR hmem;rw[this,orderOf_one] at hu;exact U.ne_one hu.symm
 have a2:Ap=E:=(W Ap c9 (λ_ h=>h.1)).resolve_left b9
 have a0:IsPGroup p E:=λg =>
  ⟨1,by rw[ZN];have hg':g.1∈Ap:=a2.symm▸g.2;exact YR hg'.2⟩
 rcases c8 with hp2|hp3
 . have hA2:IsPGroup 2 E:=hp2▸a0
   have hle:E≤X1 (K⧸M) 2:=Xy inferInstance hA2;rw[Xm 2] at hle;exact J.2.2 (Qf hle bot_le)
 . have hA3:IsPGroup 3 E:=hp3▸a0
   let A:Qo K:=C⊓E.comap qM;haveI:A.Normal:=Subgroup.normal_inf_normal C (E.comap qM)
   have b0:∀y∈E,∃a∈A,qM a=y:=λy hy=>by
    obtain⟨c,hc,hcy⟩:=J.2.1 hy;exact⟨c,⟨hc,by change qM c∈E;rw[hcy];exact hy⟩,hcy⟩
   have L:∀a∈A,a^3∈C⊓M:=λa ha=>by
    refine⟨C.pow_mem ha.1 3,(YP (a^3)).mp ?_⟩;change qM (a^3)=1;rw[Zz];have hmem:qM a∈Ap:=a2.symm▸ha.2;exact hp3▸hmem.2
   have a3:∀z∈C⊓M,∀a∈A,z*a=a*z:=λz hz a ha =>
    Z9.mp ha.1 z hz.2
   have b1:∀a∈A,∀b∈A,a*b=b*a:=λa ha b hb=>by
    let c:=a*b*a⁻¹*b⁻¹
    have b2:c∈C⊓M:=by
     refine⟨C.mul_mem (C.mul_mem (C.mul_mem ha.1 hb.1) (C.inv_mem ha.1)) (C.inv_mem hb.1),
      (YP c).mp ?_⟩
     change qM (a*b*a⁻¹*b⁻¹)=1;simp only[Zw,Zx];rw[V (qM a) ha.2 (qM b) hb.2];group
    have a4:a*c=c*a:=(a3 c b2 a ha).symm;have hc_cent_b:b*c=c*b:=(a3 c b2 b hb).symm
    have c0:∀n:ℕ,a^n*b*(a^n)⁻¹*b⁻¹=c^n:=λn=>by
     induction n with
     | zero=>simp
     | succ n ih =>
      rw[ZE,ZE];have hba:a*b=c*(b*a):=by dsimp[c];group
      calc a*a^n*b*(a*a^n)⁻¹*b⁻¹=a*(a^n*b*(a^n)⁻¹*b⁻¹)*(b*a⁻¹*b⁻¹):=by group
       _=a*c^n*(b*a⁻¹*b⁻¹):=by rw[ih]
       _=c^n*(a*b*a⁻¹*b⁻¹):=by
        have d0:a*c^n=c^n*a:=(show Qs a c from a4).pow_right n
        calc a*c^n*(b*a⁻¹*b⁻¹)=c^n*a*(b*a⁻¹*b⁻¹):=by rw[d0]
         _=c^n*(a*b*a⁻¹*b⁻¹):=by group
       _=c*c^n:=by rw[show a*b*a⁻¹*b⁻¹=c from rfl,<-ZD,ZE]
    have hc3:c^3=1:=by rw[<-c0 3];have ha3:=a3 (a^3) (L a ha) b hb;rw[ha3];group
    have b3:∃r,orderOf c=2^r:=by
     have h1:IsPGroup 2 (Subgroup.zpowers c):=(by have:Subgroup.zpowers c≤M:=Za.mpr b2.2;exact c4.of_injective (Subgroup.inclusion this) (Subgroup.inclusion_injective this));obtain⟨r,hr⟩:=h1.exists_card_eq;exact⟨r,by rwa[Z4] at hr⟩
    obtain⟨r,hr⟩:=b3;have hc1:c=1:=(by have hd:orderOf c∣3:=Zr hc3;rw[hr] at hd;have hcop:Qu (2^r) 3:=(by decide:Qu 2 3).pow_left r;exact Zt.mp (hr.trans (Q9.mp (hcop▸Qe dvd_rfl hd))));exact Zs.mp (ZW.mp hc1)
   let A3:Qo K :=
    { carrier:={a|a∈A/\a^3=1}
      one_mem':=⟨A.one_mem,ZZ 3⟩
      mul_mem':=λ{a b} ha hb=>⟨A.mul_mem ha.1 hb.1,by
       rw[(show Qs a b from b1 a ha.1 b hb.1).mul_pow,ha.2,hb.2,ZF]⟩
      inv_mem':=λ{a} ha=>⟨A.inv_mem ha.1,by rw[Q6,ha.2,inv_one]⟩ }
   have d1:A3.Normal:=⟨λa ha g=>⟨‹A.Normal›.conj_mem a ha.1 g,by
    rw[conj_pow,ha.2,ZG,ZH]⟩⟩
   have c1:IsPGroup 3 A3:=λu=>⟨1,by rw[ZN];exact YR u.2.2⟩
   have b4:A3≠⊥:=by
    haveI:Qr E:=E.nontrivial_iff_ne_bot.mpr J.2.2;obtain⟨y,hy1⟩:=exists_ne (1:E);obtain⟨a,d5,hqa⟩:=b0 y.1 y.2;obtain⟨r,hr⟩:=c4.exists_card_eq;let a':=a^(2^r);have d2:a'∈A:=A.pow_mem d5 (2^r);have d3:a'^3=1:=(by dsimp[a'];rw[<-ZO,ZB,ZO];have hmem:a^3∈M:=(L a d5).2;have h1:(⟨a^3,hmem⟩:M)^(2^r)=1:=hr▸pow_card_eq_one';simpa[Zq] using Zv Subtype.val h1);intro hb;have d4:a'=1:=(by have:a'∈A3:=⟨d2,d3⟩;rw[hb] at this;exact this);have hq':y.1^(2^r)=1:=(by rw[<-hqa,<-Zz];change qM a'=1;rw[d4,Zy]);have b5:y.1∈Ap:=a2.symm▸y.2;have d7:y.1^3=1:=hp3▸b5.2;have hcop:Qu (2^r) 3:=(by decide:Qu 2 3).pow_left r;have b6:orderOf y.1=1:=Q9.mp (hcop▸Qe (Zr hq') (Zr d7));exact hy1 (YR (Zt.mp b6))
   have hle:A3≤X1 K 3:=Xy d1 c1;rw[d6] at hle;exact b4 (Qf hle bot_le)
lemma Y1 {H V:Type*}[Group H][Qq H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(E:H)(a5:∀v:V,v^5=1)(c0:Function.Injective act)(hox:orderOf E=9)(b4:Nat.card (Subgroup.centralizer ({E}:Set H))≤9)(a9:∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2)(N:Qo H)[hNn:N.Normal](c1:IsPGroup 2 N)(d3:∀n∈N,E^3*n=n*E^3)(c6:∀c:H,(∃k:ℕ,orderOf c=2^k)->c^2∈N):False:=by
 classical
 haveI:Fact (Qt 2):=⟨Z3⟩;have J (a b:H) (w:V):act (a*b) w=act a (act b w):=by rw[Zw];rfl
 by_cases hNbot:N=⊥
 . obtain⟨v,c5⟩:=exists_ne (1:V)
   obtain⟨c,b8,b9⟩:=a9 v c5;have hc2:c^2=1:=by have hmem:=c6 c b8;rw[hNbot] at hmem;exact hmem
   have h4:v^4=v:=by
    calc v^4=(v^2)^2:=by rw[<-ZO]
     _=act c (act c v):=by rw[b9,Zz,b9]
     _=act (c^2) v:=by rw[ZC,J]
     _=v:=by rw[hc2,Zy];rfl
   have e0:v^3=1:=(by apply mul_left_cancel (a:=v);rw[<-ZE,show 3+1=4 by rfl,h4,ZG]);exact c5 (Zt.mp (Q9.mp (Qe (Zr e0) (Zr (a5 v)))))
 ·
  have a6:Nat.card (Subgroup.centralizer ({E}:Set H))=9:=by
   have hd:=Zg (Za.mpr
    (show E∈Subgroup.centralizer ({E}:Set H) from YV.mpr rfl))
   rw[Z4,hox] at hd;exact Qf b4 (Qa Zl hd)
  have d4:∀n∈N,E*n*E⁻¹=n->n=1:=λn hn hfix=>by
   have d5:n∈Subgroup.centralizer ({E}:Set H) :=
    YV.mpr (Zs.mp hfix).symm
   have e4:orderOf n∣9:=(by have:=ZX (⟨n,d5⟩:Subgroup.centralizer ({E}:Set H));rwa[Ze,a6] at this);obtain⟨r,hr⟩:=(c1.to_subgroup (Subgroup.zpowers (⟨n,hn⟩:N))).exists_card_eq
   have b5:orderOf n=2^r:=by
    have h1:Nat.card (Subgroup.zpowers (⟨n,hn⟩:N))=orderOf n:=(by rw[Z4,Ze]);exact h1.symm.trans hr
   have hcop:Qu (2^r) 9:=(by decide:Qu 2 9).pow_left r;exact Zt.mp (b5.trans (Q9.mp (hcop▸Qe dvd_rfl (b5▸e4))))
  let b6:Qp N :=
   { toFun:=λn=>⟨E⁻¹*n.1*E,by simpa[ZL] using hNn.conj_mem n.1 n.2 E⁻¹⟩
     invFun:=λn=>⟨E*n.1*E⁻¹,hNn.conj_mem n.1 n.2 E⟩
     left_inv:=λn=>YR (by group)
     right_inv:=λn=>YR (by group)
     map_mul':=λa b=>YR (by change E⁻¹*(a.1*b.1)*E=(E⁻¹*a.1*E)*(E⁻¹*b.1*E);group) }
  have c7:∀n:N,b6 (b6 (b6 n))=n:=λn=>YR (by
   change E⁻¹*(E⁻¹*(E⁻¹*n.1*E)*E)*E=n.1;have h1:E⁻¹*(E⁻¹*(E⁻¹*n.1*E)*E)*E=(E^3)⁻¹*n.1*E^3:=by rw[ZD,ZC];group
   have hcomm:(E^3)⁻¹*n.1*E^3=n.1:=by
    calc (E^3)⁻¹*n.1*E^3=(E^3)⁻¹*(n.1*E^3):=by group
     _=(E^3)⁻¹*(E^3*n.1):=by rw[<-d3 n.1 n.2]
     _=n.1:=by group
   rw[h1,hcomm])
  have b1:∀n:N,b6 n=n->n=1:=λn hn=>Subtype.ext (by
   apply d4 n.1 n.2;have h1:E⁻¹*n.1*E=n.1:=Zv Subtype.val hn
   calc E*n.1*E⁻¹=E*(E⁻¹*n.1*E)*E⁻¹:=by rw[h1]
    _=n.1:=by group)
  have a0 (n:N):n.1*(E⁻¹*n.1*E)*((E^2)⁻¹*n.1*E^2)=1:=by
   have h1:=Zv Subtype.val (Xz b6 c7 b1 n);change n.1*(E⁻¹*n.1*E)*(E⁻¹*(E⁻¹*n.1*E)*E)=1 at h1;have h2:E⁻¹*(E⁻¹*n.1*E)*E=(E^2)⁻¹*n.1*E^2:=(by rw[ZC];group);rwa[h2] at h1
  let W:Qo H :=
   { carrier:={g|g∈N/\(∀n∈N,n*g=g*n)/\g^2=1}
     one_mem':=⟨N.one_mem,λ_ _=>by simp,ZZ 2⟩
     mul_mem':=λ{a b} ha hb=>⟨N.mul_mem ha.1 hb.1,
      λn hn=>by rw[<-ZA,ha.2.1 n hn,ZA,hb.2.1 n hn,<-ZA],
      by rw[(show Qs a b from hb.2.1 a ha.1).mul_pow,ha.2.2,hb.2.2,ZF]⟩
     inv_mem':=λ{a} ha=>⟨N.inv_mem ha.1,λn hn=>by
      calc n*a⁻¹=a⁻¹*(a*n)*a⁻¹:=by group
       _=a⁻¹*(n*a)*a⁻¹:=by rw[ha.2.1 n hn]
       _=a⁻¹*n:=by group,
      by rw[Q6,ha.2.2,inv_one]⟩ }
  have c2:W.Normal:=⟨λa ha g=>⟨hNn.conj_mem a ha.1 g,
   λn hn=>by
    have hn':g⁻¹*n*g∈N:=(by simpa[ZL] using hNn.conj_mem n hn g⁻¹);have h1:=ha.2.1 (g⁻¹*n*g) hn'
    calc n*(g*a*g⁻¹)=g*((g⁻¹*n*g)*a)*g⁻¹:=by group
     _=g*(a*(g⁻¹*n*g))*g⁻¹:=by rw[h1]
     _=g*a*g⁻¹*n:=by group,
   by rw[conj_pow,ha.2.2,ZG,ZH]⟩⟩
  have d6:W≠⊥:=by
   haveI:Qr N:=N.nontrivial_iff_ne_bot.mpr hNbot;have e6:=c1.center_nontrivial
   have e7:2∣Nat.card (Subgroup.center N) :=
    (c1.to_subgroup (Subgroup.center N)).card_eq_or_dvd.resolve_left
     (λh1=>(ZY.mpr (Zm.mp h1).1) e6)
   obtain⟨w,hw⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center N) 2 e7;intro hb
   have d7:w.1.1∈W:=⟨w.1.2,λn hn =>
    Zv Subtype.val (YU.mp w.2 ⟨n,hn⟩),
    by
     have h0:(w^2).1.1=1:=Zv (λu:Subgroup.center N=>u.1.1) (hw▸Zu w)
     simpa[Zq] using h0⟩
   rw[hb] at d7;have hw1:w=1:=YR (YR d7);rw[hw1,orderOf_one] at hw;omega
  have c8:IsPGroup 2 W:=c1.of_injective (Subgroup.inclusion (λ_ h=>h.1)) (Subgroup.inclusion_injective _);haveI:Qq W:=Fintype.ofFinite W
  obtain⟨χ,d9,Y,a4,d1⟩:=Xv act c0 a5 W c8 d6
   (λa ha b hb=>hb.2.1 a ha.1) (λ_ h=>h.2.2)
  have X (k:ℕ) (w:H) (hw:w∈W):(E^k)⁻¹*w*E^k∈W:=by simpa[ZL] using c2.conj_mem w hw (E^k)⁻¹
  let L (k:ℕ):W→*ℤˣ :=
   { toFun:=λw=>χ ⟨(E^k)⁻¹*w.1*E^k,X k w.1 w.2⟩
     map_one':=by
      have:(⟨(E^k)⁻¹*(1:W).1*E^k,X k (1:W).1 W.one_mem⟩:W)=1 :=
       YR (by change(E^k)⁻¹*1*E^k=1;group)
      rw[this,Zy]
     map_mul':=λa b=>by
      rw[<-Zw];congr 1;apply YR;change(E^k)⁻¹*(a.1*b.1)*E^k=((E^k)⁻¹*a.1*E^k)*((E^k)⁻¹*b.1*E^k)
      group }
  have b2 (w:W):L 0 w*L 1 w*L 2 w=1:=by
   dsimp[L];rw[<-Zw,<-Zw]
   have h1:(⟨(E^0)⁻¹*w.1*E^0,X 0 w.1 w.2⟩:W) *
    ⟨(E^1)⁻¹*w.1*E^1,X 1 w.1 w.2⟩ *
    ⟨(E^2)⁻¹*w.1*E^2,X 2 w.1 w.2⟩=1:=YR (by
    change((E^0)⁻¹*w.1*E^0)*((E^1)⁻¹*w.1*E^1)*((E^2)⁻¹*w.1*E^2)=1;simp only[Q1,inv_one,ZF,ZG,ZN]
    exact a0 ⟨w.1,w.2.1⟩)
   rw[h1,Zy]
  have b7:L 0=χ:=MonoidHom.ext λw=>by
   dsimp[L];congr 1;apply YR;change(E^0)⁻¹*w.1*E^0=w.1;simp
  have b3:∀i j:Fin 3,i≠j->L i≠L j:=by
   have U (a:ℕ) (w:W):L (a+1) w=L a ⟨E⁻¹*w.1*E,by simpa using X 1 w.1 w.2⟩:=by dsimp[L];congr 1;apply YR;change(E^(a+1))⁻¹*w.1*E^(a+1)=(E^a)⁻¹*(E⁻¹*w.1*E)*E^a;rw[ZE];group
   have c9 (w:W):L 3 w=L 0 w:=by
    dsimp[L];congr 1;apply YR;change(E^3)⁻¹*w.1*E^3=(E^0)⁻¹*w.1*E^0
    have hcomm:(E^3)⁻¹*w.1*E^3=w.1:=by
     calc (E^3)⁻¹*w.1*E^3=(E^3)⁻¹*(w.1*E^3):=by group
      _=(E^3)⁻¹*(E^3*w.1):=by rw[<-d3 w.1 w.2.1]
      _=w.1:=by group
    rw[Q1,inv_one,ZF,ZG,hcomm]
   have d0:L 0≠L 1:=λheq=>d9 (MonoidHom.ext λw=>by
    have h1:L 1 w=L 0 w:=(Zv (λf:W→*ℤˣ=>f w) heq).symm;have h2:L 2 w=L 1 w:=(by rw[U 1 w,<-heq,<-U 0 w,h1]);have hp:=b2 w;rw[h2,h1,b7] at hp;have hsq:χ w*χ w=1:=Units.ext (Xb (χ w))
    rw[hsq,ZF] at hp;exact hp)
   have h12:L 1≠L 2:=λheq=>d0 (MonoidHom.ext λw=>by
    have h1:=Zv (λf:W→*ℤˣ=>f ⟨E*w.1*E⁻¹,c2.conj_mem w.1 w.2 E⟩) heq;have hl:L 1 ⟨E*w.1*E⁻¹,c2.conj_mem w.1 w.2 E⟩=L 0 w:=(by dsimp[L];congr 1;apply YR;change(E^1)⁻¹*(E*w.1*E⁻¹)*E^1=(E^0)⁻¹*w.1*E^0;rw[ZN,Q1];group);have hr:L 2 ⟨E*w.1*E⁻¹,c2.conj_mem w.1 w.2 E⟩=L 1 w:=by dsimp[L];congr 1;apply YR;change(E^2)⁻¹*(E*w.1*E⁻¹)*E^2=(E^1)⁻¹*w.1*E^1;rw[ZC,ZN];group
    rw[hl,hr] at h1;exact h1)
   have d8:L 0≠L 2:=λheq=>h12 (MonoidHom.ext λw=>by
    have h1:=Zv (λf:W→*ℤˣ=>f ⟨E⁻¹*w.1*E,by simpa using X 1 w.1 w.2⟩) heq;rw[<-U 0 w,<-U 2 w,c9 w,heq] at h1
    exact h1)
   intro i j d2;fin_cases i<;>fin_cases j
   . exact(d2 rfl).elim
   . exact d0
   . exact d8
   . exact d0.symm
   . exact(d2 rfl).elim
   . exact h12
   . exact d8.symm
   . exact h12.symm
   . exact(d2 rfl).elim
  let vk (k:Fin 3):V:=act (E^(k:ℕ)) Y
  have a1 (k:Fin 3) (w:W):act w.1 (vk k)=(vk k)^(L k w:ℤ):=by
   dsimp[vk];have hconj:w.1*E^(k:ℕ)=E^(k:ℕ)*((E^(k:ℕ))⁻¹*w.1*E^(k:ℕ)):=(by group);rw[<-J,hconj,J,d1 ⟨(E^(k:ℕ))⁻¹*w.1*E^(k:ℕ),X k w.1 w.2⟩,map_zpow];rfl
  let v:V:=∏ k:Fin 3,vk k
  have a2 (j:Fin 3):∏ w:W,(act w.1 v)^(L j w:ℤ)=(vk j)^Fintype.card W:=by
   have c3:∏ w:W,(act w.1 v)^(L j w:ℤ) =
    ∏ k:Fin 3,∏ w:W,(act w.1 (vk k))^(L j w:ℤ):=by
    have U (w:W):(act w.1 v)^(L j w:ℤ)=∏ k:Fin 3,(act w.1 (vk k))^(L j w:ℤ):=by
     dsimp[v];rw[map_prod];rcases X3 (L j w) with h|h
     . simp[h]
     . simp[h,Finset.prod_inv_distrib]
    simp_rw[U]
    exact Finset.prod_comm
   rw[c3]
   rw[Finset.prod_eq_single j (λk _ hkj =>
    XM act a5 W (L j) (L k) (b3 j k hkj.symm) (a1 k))
    (λh=>(h (Qi j)).elim)]
   exact Y3 act W (L j) (a1 j)
  have c4:v≠1:=by
   intro c5;have h0:=a2 0;rw[c5] at h0;simp only[Zy,one_zpow,Finset.prod_const_one] at h0
   have a3:Y^Fintype.card W=1:=by
    have:vk 0=Y:=(by dsimp[vk];simp);rw[this] at h0;exact h0.symm
   obtain⟨r,hr⟩:=c8.exists_card_eq;rw[<-Z5,hr] at a3;exact a4 (Xs a5 a3)
  obtain⟨c,b8,b9⟩:=a9 v c4;let n:=c^2;have hnN:n∈N:=c6 c b8
  have e8:act n v=v⁻¹:=by
   have h4:act n v=v^4:=(by dsimp[n];rw[ZC,J,b9,Zz,b9,<-ZO]);rw[h4];apply ZV;rw[<-ZD,a5 v]
  have a7 (j:Fin 3):act n (vk j)=(vk j)⁻¹:=by
   have hcomm:∏ w:W,(act w.1 (act n v))^(L j w:ℤ)=act n (∏ w:W,(act w.1 v)^(L j w:ℤ)):=by
    conv_rhs=>rw[map_prod]
    refine Finset.prod_congr rfl λw _=>?_;rw[map_zpow,<-J,<-J,w.2.2.1 n hnN]
   have a8:∏ w:W,(act w.1 v⁻¹)^(L j w:ℤ)=(∏ w:W,(act w.1 v)^(L j w:ℤ))⁻¹:=by
    conv_rhs=>rw[<-Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl λw _=>?_;rw[Zx,inv_zpow]
   rw[e8,a8,a2 j,Zz] at hcomm;have b0:(act n (vk j)*vk j)^Fintype.card W=1:=(by rw[mul_pow,<-hcomm,ZI]);obtain⟨r,hr⟩:=c8.exists_card_eq;rw[<-Z5,hr] at b0;exact ZV (Xs a5 b0)
  have h0:act n Y=Y⁻¹:=(by have:=a7 0;dsimp[vk] at this;simpa using this);have h1:act (E⁻¹*n*E) Y=Y⁻¹:=(by have U:=a7 1;dsimp[vk] at U;rw[ZN] at U;rw[J,J,U,Zx,<-J,ZI,Zy];rfl);have h2:act ((E^2)⁻¹*n*E^2) Y=Y⁻¹:=by have U:=a7 2;dsimp[vk] at U;rw[J,J,U,Zx,<-J,ZI,Zy];rfl
  have hbad:Y=Y⁻¹:=by
   calc Y=act 1 Y:=by rw[Zy];rfl
    _=act (n*(E⁻¹*n*E)*((E^2)⁻¹*n*E^2)) Y:=by rw[a0 ⟨n,hnN⟩]
    _=act n (act (E⁻¹*n*E) (act ((E^2)⁻¹*n*E^2) Y)):=by rw[J,J]
    _=Y⁻¹:=by rw[h2,Zx,h1,ZL,h0]
  have hsq:Y^2=1:=(by rw[ZC];conv_rhs=>rw[<-ZH Y];rw[<-hbad]);exact a4 (Xk a5 hsq)
lemma XU {P:Type*}[Group P][Qq P](d6:IsPGroup 3 P)(x:P)(hox:orderOf x=9)(hc:Nat.card (Subgroup.centralizer ({x}:Set P))≤9)(g0:Nat.card (P⧸X0 P 3)=9):∃P1:Qo P,(∀e:Qp P,∀p∈P1,e p∈P1)/\Nat.card (P⧸P1)=3:=by
 classical
 haveI:Fact (Qt 3):=⟨Z2⟩;haveI:(X0 P 3).Normal:=X9 P 3
 have j0:27≤Nat.card P:=by
  have hd:=YW (X0 P 3);rw[g0] at hd
  have b9:X0 P 3≠⊥:=by
   intro hbot;have hx3:x^3=1:=(by have hmem:=Xj 3 x;rw[hbot] at hmem;exact hmem);have n4:9∣3:=hox▸Zr hx3;omega
  obtain⟨r,hr⟩:=(d6.to_subgroup (X0 P 3)).exists_card_eq;have b4:1<3^r:=hr▸(X0 P 3).one_lt_card_iff_ne_bot.mpr b9
  have h3le:3≤3^r:=by
   cases r with
   | zero=>simp at b4
   | succ r'=>exact le_trans (by decide:3≤3^1) (Nat.pow_le_pow_right (by decide:0<3) (by omega))
  rw[hd,hr];omega
 by_cases hP27:Nat.card P=27
 ·
  have b2:Nat.card (X0 P 3)=3:=by have hd:=YW (X0 P 3);rw[hP27,g0] at hd;omega
  have c7:∀u∈X0 P 3,∀p:P,p*u=u*p:=by
   have b9:X0 P 3≠⊥:=(by intro hb;rw[hb,Subgroup.card_bot] at b2;omega);have g3:=Xg d6 (X0 P 3) b9
   have heq:X0 P 3⊓Subgroup.center P=X0 P 3:=by
    have hd:=Zg (inf_le_left:X0 P 3⊓Subgroup.center P≤X0 P 3);rw[b2] at hd;rcases(Q7 Z2).mp hd with h1|h3
    . exfalso;exact g3 (Zh _ h1)
    . exact YZ inf_le_left (b2.trans_le h3.ge)
   intro u hu p;have hmem:u∈Subgroup.center P:=(heq.symm▸hu).2;exact YU.mp hmem p
  have d7:∀u∈X0 P 3,u^3=1:=λu hu=>by
   have h1:(⟨u,hu⟩:X0 P 3)^Nat.card (X0 P 3)=1:=pow_card_eq_one';rw[b2] at h1;simpa[Zq] using Zv Subtype.val h1
  let φ:P→*X0 P 3 :=
   { toFun:=λp=>⟨p^3,Xj 3 p⟩
     map_one':=YR (ZZ 3)
     map_mul':=λa b=>YR (by
      change(a*b)^3=a^3*b^3;let c:=b*a*b⁻¹*a⁻¹;have c8:c∈X0 P 3:=Xe 3 b a
      have l7:b*a=a*b*c:=by
       have h1:=c7 c c8 (a*b)
       calc b*a=c*(a*b):=by dsimp[c];group
        _=a*b*c:=h1.symm
      have hca:a*c=c*a:=c7 c c8 a;have j3:b*c=c*b:=c7 c c8 b
      have hpow:(a*b)^3=a^3*b^3*c^3:=by
       calc (a*b)^3=a*(b*a)*(b*a)*b:=by rw[ZD,ZC];group
        _=a*(a*b*c)*(a*b*c)*b:=by rw[l7]
        _=a*a*b*(c*a)*b*(c*b):=by group
        _=a*a*b*(a*c)*b*(b*c):=by rw[<-hca,<-j3]
        _=a*a*(b*a)*(c*b)*b*c:=by group
        _=a*a*(a*b*c)*(b*c)*b*c:=by rw[l7,<-j3]
        _=a*a*a*b*(c*b)*(c*b)*c:=by group
        _=a*a*a*b*(b*c)*(b*c)*c:=by rw[<-j3]
        _=a*a*a*b*b*(c*b)*c*c:=by group
        _=a*a*a*b*b*(b*c)*c*c:=by rw[<-j3]
        _=a^3*b^3*c^3:=by rw[ZD,ZC,ZD,ZC,ZD,ZC];group
      rw[hpow,d7 c c8,ZG]) }
  have c9:φ.range≠⊥:=by intro hb;have hmem:φ x∈φ.range:=⟨x,rfl⟩;rw[hb] at hmem;have hx3:x^3=1:=Zv Subtype.val hmem;have n4:9∣3:=hox▸Zr hx3;omega
  have c1:φ.range=⊤:=by
   have hd:=φ.range.card_subgroup_dvd_card;rw[b2] at hd;rcases(Q7 Z2).mp hd with h1|h3
   . exfalso;exact c9 (Zh _ h1)
   . exact Zi _ (h3.trans b2.symm)
  refine⟨φ.ker,λe p hp=>?_,?_⟩
  . apply Z7.mpr;apply YR
    change(e p)^3=1;rw[<-Zz,show p^3=1 from Zv Subtype.val (Z7.mp hp),Zy]
  . change φ.ker.index=3
    rw[Zk,c1,YY,b2]
 ·
  have hPge81:81≤Nat.card P:=by
   obtain⟨r,hr⟩:=d6.exists_card_eq;rw[hr] at j0 hP27 ⊢
   have l8:4≤r:=by
    by_contra! hlt
    interval_cases r<;>omega
   exact le_trans (by decide:81≤3^4) (Nat.pow_le_pow_right (by decide:0<3) l8)
  let X:Qo P:=commutator P;haveI:X.Normal:=Subgroup.commutator_normal ⊤ ⊤;have b8:X≤X0 P 3:=Zc.mpr λa _ b _=>Xe 3 a b
  have U:X=X0 P 3:=by
   have l9:=Xh d6 x hc
   have g4:9≤Nat.card (P⧸X):=by
    let f:P⧸X→*P⧸X0 P 3:=QuotientGroup.lift X (QuotientGroup.mk' (X0 P 3))
     (λa ha=>(YP a).mpr (b8 ha))
    have hsurj:Function.Surjective f:=λy=>by
     obtain⟨p,rfl⟩:=YQ (X0 P 3) y;exact⟨QuotientGroup.mk' X p,rfl⟩
    have h1:=f.ker.card_mul_index;rw[Zk,Z8.mpr hsurj,YY,g0] at h1;have hpos:0<Nat.card f.ker:=Zl;have:=Nat.mul_le_mul_right 9 hpos;omega
   have k9:Nat.card (P⧸X)=9:=Qf l9 g4;have e9:Nat.card X=Nat.card (X0 P 3):=(by have h1:=YW X;have h2:=YW (X0 P 3);rw[k9] at h1;rw[g0] at h2;omega);exact YZ b8 e9.ge
  have a1:Nat.card (P⧸X)=9:=(by rw[U,g0]);have hK2_ge9:9≤Nat.card X:=(by have h1:=YW X;rw[a1] at h1;omega);let K3:Qo P:=Subgroup.closure {g:P|∃a:P,∃b∈X,g=a*b*a⁻¹*b⁻¹}
  have c3:∀e:Qp P,∀g∈K3,e g∈K3:=λe g hg=>by
   have hle:K3≤K3.comap e.toMonoidHom:=by
    rw[Zo];rintro _ ⟨a,b,hb,rfl⟩;change e (a*b*a⁻¹*b⁻¹)∈K3;simp only[Zw,Zx];apply Zn;have n5:e b∈X:=(by rw[U];exact X6 3 e (U▸hb));exact⟨e a,e b,n5,rfl⟩
   exact hle hg
  haveI:K3.Normal:=⟨λg hg p=>c3 (MulAut.conj p) g hg⟩;have Y:K3≤X:=by rw[Zo];rintro _ ⟨a,b,_,rfl⟩;exact Zb (YX a) (YX b)
  have hK2_K3_le3:Nat.card (X⧸K3.subgroupOf X)≤3:=by
   let q3:=QuotientGroup.mk' K3;let Q3:=P⧸K3;let J:Qo Q3:=X.map q3
   have d8:Nat.card (X⧸K3.subgroupOf X)=Nat.card J:=by
    let φ:X→*J :=
     { toFun:=λu=>⟨q3 u.1,⟨u.1,u.2,rfl⟩⟩
       map_one':=YR (Zy q3)
       map_mul':=λa b=>YR (Zw q3 a.1 b.1) }
    have hsurj:Function.Surjective φ:=(by rintro⟨_,u,hu,rfl⟩;exact⟨⟨u,hu⟩,rfl⟩);have hker:φ.ker=K3.subgroupOf X:=(by ext u;simp only[Z7,Subgroup.mem_subgroupOf,Subtype.ext_iff,OneMemClass.coe_one];exact YP u.1);have h1:=φ.ker.card_mul_index;rw[Zk,Z8.mpr hsurj,YY,hker] at h1;have h2:=YW (K3.subgroupOf X);have hpos:0<Nat.card (K3.subgroupOf X):=Zl;nlinarith
   rw[d8]
   have b0:∀u∈J,∀y:Q3,y*u=u*y:=by
    rintro _ ⟨b,hb,rfl⟩ y;obtain⟨a,rfl⟩:=YQ K3 y
    have h1:q3 (a*b*a⁻¹*b⁻¹)=1 :=
     (YP _).mpr (Zn ⟨a,b,hb,rfl⟩)
    simp only[Zw,Zx] at h1;exact Zs.mp (ZW.mp h1)
   have f0:∀y:P⧸X,y^3=1:=λy=>by
    obtain⟨g,rfl⟩:=YQ X y;rw[<-Zz];exact(YP _).mpr (U.symm▸Xj 3 g)
   have c4:∀y1 y2:P⧸X,y1*y2=y2*y1:=λy1 y2=>by
    obtain⟨g1,rfl⟩:=YQ X y1;obtain⟨g2,rfl⟩:=YQ X y2;apply ZW.mp;rw[<-Zw,<-Zw,<-Zx,<-Zw];apply(YP _).mpr;have hc:=Zb (YX g1) (YX g2);change g1*g2*(g2*g1)⁻¹∈X;have l0:g1*g2*(g2*g1)⁻¹=g1*g2*g1⁻¹*g2⁻¹:=(by group);rw[l0];exact hc
   have hU_nt:Qr (P⧸X):=Zd.mp (by rw[a1];decide);obtain⟨ua,n1⟩:=exists_ne (1:P⧸X);obtain⟨a,ha⟩:=YQ X ua
   have c5:Nat.card (Subgroup.zpowers ua)=3:=by
    have h3:ua^3=1:=f0 ua;rw[Z4]
    exact((Q7 Z2).mp (Zr h3)).resolve_left
     (λh1=>n1 (Zt.mp h1))
   have j4:∃ub:P⧸X,ub∉Subgroup.zpowers ua:=by
    by_contra! hall
    have htop:Subgroup.zpowers ua=⊤:=eq_top_iff.mpr λu _=>hall u;have h1:Nat.card (P⧸X)=3:=(by rw[<-YY,<-htop,c5]);rw[a1] at h1;omega
   obtain⟨ub,o1⟩:=j4;obtain⟨b,hb⟩:=YQ X ub
   have j5:Subgroup.zpowers ua⊔Subgroup.zpowers ub=⊤:=by
    have hlt:Subgroup.zpowers ua<Subgroup.zpowers ua⊔Subgroup.zpowers ub :=
     Q2 le_sup_left λheq=>o1 (heq.symm▸Qh (Zf ub))
    have hgt3:3<Nat.card (Subgroup.zpowers ua⊔Subgroup.zpowers ub:Qo (P⧸X)) :=
     c5▸Q2 (Zj hlt.le) (λh=>hlt.ne (YZ hlt.le h.ge))
    have hd:=(Subgroup.zpowers ua⊔Subgroup.zpowers ub:Qo (P⧸X)).card_subgroup_dvd_card;rw[a1] at hd;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd;interval_cases k<;>try omega
    exact Zi _ (by rw[hk,a1];rfl)
   let c0:Q3:=q3 a*q3 b*(q3 a)⁻¹*(q3 b)⁻¹
   have hc0_in:c0∈J:=⟨a*b*a⁻¹*b⁻¹,Zb (YX a) (YX b),
    by change q3 (a*b*a⁻¹*b⁻¹)=c0;simp[c0,Zw,Zx]⟩
   have L:∀u v w:Q3,
    (u*v)*w*(u*v)⁻¹*w⁻¹=(u*w*u⁻¹*w⁻¹)*(v*w*v⁻¹*w⁻¹):=λu v w=>by
    have e8:v*w*v⁻¹*w⁻¹∈J:=by
     obtain⟨v0,rfl⟩:=YQ K3 v;obtain⟨w0,rfl⟩:=YQ K3 w
     exact⟨v0*w0*v0⁻¹*w0⁻¹,Zb (YX _) (YX _),
      by change q3 (v0*w0*v0⁻¹*w0⁻¹)=q3 v0*q3 w0*(q3 v0)⁻¹*(q3 w0)⁻¹;simp only[Zw,Zx]⟩
    have d3:=b0 _ e8 u
    calc u*v*w*(u*v)⁻¹*w⁻¹=u*(v*w*v⁻¹*w⁻¹)*(w*u⁻¹*w⁻¹):=by group
     _=(v*w*v⁻¹*w⁻¹)*u*(w*u⁻¹*w⁻¹):=by rw[d3]
     _=(v*w*v⁻¹*w⁻¹)*(u*w*u⁻¹*w⁻¹):=by group
     _=(u*w*u⁻¹*w⁻¹)*(v*w*v⁻¹*w⁻¹):=(b0 _ e8 _).symm
   have c2:∀y1 y2:Q3,y1*y2*y1⁻¹*y2⁻¹∈Subgroup.zpowers c0:=by
    have hdecomp (y:Q3):∃i j:ℤ,∃k∈J,y=(q3 a)^i*(q3 b)^j*k:=by
     obtain⟨p,rfl⟩:=YQ K3 y
     have n6:QuotientGroup.mk' X p∈Subgroup.zpowers ua⊔Subgroup.zpowers ub :=
      j5.symm▸YX _
     let S:Qo (P⧸X) :=
      { carrier:={w|∃i j:ℤ,w=ua^i*ub^j}
        one_mem':=⟨0,0,by simp⟩
        mul_mem':=by
         rintro _ _ ⟨i1,j1,rfl⟩ ⟨i2,j2,rfl⟩;have d3:ub^j1*ua^i2=ua^i2*ub^j1:=c4 _ _;refine⟨i1+i2,j1+j2,?_⟩;rw[ZQ,ZQ]
         calc ua^i1*ub^j1*(ua^i2*ub^j2)=ua^i1*(ub^j1*ua^i2)*ub^j2:=by group
          _=ua^i1*(ua^i2*ub^j1)*ub^j2:=by rw[d3]
          _=ua^i1*ua^i2*(ub^j1*ub^j2):=by group
        inv_mem':=by
         rintro _ ⟨i,j,rfl⟩;have d3:ub^(-j)*ua^(-i)=ua^(-i)*ub^(-j):=c4 _ _;refine⟨-i,-j,?_⟩
         rw[Q5,<-zpow_neg,<-zpow_neg,d3] }
     have hle:Subgroup.zpowers ua⊔Subgroup.zpowers ub≤S:=sup_le
      (λ_ ⟨i,hi⟩=>⟨i,0,by simpa using hi.symm⟩)
      (λ_ ⟨j,hj⟩=>⟨0,j,by simpa using hj.symm⟩)
     obtain⟨i,j,o2⟩:=hle n6
     have m0:(a^i*b^j)⁻¹*p∈X:=(YP _).mp (by
      change QuotientGroup.mk' X ((a^i*b^j)⁻¹*p)=1
      rw[Zw,Zx,Zw,map_zpow,map_zpow,ha,hb,o2,ZI])
     refine⟨i,j,q3 ((a^i*b^j)⁻¹*p),⟨_,m0,rfl⟩,?_⟩;change q3 p=q3 a^i*q3 b^j*q3 ((a^i*b^j)⁻¹*p);rw[Zw,Zx,Zw,map_zpow,map_zpow];group
    have a4 (u v:Q3) (i:ℤ):(u^i)*v*(u^i)⁻¹*v⁻¹=(u*v*u⁻¹*v⁻¹)^i:=by
     induction i using Int.induction_on with
     | zero=>simp
     | succ n ih=>rw[ZQ,ZR,L,ih,ZQ,ZR]
     | pred n ih =>
      have hinv:u⁻¹*v*(u⁻¹)⁻¹*v⁻¹=(u*v*u⁻¹*v⁻¹)⁻¹:=(by have h1:=L u u⁻¹ v;rw[ZH,ZF,inv_one,ZG,ZH] at h1;exact ZU h1.symm);rw[zpow_sub,ZR,L,ih,hinv,zpow_sub,ZR]
    have a2 (u v:Q3):u*v*u⁻¹*v⁻¹=(v*u*v⁻¹*u⁻¹)⁻¹:=(by apply ZV;group);have a7 (z:Q3) (j:ℤ):(z^j)⁻¹=(z⁻¹)^j:=(inv_zpow (z:P⧸K3) j).symm
    have b1 (u v:Q3) (j:ℤ):u*(v^j)*u⁻¹*(v^j)⁻¹=(u*v*u⁻¹*v⁻¹)^j:=by
     calc u*v^j*u⁻¹*(v^j)⁻¹=((v^j)*u*(v^j)⁻¹*u⁻¹)⁻¹:=a2 u (v^j)
      _=((v*u*v⁻¹*u⁻¹)^j)⁻¹:=by rw[a4 v u j]
      _=((v*u*v⁻¹*u⁻¹)⁻¹)^j:=a7 _ j
      _=(u*v*u⁻¹*v⁻¹)^j:=by rw[<-a2 u v]
    have a3 (u v w:Q3):u*(v*w)*u⁻¹*(v*w)⁻¹=(u*v*u⁻¹*v⁻¹)*(u*w*u⁻¹*w⁻¹):=by
     have h1:u*v*u⁻¹*v⁻¹∈J:=by
      obtain⟨u0,rfl⟩:=YQ K3 u;obtain⟨v0,rfl⟩:=YQ K3 v
      exact⟨u0*v0*u0⁻¹*v0⁻¹,Zb (YX _) (YX _),
       by change q3 (u0*v0*u0⁻¹*v0⁻¹)=q3 u0*q3 v0*(q3 u0)⁻¹*(q3 v0)⁻¹;simp only[Zw,Zx]⟩
     calc u*(v*w)*u⁻¹*(v*w)⁻¹=((v*w)*u*(v*w)⁻¹*u⁻¹)⁻¹:=a2 u (v*w)
      _=((v*u*v⁻¹*u⁻¹)*(w*u*w⁻¹*u⁻¹))⁻¹:=by rw[L v w u]
      _=(w*u*w⁻¹*u⁻¹)⁻¹*(v*u*v⁻¹*u⁻¹)⁻¹:=by apply ZS;rw[mul_assoc,mul_inv_cancel_left,mul_inv_cancel]
      _=(u*w*u⁻¹*w⁻¹)*(u*v*u⁻¹*v⁻¹):=by rw[<-a2 u w,<-a2 u v]
      _=(u*v*u⁻¹*v⁻¹)*(u*w*u⁻¹*w⁻¹):=b0 _ h1 _
    intro y1 y2;obtain⟨i1,j1,k1,hk1,rfl⟩:=hdecomp y1;obtain⟨i2,j2,k2,hk2,rfl⟩:=hdecomp y2;have m1 (w:Q3):k1*w*k1⁻¹*w⁻¹=1:=(by rw[(b0 k1 hk1 w).symm];group);have m2 (w:Q3):w*k2*w⁻¹*k2⁻¹=1:=(by rw[b0 k2 hk2 w];group);have n7:(q3 a)^i1*(q3 a)^i2*((q3 a)^i1)⁻¹*((q3 a)^i2)⁻¹=1:=(by rw[<-ZQ,<-zpow_neg,<-zpow_neg,<-ZQ,<-ZQ,show i1+i2+-i1+-i2=0 by ring,zpow_zero]);have n8:(q3 b)^j1*(q3 b)^j2*((q3 b)^j1)⁻¹*((q3 b)^j2)⁻¹=1:=(by rw[<-ZQ,<-zpow_neg,<-zpow_neg,<-ZQ,<-ZQ,show j1+j2+-j1+-j2=0 by ring,zpow_zero]);have b5 (z:Q3) (m n:ℤ):(z^m)^n=z^(m*n):=(zpow_mul z m n).symm;have l1:(q3 a)^i1*(q3 b)^j2*((q3 a)^i1)⁻¹*((q3 b)^j2)⁻¹=c0^(j2*i1):=by rw[a4,b1,b5]
    have l2:(q3 b)^j1*(q3 a)^i2*((q3 b)^j1)⁻¹*((q3 a)^i2)⁻¹=(c0^(i2*j1))⁻¹:=by
     have j6:q3 b*q3 a*(q3 b)⁻¹*(q3 a)⁻¹=c0⁻¹:=(by dsimp[c0];apply ZV;group);rw[a4,b1,j6,<-a7,<-a7,b5]
    rw[L,m1,ZG,a3,m2,ZG,L,a3,a3,
     n7,n8,ZF,ZG,l1,l2]
    exact(Subgroup.zpowers c0).mul_mem ((Subgroup.zpowers c0).zpow_mem (Zf c0) _)
     ((Subgroup.zpowers c0).inv_mem ((Subgroup.zpowers c0).zpow_mem (Zf c0) _))
   have g5:J≤Subgroup.zpowers c0:=by
    rintro _ ⟨u,hu,rfl⟩
    have hle:X≤(Subgroup.zpowers c0).comap q3:=Zc.mpr λu1 _ u2 _=>by
     change q3 (u1*u2*u1⁻¹*u2⁻¹)∈Subgroup.zpowers c0;simp only[Zw,Zx];exact c2 (q3 u1) (q3 u2)
    exact hle hu
   have f1:c0^3=1:=by
    have j7:a^3∈X:=U.symm▸Xj 3 a;have d4:(q3 a)^3*q3 b*((q3 a)^3)⁻¹*(q3 b)⁻¹=c0^3:=(by have h1:=L (q3 a) (q3 a) (q3 b);have h2:=L (q3 a^2) (q3 a) (q3 b);rw[show (3:ℕ)=2+1 by rfl,ZM,ZN,h2,ZC,h1];dsimp[c0];rw[show (3:ℕ)=2+1 by rfl,ZM,ZN,ZC]);rw[<-d4,<-Zz];rw[(b0 (q3 (a^3)) ⟨a^3,j7,rfl⟩ (q3 b)).symm];group
   have hd:orderOf c0∣3:=Zr f1;exact(Zj g5).trans (by rw[Z4];exact Qa (by decide) hd)
  have j8:K3≠⊥:=by
   intro hb;have h1:=YW (K3.subgroupOf X)
   have d9:Nat.card (K3.subgroupOf X)=1:=by
    have:K3.subgroupOf X=⊥:=(by rw[hb];ext u;simp);rw[this,Subgroup.card_bot]
   rw[d9,ZG] at h1;omega
  let K4:Qo P:=Subgroup.closure {g:P|∃a:P,∃b∈K3,g=a*b*a⁻¹*b⁻¹}
  have c6:∀e:Qp P,∀g∈K4,e g∈K4:=λe g hg=>by
   have hle:K4≤K4.comap e.toMonoidHom:=(by rw[Zo];rintro _ ⟨a,b,hb,rfl⟩;change e (a*b*a⁻¹*b⁻¹)∈K4;simp only[Zw,Zx];exact Zn ⟨e a,e b,c3 e b hb,rfl⟩);exact hle hg
  haveI:K4.Normal:=⟨λg hg p=>c6 (MulAut.conj p) g hg⟩;have W:K4≤K3:=by rw[Zo];rintro _ ⟨a,b,hb,rfl⟩;exact K3.mul_mem (‹K3.Normal›.conj_mem b hb a) (K3.inv_mem hb)
  have b3:K4<K3:=by
   apply Q2 W;intro heq;let S:Set (Qo P):={N|N.Normal/\N<K3};have d0:S.Finite:=Set.toFinite _;let k7:=d0.toFinset;have m3:k7.Nonempty:=⟨⊥,d0.mem_toFinset.mpr ⟨inferInstance,bot_lt_iff_ne_bot.mpr j8⟩⟩;obtain⟨N0,k5,k6⟩:=Finset.exists_max_image k7 (λN=>Nat.card N) m3;have a6:=d0.mem_toFinset.mp k5;haveI:N0.Normal:=a6.1;let q0:=QuotientGroup.mk' N0;let f4:Qo (P⧸N0):=K3.map q0;haveI:f4.Normal:=Subgroup.Normal.map ‹K3.Normal› q0 (YQ N0);have g6:f4≠⊥:=(by intro hb;apply a6.2.ne;apply Qf a6.2.le;intro k hk;have hmem:q0 k∈f4:=⟨k,hk,rfl⟩;rw[hb] at hmem;exact(YP k).mp hmem);have g3:=Xg (d6.to_quotient N0) f4 g6;let Z0:Qo P:=(f4⊓Subgroup.center (P⧸N0)).comap q0;haveI:Z0.Normal:=inferInstance
   have hN0_lt_Z0:Nat.card N0<Nat.card Z0:=by
    have hle:N0≤Z0:=λn hn=>by
     change QuotientGroup.mk n∈f4⊓Subgroup.center (P⧸N0);rw[(YP n).mpr hn];exact Subgroup.one_mem _
    apply Q2 (Zj hle);intro n3;have l0:=YZ hle n3.ge;apply g3;rw[eq_bot_iff];intro y hy;obtain⟨p,rfl⟩:=YQ N0 y;exact(YP p).mpr (l0.symm▸hy)
   have e0:Z0≤K3:=λp hp=>by
    obtain⟨k,hk,hkp⟩:=hp.1
    have a8:k⁻¹*p∈N0:=(YP _).mp (by
     change q0 (k⁻¹*p)=1;rw[Zw,Zx,hkp,ZI])
    have l3:p=k*(k⁻¹*p):=(by group);rw[l3];exact K3.mul_mem hk (a6.2.le a8)
   have e4:Z0=K3:=(by by_contra hne;have hle:=k6 Z0 (d0.mem_toFinset.mpr ⟨inferInstance,Q2 e0 hne⟩);omega);have e6:K4≤N0:=(by rw[Zo];rintro _ ⟨a,b,hb,rfl⟩;apply(YP (a*b*a⁻¹*b⁻¹)).mp;change q0 (a*b*a⁻¹*b⁻¹)=1;simp only[Zw,Zx];have n9:q0 b∈Subgroup.center (P⧸N0):=(e4.symm▸hb).2;rw[YU.mp n9 (q0 a)];group);exact a6.2.ne (Qf a6.2.le (heq▸e6))
  let Q4:=P⧸K4;let E:=QuotientGroup.mk' K4;have d1:IsPGroup 3 Q4:=d6.to_quotient K4
  have g7:Nat.card (Subgroup.centralizer ({E x}:Set Q4))≤9 :=
   XD d6 x hc K4
  let a0:Qo Q4:=K3.map E;let J:Qo Q4:=X.map E;have d5:a0≠⊥:=by intro hb;apply b3.ne;apply Qf W;intro k hk;have hmem:E k∈a0:=⟨k,hk,rfl⟩;rw[hb] at hmem;exact(YP k).mp hmem
  have d2:a0≤Subgroup.center Q4:=by
   rintro _ ⟨b,hb,rfl⟩;refine YU.mpr λy=>?_;obtain⟨a,rfl⟩:=YQ K4 y
   have h1:E (a*b*a⁻¹*b⁻¹)=1 :=
    (YP _).mpr (Zn ⟨a,b,hb,rfl⟩)
   simp only[Zw,Zx] at h1;exact Zs.mp (ZW.mp h1)
  have a5:K3<X:=by
   apply Q2 Y;intro heq
   have j9:K4=K3:=by
    change Subgroup.closure {g:P|∃a:P,∃b∈K3,g=a*b*a⁻¹*b⁻¹} =
     Subgroup.closure {g:P|∃a:P,∃b∈X,g=a*b*a⁻¹*b⁻¹}
    congr 1;ext g;simp[heq]
   exact b3.ne j9
  have hQ4_ge27:27≤Nat.card Q4:=by
   have g8:Nat.card a0<Nat.card J:=by
    have hlt:a0<J:=Q2 (by rintro _ ⟨k,hk,rfl⟩;exact⟨k,Y hk,rfl⟩)
     λheq=>by
      apply a5.ne;apply Qf Y;intro k hk;have hmem:E k∈a0:=heq.symm▸⟨k,hk,rfl⟩;obtain⟨k',hk',hkk⟩:=hmem
      have a8:k'⁻¹*k∈K4:=(YP _).mp (by
       change E (k'⁻¹*k)=1;rw[Zw,Zx,hkk,ZI])
      have m4:k=k'*(k'⁻¹*k):=(by group);rw[m4];exact K3.mul_mem hk' (W a8)
    exact Q2 (Zj hlt.le) (λh=>hlt.ne (YZ hlt.le h.ge))
   have hK3b_ge3:3≤Nat.card a0:=by
    obtain⟨r,hr⟩:=(d1.to_subgroup a0).exists_card_eq;have b4:1<3^r:=hr▸a0.one_lt_card_iff_ne_bot.mpr d5;rw[hr];cases r with
    | zero=>simp at b4
    | succ r'=>exact le_trans (by decide:3≤3^1) (Nat.pow_le_pow_right (by decide:0<3) (by omega))
   have hK2b_ge9:9≤Nat.card J:=by
    obtain⟨r,hr⟩:=(d1.to_subgroup J).exists_card_eq;rw[hr] at g8 ⊢;have m5:2≤r:=(by by_contra! hlt;interval_cases r<;>omega);exact le_trans (by decide:9≤3^2) (Nat.pow_le_pow_right (by decide:0<3) m5)
   have f6:9=Nat.card (Q4⧸J):=by
    let f:Q4→*P⧸X:=QuotientGroup.lift K4 (QuotientGroup.mk' X) (λg hg =>
     (YP g).mpr (Y (W hg)))
    have hsurj:Function.Surjective f:=λy=>by
     obtain⟨p,rfl⟩:=YQ X y;exact⟨E p,rfl⟩
    have hker:f.ker=J:=by
     ext y;obtain⟨p,rfl⟩:=YQ K4 y;constructor
     . intro hp;exact⟨p,(YP p).mp hp,rfl⟩
     . rintro⟨k,hk,hkp⟩
       have a8:k⁻¹*p∈K4:=(YP _).mp (by
        change E (k⁻¹*p)=1;rw[Zw,Zx,hkp,ZI])
       have m6:p∈X:=(by rw[show p=k*(k⁻¹*p) by group];exact X.mul_mem hk (Y (W a8)));exact(YP p).mpr m6
    have h1:=f.ker.card_mul_index;rw[Zk,Z8.mpr hsurj,YY,a1,hker] at h1;have h2:=YW J;have hpos:0<Nat.card J:=Zl;nlinarith
   have h1:=YW J;rw[<-f6] at h1;omega
  have a9:Nat.card a0=3:=by
   have f7:E x∉Subgroup.center Q4:=λhZ=>by
    have htop:Subgroup.centralizer ({E x}:Set Q4)=⊤:=(by rw[Subgroup.centralizer_eq_top_iff_subset];intro y hy;rw[Set.mem_singleton_iff] at hy;rwa[hy]);rw[htop,YY] at g7;omega
   have e7:Subgroup.center Q4<Subgroup.centralizer ({E x}:Set Q4) :=
    Q2 (λz hz=>YV.mpr (YU.mp hz (E x)).symm)
     (λheq=>f7 (heq.symm▸YV.mpr rfl))
   have k0:Nat.card (Subgroup.center Q4)<9 :=
    (Q2 (Zj e7.le) (λh=>e7.ne (YZ e7.le h.ge))).trans_le g7
   obtain⟨r,hr⟩:=(d1.to_subgroup a0).exists_card_eq;have m7:=(Zj d2).trans_lt k0;have b4:=a0.one_lt_card_iff_ne_bot.mpr d5;rw[hr] at m7 b4 ⊢
   have l4:r=1:=by
    by_contra hne
    cases r with
    | zero=>simp at b4
    | succ r' =>
     cases r' with
     | zero=>exact hne rfl
     | succ r'' =>
      have:9≤3^(r''+2):=le_trans (by decide:9≤3^2) (Nat.pow_le_pow_right (by decide:0<3) (by omega));omega
   rw[l4,ZN]
  have b7:Nat.card (J⧸a0.subgroupOf J)=3:=by
   have hsurj:∃f:X⧸K3.subgroupOf X→*J⧸a0.subgroupOf J,Function.Surjective f:=by
    let g:X→*J⧸a0.subgroupOf J :=
     (QuotientGroup.mk' (a0.subgroupOf J)).comp
      { toFun:=λu=>⟨E u.1,⟨u.1,u.2,rfl⟩⟩
        map_one':=YR (Zy E)
        map_mul':=λa b=>YR (Zw E a.1 b.1) }
    refine⟨QuotientGroup.lift (K3.subgroupOf X) g (λu hu =>
     (YP _).mpr ⟨u.1,hu,rfl⟩),λy=>?_⟩
    obtain⟨⟨_,u,hu,rfl⟩,rfl⟩:=YQ (a0.subgroupOf J) y;exact⟨QuotientGroup.mk' (K3.subgroupOf X) ⟨u,hu⟩,rfl⟩
   obtain⟨f,hf⟩:=hsurj;have m8:Nat.card (J⧸a0.subgroupOf J)≤3:=by have h1:=f.ker.card_mul_index;rw[Zk,Z8.mpr hf,YY] at h1;have hpos:0<Nat.card f.ker:=Zl;nlinarith
   have b4:1<Nat.card (J⧸a0.subgroupOf J):=by
    by_contra! hle1
    haveI:Subsingleton (J⧸a0.subgroupOf J):=(Zm.mp (Qf hle1 Zl)).1;apply a5.ne;apply Qf Y;intro k hk
    have h1:(⟨E k,⟨k,hk,rfl⟩⟩:J)∈a0.subgroupOf J :=
     (YP _).mp (Subsingleton.elim _ _)
    obtain⟨k',hk',hkk⟩:=h1
    have a8:k'⁻¹*k∈K4:=(YP _).mp (by
     change E (k'⁻¹*k)=1;have hkk':E k'=E k:=hkk
     rw[Zw,Zx,hkk',ZI])
    rw[show k=k'*(k'⁻¹*k) by group];exact K3.mul_mem hk' (W a8)
   haveI:(a0.subgroupOf J).Normal:=Subgroup.normal_subgroupOf;obtain⟨r,hr⟩:=((d1.to_subgroup J).to_quotient (a0.subgroupOf J)).exists_card_eq;rw[hr] at m8 b4 ⊢
   have l4:r=1:=by
    cases r with
    | zero=>simp at b4
    | succ r' =>
     cases r' with
     | zero=>rfl
     | succ r'' =>
      have:9≤3^(r''+2):=le_trans (by decide:9≤3^2) (Nat.pow_le_pow_right (by decide:0<3) (by omega));omega
   rw[l4,ZN]
  let P1:Qo P :=
   { carrier:={p|∀c∈X,p*c*p⁻¹*c⁻¹∈K4}
     one_mem':=λc _=>by simpa using K4.one_mem
     mul_mem':=λ{a b} ha hb c hc=>by
      have h1:E (a*b*c*(a*b)⁻¹*c⁻¹)=1:=by
       have hbc:E b*E c=E c*E b:=(by have h0:E (b*c*b⁻¹*c⁻¹)=1:=(YP _).mpr (hb c hc);simp only[Zw,Zx] at h0;exact Zs.mp (ZW.mp h0));have l5:E a*E c=E c*E a:=(by have h0:E (a*c*a⁻¹*c⁻¹)=1:=(YP _).mpr (ha c hc);simp only[Zw,Zx] at h0;exact Zs.mp (ZW.mp h0));simp only[Zw,Zx,Q5]
       calc E a*E b*E c*((E b)⁻¹*(E a)⁻¹)*(E c)⁻¹=E a*(E b*E c)*(E b)⁻¹*(E a)⁻¹*(E c)⁻¹:=by group
        _=E a*(E c*E b)*(E b)⁻¹*(E a)⁻¹*(E c)⁻¹:=by rw[hbc]
        _=(E a*E c)*(E a)⁻¹*(E c)⁻¹:=by group
        _=(E c*E a)*(E a)⁻¹*(E c)⁻¹:=by rw[l5]
        _=1:=by group
      exact(YP _).mp h1
     inv_mem':=λ{a} ha c hc=>by
      have l5:E a*E c=E c*E a:=(by have h0:E (a*c*a⁻¹*c⁻¹)=1:=(YP _).mpr (ha c hc);simp only[Zw,Zx] at h0;exact Zs.mp (ZW.mp h0));apply(YP _).mp;change E (a⁻¹*c*(a⁻¹)⁻¹*c⁻¹)=1;simp only[Zw,Zx,ZL]
      calc (E a)⁻¹*E c*E a*(E c)⁻¹=(E a)⁻¹*(E c*E a)*(E c)⁻¹:=by group
       _=(E a)⁻¹*(E a*E c)*(E c)⁻¹:=by rw[l5]
       _=1:=by group }
  have f8:∀e:Qp P,∀p∈P1,e p∈P1:=λe p hp c hc=>by
   have hc':e.symm c∈X:=(by rw[U];exact X6 3 e.symm (U▸hc));have h1:=c6 e _ (hp (e.symm c) hc');simpa[Zw,Zx,e.apply_symm_apply] using h1
  have l6:∃c∈X,c∉K3:=(by by_contra! hsub;exact a5.ne (Qf Y hsub));obtain⟨c,b6,f9⟩:=l6
  have k3:∀u∈X,∃i:ℤ,∃k∈K3,E u=(E c)^i*E k:=λu hu=>by
   haveI:(a0.subgroupOf J).Normal:=Subgroup.normal_subgroupOf;have hcyc:IsCyclic (J⧸a0.subgroupOf J):=isCyclic_of_prime_card b7;let qK:=QuotientGroup.mk' (a0.subgroupOf J)
   have k4:qK ⟨E c,⟨c,b6,rfl⟩⟩≠1:=λh1=>f9 (by
    obtain⟨k,hk,hkc⟩:=(YP _).mp h1;change E k=E c at hkc
    have a8:k⁻¹*c∈K4:=(YP _).mp (by
     change E (k⁻¹*c)=1;rw[Zw,Zx,hkc,ZI])
    rw[show c=k*(k⁻¹*c) by group];exact K3.mul_mem hk (W a8))
   have htop:Subgroup.zpowers (qK ⟨E c,⟨c,b6,rfl⟩⟩)=⊤:=by
    have hd:=(Subgroup.zpowers (qK ⟨E c,⟨c,b6,rfl⟩⟩)).card_subgroup_dvd_card;rw[b7] at hd;rcases(Q7 Z2).mp hd with h1|h3
    . exfalso;rw[Z4] at h1;exact k4 (Zt.mp h1)
    . exact Zi _ (h3.trans b7.symm)
   obtain⟨i,hi⟩:=htop.symm▸YX (qK ⟨E u,⟨u,hu,rfl⟩⟩);change qK ⟨E c,⟨c,b6,rfl⟩⟩^i=qK ⟨E u,⟨u,hu,rfl⟩⟩ at hi
   have hmem:((⟨E c,⟨c,b6,rfl⟩⟩:J)^i)⁻¹*⟨E u,⟨u,hu,rfl⟩⟩∈a0.subgroupOf J :=
    (YP _).mp (by
     change qK (((⟨E c,⟨c,b6,rfl⟩⟩:J)^i)⁻¹*⟨E u,⟨u,hu,rfl⟩⟩)=1
     rw[Zw,Zx,map_zpow,hi,ZI])
   obtain⟨k,hk,n2⟩:=hmem;refine⟨i,k,hk,?_⟩;have m9:((E c)^i)⁻¹*E u=E k:=n2.symm
   calc E u=(E c)^i*(((E c)^i)⁻¹*E u):=by group
    _=(E c)^i*E k:=by rw[m9]
  let φ:P→*a0 :=
   { toFun:=λp=>⟨E (p*c*p⁻¹*c⁻¹),⟨p*c*p⁻¹*c⁻¹,Zn ⟨p,c,b6,rfl⟩,rfl⟩⟩
     map_one':=YR (by simp)
     map_mul':=λa b=>YR (by
      change E (a*b*c*(a*b)⁻¹*c⁻¹)=E (a*c*a⁻¹*c⁻¹)*E (b*c*b⁻¹*c⁻¹)
      have g9:E (b*c*b⁻¹*c⁻¹)∈Subgroup.center Q4 :=
       d2 ⟨b*c*b⁻¹*c⁻¹,Zn ⟨b,c,b6,rfl⟩,rfl⟩
      have d3:=YU.mp g9 (E a);have k8:=YU.mp g9 (E (a*c*a⁻¹*c⁻¹));simp only[Zw,Zx,Q5] at d3 k8 ⊢
      calc E a*E b*E c*((E b)⁻¹*(E a)⁻¹)*(E c)⁻¹=E a*(E b*E c*(E b)⁻¹*(E c)⁻¹)*(E c*(E a)⁻¹*(E c)⁻¹):=by group
       _=(E b*E c*(E b)⁻¹*(E c)⁻¹)*E a*(E c*(E a)⁻¹*(E c)⁻¹):=by rw[d3]
       _=(E b*E c*(E b)⁻¹*(E c)⁻¹)*(E a*E c*(E a)⁻¹*(E c)⁻¹):=by group
       _=(E a*E c*(E a)⁻¹*(E c)⁻¹)*(E b*E c*(E b)⁻¹*(E c)⁻¹):=k8.symm) }
  have hker:φ.ker=P1:=by
   ext p;constructor
   . intro hp u hu
     have hpc:E p*E c=E c*E p:=(by have h0:E (p*c*p⁻¹*c⁻¹)=1:=Zv Subtype.val (Z7.mp hp);simp only[Zw,Zx] at h0;exact Zs.mp (ZW.mp h0));obtain⟨i,k,hk,o3⟩:=k3 u hu
     have o0:E p*E k=E k*E p :=
      YU.mp (d2 ⟨k,hk,rfl⟩) (E p)
     have n0:E p*(E c)^i=(E c)^i*E p:=(show Qs (E p) (E c) from hpc).zpow_right i;apply(YP (p*u*p⁻¹*u⁻¹)).mp;change E (p*u*p⁻¹*u⁻¹)=1;simp only[Zw,Zx];rw[o3]
     calc E p*((E c)^i*E k)*(E p)⁻¹*((E c)^i*E k)⁻¹=(E p*(E c)^i)*E k*(E p)⁻¹*(E k)⁻¹*((E c)^i)⁻¹:=by group
      _=((E c)^i*E p)*E k*(E p)⁻¹*(E k)⁻¹*((E c)^i)⁻¹:=by rw[n0]
      _=(E c)^i*(E p*E k)*(E p)⁻¹*(E k)⁻¹*((E c)^i)⁻¹:=by group
      _=(E c)^i*(E k*E p)*(E p)⁻¹*(E k)⁻¹*((E c)^i)⁻¹:=by rw[o0]
      _=1:=by group
   . intro hp;apply Z7.mpr;apply YR
     exact(YP _).mpr (hp c b6)
  have c9:φ.range≠⊥:=by
   intro hb
   have hall:P1=⊤:=eq_top_iff.mpr λp _=>by
    rw[<-hker];apply Z7.mpr;have hmem:φ p∈φ.range:=⟨p,rfl⟩;rwa[hb] at hmem
   apply b3.ne;apply Qf W;rw[Zo];rintro _ ⟨a,b,hbK2,rfl⟩;exact(hall.symm▸YX a:a∈P1) b hbK2
  have c1:φ.range=⊤:=by
   have hd:=φ.range.card_subgroup_dvd_card;rw[a9] at hd;rcases(Q7 Z2).mp hd with h1|h3
   . exfalso;exact c9 (Zh _ h1)
   . exact Zi _ (h3.trans a9.symm)
  refine⟨P1,f8,?_⟩;change P1.index=3;rw[<-hker,Zk,c1,YY,a9]
lemma YC {H V:Type*}[Group H][Qq H][Group.IsSolvable H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(L:H)(b8:∀p:ℕ,p.Prime->p∣Nat.card H->p=2\/p=3)(f4:∀v:V,v^5=1)(b5:Function.Injective act)(c9:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(hox:orderOf L=9)(a6:Nat.card (Subgroup.centralizer ({L}:Set H))≤9)(g3:∀v:V,act L v=v->v=1)(d0:∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2)(N:Qo H)[hNn:N.Normal](c5:N=X1 H 2)(d1:QuotientGroup.mk' N L∈X1 (H⧸N) 3):False:=by
 classical
 haveI:Fact (Qt 2):=⟨Z3⟩;haveI:Fact (Qt 3):=⟨Z2⟩;haveI:Fact (Qt 5):=⟨by decide⟩;have d9:IsPGroup 2 N:=c5▸X7 2
 have g4:∀n∈N,L^3*n=n*L^3 :=
  (Y6 act L f4 b5 c9 hox a6 g3 N d9).1
 let W:=H⧸N;let qN:=QuotientGroup.mk' N;let x1:W:=qN L;let E:=X1 W 3;haveI:E.Normal:=X5 3;have b0:IsPGroup 3 E:=X7 3
 have b9:X1 W 2=⊥:=by subst c5;exact Xm 2
 have X:∀p:ℕ,p.Prime->p∣Nat.card W->p=2\/p=3:=λp hp hpd =>
  b8 p hp (hpd.trans N.card_quotient_dvd_card)
 have c0:X1 W 5=⊥:=by
  apply eq_bot_iff.mpr;intro g hg;obtain⟨r,hr⟩:=(X7 (G:=W) 5).exists_card_eq
  have g5:r=0:=by
   by_contra hne
   have g6:5∣Nat.card W:=by
    obtain⟨r',rfl⟩:=Nat.exists_eq_succ_of_ne_zero hne
    exact(show 5∣5^(r'+1) by rw[ZE];exact dvd_mul_right 5 _).trans
     (hr▸(X1 W 5).card_subgroup_dvd_card)
   rcases X 5 (by decide) g6 with h|h<;>omega
  have hbot:X1 W 5=⊥:=Zh _ (by rw[hr,g5,Q1]);rwa[hbot] at hg
 have d2:Subgroup.centralizer (E:Set W)≤E:=by
  have h1:=Xp (G:=W)
   (λp hp hpd=>by rcases X p hp hpd with rfl|rfl;exact Ql rfl;exact Qn (Ql rfl))
   b9
  rwa[c0,sup_bot_eq] at h1
 have hox1:orderOf x1=9:=by
  have hd:orderOf x1∣9:=hox▸orderOf_map_dvd qN L;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd
  have hne:L^3∉N:=λh3N=>by
   have e0:∃r,orderOf (L^3)=2^r:=(by have h1:IsPGroup 2 (Subgroup.zpowers (⟨L^3,h3N⟩:N)):=d9.to_subgroup _;obtain⟨r,hr⟩:=h1.exists_card_eq;exact⟨r,by rw[Z4,Ze] at hr;exact hr⟩);obtain⟨r,hr⟩:=e0;have e4:orderOf (L^3)=3:=(by rw[orderOf_pow_of_dvd (by decide) (hox▸(by decide:3∣9)),hox]);rw[e4] at hr
   have h2d:2∣3:=by
    cases r with
    | zero=>simp at hr
    | succ r'=>rw[ZE] at hr;exact⟨2^r',hr⟩
   omega
  interval_cases k
  . exfalso;apply hne;apply(YP (L^3)).mp
    have e6:x1=1:=Zt.mp (by simpa using hk);change x1^3=1;rw[e6,ZZ]
  . exfalso;apply hne;exact(YP (L^3)).mp
     ((by simpa using hk)▸Zu x1)
  . simpa using hk
 have e7:Nat.card (Subgroup.centralizer ({x1}:Set W))≤9 :=
  (card_centralizer_quotient_le N L).trans a6
 let c1:E:=⟨x1,d1⟩;have c6:orderOf c1=9:=by rwa[Ze]
 have b6:Nat.card (Subgroup.centralizer ({c1}:Set E))≤9:=by
  let f:Subgroup.centralizer ({c1}:Set E)->Subgroup.centralizer ({x1}:Set W) :=
   λu=>⟨u.1.1,YV.mpr (Zv Subtype.val (YV.mp u.2))⟩
  have hf:Function.Injective f:=λa b h =>
   YR (YR (show a.1.1=b.1.1 from Zv (λu:Subgroup.centralizer ({x1}:Set W)=>u.1) h))
  exact(Z6 f hf).trans e7
 apply Y1 act L f4 b5 hox a6 d0 N d9 g4;intro c ⟨k,hck⟩;apply(YP (c^2)).mp;change(qN c)^2=1;let J:=qN c
 have e8:∃m,orderOf J=2^m:=by have hd:orderOf J∣2^k:=hck▸orderOf_map_dvd qN c;obtain⟨m,_,hm⟩:=(Q8 Z3).mp hd;exact⟨m,hm⟩
 obtain⟨m,f9⟩:=e8;let e:Qp E:=MulAut.conjNormal J
 have d8:e^(2^m)=1:=by
  ext u
  have hpow:(e^(2^m)) u=MulAut.conjNormal (J^(2^m)) u:=by
   have h1:∀n:ℕ,(e^n) u=MulAut.conjNormal (J^n) u:=λn=>by
    induction n with
    | zero=>simp
    | succ n ih=>rw[ZE,ZE,YS,ih,Zw,YS]
   exact h1 (2^m)
  have c7:J^(2^m)=1:=f9▸Zu J;rw[hpow,c7,Zy]
 haveI:(X0 E 3).Normal:=X9 E 3;let U:=E⧸X0 E 3
 have d3:Nat.card U≤9:=by
  have hle9:=Xh b0 c1 b6
  let f:E⧸commutator E→*U:=QuotientGroup.lift (commutator E) (QuotientGroup.mk' (X0 E 3))
   (Zc.mpr λa _ b _=>(YP _).mpr (Xe 3 a b))
  have hsurj:Function.Surjective f:=λy=>by
   obtain⟨p,rfl⟩:=YQ (X0 E 3) y;exact⟨QuotientGroup.mk' (commutator E) p,rfl⟩
  have h1:=f.ker.card_mul_index;rw[Zk,Z8.mpr hsurj,YY] at h1;have hpos:0<Nat.card f.ker:=Zl;nlinarith
 have d4:1<Nat.card U:=by
  haveI:Qr E:=⟨c1,1,λh1=>by rw[h1,orderOf_one] at c6;omega⟩
  by_contra! hle1
  haveI:Subsingleton U:=(Zm.mp (Qf hle1 Zl)).1;apply XE b0;rw[eq_top_iff];intro p _;exact(YP p).mp (Subsingleton.elim _ _)
 have c2:Nat.card U=3\/Nat.card U=9:=by
  obtain⟨r,hr⟩:=(b0.to_quotient (X0 E 3)).exists_card_eq;change Nat.card U=3^r at hr;rw[hr] at d3 d4 ⊢
  have hrlt:r<3:=by
   by_contra! h3
   have:27≤3^r:=le_trans (by decide:27≤3^3) (Nat.pow_le_pow_right (by decide:0<3) h3);omega
  interval_cases r<;>omega
 have c3:∀p:E,p⁻¹*(e^2) p∈X0 E 3:=by
  let Y:Qp U :=
   MulEquiv.ofBijective
    (QuotientGroup.lift (X0 E 3) ((QuotientGroup.mk' (X0 E 3)).comp e.toMonoidHom)
     (λm hm=>(YP (e m)).mpr (X6 3 e hm)))
    ⟨by
     rw[injective_iff_map_eq_one];intro y hy;obtain⟨p,rfl⟩:=YQ (X0 E 3) y;have hmem:e p∈X0 E 3:=(YP (e p)).mp hy;exact(YP p).mpr (by simpa using X6 3 e.symm hmem),
     λy=>by
      obtain⟨p,rfl⟩:=YQ (X0 E 3) y
      exact⟨QuotientGroup.mk' (X0 E 3) (e.symm p),by
       change QuotientGroup.mk' (X0 E 3) (e (e.symm p))=_
       rw[e.apply_symm_apply]⟩⟩
  have d5 (p:E):Y (QuotientGroup.mk' (X0 E 3) p)=QuotientGroup.mk' (X0 E 3) (e p):=rfl
  have d6:Y^(2^m)=1:=by
   ext y;obtain⟨p,rfl⟩:=YQ (X0 E 3) y
   have hpow:∀n:ℕ,(Y^n) (QuotientGroup.mk' (X0 E 3) p) =
    QuotientGroup.mk' (X0 E 3) ((e^n) p):=λn=>by
    induction n with
    | zero=>rfl
    | succ n ih=>rw[ZE,ZE,YS,YS,ih,d5]
   rw[hpow,d8];rfl
  have c4:Y^2=1:=by
   rcases c2 with g0|f1
   . have hcyc:IsCyclic U:=isCyclic_of_prime_card g0
     have a1:Nat.card (Qp U)=2:=(by rw[IsCyclic.card_mulAut,g0];decide);exact a1▸pow_card_eq_one'
   . obtain⟨P1,a3,a7⟩:=XU b0 c1 c6 b6 f1
     haveI:P1.Normal:=⟨λp hp g=>a3 (MulAut.conj g) p hp⟩
     have a4:X0 E 3≤P1:=by
      rw[X0,Zo];have hcyc:IsCyclic (E⧸P1):=isCyclic_of_prime_card a7;rintro _ (⟨l,rfl⟩|⟨a,b,rfl⟩)
      . apply(YP (l^3)).mp
        change QuotientGroup.mk' P1 (l^3)=1;rw[Zz,<-a7];exact pow_card_eq_one'
      . apply(YP (a*b*a⁻¹*b⁻¹)).mp
        change QuotientGroup.mk' P1 (a*b*a⁻¹*b⁻¹)=1;simp only[Zw,Zx];rw[mul_comm' (QuotientGroup.mk' P1 a) (QuotientGroup.mk' P1 b)];group
     let U1:Qo U:=P1.map (QuotientGroup.mk' (X0 E 3));haveI:U1.Normal:=Subgroup.Normal.map ‹P1.Normal› _ (YQ _)
     have a0:Nat.card U1=3:=by
      let f:U→*E⧸P1:=QuotientGroup.lift (X0 E 3) (QuotientGroup.mk' P1)
       (λg hg=>(YP g).mpr (a4 hg))
      have hsurj:Function.Surjective f:=λy=>by
       obtain⟨p,rfl⟩:=YQ P1 y;exact⟨QuotientGroup.mk' (X0 E 3) p,rfl⟩
      have hker:f.ker=U1:=by
       ext y;obtain⟨p,rfl⟩:=YQ (X0 E 3) y;constructor
       . intro hp;exact⟨p,(YP p).mp hp,rfl⟩
       . rintro⟨p1,hp1,hpp⟩
         have e9:p1⁻¹*p∈X0 E 3:=(YP _).mp (by
          change QuotientGroup.mk' (X0 E 3) (p1⁻¹*p)=1
          rw[Zw,Zx,hpp,ZI])
         have f6:p∈P1:=(by rw[show p=p1*(p1⁻¹*p) by group];exact P1.mul_mem hp1 (a4 e9));exact(YP p).mpr f6
      have h1:=f.ker.card_mul_index;rw[Zk,Z8.mpr hsurj,YY,a7,hker,f1] at h1;omega
     have a2:Nat.card (U⧸U1)=3:=(by have h1:=YW U1;rw[f1,a0] at h1;omega);have b7:∀u∈U1,Y u∈U1:=by rintro _ ⟨p,hp,rfl⟩;exact⟨e p,a3 e p hp,rfl⟩
     have a5:∀u∈U1,Y.symm u∈U1:=by
      rintro _ ⟨p,hp,rfl⟩;exact⟨e.symm p,a3 e.symm p hp,by
       apply Y.injective;rw[Y.apply_symm_apply];change QuotientGroup.mk' (X0 E 3) (e (e.symm p))=_
       rw[e.apply_symm_apply]⟩
     have b1:∀u∈U1,(Y^2) u=u:=by
      let r1:Qp U1 :=
       { toFun:=λu=>⟨Y u.1,b7 u.1 u.2⟩
         invFun:=λu=>⟨Y.symm u.1,a5 u.1 u.2⟩
         left_inv:=λu=>YR (Y.symm_apply_apply u.1)
         right_inv:=λu=>YR (Y.apply_symm_apply u.1)
         map_mul':=λa b=>YR (Zw Y a.1 b.1) }
      have hcyc:IsCyclic U1:=isCyclic_of_prime_card a0;have a1:Nat.card (Qp U1)=2:=(by rw[IsCyclic.card_mulAut,a0];decide);have hr2:r1^2=1:=a1▸pow_card_eq_one';intro u hu;have:=Zv (λf:Qp U1=>(f ⟨u,hu⟩).1) hr2;simpa[ZC,r1] using this
     have a8:∀u:U,u⁻¹*(Y^2) u∈U1:=by
      let a9:=QuotientGroup.mk' U1
      let rQ:Qp (U⧸U1) :=
       MulEquiv.ofBijective
        (QuotientGroup.lift U1 (a9.comp Y.toMonoidHom) (λu hu=>(YP (Y u)).mpr (b7 u hu)))
        ⟨by
         rw[injective_iff_map_eq_one];intro y hy;obtain⟨u,rfl⟩:=YQ U1 y;exact(YP u).mpr (by simpa using a5 (Y u) ((YP (Y u)).mp hy)),
         λy=>by
          obtain⟨u,rfl⟩:=YQ U1 y
          exact⟨a9 (Y.symm u),by change a9 (Y (Y.symm u))=a9 u;rw[Y.apply_symm_apply]⟩⟩
      have hcyc:IsCyclic (U⧸U1):=isCyclic_of_prime_card a2;have a1:Nat.card (Qp (U⧸U1))=2:=(by rw[IsCyclic.card_mulAut,a2];decide);have hr2:rQ^2=1:=a1▸pow_card_eq_one';intro u;have h1:(rQ^2) (a9 u)=a9 u:=(by rw[hr2];rfl);have h2:(rQ^2) (a9 u)=a9 ((Y^2) u):=(by rw[ZC,ZC];rfl);rw[h2] at h1;exact(YP _).mp (by change a9 (u⁻¹*(Y^2) u)=1;rw[Zw,Zx,h1,ZI])
     have f7:(Y^2)^3=1:=by
      ext u;let d:=u⁻¹*(Y^2) u;have f8:d∈U1:=a8 u
      have f0:∀n:ℕ,((Y^2)^n) u=u*d^n:=λn=>by
       induction n with
       | zero=>simp
       | succ n ih =>
        rw[ZE,YS,ih,Zw,Zz,b1 d f8];have g7:(Y^2) u=u*d:=(by dsimp[d];group);rw[g7,ZE,ZA]
      rw[f0 3,Xa 3 d,ZG];rfl
     have b2:orderOf (Y^2)∣3:=Zr f7
     have b3:orderOf (Y^2)∣2^m:=Zr (by
      rw[<-ZO,ZB,ZO,d6,ZZ])
     have hcop:Qu 3 (2^m):=(by decide:Qu 3 2).pow_right m;exact Zt.mp (Q9.mp (hcop▸Qe b2 b3))
  intro p;apply(YP (p⁻¹*(e^2) p)).mp;change QuotientGroup.mk' (X0 E 3) (p⁻¹*(e^2) p)=1;rw[Zw,Zx];have h1:QuotientGroup.mk' (X0 E 3) ((e^2) p)=(Y^2) (QuotientGroup.mk' (X0 E 3) p):=(by rw[ZC,ZC];rfl);rw[h1,c4,YT,ZI]
 have c8:e^2=1:=XH b0 (e^2) (by rw[<-ZO,ZB,ZO,d8,ZZ]) c3
 have b4:J^2∈E:=by
  apply d2;rw[Z9];intro p hp;have h1:((e^2) ⟨p,hp⟩).1=p:=(by rw[c8];rfl);have h2:((e^2) ⟨p,hp⟩).1=J^2*p*(J^2)⁻¹:=(by change J*(J*p*J⁻¹)*J⁻¹=_;rw[ZC];group);rw[h2] at h1;exact(Zs.mp h1).symm
 have g8:orderOf (J^2)∣3^(Classical.choose b0.exists_card_eq):=by have h1:=ZX (⟨J^2,b4⟩:E);rwa[Ze,Qj b0.exists_card_eq] at h1
 have g9:orderOf (J^2)∣2^m:=Zr (by
  have d7:J^(2^m)=1:=f9▸Zu J
  rw[<-ZO,ZB,ZO,d7,ZZ])
 have hcop:Qu (3^(Classical.choose b0.exists_card_eq)) (2^m) :=
  ((by decide:Qu 3 2).pow_left _).pow_right m
 exact Zt.mp (Q9.mp (hcop▸Qe g8 g9))
end Branch2_2A
section Branch2_2B
lemma Xf:(1:ZMod 3).val=1:=rfl
lemma Xu:(2:ZMod 3).val=2:=rfl
lemma Ys:(-1:ZMod 3).val=2:=rfl
lemma Yr:(-2:ZMod 3).val=1:=rfl
lemma Yd {U:Type*}[Group U][Finite U](d1:∀a b:U,a*b=b*a)(d2:∀u:U,u^3=1)(d8:Nat.card U=9){y0 e1:Qp U}(d9:y0^3=1)(d3:e1≠1)(a4:e1^2=1)(hcomm:Qs e1 (y0*e1*y0⁻¹))(hprod:e1*(y0*e1*y0⁻¹)*(y0^2*e1*(y0^2)⁻¹)=1):False:=by
 letI:CommGroup U:={ (inferInstance:Group U) with mul_comm:=d1 };let e2:=y0*e1*y0⁻¹;let e3:=y0^2*e1*(y0^2)⁻¹;have b3:e2^2=1:=by dsimp[e2];rw[conj_pow,a4,ZG,ZH]
 have d4:e3^2=1:=by dsimp[e3];rw[conj_pow,a4,ZG,ZH]
 have c3:e1*e2=e2*e1:=hcomm
 have L:e3=e1*e2:=by
  have h1:e1*e2*e3=1:=hprod;have h2:(e1*e2)^2=1:=by rw[hcomm.mul_pow,a4,b3,ZF]
  calc e3=(e1*e2)*(e1*e2*e3):=by rw[<-ZA,<-ZC,h2,ZF]
   _=e1*e2:=by rw[h1,ZG]
 have e0:e1*e3=e3*e1:=by rw[L,ZA,c3,<-ZA]
 have e4:e2*e3=e3*e2:=by rw[L,<-ZA,<-c3,ZA]
 have J (u:U):e1 (e1 u)=u:=by rw[<-YS,<-ZC,a4];rfl
 have a5 (u:U):e2 (e2 u)=u:=by rw[<-YS,<-ZC,b3];rfl
 have a6 (u:U):e3 (e3 u)=u:=by rw[<-YS,<-ZC,d4];rfl
 have V (u:U):e1 (e2 u)=e3 u:=by rw[L];rfl
 have Y (u:U):e2 (e1 u)=e3 u:=by rw[<-YS,<-c3,<-L]
 have E (u:U):e1 (e3 u)=e2 u:=by rw[L,YS,J]
 have W (u:U):e2 (e3 u)=e1 u:=by rw[<-YS,L,<-ZA,<-c3,ZA,<-ZC,b3,ZG]
 have a0 (u:U):e3 (e1 u)=e2 u:=by rw[<-YS,<-e0,YS,E]
 have a3 (u:U):e3 (e2 u)=e1 u:=by rw[<-YS,<-e4,YS,W]
 let p0 (u:U):U:=u*e1 u*e2 u*e3 u;let p1 (u:U):U:=u*e1 u*(e2 u)⁻¹*(e3 u)⁻¹;let p2 (u:U):U:=u*(e1 u)⁻¹*e2 u*(e3 u)⁻¹;let p3 (u:U):U:=u*(e1 u)⁻¹*(e2 u)⁻¹*e3 u
 have d5 (u:U):p0 u*p1 u*p2 u*p3 u=u:=by
  dsimp[p0,p1,p2,p3]
  have h4:u*u*u*u=u:=by
   have:u*u*u*u=u^3*u:=(by rw[ZD,ZC]);rw[this,d2 u,ZF]
  calc (u*e1 u*e2 u*e3 u)*(u*e1 u*(e2 u)⁻¹*(e3 u)⁻¹)*(u*(e1 u)⁻¹*e2 u*(e3 u)⁻¹)*(u*(e1 u)⁻¹*(e2 u)⁻¹*e3 u)=(u*u*u*u)*(e1 u*(e1 u)⁻¹)*(e1 u*(e1 u)⁻¹)*(e2 u*(e2 u)⁻¹)*(e2 u*(e2 u)⁻¹)*(e3 u*(e3 u)⁻¹)*(e3 u*(e3 u)⁻¹):=by ac_rfl
   _=u:=by simp[h4]
 let L1:Qo U :=
  { carrier:={u|e1 u=u/\e2 u=u⁻¹/\e3 u=u⁻¹}
    one_mem':=⟨Zy _,by simp,by simp⟩
    mul_mem':=λ{a b} ha hb=>⟨by rw[Zw,ha.1,hb.1],by rw[Zw,ha.2.1,hb.2.1,mul_inv],
     by rw[Zw,ha.2.2,hb.2.2,mul_inv]⟩
    inv_mem':=λ{a} ha=>⟨by rw[Zx,ha.1],by rw[Zx,ha.2.1],by rw[Zx,ha.2.2]⟩ }
 let L2:Qo U :=
  { carrier:={u|e1 u=u⁻¹/\e2 u=u/\e3 u=u⁻¹}
    one_mem':=⟨by simp,Zy _,by simp⟩
    mul_mem':=λ{a b} ha hb=>⟨by rw[Zw,ha.1,hb.1,mul_inv],by rw[Zw,ha.2.1,hb.2.1],
     by rw[Zw,ha.2.2,hb.2.2,mul_inv]⟩
    inv_mem':=λ{a} ha=>⟨by rw[Zx,ha.1],by rw[Zx,ha.2.1],by rw[Zx,ha.2.2]⟩ }
 let L3:Qo U :=
  { carrier:={u|e1 u=u⁻¹/\e2 u=u⁻¹/\e3 u=u}
    one_mem':=⟨by simp,by simp,Zy _⟩
    mul_mem':=λ{a b} ha hb=>⟨by rw[Zw,ha.1,hb.1,mul_inv],by rw[Zw,ha.2.1,hb.2.1,mul_inv],
     by rw[Zw,ha.2.2,hb.2.2]⟩
    inv_mem':=λ{a} ha=>⟨by rw[Zx,ha.1],by rw[Zx,ha.2.1],by rw[Zx,ha.2.2]⟩ }
 have c4 (u:U):p1 u∈L1:=by
  refine⟨?_,?_,?_⟩
  . dsimp[p1];simp only[Zw,Zx,J,V,E];ac_rfl
  . dsimp[p1];simp only[Zw,Zx,Y,a5,W,mul_inv,ZL];ac_rfl
  . dsimp[p1];simp only[Zw,Zx,a0,a3,a6,mul_inv,ZL];ac_rfl
 have c5 (u:U):p2 u∈L2:=by
  refine⟨?_,?_,?_⟩
  . dsimp[p2];simp only[Zw,Zx,J,V,E,mul_inv,ZL];ac_rfl
  . dsimp[p2];simp only[Zw,Zx,Y,a5,W];ac_rfl
  . dsimp[p2];simp only[Zw,Zx,a0,a3,a6,mul_inv,ZL];ac_rfl
 have c6 (u:U):p3 u∈L3:=by
  refine⟨?_,?_,?_⟩
  . dsimp[p3];simp only[Zw,Zx,J,V,E,mul_inv,ZL];ac_rfl
  . dsimp[p3];simp only[Zw,Zx,Y,a5,W,mul_inv,ZL];ac_rfl
  . dsimp[p3];simp only[Zw,Zx,a0,a3,a6];ac_rfl
 have c7 (u:U):e1 (p0 u)=p0 u:=by dsimp[p0];simp only[Zw,J,V,E];ac_rfl
 have b4:y0*e1=e2*y0:=by dsimp[e2];group
 have b5:y0*e2=e3*y0:=by dsimp[e2,e3];rw[ZC];group
 have b6:y0*e3=e1*y0:=by
  dsimp[e3];rw[show y0*(y0^2*e1*(y0^2)⁻¹)=y0^3*e1*(y0^2)⁻¹ by rw[ZE];group,d9]
  calc 1*e1*(y0^2)⁻¹=e1*(y0^2)⁻¹*y0^3:=by rw[d9];group
   _=e1*y0:=by rw[show (3:ℕ)=2+1 by rfl,ZM,ZN];group
 have a7:Nat.card L1=Nat.card L2:=by
  apply Qc
  exact
   { toFun:=λu=>⟨y0 u.1,⟨by rw[<-YS,<-b6,YS,u.2.2.2,Zx],
      by rw[<-YS,<-b4,YS,u.2.1],
      by rw[<-YS,<-b5,YS,u.2.2.1,Zx]⟩⟩
     invFun:=λu=>⟨y0.symm u.1,⟨by
      apply y0.injective;rw[<-YS,b4,YS,y0.apply_symm_apply,u.2.2.1],
      by apply y0.injective;rw[<-YS,b5,YS,y0.apply_symm_apply,u.2.2.2,Zx,y0.apply_symm_apply],
      by apply y0.injective;rw[<-YS,b6,YS,y0.apply_symm_apply,u.2.1,Zx,y0.apply_symm_apply]⟩⟩
     left_inv:=λu=>YR (y0.symm_apply_apply u.1)
     right_inv:=λu=>YR (y0.apply_symm_apply u.1) }
 have b7:Nat.card L2=Nat.card L3:=by
  apply Qc
  exact
   { toFun:=λu=>⟨y0 u.1,⟨by rw[<-YS,<-b6,YS,u.2.2.2,Zx],
      by rw[<-YS,<-b4,YS,u.2.1,Zx],
      by rw[<-YS,<-b5,YS,u.2.2.1]⟩⟩
     invFun:=λu=>⟨y0.symm u.1,⟨by
      apply y0.injective;rw[<-YS,b4,YS,y0.apply_symm_apply,u.2.2.1,Zx,y0.apply_symm_apply],
      by apply y0.injective;rw[<-YS,b5,YS,y0.apply_symm_apply,u.2.2.2],
      by apply y0.injective;rw[<-YS,b6,YS,y0.apply_symm_apply,u.2.1,Zx,y0.apply_symm_apply]⟩⟩
     left_inv:=λu=>YR (y0.symm_apply_apply u.1)
     right_inv:=λu=>YR (y0.apply_symm_apply u.1) }
 let d7:L1 × L2 × L3->U:=λq=>q.1.1*q.2.1.1*q.2.2.1;have b8 (a b:U):p1 (a*b)=p1 a*p1 b:=by dsimp[p1];simp only[Zw,mul_inv];ac_rfl
 have b9 (a b:U):p2 (a*b)=p2 a*p2 b:=by dsimp[p2];simp only[Zw,mul_inv];ac_rfl
 have c0 (a b:U):p3 (a*b)=p3 a*p3 b:=by dsimp[p3];simp only[Zw,mul_inv];ac_rfl
 have a8 (a:L1) (b:L2) (c:L3):p1 (a.1*b.1*c.1)=a.1:=by
  rw[b8,b8]
  have ha:p1 a.1=a.1:=by
   dsimp[p1];simp only[a.2.1,a.2.2.1,a.2.2.2,ZL];have:a.1*a.1*a.1*a.1=a.1^3*a.1:=(by rw[ZD,ZC]);rw[this,d2 a.1,ZF]
  have hb:p1 b.1=1:=(by dsimp[p1];rw[b.2.1,b.2.2.1,b.2.2.2,ZL];group);have hc:p1 c.1=1:=(by dsimp[p1];rw[c.2.1,c.2.2.1,c.2.2.2,ZL];group);rw[ha,hb,hc,ZG,ZG]
 have a9 (a:L1) (b:L2) (c:L3):p2 (a.1*b.1*c.1)=b.1:=by
  rw[b9,b9];have ha:p2 a.1=1:=by dsimp[p2];rw[a.2.1,a.2.2.1,a.2.2.2,ZL];group
  have hb:p2 b.1=b.1:=by
   dsimp[p2];simp only[b.2.1,b.2.2.1,b.2.2.2,ZL];have:b.1*b.1*b.1*b.1=b.1^3*b.1:=(by rw[ZD,ZC]);rw[this,d2 b.1,ZF]
  have hc:p2 c.1=1:=(by dsimp[p2];rw[c.2.1,c.2.2.1,c.2.2.2,ZL];group);rw[ha,hb,hc,ZF,ZG]
 have b0 (a:L1) (b:L2) (c:L3):p3 (a.1*b.1*c.1)=c.1:=by
  rw[c0,c0];have ha:p3 a.1=1:=(by dsimp[p3];rw[a.2.1,a.2.2.1,a.2.2.2,ZL];group);have hb:p3 b.1=1:=by dsimp[p3];rw[b.2.1,b.2.2.1,b.2.2.2,ZL];group
  have hc:p3 c.1=c.1:=by
   dsimp[p3];simp only[c.2.1,c.2.2.1,c.2.2.2,ZL];have:c.1*c.1*c.1*c.1=c.1^3*c.1:=(by rw[ZD,ZC]);rw[this,d2 c.1,ZF]
  rw[ha,hb,hc,ZF,ZF]
 have e6:Function.Injective d7:=λ⟨a1,b1,c1⟩ ⟨a2,b2,c2⟩ he=>by
  dsimp[d7] at he;have h1:a1.1=a2.1:=(by rw[<-a8 a1 b1 c1,<-a8 a2 b2 c2,he]);have h2:b1.1=b2.1:=(by rw[<-a9 a1 b1 c1,<-a9 a2 b2 c2,he]);have h3:c1.1=c2.1:=(by rw[<-b0 a1 b1 c1,<-b0 a2 b2 c2,he]);exact Prod.ext (YR h1) (Prod.ext (YR h2) (YR h3))
 have d6:=Z6 d7 e6;rw[Qd,Qd,<-b7,<-a7,d8] at d6
 have X:Nat.card L1=1:=by have hd:Nat.card L1∣9:=d8▸L1.card_subgroup_dvd_card;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd;rw[hk] at d6 ⊢;interval_cases k<;>omega
 have c8:L1=⊥:=Zh _ X;have c9:L2=⊥:=Zh _ (a7.symm.trans X);have d0:L3=⊥:=Zh _ (b7.symm.trans (a7.symm.trans X));apply d3;ext u;have h1:p1 u=1:=Zp.mp (c8▸c4 u);have h2:p2 u=1:=Zp.mp (c9▸c5 u);have h3:p3 u=1:=Zp.mp (d0▸c6 u);have e7:u=p0 u:=by have:=d5 u;rw[h1,h2,h3,ZG,ZG,ZG] at this;exact this.symm
 rw[e7,c7 u];rfl
lemma XN {U:Type*}[Group U][Finite U](a2:∀u:U,u^3=1)(a3:Nat.card U=27)(m:Qp U)(V:∀u:U,m (m u)=u⁻¹):False:=by
 classical
 haveI:Qq U:=Fintype.ofFinite U
 have a5:m^4=1:=by
  ext u
  rw[show (4:ℕ)=2+2 by rfl,ZM,ZC,YS,YS,
   YS,V,V,ZL];rfl
 have W:orderOf m=4:=by
  have hd:orderOf m∣4:=Zr a5;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_two (m:=2)).mp hd;haveI:Qr U:=Zd.mp (by omega);obtain⟨u0,a6⟩:=exists_ne (1:U)
  have L:u0⁻¹≠u0:=λh=>a6 (by
   have hsq:u0^2=1:=by rw[ZC];conv_rhs=>rw[<-ZH u0];rw[h]
   exact Zt.mp (Q9.mp (Qe (Zr hsq) (Zr (a2 u0)))))
  interval_cases k
  . exfalso;have hm1:m=1:=Zt.mp (by simpa using hk)
    exact L (by have:=V u0;rw[hm1] at this;exact this.symm)
  . exfalso;have V':m^2=1:=(by simpa using hk)▸Zu m
    have h1:m (m u0)=u0:=(by rw[<-YS,<-ZC,V'];rfl);exact L ((V u0).symm.trans h1)
  . simpa using hk
 let X:=Subgroup.zpowers m;let E:={u:U // u≠1}
 letI:MulAction X E :=
  { smul:=λg u=>⟨g.1 u.1,λh0=>u.2 (by have:=Zv g.1.symm h0;simpa using this)⟩
    one_smul:=λu=>YR rfl
    mul_smul:=λg1 g2 u=>YR rfl }
 have a0:∀u:E,MulAction.stabilizer X u=⊥:=λu=>by
  rw[eq_bot_iff];intro g hg;by_contra hg1;have hfix:g.1 u.1=u.1:=Zv Subtype.val hg;obtain⟨i,hi⟩:=g.2;change m^i=g.1 at hi;let r:=(i % 4).toNat;have hr:m^i=m^r:=(by rw[<-ZP,Int.toNat_of_nonneg (Int.emod_nonneg i (by decide))];exact zpow_eq_zpow_iff_modEq.mpr (by rw[W];exact(Int.mod_modEq i 4).symm));rw[hr] at hi;rw[<-hi] at hfix
  have J:u.1⁻¹≠u.1:=λh=>u.2 (by
   have hsq:u.1^2=1:=by rw[ZC];conv_rhs=>rw[<-ZH u.1];rw[h]
   exact Zt.mp (Q9.mp (Qe (Zr hsq) (Zr (a2 u.1)))))
  have hrlt:r<4:=(by dsimp[r];omega);interval_cases r
  . exact hg1 (YR hi.symm)
  . rw[ZN] at hfix
    have h2:=Zv m hfix;rw[V] at h2;exact J (h2.trans hfix)
  . rw[ZC,YS,V] at hfix;exact J hfix
  . rw[show (3:ℕ)=2+1 by rfl,ZM,ZC,ZN,YS,YS,V] at hfix
    have h2:=Zv m hfix;rw[Zx,V,ZL] at h2;have h3:=Zv m h2;rw[V] at h3;exact J (h3.symm.trans h2.symm)
 haveI:Qq X:=Fintype.ofFinite X;haveI:Qq E:=Fintype.ofFinite E;haveI:Qq (MulAction.orbitRel.Quotient X E):=Fintype.ofFinite _
 have Y:Fintype.card E=26:=by
  rw[Fintype.card_subtype_compl,show Fintype.card {u:U // u=1}=1 from Fintype.card_unique,
   <-Z5,a3]
 have a1:4∣Fintype.card E:=by
  rw[<-Finset.card_univ]
  have hsum:=Finset.card_eq_sum_card_fiberwise (f:=Quotient.mk (MulAction.orbitRel X E))
   (s:=(Finset.univ:Finset E)) (t:=Finset.univ) (λ_ _=>Qi _)
  have a4:∀q:MulAction.orbitRel.Quotient X E,
   (Finset.univ.filter (λy:E=>Quotient.mk (MulAction.orbitRel X E) y=q)).card=4:=λq=>by
   obtain⟨y0,rfl⟩:=Quotient.exists_rep q
   let e:{y:E // Quotient.mk (MulAction.orbitRel X E) y=Quotient.mk (MulAction.orbitRel X E) y0} ≃
    MulAction.orbit X y0 :=
    { toFun:=λy=>⟨y.1,Quotient.exact y.2⟩
      invFun:=λy=>⟨y.1,Quotient.sound y.2⟩
      left_inv:=λ_=>rfl
      right_inv:=λ_=>rfl }
   have h1:(Finset.univ.filter (λy:E=>Quotient.mk (MulAction.orbitRel X E) y =
    Quotient.mk (MulAction.orbitRel X E) y0)).card=Nat.card (MulAction.orbit X y0):=by
    rw[<-Fintype.card_subtype,<-Z5,Qc e]
   rw[h1,Qc (MulAction.orbitEquivQuotientStabilizer X y0),a0 y0];have h2:=YW (⊥:Qo X);rw[Subgroup.card_bot,ZG,Z4,W] at h2;exact h2.symm
  rw[hsum]
  simp_rw[a4,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact dvd_mul_left 4 _
 rw[Y] at a1;omega
noncomputable def Xl {L:Type*}[Group L](E:Qo L)[E.Normal][(X0 E 3).Normal]:L→*Qp (E⧸X0 E 3):=by
 let X:=X0 E 3;let U:=E⧸X;let J:=QuotientGroup.mk' X
 let V (h:L):Qp U :=
  let W:Qp E:=MulAut.conjNormal h
  MulEquiv.ofBijective
   (QuotientGroup.lift X (J.comp W.toMonoidHom) (λm hm =>
    (YP (W m)).mpr (X6 3 W hm)))
   ⟨by
    rw[injective_iff_map_eq_one];intro y hy;obtain⟨p,rfl⟩:=YQ X y;exact(YP p).mpr (by simpa using X6 3 W.symm ((YP (W p)).mp hy)),
    λy=>by
     obtain⟨p,rfl⟩:=YQ X y
     exact⟨J (W.symm p),by change J (W (W.symm p))=J p;rw[W.apply_symm_apply]⟩⟩
 exact
  { toFun:=V
    map_one':=by ext y;obtain⟨p,rfl⟩:=YQ X y;change J (MulAut.conjNormal 1 p)=J p;simp
    map_mul':=λa b=>by
     ext y;obtain⟨p,rfl⟩:=YQ X y;change J (MulAut.conjNormal (a*b) p)=J (MulAut.conjNormal a (MulAut.conjNormal b p))
     rw[Zw];rfl }
lemma Yo {Hbar:Type*}[Group Hbar](Pbar:Qo Hbar)[Pbar.Normal][(X0 Pbar 3).Normal](h:Hbar)(p:Pbar):Xl Pbar h (QuotientGroup.mk' (X0 Pbar 3) p)=QuotientGroup.mk' (X0 Pbar 3) (MulAut.conjNormal h p):=rfl
lemma XS {W:Type*}[Group W][Qq W][Group.IsSolvable W](a5:∀p:ℕ,p.Prime->p∣Nat.card W->p=2\/p=3)(b3:Subgroup.centralizer ((X1 W 3:Qo W):Set W)≤X1 W 3)(J:W)(b9:orderOf J=9)(d7:Nat.card (Subgroup.centralizer ({J}:Set W))≤9)(c0:J∉X1 W 3):haveI:Fact (Qt 3):=⟨Z2⟩
 haveI:(X1 W 3).Normal:=X5 3;let Pbar:=X1 W 3;haveI:(X0 Pbar 3).Normal:=X9 Pbar 3;let U:=Pbar⧸X0 Pbar 3;let actU:=Xl Pbar
 actU.ker=Pbar ∧
 (∀h:W,(∀p:Pbar,p⁻¹*MulAut.conjNormal h p∈X0 Pbar 3)->h∈Pbar) ∧
 J^3∈Pbar ∧
 Nat.card U≤27 ∧
 1<Nat.card U ∧
 (∀u:U,(let T:U->U:=λw=>actU J w*w⁻¹;T (T (T u))=1)) ∧
 Nat.card ({u:U // actU J u*u⁻¹=1})≤3:=by
 classical
 haveI:Fact (Qt 2):=⟨Z3⟩;haveI:Fact (Qt 3):=⟨Z2⟩;let Pbar:=X1 W 3;haveI:Pbar.Normal:=X5 3;have c9:IsPGroup 3 Pbar:=X7 3
 have d5:Pbar≠⊥:=λhb=>by
  have htop:Subgroup.centralizer (Pbar:Set W)=⊤:=(by rw[hb];simp);have hle:Subgroup.centralizer (Pbar:Set W)≤Pbar:=b3;rw[htop,hb] at hle;have d8:J=1:=hle (YX J);rw[d8,orderOf_one] at b9;omega
 let Φ:=X0 Pbar 3;haveI:Φ.Normal:=X9 Pbar 3;let U:=Pbar⧸Φ;let V:=QuotientGroup.mk' Φ;have Y:∀a b:U,a*b=b*a:=Xi 3;have f6:∀u:U,u^3=1:=Xa 3;let actU:=Xl Pbar;have b6 (h:W) (p:Pbar):actU h (V p)=V (MulAut.conjNormal h p):=Yo Pbar h p
 have a2:actU.ker=Pbar:=by
  apply Qf
  ·
   apply Xy inferInstance;apply IsPGroup.iff_card.mpr
   have e4:¬2∣Nat.card actU.ker:=λh2=>by
    obtain⟨g,hg⟩:=exists_prime_orderOf_dvd_card' (G:=actU.ker) 2 h2
    have htriv:∀p:Pbar,p⁻¹*MulAut.conjNormal g.1 p∈Φ:=λp=>by
     apply(YP _).mp;change V (p⁻¹*MulAut.conjNormal g.1 p)=1;rw[Zw,Zx,<-b6,Z7.mp g.2,YT,ZI]
    have e6:(MulAut.conjNormal g.1:Qp Pbar)^(2^1)=1:=by
     ext p;rw[ZN,ZC,YS,<-YS,<-Zw,<-ZC];have f7:g.1^2=1:=(by have h0:=Zv Subtype.val (hg▸Zu g);simpa[Zq] using h0);rw[f7,Zy]
    have f8:=XH c9 (MulAut.conjNormal g.1) e6 htriv
    have hgP:g.1∈Pbar:=b3 (Z9.mpr λp hp=>by
     have h1:(MulAut.conjNormal g.1 ⟨p,hp⟩:Pbar).1=p:=by rw[f8];rfl
     exact(Zs.mp h1).symm)
    have d6:2∣Nat.card Pbar:=by
     have d9:orderOf (⟨g.1,hgP⟩:Pbar)=2:=(by rw[Ze];rwa[Ze] at hg);exact d9▸ZX (⟨g.1,hgP⟩:Pbar)
    obtain⟨r,hr⟩:=c9.exists_card_eq;rw[hr] at d6;have hcop:Qu 2 (3^r):=(by decide:Qu 2 3).pow_right r;exact(by decide:¬2∣1) (hcop▸Qe dvd_rfl d6)
   have a8:∀q:ℕ,q.Prime->q∣Nat.card actU.ker->q=3:=λq hq hqd=>by
    rcases a5 q hq (hqd.trans actU.ker.card_subgroup_dvd_card) with rfl|rfl
    . exact(e4 hqd).elim
    . rfl
   have hpow:∀n:ℕ,n≠0->(∀q:ℕ,q.Prime->q∣n->q=3)->∃k,n=3^k:=λn=>by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
     intro hn hp;by_cases h1:n=1
     . exact⟨0,by simp[h1]⟩
     . have hmin:n.minFac=3:=hp n.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd n)
       obtain⟨r,hr⟩:=hmin▸Nat.minFac_dvd n;have f9:r≠0:=(by rintro rfl;exact hn (by simpa using hr));obtain⟨k,hk⟩:=ih r (by omega) f9 (λq hq hqr=>hp q hq (hr▸dvd_mul_of_dvd_right hqr 3));exact⟨k+1,by rw[hr,hk,ZE]⟩
   exact hpow (Nat.card actU.ker) Nat.card_pos.ne' a8
  . intro p hp
    apply Z7.mpr;ext y;obtain⟨u,rfl⟩:=YQ Φ y;change V (MulAut.conjNormal p u)=V u;apply eq_of_inv_mul_eq_one;rw[<-Zx,<-Zw];apply(YP _).mpr;have heq:(MulAut.conjNormal p u)⁻¹*u=(⟨p,hp⟩:Pbar)*u⁻¹*(⟨p,hp⟩:Pbar)⁻¹*(u⁻¹)⁻¹:=(by apply YR;change(p*u.1*p⁻¹)⁻¹*u.1=p*u.1⁻¹*p⁻¹*(u.1⁻¹)⁻¹;group);rw[heq];exact Xe 3 ⟨p,hp⟩ u⁻¹
 have b2:∀h:W,(∀p:Pbar,p⁻¹*MulAut.conjNormal h p∈Φ)->h∈Pbar:=λh hh=>by
  rw[<-a2];apply Z7.mpr;ext y;obtain⟨p,rfl⟩:=YQ Φ y;change V (MulAut.conjNormal h p)=V p
  symm;apply eq_of_inv_mul_eq_one;rw[<-Zx,<-Zw];exact(YP _).mpr (hh p)
 let E:Qo W:=Pbar⊔Subgroup.zpowers J
 have e7:IsPGroup 3 E:=XK c9
  (IsPGroup.of_card (n:=2) (by rw[Z4,b9];rfl))
 have L:J∈E:=Qh (Zf J)
 have e8:Nat.card (Subgroup.centralizer ({(⟨J,L⟩:E)}:Set E))≤9:=by
  let f:Subgroup.centralizer ({(⟨J,L⟩:E)}:Set E)->Subgroup.centralizer ({J}:Set W) :=
   λu=>⟨u.1.1,YV.mpr (Zv Subtype.val (YV.mp u.2))⟩
  exact(Z6 f (λa b h=>YR (YR (show a.1.1=b.1.1 from Zv (λu:Subgroup.centralizer ({J}:Set W)=>u.1) h)))).trans d7
 have hQab_le9:Nat.card (E⧸commutator E)≤9 :=
  Xh e7 ⟨J,L⟩ e8
 let X:Qo E:=Pbar.subgroupOf E;haveI:X.Normal:=Subgroup.normal_subgroupOf
 have a0:Nat.card (E⧸X)=3:=by
  let a3:=QuotientGroup.mk' X
  have a4:∀y:E⧸X,y∈Subgroup.zpowers (a3 ⟨J,L⟩):=λy=>by
   obtain⟨q,rfl⟩:=YQ X y
   have hdecomp:∃p∈Pbar,∃i:ℤ,q.1=p*J^i:=by
    let S:Qo W :=
     { carrier:={g|∃p∈Pbar,∃i:ℤ,g=p*J^i}
       one_mem':=⟨1,Pbar.one_mem,0,by simp⟩
       mul_mem':=by rintro _ _ ⟨p1,hp1,i1,rfl⟩ ⟨p2,hp2,i2,rfl⟩;refine⟨p1*(J^i1*p2*(J^i1)⁻¹),Pbar.mul_mem hp1 (‹Pbar.Normal›.conj_mem p2 hp2 _),i1+i2,?_⟩;rw[ZQ];group
       inv_mem':=by
        rintro _ ⟨p,hp,i,rfl⟩;refine⟨(J^(-i))*p⁻¹*(J^(-i))⁻¹,‹Pbar.Normal›.conj_mem p⁻¹ (Pbar.inv_mem hp) _,-i,?_⟩
        rw[zpow_neg,ZL];group }
    have hle:E≤S:=sup_le (λp hp=>⟨p,hp,0,by simp⟩) (λ_ ⟨i,hi⟩=>⟨1,Pbar.one_mem,i,by simpa using hi.symm⟩);exact hle q.2
   obtain⟨p,hp,i,f4⟩:=hdecomp;refine⟨i,?_⟩;change a3 ⟨J,L⟩^i=a3 q
   symm;apply eq_of_inv_mul_eq_one;rw[<-map_zpow,<-Zx,<-Zw];apply(YP _).mpr;change q.1⁻¹*J^i∈Pbar;rw[f4,show (p*J^i)⁻¹*J^i=(J^i)⁻¹*p⁻¹*((J^i)⁻¹)⁻¹ by group];exact ‹Pbar.Normal›.conj_mem p⁻¹ (Pbar.inv_mem hp) _
  have c1:Subgroup.zpowers (a3 ⟨J,L⟩)=⊤:=eq_top_iff.mpr λy _=>a4 y;have g0:Nat.card (E⧸X)∣9:=by rw[<-YY,<-c1,Z4];have h1:orderOf (a3 ⟨J,L⟩)∣orderOf (⟨J,L⟩:E):=orderOf_map_dvd a3 _;rwa[Ze,b9] at h1
  have hgt1:1<Nat.card (E⧸X):=by
   by_contra! hle1
   haveI:Subsingleton (E⧸X):=(Zm.mp (Qf hle1 Zl)).1;exact c0 (show (⟨J,L⟩:E)∈X from (YP (⟨J,L⟩:E)).mp (Subsingleton.elim _ _))
  obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp g0;interval_cases k
  . simp only[Q1] at hk;omega
  . simpa using hk
  ·
   exfalso;have h9:Nat.card (E⧸X)=9:=by simpa using hk
   have a6:commutator E≤X:=Zc.mpr λa _ b _=>by
    apply(YP _).mp;change a3 (a*b*a⁻¹*b⁻¹)=1;have hcyc:IsCyclic (E⧸X):=⟨a3 ⟨J,L⟩,λy=>a4 y⟩;simp only[Zw,Zx];rw[mul_comm' (a3 a) (a3 b)];group
   have a7:commutator E=X:=by
    have h1:=YW (commutator E);have h2:=YW X;rw[h9] at h2;have hle:=Zj a6;have hpos:0<Nat.card X:=Zl;have hge:Nat.card X≤Nat.card (commutator E):=(by nlinarith);exact YZ a6 hge
   have b0:Subgroup.zpowers (⟨J,L⟩:E)=⊤:=Xx e7 _ λq=>by
    obtain⟨i,hi⟩:=a4 (a3 q);refine⟨(⟨J,L⟩:E)^i,⟨i,rfl⟩,?_⟩
    have hmem:((⟨J,L⟩:E)^i)⁻¹*q∈X:=(YP _).mp (by
     change a3 (((⟨J,L⟩:E)^i)⁻¹*q)=1
     change a3 ⟨J,L⟩^i=a3 q at hi;rw[Zw,Zx,map_zpow,hi,ZI])
    rw[<-a7] at hmem;exact(Zc.mpr λa _ b _=>Xe 3 a b) hmem
   have c2:∀a b:E,a*b=b*a:=λa b=>by
    obtain⟨i,rfl⟩:=b0.symm▸YX a;obtain⟨j,rfl⟩:=b0.symm▸YX b;change(⟨J,L⟩:E)^i*(⟨J,L⟩:E)^j=(⟨J,L⟩:E)^j*(⟨J,L⟩:E)^i;rw[<-ZQ,<-ZQ,add_comm]
   have c3:X=⊥:=(by rw[<-a7,eq_bot_iff];exact Zc.mpr λa _ b _=>by change a*b*a⁻¹*b⁻¹=1;rw[c2 a b];group);apply d5;rw[eq_bot_iff];intro p hp;have:(⟨p,Qg hp⟩:E)∈X:=hp;rw[c3] at this;exact Zv Subtype.val this
 have b4:J^3∈Pbar:=by change(⟨J^3,E.pow_mem L 3⟩:E)∈X;apply(YP (⟨J^3,E.pow_mem L 3⟩:E)).mp;change QuotientGroup.mk' X ((⟨J,L⟩:E)^3)=1;rw[Zz,<-a0];exact pow_card_eq_one'
 have b7:(actU J)^3=1:=by rw[<-Zz];exact Z7.mp (a2.symm▸b4)
 let T:U→*U :=
  { toFun:=λu=>actU J u*u⁻¹
    map_one':=by simp
    map_mul':=λa b=>by rw[Zw,Q5,Y b⁻¹ a⁻¹];calc actU J a*actU J b*(a⁻¹*b⁻¹)=actU J a*(actU J b*a⁻¹)*b⁻¹:=by group
     _=actU J a*(a⁻¹*actU J b)*b⁻¹:=by rw[Y (actU J b) a⁻¹]
     _=actU J a*a⁻¹*(actU J b*b⁻¹):=by group }
 have a1:Nat.card T.ker≤3:=by
  have hPQ_comm_le3:Nat.card (X⧸(commutator E).subgroupOf X)≤3:=by
   have a9:commutator E≤X:=Zc.mpr λa _ b _=>by
    apply(YP _).mp;change QuotientGroup.mk' X (a*b*a⁻¹*b⁻¹)=1;have hcyc:IsCyclic (E⧸X):=isCyclic_of_prime_card a0;simp only[Zw,Zx];rw[mul_comm' (QuotientGroup.mk' X a) (QuotientGroup.mk' X b)];group
   have h1:=YW X;have h2:=YW (commutator E);have h3:=YW ((commutator E).subgroupOf X)
   have b8:Nat.card ((commutator E).subgroupOf X)=Nat.card (commutator E):=by
    apply Qc
    exact
     { toFun:=λu=>⟨u.1.1,u.2⟩
       invFun:=λu=>⟨⟨u.1,a9 u.2⟩,u.2⟩
       left_inv:=λ_=>rfl
       right_inv:=λ_=>rfl }
   rw[a0] at h1;rw[b8] at h3;have hpos:0<Nat.card (commutator E):=Zl;nlinarith
  haveI:T.range.Normal:=⟨λa ha g=>by rw[Y g a];simpa using ha⟩
  have hU_Trange_le3:Nat.card (U⧸T.range)≤3:=by
   let ψ:X→*U⧸T.range:=(QuotientGroup.mk' T.range).comp
    (V.comp { toFun:=λu=>⟨u.1.1,u.2⟩,map_one':=rfl,map_mul':=λ_ _=>rfl })
   have hsurj:Function.Surjective ψ:=λy=>by
    obtain⟨u,rfl⟩:=YQ T.range y;obtain⟨p,rfl⟩:=YQ Φ u;exact⟨⟨⟨p.1,Qg p.2⟩,p.2⟩,rfl⟩
   have c4:(commutator E).subgroupOf X≤ψ.ker:=by
    have b1:∀a b:E,∃h:(a*b*a⁻¹*b⁻¹).1∈Pbar,V ⟨(a*b*a⁻¹*b⁻¹).1,h⟩∈T.range:=λa b=>by
     have hdecomp (q:E):∃p∈Pbar,∃i:ℤ,q.1=p*J^i:=by
      let S:Qo W :=
       { carrier:={g|∃p∈Pbar,∃i:ℤ,g=p*J^i}
         one_mem':=⟨1,Pbar.one_mem,0,by simp⟩
         mul_mem':=by rintro _ _ ⟨p1,hp1,i1,rfl⟩ ⟨p2,hp2,i2,rfl⟩;refine⟨p1*(J^i1*p2*(J^i1)⁻¹),Pbar.mul_mem hp1 (‹Pbar.Normal›.conj_mem p2 hp2 _),i1+i2,?_⟩;rw[ZQ];group
         inv_mem':=by
          rintro _ ⟨p,hp,i,rfl⟩;refine⟨(J^(-i))*p⁻¹*(J^(-i))⁻¹,‹Pbar.Normal›.conj_mem p⁻¹ (Pbar.inv_mem hp) _,-i,?_⟩
          rw[zpow_neg,ZL];group }
      exact(sup_le (λp hp=>⟨p,hp,0,by simp⟩) (λ_ ⟨i,hi⟩=>⟨1,Pbar.one_mem,i,by simpa using hi.symm⟩):E≤S) q.2
     obtain⟨p1,hp1,i1,ha⟩:=hdecomp a;obtain⟨p2,hp2,i2,hb⟩:=hdecomp b
     have c5:(a*b*a⁻¹*b⁻¹).1∈Pbar:=by
      have g3:commutator E≤X:=Zc.mpr λu _ v _=>by
       apply(YP _).mp;change QuotientGroup.mk' X (u*v*u⁻¹*v⁻¹)=1;have hcyc:IsCyclic (E⧸X):=isCyclic_of_prime_card a0;simp only[Zw,Zx];rw[mul_comm' (QuotientGroup.mk' X u) (QuotientGroup.mk' X v)];group
      exact g3 (Zb (YX a) (YX b))
     refine⟨c5,?_⟩
     have b5:∀i:ℤ,∀u:U,(actU (J^i)) u*u⁻¹∈T.range:=λi=>by
      induction i using Int.induction_on with
      | zero=>intro u;simp
      | succ n ih =>
       intro u;rw[ZQ,ZR,Zw,YS]
       have h1:(actU (J^(n:ℤ))) (actU J u)*u⁻¹ =
        ((actU (J^(n:ℤ))) (actU J u)*(actU J u)⁻¹)*(actU J u*u⁻¹):=by group
       rw[h1];exact T.range.mul_mem (ih (actU J u)) ⟨u,rfl⟩
      | pred n ih =>
       intro u;rw[zpow_sub,ZR,Zw,Zx,YS]
       have d0:(actU J)⁻¹ u*u⁻¹∈T.range:=by
        have h0:((actU J) ((actU J)⁻¹ u)*((actU J)⁻¹ u)⁻¹)⁻¹=(actU J)⁻¹ u*u⁻¹:=(by rw[MulAut.apply_inv_self,Q5,ZL]);rw[<-h0];exact T.range.inv_mem ⟨(actU J)⁻¹ u,rfl⟩
       have h1:(actU (J^(-n:ℤ))) ((actU J)⁻¹ u)*u⁻¹ =
        ((actU (J^(-n:ℤ))) ((actU J)⁻¹ u)*((actU J)⁻¹ u)⁻¹)*((actU J)⁻¹ u*u⁻¹):=by group
       rw[h1];exact T.range.mul_mem (ih _) d0
     have hconjP (g:W) (p:Pbar):(MulAut.conjNormal g p).1=g*p.1*g⁻¹:=rfl;let u1:Pbar:=⟨p1,hp1⟩;let u2:Pbar:=⟨p2,hp2⟩;let w1:Pbar:=MulAut.conjNormal (J^i1) u2;let w2:Pbar:=MulAut.conjNormal (J^i2) u1;have c6:J^i1*J^i2=J^i2*J^i1:=by rw[<-ZQ,<-ZQ,add_comm]
     have d1:(a*b*a⁻¹*b⁻¹).1 =
      p1*(J^i1*p2*(J^i1)⁻¹)*(J^i2*p1⁻¹*(J^i2)⁻¹)*p2⁻¹:=by
      change a.1*b.1*a.1⁻¹*b.1⁻¹=_;rw[ha,hb]
      calc p1*J^i1*(p2*J^i2)*(p1*J^i1)⁻¹*(p2*J^i2)⁻¹=p1*(J^i1*p2*(J^i1)⁻¹)*(J^i1*J^i2)*(J^i1)⁻¹*p1⁻¹*(J^i2)⁻¹*p2⁻¹:=by group
       _=p1*(J^i1*p2*(J^i1)⁻¹)*(J^i2*J^i1)*(J^i1)⁻¹*p1⁻¹*(J^i2)⁻¹*p2⁻¹:=by rw[c6]
       _=p1*(J^i1*p2*(J^i1)⁻¹)*(J^i2*p1⁻¹*(J^i2)⁻¹)*p2⁻¹:=by group
     have e9:(⟨(a*b*a⁻¹*b⁻¹).1,c5⟩:Pbar)=u1*w1*w2⁻¹*u2⁻¹:=YR (by
      rw[d1];change _=p1*(J^i1*p2*(J^i1)⁻¹)*(J^i2*p1*(J^i2)⁻¹)⁻¹*p2⁻¹
      group)
     rw[e9,Zw,Zw,Zw,Zx,Zx];have hw1:V w1=actU (J^i1) (V u2):=rfl;have hw2:V w2=actU (J^i2) (V u1):=rfl;rw[hw1,hw2]
     have d2:V u1*actU (J^i1) (V u2)*(actU (J^i2) (V u1))⁻¹*(V u2)⁻¹ =
      (actU (J^i1) (V u2)*(V u2)⁻¹)*(actU (J^i2) (V u1)*(V u1)⁻¹)⁻¹:=by
      rw[Q5,ZL]
      calc V u1*actU (J^i1) (V u2)*(actU (J^i2) (V u1))⁻¹*(V u2)⁻¹=(actU (J^i1) (V u2)*V u1)*((V u2)⁻¹*(actU (J^i2) (V u1))⁻¹):=by rw[Y (V u1),ZA (actU (J^i1) (V u2)*V u1),Y (actU (J^i2) (V u1))⁻¹]
       _=actU (J^i1) (V u2)*(V u1*(V u2)⁻¹)*(actU (J^i2) (V u1))⁻¹:=by group
       _=actU (J^i1) (V u2)*((V u2)⁻¹*V u1)*(actU (J^i2) (V u1))⁻¹:=by rw[Y (V u1)]
       _=_:=by group
     rw[d2];exact T.range.mul_mem (b5 i1 (V u2)) (T.range.inv_mem (b5 i2 (V u1)))
    intro u hu
    let K:Qo E :=
     { carrier:={q|∃hq:q.1∈Pbar,V ⟨q.1,hq⟩∈T.range}
       one_mem':=⟨Pbar.one_mem,by change V 1∈T.range;rw[Zy];exact T.range.one_mem⟩
       mul_mem':=λ{x y} ⟨hx,htx⟩ ⟨hy,hty⟩=>⟨Pbar.mul_mem hx hy,by
        have:(⟨(x*y).1,Pbar.mul_mem hx hy⟩:Pbar)=⟨x.1,hx⟩*⟨y.1,hy⟩:=rfl
        rw[this,Zw];exact T.range.mul_mem htx hty⟩
       inv_mem':=λ{x} ⟨hx,htx⟩=>⟨Pbar.inv_mem hx,by
        have:(⟨x⁻¹.1,Pbar.inv_mem hx⟩:Pbar)=(⟨x.1,hx⟩:Pbar)⁻¹:=rfl
        rw[this,Zx];exact T.range.inv_mem htx⟩ }
    have f0:commutator E≤K:=Zc.mpr λa _ b _=>b1 a b;obtain⟨_,e0⟩:=f0 hu;apply Z7.mpr;exact(YP _).mpr e0
   let f:X⧸(commutator E).subgroupOf X→*U⧸T.range :=
    QuotientGroup.lift ((commutator E).subgroupOf X) ψ (λu hu=>Z7.mp (c4 hu))
   have d3:Function.Surjective f:=λy=>by
    obtain⟨u,rfl⟩:=hsurj y;exact⟨QuotientGroup.mk' _ u,rfl⟩
   have h1:=f.ker.card_mul_index;rw[Zk,Z8.mpr d3,YY] at h1;have hpos:0<Nat.card f.ker:=Zl;nlinarith
  have h1:=T.ker.card_mul_index;rw[Zk] at h1;have h2:=YW T.range;have hpos:0<Nat.card T.range:=Zl;nlinarith
 have f1:∀u:U,T (T (T u))=1:=λu=>by
  have ha3:actU J (actU J (actU J u))=u:=(by have:=Zv (λf:Qp U=>f u) b7;simpa[ZD,ZC,YS] using this);dsimp[T];letI:CommGroup U:={ (inferInstance:Group U) with mul_comm:=Y };simp only[Zw,Zx,ha3,mul_inv,ZL];have c7 (w:U):w*w*w=1:=by have:=f6 w;rwa[ZD,ZC] at this
  calc u*(actU J (actU J u))⁻¹*((actU J (actU J u))⁻¹*actU J u)*((actU J (actU J u))⁻¹*actU J u*(actU J u*u⁻¹))=(u*u⁻¹)*((actU J u)*(actU J u)*(actU J u))*((actU J (actU J u))⁻¹*(actU J (actU J u))⁻¹*(actU J (actU J u))⁻¹):=by ac_rfl
   _=1:=by rw[ZH,c7,c7,ZF,ZF]
 have c8:Nat.card U≤27:=by
  let T1:T.range→*T.range :=
   { toFun:=λy=>⟨T y.1,⟨y.1,rfl⟩⟩
     map_one':=YR (Zy T)
     map_mul':=λa b=>YR (Zw T a.1 b.1) }
  have hT1_ker:Nat.card T1.ker≤3:=by let f:T1.ker->T.ker:=λu=>⟨u.1.1,Zv Subtype.val (Z7.mp u.2)⟩;exact(Z6 f (λa b h=>YR (YR (Zv (λz:T.ker=>z.1) h)))).trans a1
  have hT1_range:Nat.card T1.range≤3:=by
   let f:T1.range->T.ker:=λy=>⟨y.1.1,by
    obtain⟨⟨z,u,hu⟩,hy⟩:=y.2;change T y.1.1=1
    rw[<-Zv Subtype.val hy];change T (T z)=1;rw[<-hu];exact f1 u⟩
   exact(Z6 f (λa b h=>YR (YR (Zv (λz:T.ker=>z.1) h)))).trans a1
  have h1:=T.ker.card_mul_index;rw[Zk] at h1;have h2:=T1.ker.card_mul_index;rw[Zk] at h2;nlinarith
 have d4:1<Nat.card U:=by
  haveI:Qr Pbar:=Pbar.nontrivial_iff_ne_bot.mpr d5
  by_contra! hle1
  haveI:Subsingleton U:=(Zm.mp (Qf hle1 Zl)).1;apply XE c9;rw[eq_top_iff];intro p _;exact(YP p).mp (Subsingleton.elim _ _)
 exact⟨a2,b2,b4,c8,d4,f1,a1⟩
lemma Yn {X:Type*}[Group X][Qq X][Group.IsSolvable X](g7:Xd X)(a8:∀p:ℕ,p.Prime->p∣Nat.card X->p=2\/p=3)(g8:Subgroup.centralizer ((X1 X 3:Qo X):Set X)≤X1 X 3)(x1:X)(l9:orderOf x1=9)(k8:Nat.card (Subgroup.centralizer ({x1}:Set X))≤9)(d0:x1∉X1 X 3)(d1:¬(∀c:X,(∃k:ℕ,orderOf c=2^k)->c^2=1)):haveI:Fact (Qt 3):=⟨Z2⟩
 haveI:(X1 X 3).Normal:=X5 3;haveI:(X0 (X1 X 3) 3).Normal:=X9 _ 3
 Nat.card ((X1 X 3)⧸X0 (X1 X 3) 3)=27:=by
 classical
 haveI:Fact (Qt 2):=⟨Z3⟩;haveI:Fact (Qt 3):=⟨Z2⟩;let a5:=X1 X 3;haveI:a5.Normal:=X5 3;have e4:IsPGroup 3 a5:=X7 3;let Φ:=X0 a5 3;haveI:Φ.Normal:=X9 a5 3;let U:=a5⧸Φ;have a0:∀a b:U,a*b=b*a:=Xi 3;have a9:∀u:U,u^3=1:=Xa 3;let a6:=Xl a5
 obtain⟨b3,_,k1,g6,k2,g9',b5'⟩ :=
  XS a8 g8 x1 l9 k8 d0
 let T:U→*U :=
  { toFun:=λu=>a6 x1 u*u⁻¹
    map_one':=by simp
    map_mul':=λa b=>by rw[Zw,Q5,a0 b⁻¹ a⁻¹];calc a6 x1 a*a6 x1 b*(a⁻¹*b⁻¹)=a6 x1 a*(a6 x1 b*a⁻¹)*b⁻¹:=by group
     _=a6 x1 a*(a⁻¹*a6 x1 b)*b⁻¹:=by rw[a0 (a6 x1 b) a⁻¹]
     _=a6 x1 a*a⁻¹*(a6 x1 b*b⁻¹):=by group }
 have g9:∀u:U,T (T (T u))=1:=g9';have b5:Nat.card T.ker≤3:=b5'
 have j0:Nat.card U≠3:=λhU3_card=>d1 λc ⟨k,hck⟩=>by
  have hcyc:IsCyclic U:=isCyclic_of_prime_card hU3_card;have hA2:Nat.card (Qp U)=2:=(by rw[IsCyclic.card_mulAut,hU3_card];decide);have d2:c^2∈a6.ker:=(by apply Z7.mpr;rw[Zz];exact hA2▸pow_card_eq_one');rw[b3] at d2;have k9:orderOf (c^2)∣3^(Classical.choose e4.exists_card_eq):=(by have h1:=ZX (⟨c^2,d2⟩:a5);rwa[Ze,Qj e4.exists_card_eq] at h1);have c3:c^(2^k)=1:=hck▸Zu c;have l0:orderOf (c^2)∣2^k:=Zr (by rw[<-ZO,ZB,ZO,c3,ZZ])
  have hcop:Qu (3^(Classical.choose e4.exists_card_eq)) (2^k) :=
   ((by decide:Qu 3 2).pow_left _).pow_right k
  exact Zt.mp (Q9.mp (hcop▸Qe k9 l0))
 let L:=X⧸a5;let qP:=QuotientGroup.mk' a5;haveI:Qq L:=Fintype.ofFinite L;have m0:Xd L:=XF g7 a5;have l1:X1 L 3=⊥:=Xm 3
 have b4:∀p:ℕ,p.Prime->p∣Nat.card L->p=2\/p=3:=λp hp hpd =>
  a8 p hp (hpd.trans a5.card_quotient_dvd_card)
 let E:L→*Qp U:=QuotientGroup.lift a5 a6 (λp hp=>Z7.mp (b3.symm▸hp))
 have b0:Function.Injective E:=by rw[injective_iff_map_eq_one];intro y hy;obtain⟨h,rfl⟩:=YQ a5 y;exact(YP h).mpr (by change h∈X1 X 3;rw[<-b3];exact Z7.mp hy)
 let V:L:=qP x1
 have d3:orderOf V=3:=by
  have h3:V^3=1:=(YP (x1^3)).mpr k1
  exact((Q7 Z2).mp (Zr h3)).resolve_left
   (λh1=>d0 ((YP x1).mp (Zt.mp h1)))
 have j1:Nat.card U≠9:=λhU9=>by
  have m1:8∣Nat.card L:=by
   have l2:∃c:X,(∃k:ℕ,orderOf c=2^k)/\c^2≠1:=(by by_contra! hall;exact d1 hall);obtain⟨c,⟨k,hck⟩,hc2_ne⟩:=l2
   have b9:c^2∉a5:=λhP=>hc2_ne (by
    have k9:orderOf (c^2)∣3^(Classical.choose e4.exists_card_eq):=(by have h1:=ZX (⟨c^2,hP⟩:a5);rwa[Ze,Qj e4.exists_card_eq] at h1);have c3:c^(2^k)=1:=hck▸Zu c;have l0:orderOf (c^2)∣2^k:=Zr (by rw[<-ZO,ZB,ZO,c3,ZZ])
    have hcop:Qu (3^(Classical.choose e4.exists_card_eq)) (2^k) :=
     ((by decide:Qu 3 2).pow_left _).pow_right k
    exact Zt.mp (Q9.mp (hcop▸Qe k9 l0)))
   have f6:∃m,orderOf (qP c)=2^m:=(by have hd:orderOf (qP c)∣2^k:=hck▸orderOf_map_dvd qP c;obtain⟨m,_,hm⟩:=(Q8 Z3).mp hd;exact⟨m,hm⟩);obtain⟨m,hm⟩:=f6
   have hm2:2 ≤ m:=by
    by_contra! hlt
    interval_cases m
    . apply b9;apply(YP (c^2)).mp
      have h1:qP c=1:=Zt.mp (by simpa using hm);change(qP c)^2=1;rw[h1,ZZ]
    . apply b9;exact(YP (c^2)).mp ((by simpa using hm)▸Zu (qP c))
   let c4:L:=(qP c)^(2^(m-2))
   have m2:orderOf c4=4:=by
    dsimp[c4];have hd:2^(m-2)∣orderOf (qP c):=hm▸pow_dvd_pow 2 (Nat.sub_le m 2)
    rw[orderOf_pow_of_dvd (pow_ne_zero _ (by decide)) hd,hm,
     Nat.pow_div (Nat.sub_le m 2) (by decide:0<2),show m-(m-2)=2 by omega]
   have h8:=Xo m0 c4;rw[m2] at h8;exact h8
  have g0:Nat.card (Qp U)≤48:=by
   haveI:Qr U:=Zd.mp (by omega);obtain⟨J,k3⟩:=exists_ne (1:U)
   have c0:Nat.card (Subgroup.zpowers J)=3:=by
    rw[Z4]
    exact((Q7 Z2).mp (Zr (a9 J))).resolve_left
     (λh=>k3 (Zt.mp h))
   have c5:∃u2:U,u2∉Subgroup.zpowers J:=by
    by_contra! hall
    have htop:Subgroup.zpowers J=⊤:=eq_top_iff.mpr λu _=>hall u;have:Nat.card U=3:=(by rw[<-YY,<-htop,c0]);omega
   obtain⟨u2,hu2⟩:=c5
   have hgen:Subgroup.zpowers J⊔Subgroup.zpowers u2=⊤:=by
    have hlt:Subgroup.zpowers J<Subgroup.zpowers J⊔Subgroup.zpowers u2 :=
     Q2 le_sup_left λheq=>hu2 (heq.symm▸Qh (Zf u2))
    have m3:3<Nat.card (Subgroup.zpowers J⊔Subgroup.zpowers u2:Qo U) :=
     c0▸Q2 (Zj hlt.le) (λh=>hlt.ne (YZ hlt.le h.ge))
    have hd:=(Subgroup.zpowers J⊔Subgroup.zpowers u2:Qo U).card_subgroup_dvd_card;rw[hU9] at hd;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd;interval_cases k<;>try omega
    exact Zi _ (by rw[hk,hU9];rfl)
   let c6:={q:U × U // q.1≠1/\q.2∉Subgroup.zpowers q.1}
   let f:Qp U->c6:=λe=>⟨(e J,e u2),
    ⟨λh=>k3 (e.injective (h.trans (Zy e).symm)),λ⟨i,hi⟩=>hu2 ⟨i,e.injective (by simpa[map_zpow] using hi)⟩⟩⟩
   have hf:Function.Injective f:=λe1 e2 he=>by
    have h1:e1 J=e2 J:=Zv (λq:c6=>q.1.1) he;have h2:e1 u2=e2 u2:=Zv (λq:c6=>q.1.2) he;ext u
    let e6:Qo U :=
     { carrier:={w|e1 w=e2 w}
       one_mem':=by simp
       mul_mem':=λ{a b} ha hb=>by change e1 (a*b)=e2 (a*b);rw[Zw,Zw,ha,hb]
       inv_mem':=λ{a} ha=>by change e1 a⁻¹=e2 a⁻¹;rw[Zx,Zx,ha] }
    have hle:Subgroup.zpowers J⊔Subgroup.zpowers u2≤e6:=sup_le
     (Za.mpr h1) (Za.mpr h2)
    rw[hgen] at hle;exact hle (YX u)
   haveI:Qq U:=Fintype.ofFinite U
   have j2:Nat.card c6=48:=by
    rw[Z5,Fintype.card_subtype]
    have h1:(Finset.univ.filter (λq:U × U=>q.1≠1/\q.2∉Subgroup.zpowers q.1)).card =
     ∑ a∈Finset.univ.filter (λa:U=>a≠1),(Finset.univ.filter (λb:U=>b∉Subgroup.zpowers a)).card:=by
     rw[<-Finset.card_sigma]
     refine Finset.card_bij (λq _=>⟨q.1,q.2⟩) (λq hq=>by
      have:=(Finset.mem_filter.mp hq).2;simp[this.1,this.2])
      (λq1 _ q2 _ h=>Prod.ext (Zv Sigma.fst h) (by cases q1;cases q2;cases h;rfl))
      (λ⟨a,b⟩ h=>⟨(a,b),by
       simp only[Finset.mem_sigma,Finset.mem_filter,Qi,true_and] at h
       exact Finset.mem_filter.mpr ⟨Qi _,h.1,h.2⟩,rfl⟩)
    rw[h1]
    have j3 (a:U) (ha:a≠1):(Finset.univ.filter (λb:U=>b∉Subgroup.zpowers a)).card=6:=by
     have ha3:(Finset.univ.filter (λb:U=>b∈Subgroup.zpowers a)).card=3:=by
      rw[<-Fintype.card_subtype,<-Z5,Z4]
      exact((Q7 Z2).mp (Zr (a9 a))).resolve_left
       (λh=>ha (Zt.mp h))
     have c7:Fintype.card U=9:=(by rw[<-Z5];exact hU9);have d4:=Fintype.card_subtype_compl (p:=λb:U=>b∈Subgroup.zpowers a);rw[Fintype.card_subtype,Fintype.card_subtype,ha3,c7] at d4;exact d4
    rw[Finset.sum_congr rfl λa ha=>j3 a (Finset.mem_filter.mp ha).2,Finset.sum_const,smul_eq_mul]
    have h8:(Finset.univ.filter (λa:U=>a≠1)).card=8:=by
     have c7:Fintype.card U=9:=(by rw[<-Z5];exact hU9);have d4:=Fintype.card_subtype_compl (p:=λa:U=>a=1);rw[Fintype.card_subtype,Fintype.card_subtype,show (Finset.univ.filter (λa:U=>a=1)).card=1 by rw[Finset.filter_eq',if_pos (Qi _),Finset.card_singleton],c7] at d4;exact d4
    rw[h8]
   exact(Z6 f hf).trans j2.le
  have o1:¬9∣Nat.card L:=λh9=>by
   have h72:72∣Nat.card L:=(by decide:Qu 8 9).mul_dvd_of_dvd_of_dvd m1 h9;have hle:=(Qa Zl h72).trans ((Z6 E b0).trans g0);omega
  have h5K:¬5∣Nat.card L:=λh5=>by rcases b4 5 (by decide) h5 with h|h<;>omega
  have c1:Nat.card (Subgroup.centralizer ({V}:Set L))≤6:=by
   have hTker_gt1:1<Nat.card T.ker:=by
    haveI:Qr U:=Zd.mp (by omega);have h1:=T.ker.card_mul_index;rw[Zk,hU9] at h1
    by_contra! hle1
    have l3:Nat.card T.ker=1:=Qf hle1 Zl;rw[l3,ZF] at h1;have b7:T.range=⊤:=Zi _ (h1.trans hU9.symm);obtain⟨u,k3⟩:=exists_ne (1:U);obtain⟨J,k4⟩:=b7.symm▸YX u;obtain⟨u2,k5⟩:=b7.symm▸YX J;obtain⟨u3,k6⟩:=b7.symm▸YX u2;exact k3 (by rw[<-k4,<-k5,<-k6,g9 u3])
   have b6:Nat.card T.ker=3:=by have hd:Nat.card T.ker∣9:=hU9▸T.ker.card_subgroup_dvd_card;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd;interval_cases k<;>omega
   have a7:T.range=T.ker:=by
    have h1:=T.ker.card_mul_index;rw[Zk,hU9,b6] at h1;have g3:Nat.card T.range=3:=by omega
    have hle:T.range≤T.ker:=by
     by_contra hnot;obtain⟨w,n6,e0⟩:∃w∈T.range,w∉T.ker:=by by_contra! h;exact hnot h
     have m4:T.range⊓T.ker=⊥:=by
      have hd:=Zg (inf_le_left:T.range⊓T.ker≤T.range);rw[g3] at hd;rcases(Q7 Z2).mp hd with h1|h3
      . exact Zh _ h1
      . exfalso;have heq:=YZ (inf_le_left:T.range⊓T.ker≤T.range) (by rw[h3,g3])
        exact e0 (heq.symm▸n6).2
     have j4:T w≠1:=λh1=>e0 h1
     have g4:T (T w)≠1:=λh1=>by
      have hmem:T w∈T.range⊓T.ker:=⟨⟨w,rfl⟩,h1⟩;rw[m4] at hmem;exact j4 hmem
     obtain⟨u,rfl⟩:=n6;exact g4 (g9 u)
    exact YZ hle (by rw[b6,g3])
   have c5:∃u2:U,u2∉T.ker:=by
    by_contra! hall
    have htop:T.ker=⊤:=eq_top_iff.mpr λu _=>hall u;have:Nat.card T.ker=9:=(by rw[htop,YY,hU9]);omega
   obtain⟨u2,hu2⟩:=c5;let J:U:=T u2;have a3:J≠1:=λh=>hu2 h;have d5:E V J=J:=(by have h1:J∈T.ker:=a7▸(⟨u2,rfl⟩:J∈T.range);exact ZW.mp h1);have b8:E V u2=u2*J:=by change a6 x1 u2=u2*(a6 x1 u2*u2⁻¹);rw[a0 u2,ZA,ZI,ZG]
   have hgen:Subgroup.zpowers J⊔Subgroup.zpowers u2=⊤:=by
    have d6:Subgroup.zpowers J=T.ker:=by
     have hle:Subgroup.zpowers J≤T.ker:=Za.mpr (a7▸⟨u2,rfl⟩)
     have h3:Nat.card (Subgroup.zpowers J)=3:=by
      rw[Z4]
      exact((Q7 Z2).mp (Zr (a9 J))).resolve_left
       (λh=>a3 (Zt.mp h))
     exact YZ hle (by rw[b6,h3])
    have hlt:Subgroup.zpowers J<Subgroup.zpowers J⊔Subgroup.zpowers u2 :=
     Q2 le_sup_left λheq=>hu2 (d6▸(heq.symm▸Qh (Zf u2)))
    have m3:3<Nat.card (Subgroup.zpowers J⊔Subgroup.zpowers u2:Qo U):=by
     have h3:Nat.card (Subgroup.zpowers J)=3:=(by rw[d6,b6]);exact h3▸Q2 (Zj hlt.le) (λh=>hlt.ne (YZ hlt.le h.ge))
    have hd:=(Subgroup.zpowers J⊔Subgroup.zpowers u2:Qo U).card_subgroup_dvd_card;rw[hU9] at hd;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd;interval_cases k<;>try omega
    exact Zi _ (by rw[hk,hU9];rfl)
   have W:∀w:U,∃a b:ZMod 3,w=J^a.val*u2^b.val:=by
    let S:Qo U :=
     { carrier:={w|∃a b:ZMod 3,w=J^a.val*u2^b.val}
       one_mem':=⟨0,0,by simp⟩
       mul_mem':=by
        rintro _ _ ⟨a1,b1,rfl⟩ ⟨a2,b2,rfl⟩;refine⟨a1+a2,b1+b2,?_⟩
        have hp (z:U) (x y:ZMod 3):z^(x+y).val=z^x.val*z^y.val:=by
         rw[<-ZM];have hm (n:ℕ):z^n=z^(n % 3):=(by have hd:=Qb n 3;conv_lhs=>rw[<-hd,ZM,ZO,a9 z,ZZ,ZF]);rw[hm (x.val+y.val),ZMod.val_add]
        rw[hp J,hp u2];calc J^a1.val*u2^b1.val*(J^a2.val*u2^b2.val)=J^a1.val*(u2^b1.val*J^a2.val)*u2^b2.val:=by group
         _=J^a1.val*(J^a2.val*u2^b1.val)*u2^b2.val:=by rw[a0 (u2^b1.val)]
         _=_:=by group
       inv_mem':=by
        rintro _ ⟨a,b,rfl⟩;refine⟨-a,-b,?_⟩;have c8 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
        have hi (z:U) (x:ZMod 3):(z^x.val)⁻¹=z^(-x).val:=by
         rcases c8 x with rfl|rfl|rfl
         . simp
         . rw[Xf,Ys,ZN]
           exact ZS (by rw[<-ZE,a9 z])
         . rw[Xu,Yr,ZN]
           exact ZT (by rw[<-ZE,a9 z])
        rw[Q5,a0 _ _,hi J,hi u2] }
    have hle:Subgroup.zpowers J⊔Subgroup.zpowers u2≤S:=sup_le
     (Za.mpr ⟨1,0,by simp[Xf]⟩)
     (Za.mpr ⟨0,1,by simp[Xf]⟩)
    rw[hgen] at hle;exact λw=>hle (YX w)
   have d7 (a1 b1 a2 b2:ZMod 3) (h:J^a1.val*u2^b1.val=J^a2.val*u2^b2.val) :
    a1=a2/\b1=b2:=by
    have h1:u2^(b1-b2).val∈T.ker:=by
     have hp (z:U) (x y:ZMod 3):z^(x+y).val=z^x.val*z^y.val:=by
      rw[<-ZM];have hm (n:ℕ):z^n=z^(n % 3):=(by have hd:=Qb n 3;conv_lhs=>rw[<-hd,ZM,ZO,a9 z,ZZ,ZF]);rw[hm (x.val+y.val),ZMod.val_add]
     have hsub:J^(a1-a2).val*u2^(b1-b2).val=1:=by
      have hmul:(J^(a1-a2).val*u2^(b1-b2).val)*(J^a2.val*u2^b2.val) =
       J^a1.val*u2^b1.val:=by
       calc J^(a1-a2).val*u2^(b1-b2).val*(J^a2.val*u2^b2.val)=J^(a1-a2).val*(u2^(b1-b2).val*J^a2.val)*u2^b2.val:=by group
        _=J^(a1-a2).val*(J^a2.val*u2^(b1-b2).val)*u2^b2.val:=by rw[a0 (u2^(b1-b2).val)]
        _=(J^(a1-a2).val*J^a2.val)*(u2^(b1-b2).val*u2^b2.val):=by group
        _=J^(a1-a2+a2).val*u2^(b1-b2+b2).val:=by rw[<-hp J,<-hp u2]
        _=J^a1.val*u2^b1.val:=by rw[sub_add_cancel,sub_add_cancel]
      rw[h] at hmul;exact mul_right_cancel (b:=J^a2.val*u2^b2.val) (by simpa using hmul)
     have e7:J^(a1-a2).val∈T.ker:=T.ker.pow_mem (a7▸⟨u2,rfl⟩) _;have heq:u2^(b1-b2).val=(J^(a1-a2).val)⁻¹:=ZU hsub;rw[heq];exact T.ker.inv_mem e7
    have c8 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
    have hb:b1=b2:=by
     apply sub_eq_zero.mp;rcases c8 (b1-b2) with hd|hd|hd
     . exact hd
     . exfalso;rw[hd,Xf,ZN] at h1;exact hu2 h1
     . exfalso;rw[hd] at h1;have hsq:=T.ker.pow_mem h1 2
       rw[Xu,<-ZO,show 2*2=3+1 by rfl,ZM,a9 u2,ZF,ZN] at hsq;exact hu2 hsq
    subst hb;have ha:J^a1.val=J^a2.val:=mul_right_cancel h;refine⟨?_,rfl⟩;rcases c8 a1 with rfl|rfl|rfl<;>rcases c8 a2 with rfl|rfl|rfl<;>try rfl
    all_goals (exfalso;simp only[ZMod.val_zero,Xf,Xu,Q1,ZN] at ha)
    . exact a3 ha.symm
    . have h2:=Zv (·^2) ha;rw[ZZ,<-ZO,show 2*2=3+1 by rfl,ZM,a9 J,ZF,ZN] at h2
      exact a3 h2.symm
    . exact a3 ha
    . exact a3 (mul_left_cancel (a:=J) (by rw[<-ZC,<-ha,ZG]))
    . have h2:=Zv (·^2) ha;rw[ZZ,<-ZO,show 2*2=3+1 by rfl,ZM,a9 J,ZF,ZN] at h2
      exact a3 h2
    . exact a3 (mul_left_cancel (a:=J) (by rw[<-ZC,ha,ZG]))
   let f:Subgroup.centralizer ({V}:Set L)->Bool × ZMod 3:=λg =>
    let c:=Classical.choose (W (E g.1 u2))
    (decide (E g.1 J=J),c)
   have hf:Function.Injective f:=λg1 g2 he=>by
    have d8 (g:Subgroup.centralizer ({V}:Set L)):E g.1*E V=E V*E g.1:=by rw[<-Zw,<-Zw,YV.mp g.2]
    have e8 (g:Subgroup.centralizer ({V}:Set L)):E g.1 J=J\/E g.1 J=J^2:=by
     have hmem:E g.1 J∈T.ker:=by
      change a6 x1 (E g.1 J)*(E g.1 J)⁻¹=1;have:E V (E g.1 J)=E g.1 J:=(by rw[<-YS,<-d8 g,YS,d5]);change E V (E g.1 J)*(E g.1 J)⁻¹=1;rw[this,ZH]
     obtain⟨a,b,hab⟩:=W (E g.1 J)
     have o2:b=0:=by
      have h1:u2^b.val∈T.ker:=by
       have e7:J^a.val∈T.ker:=T.ker.pow_mem (a7▸⟨u2,rfl⟩) _;have:u2^b.val=(J^a.val)⁻¹*E g.1 J:=(by rw[hab];group);rw[this];exact T.ker.mul_mem (T.ker.inv_mem e7) hmem
      have c8 (x:ZMod 3):x=0\/x=1\/x=2:=(by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]);rcases c8 b with rfl|rfl|rfl
      . rfl
      . exfalso;rw[Xf,ZN] at h1;exact hu2 h1
      . exfalso;have hsq:=T.ker.pow_mem h1 2
        rw[Xu,<-ZO,show 2*2=3+1 by rfl,ZM,a9 u2,ZF,ZN] at hsq;exact hu2 hsq
     rw[o2,ZMod.val_zero,Q1,ZG] at hab;have c8 (x:ZMod 3):x=0\/x=1\/x=2:=(by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]);rcases c8 a with rfl|rfl|rfl
     . exfalso;exact a3 ((E g.1).injective (by simpa[ZMod.val_zero] using hab))
     . left;simpa[Xf] using hab
     . right;simpa[Xu] using hab
    have e9 (g:Subgroup.centralizer ({V}:Set L)) :
     let a:=Classical.choose (W (E g.1 u2));let b:=Classical.choose (Qj (W (E g.1 u2)))
     b=if E g.1 J=J then 1 else 2:=by
     intro a b;have hab:E g.1 u2=J^a.val*u2^b.val:=Qj (Qj (W (E g.1 u2)));have h1:E V (E g.1 u2)=E g.1 (E V u2):=(by rw[<-YS,<-d8 g,YS]);have j5 (n:ℕ):E V (u2^n)=J^n*u2^n:=by rw[Zz,b8,(show Qs u2 J from a0 u2 J).mul_pow,a0 (u2^n)]
     have hl:E V (E g.1 u2)=J^(a+b).val*u2^b.val:=by
      rw[hab,Zw,Zz,d5,j5]
      have hp:J^(a+b).val=J^a.val*J^b.val:=by
       rw[<-ZM];have hm (n:ℕ):J^n=J^(n % 3):=(by have hd:=Qb n 3;conv_lhs=>rw[<-hd,ZM,ZO,a9 J,ZZ,ZF]);rw[hm (a.val+b.val),ZMod.val_add]
      rw[hp];group
     rcases e8 g with n9|o0
     . simp only[n9,↓reduceIte]
       have hr:E g.1 (E V u2)=J^(a+1).val*u2^b.val:=by
        rw[b8,Zw,hab,n9]
        have hp:J^(a+1).val=J^a.val*J:=by
         have hm (n:ℕ):J^n=J^(n % 3):=(by have hd:=Qb n 3;conv_lhs=>rw[<-hd,ZM,ZO,a9 J,ZZ,ZF]);rw[ZMod.val_add,Xf,<-hm,ZD]
        rw[hp];calc J^a.val*u2^b.val*J=J^a.val*(u2^b.val*J):=by group
         _=J^a.val*(J*u2^b.val):=by rw[a0 (u2^b.val) J]
         _=_:=by group
       rw[hl,hr] at h1;have:=(d7 (a+b) b (a+1) b h1).1;exact add_left_cancel this
     . have hne:E g.1 J≠J:=λheq=>a3 (mul_left_cancel (a:=J) (by rw[<-ZC,<-o0,heq,ZG]))
       simp only[hne,↓reduceIte]
       have hr:E g.1 (E V u2)=J^(a+2).val*u2^b.val:=by
        rw[b8,Zw,hab,o0]
        have hp:J^(a+2).val=J^a.val*J^2:=by
         have hm (n:ℕ):J^n=J^(n % 3):=(by have hd:=Qb n 3;conv_lhs=>rw[<-hd,ZM,ZO,a9 J,ZZ,ZF]);rw[ZMod.val_add,Xu,<-hm,ZM]
        rw[hp];calc J^a.val*u2^b.val*J^2=J^a.val*(u2^b.val*J^2):=by group
         _=J^a.val*(J^2*u2^b.val):=by rw[a0 (u2^b.val) (J^2)]
         _=_:=by group
       rw[hl,hr] at h1;have:=(d7 (a+b) b (a+2) b h1).1;exact add_left_cancel this
    have m5:decide (E g1.1 J=J)=decide (E g2.1 J=J):=Zv Prod.fst he;have hf2:Classical.choose (W (E g1.1 u2))=Classical.choose (W (E g2.1 u2)):=Zv Prod.snd he
    have f0:E g1.1 J=E g2.1 J:=by
     rcases e8 g1 with h1|h1<;>rcases e8 g2 with h2|h2
     . exact h1.trans h2.symm
     . exfalso;have hne2:E g2.1 J≠J:=λh=>a3 (mul_left_cancel (a:=J) (by rw[<-ZC,<-h2,h,ZG]))
       simp[h1,hne2] at m5
     . exfalso;have g5:E g1.1 J≠J:=λh=>a3 (mul_left_cancel (a:=J) (by rw[<-ZC,<-h1,h,ZG]))
       simp[g5,h2] at m5
     . exact h1.trans h2.symm
    have j6:E g1.1 u2=E g2.1 u2:=by
     have m6:=Qj (Qj (W (E g1.1 u2)));have m7:=Qj (Qj (W (E g2.1 u2)));have hb1:=e9 g1;have hb2:=e9 g2;dsimp only at hb1 hb2;rw[m6,m7];congr 1
     . rw[hf2]
     . rw[hb1,hb2,f0]
    apply YR;apply b0;ext u
    let e6:Qo U :=
     { carrier:={w|E g1.1 w=E g2.1 w}
       one_mem':=by simp
       mul_mem':=λ{a b} ha hb=>by change E g1.1 (a*b)=E g2.1 (a*b);rw[Zw,Zw,ha,hb]
       inv_mem':=λ{a} ha=>by change E g1.1 a⁻¹=E g2.1 a⁻¹;rw[Zx,Zx,ha] }
    have hle:Subgroup.zpowers J⊔Subgroup.zpowers u2≤e6:=sup_le
     (Za.mpr f0) (Za.mpr j6)
    rw[hgen] at hle;exact hle (YX u)
   have hle:=Z6 f hf;rw[Nat.card_eq_fintype_card (α:=Bool × ZMod 3)] at hle;exact hle.trans (by decide)
  have f1:∀e1:L,e1≠1->e1^2=1 →
   Qs e1 (V*e1*V⁻¹) →
   e1*(V*e1*V⁻¹)*(V^2*e1*(V^2)⁻¹)=1->False:=λe1 h1 h2 h3 h4 =>
   Yd a0 a9 hU9 (y0:=E V) (e1:=E e1)
    (by rw[<-Zz,<-d3,Zu,Zy])
    (λhe=>h1 (b0 (he.trans (Zy E).symm)))
    (by rw[<-Zz,h2,Zy])
    (by rw[<-Zx,<-Zw,<-Zw];exact h3.map E)
    (by
     have:=Zv E h4
     simpa[Zw,Zx,Zz,Zy] using this)
  let Y:=X1 L 2;haveI:Y.Normal:=X5 2;have l4:IsPGroup 2 Y:=X7 2;have j7:Subgroup.centralizer (Y:Set L)≤Y:=XI b4 l1
  have m8:Y≠⊥:=λhb=>by
   have htop:Subgroup.centralizer (Y:Set L)=⊤:=(by rw[hb];simp);have hle:=j7;rw[htop,hb] at hle;have hy1:V=1:=hle (YX V);rw[hy1,orderOf_one] at d3;omega
  let a4:Qo L :=
   { carrier:={g|g∈Y/\(∀m∈Y,m*g=g*m)/\g^2=1}
     one_mem':=⟨Y.one_mem,λ_ _=>by simp,ZZ 2⟩
     mul_mem':=λ{a b} ha hb=>⟨Y.mul_mem ha.1 hb.1,
      λm hm=>by rw[<-ZA,ha.2.1 m hm,ZA,hb.2.1 m hm,<-ZA],
      by rw[(show Qs a b from hb.2.1 a ha.1).mul_pow,ha.2.2,hb.2.2,ZF]⟩
     inv_mem':=λ{a} ha=>⟨Y.inv_mem ha.1,λm hm=>by
      calc m*a⁻¹=a⁻¹*(a*m)*a⁻¹:=by group
       _=a⁻¹*(m*a)*a⁻¹:=by rw[ha.2.1 m hm]
       _=a⁻¹*m:=by group,
      by rw[Q6,ha.2.2,inv_one]⟩ }
  have j8:a4.Normal:=⟨λa ha g=>⟨‹Y.Normal›.conj_mem a ha.1 g,
   λm hm=>by
    have hm':g⁻¹*m*g∈Y:=(by have h:=‹Y.Normal›.conj_mem m hm g⁻¹;rwa[ZL] at h);have h1:=ha.2.1 (g⁻¹*m*g) hm'
    calc m*(g*a*g⁻¹)=g*((g⁻¹*m*g)*a)*g⁻¹:=by group
     _=g*(a*(g⁻¹*m*g))*g⁻¹:=by rw[h1]
     _=g*a*g⁻¹*m:=by group,
   by rw[conj_pow,ha.2.2,ZG,ZH]⟩⟩
  have k7:a4≠⊥:=by
   haveI:Qr Y:=Y.nontrivial_iff_ne_bot.mpr m8;have o3:=l4.center_nontrivial
   have o4:2∣Nat.card (Subgroup.center Y) :=
    (l4.to_subgroup (Subgroup.center Y)).card_eq_or_dvd.resolve_left
     (λh1=>(ZY.mpr (Zm.mp h1).1) o3)
   obtain⟨w,hw⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center Y) 2 o4;intro hb
   have m9:w.1.1∈a4:=⟨w.1.2,λm hm=>Zv Subtype.val (YU.mp w.2 ⟨m,hm⟩),
    by have h0:(w^2).1.1=1:=Zv (λu:Subgroup.center Y=>u.1.1) (hw▸Zu w)
       simpa[Zq] using h0⟩
   rw[hb] at m9;have:w=1:=YR (YR m9);rw[this,orderOf_one] at hw;omega
  have f7:a4≤Subgroup.centralizer ({V}:Set L):=λw hw=>by
   by_contra hnot;have hne:V*w*V⁻¹≠w:=λh=>hnot (YV.mpr (Zs.mp h).symm);let w1:=V*w*V⁻¹;let w2:=V^2*w*(V^2)⁻¹;have d9:w1∈a4:=j8.conj_mem w hw V;have n0:w2∈a4:=j8.conj_mem w hw (V^2);let e1:=w*w1
   have j9:e1≠1:=λh0=>hne (by
    have hinv:V*w*V⁻¹=w⁻¹:=ZU h0
    rw[hinv];exact ZT (by simpa[ZC] using hw.2.2))
   have k0:e1^2=1:=(by dsimp[e1];rw[(show Qs w w1 from d9.2.1 w hw.1).mul_pow,hw.2.2,d9.2.2,ZF]);have o5:V^3=1:=d3▸Zu V;have n1:V*e1*V⁻¹=w1*w2:=by dsimp[e1,w1,w2];rw[ZC];group
   have l5:V^2*e1*(V^2)⁻¹=w2*w:=by
    dsimp[e1,w1,w2];have h3:V^2*(V*w*V⁻¹)*(V^2)⁻¹=V^3*w*(V^3)⁻¹:=by rw[show V^3=V^2*V by rw[ZD]];group
    calc V^2*(w*(V*w*V⁻¹))*(V^2)⁻¹=(V^2*w*(V^2)⁻¹)*(V^2*(V*w*V⁻¹)*(V^2)⁻¹):=by group
     _=(V^2*w*(V^2)⁻¹)*(V^3*w*(V^3)⁻¹):=by rw[h3]
     _=(V^2*w*(V^2)⁻¹)*w:=by rw[o5];group
   have f8:Qs e1 (V*e1*V⁻¹) :=
    (j8.conj_mem e1 (a4.mul_mem hw d9) V).2.1 e1 (a4.mul_mem hw d9).1
   have f9:e1*(V*e1*V⁻¹)*(V^2*e1*(V^2)⁻¹)=1:=by
    rw[n1,l5];dsimp[e1]
    calc (w*w1)*(w1*w2)*(w2*w)=w*(w1*w1)*(w2*w2)*w:=by group
     _=w*1*1*w:=by rw[<-ZC,d9.2.2,<-ZC,n0.2.2]
     _=w^2:=by rw[ZG,ZG,ZC]
     _=1:=hw.2.2
   exact f1 e1 j9 k0 f8 f9
  have n2:3∣Nat.card (Subgroup.centralizer ({V}:Set L)):=by
   have hd:=Zg (Za.mpr
    (show V∈Subgroup.centralizer ({V}:Set L) from YV.mpr rfl))
   rwa[Z4,d3] at hd
  have o6:IsPGroup 2 a4:=l4.of_injective (Subgroup.inclusion (λ_ h=>h.1)) (Subgroup.inclusion_injective _);obtain⟨kw,n7⟩:=o6.exists_card_eq;have l6:Qu (Nat.card a4) 3:=by rw[n7];exact(by decide:Qu 2 3).pow_left kw
  have l7:Nat.card a4*3∣Nat.card (Subgroup.centralizer ({V}:Set L)) :=
   l6.mul_dvd_of_dvd_of_dvd (Zg f7) n2
  have f4:1<Nat.card a4:=a4.one_lt_card_iff_ne_bot.mpr k7
  have c2:Nat.card a4=2:=by
   have hle:=(Qa Zl l7).trans c1;rw[n7] at f4 hle ⊢
   cases kw with
   | zero=>simp at f4
   | succ k' =>
    cases k' with
    | zero=>rfl
    | succ k'' =>
     have:4≤2^(k''+2):=le_trans (by decide:4≤2^2) (Nat.pow_le_pow_right (by decide:0<2) (by omega));omega
  have n3:Nat.card (Subgroup.centralizer ({V}:Set L))=6:=(by rw[c2] at l7;exact Qf c1 (Qa Zl l7));haveI:Qr a4:=a4.nontrivial_iff_ne_bot.mpr k7;obtain⟨tW,n8⟩:=exists_ne (1:a4);have c9:tW.1≠1:=λh=>n8 (YR h)
  have n4:orderOf tW.1=2 :=
   ((Q7 Z3).mp (Zr tW.2.2.2)).resolve_left
    (λh=>c9 (Zt.mp h))
  have l8:tW.1∈Subgroup.center L:=YU.mpr λg=>by
   have hmem:g*tW.1*g⁻¹∈a4:=j8.conj_mem tW.1 tW.2 g
   have g5:g*tW.1*g⁻¹≠1:=λh0=>c9 (by
    calc tW.1=g⁻¹*(g*tW.1*g⁻¹)*g:=by group
     _=1:=by rw[h0];group)
   exact Zs.mp ((eq_one_or_eq_of_mem_of_card_eq_two c2 tW.2 c9 hmem).resolve_left g5)
  exact XC m0 n4 d3 l8 m1 o1 h5K
   (λp hp hpd=>by rcases b4 p hp hpd with rfl|rfl;exact Ql rfl;exact Qn (Ql rfl))
   (n3▸dvd_rfl) f1
 have n5:Nat.card U=27:=by
  obtain⟨r,hr⟩:=(e4.to_quotient Φ).exists_card_eq;change Nat.card U=3^r at hr;rw[hr] at g6 k2 j0 j1 ⊢
  have hrlt:r<4:=by
   by_contra! h4
   have:81≤3^r:=le_trans (by decide:81≤3^4) (Nat.pow_le_pow_right (by decide:0<3) h4);omega
  interval_cases r<;>omega
 exact n5
lemma Yu {W:Type*}[Group W][Qq W][Group.IsSolvable W](a4:∀p:ℕ,p.Prime->p∣Nat.card W->p=2\/p=3)(f9:Subgroup.centralizer ((X1 W 3:Qo W):Set W)≤X1 W 3)(x1:W)(j7:orderOf x1=9)(j4:Nat.card (Subgroup.centralizer ({x1}:Set W))≤9)(c0:x1∉X1 W 3)(d0:haveI:Fact (Qt 3):=⟨Z2⟩;haveI:(X1 W 3).Normal:=X5 3;haveI:(X0 (X1 W 3) 3).Normal:=X9 _ 3;Nat.card ((X1 W 3)⧸X0 (X1 W 3) 3)=27):haveI:Fact (Qt 2):=⟨Z3⟩
 haveI:Fact (Qt 3):=⟨Z2⟩;haveI:(X1 W 3).Normal:=X5 3;let Pbar:=X1 W 3;haveI:(X0 Pbar 3).Normal:=X9 Pbar 3;let U:=Pbar⧸X0 Pbar 3;let Kbar:=W⧸Pbar;let yH:Kbar:=QuotientGroup.mk' Pbar x1;let actU:=Xl Pbar
 ∃(actK:Kbar→*Qp U) (invU:Qp U) (r0 r1 r2:Kbar),
  (∀h:W,actK (QuotientGroup.mk' Pbar h)=actU h) ∧
  Function.Injective actK ∧
  (∀u:U,invU u=u⁻¹) ∧
  (∀m∈X1 Kbar 2,m*yH=yH*m->m=1\/actK m=invU) ∧
  r0∈X1 Kbar 2/\r1∈X1 Kbar 2/\r2∈X1 Kbar 2 ∧
  r0≠1/\r0^2=1/\r1^2=1/\r2^2=1 ∧
  r1=yH*r0*yH⁻¹/\r2=yH^2*r0*(yH^2)⁻¹ ∧
  r0*r1=r1*r0/\r0*r1*r2=1 ∧
  (∀m∈X1 Kbar 2,m*r0*m⁻¹=r0\/actK (m*r0*m⁻¹)=actK r0*invU):=by
 classical
 haveI:Fact (Qt 2):=⟨Z3⟩;haveI:Fact (Qt 3):=⟨Z2⟩;let Pbar:=X1 W 3;haveI:Pbar.Normal:=X5 3;let Φ:=X0 Pbar 3;haveI:Φ.Normal:=X9 Pbar 3;let U:=Pbar⧸Φ;have a9:∀a b:U,a*b=b*a:=Xi 3;have g0:∀u:U,u^3=1:=Xa 3;let actU:=Xl Pbar
 obtain⟨b7,_,j2,_,_,g3',b2'⟩ :=
  XS a4 f9 x1 j7 j4 c0
 let T:U→*U :=
  { toFun:=λu=>actU x1 u*u⁻¹
    map_one':=by simp
    map_mul':=λa b=>by rw[Zw,Q5,a9 b⁻¹ a⁻¹];calc actU x1 a*actU x1 b*(a⁻¹*b⁻¹)=actU x1 a*(actU x1 b*a⁻¹)*b⁻¹:=by group
     _=actU x1 a*(a⁻¹*actU x1 b)*b⁻¹:=by rw[a9 (actU x1 b) a⁻¹]
     _=actU x1 a*a⁻¹*(actU x1 b*b⁻¹):=by group }
 have g3:∀u:U,T (T (T u))=1:=g3';have b2:Nat.card T.ker≤3:=b2';let Kbar:=W⧸Pbar;let qP:=QuotientGroup.mk' Pbar;haveI:Qq Kbar:=Fintype.ofFinite Kbar;have j5:X1 Kbar 3=⊥:=Xm 3
 have d6:∀p:ℕ,p.Prime->p∣Nat.card Kbar->p=2\/p=3:=λp hp hpd =>
  a4 p hp (hpd.trans Pbar.card_quotient_dvd_card)
 let actK:Kbar→*Qp U:=QuotientGroup.lift Pbar actU (λp hp=>Z7.mp (b7.symm▸hp))
 have Y:Function.Injective actK:=by rw[injective_iff_map_eq_one];intro y hy;obtain⟨h,rfl⟩:=YQ Pbar y;exact(YP h).mpr (by change h∈X1 W 3;rw[<-b7];exact Z7.mp hy)
 let yH:Kbar:=qP x1
 have d9:orderOf yH=3:=by
  have h3:yH^3=1:=(YP (x1^3)).mpr j2
  exact((Q7 Z2).mp (Zr h3)).resolve_left
   (λh1=>c0 ((YP x1).mp (Zt.mp h1)))
 let J:=X1 Kbar 2;haveI:J.Normal:=X5 2;have j6:IsPGroup 2 J:=X7 2;have d1:Subgroup.centralizer (J:Set Kbar)≤J:=XI d6 j5
 have hMne:J≠⊥:=λhb=>by
  have htop:Subgroup.centralizer (J:Set Kbar)=⊤:=(by rw[hb];simp);have hle:=d1;rw[htop,hb] at hle;have hy1:yH=1:=hle (YX yH);rw[hy1,orderOf_one] at d9;omega
 have d7:∃invU:Qp U,∀u:U,invU u=u⁻¹ :=
  ⟨{ toFun:=λu=>u⁻¹,invFun:=λu=>u⁻¹,left_inv:=ZL,right_inv:=ZL,map_mul':=λa b=>by rw[Q5,a9 b⁻¹ a⁻¹] },λ_=>rfl⟩
 obtain⟨invU,V⟩:=d7
 have b6:∀m∈J,m*yH=yH*m->m=1\/actK m=invU:=λm hm hmy=>by
  by_cases hm1:m=1
  . exact Ql hm1
  . right
    have a5 (w:Kbar) (hw1:w≠1) (hw_sq:w^2=1) (hw_comm:w*yH=yH*w):actK w=invU:=by
     have hw2:(actK w)^2=1:=by rw[<-Zz,hw_sq,Zy]
     let a6:Qo U :=
      { carrier:={u|actK w u=u}
        one_mem':=Zy _
        mul_mem':=λ{a b} ha hb=>by change actK w (a*b)=a*b;rw[Zw,ha,hb]
        inv_mem':=λ{a} ha=>by change actK w a⁻¹=a⁻¹;rw[Zx,ha] }
     let a2:Qo U :=
      { carrier:={u|actK w u=u⁻¹}
        one_mem':=by simp
        mul_mem':=λ{a b} ha hb=>by change actK w (a*b)=(a*b)⁻¹;rw[Zw,ha,hb,Q5,a9 b⁻¹ a⁻¹]
        inv_mem':=λ{a} ha=>by change actK w a⁻¹=(a⁻¹)⁻¹;rw[Zx,ha] }
     have a0:Nat.card T.ker=3:=by
      have e0:Nat.card U≤(Nat.card T.ker)^3:=by
       let T1:T.range→*T.range :=
        { toFun:=λy=>⟨T y.1,⟨y.1,rfl⟩⟩,map_one':=YR (Zy T),map_mul':=λa b=>YR (Zw T a.1 b.1) }
       have e4:Nat.card T1.ker≤Nat.card T.ker :=
        Z6 (λu:T1.ker=>(⟨u.1.1,Zv Subtype.val (Z7.mp u.2)⟩:T.ker))
         (λa b h=>YR (YR (Zv (λz:T.ker=>z.1) h)))
       have c4:Nat.card T1.range≤Nat.card T.ker :=
        Z6 (λy:T1.range=>(⟨y.1.1,by obtain⟨⟨z,u,hu⟩,hy⟩:=y.2;change T y.1.1=1;rw[<-Zv Subtype.val hy];change T (T z)=1;rw[<-hu];exact g3 u⟩:T.ker))
         (λa b h=>YR (YR (Zv (λz:T.ker=>z.1) h)))
       have h1:=T.ker.card_mul_index;rw[Zk] at h1;have h2:=T1.ker.card_mul_index;rw[Zk] at h2
       calc Nat.card U=Nat.card T.ker*Nat.card T.range:=h1.symm
        _=Nat.card T.ker*(Nat.card T1.ker*Nat.card T1.range):=by rw[<-h2]
        _≤Nat.card T.ker*(Nat.card T.ker*Nat.card T.ker):=Nat.mul_le_mul_left _ (Nat.mul_le_mul e4 c4)
        _=(Nat.card T.ker)^3:=by rw[ZD,ZC];ring
      rw[d0] at e0;have hge3:3≤Nat.card T.ker:=(by by_contra! hlt;interval_cases (Nat.card T.ker)<;>simp at e0);omega
     have b3:∀S:Qo U,(∀u∈S,actK yH u∈S)->S≠⊥->S⊓T.ker≠⊥:=λS hSy hSne hbot=>by
      haveI:Qr S:=S.nontrivial_iff_ne_bot.mpr hSne;obtain⟨u,k9⟩:=exists_ne (1:S);have e6:∀z∈S,T z∈S:=λz hz=>S.mul_mem (hSy z hz) (S.inv_mem hz);have k6:T u.1≠1:=λh=>k9 (Subtype.ext (by have hmem:u.1∈S⊓T.ker:=⟨u.2,h⟩;rwa[hbot] at hmem));have j8:T (T u.1)≠1:=λh=>k6 (by have hmem:T u.1∈S⊓T.ker:=⟨e6 u.1 u.2,h⟩;rwa[hbot] at hmem);have hmem:T (T u.1)∈S⊓T.ker:=⟨e6 _ (e6 u.1 u.2),g3 u.1⟩;rw[hbot] at hmem;exact j8 hmem
     have g4:a6⊓a2=⊥:=eq_bot_iff.mpr λu ⟨h1,h2⟩=>by
      have heq:u=u⁻¹:=h1.symm.trans h2;have hsq:u^2=1:=(by rw[ZC];conv_rhs=>rw[<-ZH u];rw[<-heq]);exact Zt.mp (Q9.mp (Qe (Zr hsq) (Zr (g0 u))))
     have e7:a6=⊥:=by
      by_contra hUp_ne
      have g5:a2≠⊥:=λhbot=>hw1 (Y (by
       rw[Zy];ext u;have h1:u*(actK w u)⁻¹∈a2:=by change actK w (u*(actK w u)⁻¹)=(u*(actK w u)⁻¹)⁻¹;rw[Zw,Zx,<-YS,<-ZC,hw2,YT,Q5,ZL]
       rw[hbot] at h1;exact(ZW.mp h1).symm))
      have h1:=b3 a6 (λu hu=>by change actK w (actK yH u)=actK yH u;rw[<-YS,<-Zw,hw_comm,Zw,YS,hu]) hUp_ne;have h2:=b3 a2 (λu hu=>by change actK w (actK yH u)=(actK yH u)⁻¹;rw[<-YS,<-Zw,hw_comm,Zw,YS,hu,Zx]) g5
      have j9:a6⊓T.ker=T.ker:=by
       have hd:=Zg (inf_le_right:a6⊓T.ker≤T.ker);rw[a0] at hd;rcases(Q7 Z2).mp hd with h|h
       . exact(h1 (Zh _ h)).elim
       . exact YZ inf_le_right (by rw[h,a0])
      have k0:a2⊓T.ker=T.ker:=by
       have hd:=Zg (inf_le_right:a2⊓T.ker≤T.ker);rw[a0] at hd;rcases(Q7 Z2).mp hd with h|h
       . exact(h2 (Zh _ h)).elim
       . exact YZ inf_le_right (by rw[h,a0])
      have e8:T.ker≤a6⊓a2:=λu hu=>⟨(j9.symm▸hu).1,(k0.symm▸hu).1⟩;rw[g4] at e8;have:Nat.card T.ker=1:=(by rw[Qf e8 bot_le,Subgroup.card_bot]);omega
     ext u;rw[V];have h1:u*actK w u∈a6:=(by change actK w (u*actK w u)=u*actK w u;rw[Zw,<-YS,<-ZC,hw2,YT,a9]);rw[e7] at h1;exact ZU h1
    have g6:m^2=1:=by
     obtain⟨k,hk⟩:=(j6.to_subgroup (Subgroup.zpowers (⟨m,hm⟩:J))).exists_card_eq;have b1:orderOf m=2^k:=by rw[Z4,Ze] at hk;exact hk
     have hk_pos:0<k:=by
      by_contra h0;have k7:k=0:=(by omega);rw[k7,Q1] at b1;exact hm1 (Zt.mp b1)
     let w:Kbar:=m^(2^(k-1))
     have c1:orderOf w=2:=by
      dsimp[w];have hd:2^(k-1)∣orderOf m:=b1▸pow_dvd_pow 2 (Nat.sub_le k 1)
      rw[orderOf_pow_of_dvd (pow_ne_zero _ (by decide)) hd,b1,
       Nat.pow_div (Nat.sub_le k 1) (by decide:0<2),show k-(k-1)=1 by omega,ZN]
     have hw_comm:w*yH=yH*w:=(show Qs m yH from hmy).pow_left _;have g7:actK w=invU:=a5 w (λh1=>by rw[h1,orderOf_one] at c1;omega) (c1▸Zu w) hw_comm
     have hk1:k=1:=by
      by_contra hne;have hge2:2≤k:=(by omega);let m4:=m^(2^(k-2));have g8:m4^2=w:=by dsimp[m4,w];rw[<-ZO,<-ZD,show k-2+1=k-1 by omega]
      exact XN g0 d0 (actK m4) λu=>by
       rw[<-YS,<-ZC,<-Zz,g8,g7,V]
     rw[hk1,ZN] at b1;exact b1▸Zu m
    exact a5 m hm1 g6 hmy
 let Z0:Qo J :=
  { carrier:={m|m.1=1\/actK m.1=invU}
    one_mem':=Ql rfl
    mul_mem':=by
     rintro a b (ha|ha) (hb|hb)
     . left;change a.1*b.1=1;rw[ha,hb,ZG]
     . right;change actK (a.1*b.1)=invU;rw[ha,ZF,hb]
     . right;change actK (a.1*b.1)=invU;rw[hb,ZG,ha]
     . left;change a.1*b.1=1;apply Y;rw[Zw,Zy,ha,hb];ext u;rw[YS,V,V,ZL];rfl
    inv_mem':=by
     rintro a (ha|ha)
     . left;change a.1⁻¹=1;rw[ha,inv_one]
     . right;change actK a.1⁻¹=invU;rw[Zx,ha]
       have hsq:invU*invU=1:=by ext w;rw[YS,V,V,ZL];rfl
       exact(ZV hsq).symm }
 haveI:Z0.Normal:=⟨λm hm g=>by
  rcases hm with h1|hinv
  . left;change g.1*m.1*g.1⁻¹=1;rw[h1];group
  . right;change actK (g.1*m.1*g.1⁻¹)=invU
    rw[Zw,Zw,Zx,hinv];ext u;rw[YS,YS,V,Zx,MulAut.apply_inv_self,V]⟩
 have c2:Z0≠⊤:=λhtop=>by
  have e9:yH∈J:=d1 (Z9.mpr λm hm=>by
   rcases(htop.symm▸YX (⟨m,hm⟩:J):(⟨m,hm⟩:J)∈Z0) with h1|hinv
   . change m=1 at h1;rw[h1,ZF,ZG]
   . apply Y;rw[Zw,Zw,hinv];ext u;simp only[YS,V,Zx])
  have hd:=ZX (⟨yH,e9⟩:J);rw[Ze,d9] at hd;obtain⟨r,hr⟩:=j6.exists_card_eq;rw[hr] at hd;have hcop:Qu 3 (2^r):=(by decide:Qu 3 2).pow_right r;exact(by decide:¬3∣1) (hcop▸Qe dvd_rfl hd)
 let Qm:=J⧸Z0
 haveI:Qr Qm:=by by_contra hsub;rw[ZY] at hsub;apply c2;rw[eq_top_iff];intro m _;exact(YP m).mp (Subsingleton.elim _ _)
 have j3:IsPGroup 2 Qm:=j6.to_quotient Z0;have k1:=j3.center_nontrivial
 have k8:2∣Nat.card (Subgroup.center Qm) :=
  (j3.to_subgroup (Subgroup.center Qm)).card_eq_or_dvd.resolve_left
   (λh1=>(ZY.mpr (Zm.mp h1).1) k1)
 obtain⟨d5,f7⟩:=exists_prime_orderOf_dvd_card' (G:=Subgroup.center Qm) 2 k8;obtain⟨b0,f8⟩:=YQ Z0 d5.1
 have c5:b0∉Z0:=λhZ=>by
  have h1:d5=1:=YR (f8▸(YP b0).mpr hZ);rw[h1,orderOf_one] at f7;omega
 have b5:b0.1^2=1:=by
  have hmem:b0^2∈Z0:=(YP (b0^2)).mp (by
   change(QuotientGroup.mk' Z0 b0)^2=1;rw[f8];have h0:=Zv (λu:Subgroup.center Qm=>u.1) (f7▸Zu d5)
   simpa[Zq] using h0)
  rcases hmem with h1|hinv
  . exact h1
  . exfalso;exact XN g0 d0 (actK b0.1) λu=>by
     rw[<-YS,<-ZC,<-Zz];change actK (b0^2).1 u=u⁻¹;rw[hinv,V]
 let t0:Kbar:=b0.1;let X:Kbar:=yH*t0*yH⁻¹;let t2:Kbar:=yH^2*t0*(yH^2)⁻¹;have b8:t0∈J:=b0.2;have c6:X∈J:=‹J.Normal›.conj_mem t0 b8 yH;have f0:t2∈J:=‹J.Normal›.conj_mem t0 b8 (yH^2);have g9:X^2=1:=by dsimp[X];rw[conj_pow,b5,ZG,ZH]
 have ht2_sq:t2^2=1:=by dsimp[t2];rw[conj_pow,b5,ZG,ZH]
 have b4:∀m∈J,m*t0*m⁻¹=t0\/m*t0*m⁻¹=(m*t0*m⁻¹*t0⁻¹)*t0/\actK (m*t0*m⁻¹*t0⁻¹)=invU:=λm hm=>by
  have d8:(⟨m,hm⟩:J)*b0*(⟨m,hm⟩:J)⁻¹*b0⁻¹∈Z0:=(YP _).mp (by
   change QuotientGroup.mk' Z0 ((⟨m,hm⟩:J)*b0*(⟨m,hm⟩:J)⁻¹*b0⁻¹)=1;simp only[Zw,Zx,f8]
   rw[YU.mp d5.2 (QuotientGroup.mk' Z0 ⟨m,hm⟩)];group)
  rcases d8 with h1|hinv
  . left;exact ZW.mp h1
  . right;exact⟨by group,hinv⟩
 have a7:t0*X=X*t0:=by
  rcases b4 X c6 with h1|⟨_,hinv⟩
  . exact(Zs.mp h1).symm
  . exfalso;apply XN g0 d0 (actK (X*t0))
    intro u;have hsq:(X*t0)^2=X*t0*X⁻¹*t0⁻¹:=(by have k2:X⁻¹=X:=ZS (by simpa[ZC] using g9);have k3:t0⁻¹=t0:=ZS (by simpa[ZC] using b5);rw[ZC,k2,k3];group);rw[<-YS,<-ZC,<-Zz,hsq,hinv,V]
 have k4:yH^3=1:=d9▸Zu yH
 have c7:X*t2=t2*X:=by
  have h1:=Zv (λg=>yH*g*yH⁻¹) a7;have ha:yH*(t0*X)*yH⁻¹=X*t2:=(by dsimp[X,t2];rw[ZC];group);have hb:yH*(X*t0)*yH⁻¹=t2*X:=(by dsimp[X,t2];rw[ZC];group);rwa[ha,hb] at h1
 have c8:t2*t0=t0*t2:=by
  have h1:=Zv (λg=>yH*g*yH⁻¹) c7;have d2:yH*t2*yH⁻¹=t0:=by dsimp[t2];rw[show yH*(yH^2*t0*(yH^2)⁻¹)*yH⁻¹=yH^3*t0*(yH^3)⁻¹ by rw[ZE];group,k4];group
  have ha:yH*(X*t2)*yH⁻¹=t2*t0:=by
   calc yH*(X*t2)*yH⁻¹=(yH*X*yH⁻¹)*(yH*t2*yH⁻¹):=by group
    _=t2*t0:=by rw[d2];dsimp[X,t2];rw[ZC];group
  have hb:yH*(t2*X)*yH⁻¹=t0*t2:=by
   calc yH*(t2*X)*yH⁻¹=(yH*t2*yH⁻¹)*(yH*X*yH⁻¹):=by group
    _=t0*t2:=by rw[d2];dsimp[X,t2];rw[ZC];group
  rwa[ha,hb] at h1
 have f1:(t0*X*t2)*yH=yH*(t0*X*t2):=by
  have d2:yH*t2*yH⁻¹=t0:=by dsimp[t2];rw[show yH*(yH^2*t0*(yH^2)⁻¹)*yH⁻¹=yH^3*t0*(yH^3)⁻¹ by rw[ZE];group,k4];group
  have hconj:yH*(t0*X*t2)*yH⁻¹=t0*X*t2:=by
   calc yH*(t0*X*t2)*yH⁻¹=(yH*t0*yH⁻¹)*(yH*X*yH⁻¹)*(yH*t2*yH⁻¹):=by group
    _=X*t2*t0:=by rw[d2];dsimp[X,t2];rw[ZC];group
    _=t0*X*t2:=by rw[ZA X,c8,<-ZA,<-a7,ZA]
  exact(Zs.mp hconj).symm
 let E:=t0*X*t2;have a3:E∈J:=J.mul_mem (J.mul_mem b8 c6) f0;have a1:E=1\/actK E=invU:=b6 E a3 f1
 have L:∀g:Kbar,g*E=E*g:=λg=>by
  rcases a1 with h1|hinv
  . rw[h1,ZG,ZF]
  . apply Y;rw[Zw actK g E,Zw actK E g,hinv];ext u;rw[YS,YS,V,V,Zx]
 have a8:E^2=1:=by
  rcases a1 with h1|hinv
  . rw[h1,ZZ]
  . apply Y;rw[Zz,Zy,hinv];ext u;rw[ZC,YS,V,V,ZL];rfl
 let r0:=t0*E;let r1:=X*E;let r2:=t2*E
 have f4:r0≠1:=λh=>c5 (by
  have k5:t0=E:=(by have h1:t0=E⁻¹:=ZV h;rw[h1];exact ZT (by simpa[ZC] using a8));rcases a1 with h1|hinv
  . left;exact k5.trans h1
  . right;change actK t0=invU;rw[k5,hinv])
 have b9:r0^2=1:=by dsimp[r0];rw[(show Qs t0 E from L t0).mul_pow,b5,a8,ZF]
 have d3:r1=yH*r0*yH⁻¹:=by
  dsimp[r0,r1,X];calc yH*t0*yH⁻¹*E=yH*t0*(E*yH⁻¹):=by rw[<-L yH⁻¹];group
   _=yH*(t0*E)*yH⁻¹:=by group
 have d4:r2=yH^2*r0*(yH^2)⁻¹:=by
  dsimp[r0,r2,t2];calc yH^2*t0*(yH^2)⁻¹*E=yH^2*t0*(E*(yH^2)⁻¹):=by rw[<-L (yH^2)⁻¹];group
   _=yH^2*(t0*E)*(yH^2)⁻¹:=by group
 have j0:r1^2=1:=by rw[d3,conj_pow,b9,ZG,ZH]
 have j1:r2^2=1:=by rw[d4,conj_pow,b9,ZG,ZH]
 have c9:r0*r1=r1*r0:=by
  dsimp[r0,r1]
  calc t0*E*(X*E)=t0*(E*X)*E:=by group
   _=t0*(X*E)*E:=by rw[<-L X]
   _=(t0*X)*E*E:=by group
   _=(X*t0)*E*E:=by rw[a7]
   _=X*(t0*E)*E:=by group
   _=X*(E*t0)*E:=by rw[L t0]
   _=X*E*(t0*E):=by group
 have f6:r0*r1*r2=1:=by
  dsimp[r0,r1,r2]
  have h1:t0*E*(X*E)*(t2*E)=(t0*X*t2)*E^2*E:=by
   calc t0*E*(X*E)*(t2*E)=t0*(E*X)*(E*t2)*E:=by group
    _=t0*(X*E)*(t2*E)*E:=by rw[<-L X,<-L t2]
    _=t0*X*(E*t2)*E*E:=by group
    _=t0*X*(t2*E)*E*E:=by rw[<-L t2]
    _=(t0*X*t2)*E^2*E:=by rw[ZC];group
  rw[h1,a8,ZG];change E*E=1;rwa[<-ZC]
 have c3:∀m∈J,m*r0*m⁻¹=r0\/actK (m*r0*m⁻¹)=actK r0*invU:=λm hm=>by
  rcases b4 m hm with h1|⟨h2,hinv⟩
  . left;dsimp[r0]
    rw[show m*(t0*E)*m⁻¹=(m*t0*m⁻¹)*(m*E*m⁻¹) by group,h1,L m];group
  . right
    have h3:m*r0*m⁻¹=(m*t0*m⁻¹*t0⁻¹)*r0:=by
     dsimp[r0]
     calc m*(t0*E)*m⁻¹=(m*t0*m⁻¹)*(m*E*m⁻¹):=by group
      _=(m*t0*m⁻¹*t0⁻¹)*t0*E:=by rw[h2,L m];group
      _=(m*t0*m⁻¹*t0⁻¹)*(t0*E):=by group
    rw[h3,Zw,hinv];ext u;rw[YS,YS,V,V,Zx]
 exact⟨actK,invU,r0,r1,r2,λ_=>rfl,Y,V,b6,
  J.mul_mem b8 a3,J.mul_mem c6 a3,J.mul_mem f0 a3,
  f4,b9,j0,j1,d3,d4,c9,f6,c3⟩
lemma Yy {U:Type*}[Group U][Finite U](J:∀a b:U,a*b=b*a)(d0:∀w:U,w^3=1)(e6:Nat.card U=27)(E e1 e2 X:Qp U)(d6:E≠1)(d7:E^2=1)(d8:e1^2=1)(d9:e2^2=1)(c6:E*e1=e1*E)(a6:e2=E*e1)(f0:X^3=1)(a0:X*E=e1*X)(a3:X*e1=e2*X)(a4:X*e2=E*X):∃u:Fin 3->U,(∀a:Fin 3->ZMod 3,u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val=1->a=0)/\(X (u 0)=u 1/\X (u 1)=u 2/\X (u 2)=u 0)/\(E (u 0)=u 0/\E (u 1)=(u 1)⁻¹/\E (u 2)=(u 2)⁻¹)/\(e1 (u 0)=(u 0)⁻¹/\e1 (u 1)=u 1/\e1 (u 2)=(u 2)⁻¹)/\(e2 (u 0)=(u 0)⁻¹/\e2 (u 1)=(u 1)⁻¹/\e2 (u 2)=u 2):=by
 classical
 haveI:Fact (Qt 3):=⟨Z2⟩;have V (a b:U):(a*b)⁻¹=a⁻¹*b⁻¹:=by rw[Q5,J]
 have W (a b c d:U):(a*b)*(c*d)=(a*c)*(b*d):=by
  calc a*b*(c*d)=a*(b*c)*d:=by group
   _=a*(c*b)*d:=by rw[J b c]
   _=a*c*(b*d):=by group
 have f1:E*e2=e2*E:=by
  rw[a6];calc E*(E*e1)=E*(e1*E):=by rw[c6]
   _=E*e1*E:=(ZA _ _ _).symm
 have f4:e1*e2=e2*e1:=by
  rw[a6];calc e1*(E*e1)=e1*E*e1:=(ZA _ _ _).symm
   _=E*e1*e1:=by rw[c6]
 let L0:Qo U :=
  { carrier:={w|E w=w/\e1 w=w⁻¹/\e2 w=w⁻¹}
    one_mem':=⟨Zy _,by simp,by simp⟩
    mul_mem':=λ{a b} ha hb=>⟨by rw[Zw,ha.1,hb.1],by rw[Zw,ha.2.1,hb.2.1,V],by rw[Zw,ha.2.2,hb.2.2,V]⟩
    inv_mem':=λ{a} ha=>⟨by rw[Zx,ha.1],by rw[Zx,ha.2.1],by rw[Zx,ha.2.2]⟩ }
 let L1:Qo U :=
  { carrier:={w|E w=w⁻¹/\e1 w=w/\e2 w=w⁻¹}
    one_mem':=⟨by simp,Zy _,by simp⟩
    mul_mem':=λ{a b} ha hb=>⟨by rw[Zw,ha.1,hb.1,V],by rw[Zw,ha.2.1,hb.2.1],by rw[Zw,ha.2.2,hb.2.2,V]⟩
    inv_mem':=λ{a} ha=>⟨by rw[Zx,ha.1],by rw[Zx,ha.2.1],by rw[Zx,ha.2.2]⟩ }
 let L2:Qo U :=
  { carrier:={w|E w=w⁻¹/\e1 w=w⁻¹/\e2 w=w}
    one_mem':=⟨by simp,by simp,Zy _⟩
    mul_mem':=λ{a b} ha hb=>⟨by rw[Zw,ha.1,hb.1,V],by rw[Zw,ha.2.1,hb.2.1,V],by rw[Zw,ha.2.2,hb.2.2]⟩
    inv_mem':=λ{a} ha=>⟨by rw[Zx,ha.1],by rw[Zx,ha.2.1],by rw[Zx,ha.2.2]⟩ }
 have d1:Nat.card L0=Nat.card L1:=by
  apply Qc
  exact
   { toFun:=λw=>⟨X w.1,⟨by rw[<-YS,<-a4,YS,w.2.2.2,Zx],
      by rw[<-YS,<-a0,YS,w.2.1],
      by rw[<-YS,<-a3,YS,w.2.2.1,Zx]⟩⟩
     invFun:=λw=>⟨X.symm w.1,⟨by apply X.injective;rw[<-YS,a0,YS,X.apply_symm_apply,w.2.2.1],
      by apply X.injective;rw[<-YS,a3,YS,X.apply_symm_apply,w.2.2.2,Zx,X.apply_symm_apply],
      by apply X.injective;rw[<-YS,a4,YS,X.apply_symm_apply,w.2.1,Zx,X.apply_symm_apply]⟩⟩
     left_inv:=λw=>YR (X.symm_apply_apply w.1)
     right_inv:=λw=>YR (X.apply_symm_apply w.1) }
 have e7:Nat.card L1=Nat.card L2:=by
  apply Qc
  exact
   { toFun:=λw=>⟨X w.1,⟨by rw[<-YS,<-a4,YS,w.2.2.2,Zx],
      by rw[<-YS,<-a0,YS,w.2.1,Zx],
      by rw[<-YS,<-a3,YS,w.2.2.1]⟩⟩
     invFun:=λw=>⟨X.symm w.1,⟨by apply X.injective;rw[<-YS,a0,YS,X.apply_symm_apply,w.2.2.1,Zx,X.apply_symm_apply],
      by apply X.injective;rw[<-YS,a3,YS,X.apply_symm_apply,w.2.2.2],
      by apply X.injective;rw[<-YS,a4,YS,X.apply_symm_apply,w.2.1,Zx,X.apply_symm_apply]⟩⟩
     left_inv:=λw=>YR (X.symm_apply_apply w.1)
     right_inv:=λw=>YR (X.apply_symm_apply w.1) }
 let p0 (w:U):U:=w*E w*(e1 w)⁻¹*(e2 w)⁻¹;let p1 (w:U):U:=w*(E w)⁻¹*e1 w*(e2 w)⁻¹;let p2 (w:U):U:=w*(E w)⁻¹*(e1 w)⁻¹*e2 w;let pt (w:U):U:=w*E w*e1 w*e2 w;have a5 (w:U):E (E w)=w:=by rw[<-YS,<-ZC,d7];rfl
 have a9 (w:U):e1 (e1 w)=w:=by rw[<-YS,<-ZC,d8];rfl
 have b6 (w:U):e2 (e2 w)=w:=by rw[<-YS,<-ZC,d9];rfl
 have a7 (w:U):E (e1 w)=e2 w:=by rw[a6];rfl
 have b0 (w:U):e1 (E w)=e2 w:=by rw[a6,c6];rfl
 have Y (w:U):E (e2 w)=e1 w:=by rw[a6,YS,a5]
 have a8 (w:U):e1 (e2 w)=E w:=by rw[a6,c6,YS,a9]
 have b3 (w:U):e2 (E w)=e1 w:=by rw[<-YS,<-f1,YS,Y]
 have b4 (w:U):e2 (e1 w)=E w:=by rw[<-YS,<-f4,YS,a8]
 have d2 (w:U):p0 w∈L0:=⟨by
  dsimp[p0];simp only[Zw,Zx,a5,a7,Y];rw[J (E w) w,ZA (w*E w),J (e2 w)⁻¹ (e1 w)⁻¹,<-ZA],
  by dsimp[p0];simp only[Zw,Zx,b0,a9,a8,V,ZL]
     calc e1 w*e2 w*w⁻¹*(E w)⁻¹=(e1 w*e2 w)*(w⁻¹*(E w)⁻¹):=by group
      _=(w⁻¹*(E w)⁻¹)*(e1 w*e2 w):=J _ _
      _=w⁻¹*(E w)⁻¹*e1 w*e2 w:=by group,
  by dsimp[p0];simp only[Zw,Zx,b3,b4,b6,V,ZL]
     calc e2 w*e1 w*(E w)⁻¹*w⁻¹=(e2 w*e1 w)*((E w)⁻¹*w⁻¹):=by group
      _=(e1 w*e2 w)*(w⁻¹*(E w)⁻¹):=by rw[J (e2 w) (e1 w),J (E w)⁻¹ w⁻¹]
      _=(w⁻¹*(E w)⁻¹)*(e1 w*e2 w):=J _ _
      _=w⁻¹*(E w)⁻¹*e1 w*e2 w:=by group⟩
 have d3 (w:U):p1 w∈L1:=⟨by
  dsimp[p1];simp only[Zw,Zx,a5,a7,Y,V,ZL];rw[J (E w) w⁻¹,ZA (w⁻¹*E w),J (e2 w) (e1 w)⁻¹,<-ZA],
  by dsimp[p1];simp only[Zw,Zx,b0,a9,a8]
     calc e1 w*(e2 w)⁻¹*w*(E w)⁻¹=(e1 w*(e2 w)⁻¹)*(w*(E w)⁻¹):=by group
      _=(w*(E w)⁻¹)*(e1 w*(e2 w)⁻¹):=J _ _
      _=w*(E w)⁻¹*e1 w*(e2 w)⁻¹:=by group,
  by dsimp[p1];simp only[Zw,Zx,b3,b4,b6,V,ZL]
     calc e2 w*(e1 w)⁻¹*E w*w⁻¹=(e2 w*(e1 w)⁻¹)*(E w*w⁻¹):=by group
      _=((e1 w)⁻¹*e2 w)*(w⁻¹*E w):=by rw[J (e2 w) (e1 w)⁻¹,J (E w) w⁻¹]
      _=(w⁻¹*E w)*((e1 w)⁻¹*e2 w):=J _ _
      _=w⁻¹*E w*(e1 w)⁻¹*e2 w:=by group⟩
 have d4 (w:U):p2 w∈L2:=⟨by
  dsimp[p2];simp only[Zw,Zx,a5,a7,Y,V,ZL];rw[J (E w) w⁻¹,ZA (w⁻¹*E w),J (e2 w)⁻¹ (e1 w),<-ZA],
  by dsimp[p2];simp only[Zw,Zx,b0,a9,a8,V,ZL]
     calc e1 w*(e2 w)⁻¹*w⁻¹*E w=(e1 w*(e2 w)⁻¹)*(w⁻¹*E w):=by group
      _=(w⁻¹*E w)*(e1 w*(e2 w)⁻¹):=J _ _
      _=w⁻¹*E w*e1 w*(e2 w)⁻¹:=by group,
  by dsimp[p2];simp only[Zw,Zx,b3,b4,b6]
     calc e2 w*(e1 w)⁻¹*(E w)⁻¹*w=(e2 w*(e1 w)⁻¹)*((E w)⁻¹*w):=by group
      _=((e1 w)⁻¹*e2 w)*(w*(E w)⁻¹):=by rw[J (e2 w) (e1 w)⁻¹,J (E w)⁻¹ w]
      _=(w*(E w)⁻¹)*((e1 w)⁻¹*e2 w):=J _ _
      _=w*(E w)⁻¹*(e1 w)⁻¹*e2 w:=by group⟩
 let d5:L0 × L1 × L2->U:=λq=>q.1.1*q.2.1.1*q.2.2.1
 have c3 (a b:U):p0 (a*b)=p0 a*p0 b:=by
  dsimp[p0];simp only[Zw,V]
  calc a*b*(E a*E b)*((e1 a)⁻¹*(e1 b)⁻¹)*((e2 a)⁻¹*(e2 b)⁻¹)=((a*E a)*(b*E b))*(((e1 a)⁻¹*(e2 a)⁻¹)*((e1 b)⁻¹*(e2 b)⁻¹)):=by rw[W a b (E a) (E b),ZA ((a*E a)*(b*E b)),W (e1 a)⁻¹ (e1 b)⁻¹ (e2 a)⁻¹ (e2 b)⁻¹]
   _=((a*E a)*((e1 a)⁻¹*(e2 a)⁻¹))*((b*E b)*((e1 b)⁻¹*(e2 b)⁻¹)):=W _ _ _ _
   _=(a*E a*(e1 a)⁻¹*(e2 a)⁻¹)*(b*E b*(e1 b)⁻¹*(e2 b)⁻¹):=by group
 have c4 (a b:U):p1 (a*b)=p1 a*p1 b:=by
  dsimp[p1];simp only[Zw,V]
  calc a*b*((E a)⁻¹*(E b)⁻¹)*(e1 a*e1 b)*((e2 a)⁻¹*(e2 b)⁻¹)=((a*(E a)⁻¹)*(b*(E b)⁻¹))*((e1 a*(e2 a)⁻¹)*(e1 b*(e2 b)⁻¹)):=by rw[W a b (E a)⁻¹ (E b)⁻¹,ZA ((a*(E a)⁻¹)*(b*(E b)⁻¹)),W (e1 a) (e1 b) (e2 a)⁻¹ (e2 b)⁻¹]
   _=((a*(E a)⁻¹)*(e1 a*(e2 a)⁻¹))*((b*(E b)⁻¹)*(e1 b*(e2 b)⁻¹)):=W _ _ _ _
   _=(a*(E a)⁻¹*e1 a*(e2 a)⁻¹)*(b*(E b)⁻¹*e1 b*(e2 b)⁻¹):=by group
 have c5 (a b:U):p2 (a*b)=p2 a*p2 b:=by
  dsimp[p2];simp only[Zw,V]
  calc a*b*((E a)⁻¹*(E b)⁻¹)*((e1 a)⁻¹*(e1 b)⁻¹)*(e2 a*e2 b)=((a*(E a)⁻¹)*(b*(E b)⁻¹))*(((e1 a)⁻¹*e2 a)*((e1 b)⁻¹*e2 b)):=by rw[W a b (E a)⁻¹ (E b)⁻¹,ZA ((a*(E a)⁻¹)*(b*(E b)⁻¹)),W (e1 a)⁻¹ (e1 b)⁻¹ (e2 a) (e2 b)]
   _=((a*(E a)⁻¹)*((e1 a)⁻¹*e2 a))*((b*(E b)⁻¹)*((e1 b)⁻¹*e2 b)):=W _ _ _ _
   _=(a*(E a)⁻¹*(e1 a)⁻¹*e2 a)*(b*(E b)⁻¹*(e1 b)⁻¹*e2 b):=by group
 have b7 (a:L0) (b:L1) (c:L2):p0 (a.1*b.1*c.1)=a.1:=by
  rw[c3,c3]
  have ha:p0 a.1=a.1:=by
   dsimp[p0];rw[a.2.1,a.2.2.1,a.2.2.2,ZL];have h4:a.1*a.1*a.1*a.1=a.1^3*a.1:=(by rw[ZD,ZC]);rw[h4,d0 a.1,ZF]
  have hb:p0 b.1=1:=(by dsimp[p0];rw[b.2.1,b.2.2.1,b.2.2.2,ZL];group);have hc:p0 c.1=1:=(by dsimp[p0];rw[c.2.1,c.2.2.1,c.2.2.2,ZL];group);rw[ha,hb,hc,ZG,ZG]
 have b8 (a:L0) (b:L1) (c:L2):p1 (a.1*b.1*c.1)=b.1:=by
  rw[c4,c4];have ha:p1 a.1=1:=by dsimp[p1];rw[a.2.1,a.2.2.1,a.2.2.2,ZL];group
  have hb:p1 b.1=b.1:=by
   dsimp[p1];rw[b.2.1,b.2.2.1,b.2.2.2,ZL];have h4:b.1*b.1*b.1*b.1=b.1^3*b.1:=(by rw[ZD,ZC]);rw[h4,d0 b.1,ZF]
  have hc:p1 c.1=1:=(by dsimp[p1];rw[c.2.1,c.2.2.1,c.2.2.2,ZL];group);rw[ha,hb,hc,ZF,ZG]
 have b9 (a:L0) (b:L1) (c:L2):p2 (a.1*b.1*c.1)=c.1:=by
  rw[c5,c5];have ha:p2 a.1=1:=(by dsimp[p2];rw[a.2.1,a.2.2.1,a.2.2.2,ZL];group);have hb:p2 b.1=1:=by dsimp[p2];rw[b.2.1,b.2.2.1,b.2.2.2,ZL];group
  have hc:p2 c.1=c.1:=by
   dsimp[p2];rw[c.2.1,c.2.2.1,c.2.2.2,ZL];have h4:c.1*c.1*c.1*c.1=c.1^3*c.1:=(by rw[ZD,ZC]);rw[h4,d0 c.1,ZF]
  rw[ha,hb,hc,ZF,ZF]
 have e8:Function.Injective d5:=λ⟨a1,b1,c1⟩ ⟨a2,b2,c2⟩ he=>by
  dsimp[d5] at he
  exact Prod.ext (YR (by rw[<-b7 a1 b1 c1,<-b7 a2 b2 c2,he]))
   (Prod.ext (YR (by rw[<-b8 a1 b1 c1,<-b8 a2 b2 c2,he]))
    (YR (by rw[<-b9 a1 b1 c1,<-b9 a2 b2 c2,he])))
 have hL0_card3:Nat.card L0=3:=by
  have hle:=Z6 d5 e8;rw[Qd,Qd,<-e7,<-d1,e6] at hle;have hd:Nat.card L0∣27:=e6▸L0.card_subgroup_dvd_card;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=3)).mp hd;rw[hk] at hle ⊢
  have hne0:k≠0:=λhk0=>by
   have f7:L0=⊥:=Zh _ (by rw[hk,hk0,Q1]);have f8:L1=⊥:=Zh _ (by rw[<-d1,hk,hk0,Q1]);have f9:L2=⊥:=Zh _ (by rw[<-e7,<-d1,hk,hk0,Q1]);apply d6;apply MulEquiv.ext;intro w
   have hsum:pt w*p0 w*p1 w*p2 w=w:=by
    dsimp[pt,p0,p1,p2]
    have ht0:(w*E w*e1 w*e2 w)*(w*E w*(e1 w)⁻¹*(e2 w)⁻¹)=(w*E w)^2:=by
     calc w*E w*e1 w*e2 w*(w*E w*(e1 w)⁻¹*(e2 w)⁻¹)=(w*E w)*(e1 w*e2 w)*((w*E w)*((e1 w)⁻¹*(e2 w)⁻¹)):=by group
      _=((w*E w)*(w*E w))*((e1 w*e2 w)*((e1 w)⁻¹*(e2 w)⁻¹)):=W _ _ _ _
      _=(w*E w)^2*((e1 w*(e1 w)⁻¹)*(e2 w*(e2 w)⁻¹)):=by rw[<-ZC,W]
      _=(w*E w)^2:=by simp
    have h12:(w*(E w)⁻¹*e1 w*(e2 w)⁻¹)*(w*(E w)⁻¹*(e1 w)⁻¹*e2 w)=(w*(E w)⁻¹)^2:=by
     calc w*(E w)⁻¹*e1 w*(e2 w)⁻¹*(w*(E w)⁻¹*(e1 w)⁻¹*e2 w)=(w*(E w)⁻¹)*(e1 w*(e2 w)⁻¹)*((w*(E w)⁻¹)*((e1 w)⁻¹*e2 w)):=by group
      _=((w*(E w)⁻¹)*(w*(E w)⁻¹))*((e1 w*(e2 w)⁻¹)*((e1 w)⁻¹*e2 w)):=W _ _ _ _
      _=(w*(E w)⁻¹)^2*((e1 w*(e1 w)⁻¹)*((e2 w)⁻¹*e2 w)):=by rw[<-ZC,W]
      _=(w*(E w)⁻¹)^2:=by simp
    calc (w*E w*e1 w*e2 w)*(w*E w*(e1 w)⁻¹*(e2 w)⁻¹)*(w*(E w)⁻¹*e1 w*(e2 w)⁻¹)*(w*(E w)⁻¹*(e1 w)⁻¹*e2 w)=((w*E w*e1 w*e2 w)*(w*E w*(e1 w)⁻¹*(e2 w)⁻¹))*((w*(E w)⁻¹*e1 w*(e2 w)⁻¹)*(w*(E w)⁻¹*(e1 w)⁻¹*e2 w)):=by group
     _=(w*E w)^2*(w*(E w)⁻¹)^2:=by rw[ht0,h12]
     _=(w^2*(E w)^2)*(w^2*((E w)⁻¹)^2):=by rw[(show Qs w (E w) from J w (E w)).mul_pow,(show Qs w (E w)⁻¹ from J w (E w)⁻¹).mul_pow]
     _=(w^2*w^2)*((E w)^2*((E w)⁻¹)^2):=W _ _ _ _
     _=w^3*w:=by rw[Q6,ZH,ZG,<-ZM,show 2+2=3+1 by rfl,ZM,ZN]
     _=w:=by rw[d0 w,ZF]
   have g0:p0 w=1:=Zp.mp (f7▸d2 w);have hw1:p1 w=1:=Zp.mp (f8▸d3 w);have hw2:p2 w=1:=Zp.mp (f9▸d4 w);have g3:w=pt w:=(by rw[g0,hw1,hw2,ZG,ZG,ZG] at hsum;exact hsum.symm);rw[g3];change E (pt w)=pt w;dsimp[pt];simp only[Zw,a5,a7,Y];rw[J (E w) w,ZA (w*E w),J (e2 w) (e1 w),<-ZA]
  interval_cases k<;>omega
 haveI:Qr L0:=Zd.mp (by omega);obtain⟨b5,f6⟩:=exists_ne (1:L0);let u:Fin 3->U:=λi=>match i with | 0=>b5.1|1=>X b5.1|2=>X (X b5.1)
 have L:u 0∈L0/\u 1∈L1/\u 2∈L2:=by
  refine⟨b5.2,?_,?_⟩
  . exact⟨by rw[<-YS,<-a4,YS,b5.2.2.2,Zx],
     by rw[<-YS,<-a0,YS,b5.2.1],
     by rw[<-YS,<-a3,YS,b5.2.2.1,Zx]⟩
  . have e9:u 1∈L1:=⟨by rw[<-YS,<-a4,YS,b5.2.2.2,Zx],
     by rw[<-YS,<-a0,YS,b5.2.1],
     by rw[<-YS,<-a3,YS,b5.2.2.1,Zx]⟩
    exact⟨by rw[<-YS,<-a4,YS,e9.2.2,Zx],
     by rw[<-YS,<-a0,YS,e9.1,Zx],
     by rw[<-YS,<-a3,YS,e9.2.1]⟩
 have g4 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
 have c9:∀a:Fin 3->ZMod 3,u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val=1->a=0:=λa ha=>by
  have h0:=b7 ⟨u 0^(a 0).val,L0.pow_mem L.1 _⟩ ⟨u 1^(a 1).val,L1.pow_mem L.2.1 _⟩ ⟨u 2^(a 2).val,L2.pow_mem L.2.2 _⟩;have h1:=b8 ⟨u 0^(a 0).val,L0.pow_mem L.1 _⟩ ⟨u 1^(a 1).val,L1.pow_mem L.2.1 _⟩ ⟨u 2^(a 2).val,L2.pow_mem L.2.2 _⟩;have h2:=b9 ⟨u 0^(a 0).val,L0.pow_mem L.1 _⟩ ⟨u 1^(a 1).val,L1.pow_mem L.2.1 _⟩ ⟨u 2^(a 2).val,L2.pow_mem L.2.2 _⟩;have c0:p0 1=1/\p1 1=1/\p2 1=1:=⟨by simp[p0],by simp[p1],by simp[p2]⟩;change p0 (u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val)=u 0^(a 0).val at h0;change p1 (u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val)=u 1^(a 1).val at h1;change p2 (u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val)=u 2^(a 2).val at h2;rw[ha,c0.1] at h0;rw[ha,c0.2.1] at h1;rw[ha,c0.2.2] at h2
  have hzero (w:U) (hw:w≠1) (c:ZMod 3) (hc:1=w^c.val):c=0:=by
   rcases g4 c with rfl|rfl|rfl
   . rfl
   . exfalso;exact hw (by simpa[Xf] using hc.symm)
   . exfalso;have hsq:=Zv (·^2) hc.symm
     rw[Xu,ZZ,<-ZO,show 2*2=3+1 by rfl,ZM,d0 w,ZF,ZN] at hsq;exact hw hsq
  have c7:u 0≠1:=λh=>f6 (YR h);have c8:u 1≠1:=λh=>c7 (X.injective (h.trans (Zy X).symm));have e4:u 2≠1:=λh=>c8 (X.injective (h.trans (Zy X).symm))
  funext i;fin_cases i
  . exact hzero (u 0) c7 (a 0) h0
  . exact hzero (u 1) c8 (a 1) h1
  . exact hzero (u 2) e4 (a 2) h2
 refine⟨u,c9,⟨rfl,rfl,?_⟩,⟨L.1.1,L.2.1.1,L.2.2.1⟩,
  ⟨L.1.2.1,L.2.1.2.1,L.2.2.2.1⟩,⟨L.1.2.2,L.2.1.2.2,L.2.2.2.2⟩⟩
 change X (X (X b5.1))=b5.1;have:=Zv (λf:Qp U=>f b5.1) f0;simpa[ZD,ZC,YS] using this
lemma XJ {U:Type*}[Group U][Finite U](E:∀a b:U,a*b=b*a)(X:∀u:U,u^3=1)(W:Nat.card U=27)(u:Fin 3->U)(L:∀a:Fin 3->ZMod 3,u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val=1->a=0):(∀a b:Fin 3->ZMod 3,u 0^(a 0+b 0).val*u 1^(a 1+b 1).val*u 2^(a 2+b 2).val=(u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val)*(u 0^(b 0).val*u 1^(b 1).val*u 2^(b 2).val))/\Function.Bijective (λa:Fin 3->ZMod 3=>u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val):=by
 have J (w:U) (x y:ZMod 3):w^(x+y).val=w^x.val*w^y.val:=by
  rw[ZMod.val_add,<-ZM];have hm (n:ℕ):w^n=w^(n % 3):=(by have hd:=Qb n 3;conv_lhs=>rw[<-hd,ZM,ZO,X w,ZZ,ZF]);exact(hm (x.val+y.val)).symm
 have V (a b:Fin 3->ZMod 3) :
  u 0^(a 0+b 0).val*u 1^(a 1+b 1).val*u 2^(a 2+b 2).val =
  (u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val)*(u 0^(b 0).val*u 1^(b 1).val*u 2^(b 2).val):=by
  simp only[J]
  calc u 0^(a 0).val*u 0^(b 0).val*(u 1^(a 1).val*u 1^(b 1).val)*(u 2^(a 2).val*u 2^(b 2).val)=u 0^(a 0).val*(u 0^(b 0).val*u 1^(a 1).val)*u 1^(b 1).val*u 2^(a 2).val*u 2^(b 2).val:=by group
   _=u 0^(a 0).val*(u 1^(a 1).val*u 0^(b 0).val)*(u 1^(b 1).val*u 2^(a 2).val)*u 2^(b 2).val:=by rw[E (u 0^(b 0).val)];group
   _=u 0^(a 0).val*u 1^(a 1).val*(u 0^(b 0).val*u 2^(a 2).val)*u 1^(b 1).val*u 2^(b 2).val:=by rw[E (u 1^(b 1).val)];group
   _=u 0^(a 0).val*u 1^(a 1).val*(u 2^(a 2).val*u 0^(b 0).val)*u 1^(b 1).val*u 2^(b 2).val:=by rw[E (u 0^(b 0).val)]
   _=(u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val)*(u 0^(b 0).val*u 1^(b 1).val*u 2^(b 2).val):=by group
 have hinj:Function.Injective (λa:Fin 3->ZMod 3=>u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val):=λa b hab=>by
  dsimp only at hab;have h0:u 0^((a-b) 0).val*u 1^((a-b) 1).val*u 2^((a-b) 2).val=1:=(by have h1:=V (a-b) b;simp only[Pi.sub_apply,sub_add_cancel] at h1;rw[hab] at h1;exact mul_right_cancel (b:=u 0^(b 0).val*u 1^(b 1).val*u 2^(b 2).val) (by simpa using h1.symm));exact sub_eq_zero.mp (L (a-b) h0)
 haveI:Qq U:=Fintype.ofFinite U
 have hsurj:Function.Surjective (λa:Fin 3->ZMod 3=>u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val):=by
  have hcard:Fintype.card (Fin 3->ZMod 3)=Fintype.card U:=(by rw[<-Nat.card_eq_fintype_card (α:=U),W];decide);exact(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hinj
 exact⟨V,hinj,hsurj⟩
lemma Yx {a1 U:Type*}[Group a1][Finite a1][Group U][Finite U](d9:∀a b:U,a*b=b*a)(d5:∀w:U,w^3=1)(f4:Nat.card U=27)(E:a1→*Qp U)(c0:Function.Injective E)(c7:Qp U)(e4:∀w:U,c7 w=w⁻¹)(a0:Qo a1)[hMn:a0.Normal](yH r0 r1 r2:a1)(e6:r0∈a0)(e7:r1∈a0)(e8:r2∈a0)(c8:r1=yH*r0*yH⁻¹)(c9:r2=yH^2*r0*(yH^2)⁻¹)(b7:∀m∈a0,m*r0*m⁻¹=r0\/E (m*r0*m⁻¹)=E r0*c7)(u:Fin 3->U)(b1:∀a:Fin 3->ZMod 3,u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val=1->a=0)(X:E r0 (u 0)=u 0/\E r0 (u 1)=(u 1)⁻¹/\E r0 (u 2)=(u 2)⁻¹)(c1:E r1 (u 0)=(u 0)⁻¹/\E r1 (u 1)=u 1/\E r1 (u 2)=(u 2)⁻¹)(c2:E r2 (u 0)=(u 0)⁻¹/\E r2 (u 1)=(u 1)⁻¹/\E r2 (u 2)=u 2):∀g:a1,∃σ:Equiv.Perm (Fin 3),∃ε:Fin 3->ℤˣ,∀i:Fin 3,E g (u i)=u (σ i)^(ε i:ℤ):=by
 classical
 have a7 (i:Fin 3):i=0\/i=1\/i=2:=by fin_cases i<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
 have e0 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
 let a3 (a:Fin 3->ZMod 3):U:=u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val
 have hpow_zmod (w:U) (x y:ZMod 3):w^(x+y).val=w^x.val*w^y.val:=by
  rw[ZMod.val_add,<-ZM];have hm (n:ℕ):w^n=w^(n % 3):=(by have hd:=Qb n 3;conv_lhs=>rw[<-hd,ZM,ZO,d5 w,ZZ,ZF]);exact(hm (x.val+y.val)).symm
 haveI:Qq U:=Fintype.ofFinite U;obtain⟨htoU_add,a9,a5⟩:=XJ d9 d5 f4 u b1;let eU:(Fin 3->ZMod 3)≃U:=Equiv.ofBijective a3 ⟨a9,a5⟩
 have c3 (w:U) (c:ZMod 3):w⁻¹^c.val=w^(-c).val:=by
  rcases e0 c with rfl|rfl|rfl
  . simp
  . rw[Xf,Ys,ZN]
    exact ZS (by rw[<-ZE,d5 w])
  . rw[Xu,Yr,ZN,Q6]
    exact ZS (by rw[<-ZD,d5 w])
 have Y (m:Qp U) (δ:Fin 3->ℤˣ) (hδ:∀i:Fin 3,m (u i)=u i^(δ i:ℤ))
  (a:Fin 3->ZMod 3):m (a3 a)=a3 (λi=>if δ i=1 then a i else -a i):=by
  dsimp[a3];rw[Zw,Zw,Zz,Zz,Zz,hδ 0,hδ 1,hδ 2]
  have hterm (i:Fin 3):(u i^(δ i:ℤ))^(a i).val=u i^(if δ i=1 then a i else -a i).val:=by
   rcases X3 (δ i) with hi|hi
   . have e9:δ i=1:=Units.ext hi;simp[e9]
   . have e9:δ i≠1:=λh=>by rw[h] at hi;exact(by decide:(1:ℤ)≠-1) hi
     simp only[hi,zpow_neg_one,e9,↓reduceIte];exact c3 (u i) (a i)
  rw[hterm 0,hterm 1,hterm 2]
 have a4 (m:Qp U) (δ:Fin 3->ℤˣ) (hδ:∀i:Fin 3,m (u i)=u i^(δ i:ℤ)) :
  Nat.card {w:U // m w=w} =
  Nat.card {a:Fin 3->ZMod 3 // (a 0=0\/δ 0=1)/\(a 1=0\/δ 1=1)/\(a 2=0\/δ 2=1)}:=by
  have b8 (a:Fin 3->ZMod 3):m (a3 a)=a3 a ↔
   (a 0=0\/δ 0=1)/\(a 1=0\/δ 1=1)/\(a 2=0\/δ 2=1):=by
   let a':Fin 3->ZMod 3:=λi=>if δ i=1 then a i else -a i;have hact:m (a3 a)=a3 a':=Y m δ hδ a;rw[hact]
   have a2 (j:Fin 3):a' j=a j<->a j=0\/δ j=1:=by
    dsimp[a'];by_cases hj:δ j=1
    . simp[hj]
    . simp only[hj,↓reduceIte,or_false]
      rcases e0 (a j) with h|h|h<;>rw[h]<;>decide
   exact⟨λh=>by
    have hf:a'=a:=a9 h;exact⟨(a2 0).mp (congrFun hf 0),(a2 1).mp (congrFun hf 1),(a2 2).mp (congrFun hf 2)⟩,
    λ⟨h0,h1,h2⟩=>Zv a3 (funext λj=>by
     rcases a7 j with rfl|rfl|rfl
     . exact(a2 0).mpr h0
     . exact(a2 1).mpr h1
     . exact(a2 2).mpr h2)⟩
  apply Qc
  exact
   { toFun:=λw=>⟨eU.symm w.1,(b8 (eU.symm w.1)).mp (by
      have h1:a3 (eU.symm w.1)=w.1:=eU.apply_symm_apply w.1;rw[h1];exact w.2)⟩
     invFun:=λa=>⟨eU a.1,(b8 a.1).mpr a.2⟩
     left_inv:=λw=>YR (eU.apply_symm_apply w.1)
     right_inv:=λa=>YR (eU.symm_apply_apply a.1) }
 have J (h r:a1) :
  Nat.card {w:U // E (h*r*h⁻¹) w=w}=Nat.card {w:U // E r w=w}:=by
  apply Qc
  exact
   { toFun:=λw=>⟨(E h).symm w.1,by
      have f6:E (h*r*h⁻¹)=E h*E r*(E h)⁻¹:=by rw[Zw,Zw,Zx]
      have hw:E h (E r ((E h).symm w.1))=w.1 :=
       (Zv (λf:Qp U=>f w.1) f6).symm.trans w.2
      have h':=Zv (E h).symm hw
      rwa[MulEquiv.symm_apply_apply] at h'⟩
     invFun:=λw=>⟨E h w.1,by
      rw[Zw,Zw,Zx];change E h (E r ((E h).symm (E h w.1)))=E h w.1
      rw[MulEquiv.symm_apply_apply,w.2]⟩
     left_inv:=λw=>YR ((E h).apply_symm_apply w.1)
     right_inv:=λw=>YR ((E h).symm_apply_apply w.1) }
 have a6:Nat.card {w:U // E r0 w=w}=3:=by
  rw[a4 (E r0) (λi=>if i=0 then 1 else -1) (λi=>by
   rcases a7 i with rfl|rfl|rfl<;>simp[X.1,X.2.1,X.2.2])]
  rw[Z5,Fintype.card_subtype];decide
 have b3:Nat.card {w:U // (E r0*c7) w=w}=9:=by
  rw[a4 (E r0*c7) (λi=>if i=0 then -1 else 1) (λi=>by
   rw[YS,e4,Zx]
   rcases a7 i with rfl|rfl|rfl<;>simp[X.1,X.2.1,X.2.2])]
  rw[Z5,Fintype.card_subtype];decide
 have c4 (m:a1) (hm:m∈a0):m*r0*m⁻¹=r0:=by
  rcases b7 m hm with h1|h2
  . exact h1
  . exfalso
    have hcard:=J m r0;rw[h2,b3,a6] at hcard;omega
 have d6 (m:a1) (hm:m∈a0):m*r0*m⁻¹=r0/\m*r1*m⁻¹=r1/\m*r2*m⁻¹=r2:=by
  refine⟨c4 m hm,?_,?_⟩
  . have hm':yH⁻¹*m*yH∈a0:=by have:=hMn.conj_mem m hm yH⁻¹;rwa[ZL] at this
    have h1:=c4 _ hm'
    rw[c8];calc m*(yH*r0*yH⁻¹)*m⁻¹=yH*((yH⁻¹*m*yH)*r0*(yH⁻¹*m*yH)⁻¹)*yH⁻¹:=by group
     _=yH*r0*yH⁻¹:=by rw[h1]
  . have hm':(yH^2)⁻¹*m*yH^2∈a0:=by have:=hMn.conj_mem m hm (yH^2)⁻¹;rwa[ZL] at this
    have h1:=c4 _ hm'
    rw[c9];calc m*(yH^2*r0*(yH^2)⁻¹)*m⁻¹=yH^2*(((yH^2)⁻¹*m*yH^2)*r0*((yH^2)⁻¹*m*yH^2)⁻¹)*(yH^2)⁻¹:=by group
     _=yH^2*r0*(yH^2)⁻¹:=by rw[h1]
 let rr:Fin 3->a1:=λi=>match i with | 0=>r0|1=>r1|2=>r2;have f0 (i:Fin 3):rr i∈a0:=by rcases a7 i with rfl|rfl|rfl;exact e6;exact e7;exact e8
 have V (i j:Fin 3):E (rr i) (u j)=if j=i then u j else (u j)⁻¹:=by
  rcases a7 i with rfl|rfl|rfl<;>rcases a7 j with rfl|rfl|rfl <;>
   simp[rr,X.1,X.2.1,X.2.2,c1.1,c1.2.1,c1.2.2,c2.1,c2.2.1,c2.2.2]
 have b4 (i:Fin 3):u i≠1:=λh=>by
  let e:Fin 3->ZMod 3:=λj=>if j=i then 1 else 0;have hbad:a3 e=1:=(by dsimp[a3,e];rcases a7 i with rfl|rfl|rfl<;>simp[h,Xf]);have f7:=b1 e hbad;have:=congrFun f7 i;simp[e] at this
 have b0 (k:Fin 3) (w:U) (hw1:w≠1)
  (hfix:∀j:Fin 3,E (rr j) w=if j=k then w else w⁻¹) :
  ∃ε:ℤˣ,w=u k^(ε:ℤ):=by
  obtain⟨a,ha⟩:=a5 w;change a3 a=w at ha
  have W (j:Fin 3) (hjk:j≠k):a j=0:=by
   have d3:=hfix k;simp only[↓reduceIte] at d3;let a':Fin 3->ZMod 3:=λl=>if (if l=k then (1:ℤˣ) else -1)=1 then a l else -a l
   have h1:a3 a'=a3 a:=by
    rw[<-Y (E (rr k)) (λl=>if l=k then 1 else -1) (λl=>by
     rw[V];split_ifs<;>simp) a,ha];exact d3
   have d7:a' j=a j:=congrFun (a9 h1) j;dsimp[a'] at d7;simp only[hjk,↓reduceIte,show (-1:ℤˣ)≠1 by decide] at d7;rcases e0 (a j) with h|h|h
   . exact h
   . rw[h] at d7;exfalso;exact(by decide:-(1:ZMod 3)≠1) d7
   . rw[h] at d7;exfalso;exact(by decide:-(2:ZMod 3)≠2) d7
  have b5:w=u k^(a k).val:=by
   rw[<-ha];dsimp[a3];rcases a7 k with rfl|rfl|rfl
   . rw[W 1 (by decide),W 2 (by decide)];simp
   . rw[W 0 (by decide),W 2 (by decide)];simp
   . rw[W 0 (by decide),W 1 (by decide)];simp
  rcases e0 (a k) with h0|h1|h2
  . exfalso;rw[h0,ZMod.val_zero,Q1] at b5;exact hw1 b5
  . exact⟨1,by rw[b5,h1,Xf];simp⟩
  . exact⟨-1,by rw[b5,h2,Xu];simp only[Units.val_neg,Units.val_one,zpow_neg_one];exact(ZS (by rw[<-ZE,d5 (u k)])).symm⟩
 have b6 (m:a1) (hm:m∈a0):∃ε:Fin 3->ℤˣ,∀i:Fin 3,E m (u i)=u i^(ε i:ℤ):=by
  obtain⟨hc0,hc1,hc2⟩:=d6 m hm
  have hcomm (j:Fin 3):m*rr j=rr j*m:=by
   rcases a7 j with rfl|rfl|rfl
   . exact(Zs.mp hc0)
   . exact(Zs.mp hc1)
   . exact(Zs.mp hc2)
  have h1 (i:Fin 3):∃ε:ℤˣ,E m (u i)=u i^(ε:ℤ):=by
   apply b0 i (E m (u i)) (λh=>b4 i ((E m).injective (h.trans (Zy _).symm)));intro j;rw[<-YS,<-Zw,<-hcomm j,Zw,YS,V j i];split_ifs with hij hji hji
   . rfl
   . exact(hji hij.symm).elim
   . exact(hij hji.symm).elim
   . exact Zx (E m) (u i)
  exact⟨λi=>Classical.choose (h1 i),λi=>Qj (h1 i)⟩
 intro g
 have b2 (i:Fin 3):∃k:Fin 3,g*rr i*g⁻¹=rr k:=by
  have f8:g*rr i*g⁻¹∈a0:=hMn.conj_mem (rr i) (f0 i) g;obtain⟨δ,hδ⟩:=b6 _ f8
  have c5:Nat.card {w:U // E (g*rr i*g⁻¹) w=w}=3:=by
   rw[J g (rr i)];rcases a7 i with rfl|rfl|rfl
   . exact a6
   . change Nat.card {w:U // E r1 w=w}=3;rw[c8,J,a6]
   . change Nat.card {w:U // E r2 w=w}=3;rw[c9,J,a6]
  have L:=(a4 (E (g*rr i*g⁻¹)) δ hδ).symm.trans c5
  have f1:∃k:Fin 3,∀j:Fin 3,δ j=if j=k then 1 else -1:=by
   generalize hd0:δ 0=d0 at L
   generalize hd1:δ 1=d1 at L
   generalize hd2:δ 2=d2 at L
   rcases Int.units_eq_one_or d0 with rfl|rfl <;>
   rcases Int.units_eq_one_or d1 with rfl|rfl <;>
   rcases Int.units_eq_one_or d2 with rfl|rfl
   . exfalso;rw[Z5,Fintype.card_subtype] at L
     have:(Finset.univ.filter (λa:Fin 3->ZMod 3=>(a 0=0\/(1:ℤˣ)=1)/\(a 1=0\/(1:ℤˣ)=1)/\(a 2=0\/(1:ℤˣ)=1))).card=27:=(by decide);omega
   . exfalso;rw[Z5,Fintype.card_subtype] at L
     have:(Finset.univ.filter (λa:Fin 3->ZMod 3=>(a 0=0\/(1:ℤˣ)=1)/\(a 1=0\/(1:ℤˣ)=1)/\(a 2=0\/(-1:ℤˣ)=1))).card=9:=(by decide);omega
   . exfalso;rw[Z5,Fintype.card_subtype] at L
     have:(Finset.univ.filter (λa:Fin 3->ZMod 3=>(a 0=0\/(1:ℤˣ)=1)/\(a 1=0\/(-1:ℤˣ)=1)/\(a 2=0\/(1:ℤˣ)=1))).card=9:=(by decide);omega
   . exact⟨0,λj=>by rcases a7 j with rfl|rfl|rfl<;>simp[hd0,hd1,hd2]⟩
   . exfalso;rw[Z5,Fintype.card_subtype] at L
     have:(Finset.univ.filter (λa:Fin 3->ZMod 3=>(a 0=0\/(-1:ℤˣ)=1)/\(a 1=0\/(1:ℤˣ)=1)/\(a 2=0\/(1:ℤˣ)=1))).card=9:=(by decide);omega
   . exact⟨1,λj=>by rcases a7 j with rfl|rfl|rfl<;>simp[hd0,hd1,hd2]⟩
   . exact⟨2,λj=>by rcases a7 j with rfl|rfl|rfl<;>simp[hd0,hd1,hd2]⟩
   . exfalso;rw[Z5,Fintype.card_subtype] at L
     have:(Finset.univ.filter (λa:Fin 3->ZMod 3=>(a 0=0\/(-1:ℤˣ)=1)/\(a 1=0\/(-1:ℤˣ)=1)/\(a 2=0\/(-1:ℤˣ)=1))).card=1:=(by decide);omega
  obtain⟨k,hk⟩:=f1;refine⟨k,c0 (MulEquiv.ext λw=>?_)⟩;obtain⟨a,rfl⟩:=a5 w
  rw[Y _ δ hδ a,Y (E (rr k)) (λj=>if j=k then 1 else -1) (λj=>by
   rw[V];split_ifs<;>simp) a]
  dsimp only[a3];rw[hk 0,hk 1,hk 2]
 let c6:Fin 3->Fin 3:=λi=>Classical.choose (b2 i);have a8 (i:Fin 3):g*rr i*g⁻¹=rr (c6 i):=Qj (b2 i)
 have d8:Function.Injective rr:=λi j hij=>by
  by_contra hne;have h1:=V i i;rw[if_pos rfl,hij] at h1;have h2:=V j i;rw[if_neg hne] at h2;have hinv:u i=(u i)⁻¹:=h1.symm.trans h2;have hsq:u i^2=1:=(by rw[ZC];conv_rhs=>rw[<-ZH (u i)];rw[<-hinv]);exact b4 i (Zt.mp (Q9.mp (Qe (Zr hsq) (Zr (d5 _)))))
 have b9:Function.Injective c6:=λi j hij=>d8 (by
  have h1:g*rr i*g⁻¹=g*rr j*g⁻¹:=(a8 i).trans ((Zv rr hij).trans (a8 j).symm)
  calc rr i=g⁻¹*(g*rr i*g⁻¹)*g:=by group
   _=g⁻¹*(g*rr j*g⁻¹)*g:=by rw[h1]
   _=rr j:=by group)
 let σ:Equiv.Perm (Fin 3):=Equiv.ofBijective c6 ⟨b9,Finite.injective_iff_surjective.mp b9⟩
 have d4 (i:Fin 3):∃ε:ℤˣ,E g (u i)=u (σ i)^(ε:ℤ):=by
  apply b0 (σ i) (E g (u i)) (λh=>b4 i ((E g).injective (h.trans (Zy _).symm)));intro j;have h1:g*rr (σ.symm j)*g⁻¹=rr j:=(by have:=a8 (σ.symm j);change g*rr (σ.symm j)*g⁻¹=rr (σ (σ.symm j)) at this;rwa[σ.apply_symm_apply] at this);rw[<-h1,Zw,Zw,Zx,YS,YS];change E g (E (rr (σ.symm j)) ((E g).symm (E g (u i))))=_;rw[MulEquiv.symm_apply_apply,V (σ.symm j) i];have b8:i=σ.symm j<->j=σ i:=⟨λh=>by rw[h,σ.apply_symm_apply],λh=>by rw[h,σ.symm_apply_apply]⟩;split_ifs with hA hB hB
  . rfl
  . exact(hB (b8.mp hA)).elim
  . exact(hA (b8.mpr hB)).elim
  . exact Zx (E g) (u i)
 exact⟨σ,λi=>Classical.choose (d4 i),λi=>Qj (d4 i)⟩
lemma Yp {E:Type*}[Group E][Qq E][Group.IsSolvable E](c9:Xd E)(L:∀p:ℕ,p.Prime->p∣Nat.card E->p=2\/p=3)(hO2:X1 E 2=⊥)(a3:Subgroup.centralizer ((X1 E 3:Qo E):Set E)≤X1 E 3)(x1:E)(c2:orderOf x1=9)(b0:Nat.card (Subgroup.centralizer ({x1}:Set E))≤9)(X:x1∉X1 E 3)(c3:¬(∀c:E,(∃k:ℕ,orderOf c=2^k)->c^2=1)):haveI:Fact (Qt 3):=⟨Z2⟩
 haveI:(X1 E 3).Normal:=X5 3;let Pbar:=X1 E 3;haveI:(X0 Pbar 3).Normal:=X9 Pbar 3;let U:=Pbar⧸X0 Pbar 3
 x1^3∈Pbar ∧
 Nat.card U=27 ∧
 (∀h:E,(∀p:Pbar,p⁻¹*MulAut.conjNormal h p∈X0 Pbar 3)->h∈Pbar) ∧
 ∃u:Fin 3->U,
  (∀a:Fin 3->ZMod 3,u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val=1->a=0) ∧
  (QuotientGroup.mk' (X0 Pbar 3) (MulAut.conjNormal x1 (Classical.choose (YQ (X0 Pbar 3) (u 0))))=u 1) ∧
  ∃(actU:E→*Qp U),
   (∀h:E,∀p:Pbar,actU h (QuotientGroup.mk' (X0 Pbar 3) p) =
    QuotientGroup.mk' (X0 Pbar 3) (MulAut.conjNormal h p)) ∧
   actU x1 (u 0)=u 1/\actU x1 (u 1)=u 2/\actU x1 (u 2)=u 0 ∧
   (∃s:Fin 3->E,
    (∀i,∃k,orderOf (s i)=2^k) ∧
    (actU (s 0) (u 0)=u 0/\actU (s 0) (u 1)=(u 1)⁻¹/\actU (s 0) (u 2)=(u 2)⁻¹) ∧
    (actU (s 1) (u 0)=(u 0)⁻¹/\actU (s 1) (u 1)=u 1/\actU (s 1) (u 2)=(u 2)⁻¹) ∧
    (actU (s 2) (u 0)=(u 0)⁻¹/\actU (s 2) (u 1)=(u 1)⁻¹/\actU (s 2) (u 2)=u 2)) ∧
   (∀h:E,∃σ:Equiv.Perm (Fin 3),∃ε:Fin 3->ℤˣ,
    ∀i:Fin 3,actU h (u i)=u (σ i)^(ε i:ℤ)):=by
 classical
 haveI:Fact (Qt 2):=⟨Z3⟩;haveI:Fact (Qt 3):=⟨Z2⟩;let Pbar:=X1 E 3;haveI:Pbar.Normal:=X5 3;let Φ:=X0 Pbar 3;haveI:Φ.Normal:=X9 Pbar 3;let U:=Pbar⧸Φ;let f8:=QuotientGroup.mk' Φ;have b4:∀a b:U,a*b=b*a:=Xi 3;have f9:∀u:U,u^3=1:=Xa 3;let actU:=Xl Pbar;have a1 (h:E) (p:Pbar):actU h (f8 p)=f8 (MulAut.conjNormal h p):=Yo Pbar h p
 obtain⟨_,b1,b8,_,_,_,_⟩ :=
  XS L a3 x1 c2 b0 X
 have b5:Nat.card U=27 :=
  Yn c9 L a3 x1 c2 b0 X c3
 let a8:=E⧸Pbar;let qP:=QuotientGroup.mk' Pbar;haveI:Qq a8:=Fintype.ofFinite a8;let W:a8:=qP x1
 have g0:orderOf W=3:=by
  have h3:W^3=1:=(YP (x1^3)).mpr b8
  exact((Q7 Z2).mp (Zr h3)).resolve_left
   (λh1=>X ((YP x1).mp (Zt.mp h1)))
 have g3:W^3=1:=g0▸Zu W;let d6:=X1 a8 2;haveI:d6.Normal:=X5 2
 obtain⟨Y,g6,r0,r1,r2,J,a0,e4,_,
  e6,e7,e8,c4,b9,c0,c1,a5,a6,b2,c5,a9⟩ :=
  Yu L a3 x1 c2 b0 X b5
 let e0:=Y r0;let e1:=Y r1;let e2:=Y r2;let ay:=Y W;have d0:e0≠1:=λh=>c4 (a0 (h.trans (Zy Y).symm));have b6:e0^2=1:=by dsimp[e0];rw[<-Zz,b9,Zy]
 have b7:e1^2=1:=by dsimp[e1];rw[<-Zz,c0,Zy]
 have d1:e2^2=1:=by dsimp[e2];rw[<-Zz,c1,Zy]
 have d7:e0*e1=e1*e0:=by dsimp[e0,e1];rw[<-Zw,<-Zw,b2]
 have d2:e2=e0*e1:=by
  have h1:e0*e1*e2=1:=(by dsimp[e0,e1,e2];rw[<-Zw,<-Zw,c5,Zy]);have h2:(e0*e1)^2=1:=by rw[(show Qs e0 e1 from d7).mul_pow,b6,b7,ZF]
  calc e2=(e0*e1)*(e0*e1*e2):=by rw[<-ZA,<-ZC,h2,ZF]
   _=e0*e1:=by rw[h1,ZG]
 have g4:ay^3=1:=by dsimp[ay];rw[<-Zz,g3,Zy]
 have d3:ay*e0=e1*ay:=by dsimp[ay,e0,e1];rw[<-Zw,<-Zw,a5];apply Zv Y;change W*r0=(W*r0*W⁻¹)*W;group
 have d4:ay*e1=e2*ay:=by dsimp[ay,e1,e2];rw[<-Zw,<-Zw,a5,a6];apply Zv Y;change W*(W*r0*W⁻¹)=(W^2*r0*(W^2)⁻¹)*W;rw[ZC];group
 have d5:ay*e2=e0*ay:=by
  dsimp[ay,e0,e2];rw[<-Zw,<-Zw,a6];apply Zv Y;change W*(W^2*r0*(W^2)⁻¹)=r0*W;have d8:W^3=W^2*W:=by rw[ZD]
  calc W*(W^2*r0*(W^2)⁻¹)=W^3*r0*(W^2)⁻¹:=by rw[ZE];group
   _=r0*(W^2)⁻¹*W^3:=by rw[g3];group
   _=r0*W:=by rw[d8];group
 obtain⟨u,a2,a7,c6,c7,c8⟩ :=
  Yy b4 f9 b5 e0 e1 e2 ay d0 b6 b7 d1 d7 d2 g4 d3 d4 d5
 have a4 :=
  Yx b4 f9 b5 Y a0 g6 e4 d6 W r0 r1 r2
   e6 e7 e8 a5 a6 a9 u a2 c6 c7 c8
 have V (r:a8) (hr2:r^2=1):∃s:E,(∃k:ℕ,orderOf s=2^k)/\qP s=r:=by
  obtain⟨h,hh⟩:=YQ Pbar r
  have g5:∃k m:ℕ,orderOf h=2^k*3^m:=by
   have g7:∀n:ℕ,n≠0->(∀p:ℕ,p.Prime->p∣n->p=2\/p=3)->∃k m:ℕ,n=2^k*3^m:=λn=>by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
     intro hn hp;by_cases h1:n=1
     . exact⟨0,0,by simp[h1]⟩
     . rcases hp n.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd n) with h2|h3
       . obtain⟨q,hq⟩:=h2▸Nat.minFac_dvd n
         have d9:q≠0:=(by rintro rfl;exact hn (by simpa using hq));obtain⟨k,m,b3⟩:=ih q (by omega) d9 (λp hp' hpd=>hp p hp' (hq▸dvd_mul_of_dvd_right hpd 2));exact⟨k+1,m,by rw[hq,b3,ZE];ring⟩
       . obtain⟨q,hq⟩:=h3▸Nat.minFac_dvd n
         have d9:q≠0:=(by rintro rfl;exact hn (by simpa using hq));obtain⟨k,m,b3⟩:=ih q (by omega) d9 (λp hp' hpd=>hp p hp' (hq▸dvd_mul_of_dvd_right hpd 3));exact⟨k,m+1,by rw[hq,b3,ZE];ring⟩
   exact g7 (orderOf h) (orderOf_pos h).ne' (λp hp hpd=>L p hp (hpd.trans (ZX h)))
  obtain⟨k,m,b3⟩:=g5;refine⟨h^(3^m),⟨k,?_⟩,?_⟩
  . rw[orderOf_pow_of_dvd (pow_ne_zero m (by decide)) (b3▸dvd_mul_left (3^m) (2^k)),b3,
     Nat.mul_div_cancel _ (pow_pos (by decide:0<3) m)]
  . rw[Zz,hh]
    have hodd:3^m % 2=1:=by
     clear b3
     induction m with
     | zero=>rfl
     | succ m ih=>rw[ZD,Nat.mul_mod,ih]
    have hdiv:=Qb (3^m) 2
    conv_lhs=>rw[<-hdiv,ZM,ZO,hr2,ZZ,ZF,hodd,ZN]
 obtain⟨s0,e9,f0⟩:=V r0 b9;obtain⟨s1,f1,f4⟩:=V r1 c0;obtain⟨s2,f6,f7⟩:=V r2 c1;let s:Fin 3->E:=λi=>match i with | 0=>s0|1=>s1|2=>s2;refine⟨b8,b5,b1,u,a2,?_,actU,a1,?_,?_,?_,⟨s,?_,?_,?_,?_⟩,?_⟩
 . have g8:=Qj (YQ Φ (u 0))
   rw[<-a1 x1,g8,<-J x1];exact a7.1
 . rw[<-J x1];exact a7.1
 . rw[<-J x1];exact a7.2.1
 . rw[<-J x1];exact a7.2.2
 . intro i;fin_cases i;exact e9;exact f1;exact f6
 . have hq:actU s0=e0:=by rw[<-J s0,f0]
   rw[hq];exact c6
 . have hq:actU s1=e1:=by rw[<-J s1,f4]
   rw[hq];exact c7
 . have hq:actU s2=e2:=by rw[<-J s2,f7]
   rw[hq];exact c8
 . intro h;rw[<-J h];exact a4 (qP h)
end Branch2_2B
section Branch2_3
lemma X4:(1:ZMod 3).val=1:=rfl
lemma X8:(2:ZMod 3).val=2:=rfl
lemma Xr:(-1:ZMod 3).val=2:=rfl
lemma Xq:(-2:ZMod 3).val=1:=rfl
lemma XW {H V:Type*}[Group H][Finite H][CommGroup V][Finite V][Qr V](act:H→*Qp V)(c3:∀v:V,v^5=1)(b5:Function.Injective act)(b6:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(P:Qo H)[hPn:P.Normal](p:Fin 3->H)(J:∀i,p i∈P)(b3:∀i,p i^3=1)(a2:∀a∈P,∀b∈P,a*b=b*a)(b4:Nat.card P=27)(b0:∀a:Fin 3->ZMod 3,p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1->a=0):∃K:Qo P,Nat.card K=9/\∃v:V,v≠1/\∀k∈K,act k.1 v=v:=by
 classical
 haveI:Qq P:=Fintype.ofFinite P;have Y (a b:H) (w:V):act (a*b) w=act a (act b w):=by rw[Zw];rfl
 have c4:∀v:V,(∀g∈P,act g v=v)->v=1:=by
  let S:Qo V :=
   { carrier:={v|∀g∈P,act g v=v}
     one_mem':=λ_ _=>Zy _
     mul_mem':=λ{a b} ha hb g hg=>by rw[Zw,ha g hg,hb g hg]
     inv_mem':=λ{a} ha g hg=>by rw[Zx,ha g hg] }
  have c0:∀h:H,∀v∈S,act h v∈S:=λh v hv g hg=>by
   have hg':h⁻¹*g*h∈P:=(by simpa[ZL] using hPn.conj_mem g hg h⁻¹);have h1:g*h=h*(h⁻¹*g*h):=(by group);rw[<-Y,h1,Y,hv _ hg']
  rcases b6 S c0 with hbot|htop
  . intro v hv;exact Zp.mp (hbot▸(hv:v∈S))
  . exfalso
    haveI:Qr P:=Zd.mp (by omega);obtain⟨g,hg1⟩:=exists_ne (1:P);apply hg1;apply YR;apply b5;ext v;rw[OneMemClass.coe_one,Zy,YT];exact(htop.symm▸YX v:v∈S) g.1 g.2
 let W:(Fin 3->ZMod 3)->P:=λa =>
  ⟨p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val,
   P.mul_mem (P.mul_mem (P.pow_mem (J 0) _) (P.pow_mem (J 1) _)) (P.pow_mem (J 2) _)⟩
 have X (i:Fin 3) (x y:ZMod 3):p i^(x+y).val=p i^x.val*p i^y.val:=by
  rw[<-ZM]
  have h1:∀n:ℕ,p i^n=p i^(n % 3):=λn=>by
   have hdiv:=Qb n 3
   conv_lhs=>rw[<-hdiv,ZM,ZO,b3 i,ZZ,ZF]
  rw[h1 (x.val+y.val),ZMod.val_add]
 have a0 (a b:Fin 3->ZMod 3):W (a+b)=W a*W b:=by
  apply YR
  change p 0^(a 0+b 0).val*p 1^(a 1+b 1).val*p 2^(a 2+b 2).val =
   (p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val) *
   (p 0^(b 0).val*p 1^(b 1).val*p 2^(b 2).val)
  rw[X,X,X];have c9:=a2 _ (P.pow_mem (J 1) (a 1).val) _ (P.pow_mem (J 0) (b 0).val);have d0:=a2 _ (P.pow_mem (J 2) (a 2).val) _ (P.pow_mem (J 0) (b 0).val);have d1:=a2 _ (P.pow_mem (J 2) (a 2).val) _ (P.pow_mem (J 1) (b 1).val)
  calc p 0^(a 0).val*p 0^(b 0).val*(p 1^(a 1).val*p 1^(b 1).val)*(p 2^(a 2).val*p 2^(b 2).val)=p 0^(a 0).val*(p 0^(b 0).val*p 1^(a 1).val)*p 1^(b 1).val*p 2^(a 2).val*p 2^(b 2).val:=by group
   _=p 0^(a 0).val*(p 1^(a 1).val*p 0^(b 0).val) *
    (p 1^(b 1).val*p 2^(a 2).val)*p 2^(b 2).val:=by rw[<-c9];group
   _=p 0^(a 0).val*p 1^(a 1).val*(p 0^(b 0).val*p 2^(a 2).val) *
    p 1^(b 1).val*p 2^(b 2).val:=by rw[<-d1];group
   _=p 0^(a 0).val*p 1^(a 1).val*(p 2^(a 2).val*p 0^(b 0).val) *
    p 1^(b 1).val*p 2^(b 2).val:=by rw[<-d0]
   _=(p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val) *
    (p 0^(b 0).val*p 1^(b 1).val*p 2^(b 2).val):=by group
 have a3:Function.Injective W:=λa b hab=>by
  have h0:W (a-b)=1:=(by have h1:=a0 (a-b) b;rw[sub_add_cancel,hab] at h1;exact mul_right_cancel (b:=W b) (by simpa using h1.symm));exact sub_eq_zero.mp (b0 (a-b) (Zv Subtype.val h0))
 have b1:Function.Bijective W :=
  ⟨a3,Finite.injective_iff_surjective_of_equiv
   (Fintype.equivOfCardEq (by
    have c5:Fintype.card P=27:=by rw[<-Z5];exact b4
    rw[c5];decide:Fintype.card (Fin 3->ZMod 3)=Fintype.card P)) |>.mp a3⟩
 let E:(Fin 3->ZMod 3)≃P:=Equiv.ofBijective W b1;let U (c a:Fin 3->ZMod 3):ZMod 3:=c 0*a 0+c 1*a 1+c 2*a 2
 let L (c:Fin 3->ZMod 3):Qo P :=
  { carrier:={x|U c (E.symm x)=0}
    one_mem':=by
     have h0:E.symm 1=0:=(by apply E.injective;rw[E.apply_symm_apply];apply YR;simp[E,W]);change U c (E.symm 1)=0;rw[h0];simp[U]
    mul_mem':=λ{x y} hx hy=>by
     have c6:E.symm (x*y)=E.symm x+E.symm y:=by
      apply E.injective;rw[E.apply_symm_apply];symm
      change W (E.symm x+E.symm y)=x*y;rw[a0];exact congrArg₂ (·*·) (E.apply_symm_apply x) (E.apply_symm_apply y)
     change U c (E.symm (x*y))=0;rw[c6];have hx':U c (E.symm x)=0:=hx;have hy':U c (E.symm y)=0:=hy;dsimp[U] at hx' hy' ⊢
     calc c 0*(E.symm x 0+E.symm y 0)+c 1*(E.symm x 1+E.symm y 1)+c 2*(E.symm x 2+E.symm y 2)=(c 0*E.symm x 0+c 1*E.symm x 1+c 2*E.symm x 2)+(c 0*E.symm y 0+c 1*E.symm y 1+c 2*E.symm y 2):=by ring
      _=0:=by rw[hx',hy',add_zero]
    inv_mem':=λ{x} hx=>by
     have c7:E.symm x⁻¹ = -E.symm x:=by
      apply E.injective;rw[E.apply_symm_apply];symm
      have h0:W (-E.symm x)*W (E.symm x)=1:=(by rw[<-a0,neg_add_cancel];apply YR;simp[W]);have h1:W (E.symm x)=x:=E.apply_symm_apply x;rw[h1] at h0;exact ZV h0
     change U c (E.symm x⁻¹)=0;rw[c7];have hx':U c (E.symm x)=0:=hx;dsimp[U] at hx' ⊢
     calc c 0*-E.symm x 0+c 1*-E.symm x 1+c 2*-E.symm x 2 = -(c 0*E.symm x 0+c 1*E.symm x 1+c 2*E.symm x 2):=by ring
      _=0:=by rw[hx',neg_zero] }
 have a5 (c:Fin 3->ZMod 3) (hc:c≠0) :
  (Finset.univ.filter (λa:Fin 3->ZMod 3=>U c a=0)).card=9:=by
  revert c hc;decide
 have b2 (a:Fin 3->ZMod 3) (ha:a≠0) :
  (Finset.univ.filter (λc:Fin 3->ZMod 3=>c≠0/\U c a=0)).card=8:=by
  revert a ha;decide
 have a4:(Finset.univ.filter (λc:Fin 3->ZMod 3=>c≠0/\U c 0=0)).card=26:=by decide
 obtain⟨v,d4⟩:=exists_ne (1:V);let a1 (c:Fin 3->ZMod 3):V:=∏ x∈Finset.univ.filter (λx:P=>U c (E.symm x)=0),act x.1 v
 have a6 (c:Fin 3->ZMod 3) (k:P) (hk:k∈L c):act k.1 (a1 c)=a1 c:=by
  dsimp[a1];rw[map_prod];let S:=Finset.univ.filter (λx:P=>U c (E.symm x)=0);have hmem:∀x,x∈S<->x∈L c:=λx=>by simp[S,L]
  refine Finset.prod_bij (λx _=>k*x) (λx hx=>(hmem _).mpr ((L c).mul_mem hk ((hmem x).mp hx)))
   (λa _ b _ h=>mul_left_cancel h)
   (λy hy=>⟨k⁻¹*y,(hmem _).mpr ((L c).mul_mem ((L c).inv_mem hk) ((hmem y).mp hy)),by group⟩)
   (λx _=>(Y k.1 x.1 v).symm)
 by_contra! hall
 have a7:∀c:Fin 3->ZMod 3,c≠0->a1 c=1:=λc hc=>by
  have b7:Nat.card (L c)=9:=by
   have he:L c≃{a:Fin 3->ZMod 3 // U c a=0} :=
    { toFun:=λx=>⟨E.symm x.1,x.2⟩
      invFun:=λa=>⟨E a.1,by change U c (E.symm (E a.1))=0;rw[E.symm_apply_apply];exact a.2⟩
      left_inv:=λx=>YR (E.apply_symm_apply x.1)
      right_inv:=λa=>YR (E.symm_apply_apply a.1) }
   rw[Qc he,Z5,Fintype.card_subtype];exact a5 c hc
  by_contra hne;obtain⟨k,hk,c8⟩:=hall (L c) b7 (a1 c) hne;exact c8 (a6 c k hk)
 have a8:∏ c∈Finset.univ.filter (λc:Fin 3->ZMod 3=>c≠0),a1 c=1 :=
  Finset.prod_eq_one λc hc=>a7 c (Finset.mem_filter.mp hc).2
 have c1:∏ c∈Finset.univ.filter (λc:Fin 3->ZMod 3=>c≠0),a1 c =
  ∏ x:P,(act x.1 v)^(Finset.univ.filter (λc:Fin 3->ZMod 3=>c≠0/\U c (E.symm x)=0)).card:=by
  dsimp[a1]
  trans ∏ c∈Finset.univ.filter (λc:Fin 3->ZMod 3=>c≠0),
   ∏ x:P,if U c (E.symm x)=0 then act x.1 v else 1
  . refine Finset.prod_congr rfl λc _=>(Finset.prod_filter (λx:P=>U c (E.symm x)=0) (λx:P=>act x.1 v))
  . rw[Finset.prod_comm]
    refine Finset.prod_congr rfl λx _=>?_;rw[<-Finset.prod_filter,Finset.prod_const];congr 1;congr 1;ext c;simp[and_comm]
 have a9:∏ x:P,act x.1 v=1:=by
  apply c4;intro g hg;rw[map_prod]
  exact Finset.prod_bij (λx _=>⟨g,hg⟩*x) (λ_ _=>Qi _)
   (λa _ b _ h=>mul_left_cancel h)
   (λy _=>⟨⟨g,hg⟩⁻¹*y,Qi _,by group⟩)
   (λx _=>(Y g x.1 v).symm)
 have c2:∏ x:P,(act x.1 v)^(Finset.univ.filter (λc:Fin 3->ZMod 3=>c≠0/\U c (E.symm x)=0)).card =
  v^18:=by
  have b8:∏ x:P,(act x.1 v)^(Finset.univ.filter (λc:Fin 3->ZMod 3=>c≠0/\U c (E.symm x)=0)).card =
   (act (1:P).1 v)^26*∏ x∈Finset.univ.erase (1:P),(act x.1 v)^8:=by
   rw[<-Finset.mul_prod_erase Finset.univ _ (Qi (1:P))];congr 1
   . have h0:E.symm 1=0:=by apply E.injective;rw[E.apply_symm_apply];apply YR;simp[E,W]
     rw[h0,a4]
   . refine Finset.prod_congr rfl λx hx=>?_
     have hx1:x≠1:=(Finset.mem_erase.mp hx).1
     have d2:E.symm x≠0:=λh0=>hx1 (by
      have:E (E.symm x)=E 0:=Zv E h0
      rw[E.apply_symm_apply] at this;rw[this];apply YR;simp[E,W])
     rw[b2 _ d2]
  rw[b8,Finset.prod_pow];have b9:∏ x∈Finset.univ.erase (1:P),act x.1 v=v⁻¹:=(by have h1:=Finset.mul_prod_erase Finset.univ (λx:P=>act x.1 v) (Qi (1:P));rw[a9,OneMemClass.coe_one,Zy,YT] at h1;exact ZU h1);rw[b9,OneMemClass.coe_one,Zy,YT,Q6];rw[show (26:ℕ)=18+8 by rfl,ZM,ZA,ZH,ZG]
 rw[c1,c2] at a8
 have d3:v^3=1:=by rw[show (18:ℕ)=5*3+3 by rfl,ZM,ZO,c3 v,ZZ,ZF] at a8;exact a8
 exact d4 (Zt.mp (Q9.mp (Qe (Zr d3) (Zr (c3 v)))))
lemma Yb {H:Type*}[Group H](p:Fin 3->H)(J:∀i,p i^3=1)(E:∀a:Fin 3->ZMod 3,p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1->a=0)(i:Fin 3)(a b:ZMod 3)(h:p i^a.val=p i^b.val):a=b:=by
 have h0:p i^(a-b).val=1:=by
  have h1:∀n:ℕ,p i^n=p i^(n % 3):=λn=>by
   have hdiv:=Qb n 3
   conv_lhs=>rw[<-hdiv,ZM,ZO,J i,ZZ,ZF]
  have hsum:p i^(a-b).val*p i^b.val=p i^a.val:=(by rw[<-ZM,h1 ((a-b).val+b.val),<-ZMod.val_add,sub_add_cancel]);rw[h] at hsum;exact mul_right_cancel (b:=p i^b.val) (by simpa using hsum)
 let f:Fin 3->ZMod 3:=λj=>if j=i then a-b else 0
 have hf:p 0^(f 0).val*p 1^(f 1).val*p 2^(f 2).val=1:=by fin_cases i<;>simpa[f] using h0
 have:f i=0:=congrFun (E f hf) i;simp only[f,ite_true] at this;exact sub_eq_zero.mp this
lemma YK {H V:Type*}[Group H][Qq H][CommGroup V][Qq V](act:H→*Qp V)(J:Function.Injective act)(L:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(P:Qo H)[hPn:P.Normal](hP_card:Nat.card P=27):∀v:V,(∀g∈P,act g v=v)->v=1:=by
 have E (a b:H) (w:V):act (a*b) w=act a (act b w):=by rw[Zw];rfl
 let S:Qo V :=
  { carrier:={v|∀g∈P,act g v=v}
    one_mem':=λ_ _=>Zy _
    mul_mem':=λ{a b} ha hb g hg=>by rw[Zw,ha g hg,hb g hg]
    inv_mem':=λ{a} ha g hg=>by rw[Zx,ha g hg] }
 have U:∀h:H,∀v∈S,act h v∈S:=λh v hv g hg=>by
  have hg':h⁻¹*g*h∈P:=(by simpa[ZL] using hPn.conj_mem g hg h⁻¹);have h1:g*h=h*(h⁻¹*g*h):=(by group);rw[<-E,h1,E,hv _ hg']
 rcases L S U with hbot|htop
 . intro v hv;exact Zp.mp (hbot▸(hv:v∈S))
 . exfalso
   haveI:Qr P:=Zd.mp (by omega);obtain⟨g,hg1⟩:=exists_ne (1:P);apply hg1;apply YR;apply J;ext v;rw[OneMemClass.coe_one,Zy,YT];exact(htop.symm▸YX v:v∈S) g.1 g.2
lemma XP {H:Type*}[Group H](P:Qo H)(p:Fin 3->H)(E:∀i,p i∈P)(V:∀i,p i^3=1)(J:∀a∈P,∀b∈P,a*b=b*a)(U:∀a:Fin 3->ZMod 3,p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1->a=0){a b:Fin 3->ZMod 3}(W:p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=p 0^(b 0).val*p 1^(b 1).val*p 2^(b 2).val):a=b:=by
 have L (i:Fin 3) (x y:ZMod 3):p i^(x+y).val=p i^x.val*p i^y.val:=by
  rw[<-ZM]
  have hm:∀n:ℕ,p i^n=p i^(n % 3):=λn=>by
   have hdiv:=Qb n 3
   conv_lhs=>rw[<-hdiv,ZM,ZO,V i,ZZ,ZF]
  rw[hm (x.val+y.val),ZMod.val_add]
 have hsub:p 0^(a 0-b 0).val*p 1^(a 1-b 1).val*p 2^(a 2-b 2).val=1:=by
  have hmul:(p 0^(a 0-b 0).val*p 1^(a 1-b 1).val*p 2^(a 2-b 2).val) *
   (p 0^(b 0).val*p 1^(b 1).val*p 2^(b 2).val) =
   p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val:=by
   have X:=J _ (P.pow_mem (E 1) (a 1-b 1).val) _ (P.pow_mem (E 0) (b 0).val);have Y:=J _ (P.pow_mem (E 2) (a 2-b 2).val) _ (P.pow_mem (E 0) (b 0).val);have a0:=J _ (P.pow_mem (E 2) (a 2-b 2).val) _ (P.pow_mem (E 1) (b 1).val);have a1:a 0=(a 0-b 0)+b 0:=(by ring);have ha1:a 1=(a 1-b 1)+b 1:=(by ring);have ha2:a 2=(a 2-b 2)+b 2:=by ring
   conv_rhs=>rw[a1,ha1,ha2,L,L,L]
   calc p 0^(a 0-b 0).val*p 1^(a 1-b 1).val*p 2^(a 2-b 2).val*(p 0^(b 0).val*p 1^(b 1).val*p 2^(b 2).val)=p 0^(a 0-b 0).val*p 1^(a 1-b 1).val*(p 2^(a 2-b 2).val*p 0^(b 0).val)*p 1^(b 1).val*p 2^(b 2).val:=by group
    _=p 0^(a 0-b 0).val*(p 1^(a 1-b 1).val*p 0^(b 0).val) *
     (p 2^(a 2-b 2).val*p 1^(b 1).val)*p 2^(b 2).val:=by rw[Y];group
    _=p 0^(a 0-b 0).val*p 0^(b 0).val *
     (p 1^(a 1-b 1).val*p 1^(b 1).val) *
     (p 2^(a 2-b 2).val*p 2^(b 2).val):=by rw[X,a0];group
  rw[W] at hmul;exact mul_right_cancel (b:=p 0^(b 0).val*p 1^(b 1).val*p 2^(b 2).val) (by simpa using hmul)
 exact sub_eq_zero.mp (U (a-b) hsub)
lemma Y8 {H V:Type*}[Group H][Qq H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(E:H)(a8:∀v:V,v^5=1)(Y:Function.Injective act)(a0:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(hox:orderOf E=9)(a4:Nat.card (Subgroup.centralizer ({E}:Set H))≤9)(c2:∀v:V,act E v=v->v=1)(a9:∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2)(N:Qo H)[hNn:N.Normal](c3:IsPGroup 2 N)(P:Qo H)[hPn:P.Normal](p:Fin 3->H)(W:∀i,p i∈P)(X:∀i,p i^3=1)(hP_comm:∀a∈P,∀b∈P,a*b=b*a)(L:Nat.card P=27)(a2:∀a:Fin 3->ZMod 3,p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1->a=0)(hx_p0:E*p 0*E⁻¹=p 1)(hx_p1:E*p 1*E⁻¹=p 2)(hx_p2:E*p 2*E⁻¹=p 0)(b5:E^3=p 0*p 1*p 2)(hPN_comm:∀g∈P,∀n∈N,g*n=n*g)(hPN_inf:P⊓N=⊥)(t:Fin 3->H)(ht0:t 0*p 0*(t 0)⁻¹=p 0/\t 0*p 1*(t 0)⁻¹=(p 1)⁻¹/\t 0*p 2*(t 0)⁻¹=(p 2)⁻¹)(ht1:t 1*p 0*(t 1)⁻¹=(p 0)⁻¹/\t 1*p 1*(t 1)⁻¹=p 1/\t 1*p 2*(t 1)⁻¹=(p 2)⁻¹)(ht2:t 2*p 0*(t 2)⁻¹=(p 0)⁻¹/\t 2*p 1*(t 2)⁻¹=(p 1)⁻¹/\t 2*p 2*(t 2)⁻¹=p 2)(hH_monomial:∀g:H,∃σ:Equiv.Perm (Fin 3),∃ε:Fin 3->ℤˣ,∀i:Fin 3,g*p i*g⁻¹=p (σ i)^(ε i:ℤ))(b0:∀g:H,(∀i:Fin 3,g*p i*g⁻¹=p i)->g∈P⊔N)(K:Qo P)(b7:Nat.card K=9)(c4:⟨E^3,b5.symm▸P.mul_mem (P.mul_mem (W 0) (W 1)) (W 2)⟩∈K)(b4:∃v:V,v≠1/\∀k∈K,act k.1 v=v)(b1:∀c:H,(∃k:ℕ,orderOf c=2^k)->(∀k∈K,(⟨c*k.1*c⁻¹,hPn.conj_mem k.1 k.2 c⟩:P)∈K)->∀i:Fin 3,c^2*p i*(c^2)⁻¹=p i):False:=by
 classical
 haveI:Qq P:=Fintype.ofFinite P;have J (a b:H) (w:V):act (a*b) w=act a (act b w):=by rw[Zw];rfl
 have b2 (i:Fin 3):(p i)⁻¹=p i^2:=ZS (by rw[<-ZE,X i])
 have hp_zpow (i:Fin 3) (u:ℤˣ):p i^(u:ℤ)=p i^(if (u:ℤ)=1 then 1 else 2):=by
  rcases X3 u with h|h
  . simp[h]
  . simp[h,b2 i]
 have hp_unique:=Yb p X a2;have b8:=YK act Y a0 P L;by_cases hNbot:N=⊥
 . obtain⟨v,a7,b3⟩:=b4
   obtain⟨c,⟨k,hck⟩,hcv⟩:=a9 v a7
   have a5:∀u∈K,(⟨c*u.1*c⁻¹,hPn.conj_mem u.1 u.2 c⟩:P)∈K:=by
    let U:Qo P :=
     { carrier:={u|act u.1 v=v}
       one_mem':=by simp
       mul_mem':=λ{a b} ha hb=>by change act (a.1*b.1) v=v;rw[J,hb,ha]
       inv_mem':=λ{a} ha=>by
        change act a.1⁻¹ v=v;have:=Zv (act a.1⁻¹) ha
        rw[<-J,ZI,Zy,YT] at this;exact this.symm }
    have a6:K≤U:=λu hu=>b3 u hu
    have a3:U≠⊤:=λhtop=>a7 (b8 v λg hg=>by
     have hm:(⟨g,hg⟩:P)∈U:=htop.symm▸YX _
     exact hm)
    have b9:K=U:=by
     have hd:=U.card_subgroup_dvd_card;rw[L] at hd;have h9le:9≤Nat.card U:=b7▸Zj a6;obtain⟨r,_,hr⟩:=(Q8 Nat.prime_three (m:=3)).mp hd;interval_cases r<;>try omega
     . exact YZ a6 (by rw[hr,b7];norm_num)
     . exfalso;exact a3 (Zi _ (by rw[hr,L];norm_num))
    intro u hu;rw[b9];change act (c*u.1*c⁻¹) v=v
    have h2:(act (c*u.1*c⁻¹) v)^2=v^2:=by
     calc (act (c*u.1*c⁻¹) v)^2=act (c*u.1*c⁻¹) (v^2):=(Zz _ _ 2).symm
      _=act (c*u.1*c⁻¹) (act c v):=by rw[hcv]
      _=act c (act u.1 v):=by rw[<-J,show c*u.1*c⁻¹*c=c*u.1 by group,J]
      _=v^2:=by rw[b3 u hu,hcv]
    have h3:=Zv (λw:V=>w^3) h2;rw[<-ZO,<-ZO,show 2*3=5+1 by rfl,ZM,ZM,a8 _,a8 _,ZF,ZF,ZN,ZN] at h3;exact h3
   have a1:c^2∈P⊔N:=b0 (c^2) (b1 c ⟨k,hck⟩ a5);rw[hNbot,sup_bot_eq] at a1
   have b6:c^2=1:=by
    have c5:orderOf (c^2)∣27:=by have:=ZX (⟨c^2,a1⟩:P);rwa[Ze,L] at this
    have c6:orderOf (c^2)∣2^k:=Zr (by
     have c0:c^(2^k)=1:=hck▸Zu c
     rw[<-ZO,ZB,ZO,c0,ZZ])
    have hcop:Qu 27 (2^k):=(by decide:Qu 27 2).pow_right k;exact Zt.mp (Q9.mp (hcop▸Qe c5 c6))
   have h4:v^4=v:=by
    calc v^4=(v^2)^2:=by rw[<-ZO]
     _=act c (act c v):=by rw[hcv,Zz,hcv]
     _=act (c^2) v:=by rw[ZC,J]
     _=v:=by rw[b6,Zy];rfl
   have c7:v^3=1:=(by apply mul_left_cancel (a:=v);rw[<-ZE,show 3+1=4 by rfl,h4,ZG]);exact a7 (Zt.mp (Q9.mp (Qe (Zr c7) (Zr (a8 v)))))
 . obtain⟨v,a7,b3⟩:=b4
   have c1:=Ye act E a8 Y a0 hox a4 c2 N c3 hNbot;exact a7 (c1 v (b3 _ c4))
lemma XY {H:Type*}[Group H][Qq H](P:Qo H)(p:Fin 3->H)(W:∀i,p i∈P)(U:∀i,p i^3=1)(a1:∀a∈P,∀b∈P,a*b=b*a)(X:∀a:Fin 3->ZMod 3,p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1->a=0)(c:H)(k:ℕ)(hck:orderOf c=2^k)(E:Equiv.Perm (Fin 3))(Y:Fin 3->ℤˣ)(V:∀i:Fin 3,c*p i*c⁻¹=p (E i)^(Y i:ℤ)):E*E=1/\∀i:Fin 3,c^2*p i*(c^2)⁻¹=p i^((Y (E i)*Y i:ℤˣ):ℤ):=by
 classical
 have a4 (i:Fin 3):(p i)⁻¹=p i^2:=ZS (by rw[<-ZE,U i])
 have a2 (i:Fin 3) (u:ℤˣ):p i^(u:ℤ)=p i^(if (u:ℤ)=1 then 1 else 2):=by
  rcases X3 u with h|h
  . simp[h]
  . simp[h,a4 i]
 have a0:∀n:ℕ,∀i:Fin 3,∃u:ℤˣ,c^n*p i*(c^n)⁻¹=p ((E^n) i)^(u:ℤ):=λn=>by
  induction n with
  | zero=>intro i;exact⟨1,by simp⟩
  | succ n ih =>
   intro i;obtain⟨u,hu⟩:=ih i;refine⟨Y ((E^n) i)*u,?_⟩;rw[ZE,ZE,Equiv.Perm.mul_apply]
   calc c*c^n*p i*(c*c^n)⁻¹=c*(c^n*p i*(c^n)⁻¹)*c⁻¹:=by group
    _=c*p ((E^n) i)^(u:ℤ)*c⁻¹:=by rw[hu]
    _=(c*p ((E^n) i)*c⁻¹)^(u:ℤ):=(conj_zpow (a:=c) (b:=p ((E^n) i)) (i:=(u:ℤ))).symm
    _=(p (E ((E^n) i))^(Y ((E^n) i):ℤ))^(u:ℤ):=by rw[V]
    _=p (E ((E^n) i))^((Y ((E^n) i)*u:ℤˣ):ℤ):=by rw[<-zpow_mul,Units.val_mul]
 have a5:E^(2^k)=1:=by
  ext i;obtain⟨u,hu⟩:=a0 (2^k) i;have b1:c^(2^k)=1:=hck▸Zu c;rw[b1,ZF,inv_one,ZG] at hu;by_contra hne
  have b2:p ((E^(2^k)) i)^(u:ℤ)≠p i:=by
   intro heq;rw[a2] at heq;obtain⟨j,hj⟩:∃j:Fin 3,(E^(2^k)) i=j:=⟨_,rfl⟩;rw[hj] at heq hne;have b3:j≠i:=λh=>hne (by simpa[h]);let kv:ZMod 3:=if (u:ℤ)=1 then 2 else 1
   have h1:p i*p j^kv.val=1:=by
    rcases X3 u with a3|a3
    . have a8:kv.val=2:=by simp only[kv,a3,ite_true];decide
      rw[a8,<-heq,a3];simp only[ite_true,ZN,<-ZE,U j]
    . have a8:kv.val=1:=by simp only[kv,a3,show (-1:ℤ)≠1 by decide,ite_false];decide
      rw[a8,<-heq,a3];simp only[show (-1:ℤ)≠1 by decide,ite_false,ZN,<-ZD,U j]
   let a:Fin 3->ZMod 3:=λm=>if m=i then 1 else if m=j then kv else 0;have b4:a i=1:=by simp[a]
   have hbad:p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1:=by
    have a9 (r s:Fin 3) (n:ℕ):p r*p s^n=p s^n*p r :=
     a1 _ (W r) _ (P.pow_mem (W s) n)
    have J:(1:ZMod 3).val=1:=(by decide);have L:(0:ZMod 3).val=0:=(by decide);fin_cases i<;>fin_cases j
    all_goals try exact(b3 rfl).elim
    . dsimp[a];rw[J,L,ZN,Q1,ZG];exact h1
    . dsimp[a];rw[J,L,ZN,Q1,ZG];exact h1
    . dsimp[a];rw[J,L,ZN,Q1,ZG,<-a9];exact h1
    . dsimp[a];rw[J,L,ZN,Q1,ZF];exact h1
    . dsimp[a];rw[J,L,ZN,Q1,ZG,<-a9];exact h1
    . dsimp[a];rw[J,L,ZN,Q1,ZF,<-a9];exact h1
   have:=congrFun (X a hbad) i;rw[b4] at this;exact(by decide:(1:ZMod 3)≠0) this
  exact b2 hu.symm
 have a7:E*E=1:=by
  have b5:orderOf E∣6:=(by have:=ZX E;rwa[Z5,Fintype.card_perm,Fintype.card_fin] at this);have b6:orderOf E∣2^k:=Zr a5
  have hd:orderOf E∣2:=by
   have hg:=Qe b5 b6;have hcop:Qu 3 (2^k):=(by decide:Qu 3 2).pow_right k
   have:Nat.gcd 6 (2^k)∣2:=by
    have h6:6=2*3:=rfl;have hdiv:Nat.gcd 6 (2^k)∣6:=Nat.gcd_dvd_left 6 (2^k);have b0:Nat.gcd 6 (2^k)∣2^k:=Nat.gcd_dvd_right 6 (2^k)
    have hnd3:¬3∣Nat.gcd 6 (2^k):=λh3=>by
     have b7:3∣Nat.gcd 3 (2^k):=Qe dvd_rfl (h3.trans b0);rw[hcop] at b7;omega
    have a6:Nat.gcd 6 (2^k)=1\/Nat.gcd 6 (2^k)=2\/Nat.gcd 6 (2^k)=3\/Nat.gcd 6 (2^k)=6:=(by have hle:=Qa (by decide) hdiv;have hpos:=Nat.gcd_pos_of_pos_left (2^k) (by decide:0<6);obtain⟨g0,b9⟩:∃g0,Nat.gcd 6 (2^k)=g0:=⟨_,rfl⟩;rw[b9] at hdiv hle hpos ⊢;interval_cases g0<;>simp_all);rcases a6 with h|h|h|h<;>simp_all
   exact hg.trans this
  rw[<-ZC];exact orderOf_dvd_iff_pow_eq_one.mp hd
 refine⟨a7,λi=>?_⟩;rw[ZC]
 calc c*c*p i*(c*c)⁻¹=c*(c*p i*c⁻¹)*c⁻¹:=by group
  _=c*p (E i)^(Y i:ℤ)*c⁻¹:=by rw[V i]
  _=(c*p (E i)*c⁻¹)^(Y i:ℤ):=(conj_zpow (a:=c) (b:=p (E i)) (i:=(Y i:ℤ))).symm
  _=(p (E (E i))^(Y (E i):ℤ))^(Y i:ℤ):=by rw[V (E i)]
  _=p i^((Y (E i)*Y i:ℤˣ):ℤ):=by
   have b8:E (E i)=i:=(by change(E*E) i=i;rw[a7];rfl);rw[b8,<-zpow_mul,Units.val_mul]
lemma Yi {H V:Type*}[Group H][CommGroup V](act:H→*Qp V)(P:Qo H)[hPn:P.Normal](g:H)(K:Qo P)(L:Nat.card K=9)(hv:∃v:V,v≠1/\∀k∈K,act k.1 v=v):∃K':Qo P,Nat.card K'=9/\(∀u:P,u∈K'<->(⟨g⁻¹*u.1*g,by simpa[ZL] using hPn.conj_mem u.1 u.2 g⁻¹⟩:P)∈K)/\(∃v:V,v≠1/\∀k∈K',act k.1 v=v):=by
 have E (a b:H) (w:V):act (a*b) w=act a (act b w):=by rw[Zw];rfl
 let U:Qp P:=MulAut.conjNormal g;let K':Qo P:=K.map U.toMonoidHom;refine⟨K',?_,λu=>?_,?_⟩
 . rw[Qc (Subgroup.equivMapOfInjective K U.toMonoidHom U.injective).symm.toEquiv]
   exact L
 . constructor
   . rintro⟨w,hw,hwu⟩
     have h1:(⟨g⁻¹*u.1*g,by simpa[ZL] using hPn.conj_mem u.1 u.2 g⁻¹⟩:P)=w :=
      Subtype.ext (by
       change g⁻¹*u.1*g=w.1;have J:g*w.1*g⁻¹=u.1:=Zv Subtype.val hwu
       rw[<-J];group)
     rwa[h1]
   . intro hu
     refine⟨⟨g⁻¹*u.1*g,by simpa[ZL] using hPn.conj_mem u.1 u.2 g⁻¹⟩,hu,YR (by
      change g*(g⁻¹*u.1*g)*g⁻¹=u.1;group)⟩
 . obtain⟨v,W,X⟩:=hv
   refine⟨act g v,λh0=>W ((act g).injective (h0.trans (Zy _).symm)),?_⟩;rintro _ ⟨w,hw,rfl⟩;change act (g*w.1*g⁻¹) (act g v)=act g v;rw[<-E,show g*w.1*g⁻¹*g=g*w.1 by group,E,X w hw]
lemma YE {H V:Type*}[Group H][Qq H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(E:H)(j7:∀v:V,v^5=1)(g9:Function.Injective act)(j0:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(hox:orderOf E=9)(f0:Nat.card (Subgroup.centralizer ({E}:Set H))≤9)(hCv:∀v:V,act E v=v->v=1)(j1:∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2)(N:Qo H)[hNn:N.Normal](m0:IsPGroup 2 N)(P:Qo H)[hPn:P.Normal](p:Fin 3->H)(U:∀i,p i∈P)(W:∀i,p i^3=1)(a1:∀a∈P,∀b∈P,a*b=b*a)(a6:Nat.card P=27)(a3:∀a:Fin 3->ZMod 3,p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1->a=0)(f1:E*p 0*E⁻¹=p 1)(f4:E*p 1*E⁻¹=p 2)(c8:E*p 2*E⁻¹=p 0)(j8:E^3=p 0*p 1*p 2)(b7:∀g∈P,∀n∈N,g*n=n*g)(f6:P⊓N=⊥)(t:Fin 3->H)(ht0:t 0*p 0*(t 0)⁻¹=p 0/\t 0*p 1*(t 0)⁻¹=(p 1)⁻¹/\t 0*p 2*(t 0)⁻¹=(p 2)⁻¹)(ht1:t 1*p 0*(t 1)⁻¹=(p 0)⁻¹/\t 1*p 1*(t 1)⁻¹=p 1/\t 1*p 2*(t 1)⁻¹=(p 2)⁻¹)(ht2:t 2*p 0*(t 2)⁻¹=(p 0)⁻¹/\t 2*p 1*(t 2)⁻¹=(p 1)⁻¹/\t 2*p 2*(t 2)⁻¹=p 2)(b8:∀g:H,∃σ:Equiv.Perm (Fin 3),∃ε:Fin 3->ℤˣ,∀i:Fin 3,g*p i*g⁻¹=p (σ i)^(ε i:ℤ))(j2:∀g:H,(∀i:Fin 3,g*p i*g⁻¹=p i)->g∈P⊔N)(K1:Qo P)(j9:Nat.card K1=9)(d0:(⟨p 1,U 1⟩:P)∈K1)(d1:(⟨p 2,U 2⟩:P)∈K1)(k0:∃v:V,v≠1/\∀k∈K1,act k.1 v=v):False:=by
 classical
 haveI:Qq P:=Fintype.ofFinite P;have J (a b:H) (w:V):act (a*b) w=act a (act b w):=by rw[Zw];rfl
 have d2 (i:Fin 3):(p i)⁻¹=p i^2:=ZS (by rw[<-ZE,W i])
 have c7 (i:Fin 3) (u:ℤˣ):p i^(u:ℤ)=p i^(if (u:ℤ)=1 then 1 else 2):=by
  rcases X3 u with h|h
  . simp[h]
  . simp[h,d2 i]
 have b2:=Yb p W a3;have l1:=YK act g9 j0 P a6;let pP (i:Fin 3):P:=⟨p i,U i⟩;have b6:=XY P p U W a1 a3;obtain⟨v1,e0,e4⟩:=k0;let v2:=act E v1;let v3:=act (E^2) v1
 have hK1_not0:pP 0∉K1:=λhp0_in=>by
  have m1:27≤Nat.card K1:=by
   let f:(Fin 3->ZMod 3)->K1:=λa =>
    ⟨pP 0^(a 0).val*pP 1^(a 1).val*pP 2^(a 2).val,
     K1.mul_mem (K1.mul_mem (K1.pow_mem hp0_in _) (K1.pow_mem d0 _)) (K1.pow_mem d1 _)⟩
   have hf:Function.Injective f:=λa b hab=>by
    have f7:p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val =
     p 0^(b 0).val*p 1^(b 1).val*p 2^(b 2).val:=Zv (λu:K1=>u.1.1) hab
    have j3 (i:Fin 3) (x y:ZMod 3):p i^(x+y).val=p i^x.val*p i^y.val:=by
     rw[<-ZM]
     have hm:∀n:ℕ,p i^n=p i^(n % 3):=λn=>by
      have hdiv:=Qb n 3
      conv_lhs=>rw[<-hdiv,ZM,ZO,W i,ZZ,ZF]
     rw[hm (x.val+y.val),ZMod.val_add]
    exact XP P p U W a1 a3 f7
   have hle:=Z6 f hf;rw[Nat.card_eq_fintype_card (α:=Fin 3->ZMod 3)] at hle;exact le_trans (by decide:27≤Fintype.card (Fin 3->ZMod 3)) hle
  rw[j9] at m1;omega
 have d3:Subgroup.closure ({pP 0,pP 1,pP 2}:Set P)=⊤:=by
  have hcard:27≤Nat.card (Subgroup.closure ({pP 0,pP 1,pP 2}:Set P)):=by
   let S:=Subgroup.closure ({pP 0,pP 1,pP 2}:Set P);have m2:pP 0∈S:=Zn (by simp);have m3:pP 1∈S:=Zn (by simp);have m4:pP 2∈S:=Zn (by simp)
   let f:(Fin 3->ZMod 3)->S:=λa =>
    ⟨pP 0^(a 0).val*pP 1^(a 1).val*pP 2^(a 2).val,
     S.mul_mem (S.mul_mem (S.pow_mem m2 _) (S.pow_mem m3 _)) (S.pow_mem m4 _)⟩
   have hf:Function.Injective f:=λa b hab=>by
    have f7:p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val =
     p 0^(b 0).val*p 1^(b 1).val*p 2^(b 2).val:=Zv (λu:S=>u.1.1) hab
    have j3 (i:Fin 3) (x y:ZMod 3):p i^(x+y).val=p i^x.val*p i^y.val:=by
     rw[<-ZM]
     have hm:∀n:ℕ,p i^n=p i^(n % 3):=λn=>by
      have hdiv:=Qb n 3
      conv_lhs=>rw[<-hdiv,ZM,ZO,W i,ZZ,ZF]
     rw[hm (x.val+y.val),ZMod.val_add]
    exact XP P p U W a1 a3 f7
   have hle:=Z6 f hf;rw[Nat.card_eq_fintype_card (α:=Fin 3->ZMod 3)] at hle;exact le_trans (by decide:27≤Fintype.card (Fin 3->ZMod 3)) hle
  exact Zi _ (Qf (a6▸Qa (by decide) (a6▸Subgroup.card_subgroup_dvd_card _)) (a6.symm▸hcard))
 have a4 (w:V) (h0w:act (p 0) w=w) (h1w:act (p 1) w=w) (h2w:act (p 2) w=w):w=1:=by
  apply l1 w;intro g hg
  let l2:Qo P :=
   { carrier:={u|act u.1 w=w}
     one_mem':=by simp
     mul_mem':=λ{a b} ha hb=>by change act (a.1*b.1) w=w;rw[J,hb,ha]
     inv_mem':=λ{a} ha=>by
      change act a.1⁻¹ w=w;have:=Zv (act a.1⁻¹) ha
      rw[<-J,ZI,Zy,YT] at this;exact this.symm }
  have hle:Subgroup.closure ({pP 0,pP 1,pP 2}:Set P)≤l2:=(by rw[Zo];intro u hu;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl|rfl|rfl<;>assumption);rw[d3] at hle;exact hle (YX ⟨g,hg⟩)
 let L (i j:Fin 3) (w:V):V:=∏ a:Fin 3,∏ b:Fin 3,act (p i^(a:ℕ)*p j^(b:ℕ)) w
 have X (i j:Fin 3) (w:V):act (p i) (L i j w)=L i j w:=by
  dsimp[L];simp_rw[map_prod]
  have c9 (a b:Fin 3):act (p i) (act (p i^(a:ℕ)*p j^(b:ℕ)) w) =
   act (p i^(((a+1:Fin 3):ℕ))*p j^(b:ℕ)) w:=by
   rw[<-J,<-ZA,<-ZE];fin_cases a
   . rfl
   . rfl
   . change act (p i^3*p j^(b:ℕ)) w=act (p i^0*p j^(b:ℕ)) w
     rw[W i,Q1]
  simp_rw[c9]
  exact Equiv.prod_comp (Equiv.addRight (1:Fin 3)) (λa:Fin 3=>∏ b:Fin 3,act (p i^(a:ℕ)*p j^(b:ℕ)) w)
 have Y (i j:Fin 3) (w:V):act (p j) (L i j w)=L i j w:=by
  dsimp[L];simp_rw[map_prod]
  refine Finset.prod_congr rfl λa _=>?_
  have c9 (b:Fin 3):act (p j) (act (p i^(a:ℕ)*p j^(b:ℕ)) w) =
   act (p i^(a:ℕ)*p j^(((b+1:Fin 3):ℕ))) w:=by
   rw[<-J];have k1:=a1 (p j) (U j) (p i^(a:ℕ)) (P.pow_mem (U i) _);rw[<-ZA,k1,ZA,<-ZE];fin_cases b
   . rfl
   . rfl
   . change act (p i^(a:ℕ)*p j^3) w=act (p i^(a:ℕ)*p j^0) w
     rw[W j,Q1]
  simp_rw[c9]
  exact Equiv.prod_comp (Equiv.addRight (1:Fin 3)) (λb:Fin 3=>act (p i^(a:ℕ)*p j^(b:ℕ)) w)
 have a0 (i j k:Fin 3) (w:V) (hw:act (p k) w=w):act (p k) (L i j w)=L i j w:=by
  dsimp[L];simp_rw[map_prod]
  refine Finset.prod_congr rfl λa _=>Finset.prod_congr rfl λb _=>?_
  rw[<-J,a1 (p k) (U k) _ (P.mul_mem (P.pow_mem (U i) _) (P.pow_mem (U j) _)),
   J,hw]
 have a2 (i j:Fin 3) (w:V) (hi:act (p i) w=w) (hj:act (p j) w=w):L i j w=w⁻¹:=by
  dsimp[L]
  have hpow (r:Fin 3) (hr:act (p r) w=w) (n:ℕ):act (p r^n) w=w:=by
   induction n with
   | zero=>simp
   | succ n ih=>rw[ZE,J,ih,hr]
  have hterm (a b:Fin 3):act (p i^(a:ℕ)*p j^(b:ℕ)) w=w:=by rw[J,hpow j hj,hpow i hi]
  simp_rw[hterm,Finset.prod_const,Finset.card_univ,Fintype.card_fin,<-ZO]
  apply ZV;rw[<-ZD,show 3*3+1=5*2 by rfl,ZO,j7 w,ZZ]
 have b9:act (p 1) v1=v1:=e4 (pP 1) d0;have c0:act (p 2) v1=v1:=e4 (pP 2) d1
 have c1:act (p 2) v2=v2:=by dsimp[v2];rw[<-J,show p 2*E=E*p 1 by rw[<-f4];group,J,b9]
 have c2:act (p 0) v2=v2:=by dsimp[v2];rw[<-J,show p 0*E=E*p 2 by rw[<-c8];group,J,c0]
 have d4:act (p 0) v3=v3:=by
  dsimp[v3];rw[ZC,J];have h1:p 0*E=E*p 2:=(by rw[<-c8];group);rw[<-J,h1,J,c1]
 have d5:act (p 1) v3=v3:=by
  dsimp[v3];rw[ZC,J];have h1:p 1*E=E*p 0:=(by rw[<-f1];group);rw[<-J,h1,J,c2]
 let v:V:=v1*v2*v3
 have a7:L 1 2 v=v1⁻¹:=by
  have hmul (a b:V):L 1 2 (a*b)=L 1 2 a*L 1 2 b:=(by dsimp[L];simp_rw[Zw,Finset.prod_mul_distrib]);rw[hmul,hmul,a2 1 2 v1 b9 c0];have f8:L 1 2 v2=1:=a4 _ (a0 1 2 0 v2 c2) (X 1 2 v2) (Y 1 2 v2);have f9:L 1 2 v3=1:=a4 _ (a0 1 2 0 v3 d4) (X 1 2 v3) (Y 1 2 v3);rw[f8,f9,ZG,ZG]
 have d6:L 2 0 v=v2⁻¹:=by
  have hmul (a b:V):L 2 0 (a*b)=L 2 0 a*L 2 0 b:=(by dsimp[L];simp_rw[Zw,Finset.prod_mul_distrib]);rw[hmul,hmul,a2 2 0 v2 c1 c2];have g0:L 2 0 v1=1:=a4 _ (Y 2 0 v1) (a0 2 0 1 v1 b9) (X 2 0 v1);have f9:L 2 0 v3=1:=a4 _ (Y 2 0 v3) (a0 2 0 1 v3 d5) (X 2 0 v3);rw[g0,f9,ZF,ZG]
 have d7:L 0 1 v=v3⁻¹:=by
  have hmul (a b:V):L 0 1 (a*b)=L 0 1 a*L 0 1 b:=(by dsimp[L];simp_rw[Zw,Finset.prod_mul_distrib]);rw[hmul,hmul,a2 0 1 v3 d4 d5];have g0:L 0 1 v1=1:=a4 _ (X 0 1 v1) (Y 0 1 v1) (a0 0 1 2 v1 c0);have f8:L 0 1 v2=1:=a4 _ (X 0 1 v2) (Y 0 1 v2) (a0 0 1 2 v2 c1);rw[g0,f8,ZF,ZF]
 have k2:v≠1:=by
  intro h1;rw[h1] at a7;have m5:L 1 2 (1:V)=1:=(by dsimp[L];simp);rw[m5] at a7;exact e0 (inv_eq_one.mp a7.symm)
 obtain⟨c,⟨k,hck⟩,hcv⟩:=j1 v k2;let g:=c^2
 have k3:act g v=v⁻¹:=by
  have h4:act g v=v^4:=(by dsimp[g];rw[ZC,J,hcv,Zz,hcv,<-ZO]);rw[h4];apply ZV;rw[<-ZD,j7 v]
 obtain⟨σ,ε,j4⟩:=b8 c;obtain⟨hσ2,j5⟩:=b6 c k hck σ ε j4
 let M0:Qo H :=
  { carrier:={h|∃δ:Fin 3->ℤˣ,δ 0*δ 1*δ 2=1/\∀i:Fin 3,h*p i*h⁻¹=p i^(δ i:ℤ)}
    one_mem':=⟨λ_=>1,by decide,λi=>by simp⟩
    mul_mem':=by
     rintro a b ⟨b0,hda,ha⟩ ⟨δb,hdb,hb⟩;refine⟨λi=>b0 i*δb i,?_,λi=>?_⟩
     . calc (b0 0*δb 0)*(b0 1*δb 1)*(b0 2*δb 2)
        = (b0 0*b0 1*b0 2)*(δb 0*δb 1*δb 2):=by ac_rfl
        _=1:=by rw[hda,hdb,ZG]
     . calc a*b*p i*(a*b)⁻¹=a*(b*p i*b⁻¹)*a⁻¹:=by group
        _=a*p i^(δb i:ℤ)*a⁻¹:=by rw[hb i]
        _=(a*p i*a⁻¹)^(δb i:ℤ):=(conj_zpow (a:=a) (b:=p i) (i:=(δb i:ℤ))).symm
        _=(p i^(b0 i:ℤ))^(δb i:ℤ):=by rw[ha i]
        _=p i^((b0 i*δb i:ℤˣ):ℤ):=by rw[<-zpow_mul,Units.val_mul]
    inv_mem':=by
     rintro a ⟨b0,hda,ha⟩;refine⟨b0,hda,λi=>?_⟩;have h1:a*p i^(b0 i:ℤ)*a⁻¹=p i:=by rw[<-conj_zpow,ha i,<-zpow_mul,Xb,ZR]
     calc a⁻¹*p i*(a⁻¹)⁻¹=a⁻¹*(a*p i^(b0 i:ℤ)*a⁻¹)*a:=by rw[h1,ZL]
      _=p i^(b0 i:ℤ):=by group }
 have b3:g∈M0:=by
  refine⟨λi=>ε (σ i)*ε i,?_,j5⟩;have e6:ε (σ 0)*ε (σ 1)*ε (σ 2)=ε 0*ε 1*ε 2:=(by have h1:∏ i:Fin 3,ε (σ i)=∏ i:Fin 3,ε i:=Equiv.prod_comp σ ε;simpa[Fin.prod_univ_three] using h1);have k4 (u:ℤˣ):u*u=1:=Units.ext (Xb u)
  calc (ε (σ 0)*ε 0)*(ε (σ 1)*ε 1)*(ε (σ 2)*ε 2)=(ε (σ 0)*ε (σ 1)*ε (σ 2))*(ε 0*ε 1*ε 2):=by ac_rfl
   _=(ε 0*ε 1*ε 2)*(ε 0*ε 1*ε 2):=by rw[e6]
   _=1:=k4 _
 have b4 (i j:Fin 3) (w:V):act g (L i j w)=L i j (act g w):=by
  obtain⟨δ,_,c5⟩:=b3;dsimp[L];simp_rw[map_prod]
  have b5 (r:Fin 3) (a:Fin 3) :
   g*p r^(a:ℕ)*g⁻¹=p r^((if (δ r:ℤ)=1 then a else -a:Fin 3):ℕ):=by
   rw[<-conj_pow,c5 r];rcases X3 (δ r) with h1|h1
   . simp[h1]
   . simp only[h1,show (-1:ℤ)≠1 by decide,↓reduceIte,zpow_neg_one,d2 r,<-ZO]
     fin_cases a
     . simp
     . rfl
     . change p r^4=p r^1
       rw[show (4:ℕ)=3+1 by rfl,ZM,W r,ZF]
  let ei:Fin 3≃Fin 3:=if (δ i:ℤ)=1 then Equiv.refl _ else Equiv.neg _;let ej:Fin 3≃Fin 3:=if (δ j:ℤ)=1 then Equiv.refl _ else Equiv.neg _
  have hterm (a b:Fin 3):act g (act (p i^(a:ℕ)*p j^(b:ℕ)) w) =
   act (p i^((ei a:ℕ))*p j^((ej b:ℕ))) (act g w):=by
   rw[<-J,<-J];have h1:g*(p i^(a:ℕ)*p j^(b:ℕ))=(g*p i^(a:ℕ)*g⁻¹)*(g*p j^(b:ℕ)*g⁻¹)*g:=(by group);rw[h1,b5 i a,b5 j b];have m6:(ei a:ℕ)=((if (δ i:ℤ)=1 then a else -a:Fin 3):ℕ):=(by dsimp[ei];split_ifs<;>rfl);have m7:(ej b:ℕ)=((if (δ j:ℤ)=1 then b else -b:Fin 3):ℕ):=(by dsimp[ej];split_ifs<;>rfl);rw[m6,m7]
  simp_rw[hterm]
  rw[Equiv.prod_comp ei (λa:Fin 3=>∏ b:Fin 3,act (p i^(a:ℕ)*p j^((ej b:ℕ))) (act g w))];refine Finset.prod_congr rfl λa _=>?_;exact Equiv.prod_comp ej (λb:Fin 3=>act (p i^(a:ℕ)*p j^(b:ℕ)) (act g w))
 have a5 (i j:Fin 3) (w:V):L i j w⁻¹=(L i j w)⁻¹:=by dsimp[L];simp_rw[Zx,Finset.prod_inv_distrib]
 have l3:act g v1=v1⁻¹:=by have h1:=b4 1 2 v;rw[a7,k3,a5,a7,Zx,ZL] at h1;exact inv_injective (by simpa using h1)
 have l4:act g v2=v2⁻¹:=by have h1:=b4 2 0 v;rw[d6,k3,a5,d6,Zx,ZL] at h1;exact inv_injective (by simpa using h1)
 have l5:act g v3=v3⁻¹:=by have h1:=b4 0 1 v;rw[d7,k3,a5,d7,Zx,ZL] at h1;exact inv_injective (by simpa using h1)
 have hP_le_M0:P≤M0:=λu hu=>⟨λ_=>1,by decide,λi=>by
  simp[a1 u hu (p i) (U i)]⟩
 have e7:∀h∈M0,E⁻¹*h*E∈M0:=by
  rintro h ⟨δ,c5,hh⟩;let δ':Fin 3->ℤˣ:=λi=>δ (i+1);refine⟨δ',?_,λi=>?_⟩
  . have:δ' 0*δ' 1*δ' 2=δ 1*δ 2*δ 0:=rfl
    rw[this];calc δ 1*δ 2*δ 0=δ 0*δ 1*δ 2:=by ac_rfl
     _=1:=c5
  . have a8:E*p i*E⁻¹=p (i+1):=by fin_cases i<;>assumption
    have a8':E⁻¹*p (i+1)*E=p i:=by rw[<-a8];group
    calc E⁻¹*h*E*p i*(E⁻¹*h*E)⁻¹=E⁻¹*(h*(E*p i*E⁻¹)*h⁻¹)*E:=by group
     _=E⁻¹*(h*p (i+1)*h⁻¹)*E:=by rw[a8]
     _=E⁻¹*p (i+1)^(δ (i+1):ℤ)*E:=by rw[hh (i+1)]
     _=(E⁻¹*p (i+1)*E)^(δ (i+1):ℤ):=by simpa[ZL] using (conj_zpow (a:=E⁻¹) (b:=p (i+1)) (i:=(δ (i+1):ℤ))).symm
     _=p i^(δ' i:ℤ):=by rw[a8']
 have k5:∀h∈M0,E*h*E⁻¹∈M0:=by
  rintro h ⟨δ,c5,hh⟩;let δ':Fin 3->ℤˣ:=λi=>δ (i-1);refine⟨δ',?_,λi=>?_⟩
  . have:δ' 0*δ' 1*δ' 2=δ 2*δ 0*δ 1:=rfl
    rw[this];calc δ 2*δ 0*δ 1=δ 0*δ 1*δ 2:=by ac_rfl
     _=1:=c5
  . have a8:E⁻¹*p i*E=p (i-1):=by
     fin_cases i
     . change E⁻¹*p 0*E=p 2;rw[<-c8];group
     . change E⁻¹*p 1*E=p 0;rw[<-f1];group
     . change E⁻¹*p 2*E=p 1;rw[<-f4];group
    have a8':E*p (i-1)*E⁻¹=p i:=by rw[<-a8];group
    calc E*h*E⁻¹*p i*(E*h*E⁻¹)⁻¹=E*(h*(E⁻¹*p i*E)*h⁻¹)*E⁻¹:=by group
     _=E*(h*p (i-1)*h⁻¹)*E⁻¹:=by rw[a8]
     _=E*p (i-1)^(δ (i-1):ℤ)*E⁻¹:=by rw[hh (i-1)]
     _=(E*p (i-1)*E⁻¹)^(δ (i-1):ℤ):=(conj_zpow (a:=E) (b:=p (i-1)) (i:=(δ (i-1):ℤ))).symm
     _=p i^(δ' i:ℤ):=by rw[a8']
 haveI:(P.subgroupOf M0).Normal:=Subgroup.normal_subgroupOf;let PM:=P.subgroupOf M0;let Q0:=M0⧸PM;let c3:=QuotientGroup.mk' PM
 let b1:Qp M0 :=
  { toFun:=λm=>⟨E⁻¹*m.1*E,e7 m.1 m.2⟩
    invFun:=λm=>⟨E*m.1*E⁻¹,k5 m.1 m.2⟩
    left_inv:=λm=>YR (by group)
    right_inv:=λm=>YR (by group)
    map_mul':=λa b=>YR (by change E⁻¹*(a.1*b.1)*E=(E⁻¹*a.1*E)*(E⁻¹*b.1*E);group) }
 let e8:Qp Q0 :=
  MulEquiv.ofBijective
   (QuotientGroup.lift PM (c3.comp b1.toMonoidHom) (λu hu =>
    (YP (b1 u)).mpr (by change E⁻¹*u.1*E∈P;simpa[ZL] using hPn.conj_mem u.1 hu E⁻¹)))
   ⟨by
    rw[injective_iff_map_eq_one];intro y hy;obtain⟨m,rfl⟩:=YQ PM y;have hmem:E⁻¹*m.1*E∈P:=(YP (b1 m)).mp hy
    exact(YP m).mpr (by
     change m.1∈P;have h1:=hPn.conj_mem _ hmem E;have heq:E*(E⁻¹*m.1*E)*E⁻¹=m.1:=by group
     rwa[heq] at h1),
    λy=>by
     obtain⟨m,rfl⟩:=YQ PM y
     exact⟨c3 (b1.symm m),by change c3 (b1 (b1.symm m))=c3 m;rw[b1.apply_symm_apply]⟩⟩
 have a9 (m:M0):e8 (c3 m)=c3 (b1 m):=rfl
 have k6:∀y:Q0,e8 (e8 (e8 y))=y:=λy=>by
  obtain⟨m,rfl⟩:=YQ PM y
  symm;apply eq_of_inv_mul_eq_one;rw[a9,a9,a9];rw[<-Zx,<-Zw];apply(YP _).mpr;change m.1⁻¹*(E⁻¹*(E⁻¹*(E⁻¹*m.1*E)*E)*E)∈P
  have h1:m.1⁻¹*(E⁻¹*(E⁻¹*(E⁻¹*m.1*E)*E)*E) =
   (m.1⁻¹*(E^3)⁻¹*m.1)*E^3:=by rw[ZD,ZC];group
  have hzP:E^3∈P:=j8.symm▸P.mul_mem (P.mul_mem (U 0) (U 1)) (U 2);rw[h1];exact P.mul_mem (by simpa[ZL] using hPn.conj_mem (E^3)⁻¹ (P.inv_mem hzP) m.1⁻¹) hzP
 have e9:∀y:Q0,e8 y=y->y=1:=λy hy=>by
  obtain⟨m,rfl⟩:=YQ PM y
  have d8:m.1⁻¹*(E⁻¹*m.1*E)∈P:=(YP (m⁻¹*b1 m)).mp (by
   change c3 (m⁻¹*b1 m)=1;rw[Zw,Zx,<-a9];exact inv_mul_eq_one.mpr hy.symm)
  obtain⟨δ,c5,c6⟩:=m.2
  have d9 (i:Fin 3):δ (i+1)=δ i:=by
   have h1:(E⁻¹*m.1*E)*p i*(E⁻¹*m.1*E)⁻¹=m.1*p i*m.1⁻¹:=by
    have hu:=d8;have heq:E⁻¹*m.1*E=m.1*(m.1⁻¹*(E⁻¹*m.1*E)):=(by group);rw[heq]
    calc m.1*(m.1⁻¹*(E⁻¹*m.1*E))*p i*(m.1*(m.1⁻¹*(E⁻¹*m.1*E)))⁻¹=m.1*((m.1⁻¹*(E⁻¹*m.1*E))*p i*(m.1⁻¹*(E⁻¹*m.1*E))⁻¹)*m.1⁻¹:=by group
     _=m.1*p i*m.1⁻¹:=by rw[a1 _ hu (p i) (U i)];group
   have a8:E*p i*E⁻¹=p (i+1):=(by fin_cases i<;>assumption);have a8':E⁻¹*p (i+1)*E=p i:=by rw[<-a8];group
   have h2:(E⁻¹*m.1*E)*p i*(E⁻¹*m.1*E)⁻¹=p i^(δ (i+1):ℤ):=by
    calc E⁻¹*m.1*E*p i*(E⁻¹*m.1*E)⁻¹=E⁻¹*(m.1*(E*p i*E⁻¹)*m.1⁻¹)*E:=by group
     _=E⁻¹*(m.1*p (i+1)*m.1⁻¹)*E:=by rw[a8]
     _=E⁻¹*p (i+1)^(δ (i+1):ℤ)*E:=by rw[c6 (i+1)]
     _=(E⁻¹*p (i+1)*E)^(δ (i+1):ℤ):=by simpa[ZL] using (conj_zpow (a:=E⁻¹) (b:=p (i+1)) (i:=(δ (i+1):ℤ))).symm
     _=p i^(δ (i+1):ℤ):=by rw[a8']
   rw[h2,c6 i] at h1;rw[c7,c7] at h1;rcases X3 (δ (i+1)) with ha|ha <;>
   rcases X3 (δ i) with hb|hb
   . exact Units.ext (ha.trans hb.symm)
   . exfalso;rw[ha,hb] at h1;simp only[ite_true,show (-1:ℤ)≠1 by decide,ite_false] at h1
     have hbad:=b2 i 1 2 (by simpa[show (1:ZMod 3).val=1 by decide,show (2:ZMod 3).val=2 by decide] using h1);exact(by decide:(1:ZMod 3)≠2) hbad
   . exfalso;rw[ha,hb] at h1;simp only[ite_true,show (-1:ℤ)≠1 by decide,ite_false] at h1
     have hbad:=b2 i 2 1 (by simpa[show (1:ZMod 3).val=1 by decide,show (2:ZMod 3).val=2 by decide] using h1);exact(by decide:(2:ZMod 3)≠1) hbad
   . exact Units.ext (ha.trans hb.symm)
  have l6 (i:Fin 3):δ i=1:=by
   have k7:δ 1=δ 0:=d9 0;have h12:δ 2=δ 1:=d9 1;have h0:δ 0=1:=(by rw[h12,k7] at c5;have hsq:δ 0*δ 0=1:=Units.ext (Xb (δ 0));rw[hsq,ZF] at c5;exact c5);fin_cases i
   . exact h0
   . exact k7.trans h0
   . exact h12.trans (k7.trans h0)
  have k8:m.1∈P⊔N:=j2 m.1 λi=>by rw[c6 i,l6 i];simp
  obtain⟨p0,g7,n0,g8,j6⟩:=Xc P N k8
  have g3:E⁻¹*n0*E=n0:=by
   have h1:n0⁻¹*(E⁻¹*n0*E)∈P⊓N:=by
    refine⟨?_,N.mul_mem (N.inv_mem g8) (by simpa[ZL] using hNn.conj_mem n0 g8 E⁻¹)⟩
    have h2:n0⁻¹*(E⁻¹*n0*E)=p0*(m.1⁻¹*(E⁻¹*m.1*E))*(E⁻¹*p0*E)⁻¹:=by
     have hc1:p0*n0=n0*p0:=b7 p0 g7 n0 g8
     have l7:(E⁻¹*p0*E)*(E⁻¹*n0*E)=(E⁻¹*n0*E)*(E⁻¹*p0*E) :=
      b7 _ (by simpa[ZL] using hPn.conj_mem p0 g7 E⁻¹) _ (by simpa[ZL] using hNn.conj_mem n0 g8 E⁻¹)
     rw[j6]
     calc n0⁻¹*(E⁻¹*n0*E)=n0⁻¹*(E⁻¹*n0*E)*((E⁻¹*p0*E)*(E⁻¹*p0*E)⁻¹):=by group
      _=n0⁻¹*((E⁻¹*n0*E)*(E⁻¹*p0*E))*(E⁻¹*p0*E)⁻¹:=by group
      _=n0⁻¹*((E⁻¹*p0*E)*(E⁻¹*n0*E))*(E⁻¹*p0*E)⁻¹:=by rw[<-l7]
      _=(p0*(p0⁻¹*n0⁻¹))*(E⁻¹*(p0*n0)*E)*(E⁻¹*p0*E)⁻¹:=by group
      _=p0*((p0*n0)⁻¹*(E⁻¹*(p0*n0)*E))*(E⁻¹*p0*E)⁻¹:=by
       have:p0⁻¹*n0⁻¹=(p0*n0)⁻¹:=ZU (by calc (p0*n0)*(p0⁻¹*n0⁻¹)=(n0*p0)*(p0⁻¹*n0⁻¹):=by rw[hc1]
        _=1:=by group)
       rw[this];group
    rw[h2];exact P.mul_mem (P.mul_mem g7 d8) (P.inv_mem (by simpa[ZL] using hPn.conj_mem p0 g7 E⁻¹))
   rw[f6] at h1;exact(inv_mul_eq_one.mp h1).symm
  have k9:n0=1:=by
   have l8:Nat.card (Subgroup.centralizer ({E}:Set H))=9:=by
    have hd:=Zg (Za.mpr
     (show E∈Subgroup.centralizer ({E}:Set H) from YV.mpr rfl))
    rw[Z4,hox] at hd;exact Qf f0 (Qa Zl hd)
   have l9:n0∈Subgroup.centralizer ({E}:Set H) :=
    YV.mpr (by
     calc n0*E=E*(E⁻¹*n0*E):=by group
      _=E*n0:=by rw[g3])
   have m8:orderOf n0∣9:=(by have:=ZX (⟨n0,l9⟩:Subgroup.centralizer ({E}:Set H));rwa[Ze,l8] at this);obtain⟨r,hr⟩:=(m0.to_subgroup (Subgroup.zpowers (⟨n0,g8⟩:N))).exists_card_eq;have g4:orderOf n0=2^r:=(by rw[Z4,Ze] at hr;exact hr);have hcop:Qu (2^r) 9:=(by decide:Qu 2 9).pow_left r;exact Zt.mp (g4.trans (Q9.mp (hcop▸Qe dvd_rfl (g4▸m8))))
  exact(YP m).mpr (by change m.1∈P;rw[j6,k9,ZG];exact g7)
 have g5:g*(E⁻¹*g*E)*((E^2)⁻¹*g*E^2)∈P:=by have h1:=Xz e8 k6 e9 (c3 ⟨g,b3⟩);have h2:c3 (⟨g,b3⟩*b1 ⟨g,b3⟩*b1 (b1 ⟨g,b3⟩))=1:=h1;have h3:=(YP _).mp h2;change g*(E⁻¹*g*E)*(E⁻¹*(E⁻¹*g*E)*E)∈P at h3;rwa[show E⁻¹*(E⁻¹*g*E)*E=(E^2)⁻¹*g*E^2 by rw[ZC];group] at h3
 let pg:=g*(E⁻¹*g*E)*((E^2)⁻¹*g*E^2)
 have l0:pg^3=1:=by
  have g6:∀u:P,u^3=1:=by
   let S:Qo P :=
    { carrier:={u|u^3=1}
      one_mem':=ZZ 3
      mul_mem':=λ{a b} ha hb=>by
       have k1:Qs a b:=YR (a1 a.1 a.2 b.1 b.2);change(a*b)^3=1;rw[k1.mul_pow,ha,hb,ZF]
      inv_mem':=λ{a} ha=>by change a⁻¹^3=1;rw[Q6,ha,inv_one] }
   have hle:Subgroup.closure ({pP 0,pP 1,pP 2}:Set P)≤S:=(by rw[Zo];intro u hu;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl|rfl|rfl<;>exact YR (W _));rw[d3] at hle;exact λu=>hle (YX u)
  simpa using Zv Subtype.val (g6 ⟨pg,g5⟩)
 have c4:act pg v1=v1⁻¹:=by
  dsimp[pg];rw[J,J];have h1:act (E⁻¹*g*E) v1=v1⁻¹:=(by rw[J,J];change act E⁻¹ (act g v2)=v1⁻¹;rw[l4,Zx];dsimp[v2];rw[<-J,ZI,Zy];rfl);have h2:act ((E^2)⁻¹*g*E^2) v1=v1⁻¹:=(by rw[J,J];change act (E^2)⁻¹ (act g v3)=v1⁻¹;rw[l5,Zx];dsimp[v3];rw[<-J,ZI,Zy];rfl);rw[h2,Zx,h1,ZL,l3]
 have hbad:v1=v1⁻¹:=by
  calc v1=act 1 v1:=by rw[Zy];rfl
   _=act (pg^3) v1:=by rw[l0]
   _=act pg (act pg (act pg v1)):=by rw[ZD,ZC,J,J]
   _=v1⁻¹:=by rw[c4,Zx,c4,ZL,c4]
 have hsq:v1^2=1:=by rw[ZC];conv_rhs=>rw[<-ZH v1];rw[<-hbad]
 exact e0 (Xk j7 hsq)
lemma YJ {H V:Type*}[Group H][Qq H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(W:H)(f4:∀v:V,v^5=1)(b8:Function.Injective act)(b9:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(hox:orderOf W=9)(c5:Nat.card (Subgroup.centralizer ({W}:Set H))≤9)(f6:∀v:V,act W v=v->v=1)(d0:∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2)(N:Qo H)[hNn:N.Normal](f7:IsPGroup 2 N)(P:Qo H)[hPn:P.Normal](p:Fin 3->H)(E:∀i,p i∈P)(L:∀i,p i^3=1)(X:∀a∈P,∀b∈P,a*b=b*a)(b0:Nat.card P=27)(a0:∀a:Fin 3->ZMod 3,p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1->a=0)(d6:W*p 0*W⁻¹=p 1)(d7:W*p 1*W⁻¹=p 2)(d8:W*p 2*W⁻¹=p 0)(b6:W^3=p 0*p 1*p 2)(c3:∀g∈P,∀n∈N,g*n=n*g)(c6:P⊓N=⊥)(t:Fin 3->H)(ht0:t 0*p 0*(t 0)⁻¹=p 0/\t 0*p 1*(t 0)⁻¹=(p 1)⁻¹/\t 0*p 2*(t 0)⁻¹=(p 2)⁻¹)(ht1:t 1*p 0*(t 1)⁻¹=(p 0)⁻¹/\t 1*p 1*(t 1)⁻¹=p 1/\t 1*p 2*(t 1)⁻¹=(p 2)⁻¹)(ht2:t 2*p 0*(t 2)⁻¹=(p 0)⁻¹/\t 2*p 1*(t 2)⁻¹=(p 1)⁻¹/\t 2*p 2*(t 2)⁻¹=p 2)(a1:∀g:H,∃σ:Equiv.Perm (Fin 3),∃ε:Fin 3->ℤˣ,∀i:Fin 3,g*p i*g⁻¹=p (σ i)^(ε i:ℤ))(d1:∀g:H,(∀i:Fin 3,g*p i*g⁻¹=p i)->g∈P⊔N)(K:Qo P)(d9:Nat.card K=9)(b3:(⟨p 0,E 0⟩:P)∈K)(a2:(⟨p 1,E 1⟩:P)∉K)(a3:(⟨p 2,E 2⟩:P)∉K)(c0:∃v:V,v≠1/\∀k∈K,act k.1 v=v):False:=by
 classical
 haveI:Qq P:=Fintype.ofFinite P;have act_mul (a b:H) (w:V):act (a*b) w=act a (act b w):=by rw[Zw];rfl
 have a4 (i:Fin 3):(p i)⁻¹=p i^2:=ZS (by rw[<-ZE,L i])
 have hp_zpow (i:Fin 3) (u:ℤˣ):p i^(u:ℤ)=p i^(if (u:ℤ)=1 then 1 else 2):=by
  rcases X3 u with h|h
  . simp[h]
  . simp[h,a4 i]
 have hp_unique:=Yb p L a0;have hCvP:=YK act b8 b9 P b0;let U (i:Fin 3):P:=⟨p i,E i⟩;have a5:=Y8 act W f4 b8 b9 hox c5 f6 d0 N f7 P p E L X b0 a0 d6 d7 d8 b6 c3 c6 t ht0 ht1 ht2 a1 d1;have b1:=XY P p E L X a0;have c7:=Yi act P
 have b7:∀u:P,∃a:Fin 3->ZMod 3,u.1=p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val:=by
  let f:(Fin 3->ZMod 3)->P:=λa =>
   ⟨p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val,
    P.mul_mem (P.mul_mem (P.pow_mem (E 0) _) (P.pow_mem (E 1) _)) (P.pow_mem (E 2) _)⟩
  have hpow_z (i:Fin 3) (x y:ZMod 3):p i^(x+y).val=p i^x.val*p i^y.val:=by
   rw[<-ZM]
   have hm:∀n:ℕ,p i^n=p i^(n % 3):=λn=>by
    have hdiv:=Qb n 3
    conv_lhs=>rw[<-hdiv,ZM,ZO,L i,ZZ,ZF]
   rw[hm (x.val+y.val),ZMod.val_add]
  have hfinj:Function.Injective f:=λa b hab=>by
   have e9:=Zv Subtype.val hab;exact XP P p E L X a0 e9
  have d2:=(Finite.injective_iff_surjective_of_equiv
   (Fintype.equivOfCardEq (by rw[<-Nat.card_eq_fintype_card (α:=P),b0];decide :
    Fintype.card (Fin 3->ZMod 3)=Fintype.card P))).mp hfinj
  intro u;obtain⟨a,ha⟩:=d2 u;exact⟨a,(Zv Subtype.val ha).symm⟩
 have e0:∃u∈K,u∉Subgroup.zpowers (U 0):=by
  by_contra! hall
  have hle:K≤Subgroup.zpowers (U 0):=λu hu=>hall u hu;have hd:=Zj hle;have f8:orderOf (U 0)∣3:=Zr (YR (L 0));rw[d9,Z4] at hd;have:=Qa (by decide) f8;omega
 obtain⟨u,g4,c8⟩:=e0;obtain⟨a,hua⟩:=b7 u
 have J:U 1^(a 1).val*U 2^(a 2).val∈K:=by
  have heq:U 1^(a 1).val*U 2^(a 2).val=(U 0^(a 0).val)⁻¹*u:=(by apply YR;change p 1^(a 1).val*p 2^(a 2).val=(p 0^(a 0).val)⁻¹*u.1;rw[hua];group);rw[heq];exact K.mul_mem (K.inv_mem (K.pow_mem b3 _)) g4
 have d3 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
 have a6:a 1≠0:=λh1=>by
  rw[h1] at J;simp only[ZMod.val_zero,Q1,ZF] at J
  have a7:a 2≠0:=λh2=>c8 ⟨(a 0).val,YR (by
   change(p 0^((a 0).val:ℤ):H)=u.1;rw[ZP,hua,h1,h2];simp)⟩
  rcases d3 (a 2) with hx2|hx2|hx2
  . exact a7 hx2
  . rw[hx2,X4,ZN] at J;exact a3 J
  . rw[hx2] at J;have hsq:=K.pow_mem J 2
    have heq:(U 2^(2:ZMod 3).val)^2=U 2:=YR (by
     change(p 2^(2:ZMod 3).val)^2=p 2
     rw[X8,<-ZO,show 2*2=3+1 by rfl,ZM,L 2,ZF,ZN])
    rw[heq] at hsq;exact a3 hsq
 have a7:a 2≠0:=λh2=>by
  rw[h2] at J;simp only[ZMod.val_zero,Q1,ZG] at J;rcases d3 (a 1) with hx1|hx1|hx1
  . exact a6 hx1
  . rw[hx1,X4,ZN] at J;exact a2 J
  . rw[hx1] at J;have hsq:=K.pow_mem J 2
    have heq:(U 1^(2:ZMod 3).val)^2=U 1:=YR (by
     change(p 1^(2:ZMod 3).val)^2=p 1
     rw[X8,<-ZO,show 2*2=3+1 by rfl,ZM,L 1,ZF,ZN])
    rw[heq] at hsq;exact a2 hsq
 have e4:U 1*U 2∈K\/U 1*(U 2)⁻¹∈K:=by
  rcases d3 (a 1) with hx1|hx1|hx1<;>rcases d3 (a 2) with hx2|hx2|hx2
  . exact(a6 hx1).elim
  . exact(a6 hx1).elim
  . exact(a6 hx1).elim
  . exact(a7 hx2).elim
  . left;rw[hx1,hx2,X4,ZN,ZN] at J;exact J
  . right;rw[hx1,hx2] at J;convert J using 1;apply YR
    change p 1*(p 2)⁻¹=p 1^(1:ZMod 3).val*p 2^(2:ZMod 3).val;rw[X4,X8,ZN,a4 2]
  . exact(a7 hx2).elim
  . right;rw[hx1,hx2] at J
    have hsq:=K.pow_mem J 2
    convert hsq using 1;apply YR;change p 1*(p 2)⁻¹=(p 1^(2:ZMod 3).val*p 2^(1:ZMod 3).val)^2;rw[X4,X8];have e6:Qs (p 1^2) (p 2^1):=X _ (P.pow_mem (E 1) 2) _ (P.pow_mem (E 2) 1);rw[e6.mul_pow,<-ZO,show 2*2=3+1 by rfl,ZM,L 1,ZF,ZN,ZN,a4 2]
  . left;rw[hx1,hx2] at J
    have hsq:=K.pow_mem J 2
    convert hsq using 1;apply YR;change p 1*p 2=(p 1^(2:ZMod 3).val*p 2^(2:ZMod 3).val)^2;rw[X8];have e6:Qs (p 1^2) (p 2^2):=X _ (P.pow_mem (E 1) 2) _ (P.pow_mem (E 2) 2);rw[e6.mul_pow,<-ZO,<-ZO,show 2*2=3+1 by rfl,ZM,ZM,L 1,L 2,ZF,ZF,ZN,ZN]
 have b2 (KB:Qo P) (hKB9:Nat.card KB=9)
  (hb0:U 0∈KB) (hb12:U 1*U 2∈KB) (hb1:U 1∉KB) (hb2:U 2∉KB)
  (hCvKB:∃v:V,v≠1/\∀k∈KB,act k.1 v=v):False:=by
  apply a5 KB hKB9
  . have heq:(⟨W^3,b6.symm▸P.mul_mem (P.mul_mem (E 0) (E 1)) (E 2)⟩:P)=U 0*(U 1*U 2) :=
     YR (by change W^3=p 0*(p 1*p 2);rw[b6,ZA])
    rw[heq];exact KB.mul_mem hb0 hb12
  . exact hCvKB
  . intro c ⟨k,hck⟩ hc_stab
    obtain⟨σ,ε,a8⟩:=a1 c;obtain⟨f0,c9⟩:=b1 c k hck σ ε a8
    have c1:σ 0=0:=by
     have hmem:=hc_stab (U 0) hb0
     have heq:(⟨c*p 0*c⁻¹,hPn.conj_mem (p 0) (E 0) c⟩:P)=U (σ 0)^(ε 0:ℤ) :=
      YR (a8 0)
     rw[heq] at hmem
     have b4:U (σ 0)∈KB:=by
      rcases X3 (ε 0) with h|h
      . simpa[h] using hmem
      . simpa[h] using KB.inv_mem hmem
     obtain⟨v0,g5⟩:∃v0,σ 0=v0:=⟨_,rfl⟩;rw[g5] at b4 ⊢;fin_cases v0
     . rfl
     . exact(hb1 b4).elim
     . exact(hb2 b4).elim
    have c4:∀i:Fin 3,ε (σ i)*ε i=1:=by
     by_cases hσ1:σ 1=1
     . have f0':σ 2=2:=by
        obtain⟨v2,hv2⟩:∃v2,σ 2=v2:=⟨_,rfl⟩;fin_cases v2
        . exact absurd (σ.injective (hv2.trans c1.symm)) (by decide)
        . exact absurd (σ.injective (hv2.trans hσ1.symm)) (by decide)
        . exact hv2
       intro i;have hfix:σ i=i:=(by fin_cases i<;>assumption);rw[hfix];exact Units.ext (Xb (ε i))
     . have b5:σ 1=2:=by
        obtain⟨v1,e7⟩:∃v1,σ 1=v1:=⟨_,rfl⟩;fin_cases v1
        . exact absurd (σ.injective (e7.trans c1.symm)) (by decide)
        . exact(hσ1 e7).elim
        . exact e7
       have c2:σ 2=1:=by
        obtain⟨v2,hv2⟩:∃v2,σ 2=v2:=⟨_,rfl⟩;fin_cases v2
        . exact absurd (σ.injective (hv2.trans c1.symm)) (by decide)
        . exact hv2
        . exact absurd (σ.injective (hv2.trans b5.symm)) (by decide)
       have hmem:=hc_stab (U 1*U 2) hb12
       have heq:(⟨c*(p 1*p 2)*c⁻¹,hPn.conj_mem _ (P.mul_mem (E 1) (E 2)) c⟩:P) =
        U 2^(ε 1:ℤ)*U 1^(ε 2:ℤ):=YR (by
        change c*(p 1*p 2)*c⁻¹=p 2^(ε 1:ℤ)*p 1^(ε 2:ℤ)
        calc c*(p 1*p 2)*c⁻¹=(c*p 1*c⁻¹)*(c*p 2*c⁻¹):=by group
         _=p 2^(ε 1:ℤ)*p 1^(ε 2:ℤ):=by rw[a8 1,a8 2,b5,c2])
       change(⟨c*(p 1*p 2)*c⁻¹,hPn.conj_mem _ (P.mul_mem (E 1) (E 2)) c⟩:P)∈KB at hmem;rw[heq] at hmem
       have d5:ε 1=ε 2:=by
        rcases X3 (ε 1) with h1|h1 <;>
        rcases X3 (ε 2) with h2|h2
        . exact Units.ext (h1.trans h2.symm)
        . exfalso;rw[h1,h2,ZR,zpow_neg_one] at hmem
          have hprod:=KB.mul_mem hb12 hmem
          have f9:U 1*U 2*(U 2*(U 1)⁻¹)=(U 2)⁻¹:=YR (by
           change p 1*p 2*(p 2*(p 1)⁻¹)=(p 2)⁻¹
           calc p 1*p 2*(p 2*(p 1)⁻¹)=p 1*(p 2*p 2)*(p 1)⁻¹:=by group
            _=p 1*(p 2)⁻¹*(p 1)⁻¹:=by rw[<-ZC,a4 2]
            _=(p 2)⁻¹*p 1*(p 1)⁻¹:=by rw[X (p 1) (E 1) (p 2)⁻¹ (P.inv_mem (E 2))]
            _=(p 2)⁻¹:=by group)
          rw[f9] at hprod;exact hb2 (by simpa using KB.inv_mem hprod)
        . exfalso;rw[h1,h2,ZR,zpow_neg_one] at hmem
          have hprod:=KB.mul_mem hb12 hmem
          have g0:U 1*U 2*((U 2)⁻¹*U 1)=(U 1)⁻¹:=YR (by
           change p 1*p 2*((p 2)⁻¹*p 1)=(p 1)⁻¹;have:p 1*p 2*((p 2)⁻¹*p 1)=p 1*p 1:=by group
           rw[this,<-ZC,a4 1])
          rw[g0] at hprod;exact hb1 (by simpa using KB.inv_mem hprod)
        . exact Units.ext (h1.trans h2.symm)
       intro i;fin_cases i
       . change ε (σ 0)*ε 0=1;rw[c1];exact Units.ext (Xb (ε 0))
       . change ε (σ 1)*ε 1=1;rw[b5,d5];exact Units.ext (Xb (ε 2))
       . change ε (σ 2)*ε 2=1;rw[c2,d5];exact Units.ext (Xb (ε 2))
    intro i;rw[c9 i,c4 i];simp
 rcases e4 with e8|d4
 . exact b2 K d9 b3 e8 a2 a3 c0
 . obtain⟨K',f1,a9,c0'⟩:=c7 (t 1) K d9 c0
   have Y:(t 1)⁻¹*p 0*t 1=(p 0)⁻¹/\(t 1)⁻¹*p 1*t 1=p 1/\(t 1)⁻¹*p 2*t 1=(p 2)⁻¹:=by
    refine⟨?_,?_,?_⟩
    . calc (t 1)⁻¹*p 0*t 1=(t 1)⁻¹*((t 1*p 0*(t 1)⁻¹)⁻¹)*t 1:=by rw[ht1.1,ZL]
       _=(p 0)⁻¹:=by group
    . calc (t 1)⁻¹*p 1*t 1=(t 1)⁻¹*(t 1*p 1*(t 1)⁻¹)*t 1:=by rw[ht1.2.1]
       _=p 1:=by group
    . calc (t 1)⁻¹*p 2*t 1=(t 1)⁻¹*((t 1*p 2*(t 1)⁻¹)⁻¹)*t 1:=by rw[ht1.2.2,ZL]
       _=(p 2)⁻¹:=by group
   apply b2 K' f1
   . rw[a9];convert K.inv_mem b3 using 1;exact YR Y.1
   . rw[a9];convert d4 using 1;apply YR
     change(t 1)⁻¹*(p 1*p 2)*t 1=p 1*(p 2)⁻¹
     calc (t 1)⁻¹*(p 1*p 2)*t 1=((t 1)⁻¹*p 1*t 1)*((t 1)⁻¹*p 2*t 1):=by group
      _=p 1*(p 2)⁻¹:=by rw[Y.2.1,Y.2.2]
   . intro h1;apply a2;have:=(a9 (U 1)).mp h1;convert this using 1;exact(YR Y.2.1).symm
   . intro h2;apply a3;have:=(a9 (U 2)).mp h2
     have g3:(U 2)⁻¹∈K:=(by convert this using 1;exact(YR Y.2.2).symm);simpa using K.inv_mem g3
   . exact c0'
lemma YG {H V:Type*}[Group H][Qq H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(a4:H)(j9:∀v:V,v^5=1)(c9:Function.Injective act)(d0:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(hox:orderOf a4=9)(d7:Nat.card (Subgroup.centralizer ({a4}:Set H))≤9)(k0:∀v:V,act a4 v=v->v=1)(f6:∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2)(N:Qo H)[hNn:N.Normal](k3:IsPGroup 2 N)(P:Qo H)[hPn:P.Normal](p:Fin 3->H)(E:∀i,p i∈P)(L:∀i,p i^3=1)(J:∀a∈P,∀b∈P,a*b=b*a)(a5:Nat.card P=27)(X:∀a:Fin 3->ZMod 3,p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1->a=0)(g5:a4*p 0*a4⁻¹=p 1)(g6:a4*p 1*a4⁻¹=p 2)(g7:a4*p 2*a4⁻¹=p 0)(d8:a4^3=p 0*p 1*p 2)(d5:∀g∈P,∀n∈N,g*n=n*g)(d9:P⊓N=⊥)(t:Fin 3->H)(ht0:t 0*p 0*(t 0)⁻¹=p 0/\t 0*p 1*(t 0)⁻¹=(p 1)⁻¹/\t 0*p 2*(t 0)⁻¹=(p 2)⁻¹)(ht1:t 1*p 0*(t 1)⁻¹=(p 0)⁻¹/\t 1*p 1*(t 1)⁻¹=p 1/\t 1*p 2*(t 1)⁻¹=(p 2)⁻¹)(ht2:t 2*p 0*(t 2)⁻¹=(p 0)⁻¹/\t 2*p 1*(t 2)⁻¹=(p 1)⁻¹/\t 2*p 2*(t 2)⁻¹=p 2)(a8:∀g:H,∃σ:Equiv.Perm (Fin 3),∃ε:Fin 3->ℤˣ,∀i:Fin 3,g*p i*g⁻¹=p (σ i)^(ε i:ℤ))(f7:∀g:H,(∀i:Fin 3,g*p i*g⁻¹=p i)->g∈P⊔N)(K:Qo P)(e0:Nat.card K=9)(e4:(⟨p 0,E 0⟩:P)∉K)(c3:(⟨p 1,E 1⟩:P)∉K)(e6:(⟨p 2,E 2⟩:P)∉K)(a7:∃v:V,v≠1/\∀k∈K,act k.1 v=v):False:=by
 classical
 haveI:Qq P:=Fintype.ofFinite P;have act_mul (a b:H) (w:V):act (a*b) w=act a (act b w):=by rw[Zw];rfl
 have Y (i:Fin 3):(p i)⁻¹=p i^2:=ZS (by rw[<-ZE,L i])
 have hp_zpow (i:Fin 3) (u:ℤˣ):p i^(u:ℤ)=p i^(if (u:ℤ)=1 then 1 else 2):=by
  rcases X3 u with h|h
  . simp[h]
  . simp[h,Y i]
 have hp_unique:=Yb p L X;have hCvP:=YK act c9 d0 P a5;let pP (i:Fin 3):P:=⟨p i,E i⟩;have b5:=Y8 act a4 j9 c9 d0 hox d7 k0 f6 N k3 P p E L J a5 X g5 g6 g7 d8 d5 d9 t ht0 ht1 ht2 a8 f7;have b9:=XY P p E L J X;have b6:=Yi act P
 have a6 (KC:Qo P) (hKC9:Nat.card KC=9)
  (hc01:pP 0*(pP 1)⁻¹∈KC) (hc12:pP 1*(pP 2)⁻¹∈KC)
  (hCvKC:∃v:V,v≠1/\∀k∈KC,act k.1 v=v):False:=by
  have d1:∀u:P,∀a:Fin 3->ZMod 3,
   u.1=p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val →
   (u∈KC<->a 0+a 1+a 2=0):=by
   let S:Qo P :=
    { carrier:={u|∃a:Fin 3->ZMod 3,u.1=p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val/\a 0+a 1+a 2=0}
      one_mem':=⟨0,by simp,by simp⟩
      mul_mem':=by
       rintro x y ⟨a,ha,has⟩ ⟨b,hb,hbs⟩;refine⟨a+b,?_,?_⟩
       . have W (i:Fin 3) (x y:ZMod 3):p i^(x+y).val=p i^x.val*p i^y.val:=by
          rw[<-ZM]
          have hm:∀n:ℕ,p i^n=p i^(n % 3):=λn=>by
           have hdiv:=Qb n 3
           conv_lhs=>rw[<-hdiv,ZM,ZO,L i,ZZ,ZF]
          rw[hm (x.val+y.val),ZMod.val_add]
         change x.1*y.1=p 0^(a 0+b 0).val*p 1^(a 1+b 1).val*p 2^(a 2+b 2).val;rw[ha,hb,W,W,W];have e7:=J _ (P.pow_mem (E 1) (a 1).val) _ (P.pow_mem (E 0) (b 0).val);have g8:=J _ (P.pow_mem (E 2) (a 2).val) _ (P.pow_mem (E 0) (b 0).val);have e8:=J _ (P.pow_mem (E 2) (a 2).val) _ (P.pow_mem (E 1) (b 1).val)
         calc p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val*(p 0^(b 0).val*p 1^(b 1).val*p 2^(b 2).val)=p 0^(a 0).val*p 1^(a 1).val*(p 2^(a 2).val*p 0^(b 0).val)*p 1^(b 1).val*p 2^(b 2).val:=by group
          _=p 0^(a 0).val*(p 1^(a 1).val*p 0^(b 0).val) *
           (p 2^(a 2).val*p 1^(b 1).val)*p 2^(b 2).val:=by rw[g8];group
          _=p 0^(a 0).val*p 0^(b 0).val *
           (p 1^(a 1).val*p 1^(b 1).val) *
           (p 2^(a 2).val*p 2^(b 2).val):=by rw[e7,e8];group
       . change(a 0+b 0)+(a 1+b 1)+(a 2+b 2)=0
         calc (a 0+b 0)+(a 1+b 1)+(a 2+b 2)=(a 0+a 1+a 2)+(b 0+b 1+b 2):=by ring
          _=0:=by rw[has,hbs,add_zero]
      inv_mem':=by
       rintro x ⟨a,ha,has⟩;refine⟨-a,?_,?_⟩
       . change x.1⁻¹=p 0^(-a 0).val*p 1^(-a 1).val*p 2^(-a 2).val
         symm;apply ZV;rw[ha];have c0 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
         have a0 (i:Fin 3):p i^(-a i).val*p i^(a i).val=1:=by
          rcases c0 (a i) with h0|h0|h0<;>rw[h0]
          . simp
          . rw[Xr,X4,<-ZM,L i]
          . rw[Xq,X8,<-ZM,L i]
         have e7:=J _ (P.pow_mem (E 1) (-a 1).val) _ (P.pow_mem (E 0) (a 0).val);have g8:=J _ (P.pow_mem (E 2) (-a 2).val) _ (P.pow_mem (E 0) (a 0).val);have e8:=J _ (P.pow_mem (E 2) (-a 2).val) _ (P.pow_mem (E 1) (a 1).val)
         calc p 0^(-a 0).val*p 1^(-a 1).val*p 2^(-a 2).val*(p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val)=p 0^(-a 0).val*p 1^(-a 1).val*(p 2^(-a 2).val*p 0^(a 0).val)*p 1^(a 1).val*p 2^(a 2).val:=by group
          _=p 0^(-a 0).val*(p 1^(-a 1).val*p 0^(a 0).val) *
           (p 2^(-a 2).val*p 1^(a 1).val)*p 2^(a 2).val:=by rw[g8];group
          _=(p 0^(-a 0).val*p 0^(a 0).val)*(p 1^(-a 1).val*p 1^(a 1).val) *
           (p 2^(-a 2).val*p 2^(a 2).val):=by rw[e7,e8];group
          _=1:=by rw[a0 0,a0 1,a0 2,ZG,ZG]
       . change -a 0+-a 1+-a 2=0
         calc -a 0+-a 1+-a 2 = -(a 0+a 1+a 2):=by ring
          _=0:=by rw[has,neg_zero] }
   have d6:S≤KC:=by
    rintro u ⟨a,ha,has⟩;have ha2:a 2 = -(a 0+a 1):=eq_neg_of_add_eq_zero_left (by rw[<-has];ring)
    have h1:(pP 0*(pP 1)⁻¹)^(a 0).val*(pP 1*(pP 2)⁻¹)^(a 0+a 1).val=u:=by
     apply YR;change(p 0*(p 1)⁻¹)^(a 0).val*(p 1*(p 2)⁻¹)^(a 0+a 1).val=u.1
     have W (i:Fin 3) (x y:ZMod 3):p i^(x+y).val=p i^x.val*p i^y.val:=by
      rw[<-ZM]
      have hm:∀n:ℕ,p i^n=p i^(n % 3):=λn=>by
       have hdiv:=Qb n 3
       conv_lhs=>rw[<-hdiv,ZM,ZO,L i,ZZ,ZF]
      rw[hm (x.val+y.val),ZMod.val_add]
     have c0 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
     have d2 (i:Fin 3) (x:ZMod 3):((p i)⁻¹)^x.val=p i^(-x).val:=by
      rcases c0 x with rfl|rfl|rfl
      . simp
      . rw[X4,Xr,ZN,Y i]
      . rw[X8,Xq,ZN,Y i,<-ZO,show 2*2=3+1 by rfl,ZM,L i,ZF,ZN]
     have e7:Qs (p 0) (p 1)⁻¹:=J _ (E 0) _ (P.inv_mem (E 1));have e8:Qs (p 1) (p 2)⁻¹:=J _ (E 1) _ (P.inv_mem (E 2));rw[e7.mul_pow,e8.mul_pow,d2,d2,<-ha2,ha];have j1:p 1^(-a 0).val*p 1^(a 0+a 1).val=p 1^(a 1).val:=by rw[<-W,neg_add_cancel_left]
     calc p 0^(a 0).val*p 1^(-a 0).val*(p 1^(a 0+a 1).val*p 2^(a 2).val)=p 0^(a 0).val*(p 1^(-a 0).val*p 1^(a 0+a 1).val)*p 2^(a 2).val:=by group
      _=p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val:=by rw[j1]
    rw[<-h1];exact KC.mul_mem (KC.pow_mem hc01 _) (KC.pow_mem hc12 _)
   have g9:9≤Nat.card S:=by
    let f:(ZMod 3 × ZMod 3)->S:=λq =>
     ⟨⟨p 0^q.1.val*p 1^q.2.val*p 2^(-(q.1+q.2)).val,
      P.mul_mem (P.mul_mem (P.pow_mem (E 0) _) (P.pow_mem (E 1) _)) (P.pow_mem (E 2) _)⟩,
      ⟨λi=>match i with | 0=>q.1|1=>q.2|2=>-(q.1+q.2),rfl,by ring⟩⟩
    have hf:Function.Injective f:=λq1 q2 he=>by
     have c1:=Zv (λu:S=>u.1.1) he;let a1:Fin 3->ZMod 3:=λi=>match i with | 0=>q1.1|1=>q1.2|2=>-(q1.1+q1.2);let a2:Fin 3->ZMod 3:=λi=>match i with | 0=>q2.1|1=>q2.2|2=>-(q2.1+q2.2);have h0:=XP P p E L J X (show p 0^(a1 0).val*p 1^(a1 1).val*p 2^(a1 2).val=p 0^(a2 0).val*p 1^(a2 1).val*p 2^(a2 2).val from c1);exact Prod.ext (congrFun h0 0) (congrFun h0 1)
    have hle:=Z6 f hf;rw[Nat.card_eq_fintype_card (α:=ZMod 3 × ZMod 3)] at hle;exact le_trans (by decide:9≤Fintype.card (ZMod 3 × ZMod 3)) hle
   have j2:S=KC:=YZ d6 (hKC9.trans_le g9);intro u a hua;rw[<-j2];constructor
   . rintro⟨b,hb,hbs⟩
     have hab:a=b:=XP P p E L J X (hua.symm.trans hb);rw[hab];exact hbs
   . intro has;exact⟨a,hua,has⟩
  apply b5 KC hKC9
  . rw[d1 _ (λ_=>1) (by change a4^3=p 0^1*p 1^1*p 2^1;rw[d8];simp)]
    decide
  . exact hCvKC
  . intro c ⟨k,hck⟩ hc_stab
    obtain⟨σ,ε,c2⟩:=a8 c;obtain⟨hσ2,f4⟩:=b9 c k hck σ ε c2
    have d3 (i j:Fin 3) (hij:i≠j) (hmem_ij:pP i*(pP j)⁻¹∈KC):ε i=ε j:=by
     have k4:=hc_stab (pP i*(pP j)⁻¹) hmem_ij;obtain⟨si,j7⟩:∃s,σ i=s:=⟨_,rfl⟩;obtain⟨sj,j8⟩:∃s,σ j=s:=⟨_,rfl⟩;have f9:si≠sj:=λh=>hij (σ.injective (j7.trans (h.trans j8.symm)));let b7:ZMod 3:=if (ε i:ℤ)=1 then 1 else 2;let b8:ZMod 3:=if (ε j:ℤ)=1 then 1 else 2;let a:Fin 3->ZMod 3:=λr=>if r=si then b7 else if r=sj then -b8 else 0
     have c1:c*(p i*(p j)⁻¹)*c⁻¹=p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val:=by
      have h1:c*(p i*(p j)⁻¹)*c⁻¹=p si^b7.val*p sj^(-b8).val:=by
       calc c*(p i*(p j)⁻¹)*c⁻¹=(c*p i*c⁻¹)*(c*p j*c⁻¹)⁻¹:=by group
        _=p si^(ε i:ℤ)*(p sj^(ε j:ℤ))⁻¹:=by rw[c2 i,c2 j,j7,j8]
        _=p si^b7.val*p sj^(-b8).val:=by
         dsimp[b7,b8];rcases X3 (ε i) with hi|hi <;>
         rcases X3 (ε j) with hj|hj
         . simp only[hi,hj,ite_true,ZR,show (1:ZMod 3).val=1 by decide,show (-1:ZMod 3).val=2 by decide,ZN,Y sj]
         . simp only[hi,hj,ite_true,show (-1:ℤ)≠1 by decide,ite_false,ZR,zpow_neg_one,ZL,show (1:ZMod 3).val=1 by decide,show (-2:ZMod 3).val=1 by decide,ZN]
         . simp only[hi,hj,ite_true,show (-1:ℤ)≠1 by decide,ite_false,ZR,zpow_neg_one,show (2:ZMod 3).val=2 by decide,show (-1:ZMod 3).val=2 by decide,Y si,Y sj]
         . simp only[hi,hj,show (-1:ℤ)≠1 by decide,ite_false,zpow_neg_one,ZL,show (2:ZMod 3).val=2 by decide,show (-2:ZMod 3).val=1 by decide,ZN,Y si]
      rw[h1]
      have U (r s:Fin 3) (n m:ℕ):p r^n*p s^m=p s^m*p r^n :=
       J _ (P.pow_mem (E r) n) _ (P.pow_mem (E s) m)
      have b4 (x:Fin 3):x=0\/x=1\/x=2:=(by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]);rcases b4 si with rfl|rfl|rfl<;>rcases b4 sj with rfl|rfl|rfl
      all_goals try exact(f9 rfl).elim
      . dsimp[a];rw[ZMod.val_zero,Q1,ZG]
      . dsimp[a];rw[ZMod.val_zero,Q1,ZG]
      . dsimp[a];rw[ZMod.val_zero,Q1,ZG];exact U _ _ _ _
      . dsimp[a];rw[ZMod.val_zero,Q1,ZF]
      . dsimp[a];rw[ZMod.val_zero,Q1,ZG];exact U _ _ _ _
      . dsimp[a];rw[ZMod.val_zero,Q1,ZF];exact U _ _ _ _
     have e9:a 0+a 1+a 2=0:=(d1 _ a c1).mp k4
     have f0:a 0+a 1+a 2=b7-b8:=by
      have b4 (x:Fin 3):x=0\/x=1\/x=2:=(by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]);rcases b4 si with rfl|rfl|rfl<;>rcases b4 sj with rfl|rfl|rfl
      all_goals try exact(f9 rfl).elim
      all_goals (dsimp[a];ring)
     rw[f0] at e9;have c7:b7=b8:=sub_eq_zero.mp e9;dsimp[b7,b8] at c7;rcases X3 (ε i) with hi|hi <;>
     rcases X3 (ε j) with hj|hj
     . exact Units.ext (hi.trans hj.symm)
     . exfalso;rw[hi,hj] at c7;simp only[ite_true,show (-1:ℤ)≠1 by decide,ite_false] at c7;exact(by decide:(1:ZMod 3)≠2) c7
     . exfalso;rw[hi,hj] at c7;simp only[ite_true,show (-1:ℤ)≠1 by decide,ite_false] at c7;exact(by decide:(2:ZMod 3)≠1) c7
     . exact Units.ext (hi.trans hj.symm)
    have f8:ε 0=ε 1:=d3 0 1 (by decide) hc01;have h12:ε 1=ε 2:=d3 1 2 (by decide) hc12
    have c4 (i:Fin 3):ε i=ε 0:=by
     have b4 (x:Fin 3):x=0\/x=1\/x=2:=(by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]);rcases b4 i with rfl|rfl|rfl
     . rfl
     . exact f8.symm
     . exact h12.symm.trans f8.symm
    intro i;rw[f4 i,c4 (σ i),c4 i];have hsq:ε 0*ε 0=1:=Units.ext (Xb (ε 0));rw[hsq];simp
 have d4 (i j:Fin 3) (hij:i≠j) (hi_out:pP i∉K) (hj_out:pP j∉K) :
  pP i*pP j∈K\/pP i*(pP j)⁻¹∈K:=by
  let S:Qo P:=Subgroup.closure ({pP i,pP j}:Set P)
  let S':Qo P :=
   { carrier:={u|∃a b:ZMod 3,u.1=p i^a.val*p j^b.val}
     one_mem':=⟨0,0,by simp⟩
     mul_mem':=by
      rintro x y ⟨a1,b1,hx⟩ ⟨a2,b2,hy⟩;refine⟨a1+a2,b1+b2,?_⟩
      have W (r:Fin 3) (x y:ZMod 3):p r^(x+y).val=p r^x.val*p r^y.val:=by
       rw[<-ZM]
       have hm:∀n:ℕ,p r^n=p r^(n % 3):=λn=>by
        have hdiv:=Qb n 3
        conv_lhs=>rw[<-hdiv,ZM,ZO,L r,ZZ,ZF]
       rw[hm (x.val+y.val),ZMod.val_add]
      change x.1*y.1=p i^(a1+a2).val*p j^(b1+b2).val;rw[hx,hy,W,W];have c:=J _ (P.pow_mem (E j) b1.val) _ (P.pow_mem (E i) a2.val)
      calc p i^a1.val*p j^b1.val*(p i^a2.val*p j^b2.val)=p i^a1.val*(p j^b1.val*p i^a2.val)*p j^b2.val:=by group
       _=p i^a1.val*p i^a2.val*(p j^b1.val*p j^b2.val):=by rw[c];group
     inv_mem':=by
      rintro x ⟨a,b,hx⟩;refine⟨-a,-b,?_⟩;change x.1⁻¹=p i^(-a).val*p j^(-b).val
      symm;apply ZV;rw[hx];have c0 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
      have a0 (s:Fin 3) (x:ZMod 3):p s^(-x).val*p s^x.val=1:=by
       rcases c0 x with rfl|rfl|rfl
       . simp
       . rw[Xr,X4,<-ZM,L s]
       . rw[Xq,X8,<-ZM,L s]
      have c:=J _ (P.pow_mem (E j) (-b).val) _ (P.pow_mem (E i) a.val)
      calc p i^(-a).val*p j^(-b).val*(p i^a.val*p j^b.val)=p i^(-a).val*(p j^(-b).val*p i^a.val)*p j^b.val:=by group
       _=(p i^(-a).val*p i^a.val)*(p j^(-b).val*p j^b.val):=by rw[c];group
       _=1:=by rw[a0,a0,ZG] }
  have hle:S≤S':=by
   rw[Zo];intro u hu;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hu;rcases hu with rfl|rfl
   . exact⟨1,0,by change p i=p i^(1:ZMod 3).val*p j^(0:ZMod 3).val;rw[X4,ZMod.val_zero,ZN,Q1,ZG]⟩
   . exact⟨0,1,by change p j=p i^(0:ZMod 3).val*p j^(1:ZMod 3).val;rw[X4,ZMod.val_zero,ZN,Q1,ZF]⟩
  have g9:Nat.card S=9:=by
   let f:(ZMod 3 × ZMod 3)->S:=λq =>
    ⟨pP i^q.1.val*pP j^q.2.val,
     S.mul_mem (S.pow_mem (Zn (by simp)) _) (S.pow_mem (Zn (by simp)) _)⟩
   have hf:Function.Injective f:=λq1 q2 he=>by
    have c1:p i^q1.1.val*p j^q1.2.val=p i^q2.1.val*p j^q2.2.val :=
     Zv (λu:S=>u.1.1) he
    let a:Fin 3->ZMod 3:=λr=>if r=i then q1.1-q2.1 else if r=j then q1.2-q2.2 else 0
    have W (r:Fin 3) (x y:ZMod 3):p r^(x+y).val=p r^x.val*p r^y.val:=by
     rw[<-ZM]
     have hm:∀n:ℕ,p r^n=p r^(n % 3):=λn=>by
      have hdiv:=Qb n 3
      conv_lhs=>rw[<-hdiv,ZM,ZO,L r,ZZ,ZF]
     rw[hm (x.val+y.val),ZMod.val_add]
    have hsub:p i^(q1.1-q2.1).val*p j^(q1.2-q2.2).val=1:=by
     have hmul:(p i^(q1.1-q2.1).val*p j^(q1.2-q2.2).val) *
      (p i^q2.1.val*p j^q2.2.val)=p i^q1.1.val*p j^q1.2.val:=by
      have c:=J _ (P.pow_mem (E j) (q1.2-q2.2).val) _ (P.pow_mem (E i) q2.1.val);have h1:q1.1=(q1.1-q2.1)+q2.1:=(by ring);have h2:q1.2=(q1.2-q2.2)+q2.2:=by ring
      conv_rhs=>rw[h1,h2,W,W]
      calc p i^(q1.1-q2.1).val*p j^(q1.2-q2.2).val*(p i^q2.1.val*p j^q2.2.val)=p i^(q1.1-q2.1).val*(p j^(q1.2-q2.2).val*p i^q2.1.val)*p j^q2.2.val:=by group
       _=p i^(q1.1-q2.1).val*p i^q2.1.val*(p j^(q1.2-q2.2).val*p j^q2.2.val):=by rw[c];group
     change p i^q1.1.val*p j^q1.2.val=p i^q2.1.val*p j^q2.2.val at c1;rw[c1] at hmul;exact mul_right_cancel (b:=p i^q2.1.val*p j^q2.2.val) (by simpa using hmul)
    have hbad:p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1:=by
     have U (r s:Fin 3) (n m:ℕ):p r^n*p s^m=p s^m*p r^n :=
      J _ (P.pow_mem (E r) n) _ (P.pow_mem (E s) m)
     have b4 (x:Fin 3):x=0\/x=1\/x=2:=(by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]);rcases b4 i with rfl|rfl|rfl<;>rcases b4 j with rfl|rfl|rfl
     all_goals try exact(hij rfl).elim
     . dsimp[a];rw[ZMod.val_zero,Q1,ZG];exact hsub
     . dsimp[a];rw[ZMod.val_zero,Q1,ZG];exact hsub
     . dsimp[a];rw[ZMod.val_zero,Q1,ZG,U];exact hsub
     . dsimp[a];rw[ZMod.val_zero,Q1,ZF];exact hsub
     . dsimp[a];rw[ZMod.val_zero,Q1,ZG,U];exact hsub
     . dsimp[a];rw[ZMod.val_zero,Q1,ZF,U];exact hsub
    have j3:=X a hbad;have h1:=congrFun j3 i;have h2:=congrFun j3 j;simp only[a,ite_true,hij.symm,ite_false] at h1 h2;exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
   have h9le:9≤Nat.card S:=by have:=Z6 f hf;rw[Nat.card_eq_fintype_card (α:=ZMod 3 × ZMod 3)] at this;exact le_trans (by decide) this
   have j4:S≠⊤:=by
    intro htop;let r:Fin 3:=if i≠0/\j≠0 then 0 else if i≠1/\j≠1 then 1 else 2;have hri:r≠i:=(by fin_cases i<;>fin_cases j<;>simp[r]);have hrj:r≠j:=(by fin_cases i<;>fin_cases j<;>simp[r]);obtain⟨a,b,g0⟩:=hle (htop.symm▸YX (pP r));let v:Fin 3->ZMod 3:=λs=>if s=r then 1 else if s=i then -a else if s=j then -b else 0
    have hbad:p 0^(v 0).val*p 1^(v 1).val*p 2^(v 2).val=1:=by
     have c0 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
     have a0 (s:Fin 3) (x:ZMod 3):(p s^x.val)⁻¹=p s^(-x).val:=by
      rcases c0 x with rfl|rfl|rfl
      . simp
      . rw[X4,Xr,ZN,Y s]
      . rw[X8,Xq,ZN]
        exact ZS (by rw[<-ZD,L s])
     have h1:p r*p i^(-a).val*p j^(-b).val=1:=by
      change p r=p i^a.val*p j^b.val at g0;rw[g0,<-a0,<-a0];have c:=J _ (P.pow_mem (E j) b.val) _ (P.inv_mem (P.pow_mem (E i) a.val))
      calc p i^a.val*p j^b.val*(p i^a.val)⁻¹*(p j^b.val)⁻¹=p i^a.val*(p j^b.val*(p i^a.val)⁻¹)*(p j^b.val)⁻¹:=by group
       _=p i^a.val*((p i^a.val)⁻¹*p j^b.val)*(p j^b.val)⁻¹:=by rw[c]
       _=1:=by group
     have U (s1 s2:Fin 3) (n m:ℕ):p s1^n*p s2^m=p s2^m*p s1^n :=
      J _ (P.pow_mem (E s1) n) _ (P.pow_mem (E s2) m)
     have b4 (x:Fin 3):x=0\/x=1\/x=2:=(by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]);rcases b4 i with rfl|rfl|rfl<;>rcases b4 j with rfl|rfl|rfl
     all_goals try exact(hij rfl).elim
     . dsimp[r,v] at h1 ⊢;rw[X4,ZN]
       rw[<-h1];calc p 0^(-a).val*p 1^(-b).val*p 2=p 0^(-a).val*(p 1^(-b).val*p 2^1):=by rw[ZN];group
        _=p 0^(-a).val*(p 2^1*p 1^(-b).val):=by rw[U 1 2]
        _=(p 0^(-a).val*p 2^1)*p 1^(-b).val:=by group
        _=(p 2^1*p 0^(-a).val)*p 1^(-b).val:=by rw[U 0 2]
        _=p 2*p 0^(-a).val*p 1^(-b).val:=by rw[ZN]
     . dsimp[r,v] at h1 ⊢;rw[X4,ZN]
       rw[<-h1];calc p 0^(-a).val*p 1*p 2^(-b).val=(p 0^(-a).val*p 1^1)*p 2^(-b).val:=by rw[ZN]
        _=p 1^1*p 0^(-a).val*p 2^(-b).val:=by rw[U 0 1]
        _=p 1*p 0^(-a).val*p 2^(-b).val:=by rw[ZN]
     . dsimp[r,v] at h1 ⊢;rw[X4,ZN]
       rw[<-h1];calc p 0^(-b).val*p 1^(-a).val*p 2=p 0^(-b).val*(p 1^(-a).val*p 2^1):=by rw[ZN];group
        _=p 0^(-b).val*(p 2^1*p 1^(-a).val):=by rw[U 1 2]
        _=(p 0^(-b).val*p 2^1)*p 1^(-a).val:=by group
        _=(p 2^1*p 0^(-b).val)*p 1^(-a).val:=by rw[U 0 2]
        _=p 2^1*(p 0^(-b).val*p 1^(-a).val):=by group
        _=p 2*p 1^(-a).val*p 0^(-b).val:=by rw[ZN,U 0 1];group
     . dsimp[r,v] at h1 ⊢;rw[X4,ZN]
       exact h1
     . dsimp[r,v] at h1 ⊢;rw[X4,ZN]
       rw[<-h1];calc p 0^(-b).val*p 1*p 2^(-a).val=(p 0^(-b).val*p 1^1)*p 2^(-a).val:=by rw[ZN]
        _=p 1^1*(p 0^(-b).val*p 2^(-a).val):=by rw[U 0 1];group
        _=p 1*p 2^(-a).val*p 0^(-b).val:=by rw[ZN,U 0 2];group
     . dsimp[r,v] at h1 ⊢;rw[X4,ZN]
       rw[<-h1];calc p 0*p 1^(-b).val*p 2^(-a).val=p 0*(p 1^(-b).val*p 2^(-a).val):=by group
        _=p 0*p 2^(-a).val*p 1^(-b).val:=by rw[U 1 2];group
    have j5:=congrFun (X v hbad) r;simp only[v,ite_true] at j5;exact(by decide:(1:ZMod 3)≠0) j5
   have hd:=S.card_subgroup_dvd_card;rw[a5] at hd;obtain⟨m,_,hm⟩:=(Q8 Nat.prime_three (m:=3)).mp hd;interval_cases m<;>try omega
   exfalso;exact j4 (Zi _ (by rw[hm,a5];norm_num))
  have f1:K⊓S≠⊥:=by
   intro hbot;let j0:K × S->P:=λq=>q.1.1*q.2.1
   have j6:Function.Injective j0:=λ⟨k1,s1⟩ ⟨k2,s2⟩ he=>by
    have hmem:k2.1⁻¹*k1.1∈K⊓S:=⟨K.mul_mem (K.inv_mem k2.2) k1.2,by
     have:k2.1⁻¹*k1.1=s2.1*s1.1⁻¹:=by
      dsimp[j0] at he
      calc k2.1⁻¹*k1.1=k2.1⁻¹*(k1.1*s1.1)*s1.1⁻¹:=by group
       _=k2.1⁻¹*(k2.1*s2.1)*s1.1⁻¹:=by rw[he]
       _=s2.1*s1.1⁻¹:=by group
     rw[this];exact S.mul_mem s2.2 (S.inv_mem s1.2)⟩
    rw[hbot] at hmem;have hk:k1=k2:=YR (inv_mul_eq_one.mp hmem).symm;subst hk;exact Prod.ext rfl (YR (mul_left_cancel he))
   have hle:=Z6 j0 j6;rw[Qd,e0,g9,a5] at hle;omega
  haveI:Qr (K⊓S:Qo P):=(K⊓S).nontrivial_iff_ne_bot.mpr f1;obtain⟨u,k5⟩:=exists_ne (1:(K⊓S:Qo P));have c8:∃a b:ZMod 3,u.1.1=p i^a.val*p j^b.val:=hle u.2.2;obtain⟨a,b,hab⟩:=c8;have c5:u.1∈K:=u.2.1;have c0 (x:ZMod 3):x=0\/x=1\/x=2:=(by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]);rcases c0 a with rfl|rfl|rfl<;>rcases c0 b with rfl|rfl|rfl
  . exfalso;exact k5 (YR (YR (by simpa[ZMod.val_zero] using hab)))
  . exfalso;apply hj_out;convert c5 using 1;apply YR
    exact(show u.1.1=p j by simpa[ZMod.val_zero,X4] using hab).symm
  . exfalso;have hsq:=K.pow_mem c5 2
    apply hj_out;convert hsq using 1;apply YR;change p j=u.1.1^2;rw[hab,ZMod.val_zero,Q1,ZF,X8,<-ZO,show 2*2=3+1 by rfl,ZM,L j,ZF,ZN]
  . exfalso;apply hi_out;convert c5 using 1;apply YR
    exact(show u.1.1=p i by simpa[ZMod.val_zero,X4] using hab).symm
  . left;convert c5 using 1;exact(YR (by simpa[X4] using hab)).symm
  . right;convert c5 using 1;apply YR
    change p i*(p j)⁻¹=u.1.1;rw[hab,X4,X8,ZN,Y j]
  . exfalso;have hsq:=K.pow_mem c5 2
    apply hi_out;convert hsq using 1;apply YR;change p i=u.1.1^2;rw[hab,ZMod.val_zero,Q1,ZG,X8,<-ZO,show 2*2=3+1 by rfl,ZM,L i,ZF,ZN]
  . right;have hsq:=K.pow_mem c5 2
    convert hsq using 1;apply YR;change p i*(p j)⁻¹=u.1.1^2;rw[hab,X8,X4,ZN];have c:Qs (p i^2) (p j):=J _ (P.pow_mem (E i) 2) _ (E j);rw[c.mul_pow,<-ZO,show 2*2=3+1 by rfl,ZM,L i,ZF,ZN,Y j]
  . left;have hsq:=K.pow_mem c5 2
    convert hsq using 1;apply YR;change p i*p j=u.1.1^2;rw[hab,X8];have c:Qs (p i^2) (p j^2):=J _ (P.pow_mem (E i) 2) _ (P.pow_mem (E j) 2);rw[c.mul_pow,<-ZO,<-ZO,show 2*2=3+1 by rfl,ZM,ZM,L i,L j,ZF,ZF,ZN,ZN]
 have f8:=d4 0 1 (by decide) e4 c3;have h12:=d4 1 2 (by decide) c3 e6;rcases f8 with h01p|h01m<;>rcases h12 with g3|g4
 ·
  obtain⟨K',c6,a3,a7'⟩:=b6 (t 1) K e0 a7
  have a9:(t 1)⁻¹*p 0*t 1=(p 0)⁻¹/\(t 1)⁻¹*p 1*t 1=p 1/\(t 1)⁻¹*p 2*t 1=(p 2)⁻¹ :=
   ⟨by calc (t 1)⁻¹*p 0*t 1=(t 1)⁻¹*(t 1*p 0*(t 1)⁻¹)⁻¹*t 1:=by rw[ht1.1,ZL]
    _=(p 0)⁻¹:=by group,
    by calc (t 1)⁻¹*p 1*t 1=(t 1)⁻¹*(t 1*p 1*(t 1)⁻¹)*t 1:=by rw[ht1.2.1]
        _=p 1:=by group,
    by calc (t 1)⁻¹*p 2*t 1=(t 1)⁻¹*(t 1*p 2*(t 1)⁻¹)⁻¹*t 1:=by rw[ht1.2.2,ZL]
        _=(p 2)⁻¹:=by group⟩
  apply a6 K' c6
  . rw[a3];convert K.inv_mem h01p using 1;apply YR
    change(t 1)⁻¹*(p 0*(p 1)⁻¹)*t 1=(p 0*p 1)⁻¹;rw[Q5,J (p 1)⁻¹ (P.inv_mem (E 1)) (p 0)⁻¹ (P.inv_mem (E 0))]
    calc (t 1)⁻¹*(p 0*(p 1)⁻¹)*t 1=((t 1)⁻¹*p 0*t 1)*((t 1)⁻¹*p 1*t 1)⁻¹:=by group
     _=(p 0)⁻¹*(p 1)⁻¹:=by rw[a9.1,a9.2.1]
  . rw[a3];convert g3 using 1;apply YR
    change(t 1)⁻¹*(p 1*(p 2)⁻¹)*t 1=p 1*p 2
    calc (t 1)⁻¹*(p 1*(p 2)⁻¹)*t 1=((t 1)⁻¹*p 1*t 1)*((t 1)⁻¹*p 2*t 1)⁻¹:=by group
     _=p 1*p 2:=by rw[a9.2.1,a9.2.2,ZL]
  . exact a7'
 ·
  obtain⟨K',c6,a3,a7'⟩:=b6 (t 0) K e0 a7
  have b0:(t 0)⁻¹*p 0*t 0=p 0/\(t 0)⁻¹*p 1*t 0=(p 1)⁻¹/\(t 0)⁻¹*p 2*t 0=(p 2)⁻¹ :=
   ⟨by calc (t 0)⁻¹*p 0*t 0=(t 0)⁻¹*(t 0*p 0*(t 0)⁻¹)*t 0:=by rw[ht0.1]
    _=p 0:=by group,
    by calc (t 0)⁻¹*p 1*t 0=(t 0)⁻¹*(t 0*p 1*(t 0)⁻¹)⁻¹*t 0:=by rw[ht0.2.1,ZL]
        _=(p 1)⁻¹:=by group,
    by calc (t 0)⁻¹*p 2*t 0=(t 0)⁻¹*(t 0*p 2*(t 0)⁻¹)⁻¹*t 0:=by rw[ht0.2.2,ZL]
        _=(p 2)⁻¹:=by group⟩
  apply a6 K' c6
  . rw[a3];convert h01p using 1;apply YR
    change(t 0)⁻¹*(p 0*(p 1)⁻¹)*t 0=p 0*p 1
    calc (t 0)⁻¹*(p 0*(p 1)⁻¹)*t 0=((t 0)⁻¹*p 0*t 0)*((t 0)⁻¹*p 1*t 0)⁻¹:=by group
     _=p 0*p 1:=by rw[b0.1,b0.2.1,ZL]
  . rw[a3];convert K.inv_mem g4 using 1;apply YR
    change(t 0)⁻¹*(p 1*(p 2)⁻¹)*t 0=(p 1*(p 2)⁻¹)⁻¹;rw[Q5,ZL,J (p 2) (E 2) (p 1)⁻¹ (P.inv_mem (E 1))]
    calc (t 0)⁻¹*(p 1*(p 2)⁻¹)*t 0=((t 0)⁻¹*p 1*t 0)*((t 0)⁻¹*p 2*t 0)⁻¹:=by group
     _=(p 1)⁻¹*p 2:=by rw[b0.2.1,b0.2.2,ZL]
  . exact a7'
 ·
  obtain⟨K',c6,a3,a7'⟩:=b6 (t 2) K e0 a7
  have b3:(t 2)⁻¹*p 0*t 2=(p 0)⁻¹/\(t 2)⁻¹*p 1*t 2=(p 1)⁻¹/\(t 2)⁻¹*p 2*t 2=p 2 :=
   ⟨by calc (t 2)⁻¹*p 0*t 2=(t 2)⁻¹*(t 2*p 0*(t 2)⁻¹)⁻¹*t 2:=by rw[ht2.1,ZL]
    _=(p 0)⁻¹:=by group,
    by calc (t 2)⁻¹*p 1*t 2=(t 2)⁻¹*(t 2*p 1*(t 2)⁻¹)⁻¹*t 2:=by rw[ht2.2.1,ZL]
        _=(p 1)⁻¹:=by group,
    by calc (t 2)⁻¹*p 2*t 2=(t 2)⁻¹*(t 2*p 2*(t 2)⁻¹)*t 2:=by rw[ht2.2.2]
        _=p 2:=by group⟩
  apply a6 K' c6
  . rw[a3];convert K.inv_mem h01m using 1;apply YR
    change(t 2)⁻¹*(p 0*(p 1)⁻¹)*t 2=(p 0*(p 1)⁻¹)⁻¹;rw[Q5,ZL,J (p 1) (E 1) (p 0)⁻¹ (P.inv_mem (E 0))]
    calc (t 2)⁻¹*(p 0*(p 1)⁻¹)*t 2=((t 2)⁻¹*p 0*t 2)*((t 2)⁻¹*p 1*t 2)⁻¹:=by group
     _=(p 0)⁻¹*p 1:=by rw[b3.1,b3.2.1,ZL]
  . rw[a3];convert K.inv_mem g3 using 1;apply YR
    change(t 2)⁻¹*(p 1*(p 2)⁻¹)*t 2=(p 1*p 2)⁻¹;rw[Q5,J (p 2)⁻¹ (P.inv_mem (E 2)) (p 1)⁻¹ (P.inv_mem (E 1))]
    calc (t 2)⁻¹*(p 1*(p 2)⁻¹)*t 2=((t 2)⁻¹*p 1*t 2)*((t 2)⁻¹*p 2*t 2)⁻¹:=by group
     _=(p 1)⁻¹*(p 2)⁻¹:=by rw[b3.2.1,b3.2.2]
  . exact a7'
 ·
  exact a6 K e0 h01m g4 a7
lemma Yg {H V:Type*}[Group H][Qq H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(E:H)(c3:∀v:V,v^5=1)(b1:Function.Injective act)(b2:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(hox:orderOf E=9)(b3:Nat.card (Subgroup.centralizer ({E}:Set H))≤9)(c4:∀v:V,act E v=v->v=1)(b8:∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2)(N:Qo H)[hNn:N.Normal](c5:IsPGroup 2 N)(P:Qo H)[hPn:P.Normal](p:Fin 3->H)(a4:∀i,p i∈P)(a1:∀i,p i^3=1)(a2:∀a∈P,∀b∈P,a*b=b*a)(a6:Nat.card P=27)(L:∀a:Fin 3->ZMod 3,p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1->a=0)(b4:E*p 0*E⁻¹=p 1)(a8:E*p 1*E⁻¹=p 2)(a9:E*p 2*E⁻¹=p 0)(c1:E^3=p 0*p 1*p 2)(b0:∀g∈P,∀n∈N,g*n=n*g)(b5:P⊓N=⊥)(t:Fin 3->H)(ht0:t 0*p 0*(t 0)⁻¹=p 0/\t 0*p 1*(t 0)⁻¹=(p 1)⁻¹/\t 0*p 2*(t 0)⁻¹=(p 2)⁻¹)(ht1:t 1*p 0*(t 1)⁻¹=(p 0)⁻¹/\t 1*p 1*(t 1)⁻¹=p 1/\t 1*p 2*(t 1)⁻¹=(p 2)⁻¹)(ht2:t 2*p 0*(t 2)⁻¹=(p 0)⁻¹/\t 2*p 1*(t 2)⁻¹=(p 1)⁻¹/\t 2*p 2*(t 2)⁻¹=p 2)(W:∀g:H,∃σ:Equiv.Perm (Fin 3),∃ε:Fin 3->ℤˣ,∀i:Fin 3,g*p i*g⁻¹=p (σ i)^(ε i:ℤ))(b9:∀g:H,(∀i:Fin 3,g*p i*g⁻¹=p i)->g∈P⊔N):False:=by
 classical
 haveI:Qq P:=Fintype.ofFinite P;obtain⟨K0,a3,v0,a5,a0⟩:=XW act c3 b1 b2 P p a4 a1 a2 a6 L;let pP (i:Fin 3):P:=⟨p i,a4 i⟩;have a7:=Yi act P;have X:=YE act E c3 b1 b2 hox b3 c4 b8 N c5 P p a4 a1 a2 a6 L b4 a8 a9 c1 b0 b5 t ht0 ht1 ht2 W b9;have Y:=YJ act E c3 b1 b2 hox b3 c4 b8 N c5 P p a4 a1 a2 a6 L b4 a8 a9 c1 b0 b5 t ht0 ht1 ht2 W b9;have c0:=YG act E c3 b1 b2 hox b3 c4 b8 N c5 P p a4 a1 a2 a6 L b4 a8 a9 c1 b0 b5 t ht0 ht1 ht2 W b9
 have U:E⁻¹*p 0*E=p 2/\E⁻¹*p 1*E=p 0/\E⁻¹*p 2*E=p 1 :=
  ⟨by rw[<-a9];group,by rw[<-b4];group,by rw[<-a8];group⟩
 by_cases h0:pP 0∈K0<;>by_cases h1:pP 1∈K0<;>by_cases h2:pP 2∈K0
 ·
  exfalso
  have c2:27≤Nat.card K0:=by
   let f:(Fin 3->ZMod 3)->K0:=λa =>
    ⟨pP 0^(a 0).val*pP 1^(a 1).val*pP 2^(a 2).val,
     K0.mul_mem (K0.mul_mem (K0.pow_mem h0 _) (K0.pow_mem h1 _)) (K0.pow_mem h2 _)⟩
   have hf:Function.Injective f:=λa b hab=>by
    have c6:p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val =
     p 0^(b 0).val*p 1^(b 1).val*p 2^(b 2).val:=Zv (λu:K0=>u.1.1) hab
    exact XP P p a4 a1 a2 L c6
   have hle:=Z6 f hf;rw[Nat.card_eq_fintype_card (α:=Fin 3->ZMod 3)] at hle;exact le_trans (by decide:27≤Fintype.card (Fin 3->ZMod 3)) hle
  rw[a3] at c2;omega
 ·
  obtain⟨K',b6,J,b7'⟩:=a7 E K0 a3 ⟨v0,a5,a0⟩
  exact X K' b6
   ((J (pP 1)).mpr (by convert h0 using 1;exact YR U.2.1))
   ((J (pP 2)).mpr (by convert h1 using 1;exact YR U.2.2)) b7'
 ·
  obtain⟨K',b6,J,b7'⟩:=a7 E⁻¹ K0 a3 ⟨v0,a5,a0⟩
  exact X K' b6
   ((J (pP 1)).mpr (by convert h2 using 1;exact YR (by change E⁻¹⁻¹*p 1*E⁻¹=p 2;rw[ZL,a8])))
   ((J (pP 2)).mpr (by convert h0 using 1;exact YR (by change E⁻¹⁻¹*p 2*E⁻¹=p 0;rw[ZL,a9]))) b7'
 ·
  exact Y K0 a3 h0 h1 h2 ⟨v0,a5,a0⟩
 ·
  exact X K0 a3 h1 h2 ⟨v0,a5,a0⟩
 ·
  obtain⟨K',b6,J,b7'⟩:=a7 E⁻¹ K0 a3 ⟨v0,a5,a0⟩
  exact Y K' b6
   ((J (pP 0)).mpr (by convert h1 using 1;exact YR (by change E⁻¹⁻¹*p 0*E⁻¹=p 1;rw[ZL,b4])))
   (λh=>h2 (by have:=(J (pP 1)).mp h;convert this using 1;exact(YR (by change E⁻¹⁻¹*p 1*E⁻¹=p 2;rw[ZL,a8])).symm))
   (λh=>h0 (by have:=(J (pP 2)).mp h;convert this using 1;exact(YR (by change E⁻¹⁻¹*p 2*E⁻¹=p 0;rw[ZL,a9])).symm)) b7'
 ·
  obtain⟨K',b6,J,b7'⟩:=a7 E K0 a3 ⟨v0,a5,a0⟩
  exact Y K' b6
   ((J (pP 0)).mpr (by convert h2 using 1;exact YR U.1))
   (λh=>h0 (by have:=(J (pP 1)).mp h;convert this using 1;exact(YR U.2.1).symm))
   (λh=>h1 (by have:=(J (pP 2)).mp h;convert this using 1;exact(YR U.2.2).symm)) b7'
 ·
  exact c0 K0 a3 h0 h1 h2 ⟨v0,a5,a0⟩
end Branch2_3
section Branch2_2C
lemma XO:(1:ZMod 3).val=1:=rfl
lemma Y0:(2:ZMod 3).val=2:=rfl
lemma Yt:(-1:ZMod 3).val=2:=rfl
lemma Yq:(-2:ZMod 3).val=1:=rfl
lemma YB:(1:ZMod 3)≠0:=by decide
lemma YI:-(1:ZMod 3)≠1:=by decide
lemma YH:-(2:ZMod 3)≠2:=by decide
lemma YL {E:Type*}[Group E][Finite E](c0:IsPGroup 3 E)(a4:commutator E≠⊥):Subgroup.closure ({g:E|∃a:E,∃b∈commutator E,g=a*b*a⁻¹*b⁻¹} ∪ {g:E|∃b∈commutator E,g=b^3})<commutator E:=by
 classical
 haveI:Fact (Qt 3):=⟨Z2⟩;let K2:Qo E:=commutator E
 let a3:Qo E :=
  Subgroup.closure ({g:E|∃a:E,∃b∈K2,g=a*b*a⁻¹*b⁻¹} ∪
   {g:E|∃b∈K2,g=b^3})
 have a0:a3≤K2:=by
  rw[Zo];rintro _ (⟨a,b,hb,rfl⟩|⟨b,hb,rfl⟩)
  . exact K2.mul_mem ((inferInstance:(commutator E).Normal).conj_mem b hb a) (K2.inv_mem hb)
  . exact K2.pow_mem hb 3
 apply Q2 a0;intro heq;let S:Set (Qo E):={N|N.Normal/\N<K2};have Y:S.Finite:=Set.toFinite _;let b4:=Y.toFinset;have b7:b4.Nonempty:=⟨⊥,Y.mem_toFinset.mpr ⟨inferInstance,bot_lt_iff_ne_bot.mpr a4⟩⟩;obtain⟨N0,b2,b3⟩:=Finset.exists_max_image b4 (λN=>Nat.card N) b7;have L:=Y.mem_toFinset.mp b2;haveI:N0.Normal:=L.1;let U:=QuotientGroup.mk' N0;let Q0:=E⧸N0;let J:Qo Q0:=K2.map U
 haveI:J.Normal:=⟨by
  rintro _ ⟨k,hk,rfl⟩ y;obtain⟨p,rfl⟩:=YQ N0 y
  exact⟨p*k*p⁻¹,(inferInstance:(commutator E).Normal).conj_mem k hk p,by simp only[Zw,Zx];rfl⟩⟩
 have a1:IsPGroup 3 Q0:=c0.to_quotient N0
 have a6:J≠⊥:=λhb=>by
  apply L.2.ne;apply Qf L.2.le;intro g hg;have h1:U g∈J:=⟨g,hg,rfl⟩;rw[hb] at h1;exact(YP g).mp h1
 have a8:(J⊓Subgroup.center Q0)≠⊥:=by
  haveI:Qr J:=J.nontrivial_iff_ne_bot.mpr a6
  letI:MulAction Q0 J :=
   { smul:=λy u=>⟨y*u.1*y⁻¹,‹J.Normal›.conj_mem u.1 u.2 y⟩
     one_smul:=λu=>YR (by change 1*u.1*1⁻¹=u.1;simp)
     mul_smul:=λy1 y2 u=>YR (by change(y1*y2)*u.1*(y1*y2)⁻¹=y1*(y2*u.1*y2⁻¹)*y1⁻¹;group) }
  have hmod:=a1.card_modEq_card_fixedPoints (α:=J);have a7:(1:J)∈MulAction.fixedPoints Q0 J:=λy=>YR (by change y*1*y⁻¹=1;group)
  have c1:3∣Nat.card J :=
   (a1.to_subgroup J).card_eq_or_dvd.resolve_left
    (λh1=>(ZY.mpr (Zm.mp h1).1) inferInstance)
  have a5:1<Nat.card (MulAction.fixedPoints Q0 J):=by
   have hpos:0<Nat.card (MulAction.fixedPoints Q0 J) :=
    Nat.card_pos_iff.mpr ⟨⟨1,a7⟩,inferInstance⟩
   have a9:3∣Nat.card (MulAction.fixedPoints Q0 J):=(by have h1:=hmod.symm;rw[Nat.ModEq] at h1;exact Nat.dvd_of_mod_eq_zero (by rw[h1,Nat.dvd_iff_mod_eq_zero.mp c1]));have hle:=Qa hpos a9;omega
  haveI:Qr (MulAction.fixedPoints Q0 J):=Zd.mp a5;obtain⟨⟨u,hu⟩,hune⟩:=exists_ne (⟨1,a7⟩:MulAction.fixedPoints Q0 J);intro hb
  have b5:u.1∈J⊓Subgroup.center Q0:=⟨u.2,YU.mpr λy=>by
   have h1:y*u.1*y⁻¹=u.1:=Zv Subtype.val (hu y)
   exact Zs.mp h1⟩
  rw[hb] at b5;exact hune (YR (YR b5))
 have c2:3∣Nat.card (J⊓Subgroup.center Q0:Qo Q0) :=
  (a1.to_subgroup _).card_eq_or_dvd.resolve_left
   (λh1=>a8 (Zh _ h1))
 obtain⟨z0,b9⟩:=exists_prime_orderOf_dvd_card' (G:=(J⊓Subgroup.center Q0:Qo Q0)) 3 c2;let Z1:Qo Q0:=Subgroup.zpowers z0.1
 haveI:Z1.Normal:=⟨λg hg y=>by
  obtain⟨n,rfl⟩:=hg;have hc:=YU.mp z0.2.2 y
  have c3:y*z0.1^n*y⁻¹=z0.1^n:=by
   calc y*z0.1^n*y⁻¹=(y*z0.1*y⁻¹)^n:=(conj_zpow (a:=y) (b:=z0.1) (i:=n)).symm
    _=z0.1^n:=by rw[hc];group
  rw[c3];exact Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩
 have b0:Z1≤J:=Za.mpr z0.2.1
 have b1:Z1≠⊥:=λhb=>by
  have h1:z0.1∈(⊥:Qo Q0):=hb▸Zf z0.1;have:z0.1=1:=Zp.mp h1;have:z0=1:=YR this;rw[this,orderOf_one] at b9;omega
 let N1:Qo E:=Z1.comap U;haveI:N1.Normal:=⟨λa ha g=>by change U (g*a*g⁻¹)∈Z1;rw[Zw,Zw,Zx];exact ‹Z1.Normal›.conj_mem _ ha _⟩
 have V:N0<N1:=by apply Q2 (λg hg=>by change U g∈Z1;rw[show U g=1 from (YP g).mpr hg];exact Z1.one_mem);intro c7;apply b1;apply eq_bot_iff.mpr;intro y hy;obtain⟨g,rfl⟩:=YQ N0 y;exact(YP g).mpr (c7.symm▸(hy:g∈N1))
 have a2:N1≤K2:=λg hg=>by
  obtain⟨k,hk,c6⟩:=b0 hg
  have c4:g*k⁻¹∈N0:=(YP _).mp (by
   change U (g*k⁻¹)=1;rw[Zw,Zx,c6,ZH])
  have:=K2.mul_mem (L.2.le c4) hk;simpa using this
 have W:N1=K2:=by
  by_contra hne;have hlt:N1<K2:=Q2 a2 hne;have hcard_le:=b3 N1 (Y.mem_toFinset.mpr ⟨inferInstance,hlt⟩)
  have hcard_lt:Nat.card N0<Nat.card N1 :=
   Q2 (Zj V.le) (λh=>V.ne (YZ V.le h.ge))
  omega
 have X:a3≤N0:=by
  rw[Zo];rintro _ (⟨a,b,hb,rfl⟩|⟨b,hb,rfl⟩)
  . apply(YP _).mp
    have b6:b∈N1:=W.symm▸hb;obtain⟨n,hn⟩:=b6;have c5:U a*z0.1=z0.1*U a:=YU.mp z0.2.2 (U a);have b8:U a*U b=U b*U a:=(by rw[<-hn];exact Commute.zpow_right c5 n);change U (a*b*a⁻¹*b⁻¹)=1;rw[Zw,Zw,Zw,Zx,Zx,b8];group
  . apply(YP _).mp
    have b6:b∈N1:=W.symm▸hb;obtain⟨n,hn⟩:=b6;change U (b^3)=1;rw[Zz,<-hn,<-ZP,<-zpow_mul,ZB,zpow_mul,ZP];have hz3:z0.1^3=1:=(by have h0:=Zv Subtype.val (b9▸Zu z0);simpa[Zq] using h0);rw[hz3,one_zpow]
 rw[heq] at X;exact L.2.not_ge X
lemma Yj {b5:Type*}[Group b5][Qq b5](W:Qo b5)[hPn:W.Normal][hΦn:(X0 W 3).Normal](o3:IsPGroup 3 W)(x1:b5)(j2:x1∉W)(m8:x1^3∈W)(m9:Nat.card (Subgroup.centralizer ({x1}:Set b5))≤9)(o4:Nat.card (W⧸X0 W 3)=27)(b1:b5→*Qp (W⧸X0 W 3))(g7:∀h:b5,∀p:W,b1 h (QuotientGroup.mk' (X0 W 3) p)=QuotientGroup.mk' (X0 W 3) (MulAut.conjNormal h p))(u:Fin 3->(W⧸X0 W 3))(d0:∀a:Fin 3->ZMod 3,u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val=1->a=0)(j3:b1 x1 (u 0)=u 1)(j4:b1 x1 (u 1)=u 2)(n0:b1 x1 (u 2)=u 0)(s0:b5)(e6:∃k:ℕ,orderOf s0=2^k)(j5:b1 s0 (u 0)=u 0)(n1:b1 s0 (u 1)=(u 1)⁻¹)(e6':b1 s0 (u 2)=(u 2)⁻¹):commutator W=⊥:=by
 classical
 haveI:Fact (Qt 2):=⟨Z3⟩;haveI:Fact (Qt 3):=⟨Z2⟩;let Φ:=X0 W 3;let U:=W⧸Φ;let g8:=QuotientGroup.mk' Φ;have a9:∀a b:U,a*b=b*a:=Xi 3;have o5:∀y:U,y^3=1:=Xa 3;by_contra hcomm_ne;let K2:Qo W:=commutator W
 have d1:∀e:Qp W,∀g∈K2,e g∈K2:=λe g hg=>by
  have hle:K2≤K2.comap e.toMonoidHom:=Zc.mpr λa _ b _=>by
   change e (a*b*a⁻¹*b⁻¹)∈K2;simp only[Zw,Zx];exact Zb (YX (e a)) (YX (e b))
  exact hle hg
 let a1:Qo W :=
  Subgroup.closure ({g:W|∃a:W,∃b∈K2,g=a*b*a⁻¹*b⁻¹} ∪
   {g:W|∃b∈K2,g=b^3})
 have d2:∀e:Qp W,∀g∈a1,e g∈a1:=λe g hg=>by
  have hle:a1≤a1.comap e.toMonoidHom:=by
   rw[Zo];rintro _ (⟨a,b,hb,rfl⟩|⟨b,hb,rfl⟩)
   . change e (a*b*a⁻¹*b⁻¹)∈a1
     simp only[Zw,Zx];exact Zn (Ql ⟨e a,e b,d1 e b hb,rfl⟩)
   . change e (b^3)∈a1
     rw[Zz];exact Zn (Qn ⟨e b,d1 e b hb,rfl⟩)
  exact hle hg
 haveI:a1.Normal:=⟨λg hg p=>d2 (MulAut.conj p) g hg⟩;have c4:a1<K2:=YL o3 hcomm_ne;let e7:Qo b5:=a1.map W.subtype
 haveI:e7.Normal:=⟨λg hg h=>by
  obtain⟨p,hp,rfl⟩:=hg
  exact⟨MulAut.conjNormal h p,d2 (MulAut.conjNormal h) p hp,rfl⟩⟩
 let b7:=b5⧸e7;let qK:=QuotientGroup.mk' e7;let L:b7:=qK x1;let J:Qo b7:=W.map qK
 haveI:J.Normal:=⟨by
  rintro _ ⟨p,hp,rfl⟩ y;obtain⟨h,rfl⟩:=YQ e7 y
  exact⟨h*p*h⁻¹,hPn.conj_mem p hp h,by simp only[Zw,Zx];rfl⟩⟩
 let a3:W→*J :=
  { toFun:=λp=>⟨qK p.1,⟨p.1,p.2,rfl⟩⟩
    map_one':=YR (Zy qK)
    map_mul':=λa b=>YR (Zw qK a.1 b.1) }
 have V:Function.Surjective a3:=by rintro⟨_,p,hp,rfl⟩;exact⟨⟨p,hp⟩,rfl⟩
 have b2:a3.ker=a1:=by
  ext p;simp only[Z7,Subtype.ext_iff,OneMemClass.coe_one];change qK p.1=1<->p∈a1;rw[show (qK p.1=1<->p.1∈e7) from YP p.1];constructor
  . rintro⟨p',hp',hpp⟩;have:p'=p:=YR hpp;rwa[<-this]
  . intro hp;exact⟨p,hp,rfl⟩
 have e8:IsPGroup 3 J:=λy=>by
  obtain⟨p,rfl⟩:=V y;obtain⟨k,hk⟩:=o3 p;exact⟨k,by rw[<-Zz,hk,Zy]⟩
 have d6:a1≤Φ :=
  c4.le.trans (Zc.mpr λa _ b _=>Xe 3 a b)
 have E:∀a b y:J,y*(a*b*a⁻¹*b⁻¹)=(a*b*a⁻¹*b⁻¹)*y:=by
  intro a b y;obtain⟨a0,rfl⟩:=V a;obtain⟨b0,rfl⟩:=V b;obtain⟨y0,rfl⟩:=V y
  have hmem:y0*(a0*b0*a0⁻¹*b0⁻¹)*y0⁻¹*(a0*b0*a0⁻¹*b0⁻¹)⁻¹∈a1 :=
   Zn (Ql ⟨y0,_,Zb (YX _) (YX _),rfl⟩)
  have h1:a3 (y0*(a0*b0*a0⁻¹*b0⁻¹)*y0⁻¹*(a0*b0*a0⁻¹*b0⁻¹)⁻¹)=1 :=
   Z7.mp (b2.symm▸hmem)
  simp only[Zw,Zx] at h1;exact Zs.mp (ZW.mp h1)
 have Y:∀a b:J,(a*b*a⁻¹*b⁻¹)^3=1:=by
  intro a b;obtain⟨a0,rfl⟩:=V a;obtain⟨b0,rfl⟩:=V b
  have hmem:(a0*b0*a0⁻¹*b0⁻¹)^3∈a1 :=
   Zn (Qn ⟨_,Zb (YX _) (YX _),rfl⟩)
  have h1:a3 ((a0*b0*a0⁻¹*b0⁻¹)^3)=1 :=
   Z7.mp (b2.symm▸hmem)
  simpa only [Zz,Zw,Zx] using h1
 have a6 (u1 u2 v:J) :
  (u1*u2)*v*(u1*u2)⁻¹*v⁻¹=(u1*v*u1⁻¹*v⁻¹)*(u2*v*u2⁻¹*v⁻¹):=by
  have j6:=E u2 v u1
  calc u1*u2*v*(u1*u2)⁻¹*v⁻¹=u1*(u2*v*u2⁻¹*v⁻¹)*(v*u1⁻¹*v⁻¹):=by group
   _=(u2*v*u2⁻¹*v⁻¹)*u1*(v*u1⁻¹*v⁻¹):=by rw[j6]
   _=(u2*v*u2⁻¹*v⁻¹)*(u1*v*u1⁻¹*v⁻¹):=by group
   _=(u1*v*u1⁻¹*v⁻¹)*(u2*v*u2⁻¹*v⁻¹):=(E u2 v _).symm
 have d4 (u1 u2:J):u1*u2*u1⁻¹*u2⁻¹=(u2*u1*u2⁻¹*u1⁻¹)⁻¹:=by group
 have d3 (u1 v1 v2:J) :
  u1*(v1*v2)*u1⁻¹*(v1*v2)⁻¹=(u1*v1*u1⁻¹*v1⁻¹)*(u1*v2*u1⁻¹*v2⁻¹):=by
  calc u1*(v1*v2)*u1⁻¹*(v1*v2)⁻¹=((v1*v2)*u1*(v1*v2)⁻¹*u1⁻¹)⁻¹:=d4 _ _
   _=((v1*u1*v1⁻¹*u1⁻¹)*(v2*u1*v2⁻¹*u1⁻¹))⁻¹:=by rw[a6]
   _=(v2*u1*v2⁻¹*u1⁻¹)⁻¹*(v1*u1*v1⁻¹*u1⁻¹)⁻¹:=Q5 _ _
   _=(u1*v2*u1⁻¹*v2⁻¹)*(u1*v1*u1⁻¹*v1⁻¹):=by rw[<-d4,<-d4]
   _=(u1*v1*u1⁻¹*v1⁻¹)*(u1*v2*u1⁻¹*v2⁻¹):=E u1 v1 _
 have f9 (u1 v:J) (n:ℕ):(u1^n)*v*(u1^n)⁻¹*v⁻¹=(u1*v*u1⁻¹*v⁻¹)^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw[ZD,ZD,a6,ih]
 have g0 (u1 v:J):u1⁻¹*v*(u1⁻¹)⁻¹*v⁻¹=(u1*v*u1⁻¹*v⁻¹)⁻¹:=by have h1:=a6 u1 u1⁻¹ v;rw[ZH,ZF,inv_one,ZG,ZH] at h1;exact ZU h1.symm
 have g3 (u1 v:J):u1*v⁻¹*u1⁻¹*(v⁻¹)⁻¹=(u1*v*u1⁻¹*v⁻¹)⁻¹:=by have h1:=d3 u1 v v⁻¹;rw[ZH,ZG,inv_one,ZG,ZH] at h1;exact ZU h1.symm
 have n2:∀p:W,p∈Φ->∀y:J,y*a3 p=a3 p*y:=by
  have hle:Φ≤(Subgroup.center J).comap a3:=by
   rw[show Φ=X0 W 3 from rfl,X0,Zo];rintro _ (⟨l,rfl⟩|⟨a,b,rfl⟩)
   . change a3 (l^3)∈Subgroup.center J
     rw[Zz,YU];intro y;have h1:(a3 l)^3*y*((a3 l)^3)⁻¹*y⁻¹=1:=(by rw[f9,Y]);exact(Zs.mp (ZW.mp h1)).symm
   . change a3 (a*b*a⁻¹*b⁻¹)∈Subgroup.center J
     simp only[Zw,Zx];exact YU.mpr λy=>E (a3 a) (a3 b) y
  intro p hp y;exact YU.mp (hle hp) y
 have c9 (p1 p2:W) (h:a3 p1=a3 p2):g8 p1=g8 p2:=by apply eq_of_inv_mul_eq_one;rw[<-Zx,<-Zw];apply(YP _).mpr;apply d6;rw[<-b2,Z7,Zw,Zx,h,ZI]
 let d7 (y:J):U:=g8 (Classical.choose (V y))
 have a5 (p:W):d7 (a3 p)=g8 p :=
  c9 _ _ (Qj (V (a3 p)))
 let a2:J→*U :=
  { toFun:=d7
    map_one':=by rw[<-Zy a3,a5,Zy]
    map_mul':=λa b=>by
     obtain⟨a0,rfl⟩:=V a;obtain⟨b0,rfl⟩:=V b
     rw[<-Zw,a5,a5,a5,Zw] }
 have b8 (p:W):a2 (a3 p)=g8 p:=a5 p
 have a4:∀y∈a2.ker,∀w:J,w*y=y*w:=λy hy w=>by
  obtain⟨p,rfl⟩:=V y;have o6:p∈Φ:=(YP p).mp (by change g8 p=1;rw[<-b8];exact Z7.mp hy);exact n2 p o6 w
 have a7 (h:b5) (y:J):a2 (MulAut.conjNormal (qK h) y)=b1 h (a2 y):=by
  obtain⟨p,rfl⟩:=V y
  have h1:MulAut.conjNormal (qK h) (a3 p)=a3 (MulAut.conjNormal h p):=YR (by
   change qK h*qK p.1*(qK h)⁻¹=qK (h*p.1*h⁻¹);simp only[Zw,Zx])
  rw[h1,b8,b8,g7]
 have e9:Function.Surjective a2:=λy=>by
  obtain⟨p,rfl⟩:=YQ Φ y;exact⟨a3 p,b8 p⟩
 let l1 (a:Fin 3->ZMod 3):U:=u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val;obtain⟨htoU_add,j1,c8⟩:=XJ a9 o5 o4 u d0;let b6:b7:=qK s0;obtain⟨r3,q8⟩:=e6
 have l2:IsPGroup 2 (Subgroup.zpowers b6):=by have hd:orderOf b6∣2^r3:=q8▸orderOf_map_dvd qK s0;obtain⟨m,_,hm⟩:=(Q8 Z3).mp hd;exact IsPGroup.of_card (n:=m) (by rw[Z4,hm])
 have d8:∀i:ℤ,b1 (s0^i) (u 0)=u 0:=λi=>by
  induction i using Int.induction_on with
  | zero=>simp
  | succ n ih=>rw[ZQ,ZR,Zw,YS,j5,ih]
  | pred n ih =>
   rw[zpow_sub,ZR,Zw,Zx,YS];have hinv:(b1 s0)⁻¹ (u 0)=u 0:=(by apply(b1 s0).injective;rw[MulAut.apply_inv_self,j5]);rw[hinv,ih]
 let S0:={y:J // a2 y=u 0}
 letI:MulAction (Subgroup.zpowers b6) S0 :=
  { smul:=λg y=>⟨MulAut.conjNormal g.1 y.1,by
     obtain⟨i,hi⟩:=g.2;have r1:g.1=qK (s0^i):=by rw[<-hi,map_zpow]
     rw[r1,a7,y.2,d8 i]⟩
    one_smul:=λy=>YR (by change MulAut.conjNormal 1 y.1=y.1;simp)
    mul_smul:=λa b y=>YR (by change MulAut.conjNormal (a.1*b.1) y.1=_;rw[Zw];rfl) }
 have hS0_odd:Nat.card S0 % 2=1:=by
  obtain⟨y0,q9⟩:=e9 (u 0)
  let eS:S0≃a2.ker :=
   { toFun:=λy=>⟨y.1*y0⁻¹,by rw[Z7,Zw,Zx,y.2,q9,ZH]⟩
     invFun:=λk=>⟨k.1*y0,by rw[Zw,Z7.mp k.2,ZF,q9]⟩
     left_inv:=λy=>YR (by group)
     right_inv:=λk=>YR (by group) }
  rw[Qc eS];obtain⟨r,hr⟩:=(e8.to_subgroup a2.ker).exists_card_eq;rw[hr];clear hr
  induction r with
  | zero=>rfl
  | succ r ih=>rw[ZD,Nat.mul_mod,ih]
 have j7:Nonempty (MulAction.fixedPoints (Subgroup.zpowers b6) S0):=by
  have hmod:=l2.card_modEq_card_fixedPoints (α:=S0)
  have hpos:0<Nat.card (MulAction.fixedPoints (Subgroup.zpowers b6) S0):=by
   by_contra h0;have hzero:Nat.card (MulAction.fixedPoints (Subgroup.zpowers b6) S0)=0:=(by omega);have h1:Nat.card S0 % 2=0:=(by rw[Nat.ModEq] at hmod;rw[hmod,hzero]);omega
  exact(Nat.card_pos_iff.mp hpos).1
 obtain⟨⟨⟨e1,d5⟩,he1_fix⟩⟩:=j7
 have g4:MulAut.conjNormal b6 e1=e1 :=
  Zv Subtype.val (he1_fix ⟨b6,Zf b6⟩)
 let e2:J:=MulAut.conjNormal L e1;let e3:J:=MulAut.conjNormal L e2;have c0:a2 e2=u 1:=by dsimp[e2];rw[a7,d5,j3]
 have c5:a2 e3=u 2:=by dsimp[e3];rw[a7,c0,j4]
 let c1:J:=e2*e3*e2⁻¹*e3⁻¹;let c2:J:=e3*e1*e3⁻¹*e1⁻¹;let X:J:=e1*e2*e1⁻¹*e2⁻¹
 have b4 (y:J):∃a:Fin 3->ZMod 3,∃z∈a2.ker,
  y=e1^(a 0).val*e2^(a 1).val*e3^(a 2).val*z:=by
  obtain⟨a,ha⟩:=c8 (a2 y);let w:=e1^(a 0).val*e2^(a 1).val*e3^(a 2).val;refine⟨a,w⁻¹*y,?_,by change y=w*(w⁻¹*y);group⟩;rw[Z7,Zw,Zx];have hw:a2 w=a2 y:=(by dsimp[w];rw[Zw,Zw,Zz,Zz,Zz,d5,c0,c5];exact ha);rw[hw,ZI]
 let b9:J:=⟨L^3,⟨x1^3,m8,Zz qK x1 3⟩⟩
 have d9:∃n:ℕ,∃zx∈a2.ker,b9=(e1*e2*e3)^n*zx:=by
  have hfix:b1 x1 (a2 b9)=a2 b9:=by
   rw[<-a7]
   exact Zv a2 (YR (by
    change L*L^3*L⁻¹=L^3
    rw[<-ZE,ZD];group))
  obtain⟨a,ha⟩:=c8 (a2 b9)
  have j8:a 0=a 1/\a 1=a 2:=by
   let a':Fin 3->ZMod 3:=λi=>if i=0 then a 2 else if i=1 then a 0 else a 1
   have hact:b1 x1 (l1 a)=l1 a':=by
    dsimp[l1,a']
    simp only[Zw,Zz,j3,j4,n0,↓reduceIte,
     show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
    rw[a9 (u 1^(a 0).val*u 2^(a 1).val),<-ZA]
   rw[<-ha,hact] at hfix;have hfun:a'=a:=j1 hfix;have h1:a 0=a 1:=(by have:=congrFun hfun 1;dsimp[a'] at this;simpa using this);have h2:a 1=a 2:=(by have:=congrFun hfun 2;dsimp[a'] at this;simpa using this);exact⟨h1,h2⟩
  refine⟨(a 0).val,((e1*e2*e3)^(a 0).val)⁻¹*b9,?_,by group⟩;rw[Z7,Zw,Zx,Zz,Zw,Zw,d5,c0,c5,<-ha];dsimp[l1];rw[<-j8.2,<-j8.1];have n3:Qs (u 0) (u 1):=a9 _ _;have l3:Qs (u 0*u 1) (u 2):=a9 _ _;rw[l3.mul_pow,n3.mul_pow,ZI]
 obtain⟨n,zx,l0,m7⟩:=d9;have n4 (w:J):w*zx=zx*w:=a4 zx l0 w
 have f0:MulAut.conjNormal L e3=e1*(c2*X⁻¹)^n:=by
  have g9:MulAut.conjNormal L e3=b9*e1*b9⁻¹:=YR (by
   change L*(L*(L*e1.1*L⁻¹)*L⁻¹)*L⁻¹=L^3*e1.1*(L^3)⁻¹
   rw[ZD,ZC];group)
  have e0:(e1*e2*e3)*e1*(e1*e2*e3)⁻¹*e1⁻¹=c2*X⁻¹:=by
   rw[a6,a6];have h11:e1*e1*e1⁻¹*e1⁻¹=1:=(by group);have n5:e2*e1*e2⁻¹*e1⁻¹=X⁻¹:=d4 e2 e1;rw[h11,ZF,n5];exact E e3 e1 X⁻¹
  have j0:b9*e1*b9⁻¹*e1⁻¹=(c2*X⁻¹)^n:=by
   rw[m7,a6];have o7:zx*e1*zx⁻¹*e1⁻¹=1:=(by rw[<-n4 e1];group);rw[o7,ZG,f9,e0]
  calc MulAut.conjNormal L e3=b9*e1*b9⁻¹:=g9
   _=(b9*e1*b9⁻¹*e1⁻¹)*e1:=by group
   _=(c2*X⁻¹)^n*e1:=by rw[j0]
   _=e1*(c2*X⁻¹)^n:=by
    have j6:e1*(c2*X⁻¹)=(c2*X⁻¹)*e1:=by
     rw[<-ZA,E e3 e1 e1,ZA]
     have o8:e1*X⁻¹=X⁻¹*e1:=by
      have:=E e1 e2 e1
      calc e1*X⁻¹=X⁻¹*(X*e1)*X⁻¹:=by group
       _=X⁻¹*(e1*X)*X⁻¹:=by rw[this]
       _=X⁻¹*e1:=by group
     rw[o8,<-ZA]
    exact(Commute.pow_right j6 n).symm
 have b3 (u1 v1 z:J) (hz:∀w:J,w*z=z*w) :
  u1*(v1*z)*u1⁻¹*(v1*z)⁻¹=u1*v1*u1⁻¹*v1⁻¹:=by
  rw[d3];have:u1*z*u1⁻¹*z⁻¹=1:=(by rw[hz u1];group);rw[this,ZG]
 have a8 (u1 v1 z:J) (hz:∀w:J,w*z=z*w) :
  (u1*z)*v1*(u1*z)⁻¹*v1⁻¹=u1*v1*u1⁻¹*v1⁻¹:=by
  rw[a6];have:z*v1*z⁻¹*v1⁻¹=1:=(by rw[<-hz v1];group);rw[this,ZG]
 have j9 (w:J):w*(c2*X⁻¹)^n=(c2*X⁻¹)^n*w:=by
  have j6:w*(c2*X⁻¹)=(c2*X⁻¹)*w:=by
   have h3:w*X⁻¹=X⁻¹*w:=by
    have:=E e1 e2 w
    calc w*X⁻¹=X⁻¹*(X*w)*X⁻¹:=by group
     _=X⁻¹*(w*X)*X⁻¹:=by rw[this]
     _=X⁻¹*w:=by group
   rw[<-ZA,E e3 e1 w,ZA,h3,<-ZA]
  exact Commute.pow_right j6 n
 have k0:MulAut.conjNormal L c1=c2:=by dsimp[c1];simp only[Zw,Zx];change e3*MulAut.conjNormal L e3*e3⁻¹*(MulAut.conjNormal L e3)⁻¹=c2;rw[f0,b3 e3 e1 _ j9]
 have f1:MulAut.conjNormal L c2=X:=by dsimp[c2];simp only[Zw,Zx];change MulAut.conjNormal L e3*e2*(MulAut.conjNormal L e3)⁻¹*e2⁻¹=X;rw[f0,a8 e1 e2 _ j9]
 have n6:MulAut.conjNormal L X=c1:=by dsimp[X];simp only[Zw,Zx];rfl
 have l4:∃z2∈a2.ker,MulAut.conjNormal b6 e2=e2⁻¹*z2:=by refine⟨e2*MulAut.conjNormal b6 e2,?_,by group⟩;rw[Z7,Zw,c0,a7,c0,n1,ZH]
 have l5:∃z3∈a2.ker,MulAut.conjNormal b6 e3=e3⁻¹*z3:=by refine⟨e3*MulAut.conjNormal b6 e3,?_,by group⟩;rw[Z7,Zw,c5,a7,c5,e6',ZH]
 obtain⟨z2,r0,g5⟩:=l4;obtain⟨z3,hz3,g6⟩:=l5
 have l6:MulAut.conjNormal b6 c1=c1:=by
  dsimp[c1];simp only[Zw,Zx]
  rw[g5,g6,b3 _ _ _ (a4 z3 hz3),a8 _ _ _ (a4 z2 r0),
   g0,g3,ZL]
 have l7:MulAut.conjNormal b6 c2=c2⁻¹:=by dsimp[c2];simp only[Zw,Zx];rw[g6,g4,a8 _ _ _ (a4 z3 hz3),g0]
 have l8:MulAut.conjNormal b6 X=X⁻¹:=by dsimp[X];simp only[Zw,Zx];rw[g4,g5,b3 _ _ _ (a4 z2 r0),g3]
 let c:J:=c1*c2*X
 have l9:MulAut.conjNormal L c=c:=by
  dsimp[c];simp only[Zw,k0,f1,n6]
  calc c2*X*c1=c1*(c2*X):=E e2 e3 (c2*X)
   _=c1*c2*X:=by group
 have k1:c^3=1:=by have n7:Qs c1 c2:=E e2 e3 c2 |>.symm;have n8:Qs c1 X:=E e2 e3 X |>.symm;have f4:Qs c2 X:=E e3 e1 X |>.symm;dsimp[c];rw[(n8.mul_left f4).mul_pow,n7.mul_pow,Y,Y,Y,ZF,ZF]
 have m0:c≠1:=by
  intro hc1;have k2:MulAut.conjNormal b6 c=1:=(by rw[hc1,Zy]);dsimp[c] at hc1 k2;simp only[Zw,l6,l7,l8] at k2
  have m1:c1^2=1:=by
   have h1:(c1*c2*X)*(c1*c2⁻¹*X⁻¹)=1:=by rw[hc1,k2,ZG]
   have h2:(c1*c2*X)*(c1*c2⁻¹*X⁻¹)=c1^2:=by
    have o9:c2*X*c1=c1*c2*X:=by
     calc c2*X*c1=c1*(c2*X):=E e2 e3 (c2*X)
      _=c1*c2*X:=by group
    have p0:X*c2⁻¹=c2⁻¹*X:=by have:=E e1 e2 c2⁻¹;exact this.symm
    calc (c1*c2*X)*(c1*c2⁻¹*X⁻¹)=c1*(c2*X*c1)*c2⁻¹*X⁻¹:=by group
     _=c1*(c1*c2*X)*c2⁻¹*X⁻¹:=by rw[o9]
     _=c1^2*c2*(X*c2⁻¹)*X⁻¹:=by rw[ZC];group
     _=c1^2*c2*(c2⁻¹*X)*X⁻¹:=by rw[p0]
     _=c1^2:=by group
   rwa[h2] at h1
  have k3:c1=1:=(by have h3:=Y e2 e3;change c1^3=1 at h3;rw[show (3:ℕ)=2+1 by rfl,ZM,ZN,m1,ZF] at h3;exact h3);have k4:c2=1:=(by rw[<-k0,k3,Zy]);have n9:X=1:=(by rw[<-f1,k4,Zy]);have p4:e2*e3=e3*e2:=Zs.mp (ZW.mp k3);have p6:e3*e1=e1*e3:=Zs.mp (ZW.mp k4);have p7:e1*e2=e2*e1:=Zs.mp (ZW.mp n9)
  have e4:∀y1 y2:J,y1*y2=y2*y1:=λy1 y2=>by
   obtain⟨a,za,m2,rfl⟩:=b4 y1;obtain⟨b,zb,o0,rfl⟩:=b4 y2
   have f6 (u1 u2:J) (h:u1*u2=u2*u1) (r s:ℕ):u1^r*u2^s=u2^s*u1^r :=
    (Commute.pow_right (Commute.pow_left h r) s)
   have m2':=a4 za m2;have o0':=a4 zb o0;have p8:=f6 e1 e2 p7;have p9:=f6 e1 e3 p6.symm;have q0:=f6 e2 e3 p4
   calc e1^(a 0).val*e2^(a 1).val*e3^(a 2).val*za*(e1^(b 0).val*e2^(b 1).val*e3^(b 2).val*zb)=(e1^(a 0).val*e2^(a 1).val*e3^(a 2).val)*(za*(e1^(b 0).val*e2^(b 1).val*e3^(b 2).val))*zb:=by group
    _=(e1^(a 0).val*e2^(a 1).val*e3^(a 2).val)*((e1^(b 0).val*e2^(b 1).val*e3^(b 2).val)*za)*zb:=by rw[<-m2' _]
    _=e1^(a 0).val*e2^(a 1).val*(e3^(a 2).val*e1^(b 0).val)*e2^(b 1).val*e3^(b 2).val*za*zb:=by group
    _=e1^(a 0).val*e2^(a 1).val*(e1^(b 0).val*e3^(a 2).val)*e2^(b 1).val*e3^(b 2).val*za*zb:=by rw[(p9 (b 0).val (a 2).val).symm]
    _=e1^(a 0).val*(e2^(a 1).val*e1^(b 0).val)*(e3^(a 2).val*e2^(b 1).val)*e3^(b 2).val*za*zb:=by group
    _=e1^(a 0).val*(e1^(b 0).val*e2^(a 1).val)*(e2^(b 1).val*e3^(a 2).val)*e3^(b 2).val*za*zb:=by rw[(p8 (b 0).val (a 1).val).symm,(q0 (b 1).val (a 2).val).symm]
    _=(e1^(b 0).val*e1^(a 0).val)*(e2^(b 1).val*e2^(a 1).val)*(e3^(b 2).val*e3^(a 2).val)*zb*za:=by
     have hc0:e1^(a 0).val*e1^(b 0).val=e1^(b 0).val*e1^(a 0).val:=(by rw[<-ZM,<-ZM,add_comm]);have hc1':e2^(a 1).val*e2^(b 1).val=e2^(b 1).val*e2^(a 1).val:=(by rw[<-ZM,<-ZM,add_comm]);have hc2':e3^(a 2).val*e3^(b 2).val=e3^(b 2).val*e3^(a 2).val:=(by rw[<-ZM,<-ZM,add_comm]);have q1:za*zb=zb*za:=m2' zb |>.symm
     calc e1^(a 0).val*(e1^(b 0).val*e2^(a 1).val)*(e2^(b 1).val*e3^(a 2).val)*e3^(b 2).val*za*zb=(e1^(a 0).val*e1^(b 0).val)*(e2^(a 1).val*e2^(b 1).val)*(e3^(a 2).val*e3^(b 2).val)*(za*zb):=by group
      _=(e1^(b 0).val*e1^(a 0).val)*(e2^(b 1).val*e2^(a 1).val)*(e3^(b 2).val*e3^(a 2).val)*(zb*za):=by rw[hc0,hc1',hc2',q1]
      _=_:=by group
    _=e1^(b 0).val*(e1^(a 0).val*e2^(b 1).val)*(e2^(a 1).val*e3^(b 2).val)*e3^(a 2).val*zb*za:=by group
    _=e1^(b 0).val*(e2^(b 1).val*e1^(a 0).val)*(e3^(b 2).val*e2^(a 1).val)*e3^(a 2).val*zb*za:=by rw[p8 (a 0).val (b 1).val,q0 (a 1).val (b 2).val]
    _=e1^(b 0).val*e2^(b 1).val*(e1^(a 0).val*e3^(b 2).val)*e2^(a 1).val*e3^(a 2).val*zb*za:=by group
    _=e1^(b 0).val*e2^(b 1).val*(e3^(b 2).val*e1^(a 0).val)*e2^(a 1).val*e3^(a 2).val*zb*za:=by rw[p9 (a 0).val (b 2).val]
    _=(e1^(b 0).val*e2^(b 1).val*e3^(b 2).val)*((e1^(a 0).val*e2^(a 1).val*e3^(a 2).val)*zb)*za:=by group
    _=(e1^(b 0).val*e2^(b 1).val*e3^(b 2).val)*(zb*(e1^(a 0).val*e2^(a 1).val*e3^(a 2).val))*za:=by rw[o0' _]
    _=e1^(b 0).val*e2^(b 1).val*e3^(b 2).val*zb*(e1^(a 0).val*e2^(a 1).val*e3^(a 2).val*za):=by group
  have f7:K2≤a1:=Zc.mpr λa _ b _=>by
   rw[<-b2,Z7];simp only[commutatorElement_def,Zw,Zx];rw[e4 (a3 a) (a3 b)];group
  exact c4.not_ge f7
 let w:J:=(e1*e2*e3)*c2^(n+1)
 have m3:MulAut.conjNormal L w=w:=by
  have o1:e2*e3*e1=(e1*e2*e3)*(c2*X⁻¹):=by
   have r2:e3*e1=c2*e1*e3:=(by dsimp[c2];group);have n5:e2*e1=X⁻¹*e1*e2:=by dsimp[X];group
   have k5:(e1*e2*e3)*(c2*X⁻¹)=(c2*X⁻¹)*(e1*e2*e3):=by
    have h3:(e1*e2*e3)*X⁻¹=X⁻¹*(e1*e2*e3):=by
     have:=E e1 e2 (e1*e2*e3)
     calc (e1*e2*e3)*X⁻¹=X⁻¹*(X*(e1*e2*e3))*X⁻¹:=by group
      _=X⁻¹*((e1*e2*e3)*X)*X⁻¹:=by rw[this]
      _=X⁻¹*(e1*e2*e3):=by group
    rw[<-ZA,E e3 e1 (e1*e2*e3),ZA,h3,<-ZA]
   calc e2*e3*e1=e2*(e3*e1):=by group
    _=e2*(c2*e1*e3):=by rw[r2]
    _=(e2*c2)*e1*e3:=by group
    _=(c2*e2)*e1*e3:=by rw[E e3 e1 e2]
    _=c2*(e2*e1)*e3:=by group
    _=c2*(X⁻¹*e1*e2)*e3:=by rw[n5]
    _=(c2*X⁻¹)*(e1*e2*e3):=by group
    _=(e1*e2*e3)*(c2*X⁻¹):=k5.symm
  have f4:Qs c2 X⁻¹:=(by have h3:=E e3 e1 X⁻¹;exact h3.symm);dsimp[w];simp only[Zw,Zz,f1];change e2*e3*MulAut.conjNormal L e3*X^(n+1)=(e1*e2*e3)*c2^(n+1)
  calc e2*e3*MulAut.conjNormal L e3*X^(n+1)=(e2*e3*e1)*(c2*X⁻¹)^n*X^(n+1):=by rw[f0];group
   _=(e1*e2*e3)*((c2*X⁻¹)*(c2*X⁻¹)^n)*X^(n+1):=by rw[o1,ZA (e1*e2*e3)]
   _=(e1*e2*e3)*(c2*X⁻¹)^(n+1)*X^(n+1):=by rw[<-ZE]
   _=(e1*e2*e3)*c2^(n+1)*((X⁻¹)^(n+1)*X^(n+1)):=by rw[f4.mul_pow];group
   _=(e1*e2*e3)*c2^(n+1):=by rw[Q6,ZI,ZG]
 let C0:Qo b7:=Subgroup.closure ({L,w.1,c.1}:Set b7)
 have m4:C0≤Subgroup.centralizer ({L}:Set b7):=by
  rw[Zo];rintro g (rfl|rfl|rfl)
  . exact YV.mpr rfl
  . exact YV.mpr (Zs.mp (Zv Subtype.val m3)).symm
  . exact YV.mpr (Zs.mp (Zv Subtype.val l9)).symm
 have hC0_le9:Nat.card C0≤9 :=
  (Zj m4).trans ((card_centralizer_quotient_le e7 x1).trans m9)
 let c6:Qo C0:=J.subgroupOf C0;haveI:c6.Normal:=Subgroup.normal_subgroupOf
 have hC0_idx:3≤Nat.card (C0⧸c6):=by
  have k6:L∈C0:=Zn (Ql rfl);let m5:C0⧸c6:=QuotientGroup.mk' c6 ⟨L,k6⟩
  have m6:m5≠1:=λh1=>by
   have hmem:L∈J:=(YP (⟨L,k6⟩:C0)).mp h1;obtain⟨p,hp,r4⟩:=hmem
   have o2:p⁻¹*x1∈e7:=(YP _).mp (by
    change qK (p⁻¹*x1)=1;rw[Zw,Zx,r4,ZI])
   obtain⟨k,_,hkp⟩:=o2;apply j2;have hkp':k.1=p⁻¹*x1:=hkp;have:x1=p*k.1:=(by rw[hkp'];group);rw[this];exact W.mul_mem hp k.2
  have k7:m5^3=1:=by change QuotientGroup.mk' c6 ((⟨L,k6⟩:C0)^3)=1;apply(YP _).mpr;change L^3∈J;exact b9.2
  have f8:orderOf m5=3 :=
   ((Q7 Z2).mp (Zr k7)).resolve_left
    (λh1=>m6 (Zt.mp h1))
  exact f8▸Qa Zl (ZX m5)
 have hC0P_ge9:9≤Nat.card c6:=by
  let φ:c6→*U :=
   { toFun:=λy=>a2 ⟨y.1.1,y.2⟩
     map_one':=by change a2 1=1;exact Zy a2
     map_mul':=λa b=>by change a2 (⟨a.1.1,a.2⟩*⟨b.1.1,b.2⟩)=_;exact Zw a2 _ _ }
  have hrange_ge3:3≤Nat.card φ.range:=by
   have q2:w.1∈C0:=Zn (Qn (Ql rfl));let wP:c6:=⟨⟨w.1,q2⟩,w.2⟩
   have q3:φ wP=u 0*u 1*u 2:=by
    change a2 w=u 0*u 1*u 2;dsimp[w];rw[Zw,Zw,Zw,Zz,d5,c0,c5];have k8:a2 c2=1:=(by dsimp[c2];simp only[Zw,Zx];rw[a9 (a2 e3) (a2 e1)];group);rw[k8,ZZ,ZG]
   have q4:φ wP≠1:=by rw[q3];intro h1;have hbad:=d0 (λ_=>1) (by simpa[XO] using h1);exact YB (congrFun hbad 0)
   have f8:orderOf (⟨φ wP,⟨wP,rfl⟩⟩:φ.range)=3:=by
    rw[Subgroup.orderOf_mk (H:=φ.range) (φ wP) ⟨wP,rfl⟩]
    exact((Q7 Z2).mp (Zr (o5 (φ wP)))).resolve_left
     (λh1=>q4 (Zt.mp h1))
   exact f8▸Qa Zl (ZX (⟨φ wP,⟨wP,rfl⟩⟩:φ.range))
  have hker_ge3:3≤Nat.card φ.ker:=by
   have q5:c.1∈C0:=Zn (Qn (Qn rfl));let cP:c6:=⟨⟨c.1,q5⟩,c.2⟩;have c7:cP∈φ.ker:=by change a2 c=1;dsimp[c,c1,c2,X];simp only[Zw,Zx];rw[a9 (a2 e2) (a2 e3),a9 (a2 e3) (a2 e1),a9 (a2 e1) (a2 e2)];group
   have k9:orderOf (⟨cP,c7⟩:φ.ker)=3:=by
    rw[Ze]
    have q6:cP^3=1:=YR (YR (by
     change c.1^3=1;exact Zv Subtype.val k1))
    have q7:cP≠1:=λh=>m0 (YR (Zv (λu:c6=>u.1.1) h))
    exact((Q7 Z2).mp (Zr q6)).resolve_left
     (λh1=>q7 (Zt.mp h1))
   exact k9▸Qa Zl (ZX (⟨cP,c7⟩:φ.ker))
  have h1:=φ.ker.card_mul_index;rw[Zk] at h1;nlinarith
 have h1:=YW c6;nlinarith
lemma Yk {b7:Type*}[Group b7][Qq b7](E:Qo b7)[hPn:E.Normal][hΦn:(X0 E 3).Normal](k5:IsPGroup 3 E)(k6:commutator E=⊥)(x1:b7)(g3:x1∉E)(g4:x1^3∈E)(hc_x1:Nat.card (Subgroup.centralizer ({x1}:Set b7))≤9)(k0:Nat.card (E⧸X0 E 3)=27)(f6:∀h:b7,(∀p:E,p⁻¹*MulAut.conjNormal h p∈X0 E 3)->h∈E)(W:b7→*Qp (E⧸X0 E 3))(c4:∀h:b7,∀p:E,W h (QuotientGroup.mk' (X0 E 3) p)=QuotientGroup.mk' (X0 E 3) (MulAut.conjNormal h p))(u:Fin 3->(E⧸X0 E 3))(f8:∀a:Fin 3->ZMod 3,u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val=1->a=0)(d5:W x1 (u 0)=u 1)(d6:W x1 (u 1)=u 2)(d7:W x1 (u 2)=u 0)(s:Fin 3->b7)(b6:W (s 0) (u 0)=u 0/\W (s 0) (u 1)=(u 1)⁻¹/\W (s 0) (u 2)=(u 2)⁻¹)(hs1:W (s 1) (u 0)=(u 0)⁻¹/\W (s 1) (u 1)=u 1/\W (s 1) (u 2)=(u 2)⁻¹)(hs2:W (s 2) (u 0)=(u 0)⁻¹/\W (s 2) (u 1)=(u 1)⁻¹/\W (s 2) (u 2)=u 2):Nat.card E=27:=by
 classical
 haveI:Fact (Qt 3):=⟨Z2⟩;let Φ:=X0 E 3;let U:=E⧸Φ;let d2:=QuotientGroup.mk' Φ;have j5:∀a b:U,a*b=b*a:=Xi 3;have k1:∀y:U,y^3=1:=Xa 3
 have Y:∀a b:E,a*b=b*a:=λa b=>by
  have h1:a*b*a⁻¹*b⁻¹∈(⊥:Qo E) :=
   k6▸Zb (YX a) (YX b)
  exact Zs.mp (ZW.mp h1)
 have a5 (a b:E):(a*b)⁻¹=a⁻¹*b⁻¹:=by rw[Q5,Y]
 have b8 (a b:E) (n:ℕ):(a*b)^n=a^n*b^n:=(show Qs a b from Y a b).mul_pow n
 have d3 (i:Fin 3):i=0\/i=1\/i=2:=by fin_cases i<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
 have k7 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
 let e0 (a:Fin 3->ZMod 3):U:=u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val;obtain⟨htoU_add,d4,d1⟩:=XJ j5 k1 k0 u f8
 have a2 (g:b7) (hg:∀i:Fin 3,W g (u i)=u i) :
  MulAut.conjNormal g=(1:Qp E):=by
  have hgP:g∈E:=f6 g λp=>by
   apply(YP _).mp;change d2 (p⁻¹*MulAut.conjNormal g p)=1;rw[Zw,Zx,<-c4];obtain⟨a,ha⟩:=d1 (d2 p);rw[<-ha];dsimp[e0];simp only[Zw,Zz,hg,ZI]
  apply MulEquiv.ext;intro p;apply YR;change g*p.1*g⁻¹=p.1;have:=Zv Subtype.val (Y ⟨g,hgP⟩ p);change g*p.1=p.1*g at this;rw[this];group
 let J:Qp E:=MulAut.conjNormal (s 0);let L:Qp E:=MulAut.conjNormal (s 1);let V:Qp E:=MulAut.conjNormal (s 2);let X:Qp E:=MulAut.conjNormal x1
 have g5:J*J=1:=by
  rw[<-Zw];apply a2;intro i;rw[Zw,YS];rcases d3 i with rfl|rfl|rfl
  . rw[b6.1,b6.1]
  . rw[b6.2.1,Zx,b6.2.1,ZL]
  . rw[b6.2.2,Zx,b6.2.2,ZL]
 have g6:L*L=1:=by
  rw[<-Zw];apply a2;intro i;rw[Zw,YS];rcases d3 i with rfl|rfl|rfl
  . rw[hs1.1,Zx,hs1.1,ZL]
  . rw[hs1.2.1,hs1.2.1]
  . rw[hs1.2.2,Zx,hs1.2.2,ZL]
 have f9:J*L=V:=by
  apply ZW.mp;rw[<-Zw,<-Zx,<-Zw];apply a2;intro i;rw[Zw,Zw,Zx,YS,YS]
  have b9:∀j:Fin 3,(W (s 2))⁻¹ (u j)=W (s 2) (u j):=λj=>by
   apply(W (s 2)).injective;rw[MulAut.apply_inv_self];rcases d3 j with rfl|rfl|rfl
   . rw[hs2.1,Zx,hs2.1,ZL]
   . rw[hs2.2.1,Zx,hs2.2.1,ZL]
   . rw[hs2.2.2,hs2.2.2]
  rw[b9 i];rcases d3 i with rfl|rfl|rfl
  . rw[hs2.1,Zx,hs1.1,ZL,b6.1]
  . rw[hs2.2.1,Zx,hs1.2.1,Zx,b6.2.1,ZL]
  . rw[hs2.2.2,hs1.2.2,Zx,b6.2.2,ZL]
 have g0:L*J=V:=by
  apply ZW.mp;rw[<-Zw,<-Zx,<-Zw];apply a2;intro i;rw[Zw,Zw,Zx,YS,YS]
  have b9:∀j:Fin 3,(W (s 2))⁻¹ (u j)=W (s 2) (u j):=λj=>by
   apply(W (s 2)).injective;rw[MulAut.apply_inv_self];rcases d3 j with rfl|rfl|rfl
   . rw[hs2.1,Zx,hs2.1,ZL]
   . rw[hs2.2.1,Zx,hs2.2.1,ZL]
   . rw[hs2.2.2,hs2.2.2]
  rw[b9 i];rcases d3 i with rfl|rfl|rfl
  . rw[hs2.1,Zx,b6.1,Zx,hs1.1,ZL]
  . rw[hs2.2.1,Zx,b6.2.1,ZL,hs1.2.1]
  . rw[hs2.2.2,b6.2.2,Zx,hs1.2.2,ZL]
 have a7 (p:E):J (J p)=p:=by rw[<-YS,g5];rfl
 have b1 (p:E):L (L p)=p:=by rw[<-YS,g6];rfl
 have a9 (p:E):J (L p)=V p:=by rw[<-YS,f9]
 have c7 (p:E):L (J p)=V p:=by rw[<-YS,g0]
 have d8 (p:E):J (V p)=L p:=by rw[<-a9,a7]
 have c0 (p:E):L (V p)=J p:=by rw[<-c7,b1]
 have hτ2_inv (p:E):V (V p)=p:=by rw[<-a9,c0,a7]
 have b2:X*X*X=1:=by rw[<-Zw,<-Zw,show x1*x1*x1=x1^3 by rw[ZD,ZC]];apply MulEquiv.ext;intro p;apply YR;change x1^3*p.1*(x1^3)⁻¹=p.1;have:=Zv Subtype.val (Y ⟨x1^3,g4⟩ p);change x1^3*p.1=p.1*x1^3 at this;rw[this];group
 have c8:X*J*X⁻¹=L:=by
  apply ZW.mp;rw[<-Zw,<-Zx,<-Zw,<-Zx,<-Zw];apply a2;intro i
  have b4:(W x1)⁻¹ (u 0)=u 2/\(W x1)⁻¹ (u 1)=u 0/\(W x1)⁻¹ (u 2)=u 1 :=
   ⟨by apply(W x1).injective;rw[MulAut.apply_inv_self,d7],
    by apply(W x1).injective;rw[MulAut.apply_inv_self,d5],
    by apply(W x1).injective;rw[MulAut.apply_inv_self,d6]⟩
  have g7:∀j:Fin 3,(W (s 1))⁻¹ (u j)=W (s 1) (u j):=λj=>by
   apply(W (s 1)).injective;rw[MulAut.apply_inv_self];rcases d3 j with rfl|rfl|rfl
   . rw[hs1.1,Zx,hs1.1,ZL]
   . rw[hs1.2.1,hs1.2.1]
   . rw[hs1.2.2,Zx,hs1.2.2,ZL]
  simp only[Zw,Zx,YS,g7];rcases d3 i with rfl|rfl|rfl
  . rw[hs1.1,Zx,b4.1,Zx,b6.2.2,ZL,d7]
  . rw[hs1.2.1,b4.2.1,b6.1,d5]
  . rw[hs1.2.2,Zx,b4.2.2,Zx,b6.2.1,ZL,d6]
 have c9:X*L*X⁻¹=V:=by
  apply ZW.mp;rw[<-Zw,<-Zx,<-Zw,<-Zx,<-Zw];apply a2;intro i
  have b4:(W x1)⁻¹ (u 0)=u 2/\(W x1)⁻¹ (u 1)=u 0/\(W x1)⁻¹ (u 2)=u 1 :=
   ⟨by apply(W x1).injective;rw[MulAut.apply_inv_self,d7],
    by apply(W x1).injective;rw[MulAut.apply_inv_self,d5],
    by apply(W x1).injective;rw[MulAut.apply_inv_self,d6]⟩
  have b9:∀j:Fin 3,(W (s 2))⁻¹ (u j)=W (s 2) (u j):=λj=>by
   apply(W (s 2)).injective;rw[MulAut.apply_inv_self];rcases d3 j with rfl|rfl|rfl
   . rw[hs2.1,Zx,hs2.1,ZL]
   . rw[hs2.2.1,Zx,hs2.2.1,ZL]
   . rw[hs2.2.2,hs2.2.2]
  simp only[Zw,Zx,YS,b9];rcases d3 i with rfl|rfl|rfl
  . rw[hs2.1,Zx,b4.1,Zx,hs1.2.2,ZL,d7]
  . rw[hs2.2.1,Zx,b4.2.1,Zx,hs1.1,ZL,d5]
  . rw[hs2.2.2,b4.2.2,hs1.2.1,d6]
 have b5:Function.Injective (λp:E=>p^4):=λa b hab=>by
  dsimp only at hab;have h1:(a*b⁻¹)^4=1:=(by rw[b8,Q6,hab,ZH]);obtain⟨k,hk⟩:=k5 (a*b⁻¹);have hcop:Qu 4 (3^k):=(by decide:Qu 4 3).pow_right k
  have h1':a*b⁻¹=1:=Zt.mp
   (Q9.mp (hcop▸Qe (Zr h1) (Zr hk)))
  exact ZW.mp h1'
 have c5:Function.Surjective (λp:E=>p^4) :=
  Finite.injective_iff_surjective.mp b5
 let P0:Qo E :=
  { carrier:={p|J p=p/\L p=p}
    one_mem':=⟨Zy _,Zy _⟩
    mul_mem':=λha hb=>⟨by rw[Zw,ha.1,hb.1],by rw[Zw,ha.2,hb.2]⟩
    inv_mem':=λha=>⟨by rw[Zx,ha.1],by rw[Zx,ha.2]⟩ }
 let P1:Qo E :=
  { carrier:={p|J p=p/\L p=p⁻¹}
    one_mem':=⟨Zy _,by simp⟩
    mul_mem':=λha hb=>⟨by rw[Zw,ha.1,hb.1],by rw[Zw,ha.2,hb.2,a5]⟩
    inv_mem':=λha=>⟨by rw[Zx,ha.1],by rw[Zx,ha.2]⟩ }
 let P2:Qo E :=
  { carrier:={p|J p=p⁻¹/\L p=p}
    one_mem':=⟨by simp,Zy _⟩
    mul_mem':=λha hb=>⟨by rw[Zw,ha.1,hb.1,a5],by rw[Zw,ha.2,hb.2]⟩
    inv_mem':=λha=>⟨by rw[Zx,ha.1],by rw[Zx,ha.2]⟩ }
 let P3:Qo E :=
  { carrier:={p|J p=p⁻¹/\L p=p⁻¹}
    one_mem':=⟨by simp,by simp⟩
    mul_mem':=λha hb=>⟨by rw[Zw,ha.1,hb.1,a5],by rw[Zw,ha.2,hb.2,a5]⟩
    inv_mem':=λha=>⟨by rw[Zx,ha.1],by rw[Zx,ha.2]⟩ }
 let a6 (p:E):E:=p*J p*L p*V p;let a4 (p:E):E:=p*J p*(L p)⁻¹*(V p)⁻¹;let c1 (p:E):E:=p*(J p)⁻¹*L p*(V p)⁻¹;let c2 (p:E):E:=p*(J p)⁻¹*(L p)⁻¹*V p
 have a3 (a b c d:E):(a*b)*(c*d)=(a*c)*(b*d):=by
  calc a*b*(c*d)=a*(b*c)*d:=by group
   _=a*(c*b)*d:=by rw[Y b c]
   _=a*c*(b*d):=by group
 have f7 (p:E):a6 p*a4 p*c1 p*c2 p=p^4:=by
  dsimp[a6,a4,c1,c2]
  have l1:(p*J p*L p*V p)*(p*J p*(L p)⁻¹*(V p)⁻¹)=(p*J p)^2:=by
   calc p*J p*L p*V p*(p*J p*(L p)⁻¹*(V p)⁻¹)=(p*J p)*(L p*V p)*((p*J p)*((L p)⁻¹*(V p)⁻¹)):=by group
    _=((p*J p)*(p*J p))*((L p*V p)*((L p)⁻¹*(V p)⁻¹)):=a3 _ _ _ _
    _=(p*J p)^2*((L p*(L p)⁻¹)*(V p*(V p)⁻¹)):=by rw[<-ZC,a3]
    _=(p*J p)^2:=by simp
  have h23:(p*(J p)⁻¹*L p*(V p)⁻¹)*(p*(J p)⁻¹*(L p)⁻¹*V p)=(p*(J p)⁻¹)^2:=by
   calc p*(J p)⁻¹*L p*(V p)⁻¹*(p*(J p)⁻¹*(L p)⁻¹*V p)=(p*(J p)⁻¹)*(L p*(V p)⁻¹)*((p*(J p)⁻¹)*((L p)⁻¹*V p)):=by group
    _=((p*(J p)⁻¹)*(p*(J p)⁻¹))*((L p*(V p)⁻¹)*((L p)⁻¹*V p)):=a3 _ _ _ _
    _=(p*(J p)⁻¹)^2*((L p*(L p)⁻¹)*((V p)⁻¹*V p)):=by rw[<-ZC,a3]
    _=(p*(J p)⁻¹)^2:=by simp
  calc (p*J p*L p*V p)*(p*J p*(L p)⁻¹*(V p)⁻¹)*(p*(J p)⁻¹*L p*(V p)⁻¹)*(p*(J p)⁻¹*(L p)⁻¹*V p)=((p*J p*L p*V p)*(p*J p*(L p)⁻¹*(V p)⁻¹))*((p*(J p)⁻¹*L p*(V p)⁻¹)*(p*(J p)⁻¹*(L p)⁻¹*V p)):=by group
   _=(p*J p)^2*(p*(J p)⁻¹)^2:=by rw[l1,h23]
   _=(p^2*(J p)^2)*(p^2*((J p)⁻¹)^2):=by rw[b8,b8]
   _=(p^2*p^2)*((J p)^2*((J p)⁻¹)^2):=a3 _ _ _ _
   _=p^4:=by rw[<-ZM,Q6,ZH,ZG]
 have c6 (p:E):a6 p∈P0:=⟨by
  dsimp[a6];simp only[Zw,a7,a9,d8];rw[Y (J p) p,ZA (p*J p),Y (V p) (L p),<-ZA],
  by dsimp[a6];simp only[Zw,c7,b1,c0]
     calc L p*V p*p*J p=(L p*V p)*(p*J p):=by group
      _=(p*J p)*(L p*V p):=Y _ _
      _=p*J p*L p*V p:=by group⟩
 have e4 (p:E):a4 p∈P1:=⟨by
  dsimp[a4];simp only[Zw,Zx,a7,a9,d8];rw[Y (J p) p,ZA (p*J p),Y (V p)⁻¹ (L p)⁻¹,<-ZA],
  by dsimp[a4];simp only[Zw,Zx,c7,b1,c0,a5,ZL]
     calc L p*V p*p⁻¹*(J p)⁻¹=(L p*V p)*(p⁻¹*(J p)⁻¹):=by group
      _=(p⁻¹*(J p)⁻¹)*(L p*V p):=Y _ _
      _=p⁻¹*(J p)⁻¹*L p*V p:=by group⟩
 have e6 (p:E):c1 p∈P2:=⟨by
  dsimp[c1];simp only[Zw,Zx,a7,a9,d8,a5,ZL];rw[Y (J p) p⁻¹,ZA (p⁻¹*J p),Y (V p) (L p)⁻¹,<-ZA],
  by dsimp[c1];simp only[Zw,Zx,c7,b1,c0]
     calc L p*(V p)⁻¹*p*(J p)⁻¹=(L p*(V p)⁻¹)*(p*(J p)⁻¹):=by group
      _=(p*(J p)⁻¹)*(L p*(V p)⁻¹):=Y _ _
      _=p*(J p)⁻¹*L p*(V p)⁻¹:=by group⟩
 have e7 (p:E):c2 p∈P3:=⟨by
  dsimp[c2];simp only[Zw,Zx,a7,a9,d8,a5,ZL];rw[Y (J p) p⁻¹,ZA (p⁻¹*J p),Y (V p)⁻¹ (L p),<-ZA],
  by dsimp[c2];simp only[Zw,Zx,c7,b1,c0,a5,ZL]
     calc L p*(V p)⁻¹*p⁻¹*J p=(L p*(V p)⁻¹)*(p⁻¹*J p):=by group
      _=(p⁻¹*J p)*(L p*(V p)⁻¹):=Y _ _
      _=p⁻¹*J p*L p*(V p)⁻¹:=by group⟩
 have e8:P0≤Φ:=λp hp=>by
  apply(YP p).mp;obtain⟨a,ha⟩:=d1 (d2 p);change e0 a=d2 p at ha;have h0:W (s 0) (d2 p)=d2 p:=(by rw[c4];exact Zv d2 hp.1);have h1:W (s 1) (d2 p)=d2 p:=by rw[c4];exact Zv d2 hp.2
  have hinv (j:Fin 3) (c:ZMod 3):(u j)⁻¹^c.val=u j^(-c).val:=by
   rcases k7 c with rfl|rfl|rfl
   . simp
   . rw[XO,Yt,ZN]
     exact ZS (by rw[<-ZE,k1])
   . rw[Y0,Yq,ZN,Q6]
     exact ZS (by rw[<-ZD,k1])
  let a0:Fin 3->ZMod 3:=λi=>if i=0 then a 0 else -a i;let a1:Fin 3->ZMod 3:=λi=>if i=1 then a 1 else -a i
  have h0':e0 a0=e0 a:=by
   rw[ha,<-h0,<-ha];dsimp[e0,a0]
   simp only[Zw,Zz,b6.1,b6.2.1,b6.2.2,↓reduceIte,
    show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide]
   rw[hinv 1,hinv 2]
  have h1':e0 a1=e0 a:=by
   rw[ha,<-h1,<-ha];dsimp[e0,a1]
   simp only[Zw,Zz,hs1.1,hs1.2.1,hs1.2.2,↓reduceIte,
    show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide]
   rw[hinv 0,hinv 2]
  have k8:a0=a:=d4 h0';have l2:a1=a:=d4 h1'
  have b0 (x:ZMod 3) (h:-x=x):x=0:=by
   rcases k7 x with rfl|rfl|rfl
   . rfl
   . exfalso;exact YI h
   . exfalso;exact YH h
  have l3:a 0=0:=b0 (a 0) (by have:=congrFun l2 0;dsimp[a1] at this;simpa using this);have ha1:a 1=0:=b0 (a 1) (by have:=congrFun k8 1;dsimp[a0] at this;simpa using this);have ha2:a 2=0:=b0 (a 2) (by have:=congrFun k8 2;dsimp[a0] at this;simpa using this);change d2 p=1;rw[<-ha];dsimp[e0];rw[l3,ha1,ha2];simp
 have d0:∀g∈Φ,∃q:E,q^3=g:=by
  let C3:Qo E :=
   { carrier:={g|∃q:E,q^3=g}
     one_mem':=⟨1,ZZ 3⟩
     mul_mem':=by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact⟨a*b,b8 a b 3⟩
     inv_mem':=by rintro _ ⟨a,rfl⟩;exact⟨a⁻¹,Q6 a 3⟩ }
  have hle:Φ≤C3:=by
   rw[show Φ=X0 E 3 from rfl,X0,Zo];rintro _ (⟨l,rfl⟩|⟨a,b,rfl⟩)
   . exact⟨l,rfl⟩
   . exact⟨1,by rw[ZZ,Y a b];group⟩
  exact λg hg=>hle hg
 have g8:P0=⊥:=by
  have j6:Function.Surjective (λa:P0=>a^3):=λa=>by
   obtain⟨p,j9⟩:=c5 a.1;dsimp only at j9
   have g9:p∈P0:=by
    have k9:(J p)^4=p^4:=(by rw[<-Zz,j9,a.2.1]);have l0:(L p)^4=p^4:=(by rw[<-Zz,j9,a.2.2]);exact⟨b5 k9,b5 l0⟩
   obtain⟨q,l5⟩:=d0 p (e8 g9);refine⟨⟨a6 q,c6 q⟩,YR ?_⟩;change(a6 q)^3=a.1;have d9:a6 (q^3)=(a6 q)^3:=(by dsimp[a6];simp only[Zz,b8]);rw[<-d9,l5];dsimp[a6];rw[g9.1,g9.2,<-a9,g9.2,g9.1];rw[<-j9,show (4:ℕ)=3+1 by rfl,ZD,ZD,ZC]
  have k2:Function.Injective (λa:P0=>a^3) :=
   Finite.injective_iff_surjective.mpr j6
  by_contra hne
  have l4:3∣Nat.card P0 :=
   (k5.to_subgroup P0).card_eq_or_dvd.resolve_left (λh1=>hne (Zh _ h1))
  obtain⟨g,hg⟩:=exists_prime_orderOf_dvd_card' (G:=P0) 3 l4;have hg3:g^3=(1:P0)^3:=(by rw[ZZ];exact hg▸Zu g);have hg1:g=1:=k2 hg3;rw[hg1,orderOf_one] at hg;omega
 have b3 (a:P1):X a.1∈P2:=by
  have h1:L (X a.1)=X a.1:=by
   have:L*X=X*J:=(by rw[<-c8];group);rw[<-YS,this,YS,a.2.1]
  have h2:V (X a.1)=(X a.1)⁻¹:=by
   have:V*X=X*L:=(by rw[<-c9];group);rw[<-YS,this,YS,a.2.2,Zx]
  have h0:J (X a.1)=(X a.1)⁻¹:=(by rw[<-c0,h2,Zx,h1]);exact⟨h0,h1⟩
 have c3 (a:P2):X a.1∈P3:=by
  have h1:L (X a.1)=(X a.1)⁻¹:=by
   have:L*X=X*J:=(by rw[<-c8];group);rw[<-YS,this,YS,a.2.1,Zx]
  have h2:V (X a.1)=X a.1:=by
   have:V*X=X*L:=(by rw[<-c9];group);rw[<-YS,this,YS,a.2.2]
  have h0:J (X a.1)=(X a.1)⁻¹:=(by rw[<-c0,h2,h1]);exact⟨h0,h1⟩
 have e9 (a:P3):X a.1∈P1:=by
  have h1:L (X a.1)=(X a.1)⁻¹:=by
   have:L*X=X*J:=(by rw[<-c8];group);rw[<-YS,this,YS,a.2.1,Zx]
  have h2:V (X a.1)=(X a.1)⁻¹:=by
   have:V*X=X*L:=(by rw[<-c9];group);rw[<-YS,this,YS,a.2.2,Zx]
  have h0:J (X a.1)=X a.1:=(by rw[<-c0,h2,Zx,h1,ZL]);exact⟨h0,h1⟩
 have j0:Nat.card P1=Nat.card P2 :=
  Qc
   { toFun:=λa=>⟨X a.1,b3 a⟩
     invFun:=λb=>⟨X (X b.1),e9 ⟨X b.1,c3 b⟩⟩
     left_inv:=λa=>YR (by
      change(X*X*X) a.1=a.1;rw[b2];rfl)
     right_inv:=λb=>YR (by
      change(X*X*X) b.1=b.1;rw[b2];rfl) }
 have j1:Nat.card P2=Nat.card P3 :=
  Qc
   { toFun:=λa=>⟨X a.1,c3 a⟩
     invFun:=λb=>⟨X (X b.1),b3 ⟨X b.1,e9 b⟩⟩
     left_inv:=λa=>YR (by
      change(X*X*X) a.1=a.1;rw[b2];rfl)
     right_inv:=λb=>YR (by
      change(X*X*X) b.1=b.1;rw[b2];rfl) }
 have hP1_le3:Nat.card P1≤3:=by
  let C:=Subgroup.centralizer ({x1}:Set b7);let CP:Qo C:=E.subgroupOf C;haveI:CP.Normal:=Subgroup.normal_subgroupOf
  have j2:Nat.card CP≤3:=by
   have hxC:x1∈C:=YV.mpr rfl;let xC:C⧸CP:=QuotientGroup.mk' CP ⟨x1,hxC⟩;have j7:xC≠1:=λh1=>g3 ((YP (⟨x1,hxC⟩:C)).mp h1);have j3:xC^3=1:=by change QuotientGroup.mk' CP ((⟨x1,hxC⟩:C)^3)=1;exact(YP _).mpr g4
   have k3:orderOf xC=3 :=
    ((Q7 Z2).mp (Zr j3)).resolve_left
     (λh1=>j7 (Zt.mp h1))
   have hidx:3≤Nat.card (C⧸CP):=k3▸Qa Zl (ZX xC);have h1:=YW CP;nlinarith
  let f:P1->CP:=λa =>
   ⟨⟨(a.1*X a.1*X (X a.1)).1,YV.mpr (by
    have hfix:X (a.1*X a.1*X (X a.1))=a.1*X a.1*X (X a.1):=by
     simp only[Zw];have h3:X (X (X a.1))=a.1:=(by change(X*X*X) a.1=a.1;rw[b2];rfl);rw[h3,Y (X a.1*X (X a.1)) a.1,<-ZA]
    have h1:x1*(a.1*X a.1*X (X a.1)).1*x1⁻¹=(a.1*X a.1*X (X a.1)).1 :=
     Zv Subtype.val hfix
    exact(Zs.mp h1).symm)⟩,(a.1*X a.1*X (X a.1)).2⟩
  have j8:Function.Injective f:=λa b hab=>by
   have heq:a.1*X a.1*X (X a.1)=b.1*X b.1*X (X b.1) :=
    YR (Zv (λu:CP=>u.1.1) hab)
   have a8 (x y:E):a4 (x*y)=a4 x*a4 y:=by
    dsimp[a4];simp only[Zw,a5]
    calc x*y*(J x*J y)*((L x)⁻¹*(L y)⁻¹)*((V x)⁻¹*(V y)⁻¹)=((x*J x)*(y*J y))*(((L x)⁻¹*(V x)⁻¹)*((L y)⁻¹*(V y)⁻¹)):=by rw[a3 x y (J x) (J y),ZA ((x*J x)*(y*J y)),a3 (L x)⁻¹ (L y)⁻¹ (V x)⁻¹ (V y)⁻¹]
     _=((x*J x)*((L x)⁻¹*(V x)⁻¹))*((y*J y)*((L y)⁻¹*(V y)⁻¹)):=a3 _ _ _ _
     _=(x*J x*(L x)⁻¹*(V x)⁻¹)*(y*J y*(L y)⁻¹*(V y)⁻¹):=by group
   have f0 (u:P1):a4 u.1=u.1^4:=(by dsimp[a4];rw[u.2.1,u.2.2,<-a9,u.2.2,Zx,u.2.1,ZL];rw[show (4:ℕ)=3+1 by rfl,ZD,ZD,ZC]);have f1 (u:P2):a4 u.1=1:=(by dsimp[a4];rw[u.2.1,u.2.2,<-a9,u.2.2,u.2.1,ZL];group);have f4 (u:P3):a4 u.1=1:=(by dsimp[a4];rw[u.2.1,u.2.2,<-a9,u.2.2,Zx,u.2.1,ZL];group);have h1:=Zv a4 heq
   rw[a8,a8,a8,a8,
    f0 a,f0 b,f1 ⟨X a.1,b3 a⟩,f1 ⟨X b.1,b3 b⟩,
    f4 ⟨X (X a.1),c3 ⟨X a.1,b3 a⟩⟩,f4 ⟨X (X b.1),c3 ⟨X b.1,b3 b⟩⟩,
    ZG,ZG,ZG,ZG] at h1
   exact YR (b5 h1)
  exact(Z6 f j8).trans j2
 have hP_le27:Nat.card E≤27:=by
  let g:P1 × P2 × P3->E:=λq=>q.1.1*q.2.1.1*q.2.2.1
  have j4:Function.Surjective g:=λy=>by
   obtain⟨p,rfl⟩:=c5 y;have k4:a6 p=1:=Zp.mp (g8▸c6 p);refine⟨(⟨a4 p,e4 p⟩,⟨c1 p,e6 p⟩,⟨c2 p,e7 p⟩),?_⟩;change a4 p*c1 p*c2 p=p^4;rw[<-f7 p,k4,ZF]
  have hle:=Nat.card_le_card_of_surjective g j4;rw[Qd,Qd,<-j1,<-j0] at hle;nlinarith
 have hP_ge27:27≤Nat.card E:=by have h1:=YW Φ;rw[k0] at h1;have hpos:0<Nat.card Φ:=Zl;nlinarith
 omega
lemma Yh {H V:Type*}[Group H][Qq H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(U:H)(m0:∀v:V,v^5=1)(g6:Function.Injective act)(g7:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(hox:orderOf U=9)(e8:Nat.card (Subgroup.centralizer ({U}:Set H))≤9)(m1:∀v:V,act U v=v->v=1)(g8:∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2)(N:Qo H)[hNn:N.Normal](g9:IsPGroup 2 N)(l4:∀n∈N,U^3*n=n*U^3)(Y:Qo (H⧸N))[hPn:Y.Normal](b1:Nat.card Y=27)(d7:commutator Y=⊥)(b3:orderOf (QuotientGroup.mk' N U)=9)(e9:(QuotientGroup.mk' N U)^3∈Y)(J:Fin 3->Y)(a0:∀i,J i^3=1)(a9:∀a:Fin 3->ZMod 3,J 0^(a 0).val*J 1^(a 1).val*J 2^(a 2).val=1->a=0)(b4:MulAut.conjNormal (QuotientGroup.mk' N U) (J 0)=J 1)(b5:MulAut.conjNormal (QuotientGroup.mk' N U) (J 1)=J 2)(d2:MulAut.conjNormal (QuotientGroup.mk' N U) (J 2)=J 0)(s:Fin 3->H⧸N)(d8:MulAut.conjNormal (s 0) (J 0)=J 0/\MulAut.conjNormal (s 0) (J 1)=(J 1)⁻¹/\MulAut.conjNormal (s 0) (J 2)=(J 2)⁻¹)(hs1:MulAut.conjNormal (s 1) (J 0)=(J 0)⁻¹/\MulAut.conjNormal (s 1) (J 1)=J 1/\MulAut.conjNormal (s 1) (J 2)=(J 2)⁻¹)(hs2:MulAut.conjNormal (s 2) (J 0)=(J 0)⁻¹/\MulAut.conjNormal (s 2) (J 1)=(J 1)⁻¹/\MulAut.conjNormal (s 2) (J 2)=J 2)(c5:∀h:H⧸N,∃σ:Equiv.Perm (Fin 3),∃ε:Fin 3->ℤˣ,∀i:Fin 3,MulAut.conjNormal h (J i)=J (σ i)^(ε i:ℤ))(c6:∀h:H⧸N,(∀i:Fin 3,MulAut.conjNormal h (J i)=J i)->h∈Y):False:=by
 classical
 let qN:=QuotientGroup.mk' N;let j8:=H⧸N;let x1:j8:=qN U;have j9:MulAut.conjNormal x1 (J 0)=J 1:=b4;have hx1:MulAut.conjNormal x1 (J 1)=J 2:=b5;have hx2:MulAut.conjNormal x1 (J 2)=J 0:=d2
 have l5 (i:Fin 3):i=0\/i=1\/i=2:=by fin_cases i<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
 have W:∀a b:Y,a*b=b*a:=λa b=>by
  have h1:a*b*a⁻¹*b⁻¹∈(⊥:Qo Y) :=
   d7▸Zb (YX a) (YX b)
  exact Zs.mp (ZW.mp h1)
 have k0 (x:ZMod 3):x=0\/x=1\/x=2:=by fin_cases x<;>[exact Ql rfl;exact Qn (Ql rfl);exact Qn (Qn rfl)]
 let X (a:Fin 3->ZMod 3):Y:=J 0^(a 0).val*J 1^(a 1).val*J 2^(a 2).val
 have c7 (i:Fin 3) (x y:ZMod 3):J i^(x+y).val=J i^x.val*J i^y.val:=by
  rw[ZMod.val_add,<-ZM]
  have h1:∀n:ℕ,J i^n=J i^(n % 3):=λn=>by
   have hdiv:=Qb n 3
   conv_lhs=>rw[<-hdiv,ZM,ZO,a0 i,ZZ,ZF]
  exact(h1 (x.val+y.val)).symm
 have b6 (a b:Fin 3->ZMod 3):X (a+b)=X a*X b:=by
  dsimp[X];simp only[Pi.add_apply,c7]
  calc J 0^(a 0).val*J 0^(b 0).val*(J 1^(a 1).val*J 1^(b 1).val)*(J 2^(a 2).val*J 2^(b 2).val)=J 0^(a 0).val*(J 0^(b 0).val*J 1^(a 1).val)*J 1^(b 1).val*J 2^(a 2).val*J 2^(b 2).val:=by group
   _=J 0^(a 0).val*(J 1^(a 1).val*J 0^(b 0).val)*(J 1^(b 1).val*J 2^(a 2).val)*J 2^(b 2).val:=by rw[W (J 0^(b 0).val)];group
   _=J 0^(a 0).val*J 1^(a 1).val*(J 0^(b 0).val*J 2^(a 2).val)*J 1^(b 1).val*J 2^(b 2).val:=by rw[W (J 1^(b 1).val)];group
   _=J 0^(a 0).val*J 1^(a 1).val*(J 2^(a 2).val*J 0^(b 0).val)*J 1^(b 1).val*J 2^(b 2).val:=by rw[W (J 0^(b 0).val)]
   _=(J 0^(a 0).val*J 1^(a 1).val*J 2^(a 2).val)*(J 0^(b 0).val*J 1^(b 1).val*J 2^(b 2).val):=by group
 have b0:Function.Injective X:=λa b hab=>by
  have h0:X (a-b)=1:=(by have h1:=b6 (a-b) b;rw[sub_add_cancel,hab] at h1;exact mul_right_cancel (b:=X b) (by simpa using h1.symm));exact sub_eq_zero.mp (a9 (a-b) h0)
 have a1:Function.Surjective X:=by
  haveI:Qq Y:=Fintype.ofFinite Y;have hcard:Fintype.card (Fin 3->ZMod 3)=Fintype.card Y:=(by rw[<-Nat.card_eq_fintype_card (α:=Y),b1];decide);exact(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp b0
 have a6 (y:Y):y^3=1:=by
  obtain⟨a,rfl⟩:=a1 y;dsimp[X]
  rw[(show Qs _ _ from W _ _).mul_pow,(show Qs _ _ from W _ _).mul_pow,<-ZO,<-ZO,<-ZO,
   ZB _ 3,ZB _ 3,ZB _ 3,ZO,ZO,ZO,
   a0 0,a0 1,a0 2,ZZ,ZZ,ZZ,ZF,ZF]
 have b7 (L:Qo j8) [hLn:L.Normal] (hL_le:L≤Y) (hL_ne:L≠⊥):L=Y:=by
  apply Qf hL_le
  have b9:(J 0).1∈L:=by
   haveI:Qr L:=L.nontrivial_iff_ne_bot.mpr hL_ne;obtain⟨⟨g,j7⟩,hg1⟩:=exists_ne (1:L);have hgP:g∈Y:=hL_le j7;obtain⟨a,ha⟩:=a1 ⟨g,hgP⟩
   have k1:a≠0:=λh0=>hg1 (YR (by
    have h1:(⟨g,hgP⟩:Y)=1:=by rw[<-ha,h0];dsimp[X];simp
    exact Zv (λz:Y=>z.1) h1))
   have j0:∃y:Y,y.1∈L/\∃b:Fin 3->ZMod 3,X b=y/\b 0≠0:=by
    by_cases h0:a 0≠0
    . exact⟨⟨g,hgP⟩,j7,a,ha,h0⟩
    . have m2:a 0=0:=not_ne_iff.mp h0
      by_cases h2:a 2≠0
      . refine⟨MulAut.conjNormal x1 ⟨g,hgP⟩,hLn.conj_mem g j7 x1,
         λi=>if i=0 then a 2 else if i=1 then a 0 else a 1,?_,h2⟩
        rw[<-ha];dsimp[X]
        simp only[Zw,Zz,j9,hx1,hx2,↓reduceIte,
         show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
        rw[W (J 1^(a 0).val*J 2^(a 1).val),<-ZA]
      . have ha2:a 2=0:=not_ne_iff.mp h2
        have h1:a 1≠0:=λha1=>k1 (funext λi=>by rcases l5 i with rfl|rfl|rfl;exact m2;exact ha1;exact ha2)
        refine⟨MulAut.conjNormal x1 (MulAut.conjNormal x1 ⟨g,hgP⟩),
         hLn.conj_mem _ (hLn.conj_mem g j7 x1) x1,
         λi=>if i=0 then a 1 else if i=1 then a 2 else a 0,?_,h1⟩
        rw[<-ha];dsimp[X];simp only[Zw,Zz,j9,hx1,hx2]
        calc J 0^(a 1).val*J 1^(a 2).val*J 2^(a 0).val=J 0^(a 1).val*(J 1^(a 2).val*J 2^(a 0).val):=ZA _ _ _
         _=J 0^(a 1).val*(J 2^(a 0).val*J 1^(a 2).val):=by rw[W (J 1^(a 2).val)]
         _=(J 2^(a 0).val*J 0^(a 1).val)*J 1^(a 2).val:=by rw[<-ZA,W (J 0^(a 1).val)]
   obtain⟨y,l7,b,hb,m8⟩:=j0;have a7:(y*MulAut.conjNormal (s 0) y).1∈L:=L.mul_mem l7 (hLn.conj_mem y.1 l7 (s 0))
   have d9:y*MulAut.conjNormal (s 0) y=J 0^(2*(b 0).val):=by
    rw[<-hb];dsimp[X];simp only[Zw,Zz,d8.1,d8.2.1,d8.2.2,Q6]
    calc J 0^(b 0).val*J 1^(b 1).val*J 2^(b 2).val*(J 0^(b 0).val*(J 1^(b 1).val)⁻¹*(J 2^(b 2).val)⁻¹)=J 0^(b 0).val*(J 1^(b 1).val*J 2^(b 2).val)*(J 0^(b 0).val*((J 1^(b 1).val)⁻¹*(J 2^(b 2).val)⁻¹)):=by group
     _=J 0^(b 0).val*J 0^(b 0).val *
      ((J 1^(b 1).val*J 2^(b 2).val)*((J 1^(b 1).val)⁻¹*(J 2^(b 2).val)⁻¹)):=by
       rw[ZA (J 0^(b 0).val),<-ZA (J 1^(b 1).val*J 2^(b 2).val) (J 0^(b 0).val),
        W (J 1^(b 1).val*J 2^(b 2).val) (J 0^(b 0).val)];group
     _=J 0^(2*(b 0).val)*((J 1^(b 1).val*(J 1^(b 1).val)⁻¹)*(J 2^(b 2).val*(J 2^(b 2).val)⁻¹)):=by
      rw[<-ZM,two_mul,ZA (J 1^(b 1).val),<-ZA (J 2^(b 2).val) (J 1^(b 1).val)⁻¹,
       W (J 2^(b 2).val) (J 1^(b 1).val)⁻¹];group
     _=J 0^(2*(b 0).val):=by simp
   rw[d9] at a7
   have c8:b 0=1\/b 0=2:=by
    rcases k0 (b 0) with h0|h1|h2
    . exact(m8 h0).elim
    . exact Ql h1
    . exact Qn h2
   rcases c8 with h1|h2
   . rw[h1,XO] at a7
     have hsq:((J 0)^2).1^2∈L:=L.pow_mem a7 2;have heq:(J 0^2).1^2=(J 0).1:=(by change((J 0^2)^2).1=(J 0).1;rw[<-ZO,show 2*2=3+1 by rfl,ZM,ZN,a0 0,ZF]);rwa[heq] at hsq
   . rw[h2,Y0] at a7
     have heq:(J 0^(2*2)).1=(J 0).1:=(by change(J 0^4).1=(J 0).1;rw[show (4:ℕ)=3+1 by rfl,ZM,ZN,a0 0,ZF]);rwa[heq] at a7
  have c0:(J 1).1∈L:=(by rw[<-b4];exact hLn.conj_mem _ b9 x1);have f0:(J 2).1∈L:=(by rw[<-b5];exact hLn.conj_mem _ c0 x1);intro g hg;obtain⟨a,ha⟩:=a1 ⟨g,hg⟩
  have k2:g=(J 0).1^(a 0).val*(J 1).1^(a 1).val*(J 2).1^(a 2).val :=
   (Zv Subtype.val ha).symm
  rw[k2];exact L.mul_mem (L.mul_mem (L.pow_mem b9 _) (L.pow_mem c0 _)) (L.pow_mem f0 _)
 let M:Qo H:=Y.comap qN;haveI:M.Normal:=⟨λa ha g=>by change qN (g*a*g⁻¹)∈Y;rw[Zw,Zw,Zx];exact hPn.conj_mem _ ha _⟩;let CN:Qo H:=Subgroup.centralizer (N:Set H)
 haveI:CN.Normal:=⟨λg hg h=>Z9.mpr λn hn=>by
  have hn':h⁻¹*n*h∈N:=(by simpa[ZL] using hNn.conj_mem n hn h⁻¹);have m3:=Z9.mp hg (h⁻¹*n*h) hn'
  calc n*(h*g*h⁻¹)=h*((h⁻¹*n*h)*g)*h⁻¹:=by group
   _=h*(g*(h⁻¹*n*h))*h⁻¹:=by rw[m3]
   _=h*g*h⁻¹*n:=by group⟩
 let CM:Qo H:=M⊓CN;haveI:CM.Normal:=Subgroup.normal_inf_normal M CN
 have f1:CM.map qN=Y:=by
  haveI:(CM.map qN).Normal:=⟨by
   rintro _ ⟨g,hg,rfl⟩ y;obtain⟨h,rfl⟩:=YQ N y
   exact⟨h*g*h⁻¹,‹CM.Normal›.conj_mem g hg h,by simp only[Zw,Zx];rfl⟩⟩
  apply b7 (CM.map qN)
  . rintro _ ⟨g,hg,rfl⟩;exact hg.1
  . intro hb
    have f4:x1^3∈CM.map qN:=⟨U^3,⟨by change qN (U^3)∈Y;rw[Zz];exact e9,
     Z9.mpr λn hn=>(l4 n hn).symm⟩,Zz qN U 3⟩
    rw[hb] at f4;have hd:orderOf x1∣3:=Zr f4;rw[b3] at hd;omega
 have d3:∀a∈CM,∀b∈CM,a*b=b*a:=λa ha b hb=>by
  have c1:a*b*a⁻¹*b⁻¹∈N:=(YP _).mp (by
   change qN (a*b*a⁻¹*b⁻¹)=1;simp only[Zw,Zx];have h1:qN a*qN b=qN b*qN a:=Zv Subtype.val (W ⟨qN a,ha.1⟩ ⟨qN b,hb.1⟩)
   rw[h1];group)
  have c2:∀c∈CM,c*(a*b*a⁻¹*b⁻¹)=(a*b*a⁻¹*b⁻¹)*c:=λc hc =>
   (Z9.mp hc.2 _ c1).symm
  have k3:a^3∈N:=(YP _).mp (by
   change qN (a^3)=1;rw[Zz]
   exact Zv Subtype.val (a6 ⟨qN a,ha.1⟩))
  have k4:a^3*b=b*a^3:=Z9.mp hb.2 _ k3
  have c3:(a*b*a⁻¹*b⁻¹)^3=a^3*b*(a^3)⁻¹*b⁻¹:=by
   have h2:a^2*b*(a^2)⁻¹*b⁻¹=(a*b*a⁻¹*b⁻¹)^2:=by
    calc a^2*b*(a^2)⁻¹*b⁻¹=a*(a*b*a⁻¹*b⁻¹)*(b*a⁻¹*b⁻¹):=by rw[ZC];group
     _=(a*b*a⁻¹*b⁻¹)*a*(b*a⁻¹*b⁻¹):=by rw[c2 a ha]
     _=(a*b*a⁻¹*b⁻¹)*(a*b*a⁻¹*b⁻¹):=by group
     _=(a*b*a⁻¹*b⁻¹)^2:=(ZC _).symm
   calc (a*b*a⁻¹*b⁻¹)^3=(a*b*a⁻¹*b⁻¹)*(a*b*a⁻¹*b⁻¹)^2:=ZE _ 2
    _=(a*b*a⁻¹*b⁻¹)*(a^2*b*(a^2)⁻¹*b⁻¹):=by rw[h2]
    _=(a^2*b*(a^2)⁻¹*b⁻¹)*(a*b*a⁻¹*b⁻¹):=by rw[h2,<-ZD,<-ZE]
    _=a^2*(a*b*a⁻¹*b⁻¹)*(b*(a^2)⁻¹*b⁻¹):=by
     have h1:=c2 (a^2) (CM.pow_mem ha 2)
     calc (a^2*b*(a^2)⁻¹*b⁻¹)*(a*b*a⁻¹*b⁻¹)=(a*b*a⁻¹*b⁻¹)*(a^2*b*(a^2)⁻¹*b⁻¹):=by rw[h2,<-ZD,<-ZE]
      _=(a*b*a⁻¹*b⁻¹)*a^2*(b*(a^2)⁻¹*b⁻¹):=by group
      _=a^2*(a*b*a⁻¹*b⁻¹)*(b*(a^2)⁻¹*b⁻¹):=by rw[<-h1]
    _=a^3*b*(a^3)⁻¹*b⁻¹:=by rw[show (3:ℕ)=2+1 by rfl,ZM,ZN];group
  have hc3:(a*b*a⁻¹*b⁻¹)^3=1:=(by rw[c3,k4];group);obtain⟨r,hr⟩:=g9 ⟨a*b*a⁻¹*b⁻¹,c1⟩;have hc2:(a*b*a⁻¹*b⁻¹)^(2^r)=1:=(by have:=Zv Subtype.val hr;simpa[Zq] using this);have hcop:Qu 3 (2^r):=(by decide:Qu 3 2).pow_right r
  have h1:a*b*a⁻¹*b⁻¹=1:=Zt.mp
   (Q9.mp (hcop▸Qe (Zr hc3) (Zr hc2)))
  exact Zs.mp (ZW.mp h1)
 let P:Qo H :=
  { carrier:={g|g∈CM/\g^3=1}
    one_mem':=⟨CM.one_mem,ZZ 3⟩
    mul_mem':=λ{a b} ha hb=>⟨CM.mul_mem ha.1 hb.1,by
     rw[(show Qs a b from d3 a ha.1 b hb.1).mul_pow,ha.2,hb.2,ZF]⟩
    inv_mem':=λ{a} ha=>⟨CM.inv_mem ha.1,by rw[Q6,ha.2,inv_one]⟩ }
 haveI:P.Normal:=⟨λa ha g=>⟨‹CM.Normal›.conj_mem a ha.1 g,by rw[conj_pow,ha.2,ZG,ZH]⟩⟩
 have c4:P⊓N=⊥:=by
  apply eq_bot_iff.mpr;intro g ⟨hgP,hgN⟩;obtain⟨r,hr⟩:=g9 ⟨g,hgN⟩;have m4:g^(2^r)=1:=(by have:=Zv Subtype.val hr;simpa[Zq] using this);have hcop:Qu 3 (2^r):=(by decide:Qu 3 2).pow_right r;exact Zt.mp (Q9.mp (hcop▸Qe (Zr hgP.2) (Zr m4)))
 have e0:∀g∈P,∀n∈N,g*n=n*g:=λg hg n hn =>
  (Z9.mp hg.1.2 n hn).symm
 let k5:P→*Y :=
  { toFun:=λg=>⟨qN g.1,g.2.1.1⟩
    map_one':=YR (Zy qN)
    map_mul':=λa b=>YR (Zw qN a.1 b.1) }
 have e4:Function.Injective k5:=by rw[injective_iff_map_eq_one];intro g hg;have hgN:g.1∈N:=(YP g.1).mp (Zv Subtype.val hg);exact YR (Zp.mp (c4▸(⟨g.2,hgN⟩:g.1∈P⊓N)))
 have b2:Function.Surjective k5:=λy=>by
  have hy:y.1∈CM.map qN:=f1.symm▸y.2;obtain⟨m,l8,l9⟩:=hy
  have l6:m^3∈N:=(YP _).mp (by
   change qN (m^3)=1;rw[Zz,l9];exact Zv Subtype.val (a6 y))
  obtain⟨r,hr⟩:=g9 ⟨m^3,l6⟩;have d4:(m^3)^(2^r)=1:=by have:=Zv Subtype.val hr;simpa[Zq] using this
  have j1:4^r % 3=1:=by
   clear hr d4
   induction r with
   | zero=>rfl
   | succ r ih=>rw[ZD,Nat.mul_mod,ih]
  let g:=m^(4^r)
  have hgP:g∈P:=⟨CM.pow_mem l8 _,by
   dsimp[g]
   rw[<-ZO,ZB (4^r) 3,ZO,show (4:ℕ)^r=2^r*2^r by rw[<-mul_pow];rfl,
    ZO,d4,ZZ]⟩
  refine⟨⟨g,hgP⟩,YR ?_⟩;change qN (m^(4^r))=y.1;rw[Zz,l9];have hdiv:=Qb (4^r) 3;have m5:y.1^3=1:=Zv Subtype.val (a6 y)
  conv_lhs=>rw[<-hdiv,j1,ZM,ZO,m5,ZZ,ZF,ZN]
 let eP:P≃*Y:=MulEquiv.ofBijective k5 ⟨e4,b2⟩;have f6:Nat.card P=27:=by rw[Qc eP.toEquiv,b1]
 have f7:∀a∈P,∀b∈P,a*b=b*a:=λa ha b hb=>d3 a ha.1 b hb.1;let E:Fin 3->H:=λi=>(eP.symm (J i)).1;have a8 (i:Fin 3):E i∈P:=(eP.symm (J i)).2;have a3 (i:Fin 3):qN (E i)=(J i).1:=Zv Subtype.val (eP.apply_symm_apply (J i))
 have a5 (g:H) (i:Fin 3) (y:P) (hy:qN y.1=qN g*(J i).1*(qN g)⁻¹) :
  g*E i*g⁻¹=y.1:=by
  have h1:eP ⟨g*E i*g⁻¹,‹P.Normal›.conj_mem _ (a8 i) g⟩=eP y:=YR (by
   change qN (g*E i*g⁻¹)=qN y.1
   rw[Zw,Zw,Zx,a3 i,hy])
  exact Zv Subtype.val (eP.injective h1)
 have c9:U*E 0*U⁻¹=E 1 :=
  a5 U 0 (eP.symm (J 1)) (by rw[a3 1,<-b4];rfl)
 have d0:U*E 1*U⁻¹=E 2 :=
  a5 U 1 (eP.symm (J 2)) (by rw[a3 2,<-b5];rfl)
 have d1:U*E 2*U⁻¹=E 0 :=
  a5 U 2 (eP.symm (J 0)) (by rw[a3 0,<-d2];rfl)
 have hzP:U^3∈P:=⟨⟨by change qN (U^3)∈Y;rw[Zz];exact e9,
  Z9.mpr λn hn=>(l4 n hn).symm⟩,
  by rw[<-ZO,show 3*3=9 by rfl];exact hox▸Zu U⟩
 have e6:U^3=E 0*E 1*E 2 ∨
  U^3=(E 0)⁻¹*(E 1)⁻¹*(E 2)⁻¹:=by
  obtain⟨a,ha⟩:=a1 (eP ⟨U^3,hzP⟩);have hfix:MulAut.conjNormal x1 (X a)=X a:=(by rw[ha];apply YR;change qN U*qN (U^3)*(qN U)⁻¹=qN (U^3);rw[Zz,<-ZE,ZD];group);let a':Fin 3->ZMod 3:=λi=>if i=0 then a 2 else if i=1 then a 0 else a 1
  have j2:MulAut.conjNormal x1 (X a)=X a':=by
   dsimp[X,a']
   simp only[Zw,Zz,j9,hx1,hx2,↓reduceIte,
    show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
   rw[W (J 1^(a 0).val*J 2^(a 1).val),<-ZA]
  rw[j2] at hfix;have hfun:a'=a:=b0 hfix;have d5:a 0=a 1:=(by have:=congrFun hfun 1;dsimp[a'] at this;simpa using this);have f8:a 1=a 2:=by have:=congrFun hfun 2;dsimp[a'] at this;simpa using this
  have j3:a 0≠0:=λh0=>by
   have f9:a=0:=funext λi=>by
    rcases l5 i with rfl|rfl|rfl
    . exact h0
    . exact d5.symm.trans h0
    . exact f8.symm.trans (d5.symm.trans h0)
   rw[f9] at ha;have hz1:eP ⟨U^3,hzP⟩=1:=(by rw[<-ha];dsimp[X];simp);have g0:qN (U^3)=1:=Zv (λz:Y=>z.1) hz1;have k6:x1^3=1:=(by rwa[Zz] at g0);have hd:=Zr k6;rw[b3] at hd;omega
  have j4:a 0=1\/a 0=2:=by
   rcases k0 (a 0) with h0|h1|h2
   . exact(j3 h0).elim
   . exact Ql h1
   . exact Qn h2
  rcases j4 with h1|h2
  . left
    have h1':eP ⟨U^3,hzP⟩=eP (eP.symm (J 0)*eP.symm (J 1)*eP.symm (J 2)):=(by rw[<-ha,Zw,Zw,eP.apply_symm_apply,eP.apply_symm_apply,eP.apply_symm_apply];dsimp[X];rw[<-f8,<-d5,h1,XO];simp);exact Zv Subtype.val (eP.injective h1')
  . right
    have h2':eP ⟨U^3,hzP⟩=eP ((eP.symm (J 0))⁻¹*(eP.symm (J 1))⁻¹*(eP.symm (J 2))⁻¹):=by
     rw[<-ha,Zw,Zw,Zx,Zx,Zx,
      eP.apply_symm_apply,eP.apply_symm_apply,eP.apply_symm_apply]
     dsimp[X];rw[<-f8,<-d5,h2,Y0]
     have hinv (i:Fin 3):J i^2=(J i)⁻¹ :=
      ZV (by rw[<-ZD,a0 i])
     rw[hinv 0,hinv 1,hinv 2]
    exact Zv Subtype.val (eP.injective h2')
 let g3:Bool:=decide (U^3=E 0*E 1*E 2);let p:Fin 3->H:=λi=>if g3 then E i else (E i)⁻¹;have d6 (i:Fin 3):p i∈P:=by dsimp[p];split_ifs<;>[exact a8 i;exact P.inv_mem (a8 i)]
 have g4 (i:Fin 3):p i^3=1:=(d6 i).2
 have k7:U^3=p 0*p 1*p 2:=by
  dsimp[p,g3];by_cases h:U^3=E 0*E 1*E 2
  . simp[h]
  . simp only[decide_eq_false h,Bool.false_eq_true,↓reduceIte]
    exact e6.resolve_left h
 have e7:∀a:Fin 3->ZMod 3,p 0^(a 0).val*p 1^(a 1).val*p 2^(a 2).val=1->a=0:=λa ha=>by
  dsimp[p] at ha;by_cases hf:g3=true
  . simp only[hf,↓reduceIte] at ha
    apply a9 a;apply YR;have:=Zv qN ha;simp only[Zw,Zz,Zy,a3] at this;exact this
  . simp only[Bool.eq_false_iff.mpr hf,Bool.false_eq_true,↓reduceIte] at ha
    have g5:∀i:Fin 3,(E i)⁻¹^(a i).val=E i^(-a i).val:=λi=>by
     rcases k0 (a i) with h|h|h
     . rw[h];simp
     . rw[h,XO,Yt,ZN]
       exact ZS (by rw[<-ZE,(a8 i).2])
     . rw[h,Y0,Yq,ZN,Q6]
       exact ZS (by rw[<-ZD,(a8 i).2])
    rw[g5 0,g5 1,g5 2] at ha
    have h0:(-a)=0:=a9 (-a) (Subtype.ext (by
     have:=Zv qN ha;simp only[Zw,Zz,Zy,a3] at this
     exact this))
    exact neg_eq_zero.mp h0
 have a2 (g:H) (i j:Fin 3) (u:ℤˣ)
  (h:g*E i*g⁻¹=E j^(u:ℤ)):g*p i*g⁻¹=p j^(u:ℤ):=by
  dsimp[p];split_ifs
  . exact h
  . calc g*(E i)⁻¹*g⁻¹=(g*E i*g⁻¹)⁻¹:=by group
     _=(E j^(u:ℤ))⁻¹:=by rw[h]
     _=((E j)⁻¹)^(u:ℤ):=(inv_zpow _ _).symm
 have k8:U*p 0*U⁻¹=p 1:=by simpa using a2 U 0 1 1 (by simpa using c9)
 have k9:U*p 1*U⁻¹=p 2:=by simpa using a2 U 1 2 1 (by simpa using d0)
 have l0:U*p 2*U⁻¹=p 0:=by simpa using a2 U 2 0 1 (by simpa using d1)
 let t:Fin 3->H:=λi=>Classical.choose (YQ N (s i));have l1 (i:Fin 3):qN (t i)=s i:=Qj (YQ N (s i))
 have a4 (k i:Fin 3) (u:ℤˣ) (h:MulAut.conjNormal (s k) (J i)=J i^(u:ℤ)) :
  t k*p i*(t k)⁻¹=p i^(u:ℤ):=by
  apply a2 (t k) i i u;apply a5 (t k) i ((eP.symm (J i))^(u:ℤ));rw[Subgroup.coe_zpow,map_zpow,a3 i,l1 k];exact(Zv Subtype.val h).symm
 have ht0:t 0*p 0*(t 0)⁻¹=p 0/\t 0*p 1*(t 0)⁻¹=(p 1)⁻¹/\t 0*p 2*(t 0)⁻¹=(p 2)⁻¹ :=
  ⟨by simpa using a4 0 0 1 (by simpa using d8.1),
   by simpa using a4 0 1 (-1) (by simpa using d8.2.1),
   by simpa using a4 0 2 (-1) (by simpa using d8.2.2)⟩
 have ht1:t 1*p 0*(t 1)⁻¹=(p 0)⁻¹/\t 1*p 1*(t 1)⁻¹=p 1/\t 1*p 2*(t 1)⁻¹=(p 2)⁻¹ :=
  ⟨by simpa using a4 1 0 (-1) (by simpa using hs1.1),
   by simpa using a4 1 1 1 (by simpa using hs1.2.1),
   by simpa using a4 1 2 (-1) (by simpa using hs1.2.2)⟩
 have ht2:t 2*p 0*(t 2)⁻¹=(p 0)⁻¹/\t 2*p 1*(t 2)⁻¹=(p 1)⁻¹/\t 2*p 2*(t 2)⁻¹=p 2 :=
  ⟨by simpa using a4 2 0 (-1) (by simpa using hs2.1),
   by simpa using a4 2 1 (-1) (by simpa using hs2.2.1),
   by simpa using a4 2 2 1 (by simpa using hs2.2.2)⟩
 have b8:∀g:H,∃σ:Equiv.Perm (Fin 3),∃ε:Fin 3->ℤˣ,
  ∀i:Fin 3,g*p i*g⁻¹=p (σ i)^(ε i:ℤ):=λg=>by
  obtain⟨σ,ε,l3⟩:=c5 (qN g);refine⟨σ,ε,λi=>a2 g i (σ i) (ε i) ?_⟩;apply a5 g i ((eP.symm (J (σ i)))^(ε i:ℤ));rw[Subgroup.coe_zpow,map_zpow,a3 (σ i)];exact(Zv Subtype.val (l3 i)).symm
 have j5:∀g:H,(∀i:Fin 3,g*p i*g⁻¹=p i)->g∈P⊔N:=λg hg=>by
  have m6:qN g∈Y:=c6 (qN g) λi=>Subtype.ext (by
   have m7:g*E i*g⁻¹=E i:=by
    have h1:=hg i;dsimp[p] at h1;split_ifs at h1
    . exact h1
    . have h2:=Zv Inv.inv h1
      simpa[Q5,ZL,ZA] using h2
   have:=Zv qN m7
   simpa[Zw,Zx,a3 i] using this)
  obtain⟨y,hy⟩:=b2 ⟨qN g,m6⟩;have j6:qN y.1=qN g:=Zv Subtype.val hy
  have l2:y.1⁻¹*g∈N:=(YP _).mp (by
   change qN (y.1⁻¹*g)=1
   rw[Zw,Zx,j6,ZI])
  rw[show g=y.1*(y.1⁻¹*g) by group];exact(P⊔N).mul_mem (Qg y.2) (Qh l2)
 exact Yg act U m0 g6 g7 hox e8 m1 g8
  N g9 P p d6 g4 f7 f6 e7 k8 k9 l0 k7
  e0 c4 t ht0 ht1 ht2 b8 j5
end Branch2_2C
section Branch2
lemma YF {H V:Type*}[Group H][Qq H][Group.IsSolvable H][CommGroup V][Qq V][Qr V](act:H→*Qp V)(U:H)(f7:Xd H)(a5:∀p:ℕ,p.Prime->p∣Nat.card H->p=2\/p=3)(c5:∀v:V,v^5=1)(a3:Function.Injective act)(a8:∀S:Qo V,(∀g:H,∀v∈S,act g v∈S)->S=⊥\/S=⊤)(hox:orderOf U=9)(Y:Nat.card (Subgroup.centralizer ({U}:Set H))≤9)(d5:∀v:V,act U v=v->v=1)(a9:∀v:V,v≠1->∃c:H,(∃k:ℕ,orderOf c=2^k)/\act c v=v^2):False:=by
 classical
 haveI:Fact (Qt 2):=⟨Z3⟩;haveI:Fact (Qt 3):=⟨Z2⟩;haveI:Fact (Qt 5):=⟨by decide⟩;let N:=X1 H 2;haveI:N.Normal:=X5 2;have c6:IsPGroup 2 N:=X7 2
 have e4:∀n∈N,U^3*n=n*U^3 :=
  (Y6 act U c5 a3 a8 hox Y d5 N c6).1
 let L:=H⧸N;let qN:=QuotientGroup.mk' N;haveI:Qq L:=Fintype.ofFinite L;let x1:L:=qN U;by_cases hx1_in:x1∈X1 L 3
 . exact YC act U a5 c5 a3 a8 hox Y d5 a9 N rfl hx1_in
 . by_cases hall_c2:∀c:L,(∃k:ℕ,orderOf c=2^k)->c^2=1
   . refine Y1 act U c5 a3 hox Y a9 N c6 e4 ?_
     intro c ⟨k,hck⟩;have hd:orderOf (qN c)∣2^k:=hck▸orderOf_map_dvd qN c;obtain⟨m,_,hm⟩:=(Q8 Z3).mp hd;have hsq:(qN c)^2=1:=hall_c2 (qN c) ⟨m,hm⟩;exact(YP (c^2)).mp (by change qN (c^2)=1;rw[Zz];exact hsq)
   . have c7:Xd L:=XF f7 N
     have X:∀p:ℕ,p.Prime->p∣Nat.card L->p=2\/p=3:=λp hp hpd =>
      a5 p hp (hpd.trans N.card_quotient_dvd_card)
     have e6:X1 L 2=⊥:=Xm 2
     have c2:X1 L 5=⊥:=by
      have h5:=X7 (G:=L) 5;obtain⟨k,hk⟩:=h5.exists_card_eq;have f8:k=0:=(by by_contra hne;have f9:5∣Nat.card L:=(dvd_pow_self 5 hne).trans (hk▸(X1 L 5).card_subgroup_dvd_card);rcases X 5 (by decide) f9 with h|h<;>omega);exact Zh _ (by rw[hk,f8,Q1])
     have c8:Subgroup.centralizer ((X1 L 3:Qo L):Set L)≤X1 L 3:=by
      have e7:=Xp (G:=L)
       (λp hp hpd=>(X p hp hpd).elim Ql (λh=>Qn (Ql h))) e6
      rwa[c2,sup_bot_eq] at e7
     have d4:orderOf x1=9:=by
      have hd:orderOf x1∣9:=hox▸orderOf_map_dvd qN U;obtain⟨k,_,hk⟩:=(Q8 Nat.prime_three (m:=2)).mp hd
      have b0:x1^3≠1:=λh1=>by
       have e8:U^3∈N:=(YP (U^3)).mp (by change qN (U^3)=1;rw[Zz];exact h1);obtain⟨r,hr⟩:=c6 ⟨U^3,e8⟩;have g0:(U^3)^(2^r)=1:=(by have:=Zv Subtype.val hr;simpa[Zq] using this);have h3:(U^3)^3=1:=(by rw[<-ZO,show 3*3=9 by rfl];exact hox▸Zu U);have hcop:Qu 3 (2^r):=(by decide:Qu 3 2).pow_right r
       have d6:U^3=1:=Zt.mp
        (Q9.mp (hcop▸Qe (Zr h3) (Zr g0)))
       have g3:=Zr d6;rw[hox] at g3;omega
      interval_cases k
      . exfalso;apply b0;have d7:x1=1:=Zt.mp (by simpa using hk);rw[d7,ZZ]
      . exfalso;apply b0;exact(by simpa using hk)▸Zu x1
      . exact hk
     have b1:Nat.card (Subgroup.centralizer ({x1}:Set L))≤9 :=
      (card_centralizer_quotient_le N U).trans Y
     let W:=X1 L 3;haveI:W.Normal:=X5 3;have e9:IsPGroup 3 W:=X7 3;let Φ:=X0 W 3;haveI:Φ.Normal:=X9 W 3
     obtain⟨b3,b9,a4,u,a0,_,a7,a1,b4,b5,b6,
      ⟨s,f6,b7,hs1,hs2⟩,hmonomial⟩ :=
      Yp c7 X e6 c8 x1 d4 b1 hx1_in hall_c2
     have a6:commutator W=⊥ :=
      Yj W e9 x1 hx1_in b3 b1 b9 a7 a1 u a0
       b4 b5 b6 (s 0) (f6 0) b7.1 b7.2.1 b7.2.2
     have a2:Nat.card W=27 :=
      Yk W e9 a6 x1 hx1_in b3 b1 b9 a4
       a7 a1 u a0 b4 b5 b6 s b7 hs1 hs2
     have c3:Φ=⊥:=(by have h1:=YW Φ;rw[a2,b9] at h1;exact Zh _ (by omega));let c4:=QuotientGroup.mk' Φ
     have c0:Function.Bijective c4:=⟨by
      rw[injective_iff_map_eq_one];intro p hp;exact Zp.mp (c3▸(YP p).mp hp),
      YQ Φ⟩
     let J:W≃*(W⧸Φ):=MulEquiv.ofBijective c4 c0;let uP:Fin 3->W:=λi=>J.symm (u i);have E (h:L) (i:Fin 3):J (MulAut.conjNormal h (uP i))=a7 h (u i):=by change c4 (MulAut.conjNormal h (J.symm (u i)))=a7 h (u i);rw[<-a1 h];exact Zv (a7 h) (J.apply_symm_apply (u i))
     have c1 (i:Fin 3):uP i^3=1:=J.injective (by
      rw[Zz,Zy,J.apply_symm_apply];exact Xa 3 (u i))
     have b2:∀a:Fin 3->ZMod 3,uP 0^(a 0).val*uP 1^(a 1).val*uP 2^(a 2).val=1->a=0:=λa ha=>by
      apply a0 a;have h1:=Zv J ha;dsimp only[uP] at h1;simpa only [Zw,Zz,Zy,J.apply_symm_apply] using h1
     have c9:MulAut.conjNormal x1 (uP 0)=uP 1:=J.injective (by rw[E,b4,J.apply_symm_apply]);have d0:MulAut.conjNormal x1 (uP 1)=uP 2:=J.injective (by rw[E,b5,J.apply_symm_apply]);have d1:MulAut.conjNormal x1 (uP 2)=uP 0:=J.injective (by rw[E,b6,J.apply_symm_apply])
     have f0:MulAut.conjNormal (s 0) (uP 0)=uP 0/\MulAut.conjNormal (s 0) (uP 1)=(uP 1)⁻¹/\MulAut.conjNormal (s 0) (uP 2)=(uP 2)⁻¹ :=
      ⟨J.injective (by rw[E,b7.1,J.apply_symm_apply]),
       J.injective (by rw[E,b7.2.1,Zx,J.apply_symm_apply]),
       J.injective (by rw[E,b7.2.2,Zx,J.apply_symm_apply])⟩
     have f1:MulAut.conjNormal (s 1) (uP 0)=(uP 0)⁻¹/\MulAut.conjNormal (s 1) (uP 1)=uP 1/\MulAut.conjNormal (s 1) (uP 2)=(uP 2)⁻¹ :=
      ⟨J.injective (by rw[E,hs1.1,Zx,J.apply_symm_apply]),
       J.injective (by rw[E,hs1.2.1,J.apply_symm_apply]),
       J.injective (by rw[E,hs1.2.2,Zx,J.apply_symm_apply])⟩
     have f4:MulAut.conjNormal (s 2) (uP 0)=(uP 0)⁻¹/\MulAut.conjNormal (s 2) (uP 1)=(uP 1)⁻¹/\MulAut.conjNormal (s 2) (uP 2)=uP 2 :=
      ⟨J.injective (by rw[E,hs2.1,Zx,J.apply_symm_apply]),
       J.injective (by rw[E,hs2.2.1,Zx,J.apply_symm_apply]),
       J.injective (by rw[E,hs2.2.2,J.apply_symm_apply])⟩
     have d8:∀h:L,∃σ:Equiv.Perm (Fin 3),∃ε:Fin 3->ℤˣ,
      ∀i:Fin 3,MulAut.conjNormal h (uP i)=uP (σ i)^(ε i:ℤ):=λh=>by
      obtain⟨σ,ε,e0⟩:=hmonomial h;exact⟨σ,ε,λi=>J.injective (by rw[E,e0 i,map_zpow,J.apply_symm_apply])⟩
     have d9:∀h:L,(∀i:Fin 3,MulAut.conjNormal h (uP i)=uP i)->h∈W:=λh hh=>by
      apply a4 h;intro p;apply(YP _).mp;have d2:∀a b:W⧸Φ,a*b=b*a:=Xi 3;have g4:∀w:W⧸Φ,w^3=1:=Xa 3;let g5 (a:Fin 3->ZMod 3):W⧸Φ:=u 0^(a 0).val*u 1^(a 1).val*u 2^(a 2).val;obtain⟨_,_,b8⟩:=XJ d2 g4 b9 u a0;obtain⟨a,ha⟩:=b8 (c4 p);have d3 (i:Fin 3):a7 h (u i)=u i:=(by rw[<-E h i,hh i,J.apply_symm_apply]);change c4 (p⁻¹*MulAut.conjNormal h p)=1;rw[Zw,Zx,<-a1 h,<-ha];dsimp[g5];simp only[Zw,Zz,d3,ZI]
     exact Yh act U c5 a3 a8 hox Y d5 a9
      N c6 e4 W a2 a6 d4 b3 uP c1 b2
      c9 d0 d1 s f0 f1 f4 d8 d9
lemma YO:OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H4:=by
 intro G _ _ _ _ h _ih hs h3600 x hcx
 obtain⟨H,V,_,_,_,_,_,_,act,Y,a0,E,a3,a1,L,W,
  X,J,a2,U⟩ :=
  Yv G h hs h3600 hcx
 rcases X with h3|h9
 . exact YD act Y a0 E a3 a1 L h3 J a2 U
 . exact YF act Y a0 E a1 L W h9 J a2 U
end Branch2
end OMA.ConjugacyClassSizesR2H4
theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H4 :=
 OMA.ConjugacyClassSizesR2H4.YO
