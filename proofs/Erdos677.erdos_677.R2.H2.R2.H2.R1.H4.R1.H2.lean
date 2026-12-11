import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

namespace OMA677QuadClosure
open Finset
open scoped Nat
private abbrev F:=Finset
private lemma Z {p:Prop}(h:p:=by omega):p:=h
private lemma V0 {p:Prop}[Decidable p](h:p:=by decide):p:=h
private lemma V1 {p:Prop}(h:p:=by ring):p:=h
private lemma V2 {a:Nat}:a<=a:=le_rfl
private lemma V3 {m n:Nat}(h:m<=n):2^m<=2^n:=Nat.pow_le_pow_right V0 h
private abbrev V4:=Nat.pow_mul
private abbrev V5:=Nat.pow_add
private abbrev V6:=Nat.mul_pow
private abbrev V7:=Nat.mul_comm
private abbrev V8:=Nat.factorial_pos
private abbrev V9:=Nat.div_div_eq_div_mul
private abbrev Va:=Nat.pow_succ
private abbrev Vb:=Nat.mul_sub_left_distrib
private abbrev Vc:=Nat.pow_log_le_self
private abbrev Vd:=Nat.one_le_pow
private abbrev Ve:=Nat.le_add_right
private abbrev Vf:=Nat.gcd_dvd_left
private abbrev Vg:=Nat.gcd_dvd_right
private abbrev Vh:=Nat.mul_assoc
private abbrev Vi:=Nat.div_one
private abbrev Vj:=Nat.ordProj_dvd
private abbrev Vk:=Nat.prod_primeFactors_dvd
private abbrev Vl:=Nat.minFac_dvd
private abbrev Vm:=Nat.mul_div_right
private abbrev Vn:=Nat.factorial_succ
private abbrev Vo:=Nat.div_add_mod
private abbrev Vp:=Nat.mod_lt
private abbrev Vq:=Nat.eq_zero_or_pos
private abbrev Vr:=Nat.zero_le
private abbrev Vs:=Nat.le_succ
private abbrev Vt:=Nat.succ_pos
private abbrev Vu:=Nat.div_le_self
private lemma Y1 {m n:Nat}(h:n∣m):n*(m/n)=m:=Nat.mul_div_cancel' h
private lemma Y2 {m n k:Nat}(h:0< k):m<=n/k<->m*k<=n:=Nat.le_div_iff_mul_le h
private lemma Y3 {a b:Nat}(h:a< b):b≠a:=Nat.ne_of_gt h
private lemma Y4 {m n:Nat}(h:0< n)(d:m∣n):m<=n:=Nat.le_of_dvd h d
private lemma Y5 {a b c:Nat}(h1:a<=b)(h2:b<=c):a<=c:=le_trans h1 h2
private lemma Y6 {a b:Nat}(h:a< b):a<=b:=Nat.le_of_lt h
private lemma Y7 {a b c:Nat}(h1:a∣b)(h2:b∣c):a∣c:=dvd_trans h1 h2
private lemma Y8 {ι:Type*}{s t:F ι}{f:ι->Nat}(h:s⊆t):∑x∈s,f x<=∑x∈t,f x:=sum_le_sum_of_subset h
private lemma Y9 {ι:Type*}{s t:F ι}(h:s⊆t):s.card<=t.card:=card_le_card h
private lemma Ya {ι:Type*}(p:ι->Prop)[DecidablePred p](s:F ι):s.filter p⊆s:=filter_subset p s
private lemma Yb {b m n:Nat}(hb:1< b)(h:b^m<=n):m<=Nat.log b n:=Nat.le_log_of_pow_le hb h
private lemma Yc (n:Nat){b:Nat}(h:0< b):n< b*(n/b+1):=Nat.lt_mul_div_succ n h
private lemma Yd {m n k:Nat}(h:0< k):m/k<=n<->m<=k*n+(k-1):=Nat.div_le_iff_le_mul_add_pred h
private lemma Ye {m n k:Nat}(h:0< k):m/k< n<->m< n*k:=Nat.div_lt_iff_lt_mul h
private lemma Yf {m n:Nat}(h:n∣m):m/n∣m:=Nat.div_dvd_of_dvd h
private lemma Yg {m n k:Nat}(h:0< k)(e:k*m=k*n):m=n:=Nat.eq_of_mul_eq_mul_left h e
private lemma Yh {m n:Nat}(h1:m∣n)(h2:0< n):0< m:=Nat.pos_of_dvd_of_pos h1 h2
private lemma Yi {n m:Nat}(h:m<=n):n-m+m=n:=Nat.sub_add_cancel h
private lemma Yj {m n:Nat}(h:m<=n):m+(n-m)=n:=Nat.add_sub_of_le h
private lemma Yk {a b c:Nat}(h:a<=b):a/c<=b/c:=Nat.div_le_div_right h
private lemma Yl {ι:Type*}{s:F ι}{f g:ι->Nat}:∑x∈s,(f x+g x)=∑x∈s,f x+∑x∈s,g x:=sum_add_distrib
private lemma Ym {ι:Type*}{s:F ι}{f:ι->Nat}{a:Nat}:a*∑x∈s,f x=∑x∈s,a*f x:=mul_sum s f a
private lemma Yn {b x y:Nat}(hx:x≠0)(h:x< b^y):Nat.log b x< y:=Nat.log_lt_of_lt_pow hx h
private lemma Yo {ι:Type*}{s:F ι}{f g:ι->Nat}(h:∀x∈s,f x=g x):∑x∈s,f x=∑x∈s,g x:=sum_congr rfl h
private lemma Yp {m n:Nat}:m∈n.divisors<->m∣n/\n≠0:=Nat.mem_divisors
private lemma Yq {n m k:Nat}(h:n< m)(hk:0< k):k*n< k*m:=Nat.mul_lt_mul_of_pos_left h hk
private lemma Yr {α:Type*}{s:F α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p<->a∈s/\p a:=mem_filter
private lemma Ys {α:Type*}[DecidableEq α]{s:F α}{a b:α}(h:a∈s.erase b):a∈s:=mem_of_mem_erase h
private lemma Yt {a b c:Nat}:c∈Ioc a b<->a< c/\c<=b:=mem_Ioc
private lemma Yu {α:Type*}{s:F α}{p:α->Prop}[DecidablePred p]{a:α}(h:a∈s.filter p):a∈s/\p a:=mem_filter.mp h
private lemma Yv {α:Type*}{s:F α}{p:α->Prop}[DecidablePred p]{a:α}(h:a∈s/\p a):a∈s.filter p:=mem_filter.mpr h
private lemma Yw {a b c:Nat}(h:c∈Ioc a b):a< c/\c<=b:=mem_Ioc.mp h
private lemma Yx {a b c:Nat}(h:a< c/\c<=b):c∈Ioc a b:=mem_Ioc.mpr h
private lemma Yy {a b c:Nat}(h:c∈Icc a b):a<=c/\c<=b:=mem_Icc.mp h
private lemma Y0 {a b c:Nat}(h:a<=c/\c<=b):c∈Icc a b:=mem_Icc.mpr h
private lemma Vw (a:Nat){b:Nat}(h:0< b):a<=a*b:=Nat.le_mul_of_pos_right a h
private lemma Vx (a:Nat){b:Nat}(h:0< b):a<=b*a:=Nat.le_mul_of_pos_left a h
private lemma Vz {a b:Nat}:a • b=a*b:=smul_eq_mul a b
private def C_num:Nat:=1
private def C_den:Nat:=50
private def E_QUAD:Nat:=4096
private def K_QUAD:Nat:=2^E_QUAD
private def K_BHP:Nat:=K_QUAD
private lemma mL (c:Nat){a b:Nat}(h:a<=b):c*a<=c*b:=Nat.mul_le_mul_left c h
private lemma mR (c:Nat){a b:Nat}(h:a<=b):a*c<=b*c:=Nat.mul_le_mul_right c h
private lemma mM {a b c d:Nat}(e:a<=b)(f:c<=d):a*c<=b*d:=Nat.mul_le_mul e f
private lemma pL {a b:Nat}(h:a<=b)(n:Nat):a^n<=b^n:=Nat.pow_le_pow_left h n
private lemma pR {a m n:Nat}(b:0< a)(h:m<=n):a^m<=a^n:=Nat.pow_le_pow_right b h
private lemma aL {a b:Nat}(h:a<=b)(c:Nat):c+a<=c+b:=Nat.add_le_add_left h c
private lemma aR {a b:Nat}(h:a<=b)(c:Nat):a+c<=b+c:=Nat.add_le_add_right h c
private lemma aA {a b c d:Nat}(e:a<=b)(f:c<=d):a+c<=b+d:=Nat.add_le_add e f
private lemma mP {a b:Nat}(c:0< a)(d:0< b):0< a*b:=Nat.mul_pos c d
private lemma pP {a n:Nat}(h:0< a):0< a^n:=Nat.pow_pos h
private lemma a3 {a b c:Nat}(h:a*b<=a*c)(d:0< a):b<=c:=Nat.le_of_mul_le_mul_left h d
private lemma a4 {a b c:Nat}(h:b*a<=c*a)(d:0< a):b<=c:=Nat.le_of_mul_le_mul_right h d
private abbrev a5:=Nat.mul_div_le
private abbrev a6:=Vu
private lemma a7 {ι : Type*}{s:F ι}{f g : ι -> Nat}(h:∀i∈s,f i<=g i):∑i∈s,f i<=∑i∈s,g i:=sum_le_sum h
private lemma a8 {ι : Type*}{s:F ι}{f g : ι -> Nat}(h:∀i∈s,f i<=g i):∏i∈s,f i<=∏i∈s,g i:=prod_le_prod' h
private def lInt (s k:Nat):Nat:=(Ioc s (s+k)).lcm id
private def a9 (s k:Nat):Nat:=∏i∈Ioc s (s+k),i
private def aa (k:Nat):Nat:=(Icc 1 k).lcm id
private def primesIn (a b:Nat):Finset Nat:=(Ioc a b).filter Nat.Prime
private def primeCount (a b:Nat):Nat:=(primesIn a b).card
private def ab (m k a0:Nat):F Nat:=(Ioc m (m+k)).filter (λx=>¬a0∣x)
private def ap (m n k J:Nat):F (Nat × Nat):=
 (Icc 1 J ×ˢ Icc 1 J).filter
  (λp=>1<=p.2/\p.2< p.1/\p.2*m< p.1*(n+k)/\p.1*n< p.2*(m+k))
private def ac (m n k X:Nat):F (Nat × Nat):=(ap m n k X).filter (λp=>Nat.Coprime p.1 p.2)
private def ad (m n k J a0:Nat):F (Nat × Nat):=(ap m n k J).filter (λp=>¬a0∣p.1)
private def ae (m n k J a0 b0:Nat):F (Nat × Nat):=
 (ap m n k J).filter
  (λp=>(p.1/Nat.gcd p.1 p.2,p.2/Nat.gcd p.1 p.2)≠(a0,b0))
private lemma af {s k x:Nat}(a:x∈Ioc s (s+k)):0< x:=by
 have:=Yw a;omega
private lemma ag {S:F Nat}(a:∀x∈S,0< x):0< S.lcm id:=
 Yh (lcm_dvd λ_ hx=>dvd_prod_of_mem id hx)
  (Finset.prod_pos a)
private lemma ah (s k:Nat):lInt s k∣a9 s k:=lcm_dvd λ_ hx=>dvd_prod_of_mem id hx
private lemma aj (s k:Nat):0< a9 s k:=Finset.prod_pos λ_ hx=>af hx
private lemma ak (s k:Nat):0< lInt s k:=Yh (ah s k) (aj s k)
private lemma am (k:Nat):aa k=lInt 0 k:=by
 unfold aa lInt;congr 1;ext x;simp only[mem_Icc,Yt,zero_add];omega
private lemma an (k:Nat):0< aa k:=by rw[am];exact ak 0 k
private lemma aq {a b p:Nat}(c:0< a)(d:0< b):(a*b).factorization p=a.factorization p+b.factorization p:=by rw[Nat.factorization_mul (Y3 c) (Y3 d),Finsupp.add_apply]
private lemma ar (a k p:Nat):(a^k).factorization p=k*a.factorization p:=by rw[Nat.factorization_pow,Finsupp.smul_apply,Vz]
private lemma au {a b:Nat}(d:0< a)(e:0< b)(h:∀p,p.Prime->a.factorization p<=b.factorization p):a∣b:=by
 rw[<-Nat.factorization_le_iff_dvd (Y3 d) (Y3 e)];intro p;by_cases c:p.Prime
 ·exact h p c
 ·simp [Nat.factorization_eq_zero_of_not_prime _ c]
private lemma av (s k p:Nat):(lInt s k).factorization p=(Ioc s (s+k)).sup (λa=>a.factorization p):=Finset.factorization_lcm (λ_ ha=>Y3 (af ha)) p
private lemma aw {k p:Nat}(b:p.Prime):(aa k).factorization p=Nat.log p k:=by
 rw[am,av];refine le_antisymm (Finset.sup_le λa ha=>?_) ?_
 ·have:=Yw ha
  exact Yb b.one_lt
   (Y5 (Y4 Z (Vj a p)) Z)
 ·by_cases c:k=0
  ·subst c;simp
  ·have e:p^Nat.log p k∈Ioc 0 (0+k):=by
    rw[Yt,zero_add];exact ⟨pP b.pos,Vc p c⟩
   have d:(p^Nat.log p k).factorization p=Nat.log p k:=by rw[ar,b.factorization_self,mul_one]
   rw[<-d];exact le_sup (f:=λa=>a.factorization p) e
private lemma ax (p x n:Nat)(h:x<=n):Nat.log p x< n+2:=by
 by_cases a:x=0
 ·subst a;simp
 ·exact lt_of_lt_of_le (Nat.log_lt_self p a) Z
private lemma ay (s k d:Nat)(a:0< d):s/d+k/d<=(s+k)/d/\(s+k)/d<=s/d+k/d+1:=by
 constructor
 ·refine (Y2 a).mpr ?_
  have:=a5 s d
  have:=a5 k d
  have:(s/d+k/d)*d=d*(s/d)+d*(k/d):=V1
  omega
 ·have:=Vo s d
  have:=Vp s a
  have:=Vo k d
  have:=Vp k a
  have b:s+k< (s/d+k/d+2)*d:=by
   have:(s/d+k/d+2)*d=d*(s/d)+d*(k/d)+d+d:=V1
   omega
  have c:=(Ye a).mpr b;omega
private lemma az {m n k J:Nat}{p:Nat × Nat} : p∈ap m n k J<->1<=p.1/\p.1<=J/\1<=p.2/\p.2< p.1/\p.2*m< p.1*(n+k)/\p.1*n< p.2*(m+k):=by simp only[ap,Yr,mem_product,mem_Icc];omega
private lemma b3 {m n k X:Nat}{p:Nat × Nat} : p∈ac m n k X<->1<=p.1/\p.1<=X/\1<=p.2/\p.2< p.1/\p.2*m< p.1*(n+k)/\p.1*n< p.2*(m+k)/\Nat.Coprime p.1 p.2:=by simp only[ac,Yr,az];tauto
private lemma b4 {m n k a b:Nat}(c:a<=b):ac m n k a⊆ac m n k b:=λ_ hp=>by
 rw[b3]at hp ⊢;exact ⟨hp.1,Y5 hp.2.1 c,hp.2.2⟩
private lemma b5 (m n k J a0 b0:Nat):ad m n k J a0⊆ae m n k J a0 b0:=by
 intro p hp;simp only[ad,ae,Yr]at hp ⊢;refine ⟨hp.1,λh=>hp.2 ⟨Nat.gcd p.1 p.2,?_⟩⟩;have a:p.1/Nat.gcd p.1 p.2=a0:=congrArg Prod.fst h;rw[V7,<-a,Y1 (Vf p.1 p.2)]
private lemma b6 {a b d:Nat}(c:0< d)(_hab:a<=b):((Ioc a b).filter (λx=>d∣x)).card=b/d-a/d:=by
 rw[<-Nat.card_Ioc (a/d) (b/d)]
 symm
 refine card_bij (λq _=>d*q) (λq hq=>?_)
  (λ_ _ _ _ h=>Yg c h) (λx hx=>?_)
 ·have hq':=Yw hq;refine Yv ⟨Yx ⟨?_,?_⟩,dvd_mul_right d q⟩
  ·exact lt_of_lt_of_le (Yc a c) (mL d Z)
  ·exact Y5 (mL d hq'.2) (a5 b d)
 ·obtain ⟨hxI,⟨q,rfl⟩⟩:=Yu hx;have hx':=Yw hxI;refine ⟨q,Yx ⟨?_,?_⟩,rfl⟩
  ·exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (a5 a d) hx'.1)
  ·exact (Y2 c).mpr (by rw[V7 q d];exact hx'.2)
private lemma b7 (x:Nat)(a:1<=x):2^Nat.log 2 x<=x:=Vc 2 Z
private lemma b8 (x:Nat):x< 2^(Nat.log 2 x+1):=Nat.lt_pow_succ_log_self V0 x
private lemma b9 (x:Nat):x<=2^(Nat.log 2 x+1):=Nat.le_of_lt (b8 x)
private lemma ba {a b:Nat}(h:2^a<=2^b):a<=b:=(Nat.pow_le_pow_iff_right V0).mp h
private lemma bb {A B b a:Nat}(d:A<=B)(c:2^b<=A)(e:B<=2^a)(f:a< b):False:=Nat.not_lt_of_ge (ba (Y5 (Y5 c d) e)) f
private lemma bc {a b d:Nat}(c:0< d)(h:a^d<=b^d):a<=b:=by
 by_contra hlt;exact Nat.not_lt_of_ge h (Nat.pow_lt_pow_left (Nat.lt_of_not_le hlt) (Y3 c))
private lemma bd (t:Nat):2^(1660*t)<=(324^200)^t:=by
 have h:(2:Nat)^83<=324^10:=V0
 calc (2:Nat)^(1660*t)=(2^83)^(20*t):=by rw[(V1:1660*t=83*(20*t)),V4]
  _<=(324^10)^(20*t):=pL h _
  _= (324^200)^t:=by rw[<-V4,(V1:10*(20*t)=200*t),V4]
private lemma be:5^200<=2^465:=by
 have h:(5:Nat)^40<=2^93:=V0
 calc (5:Nat)^200=(5^40)^5:=by rw[(V0:(200:Nat)=40*5),V4]
  _<=(2^93)^5:=pL h 5
  _= 2^465:=by rw[(V0:(465:Nat)=93*5),V4]
private lemma bf:6^200<=2^520:=by
 have h:(6:Nat)^5<=2^13:=V0
 calc (6:Nat)^200=(6^5)^40:=by rw[(V0:(200:Nat)=5*40),V4]
  _<=(2^13)^40:=pL h 40
  _= 2^520:=by rw[(V0:(520:Nat)=13*40),V4]
private lemma bg:7^200<=2^568:=by
 have h:(7:Nat)^25<=2^71:=V0
 calc (7:Nat)^200=(7^25)^8:=by rw[(V0:(200:Nat)=25*8),V4]
  _<=(2^71)^8:=pL h 8
  _= 2^568:=by rw[(V0:(568:Nat)=71*8),V4]
private lemma bh (t:Nat):2^(1950*t)<=(864^200)^t:=by
 have h:(2:Nat)^39<=864^4:=V0
 calc (2:Nat)^(1950*t)=(2^39)^(50*t):=by rw[(V1:1950*t=39*(50*t)),V4]
  _<=(864^4)^(50*t):=pL h _
  _= (864^200)^t:=by rw[<-V4,(V1:4*(50*t)=200*t),V4]
private lemma bj:9^200<=8^200*2^34:=by
 have h:(9:Nat)^100<=8^100*2^17:=V0
 calc (9:Nat)^200=(9^100)^2:=by rw[(V0:(200:Nat)=100*2),V4]
  _<=(8^100*2^17)^2:=pL h 2
  _= 8^200*2^34:=by rw[V6,<-V4,<-V4]
private lemma bk {ι : Type*}(s:F ι)(f e : ι -> Nat)(h:∀i∈s,f i<=2^e i):∏i∈s,f i<=2^(∑i∈s,e i):=by
 induction s using Finset.cons_induction with
 | empty=>simp
 | cons a s ha ih =>
  rw[prod_cons,sum_cons,V5];exact mM (h a (mem_cons_self a s)) (ih λi hi=>h i (mem_cons_of_mem hi))
private lemma bm {k:Nat}(a:K_QUAD<=k):4096<=Nat.log 2 k:=by
 have b:E_QUAD=4096:=rfl;rw[<-b];exact Yb V0 a
private lemma bn:2^40<=K_QUAD:=V3 (by unfold E_QUAD;omega)
private lemma bp {k:Nat}(a:K_QUAD<=k):1<=k:=Y5 (Vd E_QUAD 2 V0) a
private lemma bq:∀t,12<=t->250*(t+1)< 2^t:=by
 intro t ht;induction t,ht using Nat.le_induction with
 | base=>decide
 | succ t _ ih=>rw[Va];omega
private lemma br {L:Nat}(b:4096<=L):250*(Nat.log 2 L+1)<=L:=by
 set t:=L/250;have a:L< 2^t:=lt_of_lt_of_le (Z:L< 250*(t+1)) (Nat.le_of_lt (bq t Z))
 have:=Yn Z a;omega
private lemma bs {a:Nat}(d:9<=a):9*(Nat.log 2 a+1)<=4*a:=by
 by_cases c:a< 16
 ·have:=Yn Z (Z:a< 2^4);omega
 ·have b:∀e,4<=e->9*(e+1)<=4*2^e:=by
   intro e he;induction e,he using Nat.le_induction with
   | base=>decide
   | succ e _ ih=>rw[Va];omega
  exact Y5 (b _ (Yb V0 (Z:2^4<=a))) (mL 4 (b7 a Z))
private lemma bt:∀L,200<=L->100000000*L^7<=2^L:=by
 intro L hL;induction L,hL using Nat.le_induction with
 | base =>
  have b:83<=200:=Z
  calc 100000000*200^7<=2^27*(2^8)^7:=mM V0 (pL V0 7)
   _= 2^83:=by rw[<-V4,<-V5]
   _<=2^200:=V3 b
 | succ L hL ih =>
  rw[Va];have a:(L+1)^7<=2*L^7:=by
   have c:(L+1)^7=L^7+7*L^6+21*L^5+35*L^4+35*L^3+21*L^2+7*L+1:=V1;have d:10*L^6<=L^7:=by
    calc _<=L*L^6:=mR _ Z
     _= L^7:=V1
   have f:21*L^5<=L^6:=by
    calc _<=L*L^5:=mR _ Z
     _= L^6:=V1
   have e:35*L^4<=L^5:=by
    calc _<=L*L^4:=mR _ Z
     _= L^5:=V1
   have g:35*L^3<=L^4:=by
    calc _<=L*L^3:=mR _ Z
     _= L^4:=V1
   have h2':21*L^2<=L^3:=by
    calc _<=L*L^2:=mR _ Z
     _= L^3:=V1
   have h1':7*L+1<=L^2:=by nlinarith
   have:L^5<=L^6:=pR Z V0
   have:L^4<=L^6:=pR Z V0
   have:L^3<=L^6:=pR Z V0
   have:L^2<=L^6:=pR Z V0;omega
  calc 100000000*(L+1)^7<=100000000*(2*L^7):=mL _ a
   _= 100000000*L^7*2:=V1
   _<=2^L*2:=mR 2 ih
private lemma bu:∀t,200<=t->100000*(4*t+4)<=2^t:=by
 intro t ht;induction t,ht using Nat.le_induction with
 | base =>
  have a:27<=200:=Z
  calc 100000*(4*200+4)<=2^27:=V0
   _<=2^200:=V3 a
 | succ t _ ih=>rw[Va];omega
private lemma bv {L:Nat}(b:800<=L):100000*L*2^(3*L/4)<=2^L:=by
 have a:100000*L<=2^(L/4):=Y5 (mL 100000 (Z:L<=4*(L/4)+4)) (bu (L/4) Z)
 calc _<=2^(L/4)*2^(3*L/4):=mR _ a
  _= 2^(L/4+3*L/4):=by rw[<-V5]
  _<=2^L:=V3 Z
private lemma bw {k:Nat}(a:K_QUAD<=k):2^40<=k/Nat.log 2 k:=by
 set L:=Nat.log 2 k;have c:4096<=L:=bm a;refine (Y2 Z).mpr ?_;have b:L<=2^(L-40):=by have:=bq (L-40) Z;omega
 calc 2^40*L<=2^40*2^(L-40):=mL _ b
  _= 2^(40+(L-40)):=by rw[<-V5]
  _= 2^L:=by congr 1;omega
  _<=k:=b7 k (bp a)
private lemma bx {m k:Nat}(b:K_QUAD<=k)(hhi:C_den*m<=C_num*k^2*(Nat.log 2 k)^2):Nat.log 2 (m+k)+1<=3*Nat.log 2 k+10:=by
 set L:=Nat.log 2 k;have g:4096<=L:=bm b;have c:=bp b;have e:m<=k^2*L^2:=by unfold C_den C_num at hhi;rw[one_mul]at hhi;omega
 have a:L<=2^(L/2):=by have:=bq (L/2) Z;omega
 have d:k<=k^2*L^2:=by
  calc k=k*1:=V1
   _<=k*(k*L^2):=mL k (mP c (by positivity))
   _= k^2*L^2:=V1
 have f:m+k< 2^(3*L+10):=
  calc _<=2*(k^2*L^2):=Z
   _<=2*((2^(L+1))^2*(2^(L/2))^2):=mL 2 (mM (pL (b9 k) 2) (pL a 2))
   _= 2^(2*(L+1)+2*(L/2)+1):=by rw[<-V4,<-V4,<-V5,V7 _ 2,V7 _ 2,Va,V7]
   _< 2^(3*L+10):=Nat.pow_lt_pow_right V0 Z
 exact Yn Z f
private lemma bz (a b:Nat)(t:a<=b):aa (a+b)∣aa b*Nat.choose (a+b) a:=by
 have c:0< Nat.choose (a+b) a:=Nat.choose_pos Z;refine au (an _) (mP (an b) c) λp hp=>?_
 rw[aq (an b) c,aw hp,aw hp];set e:=Nat.log p (a+b);by_cases n:e=0;· omega
 ·by_cases k:p^e<=b
  ·exact Y5 (Yb hp.one_lt k) (Ve _ _)
  ·have h:a+b≠0:=by intro h0;apply n;simp [e,h0]
   have m:p^e<=a+b:=Vc p h
   have d:p^(e-1)<=b:=a4 (by
    rw[<-pow_succ,Yi (Z:1<=e)];have:=hp.two_le;nlinarith) hp.pos
   have o:e-1<=Nat.log p b:=Yb hp.one_lt d;have f:=Nat.choose_mul_factorial_mul_factorial ((Z:a<=a+b));rw[Nat.add_sub_cancel_left]at f;have q:=congrArg (λx=>x.factorization p) f;rw[aq (mP c (V8 a)) (V8 b),aq c (V8 a),Nat.factorization_factorial hp (ax p a (a+b) Z),Nat.factorization_factorial hp (ax p b (a+b) Z),Nat.factorization_factorial hp (ax p (a+b) (a+b) V2)]at q;have g:e∈Ico 1 (a+b+2):=mem_Ico.mpr ⟨by omega,ax p (a+b) (a+b) V2⟩;have r:(∑j∈Ico 1 (a+b+2),a/p^j)+(∑j∈Ico 1 (a+b+2),b/p^j)+1<=∑j∈Ico 1 (a+b+2),(a+b)/p^j:=by
    rw[<-Yl,<-add_sum_erase _ _ g,<-add_sum_erase _ _ g];have u:=a7 (s:=(Ico 1 (a+b+2)).erase e) λj _=>(ay a b (p^j) (pP hp.pos)).1
    have:a/p^e=0:=Nat.div_eq_of_lt Z
    have:b/p^e=0:=Nat.div_eq_of_lt Z
    have:1<=(a+b)/p^e:=(Y2 (pP hp.pos)).mpr (by simpa using m);omega
   omega
private theorem c0 (k:Nat):aa k<=4^k:=by
 induction k using Nat.strong_induction_on with
 | _ k ih =>
  by_cases n:k<=1
  ·interval_cases k <;> decide
  ·rcases Nat.even_or_odd' k with ⟨m,rfl | rfl⟩
   ·have e:Nat.choose (2*m) m<=4^m:=by
     have g:=single_le_sum (f:=λi=>Nat.choose (2*m) i) (λ_ _=>Vr _) (mem_range.mpr (Z:m< 2*m+1));rw[Nat.sum_range_choose,show (2:Nat)^(2*m)=4^m by rw[pow_mul];rfl]at g;exact g
    have c:aa (2*m)<=aa m*Nat.choose (2*m) m:=Y4 (mP (an m) (Nat.choose_pos Z)) (by rw[two_mul];exact bz m m V2)
    calc aa (2*m)<=4^m*4^m:=Y5 c (mM (ih m Z) e)
     _= 4^(2*m):=by rw[<-pow_add,two_mul]
   ·have e:Nat.choose (2*m+1) m<=4^m:=by
     have h:Nat.choose (2*m+1) m+Nat.choose (2*m+1) (m+1)<=∑i∈range (2*m+2),Nat.choose (2*m+1) i:=by
      have j:=Y8 (f:=λi=>Nat.choose (2*m+1) i)
       (show ({m,m+1} : F Nat)⊆range (2*m+2) from
        λx hx=>by simp only[mem_insert,mem_singleton]at hx;exact mem_range.mpr Z)
      rwa[sum_pair (Z:m≠m+1)]at j
     have d:Nat.choose (2*m+1) (m+1)=Nat.choose (2*m+1) m:=by rw[(Z:2*m+1=m+(m+1))];exact (Nat.choose_symm_add (a:=m) (b:=m+1)).symm
     rw[Nat.sum_range_choose,d,pow_succ',show (2:Nat)^(2*m)=4^m by rw[pow_mul];rfl]at h;omega
    have c:aa (2*m+1)<=aa (m+1)*Nat.choose (2*m+1) m:=
     Y4 (mP (an (m+1)) (Nat.choose_pos Z))
      (by rw[(Z:2*m+1=m+(m+1))];exact bz m (m+1) Z)
    calc aa (2*m+1)<=4^(m+1)*4^m:=Y5 c (mM (ih (m+1) Z) e)
     _= 4^(2*m+1):=by rw[<-pow_add];congr 1;omega
private def cP (n:Nat):Nat:=n !*(n/30) !
private def cQ (n:Nat):Nat:=(n/2) !*(n/3) !*(n/5) !
private lemma c1 (n:Nat):0< cP n:=mP (V8 _) (V8 _)
private lemma c2 (n:Nat):0< cQ n:=mP (mP (V8 _) (V8 _)) (V8 _)
private lemma c3 (n:Nat):aa n*cQ n∣aa (n/6)*cP n:=by
 refine au (mP (an n) (c2 n)) (mP (an (n/6)) (c1 n)) λp hp=>?_
 unfold cP cQ;rw[aq (an n) (mP (mP (V8 _) (V8 _)) (V8 _)),aq (mP (V8 _) (V8 _)) (V8 _),aq (V8 _) (V8 _),aq (an (n/6)) (mP (V8 _) (V8 _)),aq (V8 _) (V8 _),aw hp,aw hp,Nat.factorization_factorial hp (ax p (n/2) n (a6 _ _)),Nat.factorization_factorial hp (ax p (n/3) n (a6 _ _)),Nat.factorization_factorial hp (ax p (n/5) n (a6 _ _)),Nat.factorization_factorial hp (ax p n n V2),Nat.factorization_factorial hp (ax p (n/30) n (a6 _ _))];have g:Nat.log p n<=Nat.log p (n/6)+((Ico 1 (n+2)).filter (λj=>Nat.log p (n/6)< j/\j<=Nat.log p n)).card:=by
  have:=Nat.log_mono_right (b:=p) (a6 n 6)
  have h:=Y9 (show Ioc (Nat.log p (n/6)) (Nat.log p n)⊆(Ico 1 (n+2)).filter (λj=>Nat.log p (n/6)< j/\j<=Nat.log p n) from
   λj hj=>by have hj':=Yw hj;have m:=ax p n n V2;exact Yv ⟨mem_Ico.mpr ⟨by omega,Z⟩,hj'.1,hj'.2⟩)
  rw[Nat.card_Ioc]at h;omega
 have c:∑j∈Ico 1 (n+2),((if Nat.log p (n/6)< j/\j<=Nat.log p n then 1 else 0)+((n/2)/p^j+(n/3)/p^j+(n/5)/p^j))<=∑j∈Ico 1 (n+2),(n/p^j+(n/30)/p^j):=a7 λj hj=>by
  have a:∀d,(n/d)/p^j=(n/p^j)/d:=λd=>by rw[V9,V7,<-V9]
  rw[a 2,a 3,a 5,a 30];set r:=n/p^j;split_ifs with hw
  ·have s:=(mem_Ico.mp hj).1;have f:n≠0:=by intro h0;subst h0;simp at hw;omega
   have e:p^j<=n:=Y5 (pR hp.pos hw.2) (Vc p f);have q:1<=r:=(Y2 (pP hp.pos)).mpr (by simpa using e);have k:r<=5:=by
    by_contra h6;have o:p^j*r<=n:=a5 n (p^j)
    have:=Yb hp.one_lt ((Y2 (V0:0< 6)).mpr (by nlinarith:p^j*6<=n));omega
   omega
  ·omega
 rw[Yl,Yl,Yl,Yl,sum_boole,Nat.cast_id]at c;omega
private lemma c4 (m d:Nat):∀u B,d*(m+u)<=B->d^u*(m+u) !<=B^u*m !
 | 0,_,_=>by simp
 | u+1,B,h=>by
  rw[<-Nat.add_assoc,Vn,pow_succ' d u,pow_succ' B u]
  calc d*d^u*((m+u+1)*(m+u) !)=(d*(m+u+1))*(d^u*(m+u) !):=V1
   _<=B*(B^u*m !):=mM h (c4 m d u B (Y5 (mL d Z) h))
   _= B*B^u*m !:=V1
private lemma c5 (m d:Nat):∀u A,A<=d*(m+1)->A^u*m !<=d^u*(m+u) !
 | 0,_,_=>by simp
 | u+1,A,h=>by
  rw[<-Nat.add_assoc,Vn,pow_succ' A u,pow_succ' d u]
  calc A*A^u*m ! = A*(A^u*m !):=V1
   _<=(d*(m+u+1))*(d^u*(m+u) !):=mM (Y5 h (mL d Z)) (c5 m d u A h)
   _= d*d^u*((m+u+1)*(m+u) !):=V1
private lemma c6 (a:Nat):∀k,k<=a->k !<=a^k
 | 0,_=>by simp
 | k+1,hk=>by rw[Vn,pow_succ'];exact mM hk (c6 a k Z)
private lemma c7:(2^14*3^9*5^5:Nat)*401^31<=2^40*400^31:=V0
private lemma c8 (n:Nat)(k:12000<=n):cP (n+30)*cQ n<=2^40*cQ (n+30)*cP n:=by
 unfold cP cQ;rw[(Z:(n+30)/2=n/2+15),(Z:(n+30)/3=n/3+10),(Z:(n+30)/5=n/5+6),(Z:(n+30)/30=n/30+1)];have g:(n+30) !<=(n+30)^30*n !:=by simpa using c4 n 1 30 (n+30) Z
 have h:30*(n/30+1) !<=(n+30)*(n/30) !:=by
  rw[Vn]
  calc 30*((n/30+1)*(n/30) !)=(30*(n/30+1))*(n/30) !:=V1
   _<=_:=mR _ Z
 have j:=c5 (n/2) 2 15 (n+1) Z;have f:=c5 (n/3) 3 10 (n+1) Z;have e:=c5 (n/5) 5 6 (n+1) Z;set C:=(2^14*3^9*5^5:Nat)
 have c:C*(n+30)^31<=2^40*(n+1)^31:=a4 (by
  calc C*(n+30)^31*400^31=C*(400*(n+30))^31:=by rw[V6,Vh,V7 ((n+30)^31)]
   _<=C*(401*(n+1))^31:=mL C (pL Z 31)
   _= (C*401^31)*(n+1)^31:=by rw[V6,<-Vh]
   _<=(2^40*400^31)*(n+1)^31:=mR _ c7
   _= 2^40*(n+1)^31*400^31:=by rw[Vh,V7 (400^31),<-Vh]) (pP (V0:0< 400) (n:=31))
 have d:30*C=2^15*3^10*5^6:=V0;set a:=n !*(n/30) !;set b:=(n/2) !*(n/3) !*(n/5) !;apply a3 _ (V0:0< 30*C)
 calc (30*C)*((n+30) !*(n/30+1) !*b)=C*((n+30) !*(30*(n/30+1) !))*b:=V1
  _<=C*((n+30)^30*n !*((n+30)*(n/30) !))*b:=mR b (mL C (mM g h))
  _= (C*(n+30)^31)*a*b:=by rw[pow_succ];dsimp only[a];generalize (n+30)^30=A;ring
  _<=(2^40*(n+1)^31)*a*b:=mR b (mR a c)
  _= 2^40*(((n+1)^15*(n/2) !)*((n+1)^10*(n/3) !)*((n+1)^6*(n/5) !))*a:=by rw[show (31:Nat)=15+10+6 by rfl,V5,V5];dsimp only[b];generalize (n+1)^15=A;generalize (n+1)^10=B;ring
  _<=2^40*((2^15*(n/2+15) !)*(3^10*(n/3+10) !)*(5^6*(n/5+6) !))*a:=mR a (mL _ (mM (mM j f) e))
  _= (30*C)*(2^40*((n/2+15) !*(n/3+10) !*(n/5+6) !)*a):=by rw[d];ring
private lemma c9 (b:Nat)(d:12000<=b):∀m,cP (b+30*m)*cQ b<=2^(40*m)*cQ (b+30*m)*cP b
 | 0=>by simp [V7]
 | m+1=>by
  have c:=c9 b d m;have a:=c8 (b+30*m) Z;rw[(V1:b+30*m+30=b+30*(m+1))]at a;apply a4 _ (c2 (b+30*m));apply a4 _ (c1 (b+30*m))
  calc cP (b+30*(m+1))*cQ b*cQ (b+30*m)*cP (b+30*m)=(cP (b+30*(m+1))*cQ (b+30*m))*(cP (b+30*m)*cQ b):=V1
   _<=(2^40*cQ (b+30*(m+1))*cP (b+30*m))*(2^(40*m)*cQ (b+30*m)*cP b):=mM a c
   _= 2^(40*(m+1))*cQ (b+30*(m+1))*cP b*cQ (b+30*m)*cP (b+30*m):=by rw[(V1:40*(m+1)=40+40*m),V5];ring
private lemma ca (b a:Nat)(e:b<=12030)(d:173000<=a):cP b<=2^a:=by
 unfold cP;have c:14*b+9*(b/30)<=a:=Z
 calc b !*(b/30) !<=(2^14)^b*(2^9)^(b/30):=mM (c6 (2^14) b Z) (c6 (2^9) (b/30) Z)
  _= 2^(14*b+9*(b/30)):=by rw[<-V4,<-V4,<-V5]
  _<=2^a:=V3 c
private lemma cb (n:Nat):cP n^3<=2^(520000+4*n)*cQ n^3:=by
 set a:Nat:=173000;by_cases g:n<=12030
 ·have c:a*3<=520000+4*n:=Z
  calc cP n^3<=(2^a)^3:=pL (ca n a g V2) 3
   _= 2^(a*3):=by rw[<-V4]
   _<=2^(520000+4*n)*cQ n^3:=Y5 (V3 c) (Vw _ (pP (c2 n)))
 ·set b:=12000+(n-12000) % 30;set m:=(n-12000)/30;have e:b+30*m=n:=by have:=Vo (n-12000) 30;omega
  have d:=c9 b Z m;rw[e]at d;have f:cP n<=2^(40*m+a)*cQ n:=
   calc _<=2^(40*m)*cQ n*cP b:=Y5 (Vw _ (c2 b)) d
    _<=2^(40*m)*cQ n*2^a:=mL _ (ca b a Z V2)
    _= 2^(40*m+a)*cQ n:=by rw[Nat.mul_right_comm,<-V5]
  have c:(40*m+a)*3<=520000+4*n:=Z
  calc cP n^3<=(2^(40*m+a)*cQ n)^3:=pL f 3
   _= 2^((40*m+a)*3)*cQ n^3:=by rw[mul_pow,<-V4]
   _<=2^(520000+4*n)*cQ n^3:=mR _ (V3 c)
private theorem cc (n:Nat):aa n^100<=2^(819000000+161*n):=by
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  by_cases h:n< 21000000
  ·have e:2*(n*100)<=819000000+161*n:=Z
   calc aa n^100<=(4^n)^100:=pL (c0 n) 100
    _= 2^(2*(n*100)):=by rw[(V0:(4:Nat)=2^2),<-V4,<-V4]
    _<=2^(819000000+161*n):=V3 e
  ·have c:=ih (n/6) (Nat.div_lt_self Z V0);have g:=Y4 (mP (an (n/6)) (c1 n)) (c3 n);apply bc (d:=3) V0;apply a4 _ (pP (pP (c2 n) (n:=3)) (n:=100));have b:(819000000+161*(n/6))*3+(520000+4*n)*100<=(819000000+161*n)*3:=Z;have f:∀a:Nat,(a^100)^3=(a^3)^100:=λa=>by rw[<-V4,<-V4,V7]
   calc (aa n^100)^3*(cQ n^3)^100=((aa n*cQ n)^3)^100:=by rw[f,<-mul_pow,<-mul_pow]
    _<=((aa (n/6)*cP n)^3)^100:=pL (pL g 3) 100
    _= (aa (n/6)^100)^3*(cP n^3)^100:=by rw[mul_pow,mul_pow,f]
    _<=(2^(819000000+161*(n/6)))^3*(2^(520000+4*n)*cQ n^3)^100:=mM (pL c 3) (pL (cb n) 100)
    _= 2^((819000000+161*(n/6))*3+(520000+4*n)*100)*(cQ n^3)^100:=by rw[mul_pow,<-V4,<-V4,<-mul_assoc,<-V5]
    _<=(2^(819000000+161*n))^3*(cQ n^3)^100:=by rw[<-V4 2 (819000000+161*n) 3];exact mR _ (V3 b)
private theorem cd {n:Nat}(b:2^40<=n):aa n^200<=2^(323*n):=by
 have:2*819000000<=2^40:=V0
 have a:(819000000+161*n)*2<=323*n:=Z
 calc aa n^200=(aa n^100)^2:=by rw[<-V4]
  _<=(2^(819000000+161*n))^2:=pL (cc n) 2
  _= 2^((819000000+161*n)*2):=by rw[<-V4]
  _<=2^(323*n):=V3 a
private def sS (z:Nat):F Nat:=(Icc 1 z).filter Squarefree
private def sE (z:Nat):F Nat:=(sS z).filter (λd=>Even d.primeFactors.card)
private def sO (z:Nat):F Nat:=(sS z).filter (λd=>Odd d.primeFactors.card)
private def sY (z d:Nat):Nat:=∑r∈(sS z).filter (d∣·),aa z / φ r
private def sW (z d:Nat):Nat:=d*sY z d
private def sG (z:Nat):Nat:=∑r∈sS z,aa z / φ r
private def sH (z:Nat):Nat:=∑n∈Icc 1 z,aa z/n
private def ce (n:Nat):Nat:=∏p∈n.primeFactors,p
private lemma cf {A H L:Nat}(a:0< L):L*((Ioc A (A+H)).filter (L∣·)).card<=H+L/\H<=L*((Ioc A (A+H)).filter (L∣·)).card+L:=by
 rw[b6 a (Ve A H)];have b:A/L<=(A+H)/L:=Yk (Ve A H)
 have:L*((A+H)/L-A/L)+L*(A/L)=L*((A+H)/L):=by rw[<-Nat.mul_add,Yi b]
 have:=Vo A L;have:=Vo (A+H) L
 have:=Vp A a;have:=Vp (A+H) a;omega
private lemma cg {z n:Nat}(a:1<=n)(b:n<=z):n∣aa z:=dvd_lcm (f:=id) (Y0 ⟨a,b⟩)
private lemma ch {z d:Nat}(a:d∈sS z):0< d:=by simp only[sS,Yr,mem_Icc]at a;omega
private lemma cj {z d:Nat}(a:d∈sS z):d<=z:=(Yy (Yu a).1).2
private lemma ck {z d:Nat}(a:d∈sS z):Squarefree d:=(Yu a).2
private lemma cm {z r:Nat}(a:r∈sS z) : φ r∣aa z:=cg (Nat.totient_pos.mpr (ch a)) (Y5 (Nat.totient_le r) (cj a))
private lemma cn {z:Nat}(a:1<=z):1∈sS z:=Yv ⟨Y0 ⟨V2,a⟩,squarefree_one⟩
private lemma cp (z:Nat):sW z 1=sG z:=by
 unfold sW sY sG;rw[one_mul];congr 1;ext r;simp only[Yr,one_dvd,and_true]
private lemma cq {z:Nat}(a:1<=z):0< sG z:=by
 have h:=single_le_sum (f:=λr=>aa z / φ r) (λ_ _=>Vr _) (cn a);simp only[Nat.totient_one,Vi]at h;exact lt_of_lt_of_le (an z) h
private lemma cr (z:Nat):Disjoint (sE z) (sO z):=disjoint_left.mpr λ_ h1 h2=>Nat.not_even_iff_odd.mpr (Yu h2).2 (Yu h1).2
private lemma cs (z:Nat):sE z ∪ sO z=sS z:=by
 ext d;simp only[sE,sO,mem_union,Yr]
 exact ⟨λh=>h.elim And.left And.left,λh=>(Nat.even_or_odd d.primeFactors.card).elim (λe=>Or.inl ⟨h,e⟩) (λo=>Or.inr ⟨h,o⟩)⟩
private lemma ct {z r d:Nat}(a:r∈sS z)(b:d∣r):d∈sS z:=Yv ⟨Y0 ⟨Yh b (ch a),Y5 (Y4 (ch a) b) (cj a)⟩,(ck a).squarefree_of_dvd b⟩
private lemma cu {r d:Nat}(b:Squarefree r)(a:d∣r):Nat.Coprime d (r/d):=Nat.coprime_of_dvd λp hp hpd hpq=>hp.not_isUnit (b p (by have:=Nat.mul_dvd_mul hpd hpq;rwa[Y1 a]at this))
private lemma cv {a p:Nat}(d:a≠0)(c:p.Prime)(b:¬p∣a):(a*p).primeFactors=insert p a.primeFactors/\p ∉ a.primeFactors:=⟨by rw[Nat.primeFactors_mul d c.ne_zero,c.primeFactors,union_singleton],λhm=>b (Nat.dvd_of_mem_primeFactors hm)⟩
private lemma cw {z g r:Nat}(v:r∈sS z)(s:g∣r)(D:g≠r):((sE z).filter (λd=>g∣d/\d∣r)).card=((sO z).filter (λd=>g∣d/\d∣r)).card:=by
 have q:=ck v;have E:1< r/g:=by
  have j:=Y1 s;have G:=ch v
  by_contra hle;rcases Vq (r/g) with h0 | h1
  ·rw[h0,mul_zero]at j;omega
  ·rw[(Z:r/g=1),mul_one]at j;exact D j
 set p:=(r/g).minFac;have e:=Nat.minFac_prime (Z:r/g≠1);have w:=Vl (r/g);have B:=Y7 w (Yf s);have A:¬p∣g:=λhpg=>e.not_isUnit (q p (by have:=Nat.mul_dvd_mul hpg w;rwa[Y1 s]at this))
 let f:Nat->Nat:=λd=>if p∣d then d/p else d*p
 have t:∀d∈sS z,g∣d->d∣r->f d∈sS z/\g∣f d/\f d∣r/\f (f d)=d/\(Even d.primeFactors.card<->Odd (f d).primeFactors.card):=λd hd hgd hdr=>by
  have n:=ch hd;by_cases a:p∣d
  ·have b:f d=d/p:=if_pos a;have C:=Yh (Yf a) n;have m:¬p∣d/p:=λh2=>e.not_isUnit (q p (Y7 (by have:=Nat.mul_dvd_mul_left p h2;rwa[Y1 a]at this) hdr))
   have y:g∣d/p:=by
    rcases (e.coprime_iff_not_dvd.mpr A).symm.mul_dvd_of_dvd_of_dvd hgd a with ⟨k,hk⟩
    exact ⟨k,Yg e.pos (by rw[Y1 a];linarith)⟩
   have u:f (d/p)=d:=by simp only[f,if_neg m];rw[V7,Y1 a]
   have c:=cv (Y3 C) e m;rw[show d/p*p=d by rw[V7,Y1 a]]at c;refine ⟨b ▸ ct v (Y7 (Yf a) hdr),b ▸ y,b ▸ Y7 (Yf a) hdr,b ▸ u,?_⟩;rw[b,c.1,card_insert_of_notMem c.2,Nat.even_add_one,Nat.not_even_iff_odd]
  ·have b:f d=d*p:=if_neg a;have o:d*p∣r:=(e.coprime_iff_not_dvd.mpr a).symm.mul_dvd_of_dvd_of_dvd hdr B;have u:f (d*p)=d:=by simp only[f,if_pos (dvd_mul_left p d)];exact Nat.mul_div_cancel d e.pos
   have c:=cv (Y3 n) e a;refine ⟨b ▸ ct v o,b ▸ dvd_mul_of_dvd_left hgd p,b ▸ o,b ▸ u,?_⟩;rw[b,c.1,card_insert_of_notMem c.2,Nat.odd_add_one,Nat.not_odd_iff_even]
 refine card_bij (λd _=>f d) (λd hd=>?_) (λd1 h1 d2 h2 heq=>?_) (λd' hd'=>?_)
 ·simp only[sE,sO,Yr]at hd ⊢;have h:=t d hd.1.1 hd.2.1 hd.2.2;exact ⟨⟨h.1,h.2.2.2.2.mp hd.1.2⟩,h.2.1,h.2.2.1⟩
 ·simp only[sE,Yr]at h1 h2;rw[<-(t d1 h1.1.1 h1.2.1 h1.2.2).2.2.2.1,<-(t d2 h2.1.1 h2.2.1 h2.2.2).2.2.2.1,heq]
 ·simp only[sO,Yr]at hd';have h:=t d' hd'.1.1 hd'.2.1 hd'.2.2;refine ⟨f d',?_,h.2.2.2.1⟩;simp only[sE,Yr];have x:=t (f d') h.1 h.2.1 h.2.2.1;rw[h.2.2.2.1]at x;exact ⟨⟨h.1,x.2.2.2.2.mpr hd'.1.2⟩,h.2.1,h.2.2.1⟩
private def cx (U:F Nat)(z g:Nat):Nat:=∑d∈U.filter (g∣·),sY z d
private lemma cy (z g:Nat)(m:g∈sS z):(Even g.primeFactors.card->cx (sE z) z g=cx (sO z) z g+aa z / φ g)/\(Odd g.primeFactors.card->cx (sO z) z g=cx (sE z) z g+aa z / φ g):=by
 have a:∀U:F Nat,cx U z g=∑r∈(sS z).filter (g∣·),(U.filter (λd=>g∣d/\d∣r)).card*(aa z / φ r):=λU=>by
  unfold cx sY
  trans ∑d∈U.filter (g∣·),∑r∈(sS z).filter (g∣·),if d∣r then aa z / φ r else 0
  ·refine Yo λd hd=>?_;rw[Yr]at hd;rw[<-sum_filter];congr 1
   ext r;simp only[Yr];exact ⟨λ⟨hr,hdr⟩=>⟨⟨hr,Y7 hd.2 hdr⟩,hdr⟩,λ⟨⟨hr,_⟩,hdr⟩=>⟨hr,hdr⟩⟩
  ·rw[sum_comm];refine Yo λr _=>?_;rw[<-sum_filter,sum_const,Vz];congr 2;ext d;simp only[Yr];tauto
 have f:=a (sE z);have j:=a (sO z);have k:g∈(sS z).filter (g∣·):=Yv ⟨m,dvd_refl g⟩
 have c:∑r∈((sS z).filter (g∣·)).erase g,((sE z).filter (λd=>g∣d/\d∣r)).card*(aa z / φ r)=∑r∈((sS z).filter (g∣·)).erase g,((sO z).filter (λd=>g∣d/\d∣r)).card*(aa z / φ r):=
  Yo λr hr=>by rw[mem_erase,Yr]at hr;rw[cw hr.2.1 hr.2.2 (Ne.symm hr.1)]
 have b:∀(P:Nat->Prop) [DecidablePred P],(((sS z).filter P).filter (λd=>g∣d/\d∣g)).card=if P g then 1 else 0:=λP _=>by
  by_cases e:P g
  ·rw[if_pos e,show ((sS z).filter P).filter (λd=>g∣d/\d∣g)={g} by ext d;simp only[Yr,mem_singleton];exact ⟨λ⟨_,h1,h2⟩=>Nat.dvd_antisymm h2 h1,λh=>by subst h;exact ⟨⟨m,e⟩,dvd_refl _,dvd_refl _⟩⟩,card_singleton]
  ·rw[if_neg e,show ((sS z).filter P).filter (λd=>g∣d/\d∣g)=∅ by ext d;simp only[Yr,notMem_empty,iff_false];rintro ⟨⟨_,hPd⟩,h1,h2⟩;exact e (Nat.dvd_antisymm h2 h1 ▸ hPd),card_empty]
 rw[<-add_sum_erase _ _ k]at f j;rw[show ((sE z).filter (λd=>g∣d/\d∣g)).card=if Even g.primeFactors.card then 1 else 0 from b _]at f;rw[show ((sO z).filter (λd=>g∣d/\d∣g)).card=if Odd g.primeFactors.card then 1 else 0 from b _]at j;refine ⟨λhev=>?_,λhodd=>?_⟩
 ·rw[if_pos hev,one_mul]at f;rw[if_neg (Nat.not_odd_iff_even.mpr hev),zero_mul,zero_add]at j;rw[f,j,c,add_comm]
 ·rw[if_neg (Nat.not_even_iff_odd.mpr hodd),zero_mul,zero_add]at f;rw[if_pos hodd,one_mul]at j;rw[f,j,c,add_comm]
private lemma cz (U V:F Nat)(z:Nat)(e:U⊆sS z):∑d1∈U,∑d2∈V,Nat.gcd d1 d2*sY z d1*sY z d2=∑g∈sS z,φ g*cx U z g*cx V z g:=by
 have c:∀d1∈U,∀d2∈V,Nat.gcd d1 d2=∑g∈(sS z).filter (λg=>g∣d1/\g∣d2),φ g:=λd1 hd1 d2 _=>by
  rw[<-Nat.sum_totient (Nat.gcd d1 d2)];congr 1;ext g;simp only[Yp,Yr]
  exact ⟨λ⟨hg,_⟩=>⟨ct (e hd1) (Y7 hg (Vf _ _)),Y7 hg (Vf _ _),Y7 hg (Vg _ _)⟩,
   λ⟨_,a,b⟩=>⟨Nat.dvd_gcd a b,Y3 (Nat.gcd_pos_of_pos_left d2 (ch (e hd1)))⟩⟩
 calc _= ∑d1∈U,∑d2∈V,∑g∈sS z,if g∣d1/\g∣d2 then φ g*sY z d1*sY z d2 else 0:=
       Yo λd1 hd1=>Yo λd2 hd2=>by rw[c d1 hd1 d2 hd2,sum_mul,sum_mul,<-sum_filter]
  _= ∑d1∈U,∑g∈sS z,∑d2∈V,if g∣d1/\g∣d2 then φ g*sY z d1*sY z d2 else 0:=Yo λ_ _=>sum_comm
  _= ∑g∈sS z,∑d1∈U,∑d2∈V,if g∣d1/\g∣d2 then φ g*sY z d1*sY z d2 else 0:=sum_comm
  _= ∑g∈sS z,φ g*cx U z g*cx V z g:=Yo λg _=>by
    unfold cx;symm
    calc φ g*(∑d∈U.filter (g∣·),sY z d)*(∑d∈V.filter (g∣·),sY z d)=(∑d1∈U.filter (g∣·),φ g*sY z d1)*(∑d2∈V.filter (g∣·),sY z d2):=by conv_lhs=>arg 1;rw[Ym]
     _= ∑d1∈U.filter (g∣·),∑d2∈V.filter (g∣·),φ g*sY z d1*sY z d2:=by rw[sum_mul];exact Yo λ_ _=>mul_sum _ _ _
     _= ∑d1∈U,if g∣d1 then ∑d2∈V.filter (g∣·),φ g*sY z d1*sY z d2 else 0:=sum_filter _ _
     _= ∑d1∈U,∑d2∈V,if g∣d1/\g∣d2 then φ g*sY z d1*sY z d2 else 0:=Yo λd1 _=>by
      by_cases a:g∣d1
      ·rw[if_pos a,sum_filter];exact Yo λd2 _=>by by_cases b:g∣d2 <;> simp [a,b]
      ·rw[if_neg a];exact (sum_eq_zero λ_ _=>if_neg λh=>a h.1).symm
private lemma d0 (z:Nat):(∑d1∈sE z,∑d2∈sE z,Nat.gcd d1 d2*sY z d1*sY z d2)+(∑d1∈sO z,∑d2∈sO z,Nat.gcd d1 d2*sY z d1*sY z d2)=aa z*sG z+2*(∑d1∈sE z,∑d2∈sO z,Nat.gcd d1 d2*sY z d1*sY z d2):=by
 rw[cz (sE z) (sE z) z (Ya _ _),cz (sO z) (sO z) z (Ya _ _),cz (sE z) (sO z) z (Ya _ _),<-Yl,Ym];unfold sG;rw[Ym,<-Yl];refine Yo λg hg=>?_
 have c:=cy z g hg;have d:=Y1 (cm hg);set a:=cx (sE z) z g;set b:=cx (sO z) z g;have e:a^2+b^2=(aa z / φ g)^2+2*a*b:=by rcases Nat.even_or_odd g.primeFactors.card with he | ho <;> [rw[c.1 he];rw[c.2 ho]] <;> ring
 calc φ g*a*a+φ g*b*b=φ g*(a^2+b^2):=V1
  _= (φ g*(aa z / φ g))*(aa z / φ g)+2*(φ g*a*b):=by rw[e];ring
  _= aa z*(aa z / φ g)+2*(φ g*a*b):=by rw[d]
private lemma d3 {z d:Nat}(A:d∈sS z):sW z d<=sG z:=by
 have v:=ck A;have a:=ch A;have j:∑t∈d.divisors,(d/t).totient=d:=by
  trans ∑u∈d.divisors,φ u
  ·refine sum_bij (λt _=>d/t) (λt g=>by rw[Yp]at g ⊢;exact ⟨Yf g.1,g.2⟩)
    (λt1 ht1 t2 ht2 heq=>by
     rw[Yp]at ht1 ht2;have e:=Y1 ht1.1;rw[heq]at e
     exact Nat.eq_of_mul_eq_mul_right (Yh (Yf ht2.1) a) (e.trans (Y1 ht2.1).symm))
    (λu hu=>by rw[Yp]at hu;exact ⟨d/u,Yp.mpr ⟨Yf hu.1,hu.2⟩,Nat.div_div_self hu.1 (Y3 a)⟩)
    (λ_ _=>rfl)
  ·exact Nat.sum_totient d
 have k:∀r∈(sS z).filter (d∣·),d*(aa z / φ r)=∑t∈d.divisors,aa z/(t*(r/d)).totient:=λr hr=>by
  obtain ⟨hrm,hdr⟩:=Yu hr;have h:=cu (ck hrm) hdr
  conv_lhs=>arg 1;rw[<-j]
  rw[sum_mul];refine Yo λt g=>?_;have b:=(Yp.mp g).1
  have p:=Nat.Coprime.mul_left (cu v b) (h.coprime_dvd_left (Yf b)).symm;have s:t*(r/d)*(d/t)=r:=by
   calc _= (t*(d/t))*(r/d):=V1
    _= d*(r/d):=by rw[Y1 b]
    _= r:=Y1 hdr
  have n : φ r=(t*(r/d)).totient*(d/t).totient:=by rw[<-Nat.totient_mul p,s]
  have o:=Nat.totient_pos.mpr (mP (Yh b a) (Yh (Yf hdr) (ch hrm)));have q:aa z=(t*(r/d)).totient*((d/t).totient*(aa z / φ r)):=by rw[<-mul_assoc,<-n,Y1 (cm hrm)]
  conv_rhs=>rw[q];rw[Vm _ o]
 unfold sW sY sG;rw[Ym,Yo k,<-sum_product'];let P:=((sS z).filter (d∣·)) ×ˢ d.divisors
 have c:∀r t,r∈sS z->d∣r->t∣d->Nat.gcd (t*(r/d)) d=t:=λr t hr hdr b=>by
  conv_lhs=>arg 2;rw[(Y1 b).symm]
  rw[Nat.gcd_mul_left,((cu (ck hr) hdr).coprime_dvd_left (Yf b)).symm.gcd_eq_one,mul_one]
 have w:Set.InjOn (λx:Nat × Nat=>x.2*(x.1/d)) P:=λ⟨r1,t1⟩ e ⟨r2,t2⟩ h2 heq=>by
  simp only[P,mem_coe,mem_product,Yr,Yp]at e h2;dsimp only at heq;have g:t1=t2:=by rw[<-c r1 t1 e.1.1 e.1.2 e.2.1,heq,c r2 t2 h2.1.1 h2.1.2 h2.2.1]
  subst g;have B:=Yg (Yh e.2.1 a) heq;exact Prod.ext (by rw[<-Y1 e.1.2,B,Y1 h2.1.2]) rfl
 have m:P.image (λx:Nat × Nat=>x.2*(x.1/d))⊆sS z:=λx hx=>by
  obtain ⟨⟨r,t⟩,hrt,rfl⟩:=mem_image.mp hx;simp only[P,mem_product,Yr,Yp]at hrt;exact ct hrt.1.1 (by have:=Nat.mul_dvd_mul_right hrt.2.1 (r/d);rwa[Y1 hrt.1.2]at this)
 rw[<-sum_image (f:=λy:Nat=>aa z / φ y) w];exact Y8 m
private lemma d4 {z:Nat} : ∑d∈sS z,sW z d<=z*sG z:=
 calc _<=∑_d∈sS z,sG z:=a7 λ_ hd=>d3 hd
  _= (sS z).card*sG z:=by rw[sum_const,Vz]
  _<=z*sG z:=mR _ (Y5 (Y9 (Ya _ _)) (by rw[Nat.card_Icc];omega))
private lemma d5 (a b:Nat):2*a*b<=a^2+b^2:=by
 rcases le_total a b with h | h <;> (obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h;nlinarith)
private lemma d6 (I U V:F Nat)(z:Nat):∑n∈I,(∑d1∈U.filter (·∣n),sW z d1)*(∑d2∈V.filter (·∣n),sW z d2)=∑d1∈U,∑d2∈V,sW z d1*sW z d2*(I.filter (Nat.lcm d1 d2∣·)).card:=by
 trans ∑n∈I,∑d1∈U,∑d2∈V,if Nat.lcm d1 d2∣n then sW z d1*sW z d2 else 0
 ·refine Yo λn _=>?_;rw[sum_mul]
  trans ∑d1∈U,if d1∣n then ∑d2∈V,if d2∣n then sW z d1*sW z d2 else 0 else 0
  ·rw[<-sum_filter];exact Yo λ_ _=>by rw[Ym,<-sum_filter]
  ·refine Yo λd1 _=>?_
   by_cases a:d1∣n
   ·rw[if_pos a];exact Yo λd2 _=>by
     by_cases b:d2∣n
     ·rw[if_pos b,if_pos (Nat.lcm_dvd a b)]
     ·rw[if_neg b,if_neg λhl=>b (Y7 (Nat.dvd_lcm_right d1 d2) hl)]
   ·rw[if_neg a];exact (sum_eq_zero λ_ _=>if_neg λhl=>a (Y7 (Nat.dvd_lcm_left _ _) hl)).symm
 ·rw[sum_comm];exact Yo λd1 _=>by rw[sum_comm];exact Yo λd2 _=>by rw[<-sum_filter,sum_const,Vz,mul_comm]
private theorem d7 {A H z:Nat}(y:1<=z)(L:z<=A):sG z*primeCount A (A+H)<=aa z*H+sG z*z^2:=by
 let I:=Ioc A (A+H);set E:=sE z;set O:=sO z;let P:Nat->Nat:=λn=>∑d∈E.filter (·∣n),sW z d
 let N:Nat->Nat:=λn=>∑d∈O.filter (·∣n),sW z d
 let C:F Nat->F Nat->Nat:=λU V=>∑d1∈U,∑d2∈V,sW z d1*sW z d2*(I.filter (Nat.lcm d1 d2∣·)).card
 let T:F Nat->F Nat->Nat:=λU V=>∑d1∈U,∑d2∈V,Nat.gcd d1 d2*sY z d1*sY z d2
 have k:∀n∈I,(if n∈primesIn A (A+H) then sG z^2 else 0)+2*P n*N n<=P n^2+N n^2:=λn _=>by
  by_cases p:n∈primesIn A (A+H)
  ·rw[if_pos p];have q:=(Yu p).2;have G:z< n:=by have:=Yw (Yu p).1;omega
   have J:P n=sG z:=by
    have x:E.filter (·∣n)={1}:=by
     ext d;simp only[E,sE,Yr,mem_singleton]
     exact ⟨λ⟨⟨hd,_⟩,hdn⟩=>(Nat.dvd_prime q).mp hdn |>.elim id (λh=>by have:=cj hd;omega),
      λh=>h ▸ ⟨⟨cn y,by simp [Nat.primeFactors_one]⟩,one_dvd n⟩⟩
    simp only[P,x,sum_singleton,cp]
   have K:N n=0:=by
    have x:O.filter (·∣n)=∅:=by
     ext d;simp only[O,sO,Yr,notMem_empty,iff_false];rintro ⟨⟨hd,hodd⟩,hdn⟩
     rcases (Nat.dvd_prime q).mp hdn with rfl | rfl
     ·simp [Nat.primeFactors_one]at hodd
     ·have:=cj hd;omega
    simp only[N,x,sum_empty]
   rw[J,K];ring_nf;exact V2
  ·rw[if_neg p,zero_add];exact d5 (P n) (N n)
 have f:=a7 k;rw[Yl,Yl]at f;have D:∑n∈I,(if n∈primesIn A (A+H) then sG z^2 else 0)=sG z^2*primeCount A (A+H):=by rw[<-sum_filter,sum_const,Vz,mul_comm];congr 2;ext n;simp only[I,primesIn,Yr];tauto
 have t:∑n∈I,P n^2=C E E:=by rw[Yo λ_ _=>sq _];exact d6 I E E z
 have s:∑n∈I,N n^2=C O O:=by rw[Yo λ_ _=>sq _];exact d6 I O O z
 have w:∑n∈I,2*P n*N n=2*C E O:=by dsimp only[C];rw[<-d6 I E O z,Ym];exact Yo λ_ _=>V1
 rw[D,t,s,w]at f;have r:∀U V,U⊆sS z->V⊆sS z->C U V<=H*T U V+(∑d∈U,sW z d)*(∑d∈V,sW z d):=λU V u hV=>by
  dsimp only[C,T];rw[Ym,sum_mul,<-Yl];refine a7 λd1 hd1=>?_;rw[Ym,Ym,<-Yl];refine a7 λd2 hd2=>?_
  have m:=(cf (A:=A) (H:=H) (Nat.lcm_pos (ch (u hd1)) (ch (hV hd2)))).1;have j:=Nat.gcd_mul_lcm d1 d2;set g:=Nat.gcd d1 d2;set l:=Nat.lcm d1 d2;set a:=g*sY z d1*sY z d2
  calc sW z d1*sW z d2*(I.filter (l∣·)).card=a*(l*(I.filter (l∣·)).card):=by
        unfold sW;rw[(V1:d1*sY z d1*(d2*sY z d2)=(d1*d2)*sY z d1*sY z d2),<-j];dsimp only[a];ring
   _<=a*(H+l):=mL _ m
   _= H*a+sW z d1*sW z d2:=by
      unfold sW;rw[show a*(H+l)=H*a+(g*l)*sY z d1*sY z d2 by dsimp only[a];ring,j];ring
 have B:H*T E O<=C E O+(∑d∈E,sW z d)*(∑d∈O,sW z d):=by
  dsimp only[C,T];rw[Ym,sum_mul,<-Yl];refine a7 λd1 hd1=>?_;rw[Ym,Ym,<-Yl];refine a7 λd2 hd2=>?_
  have m:=(cf (A:=A) (H:=H) (Nat.lcm_pos (ch (Ya _ _ hd1)) (ch (Ya _ _ hd2)))).2;have j:=Nat.gcd_mul_lcm d1 d2;set g:=Nat.gcd d1 d2;set l:=Nat.lcm d1 d2;set a:=g*sY z d1*sY z d2
  calc H*a=a*H:=V1
   _<=a*(l*(I.filter (l∣·)).card+l):=mL _ m
   _= sW z d1*sW z d2*(I.filter (l∣·)).card+sW z d1*sW z d2:=by
      unfold sW;rw[show a*(l*(I.filter (l∣·)).card+l)=(g*l)*sY z d1*sY z d2*(I.filter (l∣·)).card+(g*l)*sY z d1*sY z d2 by dsimp only[a];ring,j];ring
 set e:=∑d∈E,sW z d;set c:=∑d∈O,sW z d;have u:e+c=∑d∈sS z,sW z d:=by rw[<-sum_union (cr z),cs z]
 have o:sG z^2*primeCount A (A+H)<=aa z*sG z*H+(e+c)^2:=Nat.le_of_add_le_add_right (b:=2*(H*T E O)) (by
  calc sG z^2*primeCount A (A+H)+2*(H*T E O)<=sG z^2*primeCount A (A+H)+2*(C E O+e*c):=aL (mL 2 B) _
   _= (sG z^2*primeCount A (A+H)+2*C E O)+2*(e*c):=V1
   _<=C E E+C O O+2*(e*c):=aR f _
   _<=(H*T E E+e*e)+(H*T O O+c*c)+2*(e*c):=aR (aA (r E E (Ya _ _) (Ya _ _)) (r O O (Ya _ _) (Ya _ _))) _
   _= H*(T E E+T O O)+(e+c)^2:=V1
   _= aa z*sG z*H+(e+c)^2+2*(H*T E O):=by rw[d0 z];ring)
 have v:(e+c)^2<=sG z^2*z^2:=by
  rw[u]
  calc (∑d∈sS z,sW z d)^2<=(z*sG z)^2:=pL d4 2
   _= _:=V1
 exact a3 (by
  calc sG z*(sG z*primeCount A (A+H))=sG z^2*primeCount A (A+H):=V1
   _<=aa z*sG z*H+sG z^2*z^2:=Y5 o (aL v _)
   _= sG z*(aa z*H+sG z*z^2):=V1) (cq y)
private lemma d8 (n:Nat):0< ce n:=Finset.prod_pos λ_ hp=>(Nat.prime_of_mem_primeFactors hp).pos
private lemma d9 (n:Nat):Squarefree (ce n):=by
 unfold ce;rw[Nat.squarefree_iff_prime_squarefree];intro p hp hpp;by_cases b:p∈n.primeFactors
 ·have a:=mul_prod_erase n.primeFactors id b;simp only[id]at a;rw[<-a]at hpp;rcases (hp.prime.dvd_finsetProd_iff id).mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp hpp) with ⟨q,hq,hpq⟩;rw[mem_erase]at hq;rcases (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq.2)).mp hpq with h1 | h2
  ·exact hp.ne_one h1
  ·exact hq.1 h2.symm
 ·rcases (hp.prime.dvd_finsetProd_iff id).mp (Y7 (dvd_mul_left p p) hpp) with ⟨q,hq,hpq⟩
  rcases (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hpq with h1 | h2
  ·exact hp.ne_one h1
  ·exact b (h2 ▸ hq)
private lemma da {n:Nat}(b:0< n):ce n=1<->n=1:=
 ⟨λh=>by by_contra hne;have a:=Nat.minFac_prime hne;exact a.ne_one (Nat.eq_one_of_dvd_one (h ▸ dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨a,Vl n,Y3 b⟩))),
  λh=>by subst h;simp [ce,Nat.primeFactors_one]⟩
private lemma db {p k m:Nat}(b:p.Prime)(d:1<=k)(c:0< m)(a:¬p∣m):ce (p^k*m)=p*ce m:=by
 unfold ce;rw[Nat.primeFactors_mul (Y3 (pP b.pos)) (Y3 c),Nat.primeFactors_pow p Z,b.primeFactors,singleton_union,prod_insert λh=>a (Nat.dvd_of_mem_primeFactors h)]
private lemma dc (p K:Nat)(a:1<=p):(p-1)*(∑j∈range K,p^j)+1=p^K:=by
 induction K with | zero=>simp | succ k ih =>
  rw[sum_range_succ,mul_add,add_assoc,add_comm ((p-1)*p^k),<-add_assoc,ih]
  calc p^k+(p-1)*p^k=(p-1+1)*p^k:=V1
   _= p*p^k:=by rw[Yi a]
   _= p^(k+1):=by rw[Va,mul_comm]
private lemma dd:∀r:Nat,Squarefree r->∀m:Nat,∀A:F Nat,(∀n∈A,0< n/\ce n=r/\n∣m) -> φ r*(∑n∈A,m/n)<=m:=by
 intro r;induction r using Nat.strong_induction_on with
 | h r ih =>
  intro hrsf m A hA;by_cases D:A=∅;· subst D;simp
  have w:=nonempty_iff_ne_empty.mpr D;by_cases E:r=1
  ·subst E;simpa using Y8 (f:=λn=>m/n) (show A⊆{1} from λn hn=>mem_singleton.mpr ((da (hA n hn).1).mp (hA n hn).2.1))
  ·have y:0< r:=by rcases w with ⟨n0,hn0⟩;rw[<-(hA n0 hn0).2.1];exact d8 n0
   set p:=r.minFac;have d:=Nat.minFac_prime E;have q:=Vl r;set r':=r/p;have s:p*r'=r:=Y1 q;have H : φ r=(p-1)*φ r':=by rw[<-s,Nat.totient_mul (cu hrsf q),Nat.totient_prime d]
   set K:=A.sup (λn=>n.factorization p);obtain ⟨n0,hn0A,hKeq⟩:=exists_mem_eq_sup A w (λn=>n.factorization p);have G:p^K∣m:=by rw[show K=n0.factorization p from hKeq];exact Y7 (Vj n0 p) (hA n0 hn0A).2.2
   set Q:=m/p^K;have u:=Y1 G;have C:∑n∈A,m/n=∑k∈Icc 1 K,∑n∈A.filter (λn=>n.factorization p=k),m/n:=by
    rw[<-sum_fiberwise_of_maps_to (g:=λn=>n.factorization p) (t:=Icc 1 K)];intro n hn;refine Y0 ⟨?_,le_sup (f:=λx=>x.factorization p) hn⟩;have o:ce n∣n:=Vk n;have P:=Y7 q ((hA n hn).2.1 ▸ o);exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw[Nat.support_factorization];exact Nat.mem_primeFactors.mpr ⟨d,P,Y3 (hA n hn).1⟩))
   have z:∀k∈Icc 1 K,φ r'*(∑n∈A.filter (λn=>n.factorization p=k),m/n)<=p^(K-k)*Q:=λk hk=>by
    have hk':=Yy hk;let M:=(A.filter (λn=>n.factorization p=k)).image (· / p^k)
    have B:=Y7 (Nat.pow_dvd_pow p hk'.2) G;have O:m/p^k=p^(K-k)*Q:=by
     have R:m=p^k*(p^(K-k)*Q):=by rw[<-mul_assoc,<-V5,Yj hk'.2];exact u.symm
     conv_lhs=>rw[R]
     exact Vm _ (pP d.pos)
    have L:Set.InjOn (· / p^k) (A.filter (λn=>n.factorization p=k)):=λa ha b hb heq=>by
     simp only[mem_coe,Yr]at ha hb;dsimp only at heq;have ha':=Y1 (ha.2 ▸ Vj a p);have hb':=Y1 (hb.2 ▸ Vj b p);rw[<-ha',<-hb',heq]
    have N:∑n∈A.filter (λn=>n.factorization p=k),m/n=∑n'∈M,(m/p^k)/n':=by
     rw[sum_image L];exact Yo λn hn=>by rw[V9,Y1 ((Yu hn).2 ▸ Vj n p)]
    rw[N,<-O];refine ih r' (Nat.div_lt_self y d.one_lt) (hrsf.squarefree_of_dvd (Yf q)) (m/p^k) M λn' hn'=>?_
    obtain ⟨n,hn,rfl⟩:=mem_image.mp hn';have hn'':=Yu hn;have v:p^k∣n:=hn''.2 ▸ Vj n p;have e:=Yh (Yf v) (hA n hn''.1).1;have hpnn':¬p∣n/p^k:=λhpd=>by
     have J:p^(k+1)∣n:=by have:=Nat.mul_dvd_mul_left (p^k) hpd;rwa[Y1 v,<-Va]at this
     have S:=(d.pow_dvd_iff_le_factorization (Y3 (hA n hn''.1).1)).mp J;rw[hn''.2]at S;omega
    have hradn':ce (n/p^k)=r':=Yg d.pos
     ((by rw[<-db d hk'.1 e hpnn',Y1 v,(hA n hn''.1).2.1]:p*ce (n/p^k)=r).trans s.symm)
    rcases (hA n hn''.1).2.2 with ⟨c,hc⟩
    exact ⟨e,hradn',⟨c,Yg (pP d.pos) (by rw[Y1 B,<-mul_assoc,Y1 v,hc])⟩⟩
   have I:∑k∈Icc 1 K,p^(K-k)=∑j∈range K,p^j:=
    sum_bij (λk _=>K-k) (λk hk=>mem_range.mpr (by have:=Yy hk;omega))
     (λ_ ha _ hb heq=>by have:=Yy ha;have:=Yy hb;omega)
     (λj hj=>⟨K-j,Y0 ⟨by have:=mem_range.mp hj;omega,Z⟩,by have:=mem_range.mp hj;omega⟩) (λ_ _=>rfl)
   calc φ r*(∑n∈A,m/n)=(p-1)*(∑k∈Icc 1 K,φ r'*(∑n∈A.filter (λn=>n.factorization p=k),m/n)):=by rw[H,C,mul_assoc,Ym]
    _<=(p-1)*(∑k∈Icc 1 K,p^(K-k)*Q):=mL _ (a7 z)
    _= ((p-1)*(∑j∈range K,p^j))*Q:=by rw[<-sum_mul,I,mul_assoc]
    _<=p^K*Q:=mR _ (by have:=dc p K (Y6 d.one_lt);omega)
    _= m:=u
private lemma de (z:Nat):sH z<=sG z:=by
 unfold sH sG;rw[<-sum_fiberwise_of_maps_to (g:=ce) (t:=sS z) λn hn=>by have:=Yy hn;exact Yv ⟨Y0 ⟨d8 n,Y5 (Y4 Z (Vk n)) this.2⟩,d9 n⟩];refine a7 λr hr=>a3 ?_ (Nat.totient_pos.mpr (ch hr))
 rw[Y1 (cm hr)];exact dd r (ck hr) (aa z) _ λn hn=>by
  have ⟨h1,h2⟩:=Yu hn;have h1':=Yy h1;exact ⟨by omega,h2,cg h1'.1 h1'.2⟩
private def df (K a:Nat):Nat->Nat | 0=>0 | n+1=>df K a n+K/(a+n+1)
private lemma dg (K a n m:Nat)(b:∀u∈Ioc a (a+n),u∣m):df K a n*m<=K*(∑u∈Ioc a (a+n),m/u):=by
 induction n with | zero=>simp [df] | succ k ih =>
  have d:Ioc a (a+(k+1))=insert (a+k+1) (Ioc a (a+k)):=by ext x;simp only[Yt,mem_insert];omega
  rw[df,add_mul,d,sum_insert (by simp only[Yt];omega),mul_add];have c:=b (a+k+1) (by rw[d];exact mem_insert_self _ _);have e:(K/(a+k+1))*m<=K*(m/(a+k+1)):=
   calc _= ((a+k+1)*(K/(a+k+1)))*(m/(a+k+1)):=by
         conv_lhs=>rw[<-Y1 c]
         ring
    _<=K*(m/(a+k+1)):=mR _ (a5 K _)
  have:=ih λu c=>b u (by rw[d];exact mem_insert_of_mem c);omega
private lemma dh (a r s m:Nat)(b:∀u∈Ioc a (a+r),u*s∣m):∑u∈Ioc a (a+r),m/u<=∑n∈Ioc (a*s) ((a+r)*s),m/n:=by
 induction r with | zero=>simp | succ k ih =>
  have e:Ioc a (a+(k+1))=insert (a+k+1) (Ioc a (a+k)):=by ext x;simp only[Yt,mem_insert];omega
  have h:Ioc (a*s) ((a+(k+1))*s)=Ioc (a*s) ((a+k)*s) ∪ Ioc ((a+k)*s) ((a+k+1)*s):=by
   ext x;simp only[Yt,mem_union];have:=mR s ((Z:a<=a+k));have:=mR s ((Z:a+k<=a+k+1))
   rw[(Z:a+(k+1)=a+k+1)];omega
  rw[e,sum_insert (by simp only[Yt];omega),h,sum_union (disjoint_left.mpr λ_ h1 h2=>by simp only[Yt]at h1 h2;omega)];have j:=ih λu hu=>b u (by rw[e];exact mem_insert_of_mem hu)
  have f:=b (a+k+1) (by rw[e];exact mem_insert_self _ _);have c:m/(a+k+1)=s*(m/((a+k+1)*s)):=by
   conv_lhs=>rw[<-Y1 f,mul_assoc]
   exact Vm _ Z
  have d:(Ioc ((a+k)*s) ((a+k+1)*s)).card=s:=by rw[Nat.card_Ioc,(V1:(a+k+1)*s=(a+k)*s+s),Nat.add_sub_cancel_left]
  have g:m/(a+k+1)<=∑n∈Ioc ((a+k)*s) ((a+k+1)*s),m/n:=
   calc _= ∑_n∈Ioc ((a+k)*s) ((a+k+1)*s),m/((a+k+1)*s):=by rw[c,sum_const,Vz,d]
    _<=_:=a7 λn hn=>by have:=Yw hn;exact Nat.div_le_div_left this.2 Z
  omega
private lemma dj:689000<=df 1000000 64 64:=V0
private lemma dk:4734000<=df 1000000 0 64:=V0
private lemma dm {L:Nat}(a:L< 6):1000*(689*L+600)<=df 1000000 0 (2^L):=by
 match L with | 0=>decide | 1=>decide | 2=>decide | 3=>decide | 4=>decide | 5=>decide | _+6=>omega
private lemma dn (t z:Nat)(a:2^(6+t)<=z):1000*(689*(6+t)+600)*aa z<=1000000*(∑n∈Ioc 0 (2^(6+t)),aa z/n):=by
 induction t with
 | zero =>
  have b:=dg 1000000 0 64 (aa z) (λu hu=>by have:=Yw hu;exact cg Z Z);simp only[zero_add]at b;exact Y5 (mR _ (Y5 V0 dk)) b
 | succ k ih =>
  have e:2^(6+k)<=z:=Y5 (V3 Z) a;have d:Ioc 0 (2^(6+(k+1)))=Ioc 0 (2^(6+k)) ∪ Ioc (2^(6+k)) (2^(6+(k+1))):=by ext x;simp only[Yt,mem_union];have:2^(6+k)<=2^(6+(k+1)):=V3 Z;have:0< 2^(6+k):=pP V0;omega
  rw[d,sum_union (disjoint_left.mpr λ_ h1 h2=>by simp only[Yt]at h1 h2;omega),Nat.mul_add 1000000];have h:2^(6+k)=64*2^k:=by rw[V5]
  have g:2^(6+(k+1))=(64+64)*2^k:=by rw[(Z:6+(k+1)=7+k),V5]
  have c:=dh 64 64 (2^k) (aa z) λu hu=>by
   have hu':=Yw hu;exact cg (mP Z (pP V0)) (Y5 (mR _ hu'.2) (g ▸ a))
  rw[<-h,<-g]at c;have b:=dg 1000000 64 64 (aa z) λu hu=>by
   have:=Yw hu;have:128<=z:=Y5 (by rw[g];exact Vw 128 (pP V0)) a;exact cg Z Z
  have f:=Y5 (mR _ dj) (Y5 b (mL _ c));rw[(V1:1000*(689*(6+(k+1))+600)*aa z=1000*(689*(6+k)+600)*aa z+689000*aa z)];exact aA (ih e) f
private lemma dp {z:Nat}(h:1<=z):(689*Nat.log 2 z+600)*aa z<=1000*sG z:=by
 set L:=Nat.log 2 z;have e:2^L<=z:=Vc 2 Z;have d:∑n∈Ioc 0 (2^L),aa z/n<=sH z:=Y8 λ_ hn=>by have:=Yw hn;exact Y0 ⟨by omega,Z⟩
 have a:1000*(689*L+600)*aa z<=1000000*(∑n∈Ioc 0 (2^L),aa z/n):=by
  by_cases g:L< 6
  ·have c:=dg 1000000 0 (2^L) (aa z) λu hu=>by have:=Yw hu;exact cg Z Z
   simp only[zero_add]at c;exact Y5 (mR _ (dm g)) c
  ·have b:6+(L-6)=L:=Z;have f:=dn (L-6) z (b.symm ▸ e);rwa[b]at f
 exact a3 (by
  calc 1000*((689*L+600)*aa z)=1000*(689*L+600)*aa z:=V1
   _<=1000000*sG z:=Y5 a (mL _ (Y5 d (de z)))
   _= 1000*(1000*sG z):=V1) V0
private theorem selberg_primeCount_bound_strong {A H z:Nat} (hz:1<=z) (hA:z<=A):(689*Nat.log 2 z+600)*primeCount A (A+H)<=1000*H+(689*Nat.log 2 z+600)*z^2:=
 a3 (by
  set D:=689*Nat.log 2 z+600
  calc sG z*(D*primeCount A (A+H))=D*(sG z*primeCount A (A+H)):=V1
   _<=D*(aa z*H+sG z*z^2):=mL _ (d7 hz hA)
   _= (D*aa z)*H+sG z*(D*z^2):=V1
   _<=(1000*sG z)*H+sG z*(D*z^2):=aR (mR H (dp hz)) _
   _= sG z*(1000*H+D*z^2):=V1) (cq hz)
private theorem selberg_primeCount_bound {A H z:Nat} (hz:1<=z) (hA:z<=A):689*Nat.log 2 z*primeCount A (A+H)<=1000*H+689*Nat.log 2 z*z^2:=
 a3 (by
  set D:=689*Nat.log 2 z
  calc sG z*(D*primeCount A (A+H))=D*(sG z*primeCount A (A+H)):=V1
   _<=D*(aa z*H+sG z*z^2):=mL _ (d7 hz hA)
   _= (D*aa z)*H+sG z*(D*z^2):=V1
   _<=(1000*sG z)*H+sG z*(D*z^2):=aR (mR H (Y5 (mR _ (Ve _ 600)) (dp hz))) _
   _= sG z*(1000*H+D*z^2):=V1) (cq hz)
private lemma dq {k:Nat}(u:1<=k):8*k^(k+1)<=3*(k+1)^(k+1):=by
 by_cases v:k< 3
 ·match k with | 0=>omega | 1=>decide | 2=>decide | _+3=>omega
 ·obtain ⟨t,rfl⟩ : ∃t,k=t+3:=⟨k-3,Z⟩;have c:∑j∈range 4,(t+3)^(t+4-j)*(t+4).choose j<=(t+4)^(t+4):=by
   have a:=add_pow 1 (t+3) (t+4);rw[(Z:1+(t+3)=t+4)]at a;simp only[one_pow,one_mul,Nat.cast_id]at a;rw[a];exact Y8 (range_mono Z)
  have g:∀j,j !*(t+4).choose j=(t+4).descFactorial j:=λj=>(Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have m:(t+4).choose 0=1:=by simp
  have h:1*(t+4).choose 1=t+4:=by simp [Nat.choose_one_right]
  have d:2*(t+4).choose 2=(t+3)*(t+4):=by simpa [Nat.descFactorial,Nat.factorial] using g 2
  have e:6*(t+4).choose 3=(t+2)*((t+3)*(t+4)):=by simpa [Nat.descFactorial,Nat.factorial] using g 3
  have q:6*∑j∈range 4,(t+3)^(t+4-j)*(t+4).choose j=(6*(t+3)^3+6*(t+4)*(t+3)^2+3*(t+4)*(t+3)^2+(t+4)*(t+3)*(t+2))*(t+3)^(t+1):=by
   simp only[sum_range_succ,sum_range_zero,zero_add];rw[(Z:t+4-0=3+(t+1)),(Z:t+4-1=2+(t+1)),(Z:t+4-2=1+(t+1)),(Z:t+4-3=0+(t+1))];rw[pow_add _ 3,pow_add _ 2,pow_add _ 1,pow_add _ 0,pow_zero,pow_one,one_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add];have o:6*((t+3)^3*(t+3)^(t+1)*(t+4).choose 0)=6*(t+3)^3*(t+3)^(t+1):=by rw[m];ring
   have r:6*((t+3)^2*(t+3)^(t+1)*(t+4).choose 1)=6*(t+4)*(t+3)^2*(t+3)^(t+1):=by
    calc _= 6*(1*(t+4).choose 1)*(t+3)^2*(t+3)^(t+1):=V1
     _= _:=by rw[h]
   have p:6*((t+3)*(t+3)^(t+1)*(t+4).choose 2)=3*(t+4)*(t+3)^2*(t+3)^(t+1):=by
    calc _= 3*(2*(t+4).choose 2)*(t+3)*(t+3)^(t+1):=V1
     _= _:=by rw[d];ring
   have n:6*((t+3)^(t+1)*(t+4).choose 3)=(t+4)*(t+3)*(t+2)*(t+3)^(t+1):=by
    calc _= (6*(t+4).choose 3)*(t+3)^(t+1):=V1
     _= _:=by rw[e];ring
   rw[o,r,p,n];ring
  have b:16*(t+3)^3<=6*(t+3)^3+6*(t+4)*(t+3)^2+3*(t+4)*(t+3)^2+(t+4)*(t+3)*(t+2):=by
   have f:6*(t+3)^3+6*(t+4)*(t+3)^2+3*(t+4)*(t+3)^2+(t+4)*(t+3)*(t+2)=16*(t+3)^3+(78+53*t+9*t^2):=V1;rw[f];exact Ve _ _
  have s:16*(t+3)^(t+4)<=6*(t+4)^(t+4):=
   calc _= 16*(t+3)^3*(t+3)^(t+1):=by rw[(Z:t+4=3+(t+1)),pow_add];ring
    _<=6*∑j∈range 4,(t+3)^(t+4-j)*(t+4).choose j:=by rw[q];exact mR _ b
    _<=6*(t+4)^(t+4):=mL 6 c
  rw[(Z:t+3+1=t+4)];omega
private theorem dr {k:Nat}(a:6<=k):8^k*k !<=(3*k)^k*k:=by
 induction k,a using Nat.le_induction with
 | base=>decide
 | succ k a ih =>
  rw[pow_succ,Vn]
  calc 8^k*8*((k+1)*k !)=8*(k+1)*(8^k*k !):=V1
   _<=8*(k+1)*((3*k)^k*k):=mL _ ih
   _= 3^k*(k+1)*(8*k^(k+1)):=by rw[mul_pow,pow_succ];ring
   _<=3^k*(k+1)*(3*(k+1)^(k+1)):=mL _ (dq Z)
   _= (3*(k+1))^(k+1)*(k+1):=by rw[mul_pow,pow_succ 3];ring
private lemma ds:∀j,1<=j->2^(j-1)<=j !:=by
 intro j hj;induction j,hj using Nat.le_induction with
 | base=>decide
 | succ j _ ih =>
  rw[(Z:j+1-1=(j-1)+1),pow_succ,Vn]
  calc 2^(j-1)*2=2*2^(j-1):=V1
   _<=(j+1)*j !:=mM Z ih
private lemma dt:∀n,∑i∈range n,2^i< 2^n
 | 0=>by simp
 | n+1=>by rw[sum_range_succ,pow_succ];have:=dt n;omega
private lemma du (q:Nat):(q+1)^q<=3*q^q:=by
 by_cases o:q=0
 ·subst o;decide
 ·have c:=add_pow 1 q q;rw[(Z:1+q=q+1)]at c;simp only[one_pow,one_mul,Nat.cast_id]at c;have d:∀j,j<=q->j !*(q^(q-j)*q.choose j)<=q^q:=λj hj =>
   calc j !*(q^(q-j)*q.choose j)=q^(q-j)*q.descFactorial j:=by rw[Nat.descFactorial_eq_factorial_mul_choose];ring
    _<=q^(q-j)*q^j:=mL _ (Nat.descFactorial_le_pow q j)
    _= q^q:=by rw[<-pow_add,Yi hj]
  have g:(q+1)^q=q^q+∑j∈Ico 1 (q+1),q^(q-j)*q.choose j:=by rw[c,show range (q+1)=insert 0 (Ico 1 (q+1)) by ext x;simp only[mem_range,mem_insert,mem_Ico];omega,sum_insert (by simp),Nat.sub_zero,Nat.choose_zero_right,mul_one]
  have h:∑j∈Ico 1 (q+1),q^(q-j)*q.choose j<=2*q^q:=by
   apply a4 _ (pP (V0:0< 2) (n:=q))
   rw[sum_mul];have m:∑j∈Ico 1 (q+1),q^(q-j)*q.choose j*2^q<=∑j∈Ico 1 (q+1),q^q*2^(q+1-j):=a7 λj hj=>by
    have hj':=mem_Ico.mp hj;have f:2^(j-1)*2^(q+1-j)=2^q:=by rw[<-pow_add];congr 1;omega
    calc q^(q-j)*q.choose j*2^q=2^(j-1)*(q^(q-j)*q.choose j)*2^(q+1-j):=by rw[<-f];ring
     _<=j !*(q^(q-j)*q.choose j)*2^(q+1-j):=mR _ (mR _ (ds j hj'.1))
     _<=q^q*2^(q+1-j):=mR _ (d j Z)
   have k:∑j∈Ico 1 (q+1),2^(q+1-j)<=∑i∈range (q+1),2^i:=by
    have e:∑j∈Ico 1 (q+1),2^(q+1-j)=∑i∈(Ico 1 (q+1)).image (λj=>q+1-j),2^i:=by rw[sum_image];intro a ha b hb hab;simp only[mem_coe,mem_Ico]at ha hb;dsimp only at hab;omega
    rw[e];exact Y8 λi hi=>by obtain ⟨j,hj,rfl⟩:=mem_image.mp hi;simp only[mem_Ico]at hj;exact mem_range.mpr Z
   calc ∑j∈Ico 1 (q+1),q^(q-j)*q.choose j*2^q<=q^q*∑j∈Ico 1 (q+1),2^(q+1-j):=by rw[Ym];exact m
    _<=q^q*∑i∈range (q+1),2^i:=mL _ k
    _<=q^q*2^(q+1):=mL _ (Y6 (dt (q+1)))
    _= 2*q^q*2^q:=by rw[pow_succ];ring
  omega
private theorem dv (q:Nat):q^q<=3^q*q !:=by
 induction q with
 | zero=>simp
 | succ q ih =>
  rw[pow_succ 3,Vn]
  calc (q+1)^(q+1)=(q+1)*(q+1)^q:=by rw[pow_succ']
   _<=(q+1)*(3*q^q):=mL _ (du q)
   _= 3*(q+1)*q^q:=V1
   _<=3*(q+1)*(3^q*q !):=mL _ ih
   _= 3^q*3*((q+1)*q !):=V1
private lemma dw {S:F Nat}{W p B:Nat}(a:∀x∈S,0< x)(f:∀x∈S,x<=W)(e:p.Prime)(g:Nat.log p W< B):(∏x∈S,x).factorization p=∑j∈Ico 1 B,(S.filter (λx=>p^j∣x)).card:=by
 rw[Nat.factorization_prod_apply (λx hx=>Y3 (a x hx))];have b:W< p^B:=Nat.lt_pow_of_log_lt e.one_lt g;have c:∀x∈S,x.factorization p=∑j∈Ico 1 B,if p^j∣x then 1 else 0:=λx hx=>by
  have d:x< p^B:=lt_of_le_of_lt (f x hx) b;rw[Nat.factorization_eq_card_pow_dvd_of_lt e (a x hx) d,sum_ite,sum_const_zero,add_zero,sum_const,Vz,mul_one]
 rw[Yo c,sum_comm];refine Yo λj _=>?_
 rw[sum_ite,sum_const_zero,add_zero,sum_const,Vz,mul_one]
private lemma dx {S:F Nat}{W p B:Nat}(b:∀x∈S,0< x)(m:∀x∈S,x<=W)(e:p.Prime)(o:Nat.log p W< B):(S.lcm id).factorization p=∑j∈Ico 1 B,if 0< (S.filter (λx=>p^j∣x)).card then 1 else 0:=by
 have d:(S.lcm id).factorization p=S.sup (λx=>x.factorization p):=Finset.factorization_lcm (λx hx=>Y3 (b x hx)) p;rw[sum_ite,sum_const_zero,add_zero,sum_const,Vz,mul_one]
 suffices h:(Ico 1 B).filter (λj=>0< (S.filter (λx=>p^j∣x)).card) =
   Icc 1 ((S.lcm id).factorization p) by
  rw[h,Nat.card_Icc];omega
 ext j;simp only[Yr,mem_Ico,mem_Icc,card_pos]
 constructor
 ·rintro ⟨⟨hj1,_⟩,⟨x,hx⟩⟩
  obtain ⟨hxS,c⟩:=Yu hx;have n:j<=x.factorization p:=(e.pow_dvd_iff_le_factorization (Y3 (b x hxS))).mp c;exact ⟨hj1,d ▸ Y5 n (le_sup (f:=λa=>a.factorization p) hxS)⟩
 ·rintro ⟨hj1,hle⟩
  rw[d]at hle;have g:S.Nonempty:=by
   by_contra hempty
   rw[not_nonempty_iff_eq_empty.mp hempty]at hle;simp at hle;omega
  obtain ⟨x,hxS,hxeq⟩:=exists_mem_eq_sup S g (λa=>a.factorization p);have c:p^j∣x:=(e.pow_dvd_iff_le_factorization (Y3 (b x hxS))).mpr (hxeq ▸ hle)
  have k:j< B:=lt_of_le_of_lt (Yb e.one_lt
   (Y5 (Y4 (b x hxS) c) (m x hxS))) o
  exact ⟨⟨hj1,k⟩,⟨x,Yv ⟨hxS,c⟩⟩⟩
private lemma dy {m k a0 lo hi:Nat}(L:1<=a0)(K:m<=lo)(a:lo<=hi)(I:hi<=m+k):let E:=(Ioc lo hi).filter (λx=>a0∣x)
  let S:=(Ioc m (m+k)) \ E
  k-(hi-lo)/a0<=S.card+1 /\
  ((hi-lo)/a0) !*(∏x∈S,x)∣k !*S.lcm id:=by
 intro E S;have d:E⊆Ioc m (m+k):=λx hx=>by
  have:=Yw (Yu hx).1;exact Yx ⟨by omega,Z⟩
 have f:S⊆Ioc m (m+k):=sdiff_subset;have b:∀x∈S,0< x:=λx hx=>af (f hx)
 have v:∀x∈S,x<=m+k:=λx hx=>(Yw (f hx)).2
 have G:E.card<=(hi-lo)/a0+1:=by
  rw[b6 Z a];have A:=(ay lo (hi-lo) a0 Z).2;rw[Yj a]at A
  have:=Yk (c:=a0) a;omega
 have q:k-(hi-lo)/a0<=S.card+1:=by
  have u:=card_sdiff_add_card_eq_card d;rw[Nat.card_Ioc,Nat.add_sub_cancel_left]at u;change S.card+E.card=k at u;omega
 refine ⟨q,?_⟩
 have g:0< ∏x∈S,x:=Finset.prod_pos b;have e:0< S.lcm id:=ag b;refine au (mP (V8 _) g)
  (mP (V8 _) e) λp hp=>?_
 set B:=m+k+2;have r:Nat.log p (m+k)< B:=ax p (m+k) (m+k) V2;have z:Nat.log p k< B:=ax p k (m+k) Z;have w:Nat.log p ((hi-lo)/a0)< B:=ax p ((hi-lo)/a0) (m+k) (Y5 (a6 _ _) Z);rw[aq (V8 _) g,aq (V8 _) e,Nat.factorization_factorial hp w,Nat.factorization_factorial hp z,dw b v hp r,dx b v hp r,<-Yl,<-Yl];refine a7 λj _=>?_
 set t:=S.filter (λx=>p^j∣x);by_cases D:t.card=0
 ·rw[D,if_neg Z,add_zero,add_zero];exact Yk (Y5 (a6 _ _) Z)
 ·rw[if_pos (Nat.pos_of_ne_zero D)];set o:=(Ioc m (m+k)).filter (λx=>p^j∣x);set n:=E.filter (λx=>p^j∣x);set y:=(Ioc lo hi).filter (λx=>a0*p^j∣x);have h:n⊆o:=λx hx =>
   Yv ⟨d (Yu hx).1,(Yu hx).2⟩
  have s:t=o \ n:=by ext x;simp only[t,o,n,S,Yr,mem_sdiff];tauto
  have H:t.card+n.card=o.card:=by rw[s];exact card_sdiff_add_card_eq_card h
  have C:y.card<=n.card:=Y9 λx hx=>by
   obtain ⟨hxi,hd⟩:=Yu hx
   exact Yv ⟨Yv ⟨hxi,Y7 (dvd_mul_right _ _) hd⟩,
    Y7 (dvd_mul_left _ _) hd⟩
  have M:((hi-lo)/a0)/p^j<=y.card:=by
   rw[b6 (mP Z (pP hp.pos)) a,V9]
   have J:=(ay lo (hi-lo) (a0*p^j)
    (mP Z (pP hp.pos))).1
   rw[Yj a]at J;omega
  have N:o.card<=k/p^j+1:=by
   rw[b6 (pP hp.pos) Z];have A:=(ay m k (p^j) (pP hp.pos)).2
   have:=Yk (c:=p^j) (Ve m k);omega
  omega
private lemma dz (m k a0:Nat)(b:1<=a0):(k/a0) !*(∏x∈ab m k a0,x)∣k !*(ab m k a0).lcm id:=by
 have h:=(dy (m:=m) (k:=k) (lo:=m) (hi:=m+k)
  b V2 Z V2).2
 have a:(Ioc m (m+k)) \ ((Ioc m (m+k)).filter (λx=>a0∣x))=ab m k a0:=by ext x;simp only[ab,mem_sdiff,Yr];tauto
 rw[Nat.add_sub_cancel_left,a]at h;exact h
private lemma e1 (m k a0:Nat)(b:1<=a0):k-k/a0<=(ab m k a0).card+1:=by
 have h:=(dy (m:=m) (k:=k) (lo:=m) (hi:=m+k)
  b V2 Z V2).1
 have a:(Ioc m (m+k)) \ ((Ioc m (m+k)).filter (λx=>a0∣x))=ab m k a0:=by ext x;simp only[ab,mem_sdiff,Yr];tauto
 rw[Nat.add_sub_cancel_left,a]at h;exact h
private lemma e2 {q k:Nat}(b:q<=k):k !<=q !*k^(k-q):=by
 have a:∀t,q !*∏i∈Ioc q (q+t),i=(q+t) !:=by
  intro t;induction t with
  | zero=>simp
  | succ t ih =>
   rw[<-Nat.add_assoc,Finset.prod_Ioc_succ_top Z,<-mul_assoc,ih,Vn,V7]
 have h:=a (k-q);rw[Nat.add_sub_cancel' b]at h;rw[<-h];refine mL _ ?_
 calc ∏i∈Ioc q k,i<=∏_i∈Ioc q k,k:=Finset.prod_le_prod' λi hi=>(Yw hi).2
  _= k^(k-q):=by simp [Nat.card_Ioc]
private lemma e3 {m n k a0 b0 lo hi W:Nat}(t:1<=a0)(q:1<=b0)(r:Nat.Coprime a0 b0)(v:lInt m k=lInt n k)(u:lo<=max m ((a0*n)/b0))(w:min (m+k) ((a0*(n+k))/b0)<=hi)(J:b0*(m+k)<=a0*n+W)(I:a0*(n+k)<=b0*m+W):let E:=(Ioc lo hi).filter (λx=>a0∣x)
  ((Ioc m (m+k)) \ E).lcm id∣aa W:=by
 intro E;refine lcm_dvd λx hx=>?_
 obtain ⟨hxI,hxnotE⟩:=mem_sdiff.mp hx;have hx':=Yw hxI;refine au (af hxI) (an W) λp hp=>?_
 rw[aw hp];set j:=x.factorization p;have b:p^j∣x:=Vj x p;have h:p^j∣lInt n k:=v ▸ Y7 b (dvd_lcm hxI);have g:j<=(Ioc n (n+k)).sup (λa=>a.factorization p):=by
  rw[<-av n k p];exact (hp.pow_dvd_iff_le_factorization (Y3 (ak n k))).mp h
 have o:(Ioc n (n+k)).Nonempty:=⟨n+1,Yx ⟨by omega,Z⟩⟩;obtain ⟨y,hy,hyeq⟩:=exists_mem_eq_sup (Ioc n (n+k)) o (λa=>a.factorization p);have hy':=Yw hy;have e:p^j∣y:=(hp.pow_dvd_iff_le_factorization (Y3 (af hy))).mpr (hyeq ▸ g);have f:b0*x≠a0*y:=by
  intro hxy;have s:a0∣x:=r.dvd_of_dvd_mul_left ⟨y,hxy⟩;have B:(a0*n)/b0< x:=
   (Ye q).mpr (by
    rw[V7 x b0,hxy];exact Yq hy'.1 t)
  have A:x<=(a0*(n+k))/b0:=
   (Y2 q).mpr (by
    rw[V7 x b0,hxy];exact mL a0 hy'.2)
  have z:x∈E:=Yv ⟨Yx ⟨by omega,Z⟩,s⟩;exact hxnotE z
 have d:p^j∣Nat.dist (b0*x) (a0*y):=by
  unfold Nat.dist;exact Nat.dvd_add (Nat.dvd_sub (dvd_mul_of_dvd_right b b0) (dvd_mul_of_dvd_right e a0))
   (Nat.dvd_sub (dvd_mul_of_dvd_right e a0) (dvd_mul_of_dvd_right b b0))
 have c:Nat.dist (b0*x) (a0*y)<=W:=by
  have C:b0*m<=b0*x:=mL b0 Z;have D:b0*x<=b0*(m+k):=mL b0 hx'.2;have G:a0*n<=a0*y:=mL a0 Z;have H:a0*y<=a0*(n+k):=mL a0 hy'.2;unfold Nat.dist;omega
 exact Yb hp.one_lt
  (Y5 (Y4 (Nat.dist_pos_of_ne f) d) c)
private lemma e4 {m n k a0 b0 W:Nat}(f:1<=a0)(o:1<=b0)(g:Nat.Coprime a0 b0)(r:lInt m k=lInt n k)(z:a0*n< b0*(m+k))(t:b0*(m+k)<=a0*n+W)(p:a0*(n+k)<=b0*m+W):let lo:=max m ((a0*n)/b0)
  let hi:=max lo (min (m+k) ((a0*(n+k))/b0))
  (m+1)^(k-(hi-lo)/a0)<=(m+1)*k^(k-(hi-lo)/a0)*aa W:=by
 intro lo hi;have h:m<=lo:=le_max_left _ _;have d:lo<=hi:=le_max_left _ _;have e:hi<=m+k:=by
  have v:(a0*n)/b0<=m+k:=by
   have:=a5 (a0*n) b0
   by_contra hlt;have:b0*(m+k+1)<=b0*((a0*n)/b0):=mL b0 Z;nlinarith
  exact max_le (max_le Z v) (min_le_left _ _)
 have ⟨hcard,hdvd_lcm⟩:=dy f h d e;have c:=e3 (lo:=lo) (hi:=hi) f o g r V2
  (le_max_right _ _) t p
 set S:=(Ioc m (m+k)) \ ((Ioc lo hi).filter (λx=>a0∣x));set q:=(hi-lo)/a0;have s:q<=k:=Y5 (a6 _ _) Z;have j:q !*(∏x∈S,x)∣k !*aa W:=hdvd_lcm.trans (Nat.mul_dvd_mul_left k ! c);have a:∏x∈S,x<=k^(k-q)*aa W:=by
  have u:=Y4 (mP (V8 k) (an W)) j;have y:=e2 s
  exact a3 (Y5 u (by
   calc k !*aa W<=q !*k^(k-q)*aa W:=mR _ y
    _= q !*(k^(k-q)*aa W):=V1)) (V8 q)
 have b:(m+1)^(k-q)<=(m+1)*∏x∈S,x:=by
  have w:(m+1)^S.card<=∏x∈S,x:=by
   calc _= ∏_x∈S,(m+1):=by simp
    _<=∏x∈S,x:=Finset.prod_le_prod' λx hx=>by
     have:=Yw (sdiff_subset hx);omega
  calc (m+1)^(k-q)<=(m+1)^(S.card+1):=pR Z hcard
   _= (m+1)*(m+1)^S.card:=by rw[pow_succ']
   _<=(m+1)*∏x∈S,x:=mL _ w
 calc (m+1)^(k-q)<=(m+1)*∏x∈S,x:=b
  _<=(m+1)*(k^(k-q)*aa W):=mL _ a
  _= (m+1)*k^(k-q)*aa W:=V1
private def e5 (S:F Nat)(Q W:Nat):F Nat:=(Ioc Q W).filter (λp=>p.Prime/\p^2∣S.lcm id)
private lemma e6 {S:F Nat}{m k p e:Nat}(f:S⊆Ioc m (m+k))(c:p.Prime)(n:1<=e)(g:p^e∣S.lcm id):∃x∈Ioc m (m+k),p^e∣x:=by
 have b:∀x∈S,0< x:=λx hx=>af (f hx)
 have j:e<=S.sup (λa=>a.factorization p):=by
  rw[<-Finset.factorization_lcm (λa ha=>Y3 (b a ha)) p];exact (c.pow_dvd_iff_le_factorization (Y3 (ag b))).mp g
 have d:∃x∈S,e<=x.factorization p:=by
  by_contra hno
  have:S.sup (λa=>a.factorization p)<=e-1:=Finset.sup_le λx hx=>by
   have:¬e<=x.factorization p:=λh=>hno ⟨x,hx,h⟩;omega
  omega
 obtain ⟨x,hx,hxe⟩:=d;exact ⟨x,f hx,(c.pow_dvd_iff_le_factorization (Y3 (b x hx))).mpr hxe⟩
private lemma e7 {S:F Nat}{m k:Nat}(d:S⊆Ioc m (m+k)){p e:Nat}(a:p.Prime)(c:1<=e)(b:p^e∣S.lcm id):p^e<=m+k:=by
 obtain ⟨x,hx,hpx⟩:=e6 d a c b;exact Y5 (Y4 (af hx) hpx) (Yw hx).2
private lemma e8 {S:Finset Nat}{m k Q:Nat}(N:S⊆Ioc m (m+k))(H:1<=Q):(e5 S Q (m+k)).card<=((m+k)/Q^2)*(k/Q+1):=by
 set P:=e5 S Q (m+k);let c:Nat->Nat:=λp =>
  if h:((Ioc m (m+k)).filter (λx=>p^2∣x)).Nonempty then
   (((Ioc m (m+k)).filter (λx=>p^2∣x)).min' h)/p^2
  else 0
 have d:∀p∈P,1<=c p/\c p<=(m+k)/Q^2/\m< c p*p^2/\c p*p^2<=m+k:=λp hp=>by
  simp only[P,e5,Yr,Yt]at hp;rcases hp with ⟨⟨hQp,_⟩,hp_pr,hdvd⟩;obtain ⟨x0,hx0,hpx0⟩:=e6 N hp_pr V0 hdvd;have e:((Ioc m (m+k)).filter (λx=>p^2∣x)).Nonempty:=⟨x0,Yv ⟨hx0,hpx0⟩⟩;have z:c p=(((Ioc m (m+k)).filter (λx=>p^2∣x)).min' e)/p^2:=dif_pos e;set G:=((Ioc m (m+k)).filter (λx=>p^2∣x)).min' e;have g:=Yu (min'_mem _ e);have hx':=Yw g.1;have C:c p*p^2=G:=by rw[z,V7];exact Y1 g.2
  have u:1<=c p:=by
   rcases Vq (c p) with h0 | hp';rw[h0,zero_mul]at C;omega;exact hp'
  have y:Q^2<=p^2:=pL (Y6 hQp) 2;have E:c p<=(m+k)/Q^2:=
   (Y2 (pP H)).mpr
    (Y5 (mL (c p) y) Z)
  exact ⟨u,E,by omega,Z⟩
 have B:∀p∈P,c p∈Icc 1 ((m+k)/Q^2):=λp hp =>
  Y0 ⟨(d p hp).1,(d p hp).2.1⟩
 rw[card_eq_sum_card_fiberwise B]
 calc ∑j∈Icc 1 ((m+k)/Q^2),(P.filter (λp=>c p=j)).card<=∑_j∈Icc 1 ((m+k)/Q^2),(k/Q+1):=by
       refine a7 λj hj=>?_
       have u:=(Yy hj).1;set F:=P.filter (λp=>c p=j);by_cases e:F.Nonempty
       ·set a:=F.min' e;set b:=F.max' e;have q:=min'_mem F e;have f:=max'_mem F e;have o:=(Yu q).1;have v:=(Yu f).1;have s:=(Yu q).2;have r:=(Yu f).2;have J:Q< a:=(Yw (Yu o).1).1;have t:a<=b:=min'_le F b f;have n:F⊆Icc a b:=λp hp =>
         Y0 ⟨min'_le F p hp,le_max' F p hp⟩
        have M:F.card<=b-a+1:=by
         have:=Y9 n;rw[Nat.card_Icc]at this;omega
        have L:m< j*a^2:=by rw[<-s];exact (d a o).2.2.1
        have K:j*b^2<=m+k:=by rw[<-r];exact (d b v).2.2.2
        have A:j*(b^2-a^2)<=k:=by rw[Vb];omega
        have D:b^2-a^2=(b-a)*(b+a):=by
         have O:(b-a)*(b+a)+a^2=b^2:=by
          have n':(b-a)+a=b:=Yi t
          calc (b-a)*(b+a)+a^2=(b-a)*b+((b-a)+a)*a:=V1
           _= (b-a)*b+b*a:=by rw[n']
           _= ((b-a)+a)*b:=V1
           _= b^2:=by rw[n'];ring
         omega
        have w:(b-a)*Q<=k:=
         calc _<=(b-a)*(b+a):=
               mL _ Z
          _= b^2-a^2:=D.symm
          _<=j*(b^2-a^2):=Vx _ u
          _<=k:=A
        have I:b-a<=k/Q:=(Y2 H).mpr w;omega
       ·rw[not_nonempty_iff_eq_empty.mp e];simp
  _= ((m+k)/Q^2)*(k/Q+1):=by rw[sum_const,Vz,Nat.card_Icc,Nat.add_sub_cancel]
private lemma e9 {S:F Nat}{m k Q Y:Nat}(A:S⊆Ioc m (m+k))(R:1<=Q)(I:Q<=Y)(t:1<=m+k):let W:=m+k
  let a:=2^(Nat.log 2 W/3+1)
  S.lcm id<=aa Y*aa Q*W^(a+(W/Q^2)*(k/Q+1)) *
   (∏p∈(primesIn Y W).filter (λp=>p∣S.lcm id),p):=by
 intro W a;have r:∀x∈S,0< x:=λx hx=>af (A hx)
 set f:=∏p∈(Icc 1 a).filter Nat.Prime,p^(Nat.log p W);set g:=∏p∈e5 S Q W,p^2;set h:=∏p∈(primesIn Y W).filter (λp=>p∣S.lcm id),p;have d:0< f:=Finset.prod_pos λq hq=>pP (Yu hq).2.pos
 have j:0< g:=Finset.prod_pos λq hq=>pP (Yu hq).2.1.pos
 have s:0< h:=Finset.prod_pos λq hq=>(Yu (Yu hq).1).2.pos
 have G:W< a^3:=by
  have O:=b8 W;have E:Nat.log 2 W+1<=3*(Nat.log 2 W/3+1):=Z
  calc W< 2^(Nat.log 2 W+1):=O
   _<=2^(3*(Nat.log 2 W/3+1)):=V3 E
   _= a^3:=by rw[V7,V4]
 have H:S.lcm id∣aa Y*aa Q*f*g*h:=by
  have n:0< aa Y*aa Q*f*g*h:=mP (mP (mP (mP (an Y) (an Q)) d) j) s;refine au (ag r) n λp hp=>?_
  rw[aq (mP (mP (mP (an Y) (an Q)) d) j) s,aq (mP (mP (an Y) (an Q)) d) j,aq (mP (an Y) (an Q)) d,aq (an Y) (an Q),aw hp,aw hp];set e:=(S.lcm id).factorization p;by_cases U:e=0
  ·omega
  ·have b:p^e∣S.lcm id:=
    (hp.pow_dvd_iff_le_factorization (Y3 (ag r))).mpr V2
   have o:p^e<=W:=e7 A hp Z b;by_cases N:p<=a
   ·have c:p∈(Icc 1 a).filter Nat.Prime:=Yv ⟨Y0 ⟨hp.pos,N⟩,hp⟩;have L:p^e∣f:=Y7 (Nat.pow_dvd_pow p (Yb hp.one_lt o))
     (dvd_prod_of_mem (λq=>q^Nat.log q W) c)
    have h0:e<=f.factorization p:=(hp.pow_dvd_iff_le_factorization (Y3 d)).mp L;omega
   ·have M:e<=2:=by
     by_contra hge3
     have h3:a^3<=p^e:=Y5 (pL (Z:a<=p) 3) (pR hp.pos Z);omega
    by_cases D:e=2
    ·by_cases B:p<=Q
     ·have T:1<=Nat.log p Q:=Yb hp.one_lt (by simpa using B);have h2:1<=Nat.log p Y:=Yb hp.one_lt (by simpa using Y5 B I);omega
     ·have u:p^2∣S.lcm id:=D ▸ b;have v:p<=W:=Y5 (Nat.le_self_pow V0 p) (D ▸ o);have c:p∈e5 S Q W:=Yv ⟨Yx ⟨by omega,v⟩,hp,u⟩;have K:p^2∣g:=dvd_prod_of_mem (λq=>q^2) c;have V:2<=g.factorization p:=(hp.pow_dvd_iff_le_factorization (Y3 j)).mp K;omega
    ·have C:e=1:=Z;by_cases J:p<=Y
     ·have T:1<=Nat.log p Y:=Yb hp.one_lt (by simpa using J);omega
     ·have z:p∣S.lcm id:=by simpa [C] using b
      have v:p<=W:=by simpa [C] using o
      have c:p∈(primesIn Y W).filter (λq=>q∣S.lcm id):=Yv ⟨Yv ⟨Yx ⟨by omega,v⟩,hp⟩,z⟩;have h4:1<=h.factorization p:=(hp.dvd_iff_one_le_factorization (Y3 s)).mp (dvd_prod_of_mem id c);omega
 have w:f<=W^a:=by
  calc f<=∏_p∈(Icc 1 a).filter Nat.Prime,W:=
        Finset.prod_le_prod' λp _=>Vc p Z
   _= W^((Icc 1 a).filter Nat.Prime).card:=by simp
   _<=W^(Icc 1 a).card:=pR t (card_filter_le _ _)
   _= W^a:=by rw[Nat.card_Icc];simp
 have y:g<=W^((W/Q^2)*(k/Q+1)):=by
  calc g<=∏_p∈e5 S Q W,W:=
        Finset.prod_le_prod' λp hp=>by
         have hp':=Yu hp;exact e7 A hp'.2.1 V0 hp'.2.2
   _= W^(e5 S Q W).card:=by simp
   _<=W^((W/Q^2)*(k/Q+1)):=pR t (e8 A R)
 have P:=Y4
  (mP (mP (mP (mP (an Y) (an Q)) d) j) s) H
 calc S.lcm id<=aa Y*aa Q*f*g*h:=P
  _= aa Y*aa Q*(f*g)*h:=V1
  _<=aa Y*aa Q*(W^a*W^((W/Q^2)*(k/Q+1)))*h:=mR h (mL _ (mM w y))
  _= aa Y*aa Q*W^(a+(W/Q^2)*(k/Q+1))*h:=by rw[<-V5]
private lemma ea {A B:Nat}(f:2<=A):2*primeCount A B<=(B-A)+1:=by
 by_cases e:B<=A
 ·have b:primesIn A B=∅:=by
   ext p;simp only[primesIn,Yr,Yt,notMem_empty,iff_false];omega
  simp [primeCount,b]
 ·have c:primesIn A B⊆(Ioc A B).filter (λn=>¬2∣n):=by
   intro p hp;simp only[primesIn,Yr,Yt]at hp ⊢;refine ⟨hp.1,λh2=>?_⟩;rcases (Nat.dvd_prime hp.2).mp h2 with h1 | h2' <;> omega
  have d:primeCount A B<=((Ioc A B).filter (λn=>¬2∣n)).card:=Y9 c;have a:((Ioc A B).filter (λn=>2∣n)).card+((Ioc A B).filter (λn=>¬2∣n)).card=(Ioc A B).card:=by
   rw[<-card_union_of_disjoint (disjoint_filter.mpr λ_ _ h1 h2=>h2 h1)]
   congr 1;ext x;simp only[mem_union,Yr];tauto
  rw[Nat.card_Ioc,b6 (V0:0< 2) Z]at a;omega
private lemma eb {A B:Nat}(a:2<=A)(b:B<=A+2):primeCount A B<=1:=by
 have:=ea (B:=B) a
 omega
private lemma ec {m k j:Nat}(c:k< 2*j):(m+k)/j<=m/j+2:=by
 have a:0< j:=Z
 have b:(m+k)/j< m/j+3:=(Ye a).mpr (by
  have:=Vo m j;have:=Vp m a
  have:(m/j+3)*j=j*(m/j)+3*j:=V1
  omega)
 omega
private lemma ed {A B:F Nat}(a:A⊆B)(b:∀x∈B,1<=x):∏x∈A,x<=∏x∈B,x:=by
 rw[<-union_sdiff_of_subset a,prod_union disjoint_sdiff_self_right];exact Vw _ (one_le_prod' λx hx=>b x (mem_sdiff.mp hx).1)
private lemma ee {α : Type*}[DecidableEq α](T:F α)(F : α -> F Nat)(c:∀a∈T,∀x∈F a,1<=x):∏x∈T.biUnion F,x<=∏a∈T,∏x∈F a,x:=by
 induction T using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih =>
  rw[biUnion_insert,prod_insert ha,<-union_sdiff_self_eq_union,prod_union disjoint_sdiff_self_right];have d:∀x∈s.biUnion F,1<=x:=λx hx=>by
   obtain ⟨b,hb,hxb⟩:=mem_biUnion.mp hx;exact c b (mem_insert_of_mem hb) x hxb
  exact mL _ (Y5 (ed sdiff_subset d)
   (ih λb hb x hx=>c b (mem_insert_of_mem hb) x hx))
private lemma ef {m n k Y a0 p:Nat}(w:n+k<=m)(t:lInt m k=lInt n k)(z:1<=Y)(q:p.Prime)(e:Y< p)(g:p∣(ab m k a0).lcm id):∃a∈ad m n k ((m+k)/Y) a0,max Y (max (m/a.1) (n/a.2))< p/\p<=min ((m+k)/a.1) ((n+k)/a.2):=by
 obtain ⟨x,hx,⟨j,hjx⟩⟩:=(q.prime.dvd_finsetProd_iff id).mp
  (g.trans (lcm_dvd λ_ h=>dvd_prod_of_mem id h))
 dsimp only[id]at hjx;rw[ab,Yr,Yt]at hx;have v:j*p=x:=by rw[V7,<-hjx]
 have b:1<=j:=by rcases Vq j with rfl | h;simp at v;omega;exact h
 have d:p∣lInt n k:=t ▸ Y7 ⟨j,hjx⟩ (dvd_lcm (Yx hx.1));obtain ⟨y,hy,⟨i,hiy⟩⟩:=(q.prime.dvd_finsetProd_iff id).mp
  (d.trans (lcm_dvd λ_ h=>dvd_prod_of_mem id h))
 dsimp only[id]at hiy;rw[Yt]at hy;have r:i*p=y:=by rw[V7,<-hiy]
 have c:1<=i:=by rcases Vq i with rfl | h;simp at r;omega;exact h
 have s:i< j:=Nat.lt_of_mul_lt_mul_right (Z:i*p< j*p);have u:j<=(m+k)/Y:=(Y2 Z).mpr (Y5 (mL j (Y6 e)) Z);have f:i*m< j*(n+k):=
  calc _< i*(j*p):=Yq Z c
   _= j*(i*p):=V1
   _<=j*(n+k):=mL j Z
 have o:j*n< i*(m+k):=
  calc _< j*(i*p):=Yq Z b
   _= i*(j*p):=V1
   _<=i*(m+k):=mL i Z
 refine ⟨(j,i),Yv ⟨az.mpr ⟨b,u,c,s,f,o⟩,
  λh=>hx.2 (hjx ▸ dvd_mul_of_dvd_right h p)⟩,
  Nat.max_lt.mpr ⟨e,Nat.max_lt.mpr
   ⟨(Ye b).mpr (by rw[V7];omega),
    (Ye c).mpr (by rw[V7];omega)⟩⟩,
  Nat.le_min.mpr
   ⟨(Y2 b).mpr (by rw[V7];omega),
    (Y2 c).mpr (by rw[V7];omega)⟩⟩
private lemma eg {m n k Y W a0:Nat}(g:n+k<=m)(o:lInt m k=lInt n k)(r:2<=Y):∏p∈(primesIn Y W).filter (λp=>p∣(ab m k a0).lcm id),p<=(∏a∈(ad m n k ((m+k)/Y) a0).filter (λa=>2*a.1<=k),((m+k)/a.1)^primeCount (max Y (max (m/a.1) (n/a.2))) (min ((m+k)/a.1) ((n+k)/a.2)))*(∏a∈(ad m n k ((m+k)/Y) a0).filter (λa=>k< 2*a.1),((m+k)/a.1)):=by
 set T:=ad m n k ((m+k)/Y) a0;set F:Nat × Nat->Finset Nat:=λa =>
  primesIn (max Y (max (m/a.1) (n/a.2)))
     (min ((m+k)/a.1) ((n+k)/a.2))
 have f:(primesIn Y W).filter (λp=>p∣(ab m k a0).lcm id)⊆T.biUnion F:=by
  intro p hp;simp only[primesIn,Yr,Yt]at hp;obtain ⟨a,hpair,hlo,hhi⟩:=ef g o Z hp.1.2 hp.1.1.1 hp.2;exact mem_biUnion.mpr ⟨a,hpair,Yv ⟨Yx ⟨hlo,hhi⟩,hp.1.2⟩⟩
 have b:∀a∈T,∀p∈F a,1<=p:=λ_ _ p hp =>
  Y6 (Nat.Prime.one_lt (Yu hp).2)
 have c:∏p∈(primesIn Y W).filter (λp=>p∣(ab m k a0).lcm id),p<=∏a∈T,((m+k)/a.1)^(F a).card:=by
  refine Y5 (ed f λp hp=>by
    obtain ⟨q,hq,hpq⟩:=mem_biUnion.mp hp;exact b q hq p hpq)
   (Y5 (ee T F b) (prod_le_prod' λa _=>?_))
  rw[<-prod_const];exact prod_le_prod' λp hp=>Y5 (Yw (Yu hp).1).2 (min_le_left _ _)
 refine Y5 c ?_
 rw[<-prod_filter_mul_prod_filter_not T (λa=>2*a.1<=k)];have j:T.filter (λa=>¬2*a.1<=k)=T.filter (λa=>k< 2*a.1):=by ext a;simp only[Yr,not_le]
 rw[j];refine mL _ (prod_le_prod' λa hp=>?_);have ⟨hpf,hk2⟩:=Yu hp;have e:=az.mp (Yu hpf).1;have d:1<=(m+k)/a.1:=(Y2 e.1).mpr (by rw[one_mul];exact Y5 e.2.1 (a6 _ _));have h:(F a).card<=1:=eb Z (by have:=ec (m:=m) hk2;omega);rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | b'
 ·rw[h0,pow_zero];exact d
 ·rw[b',pow_one]
private lemma eh {m n k Y W:Nat}(q:n+k<=m)(t:lInt m k=lInt n k)(u:1<=Y)(h:ac m n k ((m+k)/Y)=∅):∏p∈(primesIn Y W).filter (λp=>p∣lInt m k),p=1:=by
 have o:(primesIn Y W).filter (λp=>p∣lInt m k)=∅:=by
  rw[eq_empty_iff_forall_notMem];intro p hp;simp only[primesIn,Yr,Yt]at hp;have s:ab m k 0=Ioc m (m+k):=by ext x;simp only[ab,Yr,Yt,zero_dvd_iff];omega
  have f:p∣(ab m k 0).lcm id:=by rw[s];exact hp.2
  obtain ⟨⟨j,i⟩,hji,_,_⟩:=ef q t u hp.1.2 hp.1.1.1 f;have b:=az.mp (Yu hji).1;set g:=Nat.gcd j i;have r:0< g:=Nat.gcd_pos_of_pos_left i b.1;have e:g*(j/g)=j:=Y1 (Vf j i);have c:g*(i/g)=i:=Y1 (Vg j i);have d:(j/g,i/g)∈ac m n k ((m+k)/Y):=
   b3.mpr ⟨Nat.div_pos (Y4 b.1 (Vf j i)) r,
    Y5 (a6 j g) b.2.1,
    Nat.div_pos (Y4 b.2.2.1 (Vg j i)) r,
    Nat.lt_of_mul_lt_mul_left (a:=g) (by rw[e,c];exact b.2.2.2.1),
    Nat.lt_of_mul_lt_mul_left (a:=g) (by rw[<-Vh,c,<-Vh,e];exact b.2.2.2.2.1),
    Nat.lt_of_mul_lt_mul_left (a:=g) (by rw[<-Vh,e,<-Vh,c];exact b.2.2.2.2.2),
    Nat.coprime_div_gcd_div_gcd r⟩
  rw[h]at d;exact notMem_empty _ d
 rw[o,prod_empty]
private lemma ej {a c b d:Nat}(f:1<=a)(g:Nat.Coprime a c)(k:Nat.Coprime b d)(e:(a,c)≠(b,d)):c*b≠d*a:=by
 intro heq;have h:a∣b:=g.dvd_of_dvd_mul_left ⟨d,by rw[heq,V7]⟩;have j:b∣a:=k.dvd_of_dvd_mul_left ⟨c,by rw[<-heq,V7]⟩;have m:a=b:=Nat.dvd_antisymm h j;exact e (Prod.ext m (Nat.eq_of_mul_eq_mul_right f (by rw[<-m]at heq;exact heq)))
private lemma ek {m n k a0 b0 a c:Nat}(e:1<=a0)(g:1<=a)(r:Nat.Coprime a0 b0)(o:Nat.Coprime a c)(f:(a0,b0)≠(a,c))(q:b0*m< a0*(n+k))(d:a0*n< b0*(m+k))(p:c*m< a*(n+k))(j:a*n< c*(m+k)):m*(m+k)< a0*a*k*(m+n+k):=by
 have s:0< m+k:=by
  rcases Vq (m+k) with h0 | hp;rw[h0,mul_zero]at d;omega;exact hp
 have b:∀u0 v0 u1 v1:Nat,1<=u0->v0*u1+1<=v1*u0->v1*m< u1*(n+k)->u0*n< v0*(m+k)->m*(m+k)< u0*u1*k*(m+n+k):=λu0 v0 u1 v1 hu0 hlt hva hvb=>by
  have u:u0*u1*m*n+m*(m+k)< u0*u1*(n+k)*(m+k):=
   calc _= u1*m*(u0*n)+m*(m+k):=V1
    _<=u1*m*(v0*(m+k))+m*(m+k):=aR (mL _ (Y6 hvb)) _
    _= (v0*u1+1)*(m*(m+k)):=V1
    _<=(v1*u0)*(m*(m+k)):=mR _ hlt
    _= u0*(m+k)*(v1*m):=V1
    _< u0*(m+k)*(u1*(n+k)):=Yq hva (mP hu0 s)
    _= u0*u1*(n+k)*(m+k):=V1
  have t:u0*u1*(n+k)*(m+k)=u0*u1*m*n+u0*u1*k*(m+n+k):=V1;omega
 rcases Nat.lt_or_gt_of_ne (ej e r o f) with h | h
 ·exact b a0 b0 a c e h p d
 ·have:=b a c a0 b0 g h q j
  have:a*a0*k*(m+n+k)=a0*a*k*(m+n+k):=V1
  omega
private lemma em {m n k J X a0 b0:Nat}(_hXJ:X<=J)(d:(a0,b0)∈ac m n k J)(e:a0*X*k*(m+n+k)<=m*(m+k)):(ac m n k X).erase (a0,b0)=∅:=by
 rw[eq_empty_iff_forall_notMem];intro p hp;have b:=b3.mp d;have a:=b3.mp (Ys hp);have c:=ek b.1 a.1 b.2.2.2.2.2.2 a.2.2.2.2.2.2
  (Ne.symm (mem_erase.mp hp).1) b.2.2.2.2.1 b.2.2.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1
 have:a0*p.1*k*(m+n+k)<=a0*X*k*(m+n+k):=by
  calc _= p.1*(a0*k*(m+n+k)):=V1
   _<=X*(a0*k*(m+n+k)):=mR _ a.2.1
   _= a0*X*k*(m+n+k):=V1
 dsimp only at c;omega
private lemma en {α : Type*}[DecidableEq α](n:Nat):∀(T:F α) (g w : α -> Nat) (X:Nat) (p0 pmin pmax : α),T.card=n->p0∈T->pmin∈T->pmax∈T->(∀x∈T,g pmin<=g x)->(∀x∈T,g x<=g pmax)->(∀u∈T,∀v∈T,u≠v->g u≠g v)->(∀u∈T,∀v∈T,g u< g v->w u<=X*(g v-g u)/\w v<=X*(g v-g u))->∑x∈T.erase p0,w x<=X*(g pmax-g pmin):=by
 induction n with
 | zero=>intro T _ _ _ p0 _ _ hc hp0;rw[card_eq_zero.mp hc]at hp0;exact (notMem_empty _ hp0).elim
 | succ n ih =>
  intro T g w X p0 pmin pmax hc hp0 hpmin hpmax hmin hmax hinj hstep;rcases Vq n with rfl | hnp
  ·have t:T.erase p0=∅:=card_eq_zero.mp (by rw[card_erase_of_mem hp0,hc]);rw[t,sum_empty];exact Vr _
  ·by_cases c:p0=pmax
   ·have d:p0≠pmin:=by
     intro heq;have z:2<=T.card:=Z;obtain ⟨y,hyT,hyp0⟩:=exists_mem_ne (Z:1< T.card) p0;have D:=hmin y hyT;have A:=hmax y hyT;rw[<-c,heq]at A;exact hinj y hyT pmin hpmin (by rwa[<-heq]) Z
    set T':=T.erase pmin;have hc':T'.card=n:=by rw[card_erase_of_mem hpmin,hc];omega
    obtain ⟨a',ha',hmin'⟩:=exists_min_image T' g (card_pos.mp Z);have m:=Ys ha';have q:g pmin< g a':=lt_of_le_of_ne (hmin a' m)
     (hinj pmin hpmin a' m (Ne.symm (mem_erase.mp ha').1))
    have r:w pmin<=X*(g a'-g pmin):=(hstep pmin hpmin a' m q).1;have p:=ih T' g w X p0 a' pmax hc'
     (mem_erase.mpr ⟨d,hp0⟩) ha'
     (mem_erase.mpr ⟨by rwa[<-c],hpmax⟩)
     hmin' (λx hx=>hmax x (Ys hx))
     (λu hu v hv=>hinj u (Ys hu) v (Ys hv))
     (λu hu v hv=>hstep u (Ys hu) v (Ys hv))
    have j:T.erase p0=insert pmin (T'.erase p0):=by
     ext x;simp only[T',mem_erase,mem_insert];constructor
     ·rintro ⟨hx0,hxT⟩;by_cases o:x=pmin;exact Or.inl o;exact Or.inr ⟨hx0,o,hxT⟩
     ·rintro (rfl | ⟨hx0,_,hxT⟩);exact ⟨Ne.symm d,hpmin⟩;exact ⟨hx0,hxT⟩
    have e:pmin ∉ T'.erase p0:=λh=>(mem_erase.mp (Ys h)).1 rfl
    rw[j,sum_insert e];have C:g a'<=g pmax:=hmax a' m
    calc w pmin+∑x∈T'.erase p0,w x<=X*(g a'-g pmin)+X*(g pmax-g a'):=aA r p
     _= X*((g a'-g pmin)+(g pmax-g a')):=V1
     _= X*(g pmax-g pmin):=by congr 1;omega
   ·set T':=T.erase pmax;have hc':T'.card=n:=by rw[card_erase_of_mem hpmax,hc];omega
    obtain ⟨b',hb',hmax'⟩:=exists_max_image T' g (card_pos.mp Z);have f:=Ys hb';have q:g b'< g pmax:=lt_of_le_of_ne (hmax b' f)
     (hinj b' f pmax hpmax (mem_erase.mp hb').1)
    have s:w pmax<=X*(g pmax-g b'):=(hstep b' f pmax hpmax q).2;have k:pmin≠pmax:=λheq=>by
     have:=hmin b' f;rw[heq]at this;omega
    have p:=ih T' g w X p0 pmin b' hc'
     (mem_erase.mpr ⟨c,hp0⟩)
     (mem_erase.mpr ⟨k,hpmin⟩) hb'
     (λx hx=>hmin x (Ys hx)) hmax'
     (λu hu v hv=>hinj u (Ys hu) v (Ys hv))
     (λu hu v hv=>hstep u (Ys hu) v (Ys hv))
    have j:T.erase p0=insert pmax (T'.erase p0):=by
     ext x;simp only[T',mem_erase,mem_insert];constructor
     ·rintro ⟨hx0,hxT⟩;by_cases o:x=pmax;exact Or.inl o;exact Or.inr ⟨hx0,o,hxT⟩
     ·rintro (rfl | ⟨hx0,_,hxT⟩);exact ⟨Ne.symm c,hpmax⟩;exact ⟨hx0,hxT⟩
    have e:pmax ∉ T'.erase p0:=λh=>(mem_erase.mp (Ys h)).1 rfl
    rw[j,sum_insert e];have B:g pmin<=g b':=hmin b' f
    calc w pmax+∑x∈T'.erase p0,w x<=X*(g pmax-g b')+X*(g b'-g pmin):=aA s p
     _= X*((g pmax-g b')+(g b'-g pmin)):=V1
     _= X*(g pmax-g pmin):=by congr 1;omega
private lemma ep {m n k J X a0 b0 K:Nat}(L:X<=J)(N:(a0,b0)∈ac m n k J)(y:∀p∈ac m n k J,a0<=p.1):m*(m+k)*∑p∈(ac m n k X).erase (a0,b0),(K/p.1)<=X*K*k*(m+n+k):=by
 by_cases A:a0<=X
 ·set R:=ac m n k X;have f:(a0,b0)∈R:=by
   have G:=b3.mp N;exact b3.mpr ⟨G.1,A,G.2.2⟩
  have d:R.Nonempty:=⟨(a0,b0),f⟩;set M:=R.lcm Prod.fst
  have s:0< M:=Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr λp hp =>
   Y3 (b3.mp hp).1)
  have e:∀p∈R,p.1*(M/p.1)=M:=λp hp=>Y1 (dvd_lcm hp)
  set g:Nat × Nat->Nat:=λp=>p.2*(M/p.1)
  set w:Nat × Nat->Nat:=λp=>M/p.1
  have b:∀u∈R,∀v∈R,u.2*v.1+1<=v.2*u.1->g u< g v/\w u<=X*(g v-g u)/\w v<=X*(g v-g u):=λu hu v hv hlt=>by
   have hu':=b3.mp hu;have hv':=b3.mp hv;have O:u.1*v.1*g u=u.2*v.1*M:=by
    calc _= u.2*v.1*(u.1*(M/u.1)):=V1
     _= u.2*v.1*M:=by rw[e u hu]
   have E:u.1*v.1*g v=v.2*u.1*M:=by
    calc _= v.2*u.1*(v.1*(M/v.1)):=V1
     _= v.2*u.1*M:=by rw[e v hv]
   have S:u.1*v.1*g u+M<=u.1*v.1*g v:=by
    rw[O,E]
    calc u.2*v.1*M+M=(u.2*v.1+1)*M:=V1
     _<=v.2*u.1*M:=mR M hlt
   have j:g u< g v:=Nat.lt_of_mul_lt_mul_left (a:=u.1*v.1) Z;have o:M<=u.1*v.1*(g v-g u):=by rw[Vb];omega
   have H:w u<=X*(g v-g u):=by
    apply a3 _ hu'.1
    calc u.1*w u=M:=e u hu
     _<=u.1*v.1*(g v-g u):=o
     _= u.1*(v.1*(g v-g u)):=V1
     _<=u.1*(X*(g v-g u)):=mL _ (mR _ hv'.2.1)
   have I:w v<=X*(g v-g u):=by
    apply a3 _ hv'.1
    calc v.1*w v=M:=e v hv
     _<=u.1*v.1*(g v-g u):=o
     _= v.1*(u.1*(g v-g u)):=V1
     _<=v.1*(X*(g v-g u)):=mL _ (mR _ hu'.2.1)
   exact ⟨j,H,I⟩
  have B:∀u∈R,∀v∈R,u≠v->g u≠g v:=λu hu v hv d'=>by
   have hu':=b3.mp hu;have hv':=b3.mp hv;rcases Nat.lt_or_gt_of_ne (ej hu'.1 hu'.2.2.2.2.2.2 hv'.2.2.2.2.2.2 d') with h | h
   ·exact Nat.ne_of_lt (b u hu v hv h).1
   ·exact Y3 (b v hv u hu h).1
  have r:∀u∈R,∀v∈R,g u< g v->w u<=X*(g v-g u)/\w v<=X*(g v-g u):=λu hu v hv j=>by
   have hu':=b3.mp hu;have hv':=b3.mp hv;have d':u≠v:=λheq=>by subst heq;omega
   rcases Nat.lt_or_gt_of_ne (ej hu'.1 hu'.2.2.2.2.2.2 hv'.2.2.2.2.2.2 d') with h | h
   ·exact (b u hu v hv h).2
   ·have:=(b v hv u hu h).1;omega
  obtain ⟨pmin,hpmin,hmin_g⟩:=exists_min_image R g d;obtain ⟨pmax,hpmax,hmax_g⟩:=exists_max_image R g d;have q:=en R.card R g w X (a0,b0) pmin pmax
   rfl f hpmin hpmax hmin_g hmax_g B r
  have C:M*n<=(m+k)*g pmin:=
   calc _= pmin.1*(M/pmin.1)*n:=by rw[e pmin hpmin]
    _= pmin.1*n*(M/pmin.1):=V1
    _<=pmin.2*(m+k)*(M/pmin.1):=mR _ (Y6 (b3.mp hpmin).2.2.2.2.2.1)
    _= (m+k)*g pmin:=V1
  have P:m*g pmax<=M*(n+k):=
   calc _= pmax.2*m*(M/pmax.1):=V1
    _<=pmax.1*(n+k)*(M/pmax.1):=mR _ (Y6 (b3.mp hpmax).2.2.2.2.1)
    _= pmax.1*(M/pmax.1)*(n+k):=V1
    _= M*(n+k):=by rw[e pmax hpmax]
  have c:m*(m+k)*(g pmax-g pmin)<=k*(m+n+k)*M:=by
   have t:g pmin<=g pmax:=hmin_g pmax hpmax;have T:m*(m+k)*(g pmax-g pmin)+m*(M*n)<=(m+k)*(M*(n+k)):=
    calc _<=m*(m+k)*(g pmax-g pmin)+m*((m+k)*g pmin):=
          aL (mL m C) _
     _= m*(m+k)*((g pmax-g pmin)+g pmin):=V1
     _= (m+k)*(m*g pmax):=by rw[Yi t];ring
     _<=(m+k)*(M*(n+k)):=mL _ P
   have Q:(m+k)*(M*(n+k))=m*(M*n)+k*(m+n+k)*M:=V1;omega
  have z:M*∑p∈R.erase (a0,b0),(K/p.1)<=K*∑p∈R.erase (a0,b0),w p:=by
   rw[Ym,Ym];refine a7 λp hp=>?_
   have D:=Ys hp
   calc M*(K/p.1)=(p.1*(M/p.1))*(K/p.1):=by rw[e p D]
    _= (p.1*(K/p.1))*w p:=V1
    _<=K*w p:=mR _ (a5 K p.1)
  apply a4 _ s
  calc m*(m+k)*(∑p∈R.erase (a0,b0),(K/p.1))*M=m*(m+k)*(M*∑p∈R.erase (a0,b0),(K/p.1)):=V1
   _<=m*(m+k)*(K*∑p∈R.erase (a0,b0),w p):=mL _ z
   _<=m*(m+k)*(K*(X*(g pmax-g pmin))):=mL _ (mL K q)
   _= X*K*(m*(m+k)*(g pmax-g pmin)):=V1
   _<=X*K*(k*(m+n+k)*M):=mL _ c
   _= X*K*k*(m+n+k)*M:=V1
 ·have x:ac m n k X=∅:=eq_empty_iff_forall_notMem.mpr λp hp=>by
   have:=y p (b4 L hp);have:=(b3.mp hp).2.1;omega
  rw[x];simp
private lemma er {m n k J j i:Nat}(e:(j,i)∈ap m n k J):(j/Nat.gcd j i,i/Nat.gcd j i)∈ac m n k (J/Nat.gcd j i):=by
 have h:=az.mp e;set g:=Nat.gcd j i;have d:0< g:=Nat.gcd_pos_of_pos_left i h.1;have c:g*(j/g)=j:=Y1 (Vf j i);have b:g*(i/g)=i:=Y1 (Vg j i)
 refine b3.mpr ⟨Nat.div_pos (Y4 h.1 (Vf j i)) d,
  Yk h.2.1,Nat.div_pos (Y4 h.2.2.1 (Vg j i)) d,
  Nat.lt_of_mul_lt_mul_left (a:=g) (by rw[c,b];exact h.2.2.2.1),
  Nat.lt_of_mul_lt_mul_left (a:=g) (by rw[<-Vh,b,<-Vh,c];exact h.2.2.2.2.1),
  Nat.lt_of_mul_lt_mul_left (a:=g) (by rw[<-Vh,c,<-Vh,b];exact h.2.2.2.2.2),
  Nat.coprime_div_gcd_div_gcd d⟩
private lemma es {m n k J J1 a0 b0:Nat}(j:J1<=J)(s:(a0,b0)∈ac m n k J)(e:∀p∈ac m n k J,a0<=p.1):m*(m+k)*(ae m n k J1 a0 b0).card<=J1^2*k*(m+n+k):=by
 set S:=ae m n k J1 a0 b0;set R:=(ac m n k J1).erase (a0,b0);let c:Nat × Nat->Nat × Nat:=λp=>(p.1/Nat.gcd p.1 p.2,p.2/Nat.gcd p.1 p.2)
 have d:∀p∈S,c p∈R:=λp hp=>by
  have ⟨a,hne⟩:=Yu hp;exact mem_erase.mpr ⟨hne,b4 (a6 J1 _) (er a)⟩
 have b:S.card<=∑r∈R,(J1/r.1):=by
  rw[card_eq_sum_card_fiberwise d];refine a7 λr hr=>?_
  have hr':=b3.mp (Ys hr);have g:(S.filter (λp=>c p=r)).card<=(Icc 1 (J1/r.1)).card:=by
   have h:Set.InjOn (λp:Nat × Nat=>Nat.gcd p.1 p.2) (S.filter (λp=>c p=r):Set (Nat × Nat)):=λp hp q hq hgcd=>by
    have hp':=(Yu (mem_coe.mp hp)).2;have hq':=(Yu (mem_coe.mp hq)).2;dsimp only[c]at hp' hq';dsimp only at hgcd;have t:p.1/Nat.gcd p.1 p.2=q.1/Nat.gcd q.1 q.2:=(congrArg Prod.fst hp').trans (congrArg Prod.fst hq').symm;have u:p.1=q.1:=by rw[<-Y1 (Vf p.1 p.2),<-Y1 (Vf q.1 q.2),t,hgcd]
    have o:p.2/Nat.gcd p.1 p.2=q.2/Nat.gcd q.1 q.2:=(congrArg Prod.snd hp').trans (congrArg Prod.snd hq').symm;have v:p.2=q.2:=by rw[<-Y1 (Vg p.1 p.2),<-Y1 (Vg q.1 q.2),o,hgcd]
    exact Prod.ext u v
   rw[<-card_image_of_injOn h];refine Y9 (image_subset_iff.mpr λp hp=>?_);have ⟨hpS,hpr⟩:=Yu hp;have a:=az.mp (Yu hpS).1;refine Y0 ⟨Nat.gcd_pos_of_pos_left p.2 a.1,(Y2 hr'.1).mpr ?_⟩;have f:p.1/Nat.gcd p.1 p.2=r.1:=congrArg Prod.fst hpr;rw[<-f,Y1 (Vf p.1 p.2)];exact a.2.1
  simpa [Nat.card_Icc] using g
 calc m*(m+k)*S.card<=m*(m+k)*∑r∈R,(J1/r.1):=mL _ b
  _<=J1*J1*k*(m+n+k):=ep j s e
  _= J1^2*k*(m+n+k):=V1
private lemma et (m n k J a0 b0 g:Nat)(c:1<=g):(ae m n k J a0 b0).filter (λp=>Nat.gcd p.1 p.2=g)=((ac m n k (J/g)).erase (a0,b0)).image (λp=>(g*p.1,g*p.2)):=by
 ext ⟨j,i⟩;simp only[ae,Yr,mem_image,mem_erase,Prod.mk.injEq]
 constructor
 ·rintro ⟨⟨hp,hsec⟩,rfl⟩
  exact ⟨(j/Nat.gcd j i,i/Nat.gcd j i),⟨hsec,er hp⟩,
   Y1 (Vf j i),Y1 (Vg j i)⟩
 ·rintro ⟨⟨a,b⟩,⟨hne,hred⟩,rfl,rfl⟩
  have d:=b3.mp hred;have e:Nat.gcd (g*a) (g*b)=g:=by rw[Nat.gcd_mul_left,d.2.2.2.2.2.2.gcd_eq_one,mul_one]
  refine ⟨⟨az.mpr ⟨mP c d.1,
   Y5 (mL g d.2.1) (a5 J g),mP c d.2.2.1,
   Yq d.2.2.2.1 c,
   by rw[Vh,Vh];exact Yq d.2.2.2.2.1 c,
   by rw[Vh,Vh];exact Yq d.2.2.2.2.2.1 c⟩,?_⟩,e⟩
  rw[e,Nat.mul_div_cancel_left a c,Nat.mul_div_cancel_left b c];exact hne
private lemma eu {m n k J J1 a0 b0 K G:Nat}(o:J1<=J)(j:(a0,b0)∈ac m n k J)(d:∀p∈ac m n k J,a0<=p.1)(s:∀g,G< g->g<=J1->(ac m n k (J1/g)).erase (a0,b0)=∅):m*(m+k)*∑p∈ae m n k J1 a0 b0,(K/p.1)<=(∑g∈Icc 1 G,(J1/g)*(K/g))*k*(m+n+k):=by
 set S:=ae m n k J1 a0 b0;have a:∀p∈S,Nat.gcd p.1 p.2∈Icc 1 J1:=λp hp=>by
  have h:=az.mp (Yu hp).1;exact Y0 ⟨Nat.gcd_pos_of_pos_left p.2 h.1,Y5 (Nat.gcd_le_left p.2 h.1) h.2.1⟩
 rw[<-sum_fiberwise_of_maps_to a,Ym];have b:∀g∈Icc 1 J1,m*(m+k)*∑p∈S.filter (λp=>Nat.gcd p.1 p.2=g),(K/p.1)<=if g<=G then (J1/g)*(K/g)*k*(m+n+k) else 0:=λg hg=>by
  have hg':=Yy hg;rw[et m n k J1 a0 b0 g hg'.1];have f:Set.InjOn (λp:Nat × Nat=>(g*p.1,g*p.2)) (((ac m n k (J1/g)).erase (a0,b0)):Set (Nat × Nat)):=λp _ q _ hpq=>by
   simp only[Prod.mk.injEq]at hpq;exact Prod.ext (Yg hg'.1 hpq.1) (Yg hg'.1 hpq.2)
  rw[Finset.sum_image (λp hp q hq hpq=>f hp hq hpq)];by_cases c:g<=G
  ·rw[if_pos c];have e:∑r∈(ac m n k (J1/g)).erase (a0,b0),(K/(g*r.1))=∑r∈(ac m n k (J1/g)).erase (a0,b0),((K/g)/r.1):=Yo λr _=>(V9 K g r.1).symm
   rw[e];exact ep (Y5 (a6 J1 g) o) j d
  ·rw[if_neg c,s g Z hg'.2];simp
 calc ∑g∈Icc 1 J1,m*(m+k)*∑p∈S.filter (λp=>Nat.gcd p.1 p.2=g),(K/p.1)<=∑g∈Icc 1 J1,(if g<=G then (J1/g)*(K/g)*k*(m+n+k) else 0):=
       a7 b
  _<=∑g∈Icc 1 G,(J1/g)*(K/g)*k*(m+n+k):=by
    rw[sum_ite,sum_const_zero,add_zero];exact Y8 λg hg=>by
     have hg':=Yu hg;have:=Yy hg'.1;exact Y0 ⟨this.1,hg'.2⟩
  _= (∑g∈Icc 1 G,(J1/g)*(K/g))*k*(m+n+k):=by rw[sum_mul,sum_mul]
private lemma ev (J K G:Nat)(a:1<=G):(J/(G+1))*(K/(G+1))+(J*K)/(G+1)<=(J*K)/G:=by
 rw[Y2 a];apply a3 _ (Vt G);have b:(G+1)*((J/(G+1))*(K/(G+1))*G)<=J*K:=
  calc _= G*(J/(G+1))*((G+1)*(K/(G+1))):=V1
   _<=(G+1)*(J/(G+1))*((G+1)*(K/(G+1))):=mR _ (mR _ (Vs G))
   _<=J*K:=mM (a5 J (G+1)) (a5 K (G+1))
 have c:(G+1)*((J*K)/(G+1)*G)<=G*(J*K):=
  calc _= G*((G+1)*((J*K)/(G+1))):=V1
   _<=G*(J*K):=mL G (a5 _ _)
 calc (G+1)*(((J/(G+1))*(K/(G+1))+(J*K)/(G+1))*G)=(G+1)*((J/(G+1))*(K/(G+1))*G)+(G+1)*((J*K)/(G+1)*G):=V1
  _<=J*K+G*(J*K):=aA b c
  _= (G+1)*(J*K):=V1
private lemma ew (J K G:Nat)(b:5<=G):(∑g∈Icc 6 G,(J/g)*(K/g))+(J*K)/G<=(J*K)/5:=by
 induction G,b using Nat.le_induction with
 | base=>simp
 | succ G b ih =>
  have a:Icc 6 (G+1)=insert (G+1) (Icc 6 G):=by ext x;simp only[mem_Icc,mem_insert];omega
  rw[a,sum_insert (by simp)];have c:=ev J K G Z;omega
private lemma ex (J K d:Nat):d^2*((J/d)*(K/d))<=J*K:=
 calc _= (d*(J/d))*(d*(K/d)):=V1
  _<=J*K:=mM (a5 J d) (a5 K d)
private lemma ey (J K:Nat):36*(∑g∈Icc 1 3,(J/g)*(K/g))<=49*(J*K):=by
 have a:Icc 1 3={1,2,3}:=V0;rw[a,sum_insert V0,sum_pair V0];simp only[Vi];have b:=ex J K 2;have c:=ex J K 3;omega
private lemma ez (J K:Nat):144*(∑g∈Icc 1 4,(J/g)*(K/g))<=205*(J*K):=by
 have a:Icc 1 4={1,2,3,4}:=V0;rw[a,sum_insert V0,sum_insert V0,sum_pair V0];simp only[Vi];have b:=ex J K 2;have c:=ex J K 3;have d:=ex J K 4;omega
private lemma f0 (J K:Nat):3600*(∑g∈Icc 1 5,(J/g)*(K/g))<=5269*(J*K):=by
 have a:Icc 1 5={1,2,3,4,5}:=V0;rw[a,sum_insert V0,sum_insert V0,sum_insert V0,sum_pair V0];simp only[Vi];have b:=ex J K 2;have c:=ex J K 3;have d:=ex J K 4;have e:=ex J K 5;omega
private lemma f1 (J K G:Nat):3*(∑g∈Icc 1 G,(J/g)*(K/g))<=5*(J*K):=by
 have a:∑g∈Icc 1 G,(J/g)*(K/g)<=(∑g∈Icc 1 5,(J/g)*(K/g))+(J*K)/5:=by
  by_cases d:G<=5
  ·exact Y5 (Y8 λx hx=>by
    have:=Yy hx;exact Y0 ⟨this.1,Z⟩) (Ve _ _)
  ·have c:Icc 1 G=Icc 1 5 ∪ Icc 6 G:=by
    ext x;simp only[mem_Icc,mem_union];omega
   rw[c,sum_union (disjoint_left.mpr λx hx hy=>by simp at hx hy;omega)];exact aL (Y5 (Ve _ _) (ew J K G Z)) _
 have b:Icc 1 5={1,2,3,4,5}:=V0;rw[b,sum_insert V0,sum_insert V0,sum_insert V0,sum_pair V0]at a;simp only[Vi]at a;have e:=ex J K 2;have k:=ex J K 3;have h:=ex J K 4;have j:=ex J K 5;have f:5*((J*K)/5)<=J*K:=a5 (J*K) 5;omega
private lemma f2 {m n k J J1 a0 b0 K:Nat}(b:J1<=J)(c:(a0,b0)∈ac m n k J)(a:∀p∈ac m n k J,a0<=p.1):3*(m*(m+k)*∑p∈ae m n k J1 a0 b0,(K/p.1))<=5*J1*K*k*(m+n+k):=by
 have h:=eu (G:=J1) (K:=K) b c a (λg h1 h2=>Z)
 calc _<=3*((∑g∈Icc 1 J1,(J1/g)*(K/g))*k*(m+n+k)):=mL 3 h
  _= (3*∑g∈Icc 1 J1,(J1/g)*(K/g))*(k*(m+n+k)):=V1
  _<=(5*(J1*K))*(k*(m+n+k)):=mR _ (f1 J1 K J1)
  _= 5*J1*K*k*(m+n+k):=V1
private lemma f3 {m n k a0 b0:Nat}(e:1<=a0)(c:1<=b0)(b:Nat.Coprime a0 b0)(d:lInt m k=lInt n k)(g:b0*m< a0*(n+k))(f:a0*n< b0*(m+k)):(ab m k a0).lcm id∣aa ((a0+b0)*k):=by
 have h:=e3 (lo:=m) (hi:=m+k) (W:=(a0+b0)*k)
  e c b d (le_max_left _ _) (min_le_left _ _)
  (by have:b0*(m+k)=b0*m+b0*k:=V1
      have:a0*(n+k)=a0*n+a0*k:=V1
      have:(a0+b0)*k=a0*k+b0*k:=V1
      omega)
  (by have:b0*(m+k)=b0*m+b0*k:=V1
      have:a0*(n+k)=a0*n+a0*k:=V1
      have:(a0+b0)*k=a0*k+b0*k:=V1
      omega)
 dsimp only at h;have a:(Ioc m (m+k)) \ ((Ioc m (m+k)).filter (λx=>a0∣x))=ab m k a0:=by ext x;simp only[ab,mem_sdiff,Yr];tauto
 rwa[a]at h
private lemma f5 {m k a0:Nat}(c:1<=a0)(f:1<=k):(m/k)^(k-k/a0)<=(m+1)*(ab m k a0).lcm id:=by
 set S:=ab m k a0;set q:=k/a0;have a:0< S.lcm id:=ag λx hx=>af (Yu hx).1
 have b:∏x∈S,x<=k^(k-q)*S.lcm id:=by
  have e:=Y4 (mP (V8 k) a) (dz m k a0 c)
  exact a3 (Y5 e (by
   calc k !*S.lcm id<=q !*k^(k-q)*S.lcm id:=mR _ (e2 (a6 k a0))
    _= q !*(k^(k-q)*S.lcm id):=V1)) (V8 q)
 have d:(m+1)^(k-q)<=(m+1)*∏x∈S,x:=by
  have g:(m+1)^S.card<=∏x∈S,x:=
   calc _= ∏_x∈S,(m+1):=by simp
    _<=∏x∈S,x:=a8 λx hx=>by have:=Yw (Yu hx).1;omega
  calc (m+1)^(k-q)<=(m+1)^(S.card+1):=pR Z (e1 m k a0 c)
   _= (m+1)*(m+1)^S.card:=by rw[pow_succ']
   _<=(m+1)*∏x∈S,x:=mL _ g
 apply a3 _ (pP f (n:=k-q))
 calc k^(k-q)*(m/k)^(k-q)=(k*(m/k))^(k-q):=by rw[V6]
  _<=(m+1)^(k-q):=pL (Y5 (a5 m k) (Vs m)) _
  _<=(m+1)*∏x∈S,x:=d
  _<=(m+1)*(k^(k-q)*S.lcm id):=mL _ b
  _= k^(k-q)*((m+1)*S.lcm id):=V1
private lemma f6 {m k:Nat}(c:1<=k):(m/k)^k<=lInt m k:=by
 have h:=(dy (m:=m) (k:=k) (a0:=1) (lo:=m) (hi:=m)
  V2 V2 V2 (Ve m k)).2
 have b:(Ioc m m).filter (λx=>1∣x)=∅:=by simp
 rw[Nat.sub_self,Nat.zero_div,Nat.factorial_zero,one_mul,b,sdiff_empty]at h;have a:a9 m k<=k^k*lInt m k:=Y5 (Y4 (mP (V8 k) (ak m k)) h) (mR _ (c6 k k V2));apply a3 _ (pP c (n:=k))
 calc k^k*(m/k)^k=(k*(m/k))^k:=by rw[V6]
  _<=m^k:=pL (a5 m k) k
  _= ∏_x∈Ioc m (m+k),m:=by simp [Nat.card_Ioc]
  _<=a9 m k:=a8 λx hx=>Y6 (Yw hx).1
  _<=k^k*lInt m k:=a
private lemma f7 {m k a0:Nat}(w:2<=a0)(t:6<=k)(v:324*k<=m):let q:=k/a0
  2^(1950*(k-q)) <=
   (3*(m+1)*k)^200*2^(34*q)*(a0^200)^q*((ab m k a0).lcm id)^200:=by
 intro q;set S:=ab m k a0;have a:q<=k:=a6 k a0;have d:0< S.lcm id:=ag λx hx=>af (Yu hx).1
 have b:=Y4 (mP (V8 k) d) (dz m k a0 Z);have c:k<=a0*(q+1):=Y6 (Yc k (Z:0< a0));have h:k^q<=3*(3*a0)^q*q !:=
  calc _<=(a0*(q+1))^q:=pL c q
   _= a0^q*(q+1)^q:=V6 _ _ _
   _<=a0^q*(3*q^q):=mL _ (du q)
   _= 3*a0^q*q^q:=V1
   _<=3*a0^q*(3^q*q !):=mL _ (dv q)
   _= 3*(3*a0)^q*q !:=by rw[V6];ring
 have g:8^k*(∏x∈S,x)<=3*k*(3*a0)^q*3^k*k^(k-q)*S.lcm id:=by
  apply a4 _ (pP (Z:0< k) (n:=q))
  have p:k^k=k^(k-q)*k^q:=by rw[<-V5,Yi a]
  calc 8^k*(∏x∈S,x)*k^q=8^k*k^q*(∏x∈S,x):=V1
   _<=8^k*(3*(3*a0)^q*q !)*(∏x∈S,x):=mR _ (mL _ h)
   _= 3*(3*a0)^q*8^k*(q !*(∏x∈S,x)):=V1
   _<=3*(3*a0)^q*8^k*(k !*S.lcm id):=mL _ b
   _= 3*(3*a0)^q*(8^k*k !)*S.lcm id:=V1
   _<=3*(3*a0)^q*((3*k)^k*k)*S.lcm id:=mR _ (mL _ (dr t))
   _= 3*k*(3*a0)^q*3^k*k^(k-q)*S.lcm id*k^q:=by rw[V6 3 k,p];ring
 have e:(324*k)^(k-q)<=(m+1)*∏x∈S,x:=by
  have u:(m+1)^S.card<=∏x∈S,x:=
   calc _= ∏_x∈S,(m+1):=by simp
    _<=∏x∈S,x:=a8 λx hx=>by have:=Yw (Yu hx).1;omega
  calc (324*k)^(k-q)<=(m+1)^(k-q):=pL Z _
   _<=(m+1)^(S.card+1):=pR Z (e1 m k a0 Z)
   _= (m+1)*(m+1)^S.card:=by rw[pow_succ']
   _<=(m+1)*∏x∈S,x:=mL _ u
 have r:864^(k-q)*8^q<=3*(m+1)*k*9^q*a0^q*S.lcm id:=by
  apply a3 _ (pP (V0:0< 3) (n:=k-q))
  apply a4 _ (pP (Z:0< k) (n:=k-q))
  have j:8^k=8^(k-q)*8^q:=by rw[<-V5,Yi a]
  have s:3^k=3^(k-q)*3^q:=by rw[<-V5,Yi a]
  calc 3^(k-q)*(864^(k-q)*8^q)*k^(k-q)=(3*864)^(k-q)*8^q*k^(k-q):=by rw[V6];ring
   _= (8*324)^(k-q)*8^q*k^(k-q):=rfl
   _= 8^k*(324*k)^(k-q):=by rw[j,V6,V6];ring
   _<=8^k*((m+1)*∏x∈S,x):=mL _ e
   _= (m+1)*(8^k*∏x∈S,x):=V1
   _<=(m+1)*(3*k*(3*a0)^q*3^k*k^(k-q)*S.lcm id):=mL _ g
   _= 3^(k-q)*(3*(m+1)*k*(3*3)^q*a0^q*S.lcm id)*k^(k-q):=by rw[s,V6,V6];ring
 have f:=pL r 200;have o:(3*(m+1)*k*9^q*a0^q*S.lcm id)^200=(9^200)^q*((3*(m+1)*k)^200*(a0^200)^q*(S.lcm id)^200):=by
  rw[V6,V6,V6,<-V4 9,<-V4 a0,V7 q 200,V4 9,V4 a0]
  generalize (3*(m+1)*k)^200=A;ring
 apply a3 _ (pP (pP (V0:0< 8) (n:=200)) (n:=q))
 calc (8^200)^q*2^(1950*(k-q))=2^(1950*(k-q))*(8^200)^q:=V7 _ _
  _<=(864^200)^(k-q)*(8^200)^q:=mR _ (bh (k-q))
  _= (864^(k-q)*8^q)^200:=by rw[V6,<-V4,<-V4,<-V4,<-V4,V7 (k-q) 200,V7 q 200]
  _<=(3*(m+1)*k*9^q*a0^q*S.lcm id)^200:=f
  _= (9^200)^q*((3*(m+1)*k)^200*(a0^200)^q*(S.lcm id)^200):=o
  _<=(8^200*2^34)^q*((3*(m+1)*k)^200*(a0^200)^q*(S.lcm id)^200):=mR _ (pL bj q)
  _= (8^200)^q*((3*(m+1)*k)^200*2^(34*q)*(a0^200)^q*(S.lcm id)^200):=by
    rw[V6 (8^200),<-V4 2 34 q]
    generalize (3*(m+1)*k)^200=A;ring
private lemma f8 {m k:Nat}(b:K_QUAD<=k)(d:C_den*m<=C_num*k^2*(Nat.log 2 k)^2):(3*(m+1)*k)^200<=2^k:=by
 set L:=Nat.log 2 k;have h:4096<=L:=bm b;have e:=bp b;have a:m+1< 2^(3*L+10):=lt_of_le_of_lt Z (lt_of_lt_of_le (b8 (m+k)) (V3 (bx b d)));have c:3*(m+1)*k< 2^(4*L+13):=
  calc _< 2^2*2^(3*L+10)*2^(L+1):=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt V0 a) (b8 k)
   _= 2^(4*L+13):=by rw[<-V5,<-V5];congr 1;omega
 have f:=bt L Z;have:L<=L^7:=Nat.le_self_pow V0 L;have g:2^L<=k:=b7 k e
 calc _<=(2^(4*L+13))^200:=pL (Y6 c) 200
  _= 2^(200*(4*L+13)):=by rw[<-V4,V7]
  _<=2^k:=V3 Z
private lemma f9 {m k:Nat}(a:K_QUAD<=k)(b:C_den*m<=C_num*k^2*(Nat.log 2 k)^2):(m+1)^200<=2^k:=
 have c:=bp a
 Y5 (pL (by nlinarith:m+1<=3*(m+1)*k) 200) (f8 a b)
private lemma fa {m n k Y a0 b0:Nat}(f:n+k<=m)(e:0< m)(c:(a0,b0)∈ac m n k ((m+k)/Y))(a:∀p∈ac m n k ((m+k)/Y),a0<=p.1):Y^2*(ae m n k ((m+k)/Y) a0 b0).card<=2*(m+k)*k:=by
 set J:=(m+k)/Y;have d:J*Y<=m+k:=by rw[V7];exact a5 (m+k) Y
 have b:m+n+k<=2*m:=Z;apply a3 _ (mP e (Z:0< m+k))
 calc m*(m+k)*(Y^2*(ae m n k J a0 b0).card)=Y^2*(m*(m+k)*(ae m n k J a0 b0).card):=V1
  _<=Y^2*(J^2*k*(m+n+k)):=mL _ (es V2 c a)
  _= (J*Y)^2*k*(m+n+k):=by rw[V6];ring
  _<=(m+k)^2*k*(2*m):=mM (mR k (pL d 2)) b
  _= m*(m+k)*(2*(m+k)*k):=V1
private lemma fb {m n k Y J1 a0 b0 a b:Nat}(g:n+k<=m)(f:0< m)(e:J1<=(m+k)/Y)(h:b*(m*(m+k)*∑p∈ae m n k J1 a0 b0,(k/p.1))<=a*J1*k*k*(m+n+k)):Y*(b*∑p∈ae m n k J1 a0 b0,(k/p.1))<=2*a*k^2:=by
 have d:J1*Y<=m+k:=Y5 (mR Y e) (by rw[V7];exact a5 (m+k) Y);have c:m+n+k<=2*m:=Z;apply a3 _ (mP f (Z:0< m+k))
 calc m*(m+k)*(Y*(b*∑p∈ae m n k J1 a0 b0,(k/p.1)))=Y*(b*(m*(m+k)*∑p∈ae m n k J1 a0 b0,(k/p.1))):=V1
  _<=Y*(a*J1*k*k*(m+n+k)):=mL Y h
  _= a*(J1*Y)*k^2*(m+n+k):=V1
  _<=a*(m+k)*k^2*(2*m):=mM (mR _ (mL a d)) c
  _= m*(m+k)*(2*a*k^2):=V1
private lemma fc {S:F Nat}{m k Y:Nat}(o:K_QUAD<=k)(hhi:C_den*m<=C_num*k^2*(Nat.log 2 k)^2)(I:S⊆Ioc m (m+k))(y:k/Nat.log 2 k<=Y)(u:2^40<=Y):(S.lcm id)^200<=2^(323*Y+k)*(∏p∈(primesIn Y (m+k)).filter (λp=>p∣S.lcm id),p)^200:=by
 set L:=Nat.log 2 k;set Q:=k/L;set W:=m+k;set a:=2^(Nat.log 2 W/3+1);have G:4096<=L:=bm o;have A:=bp o;have q:2^L<=k:=b7 k A;have d:2^40<=Q:=bw o;have f:1<=Q:=Y5 (Vd 40 2 V0) d;have H:=e9 I f y Z;have e:=bx o hhi;have c:W<=k^2*L^2:=by
  have E:50*m<=k^2*L^2:=by unfold C_den C_num at hhi;rw[one_mul]at hhi;exact hhi
  have:50*k<=k^2*L^2:=
   calc _= k*50:=V1
    _<=k*(k*L^2):=mL k (by nlinarith)
    _= k^2*L^2:=V1
  omega
 have v:Nat.log 2 W<=2*L+2*(Nat.log 2 L+1)+2:=by
  have r:W< 2^(2*L+2*(Nat.log 2 L+1)+3):=
   calc W<=k^2*L^2:=c
    _<=(2^(L+1))^2*(2^(Nat.log 2 L+1))^2:=mM (pL (b9 k) 2) (pL (b9 L) 2)
    _= 2^(2*(L+1)+2*(Nat.log 2 L+1)):=by rw[<-V4,<-V4,<-V5,V7 _ 2,V7 _ 2]
    _< 2^(2*L+2*(Nat.log 2 L+1)+3):=Nat.pow_lt_pow_right V0 Z
  have:=Yn Z r;omega
 have g:a<=2^(3*L/4):=by have:=br G;exact V3 Z
 have w:200*a*(3*L+10)<=k/4:=by
  have t:4*(200*a*(3*L+10))<=100000*L*2^(3*L/4):=
   calc _= (4*200*(3*L+10))*a:=V1
    _<=(100000*L)*2^(3*L/4):=mM Z g
  have:=Y5 t (Y5 (bv Z) q);omega
 have b:k< 2*L*Q:=by
  have r:k< L*(Q+1):=Yc k Z
  have:Q+1<=2*Q:=Z
  have:L*(Q+1)<=L*(2*Q):=mL L this
  have:L*(2*Q)=2*L*Q:=V1
  omega
 have n:W/Q^2<=4*L^4:=by
  have B:W<=Q^2*(4*L^4):=
   calc W<=k^2*L^2:=c
    _<=(2*L*Q)^2*L^2:=mR _ (pL (Y6 b) 2)
    _= Q^2*(4*L^4):=V1
  exact (Yd (pP f)).mpr (Y5 B (Ve _ _))
 have J:k/Q+1<=2*L+1:=by
  have:=(Ye f).mpr b;omega
 have x:200*((W/Q^2)*(k/Q+1))*(3*L+10)<=k/4:=by
  have t:(W/Q^2)*(k/Q+1)<=12*L^5:=
   calc _<=(4*L^4)*(3*L):=mM n Z
    _= 12*L^5:=V1
  have C:4*(200*(12*L^5)*(3*L+10))<=100000000*L^7:=by
   have D:L^6<=L^7:=pR Z V0
   calc 4*(200*(12*L^5)*(3*L+10))<=4*(200*(12*L^5)*(4*L)):=mL _ (mL _ Z)
    _= 38400*L^6:=V1
    _<=100000000*L^7:=mM V0 D
  have:=Y5 (mL 4 (mR _ (mL 200 t))) (Y5 C (Y5 (bt L Z) q));omega
 have z:323*Q<=k/4:=by
  have K:L*Q<=k:=a5 k L;have:4*323*Q<=L*Q:=mR Q Z;omega
 have j:(W^(a+(W/Q^2)*(k/Q+1)))^200<=2^(200*(a+(W/Q^2)*(k/Q+1))*(3*L+10)):=
  calc _<=((2^(3*L+10))^(a+(W/Q^2)*(k/Q+1)))^200:=
        pL (pL (Y5 (b9 W) (V3 e)) _) 200
   _= 2^(200*(a+(W/Q^2)*(k/Q+1))*(3*L+10)):=by rw[<-V4,<-V4];congr 1;ring
 have s:323*Y+323*Q+200*(a+(W/Q^2)*(k/Q+1))*(3*L+10)<=323*Y+k:=by
  have:200*(a+(W/Q^2)*(k/Q+1))*(3*L+10)=200*a*(3*L+10)+200*((W/Q^2)*(k/Q+1))*(3*L+10):=V1
  omega
 set h:=∏p∈(primesIn Y W).filter (λp=>p∣S.lcm id),p
 calc _<=(aa Y*aa Q*W^(a+(W/Q^2)*(k/Q+1))*h)^200:=pL H 200
  _= aa Y^200*aa Q^200*(W^(a+(W/Q^2)*(k/Q+1)))^200*h^200:=by rw[V6,V6,V6]
  _<=2^(323*Y)*2^(323*Q)*2^(200*(a+(W/Q^2)*(k/Q+1))*(3*L+10))*h^200:=mR _ (mM (mM (cd u) (cd d)) j)
  _= 2^(323*Y+323*Q+200*(a+(W/Q^2)*(k/Q+1))*(3*L+10))*h^200:=by rw[<-V5,<-V5]
  _<=2^(323*Y+k)*h^200:=mR _ (V3 s)
private lemma fd {m n k Y E_lb:Nat}(g:K_QUAD<=k)(e:n+k<=m)(j:C_den*m<=C_num*k^2*(Nat.log 2 k)^2)(o:lInt m k=lInt n k)(f:k/Nat.log 2 k<=Y)(a:2^40<=Y)(c:ac m n k ((m+k)/Y)=∅)(q:2^E_lb<=(m/k)^(200*k))(d:323*Y+k< E_lb):False:=by
 have b:=fc (S:=Ioc m (m+k)) g j subset_rfl f a;have h:=eh (W:=m+k) e o
  (Y5 (Vd 40 2 V0) a) c
 change (lInt m k)^200<=2^(323*Y+k)*(∏p∈(primesIn Y (m+k)).filter (λp=>p∣lInt m k),p)^200 at b;rw[h,one_pow,mul_one]at b;exact bb V2 (Y5 q (by rw[V7,V4];exact pL (f6 (bp g)) 200)) b d
private lemma fe {m n k a0 b0:Nat}(f:K_QUAD<=k)(w:324*k<=m)(u:C_den*m<=C_num*k^2*(Nat.log 2 k)^2)(t:lInt m k=lInt n k)(x:2<=a0)(p:1<=b0)(d:Nat.Coprime a0 b0)(z:b0*m< a0*(n+k))(v:a0*n< b0*(m+k))(hrel:let W:=max (b0*(m+k)-a0*n) (a0*(n+k)-b0*m)
    let b:=max m ((a0*n)/b0);let c:=max b (min (m+k) ((a0*(n+k))/b0))
    323*W+1660*((c-b)/a0)+10*k<=1660*k):False:=by
 set W:=max (b0*(m+k)-a0*n) (a0*(n+k)-b0*m);set b:=max m ((a0*n)/b0);set c:=max b (min (m+k) ((a0*(n+k))/b0));set q:=(c-b)/a0;have s:=bp f;have r:k<=W:=by
  have:b0*(m+k)=b0*m+b0*k:=V1
  have:a0*(n+k)=a0*n+a0*k:=V1
  have:(a0+b0)*k=a0*k+b0*k:=V1
  have:(b0*(m+k)-a0*n)+(a0*(n+k)-b0*m)=(a0+b0)*k:=Z
  have:3*k<=(a0+b0)*k:=mR k Z;omega
 have j:2^40<=W:=Y5 bn (Y5 f r);have a:=e4 (a0:=a0) (b0:=b0) (W:=W) Z p d t v Z Z;change (m+1)^(k-q)<=(m+1)*k^(k-q)*aa W at a;have h:324^(k-q)<=(m+1)*aa W:=by
  apply a4 _ (pP s (n:=k-q))
  calc 324^(k-q)*k^(k-q)=(324*k)^(k-q):=by rw[V6]
   _<=(m+1)^(k-q):=pL Z _
   _<=(m+1)*k^(k-q)*aa W:=a
   _= (m+1)*aa W*k^(k-q):=V1
 have e:2^(1660*(k-q))<=(324^(k-q))^200:=
  calc _<=(324^200)^(k-q):=bd (k-q)
   _= (324^(k-q))^200:=by rw[<-V4,<-V4,V7]
 have g:((m+1)*aa W)^200<=2^(k+323*W):=by rw[V6,V5];exact mM (f9 f u) (cd j)
 have y:q<=k:=by
  have o:(a0*n)/b0<=m+k:=by
   by_contra hlt
   have A:b0*(m+k+1)<=a0*n:=Y5 (mL b0 Z) (a5 (a0*n) b0)
   have:b0*(m+k+1)=b0*(m+k)+b0:=V1
   omega
  exact Y5 (a6 _ _) (by have:c<=m+k:=max_le (max_le Z o) (min_le_left _ _);omega)
 change 323*W+1660*q+10*k<=1660*k at hrel;exact bb (pL h 200) e g (by rw[Vb];omega)
private lemma ff {m n k a0 b0:Nat}(d:K_QUAD<=k)(g:324*k<=m)(f:C_den*m<=C_num*k^2*(Nat.log 2 k)^2)(j:lInt m k=lInt n k)(o:2<=a0)(r:a0<=3)(h:1<=b0)(s:b0< a0)(c:Nat.Coprime a0 b0)(p:b0*m< a0*(n+k))(e:a0*n< b0*(m+k)):False:=by
 have q:100<=k:=Y5 V0 (Y5 bn d);refine fe d g f j o h c p e ?_;dsimp only
 have:(a0=2/\b0=1)\/(a0=3/\b0=1)\/(a0=3/\b0=2):=Z
 rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·simp only[Vi,one_mul]at *;omega
 ·simp only[Vi,one_mul]at *;omega
 ·set W:=max (2*(m+k)-3*n) (3*(n+k)-2*m);set a:=max m ((3*n)/2);set b:=max a (min (m+k) ((3*(n+k))/2));have p':b-a<=k:=Z;have e':W+2*(b-a)<=5*k+1:=Z;have h3':3*((b-a)/3)<=b-a:=a5 (b-a) 3;omega
private lemma fg {m n k a0 b0:Nat}(a:K_QUAD<=k)(f:k*2^(4*Nat.log 2 k/5)<=m)(s:C_den*m<=C_num*k^2*(Nat.log 2 k)^2)(r:lInt m k=lInt n k)(p:2<=a0)(t:a0<=40)(o:1<=b0)(x:b0< a0)(d:Nat.Coprime a0 b0)(u:b0*m< a0*(n+k))(v:a0*n< b0*(m+k)):False:=by
 set L:=Nat.log 2 k;have y:4096<=L:=bm a;have b:=bp a;set W:=(a0+b0)*k;have j:2^40<=W:=Y5 bn (Y5 a (Vx k Z))
 have h:=pL (Y5 (f5 (m:=m) (k:=k) (a0:=a0) Z b)
  (mL _ (Y4 (an W) (f3 Z o d r u v)))) 200
 have c:2^(4*L/5)<=m/k:=(Y2 b).mpr (by rw[V7];exact f);have q:k/2<=k-k/a0:=by have:=Y5 (mR _ p) (a5 k a0);omega
 have e:2^(200*(4*L/5)*(k/2))<=((m/k)^(k-k/a0))^200:=
  calc _= (2^(4*L/5))^(k/2*200):=by rw[<-V4];congr 1;ring
   _<=(m/k)^(k/2*200):=pL c _
   _<=(m/k)^((k-k/a0)*200):=pR (Y5 (Vd _ 2 V0) c) (mR 200 q)
   _= ((m/k)^(k-k/a0))^200:=by rw[V4]
 have g:((m+1)*aa W)^200<=2^(k+323*W):=by rw[V6,V5];exact mM (f9 a s) (cd j)
 have w:W<=79*k:=mR k Z
 have:200*3000*(k/2)<=200*(4*L/5)*(k/2):=mR _ (mL 200 Z)
 exact bb h e g Z
private lemma fh {a b k B:Nat}(f:a<=b)(g:1000*((b-a)-(b/4-a/4))<=B*(a+1)):1000*(∑j∈(Ioc a b).filter (λj=>¬4∣j),(k/j))<=B*k:=by
 have d:((Ioc a b).filter (λj=>¬4∣j)).card=(b-a)-(b/4-a/4):=by
  have c:((Ioc a b).filter (λn=>4∣n)).card+((Ioc a b).filter (λn=>¬4∣n)).card=(Ioc a b).card:=by
   rw[<-card_union_of_disjoint (disjoint_filter.mpr λ_ _ h1 h2=>h2 h1)]
   congr 1;ext x;simp only[mem_union,Yr];tauto
  rw[Nat.card_Ioc,b6 (V0:0< 4) f]at c;omega
 have e:∑j∈(Ioc a b).filter (λj=>¬4∣j),(k/j)<=((Ioc a b).filter (λj=>¬4∣j)).card*(k/(a+1)):=
  calc _<=∑_j∈(Ioc a b).filter (λj=>¬4∣j),(k/(a+1)):=
        a7 λj hj=>Nat.div_le_div_left (Yw (Yu hj).1).1 Z
   _= ((Ioc a b).filter (λj=>¬4∣j)).card*(k/(a+1)):=by rw[sum_const,Vz]
 calc 1000*(∑j∈(Ioc a b).filter (λj=>¬4∣j),(k/j))<=1000*(((b-a)-(b/4-a/4))*(k/(a+1))):=by rw[<-d];exact mL 1000 e
  _= (1000*((b-a)-(b/4-a/4)))*(k/(a+1)):=V1
  _<=(B*(a+1))*(k/(a+1)):=mR _ g
  _= B*((a+1)*(k/(a+1))):=V1
  _<=B*k:=mL B (a5 k (a+1))
private lemma fj (q:Nat)(f:324<=q):1000*((q/5-q/7)-((q/5)/4-(q/7)/4))<=330*(q/7+1)/\1000*((q/4-q/5)-((q/4)/4-(q/5)/4))<=208*(q/5+1)/\1000*((q/3-q/4)-((q/3)/4-(q/4)/4))<=266*(q/4+1)/\1000*(((q+1)/2-q/3)-(((q+1)/2)/4-(q/3)/4))<=389*(q/3+1):=by
 have c:∀a b:Nat,a<=b->4*((b-a)-(b/4-a/4))<=3*(b-a)+3:=λ_ _ _=>Z
 have e:=c (q/7) (q/5) Z;have d:=c (q/5) (q/4) Z;have g:=c (q/4) (q/3) Z;have h:=c (q/3) ((q+1)/2) Z;refine ⟨by omega,by omega,by omega,Z⟩
private lemma fk (a b L:Nat)(c:4096<=L)(d:a<=2049)(e:b<=14):200*(L+b)*a<=2^20*L:=by rw[(V0:(2:Nat)^20=1048576)];nlinarith
private lemma fm (L a:Nat)(c:4096<=L)(b:a<=L):200*(L+a+3)*1000<=2^20*L:=by rw[(V0:(2:Nat)^20=1048576)];nlinarith
private lemma fp (L a:Nat)(c:4096<=L)(b:250*(a+1)<=L):200*(L+4)*1193<=701*(689*((L-a - 30)/2)+600):=by
 set r:=(L-a - 30)/2;have d:L<=2*r+a+31:=Z;nlinarith
private lemma fq {m n k b0:Nat}(K:K_QUAD<=k)(h0:324*k<=m)(v0:m<=4096*k)(h5:C_den*m<=C_num*k^2*(Nat.log 2 k)^2)(ht:lInt m k=lInt n k)(hn:1<=b0)(v5:b0< 4)(h7:Nat.Coprime 4 b0)(e:b0*m< 4*(n+k))(o:4*n< b0*(m+k)):False:=by
 set L:=Nat.log 2 k;have hL:4096<=L:=bm K;have w:=bp K;have E:2^L<=k:=b7 k w;set S:=ab m k 4;set Y:=2*k;set q:=m/k;have O:324<=q:=(Y2 w).mpr h0;have hz:q<=4096:=(Yd w).mpr Z;have hb:2^40<=Y:=Y5 bn (Y5 K Z);have h4:=fc (S:=S) K h5 (Ya _ _) (Y5 (a6 k L) Z) hb;have P:S.lcm id∣aa (7*k):=
  Y7 (f3 V0 hn h7 ht e o)
   (lcm_dvd λx hx=>dvd_lcm (Y0 ⟨(Yy hx).1,Y5 (Yy hx).2 (mR k Z)⟩))
 let d:Nat->Nat->Finset Nat:=λa b=>(Ioc a b).filter (λj=>¬4∣j)
 set c:=d (q/7) ((q+1)/2);set v:=(primesIn Y (m+k)).filter (λp=>p∣S.lcm id);set F:Nat->Finset Nat:=λj=>primesIn (max Y (m/j)) ((m+k)/j)
 set C:=∑j∈c,(F j).card;have s:∀p∈v,p<=7*k:=λp hp=>by
  simp only[v,primesIn,Yr,Yt]at hp;have hf:=(hp.1.2.dvd_iff_one_le_factorization (Y3 (an _))).mp (Y7 hp.2 P);rw[aw hp.1.2]at hf;exact Y5 (by simpa using pR hp.1.2.pos hf) (Vc p Z)
 have ha:v⊆c.biUnion F:=λp hp=>by
  have hq:=s p hp;simp only[v,primesIn,Yr,Yt]at hp;obtain ⟨x,hx,⟨j,hjx⟩⟩:=(hp.1.2.prime.dvd_finsetProd_iff id).mp (hp.2.trans (lcm_dvd λ_ h=>dvd_prod_of_mem id h));dsimp only[id]at hjx;simp only[S,ab,Yr,Yt]at hx;have hy:j*p=x:=by rw[V7,<-hjx]
  have I:1<=j:=by rcases Vq j with rfl | h;simp at hy;omega;exact h
  have R:q/7< j:=by
   rw[V9,V7 k 7];exact (Ye (Z:0< 7*k)).mpr (lt_of_lt_of_le Z (mL j hq))
  have T:j<=(q+1)/2:=by
   have G:m+k< (q+2)*k:=by
    have v1:m< k*(q+1):=Yc m w;rw[(V1:(q+2)*k=k*(q+1)+k)];omega
   have he:j*(2*k)< m+k:=lt_of_lt_of_le (Yq hp.1.1.1 I) Z
   have v3:2*j< q+2:=Nat.lt_of_mul_lt_mul_right (a:=k) (
    calc 2*j*k=j*(2*k):=V1
     _< (q+2)*k:=lt_trans he G)
   omega
  exact mem_biUnion.mpr ⟨j,Yv ⟨Yx ⟨R,T⟩,λh4j=>hx.2 (hjx ▸ dvd_mul_of_dvd_right h4j p)⟩,
   Yv ⟨Yx ⟨Nat.max_lt.mpr ⟨hp.1.1.1,(Ye I).mpr (by rw[V7];omega)⟩,
    (Y2 I).mpr (by rw[V7];omega)⟩,hp.1.2⟩⟩
 have J:∏p∈v,p<=2^((L+4)*C):=
  calc _<=∏_p∈v,2^(L+4):=a8 λp hp =>
      calc p<=7*k:=s p hp
       _<=8*2^(L+1):=mM V0 (b9 k)
       _= 2^(L+4):=by rw[(V0:(8:Nat)=2^3),<-V5];congr 1;omega
   _= 2^((L+4)*v.card):=by rw[prod_const,<-V4]
   _<=2^((L+4)*C):=V3 (mL _ (Y5 (Y9 ha) card_biUnion_le))
 set r:=(L-Nat.log 2 L-30)/2;set z:=2^r;set D:=689*r+600;have h8:=br hL;have hh:1<=z:=Vd r 2 V0;have V:Nat.log 2 z=r:=Nat.log_pow V0 r;have hg:z<=Y:=Y5 (V3 (Z:r<=L)) (Y5 E Z);have h9:D*C<=1000*(∑j∈c,(k/j))+c.card*(1000+D*z^2):=by
  dsimp only[C];rw[Ym]
  calc ∑j∈c,D*(F j).card<=∑j∈c,(1000*(k/j)+(1000+D*z^2)):=a7 λj hj=>by
        have hj':=Yw (Yu hj).1;set A:=max Y (m/j);set H:=(m+k)/j-A;have W:F j⊆primesIn A (A+H):=λp hp=>by simp only[F,primesIn,Yr,Yt]at hp ⊢;exact ⟨⟨hp.1.1,Z⟩,hp.2⟩
        have hsb:=selberg_primeCount_bound_strong (A:=A) (H:=H) hh (Y5 hg (le_max_left _ _));rw[V]at hsb;unfold primeCount at hsb;change D*(primesIn A (A+H)).card<=1000*H+D*z^2 at hsb;have hH:H<=k/j+1:=
         Nat.sub_le_of_le_add (Y5 (ay m k j Z).2
          (by have v2:m/j<=A:=le_max_right _ _;omega))
        calc D*(F j).card<=D*(primesIn A (A+H)).card:=mL D (Y9 W)
         _<=1000*H+D*z^2:=hsb
         _<=1000*(k/j)+(1000+D*z^2):=Z
   _= 1000*(∑j∈c,(k/j))+c.card*(1000+D*z^2):=by rw[Yl,<-Ym,sum_const,Vz]
 have Q:1000*(∑j∈c,(k/j))<=1193*k:=by
  have N:c=d (q/7) (q/5) ∪ d (q/5) (q/4) ∪ d (q/4) (q/3) ∪ d (q/3) ((q+1)/2):=by ext j;simp only[c,d,mem_union,Yr,Yt];omega
  have hu:Disjoint (d (q/7) (q/5)) (d (q/5) (q/4)):=
   disjoint_left.mpr λj e o=>by simp only[d,Yr,Yt]at e o;omega
  have hr:Disjoint (d (q/7) (q/5) ∪ d (q/5) (q/4)) (d (q/4) (q/3)):=
   disjoint_left.mpr λj e o=>by simp only[d,mem_union,Yr,Yt]at e o;omega
  have hs:Disjoint (d (q/7) (q/5) ∪ d (q/5) (q/4) ∪ d (q/4) (q/3)) (d (q/3) ((q+1)/2)):=
   disjoint_left.mpr λj e o=>by simp only[d,mem_union,Yr,Yt]at e o;omega
  rw[N,sum_union hs,sum_union hr,sum_union hu];dsimp only[d];obtain ⟨hb1,hb2,hb3,hb4⟩:=fj q O;have e:=fh (k:=k) (B:=330) Z hb1;have o:=fh (k:=k) (B:=208) Z hb2;have h3:=fh (k:=k) (B:=266) Z hb3;have h4:=fh (k:=k) (B:=389) Z hb4;rw[mul_add,mul_add,mul_add];exact Y5 (aA (aA (aA e o) h3) h4) Z
 have y:c.card<=2049:=by
  have hc:c.card<=(Ioc (q/7) ((q+1)/2)).card:=Y9 (Ya _ _);rw[Nat.card_Ioc]at hc;omega
 have t:200*(L+4)*C<=703*k:=by
  apply a3 _ (Z:0< D)
  have g:200*(L+4)*1193<=701*D:=fp L (Nat.log 2 L) hL h8;have hm:200*(L+4)*(2049*1000)<=D*k:=by
   have hw:=bt L Z;have v4:L^2<=L^7:=pR Z V0
   have:200*(L+4)*(2049*1000)<=100000000*L^7:=by nlinarith
   exact Y5 (Y5 this (Y5 hw E)) (Vx k Z)
  have hv:200*(L+4)*(2049*(D*z^2))<=D*k:=by
   have hd:200*(L+4)*2049*z^2<=k:=by
    have e':200*(L+4)*2049<=2^20*L:=fk 2049 4 L hL V2 V0
    calc 200*(L+4)*2049*z^2<=2^20*L*z^2:=mR _ e'
     _<=2^20*2^(Nat.log 2 L+1)*2^(2*r):=by dsimp only[z];rw[<-V4,V7 r 2];exact mR _ (mL _ (b9 L))
     _= 2^(20+(Nat.log 2 L+1)+2*r):=by rw[<-V5,<-V5]
     _<=2^L:=V3 Z
     _<=k:=E
   calc 200*(L+4)*(2049*(D*z^2))=D*(200*(L+4)*2049*z^2):=V1
    _<=D*k:=mL D hd
  calc D*(200*(L+4)*C)=200*(L+4)*(D*C):=V1
   _<=200*(L+4)*(1193*k+2049*(1000+D*z^2)):=mL _ (Y5 h9 (aA Q (mR _ y)))
   _= (200*(L+4)*1193)*k+200*(L+4)*(2049*1000)+200*(L+4)*(2049*(D*z^2)):=V1
   _<=(701*D)*k+D*k+D*k:=aA (aA (mR k g) hm) hv
   _= D*(703*k):=V1
 have h6:=f7 (a0:=4) V0 Z h0;dsimp only at h6;set f:=k/4;have U:(4:Nat)^200=2^400:=by rw[(V0:(400:Nat)=2*200),V4]
 have M:(S.lcm id)^200<=2^(323*Y+k+703*k):=
  calc _<=2^(323*Y+k)*(2^((L+4)*C))^200:=Y5 h4 (mL _ (pL J 200))
   _= 2^(323*Y+k+200*(L+4)*C):=by rw[<-V4,<-V5];congr 1;ring
   _<=2^(323*Y+k+703*k):=V3 (aL t _)
 have u:(3*(m+1)*k)^200*2^(34*f)*(4^200)^f*(S.lcm id)^200<=2^(k+34*f+400*f+(323*Y+k+703*k)):=by
  rw[U,<-V4]
  calc (3*(m+1)*k)^200*2^(34*f)*2^(400*f)*(S.lcm id)^200<=2^k*2^(34*f)*2^(400*f)*2^(323*Y+k+703*k):=mM (mR _ (mR _ (f8 K h5))) M
   _= 2^(k+34*f+400*f+(323*Y+k+703*k)):=by rw[<-V5,<-V5,<-V5]
 have:4*f<=k:=a5 k 4;have:Y=2*k:=rfl
 exact bb h6 V2 u (by rw[Vb];omega)
private lemma fr {m n k Y a0 b0 r Mlog:Nat}(q:n+k<=m)(v:lInt m k=lInt n k)(w:2<=Y)(s:2^r<=Y)(z:2*((m+k)/Y)<=k)(e:Nat.log 2 (m+k)+1<=Mlog):let J:=(m+k)/Y;let T:=ae m n k J a0 b0;let D:=689*r+600
  ∃sCnt:Nat,
   (∏p∈(primesIn Y (m+k)).filter (λp=>p∣(ab m k a0).lcm id),p)<=2^(Mlog*sCnt) /\
   D*sCnt<=1000*(∑a∈T,(k/a.1))+T.card*(1000+D*(2^r)^2):=by
 intro J T D;have g:=eg (W:=m+k) (a0:=a0) q v w;set c:=ad m n k J a0;have j:c.filter (λa=>k< 2*a.1)=∅:=eq_empty_iff_forall_notMem.mpr λa hp=>by
  have:=(az.mp (Yu (Yu hp).1).1).2.1;have:=(Yu hp).2;omega
 have o:c.filter (λa=>2*a.1<=k)=c:=by ext a;simp only[Yr,and_iff_left_iff_imp];intro hp;have:=(az.mp (Yu hp).1).2.1;omega
 rw[o,j,prod_empty,mul_one]at g;set b:Nat × Nat->Nat:=λa=>primeCount (max Y (max (m/a.1) (n/a.2))) (min ((m+k)/a.1) ((n+k)/a.2))
 refine ⟨∑a∈c,b a,Y5 g (Y5 (bk c _ (λa=>Mlog*b a) λa _=>?_) (by rw[<-Ym])),?_⟩
 ·have x:(m+k)/a.1<=2^Mlog:=Y5 (a6 _ _) (Y5 (b9 _) (V3 e))
  calc ((m+k)/a.1)^b a<=(2^Mlog)^b a:=pL x _
   _= 2^(Mlog*b a):=by rw[<-V4]
 ·have t:1<=2^r:=Vd r 2 V0;have f:Nat.log 2 (2^r)=r:=Nat.log_pow V0 r;rw[Ym]
  calc ∑a∈c,D*b a<=∑a∈c,(1000*(k/a.1)+(1000+D*(2^r)^2)):=a7 λa hp=>by
        have u:=az.mp (Yu hp).1;set A:=max Y (max (m/a.1) (n/a.2));set B:=min ((m+k)/a.1) ((n+k)/a.2);set H:=B-A;have d:primesIn A B⊆primesIn A (A+H):=λp h=>by simp only[primesIn,Yr,Yt]at h ⊢;exact ⟨⟨h.1.1,Z⟩,h.2⟩
        have hsb:=selberg_primeCount_bound_strong (A:=A) (H:=H) t (Y5 s (le_max_left _ _));rw[f]at hsb;unfold primeCount at hsb;change D*(primesIn A (A+H)).card<=1000*H+D*(2^r)^2 at hsb;have C:H<=k/a.1+1:=
         Nat.sub_le_of_le_add (Y5 (min_le_left _ _) (Y5 (ay m k a.1 u.1).2
          (by have y:m/a.1<=A:=Y5 (le_max_left _ _) (le_max_right _ _);omega)))
        calc D*(primesIn A B).card<=D*(primesIn A (A+H)).card:=mL D (Y9 d)
         _<=1000*H+D*(2^r)^2:=hsb
         _<=1000*(k/a.1)+(1000+D*(2^r)^2):=Z
   _<=∑a∈T,(1000*(k/a.1)+(1000+D*(2^r)^2)):=Y8 (b5 m n k J a0 b0)
   _= 1000*(∑a∈T,(k/a.1))+T.card*(1000+D*(2^r)^2):=by rw[Yl,<-Ym,sum_const,Vz]
private lemma fs {m n k a0 b0:Nat}(v:K_QUAD<=k)(s:n+k<=m)(V:324*k<=m)(hj:m<=4096*k)(I:C_den*m<=C_num*k^2*(Nat.log 2 k)^2)(h7:lInt m k=lInt n k)(hq:5<=a0)(f:(a0,b0)∈ac m n k ((m+k)/((5*k+1)/2)))(d:∀p∈ac m n k ((m+k)/((5*k+1)/2)),a0<=p.1):False:=by
 set L:=Nat.log 2 k;set Y:=(5*k+1)/2;set J:=(m+k)/Y;set r:=(L-Nat.log 2 L-30)/2;set D:=689*r+600;have hL:4096<=L:=bm v;have z:=bp v;have x:2^L<=k:=b7 k z;have hp:=br hL;have h:5*k<=2*Y:=Z;have P:2^40<=Y:=Y5 bn (Y5 v Z);have hg:J<=1639:=by
  have:m+k< Y*1640:=Z
  have:=(Ye (Z:0< Y)).mpr (by rw[V7];exact this);omega
 have q:2*J<=k:=by
  have:2^40<=k:=Y5 bn v
  have:(2:Nat)^40=1099511627776:=V0
  omega
 have C:Nat.log 2 (m+k)+1<=L+14:=by
  have hc:m+k< 2^(L+14):=
   calc _<=4097*k:=Z
    _< 2^13*2^(L+1):=Nat.mul_lt_mul_of_le_of_lt V0 (b8 k) V0
    _= 2^(L+14):=by rw[<-V5];congr 1;omega
  have:=Yn Z hc;omega
 have Q:2^r<=Y:=Y5 (V3 (Z:r<=L)) (Y5 x Z);obtain ⟨sCnt,hP3_le,hsel⟩:=fr (a0:=a0) (b0:=b0) (r:=r) (Mlog:=L+14) s h7 Z Q q C;set T:=ae m n k J a0 b0;have A:T.card<=1312:=by
  have w:=fa (Y:=Y) s Z f d;have U:25*k^2<=4*Y^2:=
   calc _= (5*k)^2:=V1
    _<=(2*Y)^2:=pL h 2
    _= 4*Y^2:=V1
  have N:25*k^2*T.card<=8*4097*k^2:=
   calc _<=4*Y^2*T.card:=mR _ U
    _= 4*(Y^2*T.card):=V1
    _<=4*(2*(m+k)*k):=mL 4 w
    _<=4*(2*(4097*k)*k):=mL 4 (mR k (mL 2 Z))
    _= 8*4097*k^2:=V1
  have:25*T.card<=8*4097:=a4 (
   calc 25*T.card*k^2=25*k^2*T.card:=V1
    _<=8*4097*k^2:=N) (pP z)
  omega
 have a:∀(num den:Nat),(den*(m*(m+k)*∑p∈T,(k/p.1))<=num*J*k*k*(m+n+k))->5*den*(∑p∈T,(k/p.1))<=4*num*k:=λnum den o=>by
  have h2':=fb (Y:=Y) (J1:=J) s Z V2 o;have h3':5*k*(den*∑p∈T,(k/p.1))<=4*num*k^2:=
   calc _<=2*Y*(den*∑p∈T,(k/p.1)):=mR _ h
    _= 2*(Y*(den*∑p∈T,(k/p.1))):=V1
    _<=2*(2*num*k^2):=mL 2 h2'
    _= 4*num*k^2:=V1
  exact a4 (
   calc 5*den*(∑p∈T,(k/p.1))*k=5*k*(den*∑p∈T,(k/p.1)):=V1
    _<=4*num*k^2:=h3'
    _= 4*num*k*k:=V1) z
 have c:∀G,4*a0<=5*(G+1)->∀g,G< g->g<=J->(ac m n k (J/g)).erase (a0,b0)=∅:=λG hG g hgt _=>by
  refine em (a6 J g) f ?_
  have he:J*Y<=m+k:=by rw[V7];exact a5 (m+k) Y
  have R:m+n+k<=2*m:=Z;have h6:4*a0<=5*g:=Z;apply a3 _ (mP (mP V0 Z) Z:0< 2*g*Y)
  calc 2*g*Y*(a0*(J/g)*k*(m+n+k))=(2*a0*k)*(g*(J/g))*Y*(m+n+k):=V1
   _<=(2*a0*k)*J*Y*(2*m):=mM (mR Y (mL _ (a5 J g))) R
   _= (4*a0*k)*(J*Y)*m:=V1
   _<=(5*g*k)*(m+k)*m:=mR m (mM (mR k h6) he)
   _= g*(5*k)*(m*(m+k)):=V1
   _<=g*(2*Y)*(m*(m+k)):=mR _ (mL g h)
   _= 2*g*Y*(m*(m+k)):=V1
 have b:∀(num den E_main E_a:Nat),0< den->(5*den*(∑p∈T,(k/p.1))<=4*num*k)->(160000*num*(L+14)<=den*E_main*D)->(a0^200<=2^E_a)->(k+34*(k/a0)+E_a*(k/a0)+(323*Y+k+(E_main+2)*k)< 1950*(k-k/a0))->False:=λnum den E_main E_a hdp o hEm hEa hgap=>by
  have t:200*(L+14)*sCnt<=(E_main+2)*k:=by
   apply a3 _ (mP hdp (Z:0< D))
   have W:den*(200*(L+14)*(1312*1000))<=den*D*k:=by
    have ha:=bt L Z;have hs:L^2<=L^7:=pR Z V0
    have:200*(L+14)*(1312*1000)<=100000000*L^7:=by nlinarith
    have hd:=Y5 (Y5 this (Y5 ha x)) (Vx k (Z:0< D))
    calc den*(200*(L+14)*(1312*1000))<=den*(D*k):=mL den hd
     _= den*D*k:=V1
   have h8:den*(200*(L+14)*(1312*(D*(2^r)^2)))<=den*D*k:=by
    have O:200*(L+14)*1312*(2^r)^2<=k:=by
     have h1':200*(L+14)*1312<=2^20*L:=fk 1312 14 L hL V0 V2
     calc 200*(L+14)*1312*(2^r)^2<=2^20*L*(2^r)^2:=mR _ h1'
      _<=2^20*2^(Nat.log 2 L+1)*2^(2*r):=by rw[<-V4,V7 r 2];exact mR _ (mL _ (b9 L))
      _= 2^(20+(Nat.log 2 L+1)+2*r):=by rw[<-V5,<-V5]
      _<=2^L:=V3 Z
      _<=k:=x
    calc den*(200*(L+14)*(1312*(D*(2^r)^2)))=den*D*(200*(L+14)*1312*(2^r)^2):=V1
     _<=den*D*k:=mL _ O
   have hm:den*(200*(L+14)*(1000*∑p∈T,(k/p.1)))<=den*E_main*D*k:=
    calc _= 40000*(L+14)*(5*den*∑p∈T,(k/p.1)):=V1
     _<=40000*(L+14)*(4*num*k):=mL _ o
     _= (160000*num*(L+14))*k:=V1
     _<=(den*E_main*D)*k:=mR k hEm
     _= den*E_main*D*k:=V1
   calc den*D*(200*(L+14)*sCnt)=den*(200*(L+14)*(D*sCnt)):=V1
    _<=den*(200*(L+14)*(1000*∑p∈T,(k/p.1)+1312*(1000+D*(2^r)^2))):=mL _ (mL _ (Y5 hsel (aL (mR _ A) _)))
    _= den*(200*(L+14)*(1000*∑p∈T,(k/p.1)))+den*(200*(L+14)*(1312*1000)) +
      den*(200*(L+14)*(1312*(D*(2^r)^2))):=V1
    _<=den*E_main*D*k+den*D*k+den*D*k:=aA (aA hm W) h8
    _= den*D*((E_main+2)*k):=V1
  have h4:=fc (S:=ab m k a0) v I (Ya _ _) (Y5 (a6 k L) Z) P;have B:((ab m k a0).lcm id)^200<=2^(323*Y+k+(E_main+2)*k):=
   calc _<=2^(323*Y+k)*(2^((L+14)*sCnt))^200:=Y5 h4 (mL _ (pL hP3_le 200))
    _= 2^(323*Y+k+200*(L+14)*sCnt):=by rw[<-V4,<-V5];congr 1;ring
    _<=2^(323*Y+k+(E_main+2)*k):=V3 (aL t _)
  have M:=f7 (a0:=a0) Z Z V;dsimp only at M;set j:=k/a0;have u:(3*(m+1)*k)^200*2^(34*j)*(a0^200)^j*((ab m k a0).lcm id)^200<=2^(k+34*j+E_a*j+(323*Y+k+(E_main+2)*k)):=
   calc _<=2^k*2^(34*j)*(2^E_a)^j*2^(323*Y+k+(E_main+2)*k):=
         mM (mM (mR _ (f8 v I)) (pL hEa j)) B
    _= 2^(k+34*j+E_a*j+(323*Y+k+(E_main+2)*k)):=by rw[<-V4,<-V5,<-V5,<-V5]
  exact bb M V2 u hgap
 have hh:323*Y<=808*k:=Z;by_cases hf:a0=5
 ·subst hf;have e:=eu (G:=3) (K:=k) V2 f d (c 3 V0);have o:36*(m*(m+k)*∑p∈T,(k/p.1))<=49*J*k*k*(m+n+k):=
   calc _<=(36*∑g∈Icc 1 3,(J/g)*(k/g))*(k*(m+n+k)):=by have:=mL 36 e;linarith
    _<=(49*(J*k))*(k*(m+n+k)):=mR _ (ey J k)
    _= 49*J*k*k*(m+n+k):=V1
  refine b 49 36 642 465 V0 (a 49 36 o) Z be ?_
  have:=a5 k 5;rw[Vb];omega
 ·by_cases h0:a0=6
  ·subst h0;have e:=eu (G:=4) (K:=k) V2 f d (c 4 V0);have o:144*(m*(m+k)*∑p∈T,(k/p.1))<=205*J*k*k*(m+n+k):=
    calc _<=(144*∑g∈Icc 1 4,(J/g)*(k/g))*(k*(m+n+k)):=by have:=mL 144 e;linarith
     _<=(205*(J*k))*(k*(m+n+k)):=mR _ (ez J k)
     _= 205*J*k*k*(m+n+k):=V1
   refine b 205 144 671 520 V0 (a 205 144 o) Z bf ?_
   have:=a5 k 6;rw[Vb];omega
  ·by_cases hb:a0=7
   ·subst hb;have e:=eu (G:=5) (K:=k) V2 f d (c 5 V0);have o:3600*(m*(m+k)*∑p∈T,(k/p.1))<=5269*J*k*k*(m+n+k):=
     calc _<=(3600*∑g∈Icc 1 5,(J/g)*(k/g))*(k*(m+n+k)):=by have:=mL 3600 e;linarith
      _<=(5269*(J*k))*(k*(m+n+k)):=mR _ (f0 J k)
      _= 5269*J*k*k*(m+n+k):=V1
    refine b 5269 3600 690 568 V0 (a 5269 3600 o) Z bg ?_
    have:=a5 k 7;rw[Vb];omega
   ·have y:=a 5 3 (f2 (J1:=J) (K:=k) V2 f d);by_cases h5:a0=8
    ·subst h5;refine b 5 3 786 600 V0 y Z (by rw[(V0:(600:Nat)=3*200),V4]) ?_
     have:=a5 k 8;rw[Vb];omega
    ·have H:9<=a0:=Z;refine b 5 3 786 (200*(Nat.log 2 a0+1)) V0 y Z
      (by calc a0^200<=(2^(Nat.log 2 a0+1))^200:=pL (b9 a0) 200
          _= 2^(200*(Nat.log 2 a0+1)):=by rw[<-V4,V7]) ?_
     have h9:=bs H;have E:=a5 k a0;have hr:9*(k/a0)<=k:=Y5 (mR _ H) E;have hn:9*(200*(Nat.log 2 a0+1)*(k/a0))<=800*k:=
      calc _= 200*(9*(Nat.log 2 a0+1))*(k/a0):=V1
       _<=200*(4*a0)*(k/a0):=mR _ (mL 200 h9)
       _= 800*(a0*(k/a0)):=V1
       _<=800*k:=mL 800 E
     rw[Vb];omega
private lemma ft {m n k a0 b0:Nat}(q:K_QUAD<=k)(e:n+k<=m)(H:4096*k< m)(f:m<=k*2^(4*Nat.log 2 k/5))(C:C_den*m<=C_num*k^2*(Nat.log 2 k)^2)(M:lInt m k=lInt n k)(h5:4<=a0)(N:(a0,b0)∈ac m n k ((m+k)/((5*k+1)/2)))(A:∀p∈ac m n k ((m+k)/((5*k+1)/2)),a0<=p.1):False:=by
 set L:=Nat.log 2 k;set a:=Nat.log 2 (m/k);set Y:=(5*k+1)/2;set J:=(m+k)/Y;set r:=(L-a - Nat.log 2 L-30)/2;set D:=689*r+600;have hL:4096<=L:=bm q;have d:=bp q;have w:2^L<=k:=b7 k d;have P:=br hL;change m<=k*2^(4*L/5) at f;have g:2^12<=m/k:=(Y2 d).mpr Z;have j:m/k<=2^(4*L/5):=(Yd d).mpr (Y5 f (Ve _ _));have B:12<=a:=Yb V0 g;have h7:a<=4*L/5:=ba (Y5 (b7 (m/k) Z) j);have c:m+k< k*2^(a+2):=by
  have:=Yc m d;have he:m/k< 2^(a+1):=b8 (m/k)
  have h2':m/k+2<=2^(a+2):=by
   have:1<=2^(a+1):=Vd _ 2 V0
   rw[Va];omega
  calc m+k< k*(m/k+1)+k:=Z
   _= k*(m/k+2):=V1
   _<=k*2^(a+2):=mL k h2'
 have x:Nat.log 2 (m+k)+1<=L+a+3:=by
  have t:m+k< 2^(L+a+3):=
   calc _< k*2^(a+2):=c
    _<=2^(L+1)*2^(a+2):=mR _ (b9 k)
    _= 2^(L+a+3):=by rw[<-V5];congr 1;omega
  have:=Yn Z t;omega
 have G:5*k<=2*Y:=Z;have R:2^40<=Y:=Y5 bn (Y5 q Z);have b:2*J<=k:=by
  have t:m+k<=Y*2^(4*L/5+2):=
   calc _<=k*2^(a+2):=Y6 c
    _<=Y*2^(4*L/5+2):=mM Z (V3 Z)
  have V:J<=2^(4*L/5+2):=(Yd (Z:0< Y)).mpr (Y5 t (Ve _ _))
  calc 2*J<=2*2^(4*L/5+2):=mL 2 V
   _= 2^(4*L/5+3):=by rw[<-Nat.pow_succ']
   _<=2^L:=V3 Z
   _<=k:=w
 have I:2^r<=Y:=Y5 (V3 (Z:r<=L)) (Y5 w Z);obtain ⟨sCnt,hP3_le,hsel⟩:=fr (a0:=a0) (b0:=b0) (r:=r) (Mlog:=L+a+3) e M Z I b x;set T:=ae m n k J a0 b0;have h:T.card<=2^(a+2):=by
  have y:=fa (Y:=Y) e Z N A;have hb:4*k^2<=Y^2:=
   calc _= (2*k)^2:=V1
    _<=Y^2:=pL Z 2
  have O:4*k^2*T.card<=2*k^2*2^(a+2):=
   calc _<=Y^2*T.card:=mR _ hb
    _<=2*(m+k)*k:=y
    _<=2*(k*2^(a+2))*k:=mR k (mL 2 (Y6 c))
    _= 2*k^2*2^(a+2):=V1
  have:4*T.card<=2*2^(a+2):=a4 (
   calc 4*T.card*k^2=4*k^2*T.card:=V1
    _<=2*k^2*2^(a+2):=O
    _= 2*2^(a+2)*k^2:=V1) (pP d)
  omega
 have z:15*∑p∈T,(k/p.1)<=20*k:=by
  have h2':=fb (Y:=Y) (J1:=J) e Z V2 (f2 (J1:=J) (K:=k) V2 N A);have h3':5*k*(3*∑p∈T,(k/p.1))<=20*k^2:=
   calc _<=2*Y*(3*∑p∈T,(k/p.1)):=mR _ G
    _= 2*(Y*(3*∑p∈T,(k/p.1))):=V1
    _<=2*(10*k^2):=mL 2 h2'
    _= 20*k^2:=V1
  exact a4 (
   calc (15*∑p∈T,(k/p.1))*k=5*k*(3*∑p∈T,(k/p.1)):=V1
    _<=20*k^2:=h3'
    _= 20*k*k:=V1) d
 have o:200*(L+a+3)*sCnt<=(882+6*a)*k:=by
  apply a3 _ (Z:0< 3*D)
  have E:1600000*(L+a+3)<=3*(880+6*a)*(689*(L-a - L/250-31)+1200):=by
   set s:=L-a - L/250-31;have hs:249*L<=250*s+250*a+7750:=Z;obtain ⟨u,hu⟩ : ∃u,a=12+u:=⟨a-12,Z⟩;obtain ⟨v,hv⟩ : ∃v,4*L=5*a+v:=⟨4*L-5*a,Z⟩
   exact a3 (by
    clear P c x b I hP3_le hsel h z f C H e q M g j
    nlinarith:250*(1600000*(L+a+3))<=250*(3*(880+6*a)*(689*s+1200))) V0
  have h8:689*(L-a - L/250-31)+1200<=2*D:=Z
  have h6:800000*(L+a+3)<=3*(880+6*a)*D:=a3 (
   calc 2*(800000*(L+a+3))=1600000*(L+a+3):=V1
    _<=3*(880+6*a)*(2*D):=Y5 E (mL _ h8)
    _= 2*(3*(880+6*a)*D):=V1) V0
  have h0:3*(200*(L+a+3)*(2^(a+2)*1000))<=3*D*k:=by
   have h1':200*(L+a+3)*1000<=2^20*L:=fm L a hL Z;have h2':200*(L+a+3)*(2^(a+2)*1000)<=k:=
    calc _= (200*(L+a+3)*1000)*2^(a+2):=V1
     _<=(2^20*2^(Nat.log 2 L+1))*2^(a+2):=mR _ (Y5 h1' (mL _ (b9 L)))
     _= 2^(20+(Nat.log 2 L+1)+(a+2)):=by rw[<-V5,<-V5]
     _<=2^L:=V3 Z
     _<=k:=w
   rw[mul_assoc 3 D k];exact mL 3 (Y5 h2' (Vx k (Z:0< D)))
  have ha:3*(200*(L+a+3)*(2^(a+2)*(D*(2^r)^2)))<=3*D*k:=by
   have h1':200*(L+a+3)<=2^10*L:=by
    have:(2:Nat)^10=1024:=V0
    omega
   have h2':200*(L+a+3)*2^(a+2)*(2^r)^2<=k:=
    calc _<=2^10*2^(Nat.log 2 L+1)*2^(a+2)*2^(2*r):=by
          rw[<-V4,V7 r 2];exact mR _ (mR _ (Y5 h1' (mL _ (b9 L))))
     _= 2^(10+(Nat.log 2 L+1)+(a+2)+2*r):=by rw[<-V5,<-V5,<-V5]
     _<=2^L:=V3 Z
     _<=k:=w
   calc 3*(200*(L+a+3)*(2^(a+2)*(D*(2^r)^2)))=3*D*(200*(L+a+3)*2^(a+2)*(2^r)^2):=V1
    _<=3*D*k:=mL _ h2'
  have hm:3*(200*(L+a+3)*(1000*∑p∈T,(k/p.1)))<=3*(880+6*a)*D*k:=
   calc _= 40000*(L+a+3)*(15*∑p∈T,(k/p.1)):=V1
    _<=40000*(L+a+3)*(20*k):=mL _ z
    _= (800000*(L+a+3))*k:=V1
    _<=(3*(880+6*a)*D)*k:=mR k h6
    _= 3*(880+6*a)*D*k:=V1
  calc 3*D*(200*(L+a+3)*sCnt)=3*(200*(L+a+3)*(D*sCnt)):=V1
   _<=3*(200*(L+a+3)*(1000*∑p∈T,(k/p.1)+2^(a+2)*(1000+D*(2^r)^2))):=mL _ (mL _ (Y5 hsel (aL (mR _ h) _)))
   _= 3*(200*(L+a+3)*(1000*∑p∈T,(k/p.1)))+3*(200*(L+a+3)*(2^(a+2)*1000)) +
     3*(200*(L+a+3)*(2^(a+2)*(D*(2^r)^2))):=V1
   _<=3*(880+6*a)*D*k+3*D*k+3*D*k:=aA (aA hm h0) ha
   _= 3*D*((882+6*a)*k):=V1
 have h4:=fc (S:=ab m k a0) q C (Ya _ _) (Y5 (a6 k L) Z) R;have hc:=pL (f5 (m:=m) (k:=k) (a0:=a0) Z d) 200;have Q:2^(200*a*(k-k/a0))<=((m/k)^(k-k/a0))^200:=
  calc _= (2^a)^((k-k/a0)*200):=by rw[<-V4];congr 1;ring
   _<=(m/k)^((k-k/a0)*200):=pL (b7 (m/k) Z) _
   _= ((m/k)^(k-k/a0))^200:=by rw[V4]
 have hS:((ab m k a0).lcm id)^200<=2^(323*Y+k+(882+6*a)*k):=
  calc _<=2^(323*Y+k)*(2^((L+a+3)*sCnt))^200:=Y5 h4 (mL _ (pL hP3_le 200))
   _= 2^(323*Y+k+200*(L+a+3)*sCnt):=by rw[<-V4,<-V5];congr 1;ring
   _<=2^(323*Y+k+(882+6*a)*k):=V3 (aL o _)
 have U:((m+1)*(ab m k a0).lcm id)^200<=2^(k+(323*Y+k+(882+6*a)*k)):=by rw[V6,V5];exact mM (f9 q C) hS
 have hg:4*(k/a0)<=k:=Y5 (mR _ h5) (a5 k a0);have h150':150*a*k<=200*a*(k-k/a0):=by
  have h9:=mL (50*a) (Z:3*k<=4*(k-k/a0))
  calc 150*a*k=50*a*(3*k):=V1
   _<=50*a*(4*(k-k/a0)):=h9
   _= 200*a*(k-k/a0):=V1
 have W:1000<=k:=Y5 V0 (Y5 bn q);have hf:323*Y<=808*k:=Z;have hlt12':12*k<=a*k:=mR k B;have hd:(882+6*a)*k=882*k+6*(a*k):=V1;have h150'':150*(a*k)<=200*a*(k-k/a0):=by rw[<-mul_assoc];exact h150'
 exact bb hc Q U Z
private lemma fu {m n k a0 b0:Nat}(o:K_QUAD<=k)(x:n+k<=m)(hh:k*2^(4*Nat.log 2 k/5)< m)(hhi:C_den*m<=C_num*k^2*(Nat.log 2 k)^2)(vb:lInt m k=lInt n k)(hy:41<=a0)(h9:(a0,b0)∈ac m n k ((m+k)/((2*k*Nat.log 2 k)/5)))(q:∀p∈ac m n k ((m+k)/((2*k*Nat.log 2 k)/5)),a0<=p.1):False:=by
 set L:=Nat.log 2 k;set Y:=(2*k*L)/5;set J:=(m+k)/Y;set J1:=min J (k/2);have w:4096<=L:=bm o;have c:=bp o;have R:2^L<=k:=b7 k c;have h7:5*Y<=2*k*L:=a5 (2*k*L) 5;have h8:2*k*L<=5*Y+4:=by have:=Yc (2*k*L) (V0:0< 5);omega
 have hd:k<=Y:=by
  have:5*k+4<=2*k*L:=by have:=mL (2*k) w;omega
  omega
 have u:2^40<=Y:=Y5 bn (Y5 o hd);have v2:2<=Y:=Y5 (V0:2<=2^40) u;have E:=eg (W:=m+k) (a0:=a0) x vb v2;set S:=ab m k a0;set Tf:=ad m n k J a0;set b:=ae m n k J1 a0 b0;set T:=ae m n k J a0 b0;set y:=Tf.filter (λa=>2*a.1<=k);set s:=Tf.filter (λa=>k< 2*a.1);set P3:=(primesIn Y (m+k)).filter (λp=>p∣S.lcm id);have M:y⊆b:=λa hp=>by
  simp only[y,Tf,b,ad,ae,Yr]at hp ⊢;have j:=az.mp hp.1.1;refine ⟨az.mpr ⟨j.1,le_min j.2.1 Z,j.2.2⟩,λh=>hp.1.2 ⟨Nat.gcd a.1 a.2,?_⟩⟩;have hn:a.1/Nat.gcd a.1 a.2=a0:=congrArg Prod.fst h;rw[V7,<-hn,Y1 (Vf a.1 a.2)]
 set d:Nat × Nat->Nat:=λa=>primeCount (max Y (max (m/a.1) (n/a.2))) (min ((m+k)/a.1) ((n+k)/a.2))
 set e:=∑a∈y,d a;have N:2*e<=(∑a∈b,(k/a.1))+2*b.card:=by
  dsimp only[e];rw[Ym]
  calc ∑a∈y,2*d a<=∑a∈y,(k/a.1+2):=a7 λa hp=>by
        have j:=az.mp (Yu (Yu hp).1).1;have vk:=ea (A:=max Y (max (m/a.1) (n/a.2))) (B:=min ((m+k)/a.1) ((n+k)/a.2)) Z;have hH:min ((m+k)/a.1) ((n+k)/a.2)-max Y (max (m/a.1) (n/a.2))<=k/a.1+1:=
         Nat.sub_le_of_le_add (Y5 (min_le_left _ _) (Y5 (ay m k a.1 j.1).2
          (by have vg:m/a.1<=max Y (max (m/a.1) (n/a.2)):=Y5 (le_max_left _ _) (le_max_right _ _);omega)))
        dsimp only[d];omega
   _<=∑a∈b,(k/a.1+2):=Y8 M
   _= (∑a∈b,(k/a.1))+2*b.card:=by rw[Yl,sum_const,Vz,V7]
 have v7:L*∑p∈b,(k/p.1)<=10*k:=by
  have h2':=fb (Y:=Y) (J1:=J1) x Z (min_le_left _ _) (f2 (J1:=J1) (K:=k) (min_le_left _ _) h9 q);have v3:9*k*L<=25*Y:=by
   have v6:20<=k*L:=Y5 (V0:20<=4096) (Y5 w (Vx L c))
   have:5*(2*k*L)=9*k*L+k*L:=V1
   have:5*(5*Y+4)=25*Y+20:=V1
   omega
  have h5':27*k*L*∑p∈b,(k/p.1)<=250*k^2:=
   calc _= (9*k*L)*(3*∑p∈b,(k/p.1)):=V1
    _<=(25*Y)*(3*∑p∈b,(k/p.1)):=mR _ v3
    _= 25*(Y*(3*∑p∈b,(k/p.1))):=V1
    _<=25*(10*k^2):=mL 25 h2'
    _= 250*k^2:=V1
  have:27*(L*∑p∈b,(k/p.1))<=250*k:=a4 (
   calc 27*(L*∑p∈b,(k/p.1))*k=27*k*L*∑p∈b,(k/p.1):=V1
    _<=250*k^2:=h5'
    _= 250*k*k:=V1) c
  omega
 have v:L*b.card<=3*k:=by
  have hc:=es (J1:=J1) (min_le_left _ _) h9 q;have h0:J1*Y<=m+k:=Y5 (mR Y (min_le_left _ _)) (by rw[V7];exact a5 (m+k) Y);have hu:2*J1<=k:=by have:=min_le_right J (k/2);omega
  have h2':Y*b.card<=k^2:=by
   apply a3 _ (mP (Z:0< m) (Z:0< m+k))
   calc m*(m+k)*(Y*b.card)=Y*(m*(m+k)*b.card):=V1
    _<=Y*(J1^2*k*(m+n+k)):=mL Y hc
    _<=Y*(J1^2*k*(2*m)):=mL Y (mL _ Z)
    _= (J1*Y)*(2*J1)*k*m:=V1
    _<=(m+k)*k*k*m:=mR m (mR k (mM h0 hu))
    _= m*(m+k)*k^2:=V1
  have h3':k*L*b.card<=3*k^2:=
   have v5:k*L<=3*Y:=by
    have v6:12<=k*L:=Y5 (V0:12<=4096) (Y5 w (Vx L c))
    have:3*(2*k*L)=5*(k*L)+k*L:=V1
    have:3*(5*Y+4)=5*(3*Y)+12:=V1
    omega
   calc k*L*b.card<=3*Y*b.card:=mR _ v5
    _= 3*(Y*b.card):=V1
    _<=3*k^2:=mL 3 h2'
  exact a4 (
   calc L*b.card*k=k*L*b.card:=V1
    _<=3*k^2:=h3'
    _= 3*k*k:=V1) c
 have g:∏a∈y,((m+k)/a.1)^d a<=2^((3*L+10)*e):=
  Y5 (bk _ _ (λa=>(3*L+10)*d a) λa _=>by
   have hq:=Y5 (a6 (m+k) a.1) (Y5 (b9 _) (V3 (bx o hhi)))
   calc ((m+k)/a.1)^d a<=(2^(3*L+10))^d a:=pL hq _
    _= 2^((3*L+10)*d a):=by rw[<-V4]) (by dsimp only[e];rw[<-Ym])
 have f:200*((3*L+10)*e)<=6400*k:=by
  have v0:L*(2*e)<=16*k:=
   calc _<=L*((∑p∈b,(k/p.1))+2*b.card):=mL L N
    _= L*∑p∈b,(k/p.1)+2*(L*b.card):=V1
    _<=10*k+2*(3*k):=aA v7 (mL 2 v)
    _= 16*k:=V1
  apply a3 _ (Z:0< L)
  calc L*(200*((3*L+10)*e))<=L*(200*(4*L*e)):=mL L (mL 200 (mR _ Z))
   _= 400*L*(L*(2*e)):=V1
   _<=400*L*(16*k):=mL _ v0
   _= L*(6400*k):=V1
 have h4:=fc (S:=S) o hhi (Ya _ _) (Y5 (a6 k L) hd) u;have he:=pL (f5 (m:=m) (k:=k) (a0:=a0) Z c) 200
 have v4:323*Y+k<=130*L*k:=a3 (by
  have hv:323*(5*Y)<=323*(2*k*L):=mL 323 h7;have vc:5*k<=4*k*L:=calc 5*k<=4*L*k:=mR k Z
   _= 4*k*L:=V1
  calc 5*(323*Y+k)=323*(5*Y)+5*k:=V1
   _<=323*(2*k*L)+4*k*L:=aA hv vc
   _= 5*(130*L*k):=V1) V0
 have ve:41*(k/a0)<=k:=Y5 (mR _ hy) (a5 k a0);by_cases hx:2*J<=k
 ·have hm:s=∅:=eq_empty_iff_forall_notMem.mpr λa hp=>by
   have:=(az.mp (Yu (Yu hp).1).1).2.1;have:=(Yu hp).2;omega
  change ∏p∈P3,p<=(∏a∈y,((m+k)/a.1)^d a)*(∏a∈s,(m+k)/a.1) at E;rw[hm,prod_empty,mul_one]at E;change k*2^(4*L/5)< m at hh;have vd:2^(4*L/5)<=m/k:=(Y2 c).mpr (by rw[V7];omega);have t:2^(200*(4*L/5)*(k-k/a0))<=((m/k)^(k-k/a0))^200:=
   calc _= (2^(4*L/5))^((k-k/a0)*200):=by rw[<-V4];congr 1;ring
    _<=(m/k)^((k-k/a0)*200):=pL vd _
    _= ((m/k)^(k-k/a0))^200:=by rw[V4]
  have hS:(S.lcm id)^200<=2^(130*L*k+6400*k):=
   calc _<=2^(323*Y+k)*(2^((3*L+10)*e))^200:=
         Y5 h4 (mL _ (pL (Y5 E g) 200))
    _= 2^(323*Y+k+200*((3*L+10)*e)):=by rw[<-V4,<-V5];congr 1;ring
    _<=2^(130*L*k+6400*k):=V3 (aA v4 f)
  have C:((m+1)*S.lcm id)^200<=2^(k+(130*L*k+6400*k)):=by rw[V6,V5];exact mM (f9 o hhi) hS
  have r:k+(130*L*k+6400*k)< 200*(4*L/5)*(k-k/a0):=by
   have h6:40*k<=41*(k-k/a0):=Z;have v8:4*L-4<=5*(4*L/5):=Z;have hz:4096*k<=L*k:=mR k w;have hf:40*(4*L-4)*k<=41*(5*(4*L/5))*(k-k/a0):=
    calc _= (4*L-4)*(40*k):=V1
     _<=(5*(4*L/5))*(41*(k-k/a0)):=mM v8 h6
     _= 41*(5*(4*L/5))*(k-k/a0):=V1
   have vj:205*(k+(130*L*k+6400*k))< 205*(200*(4*L/5)*(k-k/a0)):=by
    have hb:200*(40*(4*L-4)*k)<=205*(200*(4*L/5)*(k-k/a0)):=by
     calc _<=200*(41*(5*(4*L/5))*(k-k/a0)):=mL 200 hf
      _= 205*(200*(4*L/5)*(k-k/a0)):=V1
    have vh:32000*(L*k)<=200*(40*(4*L-4)*k)+32000*k:=by
     have:4*L<=(4*L-4)+4:=Z
     calc 32000*(L*k)=8000*(4*L)*k:=V1
      _<=8000*((4*L-4)+4)*k:=mR k (mL 8000 this)
      _= 200*(40*(4*L-4)*k)+32000*k:=V1
    have:130*L*k=130*(L*k):=V1
    omega
   omega
  exact bb he t C r
 ·have G:2^L<=m/k:=by
   have h0:J*Y<=m+k:=by rw[V7];exact a5 (m+k) Y
   have v9:(k+1)*Y<=2*(m+k):=
    calc _<=(2*J)*Y:=mR Y Z
     _= 2*(J*Y):=V1
     _<=2*(m+k):=mL 2 h0
   have hr:2*k+2<=Y:=by
    have:10*k+14<=2*k*L:=by have:=mL (2*k) w;omega
    omega
   have hs:k*k<=m:=by
    have h1':(k+1)*(2*k+2)<=2*(m+k):=Y5 (mL (k+1) hr) v9
    have:2*(k*k)+2*k<=(k+1)*(2*k+2):=by
     calc _<=2*(k*k)+2*k+(2*k+2):=Ve _ _
      _= (k+1)*(2*k+2):=V1
    omega
   have R':k*2^L<=m:=Y5 (mL k R) hs;exact (Y2 c).mpr (by rw[V7];exact R')
  have t:2^(200*L*(k-k/a0))<=((m/k)^(k-k/a0))^200:=
   calc _= (2^L)^((k-k/a0)*200):=by rw[<-V4];congr 1;ring
    _<=(m/k)^((k-k/a0)*200):=pL G _
    _= ((m/k)^(k-k/a0))^200:=by rw[V4]
  have D:49*(m+k)<=k^2*L^2:=by
   have vf:50*m<=k^2*L^2:=by unfold C_den C_num at hhi;rw[one_mul]at hhi;exact hhi
   have U:2450<=k:=Y5 V0 (Y5 bn o)
   have:50*49*k<=k^2*L^2:=
    calc _= 2450*k:=V1
     _<=k*k:=mR k U
     _= k^2:=V1
     _<=k^2*L^2:=Vw _ (pP (Z:0< L))
   omega
  have H:s⊆T:=subset_trans (Ya _ _) (b5 m n k J a0 b0);have z:∀a∈s,(m+k)/a.1<=2^(L+L/20):=λa hp=>by
   have v1:k< 2*a.1:=(Yu hp).2
   have ha:(m+k)/a.1<=k*L^2:=a4 (
    calc (m+k)/a.1*k<=(m+k)/a.1*(2*a.1):=mL _ (Y6 v1)
     _= 2*(a.1*((m+k)/a.1)):=V1
     _<=2*(m+k):=mL 2 (a5 (m+k) a.1)
     _<=49*(m+k):=mR _ V0
     _<=k^2*L^2:=D
     _= k*L^2*k:=V1) c
   have:=br w
   calc (m+k)/a.1<=k*L^2:=ha
    _<=2^(L+1)*(2^(Nat.log 2 L+1))^2:=mM (b9 k) (pL (b9 L) 2)
    _= 2^(L+1+2*(Nat.log 2 L+1)):=by rw[<-V4,<-V5,V7 _ 2]
    _<=2^(L+L/20):=V3 Z
  have Q:196*T.card<=52*k:=by
   have O:=fa (Y:=Y) x Z h9 q;have ht:4*k^2*L^2<=26*Y^2:=by
    have hg:41<=Y:=Y5 V0 u;have hw:40*Y+16<=Y^2:=
     calc _<=41*Y:=Z
      _<=Y*Y:=mR Y hg
      _= Y^2:=V1
    calc 4*k^2*L^2=(2*k*L)^2:=V1
     _<=(5*Y+4)^2:=pL h8 2
     _= 25*Y^2+(40*Y+16):=V1
     _<=25*Y^2+Y^2:=aL hw _
     _= 26*Y^2:=V1
   have hj:49*(4*k^2*L^2)*T.card<=52*(k^2*L^2)*k:=
    calc _<=49*(26*Y^2)*T.card:=mR _ (mL 49 ht)
     _= 26*49*(Y^2*T.card):=V1
     _<=26*49*(2*(m+k)*k):=mL _ O
     _= 52*(49*(m+k))*k:=V1
     _<=52*(k^2*L^2)*k:=mR k (mL 52 D)
   exact a4 (
    calc 196*T.card*(k^2*L^2)=49*(4*k^2*L^2)*T.card:=V1
     _<=52*(k^2*L^2)*k:=hj
     _= 52*k*(k^2*L^2):=V1) (mP (pP c) (pP Z))
  have V:∏a∈s,((m+k)/a.1)<=2^((L+L/20)*T.card):=
   calc _<=∏_pair∈s,2^(L+L/20):=a8 z
    _= 2^((L+L/20)*s.card):=by rw[prod_const,<-V4]
    _<=2^((L+L/20)*T.card):=V3 (mL _ (Y9 H))
  have P:200*((L+L/20)*T.card)<=57*L*k:=a3 (by
   have va:20*(L+L/20)<=21*L:=Z
   calc 196*20*(200*((L+L/20)*T.card))=200*(20*(L+L/20))*(196*T.card):=V1
    _<=200*(21*L)*(52*k):=mM (mL 200 va) Q
    _= 218400*L*k:=V1
    _<=223440*L*k:=mR k (mR L V0)
    _= 196*20*(57*L*k):=V1) V0
  have I:(∏p∈P3,p)^200<=2^(6400*k+57*L*k):=
   calc _<=(2^((3*L+10)*e)*2^((L+L/20)*T.card))^200:=
         pL (Y5 E (mM g V)) 200
    _= 2^(200*((3*L+10)*e)+200*((L+L/20)*T.card)):=by rw[V6,<-V4,<-V4,<-V5];congr 1;ring
    _<=2^(6400*k+57*L*k):=V3 (aA f P)
  have hS:(S.lcm id)^200<=2^(130*L*k+6400*k+57*L*k):=
   calc _<=2^(323*Y+k)*2^(6400*k+57*L*k):=Y5 h4 (mL _ I)
    _= 2^(323*Y+k+(6400*k+57*L*k)):=by rw[<-V5]
    _<=2^(130*L*k+6400*k+57*L*k):=V3 Z
  have C:((m+1)*S.lcm id)^200<=2^(k+(130*L*k+6400*k+57*L*k)):=by rw[V6,V5];exact mM (f9 o hhi) hS
  have r:k+(130*L*k+6400*k+57*L*k)< 200*L*(k-k/a0):=by
   have h6:40*k<=41*(k-k/a0):=Z;have hz:4096*k<=L*k:=mR k w;have vm:41*(k+(130*L*k+6400*k+57*L*k))< 41*(200*L*(k-k/a0)):=by
    have hb:8000*(L*k)<=41*(200*L*(k-k/a0)):=
     calc _= 200*L*(40*k):=V1
      _<=200*L*(41*(k-k/a0)):=mL _ h6
      _= 41*(200*L*(k-k/a0)):=V1
    have:130*L*k=130*(L*k):=V1
    have:57*L*k=57*(L*k):=V1
    omega
   omega
  exact bb he t C r
private theorem wall2_quadratic_closure (m n k:Nat) (hk:K_QUAD<=k) (hsep:n+k<=m) (hlo:324*k<=m) (hhi:C_den*m<=C_num*k^2*(Nat.log 2 k)^2):lInt m k≠lInt n k:=by
 intro heq;set L:=Nat.log 2 k;have s:4096<=L:=bm hk;have g:=bp hk;by_cases u:m<=k*2^(4*L/5)
 ·set Y:=(5*k+1)/2;have c:2^40<=Y:=Y5 bn (Y5 hk Z);by_cases b:ac m n k ((m+k)/Y)=∅
  ·refine fd (Y:=Y) (E_lb:=1660*k) hk hsep hhi heq (Y5 (a6 k L) Z) c b ?_ Z
   have f:324<=m/k:=(Y2 g).mpr hlo
   calc 2^(1660*k)<=(324^200)^k:=bd k
    _<=((m/k)^200)^k:=pL (pL f 200) k
    _= (m/k)^(200*k):=by rw[<-V4]
  ·obtain ⟨⟨a0,b0⟩,hp0,hmin⟩:=exists_min_image (ac m n k ((m+k)/Y)) Prod.fst (nonempty_iff_ne_empty.mpr b);have a:=b3.mp hp0;by_cases p:a0<=3
   ·exact ff hk hlo hhi heq Z p a.2.2.1 a.2.2.2.1 a.2.2.2.2.2.2 a.2.2.2.2.1 a.2.2.2.2.2.1
   ·by_cases j:m<=4096*k
    ·by_cases q:a0=4
     ·subst q;exact fq hk hlo j hhi heq a.2.2.1 a.2.2.2.1 a.2.2.2.2.2.2 a.2.2.2.2.1 a.2.2.2.2.2.1
     ·exact fs hk hsep hlo j hhi heq Z hp0 hmin
    ·exact ft hk hsep Z u hhi heq Z hp0 hmin
 ·set Y:=(2*k*L)/5;have d:5*Y<=2*k*L:=a5 (2*k*L) 5;have r:2*k*L<=5*Y+4:=by have:=Yc (2*k*L) (V0:0< 5);omega
  have h:k<=Y:=by
   have:5*k+4<=2*k*L:=by have:=mL (2*k) s;omega
   omega
  have c:2^40<=Y:=Y5 bn (Y5 hk h);have e:k*2^(4*Nat.log 2 k/5)< m:=by change k*2^(4*L/5)< m;omega
  by_cases b:ac m n k ((m+k)/Y)=∅
  ·refine fd (Y:=Y) (E_lb:=200*(4*L/5)*k) hk hsep hhi heq (Y5 (a6 k L) h) c b ?_ ?_
   ·have f:2^(4*L/5)<=m/k:=(Y2 g).mpr (by rw[V7];omega)
    calc 2^(200*(4*L/5)*k)=(2^(4*L/5))^(200*k):=by rw[<-V4];congr 1;ring
     _<=(m/k)^(200*k):=pL f _
   ·have t:4*L-4<=5*(4*L/5):=Z;have x:4096*k<=L*k:=mR k s
    have:5*(323*Y+2*k)< 5*(200*(4*L/5)*k):=by
     have w:323*(5*Y)<=323*(2*k*L):=mL 323 d;have h4':200*(4*L-4)*k<=5*(200*(4*L/5)*k):=by
      calc _<=200*(5*(4*L/5))*k:=mR k (mL 200 t)
       _= 5*(200*(4*L/5)*k):=V1
     have v:800*(L*k)<=200*(4*L-4)*k+800*k:=by
      have:4*L<=(4*L-4)+4:=Z
      calc 800*(L*k)=200*(4*L)*k:=V1
       _<=200*((4*L-4)+4)*k:=mR k (mL 200 this)
       _= 200*(4*L-4)*k+800*k:=V1
     have:2*k*L=2*(L*k):=V1
     omega
    omega
  ·obtain ⟨⟨a0,b0⟩,hp0,hmin⟩:=exists_min_image (ac m n k ((m+k)/Y)) Prod.fst (nonempty_iff_ne_empty.mpr b);have a:=b3.mp hp0;by_cases o:a0<=40
   ·exact fg hk (Y6 e) hhi heq Z o a.2.2.1 a.2.2.2.1 a.2.2.2.2.2.2 a.2.2.2.2.1 a.2.2.2.2.2.1
   ·exact fu hk hsep e hhi heq Z hp0 hmin
private theorem wall2_quadratic_4k2 (m n k:Nat) (hk:K_QUAD<=k) (hsep:n+k<=m) (hlo:324*k<=m) (hhi:m<=4*k^2):lInt m k≠lInt n k:=by
 have b:4096<=Nat.log 2 k:=bm hk;refine wall2_quadratic_closure m n k hk hsep hlo ?_;unfold C_den C_num;have a:200<=(Nat.log 2 k)^2:=by nlinarith
 calc 50*m<=50*(4*k^2):=mL 50 hhi
  _= 200*k^2:=V1
  _<=(Nat.log 2 k)^2*k^2:=mR _ a
  _= 1*k^2*(Nat.log 2 k)^2:=V1
private theorem wall2_beyond_bhp (m n k:Nat) (hk:K_BHP<=k) (hsep:n+k<=m) (hlo:324*k<=m) (hbhp:m^100<=k^191):lInt m k≠lInt n k:=by
 have b:=bp hk;have a:m^100<=(k^2)^100:=Y5 hbhp (by rw[<-V4];exact pR b V0)
 have:=bc (V0:0< 100) a
 exact wall2_quadratic_4k2 m n k hk hsep hlo Z
end OMA677QuadClosure

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1.H2 := by
  intro m n k hk hsep hlo hhi
  exact OMA677QuadClosure.wall2_quadratic_closure m n k hk hsep hlo
    (by simpa [OMA677QuadClosure.C_den, OMA677QuadClosure.C_num] using hhi)
