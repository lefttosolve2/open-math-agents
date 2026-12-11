import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H2_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

namespace OMA677LinSub1
open Finset
private lemma mL {a b:Nat}(k:Nat)(h:a<=b):k*a<=k*b:=Nat.mul_le_mul_left k h
private lemma mR {a b:Nat}(k:Nat)(h:a<=b):a*k<=b*k:=Nat.mul_le_mul_right k h
private lemma mM {a b c d:Nat}(h1:a<=b)(h2:c<=d):a*c<=b*d:=Nat.mul_le_mul h1 h2
private lemma pL {a b:Nat}(h:a<=b)(k:Nat):a^k<=b^k:=Nat.pow_le_pow_left h k
private lemma pR {a m n:Nat}(ha:0<a)(h:m<=n):a^m<=a^n:=Nat.pow_le_pow_right ha h
private lemma aL {a b:Nat}(h:a<=b)(k:Nat):k+a<=k+b:=Nat.add_le_add_left h k
private lemma aR {a b:Nat}(h:a<=b)(k:Nat):a+k<=b+k:=Nat.add_le_add_right h k
private lemma dC {a b:Nat}(h:a∣b):a*(b/a)=b:=Nat.mul_div_cancel' h
private lemma dL (a b:Nat):b*(a/b)<=a:=Nat.mul_div_le a b
private lemma mP {a b:Nat}(ha:0<a)(hb:0<b):0<a*b:=Nat.mul_pos ha hb
private lemma pP {a n:Nat}(ha:0<a):0<a^n:=Nat.pow_pos ha
private lemma fP (n:Nat):0<n.factorial:=Nat.factorial_pos n
private lemma nG {a b:Nat}(h:a<b):b≠a:=Nat.ne_of_gt h
private lemma lM {a b c:Nat}(h:a*b<=a*c)(ha:0<a):b<=c:=Nat.le_of_mul_le_mul_left h ha
private lemma rM {a b c:Nat}(h:b*a<=c*a)(ha:0<a):b<=c:=Nat.le_of_mul_le_mul_right h ha
private lemma dD {a b:Nat}(hb:0<b)(h:a∣b):a<=b:=Nat.le_of_dvd hb h
private lemma iM {x y z:Nat}(hz:0<z):x<=y/z<->x*z<=y:=Nat.le_div_iff_mul_le hz
private lemma iL {x y z:Nat}(hz:0<z):y/z<x<->y<x*z:=Nat.div_lt_iff_lt_mul hz
private lemma lT {a b c:Nat}(h1:a<=b)(h2:b<=c):a<=c:=le_trans h1 h2
private lemma fF {p n B:Nat}(hp:p.Prime)(h:Nat.log p n<B):n.factorial.factorization p=∑ j∈Ico 1 B,n/p^j:=Nat.factorization_factorial hp h
private lemma mIo {a b x:Nat}:x∈Ioc a b<->a<x/\x<=b:=mem_Ioc
private lemma mIc {a b x:Nat}:x∈Icc a b<->a<=x/\x<=b:=mem_Icc
private lemma mFl {α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p<->a∈s/\p a:=mem_filter
private lemma bE {a b:Nat}:(Nat.ble a b=true)=(a<=b):=Nat.ble_eq
private lemma sAD {α:Type*}{s:Finset α}{f g:α->Nat}:∑ x∈s,(f x+g x)=∑ x∈s,f x+∑ x∈s,g x:=sum_add_distrib
private lemma sSL {α:Type*}{s:Finset α}{f g:α->Nat}(h:∀ x∈s,f x<=g x):∑ x∈s,f x<=∑ x∈s,g x:=sum_le_sum h
private lemma dD2 {a b:Nat}(h:a∣b):b/a∣b:=Nat.div_dvd_of_dvd h
private lemma sAC {a b:Nat}(h:a<=b):b-a+a=b:=Nat.sub_add_cancel h
private lemma dLS (a b:Nat):a/b<=a:=Nat.div_le_self a b
private lemma pDP {a b:Nat}(h:a∣b)(hb:0<b):0<a:=Nat.pos_of_dvd_of_pos h hb
private lemma lLP {b k n:Nat}(hb:1<b)(h:b^k<=n):k<=Nat.log b n:=Nat.le_log_of_pow_le hb h
private lemma pM (a m n:Nat):a^(m*n)=(a^m)^n:=pow_mul a m n
private lemma mPw (a b n:Nat):(a*b)^n=a^n*b^n:=mul_pow a b n
private lemma pA (a m n:Nat):a^(m+n)=a^m*a^n:=pow_add a m n
private lemma mC (a b:Nat):a*b=b*a:=mul_comm a b
private lemma pS (a n:Nat):a^(n+1)=a^n*a:=pow_succ a n
private lemma pS2 (a n:Nat):a^(n+1)=a*a^n:=pow_succ' a n
private lemma sCg {α:Type*}{s t:Finset α}{f g:α->Nat}(h1:s=t)(h2:∀ x∈t,f x=g x):∑ x∈s,f x=∑ x∈t,g x:=sum_congr h1 h2
private lemma bAT {a b:Bool}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
private lemma bOT {a b:Bool}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
private lemma dDM (a b c:Nat):a/b/c=a/(b*c):=Nat.div_div_eq_div_mul a b c
private lemma lLS {b:Nat}(hb:1<b)(n:Nat):n<b^(Nat.log b n+1):=Nat.lt_pow_succ_log_self hb n
private lemma lLL {b k n:Nat}(hn:n≠0)(h:n<b^k):Nat.log b n<k:=Nat.log_lt_of_lt_pow hn h
private lemma cIo (a b:Nat):(Ioc a b).card=b-a:=Nat.card_Ioc a b
private lemma cIc (a b:Nat):(Icc a b).card=b+1-a:=Nat.card_Icc a b
private lemma dAM (a b:Nat):b*(a/b)+a%b=a:=Nat.div_add_mod a b
private lemma mLt (a:Nat){b:Nat}(h:0<b):a%b<b:=Nat.mod_lt a h
private lemma oPD (a p:Nat):p^(a.factorization p)∣a:=Nat.ordProj_dvd a p
private lemma lMD (a:Nat){b:Nat}(h:0<b):a<b*(a/b+1):=Nat.lt_mul_div_succ a h
private lemma dET {p:Prop}[Decidable p]:(decide p=true)=p:=decide_eq_true_eq
private lemma mDv {a b:Nat}:a∈b.divisors<->a∣b/\b≠0:=Nat.mem_divisors
private lemma mDR {b:Nat}(c:Nat)(h:0<b):(b*c)/b=c:=Nat.mul_div_right c h
private lemma fSc (n:Nat):(n+1).factorial=(n+1)*n.factorial:=Nat.factorial_succ n
private lemma sSS {α:Type*}{s t:Finset α}{f:α->Nat}(h:s⊆t):∑ x∈s,f x<=∑ x∈t,f x:=sum_le_sum_of_subset h
private lemma cLC {α:Type*}{s t:Finset α}(h:s⊆t):s.card<=t.card:=card_le_card h
private lemma sEM (a b:Nat):a•b=a*b:=smul_eq_mul a b
private lemma sCn {α:Type*}{s:Finset α}(c:Nat):∑ _x∈s,c=s.card•c:=sum_const c
private lemma mSm {α:Type*}(s:Finset α)(f:α->Nat)(a:Nat):a*∑ x∈s,f x=∑ x∈s,a*f x:=mul_sum s f a
private lemma sMl {α:Type*}(s:Finset α)(f:α->Nat)(a:Nat):(∑ x∈s,f x)*a=∑ x∈s,f x*a:=sum_mul s f a
private lemma aSL (a b:Nat):a+b-a=b:=Nat.add_sub_cancel_left a b
private lemma aSC {a b:Nat}(h:a<=b):a+(b-a)=b:=Nat.add_sub_cancel' h
private lemma eML {a b c:Nat}(ha:0<a)(h:a*b=a*c):b=c:=Nat.eq_of_mul_eq_mul_left ha h
private lemma lMC {α β:Type*}(f:α->β)(a:α)(l:List α):(a::l).map f=f a::l.map f:=List.map_cons
private lemma lSC (a:Nat)(l:List Nat):(a::l).sum=a+l.sum:=List.sum_cons
private lemma lPC (a:Nat)(l:List Nat):(a::l).prod=a*l.prod:=List.prod_cons
private lemma fSb {α:Type*}(p:α->Prop)[DecidablePred p](s:Finset α):s.filter p⊆s:=filter_subset p s
private lemma sFl {α:Type*}{s:Finset α}(p:α->Prop)[DecidablePred p](f:α->Nat):∑ x∈s.filter p,f x=∑ x∈s,if p x then f x else 0:=sum_filter p f
private lemma pLP {α:Type*}{s:Finset α}{f g:α->Nat}(h:∀ x∈s,f x<=g x):∏ x∈s,f x<=∏ x∈s,g x:=prod_le_prod' h
private lemma aSE {α:Type*}[DecidableEq α](s:Finset α)(f:α->Nat){a:α}(h:a∈s):f a+∑ x∈s.erase a,f x=∑ x∈s,f x:=add_sum_erase s f h
private lemma nNE {α:Type*}{s:Finset α}:¬ s.Nonempty<->s=∅:=not_nonempty_iff_eq_empty
private def K_L:Nat:=350942051774630297520
private def K_LIN:Nat:=2^512
private def primeCount (a b:Nat):Nat:=((Ioc a b).filter Nat.Prime).card
private def coprimeSlice (m k a0:Nat):Finset Nat:=if a0<=1 then Ioc m (m+k) else (Ioc m (m+k)).filter (fun x=>¬ a0∣x)
private def lInt (s k:Nat):Nat:=(Ioc s (s+k)).lcm id
private def prodInterval (s k:Nat):Nat:=∏ i∈Ioc s (s+k),i
private def L_nat (k:Nat):Nat:=(Icc 1 k).lcm id
private def primesIn (Y W:Nat):Finset Nat:=(Ioc Y W).filter Nat.Prime
private lemma L_eq0 (k:Nat):L_nat k=lInt 0 k:=by
 unfold L_nat lInt;congr 1;ext x;simp only[mIc,mIo,zero_add];omega
private lemma iPo {s k x:Nat} (hx:x∈Ioc s (s+k)):0 < x:=by have:=mIo.mp hx;omega
private lemma lPS (S:Finset Nat):S.lcm id∣∏ x∈S,x :=
 lcm_dvd fun _ hx=>dvd_prod_of_mem id hx
private lemma lPo {S:Finset Nat}(h:∀ x∈S,0 < x):0 < S.lcm id :=
 pDP (lPS S) (Finset.prod_pos h)
private lemma lDP (s k:Nat):lInt s k∣prodInterval s k:=lPS _
private lemma pPo (s k:Nat):0 < prodInterval s k:=Finset.prod_pos fun _ hx=>iPo hx
private lemma lPs (s k:Nat):0 < lInt s k:=lPo fun _ hx=>iPo hx
private lemma lP0 (k:Nat):0 < L_nat k:=by rw[L_eq0];exact lPs 0 k
private lemma dPo (s k:Nat):0 < prodInterval s k/lInt s k:=by
 have h:=dC (lDP s k);exact Nat.pos_of_ne_zero fun h0=>by rw[h0,mul_zero] at h;exact nG (pPo s k) h.symm
private lemma fM {a b p:Nat}(ha:0 < a)(hb:0 < b):(a*b).factorization p=a.factorization p+b.factorization p:=by
 rw[Nat.factorization_mul (nG ha) (nG hb),Finsupp.add_apply]
private lemma fPw (a k p:Nat):(a^k).factorization p=k*a.factorization p:=by
 rw[Nat.factorization_pow,Finsupp.smul_apply,sEM]
private lemma dOF {a b:Nat}(ha:0 < a)(hb:0 < b)(h:∀ p,p.Prime->a.factorization p<=b.factorization p):a∣b:=by
 rw[<-Nat.factorization_le_iff_dvd (nG ha) (nG hb)]
 intro p;by_cases hp:p.Prime
 . exact h p hp
 . simp[Nat.factorization_eq_zero_of_not_prime _ hp]
private lemma le_of_pow_le {a b k:Nat}(hk:0 < k)(h:a^k<=b^k):a<=b:=by
 by_contra hlt;exact Nat.not_lt.mpr h (Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) (by omega))
private lemma lL2 (p x n:Nat)(h:x<=n):Nat.log p x < n+2:=by
 by_cases h0:x=0
 . subst h0;simp
 . exact lt_of_lt_of_le (Nat.log_lt_self p h0) (by omega)
private lemma fac_prod_set {S:Finset Nat}(hS:∀ x∈S,0 < x)(p:Nat):(∏ x∈S,x).factorization p = ∑ x∈S,x.factorization p:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih =>
   rw[prod_insert ha,sum_insert ha,
     fM (hS a (mem_insert_self a s)) (Finset.prod_pos fun x hx=>hS x (mem_insert_of_mem hx)),
     ih fun x hx=>hS x (mem_insert_of_mem hx)]
private lemma fac_eq_sum_dvd {x p B:Nat}(hx:0 < x)(hp:p.Prime)(hB:Nat.log p x < B):x.factorization p = ∑ j∈Ico 1 B,if p^j∣x then 1 else 0:=by
 rw[sum_ite,sum_const_zero,add_zero,sCn,sEM,mul_one]
 suffices h:(Ico 1 B).filter (fun j=>p^j∣x)=Icc 1 (x.factorization p) by
   rw[h,cIc];omega
 ext j;simp only[mFl,mem_Ico,mIc,hp.pow_dvd_iff_le_factorization (nG hx)]
 have hle:x.factorization p<=Nat.log p x :=
   lLP hp.one_lt (dD hx (oPD x p))
 omega
private lemma fPS {S:Finset Nat}(hS:∀ x∈S,0 < x){p B:Nat}(hp:p.Prime)(hB:∀ x∈S,Nat.log p x < B):(∏ x∈S,x).factorization p = ∑ j∈Ico 1 B,(S.filter (fun x=>p^j∣x)).card:=by
 rw[fac_prod_set hS,
   sCg rfl fun x hx=>fac_eq_sum_dvd (hS x hx) hp (hB x hx),sum_comm]
 refine sCg rfl fun j _=>?_
 rw[sum_ite,sum_const_zero,add_zero,sCn,sEM,mul_one]
private lemma fLS {S:Finset Nat}(hS:∀ x∈S,0 < x){p B:Nat}(hp:p.Prime)(hB:∀ x∈S,Nat.log p x < B):(S.lcm id).factorization p = ∑ j∈Ico 1 B,if 1<=(S.filter (fun x=>p^j∣x)).card then 1 else 0:=by
 rw[sum_ite,sum_const_zero,add_zero,sCn,sEM,mul_one]
 suffices h:(Ico 1 B).filter (fun j=>1<=(S.filter (fun x=>p^j∣x)).card) =
     Icc 1 ((S.lcm id).factorization p) by rw[h,cIc];omega
 have hsup:(S.lcm id).factorization p=S.sup (fun a=>a.factorization p) :=
   Finset.factorization_lcm (fun a ha=>nG (hS a ha)) p
 ext j;simp only[mFl,mem_Ico,mIc,hsup]
 have hiff:1<=j->(1<=(S.filter (fun x=>p^j∣x)).card<->j<=S.sup (fun a=>a.factorization p)):=by
   intro hj1;rw[Nat.one_le_iff_ne_zero,ne_eq,card_eq_zero,filter_eq_empty_iff]
   constructor
   . intro hne
     have hex:∃ x∈S,p^j∣x:=by
       by_contra hno;exact hne fun x hx hd=>hno ⟨x,hx,hd⟩
     obtain ⟨x,hx,hd⟩:=hex;exact lT ((hp.pow_dvd_iff_le_factorization (nG (hS x hx))).mp hd)
       (le_sup (f:=fun a=>a.factorization p) hx)
   . intro hle hall
     have:S.sup (fun a=>a.factorization p)<=j-1:=Finset.sup_le fun x hx=>by
       have hnd:=hall hx;rw[hp.pow_dvd_iff_le_factorization (nG (hS x hx))] at hnd;omega
     omega
 constructor
 . rintro ⟨⟨hj1,_⟩,hc⟩;exact ⟨hj1,(hiff hj1).mp hc⟩
 . rintro ⟨hj1,hle⟩;have hc:=(hiff hj1).mpr hle
   have hltB:j < B:=by
     have:S.sup (fun a=>a.factorization p) < B:=by
       by_cases hne:S.Nonempty
       . obtain ⟨x,hx,hmx⟩:=exists_mem_eq_sup S hne (fun a=>a.factorization p)
         rw[hmx]
         exact lt_of_le_of_lt (lLP hp.one_lt (dD (hS x hx) (oPD x p))) (hB x hx)
       . rw[nNE.mp hne] at hle;simp only[Finset.sup_empty,bot_eq_zero] at hle;omega
     omega
   exact ⟨⟨hj1,hltB⟩,hc⟩
private lemma cFD (s k d:Nat)(hd:0 < d):((Ioc s (s+k)).filter (fun x=>d∣x)).card=(s+k)/d-s/d:=by
 have hbij:((Ioc s (s+k)).filter (fun x=>d∣x)).card=(Ioc (s/d) ((s+k)/d)).card:=by
   symm
   refine card_bij (fun q _=>d*q) ?_ ?_ ?_
   . intro q hq;have hq':=mIo.mp hq
     refine mFl.mpr ⟨mIo.mpr ⟨?_,?_⟩,dvd_mul_right d q⟩
     . exact lt_of_lt_of_le (lMD s hd) (mL d (by omega))
     . exact lT (mL d hq'.2) (dL (s+k) d)
   . intro q1 _ q2 _ heq;exact eML hd heq
   . intro x hx;obtain ⟨hxi,⟨q,rfl⟩⟩:=mFl.mp hx;have hx':=mIo.mp hxi
     refine ⟨q,mIo.mpr ⟨?_,?_⟩,rfl⟩
     . exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (dL s d) hx'.1)
     . exact (iM hd).mpr (by rw[mC];exact hx'.2)
 rw[hbij,cIo]
private lemma fL {k p:Nat}(hp:p.Prime):(L_nat k).factorization p=Nat.log p k:=by
 rw[L_eq0,lInt,Finset.factorization_lcm (f:=id) (fun _ ha=>nG (iPo ha)) p]
 refine le_antisymm (Finset.sup_le fun a ha=>?_) ?_
 . have:=mIo.mp ha
   exact lLP hp.one_lt (lT (dD (by omega) (oPD a p)) (by omega))
 . by_cases hk:k=0
   . subst hk;simp
   . have hm:p^Nat.log p k∈Ioc 0 (0+k):=by rw[mIo,zero_add];exact ⟨pP hp.pos,Nat.pow_log_le_self p hk⟩
     have hf:(p^Nat.log p k).factorization p=Nat.log p k:=by rw[fPw,hp.factorization_self,mul_one]
     rw[<-hf];exact le_sup (f:=fun a=>a.factorization p) hm
private lemma lSm {p t B:Nat}(hp:p.Prime)(hB:Nat.log p t < B):Nat.log p t = ∑ j∈Ico 1 B,if 1<=t/p^j then 1 else 0:=by
 rw[<-fL hp,L_eq0,lInt,
   fLS (fun _ ha=>iPo ha) hp fun x hx =>
     lt_of_le_of_lt (Nat.log_mono_right (by have:=mIo.mp hx;omega)) hB]
 refine sCg rfl fun j _=>?_
 rw[cFD 0 t (p^j) (pP hp.pos),zero_add,Nat.zero_div,Nat.sub_zero]
private lemma fDS {s k p B:Nat} (hp:p.Prime) (hB:Nat.log p (s+k) < B):(prodInterval s k/lInt s k).factorization p = ∑ j∈Ico 1 B,((s+k)/p^j-s/p^j-1):=by
 have hB':∀ x∈Ioc s (s+k),Nat.log p x < B:=fun x hx =>
   lt_of_le_of_lt (Nat.log_mono_right (mIo.mp hx).2) hB
 have hmul:=congrArg (fun x=>x.factorization p) (dC (lDP s k));rw[fM (lPs s k) (dPo s k)] at hmul;rw[show (prodInterval s k).factorization p = ∑ j∈Ico 1 B,((s+k)/p^j-s/p^j) by
     rw[prodInterval,fPS (fun _ ha=>iPo ha) hp hB']
     exact sCg rfl fun j _=>cFD s k (p^j) (pP hp.pos),
   show (lInt s k).factorization p = ∑ j∈Ico 1 B,if 1<=(s+k)/p^j-s/p^j then 1 else 0 by
     rw[lInt,fLS (fun _ ha=>iPo ha) hp hB']
     exact sCg rfl fun j _=>by rw[cFD s k (p^j) (pP hp.pos)]] at hmul
 have hadd:∑ j∈Ico 1 B,((s+k)/p^j-s/p^j-1) +
     ∑ j∈Ico 1 B,(if 1<=(s+k)/p^j-s/p^j then 1 else 0) =
     ∑ j∈Ico 1 B,((s+k)/p^j-s/p^j):=by
   rw[<-sAD]
   exact sCg rfl fun j _=>by split_ifs <;> omega
 omega
private lemma dSP {s k d:Nat}(hk:1<=k)(hd:0 < d):(s+k)/d-s/d<=(k-1)/d+1:=by
 have:=dAM s d;have:=mLt s hd
 have:=dAM (k-1) d;have:=mLt (k-1) hd
 have hlt:s+k < d*(s/d+(k-1)/d+2):=by
   have:d*(s/d+(k-1)/d+2)=d*(s/d)+d*((k-1)/d)+d+d:=by ring
   omega
 have hdiv:(s+k)/d < s/d+(k-1)/d+2:=(iL hd).mpr (by rw[mC];exact hlt)
 exact Nat.sub_le_iff_le_add.mpr (by omega)
private lemma dAD (a b d:Nat)(hd:0 < d):a/d+b/d<=(a+b)/d :=
 (iM hd).mpr (by
   have:=dL a d;have:=dL b d
   have:(a/d+b/d)*d=d*(a/d)+d*(b/d):=by ring
   omega)
private lemma dDP (s k:Nat)(hk:1<=k):prodInterval s k/lInt s k∣(k-1).factorial :=
 dOF (dPo s k) (fP _) fun p hp=>by
   rw[fDS hp (lL2 p (s+k) (s+k) le_rfl),fF hp (lL2 p (k-1) (s+k) (by omega))]
   exact sSL fun j _=>by have:=dSP (s:=s) hk (pP hp.pos (n:=j));have:=Nat.zero_le ((k-1)/p^j);omega
private lemma fDL (s k:Nat):k.factorial∣(prodInterval s k/lInt s k)*L_nat k :=
 dOF (fP k) (mP (dPo s k) (lP0 k)) fun p hp=>by
   rw[fM (dPo s k) (lP0 k),fDS hp (lL2 p (s+k) (s+k) le_rfl),fL hp,
     lSm hp (lL2 p k (s+k) (by omega)),fF hp (lL2 p k (s+k) (by omega)),<-sAD]
   exact sSL fun j _=>by
     have:=dAD s k (p^j) (pP hp.pos (n:=j));split_ifs <;> omega
private theorem k_prod_dvd_fact_lcm {m k:Nat}(hk:1<=k):k*prodInterval m k∣k.factorial*lInt m k:=by
 have h1:k*(prodInterval m k/lInt m k)∣k.factorial:=by
   rw[<-Nat.mul_factorial_pred (by omega:k≠0)];exact Nat.mul_dvd_mul_left k (dDP m k hk)
 have hm:=Nat.mul_dvd_mul_right h1 (lInt m k);have hl:k*(prodInterval m k/lInt m k)*lInt m k=k*prodInterval m k:=by
   calc _=k*(lInt m k*(prodInterval m k/lInt m k)):=by ring
     _=k*prodInterval m k:=by rw[dC (lDP m k)]
 rwa[hl] at hm
private theorem ratio_upper_bound {m n k:Nat}(hk:1<=k)(hnm:n<=m)(heq:lInt m k=lInt n k):k*(m+k)^k<=L_nat k*(n+k)^k:=by
 have h1:k*(prodInterval m k/lInt m k)∣k.factorial:=by
   rw[<-Nat.mul_factorial_pred (by omega:k≠0)];exact Nat.mul_dvd_mul_left k (dDP m k hk)
 have hP:k*prodInterval m k<=prodInterval n k*L_nat k:=by
   apply dD (mP (pPo n k) (lP0 k))
   have hm:=Nat.mul_dvd_mul_left (lInt m k) (h1.trans (fDL n k));have hl:lInt m k*(k*(prodInterval m k/lInt m k))=k*prodInterval m k:=by
     calc _=k*(lInt m k*(prodInterval m k/lInt m k)):=by ring
       _=k*prodInterval m k:=by rw[dC (lDP m k)]
   have hr:lInt m k*((prodInterval n k/lInt n k)*L_nat k)=prodInterval n k*L_nat k:=by
     calc _=(lInt n k*(prodInterval n k/lInt n k))*L_nat k:=by rw[heq];ring
       _=prodInterval n k*L_nat k:=by rw[dC (lDP n k)]
   rwa[hl,hr] at hm
 have hsh:∀ s,prodInterval s k = ∏ i∈Icc 1 k,(s+i):=fun s =>
   prod_bij (fun x _=>x-s) (fun _ hx=>by have:=mIo.mp hx;exact mIc.mpr ⟨by omega,by omega⟩)
     (fun _ h1 _ h2 h=>by have:=mIo.mp h1;have:=mIo.mp h2;omega)
     (fun i hi=>by have:=mIc.mp hi;exact ⟨s+i,mIo.mpr ⟨by omega,by omega⟩,by omega⟩)
     (fun _ hx=>by have:=mIo.mp hx;omega)
 have hrat:prodInterval n k*(m+k)^k<=prodInterval m k*(n+k)^k:=by
   rw[hsh n,hsh m,show (m+k)^k = ∏ _i∈Icc 1 k,(m+k) by simp,
     show (n+k)^k = ∏ _i∈Icc 1 k,(n+k) by simp,<-prod_mul_distrib,<-prod_mul_distrib]
   exact pLP fun i hi=>by have:=mIc.mp hi;nlinarith
 apply lM _ (pPo n k)
 calc prodInterval n k*(k*(m+k)^k)=k*(prodInterval n k*(m+k)^k):=by ring
   _<=k*(prodInterval m k*(n+k)^k):=mL k hrat
   _=(k*prodInterval m k)*(n+k)^k:=by ring
   _<=(prodInterval n k*L_nat k)*(n+k)^k:=mR _ hP
   _=prodInterval n k*(L_nat k*(n+k)^k):=by ring
private theorem ratio_bound_of_L_nat_le {m n k P Q:Nat}(hk:1<=k)(hsep:n+k<=m)(heq:lInt m k=lInt n k)(hQ:0 < Q)(hL:Q^k*L_nat k<=P^k):Q*(m+k) < P*(n+k):=by
 have hk2:2<=k:=by
   by_contra hlt;obtain rfl:k=1:=by omega
   have h1:∀ s,lInt s 1=s+1:=fun s=>by
     unfold lInt;rw[show Ioc s (s+1)={s+1} by ext x;simp only[mIo,mem_singleton];omega];simp
   rw[h1 m,h1 n] at heq;omega
 have hpow:(Q*(m+k))^k < (P*(n+k))^k:=by
   have hpos:0 < (Q*(m+k))^k:=pP (mP hQ (by omega))
   calc (Q*(m+k))^k < 2*(Q*(m+k))^k:=by omega
     _<=k*(Q*(m+k))^k:=mR _ hk2
     _=Q^k*(k*(m+k)^k):=by rw[mPw];ring
     _<=Q^k*(L_nat k*(n+k)^k):=mL _ (ratio_upper_bound hk (by omega) heq)
     _=(Q^k*L_nat k)*(n+k)^k:=by ring
     _<=P^k*(n+k)^k:=mR _ hL
     _=(P*(n+k))^k:=by rw[mPw]
 by_contra hge;exact Nat.not_lt.mpr (pL (Nat.le_of_not_lt hge) k) hpow
private lemma pDL {s k p:Nat}(hp:p.Prime):p∣lInt s k<->∃ x∈Ioc s (s+k),p∣x :=
 ⟨fun hd=>hp.prime.exists_mem_finset_dvd (hd.trans (lDP s k)),fun ⟨_,hx,hpx⟩=>hpx.trans (dvd_lcm hx)⟩
private lemma lDC (a b:Nat)(hab:a<=b):L_nat (a+b)∣L_nat b*Nat.choose (a+b) a:=by
 have hcpos:0 < Nat.choose (a+b) a:=Nat.choose_pos (by omega)
 refine dOF (lP0 _) (mP (lP0 b) hcpos) fun p hp=>?_
 rw[fM (lP0 b) hcpos,fL hp,fL hp]
 set e:=Nat.log p (a+b)
 by_cases he0:e=0
 . omega
 . by_cases hle:p^e<=b
   . exact lT (lLP hp.one_lt hle) (Nat.le_add_right _ _)
   . have hab0:a+b≠0:=by intro h0;simp[e,h0] at he0
     have hpe:p^e<=a+b:=Nat.pow_log_le_self p hab0;have hprev:p^(e-1)<=b:=rM (a:=p) (by
       rw[<-pS,sAC (by omega:1<=e)]
       exact lT hpe (by have:=hp.two_le;nlinarith)) hp.pos
     have hlogb:e-1<=Nat.log p b:=lLP hp.one_lt hprev;have hch1:1<=(Nat.choose (a+b) a).factorization p:=by
       have hcm:=Nat.choose_mul_factorial_mul_factorial (show a<=a+b by omega)
       rw[aSL] at hcm
       have hfac:=congrArg (fun x=>x.factorization p) hcm;set B:=a+b+2;rw[fM (mP hcpos (fP a)) (fP b),
         fM hcpos (fP a),
         fF hp (lL2 p a (a+b) (by omega)),
         fF hp (lL2 p b (a+b) (by omega)),
         fF hp (lL2 p (a+b) (a+b) le_rfl)] at hfac
       have hemem:e∈Ico 1 B:=mem_Ico.mpr ⟨by omega,lL2 p (a+b) (a+b) le_rfl⟩
       have hsum_le:(∑ j∈Ico 1 B,a/p^j)+(∑ j∈Ico 1 B,b/p^j)+1 <=
           ∑ j∈Ico 1 B,(a+b)/p^j:=by
         rw[<-sAD,<-aSE _ _ hemem,<-aSE _ _ hemem]
         have hrest:∑ j∈(Ico 1 B).erase e,(a/p^j+b/p^j) <=
             ∑ j∈(Ico 1 B).erase e,(a+b)/p^j :=
           sSL fun j _=>dAD a b (p^j) (pP hp.pos)
         have ha0:a/p^e=0:=Nat.div_eq_of_lt (by omega)
         have hb0:b/p^e=0:=Nat.div_eq_of_lt (by omega)
         have hab1:1<=(a+b)/p^e:=(iM (pP hp.pos)).mpr (by simpa using hpe)
         omega
       dsimp only[B] at hsum_le;omega
     omega
private theorem L_nat_le_4_pow (k:Nat):L_nat k<=4^k:=by
 induction k using Nat.strong_induction_on with
 | _ k ih =>
   by_cases hk:k<=1
   . interval_cases k <;> decide
   . rcases Nat.even_or_odd' k with ⟨m,rfl | rfl⟩
     . have hm:1<=m:=by omega
       have hc:Nat.choose (2*m) m<=4^m:=by
         have h1:Nat.choose (2*m) m<=∑ i∈range (2*m+1),Nat.choose (2*m) i :=
           single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr (by omega))
         rw[Nat.sum_range_choose,show (2:Nat)^(2*m)=4^m by rw[pM];rfl] at h1;exact h1
       have hd:=dD (mP (lP0 m) (Nat.choose_pos (by omega)))
         (show L_nat (2*m)∣L_nat m*Nat.choose (2*m) m by rw[two_mul];exact lDC m m le_rfl)
       calc L_nat (2*m)<=L_nat m*Nat.choose (2*m) m:=hd
         _<=4^m*4^m:=mM (ih m (by omega)) hc
         _=4^(2*m):=by rw[<-pA,two_mul]
     . have hm:1<=m:=by omega
       have hc:Nat.choose (2*m+1) m<=4^m:=by
         have h2:Nat.choose (2*m+1) m+Nat.choose (2*m+1) (m+1) <=
             ∑ i∈range (2*m+2),Nat.choose (2*m+1) i:=by
           have hsub:({m,m+1}:Finset Nat)⊆range (2*m+2):=fun x hx=>by
             simp only[mem_insert,mem_singleton] at hx;exact mem_range.mpr (by omega)
           simpa[sum_pair (by omega:m≠m+1)] using
             sSS (f:=fun i=>Nat.choose (2*m+1) i) hsub
         have hsym:Nat.choose (2*m+1) (m+1)=Nat.choose (2*m+1) m:=by
           rw[show 2*m+1=m+(m+1) by omega];exact (Nat.choose_symm_add (a:=m) (b:=m+1)).symm
         rw[Nat.sum_range_choose,hsym,pS2,show (2:Nat)^(2*m)=4^m by rw[pM];rfl] at h2
         omega
       have hd:=dD (mP (lP0 (m+1)) (Nat.choose_pos (by omega)))
         (show L_nat (2*m+1)∣L_nat (m+1)*Nat.choose (2*m+1) m by
           rw[show 2*m+1=m+(m+1) by omega];exact lDC m (m+1) (by omega))
       calc L_nat (2*m+1)<=L_nat (m+1)*Nat.choose (2*m+1) m:=hd
         _<=4^(m+1)*4^m:=mM (ih (m+1) (by omega)) hc
         _=4^(2*m+1):=by rw[<-pA];congr 1;omega
private def bA (a:Nat):Nat->Nat->Nat
 | 0,_=>1
 | d+1,n=>if n=0 then 1 else let h:=bA a d (n/2);if n % 2=0 then h*h else h*h*a
private lemma bPE (a d n:Nat)(hn:n < 2^d):bA a d n=a^n:=by
 induction d generalizing n with
 | zero =>
   obtain rfl:n=0:=by omega
   rfl
 | succ d ih =>
   unfold bA;dsimp only;by_cases h0:n=0
   . subst h0;simp
   . rw[if_neg h0,ih (n/2) (by rw[pS] at hn;omega)]
     split_ifs with hev
     . rw[<-pA];congr 1;omega
     . rw[<-pA,<-pS];congr 1;omega
private lemma bR1 (A d:Nat):∀ R,A^R+R*d*A^(R-1)<=(A+d)^R
 | 0=>by simp
 | 1=>by simp
 | R+2=>by
   have ih:=mR (A+d) (bR1 A d (R+1));rw[show R+1-1=R by omega] at ih
   rw[show R+2-1=R+1 by omega,pS (A+d),pS A (R+1)]
   have h2:(A^(R+1)+(R+1)*d*A^R)*(A+d) =
       A^(R+1)*A+(R+2)*d*(A^R*A)+(R+1)*d*d*A^R:=by rw[pS A R];ring
   rw[pS A R] at ih h2 ⊢;omega
private lemma bR2 {A B R:Nat} (hR:1<=R) (hAB:A<=B) (h:A<=R*(B-A)):2*A^R<=B^R:=by
 have h1:=bR1 A (B-A) R;rw[aSC hAB] at h1;have h2:A^R=A*A^(R-1):=by conv_lhs=>rw[show R=(R-1)+1 by omega,pS2]
 calc 2*A^R=A^R+A*A^(R-1):=by omega
   _<=A^R+R*(B-A)*A^(R-1):=aL (mR _ h) _
   _<=B^R:=h1
private lemma aPL (n Q:Nat):∀ j,2*j*Q<=n->(n+Q)^j*n<=(n+2*j*Q)*n^j
 | 0,_=>by simp
 | j+1,h=>by
   have hprev:2*j*Q<=n:=lT (mR Q (by omega)) h
   have ih:=aPL n Q j hprev;have hstep:(n+2*j*Q)*(n+Q)<=(n+2*(j+1)*Q)*n:=by
     have:2*j*Q*Q<=n*Q:=mR Q hprev
     nlinarith
   calc (n+Q)^(j+1)*n=((n+Q)^j*n)*(n+Q):=by rw[pS];ring
     _<=((n+2*j*Q)*n^j)*(n+Q):=mR _ ih
     _=((n+2*j*Q)*(n+Q))*n^j:=by ring
     _<=((n+2*(j+1)*Q)*n)*n^j:=mR _ hstep
     _=(n+2*(j+1)*Q)*n^(j+1):=by rw[pS];ring
private lemma aP2 {n Q k:Nat}(h:2*k*Q<=n)(hn:0 < n):(n+Q)^k<=2*n^k :=
 rM (calc (n+Q)^k*n<=(n+2*k*Q)*n^k:=aPL n Q k h
   _<=(2*n)*n^k:=mR _ (by omega)
   _=2*n^k*n:=by ring) hn
private lemma pMR {a b u v c:Nat}(hab:a<=b)(huv:u<=v)(ha:0 < a)(h:b^v<=c*a^v):b^u<=c*a^u:=by
 apply rM _ (pP ha (n:=v-u))
 calc b^u*a^(v-u)<=b^u*b^(v-u):=mL _ (pL hab _)
   _=b^v:=by rw[<-pA,aSC huv]
   _<=c*a^v:=h
   _=c*a^u*a^(v-u):=by rw[mul_assoc,<-pA,aSC huv]
private lemma dFU (m d:Nat):∀ u B,d*(m+u)<=B->d^u*(m+u).factorial<=B^u*m.factorial
 | 0,_,_=>by simp
 | u+1,B,h=>by
   rw[<-Nat.add_assoc,fSc,pS2 d u,pS2 B u]
   calc d*d^u*((m+u+1)*(m+u).factorial)=(d*(m+u+1))*(d^u*(m+u).factorial):=by ring
     _<=B*(B^u*m.factorial):=mM h (dFU m d u B (lT (mL d (by omega)) h))
     _=B*B^u*m.factorial:=by ring
private lemma dFL (m d:Nat):∀ u A,A<=d*(m+1)->A^u*m.factorial<=d^u*(m+u).factorial
 | 0,_,_=>by simp
 | u+1,A,h=>by
   rw[<-Nat.add_assoc,fSc,pS2 A u,pS2 d u]
   calc A*A^u*m.factorial=A*(A^u*m.factorial):=by ring
     _<=(d*(m+u+1))*(d^u*(m+u).factorial) :=
       mM (lT h (mL d (by omega))) (dFL m d u A h)
     _=d*d^u*((m+u+1)*(m+u).factorial):=by ring
private lemma fact_le_pow (a:Nat):∀ k,k<=a->k.factorial<=a^k
 | 0,_=>by simp
 | k+1,hk=>by rw[fSc,pS2];exact mM hk (fact_le_pow a k (by omega))
private def pL0:List (Nat × Nat):=[(1,2),(6,2),(10,2),(15,2),(21,2),(22,2),(28,2),(35,2),(36,2),(55,2),(60,2),(88,2),(90,2),(99,4),(120,2),(126,6),(144,2),(154,2),(168,2),(210,10),(220,6),(264,1),(315,4),(330,4),(336,4),(396,2),(504,5),(560,8),(720,4),(770,4),(792,1),(924,6),(990,3),(1232,2),(1260,5),(1386,5),(1980,4),(2520,6),(2640,6),(3465,9),(3960,1),(4620,9),(5544,2),(6930,7),(7920,1),(9240,2),(11088,3)]
private def nL0:List (Nat × Nat):=[(2,2),(3,2),(5,2),(7,2),(11,2),(18,2),(20,2),(24,2),(30,4),(42,2),(44,2),(63,2),(70,2),(84,2),(105,6),(110,4),(112,2),(132,2),(140,2),(165,2),(176,2),(180,2),(198,6),(231,2),(252,5),(308,6),(360,2),(385,4),(440,4),(495,3),(630,10),(660,2),(693,1),(840,2),(880,2),(1008,8),(1155,3),(1320,5),(1540,4),(1584,1),(1680,3),(1848,1),(2310,10),(2772,5),(3080,1),(3696,16),(5040,9),(6160,5),(13860,9),(18480,7),(27720,6),(55440,25)]
private def lsum:List Nat->Nat | []=>0 | a :: l=>Nat.add a (lsum l)
private def fPos (r:Nat):Nat:=(pL0.map (fun p=>p.2*(r/p.1))).sum
private def fNeg (r:Nat):Nat:=(nL0.map (fun p=>p.2*(r/p.1))).sum
private def FPos (n:Nat):Nat:=(pL0.map (fun p=>(n/p.1).factorial^p.2)).prod
private def FNeg (n:Nat):Nat:=(nL0.map (fun p=>(n/p.1).factorial^p.2)).prod
private lemma lsum_raw (L:List (Nat × Nat)) (r:Nat):lsum (L.map (fun p=>Nat.mul p.2 (Nat.div r p.1)))=(L.map (fun p=>p.2*(r/p.1))).sum:=by
 induction L with | nil=>rfl | cons _ _ ih=>simp only[lMC,lsum,lSC,ih];rfl
private def fPR (r:Nat):Nat:=let a:=Nat.add;let m:=Nat.mul;let d:=Nat.div r;a (m 2 (d 1)) (a (m 2 (d 6)) (a (m 2 (d 10)) (a (m 2 (d 15)) (a (m 2 (d 21)) (a (m 2 (d 22)) (a (m 2 (d 28)) (a (m 2 (d 35)) (a (m 2 (d 36)) (a (m 2 (d 55)) (a (m 2 (d 60)) (a (m 2 (d 88)) (a (m 2 (d 90)) (a (m 4 (d 99)) (a (m 2 (d 120)) (a (m 6 (d 126)) (a (m 2 (d 144)) (a (m 2 (d 154)) (a (m 2 (d 168)) (a (m 10 (d 210)) (a (m 6 (d 220)) (a (m 1 (d 264)) (a (m 4 (d 315)) (a (m 4 (d 330)) (a (m 4 (d 336)) (a (m 2 (d 396)) (a (m 5 (d 504)) (a (m 8 (d 560)) (a (m 4 (d 720)) (a (m 4 (d 770)) (a (m 1 (d 792)) (a (m 6 (d 924)) (a (m 3 (d 990)) (a (m 2 (d 1232)) (a (m 5 (d 1260)) (a (m 5 (d 1386)) (a (m 4 (d 1980)) (a (m 6 (d 2520)) (a (m 6 (d 2640)) (a (m 9 (d 3465)) (a (m 1 (d 3960)) (a (m 9 (d 4620)) (a (m 2 (d 5544)) (a (m 7 (d 6930)) (a (m 1 (d 7920)) (a (m 2 (d 9240)) (a (m 3 (d 11088)) (0)))))))))))))))))))))))))))))))))))))))))))))))
private def fNR (r:Nat):Nat:=let a:=Nat.add;let m:=Nat.mul;let d:=Nat.div r;a (m 2 (d 2)) (a (m 2 (d 3)) (a (m 2 (d 5)) (a (m 2 (d 7)) (a (m 2 (d 11)) (a (m 2 (d 18)) (a (m 2 (d 20)) (a (m 2 (d 24)) (a (m 4 (d 30)) (a (m 2 (d 42)) (a (m 2 (d 44)) (a (m 2 (d 63)) (a (m 2 (d 70)) (a (m 2 (d 84)) (a (m 6 (d 105)) (a (m 4 (d 110)) (a (m 2 (d 112)) (a (m 2 (d 132)) (a (m 2 (d 140)) (a (m 2 (d 165)) (a (m 2 (d 176)) (a (m 2 (d 180)) (a (m 6 (d 198)) (a (m 2 (d 231)) (a (m 5 (d 252)) (a (m 6 (d 308)) (a (m 2 (d 360)) (a (m 4 (d 385)) (a (m 4 (d 440)) (a (m 3 (d 495)) (a (m 10 (d 630)) (a (m 2 (d 660)) (a (m 1 (d 693)) (a (m 2 (d 840)) (a (m 2 (d 880)) (a (m 8 (d 1008)) (a (m 3 (d 1155)) (a (m 5 (d 1320)) (a (m 4 (d 1540)) (a (m 1 (d 1584)) (a (m 3 (d 1680)) (a (m 1 (d 1848)) (a (m 10 (d 2310)) (a (m 5 (d 2772)) (a (m 1 (d 3080)) (a (m 16 (d 3696)) (a (m 9 (d 5040)) (a (m 5 (d 6160)) (a (m 9 (d 13860)) (a (m 7 (d 18480)) (a (m 6 (d 27720)) (a (m 25 (d 55440)) (0))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma fPR_eq (r:Nat):fPR r=fPos r:=lsum_raw pL0 r
private lemma fNR_eq (r:Nat):fNR r=fNeg r:=lsum_raw nL0 r
private def okH (r:Nat):Bool:=let p:=fPR r;let n:=fNR r;Nat.ble n p&&Nat.ble p (Nat.add n 51)
private def okHd (r:Nat):Bool:=Nat.ble (Nat.add (fNR r) 2) (fPR r)
private def allR:Nat->Nat->(Nat->Bool)->Bool
 | 0,lo,f=>f lo | Nat.succ d,lo,f=>allR d lo f&&allR d (Nat.add lo (Nat.pow 2 d)) f
private lemma aRO (d lo:Nat)(f:Nat->Bool)(h:allR d lo f=true):∀ r,lo<=r->r < lo+2^d->f r=true:=by
 induction d generalizing lo with
 | zero=>intro r h1 h2;rw[show r=lo by omega];exact h
 | succ d ih =>
   intro r h1 h2;simp only[allR,bAT] at h;have:2^(d+1)=2^d+2^d:=by rw[pS];ring
   by_cases hm:r < lo+2^d
   . exact ih lo h.1 r h1 hm
   . exact ih (lo+2^d) h.2 r (by omega) (by omega)
private theorem chd1:allR 6 1 okHd=true:=by decide
private theorem chd2:allR 5 64 okHd=true:=by decide
private theorem c0:allR 12 0 okH=true:=by decide
private theorem c1:allR 12 4096 okH=true:=by decide
private theorem c2:allR 12 8192 okH=true:=by decide
private theorem c3:allR 12 12288 okH=true:=by decide
private theorem c4:allR 12 16384 okH=true:=by decide
private theorem c5:allR 12 20480 okH=true:=by decide
private theorem c6:allR 11 24576 okH=true:=by decide
private theorem c7:allR 10 26624 okH=true:=by decide
private theorem c8:allR 6 27648 okH=true:=by decide
private theorem c9:allR 3 27712 okH=true:=by decide
private lemma oHA (r:Nat)(hr:r < 27720):okH r=true :=
 let g d l h a b:=aRO d l okH h r a b
 if h:r < 4096 then g 12 0 c0 (by omega) h else if h:r < 8192 then g 12 4096 c1 (by omega) h else
 if h:r < 12288 then g 12 8192 c2 (by omega) h else if h:r < 16384 then g 12 12288 c3 (by omega) h else
 if h:r < 20480 then g 12 16384 c4 (by omega) h else if h:r < 24576 then g 12 20480 c5 (by omega) h else
 if h:r < 26624 then g 11 24576 c6 (by omega) h else if h:r < 27648 then g 10 26624 c7 (by omega) h else
 if h:r < 27712 then g 6 27648 c8 (by omega) h else g 3 27712 c9 (by omega) (by omega)
private lemma pos_ok:∀ p∈pL0,1<=p.1/\55440 % p.1=0:=by decide
private lemma neg_ok:∀ p∈nL0,1<=p.1/\55440 % p.1=0:=by decide
private lemma fP_Q:fPos 55440=193148:=by decide
private lemma fN_Q:fNeg 55440=193148:=by decide
private lemma p_ws:(pL0.map Prod.snd).sum=168:=by decide
private lemma n_ws:(nL0.map Prod.snd).sum=219:=by decide
private lemma sPr (L:List (Nat × Nat)) (hL:∀ p∈L,1<=p.1/\55440 % p.1=0) (q r:Nat):(L.map (fun p=>p.2*((55440*q+r)/p.1))).sum=(L.map (fun p=>p.2*(55440/p.1))).sum*q+(L.map (fun p=>p.2*(r/p.1))).sum:=by
 induction L with
 | nil=>simp
 | cons hd tl ih =>
   have hhd:=hL hd (List.mem_cons_self ..);obtain ⟨u,hu⟩:=Nat.dvd_of_mod_eq_zero hhd.2;have huq:55440/hd.1=u:=by rw[hu,mDR u (by omega)]
   have hdiv:(55440*q+r)/hd.1=u*q+r/hd.1:=by conv_lhs=>rw[hu,mul_assoc];exact Nat.mul_add_div (by omega) (u*q) r
   simp only[lMC,lSC,ih (fun p hp=>hL p (List.mem_cons_of_mem hd hp)),hdiv,huq];ring
private lemma sCm (L:List (Nat × Nat)) (hL:∀ p∈L,1<=p.1/\55440 % p.1=0) (r:Nat) (hr:r < 55440):(L.map (fun p=>p.2*(r/p.1))).sum+(L.map (fun p=>p.2*((55439-r)/p.1))).sum+(L.map Prod.snd).sum=(L.map (fun p=>p.2*(55440/p.1))).sum:=by
 induction L with
 | nil=>simp
 | cons hd tl ih =>
   have hhd:=hL hd (List.mem_cons_self ..);obtain ⟨u,hu⟩:=Nat.dvd_of_mod_eq_zero hhd.2;have huq:55440/hd.1=u:=by rw[hu,mDR u (by omega)]
   have hql:r/hd.1 < u:=(iL (by omega)).mpr (by rw[mC,<-hu];omega)
   have:=dAM r hd.1;have:=mLt r (show 0 < hd.1 by omega)
   have:hd.1*(u-1-r/hd.1)+hd.1+hd.1*(r/hd.1)=55440:=by rw[hu,<-Nat.mul_add_one,<-mul_add];congr 1;omega
   have h3:55439-r=hd.1*(u-1-r/hd.1)+(hd.1-1-r % hd.1):=by omega
   have hd2:(55439-r)/hd.1=u-1-r/hd.1:=by
     rw[h3,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (show hd.1-1-r % hd.1 < hd.1 by omega),add_zero]
   have:hd.2*(r/hd.1)+hd.2*((55439-r)/hd.1)+hd.2=hd.2*(55440/hd.1):=by
     rw[show r/hd.1+(55439-r)/hd.1+1=55440/hd.1 by rw[huq,hd2];omega |> Eq.symm];ring
   simp only[lMC,lSC];have:=ih (fun p hp=>hL p (List.mem_cons_of_mem hd hp));omega
private lemma fBd (k:Nat):fNeg k<=fPos k/\fPos k<=fNeg k+51:=by
 set q:=k/55440;set r:=k % 55440;have hkr:=dAM k 55440;have hr:=mLt k (by omega:0 < 55440)
 have hp:fPos k=193148*q+fPos r:=by have h:=sPr pL0 pos_ok q r;rw[hkr] at h;exact fP_Q ▸ h
 have hn:fNeg k=193148*q+fNeg r:=by have h:=sPr nL0 neg_ok q r;rw[hkr] at h;exact fN_Q ▸ h
 suffices fNeg r<=fPos r/\fPos r<=fNeg r+51 by omega
 by_cases hh:r < 27720
 . have hok:=oHA r hh;simp only[okH,bAT,bE,fPR_eq,fNR_eq] at hok;exact hok
 . have hok:=oHA (55439-r) (by omega);simp only[okH,bAT,bE,fPR_eq,fNR_eq] at hok
   have hcp:=sCm pL0 pos_ok r hr;have hcn:=sCm nL0 neg_ok r hr;change fPos r+fPos (55439-r)+(pL0.map Prod.snd).sum=fPos 55440 at hcp;change fNeg r+fNeg (55439-r)+(nL0.map Prod.snd).sum=fNeg 55440 at hcn;rw[p_ws,fP_Q] at hcp;rw[n_ws,fN_Q] at hcn;have:fNeg (55439-r)<=fPos (55439-r):=hok.1;have:fPos (55439-r)<=fNeg (55439-r)+51:=hok.2;omega
private lemma fPos_hd (k:Nat)(hk1:1<=k)(hk96:k < 96):fNeg k+2<=fPos k:=by
 have hok:okHd k=true:=if h64:k < 64 then aRO 6 1 okHd chd1 k hk1 (by omega) else aRO 5 64 okHd chd2 k (by omega) (by omega)
 simp only[okHd,bE,fPR_eq,fNR_eq] at hok;exact hok
private lemma lPr (L:List (Nat × Nat)) (n:Nat):0 < (L.map (fun p=>(n/p.1).factorial^p.2)).prod:=by
 induction L with | nil=>simp | cons _ _ ih=>simp only[lMC,lPC];exact mP (pP (fP _)) ih
private lemma lprod_fac (L:List (Nat × Nat)) (n p B:Nat) (hp:p.Prime) (hB:∀ x∈L,Nat.log p (n/x.1) < B):((L.map (fun x=>(n/x.1).factorial^x.2)).prod).factorization p = ∑ j∈Ico 1 B,(L.map (fun x=>x.2*((n/p^j)/x.1))).sum:=by
 induction L with
 | nil=>simp
 | cons hd tl ih =>
   simp only[lMC,lPC,lSC];rw[fM (pP (fP _)) (lPr tl n),fPw,
     fF hp (hB hd (List.mem_cons_self ..)),ih (fun x hx=>hB x (List.mem_cons_of_mem hd hx)),mSm,<-sAD]
   exact sCg rfl fun j _=>by rw[dDM,mC hd.1 (p^j),<-dDM]
private lemma lFN (n:Nat):L_nat n^2*FNeg n<=L_nat (n/96)^2*FPos n:=by
 unfold FPos FNeg;have hp1:=mP (pP (lP0 n) (n:=2)) (lPr nL0 n);have hp2:=mP (pP (lP0 (n/96)) (n:=2)) (lPr pL0 n)
 refine dD hp2 (dOF hp1 hp2 fun p hp=>?_)
 set B:=n+2;rw[fM (pP (lP0 n)) (lPr nL0 n),fM (pP (lP0 (n/96))) (lPr pL0 n),
   fPw,fPw,fL hp,fL hp,lSm hp (lL2 p n n le_rfl),lSm hp (lL2 p (n/96) n (dLS n 96)),
   lprod_fac pL0 n p B hp (fun x _=>lL2 p (n/x.1) n (dLS n x.1)),
   lprod_fac nL0 n p B hp (fun x _=>lL2 p (n/x.1) n (dLS n x.1)),
   mSm,mSm,<-sAD,<-sAD]
 refine sSL fun j _=>?_
 rw[show (n/96)/p^j=(n/p^j)/96 by rw[dDM,mC 96 (p^j),<-dDM]]
 generalize n/p^j=k
 change (2*if 1<=k then 1 else 0)+fNeg k<=(2*if 1<=k/96 then 1 else 0)+fPos k;have hge:=(fBd k).1
 by_cases hk0:k=0
 . subst hk0;simp[hge]
 . by_cases h96:k < 96
   . have:=fPos_hd k (by omega) h96;rw[if_pos (by omega:1<=k),Nat.div_eq_of_lt h96,if_neg (by omega)];omega
   . rw[if_pos (by omega:1<=k),if_pos ((iM (by omega)).mpr (by omega))];omega
private def vp5 (p d:Nat):Nat:=if d % p=0 then if (d/p) % p=0 then if (d/p/p) % p=0 then if (d/p/p/p) % p=0 then 4 else 3 else 2 else 1 else 0
private lemma fac5_p:∀ x∈pL0,x.1=2^vp5 2 x.1*3^vp5 3 x.1*5^vp5 5 x.1*7^vp5 7 x.1*11^vp5 11 x.1:=by decide
private lemma fac5_n:∀ x∈nL0,x.1=2^vp5 2 x.1*3^vp5 3 x.1*5^vp5 5 x.1*7^vp5 7 x.1*11^vp5 11 x.1:=by decide
private def eSum (L:List (Nat × Nat)) (p:Nat):Nat:=(L.map (fun x=>x.2*(55440/x.1)*vp5 p x.1)).sum
private def DProd (L:List (Nat × Nat)):Nat:=(L.map (fun x=>x.1^(x.2*(55440/x.1)))).prod
private lemma eSp:eSum pL0 2=88812/\eSum pL0 3=65296/\eSum pL0 5=35683/\eSum pL0 7=23419/\eSum pL0 11=15740:=by decide
private lemma eSn:eSum nL0 2=135054/\eSum nL0 3=86710/\eSum nL0 5=48083/\eSum nL0 7=34115/\eSum nL0 11=23088:=by decide
private lemma dPE (L:List (Nat × Nat)) (hf:∀ x∈L,x.1=2^vp5 2 x.1*3^vp5 3 x.1*5^vp5 5 x.1*7^vp5 7 x.1*11^vp5 11 x.1):DProd L=2^eSum L 2*3^eSum L 3*5^eSum L 5*7^eSum L 7*11^eSum L 11:=by
 induction L with
 | nil=>simp[DProd,eSum]
 | cons hd tl ih =>
   have htl:=ih (fun x hx=>hf x (List.mem_cons_of_mem hd hx));simp only[DProd,eSum,lMC,lPC,lSC] at htl ⊢;rw[htl];set E:=hd.2*(55440/hd.1);have hb:hd.1^E=2^(E*vp5 2 hd.1)*3^(E*vp5 3 hd.1)*5^(E*vp5 5 hd.1)*7^(E*vp5 7 hd.1)*11^(E*vp5 11 hd.1):=by
     conv_lhs=>rw[hf hd (List.mem_cons_self ..)];simp only[mPw,<-pM,mC _ E]
   rw[hb];simp only[pA];ring
private lemma dPM:DProd nL0=DProd pL0*(2^46242*3^21414*5^12400*7^10696*11^7348):=by
 rw[dPE pL0 fac5_p,dPE nL0 fac5_n]
 obtain ⟨p2,p3,p5,p7,p11⟩:=eSp;obtain ⟨n2,n3,n5,n7,n11⟩:=eSn;rw[p2,p3,p5,p7,p11,n2,n3,n5,n7,n11];have h1:135054=88812+46242:=rfl;have h2:86710=65296+21414:=rfl;have h3:48083=35683+12400:=rfl;have h4:34115=23419+10696:=rfl;have h5:23088=15740+7348:=rfl;rw[h1,h2,h3,h4,h5];simp only[pA,mul_assoc,mul_left_comm,mC]
private lemma dPP:0 < DProd pL0:=by
 rw[dPE pL0 fac5_p]
 exact mP (mP (mP (mP (pP (by omega)) (pP (by omega))) (pP (by omega))) (pP (by omega))) (pP (by omega))
private lemma lSU (L:List (Nat × Nat)) (hL:∀ p∈L,1<=p.1/\55440 % p.1=0) (n:Nat):DProd L*(L.map (fun p=>((n+55440)/p.1).factorial^p.2)).prod<=(n+55440)^(L.map (fun p=>p.2*(55440/p.1))).sum*(L.map (fun p=>(n/p.1).factorial^p.2)).prod:=by
 induction L with
 | nil=>simp[DProd]
 | cons hd tl ih =>
   have hhd:=hL hd (List.mem_cons_self ..);obtain ⟨u,hu⟩:=Nat.dvd_of_mod_eq_zero hhd.2;have huq:55440/hd.1=u:=by rw[hu,mDR u (by omega)]
   have hdiv:(n+55440)/hd.1=n/hd.1+u:=by rw[hu,Nat.add_mul_div_left n u (by omega)]
   have h1:=pL (dFU (n/hd.1) hd.1 u (n+55440)
     (by have:=dL n hd.1;rw[mul_add,<-hu];omega)) hd.2
   have hm:=mM h1 (ih (fun p hp=>hL p (List.mem_cons_of_mem hd hp)));simp only[DProd,lMC,lPC,lSC,hdiv,huq] at hm ⊢
   convert hm using 1 <;> (simp only[mPw,<-pM,pA,mC u hd.2];ring)
private lemma lSL (L:List (Nat × Nat)) (hL:∀ p∈L,1<=p.1/\55440 % p.1=0) (n:Nat):n^(L.map (fun p=>p.2*(55440/p.1))).sum*(L.map (fun p=>(n/p.1).factorial^p.2)).prod<=DProd L*(L.map (fun p=>((n+55440)/p.1).factorial^p.2)).prod:=by
 induction L with
 | nil=>simp[DProd]
 | cons hd tl ih =>
   have hhd:=hL hd (List.mem_cons_self ..);obtain ⟨u,hu⟩:=Nat.dvd_of_mod_eq_zero hhd.2;have huq:55440/hd.1=u:=by rw[hu,mDR u (by omega)]
   have hdiv:(n+55440)/hd.1=n/hd.1+u:=by rw[hu,Nat.add_mul_div_left n u (by omega)]
   have h1:=pL (dFL (n/hd.1) hd.1 u n (le_of_lt (lMD n (by omega)))) hd.2
   have hm:=mM h1 (ih (fun p hp=>hL p (List.mem_cons_of_mem hd hp)));simp only[DProd,lMC,lPC,lSC,hdiv,huq] at hm ⊢
   convert hm using 1 <;> (simp only[mPw,<-pM,pA,mC u hd.2];ring)
private lemma pb3:3^1000<=2^1585:=by rw[<-bPE 3 12 1000 (by omega),<-bPE 2 12 1585 (by omega)];decide
private lemma pb5:5^1000<=2^2322:=by rw[<-bPE 5 12 1000 (by omega),<-bPE 2 12 2322 (by omega)];decide
private lemma pb7:7^1000<=2^2808:=by rw[<-bPE 7 12 1000 (by omega),<-bPE 2 12 2808 (by omega)];decide
private lemma pb11:11^1000<=2^3460:=by rw[<-bPE 11 12 1000 (by omega),<-bPE 2 12 3460 (by omega)];decide
private lemma pPA (e2 e3 e5 e7 e11 M b3 b5 b7 b11 E:Nat)(hE:e2*M+e3*b3+e5*b5+e7*b7+e11*b11=E)(h3:3^M<=2^b3)(h5:5^M<=2^b5)(h7:7^M<=2^b7)(h11:11^M<=2^b11):(2^e2*3^e3*5^e5*7^e7*11^e11)^M<=2^E:=by
 rw[<-hE]
 have hp:∀ p a b:Nat,p^M<=2^b->(p^a)^M<=2^(a*b):=fun p a b h=>by
   rw[<-pM,mC a M,pM];exact lT (pL h a) (by rw[<-pM,mC])
 simp only[mPw]
 calc (2^e2)^M*(3^e3)^M*(5^e5)^M*(7^e7)^M*(11^e11)^M
    <=2^(e2*M)*2^(e3*b3)*2^(e5*b5)*2^(e7*b7)*2^(e11*b11):=by
       rw[<-pM]
       exact mM (mM (mM (mM le_rfl (hp 3 _ _ h3)) (hp 5 _ _ h5)) (hp 7 _ _ h7)) (hp 11 _ _ h11)
   _=2^(e2*M+e3*b3+e5*b5+e7*b7+e11*b11):=by simp only[<-pA]
private lemma sCb {P1 P0 N1 N0 Dp Dn B n Q U t:Nat} (hDp:0 < Dp) (hn:0 < n) (hDn:Dn=Dp*B) (hub:Dp*P1<=(n+Q)^U*P0) (hlb:n^U*N0<=Dn*N1) (hpow:(n+Q)^U<=2^t*n^U):P1*N0<=B*2^t*P0*N1:=by
 apply lM _ (mP hDp (pP hn (n:=U)))
 calc Dp*n^U*(P1*N0)=(Dp*P1)*(n^U*N0):=by ring
   _<=((n+Q)^U*P0)*(Dn*N1):=mM hub hlb
   _<=(2^t*n^U*P0)*(Dn*N1):=mR _ (mR _ hpow)
   _=Dp*n^U*(B*2^t*P0*N1):=by rw[hDn];ring
private lemma sDA {P1 P0 N1 N0 B M t s e Q95:Nat} (hM:0 < M) (hstep:P1*N0<=B*2^t*P0*N1) (hB:B^M<=2^e) (hgap:e+t*M+s*M<=3*Q95*M/96) (hdiv:96*(3*Q95*M/96)=3*Q95*M):2^(96*s)*P1^96*N0^96<=8^Q95*P0^96*N1^96:=by
 refine le_of_pow_le hM ?_
 have h1:=pL (pL hstep M) 96;have h2:(2^(96*s)*P1^96*N0^96)^M=2^(96*(s*M))*((P1*N0)^M)^96:=by
   simp only[mPw,<-pM];rw[Nat.mul_assoc 96 s M,mC 96 M];ring
 have h3:(8^Q95*P0^96*N1^96)^M=2^(3*Q95*M)*((P0*N1)^M)^96:=by
   rw[show (8:Nat)=2^3 by decide];simp only[mPw,<-pM];rw[mC 96 M];ring
 rw[h2,h3]
 calc 2^(96*(s*M))*((P1*N0)^M)^96
    <=2^(96*(s*M))*((B*2^t*P0*N1)^M)^96:=mL _ h1
   _=2^(96*(s*M))*(B^M)^96*2^(96*(t*M))*((P0*N1)^M)^96:=by
       simp only[mPw,<-pM];rw[show t*M*96=96*(t*M) by ring];ring
   _<=2^(96*(s*M))*(2^e)^96*2^(96*(t*M))*((P0*N1)^M)^96 :=
       mR _ (mR _ (mL _ (pL hB 96)))
   _=2^(96*(e+t*M+s*M))*((P0*N1)^M)^96:=by rw[<-pM,<-pA,<-pA];congr 2;ring
   _<=2^(3*Q95*M)*((P0*N1)^M)^96 :=
       mR _ (pR (by omega) (by rw[<-hdiv];exact mL 96 hgap))
private lemma sOn (n:Nat)(hn:411919200<=n):2^(96*101)*FPos (n+55440)^96*FNeg n^96<=8^(95*55440)*FPos n^96*FNeg (n+55440)^96:=by
 have hub:=lSU pL0 pos_ok n;change DProd pL0*FPos (n+55440)<=(n+55440)^fPos 55440*FPos n at hub;rw[fP_Q] at hub;have hlb:=lSL nL0 neg_ok n;change n^fNeg 55440*FNeg n<=DProd nL0*FNeg (n+55440) at hlb;rw[fN_Q] at hlb;have hpow0:(n+55440)^(3715*52)<=2^52*n^(3715*52):=by
   simpa only[mPw,<-pM] using pL (aP2 (Q:=55440) (k:=3715) (by omega) (by omega)) 52
 have hpow:(n+55440)^193148<=2^52*n^193148:=pMR (by omega) (by decide) (by omega) hpow0
 exact sDA (M:=1000) (t:=52) (s:=101) (e:=164434438) (Q95:=95*55440) (by decide)
   (sCb dPP (by omega:0 < n) dPM hub hlb hpow)
   (pPA 46242 21414 12400 10696 7348 1000 1585 2322 2808 3460 164434438 (by decide) pb3 pb5 pb7 pb11) (by decide) (by decide)
private lemma sIt (F G:Nat->Nat) (Q s b E0:Nat) (hstep:∀ k,2^(96*s)*F (b+Q*(k+1))^96*G (b+Q*k)^96<=8^(95*Q)*F (b+Q*k)^96*G (b+Q*(k+1))^96) (hF:∀ k,0 < F (b+Q*k)) (hG:∀ k,0 < G (b+Q*k)) (hbase:F b<=2^E0):∀ m,2^(96*s*m)*F (b+Q*m)^96<=2^(96*E0)*(8^(95*(b+Q*m))*G (b+Q*m)^96)
 | 0=>by
   have h1:F b^96<=2^(96*E0):=by rw[mC 96 E0,pM];exact pL hbase 96
   simpa only[mul_zero,add_zero,pow_zero,one_mul] using lT h1
     (Nat.le_mul_of_pos_right _ (mP (pP (by omega)) (pP (hG 0))))
 | m+1=>by
   have ih:=sIt F G Q s b E0 hstep hF hG hbase m
   apply rM _ (pP (hG m) (n:=96))
   apply rM _ (pP (hF m) (n:=96))
   have hl:2^(96*s*(m+1))*F (b+Q*(m+1))^96*G (b+Q*m)^96*F (b+Q*m)^96 =
       (2^(96*s)*F (b+Q*(m+1))^96*G (b+Q*m)^96)*(2^(96*s*m)*F (b+Q*m)^96):=by
     rw[mul_add,Nat.mul_one,pA];ring
   have hr:(8^(95*Q)*F (b+Q*m)^96*G (b+Q*(m+1))^96)*(2^(96*E0)*(8^(95*(b+Q*m))*G (b+Q*m)^96)) =
       2^(96*E0)*(8^(95*(b+Q*(m+1)))*G (b+Q*(m+1))^96)*G (b+Q*m)^96*F (b+Q*m)^96:=by
     rw[show 95*(b+Q*(m+1))=95*Q+95*(b+Q*m) by ring,pA];ring
   rw[hl,<-hr];exact mM (hstep m) ih
private lemma lP2 (L:List (Nat × Nat)) (b e:Nat) (hb:b<=2^e):(L.map (fun p=>(b/p.1).factorial^p.2)).prod<=2^(e*2^e*(L.map Prod.snd).sum):=by
 induction L with
 | nil=>simp
 | cons hd tl ih =>
   simp only[lMC,lPC,lSC,mul_add,pA];have h1:(b/hd.1).factorial<=2^(e*2^e):=by
     have h2:=lT (fact_le_pow (2^e) (b/hd.1) (lT (dLS _ _) hb))
       (pR (pP (by omega)) (lT (dLS _ _) hb))
     rwa[<-pM] at h2
   exact mM (by rw[pM];exact pL h1 hd.2) ih
private lemma fSt (n:Nat)(hn:1435750996291920<=n):FPos n^96<=8^(95*n)*FNeg n^96:=by
 set b:=411919200+(n-411919200) % 55440;set m:=(n-411919200)/55440;have hbm:b+55440*m=n:=by have:=dAM (n-411919200) 55440;omega
 have hm:25897377063<=m:=(iM (by omega)).mpr (by omega)
 have hb_le:b<=2^29:=by have:=mLt (n-411919200) (by omega:0 < 55440);omega
 have hge:∀ k,411919200<=b+55440*k:=fun k=>by omega
 have hsh:96*2615635083264<=96*101*m:=by omega
 have hbase:FPos b<=2^2615635083264:=by
   have h:=lP2 pL0 b 29 hb_le;rwa[show 29*2^29*(pL0.map Prod.snd).sum=2615635083264 by rw[p_ws];decide] at h
 have hit:=sIt FPos FNeg 55440 101 b 2615635083264 (fun k=>by
   rw[show b+55440*(k+1)=(b+55440*k)+55440 by ring];exact sOn _ (hge k))
   (fun _=>lPr pL0 _) (fun _=>lPr nL0 _) hbase m
 rw[hbm] at hit
 exact lM (lT (mR _ (pR (by decide) hsh)) hit) (pP (by decide))
private lemma lSS (k A0:Nat) (hih:L_nat (k/96)^2<=2^A0*8^(k/96)) (hstep:FPos k^96<=8^(95*k)*FNeg k^96):L_nat k^2<=2^A0*8^k:=by
 have h96:(L_nat k^2*FNeg k)^96<=(2^A0*8^k*FNeg k)^96:=by
   have h96k:96*(k/96)+95*k<=96*k:=by have:=dL k 96;omega
   calc (L_nat k^2*FNeg k)^96<=(L_nat (k/96)^2*FPos k)^96:=pL (lFN k) 96
     _=(L_nat (k/96)^2)^96*FPos k^96:=mPw _ _ _
     _<=(2^A0*8^(k/96))^96*(8^(95*k)*FNeg k^96):=mM (pL hih 96) hstep
     _=(2^A0)^96*8^(96*(k/96)+95*k)*FNeg k^96:=by rw[mPw,<-pM,pA];ring
     _<=(2^A0)^96*8^(96*k)*FNeg k^96:=mR _ (mL _ (pR (by omega) h96k))
     _=(2^A0*8^k*FNeg k)^96:=by simp only[mPw,<-pM,mC k 96]
 exact rM (le_of_pow_le (by omega) h96) (lPr nL0 k)
private theorem L_nat_sq_le_eight_pow (k:Nat):L_nat k^2<=2^1435750996291920*8^k:=by
 induction k using Nat.strong_induction_on with
 | _ k ih =>
   by_cases hk:k < 1435750996291920
   . calc L_nat k^2<=(4^k)^2:=pL (L_nat_le_4_pow k) 2
       _=2^k*8^k:=by rw[<-pM,mC k 2,pM,<-mPw];rfl
       _<=2^1435750996291920*8^k:=mR _ (pR (by decide) (le_of_lt hk))
   . have hge:1435750996291920<=k:=Nat.le_of_not_lt hk
     exact lSS k 1435750996291920 (ih (k/96) (Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide) hge) (by decide))) (fSt k hge)
private lemma L_ratio {P Q R k A0:Nat} (hR:1<=R) (hPQ:8*Q^2<=P^2) (hB:8*Q^2<=R*(P^2-8*Q^2)) (hk:R*A0<=k) (hL:L_nat k^2<=2^A0*8^k):Q^k*L_nat k<=P^k:=by
 refine le_of_pow_le (k:=2) (by omega) ?_
 have hpowR:2^A0*(8*Q^2)^(R*A0)<=(P^2)^(R*A0):=by
   have hp:=pL (bR2 hR hPQ hB) A0;rwa[mPw,<-pM,<-pM] at hp
 calc (Q^k*L_nat k)^2=(Q^2)^k*L_nat k^2:=by rw[mPw,<-pM,mC k 2,pM]
   _<=(Q^2)^k*(2^A0*8^k):=mL _ hL
   _=2^A0*(8*Q^2)^k:=by rw[mPw];ring
   _=(2^A0*(8*Q^2)^(R*A0))*(8*Q^2)^(k-R*A0):=by rw[mul_assoc,<-pA,aSC hk]
   _<=(P^2)^(R*A0)*(P^2)^(k-R*A0):=mM hpowR (pL hPQ _)
   _=(P^k)^2:=by rw[<-pA,aSC hk,<-pM,mC 2 k,pM]
private theorem L_nat_le_2829_pow {k:Nat}(hk:350942051774630297520<=k):1000^k*L_nat k<=2829^k :=
 L_ratio (R:=2469) (A0:=1435750996291920) (by decide) (by decide) (by decide) (lT (by decide) hk) (L_nat_sq_le_eight_pow k)
private theorem ratio_bound_2829 {m n k:Nat}(hk:350942051774630297520<=k)(hsep:n+k<=m)(heq:lInt m k=lInt n k):1000*(m+k) < 2829*(n+k) :=
 ratio_bound_of_L_nat_le (by omega) hsep heq (by omega) (L_nat_le_2829_pow hk)
private theorem chebyshev_Q30_dvd (x:Nat):x.factorial*(x/30).factorial∣(x/2).factorial*(x/3).factorial*(x/5).factorial*L_nat x:=by
 have hp1:=mP (fP x) (fP (x/30));have hp2:=mP (mP (mP (fP (x/2)) (fP (x/3))) (fP (x/5))) (lP0 x)
 refine dOF hp1 hp2 fun p hp=>?_
 have hdiv:∀ d j:Nat,(x/d)/p^j=(x/p^j)/d:=fun d j=>by
   rw[dDM,mC d (p^j),<-dDM]
 rw[fM (fP _) (fP _),
   fM (mP (mP (fP _) (fP _)) (fP _)) (lP0 x),
   fM (mP (fP _) (fP _)) (fP _),
   fM (fP _) (fP _),fL hp,lSm hp (lL2 p x x le_rfl),
   fF hp (lL2 p x x le_rfl),
   fF hp (lL2 p (x/30) x (dLS _ _)),
   fF hp (lL2 p (x/2) x (dLS _ _)),
   fF hp (lL2 p (x/3) x (dLS _ _)),
   fF hp (lL2 p (x/5) x (dLS _ _)),
   <-sAD,<-sAD,<-sAD,<-sAD]
 refine sSL fun j _=>?_
 rw[hdiv 30 j,hdiv 2 j,hdiv 3 j,hdiv 5 j];generalize x/p^j=k
 have h30:∀ r,r < 30->r<=r/2+r/3+r/5+(if 1<=r then 1 else 0):=by decide
 set q:=k/30;set r:=k % 30;have hkr:k=30*q+r:=(dAM k 30).symm;have hr:r < 30:=mLt k (by decide)
 have h2:k/2=15*q+r/2:=by rw[hkr,show 30*q+r=r+2*(15*q) by ring,Nat.add_mul_div_left _ _ (by decide)];omega
 have h3:k/3=10*q+r/3:=by rw[hkr,show 30*q+r=r+3*(10*q) by ring,Nat.add_mul_div_left _ _ (by decide)];omega
 have h5:k/5=6*q+r/5:=by rw[hkr,show 30*q+r=r+5*(6*q) by ring,Nat.add_mul_div_left _ _ (by decide)];omega
 have hrle:=h30 r hr;rw[h2,h3,h5];split_ifs at hrle ⊢ <;> omega
private def FP30 (n:Nat):Nat:=n.factorial*(n/30).factorial
private def FN30 (n:Nat):Nat:=(n/2).factorial*(n/3).factorial*(n/5).factorial
private lemma FP30_pos (n:Nat):0 < FP30 n:=mP (fP _) (fP _)
private lemma FN30_pos (n:Nat):0 < FN30 n:=mP (mP (fP _) (fP _)) (fP _)
private lemma q30_const_aux {a b:Nat}(h1:23*a<=20*b)(h2:16*20^20<=23^20):16*a^20<=b^20:=by
 apply lM _ (by decide:0 < 23^20)
 calc 23^20*(16*a^20)=16*(23*a)^20:=by rw[mPw];ring
   _<=16*(20*b)^20:=mL 16 (pL h1 20)
   _=(16*20^20)*b^20:=by rw[mPw];ring
   _<=23^20*b^20:=mR _ h2
private lemma q30_const_ineq:16*(5^25)^20<=(2^44*3^9)^20 :=
 q30_const_aux (by decide) (by decide)
private lemma q30_combine_aux {P5 P2 PB F0 F1 G0 G1:Nat}(hB:2*2^3*P5<=P2*PB)(hstep:PB*F0*G1<=2*F1*G0):2^3*P5*F0*G1<=P2*F1*G0:=by
 apply lM _ (by decide:0 < 2)
 calc 2*(2^3*P5*F0*G1)=(2*2^3*P5)*(F0*G1):=by ring
   _<=(P2*PB)*(F0*G1):=mR _ hB
   _=P2*(PB*F0*G1):=by ring
   _<=P2*(2*F1*G0):=mL _ hstep
   _=2*(P2*F1*G0):=by ring
private lemma q30_step20_aux {B30 F0 F1 G0 G1 u n:Nat} (hn:0 < n) (h1:B30*F0*G1*n^31<=u^31*F1*G0) (hp:u^(31*20)<=2*n^(31*20)):B30^20*F0^20*G1^20<=2*F1^20*G0^20:=by
 apply rM _ (pP hn (n:=31*20))
 have h20:=pL h1 20
 calc B30^20*F0^20*G1^20*n^(31*20)
     = (B30*F0*G1*n^31)^20:=by simp only[mPw,<-pM]
   _<=(u^31*F1*G0)^20:=h20
   _=u^(31*20)*(F1^20*G0^20):=by simp only[mPw,<-pM];ring
   _<=(2*n^(31*20))*(F1^20*G0^20):=mR _ hp
   _=2*F1^20*G0^20*n^(31*20):=by ring
private lemma qSO (n:Nat)(hn:37200<=n):2^3*(5^30)^20*FP30 n^20*FN30 (n+30)^20<=(2^30)^20*FP30 (n+30)^20*FN30 n^20:=by
 set B30:Nat:=2^14*3^9*5^5;have hlb:n^31*FP30 n<=30*FP30 (n+30):=by
   have h1:=dFL n 1 30 n (by omega)
   have h2:=dFL (n/30) 30 1 n (le_of_lt (lMD n (by decide)))
   unfold FP30;rw[show (n+30)/30=n/30+1 by omega]
   have hm:=mM h1 h2;simp only[one_pow,pow_one,one_mul] at hm
   calc n^31*(n.factorial*(n/30).factorial)=(n^30*n.factorial)*(n*(n/30).factorial):=by ring
     _<=(n+30).factorial*(30*(n/30+1).factorial):=hm
     _=30*((n+30).factorial*(n/30+1).factorial):=by ring
 have hub:30*B30*FN30 (n+30)<=(n+30)^31*FN30 n:=by
   have h2:=dFU (n/2) 2 15 (n+30) (by omega)
   have h3:=dFU (n/3) 3 10 (n+30) (by omega)
   have h5:=dFU (n/5) 5 6 (n+30) (by omega)
   unfold FN30;rw[show (n+30)/2=n/2+15 by omega,show (n+30)/3=n/3+10 by omega,show (n+30)/5=n/5+6 by omega]
   have hm:=mM (mM h2 h3) h5;have hB30:30*B30=2^15*3^10*5^6:=by dsimp only[B30];decide
   set u:=n+30;have hL:30*B30*((n/2+15).factorial*(n/3+10).factorial*(n/5+6).factorial) =
       (2^15*(n/2+15).factorial)*(3^10*(n/3+10).factorial)*(5^6*(n/5+6).factorial):=by
     rw[hB30];ring
   calc _=_:=hL
     _<=(u^15*(n/2).factorial)*(u^10*(n/3).factorial)*(u^6*(n/5).factorial):=hm
     _=u^31*((n/2).factorial*(n/3).factorial*(n/5).factorial):=by ring
 have hstep1:B30*FP30 n*FN30 (n+30)*n^31<=(n+30)^31*FP30 (n+30)*FN30 n:=by
   apply lM _ (by decide:0 < 30)
   calc 30*(B30*FP30 n*FN30 (n+30)*n^31)=(n^31*FP30 n)*(30*B30*FN30 (n+30)):=by ring
     _<=(30*FP30 (n+30))*((n+30)^31*FN30 n):=mM hlb hub
     _=30*((n+30)^31*FP30 (n+30)*FN30 n):=by ring
 have hstep20:=q30_step20_aux (by omega) hstep1 (aP2 (by omega) (by omega))
 have hB:2*2^3*(5^30)^20<=(2^30)^20*B30^20:=by
   have h1:=mR ((5^5)^20) q30_const_ineq;have hL:2*2^3*(5^30)^20=16*(5^25)^20*(5^5)^20:=by
     rw[show 2*2^3=16 by decide,show (5:Nat)^30=5^25*5^5 by rw[<-pA],mPw,mul_assoc]
   have hR:(2^44*3^9)^20*(5^5)^20=(2^30)^20*B30^20:=by
     have h0:2^44*3^9*5^5=2^30*B30:=by dsimp only[B30];decide
     rw[<-mPw,<-mPw,h0]
   rw[hL,<-hR];exact h1
 exact q30_combine_aux hB hstep20
private lemma q30_iter_mul_aux {m E0 x F0 F1 G0 G1:Nat} (hF0:0 < F0) (hG0:0 < G0) (hstep:2^3*(5^30)^20*F0*G1<=(2^30)^20*F1*G0) (ih:2^(3*m)*((5^x)^20*G0)<=2^E0*((2^x)^20*F0)):2^(3*(m+1))*((5^(x+30))^20*G1)<=2^E0*((2^(x+30))^20*F1):=by
 apply rM _ (mP hF0 hG0)
 have hl:2^(3*(m+1))*((5^(x+30))^20*G1)*(F0*G0) =
     (2^3*(5^30)^20*F0*G1)*(2^(3*m)*((5^x)^20*G0)):=by
   rw[mul_add,Nat.mul_one,pA 2,pA 5,mPw]
   generalize (5^30)^20=p5;generalize (5^x)^20=q5;ring
 have hr:((2^30)^20*F1*G0)*(2^E0*((2^x)^20*F0)) =
     2^E0*((2^(x+30))^20*F1)*(F0*G0):=by
   rw[pA 2 x 30,mPw]
   generalize (2^30)^20=p2;generalize (2^x)^20=q2;ring
 rw[hl,<-hr];exact mM hstep ih
private lemma q30_shift_iter (b E0:Nat) (hb:37200<=b) (hbase:(5^b*FN30 b)^20<=2^E0):∀ m,2^(3*m)*(5^(b+30*m)*FN30 (b+30*m))^20<=2^E0*(2^(b+30*m)*FP30 (b+30*m))^20
 | 0=>by
   have h1:1<=(2^b*FP30 b)^20:=pP (mP (pP (by decide)) (FP30_pos b))
   simpa only[mul_zero,add_zero,pow_zero,one_mul] using lT hbase (Nat.le_mul_of_pos_right _ h1)
 | m+1=>by
   have ih:=q30_shift_iter b E0 hb hbase m;set x:=b+30*m;rw[show b+30*(m+1)=x+30 by ring,mPw,mPw]
   rw[mPw,mPw] at ih
   exact q30_iter_mul_aux (pP (FP30_pos x)) (pP (FN30_pos x)) (qSO x (by omega)) ih
private lemma fact_le_two_pow (x e:Nat)(hx:x<=2^e):x.factorial<=2^(e*2^e):=by
 have h1:=lT (fact_le_pow (2^e) x hx) (pR (pP (by decide:0 < 2)) hx)
 rwa[<-pM] at h1
private lemma mul3_pow2 (e:Nat):2^e*2^e*2^e=2^(3*e):=by
 rw[<-pA,<-pA];congr 1;omega
private lemma mul_pow_le_two_pow (a b e1 e2 M K:Nat) (ha:a<=2^e1) (hb:b<=2^e2) (he:(e1+e2)*M<=K):(a*b)^M<=2^K:=by
 have h1:a*b<=2^(e1+e2):=by rw[pA];exact mM ha hb
 have hp:=pL h1 M;rw[<-pM] at hp;exact lT hp (pR (by decide) he)
private lemma cancel_two_pow_step (E K A B:Nat)(h:E<=K)(hit:2^K*A<=2^E*B):A<=B :=
 lM (lT (mR A (pR (by omega:0 < 2) h)) hit)
   (pP (by omega:0 < 2))
private theorem L_nat_ge_25_pow {n:Nat}(hn:500000000<=n):5^n<=2^n*L_nat n:=by
 set b:=37200+(n-37200) % 30;set m:=(n-37200)/30;have hbm:b+30*m=n:=by have:=dAM (n-37200) 30;omega
 have hb_le:b<=2^16:=by have:=mLt (n-37200) (by decide:0 < 30);omega
 have hb_half:b/2<=2^15:=by have:=mLt (n-37200) (by decide:0 < 30);omega
 have hm_ge:45875200<=3*m:=by omega
 have hbase:(5^b*FN30 b)^20<=2^45875200:=by
   have h5:5^b<=2^(3*2^16):=lT (pL (by decide:5<=2^3) b)
     (by rw[<-pM];exact pR (by decide) (by omega))
   have hf:∀ d,2<=d->(b/d).factorial<=2^(15*2^15):=fun d hd =>
     fact_le_two_pow (b/d) 15 (lT (Nat.div_le_div_left hd (by decide:0 < 2)) hb_half)
   have hFN:FN30 b<=2^(3*(15*2^15)):=by
     unfold FN30;rw[<-mul3_pow2 (15*2^15)];exact mM (mM (hf 2 (by decide)) (hf 3 (by decide))) (hf 5 (by decide))
   exact mul_pow_le_two_pow (5^b) (FN30 b) (3*2^16) (3*(15*2^15)) 20 45875200 h5 hFN (by decide)
 have hit:=q30_shift_iter b 45875200 (by omega) hbase m
 rw[hbm] at hit
 have h20:(5^n*FN30 n)^20<=(2^n*FP30 n)^20 :=
   cancel_two_pow_step 45875200 (3*m) _ _ hm_ge hit
 have h1:=le_of_pow_le (by decide:0 < 20) h20
 have hdvd:FP30 n<=FN30 n*L_nat n:=dD (mP (FN30_pos n) (lP0 n)) (chebyshev_Q30_dvd n);exact rM (lT h1 (by calc 2^n*FP30 n<=2^n*(FN30 n*L_nat n):=mL _ hdvd
   _=2^n*L_nat n*FN30 n:=by ring)) (FN30_pos n)
private lemma four_mul_pow48_aux {A B:Nat} (hAB:A<=B) (hB:A<=24*(B-A)):4*A^48<=B^48:=by
 have h1:2*A^24<=B^24:=bR2 (by decide) hAB hB
 have h2:=pL h1 2;rw[mPw,<-pM,<-pM] at h2;exact h2
private lemma four_mul_pow48:4*(2^8*2829^7)^48<=(5^8*1000^7)^48 :=
 four_mul_pow48_aux (by decide) (by decide)
private theorem prime_in_interval_of_lt7 {x k:Nat}(hk:350942051774630297520<=k)(hx_lo:k<=x)(hx_hi:x < 7*k)(hL4:∀ t,L_nat t<=4^t)(hL2829:∀ t,350942051774630297520<=t->1000^t*L_nat t<=2829^t):∃ p:Nat,p.Prime/\x < p/\p<=x+k:=by
 by_contra hpf
 set s:=Nat.sqrt (x+k);have hstep:L_nat (x+k)<=L_nat x*4^s:=by
   have hd:L_nat (x+k)∣L_nat x*L_nat s:=by
     refine dOF (lP0 _) (mP (lP0 x) (lP0 s)) fun p hp=>?_
     rw[fM (lP0 x) (lP0 s),fL hp,fL hp,fL hp]
     by_cases hbig:x+k < p
     . rw[Nat.log_eq_zero_iff.mpr (Or.inl hbig)];exact Nat.zero_le _
     . have hpx:p<=x:=by by_contra hgt;exact hpf ⟨p,hp,by omega,by omega⟩
       by_cases hsq:p<=s
       . have h1:1<=Nat.log p s:=lLP hp.one_lt (by simpa using hsq)
         have hlt:x+k < p^(Nat.log p x+2):=by
           calc x+k<=2*x:=by omega
             _<=p*x:=mR x hp.two_le
             _ < p*p^(Nat.log p x+1):=Nat.mul_lt_mul_of_pos_left (lLS hp.one_lt x) hp.pos
             _=p^(Nat.log p x+2):=by rw[<-pS2]
         have:=lLL (by omega) hlt;omega
       . have hsqlt:x+k < p^2:=by
           rw[sq];exact lt_of_lt_of_le (Nat.lt_succ_sqrt (x+k)) (mM (by omega) (by omega))
         have hlt2:=lLL (by omega) hsqlt
         have hge1:1<=Nat.log p x:=lLP hp.one_lt (by simpa using hpx)
         omega
   exact lT (dD (mP (lP0 x) (lP0 s)) hd) (mL _ (hL4 s))
 have hmain:5^(x+k)*1000^x<=2^(x+k)*2829^x*4^s:=by
   calc 5^(x+k)*1000^x<=(2^(x+k)*L_nat (x+k))*1000^x:=mR _ (L_nat_ge_25_pow (by omega))
     _<=(2^(x+k)*(L_nat x*4^s))*1000^x:=mR _ (mL _ hstep)
     _=2^(x+k)*(1000^x*L_nat x)*4^s:=by ring
     _<=2^(x+k)*2829^x*4^s:=mR _ (mL _ (hL2829 x (by omega)))
 set A:=2^8*2829^7;set B:=5^8*1000^7;have hBk:B^k<=A^k*4^s:=by
   have hmul:=mR ((5*1000)^(7*k-x)) hmain
   have h1:5^(x+k)*1000^x*(5*1000)^(7*k-x)=B^k:=by
     rw[mPw]
     calc _=5^(x+k+(7*k-x))*1000^(x+(7*k-x)):=by simp only[pA];ring
       _=5^(8*k)*1000^(7*k):=by rw[show x+k+(7*k-x)=8*k by omega,show x+(7*k-x)=7*k by omega]
       _=B^k:=by simp only[B,mPw,<-pM]
   have h2:2^(x+k)*2829^x*4^s*(2*2829)^(7*k-x)=A^k*4^s:=by
     rw[mPw]
     calc _=2^(x+k+(7*k-x))*2829^(x+(7*k-x))*4^s:=by simp only[pA];ring
       _=2^(8*k)*2829^(7*k)*4^s:=by rw[show x+k+(7*k-x)=8*k by omega,show x+(7*k-x)=7*k by omega]
       _=A^k*4^s:=by simp only[A,mPw,<-pM]
   rw[h1] at hmul
   exact lT hmul (lT (mL _ (pL (by decide) _)) (le_of_eq h2))
 have hs_lt:48*s < k:=by
   have hsq:s*s<=x+k:=Nat.sqrt_le (x+k);have h1:(48*s)*(48*s)=2304*(s*s):=by ring
   have h2:2304*(s*s)<=2304*(8*k):=mL 2304 (by omega)
   nlinarith
 have hlt:A^k*4^s < B^k:=by
   have hsplit:A^k*4^s=(4*A^48)^s*A^(k-48*s):=by
     calc A^k*4^s=A^(48*s+(k-48*s))*4^s:=by rw[aSC (le_of_lt hs_lt)]
       _=4^s*(A^48)^s*A^(k-48*s):=by rw[pA,pM];ring
       _=(4*A^48)^s*A^(k-48*s):=by rw[<-mPw]
   calc A^k*4^s=(4*A^48)^s*A^(k-48*s):=hsplit
     _<=(B^48)^s*A^(k-48*s):=mR _ (pL four_mul_pow48 s)
     _ < (B^48)^s*B^(k-48*s):=Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega)) (pP (pP (by decide)))
     _=B^k:=by rw[<-pM,<-pA,aSC (le_of_lt hs_lt)]
 exact Nat.not_lt.mpr hBk hlt
private lemma fac_factorial_step {p r:Nat}(hp:p.Prime):r.factorial.factorization p=r/p+(r/p).factorial.factorization p:=by
 have hB1:Nat.log p r < r+3:=lt_of_lt_of_le (lL2 p r r le_rfl) (by omega)
 rw[fF hp hB1,
   fF hp (lL2 p (r/p) r (dLS r p))]
 have hs:Ico 1 (r+3)=insert 1 (Ico 2 (r+3)):=by ext x;simp only[mem_Ico,mem_insert];omega
 rw[hs,sum_insert (by simp),pow_one];congr 1
 refine sum_bij (fun j _=>j-1)
   (fun j hj=>by rw[mem_Ico] at hj ⊢;omega)
   (fun _ ha _ hb h=>by rw[mem_Ico] at ha hb;omega)
   (fun j hj=>by rw[mem_Ico] at hj;exact ⟨j+1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩)
   (fun j hj=>by rw[mem_Ico] at hj;rw[dDM,<-pS2,show j-1+1=j by omega])
private lemma tPF (r:Nat)(hr:1<=r):r<=r.factorial.factorization 2+Nat.log 2 r+1:=by
 induction r using Nat.strong_induction_on with
 | _ r ih =>
   by_cases h2:r < 2
   . omega
   . have hstep:=fac_factorial_step (r:=r) Nat.prime_two
     have hlog:Nat.log 2 r=Nat.log 2 (r/2)+1:=Nat.log_of_one_lt_of_le (by decide) (by omega)
     have hih:=ih (r/2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
     omega
private theorem odd_slice_dvd_lcm (m k:Nat)(hk:1<=k):let S:=(Ioc m (m+k)).filter (fun x=>¬ 2∣x)
   let r:=(k-1)/2
   2^(r.factorial.factorization 2)*(∏ x∈S,x)∣r.factorial*S.lcm id:=by
 intro S r;have hSpos:∀ x∈S,0 < x:=fun x hx=>iPo (mFl.mp hx).1
 refine dOF (mP (pP (by decide)) (Finset.prod_pos hSpos))
   (mP (fP r) (lPo hSpos)) fun p hp=>?_
 rw[fM (pP (by decide)) (Finset.prod_pos hSpos),
   fM (fP r) (lPo hSpos),fPw]
 by_cases hp2:p=2
 . subst hp2
   have hprod0:(∏ x∈S,x).factorization 2=0:=by
     rw[fac_prod_set hSpos]
     exact Finset.sum_eq_zero fun x hx=>Nat.factorization_eq_zero_of_not_dvd (mFl.mp hx).2
   rw[Nat.Prime.factorization_self Nat.prime_two,mul_one,hprod0,add_zero];omega
 . have h2p:(2:Nat).factorization p=0:=Nat.factorization_eq_zero_of_not_dvd fun h=>hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
   rw[h2p,mul_zero,zero_add]
   set B:=m+k+2;have hBS:∀ x∈S,Nat.log p x < B:=fun x hx=>lL2 p x (m+k) (mIo.mp (mFl.mp hx).1).2;rw[fPS hSpos hp hBS,fLS hSpos hp hBS,
     fF hp (lL2 p r (m+k) (by omega)),<-sAD]
   refine sSL fun j _=>?_
   set Sj:=S.filter (fun x=>p^j∣x)
   by_cases hne:Sj.Nonempty
   . rw[if_pos (show 1<=Sj.card from card_pos.mpr hne)]
     set x0:=Sj.min' hne;have hx0:x0∈Sj:=min'_mem Sj hne;have hcop:Nat.Coprime 2 (p^j):=((Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
       hp2 ((Nat.dvd_prime hp).mp h |>.resolve_left (by decide)).symm).pow_right j
     have hsub:∀ x∈Sj,2*p^j∣x-x0/\x0<=x/\x-x0<=k-1:=fun x hx=>by
       have hle:x0<=x:=min'_le Sj x hx;have hxI:=mIo.mp (mFl.mp (mFl.mp hx).1).1;have hx0I:=mIo.mp (mFl.mp (mFl.mp hx0).1).1;have hodd_x:¬ 2∣x:=(mFl.mp (mFl.mp hx).1).2;have hodd_0:¬ 2∣x0:=(mFl.mp (mFl.mp hx0).1).2;have h2d:2∣x-x0:=by omega
       have hpd:p^j∣x-x0:=Nat.dvd_sub (mFl.mp hx).2 (mFl.mp hx0).2;exact ⟨hcop.mul_dvd_of_dvd_of_dvd h2d hpd,hle,by omega⟩
     have hcard:Sj.card<=(range (r/p^j+1)).card:=by
       refine card_le_card_of_injOn (fun x=>(x-x0)/(2*p^j)) (fun x hx=>?_) (fun a ha b hb heq=>?_)
       . dsimp only
         have hx':=hsub x hx;have hlt:(x-x0)/(2*p^j)<=r/p^j:=by
           rw[<-dDM];exact Nat.div_le_div_right (Nat.div_le_div_right hx'.2.2)
         exact mem_range.mpr (by omega)
       . dsimp only at heq
         have ha':=hsub a ha;have hb':=hsub b hb;have h1:=dC ha'.1;have h2:=dC hb'.1;rw[heq] at h1;omega
     rw[card_range] at hcard;exact hcard
   . rw[nNE.mp hne,Finset.card_empty];simp
private theorem scale_j1_prime_free {m n k p:Nat}(hsep:n+k<=m)(heq:lInt m k=lInt n k)(hp:p.Prime)(hm1:m < p)(hm2:p<=m+k):False:=by
 obtain ⟨x,hx,hpx⟩:=(pDL hp).mp (heq ▸ (pDL hp).mpr ⟨p,mIo.mpr ⟨hm1,hm2⟩,dvd_refl p⟩);have hx':=mIo.mp hx;have:=dD (by omega) hpx;omega
private theorem linear_substrip_1 {m n k:Nat}(hk:K_L<=k)(hsep:n+k<=m)(hm:m < 7*k):lInt m k≠lInt n k:=fun heq=>by
 obtain ⟨p,hp,hm1,hm2⟩:=prime_in_interval_of_lt7 hk (by omega) hm L_nat_le_4_pow (fun _ ht=>L_nat_le_2829_pow ht)
 exact scale_j1_prime_free hsep heq hp hm1 hm2
end OMA677LinSub1

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H2_R1.H3 := by
  intro m n k hk _hkhi hsep hm
  exact OMA677LinSub1.linear_substrip_1 hk hsep hm
