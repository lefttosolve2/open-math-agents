import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

namespace OMA677LinBridge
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
private theorem pow_succ_ge_270 {k:Nat}(hk:1<=k):27*k^(k+1)<=10*(k+1)^(k+1):=by
 by_cases h3:k < 3
 . interval_cases k <;> decide
 . obtain ⟨t,rfl⟩:∃ t,k=t+3:=⟨k-3,by omega⟩;set u:=t+3
   have hbin:∑ j∈range 5,u^(u+1-j)*(u+1).choose j<=(u+1)^(u+1):=by
    have h:=add_pow 1 u (u+1);rw[show 1+u=u+1 by omega] at h;rw[h]
    simpa only[one_pow,one_mul,Nat.cast_id] using sSS (f:=fun j=>1^j*u^(u+1-j)*(u+1).choose j) (range_mono (by omega))
   set P:=24*u^4+24*(u+1)*u^3+12*(u+1)*u^3+4*(u+1)*(t+2)*u^2+(u+1)*u*(t+2)*(t+1);have h24:24 * ∑ j∈range 5,u^(u+1-j)*(u+1).choose j=P*u^t:=by
    have hd:∀ j,j.factorial*(u+1).choose j=(u+1).descFactorial j:=fun j=>(Nat.descFactorial_eq_factorial_mul_choose _ _).symm;have c0:(u+1).choose 0=1:=by simp
    have c1:1*(u+1).choose 1=u+1:=by simp[Nat.choose_one_right]
    have c2:2*(u+1).choose 2=u*(u+1):=by simpa[Nat.descFactorial,Nat.factorial] using hd 2
    have c3:6*(u+1).choose 3=(t+2)*(u*(u+1)):=by simpa[Nat.descFactorial,Nat.factorial,u] using hd 3
    have c4:24*(u+1).choose 4=(t+1)*((t+2)*(u*(u+1))):=by simpa[Nat.descFactorial,Nat.factorial,u] using hd 4
    simp only[sum_range_succ,sum_range_zero,zero_add];rw[show u+1-0=4+t by omega,show u+1-1=3+t by omega,show u+1-2=2+t by omega,show u+1-3=1+t by omega,show u+1-4=0+t by omega]
    simp only[pA,pow_zero,pow_one,one_mul,mul_add];have s0:24*(u^4*u^t*(u+1).choose 0)=24*u^4*u^t:=by rw[c0];ring
    have s1:24*(u^3*u^t*(u+1).choose 1)=24*(u+1)*u^3*u^t:=by calc _=24*(1*(u+1).choose 1)*u^3*u^t:=by ring
     _=_:=by rw[c1]
    have s2:24*(u^2*u^t*(u+1).choose 2)=12*(u+1)*u^3*u^t:=by calc _=12*(2*(u+1).choose 2)*u^2*u^t:=by ring
     _=_:=by rw[c2];ring
    have s3:24*(u*u^t*(u+1).choose 3)=4*(u+1)*(t+2)*u^2*u^t:=by calc _=4*(6*(u+1).choose 3)*u*u^t:=by ring
     _=_:=by rw[c3];ring
    have s4:24*(u^t*(u+1).choose 4)=(u+1)*u*(t+2)*(t+1)*u^t:=by calc _=(24*(u+1).choose 4)*u^t:=by ring
     _=_:=by rw[c4];ring
    rw[s0,s1,s2,s3,s4];dsimp only[P];ring
   have hpoly:65*u^4<=P:=by
    have:P=65*u^4+(879+890*t+301*t^2+34*t^3):=by dsimp only[P,u];ring
    omega
   have h65:65*u^(u+1)<=24*(u+1)^(u+1):=calc
    65*u^(u+1)=65*u^4*u^t:=by rw[show u+1=4+t by omega,pA];ring
    _<=P*u^t:=mR _ hpoly
    _<=24*(u+1)^(u+1):=by rw[<-h24];exact mL 24 hbin
   refine lM ?_ (by decide:0 < 24)
   calc 24*(27*u^(u+1))=648*u^(u+1):=by ring
    _<=650*u^(u+1):=mR _ (by decide)
    _=10*(65*u^(u+1)):=by ring
    _<=10*(24*(u+1)^(u+1)):=mL 10 h65
    _=24*(10*(u+1)^(u+1)):=by ring
private theorem stirling_fact_ub_mul {k:Nat}(hk:6<=k):27^k*k.factorial<=(10*k)^k*k:=by
 induction k,hk using Nat.le_induction with
 | base=>decide
 | succ k hk ih =>
   rw[pS,fSc]
   calc 27^k*27*((k+1)*k.factorial)=27*(k+1)*(27^k*k.factorial):=by ring
    _<=27*(k+1)*((10*k)^k*k):=mL _ ih
    _=10^k*(k+1)*(27*k^(k+1)):=by rw[mPw,pS];ring
    _<=10^k*(k+1)*(10*(k+1)^(k+1)):=mL _ (pow_succ_ge_270 (by omega))
    _=(10*(k+1))^(k+1)*(k+1):=by rw[mPw,pS 10];ring
private theorem lcmInterval_stirling_lb {m k:Nat}(hk:6<=k):(27*(m+1))^k<=(10*k)^k*lInt m k:=by
 have hprod:(m+1)^k<=prodInterval m k:=calc (m+1)^k = ∏ _i∈Ioc m (m+k),(m+1):=by simp
  _<=prodInterval m k:=pLP fun _ hi=>by have:=mIo.mp hi;omega
 refine lM ?_ (by omega:0 < k)
 calc k*(27*(m+1))^k=27^k*(k*(m+1)^k):=by rw[mPw];ring
  _<=27^k*(k*prodInterval m k):=mL _ (mL k hprod)
  _<=27^k*(k.factorial*lInt m k):=mL _ (dD (mP (fP k) (lPs m k)) (k_prod_dvd_fact_lcm (by omega)))
  _=(27^k*k.factorial)*lInt m k:=by ring
  _<=((10*k)^k*k)*lInt m k:=mR _ (stirling_fact_ub_mul hk)
  _=k*((10*k)^k*lInt m k):=by ring
private theorem coprime_subset_card (m k a0:Nat)(ha0:1<=a0):let S:=(Ioc m (m+k)).filter (fun x=>¬ a0∣x)
    k-k/a0-1<=S.card/\S.card<=k-k/a0:=by
 intro S;have hp:=card_filter_add_card_filter_not (s:=Ioc m (m+k)) (p:=fun x=>a0∣x);rw[cIo,aSL,cFD m k a0 (by omega)] at hp
 have hlo:k/a0<=(m+k)/a0-m/a0:=by have:=dAD m k a0 (by omega);omega
 have hhi:(m+k)/a0-m/a0<=k/a0+1:=by
  by_cases hk0:k=0;subst hk0;simp
  exact lT (dSP (by omega) (by omega)) (aR (Nat.div_le_div_right (by omega)) 1)
 change (m+k)/a0-m/a0+S.card=k at hp;omega
private theorem sliceLb1 (Cl m k:Nat)(hCl:1<=Cl)(hk:16<=k)(hm:Cl*k<=m):(27*Cl)^k<=(4*Cl*k^4)*10^k*(coprimeSlice m k 1).lcm id:=by
 have h1:(coprimeSlice m k 1).lcm id=lInt m k:=by unfold coprimeSlice lInt;simp
 rw[h1];refine rM ?_ (pP (by omega:0 < k) (n:=k))
 have h4:1<=4*Cl*k^4:=by have:=pP (by omega:0 < k) (n:=4);nlinarith
 calc (27*Cl)^k*k^k=(27*(Cl*k))^k:=by rw[<-mPw];congr 1;ring
  _<=(27*(m+1))^k:=pL (by omega) k
  _<=(10*k)^k*lInt m k:=lcmInterval_stirling_lb (by omega)
  _=(1*10^k*lInt m k)*k^k:=by rw[mPw];ring
  _<=((4*Cl*k^4)*10^k*lInt m k)*k^k:=mR _ (mR _ (mR _ h4))
private theorem sliceLb2 (Cl m k:Nat)(hCl:1<=Cl)(hk:16<=k)(hm:Cl*k<=m):(108*Cl)^((k-1)/2)<=(4*Cl*k^4)*10^((k-1)/2)*(coprimeSlice m k 2).lcm id:=by
 have hS:coprimeSlice m k 2=(Ioc m (m+k)).filter (fun x=>¬ 2∣x):=by unfold coprimeSlice;simp
 rw[hS];set S:=(Ioc m (m+k)).filter (fun x=>¬ 2∣x);set r:=(k-1)/2;set v:=r.factorial.factorization 2
 have hSp:∀ x∈S,0 < x:=fun _ hx=>iPo (mFl.mp hx).1;have hrc:r<=S.card:=by have h:=(coprime_subset_card m k 2 (by decide)).1;change k-k/2-1<=S.card at h;omega
 have hpr:(Cl*k)^r<=∏ x∈S,x:=calc
  (Cl*k)^r<=(Cl*k)^S.card:=pR (mP (by omega) (by omega)) hrc
  _ = ∏ _x∈S,(Cl*k):=by simp
  _<=∏ x∈S,x:=pLP fun _ hx=>by have:=mIo.mp (mFl.mp hx).1;omega
 have h2r:2^r<=(2*r)*2^v:=calc
  2^r<=2^(v+(Nat.log 2 r+1)):=pR (by decide) (by have:=tPF r (by omega);omega)
  _=(2*2^Nat.log 2 r)*2^v:=by rw[pA,pS2];ring
  _<=(2*r)*2^v:=mR _ (mL 2 (Nat.pow_log_le_self 2 (by omega)))
 have hrr:2*r*r<=4*Cl*k^4:=calc
  2*r*r<=k*k:=mM (by omega) (by omega)
  _=k^2:=(sq k).symm
  _<=k^4:=pR (by omega) (by decide)
  _=1*k^4:=(one_mul _).symm
  _<=4*Cl*k^4:=mR _ (by omega)
 refine rM ?_ (pP (by omega:0 < k) (n:=r))
 calc (108*Cl)^r*k^r=2^r*27^r*(2^r*(Cl*k)^r):=by simp only[<-mPw];congr 1;ring
  _<=2^r*27^r*(((2*r)*2^v)*∏ x∈S,x):=mL _ (mM h2r hpr)
  _=2^r*(2*r)*27^r*(2^v*∏ x∈S,x):=by ring
  _<=2^r*(2*r)*27^r*(r.factorial*S.lcm id):=mL _ (dD (mP (fP r) (lPo hSp)) (odd_slice_dvd_lcm m k (by omega)))
  _=2^r*(2*r)*(27^r*r.factorial)*S.lcm id:=by ring
  _<=2^r*(2*r)*((10*r)^r*r)*S.lcm id:=mR _ (mL _ (stirling_fact_ub_mul (by omega)))
  _=(2*r*r)*(10*(2*r))^r*S.lcm id:=by simp only[mPw];ring
  _<=(4*Cl*k^4)*(10*k)^r*S.lcm id:=mR _ (mM hrr (pL (by omega) r))
  _=((4*Cl*k^4)*10^r*S.lcm id)*k^r:=by rw[mPw];ring
private def SF (z:Nat):Finset Nat:=(Icc 1 z).filter Squarefree
private def SE (z:Nat):Finset Nat:=(SF z).filter (fun d=>Even d.primeFactors.card)
private def SO (z:Nat):Finset Nat:=(SF z).filter (fun d=>Odd d.primeFactors.card)
private def Ys (z d:Nat):Nat:=∑ r∈(SF z).filter (d∣·),L_nat z/r.totient
private def Ws (z d:Nat):Nat:=d*Ys z d
private def GM (z:Nat):Nat:=∑ r∈SF z,L_nat z/r.totient
private def HM (z:Nat):Nat:=∑ n∈Icc 1 z,L_nat z/n
private def rad (n:Nat):Nat:=∏ p∈n.primeFactors,p
private def sY (U:Finset Nat)(z g:Nat):Nat:=∑ d∈U.filter (g∣·),Ys z d
private def sG (U V:Finset Nat)(z:Nat):Nat:=∑ a∈U,∑ b∈V,Nat.gcd a b*Ys z a*Ys z b
private def sC (I U V:Finset Nat)(z:Nat):Nat:=∑ a∈U,∑ b∈V,Ws z a*Ws z b*(I.filter (Nat.lcm a b∣·)).card
private lemma cDB {A H L:Nat}(hL:0 < L):let c:=((Ioc A (A+H)).filter (L∣·)).card
    L*c<=H+L/\H<=L*c+L:=by
 intro c;dsimp only[c];rw[cFD A H L hL];have hsub:L*((A+H)/L-A/L)+L*(A/L)=L*((A+H)/L):=by
  rw[<-mul_add,sAC (Nat.div_le_div_right (Nat.le_add_right A H))]
 have:=dAM A L;have:=dAM (A+H) L;have:=mLt A hL;have:=mLt (A+H) hL;omega
private lemma dvd_L {z n:Nat}(h1:1<=n)(h2:n<=z):n∣L_nat z:=dvd_lcm (f:=id) (mIc.mpr ⟨h1,h2⟩)
private lemma sf_pos {z d:Nat}(h:d∈SF z):0 < d:=by simp only[SF,mFl,mIc] at h;omega
private lemma sf_le {z d:Nat}(h:d∈SF z):d<=z:=(mIc.mp (mFl.mp h).1).2
private lemma sf_sf {z d:Nat}(h:d∈SF z):Squarefree d:=(mFl.mp h).2
private lemma tDL {z r:Nat}(hr:r∈SF z):r.totient∣L_nat z:=dvd_L (Nat.totient_pos.mpr (sf_pos hr)) (lT (Nat.totient_le r) (sf_le hr))
private lemma one_sf {z:Nat}(hz:1<=z):1∈SF z:=mFl.mpr ⟨mIc.mpr ⟨le_rfl,hz⟩,squarefree_one⟩
private lemma Ws_one (z:Nat):Ws z 1=GM z:=by unfold Ws Ys GM;rw[one_mul];congr 1;ext r;simp
private lemma GM_pos {z:Nat}(hz:1<=z):0 < GM z:=by
 have h:=single_le_sum (f:=fun r=>L_nat z/r.totient) (fun _ _=>Nat.zero_le _) (one_sf hz);simp only[Nat.totient_one,Nat.div_one] at h;exact lt_of_lt_of_le (lP0 z) h
private lemma sDj (z:Nat):Disjoint (SE z) (SO z) :=
 disjoint_left.mpr fun _ h1 h2=>Nat.not_even_iff_odd.mpr (mFl.mp h2).2 (mFl.mp h1).2
private lemma sUn (z:Nat):SE z∪SO z=SF z:=by
 ext d;simp only[SE,SO,mem_union,mFl]
 exact ⟨fun h=>h.elim And.left And.left,fun h=>(Nat.even_or_odd d.primeFactors.card).elim (fun e=>Or.inl ⟨h,e⟩) (fun o=>Or.inr ⟨h,o⟩)⟩
private lemma sf_dvd {z r d:Nat}(hr:r∈SF z)(hd:d∣r):d∈SF z :=
 mFl.mpr ⟨mIc.mpr ⟨pDP hd (sf_pos hr),lT (dD (sf_pos hr) hd) (sf_le hr)⟩,(sf_sf hr).squarefree_of_dvd hd⟩
private lemma cDS {r d:Nat}(hr:Squarefree r)(hd:d∣r):Nat.Coprime d (r/d) :=
 Nat.coprime_of_dvd fun p hp hpd hpq=>hp.not_isUnit (hr p (by have h:=Nat.mul_dvd_mul hpd hpq;rwa[dC hd] at h))
private lemma pf_mul_p {a p:Nat}(ha:a≠0)(hp:p.Prime)(hnd:¬ p∣a):(a*p).primeFactors=insert p a.primeFactors/\p ∉ a.primeFactors :=
 ⟨by rw[Nat.primeFactors_mul ha hp.ne_zero,hp.primeFactors,union_singleton],fun hm=>hnd (Nat.dvd_of_mem_primeFactors hm)⟩
private lemma cEO {z g r:Nat}(hr:r∈SF z)(hgr:g∣r)(hne:g≠r):((SE z).filter (fun d=>g∣d/\d∣r)).card=((SO z).filter (fun d=>g∣d/\d∣r)).card:=by
 have hrp:=sf_pos hr;have hrsf:=sf_sf hr;have htgt:1 < r/g:=by
  have hm:=dC hgr;by_contra hle;have h0:r/g≠0:=fun h=>by rw[h,mul_zero] at hm;omega
  rw[Nat.le_antisymm (Nat.le_of_not_lt hle) (Nat.pos_of_ne_zero h0),mul_one] at hm;exact hne hm
 set p:=(r/g).minFac;have hp:p.Prime:=Nat.minFac_prime (by omega)
 have hpt:p∣r/g:=Nat.minFac_dvd _;have hpr:p∣r:=dvd_trans hpt (dD2 hgr);have hpng:¬ p∣g:=fun hpg=>hp.not_isUnit (hrsf p (by have h:=Nat.mul_dvd_mul hpg hpt;rwa[dC hgr] at h))
 let f:Nat->Nat:=fun d=>if p∣d then d/p else d*p;have hf:∀ d,d∈SF z->g∣d->d∣r->f d∈SF z/\g∣f d/\f d∣r/\f (f d)=d /\
     (Even d.primeFactors.card<->Odd (f d).primeFactors.card):=fun d hd hgd hdr=>by
  have hdp:=sf_pos hd;by_cases hpd:p∣d
  . have hqp:0 < d/p:=pDP (dD2 hpd) hdp
    have hnd:¬ p∣d/p:=fun h2=>hp.not_isUnit (hrsf p (dvd_trans (by have h:=Nat.mul_dvd_mul_left p h2;rwa[dC hpd] at h) hdr))
    have hgdp:g∣d/p:=by obtain ⟨k,hk⟩:=(hp.coprime_iff_not_dvd.mpr hpng).symm.mul_dvd_of_dvd_of_dvd hgd hpd;exact ⟨k,eML hp.pos (by rw[dC hpd];linarith)⟩
    have hff:f (d/p)=d:=by simp only[f,if_neg hnd];rw[mC,dC hpd]
    have hfc:=pf_mul_p (nG hqp) hp hnd;rw[show d/p*p=d by rw[mC,dC hpd]] at hfc
    simp only[f,if_pos hpd];exact ⟨sf_dvd hr (dvd_trans (dD2 hpd) hdr),hgdp,dvd_trans (dD2 hpd) hdr,hff,
     by rw[hfc.1,card_insert_of_notMem hfc.2,Nat.even_add_one,Nat.not_even_iff_odd]⟩
  . have hdpr:d*p∣r:=(hp.coprime_iff_not_dvd.mpr hpd).symm.mul_dvd_of_dvd_of_dvd hdr hpr
    have hff:f (d*p)=d:=by simp only[f,if_pos (dvd_mul_left p d)];exact Nat.mul_div_cancel d hp.pos
    have hfc:=pf_mul_p (nG hdp) hp hpd;simp only[f,if_neg hpd];exact ⟨sf_dvd hr hdpr,dvd_mul_of_dvd_left hgd p,hdpr,hff,by rw[hfc.1,card_insert_of_notMem hfc.2,Nat.odd_add_one,Nat.not_odd_iff_even]⟩
 refine card_bij (fun d _=>f d) ?_ ?_ ?_
 . intro d hd;simp only[SE,SO,mFl] at hd ⊢;have h:=hf d hd.1.1 hd.2.1 hd.2.2;exact ⟨⟨h.1,h.2.2.2.2.mp hd.1.2⟩,h.2.1,h.2.2.1⟩
 . intro a h1 b h2 h;simp only[SE,mFl] at h1 h2;rw[<-(hf a h1.1.1 h1.2.1 h1.2.2).2.2.2.1,<-(hf b h2.1.1 h2.2.1 h2.2.2).2.2.2.1,h]
 . intro d' h';simp only[SO,mFl] at h';have h:=hf d' h'.1.1 h'.2.1 h'.2.2;have h2:=hf (f d') h.1 h.2.1 h.2.2.1;rw[h.2.2.2.1] at h2
   exact ⟨f d',by simp only[SE,mFl];exact ⟨⟨h.1,h2.2.2.2.2.mpr h'.1.2⟩,h.2.1,h.2.2.1⟩,h.2.2.2.1⟩
private lemma dFb (z g:Nat)(hg:g∈SF z):(Even g.primeFactors.card->sY (SE z) z g=sY (SO z) z g+L_nat z/g.totient)/\(Odd g.primeFactors.card->sY (SO z) z g=sY (SE z) z g+L_nat z/g.totient):=by
 have exp:∀ U:Finset Nat,sY U z g = ∑ r∈(SF z).filter (g∣·),(U.filter (fun d=>g∣d/\d∣r)).card*(L_nat z/r.totient):=fun U=>by
  unfold sY Ys
  trans ∑ d∈U.filter (g∣·),∑ r∈(SF z).filter (g∣·),if d∣r then L_nat z/r.totient else 0
  . refine sCg rfl fun d hd=>?_;rw[mFl] at hd;rw[<-sFl];congr 1;ext r;simp only[mFl]
    exact ⟨fun ⟨hr,hdr⟩=>⟨⟨hr,dvd_trans hd.2 hdr⟩,hdr⟩,fun ⟨⟨hr,_⟩,hdr⟩=>⟨hr,hdr⟩⟩
  . rw[sum_comm];refine sCg rfl fun r _=>?_;rw[<-sFl,sCn,sEM];congr 2;ext d;simp only[mFl];tauto
 have hE:=exp (SE z);have hO:=exp (SO z);have hgm:g∈(SF z).filter (g∣·):=mFl.mpr ⟨hg,dvd_refl g⟩;have hrest:∑ r∈((SF z).filter (g∣·)).erase g,((SE z).filter (fun d=>g∣d/\d∣r)).card*(L_nat z/r.totient) =
     ∑ r∈((SF z).filter (g∣·)).erase g,((SO z).filter (fun d=>g∣d/\d∣r)).card*(L_nat z/r.totient) :=
  sCg rfl fun r hr=>by rw[mem_erase,mFl] at hr;rw[cEO hr.2.1 hr.2.2 (Ne.symm hr.1)]
 have hself:∀ (P:Nat->Prop) [DecidablePred P],(((SF z).filter P).filter (fun d=>g∣d/\d∣g)).card=if P g then 1 else 0:=fun P _=>by
  by_cases hP:P g
  . rw[if_pos hP,show ((SF z).filter P).filter (fun d=>g∣d/\d∣g)={g} by ext d;simp only[mFl,mem_singleton];exact ⟨fun ⟨_,h1,h2⟩=>Nat.dvd_antisymm h2 h1,by rintro rfl;exact ⟨⟨hg,hP⟩,dvd_refl _,dvd_refl _⟩⟩,card_singleton]
  . rw[if_neg hP,show ((SF z).filter P).filter (fun d=>g∣d/\d∣g) = ∅ by ext d;simp only[mFl,notMem_empty,iff_false];rintro ⟨⟨_,hPd⟩,h1,h2⟩;exact hP (Nat.dvd_antisymm h2 h1 ▸ hPd),card_empty]
 rw[<-aSE _ _ hgm] at hE hO;unfold SE at hE hrest ⊢;unfold SO at hO hrest ⊢;rw[hself] at hE hO
 exact ⟨fun he=>by rw[if_pos he,one_mul] at hE;rw[if_neg (Nat.not_odd_iff_even.mpr he),zero_mul,zero_add] at hO;rw[hE,hO,hrest,add_comm],
  fun ho=>by rw[if_neg (Nat.not_even_iff_odd.mpr ho),zero_mul,zero_add] at hE;rw[if_pos ho,one_mul] at hO;rw[hE,hO,hrest,add_comm]⟩
private lemma sGE (U V:Finset Nat)(z:Nat)(hU:U⊆SF z):sG U V z = ∑ g∈SF z,g.totient*sY U z g*sY V z g:=by
 have hg:∀ a∈U,∀ b∈V,Nat.gcd a b = ∑ g∈(SF z).filter (fun g=>g∣a/\g∣b),g.totient:=fun a ha b _=>by
  have h1:=hU ha;rw[<-Nat.sum_totient (Nat.gcd a b)];congr 1;ext g;simp only[mDv,mFl];exact ⟨fun ⟨h,_⟩=>⟨sf_dvd h1 (dvd_trans h (Nat.gcd_dvd_left a b)),dvd_trans h (Nat.gcd_dvd_left a b),dvd_trans h (Nat.gcd_dvd_right a b)⟩,
   fun ⟨_,h1',h2'⟩=>⟨Nat.dvd_gcd h1' h2',nG (Nat.gcd_pos_of_pos_left b (sf_pos h1))⟩⟩
 unfold sG
 calc _ = ∑ a∈U,∑ b∈V,∑ g∈SF z,if g∣a/\g∣b then g.totient*Ys z a*Ys z b else 0 :=
        sCg rfl fun a ha=>sCg rfl fun b hb=>by rw[hg a ha b hb,sMl,sMl,<-sFl]
  _ = ∑ g∈SF z,∑ a∈U,∑ b∈V,if g∣a/\g∣b then g.totient*Ys z a*Ys z b else 0:=by
        rw[show (∑ a∈U,∑ b∈V,∑ g∈SF z,if g∣a/\g∣b then g.totient*Ys z a*Ys z b else 0) =
         ∑ a∈U,∑ g∈SF z,∑ b∈V,if g∣a/\g∣b then g.totient*Ys z a*Ys z b else 0 from sCg rfl fun _ _=>sum_comm,sum_comm]
  _ = ∑ g∈SF z,g.totient*sY U z g*sY V z g:=sCg rfl fun g _=>by
        unfold sY;symm
        calc g.totient*(∑ d∈U.filter (g∣·),Ys z d)*(∑ d∈V.filter (g∣·),Ys z d)
            = ∑ a∈U.filter (g∣·),∑ b∈V.filter (g∣·),g.totient*Ys z a*Ys z b:=by
              rw[show g.totient*(∑ d∈U.filter (g∣·),Ys z d) = ∑ a∈U.filter (g∣·),g.totient*Ys z a from mSm _ _ _,sMl]
              exact sCg rfl fun _ _=>mSm _ _ _
         _ = ∑ a∈U,if g∣a then ∑ b∈V.filter (g∣·),g.totient*Ys z a*Ys z b else 0:=sFl _ _
         _ = ∑ a∈U,∑ b∈V,if g∣a/\g∣b then g.totient*Ys z a*Ys z b else 0:=sCg rfl fun a _=>by
              by_cases h1:g∣a
              . rw[if_pos h1,sFl];exact sCg rfl fun b _=>by by_cases h2:g∣b <;> simp[h1,h2]
              . rw[if_neg h1];symm;exact sum_eq_zero fun _ _=>if_neg fun h=>h1 h.1
private lemma sDg (z:Nat):sG (SE z) (SE z) z+sG (SO z) (SO z) z=L_nat z*GM z+2*sG (SE z) (SO z) z:=by
 rw[sGE (SE z) (SE z) z (fSb _ _),sGE (SO z) (SO z) z (fSb _ _),sGE (SE z) (SO z) z (fSb _ _),
  <-sAD,mSm];unfold GM;rw[mSm,<-sAD]
 refine sCg rfl fun g hg=>?_
 have hf:=dFb z g hg;have hd:=dC (tDL hg);have hsq:sY (SE z) z g^2+sY (SO z) z g^2=(L_nat z/g.totient)^2+2*sY (SE z) z g*sY (SO z) z g:=by
  rcases Nat.even_or_odd g.primeFactors.card with h | h;rw[hf.1 h];ring;rw[hf.2 h];ring
 calc g.totient*sY (SE z) z g*sY (SE z) z g+g.totient*sY (SO z) z g*sY (SO z) z g
     = g.totient*(sY (SE z) z g^2+sY (SO z) z g^2):=by ring
  _=(g.totient*(L_nat z/g.totient))*(L_nat z/g.totient)+2*(g.totient*sY (SE z) z g*sY (SO z) z g):=by rw[hsq];ring
  _=L_nat z*(L_nat z/g.totient)+2*(g.totient*sY (SE z) z g*sY (SO z) z g):=by rw[hd]
private lemma wGM {z d:Nat}(hd:d∈SF z):Ws z d<=GM z:=by
 have hdsf:=sf_sf hd;have hdp:=sf_pos hd;have ht:∀ r∈(SF z).filter (d∣·),d*(L_nat z/r.totient) = ∑ t∈d.divisors,L_nat z/(t*(r/d)).totient:=fun r hr=>by
  rw[mFl] at hr;have hcd:=cDS (sf_sf hr.1) hr.2
  have hs:∑ t∈d.divisors,(d/t).totient=d:=by
   rw[show ∑ t∈d.divisors,(d/t).totient = ∑ u∈d.divisors,u.totient from sum_bij (fun t _=>d/t)
    (fun t ht=>by rw[mDv] at ht ⊢;exact ⟨dD2 ht.1,ht.2⟩)
    (fun a h1 b h2 h=>by rw[mDv] at h1 h2;have e1:=dC h1.1;rw[h] at e1;exact Nat.eq_of_mul_eq_mul_right (pDP (dD2 h2.1) hdp) (e1.trans (dC h2.1).symm))
    (fun u hu=>by rw[mDv] at hu;exact ⟨d/u,mDv.mpr ⟨dD2 hu.1,hu.2⟩,Nat.div_div_self hu.1 (nG hdp)⟩)
    (fun _ _=>rfl),Nat.sum_totient]
  conv_lhs=>arg 1;rw[<-hs]
  rw[sMl];refine sCg rfl fun t ht=>?_;rw[mDv] at ht
  have hcop:Nat.Coprime (t*(r/d)) (d/t):=Nat.Coprime.mul_left (cDS hdsf ht.1) (hcd.coprime_dvd_left (dD2 ht.1)).symm;have hphi:r.totient=(t*(r/d)).totient*(d/t).totient:=by
   rw[<-Nat.totient_mul hcop,show t*(r/d)*(d/t)=r by calc _=(t*(d/t))*(r/d):=by ring
    _=d*(r/d):=by rw[dC ht.1]
    _=r:=dC hr.2]
  have hp:0 < (t*(r/d)).totient:=Nat.totient_pos.mpr (mP (pDP ht.1 hdp) (pDP (dD2 hr.2) (sf_pos hr.1)))
  conv_rhs=>rw[show L_nat z=(t*(r/d)).totient*((d/t).totient*(L_nat z/r.totient)) by rw[<-mul_assoc,<-hphi,dC (tDL hr.1)]]
  rw[mDR _ hp]
 unfold Ws Ys GM;rw[mSm,sCg rfl ht,<-sum_product'];let P:=((SF z).filter (d∣·))×ˢd.divisors;have hinj:Set.InjOn (fun x:Nat × Nat=>x.2*(x.1/d)) P:=fun ⟨r1,t1⟩ h1 ⟨r2,t2⟩ h2 h=>by
  simp only[P,mem_coe,mem_product,mFl,mDv] at h1 h2;dsimp only at h;have hg:∀ r t,r∈SF z->d∣r->t∣d->Nat.gcd (t*(r/d)) d=t:=fun r t hr hdr htd=>by
   conv_lhs=>arg 2;rw[(dC htd).symm]
   rw[Nat.gcd_mul_left,((cDS (sf_sf hr) hdr).coprime_dvd_left (dD2 htd)).symm.gcd_eq_one,mul_one]
  have ht:t1=t2:=by rw[<-hg r1 t1 h1.1.1 h1.1.2 h1.2.1,h,hg r2 t2 h2.1.1 h2.1.2 h2.2.1]
  subst ht;have hq:=eML (pDP h1.2.1 hdp) h;exact Prod.ext (by rw[<-dC h1.1.2,hq,dC h2.1.2]) rfl
 have hm:P.image (fun x:Nat × Nat=>x.2*(x.1/d))⊆SF z:=fun x hx=>by
  rcases mem_image.mp hx with ⟨⟨r,t⟩,hrt,rfl⟩;simp only[P,mem_product,mFl,mDv] at hrt
  exact sf_dvd hrt.1.1 (by have h:=Nat.mul_dvd_mul_right hrt.2.1 (r/d);rwa[dC hrt.1.2] at h)
 rw[<-sum_image (f:=fun y:Nat=>L_nat z/y.totient) hinj];exact sSS hm
private lemma sWL {z:Nat}:∑ d∈SF z,Ws z d<=z*GM z :=
 calc _<=∑ _d∈SF z,GM z:=sSL fun _ hd=>wGM hd
  _=(SF z).card*GM z:=by rw[sCn,sEM]
  _<=z*GM z:=mR _ (by have h:=cLC (fSb (fun n=>Squarefree n) (Icc 1 z));rw[cIc] at h;exact lT h (by omega))
private lemma tMS (a b:Nat):2*a*b<=a^2+b^2:=by
 rcases le_total a b with h | h <;> (obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h;nlinarith)
private lemma sCS (I U V:Finset Nat)(z:Nat):∑ n∈I,(∑ a∈U.filter (·∣n),Ws z a)*(∑ b∈V.filter (·∣n),Ws z b)=sC I U V z:=by
 unfold sC
 trans ∑ n∈I,∑ a∈U,∑ b∈V,if Nat.lcm a b∣n then Ws z a*Ws z b else 0
 . refine sCg rfl fun n _=>?_;rw[sMl]
   trans ∑ a∈U,if a∣n then ∑ b∈V,if b∣n then Ws z a*Ws z b else 0 else 0
   . rw[<-sFl];exact sCg rfl fun _ _=>by rw[mSm,<-sFl]
   . refine sCg rfl fun a _=>?_;by_cases h1:a∣n
     . rw[if_pos h1];refine sCg rfl fun b _=>?_;by_cases h2:b∣n
       . rw[if_pos h2,if_pos (Nat.lcm_dvd h1 h2)]
       . rw[if_neg h2,if_neg fun hl=>h2 (dvd_trans (Nat.dvd_lcm_right a b) hl)]
     . rw[if_neg h1];symm;exact sum_eq_zero fun b _=>if_neg fun hl=>h1 (dvd_trans (Nat.dvd_lcm_left a b) hl)
 . rw[sum_comm];refine sCg rfl fun a _=>?_;rw[sum_comm]
   exact sCg rfl fun b _=>by rw[<-sFl,sCn,sEM,mC]
private lemma sGM {A H z:Nat}(hz:1<=z)(hA:z<=A):GM z*primeCount A (A+H)<=L_nat z*H+GM z*z^2:=by
 let I:=Ioc A (A+H);let P:=fun n=>∑ d∈(SE z).filter (·∣n),Ws z d;let N:=fun n=>∑ d∈(SO z).filter (·∣n),Ws z d;have hpt:∀ n∈I,(if n∈primesIn A (A+H) then GM z^2 else 0)+2*P n*N n<=P n^2+N n^2:=fun n _=>by
  by_cases hp:n∈primesIn A (A+H)
  . rw[if_pos hp];have hnp:=(mFl.mp hp).2;have hng:z < n:=by have:=mIo.mp (mFl.mp hp).1;omega
    have hP:P n=GM z:=by
     have hs:(SE z).filter (·∣n)={1}:=by
      ext d;simp only[SE,mFl,mem_singleton]
      exact ⟨fun ⟨⟨hd,_⟩,hdn⟩=>((Nat.dvd_prime hnp).mp hdn).elim id fun h=>by have:=sf_le hd;omega,
       by rintro rfl;exact ⟨⟨one_sf hz,by simp[Nat.primeFactors_one]⟩,one_dvd n⟩⟩
     simp only[P,hs,sum_singleton,Ws_one]
    have hN:N n=0:=by
     have hs:(SO z).filter (·∣n) = ∅:=by
      ext d;simp only[SO,mFl,notMem_empty,iff_false];rintro ⟨⟨hd,ho⟩,hdn⟩
      rcases (Nat.dvd_prime hnp).mp hdn with rfl | rfl;simp[Nat.primeFactors_one] at ho;have:=sf_le hd;omega
     simp only[N,hs,sum_empty]
    rw[hP,hN];ring_nf;exact le_rfl
  . rw[if_neg hp,zero_add];exact tMS (P n) (N n)
 have hsum:=sSL hpt;rw[sAD,sAD] at hsum;have hpr:∑ n∈I,(if n∈primesIn A (A+H) then GM z^2 else 0)=GM z^2*primeCount A (A+H):=by
  rw[<-sFl,sCn,sEM,mC];congr 2;ext n;rw[mFl];simp only[I,primesIn];rw[mFl];tauto
 have h00:∑ n∈I,P n^2=sC I (SE z) (SE z) z:=by rw[show ∑ n∈I,P n^2 = ∑ n∈I,P n*P n from sCg rfl fun _ _=>sq _];exact sCS I (SE z) (SE z) z
 have h11:∑ n∈I,N n^2=sC I (SO z) (SO z) z:=by rw[show ∑ n∈I,N n^2 = ∑ n∈I,N n*N n from sCg rfl fun _ _=>sq _];exact sCS I (SO z) (SO z) z
 have h01:∑ n∈I,2*P n*N n=2*sC I (SE z) (SO z) z:=by rw[<-sCS I (SE z) (SO z) z,mSm];exact sCg rfl fun _ _=>by ring
 rw[hpr,h00,h11,h01] at hsum
 have hup:∀ U V:Finset Nat,U⊆SF z->V⊆SF z->sC I U V z<=H*sG U V z+(∑ d∈U,Ws z d)*(∑ d∈V,Ws z d):=fun U V hU hV=>by
  unfold sC sG;rw[mSm,sMl,<-sAD];refine sSL fun a ha=>?_;rw[mSm,mSm,<-sAD];refine sSL fun b hb=>?_;have hle:=(cDB (A:=A) (H:=H) (Nat.lcm_pos (sf_pos (hU ha)) (sf_pos (hV hb)))).1;have hlg:=Nat.gcd_mul_lcm a b;set c:=(I.filter (Nat.lcm a b∣·)).card;have h1:Ws z a*Ws z b=Nat.gcd a b*Nat.lcm a b*Ys z a*Ys z b:=calc Ws z a*Ws z b=(a*b)*Ys z a*Ys z b:=by unfold Ws;ring
   _=_:=by rw[<-hlg]
  calc Ws z a*Ws z b*c=(Nat.gcd a b*Ys z a*Ys z b)*(Nat.lcm a b*c):=by rw[h1];ring
   _<=(Nat.gcd a b*Ys z a*Ys z b)*(H+Nat.lcm a b):=mL _ hle
   _=H*(Nat.gcd a b*Ys z a*Ys z b)+Ws z a*Ws z b:=by rw[h1];ring
 have hlo:H*sG (SE z) (SO z) z<=sC I (SE z) (SO z) z+(∑ d∈SE z,Ws z d)*(∑ d∈SO z,Ws z d):=by
  unfold sC sG;rw[mSm,sMl,<-sAD];refine sSL fun a ha=>?_;rw[mSm,mSm,<-sAD];refine sSL fun b hb=>?_;have hle:=(cDB (A:=A) (H:=H) (Nat.lcm_pos (sf_pos (fSb _ _ ha)) (sf_pos (fSb _ _ hb)))).2;have hlg:=Nat.gcd_mul_lcm a b;set c:=(I.filter (Nat.lcm a b∣·)).card;have h1:Ws z a*Ws z b=Nat.gcd a b*Nat.lcm a b*Ys z a*Ys z b:=calc Ws z a*Ws z b=(a*b)*Ys z a*Ys z b:=by unfold Ws;ring
   _=_:=by rw[<-hlg]
  calc H*(Nat.gcd a b*Ys z a*Ys z b)=(Nat.gcd a b*Ys z a*Ys z b)*H:=by ring
   _<=(Nat.gcd a b*Ys z a*Ys z b)*(Nat.lcm a b*c+Nat.lcm a b):=mL _ hle
   _=Ws z a*Ws z b*c+Ws z a*Ws z b:=by rw[h1];ring
 set U0:=∑ d∈SE z,Ws z d;set U1:=∑ d∈SO z,Ws z d;have hU:U0+U1 = ∑ d∈SF z,Ws z d:=by rw[<-sum_union (sDj z),sUn z]
 have hmain:GM z^2*primeCount A (A+H)<=L_nat z*GM z*H+(U0+U1)^2:=Nat.le_of_add_le_add_right (b:=2*(H*sG (SE z) (SO z) z)) (by
  have hu0:=hup (SE z) (SE z) (fSb _ _) (fSb _ _);have hu1:=hup (SO z) (SO z) (fSb _ _) (fSb _ _);have hd:=sDg z
  calc GM z^2*primeCount A (A+H)+2*(H*sG (SE z) (SO z) z)
     <=(GM z^2*primeCount A (A+H)+2*sC I (SE z) (SO z) z)+2*(U0*U1):=by have:=aL (mL 2 hlo) (GM z^2*primeCount A (A+H));linarith
   _<=(H*sG (SE z) (SE z) z+U0*U0)+(H*sG (SO z) (SO z) z+U1*U1)+2*(U0*U1):=aR (lT hsum (Nat.add_le_add hu0 hu1)) _
   _=H*(sG (SE z) (SE z) z+sG (SO z) (SO z) z)+(U0+U1)^2:=by ring
   _=L_nat z*GM z*H+(U0+U1)^2+2*(H*sG (SE z) (SO z) z):=by rw[hd];ring)
 have hUsq:(U0+U1)^2<=GM z^2*z^2:=by rw[hU];calc _<=(z*GM z)^2:=pL sWL 2
  _=_:=by ring
 exact lM (calc GM z*(GM z*primeCount A (A+H))=GM z^2*primeCount A (A+H):=by ring
  _<=L_nat z*GM z*H+GM z^2*z^2:=lT hmain (aL hUsq _)
  _=GM z*(L_nat z*H+GM z*z^2):=by ring) (GM_pos hz)
private lemma rPo (n:Nat):0 < rad n:=Finset.prod_pos fun _ hp=>(Nat.prime_of_mem_primeFactors hp).pos
private lemma rDv (n:Nat):rad n∣n:=Nat.prod_primeFactors_dvd n
private lemma rSf (n:Nat):Squarefree (rad n):=by
 unfold rad;rw[Nat.squarefree_iff_prime_squarefree];intro p hp hpp
 by_cases hm:p∈n.primeFactors
 . have hs:=mul_prod_erase n.primeFactors id hm;simp only[id] at hs;rw[<-hs] at hpp
   rcases hp.prime.exists_mem_finset_dvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hpp) with ⟨q,hq,hpq⟩
   rw[mem_erase] at hq;rcases (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq.2)).mp hpq with h1 | h2;exact hp.ne_one h1;exact hq.1 h2.symm
 . rcases hp.prime.exists_mem_finset_dvd (dvd_trans (dvd_mul_left p p) hpp) with ⟨q,hq,hpq⟩
   rcases (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hq)).mp hpq with h1 | h2;exact hp.ne_one h1;exact hm (h2 ▸ hq)
private lemma rE1 {n:Nat}(hn:0 < n):rad n=1<->n=1 :=
 ⟨fun h=>by by_contra hne;have hp:=Nat.minFac_prime hne;have hd:n.minFac∣rad n:=dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd n,nG hn⟩);rw[h] at hd;exact hp.ne_one (Nat.eq_one_of_dvd_one hd),
  by rintro rfl;simp[rad,Nat.primeFactors_one]⟩
private lemma rPp {p k m:Nat}(hp:p.Prime)(hk:1<=k)(hm:0 < m)(hnd:¬ p∣m):rad (p^k*m)=p*rad m:=by
 unfold rad;rw[Nat.primeFactors_mul (nG (pP hp.pos)) (nG hm),Nat.primeFactors_pow p (by omega),hp.primeFactors,singleton_union,prod_insert fun h=>hnd (Nat.dvd_of_mem_primeFactors h)]
private lemma gNt (p K:Nat)(hp:1<=p):(p-1)*(∑ j∈range K,p^j)+1=p^K:=by
 induction K with
 | zero=>simp
 | succ k ih =>
   rw[sum_range_succ,mul_add,add_assoc,add_comm ((p-1)*p^k),<-add_assoc,ih]
   calc p^k+(p-1)*p^k=(p-1+1)*p^k:=by ring
    _=p*p^k:=by rw[sAC hp]
    _=p^(k+1):=by rw[pS,mC]
private lemma tSR:∀ r:Nat,Squarefree r->∀ m:Nat,∀ A:Finset Nat,(∀ n∈A,0 < n/\rad n=r/\n∣m)->r.totient*(∑ n∈A,m/n)<=m:=by
 intro r;induction r using Nat.strong_induction_on with
 | h r ih =>
   intro hrsf m A hA;by_cases hAe:A = ∅;subst hAe;simp;have hAne:=nonempty_iff_ne_empty.mpr hAe
   by_cases hr1:r=1
   . subst hr1;simpa using sSS (f:=fun n=>m/n) (show A⊆{1} from fun n hn=>mem_singleton.mpr ((rE1 (hA n hn).1).mp (hA n hn).2.1))
   . have hrp:0 < r:=by rcases hAne with ⟨n0,hn0⟩;rw[<-(hA n0 hn0).2.1];exact rPo n0
     set p:=r.minFac;have hp:=Nat.minFac_prime hr1;have hpr:=Nat.minFac_dvd r;set r':=r/p;have hre:p*r' = r:=dC hpr;have hphi:r.totient=(p-1)*r'.totient:=by rw[<-hre,Nat.totient_mul (cDS hrsf hpr),Nat.totient_prime hp]
     set K:=A.sup (fun n=>n.factorization p);obtain ⟨n0,hn0,hKeq⟩:=exists_mem_eq_sup A hAne (fun n=>n.factorization p);have hpK:p^K∣m:=by rw[show K=n0.factorization p from hKeq];exact dvd_trans (oPD n0 p) (hA n0 hn0).2.2
     set Q:=m/p^K;have hme:p^K*Q=m:=dC hpK;have hpart:∑ n∈A,m/n = ∑ k∈Icc 1 K,∑ n∈A.filter (fun n=>n.factorization p=k),m/n:=by
      rw[<-sum_fiberwise_of_maps_to (g:=fun n=>n.factorization p) (t:=Icc 1 K)]
      intro n hn;refine mIc.mpr ⟨?_,le_sup (f:=fun x=>x.factorization p) hn⟩;exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw[Nat.support_factorization];exact Nat.mem_primeFactors.mpr ⟨hp,dvd_trans hpr ((hA n hn).2.1 ▸ rDv n),nG (hA n hn).1⟩))
     have hst:∀ k∈Icc 1 K,r'.totient*(∑ n∈A.filter (fun n=>n.factorization p=k),m/n)<=p^(K-k)*Q:=fun k hk=>by
      rw[mIc] at hk;let Ak:=(A.filter (fun n=>n.factorization p=k)).image (· / p^k)
      have hdk:p^k∣m:=dvd_trans (Nat.pow_dvd_pow p hk.2) hpK;have hmk:m/p^k=p^(K-k)*Q:=by conv_lhs=>rw[<-hme,show p^K=p^k*p^(K-k) by rw[<-pA,Nat.add_sub_of_le hk.2],mul_assoc];exact mDR _ (pP hp.pos)
      have hinj:Set.InjOn (· / p^k) (A.filter (fun n=>n.factorization p=k)):=fun a ha b hb h=>by
       simp only[mem_coe,mFl] at ha hb;dsimp only at h
       calc a=p^k*(a/p^k):=(dC (ha.2 ▸ oPD a p)).symm
        _=p^k*(b/p^k):=by rw[h]
        _=b:=dC (hb.2 ▸ oPD b p)
      have hsq:∑ n∈A.filter (fun n=>n.factorization p=k),m/n = ∑ n'∈Ak,(m/p^k)/n':=by
       rw[sum_image hinj];exact sCg rfl fun n hn=>by rw[dDM,dC ((mFl.mp hn).2 ▸ oPD n p)]
      rw[hsq,<-hmk];refine ih r' (Nat.div_lt_self hrp hp.one_lt) (hrsf.squarefree_of_dvd (dD2 hpr)) (m/p^k) Ak fun n' hn'=>?_
      rcases mem_image.mp hn' with ⟨n,hn,rfl⟩;rw[mFl] at hn
      have hpk:p^k∣n:=hn.2 ▸ oPD n p;have hn'p:0 < n/p^k:=pDP (dD2 hpk) (hA n hn.1).1;have hnd:¬ p∣n/p^k:=fun hpd=>by
       have h1:p^(k+1)∣n:=by have h:=Nat.mul_dvd_mul_left (p^k) hpd;rwa[dC hpk,<-pS] at h
       have hle:=(hp.pow_dvd_iff_le_factorization (nG (hA n hn.1).1)).mp h1;rw[hn.2] at hle;omega
      have hr':rad (n/p^k)=r':=by have h:=rPp hp hk.1 hn'p hnd;rw[dC hpk,(hA n hn.1).2.1] at h;exact eML hp.pos (h.symm.trans hre.symm)
      obtain ⟨c,hc⟩:=(hA n hn.1).2.2;exact ⟨hn'p,hr',⟨c,eML (pP hp.pos) (by rw[dC hdk,<-mul_assoc,dC hpk,hc])⟩⟩
     have hidx:∑ k∈Icc 1 K,p^(K-k) = ∑ j∈range K,p^j:=sum_bij (fun k _=>K-k)
      (fun k hk=>by rw[mIc] at hk;exact mem_range.mpr (by omega)) (fun _ ha _ hb h=>by rw[mIc] at ha hb;omega)
      (fun j hj=>by rw[mem_range] at hj;exact ⟨K-j,mIc.mpr ⟨by omega,by omega⟩,by omega⟩) (fun _ _=>rfl)
     calc r.totient*(∑ n∈A,m/n)=(p-1)*(∑ k∈Icc 1 K,r'.totient*(∑ n∈A.filter (fun n=>n.factorization p=k),m/n)):=by rw[hphi,hpart,mul_assoc,mSm]
      _<=(p-1)*(∑ k∈Icc 1 K,p^(K-k)*Q):=mL _ (sSL hst)
      _=((p-1)*(∑ j∈range K,p^j))*Q:=by rw[<-sMl,hidx,mul_assoc]
      _<=p^K*Q:=mR _ (by have:=gNt p K (le_of_lt hp.one_lt);omega)
      _=m:=hme
private lemma hMG (z:Nat):HM z<=GM z:=by
 unfold HM GM;rw[<-sum_fiberwise_of_maps_to (g:=rad) (t:=SF z)]
 . refine sSL fun r hr=>lM ?_ (Nat.totient_pos.mpr (sf_pos hr))
   rw[dC (tDL hr)];exact tSR r (sf_sf hr) (L_nat z) _ fun n hn=>by rw[mFl,mIc] at hn;exact ⟨by omega,hn.2,dvd_L hn.1.1 hn.1.2⟩
 . intro n hn;rw[mIc] at hn;exact mFl.mpr ⟨mIc.mpr ⟨rPo n,lT (dD (by omega) (rDv n)) hn.2⟩,rSf n⟩
private def fSum (K a:Nat):Nat->Nat | 0=>0 | n+1=>fSum K a n+K/(a+n+1)
private lemma fSL (K a n m:Nat) (hd:∀ u∈Ioc a (a+n),u∣m):fSum K a n*m<=K*(∑ u∈Ioc a (a+n),m/u):=by
 induction n with
 | zero=>simp[fSum]
 | succ k ih =>
   have hs:Ioc a (a+(k+1))=insert (a+k+1) (Ioc a (a+k)):=by ext x;simp only[mIo,mem_insert];omega
   rw[fSum,add_mul,hs,sum_insert (by simp only[mIo];omega),mul_add]
   have hlast:(K/(a+k+1))*m<=K*(m/(a+k+1)):=calc
    _=(K/(a+k+1))*((a+k+1)*(m/(a+k+1))):=by rw[dC (hd _ (by rw[hs];exact mem_insert_self _ _))]
    _=((a+k+1)*(K/(a+k+1)))*(m/(a+k+1)):=by ring
    _<=K*(m/(a+k+1)):=mR _ (dL K _)
   have:=ih (fun u hu=>hd u (by rw[hs];exact mem_insert_of_mem hu));omega
private lemma dSb (a r s m:Nat) (hs:0 < s) (hd:∀ u∈Ioc a (a+r),u*s∣m):∑ u∈Ioc a (a+r),m/u<=∑ n∈Ioc (a*s) ((a+r)*s),m/n:=by
 induction r with
 | zero=>simp
 | succ k ih =>
   have hL:Ioc a (a+(k+1))=insert (a+k+1) (Ioc a (a+k)):=by ext x;simp only[mIo,mem_insert];omega
   have hR:Ioc (a*s) ((a+(k+1))*s)=Ioc (a*s) ((a+k)*s)∪Ioc ((a+k)*s) ((a+k+1)*s):=by
    ext x;simp only[mIo,mem_union];have:=mR s (show a<=a+k by omega);have:=mR s (show a+k<=a+k+1 by omega);rw[show a+(k+1)=a+k+1 by omega];omega
   rw[hL,sum_insert (by simp only[mIo];omega),hR,sum_union (disjoint_left.mpr fun _ h1 h2=>by simp only[mIo] at h1 h2;omega)]
   have hih:=ih (fun u hu=>hd u (by rw[hL];exact mem_insert_of_mem hu))
   have hch:m/(a+k+1)<=∑ n∈Ioc ((a+k)*s) ((a+k+1)*s),m/n:=by
    have ht:m/(a+k+1)=s*(m/((a+k+1)*s)):=by conv_lhs=>rw[<-dC (hd (a+k+1) (by rw[hL];exact mem_insert_self _ _)),mul_assoc];exact mDR _ (by omega)
    have hc:(Ioc ((a+k)*s) ((a+k+1)*s)).card=s:=by rw[cIo];have:(a+k+1)*s=(a+k)*s+s:=(by ring);omega
    rw[ht,show s*(m/((a+k+1)*s)) = ∑ _n∈Ioc ((a+k)*s) ((a+k+1)*s),m/((a+k+1)*s) by rw[sCn,sEM,hc]]
    exact sSL fun n hn=>Nat.div_le_div_left (mIo.mp hn).2 (by have:=(mIo.mp hn).1;omega)
   omega
private lemma fB6:689000<=fSum 1000000 64 64:=by decide
private lemma fP6:4734000<=fSum 1000000 0 64:=by decide
private lemma fSm {L:Nat}(hL:L < 6):1000*(689*L+600)<=fSum 1000000 0 (2^L):=by interval_cases L <;> decide
private lemma dCh (t z:Nat) (hpow:2^(6+t)<=z):1000*(689*(6+t)+600)*L_nat z<=1000000*(∑ n∈Ioc 0 (2^(6+t)),L_nat z/n):=by
 induction t with
 | zero =>
   rw[show (2:Nat)^(6+0)=64 by decide] at hpow ⊢
   have h:=fSL 1000000 0 64 (L_nat z) fun u hu=>by rw[mIo] at hu;exact dvd_L (by omega) (by omega)
   simp only[zero_add] at h;exact lT (mR _ (by have:=fP6;omega)) h
 | succ k ih =>
   have hih:=ih (lT (pR (by decide) (by omega)) hpow)
   have hsp:Ioc 0 (2^(6+(k+1)))=Ioc 0 (2^(6+k))∪Ioc (2^(6+k)) (2^(6+(k+1))):=by
    ext x;simp only[mIo,mem_union];have hle:2^(6+k)<=2^(6+(k+1)):=pR (by decide) (by omega);have hpos:0 < 2^(6+k):=pP (by decide);omega
   rw[hsp,sum_union (disjoint_left.mpr fun _ h1 h2=>by simp only[mIo] at h1 h2;omega),mul_add 1000000]
   have hblk:689000*L_nat z<=1000000*(∑ n∈Ioc (2^(6+k)) (2^(6+(k+1))),L_nat z/n):=by
    have ha:2^(6+k)=64*2^k:=by rw[pA];rfl
    have hb:2^(6+(k+1))=(64+64)*2^k:=by rw[show 6+(k+1)=7+k by omega,pA];rfl
    have hsub:=dSb 64 64 (2^k) (L_nat z) (pP (by omega)) fun u hu=>by
     rw[mIo] at hu;exact dvd_L (mP (by omega) (pP (by omega))) (lT (mR _ hu.2) (hb ▸ hpow))
    rw[<-ha,<-hb] at hsub
    have hfs:=fSL 1000000 64 64 (L_nat z) fun u hu=>by
     rw[mIo] at hu;have:128<=z:=lT (by rw[hb];exact Nat.le_mul_of_pos_right 128 (pP (by omega))) hpow;exact dvd_L (by omega) (by omega)
    exact lT (mR _ fB6) (lT hfs (mL _ hsub))
   rw[show 1000*(689*(6+(k+1))+600)*L_nat z=1000*(689*(6+k)+600)*L_nat z+689000*L_nat z by ring]
   exact Nat.add_le_add hih hblk
private lemma dLb {z:Nat}(hz:1<=z):(689*Nat.log 2 z+600)*L_nat z<=1000*GM z:=by
 set L:=Nat.log 2 z;have hpow:2^L<=z:=Nat.pow_log_le_self 2 (by omega)
 have hsub:∑ n∈Ioc 0 (2^L),L_nat z/n<=HM z:=sSS fun n hn=>by rw[mIo] at hn;rw[mIc];omega
 have hcore:1000*(689*L+600)*L_nat z<=1000000*(∑ n∈Ioc 0 (2^L),L_nat z/n):=by
  by_cases hL:L < 6
  . have hfs:=fSL 1000000 0 (2^L) (L_nat z) fun u hu=>by rw[mIo] at hu;exact dvd_L (by omega) (by omega)
    simp only[zero_add] at hfs;exact lT (mR _ (fSm hL)) hfs
  . have hch:=dCh (L-6) z (by rwa[Nat.add_sub_of_le (Nat.le_of_not_lt hL)]);rwa[Nat.add_sub_of_le (Nat.le_of_not_lt hL)] at hch
 exact lM (calc 1000*((689*L+600)*L_nat z)=1000*(689*L+600)*L_nat z:=by ring
  _<=1000000*GM z:=lT hcore (mL _ (lT hsub (hMG z)))
  _=1000*(1000*GM z):=by ring) (by omega)
private theorem selberg_primeCount_bound {A H z:Nat}(hz:1<=z)(hA:z<=A):689*Nat.log 2 z*primeCount A (A+H)<=1000*H+689*Nat.log 2 z*z^2:=by
 have hsel:=sGM (A:=A) (H:=H) hz hA;have hdy:689*Nat.log 2 z*L_nat z<=1000*GM z:=lT (mR _ (Nat.le_add_right _ 600)) (dLb hz);exact lM (calc GM z*(689*Nat.log 2 z*primeCount A (A+H))=(689*Nat.log 2 z)*(GM z*primeCount A (A+H)):=by ring
  _<=(689*Nat.log 2 z)*(L_nat z*H+GM z*z^2):=mL _ hsel
  _=(689*Nat.log 2 z*L_nat z)*H+GM z*(689*Nat.log 2 z*z^2):=by ring
  _<=(1000*GM z)*H+GM z*(689*Nat.log 2 z*z^2):=aR (mR H hdy) _
  _=GM z*(1000*H+689*Nat.log 2 z*z^2):=by ring) (GM_pos hz)
private def SS:Nat:=10000
private def cD (a b:Nat):Nat:=(a+b-1)/b
private def sC0 (k a0:Nat):Nat:=if a0<=1 then k else (k-1)/2
private lemma p28:2829^128<=1000^128*2^193:=by decide
private lemma lM0 {a b:Nat}(hb:0 < b):a<=b*cD a b:=by
 unfold cD;have:=lMD (a+b-1) hb;rw[Nat.mul_succ] at this;omega
private lemma l2M (a b:Nat):Nat.log 2 (a*b)<=Nat.log 2 a+Nat.log 2 b+1:=by
 rcases Nat.eq_zero_or_pos (a*b) with h0 | hp;simp[h0]
 refine Nat.le_of_lt_succ (lLL (by omega) ?_)
 have h:=lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lLS (b:=2) (by decide) a) (Nat.pos_of_mul_pos_left hp))
  (mL _ (le_of_lt (lLS (b:=2) (by decide) b)))
 rw[<-pA] at h;rwa[show Nat.log 2 a+1+(Nat.log 2 b+1)=Nat.log 2 a+Nat.log 2 b+2 by omega] at h
private lemma l2P (x n:Nat):Nat.log 2 (x^n)<=n*(Nat.log 2 x+1):=by
 rcases Nat.eq_zero_or_pos n with rfl | hn;simp
 rcases Nat.eq_zero_or_pos x with rfl | hx;rw[Nat.zero_pow hn];simp
 refine le_of_lt (lLL (nG (Nat.one_le_pow n x hx)) ?_)
 rw[mC,pM];exact Nat.pow_lt_pow_left (lLS (b:=2) (by decide) x) (nG hn)
private lemma l2D (n:Nat):Nat.log 2 n<=n/256+7:=by
 induction n using Nat.strong_induction_on with
 | _ n ih =>
   by_cases h0:n=0;subst h0;simp
   by_cases h256:n < 256;have:=lLL h0 (show n < 2^8 by omega);omega
   by_cases h512:n < 512;have:=lLL h0 (show n < 2^9 by omega);omega
   rw[Nat.log_of_one_lt_of_le (by decide) (by omega)];have:=ih (n/2) (Nat.div_lt_self (by omega) (by decide));omega
private structure SlopeBox where
 lo:Nat
 hi:Nat
 q:Nat
 an:Nat
 ad:Nat
 a0:Nat
 deriving DecidableEq
private structure SlabConfig where
 cl:Nat
 ch:Nat
 lg:Nat
 e1:Nat
 e2:Nat
 eb:Nat
 cn:Nat
 cd:Nat
 rn:Nat
 rd:Nat
 bk:Nat
 am:Nat
 deriving DecidableEq
private structure EngineHyps (cn cd KL:Nat):Prop where
 selberg:∀ A H z:Nat,1<=z->z<=A->cn*Nat.log 2 z*primeCount A (A+H)<=cd*H+cn*Nat.log 2 z*z^2
 L2829:∀ t:Nat,KL<=t->1000^t*L_nat t<=2829^t
 L4:∀ t:Nat,L_nat t<=4^t
 sliceLb1:∀ Cl m k:Nat,1<=Cl->16<=k->Cl*k<=m->(27*Cl)^k<=(4*Cl*k^4)*10^k*(coprimeSlice m k 1).lcm id
 sliceLb2:∀ Cl m k:Nat,1<=Cl->16<=k->Cl*k<=m->(108*Cl)^((k-1)/2)<=(4*Cl*k^4)*10^((k-1)/2)*(coprimeSlice m k 2).lcm id
private def nmin (a b:Nat):Nat:=if Nat.ble a b then a else b
private def nmax (a b:Nat):Nat:=if Nat.ble a b then b else a
private def cdiv (a b:Nat):Nat:=Nat.div (Nat.sub (Nat.add a b) 1) b
private lemma nmin_eq (a b:Nat):nmin a b=min a b:=by
 unfold nmin;by_cases h:a<=b;rw[if_pos (bE.mpr h),min_eq_left h];rw[if_neg (by simpa[bE] using h),min_eq_right (by omega)]
private lemma nmax_eq (a b:Nat):nmax a b=max a b:=by
 unfold nmax;by_cases h:a<=b;rw[if_pos (bE.mpr h),max_eq_right h];rw[if_neg (by simpa[bE] using h),max_eq_left (by omega)]
private lemma nadd (a b:Nat):Nat.add a b=a+b:=rfl
private lemma nmul (a b:Nat):Nat.mul a b=a*b:=rfl
private lemma nsub (a b:Nat):Nat.sub a b=a-b:=rfl
private lemma ndiv (a b:Nat):Nat.div a b=a/b:=rfl
private def pairDisjoint (Cl pl ph q j i:Nat):Bool :=
 let m:=Nat.mul;let a:=Nat.add
 Nat.ble (a (m (m j ph) Cl) (m j q)) (m (m i q) Cl)||Nat.ble (a (m (m i q) Cl) (m i q)) (m (m j pl) Cl)
private def pOR (Cl Ch pl ph q j i:Nat):Nat :=
 let m:=Nat.mul;let a:=Nat.add;let s:=Nat.sub;let iq:=m i q;let jq:=m j q;let jpl:=m j pl;let jph:=m j ph;let D:=m (m q i) j;let n3:=if Nat.ble iq jpl then s iq (m (s jpl iq) Cl) else a (m (s iq jpl) Ch) iq;let n4:=if Nat.ble jph iq then s jq (m (s iq jph) Cl) else a (m (s jph iq) Ch) jq
 nmin (nmin (cdiv SS j) (cdiv SS i)) (nmin (cdiv (m SS n3) D) (cdiv (m SS n4) D))
private def pairOvScaled (Cl Ch pl ph q j i:Nat):Nat:=if pairDisjoint Cl pl ph q j i then 0 else pOR Cl Ch pl ph q j i
private def aJA (Cl pl ph q j:Nat):Nat->Nat->List (Nat × Nat)
 | _,0=>[]
 | i,n+1=>let r:=aJA Cl pl ph q j (i+1) n;if pairDisjoint Cl pl ph q j i then r else (j,i) :: r
private def aJ (Cl pl ph q j:Nat):List (Nat × Nat) :=
 let ilo:=max 1 ((j*pl*Cl)/(q*(Cl+1))+1);let ihi:=min (j-1) ((j*(ph*Cl+q)-1)/(q*Cl))
 aJA Cl pl ph q j ilo (ihi+1-ilo)
private def aD (Cl:Nat)(b:SlopeBox):Nat->Nat->Nat->List (Nat × Nat)
 | 0,lo,hi=>if Nat.ble (lo+1) hi then if Nat.ble 2 b.a0&&Nat.beq (Nat.mod lo b.a0) 0 then [] else aJ Cl b.lo b.hi b.q lo else []
 | d+1,lo,hi=>if Nat.ble hi lo then [] else let mid:=(lo+hi)/2;aD Cl b d lo mid ++ aD Cl b d mid hi
private def activePairs (Cl Ch:Nat)(b:SlopeBox):List (Nat × Nat):=aD Cl b 8 1 ((b.ad*(Ch+1)-1)/b.an+1)
private def pJA (Cl Ch pl ph q j:Nat):Nat->Nat->Nat × Nat
 | _,0=>(0,0)
 | i,Nat.succ n=>let r:=pJA Cl Ch pl ph q j (Nat.add i 1) n;if pairDisjoint Cl pl ph q j i then r else (Nat.add 1 r.1,Nat.add (pOR Cl Ch pl ph q j i) r.2)
private def pJ (Cl Ch pl ph q j:Nat):Nat × Nat :=
 let m:=Nat.mul;let a:=Nat.add;let s:=Nat.sub;let d:=Nat.div;let ilo:=nmax 1 (a (d (m (m j pl) Cl) (m q (a Cl 1))) 1);let ihi:=nmin (s j 1) (d (s (m j (a (m ph Cl) q)) 1) (m q Cl))
 pJA Cl Ch pl ph q j ilo (s (a ihi 1) ilo)
private def bD (Cl Ch:Nat)(b:SlopeBox):Nat->Nat->Nat->Nat × Nat
 | 0,lo,hi=>if Nat.ble (Nat.add lo 1) hi then if Nat.ble 2 b.a0&&Nat.beq (Nat.mod lo b.a0) 0 then (0,0) else pJ Cl Ch b.lo b.hi b.q lo else (0,0)
 | Nat.succ d,lo,hi=>if Nat.ble hi lo then (0,0) else
   let mid:=Nat.div (Nat.add lo hi) 2;let L:=bD Cl Ch b d lo mid;let R:=bD Cl Ch b d mid hi;(Nat.add L.1 R.1,Nat.add L.2 R.2)
private def bS (Cl Ch:Nat)(b:SlopeBox):Nat × Nat:=bD Cl Ch b 8 1 (Nat.add (Nat.div (Nat.sub (Nat.mul b.ad (Nat.add Ch 1)) 1) b.an) 1)
private lemma pJE (Cl Ch pl ph q j i n:Nat):pJA Cl Ch pl ph q j i n=((aJA Cl pl ph q j i n).length,((aJA Cl pl ph q j i n).map (fun ji=>pairOvScaled Cl Ch pl ph q ji.1 ji.2)).sum):=by
 induction n generalizing i with
 | zero=>rfl
 | succ n ih =>
   unfold pJA aJA;dsimp only;rw[ih (i+1)]
   cases hd:pairDisjoint Cl pl ph q j i
   . simp only[Bool.false_eq_true,↓reduceIte,List.length_cons,lMC,lSC,pairOvScaled,hd,nadd];exact Prod.ext (Nat.add_comm 1 _) rfl
   . simp only[↓reduceIte]
private lemma bDE (Cl Ch:Nat)(b:SlopeBox)(d lo hi:Nat):bD Cl Ch b d lo hi=((aD Cl b d lo hi).length,((aD Cl b d lo hi).map (fun ji=>pairOvScaled Cl Ch b.lo b.hi b.q ji.1 ji.2)).sum):=by
 induction d generalizing lo hi with
 | zero=>unfold bD aD;split_ifs;simp;simp only[pJ,aJ,nmax_eq,nmin_eq];exact pJE ..;simp
 | succ d ih=>unfold bD aD;dsimp only;split_ifs;simp;rw[ih lo _,ih _ hi,List.length_append,List.map_append,List.sum_append];rfl
private def sE (c:SlabConfig)(a0:Nat):Nat:=if Nat.ble a0 1 then c.e1 else c.e2
private def slabValid (c:SlabConfig):Bool :=
 decide (1<=c.cl/\c.cl < c.ch/\1<=c.cn/\1<=c.rd/\512*c.rd < 255*c.rn/\80<=c.bk/\c.lg<=30/\2<=c.eb/\c.eb<=24 /\
  4*c.cl < 2^30/\c.ch+1 < 2^(c.lg+1)/\6144^2*(c.ch+1)<=2^40/\c.e1 < 2^11/\c.e2 < 2^11 /\
  10^128*bA 2 11 c.e1<=(27*c.cl)^128/\10^128*bA 2 11 c.e2<=(108*c.cl)^128 /\
  512*c.rd*(c.lg+2)+256*(c.eb+8)*c.rn<=(255*c.rn-512*c.rd)*c.bk)
private def checkBox (c:SlabConfig)(b:SlopeBox):Bool :=
 let m:=Nat.mul;let a:=Nat.add;let st:=bS c.cl c.ch b;let bp:=st.1;let bs:=st.2;let D:=m (m (m (m b.a0 b.ad) SS) c.cn) c.rd;let lhs:=m (m (m (m (sE c b.a0) b.ad) SS) c.cn) c.rd;let rhs:=a (m (m (m (m (m 193 b.an) b.a0) SS) c.cn) c.rd) (m (m (m (m (m 128 c.rn) c.cd) bs) b.a0) b.ad)
 Nat.ble 1 b.q&&Nat.ble 1 b.an&&Nat.ble 1 b.ad&&(Nat.beq b.a0 1||Nat.beq b.a0 2) &&
 Nat.ble b.ad (m c.am b.an)&&Nat.ble b.ad 1048576&&Nat.ble (Nat.div (Nat.sub (m b.ad (a c.ch 1)) 1) b.an) 256 &&
 Nat.ble (m 1024 bp) (bA 2 5 (Nat.sub c.eb 2)) &&
 Nat.ble (m (m (m 1024 c.rn) c.cd) bp) (m (m c.cn c.rd) 1099511627776)&&Nat.ble (a (a rhs D) 1) lhs
private def cCO:Nat->Nat->List SlopeBox->Bool
 | _,qc,[]=>Nat.ble 1 qc
 | pc,qc,b :: r=>Nat.ble 1 b.q&&Nat.ble (b.lo*qc) (pc*b.q)&&cCO b.hi b.q r
private def cLO (P Q:Nat):List SlopeBox->Bool
 | []=>false
 | [b]=>Nat.ble 1 b.q&&Nat.ble (P*b.q) (b.hi*Q)
 | _ :: r=>cLO P Q r
private def coverTiled (P1 P2 Q:Nat)(bs:List SlopeBox):Bool:=Nat.ble 1 Q&&cCO P1 Q bs&&cLO P2 Q bs
private lemma dLM {a b x y:Nat}(ha:1<=a)(hb:1<=b)(h:a*y<=b*x):y/b<=x/a:=by
 by_contra hlt;have h1:=(iL (show 0 < a by omega)).mp (show x/a < y/b by omega)
 have h2:=Nat.mul_lt_mul_of_pos_left (by rwa[mC] at h1:x < a*(y/b)) (show 0 < b by omega);have h3:=mL a (dL y b);nlinarith
private lemma lSh {C m k c1 c2 c3:Nat}(hc2:0 < c2)(hm:C*k<=m)(h:c1*C+c2<=c3*C):c1*m+c2*k<=c3*m:=by
 have hC:0 < C:=by
  by_contra h0;obtain rfl:C=0:=(by omega);simp at h;omega
 have h13:c1<=c3:=by nlinarith
 have h2:c2<=(c3-c1)*C:=by rw[Nat.sub_mul];omega
 have h3:c2*k<=(c3-c1)*m:=lT (mR k h2) (by rw[mul_assoc];exact mL _ hm)
 have h4:(c3-c1)*m+c1*m=c3*m:=by rw[<-add_mul,sAC h13]
 omega
private theorem pairDisjoint_sound {Cl pl ph q m n k j i:Nat}(hq:1<=q)(hj:1<=j)(hi:1<=i)(hm:Cl*k<=m)(hlo:pl*m<=q*n)(hhi:q*n<=ph*m)(hd:pairDisjoint Cl pl ph q j i=true):min ((m+k)/j) ((n+k)/i)<=max (m/j) (n/i):=by
 simp only[pairDisjoint,bOT,bE,nadd,nmul] at hd
 rcases hd with h1 | h2
 . have:=lSh (mP hj hq) hm h1;have:=dLM hj hi (lM (by nlinarith:q*(j*(n+k))<=q*(i*m)) (by omega));omega
 . have:=lSh (mP hi hq) hm h2;have:=dLM hi hj (lM (by nlinarith:q*(i*(m+k))<=q*(j*n)) (by omega));omega
private lemma oS {s k d:Nat}(hd:1<=d):SS*((s+k)/d-s/d)<=cD SS d*k+SS:=by
 have hd0:0 < d:=(by omega);have h1:=dL (s+k) d;have h2:=lMD s hd0;rw[Nat.mul_succ] at h2
 have hm:d*((s+k)/d-s/d)<=k+d:=by rw[Nat.mul_sub];omega
 have hc:=lM0 (a:=SS) hd0;exact lM (by nlinarith) hd0
private lemma oL {Cl Ch m k D H a b g:Nat}(hD:0 < D)(hml:Cl*k<=m)(hmh:m<=Ch*k)(hb:D*H+a*m<=b*m+g*k+D):let num:=if Nat.ble b a then g-(a-b)*Cl else (b-a)*Ch+g
    SS*H<=cD (SS*num) D*k+SS:=by
 intro num;have hDl:D*H<=num*k+D:=by
  dsimp only[num];by_cases hc:b<=a
  . rw[if_pos (bE.mpr hc)]
    have hs1:(a-b)*m+b*m=a*m:=by rw[<-add_mul,sAC hc]
    have hst:(a-b)*Cl*k<=(a-b)*m:=by rw[mul_assoc];exact mL _ hml
    by_cases hn:g<=(a-b)*Cl;have:=mR k hn;omega
    have hs2:(g-(a-b)*Cl)*k+(a-b)*Cl*k=g*k:=by rw[<-add_mul,sAC (by omega)]
    omega
  . rw[if_neg (by simpa[bE] using hc)]
    have hs1:(b-a)*m+a*m=b*m:=by rw[<-add_mul,sAC (by omega)]
    have hst:(b-a)*m<=(b-a)*Ch*k:=by rw[mul_assoc];exact mL _ hmh
    have ha2:((b-a)*Ch+g)*k=(b-a)*Ch*k+g*k:=by ring
    omega
 have hc:=lM0 (a:=SS*num) hD;exact lM (by nlinarith) hD
private lemma cB {q d1 d2 x y k:Nat} (hd2:1<=d2) (hge:y/d2<=(x+k)/d1):(q*d2*d1)*((x+k)/d1-y/d2)+q*d1*y<=q*d2*x+q*d2*k+q*d2*d1:=by
 have h1:=mL (q*d2) (dL (x+k) d1);have h2:=mL (q*d1) (le_of_lt (by have:=lMD y (show 0 < d2 by omega);rwa[Nat.mul_succ] at this))
 have hs:(q*d2*d1)*((x+k)/d1-y/d2)+(q*d2*d1)*(y/d2)=(q*d2*d1)*((x+k)/d1):=by rw[<-mul_add,sAC hge]
 have hr1:q*d2*(d1*((x+k)/d1))=(q*d2*d1)*((x+k)/d1):=by ring
 have hr2:q*d1*(d2*(y/d2)+d2)=(q*d2*d1)*(y/d2)+q*d2*d1:=by ring
 have hr3:q*d2*(x+k)=q*d2*x+q*d2*k:=(by ring);omega
private theorem pairOvScaled_sound {Cl Ch pl ph q m n k j i:Nat}(hq:1<=q)(hj:1<=j)(hi:1<=i)(hml:Cl*k<=m)(hmh:m<=Ch*k)(hlo:pl*m<=q*n)(hhi:q*n<=ph*m):SS*(min ((m+k)/j) ((n+k)/i)-max (m/j) (n/i))<=pairOvScaled Cl Ch pl ph q j i*k+SS:=by
 unfold pairOvScaled;by_cases hd:pairDisjoint Cl pl ph q j i=true
 . rw[if_pos hd];have:=pairDisjoint_sound hq hj hi hml hlo hhi hd;rw[show min ((m+k)/j) ((n+k)/i)-max (m/j) (n/i)=0 by omega];simp
 . rw[if_neg hd];simp only[pOR,nmin_eq,nadd,nmul,nsub]
   set H:=min ((m+k)/j) ((n+k)/i)-max (m/j) (n/i)
   by_cases hH0:H=0;rw[hH0,Nat.mul_zero];exact Nat.zero_le _
   have hD:0 < q*i*j:=mP (mP (by omega) (by omega)) (by omega)
   have hb1:=lT (mL SS (show H<=(m+k)/j-m/j by omega)) (oS hj)
   have hb2:=lT (mL SS (show H<=(n+k)/i-n/i by omega)) (oS hi)
   have hc3:=cB (q:=q) (x:=m) (y:=n) (k:=k) hi (show n/i<=(m+k)/j by omega)
   have hlj:j*pl*m<=q*j*n:=by have:=mL j hlo;linarith
   have hb3:=lT (mL SS (show H<=(m+k)/j-n/i by omega)) (oL hD hml hmh (a:=j*pl) (b:=i*q) (g:=i*q) (by linarith))
   have hc4:=cB (q:=q) (x:=n) (y:=m) (k:=k) hj (show m/j<=(n+k)/i by omega)
   have hhj:q*j*n<=j*ph*m:=by have:=mL j hhi;linarith
   have hb4:=lT (mL SS (show H<=(n+k)/i-m/j by omega)) (oL hD hml hmh (a:=i*q) (b:=j*ph) (g:=j*q) (by linarith))
   have hm:∀ u v:Nat,SS*H<=u*k+SS->SS*H<=v*k+SS->SS*H<=min u v*k+SS:=fun u v hu hv=>by
    rcases le_total u v with h | h;rwa[min_eq_left h];rwa[min_eq_right h]
   exact hm _ _ (hm _ _ hb1 hb2) (hm _ _ hb3 hb4)
private lemma mAJ {Cl pl ph q j i0 n u v:Nat}:(u,v)∈aJA Cl pl ph q j i0 n<->u=j/\i0<=v/\v < i0+n/\pairDisjoint Cl pl ph q j v=false:=by
 induction n generalizing i0 with
 | zero=>simp[aJA];omega
 | succ n ih =>
   unfold aJA;dsimp only;by_cases hd:pairDisjoint Cl pl ph q j i0=true
   . rw[if_pos hd,ih];exact ⟨fun ⟨h1,h2,h3,h4⟩=>⟨h1,by omega,by omega,h4⟩,fun ⟨h1,h2,h3,h4⟩=>by have:v≠i0:=fun he=>(by subst he;rw[hd] at h4;cases h4);exact ⟨h1,by omega,by omega,h4⟩⟩
   . have hdf:=Bool.eq_false_iff.mpr hd;rw[if_neg hd,List.mem_cons,ih]
     refine ⟨fun h=>h.elim (fun he=>by cases he;exact ⟨rfl,le_rfl,by omega,hdf⟩) (fun ⟨h1,h2,h3,h4⟩=>⟨h1,by omega,by omega,h4⟩),
      fun ⟨h1,h2,h3,h4⟩=>by by_cases he:v=i0;subst he;subst h1;exact Or.inl rfl;exact Or.inr ⟨h1,by omega,by omega,h4⟩⟩
private lemma mAD {Cl:Nat}{b:SlopeBox}{d lo hi u v:Nat}(hd:hi-lo<=2^d):(u,v)∈aD Cl b d lo hi<->lo<=u/\u < hi/\(Nat.ble 2 b.a0&&Nat.beq (Nat.mod u b.a0) 0)=false/\(u,v)∈aJ Cl b.lo b.hi b.q u:=by
 induction d generalizing lo hi with
 | zero =>
   unfold aD;by_cases hlt:lo+1<=hi
   . rw[if_pos (bE.mpr hlt)];have hhi:hi=lo+1:=by simp at hd;omega
     by_cases hsk:(Nat.ble 2 b.a0&&Nat.beq (Nat.mod lo b.a0) 0)=true
     . rw[if_pos hsk];simp only[List.not_mem_nil,false_iff];rintro ⟨h1,h2,h3,_⟩;have:u=lo:=(by omega);subst this;rw[hsk] at h3;cases h3
     . have hskf:=Bool.eq_false_iff.mpr hsk;rw[if_neg hsk]
       exact ⟨fun hm=>by have hu:=(mAJ.mp hm).1;subst hu;exact ⟨le_rfl,by omega,hskf,hm⟩,fun ⟨h1,h2,_,h4⟩=>by have:u=lo:=(by omega);subst this;exact h4⟩
   . rw[if_neg (by simpa[bE] using hlt)];simp only[List.not_mem_nil,false_iff];omega
 | succ d ih =>
   unfold aD;dsimp only;by_cases hle:hi<=lo
   . rw[if_pos (bE.mpr hle)];simp only[List.not_mem_nil,false_iff];omega
   . rw[if_neg (by simpa[bE] using hle),List.mem_append];set mid:=(lo+hi)/2
     have hp:2^(d+1)=2^d+2^d:=by rw[pS];ring
     rw[ih (by omega:mid-lo<=2^d),ih (by omega:hi-mid<=2^d)]
     exact ⟨fun h=>h.elim (fun ⟨a,b,c,d⟩=>⟨by omega,by omega,c,d⟩) (fun ⟨a,b,c,d⟩=>⟨by omega,by omega,c,d⟩),
      fun ⟨a,b,c,d⟩=>if hm:u < mid then Or.inl ⟨a,hm,c,d⟩ else Or.inr ⟨by omega,b,c,d⟩⟩
private lemma mAO {Cl Ch m n k j i p:Nat} {b:SlopeBox} (hCl:1<=Cl) (hq:1<=b.q) (hAn:1<=b.an) (hAd:1<=b.ad) (hJ8:(b.ad*(Ch+1)-1)/b.an<=256) (_hk:1<=k) (hml:Cl*k<=m) (hmh:m<=Ch*k) (hlo:b.lo*m<=b.q*n) (hhi:b.q*n<=b.hi*m) (hj:1<=j) (hi:1<=i) (hij:i < j) (hmod:b.a0<=1\/¬ b.a0∣j) (hpY:(b.an*k)/b.ad < p) (hm1:m < j*p) (hm2:j*p<=m+k) (hn1:n < i*p) (hn2:i*p<=n+k):(j,i)∈activePairs Cl Ch b:=by
 have h1:m/j < p:=(iL (show 0 < j by omega)).mpr (by rw[mC];exact hm1)
 have h2:p<=(m+k)/j:=(iM (show 0 < j by omega)).mpr (by rw[mC];exact hm2)
 have h3:n/i < p:=(iL (show 0 < i by omega)).mpr (by rw[mC];exact hn1)
 have h4:p<=(n+k)/i:=(iM (show 0 < i by omega)).mpr (by rw[mC];exact hn2)
 have hnd:pairDisjoint Cl b.lo b.hi b.q j i=false:=by
  cases hd:pairDisjoint Cl b.lo b.hi b.q j i;rfl;have:=pairDisjoint_sound hq hj hi hml hlo hhi hd;omega
 have hnot:¬ (j*b.hi*Cl+j*b.q<=i*b.q*Cl\/i*b.q*Cl+i*b.q<=j*b.lo*Cl):=fun hor=>by
  have:pairDisjoint Cl b.lo b.hi b.q j i=true:=by simp only[pairDisjoint,bOT,bE,nadd,nmul];exact hor
  rw[this] at hnd;cases hnd
 have hn1':i*b.q*Cl < j*b.hi*Cl+j*b.q:=Nat.lt_of_not_ge fun h=>hnot (Or.inl h);have hn2':j*b.lo*Cl < i*b.q*Cl+i*b.q:=Nat.lt_of_not_ge fun h=>hnot (Or.inr h);have hpA:=(iL (show 0 < b.ad by omega)).mp hpY
 have hJ:j<=(b.ad*(Ch+1)-1)/b.an:=(iM (show 0 < b.an by omega)).mpr (Nat.le_sub_one_of_lt (Nat.lt_of_mul_lt_mul_right (a:=k) (by nlinarith)))
 have hilo:max 1 ((j*b.lo*Cl)/(b.q*(Cl+1))+1)<=i:=by
  have:=(iL (mP (show 0 < b.q by omega) (by omega))).mpr (show j*b.lo*Cl < i*(b.q*(Cl+1)) by linarith);omega
 have hihi:i<=min (j-1) ((j*(b.hi*Cl+b.q)-1)/(b.q*Cl)):=by
  have:=(iM (mP (show 0 < b.q by omega) (by omega))).mpr (show i*(b.q*Cl)<=j*(b.hi*Cl+b.q)-1 by
   have:j*(b.hi*Cl+b.q)=j*b.hi*Cl+j*b.q:=(by ring);have:i*(b.q*Cl)=i*b.q*Cl:=(by ring);omega);omega
 have hsk:(Nat.ble 2 b.a0&&Nat.beq (Nat.mod j b.a0) 0)=false:=by
  rcases hmod with ha1 | hndv
  . cases hb1:Nat.ble 2 b.a0;rfl;rw[bE] at hb1;omega
  . cases hb1:Nat.ble 2 b.a0;rfl;cases hb2:Nat.beq (Nat.mod j b.a0) 0;rfl;rw[Nat.beq_eq] at hb2;exact False.elim (hndv (Nat.dvd_of_mod_eq_zero hb2))
 exact (mAD (by omega:(b.ad*(Ch+1)-1)/b.an+1-1<=2^8)).mpr ⟨hj,by omega,hsk,mAJ.mpr ⟨rfl,hilo,by omega,hnd⟩⟩
private lemma sSb (m k a0:Nat):coprimeSlice m k a0⊆Ioc m (m+k):=by unfold coprimeSlice;split_ifs;exact Subset.rfl;exact fSb _ _
private lemma sPo {m k a0 x:Nat}(hx:x∈coprimeSlice m k a0):0 < x:=iPo (sSb m k a0 hx)
private lemma sLD {Cl Ch m n k:Nat} {b:SlopeBox} (hCl:1<=Cl) (hq:1<=b.q) (hAn:1<=b.an) (hAd:1<=b.ad) (hJ8:(b.ad*(Ch+1)-1)/b.an<=256) (hk:1<=k) (hsep:n+k<=m) (hml:Cl*k<=m) (hmh:m<=Ch*k) (hlo:b.lo*m<=b.q*n) (hhi:b.q*n<=b.hi*m) (heq:lInt m k=lInt n k):let Y:=(b.an*k)/b.ad;let s:=Nat.sqrt (m+k)
    let P:=(activePairs Cl Ch b).toFinset.biUnion fun ji=>primesIn (max Y (max (m/ji.1) (n/ji.2))) (min ((m+k)/ji.1) ((n+k)/ji.2))
    (coprimeSlice m k b.a0).lcm id∣L_nat Y*(L_nat s)^3*(∏ p∈P,p):=by
 intro Y s P;set S:=coprimeSlice m k b.a0;have hSp:∀ x∈S,0 < x:=fun _ hx=>sPo hx;have hPp:0 < ∏ p∈P,p:=Finset.prod_pos fun _ hp=>by obtain ⟨_,_,h'⟩:=mem_biUnion.mp hp;exact (mFl.mp h').2.pos
 refine dOF (lPo hSp) (mP (mP (lP0 Y) (pP (lP0 s))) hPp) fun p hp=>?_
 rw[fM (mP (lP0 Y) (pP (lP0 s))) hPp,fM (lP0 Y) (pP (lP0 s)),fPw,fL hp,fL hp]
 set e:=(S.lcm id).factorization p;by_cases he0:e=0;omega;have hfS:e=S.sup (fun x=>x.factorization p):=Finset.factorization_lcm (fun _ hx=>nG (hSp _ hx)) p;have hSne:S.Nonempty:=by by_contra h;rw[nNE.mp h] at hfS;simp at hfS;omega
 obtain ⟨x,hxS,hxeq⟩:=exists_mem_eq_sup S hSne (fun a=>a.factorization p);have hxI:=sSb m k b.a0 hxS;have hx':=mIo.mp hxI;have hpe:p^e∣x:=(hp.pow_dvd_iff_le_factorization (nG (hSp x hxS))).mpr (by omega)
 have hpl:p^e<=m+k:=lT (dD (hSp x hxS) hpe) hx'.2
 by_cases he2:2<=e
 . have hps:p<=s:=Nat.le_sqrt.mpr (by rw[<-sq];exact lT (pR hp.pos he2) hpl)
   have h1:1<=Nat.log p s:=lLP hp.one_lt (by simpa using hps)
   have hs:=lLS hp.one_lt s;have hmk:m+k < p^(2*Nat.log p s+2):=lt_of_lt_of_le (Nat.lt_succ_sqrt (m+k)) (lT (mM hs hs) (by rw[<-pA];exact pR hp.pos (by omega)))
   have:=(Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hpl hmk);omega
 . have he1:e=1:=by omega
   by_cases hpY:p<=Y;have:=lLP hp.one_lt (show p^1<=Y by simpa using hpY);omega
   obtain ⟨j,rfl⟩:p∣x:=by simpa[he1] using hpe
   have hm1:m < j*p:=by rw[mC];exact hx'.1
   have hm2:j*p<=m+k:=by rw[mC];exact hx'.2
   have hj1:1<=j:=by by_contra h;obtain rfl:j=0:=(by omega);simp at hm1
   have hmod:b.a0<=1\/¬ b.a0∣j:=by
    dsimp only[S,coprimeSlice] at hxS;split_ifs at hxS with ha1;exact Or.inl ha1;exact Or.inr fun hd=>(mFl.mp hxS).2 (dvd_mul_of_dvd_right hd p)
   obtain ⟨y,hyI,⟨i,rfl⟩⟩:=(pDL hp).mp (heq ▸ (pDL hp).mpr ⟨p*j,hxI,dvd_mul_right p j⟩);have hy':=mIo.mp hyI;have hn1:n < i*p:=by rw[mC];exact hy'.1
   have hn2:i*p<=n+k:=by rw[mC];exact hy'.2
   have hi1:1<=i:=by by_contra h;obtain rfl:i=0:=(by omega);simp at hn1
   have hmem:=mAO hCl hq hAn hAd hJ8 hk hml hmh hlo hhi hj1 hi1 (Nat.lt_of_mul_lt_mul_right (show i*p < j*p by omega)) hmod (by omega) hm1 hm2 hn1 hn2
   have hpin:p∈P:=mem_biUnion.mpr ⟨(j,i),List.mem_toFinset.mpr hmem,by
    simp only[primesIn,mFl,mIo];exact ⟨⟨max_lt (by omega) (max_lt ((iL (by omega)).mpr (by rw[mC];exact hm1)) ((iL (by omega)).mpr (by rw[mC];exact hn1))),
     le_min ((iM (by omega)).mpr (by rw[mC];exact hm2)) ((iM (by omega)).mpr (by rw[mC];exact hn2))⟩,hp⟩⟩
   have hfp:1<=(∏ q∈P,q).factorization p:=(hp.pow_dvd_iff_le_factorization (nG hPp)).mp (by simpa using dvd_prod_of_mem id hpin)
   omega
private lemma sTL {α:Type*}[DecidableEq α] (L:List α)(f:α->Nat):∑ x∈L.toFinset,f x<=(L.map f).sum:=by
 induction L with
 | nil=>simp
 | cons a t ih=>simp only[List.toFinset_cons,lMC,lSC];by_cases ha:a∈t.toFinset;rw[insert_eq_of_mem ha];omega;rw[sum_insert ha];omega
private lemma pCn {A B C D E t:Nat}(hB:0 < B)(h1:A^t<=D*B^t*C)(hE:B^128*2^E<=A^128):2^(E*t)<=D^128*C^128:=by
 refine lM ?_ (pP (pP hB (n:=t)) (n:=128))
 calc (B^t)^128*2^(E*t)=(B^128*2^E)^t:=by rw[mPw,<-pM,<-pM,<-pM,mC t 128]
  _<=(A^128)^t:=pL hE t
  _=(A^t)^128:=by rw[<-pM,mC 128 t,pM]
  _<=(D*B^t*C)^128:=pL h1 128
  _=(B^t)^128*(D^128*C^128):=by simp only[mPw];ring
private lemma lPw {cn cd KL Cl m k a0:Nat} {c:SlabConfig} (hCl:1<=Cl) (hk:16<=k) (hm:Cl*k<=m) (ha0:a0=1\/a0=2) (hE1:10^128*2^c.e1<=(27*Cl)^128) (hE2:10^128*2^c.e2<=(108*Cl)^128) (hyps:EngineHyps cn cd KL):2^(sE c a0*sC0 k a0)<=(4*Cl*k^4)^128*((coprimeSlice m k a0).lcm id)^128:=by
 rcases ha0 with rfl | rfl
 . simp only[sE,sC0,show Nat.ble 1 1=true by decide,show (1<=1)=True by decide,↓reduceIte]
   exact pCn (by decide:0 < 10) (hyps.sliceLb1 Cl m k hCl hk hm) hE1
 . simp only[sE,sC0,show Nat.ble 2 1=false by decide,show (2<=1)=False by decide,Bool.false_eq_true,↓reduceIte]
   exact pCn (by decide:0 < 10) (hyps.sliceLb2 Cl m k hCl hk hm) hE2
private theorem box_elim_of_cert {KL m n k:Nat}(c:SlabConfig)(b:SlopeBox)(hslab:slabValid c=true)(hcert:checkBox c b=true)(hk_log:c.bk<=Nat.log 2 k)(hk_L:c.am*KL<=k)(hsep:n+k<=m)(hml:c.cl*k<=m)(hmh:m < c.ch*k)(hlo:b.lo*m<=b.q*n)(hhi:b.q*n<=b.hi*m)(hyps:EngineHyps c.cn c.cd KL):lInt m k≠lInt n k:=by
 intro heq;unfold slabValid at hslab;rw[dET] at hslab
 rcases hslab with ⟨hCl,_,hcn,hrd,hRgt,hBk,hlg30,heb2,heb24,hCl30,hChLg,hCh40,he1_11,he2_11,he1p,he2p,hRBk⟩
 rw[bPE 2 11 c.e1 he1_11] at he1p;rw[bPE 2 11 c.e2 he2_11] at he2p
 unfold checkBox at hcert;rw[show bS c.cl c.ch b=_ from bDE c.cl c.ch b 8 1 _] at hcert;simp only[bAT,bOT,bE,Nat.beq_eq,nadd,nmul,nsub,ndiv] at hcert
 rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hq,hAn⟩,hAd⟩,ha0⟩,hAr⟩,hAd20⟩,hJ8⟩,hbp_eb⟩,hbp40⟩,hmg⟩
 rw[bPE 2 5 (c.eb-2) (by omega)] at hbp_eb
 change b.ad<=2^20 at hAd20;change 1024*c.rn*c.cd*_<=c.cn*c.rd*2^40 at hbp40;set ap:=activePairs c.cl c.ch b;set bp:=ap.length;set bs:=(ap.map (fun ji=>pairOvScaled c.cl c.ch b.lo b.hi b.q ji.1 ji.2)).sum;set E:=sE c b.a0;set Lk:=Nat.log 2 k;have hLk80:80<=Lk:=lT hBk hk_log;have hkp:2^Lk<=k:=Nat.pow_log_le_self 2 (fun h0=>by subst h0;simp[Lk] at hLk80)
 have hk40:2^40<=k:=lT (pR (by decide) (by omega)) hkp
 have hk16:16<=k:=lT (by decide:16<=2^40) hk40;have hmh':=le_of_lt hmh
 have hlogLk:=l2D Lk;set ez:=(Lk-Nat.log 2 Lk-c.eb)/2;set z:=2^ez;have hez_lb:255*Lk<=512*ez+256*(c.eb+8):=by omega
 have hez20:20<=ez:=by omega
 set Y:=(b.an*k)/b.ad;set s:=Nat.sqrt (m+k);set Lp:=Nat.log 2 ((c.ch+1)*k)+1;set P:=ap.toFinset.biUnion fun ji=>primesIn (max Y (max (m/ji.1) (n/ji.2))) (min ((m+k)/ji.1) ((n+k)/ji.2));have hClg:Nat.log 2 (c.ch+1)<=c.lg:=Nat.le_of_lt_succ (lLL (by omega) hChLg)
 have hLp:Lp<=Lk+c.lg+2:=by have:=l2M (c.ch+1) k;omega
 have hzlg:Nat.log 2 z=ez:=Nat.log_pow (by decide) ez;have hz1:1<=z:=Nat.one_le_pow ez 2 (by decide)
 have hz2k:2^(c.eb-2)*(z^2*Lp)<=k:=by
  have hLp2:Lp<=2^(Nat.log 2 Lk+2):=by have:=lLS (b:=2) (by decide) Lk;rw[pS];omega
  calc 2^(c.eb-2)*(z^2*Lp)<=2^(c.eb-2)*(2^(2*ez)*2^(Nat.log 2 Lk+2)):=by
        rw[show z^2=2^(2*ez) by rw[sq,<-pA];congr 1;omega];exact mL _ (mL _ hLp2)
   _=2^(2*ez+Nat.log 2 Lk+c.eb):=by rw[<-pA,<-pA];congr 1;omega
   _<=k:=lT (pR (by decide) (by omega)) hkp
 have hzY:z<=Y:=(iM (by omega)).mpr (by
  have hzsq:z*z<=k:=by rw[<-sq];calc z^2=1*(z^2*1):=by ring
   _<=2^(c.eb-2)*(z^2*Lp):=mM (Nat.one_le_pow _ 2 (by decide)) (mL _ (by omega))
   _<=k:=hz2k
  exact lT (mL z (lT hAd20 (pR (by decide) hez20))) (lT hzsq (Nat.le_mul_of_pos_left k hAn)))
 have hKLY:KL<=Y:=(iM (by omega)).mpr (calc KL*b.ad<=KL*(c.am*b.an):=mL KL hAr
  _=b.an*(c.am*KL):=by ring
  _<=b.an*k:=mL b.an hk_L)
 have hRr:c.rd*Lp<=c.rn*ez:=by
  have h1:=mL (255*c.rn-512*c.rd) hk_log;have h2:(255*c.rn-512*c.rd)*Lk+512*c.rd*Lk=255*c.rn*Lk:=by rw[<-add_mul,sAC (by omega)]
  have h3:=mL c.rn hez_lb;have h4:=mL (512*c.rd) hLp;refine lM ?_ (by decide:0 < 512);linarith
 have hE11:E<=2^11:=by
  rcases ha0 with h | h <;> simp only[E,h,sE,show Nat.ble 1 1=true by decide,show Nat.ble 2 1=false by decide,Bool.false_eq_true,↓reduceIte] <;> omega
 have hLS:(coprimeSlice m k b.a0).lcm id<=L_nat Y*(L_nat s)^3*(∏ p∈P,p) :=
  dD (mP (mP (lP0 Y) (pP (lP0 s))) (Finset.prod_pos fun _ hp=>by obtain ⟨_,_,h'⟩:=mem_biUnion.mp hp;exact (mFl.mp h').2.pos))
   (sLD hCl hq hAn hAd hJ8 (by omega) hsep hml hmh' hlo hhi heq)
 have hLY:(L_nat Y)^128<=2^(193*Y):=lM (calc
  (1000^Y)^128*(L_nat Y)^128=(1000^Y*L_nat Y)^128:=(mPw _ _ 128).symm
  _<=(2829^128)^Y:=by rw[<-pM,mC 128 Y,pM];exact pL (hyps.L2829 Y hKLY) 128
  _<=(1000^128*2^193)^Y:=pL p28 Y
  _=_:=by rw[mPw,<-pM,<-pM,<-pM,mC 128 Y]) (pP (pP (by decide:0 < 1000) (n:=Y)) (n:=128))
 have hLs:((L_nat s)^3)^128<=2^(768*s):=lT (pL (pL (hyps.L4 s) 3) 128) (by
  have h4:(4:Nat)^s=2^(2*s):=by rw[show (4:Nat)=2^2 by decide,<-pM]
  rw[h4,<-pM,<-pM];exact pR (by decide) (by omega))
 have hPp:(∏ p∈P,p)^128<=2^(128*(P.card*Lp)):=by
  have hpr:∏ p∈P,p<=((c.ch+1)*k)^P.card:=by
   rw[<-prod_const];refine pLP fun _ hp=>?_
   obtain ⟨ji,_,h'⟩:=mem_biUnion.mp hp;have:=lT (mIo.mp (mFl.mp h').1).2 (min_le_left _ _);have:=dLS (m+k) ji.1;have:(c.ch+1)*k=c.ch*k+k:=(by ring);omega
  have h2p:((c.ch+1)*k)^P.card<=2^(P.card*Lp):=by rw[mC P.card Lp,pM];exact pL (le_of_lt (lLS (b:=2) (by decide) _)) _
  rw[mC 128,pM];exact pL (lT hpr h2p) 128
 set pb:=Nat.log 2 (4*c.cl*k^4)+1;have hExp:E*sC0 k b.a0<=128*pb+193*Y+768*s+128*(P.card*Lp):=by
  apply (Nat.pow_le_pow_iff_right (by decide:1 < 2)).mp
  have hpp:(4*c.cl*k^4)^128<=2^(128*pb):=by rw[mC 128 pb,pM];exact pL (le_of_lt (lLS (b:=2) (by decide) _)) 128
  calc 2^(E*sC0 k b.a0)<=(4*c.cl*k^4)^128*((coprimeSlice m k b.a0).lcm id)^128:=lPw hCl hk16 hml ha0 he1p he2p hyps
   _<=2^(128*pb)*(2^(193*Y)*2^(768*s)*2^(128*(P.card*Lp))):=mM hpp (lT (pL hLS 128) (by simp only[mPw];exact mM (mM hLY hLs) hPp))
   _=_:=by simp only[<-pA];congr 1;omega
 have hPs:SS*c.cn*ez*P.card<=c.cd*(bs*k+SS*bp)+SS*c.cn*ez*bp*z^2:=by
  have ht:∀ ji∈ap.toFinset,SS*c.cn*ez*primeCount (max Y (max (m/ji.1) (n/ji.2))) (min ((m+k)/ji.1) ((n+k)/ji.2)) <=
      c.cd*(pairOvScaled c.cl c.ch b.lo b.hi b.q ji.1 ji.2*k+SS)+SS*c.cn*ez*z^2:=fun ji hji=>by
   have hpji:1<=ji.1/\1<=ji.2:=by
    rcases ji with ⟨j,i⟩;obtain ⟨hj1,_,_,hfj⟩:=(mAD (by omega:(b.ad*(c.ch+1)-1)/b.an+1-1<=2^8)).mp (List.mem_toFinset.mp hji)
    obtain ⟨_,hi1,_,_⟩:=mAJ.mp hfj;exact ⟨hj1,lT (le_max_left _ _) hi1⟩
   set Aj:=max Y (max (m/ji.1) (n/ji.2));set Bj:=min ((m+k)/ji.1) ((n+k)/ji.2);have hsel:=hyps.selberg Aj (Bj-Aj) z hz1 (lT hzY (le_max_left _ _));rw[hzlg] at hsel;have hpc:primeCount Aj Bj<=primeCount Aj (Aj+(Bj-Aj)):=cLC fun _ hp=>by simp only[mFl,mIo] at hp ⊢;exact ⟨⟨hp.1.1,by omega⟩,hp.2⟩
   have hH:=lT (mL SS (show Bj-Aj<=min ((m+k)/ji.1) ((n+k)/ji.2)-max (m/ji.1) (n/ji.2) by dsimp only[Aj,Bj];omega))
    (pairOvScaled_sound (Cl:=c.cl) (Ch:=c.ch) hq hpji.1 hpji.2 hml hmh' hlo hhi)
   have hm1:=mL SS (lT (mL (c.cn*ez) hpc) hsel);have hHc:=mL c.cd hH;linarith
  have hs1:=sSL ht;rw[<-mSm,sAD,<-mSm,sAD,<-sMl,sCn,sCn,sEM,sEM] at hs1;have hc:=List.toFinset_card_le ap;have hsm:=sTL ap (fun ji=>pairOvScaled c.cl c.ch b.lo b.hi b.q ji.1 ji.2);have hbi:=mL (SS*c.cn*ez) (card_biUnion_le (s:=ap.toFinset) (t:=fun ji=>primesIn (max Y (max (m/ji.1) (n/ji.2))) (min ((m+k)/ji.1) ((n+k)/ji.2))));have h1:=mL c.cd (mR k hsm);have h2:=mL (c.cd*SS) hc;have h3:=mR (SS*c.cn*ez*z^2) hc;dsimp only[P,bp,bs,primeCount,primesIn] at hs1 hbi h1 h2 h3 ⊢;linarith
 have hPez:SS*c.cn*c.rd*(P.card*Lp)<=c.rn*c.cd*bs*k+c.rn*c.cd*SS*bp+c.rd*SS*c.cn*bp*z^2*Lp :=
  lM (by have h1:=mL (c.rd*Lp) hPs;have h2:=mR (c.cd*(bs*k+SS*bp)) hRr;linarith) (show 0 < ez by omega)
 have he1:8*E<=k:=lT (show 8*E<=2^40 by omega) hk40
 have he2:1024*pb<=k:=by
  have:=lLL (by omega) hCl30;have:=l2P k 4;have:=l2M (4*c.cl) (k^4)
  have hLklt:=lLS (b:=2) (by decide) Lk
  have h2:1024*pb<=2^(Nat.log 2 Lk+14):=by rw[show Nat.log 2 Lk+14=(Nat.log 2 Lk+1)+13 by omega,pA,show (2:Nat)^13=8192 by decide];omega
  exact lT h2 (lT (pR (by decide) (by omega)) hkp)
 have he3:6144*s<=k:=le_of_pow_le (k:=2) (by decide) (by
  have hmk:m+k<=(c.ch+1)*k:=by calc m+k<=c.ch*k+k:=aR hmh' k
   _=(c.ch+1)*k:=by ring
  calc (6144*s)^2=6144^2*(s*s):=by ring
   _<=6144^2*((c.ch+1)*k):=mL _ (lT (Nat.sqrt_le (m+k)) hmk)
   _=(6144^2*(c.ch+1))*k:=by ring
   _<=k^2:=by rw[sq k];exact mR k (lT hCh40 hk40))
 have he4:1024*c.rn*c.cd*bp<=c.cn*c.rd*k:=lT hbp40 (mL _ hk40);have he5:1024*bp*z^2*Lp<=k:=lT (by rw[show 1024*bp*z^2*Lp=(1024*bp)*(z^2*Lp) by ring];exact mR _ hbp_eb) hz2k
 set D:=b.a0*b.ad*SS*c.cn*c.rd;set U:=193*b.an*b.a0*SS*c.cn*c.rd;set V:=128*c.rn*c.cd*bs*b.a0*b.ad;set W:=E*b.ad*SS*c.cn*c.rd;have hka0:k<=b.a0*sC0 k b.a0+b.a0:=by
  rcases ha0 with h | h <;> simp only[h,sC0,show (1<=1)=True by decide,show (2<=1)=False by decide,↓reduceIte] <;> omega
 have hfin:8*(W*k)<=8*((U+V+D)*k):=by
  have hA:W*k<=D*(E*sC0 k b.a0)+D*E:=by
   rw[show D*(E*sC0 k b.a0)+D*E=W*(b.a0*sC0 k b.a0+b.a0) by dsimp only[D,W];ring];exact mL W hka0
  have hB:D*(E*sC0 k b.a0)<=D*(128*pb)+D*(193*Y)+D*(768*s)+D*(128*(P.card*Lp)):=by have:=mL D hExp;linarith
  have hC:D*(193*Y)<=U*k:=by
   have hm:193*b.a0*SS*c.cn*c.rd*(b.ad*Y)<=193*b.a0*SS*c.cn*c.rd*(b.an*k):=mL _ (dL (b.an*k) b.ad);have:D*(193*Y)=193*b.a0*SS*c.cn*c.rd*(b.ad*Y):=by dsimp only[D];ring
   have:193*b.a0*SS*c.cn*c.rd*(b.an*k)=U*k:=(by dsimp only[U];ring);omega
  have hP:8*(D*(128*(P.card*Lp)))<=8*(V*k)+D*k+D*k:=by
   have hm:=mL (1024*b.a0*b.ad) hPez;have h4:=mL (b.a0*b.ad*SS) he4;have h5:=mL D he5;have:8*(D*(128*(P.card*Lp)))=1024*b.a0*b.ad*(SS*c.cn*c.rd*(P.card*Lp)):=by dsimp only[D];ring
   have:1024*b.a0*b.ad*(c.rn*c.cd*bs*k+c.rn*c.cd*SS*bp+c.rd*SS*c.cn*bp*z^2*Lp) =
     8*(V*k)+b.a0*b.ad*SS*(1024*c.rn*c.cd*bp)+D*(1024*bp*z^2*Lp):=by dsimp only[D,V];ring
   have:b.a0*b.ad*SS*(c.cn*c.rd*k)=D*k:=(by dsimp only[D];ring);omega
  have h1:=mL D he1;have h2:=mL D he2;have h3:=mL D he3;have:8*((U+V+D)*k)=8*(U*k)+8*(V*k)+8*(D*k):=by ring
  have:8*(D*E)=D*(8*E):=by ring
  have:8*(D*(128*pb))=D*(1024*pb):=by ring
  have:8*(D*(768*s))=D*(6144*s):=(by ring);omega
 have hle:=rM (lM hfin (by decide:0 < 8)) (by omega);change U+V+D+1<=W at hmg;omega
private lemma lCA {P2 Q KL m n k:Nat} (c:SlabConfig) (bs:List SlopeBox) (pc qc:Nat) (hQ:1<=Q) (hqc:1<=qc) (hcur:pc*m<=qc*n) (hmax:Q*n<=P2*m) (hslab:slabValid c=true) (hch:cCO pc qc bs=true) (hlast:cLO P2 Q bs=true) (hall:bs.all (checkBox c)=true) (hk_log:c.bk<=Nat.log 2 k) (hk_L:c.am*KL<=k) (hsep:n+k<=m) (hml:c.cl*k<=m) (hmh:m < c.ch*k) (hyps:EngineHyps c.cn c.cd KL):lInt m k≠lInt n k:=by
 induction bs generalizing pc qc with
 | nil=>simp[cLO] at hlast
 | cons b rest ih =>
   simp only[cCO,bAT,bE] at hch;simp only[List.all_cons,bAT] at hall;have hlo:b.lo*m<=b.q*n:=lM (calc qc*(b.lo*m)=(b.lo*qc)*m:=by ring
    _<=(pc*b.q)*m:=mR m hch.1.2
    _=b.q*(pc*m):=by ring
    _<=b.q*(qc*n):=mL b.q hcur
    _=qc*(b.q*n):=by ring) (by omega)
   cases rest with
   | nil =>
     simp only[cLO,bAT,bE] at hlast;have hhi:b.q*n<=b.hi*m:=lM (calc Q*(b.q*n)=b.q*(Q*n):=by ring
      _<=b.q*(P2*m):=mL b.q hmax
      _=(P2*b.q)*m:=by ring
      _<=(b.hi*Q)*m:=mR m hlast.2
      _=Q*(b.hi*m):=by ring) (by omega)
     exact box_elim_of_cert c b hslab hall.1 hk_log hk_L hsep hml hmh hlo hhi hyps
   | cons _ _ =>
     by_cases hhi:b.q*n<=b.hi*m
     . exact box_elim_of_cert c b hslab hall.1 hk_log hk_L hsep hml hmh hlo hhi hyps
     . exact ih b.hi b.q hch.1.1 (by omega) hch.2 hlast hall.2
private theorem list_cover_elim {P1 P2 Q KL m n k:Nat} (c:SlabConfig) (bs:List SlopeBox) (hslab:slabValid c=true) (htiled:coverTiled P1 P2 Q bs=true) (hall:bs.all (checkBox c)=true) (hk_log:c.bk<=Nat.log 2 k) (hk_L:c.am*KL<=k) (hsep:n+k<=m) (hml:c.cl*k<=m) (hmh:m < c.ch*k) (hmin:P1*m<=Q*n) (hmax:Q*n<=P2*m) (hyps:EngineHyps c.cn c.cd KL):lInt m k≠lInt n k:=by
 simp only[coverTiled,bAT,bE] at htiled;exact lCA c bs P1 Q htiled.1.1 htiled.1.1 hmin hmax hslab htiled.1.2 htiled.2 hall hk_log hk_L hsep hml hmh hyps
private abbrev P (a b d e:Nat):SlopeBox:=⟨a,b,2000,d,e,1⟩
private abbrev A (a b c d e:Nat):SlopeBox:=⟨a,b,c,d,e,1⟩
private abbrev B (a b c d e:Nat):SlopeBox:=⟨a,b,c,d,e,2⟩
private abbrev Q (a b:Nat):SlopeBox:=⟨a,b,2000,7,2,1⟩
private abbrev R (a b:Nat):SlopeBox:=⟨a,b,2000,3,1,1⟩
private abbrev C (a b:Nat):SlopeBox:=⟨a,b,2000,12,5,1⟩
private abbrev D (a b:Nat):SlopeBox:=⟨a,b,2000,14,5,1⟩
private abbrev E (a b:Nat):SlopeBox:=⟨a,b,2000,9,5,1⟩
private abbrev F (a b:Nat):SlopeBox:=⟨a,b,2000,8,5,1⟩
private abbrev G (a b:Nat):SlopeBox:=⟨a,b,2000,2,1,1⟩
private abbrev S (a b c d e f r:Nat):SlabConfig:=⟨a,b,c,d,e,f,689,1000,r,100,512,4⟩
private abbrev H (a b:Nat):SlopeBox:=⟨a,b,1000,12,5,1⟩
private abbrev I (a b:Nat):SlopeBox:=⟨a,b,1000,14,5,1⟩
private abbrev J (a b:Nat):SlopeBox:=⟨a,b,1000,9,5,1⟩
private abbrev K (a b:Nat):SlopeBox:=⟨a,b,1000,3,1,1⟩
private abbrev M (a b:Nat):SlopeBox:=⟨a,b,1000,7,2,1⟩
private abbrev U (a b:Nat):SlopeBox:=⟨a,b,2000,13,5,1⟩
private abbrev V (a b:Nat):SlopeBox:=⟨a,b,2000,16,5,1⟩
private abbrev W (a b:Nat):SlopeBox:=⟨a,b,2000,11,5,1⟩
private def okS (c:SlabConfig)(p1 p2 q:Nat)(bs:List SlopeBox):Bool :=
 slabValid c&&coverTiled p1 p2 q bs&&bs.all (checkBox c) &&
 decide (p1*(2829*c.cl)<=q*(1000*c.cl-1829)/\q*(c.ch-1)<=p2*c.ch/\2<=c.cl/\c.bk=512/\c.am=4/\c.cn=689/\c.cd=1000)
private abbrev g0:=S 7 8 3 542 798 16 213
private def b0:=[A 261 280 1000 8 5,G 560 717,B 717 926 2000 13 10,B 926 1145 2000 13 10,G 1145 1264,F 1264 1319,F 1319 1351,F 1351 1384,B 1384 1459 2000 13 10,C 1459 1750]
private lemma sl0:okS g0 522 1750 2000 b0=true:=by decide
private abbrev g1:=S 8 9 3 567 823 16 213
private def b1:=[G 545 758,B 379 557 1000 2 1,G 1114 1291,G 1291 1341,P 1341 1363 13 10,P 1363 1396 13 10,G 1396 1435,G 1435 1778]
private lemma sl1:okS g1 545 1778 2000 b1=true:=by decide
private abbrev g2:=S 9 10 3 589 845 16 213
private def b2:=[F 563 778,B 389 517 1000 8 5,B 517 576 1000 1 1,F 1152 1281,F 1281 1362,F 1362 1435,F 1435 1554,H 777 900]
private lemma sl2:okS g2 563 1800 2000 b2=true:=by decide
private abbrev g3:=S 10 11 3 608 864 16 213
private def b3:=[C 577 804,B 402 469 1000 1 1,B 469 547 1000 8 5,H 547 630,A 252 275 400 2 1,G 1375 1463,C 1463 1819]
private lemma sl3:okS g3 577 1819 2000 b3=true:=by decide
private abbrev g4:=S 11 13 3 626 882 16 213
private def b4:=[G 589 655,F 655 678,A 339 356 1000 8 5,G 712 845,B 169 210 400 2 1,B 1050 1157 2000 13 10,G 1157 1249,F 1249 1304,G 1304 1369,G 1369 1439,G 1439 1566,C 1566 1847]
private lemma sl4:okS g4 589 1847 2000 b4=true:=by decide
private abbrev g5:=S 13 16 4 657 913 16 214
private def b5:=[G 607 654,A 327 337 1000 8 5,A 337 346 1000 8 5,F 692 753,G 753 862,B 862 1017 2000 8 5,B 1017 1099 2000 8 5,G 1099 1222,F 1222 1261,F 1261 1284,A 321 334 500 2 1,G 1336 1365,F 1365 1408,B 1408 1471 2000 8 5,B 1471 1550 2000 8 5,A 775 816 1000 2 1,C 1632 1875]
private lemma sl5:okS g5 607 1875 2000 b5=true:=by decide
private abbrev g6:=S 16 20 4 695 951 19 215
private def b6:=[J 313 338,P 676 705 3 2,W 705 877,B 877 992 2000 3 2,B 496 545 1000 3 2,W 1090 1221,E 1221 1267,E 1267 1304,E 1304 1345,E 1345 1386,E 1386 1447,E 1447 1519,E 1519 1583,E 1583 1673,U 1673 1900]
private lemma sl6:okS g6 626 1900 2000 b6=true:=by decide
private abbrev g7:=S 20 26 4 736 992 19 215
private def b7:=[J 321 338,J 338 357,A 357 401 1000 11 5,E 802 903,B 903 1019 2000 9 5,B 1019 1083 2000 3 2,W 1083 1173,E 1173 1246,J 623 643,E 1286 1321,E 1321 1352,E 1352 1403,B 1403 1481 2000 9 5,E 1481 1538,E 1538 1601,E 1601 1667,E 1667 1750,A 875 962 1000 16 5]
private lemma sl7:okS g7 642 1924 2000 b7=true:=by decide
private abbrev g8:=S 26 35 5 785 1041 19 215
private def b8:=[E 657 677,W 677 724,U 724 787,U 787 846,A 423 465 1000 13 5,B 186 203 400 11 5,B 1015 1071 2000 3 2,U 1071 1153,U 1153 1212,A 606 635 1000 13 5,E 1270 1299,E 1299 1328,J 664 675,E 1350 1389,U 1389 1461,W 1461 1510,J 755 778,A 778 811 1000 13 5,J 811 840,U 1680 1751,U 1751 1943]
private lemma sl8:okS g8 657 1943 2000 b8=true:=by decide
private abbrev g9:=S 35 49 5 839 1095 19 215
private def b9:=[A 67 69 200 2 1,D 690 759,C 759 809,G 809 858,I 429 472,B 472 507 1000 2 1,B 507 528 1000 8 5,A 132 141 250 14 5,C 1128 1173,C 1173 1224,A 306 321 500 12 5,A 321 327 500 2 1,A 654 665 1000 2 1,A 665 673 1000 2 1,G 1346 1379,D 1379 1449,B 1449 1487 2000 8 5,C 1487 1528,A 191 197 250 12 5,C 1576 1625,A 65 67 80 12 5,C 1675 1728,C 1728 1789,D 1789 1864,A 233 245 250 4 1]
private lemma sl9:okS g9 670 1960 2000 b9=true:=by decide
private abbrev g10:=S 49 72 6 902 1158 19 216
private def b10:=[H 340 371,H 371 387,H 387 408,A 51 54 125 14 5,A 216 227 500 14 5,I 454 481,B 481 506 1000 2 1,B 1012 1043 2000 8 5,D 1043 1097,C 1097 1141,C 1141 1175,C 1175 1213,C 1213 1253,C 1253 1298,G 1298 1315,G 1315 1327,G 1327 1338,G 1338 1355,C 1355 1401,C 1401 1443,C 1443 1478,B 739 755 1000 8 5,H 755 772,C 1544 1583,C 1583 1621,C 1621 1658,H 829 848,C 1696 1739,C 1739 1781,C 1781 1826,C 1826 1881,P 1881 1973 4 1]
private lemma sl10:okS g10 680 1973 2000 b10=true:=by decide
private abbrev g11:=S 72 106 6 973 1229 19 216
private def b11:=[D 689 729,D 729 768,I 384 399,C 798 827,D 827 863,D 863 898,I 449 470,A 235 244 500 12 5,B 976 1015 2000 12 5,V 1015 1076,D 1076 1115,D 1115 1149,D 1149 1181,C 1181 1212,A 303 312 500 12 5,H 624 643,I 643 657,C 1314 1323,G 1323 1335,G 1335 1347,D 1347 1384,I 692 709,H 709 727,I 727 742,B 371 378 500 8 5,C 1512 1545,A 309 316 400 14 5,C 1580 1611,C 1611 1645,C 1645 1679,C 1679 1711,C 1711 1744,A 436 445 500 12 5,A 445 454 500 12 5,D 1816 1855,D 1855 1901,P 1901 1982 21 5]
private lemma sl11:okS g11 689 1982 2000 b11=true:=by decide
private abbrev g12:=S 106 156 7 1044 1300 19 216
private def b12:=[D 694 727,D 727 755,V 755 784,D 784 809,V 809 842,I 421 436,I 436 451,I 451 467,P 934 981 18 5,B 981 1012 2000 2 1,A 253 265 500 18 5,A 265 273 500 14 5,D 1092 1123,D 1123 1152,A 72 74 125 16 5,C 1184 1209,V 1209 1239,D 1239 1268,D 1268 1301,V 1301 1321,G 1321 1329,C 1329 1338,C 1338 1357,V 1357 1390,I 695 709,I 709 723,P 1446 1481 18 5,B 1481 1504 2000 2 1,I 752 763,D 1526 1557,V 1557 1585,A 317 322 400 14 5,A 161 164 200 14 5,A 328 333 400 14 5,D 1665 1691,D 1691 1720,D 1720 1747,D 1747 1774,D 1774 1803,D 1803 1833,D 1833 1864,I 932 949,V 1898 1937,P 1937 1988 24 5]
private lemma sl12:okS g12 694 1988 2000 b12=true:=by decide
private abbrev g13:=S 156 228 7 1115 1371 19 216
private def b13:=[K 349 362,R 724 747,R 747 770,A 77 79 200 7 2,A 79 81 200 3 1,R 810 837,R 837 860,K 430 441,K 441 453,R 906 931,R 931 958,M 479 494,B 247 253 500 11 5,Q 1012 1047,R 1047 1073,R 1073 1099,R 1099 1124,R 1124 1147,R 1147 1171,R 1171 1192,A 298 303 500 3 1,R 1212 1239,R 1239 1263,R 1263 1288,A 161 165 250 7 2,A 165 166 250 13 5,A 166 167 250 11 5,A 668 675 1000 13 5,K 675 689,R 1378 1403,R 1403 1424,K 712 723,R 1446 1471,R 1471 1492,B 746 755 1000 11 5,A 151 154 200 7 2,A 385 391 500 3 1,Q 1564 1589,R 1589 1609,R 1609 1635,R 1635 1658,K 829 840,A 336 341 400 7 2,R 1705 1728,A 216 219 250 3 1,K 876 887,R 1774 1797,R 1797 1821,R 1821 1846,R 1846 1871,R 1871 1897,R 1897 1925,R 1925 1958,A 979 996 1000 11 2]
private lemma sl13:okS g13 698 1992 2000 b13=true:=by decide
private abbrev g14:=S 228 324 8 1186 1442 19 217
private def b14:=[Q 701 721,Q 721 742,Q 742 761,Q 761 782,R 782 797,R 797 812,Q 812 833,R 833 851,Q 851 869,R 869 889,R 889 907,R 907 927,Q 927 949,Q 949 972,A 243 248 500 4 1,B 248 253 500 13 5,M 506 519,Q 1038 1059,Q 1059 1079,R 1079 1100,A 55 56 100 3 1,M 560 569,Q 1138 1157,Q 1157 1178,R 1178 1195,R 1195 1211,Q 1211 1232,R 1232 1251,Q 1251 1269,Q 1269 1289,Q 1289 1311,Q 1311 1327,U 1327 1334,U 1334 1341,Q 1341 1367,Q 1367 1388,A 347 352 500 7 2,K 704 713,R 1426 1445,A 289 293 400 7 2,Q 1465 1489,B 1489 1504 2000 11 5,Q 1504 1523,Q 1523 1544,A 386 391 500 7 2,M 782 793,K 793 801,R 1602 1619,Q 1619 1639,Q 1639 1659,R 1659 1677,Q 1677 1699,Q 1699 1718,M 859 869,Q 1738 1757,R 1757 1777,R 1777 1796,Q 1796 1815,A 363 367 400 7 2,A 367 371 400 7 2,Q 1855 1876,Q 1876 1897,Q 1897 1919,Q 1919 1943,Q 1943 1970,A 985 997 1000 11 2]
private lemma sl14:okS g14 701 1994 2000 b14=true:=by decide
private lemma sEl {m n k P1 P2 Q:Nat} (c:SlabConfig) (bs:List SlopeBox) (hok:okS c P1 P2 Q bs=true) (hk_log:512<=Nat.log 2 k) (hk_L:4*K_L<=k) (hsep:n+k<=m) (hml:c.cl*k<=m) (hmh:m < c.ch*k) (hrat:1000*(m+k) < 2829*(n+k)) (hyps:EngineHyps 689 1000 K_L):lInt m k≠lInt n k:=by
 simp only[okS,bAT,dET] at hok
 rcases hok with ⟨⟨⟨hv,hcov⟩,hall⟩,hP1,hP2,hCl2,hbk,ham,hcn,hcd⟩
 have hlo0:(1000*c.cl-1829)*m<=2829*c.cl*n:=by
  have:=mL c.cl (le_of_lt hrat);have:=mL 1829 hml
  have:(1000*c.cl-1829)*m+1829*m=1000*c.cl*m:=by rw[<-add_mul,sAC (by omega)]
  have:c.cl*(1000*(m+k))=1000*c.cl*m+1000*(c.cl*k):=by ring
  have:c.cl*(2829*(n+k))=2829*c.cl*n+2829*(c.cl*k):=(by ring);omega
 have hmin:P1*m<=Q*n:=lM (calc (2829*c.cl)*(P1*m)=(P1*(2829*c.cl))*m:=by ring
  _<=(Q*(1000*c.cl-1829))*m:=mR m hP1
  _=Q*((1000*c.cl-1829)*m):=by ring
  _<=Q*(2829*c.cl*n):=mL Q hlo0
  _=(2829*c.cl)*(Q*n):=by ring) (by omega)
 have hCh1:1<=c.ch:=by unfold slabValid at hv;rw[dET] at hv;omega
 have hhi0:c.ch*n<=(c.ch-1)*m:=by
  have:(c.ch-1)*m+m=c.ch*m:=by calc _=(c.ch-1+1)*m:=by ring
   _=c.ch*m:=by rw[sAC hCh1]
  have:=mL c.ch hsep;have:c.ch*(n+k)=c.ch*n+c.ch*k:=(by ring);omega
 have hmax:Q*n<=P2*m:=lM (calc c.ch*(Q*n)=Q*(c.ch*n):=by ring
  _<=Q*((c.ch-1)*m):=mL Q hhi0
  _=(Q*(c.ch-1))*m:=by ring
  _<=(P2*c.ch)*m:=mR m hP2
  _=c.ch*(P2*m):=by ring) (by omega)
 exact list_cover_elim c bs hv hcov hall (hbk ▸ hk_log) (ham ▸ hk_L) hsep hml hmh hmin hmax (hcn ▸ hcd ▸ hyps)
private theorem linear_substrip_2 {m n k:Nat} (hk_log:512<=Nat.log 2 k) (hk_L:4*K_L<=k) (hsep:n+k<=m) (hm_lo:7*k<=m) (hm_hi:m < 49*k) (hratio:1000*(m+k) < 2829*(n+k)) (hyps:EngineHyps 689 1000 K_L):lInt m k≠lInt n k:=by
 have go:∀ {P1 P2 Q} (c:SlabConfig) (bs:List SlopeBox),okS c P1 P2 Q bs=true->c.cl*k<=m->m < c.ch*k->lInt m k≠lInt n k :=
  fun c bs h h1 h2=>sEl c bs h hk_log hk_L hsep h1 h2 hratio hyps
 by_cases h0:m < 8*k;exact go g0 b0 sl0 hm_lo h0
 by_cases h1:m < 9*k;exact go g1 b1 sl1 (Nat.le_of_not_lt h0) h1
 by_cases h2:m < 10*k;exact go g2 b2 sl2 (Nat.le_of_not_lt h1) h2
 by_cases h3:m < 11*k;exact go g3 b3 sl3 (Nat.le_of_not_lt h2) h3
 by_cases h4:m < 13*k;exact go g4 b4 sl4 (Nat.le_of_not_lt h3) h4
 by_cases h5:m < 16*k;exact go g5 b5 sl5 (Nat.le_of_not_lt h4) h5
 by_cases h6:m < 20*k;exact go g6 b6 sl6 (Nat.le_of_not_lt h5) h6
 by_cases h7:m < 26*k;exact go g7 b7 sl7 (Nat.le_of_not_lt h6) h7
 by_cases h8:m < 35*k;exact go g8 b8 sl8 (Nat.le_of_not_lt h7) h8
 exact go g9 b9 sl9 (Nat.le_of_not_lt h8) hm_hi
private theorem linear_substrip_3 {m n k:Nat} (hk_log:512<=Nat.log 2 k) (hk_L:4*K_L<=k) (hsep:n+k<=m) (hm_lo:49*k<=m) (hm_hi:m < 324*k) (hratio:1000*(m+k) < 2829*(n+k)) (hyps:EngineHyps 689 1000 K_L):lInt m k≠lInt n k:=by
 have go:∀ {P1 P2 Q} (c:SlabConfig) (bs:List SlopeBox),okS c P1 P2 Q bs=true->c.cl*k<=m->m < c.ch*k->lInt m k≠lInt n k :=
  fun c bs h h1 h2=>sEl c bs h hk_log hk_L hsep h1 h2 hratio hyps
 by_cases h10:m < 72*k;exact go g10 b10 sl10 hm_lo h10
 by_cases h11:m < 106*k;exact go g11 b11 sl11 (Nat.le_of_not_lt h10) h11
 by_cases h12:m < 156*k;exact go g12 b12 sl12 (Nat.le_of_not_lt h11) h12
 by_cases h13:m < 228*k;exact go g13 b13 sl13 (Nat.le_of_not_lt h12) h13
 exact go g14 b14 sl14 (Nat.le_of_not_lt h13) hm_hi
private lemma eH6:EngineHyps 689 1000 K_L :=
 ⟨fun _ _ _ hz hA=>selberg_primeCount_bound hz hA,fun _ ht=>L_nat_le_2829_pow ht,L_nat_le_4_pow,sliceLb1,sliceLb2⟩
private theorem linear_bridge_complete {m n k:Nat}(hk:K_LIN<=k)(hsep:n+k<=m)(hm:m < 324*k):lInt m k≠lInt n k:=by
 have hKL4:4*K_L<=K_LIN:=by unfold K_L K_LIN;rw[<-bPE 2 10 512 (by decide)];decide
 have hkL:4*K_L<=k:=lT hKL4 hk;have hk_log:512<=Nat.log 2 k:=lLP (by decide) hk
 by_cases h7:m < 7*k
 . exact linear_substrip_1 (by omega) hsep h7
 . intro heq
   have hratio:=ratio_bound_2829 (show K_L<=k by omega) hsep heq
   by_cases h49:m < 49*k
   . exact linear_substrip_2 hk_log hkL hsep (by omega) h49 hratio eH6 heq
   . exact linear_substrip_3 hk_log hkL hsep (by omega) hm hratio eH6 heq
end OMA677LinBridge

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1.H3 := by
  intro m n k hk hsep hm
  exact OMA677LinBridge.linear_bridge_complete hk hsep hm
