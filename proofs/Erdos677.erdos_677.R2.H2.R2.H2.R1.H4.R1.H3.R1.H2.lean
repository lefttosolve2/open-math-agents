import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H3_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

namespace OMA677Cubic
open Finset
open scoped Nat
open scoped Real
open Real (log sqrt sin cos)
open Nat (choose Coprime)
private abbrev Z:=ℝ
private alias Vh:=Nat.mul_le_mul_left
private alias Vi:=Nat.mul_le_mul_right
private alias Vj:=Nat.mul_le_mul
private alias Vk:=Nat.pow_le_pow_left
private alias Vl:=Nat.pow_le_pow_right
private alias Vm:=Nat.pow_pos
private alias Vn:=Nat.mul_pos
private alias Vo:=Nat.mul_div_le
private alias Vp:=Nat.le_div_iff_mul_le
private alias Vq:=Nat.mul_lt_mul_of_pos_left
private alias Vr:=Nat.lt_of_mul_lt_mul_left
private alias Vs:=Nat.pow_log_le_self
private alias Vt:=Nat.lt_mul_div_succ
private alias Vu:=Nat.div_le_self
private alias Vv:=Nat.ne_of_gt
private alias Vw:=Nat.le_of_dvd
private alias Vx:=Nat.factorial_pos
private alias Vy:=Nat.lt_pow_succ_log_self
private alias Vz:=Nat.le_log_of_pow_le
private alias VA:=Nat.le_of_mul_le_mul_left
private alias VB:=Nat.mul_div_cancel'
private alias VC:=Nat.div_mul_cancel
private alias VD:=Nat.div_le_div_right
private alias VE:=Nat.le_self_pow
private alias VF:=Nat.one_le_pow
private alias VG:=Nat.pow_lt_pow_left
private alias VH:=Nat.log_mono_right
private alias VI:=Nat.add_sub_cancel'
private alias VJ:=Nat.eq_zero_of_not_pos
private alias VK:=Nat.not_lt
private alias VL:=Nat.prime_of_mem_primeFactors
private alias VM:=Nat.factorization_factorial
private alias VN:=Nat.card_Icc
private alias VO:=Nat.cast_nonneg
private alias VP:=Nat.cast_mul
private alias VQ:=Nat.cast_pow
private alias VR:=Nat.cast_ofNat
private alias VS:=Nat.mul_dvd_mul_left
private alias VT:=Nat.sqrt_le
private alias VU:=Nat.le_sqrt
private alias VV:=Nat.lt_succ_sqrt
private alias VW:=Nat.coprime_div_gcd_div_gcd
private alias VX:=Nat.log_lt_of_lt_pow
private alias VY:=Nat.mul_sub_left_distrib
private alias VZ:=Nat.gcd_pos_of_pos_left
private alias V0:=Nat.le_mul_of_pos_left
private alias V1:=Nat.lt_of_mul_lt_mul_right
private alias V2:=Nat.lt_of_not_ge
private alias V3:=Nat.le_add_right
private alias V4:=Nat.gcd_dvd_left
private alias V5:=Nat.eq_of_mul_eq_mul_left
private alias V6:=Real.rpow_pos_of_pos
private alias V7:=Real.rpow_le_rpow
private alias V8:=Real.rpow_natCast
private alias V9:=Real.rpow_nonneg
private alias Wa:=Real.rpow_mul
private alias Wb:=Real.rpow_add
private alias Wc:=Real.log_le_log
private alias Wd:=Real.log_nonneg
private alias We:=Real.log_pow
private alias Wf:=Real.log_pos
private alias Wg:=Real.pi_pos
private alias Wh:=Real.sqrt_nonneg
private alias Wi:=Real.sqrt_le_sqrt
private alias Wj:=Real.sqrt_mul
private alias Wk:=Real.sq_sqrt
private alias Wl:=Real.sqrt_pos
private alias Wm:=Real.sqrt_div
private alias Wn:=Real.sqrt_eq_rpow
private alias Wo:=Real.sin_sq_add_cos_sq
private alias Wp:=Complex.ofReal_re
private alias Wq:=Complex.ofReal_im
private alias Wr:=Complex.re_sum
private alias Ws:=Complex.mul_re
private alias Wt:=Complex.mul_im
private alias Wu:=Complex.ofReal_mul
private alias Wv:=Complex.normSq_eq_norm_sq
private alias Ww:=Complex.sub_re
private alias Wx:=Complex.sub_im
private alias Wy:=Complex.one_re
private alias Wz:=Complex.one_im
private alias WA:=Complex.I_re
private alias WB:=Complex.I_im
private alias WC:=Complex.div_ofNat_re
private alias WD:=Complex.div_ofNat_im
private alias WE:=Complex.neg_re
private alias WF:=Complex.neg_im
private alias WG:=Complex.re_le_norm
private alias WH:=Complex.natCast_re
private alias WI:=Int.floor_mono
private alias WJ:=Int.natAbs_natCast
private alias WK:=Int.natAbs_of_nonneg
private alias WL:=Int.toNat_of_nonneg
private alias WM:=Int.natAbs_neg
private alias WN:=Int.natAbs_mul
private alias WO:=Int.lt_floor_add_one
private alias WP:=Finset.factorization_lcm
private alias WQ:=Finset.sum_product'
private alias WR:=Finset.induction_on
private alias WS:=Finset.orderEmbOfFin_mem
private alias WT:=mul_le_mul_of_nonneg_left
private alias WU:=mul_le_mul_of_nonneg_right
private alias WV:=div_le_div_of_nonneg_left
private alias WW:=div_le_div_of_nonneg_right
private alias WX:=div_le_iff₀
private alias WY:=le_div_iff₀
private alias WZ:=div_le_div_iff₀
private alias W0:=pow_le_pow_left₀
private alias W1:=mul_le_mul
private alias W2:=lt_of_le_of_lt
private alias W3:=lt_of_lt_of_le
private alias W4:=le_trans
private alias W5:=le_of_lt
private alias W6:=mul_comm
private alias W7:=mul_assoc
private alias W8:=pow_mul
private alias W9:=pow_add
private alias Xa:=ne_of_gt
private alias Xb:=abs_of_nonneg
private alias Xc:=abs_mul
private alias Xd:=norm_sum_le
private alias Xe:=norm_mul
private alias Xf:=pow_ne_zero
private alias Xg:=le_of_not_gt
private alias Xh:=congrArg
private alias Xi:=not_nonempty_iff_eq_empty
private alias Xj:=card_union_of_disjoint
private alias Xk:=sum_range_succ
private alias Xl:=mem_of_mem_erase
private alias Xm:=mem_union
private alias Xn:=sum_le_sum
private alias Xo:=sum_nonneg
private alias Xp:=sum_add_distrib
private alias Xq:=sum_const
private alias Xr:=mul_sum
private alias Xs:=nsmul_eq_mul
private alias Xt:=card_range
private alias Xu:=card_le_card
private alias Xv:=sum_le_sum_of_subset_of_nonneg
private alias Xw:=card_le_card_of_injOn
private alias Xx:=sum_fiberwise_of_maps_to
private alias Xy:=sum_bij
private alias Xz:=prod_pos
private alias XA:=disjoint_filter
private alias XB:=disjoint_left
private alias XC:=sum_mul_sum
private alias XD:=Classical.choose_spec
private alias XE:=mem_filter
private alias XF:=mem_product
private alias XG:=mem_Icc
private alias XH:=mem_insert
private alias ⟨XI,XJ⟩:=mem_filter
private alias ⟨XK,XL⟩:=mem_product
private alias ⟨XM,XN⟩:=mem_Icc
private alias ⟨XO,XP⟩:=mem_Ioc
private alias ⟨XQ,XR⟩:=mem_Ico
private alias ⟨XS,XT⟩:=mem_Ioo
private alias ⟨XU,XV⟩:=mem_range
private noncomputable abbrev XW:=starRingEnd ℂ
private noncomputable abbrev XX:=Complex.I
private abbrev XZ:=Finset.range
private abbrev X0:=Finset
private lemma XY {ι M:Type*}[AddCommMonoid M]{s:Finset ι}{f g:ι->M}(h:∀x∈s,f x=g x):∑x∈s,f x=∑x∈s,g x:=sum_congr rfl h
private lemma X1 {a:Nat}(h:0< a:=by omega):(0:Z)< (a:Z):=Nat.cast_pos.mpr h
private lemma X2 {a b:Nat}(h:a<=b:=by omega):(a:Z)<=(b:Z):=Nat.cast_le.mpr h
private lemma X3 {a b:Nat}(h:a< b:=by omega):(a:Z)< (b:Z):=Nat.cast_lt.mpr h
private lemma O {p:Prop}(h:p:=by omega):p:=h
private lemma G {p:Prop}(h:p:=by positivity):p:=h
private lemma E {p:Prop}(h:p:=by ring):p:=h
private lemma K {p:Prop}(h:p:=by linarith):p:=h
private lemma X4 {p:Prop}[Decidable p](h:p:=by decide):p:=h
private lemma X5 {p:Prop}(h:p:=by norm_num):p:=h
private lemma X6 {p:Prop}(h:p:=by nlinarith):p:=h
private lemma X7 {p:Prop}(h:p:=by field_simp):p:=h
private lemma X8 {p:Prop}(h:p:=by field_simp;ring):p:=h
private def lI (s k:Nat):Nat:=(Ioc s (s+k)).lcm id
private def pI (s k:Nat):Nat:=∏i∈Ioc s (s+k),i
private def Ln (k:Nat):Nat:=(Icc 1 k).lcm id
private def pIn (a b:Nat):Finset Nat:=(Ioc a b).filter Nat.Prime
private def pCt (a b:Nat):Nat:=(pIn a b).card
private def cS (m k a0:Nat):Finset Nat:=if a0<=1 then Ioc m (m+k) else (Ioc m (m+k)).filter (λx=>¬ a0∣x)
private def ECb:Nat:=1048576
private def KCb:Nat:=2^ECb
private lemma Ja (k:Nat):Ln k=lI 0 k:=by unfold Ln lI;congr 1;ext x;simp only[XG,mem_Ioc,zero_add];omega
private lemma Jb {s k x:Nat} (a:x∈Ioc s (s+k)):0< x:=by have:=XO a;omega
private lemma Jc (S:X0 Nat):S.lcm id∣∏x∈S,x:=Finset.lcm_dvd λ_ hx=>Finset.dvd_prod_of_mem id hx
private lemma Jd {S:X0 Nat} (h:∀x∈S,0< x):0< S.lcm id:=Nat.pos_of_dvd_of_pos (Jc S) (Xz h)
private lemma Je (s k:Nat):lI s k∣pI s k:=Jc _
private lemma Jf (s k:Nat):0< pI s k:=Xz λ_ hx=>Jb hx
private lemma Jg (s k:Nat):0< lI s k:=Jd λ_ hx=>Jb hx
private lemma Jh (k:Nat):0< Ln k:=by rw[Ja];exact Jg 0 k
private lemma Ji (s k:Nat):0< pI s k/lI s k:=by
 have h:=VB (Je s k);exact Nat.pos_of_ne_zero λh0=>by
  rw[h0,mul_zero]at h;exact Vv (Jf s k) h.symm
private lemma Jj {a b p:Nat}(c:0< a) (d:0< b):(a*b).factorization p=a.factorization p+b.factorization p:=by rw[Nat.factorization_mul (Vv c) (Vv d),Finsupp.add_apply]
private lemma Jk (a k p:Nat):(a^k).factorization p=k*a.factorization p:=by rw[Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
private lemma Jl {a b:Nat}(c:0< a) (d:0< b) (h:∀p,p.Prime->a.factorization p<=b.factorization p):a∣b:=by
 rw[<-Nat.factorization_le_iff_dvd (Vv c) (Vv d)];intro p;by_cases e:p.Prime
 ·exact h p e
 ·simp[Nat.factorization_eq_zero_of_not_prime _ e]
private lemma Jm (p x n:Nat) (h:x<=n):Nat.log p x< n+2:=by
 by_cases a:x=0
 ·subst a;simp
 ·exact W3 (Nat.log_lt_self p a) O
private lemma Jn {S:X0 Nat}(b:∀x∈S,0< x) (p:Nat):(∏x∈S,x).factorization p=∑x∈S,x.factorization p:=by
 classical
 induction S using WR with
 | empty=>simp
 | insert a s ha ih =>
  rw[prod_insert ha,sum_insert ha,Jj (b a (mem_insert_self a s)) (Xz λx hx=>b x (mem_insert_of_mem hx)),ih λx hx=>b x (mem_insert_of_mem hx)]
private lemma Jo {x p B:Nat}(a:0< x) (b:p.Prime) (c:Nat.log p x< B):x.factorization p=∑j∈Ico 1 B,if p^j∣x then 1 else 0:=by
 rw[sum_ite,sum_const_zero,add_zero,Xq,smul_eq_mul,mul_one]
 suffices h:(Ico 1 B).filter (λj=>p^j∣x)=Icc 1 (x.factorization p) by
  rw[h,VN];omega
 ext j;simp only[XE,mem_Ico,XG,b.pow_dvd_iff_le_factorization (Vv a)];have d:x.factorization p<=Nat.log p x:=Vz b.one_lt (Vw a (Nat.ordProj_dvd x p));omega
private lemma Jp {S:X0 Nat}(a:∀x∈S,0< x){p B:Nat}(b:p.Prime) (c:∀x∈S,Nat.log p x< B):(∏x∈S,x).factorization p=∑j∈Ico 1 B,(S.filter (λx=>p^j∣x)).card:=by rw[Jn a,XY λx hx=>Jo (a x hx) b (c x hx),sum_comm];refine XY λj _=>?_;rw[sum_ite,sum_const_zero,add_zero,Xq,smul_eq_mul,mul_one]
private lemma Jq {S:X0 Nat}(b:∀x∈S,0< x){p B:Nat}(c:p.Prime) (d:∀x∈S,Nat.log p x< B):(S.lcm id).factorization p=∑j∈Ico 1 B,if 1<=(S.filter (λx=>p^j∣x)).card then 1 else 0:=by
 rw[sum_ite,sum_const_zero,add_zero,Xq,smul_eq_mul,mul_one]
 suffices h:(Ico 1 B).filter (λj=>1<=(S.filter (λx=>p^j∣x)).card) =Icc 1 ((S.lcm id).factorization p) by rw[h,VN];omega
 have e:(S.lcm id).factorization p=S.sup (λa=>a.factorization p):=WP (λa ha=>Vv (b a ha)) p;ext j;simp only[XE,mem_Ico,XG,e];have g:1<=j->(1<=(S.filter (λx=>p^j∣x)).card<->j<=S.sup (λa=>a.factorization p)):=by
  intro q;rw[Nat.one_le_iff_ne_zero,ne_eq,card_eq_zero,filter_eq_empty_iff];constructor
  ·intro n
   have i:∃x∈S,p^j∣x:=(by by_contra o;exact n λx t u=>o ⟨x,t,u⟩);obtain ⟨x,t,u⟩:=i;exact W4 ((c.pow_dvd_iff_le_factorization (Vv (b x t))).mp u)
    (le_sup (f:=λa=>a.factorization p) t)
  ·intro r s
   have:S.sup (λa=>a.factorization p)<=j-1:=Finset.sup_le λx t=>by
    have k:=s t;rw[c.pow_dvd_iff_le_factorization (Vv (b x t))]at k;omega
   omega
 constructor
 ·rintro ⟨⟨q,_⟩,l⟩;exact ⟨q,(g q).mp l⟩
 ·rintro ⟨q,r⟩
  have l:=(g q).mpr r;have m:j< B:=by
   have:S.sup (λa=>a.factorization p)< B:=by
    by_cases n:S.Nonempty
    ·obtain ⟨x,t,v⟩:=exists_mem_eq_sup S n (λa=>a.factorization p);rw[v];exact W2 (Vz c.one_lt (Vw (b x t) (Nat.ordProj_dvd x p))) (d x t)
    ·rw[Xi.mp n]at r;simp only[sup_empty,bot_eq_zero]at r;omega
   omega
  exact ⟨⟨q,m⟩,l⟩
private lemma Jr {S:X0 Nat}(b:∀x∈S,0< x){p e:Nat}(c:p.Prime) (d:1<=e) (f:e<=(S.lcm id).factorization p):∃x∈S,p^e∣x:=by
 have g:(S.lcm id).factorization p=S.sup (λa=>a.factorization p):=WP (λa ha=>Vv (b a ha)) p;rw[g]at f;by_cases h:S.Nonempty
 ·obtain ⟨x,i,j⟩:=exists_mem_eq_sup S h (λa=>a.factorization p);rw[j]at f;exact ⟨x,i,(c.pow_dvd_iff_le_factorization (Vv (b x i))).mpr f⟩
 ·rw[Xi.mp h]at f;simp only[sup_empty,bot_eq_zero]at f;omega
private lemma Js (s k d:Nat) (a:0< d):((Ioc s (s+k)).filter (λx=>d∣x)).card=(s+k)/d-s/d:=by
 have b:((Ioc s (s+k)).filter (λx=>d∣x)).card=(Ioc (s/d) ((s+k)/d)).card:=by
  symm;refine card_bij (λq _=>d*q) ?_ ?_ ?_
  ·intro q f
   have c:=XO f;refine XJ ⟨XP ⟨?_,?_⟩,dvd_mul_right d q⟩
   ·exact W3 (Vt s a) (Vh d O)
   ·exact W4 (Vh d c.2) (Vo (s+k) d)
  ·intro g _ h _ heq;exact V5 a heq
  ·intro x i
   obtain ⟨j,⟨q,rfl⟩⟩:=XI i;have e:=XO j;refine ⟨q,XP ⟨?_,?_⟩,rfl⟩
   ·exact Vr (W2 (Vo s d) e.1)
   ·exact (Vp a).mpr (by rw[W6];exact e.2)
 rw[b,Nat.card_Ioc]
private lemma Jt {k p:Nat} (b:p.Prime):(Ln k).factorization p=Nat.log p k:=by
 rw[Ja,lI,WP (f:=id) (λ_ ha=>Vv (Jb ha)) p];refine le_antisymm (Finset.sup_le λa ha=>?_) ?_
 ·have:=XO ha;exact Vz b.one_lt (W4 (Vw O (Nat.ordProj_dvd a p)) O)
 ·by_cases hk:k=0
  ·subst hk;simp
  ·have c:p^Nat.log p k∈Ioc 0 (0+k):=(by rw[mem_Ioc,zero_add];exact ⟨Vm b.pos,Vs p hk⟩);have d:(p^Nat.log p k).factorization p=Nat.log p k:=(by rw[Jk,b.factorization_self,mul_one]);rw[<-d];exact le_sup (f:=λa=>a.factorization p) c
private lemma Ju {p t B:Nat}(a:p.Prime) (b:Nat.log p t< B):Nat.log p t=∑j∈Ico 1 B,if 1<=t/p^j then 1 else 0:=by rw[<-Jt a,Ja,lI,Jq (λ_ ha=>Jb ha) a λx hx =>W2 (VH (by have:=XO hx;omega)) b];refine XY λj _=>?_;rw[Js 0 t (p^j) (Vm a.pos),zero_add,Nat.zero_div,Nat.sub_zero]
private lemma Jv {s k p B:Nat}(a:p.Prime) (b:Nat.log p (s+k)< B):(pI s k/lI s k).factorization p=∑j∈Ico 1 B,((s+k)/p^j-s/p^j-1):=by
 have c:∀x∈Ioc s (s+k),Nat.log p x< B:=λx hx =>W2 (VH (XO hx).2) b;have d:=Xh (λx=>x.factorization p) (VB (Je s k));rw[Jj (Jg s k) (Ji s k)]at d;rw[show (pI s k).factorization p=∑j∈Ico 1 B,((s+k)/p^j-s/p^j) by
   rw[pI,Jp (λ_ ha=>Jb ha) a c];exact XY λj _=>Js s k (p^j) (Vm a.pos),
  show (lI s k).factorization p=∑j∈Ico 1 B,if 1<=(s+k)/p^j-s/p^j then 1 else 0 by
   rw[lI,Jq (λ_ ha=>Jb ha) a c];exact XY λj _=>by rw[Js s k (p^j) (Vm a.pos)]]at d
 have e:∑j∈Ico 1 B,((s+k)/p^j-s/p^j-1) +∑j∈Ico 1 B,(if 1<=(s+k)/p^j-s/p^j then 1 else 0) =∑j∈Ico 1 B,((s+k)/p^j-s/p^j):=by rw[<-Xp];exact XY λj _=>by split_ifs <;> omega
 omega
private lemma Jw {s k d:Nat}(hk:1<=k) (a:0< d):(s+k)/d-s/d<=(k-1)/d+1:=by have:=Nat.div_add_mod s d;have:=Nat.mod_lt s a;have:=Nat.div_add_mod (k-1) d;have:=Nat.mod_lt (k-1) a;have b:s+k< d*(s/d+(k-1)/d+2):=(by have:d*(s/d+(k-1)/d+2)=d*(s/d)+d*((k-1)/d)+d+d:=E;omega);have c:(s+k)/d< s/d+(k-1)/d+2:=(Nat.div_lt_iff_lt_mul a).mpr (by rw[W6];exact b);exact Nat.sub_le_iff_le_add.mpr O
private lemma Jx (a b d:Nat) (c:0< d):a/d+b/d<=(a+b)/d:=(Vp c).mpr (by
  have:=Vo a d;have:=Vo b d;have:(a/d+b/d)*d=d*(a/d)+d*(b/d):=E;omega)
private lemma Jy (s k:Nat) (hk:1<=k):pI s k/lI s k∣(k-1).factorial:=Jl (Ji s k) (Vx _) λp hp=>by
  rw[Jv hp (Jm p (s+k) (s+k) le_rfl),VM hp (Jm p (k-1) (s+k) O)];exact Xn λj _=>by
   have h1:=Jw (s:=s) hk (Vm hp.pos (n:=j));have h2:=Nat.zero_le ((k-1)/p^j);omega
private lemma Jz (s k:Nat):k.factorial∣(pI s k/lI s k)*Ln k:=Jl (Vx k) (Vn (Ji s k) (Jh k)) λp hp=>by
  rw[Jj (Ji s k) (Jh k),Jv hp (Jm p (s+k) (s+k) le_rfl),Jt hp,Ju hp (Jm p k (s+k) O),VM hp (Jm p k (s+k) O),<-Xp];exact Xn λj _=>by
   have:=Jx s k (p^j) (Vm hp.pos (n:=j));split_ifs <;> omega
private lemma JA (a b:Nat) (c:a<=b):Ln (a+b)∣Ln b*choose (a+b) a:=by
 have d:0< choose (a+b) a:=Nat.choose_pos O;refine Jl (Jh _) (Vn (Jh b) d) λp hp=>?_;rw[Jj (Jh b) d,Jt hp,Jt hp];set e:=Nat.log p (a+b);by_cases v:e=0
 ·omega
 ·by_cases w:p^e<=b
  ·exact W4 (Vz hp.one_lt w) (V3 _ _)
  ·have f:a+b≠0:=(by intro y;simp[e,y]at v);have g:p^e<=a+b:=Vs p f;have h:p^(e-1)<=b:=(by apply Nat.le_of_mul_le_mul_right _ hp.pos;rw[<-pow_succ,Nat.sub_add_cancel (O:1<=e)];have i:2<=p:=hp.two_le;nlinarith);have k:e-1<=Nat.log p b:=Vz hp.one_lt h;have l:1<=(choose (a+b) a).factorization p:=(by have m:=Nat.choose_mul_factorial_mul_factorial (O:a<=a+b);rw[Nat.add_sub_cancel_left]at m;have n:=Xh (λx=>x.factorization p) m;set B:=a+b+2;rw[Jj (Vn d (Vx a)) (Vx b),Jj d (Vx a),VM hp (Jm p a (a+b) O),VM hp (Jm p b (a+b) O),VM hp (Jm p (a+b) (a+b) le_rfl)]at n;have o:e∈Ico 1 B:=XR ⟨O,Jm p (a+b) (a+b) le_rfl⟩;have q:(∑j∈Ico 1 B,a/p^j)+(∑j∈Ico 1 B,b/p^j)+1 <=∑j∈Ico 1 B,(a+b)/p^j:=(by rw[<-Xp,<-add_sum_erase _ _ o,<-add_sum_erase _ _ o];have r:∑j∈(Ico 1 B).erase e,(a/p^j+b/p^j) <=∑j∈(Ico 1 B).erase e,(a+b)/p^j:=Xn λj _=>Jx a b (p^j) (Vm hp.pos);have s:a/p^e=0:=Nat.div_eq_of_lt O;have t:b/p^e=0:=Nat.div_eq_of_lt O;have u:1<=(a+b)/p^e:=(Vp (Vm hp.pos)).mpr (by simpa using g);omega);dsimp only[B]at q;omega);omega
private theorem l4p (k:Nat):Ln k<=4^k:=by
 induction k using Nat.strong_induction_on with
 | _ k ih =>
  by_cases hk:k<=1
  ·interval_cases k <;> decide
  ·rcases Nat.even_or_odd' k with ⟨m,rfl|rfl⟩
   ·have c:1<=m:=O
    have d:choose (2*m) m<=4^m:=(by have e:choose (2*m) m<=∑i∈XZ (2*m+1),choose (2*m) i:=single_le_sum (λ_ _=>Nat.zero_le _) (XV O);rw[Nat.sum_range_choose,show (2:Nat)^(2*m)=4^m by rw[W8];rfl]at e;exact e);have g:=Vw (Vn (Jh m) (Nat.choose_pos O))
     (show Ln (2*m)∣Ln m*choose (2*m) m by rw[two_mul];exact JA m m le_rfl)
    calc Ln (2*m)<=Ln m*choose (2*m) m:=g
     _<=4^m*4^m:=Vj (ih m O) d
     _=4^(2*m):=by rw[<-W9,two_mul]
   ·have c:1<=m:=O
    have d:choose (2*m+1) m<=4^m:=by
     have h:choose (2*m+1) m+choose (2*m+1) (m+1) <=∑i∈XZ (2*m+2),choose (2*m+1) i:=by
      have j:({m,m+1}:X0 Nat)⊆XZ (2*m+2):=λx hx=>by
       simp only[XH,mem_singleton]at hx;exact XV O
      simpa[sum_pair (O:m≠m+1)] using
       sum_le_sum_of_subset (f:=λi=>choose (2*m+1) i) j
     have l:choose (2*m+1) (m+1)=choose (2*m+1) m:=(by rw[(O:2*m+1=m+(m+1))];exact (Nat.choose_symm_add (a:=m) (b:=m+1)).symm);rw[Nat.sum_range_choose,l,pow_succ',show (2:Nat)^(2*m)=4^m by rw[W8];rfl]at h;omega
    have g:=Vw (Vn (Jh (m+1)) (Nat.choose_pos O))
     (show Ln (2*m+1)∣Ln (m+1)*choose (2*m+1) m by
      rw[(O:2*m+1=m+(m+1))];exact JA m (m+1) O)
    calc Ln (2*m+1)<=Ln (m+1)*choose (2*m+1) m:=g
     _<=4^(m+1)*4^m:=Vj (ih (m+1) O) d
     _=4^(2*m+1):=by rw[<-W9];congr 1;omega
private lemma JB {m n k:Nat}(hk:1<=k) (a:n<=m) (heq:lI m k=lI n k):k*(m+k)^k<=Ln k*(n+k)^k:=by
 have b:k*(pI m k/lI m k)∣k.factorial:=(by rw[<-Nat.mul_factorial_pred (O:k≠0)];exact VS k (Jy m k hk));have c:k*pI m k<=pI n k*Ln k:=by
  apply Vw (Vn (Jf n k) (Jh k));have d:=VS (lI m k) (b.trans (Jz n k));have e:lI m k*(k*(pI m k/lI m k))=k*pI m k:=by
   calc _=k*(lI m k*(pI m k/lI m k)):=E
    _=k*pI m k:=by rw[VB (Je m k)]
  have f:lI m k*((pI n k/lI n k)*Ln k)=pI n k*Ln k:=by
   calc _=(lI n k*(pI n k/lI n k))*Ln k:=by rw[heq];ring
    _=pI n k*Ln k:=by rw[VB (Je n k)]
  rwa[e,f]at d
 have g:∀s,pI s k=∏i∈Icc 1 k,(s+i):=λs =>
  prod_bij (λx _=>x-s)
   (λ_ hx=>by have:=XO hx;exact XN ⟨O,O⟩) (λ_ b _ h2 h=>by have:=XO b;have:=XO h2;omega) (λi hi=>by have:=XM hi;exact ⟨s+i,XP ⟨O,O⟩,O⟩) (λ_ hx=>by have:=XO hx;omega)
 have j:pI n k*(m+k)^k<=pI m k*(n+k)^k:=by rw[g n,g m,show (m+k)^k=∏ _i∈Icc 1 k,(m+k) by simp,show (n+k)^k=∏ _i∈Icc 1 k,(n+k) by simp,<-prod_mul_distrib,<-prod_mul_distrib];exact prod_le_prod' λi hi=>by have:=XM hi;nlinarith
 apply VA _ (Jf n k)
 calc pI n k*(k*(m+k)^k)=k*(pI n k*(m+k)^k):=E
  _<=k*(pI m k*(n+k)^k):=Vh k j
  _=(k*pI m k)*(n+k)^k:=E
  _<=(pI n k*Ln k)*(n+k)^k:=Vi _ c
  _=pI n k*(Ln k*(n+k)^k):=E
private lemma JC {m n k:Nat}(hk:2<=k) (hsep:n+k<=m) (heq:lI m k=lI n k):m+k< 4*(n+k):=by
 have a:(m+k)^k< (4*(n+k))^k:=by
  have b:0< (m+k)^k:=Vm O
  calc (m+k)^k< 2*(m+k)^k:=O
   _<=k*(m+k)^k:=Vi _ hk
   _<=Ln k*(n+k)^k:=JB O O heq
   _<=4^k*(n+k)^k:=Vi _ (l4p k)
   _=(4*(n+k))^k:=by rw[mul_pow]
 by_contra c;exact VK.mpr (Vk (Nat.le_of_not_lt c) k) a
private lemma JD (m k a0:Nat) (hk:1<=k):(if a0<=1 then 1 else (k/a0).factorial)*(∏x∈cS m k a0,x)∣k.factorial*(cS m k a0).lcm id:=by
 have a:∀x∈cS m k a0,0< x:=by
  intro x M;unfold cS at M;split_ifs at M with ha
  ·exact Jb M
  ·exact Jb (XI M).1
 have b:0< (cS m k a0).lcm id:=Jd a;have c:0< ∏x∈cS m k a0,x:=Xz a;have e:0< (if a0<=1 then 1 else (k/a0).factorial):=(by split_ifs <;> [decide;exact Vx _]);refine Jl (Vn e c) (Vn (Vx k) b) λp hp=>?_;set B:=m+k+2;have f:∀x∈cS m k a0,Nat.log p x< B:=λx M=>by
  have g:x∈Ioc m (m+k):=(by unfold cS at M;split_ifs at M <;> [exact M;exact (XI M).1]);exact Jm p x (m+k) (XO g).2
 rw[Jj e c,Jj (Vx k) b,Jp a hp f,Jq a hp f,VM hp (Jm p k (m+k) O)];split_ifs with ha
 ·simp only[Nat.factorization_one,Finsupp.coe_zero,Pi.zero_apply,zero_add];rw[<-Xp];refine Xn λj _=>?_;have h:((cS m k a0).filter (λx=>p^j∣x)).card<=(m+k)/p^j-m/p^j:=(by rw[<-Js m k (p^j) (Vm hp.pos)];apply Xu;intro x M;rw[XE]at M ⊢;unfold cS at M;simp only[ha,↓reduceIte]at M;exact M);have i:=Jw (s:=m) hk (Vm hp.pos (n:=j));have l:(k-1)/p^j<=k/p^j:=VD O;have o:=Nat.zero_le (k/p^j);split_ifs <;> omega
 ·have q:2<=a0:=O
  rw[VM hp (Jm p (k/a0) (m+k) (W4 (Vu k a0) O))];rw[<-Xp,<-Xp];refine Xn λj _=>?_;set d:=p^j;have r:0< d:=Vm hp.pos;set I:=Ioc m (m+k);have t:(I.filter (λx=>d∣x)).card =((cS m k a0).filter (λx=>d∣x)).card +(I.filter (λx=>Nat.lcm d a0∣x)).card:=by
   have u:I.filter (λx=>d∣x) =((cS m k a0).filter (λx=>d∣x)) ∪ (I.filter (λx=>Nat.lcm d a0∣x)):=(by ext x;simp only[Xm,XE,cS,ha,↓reduceIte,Nat.lcm_dvd_iff];tauto);have v:Disjoint ((cS m k a0).filter (λx=>d∣x))
     (I.filter (λx=>Nat.lcm d a0∣x)):=by
    rw[XB];intro x N P;simp only[XE,cS,ha,↓reduceIte,Nat.lcm_dvd_iff]at N P;exact N.1.2 P.2.2
   rw[u,Xj v]
  have w:=Js m k d r;have y:0< Nat.lcm d a0:=Nat.lcm_pos r O;have z:=Js m k (Nat.lcm d a0) y;have i:=Jw (s:=m) hk r;have l:(k-1)/d<=k/d:=VD O;have A:Nat.lcm d a0<=a0*d:=(by have:Nat.lcm d a0*Nat.gcd d a0=d*a0:=Nat.lcm_mul_gcd d a0;have C:1<=Nat.gcd d a0:=Nat.pos_of_ne_zero (by intro o;have:=Nat.gcd_eq_zero_iff.mp o;omega);nlinarith);have D:k/a0/d<=(m+k)/Nat.lcm d a0-m/Nat.lcm d a0:=(by rw[Nat.div_div_eq_div_mul];have F:k/(a0*d)<=k/Nat.lcm d a0:=Nat.div_le_div_left A y;have H:=Jx m k (Nat.lcm d a0) y;omega);have J:k/a0/d+((cS m k a0).filter (λx=>d∣x)).card<=k/d+1:=(by dsimp only[I]at t;rw[w,z]at t;omega);have L:k/a0/d<=k/d:=VD (Vu k a0);split_ifs <;> omega
private lemma JE (m k a0:Nat):(if a0<=1 then k else k-(k/a0+1))<=(cS m k a0).card:=by
 unfold cS;split_ifs with ha
 ·rw[Nat.card_Ioc];omega
 ·have a:0< a0:=O
  have b:((Ioc m (m+k)).filter (λx=>¬ a0∣x)).card +((Ioc m (m+k)).filter (λx=>a0∣x)).card=(Ioc m (m+k)).card:=(by rw[<-Xj (XA.mpr (λ_ _ h1 h2=>h1 h2))];congr 1;ext x;simp only[Xm,XE];tauto);rw[Nat.card_Ioc,Js m k a0 a]at b;have c:(m+k)/a0-m/a0<=k/a0+1:=by
   by_cases hk:k=0
   ·subst hk;simp
   ·exact W4 (Jw O a) (Nat.add_le_add_right (VD O) 1)
  omega
private lemma JF (k q:Nat) (a:q<=k):k.factorial<=q.factorial*k^(k-q):=by
 have h:∀t,q+t<=k->(q+t).factorial<=q.factorial*k^t:=by
  intro t
  induction t with
  | zero=>intro _;simp
  | succ t ih =>
   intro b;rw[<-Nat.add_assoc,Nat.factorial_succ,pow_succ]
   calc (q+t+1)*(q+t).factorial<=k*(q.factorial*k^t):=Vj O (ih O)
    _=q.factorial*(k^t*k):=E
 simpa[VI a] using h (k-q) O
private lemma JG {m k a0:Nat}(hk:2<=k) (a:k<=m):(m/k)^(k/2-1)<=(m+k)*(cS m k a0).lcm id:=by
 set S:=cS m k a0;have b:∀x∈S,0< x:=(by intro x w;unfold S cS at w;split_ifs at w <;> [exact Jb w;exact Jb (XI w).1]);have c:=JD m k a0 O;have d:(if a0<=1 then 1 else (k/a0).factorial)*(∏x∈S,x) <=k.factorial*S.lcm id:=Vw (Vn (Vx k) (Jd b)) c;set q:=if a0<=1 then 0 else k/a0;have e:q<=k:=(by dsimp only[q];split_ifs <;> [omega;exact Vu k a0]);have f:(if a0<=1 then 1 else (k/a0).factorial)=q.factorial:=(by dsimp only[q];split_ifs <;> simp);rw[f]at d;have g:=JF k q e;have h:q.factorial*(∏x∈S,x)<=q.factorial*(k^(k-q)*S.lcm id):=by
  calc q.factorial*(∏x∈S,x)<=k.factorial*S.lcm id:=d
   _<=(q.factorial*k^(k-q))*S.lcm id:=Vi _ g
   _=q.factorial*(k^(k-q)*S.lcm id):=E
 have i:∏x∈S,x<=k^(k-q)*S.lcm id:=VA h (Vx q);have j:m^S.card<=∏x∈S,x:=by
  calc m^S.card=∏ _x∈S,m:=by simp
   _<=∏x∈S,x:=prod_le_prod' λx w=>by
     have l:x∈Ioc m (m+k):=(by unfold S cS at w;split_ifs at w <;> [exact w;exact (XI w).1]);have:=XO l;omega
 have n:k-q-1<=S.card:=(by have o:=JE m k a0;dsimp only[q,S]at o ⊢;split_ifs at o ⊢ <;> omega);have p:1<=m/k:=(Vp O).mpr O;have r:k/2-1<=k-q-1:=by
  dsimp only[q];split_ifs with ha
  ·omega
  ·have:k/a0<=k/2:=Nat.div_le_div_left O X4;omega
 have s:(m/k)*k<=m:=(by rw[W6];exact Vo m k);have t:k^(k-q)*(m/k)^(k-q-1)<=k*m^S.card:=by
  have u:k^(k-q)=k*k^(k-q-1):=by
   have:1<=k-q:=by
    dsimp only[q];split_ifs with ha
    ·omega
    ·have:k/a0<=k/2:=Nat.div_le_div_left O X4;omega
   rw[<-pow_succ',Nat.sub_add_cancel this]
  rw[u,W7,<-mul_pow]
  calc k*(k*(m/k))^(k-q-1)<=k*m^(k-q-1):=Vh k (Vk (by rw[W6];exact s) _)
   _<=k*m^S.card:=Vh k (Vl O n)
 have v:k^(k-q)*(m/k)^(k/2-1)<=k^(k-q)*((m+k)*S.lcm id):=by
  calc k^(k-q)*(m/k)^(k/2-1)<=k^(k-q)*(m/k)^(k-q-1):=Vh _ (Vl p r)
   _<=k*m^S.card:=t
   _<=k*(∏x∈S,x):=Vh k j
   _<=k*(k^(k-q)*S.lcm id):=Vh k i
   _=k^(k-q)*(k*S.lcm id):=E
   _<=k^(k-q)*((m+k)*S.lcm id):=Vh _ (Vi _ O)
 exact VA v (Vm O)
private lemma JH {p r:Nat}(a:2<=r):p^r+2*p^(r-1)<=(p+1)^r:=by
 obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le a
 induction t with
 | zero =>
  simp only[add_zero];have:2-1=1:=rfl;rw[this];have:(p+1)^2=p^2+2*p^1+1:=E;omega
 | succ t ih =>
  have b:2+(t+1)-1=2+t:=O;have c:2+t-1+1=2+t:=O;rw[b,(O:2+(t+1)=(2+t)+1),pow_succ']
  calc
   p*p^(2+t)+2*p^(2+t)= p*(p^(2+t)+2*p^(2+t-1)):=by
     rw[mul_add,<-W7,W6 p 2,W7,<-pow_succ' p (2+t-1),c]
   _<=(p+1)*(p+1)^(2+t):=Vj O (ih O)
   _=(p+1)^(2+t+1):=by rw[<-pow_succ']
private theorem rPU {m k j r p1 p2:Nat}(hkm:k^2< 4*m) (hj:1<=j) (hr:2<=r) (hp1:1<=p1) (hlt:p1< p2) (h1:m< j*p1^r) (h2:j*p2^r<=m+k):False:=by
 have a:p1+1<=p2:=O;have b:p1^r+2*p1^(r-1)<=p2^r:=W4 (JH hr) (Vk a r);have c:2*j*p1^(r-1)<=j*p2^r-j*p1^r:=by
  have:j*p1^r+2*j*p1^(r-1)<=j*p2^r:=by
   calc j*p1^r+2*j*p1^(r-1)=j*(p1^r+2*p1^(r-1)):=E
    _<=j*p2^r:=Vh j b
  omega
 have d:2*j*p1^(r-1)<=k:=W4 c O;have e:(2*j*p1^(r-1))^2<=k^2:=Vk d 2;have f:p1^(r-1)*p1^(r-1)=p1^r*p1^(r-2):=(by rw[<-W9,<-W9];congr 1;omega);have g:1<=p1^(r-2):=VF _ _ O;have h:4*m< (2*j*p1^(r-1))^2:=by
  calc 4*m< 4*(j*p1^r):=Vq h1 X4
   _<=4*j*(j*p1^r)*p1^(r-2):=by have i:4*(j*p1^r)<=4*j*(j*p1^r):=X6;exact W4 i (Nat.le_mul_of_pos_right _ g)
   _=4*j*j*(p1^r*p1^(r-2)):=E
   _=4*j*j*(p1^(r-1)*p1^(r-1)):=by rw[f]
   _=(2*j*p1^(r-1))^2:=E
 omega
private def JI (m n k J:Nat):X0 (Nat × Nat):=((Icc 1 J)×ˢ(Icc 1 J)).filter (λp =>p.2< p.1/\p.2*m< p.1*(n+k)/\p.1*n< p.2*(m+k))
private def JJ (m n k X:Nat):X0 (Nat × Nat):=(JI m n k X).filter (λp=>Coprime p.1 p.2)
private def JK (m n k J A:Nat):X0 (Nat × Nat):=(JI m n k J).filter (λp=>A< p.1/Nat.gcd p.1 p.2)
private lemma JL {m n k X:Nat}(a:1<=m) (b:n<=m) (c:1<=X):(JJ m n k X).card<=2*k*X^2/m+2:=by
 set a4:=X^2*n/(m+k);set a5:=X^2*(n+k)/m;have d:Set.InjOn (λp:Nat × Nat=>X^2*p.2/p.1) (JJ m n k X:Set (Nat × Nat)):=by
  intro a8 a9 aa ab heq;have e:=XI a9;have f:=XI e.1;have g:=XI ab;have h:=XI g.1;have i:=XK f.1;have j:=XK h.1;have l:1<=a8.1/\a8.1<=X:=XM i.1;have o:1<=aa.1/\aa.1<=X:=XM j.1;have r:a8.1*aa.2=aa.1*a8.2:=by
   by_contra a7;have s:a8.1*(X^2*a8.2/a8.1)<=X^2*a8.2:=Vo _ _;have t:X^2*a8.2< a8.1*(X^2*a8.2/a8.1+1):=Vt _ O;have u:aa.1*(X^2*aa.2/aa.1)<=X^2*aa.2:=Vo _ _;have v:X^2*aa.2< aa.1*(X^2*aa.2/aa.1+1):=Vt _ O;dsimp only at heq;rw[<-heq]at u v;set q:=X^2*a8.2/a8.1;have w:a8.1*aa.1<=X^2:=(by rw[sq];exact Vj l.2 o.2);rcases lt_or_gt_of_ne a7 with hlt|hgt
   ·have x:aa.1*(X^2*a8.2)< aa.1*(a8.1*(q+1)):=Vq t O
    have y:a8.1*(aa.1*q)<=a8.1*(X^2*aa.2):=Vh a8.1 u;have z:a8.1*aa.2+1<=aa.1*a8.2:=O;have A:a8.1*(X^2*aa.2)+X^2<=aa.1*(X^2*a8.2):=by
     calc a8.1*(X^2*aa.2)+X^2=(a8.1*aa.2+1)*X^2:=E
      _<=(aa.1*a8.2)*X^2:=Vi _ z
      _=aa.1*(X^2*a8.2):=E
    have B:aa.1*(a8.1*(q+1))=a8.1*(aa.1*q)+a8.1*aa.1:=E;omega
   ·have y:a8.1*(X^2*aa.2)< a8.1*(aa.1*(q+1)):=Vq v O
    have x:aa.1*(a8.1*q)<=aa.1*(X^2*a8.2):=Vh aa.1 s;have z:aa.1*a8.2+1<=a8.1*aa.2:=O;have A:aa.1*(X^2*a8.2)+X^2<=a8.1*(X^2*aa.2):=by
     calc aa.1*(X^2*a8.2)+X^2=(aa.1*a8.2+1)*X^2:=E
      _<=(a8.1*aa.2)*X^2:=Vi _ z
      _=a8.1*(X^2*aa.2):=E
    have B:a8.1*(aa.1*(q+1))=aa.1*(a8.1*q)+a8.1*aa.1:=E;omega
  have C:a8.1=aa.1:=(by have D:a8.1∣aa.1:=e.2.dvd_of_dvd_mul_right ⟨aa.2,K⟩;have F:aa.1∣a8.1:=g.2.dvd_of_dvd_mul_right ⟨a8.2,K⟩;exact Nat.dvd_antisymm D F);have H:a8.2=aa.2:=(by rw[C]at r;exact V5 O r.symm);exact Prod.ext C H
 have I:Set.MapsTo (λp:Nat × Nat=>X^2*p.2/p.1)
   (JJ m n k X:Set (Nat × Nat)) (Icc a4 a5:Set Nat):=by
  intro p ac;have e:=XI ac;have f:=XI e.1;have i:=XK f.1;have J:1<=p.1/\p.1<=X:=XM i.1;simp only[mem_coe,XG];constructor
  ·apply (Vp O).mpr
   have hlo:(m+k)*a4<=X^2*n:=Vo _ _;have L:p.1*((m+k)*a4)<=p.1*(X^2*n):=Vh p.1 hlo;have M:p.1*(X^2*n)< (m+k)*(X^2*p.2):=by
    have:=f.2.2.2
    calc p.1*(X^2*n)=X^2*(p.1*n):=E
     _< X^2*(p.2*(m+k)):=Vq this (Vm O)
     _=(m+k)*(X^2*p.2):=E
   have:(m+k)*(a4*p.1)< (m+k)*(X^2*p.2):=K;exact W5 (Vr this)
  ·have N:m*(X^2*p.2/p.1)< m*(a5+1):=(by have L:p.1*(X^2*p.2/p.1)<=X^2*p.2:=Vo _ _;have M:X^2*(p.2*m)< X^2*(p.1*(n+k)):=Vq f.2.2.1 (Vm O);have P:X^2*(n+k)< m*(a5+1):=Vt _ O;nlinarith);have:=Vr N;omega
 have Q:(JJ m n k X).card<=(Icc a4 a5).card:=Xw _ I d;rw[VN]at Q;have R:a5-a4<=2*k*X^2/m+1:=by
  by_cases a6:a5<=a4
  ·simp[Nat.sub_eq_zero_of_le a6]
  ·have S:m*a5<=X^2*(n+k):=Vo _ _
   have T:X^2*n< (m+k)*(a4+1):=Vt _ O;have U:m*(m+k)*a5< m*(m+k)*(a4+1)+k*X^2*(m+n+k):=(by have e:(m+k)*(m*a5)<=(m+k)*(X^2*(n+k)):=Vh _ S;have g:m*(X^2*n)< m*((m+k)*(a4+1)):=Vq T O;have V:(m+k)*(X^2*(n+k))=m*(X^2*n)+k*X^2*(m+n+k):=E;nlinarith);have W:m+n+k<=2*(m+k):=O;have Y:m*(m+k)*a5< (m+k)*(m*(a4+1)+2*k*X^2):=(by have:k*X^2*(m+n+k)<=k*X^2*(2*(m+k)):=Vh _ W;nlinarith);have a0:m*a5< m*(a4+1)+2*k*X^2:=(by have:(m+k)*(m*a5)< (m+k)*(m*(a4+1)+2*k*X^2):=K;exact Vr this);have a1:m*(a5-a4-1)<=2*k*X^2:=by
    by_cases e:a5<=a4+1
    ·simp[(O:a5-a4-1=0)]
    ·have:m*(a5-a4-1)+m*(a4+1)=m*a5:=(by rw[<-mul_add];congr 1;omega);omega
   have a2:(a5-a4-1)*m<=2*k*X^2:=(by rw[W6];exact a1);have a3:a5-a4-1<=2*k*X^2/m:=(Vp (O:0< m)).mpr a2;omega
 omega
private lemma JM (T:Nat):∑t∈XZ (T+1),(2:Z)^t<=2*(2:Z)^T:=by
 induction T with
 | zero=>simp
 | succ T ih =>
  rw[Xk,pow_succ];linarith
private lemma JN (T:Nat):∑t∈XZ (T+1),((2:Z)^t)⁻¹<=2:=by
 have h:∀N:Nat,∑t∈XZ N,((2:Z)^t)⁻¹=2-2*((2:Z)^N)⁻¹:=by
  intro N
  induction N with
  | zero=>simp
  | succ N ih =>
   rw[Xk,ih,pow_succ];have a:(2:Z)^N≠0:=Xf N X5;field_simp;ring
 rw[h (T+1)];have:0<=2*((2:Z)^(T+1))⁻¹:=G;linarith
private lemma JO {α β:Type*} [DecidableEq β] (s:X0 α) (t:α->X0 β) (f:β->Z) (b:∀x,0<=f x):∑x∈s.biUnion t,f x<=∑a∈s,∑x∈t a,f x:=by
 classical
 induction s using WR with
 | empty=>simp
 | insert a s ha ih =>
  rw[biUnion_insert,sum_insert ha];have c:∑x∈t a ∪ s.biUnion t,f x<=(∑x∈t a,f x)+∑x∈s.biUnion t,f x:=(by have d:=sum_union_inter (s₁:=t a) (s₂:=s.biUnion t) (f:=f);have e:0<=∑x∈t a ∩ s.biUnion t,f x:=Xo λx _=>b x;linarith);linarith
private lemma JP {m n k J A:Nat}(a:J<=A):JK m n k J A=∅:=by
 ext p;simp only[JK,JI,XE,XF,XG,notMem_empty,iff_false]
 rintro ⟨⟨⟨⟨_,hpJ⟩,_⟩,_⟩,hAg⟩
 have:p.1/Nat.gcd p.1 p.2<=p.1:=Vu _ _;omega
private lemma JQ {m n k J A:Nat}(c:1<=A) (d:Nat->Nat) (e:∀t a g,2^t*A<=a->g*a<=J->g<=d t):JK m n k J A⊆(XZ (Nat.log 2 (J/A)+1)).biUnion λt=>((JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1)).biUnion λq=>(Icc 1 (d t)).image (λg=>(g*q.1,g*q.2)):=by
 set T:=Nat.log 2 (J/A);intro p R;have f:=XI R;have h:=XI f.1;have i:=XK h.1;have j:=XM i.1;have l:=XM i.2;set g:=Nat.gcd p.1 p.2;have o:0< g:=VZ p.2 O;set a:=p.1/g;set b:=p.2/g;have r:g*a=p.1:=VB (V4 p.1 p.2);have s:g*b=p.2:=VB (Nat.gcd_dvd_right p.1 p.2);have u:A< a:=f.2;have v:a<=J:=W4 (Vu _ _) j.2;have w:1<=a/A:=(Vp O).mpr O;set t:=Nat.log 2 (a/A);have x:t<=T:=VH (VD v);have y:2^t*A<=a:=(Vp O).mp (Vs 2 O);have z:a<=2^(t+1)*A:=(by have B:=Vt a (O:0< A);have C:a/A< 2^(t+1):=Vy X4 (a/A);have D:a< A*2^(t+1):=W3 B (Vh A O);nlinarith);have F:1<=b:=(by by_contra Q;have H:b=0:=VJ O;rw[H,mul_zero]at s;omega);have I:b< a:=Vr (by rw[s,r];exact h.2.1);have L:b*m< a*(n+k):=Vr (a:=g) (by
  calc g*(b*m)=(g*b)*m:=E
   _=p.2*m:=by rw[s]
   _< p.1*(n+k):=h.2.2.1
   _=(g*a)*(n+k):=by rw[r]
   _=g*(a*(n+k)):=by ring)
 have M:a*n< b*(m+k):=Vr (a:=g) (by
  calc g*(a*n)=(g*a)*n:=E
   _=p.1*n:=by rw[r]
   _< p.2*(m+k):=h.2.2.2
   _=(g*b)*(m+k):=by rw[s]
   _=g*(b*(m+k)):=by ring)
 have N:(a,b)∈(JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1):=(by simp only[JJ,JI,XE,XF,XG];exact ⟨⟨⟨⟨⟨O,z⟩,⟨F,O⟩⟩,I,L,M⟩,VW o⟩,y⟩);have P:g<=d t:=e t a g y (by rw[r];exact j.2);refine mem_biUnion.mpr ⟨t,XV O,mem_biUnion.mpr ⟨(a,b),N,mem_image.mpr ⟨g,XN ⟨O,P⟩,?_⟩⟩⟩;exact Prod.ext r s
private lemma JR {m n k A T:Nat}{C B:Z}(a:1<=m) (b:n<=m) (c:1<=A) (d:0<=C) (e:(2:Z)^T*(A:Z)<=B):∑t∈XZ (T+1),((JJ m n k (2^(t+1)*A)).card:Z)*(C/((2:Z)^t*(A:Z)))<=16*(k:Z)*C*B/(m:Z)+4*C/(A:Z):=by
 have hm_pos:(0:Z)< (m:Z):=X1;have f:(0:Z)< (A:Z):=X1
 calc
  ∑t∈XZ (T+1),((JJ m n k (2^(t+1)*A)).card:Z)*(C/((2:Z)^t*(A:Z)))<= ∑t∈XZ (T+1),(2*(k:Z)*((2:Z)^(t+1)*(A:Z))^2/(m:Z)+2) *(C/((2:Z)^t*(A:Z))):=by
    refine Xn λt _=>?_;have g:=JL (m:=m) (n:=n) (k:=k) (X:=2^(t+1)*A) a b
     (Vn (Vm X4) O)
    have h:((JJ m n k (2^(t+1)*A)).card:Z) <=2*(k:Z)*((2:Z)^(t+1)*(A:Z))^2/(m:Z)+2:=by
     have i:((JJ m n k (2^(t+1)*A)).card:Z) <=((2*k*(2^(t+1)*A)^2/m:Nat):Z)+2:=(by exact_mod_cast g);have j:((2*k*(2^(t+1)*A)^2/m:Nat):Z) <=(2*(k:Z)*((2:Z)^(t+1)*(A:Z))^2)/(m:Z):=by
      rw[WY hm_pos];exact_mod_cast (show (2*k*(2^(t+1)*A)^2/m)*m<=2*k*(2^(t+1)*A)^2 by
       rw[W6];exact Vo _ _)
     linarith
    exact WU h G
  _=(8*(k:Z)*C*(A:Z)/(m:Z))*(∑t∈XZ (T+1),(2:Z)^t) +(2*C/(A:Z))*(∑t∈XZ (T+1),((2:Z)^t)⁻¹):=by rw[Xr,Xr,<-Xp];refine XY λt _=>?_;have l:(2:Z)^t≠0:=Xf t X5;have o:(A:Z)≠0:=Xa f;have p:(m:Z)≠0:=Xa hm_pos;rw[pow_succ];field_simp;ring
  _<=(8*(k:Z)*C*(A:Z)/(m:Z))*(2*(2:Z)^T)+(2*C/(A:Z))*2:=by have i:=JM T;have j:=JN T;gcongr
  _<=16*(k:Z)*C*B/(m:Z)+4*C/(A:Z):=by have i:(8*(k:Z)*C*(A:Z)/(m:Z))*(2*(2:Z)^T) =(16*(k:Z)*C/(m:Z))*((2:Z)^T*(A:Z)):=E;have j:(16*(k:Z)*C/(m:Z))*((2:Z)^T*(A:Z)) <=(16*(k:Z)*C/(m:Z))*B:=WT e G;have q:(16*(k:Z)*C/(m:Z))*B=16*(k:Z)*C*B/(m:Z):=E;have r:(2*C/(A:Z))*2=4*C/(A:Z):=E;linarith
private lemma JS {m n k J A:Nat}(b:1<=m) (c:n<=m) (d:1<=A):((JK m n k J A).card:Z)<=16*(k:Z)*(J:Z)^2/(m:Z)+4*(J:Z)/(A:Z):=by
 by_cases o:J<=A
 ·rw[JP o,card_empty];simp only[Nat.cast_zero];positivity
 ·set T:=Nat.log 2 (J/A)
  have e:=JQ (m:=m) (n:=n) (k:=k) (J:=J) d
   (λt=>J/(2^t*A)) (λt a g ha hg=>by
    apply (Vp (Vn (Vm X4) O)).mpr;exact W4 (Vh g ha) hg)
  have f:(JK m n k J A).card <=∑t∈XZ (T+1),(JJ m n k (2^(t+1)*A)).card*(J/(2^t*A)):=by
   calc
    (JK m n k J A).card<= _:=Xu e
    _<=∑t∈XZ (T+1),(((JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1)).biUnion λq =>(Icc 1 (J/(2^t*A))).image (λg=>(g*q.1,g*q.2))).card:=card_biUnion_le
    _<=∑t∈XZ (T+1),(JJ m n k (2^(t+1)*A)).card*(J/(2^t*A)):=by
     refine Xn λt _=>?_
     calc _<=∑q∈(JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1),((Icc 1 (J/(2^t*A))).image (λg=>(g*q.1,g*q.2))).card:=card_biUnion_le
      _<=∑ _q∈(JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1),(J/(2^t*A)):=Xn λ_ _=>W4 card_image_le (by rw[VN];exact le_of_eq (Nat.add_sub_cancel _ 1))
      _=((JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1)).card*(J/(2^t*A)):=by rw[Xq,smul_eq_mul]
      _<=(JJ m n k (2^(t+1)*A)).card*(J/(2^t*A)):=Vi _ (Xu (filter_subset _ _))
  have h:(0:Z)< (A:Z):=X1;have i:(2:Z)^T*(A:Z)<=(J:Z):=by
   have j:2^T*A<=J:=(Vp O).mp (Vs 2 (by
    have:1<=J/A:=(Vp O).mpr O;omega))
   exact_mod_cast j
  have l:=JR (m:=m) (n:=n) (k:=k) (A:=A) (T:=T)
   (C:=(J:Z)) (B:=(J:Z)) b c d (VO _) i
  calc
   ((JK m n k J A).card:Z)<= ∑t∈XZ (T+1),((JJ m n k (2^(t+1)*A)).card:Z)*((J/(2^t*A):Nat):Z):=by
     exact_mod_cast f
   _<=∑t∈XZ (T+1),((JJ m n k (2^(t+1)*A)).card:Z)*((J:Z)/((2:Z)^t*(A:Z))):=by refine Xn λt _=>WT ?_ (VO _);rw[WY (mul_pos (pow_pos X5 t) h)];exact_mod_cast (show (J/(2^t*A))*(2^t*A)<=J by rw[W6];exact Vo _ _)
   _<=16*(k:Z)*(J:Z)*(J:Z)/(m:Z)+4*(J:Z)/(A:Z):=l
   _=16*(k:Z)*(J:Z)^2/(m:Z)+4*(J:Z)/(A:Z):=E
private lemma JT (M:Nat):∑g∈Icc 1 M,((g:Z))⁻¹<=(Nat.log 2 M+1:Z):=by
 by_cases h:M=0
 ·subst h;simp
 ·set B:=Nat.log 2 M
  let f:Nat->X0 Nat:=λb=>Ico (2^b) (2^(b+1));have a:Icc 1 M⊆(XZ (B+1)).biUnion f:=by intro g i;have c:=XM i;set b:=Nat.log 2 g;refine mem_biUnion.mpr ⟨b,XV (Nat.lt_succ_of_le (VH c.2)),XR ?_⟩;exact ⟨Vs 2 O,Vy X4 g⟩
  calc
   ∑g∈Icc 1 M,((g:Z))⁻¹<= ∑g∈(XZ (B+1)).biUnion f,((g:Z))⁻¹:=Xv a λ_ _ _=>G
   _<=∑b∈XZ (B+1),∑g∈f b,((g:Z))⁻¹:=JO (XZ (B+1)) f (λg:Nat=>((g:Z))⁻¹) λ_=>G
   _<=∑ _b∈XZ (B+1),(1:Z):=by
     refine Xn λb _=>?_;have d:(f b).card=2^b:=by dsimp only[f];rw[Nat.card_Ico,pow_succ];omega
     calc
      ∑g∈f b,((g:Z))⁻¹<= ∑ _g∈f b,((2:Z)^b)⁻¹:=by
        refine Xn λg i=>?_;have c:2^b<=g:=(XQ i).1;have e:(2:Z)^b<=(g:Z):=(by exact_mod_cast c);exact inv_anti₀ G e
      _=((f b).card:Z)*((2:Z)^b)⁻¹:=by rw[Xq,Xs]
      _=1:=by rw[d];push_cast;exact mul_inv_cancel₀ G
   _=(B+1:Z):=by simp
private lemma JU {m n k A:Nat}(b:1<=m) (c:n<=m) (hk:2<=k) (d:1<=A):∑p∈JK m n k (k/2) A,((k/p.1+1:Nat):Z)<=(16*(k:Z)^3/(m:Z)+8*(k:Z)/(A:Z))*((Nat.log 2 k+1:Nat):Z):=by
 by_cases F:k/2<=A
 ·rw[JP F,sum_empty];positivity
 ·set J:=k/2
  set T:=Nat.log 2 (J/A);have e:∀p∈JK m n k J A,((k/p.1+1:Nat):Z)<=2*(k:Z)/(p.1:Z):=(by intro p H;have f:=XM (XK (XI (XI H).1).1).1;have h:(0:Z)< (p.1:Z):=X1;have i:k/p.1+1<=2*k/p.1:=(by have j:1<=k/p.1:=(Vp O).mpr O;have:p.1*(k/p.1)<=k:=Vo k p.1;exact (Vp O).mpr X6);rw[WY h];have l:(k/p.1+1)*p.1<=2*k:=W4 (Vi _ i) (by rw[W6];exact Vo _ _);exact_mod_cast l);have o:=JQ (m:=m) (n:=n) (k:=k) (J:=J) d
   (λ_=>k) (λt a g ha hg=>by
    have r:1<=a:=W4 (Vn (Vm X4) O) ha;have:g<=g*a:=Nat.le_mul_of_pos_right g r;omega)
  have s:(2:Z)^T*(A:Z)<=(k:Z)/2:=by
   have i:2^T*A<=J:=(Vp O).mp (Vs 2 (by
    have:1<=J/A:=(Vp O).mpr O;omega))
   have l:2*(2^T*A)<=k:=O;have u:(2:Z)*((2:Z)^T*(A:Z))<=(k:Z):=(by exact_mod_cast l);linarith
  have v:=JR (m:=m) (n:=n) (k:=k) (A:=A) (T:=T)
   (C:=2*(k:Z)) (B:=(k:Z)/2) b c d G s
  calc
   ∑p∈JK m n k J A,((k/p.1+1:Nat):Z)<= ∑p∈JK m n k J A,(2*(k:Z)/(p.1:Z)):=Xn e
   _<=∑p∈((XZ (T+1)).biUnion λt =>((JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1)).biUnion λq =>(Icc 1 k).image (λg=>(g*q.1,g*q.2))),(2*(k:Z)/(p.1:Z)):=Xv o λ_ _ _=>G
   _<=∑t∈XZ (T+1),∑q∈(JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1),∑p∈(Icc 1 k).image (λg=>(g*q.1,g*q.2)),(2*(k:Z)/(p.1:Z)):=W4 (JO _ _ (λp:Nat × Nat=>2*(k:Z)/(p.1:Z)) λ_=>G)
      (Xn λ_ _=>JO _ _ (λp:Nat × Nat=>2*(k:Z)/(p.1:Z)) λ_=>G)
   _<=∑t∈XZ (T+1),((JJ m n k (2^(t+1)*A)).card:Z) *(2*(k:Z)/((2:Z)^t*(A:Z))*((Nat.log 2 k+1:Nat):Z)):=by
     refine Xn λt _=>?_
     calc
      ∑q∈(JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1),∑p∈(Icc 1 k).image (λg=>(g*q.1,g*q.2)),(2*(k:Z)/(p.1:Z))<= ∑ _q∈(JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1),(2*(k:Z)/((2:Z)^t*(A:Z))*((Nat.log 2 k+1:Nat):Z)):=by
        refine Xn λq j=>?_;have w:2^t*A<=q.1:=(XI j).2
        calc ∑p∈(Icc 1 k).image (λg=>(g*q.1,g*q.2)),(2*(k:Z)/(p.1:Z))<= ∑g∈Icc 1 k,(2*(k:Z)/((g*q.1:Nat):Z)):=sum_image_le_of_nonneg λ_ _=>G
         _<=∑g∈Icc 1 k,(2*(k:Z)/((2:Z)^t*(A:Z))*((g:Z))⁻¹):=by refine Xn λg hg=>?_;have x:1<=g:=(XM hg).1;have y:(0:Z)< (2:Z)^t*(A:Z)*(g:Z):=G;have z:(2:Z)^t*(A:Z)*(g:Z)<=((g*q.1:Nat):Z):=(by push_cast;have:(2:Z)^t*(A:Z)<=(q.1:Z):=(by exact_mod_cast w);nlinarith);rw[(X7:2*(k:Z)/((2:Z)^t*(A:Z))*((g:Z))⁻¹ =2*(k:Z)/((2:Z)^t*(A:Z)*(g:Z)))];exact WV G y z
         _=(2*(k:Z)/((2:Z)^t*(A:Z)))*∑g∈Icc 1 k,((g:Z))⁻¹:=by rw[Xr]
         _<=(2*(k:Z)/((2:Z)^t*(A:Z)))*((Nat.log 2 k+1:Nat):Z):=by have D:=JT k;push_cast at D ⊢;exact WT D G
      _=(((JJ m n k (2^(t+1)*A)).filter (λq=>2^t*A<=q.1)).card:Z) *(2*(k:Z)/((2:Z)^t*(A:Z))*((Nat.log 2 k+1:Nat):Z)):=by rw[Xq,Xs]
      _<=((JJ m n k (2^(t+1)*A)).card:Z) *(2*(k:Z)/((2:Z)^t*(A:Z))*((Nat.log 2 k+1:Nat):Z)):=WU (by exact_mod_cast Xu (filter_subset _ _)) G
   _=(∑t∈XZ (T+1),((JJ m n k (2^(t+1)*A)).card:Z) *(2*(k:Z)/((2:Z)^t*(A:Z))))*((Nat.log 2 k+1:Nat):Z):=by rw[sum_mul];exact XY λ_ _=>E
   _<=(16*(k:Z)*(2*(k:Z))*((k:Z)/2)/(m:Z)+4*(2*(k:Z))/(A:Z)) *((Nat.log 2 k+1:Nat):Z):=WU v G
   _=(16*(k:Z)^3/(m:Z)+8*(k:Z)/(A:Z))*((Nat.log 2 k+1:Nat):Z):=E
private def nD (x y:Nat):Nat:=(x-y)+(y-x)
private lemma JV (x y:Nat):nD x y=nD y x:=by unfold nD;omega
private lemma JW {x y:Nat}:nD x y=0<->x=y:=by unfold nD;omega
private lemma JX (x y:Nat):(nD x y:Z)=|(x:Z)-(y:Z)|:=by
 unfold nD;by_cases h:y<=x
 ·rw[Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,Xb];have:(y:Z)<=(x:Z):=X2 h;linarith
 ·have a:x<=y:=O
  rw[Nat.sub_eq_zero_of_le a,zero_add,Nat.cast_sub a,abs_of_neg]
  ·ring
  ·have:(x:Z)< (y:Z):=X3;linarith
private def iRs (Mc Nc P H a b:Nat):Prop:=1<=b/\b<=a/\a<=H/\Coprime a b/\2*nD (b*Mc) (a*Nc)<=P
private theorem rLk {m n k P H a b p u v:Nat}(hres:iRs (m+k/2) (n+k/2) P H a b) (hHk:2*H*(k+1)<=P) (hsep:n+k<=m) (hpP:P< p) (hu1:1<=u) (huk:u<=k) (hv1:1<=v) (hvk:v<=k) (hpm:p∣m+u) (hpn:p∣n+v):a∣m+u/\b∣n+v/\2<=a:=by
 rcases hres with ⟨hb1,hba,haH,hcop,hdist⟩
 obtain ⟨j,Q⟩:=hpm;obtain ⟨i,R⟩:=hpn;have c:nD (m+u) (m+k/2)<=(k+1)/2:=(by unfold nD;omega);have d:nD (n+v) (n+k/2)<=(k+1)/2:=(by unfold nD;omega);have e:nD (b*(m+u)) (a*(n+v)) <=nD (b*(m+k/2)) (a*(n+k/2))+b*((k+1)/2)+a*((k+1)/2):=(by have f:(nD (b*(m+u)) (a*(n+v)):Z) <=(nD (b*(m+k/2)) (a*(n+k/2)):Z) +(b:Z)*(nD (m+u) (m+k/2):Z)+(a:Z)*(nD (n+v) (n+k/2):Z):=(by simp only[JX,VP,Nat.cast_add];set X:Z:=(b:Z)*((m:Z)+((k/2:Nat):Z))-(a:Z)*((n:Z)+((k/2:Nat):Z));set J:Z:=((m:Z)+(u:Z))-((m:Z)+((k/2:Nat):Z));set L:Z:=((n:Z)+(v:Z))-((n:Z)+((k/2:Nat):Z));have g:(b:Z)*((m:Z)+(u:Z))-(a:Z)*((n:Z)+(v:Z)) =X+(b:Z)*J-(a:Z)*L:=(by dsimp only[X,J,L];ring);rw[g];have h:=abs_sub (X+(b:Z)*J) ((a:Z)*L);have l:=abs_add_le X ((b:Z)*J);rw[Xc,Xb (a:=(a:Z)) (VO a)]at h;rw[Xc,Xb (a:=(b:Z)) (VO b)]at l;linarith);have o:(nD (b*(m+u)) (a*(n+v)):Z) <=((nD (b*(m+k/2)) (a*(n+k/2))+b*((k+1)/2)+a*((k+1)/2):Nat):Z):=(by push_cast;have q:(nD (m+u) (m+k/2):Z)<=(((k+1)/2:Nat):Z):=(by exact_mod_cast c);have r:(nD (n+v) (n+k/2):Z)<=(((k+1)/2:Nat):Z):=(by exact_mod_cast d);nlinarith);exact_mod_cast o);have s:2*nD (b*(m+u)) (a*(n+v))<=2*P:=by
  have f:2*(b*((k+1)/2)+a*((k+1)/2))<=2*H*(k+1):=by
   have t:2*((k+1)/2)<=k+1:=Vo (k+1) 2;have w:b+a<=2*H:=O
   calc 2*(b*((k+1)/2)+a*((k+1)/2))=(b+a)*(2*((k+1)/2)):=E
    _<=(2*H)*(k+1):=Vj w t
    _=2*H*(k+1):=E
  omega
 have x:nD (b*(m+u)) (a*(n+v))=p*nD (b*j) (a*i):=(by rw[Q,R];have f:b*(p*j)=p*(b*j):=E;have o:a*(p*i)=p*(a*i):=E;rw[f,o];unfold nD;rw[<-VY,<-VY,<-mul_add]);have y:nD (b*j) (a*i)=0:=(by rw[x]at s;by_contra M;have z:1<=nD (b*j) (a*i):=O;have:p<=p*nD (b*j) (a*i):=Nat.le_mul_of_pos_right p z;omega);have A:b*j=a*i:=JW.mp y;have B:a∣j:=hcop.dvd_of_dvd_mul_left ⟨i,K⟩;have C:b∣i:=hcop.symm.dvd_of_dvd_mul_left ⟨j,K⟩;have D:2<=a:=(by by_contra N;have F:a=1:=O;have I:b=1:=O;rw[F,I,one_mul,one_mul]at A;rw[A]at Q;omega);exact ⟨dvd_trans B ⟨p,by rw[Q,W6]⟩,dvd_trans C ⟨p,by rw[R,W6]⟩,D⟩
private def iSS (m n k Pmax Acut a b:Nat):Prop:=(∃P,P<=Pmax/\iRs (m+k/2) (n+k/2) P (P/(2*(k+1))) a b) ∨
 (1<=b/\b< a/\a<=Acut/\Coprime a b/\b*m< a*(n+k)/\a*n< b*(m+k))
private lemma JY {m n k a b:Nat}(c:b*m< a*(n+k)) (d:a*n< b*(m+k)) (e:b<=a):nD (b*(m+k/2)) (a*(n+k/2))< 2*a*k:=by have f:k/2<=k:=Vu k 2;have g:b*(k/2)<=a*(k/2):=Vi _ e;have h:a*(k/2)<=a*k:=Vh a f;have i:b*k<=a*k:=Vi k e;have j:2*a*k=a*k+a*k:=E;unfold nD;have l:b*(m+k/2)< a*(n+k/2)+2*a*k:=(by have:b*(m+k/2)=b*m+b*(k/2):=E;have:a*(n+k/2)=a*n+a*(k/2):=E;have:a*(n+k)=a*n+a*k:=E;omega);have o:a*(n+k/2)< b*(m+k/2)+2*a*k:=(by have:a*(n+k/2)=a*n+a*(k/2):=E;have:b*(m+k/2)=b*m+b*(k/2):=E;have:b*(m+k)=b*m+b*k:=E;omega);omega
private theorem gUS {m n k Pmax Acut a1 b1 a2 b2:Nat}(hPmax:Pmax^2< 2*(k+1)*(n+k/2)) (hA1:2*Acut*Pmax<=n+k/2) (hA2:4*Acut^2*k<=n+k/2) (hs1:iSS m n k Pmax Acut a1 b1) (hs2:iSS m n k Pmax Acut a2 b2):a1=a2/\b1=b2:=by
 set N:=m+k/2;set P:=n+k/2;have b:Coprime a1 b1:=by rcases hs1 with ⟨_,_,h⟩|h;exact h.2.2.2.1;exact h.2.2.2.1
 have c:Coprime a2 b2:=by rcases hs2 with ⟨_,_,h⟩|h;exact h.2.2.2.1;exact h.2.2.2.1
 have d:1<=b1/\b1<=a1:=by rcases hs1 with ⟨_,_,h⟩|h;exact ⟨h.1,h.2.1⟩;exact ⟨h.1,W5 h.2.1⟩
 have e:1<=b2/\b2<=a2:=by rcases hs2 with ⟨_,_,h⟩|h;exact ⟨h.1,h.2.1⟩;exact ⟨h.1,W5 h.2.1⟩
 have f:a1*b2=a2*b1:=by
  by_contra Q;have g:(1:Z)<=|(a1:Z)*(b2:Z)-(a2:Z)*(b1:Z)|:=(by have i:1<=nD (a1*b2) (a2*b1):=(by by_contra R;exact Q (JW.mp O));rw[<-VP,<-VP,<-JX];exact_mod_cast i);have j:((a1:Z)*(b2:Z)-(a2:Z)*(b1:Z))*(P:Z) =(b2:Z)*((a1:Z)*(P:Z)-(b1:Z)*(N:Z)) -(b1:Z)*((a2:Z)*(P:Z)-(b2:Z)*(N:Z)):=E;have l:(P:Z) <=(b2:Z)*(nD (b1*N) (a1*P):Z)+(b1:Z)*(nD (b2*N) (a2*P):Z):=by
   have o:(P:Z)<=|((a1:Z)*(b2:Z)-(a2:Z)*(b1:Z))*(P:Z)|:=(by rw[Xc,Xb (a:=(P:Z)) (VO P)];nlinarith);rw[j]at o;have p:=abs_sub ((b2:Z)*((a1:Z)*(P:Z)-(b1:Z)*(N:Z)))
    ((b1:Z)*((a2:Z)*(P:Z)-(b2:Z)*(N:Z)))
   have q:|(b2:Z)*((a1:Z)*(P:Z)-(b1:Z)*(N:Z))| =(b2:Z)*|(b1:Z)*(N:Z)-(a1:Z)*(P:Z)|:=(by rw[Xc,Xb (a:=(b2:Z)) (VO b2),abs_sub_comm]);have r:|(b1:Z)*((a2:Z)*(P:Z)-(b2:Z)*(N:Z))| =(b1:Z)*|(b2:Z)*(N:Z)-(a2:Z)*(P:Z)|:=(by rw[Xc,Xb (a:=(b1:Z)) (VO b1),abs_sub_comm]);rw[q,r]at p;rw[JX,JX,VP,VP,VP,VP];linarith
  have s:P<=b2*nD (b1*N) (a1*P)+b1*nD (b2*N) (a2*P):=(by exact_mod_cast l);have t:∀ {S T U V W:Nat},1<=T->T<=S->1<=V->V<=U ->P<=V*nD (T*N) (S*P)+T*nD (V*N) (U*P) ->W<=Pmax->iRs N P W (W/(2*(k+1))) S T ->(1<=V/\V< U/\U<=Acut/\Coprime U V/\V*m< U*(n+k)/\U*n< V*(m+k)) ->False:=by
   intro S T U V W X Y a0 a3 a4 a5 a6 a7;have u:2*(k+1)*S<=W:=W4 (Vh _ a6.2.2.1) (Vo W _);have v:2*k*T< W:=(by have o:2*(k+1)*T<=W:=W4 (Vh _ Y) u;have p:2*k*T+2*T=2*(k+1)*T:=E;omega);have w:nD (V*N) (U*P)< 2*U*k:=JY a7.2.2.2.2.1 a7.2.2.2.2.2 (W5 a7.2.1);have x:2*(V*nD (T*N) (S*P))<=U*W:=(by rw[(E:2*(V*nD (T*N) (S*P))=V*(2*nD (T*N) (S*P)))];exact Vj a3 a6.2.2.2.2);have y:T*nD (V*N) (U*P)< U*W:=W3 (Vq w O)
     (by rw[(E:T*(2*U*k)=U*(2*k*T))];exact Vh U (W5 v))
   have z:U*W<=Acut*Pmax:=Vj a7.2.2.1 a5;have A:2*P< 4*(Acut*Pmax):=(by have:=Vh 2 a4;linarith);have:4*(Acut*Pmax)<=2*P:=(by have:2*(2*Acut*Pmax)=4*(Acut*Pmax):=E;linarith);omega
  rcases hs1 with ⟨W,a5,a6⟩|hact1 <;> rcases hs2 with ⟨P2,hP2,hres2⟩|a7
  ·have u:2*(k+1)*a1<=W:=W4 (Vh _ a6.2.2.1) (Vo W _)
   have B:2*(k+1)*a2<=P2:=W4 (Vh _ hres2.2.2.1) (Vo P2 _);have v:2*(k+1)*b1<=W:=W4 (Vh _ d.2) u;have C:2*(k+1)*b2<=P2:=W4 (Vh _ e.2) B;have x:2*(2*(k+1)*(b2*nD (b1*N) (a1*P)))<=P2*W:=by
    calc _=(2*(k+1)*b2)*(2*nD (b1*N) (a1*P)):=E
     _<=P2*W:=Vj C a6.2.2.2.2
   have y:2*(2*(k+1)*(b1*nD (b2*N) (a2*P)))<=W*P2:=by
    calc _=(2*(k+1)*b1)*(2*nD (b2*N) (a2*P)):=E
     _<=W*P2:=Vj v hres2.2.2.2.2
   have D:W*P2<=Pmax^2:=(by rw[sq];exact Vj a5 hP2);have F:2*(2*(k+1)*P)<=2*(W*P2):=by
    calc 2*(2*(k+1)*P)<= 2*(2*(k+1)*(b2*nD (b1*N) (a1*P)+b1*nD (b2*N) (a2*P))):=Vh _ (Vh _ s)
     _=2*(2*(k+1)*(b2*nD (b1*N) (a1*P))) +2*(2*(k+1)*(b1*nD (b2*N) (a2*P))):=E
     _<=P2*W+W*P2:=Nat.add_le_add x y
     _=2*(W*P2):=E
   have:2*(k+1)*P<=Pmax^2:=W4 (VA F X4) D;exact absurd hPmax (VK.mpr this)
  ·exact t d.1 d.2 e.1 e.2 s a5 a6 a7
  ·exact t e.1 e.2 d.1 d.2 K hP2 hres2 hact1
  ·have H:nD (b1*N) (a1*P)< 2*a1*k:=JY hact1.2.2.2.2.1 hact1.2.2.2.2.2 (W5 hact1.2.1)
   have w:nD (b2*N) (a2*P)< 2*a2*k:=JY a7.2.2.2.2.1 a7.2.2.2.2.2 (W5 a7.2.1);have x:b2*nD (b1*N) (a1*P)< 2*(a1*a2)*k:=by
    calc b2*nD (b1*N) (a1*P)< b2*(2*a1*k):=Vq H O
     _<=a2*(2*a1*k):=Vi _ e.2
     _=2*(a1*a2)*k:=E
   have y:b1*nD (b2*N) (a2*P)< 2*(a1*a2)*k:=by
    calc b1*nD (b2*N) (a2*P)< b1*(2*a2*k):=Vq w O
     _<=a1*(2*a2*k):=Vi _ d.2
     _=2*(a1*a2)*k:=E
   have I:a1*a2<=Acut^2:=(by rw[sq];exact Vj hact1.2.2.1 a7.2.2.1);have J:P< 4*Acut^2*k:=by
    calc P<=b2*nD (b1*N) (a1*P)+b1*nD (b2*N) (a2*P):=s
     _< 2*(a1*a2)*k+2*(a1*a2)*k:=Nat.add_lt_add x y
     _=4*(a1*a2)*k:=E
     _<=4*Acut^2*k:=Vi k (Vh 4 I)
   exact absurd J (VK.mpr hA2)
 have L:a1=a2:=(by have H:a1∣a2:=b.dvd_of_dvd_mul_right ⟨b2,K⟩;have w:a2∣a1:=c.dvd_of_dvd_mul_right ⟨b1,K⟩;exact Nat.dvd_antisymm H w);have M:b1=b2:=(by rw[L]at f;exact V5 O f.symm);exact ⟨L,M⟩
private noncomputable def eP (x:ℝ):ℂ:=Complex.exp ((2*π*x:Z)*XX)
private lemma JZ:eP 0=1:=by unfold eP;simp
private lemma J0 (x:Z):‖eP x‖=1:=by unfold eP;exact Complex.norm_exp_ofReal_mul_I (2*π*x)
private lemma J1 (x y:Z):eP (x+y)=eP x*eP y:=by unfold eP;rw[<-Complex.exp_add];congr 1;push_cast;ring
private lemma J3 (x:Z):eP (-x)=(XW) (eP x):=by unfold eP;rw[<-Complex.exp_conj];congr 1;simp only[map_mul,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
private lemma J4 (x y:Z):eP (x-y)=eP x*(XW) (eP y):=by rw[sub_eq_add_neg,J1,J3]
private lemma J5 (j:ℤ):eP (j:Z)=1:=by unfold eP;have h:((2*π*(j:Z):Z):ℂ)*XX=(j:ℂ)*(2*π*XX):=(by push_cast;ring);rw[h];exact Complex.exp_int_mul_two_pi_mul_I j
private lemma J6 (x:Z) (j:ℤ):eP (x+(j:Z))=eP x:=by rw[J1,J5,mul_one]
private lemma J7 (x:Z):(eP x).re=cos (2*π*x):=by unfold eP;exact Complex.exp_ofReal_mul_I_re (2*π*x)
private lemma J8 (x:Z):(eP x).im=sin (2*π*x):=by unfold eP;exact Complex.exp_ofReal_mul_I_im (2*π*x)
private lemma J9 (z:ℂ):‖z‖^2=(z*(XW) z).re:=by rw[Complex.mul_conj,Wp,Wv]
private noncomputable def fK (H:Nat) (x:ℝ):ℝ:=‖∑r∈XZ H,eP ((r:Z)*x)‖^2/(H:Z)
private lemma Qa (H:Nat) (x:Z):0<=fK H x:=by unfold fK;positivity
private lemma Qb (H:Nat) (h:ℤ) (a:-(H:ℤ)< h) (b:h< (H:ℤ)):(((XZ H×ˢXZ H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h)).card:Z)=(H:Z)-(|h|:Z):=by
 by_cases r:0<=h
 ·set d:Nat:=h.toNat
  have c:(d:ℤ)=h:=WL r;have e:d< H:=O;have f:((XZ H×ˢXZ H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h)).card=(XZ (H-d)).card:=by
   refine card_bij (λp _=>p.2) ?_ ?_ ?_
   ·intro p s;have g:=XI s;have i:=XK g.1;have j:=XU i.1;have k:=XU i.2;exact XV O
   ·intro t u v w heq;have l:=(XI u).2;have m:=(XI w).2;exact Prod.ext O heq
   ·intro x k;have n:=XU k;refine ⟨(x+d,x),XJ ⟨XL ⟨XV O,XV O⟩,?_⟩,rfl⟩;omega
  rw[f,Xt,Nat.cast_sub (W5 e)];have o:(|h|:Z)=(d:Z):=(by rw[Xb (show (0:Z)<=(h:Z) by exact_mod_cast r)];exact_mod_cast c.symm);rw[o]
 ·set d:Nat:=(-h).toNat
  have c:(d:ℤ)=-h:=WL O;have e:d< H:=O;have f:((XZ H×ˢXZ H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h)).card=(XZ (H-d)).card:=by
   refine card_bij (λp _=>p.1) ?_ ?_ ?_
   ·intro p s;have g:=XI s;have i:=XK g.1;have j:=XU i.1;have k:=XU i.2;exact XV O
   ·intro t u v w heq;have l:=(XI u).2;have m:=(XI w).2;exact Prod.ext heq O
   ·intro y j;have q:=XU j;refine ⟨(y,y+d),XJ ⟨XL ⟨XV O,XV O⟩,?_⟩,rfl⟩;omega
  rw[f,Xt,Nat.cast_sub (W5 e)];have o:(|h|:Z)=(d:Z):=(by rw[abs_of_neg (show (h:Z)< 0 by exact_mod_cast (O:h< 0))];exact_mod_cast c.symm);rw[o]
private lemma Qc {H:Nat}(a:1<=H) (x:Z):((fK H x:Z):ℂ)=∑h∈Ioo (-(H:ℤ)) (H:ℤ),(((1-(|h|:Z)/(H:Z)):Z):ℂ)*eP ((h:Z)*x):=by
 have b:(0:Z)< (H:Z):=X1;have c:(H:Z)≠0:=Xa b;unfold fK;rw[Complex.ofReal_div,<-Wv,<-Complex.mul_conj,map_sum,XC,<-WQ];have d:∑p∈XZ H×ˢXZ H,eP ((p.1:Z)*x)*(XW) (eP ((p.2:Z)*x)) =∑p∈XZ H×ˢXZ H,eP (((((p.1:ℤ)-(p.2:ℤ):ℤ):Z))*x):=(by refine XY λp _=>?_;rw[<-J4];congr 1;push_cast;ring);rw[d];have e:=Xx (s:=XZ H×ˢXZ H) (t:=Ioo (-(H:ℤ)) (H:ℤ))
  (g:=λp:Nat × Nat=>(p.1:ℤ)-(p.2:ℤ)) (f:=λp:Nat × Nat=>eP (((((p.1:ℤ)-(p.2:ℤ):ℤ):Z))*x))
  (λp hp=>by
   have i:=XK hp;have j:=XU i.1;have k:=XU i.2;exact XT ⟨O,O⟩)
 rw[<-e,div_eq_mul_inv,W6,<-Complex.ofReal_inv,Xr];refine XY λh hh=>?_;have l:=XS hh;have m:∑p∈(XZ H×ˢXZ H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h),eP (((((p.1:ℤ)-(p.2:ℤ):ℤ):Z))*x) =((((XZ H×ˢXZ H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h)).card:Z):ℂ)*eP ((h:Z)*x):=by
  have j:∑p∈(XZ H×ˢXZ H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h),eP (((((p.1:ℤ)-(p.2:ℤ):ℤ):Z))*x) =∑ _p∈(XZ H×ˢXZ H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h),eP ((h:Z)*x):=XY λp hp=>by rw[(XI hp).2]
  rw[j,Xq,Xs,Complex.ofReal_natCast]
 rw[m,Qb H h l.1 l.2,<-W7,<-Wu];congr 2;field_simp
private lemma Qd {H:Nat}(a:1<=H) (x:Z):fK H x=(∑h∈Ioo (-(H:ℤ)) (H:ℤ),(((1-(|h|:Z)/(H:Z)):Z):ℂ)*eP ((h:Z)*x)).re:=by rw[<-Qc a x,Wp]
private lemma Qe {H:Nat}(b:1<=H){x:Z}{j:ℤ}(d:|x-(j:Z)|<=101/(800*(H:Z))):(4/5:Z)*(H:Z)<=fK H x:=by
 have e:(0:Z)< (H:Z):=X1;set y:Z:=x-(j:Z);set c:Z:=((H:Z)-1)/2;have f:‖∑r∈XZ H,eP ((r:Z)*x)‖ =‖∑r∈XZ H,eP (((r:Z)-c)*y)‖:=(by have g:∑r∈XZ H,eP (((r:Z)-c)*y) =eP (-c*y)*∑r∈XZ H,eP ((r:Z)*x):=(by rw[Xr];refine XY λr _=>?_;have h:eP ((r:Z)*x)=eP ((r:Z)*y):=(by have:(r:Z)*x=(r:Z)*y+(((r:ℤ)*j:ℤ):Z):=(by dsimp only[y];push_cast;ring);rw[this,J6]);rw[h,<-J1];congr 1;ring);rw[g,Xe,J0,one_mul]);have i:(23/25:Z)*(H:Z)<=(∑r∈XZ H,eP (((r:Z)-c)*y)).re:=by
  rw[Wr]
  calc
   (23/25:Z)*(H:Z)=∑ _r∈XZ H,(23/25:Z):=by
     rw[Xq,Xt,Xs,W6]
   _<=∑r∈XZ H,(eP (((r:Z)-c)*y)).re:=by
     refine Xn λr hr=>?_;rw[J7];have k:r< H:=XU hr;have l:|(r:Z)-c|<=(H:Z)/2:=(by dsimp only[c];have m:(0:Z)<=(r:Z):=VO r;have n:(r:Z)+1<=(H:Z):=(by exact_mod_cast (O:r+1<=H));rw[abs_le];constructor <;> linarith);have o:π< 3.15:=Real.pi_lt_d2;have p:0< π:=Wg;have q:|2*π*(((r:Z)-c)*y)|<=2/5:=by
      rw[Xc,Xc,Xc,Xb (a:=(2:Z)) X5,Xb (a:=π) (W5 p)]
      calc
       2*π*(|(r:Z)-c| *|y|)<= 2*3.15*(((H:Z)/2)*(101/(800*(H:Z)))):=by
         have s:|(r:Z)-c| *|y|<=((H:Z)/2)*(101/(800*(H:Z))):=W1 l d (abs_nonneg y) G;have t:2*π<=2*3.15:=K;exact W1 t s G G
       _=3.15*101/800:=X7
       _<=2/5:=X5
     have u:(2*π*(((r:Z)-c)*y))^2<=(2/5:Z)^2:=(by rw[<-sq_abs];exact W0 (abs_nonneg _) q 2);have v:=Real.one_sub_sq_div_two_le_cos (x:=2*π*(((r:Z)-c)*y));linarith
 have w:(23/25:Z)*(H:Z)<=‖∑r∈XZ H,eP ((r:Z)*x)‖:=(by rw[f];exact W4 i (WG _));unfold fK;rw[WY e];have u:((23/25:Z)*(H:Z))^2<=‖∑r∈XZ H,eP ((r:Z)*x)‖^2:=W0 G w 2;nlinarith
private lemma Qf {M:Nat}(a:1<=M):∑j∈Icc 1 M,((j:Z))⁻¹<=1+log (M:Z):=by
 induction M with
 | zero=>omega
 | succ M ih =>
  by_cases k:M=0
  ·subst k;simp
  ·have b:1<=M:=O;have c:Icc 1 (M+1)=insert (M+1) (Icc 1 M):=(by ext x;simp only[XG,XH];omega);rw[c,sum_insert (by simp)];have d:(((M+1:Nat):Z))⁻¹<=log ((M+1:Nat):Z)-log (M:Z):=(by have e:(0:Z)< (M:Z):=X1 b;have f:(0:Z)< ((M+1:Nat):Z):=G;have g:=Real.add_one_le_exp (-(((M+1:Nat):Z))⁻¹);have h:(M:Z)/((M+1:Nat):Z)<=Real.exp (-(((M+1:Nat):Z))⁻¹):=(by have:(M:Z)/((M+1:Nat):Z)=-(((M+1:Nat):Z))⁻¹+1:=(by push_cast;field_simp;ring);rw[this];exact g);have i:=Wc (div_pos e f) h;rw[Real.log_div (Xa e) (Xa f),Real.log_exp]at i;linarith);linarith [ih b]
private lemma Qg (T:X0 Nat) (a:∀t∈T,1<=t):∑t∈T,((t:Z))⁻¹<=∑j∈Icc 1 T.card,((j:Z))⁻¹:=by
 let e:=T.orderEmbOfFin rfl;have b:∀i:Fin T.card,i.1+1<=e i:=by
  intro ⟨i,hi⟩
  induction i with
  | zero =>
   exact a (e ⟨0,hi⟩) (WS T rfl ⟨0,hi⟩)
  | succ i ih =>
   have c:e ⟨i,O⟩< e ⟨i+1,hi⟩:=e.strictMono (show (⟨i,O⟩:Fin T.card)< ⟨i+1,hi⟩ by simp);have d:i+1<=e ⟨i,O⟩:=ih O;change (i+1)+1<=e ⟨i+1,hi⟩;omega
 have f:∑t∈T,((t:Z))⁻¹=∑i:Fin T.card,((e i:Z))⁻¹:=by
  symm;refine Xy (λi _=>e i) (λi _=>WS T rfl i)
   (λi1 _ i2 _ h=>e.injective h) ?_ (λ_ _=>rfl)
  intro t n;have g:=Finset.range_orderEmbOfFin T rfl;have k:t∈Set.range e:=(by rw[g];exact n);obtain ⟨i,rfl⟩:=k;exact ⟨i,mem_univ i,rfl⟩
 have l:∑j∈Icc 1 T.card,((j:Z))⁻¹=∑i:Fin T.card,(((i.1+1:Nat):Z))⁻¹:=by
  symm;refine Xy (λi _=>i.1+1) (λi _=>XN ⟨O,O⟩)
   (λi1 _ i2 _ h=>Fin.ext O) ?_ (λ_ _=>rfl)
  intro j o;have m:=XM o;exact ⟨⟨j-1,O⟩,mem_univ _,by change (j-1)+1=j;omega⟩
 rw[f,l];refine Xn λi _=>?_;exact inv_anti₀ G (by exact_mod_cast b i)
private lemma Qh {t:Z}(a:0<=t) (b:t<=1/2):2*t<=sin (π*t):=by have c:0< π:=Wg;have h:=Real.mul_le_sin (x:=π*t) G X6;have d:2/π*(π*t)=2*t:=X7;rwa[d]at h
private lemma Qi {t:Z} (ht0:0< t) (ht1:t< 1):0< sin (π*t):=Real.sin_pos_of_pos_of_lt_pi (mul_pos Wg ht0) (by nlinarith [Wg])
private lemma Qj {δ:Z}(a:0< δ) (b:δ< 1):(eP δ-1)⁻¹=-(1/2:ℂ)-(XX/2)*(((cos (π*δ)/sin (π*δ)):Z):ℂ):=by
 set s:=sin (π*δ);set c:=cos (π*δ);have d:0< s:=Qi a b;have e:s≠0:=Xa d;have f:(eP δ-1)*(-(1/2:ℂ)-(XX/2)*((c/s:Z):ℂ))=1:=by
  have g:eP δ=(cos (2*π*δ):ℂ)+(sin (2*π*δ):ℂ)*XX:=(by unfold eP;exact Complex.exp_ofReal_mul_I (2*π*δ));have h:cos (2*π*δ)=c^2-s^2:=(by rw[(E:2*π*δ=2*(π*δ)),Real.cos_two_mul']);have i:sin (2*π*δ)=2*s*c:=(by rw[(E:2*π*δ=2*(π*δ)),Real.sin_two_mul]);have j:s^2+c^2=1:=Wo (π*δ);rw[g];apply Complex.ext
  ·simp only[Ws,Ww,Complex.add_re,Wp,Wy,WA,WB,Wq,Wt,Wx,Complex.add_im,Wz,WC,WD,WE,WF];rw[h,i];field_simp;nlinarith
  ·simp only[Wt,Ww,Complex.add_re,Wp,Wy,WA,WB,Wq,Ws,Wx,Complex.add_im,Wz,WC,WD,WE,WF];rw[h,i];have:(c^2-s^2+(2*s*c*0-0*1)-1)*(-(0/2)-(0/2*0+1/2*(c/s))) +(0+(2*s*c*1+0*0)-0)*(-(1/2)-(0/2*(c/s)-1/2*0)) =((c^2-s^2-1)*(-c)-2*s^2*c)/(2*s):=X8;rw[this,div_eq_zero_iff];left;have k:(c^2-s^2-1)*(-c)-2*s^2*c=-c*(s^2+c^2-1):=E;rw[k,j];ring
 exact inv_eq_of_mul_eq_one_right f
private lemma Qk {δ:Z}(a:0< δ) (b:δ< 1):‖(eP δ-1)⁻¹‖=(2*sin (π*δ))⁻¹:=by set s:=sin (π*δ);set c:=cos (π*δ);have d:0< s:=Qi a b;have e:s≠0:=Xa d;have f:‖(eP δ-1)⁻¹‖^2=((2*s)⁻¹)^2:=(by rw[Qj a b,<-Wv,Complex.normSq_apply];simp only[Ww,WE,WC,Wy,Ws,WA,Wp,WB,Wq,Wx,WF,WD,Wz,Wt];change (-(1/2)-(0/2*(c/s)-1/2*0))*(-(1/2)-(0/2*(c/s)-1/2*0)) +(-(0/2)-(0/2*0+1/2*(c/s)))*(-(0/2)-(0/2*0+1/2*(c/s)))=((2*s)⁻¹)^2;have g:s^2+c^2=1:=Wo (π*δ);field_simp;nlinarith);have h:0<=‖(eP δ-1)⁻¹‖:=norm_nonneg _;have i:0<=(2*s)⁻¹:=G;nlinarith
private lemma Ql {a b:Z}(c:0< a) (d:a<=b) (e:b< 1):cos (π*b)/sin (π*b)<=cos (π*a)/sin (π*a):=by
 have f:0< sin (π*a):=Qi c (W2 d e);have g:0< sin (π*b):=Qi (W3 c d) e;rw[WZ g f];have h:cos (π*a)*sin (π*b) -cos (π*b)*sin (π*a)=sin (π*(b-a)):=(by rw[(E:π*(b-a)=π*b-π*a),Real.sin_sub];ring);have i:0<=sin (π*(b-a)):=Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (W5 Wg) K)
   (by nlinarith [Wg])
 linarith
private lemma Qm (a u:Nat->ℂ):∀M:Nat,1<=M->∑n∈XZ M,(a (n+1)-a n)*u n=a M*u (M-1)-a 0*u 0+∑n∈XZ (M-1),a (n+1)*(u n-u (n+1)):=by
 intro M
 induction M with
 | zero=>intro h;omega
 | succ M ih =>
  intro _;by_cases f:M=0
  ·subst f;simp;ring
  ·have b:1<=M:=O;rw[Xk,ih b];have c:M+1-1=M:=O;rw[c];have d:XZ M=insert (M-1) (XZ (M-1)):=(by ext x;simp only[mem_range,XH];omega);rw[d,sum_insert (by simp)];have e:M-1+1=M:=O;rw[e];ring
private lemma Qn {N:Nat}{g:Nat->Z}{lam:Z}(a:0< lam) (b:lam<=1/2) (c:∀n,n+1< N-1->g (n+2)-g (n+1)<=g (n+1)-g n) (hlo:∀n,n< N-1->lam<=g (n+1)-g n) (hhi:∀n,n< N-1->g (n+1)-g n<=1-lam):‖∑n∈XZ N,eP (g n)‖<=1+1/(2*lam)+(if N<=1 then 0 else (1/2:Z)*(cos (π*(g (N-1)-g (N-2)))/sin (π*(g (N-1)-g (N-2)))-cos (π*(g 1-g 0))/sin (π*(g 1-g 0)))):=by
 by_cases L:N<=1
 ·simp only[L,↓reduceIte,add_zero]
  have d:‖∑n∈XZ N,eP (g n)‖<=(N:Z):=by
   calc ‖∑n∈XZ N,eP (g n)‖<=∑n∈XZ N,‖eP (g n)‖:=Xd _ _
    _=∑ _n∈XZ N,(1:Z):=XY λn _=>J0 _
    _=(N:Z):=by simp
  have:(N:Z)<=1:=(by exact_mod_cast L);have:0<=1/(2*lam):=G;linarith
 ·simp only[L,↓reduceIte]
  set M:=N-1;have e:1<=M:=O;have f:N=M+1:=O;set δ:Nat->Z:=λn=>g (n+1)-g n;set u:Nat->ℂ:=λn=>(eP (δ n)-1)⁻¹;have hδ_pos:∀n< M,0< δ n/\δ n< 1:=λn Q=>by
   have:=hlo n Q;have:=hhi n Q;constructor <;> linarith
  have i:∀n< M,eP (δ n)-1≠0:=λn Q h0=>by
   have j:=Qk (hδ_pos n Q).1 (hδ_pos n Q).2;rw[h0,inv_zero,norm_zero]at j;have k:=Qi (hδ_pos n Q).1 (hδ_pos n Q).2;have:(0:Z)< (2*sin (π*δ n))⁻¹:=G;linarith
  have l:∀n< M,eP (g n)=(eP (g (n+1))-eP (g n))*u n:=(by intro n Q;have m:eP (g (n+1))=eP (g n)*eP (δ n):=(by rw[<-J1];congr 1;dsimp only[δ];ring);dsimp only[u];rw[m,(E:eP (g n)*eP (δ n)-eP (g n)=eP (g n)*(eP (δ n)-1)),W7,mul_inv_cancel₀ (i n Q),mul_one]);have o:∑n∈XZ N,eP (g n) =eP (g M)+∑n∈XZ M,(eP (g (n+1))-eP (g n))*u n:=(by rw[f,Xk,add_comm];congr 1;exact XY λn Q=>l n (XU Q));rw[o,Qm (λn=>eP (g n)) u M e];have p:∀n< M,‖u n‖<=1/(4*lam):=by
   intro n Q;dsimp only[u];rw[Qk (hδ_pos n Q).1 (hδ_pos n Q).2];have q:2*lam<=sin (π*δ n):=by
    by_cases P:δ n<=1/2
    ·exact W4 (Qh (W5 a) b)
      (W4 (by
       have r:=hlo n Q;exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Wg]) (by nlinarith [Wg]) (by nlinarith [Wg])) le_rfl)
    ·have s:sin (π*δ n)=sin (π*(1-δ n)):=(by rw[(E:π*(1-δ n)=π-π*δ n),Real.sin_pi_sub]);rw[s];have t:lam<=1-δ n:=(by have:=hhi n Q;linarith);have v:1-δ n<=1/2:=K;exact W4 K (Qh K v)
   rw[one_div,inv_le_inv₀ (by have:=Qi (hδ_pos n Q).1 (hδ_pos n Q).2;positivity) G];linarith
  have w:∀n< M-1,‖u n-u (n+1)‖ =(1/2:Z)*(cos (π*δ (n+1))/sin (π*δ (n+1)) -cos (π*δ n)/sin (π*δ n)):=(by intro n Q;dsimp only[u];rw[Qj (hδ_pos n O).1 (hδ_pos n O).2,Qj (hδ_pos (n+1) O).1 (hδ_pos (n+1) O).2];set H:=cos (π*δ (n+1))/sin (π*δ (n+1));set J:=cos (π*δ n)/sin (π*δ n);have x:(-(1/2:ℂ)-(XX/2)*(J:ℂ))-(-(1/2:ℂ)-(XX/2)*(H:ℂ)) =XX*(((1/2:Z)*(H-J):Z):ℂ):=(by push_cast;ring);rw[x,Xe,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs];have y:J<=H:=Ql (hδ_pos (n+1) O).1 (c n O) (hδ_pos n O).2;exact Xb K);have z:∑n∈XZ (M-1),‖eP (g (n+1))*(u n-u (n+1))‖ =(1/2:Z)*(cos (π*δ (M-1))/sin (π*δ (M-1)) -cos (π*δ 0)/sin (π*δ 0)):=(by have A:∑n∈XZ (M-1),‖eP (g (n+1))*(u n-u (n+1))‖ =∑n∈XZ (M-1),((1/2:Z)*(cos (π*δ (n+1))/sin (π*δ (n+1))) -(1/2:Z)*(cos (π*δ n)/sin (π*δ n))):=(by refine XY λn Q=>?_;rw[Xe,J0,one_mul,w n (XU Q)];ring);rw[A,sum_range_sub (λn=>(1/2:Z)*(cos (π*δ n)/sin (π*δ n))) (M-1)];ring);have B:M-1+1=M:=O;have C:M-1=N-2:=O
  calc
   ‖eP (g M)+(eP (g M)*u (M-1)-eP (g 0)*u 0+∑n∈XZ (M-1),eP (g (n+1))*(u n-u (n+1)))‖<= ‖eP (g M)‖+‖eP (g M)*u (M-1)-eP (g 0)*u 0+∑n∈XZ (M-1),eP (g (n+1))*(u n-u (n+1))‖:=norm_add_le _ _
   _<=1+(‖eP (g M)*u (M-1)‖+‖eP (g 0)*u 0‖+∑n∈XZ (M-1),‖eP (g (n+1))*(u n-u (n+1))‖):=by
     rw[J0];have r:=norm_add_le (eP (g M)*u (M-1)-eP (g 0)*u 0)
      (∑n∈XZ (M-1),eP (g (n+1))*(u n-u (n+1)))
     have D:=norm_sub_le (eP (g M)*u (M-1)) (eP (g 0)*u 0);have F:=Xd (XZ (M-1)) (λn=>eP (g (n+1))*(u n-u (n+1)));linarith
   _=1+‖u (M-1)‖+‖u 0‖ +(1/2:Z)*(cos (π*δ (M-1))/sin (π*δ (M-1)) -cos (π*δ 0)/sin (π*δ 0)):=by rw[Xe,J0,one_mul,Xe,J0,one_mul,z];ring
   _<=1+1/(4*lam)+1/(4*lam) +(1/2:Z)*(cos (π*δ (M-1))/sin (π*δ (M-1)) -cos (π*δ 0)/sin (π*δ 0)):=by have r:=p (M-1) O;have D:=p 0 O;linarith
   _=1+1/(2*lam) +(1/2:Z)*(cos (π*(g (N-1)-g (N-2)))/sin (π*(g (N-1)-g (N-2))) -cos (π*(g 1-g 0))/sin (π*(g 1-g 0))):=by dsimp only[δ];rw[B,C];have r:1/(4*lam)+1/(4*lam)=1/(2*lam):=X8;linarith
private lemma Qo {N:Nat}{g:Nat->Z}{lam:Z}(a:0< lam) (b:lam<=1/2) (c:∀n,n+1< N-1->g (n+2)-g (n+1)<=g (n+1)-g n) (hlo:∀n,n< N-1->lam<=g (n+1)-g n) (hhi:∀n,n< N-1->g (n+1)-g n<=1/2):‖∑n∈XZ N,eP (g n)‖<=3/(4*lam)+1:=by
 have d:=Qn a b c hlo (λn hn=>by have:=hhi n hn;linarith);by_cases u:N<=1
 ·simp only[u,↓reduceIte,add_zero]at d;have:1/(2*lam)<=3/(4*lam):=(by have:0< lam:=a;field_simp;linarith);linarith
 ·simp only[u,↓reduceIte]at d;have e:=hlo 0 O;have f:=hhi 0 O;have h:=hlo (N-2) O;have i:=hhi (N-2) O;have j:N-2+1=N-1:=O;rw[j]at h i;have k:0<=cos (π*(g 1-g 0))/sin (π*(g 1-g 0)):=(by have l:0< sin (π*(g 1-g 0)):=Qi K K;have m:0<=cos (π*(g 1-g 0)):=Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Wg],by nlinarith [Wg]⟩;exact div_nonneg m (W5 l));have o:cos (π*(g (N-1)-g (N-2)))/sin (π*(g (N-1)-g (N-2))) <=1/(2*lam):=(by have p:=Ql a h K;have q:cos (π*lam)/sin (π*lam)<=1/(2*lam):=(by have l:0< sin (π*lam):=Qi a K;have r:=Qh (W5 a) b;have s:cos (π*lam)<=1:=Real.cos_le_one _;rw[WZ l G];nlinarith);linarith);have t:1+1/(2*lam)+(1/2:Z)*(1/(2*lam))=3/(4*lam)+1:=X8;linarith
private lemma Qp {N:Nat}{g:Nat->Z}{lam:Z}(a:0< lam) (b:lam<=1/2) (c:∀n,n+1< N-1->g (n+2)-g (n+1)<=g (n+1)-g n) (hlo:∀n,n< N-1->lam<=g (n+1)-g n) (hhi:∀n,n< N-1->g (n+1)-g n<=1-lam):‖∑n∈XZ N,eP (g n)‖<=1/lam+1:=by
 have d:=Qn a b c hlo hhi;by_cases u:N<=1
 ·simp only[u,↓reduceIte,add_zero]at d;have:1/(2*lam)<=1/lam:=(by field_simp;linarith);linarith
 ·simp only[u,↓reduceIte]at d;have e:=hlo 0 O;have f:=hhi 0 O;have h:=hlo (N-2) O;have i:=hhi (N-2) O;have j:N-2+1=N-1:=O;rw[j]at h i;have k:cos (π*lam)/sin (π*lam)<=1/(2*lam):=(by have l:0< sin (π*lam):=Qi a K;have m:=Qh (W5 a) b;have o:cos (π*lam)<=1:=Real.cos_le_one _;rw[WZ l G];nlinarith);have p:cos (π*(g (N-1)-g (N-2)))/sin (π*(g (N-1)-g (N-2))) <=1/(2*lam):=W4 (Ql a h K) k;have q:-(1/(2*lam))<=cos (π*(g 1-g 0))/sin (π*(g 1-g 0)):=(by have r:=Ql (K:0< g 1-g 0) f (K:1-lam< 1);have s:cos (π*(1-lam))/sin (π*(1-lam)) = -(cos (π*lam)/sin (π*lam)):=(by rw[(E:π*(1-lam)=π-π*lam),Real.cos_pi_sub,Real.sin_pi_sub,neg_div]);linarith);have t:1+1/(2*lam)+(1/2:Z)*(1/(2*lam)-(-(1/(2*lam))))=1/lam+1:=X8;linarith
private lemma Qq {S:X0 Nat}(d:S.Nonempty) (e:∀a∈S,∀b∈S,∀c,a<=c->c<=b->c∈S):S=(XZ (S.max' d-S.min' d+1)).image (λi=>S.min' d+i):=by
 have f:S.min' d<=S.max' d:=S.min'_le _ (S.max'_mem d);ext x;simp only[mem_image,mem_range];constructor
 ·intro g;have hlo:=S.min'_le x g;have hhi:=S.le_max' x g;exact ⟨x-S.min' d,O,O⟩
 ·rintro ⟨i,hi,rfl⟩
  exact e (S.min' d) (S.min'_mem d) (S.max' d) (S.max'_mem d) (S.min' d+i) O O
private lemma Qr {M:Nat}{g:Nat->Z}{η:Z}{s:ℤ}{S:X0 Nat}(hη_pos:0< η) (hη_le:η<=1/2) (d:∀n∈S,n< M) (e:∀a∈S,∀b∈S,∀c,a<=c->c<=b->c∈S) (f:∀n,n+1< M->(g (n+2)-g (n+1))<=(g (n+1)-g n)) (hlo:∀n∈S,η<=(g (n+1)-g n)-(s:Z)) (hhi:∀n∈S,(g (n+1)-g n)-(s:Z)<=1-η):‖∑n∈S,eP (g n)‖<=1/η+1:=by
 by_cases t:S.Nonempty
 ·rw[Qq t e]
  set a:=S.min' t;set r:=S.max' t-a+1;rw[sum_image (λi1 _ i2 _ h=>O)];have k:∑i∈XZ r,eP (g (a+i)) =∑i∈XZ r,eP (g (a+i)-(s:Z)*(i:Z)):=by
   refine XY λi _=>?_;have l:g (a+i)=(g (a+i)-(s:Z)*(i:Z))+(((s*(i:ℤ)):ℤ):Z):=by push_cast;ring
   conv_lhs=>rw[l]
   exact J6 _ _
  have m:∀j,(g (a+(j+1))-(s:Z)*((j+1:Nat):Z)) -(g (a+j)-(s:Z)*(j:Z))=(g (a+j+1)-g (a+j))-(s:Z):=λj=>by
   push_cast;rw[(O:a+(j+1)=a+j+1)];ring
  have o:∀i,i< r->a+i∈S:=λi u=>by
   rw[Qq t e];exact mem_image.mpr ⟨i,XV u,rfl⟩
  rw[k];refine Qp hη_pos hη_le ?_ ?_ ?_
  ·intro i u;have p:S.max' t< M:=d _ (S.max'_mem t);have l:=f (a+i) O;rw[m (i+1),m i,(O:a+(i+1)=a+i+1)];have q:a+i+1+1=a+i+2:=O;rw[q];linarith
  ·intro i u;rw[m i];exact hlo (a+i) (o i O)
  ·intro i u;rw[m i];exact hhi (a+i) (o i O)
 ·rw[Xi.mp t,sum_empty,norm_zero];positivity
private lemma Qs {N:Nat}{g:Nat->Z}{lam2 D:Z}(e:0< lam2) (i:lam2<=1/4) (j:0<=D) (l:∀n,n+1< N-1->lam2<=(g (n+1)-g n)-(g (n+2)-g (n+1))) (m:2<=N->(g 1-g 0)-(g (N-1)-g (N-2))<=D):‖∑n∈XZ N,eP (g n)‖<=6*(D+3)/sqrt lam2:=by
 have o:0< sqrt lam2:=Wl.mpr e;have p:sqrt lam2<=1/2:=(by rw[(X5:(1/2:Z)=sqrt (1/4))];exact Wi i);by_cases b5:N<=1
 ·have q:‖∑n∈XZ N,eP (g n)‖<=(N:Z):=by
   calc ‖∑n∈XZ N,eP (g n)‖<=∑n∈XZ N,‖eP (g n)‖:=Xd _ _
    _=∑ _n∈XZ N,(1:Z):=XY λn _=>J0 _
    _=(N:Z):=by simp
  have r:(N:Z)<=1:=(by exact_mod_cast b5);have u:(1:Z)<=6*(D+3)/sqrt lam2:=(by rw[WY o];linarith);linarith
 ·set M:=N-1
  have v:1<=M:=O;have w:N=M+1:=O;set δ:Nat->Z:=λn=>g (n+1)-g n;have hδ_anti:∀a b,a<=b->b< M->δ b+((b-a:Nat):Z)*lam2<=δ a:=by
   intro a b ac b7;obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le ac
   induction d with
   | zero=>simp
   | succ d ih =>
    have u:=ih O O;have y:lam2<=δ (a+d)-δ (a+d+1):=l (a+d) O;have z:a+(d+1)-a=d+1:=O;have A:a+d-a=d:=O;rw[z,(O:a+(d+1)=a+d+1)];rw[A]at u;push_cast;linarith
  have hδ_dec:∀a b,a<=b->b< M->δ b<=δ a:=λa b ac b7=>by
   have:=hδ_anti a b ac b7;have:0<=((b-a:Nat):Z)*lam2:=G;linarith
  have B:∀n,n+1< M->(g (n+2)-g (n+1))<=(g (n+1)-g n):=λn hn=>by
   have:=l n hn;linarith
  set η:=sqrt lam2;set b3:ℤ:=⌊δ (M-1)+1/2⌋;set b4:ℤ:=⌊δ 0+1/2⌋;have H:b3<=b4:=WI (by have:=hδ_dec 0 (M-1) O O;linarith);have I:∑n∈XZ N,eP (g n)=eP (g M)+∑n∈XZ M,eP (g n):=(by rw[w,Xk,add_comm]);have J:∑n∈XZ M,eP (g n) =∑k∈Icc b3 b4,∑n∈(XZ M).filter (λn=>⌊δ n+1/2⌋=k),eP (g n):=by
   symm;exact Xx (s:=XZ M) (t:=Icc b3 b4)
    (g:=λn=>⌊δ n+1/2⌋) (f:=λn=>eP (g n))
    (λn hn=>by
     have P:=XU hn;exact XN ⟨WI (by have:=hδ_dec n (M-1) O O;linarith),WI (by have:=hδ_dec 0 n O O;linarith)⟩)
  have Q:∀k∈Icc b3 b4,‖∑n∈(XZ M).filter (λn=>⌊δ n+1/2⌋=k),eP (g n)‖<=6/η:=by
   intro k _;set F:=(XZ M).filter (λn=>⌊δ n+1/2⌋=k);set L:=F.filter (λn=>(k:Z)+η<=δ n);set C:=F.filter (λn=>(k:Z)-η< δ n/\δ n< (k:Z)+η);set R:=F.filter (λn=>δ n<=(k:Z)-η);have S:∑n∈F,eP (g n) =(∑n∈L,eP (g n))+(∑n∈C,eP (g n))+∑n∈R,eP (g n):=by
    have T:Disjoint L C:=XA.mpr λ_ _ u y=>K;have U:Disjoint (L ∪ C) R:=by
     rw[XB];intro n u y;rcases Xm.mp u with hL|hC
     ·have:=(XI hL).2;have:=(XI y).2;linarith
     ·have:=(XI hC).2;have:=(XI y).2;linarith
    have V:L ∪ C ∪ R=F:=by
     ext n;simp only[Xm,XE,L,C,R];constructor
     ·rintro ((h|h)|h) <;> exact h.1
     ·intro b8
      by_cases u:(k:Z)+η<=δ n
      ·exact Or.inl (Or.inl ⟨b8,u⟩)
      ·by_cases y:δ n<=(k:Z)-η
       ·exact Or.inr ⟨b8,y⟩
       ·exact Or.inl (Or.inr ⟨b8,K,K⟩)
    rw[<-V,sum_union U,sum_union T]
   have W:∀a∈F,∀b∈F,∀c,a<=c->c<=b->c∈F:=(by intro a b9 b b7 c ba bb;have X:=XI b9;have Y:=XI b7;have a0:c< M:=W2 bb (XU Y.1);have a1:=hδ_dec a c ba a0;have a2:=hδ_dec c b bb (XU Y.1);have a3:⌊δ c+1/2⌋=k:=(by have u:k<=⌊δ c+1/2⌋:=(by rw[<-Y.2];exact WI K);have y:⌊δ c+1/2⌋<=k:=(by rw[<-X.2];exact WI K);omega);exact XJ ⟨XV a0,a3⟩);have a4:‖∑n∈L,eP (g n)‖<=1/η+1:=Qr (M:=M) (s:=k) o p
     (λ_ hn=>XU (XI (XI hn).1).1)
     (λa b9 b b7 c ba bb=>by
      have a5:=XI b9;have a6:=XI b7;have a7:=hδ_dec c b bb (XU (XI a6.1).1);exact XJ ⟨W a a5.1 b a6.1 c ba bb,K⟩)
     B
     (λn hn=>by have:=(XI hn).2;dsimp only[δ]at this;linarith)
     (λn hn=>by
      have a3:⌊δ n+1/2⌋=k:=(XI (XI hn).1).2;have a8:δ n+1/2< (k:Z)+1:=(by have:=WO (δ n+1/2);rw[a3]at this;exact_mod_cast this);dsimp only[δ]at a8;linarith)
   have a9:‖∑n∈R,eP (g n)‖<=1/η+1:=Qr (M:=M) (s:=k-1) o p
     (λ_ hn=>XU (XI (XI hn).1).1)
     (λa b9 b b7 c ba bb=>by
      have a5:=XI b9;have a6:=XI b7;have a0:c< M:=W2 bb (XU (XI a6.1).1);have a7:=hδ_dec a c ba a0;exact XJ ⟨W a a5.1 b a6.1 c ba bb,K⟩)
     B
     (λn hn=>by
      have a3:⌊δ n+1/2⌋=k:=(XI (XI hn).1).2;have aa:(k:Z)<=δ n+1/2:=(by have:=Int.floor_le (δ n+1/2);rw[a3]at this;exact this);dsimp only[δ]at aa;push_cast;linarith)
     (λn hn=>by have:=(XI hn).2;dsimp only[δ]at this;push_cast;linarith)
   have ab:‖∑n∈C,eP (g n)‖<=2/η+1:=by
    by_cases b6:C.Nonempty
    ·set a:=C.min' b6
     set b:=C.max' b6;have ac:a<=b:=C.min'_le b (C.max'_mem b6);have ad:b< M:=XU (XI (XI (C.max'_mem b6)).1).1;have ae:=(XI (C.min'_mem b6)).2;have af:=(XI (C.max'_mem b6)).2;have ag:=hδ_anti a b ac ad;have ah:((b-a:Nat):Z)<=2/η:=(by have u:((b-a:Nat):Z)*lam2< 2*η:=K;have y:lam2=η*η:=(Real.mul_self_sqrt (W5 e)).symm;rw[y]at u;have z:((b-a:Nat):Z)*η< 2:=X6;rw[WY o];linarith);have ai:(C.card:Z)<=2/η+1:=by have aj:C⊆Icc a b:=λx hx=>XN ⟨C.min'_le x hx,C.le_max' x hx⟩;have ak:C.card<=b-a+1:=(by have:=Xu aj;rw[VN]at this;omega);have al:(C.card:Z)<=((b-a:Nat):Z)+1:=(by exact_mod_cast ak);linarith
     calc ‖∑n∈C,eP (g n)‖<=∑n∈C,‖eP (g n)‖:=Xd _ _
      _=(C.card:Z):=by rw[XY λ_ _=>J0 _];simp
      _<=2/η+1:=ai
    ·rw[Xi.mp b6,sum_empty,norm_zero];positivity
   have am:(3:Z)<=2/η:=(by rw[WY o];linarith);have an:‖∑n∈F,eP (g n)‖ <=‖∑n∈L,eP (g n)‖+‖∑n∈C,eP (g n)‖+‖∑n∈R,eP (g n)‖:=(by rw[S];have u:=norm_add_le ((∑n∈L,eP (g n))+∑n∈C,eP (g n)) (∑n∈R,eP (g n));have y:=norm_add_le (∑n∈L,eP (g n)) (∑n∈C,eP (g n));linarith);have ao:1/η+2/η+1/η+2/η=6/η:=E;linarith
  have ap:((Icc b3 b4).card:Z)<=D+2:=(by have u:(b4:Z)<=δ 0+1/2:=Int.floor_le _;have y:δ (M-1)+1/2-1< (b3:Z):=(by have:=WO (δ (M-1)+1/2);linarith);have aq:δ 0-δ (M-1)<=D:=(by have ar:=m O;dsimp only[δ];have as:M-1+1=N-1:=O;have au:M-1=N-2:=O;rw[as,au];exact ar);have av:((Icc b3 b4).card:Z)=(b4:Z)-(b3:Z)+1:=(by rw[Int.card_Icc];have aw:0<=b4+1-b3:=O;have:((b4+1-b3).toNat:ℤ)=b4+1-b3:=WL aw;have ax:(((b4+1-b3).toNat:ℤ):Z)=((b4+1-b3:ℤ):Z):=(by rw[this]);push_cast at ax;linarith);linarith);have ay:(1:Z)<=6/η:=(by rw[WY o];linarith);have az:‖∑n∈XZ N,eP (g n)‖ <=1+∑k∈Icc b3 b4,‖∑n∈(XZ M).filter (λn=>⌊δ n+1/2⌋=k),eP (g n)‖:=(by rw[I,J];have u:=norm_add_le (eP (g M)) (∑k∈Icc b3 b4,∑n∈(XZ M).filter (λn=>⌊δ n+1/2⌋=k),eP (g n));have y:=Xd (Icc b3 b4) (λk=>∑n∈(XZ M).filter (λn=>⌊δ n+1/2⌋=k),eP (g n));rw[J0]at u;linarith);have b0:∑k∈Icc b3 b4,‖∑n∈(XZ M).filter (λn=>⌊δ n+1/2⌋=k),eP (g n)‖ <=((Icc b3 b4).card:Z)*(6/η):=by
   calc _<=∑ _k∈Icc b3 b4,(6/η):=Xn Q
    _=((Icc b3 b4).card:Z)*(6/η):=by rw[Xq,Xs]
  have b1:((Icc b3 b4).card:Z)*(6/η)<=(D+2)*(6/η):=WU ap G;have b2:(D+2)*(6/η)+6/η=6*(D+3)/η:=E;linarith
private lemma Qt {a N Q:Nat}(b:1<=Q) (c:Q<=N) (g:Nat->Z):‖∑n∈XZ N,eP (g (a+n))‖^2<=((N+Q:Z)/(Q:Z))*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖):=by
 have d:(0:Z)< (Q:Z):=X1;let z:ℤ->ℂ:=λj=>if 0<=j/\j< (N:ℤ) then eP (g (a+j.toNat)) else 0;set I:X0 ℤ:=Ico (-(Q:ℤ)+1) (N:ℤ);have e:(I.card:Z)<=(N+Q:Z):=(by have:I.card=((N:ℤ)-(-(Q:ℤ)+1)).toNat:=Int.card_Ico _ _;rw[this];have i:((N:ℤ)-(-(Q:ℤ)+1)).toNat<=N+Q:=O;exact_mod_cast i);have k:∀q∈XZ Q,∑m∈I,z (m+(q:ℤ))=∑n∈XZ N,eP (g (a+n)):=by
  intro q af;have l:=XU af;have o:∑m∈I,z (m+(q:ℤ))=∑m∈I.filter (λm=>0<=m+(q:ℤ)/\m+(q:ℤ)< (N:ℤ)),eP (g (a+(m+(q:ℤ)).toNat)):=by
   rw[<-sum_filter_add_sum_filter_not I (λm=>0<=m+(q:ℤ)/\m+(q:ℤ)< (N:ℤ))];have u:∑m∈I.filter (λm=>¬ (0<=m+(q:ℤ)/\m+(q:ℤ)< (N:ℤ))),z (m+(q:ℤ))=0:=sum_eq_zero λm ag=>by dsimp only[z];rw[if_neg (XI ag).2]
   rw[u,add_zero];exact XY λm ag=>by dsimp only[z];rw[if_pos (XI ag).2]
  rw[o];refine Xy (λm _=>(m+(q:ℤ)).toNat) ?_ ?_ ?_ (λ_ _=>rfl)
  ·intro m ag;have v:=(XI ag).2;exact XV O
  ·intro ah ai aj ak heq;have i:=(XI ai).2;have w:=(XI ak).2;omega
  ·intro n al;have x:=XU al;refine ⟨(n:ℤ)-(q:ℤ),XJ ⟨XR ⟨O,O⟩,O,O⟩,O⟩
 have y:(Q:ℂ)*∑n∈XZ N,eP (g (a+n))=∑m∈I,∑q∈XZ Q,z (m+(q:ℤ)):=(by rw[sum_comm];have i:=XY k;rw[i,Xq,Xt,Xs]);have A:(Q:Z)^2*‖∑n∈XZ N,eP (g (a+n))‖^2 <=(I.card:Z)*∑m∈I,‖∑q∈XZ Q,z (m+(q:ℤ))‖^2:=by
  have i:(Q:Z)*‖∑n∈XZ N,eP (g (a+n))‖<=∑m∈I,1*‖∑q∈XZ Q,z (m+(q:ℤ))‖:=(by have B:=Xh norm y;rw[Xe,Complex.norm_natCast]at B;rw[B];simpa using Xd I (λm=>∑q∈XZ Q,z (m+(q:ℤ))));have w:((Q:Z)*‖∑n∈XZ N,eP (g (a+n))‖)^2 <=(∑m∈I,(1:Z)^2)*∑m∈I,‖∑q∈XZ Q,z (m+(q:ℤ))‖^2:=W4 (W0 G i 2)
    (Finset.sum_mul_sq_le_sq_mul_sq I (λ_=>(1:Z)) (λm=>‖∑q∈XZ Q,z (m+(q:ℤ))‖))
  simpa[mul_pow] using w
 have C:∑m∈I,‖∑q∈XZ Q,z (m+(q:ℤ))‖^2 =∑am∈XZ Q,∑ao∈XZ Q,(∑m∈I,z (m+(am:ℤ))*(XW) (z (m+(ao:ℤ)))).re:=by
  calc ∑m∈I,‖∑q∈XZ Q,z (m+(q:ℤ))‖^2= ∑m∈I,((∑am∈XZ Q,z (m+(am:ℤ)))*(XW) (∑ao∈XZ Q,z (m+(ao:ℤ)))).re:=XY λm _=>J9 _
   _=∑m∈I,∑am∈XZ Q,∑ao∈XZ Q,(z (m+(am:ℤ))*(XW) (z (m+(ao:ℤ)))).re:=by refine XY λm _=>?_;rw[map_sum,XC,Wr];exact XY λam _=>Wr _ _
   _=∑am∈XZ Q,∑ao∈XZ Q,∑m∈I,(z (m+(am:ℤ))*(XW) (z (m+(ao:ℤ)))).re:=by rw[sum_comm];exact XY λam _=>sum_comm
   _=∑am∈XZ Q,∑ao∈XZ Q,(∑m∈I,z (m+(am:ℤ))*(XW) (z (m+(ao:ℤ)))).re:=by exact XY λam _=>XY λao _=>(Wr _ _).symm
 have D:∀am∈XZ Q,∀ao∈XZ Q,ao<=am ->∑m∈I,z (m+(am:ℤ))*(XW) (z (m+(ao:ℤ))) =∑n∈XZ (N-(am-ao)),eP (g (a+n+(am-ao))-g (a+n)):=by
  intro am an ao ap aq;have F:=XU an;have H:=XU ap;set r:=am-ao;have o:∑m∈I,z (m+(am:ℤ))*(XW) (z (m+(ao:ℤ))) =∑m∈I.filter (λm=>0<=m+(ao:ℤ)/\m+(am:ℤ)< (N:ℤ)),eP (g (a+(m+(am:ℤ)).toNat)-g (a+(m+(ao:ℤ)).toNat)):=by
   rw[<-sum_filter_add_sum_filter_not I (λm=>0<=m+(ao:ℤ)/\m+(am:ℤ)< (N:ℤ))];have u:∑m∈I.filter (λm=>¬ (0<=m+(ao:ℤ)/\m+(am:ℤ)< (N:ℤ))),z (m+(am:ℤ))*(XW) (z (m+(ao:ℤ)))=0:=by
    refine sum_eq_zero λm ag=>?_;have J:=(XI ag).2;dsimp only[z];by_cases i:0<=m+(ao:ℤ)
    ·have w:¬ (m+(am:ℤ)< (N:ℤ)):=λhlt=>J ⟨i,hlt⟩;have L:¬ (0<=m+(am:ℤ)/\m+(am:ℤ)< (N:ℤ)):=λhc=>w hc.2;simp[L]
    ·have L:¬ (0<=m+(ao:ℤ)/\m+(ao:ℤ)< (N:ℤ)):=λhc=>i hc.1;simp[L]
   rw[u,add_zero];refine XY λm ag=>?_;have v:=(XI ag).2;dsimp only[z];rw[if_pos ⟨O,v.2⟩,if_pos ⟨v.1,O⟩,J4]
  rw[o];refine Xy (λm _=>(m+(ao:ℤ)).toNat) ?_ ?_ ?_ ?_
  ·intro m ag;have v:=(XI ag).2;exact XV O
  ·intro ah ai aj ak heq;have i:=(XI ai).2;have w:=(XI ak).2;omega
  ·intro n al;have x:=XU al;refine ⟨(n:ℤ)-(ao:ℤ),XJ ⟨XR ⟨O,O⟩,O,O⟩,O⟩
  ·intro m ag;have v:=(XI ag).2;congr 2;congr 1;omega
 have M:∀q∈XZ Q,(∑m∈I,z (m+(q:ℤ))*(XW) (z (m+(q:ℤ)))).re=(N:Z):=(by intro q af;rw[D q af q af le_rfl];simp only[Nat.sub_self,Nat.sub_zero,add_zero,sub_self,JZ,Xq,Xt,Xs,mul_one,WH]);have P:∀am∈XZ Q,∀ao∈XZ Q,(∑m∈I,z (m+(am:ℤ))*(XW) (z (m+(ao:ℤ)))).re =(∑m∈I,z (m+(ao:ℤ))*(XW) (z (m+(am:ℤ)))).re:=(by intro am _ ao _;have R:(XW) (∑m∈I,z (m+(am:ℤ))*(XW) (z (m+(ao:ℤ)))) =∑m∈I,z (m+(ao:ℤ))*(XW) (z (m+(am:ℤ))):=(by rw[map_sum];refine XY λm _=>?_;rw[map_mul,Complex.conj_conj,W6]);rw[<-R,Complex.conj_re]);have S:∑am∈XZ Q,∑ao∈XZ Q,(∑m∈I,z (m+(am:ℤ))*(XW) (z (m+(ao:ℤ)))).re <=(Q:Z)*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖):=by
  rw[<-WQ];set ac:=(XZ Q×ˢXZ Q).filter (λp=>p.1=p.2);set ad:=(XZ Q×ˢXZ Q).filter (λp=>p.2< p.1);set ae:=(XZ Q×ˢXZ Q).filter (λp=>p.1< p.2);have T:XZ Q×ˢXZ Q=ac ∪ ad ∪ ae:=by
   ext p;simp only[Xm,XE,ac,ad,ae];constructor
   ·intro ar
    rcases lt_trichotomy p.1 p.2 with h|h|h
    ·exact Or.inr ⟨ar,h⟩
    ·exact Or.inl (Or.inl ⟨ar,h⟩)
    ·exact Or.inl (Or.inr ⟨ar,h⟩)
   ·rintro ((h|h)|h) <;> exact h.1
  have U:Disjoint ac ad:=XA.mpr λ_ _ i w=>O;have V:Disjoint (ac ∪ ad) ae:=by
   rw[XB];intro p i w;rcases Xm.mp i with h|h
   ·have:=(XI h).2;have:=(XI w).2;omega
   ·have:=(XI h).2;have:=(XI w).2;omega
  rw[T,sum_union V,sum_union U];have W:∑p∈ac,(∑m∈I,z (m+(p.1:ℤ))*(XW) (z (m+(p.2:ℤ)))).re =(Q:Z)*(N:Z):=by
   have i:∑p∈ac,(∑m∈I,z (m+(p.1:ℤ))*(XW) (z (m+(p.2:ℤ)))).re =∑q∈XZ Q,(∑m∈I,z (m+(q:ℤ))*(XW) (z (m+(q:ℤ)))).re:=by
    refine Xy (λp _=>p.1) (λp ar=>(XK (XI ar).1).1)
     (λas au av aw h=>Prod.ext h (by have:=(XI au).2;have:=(XI aw).2;omega)) (λq af=>⟨(q,q),XJ ⟨XL ⟨af,af⟩,rfl⟩,rfl⟩) (λp ar=>by rw[(XI ar).2])
   rw[i,XY M,Xq,Xt,Xs]
  have X:∑p∈ae,(∑m∈I,z (m+(p.1:ℤ))*(XW) (z (m+(p.2:ℤ)))).re =∑p∈ad,(∑m∈I,z (m+(p.1:ℤ))*(XW) (z (m+(p.2:ℤ)))).re:=by
   refine Xy (λp _=>(p.2,p.1))
    (λp ar=>by
     have Y:=XI ar;have a0:=XK Y.1;exact XJ ⟨XL ⟨a0.2,a0.1⟩,Y.2⟩)
    (λas _ av _ h=>Prod.ext (Xh Prod.snd h) (Xh Prod.fst h))
    (λp ar=>by
     have Y:=XI ar;have a0:=XK Y.1;exact ⟨(p.2,p.1),XJ ⟨XL ⟨a0.2,a0.1⟩,Y.2⟩,rfl⟩)
    (λp ar=>by
     have a0:=XK (XI ar).1;exact P p.1 a0.1 p.2 a0.2)
  have a1:∑p∈ad,(∑m∈I,z (m+(p.1:ℤ))*(XW) (z (m+(p.2:ℤ)))).re <=(Q:Z)*∑r∈Ico 1 Q,‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖:=by
   have a2:=Xx (s:=ad) (t:=Ico 1 Q)
    (g:=λp:Nat × Nat=>p.1-p.2) (f:=λp:Nat × Nat=>(∑m∈I,z (m+(p.1:ℤ))*(XW) (z (m+(p.2:ℤ)))).re)
    (λp ar=>by
     have Y:=XI ar;have a0:=XK Y.1;have i:=XU a0.1;have w:=XU a0.2;exact XR ⟨O,O⟩)
   rw[<-a2,Xr];refine Xn λr hr=>?_;have a3:(ad.filter (λp=>p.1-p.2=r)).card<=Q:=by have a4:Set.InjOn Prod.snd (ad.filter (λp=>p.1-p.2=r):Set (Nat × Nat)):=(by intro as au av aw h;have i:=XI au;have w:=XI aw;have a5:=(XI i.1).2;have a6:=(XI w.1).2;exact Prod.ext O h);have a7:Set.MapsTo Prod.snd (ad.filter (λp=>p.1-p.2=r):Set (Nat × Nat)) (XZ Q:Set Nat):=λp ar=>(XK (XI (XI ar).1).1).2;simpa[Xt] using Xw _ a7 a4
   calc
    ∑p∈ad.filter (λp=>p.1-p.2=r),(∑m∈I,z (m+(p.1:ℤ))*(XW) (z (m+(p.2:ℤ)))).re<= ∑ _p∈ad.filter (λp=>p.1-p.2=r),‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖:=by
      refine Xn λp ar=>?_;have Y:=XI ar;have a8:=XI Y.1;have a0:=XK a8.1;rw[D p.1 a0.1 p.2 a0.2 (W5 a8.2),Y.2];exact WG _
    _=((ad.filter (λp=>p.1-p.2=r)).card:Z) *‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖:=by rw[Xq,Xs]
    _<=(Q:Z)*‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖:=WU (by exact_mod_cast a3) (norm_nonneg _)
  rw[W,X];linarith
 have a9:(Q:Z)^2*‖∑n∈XZ N,eP (g (a+n))‖^2 <=(N+Q:Z)*((Q:Z)*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖)):=by
  rw[C]at A;have aa:0<=(N:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖:=by have:0<=∑r∈Ico 1 Q,‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖:=Xo λ_ _=>norm_nonneg _;positivity
  calc (Q:Z)^2*‖∑n∈XZ N,eP (g (a+n))‖^2<= (I.card:Z)*((Q:Z)*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖)):=W4 A (WT S (VO _))
   _<=(N+Q:Z)*((Q:Z)*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖)):=WU e G
 have ab:(0:Z)< (Q:Z)^2:=G;exact le_of_mul_le_mul_left (by
  calc
   (Q:Z)^2*‖∑n∈XZ N,eP (g (a+n))‖^2<= (N+Q:Z)*((Q:Z)*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖)):=a9
   _=(Q:Z)^2*(((N+Q:Z)/(Q:Z))*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (N-r),eP (g (a+n+r)-g (a+n))‖)):=by
     field_simp) ab
private lemma Qu (P:Nat) (f:Nat->ℂ):∑d∈Ioc P (2*P),f d=∑n∈XZ P,f (P+1+n):=by
 refine Xy (λd _=>d-(P+1)) ?_ ?_ ?_ ?_
 ·intro d b;have a:=XO b;exact XV O
 ·intro c e g h heq;have:=XO e;have:=XO h;omega
 ·intro n i;have:=XU i;exact ⟨P+1+n,XP ⟨O,O⟩,O⟩
 ·intro d b;have:=XO b;congr 1;omega
private lemma Qv (s:X0 Nat) (f:Nat->Z):‖∑d∈s,eP (f d)‖=‖∑d∈s,eP (-f d)‖:=by have h:∑d∈s,eP (-f d)=(XW) (∑d∈s,eP (f d)):=(by rw[map_sum];exact XY λd _=>J3 (f d));rw[h,Complex.norm_conj]
private theorem kLI {P:Nat}{X:ℝ}(hP:10<=P) (hX0:0< X) (hXhi:X<=(P:ℝ)^2/2):‖∑d∈Ioc P (2*P),eP (X/(d:ℝ))‖<=3*(P:ℝ)^2/X+1:=by
 have a:(0:Z)< (P:Z):=X1;rw[Qu,Qv];set g:Nat->Z:=λn=>-(X/((P+1+n:Nat):Z));set lam:Z:=X/(4*(P:Z)^2);have b:0< lam:=G;have c:lam<=1/2:=(by dsimp only[lam];rw[WX G];nlinarith);have e:∀n,g (n+1)-g n=X/(((P+1+n:Nat):Z)*((P+1+n+1:Nat):Z)):=(by intro n;dsimp only[g];have f:(0:Z)< ((P+1+n:Nat):Z):=G;have h:(0:Z)< ((P+1+n+1:Nat):Z):=G;push_cast;field_simp;ring);have i:=Qo (N:=P) (g:=g) (lam:=lam) b c
  (λn hn=>by
   rw[e (n+1),e n];refine WV (W5 hX0) G ?_;have f:((P+1+n:Nat):Z)<=((P+1+(n+1):Nat):Z):=(by exact_mod_cast (O:P+1+n<=P+1+(n+1)));have h:((P+1+n+1:Nat):Z)<=((P+1+(n+1)+1:Nat):Z):=(by exact_mod_cast (O:P+1+n+1<=P+1+(n+1)+1));exact W1 f h G G)
  (λn hn=>by
   rw[e n];dsimp only[lam];refine WV (W5 hX0) G ?_;have f:((P+1+n:Nat):Z)<=2*(P:Z):=(by exact_mod_cast (O:P+1+n<=2*P));have h:((P+1+n+1:Nat):Z)<=2*(P:Z):=(by exact_mod_cast (O:P+1+n+1<=2*P));nlinarith)
  (λn hn=>by
   rw[e n];rw[WX G];have f:(P:Z)<=((P+1+n:Nat):Z):=(by exact_mod_cast (O:P<=P+1+n));have h:(P:Z)<=((P+1+n+1:Nat):Z):=(by exact_mod_cast (O:P<=P+1+n+1));nlinarith)
 have j:3/(4*lam)=3*(P:Z)^2/X:=(by dsimp only[lam];field_simp);linarith
private theorem vB1 {P:Nat}{X:ℝ}(hP:10<=P) (hXlo:(P:ℝ)^2/2< X):‖∑d∈Ioc P (2*P),eP (X/(d:ℝ))‖<=103*Real.sqrt (X/(P:ℝ)):=by
 have a:(0:Z)< (P:Z):=X1;have b:0< X:=lt_trans G hXlo;by_cases C:(P:Z)^3< X
 ·have c:‖∑d∈Ioc P (2*P),eP (X/(d:Z))‖<=(P:Z):=by
   calc ‖∑d∈Ioc P (2*P),eP (X/(d:Z))‖<=∑d∈Ioc P (2*P),‖eP (X/(d:Z))‖:=Xd _ _
    _=((Ioc P (2*P)).card:Z):=by rw[XY λ_ _=>J0 _];simp
    _=(P:Z):=by rw[Nat.card_Ioc];exact_mod_cast (O:2*P-P=P)
  have e:(P:Z)<=sqrt (X/(P:Z)):=(by rw[Real.le_sqrt (W5 a) G,WY a];nlinarith);linarith
 ·have f:X<=(P:Z)^3:=Xg C
  rw[Qu,Qv];set g:Nat->Z:=λn=>-(X/((P+1+n:Nat):Z));set lam2:Z:=X/(6*(P:Z)^3);set D:Z:=X/(P:Z)^2;have h:0< lam2:=G;have i:lam2<=1/4:=(by dsimp only[lam2];rw[WX G];nlinarith);have j:∀n,g (n+1)-g n=X/(((P+1+n:Nat):Z)*((P+1+n+1:Nat):Z)):=(by intro n;dsimp only[g];have k:(0:Z)< ((P+1+n:Nat):Z):=G;have l:(0:Z)< ((P+1+n+1:Nat):Z):=G;push_cast;field_simp;ring);have m:∀n,(g (n+1)-g n)-(g (n+2)-g (n+1)) =2*X/(((P+1+n:Nat):Z)*((P+1+n+1:Nat):Z)*((P+1+n+2:Nat):Z)):=(by intro n;rw[j n,j (n+1)];have k:(0:Z)< ((P+1+n:Nat):Z):=G;have l:(0:Z)< ((P+1+n+1:Nat):Z):=G;have o:(0:Z)< ((P+1+(n+1)+1:Nat):Z):=G;have p:(P+1+(n+1):Nat)=P+1+n+1:=O;have q:(P+1+n+1+1:Nat)=P+1+n+2:=O;rw[p,q];push_cast;field_simp;ring);have r:=Qs (N:=P) (g:=g) (lam2:=lam2) (D:=D) h i G
   (λn hn=>by
    rw[m n];dsimp only[lam2];have k:((P+1+n:Nat):Z)<=2*(P:Z)+2:=(by exact_mod_cast (O:P+1+n<=2*P+2));have l:((P+1+n+1:Nat):Z)<=2*(P:Z)+2:=(by exact_mod_cast (O:P+1+n+1<=2*P+2));have o:((P+1+n+2:Nat):Z)<=2*(P:Z)+2:=(by exact_mod_cast (O:P+1+n+2<=2*P+2));have s:(2*(P:Z)+2)^3<=12*(P:Z)^3:=(by have t:(10:Z)<=(P:Z):=(by exact_mod_cast hP);nlinarith);have u:((P+1+n:Nat):Z)*((P+1+n+1:Nat):Z)*((P+1+n+2:Nat):Z)<=12*(P:Z)^3:=(by have:((P+1+n:Nat):Z)*((P+1+n+1:Nat):Z)*((P+1+n+2:Nat):Z)<=(2*(P:Z)+2)^3:=(by have v:((P+1+n:Nat):Z)*((P+1+n+1:Nat):Z)<=(2*(P:Z)+2)^2:=X6;nlinarith);linarith);rw[WZ G G];nlinarith)
   (λ_=>by
    rw[j 0,(O:P-1=P-2+1),j (P-2)];have w:0<=X/(((P+1+(P-2):Nat):Z)*((P+1+(P-2)+1:Nat):Z)):=G;have x:X/(((P+1+0:Nat):Z)*((P+1+0+1:Nat):Z))<=D:=(by dsimp only[D];refine WV (W5 b) G ?_;have k:(P:Z)<=((P+1+0:Nat):Z):=(by exact_mod_cast (O:P<=P+1+0));have l:(P:Z)<=((P+1+0+1:Nat):Z):=(by exact_mod_cast (O:P<=P+1+0+1));nlinarith);linarith)
  have y:D+3<=7*(X/(P:Z)^2):=(by dsimp only[D];have:(1/2:Z)< X/(P:Z)^2:=(by rw[lt_div_iff₀ G];linarith);linarith);have z:sqrt lam2=sqrt (X/(P:Z))/(sqrt 6*(P:Z)):=(by dsimp only[lam2];have k:X/(6*(P:Z)^3)=(X/(P:Z))/(6*(P:Z)^2):=X7;rw[k,Wm G,Wj X5,Real.sqrt_sq (W5 a)]);have A:42*sqrt 6<=103:=(by have:(42*sqrt 6)^2<=(103:Z)^2:=(by rw[mul_pow,Wk X5];norm_num);nlinarith [Wh 6]);have B:6*(D+3)/sqrt lam2<=103*sqrt (X/(P:Z)):=by
   calc
    6*(D+3)/sqrt lam2<= 6*(7*(X/(P:Z)^2))/(sqrt (X/(P:Z))/(sqrt 6*(P:Z))):=by
      rw[z];exact WW K G
    _=42*sqrt 6*((X/(P:Z))/sqrt (X/(P:Z))):=X8
    _=42*sqrt 6*sqrt (X/(P:Z)):=by rw[Real.div_sqrt]
    _<=103*sqrt (X/(P:Z)):=WU A (Wh _)
  exact W4 r B
private lemma Qw (Q:Nat):∑r∈Ico 1 Q,sqrt (r:Z)<=(Q:Z)*sqrt (Q:Z):=by
 calc ∑r∈Ico 1 Q,sqrt (r:Z)<= ∑ _r∈Ico 1 Q,sqrt (Q:Z):=Xn λr hr=>Wi (by exact_mod_cast (W5 (XQ hr).2))
  _=((Ico 1 Q).card:Z)*sqrt (Q:Z):=by rw[Xq,Xs]
  _<=(Q:Z)*sqrt (Q:Z):=by have:(Ico 1 Q).card<=Q:=(by rw[Nat.card_Ico];omega);exact WU (by exact_mod_cast this) (Wh _)
private lemma Qx (Q:Nat):∑r∈Ico 1 Q,(sqrt (r:Z))⁻¹<=2*sqrt (Q:Z):=by
 by_cases j:Q<=1
 ·have:Ico 1 Q=∅:=(by ext x;simp only[mem_Ico,notMem_empty,iff_false];omega);rw[this,sum_empty];positivity
 ·have a:∀r:Nat,1<=r->(sqrt (r:Z))⁻¹<=2*(sqrt (r:Z)-sqrt ((r-1:Nat):Z)):=by intro r k;have b:(0:Z)< (r:Z):=X1;have c:0< sqrt (r:Z):=Wl.mpr b;have d:(sqrt (r:Z)-sqrt ((r-1:Nat):Z)) *(sqrt (r:Z)+sqrt ((r-1:Nat):Z))=1:=(by have e:sqrt (r:Z)^2-sqrt ((r-1:Nat):Z)^2=1:=(by rw[Wk (W5 b),Wk (VO _),Nat.cast_sub k];simp);linarith);have f:sqrt (r:Z)+sqrt ((r-1:Nat):Z)<=2*sqrt (r:Z):=(by have:sqrt ((r-1:Nat):Z)<=sqrt (r:Z):=Wi (by exact_mod_cast (O:r-1<=r));linarith);rw[inv_le_iff_one_le_mul₀ c];nlinarith [Wh ((r-1:Nat):Z)]
  have g:∑r∈Ico 1 Q,(sqrt (r:Z)-sqrt ((r-1:Nat):Z))=sqrt ((Q-1:Nat):Z):=by
   have h:∑r∈Ico 1 Q,(sqrt (r:Z)-sqrt ((r-1:Nat):Z)) =∑i∈XZ (Q-1),(sqrt ((i+1:Nat):Z)-sqrt (i:Z)):=by
    refine Xy (λr _=>r-1) ?_ ?_ ?_ ?_
    ·intro r k;have:=XQ k;exact XV O
    ·intro l e m n heq;have:=XQ e;have:=XQ n;omega
    ·intro i o;have:=XU o;exact ⟨i+1,XR ⟨O,O⟩,O⟩
    ·intro r k;have:=XQ k;rw[(O:r-1+1=r)]
   rw[h,sum_range_sub (λi=>sqrt (i:Z)) (Q-1)];simp
  calc ∑r∈Ico 1 Q,(sqrt (r:Z))⁻¹<= ∑r∈Ico 1 Q,2*(sqrt (r:Z)-sqrt ((r-1:Nat):Z)):=Xn λr k=>a r (XQ k).1
   _=2*∑r∈Ico 1 Q,(sqrt (r:Z)-sqrt ((r-1:Nat):Z)):=by rw[<-Xr]
   _=2*sqrt ((Q-1:Nat):Z):=by rw[g]
   _<=2*sqrt (Q:Z):=by gcongr;exact_mod_cast (O:Q-1<=Q)
private lemma Qy (X:Z) (d r:Nat) (a:1<=d):X/(d:Z)-X/((d+r:Nat):Z)=∑j∈XZ r,X/(((d+j:Nat):Z)*((d+j+1:Nat):Z)):=by have b:∀j∈XZ r,X/(((d+j:Nat):Z)*((d+j+1:Nat):Z)) =X/((d+j:Nat):Z)-X/((d+(j+1):Nat):Z):=(by intro j _;have c:(0:Z)< ((d+j:Nat):Z):=(by exact_mod_cast (O:0< d+j));have e:(0:Z)< ((d+(j+1):Nat):Z):=(by exact_mod_cast (O:0< d+(j+1)));rw[(O:d+j+1=d+(j+1))];push_cast;field_simp;ring);rw[XY b];have f:=Finset.sum_range_sub' (λj=>X/((d+j:Nat):Z)) r;simpa using f.symm
private lemma Qz {P r:Nat}{X:Z}(a:10<=P) (b:1<=r) (c:r< P) (d:0< X) (e:(r:Z)*X<=(P:Z)^4):‖∑n∈XZ (P-r),eP (X/((P+1+n+r:Nat):Z)-X/((P+1+n:Nat):Z))‖<=24*sqrt ((r:Z)*X)/(P:Z)+36*(P:Z)^2/sqrt ((r:Z)*X):=by
 have f:(0:Z)< (P:Z):=X1;have h:(0:Z)< (r:Z):=X1 b;rw[Qv];set S:Nat->Z:=λn=>X/((P+1+n:Nat):Z)-X/((P+1+n+r:Nat):Z);have i:∑n∈XZ (P-r),eP (-(X/((P+1+n+r:Nat):Z)-X/((P+1+n:Nat):Z))) =∑n∈XZ (P-r),eP (S n):=XY λn _=>by dsimp only[S];congr 1;ring
 rw[i,Qv];set T:Nat->Z:=λn=>-S n;have k:∀n,T (n+1)-T n =∑j∈XZ r,2*X/(((P+1+n+j:Nat):Z)*((P+1+n+j+1:Nat):Z)*((P+1+n+j+2:Nat):Z)):=(by intro n;dsimp only[T,S];have l:=Qy X (P+1+n) r O;have m:=Qy X (P+1+(n+1)) r O;have o:-(X/((P+1+(n+1):Nat):Z)-X/((P+1+(n+1)+r:Nat):Z)) - -(X/((P+1+n:Nat):Z)-X/((P+1+n+r:Nat):Z)) =(X/((P+1+n:Nat):Z)-X/((P+1+n+r:Nat):Z)) -(X/((P+1+(n+1):Nat):Z)-X/((P+1+(n+1)+r:Nat):Z)):=E;rw[o,l,m,<-sum_sub_distrib];refine XY λj _=>?_;have p:(0:Z)< ((P+1+n+j:Nat):Z):=G;have q:(0:Z)< ((P+1+n+j+1:Nat):Z):=G;have s:(0:Z)< ((P+1+n+j+2:Nat):Z):=G;rw[(O:P+1+(n+1)+j=P+1+n+j+1),(O:P+1+n+j+1+1=P+1+n+j+2)];push_cast;field_simp;ring);have t:∀n,(T (n+1)-T n)-(T (n+2)-T (n+1)) =∑j∈XZ r,6*X/(((P+1+n+j:Nat):Z)*((P+1+n+j+1:Nat):Z) *((P+1+n+j+2:Nat):Z)*((P+1+n+j+3:Nat):Z)):=(by intro n;rw[k n,k (n+1),<-sum_sub_distrib];refine XY λj _=>?_;have p:(0:Z)< ((P+1+n+j:Nat):Z):=G;have q:(0:Z)< ((P+1+n+j+1:Nat):Z):=G;have s:(0:Z)< ((P+1+n+j+2:Nat):Z):=G;have u:(0:Z)< ((P+1+n+j+3:Nat):Z):=G;rw[(O:P+1+(n+1)+j=P+1+n+j+1),(O:P+1+n+j+1+1=P+1+n+j+2),(O:P+1+n+j+2+1=P+1+n+j+3)];push_cast;field_simp;ring);set U:Z:=(r:Z)*X/(4*(P:Z)^4);set V:Z:=2*(r:Z)*X/(P:Z)^3;have v:0< U:=G;have w:U<=1/4:=(by dsimp only[U];rw[WX G];nlinarith);have x:=Qs (N:=P-r) (g:=T) (lam2:=U) (D:=V) v w G
  (λn hn=>by
   rw[t n];dsimp only[U];have y:(10:Z)<=(P:Z):=(by exact_mod_cast a);have z:(2*(P:Z)+2)^4<=24*(P:Z)^4:=by
    have l:2*(P:Z)+2<=(11/5:Z)*(P:Z):=by linarith only[y]
    calc (2*(P:Z)+2)^4<=((11/5:Z)*(P:Z))^4:=W0 G l 4
     _=(14641/625:Z)*(P:Z)^4:=E
     _<=24*(P:Z)^4:=by nlinarith only[pow_nonneg (W5 f) 4]
   calc
    (r:Z)*X/(4*(P:Z)^4)= ∑ _j∈XZ r,6*X/(24*(P:Z)^4):=by
      rw[Xq,Xt,Xs];field_simp;ring
    _<=∑j∈XZ r,6*X/(((P+1+n+j:Nat):Z)*((P+1+n+j+1:Nat):Z) *((P+1+n+j+2:Nat):Z)*((P+1+n+j+3:Nat):Z)):=by
      refine Xn λj hj=>?_;have A:=XU hj;refine WV G G ?_;have l:((P+1+n+j:Nat):Z)<=2*(P:Z)+2:=(by exact_mod_cast (O:P+1+n+j<=2*P+2));have m:((P+1+n+j+1:Nat):Z)<=2*(P:Z)+2:=(by exact_mod_cast (O:P+1+n+j+1<=2*P+2));have B:((P+1+n+j+2:Nat):Z)<=2*(P:Z)+2:=(by exact_mod_cast (O:P+1+n+j+2<=2*P+2));have C:((P+1+n+j+3:Nat):Z)<=2*(P:Z)+2:=(by exact_mod_cast (O:P+1+n+j+3<=2*P+2));have F:((P+1+n+j:Nat):Z)*((P+1+n+j+1:Nat):Z)<=(2*(P:Z)+2)^2:=X6;have H:((P+1+n+j+2:Nat):Z)*((P+1+n+j+3:Nat):Z)<=(2*(P:Z)+2)^2:=X6;have I:((P+1+n+j:Nat):Z)*((P+1+n+j+1:Nat):Z) *((P+1+n+j+2:Nat):Z)*((P+1+n+j+3:Nat):Z)<=(2*(P:Z)+2)^4:=by
       calc _=(((P+1+n+j:Nat):Z)*((P+1+n+j+1:Nat):Z)) *(((P+1+n+j+2:Nat):Z)*((P+1+n+j+3:Nat):Z)):=E
        _<=(2*(P:Z)+2)^2*(2*(P:Z)+2)^2:=W1 F H G G
        _=(2*(P:Z)+2)^4:=E
      linarith)
  (λh2N=>by
   rw[k 0,(O:P-r-1=P-r-2+1),k (P-r-2)];have J:0<=∑j∈XZ r,2*X/(((P+1+(P-r-2)+j:Nat):Z) *((P+1+(P-r-2)+j+1:Nat):Z)*((P+1+(P-r-2)+j+2:Nat):Z)):=Xo λ_ _=>G;have L:∑j∈XZ r,2*X/(((P+1+0+j:Nat):Z) *((P+1+0+j+1:Nat):Z)*((P+1+0+j+2:Nat):Z))<=V:=by
    dsimp only[V]
    calc
     ∑j∈XZ r,2*X/(((P+1+0+j:Nat):Z)*((P+1+0+j+1:Nat):Z)*((P+1+0+j+2:Nat):Z))<= ∑ _j∈XZ r,2*X/(P:Z)^3:=by
       refine Xn λj _=>?_;refine WV G G ?_;have l:(P:Z)<=((P+1+0+j:Nat):Z):=(by exact_mod_cast (O:P<=P+1+0+j));have m:(P:Z)<=((P+1+0+j+1:Nat):Z):=(by exact_mod_cast (O:P<=P+1+0+j+1));have B:(P:Z)<=((P+1+0+j+2:Nat):Z):=(by exact_mod_cast (O:P<=P+1+0+j+2));have F:(P:Z)^2<=((P+1+0+j:Nat):Z)*((P+1+0+j+1:Nat):Z):=X6;nlinarith
     _=2*(r:Z)*X/(P:Z)^3:=by rw[Xq,Xt,Xs];ring
   linarith)
 have M:sqrt U=sqrt ((r:Z)*X)/(2*(P:Z)^2):=(by dsimp only[U];rw[Wm G,(E:4*(P:Z)^4=(2*(P:Z)^2)^2),Real.sqrt_sq G]);have Q:6*(V+3)/sqrt U =24*sqrt ((r:Z)*X)/(P:Z)+36*(P:Z)^2/sqrt ((r:Z)*X):=(by rw[M];dsimp only[V];have R:0< sqrt ((r:Z)*X):=Wl.mpr G;have l:6*(2*(r:Z)*X/(P:Z)^3+3)/(sqrt ((r:Z)*X)/(2*(P:Z)^2)) =24*(((r:Z)*X)/sqrt ((r:Z)*X))/(P:Z)+36*(P:Z)^2/sqrt ((r:Z)*X):=X8;rw[l,Real.div_sqrt]);rw[<-Q];exact x
private theorem vAB {P:Nat}{X:ℝ}(hP:10<=P) (hXlo:(P:ℝ)^((5:ℝ)/2)<=X):‖∑d∈Ioc P (2*P),eP (X/(d:ℝ))‖<=23*X^((1:ℝ)/6)*(P:ℝ)^((1:ℝ)/3):=by
 have b:(0:Z)< (P:Z):=X1;have c:0< X:=W3 (V6 b _) hXlo;by_cases ac:(P:Z)^4< X
 ·have e:‖∑d∈Ioc P (2*P),eP (X/(d:Z))‖<=(P:Z):=by
   calc ‖∑d∈Ioc P (2*P),eP (X/(d:Z))‖<=∑d∈Ioc P (2*P),‖eP (X/(d:Z))‖:=Xd _ _
    _=(P:Z):=by rw[XY λ_ _=>J0 _];simp[Nat.card_Ioc];exact_mod_cast (O:2*P-P=P)
  have f:(P:Z)<=X^((1:Z)/6)*(P:Z)^((1:Z)/3):=(by have g:((P:Z)^4)^((1:Z)/6)<=X^((1:Z)/6):=V7 G (W5 ac) X5;have h:((P:Z)^4)^((1:Z)/6)*(P:Z)^((1:Z)/3)=(P:Z):=(by rw[<-V8 (P:Z) 4,<-Wa (W5 b),<-Wb b];norm_num);nlinarith [V9 (W5 b) ((1:Z)/3)]);linarith
 ·have i:X<=(P:Z)^4:=Xg ac
  set ab:Z:=(P:Z)^((4:Z)/3)/X^((1:Z)/3);have j:1<=ab:=(by dsimp only[ab];rw[one_le_div (V6 c _)];have g:X^((1:Z)/3)<=((P:Z)^4)^((1:Z)/3):=V7 (W5 c) i X5;have h:((P:Z)^4)^((1:Z)/3)=(P:Z)^((4:Z)/3):=(by rw[<-V8 (P:Z) 4,<-Wa (W5 b)];norm_num);linarith);have k:ab<=(P:Z):=(by dsimp only[ab];rw[WX (V6 c _)];have g:((P:Z)^((5:Z)/2))^((1:Z)/3)<=X^((1:Z)/3):=V7 G hXlo X5;have h:(P:Z)^((4:Z)/3)<=(P:Z)*((P:Z)^((5:Z)/2))^((1:Z)/3):=(by rw[<-Wa (W5 b),<-Real.rpow_one_add' (W5 b) X5];exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (O:1<=P)) X5);nlinarith);set Q:Nat:=⌊ab⌋₊;have l:1<=Q:=Nat.le_floor (by exact_mod_cast j);have m:(Q:Z)<=ab:=Nat.floor_le K;have o:ab<=2*(Q:Z):=(by have g:ab< (Q:Z)+1:=Nat.lt_floor_add_one ab;have h:(1:Z)<=(Q:Z):=(by exact_mod_cast l);linarith);have p:Q<=P:=(by have:(Q:Z)<=(P:Z):=W4 m k;exact_mod_cast this);rw[Qu];have q:=Qt (a:=P+1) (N:=P) (Q:=Q) l p (λd=>X/(d:Z));have s:ab*X=(P:Z)^((4:Z)/3)*X^((2:Z)/3):=(by dsimp only[ab];have t:X=X^((1:Z)/3)*X^((2:Z)/3):=(by rw[<-Wb c];norm_num);have u:X^((1:Z)/3)≠0:=Xa (V6 c _);have v:(P:Z)^((4:Z)/3)/X^((1:Z)/3)*(X^((1:Z)/3)*X^((2:Z)/3)) =(P:Z)^((4:Z)/3)*X^((2:Z)/3):=X7;rw[<-t]at v;exact v);have w:ab*X<=(P:Z)^4:=(by rw[s];have h:X^((2:Z)/3)<=((P:Z)^4)^((2:Z)/3):=V7 (W5 c) i X5;have x:(P:Z)^((4:Z)/3)*((P:Z)^4)^((2:Z)/3)=(P:Z)^4:=(by rw[<-V8 (P:Z) 4,<-Wa (W5 b),<-Wb b];norm_num);nlinarith [V9 (W5 b) ((4:Z)/3)]);have y:∀r∈Ico 1 Q,‖∑n∈XZ (P-r),eP (X/((P+1+n+r:Nat):Z)-X/((P+1+n:Nat):Z))‖ <=24*sqrt ((r:Z)*X)/(P:Z)+36*(P:Z)^2/sqrt ((r:Z)*X):=(by intro r ad;have z:=XQ ad;have A:(r:Z)<=ab:=W4 (by exact_mod_cast (W5 z.2)) m;exact Qz hP z.1 (W3 z.2 p) c X6);have C:∑r∈Ico 1 Q,‖∑n∈XZ (P-r),eP (X/((P+1+n+r:Nat):Z)-X/((P+1+n:Nat):Z))‖ <=24*(Q:Z)*sqrt ((Q:Z)*X)/(P:Z)+72*(P:Z)^2*sqrt (Q:Z)/sqrt X:=by
   calc
    ∑r∈Ico 1 Q,‖∑n∈XZ (P-r),eP (X/((P+1+n+r:Nat):Z)-X/((P+1+n:Nat):Z))‖<= ∑r∈Ico 1 Q,(24*sqrt ((r:Z)*X)/(P:Z)+36*(P:Z)^2/sqrt ((r:Z)*X)):=Xn y
    _=(24*sqrt X/(P:Z))*(∑r∈Ico 1 Q,sqrt (r:Z)) +(36*(P:Z)^2/sqrt X)*(∑r∈Ico 1 Q,(sqrt (r:Z))⁻¹):=by
      rw[Xp,Xr,Xr];congr 1
      ·refine XY λr _=>?_;rw[Wj (VO r)];ring
      ·refine XY λr _=>?_;rw[Wj (VO r)];field_simp
    _<=(24*sqrt X/(P:Z))*((Q:Z)*sqrt (Q:Z)) +(36*(P:Z)^2/sqrt X)*(2*sqrt (Q:Z)):=by have g:=Qw Q;have h:=Qx Q;gcongr
    _=24*(Q:Z)*sqrt ((Q:Z)*X)/(P:Z)+72*(P:Z)^2*sqrt (Q:Z)/sqrt X:=by rw[Wj (VO Q)];ring
  have D:((P+Q:Z)/(Q:Z))<=2*(P:Z)/(Q:Z):=(by have:(Q:Z)<=(P:Z):=X2 p;have:(0:Z)< (Q:Z):=X1;exact WW K (W5 this));set B:Z:=X^((1:Z)/3)*(P:Z)^((2:Z)/3);have F:(0:Z)< (Q:Z):=X1;have H:sqrt (ab*X)=B:=(by rw[s,Wn,Real.mul_rpow G G,<-Wa (W5 b),<-Wa (W5 c)];dsimp only[B];norm_num;ring);have I:2*(P:Z)^2/(Q:Z)<=4*B:=(by have g:2*(P:Z)^2/(Q:Z)<=4*(P:Z)^2/ab:=(by rw[WZ F K];nlinarith);have h:4*(P:Z)^2/ab=4*B:=(by dsimp only[ab,B];have J:(P:Z)^2=(P:Z)^((4:Z)/3)*(P:Z)^((2:Z)/3):=(by rw[<-Wb b];norm_num);rw[J];field_simp);linarith [g,h]);have L:96*sqrt ((Q:Z)*X)<=96*B:=(by have g:sqrt ((Q:Z)*X)<=sqrt (ab*X):=Wi (WU m (W5 c));rw[H]at g;linarith [g]);have M:288*(P:Z)^3/sqrt ((Q:Z)*X)<=288*sqrt 2*B:=by
   have g:sqrt (ab*X)/sqrt 2<=sqrt ((Q:Z)*X):=(by rw[<-Wm G];exact Wi (by rw[WX X5];nlinarith));have R:(P:Z)^3<=B*B:=by
    dsimp only[B];have S:((P:Z)^((5:Z)/2))^((2:Z)/3)<=X^((2:Z)/3):=V7 G hXlo X5;have T:X^((1:Z)/3)*(P:Z)^((2:Z)/3)*(X^((1:Z)/3)*(P:Z)^((2:Z)/3)) =X^((2:Z)/3)*(P:Z)^((4:Z)/3):=by
     have U:X^((1:Z)/3)*X^((1:Z)/3)=X^((2:Z)/3):=(by rw[<-Wb c];norm_num);have V:(P:Z)^((2:Z)/3)*(P:Z)^((2:Z)/3)=(P:Z)^((4:Z)/3):=by rw[<-Wb b];norm_num
     calc _=(X^((1:Z)/3)*X^((1:Z)/3))*((P:Z)^((2:Z)/3)*(P:Z)^((2:Z)/3)):=E
      _=X^((2:Z)/3)*(P:Z)^((4:Z)/3):=by rw[U,V]
    rw[T];have W:((P:Z)^((5:Z)/2))^((2:Z)/3)*(P:Z)^((4:Z)/3)=(P:Z)^3:=(by rw[<-Wa (W5 b),<-Wb b];norm_num);nlinarith [V9 (W5 b) ((4:Z)/3)]
   have Y:0< B:=by dsimp only[B];positivity
   calc
    288*(P:Z)^3/sqrt ((Q:Z)*X)<= 288*(P:Z)^3/(B/sqrt 2):=by
      rw[<-H];exact WV G G g
    _=288*sqrt 2*((P:Z)^3/B):=X7
    _<=288*sqrt 2*B:=by have:(P:Z)^3/B<=B:=(WX Y).mpr R;exact WT this G
  have a0:‖∑n∈XZ P,eP (X/((P+1+n:Nat):Z))‖^2<=529*B:=by
   have a1:4+96+288*sqrt 2<=529:=(by have:sqrt 2< 1.42:=(by rw[Real.sqrt_lt' X5];norm_num);linarith);have a2:0<=B:=(by dsimp only[B];positivity);have a3:(2*(P:Z)/(Q:Z))*((P:Z)+2*(24*(Q:Z)*sqrt ((Q:Z)*X)/(P:Z) +72*(P:Z)^2*sqrt (Q:Z)/sqrt X)) =2*(P:Z)^2/(Q:Z)+96*sqrt ((Q:Z)*X)+288*(P:Z)^3/sqrt ((Q:Z)*X):=by have a4:sqrt (Q:Z)^2=(Q:Z):=Wk (W5 F);have a5:0< sqrt X:=Wl.mpr c;have a6:sqrt ((Q:Z)*X)=sqrt (Q:Z)*sqrt X:=Wj (W5 F) X;rw[a6];field_simp;ring_nf;rw[a4];ring
   calc
    ‖∑n∈XZ P,eP (X/((P+1+n:Nat):Z))‖^2<= (2*(P:Z)/(Q:Z))*((P:Z)+2*(24*(Q:Z)*sqrt ((Q:Z)*X)/(P:Z) +72*(P:Z)^2*sqrt (Q:Z)/sqrt X)):=by
      have a7:0<=(P:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (P-r),eP (X/((P+1+n+r:Nat):Z)-X/((P+1+n:Nat):Z))‖:=by have:0<=∑r∈Ico 1 Q,‖∑n∈XZ (P-r),eP (X/((P+1+n+r:Nat):Z)-X/((P+1+n:Nat):Z))‖:=Xo λ_ _=>norm_nonneg _;positivity
      calc ‖∑n∈XZ P,eP (X/((P+1+n:Nat):Z))‖^2<= ((P+Q:Z)/(Q:Z))*((P:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (P-r),eP (X/((P+1+n+r:Nat):Z)-X/((P+1+n:Nat):Z))‖):=q
       _<=(2*(P:Z)/(Q:Z))*((P:Z)+2*∑r∈Ico 1 Q,‖∑n∈XZ (P-r),eP (X/((P+1+n+r:Nat):Z)-X/((P+1+n:Nat):Z))‖):=WU D a7
       _<=(2*(P:Z)/(Q:Z))*((P:Z)+2*(24*(Q:Z)*sqrt ((Q:Z)*X)/(P:Z) +72*(P:Z)^2*sqrt (Q:Z)/sqrt X)):=WT (by linarith only[C]) G
    _=2*(P:Z)^2/(Q:Z)+96*sqrt ((Q:Z)*X)+288*(P:Z)^3/sqrt ((Q:Z)*X):=a3
    _<=(4+96+288*sqrt 2)*B:=by linarith only[I,L,M]
    _<=529*B:=WU a1 a2
  have a8:(23*X^((1:Z)/6)*(P:Z)^((1:Z)/3))^2=529*B:=by
   dsimp only[B];have U:(X^((1:Z)/6))^2=X^((1:Z)/3):=(by rw[<-V8 _ 2,<-Wa (W5 c)];norm_num);have V:((P:Z)^((1:Z)/3))^2=(P:Z)^((2:Z)/3):=by rw[<-V8 _ 2,<-Wa (W5 b)];norm_num
   calc (23*X^((1:Z)/6)*(P:Z)^((1:Z)/3))^2= 529*(X^((1:Z)/6))^2*((P:Z)^((1:Z)/3))^2:=E
    _=529*(X^((1:Z)/3)*(P:Z)^((2:Z)/3)):=by rw[U,V];ring
  rw[<-a8]at a0;have a9:0<=‖∑n∈XZ P,eP (X/((P+1+n:Nat):Z))‖:=norm_nonneg _;have aa:0<=23*X^((1:Z)/6)*(P:Z)^((1:Z)/3):=G;nlinarith only[a0,a9,aa]
private theorem eSU {P:Nat}{X:ℝ}(hP:10<=P) (hXlo:(P:ℝ)^2/2< X):‖∑d∈Ioc P (2*P),eP (X/(d:ℝ))‖<=103*min (Real.sqrt (X/(P:ℝ))) (X^((1:ℝ)/6)*(P:ℝ)^((1:ℝ)/3)):=by
 have a:(0:Z)< (P:Z):=X1;have b:0< X:=lt_trans G hXlo;by_cases k:(P:Z)^((5:Z)/2)<=X
 ·have c:min (sqrt (X/(P:Z))) (X^((1:Z)/6)*(P:Z)^((1:Z)/3)) =X^((1:Z)/6)*(P:Z)^((1:Z)/3):=by
   apply min_eq_right;rw[Wn,Real.div_rpow (W5 b) (W5 a)];have e:(P:Z)^((5:Z)/6)<=X^((1:Z)/3):=(by have f:=V7 G k (X5:(0:Z)<=1/3);rw[<-Wa (W5 a),(X5:((5:Z)/2)*((1:Z)/3)=(5:Z)/6)]at f;exact f);rw[WY (V6 a _)];have g:(P:Z)^((1:Z)/3)*(P:Z)^((1:Z)/2)=(P:Z)^((5:Z)/6):=(by rw[<-Wb a];norm_num);have h:X^((1:Z)/6)*X^((1:Z)/3)=X^((1:Z)/2):=by rw[<-Wb b];norm_num
   calc X^((1:Z)/6)*(P:Z)^((1:Z)/3)*(P:Z)^((1:Z)/2)= X^((1:Z)/6)*(P:Z)^((5:Z)/6):=by rw[W7,g]
    _<=X^((1:Z)/6)*X^((1:Z)/3):=WT e G
    _=X^((1:Z)/2):=h
  rw[c];have i:=vAB hP k;have:0<=X^((1:Z)/6)*(P:Z)^((1:Z)/3):=G;linarith
 ·have j:X<=(P:Z)^((5:Z)/2):=le_of_not_ge k
  have c:min (sqrt (X/(P:Z))) (X^((1:Z)/6)*(P:Z)^((1:Z)/3)) =sqrt (X/(P:Z)):=by
   apply min_eq_left;rw[Wn,Real.div_rpow (W5 b) (W5 a),WX (V6 a _)];have e:X^((1:Z)/3)<=(P:Z)^((5:Z)/6):=(by have f:=V7 (W5 b) j (X5:(0:Z)<=1/3);rw[<-Wa (W5 a),(X5:((5:Z)/2)*((1:Z)/3)=(5:Z)/6)]at f;exact f);have g:(P:Z)^((1:Z)/3)*(P:Z)^((1:Z)/2)=(P:Z)^((5:Z)/6):=(by rw[<-Wb a];norm_num);have h:X^((1:Z)/6)*X^((1:Z)/3)=X^((1:Z)/2):=by rw[<-Wb b];norm_num
   calc X^((1:Z)/2)=X^((1:Z)/6)*X^((1:Z)/3):=h.symm
    _<=X^((1:Z)/6)*(P:Z)^((5:Z)/6):=WT e G
    _=X^((1:Z)/6)*(P:Z)^((1:Z)/3)*(P:Z)^((1:Z)/2):=by rw[W7,g]
  rw[c];exact vB1 hP hXlo
private lemma QA (N:Nat):∑s∈XZ N,((2:Z)^s)⁻¹<=2:=by
 have h:∀n:Nat,∑s∈XZ n,((2:Z)^s)⁻¹=2-2*((2:Z)^n)⁻¹:=by
  intro n;induction n with
  | zero=>simp
  | succ n ih =>
   rw[Xk,ih,pow_succ];have:(2:Z)^n≠0:=Xf n X5;field_simp;ring
 rw[h N];linarith [(G:(0:Z)<=2*((2:Z)^N)⁻¹)]
private lemma QB (N:Nat):∑s∈XZ N,(s:Z)*((2:Z)^s)⁻¹<=2:=by
 have h:∀n:Nat,∑s∈XZ n,(s:Z)*((2:Z)^s)⁻¹ =2-(2*(n:Z)+2)*((2:Z)^n)⁻¹:=by
  intro n;induction n with
  | zero=>simp
  | succ n ih =>
   rw[Xk,ih,pow_succ];have:(2:Z)^n≠0:=Xf n X5;push_cast;field_simp;ring
 rw[h N];linarith [(G:(0:Z)<=(2*(N:Z)+2)*((2:Z)^N)⁻¹)]
private lemma QC (N:Nat):∑s∈XZ N,(s:Z)^2*((2:Z)^s)⁻¹<=6:=by
 have h:∀n:Nat,∑s∈XZ n,(s:Z)^2*((2:Z)^s)⁻¹ =6-(2*(n:Z)^2+4*(n:Z)+6)*((2:Z)^n)⁻¹:=by
  intro n;induction n with
  | zero=>simp
  | succ n ih =>
   rw[Xk,ih,pow_succ];have:(2:Z)^n≠0:=Xf n X5;push_cast;field_simp;ring
 rw[h N];linarith [(G:(0:Z)<=(2*(N:Z)^2+4*(N:Z)+6)*((2:Z)^N)⁻¹)]
private lemma QD {H P M L k:Z}(b:0<=H) (c:0< P) (d:0<=M) (e:0< k) (f:H^2<=P*L^3/k):(min (sqrt (2*H*M/P)) ((2*H*M)^((1:Z)/6)*P^((1:Z)/3)))^16<=64*L^9*M^6/k^3:=by
 set a:=min (sqrt (2*H*M/P)) ((2*H*M)^((1:Z)/6)*P^((1:Z)/3));have g:0<=a:=le_min (Wh _) G;have h:(sqrt (2*H*M/P))^10=(2*H*M/P)^5:=(by rw[show (10:Nat)=2*5 by rfl,W8,Wk G]);have i:((2*H*M)^((1:Z)/6)*P^((1:Z)/3))^6=2*H*M*P^2:=(by rw[mul_pow,<-V8 _ 6,<-V8 _ 6,<-Wa G,<-Wa (W5 c)];norm_num);have j:H^6<=(P*L^3/k)^3:=(by rw[show (6:Nat)=2*3 by rfl,W8];exact W0 (sq_nonneg H) f 3);have l:a^16<=(2*H*M/P)^5*(2*H*M*P^2):=by
  rw[show (16:Nat)=10+6 by rfl,W9,<-h,<-i];exact W1 (W0 g (min_le_left _ _) 10)
   (W0 g (min_le_right _ _) 6) G G
 have m:P≠0:=Xa c;have n:k≠0:=Xa e;have o:(2*H*M/P)^5*(2*H*M*P^2)=64*M^6/P^3*H^6:=X8;have p:64*M^6/P^3*(P*L^3/k)^3=64*L^9*M^6/k^3:=X7
 calc a^16<=64*M^6/P^3*H^6:=by rwa[o]at l
  _<=64*M^6/P^3*(P*L^3/k)^3:=WT j G
  _=64*L^9*M^6/k^3:=p
private lemma QE {L:Nat} (hL:1048576<=L):50000*Nat.log 2 L<=L:=by
 have a:20<=Nat.log 2 L:=Vz X4 hL;have b:∀t,20<=t->50000*t<=2^t:=by
  intro t f;obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le f
  induction d with
  | zero=>decide
  | succ d ih =>
   have c:=ih O;have e:50000<=2^(20+d):=W4 (X4:50000<=2^20) (Vl X4 O);rw[(O:20+(d+1)=(20+d)+1),pow_succ];omega
 exact W4 (b (Nat.log 2 L) a) (Vs 2 O)
private lemma QF {k a b:Nat}(hL:1048576<=Nat.log 2 k) (c:a<=500) (d:b<=5000):2^b*(Nat.log 2 k)^a<=k:=by
 set L:=Nat.log 2 k;have h2L:2^L<=k:=Vs 2 (by intro j;simp[L,j]at hL);have e:50000*Nat.log 2 L<=L:=QE hL;have f:Nat.log 2 L+1<=L/1000:=O;have g:L<=2^(L/1000):=W4 (W5 (Vy X4 L)) (Vl X4 f);have h:L^a<=2^((L/1000)*a):=by
  calc L^a<=(2^(L/1000))^a:=Vk g a
   _=2^((L/1000)*a):=(W8 2 (L/1000) a).symm
 have i:b+(L/1000)*a<=L:=by have:(L/1000)*a<=(L/1000)*500:=Vh _ c;omega
 calc 2^b*L^a<=2^b*2^((L/1000)*a):=Vh _ h
  _=2^(b+(L/1000)*a):=(W9 2 b _).symm
  _<=2^L:=Vl X4 i
  _<=k:=h2L
private lemma QG {N:Nat}(a:0< N):log (N:Z)=∑p∈N.primeFactors,log ((p^(N.factorization p):Nat):Z):=by
 have b:=Nat.prod_factorization_pow_eq_self (Vv a);have c:(N:Z)=∏p∈N.primeFactors,((p^(N.factorization p):Nat):Z):=by
  conv_lhs=>rw[<-b]
  rw[Finsupp.prod,Nat.support_factorization,Nat.cast_prod]
 rw[c,Real.log_prod];intro p d;exact Xa (by exact_mod_cast Vm (VL d).pos)
private lemma QH (x y:Nat):nD x y=((x:ℤ)-(y:ℤ)).natAbs:=by unfold nD;omega
private lemma QI {c d P H:Nat}{e f i j:ℤ}(k:d< c) (hPNc:P< 2*d) (l:¬ ∃a b,iRs c d P (2*H) a b) (m:e∈Ioo (-(H:ℤ)) (H:ℤ)) (n:f∈Ioo (-(H:ℤ)) (H:ℤ)) (o:i∈Ioo (-(H:ℤ)) (H:ℤ)) (p:j∈Ioo (-(H:ℤ)) (H:ℤ)) (q:(e,f)≠(i,j)):P< 2*((e-i)*(c:ℤ)+(f-j)*(d:ℤ)).natAbs:=by
 by_contra a4;have r:2*((e-i)*(c:ℤ)+(f-j)*(d:ℤ)).natAbs<=P:=O;set Y:ℤ:=e-i;set a0:ℤ:=f-j;have s:=XS m;have t:=XS n;have u:=XS o;have v:=XS p;have w:Y.natAbs<=2*H:=O;have x:a0.natAbs<=2*H:=O;have y:Y≠0\/a0≠0:=(by by_contra a5;have z:Y=0:=(by tauto);have A:a0=0:=(by tauto);exact q (Prod.ext O O));by_cases a1:Y=0
 ·have B:1<=a0.natAbs:=by
   have:a0≠0:=by rcases y with h|h;exact absurd a1 h;exact h
   omega
  have C:(Y*(c:ℤ)+a0*(d:ℤ)).natAbs=a0.natAbs*d:=(by rw[a1,zero_mul,zero_add,WN,WJ]);rw[C]at r;have:=V0 d B;omega
 ·by_cases a2:a0=0
  ·have D:1<=Y.natAbs:=O;have C:(Y*(c:ℤ)+a0*(d:ℤ)).natAbs=Y.natAbs*c:=(by rw[a2,zero_mul,add_zero,WN,WJ]);rw[C]at r;have:=V0 c D;omega
  ·have D:1<=Y.natAbs:=O
   have B:1<=a0.natAbs:=O;by_cases a3:(0< Y/\0< a0)\/(Y< 0/\a0< 0)
   ·have C:c+d<=(Y*(c:ℤ)+a0*(d:ℤ)).natAbs:=by
     rcases a3 with ⟨h1p,h2p⟩|⟨h1n,h2n⟩
     ·have:(c:ℤ)<=Y*(c:ℤ):=X6;have:(d:ℤ)<=a0*(d:ℤ):=X6;omega
     ·have:Y*(c:ℤ)<=-(c:ℤ):=X6;have:a0*(d:ℤ)<=-(d:ℤ):=X6;omega
    omega
   ·have F:(Y*(c:ℤ)+a0*(d:ℤ)).natAbs=nD (Y.natAbs*c) (a0.natAbs*d):=by
     rw[QH];rcases lt_or_gt_of_ne a1 with h1n|h1p <;> rcases lt_or_gt_of_ne a2 with h2n|h2p
     ·exact absurd (Or.inr ⟨h1n,h2n⟩) a3
     ·have I:Y*(c:ℤ)+a0*(d:ℤ)=-(((Y.natAbs*c:Nat):ℤ)-((a0.natAbs*d:Nat):ℤ)):=(by push_cast;rw[abs_of_neg h1n,abs_of_pos h2p];ring);rw[I,WM]
     ·have J:Y*(c:ℤ)+a0*(d:ℤ)=((Y.natAbs*c:Nat):ℤ)-((a0.natAbs*d:Nat):ℤ):=(by push_cast;rw[abs_of_pos h1p,abs_of_neg h2n];ring);rw[J]
     ·exact absurd (Or.inl ⟨h1p,h2p⟩) a3
    rw[F]at r;set g:=Nat.gcd a0.natAbs Y.natAbs;have L:0< g:=VZ Y.natAbs B;set a:=a0.natAbs/g;set b:=Y.natAbs/g;have M:g*a=a0.natAbs:=VB (V4 a0.natAbs Y.natAbs);have N:g*b=Y.natAbs:=VB (Nat.gcd_dvd_right a0.natAbs Y.natAbs);have Q:1<=a:=(by by_contra a5;have:a=0:=VJ O;rw[this,mul_zero]at M;omega);have R:1<=b:=(by by_contra a5;have:b=0:=VJ O;rw[this,mul_zero]at N;omega);have S:a<=2*H:=W4 (Vu _ _) x;have T:Coprime a b:=VW L;have U:nD (Y.natAbs*c) (a0.natAbs*d)=g*nD (b*c) (a*d):=(by rw[<-N,<-M];have e:g*b*c=g*(b*c):=E;have f:g*a*d=g*(a*d):=E;rw[e,f];unfold nD;rw[<-VY,<-VY,<-mul_add]);have V:2*nD (b*c) (a*d)<=P:=(by rw[U]at r;have:=V0 (nD (b*c) (a*d)) L;omega);have W:b<=a:=by
     by_contra a6;have X:a*d+d<=b*c:=by
      calc a*d+d=(a+1)*d:=E
       _<=b*d:=Vi d O
       _<=b*c:=Vh b (W5 k)
     have:d<=nD (b*c) (a*d):=(by unfold nD;omega);omega
    exact l ⟨a,b,R,W,S,T,V⟩
private lemma QJ {m n k P H:Nat}{W:X0 Nat}(hk:1<=k) (e:10<=P) (f:1<=H) (g:4*H*(k+1)<=P) (hsep:n+k<=m) (hPNc:P< 2*(n+k/2)) (l:¬ ∃a b,iRs (m+k/2) (n+k/2) P (2*H) a b) (o:W⊆Ioc P (2*P)) (r:∀d∈W,(∃u∈Icc 1 k,d∣m+u)/\(∃v∈Icc 1 k,d∣n+v)):(W.card:Z)<=(63+27*(Nat.log 2 H:Z))*(P:Z)/(H:Z)^2+644*min (sqrt (2*(H:Z)*((m+k:Nat):Z)/(P:Z))) ((2*(H:Z)*((m+k:Nat):Z))^((1:Z)/6)*(P:Z)^((1:Z)/3)):=by
 set cj:=m+k/2;set ck:=n+k/2;have x:ck< cj:=(by dsimp only[cj,ck];omega);have y:(0:Z)< (P:Z):=X1;have z:(0:Z)< (H:Z):=X1;have A:∀d∈W,(1:Z)<=(25/16:Z)/(H:Z)^2 *(fK H ((cj:Z)/(d:Z))*fK H ((ck:Z)/(d:Z))):=by
  intro d cv;have B:=XO (o cv);have C:(0:Z)< (d:Z):=X1;obtain ⟨⟨u,d3,j,d4⟩,⟨v,b2,i,hiv⟩⟩:=r d cv;have D:=XM d3;have F:=XM b2;have I:∀(s c t q:Nat),t<=k->1<=t->c=s+k/2->s+t=d*q ->
    |(c:Z)/(d:Z)-((q:ℤ):Z)|<=101/(800*(H:Z)):=by
   intro s c t q cw cx a4 cy;have J:nD c (s+t)<=(k+1)/2:=(by unfold nD;omega);have L:8*H*nD c (s+t)<=d:=by
    have N:2*((k+1)/2)<=k+1:=Vo (k+1) 2
    calc 8*H*nD c (s+t)<=8*H*((k+1)/2):=Vh _ J
     _=4*H*(2*((k+1)/2)):=E
     _<=4*H*(k+1):=Vh _ N
     _<=P:=g
     _<=d:=W5 B.1
   have Q:(c:Z)/(d:Z)-((q:ℤ):Z)=((c:Z)-((s+t:Nat):Z))/(d:Z):=(by have R:((s+t:Nat):Z)=(d:Z)*(q:Z):=(by exact_mod_cast cy);rw[R];push_cast;field_simp);rw[Q,abs_div,abs_of_pos C,<-JX];have S:8*(H:Z)*(nD c (s+t):Z)<=(d:Z):=(by exact_mod_cast L);rw[WZ C G];nlinarith only[S,VO (α:=Z) (nD c (s+t)),z,C]
  have T:=Qe f (I m cj u j D.2 D.1 rfl d4);have V:=Qe f (I n ck v i F.2 F.1 rfl hiv);have Y:(16/25:Z)*(H:Z)^2 <=fK H ((cj:Z)/(d:Z))*fK H ((ck:Z)/(d:Z)):=(by have:=W1 T V G (Qa H _);linarith only[this]);have a0:(25/16:Z)/(H:Z)^2*((16/25:Z)*(H:Z)^2)=1:=X7;nlinarith only[Y,a0,(G:(0:Z)< (25/16:Z)/(H:Z)^2)]
 have a1:(W.card:Z)<=(25/16:Z)/(H:Z)^2 *∑d∈Ioc P (2*P),fK H ((cj:Z)/(d:Z))*fK H ((ck:Z)/(d:Z)):=by
  calc (W.card:Z)=∑ _d∈W,(1:Z):=by simp
   _<=∑d∈W,(25/16:Z)/(H:Z)^2 *(fK H ((cj:Z)/(d:Z))*fK H ((ck:Z)/(d:Z))):=Xn A
   _<=∑d∈Ioc P (2*P),(25/16:Z)/(H:Z)^2 *(fK H ((cj:Z)/(d:Z))*fK H ((ck:Z)/(d:Z))):=Xv o λd _ _ =>mul_nonneg G (mul_nonneg (Qa _ _) (Qa _ _))
   _=(25/16:Z)/(H:Z)^2 *∑d∈Ioc P (2*P),fK H ((cj:Z)/(d:Z))*fK H ((ck:Z)/(d:Z)):=by rw[<-Xr]
 set cl:X0 (ℤ × ℤ):=Ioo (-(H:ℤ)) (H:ℤ)×ˢIoo (-(H:ℤ)) (H:ℤ);set w:ℤ->Z:=λh=>1-(|h|:Z)/(H:Z);set val:ℤ × ℤ->ℤ:=λp=>p.1*(cj:ℤ)+p.2*(ck:ℤ);have a2:∑d∈Ioc P (2*P),fK H ((cj:Z)/(d:Z))*fK H ((ck:Z)/(d:Z)) =∑p∈cl,w p.1*w p.2*(∑d∈Ioc P (2*P),eP ((val p:Z)/(d:Z))).re:=by
  have a3:∀d∈Ioc P (2*P),fK H ((cj:Z)/(d:Z))*fK H ((ck:Z)/(d:Z)) =∑p∈cl,w p.1*w p.2*(eP ((val p:Z)/(d:Z))).re:=by
   intro d _;have a4:((fK H ((cj:Z)/(d:Z))*fK H ((ck:Z)/(d:Z)):Z):ℂ) =∑p∈cl,(((w p.1*w p.2:Z):ℂ)*eP ((val p:Z)/(d:Z))):=by
    rw[Wu,Qc f,Qc f,XC,<-WQ];refine XY λp _=>?_;have a5:eP ((p.1:Z)*((cj:Z)/(d:Z)))*eP ((p.2:Z)*((ck:Z)/(d:Z))) =eP ((val p:Z)/(d:Z)):=(by rw[<-J1];congr 1;dsimp only[val];push_cast;ring);rw[Wu]
    calc (((w p.1:Z):ℂ)*eP ((p.1:Z)*((cj:Z)/(d:Z)))) *(((w p.2:Z):ℂ)*eP ((p.2:Z)*((ck:Z)/(d:Z))))= (((w p.1:Z):ℂ)*((w p.2:Z):ℂ)) *(eP ((p.1:Z)*((cj:Z)/(d:Z)))*eP ((p.2:Z)*((ck:Z)/(d:Z)))):=E
     _=(((w p.1:Z):ℂ)*((w p.2:Z):ℂ))*eP ((val p:Z)/(d:Z)):=by rw[a5]
   have a6:=Xh Complex.re a4;rw[Wp,Wr]at a6;rw[a6];refine XY λp _=>?_;rw[Ws,Wp,Wq,zero_mul,sub_zero]
  rw[XY a3,sum_comm];refine XY λp _=>?_;rw[<-Xr,Wr]
 set cm:=cl.erase (0,0);have a7:((0:ℤ),(0:ℤ))∈cl:=XL ⟨XT ⟨O,O⟩,XT ⟨O,O⟩⟩;set cn:ℤ × ℤ->Z:=λp=>‖∑d∈Ioc P (2*P),eP (((val p).natAbs:Z)/(d:Z))‖;have a8:∀p,‖∑d∈Ioc P (2*P),eP ((val p:Z)/(d:Z))‖=cn p:=by
  intro p;dsimp only[cn];by_cases cs:0<=val p
  ·have R:(val p:Z)=((val p).natAbs:Z):=(by rw[<-Int.cast_natCast,WK cs]);rw[R]
  ·have R:(val p:Z)=-((val p).natAbs:Z):=(by have a0:((val p).natAbs:Z)=-(val p:Z):=(by rw[<-Int.cast_natCast,Int.ofNat_natAbs_of_nonpos O,Int.cast_neg]);linarith only[a0]);rw[R,Qv];congr 1;refine XY λd _=>by congr 1;ring
 have a9:∑p∈cl,w p.1*w p.2*(∑d∈Ioc P (2*P),eP ((val p:Z)/(d:Z))).re <=(P:Z)+∑p∈cm,cn p:=by
  rw[<-add_sum_erase cl _ a7];have aa:w 0*w 0*(∑d∈Ioc P (2*P),eP ((val (0,0):Z)/(d:Z))).re=(P:Z):=(by have ab:w 0=1:=(by dsimp only[w];simp);have ac:val (0,0)=0:=(by dsimp only[val];ring);rw[ab,ac];simp only[mul_one,one_mul,Int.cast_zero,zero_div,JZ,Xq,Nat.card_Ioc,Xs,WH];exact_mod_cast (O:2*P-P=P));rw[aa];gcongr with p d0;have ad:=XK (Xl d0);have ae:∀h∈Ioo (-(H:ℤ)) (H:ℤ),0<=w h/\w h<=1:=(by intro h cz;have af:=XS cz;dsimp only[w];have ag:(|h|:Z)<=(H:Z):=(by have:(|h|:ℤ)<=(H:ℤ):=(by rw[abs_le];omega);exact_mod_cast this);have ah:(|h|:Z)/(H:Z)<=1:=(div_le_one z).mpr ag;have ai:0<=(|h|:Z)/(H:Z):=G;exact ⟨by linarith only[ah],by linarith only[ai]⟩);have aj:=ae p.1 ad.1;have ak:=ae p.2 ad.2;have al:0<=w p.1*w p.2:=mul_nonneg aj.1 ak.1;have am:w p.1*w p.2<=1:=(by nlinarith only[aj.1,aj.2,ak.1,ak.2]);rw[<-a8 p]
  calc w p.1*w p.2*(∑d∈Ioc P (2*P),eP ((val p:Z)/(d:Z))).re<= |w p.1*w p.2*(∑d∈Ioc P (2*P),eP ((val p:Z)/(d:Z))).re|:=le_abs_self _
   _=w p.1*w p.2*|(∑d∈Ioc P (2*P),eP ((val p:Z)/(d:Z))).re|:=by rw[Xc,Xb al]
   _<=1*‖∑d∈Ioc P (2*P),eP ((val p:Z)/(d:Z))‖:=W1 am (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
   _=‖∑d∈Ioc P (2*P),eP ((val p:Z)/(d:Z))‖:=one_mul _
 have an:∀p∈cm,P< 2*(val p).natAbs:=(by intro p d0;have ad:=XK (Xl d0);have ao:p≠(0,0):=ne_of_mem_erase d0;have ap:(0:ℤ)∈Ioo (-(H:ℤ)) (H:ℤ):=XT ⟨O,O⟩;have aq:=QI x hPNc l ad.1 ad.2 ap ap ao;simpa[val] using aq);set co:=cm.filter (λp=>0< val p/\((val p).natAbs:Z)<=(P:Z)^2/2);set cp:=cm.filter (λp=>val p< 0/\((val p).natAbs:Z)<=(P:Z)^2/2);set cq:=cm.filter (λp=>(P:Z)^2/2< ((val p).natAbs:Z));have ar:∑p∈cm,cn p=(∑p∈co,cn p)+(∑p∈cp,cn p)+∑p∈cq,cn p:=by
  have as:Disjoint co cp:=XA.mpr λ_ _ a0 N=>O;have au:Disjoint (co ∪ cp) cq:=(by rw[XB];intro p a0 N;have av:=(XI N).2;rcases Xm.mp a0 with h|h <;> linarith only[(XI h).2.2,av]);have aw:co ∪ cp ∪ cq=cm:=by
   ext p;simp only[Xm,XE,co,cp,cq];constructor
   ·rintro ((h|h)|h) <;> exact h.1
   ·intro d0
    by_cases ct:(P:Z)^2/2< ((val p).natAbs:Z)
    ·exact Or.inr ⟨d0,ct⟩
    ·have ax:((val p).natAbs:Z)<=(P:Z)^2/2:=Xg ct
     have ay:val p≠0:=(by have:=an p d0;omega);rcases lt_or_gt_of_ne ay with hneg|bo
     ·exact Or.inl (Or.inr ⟨d0,hneg,ax⟩)
     ·exact Or.inl (Or.inl ⟨d0,bo,ax⟩)
  rw[<-aw,sum_union au,sum_union as]
 have az:∑p∈cp,cn p=∑p∈co,cn p/\cp.card=co.card:=by
  have b0:∀p∈cp,(-p.1,-p.2)∈co:=by
   intro p d0;have b1:=XI d0;have ad:=XK (Xl b1.1);have a0:=XS ad.1;have N:=XS ad.2;have b2:val (-p.1,-p.2)=-val p:=(by dsimp only[val];ring);refine XJ ⟨mem_erase.mpr ⟨λcs=>ne_of_mem_erase b1.1 (Prod.ext (by
    have:=Xh Prod.fst cs;omega) (by have:=Xh Prod.snd cs;omega)),
    XL ⟨XT ⟨O,O⟩,XT ⟨O,O⟩⟩⟩,?_,?_⟩
   ·rw[b2];omega
   ·rw[b2,WM];exact b1.2.2
  have b3:∀p∈co,(-p.1,-p.2)∈cp:=by
   intro p d0;have b1:=XI d0;have ad:=XK (Xl b1.1);have a0:=XS ad.1;have N:=XS ad.2;have b2:val (-p.1,-p.2)=-val p:=(by dsimp only[val];ring);refine XJ ⟨mem_erase.mpr ⟨λcs=>ne_of_mem_erase b1.1 (Prod.ext (by
    have:=Xh Prod.fst cs;omega) (by have:=Xh Prod.snd cs;omega)),
    XL ⟨XT ⟨O,O⟩,XT ⟨O,O⟩⟩⟩,?_,?_⟩
   ·rw[b2];omega
   ·rw[b2,WM];exact b1.2.2
  constructor
  ·refine Xy (λp _=>(-p.1,-p.2)) b0
    (λd1 _ d2 _ h=>Prod.ext (by have:=Xh Prod.fst h;omega) (by have:=Xh Prod.snd h;omega)) (λp d0=>⟨(-p.1,-p.2),b3 p d0,Prod.ext (neg_neg _) (neg_neg _)⟩) (λp _=>by dsimp only[cn];rw[show val (-p.1,-p.2)=-val p by dsimp only[val];ring,WM])
  ·refine Finset.card_bij (λp _=>(-p.1,-p.2)) b0
    (λd1 _ d2 _ h=>Prod.ext (by have:=Xh Prod.fst h;omega) (by have:=Xh Prod.snd h;omega)) (λp d0=>⟨(-p.1,-p.2),b3 p d0,Prod.ext (neg_neg _) (neg_neg _)⟩)
 have b4:cl.card<=4*H^2:=by
  have b5:(Ioo (-(H:ℤ)) (H:ℤ)).card<=2*H:=(by rw[Int.card_Ioo];omega);rw[card_product]
  calc (Ioo (-(H:ℤ)) (H:ℤ)).card*(Ioo (-(H:ℤ)) (H:ℤ)).card<=(2*H)*(2*H):=Vj b5 b5
   _=4*H^2:=E
 have b6:co.card<=2*H^2:=by
  have b7:Disjoint co cp:=XA.mpr λ_ _ a0 N=>O;have b8:co ∪ cp⊆cl:=λp d0=>by
   rcases Xm.mp d0 with h|h <;> exact Xl (XI h).1
  have ax:=Xu b8;rw[Xj b7,az.2]at ax;omega
 set cr:ℤ × ℤ->Nat:=λp=>2*(val p).natAbs/(P+1);have b9:Set.InjOn cr (co:Set (ℤ × ℤ)):=(by intro d1 c2 d2 c3 heq;by_contra cu;have a0:=XI c2;have N:=XI c3;have ba:=XK (Xl a0.1);have bb:=XK (Xl N.1);have bc:=QI x hPNc l ba.1 ba.2 bb.1 bb.2 cu;have bd:(d1.1-d2.1)*(cj:ℤ)+(d1.2-d2.2)*(ck:ℤ)=val d1-val d2:=(by dsimp only[val];ring);rw[bd]at bc;have be:((val d1).natAbs:ℤ)=val d1:=WK (W5 a0.2.1);have bf:((val d2).natAbs:ℤ)=val d2:=WK (W5 N.2.1);have bg:(val d1-val d2).natAbs=nD (val d1).natAbs (val d2).natAbs:=(by rw[QH,be,bf]);rw[bg]at bc;have as:=Nat.div_add_mod (2*(val d1).natAbs) (P+1);have bh:=Nat.mod_lt (2*(val d1).natAbs) (O:0< P+1);have au:=Nat.div_add_mod (2*(val d2).natAbs) (P+1);have bi:=Nat.mod_lt (2*(val d2).natAbs) (O:0< P+1);dsimp only[cr]at heq;rw[heq]at as;unfold nD at bc;omega);have bj:∀p∈co,1<=cr p/\cr p<=P:=by
  intro p d0;have b1:=XI d0;have bk:=an p b1.1;have ax:2*(val p).natAbs<=P^2:=(by have:2*((val p).natAbs:Z)<=(P:Z)^2:=(by linarith only[b1.2.2]);exact_mod_cast this);dsimp only[cr];constructor
  ·exact (Vp O).mpr O
  ·have:2*(val p).natAbs< (P+1)*(P+1):=X6;have N:2*(val p).natAbs<=P*(P+1):=X6;exact Nat.div_le_of_le_mul K
 have bl:co.card<=P:=(by have bm:Set.MapsTo cr (co:Set (ℤ × ℤ)) (Icc 1 P:Set Nat):=λp d0=>XN (bj p d0);simpa[VN] using Xw cr bm b9);have bn:∑p∈co,cn p<=6*(P:Z)*(1+log (2*(H:Z)^2))+(P:Z):=by
  have a3:∀p∈co,cn p<=6*(P:Z)*((cr p:Z))⁻¹+1:=(by intro p d0;have b1:=XI d0;have bk:=an p b1.1;have bo:(0:Z)< ((val p).natAbs:Z):=(by exact_mod_cast (O:0< (val p).natAbs));have bp:=kLI (P:=P) (X:=((val p).natAbs:Z)) e bo b1.2.2;have Y:cr p*(P+1)<=2*(val p).natAbs:=(by rw[W6];exact Vo _ _);have bq:(cr p:Z)*(P:Z)<=2*((val p).natAbs:Z):=(by have a0:(cr p*P:Nat)<=2*(val p).natAbs:=X6;exact_mod_cast a0);have br:(0:Z)< (cr p:Z):=(by exact_mod_cast (bj p d0).1);have bs:3*(P:Z)^2/((val p).natAbs:Z)<=6*(P:Z)*((cr p:Z))⁻¹:=(by rw[<-div_eq_mul_inv,WZ bo br];nlinarith only[bq,y]);dsimp only[cn];linarith only[bp,bs]);have bt:∑t∈co.image cr,((t:Z))⁻¹<=1+log (2*(H:Z)^2):=by
   have a0:=Qg (co.image cr) (λt ht=>by
    obtain ⟨p,d0,rfl⟩:=mem_image.mp ht;exact (bj p d0).1)
   rw[card_image_of_injOn b9]at a0;by_cases cs:co.card=0
   ·rw[cs]at a0;simp only[(X4:Icc 1 0=∅),sum_empty]at a0;have bu:0<=log (2*(H:Z)^2):=Wd (by nlinarith only[z,show (1:Z)<=(H:Z) by exact_mod_cast f]);linarith only[a0,bu]
   ·have bv:1<=co.card:=O;have N:=Qf bv;have bw:log (co.card:Z)<=log (2*(H:Z)^2):=Wc (by exact_mod_cast bv) (by exact_mod_cast b6);linarith only[a0,N,bw]
  calc ∑p∈co,cn p<=∑p∈co,(6*(P:Z)*((cr p:Z))⁻¹+1):=Xn a3
   _=6*(P:Z)*(∑p∈co,((cr p:Z))⁻¹)+(co.card:Z):=by rw[Xp,<-Xr];simp
   _=6*(P:Z)*(∑t∈co.image cr,((t:Z))⁻¹)+(co.card:Z):=by rw[sum_image (λa ha b hb h=>b9 ha hb h)]
   _<=6*(P:Z)*(1+log (2*(H:Z)^2))+(P:Z):=by have bx:(co.card:Z)<=(P:Z):=X2 bl;nlinarith only[bt,bx,y]
 set M:=((m+k:Nat):Z);set U:=min (sqrt (2*(H:Z)*M/(P:Z))) ((2*(H:Z)*M)^((1:Z)/6)*(P:Z)^((1:Z)/3));have bz:∑p∈cq,cn p<=4*(H:Z)^2*(103*U):=by
  have a3:∀p∈cq,cn p<=103*U:=by
   intro p d0;have b1:=XI d0;have ad:=XK (Xl b1.1);have a0:=XS ad.1;have N:=XS ad.2;have c0:=eSU (P:=P) (X:=((val p).natAbs:Z)) e b1.2;have c1:((val p).natAbs:Z)<=2*(H:Z)*M:=by
    have c2:p.1.natAbs<=H:=O;have c3:p.2.natAbs<=H:=O;have c4:(val p).natAbs<=H*cj+H*ck:=by
     dsimp only[val]
     calc (p.1*(cj:ℤ)+p.2*(ck:ℤ)).natAbs<= (p.1*(cj:ℤ)).natAbs+(p.2*(ck:ℤ)).natAbs:=Int.natAbs_add_le _ _
      _=p.1.natAbs*cj+p.2.natAbs*ck:=by rw[WN,WN,WJ,WJ]
      _<=H*cj+H*ck:=Nat.add_le_add (Vi _ c2) (Vi _ c3)
    have c5:cj+ck<=2*(m+k):=(by dsimp only[cj,ck];omega);have c6:(val p).natAbs<=2*H*(m+k):=by
     calc (val p).natAbs<=H*(cj+ck):=by linarith only[c4]
      _<=H*(2*(m+k)):=Vh H c5
      _=2*H*(m+k):=E
    dsimp only[M];exact_mod_cast c6
   have c7:min (sqrt (((val p).natAbs:Z)/(P:Z)))
      (((val p).natAbs:Z)^((1:Z)/6)*(P:Z)^((1:Z)/3))<=U:=by
    refine min_le_min ?_ ?_
    ·exact Wi (WW c1 (W5 y))
    ·exact WU
      (V7 (VO _) c1 X5) G
   dsimp only[cn];linarith only[c0,c7]
  have c8:(cq.card:Z)<=4*(H:Z)^2:=by have:cq.card<=cl.card:=Xu λp d0=>Xl (XI d0).1;exact_mod_cast W4 this b4
  calc ∑p∈cq,cn p<=∑ _p∈cq,(103*U):=Xn a3
   _=(cq.card:Z)*(103*U):=by rw[Xq,Xs]
   _<=4*(H:Z)^2*(103*U):=WU c8 (mul_nonneg X5 (le_min (Wh _) G))
 have c9:log (2*(H:Z)^2)<=21/10+(14/10:Z)*(Nat.log 2 H:Z):=by
  have ca:H< 2^(Nat.log 2 H+1):=Vy X4 H;have cb:2*H^2<=2^(2*Nat.log 2 H+3):=by
   calc 2*H^2<=2*(2^(Nat.log 2 H+1))^2:=Vh 2 (Vk (W5 ca) 2)
    _=2^(2*Nat.log 2 H+3):=by rw[<-W8,<-pow_succ'];congr 1;omega
  have cc:log (2*(H:Z)^2)<=((2*Nat.log 2 H+3:Nat):Z)*log 2:=by
   calc log (2*(H:Z)^2)<=log (((2^(2*Nat.log 2 H+3):Nat):Z)):=Wc G (by exact_mod_cast cb)
    _=((2*Nat.log 2 H+3:Nat):Z)*log 2:=by rw[VQ,VR,We]
  have cd:log 2<=7/10:=W4 (W5 Real.log_two_lt_d9) X5;push_cast at cc;nlinarith only[cc,cd,VO (α:=Z) (Nat.log 2 H)]
 have ce:∑d∈Ioc P (2*P),fK H ((cj:Z)/(d:Z))*fK H ((ck:Z)/(d:Z)) <=(3+12*(31/10+(14/10:Z)*(Nat.log 2 H:Z)))*(P:Z)+4*(H:Z)^2*(103*U):=(by rw[a2];have a0:=a9;rw[ar,az.1]at a0;nlinarith only[a0,bn,bz,c9,y]);have cf:=WT ce (G:(0:Z)<=(25/16:Z)/(H:Z)^2);have cg:0<=U:=le_min (Wh _) G;have ch:(25/16:Z)/(H:Z)^2 *((3+12*(31/10+(14/10:Z)*(Nat.log 2 H:Z)))*(P:Z)+4*(H:Z)^2*(103*U)) =(628125/10000+(2625/100:Z)*(Nat.log 2 H:Z))*(P:Z)/(H:Z)^2+(2575/4:Z)*U:=X8;have c6:(628125/10000+(2625/100:Z)*(Nat.log 2 H:Z))*(P:Z)/(H:Z)^2+(2575/4:Z)*U <=(63+27*(Nat.log 2 H:Z))*(P:Z)/(H:Z)^2+644*U:=(by have ci:0<=(P:Z)/(H:Z)^2:=G;have bu:(0:Z)<=(Nat.log 2 H:Z):=VO _;have a0:(628125/10000+(2625/100:Z)*(Nat.log 2 H:Z))*((P:Z)/(H:Z)^2) <=(63+27*(Nat.log 2 H:Z))*((P:Z)/(H:Z)^2):=WU (by linarith only[bu]) ci;have N:(2575/4:Z)*U<=644*U:=(by linarith only[cg]);linarith only[a0,N,(E:(628125/10000+(2625/100:Z)*(Nat.log 2 H:Z))*(P:Z)/(H:Z)^2 =(628125/10000+(2625/100:Z)*(Nat.log 2 H:Z))*((P:Z)/(H:Z)^2)),(E:(63+27*(Nat.log 2 H:Z))*(P:Z)/(H:Z)^2 =(63+27*(Nat.log 2 H:Z))*((P:Z)/(H:Z)^2))]);exact W4 a1 (W4 cf (by rw[ch];exact c6))
private noncomputable def QK (m n k Pmax c:Nat):Nat:=by
 classical
 exact if h:∃a b,iSS m n k Pmax c a b then Classical.choose h else 0
private lemma QL {m k a0 x:Nat}(a:x∈cS m k a0):x∈Ioc m (m+k):=by unfold cS at a;split_ifs at a <;> [exact a;exact (XI a).1]
private lemma QM {m k a0 x:Nat}(a:2<=a0) (b:x∈cS m k a0):¬ a0∣x:=by unfold cS at b;have c:¬ a0<=1:=O;simp only[c,↓reduceIte,XE]at b;exact b.2
private lemma QN {m n k Pmax c J D x y:Nat}(d:Pmax^2< 2*(k+1)*(n+k/2)) (hA1:2*c*Pmax<=n+k/2) (hA2:4*c^2*k<=n+k/2) (hsep:n+k<=m) (_hD:1<=D) (e:x∈cS m k (QK m n k Pmax c)) (f:y∈Ioc n (n+k)) (h:D∣x) (l:D∣y) (o:x/D<=J):(x/D,y/D)∈JK m n k J c:=by
 set j:=x/D;set i:=y/D;have p:j*D=x:=VC h;have q:i*D=y:=VC l;have r:=XO (QL e);have s:=XO f;have t:1<=i:=(by by_contra V;have:i=0:=VJ O;rw[this,zero_mul]at q;omega);have u:i< j:=V1 (a:=D) (by rw[q,p];omega);have v:i*m< j*(n+k):=V1 (a:=D) (by
  calc i*m*D=(i*D)*m:=E
   _=y*m:=by rw[q]
   _<=(n+k)*m:=Vi m s.2
   _< (n+k)*x:=Vq r.1 O
   _=(n+k)*(j*D):=by rw[p]
   _=j*(n+k)*D:=by ring)
 have w:j*n< i*(m+k):=V1 (a:=D) (by
  calc j*n*D=(j*D)*n:=E
   _=x*n:=by rw[p]
   _<=(m+k)*n:=Vi n r.2
   _< (m+k)*y:=Vq s.1 O
   _=(m+k)*(i*D):=by rw[q]
   _=i*(m+k)*D:=by ring)
 have z:(j,i)∈JI m n k J:=(by simp only[JI,XE,XF,XG];exact ⟨⟨⟨O,o⟩,⟨t,O⟩⟩,u,v,w⟩);refine XJ ⟨z,?_⟩;by_contra W;set g:=Nat.gcd j i;have A:0< g:=VZ i O;set a:=j/g;set b:=i/g;have B:g*a=j:=VB (V4 j i);have C:g*b=i:=VB (Nat.gcd_dvd_right j i);have F:1<=b:=(by by_contra V;have:b=0:=VJ O;rw[this,mul_zero]at C;omega);have H:b< a:=Vr (a:=g) (by rw[C,B];exact u);have I:a<=c:=O;have L:b*m< a*(n+k):=Vr (a:=g) (by
  calc g*(b*m)=(g*b)*m:=E
   _=i*m:=by rw[C]
   _< j*(n+k):=v
   _=(g*a)*(n+k):=by rw[B]
   _=g*(a*(n+k)):=by ring)
 have M:a*n< b*(m+k):=Vr (a:=g) (by
  calc g*(a*n)=(g*a)*n:=E
   _=j*n:=by rw[B]
   _< i*(m+k):=w
   _=(g*b)*(m+k):=by rw[C]
   _=g*(b*(m+k)):=by ring)
 have N:iSS m n k Pmax c a b:=Or.inr ⟨F,H,I,VW A,L,M⟩;have P:∃a' b',iSS m n k Pmax c a' b':=⟨a,b,N⟩;have Q:QK m n k Pmax c=Classical.choose P:=(by unfold QK;exact dif_pos P);obtain ⟨X,Y⟩:=XD P;have R:a=QK m n k Pmax c:=(by rw[Q];exact (gUS d hA1 hA2 N Y).1);have S:2<=QK m n k Pmax c:=O;have T:=QM S e;have U:a∣x:=dvd_trans ⟨g,by rw[W6,B]⟩ ⟨D,by rw[p]⟩;rw[R]at U;exact T U
private lemma QO {m n k Pmax c P H p x y:Nat}(d:Pmax^2< 2*(k+1)*(n+k/2)) (hA1:2*c*Pmax<=n+k/2) (hA2:4*c^2*k<=n+k/2) (hsep:n+k<=m) (e:P<=Pmax) (f:4*H*(k+1)<=P) (g:P< p) (h:∃a b,iRs (m+k/2) (n+k/2) P (2*H) a b) (i:x∈cS m k (QK m n k Pmax c)) (j:y∈Ioc n (n+k)) (l:p∣x) (o:p∣y):False:=by
 obtain ⟨a,b,D⟩:=h;have q:=XO (QL i);have r:=XO j;have s:2*H<=P/(2*(k+1)):=(Vp O).mpr K;have t:iRs (m+k/2) (n+k/2) P (P/(2*(k+1))) a b:=⟨D.1,D.2.1,W4 D.2.2.1 s,D.2.2.2.1,D.2.2.2.2⟩;have w:=rLk D K hsep g (u:=x-m) (v:=y-n)
  O O O O (by rwa[VI (W5 q.1)]) (by rwa[VI (W5 r.1)])
 rw[VI (W5 q.1)]at w;have z:iSS m n k Pmax c a b:=Or.inl ⟨P,e,t⟩;have A:∃a' b',iSS m n k Pmax c a' b':=⟨a,b,z⟩;have B:QK m n k Pmax c=Classical.choose A:=(by unfold QK;exact dif_pos A);obtain ⟨F,I⟩:=XD A;have C:a=QK m n k Pmax c:=(by rw[B];exact (gUS d hA1 hA2 z I).1);rw[C]at w;exact QM w.2.2 i w.1
private lemma QP {S:X0 Nat}{f:Nat->Nat}(b:∀x∈S,0< f x) (q:Nat):(∏x∈S,f x).factorization q=∑x∈S,(f x).factorization q:=by
 classical
 induction S using WR with
 | empty=>simp
 | insert a s ha ih =>
  rw[prod_insert ha,sum_insert ha,Jj (b a (mem_insert_self a s)) (Xz λx hx=>b x (mem_insert_of_mem hx)),ih λx hx=>b x (mem_insert_of_mem hx)]
private lemma QQ {N Y:Nat}(_hN:0< N):∑p∈N.primeFactors.filter (λp=>p^(N.factorization p)<=Y),log ((p^(N.factorization p):Nat):Z)<=2*(Y:Z)*log 2:=by
 set i:=N.primeFactors.filter (λp=>p^(N.factorization p)<=Y);have a:0< ∏p∈i,p^(N.factorization p):=Xz λp k=>Vm (VL (XI k).1).pos;have b:(∏p∈i,p^(N.factorization p))∣Ln Y:=by
  refine Jl a (Jh Y) λq hq=>?_;rw[QP (λp k=>Vm (VL (XI k).1).pos),Jt hq];by_cases j:q∈i
  ·rw[<-add_sum_erase i _ j];have c:∑p∈i.erase q,(p^(N.factorization p)).factorization q=0:=(by refine sum_eq_zero λp k=>?_;have d:p≠q:=ne_of_mem_erase k;have e:=VL (XI (Xl k)).1;rw[Jk,Nat.factorization_eq_zero_of_not_dvd (λhd=>d ((Nat.prime_dvd_prime_iff_eq hq e).mp hd).symm),mul_zero]);rw[c,add_zero,Jk,hq.factorization_self,mul_one];exact Vz hq.one_lt (XI j).2
  ·have f:∑p∈i,(p^(N.factorization p)).factorization q=0:=(by refine sum_eq_zero λp k=>?_;have d:p≠q:=λheq=>j (heq ▸ k);have e:=VL (XI k).1;rw[Jk,Nat.factorization_eq_zero_of_not_dvd (λhd=>d ((Nat.prime_dvd_prime_iff_eq hq e).mp hd).symm),mul_zero]);rw[f];exact Nat.zero_le _
 have g:∏p∈i,p^(N.factorization p)<=2^(2*Y):=W4 (Vw (Jh Y) b) (by
   calc Ln Y<=4^Y:=l4p Y
    _=2^(2*Y):=by rw[W8];rfl)
 have h:∑p∈i,log ((p^(N.factorization p):Nat):Z) =log ((∏p∈i,p^(N.factorization p):Nat):Z):=(by rw[Nat.cast_prod,Real.log_prod];intro p k;exact Xa (by exact_mod_cast Vm (VL (XI k).1).pos));rw[h]
 calc log ((∏p∈i,p^(N.factorization p):Nat):Z)<= log (((2^(2*Y):Nat):Z)):=Wc (by exact_mod_cast a) (by exact_mod_cast g)
  _=2*(Y:Z)*log 2:=by rw[VQ,VR,We];push_cast;ring
private lemma QR {m n k a0 p:Nat}(heq:lI m k=lI n k) (a:p∈((cS m k a0).lcm id).primeFactors):(∃x∈cS m k a0,p^(((cS m k a0).lcm id).factorization p)∣x)/\(∃y∈Ioc n (n+k),p^(((cS m k a0).lcm id).factorization p)∣y)/\p^(((cS m k a0).lcm id).factorization p)<=m+k:=by set S:=cS m k a0;set N:=S.lcm id;set e:=N.factorization p;have b:p.Prime:=VL a;have c:∀x∈S,0< x:=λ_ r=>Jb (QL r);have d:0< N:=Jd c;have f:1<=e:=(by have g:e≠0:=(by have i:p∣N:=Nat.dvd_of_mem_primeFactors a;exact Finsupp.mem_support_iff.mp ((Nat.mem_primeFactors_of_ne_zero (Vv d)).mp a |> λh =>Nat.Prime.factorization_pos_of_dvd b (Vv d) i |> λhpos =>Finsupp.mem_support_iff.mpr (Vv hpos)));omega);obtain ⟨x,r,s⟩:=Jr c b f le_rfl;have j:=XO (QL r);have l:p^e<=m+k:=W4 (Vw O s) j.2;have o:p^e∣lI n k:=(by rw[<-heq];exact dvd_trans s (Finset.dvd_lcm (QL r)));have q:e<=(lI n k).factorization p:=(b.pow_dvd_iff_le_factorization (Vv (Jg n k))).mp o;obtain ⟨y,t,u⟩:=Jr (λ_ h=>Jb h) b f q;exact ⟨⟨x,r,s⟩,⟨y,t,u⟩,l⟩
private lemma QS {m n k Pmax a Y Q:Nat}(b:Pmax^2< 2*(k+1)*(n+k/2)) (hA1:2*a*Pmax<=n+k/2) (hA2:4*a^2*k<=n+k/2) (c:1<=m) (hsep:n+k<=m) (d:k^2< 4*m) (e:1<=a) (f:1<=Q) (heq:lI m k=lI n k):let N:=(cS m k (QK m n k Pmax a)).lcm id
  ∑p∈N.primeFactors.filter (λp=>Y< p^(N.factorization p)/\2<=N.factorization p),log ((p^(N.factorization p):Nat):Z) <=((Nat.sqrt Q:Z) +(16*(k:Z)*(((m+k)/Q:Nat):Z)^2/(m:Z) +4*(((m+k)/Q:Nat):Z)/(a:Z))*(Nat.log 2 (m+k):Z)) *log ((m+k:Nat):Z):=by
 classical
 set a0:=QK m n k Pmax a;set S:=cS m k a0;set N:=S.lcm id;set ap:=N.primeFactors.filter (λp=>Y< p^(N.factorization p)/\2<=N.factorization p);set aq:=ap.filter (λp=>p^(N.factorization p)<=Q);set ar:=ap.filter (λp=>Q< p^(N.factorization p));have g:ap.card=aq.card+ar.card:=by
  have i:Disjoint aq ar:=XA.mpr λ_ _ al am=>O;have l:aq ∪ ar=ap:=by
   ext p;simp only[Xm,XE,aq,ar];constructor
   ·rintro (h|h) <;> exact h.1
   ·intro h;by_cases ay:p^(N.factorization p)<=Q
    ·exact Or.inl ⟨h,ay⟩
    ·exact Or.inr ⟨h,O⟩
  rw[<-l,Xj i]
 have o:aq.card<=Nat.sqrt Q:=(by have q:aq⊆Icc 1 (Nat.sqrt Q):=(by intro p b1;have s:=XI b1;have t:=XI s.1;have u:=VL t.1;have v:p^2<=Q:=W4 (Vl u.pos t.2.2) s.2;exact XN ⟨u.pos,VU.mpr (by rwa[<-sq])⟩);simpa[VN] using Xu q);set as:=(m+k)/Q;have w:ar.card<=(JK m n k as a).card*Nat.log 2 (m+k):=by
  let av:Nat->Nat:=λp =>if h:p∈N.primeFactors then Classical.choose (QR heq h).1 else 0;let aw:Nat->Nat:=λp =>if h:p∈N.primeFactors then Classical.choose (QR heq h).2.1 else 0;let ax:Nat->(Nat × Nat) × Nat:=λp =>((av p/p^(N.factorization p),aw p/p^(N.factorization p)),N.factorization p);set au:X0 ((Nat × Nat) × Nat):=JK m n k as a×ˢIcc 2 (Nat.log 2 (m+k));have x:Set.MapsTo ax (ar:Set Nat) (au:Set ((Nat × Nat) × Nat)):=by
   intro p b1;have s:=XI b1;have t:=XI s.1;have u:=VL t.1;have y:=QR heq t.1;have B:=XD y.1;have C:=XD y.2.1;have F:av p=Classical.choose y.1:=dif_pos t.1;have H:aw p=Classical.choose y.2.1:=dif_pos t.1;set D:=p^(N.factorization p);have I:1<=D:=Vm u.pos;have L:=XO (QL B.1);have M:av p/D<=as:=by
    rw[F];apply (Vp O).mpr
    calc (Classical.choose y.1/D)*Q<=(Classical.choose y.1/D)*D:=Vh _ (W5 s.2)
     _=Classical.choose y.1:=VC B.2
     _<=m+k:=L.2
   have P:=QN b hA1 hA2 hsep I
    (F ▸ B.1) (H ▸ C.1) (F ▸ B.2) (H ▸ C.2) M
   have R:N.factorization p<=Nat.log 2 (m+k):=Vz X4 (W4 (Vk u.two_le _) y.2.2);exact mem_coe.mpr (XL ⟨P,XN ⟨t.2.2,R⟩⟩)
  have T:Set.InjOn ax (ar:Set Nat):=by
   intro b2 b3 b4 v b5;by_contra az;have U:=XI (XI b3).1;have V:=XI (XI v).1;have W:=QR heq U.1;have X:=QR heq V.1;have a1:=XD W.1;have a2:=XD X.1;have a3:av b2=Classical.choose W.1:=dif_pos U.1;have a4:av b4=Classical.choose X.1:=dif_pos V.1;have a5:N.factorization b2=N.factorization b4:=Xh Prod.snd b5;have a6:av b2/b2^(N.factorization b2)=av b4/b4^(N.factorization b4):=Xh (λz=>z.1.1) b5;set r:=N.factorization b2;set j:=av b2/b2^r;have a7:2<=r:=U.2.2;have a8:=XO (QL a1.1);have a9:=XO (QL a2.1);have aa:j*b2^r=Classical.choose W.1:=(by rw[<-a3];exact VC (a3 ▸ a1.2));have ab:j*b4^r=Classical.choose X.1:=(by have ac:b4^r∣Classical.choose X.1:=(by simpa[a5] using a2.2);have:j=av b4/b4^r:=(by rw[<-a5]at a6;exact a6);rw[this,a4];exact VC ac);have ad:1<=j:=(by by_contra b0;have:j=0:=VJ O;rw[this,zero_mul]at aa;omega);have ae:1<=b2:=(VL U.1).pos;have af:1<=b4:=(VL V.1).pos;rcases lt_or_gt_of_ne az with hlt|hgt
   ·exact rPU d ad a7 ae hlt O O
   ·exact rPU d ad a7 af hgt O O
  have ag:=Xw ax x T;dsimp only[au]at ag;rw[card_product,VN]at ag;exact W4 ag (Vh _ O)
 have ah:0<=log ((m+k:Nat):Z):=Wd (by exact_mod_cast (O:1<=m+k));have ai:∑p∈ap,log ((p^(N.factorization p):Nat):Z) <=(ap.card:Z)*log ((m+k:Nat):Z):=by
  calc
   ∑p∈ap,log ((p^(N.factorization p):Nat):Z)<= ∑ _p∈ap,log ((m+k:Nat):Z):=by
     refine Xn λp b1=>?_;have u:=VL (XI b1).1;have y:=QR heq (XI b1).1;exact Wc (by exact_mod_cast Vm u.pos) (by exact_mod_cast y.2.2)
   _=(ap.card:Z)*log ((m+k:Nat):Z):=by rw[Xq,Xs]
 have aj:=JS (m:=m) (n:=n) (k:=k) (J:=as) (A:=a) c O e;have ak:(ap.card:Z)<=(Nat.sqrt Q:Z) +(16*(k:Z)*(as:Z)^2/(m:Z)+4*(as:Z)/(a:Z))*(Nat.log 2 (m+k):Z):=(by have al:(ap.card:Z)=(aq.card:Z)+(ar.card:Z):=(by exact_mod_cast g);have am:(aq.card:Z)<=(Nat.sqrt Q:Z):=(by exact_mod_cast o);have an:(ar.card:Z)<=((JK m n k as a).card:Z)*(Nat.log 2 (m+k):Z):=(by exact_mod_cast w);have ao:((JK m n k as a).card:Z)*(Nat.log 2 (m+k):Z) <=(16*(k:Z)*(as:Z)^2/(m:Z)+4*(as:Z)/(a:Z))*(Nat.log 2 (m+k):Z):=WU aj (VO _);linarith only[al,am,an,ao]);exact W4 ai (WU ak ah)
private lemma QT {m n k Pmax c Y:Nat}(e:Pmax^2< 2*(k+1)*(n+k/2)) (hA1:2*c*Pmax<=n+k/2) (hA2:4*c^2*k<=n+k/2) (hk:1<=k) (hsep:n+k<=m) (hY10:10<=Y) (hYP:Y<=Pmax) (hPNc:Pmax< 2*(n+k/2)) (heq:lI m k=lI n k) (f:∀s∈XZ (Nat.log 2 (Pmax/Y)+1),1<=min (2^s*Y/(4*(k+1))) (Nat.sqrt (2^s*Y*(Nat.log 2 k)^3/k))):let N:=(cS m k (QK m n k Pmax c)).lcm id
  ∑p∈N.primeFactors.filter (λp=>Y< p/\p<=Pmax/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z) <=∑s∈XZ (Nat.log 2 (Pmax/Y)+1),(let P_s:=2^s*Y
     let H_s:=min (P_s/(4*(k+1))) (Nat.sqrt (P_s*(Nat.log 2 k)^3/k))
     ((63+27*(Nat.log 2 H_s:Z))*(P_s:Z)/(H_s:Z)^2 +
     644*min (sqrt (2*(H_s:Z)*((m+k:Nat):Z)/(P_s:Z)))
      ((2*(H_s:Z)*((m+k:Nat):Z))^((1:Z)/6)*(P_s:Z)^((1:Z)/3))) *
     log ((2*P_s:Nat):Z)):=by
 set a0:=QK m n k Pmax c;set N:=(cS m k a0).lcm id;set V:=N.primeFactors.filter (λp=>Y< p/\p<=Pmax/\N.factorization p=1);set W:=Nat.log 2 (Pmax/Y);let a2:Nat->X0 Nat:=λs=>V.filter (λp=>2^s*Y< p/\p<=2*(2^s*Y));have g:V⊆(XZ (W+1)).biUnion a2:=(by intro p a5;have h:=(XI a5).2;set s:=Nat.log 2 ((p-1)/Y);have i:1<=(p-1)/Y:=(Vp O).mpr O;have j:s<=W:=VH (VD O);have hlo:2^s*Y<=p-1:=(Vp O).mp (Vs 2 O);have l:(p-1)/Y< 2^(s+1):=Vy X4 ((p-1)/Y);have hhi:p-1< 2^(s+1)*Y:=(by have o:=Vt (p-1) (O:0< Y);have q:p-1< Y*2^(s+1):=W3 o (Vh Y O);nlinarith);have r:2^(s+1)*Y=2*(2^s*Y):=(by rw[pow_succ'];ring);refine mem_biUnion.mpr ⟨s,XV O,XJ ⟨a5,O,O⟩⟩);have t:∀p,0<=log ((p^(N.factorization p):Nat):Z):=λp=>by
  by_cases a3:p^(N.factorization p)=0
  ·simp[a3]
  ·exact Wd (by exact_mod_cast (O:1<=p^(N.factorization p)))
 calc
  ∑p∈V,log ((p^(N.factorization p):Nat):Z)<= ∑p∈(XZ (W+1)).biUnion a2,log ((p^(N.factorization p):Nat):Z):=Xv g λp _ _=>t p
  _<=∑s∈XZ (W+1),∑p∈a2 s,log ((p^(N.factorization p):Nat):Z):=JO _ _ _ t
  _<=_:=by
    refine Xn λs hs=>?_;dsimp only;set X:=2^s*Y;set a1:=min (X/(4*(k+1))) (Nat.sqrt (X*(Nat.log 2 k)^3/k));have w:1<=a1:=f s hs;have z:10<=X:=W4 hY10 (V0 Y (Vm X4));have A:X<=Pmax:=by
     have B:s<=W:=(by have:=XU hs;omega);have C:2^s<=Pmax/Y:=W4 (Vl X4 B)
      (Vs 2 (by have:1<=Pmax/Y:=(Vp O).mpr O;omega))
     calc X=2^s*Y:=rfl
      _<=(Pmax/Y)*Y:=Vi Y C
      _<=Pmax:=by rw[W6];exact Vo Pmax Y
    have D:4*a1*(k+1)<=X:=(by have o:a1<=X/(4*(k+1)):=min_le_left _ _;have q:4*(k+1)*a1<=X:=W4 (Vh _ o) (Vo _ _);linarith only[q]);have F:0<=log ((2*X:Nat):Z):=Wd (by exact_mod_cast (O:1<=2*X));by_cases a4:∃a b,iRs (m+k/2) (n+k/2) X (2*a1) a b
    ·have H:a2 s=∅:=by ext p;simp only[notMem_empty,iff_false];intro a5;have h:=XI a5;have I:=XI h.1;have J:=QR heq I.1;obtain ⟨x,a7,a8⟩:=J.1;obtain ⟨y,a9,aa⟩:=J.2.1;rw[I.2.2.2,pow_one]at a8 aa;exact QO e hA1 hA2 hsep A D h.2.1 a4 a7 a9 a8 aa
     rw[H,sum_empty];have L:0<=min (sqrt (2*(a1:Z)*((m+k:Nat):Z)/(X:Z)))
       ((2*(a1:Z)*((m+k:Nat):Z))^((1:Z)/6)*(X:Z)^((1:Z)/3)):=
      le_min (Wh _) G
     exact mul_nonneg (add_nonneg G (mul_nonneg X5 L)) F
    ·have M:a2 s⊆Ioc X (2*X):=λp a5=>XP (XI a5).2
     have P:∀d∈a2 s,(∃u∈Icc 1 k,d∣m+u)/\(∃v∈Icc 1 k,d∣n+v):=(by intro d a6;have Q:=XI (XI a6).1;have J:=QR heq Q.1;obtain ⟨x,a7,ab⟩:=J.1;obtain ⟨y,a9,ac⟩:=J.2.1;rw[Q.2.2.2,pow_one]at ab ac;have R:=XO (QL a7);have S:=XO a9;exact ⟨⟨x-m,XN ⟨O,O⟩,by rwa[VI (W5 R.1)]⟩,⟨y-n,XN ⟨O,O⟩,by rwa[VI (W5 S.1)]⟩⟩);have T:=QJ hk z w D hsep (W2 A hPNc) a4 M P;have U:∑p∈a2 s,log ((p^(N.factorization p):Nat):Z) <=((a2 s).card:Z)*log ((2*X:Nat):Z):=by
      calc
       ∑p∈a2 s,log ((p^(N.factorization p):Nat):Z)<= ∑ _p∈a2 s,log ((2*X:Nat):Z):=by
         refine Xn λp a5=>?_;have h:=XI a5;have I:=XI h.1;rw[I.2.2.2,pow_one];exact Wc (by exact_mod_cast (O:0< p)) (by exact_mod_cast h.2.2)
       _=((a2 s).card:Z)*log ((2*X:Nat):Z):=by rw[Xq,Xs]
     exact W4 U (WU T F)
private lemma QU {m n k Pmax a:Nat}(b:Pmax^2< 2*(k+1)*(n+k/2)) (hA1:2*a*Pmax<=n+k/2) (hA2:4*a^2*k<=n+k/2) (c:1<=m) (hsep:n+k<=m) (hk:2<=k) (d:1<=a) (hPmax2:2<=Pmax) (heq:lI m k=lI n k):let N:=(cS m k (QK m n k Pmax a)).lcm id
  ∑p∈N.primeFactors.filter (λp=>Pmax< p/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z) <=((16*(k:Z)^3/(m:Z)+8*(k:Z)/(a:Z))*((Nat.log 2 k+1:Nat):Z) +(16*(k:Z)*(((m+k)/Pmax:Nat):Z)^2/(m:Z) +4*(((m+k)/Pmax:Nat):Z)/(a:Z))) *log ((m+k:Nat):Z):=by
 classical
 set a0:=QK m n k Pmax a;set N:=(cS m k a0).lcm id;set an:=N.primeFactors.filter (λp=>Pmax< p/\N.factorization p=1);let ar:Nat->Nat:=λp =>if h:p∈N.primeFactors then Classical.choose (QR heq h).1 else 0;let as:Nat->Nat:=λp =>if h:p∈N.primeFactors then Classical.choose (QR heq h).2.1 else 0;let au:Nat->Nat × Nat:=λp=>(ar p/p,as p/p);set ao:=an.filter (λp=>(au p).1<=k/2);set ap:=an.filter (λp=>k/2< (au p).1);have e:an.card=ao.card+ap.card:=by
  have i:Disjoint ao ap:=XA.mpr λ_ _ P Q=>O;have l:ao ∪ ap=an:=by
   ext p;simp only[Xm,XE,ao,ap];constructor
   ·rintro (h|h) <;> exact h.1
   ·intro h;by_cases av:(au p).1<=k/2
    ·exact Or.inl ⟨h,av⟩
    ·exact Or.inr ⟨h,O⟩
  rw[<-l,Xj i]
 have o:∀p∈ao,au p∈JK m n k (k/2) a:=by
  intro p ax;have r:=XI ax;have u:=XI r.1;have v:=QR heq u.1;have w:=XD v.1;have x:=XD v.2.1;have y:ar p=Classical.choose v.1:=dif_pos u.1;have z:as p=Classical.choose v.2.1:=dif_pos u.1;have A:p∣Classical.choose v.1:=by convert w.2 using 1;dsimp only[N]at u;rw[u.2.2,pow_one]
  have B:p∣Classical.choose v.2.1:=by convert x.2 using 1;dsimp only[N]at u;rw[u.2.2,pow_one]
  exact QN b hA1 hA2 hsep O
   (y ▸ w.1) (z ▸ x.1) (y ▸ A) (z ▸ B) r.2
 have C:(ao.card:Z) <=(16*(k:Z)^3/(m:Z)+8*(k:Z)/(a:Z))*((Nat.log 2 k+1:Nat):Z):=by
  have D:=Xx (s:=ao) (t:=JK m n k (k/2) a)
   (g:=au) (f:=λ_=>(1:Z)) o
  have F:(ao.card:Z) =∑q∈JK m n k (k/2) a,((ao.filter (λp=>au p=q)).card:Z):=(by simpa using D.symm);rw[F];refine W4 (Xn λq hq=>?_) (JU c O hk d);have H:0< q.1:=(by have:=XM (XK (XI (XI hq).1).1).1;omega);have I:ao.filter (λp=>au p=q)⊆Ioc (m/q.1) ((m+k)/q.1):=by
   intro p ax;have r:=XI ax;have u:=XI (XI r.1).1;have v:=QR heq u.1;have w:=XD v.1;have y:ar p=Classical.choose v.1:=dif_pos u.1;have A:p∣Classical.choose v.1:=by convert w.2 using 1;dsimp only[N]at u;rw[u.2.2,pow_one]
   have J:q.1*p=Classical.choose v.1:=(by have:q.1=ar p/p:=(Xh Prod.fst r.2).symm;rw[this,y];exact VC A);have L:=XO (QL w.1);refine XP ⟨?_,?_⟩
   ·exact Vr (W2 (Vo m q.1) O)
   ·exact (Vp H).mpr (by rw[W6];omega)
  have M:(ao.filter (λp=>au p=q)).card<=k/q.1+1:=(by have P:=Xu I;rw[Nat.card_Ioc]at P;have Q:=Jw (s:=m) (O:1<=k) H;have R:(k-1)/q.1<=k/q.1:=VD O;omega);exact_mod_cast M
 set aq:=(m+k)/Pmax;have S:(ap.card:Z) <=16*(k:Z)*(aq:Z)^2/(m:Z)+4*(aq:Z)/(a:Z):=by
  have T:Set.MapsTo au (ap:Set Nat) (JK m n k aq a:Set (Nat × Nat)):=by
   intro p ax;have r:=XI ax;have u:=XI r.1;have v:=QR heq u.1;have w:=XD v.1;have x:=XD v.2.1;have y:ar p=Classical.choose v.1:=dif_pos u.1;have z:as p=Classical.choose v.2.1:=dif_pos u.1;have A:p∣Classical.choose v.1:=by convert w.2 using 1;dsimp only[N]at u;rw[u.2.2,pow_one]
   have B:p∣Classical.choose v.2.1:=by convert x.2 using 1;dsimp only[N]at u;rw[u.2.2,pow_one]
   have L:=XO (QL w.1);have U:ar p/p<=aq:=by
    rw[y];apply (Vp O).mpr
    calc (Classical.choose v.1/p)*Pmax<=(Classical.choose v.1/p)*p:=Vh _ (W5 u.2.1)
     _=Classical.choose v.1:=VC A
     _<=m+k:=L.2
   exact QN b hA1 hA2 hsep O
    (y ▸ w.1) (z ▸ x.1) (y ▸ A) (z ▸ B) U
  have V:Set.InjOn au (ap:Set Nat):=by
   intro ay az b0 b1 b2;by_contra aw;have W:=XI az;have X:=XI W.1;have Y:=XI b1;have a1:=XI Y.1;have a2:=QR heq X.1;have a3:=QR heq a1.1;have a4:=XD a2.1;have a5:=XD a3.1;have a6:ar ay=Classical.choose a2.1:=dif_pos X.1;have a7:ar b0=Classical.choose a3.1:=dif_pos a1.1;have a8:ay∣Classical.choose a2.1:=by convert a4.2 using 1;dsimp only[N]at X;rw[X.2.2,pow_one]
   have a9:b0∣Classical.choose a3.1:=by convert a5.2 using 1;dsimp only[N]at a1;rw[a1.2.2,pow_one]
   set j:=(au ay).1;have aa:k/2< j:=W.2;have ab:j*ay=Classical.choose a2.1:=(by dsimp only[j,au];rw[a6];exact VC a8);have ac:j*b0=Classical.choose a3.1:=(by have:j=ar b0/b0:=Xh Prod.fst b2;rw[this,a7];exact VC a9);have ad:=XO (QL a4.1);have ae:=XO (QL a5.1);have af:ay % 2=1:=by
    rcases (VL X.1).eq_two_or_odd with Q|hodd
    ·omega
    ·exact hodd
   have ag:b0 % 2=1:=by
    rcases (VL a1.1).eq_two_or_odd with Q|hodd
    ·omega
    ·exact hodd
   rcases lt_or_gt_of_ne aw with hlt|hgt
   ·have ah:ay+2<=b0:=O
    have:j*ay+2*j<=j*b0:=by
     calc j*ay+2*j=j*(ay+2):=E
      _<=j*b0:=Vh j ah
    omega
   ·have ah:b0+2<=ay:=O
    have:j*b0+2*j<=j*ay:=by
     calc j*b0+2*j=j*(b0+2):=E
      _<=j*ay:=Vh j ah
    omega
  have ai:ap.card<=(JK m n k aq a).card:=Xw au T V;exact W4 (by exact_mod_cast ai) (JS c O d)
 have aj:0<=log ((m+k:Nat):Z):=Wd (by exact_mod_cast (O:1<=m+k));have ak:∑p∈an,log ((p^(N.factorization p):Nat):Z) <=(an.card:Z)*log ((m+k:Nat):Z):=by
  calc
   ∑p∈an,log ((p^(N.factorization p):Nat):Z)<= ∑ _p∈an,log ((m+k:Nat):Z):=by
     refine Xn λp ax=>?_;have al:=VL (XI ax).1;have v:=QR heq (XI ax).1;exact Wc (by exact_mod_cast Vm al.pos) (by exact_mod_cast v.2.2)
   _=(an.card:Z)*log ((m+k:Nat):Z):=by rw[Xq,Xs]
 have am:(an.card:Z) <=(16*(k:Z)^3/(m:Z)+8*(k:Z)/(a:Z))*((Nat.log 2 k+1:Nat):Z) +(16*(k:Z)*(aq:Z)^2/(m:Z)+4*(aq:Z)/(a:Z)):=(by have P:(an.card:Z)=(ao.card:Z)+(ap.card:Z):=(by exact_mod_cast e);linarith only[P,C,S]);exact W4 ak (WU am aj)
private lemma QV {N Y Pmax:Nat}(a:0< N):log (N:Z)<=(∑p∈N.primeFactors.filter (λp=>p^(N.factorization p)<=Y),log ((p^(N.factorization p):Nat):Z))+(∑p∈N.primeFactors.filter (λp=>Y< p^(N.factorization p)/\2<=N.factorization p),log ((p^(N.factorization p):Nat):Z))+(∑p∈N.primeFactors.filter (λp=>Y< p/\p<=Pmax/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z))+(∑p∈N.primeFactors.filter (λp=>Pmax< p/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z)):=by
 set o:=N.primeFactors.filter (λp=>p^(N.factorization p)<=Y);set q:=N.primeFactors.filter (λp=>Y< p^(N.factorization p)/\2<=N.factorization p);set r:=N.primeFactors.filter (λp=>Y< p/\p<=Pmax/\N.factorization p=1);set t:=N.primeFactors.filter (λp=>Pmax< p/\N.factorization p=1);have b:N.primeFactors⊆o ∪ q ∪ r ∪ t:=by
  intro p v;have c:=VL v;have d:=Nat.dvd_of_mem_primeFactors v;have e:1<=N.factorization p:=Nat.Prime.factorization_pos_of_dvd c (Vv a) d;simp only[Xm,XE,o,q,r,t];by_cases k:p^(N.factorization p)<=Y
  ·exact Or.inl (Or.inl (Or.inl ⟨v,k⟩))
  ·by_cases l:2<=N.factorization p
   ·exact Or.inl (Or.inl (Or.inr ⟨v,O,l⟩))
   ·have g:N.factorization p=1:=O
    have h:Y< p:=(by rw[g,pow_one]at k;omega);by_cases n:p<=Pmax
    ·exact Or.inl (Or.inr ⟨v,h,n,g⟩)
    ·exact Or.inr ⟨v,O,g⟩
 have i:∀p,0<=log ((p^(N.factorization p):Nat):Z):=λp=>by
  by_cases u:p^(N.factorization p)=0
  ·simp[u]
  ·exact Wd (by exact_mod_cast (O:1<=p^(N.factorization p)))
 have j:∀A B:X0 Nat,∑p∈A ∪ B,log ((p^(N.factorization p):Nat):Z) <=(∑p∈A,log ((p^(N.factorization p):Nat):Z)) +∑p∈B,log ((p^(N.factorization p):Nat):Z):=λA B=>by
  have k:=sum_union_inter (s₁:=A) (s₂:=B) (f:=λp=>log ((p^(N.factorization p):Nat):Z));have l:0<=∑p∈A ∩ B,log ((p^(N.factorization p):Nat):Z):=Xo λp _=>i p;linarith only[k,l]
 rw[QG a];have m:=Xv b λp _ _=>i p;have k:=j (o ∪ q ∪ r) t;have l:=j (o ∪ q) r;have n:=j o q;linarith only[m,k,l,n]
private structure QW (m n k:Nat):Prop where
 Za:KCb<=k
 Zb:n+k<=m
 Zc:k^2*(Nat.log 2 k)^2<=50*m
 Zd:m^10<=k^31
 Ze:lI m k=lI n k
private def cY (k:Nat):Nat:=(k*Nat.log 2 k)/10
private def QX (n k:Nat):Nat:=Nat.sqrt n*Nat.log 2 k
private def QY (n k:Nat):Nat:=min ((n+k/2)/(2*QX n k)) (Nat.sqrt ((n+k/2)/(4*k)))
private def QZ (k s:Nat):Nat:=2^s*cY k
private def Q0 (k s:Nat):Nat:=QZ k s/(4*(k+1))
private def Q1 (k s:Nat):Nat:=Nat.sqrt (QZ k s*(Nat.log 2 k)^3/k)
private def Q2 (k s:Nat):Nat:=min (Q0 k s) (Q1 k s)
private structure Q3 (m n k:Nat):Prop where
 Zf:1048576<=Nat.log 2 k
 Zg:0< k
 Zh:2^60<=k
 Zi:2^Nat.log 2 k<=k
 Zj:k< 2^(Nat.log 2 k+1)
 Zk:1<=m
 Zl:0< n
 Zm:k^2<=m
 Zn:k^2< 4*m
 Zo:m+k<=2*m
 Zp:m<=5*n
 Zq:k^2*(Nat.log 2 k)^2<=250*n
 Zr:m+k< 2^(4*Nat.log 2 k)
 Zs:QX n k< 2^(2*Nat.log 2 k-1)
 Zt:(QX n k)^2< 2*(k+1)*(n+k/2)
 Zu:2*QY n k*QX n k<=n+k/2
 Zv:4*(QY n k)^2*k<=n+k/2
 Zw:10<=cY k
 Zx:cY k<=QX n k
 Zy:QX n k< 2*(n+k/2)
 Zz:2<=QX n k
 ZA:10<=QY n k
 ZB:m<=100*k*(QY n k)^2
private lemma Q4 {m n k:Nat} (C:QW m n k):Q3 m n k:=by
 set L:=Nat.log 2 k;have hL:ECb<=L:=Vz X4 C.Za;dsimp only[ECb]at hL;have hk_pos:0< k:=Nat.pos_of_ne_zero λh0=>by simp[L,h0]at hL
 have h2L:2^L<=k:=Vs 2 (Vv hk_pos);have hk2L1:k< 2^(L+1):=Vy X4 k;have hk_big:2^60<=k:=(by simpa using QF hL (a:=0) (b:=60) X4 X4);have c:L^2<=k:=(by simpa using QF hL (a:=2) (b:=0) X4 X4);have d:L^20<=k:=(by simpa using QF hL (a:=20) (b:=0) X4 X4);have hk2_le_m:k^2<=m:=(by have e:50*k^2<=k^2*L^2:=(by rw[W6];exact Vh _ X6);have f:50*k^2<=50*m:=W4 e C.Zc;omega);have hm_pos:1<=m:=(by have:1<=k^2:=Vm hk_pos;omega);have hk2_lt_4m:k^2< 4*m:=(by nlinarith only[hk2_le_m,hm_pos]);have hmk_le_2m:m+k<=2*m:=(by have:k<=m:=W4 (VE (X4:2≠0) k) hk2_le_m;omega);have g:m+k< 4*(n+k):=JC (W4 (X4:2<=2^60) hk_big) C.Zb C.Ze;have hm_le_5n:m<=5*n:=(by have h:16<=k:=W4 (X4:16<=2^60) hk_big;have:16*k<=m:=W4 (Vi k h) (by rw[<-sq];exact hk2_le_m);omega);have hn_ge:k^2*L^2<=250*n:=W4 C.Zc O;have hn_pos:0< n:=(by have i:0< k^2*L^2:=Vn (Vm hk_pos) (Vm O);omega);have hmk_lt_4L:m+k< 2^(4*L):=by
  by_contra J;have e:(2^(4*L))^10<=(m+k)^10:=Vk (Nat.le_of_not_lt J) 10;have f:(m+k)^10<=2^10*m^10:=W4 (Vk hmk_le_2m 10) (by rw[mul_pow]);have j:2^10*m^10< 2^(31*L+41):=by
   calc 2^10*m^10<=2^10*k^31:=Vh _ C.Zd
    _< 2^10*(2^(L+1))^31:=Vq (VG hk2L1 X4) X4
    _=2^(31*L+41):=by rw[<-W8,<-W9];congr 1;ring
  have l:2^(31*L+41)<=(2^(4*L))^10:=(by rw[<-W8];exact Vl X4 O);omega
 have o:(Nat.sqrt n)^2<=n:=(by rw[sq];exact VT n);have hPmax_lt:QX n k< 2^(2*L-1):=by
  have p:(QX n k)^2<=m*L^2:=(by unfold QX;rw[mul_pow];exact Vi _ (W4 o (by have:=C.Zb;omega)));have q:(m*L^2)^10< (2^(4*L-2))^10:=by
   calc (m*L^2)^10=m^10*L^20:=by rw[mul_pow,<-W8]
    _<=k^31*k:=Vj C.Zd d
    _=k^32:=by rw[<-pow_succ]
    _< (2^(L+1))^32:=VG hk2L1 X4
    _=2^(32*L+32):=by rw[<-W8];congr 1;ring
    _<=2^((4*L-2)*10):=Vl X4 O
    _=(2^(4*L-2))^10:=W8 2 _ 10
  have r:m*L^2< 2^(4*L-2):=(by by_contra J;exact VK.mpr (Vk (Nat.le_of_not_lt J) 10) q);have s:(QX n k)^2< (2^(2*L-1))^2:=(by rw[<-W8,(O:(2*L-1)*2=4*L-2)];exact W2 p r);by_contra J;exact VK.mpr (Vk (Nat.le_of_not_lt J) 2) s
 have hPmax_sq:(QX n k)^2< 2*(k+1)*(n+k/2):=by
  have e:(QX n k)^2<=n*L^2:=(by unfold QX;rw[mul_pow];exact Vi _ o);have f:n*L^2<=n*k:=Vh n c;have j:n*k< 2*(k+1)*(n+k/2):=by
   calc n*k< 2*k*n:=by nlinarith only[hn_pos,hk_pos]
    _<=2*(k+1)*(n+k/2):=Vj O O
  exact W2 (W4 e f) j
 have hA1:2*QY n k*QX n k<=n+k/2:=by
  have e:QY n k<=(n+k/2)/(2*QX n k):=min_le_left _ _
  calc 2*QY n k*QX n k=(2*QX n k)*QY n k:=E
   _<=(2*QX n k)*((n+k/2)/(2*QX n k)):=Vh _ e
   _<=n+k/2:=Vo _ _
 have hA2:4*(QY n k)^2*k<=n+k/2:=by
  have e:QY n k<=Nat.sqrt ((n+k/2)/(4*k)):=min_le_right _ _;have f:(QY n k)^2<=(n+k/2)/(4*k):=W4 (Vk e 2) (by rw[sq];exact VT _)
  calc 4*(QY n k)^2*k=(4*k)*(QY n k)^2:=E
   _<=(4*k)*((n+k/2)/(4*k)):=Vh _ f
   _<=n+k/2:=Vo _ _
 have hY10:10<=cY k:=(Vp X4).mpr (by nlinarith only[hL,hk_pos]);have t:k*L/16<=Nat.sqrt n:=by
  refine VU.mpr ?_;have e:(k*L/16)*16<=k*L:=(by rw[W6];exact Vo _ _);have f:(k*L/16)*(k*L/16)*256<=k^2*L^2:=by
   calc (k*L/16)*(k*L/16)*256=((k*L/16)*16)^2:=E
    _<=(k*L)^2:=Vk e 2
    _=k^2*L^2:=E
  omega
 have hYP:cY k<=QX n k:=by
  have e:k*L/16*L<=QX n k:=Vi L t;have u:1<=k*L/16:=(Vp X4).mpr (by nlinarith only[hL,hk_pos]);have h:k*L< 16*(k*L/16+1):=Vt (k*L) X4;have q:10*cY k<=k*L:=Vo (k*L) 10;have f:10*cY k<=10*(k*L/16*L):=by
   calc 10*cY k<=k*L:=q
    _<=32*(k*L/16):=O
    _<=10*L*(k*L/16):=Vi _ O
    _=10*(k*L/16*L):=E
  exact W4 (O:cY k<=k*L/16*L) e
 have hPmax2:2<=QX n k:=O;have v:320<=k:=W4 (X4:320<=2^60) hk_big;have w:20*L<=Nat.sqrt n:=by
  have e:20*L<=k*L/16:=(Vp X4).mpr (by
   calc 20*L*16=320*L:=E
    _<=k*L:=Vi L v)
  exact W4 e t
 have hPNc:QX n k< 2*(n+k/2):=(by have e:QX n k<=Nat.sqrt n*Nat.sqrt n:=Vh _ O;have f:Nat.sqrt n*Nat.sqrt n<=n:=VT n;omega);have x:10<=(n+k/2)/(2*QX n k):=by
  refine (Vp O).mpr ?_
  calc 10*(2*QX n k)=Nat.sqrt n*(20*L):=by unfold QX;ring
   _<=Nat.sqrt n*Nat.sqrt n:=Vh _ w
   _<=n:=VT n
   _<=n+k/2:=V3 _ _
 have y:10<=Nat.sqrt ((n+k/2)/(4*k)):=by
  refine VU.mpr ((Vp O).mpr ?_);have e:400*k*250<=k^2*L^2:=by
   have:100000<=L^2:=by nlinarith only[hL]
   calc 400*k*250=100000*k:=E
    _<=L^2*k:=Vi k this
    _<=L^2*k^2:=Vh _ (VE (X4:2≠0) k)
    _=k^2*L^2:=E
  have f:400*k<=n:=O
  calc 10*10*(4*k)=400*k:=E
   _<=n:=f
   _<=n+k/2:=V3 _ _
 have hA10:10<=QY n k:=le_min x y;have hm_Acut:m<=100*k*(QY n k)^2:=by
  unfold QY;rcases min_cases ((n+k/2)/(2*QX n k)) (Nat.sqrt ((n+k/2)/(4*k))) with ⟨hmin,_⟩|⟨hmin,_⟩
  ·rw[hmin]
   set H:=(n+k/2)/(2*QX n k);have z:n< 2*QX n k*(H+1):=W2 (V3 n (k/2)) (Vt _ O);have l:n<=4*QX n k*H:=by
    calc n<=2*QX n k*(H+1):=W5 z
     _<=2*QX n k*(2*H):=Vh _ O
     _=4*QX n k*H:=E
   have A:(QX n k)^2<=n*L^2:=(by unfold QX;rw[mul_pow];exact Vi _ o);have B:n<=16*L^2*H^2:=by
    apply VA _ hn_pos
    calc n*n=n^2:=(sq n).symm
     _<=(4*QX n k*H)^2:=Vk l 2
     _=16*(QX n k)^2*H^2:=E
     _<=16*(n*L^2)*H^2:=Vi _ (Vh 16 A)
     _=n*(16*L^2*H^2):=E
   calc m<=5*n:=hm_le_5n
    _<=5*(16*L^2*H^2):=Vh 5 B
    _=80*L^2*H^2:=E
    _<=100*k*H^2:=Vi _ (by nlinarith only[c])
  ·rw[hmin]
   set I:=Nat.sqrt ((n+k/2)/(4*k));have D:(n+k/2)/(4*k)< (I+1)^2:=(by rw[sq];exact VV _);have l:n< 4*k*(I+1)^2:=W2 (V3 _ _)
     (W3 (Vt (n+k/2) O) (Vh _ D))
   have F:(I+1)^2<=4*I^2:=(by nlinarith only[y]);have B:n<=16*k*I^2:=by
    calc n<=4*k*(I+1)^2:=W5 l
     _<=4*k*(4*I^2):=Vh _ F
     _=16*k*I^2:=E
   calc m<=5*n:=hm_le_5n
    _<=5*(16*k*I^2):=Vh 5 B
    _=80*k*I^2:=E
    _<=100*k*I^2:=Vi _ O
 exact ⟨hL,hk_pos,hk_big,h2L,hk2L1,hm_pos,hn_pos,hk2_le_m,hk2_lt_4m,hmk_le_2m,hm_le_5n,hn_ge,hmk_lt_4L,hPmax_lt,hPmax_sq,hA1,hA2,hY10,hYP,hPNc,hPmax2,hA10,hm_Acut⟩
private lemma Q5 {m n k:Nat}(D:Q3 m n k):log ((m+k:Nat):Z)<=4*(Nat.log 2 k:Z)*log 2:=by
 calc log ((m+k:Nat):Z)<=log (((2^(4*Nat.log 2 k):Nat):Z)):=Wc (by exact_mod_cast (by have:=D.Zk;omega:0< m+k)) (by exact_mod_cast W5 D.Zr)
  _=4*(Nat.log 2 k:Z)*log 2:=by rw[VQ,VR,We];push_cast;ring
private lemma Q6 {m n k:Nat}(D:Q3 m n k) (a0:Nat):(49/100:Z)*(k:Z)*(Nat.log 2 k:Z)*log 2<=log (((cS m k a0).lcm id:Nat):Z):=by
 set L:=Nat.log 2 k;set S:=cS m k a0;have a:0< S.lcm id:=Jd λ_ hx=>Jb (QL hx);have b:10000<=k:=W4 (X4:10000<=2^60) D.Zh;have c:k<=m:=W4 (VE (X4:2≠0) k) D.Zm;have d:=JG (m:=m) (k:=k) (a0:=a0) O c;have e:2^L<=m/k:=W4 D.Zi ((Vp D.Zg).mpr (by rw[<-sq];exact D.Zm));have f:0< m/k:=W3 (Vm X4) e;have g:(L:Z)*log 2<=log ((m/k:Nat):Z):=by
  calc (L:Z)*log 2=log (((2^L:Nat):Z)):=by rw[VQ,VR,We]
   _<=log ((m/k:Nat):Z):=Wc G (by exact_mod_cast e)
 have h:((k/2-1:Nat):Z)*log ((m/k:Nat):Z) <=log ((m+k:Nat):Z)+log ((S.lcm id:Nat):Z):=(by have i:(0:Z)< (((m/k)^(k/2-1):Nat):Z):=(by exact_mod_cast Vm f);have j:(((m/k)^(k/2-1):Nat):Z)<=(((m+k)*S.lcm id:Nat):Z):=(by exact_mod_cast d);have l:=Wc i j;rw[VQ,We,VP,Real.log_mul (by exact_mod_cast (by have:=D.Zk;omega:m+k≠0)) (by exact_mod_cast Vv a)]at l;exact l);have o:(49/100:Z)*(k:Z)+4<=((k/2-1:Nat):Z):=(by have p:(49:Z)*(k:Z)+400<=100*((k/2-1:Nat):Z):=(by exact_mod_cast (O:49*k+400<=100*(k/2-1)));linarith only[p]);have q:0<=(L:Z)*log 2:=mul_nonneg (VO _) (W5 (Wf X5));have r:=W1 o g q G;linarith only[r,h,Q5 D]
private lemma Q7 {m n k:Nat}(C:QW m n k) (D:Q3 m n k):let N:=(cS m k (QK m n k (QX n k) (QY n k))).lcm id
  ∑p∈N.primeFactors.filter (λp=>cY k< p^(N.factorization p)/\2<=N.factorization p),log ((p^(N.factorization p):Nat):Z) <=(1/100:Z)*(k:Z)*(Nat.log 2 k:Z)*log 2:=by
 set L:=Nat.log 2 k;set Q:=2^((2*Nat.log 2 (k*m))/5);have c:1<=Q:=Vm X4;have d:=QS (Y:=cY k) (Q:=Q) D.Zt D.Zu D.Zv D.Zk C.Zb D.Zn (by have:=D.ZA;omega) c C.Ze;set T:=Nat.log 2 (k*m);set q:=(2*T)/5;have e:Q^5<=(k*m)^2:=by
  dsimp only[Q]
  calc (2^q)^5=2^(5*q):=by rw[<-W8,W6]
   _<=2^(2*T):=Vl X4 (by dsimp only[q];omega)
   _=(2^T)^2:=by rw[<-W8,W6]
   _<=(k*m)^2:=Vk (Vs 2 (Vv (Vn D.Zg D.Zk))) 2
 have f:(k*m)^2<=64*Q^5:=by
  have g:k*m< 2^(T+1):=Vy X4 (k*m)
  calc (k*m)^2<=(2^(T+1))^2:=Vk (W5 g) 2
   _=4*2^(2*T):=by rw[<-W8,(O:(T+1)*2=2*T+2),W9];ring
   _<=4*2^(5*q+4):=Vh 4 (Vl X4 (by dsimp only[q];omega))
   _=64*(2^q)^5:=by rw[W9,<-W8,W6 q 5];ring
 have h:5000*Nat.sqrt Q<=k:=by
  have i:(5000*Nat.sqrt Q)^50<=k^50:=by
   have j:(Nat.sqrt Q)^10<=(k*m)^2:=W4 (by rw[show (10:Nat)=2*5 by rfl,W8];exact Vk (by rw[sq];exact VT Q) 5) e;have l:5000^50<=k^9:=by
    let a9:Nat:=650;have o:5000^50<=2^a9:=by
     calc 5000^50<=(2^13)^50:=Vk X4 50
      _=2^a9:=by rw[<-W8]
    have r:2^a9<=k:=(by simpa using QF D.Zf (a:=0) (b:=a9) X4 X4);exact W4 o (W4 r (VE (X4:9≠0) k))
   calc (5000*Nat.sqrt Q)^50=5000^50*((Nat.sqrt Q)^10)^5:=by rw[mul_pow,<-W8]
    _<=k^9*((k*m)^2)^5:=Vj l (Vk j 5)
    _=k^19*m^10:=E
    _<=k^19*k^31:=Vh _ C.Zd
    _=k^50:=by rw[<-W9]
  by_contra ab;exact VK.mpr i (VG (V2 ab) X4)
 have s:1600000*L*m<=Q^2:=by
  have t:(1600000*L*m)^5<=(Q^2)^5:=by
   have u:4096*(1600000*L)^5*m<=k^4:=by
    have v:(4096*(1600000*L)^5*m)^10<=(k^4)^10:=by
     have w:(4096*(1600000*L)^5)^10<=k^9:=by
      let aa:Nat:=1170;have o:(4096*(1600000*L)^5)^10<=2^aa*L^50:=by
       have x:1600000<=2^21:=X4
       calc
        (4096*(1600000*L)^5)^10=(2^12)^10*1600000^50*L^50:=by
          rw[(X4:(4096:Nat)=2^12)];ring
        _<=2^120*(2^21)^50*L^50:=Vi _ (Vj (by rw[<-W8]) (Vk x 50))
        _=2^aa*L^50:=by rw[<-W8,<-W9]
      exact W4 o (W4 (QF D.Zf (a:=50) (b:=aa) X4 X4) (VE (X4:9≠0) k))
     calc (4096*(1600000*L)^5*m)^10=(4096*(1600000*L)^5)^10*m^10:=mul_pow _ _ 10
      _<=k^9*k^31:=Vj w C.Zd
      _=(k^4)^10:=by rw[<-W9,<-W8]
    by_contra ab;exact VK.mpr v (VG (V2 ab) X4)
   have y:4096*(1600000*L*m)^5<=4096*(Q^2)^5:=by
    calc 4096*(1600000*L*m)^5=(4096*(1600000*L)^5*m)*m^4:=E
     _<=k^4*m^4:=Vi _ u
     _=((k*m)^2)^2:=E
     _<=(64*Q^5)^2:=Vk f 2
     _=4096*(Q^2)^5:=E
   exact VA y X4
  by_contra ab;exact VK.mpr t (VG (V2 ab) X4)
 set a8:=(m+k)/Q;have z:(a8:Z)<=2*(m:Z)/(Q:Z):=(by rw[WY (by exact_mod_cast c)];exact_mod_cast W4 (by rw[W6];exact Vo (m+k) Q) D.Zo);have A:(Nat.log 2 (m+k):Z)<=4*(L:Z):=(by have:Nat.log 2 (m+k)< 4*L:=VX (by have:=D.Zk;omega) D.Zr;exact_mod_cast (W5 this));have B:(0:Z)< (m:Z):=X1 D.Zk;have F:(0:Z)< (Q:Z):=X1 c;have H:(0:Z)< (QY n k:Z):=(by exact_mod_cast (by have:=D.ZA;omega:0< QY n k));have I:1600000*(L:Z)*(m:Z)<=(Q:Z)^2:=(by exact_mod_cast s);have J:16*(k:Z)*(a8:Z)^2/(m:Z)*(Nat.log 2 (m+k):Z)<=(1/1000:Z)*(k:Z):=by
  have M:(a8:Z)^2<=4*(m:Z)^2/(Q:Z)^2:=by
   calc (a8:Z)^2<=(2*(m:Z)/(Q:Z))^2:=W0 (VO _) z 2
    _=4*(m:Z)^2/(Q:Z)^2:=E
  have P:16*(k:Z)*(a8:Z)^2/(m:Z)<=64*(k:Z)*(m:Z)/(Q:Z)^2:=by
   calc _<=16*(k:Z)*(4*(m:Z)^2/(Q:Z)^2)/(m:Z):=by gcongr
    _=64*(k:Z)*(m:Z)/(Q:Z)^2:=X8
  have R:64*(k:Z)*(m:Z)/(Q:Z)^2*(4*(L:Z))<=(1/1000:Z)*(k:Z):=(by rw[(E:64*(k:Z)*(m:Z)/(Q:Z)^2*(4*(L:Z))=256*(k:Z)*(L:Z)*(m:Z)/(Q:Z)^2),WX G];nlinarith only[I,(G:(0:Z)<=(k:Z)),(G:(0:Z)<=(L:Z)*(m:Z))]);exact W4 (W1 P A (VO _) G) R
 have S:4*(a8:Z)/(QY n k:Z)*(Nat.log 2 (m+k):Z)<=(1/1000:Z)*(k:Z):=by
  have o:4*(a8:Z)/(QY n k:Z)*(Nat.log 2 (m+k):Z)<=32*(L:Z)*(m:Z)/((Q:Z)*(QY n k:Z)):=by
   have U:4*(a8:Z)/(QY n k:Z)<=8*(m:Z)/((Q:Z)*(QY n k:Z)):=by
    calc _<=4*(2*(m:Z)/(Q:Z))/(QY n k:Z):=by gcongr
     _=8*(m:Z)/((Q:Z)*(QY n k:Z)):=E
   calc _<=8*(m:Z)/((Q:Z)*(QY n k:Z))*(4*(L:Z)):=W1 U A (VO _) G
    _=32*(L:Z)*(m:Z)/((Q:Z)*(QY n k:Z)):=E
  have V:(32000*(L:Z)*(m:Z))^2<=((k:Z)*(Q:Z)*(QY n k:Z))^2:=(by have W:(m:Z)<=100*(k:Z)*(QY n k:Z)^2:=(by exact_mod_cast D.ZB);have X:100000*(L:Z)<=(k:Z):=(by have a0:100000*L<=2^17*L^1:=(by rw[pow_one];exact Vi L X4);exact_mod_cast W4 a0 (QF D.Zf (a:=1) (b:=17) X4 X4));have a1:(m:Z)*(1600000*(L:Z)*(m:Z))*(100000*(L:Z)) <=(100*(k:Z)*(QY n k:Z)^2)*(Q:Z)^2*(k:Z):=(by have U:(m:Z)*(1600000*(L:Z)*(m:Z))<=(100*(k:Z)*(QY n k:Z)^2)*(Q:Z)^2:=W1 W I G G;exact W1 U X G G);have a2:100*(1600000000*(L:Z)^2*(m:Z)^2)<=100*((k:Z)*(Q:Z)*(QY n k:Z))^2:=(by linarith only[a1,(E:(m:Z)*(1600000*(L:Z)*(m:Z))*(100000*(L:Z))=100*(1600000000*(L:Z)^2*(m:Z)^2)),(E:(100*(k:Z)*(QY n k:Z)^2)*(Q:Z)^2*(k:Z)=100*((k:Z)*(Q:Z)*(QY n k:Z))^2)]);nlinarith only[a2,(G:(0:Z)<=(L:Z)^2*(m:Z)^2)]);have a3:32000*(L:Z)*(m:Z)<=(k:Z)*(Q:Z)*(QY n k:Z):=(by nlinarith only[V,(G:(0:Z)<=32000*(L:Z)*(m:Z)),(G:(0:Z)<=(k:Z)*(Q:Z)*(QY n k:Z))]);exact W4 o ((WX (mul_pos F H)).mpr (by linarith only[a3]))
 have a4:(Nat.sqrt Q:Z)<=(1/5000:Z)*(k:Z):=(by have:5000*(Nat.sqrt Q:Z)<=(k:Z):=(by exact_mod_cast h);linarith only[this]);have a5:(Nat.sqrt Q:Z) +(16*(k:Z)*(a8:Z)^2/(m:Z)+4*(a8:Z)/(QY n k:Z))*(Nat.log 2 (m+k):Z) <=(1/400:Z)*(k:Z):=(by have a6:(0:Z)<=(k:Z):=VO k;linarith only[a4,J,S,a6,(E:(16*(k:Z)*(a8:Z)^2/(m:Z)+4*(a8:Z)/(QY n k:Z))*(Nat.log 2 (m+k):Z) =16*(k:Z)*(a8:Z)^2/(m:Z)*(Nat.log 2 (m+k):Z)+4*(a8:Z)/(QY n k:Z)*(Nat.log 2 (m+k):Z))]);have a7:0<=log ((m+k:Nat):Z):=Wd (by exact_mod_cast (by have:=D.Zk;omega:1<=m+k))
 calc _<=((Nat.sqrt Q:Z) +(16*(k:Z)*(a8:Z)^2/(m:Z)+4*(a8:Z)/(QY n k:Z))*(Nat.log 2 (m+k):Z)) *log ((m+k:Nat):Z):=d
  _<=((1/400:Z)*(k:Z))*(4*(L:Z)*log 2):=W1 a5 (Q5 D) a7 G
  _=(1/100:Z)*(k:Z)*(L:Z)*log 2:=E
private lemma Q8 {m n k:Nat}(D:Q3 m n k) (s:Nat):(99/4000:Z)*(2:Z)^s*(Nat.log 2 k:Z)<=(Q0 k s:Z):=by set L:=Nat.log 2 k;have a:(k:Z)*(L:Z)-10<=10*(cY k:Z):=(by have:(k:Z)*(L:Z)< 10*((cY k:Z)+1):=(by exact_mod_cast Vt (k*L) X4);linarith only[this]);have b:(2:Z)^s*(cY k:Z)-4*((k:Z)+1)<=4*((k:Z)+1)*(Q0 k s:Z):=(by have:(2:Z)^s*(cY k:Z)< 4*((k:Z)+1)*((Q0 k s:Z)+1):=(by exact_mod_cast Vt (QZ k s) (O:0< 4*(k+1)));linarith only[this]);have c:(1:Z)<=(2:Z)^s:=one_le_pow₀ X5;have d:(1048576:Z)<=(L:Z):=(by exact_mod_cast D.Zf);have e:(1000000:Z)<=(k:Z):=(by exact_mod_cast W4 (X4:1000000<=2^60) D.Zh);have f:(2:Z)^s*((k:Z)*(L:Z)/10-1)<=(2:Z)^s*(cY k:Z):=WT (by linarith only[a]) G;have g:500*((k:Z)+1)<=(1/2000:Z)*(2:Z)^s*(L:Z)*(k:Z):=(by have h:500*((k:Z)+1)<=(1/2000:Z)*(L:Z)*(k:Z):=(by nlinarith only[d,e]);have i:=WU c (G:(0:Z)<=(1/2000:Z)*(L:Z)*(k:Z));linarith only[h,i]);have j:(99/1000:Z)*(2:Z)^s*(L:Z)+(2:Z)^s<=(1/2000:Z)*(2:Z)^s*(L:Z)*(k:Z):=(by have h:(99/1000:Z)*(L:Z)+1<=(1/2000:Z)*(L:Z)*(k:Z):=(by nlinarith only[d,e]);have i:=WT h (G:(0:Z)<=(2:Z)^s);linarith only[i]);have h:(99/1000:Z)*(2:Z)^s*(L:Z)*((k:Z)+1)<=(2:Z)^s*(cY k:Z)-4*((k:Z)+1):=(by linarith only[f,g,j,e]);nlinarith only[h,b,(G:(0:Z)< 4*((k:Z)+1))]
private lemma Q9 {m n k:Nat}(D:Q3 m n k) (s:Nat):(QZ k s:Z)*(Nat.log 2 k:Z)^3/(2*(k:Z))<=(Q1 k s:Z)^2:=by
 set L:=Nat.log 2 k;set V:=QZ k s*L^3/k;have a:k<=cY k:=(Vp X4).mpr (Vh k (by have:=D.Zf;omega));have b:100<=L^3:=W4 (by have:=D.Zf;omega) (VE (X4:3≠0) L);have c:100<=V:=(Vp D.Zg).mpr (by
  calc 100*k<=L^3*k:=Vi k b
   _=1*k*L^3:=E
   _<=(2^s*cY k)*L^3:=Vi _ (Vj (VF s 2 X4) a))
 have d:10<=Q1 k s:=VU.mpr c;have e:V< (Q1 k s+1)^2:=(by rw[sq];exact VV V);have f:QZ k s*L^3< k*(V+1):=Vt _ D.Zg;have g:QZ k s*L^3<=k*(2*(Q1 k s)^2):=W4 (W5 f) (Vh k (by nlinarith only[d,e]));rw[WX (by exact_mod_cast (by have:=D.Zg;omega:0< 2*k))];have h:(QZ k s:Z)*(L:Z)^3<=(k:Z)*(2*(Q1 k s:Z)^2):=(by exact_mod_cast g);linarith only[h]
private lemma Va {m n k:Nat} (D:Q3 m n k) (s:Nat):1<=Q2 k s:=by
 refine le_min ?_ ?_
 ·have a:=Q8 D s;have b:(1:Z)<=(2:Z)^s:=one_le_pow₀ X5;have c:(1048576:Z)<=(Nat.log 2 k:Z):=(by exact_mod_cast D.Zf);exact_mod_cast (show (1:Z)<=(Q0 k s:Z) by nlinarith only[a,b,c])
 ·have a:=Q9 D s;have d:(0:Z)< (QZ k s:Z)*(Nat.log 2 k:Z)^3/(2*(k:Z)):=(by have e:0< QZ k s:=Vn (Vm X4) (by have:=D.Zw;omega);have f:0< Nat.log 2 k:=(by have:=D.Zf;omega);have g:0< k:=D.Zg;positivity);have h:(0:Z)< (Q1 k s:Z)^2:=W3 d a;have i:Q1 k s≠0:=(by intro j;simp[j]at h);omega
private lemma Vb {m n k:Nat}(D:Q3 m n k){s:Nat}(a:s∈XZ (Nat.log 2 (QX n k/cY k)+1)):QZ k s<=QX n k/\log ((2*QZ k s:Nat):Z)<=2*(Nat.log 2 k:Z)*log 2:=by
 set L:=Nat.log 2 k;set h:=Nat.log 2 (QX n k/cY k);have b:s<=h:=(by have:=XU a;omega);have c:2^s<=QX n k/cY k:=W4 (Vl X4 b)
  (Vs 2 (by
   have d:0< cY k:=(by have:=D.Zw;omega);have:1<=QX n k/cY k:=(Vp d).mpr (by have:=D.Zx;omega);omega))
 have e:QZ k s<=QX n k:=W4 (Vi (cY k) c) (by rw[W6];exact Vo _ _);have f:2*QZ k s<=2^(2*L):=by
  calc 2*QZ k s<=2*QX n k:=Vh 2 e
   _<=2*2^(2*L-1):=Vh 2 (W5 D.Zs)
   _=2^(2*L):=by rw[<-pow_succ'];congr 1;have:=D.Zf;omega
 have g:0< 2*QZ k s:=Vn X4 (Vn (Vm X4) (by have:=D.Zw;omega));refine ⟨e,?_⟩
 calc log ((2*QZ k s:Nat):Z)<=log (((2^(2*L):Nat):Z)):=Wc (by exact_mod_cast g) (by exact_mod_cast f)
  _=2*(L:Z)*log 2:=by rw[VQ,VR,We];push_cast;ring
private lemma Vc {m n k:Nat}(D:Q3 m n k):∑s∈XZ (Nat.log 2 (QX n k/cY k)+1),(63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q0 k s:Z)^2*log ((2*QZ k s:Nat):Z)<=(21/100:Z)*(k:Z)*(Nat.log 2 k:Z)*log 2:=by
 set L:=Nat.log 2 k;set X:=Nat.log 2 (QX n k/cY k);set Y:Z:=63+27*(Nat.log 2 L:Z);set a0:Z:=(L:Z)+(Nat.log 2 L:Z)+3;have b:0< log 2:=Wf X5;have c:∀s∈XZ (X+1),(63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q0 k s:Z)^2 *log ((2*QZ k s:Nat):Z) <=(164*(k:Z)/(L:Z)*log 2) *((Y*a0)*((2:Z)^s)⁻¹+(Y+27*a0)*((s:Z)*((2:Z)^s)⁻¹) +27*((s:Z)^2*((2:Z)^s)⁻¹)):=by
  intro s _;have d:=Q8 D s;have e:(cY k:Z)<=(k:Z)*(L:Z)/10:=(by rw[WY X5];exact_mod_cast (show cY k*10<=k*L by rw[W6];exact Vo (k*L) 10));have f:(QZ k s:Z)/(Q0 k s:Z)^2<=164*(k:Z)/((2:Z)^s*(L:Z)):=by
   have g:(QZ k s:Z)<=(2:Z)^s*((k:Z)*(L:Z)/10):=(by unfold QZ;push_cast;exact WT e G);have h:((99/4000:Z)*(2:Z)^s*(L:Z))^2<=(Q0 k s:Z)^2:=W0 G d 2;have i:(0:Z)< (L:Z):=by exact_mod_cast (by have:=D.Zf;omega:0< L)
   calc (QZ k s:Z)/(Q0 k s:Z)^2<=((2:Z)^s*((k:Z)*(L:Z)/10))/((99/4000:Z)*(2:Z)^s*(L:Z))^2:=div_le_div₀ G g G h
    _=(1600000/9801:Z)*(k:Z)/((2:Z)^s*(L:Z)):=X8
    _<=164*(k:Z)/((2:Z)^s*(L:Z)):=WW (by linarith only[VO (α:=Z) k]) G
  have j:Nat.log 2 (Q2 k s)<=s+Nat.log 2 L:=by
   have l:L< 2^(Nat.log 2 L+1):=Vy X4 L;have o:Q0 k s<=2^s*L:=by
    have p:4*(k+1)*Q0 k s<=2^s*cY k:=Vo _ _;have q:10*cY k<=k*L:=Vo _ _;have r:40*(k+1)*Q0 k s<=2^s*(k*L):=by
     calc 40*(k+1)*Q0 k s=10*(4*(k+1)*Q0 k s):=E
      _<=10*(2^s*cY k):=Vh 10 p
      _=2^s*(10*cY k):=E
      _<=2^s*(k*L):=Vh _ q
    have t:k*Q0 k s<=k*(2^s*L):=by
     calc k*Q0 k s<=40*(k+1)*Q0 k s:=X6
      _<=2^s*(k*L):=r
      _=k*(2^s*L):=E
    exact VA t D.Zg
   have u:Q2 k s< 2^(s+Nat.log 2 L+1):=by
    calc Q2 k s<=Q0 k s:=min_le_left _ _
     _<=2^s*L:=o
     _< 2^s*2^(Nat.log 2 L+1):=Vq l G
     _=2^(s+Nat.log 2 L+1):=by rw[<-W9,<-add_assoc]
   have v:=VX (by have:=Va D s;omega) u;omega
  have w:log ((2*QZ k s:Nat):Z)<=(a0+(s:Z))*log 2:=by
   have l:L< 2^(Nat.log 2 L+1):=Vy X4 L;have x:2*QZ k s< 2^(L+Nat.log 2 L+s+3):=by
    calc 2*QZ k s=2^(s+1)*cY k:=by unfold QZ;rw[pow_succ'];ring
     _<=2^(s+1)*(k*L):=Vh _ (Vu _ _)
     _< 2^(s+1)*(2^(L+1)*2^(Nat.log 2 L+1)):=Vq (Nat.mul_lt_mul'' D.Zj l) G
     _=2^(L+Nat.log 2 L+s+3):=by rw[<-W9,<-W9];congr 1;omega
   have y:0< 2*QZ k s:=Vn X4 (Vn (Vm X4) (by have:=D.Zw;omega))
   calc log ((2*QZ k s:Nat):Z)<=log (((2^(L+Nat.log 2 L+s+3):Nat):Z)):=Wc (by exact_mod_cast y) (by exact_mod_cast W5 x)
    _=((L+Nat.log 2 L+s+3:Nat):Z)*log 2:=by rw[VQ,VR,We]
    _=(a0+(s:Z))*log 2:=by dsimp only[a0];push_cast;ring
  have z:63+27*(Nat.log 2 (Q2 k s):Z)<=Y+27*(s:Z):=(by have A:(Nat.log 2 (Q2 k s):Z)<=(s:Z)+(Nat.log 2 L:Z):=(by exact_mod_cast j);dsimp only[Y];linarith only[A]);have B:0<=log ((2*QZ k s:Nat):Z):=Wd (by exact_mod_cast (show 1<=2*QZ k s by have:=D.Zw;have:=VF s 2 X4;unfold QZ;nlinarith));have C:(63+27*(Nat.log 2 (Q2 k s):Z))*((QZ k s:Z)/(Q0 k s:Z)^2)*log ((2*QZ k s:Nat):Z) <=(Y+27*(s:Z))*(164*(k:Z)/((2:Z)^s*(L:Z)))*((a0+(s:Z))*log 2):=W1 (W1 z f G (by dsimp only[Y];positivity)) w B (by dsimp only[Y];positivity);have F:(L:Z)≠0:=(by exact_mod_cast (by have:=D.Zf;omega:L≠0));have H:(2:Z)^s≠0:=Xf s X5;have I:(Y+27*(s:Z))*(164*(k:Z)/((2:Z)^s*(L:Z)))*((a0+(s:Z))*log 2) =(164*(k:Z)/(L:Z)*log 2) *((Y*a0)*((2:Z)^s)⁻¹+(Y+27*a0)*((s:Z)*((2:Z)^s)⁻¹) +27*((s:Z)^2*((2:Z)^s)⁻¹)):=X8;have J:(63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q0 k s:Z)^2*log ((2*QZ k s:Nat):Z) =(63+27*(Nat.log 2 (Q2 k s):Z))*((QZ k s:Z)/(Q0 k s:Z)^2)*log ((2*QZ k s:Nat):Z):=E;rw[J];linarith only[C,I]
 have M:∑s∈XZ (X+1),((Y*a0)*((2:Z)^s)⁻¹+(Y+27*a0)*((s:Z)*((2:Z)^s)⁻¹) +27*((s:Z)^2*((2:Z)^s)⁻¹))<=2*(Y*a0)+2*(Y+27*a0)+162:=(by rw[Xp,Xp,<-Xr,<-Xr,<-Xr];have N:0<=Y:=(by dsimp only[Y];positivity);have P:0<=a0:=(by dsimp only[a0];positivity);have Q:=WT (a:=Y*a0) (QA (X+1)) (mul_nonneg N P);have u:=WT (a:=Y+27*a0) (QB (X+1)) (by linarith only[N,P]);have v:=WT (a:=(27:Z)) (QC (X+1)) X5;linarith only[Q,u,v]);have R:2*(Y*a0)+2*(Y+27*a0)+162<=(128/100000:Z)*(L:Z)^2:=(by have S:50000*(Nat.log 2 L:Z)<=(L:Z):=(by exact_mod_cast QE D.Zf);have T:(1048576:Z)<=(L:Z):=(by exact_mod_cast D.Zf);have U:Y<=(605/1000000:Z)*(L:Z):=(by dsimp only[Y];linarith only[S,T]);have V:a0<=(1001/1000:Z)*(L:Z):=(by dsimp only[a0];linarith only[S,T]);have W:=W1 U V (show 0<=a0 by dsimp only[a0];positivity) G;nlinarith only[W,U,V,T]);have F:(L:Z)≠0:=by exact_mod_cast (by have:=D.Zf;omega:L≠0)
 calc _<=(164*(k:Z)/(L:Z)*log 2)*∑s∈XZ (X+1),((Y*a0)*((2:Z)^s)⁻¹+(Y+27*a0)*((s:Z)*((2:Z)^s)⁻¹) +27*((s:Z)^2*((2:Z)^s)⁻¹)):=by rw[Xr];exact Xn c
  _<=(164*(k:Z)/(L:Z)*log 2)*((128/100000:Z)*(L:Z)^2):=WT (W4 M R) G
  _=(20992/100000:Z)*(k:Z)*(L:Z)*log 2:=X8
  _<=(21/100:Z)*(k:Z)*(L:Z)*log 2:=by linarith only[(G:0<=(k:Z)*(L:Z)*log 2)]
private lemma Vd {m n k:Nat}(D:Q3 m n k):∑s∈XZ (Nat.log 2 (QX n k/cY k)+1),(63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q1 k s:Z)^2*log ((2*QZ k s:Nat):Z)<=(1/100:Z)*(k:Z)*(Nat.log 2 k:Z)*log 2:=by
 set L:=Nat.log 2 k;set y:=Nat.log 2 (QX n k/cY k);have a:y+1<=2*L:=(by have b:0< cY k:=(by have:=D.Zw;omega);have c:1<=QX n k/cY k:=(Vp b).mpr (by have:=D.Zx;omega);have d:y< 2*L-1:=VX O (W2 (Vu _ _) D.Zs);omega);have e:(1048576:Z)<=(L:Z):=(by exact_mod_cast D.Zf);have f:(L:Z)≠0:=(by exact_mod_cast (by have:=D.Zf;omega:L≠0));have g:0< log 2:=Wf X5;have h:∀s∈XZ (y+1),(63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q1 k s:Z)^2 *log ((2*QZ k s:Nat):Z)<=(220*(k:Z)/(L:Z))*log 2:=by
  intro s z;have i:=Vb D z;have j:Q2 k s< 2^(2*L-1):=W2 (W4 (min_le_left _ _) (Vu _ _)) (W2 i.1 D.Zs);have l:Nat.log 2 (Q2 k s)<=2*L:=(by have o:=VX (by have:=Va D s;omega) j;omega);have p:(QZ k s:Z)/(Q1 k s:Z)^2<=2*(k:Z)/(L:Z)^3:=(by have q:=Q9 D s;have r:(0:Z)< (QZ k s:Z):=(by exact_mod_cast Vn (Vm X4) (by have:=D.Zw;omega:0< cY k));have t:(0:Z)< (L:Z):=(by exact_mod_cast (by have:=D.Zf;omega:0< L));have hk_pos:(0:Z)< (k:Z):=X1 D.Zg;have u:(0:Z)< (Q1 k s:Z)^2:=W3 G q;rw[WZ u G];have o:(QZ k s:Z)*(L:Z)^3=2*(k:Z)*((QZ k s:Z)*(L:Z)^3/(2*(k:Z))):=X7;nlinarith only[o,q,hk_pos]);have v:63+27*(Nat.log 2 (Q2 k s):Z)<=55*(L:Z):=(by have w:(Nat.log 2 (Q2 k s):Z)<=2*(L:Z):=(by exact_mod_cast l);linarith only[w,e]);have x:0<=log ((2*QZ k s:Nat):Z):=Wd (by exact_mod_cast (show 1<=2*QZ k s by have:=D.Zw;have:=VF s 2 X4;unfold QZ;nlinarith))
  calc (63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q1 k s:Z)^2*log ((2*QZ k s:Nat):Z)= (63+27*(Nat.log 2 (Q2 k s):Z))*((QZ k s:Z)/(Q1 k s:Z)^2)*log ((2*QZ k s:Nat):Z):=E
   _<=(55*(L:Z))*(2*(k:Z)/(L:Z)^3)*(2*(L:Z)*log 2):=W1 (W1 v p G G) i.2 x G
   _=(220*(k:Z)/(L:Z))*log 2:=X8
 calc _<=∑ _s∈XZ (y+1),(220*(k:Z)/(L:Z))*log 2:=Xn h
  _=((y+1:Nat):Z)*((220*(k:Z)/(L:Z))*log 2):=by rw[Xq,Xt,Xs]
  _<=(2*(L:Z))*((220*(k:Z)/(L:Z))*log 2):=WU (by exact_mod_cast a) G
  _=440*(k:Z)*log 2:=X8
  _<=(1/100:Z)*(k:Z)*(L:Z)*log 2:=by nlinarith only[e,(G:0<=(k:Z)*log 2)]
private noncomputable abbrev cU (m k s:Nat):Z:=min (sqrt (2*(Q2 k s:Z)*((m+k:Nat):Z)/(QZ k s:Z)))
  ((2*(Q2 k s:Z)*((m+k:Nat):Z))^((1:Z)/6)*(QZ k s:Z)^((1:Z)/3))
private lemma Ve {m n k:Nat}(C:QW m n k) (D:Q3 m n k):∑s∈XZ (Nat.log 2 (QX n k/cY k)+1),644*cU m k s*log ((2*QZ k s:Nat):Z)<=(1/100:Z)*(k:Z)*(Nat.log 2 k:Z)*log 2:=by
 set L:=Nat.log 2 k;set B:=Nat.log 2 (QX n k/cY k);have c:B+1<=2*L:=(by have d:0< cY k:=(by have:=D.Zw;omega);have e:1<=QX n k/cY k:=(Vp d).mpr (by have:=D.Zx;omega);have f:B< 2*L-1:=VX O (W2 (Vu _ _) D.Zs);omega);have g:0< log 2:=Wf X5;have h:257600^16*64*L^25*(m+k)^6<=k^19:=by
  have i:(257600^16*64*L^25*(m+k)^6)^10<=(k^19)^10:=by
   have j:(257600^16*4096*L^25)^10<=k^4:=by
    let F:Nat:=3000;have l:(257600^16*4096*L^25)^10<=2^F*L^250:=by
     have o:257600<=2^18:=X4
     calc
      (257600^16*4096*L^25)^10=257600^160*(2^12)^10*L^250:=by
        rw[(X4:(4096:Nat)=2^12)];ring
      _<=(2^18)^160*2^120*L^250:=Vi _ (Vj (Vk o 160) (by rw[<-W8]))
      _=2^F*L^250:=by rw[<-W8,<-W9]
    exact W4 l (W4 (QF D.Zf (a:=250) (b:=F) X4 X4) (VE (X4:4≠0) k))
   calc (257600^16*64*L^25*(m+k)^6)^10<= (257600^16*64*L^25*(2*m)^6)^10:=Vk (Vh _ (Vk D.Zo 6)) 10
    _=(257600^16*4096*L^25)^10*(m^10)^6:=E
    _<=k^4*(k^31)^6:=Vj j (Vk C.Zd 6)
    _=(k^19)^10:=by rw[<-W8,<-W9,<-W8]
  by_contra I;exact VK.mpr i (VG (V2 I) X4)
 have p:(257600:Z)^16*64*(L:Z)^25*((m+k:Nat):Z)^6<=(k:Z)^19:=(by exact_mod_cast h);have q:∀s∈XZ (B+1),644*cU m k s*log ((2*QZ k s:Nat):Z)<=(1/200:Z)*(k:Z)*log 2:=by
  intro s J;have r:(Q2 k s:Z)^2<=(QZ k s:Z)*(L:Z)^3/(k:Z):=(by have l:(Q2 k s)^2<=QZ k s*L^3/k:=W4 (Vk (min_le_right _ _) 2) (by rw[sq];exact VT _);rw[WY (by exact_mod_cast D.Zg)];exact_mod_cast W4 (Vi k l) (by rw[W6];exact Vo _ _));have t:0< QZ k s:=Vn (Vm X4) (by have:=D.Zw;omega);have u:(cU m k s)^16<=64*(L:Z)^9*((m+k:Nat):Z)^6/(k:Z)^3:=QD (H:=(Q2 k s:Z)) (P:=(QZ k s:Z)) (M:=((m+k:Nat):Z))
    (L:=(L:Z)) (k:=(k:Z)) (VO _) (by exact_mod_cast t)
    (VO _) (by exact_mod_cast D.Zg) r
  have v:257600*(L:Z)*cU m k s<=(k:Z):=by
   have w:(257600*(L:Z)*cU m k s)^16<=(k:Z)^16:=by
    have x:(k:Z)≠0:=by exact_mod_cast Vv D.Zg
    calc (257600*(L:Z)*cU m k s)^16=(257600*(L:Z))^16*(cU m k s)^16:=mul_pow _ _ 16
     _<=(257600*(L:Z))^16*(64*(L:Z)^9*((m+k:Nat):Z)^6/(k:Z)^3):=WT u G
     _=(257600^16*64*(L:Z)^25*((m+k:Nat):Z)^6)/(k:Z)^3:=E
     _<=(k:Z)^19/(k:Z)^3:=WW p G
     _=(k:Z)^16:=X7
   by_contra I;exact not_lt.mpr w (pow_lt_pow_left₀ (lt_of_not_ge I) (VO k) X4)
  have y:0<=cU m k s:=le_min (Wh _) G;have z:=WT (Vb D J).2 (mul_nonneg (X5:(0:Z)<=644) y);have f:(644*cU m k s)*(2*(L:Z))<=(1/200:Z)*(k:Z):=(by linarith only[v,(E:200*((644*cU m k s)*(2*(L:Z)))=257600*(L:Z)*cU m k s)]);have A:=WU f (W5 g);linarith only[z,A]
 calc _<=∑ _s∈XZ (B+1),(1/200:Z)*(k:Z)*log 2:=Xn q
  _=((B+1:Nat):Z)*((1/200:Z)*(k:Z)*log 2):=by rw[Xq,Xt,Xs]
  _<=(2*(L:Z))*((1/200:Z)*(k:Z)*log 2):=WU (by exact_mod_cast c) G
  _=(1/100:Z)*(k:Z)*(L:Z)*log 2:=E
private lemma Vf {m n k:Nat}(C:QW m n k) (D:Q3 m n k):let N:=(cS m k (QK m n k (QX n k) (QY n k))).lcm id
  ∑p∈N.primeFactors.filter (λp=>cY k< p/\p<=QX n k/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z) <=(23/100:Z)*(k:Z)*(Nat.log 2 k:Z)*log 2:=by
 have a:=QT (Y:=cY k) D.Zt D.Zu D.Zv D.Zg C.Zb D.Zw D.Zx D.Zy C.Ze
  (λs _=>Va D s)
 have b:∑s∈XZ (Nat.log 2 (QX n k/cY k)+1),(let h:=2^s*cY k
    let i:=min (h/(4*(k+1))) (Nat.sqrt (h*(Nat.log 2 k)^3/k))
    ((63+27*(Nat.log 2 i:Z))*(h:Z)/(i:Z)^2 +
    644*min (sqrt (2*(i:Z)*((m+k:Nat):Z)/(h:Z)))
     ((2*(i:Z)*((m+k:Nat):Z))^((1:Z)/6)*(h:Z)^((1:Z)/3))) *
    log ((2*h:Nat):Z)) <=
   (∑s∈XZ (Nat.log 2 (QX n k/cY k)+1),(63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q0 k s:Z)^2*log ((2*QZ k s:Nat):Z)) +
   (∑s∈XZ (Nat.log 2 (QX n k/cY k)+1),(63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q1 k s:Z)^2*log ((2*QZ k s:Nat):Z)) +
   (∑s∈XZ (Nat.log 2 (QX n k/cY k)+1),644*cU m k s*log ((2*QZ k s:Nat):Z)):=by
  rw[<-Xp,<-Xp];refine Xn λs _=>?_;change ((63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q2 k s:Z)^2+644*cU m k s) *log ((2*QZ k s:Nat):Z)<=_;have c:0<=log ((2*QZ k s:Nat):Z):=Wd (by exact_mod_cast (show 1<=2*QZ k s by have:=D.Zw;have:=VF s 2 X4;unfold QZ;nlinarith));have d:(QZ k s:Z)/(Q2 k s:Z)^2<=(QZ k s:Z)/(Q0 k s:Z)^2+(QZ k s:Z)/(Q1 k s:Z)^2:=by
   unfold Q2;rcases min_cases (Q0 k s) (Q1 k s) with ⟨hm,_⟩|⟨hm,_⟩
   ·rw[hm];linarith only[(G:(0:Z)<=(QZ k s:Z)/(Q1 k s:Z)^2)]
   ·rw[hm];linarith only[(G:(0:Z)<=(QZ k s:Z)/(Q0 k s:Z)^2)]
  have e:=WU (WT d (G:(0:Z)<=63+27*(Nat.log 2 (Q2 k s):Z))) c;have f:(63+27*(Nat.log 2 (Q2 k s):Z))*((QZ k s:Z)/(Q2 k s:Z)^2)*log ((2*QZ k s:Nat):Z) =(63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q2 k s:Z)^2*log ((2*QZ k s:Nat):Z):=E;have g:(63+27*(Nat.log 2 (Q2 k s):Z))*((QZ k s:Z)/(Q0 k s:Z)^2+(QZ k s:Z)/(Q1 k s:Z)^2)*log ((2*QZ k s:Nat):Z) =(63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q0 k s:Z)^2*log ((2*QZ k s:Nat):Z) +(63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q1 k s:Z)^2*log ((2*QZ k s:Nat):Z):=E;rw[f,g]at e;linarith only[e,add_mul ((63+27*(Nat.log 2 (Q2 k s):Z))*(QZ k s:Z)/(Q2 k s:Z)^2) (644*cU m k s) (log ((2*QZ k s:Nat):Z))]
 linarith only[a,b,Vc D,Vd D,Ve C D]
private lemma Vg {m n k:Nat}(C:QW m n k) (D:Q3 m n k):let N:=(cS m k (QK m n k (QX n k) (QY n k))).lcm id
  ∑p∈N.primeFactors.filter (λp=>QX n k< p/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z) <=(2/100:Z)*(k:Z)*(Nat.log 2 k:Z)*log 2:=by
 set L:=Nat.log 2 k;have a:2<=k:=W4 (X4:2<=2^60) D.Zh;have b:=QU D.Zt D.Zu D.Zv D.Zk C.Zb a (by have:=D.ZA;omega) D.Zz C.Ze;have c:(0:Z)< (m:Z):=X1 D.Zk;have d:(0:Z)< (QY n k:Z):=(by exact_mod_cast (by have:=D.ZA;omega:0< QY n k));have e:(1048576:Z)<=(L:Z):=(by exact_mod_cast D.Zf);have f:(L:Z)≠0:=(by exact_mod_cast (by have:=D.Zf;omega:L≠0));have g:16*(k:Z)^3/(m:Z)*((L+1:Nat):Z)<=(1/500:Z)*(k:Z):=by
  have h:(k:Z)^2*(L:Z)^2<=50*(m:Z):=(by exact_mod_cast C.Zc);have i:16*(k:Z)^3/(m:Z)<=800*(k:Z)/(L:Z)^2:=(by rw[WZ c G];nlinarith only[h,VO (α:=Z) k]);have j:((L+1:Nat):Z)<=2*(L:Z):=(by push_cast;linarith only[e]);have l:800*(k:Z)/(L:Z)^2*((L+1:Nat):Z)<=1600*(k:Z)/(L:Z):=by
   calc _<=800*(k:Z)/(L:Z)^2*(2*(L:Z)):=WT j G
    _=1600*(k:Z)/(L:Z):=X8
  have o:1600*(k:Z)/(L:Z)<=(1/500:Z)*(k:Z):=(by rw[WX G];nlinarith only[e,VO (α:=Z) k]);exact W4 (WU i (VO _)) (W4 l o)
 have q:8*(k:Z)/(QY n k:Z)*((L+1:Nat):Z)<=(1/1000:Z)*(k:Z):=by
  have r:16000*(L+1)<=QY n k:=by
   have s:(16000*(L+1))^2<=(QY n k)^2:=by
    have i:100*k*(16000*(L+1))^2<=m:=by
     have t:50*100*16000^2*4<=k:=W4 (X4:50*100*16000^2*4<=2^60) D.Zh;have u:50*(100*k*(16000*(L+1))^2)<=k^2*L^2:=by
      calc _<=50*(100*k*(16000*(2*L))^2):=Vh _ (Vh _ (Vk (Vh _ (by have:=D.Zf;omega)) 2))
       _=(50*100*16000^2*4)*(k*L^2):=E
       _<=k*(k*L^2):=Vi _ t
       _=k^2*L^2:=E
     have:=W4 u C.Zc;omega
    exact VA (W4 i D.ZB) (Vn X4 D.Zg)
   by_contra a0;exact VK.mpr s (VG (V2 a0) X4)
  have v:16000*((L+1:Nat):Z)<=(QY n k:Z):=(by exact_mod_cast r);rw[(E:8*(k:Z)/(QY n k:Z)*((L+1:Nat):Z)=8*(k:Z)*((L+1:Nat):Z)/(QY n k:Z)),WX d];nlinarith only[v,VO (α:=Z) k]
 set Y:=(m+k)/QX n k;have w:(Y:Z)^2<=40*(m:Z)/(L:Z)^2:=by
  have x:0< QX n k:=(by have:=D.Zz;omega);have y:10<=Nat.sqrt n:=(by refine VU.mpr ?_;have z:25000<=L^2:=(by have:=D.Zf;nlinarith only[this]);have A:1<=k^2:=Vm D.Zg;have:100*250<=k^2*L^2:=(by nlinarith only[z,A]);have B:k^2*L^2<=250*n:=D.Zq;omega);have F:n<=2*(Nat.sqrt n)^2:=(by have:n< (Nat.sqrt n+1)^2:=(by rw[sq];exact VV n);nlinarith only[y,this]);have H:m*L^2<=10*(QX n k)^2:=by
   unfold QX;rw[mul_pow]
   calc m*L^2<=(5*n)*L^2:=Vi _ D.Zp
    _<=(5*(2*(Nat.sqrt n)^2))*L^2:=Vi _ (Vh 5 F)
    _=10*((Nat.sqrt n)^2*L^2):=E
  have I:Y*QX n k<=2*m:=W4 (by rw[W6];exact Vo _ _) D.Zo;have J:Y^2*L^2<=40*m:=by
   refine VA ?_ (Vm (n:=2) x)
   calc (QX n k)^2*(Y^2*L^2)=(Y*QX n k)^2*L^2:=E
    _<=(2*m)^2*L^2:=Vi _ (Vk I 2)
    _=4*m*(m*L^2):=E
    _<=4*m*(10*(QX n k)^2):=Vh _ H
    _=(QX n k)^2*(40*m):=E
  rw[WY G];exact_mod_cast J
 have M:16*(k:Z)*(Y:Z)^2/(m:Z)<=(1/1000:Z)*(k:Z):=by
  have z:(1000000:Z)<=(L:Z)^2:=by nlinarith only[e]
  calc 16*(k:Z)*(Y:Z)^2/(m:Z)<=16*(k:Z)*(40*(m:Z)/(L:Z)^2)/(m:Z):=by gcongr
   _=640*(k:Z)/(L:Z)^2:=X8
   _<=(1/1000:Z)*(k:Z):=by rw[WX G];nlinarith only[z,VO (α:=Z) k]
 have P:4*(Y:Z)/(QY n k:Z)<=(1/1000:Z)*(k:Z):=by
  have s:(4000*(Y:Z))^2<=((k:Z)*(QY n k:Z))^2:=by
   have Q:(m:Z)<=100*(k:Z)*(QY n k:Z)^2:=(by exact_mod_cast D.ZB);have R:(100000000000:Z)<=(k:Z):=(by exact_mod_cast W4 (X4:100000000000<=2^60) D.Zh);have i:(4000*(Y:Z))^2<=640000000*(m:Z)/(L:Z)^2:=by
    calc (4000*(Y:Z))^2=16000000*(Y:Z)^2:=E
     _<=16000000*(40*(m:Z)/(L:Z)^2):=WT w X5
     _=640000000*(m:Z)/(L:Z)^2:=E
   have l:640000000*(m:Z)/(L:Z)^2<=(k:Z)^2*(QY n k:Z)^2:=by rw[WX G];have o:640000000*(m:Z)<=64000000000*(k:Z)*(QY n k:Z)^2:=(by nlinarith only[Q]);have S:64000000000<=(k:Z)*(L:Z)^2:=(by nlinarith only[R,e]);have T:=WU S (G:(0:Z)<=(k:Z)*(QY n k:Z)^2);linarith only[o,T]
   calc (4000*(Y:Z))^2<=(k:Z)^2*(QY n k:Z)^2:=W4 i l
    _=((k:Z)*(QY n k:Z))^2:=E
  have U:4000*(Y:Z)<=(k:Z)*(QY n k:Z):=(by nlinarith only[s,(G:(0:Z)<=4000*(Y:Z)),(G:(0:Z)<=(k:Z)*(QY n k:Z))]);rw[WX d];linarith only[U]
 have V:0<=log ((m+k:Nat):Z):=Wd (by exact_mod_cast (by have:=D.Zk;omega:1<=m+k));have W:(16*(k:Z)^3/(m:Z)+8*(k:Z)/(QY n k:Z))*((L+1:Nat):Z) +(16*(k:Z)*(Y:Z)^2/(m:Z)+4*(Y:Z)/(QY n k:Z))<=(1/200:Z)*(k:Z):=by have X:(0:Z)<=(k:Z):=VO k;linarith only[g,q,M,P,X,(E:(16*(k:Z)^3/(m:Z)+8*(k:Z)/(QY n k:Z))*((L+1:Nat):Z) =16*(k:Z)^3/(m:Z)*((L+1:Nat):Z)+8*(k:Z)/(QY n k:Z)*((L+1:Nat):Z))]
 calc _<=((16*(k:Z)^3/(m:Z)+8*(k:Z)/(QY n k:Z))*((L+1:Nat):Z) +(16*(k:Z)*(Y:Z)^2/(m:Z)+4*(Y:Z)/(QY n k:Z))) *log ((m+k:Nat):Z):=b
  _<=((1/200:Z)*(k:Z))*(4*(L:Z)*log 2):=W1 W (Q5 D) V G
  _=(2/100:Z)*(k:Z)*(L:Z)*log 2:=E
private theorem wSC (m n k:Nat) (hk:KCb<=k) (hsep:n+k<=m) (hlo:k^2*(Nat.log 2 k)^2<=50*m) (hhi:m^10<=k^31):lI m k≠lI n k:=by
 intro heq;let C:QW m n k:=⟨hk,hsep,hlo,hhi,heq⟩;have D:Q3 m n k:=Q4 C;set a0:=QK m n k (QX n k) (QY n k);set N:=(cS m k a0).lcm id;have a:0< N:=Jd λ_ hx=>Jb (QL hx);have b:=Q6 D a0;have c:=QV (N:=N) (Y:=cY k) (Pmax:=QX n k) a;have d:∑p∈N.primeFactors.filter (λp=>p^(N.factorization p)<=cY k),log ((p^(N.factorization p):Nat):Z)<=(20/100:Z)*(k:Z)*(Nat.log 2 k:Z)*log 2:=(by have e:=QQ (Y:=cY k) a;have f:(cY k:Z)<=(k:Z)*(Nat.log 2 k:Z)/10:=(by rw[WY X5];exact_mod_cast (show cY k*10<=k*Nat.log 2 k by rw[W6];exact Vo _ 10));have g:0<=log 2:=W5 (Wf X5);nlinarith only[e,f,g]);have h:=Q7 C D;have i:=Vf C D;have j:=Vg C D;have l:0< (k:Z)*(Nat.log 2 k:Z)*log 2:=mul_pos (mul_pos (by exact_mod_cast D.Zg) (by exact_mod_cast (by have:=D.Zf;omega:0< Nat.log 2 k)))
   (Wf X5)
 linarith only[b,c,d,h,i,j,l]
end OMA677Cubic

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H3_R1.H2 := by
  intro m n k hk hsep hlo hhi
  exact OMA677Cubic.wSC m n k hk hsep hlo hhi
