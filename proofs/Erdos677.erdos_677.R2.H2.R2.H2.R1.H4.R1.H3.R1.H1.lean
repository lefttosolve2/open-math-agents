import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H3_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)
namespace S2
open Finset
open scoped Nat
open scoped Real
open Real (log sqrt sin cos)
open Nat (totient gcd choose Coprime)
open Prod (fst snd)
open Set (InjOn)
private alias A1:=sum_filter_add_sum_filter_not
private alias A7:=mem_image
private alias A8:=card_filter_add_card_filter_not
private abbrev Z:=ℝ
private alias T:=Nat.mul_le_mul_left
private alias I:=Nat.mul_le_mul_right
private alias V3:=Nat.mul_le_mul
private alias V4:=Nat.pow_le_pow_left
private alias V5:=Nat.pow_le_pow_right
private alias V6:=Nat.pow_pos
private alias V7:=Nat.mul_pos
private alias V8:=Nat.mul_div_le
private alias V9:=Nat.le_div_iff_mul_le
private alias Wa:=Nat.mul_lt_mul_of_pos_left
private alias Wb:=Nat.lt_of_mul_lt_mul_left
private alias Wd:=Nat.lt_mul_div_succ
private alias We:=Nat.div_le_self
private alias Wf:=Nat.ne_of_gt
private alias Wg:=Nat.le_of_dvd
private alias Wh:=Nat.factorial_pos
private alias Wi:=Nat.le_log_of_pow_le
private alias Wj:=Nat.le_of_mul_le_mul_left
private alias Wk:=Nat.le_of_mul_le_mul_right
private alias Wl:=Nat.mul_div_cancel'
private alias Wn:=Nat.div_mul_cancel
private alias Wo:=Nat.div_le_div_right
private alias Wp:=Nat.le_self_pow
private alias Wq:=Nat.one_le_pow
private alias Ws:=Nat.log_mono_right
private alias Wt:=Nat.add_sub_cancel
private alias Wu:=Nat.add_sub_cancel'
private alias Wv:=Nat.eq_zero_of_not_pos
private alias Ww:=Nat.not_lt
private alias Wx:=Nat.prime_of_mem_primeFactors
private alias Wy:=Nat.factorization_factorial
private alias Wz:=Nat.card_Icc
private alias WA:=Nat.cast_nonneg
private alias WB:=Nat.cast_mul
private alias WC:=Nat.cast_pow
private alias WD:=Nat.cast_ofNat
private alias WF:=Nat.sqrt_le
private alias WG:=Nat.le_sqrt
private alias WH:=Nat.lt_succ_sqrt
private alias WI:=Nat.coprime_div_gcd_div_gcd
private alias WJ:=Nat.mul_sub_left_distrib
private alias WK:=Nat.gcd_pos_of_pos_left
private alias WL:=Nat.le_mul_of_pos_left
private alias WM:=Nat.lt_of_mul_lt_mul_right
private alias WN:=Nat.le_add_right
private alias WO:=Nat.gcd_dvd_left
private alias WP:=Nat.eq_of_mul_eq_mul_left
private alias WQ:=Nat.mod_lt
private alias WR:=Nat.gcd
private alias WS:=Nat.exists_eq_add_of_le
private alias WT:=Nat.cast_sub
private alias WU:=Nat.div_add_mod
private alias WV:=Nat.div_le_div_left
private alias WW:=Nat.le_mul_of_pos_right
private alias WX:=Nat.factorization_eq_zero_of_not_dvd
private alias WY:=Nat.prime_dvd_prime_iff_eq
private alias WZ:=Nat.pos_of_ne_zero
private alias W0:=Nat.ordProj_dvd
private alias W1:=Nat.sub_eq_zero_of_le
private alias W2:=Nat.gcd_dvd_right
private alias W4:=Nat.zero_le
private alias W5:=Nat.le_of_not_lt
private alias W6:=Nat.choose_pos
private alias W7:=Nat.cast_prod
private alias W9:=Nat.dvd_of_mem_primeFactors
private alias Xc:=Nat.Prime.factorization_pos_of_dvd
private alias Xd:=Real.rpow_pos_of_pos
private alias Xe:=Real.rpow_le_rpow
private alias Xf:=Real.rpow_natCast
private alias Xg:=Real.rpow_nonneg
private alias Xh:=Real.rpow_mul
private alias Xi:=Real.rpow_add
private alias Xj:=Real.log_le_log
private alias Xk:=Real.log_nonneg
private alias Xl:=Real.log_pow
private alias Xm:=Real.log_pos
private alias Xn:=Real.pi_pos
private alias Xo:=Real.sqrt_nonneg
private alias Xp:=Real.sqrt_le_sqrt
private alias Xq:=Real.sqrt_mul
private alias Xr:=Real.sq_sqrt
private alias Xs:=Real.sqrt_pos
private alias Xt:=Real.sqrt_div
private alias Xu:=Real.sqrt_eq_rpow
private alias Xv:=Real.sin_sq_add_cos_sq
private alias Xw:=Real.log_mul
private alias Xx:=Real.log_prod
private alias Xy:=Real.sin_pos_of_pos_of_lt_pi
private alias Xz:=Real.sin_two_mul
private alias XA:=Real.log_two_lt_d9
private alias XB:=Real.sin_nonneg_of_nonneg_of_le_pi
private alias XC:=Real.rpow_le_rpow_of_exponent_le
private alias XD:=Real.cos_pos_of_mem_Ioo
private alias XF:=Complex.ofReal_re
private alias XG:=Complex.ofReal_im
private alias XH:=Complex.re_sum
private alias XI:=Complex.mul_re
private alias XJ:=Complex.mul_im
private alias XK:=Complex.ofReal_mul
private alias XL:=Complex.normSq_eq_norm_sq
private alias XM:=Complex.sub_re
private alias XN:=Complex.sub_im
private alias XO:=Complex.one_re
private alias XP:=Complex.one_im
private alias XS:=Complex.div_ofNat_re
private alias XT:=Complex.div_ofNat_im
private alias XU:=Complex.neg_re
private alias XV:=Complex.neg_im
private alias XY:=Int.floor_mono
private alias XZ:=Int.natAbs_natCast
private alias X0:=Int.natAbs_of_nonneg
private alias X1:=Int.toNat_of_nonneg
private alias X2:=Int.natAbs_neg
private alias X3:=Int.natAbs_mul
private alias X7:=Finset.factorization_lcm
private alias X8:=Finset.sum_product'
private alias X9:=Finset.induction_on
private alias Ya:=Finset.orderEmbOfFin_mem
private alias Yb:=Classical.choose_spec
private alias Yc:=Set.MapsTo
private alias Yd:=Prod.ext
private alias Ye:=Or.inl
private alias Yf:=Or.inr
private alias Yg:=mul_le_mul_of_nonneg_left
private alias Yh:=mul_le_mul_of_nonneg_right
private alias Yi:=div_le_div_of_nonneg_left
private alias Yj:=div_le_div_of_nonneg_right
private alias Yk:=div_le_iff₀
private alias Yl:=le_div_iff₀
private alias Ym:=div_le_div_iff₀
private alias Yn:=pow_le_pow_left₀
private alias Yo:=mul_le_mul
private alias Yp:=lt_of_le_of_lt
private alias Yq:=lt_of_lt_of_le
private alias U:=le_trans
private alias L:=le_of_lt
private alias Yt:=mul_comm
private alias Yu:=mul_assoc
private alias Yv:=pow_mul
private alias Yw:=pow_add
private alias Yx:=ne_of_gt
private alias Yy:=abs_of_nonneg
private alias YA:=norm_sum_le
private alias YB:=norm_mul
private alias YC:=pow_ne_zero
private alias YD:=le_of_not_gt
private alias YE:=congrArg
private alias YF:=not_nonempty_iff_eq_empty
private alias YG:=card_union_of_disjoint
private alias YH:=sum_range_succ
private alias YI:=mem_of_mem_erase
private alias YJ:=mem_union
private alias YK:=sum_le_sum
private alias YL:=sum_nonneg
private alias YM:=sum_add_distrib
private alias YN:=sum_sub_distrib
private alias YO:=sum_const
private alias YP:=mul_sum
private alias YQ:=nsmul_eq_mul
private alias YR:=card_range
private alias YS:=card_le_card
private alias YT:=sum_le_sum_of_subset_of_nonneg
private alias YU:=card_le_card_of_injOn
private alias YV:=sum_fiberwise_of_maps_to
private alias YW:=sum_bij
private alias YX:=prod_pos
private alias YY:=disjoint_filter
private alias YZ:=disjoint_left
private alias Y0:=sum_image
private alias Y2:=mem_filter
private alias Y3:=mem_product
private alias Y4:=mem_Icc
private alias Y5:=mem_Ioc
private alias Y6:=mem_Ioo
private alias Y7:=mem_insert
private alias Y8:=add_zero
private alias Y9:=mul_pow
private alias Ua:=dif_pos
private alias Ub:=mul_nonneg
private alias Uc:=mul_one
private alias Ud:=one_mul
private alias Ue:=pow_one
private alias Uf:=pow_succ
private alias Ug:=pow_succ'
private alias Uh:=sum_empty
private alias Ui:=sum_union
private alias Uj:=zero_add
private alias Uk:=le_rfl
private alias Ul:=mul_add
private alias Um:=div_eq_mul_inv
private alias Un:=zero_mul
private alias Uo:=sum_insert
private alias Up:=filter_subset
private alias Uq:=mul_zero
private alias Ur:=norm_add_le
private alias Ut:=lt_or_gt_of_ne
private alias Uu:=notMem_empty
private alias Uv:=iff_false
private alias Uw:=mul_pos
private alias Ux:=norm_nonneg
private alias Uy:=sum_eq_zero
private alias Uz:=ne_of_mem_erase
private alias UA:=smul_eq_mul
private alias UB:=sum_comm
private alias UD:=add_sum_erase
private alias UE:=div_nonneg
private alias UF:=sq_nonneg
private alias UH:=min_le_left
private alias UI:=min_le_right
private alias UJ:=mem_insert_of_mem
private alias UK:=sum_const_zero
private alias UL:=le_of_eq
private alias ⟨B,UM⟩:=mem_filter
private alias ⟨UN,UO⟩:=mem_product
private alias ⟨UP,UQ⟩:=mem_Icc
private alias ⟨UR,US⟩:=mem_Ioc
private alias ⟨UT,UU⟩:=mem_Ico
private alias ⟨UV,UW⟩:=mem_Ioo
private alias ⟨UX,UY⟩:=mem_range
private noncomputable abbrev UZ:=starRingEnd ℂ
private noncomputable abbrev U0:=Complex.I
private abbrev R:=Finset.range
private abbrev F:=Nat.log 2
private abbrev Bc:=Nat.sqrt
private abbrev Ba:=Finset
private lemma U1 {ι M:Type*}[AddCommMonoid M]{s:Ba ι}{f g:ι->M}(h:∀x∈s,f x=g x):∑x∈s,f x=∑x∈s,g x:=sum_congr rfl h
private lemma U2 {a:Nat}(h:0<a:=by omega):(0:Z)<(a:Z):=Nat.cast_pos.mpr h
private lemma U3 {a:Nat}(h:1<=a:=by omega):(1:Z)<=(a:Z):=Nat.one_le_cast.mpr h
private lemma U4 {a b:Nat}(h:a<=b:=by omega):(a:Z)<=(b:Z):=Nat.cast_le.mpr h
private lemma U5 {a b:Nat}(h:a<b:=by omega):(a:Z)<(b:Z):=Nat.cast_lt.mpr h
private lemma U6 {a:Nat}(h:1<=a:=by omega):0<=log (a:Z):=Real.log_nonneg (Nat.one_le_cast.mpr h)
private lemma Bb (a:Nat):(0:Z)<=(a:Z):=Nat.cast_nonneg a
private lemma O {p:Prop}(h:p:=by omega):p:=h
private lemma G {p:Prop}(h:p:=by positivity):p:=h
private lemma E {p:Prop}(h:p:=by ring):p:=h
private lemma K {p:Prop}(h:p:=by linarith):p:=h
private lemma D {p:Prop}[Decidable p](h:p:=by decide):p:=h
private lemma V {p:Prop}(h:p:=by norm_num):p:=h
private lemma U7 {p:Prop}(h:p:=by nlinarith):p:=h
private lemma U8 {p:Prop}(h:p:=by field_simp):p:=h
private lemma U9 {p:Prop}(h:p:=by field_simp;ring):p:=h
private lemma Bd {a:Nat}(h:a≠0):2^(F a)<=a:=Nat.pow_log_le_self 2 h
private lemma Be (a:Nat):a<2^(F a+1):=Nat.lt_pow_succ_log_self D a
private lemma Bf {a b:Nat}(h:2^a<=b):a<=F b:=Nat.le_log_of_pow_le D h
private lemma Bg {a b:Nat}(h:a≠0)(h2:a<2^b):F a<b:=Nat.log_lt_of_lt_pow h h2
private def lI (s k:Nat):Nat:=(Ioc s (s+k)).lcm id
private def Ja (s k:Nat):Nat:=∏i∈Ioc s (s+k),i
private def Ln (k:Nat):Nat:=(Icc 1 k).lcm id
private def S (m k a:Nat):Ba Nat:=if a<=1 then Ioc m (m+k) else (Ioc m (m+k)).filter (λx=>¬ a∣x)
private lemma Jb (k:Nat):Ln k=lI 0 k:=by unfold Ln lI;congr 1;ext x;simp only[Y4,Y5,Uj];omega
private lemma Jc {s k x:Nat} (a:x∈Ioc s (s+k)):0<x:=by have:=UR a;omega
private lemma Jd (a:Ba Nat):a.lcm id∣∏x∈a,x:=lcm_dvd λ_ hx=>dvd_prod_of_mem id hx
private lemma Je {a:Ba Nat} (h:∀x∈a,0<x):0<a.lcm id:=Nat.pos_of_dvd_of_pos (Jd a) (YX h)
private lemma Jf (s k:Nat):lI s k∣Ja s k:=Jd _
private lemma Jg (s k:Nat):0<Ja s k:=YX λ_ hx=>Jc hx
private lemma Jh (s k:Nat):0<lI s k:=Je λ_ hx=>Jc hx
private lemma Ji (k:Nat):0<Ln k:=by rw[Jb];exact Jh 0 k
private lemma Jj (s k:Nat):0<Ja s k/lI s k:=by
 have h:=Wl (Jf s k);exact WZ λa=>by
  rw[a,Uq]at h;exact Wf (Jg s k) h.symm
private lemma Jk {a b p:Nat}(c:0<a)(d:0<b):(a*b).factorization p=a.factorization p+b.factorization p:=by rw[Nat.factorization_mul (Wf c) (Wf d),Finsupp.add_apply]
private lemma Jl (a k p:Nat):(a^k).factorization p=k*a.factorization p:=by rw[Nat.factorization_pow,Finsupp.smul_apply,UA]
private lemma Jm {a b:Nat}(c:0<a)(d:0<b)(h:∀p,p.Prime->a.factorization p<=b.factorization p):a∣b:=by
 rw[<-Nat.factorization_le_iff_dvd (Wf c) (Wf d)];intro p;by_cases e:p.Prime
 ·exact h p e
 ·simp[Nat.factorization_eq_zero_of_not_prime _ e]
private lemma Jn (p x n:Nat) (h:x<=n):Nat.log p x<n+2:=by
 by_cases a:x=0
 ·subst a;simp
 ·exact Yq (Nat.log_lt_self p a) O
private lemma Jo {b:Ba Nat}(c:∀x∈b,0<x)(p:Nat):(∏x∈b,x).factorization p=∑x∈b,x.factorization p:=by
 classical
 induction b using X9 with
 | empty=>simp
 | insert a s ha ih=>
  rw[prod_insert ha,Uo ha,Jk (c a (mem_insert_self a s)) (YX λx d=>c x (UJ d)),ih λx d=>c x (UJ d)]
private lemma Jq {x p a:Nat}(b:0<x)(c:p.Prime)(d:Nat.log p x<a):x.factorization p=∑j∈Ico 1 a,if p^j∣x then 1 else 0:=by
 rw[sum_ite,UK,Y8,YO,UA,Uc];suffices h:(Ico 1 a).filter (λj=>p^j∣x)=Icc 1 (x.factorization p) by
  rw[h,Wz];omega
 ext j;simp only[Y2,mem_Ico,Y4,c.pow_dvd_iff_le_factorization (Wf b)];have:x.factorization p<=Nat.log p x:=Wi c.one_lt (Wg b (W0 x p));omega
private lemma Jr {a:Ba Nat}(b:∀x∈a,0<x){p c:Nat}(d:p.Prime)(e:∀x∈a,Nat.log p x<c):(∏x∈a,x).factorization p=∑j∈Ico 1 c,(a.filter (λx=>p^j∣x)).card:=by rw[Jo b,U1 λx f=>Jq (b x f) d (e x f),UB];refine U1 λj _=>?_;rw[sum_ite,UK,Y8,YO,UA,Uc]
private lemma Js {b:Ba Nat}(d:∀x∈b,0<x){p c:Nat}(e:p.Prime)(g:∀x∈b,Nat.log p x<c):(b.lcm id).factorization p=∑j∈Ico 1 c,if 1<=(b.filter (λx=>p^j∣x)).card then 1 else 0:=by
 rw[sum_ite,UK,Y8,YO,UA,Uc];suffices h:(Ico 1 c).filter (λj=>1<=(b.filter (λx=>p^j∣x)).card)=Icc 1 ((b.lcm id).factorization p) by rw[h,Wz];omega
 have r:(b.lcm id).factorization p=b.sup (λa=>a.factorization p):=X7 (λa z=>Wf (d a z)) p;ext j;simp only[Y2,mem_Ico,Y4,r];have q:1<=j->(1<=(b.filter (λx=>p^j∣x)).card<->j<=b.sup (λa=>a.factorization p)):=by
  intro k;rw[Nat.one_le_iff_ne_zero,ne_eq,card_eq_zero,filter_eq_empty_iff];constructor
  ·intro l
   have u:∃x∈b,p^j∣x:=(by by_contra w;exact l λx i o=>w ⟨x,i,o⟩);obtain ⟨x,i,o⟩:=u;exact U ((e.pow_dvd_iff_le_factorization (Wf (d x i))).mp o) (le_sup (f:=λa=>a.factorization p) i)
  ·intro m t
   have:b.sup (λa=>a.factorization p)<=j-1:=Finset.sup_le λx i=>by
    have v:=t i;rw[e.pow_dvd_iff_le_factorization (Wf (d x i))]at v;omega
   omega
 constructor
 ·rintro ⟨⟨k,_⟩,n⟩;exact ⟨k,(q k).mp n⟩
 ·rintro ⟨k,m⟩
  have n:=(q k).mpr m;have s:j<c:=by
   have:b.sup (λa=>a.factorization p)<c:=by
    by_cases l:b.Nonempty
    ·obtain ⟨x,i,y⟩:=exists_mem_eq_sup b l (λa=>a.factorization p);rw[y];exact Yp (Wi e.one_lt (Wg (d x i) (W0 x p))) (g x i)
    ·rw[YF.mp l]at m;simp only[sup_empty,bot_eq_zero]at m;omega
   omega
  exact ⟨⟨k,s⟩,n⟩
private lemma Jt {b:Ba Nat}(d:∀x∈b,0<x){p e:Nat}(f:p.Prime)(g:1<=e)(c:e<=(b.lcm id).factorization p):∃x∈b,p^e∣x:=by
 have j:(b.lcm id).factorization p=b.sup (λa=>a.factorization p):=X7 (λa l=>Wf (d a l)) p;rw[j]at c;by_cases h:b.Nonempty
 ·obtain ⟨x,i,k⟩:=exists_mem_eq_sup b h (λa=>a.factorization p);rw[k]at c;exact ⟨x,i,(f.pow_dvd_iff_le_factorization (Wf (d x i))).mpr c⟩
 ·rw[YF.mp h]at c;simp only[sup_empty,bot_eq_zero]at c;omega
private lemma Ju (s k d:Nat)(a:0<d):((Ioc s (s+k)).filter (λx=>d∣x)).card=(s+k)/d-s/d:=by
 have c:((Ioc s (s+k)).filter (λx=>d∣x)).card=(Ioc (s/d) ((s+k)/d)).card:=by
  symm;refine card_bij (λq _=>d*q) ?_ ?_ ?_
  ·intro q h
   have e:=UR h;refine UM ⟨US ⟨?_,?_⟩,dvd_mul_right d q⟩
   ·exact Yq (Wd s a) (T d O)
   ·exact U (T d e.2) (V8 (s+k) d)
  ·intro j _ l _ f;exact WP a f
  ·intro x i
   obtain ⟨g,⟨q,rfl⟩⟩:=B i;have b:=UR g;refine ⟨q,US ⟨?_,?_⟩,rfl⟩
   ·exact Wb (Yp (V8 s d) b.1)
   ·exact (V9 a).mpr (by rw[Yt];exact b.2)
 rw[c,Nat.card_Ioc]
private lemma Jv {k p:Nat} (b:p.Prime):(Ln k).factorization p=Nat.log p k:=by
 rw[Jb,lI,X7 (f:=id) (λ_ c=>Wf (Jc c)) p];refine le_antisymm (Finset.sup_le λa c=>?_) ?_
 ·have:=UR c;exact Wi b.one_lt (U (Wg O (W0 a p)) O)
 ·by_cases d:k=0
  ·subst d;simp
  ·have e:p^Nat.log p k∈Ioc 0 (0+k):=(by rw[Y5,Uj];exact ⟨V6 b.pos,Nat.pow_log_le_self p d⟩);have g:(p^Nat.log p k).factorization p=Nat.log p k:=(by rw[Jl,b.factorization_self,Uc]);rw[<-g];exact le_sup (f:=λa=>a.factorization p) e
private lemma Jw {p t b:Nat}(a:p.Prime)(c:Nat.log p t<b):Nat.log p t=∑j∈Ico 1 b,if 1<=t/p^j then 1 else 0:=by rw[<-Jv a,Jb,lI,Js (λ_ d=>Jc d) a λx e=>Yp (Ws (by have:=UR e;omega)) c];refine U1 λj _=>?_;rw[Ju 0 t (p^j) (V6 a.pos),Uj,Nat.zero_div,Nat.sub_zero]
private lemma Jx {s k p a:Nat}(b:p.Prime)(c:Nat.log p (s+k)<a):(Ja s k/lI s k).factorization p=∑j∈Ico 1 a,((s+k)/p^j-s/p^j-1):=by
 have f:∀x∈Ioc s (s+k),Nat.log p x<a:=λx g=>Yp (Ws (UR g).2) c;have e:=YE (λx=>x.factorization p) (Wl (Jf s k));rw[Jk (Jh s k) (Jj s k)]at e;rw[show (Ja s k).factorization p=∑j∈Ico 1 a,((s+k)/p^j-s/p^j) by
   rw[Ja,Jr (λ_ d=>Jc d) b f];exact U1 λj _=>Ju s k (p^j) (V6 b.pos),
  show (lI s k).factorization p=∑j∈Ico 1 a,if 1<=(s+k)/p^j-s/p^j then 1 else 0 by
   rw[lI,Js (λ_ d=>Jc d) b f];exact U1 λj _=>by rw[Ju s k (p^j) (V6 b.pos)]]at e
 have:∑j∈Ico 1 a,((s+k)/p^j-s/p^j-1)+∑j∈Ico 1 a,(if 1<=(s+k)/p^j-s/p^j then 1 else 0)=∑j∈Ico 1 a,((s+k)/p^j-s/p^j):=(by rw[<-YM];exact U1 λj _=>by split_ifs <;> omega);omega
private lemma Jy {s k d:Nat}(b:1<=k)(a:0<d):(s+k)/d-s/d<=(k-1)/d+1:=by have:=WU s d;have:=WQ s a;have:=WU (k-1) d;have:=WQ (k-1) a;have c:s+k<d*(s/d+(k-1)/d+2):=(by have:d*(s/d+(k-1)/d+2)=d*(s/d)+d*((k-1)/d)+d+d:=E;omega);have:(s+k)/d<s/d+(k-1)/d+2:=(Nat.div_lt_iff_lt_mul a).mpr (by rw[Yt];exact c);exact Nat.sub_le_iff_le_add.mpr O
private lemma Jz (a b d:Nat) (c:0<d):a/d+b/d<=(a+b)/d:=(V9 c).mpr (by
  have:=V8 a d;have:=V8 b d;have:(a/d+b/d)*d=d*(a/d)+d*(b/d):=E;omega)
private lemma JA (s k:Nat)(a:1<=k):Ja s k/lI s k∣(k-1).factorial:=Jm (Jj s k) (Wh _) λp hp=>by
  rw[Jx hp (Jn p (s+k) (s+k) Uk),Wy hp (Jn p (k-1) (s+k) O)];exact YK λj _=>by
   have h1:=Jy (s:=s) a (V6 hp.pos (n:=j));have h2:=W4 ((k-1)/p^j);omega
private lemma JB (s k:Nat):k.factorial∣(Ja s k/lI s k)*Ln k:=Jm (Wh k) (V7 (Jj s k) (Ji k)) λp hp=>by
  rw[Jk (Jj s k) (Ji k),Jx hp (Jn p (s+k) (s+k) Uk),Jv hp,Jw hp (Jn p k (s+k) O),Wy hp (Jn p k (s+k) O),<-YM];exact YK λj _=>by
   have:=Jz s k (p^j) (V6 hp.pos (n:=j));split_ifs <;> omega
private lemma JC (a b:Nat)(c:a<=b):Ln (a+b)∣Ln b*choose (a+b) a:=by
 have g:0<choose (a+b) a:=W6 O;refine Jm (Ji _) (V7 (Ji b) g) λp d=>?_;rw[Jk (Ji b) g,Jv d,Jv d];set e:=Nat.log p (a+b);by_cases q:e=0
 ·omega
 ·by_cases r:p^e<=b
  ·exact U (Wi d.one_lt r) (WN _ _)
  ·have m:a+b≠0:=(by intro s;simp[e,s]at q);have o:p^e<=a+b:=Nat.pow_log_le_self p m;have l:p^(e-1)<=b:=(by apply Wk _ d.pos;rw[<-Uf,Nat.sub_add_cancel (O:1<=e)];have:2<=p:=d.two_le;nlinarith);have:e-1<=Nat.log p b:=Wi d.one_lt l;have:1<=(choose (a+b) a).factorization p:=(by have i:=Nat.choose_mul_factorial_mul_factorial (O:a<=a+b);rw[Nat.add_sub_cancel_left]at i;have n:=YE (λx=>x.factorization p) i;set f:=a+b+2;rw[Jk (V7 g (Wh a)) (Wh b),Jk g (Wh a),Wy d (Jn p a (a+b) O),Wy d (Jn p b (a+b) O),Wy d (Jn p (a+b) (a+b) Uk)]at n;have h:e∈Ico 1 f:=UU ⟨O,Jn p (a+b) (a+b) Uk⟩;have k:(∑j∈Ico 1 f,a/p^j)+(∑j∈Ico 1 f,b/p^j)+1 <=∑j∈Ico 1 f,(a+b)/p^j:=(by rw[<-YM,<-UD _ _ h,<-UD _ _ h];have:∑j∈(Ico 1 f).erase e,(a/p^j+b/p^j)<=∑j∈(Ico 1 f).erase e,(a+b)/p^j:=YK λj _=>Jz a b (p^j) (V6 d.pos);have:a/p^e=0:=Nat.div_eq_of_lt O;have:b/p^e=0:=Nat.div_eq_of_lt O;have:1<=(a+b)/p^e:=(V9 (V6 d.pos)).mpr (by simpa using o);omega);dsimp[f]at k;omega);omega
private lemma Bh (k:Nat):Ln k<=4^k:=by
 induction k using Nat.strong_induction_on with
 | _ k ih=>
  by_cases o:k<=1
  ·interval_cases k <;> decide
  ·rcases Nat.even_or_odd' k with ⟨m,rfl|rfl⟩
   ·have j:1<=m:=O
    have c:choose (2*m) m<=4^m:=(by have e:choose (2*m) m<=∑i∈R (2*m+1),choose (2*m) i:=single_le_sum (λ_ _=>W4 _) (UY O);rw[Nat.sum_range_choose,show (2:Nat)^(2*m)=4^m by rw[Yv];rfl]at e;exact e);have d:=Wg (V7 (Ji m) (W6 O)) (show Ln (2*m)∣Ln m*choose (2*m) m by rw[two_mul];exact JC m m Uk)
    calc Ln (2*m)<=Ln m*choose (2*m) m:=d
     _<=4^m*4^m:=V3 (ih m O) c
     _=4^(2*m):=by rw[<-Yw,two_mul]
   ·have j:1<=m:=O
    have c:choose (2*m+1) m<=4^m:=by
     have l:choose (2*m+1) m+choose (2*m+1) (m+1)<=∑i∈R (2*m+2),choose (2*m+1) i:=by
      have g:({m,m+1}:Ba Nat)⊆R (2*m+2):=λx n=>by
       simp only[Y7,mem_singleton]at n;exact UY O
      simpa[sum_pair (O:m≠m+1)] using
       sum_le_sum_of_subset (f:=λi=>choose (2*m+1) i) g
     have h:choose (2*m+1) (m+1)=choose (2*m+1) m:=(by rw[(O:2*m+1=m+(m+1))];exact (Nat.choose_symm_add (a:=m) (b:=m+1)).symm);rw[Nat.sum_range_choose,h,Ug,show (2:Nat)^(2*m)=4^m by rw[Yv];rfl]at l;omega
    have d:=Wg (V7 (Ji (m+1)) (W6 O))
     (show Ln (2*m+1)∣Ln (m+1)*choose (2*m+1) m by
      rw[(O:2*m+1=m+(m+1))];exact JC m (m+1) O)
    calc Ln (2*m+1)<=Ln (m+1)*choose (2*m+1) m:=d
     _<=4^(m+1)*4^m:=V3 (ih (m+1) O) c
     _=4^(2*m+1):=by rw[<-Yw];congr 1;omega
private lemma JD {m n k:Nat}(b:1<=k)(c:n<=m)(a:lI m k=lI n k):k*(m+k)^k<=Ln k*(n+k)^k:=by
 have d:k*(Ja m k/lI m k)∣k.factorial:=(by rw[<-Nat.mul_factorial_pred (O:k≠0)];exact Nat.mul_dvd_mul_left k (JA m k b));have l:k*Ja m k<=Ja n k*Ln k:=by
  apply Wg (V7 (Jg n k) (Ji k));have o:=Nat.mul_dvd_mul_left (lI m k) (d.trans (JB n k));have p:lI m k*(k*(Ja m k/lI m k))=k*Ja m k:=by
   calc _=k*(lI m k*(Ja m k/lI m k)):=E
    _=k*Ja m k:=by rw[Wl (Jf m k)]
  have q:lI m k*((Ja n k/lI n k)*Ln k)=Ja n k*Ln k:=by
   calc _=(lI n k*(Ja n k/lI n k))*Ln k:=by rw[a];ring
    _=Ja n k*Ln k:=by rw[Wl (Jf n k)]
  rwa[p,q]at o
 have g:∀s,Ja s k=∏i∈Icc 1 k,(s+i):=λs=>
  prod_bij (λx _=>x-s) (λ_ e=>by have:=UR e;exact UQ ⟨O,O⟩) (λ_ d _ r h=>by have:=UR d;have:=UR r;omega) (λi f=>by have:=UP f;exact ⟨s+i,US ⟨O,O⟩,O⟩) (λ_ e=>by have:=UR e;omega)
 have j:Ja n k*(m+k)^k<=Ja m k*(n+k)^k:=(by rw[g n,g m,show (m+k)^k=∏ _i∈Icc 1 k,(m+k) by simp,show (n+k)^k=∏ _i∈Icc 1 k,(n+k) by simp,<-prod_mul_distrib,<-prod_mul_distrib];exact prod_le_prod' λi f=>by have:=UP f;nlinarith);apply Wj _ (Jg n k)
 calc Ja n k*(k*(m+k)^k)=k*(Ja n k*(m+k)^k):=E
  _<=k*(Ja m k*(n+k)^k):=T k j
  _=(k*Ja m k)*(n+k)^k:=E
  _<=(Ja n k*Ln k)*(n+k)^k:=I _ l
  _=Ja n k*(Ln k*(n+k)^k):=E
private lemma JE {m n k:Nat}(b:2<=k)(c:n+k<=m)(a:lI m k=lI n k):m+k<4*(n+k):=by
 have d:(m+k)^k<(4*(n+k))^k:=by
  have:0<(m+k)^k:=V6 O
  calc _<2*(m+k)^k:=O
   _<=k*(m+k)^k:=I _ b
   _<=Ln k*(n+k)^k:=JD O O a
   _<=4^k*(n+k)^k:=I _ (Bh k)
   _=(4*(n+k))^k:=by rw[Y9]
 by_contra e;exact Ww.mpr (V4 (W5 e) k) d
private lemma JF (m k a:Nat)(b:1<=k):(if a<=1 then 1 else (k/a).factorial)*(∏x∈S m k a,x)∣k.factorial*(S m k a).lcm id:=by
 have g:∀x∈S m k a,0<x:=by
  intro x c;unfold S at c;split_ifs at c with ha
  ·exact Jc c
  ·exact Jc (B c).1
 have o:=Je g;have l:0<∏x∈S m k a,x:=YX g;have q:0<(if a<=1 then 1 else (k/a).factorial):=(by split_ifs <;> [decide;exact Wh _]);refine Jm (V7 q l) (V7 (Wh k) o) λp e=>?_;set Y:=m+k+2;have v:∀x∈S m k a,Nat.log p x<Y:=λx c=>by
  have N:x∈Ioc m (m+k):=(by unfold S at c;split_ifs at c <;> [exact c;exact (B c).1]);exact Jn p x (m+k) (UR N).2
 rw[Jk q l,Jk (Wh k) o,Jr g e v,Js g e v,Wy e (Jn p k (m+k) O)];split_ifs with ha
 ·simp only[Nat.factorization_one,Finsupp.coe_zero,Pi.zero_apply,Uj];rw[<-YM];refine YK λj _=>?_;have:((S m k a).filter (λx=>p^j∣x)).card<=(m+k)/p^j-m/p^j:=(by rw[<-Ju m k (p^j) (V6 e.pos)];apply YS;intro x c;rw[Y2]at c ⊢;unfold S at c;simp only[ha,↓reduceIte]at c;exact c);have W:=Jy (s:=m) b (V6 e.pos (n:=j));have X:(k-1)/p^j<=k/p^j:=Wo O;have w:=W4 (k/p^j);split_ifs <;> omega
 ·have:2<=a:=O
  rw[Wy e (Jn p (k/a) (m+k) (U (We k a) O))];rw[<-YM,<-YM];refine YK λj _=>?_;set d:=p^j;have i:0<d:=V6 e.pos;set f:=Ioc m (m+k);have r:(f.filter (λx=>d∣x)).card =((S m k a).filter (λx=>d∣x)).card+(f.filter (λx=>Nat.lcm d a∣x)).card:=by
   have y:f.filter (λx=>d∣x)=((S m k a).filter (λx=>d∣x)) ∪ (f.filter (λx=>Nat.lcm d a∣x)):=(by ext x;simp only[YJ,Y2,S,ha,↓reduceIte,Nat.lcm_dvd_iff];tauto);have z:Disjoint ((S m k a).filter (λx=>d∣x))
     (f.filter (λx=>Nat.lcm d a∣x)):=by
    rw[YZ];intro x t u;simp only[Y2,S,ha,↓reduceIte,Nat.lcm_dvd_iff]at t u;exact t.1.2 u.2.2
   rw[y,YG z]
  have P:=Ju m k d i;have h:0<Nat.lcm d a:=Nat.lcm_pos i O;have Q:=Ju m k (Nat.lcm d a) h;have W:=Jy (s:=m) b i;have X:(k-1)/d<=k/d:=Wo O;have H:Nat.lcm d a<=a*d:=(by have:Nat.lcm d a*WR d a=d*a:=Nat.lcm_mul_gcd d a;have:1<=WR d a:=WZ (by intro w;have:=Nat.gcd_eq_zero_iff.mp w;omega);nlinarith);have:k/a/d<=(m+k)/Nat.lcm d a-m/Nat.lcm d a:=(by rw[Nat.div_div_eq_div_mul];have:k/(a*d)<=k/Nat.lcm d a:=WV H h;have a1:=Jz m k (Nat.lcm d a) h;omega);have:k/a/d+((S m k a).filter (λx=>d∣x)).card<=k/d+1:=(by dsimp[f]at r;rw[P,Q]at r;omega);have:k/a/d<=k/d:=Wo (We k a);split_ifs <;> omega
private lemma JG (m k a:Nat):(if a<=1 then k else k-(k/a+1))<=(S m k a).card:=by
 unfold S;split_ifs with ha
 ·rw[Nat.card_Ioc];omega
 ·have b:0<a:=O
  have c:((Ioc m (m+k)).filter (λx=>¬ a∣x)).card+((Ioc m (m+k)).filter (λx=>a∣x)).card=(Ioc m (m+k)).card:=(by rw[<-YG (YY.mpr (λ_ _ e f=>e f))];congr 1;ext x;simp only[YJ,Y2];tauto);rw[Nat.card_Ioc,Ju m k a b]at c;have:(m+k)/a-m/a<=k/a+1:=by
   by_cases d:k=0
   ·subst d;simp
   ·exact U (Jy O b) (Nat.add_le_add_right (Wo O) 1)
  omega
private lemma JH (k q:Nat)(a:q<=k):k.factorial<=q.factorial*k^(k-q):=by
 have h:∀t,q+t<=k->(q+t).factorial<=q.factorial*k^t:=by
  intro t
  induction t with
  | zero=>intro _;simp
  | succ t ih=>
   intro b;rw[<-Nat.add_assoc,Nat.factorial_succ,Uf]
   calc (q+t+1)*(q+t).factorial<=k*(q.factorial*k^t):=V3 O (ih O)
    _=q.factorial*(k^t*k):=E
 simpa[Wu a] using h (k-q) O
private lemma JI {m k a0:Nat}(a:2<=k)(b:k<=m):(m/k)^(k-(if a0<=1 then 0 else k/a0)-1)<=(m+k)*(S m k a0).lcm id:=by
 set c:=S m k a0;have l:∀x∈c,0<x:=(by intro x d;unfold c S at d;split_ifs at d <;> [exact Jc d;exact Jc (B d).1]);have s:=JF m k a0 O;have e:(if a0<=1 then 1 else (k/a0).factorial)*(∏x∈c,x)<=k.factorial*c.lcm id:=Wg (V7 (Wh k) (Je l)) s;set q:=if a0<=1 then 0 else k/a0;have n:q<=k:=(by dsimp[q];split_ifs <;> [omega;exact We k a0]);have j:(if a0<=1 then 1 else (k/a0).factorial)=q.factorial:=(by dsimp[q];split_ifs <;> simp);rw[j]at e;have o:=JH k q n;have t:q.factorial*(∏x∈c,x)<=q.factorial*(k^(k-q)*c.lcm id):=by
  calc _<=k.factorial*c.lcm id:=e
   _<=(q.factorial*k^(k-q))*c.lcm id:=I _ o
   _=q.factorial*(k^(k-q)*c.lcm id):=E
 have g:∏x∈c,x<=k^(k-q)*c.lcm id:=Wj t (Wh q);have h:m^c.card<=∏x∈c,x:=by
  calc _=∏ _x∈c,m:=by simp
   _<=∏x∈c,x:=prod_le_prod' λx d=>by
     have u:x∈Ioc m (m+k):=(by unfold c S at d;split_ifs at d <;> [exact d;exact (B d).1]);have:=UR u;omega
 have i:k-q-1<=c.card:=(by have f:=JG m k a0;dsimp[q,c]at f ⊢;split_ifs at f ⊢ <;> omega);have p:(m/k)*k<=m:=(by rw[Yt];exact V8 m k);have r:k^(k-q)*(m/k)^(k-q-1)<=k*m^c.card:=by
  have w:k^(k-q)=k*k^(k-q-1):=by
   have:1<=k-q:=by
    dsimp[q];split_ifs with ha
    ·omega
    ·have:k/a0<=k/2:=WV O D;omega
   rw[<-Ug,Nat.sub_add_cancel this]
  rw[w,Yu,<-Y9]
  calc k*(k*(m/k))^(k-q-1)<=k*m^(k-q-1):=T k (V4 (by rw[Yt];exact p) _)
   _<=k*m^c.card:=T k (V5 O i)
 have v:k^(k-q)*(m/k)^(k-q-1)<=k^(k-q)*((m+k)*c.lcm id):=by
  calc _<=k*m^c.card:=r
   _<=k*(∏x∈c,x):=T k h
   _<=k*(k^(k-q)*c.lcm id):=T k g
   _=k^(k-q)*(k*c.lcm id):=E
   _<=k^(k-q)*((m+k)*c.lcm id):=T _ (I _ O)
 exact Wj v (V6 O)
private lemma JJ {p r:Nat}(a:2<=r):p^r+2*p^(r-1)<=(p+1)^r:=by
 obtain ⟨t,rfl⟩:=WS a
 induction t with
 | zero=>
  simp only[Y8];have:2-1=1:=rfl;rw[this];have:(p+1)^2=p^2+2*p^1+1:=E;omega
 | succ t ih=>
  have b:2+(t+1)-1=2+t:=O;have c:2+t-1+1=2+t:=O;rw[b,(O:2+(t+1)=(2+t)+1),Ug]
  calc
   p*p^(2+t)+2*p^(2+t)= p*(p^(2+t)+2*p^(2+t-1)):=by
      rw[Ul,<-Yu,Yt p 2,Yu,<-Ug p (2+t-1),c]
   _<=(p+1)*(p+1)^(2+t):=V3 O (ih O)
   _=(p+1)^(2+t+1):=by rw[<-Ug]
private lemma Bj {m k j r p1 p2:Nat}(z0:k^2<4*m)(hj:1<=j)(hr:2<=r)(z1:1<=p1)(z2:p1<p2)(h1:m<j*p1^r)(h2:j*p2^r<=m+k):False:=by
 have e:p1+1<=p2:=O;have d:p1^r+2*p1^(r-1)<=p2^r:=U (JJ hr) (V4 e r);have b:2*j*p1^(r-1)<=j*p2^r-j*p1^r:=by
  have:j*p1^r+2*j*p1^(r-1)<=j*p2^r:=by
   calc _=j*(p1^r+2*p1^(r-1)):=E
    _<=j*p2^r:=T j d
  omega
 have c:2*j*p1^(r-1)<=k:=U b O;have h:=V4 c 2;have f:p1^(r-1)*p1^(r-1)=p1^r*p1^(r-2):=(by rw[<-Yw,<-Yw];congr 1;omega);have a:1<=p1^(r-2):=Wq _ _ O;have:4*m<(2*j*p1^(r-1))^2:=by
  calc _<4*(j*p1^r):=Wa h1 D
   _<=4*j*(j*p1^r)*p1^(r-2):=by have g:4*(j*p1^r)<=4*j*(j*p1^r):=U7;exact U g (WW _ a)
   _=4*j*j*(p1^r*p1^(r-2)):=E
   _=4*j*j*(p1^(r-1)*p1^(r-1)):=by rw[f]
   _=(2*j*p1^(r-1))^2:=E
 omega
private def JK (m n k a:Nat):Ba (Nat×Nat):=((Icc 1 a)×ˢ(Icc 1 a)).filter (λp=>p.2<p.1/\p.2*m<p.1*(n+k)/\p.1*n<p.2*(m+k))
private def JL (m n k X:Nat):Ba (Nat×Nat):=(JK m n k X).filter (λp=>Coprime p.1 p.2)
private def JM (m n k a b:Nat):Ba (Nat×Nat):=(JK m n k a).filter (λp=>b<p.1/WR p.1 p.2)
private lemma JN {m n k X:Nat}(b:1<=m)(a:n<=m)(c:1<=X):(JL m n k X).card<=2*k*X^2/m+2:=by
 set f:=X^2*n/(m+k);set g:=X^2*(n+k)/m;have Y:InjOn (λp:Nat×Nat=>X^2*p.2/p.1) (JL m n k X:Set (Nat×Nat)):=by
  intro d ah e ai v;have h:=B ah;have i:=B h.1;have o:=B ai;have a4:=B o.1;have l:=UN i.1;have a5:=UN a4.1;have a6:1<=d.1/\d.1<=X:=UP l.1;have a7:1<=e.1/\e.1<=X:=UP a5.1;have r:d.1*e.2=e.1*d.2:=by
   by_contra ag;have y:d.1*(X^2*d.2/d.1)<=X^2*d.2:=V8 _ _;have x:X^2*d.2<d.1*(X^2*d.2/d.1+1):=Wd _ O;have t:e.1*(X^2*e.2/e.1)<=X^2*e.2:=V8 _ _;have s:X^2*e.2<e.1*(X^2*e.2/e.1+1):=Wd _ O;dsimp only at v;rw[<-v]at t s;set q:=X^2*d.2/d.1;have ao:d.1*e.1<=X^2:=(by rw[sq];exact V3 a6.2 a7.2);rcases Ut ag with hlt|hgt
   ·have a8:e.1*(X^2*d.2)<e.1*(d.1*(q+1)):=Wa x O
    have a9:d.1*(e.1*q)<=d.1*(X^2*e.2):=T d.1 t;have j:d.1*e.2+1<=e.1*d.2:=O;have w:d.1*(X^2*e.2)+X^2<=e.1*(X^2*d.2):=by
     calc _=(d.1*e.2+1)*X^2:=E
      _<=(e.1*d.2)*X^2:=I _ j
      _=e.1*(X^2*d.2):=E
    have a0:e.1*(d.1*(q+1))=d.1*(e.1*q)+d.1*e.1:=E;omega
   ·have a9:d.1*(X^2*e.2)<d.1*(e.1*(q+1)):=Wa s O
    have a8:e.1*(d.1*q)<=e.1*(X^2*d.2):=T e.1 y;have j:e.1*d.2+1<=d.1*e.2:=O;have w:e.1*(X^2*d.2)+X^2<=d.1*(X^2*e.2):=by
     calc _=(e.1*d.2+1)*X^2:=E
      _<=(d.1*e.2)*X^2:=I _ j
      _=d.1*(X^2*e.2):=E
    have a0:d.1*(e.1*(q+1))=e.1*(d.1*q)+d.1*e.1:=E;omega
  have u:d.1=e.1:=(by have aa:d.1∣e.1:=h.2.dvd_of_dvd_mul_right ⟨e.2,K⟩;have ab:e.1∣d.1:=o.2.dvd_of_dvd_mul_right ⟨d.2,K⟩;exact Nat.dvd_antisymm aa ab);have N:d.2=e.2:=(by rw[u]at r;exact WP O r.symm);exact Yd u N
 have P:Yc (λp:Nat×Nat=>X^2*p.2/p.1)
   (JL m n k X:Set (Nat×Nat)) (Icc f g:Set Nat):=by
  intro p aj;have h:=B aj;have i:=B h.1;have l:=UN i.1;have aq:1<=p.1/\p.1<=X:=UP l.1;simp only[mem_coe,Y4];constructor
  ·apply (V9 O).mpr
   have ac:(m+k)*f<=X^2*n:=V8 _ _;have ad:p.1*((m+k)*f)<=p.1*(X^2*n):=T p.1 ac;have ae:p.1*(X^2*n)<(m+k)*(X^2*p.2):=by
    have:=i.2.2.2
    calc _=X^2*(p.1*n):=E
     _<X^2*(p.2*(m+k)):=Wa this (V6 O)
     _=(m+k)*(X^2*p.2):=E
   have:(m+k)*(f*p.1)<(m+k)*(X^2*p.2):=K;exact L (Wb this)
  ·have a1:m*(X^2*p.2/p.1)< m*(g+1):=(by have ad:p.1*(X^2*p.2/p.1)<=X^2*p.2:=V8 _ _;have ae:X^2*(p.2*m)<X^2*(p.1*(n+k)):=Wa i.2.2.1 (V6 O);have ap:X^2*(n+k)< m*(g+1):=Wd _ O;nlinarith);have:=Wb a1;omega
 have Q:(JL m n k X).card<=(Icc f g).card:=YU _ P Y;rw[Wz]at Q;have al:g-f<=2*k*X^2/m+1:=by
  by_cases af:g<=f
  ·simp[W1 af]
  ·have z:m*g<=X^2*(n+k):=V8 _ _
   have H:X^2*n<(m+k)*(f+1):=Wd _ O;have an:m*(m+k)*g< m*(m+k)*(f+1)+k*X^2*(m+n+k):=(by have h:(m+k)*(m*g)<=(m+k)*(X^2*(n+k)):=T _ z;have o:m*(X^2*n)< m*((m+k)*(f+1)):=Wa H O;have ar:(m+k)*(X^2*(n+k))=m*(X^2*n)+k*X^2*(m+n+k):=E;nlinarith);have a2:m+n+k<=2*(m+k):=O;have am:m*(m+k)*g<(m+k)*(m*(f+1)+2*k*X^2):=(by have:k*X^2*(m+n+k)<=k*X^2*(2*(m+k)):=T _ a2;nlinarith);have ak:m*g< m*(f+1)+2*k*X^2:=(by have:(m+k)*(m*g)<(m+k)*(m*(f+1)+2*k*X^2):=K;exact Wb this);have a3:m*(g-f-1)<=2*k*X^2:=by
    by_cases h:g<=f+1
    ·simp[(O:g-f-1=0)]
    ·have:m*(g-f-1)+m*(f+1)=m*g:=(by rw[<-Ul];congr 1;omega);omega
   have W:(g-f-1)*m<=2*k*X^2:=(by rw[Yt];exact a3);have as:g-f-1<=2*k*X^2/m:=(V9 (O:0< m)).mpr W;omega
 omega
private lemma JO {c b:Type*}[DecidableEq b](s:Ba c)(t:c->Ba b)(f:b->Z)(d:∀x,0<=f x):∑x∈s.biUnion t,f x<=∑a∈s,∑x∈t a,f x:=by
 classical
 induction s using X9 with
 | empty=>simp
 | insert a s ha ih=>
  rw[biUnion_insert,Uo ha];have:∑x∈t a ∪ s.biUnion t,f x<=(∑x∈t a,f x)+∑x∈s.biUnion t,f x:=(by have e:=sum_union_inter (s₁:=t a) (s₂:=s.biUnion t) (f:=f);have:0<=∑x∈t a ∩ s.biUnion t,f x:=YL λx _=>d x;linarith);linarith
private lemma JP {a:Nat}(b:1<=a):∑j∈Icc 1 a,((j:Z))⁻¹<=1+log (a:Z):=by
 induction a with
 | zero=>omega
 | succ a ih=>
  by_cases k:a=0
  ·subst k;simp
  ·have e:1<=a:=O;have f:Icc 1 (a+1)=insert (a+1) (Icc 1 a):=(by ext x;simp only[Y4,Y7];omega);rw[f,Uo (by simp)];have l:(((a+1:Nat):Z))⁻¹<=log ((a+1:Nat):Z)-log (a:Z):=(by have d:=U2 e;have c:(0:Z)<((a+1:Nat):Z):=G;have g:=Real.add_one_le_exp (-(((a+1:Nat):Z))⁻¹);have h:(a:Z)/((a+1:Nat):Z)<=Real.exp (-(((a+1:Nat):Z))⁻¹):=(by have:(a:Z)/((a+1:Nat):Z)=-(((a+1:Nat):Z))⁻¹+1:=(by push_cast;field_simp;ring);rw[this];exact g);have i:=Xj (div_pos d c) h;rw[Real.log_div (Yx d) (Yx c),Real.log_exp]at i;linarith);linarith[ih e]
private lemma JQ (b:Nat->Z)(a c:Nat)(_hA:1<=a)(e:a<c):∑x∈Ioc a c,(b x-b (x-1))/(x:Z)=b c/(c:Z)-b a/((a+1:Nat):Z)+∑x∈Ioo a c,b x*(((x:Z))⁻¹-(((x+1:Nat):Z))⁻¹):=by
 obtain ⟨d,rfl⟩:=WS (O:a+1<=c)
 induction d with
 | zero=>
  rw[show Ioc a (a+1+0)={a+1} by ext x;simp only[Y5,mem_singleton];omega,show Ioo a (a+1+0)=∅ by ext x;simp only[Y6,Uu,Uv];omega,sum_singleton,Uh,Y8,Y8,Wt,sub_div]
 | succ d ih=>
  set f:=a+1+d;rw[(O:a+1+(d+1)=f+1),show Ioc a (f+1)=insert (f+1) (Ioc a f) by ext x;simp only[Y5,Y7];omega,Uo (by simp only[Y5];omega),show Ioo a (f+1)=insert f (Ioo a f) by ext x;simp only[Y6,Y7];omega,Uo (by simp only[Y6];omega),ih O,Wt];have g:(b (f+1)-b f)/((f+1:Nat):Z)=b (f+1)/((f+1:Nat):Z)-b f*(((f+1:Nat):Z))⁻¹:=(by rw[sub_div,Um (b f)]);linarith[g,Um (b f) (f:Z),mul_sub (b f) ((f:Z))⁻¹ (((f+1:Nat):Z))⁻¹]
private lemma JR (a b:Nat)(_hA:1<=a)(c:a<b):∑x∈Ioo a b,(((x:Z))⁻¹-(((x+1:Nat):Z))⁻¹)=(((a+1:Nat):Z))⁻¹-(b:Z)⁻¹:=by
 obtain ⟨d,rfl⟩:=WS (O:a+1<=b)
 induction d with
 | zero=>rw[show Ioo a (a+1+0)=∅ by ext x;simp only[Y6,Uu,Uv];omega,Uh,Y8,sub_self]
 | succ d ih=>
  set e:=a+1+d;rw[(O:a+1+(d+1)=e+1),show Ioo a (e+1)=insert e (Ioo a e) by ext x;simp only[Y6,Y7];omega,Uo (by simp only[Y6];omega),ih O];ring
private lemma JS {m n k a b:Nat}(e:1<=m)(d:n<=m)(c:1<=b):∑p∈(JL m n k a).filter (λp=>b<p.1),((p.1:Z))⁻¹<=4*(k:Z)*(a:Z)/(m:Z)+2/(b:Z):=by
 by_cases a9:a<=b
 ·rw[show (JL m n k a).filter (λp=>b<p.1)=∅ by
   ext p;simp only[JL,JK,Y2,Y3,Y4,Uu,Uv];omega,Uh]
  positivity
 ·have z:b<a:=O
  set l:=(JL m n k a).filter (λp=>b<p.1);let h:Nat->Z:=λx=>((JL m n k x).card:Z);set i:Nat->Z:=λx=>((x:Z))⁻¹-(((x+1:Nat):Z))⁻¹;have a3:=YV (s:=l) (t:=Ioc b a) (g:=fst) (f:=λp:Nat×Nat=>((p.1:Z))⁻¹)
   λp v=>by have H:=B v;exact US ⟨H.2,(UP (UN (B (B H.1).1).1).1).2⟩
  have P:∑p∈l,((p.1:Z))⁻¹=∑x∈Ioc b a,(h x-h (x-1))/(x:Z):=by
   rw[<-a3];refine U1 λx q=>?_;have a6:=UR q;have Q:∑p∈l.filter (λp=>p.1=x),((p.1:Z))⁻¹=((l.filter (λp=>p.1=x)).card:Z)/(x:Z):=(by rw[U1 λp v=>by rw[(B v).2],YO,YQ,Um]);rw[Q];congr 1;have W:JL m n k x=JL m n k (x-1) ∪ l.filter (λp=>p.1=x):=by
    ext p;simp only[l,JL,JK,YJ,Y2,Y3,Y4];constructor
    ·rintro ⟨⟨⟨⟨j,o⟩,h3⟩,h4⟩,hc⟩
     by_cases N:p.1=x
     ·exact Yf ⟨⟨⟨⟨⟨⟨j,O⟩,⟨h3.1,O⟩⟩,h4⟩,hc⟩,O⟩,N⟩
     ·exact Ye ⟨⟨⟨⟨j,O⟩,⟨h3.1,O⟩⟩,h4⟩,hc⟩
    ·rintro (⟨⟨⟨⟨j,o⟩,h3⟩,h4⟩,hc⟩|⟨⟨⟨⟨⟨⟨j,o⟩,h3⟩,h4⟩,hc⟩,_⟩,N⟩)<;> exact ⟨⟨⟨⟨j,O⟩,⟨h3.1,O⟩⟩,h4⟩,hc⟩
   have a2:Disjoint (JL m n k (x-1)) (l.filter (λp=>p.1=x)):=YZ.mpr λp j o=>by
    have:=UP (UN (B (B j).1).1).1;have:=(B o).2;omega
   have r:=YE Finset.card W;rw[YG a2]at r;linarith[show h x=h (x-1)+((l.filter (λp=>p.1=x)).card:Z) by dsimp[h];exact_mod_cast r]
  rw[P,JQ h b a c z];have Y:(0:Z)<(m:Z):=(by exact_mod_cast (O:0< m));have y:∀x:Nat,1<=x->h x<=2*(k:Z)*(x:Z)^2/(m:Z)+2:=λx q=>by
   have j:h x<=((2*k*x^2/m:Nat):Z)+2:=(by dsimp[h];exact_mod_cast JN (m:=m) (n:=n) (k:=k) (X:=x) e d q);have o:((2*k*x^2/m:Nat):Z)<=(2*(k:Z)*(x:Z)^2)/(m:Z):=(by rw[Yl Y];exact_mod_cast (show (2*k*x^2/m)*m<=2*k*x^2 by rw[Yt];exact V8 _ _));linarith
  have a0:(0:Z)<(a:Z):=U2;have a4:h a/(a:Z)<=2*(k:Z)*(a:Z)/(m:Z)+2*(a:Z)⁻¹:=U (Yj (y a O) (L a0)) (UL U8);have a5:0<=h b/((b+1:Nat):Z):=(by dsimp[h];positivity);have u:∑x∈Ioo b a,h x*i x<=2*(k:Z)*(a:Z)/(m:Z)+2*((((b+1:Nat):Z))⁻¹-(a:Z)⁻¹):=by
   have a7:∀x∈Ioo b a,h x*i x<=2*(k:Z)/(m:Z)+2*i x:=λx q=>by
    have a6:=UV q;have:(0:Z)<(x:Z):=U2;have w:i x=1/((x:Z)*((x+1:Nat):Z)):=(by dsimp[i];push_cast;field_simp;ring);have j:=Yh (y x O) (by rw[w];positivity:0<=i x);have o:(2*(k:Z)*(x:Z)^2/(m:Z))*i x<=2*(k:Z)/(m:Z):=(by rw[w,(U8:(2*(k:Z)*(x:Z)^2/(m:Z))*(1/((x:Z)*((x+1:Nat):Z)))=(2*(k:Z)/(m:Z))*((x:Z)/((x+1:Nat):Z)))];have a8:(x:Z)<=((x+1:Nat):Z):=(by push_cast;linarith);nlinarith only[(div_le_one (G:(0:Z)<((x+1:Nat):Z))).mpr a8,(G:0<=2*(k:Z)/(m:Z))]);linarith[j,o,add_mul (2*(k:Z)*(x:Z)^2/(m:Z)) 2 (i x)]
   calc _<=∑x∈Ioo b a,(2*(k:Z)/(m:Z)+2*i x):=YK a7
    _=((Ioo b a).card:Z)*(2*(k:Z)/(m:Z))+2*((((b+1:Nat):Z))⁻¹-(a:Z)⁻¹):=by rw[YM,YO,YQ,<-YP,JR b a c z]
    _<=(a:Z)*(2*(k:Z)/(m:Z))+2*((((b+1:Nat):Z))⁻¹-(a:Z)⁻¹):=by have r:((Ioo b a).card:Z)<=(a:Z):=(by rw[Nat.card_Ioo];exact_mod_cast (O:a-b-1<=a));linarith[Yh r (G:0<=2*(k:Z)/(m:Z))]
    _=2*(k:Z)*(a:Z)/(m:Z)+2*((((b+1:Nat):Z))⁻¹-(a:Z)⁻¹):=E
  have a1:2*(((b+1:Nat):Z))⁻¹<=2/(b:Z):=(by rw[Um];linarith[inv_anti₀ (U2:(0:Z)<(b:Z)) (by push_cast;linarith:(b:Z)<=((b+1:Nat):Z))]);dsimp[i]at u;rw[mul_sub]at u;linarith[a4,a5,u,a1,(E:2*(k:Z)*(a:Z)/(m:Z)+2*(k:Z)*(a:Z)/(m:Z)=4*(k:Z)*(a:Z)/(m:Z))]
private lemma JT {m n k c d:Nat}:JM m n k c d⊆((JL m n k c).filter (λq=>d<q.1)).biUnion λq=>(Icc 1 (c/q.1)).image (λg=>(g*q.1,g*q.2)):=λp hp=>by
 have z6:=B hp;have z7:=B z6.1;have z8:=UN z7.1;have z0:=UP z8.1;have z1:=UP z8.2;set g:=WR p.1 p.2;have z2:0<g:=WK p.2 O;set a:=p.1/g;set b:=p.2/g;have z4:g*a=p.1:=Wl (WO p.1 p.2);have z5:g*b=p.2:=Wl (W2 p.1 p.2);have z3:1<=b:=(by by_contra l;have:=Wv (O:¬ 0<b);rw[this,Uq]at z5;omega);have e:b<a:=Wb (by rw[z5,z4];exact z7.2.1);have f:a<=c:=U (We _ _) z0.2;have i:b*m<a*(n+k):=Wb (a:=g) (by
  rw[show g*(b*m)=p.2*m by rw[<-z5];ring,show g*(a*(n+k))=p.1*(n+k) by rw[<-z4];ring];exact z7.2.2.1)
 have j:a*n<b*(m+k):=Wb (a:=g) (by
  rw[show g*(a*n)=p.1*n by rw[<-z4];ring,show g*(b*(m+k))=p.2*(m+k) by rw[<-z5];ring];exact z7.2.2.2)
 have h:(a,b)∈(JL m n k c).filter (λq=>d<q.1):=(by simp only[JL,JK,Y2,Y3,Y4];exact ⟨⟨⟨⟨⟨O,f⟩,⟨z3,O⟩⟩,e,i,j⟩,WI z2⟩,z6.2⟩);exact mem_biUnion.mpr ⟨(a,b),h,A7.mpr ⟨g,UQ ⟨O,(V9 O).mpr (by rw[z4];exact z0.2)⟩,Yd z4 z5⟩⟩
private lemma JU {m n k Jp Ap:Nat}(b:1<=m)(a:n<=m)(c:1<=Ap):((JM m n k Jp Ap).card:Z)<=4*(k:Z)*(Jp:Z)^2/(m:Z)+2*(Jp:Z)/(Ap:Z):=by
 set d:=(JL m n k Jp).filter (λq=>Ap<q.1);have e:(JM m n k Jp Ap).card<=∑q∈d,(Jp/q.1):=U (U (YS JT) card_biUnion_le) (YK λ_ _=>U card_image_le (by rw[Wz,Wt]))
 calc _<=∑q∈d,((Jp/q.1:Nat):Z):=by exact_mod_cast e
  _<=∑q∈d,((Jp:Z)*((q.1:Z))⁻¹):=YK λq f=>by
    rw[<-Um,Yl (by exact_mod_cast (by have:=(B f).2;omega:0<q.1))];exact_mod_cast (show (Jp/q.1)*q.1<=Jp by rw[Yt];exact V8 Jp q.1)
  _=(Jp:Z)*∑q∈d,((q.1:Z))⁻¹:=by rw[YP]
  _<=(Jp:Z)*(4*(k:Z)*(Jp:Z)/(m:Z)+2/(Ap:Z)):=Yg (JS b a c) (WA Jp)
  _=4*(k:Z)*(Jp:Z)^2/(m:Z)+2*(Jp:Z)/(Ap:Z):=E
private lemma JV (a b r:Nat):((Ioc a b).filter (λx=>x % 6=r)).card<=(b-a)/6+1:=by
 simpa[YR] using YU (t:=R ((b-a)/6+1)) (λx=>(x-(a+1))/6) (λx i=>by have:=UR (B i).1;have:=Wo (c:=6) (O:x-(a+1)<=b-a);exact UY (by dsimp only;omega)) (λj d k e f=>by dsimp only at f;have g:=B d;have:=UR g.1;have h:=B e;have:=UR h.1;omega)
private lemma JW (a b:Nat):((Ioc a b).filter (λx=>x % 6=1\/x % 6=5)).card<=2*((b-a)/6+1):=by
 have d:(Ioc a b).filter (λx=>x % 6=1\/x % 6=5)⊆(Ioc a b).filter (λx=>x % 6=1) ∪ (Ioc a b).filter (λx=>x % 6=5):=λx c=>by
  simp only[YJ,Y2]at c ⊢;rcases c.2 with h1|h5;exact Ye ⟨c.1,h1⟩;exact Yf ⟨c.1,h5⟩
 have:=YS d;have:=card_union_le ((Ioc a b).filter (λx=>x % 6=1)) ((Ioc a b).filter (λx=>x % 6=5));have:=JV a b 1;have:=JV a b 5;omega
private lemma JX {m n k a:Nat}(c:1<=m)(b:n<=m)(e:2<=k)(d:1<=a):∑p∈JM m n k (k/2) a,((k:Z)/(3*(p.1:Z))+3)<=(2/3:Z)*((k:Z)^3/(m:Z)+(k:Z)/(a:Z))*(1+log (k:Z))+3*((k:Z)^3/(m:Z)+(k:Z)/(a:Z)):=by
 set h:=k/2;set u:=(JL m n k h).filter (λq=>a<q.1);have l:(h:Z)<=(k:Z)/2:=(by rw[Yl V];exact_mod_cast (show h*2<=k by rw[Yt];exact V8 k 2));have:∑p∈JM m n k h a,(k:Z)/(3*(p.1:Z))<=(2/3:Z)*((k:Z)^3/(m:Z)+(k:Z)/(a:Z))*(1+log (k:Z)):=by
  have o:∑p∈JM m n k h a,((p.1:Z))⁻¹<=(∑q∈u,((q.1:Z))⁻¹)*(∑g∈Icc 1 k,((g:Z))⁻¹):=by
   rw[sum_mul];refine U (YT JT λ_ _ _=>G) (U (JO _ _ _ λ_=>G) (YK λq _=>?_))
   calc _<=∑g∈Icc 1 (h/q.1),(((g*q.1:Nat):Z))⁻¹:=sum_image_le_of_nonneg (f:=λx:Nat×Nat=>((x.1:Z))⁻¹) λ_ _=>G
    _=((q.1:Z))⁻¹*∑g∈Icc 1 (h/q.1),((g:Z))⁻¹:=by rw[YP];exact U1 λg _=>by push_cast;rw[mul_inv,Yt]
    _<=((q.1:Z))⁻¹*∑g∈Icc 1 k,((g:Z))⁻¹:=Yg (YT (λg v=>by
      have j:=UP v;exact UQ ⟨j.1,U j.2 (U (We _ _) O)⟩) λ_ _ _=>G) G
  have r:4*(k:Z)*(h:Z)/(m:Z)+2/(a:Z)<=2*(k:Z)^2/(m:Z)+2/(a:Z):=(by have i:4*(k:Z)*(h:Z)/(m:Z)<=4*(k:Z)*((k:Z)/2)/(m:Z):=(by gcongr);linarith[i,(E:4*(k:Z)*((k:Z)/2)/(m:Z)=2*(k:Z)^2/(m:Z))]);have s:=U o (Yo (U (JS c b d) r) (JP (O:1<=k)) (YL λ_ _=>G) G)
  calc _=((k:Z)/3)*∑p∈JM m n k h a,((p.1:Z))⁻¹:=by rw[YP];exact U1 λ_ _=>E
   _<=((k:Z)/3)*((2*(k:Z)^2/(m:Z)+2/(a:Z))*(1+log (k:Z))):=Yg s G
   _=(2/3:Z)*((k:Z)^3/(m:Z)+(k:Z)/(a:Z))*(1+log (k:Z)):=E
 have:∑ _p∈JM m n k h a,(3:Z)<=3*((k:Z)^3/(m:Z)+(k:Z)/(a:Z)):=(by rw[YO,YQ];have:(h:Z)^2<=((k:Z)/2)^2:=Yn (WA _) l 2;have i:4*(k:Z)*(h:Z)^2/(m:Z)<=4*(k:Z)*((k:Z)/2)^2/(m:Z):=(by gcongr);have t:2*(h:Z)/(a:Z)<=2*((k:Z)/2)/(a:Z):=(by gcongr);linarith[JU (m:=m) (n:=n) (k:=k) (Jp:=h) (Ap:=a) c b d,i,t,(E:4*(k:Z)*((k:Z)/2)^2/(m:Z)=(k:Z)^3/(m:Z)),(E:2*((k:Z)/2)/(a:Z)=(k:Z)/(a:Z))]);rw[YM];linarith
private def C (x y:Nat):Nat:=(x-y)+(y-x)
private lemma JY {x y:Nat}:C x y=0<->x=y:=by unfold C;omega
private lemma JZ (x y:Nat):(C x y:Z)=|(x:Z)-(y:Z)|:=by
 unfold C;by_cases h:y<=x
 ·rw[W1 h,Y8,WT h,Yy];have:=U4 h;linarith
 ·have a:x<=y:=O
  rw[W1 a,Uj,WT a,abs_of_neg]
  ·ring
  ·have:(x:Z)<(y:Z):=U5;linarith
private def VY (c d P H a b:Nat):Prop:=1<=b/\b<=a/\a<=H/\Coprime a b/\2*C (b*c) (a*d)<=P
private lemma J0 {m n k P H a b p u v:Nat}(c:VY (m+k/2) (n+k/2) P H a b)(g:2*H*(k+1)<=P)(f:n+k<=m)(h:P<p)(l:1<=u)(o:u<=k)(q:1<=v)(r:v<=k)(d:p∣m+u)(e:p∣n+v):a∣m+u/\b∣n+v/\2<=a/\b*(m+u)=a*(n+v):=by
 rcases c with ⟨hb1,hba,haH,hcop,hdist⟩;obtain ⟨j,t⟩:=d;obtain ⟨i,N⟩:=e;have Y:C (m+u) (m+k/2)<=(k+1)/2:=(by unfold C;omega);have a0:C (n+v) (n+k/2)<=(k+1)/2:=(by unfold C;omega);have:C (b*(m+u)) (a*(n+v))<=C (b*(m+k/2)) (a*(n+k/2))+b*((k+1)/2)+a*((k+1)/2):=(by have x:(C (b*(m+u)) (a*(n+v)):Z)<=(C (b*(m+k/2)) (a*(n+k/2)):Z)+(b:Z)*(C (m+u) (m+k/2):Z)+(a:Z)*(C (n+v) (n+k/2):Z):=(by simp only[JZ,WB,Nat.cast_add];set X:Z:=(b:Z)*((m:Z)+((k/2:Nat):Z))-(a:Z)*((n:Z)+((k/2:Nat):Z));set s:Z:=((m:Z)+(u:Z))-((m:Z)+((k/2:Nat):Z));set z:Z:=((n:Z)+(v:Z))-((n:Z)+((k/2:Nat):Z));have a2:(b:Z)*((m:Z)+(u:Z))-(a:Z)*((n:Z)+(v:Z))=X+(b:Z)*s-(a:Z)*z:=(by dsimp[X,s,z];ring);rw[a2];have a7:=abs_sub (X+(b:Z)*s) ((a:Z)*z);have a8:=abs_add_le X ((b:Z)*s);rw[abs_mul,Yy (a:=(a:Z)) (WA a)]at a7;rw[abs_mul,Yy (a:=(b:Z)) (WA b)]at a8;linarith);have y:(C (b*(m+u)) (a*(n+v)):Z)<=((C (b*(m+k/2)) (a*(n+k/2))+b*((k+1)/2)+a*((k+1)/2):Nat):Z):=(by push_cast;have:(C (m+u) (m+k/2):Z)<=(((k+1)/2:Nat):Z):=(by exact_mod_cast Y);have:(C (n+v) (n+k/2):Z)<=(((k+1)/2:Nat):Z):=(by exact_mod_cast a0);nlinarith);exact_mod_cast y);have a1:2*C (b*(m+u)) (a*(n+v))<=2*P:=by
  have x:2*(b*((k+1)/2)+a*((k+1)/2))<=2*H*(k+1):=by
   have ab:=V8 (k+1) 2;have a9:b+a<=2*H:=O
   calc _=(b+a)*(2*((k+1)/2)):=E
    _<=(2*H)*(k+1):=V3 a9 ab
    _=2*H*(k+1):=E
  omega
 have a3:C (b*(m+u)) (a*(n+v))=p*C (b*j) (a*i):=(by rw[t,N];have x:b*(p*j)=p*(b*j):=E;have y:a*(p*i)=p*(a*i):=E;rw[x,y];unfold C;rw[<-WJ,<-WJ,<-Ul]);have a4:C (b*j) (a*i)=0:=(by rw[a3]at a1;by_contra ae;have aa:1<=C (b*j) (a*i):=O;have:p<=p*C (b*j) (a*i):=WW p aa;omega);have w:b*j=a*i:=JY.mp a4;have Q:a∣j:=hcop.dvd_of_dvd_mul_left ⟨i,K⟩;have W:b∣i:=hcop.symm.dvd_of_dvd_mul_left ⟨j,K⟩;have ac:2<=a:=(by by_contra af;have ad:a=1:=O;have a5:b=1:=O;rw[ad,a5,Ud,Ud]at w;rw[w]at t;omega);have a6:b*(m+u)=a*(n+v):=by
  rw[t,N]
  calc b*(p*j)=p*(b*j):=E
   _=p*(a*i):=by rw[w]
   _=a*(p*i):=E
 exact ⟨dvd_trans Q ⟨p,by rw[t,Yt]⟩,dvd_trans W ⟨p,by rw[N,Yt]⟩,ac,a6⟩
private def VZ (m n k c d a b:Nat):Prop:=(∃P,P<=c/\VY (m+k/2) (n+k/2) P (P/(2*(k+1))) a b) ∨ (1<=b/\b<a/\a<=d/\Coprime a b/\b*m<a*(n+k)/\a*n<b*(m+k))
private lemma J1 {m n k a b:Nat}(d:b*m<a*(n+k))(e:a*n<b*(m+k))(c:b<=a):C (b*(m+k/2)) (a*(n+k/2))<2*a*k:=by have f:=We k 2;have:b*(k/2)<=a*(k/2):=I _ c;have:a*(k/2)<=a*k:=T a f;have g:=I k c;have:2*a*k=a*k+a*k:=E;unfold C;have:b*(m+k/2)<a*(n+k/2)+2*a*k:=(by have:b*(m+k/2)=b*m+b*(k/2):=E;have:a*(n+k/2)=a*n+a*(k/2):=E;have:a*(n+k)=a*n+a*k:=E;omega);have:a*(n+k/2)<b*(m+k/2)+2*a*k:=(by have:a*(n+k/2)=a*n+a*(k/2):=E;have:b*(m+k/2)=b*m+b*(k/2):=E;have:b*(m+k)=b*m+b*k:=E;omega);omega
private lemma Bi {m n k z0 z1 a1 b1 a2 b2:Nat}(z2:z0^2<2*(k+1)*(n+k/2))(z3:2*z1*z0<=n+k/2)(z4:4*z1^2*k<=n+k/2)(z5:VZ m n k z0 z1 a1 b1)(z6:VZ m n k z0 z1 a2 b2):a1=a2/\b1=b2:=by
 set c:=m+k/2;set b:=n+k/2;have Y:Coprime a1 b1:=by rcases z5 with ⟨_,_,h⟩|h;exact h.2.2.2.1;exact h.2.2.2.1
 have a0:Coprime a2 b2:=by rcases z6 with ⟨_,_,h⟩|h;exact h.2.2.2.1;exact h.2.2.2.1
 have l:1<=b1/\b1<=a1:=by rcases z5 with ⟨_,_,h⟩|h;exact ⟨h.1,h.2.1⟩;exact ⟨h.1,L h.2.1⟩
 have o:1<=b2/\b2<=a2:=by rcases z6 with ⟨_,_,h⟩|h;exact ⟨h.1,h.2.1⟩;exact ⟨h.1,L h.2.1⟩
 have y:a1*b2=a2*b1:=by
  by_contra af;have ag:(1:Z)<=|(a1:Z)*(b2:Z)-(a2:Z)*(b1:Z)|:=(by have ab:1<=C (a1*b2) (a2*b1):=(by by_contra al;exact af (JY.mp O));rw[<-WB,<-WB,<-JZ];exact_mod_cast ab);have ac:((a1:Z)*(b2:Z)-(a2:Z)*(b1:Z))*(b:Z)=(b2:Z)*((a1:Z)*(b:Z)-(b1:Z)*(c:Z)) -(b1:Z)*((a2:Z)*(b:Z)-(b2:Z)*(c:Z)):=E;have X:(b:Z)<=(b2:Z)*(C (b1*c) (a1*b):Z)+(b1:Z)*(C (b2*c) (a2*b):Z):=by
   have N:(b:Z)<=|((a1:Z)*(b2:Z)-(a2:Z)*(b1:Z))*(b:Z)|:=(by rw[abs_mul,Yy (a:=(b:Z)) (WA b)];nlinarith);rw[ac]at N;have P:=abs_sub ((b2:Z)*((a1:Z)*(b:Z)-(b1:Z)*(c:Z))) ((b1:Z)*((a2:Z)*(b:Z)-(b2:Z)*(c:Z)))
   have Q:|(b2:Z)*((a1:Z)*(b:Z)-(b1:Z)*(c:Z))| =(b2:Z)*|(b1:Z)*(c:Z)-(a1:Z)*(b:Z)|:=(by rw[abs_mul,Yy (a:=(b2:Z)) (WA b2),abs_sub_comm]);have W:|(b1:Z)*((a2:Z)*(b:Z)-(b2:Z)*(c:Z))| =(b1:Z)*|(b2:Z)*(c:Z)-(a2:Z)*(b:Z)|:=(by rw[abs_mul,Yy (a:=(b1:Z)) (WA b1),abs_sub_comm]);rw[Q,W]at P;rw[JZ,JZ,WB,WB,WB,WB];linarith
  have u:b<=b2*C (b1*c) (a1*b)+b1*C (b2*c) (a2*b):=(by exact_mod_cast X);have z:∀ {j e f g d:Nat},1<=e->e<=j->1<=g->g<=f ->b<=g*C (e*c) (j*b)+e*C (g*c) (f*b) ->d<=z0->VY c b d (d/(2*(k+1))) j e ->(1<=g/\g<f/\f<=z1/\Coprime f g/\g*m<f*(n+k)/\f*n<g*(m+k)) ->False:=by
   intro j e f g d aj a8 ak a9 aa t p i;have w:2*(k+1)*j<=d:=U (T _ p.2.2.1) (V8 d _);have v:2*k*e<d:=(by have N:2*(k+1)*e<=d:=U (T _ a8) w;have P:2*k*e+2*e=2*(k+1)*e:=E;omega);have q:C (g*c) (f*b)<2*f*k:=J1 i.2.2.2.2.1 i.2.2.2.2.2 (L i.2.1);have r:2*(g*C (e*c) (j*b))<=f*d:=(by rw[(E:2*(g*C (e*c) (j*b))=g*(2*C (e*c) (j*b)))];exact V3 a9 p.2.2.2.2);have s:e*C (g*c) (f*b)<f*d:=Yq (Wa q O) (by rw[(E:e*(2*f*k)=f*(2*k*e))];exact T f (L v))
   have ah:=V3 i.2.2.1 t;have ai:2*b<4*(z1*z0):=(by have:=T 2 aa;linarith);have:4*(z1*z0)<=2*b:=(by have:2*(2*z1*z0)=4*(z1*z0):=E;linarith);omega
  rcases z5 with ⟨d,t,p⟩|z7 <;> rcases z6 with ⟨P2,z9,z8⟩|i
  ·have w:2*(k+1)*a1<=d:=U (T _ p.2.2.1) (V8 d _)
   have ad:2*(k+1)*a2<=P2:=U (T _ z8.2.2.1) (V8 P2 _);have v:2*(k+1)*b1<=d:=U (T _ l.2) w;have a4:2*(k+1)*b2<=P2:=U (T _ o.2) ad;have r:2*(2*(k+1)*(b2*C (b1*c) (a1*b)))<=P2*d:=by
    calc _=(2*(k+1)*b2)*(2*C (b1*c) (a1*b)):=E
     _<=P2*d:=V3 a4 p.2.2.2.2
   have s:2*(2*(k+1)*(b1*C (b2*c) (a2*b)))<=d*P2:=by
    calc _=(2*(k+1)*b1)*(2*C (b2*c) (a2*b)):=E
     _<=d*P2:=V3 v z8.2.2.2.2
   have a5:d*P2<=z0^2:=(by rw[sq];exact V3 t z9);have a6:2*(2*(k+1)*b)<=2*(d*P2):=by
    calc 2*(2*(k+1)*b)<=2*(2*(k+1)*(b2*C (b1*c) (a1*b)+b1*C (b2*c) (a2*b))):=T _ (T _ u)
     _=2*(2*(k+1)*(b2*C (b1*c) (a1*b)))+2*(2*(k+1)*(b1*C (b2*c) (a2*b))):=E
     _<=P2*d+d*P2:=Nat.add_le_add r s
     _=2*(d*P2):=E
   have:2*(k+1)*b<=z0^2:=U (Wj a6 D) a5;exact absurd z2 (Ww.mpr this)
  ·exact z l.1 l.2 o.1 o.2 u t p i
  ·exact z o.1 o.2 l.1 l.2 K z9 z8 z7
  ·have x:C (b1*c) (a1*b)<2*a1*k:=J1 z7.2.2.2.2.1 z7.2.2.2.2.2 (L z7.2.1)
   have q:C (b2*c) (a2*b)<2*a2*k:=J1 i.2.2.2.2.1 i.2.2.2.2.2 (L i.2.1);have r:b2*C (b1*c) (a1*b)<2*(a1*a2)*k:=by
    calc _<b2*(2*a1*k):=Wa x O
     _<=a2*(2*a1*k):=I _ o.2
     _=2*(a1*a2)*k:=E
   have s:b1*C (b2*c) (a2*b)<2*(a1*a2)*k:=by
    calc _<b1*(2*a2*k):=Wa q O
     _<=a1*(2*a2*k):=I _ l.2
     _=2*(a1*a2)*k:=E
   have a7:a1*a2<=z1^2:=(by rw[sq];exact V3 z7.2.2.1 i.2.2.1);have ae:b<4*z1^2*k:=by
    calc b<=b2*C (b1*c) (a1*b)+b1*C (b2*c) (a2*b):=u
     _<2*(a1*a2)*k+2*(a1*a2)*k:=Nat.add_lt_add r s
     _=4*(a1*a2)*k:=E
     _<=4*z1^2*k:=I k (T 4 a7)
   exact absurd ae (Ww.mpr z4)
 have H:a1=a2:=(by have x:a1∣a2:=Y.dvd_of_dvd_mul_right ⟨b2,K⟩;have q:a2∣a1:=a0.dvd_of_dvd_mul_right ⟨b1,K⟩;exact Nat.dvd_antisymm x q);have a3:b1=b2:=(by rw[H]at y;exact WP O y.symm);exact ⟨H,a3⟩
private noncomputable def A (x:Z):ℂ:=Complex.exp ((2*π*x:Z)*U0)
private lemma J3:A 0=1:=by unfold A;simp
private lemma J4 (x:Z):‖A x‖=1:=by unfold A;exact Complex.norm_exp_ofReal_mul_I (2*π*x)
private lemma J5 (x y:Z):A (x+y)=A x*A y:=by unfold A;rw[<-Complex.exp_add];congr 1;push_cast;ring
private lemma J6 (x:Z):A (-x)=(UZ) (A x):=by unfold A;rw[<-Complex.exp_conj];congr 1;simp only[map_mul,Complex.conj_ofReal,Complex.conj_I];push_cast;ring
private lemma J7 (x y:Z):A (x-y)=A x*(UZ) (A y):=by rw[sub_eq_add_neg,J5,J6]
private lemma J8 (j:ℤ):A (j:Z)=1:=by unfold A;have h:((2*π*(j:Z):Z):ℂ)*U0=(j:ℂ)*(2*π*U0):=(by push_cast;ring);rw[h];exact Complex.exp_int_mul_two_pi_mul_I j
private lemma J9 (x:Z) (j:ℤ):A (x+(j:Z))=A x:=by rw[J5,J8,Uc]
private lemma Qa (x:Z):(A x).re=cos (2*π*x):=by unfold A;exact Complex.exp_ofReal_mul_I_re (2*π*x)
private lemma Qb (z:ℂ):‖z‖^2=(z*(UZ) z).re:=by rw[Complex.mul_conj,XF,XL]
private noncomputable def Qc (H:Nat) (x:Z):Z:=‖∑r∈R H,A ((r:Z)*x)‖^2/(H:Z)
private lemma Qd (H:Nat) (x:Z):0<=Qc H x:=by unfold Qc;positivity
private lemma Qe (H:Nat)(h:ℤ)(a:-(H:ℤ)<h)(b:h<(H:ℤ)):(((R H×ˢR H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h)).card:Z)=(H:Z)-(|h|:Z):=by
 by_cases r:0<=h
 ·set d:Nat:=h.toNat
  have e:(d:ℤ)=h:=X1 r;have f:d<H:=O;have g:((R H×ˢR H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h)).card=(R (H-d)).card:=by
   refine card_bij (λp _=>p.2) ?_ ?_ ?_
   ·intro p q;have j:=B q;have c:=UN j.1;have k:=UX c.1;have l:=UX c.2;exact UY O
   ·intro w m x n o;have u:=(B m).2;have v:=(B n).2;exact Yd O o
   ·intro s l;have y:=UX l;refine ⟨(s+d,s),UM ⟨UO ⟨UY O,UY O⟩,?_⟩,rfl⟩;omega
  rw[g,YR,WT (L f)];have i:(|h|:Z)=(d:Z):=(by rw[Yy (show (0:Z)<=(h:Z) by exact_mod_cast r)];exact_mod_cast e.symm);rw[i]
 ·set d:Nat:=(-h).toNat
  have e:(d:ℤ)=-h:=X1 O;have f:d<H:=O;have g:((R H×ˢR H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h)).card=(R (H-d)).card:=by
   refine card_bij (λp _=>p.1) ?_ ?_ ?_
   ·intro p q;have j:=B q;have c:=UN j.1;have k:=UX c.1;have l:=UX c.2;exact UY O
   ·intro w m x n o;have u:=(B m).2;have v:=(B n).2;exact Yd o O
   ·intro t k;have z:=UX k;refine ⟨(t,t+d),UM ⟨UO ⟨UY O,UY O⟩,?_⟩,rfl⟩;omega
  rw[g,YR,WT (L f)];have i:(|h|:Z)=(d:Z):=(by rw[abs_of_neg (show (h:Z)<0 by exact_mod_cast (O:h<0))];exact_mod_cast e.symm);rw[i]
private lemma Qf {H:Nat}(a:1<=H)(x:Z):((Qc H x:Z):ℂ)=∑h∈Ioo (-(H:ℤ)) (H:ℤ),(((1-(|h|:Z)/(H:Z)):Z):ℂ)*A ((h:Z)*x):=by
 have i:(0:Z)<(H:Z):=U2;have n:=Yx i;unfold Qc;rw[Complex.ofReal_div,<-XL,<-Complex.mul_conj,map_sum,sum_mul_sum,<-X8];have k:∑p∈R H×ˢR H,A ((p.1:Z)*x)*(UZ) (A ((p.2:Z)*x))=∑p∈R H×ˢR H,A (((((p.1:ℤ)-(p.2:ℤ):ℤ):Z))*x):=(by refine U1 λp _=>?_;rw[<-J7];congr 1;push_cast;ring);rw[k];have l:=YV (s:=R H×ˢR H) (t:=Ioo (-(H:ℤ)) (H:ℤ)) (g:=λp:Nat×Nat=>(p.1:ℤ)-(p.2:ℤ)) (f:=λp:Nat×Nat=>A (((((p.1:ℤ)-(p.2:ℤ):ℤ):Z))*x))
  (λp b=>by
   have c:=UN b;have e:=UX c.1;have o:=UX c.2;exact UW ⟨O,O⟩)
 rw[<-l,Um,Yt,<-Complex.ofReal_inv,YP];refine U1 λh m=>?_;have d:=UV m;have j:∑p∈(R H×ˢR H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h),A (((((p.1:ℤ)-(p.2:ℤ):ℤ):Z))*x)=((((R H×ˢR H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h)).card:Z):ℂ)*A ((h:Z)*x):=by
  have e:∑p∈(R H×ˢR H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h),A (((((p.1:ℤ)-(p.2:ℤ):ℤ):Z))*x)=∑ _p∈(R H×ˢR H).filter (λp=>(p.1:ℤ)-(p.2:ℤ)=h),A ((h:Z)*x):=U1 λp b=>by rw[(B b).2]
  rw[e,YO,YQ,Complex.ofReal_natCast]
 rw[j,Qe H h d.1 d.2,<-Yu,<-XK];congr 2;field_simp
private lemma Qg (a:Ba Nat)(b:∀t∈a,1<=t):∑t∈a,((t:Z))⁻¹<=∑j∈Icc 1 a.card,((j:Z))⁻¹:=by
 let e:=a.orderEmbOfFin rfl;have c:∀i:Fin a.card,i.1+1<=e i:=by
  intro ⟨i,hi⟩
  induction i with
  | zero=>
   exact b (e ⟨0,hi⟩) (Ya a rfl ⟨0,hi⟩)
  | succ i ih=>
   have:e ⟨i,O⟩<e ⟨i+1,hi⟩:=e.strictMono (show (⟨i,O⟩:Fin a.card)<⟨i+1,hi⟩ by simp);have:i+1<=e ⟨i,O⟩:=ih O;change (i+1)+1<=e ⟨i+1,hi⟩;omega
 have f:∑t∈a,((t:Z))⁻¹=∑i:Fin a.card,((e i:Z))⁻¹:=by
  symm;refine YW (λi _=>e i) (λi _=>Ya a rfl i) (λn _ o _ h=>e.injective h) ?_ (λ_ _=>rfl)
  intro t l;have g:=Finset.range_orderEmbOfFin a rfl;have d:t∈Set.range e:=(by rw[g];exact l);obtain ⟨i,rfl⟩:=d;exact ⟨i,mem_univ i,rfl⟩
 have k:∑j∈Icc 1 a.card,((j:Z))⁻¹=∑i:Fin a.card,(((i.1+1:Nat):Z))⁻¹:=by
  symm;refine YW (λi _=>i.1+1) (λi _=>UQ ⟨O,O⟩) (λn _ o _ h=>Fin.ext O) ?_ (λ_ _=>rfl)
  intro j m;have p:=UP m;exact ⟨⟨j-1,O⟩,mem_univ _,by change (j-1)+1=j;omega⟩
 rw[f,k];refine YK λi _=>?_;exact inv_anti₀ G (by exact_mod_cast c i)
private lemma Qh {t:Z}(a:0<=t)(b:t<=1/2):2*t<=sin (π*t):=by have:0< π:=Xn;have h:=Real.mul_le_sin (x:=π*t) G U7;have c:2/π*(π*t)=2*t:=U8;rwa[c]at h
private lemma Qi {t:Z} (a:0<t) (b:t<1):0<sin (π*t):=Xy (Uw Xn a) (by nlinarith [Xn])
private lemma Qj {a:Z}(b:0<a)(d:a<1):(A a-1)⁻¹=-(1/2:ℂ)-(U0/2)*(((cos (π*a)/sin (π*a)):Z):ℂ):=by
 set s:=sin (π*a);set c:=cos (π*a);have g:0<s:=Qi b d;have l:s≠0:=Yx g;have i:(A a-1)*(-(1/2:ℂ)-(U0/2)*((c/s:Z):ℂ))=1:=by
  have k:A a=(cos (2*π*a):ℂ)+(sin (2*π*a):ℂ)*U0:=(by unfold A;exact Complex.exp_ofReal_mul_I (2*π*a));have e:cos (2*π*a)=c^2-s^2:=(by rw[(E:2*π*a=2*(π*a)),Real.cos_two_mul']);have f:sin (2*π*a)=2*s*c:=(by rw[(E:2*π*a=2*(π*a)),Xz]);have h:s^2+c^2=1:=Xv (π*a);rw[k];apply Complex.ext
  ·simp only[XI,XM,Complex.add_re,XF,XO,Complex.I_re,Complex.I_im,XG,XJ,XN,Complex.add_im,XP,XS,XT,XU,XV];rw[e,f];field_simp;nlinarith
  ·simp only[XJ,XM,Complex.add_re,XF,XO,Complex.I_re,Complex.I_im,XG,XI,XN,Complex.add_im,XP,XS,XT,XU,XV];rw[e,f];have:(c^2-s^2+(2*s*c*0-0*1)-1)*(-(0/2)-(0/2*0+1/2*(c/s)))+(0+(2*s*c*1+0*0)-0)*(-(1/2)-(0/2*(c/s)-1/2*0))=((c^2-s^2-1)*(-c)-2*s^2*c)/(2*s):=U9;rw[this,div_eq_zero_iff];left;have j:(c^2-s^2-1)*(-c)-2*s^2*c=-c*(s^2+c^2-1):=E;rw[j,h];ring
 exact inv_eq_of_mul_eq_one_right i
private lemma Qk {a:Z}(b:0<a)(d:a<1):‖(A a-1)⁻¹‖=(2*sin (π*a))⁻¹:=by set s:=sin (π*a);set c:=cos (π*a);have e:0<s:=Qi b d;have:s≠0:=Yx e;have:‖(A a-1)⁻¹‖^2=((2*s)⁻¹)^2:=(by rw[Qj b d,<-XL,Complex.normSq_apply];simp only[XM,XU,XS,XO,XI,Complex.I_re,XF,Complex.I_im,XG,XN,XV,XT,XP,XJ];change (-(1/2)-(0/2*(c/s)-1/2*0))*(-(1/2)-(0/2*(c/s)-1/2*0))+(-(0/2)-(0/2*0+1/2*(c/s)))*(-(0/2)-(0/2*0+1/2*(c/s)))=((2*s)⁻¹)^2;have:s^2+c^2=1:=Xv (π*a);field_simp;nlinarith);have:0<=‖(A a-1)⁻¹‖:=Ux _;have:0<=(2*s)⁻¹:=G;nlinarith
private lemma Ql {a b:Z}(d:0<a)(c:a<=b)(e:b<1):cos (π*b)/sin (π*b)<=cos (π*a)/sin (π*a):=by
 have f:=Qi d (Yp c e);have g:=Qi (Yq d c) e;rw[Ym g f];have:cos (π*a)*sin (π*b) -cos (π*b)*sin (π*a)=sin (π*(b-a)):=(by rw[(E:π*(b-a)=π*b-π*a),Real.sin_sub];ring);have:0<=sin (π*(b-a)):=XB (Ub (L Xn) K) (by nlinarith [Xn])
 linarith
private lemma Qm (a u:Nat->ℂ):∀M:Nat,1<=M->∑n∈R M,(a (n+1)-a n)*u n=a M*u (M-1)-a 0*u 0+∑n∈R (M-1),a (n+1)*(u n-u (n+1)):=by
 intro M
 induction M with
 | zero=>intro h;omega
 | succ M ih=>
  intro _;by_cases f:M=0
  ·subst f;simp;ring
  ·have e:1<=M:=O;rw[YH,ih e];have c:M+1-1=M:=O;rw[c];have b:R M=insert (M-1) (R (M-1)):=(by ext x;simp only[mem_range,Y7];omega);rw[b,Uo (by simp)];have d:M-1+1=M:=O;rw[d];ring
private lemma Qn (H:Nat):∑r∈R H,(r:Z)=(H:Z)*((H:Z)-1)/2:=by
 induction H with|zero=>simp|succ H ih=>rw[YH,ih];push_cast;ring
private lemma Qo (H:Nat):∑r∈R H,(r:Z)^2=(H:Z)*((H:Z)-1)*(2*(H:Z)-1)/6:=by
 induction H with|zero=>simp|succ H ih=>rw[YH,ih];push_cast;ring
private lemma Qp (H:Nat):∑r∈R H,((r:Z)-((H:Z)-1)/2)^2=(H:Z)*((H:Z)^2-1)/12:=by set c:Z:=((H:Z)-1)/2;rw[U1 λ(r:Nat) _=>(E:((r:Z)-c)^2=(r:Z)^2-2*c*(r:Z)+c^2),YM,YN,<-YP,YO,YR,YQ,Qo,Qn];dsimp[c];ring
private lemma Qq {H:Nat}(b:1<=H){x:Z}{j:ℤ}(a:|x-(j:Z)|<=1/(4*(H:Z))):(4/5:Z)*(H:Z)<=Qc H x:=by
 have d:(0:Z)<(H:Z):=U2;set y:Z:=x-(j:Z);set c:Z:=((H:Z)-1)/2;have e:‖∑r∈R H,A ((r:Z)*x)‖=‖∑r∈R H,A (((r:Z)-c)*y)‖:=(by have h:∑r∈R H,A (((r:Z)-c)*y)=A (-c*y)*∑r∈R H,A ((r:Z)*x):=(by rw[YP];refine U1 λr _=>?_;have l:A ((r:Z)*x)=A ((r:Z)*y):=(by rw[show (r:Z)*x=(r:Z)*y+(((r:ℤ)*j:ℤ):Z) by dsimp[y];push_cast;ring,J9]);rw[l,<-J5];congr 1;ring);rw[h,YB,J4,Ud]);have i:(896/1000:Z)*(H:Z)<=(∑r∈R H,A (((r:Z)-c)*y)).re:=by
  rw[XH];have f:∑r∈R H,(1-(2*π*(((r:Z)-c)*y))^2/2)<=∑r∈R H,(A (((r:Z)-c)*y)).re:=YK λr _=>by rw[Qa];exact Real.one_sub_sq_div_two_le_cos
  have k:∑r∈R H,(1-(2*π*(((r:Z)-c)*y))^2/2)=(H:Z)-2*π^2*y^2*((H:Z)*((H:Z)^2-1)/12):=(by rw[U1 λ(r:Nat) _=>(E:1-(2*π*(((r:Z)-c)*y))^2/2=1-(2*π^2*y^2)*((r:Z)-c)^2),YN,YO,YR,YQ,Uc,<-YP,Qp]);have o:y^2<=1/(16*(H:Z)^2):=(by rw[<-sq_abs];exact U (Yn (abs_nonneg y) a 2) (UL U9));have m:π^2<=(315/100:Z)^2:=Yn (L Xn) (L (by linarith[Real.pi_lt_d2])) 2;have n:2*π^2*y^2*((H:Z)*((H:Z)^2-1)/12)<=((315/100:Z)^2/96)*(H:Z):=by
   have q:=Yo (Yg m (V:(0:Z)<=2)) o (UF y) G;have p:0<=(H:Z)*((H:Z)^2-1)/12:=(by nlinarith only[U3 b]);exact U (Yo q (U7:(H:Z)*((H:Z)^2-1)/12<=(H:Z)^3/12) p G) (UL U9)
  nlinarith only[f,k,n,(V:(896/1000:Z)<=1-(315/100:Z)^2/96),d]
 unfold Qc;rw[Yl d];have g:(896/1000:Z)*(H:Z)<=‖∑r∈R H,A ((r:Z)*x)‖:=(by rw[e];exact U i (Complex.re_le_norm _));nlinarith only[Yn G g 2,d]
private lemma Qr {a:Z} (b:0<=a) (c:a<=π/2):a*cos a<=sin a:=by
 let f:Z->Z:=λx=>sin x-x*cos x;have e:∀x,HasDerivAt f (x*sin x) x:=λx=>((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x))).congr_deriv E;have h:MonotoneOn f (Set.Icc 0 (π/2)):=monotoneOn_of_deriv_nonneg (convex_Icc 0 (π/2)) (Differentiable.continuous λx=>(e x).differentiableAt).continuousOn (λx _=>(e x).differentiableAt.differentiableWithinAt) (λx d=>by rw[interior_Icc]at d;rw[(e x).deriv];exact Ub (L d.1) (XB (L d.1) (by linarith[d.2,Xn])))
 have g:=h ⟨Uk,by linarith[Xn]⟩ ⟨b,c⟩ b;dsimp[f]at g;simp only[Real.sin_zero,Un,sub_zero]at g;linarith
private lemma Qs {d:Z}(b:0<d)(a:d<=1/2):(2*sin (π*d))⁻¹+(1/2:Z)*(cos (π*d)/sin (π*d))<=1/(π*d):=by set c:=π*d/2;have e:0<c:=(by dsimp[c];positivity);have:c<=π/4:=(by dsimp[c];nlinarith only[a,Xn]);have:0<sin c:=Xy e (by linarith[Xn]);have:0<cos c:=XD ⟨by linarith[Xn],by linarith[Xn]⟩;rw[show π*d=2*c by dsimp[c];ring,Xz,Real.cos_two_mul,(U9:(2*(2*sin c*cos c))⁻¹+(1/2:Z)*((2*cos c^2-1)/(2*sin c*cos c))=cos c/(2*sin c)),Ym G G];linarith[Qr (L e) (by linarith[Xn])]
private lemma Qt {d:Z}(b:0<d)(a:d<=1/2):(2*sin (π*d))⁻¹-(1/2:Z)*(cos (π*d)/sin (π*d))<=1/2:=by set c:=π*d/2;have e:0<c:=(by dsimp[c];positivity);have f:c<=π/4:=(by dsimp[c];nlinarith only[a,Xn]);have:0<sin c:=Xy e (by linarith[Xn]);have:0<cos c:=XD ⟨by linarith[Xn],by linarith[Xn]⟩;have g:cos (2*c)=1-2*sin c^2:=(by rw[Real.cos_two_mul'];linarith[Xv c]);rw[show π*d=2*c by dsimp[c];ring,Xz,g,(U9:(2*(2*sin c*cos c))⁻¹-(1/2:Z)*((1-2*sin c^2)/(2*sin c*cos c))=sin c/(2*cos c)),Ym G V];have i:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith[Xn]) (by linarith[Xn]) f;have j:=Real.cos_le_cos_of_nonneg_of_le_pi (L e) (by linarith[Xn]) f;rw[Real.sin_pi_div_four]at i;rw[Real.cos_pi_div_four]at j;linarith
private lemma Qu {N:Nat}{g:Nat->Z}{a:Z}(e:0<a)(_hlam1:a<=1/2)(b:∀n,n+1<N-1->g (n+2)-g (n+1)<=g (n+1)-g n)(c:∀n,n<N-1->a<=g (n+1)-g n)(d:∀n,n<N-1->g (n+1)-g n<=1-a):‖∑n∈R N,A (g n)‖<=if N<=1 then 1 else 1+(2*sin (π*(g (N-1)-g (N-2))))⁻¹+(2*sin (π*(g 1-g 0)))⁻¹+(1/2:Z)*(cos (π*(g (N-1)-g (N-2)))/sin (π*(g (N-1)-g (N-2)))-cos (π*(g 1-g 0))/sin (π*(g 1-g 0))):=by
 by_cases q:N<=1
 ·rw[if_pos q];exact U (YA _ _) (by rw[U1 λn _=>J4 _];simp;exact_mod_cast q)
 ·rw[if_neg q]
  set f:=N-1;have y:1<=f:=O;set i:Nat->ℂ:=λn=>A (g n);set m:Nat->Z:=λn=>g (n+1)-g n;set u:Nat->ℂ:=λn=>(A (m n)-1)⁻¹;set l:Nat->Z:=λn=>cos (π*m n)/sin (π*m n);have j:∀n<f,0< m n/\m n<1:=λn k=>by have:=c n k;have:=d n k;constructor <;> linarith
  have z:∀n<f,A (m n)-1≠0:=λn k o=>by
   have v:=Qk (j n k).1 (j n k).2;rw[o,inv_zero,norm_zero]at v;have:=Qi (j n k).1 (j n k).2;have:(0:Z)<(2*sin (π*m n))⁻¹:=G;linarith
  have t:∀n<f,i n=(i (n+1)-i n)*u n:=λn k=>by
   have H:i (n+1)=i n*A (m n):=(by dsimp[i];rw[<-J5];congr 1;dsimp[m];ring);dsimp[u];rw[H,(E:i n*A (m n)-i n=i n*(A (m n)-1)),Yu,mul_inv_cancel₀ (z n k),Uc]
  have r:∑n∈R N,i n=i f+∑n∈R f,(i (n+1)-i n)*u n:=(by rw[(O:N=f+1),YH,add_comm];congr 1;exact U1 λn k=>t n (UX k));change ‖∑n∈R N,i n‖<=_;rw[r,Qm i u f y];have s:∑n∈R (f-1),‖i (n+1)*(u n-u (n+1))‖=(1/2:Z)*(l (f-1)-l 0):=by
   have w:∑n∈R (f-1),‖i (n+1)*(u n-u (n+1))‖=∑n∈R (f-1),((1/2:Z)*l (n+1)-(1/2:Z)*l n):=U1 λn k=>by
     have W:=UX k;rw[YB,show ‖i (n+1)‖=1 from J4 _,Ud];dsimp[u];rw[Qj (j n O).1 (j n O).2,Qj (j (n+1) O).1 (j (n+1) O).2,show (-(1/2:ℂ)-(U0/2)*(l n:ℂ))-(-(1/2:ℂ)-(U0/2)*(l (n+1):ℂ))=U0*(((1/2:Z)*(l (n+1)-l n):Z):ℂ) by push_cast;ring,YB,Complex.norm_I,Ud,Complex.norm_real,Real.norm_eq_abs,Yy (by have:=Ql (j (n+1) O).1 (b n O) (j n O).2;linarith)];ring
   rw[w,sum_range_sub (λn=>(1/2:Z)*l n) (f-1)];ring
  have x:‖i f+(i f*u (f-1)-i 0*u 0+∑n∈R (f-1),i (n+1)*(u n-u (n+1)))‖ <=1+‖u (f-1)‖+‖u 0‖+(1/2:Z)*(l (f-1)-l 0):=(by have o:=Ur (i f) (i f*u (f-1)-i 0*u 0+∑n∈R (f-1),i (n+1)*(u n-u (n+1)));have X:=Ur (i f*u (f-1)-i 0*u 0) (∑n∈R (f-1),i (n+1)*(u n-u (n+1)));have P:=norm_sub_le (i f*u (f-1)) (i 0*u 0);have Q:=YA (R (f-1)) (λn=>i (n+1)*(u n-u (n+1)));have p:∀n,‖i n‖=1:=λn=>J4 _;rw[p]at o;rw[YB,p,Ud,YB,p,Ud]at P;rw[s]at Q;linarith);refine U x (UL ?_);dsimp[u,l];rw[Qk (j (f-1) O).1 (j (f-1) O).2,Qk (j 0 O).1 (j 0 O).2];dsimp[m];rw[(O:f-1+1=f),(O:f-1=N-2)]
private lemma Qv {N:Nat}{g:Nat->Z}{lam:Z}(c:0<lam)(e:lam<=1/2)(f:∀n,n+1<N-1->g (n+2)-g (n+1)<=g (n+1)-g n)(a:∀n,n<N-1->lam<=g (n+1)-g n)(b:∀n,n<N-1->g (n+1)-g n<=1/2):‖∑n∈R N,A (g n)‖<=1/(π*lam)+3/2:=by
 have h:=Qu c e f a (λn m=>by have:=b n m;linarith);by_cases k:N<=1
 ·rw[if_pos k]at h;linarith[h,(G:0<=1/(π*lam))]
 ·rw[if_neg k]at h;have p:=a 0 O;have l:=b 0 O;have i:=a (N-2) O;have j:=b (N-2) O;rw[(O:N-2+1=N-1)]at i j;have q:=Qs (d:=g (N-1)-g (N-2)) K j;have r:=Qt (d:=g 1-g 0) K l;have o:=Yi (V:(0:Z)<=1) (Uw Xn c) (Yg i (L Xn));linarith
private lemma Qw {N:Nat}{g:Nat->Z}{a:Z}(b:0<a)(f:a<=1/2)(h:∀n,n+1<N-1->g (n+2)-g (n+1)<=g (n+1)-g n)(c:∀n,n<N-1->a<=g (n+1)-g n)(e:∀n,n<N-1->g (n+1)-g n<=1-a):‖∑n∈R N,A (g n)‖<=1/a+1:=by
 have k:=Qu b f h c e;by_cases p:N<=1
 ·simp only[p,↓reduceIte]at k;have:0<=1/a:=G;linarith
 ·simp only[p,↓reduceIte]at k
  have r:=c 0 O;have l:=e 0 O;have i:=c (N-2) O;have m:=e (N-2) O;have t:N-2+1=N-1:=O;rw[t]at i m;have j:∀d:Z,a<=d->d<=1-a->(2*sin (π*d))⁻¹<=1/(4*a):=by
   intro d y z;have:2*a<=sin (π*d):=by
    by_cases s:d<=1/2
    ·exact U K (Qh K s)
    ·have o:sin (π*d)=sin (π*(1-d)):=(by rw[(E:π*(1-d)=π-π*d),Real.sin_pi_sub]);rw[o];exact U K (Qh K K)
   have:0<sin (π*d):=K;rw[one_div,inv_le_inv₀ G G];linarith
  have w:=j (g (N-1)-g (N-2)) i m;have x:=j (g 1-g 0) r l;have q:cos (π*a)/sin (π*a)<=1/(2*a):=(by have u:0<sin (π*a):=Qi b K;have v:=Qh (L b) f;have:cos (π*a)<=1:=Real.cos_le_one _;rw[Ym u G];nlinarith);have:cos (π*(g (N-1)-g (N-2)))/sin (π*(g (N-1)-g (N-2)))<=1/(2*a):=U (Ql b i K) q;have:-(1/(2*a))<=cos (π*(g 1-g 0))/sin (π*(g 1-g 0)):=(by have H:=Ql (K:0<g 1-g 0) l (K:1-a<1);have o:cos (π*(1-a))/sin (π*(1-a))= -(cos (π*a)/sin (π*a)):=(by rw[(E:π*(1-a)=π-π*a),Real.cos_pi_sub,Real.sin_pi_sub,neg_div]);linarith);have:1+1/(4*a)+1/(4*a)+(1/2:Z)*(1/(2*a) - -(1/(2*a)))=1/a+1:=U9;linarith
private lemma Qx {d:Ba Nat}(e:d.Nonempty)(f:∀a∈d,∀b∈d,∀c,a<=c->c<=b->c∈d):d=(R (d.max' e-d.min' e+1)).image (λi=>d.min' e+i):=by
 have:d.min' e<=d.max' e:=d.min'_le _ (d.max'_mem e);ext x;simp only[A7,mem_range];constructor
 ·intro g;have h:=d.min'_le x g;have j:=d.le_max' x g;exact ⟨x-d.min' e,O,O⟩
 ·rintro ⟨i,hi,rfl⟩
  exact f (d.min' e) (d.min'_mem e) (d.max' e) (d.max'_mem e) (d.min' e+i) O O
private lemma Qy {Mn:Nat}{g:Nat->Z}{e:Z}{s:ℤ}{d:Ba Nat}(k:0<e)(l:e<=1/2)(o:∀n∈d,n< Mn)(f:∀a∈d,∀b∈d,∀c,a<=c->c<=b->c∈d)(m:∀n,n+1< Mn->(g (n+2)-g (n+1))<=(g (n+1)-g n))(p:∀n∈d,e<=(g (n+1)-g n)-(s:Z))(q:∀n∈d,(g (n+1)-g n)-(s:Z)<=1-e):‖∑n∈d,A (g n)‖<=1/e+1:=by
 by_cases r:d.Nonempty
 ·rw[Qx r f]
  set a:=d.min' r;set v:=d.max' r-a+1;rw[Y0 (λH _ N _ h=>O)];have y:∑i∈R v,A (g (a+i))=∑i∈R v,A (g (a+i)-(s:Z)*(i:Z)):=by
   refine U1 λi _=>?_;have x:g (a+i)=(g (a+i)-(s:Z)*(i:Z))+(((s*(i:ℤ)):ℤ):Z):=by push_cast;ring
   conv_lhs=>rw[x]
   exact J9 _ _
  have t:∀j,(g (a+(j+1))-(s:Z)*((j+1:Nat):Z)) -(g (a+j)-(s:Z)*(j:Z))=(g (a+j+1)-g (a+j))-(s:Z):=λj=>by
   push_cast;rw[(O:a+(j+1)=a+j+1)];ring
  have w:∀i,i<v->a+i∈d:=λi u=>by
   rw[Qx r f];exact A7.mpr ⟨i,UY u,rfl⟩
  rw[y];refine Qw k l ?_ ?_ ?_
  ·intro i u;have:d.max' r< Mn:=o _ (d.max'_mem r);have x:=m (a+i) O;rw[t (i+1),t i,(O:a+(i+1)=a+i+1)];have z:a+i+1+1=a+i+2:=O;rw[z];linarith
  ·intro i u;rw[t i];exact p (a+i) (w i O)
  ·intro i u;rw[t i];exact q (a+i) (w i O)
 ·rw[YF.mp r,Uh,norm_zero];positivity
private lemma Qz {N:Nat}{g:Nat->Z}{lam2 Dm:Z}(e:0<lam2)(j:lam2<=1/4)(m:0<=Dm)(i:∀n,n+1<N-1->lam2<=(g (n+1)-g n)-(g (n+2)-g (n+1)))(l:2<=N->(g 1-g 0)-(g (N-1)-g (N-2))<=Dm):‖∑n∈R N,A (g n)‖<=6*(Dm+3)/sqrt lam2:=by
 have a1:=Xs.mpr e;have ad:sqrt lam2<=1/2:=(by rw[(V:(1/2:Z)=sqrt (1/4))];exact Xp j);by_cases b5:N<=1
 ·have bg:‖∑n∈R N,A (g n)‖<=(N:Z):=by
   calc ‖∑n∈R N,A (g n)‖<=∑n∈R N,‖A (g n)‖:=YA _ _
    _=∑ _n∈R N,(1:Z):=U1 λn _=>J4 _
    _=(N:Z):=by simp
  have bo:(N:Z)<=1:=(by exact_mod_cast b5);have y:(1:Z)<=6*(Dm+3)/sqrt lam2:=(by rw[Yl a1];linarith);linarith
 ·set q:=N-1
  have bp:1<=q:=O;have aq:N=q+1:=O;set o:Nat->Z:=λn=>g (n+1)-g n;have ab:∀a b,a<=b->b<q->o b+((b-a:Nat):Z)*lam2<=o a:=by
   intro a b a5 W;obtain ⟨d,rfl⟩:=WS a5
   induction d with
   | zero=>simp
   | succ d ih=>
    have y:=ih O O;have z:lam2<=o (a+d)-o (a+d+1):=i (a+d) O;have af:a+(d+1)-a=d+1:=O;have b3:a+d-a=d:=O;rw[af,(O:a+(d+1)=a+d+1)];rw[b3]at y;push_cast;linarith
  have X:∀a b,a<=b->b<q->o b<=o a:=λa b a5 W=>by
   have:=ab a b a5 W;have:0<=((b-a:Nat):Z)*lam2:=G;linarith
  have ae:∀n,n+1<q->(g (n+2)-g (n+1))<=(g (n+1)-g n):=λn w=>by
   have:=i n w;linarith
  set p:=sqrt lam2;set u:ℤ:=⌊o (q-1)+1/2⌋;set v:ℤ:=⌊o 0+1/2⌋;have b6:u<=v:=XY (by have:=X 0 (q-1) O O;linarith);have ah:∑n∈R N,A (g n)=A (g q)+∑n∈R q,A (g n):=(by rw[aq,YH,add_comm]);have ai:∑n∈R q,A (g n)=∑k∈Icc u v,∑n∈(R q).filter (λn=>⌊o n+1/2⌋=k),A (g n):=by
   symm;exact YV (s:=R q) (t:=Icc u v) (g:=λn=>⌊o n+1/2⌋) (f:=λn=>A (g n))
    (λn w=>by
     have bq:=UX w;exact UQ ⟨XY (by have:=X n (q-1) O O;linarith),XY (by have:=X 0 n O O;linarith)⟩)
  have am:∀k∈Icc u v,‖∑n∈(R q).filter (λn=>⌊o n+1/2⌋=k),A (g n)‖<=6/p:=by
   intro k _;set H:=(R q).filter (λn=>⌊o n+1/2⌋=k);set P:=H.filter (λn=>(k:Z)+p<=o n);set r:=H.filter (λn=>(k:Z)-p<o n/\o n<(k:Z)+p);set a0:=H.filter (λn=>o n<=(k:Z)-p);have ak:∑n∈H,A (g n)=(∑n∈P,A (g n))+(∑n∈r,A (g n))+∑n∈a0,A (g n):=by
    have an:Disjoint P r:=YY.mpr λ_ _ y z=>K;have ao:Disjoint (P ∪ r) a0:=by
     rw[YZ];intro n y z;rcases YJ.mp y with hL|hC
     ·have:=(B hL).2;have:=(B z).2;linarith
     ·have:=(B hC).2;have:=(B z).2;linarith
    have ap:P ∪ r ∪ a0=H:=by
     ext n;simp only[YJ,Y2,P,r,a0];constructor
     ·rintro ((h|h)|h)<;> exact h.1
     ·intro aa
      by_cases y:(k:Z)+p<=o n
      ·exact Ye (Ye ⟨aa,y⟩)
      ·by_cases z:o n<=(k:Z)-p
       ·exact Yf ⟨aa,z⟩
       ·exact Ye (Yf ⟨aa,K,K⟩)
    rw[<-ap,Ui ao,Ui an]
   have ac:∀a∈H,∀b∈H,∀c,a<=c->c<=b->c∈H:=(by intro a a6 b W c a2 Q;have aw:=B a6;have a8:=B W;have a7:c<q:=Yp Q (UX a8.1);have bh:=X a c a2 a7;have bi:=X c b Q (UX a8.1);have a3:⌊o c+1/2⌋=k:=(by have y:k<=⌊o c+1/2⌋:=(by rw[<-a8.2];exact XY K);have z:⌊o c+1/2⌋<=k:=(by rw[<-aw.2];exact XY K);omega);exact UM ⟨UY a7,a3⟩);have bb:‖∑n∈P,A (g n)‖<=1/p+1:=Qy (Mn:=q) (s:=k) a1 ad (λ_ w=>UX (B (B w).1).1)
     (λa a6 b W c a2 Q=>by
      have a9:=B a6;have a4:=B W;have as:=X c b Q (UX (B a4.1).1);exact UM ⟨ac a a9.1 b a4.1 c a2 Q,K⟩)
     ae
     (λn w=>by have:=(B w).2;dsimp[o]at this;linarith)
     (λn w=>by
      have a3:⌊o n+1/2⌋=k:=(B (B w).1).2;have ax:o n+1/2<(k:Z)+1:=(by have:=Int.lt_floor_add_one (o n+1/2);rw[a3]at this;exact_mod_cast this);dsimp[o]at ax;linarith)
   have bc:‖∑n∈a0,A (g n)‖<=1/p+1:=Qy (Mn:=q) (s:=k-1) a1 ad (λ_ w=>UX (B (B w).1).1)
     (λa a6 b W c a2 Q=>by
      have a9:=B a6;have a4:=B W;have a7:c<q:=Yp Q (UX (B a4.1).1);have as:=X a c a2 a7;exact UM ⟨ac a a9.1 b a4.1 c a2 Q,K⟩)
     ae
     (λn w=>by
      have a3:⌊o n+1/2⌋=k:=(B (B w).1).2;have ay:(k:Z)<=o n+1/2:=(by have:=Int.floor_le (o n+1/2);rw[a3]at this;exact this);dsimp[o]at ay;push_cast;linarith)
     (λn w=>by have:=(B w).2;dsimp[o]at this;push_cast;linarith)
   have bd:‖∑n∈r,A (g n)‖<=2/p+1:=by
    by_cases Y:r.Nonempty
    ·set a:=r.min' Y
     set b:=r.max' Y;have a5:a<=b:=r.min'_le b (r.max'_mem Y);have az:b<q:=UX (B (B (r.max'_mem Y)).1).1;have br:=(B (r.min'_mem Y)).2;have bs:=(B (r.max'_mem Y)).2;have bl:=ab a b a5 az;have be:((b-a:Nat):Z)<=2/p:=(by have y:((b-a:Nat):Z)*lam2<2*p:=K;have z:lam2=p*p:=(Real.mul_self_sqrt (L e)).symm;rw[z]at y;have af:((b-a:Nat):Z)*p<2:=U7;rw[Yl a1];linarith);have aj:(r.card:Z)<=2/p+1:=by have au:r⊆Icc a b:=λx ag=>UQ ⟨r.min'_le x ag,r.le_max' x ag⟩;have b4:r.card<=b-a+1:=(by have:=YS au;rw[Wz]at this;omega);have bm:(r.card:Z)<=((b-a:Nat):Z)+1:=(by exact_mod_cast b4);linarith
     calc ‖∑n∈r,A (g n)‖<=∑n∈r,‖A (g n)‖:=YA _ _
      _=(r.card:Z):=by rw[U1 λ_ _=>J4 _];simp
      _<=2/p+1:=aj
    ·rw[YF.mp Y,Uh,norm_zero];positivity
   have bj:(3:Z)<=2/p:=(by rw[Yl a1];linarith);have bn:‖∑n∈H,A (g n)‖ <=‖∑n∈P,A (g n)‖+‖∑n∈r,A (g n)‖+‖∑n∈a0,A (g n)‖:=(by rw[ak];have y:=Ur ((∑n∈P,A (g n))+∑n∈r,A (g n)) (∑n∈a0,A (g n));have z:=Ur (∑n∈P,A (g n)) (∑n∈r,A (g n));linarith);have bt:1/p+2/p+1/p+2/p=6/p:=E;linarith
  have al:((Icc u v).card:Z)<=Dm+2:=(by have y:(v:Z)<=o 0+1/2:=Int.floor_le _;have z:o (q-1)+1/2-1<(u:Z):=(by have:=Int.lt_floor_add_one (o (q-1)+1/2);linarith);have bu:o 0-o (q-1)<=Dm:=(by have b0:=l O;dsimp[o];have av:q-1+1=N-1:=O;have b1:q-1=N-2:=O;rw[av,b1];exact b0);have b7:((Icc u v).card:Z)=(v:Z)-(u:Z)+1:=(by rw[Int.card_Icc];have b2:0<=v+1-u:=O;have:((v+1-u).toNat:ℤ)=v+1-u:=X1 b2;have ar:(((v+1-u).toNat:ℤ):Z)=((v+1-u:ℤ):Z):=(by rw[this]);push_cast at ar;linarith);linarith);have bk:(1:Z)<=6/p:=(by rw[Yl a1];linarith);have b8:‖∑n∈R N,A (g n)‖ <=1+∑k∈Icc u v,‖∑n∈(R q).filter (λn=>⌊o n+1/2⌋=k),A (g n)‖:=(by rw[ah,ai];have y:=Ur (A (g q)) (∑k∈Icc u v,∑n∈(R q).filter (λn=>⌊o n+1/2⌋=k),A (g n));have z:=YA (Icc u v) (λk=>∑n∈(R q).filter (λn=>⌊o n+1/2⌋=k),A (g n));rw[J4]at y;linarith);have b9:∑k∈Icc u v,‖∑n∈(R q).filter (λn=>⌊o n+1/2⌋=k),A (g n)‖ <=((Icc u v).card:Z)*(6/p):=by
   calc _<=∑ _k∈Icc u v,(6/p):=YK am
    _=((Icc u v).card:Z)*(6/p):=by rw[YO,YQ]
  have bf:((Icc u v).card:Z)*(6/p)<=(Dm+2)*(6/p):=Yh al G;have ba:(Dm+2)*(6/p)+6/p=6*(Dm+3)/p:=E;linarith
private lemma QA {a N Q:Nat}(b:1<=Q)(c:Q<=N)(g:Nat->Z):‖∑n∈R N,A (g (a+n))‖^2<=((N+Q:Z)/(Q:Z))*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖):=by
 have b6:(0:Z)<(Q:Z):=U2;let z:ℤ->ℂ:=λj=>if 0<=j/\j<(N:ℤ) then A (g (a+j.toNat)) else 0;set d:Ba ℤ:=Ico (-(Q:ℤ)+1) (N:ℤ);have ag:(d.card:Z)<=(N+Q:Z):=(by have:d.card=((N:ℤ)-(-(Q:ℤ)+1)).toNat:=Int.card_Ico _ _;rw[this];have l:((N:ℤ)-(-(Q:ℤ)+1)).toNat<=N+Q:=O;exact_mod_cast l);have ae:∀q∈R Q,∑m∈d,z (m+(q:ℤ))=∑n∈R N,A (g (a+n)):=by
  intro q y;have bb:=UX y;have X:∑m∈d,z (m+(q:ℤ))=∑m∈d.filter (λm=>0<=m+(q:ℤ)/\m+(q:ℤ)<(N:ℤ)),A (g (a+(m+(q:ℤ)).toNat)):=by
   rw[<-A1 d (λm=>0<=m+(q:ℤ)/\m+(q:ℤ)<(N:ℤ))];have Y:∑m∈d.filter (λm=>¬ (0<=m+(q:ℤ)/\m+(q:ℤ)<(N:ℤ))),z (m+(q:ℤ))=0:=Uy λm v=>by dsimp[z];rw[if_neg (B v).2]
   rw[Y,Y8];exact U1 λm v=>by dsimp[z];rw[if_pos (B v).2]
  rw[X];refine YW (λm _=>(m+(q:ℤ)).toNat) ?_ ?_ ?_ (λ_ _=>rfl)
  ·intro m v;have P:=(B v).2;exact UY O
  ·intro b3 a0 b4 a1 az;have l:=(B a0).2;have w:=(B a1).2;omega
  ·intro n a5;have aw:=UX a5;refine ⟨(n:ℤ)-(q:ℤ),UM ⟨UU ⟨O,O⟩,O,O⟩,O⟩
 have am:(Q:ℂ)*∑n∈R N,A (g (a+n))=∑m∈d,∑q∈R Q,z (m+(q:ℤ)):=(by rw[UB];have l:=U1 ae;rw[l,YO,YR,YQ]);have aa:(Q:Z)^2*‖∑n∈R N,A (g (a+n))‖^2 <=(d.card:Z)*∑m∈d,‖∑q∈R Q,z (m+(q:ℤ))‖^2:=by
  have l:(Q:Z)*‖∑n∈R N,A (g (a+n))‖<=∑m∈d,1*‖∑q∈R Q,z (m+(q:ℤ))‖:=(by have a8:=YE norm am;rw[YB,Complex.norm_natCast]at a8;rw[a8];simpa using YA d (λm=>∑q∈R Q,z (m+(q:ℤ))));have w:((Q:Z)*‖∑n∈R N,A (g (a+n))‖)^2 <=(∑m∈d,(1:Z)^2)*∑m∈d,‖∑q∈R Q,z (m+(q:ℤ))‖^2:=U (Yn G l 2) (sum_mul_sq_le_sq_mul_sq d (λ_=>(1:Z)) (λm=>‖∑q∈R Q,z (m+(q:ℤ))‖))
  simpa[Y9] using w
 have ah:∑m∈d,‖∑q∈R Q,z (m+(q:ℤ))‖^2=∑e∈R Q,∑i∈R Q,(∑m∈d,z (m+(e:ℤ))*(UZ) (z (m+(i:ℤ)))).re:=by
  calc ∑m∈d,‖∑q∈R Q,z (m+(q:ℤ))‖^2= ∑m∈d,((∑e∈R Q,z (m+(e:ℤ)))*(UZ) (∑i∈R Q,z (m+(i:ℤ)))).re:=U1 λm _=>Qb _
   _=∑m∈d,∑e∈R Q,∑i∈R Q,(z (m+(e:ℤ))*(UZ) (z (m+(i:ℤ)))).re:=by refine U1 λm _=>?_;rw[map_sum,sum_mul_sum,XH];exact U1 λe _=>XH _ _
   _=∑e∈R Q,∑i∈R Q,∑m∈d,(z (m+(e:ℤ))*(UZ) (z (m+(i:ℤ)))).re:=by rw[UB];exact U1 λe _=>UB
   _=∑e∈R Q,∑i∈R Q,(∑m∈d,z (m+(e:ℤ))*(UZ) (z (m+(i:ℤ)))).re:=U1 λe _=>U1 λi _=>(XH _ _).symm
 have a7:∀e∈R Q,∀i∈R Q,i<=e ->∑m∈d,z (m+(e:ℤ))*(UZ) (z (m+(i:ℤ)))=∑n∈R (N-(e-i)),A (g (a+n+(e-i))-g (a+n)):=by
  intro e b0 i b1 bd;have b7:=UX b0;have b8:=UX b1;set r:=e-i;have X:∑m∈d,z (m+(e:ℤ))*(UZ) (z (m+(i:ℤ)))=∑m∈d.filter (λm=>0<=m+(i:ℤ)/\m+(e:ℤ)<(N:ℤ)),A (g (a+(m+(e:ℤ)).toNat)-g (a+(m+(i:ℤ)).toNat)):=by
   rw[<-A1 d (λm=>0<=m+(i:ℤ)/\m+(e:ℤ)<(N:ℤ))];have Y:∑m∈d.filter (λm=>¬ (0<=m+(i:ℤ)/\m+(e:ℤ)<(N:ℤ))),z (m+(e:ℤ))*(UZ) (z (m+(i:ℤ)))=0:=by
    refine Uy λm v=>?_;have as:=(B v).2;dsimp[z];by_cases l:0<=m+(i:ℤ)
    ·have w:¬ (m+(e:ℤ)<(N:ℤ)):=λb2=>as ⟨l,b2⟩;have a4:¬ (0<=m+(e:ℤ)/\m+(e:ℤ)<(N:ℤ)):=λa6=>w a6.2;simp[a4]
    ·have a4:¬ (0<=m+(i:ℤ)/\m+(i:ℤ)<(N:ℤ)):=λa6=>l a6.1;simp[a4]
   rw[Y,Y8];refine U1 λm v=>?_;have P:=(B v).2;dsimp[z];rw[if_pos ⟨O,P.2⟩,if_pos ⟨P.1,O⟩,J7]
  rw[X];refine YW (λm _=>(m+(i:ℤ)).toNat) ?_ ?_ ?_ ?_
  ·intro m v;have P:=(B v).2;exact UY O
  ·intro b3 a0 b4 a1 az;have l:=(B a0).2;have w:=(B a1).2;omega
  ·intro n a5;have aw:=UX a5;refine ⟨(n:ℤ)-(i:ℤ),UM ⟨UU ⟨O,O⟩,O,O⟩,O⟩
  ·intro m v;have P:=(B v).2;congr 2;congr 1;omega
 have an:∀q∈R Q,(∑m∈d,z (m+(q:ℤ))*(UZ) (z (m+(q:ℤ)))).re=(N:Z):=(by intro q y;rw[a7 q y q y Uk];simp only[Nat.sub_self,Nat.sub_zero,Y8,sub_self,J3,YO,YR,YQ,Uc,Complex.natCast_re]);have af:∀e∈R Q,∀i∈R Q,(∑m∈d,z (m+(e:ℤ))*(UZ) (z (m+(i:ℤ)))).re =(∑m∈d,z (m+(i:ℤ))*(UZ) (z (m+(e:ℤ)))).re:=(by intro e _ i _;have ao:(UZ) (∑m∈d,z (m+(e:ℤ))*(UZ) (z (m+(i:ℤ))))=∑m∈d,z (m+(i:ℤ))*(UZ) (z (m+(e:ℤ))):=(by rw[map_sum];refine U1 λm _=>?_;rw[map_mul,Complex.conj_conj,Yt]);rw[<-ao,Complex.conj_re]);have ad:∑e∈R Q,∑i∈R Q,(∑m∈d,z (m+(e:ℤ))*(UZ) (z (m+(i:ℤ)))).re <=(Q:Z)*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖):=by
  rw[<-X8];set H:=(R Q×ˢR Q).filter (λp=>p.1=p.2);set u:=(R Q×ˢR Q).filter (λp=>p.2<p.1);set W:=(R Q×ˢR Q).filter (λp=>p.1<p.2);have ap:R Q×ˢR Q=H ∪ u ∪ W:=by
   ext p;simp only[YJ,Y2,H,u,W];constructor
   ·intro k
    rcases lt_trichotomy p.1 p.2 with h|h|h
    ·exact Yf ⟨k,h⟩
    ·exact Ye (Ye ⟨k,h⟩)
    ·exact Ye (Yf ⟨k,h⟩)
   ·rintro ((h|h)|h)<;> exact h.1
  have ax:Disjoint H u:=YY.mpr λ_ _ l w=>O;have ay:Disjoint (H ∪ u) W:=by
   rw[YZ];intro p l w;rcases YJ.mp l with h|h
   ·have:=(B h).2;have:=(B w).2;omega
   ·have:=(B h).2;have:=(B w).2;omega
  rw[ap,Ui ay,Ui ax];have ai:∑p∈H,(∑m∈d,z (m+(p.1:ℤ))*(UZ) (z (m+(p.2:ℤ)))).re =(Q:Z)*(N:Z):=by
   have l:∑p∈H,(∑m∈d,z (m+(p.1:ℤ))*(UZ) (z (m+(p.2:ℤ)))).re=∑q∈R Q,(∑m∈d,z (m+(q:ℤ))*(UZ) (z (m+(q:ℤ)))).re:=by
    refine YW (λp _=>p.1) (λp k=>(UN (B k).1).1) (λab a2 ac a3 h=>Yd h (by have:=(B a2).2;have:=(B a3).2;omega)) (λq y=>⟨(q,q),UM ⟨UO ⟨y,y⟩,rfl⟩,rfl⟩) (λp k=>by rw[(B k).2])
   rw[l,U1 an,YO,YR,YQ]
  have aj:∑p∈W,(∑m∈d,z (m+(p.1:ℤ))*(UZ) (z (m+(p.2:ℤ)))).re=∑p∈u,(∑m∈d,z (m+(p.1:ℤ))*(UZ) (z (m+(p.2:ℤ)))).re:=by
   refine YW (λp _=>(p.2,p.1))
    (λp k=>by
     have x:=B k;have o:=UN x.1;exact UM ⟨UO ⟨o.2,o.1⟩,x.2⟩)
    (λab _ ac _ h=>Yd (YE snd h) (YE fst h))
    (λp k=>by
     have x:=B k;have o:=UN x.1;exact ⟨(p.2,p.1),UM ⟨UO ⟨o.2,o.1⟩,x.2⟩,rfl⟩)
    (λp k=>by
     have o:=UN (B k).1;exact af p.1 o.1 p.2 o.2)
  have b5:∑p∈u,(∑m∈d,z (m+(p.1:ℤ))*(UZ) (z (m+(p.2:ℤ)))).re <=(Q:Z)*∑r∈Ico 1 Q,‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖:=by
   have au:=YV (s:=u) (t:=Ico 1 Q) (g:=λp:Nat×Nat=>p.1-p.2) (f:=λp:Nat×Nat=>(∑m∈d,z (m+(p.1:ℤ))*(UZ) (z (m+(p.2:ℤ)))).re)
    (λp k=>by
     have x:=B k;have o:=UN x.1;have l:=UX o.1;have w:=UX o.2;exact UU ⟨O,O⟩)
   rw[<-au,YP];refine YK λr be=>?_;have ak:(u.filter (λp=>p.1-p.2=r)).card<=Q:=by have av:InjOn snd (u.filter (λp=>p.1-p.2=r):Set (Nat×Nat)):=(by intro ab a2 ac a3 h;have l:=B a2;have w:=B a3;have b9:=(B l.1).2;have ba:=(B w.1).2;exact Yd O h);have aq:Yc snd (u.filter (λp=>p.1-p.2=r):Set (Nat×Nat)) (R Q:Set Nat):=λp k=>(UN (B (B k).1).1).2;simpa[YR] using YU _ aq av
   calc
    ∑p∈u.filter (λp=>p.1-p.2=r),(∑m∈d,z (m+(p.1:ℤ))*(UZ) (z (m+(p.2:ℤ)))).re<=∑ _p∈u.filter (λp=>p.1-p.2=r),‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖:=by
       refine YK λp k=>?_;have x:=B k;have a9:=B x.1;have o:=UN a9.1;rw[a7 p.1 o.1 p.2 o.2 (L a9.2),x.2];exact Complex.re_le_norm _
    _=((u.filter (λp=>p.1-p.2=r)).card:Z)*‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖:=by rw[YO,YQ]
    _<=(Q:Z)*‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖:=Yh (by exact_mod_cast ak) (Ux _)
  rw[ai,aj];linarith
 have ar:(Q:Z)^2*‖∑n∈R N,A (g (a+n))‖^2 <=(N+Q:Z)*((Q:Z)*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖)):=by
  rw[ah]at aa;have bc:0<=(N:Z)+2*∑r∈Ico 1 Q,‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖:=by have:0<=∑r∈Ico 1 Q,‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖:=YL λ_ _=>Ux _;positivity
  calc (Q:Z)^2*‖∑n∈R N,A (g (a+n))‖^2<=(d.card:Z)*((Q:Z)*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖)):=U aa (Yg ad (WA _))
   _<=(N+Q:Z)*((Q:Z)*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖)):=Yh ag G
 have al:(0:Z)<(Q:Z)^2:=G;exact le_of_mul_le_mul_left (by
  calc
   (Q:Z)^2*‖∑n∈R N,A (g (a+n))‖^2<=(N+Q:Z)*((Q:Z)*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖)):=ar
   _=(Q:Z)^2*(((N+Q:Z)/(Q:Z))*((N:Z)+2*∑r∈Ico 1 Q,‖∑n∈R (N-r),A (g (a+n+r)-g (a+n))‖)):=by
      field_simp) al
private lemma QB (s:Ba Nat)(f:Nat->Z):‖∑d∈s,A (f d)‖=‖∑d∈s,A (-f d)‖:=by have h:∑d∈s,A (-f d)=(UZ) (∑d∈s,A (f d)):=(by rw[map_sum];exact U1 λd _=>J6 (f d));rw[h,Complex.norm_conj]
private lemma QC (Q:Nat):∑r∈Ico 1 Q,sqrt (r:Z)<=(Q:Z)*sqrt (Q:Z):=by
 calc ∑r∈Ico 1 Q,sqrt (r:Z)<=∑ _r∈Ico 1 Q,sqrt (Q:Z):=YK λr a=>Xp (by exact_mod_cast (L (UT a).2))
  _=((Ico 1 Q).card:Z)*sqrt (Q:Z):=by rw[YO,YQ]
  _<=(Q:Z)*sqrt (Q:Z):=by have:(Ico 1 Q).card<=Q:=(by rw[Nat.card_Ico];omega);exact Yh (by exact_mod_cast this) (Xo _)
private lemma QD (Q:Nat):∑r∈Ico 1 Q,(sqrt (r:Z))⁻¹<=2*sqrt (Q:Z):=by
 by_cases n:Q<=1
 ·have:Ico 1 Q=∅:=(by ext x;simp only[mem_Ico,Uu,Uv];omega);rw[this,Uh];positivity
 ·have f:∀r:Nat,1<=r->(sqrt (r:Z))⁻¹<=2*(sqrt (r:Z)-sqrt ((r-1:Nat):Z)):=by intro r a;have b:(0:Z)<(r:Z):=U2;have d:=Xs.mpr b;have k:(sqrt (r:Z)-sqrt ((r-1:Nat):Z))*(sqrt (r:Z)+sqrt ((r-1:Nat):Z))=1:=(by have c:sqrt (r:Z)^2-sqrt ((r-1:Nat):Z)^2=1:=(by rw[Xr (L b),Xr (WA _),WT a];simp);linarith);have l:sqrt (r:Z)+sqrt ((r-1:Nat):Z)<=2*sqrt (r:Z):=(by have:sqrt ((r-1:Nat):Z)<=sqrt (r:Z):=Xp U4;linarith);rw[inv_le_iff_one_le_mul₀ d];nlinarith [Xo ((r-1:Nat):Z)]
  have e:∑r∈Ico 1 Q,(sqrt (r:Z)-sqrt ((r-1:Nat):Z))=sqrt ((Q-1:Nat):Z):=by
   have g:∑r∈Ico 1 Q,(sqrt (r:Z)-sqrt ((r-1:Nat):Z))=∑i∈R (Q-1),(sqrt ((i+1:Nat):Z)-sqrt (i:Z)):=by
    refine YW (λr _=>r-1) ?_ ?_ ?_ ?_
    ·intro r a;have:=UT a;exact UY O
    ·intro o c p h m;have:=UT c;have:=UT h;omega
    ·intro i j;have:=UX j;exact ⟨i+1,UU ⟨O,O⟩,O⟩
    ·intro r a;have:=UT a;rw[(O:r-1+1=r)]
   rw[g,sum_range_sub (λi=>sqrt (i:Z)) (Q-1)];simp
  calc ∑r∈Ico 1 Q,(sqrt (r:Z))⁻¹<=∑r∈Ico 1 Q,2*(sqrt (r:Z)-sqrt ((r-1:Nat):Z)):=YK λr a=>f r (UT a).1
   _=2*∑r∈Ico 1 Q,(sqrt (r:Z)-sqrt ((r-1:Nat):Z)):=by rw[<-YP]
   _=2*sqrt ((Q-1:Nat):Z):=by rw[e]
   _<=2*sqrt (Q:Z):=by gcongr;exact_mod_cast (O:Q-1<=Q)
private def VX (P W:Nat):Ba Nat:=(Ioc P (2*P)).filter (λd=>Coprime W d)
private def QE (W:Nat):Ba Nat:=(R W).filter (λr=>Coprime W r)
private def QF (P W r:Nat):Nat:=P+1+(r+W-(P+1) % W) % W
private def QG (P W r:Nat):Nat:=if QF P W r<=2*P then (2*P-QF P W r)/W+1 else 0
private lemma QH (W:Nat):(QE W).card=totient W:=by unfold QE totient;rfl
private lemma QI (P:Nat){W r:Nat}(b:1<=W)(a:r<W):P<QF P W r/\QF P W r<=P+W/\QF P W r % W=r:=by unfold QF;have:=WQ (r+W-(P+1) % W) (O:0<W);have:=WQ (P+1) (O:0<W);refine ⟨O,O,?_⟩;rw[Nat.add_mod (P+1),Nat.mod_mod,<-Nat.add_mod (P+1),show P+1+(r+W-(P+1) % W)=r+W*((P+1)/W+1) by have:=WU (P+1) W;rw[Ul,Uc];omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]
private lemma QJ {P W r:Nat} (a:1<=W) (b:r<W):QG P W r<=P/W+1:=by
 unfold QG;split_ifs with h
 ·have:=(QI P a b).1;have:=Wo (c:=W) (O:2*P-QF P W r<=P);omega
 ·exact W4 _
private lemma QK {P W r n:Nat} (_hW:1<=W) (a:n<QG P W r):QF P W r+W*n<=2*P:=by
 unfold QG at a;split_ifs at a with h
 ·have:=U (T W (O:n<=(2*P-QF P W r)/W)) (V8 _ W);omega
 ·omega
private lemma QL {P W r:Nat}(a:1<=W)(b:r∈QE W):(VX P W).filter (λd=>d % W=r)=(R (QG P W r)).image (λn=>QF P W r+W*n):=by
 have f:=B b;have l:=QI P a (UX f.1);ext d;simp only[VX,Y2,Y5,A7,mem_range];constructor
 ·rintro ⟨⟨⟨hPd,hd2P⟩,_⟩,e⟩
  set n:=(d-QF P W r)/W;have m:d=W*(d/W)+r:=(by have:=WU d W;omega);have o:QF P W r=W*(QF P W r/W)+r:=(by have:=WU (QF P W r) W;omega);have j:QF P W r/W<=d/W:=(by by_contra q;have:=T W (O:d/W+1<=QF P W r/W);rw[Ul,Uc]at this;omega);have p:QF P W r<=d:=(by have:=T W j;omega);have h:W∣d-QF P W r:=⟨d/W-QF P W r/W,by rw[WJ];omega⟩;have k:QF P W r+W*n=d:=(by have:=Wl h;dsimp[n];omega);have g:n<QG P W r:=(by unfold QG;rw[if_pos O];have:=Wo (c:=W) (O:d-QF P W r<=2*P-QF P W r);omega);exact ⟨n,g,k⟩
 ·rintro ⟨n,hn,rfl⟩
  have e:(QF P W r+W*n) % W=r:=(by rw[Nat.add_mul_mod_self_left,l.2.2]);have i:Coprime W (QF P W r+W*n):=(by unfold Nat.Coprime;rw[Nat.gcd_rec,e,Nat.gcd_comm];exact f.2);exact ⟨⟨⟨O,QK a hn⟩,i⟩,e⟩
private lemma QM {a:Type*}[AddCommMonoid a]{P W:Nat}(b:1<=W)(f:Nat->a):∑d∈VX P W,f d=∑r∈QE W,∑n∈R (QG P W r),f (QF P W r+W*n):=by rw[<-YV (t:=QE W) (g:=λd=>d % W) λd c=>UM ⟨UY (WQ d O),by unfold Nat.Coprime;rw[Nat.gcd_comm,<-Nat.gcd_rec];exact (B c).2⟩];exact U1 λr e=>by rw[QL b e,Y0 (λi _ j _ h=>WP (O:0<W) (O:W*i=W*j))]
private lemma QN {P W:Nat}(a:1<=W):((VX P W).card:Z)<=((totient W:Z)/(W:Z))*(P:Z)+(totient W:Z):=by have c:(VX P W).card<=totient W*(P/W+1):=(by rw[<-QH,show (VX P W).card=∑r∈QE W,QG P W r by simpa using QM (P:=P) a (λ_=>(1:Nat)),<-UA,<-YO];exact YK λr d=>QJ a (UX (B d).1));have:((P/W:Nat):Z)<=(P:Z)/(W:Z):=(by rw[Yl U2];exact_mod_cast (show (P/W)*W<=P by rw[Yt];exact V8 P W));have b:=Yg (K:((P/W:Nat):Z)+1<=(P:Z)/(W:Z)+1) (Bb (totient W));linarith[show ((VX P W).card:Z)<=(totient W:Z)*(((P/W:Nat):Z)+1) by exact_mod_cast c,b,(E:(totient W:Z)*((P:Z)/(W:Z)+1)=((totient W:Z)/(W:Z))*(P:Z)+(totient W:Z))]
private lemma kLw {P W:Nat}{X:Z}(hW:1<=W)(hP:10*W<=P)(z1:0<X)(z0:X<=(P:Z)^2/(2*(W:Z))):‖∑d∈VX P W,A (X/(d:Z))‖<=((totient W:Z)/(W:Z))*(32/25:Z)*(P:Z)^2/X+(3/2:Z)*(totient W:Z):=by
 rw[QM hW];have:(0:Z)<(W:Z):=U2;have:(0:Z)<(P:Z):=U2;have k:2*(W:Z)*X<=(P:Z)^2:=(by rw[Yl G]at z0;linarith);have i:∀r∈QE W,‖∑n∈R (QG P W r),A (X/((QF P W r+W*n:Nat):Z))‖ <=(32/25:Z)*(P:Z)^2/((W:Z)*X)+3/2:=λr l=>by
  have o:=QI P hW (UX (B l).1);rw[QB];set a:=QF P W r;set h:=QG P W r;set g:Nat->Z:=λn=>-(X/((a+W*n:Nat):Z));set lam:Z:=(W:Z)*X/(4*(P:Z)^2);have b:∀j,(0:Z)<((a+W*j:Nat):Z):=λj=>by exact_mod_cast (O:0<a+W*j)
  have c:∀n,g (n+1)-g n=(W:Z)*X/(((a+W*n:Nat):Z)*((a+W*(n+1):Nat):Z)):=λn=>by
   dsimp[g];have e:=b n;have f:=b (n+1);push_cast at e f ⊢;field_simp;ring
  have m:=Qv (N:=h) (g:=g) (lam:=lam) G (by dsimp[lam];rw[Yk G];linarith[k,(G:(0:Z)<=(P:Z)^2)])
   (λn _=>by
    rw[c (n+1),c n];refine Yi G (Uw (b n) (b (n+1))) ?_;exact Yo (by exact_mod_cast (U7:a+W*n<=a+W*(n+1))) (by exact_mod_cast (U7:a+W*(n+1)<=a+W*(n+1+1))) G G)
   (λn p=>by
    rw[c n];dsimp[lam];refine Yi G (Uw (b n) (b (n+1))) ?_;have e:((a+W*n:Nat):Z)<=2*(P:Z):=(by exact_mod_cast QK hW (O:n<h));have f:((a+W*(n+1):Nat):Z)<=2*(P:Z):=(by exact_mod_cast QK hW (O:n+1<h));nlinarith)
   (λn _=>by
    rw[c n,Yk (Uw (b n) (b (n+1)))];have e:(P:Z)<=((a+W*n:Nat):Z):=(by exact_mod_cast (O:P<=a+W*n));have f:(P:Z)<=((a+W*(n+1):Nat):Z):=(by exact_mod_cast (O:P<=a+W*(n+1)));nlinarith)
  have:1/(π*lam)<=(32/25:Z)*(P:Z)^2/((W:Z)*X):=(by rw[show 1/(π*lam)=4*(P:Z)^2/(π*((W:Z)*X)) by dsimp[lam];field_simp,Ym G G];nlinarith only[Real.pi_gt_d2,(G:0<=(P:Z)^2*((W:Z)*X))]);linarith
 exact U (U (YA _ _) (YK i)) (UL (by rw[YO,YQ,QH];field_simp))
private lemma QO {b a c:Z}{d:Nat}(j:10<=b)(h:b<=a)(i:(d:Z)<=b+1)(e:∀n<d,a+(n:Z)<=2*b)(f:b^2/2<c):‖∑n∈R d,A (c/(a+(n:Z)))‖<=103*sqrt (c/b):=by
 have l:0<b:=K;have r:0<c:=lt_trans G f;by_cases w:b^3<c
 ·have z:‖∑n∈R d,A (c/(a+(n:Z)))‖<=(d:Z):=U (YA _ _) (by rw[U1 λ_ _=>J4 _];simp);have W:b<=sqrt (c/b):=(by rw[Real.le_sqrt (L l) G,Yl l];nlinarith);linarith
 ·have P:c<=b^3:=YD w
  rw[QB];set u:Nat->Z:=λn=>a+(n:Z);set g:Nat->Z:=λn=>-(c/u n);set lam2:Z:=c/(6*b^3);set k:Z:=c/b^2;have m:∀n:Nat,0<u n:=λn=>by dsimp[u];linarith[h,l,Bb n]
  have p:∀n:Nat,u (n+1)=u n+1:=λn=>by dsimp[u];push_cast;ring
  have o:∀n:Nat,g (n+1)-g n=c/(u n*(u n+1)):=λn=>by
   dsimp[g];have x:=m n;have y:0<u n+1:=K;rw[p n];field_simp;ring
  have q:=Qz (N:=d) (g:=g) (lam2:=lam2) (Dm:=k) G (by dsimp[lam2];rw[Yk G];nlinarith) G
   (λn a4=>by
    rw[o n,o (n+1)];dsimp[lam2];have s:=m n;have X:0<u n+1:=K;have Y:0<u n+2:=K;rw[show c/(u n*(u n+1))-c/(u (n+1)*(u (n+1)+1))=2*c/(u n*(u n+1)*(u n+2)) by rw[p n];field_simp;ring,Ym G G];have x:u n<=2*b:=e n O;have y:u n+1<=2*b:=(by rw[<-p n];exact e (n+1) O);have a3:u n+2<=2*b:=(by have:=e (n+2) O;dsimp[u];push_cast at this;linarith);have a0:u n*(u n+1)<=(2*b)^2:=U7;have Q:u n*(u n+1)*(u n+2)<=12*b^3:=U7;nlinarith)
   (λa2=>by
    rw[o 0,(O:d-1=d-2+1),o (d-2)];have s:=m (d-2);have H:c/(u 0*(u 0+1))<=k:=Yi (L r) (by have:=m 0;positivity) (by dsimp[u,k];push_cast;nlinarith);linarith[(G:0<=c/(u (d-2)*(u (d-2)+1)))])
  have a1:k+3<=7*(c/b^2):=(by dsimp[k];have:(1/2:Z)<c/b^2:=(by rw[lt_div_iff₀ G];linarith);linarith);have t:sqrt lam2=sqrt (c/b)/(sqrt 6*b):=(by dsimp[lam2];rw[(U8:c/(6*b^3)=(c/b)/(6*b^2)),Xt G,Xq V,Real.sqrt_sq (L l)]);have v:42*sqrt 6<=103:=(by nlinarith [show (42*sqrt 6)^2<=(103:Z)^2 by rw[Y9,Xr V];norm_num,Xo 6]);exact U q (calc _<=6*(7*(c/b^2))/(sqrt (c/b)/(sqrt 6*b)):=by rw[t];exact Yj K G
   _=42*sqrt 6*sqrt (c/b):=by rw[(U9:6*(7*(c/b^2))/(sqrt (c/b)/(sqrt 6*b))=42*sqrt 6*((c/b)/sqrt (c/b))),Real.div_sqrt]
   _<=103*sqrt (c/b):=Yh v (Xo _))
private lemma QP (b a:Z)(r:Nat)(c:0<a):b/a-b/(a+(r:Z))=∑j∈R r,b/((a+(j:Z))*(a+(j:Z)+1)):=by
 have d:∀j∈R r,b/((a+(j:Z))*(a+(j:Z)+1))=b/(a+(j:Z))-b/(a+((j+1:Nat):Z)):=λj _=>by
  have:0<a+(j:Z):=(by linarith[c,Bb j]);have:0<a+(j:Z)+1:=K;rw[show a+((j+1:Nat):Z)=a+(j:Z)+1 by push_cast;ring];field_simp;ring
 rw[U1 d];simpa using (sum_range_sub' (λj=>b/(a+(j:Z))) r).symm
private lemma QQ {c a b:Z}{d r:Nat}(m:10<=c)(e:c<=a)(f:∀n<d,a+(n:Z)<=2*c)(h:1<=r)(i:r<d)(k:0<b)(l:(r:Z)*b<=c^4):‖∑n∈R (d-r),A (b/(a+((n+r:Nat):Z))-b/(a+(n:Z)))‖<=24*sqrt ((r:Z)*b)/c+36*c^2/sqrt ((r:Z)*b):=by
 have t:0<c:=K;have a4:=U2 h;set q:Nat->Z:=λn=>b/(a+((n+r:Nat):Z))-b/(a+(n:Z));set u:Nat->Nat->Z:=λn j=>a+(n:Z)+(j:Z);have v:∀n j,0<u n j:=λn j=>by dsimp[u];linarith[e,t,Bb n,Bb j]
 have p:∀n:Nat,q (n+1)-q n=∑j∈R r,2*b/(u n j*(u n j+1)*(u n j+2)):=λn=>by
  dsimp[q];have P:0<a+(n:Z):=(by linarith[e,t,Bb n]);have x:=QP b (a+(n:Z)) r P;have y:=QP b (a+((n+1:Nat):Z)) r (by push_cast;linarith);rw[show a+(n:Z)+(r:Z)=a+((n+r:Nat):Z) by push_cast;ring]at x;rw[show a+((n+1:Nat):Z)+(r:Z)=a+((n+1+r:Nat):Z) by push_cast;ring]at y;rw[(E:(b/(a+((n+1+r:Nat):Z))-b/(a+((n+1:Nat):Z)))-(b/(a+((n+r:Nat):Z))-b/(a+(n:Z)))=(b/(a+(n:Z))-b/(a+((n+r:Nat):Z)))-(b/(a+((n+1:Nat):Z))-b/(a+((n+1+r:Nat):Z)))),x,y,<-YN];exact U1 λj _=>by
   have w:=v n j;dsimp[u]at w ⊢;have Q:0<a+(n:Z)+(j:Z)+1:=K;have W:0<a+(n:Z)+(j:Z)+2:=K;rw[show a+((n+1:Nat):Z)+(j:Z)=a+(n:Z)+(j:Z)+1 by push_cast;ring];field_simp;ring
 set o:Z:=(r:Z)*b/(4*c^4);set s:Z:=2*(r:Z)*b/c^3;have z:=Qz (N:=d-r) (g:=q) (lam2:=o) (Dm:=s) G (by dsimp[o];rw[Yk G];nlinarith) G
  (λn ab=>by
   rw[p n,p (n+1),<-YN];dsimp[o];rw[show (r:Z)*b/(4*c^4)=∑ _j∈R r,6*b/(24*c^4) by rw[YO,YR,YQ];field_simp;ring];refine YK λj a3=>?_;have w:=v n j;have Q:0<u n j+1:=K;have W:0<u n j+2:=K;have a9:0<u n j+3:=K;have X:u (n+1) j=u n j+1:=(by dsimp[u];push_cast;ring);rw[show 2*b/(u n j*(u n j+1)*(u n j+2))-2*b/(u (n+1) j*(u (n+1) j+1)*(u (n+1) j+2))=6*b/(u n j*(u n j+1)*(u n j+2)*(u n j+3)) by rw[X];field_simp;ring];refine Yi G G ?_;have a7:u n j+3<=2*c:=(by have:=f (n+j+3) (by have:=UX a3;omega);dsimp[u];push_cast at this;linarith);have Y:u n j*(u n j+1)<=(2*c)^2:=U7;have a0:(u n j+2)*(u n j+3)<=(2*c)^2:=U7;have H:=Yo Y a0 G G;have a1:(2*c)^4<=24*c^4:=(by nlinarith only[pow_nonneg (L t) 4]);linarith[H,a1,(E:u n j*(u n j+1)*(u n j+2)*(u n j+3)=(u n j*(u n j+1))*((u n j+2)*(u n j+3))),(E:(2*c)^2*(2*c)^2=(2*c)^4)])
  (λaa=>by
   rw[p 0,(O:d-r-1=d-r-2+1),p (d-r-2)];have a8:0<=∑j∈R r,2*b/(u (d-r-2) j*(u (d-r-2) j+1)*(u (d-r-2) j+2)):=YL λj _=>by have:=v (d-r-2) j;positivity
   have a6:∑j∈R r,2*b/(u 0 j*(u 0 j+1)*(u 0 j+2))<=s:=(by dsimp[s];rw[show 2*(r:Z)*b/c^3=∑ _j∈R r,2*b/c^3 by rw[YO,YR,YQ];ring];refine YK λj _=>Yi G G ?_;have w:c<=u 0 j:=(by dsimp[u];push_cast;linarith[e,Bb j]);have:c^2<=u 0 j*(u 0 j+1):=U7;nlinarith);linarith)
 have a2:sqrt o=sqrt ((r:Z)*b)/(2*c^2):=(by dsimp[o];rw[Xt G,(E:4*c^4=(2*c^2)^2),Real.sqrt_sq G]);refine U z (UL ?_);rw[a2];dsimp[s];have a5:0<sqrt ((r:Z)*b):=Xs.mpr G;rw[(U9:6*(2*(r:Z)*b/c^3+3)/(sqrt ((r:Z)*b)/(2*c^2))=24*(((r:Z)*b)/sqrt ((r:Z)*b))/c+36*c^2/sqrt ((r:Z)*b)),Real.div_sqrt]
private lemma QR {b a c:Z}{d:Nat}(g:10<=b)(h:b<=a)(i:(d:Z)<=b+1)(f:∀n<d,a+(n:Z)<=2*b)(e:b^(5/2:Z)<=c):‖∑n∈R d,A (c/(a+(n:Z)))‖<=24*c^(1/6:Z)*b^(1/3:Z):=by
 have k:0<b:=K;have m:0<c:=Yq (Xd k _) e;have ad:(d:Z)<=(11/10:Z)*b:=K;set a4:Z:=‖∑n∈R d,A (c/(a+(n:Z)))‖;set p:Z:=c^(1/6:Z)*b^(1/3:Z);have ae:a4<=(d:Z):=U (YA _ _) (by rw[U1 λ_ _=>J4 _];simp);by_cases a1:b^4<c
 ·have af:b<=p:=(by have o:=Xe G (L a1) (V:(0:Z)<=1/6);have x:(b^4)^(1/6:Z)*b^(1/3:Z)=b:=(by rw[<-Xf b 4,<-Xh (L k),<-Xi k];norm_num);dsimp[p];nlinarith [Xg (L k) (1/3:Z)]);dsimp[p]at af;linarith
 ·have X:c<=b^4:=YD a1
  set l:Z:=b^(4/3:Z)/c^(1/3:Z);have a8:1<=l:=(by dsimp[l];rw[one_le_div (Xd m _)];have o:=Xe (L m) X (V:(0:Z)<=1/3);rw[<-Xf b 4,<-Xh (L k)]at o;norm_num at o;exact o);have a9:l<=b:=(by dsimp[l];rw[Yk (Xd m _)];have o:=Xe G e (V:(0:Z)<=1/3);have x:b^(4/3:Z)<=b*(b^(5/2:Z))^(1/3:Z):=(by rw[<-Xh (L k),<-Real.rpow_one_add' (L k) V];exact XC K V);nlinarith);set Q:Nat:=⌊l⌋₊;have Y:1<=Q:=Nat.le_floor (by exact_mod_cast a8);have s:(Q:Z)<=l:=Nat.floor_le K;have:l<=2*(Q:Z):=(by linarith[Nat.lt_floor_add_one l,U3 Y]);by_cases aj:d<Q
  ·have a5:(d:Z)<=l:=U (by exact_mod_cast L aj) s
   have z:l<=p:=by
    dsimp[l,p];rw[Yk (Xd m _)];have o:b<=c^(1/2:Z):=(by have a2:=Xe G e (V:(0:Z)<=1/2);rw[<-Xh (L k)]at a2;have a0:b^(1:Z)<=b^((5/2:Z)*(1/2:Z)):=XC K V;rw[Real.rpow_one]at a0;exact U a0 a2);rw[show b^(4/3:Z)=b*b^(1/3:Z) by rw[<-Real.rpow_one_add' (L k) V];norm_num];exact U (Yh o G) (UL (by rw[<-show c^(1/6:Z)*c^(1/3:Z)=c^(1/2:Z) by rw[<-Xi m];norm_num];ring))
   dsimp[p]at z;linarith[ae,a5,z,show 0<=p by dsimp[p];positivity]
  ·have H:Q<=d:=O
   have a3:=QA (a:=0) (N:=d) (Q:=Q) Y H (λn=>c/(a+(n:Z)));simp only[Uj]at a3;have P:l*c=b^(4/3:Z)*c^(2/3:Z):=(by dsimp[l];have ag:c=c^(1/3:Z)*c^(2/3:Z):=(by rw[<-Xi m];norm_num);have:c^(1/3:Z)≠0:=Yx (Xd m _);have ak:b^(4/3:Z)/c^(1/3:Z)*(c^(1/3:Z)*c^(2/3:Z))=b^(4/3:Z)*c^(2/3:Z):=U8;rwa[<-ag]at ak);have:l*c<=b^4:=(by rw[P];have x:=Xe (L m) X (V:(0:Z)<=2/3);have:b^(4/3:Z)*(b^4)^(2/3:Z)=b^4:=(by rw[<-Xf b 4,<-Xh (L k),<-Xi k];norm_num);nlinarith [Xg (L k) (4/3:Z)]);set u:Z:=∑r∈Ico 1 Q,‖∑n∈R (d-r),A (c/(a+((n+r:Nat):Z))-c/(a+(n:Z)))‖;have:u<=24*(Q:Z)*sqrt ((Q:Z)*c)/b+72*b^2*sqrt (Q:Z)/sqrt c:=by
    have ai:u<=∑r∈Ico 1 Q,(24*sqrt ((r:Z)*c)/b+36*b^2/sqrt ((r:Z)*c)):=YK λr al=>by
      have w:=UT al;have:(r:Z)<=l:=U (by exact_mod_cast L w.2) s;exact QQ g h f w.1 (Yq w.2 H) m U7
    calc
     _<=(24*sqrt c/b)*(∑r∈Ico 1 Q,sqrt (r:Z))+(36*b^2/sqrt c)*(∑r∈Ico 1 Q,(sqrt (r:Z))⁻¹):=by
        refine U ai (UL ?_);rw[YM,YP,YP];congr 1
        ·exact U1 λr _=>by rw[Xq (WA r)];ring
        ·exact U1 λr _=>by rw[Xq (WA r)];field_simp
     _<=(24*sqrt c/b)*((Q:Z)*sqrt (Q:Z))+(36*b^2/sqrt c)*(2*sqrt (Q:Z)):=by have:=QC Q;have:=QD Q;gcongr
     _=24*(Q:Z)*sqrt ((Q:Z)*c)/b+72*b^2*sqrt (Q:Z)/sqrt c:=by rw[Xq (WA Q)];ring
   have t:(0:Z)<(Q:Z):=U2;have aa:((d+Q:Z)/(Q:Z))<=(21/10:Z)*b/(Q:Z):=Yj (by linarith[ad,U s a9]) (L t);set j:Z:=c^(1/3:Z)*b^(2/3:Z);have W:sqrt (l*c)=j:=(by rw[P,Xu,Real.mul_rpow G G,<-Xh (L k),<-Xh (L m)];dsimp[j];norm_num;ring);have:(231/100:Z)*b^2/(Q:Z)<=(231/50:Z)*j:=(by have o:(231/100:Z)*b^2/(Q:Z)<=(231/50:Z)*b^2/l:=(by rw[Ym t K];nlinarith);have x:(231/50:Z)*b^2/l=(231/50:Z)*j:=(by dsimp[l,j];rw[show b^2=b^(4/3:Z)*b^(2/3:Z) by rw[<-Xi k];norm_num];field_simp);linarith);set q:Z:=sqrt ((Q:Z)*c);have:(504/5:Z)*q<=(504/5:Z)*j:=(by have o:=Xp (Yh s (L m));rw[W]at o;dsimp[q];linarith);have:(1512/5:Z)*b^3/q<=(1512/5:Z)*sqrt 2*j:=by
    have o:j/sqrt 2<=q:=(by dsimp[q];rw[<-W,<-Xt G];exact Xp (by rw[Yk V];nlinarith));have ab:b^3<=j*j:=(by dsimp[j];have an:=Xe G e (V:(0:Z)<=2/3);rw[(E:c^(1/3:Z)*b^(2/3:Z)*(c^(1/3:Z)*b^(2/3:Z))=(c^(1/3:Z)*c^(1/3:Z))*(b^(2/3:Z)*b^(2/3:Z))),show c^(1/3:Z)*c^(1/3:Z)=c^(2/3:Z) by rw[<-Xi m];norm_num,show b^(2/3:Z)*b^(2/3:Z)=b^(4/3:Z) by rw[<-Xi k];norm_num];have:(b^(5/2:Z))^(2/3:Z)*b^(4/3:Z)=b^3:=(by rw[<-Xh (L k),<-Xi k];norm_num);nlinarith [Xg (L k) (4/3:Z)]);exact U (Yi G G o) (by rw[(U8:(1512/5:Z)*b^3/(j/sqrt 2)=(1512/5:Z)*sqrt 2*(b^3/j))];exact Yg ((Yk (by dsimp[j];positivity)).mpr ab) G)
   have v:a4^2<=576*j:=by
    have ac:(231/50:Z)+(504/5:Z)+(1512/5:Z)*sqrt 2<=576:=(by have:sqrt 2<1.42:=(by rw[Real.sqrt_lt' V];norm_num);linarith);have a6:0<=(d:Z)+2*u:=(by have:0<=u:=YL λ_ _=>Ux _;positivity);set y:Z:=((21/10:Z)*b/(Q:Z))*((11/10:Z)*b+2*(24*(Q:Z)*q/b+72*b^2*sqrt (Q:Z)/sqrt c));have ah:y=(231/100:Z)*b^2/(Q:Z)+(504/5:Z)*q+(1512/5:Z)*b^3/q:=by have am:=Xs.mpr m;dsimp[y,q];rw[Xq (L t) c];field_simp;ring_nf;rw[Xr (L t)];ring
    calc _<=y:=U (U a3 (Yh aa a6)) (Yg (by dsimp[q];linarith) G)
     _<=((231/50:Z)+(504/5:Z)+(1512/5:Z)*sqrt 2)*j:=by rw[ah];linarith
     _<=576*j:=Yh ac (by dsimp[j];positivity)
   have a7:(24*p)^2=576*j:=(by dsimp[p,j];rw[(E:(24*(c^(1/6:Z)*b^(1/3:Z)))^2=576*(c^(1/6:Z))^2*(b^(1/3:Z))^2),show (c^(1/6:Z))^2=c^(1/3:Z) by rw[<-Xf _ 2,<-Xh (L m)];norm_num,show (b^(1/3:Z))^2=b^(2/3:Z) by rw[<-Xf _ 2,<-Xh (L k)];norm_num];ring);rw[<-a7]at v;dsimp[p]at v ⊢;nlinarith only[v,Ux (∑n∈R d,A (c/(a+(n:Z)))),(G:0<=24*c^(1/6:Z)*b^(1/3:Z))]
private lemma QS {b a c:Z}{d:Nat}(h:10<=b)(i:b<=a)(e:(d:Z)<=b+1)(f:∀n<d,a+(n:Z)<=2*b)(g:b^2/2<c):‖∑n∈R d,A (c/(a+(n:Z)))‖<=103*min (sqrt (c/b)) (c^(1/6:Z)*b^(1/3:Z)):=by
 have j:0<b:=K;have l:0<c:=lt_trans G g;have o:b^(1/3:Z)*b^(1/2:Z)=b^(5/6:Z):=(by rw[<-Xi j];norm_num);have p:c^(1/6:Z)*c^(1/3:Z)=c^(1/2:Z):=(by rw[<-Xi l];norm_num);by_cases m:b^(5/2:Z)<=c
 ·rw[min_eq_right (by
   rw[Xu,Real.div_rpow (L l) (L j),Yl (Xd j _)];have k:=Xe G m (V:(0:Z)<=1/3);rw[<-Xh (L j),(V:(5/2:Z)*(1/3:Z)=(5:Z)/6)]at k;rw[Yu,o,<-p];exact Yg k G)]
  linarith[QR h i e f m,(G:0<=c^(1/6:Z)*b^(1/3:Z))]
 ·rw[min_eq_left (by
   rw[Xu,Real.div_rpow (L l) (L j),Yk (Xd j _)];have k:=Xe (L l) (le_of_not_ge m) (V:(0:Z)<=1/3);rw[<-Xh (L j),(V:(5/2:Z)*(1/3:Z)=(5:Z)/6)]at k;rw[Yu,o,<-p];exact Yg k G)]
  exact QO h i e f g
private lemma eSw {P W:Nat}{X:Z}(hW:1<=W)(hP:10*W<=P)(z0:(P:Z)^2/(2*(W:Z))<X):‖∑d∈VX P W,A (X/(d:Z))‖<=(totient W:Z)*103*min (sqrt (X/(P:Z))) ((X/(W:Z))^((1:Z)/6)*((P:Z)/(W:Z))^((1:Z)/3)):=by
 rw[QM hW];have e:(0:Z)<(W:Z):=U2;set b:Z:=(P:Z)/(W:Z);set c:Z:=X/(W:Z);have g:10<=b:=(by dsimp[b];rw[Yl e];exact_mod_cast (O:10*W<=P));have h:b^2/2<c:=(by dsimp[b,c];rw[(U8:((P:Z)/(W:Z))^2/2=((P:Z)^2/(2*(W:Z)))/(W:Z))];exact div_lt_div_of_pos_right z0 e);have i:∀r∈QE W,‖∑n∈R (QG P W r),A (X/((QF P W r+W*n:Nat):Z))‖ <=103*min (sqrt (X/(P:Z))) (c^(1/6:Z)*b^(1/3:Z)):=λr m=>by
  have f:=UX (B m).1;have j:=QI P hW f;set a:Z:=(QF P W r:Z)/(W:Z);rw[U1 λn _=>(by congr 1;dsimp[c,a];push_cast;field_simp :A (X/((QF P W r+W*n:Nat):Z))=A (c/(a+(n:Z)))),<-show c/b=X/(P:Z) by dsimp[c,b];field_simp];refine QS g (Yj (by exact_mod_cast L j.1) (L e)) ?_ ?_ h
  ·have k:((P/W:Nat):Z)<=b:=(by dsimp[b];rw[Yl e];exact_mod_cast (show (P/W)*W<=P by rw[Yt];exact V8 P W));linarith[k,show (QG P W r:Z)<=((P/W:Nat):Z)+1 by exact_mod_cast QJ (P:=P) hW f]
  ·intro n l;dsimp[b,a];rw[show (QF P W r:Z)/(W:Z)+(n:Z)=((QF P W r+W*n:Nat):Z)/(W:Z) by push_cast;field_simp,(E:2*((P:Z)/(W:Z))=(2*(P:Z))/(W:Z))];exact Yj (by exact_mod_cast QK hW l) (L e)
 exact U (U (YA _ _) (YK i)) (UL (by rw[YO,YQ,QH];ring))
private lemma QT (N:Nat):∑s∈R N,((2:Z)^s)⁻¹<=2:=by
 have h:∀n:Nat,∑s∈R n,((2:Z)^s)⁻¹=2-2*((2:Z)^n)⁻¹:=by
  intro n;induction n with
  | zero=>simp
  | succ n ih=>
   rw[YH,ih,Uf];have:(2:Z)^n≠0:=YC n V;field_simp;ring
 rw[h N];linarith[(G:(0:Z)<=2*((2:Z)^N)⁻¹)]
private lemma QU (N:Nat):∑s∈R N,(s:Z)*((2:Z)^s)⁻¹<=2:=by
 have h:∀n:Nat,∑s∈R n,(s:Z)*((2:Z)^s)⁻¹ =2-(2*(n:Z)+2)*((2:Z)^n)⁻¹:=by
  intro n;induction n with
  | zero=>simp
  | succ n ih=>
   rw[YH,ih,Uf];have:(2:Z)^n≠0:=YC n V;push_cast;field_simp;ring
 rw[h N];linarith[(G:(0:Z)<=(2*(N:Z)+2)*((2:Z)^N)⁻¹)]
private lemma QV (N:Nat):∑s∈R N,(s:Z)^2*((2:Z)^s)⁻¹<=6:=by
 have h:∀n:Nat,∑s∈R n,(s:Z)^2*((2:Z)^s)⁻¹ =6-(2*(n:Z)^2+4*(n:Z)+6)*((2:Z)^n)⁻¹:=by
  intro n;induction n with
  | zero=>simp
  | succ n ih=>
   rw[YH,ih,Uf];have:(2:Z)^n≠0:=YC n V;push_cast;field_simp;ring
 rw[h N];linarith[(G:(0:Z)<=(2*(N:Z)^2+4*(N:Z)+6)*((2:Z)^N)⁻¹)]
private lemma QW {N:Nat}(a:0<N):log (N:Z)=∑p∈N.primeFactors,log ((p^(N.factorization p):Nat):Z):=by
 have c:=Nat.prod_factorization_pow_eq_self (Wf a);have b:(N:Z)=∏p∈N.primeFactors,((p^(N.factorization p):Nat):Z):=by
  conv_lhs=>rw[<-c]
  rw[Finsupp.prod,Nat.support_factorization,W7]
 rw[b,Xx];intro p d;exact Yx (by exact_mod_cast V6 (Wx d).pos)
private lemma QX (x y:Nat):C x y=((x:ℤ)-(y:ℤ)).natAbs:=by unfold C;omega
private lemma QY {m k b x:Nat}(a:x∈S m k b):x∈Ioc m (m+k):=by unfold S at a;split_ifs at a <;> [exact a;exact (B a).1]
private lemma QZ {m k a x:Nat}(c:2<=a)(b:x∈S m k a):¬ a∣x:=by unfold S at b;have d:¬ a<=1:=O;simp only[d,↓reduceIte,Y2]at b;exact b.2
private lemma Q3 {b:Ba Nat}{f:Nat->Nat}(c:∀x∈b,0<f x)(q:Nat):(∏x∈b,f x).factorization q=∑x∈b,(f x).factorization q:=by
 classical
 induction b using X9 with
 | empty=>simp
 | insert a s ha ih=>
  rw[prod_insert ha,Uo ha,Jk (c a (mem_insert_self a s)) (YX λx d=>c x (UJ d)),ih λx d=>c x (UJ d)]
private lemma Q4 {N Y:Nat}(_hN:0<N):∑p∈N.primeFactors.filter (λp=>p^(N.factorization p)<=Y),log ((p^(N.factorization p):Nat):Z)<=2*(Y:Z)*log 2:=by
 let o:=N.factorization;let b:Nat->Nat:=λp=>p^(o p);set a:=N.primeFactors.filter (λp=>b p<=Y);have j:∀p∈a,p.Prime:=λp c=>Wx (B c).1;have f:∀p∈a,0<b p:=λp c=>V6 (j p c).pos;have h:0<∏p∈a,b p:=YX f;have l:(∏p∈a,b p)∣Ln Y:=by
  refine Jm h (Ji Y) λq d=>?_;rw[Q3 f,Jv d];have i:∀e:Ba Nat,e⊆a->q ∉ e->∑p∈e,(b p).factorization q=0:=λe r n=>
   Uy λp c=>by
    rw[Jl,WX λs=>n (((WY d (j p (r c))).mp s).symm ▸ c),Uq]
  by_cases g:q∈a
  ·rw[<-UD a _ g,i _ (erase_subset q a) (notMem_erase q a),Y8,Jl,d.factorization_self,Uc];exact Wi d.one_lt (B g).2
  ·rw[i a Subset.rfl g];exact W4 _
 have m:∏p∈a,b p<=2^(2*Y):=U (Wg (Ji Y) l) (U (Bh Y) (UL (by rw[Yv];rfl)));have k:∑p∈a,log ((b p:Nat):Z)=log ((∏p∈a,b p:Nat):Z):=(by rw[W7,Xx];exact λp c=>Yx (by exact_mod_cast f p c));rw[k]
 calc _<=log (((2^(2*Y):Nat):Z)):=Xj (by exact_mod_cast h) (by exact_mod_cast m)
  _=2*(Y:Z)*log 2:=by rw[WC,WD,Xl];push_cast;ring
private lemma Q5 {m n k a p:Nat}(c:lI m k=lI n k)(b:p∈((S m k a).lcm id).primeFactors):(∃x∈S m k a,p^(((S m k a).lcm id).factorization p)∣x)/\(∃y∈Ioc n (n+k),p^(((S m k a).lcm id).factorization p)∣y)/\p^(((S m k a).lcm id).factorization p)<=m+k:=by set l:=S m k a;set N:=l.lcm id;set e:=N.factorization p;have f:p.Prime:=Wx b;have i:∀x∈l,0<x:=λ_ d=>Jc (QY d);have s:0<N:=Je i;have j:1<=e:=Xc f (Wf s) (W9 b);obtain ⟨x,d,g⟩:=Jt i f j Uk;have t:=UR (QY d);have r:p^e<=m+k:=U (Wg O g) t.2;have o:p^e∣lI n k:=(by rw[<-c];exact dvd_trans g (dvd_lcm (QY d)));have q:e<=(lI n k).factorization p:=(f.pow_dvd_iff_le_factorization (Wf (Jh n k))).mp o;obtain ⟨y,v,u⟩:=Jt (λ_ h=>Jc h) f j q;exact ⟨⟨x,d,g⟩,⟨y,v,u⟩,r⟩
private lemma Q6 {N Y Pmax:Nat}(a:0<N):log (N:Z)<=(∑p∈N.primeFactors.filter (λp=>p^(N.factorization p)<=Y),log ((p^(N.factorization p):Nat):Z))+(∑p∈N.primeFactors.filter (λp=>Y<p^(N.factorization p)/\2<=N.factorization p),log ((p^(N.factorization p):Nat):Z))+(∑p∈N.primeFactors.filter (λp=>Y<p/\p<=Pmax/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z))+(∑p∈N.primeFactors.filter (λp=>Pmax<p/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z)):=by
 let b:=N.factorization;let h:=N.primeFactors;let c:Nat->Z:=λp=>log ((p^(b p):Nat):Z);set e:=h.filter (λp=>p^(b p)<=Y);set g:=h.filter (λp=>Y<p^(b p)/\2<=b p);set k:=h.filter (λp=>Y<p/\p<=Pmax/\b p=1);set o:=h.filter (λp=>Pmax<p/\b p=1);have t:h⊆e ∪ g ∪ k ∪ o:=λp d=>by
  have:1<=b p:=Xc (Wx d) (Wf a) (W9 d);simp only[YJ,Y2,e,g,k,o];by_cases n:p^(b p)<=Y
  ·exact Ye (Ye (Ye ⟨d,n⟩))
  ·by_cases r:2<=b p
   ·exact Ye (Ye (Yf ⟨d,O,r⟩))
   ·have l:b p=1:=O
    have u:Y<p:=(by rw[l,Ue]at n;omega);by_cases v:p<=Pmax
    ·exact Ye (Yf ⟨d,u,v,l⟩)
    ·exact Yf ⟨d,O,l⟩
 have q:∀p,0<=c p:=λp=>by
  dsimp[c];by_cases w:p^(b p)=0;simp[w];exact Xk (by exact_mod_cast (O:1<=p^(b p)))
 have m:∀i j:Ba Nat,∑p∈i ∪ j,c p<=(∑p∈i,c p)+∑p∈j,c p:=λi j=>by
  have n:=sum_union_inter (s₁:=i) (s₂:=j) (f:=c);have r:0<=∑p∈i ∩ j,c p:=YL λp _=>q p;linarith
 rw[QW a];linarith[YT t λp _ _=>q p,m (e ∪ g ∪ k) o,m (e ∪ g) k,m e g]
private lemma Q7 {H P b c k W:Z}(e:0<=H)(f:0<P)(g:0<=b)(h:0<k)(i:0<W)(d:H^2<=P*c^4/k):(min (sqrt (2*H*b/P)) ((2*H*b/W)^(1/6:Z)*(P/W)^(1/3:Z)))^16<=64*c^12*b^6/(k^3*W^3):=by set a:=min (sqrt (2*H*b/P)) ((2*H*b/W)^(1/6:Z)*(P/W)^(1/3:Z));have j:0<=a:=le_min (Xo _) G;have m:(sqrt (2*H*b/P))^10=(2*H*b/P)^5:=(by rw[show (10:Nat)=2*5 by rfl,Yv,Xr G]);have n:((2*H*b/W)^(1/6:Z)*(P/W)^(1/3:Z))^6=(2*H*b/W)*(P/W)^2:=(by rw[Y9,<-Xf _ 6,<-Xf _ 6,<-Xh G,<-Xh G];norm_num);have o:H^6<=(P*c^4/k)^3:=(by rw[show (6:Nat)=2*3 by rfl,Yv];exact Yn (UF H) d 3);have l:a^16<=64*b^6/(P^3*W^3)*H^6:=(by have p:a^16<=(2*H*b/P)^5*((2*H*b/W)*(P/W)^2):=(by rw[show (16:Nat)=10+6 by rfl,Yw,<-m,<-n];exact Yo (Yn j (UH _ _) 10) (Yn j (UI _ _) 6) G G);rwa[(U9:(2*H*b/P)^5*((2*H*b/W)*(P/W)^2)=64*b^6/(P^3*W^3)*H^6)]at p);exact U l (U (Yg o G) (UL U8))
private lemma Q8 {d c P H:Nat}{h1 h2 h1' h2':ℤ}(i:c<d)(k:P<2*c)(e:¬ ∃a b,VY d c P H a b)(f:(h2-h2').natAbs<=H)(j:(h1,h2)≠(h1',h2')):P<2*((h1-h1')*(d:ℤ)+(h2-h2')*(c:ℤ)).natAbs:=by
 by_contra Y;have n:2*((h1-h1')*(d:ℤ)+(h2-h2')*(c:ℤ)).natAbs<=P:=O;set l:ℤ:=h1-h1';set m:ℤ:=h2-h2';have z:l≠0\/m≠0:=(by by_contra u;exact j (Yd O O));by_cases o:l=0
 ·have:1<=m.natAbs:=by rcases z with h|h;exact absurd o h;omega
  rw[o,Un,Uj,X3,XZ]at n;have:=WL c this;omega
 ·by_cases r:m=0
  ·rw[r,Un,Y8,X3,XZ]at n;have:=WL d (O:1<=l.natAbs);omega
  ·by_cases p:(0<l/\0< m)\/(l<0/\m<0)
   ·have W:d+c<=(l*(d:ℤ)+m*(c:ℤ)).natAbs:=by
     rcases p with ⟨h1p,h2p⟩|⟨h1n,h2n⟩
     ·have:(d:ℤ)<=l*(d:ℤ):=U7;have:(c:ℤ)<=m*(c:ℤ):=U7;omega
     ·have:l*(d:ℤ)<=-(d:ℤ):=U7;have:m*(c:ℤ)<=-(c:ℤ):=U7;omega
    omega
   ·have w:(l*(d:ℤ)+m*(c:ℤ)).natAbs=C (l.natAbs*d) (m.natAbs*c):=by
     rw[QX];rcases Ut o with h1n|h1p <;> rcases Ut r with h2n|h2p
     ·exact absurd (Yf ⟨h1n,h2n⟩) p
     ·rw[show l*(d:ℤ)+m*(c:ℤ)=-(((l.natAbs*d:Nat):ℤ)-((m.natAbs*c:Nat):ℤ)) by
       push_cast;rw[abs_of_neg h1n,abs_of_pos h2p];ring,X2]
     ·rw[show l*(d:ℤ)+m*(c:ℤ)=((l.natAbs*d:Nat):ℤ)-((m.natAbs*c:Nat):ℤ) by
       push_cast;rw[abs_of_pos h1p,abs_of_neg h2n];ring]
     ·exact absurd (Ye ⟨h1p,h2p⟩) p
    rw[w]at n;set g:=WR m.natAbs l.natAbs;have q:0<g:=WK l.natAbs O;set a:=m.natAbs/g;set b:=l.natAbs/g;have s:g*a=m.natAbs:=Wl (WO _ _);have t:g*b=l.natAbs:=Wl (W2 _ _);have Q:1<=a:=(by by_contra u;have:a=0:=Wv O;rw[this,Uq]at s;omega);have y:1<=b:=(by by_contra u;have:b=0:=Wv O;rw[this,Uq]at t;omega);have v:C (l.natAbs*d) (m.natAbs*c)=g*C (b*d) (a*c):=(by rw[<-t,<-s,Yu,Yu];unfold C;rw[<-WJ,<-WJ,<-Ul]);have x:2*C (b*d) (a*c)<=P:=(by rw[v]at n;have:=WL (C (b*d) (a*c)) q;omega);have N:b<=a:=(by by_contra a0;have X:a*c+c<=b*d:=(by rw[(E:a*c+c=(a+1)*c)];exact U (I c O) (T b (L i)));have:c<=C (b*d) (a*c):=(by unfold C;omega);omega);exact e ⟨a,b,y,N,U (We _ _) f,WI q,x⟩
private lemma Q9 {j g P H e:Nat}(u:1<=e)(v:10*e<=P)(q:1<=H)(l:g<j)(s:P<2*g)(r:¬ ∃a b,VY j g P H a b)(m:∀h∈Ioo (-(H:ℤ)) (H:ℤ),0<=1-(|h|:Z)/(H:Z)/\1-(|h|:Z)/(H:Z)<=1)(n:∀p∈(Ioo (-(H:ℤ)) (H:ℤ)×ˢIoo (-(H:ℤ)) (H:ℤ)).erase (0,0),P<2*(p.1*(j:ℤ)+p.2*(g:ℤ)).natAbs):let k:=VX P e;let w:ℤ->Z:=λh=>1-(|h|:Z)/(H:Z);let c:ℤ×ℤ->ℤ:=λp=>p.1*(j:ℤ)+p.2*(g:ℤ);let o:=(Ioo (-(H:ℤ)) (H:ℤ)×ˢIoo (-(H:ℤ)) (H:ℤ)).erase (0,0);let i:=o.filter (λp=>0<c p/\((c p).natAbs:Z)<=(P:Z)^2/(2*(e:Z)));∑p∈i,w p.1*w p.2*‖∑d∈k,A (((c p).natAbs:Z)/(d:Z))‖<=if P^2<2*e*g then ((totient e:Z)/(e:Z))*(3+(128/25:Z)*(1+log (H:Z)))*(P:Z) else ((totient e:Z)/(e:Z))*(9/2+(192/25:Z)*(1+2*log (H:Z)))*(P:Z):=by
 intro k w c o i;set af:Z:=(totient e:Z);set a3:Z:=af/(e:Z);set a4:Z:=a3*(64/25:Z)*(P:Z);set am:ℤ×ℤ->Z:=λp=>w p.1*w p.2*‖∑d∈k,A (((c p).natAbs:Z)/(d:Z))‖;have bl:(0:Z)<(P:Z):=U2;have bm:(0:Z)<(e:Z):=U2;have ab:∀p∈i,-(H:ℤ)<p.1/\p.1<(H:ℤ)/\-(H:ℤ)<p.2/\p.2<(H:ℤ):=λp x=>by
  have b:=UN (YI (B x).1);exact ⟨(UV b.1).1,(UV b.1).2,(UV b.2).1,(UV b.2).2⟩
 set a0:ℤ×ℤ->Nat:=λp=>2*(c p).natAbs/(P+1);have ar:∀p∈i,1<=a0 p/\a0 p<=P/e:=λp x=>by
  have ah:=B x;have c3:P<2*(c p).natAbs:=n p ah.1;have Y:=ah.2.2;rw[Yl G]at Y;have:2*e*(c p).natAbs<=P^2:=(by exact_mod_cast (show ((2*e*(c p).natAbs:Nat):Z)<=((P^2:Nat):Z) by push_cast;linarith));dsimp[a0];refine ⟨(V9 O).mpr O,(V9 O).mpr ?_⟩;have ca:(2*(c p).natAbs/(P+1))*(P+1)<=2*(c p).natAbs:=(by rw[Yt];exact V8 _ _);have N:(2*(c p).natAbs/(P+1))*e*(P+1)<=P*(P+1):=by
   rw[(E:(2*(c p).natAbs/(P+1))*e*(P+1)=e*((2*(c p).natAbs/(P+1))*(P+1)))];exact U (T e ca) (U (K:e*(2*(c p).natAbs)<=P^2) (by rw[sq];exact T P O))
  exact Wk N O
 have bo:∀p∈i,am p<=a4*((a0 p:Z))⁻¹+(3/2:Z)*af:=λp x=>by
  have ah:=B x;have bd:=UN (YI ah.1);have ay:=m p.1 bd.1;have az:=m p.2 bd.2;have bu:w p.1*w p.2<=1:=(by dsimp[w];nlinarith only[ay.1,ay.2,az.1,az.2]);have c3:=n p ah.1;have b7:(0:Z)<((c p).natAbs:Z):=(by exact_mod_cast (O:0<(c p).natAbs));have be:=kLw (P:=P) (W:=e) (X:=((c p).natAbs:Z)) u v b7 ah.2.2;have:a0 p*(P+1)<=2*(c p).natAbs:=(by rw[Yt];exact V8 _ _);have bp:(P:Z)^2/((c p).natAbs:Z)<=2*(P:Z)*((a0 p:Z))⁻¹:=(by rw[<-Um,Ym b7 (by exact_mod_cast (ar p x).1)];nlinarith only[show (a0 p:Z)*(P:Z)<=2*((c p).natAbs:Z) by exact_mod_cast (U7:a0 p*P<=2*(c p).natAbs),bl]);have bv:‖∑d∈k,A (((c p).natAbs:Z)/(d:Z))‖<=a4*((a0 p:Z))⁻¹+(3/2:Z)*af:=(by have N:=Yg bp (G:0<=a3*(32/25:Z));dsimp[k,a4,a3,af]at be ⊢;linarith[be,N,(E:a3*(32/25:Z)*(P:Z)^2/((c p).natAbs:Z)=a3*(32/25:Z)*((P:Z)^2/((c p).natAbs:Z)))]);dsimp[am];exact U (Yg bv (Ub ay.1 az.1)) (mul_le_of_le_one_left G bu)
 set a8:=i.filter (λp=>0<p.1/\p.2<0);set a9:=i.filter (λp=>p.1<0/\0<p.2);set ad:=i.filter (λp=>0<=p.1/\0<=p.2);have bg:Disjoint a8 a9:=YY.mpr λ_ _ Y N=>O;have bh:Disjoint (a8 ∪ a9) ad:=YZ.mpr λp Y N=>by
  have:=(B N).2;rcases YJ.mp Y with h|h <;> have:=(B h).2 <;> omega
 have bi:a8 ∪ a9 ∪ ad=i:=by
  ext p;simp only[YJ,Y2,a8,a9,ad];refine ⟨by rintro ((h|h)|h)<;> exact h.1,λx=>?_⟩;have cn:=(B x).2.1;by_cases Y:0<=p.1 <;> by_cases N:0<=p.2
  ·exact Yf ⟨x,Y,N⟩
  ·refine Ye (Ye ⟨x,?_,O⟩);by_contra cd;have:c p<=0:=(by dsimp[c];nlinarith);omega
  ·refine Ye (Yf ⟨x,O,?_⟩);by_contra cd;have:c p<=0:=(by dsimp[c];nlinarith);omega
  ·have:c p<=0:=(by dsimp[c];nlinarith);omega
 have ai:∀(Q:Ba (ℤ×ℤ)) (aa:Nat),Q⊆i ->(∀y∈Q,∀z∈Q,(y.2-z.2).natAbs<=H)->1<=aa->Q.card<=aa ->∑p∈Q,am p<=a4*(1+log (aa:Z))+(3/2:Z)*a3*(P:Z):=λQ aa a5 c7 c8 c9=>by
  have av:InjOn a0 (Q:Set (ℤ×ℤ)):=λy ac z a7 aj=>by
   by_contra ae;have Y:=B (a5 ac);have N:=B (a5 a7);have b4:=Q8 l s r (c7 y ac z a7) ae;rw[show (y.1-z.1)*(j:ℤ)+(y.2-z.2)*(g:ℤ)=c y-c z by dsimp[c];ring,show (c y-c z).natAbs=C (c y).natAbs (c z).natAbs by
     rw[QX,X0 (L Y.2.1),X0 (L N.2.1)]]at b4
   have c4:=WU (2*(c y).natAbs) (P+1);have ch:=WQ (2*(c y).natAbs) (O:0<P+1);have ci:=WU (2*(c z).natAbs) (P+1);have cj:=WQ (2*(c z).natAbs) (O:0<P+1);dsimp[a0]at aj;rw[aj]at c4;unfold C at b4;omega
  have bj:(Q.card:Z)<=(P:Z)/(e:Z):=by
   have al:Q.card<=P/e:=(by simpa[Wz] using YU (t:=Icc 1 (P/e)) a0 (λp x=>UQ (ar p (a5 x))) av);exact U (by exact_mod_cast al:(Q.card:Z)<=((P/e:Nat):Z)) ((Yl bm).mpr (by exact_mod_cast (show (P/e)*e<=P by rw[Yt];exact V8 P e) :((P/e:Nat):Z)*(e:Z)<=(P:Z)))
  have bw:∑p∈Q,((a0 p:Z))⁻¹<=1+log (aa:Z):=by
   have b8:∑p∈Q,((a0 p:Z))⁻¹=∑t∈Q.image a0,((t:Z))⁻¹:=(Y0 (f:=λt:Nat=>((t:Z))⁻¹) (λa ce b cf h=>av ce cf h)).symm;have N:=Qg (Q.image a0) (λt cg=>by obtain ⟨p,x,rfl⟩:=A7.mp cg;exact (ar p (a5 x)).1);rw[card_image_of_injOn av]at N;by_cases c2:Q.card=0
   ·rw[c2]at N;simp only[(D:Icc 1 0=∅),Uh]at N;linarith[b8,N,Xk (by exact_mod_cast c8:(1:Z)<=(aa:Z))]
   ·have b9:1<=Q.card:=O;linarith[b8,N,JP b9,Xj (by exact_mod_cast b9:(0:Z)<(Q.card:Z)) (by exact_mod_cast c9:(Q.card:Z)<=(aa:Z))]
  calc _<=∑p∈Q,(a4*((a0 p:Z))⁻¹+(3/2:Z)*af):=YK λp x=>bo p (a5 x)
   _=a4*(∑p∈Q,((a0 p:Z))⁻¹)+(Q.card:Z)*((3/2:Z)*af):=by rw[YM,<-YP,YO,YQ]
   _<=a4*(1+log (aa:Z))+((P:Z)/(e:Z))*((3/2:Z)*af):=add_le_add (Yg bw G) (Yh bj G)
   _=a4*(1+log (aa:Z))+(3/2:Z)*a3*(P:Z):=by dsimp[a3];ring
 have as:∀(Q:Ba (ℤ×ℤ)) (b0 b3:ℤ),(∀p∈Q,b0<=p.2/\p.2<=b3)->b3-b0<=(H:ℤ) ->∀y∈Q,∀z∈Q,(y.2-z.2).natAbs<=H:=λQ b0 b3 ag ck y Y z N=>by have:=ag y Y;have:=ag z N;omega
 have b5:=as a8 (-(H:ℤ)+1) (-1) (λp x=>by have:=ab p (B x).1;have:=(B x).2;omega) O;have b6:=as a9 1 ((H:ℤ)-1) (λp x=>by have:=ab p (B x).1;have:=(B x).2;omega) O;have bq:=as ad 0 ((H:ℤ)-1) (λp x=>by have:=ab p (B x).1;have:=(B x).2;omega) O;change ∑p∈i,am p<=_;rw[<-bi,Ui bh,Ui bg];split_ifs with hsmall
 ·have au:∀p∈i,(c p).natAbs<g:=λp x=>by
   have Y:=(B x).2.2;rw[Yl G]at Y;have N:2*e*(c p).natAbs<=P^2:=(by exact_mod_cast (show ((2*e*(c p).natAbs:Nat):Z)<=((P^2:Nat):Z) by push_cast;linarith));exact Wb (Yp N hsmall)
  have bk:ad=∅:=by
   ext p;simp only[ad,Y2,Uu,Uv];rintro ⟨hpS,ac,a7⟩;have bx:=Uz (B hpS).1;have:(g:ℤ)<=c p:=by
    dsimp[c];have bz:(0:ℤ)<=p.2*(g:ℤ):=Ub a7 (WA _);by_cases Y:p.1=0
    ·rw[Y,Un,Uj];have c5:1<=p.2:=(by by_contra h;exact bx (Yd Y O));nlinarith only[c5,WA (α:=ℤ) g]
    ·have c6:1<=p.1:=O;nlinarith only[c6,bz,show (g:ℤ)<(j:ℤ) by exact_mod_cast l,WA (α:=ℤ) g]
   have:=au p hpS;omega
  rw[bk,Uh,Y8];have ba:∀(Q:Ba (ℤ×ℤ)) (a6:ℤ×ℤ->ℤ),Q⊆i ->(∀p∈Q,0<a6 p/\a6 p<(H:ℤ)) ->(∀y∈Q,∀z∈Q,a6 y=a6 z->y≠z->g<=(c y-c z).natAbs)->Q.card<=H:=λQ a6 a5 ak bt=>by
    have c0:InjOn (λp:ℤ×ℤ=>(a6 p).natAbs) (Q:Set (ℤ×ℤ)):=λy ac z a7 aj=>by
     dsimp only at aj;have cb:=ak y ac;have cc:=ak z a7;have c1:a6 y=a6 z:=(by rw[<-X0 (L cb.1),<-X0 (L cc.1),aj]);by_contra ae;have co:=(B (a5 ac)).2.1;have cp:=(B (a5 a7)).2.1;have:=au y (a5 ac);have:=au z (a5 a7);have:=bt y ac z a7 c1 ae;omega
    simpa[Wz] using YU (t:=Icc 1 H) (λp:ℤ×ℤ=>(a6 p).natAbs) (λp x=>UQ ⟨by dsimp only;have:=ak p x;omega,by dsimp only;have:=ak p x;omega⟩) c0
  have br:=ba a8 fst (Up _ _) (λp x=>⟨(B x).2.1,(ab p (B x).1).2.1⟩)
   λy _ z _ bb ae=>by
    rw[show c y-c z=(y.2-z.2)*(g:ℤ) by dsimp[c];rw[bb];ring,X3,XZ];exact WL g (by by_contra h;exact ae (Yd bb O))
  have bs:=ba a9 snd (Up _ _) (λp x=>⟨(B x).2.2,(ab p (B x).1).2.2.2⟩)
   λy _ z _ bc ae=>by
    rw[show c y-c z=(y.1-z.1)*(j:ℤ) by dsimp[c];rw[bc];ring,X3,XZ];exact U (L l) (WL j (by by_contra h;exact ae (Yd O bc)))
  have Y:=ai a8 H (Up _ _) b5 q br;have N:=ai a9 H (Up _ _) b6 q bs;linarith[Y,N,show a3*(3+(128/25:Z)*(1+log (H:Z)))*(P:Z)=2*(a4*(1+log (H:Z))+(3/2:Z)*a3*(P:Z)) by dsimp[a4];ring]
 ·have aw:∀(Q:Ba (ℤ×ℤ)) (an ao ap aq:ℤ),(∀p∈Q,an<=p.1/\p.1<ao/\ap<=p.2/\p.2<aq) ->ao-an<=(H:ℤ)->aq-ap<=(H:ℤ)->Q.card<=H^2:=λQ an ao ap aq ag cl cm=>by
   have al:=YS (show Q⊆Ico an ao×ˢIco ap aq from λp x=>UO ⟨UU ⟨(ag p x).1,(ag p x).2.1⟩,UU ⟨(ag p x).2.2.1,(ag p x).2.2.2⟩⟩);rw[card_product,Int.card_Ico,Int.card_Ico]at al;exact U al (by rw[sq];exact V3 O O)
  have ax:1<=H^2:=V6 O;have bn:log ((H^2:Nat):Z)=2*log (H:Z):=(by rw[WC,Xl];push_cast;ring);have Y:=ai a8 (H^2) (Up _ _) b5 ax (aw a8 1 (H:ℤ) (-(H:ℤ)+1) 0 (λp x=>by have:=ab p (B x).1;have:=(B x).2;omega) O O);have N:=ai a9 (H^2) (Up _ _) b6 ax (aw a9 (-(H:ℤ)+1) 0 1 (H:ℤ) (λp x=>by have:=ab p (B x).1;have:=(B x).2;omega) O O);have bf:=ai ad (H^2) (Up _ _) bq ax (aw ad 0 (H:ℤ) 0 (H:ℤ) (λp x=>by have:=ab p (B x).1;have:=(B x).2;omega) O O);rw[bn]at Y N bf;linarith[Y,N,bf,show a3*(9/2+(192/25:Z)*(1+2*log (H:Z)))*(P:Z)=3*(a4*(1+2*log (H:Z))+(3/2:Z)*a3*(P:Z)) by dsimp[a4];ring]
private lemma Va {m n k P H e:Nat}{W:Ba Nat}(_hk:1<=k)(g:1<=e)(x:10*e<=P)(f:1<=H)(z:2*H*(k+1)<=P)(N:n+k<=m)(r:P<2*(n+k/2))(l:¬ ∃a b,VY (m+k/2) (n+k/2) P H a b)(o:W⊆VX P e)(y:∀d∈W,(∃u∈Icc 1 k,d∣m+u)/\(∃v∈Icc 1 k,d∣n+v)):(W.card:Z)<=(if P^2<2*e*(n+k/2) then ((totient e:Z)/(e:Z))*(431/16+16*log (H:Z))*(P:Z)/(H:Z)^2 else ((totient e:Z)/(e:Z))*(317/8+48*log (H:Z))*(P:Z)/(H:Z)^2)+(25/16:Z)*(totient e:Z)/(H:Z)^2+644*(totient e:Z)*min (sqrt (2*(H:Z)*((m+k:Nat):Z)/(P:Z))) ((2*(H:Z)*((m+k:Nat):Z)/(e:Z))^(1/6:Z)*((P:Z)/(e:Z))^(1/3:Z)):=by
 set ab:=m+k/2;set aa:=n+k/2;set a5:=VX P e;set Y:Z:=(totient e:Z);set a0:Z:=Y/(e:Z);set a3:Z:=(25/16:Z)/(H:Z)^2;set a7:Nat->Z:=λd=>Qc H ((ab:Z)/(d:Z))*Qc H ((aa:Z)/(d:Z));have b1:aa<ab:=(by dsimp[ab,aa];omega);have bf:(0:Z)<(P:Z):=U2;have ar:(0:Z)<(H:Z):=U2;have as:(0:Z)<(e:Z):=U2;have al:0<=a3:=(by dsimp[a3];positivity);have:(W.card:Z)<=a3*∑d∈a5,a7 d:=by
  have bb:∀d∈W,(1:Z)<=a3*a7 d:=λd b9=>by
   have bv:=UR (B (o b9)).1;have au:(0:Z)<(d:Z):=U2;obtain ⟨⟨u,c8,j,c0⟩,⟨v,c9,i,c3⟩⟩:=y d b9;have b2:=UP c8;have b3:=UP c9;have av:∀(s c t q:Nat),t<=k->1<=t->c=s+k/2->s+t=d*q ->
     |(c:Z)/(d:Z)-((q:ℤ):Z)|<=1/(4*(H:Z)):=λs c t q cc cd b8 c4=>by
    have c5:4*H*C c (s+t)<=d:=by
     have bj:C c (s+t)<=(k+1)/2:=(by unfold C;omega);exact U (T _ bj) (U (by rw[(E:4*H*((k+1)/2)=2*H*(2*((k+1)/2)))];exact T _ (V8 (k+1) 2)) (U z (L bv.1)))
    have bk:(c:Z)/(d:Z)-((q:ℤ):Z)=((c:Z)-((s+t:Nat):Z))/(d:Z):=(by rw[show ((s+t:Nat):Z)=(d:Z)*(q:Z) by exact_mod_cast c4];push_cast;field_simp);rw[bk,abs_div,abs_of_pos au,<-JZ,Ym au G];linarith[show 4*(H:Z)*(C c (s+t):Z)<=(d:Z) by exact_mod_cast c5]
   have br:=Yo (Qq f (av m ab u j b2.2 b2.1 rfl c0)) (Qq f (av n aa v i b3.2 b3.1 rfl c3)) G (Qd H _)
   have h1:a3*((16/25:Z)*(H:Z)^2)=1:=(by dsimp[a3];field_simp);dsimp[a7];nlinarith only[br,h1,al]
  calc _=∑ _d∈W,(1:Z):=by simp
   _<=∑d∈W,a3*a7 d:=YK bb
   _<=∑d∈a5,a3*a7 d:=YT o λd _ _=>Ub al (Ub (Qd _ _) (Qd _ _))
   _=a3*∑d∈a5,a7 d:=by rw[<-YP]
 set ad:Ba (ℤ×ℤ):=Ioo (-(H:ℤ)) (H:ℤ)×ˢIoo (-(H:ℤ)) (H:ℤ);set w:ℤ->Z:=λh=>1-(|h|:Z)/(H:Z);set Q:ℤ×ℤ->ℤ:=λp=>p.1*(ab:ℤ)+p.2*(aa:ℤ);have bl:∑d∈a5,a7 d=∑p∈ad,w p.1*w p.2*(∑d∈a5,A ((Q p:Z)/(d:Z))).re:=by
  have ap:∀d∈a5,a7 d=∑p∈ad,w p.1*w p.2*(A ((Q p:Z)/(d:Z))).re:=λd _=>by
   have b8:((a7 d:Z):ℂ)=∑p∈ad,(((w p.1*w p.2:Z):ℂ)*A ((Q p:Z)/(d:Z))):=(by dsimp[a7];rw[XK,Qf f,Qf f,sum_mul_sum,<-X8];refine U1 λp _=>?_;rw[XK,<-show A ((p.1:Z)*((ab:Z)/(d:Z)))*A ((p.2:Z)*((aa:Z)/(d:Z)))=A ((Q p:Z)/(d:Z)) by rw[<-J5];congr 1;dsimp[Q];push_cast;ring];ring);have b4:=YE Complex.re b8;rw[XF,XH]at b4;rw[b4];exact U1 λp _=>by rw[XI,XF,XG,Un,sub_zero]
  rw[U1 ap,UB];exact U1 λp _=>by rw[<-YP,XH]
 set a6:=ad.erase (0,0);set ae:ℤ×ℤ->Z:=λp=>‖∑d∈a5,A (((Q p).natAbs:Z)/(d:Z))‖;set a2:ℤ×ℤ->Z:=λp=>w p.1*w p.2*ae p;have ai:∀h∈Ioo (-(H:ℤ)) (H:ℤ),0<=w h/\w h<=1:=λh ca=>by
  have cb:=UV ca;dsimp[w];have bs:(|h|:Z)<=(H:Z):=(by exact_mod_cast (show (|h|:ℤ)<=(H:ℤ) by rw[abs_le];omega));exact ⟨by linarith[(div_le_one ar).mpr bs],by linarith[(G:(0:Z)<=(|h|:Z)/(H:Z))]⟩
 have ba:∑p∈ad,w p.1*w p.2*(∑d∈a5,A ((Q p:Z)/(d:Z))).re<=a0*(P:Z)+Y+∑p∈a6,a2 p:=by
  have bg:((0:ℤ),(0:ℤ))∈ad:=UO ⟨UW ⟨O,O⟩,UW ⟨O,O⟩⟩;rw[<-UD ad _ bg];have:w 0*w 0*(∑d∈a5,A ((Q (0,0):Z)/(d:Z))).re<=a0*(P:Z)+Y:=(by rw[show w 0=1 by dsimp[w];simp,show Q (0,0)=0 by dsimp[Q];ring];simp only[Uc,Ud,Int.cast_zero,zero_div,J3,YO,YQ,Complex.natCast_re];exact QN g);have:∑p∈a6,w p.1*w p.2*(∑d∈a5,A ((Q p:Z)/(d:Z))).re<=∑p∈a6,a2 p:=YK λp a1=>by
    have a9:=UN (YI a1);have bm:‖∑d∈a5,A ((Q p:Z)/(d:Z))‖=ae p:=by
     dsimp[ae];by_cases an:0<=Q p
     ·rw[show (Q p:Z)=((Q p).natAbs:Z) by rw[<-Int.cast_natCast,X0 an]]
     ·have h1:((Q p).natAbs:Z)=-(Q p:Z):=(by rw[<-Int.cast_natCast,Int.ofNat_natAbs_of_nonpos O,Int.cast_neg]);rw[(K:(Q p:Z)=-((Q p).natAbs:Z)),QB];congr 1;exact U1 λd _=>by congr 1;ring
    dsimp[a2];rw[<-bm];exact Yg (U (le_abs_self _) (Complex.abs_re_le_norm _)) (Ub (ai p.1 a9.1).1 (ai p.2 a9.2).1)
  linarith
 have ay:∀p∈a6,P<2*(Q p).natAbs:=λp a1=>by
  have h2:=UV (UN (YI a1)).2;simpa[Q] using Q8 b1 r l (h1:=p.1) (h2:=p.2) (h1':=0) (h2':=0) O (Uz a1)
 set am:Z:=(P:Z)^2/(2*(e:Z));set a8:=a6.filter (λp=>0<Q p/\((Q p).natAbs:Z)<=am);set af:=a6.filter (λp=>Q p<0/\((Q p).natAbs:Z)<=am);set ac:=a6.filter (λp=>am<((Q p).natAbs:Z));have bn:∑p∈a6,a2 p=(∑p∈a8,a2 p)+(∑p∈af,a2 p)+∑p∈ac,a2 p:=by
  have bw:Disjoint a8 af:=YY.mpr λ_ _ h1 h2=>O;have bx:Disjoint (a8 ∪ af) ac:=YZ.mpr λp h1 h2=>by
   rcases YJ.mp h1 with h|h <;> linarith[(B h).2.2,(B h2).2]
  have bh:a8 ∪ af ∪ ac=a6:=by
   ext p;simp only[YJ,Y2,a8,af,ac];refine ⟨by rintro ((h|h)|h)<;> exact h.1,λa1=>?_⟩;by_cases ao:am<((Q p).natAbs:Z)
   ·exact Yf ⟨a1,ao⟩
   ·rcases Ut (by have:=ay p a1;omega:Q p≠0) with hneg|hpos
    ·exact Ye (Yf ⟨a1,hneg,YD ao⟩)
    ·exact Ye (Ye ⟨a1,hpos,YD ao⟩)
  rw[<-bh,Ui bx,Ui bw]
 have bd:∑p∈af,a2 p=∑p∈a8,a2 p:=by
  have aq:∀p∈a6,(-p.1,-p.2)∈a6:=λp a1=>by
   have a9:=UN (YI a1);have h1:=UV a9.1;have h2:=UV a9.2;exact mem_erase.mpr ⟨λan=>Uz a1 (Yd (by have:=YE fst an;omega) (by have:=YE snd an;omega)),UO ⟨UW ⟨O,O⟩,UW ⟨O,O⟩⟩⟩
  have aj:∀p:ℤ×ℤ,Q (-p.1,-p.2)=-Q p:=λp=>by dsimp[Q];ring
  refine YW (λp _=>(-p.1,-p.2)) (λp a1=>by have h:=B a1;exact UM ⟨aq p h.1,by rw[aj];omega,by rw[aj,X2];exact h.2.2⟩) (λce _ cf _ h=>Yd (by have:=YE fst h;omega) (by have:=YE snd h;omega)) (λp a1=>by have h:=B a1;exact ⟨(-p.1,-p.2),UM ⟨aq p h.1,by rw[aj];omega,by rw[aj,X2];exact h.2.2⟩,Yd (neg_neg _) (neg_neg _)⟩) (λp _=>by dsimp[a2,w,ae];rw[Int.cast_neg,abs_neg,Int.cast_neg,abs_neg,aj,X2])
 have ak:=Q9 g x f b1 r l ai ay;set a4:=min (sqrt (2*(H:Z)*((m+k:Nat):Z)/(P:Z))) ((2*(H:Z)*((m+k:Nat):Z)/(e:Z))^(1/6:Z)*((P:Z)/(e:Z))^(1/3:Z))
 have bo:0<=a4:=le_min (Xo _) G;have:∑p∈ac,a2 p<=4*(H:Z)^2*(Y*103*a4):=by
  have ap:∀p∈ac,a2 p<=Y*103*a4:=λp a1=>by
   have b5:=B a1;have a9:=UN (YI b5.1);have h1:=UV a9.1;have h2:=UV a9.2;have b6:=ai p.1 a9.1;have b7:=ai p.2 a9.2;have bt:w p.1*w p.2<=1:=(by nlinarith only[b6.1,b6.2,b7.1,b7.2]);have az:=eSw (P:=P) (W:=e) (X:=((Q p).natAbs:Z)) g x b5.2;have aw:((Q p).natAbs:Z)<=2*(H:Z)*((m+k:Nat):Z):=(by have bu:(Q p).natAbs<=H*ab+H*aa:=U (Int.natAbs_add_le _ _) (by rw[X3,X3,XZ,XZ];exact Nat.add_le_add (I _ O) (I _ O));have bi:ab+aa<=2*(m+k):=(by dsimp[ab,aa];omega);exact_mod_cast (show (Q p).natAbs<=2*H*(m+k) by nlinarith only[bu,bi]));have be:min (sqrt (((Q p).natAbs:Z)/(P:Z)))
     ((((Q p).natAbs:Z)/(e:Z))^(1/6:Z)*((P:Z)/(e:Z))^(1/3:Z))<=a4:=
    min_le_min (Xp (Yj aw (L bf))) (Yh (Xe (UE (WA _) (L as)) (Yj aw (L as)) V) G)
   have bp:ae p<=Y*103*a4:=(by dsimp[ae,Y]at az ⊢;exact U az (Yg be G));dsimp[a2];nlinarith only[bp,Ux (∑d∈a5,A (((Q p).natAbs:Z)/(d:Z))),bt]
  have bc:(ac.card:Z)<=4*(H:Z)^2:=(by have c6:(Ioo (-(H:ℤ)) (H:ℤ)).card<=2*H:=(by rw[Int.card_Ioo];omega);exact_mod_cast U (YS λp a1=>YI (B a1).1) (by rw[card_product];nlinarith only[c6]));exact U (by rw[<-YQ,<-YO];exact YK ap) (Yh bc G)
 have:a3*(4*(H:Z)^2*(Y*103*a4))<=644*Y*a4:=(by have bz:a3*(4*(H:Z)^2*(Y*103*a4))=(2575/4:Z)*Y*a4:=(by dsimp[a3];rw[div_mul_eq_mul_div,(E:(25/16:Z)*(4*(H:Z)^2*(Y*103*a4))=(H:Z)^2*((2575/4:Z)*Y*a4)),mul_div_cancel_left₀ _ (YC 2 (Yx ar))]);rw[bz];nlinarith only[bo,(G:0<=Y)]);have bq:(W.card:Z)<=a3*(a0*(P:Z)+Y+2*∑p∈a8,a2 p)+644*Y*a4:=(by rw[bn,bd]at ba;have h2:∑d∈a5,a7 d<=(a0*(P:Z)+Y+2*∑p∈a8,a2 p)+4*(H:Z)^2*(Y*103*a4):=(by rw[bl];linarith);have c7:=Yg h2 al;rw[Ul]at c7;linarith);have b0:∀ag ah:Z,∑p∈a8,a2 p<=a0*(ag+ah*log (H:Z))*(P:Z) ->(W.card:Z)<=a0*((25/16:Z)*(1+2*ag)+(25/8:Z)*ah*log (H:Z))*(P:Z)/(H:Z)^2+(25/16:Z)*Y/(H:Z)^2+644*Y*a4:=λag ah cg=>by
  have h2:=Yg (K:a0*(P:Z)+Y+2*∑p∈a8,a2 p <=a0*(P:Z)+Y+2*(a0*(ag+ah*log (H:Z))*(P:Z))) al;linarith[bq,h2,show a3*(a0*(P:Z)+Y+2*(a0*(ag+ah*log (H:Z))*(P:Z)))=a0*((25/16:Z)*(1+2*ag)+(25/8:Z)*ah*log (H:Z))*(P:Z)/(H:Z)^2+(25/16:Z)*Y/(H:Z)^2 by dsimp[a3];ring]
 by_cases ax:P^2<2*e*aa
 ·rw[if_pos ax]at ak ⊢;linarith[b0 (3+128/25) (128/25) (by linarith[ak,(E:a0*(3+128/25*(1+log (H:Z)))*(P:Z)=a0*((3+128/25)+128/25*log (H:Z))*(P:Z))]),(E:a0*((25/16:Z)*(1+2*(3+128/25))+(25/8:Z)*(128/25)*log (H:Z))*(P:Z)/(H:Z)^2=a0*(431/16+16*log (H:Z))*(P:Z)/(H:Z)^2)]
 ·rw[if_neg ax]at ak ⊢;linarith[b0 (9/2+192/25) (384/25) (by linarith[ak,(E:a0*(9/2+192/25*(1+2*log (H:Z)))*(P:Z)=a0*((9/2+192/25)+384/25*log (H:Z))*(P:Z))]),(E:a0*((25/16:Z)*(1+2*(9/2+192/25))+(25/8:Z)*(384/25)*log (H:Z))*(P:Z)/(H:Z)^2=a0*(317/8+48*log (H:Z))*(P:Z)/(H:Z)^2)]
private noncomputable def Vb (m n k c d:Nat):Nat:=by
 classical
 exact if h:∃a b,VZ m n k c d a b/\b*m<a*(n+k)/\a*n<b*(m+k)
  then Classical.choose h else 0
private lemma Vc {m n k e d h c x y:Nat}(l:e^2<2*(k+1)*(n+k/2))(o:2*d*e<=n+k/2)(p:4*d^2*k<=n+k/2)(u:n+k<=m)(_hD:1<=c)(f:x∈S m k (Vb m n k e d))(t:y∈Ioc n (n+k))(q:c∣x)(r:c∣y)(s:x/c<=h):(x/c,y/c)∈JM m n k h d:=by
 set j:=x/c;set i:=y/c;have v:j*c=x:=Wn q;have w:i*c=y:=Wn r;have a0:=UR (QY f);have a1:=UR t;have a4:1<=i:=(by by_contra a9;have:=Wv (O:¬ 0< i);rw[this,Un]at w;omega);have P:i<j:=WM (a:=c) (by rw[w,v];omega);have Q:i*m<j*(n+k):=WM (a:=c) (by
  rw[show i*m*c=y*m by rw[<-w];ring,show j*(n+k)*c=(n+k)*x by rw[<-v];ring];exact Yp (I m a1.2) (Wa a0.1 O))
 have W:j*n< i*(m+k):=WM (a:=c) (by
  rw[show j*n*c=x*n by rw[<-v];ring,show i*(m+k)*c=(m+k)*y by rw[<-w];ring];exact Yp (I n a0.2) (Wa a1.1 O))
 refine UM ⟨by simp only[JK,Y2,Y3,Y4];exact ⟨⟨⟨O,s⟩,⟨a4,O⟩⟩,P,Q,W⟩,?_⟩;by_contra aa;set g:=WR j i;have a5:0<g:=WK i O;set a:=j/g;set b:=i/g;have z:g*a=j:=Wl (WO j i);have H:g*b=i:=Wl (W2 j i);have a6:1<=b:=(by by_contra a9;have:=Wv (O:¬ 0<b);rw[this,Uq]at H;omega);have a3:b<a:=Wb (a:=g) (by rw[H,z];exact P);have X:b*m<a*(n+k):=Wb (a:=g) (by
  rw[show g*(b*m)=i*m by rw[<-H];ring,show g*(a*(n+k))=j*(n+k) by rw[<-z];ring];exact Q)
 have Y:a*n<b*(m+k):=Wb (a:=g) (by
  rw[show g*(a*n)=j*n by rw[<-z];ring,show g*(b*(m+k))=i*(m+k) by rw[<-H];ring];exact W)
 have a2:VZ m n k e d a b:=Yf ⟨a6,a3,O,WI a5,X,Y⟩;have N:∃a' b',VZ m n k e d a' b'/\b'*m<a'*(n+k)/\a'*n<b'*(m+k):=⟨a,b,a2,X,Y⟩;obtain ⟨ab,a8,_,_⟩:=Yb N;have a7:a=Vb m n k e d:=(by rw[show Vb m n k e d=Classical.choose N by unfold Vb;exact Ua N];exact (Bi l o p a2 a8).1);exact QZ O f (a7 ▸ dvd_trans ⟨g,by rw[Yt,z]⟩ ⟨c,by rw[v]⟩)
private lemma Vd {m n k c d P H p x y:Nat}(f:c^2<2*(k+1)*(n+k/2))(i:2*d*c<=n+k/2)(j:4*d^2*k<=n+k/2)(g:n+k<=m)(l:P<=c)(o:2*H*(k+1)<=P)(q:P<p)(h:∃a b,VY (m+k/2) (n+k/2) P H a b)(e:x∈S m k (Vb m n k c d))(r:y∈Ioc n (n+k))(s:p∣x)(t:p∣y):False:=by
 obtain ⟨a,b,z⟩:=h;have N:=UR (QY e);have Q:=UR r;have Y:VY (m+k/2) (n+k/2) P (P/(2*(k+1))) a b:=⟨z.1,z.2.1,U z.2.2.1 ((V9 O).mpr K),z.2.2.2.1,z.2.2.2.2⟩;have w:=J0 z o g q (u:=x-m) (v:=y-n)
  O O O O (by rwa[Wu (L N.1)]) (by rwa[Wu (L Q.1)])
 rw[Wu (L N.1),Wu (L Q.1)]at w;have a1:b*m<a*(n+k):=Yq (Wa N.1 (by have:=z.1;omega)) (by rw[w.2.2.2];exact T a Q.2);have a2:a*n<b*(m+k):=Yq (Wa Q.1 (by have:=w.2.2.1;omega)) (by rw[<-w.2.2.2];exact T b N.2);have X:VZ m n k c d a b:=Ye ⟨P,l,Y⟩;have W:∃a' b',VZ m n k c d a' b'/\b'*m<a'*(n+k)/\a'*n<b'*(m+k):=⟨a,b,X,a1,a2⟩;obtain ⟨a4,a3,_,_⟩:=Yb W;have a0:a=Vb m n k c d:=(by rw[show Vb m n k c d=Classical.choose W by unfold Vb;exact Ua W];exact (Bi f i j X a3).1);rw[a0]at w;exact QZ w.2.2.1 e w.1
private lemma Ve {s0:Ba Nat}{b0 d:Nat}(b:1<=d)(a:∀p∈s0,1<=p/\p^d<=b0):(s0.card:Z)<=(b0:Z)^((1:Z)/(d:Z)):=by
 have g:(0:Z)<(d:Z):=U2;have f:s0⊆Icc 1 ⌊(b0:Z)^((1:Z)/(d:Z))⌋₊:=λp i=>by
  have c:=a p i;have e:=Xe G (by exact_mod_cast c.2:(p:Z)^d<=(b0:Z)) (G:(0:Z)<=1/(d:Z));rw[<-Xf (p:Z) d,<-Xh (WA p),mul_one_div_cancel (Yx g),Real.rpow_one]at e;exact UQ ⟨c.1,Nat.le_floor e⟩
 have h:s0.card<=⌊(b0:Z)^((1:Z)/(d:Z))⌋₊:=(by simpa[Wz] using YS f);exact U (by exact_mod_cast h) (Nat.floor_le G)
private lemma Vf {m n k b:Nat}{s0:Ba Nat}(c:lI m k=lI n k)(a:s0⊆((S m k b).lcm id).primeFactors):let N:=(S m k b).lcm id;∑p∈s0,log ((p^(N.factorization p):Nat):Z)<=(s0.card:Z)*log ((m+k:Nat):Z):=by rw[<-YQ,<-YO];refine YK λp d=>?_;have e:=Q5 c (a d);exact Xj (by exact_mod_cast V6 (Wx (a d)).pos) (by exact_mod_cast e.2.2)
private lemma bAq {N Q:Nat}(_hN:0<N)(hQ:1<=Q):∑p∈N.primeFactors.filter (λp=>p^(N.factorization p)<=Q/\2<=N.factorization p),log ((p^(N.factorization p):Nat):Z)<=4*log 2*(Bc Q:Z)+(Q:Z)^((1:Z)/3)*log (Q:Z):=by
 let c:=N.factorization;let x:=N.primeFactors;set k:=x.filter (λp=>p^(c p)<=Q/\2<=c p);set f:=k.filter (λp=>p^3<=Q);set b:=k.filter (λp=>¬ p^3<=Q);have P:∑p∈b,log ((p^(c p):Nat):Z)<=4*log 2*(Bc Q:Z):=by
  have e:∀p∈b,p.Prime:=λp a=>Wx (B (B a).1).1;have n:∀p∈b,c p=2:=λp a=>by
   have u:=B a;have j:=B u.1;by_contra X;have:=V5 (e p a).pos (O:3<=c p);omega
  have l:0<∏p∈b,p:=YX λp a=>(e p a).pos;have s:(∏p∈b,p)∣Ln (Bc Q):=by
   refine Jm l (Ji _) λq h=>?_;rw[Jo (λp a=>(e p a).pos),Jv h];have m:∀i:Ba Nat,i⊆b->q ∉ i->∑p∈i,p.factorization q=0:=λi y w=>
    Uy λp a=>WX λz=>w (((WY h (e p (y a))).mp z).symm ▸ a)
   by_cases g:q∈b
   ·rw[<-UD b _ g,m _ (erase_subset q b) (notMem_erase q b),Y8,h.factorization_self];have W:q^2<=Q:=(by have:=(B (B g).1).2.1;rwa[n q g]at this);exact Wi h.one_lt (by simpa using WG.mpr (by rwa[<-sq]))
   ·rw[m b Subset.rfl g];exact W4 _
  have v:(∏p∈b,p)^2<=2^(4*Bc Q):=U (V4 (U (Wg (Ji _) s) (Bh _)) 2) (UL (by rw[(D:(4:Nat)=2^2),<-Yv,<-Yv];congr 1;ring))
  have o:∑p∈b,log ((p^(c p):Nat):Z)=log (((∏p∈b,p)^2:Nat):Z):=(by rw[U1 λp a=>by rw[n p a],<-prod_pow,W7,Xx];exact λp a=>Yx (by exact_mod_cast V6 (e p a).pos));rw[o]
  calc _<=log (((2^(4*Bc Q):Nat):Z)):=Xj (by exact_mod_cast V6 l) (by exact_mod_cast v)
   _=4*log 2*(Bc Q:Z):=by rw[WC,WD,Xl];push_cast;ring
 have H:∑p∈f,log ((p^(c p):Nat):Z)<=(Q:Z)^(1/3:Z)*log (Q:Z):=by
  have r:(f.card:Z)<=(Q:Z)^(1/3:Z):=(by simpa using Ve (s0:=f) (b0:=Q) (d:=3) D λp a=>⟨(Wx (B (B a).1).1).pos,(B a).2⟩);have t:∑p∈f,log ((p^(c p):Nat):Z)<=(f.card:Z)*log (Q:Z):=by
   rw[<-YQ,<-YO];exact YK λp a=>by
    have j:=B (B a).1;exact Xj (by exact_mod_cast V6 (Wx j.1).pos) (by exact_mod_cast j.2.1)
  exact U t (Yh r (U6 hQ))
 rw[<-A1 k (λp=>p^3<=Q)];linarith
private lemma bQb {m n k z0 z1 Y Q:Nat}(z2:z0^2<2*(k+1)*(n+k/2))(z3:2*z1*z0<=n+k/2)(z4:4*z1^2*k<=n+k/2)(hm:1<=m)(z5:n+k<=m)(z6:k^2<4*m)(hA:1<=z1)(hQ:1<=Q)(z7:lI m k=lI n k):let N:=(S m k (Vb m n k z0 z1)).lcm id;∑p∈N.primeFactors.filter (λp=>Y<p^(N.factorization p)/\2<=N.factorization p),log ((p^(N.factorization p):Nat):Z)<=4*log 2*(Bc Q:Z)+(Q:Z)^((1:Z)/3)*log (Q:Z)+(3*(4*(k:Z)*(((m+k)/Q:Nat):Z)^2/(m:Z)+2*(((m+k)/Q:Nat):Z)/(z1:Z))+((m+k:Nat):Z)^((1:Z)/5))*log ((m+k:Nat):Z):=by
 classical
 set az:=Vb m n k z0 z1;set N:=(S m k az).lcm id;let a:=N.factorization;let X:=N.primeFactors;have ao:0<N:=Je λ_ b1=>Jc (QY b1);set v:=X.filter (λp=>Y<p^(a p)/\2<=a p);set av:=v.filter (λp=>p^(a p)<=Q);set l:=v.filter (λp=>¬ p^(a p)<=Q);have b4:∑p∈av,log ((p^(a p):Nat):Z)<=4*log 2*(Bc Q:Z)+(Q:Z)^(1/3:Z)*log (Q:Z):=U (YT (λp i=>by have ag:=B i;have ah:=B ag.1;exact UM ⟨ah.1,ag.2,ah.2.2⟩) λp i _=>Xk (by exact_mod_cast V6 (Wx (B i).1).pos)) (bAq ao hQ)
 set o:=l.filter (λp=>a p<=4);set w:=l.filter (λp=>¬ a p<=4);set g:=(m+k)/Q;have ak:o.card<=3*(JM m n k g z1).card:=by
  let b:Nat->Nat:=λp=>if h:p∈X then Classical.choose (Q5 z7 h).1 else 0;let a9:Nat->Nat:=λp=>if h:p∈X then Classical.choose (Q5 z7 h).2.1 else 0;let W:Nat->(Nat×Nat)×Nat:=λp=>((b p/p^(a p),a9 p/p^(a p)),a p);set af:Ba ((Nat×Nat)×Nat):=JM m n k g z1×ˢIcc 2 4;have ap:Yc W (o:Set Nat) (af:Set ((Nat×Nat)×Nat)):=λp i=>by
   have a3:=B i;have ar:=B a3.1;have e:=B ar.1;have u:=Q5 z7 e.1;have t:=Yb u.1;have a1:=Yb u.2.1;have x:b p=Classical.choose u.1:=Ua e.1;have a4:a9 p=Classical.choose u.2.1:=Ua e.1;set ai:=p^(a p);have as:b p/ai<=g:=(by rw[x];apply (V9 O).mpr;exact U (T _ (O:Q<=ai)) (by rw[Wn t.2];exact (UR (QY t.1)).2));exact mem_coe.mpr (UO ⟨Vc z2 z3 z4 z5 (V6 (Wx e.1).pos) (x ▸ t.1) (a4 ▸ a1.1) (x ▸ t.2) (a4 ▸ a1.2) as,UQ ⟨e.2.2,a3.2⟩⟩)
  have aq:InjOn W (o:Set Nat):=λc ax f ay aa=>by
   by_contra aw;have q:=B (B (B ax).1).1;have y:=B (B (B ay).1).1;have H:=Q5 z7 q.1;have P:=Q5 z7 y.1;have ab:=Yb H.1;have ac:=Yb P.1;have a2:b c=Classical.choose H.1:=Ua q.1;have an:b f=Classical.choose P.1:=Ua y.1;have a5:a c=a f:=YE snd aa;have a6:b c/c^(a c)=b f/f^(a f):=YE (λz=>z.1.1) aa;set r:=a c;set j:=b c/c^r;have b7:=UR (QY ab.1);have b8:=UR (QY ac.1);have au:j*c^r=Classical.choose H.1:=(by rw[<-a2];exact Wn (a2 ▸ ab.2));have ba:j*f^r=Classical.choose P.1:=(by rw[show j=b f/f^r by rw[<-a5]at a6;exact a6,an];exact Wn (by simpa[a5] using ac.2));have ad:1<=j:=(by by_contra bb;have:=Wv (O:¬ 0<j);rw[this,Un]at au;omega);have al:=(Wx q.1).pos;have am:=(Wx y.1).pos;rcases Ut aw with hlt|hgt
   ·exact Bj z6 ad q.2.2 al hlt O O
   ·exact Bj z6 ad q.2.2 am hgt O O
  have a7:=YU W ap aq;dsimp[af]at a7;rw[card_product,Wz]at a7;omega
 have b2:(w.card:Z)<=((m+k:Nat):Z)^(1/5:Z):=by
  simpa using Ve (s0:=w) (b0:=m+k) (d:=5) D λp i=>by
   have a8:=B i;have e:=B (B a8.1).1;have ae:=Wx e.1;exact ⟨ae.pos,U (V5 ae.pos (by dsimp[a,N]at a8;omega:5<=_)) (Q5 z7 e.1).2.2⟩
 have b3:∑p∈l,log ((p^(a p):Nat):Z)<=(3*(4*(k:Z)*(g:Z)^2/(m:Z)+2*(g:Z)/(z1:Z))+((m+k:Nat):Z)^(1/5:Z))*log ((m+k:Nat):Z):=(by have aj:=Vf (s0:=l) z7 (Subset.trans (Up _ _) (Up _ _));have b9:=JU (m:=m) (n:=n) (k:=k) (Jp:=g) (Ap:=z1) hm O hA;have b5:(l.card:Z)=(o.card:Z)+(w.card:Z):=(by have:=A8 (s:=l) (p:=λp=>a p<=4);exact_mod_cast this.symm);have b6:(o.card:Z)<=3*((JM m n k g z1).card:Z):=(by exact_mod_cast ak);exact U aj (Yh K (Xk (by exact_mod_cast (O:1<=m+k)))));change ∑p∈v,log ((p^(a p):Nat):Z)<=_;rw[<-A1 v (λp=>p^(a p)<=Q)];linarith
private lemma Vg {m n k f g Y z0:Nat}(l:f^2<2*(k+1)*(n+k/2))(q:2*g*f<=n+k/2)(r:4*g^2*k<=n+k/2)(z:1<=k)(h:n+k<=m)(t:1<=z0)(w:10*z0<=Y)(H:Y<=f)(o:f<2*(n+k/2))(i:lI m k=lI n k)(j:∀s∈R (F (f/Y)+1),1<=min (2^s*Y/(2*(k+1))) (Bc (2^s*Y*(F k)^4/k))):let N:=(S m k (Vb m n k f g)).lcm id;∑p∈N.primeFactors.filter (λp=>Y<p/\p<=f/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z)<=∑s∈R (F (f/Y)+1),(let c:=2^s*Y;let e:=min (c/(2*(k+1))) (Bc (c*(F k)^4/k));((if c^2<2*z0*(n+k/2) then ((totient z0:Z)/(z0:Z))*(431/16+16*log (e:Z))*(c:Z)/(e:Z)^2 else ((totient z0:Z)/(z0:Z))*(317/8+48*log (e:Z))*(c:Z)/(e:Z)^2)+(25/16:Z)*(totient z0:Z)/(e:Z)^2+644*(totient z0:Z)*min (sqrt (2*(e:Z)*((m+k:Nat):Z)/(c:Z))) ((2*(e:Z)*((m+k:Nat):Z)/(z0:Z))^(1/6:Z)*((c:Z)/(z0:Z))^(1/3:Z)))*log ((2*c:Nat):Z)):=by
 set az:=Vb m n k f g;set N:=(S m k az).lcm id;let a1:=N.factorization;set ae:=N.primeFactors.filter (λp=>Y<p/\p<=f/\a1 p=1);set af:=F (f/Y);let W:Nat->Ba Nat:=λs=>ae.filter (λp=>2^s*Y<p/\p<=2*(2^s*Y));have ai:ae⊆(R (af+1)).biUnion W:=λp Q=>by
  have P:=(B Q).2;set s:=F ((p-1)/Y);have:1<=(p-1)/Y:=(V9 O).mpr O;have:s<=af:=Ws (Wo O);have:2^s*Y<=p-1:=(V9 O).mp (Bd O);have:(p-1)/Y<2^(s+1):=Be _;have:p-1<2^(s+1)*Y:=(by have ax:=Wd (p-1) (O:0<Y);have ay:=Yq ax (T Y (O:(p-1)/Y+1<=2^(s+1)));nlinarith);have:2^(s+1)*Y=2*(2^s*Y):=(by rw[Ug];ring);exact mem_biUnion.mpr ⟨s,UY O,UM ⟨Q,O,O⟩⟩
 have a9:∀p,0<=log ((p^(a1 p):Nat):Z):=λp=>by
  by_cases b0:p^(a1 p)=0;simp[b0]
  exact Xk (by exact_mod_cast (O:1<=p^(a1 p)))
 refine U (YT ai λp _ _=>a9 p) (U (JO _ _ _ a9) (YK λs ag=>?_))
 dsimp only;set c:=2^s*Y;set e:=min (c/(2*(k+1))) (Bc (c*(F k)^4/k));have a7:1<=e:=j s ag;have an:10*z0<=c:=U w (WL Y (V6 D));have a5:c<=f:=by
  have ar:2^s<=f/Y:=U (V5 D (by have:=UX ag;omega)) (Bd (by have:1<=f/Y:=(V9 O).mpr O;omega))
  exact U (I Y ar) (by rw[Yt];exact V8 f Y)
 have aa:2*e*(k+1)<=c:=(by have ay:2*(k+1)*e<=c:=U (T _ (UH _ _)) (V8 _ _);linarith);have a6:0<=log ((2*c:Nat):Z):=Xk (by exact_mod_cast (O:1<=2*c));by_cases a8:∃a b,VY (m+k/2) (n+k/2) c e a b
 ·have aj:W s=∅:=by ext p;simp only[Uu,Uv];intro Q;have P:=B Q;have a2:=B P.1;have X:=Q5 i a2.1;obtain ⟨x,a3,ac⟩:=X.1;obtain ⟨y,a4,ad⟩:=X.2.1;rw[a2.2.2.2,Ue]at ac ad;exact Vd l q r h a5 aa P.2.1 a8 a3 a4 ac ad
  rw[aj,Uh];have:=U6 a7;have ak:0<=if c^2<2*z0*(n+k/2) then ((totient z0:Z)/(z0:Z))*(431/16+16*log (e:Z))*(c:Z)/(e:Z)^2
   else ((totient z0:Z)/(z0:Z))*(317/8+48*log (e:Z))*(c:Z)/(e:Z)^2:=by split_ifs <;> positivity
  exact Ub (add_nonneg (add_nonneg ak G) (Ub G (le_min (Xo _) G))) a6
 ·have ah:W s⊆VX c z0:=λp Q=>by
   have P:=B Q;have a2:=B P.1;have ao:Coprime z0 p:=(by rw[Nat.coprime_comm,(Wx a2.1).coprime_iff_not_dvd];exact λaq=>by have:=Wg O aq;omega);exact UM ⟨US P.2,ao⟩
  have ap:∀d∈W s,(∃u∈Icc 1 k,d∣m+u)/\(∃v∈Icc 1 k,d∣n+v):=λd b1=>by
   have ab:=B (B b1).1;have X:=Q5 i ab.1;obtain ⟨x,a3,av⟩:=X.1;obtain ⟨y,a4,aw⟩:=X.2.1;rw[ab.2.2.2,Ue]at av aw;have as:=UR (QY a3);have au:=UR a4;exact ⟨⟨x-m,UQ ⟨O,O⟩,by rwa[Wu (L as.1)]⟩,⟨y-n,UQ ⟨O,O⟩,by rwa[Wu (L au.1)]⟩⟩
  have al:=Va z t an a7 aa h (Yp a5 o) a8 ah ap;have am:∑p∈W s,log ((p^(a1 p):Nat):Z)<=((W s).card:Z)*log ((2*c:Nat):Z):=by
   rw[<-YQ,<-YO];exact YK λp Q=>by
    have P:=B Q;rw[(B P.1).2.2.2,Ue];exact Xj (by exact_mod_cast (O:0<p)) (by exact_mod_cast P.2.2)
  exact U am (Yh al a6)
private lemma Vh {p:Nat} (a:p.Prime) (b:5<p):p % 6=1\/p % 6=5:=by
 have:p % 2≠0:=λh=>by rcases (Nat.dvd_prime a).mp (Nat.dvd_of_mod_eq_zero h) with h1|h2 <;> omega
 have:p % 3≠0:=λh=>by rcases (Nat.dvd_prime a).mp (Nat.dvd_of_mod_eq_zero h) with h1|h2 <;> omega
 omega
private lemma Vi {m n k b a:Nat}(e:b^2<2*(k+1)*(n+k/2))(l:2*a*b<=n+k/2)(o:4*a^2*k<=n+k/2)(r:1<=m)(i:n+k<=m)(v:2<=k)(u:1<=a)(w:5<=b)(d:lI m k=lI n k):let N:=(S m k (Vb m n k b a)).lcm id;∑p∈N.primeFactors.filter (λp=>b<p/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z)<=(((2/3:Z)*((k:Z)^3/(m:Z)+(k:Z)/(a:Z))*(1+log (k:Z))+3*((k:Z)^3/(m:Z)+(k:Z)/(a:Z)))+(4*(k:Z)*(((m+k)/b:Nat):Z)^2/(m:Z)+2*(((m+k)/b:Nat):Z)/(a:Z)))*log ((m+k:Nat):Z):=by
 classical
 set ai:=Vb m n k b a;set N:=(S m k ai).lcm id;let a9:=N.primeFactors;set a2:=a9.filter (λp=>b<p/\N.factorization p=1);let W:Nat->Nat:=λp=>if h:p∈a9 then Classical.choose (Q5 d h).1 else 0;let a4:Nat->Nat:=λp=>if h:p∈a9 then Classical.choose (Q5 d h).2.1 else 0;let z:Nat->Nat×Nat:=λp=>(W p/p,a4 p/p);set Y:=a2.filter (λp=>(z p).1<=k/2);set a5:=a2.filter (λp=>¬ (z p).1<=k/2);have a3:∀p∈a2,W p∈S m k ai/\a4 p∈Ioc n (n+k)/\p∣W p/\p∣a4 p:=λp a1=>by
  have H:=B a1;have y:=Q5 d H.1;have ag:=Yb y.1;have ah:=Yb y.2.1;have aa:W p=Classical.choose y.1:=Ua H.1;have ab:a4 p=Classical.choose y.2.1:=Ua H.1;have au:p∣Classical.choose y.1:=by convert ag.2 using 1;dsimp[N]at H;rw[H.2.2,Ue]
  have av:p∣Classical.choose y.2.1:=by convert ah.2 using 1;dsimp[N]at H;rw[H.2.2,Ue]
  exact ⟨aa ▸ ag.1,ab ▸ ah.1,aa ▸ au,ab ▸ av⟩
 set aj:Z:=(k:Z)^3/(m:Z)+(k:Z)/(a:Z);have b3:(Y.card:Z)<=(2/3:Z)*aj*(1+log (k:Z))+3*aj:=by
  have an:=YV (s:=Y) (t:=JM m n k (k/2) a) (g:=z) (f:=λ_=>(1:Z)) (λp a1=>by have P:=B a1;have H:=B P.1;have y:=a3 p P.1;exact Vc e l o i O y.1 y.2.1 y.2.2.1 y.2.2.2 P.2)
  rw[show (Y.card:Z)=∑q∈JM m n k (k/2) a,((Y.filter (λp=>z p=q)).card:Z) by simpa using an.symm];refine U (YK λq b2=>?_) (JX r O v u);have a8:0<q.1:=(by have:=UP (UN (B (B b2).1).1).1;omega);have ao:Y.filter (λp=>z p=q)⊆(Ioc (m/q.1) ((m+k)/q.1)).filter (λx=>x % 6=1\/x % 6=5):=λp a1=>by
   have P:=B a1;have H:=B (B P.1).1;have y:=a3 p (B P.1).1;have ba:q.1*p=W p:=(by rw[<-YE fst P.2];exact Wn y.2.2.1);have bb:=UR (QY y.1);exact UM ⟨US ⟨Wb (Yp (V8 m q.1) O),(V9 a8).mpr (by rw[Yt];omega)⟩,Vh (Wx H.1) O⟩
  have al:(m+k)/q.1-m/q.1<=k/q.1+1:=(by have:=Jy (s:=m) (O:1<=k) a8;have:=Wo (c:=q.1) (O:k-1<=k);omega);have ak:(Y.filter (λp=>z p=q)).card<=2*((k/q.1+1)/6+1):=U (U (YS ao) (JW _ _)) (T 2 (Nat.add_le_add_right (Wo al) 1));have b0:((Y.filter (λp=>z p=q)).card:Z)<=2*((((k/q.1+1)/6:Nat):Z)+1):=(by exact_mod_cast ak);have a6:(((k/q.1+1)/6:Nat):Z)<=((k/q.1+1:Nat):Z)/6:=(by rw[Yl V];exact_mod_cast (show ((k/q.1+1)/6)*6<=k/q.1+1 by rw[Yt];exact V8 _ 6));have b1:((k/q.1:Nat):Z)<=(k:Z)/(q.1:Z):=(by rw[Yl (by exact_mod_cast a8)];exact_mod_cast (show (k/q.1)*q.1<=k by rw[Yt];exact V8 k q.1));push_cast at a6;linarith[b0,a6,b1,(E:(k:Z)/(3*(q.1:Z))=((k:Z)/(q.1:Z))/3)]
 set a7:=(m+k)/b;have b4:(a5.card:Z)<=4*(k:Z)*(a7:Z)^2/(m:Z)+2*(a7:Z)/(a:Z):=by
  have am:Yc z (a5:Set Nat) (JM m n k a7 a:Set (Nat×Nat)):=λp a1=>by
   have P:=B a1;have H:=B P.1;have y:=a3 p P.1;have aw:W p/p<=a7:=(V9 O).mpr (U (T _ (L H.2.1)) (by rw[Wn y.2.2.1];exact (UR (QY y.1)).2))
   exact Vc e l o i O y.1 y.2.1 y.2.2.1 y.2.2.2 aw
  have ap:InjOn z (a5:Set Nat):=λX ay Q az as=>by
   by_contra ax;have ac:=B ay;have aq:=B ac.1;have ae:=a3 X ac.1;have ad:=B az;have ar:=B ad.1;have af:=a3 Q ad.1;set j:=(z X).1;have bc:j*X=W X:=Wn ae.2.2.1;have bd:j*Q=W Q:=(by rw[show j=W Q/Q from YE fst as];exact Wn af.2.2.1);have b8:=UR (QY ae.1);have b9:=UR (QY af.1);have b6:X % 2=1:=by rcases (Wx aq.1).eq_two_or_odd with a6|h;omega;exact h
   have b7:Q % 2=1:=by rcases (Wx ar.1).eq_two_or_odd with a6|h;omega;exact h
   rcases Ut ax with hlt|hgt
   ·have:j*X+2*j<=j*Q:=(by nlinarith only[(O:X+2<=Q)]);omega
   ·have:j*Q+2*j<=j*X:=(by nlinarith only[(O:Q+2<=X)]);omega
  exact U (by exact_mod_cast YU z am ap) (JU r O u)
 have b5:(a2.card:Z)=(Y.card:Z)+(a5.card:Z):=(by have:=A8 (s:=a2) (p:=λp=>(z p).1<=k/2);exact_mod_cast this.symm);exact U (Vf (s0:=a2) d (Up _ _)) (Yh K (Xk (by exact_mod_cast (O:1<=m+k))))
private def Kv:Nat:=2^2048
private def V0:Nat:=30030
private lemma Vj:totient V0=5760:=by have d:V0=30*77*13:=rfl;rw[d,Nat.totient_mul (D:Coprime (30*77) 13),Nat.totient_mul (D:Coprime 30 77)];have a:totient 30=8:=D;have b:totient 77=60:=D;have c:totient 13=12:=D;rw[a,b,c]
private def M (k:Nat):Nat:=(k*F k)/4
private def J (n k:Nat):Nat:=Bc n*(F k)^2
private def Vk (n k:Nat):Nat:=min ((n+k/2)/(2*J n k)) (Bc ((n+k/2)/(4*k)))
private def Vl (k s:Nat):Nat:=2^s*M k
private def Vm (k s:Nat):Nat:=Vl k s/(2*(k+1))
private def Vn (k s:Nat):Nat:=Bc (Vl k s*(F k)^4/k)
private def Vo (k s:Nat):Nat:=min (Vm k s) (Vn k s)
private lemma Vp {a b d:Nat} (c:d≠0) (h:a^d<=b^d):a<=b:=by by_contra e;exact Ww.mpr h (Nat.pow_lt_pow_left (Nat.lt_of_not_ge e) c)
private lemma Vq {a b:Z} {d:Nat} (c:0<=b) (e:d≠0) (h:a^d<=b^d):a<=b:=by by_contra f;exact not_lt.mpr h (pow_lt_pow_left₀ (lt_of_not_ge f) c e)
private lemma Vr {a:Nat} (b:2048<=a):170*(F a+1)<=a:=by
 have c:11<=F a:=Bf b;have e:∀t,11<=t->170*(t+1)<=2^t:=by
  intro t f;obtain ⟨d,rfl⟩:=WS f
  induction d with
  | zero=>decide
  | succ d ih=>
   have g:=ih O;have:170<=2^(11+d):=U (D:170<=2^11) (V5 D O);rw[(O:11+(d+1)=(11+d)+1),Uf];omega
 exact U (e (F a) c) (Bd O)
private lemma Vs {a:Nat} (b:2048<=a):a<=2^(a/170):=by
 have c:=Vr b;exact U (L (Be a)) (V5 D ((V9 D).mpr O))
private lemma Vt {k:Nat}(c:2048<=F k)(b a:Nat)(d:b+(F k/170)*a<=F k):2^b*(F k)^a<=k:=by
 set e:=F k;have f:2^e<=k:=Bd (by intro h;simp[e,h]at c);have g:e^a<=2^((e/170)*a):=(by rw[Yv];exact V4 (Vs c) a);exact U (T _ g) (by rw[<-Yw];exact U (V5 D d) f)
private lemma Vu {k:Nat} (a:2048<=F k) (b:Nat) (c:b<=2048):2^b<=k:=by simpa using Vt a b 0 O
private lemma Vv {a:Z}(c:2048<=a)(e:Nat)(b:2<=e):log ((2:Z)^e*(a/2048))<=((e:Z)*log 2/2048)*a:=by set t:Z:=a/2048;have h:1<=t:=(by dsimp[t];rw[one_le_div V];linarith);have d:0<t:=K;have f:(69/100:Z)<=log 2:=U V (L Real.log_two_gt_d9);have g:1<=(e:Z)*log 2:=(by nlinarith only[show (2:Z)<=(e:Z) by exact_mod_cast b,f]);rw[Xw G (Yx d),Xl,show ((e:Z)*log 2/2048)*a=(e:Z)*log 2*t by dsimp[t];ring];nlinarith only[Real.log_le_sub_one_of_pos d,h,g]
private lemma Vw {a b c:Z}(d:0<=a)(e:0<=b)(f:0<=c)(N:Nat):∑s∈R N,(a+b*(s:Z))*(c+(s:Z))*((2:Z)^s)⁻¹<=2*(a*c)+2*(a+b*c)+6*b:=by have g:∑s∈R N,(a+b*(s:Z))*(c+(s:Z))*((2:Z)^s)⁻¹ =(a*c)*∑s∈R N,((2:Z)^s)⁻¹+(a+b*c)*∑s∈R N,(s:Z)*((2:Z)^s)⁻¹ +b*∑s∈R N,(s:Z)^2*((2:Z)^s)⁻¹:=(by rw[YP,YP,YP,<-YM,<-YM];exact U1 λs _=>E);rw[g];have h:=Yg (QT N) (Ub d f);have i:=Yg (QU N) (U7:0<=a+b*c);have j:=Yg (QV N) e;linarith
private lemma Vx {b a c:Z}(e:0<=b)(d:0<=a)(g:0<=c)(N:Nat):∑s∈(R N).filter (λs=>6<=s),(b+a*(s:Z))*(c+(s:Z))*((2:Z)^s)⁻¹<=(1/32:Z)*(b*c)+(7/32:Z)*(b+a*c)+(51/32:Z)*a:=by
 have i:(R N).filter (λs=>6<=s)⊆(R N).image (λt:Nat=>t+6):=λs k=>by
  have j:=B k;have:=UX j.1;exact A7.mpr ⟨s-6,UY O,O⟩
 calc _<=∑s∈(R N).image (λt:Nat=>t+6),(b+a*(s:Z))*(c+(s:Z))*((2:Z)^s)⁻¹:=YT i λ_ _ _=>G
  _=∑t∈R N,(b+a*((t+6:Nat):Z))*(c+((t+6:Nat):Z))*((2:Z)^(t+6))⁻¹:=Y0 (f:=λs:Nat=>(b+a*(s:Z))*(c+(s:Z))*((2:Z)^s)⁻¹) (λ_ _ _ _ h=>O)
  _=(1/64:Z)*∑t∈R N,((b+6*a)+a*(t:Z))*((c+6)+(t:Z))*((2:Z)^t)⁻¹:=by rw[YP];exact U1 λt _=>by push_cast;rw[Yw];ring
  _<=(1/64:Z)*(2*((b+6*a)*(c+6))+2*((b+6*a)+a*(c+6))+6*a):=Yg (Vw K d K N) V
  _=(1/32:Z)*(b*c)+(7/32:Z)*(b+a*c)+(51/32:Z)*a:=E
private structure Vy (m n k:Nat):Prop where
 Za:Kv<=k
 Zb:n+k<=m
 Zc:k^2*(F k)^2<=50*m
 Ze:lI m k=lI n k
private structure Vz (m n k:Nat):Prop where
 Zg:2048<=F k
 Zh:0<k
 Zi:2^60<=k
 Zj:2^F k<=k
 Zk:k<2^(F k+1)
 Zl:1<=m
 Zm:0<n
 Zn:k^2<=m
 Zo:k^2<4*m
 Zp:m+k<=2*m
 Zq:100*(m+k)<=101*m
 Zr:m<=5*n
 Zs:k^2*(F k)^2<=250*n
 Zt:(J n k)^2<2*(k+1)*(n+k/2)
 Zu:2*Vk n k*J n k<=n+k/2
 Zv:4*(Vk n k)^2*k<=n+k/2
 Zw:10*V0<=M k
 Zx:M k<=J n k
 Zy:J n k<2*(n+k/2)
 Zz:5<=J n k
 ZA:10<=Vk n k
 ZB:m<=100*k*(Vk n k)^2
private lemma VA {m n k:Nat} (a:Vy m n k):Vz m n k:=by
 set b:=F k;have c:2048<=b:=Bf a.Za;have e:0<k:=WZ λa7=>by simp[b,a7]at c
 have Y:2^b<=k:=Bd (Wf e);have H:k<2^(b+1):=Be k;have g:2^60<=k:=Vu c 60 D;have p:b^4<=k:=(by simpa using Vt c 0 4 O);have i:k^2<=m:=(by have:50*k^2<=50*m:=U (by rw[Yt];exact T _ U7) a.Zc;omega);have r:1<=m:=(by have:=V6 e (n:=2);omega);have a8:100*k<=m:=U (I k (U (D:100<=2^60) g)) (by rw[<-sq];exact i);have aa:m+k<4*(n+k):=JE (U (D:2<=2^60) g) a.Zb a.Ze;have j:m<=5*n:=O;have N:k^2*b^2<=250*n:=U a.Zc O;have l:0<n:=(by have:=V7 (V6 e (n:=2)) (V6 (O:0<b) (n:=2));omega);have w:(Bc n)^2<=n:=(by rw[sq];exact WF n);have t:(J n k)^2<=n*b^4:=(by unfold J;rw[Y9,<-Yv];exact I _ w);have v:(J n k)^2<2*(k+1)*(n+k/2):=Yp (U t (T n p)) (Yq (by nlinarith only[l,e]:n*k<2*k*n) (V3 O O))
 have a0:2*Vk n k*J n k<=n+k/2:=(by rw[(E:2*Vk n k*J n k=(2*J n k)*Vk n k)];exact U (T _ (UH _ _)) (V8 _ _));have a3:4*(Vk n k)^2*k<=n+k/2:=by
  rw[(E:4*(Vk n k)^2*k=(4*k)*(Vk n k)^2)];exact U (T _ (U (V4 (UI _ _) 2) (by rw[sq];exact WF _))) (V8 _ _)
 have u:10*V0<=M k:=(by unfold M V0;have:100000<=k:=U (D:100000<=2^60) g;exact (V9 D).mpr (by nlinarith only[this,c]));have q:k*b/16<=Bc n:=WG.mpr (by
  have a5:(k*b/16)*16<=k*b:=(by rw[Yt];exact V8 _ _);have a6:(k*b/16)*(k*b/16)*256<=k^2*b^2:=by
   calc _=((k*b/16)*16)^2:=E
    _<=(k*b)^2:=V4 a5 2
    _=k^2*b^2:=E
  omega)
 have a4:M k<=J n k:=(by have a9:1<=k*b/16:=(V9 D).mpr (by nlinarith only[c,e]);have ab:=Wd (k*b) (D:0<16);have h:4*M k<=k*b:=V8 (k*b) 4;have a6:4*M k<=4*(k*b/16*b^2):=(by have:4*M k<=4*b^2*(k*b/16):=U O (I _ (by nlinarith only[c]:32<=4*b^2));linarith);exact U (O:M k<=k*b/16*b^2) (I (b^2) q));have y:5<=J n k:=(by unfold V0 at u;omega);have P:20*b^2<=Bc n:=U ((V9 D).mpr (by
  have Q:320*b<=k:=U (I b (D:320<=2^9)) (by simpa using Vt c 9 1 O);rw[(E:20*b^2*16=(320*b)*b)];exact I b Q)) q
 have X:J n k<2*(n+k/2):=(by have:J n k<=n:=U (by change Bc n*b^2<=Bc n*Bc n;exact T _ O) (WF n);omega);have z:10<=(n+k/2)/(2*J n k):=(V9 O).mpr (by
  rw[show 10*(2*J n k)=Bc n*(20*b^2) by unfold J;ring];exact U (T _ P) (U (WF n) (WN _ _)))
 have s:10<=Bc ((n+k/2)/(4*k)):=WG.mpr ((V9 O).mpr (by
  have:400*k*250<=k^2*b^2:=(by rw[(E:400*k*250=100000*k),(E:k^2*b^2=b^2*k^2)];exact V3 (by nlinarith only[c]) (Wp (D:2≠0) k));omega))
 have x:m<=100*k*(Vk n k)^2:=by
  unfold Vk;rcases min_cases ((n+k/2)/(2*J n k)) (Bc ((n+k/2)/(4*k))) with ⟨hmin,_⟩|⟨hmin,_⟩
  ·rw[hmin];set d:=(n+k/2)/(2*J n k)
   have h:n<=4*J n k*d:=(by have W:=Yp (WN n (k/2)) (Wd _ (O:0<2*J n k));exact U (L W) (by rw[(E:4*J n k*d=2*J n k*(2*d))];exact T _ O));have o:n<=16*b^4*d^2:=Wj (by
    calc n*n=n^2:=(sq n).symm
     _<=(4*J n k*d)^2:=V4 h 2
     _=16*(J n k)^2*d^2:=E
     _<=16*(n*b^4)*d^2:=I _ (T 16 t)
     _=n*(16*b^4*d^2):=E) l
   exact U j (U (T 5 o) (by rw[(E:5*(16*b^4*d^2)=(80*b^4)*d^2)];exact I _ (by nlinarith only[p])))
  ·rw[hmin];set f:=Bc ((n+k/2)/(4*k))
   have h:n<4*k*(f+1)^2:=Yp (WN _ _) (Yq (Wd (n+k/2) O) (T _ (by rw[sq];exact WH _)))
   have o:n<=16*k*f^2:=U (L h) (by rw[(E:16*k*f^2=4*k*(4*f^2))];exact T _ (by nlinarith only[s]))
   exact U j (U (T 5 o) (by rw[(E:5*(16*k*f^2)=80*k*f^2)];exact I _ O))
 exact ⟨c,e,g,Y,H,r,l,i,by nlinarith only[i,r],
  by omega,O,j,N,v,a0,a3,u,a4,X,y,le_min z s,x⟩
private lemma VB {m n k:Nat}(b:Vz m n k)(d:m<=k^4*(F k)^4):let a:=F k;let X:=50*k*m*a;let Q:=2^(F (X^2)/5);let c:=(m+k)/Q;Q^5<=X^2/\X^2<=32*Q^5/\log ((m+k:Nat):Z)<=(41/10:Z)*(a:Z)*log 2/\(Q:Z)^(1/3:Z)*log (Q:Z)<=(1/10000:Z)*(k:Z)*(a:Z)*log 2/\3*(2*(c:Z)/(Vk n k:Z))*log ((m+k:Nat):Z)<=(1/10000:Z)*(k:Z)*(a:Z)*log 2/\((m+k:Nat):Z)^(1/5:Z)*log ((m+k:Nat):Z)<=(1/10000:Z)*(k:Z)*(a:Z)*log 2:=by
 intro a X Q c;set p:=F (X^2);set q:=p/5;have t:1<=Q:=V6 D;have u:0<X:=V7 (V7 (V7 D b.Zh) b.Zl) (by have:=b.Zg;omega);have l:Q^5<=X^2:=(by dsimp[Q];rw[<-Yv,Yt];exact U (V5 D O) (Bd (Wf (V6 u))));have o:X^2<=32*Q^5:=by
  calc _<=2^(p+1):=L (Be (X^2))
   _<=2^(5*q+5):=V5 D (by dsimp[q];omega)
   _=32*(2^q)^5:=by rw[Yw,<-Yv,Yt q 5];ring
 set e:Z:=(1/10000:Z)*(k:Z)*(a:Z)*log 2;set f:Z:=log ((m+k:Nat):Z);have h:f<=(41/10:Z)*(a:Z)*log 2:=by
  have x:(m+k)^10<=2^(41*a):=by
   calc _<=(2*m)^10:=V4 b.Zp 10
    _=2^10*m^10:=Y9 2 m 10
    _<=2^10*(k^4*a^4)^10:=T _ (V4 d 10)
    _=2^10*k^40*a^40:=E
    _<=2^10*(2^(a+1))^40*(2^(a/170))^40:=V3 (T _ (V4 (L b.Zk) 40)) (V4 (Vs b.Zg) 40)
    _=2^(40*a+50+40*(a/170)):=by rw[<-Yv,<-Yv,<-Yw,<-Yw];congr 1;ring
    _<=2^(41*a):=V5 D (by have:=b.Zg;omega)
  have g:=Xj (by exact_mod_cast V6 (by have:=b.Zl;omega:0< m+k)) (by exact_mod_cast x:(((m+k)^10:Nat):Z)<=((2^(41*a):Nat):Z))
  rw[WC,Xl,WC,WD,Xl]at g;simp only[WB,WD]at g;dsimp[f];linarith
 have i:Q^5<=k^12:=by
  have y:50*a^5<=k:=U (I _ (D:50<=2^6)) (Vt b.Zg 6 5 (by have:=b.Zg;omega));have W:X<=k^6:=by
   calc X<=50*k*(k^4*a^4)*a:=I a (T _ d)
    _=(50*a^5)*k^5:=E
    _<=k*k^5:=I _ y
    _=k^6:=E
  exact U l (U (V4 W 2) (by rw[<-Yv]))
 have z:(Q:Z)^(1/3:Z)*log (Q:Z)<=e:=by
  have H:log (Q:Z)<=3*(a:Z)*log 2:=by
   have Y:q<=3*a:=by
    have g:2^(5*q)<=2^(15*a):=by
     calc _=Q^5:=by dsimp[Q];rw[<-Yv,Yt]
      _<=k^12:=i
      _<=(2^(a+1))^12:=V4 (L b.Zk) 12
      _=2^(12*a+12):=by rw[<-Yv];congr 1;ring
      _<=2^(15*a):=V5 D (by have:=b.Zg;omega)
    have a7:=(Nat.pow_le_pow_iff_right (D:1<2)).mp g;omega
   have N:log (Q:Z)=(q:Z)*log 2:=(by dsimp[Q];rw[WC,Xl,WD]);rw[N];exact Yh (by exact_mod_cast Y:(q:Z)<=3*(a:Z)) (Xk V)
  have:30000*(Q:Z)^(1/3:Z)<=(k:Z):=Vq (WA k) (D:15≠0) (by
   have a0:30000^15<=k^3:=U (D:30000^15<=2^240) (U (Vu b.Zg 240 D) (Wp (D:3≠0) k))
   have a2:((Q:Z)^(1/3:Z))^15=(Q:Z)^5:=(by rw[<-Xf _ 15,<-Xh (WA Q)];norm_num);rw[Y9,a2];exact U (Yo (by exact_mod_cast a0:(30000:Z)^15<=(k:Z)^3) (by exact_mod_cast i:(Q:Z)^5<=(k:Z)^12) G G) (UL E))
  calc _<=((k:Z)/30000)*(3*(a:Z)*log 2):=Yo K H (U6 t) G
   _=e:=by dsimp[e];ring
 have j:0<=f:=Xk (by exact_mod_cast (by have:=b.Zl;omega:1<=m+k));have r:3*(2*(c:Z)/(Vk n k:Z))*f<=e:=by
  have s:300000*c<=k*Vk n k:=Vp (D:10≠0) (Wj (by
   have a3:c*Q<=2*m:=U (by rw[Yt];exact V8 (m+k) Q) b.Zp;have v:1024*600000^10*100^5<=50^4*k^5:=U (D:1024*600000^10*100^5<=2^240) (U (Vu b.Zg 240 D) (U (Wp (D:5≠0) k) (WL _ D)))
   have a4:X^4<=1024*(Q^5)^2:=(by rw[(E:X^4=(X^2)^2),(E:1024*(Q^5)^2=(32*Q^5)^2)];exact V4 o 2);have a5:m^5<=(100*k)^5*(Vk n k)^10:=U (V4 b.ZB 5) (UL E)
   calc 1024*(Q^5)^2*(300000*c)^10=1024*300000^10*(c*Q)^10:=E
    _<=1024*300000^10*(2*m)^10:=T _ (V4 a3 10)
    _=1024*600000^10*m^5*m^5:=E
    _<=1024*600000^10*m^5*((100*k)^5*(Vk n k)^10):=T _ a5
    _=((1024*600000^10*100^5)*k^5*m*m^4)*(Vk n k)^10:=E
    _<=((50^4*k^5)*k^5*(k^4*a^4)*m^4)*(Vk n k)^10:=I _ (I _ (V3 (I _ v) d))
    _=X^4*(k*Vk n k)^10:=by dsimp[X];ring
    _<=1024*(Q^5)^2*(k*Vk n k)^10:=I _ a4)
   (V7 D (V6 (V6 O))))
  have a1:3*(2*(c:Z)/(Vk n k:Z))<=(1/50000:Z)*(k:Z):=(by rw[(E:3*(2*(c:Z)/(Vk n k:Z))=6*(c:Z)/(Vk n k:Z)),Yk (by exact_mod_cast (by have:=b.ZA;omega:0<Vk n k))];linarith[show 300000*(c:Z)<=(k:Z)*(Vk n k:Z) by exact_mod_cast s]);exact U (Yo a1 h j G) (by dsimp[e];nlinarith only[(G:0<=(k:Z)*(a:Z)*log 2)])
 have P:((m+k:Nat):Z)^(1/5:Z)*f<=e:=by
  have w:41000^5*(m+k)<=k^5:=by
   calc _<=(2*41000^5)*m:=by rw[(E:(2*41000^5)*m=41000^5*(2*m))];exact T _ b.Zp
    _<=2^80*(k^4*a^4):=V3 D d
    _=(2^80*a^4)*k^4:=E
    _<=k*k^4:=I _ (Vt b.Zg 80 4 (by have:=b.Zg;omega))
    _=k^5:=E
  have:41000*((m+k:Nat):Z)^(1/5:Z)<=(k:Z):=Vq (WA k) (D:5≠0) (by
   have a6:(((m+k:Nat):Z)^(1/5:Z))^5=((m+k:Nat):Z):=(by rw[<-Xf _ 5,<-Xh (WA _)];norm_num);rw[Y9,a6];exact_mod_cast w)
  calc _<=((k:Z)/41000)*((41/10:Z)*(a:Z)*log 2):=Yo K h j G
   _=e:=by dsimp[e];ring
 exact ⟨l,o,h,z,r,P⟩
private lemma VC {m n k:Nat}{h:Z}(i:Vy m n k)(c:Vz m n k)(a d b:Nat)(f:1<=a)(e:a*m<=k^4*(F k)^4)(j:40000^10*2500<=d^10*a^2)(l:1024*(12*418241)^5<=(10*b)^5*50^4*a)(g:((d+b+3:Nat):Z)/10000<=h):let N:=(S m k (Vb m n k (J n k) (Vk n k))).lcm id;∑p∈N.primeFactors.filter (λp=>M k<p^(N.factorization p)/\2<=N.factorization p),log ((p^(N.factorization p):Nat):Z)<=h*(k:Z)*(F k:Z)*log 2:=by
 set q:=F k;set X:=50*k*m*q;set Q:=2^(F (X^2)/5);set o:=(m+k)/Q;set r:Z:=(k:Z)*(q:Z)*log 2;set s:Z:=log ((m+k:Nat):Z);have v:1<=Q:=V6 D;have y:m<=k^4*q^4:=U (WL m f) e;have a9:=bQb (Y:=M k) (Q:=Q) c.Zt c.Zu c.Zv c.Zl i.Zb
  c.Zo (by have:=c.ZA;omega) v i.Ze
 obtain ⟨w,x,u,a7,a6,a8⟩:=VB c y;have P:4*log 2*(Bc Q:Z)<=((d:Z)/10000)*r:=by
  have W:40000*Bc Q<=d*k*q:=Vp (D:10≠0) (Wj (by
   have a2:(Bc Q)^10<=Q^5:=by rw[show (10:Nat)=2*5 by rfl,Yv];exact V4 (by rw[sq];exact WF Q) 5
   calc a^2*(40000*Bc Q)^10=40000^10*a^2*(Bc Q)^10:=E
    _<=40000^10*a^2*X^2:=T _ (U a2 w)
    _=(40000^10*2500)*k^2*q^2*(a*m)^2:=by dsimp[X];ring
    _<=(d^10*a^2)*k^2*q^2*(k^4*q^4)^2:=V3 (I _ (I _ j)) (V4 e 2)
    _=a^2*(d*k*q)^10:=E) (V6 f))
  dsimp[r];nlinarith only[show 40000*(Bc Q:Z)<=(d:Z)*(k:Z)*(q:Z) by exact_mod_cast W,L (Xm (V:(1:Z)<2))]
 have t:3*(4*(k:Z)*(o:Z)^2/(m:Z))*s<=((b:Z)/10000)*r:=by
  have a3:12*41000*o^2<=b*m:=Wj (by
   have z:100*o*Q<=101*m:=U (by rw[Yu];exact T 100 (by rw[Yt];exact V8 (m+k) Q)) c.Zq;have a4:12*418241*m<=10*b*Q^2:=Vp (D:5≠0) (Wj (by
    have a5:X^4<=1024*(Q^5)^2:=by rw[(E:X^4=(X^2)^2),(E:1024*(Q^5)^2=(32*Q^5)^2)];exact V4 x 2
    calc 1024*a*(12*418241*m)^5=(1024*(12*418241)^5)*(a*m)*m^4:=E
     _<=((10*b)^5*50^4*a)*(k^4*q^4)*m^4:=I _ (V3 l e)
     _=a*(10*b)^5*X^4:=by dsimp[X];ring
     _<=a*(10*b)^5*(1024*(Q^5)^2):=T _ a5
     _=1024*a*(10*b*Q^2)^5:=E) (V7 D f))
   calc 10000*Q^2*(12*41000*o^2)=12*41000*(100*o*Q)^2:=E
    _<=12*41000*(101*m)^2:=T _ (V4 z 2)
    _=1000*(12*418241*m)*m:=E
    _<=1000*(10*b*Q^2)*m:=I m (T 1000 a4)
    _=10000*Q^2*(b*m):=E) (V7 D (V6 O))
  have a0:3*(4*(k:Z)*(o:Z)^2/(m:Z))<=((b:Z)/41000)*(k:Z):=by rw[(E:3*(4*(k:Z)*(o:Z)^2/(m:Z))=12*(k:Z)*(o:Z)^2/(m:Z)),Yk (by exact_mod_cast c.Zl)];nlinarith only[show 12*41000*(o:Z)^2<=(b:Z)*(m:Z) by exact_mod_cast a3,Bb k]
  calc _<=(((b:Z)/41000)*(k:Z))*((41/10:Z)*(q:Z)*log 2):=Yo a0 u (Xk (by exact_mod_cast (by have:=c.Zl;omega:1<=m+k))) G
   _=((b:Z)/10000)*r:=by dsimp[r];ring
 have H:(3*(4*(k:Z)*(o:Z)^2/(m:Z)+2*(o:Z)/(Vk n k:Z))+((m+k:Nat):Z)^(1/5:Z))*s =3*(4*(k:Z)*(o:Z)^2/(m:Z))*s+3*(2*(o:Z)/(Vk n k:Z))*s+((m+k:Nat):Z)^(1/5:Z)*s:=E;push_cast at g;have a1:=Yh g (show 0<=r by dsimp[r];positivity);dsimp[r,s]at P t H a1 ⊢;linarith
private structure VD (m n k:Nat):Prop where
 Za:Kv<=k
 Zb:n+k<=m
 Zc:k^2*(F k)^2<=50*m
 Zd:m^10<=k^31
 Ze:lI m k=lI n k
private lemma VE {m n k:Nat}(b:VD m n k)(a:Vz m n k):log ((m+k:Nat):Z)<=(32/10:Z)*(F k:Z)*log 2:=by
 set c:=F k;have e:(m+k)^10<=2^(32*c):=by
  calc _<=(2*m)^10:=V4 a.Zp 10
   _=2^10*m^10:=Y9 2 m 10
   _<=2^10*(2^(c+1))^31:=T _ (U b.Zd (V4 (L a.Zk) 31))
   _=2^(31*c+41):=by rw[<-Yv,<-Yw];congr 1;ring
   _<=2^(32*c):=V5 D (by have:=a.Zg;omega)
 have d:=Xj (by exact_mod_cast V6 (by have:=a.Zl;omega:0< m+k)) (by exact_mod_cast e:(((m+k)^10:Nat):Z)<=((2^(32*c):Nat):Z))
 rw[WC,Xl,WC,WD,Xl]at d;simp only[WB,WD]at d;linarith
private lemma VF {m n k:Nat}(b:VD m n k)(a:Vz m n k):J n k<2^(2*F k-1):=by
 set c:=F k;have e:c^40<=k:=(by simpa using Vt a.Zg 0 40 (by have:=a.Zg;omega));have h:(J n k)^2<=m*c^4:=(by unfold J;rw[Y9,<-Yv];have f:(Bc n)^2<=n:=(by rw[sq];exact WF n);exact I _ (U f (by have:=b.Zb;omega)));have i:(m*c^4)^10<(2^(4*c-2))^10:=by
  calc _=m^10*c^40:=by rw[Y9,<-Yv]
   _<=k^31*k:=V3 b.Zd e
   _<(2^(c+1))^32:=by rw[<-Uf];exact Nat.pow_lt_pow_left a.Zk D
   _=2^(32*c+32):=by rw[<-Yv];congr 1;ring
   _<=(2^(4*c-2))^10:=by rw[<-Yv];exact V5 D (by have:=a.Zg;omega)
 have g:m*c^4<2^(4*c-2):=(by by_contra d;exact Ww.mpr (V4 (W5 d) 10) i);have j:(J n k)^2<(2^(2*c-1))^2:=(by rw[<-Yv,show (2*c-1)*2=4*c-2 by have:=a.Zg;omega];exact Yp h g);by_contra d;exact Ww.mpr (V4 (W5 d) 2) j
private lemma VG {m n k:Nat} (a:Vz m n k):0< M k:=by have:=a.Zw;unfold V0 at this;omega
private lemma VH {m n k:Nat}(b:VD m n k)(a:Vz m n k):F (J n k/M k)+1<=2*F k:=by have:1<=J n k/M k:=(V9 (VG a)).mpr (by have:=a.Zx;omega);have c:=Bg (O:J n k/M k≠0) (Yp (We _ _) (VF b a));omega
private lemma VI {m n k:Nat}(a:Vz m n k)(s:Nat):0<=log ((2*Vl k s:Nat):Z):=Xk (by exact_mod_cast V7 D (V7 (V6 D) (VG a)):(1:Z)<=_)
private lemma VJ {m n k a0:Nat}(d:VD m n k)(a:Vz m n k)(c:Z)(b:c*(k:Z)+4<=((k-(if a0<=1 then 0 else k/a0)-1:Nat):Z)):c*(k:Z)*(F k:Z)*log 2<=log (((S m k a0).lcm id:Nat):Z):=by
 set e:=F k;set g:=S m k a0;set f:=k-(if a0<=1 then 0 else k/a0)-1;have o:0<g.lcm id:=Je λ_ s=>Jc (QY s);have q:=JI (m:=m) (k:=k) (a0:=a0) (U (D:2<=2^60) a.Zi) (U (Wp (D:2≠0) k) a.Zn)
 have h:2^e<=m/k:=U a.Zj ((V9 a.Zh).mpr (by rw[<-sq];exact a.Zn));have l:(e:Z)*log 2<=log ((m/k:Nat):Z):=(by rw[show (e:Z)*log 2=log (((2^e:Nat):Z)) by rw[WC,WD,Xl]];exact Xj G (by exact_mod_cast h));have j:(f:Z)*log ((m/k:Nat):Z)<=log ((m+k:Nat):Z)+log ((g.lcm id:Nat):Z):=by
  have r:=Xj (by exact_mod_cast V6 (Yq (V6 D) h):(0:Z)<(((m/k)^f:Nat):Z)) (by exact_mod_cast q:(((m/k)^f:Nat):Z)<=(((m+k)*g.lcm id:Nat):Z))
  rwa[WC,Xl,WB,Xw (by exact_mod_cast (by have:=a.Zl;omega:m+k≠0)) (by exact_mod_cast Wf o)]at r
 have i:0<=(e:Z)*log 2:=Ub (WA _) (L (Xm V));have p:=Yo b l i G;linarith[p,j,VE d a,i]
private lemma VK {m n k:Nat}(d:VD m n k)(c:Vz m n k):(99/100:Z)*(k:Z)*(F k:Z)*log 2<=log (((S m k (Vb m n k (J n k) (Vk n k))).lcm id:Nat):Z):=by
 set f:=F k;set e:=Vb m n k (J n k) (Vk n k);set N:=(S m k e).lcm id;have r:0<N:=Je λ_ j=>Jc (QY j);have ac:=U (D:10000<=2^60) c.Zi;by_cases q:2<=e/\e<=f/10
 ·exfalso
  have l:∃a b,VZ m n k (J n k) (Vk n k) a b/\b*m<a*(n+k)/\a*n<b*(m+k):=(by by_contra a5;have:e=0:=(by dsimp[e];unfold Vb;exact dif_neg a5);omega);have Q:e=Classical.choose l:=(by dsimp[e];unfold Vb;exact Ua l);obtain ⟨g,i,a2,a3⟩:=Yb l;rw[<-Q]at i a2 a3;have X:Coprime e g:=by rcases i with ⟨_,_,h⟩|h;exact h.2.2.2.1;exact h.2.2.2.1
  have W:g<=e:=by rcases i with ⟨_,_,h⟩|h;exact h.2.1;exact L h.2.1
  have o:1<=g:=by rcases i with ⟨_,_,h⟩|h;exact h.1;exact h.1
  have P:∀p∈N.primeFactors,p^(N.factorization p)<=(k*f)/5:=λp ab=>by
   have u:=Q5 d.Ze ab;obtain ⟨x,j,a6⟩:=u.1;obtain ⟨y,aa,a7⟩:=u.2.1;have s:=UR (QY j);have t:=UR aa;have v:g*x≠e*y:=λah=>QZ q.1 j (X.dvd_of_dvd_mul_left ⟨y,K⟩);have w:0<C (g*x) (e*y):=(by by_contra ai;exact v (JY.mp O));have z:p^(N.factorization p)∣C (g*x) (e*y):=(by obtain ⟨aj,a8⟩:=dvd_mul_of_dvd_right a6 g;obtain ⟨ak,a9⟩:=dvd_mul_of_dvd_right a7 e;rw[a8,a9];unfold C;rw[<-WJ,<-WJ,<-Ul];exact dvd_mul_right _ _);have H:C (g*x) (e*y)<2*e*k:=(by have:g*k<=e*k:=I k W;have:g*x<e*y+2*e*k:=(by have ad:=T g s.2;have ae:=Wa t.1 (O:0<e);nlinarith);have:e*y<g*x+2*e*k:=(by have af:=T e t.2;have ag:=Wa s.1 (O:0<g);nlinarith);unfold C;omega);have a1:2*e*k<=(k*f)/5:=(V9 D).mpr (by
    rw[(E:2*e*k*5=k*(10*e))];exact T k (U (T 10 q.2) (V8 f 10)))
   exact U (Wg w z) (U (L H) a1)
  have:log (N:Z)<=(40/100:Z)*(k:Z)*(f:Z)*log 2:=by
   have o:=Q4 (N:=N) (Y:=(k*f)/5) r;rw[show N.primeFactors.filter (λp=>p^(N.factorization p)<=(k*f)/5)=N.primeFactors by
    ext p;simp only[Y2,and_iff_left_iff_imp];exact P p,<-QW r]at o
   have a4:(((k*f)/5:Nat):Z)<=(k:Z)*(f:Z)/5:=(by rw[Yl V];exact_mod_cast (show ((k*f)/5)*5<=k*f by rw[Yt];exact V8 _ 5));nlinarith only[o,a4,L (Xm (V:(1:Z)<2))]
  have:(49/100:Z)*(k:Z)*(f:Z)*log 2<=log (N:Z):=VJ d c (49/100) (by
   have:(if e<=1 then 0 else k/e)<=k/2:=(by split_ifs;omega;exact WV O D);linarith[show (49:Z)*(k:Z)+400<=100*((k-(if e<=1 then 0 else k/e)-1:Nat):Z) by exact_mod_cast (O:49*k+400<=100*_)])
  have:0<(k:Z)*(f:Z)*log 2:=Uw (Uw (by exact_mod_cast c.Zh) (by exact_mod_cast (by have:=c.Zg;omega:0<f))) (Xm V);linarith
 ·refine VJ d c (99/100) ?_;have:(if e<=1 then 0 else k/e)<=k/200:=(by split_ifs;omega;exact WV (by have:=c.Zg;omega:200<=e) D);linarith[show (99:Z)*(k:Z)+400<=100*((k-(if e<=1 then 0 else k/e)-1:Nat):Z) by exact_mod_cast (O:99*k+400<=100*_)]
private lemma VL {m n k:Nat}(a:Vz m n k)(s:Nat):(2549/20480:Z)*(2:Z)^s*(F k:Z)<=(Vm k s:Z):=by
 set b:=F k;have:(k:Z)*(b:Z)-4<=4*(M k:Z):=(by linarith[show (k:Z)*(b:Z)<4*((M k:Z)+1) by exact_mod_cast Wd (k*b) D]);have c:(2:Z)^s*(M k:Z)-2*((k:Z)+1)<=2*((k:Z)+1)*(Vm k s:Z):=by
  linarith[show (2:Z)^s*(M k:Z)<2*((k:Z)+1)*((Vm k s:Z)+1) by
   exact_mod_cast Wd (Vl k s) (O:0<2*(k+1))]
 have:(1:Z)<=(2:Z)^s:=one_le_pow₀ V;have:(2048:Z)<=(b:Z):=(by exact_mod_cast a.Zg);have:(1000000:Z)<=(k:Z):=(by exact_mod_cast U (D:1000000<=2^60) a.Zi);have d:=Yg (K:(k:Z)*(b:Z)/4-1<=(M k:Z)) (G:0<=(2:Z)^s);have e:=Yg (U7:(2549/10240:Z)*(b:Z)*((k:Z)+1)+1+2*((k:Z)+1)<=(k:Z)*(b:Z)/4) (G:0<=(2:Z)^s);have f:2*((k:Z)+1)<=(2:Z)^s*(2*((k:Z)+1)):=U7;nlinarith only[d,e,f,c,(G:(0:Z)<2*((k:Z)+1))]
private lemma VM {m n k:Nat}(a:Vz m n k)(s:Nat):(Vl k s:Z)*(F k:Z)^4/(2*(k:Z))<=(Vn k s:Z)^2:=by set b:=F k;set c:=Vl k s*b^4/k;have d:k<=M k:=(V9 D).mpr (T k (by have:=a.Zg;omega));have f:100<=c:=(V9 a.Zh).mpr (U (I k (U (by have:=a.Zg;omega) (Wp (D:4≠0) b):100<=b^4)) (by rw[(E:b^4*k=1*k*b^4)];exact I _ (V3 (Wq s 2 D) d)));have:10<=Vn k s:=WG.mpr f;have:c<(Vn k s+1)^2:=(by rw[sq];exact WH c);have e:Vl k s*b^4<k*(c+1):=Wd (Vl k s*b^4) a.Zh;have g:Vl k s*b^4<=k*(2*(Vn k s)^2):=U (L e) (T k U7);rw[Yk (by exact_mod_cast (by have:=a.Zh;omega:0<2*k))];linarith[show (Vl k s:Z)*(b:Z)^4<=(k:Z)*(2*(Vn k s:Z)^2) by exact_mod_cast g]
private lemma VN {m n k:Nat} (a:Vz m n k) (s:Nat):1<=Vo k s:=by
 refine le_min ?_ ?_
 ·have b:=VL a s;have:(1:Z)<=(2:Z)^s:=one_le_pow₀ V;have:(2048:Z)<=(F k:Z):=(by exact_mod_cast a.Zg);exact_mod_cast (U7:(1:Z)<=(Vm k s:Z))
 ·have b:=VM a s;have:0<Vl k s:=V7 (V6 D) (VG a);have c:(0:Z)<(Vn k s:Z)^2:=Yq (by have:=a.Zg;have:=a.Zh;positivity) b;have:Vn k s≠0:=(by intro d;simp[d]at c);omega
private lemma VO {m n k:Nat}(c:VD m n k)(a:Vz m n k){s:Nat}(b:s∈R (F (J n k/M k)+1)):Vl k s<=J n k/\log ((2*Vl k s:Nat):Z)<=2*(F k:Z)*log 2:=by
 set d:=F k;set h:=F (J n k/M k);have g:2^s<=J n k/M k:=U (V5 D (by have:=UX b;omega)) (Bd (by have:1<=J n k/M k:=(V9 (VG a)).mpr (by have:=a.Zx;omega);omega))
 have e:Vl k s<=J n k:=U (I (M k) g) (by rw[Yt];exact V8 _ _);have f:2*Vl k s<=2^(2*d):=U (T 2 (U e (L (VF c a)))) (UL (by rw[<-Ug];congr 1;have:=a.Zg;omega));refine ⟨e,?_⟩
 calc _<=log (((2^(2*d):Nat):Z)):=Xj (by exact_mod_cast V7 D (V7 (V6 D) (VG a))) (by exact_mod_cast f)
  _=2*(d:Z)*log 2:=by rw[WC,WD,Xl];push_cast;ring
private noncomputable abbrev VP (k s:Nat):Z:=if s<6 then 5172/1001+1/100+(3072/1001:Z)*log (Vo k s:Z)
 else 7608/1001+1/100+(9216/1001:Z)*log (Vo k s:Z)
private lemma VQ {m n k:Nat}(a:Vz m n k):∑s∈R (F (J n k/M k)+1),(VP k s*(Vl k s:Z)/(Vm k s:Z)^2*log ((2*Vl k s:Nat):Z))<=(41/100:Z)*(k:Z)*(F k:Z)*log 2:=by
 set b:=F k;set v:=F (J n k/M k);have q:(2048:Z)<=(b:Z):=(by exact_mod_cast a.Zg);have w:(0:Z)<(b:Z):=K;have:0<log 2:=Xm V;have Q:log 2<=6932/10000:=U (L XA) V;set i:Z:=(5172/1001+1/100)/2048+(3072/1001)*(8*(6932/10000)/2048);set t:Z:=(7608/1001+1/100)/2048+(9216/1001)*(8*(6932/10000)/2048);set d:Z:=(3072/1001)*(6932/10000);set r:Z:=(9216/1001)*(6932/10000);set f:Z:=i*(b:Z);set g:Z:=(t-i)*(b:Z);set h:Z:=r-d;set c:Z:=(2059/2048:Z)*(b:Z);set p:Z:=(1614/100:Z)*(k:Z)/(b:Z)*log 2;have x:(M k:Z)<=(k:Z)*(b:Z)/4:=(by rw[Yl V];exact_mod_cast (show M k*4<=k*b by rw[Yt];exact V8 (k*b) 4));have a2:∀s∈R (v+1),VP k s*(Vl k s:Z)/(Vm k s:Z)^2*log ((2*Vl k s:Nat):Z)<=p*((f+d*(s:Z))*(c+(s:Z))*((2:Z)^s)⁻¹ +if 6<=s then (g+h*(s:Z))*(c+(s:Z))*((2:Z)^s)⁻¹ else 0):=λs _=>by
  set l:Z:=f+d*(s:Z);set o:Z:=g+h*(s:Z);set u:Z:=c+(s:Z);have a4:(Vl k s:Z)/(Vm k s:Z)^2<=(1614/100:Z)*(k:Z)/((2:Z)^s*(b:Z)):=by
   have X:(Vl k s:Z)<=(2:Z)^s*((k:Z)*(b:Z)/4):=by unfold Vl;push_cast;exact Yg x G
   calc _<=((2:Z)^s*((k:Z)*(b:Z)/4))/((2549/20480:Z)*(2:Z)^s*(b:Z))^2:=div_le_div₀ G X G (Yn G (VL a s) 2)
    _=(104857600/6497401:Z)*(k:Z)/((2:Z)^s*(b:Z)):=U9
    _<=(1614/100:Z)*(k:Z)/((2:Z)^s*(b:Z)):=Yj (by linarith[Bb k]) G
  have y:log (Vo k s:Z)<=(s:Z)*(6932/10000:Z)+(8*(6932/10000:Z)/2048)*(b:Z):=(by have Y:(Vo k s:Z)<=(2:Z)^s*((b:Z)/8):=(by have j:8*(k+1)*Vm k s<=2^s*(k*b):=(by rw[(E:8*(k+1)*Vm k s=4*(2*(k+1)*Vm k s))];exact U (T 4 (V8 _ _)) (by unfold Vl;rw[(E:4*(2^s*M k)=2^s*(4*M k))];exact T _ (V8 _ _)));have e:8*Vo k s<=2^s*b:=Wj (U (by have:Vo k s<=Vm k s:=UH _ _;nlinarith) (U j (UL E))) a.Zh;linarith[show 8*(Vo k s:Z)<=(2:Z)^s*(b:Z) by exact_mod_cast e]);have j:=Xj (by exact_mod_cast VN a s) Y;rw[Xw G G,Xl]at j;have e:=Vv q 8 D;rw[(E:(2:Z)^8*((b:Z)/2048)=(b:Z)/8)]at e;push_cast at e;nlinarith only[j,e,Q,Bb s,w]);have a0:log ((2*Vl k s:Nat):Z)<=u*log 2:=(by have a1:((2*Vl k s:Nat):Z)<=(2:Z)^(b+s)*(b:Z):=(by have:(k:Z)<=(2:Z)^(b+1):=(by exact_mod_cast L a.Zk);rw[show ((2*Vl k s:Nat):Z)=2*(2:Z)^s*(M k:Z) by unfold Vl;push_cast;ring,Yw];have j:=Yg x (G:0<=2*(2:Z)^s);have e:2*(2:Z)^s*((k:Z)*(b:Z)/4)<=2*(2:Z)^s*((2:Z)^(b+1)*(b:Z)/4):=(by gcongr);rw[Uf]at e;linarith);have j:=Xj (by exact_mod_cast V7 D (V7 (V6 D) (VG a))) a1;rw[Xw G G,Xl,Nat.cast_add]at j;have e:=Vv q 11 D;rw[(E:(2:Z)^11*((b:Z)/2048)=(b:Z))]at e;push_cast at e;dsimp[u,c];linarith);have a3:VP k s<=l+(if 6<=s then o else 0):=by
   dsimp[VP,l,o,f,g,i,t,d,r,h];by_cases z:s<6
   ·rw[if_pos z,if_neg O];nlinarith only[y,q]
   ·rw[if_neg z,if_pos O];nlinarith only[y,q]
  have W:0<=l+(if 6<=s then o else 0):=(by dsimp[l,o,f,g,i,t,d,r,h];split_ifs <;> nlinarith only[w,Bb s]);have a5:=Yo (Yo a3 a4 (UE (WA _) (UF _)) W) a0 (VI a s) G;have:(l+(if 6<=s then o else 0))*((1614/100:Z)*(k:Z)/((2:Z)^s*(b:Z)))*(u*log 2)=p*(l*u*((2:Z)^s)⁻¹+if 6<=s then o*u*((2:Z)^s)⁻¹ else 0):=(by dsimp[p];split_ifs <;> (field_simp;try ring));rw[(E:VP k s*(Vl k s:Z)/(Vm k s:Z)^2*log ((2*Vl k s:Nat):Z)=VP k s*((Vl k s:Z)/(Vm k s:Z)^2)*log ((2*Vl k s:Nat):Z))];linarith
 have P:∑s∈R (v+1),((f+d*(s:Z))*(c+(s:Z))*((2:Z)^s)⁻¹ +if 6<=s then (g+h*(s:Z))*(c+(s:Z))*((2:Z)^s)⁻¹ else 0)<=(41/1614:Z)*(b:Z)^2:=by
  rw[YM,<-sum_filter];have H:=Vw (show 0<=f by dsimp[f,i];positivity) (show 0<=d by dsimp[d];positivity) (show 0<=c by dsimp[c];positivity) (v+1)
  have N:=Vx (show 0<=g by dsimp[g,t,i];nlinarith only[w]) (show 0<=h by dsimp[h,r,d];norm_num) (show 0<=c by dsimp[c];positivity) (v+1)
  dsimp[f,g,c,i,t,d,r,h]at H N ⊢;nlinarith only[H,N,q]
 calc _<=p*((41/1614:Z)*(b:Z)^2):=U (by rw[YP];exact YK a2) (Yg P (by dsimp[p];positivity))
  _=(41/100:Z)*(k:Z)*(b:Z)*log 2:=by dsimp[p];field_simp
private lemma VR {m n k:Nat}(b:VD m n k)(a:Vz m n k):∑s∈R (F (J n k/M k)+1),(VP k s*(Vl k s:Z)/(Vn k s:Z)^2*log ((2*Vl k s:Nat):Z))<=(1/100:Z)*(k:Z)*(F k:Z)*log 2:=by
 set c:=F k;set e:=F (J n k/M k);have:(2048:Z)<=(c:Z):=(by exact_mod_cast a.Zg);have g:0<log 2:=Xm V;have i:∀s∈R (e+1),VP k s*(Vl k s:Z)/(Vn k s:Z)^2*log ((2*Vl k s:Nat):Z)<=(64*(k:Z)/(c:Z)^2)*log 2:=λs p=>by
  have f:=VO b a p;have h:Vo k s<2^(2*c-1):=Yp (U (UH _ _) (We _ _)) (Yp f.1 (VF b a));have:log (Vo k s:Z)<=2*(c:Z)*log 2:=(by have d:=Xj (by exact_mod_cast VN a s) (by exact_mod_cast L h:(Vo k s:Z)<=((2^(2*c-1):Nat):Z));rw[WC,WD,Xl]at d;nlinarith only[d,show ((2*c-1:Nat):Z)<=2*(c:Z) by exact_mod_cast (O:2*c-1<=2*c),g]);have j:VP k s<=16*(c:Z):=(by have:log 2<=7/10:=U (L XA) V;have q:=Xk (by exact_mod_cast VN a s:(1:Z)<=(Vo k s:Z));dsimp[VP];split_ifs <;> nlinarith);have l:(Vl k s:Z)/(Vn k s:Z)^2<=2*(k:Z)/(c:Z)^4:=by have o:=VM a s;have:=U2 a.Zh;have:0<Vl k s:=V7 (V6 D) (VG a);rw[Ym (Yq G o) G];have d:(Vl k s:Z)*(c:Z)^4=2*(k:Z)*((Vl k s:Z)*(c:Z)^4/(2*(k:Z))):=U8;nlinarith
  calc _=VP k s*((Vl k s:Z)/(Vn k s:Z)^2)*log ((2*Vl k s:Nat):Z):=E
   _<=(16*(c:Z))*(2*(k:Z)/(c:Z)^4)*(2*(c:Z)*log 2):=Yo (Yo j l (UE (WA _) (UF _)) G) f.2 (VI a s) G
   _=(64*(k:Z)/(c:Z)^2)*log 2:=U9
 calc _<=∑ _s∈R (e+1),((64*(k:Z)/(c:Z)^2)*log 2):=YK i
  _=((e+1:Nat):Z)*((64*(k:Z)/(c:Z)^2)*log 2):=by rw[YO,YR,YQ]
  _<=(2*(c:Z))*((64*(k:Z)/(c:Z)^2)*log 2):=Yh (by exact_mod_cast VH b a) G
  _=128/(c:Z)*((k:Z)*log 2):=U9
  _<=(1/100:Z)*(c:Z)*((k:Z)*log 2):=Yh (by rw[Yk K];nlinarith) G
  _=(1/100:Z)*(k:Z)*(c:Z)*log 2:=E
private noncomputable abbrev VS (m k s:Nat):Z:=min (sqrt (2*(Vo k s:Z)*((m+k:Nat):Z)/(Vl k s:Z))) ((2*(Vo k s:Z)*((m+k:Nat):Z)/(V0:Z))^(1/6:Z)*((Vl k s:Z)/(V0:Z))^(1/3:Z))
private lemma VT {m n k:Nat}(b:VD m n k)(a:Vz m n k):1483776000^16*64*(F k)^28*(m+k)^6<=V0^3*k^19:=by
 set c:=F k;refine Vp (D:10≠0) (by
  have d:1483776000^16*4096<=V0^3*(2^114)^4:=by
   have g:1483776000^4<=2^122:=V;have h:2^44<=V0^3:=by unfold V0;norm_num
   calc _=(1483776000^4)^4*2^12:=E
    _<=(2^122)^4*2^12:=I _ (V4 g 4)
    _=2^44*(2^114)^4:=by rw[show 2^122=2^11*2^111 by rw[<-Yw],<-show (2^3)^4=2^12 by rw[<-Yv],Y9,<-show (2^11)^4=2^44 by rw[<-Yv],<-show 2^111*2^3=2^114 by rw[<-Yw],Y9];ring
    _<=V0^3*(2^114)^4:=I _ h
  have i:(2^114*c^7)^40<=k^4:=by
   have f:2^114*c^7<=2^(c/10):=U (T _ (V4 (Vs a.Zg) 7)) (by rw[<-Yv,<-Yw];exact V5 D (by have:=a.Zg;omega))
   calc _<=(2^(c/10))^40:=V4 f 40
    _=2^((c/10)*40):=(Yv 2 _ 40).symm
    _<=(2^c)^4:=by rw[<-Yv];exact V5 D O
    _<=k^4:=V4 a.Zj 4
  have e:(1483776000^16*4096*c^28)^10<=(V0^3)^10*k^4:=by
   calc _<=(V0^3*(2^114)^4*c^28)^10:=V4 (I _ d) 10
    _=(V0^3)^10*(2^114*c^7)^40:=E
    _<=(V0^3)^10*k^4:=T _ i
  calc _<=(1483776000^16*64*c^28*(2*m)^6)^10:=V4 (T _ (V4 a.Zp 6)) 10
   _=(1483776000^16*4096*c^28)^10*(m^10)^6:=E
   _<=((V0^3)^10*k^4)*(k^31)^6:=V3 e (V4 b.Zd 6)
   _=(V0^3*k^19)^10:=E)
private lemma VU {m n k:Nat}(b:VD m n k)(a:Vz m n k):∑s∈R (F (J n k/M k)+1),644*(totient V0:Z)*VS m k s*log ((2*Vl k s:Nat):Z)<=(1/100:Z)*(k:Z)*(F k:Z)*log 2:=by
 set c:=F k;set d:=F (J n k/M k);have h:=VT b a;have f:∀s∈R (d+1),644*(totient V0:Z)*VS m k s*log ((2*Vl k s:Nat):Z)<=(1/200:Z)*(k:Z)*log 2:=λs p=>by
  have e:(0:Z)<(V0:Z):=(by unfold V0;norm_num);have j:(Vo k s:Z)^2<=(Vl k s:Z)*(c:Z)^4/(k:Z):=(by have l:(Vo k s)^2<=Vl k s*c^4/k:=(by rw[sq];exact U (V3 (UI _ _) (UI _ _)) (WF _));rw[Yl (by exact_mod_cast a.Zh)];exact_mod_cast U (I k l) (by rw[Yt];exact V8 _ _));have i:=Q7 (WA (Vo k s)) (by exact_mod_cast V7 (V6 D) (VG a):(0:Z)<(Vl k s:Z)) (WA (m+k)) (by exact_mod_cast a.Zh:(0:Z)<(k:Z)) e j
  have:1483776000*(c:Z)*VS m k s<=(k:Z):=Vq (WA k) (D:16≠0) (by
   have:(k:Z)≠0:=(by exact_mod_cast Wf a.Zh);have q:=Yx e
   calc _=(1483776000*(c:Z))^16*(VS m k s)^16:=Y9 _ _ 16
    _<=(1483776000*(c:Z))^16*(64*(c:Z)^12*((m+k:Nat):Z)^6/((k:Z)^3*(V0:Z)^3)):=Yg i G
    _=(1483776000^16*64*(c:Z)^28*((m+k:Nat):Z)^6)/((k:Z)^3*(V0:Z)^3):=E
    _<=((V0:Z)^3*(k:Z)^19)/((k:Z)^3*(V0:Z)^3):=Yj (by exact_mod_cast h) G
    _=(k:Z)^16:=U8)
  rw[Vj,(V:((5760:Nat):Z)=5760)];have g:=Yg (VO b a p).2 (Ub (V:(0:Z)<=644*5760) (le_min (Xo _) G:0<=VS m k s));have o:=Yh (K:(644*5760*VS m k s)*(2*(c:Z))<=(1/200:Z)*(k:Z)) (L (Xm (V:(1:Z)<2)));linarith[g,o,(E:(644*5760*VS m k s)*(2*(c:Z)*log 2)=(644*5760*VS m k s)*(2*(c:Z))*log 2)]
 calc _<=∑ _s∈R (d+1),((1/200:Z)*(k:Z)*log 2):=YK f
  _=((d+1:Nat):Z)*((1/200:Z)*(k:Z)*log 2):=by rw[YO,YR,YQ]
  _<=(2*(c:Z))*((1/200:Z)*(k:Z)*log 2):=Yh (by exact_mod_cast VH b a) G
  _=(1/100:Z)*(k:Z)*(c:Z)*log 2:=E
private lemma VV {m n k:Nat}(b:VD m n k)(a:Vz m n k):let N:=(S m k (Vb m n k (J n k) (Vk n k))).lcm id;∑p∈N.primeFactors.filter (λp=>M k<p/\p<=J n k/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z)<=(43/100:Z)*(k:Z)*(F k:Z)*log 2:=by
 set g:=F (J n k/M k);set e:Z:=(totient V0:Z);have v:=Vg (Y:=M k) (z0:=V0) a.Zt a.Zu a.Zv a.Zh b.Zb (by unfold V0;decide) a.Zw a.Zx a.Zy b.Ze (λs _=>VN a s)
 have w:e/(V0:Z)=192/1001:=(by dsimp[e];rw[Vj];unfold V0;norm_num);have t:900000<=M k:=(V9 D).mpr (by have:=U (D:1000000<=2^60) a.Zi;have:=a.Zg;nlinarith);have q:(∑s∈R (g+1),VP k s*(Vl k s:Z)/(Vm k s:Z)^2*log ((2*Vl k s:Nat):Z))+(∑s∈R (g+1),VP k s*(Vl k s:Z)/(Vn k s:Z)^2*log ((2*Vl k s:Nat):Z))+(∑s∈R (g+1),644*e*VS m k s*log ((2*Vl k s:Nat):Z))<=(43/100:Z)*(k:Z)*(F k:Z)*log 2:=(by dsimp[e];linarith[VQ a,VR b a,VU b a]);refine U v (U ?_ q);rw[<-YM,<-YM];refine YK λs _=>?_;dsimp only;set d:=Vl k s;set c:=Vo k s;set f:Z:=(d:Z)/(c:Z)^2;have z:0<=log (c:Z):=Xk (by exact_mod_cast VN a s);have P:(25/16:Z)*e/(c:Z)^2<=(1/100:Z)*f:=(by dsimp[e];rw[Vj];push_cast;have H:(900000:Z)<=(d:Z):=(by exact_mod_cast U t (WL _ (V6 D)));dsimp[f];rw[(E:(1/100:Z)*((d:Z)/(c:Z)^2)=(1/100:Z)*(d:Z)/(c:Z)^2)];exact Yj K (UF _));have l:(if d^2<2*V0*(n+k/2) then (e/(V0:Z))*(431/16+16*log (c:Z))*(d:Z)/(c:Z)^2 else (e/(V0:Z))*(317/8+48*log (c:Z))*(d:Z)/(c:Z)^2)+(25/16:Z)*e/(c:Z)^2<=VP k s*f:=by
  rw[w];dsimp[VP];have h:(192/1001:Z)*(431/16+16*log (c:Z))*(d:Z)/(c:Z)^2 =(5172/1001+(3072/1001:Z)*log (c:Z))*f:=(by dsimp[f];ring);have r:(192/1001:Z)*(317/8+48*log (c:Z))*(d:Z)/(c:Z)^2 =(7608/1001+(9216/1001:Z)*log (c:Z))*f:=(by dsimp[f];ring);by_cases i:s<6
  ·have j:d^2<2*V0*(n+k/2):=by
    have x:d<=8*(k*F k):=U (I _ (V5 D O:2^s<=2^5)) (by rw[(E:2^5*M k=8*(4*M k))];exact T 8 (V8 _ 4))
    have y:d^2<=64*(k^2*(F k)^2):=U (V4 x 2) (UL E);have:d^2<=16000*n:=U y (by have:=a.Zs;nlinarith);have:=a.Zm;unfold V0;omega
   rw[if_pos j,if_pos i,h];linarith
  ·rw[if_neg i];split_ifs
   ·rw[h];have:=Yh (K:(5172/1001:Z)+(3072/1001)*log (c:Z)<=7608/1001+(9216/1001)*log (c:Z))
     (UE (Bb d) (UF (c:Z)))
    dsimp[f]at this ⊢;linarith
   ·rw[r];linarith
 have u:f<=(d:Z)/(Vm k s:Z)^2+(d:Z)/(Vn k s:Z)^2:=by
  dsimp[f,c];unfold Vo;rcases min_cases (Vm k s) (Vn k s) with ⟨hm,_⟩|⟨hm,_⟩
  ·rw[hm];linarith[UE (Bb d) (UF (Vn k s:Z))]
  ·rw[hm];linarith[UE (Bb d) (UF (Vm k s:Z))]
 have o:=Yh (add_le_add (U l (Yg u (by dsimp[VP];split_ifs <;> positivity))) (Uk:644*e*VS m k s<=_)) (VI a s);exact U o (UL (by dsimp[d];ring))
private lemma VW {m n k:Nat}(b:VD m n k)(a:Vz m n k):let N:=(S m k (Vb m n k (J n k) (Vk n k))).lcm id;∑p∈N.primeFactors.filter (λp=>J n k<p/\N.factorization p=1),log ((p^(N.factorization p):Nat):Z)<=(4/100:Z)*(k:Z)*(F k:Z)*log 2:=by
 set c:=F k;set h:=J n k;set d:=Vk n k;set e:=(m+k)/h;set f:Z:=(k:Z)^3/(m:Z)+(k:Z)/(d:Z);have W:=U (D:2<=2^60) a.Zi;have X:=Vi a.Zt a.Zu a.Zv a.Zl b.Zb W (by have:=a.ZA;omega) a.Zz b.Ze;have q:=U2 a.Zl;have l:(0:Z)<(d:Z):=(by exact_mod_cast (by have:=a.ZA;omega:0<d));have i:(2048:Z)<=(c:Z):=(by exact_mod_cast a.Zg);have u:(0:Z)<(c:Z):=K;have o:(1000000:Z)<=(c:Z)^4:=(by linarith[Yn (V:(0:Z)<=2048) i 4]);have z:(k:Z)^3/(m:Z)<=50*(k:Z)/(c:Z)^2:=(by rw[Ym q G];nlinarith only[show (k:Z)^2*(c:Z)^2<=50*(m:Z) by exact_mod_cast b.Zc,Bb k]);have Y:(k:Z)/(d:Z)<=(1/10:Z)*(k:Z)/(c:Z)^2:=by
  have x:10*c^2<=d:=Vp (D:2≠0) (Wj (U (by
   have H:50*100*100*c^2<=k:=U (I _ (D:50*100*100<=2^19)) (Vt a.Zg 19 2 (by have:=a.Zg;omega));have a0:50*(100*k*(10*c^2)^2)<=k^2*c^2:=by
    calc _=(50*100*100*c^2)*(k*c^2):=E
     _<=k*(k*c^2):=I _ H
     _=k^2*c^2:=E
   have:=U a0 b.Zc;omega) a.ZB) (V7 D a.Zh))
  rw[Ym l G];nlinarith only[show 10*(c:Z)^2<=(d:Z) by exact_mod_cast x,Bb k]
 have:1+log (k:Z)<=(7/10:Z)*(c:Z):=(by have g:=Xj (by exact_mod_cast a.Zh) (by exact_mod_cast L a.Zk:(k:Z)<=((2^(c+1):Nat):Z));rw[WC,WD,Xl]at g;push_cast at g;nlinarith only[g,U (L XA) (V:_<=(6932/10000:Z)),i]);have:(2/3:Z)*f*(1+log (k:Z))+3*f<=(38/3200:Z)*(k:Z):=by
  have v:f<=(501/10:Z)*(k:Z)/(c:Z)^2:=(by dsimp[f];linarith[z,Y,(E:50*(k:Z)/(c:Z)^2+(1/10:Z)*(k:Z)/(c:Z)^2=(501/10:Z)*(k:Z)/(c:Z)^2)]);have g:=Yo v (K:(2/3:Z)*(1+log (k:Z))+3<=(47/100:Z)*(c:Z)) (by have:=Xk (show (1:Z)<=(k:Z) by exact_mod_cast (O:1<=k));positivity) G
  have j:((501/10:Z)*(k:Z)/(c:Z)^2)*((47/100:Z)*(c:Z))<=(38/3200:Z)*(k:Z):=(by rw[(U9:((501/10:Z)*(k:Z)/(c:Z)^2)*((47/100:Z)*(c:Z))=(23547/1000:Z)*(k:Z)/(c:Z)),Yk u];nlinarith only[i,Bb k]);linarith[g,j,(E:(2/3:Z)*f*(1+log (k:Z))+3*f=f*((2/3:Z)*(1+log (k:Z))+3))]
 have w:(e:Z)^2<=40*(m:Z)/(c:Z)^4:=by
  have s:10<=Bc n:=WG.mpr (by
   have g:25000<=k^2*c^2:=(by have:=a.Zg;have:=V6 a.Zh (n:=2);nlinarith);have:k^2*c^2<=250*n:=a.Zs;omega)
  have y:n<=2*(Bc n)^2:=(by have a1:n<(Bc n+1)^2:=(by rw[sq];exact WH n);nlinarith only[s,a1]);have r:m*c^4<=10*h^2:=(by dsimp[h];unfold J;rw[Y9,<-Yv];exact U (I _ (U a.Zr (T 5 y))) (UL E));have P:e*h<=2*m:=U (by rw[Yt];exact V8 _ _) a.Zp;have t:e^2*c^4<=40*m:=Wj (by
   calc h^2*(e^2*c^4)=(e*h)^2*c^4:=E
    _<=(2*m)^2*c^4:=I _ (V4 P 2)
    _=4*m*(m*c^4):=E
    _<=4*m*(10*h^2):=T _ r
    _=h^2*(40*m):=E) (V6 (n:=2) (by have:=a.Zz;omega))
  rw[Yl G];exact_mod_cast t
 have:4*(k:Z)*(e:Z)^2/(m:Z)<=(1/3200:Z)*(k:Z):=by
  calc _<=4*(k:Z)*(40*(m:Z)/(c:Z)^4)/(m:Z):=by gcongr
   _=160*(k:Z)/(c:Z)^4:=U9
   _<=(1/3200:Z)*(k:Z):=by rw[Yk G];nlinarith only[o,Bb k]
 have:2*(e:Z)/(d:Z)<=(1/3200:Z)*(k:Z):=by
  have a2:(6400*(e:Z))^2<=((k:Z)*(d:Z))^2:=by
   have Q:(100000000000:Z)<=(k:Z):=(by exact_mod_cast U (D:100000000000<=2^60) a.Zi);have g:(6400*(e:Z))^2<=1638400000*(m:Z)/(c:Z)^4:=by
    calc _=40960000*(e:Z)^2:=E
     _<=40960000*(40*(m:Z)/(c:Z)^4):=Yg w V
     _=1638400000*(m:Z)/(c:Z)^4:=E
   have j:1638400000*(m:Z)/(c:Z)^4<=((k:Z)*(d:Z))^2:=by
    rw[Yk G];have:1638400000*(m:Z)<=163840000000*(k:Z)*(d:Z)^2:=(by nlinarith only[show (m:Z)<=100*(k:Z)*(d:Z)^2 by exact_mod_cast a.ZB]);have a3:=Yh (by nlinarith only[Q,o]:(163840000000:Z)<=(k:Z)*(c:Z)^4) (G:(0:Z)<=(k:Z)*(d:Z)^2)
    linarith
   exact U g j
  rw[Yk l];linarith[Vq G (D:2≠0) a2]
 calc _<=(((2/3:Z)*f*(1+log (k:Z))+3*f)+(4*(k:Z)*(e:Z)^2/(m:Z)+2*(e:Z)/(d:Z)))*log ((m+k:Nat):Z):=X
  _<=((40/3200:Z)*(k:Z))*((32/10:Z)*(c:Z)*log 2):=Yo K (VE b a) (Xk (by exact_mod_cast (by have:=a.Zl;omega:1<=m+k))) G
  _=(4/100:Z)*(k:Z)*(c:Z)*log 2:=E
private lemma wS2 (m n k:Nat)(hk:Kv<=k)(z0:n+k<=m)(z1:k^2*(Nat.log 2 k)^2<=50*m)(z2:m^10<=k^31):lI m k≠lI n k:=by
 intro b;let c:VD m n k:=⟨hk,z0,z1,z2,b⟩;let j:Vy m n k:=⟨hk,z0,z1,b⟩;have a:Vz m n k:=VA j;set N:=(S m k (Vb m n k (J n k) (Vk n k))).lcm id;have d:0<N:=Je λ_ l=>Jc (QY l);have h:∑p∈N.primeFactors.filter (λp=>p^(N.factorization p)<=M k),log ((p^(N.factorization p):Nat):Z)<=(50/100:Z)*(k:Z)*(F k:Z)*log 2:=(by have f:(M k:Z)<=(k:Z)*(F k:Z)/4:=(by rw[Yl V];exact_mod_cast (show M k*4<=k*F k by rw[Yt];exact V8 _ 4));nlinarith only[Q4 (Y:=M k) d,f,L (Xm (V:(1:Z)<2))]);have e:10^17*m<=k^4*(F k)^4:=Vp (D:10≠0) (by
  have i:(10^17)^10<=k^9:=by
   calc _<=(2^57)^10:=V4 D 10
    _=(2^190)^3:=by rw[<-Yv,<-Yv]
    _<=k^3:=V4 (Vu a.Zg 190 D) 3
    _<=k^9:=V5 a.Zh D
  calc (10^17*m)^10=(10^17)^10*m^10:=Y9 _ _ 10
   _<=k^9*k^31:=V3 i z2
   _=(k^4)^10:=E
   _<=(k^4*(F k)^4)^10:=V4 (WW _ (V6 (by have:=a.Zg;omega))) 10)
 have g:0<(k:Z)*(F k:Z)*log 2:=Uw (Uw (by exact_mod_cast a.Zh) (by exact_mod_cast (by have:=a.Zg;omega:0<F k))) (Xm V);linarith[VK c a,Q6 (N:=N) (Y:=M k) (Pmax:=J n k) d,h,VC (h:=(1/100:Z)) j a (10^17) 35 36 D e D D V,VV c a,VW c a,g]
end S2
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1_H3_R1.H1 := by
  intro m n k hk _ hsep hlo hhi
  exact S2.wS2 m n k (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2048 ≤ 4096)) hk) hsep hlo hhi
