import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H1_R1
import Mathlib
set_option maxHeartbeats 2000000 in
section

section

-- Copied verbatim (namespace MillsCore, lines 33-10354) from open-math-agents/proofs/Erdos687.erdos_687.parts.iii.R4.H1.R1.H2.lean (Apache-2.0),
-- which adapts the Vinogradov-style zero-free region of Mills.exists-prime.R1.H1.

namespace MillsCore
open AnalyticOnNhd renaming sum_divisor_le → p8
open AntitoneOn renaming sum_le_integral → lx
open ArithmeticFunction renaming moebius → c8, abs_moebius_le_one → gg, LSeries_vonMangoldt_eq_deriv_riemannZeta_div → ka, LSeriesSummable_moebius_iff → mf, vonMangoldt → ph, map_zero → ql
open Chebyshev renaming theta → j9
open Complex renaming abs_im_le_norm → a6, norm_real → ba, norm_le_abs_re_add_abs_im → b6, abs_re_le_norm → cm, norm_conj → d4, exp → d6, norm_cpow_eq_rpow_re_of_pos → e9, continuous_re → f0, norm_natCast → gf, cpow_def_of_ne_zero → gq, norm_deriv_le_of_forall_mem_sphere_norm_le → gu, exp_add → jc
open Complex renaming normSq_apply → jl, normSq_eq_norm_sq → jo, cpow_add → js, summable_one_div_nat_cpow → j7, ofReal_log → j8, exp_eq_one_iff → ke, re → kl, mul_conj' → km, ext → kn, norm_I → kr, norm_exp_ofReal_mul_I → k9, norm_intCast → lf
open Complex renaming ofReal_cpow → lq, conj_ofReal → lr, I → lu, norm_le_of_forall_mem_frontier_norm_le → me, cpow_ne_zero_iff_of_exponent_ne_zero → mm, exp_zero → m1, exp_conj → m2, ofReal_natCast → m7, conj_I → n1, exp_nat_mul → n9, re_le_norm → ot, ofReal_exp → ou
open Complex renaming zero_cpow → o7, ofReal_re → o8, borelCaratheodory_zero → pg, norm_exp → p5, cpow_one → p6, re_tsum → qk, reCLM → rl, mem_reProdIm → r9
open Continuous renaming aestronglyMeasurable → kk
open ContinuousAt renaming continuousWithinAt → ie, mul → p4
open ContinuousOn renaming intervalIntegrable → el, log → p3
open DifferentiableAt renaming differentiableWithinAt → c3, div → ld, fun_sum → mj
open DifferentiableOn renaming diffContOnCl → i2, analyticOnNhd → pe
open DifferentiableWithinAt renaming sub → qr
open ENat renaming recTopCoe → n0
open Equiv renaming Perm → jh
open Filter renaming Eventually → cz, univ_mem → nj
open Filter.Eventually renaming of_forall → bj
open Fin renaming castAdd → i0, natAdd → jg, sum_univ_eq_sum_range → md, addCases → ni
open Finset renaming mem_filter → ah, sum_congr → ai, sum_le_sum → ao, sum_le_sum_of_subset_of_nonneg → aq, mem_Icc → ar, sum_const → a9, mul_sum → bc, range → bk, mem_product → bm, mem_range → bw, mem_coe → b9, card_le_card → cf
open Finset renaming sum_nonneg → cj, card_le_card_of_injOn → ck, mem_image → cr, sum_add_distrib → cu, sum_fiberwise_of_maps_to → cx, Ico_add_one_right_eq_Icc → cy, sum_range_succ → dk, sum_sub_distrib → dn, sum_Ico_eq_sum_range → dq, mem_image_of_mem → dv, sum_comm → d0, sum_product → ep
open Finset renaming sum_div → ew, card_le_mul_card_image → e7, card_range → fa, prod_pow_eq_pow_sum → fp, sum_range_succ' → fq, mem_insert → fv, sum_mul_sum → f8, sum_filter_add_sum_filter_not → gm, sum_mul → g3, mem_Ico → g4, sum_insert → ic, prod_ne_zero_iff → ix
open Finset renaming prod_le_prod → iy, card_product → iz, card_univ → i1, sum_filter → jf, prod_univ_sum → jk, range_subset_range → jn, card_filter → j6, sum_neg_distrib → kc, card_biUnion_le → kd, coe_filter → kj, mem_Ioo → kp, mem_Ioc → kq
open Finset renaming sum_empty → k8, single_le_sum → lb, prod_nonneg → l1, mem_biUnion → l5, prod_const → mi, prod_mul_distrib → my, mem_univ → ng, card_filter_le → nh, sum_singleton → nw, mem_singleton → nx, filter_filter → ny, induction_on → n7
open Finset renaming card_eq_zero → n8, prod_insert → os, prod_congr → o6, sum_eq_sum_Ico_succ_bot → pd, sum_image → py, sum_apply → pz, mem_union → p0, filter_eq_empty_iff → qn, card_image_of_injOn → qo, sum_range_reflect → q4, subset_union_left → q5, Icc → q6
open Finset renaming mem_powersetCard → rk, sum_range_sub' → r0, sum_range_sub → r6, filter_subset → r7, card_union_le → r8, range_eq_Ico → sw, Ioc_eq_empty → s0
open Fintype renaming piFinset → dz, mem_piFinset → gd, card_fin → jr, card_piFinset → kz, prod_ite_eq' → r5
open Function renaming Injective → l0, comp → mx, support → m0, mem_support → nv, uncurry → px
open Int renaming card_Icc → ky, toNat_of_nonneg → ll, fract → ln, toNat_natCast → mh, emod_nonneg → nd, emod_add_mul_ediv → nf, mul_ediv_cancel' → nr, lt_floor_add_one → nt, emod_lt_of_pos → oq, floor_le → pc, eq_zero_of_abs_lt_dvd → qx
open LSeries renaming term → dt, term_of_ne_zero → rj, norm_term_eq → r4
open List renaming ofFn → qi
open MeasureTheory renaming integral_const_mul → ov, setIntegral_const → o5
open MeromorphicOn renaming divisor → bn, divisor_apply → qh
open Metric renaming mem_closedBall → dj
open Multiset renaming prod_X_sub_X_eq_sum_esymm → oe
open Nat renaming cast_nonneg → av, eq_zero_or_pos → c7, pow_le_pow_left → ec, log → ed, ceil_lt_add_one → ef, gcd → et, mul_le_mul_left → fu, le_ceil → f9, pow_le_pow_right → ga, mul_le_mul_right → gb, mul_le_mul → gl, mul_div_cancel' → gp
open Nat renaming le_of_dvd → g1, lt_floor_add_one → g8, cast_sub → il, find → iw, one_le_iff_ne_zero → i8, log_mono_right → ja, floor_le → ju, card_Icc → jv, pos_of_dvd_of_pos → kx, div_le_self → lj, cast_analyticOrderNatAt → lk, one_le_div_iff → lz
open Nat renaming lcm → mc, cast_zero → mw, mem_divisors → mz, lt_succ_iff → nc, factorial_le_pow → nq, zero_le → n5, pow_log_le_self → n6, exists_prime_lt_and_le_two_mul → od, add_sub_cancel → oo, lt_succ_of_le → o3, gcd_dvd_right → o4, cast_mul → pb
open Nat renaming gcd_dvd_left → pv, one_le_pow → qv, add_le_add → qw, le_floor → rv, cast_pow → rx, cast_one → ry, card_Ioc → rz, ceil → s9
open Ne renaming symm → qg
open Pi renaming zero_apply → om, add_apply → pa, sub_apply → rt, neg_apply → ru
open Polynomial renaming roots_multiset_prod_X_sub_C → nk, X → rr
open Prod renaming mk → qf, ext → s7
open Prod.mk renaming injEq → j5
open Real renaming log → aa, exp → af, sqrt → ak, rpow_le_rpow_of_exponent_le → al, norm_eq_abs → au, log_le_log → a5, log_nonneg → bd, exp_add → bs, exp_pos → bx, log_le_sub_one_of_pos → bz, exp_le_exp → b4, one_sub_inv_le_log_of_pos → b5
open Real renaming log_mul → ca, log_pow → cq, add_one_le_exp → cw, rpow_le_rpow_of_nonpos → c1, pi → c2, rpow_add → c6, rpow_def_of_pos → c9, rpow_natCast → da, exp_nat_mul → db, rpow_pos_of_pos → dc, sqrt_nonneg → df, sqrt_le_sqrt → dg
open Real renaming rpow_le_rpow → dh, pi_pos → du, le_log_iff_exp_le → d5, rpow_mul → d7, rpow_nonneg → ei, sin → en, log_pos → eo, rpow_le_one_of_one_le_of_nonpos → er, one_le_rpow → e5, mul_rpow → e6, rpow_one → fi, sqrt_sq → fk
open Real renaming exp_log → fl, cos → fo, sqrt_eq_rpow → ft, mul_self_sqrt → f5, log_two_gt_d9 → f6, exp_one_lt_d9 → f7, sin_pos_of_pos_of_lt_pi → gh, summable_nat_rpow → gr, rpow_inv_natCast_pow → g2, log_div → ik, sqrt_pos → iu, rpow_neg → iv
open Real renaming exp_one_gt_d9 → i9, pi_gt_three → jq, exp_le_one_iff → jt, pi_lt_four → j3, circleAverage → j4, log_exp → kt, le_sqrt_of_sq_le → ku, exp_neg → kv, tsum_le_of_sum_range_le → lh, sq_sqrt → ly, sqrt_mul → mv, log_lt_iff_lt_exp → m6
open Real renaming log_le_rpow_div → np, one_rpow → oi, log_rpow → oj, rpow_neg_one → o2, pi_ne_zero → qd, one_le_exp → qe, zero_rpow → qu, rpow_sub → rg, log_natCast_nonneg → rh, div_rpow → ri, tendsto_log_atTop → rm, neg_one_le_sin → sv
open Set renaming Finite → bt, mem_setOf_eq → eh, uIcc_of_le → gj, Icc → i7, indicator_of_notMem → j2, uIcc → ko, Ioc → mb, indicator → mq, Ioc_subset_Icc_self → mr, indicator_of_mem → nn, InjOn → oh, mem_ofPred_eq → o1
open Set renaming MapsTo → q1, mem_singleton_iff → rq
open Set.Finite renaming mem_toFinset → an, coe_toFinset → rf
open Summable renaming of_nonneg_of_le → d9, tsum_le_tsum → ks, of_norm_bounded → q0
open ZMod renaming intCast_zmod_eq_zero_iff_dvd → fh, natCast_eq_zero_iff → qz
open intervalIntegral renaming integral_const_mul → cv, integral_of_le → ek, norm_integral_le_of_norm_le → fc, integral_mono_on → ff, norm_integral_le_of_norm_le_const → gs, integral_add_adjacent_intervals → gz, integral_congr → ia, integral_comp_neg → oc, integral_div → pk, integral_add → pl
alias ab := mul_le_mul_of_nonneg_left
alias ag := mul_le_mul_of_nonneg_right
alias aj := pow_le_pow_left₀
alias aw := norm_nonneg
alias ax := div_le_div_iff₀
alias ay := div_le_iff₀
alias a4 := div_le_div_of_nonneg_right
alias a7 := abs_of_pos
alias a8 := mul_le_mul
alias bb := div_le_div_of_nonneg_left
alias bf := finsum_mem_eq_finite_toFinset_sum
alias bg := differentiable_riemannZeta₁
alias bh := abs_of_nonneg
alias bl := le_div_iff₀
alias bo := norm_mul
alias bq := le_max_left
alias br := le_trans
alias bu := differentiableAt_id
alias b7 := mul_nonneg
alias b8 := dist_eq_norm
alias cb := sub_ne_zero
alias cd := le_max_right
alias cp := nsmul_eq_mul
alias ct := riemannZeta_ne_zero_of_one_le_re
alias c4 := sq_nonneg
alias c5 := norm_sum_le
alias de := abs_sub_abs_le_abs_sub
alias di := mul_one
alias dm := continuous_const
alias dr := one_div_le_one_div_of_le
alias ds := norm_add_le
alias dw := div_le_one
alias dx := one_le_pow₀
alias dy := congrArg
alias d8 := pow_le_pow_iff_left₀
alias eg := abs_nonneg
alias ej := norm_sub_le
alias ez := continuousOn_const
alias e8 := add_le_add
alias fb := pow_pos
alias fe := div_nonneg
alias fj := lt_of_lt_of_le
alias fm := analyticOrderAt_eq_zero
alias fw := isOpen_compl_singleton
alias fx := smul_eq_mul
alias fy := pow_le_pow_right₀
alias gn := summable_nat_add_iff
alias gv := mul_assoc
alias gw := norm_tsum_le_tsum_norm
alias gx := mul_comm
alias gy := congrFun
alias g5 := abs_of_neg
alias g6 := tendsto_const_nhds
alias g7 := norm_pos_iff
alias g9 := logDeriv_apply
alias ib := integrable_exp_neg_mul_sq
alias ig := le_or_gt
alias ij := add_zero
alias iq := one_mul
alias i3 := sub_self
alias i4 := norm_div
alias i5 := mul_pow
alias i6 := le_of_eq
alias jb := mul_div_cancel_left₀
alias jd := div_eq_mul_one_div
alias je := differentiableAt_riemannZeta
alias ji := mul_pos
alias jj := abs_sub_comm
alias jm := mul_div_assoc
alias jw := norm_zero
alias jx := div_eq_mul_inv
alias jy := zero_add
alias jz := one_div
alias j0 := add_sub_cancel_left
alias j1 := abs_neg
alias kb := intervalIntegrable_const
alias kg := sub_zero
alias kh := mul_one_div_cancel
alias ki := div_mul_eq_mul_div
alias k0 := pow_nonneg
alias k1 := mul_ne_zero
alias k5 := measurableSet_Ioi
alias k6 := le_abs_self
alias k7 := finsum_eq_sum_of_support_subset
alias la := norm_pow
alias lg := le_of_mul_le_mul_left
alias lv := finsum_nonneg
alias l6 := tendsto_natCast_atTop_atTop
alias l7 := pow_ne_zero
alias l8 := div_pow
alias l9 := dist_zero_right
alias ma := continuous_iff_continuousAt
alias mg := riemannZeta_eq_inv_sub_mul
alias ml := div_div_eq_mul_div
alias mn := eq_or_lt_of_le
alias mo := div_pos
alias m3 := mem_ball_zero_iff
alias m4 := isLittleO_log_rpow_atTop
alias m5 := intervalIntegrable_iff_integrableOn_Ioc_of_le
alias m8 := mul_one_div
alias m9 := map_sum
alias na := lt_div_iff₀
alias nb := harmonic_le_one_add_log
alias nm := differentiableAt_const
alias n2 := isOpen_lt
alias n3 := closure_ball
alias n4 := abs_mul
alias oa := sub_nonneg
alias ob := pow_succ
alias og := zeta_eq_tsum_one_div_nat_add_one_cpow
alias ow := sub_eq_zero
alias ox := pow_mul
alias oy := pow_add
alias oz := logDeriv_congr_nhds
alias o0 := analyticOrderAt_mul
alias o9 := tendsto_zero_iff_norm_tendsto_zero
alias pj := tsum_mul_left
alias pn := integral_rpow
alias po := hasDerivAt_id
alias pq := dist_triangle
alias ps := continuous_id
alias p7 := riemannZeta_ne_zero_of_one_lt_re
alias p9 := neg_div
alias qa := mul_div_cancel₀
alias qb := map_mul
alias qc := div_mul_cancel₀
alias qj := LSeries_one_mul_Lseries_moebius
alias qm := one_le_mul_of_one_le_of_one_le
alias qs := norm_sub_norm_le
alias qt := measurable_const
alias qy := hasDerivAt_ofReal_cpow_const
alias q7 := zero_lt_one
alias q8 := slope_def_field
alias q9 := pow_sum_div_card_le_sum_pow
alias ra := norm_prod
alias rb := mul_eq_zero
alias rd := integrableOn_Ioi_rpow_of_lt
alias rn := LSeries_one_eq_riemannZeta
alias ro := sub_eq_add_neg
alias rp := mul_div_assoc'
alias r2 := neg_abs_le
alias r3 := div_eq_iff
alias se := riemannZeta_one_ne_zero
alias sf := one_pow
alias sg := neg_zero
alias sh := mul_lt_mul_of_pos_right
alias si := lt_or_ge
alias sj := logDeriv_prod
alias sm := le_of_forall_pos_le_add
alias sn := integral_complex_ofReal
alias ss := div_neg
alias su := div_le_div₀
alias s3 := tendsto_rpow_neg_atTop
alias s4 := convex_halfSpace_re_gt
alias s5 := analyticOn_riemannZeta
alias tf := logDeriv_mul
alias tg := logDeriv_div
alias th := finsum_mem_coe_finset
alias ti := dslope_of_ne
alias ub := tendsto_nhds_unique
alias uc := one_div_pos
alias ud := mul_add
alias ue := abs_pos

section
namespace bt.au4
open Finset
def sig (k s:ℕ) (x:Fin s->ℤ):Fin k->ℤ:=fun j=>∑ i,x i^(j.val+1)
abbrev tc (s:ℕ) (A:Finset ℤ):Finset (Fin s->ℤ):=dz fun _:Fin s=>A
def J (k s:ℕ) (A:Finset ℤ):ℕ:=
 ((tc s A ×ˢ tc s A).filter fun xy=>sig k s xy.1=sig k s xy.2).card
def Nf (k s:ℕ) (A:Finset ℤ) (h:Fin k->ℤ):ℕ:=((tc s A).filter fun x=>sig k s x=h).card
lemma aia (k s:ℕ) (A:Finset ℤ) (g:(Fin k->ℤ)->ℕ):
  ∑ h∈(tc s A).image (sig k s),Nf k s A h*g h=∑ x∈tc s A,g (sig k s x):=by
 classical
 rw[<- cx (s:=tc s A) (t:=(tc s A).image (sig k s))
  (g:=sig k s) (fun x hx=>dv _ hx)]
 apply ai rfl
 intro h _
 rw[ai rfl (g:=fun _=>g h) (fun x hx=>by rw[(ah.mp hx).2]),
  a9,fx,Nf]
lemma ac1 (k s:ℕ) (A:Finset ℤ) (m:Fin k->ℤ):
  ((tc s A ×ˢ tc s A).filter fun xy=>sig k s xy.1-sig k s xy.2=m).card=
   ∑ x∈tc s A,Nf k s A (sig k s x-m):=by
 classical
 rw[j6,ep]
 apply ai rfl
 intro x _
 rw[Nf,j6]
 apply ai rfl
 intro y _
 congr 1
 apply propext
 constructor
 ·intro h; rw[<- h]; abel
 ·intro h; rw[h]; abel
lemma aq7 (k s:ℕ) (A:Finset ℤ):
  J k s A=∑ h∈(tc s A).image (sig k s),Nf k s A h^2:=by
 have h1:=ac1 k s A 0
 simp only[kg,ow] at h1
 rw[J,h1,<- aia k s A (fun h=>Nf k s A h)]
 apply ai rfl; intro h _; ring
lemma am3 {k s:ℕ} {A:Finset ℤ} {h:Fin k->ℤ} (hh:h∉(tc s A).image (sig k s)):
  Nf k s A h=0:=by
 rw[Nf,n8,qn]
 intro x hx hxh
 exact hh (hxh ▸ dv _ hx)
theorem x5 (k s:ℕ) (A:Finset ℤ) (m:Fin k->ℤ):
  ((tc s A ×ˢ tc s A).filter fun xy=>sig k s xy.1-sig k s xy.2=m).card<=J k s A:=by
 classical
 set H:=(tc s A).image (sig k s) with hH
 rw[ac1,<- aia k s A (fun h=>Nf k s A (h-m)),aq7]
 have adh:∑ h∈H,Nf k s A (h-m)^2<=∑ h∈H,Nf k s A h^2:=by
  have hinj:oh (fun h:Fin k->ℤ=>h-m) H:=fun a _ b _ hab=>by
   simpa using hab
  rw[<- py (f:=fun h=>Nf k s A h^2) (g:=fun h=>h-m) hinj]
  calc ∑ h∈H.image (fun h=>h-m),Nf k s A h^2
    <= ∑ h∈H.image (fun h=>h-m) ∪ H,Nf k s A h^2:=
        Finset.sum_le_sum_of_subset q5
   _ = ∑ h∈H,Nf k s A h^2:=by
       symm
       apply Finset.sum_subset Finset.subset_union_right
       intro h _ hh
       rw[am3 hh]; simp
 have azl:∀ h∈H,2*(Nf k s A h*Nf k s A (h-m))<=
   Nf k s A h^2+Nf k s A (h-m)^2:=by
  intro h _
  nlinarith[c4 ((Nf k s A h:ℤ)-Nf k s A (h-m))]
 have h2:=ao azl
 rw[<- bc,cu] at h2
 rw[<- hH]
 omega
section Newton
variable {F:Type*} [Field F]
theorem ac9 {k:ℕ} (hk:∀ j:ℕ,0<j->j<=k->(j:F)≠0)
  {u v:Fin k->F} (h:∀ j:ℕ,0<j->j<=k->∑ i,u i^j=∑ i,v i^j):
  ∀ j ≤ k,(univ.val.map u).esymm j=(univ.val.map v).esymm j:=by
 intro j
 induction j using Nat.strong_induction_on with
 | _ j ih=>
  intro hj
  rcases c7 j with rfl | hj0
  ·simp[Multiset.esymm]
  have key:∀ w:Fin k->F,(j:F)*(univ.val.map w).esymm j=(-1)^(j+1)*
    ∑ a∈antidiagonal j with a.1<j,
     (-1)^a.1*(univ.val.map w).esymm a.1*∑ i,w i^a.2:=by
   intro w
   have:=dy (MvPolynomial.aeval w) (MvPolynomial.mul_esymm_eq_sum (Fin k) F j)
   simp only[qb,m9,map_pow,map_neg,map_one,map_natCast,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,MvPolynomial.psum,MvPolynomial.aeval_X] at this
   exact this
  have e:(j:F)*(univ.val.map u).esymm j=(j:F)*(univ.val.map v).esymm j:=by
   rw[key u,key v]
   congr 1
   apply ai rfl
   intro a ha
   rw[ah,Finset.HasAntidiagonal.mem_antidiagonal] at ha
   rw[ih a.1 ha.2 (by omega),h a.2 (by omega) (by omega)]
  exact mul_left_cancel₀ (hk j hj0 hj) e
theorem abb {k:ℕ} (hk:∀ j:ℕ,0<j->j<=k->(j:F)≠0)
  {u v:Fin k->F} (h:∀ j:ℕ,0<j->j<=k->∑ i,u i^j=∑ i,v i^j):
  univ.val.map u=univ.val.map v:=by
 have azm:((univ.val.map u).map fun t=>rr-Polynomial.C t).prod=
   ((univ.val.map v).map fun t=>rr-Polynomial.C t).prod:=by
  rw[oe,oe]
  simp only[Multiset.card_map,Finset.card_val,i1,jr]
  apply ai rfl
  intro j hj
  rw[ac9 hk h j (by simpa [nc] using hj)]
 have:=dy Polynomial.roots azm
 rwa[nk,nk] at this
theorem v3 {k:ℕ} (hk:∀ j:ℕ,0<j->j<=k->(j:F)≠0)
  (U:Finset (Fin k->F)) (c:ℕ->F)
  (hU:∀ u∈U,∀ j:ℕ,0<j->j<=k->∑ i,u i^j=c j):U.card<=k.factorial:=by
 classical
 rcases U.eq_empty_or_nonempty with rfl | ⟨am4,azn⟩
 ·simp
 have uj:U.image qi ⊆ (qi am4).permutations.toFinset:=by
  intro l hl
  rw[cr] at hl
  obtain ⟨u,hu,rfl⟩:=hl
  rw[List.mem_toFinset,List.mem_permutations,<- Multiset.coe_eq_coe,<- Fin.univ_val_map,
   <- Fin.univ_val_map]
  exact abb hk
   (fun j hj0 hj=>(hU u hu j hj0 hj).trans (hU am4 azn j hj0 hj).symm)
 calc U.card=(U.image qi).card:=
       (Finset.card_image_of_injective _ List.ofFn_injective).symm
  _<=(qi am4).permutations.toFinset.card:=cf uj
  _<=(qi am4).permutations.length:=List.toFinset_card_le _
  _=k.factorial:=by rw[List.length_permutations,List.length_ofFn]
end Newton
lemma afx (a b:ℤ) (j:ℕ):b^2∣(a+b)^j-a^j-j*a^(j-1)*b:=by
 obtain ⟨q,hq⟩:=Polynomial.binomExpansion (rr^j:Polynomial ℤ) a b
 simp only[Polynomial.eval_pow,Polynomial.eval_X,Polynomial.derivative_X_pow,
  Polynomial.eval_mul,Polynomial.eval_C] at hq
 exact ⟨q,by rw[hq]; ring⟩
theorem ali {p:ℕ} (hp:p.Prime) {k:ℕ} (hpk:k<p) {m:ℕ} (hm:1<=m)
  {u w:Fin k->ℤ} (aat:∀ i j,i≠j->¬ (p:ℤ)∣u i-u j)
  (hσ:∀ j:ℕ,0<j->j<=k->
   (p:ℤ)^(m+1)∣∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j):
  ∀ i,(p:ℤ)∣w i:=by
 have:=Fact.mk hp
 have h1:∀ j:ℕ,0<j->j<=k->(p:ℤ)∣∑ i,(j:ℤ)*u i^(j-1)*w i:=by
  intro j hj0 hjk
  have hd:=hσ j hj0 hjk
  have zr:(p:ℤ)^(m+1)∣∑ i,((u i+(p:ℤ)^m*w i)^j-u i^j-
    j*u i^(j-1)*((p:ℤ)^m*w i)):=by
   apply Finset.dvd_sum
   intro i _
   refine dvd_trans ?_ (afx (u i) ((p:ℤ)^m*w i) j)
   rw[i5,<- ox]
   exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hsum:∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j=
    ∑ i,((u i+(p:ℤ)^m*w i)^j-u i^j-j*u i^(j-1)*((p:ℤ)^m*w i))+
    (p:ℤ)^m*∑ i,(j:ℤ)*u i^(j-1)*w i:=by
   rw[bc,<- dn,<- cu]
   apply ai rfl
   intro i _
   ring
  rw[hsum] at hd
  have h3:=(dvd_add_right zr).mp hd
  rw[ob] at h3
  exact (mul_dvd_mul_iff_left (l7 m (by exact_mod_cast hp.ne_zero))).mp h3
 have hinj:l0 fun i=>(u i:ZMod p):=by
  intro i j hij
  by_contra te
  apply aat i j te
  rw[<- fh]
  push_cast
  exact ow.mpr hij
 have h2:∀ e:Fin k,∑ i,(u i:ZMod p)^(e:ℕ)*(w i:ZMod p)=0:=by
  intro e
  have:=h1 (e+1) (by omega) (by omega)
  rw[<- fh] at this
  push_cast at this
  try simp only[oo] at this
  have te:((e:ℕ)+1:ZMod p)≠0:=by
   have h5:(((e:ℕ)+1:ℕ):ZMod p)≠0:=by
    rw[Ne,qz]
    intro aq8
    have:=g1 (by omega) aq8
    omega
   exact_mod_cast h5
  simp_rw[gv] at this
  rw[<- bc] at this
  exact (rb.mp this).resolve_left te
 have a3f:(Matrix.vandermonde fun i=>(u i:ZMod p)).transpose.det≠0:=by
  rw[Matrix.det_transpose,Matrix.det_vandermonde]
  apply ix.mpr
  intro i _
  apply ix.mpr
  intro j hj
  exact cb.mpr (fun h=>(ne_of_gt (Finset.mem_Ioi.mp hj)) (hinj h))
 have hmv:Matrix.mulVec (Matrix.vandermonde fun i=>(u i:ZMod p)).transpose
   (fun i=>(w i:ZMod p))=0:=by
  ext e
  simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.vandermonde_apply,
   om]
  exact h2 e
 have hz:=Matrix.eq_zero_of_mulVec_eq_zero a3f hmv
 intro i
 have hi:=gy hz i
 simp only[om] at hi
 rwa[fh] at hi
lemma afy (k:ℕ):∑ j:Fin k,(k-1-j.val)=k*(k-1)/2:=by
 rw[md (fun j=>k-1-j) k,q4 (fun j=>j) k,
  Finset.sum_range_id]
theorem ajj {p:ℕ} (hp:p.Prime) {k:ℕ} (hpk:k<p) (I:Finset ℤ)
  (hI:∀ a∈I,∀ b∈I,(p:ℤ)^k∣a-b->a=b) (c:Fin k->ℤ):
  ((tc k I).filter fun u=>(∀ i j,i≠j->¬ (p:ℤ)∣u i-u j)∧
    ∀ j:Fin k,(p:ℤ)^(j.val+1)∣sig k k u j-c j).card<=
   k.factorial*p^(k*(k-1)/2):=by
 classical
 have:=Fact.mk hp
 have zc:(0:ℤ)<p:=by exact_mod_cast hp.pos
 set U := (tc k I).filter fun u=>(∀ i j,i≠j->¬ (p:ℤ)∣u i-u j)∧
       ∀ j:Fin k,(p:ℤ)^(j.val+1)∣sig k k u j-c j with hU
 set e:(Fin k->ℤ)->(Fin k->ℤ):=fun u j=>
  ((sig k k u j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val) with he
 set box:=dz fun j:Fin k=>Finset.Ico (0:ℤ) ((p:ℤ)^(k-1-j.val))
  with ae7
 have ae8:U.image e ⊆ box:=by
  intro b hb
  rw[cr] at hb
  obtain ⟨u,_,rfl⟩:=hb
  rw[ae7,gd]
  intro j
  rw[g4]
  have hq:(0:ℤ)<(p:ℤ)^(k-1-j.val):=fb zc _
  exact ⟨nd _ hq.ne',oq _ hq⟩
 have azo:box.card=p^(k*(k-1)/2):=by
  rw[ae7,kz]
  simp only[Int.card_Ico,kg]
  rw[<- afy,<- fp]
  apply o6 rfl
  intro j _
  rw[<- rx,mh]
 have yu:∀ b∈U.image e,(U.filter fun u=>e u=b).card<=k.factorial:=by
  intro b _
  set Fb:=U.filter fun u=>e u=b with hFb
  set r:(Fin k->ℤ)->(Fin k->ZMod p):=fun u i=>(u i:ZMod p) with hr
  have azp:∀ u∈Fb,∀ v∈Fb,∀ j:Fin k,
    (p:ℤ)^k∣sig k k v j-sig k k u j:=by
   intro u hu v hv j
   rw[hFb,ah] at hu hv
   have hdu:=(ah.mp hu.1).2.2 j
   have hdv:=(ah.mp hv.1).2.2 j
   have am5:((sig k k u j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val)=
     ((sig k k v j-c j)/(p:ℤ)^(j.val+1)) % (p:ℤ)^(k-1-j.val):=by
    have h1:=gy hu.2 j
    have h2:=gy hv.2 j
    simp only[he] at h1 h2
    rw[h1,h2]
   have hd:=Int.ModEq.dvd am5
   have hk:(p:ℤ)^k=(p:ℤ)^(j.val+1)*(p:ℤ)^(k-1-j.val):=by
    rw[<- oy]; congr 1; omega
   rw[hk]
   have e1:=nr hdu
   have e2:=nr hdv
   have:sig k k v j-sig k k u j=(p:ℤ)^(j.val+1)*
     ((sig k k v j-c j)/(p:ℤ)^(j.val+1)-
      (sig k k u j-c j)/(p:ℤ)^(j.val+1)):=by
    rw[mul_sub,e1,e2]; ring
   rw[this]
   exact mul_dvd_mul_left _ hd
  have au6:oh r Fb:=by
   intro u hu v hv a3g
   have huU:u∈U:=(ah.mp hu).1
   have aat:∀ i j,i≠j->¬ (p:ℤ)∣u i-u j:=
    (ah.mp huU).2.1
   have azq:∀ i,(p:ℤ)∣v i-u i:=by
    intro i
    have:=gy a3g i
    simp only[hr] at this
    rw[<- fh]
    push_cast
    rw[this,i3]
   have a3h:∀ m:ℕ,1<=m->m<=k->∀ i,(p:ℤ)^m∣v i-u i:=by
    intro m hm1
    induction m,hm1 using Nat.le_induction with
    | base=>intro _; simpa using azq
    | succ m hm ih=>
     intro hmk
     have ih':=ih (by omega)
     set w:Fin k->ℤ:=fun i=>(v i-u i)/(p:ℤ)^m with hw
     have hvw:∀ i,v i=u i+(p:ℤ)^m*w i:=by
      intro i
      simp only[hw]
      rw[nr (ih' i)]; ring
     have hσ:∀ j:ℕ,0<j->j<=k->
       (p:ℤ)^(m+1)∣∑ i,(u i+(p:ℤ)^m*w i)^j-∑ i,u i^j:=by
      intro j hj0 hjk
      have h:=azp u hu v hv ⟨j-1,by omega⟩
      simp only[sig] at h
      rw[show j-1+1=j by omega] at h
      simp_rw[<- hvw]
      exact dvd_trans (pow_dvd_pow _ hmk) h
     have hpw:=ali hp hpk (by omega) aat hσ
     intro i
     rw[hvw i,j0,ob]
     exact mul_dvd_mul_left _ (hpw i)
   funext i
   rcases c7 k with hk0 | hk0
   ·subst hk0; exact Fin.elim0 i
   have hk:=a3h k hk0 le_rfl i
   have hui:u i∈I:=gd.mp (ah.mp huU).1 i
   have hvU:v∈U:=(ah.mp hv).1
   have hvi:v i∈I:=gd.mp (ah.mp hvU).1 i
   exact (hI _ hvi _ hui hk).symm
  rw[<- qo au6]
  set c':ℕ->ZMod p:=fun j=>if h:j-1<k then (c ⟨j-1,h⟩:ZMod p) else 0 with hc'
  apply v3 (F:=ZMod p) _ _ c'
  ·intro v hv j hj0 hjk
   rw[cr] at hv
   obtain ⟨u,hu,rfl⟩:=hv
   have huU:u∈U:=(ah.mp hu).1
   have hd:=(ah.mp huU).2.2 ⟨j-1,by omega⟩
   have hd1:(p:ℤ)∣sig k k u ⟨j-1,by omega⟩-c ⟨j-1,by omega⟩:=
    dvd_trans (dvd_pow_self _ (by omega)) hd
   rw[<- fh,Int.cast_sub,ow] at hd1
   simp only[sig] at hd1
   rw[show j-1+1=j by omega] at hd1
   push_cast at hd1
   simp only[hr,hc',dif_pos (show j-1<k by omega)]
   exact hd1
  ·intro j hj0 hjk
   rw[Ne,qz]
   intro aq8
   have:=g1 hj0 aq8
   omega
 calc U.card<=k.factorial*(U.image e).card:=e7 U _ yu
  _<=k.factorial*box.card:=fu _ (cf ae8)
  _=k.factorial*p^(k*(k-1)/2):=by rw[azo]
lemma afz {s:ℕ} (x:Fin s->ℤ) (c:ℤ) (j:ℕ):
  ∑ i,(x i+c)^j=∑ l∈range (j+1),(∑ i,x i^l)*c^(j-l)*(j.choose l):=by
 simp_rw[add_pow,g3]
 rw[d0]
lemma aiv {s k:ℕ} {x y:Fin s->ℤ}
  (h:∀ l:ℕ,0<l->l<=k->∑ i,x i^l=∑ i,y i^l) (c:ℤ):
  ∀ j:ℕ,j<=k->∑ i,(x i+c)^j=∑ i,(y i+c)^j:=by
 intro j hj
 rw[afz,afz]
 apply ai rfl
 intro l hl
 rw[bw] at hl
 rcases c7 l with rfl | hl0
 ·simp
 ·rw[h l hl0 (by omega)]
theorem zi {k s:ℕ} (x y:Fin s->ℤ) (c:ℤ):
  sig k s (fun i=>x i+c)=sig k s (fun i=>y i+c)↔sig k s x=sig k s y:=by
 have key:∀ (x y:Fin s->ℤ) (c:ℤ),sig k s x=sig k s y->
   sig k s (fun i=>x i+c)=sig k s (fun i=>y i+c):=by
  intro x y c tv
  funext j
  have h:∀ l:ℕ,0<l->l<=k->∑ i,x i^l=∑ i,y i^l:=by
   intro l hl0 hlk
   have:=gy tv ⟨l-1,by omega⟩
   simp only[sig] at this
   rwa[show l-1+1=l by omega] at this
  exact aiv h c (j.val+1) j.isLt
 constructor
 ·intro hc
  have:=key _ _ (-c) hc
  simpa using this
 ·exact key x y c
section Fourier
open Complex
def phi (k:ℕ) (x:ℤ):Fin k->ℤ:=fun j=>x^(j.val+1)
lemma abn (k s:ℕ) (x:Fin s->ℤ):sig k s x=∑ i,phi k (x i):=by
 funext j
 simp[sig,phi,pz]
noncomputable def ch (M:ℕ) {k:ℕ} (a:Fin k->ℕ) (n:Fin k->ℤ):ℂ:=
 d6 (2*c2*I*(((∑ j,(a j:ℤ)*n j:ℤ):ℂ)/M))
lemma af0 (M:ℕ) {k:ℕ} (a:Fin k->ℕ) (n n':Fin k->ℤ):
  ch M a (n+n')=ch M a n*ch M a n':=by
 unfold ch
 rw[<- jc]
 congr 1
 simp only[pa,ud,cu]
 push_cast
 ring
lemma auc (M:ℕ) {k:ℕ} (a:Fin k->ℕ):ch M a 0=1:=by
 simp[ch]
lemma au8 (M:ℕ) {k:ℕ} (a:Fin k->ℕ) (n:Fin k->ℤ):
  ch M a (-n)=(starRingEnd ℂ) (ch M a n):=by
 unfold ch
 rw[<- m2]
 congr 1
 simp only[ru,mul_neg,kc,qb,map_div₀,map_natCast,
  map_intCast,lr,n1,map_ofNat]
 push_cast
 ring
lemma au9 (M:ℕ) {k:ℕ} (a:Fin k->ℕ) {ι:Type*} (t:Finset ι) (v:ι->Fin k->ℤ):
  ch M a (∑ i∈t,v i)=∏ i∈t,ch M a (v i):=by
 classical
 refine n7 t ?_ ?_
 ·simp[auc]
 ·intro i t hi ih
  rw[ic hi,os hi,af0,ih]
lemma alj (M:ℕ) (hM:0<M) (m:ℤ):
  ∑ b∈range M,d6 (2*c2*I*((((b:ℤ)*m:ℤ):ℂ)/M))=
   if (M:ℤ)∣m then (M:ℂ) else 0:=by
 have hM':(M:ℂ)≠0:=by exact_mod_cast hM.ne'
 obtain ⟨z,hz⟩:∃ z,z=d6 (2*c2*I*((m:ℂ)/M)):=⟨_,rfl⟩
 have hpow:∀ b:ℕ,d6 (2*c2*I*((((b:ℤ)*m:ℤ):ℂ)/M))=z^b:=by
  intro b
  rw[hz,<- n9]
  congr 1
  push_cast
  ring
 simp_rw[hpow]
 have hpi:(2*c2*I:ℂ)≠0:=by simp[qd,Complex.I_ne_zero]
 split_ifs with hd
 ·obtain ⟨t,rfl⟩:=hd
  have:z=1:=by
   rw[hz,ke]
   refine ⟨t, ?_⟩
   push_cast
   rw[jb _ hM']
   ring
  simp[this]
 ·have yp:z≠1:=by
   intro h1
   rw[hz,ke] at h1
   obtain ⟨t,ht⟩:=h1
   apply hd
   refine ⟨t, ?_⟩
   have h3:(2*c2*I)*((m:ℂ)/M)=(2*c2*I)*t:=by rw[ht]; ring
   have h4:=mul_left_cancel₀ hpi h3
   rw[r3 hM'] at h4
   have h5:((m:ℤ):ℂ)=(((M:ℤ)*t:ℤ):ℂ):=by rw[h4]; push_cast; ring
   exact_mod_cast h5
  have hzM:z^M=1:=by
   rw[hz,<- n9,ke]
   refine ⟨m, ?_⟩
   rw[gx,gv,qc _ hM']
   ring
  rw[geom_sum_eq yp,hzM,i3,zero_div]
lemma aud (M:ℕ) (hM:0<M) {k:ℕ} (n:Fin k->ℤ):
  ∑ a∈dz (fun _:Fin k=>range M),ch M a n=
   if ∀ j,(M:ℤ)∣n j then (M:ℂ)^k else 0:=by
 have ai7:∀ a:Fin k->ℕ,ch M a n=
   ∏ j,d6 (2*c2*I*(((((a j:ℕ):ℤ)*n j:ℤ):ℂ)/M)):=by
  intro a
  unfold ch
  rw[<- Complex.exp_sum]
  congr 1
  push_cast
  rw[ew,bc]
 simp_rw[ai7]
 rw[<- jk (fun _:Fin k=>range M)
  (fun j b=>d6 (2*c2*I*(((((b:ℕ):ℤ)*n j:ℤ):ℂ)/M)))]
 simp_rw[alj M hM]
 rw[Fintype.prod_ite_zero]
 split_ifs <;> simp
def Tc {β:Type*} (k s:ℕ) (U:Finset β) (g:β->Fin k->ℤ) (B:Finset ℤ):ℕ:=
 (((U ×ˢ U) ×ˢ (tc s B ×ˢ tc s B)).filter fun q=>
  g q.1.1+sig k s q.2.1=g q.1.2+sig k s q.2.2).card
noncomputable def Fs (M:ℕ) {k:ℕ} {β:Type*} (U:Finset β) (g:β->Fin k->ℤ)
  (a:Fin k->ℕ):ℂ:=
 ∑ u∈U,ch M a (g u)
noncomputable def fs (M k:ℕ) (B:Finset ℤ) (a:Fin k->ℕ):ℂ:=∑ x∈B,ch M a (phi k x)
lemma am6 (M k s:ℕ) (B:Finset ℤ) (a:Fin k->ℕ):
  ∑ x∈tc s B,ch M a (sig k s x)=fs M k B a^s:=by
 simp_rw[abn,au9]
 rw[fs,<- Fin.prod_const,jk]
lemma zs {α:Type*} (t:Finset α) (f:α->ℂ):
  ∑ q∈t ×ˢ t,f q.1*(starRingEnd ℂ) (f q.2)=
   (∑ x∈t,f x)*(starRingEnd ℂ) (∑ x∈t,f x):=by
 rw[ep,m9,f8]
lemma ahe (M:ℕ) (hM:0<M) {β:Type*} (k s:ℕ) (U:Finset β)
  (g:β->Fin k->ℤ) (B:Finset ℤ)
  (hb:∀ q∈(U ×ˢ U) ×ˢ (tc s B ×ˢ tc s B),∀ j,
   |(g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)) j|<M):
  (Tc k s U g B:ℂ)*(M:ℂ)^k=
   ∑ a∈dz (fun _:Fin k=>range M),
    Fs M U g a*(starRingEnd ℂ) (Fs M U g a)*
     (fs M k B a^s*(starRingEnd ℂ) (fs M k B a^s)):=by
 classical
 have h1:(Tc k s U g B:ℂ)*(M:ℂ)^k=
   ∑ q∈(U ×ˢ U) ×ˢ (tc s B ×ˢ tc s B),∑ a∈dz (fun _:Fin k=>range M),
    ch M a (g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)):=by
  rw[Tc,j6]
  push_cast
  rw[g3]
  apply ai rfl
  intro q hq
  rw[aud M hM]
  have avb:(∀ j,(M:ℤ)∣(g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)) j)↔
    g q.1.1+sig k s q.2.1=g q.1.2+sig k s q.2.2:=by
   constructor
   ·intro h
    rw[<- ow]
    funext j
    exact qx (h j) (hb q hq j)
   ·intro h j
    rw[h,i3]
    exact dvd_zero _
  by_cases h:g q.1.1+sig k s q.2.1=g q.1.2+sig k s q.2.2
  ·rw[if_pos h,if_pos (avb.mpr h),iq]
  ·rw[if_neg h,if_neg (mt avb.mp h),zero_mul]
 rw[h1,d0]
 apply ai rfl
 intro a _
 have hD:∀ q∈(U ×ˢ U) ×ˢ (tc s B ×ˢ tc s B),
   ch M a (g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2))=
    (ch M a (g q.1.1)*(starRingEnd ℂ) (ch M a (g q.1.2)))*
     (ch M a (sig k s q.2.1)*(starRingEnd ℂ) (ch M a (sig k s q.2.2))):=by
  intro q _
  rw[ro,af0,af0,au8,af0,qb]
  ring
 rw[ai rfl hD,ep]
 simp only[]
 rw[<- f8,
  zs U (fun u=>ch M a (g u)),
  zs (tc s B) (fun x=>ch M a (sig k s x)),am6,Fs]
lemma yq (M:ℕ) (hM:0<M) {β:Type*} (k s:ℕ) (U:Finset β)
  (g:β->Fin k->ℤ) (B:Finset ℤ)
  (hb:∀ q∈(U ×ˢ U) ×ˢ (tc s B ×ˢ tc s B),∀ j,
   |(g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)) j|<M):
  (Tc k s U g B:ℝ)*(M:ℝ)^k=
   ∑ a∈dz (fun _:Fin k=>range M),
    ‖Fs M U g a‖^2*‖fs M k B a‖^(2*s):=by
 have h:=ahe M hM k s U g B hb
 simp_rw[km,la] at h
 apply Complex.ofReal_injective
 push_cast
 rw[h]
 apply ai rfl
 intro a _
 push_cast
 ring
theorem ajk {β:Type*} (k s:ℕ) (hs:1<=s) (U:Finset β) (g:β->Fin k->ℤ)
  (B:Finset ℤ) (p:ℕ) (hp:0<p) (cls:ℤ->ℕ) (aq9:∀ x∈B,cls x<p):
  Tc k s U g B<=p^(2*s-1)*∑ r∈range p,Tc k s U g (B.filter fun x=>cls x=r):=by
 classical
 obtain ⟨M,af1⟩:∃ M:ℕ,M=(∑ q∈(U ×ˢ U) ×ˢ (tc s B ×ˢ tc s B),
   ∑ j,((g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)) j).natAbs)+1:=⟨_,rfl⟩
 have hM:0<M:=by rw[af1]; exact Nat.succ_pos _
 have hbB:∀ B' ⊆ B,∀ q∈(U ×ˢ U) ×ˢ (tc s B' ×ˢ tc s B'),∀ j,
   |(g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)) j|<M:=by
  intro B' hB' q hq j
  have hqQ:q∈(U ×ˢ U) ×ˢ (tc s B ×ˢ tc s B):=by
   simp only[bm,gd] at hq ⊢
   exact ⟨hq.1,fun i=>hB' (hq.2.1 i),fun i=>hB' (hq.2.2 i)⟩
  have h1:((g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)) j).natAbs<=
    ∑ j,((g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)) j).natAbs:=
   lb
    (f:=fun j=>((g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)) j).natAbs)
    (fun _ _=>n5 _) (ng j)
  have h2:=lb
   (f:=fun q:(β × β) × ((Fin s->ℤ) × (Fin s->ℤ))=>
    ∑ j,((g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)) j).natAbs)
   (fun _ _=>n5 _) hqQ
  try simp only at h2
  rw[Int.abs_eq_natAbs]
  have:((g q.1.1+sig k s q.2.1-(g q.1.2+sig k s q.2.2)) j).natAbs<M:=by omega
  exact_mod_cast this
 have hid:=yq M hM k s U g B (hbB B (subset_refl _))
 have a3i:∀ r∈range p,(Tc k s U g (B.filter fun x=>cls x=r):ℝ)*(M:ℝ)^k=
   ∑ a∈dz (fun _:Fin k=>range M),
    ‖Fs M U g a‖^2*‖fs M k (B.filter fun x=>cls x=r) a‖^(2*s):=
  fun r _=>yq M hM k s U g _ (hbB _ (r7 _ _))
 have x6:(0:ℝ)<(p:ℝ)^(2*s-1):=fb (by exact_mod_cast hp) _
 have wu:∀ a:Fin k->ℕ,‖fs M k B a‖^(2*s)<=
   (p:ℝ)^(2*s-1)*∑ r∈range p,‖fs M k (B.filter fun x=>cls x=r) a‖^(2*s):=by
  intro a
  have u8:fs M k B a=∑ r∈range p,fs M k (B.filter fun x=>cls x=r) a:=by
   unfold fs
   exact (cx (g:=cls)
    (fun x hx=>bw.mpr (aq9 x hx)) _).symm
  have am7:‖fs M k B a‖<=∑ r∈range p,‖fs M k (B.filter fun x=>cls x=r) a‖:=by
   rw[u8]; exact c5 _ _
  have hj:=q9 (s:=range p)
   (f:=fun r=>‖fs M k (B.filter fun x=>cls x=r) a‖) (fun _ _=>aw _) (2*s-1)
  rw[fa,show 2*s-1+1=2*s by omega,
   ay x6] at hj
  calc ‖fs M k B a‖^(2*s)
    <= (∑ r∈range p,‖fs M k (B.filter fun x=>cls x=r) a‖)^(2*s):=
        aj (aw _) am7 _
   _<=_:=by linarith[hj]
 have hMk:(0:ℝ)<(M:ℝ)^k:=fb (by exact_mod_cast hM) _
 have key:(Tc k s U g B:ℝ)*(M:ℝ)^k<=
   ((p^(2*s-1)*∑ r∈range p,Tc k s U g (B.filter fun x=>cls x=r):ℕ):ℝ)*
    (M:ℝ)^k:=by
  rw[hid]
  calc ∑ a∈dz (fun _:Fin k=>range M),‖Fs M U g a‖^2*‖fs M k B a‖^(2*s)
    ≤ ∑ a∈dz (fun _:Fin k=>range M),‖Fs M U g a‖^2*
        ((p:ℝ)^(2*s-1)*
         ∑ r∈range p,‖fs M k (B.filter fun x=>cls x=r) a‖^(2*s)):=
        ao (fun a _=>ab (wu a) (by positivity))
   _ = ∑ a∈dz (fun _:Fin k=>range M),∑ r∈range p,(p:ℝ)^(2*s-1)*
         (‖Fs M U g a‖^2*‖fs M k (B.filter fun x=>cls x=r) a‖^(2*s)):=by
       apply ai rfl
       intro a _
       rw[bc,bc]
       apply ai rfl
       intro r _
       ring
   _ = ∑ r∈range p,(p:ℝ)^(2*s-1)*∑ a∈dz (fun _:Fin k=>range M),
         ‖Fs M U g a‖^2*‖fs M k (B.filter fun x=>cls x=r) a‖^(2*s):=by
       rw[d0]
       apply ai rfl
       intro r _
       rw[bc]
   _ = ∑ r∈range p,(p:ℝ)^(2*s-1)*
         ((Tc k s U g (B.filter fun x=>cls x=r):ℝ)*(M:ℝ)^k):=by
       apply ai rfl
       intro r hr
       rw[a3i r hr]
   _ = ((p^(2*s-1)*∑ r∈range p,Tc k s U g (B.filter fun x=>cls x=r):ℕ):ℝ)*
         (M:ℝ)^k:=by
       push_cast
       rw[bc,g3]
       apply ai rfl
       intro r _
       ring
 have:=le_of_mul_le_mul_right key hMk
 exact_mod_cast this
end Fourier
lemma td {s:ℕ} {A:Finset ℤ} {x:Fin s->ℤ}:x∈tc s A↔∀ i,x i∈A:=
 gd
lemma ajl {s:ℕ} {A B:Finset ℤ} (h:A ⊆ B):tc s A ⊆ tc s B:=
 fun _ hx=>td.mpr fun i=>h (td.mp hx i)
theorem avc (k s:ℕ) {A B:Finset ℤ} (h:A ⊆ B):J k s A<=J k s B:=by
 unfold J
 apply cf
 apply Finset.filter_subset_filter
 exact Finset.product_subset_product (ajl h) (ajl h)
theorem aue (k s:ℕ) (A:Finset ℤ) (c:ℤ):J k s (A.image (·+c))=J k s A:=by
 classical
 unfold J
 symm
 apply Finset.card_bij (fun xy _=>((fun i=>xy.1 i+c),(fun i=>xy.2 i+c)))
 ·intro xy tv
  rw[ah,bm] at tv ⊢
  refine ⟨⟨td.mpr fun i=>dv _ (td.mp tv.1.1 i),
   td.mpr fun i=>dv _ (td.mp tv.1.2 i)⟩, ?_⟩
  exact (zi _ _ c).mpr tv.2
 ·intro a _ b _ hab
  simp only[j5] at hab
  ext i
  ·have:=gy hab.1 i; simpa using this
  ·have:=gy hab.2 i; simpa using this
 ·intro xy tv
  rw[ah,bm] at tv
  have uj:∀ z∈tc s (A.image (·+c)),∀ i,z i-c∈A:=by
   intro z hz i
   obtain ⟨a,ha,h⟩:=cr.mp (td.mp hz i)
   rw[<- h]; simpa using ha
  refine ⟨((fun i=>xy.1 i-c),(fun i=>xy.2 i-c)), ?_, ?_⟩
  ·rw[ah,bm]
   refine ⟨⟨td.mpr (uj _ tv.1.1),td.mpr (uj _ tv.1.2)⟩, ?_⟩
   rw[<- zi _ _ c]
   simpa using tv.2
  ·ext i <;> simp
theorem alk (k s:ℕ) (a Q:ℤ):J k s (Icc a (a+Q-1))=J k s (Icc 1 Q):=by
 rw[show Icc a (a+Q-1)=(Icc (1:ℤ) Q).image (·+(a-1)) by
  rw[Finset.image_add_right_Icc]; congr 1 <;> ring,aue]
theorem adk (k s:ℕ) {B:Finset ℤ} {a Q:ℤ} (h:B ⊆ Icc a (a+Q-1)):
  J k s B<=J k s (Icc 1 Q):=
 (avc k s h).trans (alk k s a Q).le
lemma aiw (k:ℕ) {n:ℕ} (x:Fin n->ℤ) (π:jh (Fin n)):
  sig k n (x∘π)=sig k n x:=by
 funext j
 simp only[sig,mx]
 exact Equiv.sum_comp π (fun i=>x i^(j.val+1))
lemma adl {k s:ℕ} (ι:Fin k->Fin (k+s)) (hι:l0 ι):
  ∃ π:jh (Fin (k+s)),∀ j:Fin k,π (i0 s j)=ι j:=by
 classical
 let e1:{x:Fin (k+s) // x.val<k} ≃ Fin k:=
  {toFun:=fun x=>⟨x.1.val,x.2⟩
   invFun:=fun j=>⟨i0 s j,by simp⟩
   left_inv:=by intro x; ext; simp
   right_inv:=by intro j; ext; simp }
 let e2:Fin k ≃ {x:Fin (k+s) // x∈Set.range ι}:=Equiv.ofInjective ι hι
 let e:=e1.trans e2
 refine ⟨e.extendSubtype,fun j=>?_⟩
 rw[Equiv.extendSubtype_apply_of_mem e _ (by simp)]
 simp[e,e1,e2]
def vo (p k s:ℕ) (x:Fin (k+s)->ℤ):Prop:=
 ∀ i j:Fin k,i≠j->¬ (p:ℤ)∣x (i0 s i)-x (i0 s j)
lemma xx {p k s:ℕ} (x:Fin (k+s)->ℤ)
  (h:k<=(univ.image fun i=>x i % p).card):
  ∃ π:jh (Fin (k+s)),vo p k s (x∘π):=by
 classical
 obtain ⟨R,hR,hRc⟩:=Finset.exists_subset_card_eq h
 let eR:Fin k ≃ R:=(R.equivFin.trans (finCongr hRc)).symm
 have azr:∀ j:Fin k,∃ i,x i % p=(eR j:ℤ):=by
  intro j
  have:=hR (eR j).2
  rw[cr] at this
  obtain ⟨i,_,hi⟩:=this
  exact ⟨i,hi⟩
 choose ι hι using azr
 have hinj:l0 ι:=by
  intro a b hab
  have:(eR a:ℤ)=eR b:=by rw[<- hι a,<- hι b,hab]
  exact eR.injective (Subtype.ext this)
 obtain ⟨π,hπ⟩:=adl ι hinj
 refine ⟨π,fun a b hab hd=>hab ?_⟩
 simp only[mx,hπ] at hd
 have am5:x (ι a) % p=x (ι b) % p:=by
  have:=(Int.modEq_iff_dvd.mpr hd)
  exact this.symm
 rw[hι a,hι b] at am5
 exact eR.injective (Subtype.ext am5)
lemma aix (P p:ℕ) (hp:0<p) (r:ℤ):
  ((Icc (1:ℤ) P).filter fun a:ℤ=>a % (p:ℤ)=r).card<=P/p+1:=by
 have x6:(0:ℤ)<p:=by exact_mod_cast hp
 have ahf:∀ a∈(Icc (1:ℤ) P).filter (fun a:ℤ=>a % (p:ℤ)=r),a/p∈Icc (0:ℤ) ((P/p:ℕ)):=by
  intro a ha
  rw[ah,ar] at ha
  rw[ar]
  refine ⟨Int.ediv_nonneg (by linarith) x6.le, ?_⟩
  push_cast
  exact Int.ediv_le_ediv x6 ha.1.2
 have hinj:oh (fun a:ℤ=>a/p) ((Icc (1:ℤ) P).filter fun a:ℤ=>a % (p:ℤ)=r):=by
  intro a ha b hb hab
  rw[b9,ah] at ha hb
  have e1:=nf a p
  have e2:=nf b p
  simp only at hab
  rw[hab,ha.2] at e1
  rw[hb.2] at e2
  linarith
 calc ((Icc (1:ℤ) P).filter fun a:ℤ=>a % (p:ℤ)=r).card
   <= (Icc (0:ℤ) ((P/p:ℕ))).card:=ck _ ahf hinj
  _ = P/p+1:=by
      rw[ky,kg,<- ry,<- Nat.cast_add,mh]
noncomputable def wj (p k s P:ℕ):Finset (Fin (k+s)->ℤ):=
 (tc (k+s) (Icc 1 P)).filter fun x=>(univ.image fun i=>x i % p).card<k
theorem ahg (p k s P:ℕ) (hp:0<p) (hk:1<=k) (hkp:k-1<=p):
  (wj p k s P).card<=p.choose (k-1)*((k-1)*(P/p+1))^(k+s):=by
 classical
 have uj:wj p k s P ⊆ ((Ico (0:ℤ) p).powersetCard (k-1)).biUnion
   (fun R=>tc (k+s) ((Icc (1:ℤ) P).filter fun a:ℤ=>a % (p:ℤ)∈R)):=by
  intro x hx
  rw[wj,ah] at hx
  have ae8:(univ.image fun i=>x i % p) ⊆ Ico (0:ℤ) p:=by
   intro r hr
   rw[cr] at hr
   obtain ⟨i,_,rfl⟩:=hr
   rw[g4]
   have x6:(0:ℤ)<p:=by exact_mod_cast hp
   exact ⟨nd _ x6.ne',oq _ x6⟩
  obtain ⟨R,hR1,hR2,hR3⟩:=Finset.exists_subsuperset_card_eq (n:=k-1) ae8 (by have:=hx.2; omega)
   (by simpa using hkp)
  rw[l5]
  refine ⟨R,rk.mpr ⟨hR2,hR3⟩,td.mpr fun i=>?_⟩
  rw[ah]
  exact ⟨td.mp hx.1 i,hR1 (dv _ (ng i))⟩
 refine (cf uj).trans ((kd).trans ?_)
 have hR:∀ R∈(Ico (0:ℤ) p).powersetCard (k-1),
   (tc (k+s) ((Icc (1:ℤ) P).filter fun a:ℤ=>a % (p:ℤ)∈R)).card<=
    ((k-1)*(P/p+1))^(k+s):=by
  intro R hR
  rw[rk] at hR
  rw[kz,mi,i1,jr]
  apply ec
  calc ((Icc (1:ℤ) P).filter fun a:ℤ=>a % (p:ℤ)∈R).card
    = (R.biUnion fun r=>(Icc (1:ℤ) P).filter fun a:ℤ=>a % (p:ℤ)=r).card:=by
        congr 1
        ext a
        simp only[ah,l5]
        constructor
        ·rintro ⟨h1,h2⟩; exact ⟨_,h2,h1,rfl⟩
        ·rintro ⟨r,hr,h1,rfl⟩; exact ⟨h1,hr⟩
   _<=∑ r∈R,((Icc (1:ℤ) P).filter fun a:ℤ=>a % (p:ℤ)=r).card:=kd
   _<=∑ _r∈R,(P/p+1):=ao fun r _=>aix P p hp r
   _=(k-1)*(P/p+1):=by rw[a9,hR.2,fx]
 calc ∑ R∈(Ico (0:ℤ) p).powersetCard (k-1),
       (tc (k+s) ((Icc (1:ℤ) P).filter fun a:ℤ=>a % (p:ℤ)∈R)).card
   <= ∑ _R∈(Ico (0:ℤ) p).powersetCard (k-1),((k-1)*(P/p+1))^(k+s):=
       ao hR
  _ = p.choose (k-1)*((k-1)*(P/p+1))^(k+s):=by
      rw[a9,Finset.card_powersetCard,fx]
      simp
lemma x7 (k a b:ℕ) (u:Fin a->ℤ) (x:Fin b->ℤ):
  sig k (a+b) (Fin.append u x)=sig k a u+sig k b x:=by
 funext j
 simp[sig,Fin.sum_univ_add]
theorem yv (k s P:ℕ) (c:Fin k->ℤ):
  ((tc (k+s) (Icc 1 P)).filter fun y=>sig k (k+s) y=c).card<=k.factorial*P^s:=by
 classical
 set Y:=(tc (k+s) (Icc 1 P)).filter fun y=>sig k (k+s) y=c with hY
 have ae8:Y.image (fun y=>fun i:Fin s=>y (jg k i)) ⊆ tc s (Icc 1 P):=by
  intro z hz
  rw[cr] at hz
  obtain ⟨y,hy,rfl⟩:=hz
  exact td.mpr fun i=>td.mp (ah.mp hy).1 _
 have yu:∀ z∈Y.image (fun y=>fun i:Fin s=>y (jg k i)),
   (Y.filter fun y=>(fun i:Fin s=>y (jg k i))=z).card<=k.factorial:=by
  intro z _
  set Fz:=Y.filter fun y=>(fun i:Fin s=>y (jg k i))=z with hFz
  have hinj:oh (fun y:Fin (k+s)->ℤ=>fun i:Fin k=>((y (i0 s i):ℤ):ℚ))
    Fz:=by
   intro y hy y' hy' hyy
   rw[b9,hFz,ah] at hy hy'
   have h1:∀ i:Fin k,y (i0 s i)=y' (i0 s i):=by
    intro i
    have:=gy hyy i
    simp only at this
    exact_mod_cast this
   have h2:∀ i:Fin s,y (jg k i)=y' (jg k i):=by
    intro i
    have:=gy (hy.2.trans hy'.2.symm) i
    exact this
   funext i
   refine ni (fun i=>?_) (fun i=>?_) i
   ·exact h1 i
   ·exact h2 i
  rw[<- qo hinj]
  apply v3 (F:=ℚ) (fun j hj _=>by exact_mod_cast hj.ne')
   _ (fun j=>((if h:j-1<k then c ⟨j-1,h⟩ else 0:ℤ):ℚ)-
    ∑ i:Fin s,((z i:ℤ):ℚ)^j)
  intro v hv j hj0 hjk
  rw[cr] at hv
  obtain ⟨y,hy,rfl⟩:=hv
  rw[hFz,ah] at hy
  have avh:=(ah.mp hy.1).2
  have u8:sig k (k+s) y=sig k k (fun i=>y (i0 s i))+
    sig k s (fun i=>y (jg k i)):=by
   rw[<- x7]
   congr 1
   funext i
   refine ni (fun i=>?_) (fun i=>?_) i <;> simp
  rw[u8,hy.2] at avh
  have hj:=gy avh ⟨j-1,by omega⟩
  simp only[sig,pa] at hj
  rw[show j-1+1=j by omega] at hj
  rw[dif_pos (show j-1<k by omega),<- hj]
  push_cast
  ring
 calc Y.card<=k.factorial*(Y.image (fun y=>fun i:Fin s=>y (jg k i))).card:=
       e7 Y _ yu
  _<=k.factorial*(tc s (Icc 1 P)).card:=fu _ (cf ae8)
  _ = k.factorial*P^s:=by
      rw[kz,mi,i1,jr]
      simp
lemma aic (k s:ℕ) (y:Fin (k+s)->ℤ):
  sig k (k+s) y=sig k k (fun i=>y (i0 s i))+
   sig k s (fun i=>y (jg k i)):=by
 funext j
 simp[sig,Fin.sum_univ_add]
lemma am8 (k a b:ℕ) (u v:Fin a->ℤ) (x y:Fin b->ℤ) (c:ℤ):
  sig k a u+sig k b x=sig k a v+sig k b y↔
   sig k a (fun i=>u i+c)+sig k b (fun i=>x i+c)=
    sig k a (fun i=>v i+c)+sig k b (fun i=>y i+c):=by
 rw[<- x7,<- x7,<- x7,<- x7]
 have e:∀ (w:Fin a->ℤ) (z:Fin b->ℤ),
   Fin.append (fun i=>w i+c) (fun i=>z i+c)=fun i=>Fin.append w z i+c:=by
  intro w z
  funext i
  refine ni (fun i=>?_) (fun i=>?_) i <;> simp
 rw[e,e]
 exact (zi _ _ c).symm
lemma al0 (k s:ℕ) (q:ℤ) (z:Fin s->ℤ) (j:Fin k):
  sig k s (fun i=>q*z i) j=q^(j.val+1)*sig k s z j:=by
 simp[sig,i5,bc]
lemma alm {k s P p:ℕ} (hp:0<p) (r:ℤ) (B:Finset ℤ)
  (hB:∀ x∈B,x∈Icc (1:ℤ) P∧x % p=r) (u v:Fin k->ℤ):
  ((tc s B ×ˢ tc s B).filter fun xy=>sig k k u+sig k s xy.1=sig k k v+sig k s xy.2).card<=
   if (∀ j:Fin k,(p:ℤ)^(j.val+1)∣
       sig k k (fun i=>u i-r) j-sig k k (fun i=>v i-r) j)
   then J k s (Icc 1 ((P/p:ℕ)+1:ℤ)) else 0:=by
 classical
 have x6:(0:ℤ)<p:=by exact_mod_cast hp
 have hxr:∀ x∈B,x=(p:ℤ)*(x/p)+r:=by
  intro x hx
  have:=nf x p
  rw[(hB x hx).2] at this
  linarith
 have abd:∀ x∈tc s B,∀ y∈tc s B,
   (sig k k u+sig k s x=sig k k v+sig k s y↔
    ∀ j : Fin k,(p:ℤ)^(j.val+1)*
        (sig k s (fun i=>x i/p) j-sig k s (fun i=>y i/p) j)=
     sig k k (fun i=>v i-r) j-sig k k (fun i=>u i-r) j):=by
  intro x hx y hy
  rw[am8 k k s u v x y (-r)]
  have ex:(fun i=>x i+-r)=fun i=>(p:ℤ)*(x i/p):=by
   funext i; have:=hxr (x i) (td.mp hx i); linarith
  have ey:(fun i=>y i+-r)=fun i=>(p:ℤ)*(y i/p):=by
   funext i; have:=hxr (y i) (td.mp hy i); linarith
  have eu:(fun i=>u i+-r)=fun i=>u i-r:=by funext i; ring
  have ev:(fun i=>v i+-r)=fun i=>v i-r:=by funext i; ring
  rw[ex,ey,eu,ev]
  constructor
  ·intro h j
   have hj:=gy h j
   simp only[pa,al0] at hj
   linarith
  ·intro h
   funext j
   have hj:=h j
   simp only[pa,al0]
   linarith
 split_ifs with aso
 ·obtain ⟨m,hm⟩:∃ m:Fin k->ℤ,m=fun j=>
    (sig k k (fun i=>v i-r) j-sig k k (fun i=>u i-r) j)/(p:ℤ)^(j.val+1):=
   ⟨_,rfl⟩
  set Z:=B.image (fun x=>x/(p:ℤ)) with hZ
  have ahf:∀ xy∈(tc s B ×ˢ tc s B).filter
    (fun xy=>sig k k u+sig k s xy.1=sig k k v+sig k s xy.2),
    (fun xy:(Fin s->ℤ) × (Fin s->ℤ)=>((fun i=>xy.1 i/(p:ℤ)),
     (fun i=>xy.2 i/(p:ℤ)))) xy∈
     (tc s Z ×ˢ tc s Z).filter (fun zz=>sig k s zz.1-sig k s zz.2=m):=by
   intro xy tv
   rw[ah,bm] at tv
   rw[ah,bm]
   refine ⟨⟨td.mpr fun i=>dv _ (td.mp tv.1.1 i),
    td.mpr fun i=>dv _ (td.mp tv.1.2 i)⟩, ?_⟩
   have h:=(abd _ tv.1.1 _ tv.1.2).mp tv.2
   funext j
   simp only[hm,rt]
   rw[<- h j,Int.mul_ediv_cancel_left _ (l7 _ x6.ne')]
  have hinj:oh (fun xy:(Fin s->ℤ) × (Fin s->ℤ)=>((fun i=>xy.1 i/(p:ℤ)),
    (fun i=>xy.2 i/(p:ℤ))))
    ((tc s B ×ˢ tc s B).filter
     (fun xy=>sig k k u+sig k s xy.1=sig k k v+sig k s xy.2)):=by
   intro a ha b hb hab
   rw[b9,ah,bm] at ha hb
   simp only[j5] at hab
   ext i
   ·rw[hxr _ (td.mp ha.1.1 i),hxr _ (td.mp hb.1.1 i),gy hab.1 i]
   ·rw[hxr _ (td.mp ha.1.2 i),hxr _ (td.mp hb.1.2 i),gy hab.2 i]
  calc _<=((tc s Z ×ˢ tc s Z).filter fun zz=>sig k s zz.1-sig k s zz.2=m).card:=
        ck _ ahf hinj
   _<=J k s Z:=x5 k s Z m
   _ ≤ J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
       apply adk k s (a:=0)
       intro z hz
       rw[hZ,cr] at hz
       obtain ⟨x,hx,rfl⟩:=hz
       have h1:=(hB x hx).1
       rw[ar] at h1 ⊢
       have h2:x/(p:ℤ)<=(P:ℤ)/p:=Int.ediv_le_ediv x6 h1.2
       have h3:((P/p:ℕ):ℤ)=(P:ℤ)/p:=Int.natCast_div P p
       constructor
       ·exact Int.ediv_nonneg (by linarith) x6.le
       ·linarith
 ·rw[Nat.le_zero,n8,qn]
  intro xy tv h
  rw[bm] at tv
  apply aso
  intro j
  have:=(abd _ tv.1 _ tv.2).mp h j
  exact ⟨-(sig k s (fun i=>xy.1 i/p) j-sig k s (fun i=>xy.2 i/p) j),by linarith⟩
noncomputable def v5 (p k P:ℕ):Finset (Fin k->ℤ):=
 (tc k (Icc 1 P)).filter fun u=>∀ i j,i≠j->¬ (p:ℤ)∣u i-u j
lemma aca (s P:ℕ):(tc s (Icc (1:ℤ) P)).card=P^s:=by
 rw[kz,mi,i1,jr]
 simp
theorem aln {k s P p:ℕ} (hp:p.Prime) (hpk:k<p) (hPp:P<=p^k) (r:ℤ)
  (B:Finset ℤ) (hB:∀ x∈B,x∈Icc (1:ℤ) P∧x % p=r):
  Tc k s (v5 p k P) (sig k k) B<=
   P^k*(k.factorial*p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
 classical
 set U:=v5 p k P with hU
 set Jq:=J k s (Icc 1 ((P/p:ℕ)+1:ℤ)) with hJq
 set cond:(Fin k->ℤ)->(Fin k->ℤ)->Prop:=fun u v=>∀ j:Fin k,(p:ℤ)^(j.val+1)∣
     sig k k (fun i=>u i-r) j-sig k k (fun i=>v i-r) j with aso
 have hTc:Tc k s U (sig k k) B=∑ uv∈U ×ˢ U,
   ((tc s B ×ˢ tc s B).filter fun xy=>
    sig k k uv.1+sig k s xy.1=sig k k uv.2+sig k s xy.2).card:=by
  rw[Tc,j6,ep]
  apply ai rfl
  intro uv _
  rw[j6]
 have ara:∀ v:Fin k->ℤ,(U.filter fun u=>cond u v).card<=
   k.factorial*p^(k*(k-1)/2):=by
  intro v
  set I:=(Icc (1:ℤ) P).image (·-r) with hI
  have hIc:∀ a∈I,∀ b∈I,(p:ℤ)^k∣a-b->a=b:=by
   intro a ha b hb hd
   rw[hI,cr] at ha hb
   obtain ⟨a',ha',rfl⟩:=ha
   obtain ⟨b',hb',rfl⟩:=hb
   rw[ar] at ha' hb'
   have bdi:(P:ℤ)<=(p:ℤ)^k:=by exact_mod_cast hPp
   have xj:|a'-r-(b'-r)|<(p:ℤ)^k:=by
    rw[abs_lt]; constructor <;> linarith
   have:=qx hd xj
   linarith
  refine br ?_ (ajj hp hpk I hIc (sig k k (fun i=>v i-r)))
  apply ck (fun u=>fun i=>u i-r)
  ·intro u hu
   rw[b9,ah] at hu
   rw[b9]
   have x8:=hu.1
   rw[hU,v5,ah] at x8
   rw[ah]
   refine ⟨td.mpr fun i=>?_,fun i j hij=>?_,fun j=>hu.2 j⟩
   ·rw[hI]; exact dv _ (td.mp x8.1 i)
   ·simp only[sub_sub_sub_cancel_right]
    exact x8.2 i j hij
  ·intro a _ b _ hab
   funext i
   have:=gy hab i
   simp only at this
   linarith
 have apb:∀ uv∈U ×ˢ U,((tc s B ×ˢ tc s B).filter fun xy=>
   sig k k uv.1+sig k s xy.1=sig k k uv.2+sig k s xy.2).card<=
    if cond uv.1 uv.2 then Jq else 0:=fun uv _=>
  alm (Nat.Prime.pos hp) r B hB uv.1 uv.2
 have hUc:U.card<=P^k:=by
  rw[hU,v5,<- aca k P]
  exact nh _ _
 rw[hTc]
 calc ∑ uv∈U ×ˢ U,((tc s B ×ˢ tc s B).filter fun xy=>
       sig k k uv.1+sig k s xy.1=sig k k uv.2+sig k s xy.2).card
   <= ∑ uv∈U ×ˢ U,(if cond uv.1 uv.2 then Jq else 0):=ao apb
  _ = ∑ v∈U,∑ u∈U,(if cond u v then Jq else 0):=by
      rw[ep,d0]
  _ = ∑ v∈U,(U.filter fun u=>cond u v).card*Jq:=by
      apply ai rfl
      intro v _
      rw[<- jf,a9,fx]
  _ ≤ ∑ _v∈U,(k.factorial*p^(k*(k-1)/2))*Jq:=
      ao fun v _=>gb _ (ara v)
  _ = U.card*((k.factorial*p^(k*(k-1)/2))*Jq):=by
      rw[a9,fx]
  _<=P^k*((k.factorial*p^(k*(k-1)/2))*Jq):=gb _ hUc
  _=P^k*(k.factorial*p^(k*(k-1)/2))*Jq:=by ring
theorem auf (p k s P:ℕ):
    J k (k+s) (Icc 1 P)<=((k+s).factorial)^2*Tc k s (v5 p k P) (sig k k) (Icc 1 P)+
      2*((wj p k s P).card*(k.factorial*P^s)):=by
  classical
  set A:Finset ℤ:=Icc 1 P with hA
  set S:=(tc (k+s) A ×ˢ tc (k+s) A).filter
    (fun xy=>sig k (k+s) xy.1=sig k (k+s) xy.2) with hS
  set x0:=wj p k s P with ahh
  have hJ:J k (k+s) A=S.card:=rfl
  rw[hJ,<- Finset.card_filter_add_card_filter_not
    (fun xy:(Fin (k+s)->ℤ) × (Fin (k+s)->ℤ)=>xy.1∉x0∧xy.2∉x0)]
  set G:=S.filter (fun xy=>vo p k s xy.1∧vo p k s xy.2) with hG
  have hGT:G.card<=Tc k s (v5 p k P) (sig k k) A:=by
    unfold Tc
    apply ck
      (fun xy=>(((fun i=>xy.1 (i0 s i)),(fun i=>xy.2 (i0 s i))),
        ((fun i=>xy.1 (jg k i)),(fun i=>xy.2 (jg k i)))))
    · intro xy tv
      rw[b9,hG,ah,hS,ah,bm] at tv
      rw[b9,ah,bm,bm,
        bm]
      refine ⟨⟨⟨?_, ?_⟩,td.mpr fun i=>td.mp tv.1.1.1 _,
        td.mpr fun i=>td.mp tv.1.1.2 _⟩, ?_⟩
      · rw[v5,ah]
        exact ⟨td.mpr fun i=>td.mp tv.1.1.1 _,tv.2.1⟩
      · rw[v5,ah]
        exact ⟨td.mpr fun i=>td.mp tv.1.1.2 _,tv.2.2⟩
      · have h:=tv.1.2
        rw[aic,aic] at h
        exact h
    · intro a _ b _ hab
      simp only[j5] at hab
      ext i
      · refine ni (fun i=>?_) (fun i=>?_) i
        · exact gy hab.1.1 i
        · exact gy hab.2.1 i
      · refine ni (fun i=>?_) (fun i=>?_) i
        · exact gy hab.1.2 i
        · exact gy hab.2.2 i
  have avi:∀ xk:jh (Fin (k+s)) × jh (Fin (k+s)),
      (S.filter fun xy=>vo p k s (xy.1∘xk.1)∧vo p k s (xy.2∘xk.2)).card<=
        G.card:=by
    intro xk
    apply ck (fun xy=>(xy.1∘xk.1,xy.2∘xk.2))
    · intro xy tv
      rw[b9,ah,hS,ah,bm] at tv
      rw[b9,hG,ah,hS,ah,bm]
      refine ⟨⟨⟨td.mpr fun i=>td.mp tv.1.1.1 _,
        td.mpr fun i=>td.mp tv.1.1.2 _⟩, ?_⟩,tv.2⟩
      simp only[aiw]
      exact tv.1.2
    · intro a _ b _ hab
      simp only[j5] at hab
      ext i
      · have:=gy hab.1 (xk.1.symm i)
        simpa using this
      · have:=gy hab.2 (xk.2.symm i)
        simpa using this
  have hgg:(S.filter fun xy=>xy.1∉x0∧xy.2∉x0).card<=((k+s).factorial)^2*G.card:=by
    have uj:(S.filter fun xy=>xy.1∉x0∧xy.2∉x0) ⊆
        (Finset.univ:Finset (jh (Fin (k+s)) × jh (Fin (k+s)))).biUnion
          (fun xk=>S.filter fun xy=>
            vo p k s (xy.1∘xk.1)∧vo p k s (xy.2∘xk.2)):=by
      intro xy tv
      rw[ah] at tv
      have hxS:=tv.1
      rw[hS,ah,bm] at hxS
      have hx:k<=(univ.image fun i=>xy.1 i % p).card:=by
        by_contra v7
        apply tv.2.1
        rw[ahh,wj,ah]
        exact ⟨hxS.1.1,by omega⟩
      have hy:k<=(univ.image fun i=>xy.2 i % p).card:=by
        by_contra v7
        apply tv.2.2
        rw[ahh,wj,ah]
        exact ⟨hxS.1.2,by omega⟩
      obtain ⟨π,hπ⟩:=xx xy.1 hx
      obtain ⟨π',hπ'⟩:=xx xy.2 hy
      rw[l5]
      exact ⟨(π,π'),ng _,ah.mpr ⟨tv.1,hπ,hπ'⟩⟩
    calc _<=_:=cf uj
      _ ≤ ∑ xk:jh (Fin (k+s)) × jh (Fin (k+s)),
          (S.filter fun xy=>vo p k s (xy.1∘xk.1)∧
            vo p k s (xy.2∘xk.2)).card:=kd
      _ ≤ ∑ bca:jh (Fin (k+s)) × jh (Fin (k+s)),G.card:=
          ao fun xk _=>avi xk
      _ = ((k+s).factorial)^2*G.card:=by
          rw[a9,i1,Fintype.card_prod,Fintype.card_perm,
            jr,fx]
          ring
  have hbx:(S.filter fun xy=>xy.1∈x0).card<=x0.card*(k.factorial*P^s):=by
    refine (e7 (f:=Prod.fst) _ (k.factorial*P^s) ?_).trans ?_
    · intro x _
      calc ((S.filter fun xy=>xy.1∈x0).filter fun xy=>xy.1=x).card
          <= ((tc (k+s) A).filter fun y=>sig k (k+s) y=sig k (k+s) x).card:=by
            apply ck Prod.snd
            · intro xy tv
              rw[b9,ah,ah,hS,ah,
                bm] at tv
              rw[b9,ah]
              exact ⟨tv.1.1.1.2,by rw[<- tv.2]; exact tv.1.1.2.symm⟩
            · intro a ha b hb hab
              rw[b9,ah] at ha hb
              exact s7 (ha.2.trans hb.2.symm) hab
        _<=k.factorial*P^s:=yv k s P _
    · rw[Nat.mul_comm (k.factorial*P^s)]
      apply gb
      apply cf
      intro x hx
      rw[cr] at hx
      obtain ⟨xy,tv,rfl⟩:=hx
      exact (ah.mp tv).2
  have hby:(S.filter fun xy=>xy.2∈x0).card<=x0.card*(k.factorial*P^s):=by
    refine (e7 (f:=Prod.snd) _ (k.factorial*P^s) ?_).trans ?_
    · intro y _
      calc ((S.filter fun xy=>xy.2∈x0).filter fun xy=>xy.2=y).card
          <= ((tc (k+s) A).filter fun x=>sig k (k+s) x=sig k (k+s) y).card:=by
            apply ck Prod.fst
            · intro xy tv
              rw[b9,ah,ah,hS,ah,
                bm] at tv
              rw[b9,ah]
              exact ⟨tv.1.1.1.1,
 by rw [← tv.2]; exact tv.1.1.2⟩
            · intro a ha b hb hab
              rw[b9,ah] at ha hb
              exact s7 hab (ha.2.trans hb.2.symm)
        _<=k.factorial*P^s:=yv k s P _
    · rw[Nat.mul_comm (k.factorial*P^s)]
      apply gb
      apply cf
      intro x hx
      rw[cr] at hx
      obtain ⟨xy,tv,rfl⟩:=hx
      exact (ah.mp tv).2
  have ae9:(S.filter fun xy=>¬(xy.1∉x0∧xy.2∉x0)).card<=
      (S.filter fun xy=>xy.1∈x0).card+(S.filter fun xy=>xy.2∈x0).card:=by
    refine br (cf ?_) (r8 _ _)
    intro xy tv
    simp only[ah,p0] at tv ⊢
    tauto
  calc _<=((k+s).factorial)^2*G.card+
        ((S.filter fun xy=>xy.1∈x0).card+(S.filter fun xy=>xy.2∈x0).card):=
        qw hgg ae9
    _ ≤ ((k+s).factorial)^2*Tc k s (v5 p k P) (sig k k) A+
        (x0.card*(k.factorial*P^s)+x0.card*(k.factorial*P^s)):=
        qw (fu _ hGT) (qw hbx hby)
    _=_:=by ring
theorem ahi {p k s P:ℕ} (hp:p.Prime) (hpk:k<p) (hPp:P<=p^k) (hs:1<=s):
  J k (k+s) (Icc 1 P)<=
   ((k+s).factorial)^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
    p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ)))))+
   2*((wj p k s P).card*(k.factorial*P^s)):=by
 classical
 have zc:0<p:=hp.pos
 have x6:(0:ℤ)<p:=by exact_mod_cast zc
 refine (auf p k s P).trans (Nat.add_le_add_right (fu _ ?_) _)
 have aq9:∀ x∈Icc (1:ℤ) P,(x % p).toNat<p:=by
  intro x _
  have h1:=nd x x6.ne'
  have h2:= oq x x6
  omega
 refine (ajk k s hs (v5 p k P) (sig k k) (Icc 1 P) p zc
  (fun x=>(x % p).toNat) aq9).trans (fu _ ?_)
 calc ∑ r∈range p,Tc k s (v5 p k P) (sig k k) ((Icc (1:ℤ) P).filter
       fun x=>(x % p).toNat=r)
   ≤ ∑ _r∈range p,P^k*(k.factorial*p^(k*(k-1)/2))*
       J k s (Icc 1 ((P/p:ℕ)+1:ℤ)):=by
       apply ao
       intro r _
       apply aln hp hpk hPp (r:ℤ)
       intro x hx
       rw[ah] at hx
       refine ⟨hx.1, ?_⟩
       have h1:=nd x x6.ne'
       omega
  _ = p*(P^k*(k.factorial*p^(k*(k-1)/2))*J k s (Icc 1 ((P/p:ℕ)+1:ℤ))):=by
      rw[a9,fa,fx]
lemma ahj {X Q e:ℝ} (hX:0<X) (h1:X/4<=Q) (h2:Q<=2*X):
  Q^e<=(4:ℝ)^|e| *X^e:=by
 have hQ:0<Q:=by linarith[mo hX (by norm_num:(0:ℝ)<4)]
 rcases ig 0 e with he | he
 ·rw[bh he]
  calc Q^e<=(2*X)^e:=dh hQ.le h2 he
   _=2^e *X^e:=e6 (by norm_num) hX.le
   _ ≤ 4^e *X^e:=by
       apply ag _ (ei hX.le _)
       exact dh (by norm_num) (by norm_num) he
 ·rw[g5 he]
  calc Q^e<=(X/4)^e:=
        c1 (mo hX (by norm_num)) h1 he.le
   _ = X^e *(4:ℝ)^(-e):=by
       rw[ri hX.le (by norm_num),iv (by norm_num),jx]
   _=(4:ℝ)^(-e)*X^e:=by ring
lemma abo (k P:ℕ) (hk:1<=k) (hP:k^k<=P):
  ∃ p:ℕ,p.Prime∧k<p∧P<=p^k∧(P:ℝ)^((k:ℝ)⁻¹)<p∧
   (p:ℝ)<=4*(P:ℝ)^((k:ℝ)⁻¹):=by
 classical
 have hP1:1<=P:=br (qv _ _ (by omega)) hP
 have hex:∃ n,P<=n^k:=⟨P,Nat.le_self_pow (by omega) P⟩
 have xb:P<=(iw hex)^k:=Nat.find_spec hex
 have t6:iw hex≠0:=by
  intro h; rw[h,zero_pow (by omega)] at xb; omega
 have hnk:k<=iw hex:=by
  by_contra h
  push_neg at h
  have:(iw hex)^k<k^k:=Nat.pow_lt_pow_left h (by omega)
  omega
 have avl:(iw hex-1)^k<P:=by
  have:=Nat.find_min hex (show iw hex-1< iw hex by omega)
  push_neg at this
  exact this
 obtain ⟨p,hp,hnp,hp2⟩:= od (iw hex) t6
 have hk0:k≠0:=by omega
 have avm:((P:ℝ)^((k:ℝ)⁻¹))^k=P:=g2 (av _) hk0
 have am9:0<=(P:ℝ)^((k:ℝ)⁻¹):=ei (av _) _
 have zj:1<=(P:ℝ)^((k:ℝ)⁻¹):=
  e5 (by exact_mod_cast hP1) (by positivity)
 have bdj:(P:ℝ)^((k:ℝ)⁻¹)<=(iw hex:ℝ):=by
  have h:(P:ℝ)<=(iw hex:ℝ)^k:=by exact_mod_cast xb
  rw[<- avm] at h
  exact le_of_pow_le_pow_left₀ hk0 (av _) h
 have bdk:(iw hex:ℝ)-1<(P:ℝ)^((k:ℝ)⁻¹):=by
  by_contra h
  push_neg at h
  have h1:((iw hex-1:ℕ):ℝ)=(iw hex:ℝ)-1:=by
   rw[il (by omega),ry]
  have h2:((P:ℝ)^((k:ℝ)⁻¹))^k<=((iw hex-1:ℕ):ℝ)^k:=by
   rw[h1]; exact aj am9 h k
  rw[avm] at h2
  have:P<=(iw hex-1)^k:=by exact_mod_cast h2
  omega
 refine ⟨p,hp,by omega,br xb (ec hnp.le k), ?_, ?_⟩
 ·have:(iw hex:ℝ)<p:=by exact_mod_cast hnp
  linarith
 ·have:(p:ℝ)<=2*(iw hex:ℝ):=by exact_mod_cast hp2
  linarith
lemma aug (k n P:ℕ):(J k n (Icc 1 (P:ℤ)):ℝ)<=((P:ℝ)^n)^2:=by
 have h:J k n (Icc 1 (P:ℤ))<=(P^n)^2:=by
  unfold J
  refine (nh _ _).trans ?_
  rw[iz,aca,sq]
 exact_mod_cast h
noncomputable def aau (k s:ℕ) (Δ C:ℝ):ℝ:=
 (((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^
     |2*((k+s:ℕ):ℝ)-k*(k+1)/2+
      max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)|+
  ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|)+
  2*((4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial)
theorem apc {k s:ℕ} {Δ C:ℝ} (hk:2<=k) (hs:1<=s) (x9:0<=C)
  (hC:∀ P:ℕ,1<=P->
   (J k s (Icc 1 (P:ℤ)):ℝ)<=C*(P:ℝ)^(2*(s:ℝ)-k*(k+1)/2+Δ)):
  ∀ P:ℕ,1<=P->(J k (k+s) (Icc 1 (P:ℤ)):ℝ)<=aau k s Δ C*(P:ℝ)^
   (2*((k+s:ℕ):ℝ)-k*(k+1)/2+
    max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)):=by
 have hkR:(2:ℝ)<=k:=by exact_mod_cast hk
 have hk0:(k:ℝ)≠0:=by linarith
 set Δ':=max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k) with ana
 set e:=2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ' with he
 set es:=2*(s:ℝ)-k*(k+1)/2+Δ with hes
 set xl:ℕ:=k^k with bcb
 have avo:(1:ℝ)<=xl:=by exact_mod_cast qv _ _ (by omega)
 set N1:ℕ:=2*s+k*(k-1)/2 with hN1
 set K0:ℝ:=((xl:ℝ)^(k+s))^2*(xl:ℝ)^|e| with ya
 set K1:ℝ:=((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^N1*(C*(4:ℝ)^|es|)
  with hK1
 set K2:ℝ:=2*((4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial) with hK2
 have a3j:0<=K0:=by positivity
 have avp:0<=K1:=by positivity
 have avq:0<=K2:=by positivity
 have hsc:aau k s Δ C=K0+K1+K2:=rfl
 rw[hsc]
 intro P hP
 have hPr:(1:ℝ)<=P:=by exact_mod_cast hP
 have wa:(0:ℝ)<P:=by linarith
 have hPe:0<=(P:ℝ)^e:=ei wa.le _
 rcases si P xl with wz | avs
 ·
  have h1:=aug k (k+s) P
  have h2:((P:ℝ)^(k+s))^2<=((xl:ℝ)^(k+s))^2:=by
   have:(P:ℝ)<=xl:=by exact_mod_cast wz.le
   gcongr
  have h3:1<=(xl:ℝ)^|e| *(P:ℝ)^e:=by
   rcases ig 0 e with he0 | he0
   ·exact qm (e5 avo (eg _))
     (e5 hPr he0)
   ·rw[g5 he0]
    have:(xl:ℝ)^e<=(P:ℝ)^e:=
     c1 wa (by exact_mod_cast wz.le) he0.le
    calc (1:ℝ)=(xl:ℝ)^(-e)*(xl:ℝ)^e:=by
          rw[<- c6 (by linarith)]; simp
     _ ≤ (xl:ℝ)^(-e)*(P:ℝ)^e:=
         ab this (ei (by linarith) _)
  have h4:(J k (k+s) (Icc 1 (P:ℤ)):ℝ)<=K0*(P:ℝ)^e:=by
   calc (J k (k+s) (Icc 1 (P:ℤ)):ℝ)<=((xl:ℝ)^(k+s))^2:=h1.trans h2
    _=((xl:ℝ)^(k+s))^2*1:=by ring
    _ ≤ ((xl:ℝ)^(k+s))^2*((xl:ℝ)^|e| *(P:ℝ)^e):=
        ab h3 (by positivity)
    _=K0*(P:ℝ)^e:=by rw[ya]; ring
  linarith[b7 avp hPe,b7 avq hPe]
 ·
  obtain ⟨p,hp,hkp,hPp,a3k,hp4⟩:=abo k P (by omega) avs
  set θ:=(P:ℝ)^((k:ℝ)⁻¹) with hθ
  have zj:1<=θ:=e5 hPr (by positivity)
  have anb:(0:ℝ)<p:=by linarith
  have aeg:=ahi hp hkp hPp hs
  set Q:ℕ:=P/p+1 with hQ
  have hJQ:J k s (Icc 1 ((P/p:ℕ)+1:ℤ))=J k s (Icc 1 (Q:ℤ)):=by
   rw[hQ]; push_cast; rfl
  rw[hJQ] at aeg
  set X:=(P:ℝ)^(1-(k:ℝ)⁻¹) with hX
  have arb:X=(P:ℝ)/θ:=by
   rw[hX,rg wa,fi]
  have bdl:θ<=P:=by
   calc θ=(P:ℝ)^((k:ℝ)⁻¹):=rfl
    _ ≤ (P:ℝ)^(1:ℝ):=al hPr (by
        rw[inv_le_one₀ (by linarith)]; linarith)
    _=P:=fi _
  have hX1:1<=X:=by rw[arb,bl (by linarith)]; linarith
  have anc:0<X:=by linarith
  have azs:X/4<=(Q:ℝ):=by
   have h1:(P:ℝ)/p<=Q:=by
    rw[hQ,ay anb]
    have:P<p*(P/p+1):=Nat.lt_mul_div_succ P hp.pos
    push_cast
    have h':((P:ℕ):ℝ)<(p:ℝ)*((P/p:ℕ)+1):=by exact_mod_cast this
    linarith
   have h2:X/4<=(P:ℝ)/p:=by
    rw[arb,div_div,ax (by positivity) anb]
    nlinarith
   linarith
  have avt:(Q:ℝ)<=2*X:=by
   have h1:((P/p:ℕ):ℝ)<=(P:ℝ)/p:=Nat.cast_div_le
   have h2:(P:ℝ)/p<=X:=by
    rw[arb]; exact bb (by linarith) (by linarith) a3k.le
   rw[hQ]; push_cast; linarith
  have hQ1:1<=Q:=by rw[hQ]; exact Nat.le_add_left 1 _
  have hpow:∀ N:ℕ,(p:ℝ)^N<=(4:ℝ)^N*(P:ℝ)^((N:ℝ)/k):=by
   intro N
   calc (p:ℝ)^N<=(4*θ)^N:=aj anb.le hp4 N
    _=(4:ℝ)^N*θ^N:=i5 _ _ _
    _ = (4:ℝ)^N*(P:ℝ)^((N:ℝ)/k):=by
        rw[hθ,<- da ((P:ℝ)^((k:ℝ)⁻¹)) N,
         <- d7 (av _)]
        congr 2
        ring
  have hJs:(J k s (Icc 1 (Q:ℤ)):ℝ)<=C*((4:ℝ)^|es| *(P:ℝ)^((1-(k:ℝ)⁻¹)*es)):=by
   refine (hC Q hQ1).trans (ab ?_ x9)
   rw[d7 wa.le,<- hX]
   exact ahj anc azs avt
  have hkk:((k*(k-1)/2:ℕ):ℝ)=(k:ℝ)*(k-1)/2:=by
   rw[Nat.cast_div (Nat.even_mul_pred_self k).two_dvd (by norm_num),pb,
    il (by omega)]
   push_cast; ring
  have a3l:(N1:ℝ)=2*s+(k:ℝ)*(k-1)/2:=by
   rw[hN1]; push_cast[hkk]; ring
  have azt:(((k+s).factorial^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
    p^(k*(k-1)/2))*J k s (Icc 1 (Q:ℤ))))):ℕ):ℝ)<=
    K1*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ):=by
   have hpN:p^(2*s-1)*(p*(P^k*(k.factorial*p^(k*(k-1)/2))*
     J k s (Icc 1 (Q:ℤ))))=p^N1*P^k*k.factorial*J k s (Icc 1 (Q:ℤ)):=by
    have h2s:p^(2*s-1)*p=p^(2*s):=by
     rw[<- ob]; congr 1; omega
    rw[hN1,oy,<- h2s]
    ring
   rw[hpN]
   simp only[pb,rx]
   have hPk:(P:ℝ)^k=(P:ℝ)^(k:ℝ):=(da _ _).symm
   have xm:(N1:ℝ)/k+k+(1-(k:ℝ)⁻¹)*es=
     2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ:=by
    rw[a3l,hes]; push_cast; field_simp; ring
   calc ((k+s).factorial:ℝ)^2*((p:ℝ)^N1*(P:ℝ)^k*k.factorial*
         (J k s (Icc 1 (Q:ℤ)):ℝ))
     ≤ ((k+s).factorial:ℝ)^2*(((4:ℝ)^N1*(P:ℝ)^((N1:ℝ)/k))*
         (P:ℝ)^(k:ℝ)*k.factorial*
         (C*((4:ℝ)^|es| *(P:ℝ)^((1-(k:ℝ)⁻¹)*es)))):=by
         rw[hPk]
         gcongr
         ·exact hpow N1
    _ = K1*((P:ℝ)^((N1:ℝ)/k)*(P:ℝ)^(k:ℝ)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*es)):=by rw[hK1]; ring
    _ = K1*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ):=by
        rw[<- c6 wa,<- c6 wa,xm]
  have ahh:((2*((wj p k s P).card*(k.factorial*P^s)):ℕ):ℝ)<=
    K2*(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+
     ((k:ℝ)*(k-1)/2-(s+1)/k)):=by
   have hb:=ahg p k s P hp.pos (by omega) (by omega)
   have hb':((wj p k s P).card:ℝ)<=(p.choose (k-1):ℝ)*
     (((k-1:ℕ):ℝ)*(Q:ℝ))^(k+s):=by
    rw[hQ] at *
    exact_mod_cast hb
   have hch:(p.choose (k-1):ℝ)<=(p:ℝ)^(k-1):=by
    have:=Nat.choose_le_pow_div (α:=ℝ) (k-1) p
    refine this.trans (div_le_self (by positivity) ?_)
    exact_mod_cast i8.mpr (Nat.factorial_ne_zero _)
   have hQX:(((k-1:ℕ):ℝ)*(Q:ℝ))^(k+s)<=
     (((k-1:ℕ):ℝ)*2)^(k+s)*(P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ)):=by
    rw[d7 wa.le,<- hX,da,<- i5,gv]
    apply aj (by positivity)
    exact ab avt (av _)
   have x1:(((k-1:ℕ):ℝ))=(k:ℝ)-1:=by rw[il (by omega),ry]
   have xm:(((k-1:ℕ):ℝ))/k+(1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ)+s=
     2*((k+s:ℕ):ℝ)-k*(k+1)/2+((k:ℝ)*(k-1)/2-(s+1)/k):=by
    rw[x1]; push_cast; field_simp; ring
   have hPs:(P:ℝ)^s=(P:ℝ)^(s:ℝ):=(da _ _).symm
   simp only[pb,rx,Nat.cast_ofNat]
   calc 2*((wj p k s P).card*(k.factorial*(P:ℝ)^s))
     ≤ 2 * (((p:ℝ)^(k-1)*((((k-1:ℕ):ℝ)*2)^(k+s)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))))*(k.factorial*(P:ℝ)^s)):=by
         gcongr
         exact hb'.trans (a8 hch hQX (by positivity) (by positivity))
    _ ≤ 2 * ((((4:ℝ)^(k-1)*(P:ℝ)^((((k-1:ℕ):ℝ))/k))*
          ((((k-1:ℕ):ℝ)*2)^(k+s)*
          (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))))*(k.factorial*(P:ℝ)^s)):=by
        gcongr
        exact hpow (k-1)
    _ = K2*((P:ℝ)^((((k-1:ℕ):ℝ))/k)*
         (P:ℝ)^((1-(k:ℝ)⁻¹)*((k+s:ℕ):ℝ))*(P:ℝ)^(s:ℝ)):=by
        rw[hK2,hPs]; ring
    _=_:=by rw[<- c6 wa,<- c6 wa,xm]
  have avv:(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+(1-1/(k:ℝ))*Δ)<=
    (P:ℝ)^e:=
   al hPr (by
    have hm:=bq ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)
    rw[he,ana]
    linarith)
  have avw:(P:ℝ)^(2*((k+s:ℕ):ℝ)-k*(k+1)/2+
    ((k:ℝ)*(k-1)/2-(s+1)/k))<=(P:ℝ)^e:=
   al hPr (by
    have hm:=cd ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k)
    rw[he,ana]
    linarith)
  have hcast:(J k (k+s) (Icc 1 (P:ℤ)):ℝ)<=
    (((k+s).factorial^2*(p^(2*s-1)*(p*(P^k*(k.factorial*
     p^(k*(k-1)/2))*J k s (Icc 1 (Q:ℤ))))):ℕ):ℝ)+
    ((2*((wj p k s P).card*(k.factorial*P^s)):ℕ):ℝ):=by
   exact_mod_cast aeg
  have uq:(J k (k+s) (Icc 1 (P:ℤ)):ℝ)<=K1*(P:ℝ)^e+K2*(P:ℝ)^e:=by
   refine hcast.trans (e8 (azt.trans ?_) (ahh.trans ?_))
   ·exact ab avv avp
   ·exact ab avw avq
  linarith[b7 a3j hPe]
lemma avx (k P:ℕ):J k k (Icc 1 (P:ℤ))<=k.factorial*P^k:=by
 classical
 unfold J
 set S:=(tc k (Icc (1:ℤ) P) ×ˢ tc k (Icc (1:ℤ) P)).filter
  (fun xy=>sig k k xy.1=sig k k xy.2) with hS
 refine (e7 (f:=Prod.fst) S k.factorial ?_).trans ?_
 ·intro x _
  calc (S.filter fun xy=>xy.1=x).card
    <= ((tc k (Icc (1:ℤ) P)).filter fun y=>sig k k y=sig k k x).card:=by
        apply ck Prod.snd
        ·intro xy tv
         rw[b9,ah,hS,ah,
          bm] at tv
         rw[b9,ah]
         exact ⟨tv.1.1.2,by rw[<- tv.2]; exact tv.1.2.symm⟩
        ·intro a ha b hb hab
         rw[b9,ah] at ha hb
         exact s7 (ha.2.trans hb.2.symm) hab
   _ ≤ k.factorial:=by
       have:=yv k 0 P (sig k k x)
       simpa using this
 ·apply fu
  rw[<- aca k P]
  apply cf
  intro x hx
  rw[cr] at hx
  obtain ⟨xy,tv,rfl⟩:=hx
  rw[hS,ah,bm] at tv
  exact tv.1.1
noncomputable def wb (k:ℕ):ℕ->ℝ
 | 0=>(k:ℝ)*(k-1)/2
 | τ + 1=>max ((1-1/(k:ℝ))*wb k τ)
     ((k:ℝ)*(k-1)/2-(((k*(τ+1):ℕ):ℝ)+1)/k)
lemma aae (k:ℕ) (hk:2<=k):
  ∀ τ,0<=wb k τ∧wb k τ<=(k:ℝ)*(k-1)/2:=by
 have hkR:(2:ℝ)<=k:=by exact_mod_cast hk
 have t9:0<=1-1/(k:ℝ):=by
  rw[oa,dw (by linarith)]; linarith
 have hc1:1-1/(k:ℝ)<=1:=by
  have:0<=1/(k:ℝ):=by positivity
  linarith
 intro τ
 induction τ with
 | zero=>
  simp only[wb]
  constructor
  ·have:(0:ℝ)<=(k:ℝ)-1:=by linarith
   positivity
  ·exact le_rfl
 | succ τ ih=>
  simp only[wb]
  constructor
  ·exact br (b7 t9 ih.1) (bq _ _)
  ·apply max_le
   ·nlinarith[ih.1,ih.2]
   ·have:0<=(((k*(τ+1):ℕ):ℝ)+1)/k:=by positivity
    linarith
lemma ane (k:ℕ) (hk:2<=k) (m:ℕ):
  wb k (s9 ((k:ℝ)*(k-1)/2)+m)<=
   (1-1/(k:ℝ))^m*((k:ℝ)*(k-1)/2):=by
 have hkR:(2:ℝ)<=k:=by exact_mod_cast hk
 have t9:0<=1-1/(k:ℝ):=by
  rw[oa,dw (by linarith)]; linarith
 set τ₀:=s9 ((k:ℝ)*(k-1)/2) with a7r
 induction m with
 | zero=>simpa using (aae k hk τ₀).2
 | succ m ih=>
  rw[show τ₀+(m+1)=(τ₀+m)+1 by ring]
  simp only[wb]
  have ae9:(k:ℝ)*(k-1)/2-(((k*(τ₀+m+1):ℕ):ℝ)+1)/k<=
    (1-1/(k:ℝ))*wb k (τ₀+m):=by
   have h1:(k:ℝ)*(k-1)/2<=τ₀:=f9 _
   have h2:(((k*(τ₀+m+1):ℕ):ℝ)+1)/k>=(τ₀:ℝ)+1:=by
    rw[ge_iff_le,bl (by linarith)]
    push_cast
    nlinarith
   have h3:=b7 t9 (aae k hk (τ₀+m)).1
   linarith
  rw[max_eq_left ae9,ob]
  calc (1-1/(k:ℝ))*wb k (τ₀+m)
    <= (1-1/(k:ℝ))*((1-1/(k:ℝ))^m*((k:ℝ)*(k-1)/2)):=
        ab ih t9
   _=(1-1/(k:ℝ))^m*(1-1/(k:ℝ))*((k:ℝ)*(k-1)/2):=by ring
end bt.au4
end
section
namespace bt.ZFR
open Complex Set Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
lemma ada (x:ℝ):0<=3+4*fo x+fo (2*x):=by
 rw[Real.cos_two_mul]; nlinarith[c4 (1+fo x)]
lemma wk {n:ℕ} (hn:n≠0) (σ γ:ℝ):
  (dt (fun n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re=
   Λ n*af (-σ*aa n)*fo (γ*aa n):=by
 rw[rj hn]
 have v8:(n:ℂ)≠0:=by exact_mod_cast hn
 rw[jx,<- cpow_neg,cpow_def_of_ne_zero v8]
 have ur:Complex.log (n:ℂ)=(aa n:ℂ):=by
  rw[<- m7,j8 (av n)]
 rw[ur]
 have e:(aa n:ℂ)*-((σ:ℂ)+γ*I)=
   ((-σ*aa n:ℝ):ℂ)+((-(γ*aa n):ℝ):ℂ)*I:=by push_cast; ring
 rw[e,Complex.exp_add_mul_I,<- ou,<- Complex.ofReal_cos,<- Complex.ofReal_sin]
 simp only[mul_re,ofReal_re,ofReal_im,add_re,I_re,I_im,mul_im,add_im]
 rw[Real.cos_neg]
 ring
lemma zk {s:ℂ} (hs:1<s.re):Summable (dt (fun n:ℕ=>(Λ n:ℂ)) s):=
 ArithmeticFunction.LSeriesSummable_vonMangoldt hs
theorem ahk {σ γ:ℝ} (hσ:1<σ):
  0<=3*(-logDeriv riemannZeta (σ:ℂ)).re+
   4*(-logDeriv riemannZeta ((σ:ℂ)+γ*I)).re+
   (-logDeriv riemannZeta ((σ:ℂ)+((2*γ:ℝ):ℂ)*I)).re:=by
 have hL:∀ γ':ℝ,-logDeriv riemannZeta ((σ:ℂ)+γ'*I)=
   LSeries (fun n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+γ'*I):=by
  intro γ'
  have hs:1<((σ:ℂ)+γ'*I).re:=by simp; exact hσ
  rw[ka hs,g9,
   p9]
 have h0:=hL 0
 simp only[ofReal_zero,zero_mul,ij] at h0
 rw[h0,hL γ,hL (2*γ)]
 have hs:∀ γ':ℝ,1<((σ:ℂ)+γ'*I).re:=fun γ'=>by simp; exact hσ
 have xc:1<(σ:ℂ).re:=by simp; exact hσ
 have af3:=zk xc
 have aeh:=zk (hs γ)
 have ai8:=zk (hs (2*γ))
 unfold LSeries
 rw[qk af3,qk aeh,qk ai8,
  <- pj,<- pj]
 have sa:Summable fun n=>3*(dt (fun n:ℕ=>(Λ n:ℂ)) (σ:ℂ) n).re:=by
  simpa using (rl.summable af3).mul_left 3
 have sb:Summable fun n=>4*(dt (fun n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re:=by
  simpa using (rl.summable aeh).mul_left 4
 have sc:Summable fun n=>(dt (fun n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re:=by
  simpa using (rl.summable ai8)
 have e:∑' n,(3*(dt (fun n:ℕ=>(Λ n:ℂ)) (σ:ℂ) n).re+
   4*(dt (fun n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re+
   (dt (fun n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re)=
   ∑' n,3*(dt (fun n:ℕ=>(Λ n:ℂ)) (σ:ℂ) n).re+
   ∑' n,4*(dt (fun n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+γ*I) n).re+
   ∑' n,(dt (fun n:ℕ=>(Λ n:ℂ)) ((σ:ℂ)+((2*γ:ℝ):ℂ)*I) n).re:=by
  rw[(sa.add sb).tsum_add sc,sa.tsum_add sb]
 rw[<- e]
 apply tsum_nonneg
 intro n
 rcases eq_or_ne n 0 with rfl | hn
 ·simp
 have h0':(dt (fun n:ℕ=>(Λ n:ℂ)) (σ:ℂ) n).re=Λ n*af (-σ*aa n):=by
  have:=wk hn σ 0
  simp only[ofReal_zero,zero_mul,ij,Real.cos_zero,di] at this
  exact this
 rw[h0',wk hn,wk hn]
 have hΛ:0<=Λ n:=ArithmeticFunction.vonMangoldt_nonneg
 have he:0<af (-σ*aa n):=bx _
 have bcc:=ada (γ*aa n)
 rw[show 2*γ*aa n=2*(γ*aa n) by ring]
 have:0<=Λ n*af (-σ*aa n):=b7 hΛ he.le
 nlinarith
theorem z4:∃ xg > 0,∃ abe:ℝ,∀ η:ℝ,0<η->η<xg->
  (-logDeriv riemannZeta ((1+η:ℝ):ℂ)).re<=1/η+abe:=by
 obtain ⟨C,hC⟩:=log_deriv_riemannZeta_add_inv_sub_bounded.bound
 rw[eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at hC
 obtain ⟨ε,hε,af4⟩:=hC
 refine ⟨ε,hε,C,fun η hη azu=>?_⟩
 set s:ℂ:=((1+η:ℝ):ℂ) with hs
 have uu:s≠1:=by
  intro h; have:=dy re h; simp[hs] at this; linarith
 have hd:dist s 1<ε:=by
  rw[b8,hs]
  have:((1+η:ℝ):ℂ)-1=(η:ℂ):=by push_cast; ring
  rw[this,ba,au,a7 hη]; exact azu
 have hb:=af4 hd uu
 simp only[norm_one,di] at hb
 set X:ℂ:=deriv riemannZeta s/riemannZeta s+(s-1)⁻¹ with hX
 have hinv:(s-1)⁻¹=((1/η:ℝ):ℂ):=by
  rw[hs]; push_cast; ring
 have e:-logDeriv riemannZeta s=((1/η:ℝ):ℂ)-X:=by
  rw[g9,hX,<- hinv]; ring
 rw[e,sub_re,ofReal_re]
 have h1:=cm X
 have h2:=neg_le_abs X.re
 linarith
lemma ux {a:ℝ} (ha:0<a) (N:ℕ):
  ∑ n∈bk N,(n:ℝ)^(-(1+a))<=1+1/a:=by
 have u5:∀ M:ℕ,∑ n∈bk (M+2),(n:ℝ)^(-(1+a))<=1+1/a:=by
  intro M
  rw[fq,fq]
  have hint:∑ i∈bk M,((i+1+1:ℕ):ℝ)^(-(1+a))<=
    ∫ u in (1:ℝ)..1+M,u^(-(1+a)):=by
   have:=lx (x₀:=1) (a:=M) (f:=fun u:ℝ=>u^(-(1+a)))
    (by
     intro u hu v _ huv
     exact c1 (by linarith[hu.1]) huv (by linarith))
   refine br (i6 ?_) this
   apply ai rfl
   intro i _
   push_cast; ring_nf
  have hM:(0:ℝ)<=M:=av M
  have hI:∫ u in (1:ℝ)..1+M,u^(-(1+a))=((1+M)^(-a)-1)/(-a):=by
   rw[pn (Or.inr ⟨by linarith,by
    rw[gj (by linarith)]; norm_num⟩)]
   rw[show -(1+a)+1=-a by ring,oi]
  have tj:0<=(1+(M:ℝ))^(-a):=by positivity
  have hI':((1+M)^(-a)-1)/(-a)<=1/a:=by
   rw[ss,<- p9]
   apply a4 (by linarith) ha.le
  have h0:((0:ℕ):ℝ)^(-(1+a))=0:=by
   rw[mw]; exact qu (by linarith)
  have h1:((0+1:ℕ):ℝ)^(-(1+a))=1:=by simp
  rw[h0,h1]
  linarith
 calc ∑ n∈bk N,(n:ℝ)^(-(1+a))
   <= ∑ n∈bk (N+2),(n:ℝ)^(-(1+a)):=
       aq (jn.mpr (by omega))
        (fun _ _ _=>by positivity)
  _<=1+1/a:=u5 N
theorem abf {s:ℂ} (hs:1<s.re):(s.re-1)/s.re<=‖riemannZeta s‖:=by
 have hmul:=qj hs
 rw[rn hs] at hmul
 have af5:Summable fun n:ℕ=>‖dt (fun n:ℕ=>(μ n:ℂ)) s n‖:=
  summable_norm_iff.mpr (mf.mpr hs)
 set a:=s.re-1 with ha
 have ha0:0<a:=by linarith
 have vw:∀ n:ℕ,‖dt (fun n:ℕ=>(μ n:ℂ)) s n‖<=(n:ℝ)^(-(1+a)):=by
  intro n
  rw[r4]
  split_ifs with hn
  ·positivity
  ·have v8:(1:ℝ)<=n:=by exact_mod_cast i8.mpr hn
   have hμ:‖((μ n:ℤ):ℂ)‖<=1:=by
    rw[lf]; exact_mod_cast gg
   calc ‖((μ n:ℤ):ℂ)‖/(n:ℝ)^s.re<=1/(n:ℝ)^s.re:=
         a4 hμ (by positivity)
    _ = (n:ℝ)^(-(1+a)):=by
        rw[ha,show -(1+(s.re-1))=-s.re by ring,iv (by linarith),jz]
 have hL:‖LSeries (fun n:ℕ=>(μ n:ℂ)) s‖<=1+1/a:=by
  calc ‖LSeries (fun n:ℕ=>(μ n:ℂ)) s‖<=∑' n,‖dt (fun n:ℕ=>(μ n:ℂ)) s n‖:=gw af5
   _ ≤ ∑' n:ℕ,(n:ℝ)^(-(1+a)):=
       ks vw af5 (gr.mpr (by linarith))
   _ ≤ 1+1/a:=
       lh (fun n=>by positivity) (ux ha0)
 have hn:=dy norm hmul
 rw[bo,norm_one] at hn
 have ug:0<‖LSeries (fun n:ℕ=>(μ n:ℂ)) s‖:=by
  by_contra h; push_neg at h
  have:‖LSeries (fun n:ℕ=>(μ n:ℂ)) s‖=0:=le_antisymm h (aw _)
  rw[this,mul_zero] at hn; exact zero_ne_one hn
 have e1:1+1/a=s.re/a:=by field_simp; ring
 rw[e1] at hL
 have zt:‖riemannZeta s‖=1/‖LSeries (fun n:ℕ=>(μ n:ℂ)) s‖:=by
  field_simp; linarith
 rw[zt,ax (by linarith) ug]
 rw[bl ha0] at hL
 nlinarith
end bt.ZFR
namespace bt.zd
open Complex Set Filter Topology Metric
lemma aew {f:ℂ->ℂ} (hf:Differentiable ℂ f) {ρ:ℂ} (uq:analyticOrderAt f ρ≠⊤):
  ∃ g:ℂ->ℂ,Differentiable ℂ g∧g ρ≠0∧
   ∀ z,f z=(z-ρ)^(analyticOrderNatAt f ρ)*g z:=by
 set n:=analyticOrderNatAt f ρ with a7s
 have hn:analyticOrderAt f ρ=n:=(lk uq).symm
 obtain ⟨g0,a3m,azv,hev⟩:=((hf.analyticAt ρ).analyticOrderAt_eq_natCast).mp hn
 set g:ℂ->ℂ:=fun z=>if z=ρ then g0 ρ else f z/(z-ρ)^n with hg
 refine ⟨g, ?_,by simp[hg,azv], ?_⟩
 ·intro z
  by_cases hz:z=ρ
  ·subst hz
   have:g =ᶠ[𝓝 z] g0:=by
    filter_upwards[hev] with w hw
    by_cases zu:w=z
    ·simp[hg,zu]
    ·simp only[hg,if_neg zu,hw,fx]
     rw[jb _ (l7 _ (cb.mpr zu))]
   exact a3m.differentiableAt.congr_of_eventuallyEq this
  ·have:g =ᶠ[𝓝 z] fun w=>f w/(w-ρ)^n:=by
    filter_upwards[fw.mem_nhds hz] with w hw
    simp[hg,show w≠ρ from hw]
   refine DifferentiableAt.congr_of_eventuallyEq ?_ this
   exact (hf z).div (by fun_prop) (l7 _ (cb.mpr hz))
 ·intro z
  by_cases hz:z=ρ
  ·subst hz
   have:=hev.self_of_nhds
   simp only[fx] at this
   rw[this]; simp[hg]
  ·simp only[hg,if_neg hz]
   rw[qa _ (l7 _ (cb.mpr hz))]
lemma yb {f:ℂ->ℂ} (hf:Differentiable ℂ f) (uq:∀ ρ,analyticOrderAt f ρ≠⊤)
  (S:Finset ℂ):
  ∃ g:ℂ->ℂ,Differentiable ℂ g∧(∀ ρ∈S,g ρ≠0)∧
   (∀ z,f z=(∏ ρ∈S,(z-ρ)^(analyticOrderNatAt f ρ))*g z)∧
   ∀ w∉S,analyticOrderAt g w=analyticOrderAt f w:=by
 classical
 refine n7 S ?_ ?_
 ·exact ⟨f,hf,by simp,by simp,fun _ _=>rfl⟩
 ·intro a S ha ih
  obtain ⟨g,hg,hgS,hfg,anf⟩:=ih
  have hga:analyticOrderAt g a=analyticOrderAt f a:=anf a ha
  obtain ⟨g',hg',a3n,ang⟩:=aew hg (by rw[hga]; exact uq a)
  have hn:analyticOrderNatAt g a=analyticOrderNatAt f a:=by
   unfold analyticOrderNatAt; rw[hga]
  rw[hn] at ang
  refine ⟨g',hg', ?_, ?_, ?_⟩
  ·intro ρ s8
   rw[fv] at s8
   rcases s8 with rfl | s8
   ·exact a3n
   ·intro h0; apply hgS ρ s8; rw[ang ρ,h0,mul_zero]
  ·intro z; rw[os ha,hfg z,ang z]; ring
  ·intro w hw
   rw[fv,not_or] at hw
   have e:g=(fun z=>(z-a)^(analyticOrderNatAt f a))*g':=funext ang
   have h1:analyticOrderAt g w=
     analyticOrderAt (fun z=>(z-a)^(analyticOrderNatAt f a)) w+analyticOrderAt g' w:=by
    rw[e]; exact o0 (by fun_prop) (hg'.analyticAt w)
   have h0:analyticOrderAt (fun z=>(z-a)^(analyticOrderNatAt f a)) w=0:=
    fm.mpr (Or.inr (l7 _ (cb.mpr hw.1)))
   rw[h0,jy] at h1
   rw[<- h1,anf w hw.2]
lemma wc (ρ z:ℂ) (m:ℕ):
  logDeriv (fun w=>(w-ρ)^m) z=m/(z-ρ):=by
 rw[logDeriv_fun_pow (by fun_prop) m]
 simp[g9,jx]
theorem aiy {f:ℂ->ℂ} (hf:Differentiable ℂ f) (uq:∀ ρ,analyticOrderAt f ρ≠⊤)
  {s6:ℂ} {u:ℝ} (hu:0<u) (ai9:f s6≠0) (S:Finset ℂ)
  (zl:∀ ρ∈S,ρ∈closedBall s6 (11/5*u))
  (aaw:∀ ρ∈closedBall s6 (11/5*u),f ρ=0->ρ∈S)
  {M:ℝ} (hM:1<=M) (hbound:∀ z∈sphere s6 (12/5*u),‖f z‖<=M*‖f s6‖)
  {z:ℂ} (hz:z∈closedBall s6 (2*u)) (zv:f z≠0):
  ‖logDeriv f z-∑ ρ∈S,(analyticOrderNatAt f ρ:ℂ)/(z-ρ)‖<=
   420*(aa M+(∑ ρ∈S,analyticOrderNatAt f ρ)*aa 11+1)/u:=by
 classical
 obtain ⟨g,hg,hgS,hfg,-⟩:=yb hf uq S
 set m:ℂ->ℕ:=fun ρ=>analyticOrderNatAt f ρ with hm
 set N:ℕ:=∑ ρ∈S,m ρ with hN
 set P:ℂ->ℂ:=fun w=>∏ ρ∈S,(w-ρ)^m ρ with hP
 have aaf:∀ w,f w=P w*g w:=hfg
 have acb:∀ w∈closedBall s6 (11/5*u),g w≠0:=by
  intro w hw h0
  by_cases hwS:w∈S
  ·exact hgS w hwS h0
  ·exact hwS (aaw w hw (by rw[aaf w,h0,mul_zero]))
 have arc:g s6≠0:=acb s6 (mem_closedBall_self (by positivity))
 have afa:∀ w∈sphere s6 (12/5*u),(u/5:ℝ)^N<=‖P w‖:=by
  intro w hw
  simp only[hP,ra,la]
  rw[hN,<- fp]
  apply iy (fun _ _=>by positivity)
  intro ρ s8
  apply aj (by positivity)
  have h1:=zl ρ s8
  rw[mem_closedBall,b8] at h1
  rw[mem_sphere,b8] at hw
  have:=qs (w-s6) (ρ-s6)
  have e:(w-s6)-(ρ-s6)=w-ρ:=by ring
  rw[e] at this; linarith
 have ard:‖P s6‖<=(11/5*u:ℝ)^N:=by
  simp only[hP,ra,la]
  rw[hN,<- fp]
  apply iy (fun _ _=>by positivity)
  intro ρ s8
  apply aj (aw _)
  have h1:=zl ρ s8
  rw[mem_closedBall,b8] at h1
  rw[norm_sub_rev]; exact h1
 have anh:∀ w∈closedBall s6 (11/5*u),‖g w‖<=M*‖f s6‖/(u/5)^N:=by
  intro w hw
  apply me (U:=ball s6 (12/5*u)) isBounded_ball
   hg.diffContOnCl
  ·intro v hv
   rw[frontier_ball _ (by positivity)] at hv
   have hPv:=afa v hv
   have avy:0<‖P v‖:=fj (by positivity) hPv
   have hfv:‖f v‖=‖P v‖*‖g v‖:=by rw[aaf,bo]
   calc ‖g v‖=‖f v‖/‖P v‖:=by rw[hfv]; field_simp
    _ ≤ M*‖f s6‖/(u/5)^N:=
        su (by positivity) (hbound v hv) (by positivity) hPv
  ·rw[n3 _ (by positivity)]
   exact closedBall_subset_closedBall (by nlinarith) hw
 have ajr:∀ w∈closedBall s6 (11/5*u),‖g w‖<=M*11^N*‖g s6‖:=by
  intro w hw
  have a3o:‖f s6‖<=‖g s6‖*(11/5*u)^N:=by
   rw[aaf,bo,gx]
   exact ab ard (aw _)
  have hu5:0<(u/5)^N:=by positivity
  have e:(11/5*u:ℝ)^N/(u/5)^N=11^N:=by
   rw[<- l8]; congr 1; field_simp
  calc ‖g w‖<=M*‖f s6‖/(u/5)^N:=anh w hw
   _<=M*(‖g s6‖*(11/5*u)^N)/(u/5)^N:=by gcongr
   _=M*‖g s6‖*((11/5*u)^N/(u/5)^N):=by ring
   _=M*11^N*‖g s6‖:=by rw[e]; ring
 set φ:ℂ->ℂ:=fun w=>deriv g w/g w with abr
 have hφ:DifferentiableOn ℂ φ (ball s6 (11/5*u)):=fun w hw=>
  (((hg.analyticAt w).deriv.differentiableAt).div (hg w)
   (acb w (ball_subset_closedBall hw))).differentiableWithinAt
 obtain ⟨h,hh0,hhd⟩:=(hφ.isExactOn_ball).with_val_at s6 0
 have xm:∀ w∈ball s6 (11/5*u),g w*d6 (-h w)=g s6:=by
  intro w hw
  have yc:DifferentiableOn ℂ (fun w=>g w*d6 (-h w)) (ball s6 (11/5*u)):=
   fun v hv=>((hg v).mul ((hhd v hv).differentiableAt.neg.cexp)).differentiableWithinAt
  have are:EqOn (deriv fun w=>g w*d6 (-h w)) 0 (ball s6 (11/5*u)):=by
   intro v hv
   have hd:HasDerivAt (fun w=>g w*d6 (-h w)) _ v:=
    (hg v).hasDerivAt.mul ((hhd v hv).neg.cexp)
   rw[hd.deriv]
   have hgv:=acb v (ball_subset_closedBall hv)
   simp only[abr,om,ru]
   field_simp
   ring
  have:=(isOpen_ball).is_const_of_deriv_eq_zero (convex_ball s6 _).isPreconnected yc are
   hw (mem_ball_self (by positivity))
  rw[this,hh0,sg,m1,di]
 have tu:∀ w∈ball s6 (11/5*u),(h w).re<=aa M+N*aa 11:=by
  intro w hw
  have hgw:g w=g s6*d6 (h w):=by
   rw[<- xm w hw,gv,<- jc,neg_add_cancel,m1,di]
  have hn:‖g w‖=‖g s6‖*af (h w).re:=by rw[hgw,bo,p5]
  have hr:=ajr w (ball_subset_closedBall hw)
  rw[hn] at hr
  have ani:0<‖g s6‖:=g7.mpr arc
  have hle:af (h w).re<=M*11^N:=by
   have:=hr; rw[gx (M*11^N)] at this
   exact lg this ani
  have tj:0<M*11^N:=by positivity
  have:=(d5 tj).mpr hle
  rw[ca (by positivity) (by positivity),cq] at this
  exact this
 set A:ℝ:=aa M+N*aa 11+1 with ajs
 have hA:0<A:=by
  have h1:=bd hM
  have h2:0<=(N:ℝ)*aa 11:=
   b7 (av _) (bd (by norm_num))
  linarith
 have hBC:∀ v∈closedBall s6 (21/10*u),‖h v‖<=42*A:=by
  intro v hv
  set H:ℂ->ℂ:=fun w=>h (s6+w) with hH
  have u3:∀ w∈ball (0:ℂ) (11/5*u),s6+w∈ball s6 (11/5*u):=by
   intro w hw
   rw[m3] at hw
   rw[mem_ball,b8,j0]; exact hw
  have hHd:DifferentiableOn ℂ H (ball 0 (11/5*u)):=fun w hw=>
   (((hhd (s6+w) (u3 w hw)).differentiableAt).comp w
    (bu.const_add s6)).differentiableWithinAt
  have wd:MapsTo H (ball 0 (11/5*u)) {z | z.re<=A}:=by
   intro w hw
   simp only[o1,hH]
   have:=tu (s6+w) (u3 w hw)
   linarith
  have hH0:H 0=0:=by simp[hH,hh0]
  rw[mem_closedBall,b8] at hv
  have hw:v-s6∈ball (0:ℂ) (11/5*u):=by
   rw[m3]; nlinarith
  have hb:=pg hA hHd wd (by positivity) hw hH0
  simp only[hH,add_sub_cancel] at hb
  refine hb.trans ?_
  have xo:0<11/5*u-‖v-s6‖:=by nlinarith
  rw[ay xo]
  nlinarith[aw (v-s6)]
 have ado:z∈ball s6 (11/5*u):=by
  rw[mem_closedBall] at hz; rw[mem_ball]; nlinarith
 have ahl:‖deriv h z‖<=42*A/(u/10):=by
  apply gu (by positivity)
  ·apply i2
   rw[n3 _ (by positivity)]
   intro v hv
   apply (hhd v ?_).differentiableAt.differentiableWithinAt
   rw[mem_closedBall] at hv hz; rw[mem_ball]
   nlinarith[pq v z s6]
  ·intro v hv
   apply hBC
   rw[mem_sphere] at hv; rw[mem_closedBall] at hz ⊢
   nlinarith[pq v z s6]
 have hdz:deriv h z=φ z:=(hhd z ado).deriv
 have hPz:P z≠0:=fun h0=>zv (by rw[aaf,h0,zero_mul])
 have hgz:g z≠0:=acb z (ball_subset_closedBall ado)
 have hPd:DifferentiableAt ℂ P z:=by simp only[hP]; fun_prop
 have ur:logDeriv f z=logDeriv P z+logDeriv g z:=by
  rw[show f=fun w=>P w*g w from funext aaf]
  exact tf z hPz hgz hPd (hg z)
 have anj:logDeriv P z=∑ ρ∈S,(m ρ:ℂ)/(z-ρ):=by
  have te:∀ ρ∈S,(z-ρ)^m ρ≠0:=fun ρ s8=>(ix.mp hPz) ρ s8
  rw[hP,sj (f:=fun ρ w=>(w-ρ)^m ρ) te (fun ρ _=>by fun_prop)]
  exact ai rfl (fun ρ _=>wc ρ z (m ρ))
 have ajt:logDeriv f z-∑ ρ∈S,(analyticOrderNatAt f ρ:ℂ)/(z-ρ)=deriv h z:=by
  rw[hdz,ur,anj]
  simp only[hm,abr,g9]
  ring
 rw[ajt]
 calc ‖deriv h z‖<=42*A/(u/10):=ahl
  _ = 420*(aa M+(∑ ρ∈S,analyticOrderNatAt f ρ)*aa 11+1)/u:=by
      rw[ajs,hN]; push_cast; field_simp; ring
end bt.zd
namespace bt.abg
open Complex Set Filter Topology Metric bt.ZFR bt.zd
def GB (α A vd:ℝ):Prop:=
 ∀ s:ℂ,vd<=|s.im|->1-aa |s.im|^(-α)<=s.re->s.re<=3->
  ‖riemannZeta s‖<=aa |s.im|^A
def ZFR:Prop:=∀ K:ℝ,∃ afb:ℝ,∀ ρ:ℂ,riemannZeta ρ=0->0<ρ.re->afb<=|ρ.im|->
    ρ.re<=1-K*aa (aa |ρ.im|)/aa |ρ.im|
lemma tb {s:ℂ} (hs:s≠1):riemannZeta₁ s=(s-1)*riemannZeta s:=by
 rw[mg hs,<- gv,mul_inv_cancel₀ (cb.mpr hs),iq]
lemma tl (ρ:ℂ):analyticOrderAt riemannZeta₁ ρ≠⊤:=by
 have hA:AnalyticOnNhd ℂ riemannZeta₁ univ:=fun z _=>bg.analyticAt z
 have h2:riemannZeta₁ 2≠0:=by
  rw[tb (by norm_num)]
  exact k1 (by norm_num) (p7 (by norm_num))
 have h0:analyticOrderAt riemannZeta₁ 2=0:=fm.mpr (Or.inr h2)
 exact hA.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2) (mem_univ ρ)
  (by rw[h0]; exact ENat.zero_ne_top)
lemma aag {f:ℂ->ℂ} (hf:Differentiable ℂ f) {U:Set ℂ} {ρ:ℂ} (hU:ρ∈U):
  bn f U ρ=(analyticOrderNatAt f ρ:ℤ):=by
 have hA:AnalyticAt ℂ f ρ:=hf.analyticAt ρ
 have hM:MeromorphicOn f U:=fun z _=>(hf.analyticAt z).meromorphicAt
 rw[qh hM hU,hA.meromorphicOrderAt_eq]
 unfold analyticOrderNatAt
 generalize analyticOrderAt f ρ=k
 induction k using n0 <;> simp
lemma aju {f:ℂ->ℂ} (hf:Differentiable ℂ f) {ρ:ℂ} (uq:analyticOrderAt f ρ≠⊤)
  (h0:f ρ=0):1<=analyticOrderNatAt f ρ:=by
 have tj:analyticOrderAt f ρ≠0:=by
  intro h
  rw[fm] at h
  rcases h with h | h
  ·exact h (hf.analyticAt ρ)
  ·exact h h0
 by_contra v7
 push_neg at v7
 have:analyticOrderNatAt f ρ=0:=by omega
 apply tj
 rw[<- lk uq,this]; rfl
lemma zm:aa 11<5/2:=by
 rw[m6 (by norm_num)]
 have he:=i9
 have h5:(3/2:ℝ)<=af (1/2):=by linarith[cw (1/2:ℝ)]
 have:af (5/2)=af 1*af 1*af (1/2):=by
  rw[<- bs,<- bs]; norm_num
 rw[this]
 have:(2.7182818283:ℝ)*2.7182818283*(3/2)<=af 1*af 1*af (1/2):=by
  apply a8 _ h5 (by norm_num) (by positivity)
  exact a8 he.le he.le (by norm_num) (by positivity)
 linarith
theorem aex {t η u B:ℝ} (ht:4<=|t|) (hη:0<η) (ank:η<=1) (hu:0<u)
  (x8:u<=1/3) (hB:1<=B)
  (hbd:∀ z∈sphere (((1+η:ℝ):ℂ)+t *I) (12/5*u),‖riemannZeta z‖<=B):
  (-logDeriv riemannZeta (((1+η:ℝ):ℂ)+t *I)).re<=
    1+13100*(aa (4*B/η)+1)/u∧
   ∀ ρ,riemannZeta ρ=0->ρ∈closedBall (((1+η:ℝ):ℂ)+t *I) (11/5*u)->
    (-logDeriv riemannZeta (((1+η:ℝ):ℂ)+t *I)).re<=
     1+13100*(aa (4*B/η)+1)/u-(1/((((1+η:ℝ):ℂ)+t *I)-ρ)).re:=by
 classical
 set s6:ℂ:=((1+η:ℝ):ℂ)+t *I with ai9
 have abt:s6.re=1+η:=by simp[ai9]
 have aei:s6.im=t:=by simp[ai9]
 have t8:0< |t|:=by linarith
 have xp:∀ w:ℂ,‖w-s6‖<=12/5*u->w≠1:=by
  intro w hw h
  rw[h] at hw
  have h1:|(1-s6).im|<=‖1-s6‖:=a6 _
  have h2:(1-s6).im=-t:=by rw[sub_im,one_im,aei,zero_sub]
  rw[h2,j1] at h1
  linarith
 have abu:s6≠1:=xp s6 (by rw[i3,jw]; linarith)
 have auh:riemannZeta s6≠0:=p7 (by rw[abt]; linarith)
 have zv:riemannZeta₁ s6≠0:=by
  rw[tb abu]; exact k1 (cb.mpr abu) auh
 have aah:|t| *η/2<=‖riemannZeta₁ s6‖:=by
  rw[tb abu,bo]
  have h1:|t|<=‖s6-1‖:=by
   have:=a6 (s6-1)
   rwa[sub_im,aei,one_im,kg] at this
  have h2:=abf (s:=s6) (by rw[abt]; linarith)
  rw[abt] at h2
  have h3:η/2<=(1+η-1)/(1+η):=by
   rw[show 1+η-1=η by ring,ax (by norm_num) (by linarith)]; nlinarith
  calc |t| *η/2=|t| *(η/2):=by ring
   _ ≤ ‖s6-1‖*‖riemannZeta s6‖:=
       a8 h1 (h3.trans h2) (by linarith) (aw _)
 have hup:∀ w∈sphere s6 (12/5*u),‖riemannZeta₁ w‖<=2*|t| *B:=by
  intro w hw
  have zu:‖w-s6‖=12/5*u:=by rw[mem_sphere,b8] at hw; exact hw
  have hw1:w≠1:=xp w zu.le
  rw[tb hw1,bo]
  have tu:|w.re-(1+η)|<=12/5*u:=by
   have:=cm (w-s6); rwa[sub_re,abt,zu] at this
  have um:|w.im-t|<=12/5*u:=by
   have:=a6 (w-s6); rwa[sub_im,aei,zu] at this
  have hn:‖w-1‖<=2*|t|:=by
   have:=b6 (w-1)
   have h1:|(w-1).re|<=9/5:=by
    rw[sub_re,one_re]; rw[abs_le] at tu ⊢; constructor <;> linarith
   have h2:|(w-1).im|<=|t|+4/5:=by
    rw[sub_im,one_im,kg]
    have:=de w.im t; linarith
   linarith
  calc ‖w-1‖*‖riemannZeta w‖<=(2*|t|)*B:=
        a8 hn (hbd w hw) (aw _) (by linarith)
   _=2*|t| *B:=by ring
 set M:ℝ:=4*B/η with af1
 have w6:1<=M:=by rw[af1,bl hη]; linarith
 have hMf:2*|t| *B<=M*‖riemannZeta₁ s6‖:=by
  calc 2*|t| *B=M*(|t| *η/2):=by
        rw[af1,ki,eq_div_iff hη.ne']; ring
   _<=M*‖riemannZeta₁ s6‖:=ab aah (by linarith)
 have hbound:∀ w∈sphere s6 (12/5*u),‖riemannZeta₁ w‖<=M*‖riemannZeta₁ s6‖:=
  fun w hw=>(hup w hw).trans hMf
 set Z:Set ℂ:={ρ | riemannZeta ρ=0∧ρ∈closedBall s6 (11/5*u)} with hZ
 have azw:Z.Finite:=by
  apply ((isCompact_closedBall s6 (11/5*u)).inter_riemannZetaZeros_finite).subset
  rintro ρ ⟨h0,s8⟩
  exact ⟨s8,h0⟩
 set S:=azw.toFinset with hS
 have aie:∀ ρ∈closedBall s6 (11/5*u),ρ≠1:=by
  intro ρ s8; apply xp; rw[mem_closedBall,b8] at s8; linarith
 have zl:∀ ρ∈S,ρ∈closedBall s6 (11/5*u):=by
  intro ρ s8; rw[hS,an] at s8; exact s8.2
 have av6:∀ ρ∈S,riemannZeta ρ=0:=by
  intro ρ s8; rw[hS,an] at s8; exact s8.1
 have aaw:∀ ρ∈closedBall s6 (11/5*u),riemannZeta₁ ρ=0->ρ∈S:=by
  intro ρ s8 h0
  have yd:=aie ρ s8
  rw[tb yd] at h0
  rw[hS,an]
  exact ⟨(rb.mp h0).resolve_left (cb.mpr yd),s8⟩
 have hS1:∀ ρ∈S,riemannZeta₁ ρ=0:=by
  intro ρ s8; rw[tb (aie ρ (zl ρ s8)),av6 ρ s8,mul_zero]
 have h11:(0:ℝ)<11/5*u:=by linarith
 have h12:(0:ℝ)<12/5*u:=by linarith
 have a3p:1<=M*‖riemannZeta₁ s6‖:=by
  refine br ?_ hMf
  nlinarith[a8 ht hB (by norm_num) (eg t)]
 have hJ:=p8 (c:=s6) (r:=11/5*u) (R:=12/5*u)
  (f:=riemannZeta₁) (by rw[a7 h11]; exact h11)
  (by rw[a7 h11,a7 h12]; linarith) a3p
  (fun z _=>bg.analyticAt z) zv
  (by rw[a7 h12]; exact hbound)
 rw[a7 h11] at hJ
 have anl:0<‖riemannZeta₁ s6‖:=g7.mpr zv
 have hRr:12/5*u/(11/5*u)=12/11:=by
  rw[mul_div_mul_right _ _ hu.ne']; norm_num
 rw[mul_div_cancel_right₀ M anl.ne',hRr] at hJ
 have xh:m0 (bn riemannZeta₁ (closedBall s6 (11/5*u)))
   ⊆ ↑S:=by
  intro w hw
  have hwB:w∈closedBall s6 (11/5*u):=
   (bn riemannZeta₁ _).supportWithinDomain hw
  rw[b9]
  apply aaw w hwB
  by_contra hz
  apply hw
  rw[aag bg hwB]
  have:analyticOrderAt riemannZeta₁ w=0:=fm.mpr (Or.inr hz)
  simp[analyticOrderNatAt,this]
 rw[k7 _ xh] at hJ
 push_cast at hJ
 have hlM:0<=aa M:=bd w6
 have hN:((∑ ρ∈S,analyticOrderNatAt riemannZeta₁ ρ:ℕ):ℝ)<=12*aa M:=by
  have e:((∑ ρ∈S,analyticOrderNatAt riemannZeta₁ ρ:ℕ):ℝ)=
    ∑ ρ∈S,((bn riemannZeta₁ (closedBall s6 (11/5*u)) ρ:ℤ):ℝ):=by
   push_cast
   apply ai rfl
   intro ρ s8
   rw[aag bg (zl ρ s8)]
   norm_cast
  rw[e]
  refine hJ.trans ?_
  have ur:1/12<=aa (12/11):=by
   have:=b5 (show (0:ℝ)<12/11 by norm_num)
   norm_num at this ⊢; linarith
  calc aa M/aa (12/11)<=aa M/(1/12):=
        bb hlM (by norm_num) ur
   _=12*aa M:=by ring
 obtain ⟨sc,hsc⟩:∃ sc:ℂ,
   sc=∑ ρ∈S,(analyticOrderNatAt riemannZeta₁ ρ:ℂ)/(s6-ρ):=⟨_,rfl⟩
 have hL:=aiy bg tl hu zv S
  zl aaw w6 hbound (mem_closedBall_self (by linarith)) zv
 rw[<- hsc] at hL
 have av7:‖logDeriv riemannZeta₁ s6-sc‖<=13100*(aa M+1)/u:=by
  refine hL.trans (a4 ?_ hu.le)
  have av8:=zm
  have ast:0<=aa 11:=bd (by norm_num)
  have:=a8 hN av8.le ast (by linarith)
  nlinarith
 have hev:riemannZeta =ᶠ[𝓝 s6] fun w=>riemannZeta₁ w/(w-1):=by
  filter_upwards[fw.mem_nhds abu] with w hw
  have zu:w≠1:=hw
  rw[tb zu,jb _ (cb.mpr zu)]
 have hld:logDeriv riemannZeta s6=logDeriv riemannZeta₁ s6-1/(s6-1):=by
  rw[(oz hev).self_of_nhds,
   tg (f:=riemannZeta₁) (g:=fun w=>w-1) s6 zv
    (show s6-1≠0 from cb.mpr abu) (bg s6) (by fun_prop)]
  congr 1
  simp[g9]
 have hinv:‖1/(s6-1)‖<=1:=by
  rw[i4,norm_one,dw (g7.mpr (cb.mpr abu))]
  have:=a6 (s6-1)
  rw[sub_im,aei,one_im,kg] at this
  linarith
 have aui:sc.re=∑ ρ∈S,(analyticOrderNatAt riemannZeta₁ ρ:ℝ)*(1/(s6-ρ)).re:=by
  rw[hsc,Complex.re_sum]
  apply ai rfl
  intro ρ _
  rw[jd,<- m7,Complex.re_ofReal_mul]
 have vw:∀ ρ∈S,0<=(1/(s6-ρ)).re:=by
  intro ρ s8
  have yd:ρ.re<1:=by
   by_contra h; push_neg at h; exact ct h (av6 ρ s8)
  rw[jz,Complex.inv_re]
  apply fe _ (Complex.normSq_nonneg _)
  rw[sub_re,abt]; linarith
 have u5:(-logDeriv riemannZeta s6).re<=1+13100*(aa M+1)/u-
   ∑ ρ∈S,(analyticOrderNatAt riemannZeta₁ ρ:ℝ)*(1/(s6-ρ)).re:=by
  rw[hld,neg_sub,sub_re,<- aui]
  have h1:= ot (1/(s6-1))
  have h2:=cm (logDeriv riemannZeta₁ s6-sc)
  rw[abs_le,sub_re] at h2
  linarith[h2.1]
 have af3:0<=∑ ρ∈S,(analyticOrderNatAt riemannZeta₁ ρ:ℝ)*(1/(s6-ρ)).re:=
  cj (fun ρ s8=>b7 (av _) (vw ρ s8))
 refine ⟨by linarith, ?_⟩
 intro ρ yw ahm
 have arf:ρ∈S:=by rw[hS,an]; exact ⟨yw,ahm⟩
 have hm1:(1:ℝ)<=analyticOrderNatAt riemannZeta₁ ρ:=by
  exact_mod_cast aju bg (tl ρ)
   (hS1 ρ arf)
 have a6s:=lb
  (f:=fun ρ=>(analyticOrderNatAt riemannZeta₁ ρ:ℝ)*(1/(s6-ρ)).re)
  (fun ρ s8=>b7 (av _) (vw ρ s8)) arf
 have h1:(1/(s6-ρ)).re<=(analyticOrderNatAt riemannZeta₁ ρ:ℝ)*(1/(s6-ρ)).re:=by
  nlinarith[vw ρ arf]
 linarith[u5]
lemma auj {α α' A A' vd anm:ℝ} (h:GB α A vd) (hα:α<=α') (hA:A<=A') (ht:vd<=anm)
  (ht3:3<=anm):GB α' A' anm:=by
 intro s hs tu arh
 have hs3:3<=|s.im|:=ht3.trans hs
 have hl:1<=aa |s.im|:=by
  have h1:af 1<=|s.im|:=by have:=f7; linarith
  have:=a5 (bx 1) h1; rwa[kt] at this
 have h1:aa |s.im|^(-α')<=aa |s.im|^(-α):=
  al hl (by linarith)
 calc ‖riemannZeta s‖<=aa |s.im|^A:=h s (ht.trans hs) (by linarith) arh
  _<=aa |s.im|^A':=al hl hA
lemma adq {α A vd:ℝ} (hGB:GB α A vd) (hA:0<=A) (hα:0<=α) {T t η θ:ℝ}
  (hT:vd+4<=T) (af6:3<=vd) (htT:T<=|t|) (bdm:|t|<=2*T) (hη:0<η)
  (bcd:η<=θ/5) (zj:θ<=1) (hθ:θ<=(2*aa T)^(-α)):
  ∀ z∈sphere (((1+η:ℝ):ℂ)+t *I) (12/5*(θ/3)),
   ‖riemannZeta z‖<=(2*aa T)^A:=by
 intro z hz
 rw[mem_sphere,b8] at hz
 have tu:|z.re-(1+η)|<=12/5*(θ/3):=by
  have:=cm (z-(((1+η:ℝ):ℂ)+t *I))
  rw[hz] at this
  have e:(z-(((1+η:ℝ):ℂ)+t *I)).re=z.re-(1+η):=by simp
  rwa[e] at this
 have um:|z.im-t|<=12/5*(θ/3):=by
  have:=a6 (z-(((1+η:ℝ):ℂ)+t *I))
  rw[hz] at this
  have e:(z-(((1+η:ℝ):ℂ)+t *I)).im=z.im-t:=by simp
  rwa[e] at this
 have am9:0<=θ:=by linarith
 rw[abs_le] at tu
 have adr:T-1<=|z.im|:=by
  have:=de t z.im; rw[jj] at this; linarith
 have ahn:|z.im|<=2*T+1:=by
  have:=de z.im t; linarith
 have ua:0<T:=by linarith
 have al7:0<aa |z.im|:=eo (by linarith)
 have apn:aa |z.im|<=2*aa T:=by
  calc aa |z.im|<=aa (T^2):=a5 (by linarith) (by nlinarith)
   _=2*aa T:=by rw[cq]; norm_num
 have hrp:θ<=aa |z.im|^(-α):=
  hθ.trans (c1 al7 apn (by linarith))
 calc ‖riemannZeta z‖<=aa |z.im|^A:=hGB z (by linarith) (by linarith) (by linarith)
  _<=(2*aa T)^A:=dh al7.le apn hA
theorem ari {α A vd:ℝ} (hGB:GB α A vd) (bdn:1/2<=α) (bdo:α<1) (hA:0<=A)
  (af6:3<=vd):ZFR:=by
 obtain ⟨xg,ajv,abe,azx⟩:=z4
 intro K
 obtain ⟨c,ajw⟩:∃ c:ℝ,c=2000000*(A+4):=⟨_,rfl⟩
 have t9:0<c:=by rw[ajw]; linarith
 have hc5:5<=c:=by rw[ajw]; linarith
 obtain ⟨K',al8⟩:∃ K':ℝ,K'=max K 0:=⟨_,rfl⟩
 have a3q:K<=K':=by rw[al8]; exact bq _ _
 have bdp:0<=K':=by rw[al8]; exact cd _ _
 obtain ⟨ε,al9⟩:∃ ε:ℝ,ε=1-α:=⟨_,rfl⟩
 have hε:0<ε:=by rw[al9]; linarith
 obtain ⟨X₀,ann⟩:∃ X₀:ℝ,X₀=max (max 1 (4*(3*|abe|+5))) (2/xg):=⟨_,rfl⟩
 have hX1:1<=X₀:=by rw[ann]; exact br (bq _ _) (bq _ _)
 have hX2:4*(3*|abe|+5)<=X₀:=by rw[ann]; exact br (cd _ _) (bq _ _)
 have hX3:2/xg<=X₀:=by rw[ann]; exact cd _ _
 have e1:∀ᶠ L:ℝ in atTop,X₀<=aa L:=rm.eventually_ge_atTop X₀
 have e2:∀ᶠ L:ℝ in atTop,c*aa L<=L^(1/2:ℝ):=by
  have h:=(m4 (r:=1/2) (by norm_num)).bound (uc.mpr t9)
  filter_upwards[h,eventually_ge_atTop (1:ℝ)] with L hL hL1
  rw[au,au,bh (bd hL1),
   bh (ei (by linarith) _)] at hL
  calc c*aa L<=c*(1/c*L^(1/2:ℝ)):=ab hL t9.le
   _=L^(1/2:ℝ):=by rw[<- gv,kh t9.ne',iq]
 have e3:∀ᶠ L:ℝ in atTop,14*c*K'*aa L^2<=L^ε:=by
  obtain ⟨d,hd⟩:∃ d:ℝ,d=14*c*K':=⟨_,rfl⟩
  have hd0:0<=d:=by rw[hd]; positivity
  have h:=(m4 (r:=ε/2) (by linarith)).bound
   (uc.mpr (show (0:ℝ)<d+1 by linarith))
  filter_upwards[h,eventually_ge_atTop (1:ℝ)] with L hL hL1
  rw[au,au,bh (bd hL1),
   bh (ei (by linarith) _)] at hL
  have vc:0<L:=by linarith
  have hpow:(L^(ε/2))^2=L^ε:=by
   rw[<- da,<- d7 vc.le]; congr 1; push_cast; ring
  have aax:=bd hL1
  have h2:aa L^2<=(1/(d+1))^2*L^ε:=by
   rw[<- hpow,<- i5]; exact aj aax hL 2
  rw[<- hd]
  have a3r:0<=L^ε:=ei vc.le _
  have hdd:d*(1/(d+1))^2<=1:=by
   rw[l8,sf,m8,dw (by positivity)]; nlinarith
  calc d*aa L^2<=d*((1/(d+1))^2*L^ε):=ab h2 hd0
   _=(d*(1/(d+1))^2)*L^ε:=by ring
   _<=1*L^ε:=ag hdd a3r
   _=L^ε:=iq _
 obtain ⟨L₁,azy⟩:=eventually_atTop.mp (e1.and (e2.and e3))
 refine ⟨max (vd+4) (af L₁),fun ρ yw bcf hT=>?_⟩
 have bdq:ρ.re<1:=by
  by_contra h; push_neg at h; exact ct h yw
 obtain ⟨T,aai⟩:∃ T,T=|ρ.im|:=⟨_,rfl⟩
 rw[<- aai] at hT ⊢
 have hT4:vd+4<=T:=(bq _ _).trans hT
 have hTe:af L₁<=T:=(cd _ _).trans hT
 have ua:0<T:=by linarith
 obtain ⟨L,ads⟩:∃ L,L=aa T:=⟨_,rfl⟩
 rw[<- ads]
 have awb:L₁<=L:=by
  rw[ads]; have:=a5 (bx _) hTe; rwa[kt] at this
 obtain ⟨hX,hc2,hc3⟩:=azy L awb
 obtain ⟨tz,afc⟩:∃ tz,tz=aa L:=⟨_,rfl⟩
 rw[<- afc] at hX hc2 hc3 ⊢
 have ano:1<=tz:=hX1.trans hX
 have ug:0<L:=by rw[ads]; exact eo (by linarith)
 have hLe:af 1<=L:=by
  rw[<- fl ug,<- afc]; exact b4.mpr ano
 have hL2:2<=L:=by have:=i9; linarith
 have h2L:1<=2*L:=by linarith
 have af8:0<2*L:=by linarith
 obtain ⟨θ,abv⟩:∃ θ:ℝ,θ=(2*L)^(-α):=⟨_,rfl⟩
 have adt:0<θ:=by rw[abv]; exact dc af8 _
 have zj:θ<=1:=by rw[abv]; exact er h2L (by linarith)
 have awd:1/(2*L)<=θ:=by
  rw[abv,jz,<- o2]
  exact al h2L (by linarith)
 have ajx:θ=(2:ℝ)^(-α)*L^(-α):=by
  rw[abv,e6 (by norm_num) ug.le]
 have h2a:(2:ℝ)^(-α)<=1:=er (by norm_num) (by linarith)
 have h2b:(1/2:ℝ)<=(2:ℝ)^(-α):=by
  rw[show (1/2:ℝ)=(2:ℝ)^(-1:ℝ) by rw[o2]; norm_num]
  exact al (by norm_num) (by linarith)
 have hLa:L^(-α)<=L^(-(1/2:ℝ)):=
  al (by linarith) (by linarith)
 have awe:0<L^(-α):=dc ug _
 have auk:c*tz*θ<=1:=by
  have h1:θ<=L^(-(1/2:ℝ)):=by
   rw[ajx]
   calc (2:ℝ)^(-α)*L^(-α)<=1*L^(-α):=ag h2a awe.le
    _=L^(-α):=iq _
    _<=L^(-(1/2:ℝ)):=hLa
  have h2:L^(1/2:ℝ)*L^(-(1/2:ℝ))=1:=by
   rw[<- c6 ug]; norm_num
  calc c*tz*θ<=L^(1/2:ℝ)*L^(-(1/2:ℝ)):=
        a8 hc2 h1 adt.le (ei ug.le _)
   _=1:=h2
 have aja:0<c*tz:=ji t9 (by linarith)
 obtain ⟨η,aab⟩:∃ η:ℝ,η=θ/(c*tz):=⟨_,rfl⟩
 have ye:0<η:=by rw[aab]; exact mo adt aja
 have awf:θ^2<=η:=by
  rw[aab,bl aja]
  linarith[ab auk adt.le]
 have apr:η<=θ/5:=by
  rw[aab]
  exact bb adt.le (by norm_num)
   (by linarith[a8 hc5 ano (by norm_num) t9.le])
 have aps:η<=1/tz:=by
  rw[aab,ax aja (by linarith)]
  linarith[ag zj (by linarith:(0:ℝ)<=tz),
   ag (by linarith:(1:ℝ)<=c) (by linarith:(0:ℝ)<=tz)]
 have ank:η<=1:=aps.trans (by rw[dw (by linarith)]; exact ano)
 have arj:η<xg:=by
  have h1:2<=tz*xg:=by have:=hX3.trans hX; rwa[ay ajv] at this
  have h2:1/tz<=xg/2:=by rw[ax (by linarith) (by norm_num)]; linarith
  linarith
 have bdr:η*(3*|abe|+5)<=1/4:=by
  have h4:4*(3*|abe|+5)<=tz:=hX2.trans hX
  calc η*(3*|abe|+5)<=(1/tz)*(3*|abe|+5):=
        ag aps (by positivity)
   _<=1/4:=by rw[ki,iq,ay (by linarith)]; linarith
 obtain ⟨B,ajy⟩:∃ B:ℝ,B=(2*L)^A:=⟨_,rfl⟩
 have hB1:1<=B:=by rw[ajy]; exact e5 h2L hA
 have asy:θ<=(2*aa T)^(-α):=by rw[<- ads,abv]
 have asz:=adq hGB hA (by linarith) (T:=T) (t:=ρ.im) (η:=η) (θ:=θ) hT4 af6
  (by rw[aai]) (by rw[aai]; linarith[eg ρ.im]) ye apr zj asy
 have as0:=adq hGB hA (by linarith) (T:=T) (t:=2*ρ.im) (η:=η) (θ:=θ) hT4 af6
  (by rw[n4,abs_two,<- aai]; linarith) (by rw[n4,abs_two,<- aai])
  ye apr zj asy
 rw[<- ads,<- ajy] at asz as0
 have yf:0<θ/3:=mo adt (by norm_num)
 have x8:θ/3<=1/3:=by linarith
 have hT7:4<=|ρ.im|:=by rw[<- aai]; linarith
 have h2T:4<=|2*ρ.im|:=by rw[n4,abs_two,<- aai]; linarith
 obtain ⟨hA1,awg⟩:=aex hT7 ye ank yf x8 hB1 asz
 obtain ⟨hA2,-⟩:=aex h2T ye ank yf x8 hB1 as0
 obtain ⟨E,hE⟩:∃ E:ℝ,E=13100*(aa (4*B/η)+1)/(θ/3):=⟨_,rfl⟩
 rw[<- hE] at hA1 awg hA2
 have anp:4*B/η<=4*B*(2*L)^2:=by
  rw[ay ye]
  have h1:(1/(2*L))^2<=θ^2:=aj (by positivity) awd 2
  have h2:(2*L)^2*(1/(2*L))^2=1:=by
   rw[<- i5,kh af8.ne',sf]
  have h3:1<=(2*L)^2*η:=by
   calc (1:ℝ)=(2*L)^2*(1/(2*L))^2:=h2.symm
    _<=(2*L)^2*θ^2:=ab h1 (by positivity)
    _<=(2*L)^2*η:=ab awf (by positivity)
  linarith[ab h3 (show (0:ℝ)<=4*B by linarith)]
 have anq:aa (4*B/η)+1<=(2*A+8)*tz:=by
  have h1:aa (4*B/η)<=aa (4*B*(2*L)^2):=
   a5 (mo (by linarith) ye) anp
  have h2:aa (4*B*(2*L)^2)=
    aa 4+A*aa (2*L)+2*aa (2*L):=by
   rw[ca (ne_of_gt (by linarith:(0:ℝ)<4*B)) (l7 2 af8.ne'),
    ca (by norm_num) (ne_of_gt (by linarith:(0:ℝ)<B)),ajy,
    oj af8,cq]
   push_cast; ring
  have h3:aa (2*L)=aa 2+tz:=by
   rw[ca (by norm_num) ug.ne',afc]
  have h4:aa 4<=3:=by
   have:=bz (show (0:ℝ)<4 by norm_num); linarith
  have h5:aa 2<1:=by have:=Real.log_two_lt_d9; linarith
  have h6:0<=aa 2:=bd (by norm_num)
  rw[h2,h3] at h1
  linarith[ab h5.le hA,b7 (by linarith:(0:ℝ)<=A+6)
   (by linarith:(0:ℝ)<=tz-1)]
 have bds:E*η<=1/20:=by
  have e:E*η=39300*(aa (4*B/η)+1)/(c*tz):=by
   rw[hE,aab]; field_simp; ring
  rw[e,ay aja,ajw]
  linarith[b7 (by linarith:(0:ℝ)<=A+4) (by linarith:(0:ℝ)<=tz)]
 have bdt:=ahk (σ:=1+η) (γ:=ρ.im) (by linarith)
 have hX0:=azx η ye arj
 have amb:(((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I)-ρ=((1+η-ρ.re:ℝ):ℂ):=by
  apply kn <;> simp
 have anr:0<1+η-ρ.re:=by linarith
 have af9:η/7<=1-ρ.re:=by
  by_cases hin:ρ∈closedBall (((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I) (11/5*(θ/3))
  ·have hb:=awg ρ yw hin
   rw[amb] at hb
   have tu:(1/((1+η-ρ.re:ℝ):ℂ)).re=1/(1+η-ρ.re):=by
    rw[<- Complex.ofReal_one,<- Complex.ofReal_div,o8]
   rw[tu] at hb
   have bcg:=k6 abe
   have key:4*(1/(1+η-ρ.re))<=3*(1/η)+3*|abe|+5+5*E:=by
    linarith
   have hy:(1/(1+η-ρ.re))*(1+η-ρ.re)=1:= one_div_mul_cancel anr.ne'
   have a75:η*(1/η)=1:=kh ye.ne'
   have k2:=ab key ye.le
   have k3:4*η*(1/(1+η-ρ.re))<=7/2:=by linarith
   have k4:=ag k3 anr.le
   have hy':η*((1/(1+η-ρ.re))*(1+η-ρ.re))=η:=by rw[hy,di]
   linarith
  ·rw[mem_closedBall,b8,not_le] at hin
   have:‖ρ-(((1+η:ℝ):ℂ)+(ρ.im:ℂ)*I)‖=1+η-ρ.re:=by
    rw[<- norm_neg,neg_sub,amb,ba,au,a7 anr]
   rw[this] at hin
   linarith
 have bdu:L^ε/2<=θ*L:=by
  rw[ajx]
  have h1:L^(-α)*L=L^ε:=by
   rw[al9,show (1-α)=-α+1 by ring,c6 ug,fi]
  calc L^ε/2=(1/2)*L^ε:=by ring
   _<=(2:ℝ)^(-α)*L^ε:=ag h2b (ei ug.le _)
   _=(2:ℝ)^(-α)*L^(-α)*L:=by rw[gv,h1]
 have uq:K'*tz/L<=η/7:=by
  rw[ay ug,aab]
  have:θ/(c*tz)/7*L=θ*L/(7*c*tz):=by ring
  rw[this,bl (ji (ji (by norm_num) t9) (by linarith))]
  linarith
 have hKK:K*tz/L<=K'*tz/L:=
  a4 (ag a3q (by linarith)) ug.le
 linarith
theorem apt:(∃ α<1,∃ A vd,GB α A vd)->ZFR:=by
 rintro ⟨α,hα,A,vd,h⟩
 exact ari (auj h (bq α (1/2)) (bq A 0) (bq vd 3)
  (cd _ _)) (cd _ _) (max_lt hα (by norm_num)) (cd _ _)
  (cd _ _)
end bt.abg
end
section
namespace bt.abw
open Complex Real Filter Finset
export bt.abg (ZFR)
def ZD:Prop:=∃ A:ℝ,A<3∧∃ B C:ℝ,∀ σ T:ℝ,2<=T->
    (∑ᶠ ρ∈{ρ:ℂ | riemannZeta ρ=0∧σ<=ρ.re∧0<ρ.re∧|ρ.im|<=T},
     (analyticOrderNatAt riemannZeta ρ:ℝ))<=C*T^(A*(1-σ))*aa T^B
end bt.abw
end
section
namespace bt.ZD
open Complex Finset
open scoped Real
noncomputable def ee (x:ℝ):ℂ:=d6 (((2*π*x:ℝ):ℂ)*I)
lemma w5 (x:ℝ):‖ee x‖=1:=k9 _
lemma aj3 (x y:ℝ):ee (x+y)=ee x*ee y:=by
 unfold ee; rw[<- jc]; congr 1; push_cast; ring
lemma an1 (k:ℤ):ee k=1:=by
 unfold ee
 have:(((2*π*(k:ℝ):ℝ):ℂ)*I)=(k:ℂ)*(2*π*I):=by push_cast; ring
 rw[this,Complex.exp_int_mul_two_pi_mul_I]
lemma ahq (x:ℝ) (k:ℤ):ee (x+k)=ee x:=by
 rw[aj3,an1,di]
lemma adw (x:ℝ):ee (-x)=(starRingEnd ℂ) (ee x):=by
 unfold ee
 rw[<- m2,qb,lr,n1]
 congr 1; push_cast; ring
lemma az7 (d:ℝ):ee d=(fo (2*π*d):ℂ)+(en (2*π*d):ℂ)*I:=by
 unfold ee; rw[Complex.exp_mul_I,<- Complex.ofReal_cos,<- Complex.ofReal_sin]
lemma aff {x y:ℝ} (hx:0<x) (tv:x<=y) (hy:y<π):
  fo y/en y<=fo x/en x:=by
 have sx:0<en x:=gh hx (by linarith)
 have sy:0<en y:=gh (by linarith) hy
 rw[ax sy sx]
 have h:=Real.sin_nonneg_of_nonneg_of_le_pi (oa.mpr tv) (by linarith)
 rw[Real.sin_sub] at h
 linarith
lemma an2 {x:ℝ} (hx:0<x) (hx2:x<=π/2):0<=fo x/en x:=
 fe (Real.cos_nonneg_of_mem_Icc ⟨by linarith,hx2⟩)
  (gh hx (by linarith[du])).le
lemma an3 {x:ℝ} (hx:0<x) (hx2:x<=π/2):fo x/en x<=1/x:=by
 have sx:0<en x:=gh hx (by linarith[du])
 rw[ax sx hx]
 rcases mn hx2 with h | h
 ·rw[h,Real.cos_pi_div_two]; simp[Real.sin_pi_div_two]
 ·have hc:0<fo x:=Real.cos_pos_of_mem_Ioo ⟨by linarith,h⟩
  have:=Real.lt_tan hx h
  rw[Real.tan_eq_sin_div_cos,na hc] at this
  linarith
lemma ahr {d:ℝ} (hs:en (π*d)≠0):
  ((-1/2:ℂ)+((-(fo (π*d)/en (π*d))/2:ℝ):ℂ)*I)*(ee d-1)=1:=by
 rw[az7]
 have h2:2*π*d=2*(π*d):=by ring
 rw[h2,Real.cos_two_mul,Real.sin_two_mul]
 set s:=en (π*d)
 set c:=fo (π*d)
 have hsc:s^2+c^2=1:=Real.sin_sq_add_cos_sq _
 apply kn
 ·simp only[mul_re,add_re,sub_re,ofReal_re,I_re,mul_im,ofReal_im,I_im,add_im,sub_im,
   one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  ring
 ·simp only[mul_re,add_re,sub_re,ofReal_re,I_re,mul_im,ofReal_im,I_im,add_im,sub_im,
   one_re,one_im,div_ofNat_re,neg_re,div_ofNat_im,neg_im]
  field_simp
  linear_combination (-2*c:ℝ)*hsc
lemma apx (κ:ℕ->ℝ) (z:ℕ->ℂ) (hz:∀ j,‖z j‖=1) (K:ℕ)
  (u6:∀ j,j+1<K+1->κ j<=κ (j+1)):
  ‖∑ j∈range (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+(κ 0:ℂ)*z 0‖
   <= κ K-κ 0:=by
 induction K with
 | zero=>
  rw[i3,norm_le_zero_iff,Finset.sum_range_one]; ring
 | succ K ih=>
  have ih':=ih (fun j hj=>u6 j (by omega))
  have hK:=u6 K (by omega)
  rw[dk]
  have e:∑ j∈range (K+1),(κ j:ℂ)*(z (j+1)-z j)+
    (κ (K+1):ℂ)*(z (K+1+1)-z (K+1))-(κ (K+1):ℂ)*z (K+1+1)+
    (κ 0:ℂ)*z 0=
    (∑ j∈range (K+1),(κ j:ℂ)*(z (j+1)-z j)-(κ K:ℂ)*z (K+1)+
     (κ 0:ℂ)*z 0)+((κ K-κ (K+1):ℝ):ℂ)*z (K+1):=by
   push_cast; ring
  rw[e]
  refine (ds _ _).trans ?_
  rw[bo,hz,di,ba,au,abs_of_nonpos (by linarith)]
  linarith
theorem adx (φ:ℕ->ℝ) (K:ℕ) {δ:ℝ} (uf:0<δ) (zn:δ<=1/2)
  (hd:∀ j<K,δ<=φ (j+1)-φ j∧φ (j+1)-φ j<=1-δ)
  (u6:∀ j,j+1<K->φ (j+1)-φ j<=φ (j+2)-φ (j+1)):
  ‖∑ j∈range (K+1),ee (φ j)‖<=1+2*(fo (π*δ)/en (π*δ)):=by
 have hpd:0<π*δ:=ji du uf
 have arn:π*δ<=π/2:=by nlinarith[du]
 have bdz:=an2 hpd arn
 rcases c7 K with rfl | hK
 ·simp[w5]; linarith
 set d:ℕ->ℝ:=fun j=>φ (j+1)-φ j with apy
 set B:ℝ:=fo (π*δ)/en (π*δ)
 set κ:ℕ->ℝ:=fun j=>-(fo (π*d j)/en (π*d j))/2 with hκ
 set z:ℕ->ℂ:=fun j=>ee (φ j) with apz
 have hzn:∀ j,‖z j‖=1:=fun j=>w5 _
 have agc:∀ j<K,π*δ<=π*d j∧π*d j<=π-π*δ:=by
  intro j hj
  obtain ⟨h1,h2⟩:=hd j hj
  constructor
  ·exact ab h1 du.le
  ·have:=ab h2 du.le; linarith
 have aro:∀ j<K,en (π*d j)≠0:=by
  intro j hj
  obtain ⟨h1,h2⟩:=agc j hj
  exact (gh (by linarith) (by linarith)).ne'
 have awv:∀ j<K,-B/2<=κ j∧κ j<=B/2:=by
  intro j hj
  obtain ⟨h1,h2⟩:=agc j hj
  have u1:fo (π*d j)/en (π*d j)<=B:=
   aff hpd h1 (by linarith)
  have u2:fo (π-π*δ)/en (π-π*δ)<=
    fo (π*d j)/en (π*d j):=
   aff (by linarith) h2 (by linarith)
  rw[Real.cos_pi_sub,Real.sin_pi_sub,p9] at u2
  simp only[hκ]
  constructor <;> linarith
 have a31:∀ j,j+1<K->κ j<=κ (j+1):=by
  intro j hj
  obtain ⟨h1,_⟩:=agc j (by omega)
  obtain ⟨_,h2'⟩:=agc (j+1) hj
  have hm:=u6 j hj
  have:fo (π*d (j+1))/en (π*d (j+1))<=
    fo (π*d j)/en (π*d j):=
   aff (by linarith) (ab (by simpa [apy] using hm)
    du.le) (by linarith)
  simp only[hκ]; linarith
 have hzj:∀ j<K,z j=((-1/2:ℂ)+(κ j:ℂ)*I)*(z (j+1)-z j):=by
  intro j hj
  have hzz:z (j+1)=z j*ee (d j):=by
   simp only[apz,apy]; rw[<- aj3]; congr 1; ring
  rw[hzz,show z j*ee (d j)-z j=z j*(ee (d j)-1) by ring,mul_left_comm,
   ahr (aro j hj),di]
 obtain ⟨K',rfl⟩:∃ K',K=K'+1:=⟨K-1,by omega⟩
 have hA:∑ j∈range (K'+1),(-1/2:ℂ)*(z (j+1)-z j)=
   (-1/2:ℂ)*(z (K'+1)-z 0):=by
  rw[<- bc,r6 (fun j=>z j)]
 have af3:∑ j∈range (K'+1),z j=(-1/2:ℂ)*(z (K'+1)-z 0)+
   I*∑ j∈range (K'+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[ai rfl (fun j hj=>hzj j (bw.mp hj)),<- hA,bc,
   <- cu]
  exact ai rfl (fun j _=>by ring)
 have hsum:∑ j∈range (K'+1+1),z j=
   z (K'+1)+(-1/2:ℂ)*(z (K'+1)-z 0)+
    I*∑ j∈range (K'+1),(κ j:ℂ)*(z (j+1)-z j):=by
  rw[dk,af3]; ring
 have hab:=apx κ z hzn K' (fun j hj=>a31 j hj)
 set T:=∑ j∈range (K'+1),(κ j:ℂ)*(z (j+1)-z j)
 have hT:‖T‖<=(κ K'-κ 0)+|κ K'|+|κ 0|:=by
  have e:T=(T-(κ K':ℂ)*z (K'+1)+(κ 0:ℂ)*z 0)+(κ K':ℂ)*z (K'+1)-
    (κ 0:ℂ)*z 0:=by ring
  rw[e]
  refine (ej _ _).trans ?_
  refine (e8 (ds _ _) le_rfl).trans ?_
  rw[bo,bo,hzn,hzn,di,di,ba,ba,
   au,au]
  linarith
 rw[apz] at hsum
 simp only at hsum
 rw[hsum]
 have e2:ee (φ (K'+1))+(-1/2:ℂ)*(ee (φ (K'+1))-ee (φ 0))=
   (1/2:ℂ)*ee (φ (K'+1))+(1/2:ℂ)*ee (φ 0):=by ring
 rw[e2]
 refine (ds _ _).trans ?_
 refine (e8 (ds _ _) le_rfl).trans ?_
 rw[bo,bo,bo,w5,w5,kr]
 have h1:‖(1/2:ℂ)‖=1/2:=by norm_num
 rw[h1]
 obtain ⟨a1,a2⟩:=awv K' (by omega)
 obtain ⟨b1,b2⟩:=awv 0 (by omega)
 have:(κ K'-κ 0)+|κ K'|+|κ 0|<=2*B:=by
  rcases abs_cases (κ K') with ⟨h,_⟩ | ⟨h,_⟩ <;>
  rcases abs_cases (κ 0) with ⟨h',_⟩ | ⟨h',_⟩ <;> linarith
 linarith
lemma arp {δ:ℝ} (uf:0<δ) (zn:δ<=1/2):
  1+2*(fo (π*δ)/en (π*δ))<=2/δ:=by
 have hpd:0<π*δ:=ji du uf
 have arn:π*δ<=π/2:=by nlinarith[du]
 have h:=an3 hpd arn
 have hpi:3<π:=jq
 have h4:1/(π*δ)<=1/(3*δ):=dr (by positivity) (by nlinarith)
 have h5:2/δ-(1+2*(1/(3*δ)))=(4/3-δ)/δ:=by field_simp; ring
 have h6:0<=(4/3-δ)/δ:=fe (by linarith) uf.le
 linarith
theorem ac5 (φ:ℕ->ℝ) {A B:ℕ} (hAB:A<=B) {δ:ℝ} (uf:0<δ) (zn:δ<=1/2)
  (k:ℤ) (hd:∀ n,A<=n->n<B->k+δ<=φ (n+1)-φ n∧φ (n+1)-φ n<=k+1-δ)
  (u6:∀ n,A<=n->n+1<B->φ (n+1)-φ n<=φ (n+2)-φ (n+1)):
  ‖∑ n∈Icc A B,ee (φ n)‖<=2/δ:=by
 set ψ:ℕ->ℝ:=fun j=>φ (A+j)-k*(A+j:ℕ)
 have key:=adx ψ (B-A) uf zn
  (by
   intro j hj
   obtain ⟨h1,h2⟩:=hd (A+j) (by omega) (by omega)
   simp only[ψ]; push_cast
   have e:A+(j+1)=A+j+1:=by ring
   rw[e]; constructor <;> linarith)
  (by
   intro j hj
   have h:=u6 (A+j) (by omega) (by omega)
   simp only[ψ]; push_cast
   have e1:A+(j+1)=A+j+1:=by ring
   have e2:A+(j+2)=A+j+2:=by ring
   rw[e1,e2]; linarith)
 have hsum:∑ n∈Icc A B,ee (φ n)=∑ j∈range (B-A+1),ee (ψ j):=by
  rw[<- cy,dq]
  rw[show B+1-A=B-A+1 by omega]
  refine ai rfl (fun j _=>?_)
  simp only[ψ]
  rw[ro,show (-( (k:ℝ)*((A+j:ℕ):ℝ)))=(((-(k*(A+j:ℕ)):ℤ)):ℝ) by
   push_cast; ring,ahq]
 rw[hsum]
 exact key.trans (arp uf zn)
theorem ady (φ:ℕ->ℝ) {A B:ℕ} (hAB:A<=B) {δ:ℝ} (uf:0<δ)
  (zn:δ<=1/2) (k:ℤ)
  (hd:∀ n,A<=n->n<B->k+δ<=φ (n+1)-φ n∧φ (n+1)-φ n<=k+1-δ)
  (u6:∀ n,A<=n->n+1<B->φ (n+2)-φ (n+1)<=φ (n+1)-φ n):
  ‖∑ n∈Icc A B,ee (φ n)‖<=2/δ:=by
 have key:=ac5 (fun n=>-φ n) hAB uf zn (-k-1)
  (by
   intro n h1 h2
   obtain ⟨a,b⟩:=hd n h1 h2
   push_cast; constructor <;> linarith)
  (by intro n h1 h2; have:=u6 n h1 h2; linarith)
 have e:∑ n∈Icc A B,ee (-φ n)=(starRingEnd ℂ) (∑ n∈Icc A B,ee (φ n)):=by
  rw[m9]; exact ai rfl (fun n _=>adw _)
 rw[e,d4] at key
 exact key
def dd (φ:ℕ->ℝ) (n:ℕ):ℝ:=φ (n+1)-φ n
lemma aj4 (φ:ℕ->ℝ) {A B:ℕ} {lam:ℝ}
  (h2:∀ n,A<=n->n+2<=B->lam<=dd φ (n+1)-dd φ n):
  ∀ j n,A<=n->n+j+1<=B->(j:ℝ)*lam<=dd φ (n+j)-dd φ n:=by
 intro j
 induction j with
 | zero=>intro n _ _; simp
 | succ j ih=>
  intro n hn hj
  have h1:=ih n hn (by omega)
  have h3:=h2 (n+j) (by omega) (by omega)
  rw[show n+(j+1)=n+j+1 by ring]
  push_cast; linarith
lemma zo (G:Finset ℕ) (te:G.Nonempty)
  (y7:∀ a∈G,∀ b∈G,∀ m,a<=m->m<=b->m∈G):
  G=Icc (G.min' te) (G.max' te):=by
 ext n
 constructor
 ·intro hn
  exact ar.mpr ⟨G.min'_le n hn,G.le_max' n hn⟩
 ·intro hn
  rw[ar] at hn
  exact y7 _ (G.min'_mem te) _ (G.max'_mem te) n hn.1 hn.2
lemma uz (s:Finset ℕ) (φ:ℕ->ℝ):‖∑ n∈s,ee (φ n)‖<=s.card:=by
 refine (c5 _ _).trans ?_
 simp[w5]
lemma aeo (G:Finset ℕ) (c:ℝ) (hc:0<=c)
  (h:∀ a∈G,∀ b∈G,a<=b->(b:ℝ)-a<=c):(G.card:ℝ)<=c+1:=by
 rcases G.eq_empty_or_nonempty with he | te
 ·rw[he]; simp; linarith
 have hpq:G.min' te<=G.max' te:=G.min'_le _ (G.max'_mem te)
 have uj:G ⊆ Icc (G.min' te) (G.max' te):=fun n hn=>
  ar.mpr ⟨G.min'_le n hn,G.le_max' n hn⟩
 have h1:=cf uj
 rw[jv] at h1
 have h2:=h _ (G.min'_mem te) _ (G.max'_mem te) hpq
 have h3:((G.max' te+1-G.min' te:ℕ):ℝ)=(G.max' te:ℝ)-G.min' te+1:=by
  rw[il (by omega)]; push_cast; ring
 have h4:(G.card:ℝ)<=((G.max' te+1-G.min' te:ℕ):ℝ):=by exact_mod_cast h1
 linarith
theorem aa1             (φ : ℕ → ℝ) {A B : ℕ} (hAB : A + 1 ≤ B) {lam δ : ℝ} (vu   : 0 < lam)
    (uf : 0 < δ) (zn  : δ ≤ 1 / 2)
    (h2 : ∀ n, A ≤ n → n + 2 ≤ B → lam ≤ dd φ (n + 1) - dd φ n) :
    ‖∑ n ∈ Icc A B, ee (φ n)‖ ≤
      1 + (dd φ (B - 1) - dd φ A + 2) * (2 * δ / lam + 1 + 2 / δ) := by
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have gap := aj4    φ h2
  have mono : ∀ n m, A ≤ n → n ≤ m → m ≤ B' → dd φ n ≤ dd φ m := by
    intro n m hn hnm hm
    have := gap (m - n) n hn (by omega)
    rw [show n + (m - n) = m by omega] at this
    have : (0 : ℝ) ≤ ((m - n : ℕ) : ℝ) * lam := by positivity
    linarith
  set κ : ℕ → ℤ := fun n => ⌊dd φ n + δ⌋ with hκ
  have adz   : ∀ n m, A ≤ n → n ≤ m → m ≤ B' → κ n ≤ κ m := by
    intro n m hn hnm hm
    exact Int.floor_le_floor (by linarith [mono n m hn hnm hm])
  have hfl : ∀ n, (κ n : ℝ) ≤ dd φ n + δ ∧ dd φ n + δ < κ n + 1 := fun n =>
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  rw [Finset.sum_Icc_succ_top (by omega), ← Finset.sum_fiberwise_of_maps_to
    (g := κ) (t := Icc (κ A) (κ B')) (by
      intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      exact ⟨adz   A n le_rfl hn.1 hn.2, adz   n B' hn.1 hn.2 le_rfl⟩)]
  set W : ℝ := 2 * δ / lam + 1 + 2 / δ
  have yu   : ∀ k : ℤ, ‖∑ n ∈ Icc A B' with κ n = k, ee (φ n)‖ ≤ W := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => dd φ n < k + δ)]
    refine (norm_add_le _ _).trans ?_
    rw [Finset.filter_filter, Finset.filter_filter]
    set Gb := (Icc A B').filter (fun n => κ n = k ∧ dd φ n < k + δ)
    set Gg := (Icc A B').filter (fun n => κ n = k ∧ ¬ dd φ n < k + δ)
    have hb : ‖∑ n ∈ Gb, ee (φ n)‖ ≤ 2 * δ / lam + 1 := by
      refine (uz                  _ _).trans ?_
      refine aeo               Gb (2 * δ / lam) (by positivity) ?_
      intro a ha b hb' hab
      simp only [Gb, Finset.mem_filter, Finset.mem_Icc] at ha hb'
      have hg := gap (b - a) a ha.1.1 (by omega)
      rw [show a + (b - a) = b by omega, Nat.cast_sub hab] at hg
      have x1  := (hfl a).1
      rw [ha.2.1] at x1 
      have hk2 := hb'.2.2
      rw [le_div_iff₀ vu  ]; linarith
    have hg : ‖∑ n ∈ Gg, ee (φ n)‖ ≤ 2 / δ := by
      rcases Gg.eq_empty_or_nonempty with he | te 
      · rw [he]; simp; positivity
      have y7    : ∀ a ∈ Gg, ∀ b ∈ Gg, ∀ m, a ≤ m → m ≤ b → m ∈ Gg := by
        intro a ha b hb m ham hmb
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at ha hb ⊢
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · have := adz   a m ha.1.1 ham (by omega)
          have := adz   m b (by omega) hmb hb.1.2
          omega
        · have := mono a m ha.1.1 ham (by omega)
          intro v7 ; exact ha.2.2 (by linarith)
      rw [zo            Gg te  y7   ]
      have hpq : Gg.min' te  ≤ Gg.max' te  := Gg.min'_le _ (Gg.max'_mem te )
      have u3   : ∀ n, Gg.min' te  ≤ n → n ≤ Gg.max' te  → n ∈ Gg := fun n h1 h2 =>
        y7    _ (Gg.min'_mem te ) _ (Gg.max'_mem te ) n h1 h2
      refine ac5           φ hpq uf zn  k ?_ ?_
      · intro n h1 h2'
        have hn := u3   n h1 h2'.le
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at hn
        have := hfl n
        rw [hn.2.1] at this
        change k + δ ≤ dd φ n ∧ dd φ n ≤ k + 1 - δ
        constructor
        · push Not at hn; exact hn.2.2
        · linarith [this.2]
      · intro n h1 h2'
        have hn := u3   (n + 1) (by omega) h2'.le
        simp only [Gg, Finset.mem_filter, Finset.mem_Icc] at hn
        have := mono n (n + 1) (by have := (u3   n h1 (by omega)); simp only [Gg,
          Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1) (by omega) hn.1.2
        simpa [dd] using this
    linarith
  have a8l    : (((Icc (κ A) (κ B')).card : ℕ) : ℝ) ≤ dd φ B' - dd φ A + 2 := by
    rw [Int.card_Icc]
    have hle : κ A ≤ κ B' := adz   A B' le_rfl (by omega) le_rfl
    have h0 : (0 : ℤ) ≤ κ B' + 1 - κ A := by omega
    have : (((κ B' + 1 - κ A).toNat : ℕ) : ℝ) = ((κ B' + 1 - κ A : ℤ) : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg h0)
      exact_mod_cast this
    rw [this]; push_cast
    have a1 := (hfl A).2
    have a2 := (hfl B').1
    linarith
  have hW : 0 ≤ W := by positivity
  calc ‖∑ k ∈ Icc (κ A) (κ B'), ∑ n ∈ Icc A B' with κ n = k, ee (φ n) + ee (φ (B' + 1))‖
      ≤ ‖∑ k ∈ Icc (κ A) (κ B'), ∑ n ∈ Icc A B' with κ n = k, ee (φ n)‖ + 1 := by
        refine (norm_add_le _ _).trans ?_; rw [w5     ]
    _ ≤ (∑ k ∈ Icc (κ A) (κ B'), W) + 1 := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => yu   k))
    _ = ((Icc (κ A) (κ B')).card : ℝ) * W + 1 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (dd φ B' - dd φ A + 2) * W + 1 := by gcongr
    _ = _ := by ring
theorem afg (φ:ℕ->ℝ) {A B:ℕ} (hAB:A+1<=B) {lam:ℝ} (vu:0<lam)
  (h2:∀ n,A<=n->n+2<=B->lam<=dd φ (n+1)-dd φ n):
  ‖∑ n∈Icc A B,ee (φ n)‖<=(dd φ (B-1)-dd φ A+2)*(6+4/ak lam):=by
 have hD:0<=dd φ (B-1)-dd φ A:=by
  have:=aj4 φ h2 (B-1-A) A le_rfl (by omega)
  rw[show A+(B-1-A)=B-1 by omega] at this
  have:(0:ℝ)<=((B-1-A:ℕ):ℝ)*lam:=by positivity
  linarith
 have hs:0<ak lam:=iu.mpr vu
 have zr:ak lam^2=lam:=ly vu.le
 have key:∃ δ:ℝ,0<δ∧δ<=1/2∧2*δ/lam+1+2/δ<=5+4/ak lam:=by
  by_cases hl:lam<=1/4
  ·refine ⟨ak lam,hs, ?_, ?_⟩
   ·rw[show (1/2:ℝ)=ak (1/4) by
     rw[show (1/4:ℝ)=(1/2)^2 by norm_num,fk (by norm_num)]]
    exact dg hl
   ·have hm:=f5 vu.le
    have:2*ak lam/lam=2/ak lam:=by
     rw[div_eq_div_iff vu.ne' hs.ne']; linear_combination 2*hm
    rw[this]
    have:4/ak lam=2/ak lam+2/ak lam:=by ring
    linarith
  ·push Not at hl
   refine ⟨1/2,by norm_num,le_rfl, ?_⟩
   have h1:1/ak lam<=4:=by
    rw[ay hs]
    have:(1/4:ℝ)<=ak lam:=by
     rw[show (1/4:ℝ)=ak (1/16) by
      rw[show (1/16:ℝ)=(1/4)^2 by norm_num,fk (by norm_num)]]
     exact dg (by linarith)
    linarith
   have h2':2*(1/2)/lam=(1/ak lam)*(1/ak lam):=by
    rw[div_mul_div_comm,iq,f5 vu.le]; ring
   rw[h2']
   have:(1/ak lam)*(1/ak lam)<=4*(1/ak lam):=
    ag h1 (by positivity)
   have e:4/ak lam=4*(1/ak lam):=by ring
   have e1:2/(1/2:ℝ)=4:=by norm_num
   rw[e,e1]; linarith
 obtain ⟨δ,uf,zn,hW⟩:=key
 have:=aa1 φ hAB vu uf zn h2
 have tj:0<=4/ak lam:=by positivity
 calc ‖∑ n∈Icc A B,ee (φ n)‖<=1+(dd φ (B-1)-dd φ A+2)*(2*δ/lam+1+2/δ):=
       this
  _<=1+(dd φ (B-1)-dd φ A+2)*(5+4/ak lam):=by gcongr
  _<=_:=by nlinarith
lemma yx (f:ℕ->ℂ) {A B H r:ℕ} (hHA:H<=A) (hr:r<H)
  (xh:∀ n,(n<A∨B<n)->f n=0):
  ∑ m∈Icc (A+1-H) B,f (m+r)=∑ n∈Icc A B,f n:=by
 rw[<- cy,<- cy,Finset.sum_Ico_add']
 symm
 apply Finset.sum_subset
 ·intro n hn
  simp only[g4] at hn ⊢
  omega
 ·intro n _ hn
  apply xh
  simp only[g4] at hn
  omega
theorem arq (z:ℕ->ℂ) {A B H:ℕ} (hHA:H<=A)
  (xh:∀ n,(n<A∨B<n)->z n=0):
  (H:ℝ)^2*‖∑ n∈Icc A B,z n‖^2<=((B+H-A:ℕ):ℝ)*
   ∑ r∈range H,∑ r'∈range H,
    ‖∑ m∈Icc (A+1-H) B,z (m+r)*(starRingEnd ℂ) (z (m+r'))‖:=by
 set M:=Icc (A+1-H) B
 set v:ℕ->ℂ:=fun m=>∑ r∈range H,z (m+r)
 have hM:M.card=B+1-(A+1-H):=by simp only[M,jv]
 have h1:(H:ℂ)*∑ n∈Icc A B,z n=∑ m∈M,v m:=by
  simp only[v]
  rw[d0]
  rw[ai rfl (fun r hr=>yx z hHA (bw.mp hr) xh)]
  rw[a9,fa,cp]
 have h2:‖∑ m∈M,v m‖^2<=(M.card:ℝ)*∑ m∈M,‖v m‖^2:=by
  calc ‖∑ m∈M,v m‖^2<=(∑ m∈M,‖v m‖)^2:=by
        gcongr; exact c5 _ _
   _<=_:=sq_sum_le_card_mul_sum_sq
 have h3:∀ m,(‖v m‖^2:ℝ)=(∑ r∈range H,∑ r'∈range H,
   z (m+r)*(starRingEnd ℂ) (z (m+r'))).re:=by
  intro m
  have:v m*(starRingEnd ℂ) (v m)=∑ r∈range H,∑ r'∈range H,
    z (m+r)*(starRingEnd ℂ) (z (m+r')):=by
   simp only[v]; rw[m9,f8]
  rw[<- this,km]
  norm_cast
 have h4:∑ m∈M,‖v m‖^2<=∑ r∈range H,∑ r'∈range H,
   ‖∑ m∈M,z (m+r)*(starRingEnd ℂ) (z (m+r'))‖:=by
  simp_rw[h3]
  rw[<- Complex.re_sum]
  rw[d0]
  simp_rw[d0 (s:=M)]
  refine (ot _).trans ?_
  exact (c5 _ _).trans (ao (fun r _=>c5 _ _))
 have e:(H:ℝ)^2*‖∑ n∈Icc A B,z n‖^2=‖∑ m∈M,v m‖^2:=by
  rw[<- h1,bo,i5,gf]
 have hMc:M.card<=B+H-A:=by rw[hM]; omega
 rw[e]
 refine h2.trans ?_
 have h0:0<=∑ m∈M,‖v m‖^2:=cj (fun _ _=>by positivity)
 calc (M.card:ℝ)*∑ m∈M,‖v m‖^2<=((B+H-A:ℕ):ℝ)*∑ m∈M,‖v m‖^2:=by
       gcongr
  _<=_:=by gcongr
def d2 (φ:ℕ->ℝ) (n:ℕ):ℝ:=dd φ (n+1)-dd φ n
def d3 (φ:ℕ->ℝ) (n:ℕ):ℝ:=d2 φ (n+1)-d2 φ n
lemma auo (u:ℕ->ℝ) {A:ℕ} {c:ℝ}:
  ∀ j,(∀ n,A<=n->n<A+j->u (n+1)-u n<=c)->u (A+j)-u A<=j*c:=by
 intro j
 induction j with
 | zero=>intro _; simp
 | succ j ih=>
  intro h
  have h1:=ih (fun n h1 h2=>h n h1 (by omega))
  have h2:=h (A+j) (by omega) (by omega)
  rw[show A+(j+1)=A+j+1 by ring]
  push_cast; linarith
lemma ae1 (φ:ℕ->ℝ) (h m:ℕ):
  dd (fun m=>φ (m+h)-φ m) m=∑ j∈range h,d2 φ (m+j):=by
 have:=r6 (fun j=>dd φ (m+j)) h
 have e:∑ j∈range h,d2 φ (m+j)=∑ j∈range h,(dd φ (m+(j+1))-dd φ (m+j)):=by
  refine ai rfl (fun j _=>?_)
  simp only[d2]; rw[show m+(j+1)=m+j+1 by ring]
 rw[e,this]
 simp only[dd]
 rw[show m+1+h=m+h+1 by ring]
 simp only[ij]
 ring
lemma amj (φ:ℕ->ℝ) (h n:ℕ):
  dd (fun m=>φ (m+h)-φ m) (n+1)-dd (fun m=>φ (m+h)-φ m) n=
   ∑ j∈range h,d3 φ (n+j):=by
 rw[ae1,ae1,<- dn]
 refine ai rfl (fun j _=>?_)
 simp only[d3]
 rw[show n+1+j=n+j+1 by ring]
theorem agg (φ:ℕ->ℝ) {A B:ℕ} (hAB:A<=B) {ν κ:ℝ} (hν:0<ν)
  (ars:ν^2<=1/2) (hκ:1<=κ) (hA:2/ν<=A)
  (h3:∀ n,A<=n->n+3<=B->ν^4<=d3 φ n∧d3 φ n<=κ*ν^4):
  ‖∑ n∈Icc A B,ee (φ n)‖^2<=
   22*κ*((B-A+1:ℕ):ℝ)^2*ν+22*((B-A+1:ℕ):ℝ)/ν^2:=by
 set N:ℕ:=B-A+1 with hN
 have bd0:ν<=1:=by nlinarith
 have az8:1<=1/ν:=by rw[bl hν]; linarith
 have bck:1<=1/ν^2:=by rw[bl (by positivity)]; nlinarith
 have hN1:(1:ℝ)<=N:=by exact_mod_cast (show 1<=N by omega)
 have agh:((Icc A B).card:ℝ)=N:=by
  rw[jv,hN,show B+1-A=B-A+1 by omega]
 have hS:‖∑ n∈Icc A B,ee (φ n)‖<=N:=by
  rw[<- agh]; exact uz _ _
 set H:ℕ:=⌈1/ν⌉₊ with hH
 have hH1:1/ν<=H:=f9 _
 have hH2:(H:ℝ)<=2/ν:=by
  have:=ef (show 0<=1/ν by positivity)
  have:(2:ℝ)/ν=1/ν+1/ν:=by ring
  linarith
 have bcl:(1:ℝ)<=H:=az8.trans hH1
 have hHA:H<=A:=by exact_mod_cast hH2.trans hA
 by_cases hHN:N<H
 ·
  have h1:(N:ℝ)<1/ν:=Nat.lt_ceil.mp hHN
  have h2:1/ν<=1/ν^2:=by
   rw[ax hν (by positivity)]; nlinarith
  have hp:0<=22*κ*(N:ℝ)^2*ν:=by positivity
  have h3':(N:ℝ)*(1/ν^2)<=22*N/ν^2:=by
   rw[m8]; gcongr; linarith
  have hS2:‖∑ n∈Icc A B,ee (φ n)‖^2<=(N:ℝ)*(N:ℝ):=by
   rw[sq]; exact a8 hS hS (aw _) (by positivity)
  have h4:(N:ℝ)*(N:ℝ)<=(N:ℝ)*(1/ν^2):=
   ab (by linarith) (by positivity)
  linarith
 push Not at hHN
 set Bd:ℝ:=10*N*κ*ν+11/ν^2 with hBd
 have bd1:0<=Bd:=by positivity
 set z:ℕ->ℂ:=fun n=>if A<=n∧n<=B then ee (φ n) else 0 with hz
 have xh:∀ n,(n<A∨B<n)->z n=0:=by
  intro n hn; simp only[hz]; rw[if_neg (by omega)]
 have hS':∑ n∈Icc A B,ee (φ n)=∑ n∈Icc A B,z n:=by
  refine ai rfl (fun n hn=>?_)
  rw[ar] at hn; simp only[hz]; rw[if_pos hn]
 set C:ℕ->ℕ->ℂ:=fun r r'=>
  ∑ m∈Icc (A+1-H) B,z (m+r)*(starRingEnd ℂ) (z (m+r')) with hC
 have ate:∀ r r',r'<r->r<H->
   C r r'=∑ n∈Icc A (B-(r-r')),ee (φ (n+(r-r'))-φ n):=by
  intro r r' hrr hr
  set h:=r-r'
  have e1:C r r'=∑ m∈Icc (A+1-H) B,
    (fun n=>z (n+h)*(starRingEnd ℂ) (z n)) (m+r'):=by
   refine ai rfl (fun m _=>?_)
   simp only
   rw[show m+r'+h=m+r by omega]
  rw[e1,yx (fun n=>z (n+h)*(starRingEnd ℂ) (z n)) hHA (by omega)
   (fun n hn=>by simp only[xh n hn,map_zero,mul_zero])]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  ·intro n hn; simp only[ar] at hn ⊢; omega
  ·intro n hn
   simp only[Finset.mem_sdiff,ar] at hn
   rw[xh (n+h) (by omega),zero_mul]
  ·intro n hn
   simp only[ar] at hn
   simp only[hz]
   rw[if_pos (by omega),if_pos (by omega),<- adw,<- aj3]
   ring_nf
 have az9:∀ r r',C r r'=(starRingEnd ℂ) (C r' r):=by
  intro r r'
  simp only[hC,m9,qb,Complex.conj_conj]
  exact ai rfl (fun m _=>gx _ _)
 have a0a:∀ r,r<H->‖C r r‖<=N:=by
  intro r hr
  have:C r r=∑ n∈Icc A B,(fun n=>z n*(starRingEnd ℂ) (z n)) n:=by
   rw[<- yx (fun n=>z n*(starRingEnd ℂ) (z n)) hHA hr
    (fun n hn=>by simp only[xh n hn,zero_mul])]
  rw[this]
  refine (c5 _ _).trans ?_
  have:∀ n∈Icc A B,‖z n*(starRingEnd ℂ) (z n)‖<=1:=by
   intro n hn
   rw[ar] at hn
   simp only[hz]; rw[if_pos hn,bo,d4,w5]; norm_num
  refine (ao this).trans ?_
  rw[a9,cp,di,agh]
 have awx:∀ h,1<=h->h<H->
   ‖∑ n∈Icc A (B-h),ee (φ (n+h)-φ n)‖<=Bd:=by
  intro h hh1 hhH
  set g:ℕ->ℝ:=fun m=>φ (m+h)-φ m with hg
  have bd2:1<=Bd:=by
   have:0<=10*N*κ*ν:=by positivity
   have e:(11:ℝ)/ν^2=11*(1/ν^2):=by ring
   rw[hBd,e]; linarith
  by_cases hlen:A+1<=B-h
  ·have h2:∀ n,A<=n->n+2<=B-h->ν^4<=dd g (n+1)-dd g n:=by
    intro n hn hn2
    rw[hg,amj]
    have:∀ j∈range h,ν^4<=d3 φ (n+j):=fun j hj=>
     (h3 (n+j) (by omega) (by have:=bw.mp hj; omega)).1
    have hs:=ao this
    rw[a9,fa,cp] at hs
    have:(1:ℝ)<=h:=by exact_mod_cast hh1
    nlinarith[fb hν 4]
   have uf:0<ν^2:=by positivity
   have key:=aa1 g hlen (fb hν 4) uf ars h2
   have hD:dd g (B-h-1)-dd g A<=N*(2*κ*ν^3):=by
    have ht:=auo (dd g) (A:=A) (c:=h*(κ*ν^4)) (B-h-1-A) (by
     intro n hn hn2
     rw[hg,amj]
     have:∀ j∈range h,d3 φ (n+j)<=κ*ν^4:=fun j hj=>
      (h3 (n+j) (by omega) (by have:=bw.mp hj; omega)).2
     have hs:=ao this
     rw[a9,fa,cp] at hs
     exact hs)
    rw[show A+(B-h-1-A)=B-h-1 by omega] at ht
    have hj:((B-h-1-A:ℕ):ℝ)<=N:=by
     rw[hN]; exact_mod_cast (by omega)
    have bd3:(h:ℝ)*ν<=2:=by
     have:(h:ℝ)<=H:=by exact_mod_cast hhH.le
     have:=(bl hν).mp (this.trans hH2); linarith
    have hc:0<=(h:ℝ)*(κ*ν^4):=by positivity
    calc dd g (B-h-1)-dd g A<=((B-h-1-A:ℕ):ℝ)*(h*(κ*ν^4)):=ht
     _<=N*(h*(κ*ν^4)):=by gcongr
     _=N*(κ*ν^3)*(h*ν):=by ring
     _<=N*(κ*ν^3)*2:=by gcongr
     _=_:=by ring
   have hw:2*ν^2/ν^4+1+2/ν^2<=5/ν^2:=by
    have e:2*ν^2/ν^4=2/ν^2:=by field_simp
    rw[e]
    have e2:(5:ℝ)/ν^2=2/ν^2+2/ν^2+1/ν^2:=by ring
    rw[e2]; linarith
   have hD0:0<=dd g (B-h-1)-dd g A:=by
    have:=aj4 g h2 (B-h-1-A) A le_rfl (by omega)
    rw[show A+(B-h-1-A)=B-h-1 by omega] at this
    have:(0:ℝ)<=((B-h-1-A:ℕ):ℝ)*ν^4:=by positivity
    linarith
   have hw0:0<=2*ν^2/ν^4+1+2/ν^2:=by positivity
   calc ‖∑ n∈Icc A (B-h),ee (φ (n+h)-φ n)‖
     <= 1+(dd g (B-h-1)-dd g A+2)*(2*ν^2/ν^4+1+2/ν^2):=key
    _<=1+(N*(2*κ*ν^3)+2)*(5/ν^2):=by gcongr
    _=1+10*N*κ*ν+10/ν^2:=by field_simp; ring
    _<=Bd:=by
     rw[hBd]
     have e:(11:ℝ)/ν^2=10/ν^2+1/ν^2:=by ring
     rw[e]; linarith
  ·
   have hc:(Icc A (B-h)).card<=1:=by rw[jv]; omega
   refine (uz _ _).trans ?_
   have:((Icc A (B-h)).card:ℝ)<=1:=by exact_mod_cast hc
   linarith
 have hCb:∀ r,r<H->∀ r',r'<H->‖C r r'‖<=(if r'=r then (N:ℝ) else 0)+Bd:=by
  intro r hr r' hr'
  rcases lt_trichotomy r' r with v7 | heq | hgt
  ·rw[if_neg v7.ne,ate r r' v7 hr,jy]
   exact awx (r-r') (by omega) (by omega)
  ·rw[if_pos heq,heq]; linarith[a0a r hr]
  ·rw[if_neg hgt.ne',az9,d4,ate r' r hgt hr',jy]
   exact awx (r'-r) (by omega) (by omega)
 have a32:∀ r,r<H->∑ r'∈range H,‖C r r'‖<=N+H*Bd:=by
  intro r hr
  refine (ao (fun r' hr'=>hCb r hr r' (bw.mp hr'))).trans ?_
  rw[cu,Finset.sum_ite_eq' (range H) r,if_pos (bw.mpr hr),
   a9,fa,cp]
 have bd4:∑ r∈range H,∑ r'∈range H,‖C r r'‖<=H*(N+H*Bd):=by
  refine (ao (fun r hr=>a32 r (bw.mp hr))).trans ?_
  rw[a9,fa,cp]
 have hW:=arq z hHA xh
 rw[<- hS'] at hW
 have hBH:((B+H-A:ℕ):ℝ)<=2*N:=by
  have:B+H-A<=2*N:=by omega
  exact_mod_cast this
 have u5:(H:ℝ)^2*‖∑ n∈Icc A B,ee (φ n)‖^2<=(2*N)*(H*(N+H*Bd)):=by
  refine hW.trans ?_
  have h0:0<=∑ r∈range H,∑ r'∈range H,‖C r r'‖:=
   cj (fun _ _=>cj (fun _ _=>aw _))
  calc ((B+H-A:ℕ):ℝ)*∑ r∈range H,∑ r'∈range H,‖C r r'‖
    <= (2*N)*∑ r∈range H,∑ r'∈range H,‖C r r'‖:=by gcongr
   _<=_:=by gcongr
 have hHp:(0:ℝ)<H:=by linarith
 have e:(2*(N:ℝ))*(H*(N+H*Bd))=(H:ℝ)^2*(2*N*(N/H+Bd)):=by
  field_simp
 rw[e] at u5
 have hX:=lg u5 (by positivity)
 have hNH:(N:ℝ)/H<=N*ν:=by
  rw[ay hHp]
  have:=(ay hν).mp hH1
  nlinarith
 calc ‖∑ n∈Icc A B,ee (φ n)‖^2<=2*N*(N/H+Bd):=hX
  _<=2*N*(N*ν+Bd):=by gcongr
  _ = 2*(N:ℝ)^2*ν+20*κ*(N:ℝ)^2*ν+22*N/ν^2:=by
      rw[hBd]; field_simp; ring
  _ ≤ _:=by
      have:2*(N:ℝ)^2*ν<=2*κ*(N:ℝ)^2*ν:=by
       have:0<=(N:ℝ)^2*ν:=by positivity
       nlinarith
      linarith
end bt.ZD
namespace bt.ZD
open Complex Finset Filter Topology
open scoped Real
noncomputable def cn (s:ℂ) (n:ℕ):ℂ:=
 ∫ x in (n:ℝ)..(n+1),((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)
lemma ahs {x:ℝ} (hx:0<x) (r:ℂ):(x:ℂ)^(r+1)=x*(x:ℂ)^r:=by
 rw[js _ _ (ofReal_ne_zero.mpr hx.ne'),p6,gx]
lemma zw (s:ℂ) {n:ℕ} (hn:1<=n):
  ContinuousOn (fun x:ℝ=>((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (ko (n:ℝ) (n+1)):=by
 have t6:(0:ℝ)<n:=by exact_mod_cast hn
 intro x hx
 rw[gj (by linarith)] at hx
 have tp:0<x:=by linarith[hx.1]
 apply ie
 apply p4
 ·exact (continuous_ofReal.comp (ps.sub dm)).continuousAt
 ·exact continuousAt_ofReal_cpow_const x _ (Or.inr tp.ne')
lemma aij {s:ℂ} (xc:s≠0) (uu:s≠1) {n:ℕ} (hn:1<=n):
  cn s n=((n+1:ℂ)^(1-s)-(n:ℂ)^(1-s))/(1-s)+
   n*((n+1:ℂ)^(-s)-(n:ℂ)^(-s))/s:=by
 have t6:(0:ℝ)<n:=by exact_mod_cast hn
 have h1s:(1-s)≠0:=cb.mpr (qg uu)
 set F:ℝ->ℂ:=fun y=>(y:ℂ)^(1-s)/(1-s)+n*(y:ℂ)^(-s)/s with hF
 have adu:∀ x∈ko (n:ℝ) (n+1),HasDerivAt F
   (((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) x:=by
  intro x hx
  rw[gj (by linarith)] at hx
  have tp:0<x:=by linarith[hx.1]
  have d1:=(qy tp.ne' h1s).div_const (1-s)
  have d2:=((qy tp.ne' (neg_ne_zero.mpr xc)).const_mul
   (n:ℂ)).div_const s
  refine (d1.add d2).congr_deriv ?_
  have e1:(1-s-1:ℂ)=(-s-1)+1:=by ring
  rw[e1,ahs tp]
  field_simp
  push_cast
  ring
 have hint:=(zw s hn).intervalIntegrable (μ:=MeasureTheory.volume)
 unfold cn
 rw[intervalIntegral.integral_eq_sub_of_hasDerivAt adu hint]
 simp only[hF]
 push_cast
 field_simp
 ring
lemma acf {s:ℂ} (hs:0<=s.re) {n:ℕ} (hn:1<=n):
  ‖cn s n‖<=(n:ℝ)^(-s.re-1):=by
 have t6:(0:ℝ)<n:=by exact_mod_cast hn
 have:=gs (a:=(n:ℝ)) (b:=n+1)
  (C:=(n:ℝ)^(-s.re-1))
  (f:=fun x:ℝ=>((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)) (by
   intro x hx
   rw[Set.uIoc_of_le (by linarith)] at hx
   have tp:0<x:=by linarith[hx.1]
   rw[bo,ba,au,norm_cpow_eq_rpow_re_of_pos tp]
   have h1:|x-n|<=1:=by rw[abs_le]; constructor <;> linarith[hx.1,hx.2]
   have h2:x^(-s-1).re<=(n:ℝ)^(-s.re-1):=by
    have:(-s-1).re=-s.re-1:=by simp
    rw[this]
    exact c1 t6 hx.1.le (by linarith)
   calc |x-n| *x^(-s-1).re<=1*(n:ℝ)^(-s.re-1):=by
         gcongr
    _=_:=iq _)
 unfold cn
 simpa using this
lemma alp {s:ℂ} (hs:0<s.re) {n:ℕ} (hn:1<=n):
  ‖cn s n‖<=((n:ℝ)^(-s.re)-((n:ℝ)+1)^(-s.re))/s.re:=by
 have t6:(0:ℝ)<n:=by exact_mod_cast hn
 have hle:(n:ℝ)<=n+1:=by linarith
 unfold cn
 refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
 have wv:ContinuousOn (fun x:ℝ=>x^(-s.re-1)) (ko (n:ℝ) (n+1)):=by
  intro x hx
  rw[gj hle] at hx
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith[hx.1]))).continuousWithinAt
 have u6:∫ x in (n:ℝ)..(n+1),‖((x-n:ℝ):ℂ)*(x:ℂ)^(-s-1)‖<=
   ∫ x in (n:ℝ)..(n+1),x^(-s.re-1):=by
  apply ff hle
  ·exact ((zw s hn).norm).intervalIntegrable
  ·exact wv.intervalIntegrable
  ·intro x hx
   have tp:0<x:=by linarith[hx.1]
   rw[bo,ba,au,norm_cpow_eq_rpow_re_of_pos tp]
   have h1:|x-n|<=1:=by rw[abs_le]; constructor <;> linarith[hx.1,hx.2]
   have:(-s-1).re=-s.re-1:=by simp
   rw[this]
   calc |x-n| *x^(-s.re-1)<=1*x^(-s.re-1):=by gcongr
    _=_:=iq _
 refine u6.trans (i6 ?_)
 rw[pn (Or.inr ⟨by linarith,by
  rw[gj hle]; intro h; linarith[h.1]⟩)]
 have e:-s.re-1+1=-s.re:=by ring
 rw[e]
 have hs':-s.re≠0:=by linarith
 field_simp
 ring
lemma aiz {s:ℂ} (xc:s≠0) (uu:s≠1) {M:ℕ} (hM:1<=M):
  1/((M:ℂ)+1)^s=
   ((M:ℂ)^(1-s)-((M:ℂ)+1)^(1-s))/(s-1)-s*cn s M:=by
 have hM0:(0:ℝ)<M:=by exact_mod_cast hM
 have hMc:(M:ℂ)≠0:=by exact_mod_cast hM0.ne'
 have w6:(M:ℂ)+1≠0:=by
  have:(0:ℝ)<M+1:=by linarith
  exact_mod_cast this.ne'
 have h1s:(1-s)≠0:=cb.mpr (qg uu)
 have aw1:(s-1)≠0:=cb.mpr uu
 have ha:(M:ℂ)^(1-s)=M*(M:ℂ)^(-s):=by
  rw[show (1-s:ℂ)=-s+1 by ring,js _ _ hMc,p6,gx]
 have hb:((M:ℂ)+1)^(1-s)=((M:ℂ)+1)*((M:ℂ)+1)^(-s):=by
  rw[show (1-s:ℂ)=-s+1 by ring,js _ _ w6,p6,gx]
 have hc:1/((M:ℂ)+1)^s=((M:ℂ)+1)^(-s):=by
  rw[Complex.cpow_neg,jz]
 rw[aij xc uu hM,hc,ha,hb]
 field_simp
 ring
lemma agi {s:ℂ} (xc:s≠0) (uu:s≠1) {N:ℕ} (hN:1<=N) (j:ℕ):
  ∑ k∈range (N+j),1/((k:ℂ)+1)^s=
   ∑ k∈range N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/
    (s-1)-s*∑ k∈range j,cn s (k+N):=by
 induction j with
 | zero=>simp
 | succ j ih=>
  rw[show N+(j+1)=(N+j)+1 by ring,dk,ih,dk,
   aiz xc uu (show 1<=N+j by omega)]
  push_cast
  rw[show j+N=N+j by ring]
  ring
lemma ad0 {s:ℂ} (hs:1<s.re) {N:ℕ} (hN:1<=N):
  riemannZeta s=∑ k∈range N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,cn s (k+N):=by
 have xc:s≠0:=by intro h; rw[h] at hs; simp at hs; linarith
 have uu:s≠1:=by intro h; rw[h] at hs; simp at hs
 have aeh:HasSum (fun k:ℕ=>1/((k:ℂ)+1)^s) (riemannZeta s):=by
  rw[og hs]
  have:Summable (fun k:ℕ=>1/((k:ℂ)+1)^s):=by
   have:=(gn 1).mpr (j7.mpr hs)
   simpa using this
  exact this.hasSum
 have ai8:Summable (fun k:ℕ=>cn s (k+N)):=by
  refine q0 (g:=fun k:ℕ=>((k+N:ℕ):ℝ)^(-s.re-1)) ?_ ?_
  ·exact (gn N).mpr (gr.mpr (by linarith))
  ·intro k; exact acf (by linarith) (by omega)
 have t1:Tendsto (fun j=>∑ k∈range (N+j),1/((k:ℂ)+1)^s) atTop
   (𝓝 (riemannZeta s)):=by
  have:=aeh.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
  refine this.congr (fun j=>?_)
  simp only[mx,add_comm j N]
 have t2:Tendsto (fun j:ℕ=>((N+j:ℕ):ℂ)^(1-s)) atTop (𝓝 0):=by
  rw[o9]
  have h0:Tendsto (fun j:ℕ=>((N+j:ℕ):ℝ)^(-(s.re-1))) atTop (𝓝 0):=by
   have:=(s3 (show 0<s.re-1 by linarith)).comp
    (l6.comp (tendsto_add_atTop_nat N))
   refine this.congr (fun j=>?_)
   simp only[mx]; push_cast; ring_nf
  refine h0.congr (fun j=>?_)
  have tj:(0:ℝ)<((N+j:ℕ):ℝ):=by exact_mod_cast (show 0<N+j by omega)
  rw[show (((N+j:ℕ):ℂ))=(((N+j:ℕ):ℝ):ℂ) by push_cast; rfl,
   norm_cpow_eq_rpow_re_of_pos tj]
  congr 1; simp
 have t3:Tendsto (fun j=>∑ k∈range j,cn s (k+N)) atTop (𝓝 (∑' k,cn s (k+N))):=
  ai8.hasSum.tendsto_sum_nat
 have t4:Tendsto (fun j=>∑ k∈range N,1/((k:ℂ)+1)^s+
   ((N:ℂ)^(1-s)-((N+j:ℕ):ℂ)^(1-s))/(s-1)-
    s*∑ k∈range j,cn s (k+N)) atTop
   (𝓝 (∑ k∈range N,1/((k:ℂ)+1)^s+((N:ℂ)^(1-s)-0)/(s-1)-
    s*∑' k,cn s (k+N))):=by
  refine ((g6.add ((g6.sub t2).div_const _)).sub
   (g6.mul t3))
 have:=ub t1 (t4.congr (fun j=>(agi xc uu hN j).symm))
 rw[this,kg]
def vn:Set ℂ:={s | 1/4<s.re∧1<s.im}
lemma yy:IsOpen vn:=
 (n2 dm f0).inter
  (n2 dm Complex.continuous_im)
lemma aht:Convex ℝ vn:=
 (s4 (1/4)).inter (convex_halfSpace_im_gt 1)
lemma z5 {s:ℂ} (hs:s∈vn):s≠0∧s≠1:=by
 obtain ⟨_,h2⟩:=hs
 constructor <;> (intro h; rw[h] at h2; simp at h2; try linarith)
lemma adb (N k:ℕ) (hN:1<=N):
  DifferentiableOn ℂ (fun s=>cn s (k+N)) vn:=by
 have hn:1<=k+N:=by omega
 have t6:((k+N:ℕ):ℂ)≠0:=by exact_mod_cast (show k+N≠0 by omega)
 have xb:((k+N:ℕ):ℂ)+1≠0:=by
  have:(0:ℝ)<((k+N:ℕ):ℝ)+1:=by positivity
  exact_mod_cast this.ne'
 refine DifferentiableOn.congr (f:=fun s:ℂ=>
   ((((k+N:ℕ):ℂ)+1)^(1-s)-((k+N:ℕ):ℂ)^(1-s))/(1-s)+
   ((k+N:ℕ):ℂ)*((((k+N:ℕ):ℂ)+1)^(-s)-((k+N:ℕ):ℂ)^(-s))/s) ?_ ?_
 ·intro s hs
  obtain ⟨h0,h1⟩:=z5 hs
  have h1s:(1-s)≠0:=cb.mpr (qg h1)
  apply c3
  apply DifferentiableAt.add
  ·apply ld _ _ h1s
   ·exact ((bu.const_sub 1).const_cpow (Or.inl xb)).sub
     ((bu.const_sub 1).const_cpow (Or.inl t6))
   ·exact bu.const_sub 1
  ·apply ld _ bu h0
   exact (((bu.neg).const_cpow (Or.inl xb)).sub
    ((bu.neg).const_cpow (Or.inl t6))).const_mul _
 ·intro s hs
  obtain ⟨h0,h1⟩:=z5 hs
  show cn s (k+N)=_
  rw[aij h0 h1 hn]
theorem ab2 {s:ℂ} (hs:s∈vn) {N:ℕ} (hN:1<=N):
  riemannZeta s=∑ k∈range N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
   s*∑' k,cn s (k+N):=by
 set g:ℂ->ℂ:=fun s=>∑ k∈range N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
     s*∑' k,cn s (k+N) with hg
 have hNc:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 have zt:AnalyticOnNhd ℂ riemannZeta vn:=by
  apply pe _ yy
  intro s hs
  exact (je (z5 hs).2).differentiableWithinAt
 have hgd:DifferentiableOn ℂ g vn:=by
  have a0b:DifferentiableOn ℂ (fun s=>∑' k,cn s (k+N)) vn:=by
   refine differentiableOn_tsum_of_summable_norm
    (u:=fun k:ℕ=>((k+N:ℕ):ℝ)^(-(5/4:ℝ)))
    ((gn N).mpr (gr.mpr (by norm_num)))
    (fun k=>adb N k hN) yy ?_
   intro k s hs
   refine (acf (by linarith[hs.1]) (by omega)).trans ?_
   apply al
   ·exact_mod_cast (show 1<=k+N by omega)
   ·linarith[hs.1]
  intro s hs
  obtain ⟨h0,h1⟩:=z5 hs
  have aw1:s-1≠0:=cb.mpr h1
  apply qr
  ·apply DifferentiableWithinAt.add
   ·apply c3
    apply mj
    intro k _
    have hk:((k:ℂ)+1)≠0:=by
     have:(0:ℝ)<(k:ℝ)+1:=by positivity
     exact_mod_cast this.ne'
    apply ld (nm _) _
    ·exact mm h0 |>.mpr hk |> fun h=>by
      simpa using (mm h0).mpr hk
    ·exact bu.const_cpow (Or.inl hk)
   ·apply c3
    exact ((bu.const_sub 1).const_cpow (Or.inl hNc)).div
     (bu.sub_const 1) aw1
  ·exact differentiableWithinAt_id.mul (a0b s hs)
 have hgA:AnalyticOnNhd ℂ g vn:=hgd.analyticOnNhd yy
 have hz0:(2+2*I:ℂ)∈vn:=by
  constructor <;> norm_num
 have hev:riemannZeta =ᶠ[𝓝 (2+2*I)] g:=by
  have an4:IsOpen {s:ℂ | 1<s.re}:=n2 dm f0
  filter_upwards[an4.mem_nhds (show (1:ℝ)<(2+2*I:ℂ).re by norm_num)]
   with s hs
  exact ad0 hs hN
 exact zt.eqOn_of_preconnected_of_eventuallyEq hgA aht.isPreconnected hz0 hev hs
theorem ad1 {s:ℂ} (hs:0<s.re) {N:ℕ} (hN:1<=N):
  ‖s*∑' k,cn s (k+N)‖<=‖s‖*((N:ℝ)^(-s.re)/s.re):=by
 have hsum:Summable (fun k:ℕ=>‖cn s (k+N)‖):=by
  refine d9 (fun _=>aw _) (fun k=>acf hs.le (by omega))
   ((gn N).mpr (gr.mpr (by linarith)))
 rw[bo]
 gcongr
 refine (gw hsum).trans ?_
 refine hsum.tsum_le_of_sum_range_le (fun j=>?_)
 have hb:∀ k∈range j,‖cn s (k+N)‖<=
   (((k+N:ℕ):ℝ)^(-s.re)-(((k+1+N:ℕ):ℝ))^(-s.re))/s.re:=by
  intro k _
  refine (alp hs (by omega)).trans (i6 ?_)
  push_cast; ring_nf
 refine (ao hb).trans ?_
 rw[<- ew]
 have:=r0 (fun k=>(((k+N:ℕ):ℝ))^(-s.re)) j
 rw[this]
 simp only[jy]
 have:0<=(((j+N:ℕ):ℝ))^(-s.re):=by positivity
 gcongr
 linarith
end bt.ZD
namespace bt.ZD
open Complex Finset Filter Topology
open scoped Real
lemma aw2 {x:ℝ} (hx:0<x):
  1/(x+1)<=aa (x+1)-aa x∧aa (x+1)-aa x<=1/x:=by
 have x2:0<x+1:=by linarith
 rw[<- ik x2.ne' hx.ne']
 have hr:0<(x+1)/x:=by positivity
 constructor
 ·have:=b5 hr
  have e:1-((x+1)/x)⁻¹=1/(x+1):=by field_simp; ring
  linarith
 ·have:=bz hr
  have e:(x+1)/x-1=1/x:=by field_simp; ring
  linarith
lemma aw3 {x:ℝ} (hx:0<x):
  1/(x+1)^2<=-(aa (x+2)-2*aa (x+1)+aa x):=by
 have x2:0<x+1:=by linarith
 have hx2:0<x+2:=by linarith
 have e:-(aa (x+2)-2*aa (x+1)+aa x)=
   aa ((x+1)^2/(x*(x+2))):=by
  rw[ik (by positivity) (by positivity),ca hx.ne' hx2.ne',cq]
  push_cast; ring
 rw[e]
 have hr:0<(x+1)^2/(x*(x+2)):=by positivity
 have:=b5 hr
 have e2:1-((x+1)^2/(x*(x+2)))⁻¹=1/(x+1)^2:=by field_simp; ring
 linarith
lemma aw4 {x:ℝ} (hx:0<x):
  2/(x+3)^3<=aa (x+3)-3*aa (x+2)+3*aa (x+1)-aa x∧
  aa (x+3)-3*aa (x+2)+3*aa (x+1)-aa x<=2/x^3:=by
 have x2:0<x+1:=by linarith
 have hx2:0<x+2:=by linarith
 have hx3:0<x+3:=by linarith
 set r:=(x+1)^3*(x+3)/(x*(x+2)^3) with aj8
 have hr:0<r:=by positivity
 have e:aa (x+3)-3*aa (x+2)+3*aa (x+1)-aa x=
   aa r:=by
  rw[aj8,ik (by positivity) (by positivity),ca (by positivity)
   hx3.ne',ca hx.ne' (by positivity),cq,cq]
  push_cast; ring
 rw[e]
 have hr1:r-1=(2*x+3)/(x*(x+2)^3):=by rw[aj8]; field_simp; ring
 have hr2:1-r⁻¹=(2*x+3)/((x+1)^3*(x+3)):=by rw[aj8]; field_simp; ring
 constructor
 ·have:=b5 hr
  have:2/(x+3)^3<=(2*x+3)/((x+1)^3*(x+3)):=by
   rw[ax (by positivity) (by positivity)]
   nlinarith[c4 x,ji hx hx,ji (ji hx hx) hx]
  linarith
 ·have:=bz hr
  have:(2*x+3)/(x*(x+2)^3)<=2/x^3:=by
   rw[ax (by positivity) (by positivity)]
   nlinarith[c4 x,ji hx hx,ji (ji hx hx) hx]
  linarith
noncomputable def psi (c:ℝ) (n:ℕ):ℝ:=c*aa n
lemma aw6 {c:ℝ} (hc:0<=c) {n:ℕ} (hn:1<=n):
  2*c/((n:ℝ)+3)^3<=d3 (psi c) n∧d3 (psi c) n<=2*c/(n:ℝ)^3:=by
 have hx:(0:ℝ)<n:=by exact_mod_cast hn
 obtain ⟨h1,h2⟩:=aw4 hx
 have e:d3 (psi c) n=c*(aa ((n:ℝ)+3)-3*aa ((n:ℝ)+2)+
   3*aa ((n:ℝ)+1)-aa n):=by
  simp only[d3,d2,dd,psi]; push_cast; ring_nf
 rw[e]
 constructor
 ·have:=ab h1 hc
  calc 2*c/((n:ℝ)+3)^3=c*(2/((n:ℝ)+3)^3):=by ring
   _<=_:=this
 ·have:=ab h2 hc
  calc _<=c*(2/(n:ℝ)^3):=this
   _=_:=by ring
lemma ap2 {c:ℝ} (hc:0<=c) {n:ℕ} (hn:1<=n):
  c/((n:ℝ)+1)^2<=dd (fun m=>-psi c m) (n+1)-dd (fun m=>-psi c m) n:=by
 have hx:(0:ℝ)<n:=by exact_mod_cast hn
 have h:=aw3 hx
 have e:dd (fun m=>-psi c m) (n+1)-dd (fun m=>-psi c m) n=
   c*(-(aa ((n:ℝ)+2)-2*aa ((n:ℝ)+1)+aa n)):=by
  simp only[dd,psi]; push_cast; ring_nf
 rw[e]
 have:=ab h hc
 calc c/((n:ℝ)+1)^2=c*(1/((n:ℝ)+1)^2):=by ring
  _<=_:=this
lemma aj9 {c:ℝ} (hc:0<=c) {n:ℕ} (hn:1<=n):
  c/((n:ℝ)+1)<=dd (psi c) n∧dd (psi c) n<=c/n:=by
 have hx:(0:ℝ)<n:=by exact_mod_cast hn
 obtain ⟨h1,h2⟩:=aw2 hx
 have e:dd (psi c) n=c*(aa ((n:ℝ)+1)-aa n):=by
  simp only[dd,psi]; push_cast; ring
 rw[e]
 constructor
 ·have:=ab h1 hc
  calc c/((n:ℝ)+1)=c*(1/((n:ℝ)+1)):=by ring
   _<=_:=this
 ·have:=ab h2 hc
  calc _<=c*(1/(n:ℝ)):=this
   _=_:=by ring
lemma alq {c:ℝ} (hc:0<=c) {n:ℕ} (hn:1<=n):
  dd (psi c) (n+1)<=dd (psi c) n:=by
 have hx:(0:ℝ)<n:=by exact_mod_cast hn
 have e:∀ m:ℕ,1<=m->dd (psi c) m=c*aa (((m:ℝ)+1)/m):=by
  intro m hm
  have hm0:(0:ℝ)< m:=by exact_mod_cast hm
  simp only[dd,psi]; push_cast
  rw[ik (by positivity) hm0.ne']; ring
 rw[e n hn,e (n+1) (by omega)]
 apply ab _ hc
 apply a5 (by positivity)
 push_cast
 rw[ax (by positivity) hx]
 nlinarith
lemma aak {τ:ℝ} (u0:4<=τ):
  0<τ^5/(2*π)∧τ^5/(2*π)<=τ^5∧τ^5/8<=τ^5/(2*π)∧
   (16:ℝ)<=τ^2∧(1024:ℝ)<=τ^5:=by
 have hpi:3<π:=jq
 have a33:π<4:=j3
 have vh:0<τ:=by linarith
 have h5:(1024:ℝ)<=τ^5:=by
  have:=aj (by norm_num) u0 5; norm_num at this; linarith
 refine ⟨by positivity, ?_, ?_,by nlinarith,h5⟩
 ·rw[ay (by positivity)]; nlinarith[fb vh 5]
 ·rw[ax (by norm_num) (by positivity)]; nlinarith[fb vh 5]
lemma a34 {τ c:ℝ} {P m:ℕ} (hPm:m<2*P) (u0:0<τ) (h1:(P:ℝ)<=τ^2):
  ‖∑ n∈Icc P m,ee (psi c n)‖^2<=2000*P*τ^2:=by
 have aa0:((Icc P m).card:ℝ)<=P:=by
  rw[jv]; exact_mod_cast (show m+1-P<=P by omega)
 have aa2:=(uz (Icc P m) (psi c)).trans aa0
 have hP0:(0:ℝ)<=P:=by positivity
 have a1:‖∑ n∈Icc P m,ee (psi c n)‖^2<=(P:ℝ)*(P:ℝ):=by
  rw[sq]; exact a8 aa2 aa2 (aw _) hP0
 have a2:(P:ℝ)*(P:ℝ)<=(P:ℝ)*τ^2:=ab h1 hP0
 have a3:(P:ℝ)*τ^2<=2000*P*τ^2:=by
  have:0<=(P:ℝ)*τ^2:=by positivity
  linarith
 linarith
lemma a0c {τ c:ℝ} (u0:4<=τ) (hc:c=τ^5/(2*π)) {P m:ℕ} (hP:1<=P)
  (hPm:P<=m) (hm:m<2*P) (h1:τ^2<P) (h2:(P:ℝ)<=τ^3):
  ‖∑ n∈Icc P m,ee (psi c n)‖^2<=2000*P*τ^2:=by
 obtain ⟨t9,acg,-,-,bcm⟩:=aak u0
 rw[<- hc] at t9 acg
 have vh:0<τ:=by linarith
 have hP0:(1:ℝ)<=P:=by exact_mod_cast hP
 have wa:(0:ℝ)<P:=by linarith
 set ν:ℝ:=(c/(4*(P:ℝ)^3))^((4:ℕ)⁻¹:ℝ) with a6v
 have hq:0<c/(4*(P:ℝ)^3):=by positivity
 have aw7:0<ν:=dc hq _
 have akb:ν^4=c/(4*(P:ℝ)^3):=g2 hq.le (by norm_num)
 have hP3:τ^6<=(P:ℝ)^3:=by
  have:=aj (by positivity) h1.le 3
  calc τ^6=(τ^2)^3:=by ring
   _<=_:=this
 have bcn:τ^5<=τ^6:=fy (by linarith) (by norm_num)
 have a8w:ν^4<=1/4:=by
  rw[akb,ax (by positivity) (by norm_num)]; linarith
 have ars:ν^2<=1/2:=by
  have e:ν^4=(ν^2)^2:=by ring
  nlinarith[c4 (ν^2)]
 have bd5:64<=c:=by
  have a33:π<4:=j3
  rw[hc,bl (by positivity)]; nlinarith
 have hA:2/ν<=P:=by
  have h16:(2/ν)^4<=(P:ℝ)^4:=by
   rw[l8,akb,ay (by positivity)]
   have e:(P:ℝ)^4*(c/(4*(P:ℝ)^3))=P*c/4:=by field_simp
   rw[e]
   have:(64:ℝ)<=P*c:=by nlinarith
   linarith
  exact (d8 (by positivity) wa.le (by norm_num)).mp h16
 have h3:∀ n,P<=n->n+3<=m->ν^4<=d3 (psi c) n∧d3 (psi c) n<=8*ν^4:=by
  intro n hn hn3
  obtain ⟨a,b⟩:=aw6 t9.le (show 1<=n by omega)
  have t6:(P:ℝ)<=n:=by exact_mod_cast hn
  have bco:(0:ℝ)<n:=by linarith
  have hn2:(n:ℝ)+3<=2*P:=by
   have:n+3<=2*P:=by omega
   exact_mod_cast this
  rw[akb]
  constructor
  ·refine br ?_ a
   rw[ax (by positivity) (by positivity)]
   have h:=aj (by positivity) hn2 3
   have h':=ab h t9.le
   have e:c*(2*(P:ℝ))^3=2*c*(4*(P:ℝ)^3):=by ring
   linarith
  ·refine b.trans ?_
   have:=aj (by positivity) t6 3
   rw[ay (by positivity)]
   have e:8*(c/(4*(P:ℝ)^3))*(n:ℝ)^3=2*c*((n:ℝ)^3/(P:ℝ)^3):=by
    field_simp; ring
   rw[e]
   have:1<=(n:ℝ)^3/(P:ℝ)^3:=by rw[bl (by positivity)]; linarith
   nlinarith
 have key:=agg (psi c) hPm aw7 ars (by norm_num) hA h3
 have hN:((m-P+1:ℕ):ℝ)<=P:=by exact_mod_cast (show m-P+1<=P by omega)
 have hN0:(0:ℝ)<=((m-P+1:ℕ):ℝ):=by positivity
 have a35:(P:ℝ)*ν<=τ^2:=by
  have h4:((P:ℝ)*ν)^4<=(τ^2)^4:=by
   rw[i5,akb]
   have e:(P:ℝ)^4*(c/(4*(P:ℝ)^3))=P*c/4:=by field_simp
   rw[e,ay (by norm_num)]
   have:(P:ℝ)*c<=τ^3*τ^5:=a8 h2 acg t9.le (by positivity)
   have e2:(τ^2)^4=τ^3*τ^5:=by ring
   have:0<=τ^3*τ^5:=by positivity
   linarith
  exact (d8 (by positivity) (by positivity) (by norm_num)).mp h4
 have aw9:1/ν^2<=6*τ^2:=by
  have h4:(1/ν^2)^2<=(6*τ^2)^2:=by
   have e:(1/ν^2)^2=4*(P:ℝ)^3/c:=by
    rw[l8,sf,<- ox,akb]; field_simp
   rw[e,ay t9]
   have hP9:(P:ℝ)^3<=τ^9:=by
    have:=aj (by positivity) h2 3
    calc (P:ℝ)^3<=(τ^3)^3:=this
     _=τ^9:=by ring
   have a36:τ^5/8<=c:=(aak u0).2.2.1.trans (i6 hc.symm)
   have h:=ab a36 (by positivity:(0:ℝ)<=36*τ^4)
   have e2:(6*τ^2)^2=36*τ^4:=by ring
   have e3:36*τ^4*(τ^5/8)=9/2*τ^9:=by ring
   rw[e2]
   linarith
  exact (d8 (by positivity) (by positivity) (by norm_num)).mp h4
 have hi:0<=1/ν^2:=by positivity
 have e1:22*((m-P+1:ℕ):ℝ)/ν^2=22*((m-P+1:ℕ):ℝ)*(1/ν^2):=by
  ring
 have b1:22*8*((m-P+1:ℕ):ℝ)^2*ν<=176*P*τ^2:=by
  have hNN:((m-P+1:ℕ):ℝ)^2<=(P:ℝ)*P:=by
   rw[sq]; exact a8 hN hN hN0 (by positivity)
  have h1':((m-P+1:ℕ):ℝ)^2*ν<=(P:ℝ)*P*ν:=
   ag hNN aw7.le
  have h2':(P:ℝ)*P*ν<=P*τ^2:=by
   rw[gv]; exact ab a35 (by positivity)
  have e:22*8*((m-P+1:ℕ):ℝ)^2*ν=176*(((m-P+1:ℕ):ℝ)^2*ν):=by
   ring
  rw[e]; linarith
 have b2:22*((m-P+1:ℕ):ℝ)*(1/ν^2)<=132*P*τ^2:=by
  have:((m-P+1:ℕ):ℝ)*(1/ν^2)<=P*(6*τ^2):=
   a8 hN aw9 hi (by positivity)
  have e:22*((m-P+1:ℕ):ℝ)*(1/ν^2)=22*(((m-P+1:ℕ):ℝ)*(1/ν^2)):=by
   ring
  rw[e]; linarith
 have hP2:0<=(P:ℝ)*τ^2:=by positivity
 linarith
lemma axa {τ c:ℝ} (u0:4<=τ) (hc:c=τ^5/(2*π)) {P m:ℕ} (hP:1<=P)
  (a37:P+1<=m) (hm:m<2*P) (h2:τ^3<P) (h3:(P:ℝ)<=τ^5):
  ‖∑ n∈Icc P m,ee (psi c n)‖^2<=2000*P*τ^2:=by
 obtain ⟨t9,acg,ajb,a0d,-⟩:=aak u0
 rw[<- hc] at t9 acg ajb
 have vh:0<τ:=by linarith
 have hP0:(1:ℝ)<=P:=by exact_mod_cast hP
 have wa:(0:ℝ)<P:=by linarith
 set lam:ℝ:=c/(4*(P:ℝ)^2) with vu
 have ajc:0<lam:=by positivity
 have h2':∀ n,P<=n->n+2<=m->lam<=dd (fun k=>-psi c k) (n+1)-
   dd (fun k=>-psi c k) n:=by
  intro n hn hn2
  refine br ?_ (ap2 t9.le (show 1<=n by omega))
  have xb:(n:ℝ)+1<=2*P:=by
   have:n+1<=2*P:=by omega
   exact_mod_cast this
  rw[vu,ax (by positivity) (by positivity)]
  have:=aj (by positivity) xb 2
  nlinarith
 have key:=afg (fun k=>-psi c k) a37 ajc h2'
 have hD:dd (fun k=>-psi c k) (m-1)-dd (fun k=>-psi c k) P<=c/P:=by
  have a1:=(aj9 t9.le (show 1<=m-1 by omega)).1
  have a2:=(aj9 t9.le hP).2
  have e1:dd (fun k=>-psi c k) (m-1)=-dd (psi c) (m-1):=by simp only[dd]; ring
  have e2:dd (fun k=>-psi c k) P=-dd (psi c) P:=by simp only[dd]; ring
  rw[e1,e2]
  have:0<=c/(((m-1:ℕ):ℝ)+1):=by positivity
  linarith
 have hS1:‖∑ n∈Icc P m,ee (psi c n)‖<=(c/P+2)*(6+4/ak lam):=by
  have e:∑ n∈Icc P m,ee (psi c n)=(starRingEnd ℂ) (∑ n∈Icc P m,ee (-psi c n)):=by
   rw[m9]
   exact ai rfl (fun n _=>by rw[adw,Complex.conj_conj])
  rw[e,d4]
  refine key.trans ?_
  have:0<=6+4/ak lam:=by positivity
  exact ag (by linarith) this
 have hX:(c/P+2)^2<=2*(c/P)^2+8:=by nlinarith[c4 (c/P-2)]
 have zr:(4/ak lam)^2=16/lam:=by
  rw[l8,ly ajc.le]; norm_num
 have hY:(6+4/ak lam)^2<=72+2*(16/lam):=by
  nlinarith[c4 (6-4/ak lam)]
 have aup:16/lam=64*(P:ℝ)^2/c:=by rw[vu]; field_simp; ring
 have t1:(c/P)^2<=P*τ^2:=by
  rw[l8,ay (by positivity)]
  have hP3:τ^9<=(P:ℝ)^3:=by
   have:=aj (by positivity) h2.le 3
   calc τ^9=(τ^3)^3:=by ring
    _<=_:=this
  have:c^2<=τ^10:=by
   have:=aj t9.le acg 2
   calc c^2<=(τ^5)^2:=this
    _=τ^10:=by ring
  have e:(P:ℝ)*τ^2*(P:ℝ)^2=(P:ℝ)^3*τ^2:=by ring
  rw[e]
  nlinarith[fb vh 9,fb vh 2,fb vh 10]
 have t2:c<=P*τ^2:=by
  have:τ^3*τ^2<=P*τ^2:=by gcongr
  nlinarith[fb vh 5]
 have t4:(P:ℝ)^2/c<=P*τ^2:=by
  rw[ay t9]
  have:(P:ℝ)<=τ^2*c:=by
   have:τ^5<=τ^2*(τ^5/8):=by nlinarith[fb vh 5]
   nlinarith
  nlinarith
 have hS2:‖∑ n∈Icc P m,ee (psi c n)‖^2<=
   (2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c)):=by
  have tj:0<=‖∑ n∈Icc P m,ee (psi c n)‖:=aw _
  calc ‖∑ n∈Icc P m,ee (psi c n)‖^2<=((c/P+2)*(6+4/ak lam))^2:=
        aj tj hS1 2
   _=(c/P+2)^2*(6+4/ak lam)^2:=by ring
   _ ≤ (2*(c/P)^2+8)*(72+2*(16/lam)):=
       a8 hX hY (by positivity) (by positivity)
   _=_:=by rw[aup]
 have e:(2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c))=
   144*(c/P)^2+256*c+576+1024*((P:ℝ)^2/c):=by
  field_simp; ring
 rw[e] at hS2
 have t3:(1:ℝ)<=P*τ^2:=by nlinarith
 linarith
lemma a0e {τ c:ℝ} (u0:4<=τ) (hc:c=τ^5/(2*π)) {P m:ℕ} (hP:1<=P)
  (hPm:P<=m) (hm:m<2*P) (h3:τ^5<P) (axb:(P:ℝ)<=2*τ^10):
  ‖∑ n∈Icc P m,ee (psi c n)‖^2<=2000*P*τ^2:=by
 obtain ⟨t9,acg,ajb,a0d,-⟩:=aak u0
 rw[<- hc] at t9 acg ajb
 have hpi:3<π:=jq
 have vh:0<τ:=by linarith
 have hP0:(1:ℝ)<=P:=by exact_mod_cast hP
 have wa:(0:ℝ)<P:=by linarith
 set δ:ℝ:=c/(2*P) with uf
 have ahu:0<δ:=by positivity
 have zn:δ<=1/2:=by
  rw[uf,ax (by positivity) (by norm_num)]; nlinarith
 have h15:(3/2)*c<=P:=by
  have:(3/2)*c<=τ^5:=by
   rw[hc]
   have e:(3/2:ℝ)*(τ^5/(2*π))=τ^5*(3/(4*π)):=by ring
   rw[e]
   have:3/(4*π)<=1:=by rw[dw (by positivity)]; linarith
   nlinarith[fb vh 5]
  linarith
 have hd:∀ n,P<=n->n< m->((0:ℤ):ℝ)+δ<=psi c (n+1)-psi c n∧
   psi c (n+1)-psi c n<=((0:ℤ):ℝ)+1-δ:=by
  intro n hn hnm
  obtain ⟨a,b⟩:=aj9 t9.le (show 1<=n by omega)
  simp only[dd] at a b
  have t6:(P:ℝ)<=n:=by exact_mod_cast hn
  have xb:(n:ℝ)+1<=2*P:=by
   have:n+1<=2*P:=by omega
   exact_mod_cast this
  simp only[Int.cast_zero,jy]
  constructor
  ·refine br ?_ a
   rw[uf,ax (by positivity) (by positivity)]; nlinarith
  ·refine b.trans ?_
   have h4:c/n<=c/P:=bb t9.le wa t6
   have h5:c/P+δ<=1:=by
    rw[uf]
    have e:c/P+c/(2*P)=(3/2)*c/P:=by field_simp; ring
    rw[e,dw wa]; exact h15
   linarith
 have key:=ady (psi c) hPm ahu zn 0 hd (by
  intro n hn xb
  have:=alq t9.le (show 1<=n by omega)
  simpa [dd] using this)
 have hS1:‖∑ n∈Icc P m,ee (psi c n)‖<=4*P/c:=by
  refine key.trans (i6 ?_)
  rw[uf]; field_simp; ring
 have hc2:τ^10/64<=c^2:=by
  have:=aj (by positivity) ajb 2
  calc τ^10/64=(τ^5/8)^2:=by ring
   _<=_:=this
 have tj:0<=‖∑ n∈Icc P m,ee (psi c n)‖:=aw _
 calc ‖∑ n∈Icc P m,ee (psi c n)‖^2<=(4*P/c)^2:=aj tj hS1 2
  _=16*P*P/c^2:=by ring
  _ ≤ _:=by
      rw[ay (by positivity)]
      have:16*(P:ℝ)<=2000*c^2*τ^2:=by
       nlinarith[fb vh 10,fb vh 12]
      nlinarith
theorem abj {τ:ℝ} (u0:4<=τ) {P m:ℕ} (hP:1<=P) (hPm:P<=m) (hm:m<2*P)
  (axb:(P:ℝ)<=2*τ^10):
  ‖∑ n∈Icc P m,ee (psi (τ^5/(2*π)) n)‖^2<=2000*P*τ^2:=by
 have vh:0<τ:=by linarith
 by_cases hmP:m=P
 ·have h1:‖∑ n∈Icc P m,ee (psi (τ^5/(2*π)) n)‖=1:=by
   rw[hmP,Finset.Icc_self,nw,w5]
  rw[h1]
  have hP0:(1:ℝ)<=P:=by exact_mod_cast hP
  have:(16:ℝ)<=τ^2:=(aak u0).2.2.2.1
  nlinarith
 rcases ig (P:ℝ) (τ^2) with h1 | h1
 ·exact a34 hm vh h1
 rcases ig (P:ℝ) (τ^3) with h2 | h2
 ·exact a0c u0 rfl hP hPm hm h1 h2
 rcases ig (P:ℝ) (τ^5) with h3 | h3
 ·exact axa u0 rfl hP (by omega) hm h2 h3
 ·exact a0e u0 rfl hP hPm hm h3 axb
lemma ai0 (a:ℕ->ℝ) (w:ℕ->ℂ) (P:ℕ) (J:ℕ):
  ∑ j∈range (J+1),(a (P+j):ℂ)*w (P+j)=
   (a (P+J):ℂ)*∑ i∈range (J+1),w (P+i)+
    ∑ j∈range J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈range (j+1),w (P+i):=by
 induction J with
 | zero=>simp
 | succ J ih=>
  rw[dk,ih,dk (fun j=>((a (P+j)-a (P+j+1):ℝ):ℂ)*_),
   dk (fun i=>w (P+i)) (J+1)]
  rw[show P+(J+1)=P+J+1 by ring]
  push_cast
  ring
theorem agj (a:ℕ->ℝ) (w:ℕ->ℂ) {P Q:ℕ} (hPQ:P<=Q)
  (ha0:∀ n,P<=n->n<=Q->0<=a n) (ha:∀ n,P<=n->n<Q->a (n+1)<=a n)
  {K:ℝ} (hW:∀ m,P<=m->m<=Q->‖∑ n∈Icc P m,w n‖<=K):
  ‖∑ n∈Icc P Q,(a n:ℂ)*w n‖<=a P*K:=by
 obtain ⟨J,rfl⟩:∃ J,Q=P+J:=⟨Q-P,by omega⟩
 have axc:∀ (f:ℕ->ℂ) (j:ℕ),∑ n∈Icc P (P+j),f n=∑ i∈range (j+1),f (P+i):=by
  intro f j
  rw[<- cy,dq]
  rw[show P+j+1-P=j+1 by omega]
 have hK:0<=K:=(aw _).trans (hW P le_rfl (by omega))
 rw[axc,ai0]
 refine (ds _ _).trans ?_
 have hW':∀ j,j<=J->‖∑ i∈range (j+1),w (P+i)‖<=K:=by
  intro j hj
  have:=hW (P+j) (by omega) (by omega)
  rwa[axc] at this
 have h1:‖(a (P+J):ℂ)*∑ i∈range (J+1),w (P+i)‖<=a (P+J)*K:=by
  rw[bo,ba,au,bh (ha0 _ (by omega) le_rfl)]
  exact ab (hW' J le_rfl) (ha0 _ (by omega) le_rfl)
 have h2:‖∑ j∈range J,((a (P+j)-a (P+j+1):ℝ):ℂ)*∑ i∈range (j+1),w (P+i)‖
   <= ∑ j∈range J,(a (P+j)-a (P+j+1))*K:=by
  refine (c5 _ _).trans (ao (fun j hj=>?_))
  have hj:=bw.mp hj
  have hd:0<=a (P+j)-a (P+j+1):=by
   have:=ha (P+j) (by omega) (by omega); linarith
  rw[bo,ba,au,bh hd]
  exact ab (hW' j hj.le) hd
 have h3:∑ j∈range J,(a (P+j)-a (P+j+1))*K=(a P-a (P+J))*K:=by
  rw[<- g3]
  have:=r0 (fun j=>a (P+j)) J
  simp only[ij] at this
  rw [show ∑ j∈range J,(a (P+j)-a (P+j+1))=
      ∑ j∈range J,(a (P+j)-a (P+(j+1))) by rfl,this]
 rw[h3] at h2
 have:a (P+J)*K+(a P-a (P+J))*K=a P*K:=by ring
 linarith
lemma z6 (N j:ℕ):
  ∀ n∈(Icc 1 N).filter (fun n=>ed 2 n=j),2^j<=n∧n<2^(j+1):=by
 intro n hn
 simp only[ah,ar] at hn
 obtain ⟨⟨h1,_⟩,h2⟩:=hn
 constructor
 ·rw[<- h2]; exact n6 2 (by omega)
 ·rw[<- h2]; exact Nat.lt_pow_succ_log_self (by norm_num) n
end bt.ZD
namespace bt.ZD
open Complex MeasureTheory Set Metric
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset MeasureTheory
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
noncomputable def MX (X:ℕ) (s:ℂ):ℂ:=∑ d∈Icc 1 X,((μ d:ℤ):ℂ)/(d:ℂ)^s
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory MeromorphicOn
open scoped Real
noncomputable def fz (X:ℕ) (s:ℂ):ℂ:=riemannZeta s*MX X s-1
noncomputable def hz (X:ℕ) (s:ℂ):ℂ:=1-fz X s^2
end bt.ZD
namespace bt.qf
open Complex Set Filter Topology MeasureTheory intervalIntegral Asymptotics
open scoped Real Interval
open scoped ArithmeticFunction.Moebius
open Metric
lemma ux {a:ℝ} (ha:0<a) (N:ℕ):
  ∑ n∈bk N,(n:ℝ)^(-(1+a))<=1+1/a:=by
 have u5:∀ M:ℕ,∑ n∈bk (M+2),(n:ℝ)^(-(1+a))<=1+1/a:=by
  intro M
  rw[fq,fq]
  have hint:∑ i∈bk M,((i+1+1:ℕ):ℝ)^(-(1+a))<=
    ∫ u in (1:ℝ)..1+M,u^(-(1+a)):=by
   have:=lx (x₀:=1) (a:=M) (f:=fun u:ℝ=>u^(-(1+a)))
    (by
     intro u hu v _ huv
     exact c1 (by linarith[hu.1]) huv (by linarith))
   refine br (i6 ?_) this
   apply ai rfl
   intro i _
   push_cast; ring_nf
  have hM:(0:ℝ)<=M:=av M
  have hI:∫ u in (1:ℝ)..1+M,u^(-(1+a))=((1+M)^(-a)-1)/(-a):=by
   rw[pn (Or.inr ⟨by linarith,by
    rw[uIcc_of_le (by linarith)]; norm_num⟩)]
   rw[show -(1+a)+1=-a by ring,oi]
  have tj:0<=(1+(M:ℝ))^(-a):=by positivity
  have hI':((1+M)^(-a)-1)/(-a)<=1/a:=by
   rw[ss,<- p9]
   apply a4 (by linarith) ha.le
  have h0:((0:ℕ):ℝ)^(-(1+a))=0:=by
   rw[mw]; exact qu (by linarith)
  have h1:((0+1:ℕ):ℝ)^(-(1+a))=1:=by simp
  rw[h0,h1]
  linarith
 calc ∑ n∈bk N,(n:ℝ)^(-(1+a))
   <= ∑ n∈bk (N+2),(n:ℝ)^(-(1+a)):=
       aq (jn.mpr (by omega))
        (fun _ _ _=>by positivity)
  _<=1+1/a:=u5 N
export bt.abg (tb)
end bt.qf
namespace bt.ZD
open Complex Finset Metric MeasureTheory
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
end bt.ZD
namespace bt.ZD
open Complex Finset Metric MeasureTheory Filter Topology
open scoped Real
end bt.ZD
end
section
namespace bt.ar8
open Complex Finset bt.ZD
open scoped Real
def ES (A D:ℕ):Prop:=
 ∃ c:ℝ,0<c∧∃ K:ℝ,∃ w2:ℕ,∃ vd:ℝ,∀ t:ℝ,vd<=t->
  ∀ N N':ℕ,w2<=N->(N:ℝ)<t->N'<=2*N->
   ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*I))‖<=
    af (K/(aa N/aa t)^D)*
     (N:ℝ)^(1-c*(aa N/aa t)^A)
lemma ae6 {n:ℕ} (hn:1<=n) (t:ℝ):
  (n:ℂ)^(-((t:ℂ)*I))=ee (-psi (t/(2*π)) n):=by
 have t6:(0:ℝ)<n:=by exact_mod_cast hn
 have hnc:(n:ℂ)≠0:=by exact_mod_cast t6.ne'
 rw[gq hnc,show (n:ℂ)=((n:ℝ):ℂ) by push_cast; rfl,
  <- j8 t6.le]
 unfold ee psi
 congr 1
 push_cast
 field_simp
lemma ag3 {n:ℕ} (hn:1<=n) (σ t:ℝ):
  1/(n:ℂ)^((σ:ℂ)+t *I)=
   (((n:ℝ)^(-σ):ℝ):ℂ)*ee (-psi (t/(2*π)) n):=by
 have t6:(0:ℝ)<n:=by exact_mod_cast hn
 have hnc:(n:ℂ)≠0:=by exact_mod_cast t6.ne'
 rw[<- ae6 hn,jz,<- Complex.cpow_neg,neg_add,js _ _ hnc,
  lq t6.le]
 push_cast
 rfl
lemma ai5 (f:ℕ->ℂ) (N:ℕ) {uh:ℝ} (aa9:0<=uh)
  (h:∀ p q:ℕ,1<=p->p<=q->q<2*p->q<=N->‖∑ n∈Icc p q,f n‖<=uh):
  ‖∑ n∈Icc 1 N,f n‖<=uh*(ed 2 N+1):=by
 rw[<- cx (g:=fun n=>ed 2 n) (t:=range (ed 2 N+1))
  (by
   intro n hn
   simp only[ar] at hn
   exact bw.mpr (o3 (ja hn.2)))]
 refine (c5 _ _).trans ?_
 have yu:∀ j,‖∑ n∈(Icc 1 N).filter (fun n=>ed 2 n=j),f n‖<=uh:=by
  intro j
  set G:=(Icc 1 N).filter (fun n=>ed 2 n=j) with hG
  rcases G.eq_empty_or_nonempty with he | te
  ·rw[he,k8,jw]; exact aa9
  have y7:∀ a∈G,∀ b∈G,∀ m,a<=m->m<=b->m∈G:=by
   intro a ha b hb m ham hmb
   simp only[hG,ah,ar] at ha hb ⊢
   refine ⟨⟨by omega,by omega⟩, ?_⟩
   have:=ja (b:=2) ham
   have:=ja (b:=2) hmb
   omega
  rw[zo G te y7]
  set p:=G.min' te
  set q:=G.max' te
  have hp:=z6 N j p (G.min'_mem te)
  have hq:=z6 N j q (G.max'_mem te)
  have hpq:p<=q:=G.min'_le _ (G.max'_mem te)
  have hpG:=G.min'_mem te
  have hqG:=G.max'_mem te
  simp only[hG,ah,ar] at hpG hqG
  refine h p q hpG.1.1 hpq ?_ hqG.1.2
  have:2^(j+1)=2*2^j:=by ring
  omega
 calc ∑ j∈range (ed 2 N+1),‖∑ n∈(Icc 1 N).filter (fun n=>ed 2 n=j),f n‖
   <= ∑ j∈range (ed 2 N+1),uh:=ao (fun j _=>yu j)
  _=_:=by rw[a9,fa,cp]; push_cast; ring
lemma y5 {σ:ℝ} (hσ:0<σ) (t:ℝ) {p q:ℕ} (hp:1<=p) (hpq:p<=q) {Kb:ℝ}
  (hW:∀ m,p<=m->m<=q->‖∑ n∈Icc p m,ee (-psi (t/(2*π)) n)‖<=Kb):
  ‖∑ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)‖<=(p:ℝ)^(-σ)*Kb:=by
 have vw:∀ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)=
   (((n:ℝ)^(-σ):ℝ):ℂ)*ee (-psi (t/(2*π)) n):=by
  intro n hn
  rw[ar] at hn
  exact ag3 (by omega) σ t
 rw[ai rfl vw]
 exact agj (fun n=>(n:ℝ)^(-σ)) (fun n=>ee (-psi (t/(2*π)) n)) hpq
  (fun n _ _=>by positivity)
  (fun n hn _=>by
   have h0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
   exact c1 h0 (by push_cast; linarith) (by linarith))
  hW
lemma alw {A D:ℕ} (hA:1<=A) {c K M ρ lam:ℝ} (hc:0<c) (hK:0<=K)
  (w6:1<=M) (hMc:2<=c*M) (hMK:2*K<=c*M) (s8:1<=ρ) (hx:M<=ρ*lam):
  K/lam^D+(ρ/ρ^(A+D+1)-c*lam^A)*(lam*ρ^(A+D+1))<=0:=by
 have yw:0<ρ:=by linarith
 have vu:0<lam:=by
  by_contra h
  push Not at h
  nlinarith
 have hE:ρ^(A+D+1)≠0:=by positivity
 set x:=ρ*lam with aa5
 have x2:1<=x:=by linarith
 have e1:ρ/ρ^(A+D+1)*(lam*ρ^(A+D+1))=x:=by
  rw[aa5]; field_simp
 have e2:c*lam^A*(lam*ρ^(A+D+1))=c*x^A*(x*ρ^D):=by
  rw[aa5]; ring
 have e3:K/lam^D=K*ρ^D/x^D:=by
  rw[aa5,i5]
  have:lam^D≠0:=by positivity
  have:ρ^D≠0:=by positivity
  field_simp
 rw[sub_mul,e1,e2,e3]
 have hxD:1<=x^D:=dx x2
 have a5m:1<=ρ^D:=dx s8
 have hxA:x<=x^A:=le_self_pow₀ x2 (by omega)
 have h1:K*ρ^D/x^D<=K*ρ^D:=div_le_self (by positivity) hxD
 have h4:c*x<=c*x^A:=ab hxA hc.le
 have h4':c*M<=c*x:=ab hx hc.le
 set y:=c*x^A
 have hy2:2<=y:=by linarith
 have hyK:2*K<=y:=by linarith
 have ayw:0<=x*ρ^D:=by positivity
 have f1:0<=(y-2)*(x*ρ^D):=b7 (by linarith) ayw
 have f2:0<=(y-2*K)*(x*ρ^D):=b7 (by linarith) ayw
 have f3:0<=K*(x*ρ^D-ρ^D):=b7 hK (by nlinarith)
 have f4:x<=x*ρ^D:=le_mul_of_one_le_right (by linarith) a5m
 nlinarith
lemma aqu {t θ p:ℝ} (ht:1<=t) (hθ:θ<=3/10) (hp:t<=p):
  p^(θ-1)*ak (2000*p*(t^((5:ℕ)⁻¹:ℝ))^2)<=45:=by
 have t8:0<t:=by linarith
 have zc:0<p:=by linarith
 set τ:=t^((5:ℕ)⁻¹:ℝ) with u0
 have vh:0<τ:=dc t8 _
 rw[mv (by positivity),mv (by norm_num),fk vh.le]
 have h45:ak 2000<=45:=by
  calc ak 2000<=ak (45^2):=dg (by norm_num)
   _=45:=fk (by norm_num)
 have e1:p^(θ-1)*ak p=p^(θ-1/2):=by
  rw[ft,<- c6 zc]; congr 1; ring
 have h2:p^(θ-1/2)<=t^(θ-1/2):=
  c1 t8 hp (by linarith)
 have h3:t^(θ-1/2)<=t^(-(1/5:ℝ)):=
  al ht (by linarith)
 have h4:τ*t^(-(1/5:ℝ))=1:=by
  rw[u0,<- c6 t8]; norm_num
 have tj:0<=p^(θ-1/2):=by positivity
 calc p^(θ-1)*(ak 2000*ak p*τ)
   = ak 2000*(τ*(p^(θ-1)*ak p)):=by ring
  _=ak 2000*(τ*p^(θ-1/2)):=by rw[e1]
  _ ≤ 45*(τ*t^(-(1/5:ℝ))):=by
      gcongr
      exact h2.trans h3
  _=45:=by rw[h4,di]
lemma ar9 {A D:ℕ} (hA:1<=A) {c K:ℝ} (hc:0<c) (hK:0<=K) {w2:ℕ} {t:ℝ}
  (hES:∀ N N':ℕ,w2<=N->1<=N->(N:ℝ)<t->N'<=2*N->
   ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*I))‖<=
    af (K/(aa N/aa t)^D)*
     (N:ℝ)^(1-c*(aa N/aa t)^A))
  {M ρ σ:ℝ} (w6:1<=M) (hMc:2<=c*M) (hMK:2*K<=c*M) (s8:1<=ρ)
  (ht:1024<=t) (hL:ρ^(A+D+1)=aa t) (hθ:ρ/aa t<=3/10)
  (hσ:1-ρ/aa t<=σ) {p q:ℕ} (hp:1<=p) (hpq:p<=q) (hq:q<2*p)
  (wu:(p:ℝ)<=2*t^2):
  ‖∑ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)‖<=
   max (max 45 (w2:ℝ)) (af M):=by
 have t8:0<t:=by linarith
 have ug:0<aa t:=eo (by linarith)
 have am9:0<=ρ/aa t:=by positivity
 have abl:0<σ:=by linarith
 have zc:(0:ℝ)<p:=by exact_mod_cast hp
 have hp1:(1:ℝ)<=p:=by exact_mod_cast hp
 have hw:(p:ℝ)^(-σ)<=(p:ℝ)^(ρ/aa t-1):=
  al hp1 (by linarith)
 have h45:(45:ℝ)<=max (max 45 (w2:ℝ)) (af M):=
  (bq _ _).trans (bq _ _)
 have aa2:‖∑ n∈Icc p q,1/(n:ℂ)^((σ:ℂ)+t *I)‖<=
   (p:ℝ)^(ρ/aa t):=by
  have:=y5 abl t hp hpq (Kb:=p) (fun m hm1 hm2=>by
   refine (uz (Icc p m) (fun n=>-psi (t/(2*π)) n)).trans ?_
   rw[jv]
   have:m+1-p<=p:=by omega
   exact_mod_cast this)
  refine this.trans ?_
  calc (p:ℝ)^(-σ)*p<=(p:ℝ)^(ρ/aa t-1)*p:=by gcongr
   _=(p:ℝ)^(ρ/aa t):=by
    rw[Real.rpow_sub_one zc.ne']; field_simp
 rcases ig t p with abh | wz
 ·
  have abk:(t^((5:ℕ)⁻¹:ℝ))^5=t:=g2 t8.le (by norm_num)
  have vh:0<t^((5:ℕ)⁻¹:ℝ):=dc t8 _
  have afh:4<=t^((5:ℕ)⁻¹:ℝ):=by
   have:(4:ℝ)^5<=(t^((5:ℕ)⁻¹:ℝ))^5:=by rw[abk]; norm_num; linarith
   exact (d8 (by norm_num) vh.le (by norm_num)).mp this
  have:=y5 abl t hp hpq
   (Kb:=ak (2000*p*(t^((5:ℕ)⁻¹:ℝ))^2)) (fun m hm1 hm2=>by
    have e:∑ n∈Icc p m,ee (-psi (t/(2*π)) n)=
      (starRingEnd ℂ) (∑ n∈Icc p m,ee (psi (t/(2*π)) n)):=by
     rw[m9]; exact ai rfl (fun n _=>adw _)
    rw[e,d4]
    apply ku
    have hb:=abj afh hp hm1 (by omega) (by
     rw[show (t^((5:ℕ)⁻¹:ℝ))^10=((t^((5:ℕ)⁻¹:ℝ))^5)^2 by ring,abk]
     exact wu)
    rw[abk] at hb
    exact hb)
  refine this.trans ((ag hw (df _)).trans ?_)
  exact (aqu (by linarith) hθ abh).trans h45
 rcases si p w2 with hsm | a1g
 ·
  refine aa2.trans ?_
  have h1:(p:ℝ)^(ρ/aa t)<=(p:ℝ)^(1:ℝ):=
   al hp1 (by linarith)
  rw[fi] at h1
  have hpN:(p:ℝ)<=w2:=by exact_mod_cast hsm.le
  exact h1.trans (hpN.trans ((cd _ _).trans (bq _ _)))
 set lam:=aa p/aa t with vu
 have a1h:aa p=lam*ρ^(A+D+1):=by
  rw[hL,vu]; field_simp
 have ayx:ρ/aa t *aa p=ρ*lam:=by rw[vu]; ring
 rcases si (ρ*lam) M with v7 | hge
 ·
  refine aa2.trans ?_
  rw[c9 zc]
  refine (b4.mpr ?_).trans (cd _ _)
  rw[gx,ayx]; exact v7.le
 ·
  have a5n:∀ m,p<=m->m<=q->‖∑ n∈Icc p m,ee (-psi (t/(2*π)) n)‖<=
    1+af (K/lam^D)*(p:ℝ)^(1-c*lam^A):=by
   intro m hm1 hm2
   rw[<- Finset.Ioc_insert_left hm1,ic (by simp)]
   refine (ds _ _).trans (e8 (i6 (w5 _)) ?_)
   have e:∑ n∈Ioc p m,ee (-psi (t/(2*π)) n)=
     ∑ n∈Ioc p m,(n:ℂ)^(-((t:ℂ)*I)):=
    ai rfl (fun n hn=>(ae6 (by simp at hn; omega) t).symm)
   rw[e]
   exact hES p m a1g hp wz (by omega)
  have hKb:0<=1+af (K/lam^D)*(p:ℝ)^(1-c*lam^A):=by positivity
  refine (y5 abl t hp hpq a5n).trans
   ((ag hw hKb).trans ?_)
  have xm:=alw (D:=D) hA hc hK w6 hMc hMK s8 hge
  rw[<- a1h,hL] at xm
  have e3:(p:ℝ)^(ρ/aa t-1)*(p:ℝ)^(1-c*lam^A)=
    af ((ρ/aa t-c*lam^A)*aa p):=by
   rw[<- c6 zc,c9 zc]; congr 1; ring
  have h1:(p:ℝ)^(ρ/aa t-1)<=1:=
   er hp1 (by linarith)
  calc (p:ℝ)^(ρ/aa t-1)*(1+af (K/lam^D)*(p:ℝ)^(1-c*lam^A))
    = (p:ℝ)^(ρ/aa t-1)+af (K/lam^D)*
        ((p:ℝ)^(ρ/aa t-1)*(p:ℝ)^(1-c*lam^A)):=by ring
   _ = (p:ℝ)^(ρ/aa t-1)+
         af (K/lam^D+(ρ/aa t-c*lam^A)*aa p):=by
       rw[e3,bs]
   _ ≤ 1+af 0:=by
       gcongr
   _<=max (max 45 (w2:ℝ)) (af M):=by rw[Real.exp_zero]; linarith
theorem ah9 {A D:ℕ} (hA:1<=A) {c K:ℝ} (hc:0<c) (hK:0<=K) {w2:ℕ}
  {t:ℝ}
  (hES:∀ N N':ℕ,w2<=N->1<=N->(N:ℝ)<t->N'<=2*N->
   ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*I))‖<=
    af (K/(aa N/aa t)^D)*
     (N:ℝ)^(1-c*(aa N/aa t)^A))
  {M ρ σ:ℝ} (w6:1<=M) (hMc:2<=c*M) (hMK:2*K<=c*M) (s8:4<=ρ)
  (ht:1024<=t) (hL:ρ^(A+D+1)=aa t) (hσ:1-ρ/aa t<=σ)
  (be1:σ<=3):
  ‖riemannZeta ((σ:ℂ)+t *I)‖<=
   max (max 45 (w2:ℝ)) (af M)*(4*aa t)+5:=by
 have t8:0<t:=by linarith
 have ug:0<aa t:=eo (by linarith)
 have hθ:ρ/aa t<=1/4:=by
  have h1:ρ<=ρ^(A+D):=le_self_pow₀ (by linarith) (by omega)
  have h2:ρ^(A+D+1)=ρ^(A+D)*ρ:= ob _ _
  rw[ay ug,<- hL,h2]; nlinarith
 set uh:=max (max 45 (w2:ℝ)) (af M) with aa9
 have ak5:0<=uh:=br (by norm_num) ((bq 45 (w2:ℝ)).trans (bq _ _))
 set N:ℕ:=⌈t^2⌉₊ with an5
 have hN1:t^2<=N:=f9 _
 have hN2:(N:ℝ)<t^2+1:=ef (by positivity)
 have ht2:(1:ℝ)<=t^2:=by nlinarith
 have t7:0<N:=by
  have:(0:ℝ)<N:=by linarith
  exact_mod_cast this
 have hNR:(0:ℝ)<N:=by exact_mod_cast t7
 have ayy:(1:ℝ)<=N:=by exact_mod_cast t7
 set s:ℂ:=(σ:ℂ)+t *I with hs
 have wm:s.re=σ:=by simp[hs]
 have afi:s.im=t:=by simp[hs]
 have bc9:3/4<=σ:=by linarith
 have hsU:s∈vn:=⟨by rw[wm]; linarith,by rw[afi]; linarith⟩
 rw[ab2 hsU t7]
 have hsum:∑ k∈range N,1/((k:ℂ)+1)^s=∑ n∈Icc 1 N,1/(n:ℂ)^s:=by
  rw[<- cy,dq,
   show N+1-1=N by omega]
  refine ai rfl (fun k _=>?_)
  push_cast; ring_nf
 have u5:‖∑ k∈range N,1/((k:ℂ)+1)^s‖<=uh*(ed 2 N+1):=by
  rw[hsum]
  refine ai5 _ N ak5 (fun p q hp hpq hq hqN=>?_)
  have hpN:(p:ℝ)<=N:=by exact_mod_cast (hpq.trans hqN)
  exact ar9 hA hc hK hES w6 hMc hMK (by linarith) ht hL (by linarith) hσ hp hpq hq
   (by linarith)
 have a0g:6<=aa t:=by
  have h1:af 6<=1024:=by
   have:=f7
   have e:af 6=af 1^6:=by rw[<- db]; norm_num
   rw[e]
   calc af 1^6<=(2.7182818286:ℝ)^6:=by gcongr
    _<=1024:=by norm_num
  rw[d5 t8]; linarith
 have aay:(2:ℝ)/3<aa 2:=by
  have:=f6; linarith
 have a0h:(ed 2 N:ℝ)*aa 2<=aa 2+2*aa t:=by
  have hp:2^ed 2 N<=N:=n6 2 t7.ne'
  have x6:((2:ℝ)^ed 2 N)<=N:=by exact_mod_cast hp
  have:=a5 (by positivity) x6
  rw[cq] at this
  have an6:(N:ℝ)<=2*t^2:=by nlinarith
  have:=this.trans (a5 hNR an6)
  rw[ca (by norm_num) (by positivity),cq] at this
  push_cast at this; linarith
 have ap3:(ed 2 N:ℝ)+1<=4*aa t:=by
  have h0:(0:ℝ)<=ed 2 N:=by positivity
  have:(ed 2 N:ℝ)<=1+3*aa t:=by
   by_contra hc
   push Not at hc
   have:(1+3*aa t)*aa 2<(ed 2 N:ℝ)*aa 2:=
    sh hc (by linarith)
   nlinarith
  linarith
 have ahv:t<=ak N:=by
  have:ak (t^2)<=ak N:=dg hN1
  rwa[fk t8.le] at this
 have yh:‖(N:ℂ)^(1-s)/(s-1)‖<=1:=by
  rw[i4,norm_natCast_cpow_of_pos t7]
  have tu:(1-s).re=1-σ:=by simp[hs]
  rw[tu]
  have um:t<=‖s-1‖:=by
   have:=a6 (s-1)
   have e:(s-1).im=t:=by simp[hs]
   rw[e,a7 t8] at this; exact this
  have h1:(N:ℝ)^(1-σ)<=(N:ℝ)^((3:ℕ)⁻¹:ℝ):=
   al ayy (by norm_num; linarith)
  have h2:(N:ℝ)^((3:ℕ)⁻¹:ℝ)<=(t^3)^((3:ℕ)⁻¹:ℝ):=
   dh hNR.le (by nlinarith) (by norm_num)
  rw[Real.pow_rpow_inv_natCast t8.le (by norm_num)] at h2
  rw[ay (by linarith)]; linarith
 have a0f:‖s*∑' k,cn s (k+N)‖<=4:=by
  refine (ad1 (by rw[wm]; linarith) t7).trans ?_
  rw[wm]
  have hsn:‖s‖<=2*t:=by
   rw[hs]
   refine (ds _ _).trans ?_
   rw[bo,kr,di,ba,ba,
    au,au,a7 t8,a7 (by linarith:0<σ)]
   linarith
  have hNi:(N:ℝ)^(-σ)<=1/t:=by
   have h1:(N:ℝ)^(-σ)<=(N:ℝ)^(-(1/2:ℝ)):=
    al ayy (by linarith)
   have h2:(N:ℝ)^(-(1/2:ℝ))<=1/t:=by
    rw[iv hNR.le,<- ft,<- jz]
    exact dr t8 ahv
   exact h1.trans h2
  calc ‖s‖*((N:ℝ)^(-σ)/σ)<=(2*t)*((1/t)/(3/4)):=by gcongr
   _=8/3:=by field_simp; ring
   _<=4:=by norm_num
 calc ‖∑ k∈range N,1/((k:ℂ)+1)^s+(N:ℂ)^(1-s)/(s-1)-
       s*∑' k,cn s (k+N)‖
   <= ‖∑ k∈range N,1/((k:ℂ)+1)^s‖+‖(N:ℂ)^(1-s)/(s-1)‖+
       ‖s*∑' k,cn s (k+N)‖:=by
       refine (ej _ _).trans ?_
       gcongr
       exact ds _ _
  _<=uh*(ed 2 N+1)+1+4:=by gcongr
  _ ≤ uh*(4*aa t)+5:=by
      have:=ab ap3 ak5
      linarith
theorem asa {A D:ℕ} (hA:1<=A) (h:ES A D):
  ∃ α<1,∃ B vd,bt.abg.GB α B vd:=by
 obtain ⟨c,hc,K',w2,vd,hES⟩:=h
 set K:=max K' 0 with as7
 have hK:0<=K:=cd _ _
 set M:=max (max 1 (2/c)) (2*K/c) with af1
 have w6:1<=M:=(bq _ _).trans (bq _ _)
 have hMc:2<=c*M:=by
  have:2/c<=M:=(cd _ _).trans (bq _ _)
  have:=ab this hc.le
  rwa[qa _ hc.ne'] at this
 have hMK:2*K<=c*M:=by
  have:2*K/c<=M:=cd _ _
  have:=ab this hc.le
  rwa[qa _ hc.ne'] at this
 set uh:=max (max 45 (w2:ℝ)) (af M) with aa9
 set E:ℕ:=A+D+1 with hE
 have hE0:(0:ℝ)<(E:ℝ):=by positivity
 set a5o:=max (max vd 1024) (af (max ((4:ℝ)^E) (4*uh+5))) with bda
 refine ⟨1 - 1 / (E : ℝ), by have:0<1/(E:ℝ):=by positivity
                             linarith,2,a5o, ?_⟩
 intro s hs tu arh
 set t:=|s.im| with at3
 have af6:vd<=t:=((bq _ _).trans (bq _ _)).trans hs
 have ht:1024<=t:=((cd _ _).trans (bq _ _)).trans hs
 have t8:0<t:=by linarith
 have at4:max ((4:ℝ)^E) (4*uh+5)<=aa t:=by
  rw[d5 t8]; exact (cd _ _).trans hs
 have hL4:(4:ℝ)^E<=aa t:=(bq _ _).trans at4
 have hLK:4*uh+5<=aa t:=(cd _ _).trans at4
 have ug:0<aa t:=eo (by linarith)
 set ρ:=aa t^((E:ℝ)⁻¹) with ba9
 have yw:0<=ρ:=ei ug.le _
 have hL:ρ^E=aa t:=g2 ug.le (by omega)
 have a5p:4<=ρ:=by
  have:(4:ℝ)^E<=ρ^E:=by rw[hL]; exact hL4
  exact (d8 (by norm_num) yw (by omega)).mp this
 have hθ:aa t^(-(1-1/(E:ℝ)))=ρ/aa t:=by
  rw[show -(1-1/(E:ℝ))=(E:ℝ)⁻¹-1 by ring,rg ug,fi]
 rw[hθ] at tu
 have a5q:∀ N N':ℕ,w2<=N->1<=N->(N:ℝ)<t->N'<=2*N->
   ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*I))‖<=
    af (K/(aa N/aa t)^D)*
     (N:ℝ)^(1-c*(aa N/aa t)^A):=by
  intro N N' h1 h1' h2 h3
  refine (hES t af6 N N' h1 h2 h3).trans ?_
  have hN1:(1:ℝ)<=N:=by exact_mod_cast h1'
  have hy:0<=(aa N/aa t)^D:=
   k0 (fe (bd hN1) ug.le) D
  have:K'/(aa N/aa t)^D<=K/(aa N/aa t)^D:=
   a4 (bq _ _) hy
  exact ag (b4.mpr this) (by positivity)
 have hz:=ah9 (D:=D) hA hc hK a5q w6 hMc hMK a5p ht hL tu arh
 have heq:‖riemannZeta s‖=‖riemannZeta ((s.re:ℂ)+t *I)‖:=by
  rcases ig 0 s.im with um | um
  ·rw[at3,bh um,Complex.re_add_im]
  ·have e:(s.re:ℂ)+t *I=(starRingEnd ℂ) s:=by
    apply kn <;> simp[at3,g5 um]
   rw[e,riemannZeta_conj,d4]
 rw[heq,Real.rpow_two]
 refine hz.trans ?_
 have ak5:0<=uh:=br (by norm_num) ((bq 45 (w2:ℝ)).trans (bq _ _))
 nlinarith
theorem aqw {A D:ℕ} (hA:1<=A) (h:ES A D):bt.abg.ZFR:=
 bt.abg.apt (asa hA h)
theorem aft {A D:ℕ} (hA:1<=A) (h:ES A D):bt.abw.ZFR:=
 (show bt.abg.ZFR↔bt.abw.ZFR from Iff.rfl).mp (aqw hA h)
end bt.ar8
end
section
namespace bt.aow
open Finset bt.au4
noncomputable def vk (x:ℝ):ℝ:=|x-round x|
lemma zb (x:ℝ):0<=vk x:=eg _
lemma aec (x:ℝ):vk x<=1/2:=abs_sub_round x
noncomputable def wt (H θ:ℝ):ℝ:=
 if vk θ=0 then 2*H else min (2*H) (1/(2*vk θ))
lemma ais (H θ:ℝ):wt H θ<=2*H:=by
 unfold wt
 split_ifs
 ·exact le_rfl
 ·exact min_le_left _ _
lemma aqx {H θ:ℝ} (h:0<vk θ):wt H θ<=1/(2*vk θ):=by
 unfold wt
 rw[if_neg h.ne']
 exact min_le_right _ _
lemma aba {H:ℝ} (hH:0<=H) (θ:ℝ):0<=wt H θ:=by
 unfold wt
 split_ifs
 ·linarith
 ·exact le_min (by linarith) (by have:=zb θ; positivity)
lemma ag4 (S:Finset ℤ) (D:ℝ) (hD:∀ g∈S,∀ g'∈S,|((g-g':ℤ):ℝ)|<=D):
  S.card<=⌊D⌋₊+1:=by
 classical
 rcases S.eq_empty_or_nonempty with rfl | te
 ·simp
 set g₀:=S.min' te with hg₀
 have wd:q1 (fun g:ℤ=>(g-g₀).toNat) S (range (⌊D⌋₊+1)):=by
  intro g hg
  rw[b9] at hg
  rw[b9,bw]
  have h1:g₀<=g:=S.min'_le g hg
  have h2:=hD g hg g₀ (S.min'_mem te)
  have h3:((g-g₀).toNat:ℝ)<=D:=by
   have e:(((g-g₀).toNat:ℕ):ℤ)=g-g₀:=ll (by omega)
   have e':(((g-g₀).toNat:ℕ):ℝ)=((g-g₀:ℤ):ℝ):=by exact_mod_cast e
   rw[e']
   exact br (k6 _) h2
  have h4:=rv h3
  exact o3 h4
 have hinj:oh (fun g:ℤ=>(g-g₀).toNat) S:=by
  intro a ha b hb hab
  rw[b9] at ha hb
  have h1:g₀<=a:=S.min'_le a ha
  have h2:g₀<=b:=S.min'_le b hb
  simp only at hab
  omega
 have:=ck _ wd hinj
 rwa[fa] at this
lemma ak6 (x:ℝ):|((round x:ℤ):ℝ)|<=|x|+1/2:=by
 have h:=abs_sub_round x
 have:=de (round x:ℝ) x
 rw[jj] at h
 linarith
lemma afu (α:ℝ) (hα:α≠0) (H:ℕ) (a b:ℝ) (hab:a<=b):
  (((Ioo (-(H:ℤ)) H).filter fun g:ℤ=>a<=vk (α*g)∧vk (α*g)<b).card:ℝ)<=
   4*(H*|α|+3)*((b-a)/|α|+1):=by
 classical
 have xw:0< |α|:=ue.mpr hα
 set W:=(Ioo (-(H:ℤ)) H).filter fun g:ℤ=>a<=vk (α*g)∧vk (α*g)<b with hW
 set f:ℤ->ℤ × Bool:=fun g=>(round (α*g),decide (0<=α*g-round (α*g))) with hf
 set R:ℤ:=⌈(H:ℝ)*|α|⌉+1 with hR
 have yu:∀ c∈W.image f,(W.filter fun g=>f g=c).card<=⌊(b-a)/|α|⌋₊+1:=by
  intro c _
  apply ag4
  intro g hg g' hg'
  rw[ah,hW,ah] at hg hg'
  have hfe:f g=f g':=hg.2.trans hg'.2.symm
  simp only[hf,j5,decide_eq_decide] at hfe
  obtain ⟨hr,hs⟩:=hfe
  have hga:=hg.1.2.1
  have hgb:=hg.1.2.2
  have asb:=hg'.1.2.1
  have asc:=hg'.1.2.2
  simp only[vk] at hga hgb asb asc
  have yc:|α*g-α*g'|<=b-a:=by
   rw[hr] at hga hgb
   by_cases h0:0<=α*g-round (α*g')
   ·have h0':0<=α*g'-round (α*g'):=by
     have:=hs.mp (by rw[hr] at *; exact h0)
     exact this
    rw[bh h0] at hga hgb
    rw[bh h0'] at asb asc
    rw[abs_le]; constructor <;> linarith
   ·push_neg at h0
    have h0':α*g'-round (α*g')<0:=by
     by_contra hc
     push_neg at hc
     apply absurd (hs.mpr hc)
     rw[hr]
     linarith
    rw[g5 h0] at hga hgb
    rw[g5 h0'] at asb asc
    rw[abs_le]; constructor <;> linarith
  have:|α| *|((g-g':ℤ):ℝ)|<=b-a:=by
   rw[<- n4]; push_cast; rw[mul_sub]; exact yc
  rw[bl xw]
  linarith
 have ae8:W.image f ⊆ (Icc (-R) R) ×ˢ (univ:Finset Bool):=by
  intro c hc
  rw[cr] at hc
  obtain ⟨g,hg,rfl⟩:=hc
  rw[hW,ah,kp] at hg
  simp only[hf]
  rw[bm,ar]
  refine ⟨?_,ng _⟩
  have h1:=ak6 (α*g)
  have h2:|α*(g:ℝ)|<=|α| *H:=by
   rw[n4]
   apply ab _ (eg _)
   rw[abs_le]
   constructor
   ·have:(-(H:ℤ):ℝ)<g:=by exact_mod_cast hg.1.1
    push_cast at this; linarith
   ·have:(g:ℝ)<(H:ℤ):=by exact_mod_cast hg.1.2
    push_cast at this; linarith
  have h3:(H:ℝ)*|α|<=⌈(H:ℝ)*|α|⌉:=Int.le_ceil _
  have h4:|((round (α*g):ℤ):ℝ)|<(R:ℝ):=by
   rw[hR]; push_cast; linarith
  have h5:|round (α*g)|<R:=by exact_mod_cast h4
  rw[abs_lt] at h5
  constructor <;> omega
 have asd:((W.image f).card:ℝ)<=2*(2*((H:ℝ)*|α|)+5):=by
  have h1:=cf ae8
  rw[iz,ky,i1,Fintype.card_bool] at h1
  have h2:((R+1- -R).toNat:ℝ)<=2*((H:ℝ)*|α|)+5:=by
   have h3:(0:ℤ)<=R+1- -R:=by
    have:(0:ℤ)<=⌈(H:ℝ)*|α|⌉:=Int.ceil_nonneg (by positivity)
    omega
   have e:(((R+1- -R).toNat:ℕ):ℤ)=R+1- -R:=ll h3
   have e':(((R+1- -R).toNat:ℕ):ℝ)=((R+1- -R:ℤ):ℝ):=by exact_mod_cast e
   rw[e',hR]
   push_cast
   have:=Int.ceil_lt_add_one ((H:ℝ)*|α|)
   linarith
  have h4:((W.image f).card:ℝ)<=((R+1- -R).toNat:ℝ)*2:=by exact_mod_cast h1
  linarith
 have u5:=e7 W _ yu
 have hfl:((⌊(b-a)/|α|⌋₊:ℕ):ℝ)<=(b-a)/|α|:=
  ju (fe (by linarith) xw.le)
 calc (W.card:ℝ)<=((⌊(b-a)/|α|⌋₊+1:ℕ):ℝ)*((W.image f).card:ℝ):=by
       exact_mod_cast u5
  _ ≤ ((b-a)/|α|+1)*(2*(2*((H:ℝ)*|α|)+5)):=by
      apply a8 _ asd (av _) (by positivity)
      push_cast; linarith
  _ ≤ 4*(H*|α|+3)*((b-a)/|α|+1):=by
      have:0<=(b-a)/|α|+1:=by
       have:=fe (show 0<=b-a by linarith) xw.le
       linarith
      nlinarith
theorem aqy (α:ℝ) (ak7:α≠0) (hα:|α|<=1/2) (H:ℕ) (hH:1<=H*|α|):
    ∑ g∈Ioo (-(H:ℤ)) H,wt H (α*g)<=100*(H:ℝ)^2*|α| *(1+aa (1/|α|)):=by
  classical
  have xw:0< |α|:=ue.mpr ak7
  have hH0:(0:ℝ)<=H:=av _
  set G:=Ioo (-(H:ℤ)) H with hG
  set K':=⌊1/(2*|α|)⌋₊ with hK'
  set ι:ℤ->ℕ:=fun g=>⌊vk (α*g)/|α|⌋₊ with hι
  have wd:∀ g∈G,ι g∈range (K'+1):=by
    intro g _
    rw[bw,nc]
    apply Nat.floor_le_floor
    rw[ax xw (by positivity)]
    have:=aec (α*g)
    nlinarith
  rw[<- cx wd]
  have a5r:∀ i:ℕ,(((G.filter fun g=>ι g=i).card:ℝ))<=8*(H*|α|+3):=by
    intro i
    have uj:G.filter (fun g=>ι g=i) ⊆ G.filter fun g:ℤ=>
        (i:ℝ)*|α|<=vk (α*g)∧vk (α*g)<((i:ℝ)+1)*|α|:=by
      intro g hg
      rw[ah] at hg ⊢
      refine ⟨hg.1, ?_⟩
      have h0:0<=vk (α*g)/|α|:=fe (zb _) xw.le
      have h1:=(Nat.floor_eq_iff h0).mp hg.2
      rw[bl xw,div_lt_iff₀ xw] at *
      exact ⟨h1.1,h1.2⟩
    have h:=afu α ak7 H ((i:ℝ)*|α|) (((i:ℝ)+1)*|α|) (by nlinarith)
    have e:(((i:ℝ)+1)*|α|-(i:ℝ)*|α|)/|α|+1=2:=by field_simp; ring
    rw[e] at h
    calc (((G.filter fun g=>ι g=i).card:ℝ))<=((G.filter fun g:ℤ=>
          (i:ℝ)*|α|<=vk (α*g)∧vk (α*g)<((i:ℝ)+1)*|α|).card:ℝ):=by
          exact_mod_cast cf uj
      _<=4*(H*|α|+3)*2:=h
      _=8*(H*|α|+3):=by ring
  have aj2:∀ i∈range (K'+1),∑ g∈G.filter (fun g=>ι g=i),wt H (α*g)<=
      8*(H*|α|+3)*(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
    intro i _
    have hb:∀ g∈G.filter (fun g=>ι g=i),
        wt H (α*g)<=(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
      intro g hg
      split_ifs with hi0
      · exact ais _ _
      · rw[ah] at hg
        have h0:0<=vk (α*g)/|α|:=fe (zb _) xw.le
        have h1:=(Nat.floor_eq_iff h0).mp hg.2
        have hi:(1:ℝ)<=i:=by exact_mod_cast i8.mpr hi0
        have h2:(i:ℝ)*|α|<=vk (α*g):=by
          have:=h1.1; rwa[bl xw] at this
        have h3:0<vk (α*g):=fj (by positivity) h2
        refine (aqx h3).trans ?_
        rw[ax (by positivity) (by positivity)]
        nlinarith
    have a5s:0<=(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
      split_ifs <;> positivity
    calc ∑ g∈G.filter (fun g=>ι g=i),wt H (α*g)
        <= ∑ _g∈G.filter (fun g=>ι g=i),(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=
          ao hb
      _ = ((G.filter fun g=>ι g=i).card:ℝ)*
            (if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=by
          rw[a9,cp]
      _ ≤ 8*(H*|α|+3)*(if i=0 then 2*(H:ℝ) else 1/(2*i*|α|)):=
          ag (a5r i) a5s
  refine (ao aj2).trans ?_
  rw[<- bc,fq]
  simp only[Nat.succ_ne_zero,if_false,if_true]
  have a1i:∑ i∈range K',1/(2*((i+1:ℕ):ℝ)*|α|)=
      (harmonic K':ℝ)/(2*|α|):=by
    rw[harmonic,Rat.cast_sum,ew]
    apply ai rfl
    intro i _
    push_cast
    field_simp
  rw[a1i]
  have vc:0<=aa (1/|α|):=bd (by rw[bl xw]; linarith)
  have bdb:aa K'<=aa (1/|α|):=by
    rcases c7 K' with h0 | h0
    · rw[h0,mw,Real.log_zero]; exact vc
    · apply a5 (by exact_mod_cast h0)
      have:=ju (show 0<=1/(2*|α|) by positivity)
      rw[<- hK'] at this
      calc (K':ℝ)<=1/(2*|α|):=this
        _<=1/|α|:=by
          apply bb (by norm_num) xw (by linarith)
  have hh:=nb K'
  have hinv:1/(2*|α|)<=(H:ℝ)/2:=by
    rw[ax (by positivity) (by norm_num)]; nlinarith
  have ayz:0<=(harmonic K':ℝ):=by
    rw[harmonic]; push_cast; positivity
  have bbc:(harmonic K':ℝ)/(2*|α|)<=((H:ℝ)/2)*(1+aa (1/|α|)):=by
    rw[jd,gx]
    apply a8 hinv (by linarith) ayz (by positivity)
  have hHa:(H:ℝ)*|α|+3<=4*((H:ℝ)*|α|):=by linarith
  calc 8*((H:ℝ)*|α|+3)*((harmonic K':ℝ)/(2*|α|)+2*(H:ℝ))
      <= 8*(4*((H:ℝ)*|α|))*(((H:ℝ)/2)*(1+aa (1/|α|))+2*(H:ℝ)):=by
        have h0:0<=(harmonic K':ℝ)/(2*|α|)+2*(H:ℝ):=by positivity
        apply a8 (by linarith) (by linarith) h0 (by positivity)
    _=16*(H:ℝ)^2
 * |α| *(1+aa (1/|α|))+64*(H:ℝ)^2*|α|:=by ring
    _ ≤ 100*(H:ℝ)^2*|α| *(1+aa (1/|α|)):=by
        have:0<=(H:ℝ)^2*|α|:=by positivity
        nlinarith
noncomputable def eR (x:ℝ):ℂ:=d6 (lu*((2*c2*x:ℝ):ℂ))
lemma ab9 (x y:ℝ):eR (x+y)=eR x*eR y:=by
 unfold eR
 rw[<- jc]
 congr 1
 push_cast
 ring
lemma auv:eR 0=1:=by simp[eR]
lemma y6 (x:ℝ):‖eR x‖=1:=by
 unfold eR
 rw[gx,k9]
lemma aqz (x:ℝ):eR (-x)=(starRingEnd ℂ) (eR x):=by
 unfold eR
 rw[<- m2,qb,n1,lr]
 congr 1
 push_cast
 ring
lemma ay0 (n:ℤ):eR n=1:=by
 unfold eR
 rw[ke]
 exact ⟨n,by push_cast; ring⟩
lemma aq0 {ι:Type*} (t:Finset ι) (f:ι->ℝ):eR (∑ i∈t,f i)=∏ i∈t,eR (f i):=by
 classical
 refine n7 t ?_ ?_
 ·simp[auv]
 ·intro i t hi ih
  rw[ic hi,os hi,ab9,ih]
lemma aox (θ:ℝ) (n:ℕ):eR (n*θ)=eR θ^n:=by
 unfold eR
 rw[<- n9]
 congr 1
 push_cast
 ring
lemma aed (H:ℕ):(Ioo (-(H:ℤ)) H).card=2*H-1:=by
 rw[Int.card_Ioo]; omega
lemma aoy (H:ℕ) (f:ℤ->ℂ):
  ∑ g∈Ioo (-(H:ℤ)) H,f g=∑ j∈range (2*H-1),f ((j:ℤ)-(H-1)):=by
 symm
 apply Finset.sum_bij' (fun (j:ℕ) _=>(j:ℤ)-(H-1)) (fun (g:ℤ) _=>(g+(H-1)).toNat)
 ·intro j hj; rw[bw] at hj; rw[kp]; omega
 ·intro g hg; rw[kp] at hg; rw[bw]; omega
 ·intro j _; omega
 ·intro g hg; rw[kp] at hg; omega
 ·intro j _; rfl
lemma ak8 (θ:ℝ):4*vk θ<=‖eR θ-1‖:=by
 set x:=θ-round θ with aa5
 have hzx:eR θ=eR x:=by
  rw[aa5,ro,ab9,
   show -((round θ:ℤ):ℝ)=((-round θ:ℤ):ℝ) by push_cast; ring,ay0,di]
 have acs:‖eR x-1‖=2*|en (c2*x)|:=by
  unfold eR
  rw[Complex.norm_exp_I_mul_ofReal_sub_one,au,n4,abs_two,
   show 2*c2*x/2=c2*x by ring]
 have hx:|x|<=1/2:=aec θ
 have aro:2*|x|<=|en (c2*x)|:=by
  have h1:0<=c2*|x|:=by positivity
  have h2:c2*|x|<=c2/2:=by nlinarith[du]
  have h3:=Real.mul_le_sin h1 h2
  have h4:2/c2*(c2*|x|)=2*|x|:=by field_simp
  rw[h4] at h3
  rcases ig 0 x with tp | tp
  ·rw[bh tp] at h3 ⊢
   rw[bh (by linarith)]
   exact h3
  ·rw[g5 tp] at h3 ⊢
   have e:en (c2*x)=-en (c2*-x):=by
    rw[mul_neg,Real.sin_neg,neg_neg]
   rw[e,j1,bh (by linarith)]
   exact h3
 have:vk θ=|x|:=rfl
 rw[hzx,acs,this]
 linarith
theorem ak9 (H:ℕ) (θ:ℝ):‖∑ g∈Ioo (-(H:ℤ)) H,eR (θ*g)‖<=wt H θ:=by
 have aa2:‖∑ g∈Ioo (-(H:ℤ)) H,eR (θ*g)‖<=2*H:=by
  refine (c5 _ _).trans ?_
  simp only[y6,a9,cp,di]
  rw[aed]
  have:((2*H-1:ℕ):ℝ)<=2*H:=by
   have:2*H-1<=2*H:=Nat.sub_le _ _
   exact_mod_cast this
  exact this
 unfold wt
 split_ifs with h0
 ·exact aa2
 ·refine le_min aa2 ?_
  have hν:0<vk θ:=lt_of_le_of_ne (zb θ) (qg h0)
  rw[aoy H]
  have a5t:∀ j:ℕ,eR (θ*(((j:ℤ)-(H-1):ℤ):ℝ))=
    eR (θ*(-(H:ℝ)+1))*eR θ^j:=by
   intro j
   rw[<- aox,<- ab9]
   congr 1
   push_cast
   ring
  simp_rw[a5t]
  rw[<- bc,bo,y6,iq]
  have hz:=ak8 θ
  have yp:eR θ≠1:=by
   intro h; rw[h,i3,jw] at hz; linarith
  rw[geom_sum_eq yp,i4]
  have be2:‖eR θ^(2*H-1)-1‖<=2:=by
   refine (ej _ _).trans ?_
   rw[la,y6,sf,norm_one]
   norm_num
  have xo:0<‖eR θ-1‖:=by linarith
  rw[ax xo (by positivity)]
  nlinarith
def ip {k:ℕ} (θ:Fin k->ℝ) (v:Fin k->ℤ):ℝ:=∑ j,θ j*(v j:ℝ)
lemma ay1 {k:ℕ} {ι:Type*} (θ:Fin k->ℝ) (t:Finset ι) (v:ι->Fin k->ℤ):
  ip θ (∑ i∈t,v i)=∑ i∈t,ip θ (v i):=by
 unfold ip
 simp only[pz,Int.cast_sum,bc]
 rw[d0]
lemma ay2 {k:ℕ} (θ:Fin k->ℝ) (a b:Fin k->ℤ):ip θ (a-b)=ip θ a-ip θ b:=by
 unfold ip
 simp only[rt,Int.cast_sub,mul_sub,dn]
noncomputable def W (k:ℕ) (X:Finset ℤ) (θ:Fin k->ℝ):ℂ:=∑ y∈X,eR (ip θ (phi k y))
lemma a1j (k s:ℕ) (X:Finset ℤ) (θ:Fin k->ℝ):
  W k X θ^s=∑ x∈tc s X,eR (ip θ (sig k s x)):=by
 simp_rw[abn,ay1,aq0]
 rw[W,<- Fin.prod_const,jk]
def Dd (k s:ℕ) (q:(Fin s->ℤ) × (Fin s->ℤ)):Fin k->ℤ:=sig k s q.1-sig k s q.2
lemma ait (k s:ℕ) (X:Finset ℤ) (θ:Fin k->ℝ):
  ((‖W k X θ‖^(2*s):ℝ):ℂ)=∑ q∈tc s X ×ˢ tc s X,eR (ip θ (Dd k s q)):=by
 have h1:((‖W k X θ‖^(2*s):ℝ):ℂ)=W k X θ^s*(starRingEnd ℂ) (W k X θ^s):=by
  rw[km,la]
  push_cast
  ring
 rw[h1,a1j,m9,f8,ep]
 apply ai rfl
 intro x _
 apply ai rfl
 intro x' _
 rw[<- aqz,<- ab9,Dd,ay2]
 ring_nf
noncomputable def Jh (k s:ℕ) (X:Finset ℤ) (h:Fin k->ℤ):ℕ:=
 ((tc s X ×ˢ tc s X).filter fun q=>Dd k s q=h).card
lemma aee {M:Type*} [AddCommMonoid M] [Module ℕ M] (k s:ℕ) (X:Finset ℤ)
  (f:(Fin k->ℤ)->M):
  ∑ q∈tc s X ×ˢ tc s X,f (Dd k s q)=
   ∑ h∈(tc s X ×ˢ tc s X).image (Dd k s),Jh k s X h•f h:=by
 classical
 rw[<- cx (g:=Dd k s)
  (t:=(tc s X ×ˢ tc s X).image (Dd k s)) (fun q hq=>dv _ hq)]
 apply ai rfl
 intro h _
 rw[ai rfl (g:=fun _=>f h) (fun q hq=>by rw[(ah.mp hq).2]),
  a9,Jh]
lemma amz (k s:ℕ) (X:Finset ℤ) (h:Fin k->ℤ):Jh k s X h<=J k s X:=
 x5 k s X h
def vz {k:ℕ} (α:Fin k->ℝ) (h:Fin k->ℤ):Fin k->ℝ:=fun j=>α j*h j
theorem ala (k s:ℕ) (X:Finset ℤ) (α:Fin k->ℝ):
  ∑ m∈X,‖W k X (fun j=>α j*(m:ℝ)^(j.val+1))‖^(2*s)<=
   ∑ h∈(tc s X ×ˢ tc s X).image (Dd k s),(Jh k s X h:ℝ)*‖W k X (vz α h)‖:=by
 have hip:∀ (m:ℤ) (h:Fin k->ℤ),
   ip (fun j=>α j*(m:ℝ)^(j.val+1)) h=ip (vz α h) (phi k m):=by
  intro m h
  unfold ip vz phi
  apply ai rfl
  intro j _
  push_cast
  ring
 have hC:((∑ m∈X,‖W k X (fun j=>α j*(m:ℝ)^(j.val+1))‖^(2*s):ℝ):ℂ)=
   ∑ h∈(tc s X ×ˢ tc s X).image (Dd k s),(Jh k s X h:ℂ)*W k X (vz α h):=by
  push_cast
  simp_rw[<- Complex.ofReal_pow,ait]
  rw[d0]
  simp_rw[hip]
  have:=aee k s X (fun h=>∑ m∈X,eR (ip (vz α h) (phi k m)))
  rw[this]
  apply ai rfl
  intro h _
  rw[cp,W]
 have a1k:∑ m∈X,‖W k X (fun j=>α j*(m:ℝ)^(j.val+1))‖^(2*s)=
   ‖∑ h∈(tc s X ×ˢ tc s X).image (Dd k s),(Jh k s X h:ℂ)*W k X (vz α h)‖:=by
  rw[<- hC,ba,au,bh (by positivity)]
 rw[a1k]
 refine (c5 _ _).trans (i6 ?_)
 apply ai rfl
 intro h _
 rw[bo,gf]
theorem aoz (k s:ℕ) (X:Finset ℤ) (α:Fin k->ℝ) (Hb:Fin k->ℕ)
  (ae7:∀ q∈tc s X ×ˢ tc s X,∀ j,|Dd k s q j|<Hb j):
  ∑ h∈dz (fun j=>Ioo (-(Hb j:ℤ)) (Hb j)),‖W k X (vz α h)‖^(2*s)<=
   (J k s X:ℝ)*∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g):=by
 classical
 set Box:=dz (fun j=>Ioo (-(Hb j:ℤ)) (Hb j)) with a5u
 have xm:((∑ h∈Box,‖W k X (vz α h)‖^(2*s):ℝ):ℂ)=
   ∑ q∈tc s X ×ˢ tc s X,∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),
    eR ((α j*(Dd k s q j:ℝ))*g):=by
  push_cast
  simp_rw[<- Complex.ofReal_pow,ait]
  rw[d0]
  apply ai rfl
  intro q _
  rw[jk]
  apply ai rfl
  intro h _
  unfold ip vz
  rw[aq0]
  apply o6 rfl
  intro j _
  congr 1
  ring
 have hle:∑ h∈Box,‖W k X (vz α h)‖^(2*s)<=
   ∑ q∈tc s X ×ˢ tc s X,∏ j,wt (Hb j) (α j*(Dd k s q j:ℝ)):=by
  have h1:∑ h∈Box,‖W k X (vz α h)‖^(2*s)=
    ‖((∑ h∈Box,‖W k X (vz α h)‖^(2*s):ℝ):ℂ)‖:=by
   rw[ba,au,bh (by positivity)]
  rw[h1,xm]
  refine (c5 _ _).trans (ao fun q _=>?_)
  rw[ra]
  apply iy (fun j _=>aw _)
  intro j _
  exact ak9 (Hb j) _
 refine hle.trans ?_
 have ay4:∀ (j:Fin k) (g:ℤ),0<=wt (Hb j) (α j*g):=
  fun j g=>aba (av _) _
 rw[aee (M:=ℝ) k s X (fun h=>∏ j,wt (Hb j) (α j*(h j:ℝ)))]
 calc ∑ h∈(tc s X ×ˢ tc s X).image (Dd k s),Jh k s X h•∏ j,wt (Hb j) (α j*(h j:ℝ))
   <= ∑ h∈(tc s X ×ˢ tc s X).image (Dd k s),(J k s X:ℝ)*∏ j,wt (Hb j) (α j*(h j:ℝ)):=by
       apply ao
       intro h _
       rw[cp]
       apply ag _ (l1 fun j _=>ay4 j _)
       exact_mod_cast amz k s X h
  _ ≤ ∑ h∈Box,(J k s X:ℝ)*∏ j,wt (Hb j) (α j*(h j:ℝ)):=by
      apply aq
      ·intro h hh
       rw[cr] at hh
       obtain ⟨q,hq,rfl⟩:=hh
       rw[a5u,gd]
       intro j
       have:=ae7 q hq j
       rw[abs_lt] at this
       rw[kp]
       exact this
      ·intro h _ _
       exact b7 (av _) (l1 fun j _=>ay4 j _)
  _ = (J k s X:ℝ)*∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g):=by
      rw[<- bc,jk]
theorem ase {ι:Type*} (t:Finset ι) (w a:ι->ℝ) (hw:∀ i∈t,0<=w i)
  (ha:∀ i∈t,0<=a i) (s:ℕ) (hs:1<=s):
  (∑ i∈t,w i*a i)^(2*s)<=
   (∑ i∈t,w i)^(2*s-2)*(∑ i∈t,w i^2)*(∑ i∈t,a i^(2*s)):=by
 set Wt:=∑ i∈t,w i with hWt
 have hW0:0<=Wt:=cj hw
 rcases hW0.eq_or_lt with h0 | tj
 ·have hz:∀ i∈t,w i=0:=(Finset.sum_eq_zero_iff_of_nonneg hw).mp h0.symm
  have:∑ i∈t,w i*a i=0:=Finset.sum_eq_zero fun i hi=>by rw[hz i hi,zero_mul]
  rw[this,zero_pow (by omega)]
  apply b7 (b7 (k0 hW0 _) (cj fun i _=>c4 _))
  exact cj fun i hi=>k0 (ha i hi) _
 have hpm:=Real.pow_arith_mean_le_arith_mean_pow t (fun i=>w i/Wt) a
  (fun i hi=>fe (hw i hi) hW0) (by rw[<- ew,div_self tj.ne'])
  ha s
 have e1:∑ i∈t,w i/Wt *a i=(∑ i∈t,w i*a i)/Wt:=by
  rw[ew]; apply ai rfl; intro i _; ring
 have e2:∑ i∈t,w i/Wt *a i^s=(∑ i∈t,w i*a i^s)/Wt:=by
  rw[ew]; apply ai rfl; intro i _; ring
 rw[e1,e2,l8,ax (fb tj _) tj] at hpm
 have h1:(∑ i∈t,w i*a i)^s<=Wt^(s-1)*∑ i∈t,w i*a i^s:=by
  have e:Wt^s=Wt^(s-1)*Wt:=by rw[<- ob]; congr 1; omega
  rw[e] at hpm
  nlinarith[fb tj (s-1)]
 have hS0:0<=∑ i∈t,w i*a i:=cj fun i hi=>b7 (hw i hi) (ha i hi)
 have hcs:=Finset.sum_mul_sq_le_sq_mul_sq t w (fun i=>a i^s)
 calc (∑ i∈t,w i*a i)^(2*s)=((∑ i∈t,w i*a i)^s)^2:=by ring
  _ ≤ (Wt^(s-1)*∑ i∈t,w i*a i^s)^2:=
      aj (k0 hS0 _) h1 2
  _ = Wt^(2*s-2)*(∑ i∈t,w i*a i^s)^2:=by
      rw[i5,<- ox]; congr 2; omega
  _ ≤ Wt^(2*s-2)*((∑ i∈t,w i^2)*∑ i∈t,(a i^s)^2):=
      ab hcs (k0 hW0 _)
  _ = Wt^(2*s-2)*(∑ i∈t,w i^2)*(∑ i∈t,a i^(2*s)):=by
      rw[gv]; congr 2
      apply ai rfl; intro i _; ring
lemma aq1 (k s:ℕ) (X:Finset ℤ):
  ∑ h∈(tc s X ×ˢ tc s X).image (Dd k s),(Jh k s X h:ℝ)=
   ((tc s X ×ˢ tc s X).card:ℝ):=by
 have:=aee (M:=ℝ) k s X (fun _=>(1:ℝ))
 simp only[cp,di,a9] at this
 rw[<- this]
theorem asf (k s:ℕ) (hs:1<=s) (X:Finset ℤ) (α:Fin k->ℝ) (Hb:Fin k->ℕ)
  (ae7:∀ q∈tc s X ×ˢ tc s X,∀ j,|Dd k s q j|<Hb j):
  (∑ m∈X,‖W k X (fun j=>α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s)<=
   (((tc s X ×ˢ tc s X).card:ℝ))^(2*s-1)*(J k s X:ℝ)^2*
    ∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g):=by
 classical
 set Img:=(tc s X ×ˢ tc s X).image (Dd k s) with a5v
 set Ct:=((tc s X ×ˢ tc s X).card:ℝ) with hCt
 have xd:0<=∑ m∈X,‖W k X (fun j=>α j*(m:ℝ)^(j.val+1))‖^(2*s):=
  cj fun _ _=>by positivity
 have hV4:=ala k s X α
 have hH:=ase Img (fun h=>(Jh k s X h:ℝ)) (fun h=>‖W k X (vz α h)‖)
  (fun _ _=>av _) (fun _ _=>aw _) s hs
 have hJ2:∑ h∈Img,(Jh k s X h:ℝ)^2<=(J k s X:ℝ)*Ct:=by
  calc ∑ h∈Img,(Jh k s X h:ℝ)^2<=∑ h∈Img,(J k s X:ℝ)*(Jh k s X h:ℝ):=by
        apply ao
        intro h _
        rw[sq]
        apply ag _ (av _)
        exact_mod_cast amz k s X h
   _=(J k s X:ℝ)*Ct:=by rw[<- bc,aq1]
 have a1l:∑ h∈Img,‖W k X (vz α h)‖^(2*s)<=
   (J k s X:ℝ)*∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g):=by
  refine br ?_ (aoz k s X α Hb ae7)
  apply aq
  ·intro h hh
   rw[a5v,cr] at hh
   obtain ⟨q,hq,rfl⟩:=hh
   rw[gd]
   intro j
   have:=ae7 q hq j
   rw[abs_lt] at this
   rw[kp]
   exact this
  ·intro _ _ _; positivity
 have hP0:0<=∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g):=
  l1 fun j _=>cj fun g _=>aba (av _) _
 have a5w:0<=Ct:=av _
 have hJ0:(0:ℝ)<=J k s X:=av _
 calc (∑ m∈X,‖W k X (fun j=>α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s)
   <= (∑ h∈Img,(Jh k s X h:ℝ)*‖W k X (vz α h)‖)^(2*s):=
       aj xd hV4 _
  _ ≤ (∑ h∈Img,(Jh k s X h:ℝ))^(2*s-2)*(∑ h∈Img,(Jh k s X h:ℝ)^2)*
        (∑ h∈Img,‖W k X (vz α h)‖^(2*s)):=hH
  _ ≤ Ct^(2*s-2)*((J k s X:ℝ)*Ct)*
       ((J k s X:ℝ)*∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g)):=by
      rw[aq1]
      apply a8 (ab hJ2 (k0 a5w _)) a1l
       (cj fun _ _=>by positivity) (by positivity)
  _ = Ct^(2*s-1)*(J k s X:ℝ)^2*
       ∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g):=by
      rw[show 2*s-1=(2*s-2)+1 by omega,ob]
      ring
noncomputable def ψ (t x:ℝ):ℝ:=-(t/(2*c2))*aa x
lemma acz (t:ℝ) {n:ℕ} (hn:1<=n):
  (n:ℂ)^(-((t:ℂ)*lu))=eR (ψ t n):=by
 have t6:(n:ℂ)≠0:=by exact_mod_cast (show n≠0 by omega)
 rw[gq t6,eR,ψ]
 have ur:Complex.log (n:ℂ)=((aa n:ℝ):ℂ):=by
  rw[<- m7,j8 (av n)]
 rw[ur]
 congr 1
 have hpi:(c2:ℂ)≠0:=by exact_mod_cast qd
 push_cast
 field_simp
lemma telescope (g:ℕ->ℂ) (N N':ℕ) (h:N<=N'):
  ∑ n∈Ioc N N',(g n-g (n+1))=g (N+1)-g (N'+1):=by
 induction N',h using Nat.le_induction with
 | base=>simp
 | succ m hm ih=>
  rw[Finset.sum_Ioc_succ_top hm,ih]
  ring
theorem shift_le (f:ℕ->ℂ) (hf:∀ n,‖f n‖<=1) (N N' y:ℕ):
  ‖∑ n∈Ioc N N',f n-∑ n∈Ioc N N',f (n+y)‖<=2*y:=by
 induction y with
 | zero=>simp
 | succ y ih=>
  have h1:‖∑ n∈Ioc N N',f (n+y)-∑ n∈Ioc N N',f (n+(y+1))‖<=2:=by
   rcases ig N N' with h | h
   ·rw[<- dn]
    have e:∀ n,f (n+y)-f (n+(y+1))=(fun m=>f (m+y)) n-(fun m=>f (m+y)) (n+1):=by
     intro n; simp only; ring_nf
    simp_rw[e]
    rw[telescope _ N N' h]
    refine (ej _ _).trans ?_
    linarith[hf (N+1+y),hf (N'+1+y)]
   ·rw[s0 (by omega)]
    simp
  calc ‖∑ n∈Ioc N N',f n-∑ n∈Ioc N N',f (n+(y+1))‖
    <= ‖∑ n∈Ioc N N',f n-∑ n∈Ioc N N',f (n+y)‖+
        ‖∑ n∈Ioc N N',f (n+y)-∑ n∈Ioc N N',f (n+(y+1))‖:=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
   _<=2*y+2:=e8 ih h1
   _=2*((y+1:ℕ):ℝ):=by push_cast; ring
noncomputable def vb (t:ℝ) (k:ℕ) (n:ℝ):Fin k->ℝ:=
 fun j=>-(t/(2*c2))*(-1)^(j.val)/((j.val+1)*n^(j.val+1))
theorem ao0 (t:ℝ) (k:ℕ) {n y:ℝ} (hn:0<n) (hy:0<=y) (hyn:2*y<=n):
  |ψ t (n+y)-ψ t n-∑ j:Fin k,vb t k n j*y^(j.val+1)|<=
   |t|/c2*(y/n)^(k+1):=by
 set x:=-(y/n) with hx
 have hxa:|x|=y/n:=by rw[hx,j1,bh (fe hy hn.le)]
 have hx2:|x|<=1/2:=by rw[hxa,ay hn]; linarith
 have x2:|x|<1:=by linarith
 have hT:=Real.abs_log_sub_add_sum_range_le x2 k
 have ur:aa (n+y)=aa n+aa (1-x):=by
  rw[<- ca hn.ne' (by rw[hx]; have:=fe hy hn.le; linarith)]
  congr 1
  rw[hx]; field_simp; ring
 have hsum:∑ j:Fin k,vb t k n j*y^(j.val+1)=
   (t/(2*c2))*∑ i∈range k,x^(i+1)/(i+1):=by
  rw[bc,
   <- md (fun i=>t/(2*c2)*(x^(i+1)/(i+1))) k]
  apply ai rfl
  intro i _
  simp only[vb]
  rw[hx,neg_pow (y/n),l8 y n]
  field_simp
  ring
 have abd:ψ t (n+y)-ψ t n-∑ j:Fin k,vb t k n j*y^(j.val+1)=
   -(t/(2*c2))*((∑ i∈range k,x^(i+1)/(i+1))+aa (1-x)):=by
  rw[hsum,ψ,ψ,ur]
  ring
 rw[abd,n4,j1,abs_div,a7 (by positivity:(0:ℝ)<2*c2)]
 have hpi:=du
 have h2:|x|^(k+1)/(1-|x|)<=2*(y/n)^(k+1):=by
  rw[ay (by linarith),<- hxa]
  have:0<=|x|^(k+1):=by positivity
  nlinarith
 calc |t|/(2*c2)*|(∑ i∈range k,x^(i+1)/(i+1))+aa (1-x)|
   <= |t|/(2*c2)*(2*(y/n)^(k+1)):=
       ab (hT.trans h2) (by positivity)
  _=|t|/c2*(y/n)^(k+1):=by field_simp
lemma ag6 (x:ℝ):‖eR x-1‖<=2*c2*|x|:=by
 unfold eR
 have:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*c2*x)
 rw[au,n4,a7 (by positivity:(0:ℝ)<2*c2)] at this
 exact this
theorem ai6 (t:ℝ) (k M:ℕ) {n:ℝ} (hn:0<n) (hM:2*(M:ℝ)^2<=n):
  ‖∑ m₁∈Icc (1:ℤ) M,∑ m₂∈Icc (1:ℤ) M,eR (ψ t (n+(m₁:ℝ)*m₂))‖<=
   ∑ m₁∈Icc (1:ℤ) M,‖W k (Icc 1 M) (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1))‖+
    (M:ℝ)^2*(2*|t| *((M:ℝ)^2/n)^(k+1)):=by
 set X:=Icc (1:ℤ) M with hX
 have u3:∀ m∈X,(1:ℝ)<=m∧(m:ℝ)<=M:=by
  intro m hm
  rw[hX,ar] at hm
  exact ⟨by exact_mod_cast hm.1,by exact_mod_cast hm.2⟩
 have hR:∀ m₁∈X,∀ m₂∈X,
   ‖eR (ψ t (n+(m₁:ℝ)*m₂))-eR (ψ t n)*
    eR (ip (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1)) (phi k m₂))‖<=
    2*|t| *((M:ℝ)^2/n)^(k+1):=by
  intro m₁ h₁ m₂ h₂
  obtain ⟨a1,a2⟩:=u3 m₁ h₁
  obtain ⟨b1,b2⟩:=u3 m₂ h₂
  set y:=(m₁:ℝ)*m₂ with hy
  have hy0:0<=y:=by positivity
  have hyM:y<=(M:ℝ)^2:=by rw[hy,sq]; exact a8 a2 b2 (by linarith) (by linarith)
  have hyn:2*y<=n:=by linarith
  have hT:=ao0 t k hn hy0 hyn
  have hip:ip (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1)) (phi k m₂)=
    ∑ j:Fin k,vb t k n j*y^(j.val+1):=by
   unfold ip phi
   apply ai rfl
   intro j _
   rw[hy,i5]
   push_cast
   ring
  rw[hip,<- ab9]
  set r:=ψ t (n+y)-ψ t n-∑ j:Fin k,vb t k n j*y^(j.val+1) with hr
  have e:ψ t (n+y)=(ψ t n+∑ j:Fin k,vb t k n j*y^(j.val+1))+r:=by
   rw[hr]; ring
  rw[e,ab9,<- mul_sub_one,bo,y6,iq]
  refine (ag6 r).trans ?_
  have a5x:(y/n)^(k+1)<=((M:ℝ)^2/n)^(k+1):=
   aj (fe hy0 hn.le) (a4 hyM hn.le) _
  have hpi:=du
  calc 2*c2*|r|<=2*c2*(|t|/c2*(y/n)^(k+1)):=
        ab hT (by positivity)
   _=2*|t| *(y/n)^(k+1):=by field_simp
   _ ≤ 2*|t| *((M:ℝ)^2/n)^(k+1):=
       ab a5x (by positivity)
 have u8:∑ m₁∈X,∑ m₂∈X,eR (ψ t (n+(m₁:ℝ)*m₂))=
   eR (ψ t n)*∑ m₁∈X,W k X (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1))+
   ∑ m₁∈X,∑ m₂∈X,(eR (ψ t (n+(m₁:ℝ)*m₂))-eR (ψ t n)*
    eR (ip (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1)) (phi k m₂))):=by
  simp only[W,bc,dn]
  ring
 rw[u8]
 refine (ds _ _).trans (e8 ?_ ?_)
 ·rw[bo,y6,iq]
  exact c5 _ _
 ·refine (c5 _ _).trans ?_
  calc ∑ m₁∈X,‖∑ m₂∈X,(eR (ψ t (n+(m₁:ℝ)*m₂))-eR (ψ t n)*
        eR (ip (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1)) (phi k m₂)))‖
    <= ∑ m₁∈X,∑ a1m∈X,2*|t| *((M:ℝ)^2/n)^(k+1):=by
        apply ao
        intro m₁ h₁
        refine (c5 _ _).trans (ao fun m₂ h₂=>hR m₁ h₁ m₂ h₂)
   _ = (M:ℝ)^2*(2*|t| *((M:ℝ)^2/n)^(k+1)):=by
       rw[a9,a9,hX,ky,cp,cp]
       simp only[add_sub_cancel_right,mh]
       ring
noncomputable def Bn (n:ℕ):ℝ:=((4*n:ℕ):ℝ)^(8*n^3)
lemma aef {n:ℕ} (hn:1<=n):1<=Bn n:=by
 unfold Bn
 apply dx
 exact_mod_cast (by omega:1<=4*n)
lemma auw {n n':ℕ} (hn:1<=n) (h:n<=n'):Bn n<=Bn n':=by
 unfold Bn
 calc ((4*n:ℕ):ℝ)^(8*n^3)<=((4*n':ℕ):ℝ)^(8*n^3):=
       aj (av _) (by exact_mod_cast (by omega:4*n<=4*n')) _
  _ ≤ ((4*n':ℕ):ℝ)^(8*n'^3):=by
      apply fy (by exact_mod_cast (by omega:1<=4*n'))
      have:=ec h 3
      omega
lemma a5y (k s:ℕ) (hk:1<=k):
  ((k^k)^(k+s))^2*(k^k)^(4*(k+s)^2)<=(4*(k+s))^(8*(k+s)^3):=by
 have e:((k^k)^(k+s))^2*(k^k)^(4*(k+s)^2)=
   k^(k*(k+s)*2+k*(4*(k+s)^2)):=by
  rw[<- ox,<- ox,<- ox,<- oy]; ring_nf
 rw[e]
 calc k^(k*(k+s)*2+k*(4*(k+s)^2))
   <= (4*(k+s))^(k*(k+s)*2+k*(4*(k+s)^2)):=
       ec (by omega) _
  _ ≤ (4*(k+s))^(8*(k+s)^3):=by
      apply ga (by omega)
      have h1:k<=k+s:=by omega
      have h2:1<=k+s:=by omega
      have h3:k*(k+s)<=(k+s)^2:=by rw[sq]; exact gb _ h1
      have h4:k*(k+s)^2<=(k+s)^3:=by
       rw[show (k+s)^3=(k+s)*(k+s)^2 by ring]
       exact gb _ h1
      have h5:(k+s)^2<=(k+s)^3:=ga h2 (by norm_num)
      nlinarith
lemma a5z (k s:ℕ) (hk:2<=k) (hs:1<=s):
  ((k+s).factorial)^2*k.factorial*4^(2*s+k*(k-1)/2)*4^(4*(k+s)^2)<=
   (4*(k+s))^(8*(k+s)^3):=by
 obtain ⟨n,hn⟩:∃ n,n=k+s:=⟨_,rfl⟩
 rw[<- hn]
 have hn3:3<=n:=by omega
 have hf:n.factorial<=(4*n)^n:=
  (nq n).trans (ec (by omega) _)
 have hkf:k.factorial<=(4*n)^n:=(Nat.factorial_le (by omega)).trans hf
 have h4:∀ a:ℕ,4^a<=(4*n)^a:=fun a=>ec (by omega) a
 have ha:2*s+k*(k-1)/2<=2*n^2:=by
  have h1:k*(k-1)/2<=k*(k-1):=lj _ _
  have h2:k*(k-1)<=n*n:=gl (by omega) (by omega)
  have h3:s<=n:=by omega
  have h5:2*n<=n*n:=by nlinarith
  rw[sq]; omega
 calc (n.factorial)^2*k.factorial*4^(2*s+k*(k-1)/2)*4^(4*n^2)
   <= ((4*n)^n)^2*(4*n)^n*(4*n)^(2*n^2)*(4*n)^(4*n^2):=
       gl (gl (gl (ec hf 2) hkf)
        ((h4 _).trans (ga (by omega) ha))) (h4 _)
  _ = (4*n)^(n*2+n+2*n^2+4*n^2):=by
      rw[<- ox,<- oy,<- oy,<- oy]
  _ ≤ (4*n)^(8*n^3):=by
      apply ga (by omega)
      have h5:3*n<=n^2:=by nlinarith
      have h6:3*n^2<=n^3:=by
       rw[show n^3=n*n^2 by ring]; exact gb _ hn3
      nlinarith
lemma a50 (k s:ℕ) (hk:2<=k) (hs:1<=s):
  4^(k-1)*((k-1)*2)^(k+s)*k.factorial<=(4*(k+s))^(8*(k+s)^3):=by
 obtain ⟨n,hn⟩:∃ n,n=k+s:=⟨_,rfl⟩
 rw[<- hn]
 have hn3:3<=n:=by omega
 have hf:k.factorial<=(4*n)^n:=
  (nq k).trans ((ec (by omega) _).trans
   (ga (by omega) (by omega)))
 calc 4^(k-1)*((k-1)*2)^n*k.factorial
   <= (4*n)^n*(4*n)^n*(4*n)^n:=
       gl (gl
        ((ec (show 4<=4*n by omega) _).trans
         (ga (by omega) (show k-1<=n by omega)))
        (ec (show (k-1)*2<=4*n by omega) n)) hf
  _=(4*n)^(n+n+n):=by rw[<- oy,<- oy]
  _ ≤ (4*n)^(8*n^3):=by
      apply ga (by omega)
      have h5:n<=n^3:=Nat.le_self_pow (by norm_num) n
      omega
theorem asg {k s:ℕ} {Δ C:ℝ} (hk:2<=k) (hs:1<=s) (a51:0<=Δ)
  (hΔ:Δ<=(k:ℝ)^2) (hC:0<=C):aau k s Δ C<=3*Bn (k+s)*(C+1):=by
 have hkR:(2:ℝ)<=k:=by exact_mod_cast hk
 have hsR:(1:ℝ)<=s:=by exact_mod_cast hs
 set n:=k+s with hn
 have hnR:(n:ℝ)=k+s:=by rw[hn]; push_cast; ring
 set Δ':=max ((1-1/(k:ℝ))*Δ) ((k:ℝ)*(k-1)/2-(s+1)/k) with ana
 have t9:0<=1-1/(k:ℝ):=by rw[oa,dw (by linarith)]; linarith
 have hc1:1-1/(k:ℝ)<=1:=by linarith[show (0:ℝ)<=1/(k:ℝ) by positivity]
 have hD0:0<=Δ':=br (b7 t9 a51) (bq _ _)
 have hD1:Δ'<=(k:ℝ)^2:=by
  apply max_le
  ·nlinarith
  ·have:0<=((s:ℝ)+1)/k:=by positivity
   nlinarith
 have he:|2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'|<=((4*n^2:ℕ):ℝ):=by
  push_cast
  rw[abs_le]
  constructor <;> nlinarith
 have hes:|2*(s:ℝ)-k*(k+1)/2+Δ|<=((4*n^2:ℕ):ℝ):=by
  push_cast
  rw[abs_le]
  constructor <;> nlinarith
 have hP0:(1:ℝ)<=((k^k:ℕ):ℝ):=by exact_mod_cast qv _ _ (by omega)
 have ht1:((k^k:ℕ):ℝ)^|2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'|<=
   ((k^k:ℕ):ℝ)^(4*n^2):=by
  rw[<- da _ (4*n^2)]
  exact al hP0 he
 have ht2:(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|<=(4:ℝ)^(4*n^2):=by
  rw[<- da _ (4*n^2)]
  exact al (by norm_num) hes
 have hA:(((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^(4*n^2)<=Bn n:=by
  unfold Bn
  exact_mod_cast a5y k s (by omega)
 have hB:((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (4:ℝ)^(4*n^2)<=Bn n:=by
  unfold Bn
  exact_mod_cast a5z k s hk hs
 have hCc:(4:ℝ)^(k-1)*(((k-1:ℕ):ℝ)*2)^(k+s)*k.factorial<=Bn n:=by
  unfold Bn
  exact_mod_cast a50 k s hk hs
 have hB1:1<=Bn n:=aef (by omega)
 unfold aau
 rw[<- ana]
 have t1:(((k^k:ℕ):ℝ)^(k+s))^2*((k^k:ℕ):ℝ)^
   |2*((k+s:ℕ):ℝ)-k*(k+1)/2+Δ'|<=Bn n:=
  br (ab ht1 (by positivity)) hA
 have t2:((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
   (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|)<=Bn n*C:=by
  have:=ab ht2
   (show (0:ℝ)<=((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)
    by positivity)
  calc ((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
        (C*(4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|)
    = C*(((k+s).factorial:ℝ)^2*k.factorial*(4:ℝ)^(2*s+k*(k-1)/2)*
        (4:ℝ)^|2*(s:ℝ)-k*(k+1)/2+Δ|):=by ring
   _<=C*Bn n:=ab (this.trans hB) hC
   _=Bn n*C:=by ring
 nlinarith
noncomputable def yo (k:ℕ):ℕ->ℝ
 | 0=>k.factorial
 | τ+1=>aau k (k*(τ+1)) (wb k τ) (yo k τ)
lemma alb {k s:ℕ} {Δ C:ℝ} (hC:0<=C):0<=aau k s Δ C:=by
 unfold aau
 apply add_nonneg (add_nonneg (by positivity) (b7 (by positivity)
  (b7 hC (by positivity)))) (by positivity)
theorem aiu (k:ℕ) (hk:2<=k):∀ τ:ℕ,0<=yo k τ∧∀ P:ℕ,1<=P->
  (J k (k*(τ+1)) (Icc 1 (P:ℤ)):ℝ)<=
   yo k τ*(P:ℝ)^(2*((k*(τ+1):ℕ):ℝ)-k*(k+1)/2+wb k τ):=by
 intro τ
 induction τ with
 | zero=>
  refine ⟨by simp only[yo]; positivity,fun P _=>?_⟩
  have h:=avx k P
  simp only[yo,wb,jy,di]
  have xm:2*(k:ℝ)-k*(k+1)/2+(k:ℝ)*(k-1)/2=(k:ℝ):=by ring
  rw[xm,da]
  exact_mod_cast h
 | succ τ ih=>
  obtain ⟨h0,h1⟩:=ih
  refine ⟨alb h0, ?_⟩
  have h:=apc hk (by nlinarith) h0 h1
  rw[show k+k*(τ+1)=k*(τ+1+1) by ring] at h
  exact h
lemma auy (k:ℕ) (hk:2<=k):∀ τ:ℕ,
  yo k τ+1<=(4*Bn (k*(τ+2)))^τ*((k.factorial:ℝ)+1):=by
 intro τ
 induction τ with
 | zero=>simp[yo]
 | succ τ ih=>
  have hb:=aae k hk τ
  have hkR:(2:ℝ)<=k:=by exact_mod_cast hk
  have a52:wb k τ<=(k:ℝ)^2:=by nlinarith[hb.2]
  have x9:=(aiu k hk τ).1
  have hs:=asg (s:=k*(τ+1)) hk (by nlinarith) hb.1 a52 x9
  rw[show k+k*(τ+1)=k*(τ+2) by ring] at hs
  have hB1:1<=Bn (k*(τ+2)):=aef (by nlinarith)
  have u6:Bn (k*(τ+2))<=Bn (k*(τ+1+2)):=auw (by nlinarith) (by nlinarith)
  have aeg:yo k (τ+1)+1<=4*Bn (k*(τ+2))*(yo k τ+1):=by
   show aau k (k*(τ+1)) (wb k τ) (yo k τ)+1<=_
   nlinarith
  have hpow:(4*Bn (k*(τ+2)))^τ<=(4*Bn (k*(τ+1+2)))^τ:=
   aj (by linarith) (by linarith) _
  have hf:(0:ℝ)<=(k.factorial:ℝ)+1:=by positivity
  calc yo k (τ+1)+1<=4*Bn (k*(τ+2))*(yo k τ+1):=aeg
   _ ≤ 4*Bn (k*(τ+1+2))*((4*Bn (k*(τ+1+2)))^τ*((k.factorial:ℝ)+1)):=by
       apply a8 (by linarith) (ih.trans (ag hpow hf))
        (by linarith[x9]) (by linarith)
   _=(4*Bn (k*(τ+1+2)))^(τ+1)*((k.factorial:ℝ)+1):=by ring
theorem alc (k:ℕ) (hk:2<=k):∃ s:ℕ,∃ C:ℝ,1<=s∧s<=4*k^3∧0<=C∧
  aa (C+1)<=100000*(k:ℝ)^14∧∀ P:ℕ,1<=P->
   (J k s (Icc 1 (P:ℤ)):ℝ)<=C*(P:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=by
 have hkR:(2:ℝ)<=k:=by exact_mod_cast hk
 have x1:(1:ℝ)<=k:=by linarith
 set D:=(k:ℝ)*(k-1)/2 with hD
 set τ:=s9 D+2*k^2 with u0
 have hDk:D<=((k^2:ℕ):ℝ):=by push_cast; nlinarith
 have bdc:s9 D<=k^2:=Nat.ceil_le.mpr hDk
 have a1n:τ<=3*k^2:=by omega
 have be3:wb k τ<=1:=by
  have h:=ane k hk (2*k^2)
  rw[<- hD,<- u0] at h
  refine h.trans ?_
  have t9:0<=1-1/(k:ℝ):=by rw[oa,dw (by linarith)]; linarith
  have h1:1-1/(k:ℝ)<=af (-(1/(k:ℝ))):=by
   have:=cw (-(1/(k:ℝ))); linarith
  have h2:(1-1/(k:ℝ))^(2*k^2)<=af (-(2*(k:ℝ))):=by
   calc (1-1/(k:ℝ))^(2*k^2)<=(af (-(1/(k:ℝ))))^(2*k^2):=
         aj t9 h1 _
    _=af (((2*k^2:ℕ):ℝ)*(-(1/(k:ℝ)))):=(db _ _).symm
    _ = af (-(2*(k:ℝ))):=by
        congr 1; push_cast; field_simp
  have h3:D<=af (2*(k:ℝ)):=by
   have e1:=cw (k:ℝ)
   have e2:af (2*(k:ℝ))=af k*af k:=by
    rw[<- bs]; ring_nf
   rw[e2,hD]
   nlinarith[bx (k:ℝ)]
  have hD0:0<=D:=by rw[hD]; nlinarith
  calc (1-1/(k:ℝ))^(2*k^2)*D<=af (-(2*(k:ℝ)))*af (2*(k:ℝ)):=
        a8 h2 h3 hD0 (bx _).le
   _=1:=by rw[<- bs]; simp
 obtain ⟨x9,hJ⟩:=aiu k hk τ
 refine ⟨k*(τ+1),yo k τ,by nlinarith, ?_,x9, ?_,fun P hP=>?_⟩
 ·have:k*(τ+1)<=k*(3*k^2+1):=fu _ (by omega)
  nlinarith
 ·
  have hCs:=auy k hk τ
  set n:=k*(τ+2) with hn
  have xb:1<=n:=by nlinarith
  have hnk:(n:ℝ)<=5*(k:ℝ)^3:=by
   have:n<=k*(3*k^2+2):=fu _ (by omega)
   have h':(n:ℝ)<=(k:ℝ)*(3*(k:ℝ)^2+2):=by exact_mod_cast this
   nlinarith
  have a53:(τ:ℝ)<=3*(k:ℝ)^2:=by exact_mod_cast a1n
  have hB1:=aef xb
  have tj:0<(4*Bn n)^τ*((k.factorial:ℝ)+1):=by positivity
  have aej:aa (yo k τ+1)<=aa ((4*Bn n)^τ*((k.factorial:ℝ)+1)):=
   a5 (by linarith) hCs
  rw[ca (by positivity) (by positivity),cq] at aej
  have a1o:aa (4*Bn n)<=3+20000*(k:ℝ)^12:=by
   rw[ca (by norm_num) (by linarith),Bn,cq]
   have h4:aa 4<=3:=by
    have:=bz (show (0:ℝ)<4 by norm_num); linarith
   have h4n:aa ((4*n:ℕ):ℝ)<=4*(n:ℝ):=by
    have:=bz (show (0:ℝ)<((4*n:ℕ):ℝ) by
     exact_mod_cast (by omega:0<4*n))
    push_cast at this ⊢; linarith
   have t6:(0:ℝ)<=n:=av _
   have hn4:(n:ℝ)^4<=(5*(k:ℝ)^3)^4:=aj t6 hnk 4
   push_cast
   have:((8*n^3:ℕ):ℝ)*aa ((4*n:ℕ):ℝ)<=32*(n:ℝ)^4:=by
    push_cast
    have a54:aa (4*(n:ℝ))<=4*(n:ℝ):=by push_cast at h4n; exact h4n
    have:=ab a54 (show (0:ℝ)<=8*(n:ℝ)^3 by positivity)
    nlinarith
   push_cast at this
   nlinarith
  have bdd:aa ((k.factorial:ℝ)+1)<=1+(k:ℝ)^2:=by
   have hf:((k.factorial:ℝ)+1)<=2*(k:ℝ)^k:=by
    have h1:(k.factorial:ℝ)<=(k:ℝ)^k:=by exact_mod_cast nq k
    have h2:(1:ℝ)<=(k:ℝ)^k:=dx x1
    linarith
   have hl:=a5 (by positivity) hf
   rw[ca (by norm_num) (by positivity),cq] at hl
   have h2:aa 2<=1:=by
    have:=bz (show (0:ℝ)<2 by norm_num); linarith
   have hk':aa (k:ℝ)<=k:=by
    have:=bz (show (0:ℝ)<k by linarith); linarith
   have:(k:ℝ)*aa k<=(k:ℝ)*k:=ab hk' (by linarith)
   nlinarith
  have ash:(k:ℝ)^2<=(k:ℝ)^14:=fy x1 (by norm_num)
  have bbk:(τ:ℝ)*aa (4*Bn n)<=3*(k:ℝ)^2*(3+20000*(k:ℝ)^12):=by
   have hl0:0<=aa (4*Bn n):=bd (by linarith)
   exact a8 a53 a1o hl0 (by positivity)
  have e:3*(k:ℝ)^2*(3+20000*(k:ℝ)^12)=9*(k:ℝ)^2+60000*(k:ℝ)^14:=by
   ring
  nlinarith
 ·have hPr:(1:ℝ)<=P:=by exact_mod_cast hP
  refine (hJ P hP).trans (ab ?_ x9)
  apply al hPr
  linarith
lemma asi (x:ℝ):eR x=bt.ZD.ee x:=by
 unfold eR bt.ZD.ee
 rw[gx]
lemma ag7 (t:ℝ) {n:ℕ} (hn:1<=n):
  (n:ℂ)^(-((t:ℂ)*lu))=
   (starRingEnd ℂ) (bt.ZD.ee (bt.ZD.psi (t/(2*c2)) n)):=by
 rw[acz t hn,<- asi,<- aqz]
 congr 1
 unfold ψ bt.ZD.psi
 ring
theorem ald {t:ℝ} (ht:1024<=t) {N N':ℕ} (hN:1<=N) (hNt:(N:ℝ)<t)
  (hN':N'<=2*N):
  ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*lu))‖<=
   64*ak N*t^((1:ℝ)/5):=by
 have t8:0<t:=by linarith
 set τ:=t^((1:ℝ)/5) with u0
 have abk:τ^5=t:=by
  rw[u0,<- da,<- d7 t8.le]; norm_num
 have afh:4<=τ:=by
  have:(4:ℝ)=(1024:ℝ)^((1:ℝ)/5):=by
   rw[show (1024:ℝ)=4^(5:ℝ) by norm_num,<- d7 (by norm_num)]; norm_num
  rw[this,u0]
  exact dh (by norm_num) ht (by norm_num)
 have hR0:0<=64*ak N*τ:=by positivity
 rcases ig N' N with hle | v7
 ·rw[s0 (by omega)]
  simp only[k8,jw]
  exact hR0
 have a55:Ioc N N'=Icc (N+1) N':=by
  ext n; simp only[kq,ar]; omega
 rw[a55]
 have a1p:∑ n∈Icc (N+1) N',(n:ℂ)^(-((t:ℂ)*lu))=
   (starRingEnd ℂ) (∑ n∈Icc (N+1) N',bt.ZD.ee (bt.ZD.psi (τ^5/(2*c2)) n)):=by
  rw[m9]
  apply ai rfl
  intro n hn
  rw[ar] at hn
  rw[abk,ag7 t (by omega)]
 rw[a1p,d4]
 have hb:=bt.ZD.abj afh (P:=N+1) (m:=N') (by omega) (by omega) (by omega)
  (by
   have h2:τ^10=t^2:=by rw[show τ^10=(τ^5)^2 by ring,abk]
   rw[h2]; push_cast; nlinarith)
 have hN1:(1:ℝ)<=N:=by exact_mod_cast hN
 have hP:(((N+1:ℕ):ℝ))<=2*N:=by push_cast; linarith
 have zr:‖∑ n∈Icc (N+1) N',bt.ZD.ee (bt.ZD.psi (τ^5/(2*c2)) n)‖^2<=
   (64*ak N*τ)^2:=by
  refine hb.trans ?_
  have hs:ak N^2=N:=ly (by linarith)
  have:(64*ak N*τ)^2=4096*N*τ^2:=by rw[i5,i5,hs]; ring
  rw[this]
  have be4:0<=τ^2:=by positivity
  nlinarith
 by_contra aor
 push_neg at aor
 have h0:=aw (∑ n∈Icc (N+1) N',bt.ZD.ee (bt.ZD.psi (τ^5/(2*c2)) n))
 nlinarith
theorem a56 (t:ℝ) (k M N N':ℕ) (hM:1<=M) (hN':N'<=2*N) (hMN:2*(M:ℝ)^2<=N):
  ‖∑ n∈Ioc N N',eR (ψ t n)‖<=
   (∑ n∈Ioc N N',∑ m₁∈Icc (1:ℤ) M,
    ‖W k (Icc 1 M) (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
   N*(2*|t| *((M:ℝ)^2/N)^(k+1))+2*(M:ℝ)^2:=by
 classical
 set X:=Icc (1:ℤ) M with hX
 set S:=∑ n∈Ioc N N',eR (ψ t n) with hS
 have xi:(0:ℝ)<M:=by exact_mod_cast hM
 have hN0:(0:ℝ)<N:=by nlinarith
 have ag8:X.card=M:=by rw[hX,ky]; simp
 have agh:((Ioc N N').card:ℝ)<=N:=by
  rw[rz]; exact_mod_cast (by omega:N'-N<=N)
 have u3:∀ m∈X,1<=m∧m<=M:=fun m hm=>by rw[hX,ar] at hm; exact hm
 have adh:∀ m₁∈X,∀ m₂∈X,
   ‖S-∑ n∈Ioc N N',eR (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))‖<=2*(M:ℝ)^2:=by
  intro m₁ h₁ m₂ h₂
  obtain ⟨a1,a2⟩:=u3 m₁ h₁
  obtain ⟨b1,b2⟩:=u3 m₂ h₂
  have hy0:0<=m₁*m₂:=by positivity
  have aq3:(((m₁*m₂).toNat:ℕ):ℝ)=(m₁:ℝ)*m₂:=by
   have:(((m₁*m₂).toNat:ℕ):ℤ)=m₁*m₂:=ll hy0
   exact_mod_cast this
  have h:=shift_le (fun n=>eR (ψ t n)) (fun n=>i6 (y6 _)) N N' (m₁*m₂).toNat
  have e:∀ n:ℕ,eR (ψ t ((n+(m₁*m₂).toNat:ℕ):ℝ))=
    eR (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=by
   intro n; push_cast; rw[aq3]
  simp only[e] at h
  refine h.trans ?_
  rw[aq3]
  have ha:(m₁:ℝ)<=M:=by exact_mod_cast a2
  have hb:(m₂:ℝ)<=M:=by exact_mod_cast b2
  have ha1:(1:ℝ)<=m₁:=by exact_mod_cast a1
  have hb1:(1:ℝ)<=m₂:=by exact_mod_cast b1
  have:(m₁:ℝ)*m₂<=(M:ℝ)^2:=by
   rw[sq]; exact a8 ha hb (by linarith) (by linarith)
  linarith
 have auz:((M:ℂ)^2)*S=
   ∑ m₁∈X,∑ m₂∈X,(S-∑ n∈Ioc N N',eR (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)))+
   ∑ n∈Ioc N N',∑ m₁∈X,∑ m₂∈X,eR (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=by
  have h1:∑ m₁∈X,∑ m₂∈X,∑ n∈Ioc N N',eR (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))=
    ∑ n∈Ioc N N',∑ m₁∈X,∑ m₂∈X,eR (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=by
   calc ∑ m₁∈X,∑ m₂∈X,∑ n∈Ioc N N',eR (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))
     = ∑ m₁∈X,∑ n∈Ioc N N',∑ m₂∈X,eR (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)):=
         ai rfl (fun m₁ _=>d0)
    _=_:=d0
  rw[<- h1]
  simp only[dn,a9,ag8,cp]
  ring
 have hE:∀ n∈Ioc N N',‖∑ m₁∈X,∑ m₂∈X,eR (ψ t ((n:ℝ)+(m₁:ℝ)*m₂))‖<=
   ∑ m₁∈X,‖W k X (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1))‖+
    (M:ℝ)^2*(2*|t| *((M:ℝ)^2/N)^(k+1)):=by
  intro n hn
  rw[kq] at hn
  have hnN:(N:ℝ)<n:=by exact_mod_cast hn.1
  have t6:(0:ℝ)<n:=by linarith
  refine (ai6 t k M t6 (by linarith)).trans ?_
  apply e8 le_rfl
  apply ab _ (by positivity)
  apply ab _ (by positivity)
  apply aj (by positivity)
  exact bb (by positivity) hN0 hnN.le
 have u5:(M:ℝ)^2*‖S‖<=(M:ℝ)^2*(2*(M:ℝ)^2)+
   ((∑ n∈Ioc N N',∑ m₁∈X,‖W k X (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1))‖)+
    N*((M:ℝ)^2*(2*|t| *((M:ℝ)^2/N)^(k+1)))):=by
  have hn:‖((M:ℂ)^2)*S‖=(M:ℝ)^2*‖S‖:=by
   rw[bo,la,gf]
  rw[<- hn,auz]
  refine (ds _ _).trans (e8 ?_ ?_)
  ·refine (c5 _ _).trans ?_
   calc ∑ m₁∈X,‖∑ m₂∈X,(S-∑ n∈Ioc N N',eR (ψ t ((n:ℝ)+(m₁:ℝ)*m₂)))‖
     <= ∑ m₁∈X,∑ a1m∈X,2*(M:ℝ)^2:=by
         apply ao
         intro m₁ h₁
         exact (c5 _ _).trans (ao fun m₂ h₂=>adh m₁ h₁ m₂ h₂)
    _ = (M:ℝ)^2*(2*(M:ℝ)^2):=by
        simp only[a9,ag8,cp]; ring
  ·refine (c5 _ _).trans ?_
   refine (ao hE).trans ?_
   rw[cu,a9,cp]
   apply e8 le_rfl
   apply ag agh (by positivity)
 have hM2:(0:ℝ)<(M:ℝ)^2:=by positivity
 have:‖S‖<=2*(M:ℝ)^2+((∑ n∈Ioc N N',∑ m₁∈X,
   ‖W k X (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
   N*(2*|t| *((M:ℝ)^2/N)^(k+1))):=by
  rw[<- mul_le_mul_iff_of_pos_left hM2]
  calc (M:ℝ)^2*‖S‖<=_:=u5
   _ = (M:ℝ)^2*(2*(M:ℝ)^2+((∑ n∈Ioc N N',∑ m₁∈X,
       ‖W k X (fun j=>vb t k n j*(m₁:ℝ)^(j.val+1))‖)/(M:ℝ)^2+
       N*(2*|t| *((M:ℝ)^2/N)^(k+1)))):=by
       field_simp
 linarith
theorem asj (s:ℕ) (hs:1<=s) (I:Finset ℕ) (X:Finset ℤ) (a:ℕ->ℤ->ℝ)
  (ha:∀ n m,0<=a n m) (Yb:ℝ) (hY:∀ n∈I,∑ m∈X,a n m^(2*s)<=Yb):
  (∑ n∈I,∑ m∈X,a n m)^(2*s)<=
   ((I.card:ℝ)*X.card)^(2*s-1)*((I.card:ℝ)*Yb):=by
 rw[<- Finset.sum_product']
 have hj:=q9 (s:=I ×ˢ X) (f:=fun p=>a p.1 p.2)
  (fun p _=>ha _ _) (2*s-1)
 rw[show 2*s-1+1=2*s by omega,iz] at hj
 push_cast at hj
 rcases (show (0:ℝ)<=(I.card:ℝ)*X.card by positivity).eq_or_lt with h0 | tj
 ·have hc:(I ×ˢ X).card=0:=by
   rw[iz]; exact_mod_cast h0.symm
  rw[n8.mp hc,k8,zero_pow (by omega)]
  rw[<- h0,zero_pow (by omega),zero_mul]
 rw[ay (fb tj _)] at hj
 have hsum:∑ p∈I ×ˢ X,a p.1 p.2^(2*s)<=(I.card:ℝ)*Yb:=by
  rw[ep]
  calc ∑ n∈I,∑ m∈X,a n m^(2*s)<=∑ _n∈I,Yb:=ao hY
   _=(I.card:ℝ)*Yb:=by rw[a9,cp]
 calc (∑ p∈I ×ˢ X,a p.1 p.2)^(2*s)<=
       (∑ p∈I ×ˢ X,a p.1 p.2^(2*s))*((I.card:ℝ)*X.card)^(2*s-1):=hj
  _ ≤ ((I.card:ℝ)*Yb)*((I.card:ℝ)*X.card)^(2*s-1):=
      ag hsum (by positivity)
  _=_:=by ring
lemma ay5 (k s M:ℕ) (hs:1<=s):
  ∀ q∈tc s (Icc (1:ℤ) M) ×ˢ tc s (Icc (1:ℤ) M),∀ j:Fin k,
   |Dd k s q j|<((s*M^(j.val+1):ℕ):ℤ):=by
 intro q hq j
 rw[bm] at hq
 have hb:∀ x∈tc s (Icc (1:ℤ) M),(s:ℤ)<=sig k s x j∧
   sig k s x j<=(s:ℤ)*(M:ℤ)^(j.val+1):=by
  intro x hx
  have hxi:∀ i,1<=x i∧x i<=M:=fun i=>by
   have:=td.mp hx i; rw[ar] at this; exact this
  unfold sig
  constructor
  ·calc (s:ℤ)=∑ _i:Fin s,(1:ℤ):=by simp
    _<=∑ i,x i^(j.val+1):=ao fun i _=>dx (hxi i).1
  ·calc ∑ i,x i^(j.val+1)<=∑ _i:Fin s,(M:ℤ)^(j.val+1):=
         ao fun i _=>aj (by linarith[(hxi i).1]) (hxi i).2 _
    _=(s:ℤ)*(M:ℤ)^(j.val+1):=by simp
 obtain ⟨h1,h2⟩:=hb q.1 hq.1
 obtain ⟨h3,h4⟩:=hb q.2 hq.2
 have hs':(1:ℤ)<=s:=by exact_mod_cast hs
 unfold Dd
 rw[rt,abs_lt]
 push_cast
 constructor <;> linarith
lemma alx (H:ℕ) (α:ℝ):
  ∑ g∈Ioo (-(H:ℤ)) H,wt H (α*g)<=4*(H:ℝ)^2:=by
 calc ∑ g∈Ioo (-(H:ℤ)) H,wt H (α*g)<=∑ _g∈Ioo (-(H:ℤ)) H,2*(H:ℝ):=
       ao fun g _=>ais _ _
  _=((2*H-1:ℕ):ℝ)*(2*H):=by rw[a9,aed,cp]
  _ ≤ (2*H)*(2*H):=by
      apply ag _ (by positivity)
      have:2*H-1<=2*H:=Nat.sub_le _ _
      exact_mod_cast this
  _=4*(H:ℝ)^2:=by ring
lemma ale (n:ℕ):∑ i∈range n,2*(i+1)=n*(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[dk,ih]; ring
lemma au0 (k s M:ℕ):
  ∏ j:Fin k,4*(((s*M^(j.val+1):ℕ):ℝ))^2=
   (4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)):=by
 have e:∀ j:Fin k,4*(((s*M^(j.val+1):ℕ):ℝ))^2=
   (4*(s:ℝ)^2)*(M:ℝ)^(2*(j.val+1)):=by
  intro j; push_cast; ring
 simp_rw[e]
 rw[my,mi,fp,i1,
  jr,i5,<- ox]
 congr 2
 rw[md (fun i=>2*(i+1)) k]
 exact ale k
theorem a1q (k s M:ℕ) (hs:1<=s) (hM:1<=M) (α:Fin k->ℝ) {C e:ℝ} (hC:0<=C)
  (hJ:(J k s (Icc (1:ℤ) M):ℝ)<=C*(M:ℝ)^e)
  (w3 w4:Fin k) (hj:w3≠w4) {g₁ g₂:ℝ} (ao1:0<=g₁) (ao2:0<=g₂)
  (ajh:∑ g∈Ioo (-((s*M^(w3.val+1):ℕ):ℤ)) ((s*M^(w3.val+1):ℕ):ℤ),
    wt ((s*M^(w3.val+1):ℕ):ℝ) (α w3*g)<=
    4*(((s*M^(w3.val+1):ℕ):ℝ))^2*g₁)
  (aji:∑ g∈Ioo (-((s*M^(w4.val+1):ℕ):ℤ)) ((s*M^(w4.val+1):ℕ):ℤ),
    wt ((s*M^(w4.val+1):ℕ):ℝ) (α w4*g)<=
    4*(((s*M^(w4.val+1):ℕ):ℝ))^2*g₂):
  (∑ m∈Icc (1:ℤ) M,‖W k (Icc 1 M) (fun j=>α j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s)<=
   (M:ℝ)^((((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e)*
    (C^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(g₁*g₂)):=by
 classical
 set Hb:Fin k->ℕ:=fun j=>s*M^(j.val+1) with hHb
 have hY:=asf k s hs (Icc (1:ℤ) M) α Hb (ay5 k s M hs)
 have aa0:((tc s (Icc (1:ℤ) M) ×ˢ tc s (Icc (1:ℤ) M)).card:ℝ)=(M:ℝ)^(2*s):=by
  rw[iz]
  have h1:=aca s M
  push_cast[h1]
  ring
 rw[aa0] at hY
 set G:Fin k->ℝ:=fun j=>(if j=w3 then g₁ else 1)*(if j=w4 then g₂ else 1) with hG
 have hFG:∀ j:Fin k,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g)<=
   4*((Hb j:ℕ):ℝ)^2*G j:=by
  intro j
  by_cases h1:j=w3
  ·subst h1
   simp only[hG,if_pos rfl,if_neg hj,di]
   exact ajh
  ·by_cases h2:j=w4
   ·subst h2
    simp only[hG,if_neg h1,if_pos rfl,iq]
    exact aji
   ·simp only[hG,if_neg h1,if_neg h2,di]
    exact alx _ _
 have ay7:∏ j,G j=g₁*g₂:=by
  rw[hG,my,r5,r5]
 have ai7:∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g)<=
   ((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(g₁*g₂):=by
  calc ∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g)
    <= ∏ j,(4*((Hb j:ℕ):ℝ)^2*G j):=by
        apply iy
        ·intro j _
         exact cj fun g _=>aba (av _) _
        ·intro j _; exact hFG j
   _=(∏ j:Fin k,4*((Hb j:ℕ):ℝ)^2)*∏ j,G j:=my
   _ = ((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(g₁*g₂):=by
       rw[ay7,hHb,au0]
 have xi:(0:ℝ)<M:=by exact_mod_cast hM
 have hJ0:(0:ℝ)<=J k s (Icc (1:ℤ) M):=av _
 have hJ2:((J k s (Icc (1:ℤ) M):ℝ))^2<=C^2*(M:ℝ)^(2*e):=by
  calc ((J k s (Icc (1:ℤ) M):ℝ))^2<=(C*(M:ℝ)^e)^2:=aj hJ0 hJ 2
   _ = C^2*(M:ℝ)^(2*e):=by
       rw[i5,<- da ((M:ℝ)^e) 2,<- d7 xi.le]
       push_cast; ring_nf
 have hP0:0<=∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g):=
  l1 fun j _=>cj fun g _=>aba (av _) _
 refine hY.trans ?_
 calc ((M:ℝ)^(2*s))^(2*s-1)*((J k s (Icc (1:ℤ) M):ℝ))^2*
       ∏ j,∑ g∈Ioo (-(Hb j:ℤ)) (Hb j),wt (Hb j) (α j*g)
   ≤ ((M:ℝ)^(2*s))^(2*s-1)*(C^2*(M:ℝ)^(2*e))*
       (((4:ℝ)^k*(s:ℝ)^(2*k)*(M:ℝ)^(k*(k+1)))*(g₁*g₂)):=by
       apply a8 (ab hJ2 (by positivity)) ai7 hP0 (by positivity)
  _ = (M:ℝ)^((((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e)*
        (C^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(g₁*g₂)):=by
      rw[c6 xi,da,oy,ox]
      ring
lemma au1 {t:ℝ} (ht:0<t) (k:ℕ) {n:ℝ} (hn:0<n) (j:Fin k):
  |vb t k n j|=t/(2*c2*((j.val:ℝ)+1)*n^(j.val+1)):=by
 unfold vb
 rw[abs_div,n4,j1,abs_pow,j1,abs_one,sf,di,
  a7 (by positivity:(0:ℝ)<t/(2*c2)),
  a7 (by positivity:(0:ℝ)<((j.val:ℝ)+1)*n^(j.val+1))]
 field_simp
lemma am1 (H:ℕ) {α B HB:ℝ} (ak7:α≠0) (hα:|α|<=1/2) (hH:1<=H*|α|)
  (hB:|α|<=B) (hHB:(H:ℝ)<=HB):
  ∑ g∈Ioo (-(H:ℤ)) H,wt H (α*g)<=4*(H:ℝ)^2*(25*B*(1+aa HB)):=by
 have h:=aqy α ak7 hα H hH
 have xw:0< |α|:=ue.mpr ak7
 have hH0:(0:ℝ)<H:=by
  by_contra h0; push_neg at h0
  have:(H:ℝ)=0:=le_antisymm h0 (av _)
  rw[this,zero_mul] at hH; linarith
 have hl:aa (1/|α|)<=aa HB:=by
  apply a5 (by positivity)
  rw[ay xw]
  nlinarith
 have vc:0<=aa (1/|α|):=bd (by rw[bl xw]; linarith)
 calc ∑ g∈Ioo (-(H:ℤ)) H,wt H (α*g)
   <= 100*(H:ℝ)^2*|α| *(1+aa (1/|α|)):=h
  _ ≤ 100*(H:ℝ)^2*B*(1+aa HB):=by
      apply a8 (ab hB (by positivity)) (by linarith)
       (by linarith) (by nlinarith)
  _=4*(H:ℝ)^2*(25*B*(1+aa HB)):=by ring
lemma ag9 {x:ℝ} (hx:0<=x):aa x<=2*ak x:=by
 have h:=np hx (show (0:ℝ)<1/2 by norm_num)
 rw[<- ft] at h
 linarith
lemma aha:(4:ℝ)<=af 2:=by
 have he:=i9
 have:af 2=af 1*af 1:=by rw[<- bs]; norm_num
 nlinarith
lemma afv {q:ℝ} (hq:1<=q):8*q<=af (3*q):=by
 have h1:af (3*q)=af q^3:=by
  rw[<- db]; norm_num
 have h2:1+q<=af q:=by have:=cw q; linarith
 have h3:(1+q)^3<=af q^3:=aj (by linarith) h2 3
 have h4:0<=q^2+4*q-1:=by nlinarith
 have h5:=b7 (oa.mpr hq) h4
 have h6:(1+q)^3-8*q=(q-1)*(q^2+4*q-1):=by ring
 linarith
lemma ahb {t L u x:ℝ} {N M s k n:ℕ} (j:Fin k) (t8:0<t) (vc:0<L)
  (t7:(0:ℝ)<N) (aaa:(N:ℝ)=af L) (ac0:t=af (u*L))
  (hxe:x=af (49/100*L)) (hx2:2<=x) (ao3:x/2<=M) (aar:(1:ℝ)<=s)
  (hnR:(N:ℝ)<n) (ao4:(n:ℝ)<=2*N) (hu2:20/9<=u)
  (hqu:u<=(j.val:ℝ)+1) (a57:(j.val:ℝ)+1<=u+2)
  (hqL:5*((j.val:ℝ)+1)<=6/1000*L):
  vb t k n j≠0∧|vb t k n j|<=1/2∧
   1<=((s*M^(j.val+1):ℕ):ℝ)*|vb t k n j|∧
   |vb t k n j|<=t/(N:ℝ)^(j.val+1):=by
 have t6:(0:ℝ)<n:=by linarith
 have xj:=au1 t8 k t6 j
 set q:=j.val+1 with a1r
 have hqR:(q:ℝ)=(j.val:ℝ)+1:=by rw[a1r]; push_cast; ring
 have hpi:=du
 have hq1:(1:ℝ)<=(j.val:ℝ)+1:=by have:=av (α:=ℝ) j.val; linarith
 have hc1:2<=2*c2*((j.val:ℝ)+1):=by nlinarith[jq]
 have a58:(N:ℝ)^q<=(n:ℝ)^q:=aj t7.le hnR.le q
 have ay8:(0:ℝ)<(n:ℝ)^q:=fb t6 q
 have xo:(n:ℝ)^q<=2*c2*((j.val:ℝ)+1)*(n:ℝ)^q:=by
  have:=ag hc1 ay8.le
  linarith
 have htq:t<=(N:ℝ)^q:=by
  rw[ac0,aaa,<- db]
  apply b4.mpr
  rw[hqR]
  exact ag hqu vc.le
 have au2:|vb t k n j|<=t/(N:ℝ)^q:=by
  rw[xj]
  apply bb t8.le (by positivity)
  exact a58.trans xo
 refine ⟨?_, ?_, ?_,au2⟩
 ·intro h0
  have h1:|vb t k n j|=0:=by rw[h0,abs_zero]
  rw[xj] at h1
  have:0<t/(2*c2*((j.val:ℝ)+1)*(n:ℝ)^q):=by positivity
  linarith
 ·rw[xj,ay (by positivity)]
  have:=ag hc1 ay8.le
  linarith
 ·rw[xj]
  have hMq:(x/2)^q<=(M:ℝ)^q:=aj (by linarith) ao3 q
  have hnq:(n:ℝ)^q<=(2*N)^q:=aj t6.le ao4 q
  have ay9:(0:ℝ)<2^q:=by positivity
  have h4q:(2:ℝ)^q*2^q<=af ((q:ℝ)*2):=by
   rw[<- i5,db]
   exact aj (by norm_num) (by norm_num; exact aha) q
  have a59:2*c2*((j.val:ℝ)+1)<=af (3*q):=by
   have h1:2*c2*((j.val:ℝ)+1)<=8*(q:ℝ):=by
    rw[hqR]; nlinarith[j3]
   exact h1.trans (afv (by rw[hqR]; exact hq1))
  have xm:3*(q:ℝ)+(q:ℝ)*2+q*L<=u*L+q*(49/100*L):=by
   rw[hqR]
   have h1:=ag a57 vc.le
   have h2:=ag hu2 vc.le
   nlinarith
  have abd:2*c2*((j.val:ℝ)+1)*(2*(N:ℝ))^q<=t *(x/2)^q:=by
   have e1:(2*(N:ℝ))^q=2^q*af (q*L):=by
    rw[i5,aaa,<- db]
   have e2:(x/2)^q=af (q*(49/100*L))/2^q:=by
    rw[l8,hxe,<- db]
   rw[e1,e2,ac0,rp,bl ay9]
   calc 2*c2*((j.val:ℝ)+1)*(2^q*af (q*L))*2^q
     = (2*c2*((j.val:ℝ)+1))*af (q*L)*(2^q*2^q):=by ring
    _ ≤ af (3*q)*af (q*L)*af ((q:ℝ)*2):=by
        apply a8 (ag a59 (bx _).le) h4q
         (by positivity) (by positivity)
    _ = af (3*q+(q:ℝ)*2+q*L):=by
        rw[<- bs,<- bs]; ring_nf
    _<=af (u*L+q*(49/100*L)):=b4.mpr (by linarith)
    _=af (u*L)*af (q*(49/100*L)):=bs _ _
  have bde:2*c2*((j.val:ℝ)+1)*(n:ℝ)^q<=t *(M:ℝ)^q:=by
   calc 2*c2*((j.val:ℝ)+1)*(n:ℝ)^q
     <= 2*c2*((j.val:ℝ)+1)*(2*(N:ℝ))^q:=
         ab hnq (by positivity)
    _<=t *(x/2)^q:=abd
    _<=t *(M:ℝ)^q:=ab hMq t8.le
  rw[rp,bl (by positivity),iq]
  push_cast
  have a6a:0<=(M:ℝ)^q:=by positivity
  have:t *(M:ℝ)^q<=(s:ℝ)*(M:ℝ)^q*t:=by
   have:=ag aar (b7 a6a t8.le)
   linarith
  linarith
theorem aly {t:ℝ} {N N':ℕ} (hN2:2<=N) (hNt:(N:ℝ)<t) (hN':N'<=2*N)
  (vu:aa N/aa t<=9/20)
  (hL:10^50*(aa t/aa N)^14<=aa N):
  ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*lu))‖<=
   (N:ℝ)^(1-(1/10^18)*(aa N/aa t)^6):=by
 classical
 have hNR:(2:ℝ)<=N:=by exact_mod_cast hN2
 have t7:(0:ℝ)<N:=by linarith
 have t8:0<t:=by linarith
 set L:=aa N with acu
 set T:=aa t with ace
 have vc:0<L:=eo (by linarith)
 have hLT:L<T:=Real.log_lt_log t7 hNt
 have ua:0<T:=by linarith
 set u:=T/L with hu
 have x8:1<=u:=by rw[hu,bl vc]; linarith
 have hu2:20/9<=u:=by
  rw[hu,bl vc]
  have:=vu; rw[ay ua] at this; linarith
 have a1s:L/T=1/u:=by rw[hu]; field_simp
 have be5:1<=u^14:=dx x8
 have a6b:(10:ℝ)^50<=L:=br (by linarith) hL
 have aem:∀ a:ℝ,(N:ℝ)^a=af (a*L):=by
  intro a; rw[c9 t7,gx]
 have ac0:t=af (u*L):=by
  rw[hu,qc _ vc.ne',ace,fl t8]
 have aaa:(N:ℝ)=af L:=by rw[acu,fl t7]
 set k:ℕ:=⌈50*u⌉₊+100 with hk
 have hk2:2<=k:=by omega
 have a6c:50*u+100<=(k:ℝ):=by
  rw[hk]; push_cast; linarith[f9 (50*u)]
 have aza:(k:ℝ)<=150*u:=by
  rw[hk]; push_cast
  have:=ef (show 0<=50*u by linarith)
  linarith
 have x1:(1:ℝ)<=k:=by linarith
 have hLk:10^19*(k:ℝ)^14<=L:=by
  have h1:(k:ℝ)^14<=(150*u)^14:=aj (by linarith) aza 14
  have h2:(150*u)^14=150^14*u^14:=by ring
  have h3:(10:ℝ)^19*150^14<=10^50:=by norm_num
  have h4:=ag h3 (show (0:ℝ)<=u^14 by positivity)
  have h5:=ab h1 (show (0:ℝ)<=10^19 by norm_num)
  rw[h2] at h5
  linarith
 have ash:(k:ℝ)<=(k:ℝ)^14:=by
  calc (k:ℝ)=(k:ℝ)^1:=(pow_one _).symm
   _<=(k:ℝ)^14:=fy x1 (by norm_num)
 obtain ⟨s,C,uu,hs4,x9,a1t,hJ⟩:=alc k hk2
 have aar:(1:ℝ)<=s:=by exact_mod_cast uu
 have asl:(s:ℝ)<=4*(k:ℝ)^3:=by exact_mod_cast hs4
 set x:=(N:ℝ)^((49:ℝ)/100) with hx
 have hxe:x=af (49/100*L):=aem _
 have hx2:2<=x:=by
  rw[hxe]; have:=cw (49/100*L); linarith
 set M:ℕ:=⌊x⌋₊ with hM
 have anp:(M:ℝ)<=x:=ju (by linarith)
 have ao3:x/2<=M:=by
  have:=g8 x
  rw[<- hM] at this
  linarith
 have asm:(1:ℝ)<=M:=by linarith
 have w6:1<=M:=by exact_mod_cast asm
 have xi:(0:ℝ)<M:=by linarith
 have anq:aa M<=49/100*L:=by
  have:=a5 xi anp
  rwa[hxe,kt] at this
 have hM2:(M:ℝ)^2<=af (98/100*L):=by
  calc (M:ℝ)^2<=x^2:=aj (by linarith) anp 2
   _=af (98/100*L):=by rw[hxe,<- db]; congr 1; push_cast; ring
 have hMN:2*(M:ℝ)^2<=N:=by
  rw[aaa]
  have h1:af L=af (98/100*L)*af (2/100*L):=by
   rw[<- bs]; ring_nf
  have h2:2<=af (2/100*L):=by
   have:=cw (2/100*L); linarith
  rw[h1]
  have:=ab h2 (bx (98/100*L)).le
  linarith
 set p₀:ℕ:=⌈u⌉₊ with bdf
 have alf:u<=p₀:=f9 u
 have am2:(p₀:ℝ)<u+1:=ef (by linarith)
 have bbt:2<=p₀:=by
  have:(2:ℝ)<p₀:=by linarith
  exact_mod_cast this.le
 have azc:p₀+1<k:=by
  have:((p₀+1:ℕ):ℝ)<k:=by push_cast; linarith
  exact_mod_cast this
 set w3:Fin k:=⟨p₀-1,by omega⟩ with at8
 set w4:Fin k:=⟨p₀,by omega⟩ with at9
 have hj:w3≠w4:=by
  intro h; have:=dy Fin.val h; simp[at8,at9] at this; omega
 have aua:w3.val+1=p₀:=by simp[at8]; omega
 have aub:w4.val+1=p₀+1:=by simp[at9]
 have alg:(w3.val:ℝ)+1=p₀:=by exact_mod_cast aua
 have alh:(w4.val:ℝ)+1=p₀+1:=by exact_mod_cast aub
 have aq4:5*((p₀:ℝ)+1)<=6/1000*L:=by
  have:(p₀:ℝ)+1<=k:=by
   have:((p₀+1:ℕ):ℝ)<=k:=by exact_mod_cast azc.le
   push_cast at this; exact this
  linarith
 set Λ:=1+aa (((s*M^k:ℕ):ℝ)) with hΛ
 have a6d:(1:ℝ)<=((s*M^k:ℕ):ℝ):=by
  push_cast; exact qm aar (dx asm)
 have azd:1<=Λ:=by have:=bd a6d; linarith
 have a1u:Λ<=(k:ℝ)*L:=by
  rw[hΛ]
  push_cast
  rw[ca (by linarith) (by positivity),cq]
  have h1:aa s<=s:=by
   have:=bz (show (0:ℝ)<s by linarith); linarith
  have h2:(k:ℝ)*aa M<=(k:ℝ)*(49/100*L):=
   ab anq (by linarith)
  have be6:(k:ℝ)^3<=(k:ℝ)^15:=fy x1 (by norm_num)
  have bdg:(1:ℝ)<=(k:ℝ)^15:=dx x1
  have hkL:=ab hLk (show (0:ℝ)<=k by linarith)
  have e:(k:ℝ)*(10^19*(k:ℝ)^14)=10^19*(k:ℝ)^15:=by ring
  rw[e] at hkL
  linarith
 have aze:((s*M^(w3.val+1):ℕ):ℝ)<=((s*M^k:ℕ):ℝ)∧
   ((s*M^(w4.val+1):ℕ):ℝ)<=((s*M^k:ℕ):ℝ):=by
  constructor <;> push_cast <;> apply ab _ (by linarith) <;>
   apply fy asm <;> omega
 have hNq:t<=(N:ℝ)^p₀:=by
  rw[ac0,aaa,<- db]
  apply b4.mpr
  exact ag alf vc.le
 set X:=Icc (1:ℤ) M with hX
 set g₁:ℝ:=25*1*Λ with ao1
 set g₂:ℝ:=25*(1/(N:ℝ))*Λ with ao2
 set e:ℝ:=2*(s:ℝ)-k*(k+1)/2+1 with he
 set EM:ℝ:=(((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)+2*e with hEM
 have a6e:EM=4*(s:ℝ)^2+2*s+2:=by
  rw[hEM,he]
  have:(((2*s)*(2*s-1)+k*(k+1):ℕ):ℝ)=
    2*(s:ℝ)*(2*s-1)+k*(k+1):=by
   rw[Nat.cast_add,pb,il (by omega)]; push_cast; ring
  rw[this]; ring
 set Q:ℝ:=(C+1)^2*((4:ℝ)^k*(s:ℝ)^(2*k))*(g₁*g₂) with hQ
 have azf:0<Λ:=by linarith only[azd]
 have hC1:0<C+1:=by linarith only[x9]
 have ahc:0<g₁:=by rw[ao1]; positivity
 have ahd:0<g₂:=by rw[ao2]; positivity
 have hA1:0<(C+1)^2:=fb hC1 2
 have hA2:(0:ℝ)<(4:ℝ)^k:=by positivity
 have hA3:(0:ℝ)<(s:ℝ)^(2*k):=fb (by linarith only[aar]) _
 have hQ0:0<Q:=by rw[hQ]; exact ji (ji hA1 (ji hA2 hA3)) (ji ahc ahd)
 set δ:ℝ:=1/(400*(s:ℝ)^2) with uf
 have a6f:aa g₁=aa 25+aa Λ:=by
  rw[show g₁=25*Λ by rw[ao1]; ring,ca (by norm_num) azf.ne']
 have a6g:aa g₂=aa 25+aa Λ-L:=by
  rw[show g₂=25*Λ/N by rw[ao2]; ring,ik (by positivity) t7.ne',
   ca (by norm_num) azf.ne',acu]
 have a1v:aa Q=2*aa (C+1)+k*aa 4+2*k*aa s+
   2*aa 25+2*aa Λ-L:=by
  rw[hQ,ca (ji hA1 (ji hA2 hA3)).ne' (ji ahc ahd).ne',
   ca hA1.ne' (ji hA2 hA3).ne',ca hA2.ne' hA3.ne',
   ca ahc.ne' ahd.ne',a6f,a6g,cq,cq,cq]
  push_cast; ring
 have abd:2*aa M+aa Q+L/100+4*(s:ℝ)^2*aa 3<=0:=by
  rw[a1v]
  have l4:aa 4<=3:=by
   have:=bz (show (0:ℝ)<4 by norm_num); linarith only[this]
  have l3:aa 3<=2:=by
   have:=bz (show (0:ℝ)<3 by norm_num); linarith only[this]
  have l25:aa 25<=24:=by
   have:=bz (show (0:ℝ)<25 by norm_num); linarith only[this]
  have ls:aa s<=4*(k:ℝ)^3:=by
   have:=bz (show (0:ℝ)<s by linarith only[aar])
   linarith only[this,asl]
  have lΛ:aa Λ<=L/1000:=by
   refine (ag9 (by linarith only[azd])).trans ?_
   have h1:Λ<=((L/2000)^2):=by
    have a6h:(k:ℝ)<=L/(4*10^6):=by
     rw[bl (by norm_num)]; linarith only[hLk,ash,x1]
    have h2:=ag a6h vc.le
    have e:L/(4*10^6)*L=(L/2000)^2:=by ring
    linarith only[h2,e,a1u]
   have h2:=dg h1
   rw[fk (by linarith only[vc])] at h2
   linarith only[h2]
  have hk4:(k:ℝ)^4<=(k:ℝ)^14:=fy x1 (by norm_num)
  have hk6:(k:ℝ)^6<=(k:ℝ)^14:=fy x1 (by norm_num)
  have hs2:(s:ℝ)^2<=16*(k:ℝ)^6:=by
   have:=aj (by linarith only[aar]) asl 2
   have e:(4*(k:ℝ)^3)^2=16*(k:ℝ)^6:=by ring
   linarith only[this,e]
  have hks:(k:ℝ)*aa s<=(k:ℝ)*(4*(k:ℝ)^3):=
   ab ls (by linarith only[x1])
  have a6i:=bd (show (1:ℝ)<=3 by norm_num)
  have a1w:(s:ℝ)^2*aa 3<=16*(k:ℝ)^6*2:=
   a8 hs2 l3 a6i (by positivity)
  have a6j:(k:ℝ)*aa 4<=(k:ℝ)*3:=
   ab l4 (by linarith only[x1])
  have a6k:(k:ℝ)*(4*(k:ℝ)^3)=4*(k:ℝ)^4:=by ring
  linarith only[a1t,a6j,hks,a6k,l25,lΛ,a1w,hk4,hk6,ash,x1,hLk,anq,vc]
 have ahu:0<δ:=by rw[uf]; positivity
 have a6l:δ<=1/400:=by
  rw[uf,ax (by positivity) (by norm_num)]
  have:=dx (n:=2) aar
  linarith only[this]
 have a6m:(N:ℝ)*(2*|t| *((M:ℝ)^2/N)^(k+1))<=2:=by
  have h1:(M:ℝ)^2/N<=af (-(2/100*L)):=by
   rw[ay t7,aaa,<- bs]
   refine hM2.trans (i6 ?_)
   congr 1; ring
  have h2:((M:ℝ)^2/N)^(k+1)<=af (-(2/100*L))^(k+1):=
   aj (by positivity) h1 _
  rw[<- db] at h2
  rw[a7 t8]
  have h3:(N:ℝ)*t *af (((k+1:ℕ):ℝ)*-(2/100*L))<=1:=by
   rw[aaa,ac0,<- bs,<- bs]
   apply jt.mpr
   push_cast
   have:=ag a6c vc.le
   linarith only[this,vc]
  calc (N:ℝ)*(2*t *((M:ℝ)^2/N)^(k+1))
    <= (N:ℝ)*(2*t *af (((k+1:ℕ):ℝ)*-(2/100*L))):=by
        apply ab _ t7.le
        exact ab h2 (by positivity)
   _=2*((N:ℝ)*t *af (((k+1:ℕ):ℝ)*-(2/100*L))):=by ring
   _<=2:=by linarith only[h3]
 have au3:2+2*(M:ℝ)^2<=2/3*af ((1-δ)*L):=by
  have h1:af ((1-δ)*L)>=af (98/100*L)*10:=by
   have h2:(1-δ)*L>=98/100*L+175/10000*L:=by
    have:=ag a6l vc.le
    linarith only[this]
   have h3:af (175/10000*L)>=10:=by
    have:=cw (175/10000*L); linarith only[this,a6b]
   calc af ((1-δ)*L)>=af (98/100*L+175/10000*L):=
         b4.mpr h2
    _=af (98/100*L)*af (175/10000*L):=bs _ _
    _ ≥ af (98/100*L)*10:=
        ab h3 (bx _).le
  have h4:1<=af (98/100*L):=qe (by positivity)
  linarith only[h1,h4,hM2]
 have a6n:(1/10^18)*(aa N/aa t)^6<=δ:=by
  rw[<- acu,<- ace,a1s,uf,one_div_pow,one_div_mul_one_div]
  have hs2:(s:ℝ)^2<=16*150^6*u^6:=by
   have h1:(s:ℝ)<=4*(150*u)^3:=
    asl.trans (ab
     (aj (by linarith only[x1]) aza 3) (by norm_num))
   have h2:=aj (by linarith only[aar]) h1 2
   have e:(4*(150*u)^3)^2=16*150^6*u^6:=by ring
   linarith only[h2,e]
  apply dr (by positivity)
  have h3:(400:ℝ)*(16*150^6)<=10^18:=by norm_num
  have h4:=ag h3 (show (0:ℝ)<=u^6 by positivity)
  linarith only[h4,hs2]
 have uq:af ((1-δ)*L)<=
   (N:ℝ)^(1-(1/10^18)*(aa N/aa t)^6):=by
  rw[aem]
  apply b4.mpr
  have:=ag a6n vc.le
  linarith only[this]
 have hJM:(J k s (Icc (1:ℤ) M):ℝ)<=(C+1)*(M:ℝ)^e:=by
  have h1:=hJ M w6
  have hMe:0<=(M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=ei xi.le _
  rw[he]
  have e2:(C+1)*(M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1)=
    C*(M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1)+
     (M:ℝ)^(2*(s:ℝ)-k*(k+1)/2+1):=by ring
  linarith only[h1,hMe,e2]
 have hYn:∀ n∈Ioc N N',
   (∑ m∈X,‖W k X (fun j=>vb t k n j*(m:ℝ)^(j.val+1))‖^(2*s))^(2*s)<=
    (M:ℝ)^EM*Q:=by
  intro n hn
  rw[kq] at hn
  have hnR:(N:ℝ)<n:=by exact_mod_cast hn.1
  have ao4:(n:ℝ)<=2*N:=by exact_mod_cast (br hn.2 hN')
  obtain ⟨a0,a1,a2,a3⟩:=ahb (s:=s) (M:=M) w3 t8 vc t7 aaa ac0 hxe hx2
   ao3 aar hnR ao4 hu2 (by rw[alg]; exact alf) (by rw[alg]; linarith only[am2])
   (by rw[alg]; linarith only[aq4])
  obtain ⟨b0,b1,b2,b3⟩:=ahb (s:=s) (M:=M) w4 t8 vc t7 aaa ac0 hxe hx2
   ao3 aar hnR ao4 hu2 (by rw[alh]; linarith only[alf]) (by rw[alh]; linarith only[am2])
   (by rw[alh]; exact aq4)
  have hB1:|vb t k n w3|<=1:=by
   refine a3.trans ?_
   rw[dw (by positivity),aua]
   exact hNq
  have hB2:|vb t k n w4|<=1/(N:ℝ):=by
   refine b3.trans ?_
   rw[aub,ob,ax (by positivity) t7,iq]
   exact ag hNq t7.le
  have ajh:=am1 (s*M^(w3.val+1)) a0 a1 a2 hB1 aze.1
  have aji:=am1 (s*M^(w4.val+1)) b0 b1 b2 hB2 aze.2
  rw[<- hΛ] at ajh aji
  exact a1q k s M uu w6 (vb t k n) hC1.le hJM w3 w4 hj ahc.le ahd.le ajh aji
 set Yb:ℝ:=af ((EM*aa M+aa Q)/(2*s)) with hYb
 have azg:aa ((M:ℝ)^EM*Q)=EM*aa M+aa Q:=by
  rw[ca (dc xi _).ne' hQ0.ne',oj xi]
 have a6o:∀ n∈Ioc N N',
   ∑ m∈X,‖W k X (fun j=>vb t k n j*(m:ℝ)^(j.val+1))‖^(2*s)<=Yb:=by
  intro n hn
  set Yv:=∑ m∈X,‖W k X (fun j=>vb t k n j*(m:ℝ)^(j.val+1))‖^(2*s) with hYv
  have a6p:0<=Yv:=cj fun _ _=>by positivity
  rcases a6p.eq_or_lt with h0 | tj
  ·rw[<- h0]; exact (bx _).le
  ·have h1:=a5 (fb tj _) (hYn n hn)
   rw[cq,azg] at h1
   have h2:aa Yv<=(EM*aa M+aa Q)/(2*s):=by
    rw[bl (by positivity)]; push_cast at h1; linarith only[h1]
   calc Yv=af (aa Yv):=(fl tj).symm
    _<=Yb:=b4.mpr h2
 set Z:=∑ n∈Ioc N N',∑ m∈X,‖W k X (fun j=>vb t k n j*(m:ℝ)^(j.val+1))‖ with hZ
 have a1x:=asj s uu (Ioc N N') X
  (fun n m=>‖W k X (fun j=>vb t k n j*(m:ℝ)^(j.val+1))‖) (fun _ _=>aw _)
  Yb a6o
 have aq5:((Ioc N N').card:ℝ)<=N:=by
  rw[rz]; exact_mod_cast (by omega:N'-N<=N)
 have ag8:(X.card:ℝ)=M:=by rw[hX,ky]; simp
 have azh:Z^(2*s)<=((N:ℝ)*M)^(2*s-1)*((N:ℝ)*Yb):=by
  refine a1x.trans ?_
  rw[ag8]
  apply a8 (aj (b7 (av _) xi.le)
   (ag aq5 xi.le) _)
   (ag aq5 (bx _).le)
   (b7 (av _) (bx _).le)
   (k0 (b7 t7.le xi.le) _)
 have a6q:Z<=af ((1-δ)*L+2*aa M-aa 3):=by
  have hZ0:0<=Z:=cj fun _ _=>cj fun _ _=>aw _
  rcases hZ0.eq_or_lt with h0 | tj
  ·rw[<- h0]; exact (bx _).le
  have h1:=a5 (fb tj _) azh
  rw[cq,ca (by positivity) (by positivity),cq,
   ca t7.ne' xi.ne',ca t7.ne' (bx _).ne',
   kt,<- acu] at h1
  have xc:(0:ℝ)<s:=by linarith only[aar]
  have azi:(1-δ)*L+2*aa M-aa 3-
    (((2*s-1:ℕ):ℝ)*(L+aa M)+(L+(EM*aa M+aa Q)/(2*s)))/
     ((2*s:ℕ):ℝ)=
    -(2*aa M+aa Q+L/100+4*(s:ℝ)^2*aa 3)/
     (4*(s:ℝ)^2):=by
   rw[a6e,uf,il (by omega)]
   push_cast
   field_simp
   ring
  have hdiv:0<=-(2*aa M+aa Q+L/100+4*(s:ℝ)^2*aa 3)/
    (4*(s:ℝ)^2):=fe (by linarith only[abd]) (by positivity)
  have h2:aa Z<=(((2*s-1:ℕ):ℝ)*(L+aa M)+
    (L+(EM*aa M+aa Q)/(2*s)))/((2*s:ℕ):ℝ):=by
   rw[bl (by positivity)]
   push_cast at h1 ⊢
   linarith only[h1]
  have a1y:aa Z<=(1-δ)*L+2*aa M-aa 3:=by
   linarith only[h2,azi,hdiv]
  calc Z=af (aa Z):=(fl tj).symm
   _<=_:=b4.mpr a1y
 have hS:=a56 t k M N N' w6 hN' hMN
 have a6r:∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*lu))=∑ n∈Ioc N N',eR (ψ t n):=by
  apply ai rfl
  intro n hn
  rw[kq] at hn
  exact acz t (by omega)
 rw[a6r]
 have hZM:Z/(M:ℝ)^2<=af ((1-δ)*L)/3:=by
  rw[ay (by positivity)]
  refine a6q.trans (i6 ?_)
  rw[Real.exp_sub,bs,fl (by norm_num:(0:ℝ)<3),
   show 2*aa M=aa ((M:ℝ)^2) by rw[cq]; push_cast; ring,
   fl (by positivity)]
  ring
 linarith only[hS,hZM,a6m,au3,uq]
lemma afw (t:ℝ) (N N':ℕ) (hN':N'<=2*N):
  ‖∑ n∈Ioc N N',(n:ℂ)^(-((t:ℂ)*lu))‖<=N:=by
 refine (c5 _ _).trans ?_
 have h:∀ n∈Ioc N N',‖(n:ℂ)^(-((t:ℂ)*lu))‖=1:=by
  intro n hn
  rw[kq] at hn
  rw[acz t (by omega),y6]
 rw[ai rfl h,a9,cp,di,rz]
 exact_mod_cast (by omega:N'-N<=N)
theorem aq6:bt.ar8.ES 6 14:=by
 refine ⟨1/10^18,by positivity,10^50,⌈af 2000⌉₊,0,fun t _ N N' hN hNt hN'=>?_⟩
 have hNe:af 2000<=N:=Nat.ceil_le.mp hN
 have hNR:(2:ℝ)<=N:=by
  have:=cw (2000:ℝ); linarith
 have hN2:2<=N:=by exact_mod_cast hNR
 have t7:(0:ℝ)<N:=by linarith
 have t8:0<t:=by linarith
 set L:=aa N with acu
 set T:=aa t with ace
 have vc:0<L:=eo (by linarith)
 have hLT:L<T:=Real.log_lt_log t7 hNt
 have ua:0<T:=by linarith
 have bb8:2000<=L:=by
  have h2:=a5 (bx _) hNe
  rwa[kt] at h2
 set lam:=L/T with vu
 have ajc:0<lam:=mo vc ua
 have a1z:lam<=1:=by rw[vu,dw ua]; linarith
 have bdh:lam^6<=1:=pow_le_one₀ ajc.le a1z
 have aem:∀ a:ℝ,(N:ℝ)^a=af (a*L):=by
  intro a; rw[c9 t7,gx]
 have hE1:1<=af (10^50/lam^14):=qe (by positivity)
 have azj:0<=(N:ℝ)^(1-1/10^18*lam^6):=ei t7.le _
 have af9:∀ B:ℝ,B<=(N:ℝ)^(1-1/10^18*lam^6)->
   B<=af (10^50/lam^14)*(N:ℝ)^(1-1/10^18*lam^6):=by
  intro B hB
  nlinarith
 by_cases abh:lam<=9/20
 ·by_cases u5:10^50*(T/L)^14<=L
  ·exact af9 _ (aly hN2 hNt hN' abh u5)
  ·
   push_neg at u5
   refine (afw t N N' hN').trans ?_
   have hTL:(T/L)^14=1/lam^14:=by rw[vu,l8,l8]; field_simp
   have h1:(N:ℝ)=(N:ℝ)^(1/10^18*lam^6)*(N:ℝ)^(1-1/10^18*lam^6):=by
    rw[<- c6 t7]; norm_num
   have h2:(N:ℝ)^(1/10^18*lam^6)<=af (10^50/lam^14):=by
    rw[aem]
    apply b4.mpr
    have:10^50/lam^14=10^50*(T/L)^14:=by rw[hTL]; ring
    rw[this]
    nlinarith
   calc (N:ℝ)=(N:ℝ)^(1/10^18*lam^6)*(N:ℝ)^(1-1/10^18*lam^6):=h1
    _<=_:=ag h2 azj
 ·
  push_neg at abh
  apply af9
  have azk:(1024:ℝ)<=t:=by
   have:(1024:ℝ)<=N:=by
    have:=cw (2000:ℝ); linarith
   linarith
  refine (ald azk (by omega) hNt hN').trans ?_
  have zr:ak N=af (L/2):=by
   rw[ft,aem]; ring_nf
  have ht5:t^((1:ℝ)/5)=af (T/5):=by
   rw[c9 t8,<- ace]; ring_nf
  have hTL:T<=20/9*L:=by
   have:=abh; rw[vu,na ua] at this; linarith
  rw[zr,ht5,aem]
  have h64:(64:ℝ)<=af (L/25):=by
   have:=cw (L/25); linarith
  calc 64*af (L/2)*af (T/5)
    <= af (L/25)*af (L/2)*af (T/5):=by
        gcongr
   _=af (L/25+L/2+T/5):=by rw[<- bs,<- bs]
   _ ≤ af ((1-1/10^18*lam^6)*L):=by
       apply b4.mpr
       nlinarith
end bt.aow
theorem bt.aow.ao5:bt.abw.ZFR:=
 bt.ar8.aft (by norm_num) bt.aow.aq6
end

end MillsCore
end

section
/-! The zero-free region, from the Vinogradov-style region `MillsCore.bt.abg.ZFR` above. -/

theorem OMA.solution : OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H1_R1.H1 := by
  intro M
  obtain ⟨T0, h⟩ := (show MillsCore.bt.abg.ZFR from MillsCore.bt.aow.ao5) M
  exact ⟨T0, fun ρ hz h0 _ hT => h ρ hz h0 hT⟩
end
