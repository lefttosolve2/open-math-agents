import OMAStatements.S_mo_37782
import Mathlib

-- Problem: mo-37782
-- Credit: @apullin
-- Adapted from OpenAI, The strong thin tree conjecture (2026), Apache-2.0.
-- https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a
noncomputable section
open Algebra renaming algebraMap->ϴ
open Bool renaming false_eq_true->ĸ,true->Ϛ,false->ö
open CFC renaming sqrt->Η,sqrt_mul_sqrt_self->ĺ,sqrt_nonneg->ą
open Classical renaming choose_spec->ż,choose->Ox,choice->VV
open Complex renaming I->ê,ofReal_re->Oe,ofReal_im->Pt,ofReal_zero->PQ,ofReal_div->Qe,mul_im->Qy,continuous_im->QW,exp_pi_div_two_mul_I->RI,add_im->Sh,ofReal_pow->Si,exp->Ui,exp_nat_mul->UJ,nonneg_iff->Ve,I_re->Vt,div_im->WM,exp_im->WN,sub_im->WO,I_im->Xm
open Continuous renaming subtype_mk->QX
open Dist renaming dist->î
open EuclideanSpace renaming proj->Ķ,single->Ž,real_norm_sq_eq->Rd,norm_sq_eq->SA
open False renaming elim->Sj
open Filter renaming eventually_gt_atTop->Ą,Tendsto->ϗ,eventually_ge_atTop->Ħ,atTop->ϊ,eventually_all->Vr
open Filter.Eventually renaming of_forall->PR
open Fin renaming rev_lt_rev->WQ,ext->Xo
open Finset renaming mem_filter->π,univ->ξ,mem_univ->Α,mem_image->Ε,disjoint_left->Ϗ,sum_le_sum->Ο,sum_congr->Ρ,ssubset_iff_subset_ne->Ü,mem_sdiff->Φ,filter_subset->ϕ,mem_singleton->ϖ,card_le_card->ϛ,mem_inter->ϒ,mem_of_mem_erase->Ϯ,mem_biUnion->ϓ,sum_add_distrib->Á,mem_insert->Ϙ,mem_union->ώ,sum_nonneg->Ϡ,sum_le_sum_of_subset_of_nonneg->ģ,sum_sub_distrib->ï,mul_sum->ϙ,sdiff_subset->à,card_pos->ϥ,nonempty_iff_ne_empty->Ĵ,mem_erase->Ð,sum_const->Ç,sum_filter->Ã,erase_subset->ā,sum_coe_sort->Ă,card_univ->á,subset_univ->ô,card_union_of_disjoint->ŗ,sum_mul_sq_le_sq_mul_sq->ŵ,not_nonempty_iff_eq_empty->MU,mem_union_left->ĕ,mem_insert_of_mem->Ż,disjoint_of_subset_right->Nf,card_insert_of_notMem->Ng,disjoint_of_subset_left->Nn,mem_singleton_self->ŝ,strongInductionOn->Nu,card_eq_sum_ones->ş,sum_comm->ü,mem_union_right->Ľ,induction_on->ŷ,sum_erase_add->ř,singleton_nonempty->Ÿ,sum_eq_zero->Ţ,disjoint_iff_inter_eq_empty->Om,exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum->On,card_filter_add_card_filter_not->Os,sum_mul->ě,card_image_le->Ť,prod_ne_zero_iff->Oz,smul_sum->Ł,card_sdiff_add_card_eq_card->OJ,card_erase_of_mem->OM,sum_filter_add_sum_filter_not->ON,empty_subset->ł,mem_powerset->Ń,card_biUnion_le->Pd,inter_subset_right->Pe,exists_max_image->Pj,sum_insert->Ŧ,erase_ssubset->Po,subset_union_left->Pu,singleton_subset_iff->Pz,eq_of_subset_of_card_le->PK,mem_range->Ĝ,sum_eq_sum_iff_of_le->PS,inter_subset_left->PU,sum_div->ī,sum_fiberwise_of_maps_to->PX,card_biUnion->Qf,mem_image_of_mem->Qn,filter_subset_filter->Qx,card_le_card_of_injective->QB,card_singleton->QC,mem_insert_self->QT,not_disjoint_iff_nonempty_inter->QU,sum_eq_single->QV,card_le_univ->QY,mul_prod_erase->QZ,sum_pos_iff_of_nonneg->Ra,sum_image->ŉ,sum_union->Ŋ,abs_sum_le_sum_abs->Rn,add_sum_erase->Ru,exists_mem_ne->Rv,single_le_sum->Rw,eq_empty_of_forall_notMem->RH,disjoint_union_left->RM,nodup_toList->RO,sum_smul->RP,mem_product->RR,sum_eq_single_of_mem->RS,union_subset->RT,sum_empty->Sd,eq_empty_iff_forall_notMem->Sk,range->í,sdiff_nonempty->Sm,subset_union_right->Sn,univ_nonempty->Sy,card_empty->SB,sum_eq_zero_iff_of_nonneg->SC,biUnion_subset->Tk,card_image_of_injective->Tm,exists_min_image->Tn,sum_apply->To,card_eq_one->TD,card_lt_card->TH,strongInduction->TI,ne_of_mem_erase->TY,card_le_card_of_injOn->Uc,coe_insert->Ud,eq_univ_of_forall->Ug,disjoint_empty_left->UK,insert_erase->UL,prod_eq_zero->UM,sum_ite_eq'->Vg,sum_subset->Vs,card_eq_zero->Vv,sum_nonpos->Vw,univ_inter->Vx,coe_erase->VW,piecewise->VX,union_empty->Wk,mem_map->WH
open Finset.Subset renaming refl->Ý,antisymm->Pc
open Finsupp renaming mem_span_image_iff_linearCombination->MP,linearCombination->Nh,mem_supported->Pp,lhom_ext'->Pv,mem_support_iff->Qo,finsetSum_apply->Tp,supported->Vy
open Fintype renaming card->Λ,card_fin->ß,equivFin->ĥ,sum_sum_type->ſ,card_pos->OA,sum_prod_type->Pq,sum_bool->PM,sum_option->Vh,sum_sigma->Vz
open Function renaming update->Χ,update_of_ne->Ϧ,update_self->ļ,Injective->Ĺ,comp_apply->ŕ,comp_def->Of,update_eq_self->Qp,update_apply->Ue
open HasFDerivAt renaming fun_sum->UN
open Inner renaming inner->Ĳ
open Insert renaming insert->ϝ
open Int renaming emod_nonneg->TZ,lt_floor_add_one->Uj,floor_le->Xq
open IsAlgClosed renaming splits->OR
open LinearMap renaming proj->Ô,trace->ç,trace_eq_sum_inner->ő,range->ţ,ext_ring->OS,adjoint_inner_right->Pf,trace_comp_comm'->PA,ker->Ta,id->TK,sum_apply->UO
open List renaming pairwise_cons->Qi,nodup_cons->Ua,mem_cons_of_mem->Uk,map_cons->UY,pairwise_ofFn->Vi,sum_cons->WZ
open Matrix renaming vecMulVec->ψ,isUnit_iff_isUnit_det->ø,sum_apply->Æ,smul_apply->Û,map_apply->Ï,posSemidef_sum->ă,det->Ϩ,posSemidef_vecMulVec_self_star->œ,blockDiagonal->Ē,ext->Ë,posSemidef_conjTranspose_mul_self->My,mul_nonsing_inv->ķ,diagonal->Ê,of->â,add_apply->Ŀ,conjTranspose_eq_transpose_of_trivial->Nq,mul_assoc->ŀ,nonneg_iff_posSemidef->NI,one_mulVec->Ć,trace_smul->ń,blockDiag->OC,mulVec_mulVec->Š,dotProduct_mulVec->OK,mulVec_injective_iff_isUnit->OL,trace_mul_cycle->OT,smul_mulVec->ň,le_iff->ŧ,nonsing_inv_mul->Py,detRowAlternating->PY,posSemidef_self_mul_conjTranspose->Qw,det_mul->QD,isHermitian_iff_isSymm->QE,sub_mulVec->Ro,vecMulVec_mulVec->Se,vecMul_transpose->Sf,blockDiagonal_apply->So,sum_mulVec->Sz,trace_vecMulVec->SD,vecMulVec_apply->SE,transpose_mul->Tb,one_apply->Tr,blockDiag_apply->TL,inv_eq_left_inv->TM,charpoly_monic->Uf,mul_diagonal->Uh,mul_vecMulVec->Ul,mulVec_transpose->UC,det_diagonal->UP,vecMulVec_mul->VU,sub_apply->VY,trace_sum->VZ,updateRow->Wa,det_smul->Wy,mul_smul->Wz,trace->Xr
open Matrix.PosDef renaming one->Ř
open Matrix.PosSemidef renaming of_dotProduct_mulVec_nonneg->LX,one->Pr
open Max renaming max->ϑ
open Module renaming finrank->υ
open Module.Basis renaming constr_basis->SF
open MulZeroClass renaming mul_zero->Í,zero_mul->þ
open Multiset renaming mem_toFinset->Ps,map_cons->QF,induction_on->Rb,card_cons->Vj,prod_cons->Vk,map_zero->VC,sum_cons->VD,map_add->Wc
open MvPolynomial renaming C->Ζ,eval->Τ,pderiv->ό,X->Ω,induction_on->Î,eval₂_mul->ĉ,eval₂_add->ĵ,pderiv_mul->Ŗ,eval₂Hom->NC,pderiv_X->NZ,continuous_eval->Pg,eval₂->PC,pderiv_map->Qr,map->Rh,eval_C->RQ,C_mul'->UQ,eval_X->UR
open Nat renaming cast_nonneg->Ψ,cast_pos->Þ,add_le_add_right->Og,cast_sum->ħ,log->ë,pos_of_ne_zero->Qj,floor_le->RU,lt_pow_succ_log_self->Tc,mod_eq_of_lt->Tt,cast_add->TN,lt_floor_add_one->Um,sub_one_lt_floor->Un,ceil_lt_add_one->US,pow_log_le_self->UT,cast_one->VE,ne_of_gt->VF,le_ceil->Wn,mul_add->Wo,zero_le->Wp,le_antisymm->WA,cast_zero->Xa
open Ne renaming symm->Ϲ
open Option renaming none->Ϝ,toFinset_none->Rx,isSome_none->Sp,elim->Wq
open Or renaming inr->Γ,inl->Θ
open Pi renaming single->Ϸ,single_apply->ľ,single_eq_of_ne->Ź,add_apply->RV,sub_apply->VH,smul_apply->Xb
open Polynomial renaming C->ω,derivative_mul->Ŷ,mem_roots->Ċ,evalRingHom->NN,coeff_zero_eq_eval_zero->OF,coeff_eq_zero_of_natDegree_lt->Qd,X->Ξ,leadingCoeff_ne_zero->Ry,aeval_def->RW,eval_prod->Ŭ,aeval_ne_zero_of_isCoprime->Sq,eq_C_of_natDegree_eq_zero->SG,eval_map->SH,isMonicOfDegree_X_add_one->SI,natDegree_smul_le->SO,eval_C->Ő,eval_mul->TE,coeff_smul->TO,X_ne_zero->Uo,coeff_C_mul->Up,eval_finsetSum->Uq,eval_zero->Ur,roots_mul->Us,coeff_add->UD,degree_ne_bot->UZ,eval_sub->VI,coeff_sub->Wd,eval->WB
open Real renaming logb->Ι,sqrt->Μ,rpow_pos_of_pos->ϳ,rpow_nonneg->ð,rpow_add->æ,sq_sqrt->ò,sqrt_nonneg->Ę,exp->ϸ,log->Ö,norm_eq_abs->Ś,rpow_mul->Ņ,logb_lt_iff_lt_rpow->PZ,logb_le_logb_of_le->Qs,rpow_le_rpow->QH,rpow_le_rpow_of_exponent_le->QI,rpow_neg_one->QJ,logb_nonneg->Ri,rpow_one->Rp,sin_pos_of_pos_of_lt_pi->RJ,mul_self_sqrt->Sr,logb_le_logb->SP,rpow_natCast->SQ,le_logb_iff_rpow_le->Td,sqrt_le_iff->Tu,exp_pos->TP,volume_real_Ioo->Ut,pi->ů,rpow_neg->Va,rpow_le_one->We,log_nonneg->WC,volume_Ioo->WD,log_rpow->Xc,logb_mul->Xd,rpow_sub->Xe,log_div->Xs,log_mul->Xt
open Relation renaming ReflTransGen->Ŕ
open Relation.ReflTransGen renaming refl->Ss
open Set renaming disjoint_left->ù,InjOn->ý,Icc->Ø,mem_iUnion->QK,empty_subset->Rj,mem_univ->RX,mem_ofPred_eq->SR,range->Tv,Ioc->ō,mem_iInter->Uu,Ioo->Ű,indicator_apply->UU,coe_toFinset->Wf,finite_range->Wg,Ioi->Xu,univ->XA
open Star renaming star->ĳ
open Submodule renaming span->ċ,subset_span->Oa,finrank_mono->QL,smul_mem->Rz,span_le->SS,span_mono->UW
open Subtype renaming ext->ñ,val_injective->ž,val->RA
open Sum renaming inl->Ď,inr->ď,elim->ĭ,elim_inl->RY,elim_inr->RZ
open TrivialStar renaming star_trivial->Ñ
open Unitary renaming conjStarAlgAut_apply->RK,coe_star_mul_self->SJ
open WithBot renaming add_lt_add_right->Te
open WithLp renaming toLp->ũ
open _root_ renaming Finset->ν,Real->ζ,DecidableEq->ο,mul_le_mul_of_nonneg_left->Β,mul_le_mul_of_nonneg_right->Υ,MvPolynomial->χ,Fintype->σ,Matrix->ς,Fin->κ,FiniteDimensional->ϋ,Disjoint->ϊ,congrArg->Ν,EuclideanSpace->ϟ,smul_eq_mul->ϔ,mul_nonneg->ϐ,div_le_iff₀->ϩ,pow_le_pow_left₀->Ú,continuous_const->Ó,dotProduct_comm->È,le_div_iff₀->Ä,le_max_left->ϰ,lt_of_lt_of_le->Õ,mul_assoc->ϡ,mul_le_mul_iff_right₀->ē,le_of_not_gt->É,le_antisymm->Ϻ,Continuous->ϵ,norm_nonneg->Â,nsmul_eq_mul->Ò,mul_comm->ϣ,div_le_div_of_nonneg_right->Œ,div_nonneg->ϻ,sq_nonneg->ϯ,add_zero->ϧ,tendsto_rpow_neg_atTop->Ļ,CommRing->ϫ,sub_nonneg->Ì,le_refl->Ϣ,lt_of_not_ge->ó,tendsto_natCast_atTop_atTop->Ŵ,mul_one->Ϥ,true_and->ϱ,LinearIndepOn->Ā,le_max_right->û,div_mul_cancel₀->Ĥ,div_eq_mul_inv->Č,dotProduct_smul->Ĕ,one_mul->Ϫ,max_eq_left->ú,smul_le_smul_of_nonneg_left->MS,lt_of_le_of_lt->Ė,lt_of_le_of_ne->ė,real_inner_self_eq_norm_sq->MY,self_mem_nhdsWithin->ś,stdOrthonormalBasis->Ŝ,mul_nonpos_of_nonneg_of_nonpos->Ns,nhdsWithin_le_nhds->Ş,sq_pos_of_pos->ę,map_sum->À,mul_lt_mul_of_pos_right->NG,if_neg->Ϭ,if_pos->ϭ,Nonempty->è,div_mul_eq_mul_div->ź,isCompact_iff_compactSpace->NX,zero_add->é,map_sub->Ù,max_eq_right->Ĩ,mul_div_assoc->ņ,div_pos->ã,map_mul->ä,mul_pos->å,List->ύ,Submodule->ć,dotProduct_sub->š,tendsto_iff_dist_tendsto_zero->OO,NormedAddCommGroup->OV,Polynomial->Ě,finrank_euclideanSpace->OX,le_add_of_nonneg_right->OY,le_rfl->Å,add_le_add->Ĭ,isClosed_iInter->Ph,abs_of_nonneg->Ũ,smul_smul->č,InnerProductSpace->Pw,tendsto_one_div_add_atTop_nhds_zero_nat->Px,Set->Κ,congrArg₂->Ň,continuous_finsetSum->PG,div_le_one->ĩ,dotProduct->Ī,AddCommGroup->ť,OrthonormalBasis->PN,sub_pos->ÿ,abs_of_nonpos->Qa,continuous_id->Qb,le_of_tendsto_of_tendsto->Qc,IsUnit->ì,tendsto_const_nhds->Qm,zero_lt_one->Ū,Bool->Ϟ,ConvexOn->Ġ,Differentiable->QA,Option->õ,continuous_subtype_val->QM,dotProduct_sum->QN,map_add->Ĉ,map_smul->ĝ,ne_of_gt->Ğ,one_smul->ğ,smul_mul_assoc->QS,not_ssubset_of_subset->Rc,HasDerivAt->ū,continuous_apply->Rk,mul_nonpos_of_nonpos_of_nonneg->Rl,reduceIte->ŋ,div_lt_iff₀->Rs,mul_left_comm->Rt,add_comm->Į,linearIndepOn_iff_notMem_span->RF,sub_zero->į,tendsto_norm_cocompact_atTop->RL,div_le_div_iff_of_pos_right->Sa,finrank_span_finset_le_card->Sb,pow_two->ġ,ZMod->ϲ,isCompact_univ->Su,le_trans->Ō,mul_le_mul->Sw,pow_nonneg->Sx,div_le_div_of_nonneg_left->SK,spectrum_nonneg_of_nonneg->SL,HasFDerivAt->SN,div_le_div_iff₀->SU,one_ne_zero->SV,one_pow->İ,pow_ne_zero->SX,sub_ne_zero->SY,tendsto_finsetSum->SZ,add_pos_of_nonneg_of_pos->Tf,add_pos_of_pos_of_nonneg->Tg,fderiv->Đ,not_lt->đ,pi_norm_le_iff_of_nonneg->Tj,IsCompact->Tq,add_assoc->Tw,hasDerivAt_const->Tx,isOpen_iInter_of_finite->Ty,lt_irrefl->Tz,map_zero->ŭ,mul_div_cancel_right₀->TB,sub_self->Ů,CompactSpace->TF,Convex->Ģ,FirstCountableTopology->TJ,abs_of_pos->TR,abs_sub_comm->TS,min_le_right->TT,mul_add->Ŏ,mul_div_cancel_left₀->TV,mul_lt_mul_of_pos_left->TW,mul_pow->ŏ,div_self->Uv,dotProduct_add->Uw,finrank_span_eq_card->Ux,isClosed_le->Uy,min_le_left->Uz,not_le->ı,pow_succ->UB,add_mul->ű,dif_pos->Ų,zero_smul->UI,orthonormal_iff_ite->UX,continuous_pi->Vb,hasDerivAt_id->Vc,le_of_tendsto->Vd,abs_nonneg->Vl,eq_div_iff->Vm,inv_nonneg->Vn,isUnit_iff_ne_zero->Vo,sub_add_sub_cancel->Vp,tendsto_rpow_atTop->Vq,ContinuousAt->Vu,IsClosed->VA,LinearIndependent->VB,Pairwise->VG,PreconnectedSpace->VJ,add_smul->VK,inv_mul_cancel₀->VL,lt_self_iff_false->VM,measurableSet_Ioc->VN,min_eq_right->VO,mul_div_cancel₀->VQ,neg_div->VR,not_le_of_gt->VS,sub_le_iff_le_add->VT,Module->ų,inner_smul_right->Wh,max_le_max_right->Wi,not_nonempty_iff->Wj,LinearOrder->Wm,div_ne_zero->Wr,finrank_top->Ws,le_abs_self->Wt,mul_ne_zero->Wu,sq_le_sq₀->Wv,sub_eq_zero->Ww,zero_le_one->Wx,real_inner_comm->WE,zero_dotProduct->WG,add_div->WI,div_one->WJ,one_div->WK,Antitone->WL,Multiset->WR,abs_lt->WS,exists_between->WT,isUnit_pow_iff->WU,sq_abs->WV,sub_eq_add_neg->WW,sub_nonpos->WX,AddCommMonoid->WY,dist_triangle->Xf,ge_of_tendsto->Xg,inferInstance->Xh,isOpen_iUnion->Xi,mul_smul_comm->Xj,norm_smul->Xk,norm_zero->Xl,ContinuousOn->Xn,dist_eq_norm->Xv,max_le->Xw,mul_sub->Xx,squeeze_zero->Xy,sub_mul->Xz,le_of_lt->XC,smul_sub->XD,Filter->XE,RatFunc->XF,cfc_mul->XG,neg_pos->XH,True->XI
namespace ἁ
namespace ἀ
structure ἅ (n m:ℕ)where
 Ἃ:κ m ->κ n
 Ἄ:κ m ->κ n
 loopless:∀e,Ἃ e≠Ἄ e
namespace ἅ
def cut {n m:ℕ} (G:ἅ n m) (T:ν (κ m))
  (S:ν (κ n)):ν (κ m):=
 T.filter λe=>(G.Ἃ e∈S∧G.Ἄ e∉S)∨
  (G.Ἄ e∈S∧G.Ἃ e∉S)
def Connected {n m:ℕ} (G:ἅ n m) (T:ν (κ m)):Prop:=
 ∀S:ν (κ n),S.Nonempty ->S≠ξ ->(G.cut T S).Nonempty
def SpanningTree {n m:ℕ} (G:ἅ n m) (T:ν (κ m)):Prop:=
 G.Connected T∧∀e∈T,¬G.Connected (T.erase e)
def aC {n m:ℕ} (G:ἅ n m) (k:ℕ):Prop:=
 ∀S:ν (κ n),S.Nonempty ->S≠ξ ->
  k<=(G.cut ξ S).card
end ἅ
end ἀ
end ἁ
namespace ἁ
universe uV uE uV2 uE2 uV3 uE3 uI uI2 uI3
open scoped Classical
open Matrix
namespace ἀ.ἂ
open Finset MeasureTheory Set
lemma cP (a b c:ζ):
  Integrable ((ō a b).indicator (λ_:ζ=>c)):=
 (integrable_indicator_iff VN).mpr (integrableOn_const (by simp[Real.volume_Ioc]))
lemma ed (a b c:ζ) (hab:a<=b):
  (∫t:ζ,(ō a b).indicator (λ_=>c) t)=(b-a)*c:=by
 rw[integral_indicator_const c VN,Real.volume_real_Ioc,
  ú (Ì.mpr hab),ϔ]
lemma iR {x y t:ζ}:
  ((x<t∧¬y<t)∨(y<t∧¬x<t))↔t∈ō (min x y) (ϑ x y):=by
 simp only[Set.mem_Ioc,min_lt_iff,le_max_iff,đ]
 constructor
 ·rintro (h| h)
  ·exact ⟨Θ h.1,Γ h.2⟩
  ·exact ⟨Γ h.1,Θ h.2⟩
 ·rintro ⟨h| h,h'| h'⟩<;>first| (exfalso;linarith)| exact Θ ⟨h,h'⟩| exact Γ ⟨h,h'⟩
lemma vd {V:Type uV} {E:Type uE} [σ E] [ο E]
  (u v:E ->V) (f:V ->ζ):
  (∫t:ζ,(((ξ.filter (λe=>
   (f (u e)<t∧¬f (v e)<t)∨(f (v e)<t∧¬f (u e)<t))).card:ζ)))=
   ∑e,|f (u e)-f (v e)|:=by
 have heq (t:ζ):
   (((ξ.filter (λe=>(f (u e)<t∧¬f (v e)<t)∨
    (f (v e)<t∧¬f (u e)<t))).card:ζ))=
   ∑e,(ō (min (f (u e)) (f (v e)))
    (ϑ (f (u e)) (f (v e)))).indicator (λ_:ζ=>(1:ζ)) t:=by
  simp only[ş,ħ,Ã]
  apply Ρ rfl
  intro e he
  rw [UU]
  simp only[iR]
  split_ifs<;>norm_num
 simp_rw[heq]
 rw [integral_finsetSum _ (λe _=>cP _ _ _)]
 apply Ρ rfl
 intro e he
 rw [ed _ _ _ min_le_max,Ϥ]
 simpa only[TS] using (max_sub_min_eq_abs (f (u e)) (f (v e)))
lemma oA {V:Type uV2} {E:Type uE2} [σ E] [ο E]
  (u v:E ->V) (f:V ->ζ):
  Integrable (λt:ζ=>
   (((ξ.filter (λe=>(f (u e)<t∧¬f (v e)<t)∨
    (f (v e)<t∧¬f (u e)<t))).card:ζ))):=by
 have hi:=integrable_finsetSum ξ
  (λe _=>cP (min (f (u e)) (f (v e)))
   (ϑ (f (u e)) (f (v e))) 1)
 apply hi.congr
 filter_upwards with t
 simp only[ş,ħ,Ã]
 apply Ρ rfl
 intro e he
 rw [UU]
 simp only[iR]
 split_ifs<;>norm_num
lemma mr {V:Type uV3} {E:Type uE3} [σ E] [ο E]
  (u v:E ->V) (f:V ->ζ) {a b k:ζ} (hab:a<=b)
  (xS:∀t∈ō a b,k<=
   (((ξ.filter (λe=>(f (u e)<t∧¬f (v e)<t)∨
    (f (v e)<t∧¬f (u e)<t))).card:ζ))):
  k*(b-a)<=∑e,|f (u e)-f (v e)|:=by
 have hh:=integral_mono (cP a b k)
  (oA u v f) (show (ō a b).indicator (λ_:ζ=>k)<=
   (λt:ζ=>(((ξ.filter (λe=>
    (f (u e)<t∧¬f (v e)<t)∨(f (v e)<t∧¬f (u e)<t))).card:ζ))) by
    intro t
    by_cases ht:t∈ō a b
    ·rw[Set.indicator_of_mem ht]
     exact xS t ht
    ·rw[Set.indicator_of_notMem ht]
     positivity)
 rw[ed a b k hab,vd]at hh
 simpa only[ϣ] using hh
def clamp (a b x:ζ):ζ:=min b (ϑ a x)
lemma vk {a b x:ζ} (hab:a<=b) (hx:x<=a):clamp a b x=a:=by
 simp[clamp,ú hx,VO hab]
lemma ub {a b x:ζ} (hab:a<=b) (hx:b<=x):clamp a b x=b:=by
 simp[clamp,Ĩ (hab.trans hx),min_eq_left hx]
lemma qV {a b:ζ} (hab:a<=b) (x:ζ):
  a<=clamp a b x∧clamp a b x<=b:=by
 exact ⟨le_min hab (ϰ _ _),Uz _ _⟩
lemma qU {a b x t:ζ} (ht:t∈ō a b):
  clamp a b x<t↔x<t:=by
 simp only[clamp,min_lt_iff,max_lt_iff]
 constructor
 ·rintro (h| h)
  ·linarith[ht.2]
  ·exact h.2
 ·intro h
  exact Γ ⟨ht.1,h⟩
end ἀ.ἂ
namespace ἀ.ἅ
open Finset ἀ.ἂ
variable {n m:ℕ} (G:ἅ n m)
lemma lk {k:ℕ} (hk:G.aC k)
  (f:κ n ->ζ) {a b:ζ} (hab:a<=b)
  (hu:∃u,f u<=a) (hv:∃v,b<=f v):
  (k:ζ)*(b-a)<=∑e:κ m,
   |clamp a b (f (G.Ἃ e))-clamp a b (f (G.Ἄ e))|:=by
 classical
 apply mr G.Ἃ G.Ἄ (λv=>clamp a b (f v)) hab
 intro t ht
 let S:=ξ.filter (λv=>f v<t)
 have hne:S.Nonempty:=by
  obtain ⟨u,hu⟩:=hu
  exact ⟨u,π.mpr ⟨Α _,Ė hu ht.1⟩⟩
 have Aj:S≠ξ:=by
  obtain ⟨v,hv⟩:=hv
  intro heq
  have hh:v∈S:=heq.symm▸Α v
  have:=(π.mp hh).2
  linarith [ht.2]
 have hc:=hk S hne Aj
 have Ic:(ξ.filter (λe=>
   (clamp a b (f (G.Ἃ e))<t∧¬clamp a b (f (G.Ἄ e))<t)∨
   (clamp a b (f (G.Ἄ e))<t∧¬clamp a b (f (G.Ἃ e))<t)))=G.cut ξ S:=by
  ext e
  simp only[S,cut,π,Α,ϱ,qU ht]
 rw[Ic]
 exact_mod_cast hc
end ἀ.ἅ
namespace ἀ.ἂ
open Finset MeasureTheory Set
lemma wE {a b x y:ζ} (hxy:x<=y):clamp a b x<=clamp a b y:=
 min_le_min_left _ (max_le_max_left _ hxy)
lemma dj {a b x y:ζ} (hab:a<=b) (hxy:x<y):
  ∃l r:ζ,0<=l∧l<=r∧r<=1∧
   |clamp a b x-clamp a b y|=|y-x| *(r-l)∧
   ∀t∈Ű l r,a<x+t*(y-x)∧x+t*(y-x)<b:=by
 by_cases heq:clamp a b x=clamp a b y
 ·exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp[heq],by simp⟩
 have hAB:=ė (wE hxy.le) heq
 have hAx:=qV hab x
 have hBy:=qV hab y
 have hx:x<b:=by
  by_contra h
  have hh:=ub hab (đ.mp h)
  linarith
 have hy:a<y:=by
  by_contra h
  have hh:=vk hab (đ.mp h)
  linarith
 have hxA:x<=clamp a b x:=by
  rw[clamp,VO (Xw hab hx.le)]
  exact û _ _
 have JR:clamp a b y<=y:=by
  rw[clamp,Ĩ hy.le]
  exact TT _ _
 let s:=y-x
 have hs:0<s:=ÿ.mpr hxy
 let l:=(clamp a b x-x)/s
 let r:=(clamp a b y-x)/s
 have hl:0<=l:=ϻ (Ì.mpr hxA) hs.le
 have hr:r<=1:=(ĩ hs).mpr (by dsimp[s];linarith)
 have hlr:l<=r:=(Sa hs).mpr (by linarith)
 have DT:l*s=clamp a b x-x:=Ĥ _ hs.ne'
 have DO:r*s=clamp a b y-x:=Ĥ _ hs.ne'
 refine ⟨l,r,hl,hlr,hr,?_,?_⟩
 ·rw[Qa (by linarith:clamp a b x-clamp a b y<=0),
   TR (ÿ.mpr hxy)]
  dsimp[s]at DT DO
  nlinarith
 ·intro t ht
  have hlt:=NG ht.1 hs
  have htr:=NG ht.2 hs
  dsimp [s]at hlt htr DT DO
  constructor<;>nlinarith
lemma lj {a b x y:ζ} (hab:a<=b):
  ∃l r:ζ,0<=l∧l<=r∧r<=1∧
   |clamp a b x-clamp a b y|=|y-x| *(r-l)∧
   ∀t∈Ű l r,a<x+t*(y-x)∧x+t*(y-x)<b:=by
 rcases lt_trichotomy x y with hxy| hxy| hxy
 ·exact dj hab hxy
 ·subst y
  exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp,by simp⟩
 ·obtain ⟨l,r,hl,hlr,hr,heq,h⟩:=dj hab hxy
  refine ⟨1-r,1-l,by linarith,by linarith,by linarith,?_,?_⟩
  ·rw[TS,heq,TS x y]
   congr 1
   ring
  ·intro t ht
   have hh:=h (1-t) ⟨by linarith[ht.2],by linarith[ht.1]⟩
   constructor<;>nlinarith[hh.1,hh.2]
lemma iM {I:Type uI} [σ I]
  (a b x y:I ->ζ) {L:ζ} (hL:0<=L)
  (hab:∀i,a i<=b i) (Eo:∀i,|y i-x i|<=L)
  (xE:∀i j,i≠j ->∀t∈Ű (0:ζ) 1,
   ¬(a i<x i+t*(y i-x i)∧x i+t*(y i-x i)<b i∧
    a j<x j+t*(y j-x j)∧x j+t*(y j-x j)<b j)):
  ∑i,|clamp (a i) (b i) (x i)-clamp (a i) (b i) (y i)|<=L:=by
 classical
 choose l r hl hlr hr heq zE using λi=>
  lj (x:=x i) (y:=y i) (hab i)
 have xC:(⋃i,Ű (l i) (r i))⊆Ű (0:ζ) 1:=by
  rintro t ⟨_,⟨i,rfl⟩,ht⟩
  exact ⟨Ė (hl i) ht.1,Õ ht.2 (hr i)⟩
 have hd:VG (λi j=>ϊ (Ű (l i) (r i)) (Ű (l j) (r j))):=by
  intro i j hij
  rw [ù]
  intro t hti htj
  exact xE i j hij t ⟨Ė (hl i) hti.1,
   Õ hti.2 (hr i)⟩ ⟨(zE i t hti).1,(zE i t hti).2,
    (zE j t htj).1,(zE j t htj).2⟩
 have hv:=measureReal_mono (μ:=volume) xC (by simp[WD])
 rw[measureReal_iUnion_fintype hd (λ_=>measurableSet_Ioo)
   (λ_=>by simp[WD]),Ut]at hv
 simp only[Ut,ú (Ì.mpr (hlr _))]at hv
 have hsum:∑i,(r i-l i)<=1:=by simpa using hv
 calc
  _=∑i,|y i-x i| *(r i-l i):=Ρ rfl (λi _=>heq i)
  _<=∑i,L*(r i-l i):=Ο (λi _=>
   Υ (Eo i) (Ì.mpr (hlr i)))
  _=L*∑i,(r i-l i):=(ϙ _ _ _).symm
  _<=L*1:=Β hsum hL
  _=L:=Ϥ L
end ἀ.ἂ
namespace ἀ.ἂ
open Finset
def nW {h:ℕ} (x:κ h ->ζ):Prop:=∀j,0<=x j∧x j<=1
def binary {h:ℕ} (x:κ h ->ζ):Prop:=∀j,x j=0∨x j=1
def af {h:ℕ} (x y:κ h ->ζ):ζ:=∑j,|x j-y j|
lemma aw {h:ℕ} {x:κ h ->ζ} (hx:binary x):nW x:=by
 intro j
 rcases hx j with h| h<;>simp[h]
lemma dR {h:ℕ} (x y:κ h ->ζ):0<=af x y:=
 Ϡ (λ_ _=>Vl _)
lemma cp {h:ℕ} (x y:κ h ->ζ):af x y=af y x:=by
 simp only[af,TS]
lemma nH {h:ℕ} (x y z:κ h ->ζ):
  |af x z-af y z|<=af x y:=by
 rw[af,af,<-ï]
 calc
  _<=∑j,abs (abs (x j-z j) -abs (y j-z j)):=Rn _ _
  _<=∑j,|x j-y j|:=by
   apply Ο
   intro j _
   simpa only[sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x j-z j) (y j-z j)
  _=_:=rfl
lemma eE {h:ℕ} {x y:κ h ->ζ} (hx:nW x) (hy:nW y)
  {t:ζ} (ht:t∈Ø (0:ζ) 1):nW (λj=>x j+t*(y j-x j)):=by
 intro j
 have h1:0<=(1-t)*x j+t*y j:=add_nonneg
  (ϐ (by linarith[ht.2]) (hx j).1) (ϐ ht.1 (hy j).1)
 have h2:(1-t)*x j+t*y j<=(1-t)*1+t*1:=Ĭ
  (Β (hx j).2 (by linarith[ht.2]))
  (Β (hy j).2 ht.1)
 constructor<;>nlinarith
lemma bg {h:ℕ} {x y z:κ h ->ζ}
  (hx:nW x) (hy:nW y) (hz:binary z)
  {t:ζ} (ht:t∈Ø (0:ζ) 1):
  af (λj=>x j+t*(y j-x j)) z=
   af x z+t*(af y z-af x z):=by
 have hc:=eE hx hy ht
 unfold af
 rw [<-ï,ϙ,<-Á]
 apply Ρ rfl
 intro j _
 rcases hz j with hzj| hzj
 ·simp only[hzj,į,Ũ (hx j).1,Ũ (hy j).1,
   Ũ (hc j).1]
 ·rw[hzj,Qa (WX.mpr (hc j).2),
   Qa (WX.mpr (hx j).2),Qa (WX.mpr (hy j).2)]
  ring
lemma ft {h:ℕ} {I:Type uI2} [σ I]
  {x y:κ h ->ζ} (hx:nW x) (hy:nW y)
  (z:I ->κ h ->ζ) (hz:∀i,binary (z i)) (a b:I ->ζ)
  (hab:∀i,a i<=b i)
  (xE:∀i j,i≠j ->∀w,nW w ->
   ¬(a i<af w (z i)∧af w (z i)<b i∧
    a j<af w (z j)∧af w (z j)<b j)):
  ∑i,|clamp (a i) (b i) (af x (z i))-
   clamp (a i) (b i) (af y (z i))|<=af x y:=by
 apply iM a b _ _ (dR x y) hab
 ·intro i
  simpa only[cp y x] using nH y x (z i)
 ·intro i j hij t ht ya
  have htc:t∈Ø (0:ζ) 1:=⟨ht.1.le,ht.2.le⟩
  apply xE i j hij (λj=>x j+t*(y j-x j)) (eE hx hy htc)
  simpa only[bg hx hy (hz i) htc,
   bg hx hy (hz j) htc] using ya
end ἀ.ἂ
namespace ἀ.ἅ
open Finset ἀ.ἂ
lemma jI {n m h:ℕ} (G:ἅ n m) {k:ℕ}
  (hk:G.aC k) (X:κ n ->κ h ->ζ) (hX:∀v,nW (X v))
  {I:Type uI3} [σ I] (z:I ->κ h ->ζ) (hz:∀i,binary (z i))
  (a b:I ->ζ) (hab:∀i,a i<=b i)
  (hu:∀i,∃u,af (X u) (z i)<=a i)
  (hv:∀i,∃v,b i<=af (X v) (z i))
  (xE:∀i j,i≠j ->∀w,nW w ->
   ¬(a i<af w (z i)∧af w (z i)<b i∧
    a j<af w (z j)∧af w (z j)<b j)):
  (k:ζ)*(∑i,(b i-a i))<=∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 classical
 calc
  _=∑i,(k:ζ)*(b i-a i):=ϙ _ _ _
  _<=∑i,∑e:κ m,|clamp (a i) (b i) (af (X (G.Ἃ e)) (z i))-
   clamp (a i) (b i) (af (X (G.Ἄ e)) (z i))|:=by
   apply Ο
   intro i _
   exact G.lk hk _ (hab i) (hu i) (hv i)
  _=∑e:κ m,∑i,|clamp (a i) (b i) (af (X (G.Ἃ e)) (z i))-
   clamp (a i) (b i) (af (X (G.Ἄ e)) (z i))|:=ü
  _<=_:=Ο (λe _=>ft (hX _) (hX _) z hz a b hab xE)
end ἀ.ἅ
end ἁ
namespace ἁ
universe uV uV2 uV3 uV4 uV5 uV6
open scoped Classical
open Matrix
namespace ἀ.ἂ
open Finset
lemma bH {h:ℕ} (x:κ h ->ζ):af x x=0:=by simp[af]
lemma bL {h:ℕ} (x y z:κ h ->ζ):
  af x z<=af x y+af y z:=by
 rw[af,af,af,<-Á]
 exact Ο (λj _=>abs_sub_le (x j) (y j) (z j))
structure ἃ (V:Type uV)where
 ἇ:V
 Ἁ:ζ
 Ἀ:ζ
 bR:Ϟ
 deriving ο
namespace ἃ
variable {V:Type uV2} {h:ℕ}
def ball (v:V) (r:ζ):ἃ V:=⟨v,0,r,Ϛ⟩
def bT (v:V) (a b:ζ):ἃ V:=⟨v,a,b,ö⟩
def width (H:ἃ V):ζ:=H.Ἀ-H.Ἁ
def support (X:V ->κ h ->ζ) (H:ἃ V):Κ (κ h ->ζ):=
 {w| nW w∧af w (X H.ἇ)<H.Ἀ∧
  (H.bR=Ϛ∨H.Ἁ<af w (X H.ἇ))}
def Valid (X:V ->κ h ->ζ) (H:ἃ V):Prop:=
 0<=H.Ἁ∧H.Ἁ<H.Ἀ∧(H.bR=Ϛ ->H.Ἁ=0)∧
 (∃u,af (X u) (X H.ἇ)<=H.Ἁ)∧
 (∃v,H.Ἀ<=af (X v) (X H.ἇ))
lemma sB {X:V ->κ h ->ζ} {H:ἃ V} (hH:H.Valid X):
 0<H.width:=ÿ.mpr hH.2.1
lemma dm (X:V ->κ h ->ζ) (v:V) (r:ζ):
  (ball v r).support X={w| nW w∧af w (X v)<r}:=by
 ext w
 simp [support,ball]
lemma fD (X:V ->κ h ->ζ) (v:V) (a b:ζ):
  (bT v a b).support X={w| nW w∧a<af w (X v)∧af w (X v)<b}:=by
 ext w
 simp only[support,bT,SR,ĸ,false_or]
 tauto
lemma cZ {X:V ->κ h ->ζ} (hX:∀v,binary (X v))
  {H:ἃ V} (hH:H.Valid X):(H.support X).Nonempty:=by
 obtain ⟨v,hv⟩:=hH.2.2.2.2
 let R:=af (X v) (X H.ἇ)
 let q:=(H.Ἁ+H.Ἀ)/2
 have hq:H.Ἁ<q∧q<H.Ἀ:=by dsimp[q];constructor<;>linarith[hH.2.1]
 have hR:0<R:=Õ (Ė hH.1 hH.2.1) hv
 let t:=q/R
 have ht:t∈Ø (0:ζ) 1:=
  ⟨ϻ (Ō hH.1 hq.1.le) hR.le,
   (ĩ hR).mpr (Ō hq.2.le hv)⟩
 let w:=λj=>X H.ἇ j+t*(X v j-X H.ἇ j)
 have hw:af w (X H.ἇ)=q:=by
  rw[bg (aw (hX _)) (aw (hX _)) (hX _) ht,
   bH,į,é]
  exact Ĥ _ hR.ne'
 exact ⟨w,eE (aw (hX _)) (aw (hX _)) ht,
  hw▸hq.2,Γ (hw▸hq.1)⟩
lemma fF {X:V ->κ h ->ζ} {H:ἃ V}
  (hH:H.Valid X) {a b:ζ} (ha:H.Ἁ<=a) (hb:b<=H.Ἀ) (hab:a<b):
  (bT H.ἇ a b).Valid X:=by
 refine ⟨hH.1.trans ha,hab,by simp[bT],?_,?_⟩
 ·obtain ⟨u,hu⟩:=hH.2.2.2.1
  exact ⟨u,hu.trans ha⟩
 ·obtain ⟨v,hv⟩:=hH.2.2.2.2
  exact ⟨v,hb.trans hv⟩
lemma ch (X:V ->κ h ->ζ) (H:ἃ V)
  {a b:ζ} (ha:H.Ἁ<=a) (hb:b<=H.Ἀ):
  (bT H.ἇ a b).support X⊆H.support X:=by
 intro w hw
 rw [fD]at hw
 exact ⟨hw.1,Õ hw.2.2 hb,Γ (Ė ha hw.2.1)⟩
lemma dM (X:V ->κ h ->ζ) (H:ἃ V)
  (z:V) {δ:ζ} (hlo:H.Ἁ+δ<=af (X z) (X H.ἇ))
  (hhi:af (X z) (X H.ἇ)<=H.Ἀ-δ):
  (ball z δ).support X⊆H.support X:=by
 intro w hw
 rw [dm]at hw
 have FO:=bL w (X z) (X H.ἇ)
 have FN:=bL (X z) w (X H.ἇ)
 rw [cp (X z) w]at FN
 exact ⟨hw.1,by linarith[hw.2],Γ (by linarith[hw.2])⟩
lemma bs (X:V ->κ h ->ζ) (x z:V) {δ q a:ζ}
  (hq:q+δ<=af (X z) (X x)):
  ϊ ((ball z δ).support X) ((bT x a q).support X):=by
 rw[ù]
 intro w hw hz
 rw [dm]at hw
 rw [fD]at hz
 have ht:=bL (X z) w (X x)
 rw [cp (X z) w]at ht
 linarith [hw.2,hz.2.2]
lemma br (X:V ->κ h ->ζ) (x z:V) {δ q b:ζ}
  (hq:af (X z) (X x)+δ<=q):
  ϊ ((ball z δ).support X) ((bT x q b).support X):=by
 rw[ù]
 intro w hw hz
 rw [dm]at hw
 rw [fD]at hz
 have ht:=bL w (X z) (X x)
 linarith [hw.2,hz.2.1]
lemma bU (X:V ->κ h ->ζ) (x:V) {a b c d:ζ} (hbc:b<=c):
  ϊ ((bT x a b).support X) ((bT x c d).support X):=by
 rw[ù]
 intro w hw hz
 rw [fD]at hw hz
 linarith [hw.2.2,hz.2.1]
lemma dz {X:V ->κ h ->ζ} (hX:∀v,binary (X v))
  (u v:V) {δ:ζ} (hd:ϊ ((ball u δ).support X) ((ball v δ).support X)):
  2*δ<=af (X u) (X v):=by
 by_contra hh
 have hh:=ı.mp hh
 let w:=λj=>X u j+(1/2:ζ)*(X v j-X u j)
 have hw:=eE (aw (hX u)) (aw (hX v))
  (show (1/2:ζ)∈Ø (0:ζ) 1 by norm_num)
 have hu:=bg (aw (hX u)) (aw (hX v)) (hX u)
  (show (1/2:ζ)∈Ø (0:ζ) 1 by norm_num)
 have hv:=bg (aw (hX u)) (aw (hX v)) (hX v)
  (show (1/2:ζ)∈Ø (0:ζ) 1 by norm_num)
 simp only[bH,cp (X v) (X u)]at hu hv
 have hwu:w∈(ball u δ).support X:=by
  rw[dm];exact ⟨hw,by dsimp[w];linarith⟩
 have hwv:w∈(ball v δ).support X:=by
  rw[dm];exact ⟨hw,by dsimp[w];linarith⟩
 exact ù.mp hd hwu hwv
end ἃ
end ἀ.ἂ
namespace ἀ.ἂ.ἃ
open Finset
variable {V:Type uV3} [ο V] {h:ℕ} {X:V ->κ h ->ζ}
def aI (X:V ->κ h ->ζ) (O:ν (ἃ V)):Prop:=
 (∀H∈O,H.Valid X)∧(O:Κ (ἃ V)).Pairwise (λH K=>ϊ (H.support X) (K.support X))
omit [ο V]in
lemma rf:aI X ∅:=by simp[aI]
omit [ο V]in
lemma jv {O P:ν (ἃ V)} (hO:aI X O) (hPO:P⊆O):
 aI X P:=⟨λH hH=>hO.1 H (hPO hH),hO.2.mono hPO⟩
omit [ο V]in
lemma dN (hX:∀v,binary (X v))
  {O P:ν (ἃ V)} (hO:aI X O)
  (hd:∀H∈O,∀K∈P,ϊ (H.support X) (K.support X)):ϊ O P:=by
 rw[Ϗ]
 intro H hHO hHP
 obtain ⟨w,hw⟩:=cZ hX (hO.1 H hHO)
 exact ù.mp (hd H hHO H hHP) hw hw
lemma jZ {O P:ν (ἃ V)}
  (hO:aI X O) (hP:aI X P)
  (hd:∀H∈O,∀K∈P,ϊ (H.support X) (K.support X)):aI X (O∪P):=by
 constructor
 ·intro H hH
  rcases ώ.mp hH with hH| hH
  ·exact hO.1 H hH
  ·exact hP.1 H hH
 ·intro H hH K hK hne
  rcases ώ.mp hH with hH| hH<;>rcases ώ.mp hK with hK| hK
  ·exact hO.2 hH hK hne
  ·exact hd H hH K hK
  ·exact (hd K hK H hH).symm
  ·exact hP.2 hH hK hne
lemma iH (hX:∀v,binary (X v))
  {O:ν (ἃ V)} (hO:aI X O)
  (f:ἃ V ->ἃ V)
  (hf:∀H∈O,(f H).Valid X∧(f H).support X⊆H.support X):
  ý f (O:Κ (ἃ V)):=by
 intro H hH K hK heq
 by_contra hne
 obtain ⟨w,hw⟩:=cZ hX (hf H hH).1
 exact ù.mp (hO.2 hH hK hne) ((hf H hH).2 hw)
  ((hf K hK).2 (heq▸hw))
lemma gP {O:ν (ἃ V)} (hO:aI X O)
  (f:ἃ V ->ἃ V)
  (hf:∀H∈O,(f H).Valid X∧(f H).support X⊆H.support X):
  aI X (O.image f):=by
 constructor
 ·intro H hH
  obtain ⟨K,hK,rfl⟩:=Ε.mp hH
  exact (hf K hK).1
 ·intro H hH K hK hne
  obtain ⟨H',hH',rfl⟩:=Ε.mp hH
  obtain ⟨K',hK',rfl⟩:=Ε.mp hK
  exact (hO.2 hH' hK' (by intro heq;exact hne (Ν f heq))).mono
   (hf H' hH').2 (hf K' hK').2
def capacity (Δ:ζ) (H:ἃ V):ζ:=ϑ (H.width-6*Δ) 0
def bj (Δ:ζ) (O:ν (ἃ V)):ζ:=∑H∈O,capacity Δ H
omit [ο V]in
lemma mv (Δ:ζ) (H:ἃ V):0<=capacity Δ H:=û _ _
omit [ο V]in
lemma js (Δ:ζ) (H:ἃ V):H.width-6*Δ<=capacity Δ H:=ϰ _ _
lemma mm {O P:ν (ἃ V)} (hOP:ϊ O P) (Δ:ζ):
 bj Δ (O∪P)=bj Δ O+bj Δ P:=Ŋ hOP
lemma sM {O:ν (ἃ V)} {H:ἃ V}
  (hH:H∈O) (Δ:ζ):bj Δ (O.erase H)+capacity Δ H=bj Δ O:=
 ř _ _ hH
lemma iC (hX:∀v,binary (X v))
  {O:ν (ἃ V)} (hO:aI X O)
  (f:ἃ V ->ἃ V)
  (hf:∀H∈O,(f H).Valid X∧(f H).support X⊆H.support X) (Δ:ζ):
  bj Δ (O.image f)=∑H∈O,capacity Δ (f H):=by
 exact ŉ (λH hH K hK heq=>iH hX hO f hf hH hK heq)
omit [ο V]in
lemma vn {δ Δ:ζ} (h:6*Δ<=δ) (v:V):
  capacity Δ (ball v δ)=δ-6*Δ:=by
 simp only[capacity,width,ball,į]
 exact ú (Ì.mpr h)
omit [ο V]in
lemma ui (δ:ζ):Ĺ (λv:V=>ball v δ):=by
 intro u v heq
 exact Ν ἃ.ἇ heq
lemma sN {δ Δ:ζ} (h:6*Δ<=δ) (C:ν V):
  bj Δ (C.image (λv=>ball v δ))=(C.card:ζ)*(δ-6*Δ):=by
 rw[bj,ŉ (λ_ _ _ _ heq=>ui δ heq)]
 simp only[vn h,Ç,Ò]
end ἀ.ἂ.ἃ
namespace ἀ.ἂ.ἃ
open Finset
variable {V:Type uV4} [ο V] {h:ℕ} {X:V ->κ h ->ζ}
omit [ο V]in
lemma lI (O:ν (ἃ V)) {Δ:ζ} (hΔ:0<=Δ):
  bj Δ (O.filter (λH=>0<H.width))=bj Δ O:=by
 apply Vs (ϕ _ _)
 intro H hH hn
 have hw:H.width<=0:=É (λhh=>hn (π.mpr ⟨hH,hh⟩))
 exact Ĩ (by nlinarith)
lemma rg {U:ν V} {δ:ζ}
  (hv:∀u∈U,(ball u δ).Valid X)
  (hd:(U:Κ V).Pairwise (λu v=>ϊ ((ball u δ).support X) ((ball v δ).support X))):
  aI X (U.image (λv=>ball v δ)):=by
 constructor
 ·intro H hH
  obtain ⟨u,hu,rfl⟩:=Ε.mp hH
  exact hv u hu
 ·intro H hH K hK hne
  obtain ⟨u,hu,rfl⟩:=Ε.mp hH
  obtain ⟨v,hv,rfl⟩:=Ε.mp hK
  exact hd hu hv (by intro heq;exact hne (Ν (λz=>ball z δ) heq))
lemma vy (_hX:∀v,binary (X v))
  {H:ἃ V} (hH:H.Valid X) {L R δ Δ Δ' n:ζ}
  (hδ:0<δ) (hΔ:2*δ<=Δ) (_hΔ':0<=Δ') (yo:6*Δ'<=δ/2)
  (hL:H.Ἁ+δ<=L) (hR:R<=H.Ἀ-δ) (hLR:L<=R)
  (DM:R-L<=Δ) (hn:36*Δ<=n*δ):
  ∃P:ν (ἃ V),aI X P∧
   (∀K∈P,K.support X⊆H.support X)∧
   (∀z,L<=af (X z) (X H.ἇ) ->af (X z) (X H.ἇ)<=R ->
    ∀K∈P,ϊ ((ball z δ).support X) (K.support X))∧
   capacity Δ H+n*δ/4<=bj Δ P+n*(δ-6*Δ'):=by
 let A:=bT H.ἇ H.Ἁ (L-δ)
 let B:=bT H.ἇ (R+δ) H.Ἀ
 let P:=({A,B}:ν (ἃ V)).filter (λK=>0<K.width)
 have Eb:0<=Δ:=by linarith
 have hA:H.Ἁ<=L-δ:=by linarith
 have hB:R+δ<=H.Ἀ:=by linarith
 have hAB:A≠B:=by
  intro heq
  have:=Ν ἃ.Ἁ heq
  change H.Ἁ=R+δ at this
  linarith
 have hpA:L-δ<=H.Ἀ:=by linarith
 have hpB:H.Ἁ<=R+δ:=by linarith
 have GZ:ϊ (A.support X) (B.support X):=bU X H.ἇ (by linarith)
 have hv:∀K∈P,K.Valid X:=by
  intro K hK
  obtain ⟨hK,hw⟩:=π.mp hK
  rcases Ϙ.mp hK with rfl| hK
  ·exact fF hH Å hpA (by exact ÿ.mp hw)
  ·have heq:=ϖ.mp hK
   subst K
   exact fF hH hpB Å (by exact ÿ.mp hw)
 have xC:∀K∈P,K.support X⊆H.support X:=by
  intro K hK
  have hK:=(π.mp hK).1
  rcases Ϙ.mp hK with rfl| hK
  ·exact ch X H Å hpA
  ·have heq:=ϖ.mp hK
   subst K
   exact ch X H hpB Å
 have IK:aI X P:=by
  refine ⟨hv,?_⟩
  intro J hJ K hK hne
  have hJ:=(π.mp hJ).1
  have hK:=(π.mp hK).1
  simp only[Ϙ,ϖ]at hJ hK
  rcases hJ with rfl| rfl<;>rcases hK with rfl| rfl
  ·exact (hne rfl).elim
  ·exact GZ
  ·exact GZ.symm
  ·exact (hne rfl).elim
 refine ⟨P,IK,xC,?_,?_⟩
 ·intro z hzL hzR K hK
  have hK:=(π.mp hK).1
  rcases Ϙ.mp hK with rfl| hK
  ·exact bs X H.ἇ z (by linarith)
  ·have heq:=ϖ.mp hK
   subst K
   exact br X H.ἇ z (by linarith)
 ·have hp:bj Δ P=capacity Δ A+capacity Δ B:=by
   rw[show P=({A,B}:ν (ἃ V)).filter (λK=>0<K.width)from rfl,
    lI _ Eb]
   simp[bj,hAB]
  rw[hp]
  have hn0:0<=n:=by nlinarith
  have Di:n*δ/2<=n*(δ-6*Δ'):=by nlinarith
  have Hd:=js Δ A
  have Hc:=js Δ B
  have IF:=mv Δ A
  have IE:=mv Δ B
  change L-δ-H.Ἁ-6*Δ<=capacity Δ A at Hd
  change H.Ἀ-(R+δ)-6*Δ<=capacity Δ B at Hc
  by_cases ht:H.width-6*Δ<=0
  ·rw[capacity,Ĩ ht]
   nlinarith
  ·rw[capacity,ú (le_of_not_ge ht)]
   dsimp [width]
   nlinarith
lemma uy (hX:∀v,binary (X v))
  {O:ν (ἃ V)} (hO:aI X O)
  {δ Δ Δ':ζ} (hδ:0<δ) (hΔ:2*δ<=Δ) (_hΔ':0<=Δ') (yo:6*Δ'<=δ/2):
  ∃P:ν (ἃ V),aI X P∧
   (∀K∈P,∃H∈O,K.support X⊆H.support X)∧
   (∀z,(∀H∈O,¬(H.Ἁ+δ+Δ<=af (X z) (X H.ἇ)∧
    af (X z) (X H.ἇ)<=H.Ἀ-δ-Δ)) ->
    ∀K∈P,ϊ ((ball z δ).support X) (K.support X))∧
   bj Δ O<=bj Δ' P:=by
 let s:=2*δ+Δ
 let f:=λH:ἃ V=>bT H.ἇ (H.Ἁ+s) (H.Ἀ-s)
 let Q:=O.filter (λH=>2*s<H.width)
 have hs:0<=s:=by dsimp[s];linarith
 have JK:2*s+6*Δ'<=6*Δ:=by dsimp[s];linarith
 have hQ:aI X Q:=jv hO (ϕ _ _)
 have hf:∀H∈Q,(f H).Valid X∧(f H).support X⊆H.support X:=by
  intro H hH
  obtain ⟨hH,hw⟩:=π.mp hH
  exact ⟨fF (hO.1 H hH) (by linarith) (by linarith)
   (by dsimp[width]at hw;linarith),ch X H (by linarith) (by linarith)⟩
 refine ⟨Q.image f,gP hQ f hf,?_,?_,?_⟩
 ·intro K hK
  obtain ⟨H,hH,rfl⟩:=Ε.mp hK
  exact ⟨H,(π.mp hH).1,(hf H hH).2⟩
 ·intro z hz K hK
  obtain ⟨H,hH,rfl⟩:=Ε.mp hK
  have hz:=hz H (π.mp hH).1
  by_cases hlo:H.Ἁ+δ+Δ<=af (X z) (X H.ἇ)
  ·have hhi:H.Ἀ-δ-Δ<af (X z) (X H.ἇ):=
    ó (λhh=>hz ⟨hlo,hh⟩)
   exact bs X H.ἇ z (by dsimp[s];linarith)
  ·have hlo:=ó hlo
   exact br X H.ἇ z (by dsimp[s];linarith)
 ·rw[iC hX hQ f hf]
  have heq:bj Δ O=bj Δ Q:=by
   symm
   apply Vs (ϕ _ _)
   intro H hH hn
   have hw:H.width<=2*s:=É (λhh=>hn (π.mpr ⟨hH,hh⟩))
   exact Ĩ (by linarith)
  rw[heq]
  apply Ο
  intro H hH
  apply Wi
  dsimp [f,width,bT]
  linarith
end ἀ.ἂ.ἃ
namespace ἀ.ἂ.ἃ
open Finset
variable {V:Type uV5} [ο V] {h:ℕ} {X:V ->κ h ->ζ}
omit [ο V]in
lemma vU {D:ν V} (hD:D.Nonempty) {Δ δ:ζ}
  (Cv:∀u∈D,∀v∈D,af (X u) (X v)<=Δ)
  {H:ἃ V} {z:V} (hz:z∈D)
  (hint:H.Ἁ+δ+Δ<=af (X z) (X H.ἇ)∧
   af (X z) (X H.ἇ)<=H.Ἀ-δ-Δ):
  ∃L R:ζ,H.Ἁ+δ<=L∧R<=H.Ἀ-δ∧L<=R∧R-L<=Δ∧
   (∀u∈D,L<=af (X u) (X H.ἇ)∧af (X u) (X H.ἇ)<=R):=by
 obtain ⟨u,hu,DJ⟩:=D.exists_min_image (λv=>af (X v) (X H.ἇ)) hD
 obtain ⟨v,hv,FK⟩:=D.exists_max_image (λv=>af (X v) (X H.ἇ)) hD
 refine ⟨af (X u) (X H.ἇ),af (X v) (X H.ἇ),?_,?_,?_,?_,?_⟩
 ·have ht:=bL (X z) (X u) (X H.ἇ)
  have hd:=Cv z hz u hu
  linarith [hint.1]
 ·have ht:=bL (X v) (X z) (X H.ἇ)
  have hd:=Cv v hv z hz
  linarith [hint.2]
 ·exact DJ v hv
 ·have ht:=bL (X v) (X u) (X H.ἇ)
  linarith [Cv v hv u hu]
 ·exact λw hw=>⟨DJ w hw,FK w hw⟩
lemma vj (hX:∀v,binary (X v))
  {δ Δ Δ':ζ} (hδ:0<δ) (hΔ:2*δ<=Δ) (FE:0<=Δ') (yo:6*Δ'<=δ/2)
  (U:ν V) (hUv:∀u∈U,(ball u δ).Valid X)
  (hUd:(U:Κ V).Pairwise (λu v=>ϊ ((ball u δ).support X) ((ball v δ).support X)))
  (F:ν (ν V))
  (hFd:(F:Κ (ν V)).Pairwise ϊ)
  (hF:∀D∈F,D⊆U∧D.Nonempty∧
   (∀u∈D,∀v∈D,af (X u) (X v)<=Δ)∧36*Δ<=(D.card:ζ)*δ)
  (O:ν (ἃ V)) (hO:aI X O)
  (C:ν V) (hCU:C⊆U) (hCF:∀D∈F,ϊ C D)
  (hOC:∀H∈O,∀z∈C,ϊ (H.support X) ((ball z δ).support X)):
  ∃Z:ν (ἃ V),aI X Z∧
   bj Δ O+(C.card:ζ)*(δ-6*Δ')+δ/4*∑D∈F,(D.card:ζ)<=bj Δ' Z:=by
 induction F using Nu generalizing O C with
 | _ F ih=>
  by_cases xr:∃D∈F,∃z∈D,∃H∈O,
   H.Ἁ+δ+Δ<=af (X z) (X H.ἇ)∧
    af (X z) (X H.ἇ)<=H.Ἀ-δ-Δ
  ·obtain ⟨D,hDF,z,hz,H,hHO,hint⟩:=xr
   obtain ⟨L,R,hL,hR,hLR,DM,zD⟩:=
    vU (hF D hDF).2.1 (hF D hDF).2.2.1 hz hint
   obtain ⟨P,hP,hPH,hPD,Gk⟩:=vy hX (hO.1 H hHO) hδ hΔ FE yo
    hL hR hLR DM (hF D hDF).2.2.2
   have Fd:∀u∈D,(ball u δ).support X⊆H.support X:=by
    intro u hu
    exact dM X H u (hL.trans (zD u hu).1)
     ((zD u hu).2.trans hR)
   have xZ:∀K∈O.erase H,∀J∈P,ϊ (K.support X) (J.support X):=by
    intro K hK J hJ
    exact (hO.2 (Ϯ hK) hHO (TY hK)).mono_right (hPH J hJ)
   have hOE:=jv hO (ā H O)
   have hOP:=jZ hOE hP xZ
   have Ja:C∪D⊆U:=RT hCU (hF D hDF).1
   have Jb:∀E∈F.erase D,ϊ (C∪D) E:=by
    intro E hE
    exact RM.mpr ⟨hCF E (Ϯ hE),
     hFd hDF (Ϯ hE) (TY hE).symm⟩
   have EA:∀K∈O.erase H∪P,∀u∈C∪D,
     ϊ (K.support X) ((ball u δ).support X):=by
    intro K hK u hu
    rcases ώ.mp hK with hK| hK<;>rcases ώ.mp hu with hu| hu
    ·exact hOC K (Ϯ hK) u hu
    ·exact (hO.2 (Ϯ hK) hHO (TY hK)).mono_right (Fd u hu)
    ·exact (hOC H hHO u hu).mono_left (hPH K hK)
    ·exact (hPD u (zD u hu).1 (zD u hu).2 K hK).symm
   obtain ⟨Z,hZ,Hi⟩:=ih (F.erase D) (Po hDF)
    (hFd.mono (ā _ _)) (λE hE=>hF E (Ϯ hE))
    (O.erase H∪P) hOP (C∪D) Ja Jb EA
   refine ⟨Z,hZ,?_⟩
   have hp:=mm (dN hX hOE xZ) Δ
   have he:=sM hHO Δ
   have hc:=ŗ (hCF D hDF)
   have hs:=ř F (λE:ν V=>(E.card:ζ)) hDF
   have hc':((C∪D).card:ζ)=(C.card:ζ)+(D.card:ζ):=by exact_mod_cast hc
   rw [hp,hc']at Hi
   nlinarith
  ·obtain ⟨P,hP,hPO,hPF,Gk⟩:=uy hX hO hδ hΔ FE yo
   let W:=C∪F.biUnion id
   have hWU:W⊆U:=by
    intro u hu
    rcases ώ.mp hu with hu| hu
    ·exact hCU hu
    ·obtain ⟨D,hD,hu⟩:=ϓ.mp hu
     exact (hF D hD).1 hu
   have hB:aI X (W.image (λu=>ball u δ)):=
    rg (λu hu=>hUv u (hWU hu)) (hUd.mono hWU)
   have xZ:∀H∈P,∀K∈W.image (λu=>ball u δ),
     ϊ (H.support X) (K.support X):=by
    intro H hH K hK
    obtain ⟨u,hu,rfl⟩:=Ε.mp hK
    rcases ώ.mp hu with hu| hu
    ·obtain ⟨J,hJ,xC⟩:=hPO H hH
     exact (hOC J hJ u hu).mono_left xC
    ·obtain ⟨D,hD,hu⟩:=ϓ.mp hu
     exact (hPF u (λJ hJ hh=>xr ⟨D,hD,u,hu,J,hJ,hh⟩) H hH).symm
   refine ⟨P∪W.image (λu=>ball u δ),jZ hP hB xZ,?_⟩
   rw[mm (dN hX hP xZ),
    sN (show 6*Δ'<=δ by linarith)]
   have hCW:ϊ C (F.biUnion id):=by
    rw[Ϗ]
    intro u hu hv
    obtain ⟨D,hD,hv⟩:=ϓ.mp hv
    exact Ϗ.mp (hCF D hD) hu hv
   have GM:(F.biUnion id).card=∑D∈F,D.card:=Qf hFd
   have Ed:(W.card:ζ)=(C.card:ζ)+∑D∈F,(D.card:ζ):=by
    dsimp[W]
    rw [ŗ hCW,GM,TN,ħ]
   rw[Ed]
   have hsum:0<=∑D∈F,(D.card:ζ):=Ϡ (λD _=>Ψ _)
   have yh:δ/4*(∑D∈F,(D.card:ζ))<=
     (∑D∈F,(D.card:ζ))*(δ-6*Δ'):=by nlinarith
   nlinarith
end ἀ.ἂ.ἃ
namespace ἀ.ἂ.ἃ
open Finset
variable {V:Type uV6} [ο V] {h:ℕ} {X:V ->κ h ->ζ}
lemma oL (hX:∀v,binary (X v))
  (q:ℕ) (δ Δ:ℕ ->ζ) (U:ℕ ->ν V) (F:ℕ ->ν (ν V))
  (hδ:∀i<q,0<δ i) (hΔ:∀i<q,2*δ i<=Δ i)
  (Eb:∀i≤q,0<=Δ i) (yo:∀i<q,6*Δ (i+1)<=δ i/2)
  (hUv:∀i<q,∀u∈U i,(ball u (δ i)).Valid X)
  (hUd:∀i<q,(U i:Κ V).Pairwise
   (λu v=>ϊ ((ball u (δ i)).support X) ((ball v (δ i)).support X)))
  (hFd:∀i<q,(F i:Κ (ν V)).Pairwise ϊ)
  (hF:∀i<q,∀D∈F i,D⊆U i∧D.Nonempty∧
   (∀u∈D,∀v∈D,af (X u) (X v)<=Δ i)∧36*Δ i<=(D.card:ζ)*δ i):
  ∃Z:ν (ἃ V),aI X Z∧
   (∑i∈í q,δ i*(∑D∈F i,(D.card:ζ)))/4<=bj (Δ q) Z:=by
 have hex:∀j≤q,∃Z:ν (ἃ V),aI X Z∧
   (∑i∈í j,δ i*(∑D∈F i,(D.card:ζ)))/4<=bj (Δ j) Z:=by
  intro j
  induction j with
  | zero=>
   intro _
   exact ⟨∅,rf,by simp[bj]⟩
  | succ j ih=>
   intro hj
   have hjq:j<q:=by omega
   obtain ⟨O,hO,Gk⟩:=ih (by omega)
   obtain ⟨Z,hZ,hZp⟩:=vj hX (hδ j hjq) (hΔ j hjq)
    (Eb (j+1) hj) (yo j hjq) (U j) (hUv j hjq) (hUd j hjq)
    (F j) (hFd j hjq) (hF j hjq) O hO ∅ (ł _) (by simp) (by simp)
   refine ⟨Z,hZ,?_⟩
   simp only[SB,Xa,þ,ϧ]at hZp
   rw [sum_range_succ]
   linarith
 exact hex q Å
structure cx (X:V ->κ h ->ζ) (δ Δ:ζ)where
 mf:ν (ν V)
 nonempty:mf.Nonempty
 Ἂ:0<δ
 pc:(mf:Κ (ν V)).Pairwise ϊ
 fX:(mf.biUnion id:Κ V).Pairwise
  (λu v=>ϊ ((ball u δ).support X) ((ball v δ).support X))
 qW:∀D∈mf,2<=D.card
 eT:∀D∈mf,∀u∈D,∀v∈D,af (X u) (X v)<=Δ
 wH:∀D∈mf,36*Δ<=(D.card:ζ)*δ
lemma cx.wF (hX:∀v,binary (X v)) {δ Δ:ζ}
  (F:cx X δ Δ) {u:V} (hu:u∈F.mf.biUnion id):
  (ball u δ).Valid X:=by
 obtain ⟨D,hD,huD⟩:=ϓ.mp hu
 have xu:=F.qW D hD
 obtain ⟨v,hv,hvu⟩:=Rv (by omega:1<D.card) u
 have hvU:v∈F.mf.biUnion id:=ϓ.mpr ⟨D,hD,hv⟩
 have AQ:=dz hX u v (F.fX hu hvU hvu.symm)
 refine ⟨Å,F.Ἂ,λ_=>rfl,⟨u,by simp[ball,bH]⟩,v,?_⟩
 change δ<=af (X v) (X u)
 rw [cp]
 linarith [F.Ἂ]
lemma cx.scale (hX:∀v,binary (X v)) {δ Δ:ζ}
  (F:cx X δ Δ):2*δ<=Δ:=by
 obtain ⟨D,hD⟩:=F.nonempty
 have xu:=F.qW D hD
 obtain ⟨u,hu⟩:=ϥ.mp (by omega:0<D.card)
 obtain ⟨v,hv,hvu⟩:=Rv (by omega:1<D.card) u
 have huU:u∈F.mf.biUnion id:=ϓ.mpr ⟨D,hD,hu⟩
 have hvU:v∈F.mf.biUnion id:=ϓ.mpr ⟨D,hD,hv⟩
 exact (dz hX u v (F.fX huU hvU hvu.symm)).trans
  (F.eT D hD u hu v hv)
end ἀ.ἂ.ἃ
namespace ἀ.ἅ
open Finset ἀ.ἂ ἀ.ἂ.ἃ
lemma ky {n m h:ℕ} (G:ἅ n m) {k:ℕ}
  (hk:G.aC k) (X:κ n ->κ h ->ζ) (hX:∀v,binary (X v))
  {O:ν (ἃ (κ n))} (hO:aI X O):
  (k:ζ)*bj 0 O<=∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 have hb:=G.jI hk X (λv=>aw (hX v))
  (λH:O=>X H.val.ἇ) (λH=>hX H.val.ἇ)
  (λH:O=>H.val.Ἁ) (λH:O=>H.val.Ἀ)
  (λH=>(hO.1 H.val H.property).2.1.le)
  (λH=>(hO.1 H.val H.property).2.2.2.1)
  (λH=>(hO.1 H.val H.property).2.2.2.2) ?_
 ·convert hb using 2
  rw [bj,Ă O (λH:ἃ (κ n)=>H.Ἀ-H.Ἁ)]
  apply Ρ rfl
  intro H hH
  simp only[capacity,Í,į]
  exact ú (sB (hO.1 H hH)).le
 ·intro H K hne w hw ya
  exact ù.mp (hO.2 H.property K.property (ž.ne hne))
   ⟨hw,ya.2.1,Γ ya.1⟩ ⟨hw,ya.2.2.2,Γ ya.2.2.1⟩
lemma oc {n m h:ℕ} (G:ἅ n m) {k:ℕ}
  (hk:G.aC k) (X:κ n ->κ h ->ζ) (hX:∀v,binary (X v))
  (q:ℕ) (δ Δ:ℕ ->ζ) (F:∀i,cx X (δ i) (Δ i))
  (yo:∀i,i+1<q ->Δ (i+1)<=δ i/12):
  (k:ζ)/4*(∑i∈í q,δ i*(∑D∈(F i).mf,(D.card:ζ)))<=
   ∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 let D:=λi=>if i<q then Δ i else 0
 have hD0:∀i≤q,0<=D i:=by
  intro i hi
  dsimp [D]
  split_ifs with hh
  ·linarith[(F i).scale hX,(F i).Ἂ]
  ·exact Å
 obtain ⟨Z,hZ,hZp⟩:=oL hX q δ D
  (λi=>(F i).mf.biUnion id) (λi=>(F i).mf)
  (λi _=>(F i).Ἂ)
  (λi hi=>by simpa[D,hi] using (F i).scale hX) hD0
  (by
   intro i hi
   dsimp [D]
   split_ifs with hh
   ·linarith[yo i hh]
   ·linarith[(F i).Ἂ])
  (λi _ u hu=>(F i).wF hX hu)
  (λi _=>(F i).fX)
  (λi _=>(F i).pc)
  (by
   intro i hi S hS
   refine ⟨?_,?_,?_,?_⟩
   ·intro u hu;exact ϓ.mpr ⟨S,hS,hu⟩
   ·exact ϥ.mp (by have:=(F i).qW S hS;omega)
   ·simpa[D,hi] using (F i).eT S hS
   ·simpa[D,hi] using (F i).wH S hS)
 simp only[D,VM,ite_false]at hZp
 have hmul:=Β hZp (Ψ k:(0:ζ)<=k)
 have HK:=G.ky hk X hX hZ
 nlinarith
end ἀ.ἅ
end ἁ
namespace ἁ
universe uE uι BP uV DZ uV2 uV3 uV4 uV5 uV6 HM uη
open scoped Classical
open Matrix
namespace ἀ.Spectral
open Finset LinearMap
open scoped InnerProductSpace
variable {E:Type uE} [OV E] [Pw ζ E]
 [ϋ ζ E]
def cD (T:E→ₗ[ζ] E):ζ:=ç ζ E (T.adjoint∘ₗ T)
lemma du {ι:Type uι} [σ ι] (b:PN ι ζ E) (T:E→ₗ[ζ] E):
  cD T=∑i,‖T (b i)‖^2:=by
 rw[cD,ő _ b]
 simp only[LinearMap.comp_apply,Pf,MY]
lemma vc (T:E→ₗ[ζ] E):0<=cD T:=by
 rw[du (Ŝ ζ E)]
 positivity
lemma tR (T:E→ₗ[ζ] E):cD T.adjoint=cD T:=by
 rw[cD,adjoint_adjoint,PA,cD]
omit [ϋ ζ E]in
lemma si (T:E→ₗ[ζ] E) {ι:Type BP} [σ ι] (b:PN ι ζ E):
  |LinearMap.trace ζ E T|<=∑i,‖T (b i)‖:=by
 rw[ő _ b]
 apply (Rn _ _).trans
 apply Ο
 intro i hi
 calc
  |⟪b i,T (b i)⟫_ℝ|<=‖b i‖*‖T (b i)‖:=abs_real_inner_le_norm _ _
  _=‖T (b i)‖:=by rw[b.orthonormal.norm_eq_one,Ϫ]
lemma gu (T:E→ₗ[ζ] E) (i:κ (υ ζ E)):
  ‖T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i)‖=T.singularValues i:=by
 let h:=T.isSymmetric_adjoint_comp_self
 let b:=h.eigenvectorBasis rfl
 have he:=h.apply_eigenvectorBasis rfl i
 have he':=Ν (λx=>⟪b i,x⟫_ℝ) he
 change ⟪b i,T.adjoint (T (b i))⟫_ℝ=⟪b i,h.eigenvalues rfl i•b i⟫_ℝ at he'
 rw[Pf,MY,Wh,
  MY,b.orthonormal.norm_eq_one,İ,Ϥ]at he'
 rw[T.singularValues_fin rfl i,<-he',Real.sqrt_sq (Â _)]
lemma mA (T:E→ₗ[ζ] E):
  |LinearMap.trace ζ E T|<=∑i:κ (υ ζ E),T.singularValues i:=by
 simpa only[gu] using si T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl)
lemma lR (T:E→ₗ[ζ] E):
  cD T=∑i:κ (υ ζ E),T.singularValues i^2:=by
 rw[du (T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl)]
 simp only[gu]
lemma nn (K:ć ζ E):K.starProjection.toLinearMap.IsSymmetric:=by
 intro u v
 exact K.inner_starProjection_left_eq_right u v
lemma uN (K:ć ζ E):
  K.starProjection.toLinearMap∘ₗ K.starProjection.toLinearMap=K.starProjection.toLinearMap:=by
 ext v
 exact K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem v)
lemma rK (K:ć ζ E):
  ç ζ E K.starProjection.toLinearMap=(υ ζ K:ζ):=by
 exact (show LinearMap.IsProj K K.starProjection.toLinearMap from
  ⟨K.starProjection_apply_mem,λv hv=>K.starProjection_eq_self_iff.mpr hv⟩).trace
lemma kR (K:ć ζ E) (v:E):
  ⟪v,K.starProjection v⟫_ℝ=‖K.starProjection v‖^2:=by
 rw[WE]
 exact K.re_inner_starProjection_eq_normSq v
lemma nN (K:ć ζ E) (T:E→ₗ[ζ] E):
  cD (K.starProjection.toLinearMap∘ₗ T)<=cD T:=by
 rw[du (Ŝ ζ E),du (Ŝ ζ E)]
 apply Ο
 intro i hi
 exact Ú (Â _) (K.norm_starProjection_apply_le _) 2
lemma qI (K:ć ζ E) (T:E→ₗ[ζ] E):
  cD (K.starProjection.toLinearMap∘ₗ T)=
   ç ζ E ((T∘ₗ T.adjoint)∘ₗ K.starProjection.toLinearMap):=by
 let P:=K.starProjection.toLinearMap
 have hP:P.adjoint=P:=(nn K).adjoint_eq
 have hPP:P∘ₗ P=P:=uN K
 change ç ζ E ((P∘ₗ T).adjoint∘ₗ (P∘ₗ T))=_
 have heq:(P∘ₗ T).adjoint∘ₗ (P∘ₗ T)=T.adjoint∘ₗ (P∘ₗ T):=by
  rw[adjoint_comp,hP]
  ext v
  change T.adjoint (P (P (T v)))=T.adjoint (P (T v))
  exact Ν T.adjoint (Ν (λf:E→ₗ[ζ] E=>f (T v)) hPP)
 rw[heq,PA,comp_assoc,PA]
lemma rk {d k:ℕ} (hk:k<=d) (s w:κ d ->ζ)
  (hs:WL s) (hn:∀i,0<=s i)
  (hw:∀i,0<=w i∧w i<=1)
  (hsum:(d -k:ℕ)<=∑i,w i):
  (∑i with k<=i.val,s i)<=∑i,s i*w i:=by
 classical
 by_cases hkd:k=d
 ·subst k
  have hz:ξ.filter (λi:κ d=>d<=i.val)=∅:=by
   apply RH
   intro i hi
   exact (VS i.isLt) (π.mp hi).2
  rw[hz,Sd]
  exact Ϡ (λi _=>ϐ (hn i) (hw i).1)
 have Iv:k<d:=ė hk hkd
 let c:=s ⟨k,Iv⟩
 let L:=ξ.filter (λi:κ d=>i.val<k)
 let R:=ξ.filter (λi:κ d=>k<=i.val)
 have hc:0<=c:=hn _
 have Fk:R.card=d -k:=by
  suffices L.card=k by
   have xu:=Os (s:=(ξ:ν (κ d))) (p:=λi=>i.val<k)
   simp only[á,ß,đ]at xu
   change L.card+R.card=d at xu
   omega
  change (ξ.filter (λi:κ d=>i.val<k)).card=k
  calc
   _=(ξ:ν (κ k)).card:=by
    apply card_bij (λi hi=>(⟨i.val,(π.mp hi).2⟩:κ k))
    ·intro i hi;exact Α _
    ·intro i hi j hj he;exact Xo (Ν (λx:κ k=>x.val) he)
    ·intro j hj
     refine ⟨⟨j.val,j.isLt.trans_le hk⟩,π.mpr ⟨Α _,j.isLt⟩,?_⟩
     rfl
   _=k:=by simp
 have yk (f:κ d ->ζ):(∑i∈L,f i)+(∑i∈R,f i)=∑i,f i:=by
  simpa only[L,R,đ] using (ON ξ (λi:κ d=>i.val<k) f)
 have hl:c*(∑i∈L,w i)<=∑i∈L,s i*w i:=by
  rw[ϙ]
  apply Ο
  intro i hi
  apply Υ (hs (by exact (π.mp hi).2.le)) (hw i).1
 have hr:(∑i∈R,s i) -∑i∈R,s i*w i<=c*((d -k:ℕ) -∑i∈R,w i):=by
  have xu:(R.card:ζ)=∑i∈R,(1:ζ):=by simp
  rw [<-Fk,xu,<-ï,<-ï,ϙ]
  apply Ο
  intro i hi
  have Ib:s i<=c:=hs (by exact (π.mp hi).2)
  have h:=Υ Ib (Ì.mpr (hw i).2)
  nlinarith
 have hwc:c*((d -k:ℕ) -∑i∈R,w i)<=c*∑i∈L,w i:=by
  apply Β _ hc
  have Ia:=yk w
  linarith
 have Ia:=yk (λi=>s i*w i)
 change (∑i∈R,s i)<=_
 linarith
lemma jG (T:E→ₗ[ζ] E) (i:κ (υ ζ E)):
  T.isSymmetric_adjoint_comp_self.eigenvalues rfl i=T.singularValues i^2:=by
 let h:=T.isSymmetric_adjoint_comp_self
 let b:=h.eigenvectorBasis rfl
 have he':=Ν (λx=>⟪b i,x⟫_ℝ) (h.apply_eigenvectorBasis rfl i)
 change ⟪b i,T.adjoint (T (b i))⟫_ℝ=⟪b i,h.eigenvalues rfl i•b i⟫_ℝ at he'
 rw[Pf,MY,Wh,
  MY,b.orthonormal.norm_eq_one,İ,Ϥ]at he'
 rw[<-he']
 exact Ν (λx:ζ=>x^2) (gu T i)
lemma ur (T:E→ₗ[ζ] E):
  ç ζ E T.adjoint=ç ζ E T:=by
 rw[ő _ (Ŝ ζ E),
  ő _ (Ŝ ζ E)]
 apply Ρ rfl
 intro i hi
 rw [Pf,WE]
lemma ig (K:ć ζ E) (T:E→ₗ[ζ] E):
  cD (K.starProjection.toLinearMap∘ₗ T)=
   ∑i:κ (υ ζ E),T.adjoint.singularValues i^2*
    ⟪T.adjoint.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i,
     K.starProjection (T.adjoint.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i)⟫_ℝ:=by
 let h:=T.adjoint.isSymmetric_adjoint_comp_self
 let b:=h.eigenvectorBasis rfl
 rw [qI,ő _ b]
 apply Ρ rfl
 intro i hi
 have he:(T∘ₗ T.adjoint) (b i)=h.eigenvalues rfl i•b i:=by
  calc
   _=(T.adjoint.adjoint∘ₗ T.adjoint) (b i):=by rw[adjoint_adjoint]
   _=_:=h.apply_eigenvectorBasis rfl i
 change ⟪b i,(T∘ₗ T.adjoint) (K.starProjection (b i))⟫_ℝ=_
 rw[<-T.isSymmetric_self_comp_adjoint,he,real_inner_smul_left,
  jG]
lemma pr (T C:E→ₗ[ζ] E) {k:ℕ}
  (hk:k<=υ ζ E) (hC:υ ζ (ţ C)<=k):
  (∑i:κ (υ ζ E)with k<=i.val,T.adjoint.singularValues i^2)<=
   cD (T -C):=by
 let K:=(ţ C)ᗮ
 let P:=K.starProjection.toLinearMap
 let b:=T.adjoint.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
 let w:=λi=>⟪b i,K.starProjection (b i)⟫_ℝ
 have hw (i:κ (υ ζ E)):0<=w i∧w i<=1:=by
  change 0<=⟪b i,K.starProjection (b i)⟫_ℝ∧_
  rw [kR]
  constructor
  ·positivity
  ·have hh:=K.norm_starProjection_apply_le (b i)
   rw [b.orthonormal.norm_eq_one]at hh
   dsimp [w]
   rw [kR]
   exact (Ú (Â _) hh 2).trans_eq (İ _)
 have hsum:((υ ζ E -k:ℕ):ζ)<=∑i,w i:=by
  have hh:=(ţ C).finrank_add_finrank_orthogonal
  have hd:υ ζ E -k<=υ ζ K:=by dsimp[K];omega
  calc
   _<=(υ ζ K:ζ):=by exact_mod_cast hd
   _=∑i,w i:=by rw[<-rK,ő _ b];rfl
 have hs:WL (λi:κ (υ ζ E)=>T.adjoint.singularValues i^2):=by
  intro i j hij
  exact Ú (T.adjoint.singularValues_nonneg _) (T.adjoint.singularValues_antitone hij) 2
 have hb:=rk hk (λi=>T.adjoint.singularValues i^2) w hs
  (λ_=>ϯ _) hw hsum
 have hPC:P∘ₗ C=0:=by
  ext x
  change K.starProjection (C x)=0
  apply K.starProjection_apply_eq_zero_iff.mpr
  change C x∈(ţ C)ᗮᗮ
  rw [Submodule.orthogonal_orthogonal]
  exact LinearMap.mem_range_self C x
 have heq:P∘ₗ (T -C)=P∘ₗ T:=by rw[comp_sub,hPC,į]
 calc
  _<=∑i:κ (υ ζ E),T.adjoint.singularValues i^2*w i:=hb
  _=cD (P∘ₗ T):=(ig K T).symm
  _=cD (P∘ₗ (T -C)):=Ν cD heq.symm
  _<=cD (T -C):=nN K (T -C)
omit [Pw ζ E] [ϋ ζ E]in
lemma uz {V:Type uV} [ο V] (F:ν V) (hF:F.Nonempty)
  (Y:V ->E) {δ:ζ} (hδ:0<=δ):
  ∃S:ν V,S⊆F∧S.Nonempty∧
   (∀u∈S,∀v∈S,u≠v ->δ<‖Y u -Y v‖)∧
   ∀u∈F,∃v∈S,‖Y u -Y v‖<=δ:=by
 classical
 let sep:ν V ->Prop:=λS=>∀u∈S,∀v∈S,u≠v ->δ<‖Y u -Y v‖
 let:DecidablePred sep:=λ_=>Classical.propDecidable _
 let good:=F.powerset.filter sep
 have yM:good.Nonempty:=⟨∅,π.mpr ⟨Ń.mpr (ł _),by simp[sep]⟩⟩
 obtain ⟨S,hS,xN⟩:=Pj good card yM
 obtain ⟨hSF,xI⟩:=π.mp hS
 have xw:∀u∈F,∃v∈S,‖Y u -Y v‖<=δ:=by
  intro u hu
  by_contra! hn
  have huS:u∉S:=by
   intro huS
   have h:=hn u huS
   simp only[Ů,Xl]at h
   linarith
  have Di:ϝ u S∈good:=by
   apply π.mpr
   refine ⟨Ń.mpr (insert_subset hu (Ń.mp hSF)),?_⟩
   intro x hx y hy hxy
   rcases Ϙ.mp hx with hxU| hxS
   ·subst x
    rcases Ϙ.mp hy with hyU| hyS
    ·exact (hxy hyU.symm).elim
    ·exact hn y hyS
   ·rcases Ϙ.mp hy with hyU| hyS
    ·subst y
     rw [norm_sub_rev];exact hn x hxS
    ·exact xI x hxS y hyS hxy
  have hh:=xN _ Di
  rw [Ng huS]at hh
  omega
 refine ⟨S,Ń.mp hSF,?_,xI,xw⟩
 obtain ⟨u,hu⟩:=hF
 obtain ⟨v,hv,_⟩:=xw u hu
 exact ⟨v,hv⟩
omit [Pw ζ E] [ϋ ζ E]in
lemma nE (x y:E):‖x-y‖^2<=2*(‖x‖^2+‖y‖^2):=by
 have hn:=norm_sub_le x y
 have hx:=Â x
 have hy:=Â y
 have hh:‖x-y‖^2<=(‖x‖+‖y‖)^2:=Ú (Â _) hn 2
 nlinarith [ϯ (‖x‖-‖y‖)]
omit [ϋ ζ E]in
lemma qo {ι:Type DZ} [σ ι] (b:Module.Basis ι ζ E)
  (T:E→ₗ[ζ] E) (K:ć ζ E) (h:∀i,T (b i)∈K):
  ţ T<=K:=by
 rintro _ ⟨x,rfl⟩
 rw [<-b.sum_repr x,À]
 apply K.sum_mem
 intro i hi
 rw [ĝ]
 exact K.smul_mem _ (h i)
omit [ϋ ζ E]in
lemma nU {V:Type uV2} [ο V] (S:ν V)
  (Y:V ->E) {yi:V} (zW:yi∈S):
  υ ζ (ċ ζ
   ((λv=>Y v -Y yi) '' (S:Κ V)))<=S.card -1:=by
 classical
 let A:=(S.erase yi).image (λv=>Y v -Y yi)
 have heq:ċ ζ ((λv=>Y v -Y yi) '' (S:Κ V))=
   ċ ζ (A:Κ E):=by
  apply Ϻ
  ·apply SS.mpr
   rintro _ ⟨v,hv,rfl⟩
   by_cases heq:v=yi
   ·simp[heq]
   ·exact Oa (Ε.mpr ⟨v,Ð.mpr ⟨heq,hv⟩,rfl⟩)
  ·apply UW
   intro x hx
   obtain ⟨v,hv,rfl⟩:=Ε.mp hx
   exact ⟨v,Ϯ hv,rfl⟩
 rw[heq]
 exact (Sb A).trans ((Ť).trans_eq (OM zW))
lemma iT {V:Type uV3} [ο V]
  (Y:V ->E) (u v:κ (υ ζ E) ->V)
  (b:PN (κ (υ ζ E)) ζ E)
  (T:E→ₗ[ζ] E) (hT:∀i,T (b i)=Y (u i) -Y (v i))
  {p:ℕ} (hp:1<=p) (hpd:p<=υ ζ E)
  {r:ζ} (hr:0<r)
  (hrT:32*(υ ζ E:ζ)*r=
   ∑i:κ (υ ζ E)with p -1<=i.val,T.adjoint.singularValues i^2):
  ∃S:ν V,S⊆(ξ.image u∪ξ.image v)∧p<S.card∧
   (∀x∈S,∀y∈S,x≠y ->2*Μ r<‖Y x -Y y‖):=by
 classical
 let F:=ξ.image u∪ξ.image v
 have hd:0<υ ζ E:=Õ (by omega) hpd
 have hF:F.Nonempty:=⟨u ⟨0,hd⟩,ĕ _ (Ε.mpr ⟨⟨0,hd⟩,Α _,rfl⟩)⟩
 obtain ⟨S,hSF,zU,xI,xw⟩:=uz F hF Y (show 0<=2*Μ r by positivity)
 refine ⟨S,hSF,?_,xI⟩
 by_contra! hSp
 obtain ⟨yi,zW⟩:=zU
 let c:V ->V:=λx=>if hx:x∈F then Ox (xw x hx)else yi
 have hcS (x:V):c x∈S:=by
  dsimp[c]
  split
  ·exact (ż (xw _ ‹_›)).1
  ·exact zW
 have BB (x:V) (hx:x∈F):‖Y x -Y (c x)‖^2<=4*r:=by
  have hh:=(ż (xw x hx)).2
  have he:c x=Ox (xw x hx):=Ų hx
  rw [he]
  have hsq:=Ú (Â _) hh 2
  nlinarith [ò hr.le]
 have hu (i):u i∈F:=ĕ _ (Ε.mpr ⟨i,Α _,rfl⟩)
 have hv (i):v i∈F:=Ľ _ (Ε.mpr ⟨i,Α _,rfl⟩)
 let C:=b.toBasis.constr ζ (λi=>Y (c (u i)) -Y (c (v i)))
 let K:=ċ ζ ((λx=>Y x -Y yi) '' (S:Κ V))
 have hCK:ţ C<=K:=by
  apply qo b.toBasis
  intro i
  change C (b.toBasis i)∈K
  rw [SF]
  have huK:Y (c (u i)) -Y yi∈K:=Oa ⟨_,hcS _,rfl⟩
  have hvK:Y (c (v i)) -Y yi∈K:=Oa ⟨_,hcS _,rfl⟩
  convert K.sub_mem huK hvK using 1;abel
 have Fs:υ ζ (ţ C)<=p -1:=
  (QL hCK).trans ((nU S Y zW).trans (Nat.sub_le_sub_right hSp 1))
 have yU:=pr T C ((Nat.sub_le p 1).trans hpd) Fs
 rw [<-hrT]at yU
 have Ej:cD (T -C)<=16*(υ ζ E:ζ)*r:=by
  have Ew (i:κ (υ ζ E)):‖(T -C) (b i)‖^2<=16*r:=by
   rw[LinearMap.sub_apply,hT]
   change‖(Y (u i) -Y (v i)) -C (b.toBasis i)‖^2<=_
   rw [SF]
   have heq:(Y (u i) -Y (v i)) -(Y (c (u i)) -Y (c (v i)))=
    (Y (u i) -Y (c (u i))) -(Y (v i) -Y (c (v i))):=by abel
   rw[heq]
   have hh:=nE (Y (u i) -Y (c (u i))) (Y (v i) -Y (c (v i)))
   linarith [BB (u i) (hu i),BB (v i) (hv i)]
  rw[du b]
  calc
   _<=∑i:κ (υ ζ E),(16*r):=Ο (λi _=>Ew i)
   _=_:=by simp;ring
 have hdr:(0:ζ)<υ ζ E:=by exact_mod_cast hd
 nlinarith [å hdr hr]
private def tail {d:ℕ} (s:κ d ->ζ) (p:ℕ):=∑i with p<=i.val+1,s i
private def block {d:ℕ} (s:κ d ->ζ) (p:ℕ):=∑i with p<=i.val+1∧i.val+1<2*p,s i
private lemma wv {d:ℕ} (s:κ d ->ζ) (p:ℕ):
  tail s p=block s p+tail s (2*p):=by
 classical
 have hh:=ON (ξ.filter (λi:κ d=>p<=i.val+1))
  (λi=>i.val+1<2*p) s
 have heq:(ξ.filter (λi:κ d=>p<=i.val+1)).filter (λi=>¬i.val+1<2*p)=
   ξ.filter (λi:κ d=>2*p<=i.val+1):=by
  ext i
  simp only[π,Α,ϱ]
  omega
 rw[heq]at hh
 simpa only[filter_filter,tail,block] using hh.symm
private lemma wj {d:ℕ} (s:κ d ->ζ) (p:ℕ):
  block s p^2<=(p:ζ)*tail (λi=>s i^2) p:=by
 classical
 let B:=ξ.filter (λi:κ d=>p<=i.val+1∧i.val+1<2*p)
 have xu:B.card<=p:=by
  have hh:B.card<=(í p).card:=by
   apply Uc (λi:κ d=>i.val+1-p)
   ·intro i hi
    have h:=(π.mp hi).2
    exact Ĝ.mpr (by dsimp;omega)
   ·intro i hi j hj hij
    have hi':=(π.mp hi).2
    have hj':=(π.mp hj).2
    apply Xo
    dsimp at hij
    omega
  simpa using hh
 have hsum:(∑i∈B,s i^2)<=tail (λi=>s i^2) p:=by
  apply ģ
  ·intro i hi;exact π.mpr ⟨Α _,(π.mp hi).2.1⟩
  ·intro i hi hn;positivity
 have hcs:=ŵ B s (λ_=>(1:ζ))
 simp only[Ϥ,İ,Ç,Ò,Ϥ]at hcs
 calc
  _<=(∑i∈B,s i^2)*(B.card:ζ):=hcs
  _<=tail (λi=>s i^2) p*(p:ζ):=
   Sw hsum (by exact_mod_cast xu) (by positivity)
    (Ϡ (λ_ _=>ϯ _))
  _=_:=ϣ _ _
lemma mT {d p₀ L:ℕ} (s:κ d ->ζ)
  (hs:∀i,0<=s i) (_hp₀:1<=p₀) (hL:0<L)
  (xw:d<2^L*p₀) (xx:0<tail s p₀):
  ∃p:ℕ,p₀<=p∧p<=d∧
   tail s p₀^2<=(L:ζ)^2*((p:ζ)*tail (λi=>s i^2) p):=by
 classical
 let p:ℕ ->ℕ:=λj=>2^j*p₀
 let M:ℕ ->ζ:=λj=>(p j:ζ)*tail (λi=>s i^2) (p j)
 obtain ⟨j,hj,xN⟩:=Pj (í L) M (nonempty_range_iff.mpr (Ğ hL))
 have hM:0<=M j:=ϐ (Ψ _) (Ϡ (λ_ _=>ϯ _))
 have hzero:tail s (p L)=0:=by
  apply Ţ
  intro i hi
  have hh:=(π.mp hi).2
  dsimp [p]at hh
  omega
 have Ex (i:ℕ):p (i+1)=2*p i:=by dsimp[p];rw[UB];ring
 have yk (i:ℕ):tail s (p i) -tail s (p (i+1))=block s (p i):=by
  rw[Ex,wv s (p i)]
  ring
 have hsum:(∑i∈í L,block s (p i))=tail s p₀:=by
  conv_lhs=>enter [2,i];rw[<-yk]
  rw [sum_range_sub',hzero]
  simp [p]
 have hbound (i:ℕ) (hi:i∈í L):block s (p i)<=Μ (M j):=by
  have hh:=(wj s (p i)).trans (xN i hi)
  have hn:0<=block s (p i):=Ϡ (λi _=>hs i)
  nlinarith [ò hM,Ę (M j)]
 have yZ:tail s p₀<=(L:ζ)*Μ (M j):=by
  rw[<-hsum]
  calc
   _<=∑i∈í L,Μ (M j):=Ο hbound
   _=_:=by simp
 have hsq:tail s p₀^2<=(L:ζ)^2*M j:=by
  have hh:=Ú xx.le yZ 2
  rw [ŏ,ò hM]at hh
  exact hh
 have hpd:p j<=d:=by
  by_contra! hpd
  have hzero:tail (λi=>s i^2) (p j)=0:=by
   apply Ţ
   intro i hi
   have hh:=(π.mp hi).2
   omega
  dsimp[M]at hsq
  rw [hzero,Í,Í]at hsq
  nlinarith
 refine ⟨p j,?_,hpd,hsq⟩
 have hpow:1<=2^j:=Nat.one_le_pow _ _ (by omega)
 simpa only[Ϫ,p] using (Nat.mul_le_mul_right p₀ hpow)
lemma kH {d:ℕ} (hd:0<d) (s:κ d ->ζ)
  (hs:∀i,0<=s i) {a τ:ζ} (ha:0<a) (ha1:a<=1) (hτ:0<τ)
  (yY:τ<=∑i,s i) (Jo:a*d*(∑i,s i^2)<=τ^2):
  ∃p L:ℕ,a*d/16<p∧p<=d∧0<L∧
   (L:ζ)<=5+Ι 2 (1/a)∧
   9*τ^2<=16*(L:ζ)^2*((p:ζ)*tail (λi=>s i^2) p):=by
 classical
 let f:=⌊a*d/16⌋₊
 let p₀:=f+1
 have hdr:(0:ζ)<d:=by exact_mod_cast hd
 have had:0<=a*d/16:=by positivity
 have hf:(f:ζ)<=a*d/16:=RU had
 have Gh:a*d/16<(p₀:ζ):=by simpa only[p₀,TN,VE] using Um (a*d/16)
 have Ca:1<=p₀:=by dsimp[p₀];omega
 have Ev:p₀<=d:=by
  have hf':(f:ζ)<d:=by nlinarith
  have hfn:f<d:=by exact_mod_cast hf'
  dsimp [p₀];omega
 let I:=ξ.filter (λi:κ d=>i.val<f)
 have xu:I.card<=f:=by
  have hh:I.card<=(í f).card:=by
   apply Uc (λi:κ d=>i.val)
   ·intro i hi;exact Ĝ.mpr (π.mp hi).2
   ·intro i hi j hj hij;exact Xo hij
  simpa using hh
 have Jn:∑i∈I,s i<=τ/4:=by
  have hcs:=ŵ I s (λ_=>(1:ζ))
  simp only[Ϥ,İ,Ç,Ò,Ϥ]at hcs
  have hsum:(∑i∈I,s i^2)<=∑i,s i^2:=
   ģ (ô _) (λi hi hn=>ϯ _)
  have Fb:(I.card:ζ)<=a*d/16:=(by exact_mod_cast xu:(I.card:ζ)<=f).trans hf
  have Ej:=Sw hsum Fb (Ψ _) (Ϡ (λ_ _=>ϯ _))
  have Ix:0<=∑i∈I,s i:=Ϡ (λi _=>hs i)
  nlinarith
 have yk:(∑i∈I,s i)+tail s p₀=∑i,s i:=by
  have hh:=ON ξ (λi:κ d=>i.val<f) s
  have heq:ξ.filter (λi:κ d=>¬i.val<f)=
    ξ.filter (λi:κ d=>p₀<=i.val+1):=by
   ext i
   simp only[π,Α,ϱ]
   dsimp [p₀]
   omega
  rw[heq]at hh
  exact hh
 have FV:3*τ/4<=tail s p₀:=by linarith
 let q:=d/p₀
 let L:=q.log2+1
 have hq:q≠0:=by
  have hqp:0<q:=Nat.div_pos Ev (by omega)
  omega
 have hL:0<L:=by dsimp[L];omega
 have xw:d<2^L*p₀:=by
  have hh:q<2^L:=(Nat.log2_lt hq).mp (by dsimp[L];omega)
  exact (Nat.div_lt_iff_lt_mul (by omega)).mp hh
 have Il:(0:ζ)<p₀:=by exact_mod_cast (show 0<p₀ by omega)
 have Eu:(q:ζ)<=16/a:=by
  have hh:(q:ζ)*p₀<=d:=by exact_mod_cast (Nat.div_mul_le_self d p₀)
  have hqn:(0:ζ)<=q:=Ψ _
  apply (Ä ha).mpr
  nlinarith
 have yC:(L:ζ)<=5+Ι 2 (1/a):=by
  have zX:(0:ζ)<q:=by exact_mod_cast (Qj hq)
  have Bu:=(SP (by norm_num:(1:ζ)<2) zX (by positivity:(0:ζ)<16/a)).mpr Eu
  have Jm:=Real.log2_le_logb q
  have EH:Ι 2 (16/a)=4+Ι 2 (1/a):=by
   rw[show (16:ζ)/a=2^4*(1/a) by ring,Xd (by norm_num) (Ğ (by positivity:(0:ζ)<1/a)),Real.logb_pow]
   norm_num
  rw[EH]at Bu
  dsimp [L]
  push_cast
  linarith
 obtain ⟨p,hpp,hpd,zY⟩:=mT s hs Ca hL xw (by linarith)
 refine ⟨p,L,Gh.trans_le (by exact_mod_cast hpp),hpd,hL,yC,?_⟩
 have HX:0<=tail s p₀:=by linarith
 have hh:=Ú (by positivity:0<=3*τ/4) FV 2
 nlinarith
lemma pd (T:E→ₗ[ζ] E):
  ç ζ E T^2<=(υ ζ E:ζ)*cD T:=by
 let b:=Ŝ ζ E
 have hh:=si T b
 have hn:0<=∑i,‖T (b i)‖:=Ϡ (λ_ _=>Â _)
 have hsq:=Ú (Vl _) hh 2
 have hcs:=ŵ ξ (λi=>‖T (b i)‖) (λ_=>(1:ζ))
 simp only[Ϥ,İ,Ç,á,ß,
  Ò,Ϥ]at hcs
 rw[<-du b]at hcs
 rw [WV]at hsq
 exact hsq.trans (hcs.trans_eq (ϣ _ _))
lemma nc {V:Type uV4} [ο V]
  (Y:V ->E) (u v:κ (υ ζ E) ->V)
  (b:PN (κ (υ ζ E)) ζ E)
  (T:E→ₗ[ζ] E) (hT:∀i,T (b i)=Y (u i) -Y (v i))
  {a:ζ} (ha:0<a) (yY:0< |LinearMap.trace ζ E T|)
  (yS:a*υ ζ E*cD T<=ç ζ E T^2):
  a<=1∧∃S:ν V,∃r:ζ,0<r∧
   S⊆(ξ.image u∪ξ.image v)∧2<=S.card∧
   a*υ ζ E/16<=S.card∧
   9*ç ζ E T^2<=
    512*υ ζ E*(5+Ι 2 (1/a))^2*(S.card*r)∧
   (∀x∈S,∀y∈S,x≠y ->2*Μ r<‖Y x -Y y‖):=by
 classical
 let d:=υ ζ E
 let τ:=|LinearMap.trace ζ E T|
 have FM:τ^2=ç ζ E T^2:=WV _
 have DK:0<τ^2:=ę yY
 have Bp:=pd T
 have hdn:(0:ζ)<d:=by
  have hf:=vc T
  dsimp [d]
  by_contra! hn
  have hz:(υ ζ E:ζ)=0:=Ϻ hn (Ψ _)
  rw [hz,þ]at Bp
  nlinarith
 have hd:0<d:=by exact_mod_cast hdn
 have DU:0<cD T:=by nlinarith
 have ha1:a<=1:=by
  have hh:0<(d:ζ)*cD T:=å hdn DU
  have hh':a*((d:ζ)*cD T)<=(d:ζ)*cD T:=by
   calc
    _=a*d*cD T:=by ring
    _<=ç ζ E T^2:=yS
    _<=_:=Bp
  exact (mul_le_mul_iff_left₀ hh).mp (by simpa only[ϣ,Ϫ] using hh')
 let s:=λi:κ d=>T.adjoint.singularValues i
 have hs (i:κ d):0<=s i:=T.adjoint.singularValues_nonneg i
 have hsum:τ<=∑i,s i:=by
  simpa only[ur] using mA T.adjoint
 have hsq:a*d*(∑i,s i^2)<=τ^2:=by
  rw[<-lR T.adjoint,tR,FM]
  exact yS
 obtain ⟨p,L,DP,hpd,hL,yC,zY⟩:=kH hd s hs ha ha1 yY hsum hsq
 have hpp:1<=p:=by
  have In:(0:ζ)<p:=Ė (by positivity) DP
  have:0<p:=by exact_mod_cast In
  omega
 let yp:=tail (λi=>s i^2) p
 have BV:0<yp:=by
  have hn:0<=yp:=Ϡ (λ_ _=>ϯ _)
  by_contra! hh
  have hz:yp=0:=Ϻ hh hn
  change 9*τ^2<=16*(L:ζ)^2*((p:ζ)*yp)at zY
  rw [hz,Í,Í]at zY
  nlinarith
 let r:=yp/(32*d)
 have hr:0<r:=ã BV (by positivity)
 have hrt:32*(d:ζ)*r=yp:=by dsimp[r];field_simp
 have heq:yp=
   ∑i:κ d with p-1<=i.val,T.adjoint.singularValues i^2:=by
  unfold yp tail
  apply Ρ
  ·ext i
   simp only[π,Α,ϱ]
   omega
  ·intro i hi;rfl
 obtain ⟨S,hSF,hpS,xI⟩:=iT Y u v b T hT hpp hpd hr (hrt.trans heq)
 have Gn:(p:ζ)<=S.card:=by exact_mod_cast hpS.le
 have hSr:0<=(S.card:ζ)*r:=ϐ (Ψ _) hr.le
 have hpr:(p:ζ)*r<=S.card*r:=Υ Gn hr.le
 have hLr:(0:ζ)<L:=by exact_mod_cast hL
 have Gz:0<=5+Ι 2 (1/a):=hLr.le.trans yC
 have IX:=Ú hLr.le yC 2
 refine ⟨ha1,S,r,hr,hSF,by omega,DP.le.trans Gn,?_,xI⟩
 have Ey:9*τ^2<=512*(d:ζ)*(L:ζ)^2*((p:ζ)*r):=by
  change 9*τ^2<=16*(L:ζ)^2*((p:ζ)*yp)at zY
  rw [<-hrt]at zY
  convert zY using 1;ring
 rw[<-FM]
 calc
  _<=512*(d:ζ)*(L:ζ)^2*((p:ζ)*r):=Ey
  _<=512*(d:ζ)*(L:ζ)^2*(S.card*r):=
   Β hpr (by positivity)
  _<=_:=Υ (Β IX (by positivity)) hSr
lemma la {a ε:ζ} (ha:0<a) (ha1:a<=1)
  (hε:0<ε) (BC:ε<1/3):
  ε^2*a^ε*(5+Ι 2 (1/a))^2<=16:=by
 let t:=Ö (1/a)
 have ht:0<=t:=WC (by exact (one_le_div ha).mpr ha1)
 have FQ:t=-Ö a:=by dsimp[t];rw[Xs (by norm_num) ha.ne'];simp
 have GA:(1/2:ζ)<=Ö 2:=by linarith[Real.log_two_gt_d9]
 have yC:5+Ι 2 (1/a)<=5+2*t:=by
  dsimp[Ι]
  have hh:t/Ö 2<=2*t:=(ϩ (by linarith:0<Real.log 2)).mpr (by nlinarith)
  linarith
 have Gz:0<=5+Ι 2 (1/a):=by
  have hh:=Ri (by norm_num:(1:ζ)<2) ((one_le_div ha).mpr ha1)
  linarith
 let z:=ε*t/2
 have hz:0<=z:=by dsimp[z];positivity
 have EP:ϸ (-z)<=1:=by rw[<-Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith)
 have he1:ϸ (-1)<=1/2:=by
  rw[Real.exp_neg]
  simpa only[WK] using
   (inv_anti₀ (by norm_num:(0:ζ)<2) (by linarith[Real.add_one_le_exp 1]:(2:ζ)<=Real.exp 1))
 have CZ:z*ϸ (-z)<=1/2:=(Real.mul_exp_neg_le_exp_neg_one z).trans he1
 have Ck:ε*(5+Ι 2 (1/a))*ϸ (-z)<=4:=by
  have hh:=Υ (Β yC hε.le) (TP (-z)).le
  have h5:=Β EP (show 0<=5*ε by positivity)
  dsimp [z]at CZ
  nlinarith
 have heq:ϸ (-z)^2=a^ε:=by
  rw[<-Real.exp_nat_mul,Real.rpow_def_of_pos ha]
  congr 1
  dsimp [z]
  rw [FQ]
  ring
 have hn:0<=ε*(5+Ι 2 (1/a))*ϸ (-z):=by positivity
 have hh:=Ú hn Ck 2
 rw [ŏ,ŏ,heq]at hh
 nlinarith
lemma lz {V:Type uV5} [ο V]
  (Y:V ->E) (u v:κ (υ ζ E) ->V)
  (b:PN (κ (υ ζ E)) ζ E)
  (T:E→ₗ[ζ] E) (hT:∀i,T (b i)=Y (u i) -Y (v i))
  {a ε:ζ} (ha:0<a) (yY:0< |LinearMap.trace ζ E T|)
  (yS:a*υ ζ E*cD T<=ç ζ E T^2)
  (hε:0<ε) (BC:ε<1/3):
  a<=1∧∃S:ν V,∃r:ζ,0<r∧
   S⊆(ξ.image u∪ξ.image v)∧2<=S.card∧
   ε^2*a*υ ζ E<=1024*S.card∧
   ε^2*a^ε*ç ζ E T^2<=
    1024*υ ζ E*(S.card*r)∧
   (∀x∈S,∀y∈S,x≠y ->2*Μ r<‖Y x -Y y‖):=by
 obtain ⟨ha1,S,r,hr,hSF,hS2,xu,yC,xI⟩:=
  nc Y u v b T hT ha yY yS
 have he2:ε^2<=64:=by nlinarith
 have hd:0<=(υ ζ E:ζ):=Ψ _
 have hSr:0<=(S.card:ζ)*r:=ϐ (Ψ _) hr.le
 have hpow:0<=ε^2*a^ε:=ϐ (ϯ _) (ð ha.le _)
 have hh:=Β yC hpow
 have hb:=Υ (la ha ha1 hε BC)
  (show 0<=512*(υ ζ E:ζ)*(S.card*r) by positivity)
 refine ⟨ha1,S,r,hr,hSF,hS2,?_,?_,xI⟩
 ·have hc:a*υ ζ E<=16*S.card:=by linarith
  have hh:=Β hc (ϯ ε)
  have hb:=Υ he2 (show 0<=16*(S.card:ζ) by positivity)
  nlinarith
 ·have h9:9*(ε^2*a^ε*ç ζ E T^2)<=
    8192*υ ζ E*(S.card*r):=by
   calc
    _<=ε^2*a^ε*
     (512*υ ζ E*(5+Ι 2 (1/a))^2*(S.card*r)):=by
      nlinarith only[hh]
    _=(ε^2*a^ε*(5+Ι 2 (1/a))^2)*
      (512*υ ζ E*(S.card*r)):=by ring
    _<=_:=by nlinarith only[hb]
  have hn:0<=(υ ζ E:ζ)*(S.card*r):=ϐ hd hSr
  nlinarith
lemma gS {V:Type uV6} {ι:Type HM} {η:Type uη} [ο V]
  [σ ι] [σ η] [ο ι] [ο η]
  (Y:V ->ϟ ζ η) (u v:ι ->V)
  (j:ι ->η) (hj:Ĺ j) {a ε:ζ}
  (ha:0<a) (hε:0<ε) (BC:ε<1/3)
  (xB:0<(∑i,(Y (u i) -Y (v i)).ofLp (j i))^2)
  (hbound:a*Λ ι*(∑i,‖Y (u i)-Y (v i)‖^2)<=
   (∑i,(Y (u i)-Y (v i)).ofLp (j i))^2):
  a<=1∧∃S:ν V,∃r:ζ,0<r∧
   S⊆(ξ.image u∪ξ.image v)∧2<=S.card∧
   ε^2*a*Λ ι<=1024*S.card∧
   ε^2*a^ε*(∑i,(Y (u i)-Y (v i)).ofLp (j i))^2<=
    1024*Λ ι*(S.card*r)∧
   (∀x∈S,∀y∈S,x≠y ->2*Μ r<‖Y x-Y y‖):=by
 classical
 let Y':V ->ϟ ζ ι:=λx=>ũ 2 (λi=>(Y x).ofLp (j i))
 let BL:=EuclideanSpace.basisFun ι ζ
 let T:=BL.toBasis.constr ζ (λi=>Y' (u i)-Y' (v i))
 have CM (i:ι):T (BL i)=Y' (u i)-Y' (v i):=
  BL.toBasis.constr_basis ζ _ i
 have htr:ç ζ (ϟ ζ ι) T=
   ∑i,(Y (u i)-Y (v i)).ofLp (j i):=by
  rw[ő _ BL]
  apply Ρ rfl
  intro i hi
  rw [CM,EuclideanSpace.basisFun_inner]
  rfl
 have hn (x y:V):‖Y' x-Y' y‖^2<=‖Y x-Y y‖^2:=by
  simp only[SA]
  change (∑i,‖(Y x-Y y).ofLp (j i)‖^2)<=∑i,‖(Y x-Y y).ofLp i‖^2
  rw [<-ŉ (f:=λi=>‖(Y x-Y y).ofLp i‖^2) hj.injOn]
  exact ģ (ô _) (by intros;positivity)
 have hf:cD T<=∑i,‖Y (u i)-Y (v i)‖^2:=by
  rw[du BL]
  exact Ο (λi _=>by rw[CM];exact hn _ _)
 let e:κ (υ ζ (ϟ ζ ι))≃ι:=
  (finCongr OX).trans (ĥ ι).symm
 let b:=BL.reindex e.symm
 have hT:∀i,T (b i)=Y' (u (e i))-Y' (v (e i)):=by
  intro i
  simpa only[b,OrthonormalBasis.reindex_apply,Equiv.symm_symm] using CM (e i)
 have yS:a*υ ζ (ϟ ζ ι)*cD T<=
   ç ζ (ϟ ζ ι) T^2:=by
  rw[htr,OX]
  exact (Β hf (by positivity)).trans hbound
 have yY:0< |LinearMap.trace ζ (ϟ ζ ι) T|:=by
  rw[htr]
  exact abs_pos.mpr (sq_pos_iff.mp xB)
 obtain ⟨ha1,S,r,hr,hSF,hS2,xu,yh,xI⟩:=
  lz Y' (u∘e) (v∘e) b T hT ha yY yS hε BC
 rw[htr,OX]at yh
 rw [OX]at xu
 refine ⟨ha1,S,r,hr,?_,hS2,xu,yh,?_⟩
 ·intro x hx
  rcases ώ.mp (hSF hx)with hh| hh
  ·obtain ⟨i,hi,rfl⟩:=Ε.mp hh
   exact ĕ _ (Ε.mpr ⟨e i,Α _,rfl⟩)
  ·obtain ⟨i,hi,rfl⟩:=Ε.mp hh
   exact Ľ _ (Ε.mpr ⟨e i,Α _,rfl⟩)
 ·intro x hx y hy hxy
  exact (xI x hx y hy hxy).trans_le ((Wv (Â _) (Â _)).mp (hn x y))
end ἀ.Spectral
end ἁ
namespace ἁ
universe uV uI uV2 uV3 uI2 uJ
open scoped Classical
open Matrix
namespace ἀ.ἂ
open Finset
open scoped Classical
variable {V:Type uV} {I:Type uI} [ο V] [ο I] {h:ℕ}
omit [ο V]in
lemma fp (X:V ->κ h ->ζ) (u v:V) {r:ζ}
  (xI:2*r<=af (X u) (X v)):
  ϊ ((ἃ.ball u r).support X) ((ἃ.ball v r).support X):=by
 apply ù.mpr
 intro z hz hz'
 have hx:=bL (X u) z (X v)
 rw [cp (X u) z]at hx
 have FH:=hz.2.1
 have FF:=hz'.2.1
 change af z (X u)<r at FH
 change af z (X v)<r at FF
 linarith
lemma rO (X:V ->κ h ->ζ) (F:ν V) (hF:F.Nonempty)
  {r:ζ} (hr:0<=r):
  ∃S:ν V,S⊆F∧S.Nonempty∧
   (∀u∈S,∀v∈S,u≠v ->r<af (X u) (X v))∧
   ∀u∈F,∃v∈S,af (X u) (X v)<=r:=by
 let sep:ν V ->Prop:=λS=>∀u∈S,∀v∈S,u≠v ->r<af (X u) (X v)
 let good:=F.powerset.filter sep
 have yM:good.Nonempty:=⟨∅,π.mpr ⟨Ń.mpr (ł _),by simp[sep]⟩⟩
 obtain ⟨S,hS,xN⟩:=Pj good card yM
 obtain ⟨hSF,xI⟩:=π.mp hS
 have xw:∀u∈F,∃v∈S,af (X u) (X v)<=r:=by
  intro u hu
  by_contra! hn
  have huS:u∉S:=by
   intro huS
   have hh:=hn u huS
   rw [bH]at hh
   linarith
  have Di:ϝ u S∈good:=by
   apply π.mpr
   refine ⟨Ń.mpr (insert_subset hu (Ń.mp hSF)),?_⟩
   intro x hx y hy hxy
   rcases Ϙ.mp hx with rfl| hxS
   ·rcases Ϙ.mp hy with rfl| hyS
    ·exact (hxy rfl).elim
    ·exact hn y hyS
   ·rcases Ϙ.mp hy with rfl| hyS
    ·rw[cp];exact hn x hxS
    ·exact xI x hxS y hyS hxy
  have hh:=xN _ Di
  rw [Ng huS]at hh
  omega
 refine ⟨S,Ń.mp hSF,?_,xI,xw⟩
 obtain ⟨u,hu⟩:=hF
 obtain ⟨v,hv,_⟩:=xw u hu
 exact ⟨v,hv⟩
omit [ο V]in
lemma oV (S:ν V) (T:ν I) (f:V ->I)
  (hf:∀u∈S,f u∈T) (w:I ->ζ) (hw:∀i∈T,0<w i)
  {c:ζ} (hc:0<c):
  ∃J:ν I,J⊆T∧
   (∀i∈J,(S.filter (λu=>f u=i)).Nonempty∧
    c*w i<=((S.filter (λu=>f u=i)).card:ζ))∧
   (S.card:ζ)-c*(∑i∈T,w i)<=∑i∈J,((S.filter (λu=>f u=i)).card:ζ):=by
 let J:=T.filter (λi=>c*w i<=((S.filter (λu=>f u=i)).card:ζ))
 have hsum:(∑i∈T,((S.filter (λu=>f u=i)).card:ζ))=S.card:=by
  rw[<-ħ]
  congr 1
  exact sum_card_fiberwise_eq_card_filter S T f|>.trans (by
   congr 1
   exact filter_eq_self.mpr hf)
 refine ⟨J,ϕ _ _,?_,?_⟩
 ·intro i hi
  obtain ⟨hi,hci⟩:=π.mp hi
  refine ⟨ϥ.mp ?_,hci⟩
  have hh:=å hc (hw i hi)
  have:(0:ζ)<(S.filter (λu=>f u=i)).card:=hh.trans_le hci
  exact_mod_cast this
 ·have hbound:∑i∈T,((S.filter (λu=>f u=i)).card:ζ)<=
    (∑i∈T,if i∈J then ((S.filter (λu=>f u=i)).card:ζ)else 0)+c*(∑i∈T,w i):=by
   rw[ϙ,<-Á]
   apply Ο
   intro i hi
   by_cases hiJ:i∈J
   ·rw[ϭ hiJ]
    linarith [å hc (hw i hi)]
   ·rw[Ϭ hiJ,é]
    exact XC (ó (λhh=>hiJ (π.mpr ⟨hi,hh⟩)))
  rw[hsum]at hbound
  have he:(∑i∈T,if i∈J then ((S.filter (λu=>f u=i)).card:ζ)else 0)=
    ∑i∈J,((S.filter (λu=>f u=i)).card:ζ):=by
   rw[<-Ã]
   congr 1
   exact filter_mem_eq_inter.trans (inter_eq_right.mpr (ϕ _ _))
  rw[he]at hbound
  linarith
end ἀ.ἂ
namespace ἀ.ἂ
open Finset ἃ
open scoped Classical
variable {V:Type uV2} [ο V] {h:ℕ} {X:V ->κ h ->ζ}
lemma sa (S W:ν V) (hS:S.Nonempty) (hW:W.Nonempty)
  {δ D:ζ} (hδ:0<δ) (hD:δ<=D)
  (xI:(S:Κ V).Pairwise (λu v=>
   ϊ ((ball u δ).support X) ((ball v δ).support X)))
  (xw:∀u∈S,∃v∈W,af (X u) (X v)<=3*D)
  (xF:432*D*(W.card:ζ)<=δ*(S.card:ζ)):
  ∃F:cx X δ (6*D),
   δ*(S.card:ζ)/2<=δ*(∑B∈F.mf,(B.card:ζ)):=by
 have hD0:0<D:=hδ.trans_le hD
 obtain ⟨w0,hw0⟩:=hW
 have hex:∀u:V,∃v∈W,u∈S ->af (X u) (X v)<=3*D:=by
  intro u
  by_cases hu:u∈S
  ·obtain ⟨v,hv,hvu⟩:=xw u hu
   exact ⟨v,hv,λ_=>hvu⟩
  ·exact ⟨w0,hw0,λhh=>(hu hh).elim⟩
 choose f hfW Cs using hex
 let fiber:=λi=>S.filter (λu=>f u=i)
 let c:ζ:=216*D/δ
 have hc:0<c:=by dsimp[c];positivity
 obtain ⟨J,hJW,hJ,xO⟩:=oV S W f (λu _=>hfW u)
  (λ_=>(1:ζ)) (λ_ _=>Ū) hc
 have Br:(∑i∈J,((fiber i).card:ζ))>=(S.card:ζ)/2:=by
  have Ae:c*(W.card:ζ)<=(S.card:ζ)/2:=by
   dsimp[c]
   rw [ź]
   apply (ϩ hδ).mpr
   nlinarith
  simp only[Ç,Ò,Ϥ]at xO
  dsimp [fiber]
  linarith
 have IY:J.Nonempty:=by
  by_contra hh
  rw [MU.mp hh,Sd]at Br
  have hs0:(0:ζ)<S.card:=by exact_mod_cast ϥ.mpr hS
  linarith
 have hinj:ý fiber J:=by
  intro i hi j hj hij
  obtain ⟨u,hu⟩:=(hJ i hi).1
  have huj:u∈fiber j:=hij▸hu
  exact (π.mp hu).2.symm.trans (π.mp huj).2
 have zr:∀i∈J,fiber i⊆S:=λi _=>ϕ _ _
 let F:cx X δ (6*D):={
  mf:=J.image fiber
  nonempty:=IY.image fiber
  Ἂ:=hδ
  pc:=by
   intro A hA B hB hAB
   obtain ⟨i,hi,rfl⟩:=Ε.mp hA
   obtain ⟨j,hj,rfl⟩:=Ε.mp hB
   apply Ϗ.mpr
   intro u hui huj
   have hij:=(π.mp hui).2.symm.trans (π.mp huj).2
   exact hAB (Ν fiber hij)
  fX:=by
   intro u hu v hv huv
   obtain ⟨A,hA,huA⟩:=ϓ.mp hu
   obtain ⟨B,hB,hvB⟩:=ϓ.mp hv
   obtain ⟨i,hi,rfl⟩:=Ε.mp hA
   obtain ⟨j,hj,rfl⟩:=Ε.mp hB
   exact xI (zr i hi huA) (zr j hj hvB) huv
  qW:=by
   intro A hA
   obtain ⟨i,hi,rfl⟩:=Ε.mp hA
   have hh:=(hJ i hi).2
   have JS:(216:ζ)<=c:=(Ä hδ).mpr (by nlinarith)
   have:(2:ζ)<=(fiber i).card:=by dsimp[fiber];nlinarith
   exact_mod_cast this
  eT:=by
   intro A hA u hu v hv
   obtain ⟨i,hi,rfl⟩:=Ε.mp hA
   have hui:=(π.mp hu).2
   have hvi:=(π.mp hv).2
   have hu':=Cs u (zr i hi hu)
   have hv':=Cs v (zr i hi hv)
   rw [hui]at hu'
   rw [hvi,cp (X v) (X i)]at hv'
   have FO:=bL (X u) (X i) (X v)
   linarith
  wH:=by
   intro A hA
   obtain ⟨i,hi,rfl⟩:=Ε.mp hA
   have hh:=(hJ i hi).2
   rw [Ϥ]at hh
   have hm:=(ϩ hδ).mp hh
   nlinarith}
 refine ⟨F,?_⟩
 have he:(∑B∈F.mf,(B.card:ζ))=∑i∈J,((fiber i).card:ζ):=
  ŉ hinj
 rw[he]
 nlinarith [Β Br hδ.le]
end ἀ.ἂ
namespace ἀ.ἂ
open Finset ἃ
open scoped Classical
variable {V:Type uV3} {I:Type uI2} {J:Type uJ} [ο V] [σ I] [σ J]
 [ο I] [ο J] {h:ℕ}
lemma lN (X:V ->κ h ->ζ) (Y:V ->ϟ ζ J)
  (u v:I ->V) (j:I ->J) (hj:Ĺ j)
  (hN:0<Λ I) {a ε c₁:ζ}
  (ha:0<a) (hε:0<ε) (BC:ε<1/3) (hc:0<c₁)
  (yX:∀i,0<=(Y (u i)-Y (v i)).ofLp (j i)∧
   c₁<=((Y (u i)-Y (v i)).ofLp (j i))^2)
  (hbound:a*Λ I*(∑i,‖Y (u i)-Y (v i)‖^2)<=
   (∑i,(Y (u i)-Y (v i)).ofLp (j i))^2)
  (xA:∀x y,‖Y x-Y y‖^2<=af (X x) (X y)):
  a<=1∧∃S:ν V,∃δ:ζ,0<δ∧
   S⊆(ξ.image u∪ξ.image v)∧2<=S.card∧
   ε^2*a*Λ I<=1024*S.card∧
   (S.card:ζ)*δ=a^ε*c₁*Λ I/(1024/ε^2)∧
   (S:Κ V).Pairwise (λx y=>
    ϊ ((ball x δ).support X) ((ball y δ).support X)):=by
 let N:ζ:=Λ I
 let A:ζ:=∑i,(Y (u i)-Y (v i)).ofLp (j i)
 have hN0:0<N:=by dsimp[N];exact_mod_cast hN
 have Gc:∀i,Μ c₁<=(Y (u i)-Y (v i)).ofLp (j i):=by
  intro i
  exact (Tu).mpr ⟨(yX i).1,(yX i).2⟩
 have hsum:N*Μ c₁<=A:=by
  simpa only[Ç,Ò,á,N,A] using Ο (λi (_:i∈ξ)=>Gc i)
 have hA0:0<A:=(å hN0 (Real.sqrt_pos.mpr hc)).trans_le hsum
 have hA2:c₁*N^2<=A^2:=by
  have hh:=Wv (by positivity:0<=N*Real.sqrt c₁) hA0.le|>.mpr hsum
  rw [ŏ,ò hc.le]at hh
  nlinarith
 obtain ⟨ha1,S,r,hr,hSF,hS2,xu,yh,xI⟩:=
  ἀ.Spectral.gS Y u v j hj ha hε BC
   (by change 0<A^2;positivity) hbound
 have hS0:(0:ζ)<S.card:=by exact_mod_cast (by omega:0<S.card)
 have he2:0<ε^2:=ę hε
 have hpow:0<a^ε:=ϳ ha _
 let C:ζ:=1024/ε^2
 have hC:0<C:=by dsimp[C];positivity
 let w:=a^ε*c₁*N/C
 let δ:=w/S.card
 have hw:0<w:=by dsimp[w];positivity
 have hδ:0<δ:=ã hw hS0
 have Jz:w<=(S.card:ζ)*r:=by
  have hh:=Β hA2 (show 0<=ε^2*a^ε by positivity)
  change ε^2*a^ε*A^2<=1024*N*(S.card*r)at yh
  have hh':ε^2*a^ε*c₁*N<=1024*(S.card*r):=by
   apply (ē hN0).mp
   nlinarith
  dsimp[w,C]
  exact (ϩ (ã (by norm_num) he2)).mpr (by
   rw[<-ņ]
   apply (Ä he2).mpr
   nlinarith)
 have Jx:δ<=r:=(ϩ hS0).mpr (by nlinarith)
 refine ⟨ha1,S,δ,hδ,hSF,hS2,xu,?_,?_⟩
 ·dsimp[δ,w,C,N]
  field_simp
 ·intro x hx y hy hxy
  apply fp
  have hh:=xI x hx y hy hxy
  have hh':=xA x y
  have hs:(Μ r)^2=r:=ò hr.le
  have ys:=Â (Y x-Y y)
  have xp:=Ę r
  nlinarith
end ἀ.ἂ
end ἁ
namespace ἁ
open scoped Classical
open Matrix
namespace ἀ.ἅ
open Finset
variable {n m:ℕ} (G:ἅ n m)
def ah (A:ν (κ n)):ν (κ m):=
 ξ.filter (λe=>G.Ἃ e∈A∧G.Ἄ e∈A)
def aF (A:ν (κ n)) (q:ζ):Prop:=
 ∀S:ν (κ n),S.Nonempty ->S⊂A ->q<=(G.cut (G.ah A) S).card
lemma ay (A:ν (κ n)) (e:κ m):
 e∈G.ah A↔G.Ἃ e∈A∧G.Ἄ e∈A:=by simp[ah]
lemma pM {A S:ν (κ n)} (hS:S⊆A):
  ((G.ah A).card:ζ)=(G.ah S).card+
   (G.ah (A\S)).card+(G.cut (G.ah A) S).card:=by
 have heq:G.ah A=G.ah S∪G.ah (A\S)∪G.cut (G.ah A) S:=by
  ext e
  simp only[ώ,ay,cut,π]
  simp only[Φ]
  constructor
  ·intro h
   by_cases hl:G.Ἃ e∈S<;>by_cases hr:G.Ἄ e∈S<;>tauto
  ·intro h
   rcases h with ((h| h)| h)
   ·exact ⟨hS h.1,hS h.2⟩
   ·exact ⟨h.1.1,h.2.1⟩
   ·exact h.1
 have hd:ϊ (G.ah S) (G.ah (A\S)):=by
  rw[Ϗ]
  intro e he hf
  rw [ay]at he hf
  exact (Φ.mp hf.1).2 he.1
 have hd':ϊ (G.ah S∪G.ah (A\S)) (G.cut (G.ah A) S):=by
  rw[Ϗ]
  intro e he hf
  have hc:=(π.mp hf).2
  rcases ώ.mp he with he| he
  ·rw[ay]at he
   tauto
  ·rw[ay]at he
   have hl:=(Φ.mp he.1).2
   have hr:=(Φ.mp he.2).2
   tauto
 have hc:(G.ah A).card=(G.ah S).card+
   (G.ah (A\S)).card+(G.cut (G.ah A) S).card:=by
  conv_lhs=>rw[heq]
  rw [ŗ hd',ŗ hd]
 exact_mod_cast hc
def bP (A:ν (κ n)) (P:ν (ν (κ n))):Prop:=
 (∀B∈P,B.Nonempty∧B⊆A)∧
 (P:Κ (ν (κ n))).Pairwise ϊ∧P.biUnion id=A
lemma jx {A:ν (κ n)} (hA:A.Nonempty):
  bP A {A}:=by
 refine ⟨?_,?_,by simp⟩
 ·intro B hB
  have heq:=ϖ.mp hB
  subst B
  exact ⟨hA,Subset.rfl⟩
 ·intro B hB C hC hne
  exact (hne ((ϖ.mp hB).trans (ϖ.mp hC).symm)).elim
lemma mx {A B:ν (κ n)} {P Q:ν (ν (κ n))}
  (hP:bP A P) (hQ:bP B Q) (hAB:ϊ A B):
  bP (A∪B) (P∪Q)∧ϊ P Q:=by
 have hd:∀S∈P,∀T∈Q,ϊ S T:=by
  intro S hS T hT
  exact hAB.mono (hP.1 S hS).2 (hQ.1 T hT).2
 have hPQ:ϊ P Q:=by
  rw[Ϗ]
  intro S hS hT
  obtain ⟨u,hu⟩:=(hP.1 S hS).1
  exact Ϗ.mp (hd S hS S hT) hu hu
 refine ⟨⟨?_,?_,?_⟩,hPQ⟩
 ·intro S hS
  rcases ώ.mp hS with hS| hS
  ·exact ⟨(hP.1 S hS).1,((hP.1 S hS).2).trans (Pu)⟩
  ·exact ⟨(hQ.1 S hS).1,((hQ.1 S hS).2).trans (Sn)⟩
 ·intro S hS T hT hne
  rcases ώ.mp hS with hS| hS<;>rcases ώ.mp hT with hT| hT
  ·exact hP.2.1 hS hT hne
  ·exact hd S hS T hT
  ·exact (hd T hT S hS).symm
  ·exact hQ.2.1 hS hT hne
 ·rw[union_biUnion,hP.2.2,hQ.2.2]
lemma oK (A:ν (κ n)) (hA:A.Nonempty) {q:ζ} (_hq:0<=q):
  ∃P:ν (ν (κ n)),bP A P∧
   (∀B∈P,G.aF B q)∧
   ((G.ah A).card:ζ)-(∑B∈P,((G.ah B).card:ζ))<=q*((P.card:ζ)-1):=by
 induction A using Nu with
 | _ A ih=>
  by_cases xo:G.aF A q
  ·exact ⟨{A},jx hA,by simpa,by simp⟩
  ·obtain ⟨S,zU,hSA,xS⟩:∃S,S.Nonempty∧S⊂A∧
     ((G.cut (G.ah A) S).card:ζ)<q:=by
    simp only[aF,not_forall,ı]at xo
    obtain ⟨S,zU,hSA,xS⟩:=xo
    exact ⟨S,zU,hSA,xS⟩
   have hRA:A\S⊂A:=by
    apply Ü.mpr
    refine ⟨à,?_⟩
    intro heq
    obtain ⟨u,hu⟩:=zU
    have:u∈A\S:=heq.symm▸hSA.subset hu
    exact (Φ.mp this).2 hu
   have IP:(A\S).Nonempty:=by
    apply Sm.mpr
    intro hh
    exact (Ü.mp hSA).2 (Pc hSA.subset hh)
   obtain ⟨P,hP,hPc,hPb⟩:=ih S hSA zU
   obtain ⟨Q,hQ,hQc,hQb⟩:=ih (A\S) hRA IP
   obtain ⟨hPQ,xE⟩:=mx hP hQ (disjoint_sdiff_self_right)
   have xw:S∪(A\S)=A:=union_sdiff_of_subset hSA.subset
   rw [xw]at hPQ
   refine ⟨P∪Q,hPQ,?_,?_⟩
   ·intro B hB
    rcases ώ.mp hB with hB| hB
    ·exact hPc B hB
    ·exact hQc B hB
   ·rw[Ŋ xE,ŗ xE,TN]
    have he:=G.pM hSA.subset
    linarith
end ἀ.ἅ
namespace ἀ.ἅ
open Finset
variable {n m:ℕ} (G:ἅ n m)
def lW (A:ν (κ n)) (e:κ m):ζ:=
 (if G.Ἃ e∈A then 1 else 0)+(if G.Ἄ e∈A then 1 else 0)
def volume (R A:ν (κ n)):ζ:=∑e∈G.ah R,G.lW A e
lemma gK {A:ν (κ n)} {P:ν (ν (κ n))}
  (hP:bP A P) (v:κ n):
  (∑B∈P,if v∈B then (1:ζ)else 0)=if v∈A then (1:ζ)else 0:=by
 by_cases hv:v∈A
 ·obtain ⟨B,hB,hvB⟩:=ϓ.mp (hP.2.2.symm▸hv)
  rw [ϭ hv,QV B]
  ·exact ϭ hvB
  ·intro C hC hCB
   have hvC:v∉C:=λhh=>Ϗ.mp (hP.2.1 hC hB hCB) hh hvB
   simp [hvC]
  ·exact λhh=>(hh hB).elim
 ·rw[Ϭ hv]
  apply Ţ
  intro B hB
  exact Ϭ (λhh=>hv ((hP.1 B hB).2 hh))
lemma rl {A R:ν (κ n)} {P:ν (ν (κ n))}
  (hP:bP A P):(∑B∈P,G.volume R B)=G.volume R A:=by
 simp only[volume]
 rw [ü]
 apply Ρ rfl
 intro e he
 simp only[lW,Á]
 rw [gK hP,gK hP]
lemma iO {A B:ν (κ n)} (hBA:B⊆A):
  G.volume A B=((G.cut (G.ah A) B).card:ζ)+2*(G.ah B).card:=by
 have xu (E:ν (κ m)):(E.card:ζ)=∑e:κ m,if e∈E then (1:ζ)else 0:=by simp
 rw [xu,xu,ϙ,<-Á]
 simp only[volume,ah,Ã]
 apply Ρ rfl
 intro e he
 simp only[lW,cut,π,Α,ϱ]
 have hl:=hBA (x:=G.Ἃ e)
 have hr:=hBA (x:=G.Ἄ e)
 by_cases hlA:G.Ἃ e∈A<;>by_cases hrA:G.Ἄ e∈A<;>
  by_cases hlB:G.Ἃ e∈B<;>by_cases hrB:G.Ἄ e∈B<;>
   norm_num[*]at*
lemma qR {A B:ν (κ n)} (_hBA:B⊆A):
  G.cut (G.ah A) (A\B)=G.cut (G.ah A) B:=by
 ext e
 simp only[cut,π,ay,Φ]
 tauto
lemma iE {A T:ν (κ n)} {k:ζ}
  (hk:0<k) (xo:G.aF A k) (hT:T.Nonempty) (hTA:T⊂A):
  ∃P:ν (ν (κ n)),bP (A\T) P∧
   (∀B∈P,G.aF B (k/4))∧
   (P.card:ζ)*k<=2*(G.cut (G.ah A) T).card:=by
 have hR:(A\T).Nonempty:=by
  apply Sm.mpr
  intro hh
  exact (Ü.mp hTA).2 (Pc hTA.subset hh)
 obtain ⟨P,hP,hPc,Ae⟩:=G.oK (A\T) hR (by positivity:0<=k/4)
 have hBA:∀B∈P,B⊆A:=λB hB=>((hP.1 B hB).2).trans à
 have Jp:(P.card:ζ)*k<=∑B∈P,((G.cut (G.ah A) B).card:ζ):=by
  calc
   _=∑B∈P,k:=by simp
   _<=_:=by
    apply Ο
    intro B hB
    apply xo B (hP.1 B hB).1
    refine Ü.mpr ⟨hBA B hB,?_⟩
    intro heq
    obtain ⟨v,hv⟩:=hT
    have hh:=(hP.1 B hB).2 (heq.symm▸hTA.subset hv)
    exact (Φ.mp hh).2 hv
 have JA:(∑B∈P,((G.cut (G.ah A) B).card:ζ))+
   2*(∑B∈P,((G.ah B).card:ζ))=
   ((G.cut (G.ah A) T).card:ζ)+2*(G.ah (A\T)).card:=by
  calc
   _=∑B∈P,G.volume A B:=by
    rw[ϙ,<-Á]
    exact Ρ rfl (λB hB=>(G.iO (hBA B hB)).symm)
   _=G.volume A (A\T):=G.rl hP
   _=_:=by rw[G.iO à,G.qR hTA.subset]
 refine ⟨P,hP,hPc,?_⟩
 nlinarith
end ἀ.ἅ
namespace ἀ.ἅ
open Finset
structure ἄ (n:ℕ)where
 nodes:ν (ν (κ n))
 nonempty:∀A∈nodes,A.Nonempty
 nh:ξ∈nodes
 wy:∀v,{v}∈nodes
 qB:∀A∈nodes,∀B∈nodes,A⊆B∨B⊆A∨ϊ A B
 parent:ν (κ n) ->ν (κ n)
 py:∀A∈nodes,A≠ξ ->parent A∈nodes
 gE:∀A∈nodes,A≠ξ ->A⊂parent A
 fM:∀A∈nodes,A≠ξ ->∀B∈nodes,A⊂B ->parent A⊆B
end ἀ.ἅ
namespace ἀ.ἅ
open Finset ἀ.ἂ
variable {n m h:ℕ} (G:ἅ n m)
lemma lD {R L:ν (κ n)} {q a b:ζ}
  (f:κ n ->ζ) (hab:a<=b) (xo:G.aF R q)
  (hu:∃u∈R,u∈L∧f u<=a) (hv:∃v∈R,b<=f v)
  (AG:∀e∈G.ah R,
   ((G.Ἃ e∈L∧G.Ἄ e∉L)∨(G.Ἄ e∈L∧G.Ἃ e∉L)) ->
   b<=f (G.Ἃ e)∧b<=f (G.Ἄ e)):
  q*(b-a)<=∑e∈G.ah L,
   |clamp a b (f (G.Ἃ e))-clamp a b (f (G.Ἄ e))|:=by
 have hh:=mr (k:=q) (λe:G.ah L=>G.Ἃ e)
  (λe:G.ah L=>G.Ἄ e) (λv=>clamp a b (f v)) hab
 rw[<-Ă]
 apply hh
 intro t ht
 let S:=R.filter (λv=>v∈L∧f v<t)
 have hSR:S⊆R:=ϕ _ _
 have hSn:S.Nonempty:=by
  obtain ⟨u,huR,huL,hu⟩:=hu
  exact ⟨u,π.mpr ⟨huR,huL,Ė hu ht.1⟩⟩
 have CN:S⊂R:=by
  apply Ü.mpr
  refine ⟨hSR,?_⟩
  intro heq
  obtain ⟨v,hvR,hv⟩:=hv
  have hh:=(π.mp (heq.symm▸hvR)).2.2
  linarith [ht.2]
 have hc:=xo S hSn CN
 have Bz:∀e∈G.cut (G.ah R) S,e∈G.ah L∧
   ((f (G.Ἃ e)<t∧¬f (G.Ἄ e)<t)∨
    (f (G.Ἄ e)<t∧¬f (G.Ἃ e)<t)):=by
  intro e he
  obtain ⟨heR,xS⟩:=π.mp he
  obtain ⟨hlR,hrR⟩:=(G.ay _ _).mp heR
  rcases xS with xS| xS
  ·have hl:=(π.mp xS.1).2
   have hrL:G.Ἄ e∈L:=by
     by_contra hh
     have hp:=(AG e heR (Θ ⟨hl.1,hh⟩)).1
     linarith [ht.2,hl.2]
   have hr:¬f (G.Ἄ e)<t:=λhh=>xS.2 (π.mpr ⟨hrR,hrL,hh⟩)
   exact ⟨(G.ay _ _).mpr ⟨hl.1,hrL⟩,Θ ⟨hl.2,hr⟩⟩
  ·have hr:=(π.mp xS.1).2
   have hlL:G.Ἃ e∈L:=by
     by_contra hh
     have hp:=(AG e heR (Γ ⟨hr.1,hh⟩)).2
     linarith [ht.2,hr.2]
   have hl:¬f (G.Ἃ e)<t:=λhh=>xS.2 (π.mpr ⟨hlR,hlL,hh⟩)
   exact ⟨(G.ay _ _).mpr ⟨hlL,hr.1⟩,Γ ⟨hr.2,hl⟩⟩
 have xu:(G.cut (G.ah R) S).card<=
   (ξ.filter (λe:G.ah L=>
   (clamp a b (f (G.Ἃ e))<t∧¬clamp a b (f (G.Ἄ e))<t)∨
   (clamp a b (f (G.Ἄ e))<t∧¬clamp a b (f (G.Ἃ e))<t))).card:=by
  let F (e:G.cut (G.ah R) S):
     (ξ.filter (λe:G.ah L=>
      (clamp a b (f (G.Ἃ e))<t∧¬clamp a b (f (G.Ἄ e))<t)∨
      (clamp a b (f (G.Ἄ e))<t∧¬clamp a b (f (G.Ἃ e))<t))):=
   ⟨⟨e.val,(Bz e.val e.property).1⟩,by
     simp only[π,Α,ϱ,qU ht]
     exact (Bz e.val e.property).2⟩
  apply QB (f:=F)
  intro e f hh
  apply ñ
  exact Ν (λx=>x.val.val) hh
 exact hc.trans (by exact_mod_cast xu)
end ἀ.ἅ
end ἁ
namespace ἁ
open scoped Classical
open Matrix
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n h:ℕ} (H:ἄ n)
def domain (A:ν (κ n)) (P:ν (ν (κ n))):ν (ν (κ n)):=
 H.nodes.filter (λB=>B⊆A∧∀S∈P,¬B⊆S)
def vG (_H:ἄ n) (A:ν (κ n)) (P:ν (ν (κ n))):ν (κ n):=
 A\P.biUnion id
lemma mem_domain {A B:ν (κ n)} {P:ν (ν (κ n))}:
  B∈H.domain A P↔B∈H.nodes∧B⊆A∧∀S∈P,¬B⊆S:=by
 simp[domain]
lemma tN {A:ν (κ n)} {P:ν (ν (κ n))} {v:κ n}:
  v∈H.vG A P↔v∈A∧∀S∈P,v∉S:=by
 simp[vG]
lemma gV {A:ν (κ n)} {P:ν (ν (κ n))}
  (hA:A∈H.nodes) (hP:∀S∈P,S⊂A):A∈H.domain A P:=by
 apply H.mem_domain.mpr
 refine ⟨hA,Ý _,?_⟩
 intro S hS hh
 have hs:=hP S hS
 exact (Ü.mp hs).2 (Pc hs.subset hh)
lemma gI {A:ν (κ n)} {P:ν (ν (κ n))} {v:κ n}:
  {v}∈H.domain A P↔v∈H.vG A P:=by
 simp only[mem_domain,H.wy,ϱ,Pz,tN]
lemma rX {A B:ν (κ n)} {P Q:ν (ν (κ n))}
  (hA:A∈H.nodes) (hB:B∈H.nodes)
  (hP:∀S∈P,S⊂A) (hQ:∀S∈Q,S⊂B):
  (H.domain A P∩H.domain B Q).Nonempty↔
   A∈H.domain B Q∨B∈H.domain A P:=by
 constructor
 ·rintro ⟨C,hC⟩
  obtain ⟨hCA,hCB⟩:=ϒ.mp hC
  obtain ⟨Ft,hCA,hCP⟩:=H.mem_domain.mp hCA
  obtain ⟨_,hCB,hCQ⟩:=H.mem_domain.mp hCB
  rcases H.qB A hA B hB with hAB| hBA| xE
  ·left
   apply H.mem_domain.mpr
   exact ⟨hA,hAB,λS hS hh=>hCQ S hS (hCA.trans hh)⟩
  ·right
   apply H.mem_domain.mpr
   exact ⟨hB,hBA,λS hS hh=>hCP S hS (hCB.trans hh)⟩
  ·obtain ⟨v,hv⟩:=H.nonempty C Ft
   exact (Ϗ.mp xE (hCA hv) (hCB hv)).elim
 ·rintro (hAB| hBA)
  ·exact ⟨A,ϒ.mpr ⟨H.gV hA hP,hAB⟩⟩
  ·exact ⟨B,ϒ.mpr ⟨hBA,H.gV hB hQ⟩⟩
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
structure aa (n:ℕ)where
 ἆ:ἃ (κ n)
 ai:ν (κ n)
 ax:ν (ν (κ n))
 aK:õ (ν (κ n))
 deriving ο
namespace aa
variable {n m h:ℕ} (H:ἄ n) (G:ἅ n m)
 (X:κ n ->κ h ->ζ)
def bf (B:aa n):ν (ν (κ n)):=
 B.ax∪B.aK.toFinset
def conflict (B:aa n):=H.domain B.ai B.bf
def eA (B:aa n):=H.vG B.ai B.bf
def lC (B:aa n):ν (κ n):=B.ai\B.aK.getD ∅
def Shape (B:aa n):Prop:=
 B.ai∈H.nodes∧(∀S∈B.bf,S∈H.nodes∧S⊂B.ai)
def dU (B:aa n):Prop:=
 ∀S∈B.ax,∀e∈G.cut ξ S,
  B.ἆ.Ἀ<=af (X (G.Ἃ e)) (X B.ἆ.ἇ)∧
  B.ἆ.Ἀ<=af (X (G.Ἄ e)) (X B.ἆ.ἇ)
def pT (q:ζ) (B:aa n):Prop:=
 ∃R:ν (κ n),R⊆B.lC∧G.aF R q∧
  (∃u∈R,u∈B.eA H∧af (X u) (X B.ἆ.ἇ)<=B.ἆ.Ἁ)∧
  (∃v∈R,B.ἆ.Ἀ<=af (X v) (X B.ἆ.ἇ))
def Valid (q:ζ) (B:aa n):Prop:=
 B.Shape H∧B.dU G X∧B.ἆ.Valid X∧B.pT H G X q
lemma nh {B:aa n} (hB:B.Shape H):B.ai∈B.conflict H:=
 H.gV hB.1 (λS hS=>(hB.2 S hS).2)
lemma gM {B:aa n} {v:κ n}:
 v∈B.eA H↔v∈B.ai∧∀S∈B.bf,v∉S:=H.tN
lemma vX {B:aa n} {v:κ n}:
  v∈B.lC↔v∈B.ai∧∀S∈B.aK.toFinset,v∉S:=by
 cases heq:B.aK<;>simp[lC,heq]
lemma kQ {B:aa n} (hB:B.dU G X)
  {R:ν (κ n)} (hR:R⊆B.lC):
  ∀e∈G.ah R,
   ((G.Ἃ e∈B.eA H∧G.Ἄ e∉B.eA H)∨
    (G.Ἄ e∈B.eA H∧G.Ἃ e∉B.eA H)) ->
   B.ἆ.Ἀ<=af (X (G.Ἃ e)) (X B.ἆ.ἇ)∧
   B.ἆ.Ἀ<=af (X (G.Ἄ e)) (X B.ἆ.ἇ):=by
 have hex {u v:κ n} (hu:u∈B.eA H) (hv:v∈B.lC)
   (hn:v∉B.eA H):∃S∈B.ax,u∉S∧v∈S:=by
  obtain ⟨hu,hup⟩:=(gM H).mp hu
  obtain ⟨hv,hva⟩:=vX.mp hv
  have:∃S∈B.bf,v∈S:=by
   by_contra hh
   push Not at hh
   exact hn ((gM H).mpr ⟨hv,hh⟩)
  obtain ⟨S,hS,hvS⟩:=this
  have hSp:S∈B.ax:=by
   rcases ώ.mp hS with hh| hh
   ·exact hh
   ·exact (hva S hh hvS).elim
  exact ⟨S,hSp,hup S hS,hvS⟩
 intro e he xZ
 obtain ⟨hlR,hrR⟩:=(G.ay _ _).mp he
 rcases xZ with xZ| xZ
 ·obtain ⟨S,hS,hl,hr⟩:=hex xZ.1 (hR hrR) xZ.2
  exact hB S hS e (π.mpr ⟨Α _,Γ ⟨hr,hl⟩⟩)
 ·obtain ⟨S,hS,hr,hl⟩:=hex xZ.1 (hR hlR) xZ.2
  exact hB S hS e (π.mpr ⟨Α _,Θ ⟨hl,hr⟩⟩)
lemma sA {q:ζ} {B:aa n} (hB:B.Valid H G X q):
  q*B.ἆ.width<=∑e∈G.ah (B.eA H),
   |clamp B.ἆ.Ἁ B.ἆ.Ἀ (af (X (G.Ἃ e)) (X B.ἆ.ἇ))-
    clamp B.ἆ.Ἁ B.ἆ.Ἀ (af (X (G.Ἄ e)) (X B.ἆ.ἇ))|:=by
 obtain ⟨R,hR,xo,hu,hv⟩:=hB.2.2.2
 exact G.lD _ hB.2.2.1.2.1.le xo hu hv
  (kQ H G X hB.2.1 hR)
lemma fH {q a b:ζ} {B:aa n} (hB:B.Valid H G X q)
  (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ) (hab:a<b):
  ({B with ἆ:=ἃ.bT B.ἆ.ἇ a b}).Valid H G X q:=by
 refine ⟨hB.1,?_,?_,?_⟩
 ·intro S hS e he
  exact ⟨hb.trans (hB.2.1 S hS e he).1,hb.trans (hB.2.1 S hS e he).2⟩
 ·obtain ⟨u,hu⟩:=hB.2.2.1.2.2.2.1
  obtain ⟨v,hv⟩:=hB.2.2.1.2.2.2.2
  exact ⟨hB.2.2.1.1.trans ha,hab,by simp[ἃ.bT],⟨u,hu.trans ha⟩,⟨v,hb.trans hv⟩⟩
 ·obtain ⟨R,hR,xo,⟨u,huR,huL,hu⟩,⟨v,hvR,hv⟩⟩:=hB.2.2.2
  exact ⟨R,hR,xo,⟨u,huR,huL,hu.trans ha⟩,⟨v,hvR,hb.trans hv⟩⟩
end aa
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} (H:ἄ n) (G:ἅ n m)
 (X:κ n ->κ h ->ζ)
def ἐ (q:ζ) (Z:ν (aa n)):Prop:=
 (∀B∈Z,B.Valid H G X q)∧
 (Z:Κ (aa n)).Pairwise (λB D=>
  ¬ϊ (B.ἆ.support X) (D.ἆ.support X) ->
   ϊ (B.conflict H) (D.conflict H))
lemma tO {q:ζ} (hX:∀v,binary (X v)) {Z:ν (aa n)}
  (hZ:H.ἐ G X q Z):
  q*(∑B∈Z,B.ἆ.width)<=∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 let f (B:aa n) (e:κ m):=
  |clamp B.ἆ.Ἁ B.ἆ.Ἀ (af (X (G.Ἃ e)) (X B.ἆ.ἇ))-
   clamp B.ἆ.Ἁ B.ἆ.Ἀ (af (X (G.Ἄ e)) (X B.ἆ.ἇ))|
 calc
  _=∑B∈Z,q*B.ἆ.width:=ϙ _ _ _
  _<=∑B∈Z,∑e∈G.ah (B.eA H),f B e:=
    Ο (λB hB=>B.sA H G X (hZ.1 B hB))
  _=∑e:κ m,∑B∈Z.filter (λB=>e∈G.ah (B.eA H)),f B e:=by
    simp only[ah,Ã,π,Α,ϱ]
    rw [ü]
  _<=_:=by
    apply Ο
    intro e he
    let W:=Z.filter (λB=>e∈G.ah (B.eA H))
    rw [<-Ă]
    apply ft (aw (hX _)) (aw (hX _))
     (λB:W=>X B.val.ἆ.ἇ) (λB=>hX _) _ _
    ·intro B
     exact (hZ.1 B.val (π.mp B.property).1).2.2.1.2.1.le
    ·intro B D hBD w hw ya
     have hB:B.val∈Z:=(π.mp B.property).1
     have hD:D.val∈Z:=(π.mp D.property).1
     have xr:¬ϊ (B.val.ἆ.support X) (D.val.ἆ.support X):=by
      intro hh
      exact ù.mp hh ⟨hw,ya.2.1,Γ ya.1⟩
       ⟨hw,ya.2.2.2,Γ ya.2.2.1⟩
     have xE:=hZ.2 hB hD (λhh=>hBD (ñ hh)) xr
     have hlB:=((G.ay _ _).mp (π.mp B.property).2).1
     have hlD:=((G.ay _ _).mp (π.mp D.property).2).1
     have hmB:{G.Ἃ e}∈B.val.conflict H:=H.gI.mpr hlB
     have hmD:{G.Ἃ e}∈D.val.conflict H:=H.gI.mpr hlD
     exact Ϗ.mp xE hmB hmD
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} (H:ἄ n) (G:ἅ n m)
 (X:κ n ->κ h ->ζ)
def ab (A:ν (κ n)):ν (κ m):=
 G.cut (G.ah (H.parent A)) A
def ak (q:ζ):Prop:=∀A∈H.nodes,G.aF A q
lemma gh {q:ζ} (xo:H.ak G q)
  {A:ν (κ n)} (hA:A∈H.nodes) (hne:A≠ξ):
  q<=(H.ab G A).card:=
 xo (H.parent A) (H.py A hA hne) A (H.nonempty A hA)
  (H.gE A hA hne)
structure ABag (δ η:ζ)where
 ai:ν (κ n)
 cA:ai∈H.nodes
 jP:ai≠ξ
 al:ν (κ n)
 nonempty:al.Nonempty
 Ἂ:0<δ
 disjoint:(al:Κ (κ n)).Pairwise (λu v=>
  ϊ ((ἃ.ball u δ).support X) ((ἃ.ball v δ).support X))
 assignment:η*(H.ab G ai).card<=(al.card:ζ)
 eR:∀u∈al,u∈ai∧∃e∈H.ab G ai,
  (G.Ἃ e=u∨G.Ἄ e=u)∧af (X (G.Ἃ e)) (X (G.Ἄ e))<δ
namespace ABag
variable {H G X} {δ η:ζ} (A:H.ABag G X δ η)
def input (P:ν (ν (κ n))) (u:κ n):aa n:=
 ⟨ἃ.ball u δ,A.ai,P,Ϝ⟩
lemma wB {P:ν (ν (κ n))} (hP:∀S∈P,S⊂A.ai)
  {u:κ n} (hu:u∈A.al) (Dm:(A.input P u).dU G X):
  u∈(A.input P u).eA H:=by
 apply (aa.gM H).mpr
 refine ⟨(A.eR u hu).1,?_⟩
 intro S hS huS
 have hSP:S∈P:=by simpa[aa.bf,input] using hS
 obtain ⟨e,he,heu,hlen⟩:=(A.eR u hu).2
 have he':=(π.mp he).2
 have xS:e∈G.cut ξ S:=by
  apply π.mpr
  refine ⟨Α _,?_⟩
  rcases he' with hh| hh
  ·have Ah:G.Ἄ e∉S:=λhs=>hh.2 ((hP S hSP).subset hs)
   rcases heu with heu| heu
   ·exact Θ ⟨heu.symm▸huS,Ah⟩
   ·exact (Ah (heu.symm▸huS)).elim
  ·have zZ:G.Ἃ e∉S:=λhs=>hh.2 ((hP S hSP).subset hs)
   rcases heu with heu| heu
   ·exact (zZ (heu.symm▸huS)).elim
   ·exact Γ ⟨heu.symm▸huS,zZ⟩
 have hp:=Dm S hSP e xS
 rcases heu with heu| heu
 ·have hp:=hp.1
  change δ<=af (X (G.Ἃ e)) (X u)at hp
  rw [heu,bH]at hp
  linarith [A.Ἂ]
 ·have hp:=hp.2
  change δ<=af (X (G.Ἄ e)) (X u)at hp
  rw [heu,bH]at hp
  linarith [A.Ἂ]
lemma nM (hX:∀v,binary (X v)) {q:ζ} (_hq:0<=q)
  (xo:H.ak G q) (yH:1<A.al.card)
  {P:ν (ν (κ n))} (hP:∀S∈P,S∈H.nodes∧S⊂A.ai)
  {u:κ n} (hu:u∈A.al) (Dm:(A.input P u).dU G X):
  (A.input P u).Valid H G X (q/4):=by
 obtain ⟨v,hv,hvu⟩:=Rv yH u
 have AQ:=ἃ.dz hX u v (A.disjoint hu hv hvu.symm)
 have yv:δ<=af (X v) (X u):=by
  rw[cp]
  linarith [A.Ἂ]
 refine ⟨?_,Dm,?_,?_⟩
 ·refine ⟨A.cA,?_⟩
  intro S hS
  exact hP S (by simpa[input,aa.bf] using hS)
 ·exact ⟨Ϣ 0,A.Ἂ,by simp[input,ἃ.ball],
   ⟨u,by simp[input,ἃ.ball,bH]⟩,⟨v,yv⟩⟩
 ·refine ⟨A.ai,?_,?_,⟨u,(A.eR u hu).1,A.wB (λS hS=>(hP S hS).2) hu Dm,?_⟩,
   ⟨v,(A.eR v hv).1,yv⟩⟩
  ·simp[input,aa.lC]
  ·intro S hS hSA
   have hh:=xo A.ai A.cA S hS hSA
   linarith
  ·simp[input,ἃ.ball,bH]
end ABag
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
open scoped Classical
open Matrix
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} (H:ἄ n)
lemma gg {A t:ν (κ n)} {P:ν (ν (κ n))}
  (ht:t∈H.domain A P) (hP:∀S∈P,S∈H.nodes)
  {S:ν (κ n)} (hS:S∈P):S⊂t∨ϊ S t:=by
 obtain ⟨htn,hta,htP⟩:=H.mem_domain.mp ht
 rcases H.qB S (hP S hS) t htn with hSt| htS| xE
 ·left
  apply Ü.mpr
  refine ⟨hSt,?_⟩
  intro heq
  exact htP S hS (heq▸Ý _)
 ·exact (htP S hS htS).elim
 ·exact Γ xE
lemma iK {A t:ν (κ n)} {P:ν (ν (κ n))}
  (ht:t∈H.domain A P) (hP:∀S∈P,S∈H.nodes):
  H.domain t (P.filter (λS=>S⊂t))=
   (H.domain A P).filter (λC=>C⊆t):=by
 obtain ⟨htn,htA,htP⟩:=H.mem_domain.mp ht
 ext C
 simp only[π,mem_domain]
 constructor
 ·rintro ⟨hCn,hCt,hCP⟩
  refine ⟨⟨hCn,hCt.trans htA,?_⟩,hCt⟩
  intro S hS hCS
  rcases H.gg ht hP hS with hSt| xE
  ·exact hCP S ⟨hS,hSt⟩ hCS
  ·obtain ⟨v,hv⟩:=H.nonempty C hCn
   exact Ϗ.mp xE (hCS hv) (hCt hv)
 ·rintro ⟨⟨hCn,hCA,hCP⟩,hCt⟩
  exact ⟨hCn,hCt,λS hS=>hCP S hS.1⟩
lemma lY (A t:ν (κ n)) (P:ν (ν (κ n))):
  H.domain A (ϝ t P)=(H.domain A P).filter (λC=>¬C⊆t):=by
 ext C
 simp only[mem_domain,π,Ϙ]
 constructor
 ·rintro ⟨hCn,hCA,hCP⟩
  exact ⟨⟨hCn,hCA,λS hS=>hCP S (Γ hS)⟩,hCP t (Θ rfl)⟩
 ·rintro ⟨⟨hCn,hCA,hCP⟩,hCt⟩
  exact ⟨hCn,hCA,λS hS=>by rcases hS with rfl| hS;exact hCt;exact hCP S hS⟩
namespace aa
variable (G:ἅ n m) (X:κ n ->κ h ->ζ)
def aY (B:aa n) (t:ν (κ n)) (a b:ζ):aa n:=
 ⟨ἃ.bT B.ἆ.ἇ a b,t,B.ax.filter (λS=>S⊂t),Ϝ⟩
def aV (B:aa n) (t:ν (κ n)) (a b:ζ):aa n:=
 ⟨ἃ.bT B.ἆ.ἇ a b,B.ai,B.ax,some t⟩
lemma gy {B:aa n} (yl:B.Shape H) (hno:B.aK=Ϝ)
  {t:ν (κ n)} (ht:t∈B.conflict H) (a b c d:ζ):
  (B.aY t a b).conflict H=(B.conflict H).filter (λC=>C⊆t)∧
  (B.aV t c d).conflict H=(B.conflict H).filter (λC=>¬C⊆t):=by
 have heq:B.bf=B.ax:=by simp[bf,hno]
 have hP:∀S∈B.ax,S∈H.nodes:=λS hS=>(yl.2 S (heq.symm▸hS)).1
 have ht':t∈H.domain B.ai B.ax:=by simpa only[conflict,heq] using ht
 constructor
 ·simpa only[conflict,aY,bf,Rx,Wk,hno] using
   H.iK ht' hP
 ·simpa only[conflict,aV,bf,Option.toFinset_some,union_singleton,hno,Rx,Wk] using
   H.lY B.ai t B.ax
lemma ll {B:aa n} (yl:B.Shape H) (hno:B.aK=Ϝ)
  {t:ν (κ n)} (ht:t∈B.conflict H) (a b c d:ζ):
  ϊ ((B.aY t a b).conflict H) ((B.aV t c d).conflict H):=by
 obtain ⟨h1,h2⟩:=gy H yl hno ht a b c d
 rw [h1,h2,Ϗ]
 intro C hC hD
 exact (π.mp hD).2 (π.mp hC).2
lemma ov {B:aa n} (hB:B.dU G X)
  {u v:κ n} {e:κ m}
  (he:(G.Ἃ e=u∧G.Ἄ e=v)∨(G.Ἃ e=v∧G.Ἄ e=u))
  (hu:af (X u) (X B.ἆ.ἇ)<B.ἆ.Ἀ):
  ∀S∈B.ax,u∈S↔v∈S:=by
 intro S hS
 have hn:e∉G.cut ξ S:=by
  intro hc
  have hh:=hB S hS e hc
  rcases he with he| he
  ·rw[he.1]at hh
   linarith [hh.1]
  ·rw[he.2]at hh
   linarith [hh.2]
 simp only[cut,π,Α,ϱ]at hn
 rcases he with he| he<;>simp only[he.1,he.2]at hn<;>tauto
lemma vm {q a b δ:ζ} {B:aa n}
  (hB:B.Valid H G X (q/4)) (hno:B.aK=Ϝ)
  (hq:0<=q) (xo:H.ak G q)
  {t:ν (κ n)} (ht:t∈B.conflict H) (zG:t⊂B.ai)
  (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ)
  (hδ:0<δ) (hab:a+δ<b-δ)
  {R:ν (κ n)} (hR:R⊆H.parent t\t)
  (hRc:G.aF R (q/4))
  {u₁ u₂ zT CX:κ n} (yV:u₁∈t) (zF:u₂∈t)
  (Az:zT∈R) (BR:CX∈R)
  (AD:af (X u₁) (X B.ἆ.ἇ)<=a+δ)
  (AA:b-δ<=af (X u₂) (X B.ἆ.ἇ))
  (Ax:af (X zT) (X B.ἆ.ἇ)<=a)
  (Aw:b<=af (X CX) (X B.ἆ.ἇ))
  {e:κ m} (he:(G.Ἃ e=u₁∧G.Ἄ e=zT)∨
   (G.Ἃ e=zT∧G.Ἄ e=u₁)):
  (B.aY t (a+δ) (b-δ)).Valid H G X (q/4)∧
  (B.aV t a b).Valid H G X (q/4):=by
 have htn:=(H.mem_domain.mp ht).1
 have Ek:t≠ξ:=by
  intro hh
  have:=zG.not_subset (by simp[hh])
  exact this
 have zA:H.parent t⊆B.ai:=
  H.fM t htn Ek B.ai hB.1.1 zG
 have hp:∀S∈B.ax,S∈H.nodes∧S⊂B.ai:=
  λS hS=>hB.1.2 S (ĕ _ hS)
 have HV:t∈H.domain B.ai B.ax:=by
  simpa only[conflict,bf,hno,Rx,Wk] using ht
 have Ay:zT∉t:=(Φ.mp (hR Az)).2
 have zx:∀S∈B.ax,u₁∈S↔zT∈S:=
  ov G X hB.2.1 he (by linarith)
 have AF:∀S∈B.ax,u₁∉S∧zT∉S:=by
  intro S hS
  rcases H.gg HV (λS hS=>(hp S hS).1) hS with hSt| xE
  ·have hvS:zT∉S:=λhh=>Ay (hSt.subset hh)
   exact ⟨λhh=>hvS ((zx S hS).mp hh),hvS⟩
  ·have huS:u₁∉S:=λhh=>Ϗ.mp xE hh yV
   exact ⟨huS,λhh=>huS ((zx S hS).mpr hh)⟩
 constructor
 ·refine ⟨?_,?_,?_,?_⟩
  ·refine ⟨htn,?_⟩
   intro S hS
   have hS':S∈B.ax∧S⊂t:=by
    simpa[bf,aY] using hS
   exact ⟨(hp S hS'.1).1,hS'.2⟩
  ·intro S hS e he
   have hS':S∈B.ax:=(π.mp hS).1
   have hh:=hB.2.1 S hS' e he
   exact ⟨(by dsimp[aY,ἃ.bT];linarith[hh.1]),
    (by dsimp[aY,ἃ.bT];linarith[hh.2])⟩
  ·refine ⟨?_,hab,by simp[aY,ἃ.bT],⟨u₁,AD⟩,⟨u₂,AA⟩⟩
   dsimp [aY,ἃ.bT]
   linarith [hB.2.2.1.1]
  ·refine ⟨t,?_,?_,⟨u₁,yV,?_,AD⟩,⟨u₂,zF,AA⟩⟩
   ·simp[lC,aY]
   ·intro S hSn hSt
    exact (by linarith:q/4<=q).trans (xo t htn S hSn hSt)
   ·apply (gM H).mpr
    refine ⟨yV,?_⟩
    intro S hS
    have hS':S∈B.ax∧S⊂t:=by
     simpa[bf,aY] using hS
    exact (AF S hS'.1).1
 ·refine ⟨?_,?_,?_,?_⟩
  ·refine ⟨hB.1.1,?_⟩
   intro S hS
   have hS':S∈B.ax∨S=t:=by
    simpa[bf,aV,or_comm] using hS
   rcases hS' with hS| rfl
   ·exact hp S hS
   ·exact ⟨htn,zG⟩
  ·intro S hS e he
   have hh:=hB.2.1 S hS e he
   exact ⟨hb.trans hh.1,hb.trans hh.2⟩
  ·refine ⟨?_,?_,by simp[aV,ἃ.bT],⟨zT,Ax⟩,⟨CX,Aw⟩⟩
   ·exact hB.2.2.1.1.trans ha
   ·dsimp[aV,ἃ.bT]
    linarith
  ·refine ⟨R,?_,hRc,⟨zT,Az,?_,Ax⟩,⟨CX,BR,Aw⟩⟩
   ·intro v hv
    obtain ⟨hvA,hvt⟩:=Φ.mp (hR hv)
    exact Φ.mpr ⟨zA hvA,hvt⟩
   ·apply (gM H).mpr
    refine ⟨zA (Φ.mp (hR Az)).1,?_⟩
    intro S hS
    have hS':S∈B.ax∨S=t:=by
     simpa[bf,aV,or_comm] using hS
    rcases hS' with hS| rfl
    ·exact (AF S hS).2
    ·exact Ay
end aa
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} (H:ἄ n) (G:ἅ n m)
 (X:κ n ->κ h ->ζ)
namespace aa
def Compatible (B D:aa n):Prop:=
 ϊ (B.ἆ.support X) (D.ἆ.support X)∨ϊ (B.conflict H) (D.conflict H)
lemma cV {B D:aa n} (h:B.Compatible H X D):D.Compatible H X B:=
 h.elim (λh=>Θ h.symm) (λh=>Γ h.symm)
lemma cY (B:aa n) (hX:∀v,binary (X v))
  (yl:B.Shape H) (hvalid:B.ἆ.Valid X):¬B.Compatible H X B:=by
 intro hh
 rcases hh with hh| hh
 ·obtain ⟨w,hw⟩:=ἃ.cZ hX hvalid
  exact ù.mp hh hw hw
 ·exact Ϗ.mp hh (B.nh H yl) (B.nh H yl)
lemma bV {B D C:aa n} (hBD:B.Compatible H X D)
  (hCB:C.ἆ.support X⊆B.ἆ.support X) (hCC:C.conflict H⊆B.conflict H):
  C.Compatible H X D:=by
 rcases hBD with hBD| hBD
 ·exact Θ (hBD.mono_left hCB)
 ·exact Γ (hBD.mono_left hCC)
lemma bJ {A B:aa n} (hA:A.Shape H) (hB:B.Shape H)
  (xq:B.ai⊂A.ai ->B.ai∈A.bf)
  (xr:(A.conflict H∩B.conflict H).Nonempty):A.ai∈B.conflict H:=by
 have Bf:=(H.rX hA.1 hB.1
  (λS hS=>(hA.2 S hS).2) (λS hS=>(hB.2 S hS).2)).mp xr
 rcases Bf with hh| hh
 ·exact hh
 ·have hba:=(H.mem_domain.mp hh).2.1
  by_cases heq:B.ai=A.ai
  ·exact heq▸B.nh H hB
  ·have hs:=xq (Ü.mpr ⟨hba,heq⟩)
   exact ((H.mem_domain.mp hh).2.2 B.ai hs (Ý _)).elim
lemma jT {q:ζ} {Z:ν (aa n)}
  (hZ:H.ἐ G X q Z) {A B D:aa n}
  (hA:A.Shape H) (hB:B∈Z) (hD:D∈Z) (hne:B≠D)
  (hBA:A.ai∈B.conflict H)
  (xq:∀F∈Z,F.ai⊂A.ai ->F.ai∈A.bf)
  (hAB:A.ἆ.support X⊆B.ἆ.support X):A.Compatible H X D:=by
 by_cases xW:ϊ (A.ἆ.support X) (D.ἆ.support X)
 ·exact Θ xW
 right
 by_contra hh
 have xr:(A.conflict H∩D.conflict H).Nonempty:=by
  apply Ĵ.mpr
  intro yd
  exact hh (Om.mpr yd)
 have hDA:=bJ H hA (hZ.1 D hD).1 (xq D hD) xr
 have hBD:¬ϊ (B.ἆ.support X) (D.ἆ.support X):=
  λhd=>xW (hd.mono_left hAB)
 exact Ϗ.mp (hZ.2 hB hD hne hBD) hBA hDA
def bS (C δ:ζ) (A B:aa n):Prop:=
 (A.conflict H∩B.conflict H).Nonempty∧
  B.ἆ.Ἁ+C*δ<af (X A.ἆ.ἇ) (X B.ἆ.ἇ)∧
  af (X A.ἆ.ἇ) (X B.ἆ.ἇ)<B.ἆ.Ἀ-C*δ
lemma nJ {C δ:ζ} {A B D:aa n}
  (yR:D.ἆ.ἇ=B.ἆ.ἇ)
  (ha:B.ἆ.Ἁ<=D.ἆ.Ἁ) (hb:D.ἆ.Ἀ<=B.ἆ.Ἀ)
  (zs:D.conflict H⊆B.conflict H) (hh:A.bS H X C δ D):
  A.bS H X C δ B:=by
 obtain ⟨⟨S,hS⟩,hl,hr⟩:=hh
 rw [yR]at hl hr
 exact ⟨⟨S,ϒ.mpr ⟨(ϒ.mp hS).1,zs (ϒ.mp hS).2⟩⟩,
  by linarith,by linarith⟩
lemma qt {C δ:ζ} (hC:1<=C) (hδ:0<=δ)
  (A B:aa n) (hw:B.ἆ.width<=δ):¬A.bS H X C δ B:=by
 rintro ⟨_,hl,hr⟩
 unfold ἃ.width at hw
 have:=Υ hC hδ
 nlinarith
end aa
lemma uZ (q:ζ):H.ἐ G X q ∅:=by simp[ἐ]
lemma jf {q:ζ} {Z W:ν (aa n)}
  (hZ:H.ἐ G X q Z) (hW:W⊆Z):
  H.ἐ G X q W:=
 ⟨λB hB=>hZ.1 B (hW hB),λ_ hB _ hD hne=>hZ.2 (hW hB) (hW hD) hne⟩
lemma eB {q:ζ} {Z:ν (aa n)}
  (hZ:H.ἐ G X q Z) {B D:aa n}
  (hB:B∈Z) (hD:D∈Z) (hne:B≠D):B.Compatible H X D:=by
 by_cases hh:ϊ (B.ἆ.support X) (D.ἆ.support X)
 ·exact Θ hh
 ·exact Γ (hZ.2 hB hD hne hh)
lemma dQ {q:ζ} {Z W:ν (aa n)}
  (hZ:H.ἐ G X q Z) (hW:H.ἐ G X q W)
  (hZW:∀B∈Z,∀D∈W,B.Compatible H X D):
  H.ἐ G X q (Z∪W):=by
 constructor
 ·intro B hB
  exact (ώ.mp hB).elim (hZ.1 B) (hW.1 B)
 ·intro B hB D hD hne xW
  rcases ώ.mp hB with hB| hB<;>rcases ώ.mp hD with hD| hD
  ·exact hZ.2 hB hD hne xW
  ·exact (hZW B hB D hD).resolve_left xW
  ·exact (aa.cV H X (hZW D hD B hB)).resolve_left xW
  ·exact hW.2 hB hD hne xW
lemma cE (hX:∀v,binary (X v)) {q:ζ} {Z W:ν (aa n)}
  (hZ:H.ἐ G X q Z)
  (hZW:∀B∈Z,∀D∈W,B.Compatible H X D):ϊ Z W:=by
 rw[Ϗ]
 intro B hB hBW
 exact B.cY H X hX (hZ.1 B hB).1 (hZ.1 B hB).2.2.1 (hZW B hB B hBW)
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} (H:ἄ n) (G:ἅ n m)
 (X:κ n ->κ h ->ζ)
namespace aa
def restriction (B:aa n) (a b:ζ):aa n:=
 {B with ἆ:=ἃ.bT B.ἆ.ἇ a b}
def ka (D B:aa n):Prop:=
 D.ἆ.support X⊆B.ἆ.support X∧D.conflict H⊆B.conflict H
lemma dv (B:aa n) {a b:ζ}
  (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ):
  (B.restriction a b).ka H X B:=
 ⟨ἃ.ch X B.ἆ ha hb,Ý _⟩
lemma fU {A B C D:aa n}
  (hBD:B.Compatible H X D) (hAB:A.ka H X B) (hCD:C.ka H X D):
  A.Compatible H X C:=by
 have hh:=bV H X hBD hAB.1 hAB.2
 have hh':=bV H X (cV H X hh) hCD.1 hCD.2
 exact cV H X hh'
end aa
lemma ic {q:ζ} {Z W:ν (aa n)}
  (hZ:H.ἐ G X q Z) (hW:H.ἐ G X q W)
  (B:aa n) (xQ:∀D∈Z.erase B,∀A∈W,D.Compatible H X A):
  H.ἐ G X q (Z.erase B∪W):=
 H.dQ G X (H.jf G X hZ (ā _ _)) hW xQ
lemma fa (hX:∀v,binary (X v)) {q:ζ} {Z W:ν (aa n)}
  (hZ:H.ἐ G X q Z) {B:aa n} (hB:B∈Z)
  (xQ:∀D∈Z.erase B,∀A∈W,D.Compatible H X A)
  (p:aa n ->ζ) {c:ζ} (xG:p B+c<=∑A∈W,p A):
  (∑D∈Z,p D)+c<=∑D∈Z.erase B∪W,p D:=by
 have xE:=H.cE G X hX
  (H.jf G X hZ (ā B Z)) xQ
 rw[Ŋ xE]
 have hh:=ř Z p hB
 linarith
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
universe uV uU uI
open scoped Classical
open Matrix
namespace ἀ.ἂ
open Finset
variable {h:ℕ}
def antipode (x:κ h ->ζ):κ h ->ζ:=λj=>1-x j
lemma th {x:κ h ->ζ} (hx:binary x):binary (antipode x):=by
 intro j
 rcases hx j with hh| hh<;>simp[antipode,hh]
lemma fJ {x z:κ h ->ζ} (hx:binary x) (hz:nW z):
  af z x+af z (antipode x)=h:=by
 rw[af,af,<-Á]
 calc
  _=∑j:κ h,(1:ζ):=by
   apply Ρ rfl
   intro j hj
   rcases hx j with hh| hh
   ·simp only[hh,antipode,į,Ũ (hz j).1,
     Qa (by linarith[(hz j).2]:z j-1<=0)]
    ring
   ·simp only[hh,antipode,Ů,į,Ũ (hz j).1,
     Qa (by linarith[(hz j).2]:z j-1<=0)]
    ring
  _=h:=by simp
lemma wz {x z:κ h ->ζ} (hx:binary x) (hz:nW z):
  af z x<=h:=by
 have hh:=fJ hx hz
 linarith [dR z (antipode x)]
lemma pQ {x z:κ h ->ζ} (hx:binary x) (hz:binary z)
  {r:ζ} (hr:0<=r) (Jh:r<=h):
  ∃w:κ h ->ζ,nW w∧af w x=r∧af w z=|r-af z x|:=by
 let R:=af z x
 by_cases heq:r=R
 ·exact ⟨z,aw hz,heq.symm,by rw[heq];simp[R,bH]⟩
 rcases lt_or_gt_of_ne heq with hlo| hhi
 ·have hR:0<R:=Ė hr hlo
  let t:=(R-r)/R
  have ht:t∈Ø (0:ζ) 1:=
   ⟨ϻ (by linarith) hR.le,(ĩ hR).mpr (by linarith)⟩
  have hmul:t*R=R-r:=Ĥ _ hR.ne'
  let w:=λj=>z j+t*(x j-z j)
  refine ⟨w,eE (aw hz) (aw hx) ht,?_,?_⟩
  ·have hh:=bg (aw hz) (aw hx) hx ht
   rw [bH]at hh
   dsimp [w]
   rw [hh]
   dsimp [R]at hmul
   nlinarith
  ·have hh:=bg (aw hz) (aw hx) hz ht
   rw [bH,cp x z]at hh
   dsimp [w]
   rw [hh,abs_of_neg (by linarith:r-af z x<0)]
   dsimp [R]at hmul
   nlinarith
 ·let y:=antipode x
  have hy:=th hx
  have hcomp:R+af y z=h:=by
   simpa only[R,cp y z] using fJ hx (aw hz)
  have hyx:af y x=h:=by
   have hh:=fJ hx (aw hy)
   simpa only[y,bH,ϧ] using hh
  let D:=af y z
  have hD:0<D:=by dsimp[D];linarith
  let t:=(r-R)/D
  have ht:t∈Ø (0:ζ) 1:=
   ⟨ϻ (by linarith) hD.le,(ĩ hD).mpr (by dsimp[D];linarith)⟩
  have hmul:t*D=r-R:=Ĥ _ hD.ne'
  let w:=λj=>z j+t*(y j-z j)
  refine ⟨w,eE (aw hz) (aw hy) ht,?_,?_⟩
  ·have hh:=bg (aw hz) (aw hy) hx ht
   rw [hyx]at hh
   dsimp [w]
   rw [hh]
   dsimp [R,D]at hmul hcomp
   nlinarith
  ·have hh:=bg (aw hz) (aw hy) hz ht
   rw [bH]at hh
   dsimp [w]
   rw [hh,TR (by exact ÿ.mpr hhi)]
   dsimp [R,D]at hmul
   nlinarith
namespace ἃ
variable {V:Type uV} {X:V ->κ h ->ζ}
lemma rb {B:ἃ V} (hX:∀v,binary (X v))
  (hB:B.Valid X) (z:V) {δ:ζ} (hδ:0<δ)
  (hlo:B.Ἁ-δ<af (X z) (X B.ἇ))
  (hhi:af (X z) (X B.ἇ)<B.Ἀ+δ):
  ¬ϊ ((ball z δ).support X) (B.support X):=by
 have BI:ϑ B.Ἁ (af (X z) (X B.ἇ)-δ)<
   min B.Ἀ (af (X z) (X B.ἇ)+δ):=by
  rw[max_lt_iff,lt_min_iff,lt_min_iff]
  exact ⟨⟨hB.2.1,by linarith⟩,⟨by linarith,by linarith⟩⟩
 obtain ⟨r,hl,hr⟩:=WT BI
 have GB:B.Ἁ<r:=(ϰ _ _).trans_lt hl
 have GI:r<B.Ἀ:=hr.trans_le (Uz _ _)
 have Ih:af (X z) (X B.ἇ)-δ<r:=(û _ _).trans_lt hl
 have Ii:r<af (X z) (X B.ἇ)+δ:=hr.trans_le (TT _ _)
 obtain ⟨v,hv⟩:=hB.2.2.2.2
 have xN:B.Ἀ<=h:=hv.trans (wz (hX _) (aw (hX v)))
 obtain ⟨w,hw,hwr,hwz⟩:=pQ (hX B.ἇ) (hX z)
  (hB.1.trans GB.le) (GI.le.trans xN)
 have hwA:w∈(ball z δ).support X:=by
  rw[dm]
  refine ⟨hw,?_⟩
  rw [hwz,WS]
  constructor<;>linarith
 have hwB:w∈B.support X:=⟨hw,hwr▸GI,Γ (hwr▸GB)⟩
 exact λxE=>ù.mp xE hwA hwB
end ἃ
end ἀ.ἂ
namespace ἀ.AAcct
def base (CT:Ϟ) (R δ:ζ):ζ:=
 ϑ (R-3*δ) 0/(if CT then 10 else 1)
def iz (δ ε:ζ):ζ:=δ-3*ε
def ἔ:ζ:=1/512
lemma vs (a:Ϟ) {R δ:ζ} (hR:0<=R) (hδ:0<=δ):
  base a R δ<=R:=by
 have hh:ϑ (R-3*δ) 0<=R:=Xw (by linarith) hR
 cases a<;>simp only[base,ĸ,↓ŋ,WJ]<;>linarith
lemma ra (a:Ϟ) {R δ:ζ} (hR:R<=0) (hδ:0<=δ):
  base a R δ=0:=by
 have:ϑ (R-3*δ) 0=0:=Ĩ (by linarith)
 simp [base,this]
lemma nO {δ ε:ζ} (hδ:0<=δ) (hε:ε<=δ/1536):
 (5/6:ζ)*δ<=iz δ ε:=by dsimp[iz];linarith
lemma uj {δ ε R R₁ R₂:ζ} (hδ:0<=δ) (hε:ε<=δ/1536)
  (hR:512*δ<=R) (hsum:R₁+R₂=R-2*δ):
  base Ϛ R δ+ἔ*δ<=base Ϛ R₁ δ+base Ϛ R₂ δ+iz δ ε:=by
 have h1:=ϰ (R₁-3*δ) 0
 have h2:=ϰ (R₂-3*δ) 0
 have hf:=nO hδ hε
 have hr:ϑ (R-3*δ) 0=R-3*δ:=ú (by linarith)
 simp only[base,↓ŋ,hr,ἔ]
 linarith
lemma wc {δ ε R R₁ R₂ L M:ζ}
  (hδ:0<=δ) (hε:ε<=δ/1536) (hM:0<=M)
  (hR:512*δ<=R) (hsum:R₁+R₂=R-L-4*δ)
  (yO:3*L<=M*δ) (xL:765*δ<=M*δ):
  base ö R δ+ἔ*M*δ<=
   base ö R₁ δ+base ö R₂ δ+M*iz δ ε:=by
 have h1:=ϰ (R₁-3*δ) 0
 have h2:=ϰ (R₂-3*δ) 0
 have hf:=Β (nO hδ hε) hM
 have hr:ϑ (R-3*δ) 0=R-3*δ:=ú (by linarith)
 simp only[base,ĸ,↓ŋ,WJ,hr,ἔ]
 nlinarith
lemma vA {δ R R₁ R₂ L M:ζ}
  (hδ:0<=δ) (hR:512*δ<=R) (hsum:R₁+R₂=R-L)
  (yj:255*δ<=L) (yr:M*δ<=3*L):
  base ö R δ+ἔ*M*δ<=
   base ö R₁ δ+base ö R₂ δ+base ö (L-2*δ) δ+base Ϛ L δ:=by
 have h1:=ϰ (R₁-3*δ) 0
 have h2:=ϰ (R₂-3*δ) 0
 have h3:=ϰ (L-2*δ-3*δ) 0
 have h4:=ϰ (L-3*δ) 0
 have hr:ϑ (R-3*δ) 0=R-3*δ:=ú (by linarith)
 simp only[base,ĸ,↓ŋ,WJ,hr,ἔ]
 linarith
lemma ng (a:Ϟ) {R δ ε:ζ} (hδ:0<=δ)
  (hε:0<=ε) (xJ:ε<=δ/1536):
  0<=base a R δ-base a (R-514*δ) ε∧
  base a R δ-base a (R-514*δ) ε<=
   256*(base a R ε-base a R δ):=by
 have Bd:R-514*δ-3*ε<=R-3*δ:=by linarith
 have Bu:=Wi (0:ζ) Bd
 have hr:ϑ (R-3*δ) 0-ϑ (R-514*δ-3*ε) 0<=
   256*(ϑ (R-3*ε) 0-ϑ (R-3*δ) 0):=by
  by_cases hh:R<=3*δ
  ·rw[Ĩ (by linarith:R-3*δ<=0)]
   have h0:=û (R-514*δ-3*ε) 0
   have h1:=û (R-3*ε) 0
   linarith
  ·have hd:3*δ<=R:=(ı.mp hh).le
   rw[ú (by linarith:0<=R-3*δ),
    ú (by linarith:0<=R-3*ε)]
   have hlo:=ϰ (R-514*δ-3*ε) 0
   linarith
 cases a<;>simp only[base,ĸ,↓ŋ,WJ]<;>
  constructor<;>linarith
lemma ud {δ ε B D:ζ}
  (hδ:0<=δ) (hε:ε<=δ/1536) (hB:0<=B)
  (hD:D<=B*δ/2):ἔ*B*δ+D<=B*iz δ ε:=by
 have hh:=Β (nO hδ hε) hB
 have Dh:0<=B*δ:=ϐ hB hδ
 dsimp [ἔ]
 nlinarith
end ἀ.AAcct
namespace ἀ.xD
open Finset
lemma nG {U:Type uU} {I:Type uI} [ο U] [ο I]
  (A:ν U) (P:ν I) (R:U ->I ->Prop) [DecidableRel R]
  (hP:P.Nonempty) (xw:∀u∈A,∃i∈P,R u i)
  {q O:ζ} (hq:0<q) (hO:0<O)
  (Ak:q*(P.card:ζ)<=2*O) (Jk:1536*O<=q*(A.card:ζ)):
  ∃i∈P,768<=(A.filter (λu=>R u i)).card:=by
 obtain ⟨i,hi,xN⟩:=P.exists_max_image (λi=>(A.filter (λu=>R u i)).card) hP
 have Ao:A=P.biUnion (λi=>A.filter (λu=>R u i)):=by
  ext u
  simp only[ϓ,π]
  constructor
  ·intro hu
   obtain ⟨j,hj,hr⟩:=xw u hu
   exact ⟨j,hj,hu,hr⟩
  ·rintro ⟨j,hj,hu,hr⟩
   exact hu
 have hc:A.card<=P.card*(A.filter (λu=>R u i)).card:=by
  calc
   A.card=(P.biUnion (λi=>A.filter (λu=>R u i))).card:=Ν card Ao
   _<=∑j∈P,(A.filter (λu=>R u j)).card:=Pd
   _<=∑j∈P,(A.filter (λu=>R u i)).card:=Ο (λj hj=>xN j hj)
   _=_:=by simp
 have hc':(A.card:ζ)<=(P.card:ζ)*(A.filter (λu=>R u i)).card:=by exact_mod_cast hc
 have hm:=Β hc' hq.le
 have hp:=Υ Ak
  (Ψ (A.filter (λu=>R u i)).card:(0:ζ)<=_)
 have hn:(768:ζ)<=(A.filter (λu=>R u i)).card:=by nlinarith
 exact ⟨i,hi,by exact_mod_cast hn⟩
lemma vC {zk zz p q s₀ xU s u δ:ζ}
  (hδ:0<δ) (hp0:p<=s₀) (hq0:s₀<=q)
  (HG:zk+256*δ<xU) (HI:xU<zz-256*δ)
  (EC:|xU-s₀|<δ) (hp:p<=s) (hq:s<=q)
  (yJ:|u-s|<δ)
  (AI:¬(ϑ zk p-δ<u∧u< min zz q+δ)):
  255*δ<=min zz q-ϑ zk p:=by
 obtain ⟨JM,JL⟩:=WS.mp EC
 obtain ⟨hna,hnb⟩:=WS.mp yJ
 have JI:zk+255*δ<s₀:=by linarith
 have JJ:s₀<zz-255*δ:=by linarith
 have ha:ϑ zk p<=s₀:=Xw (by linarith) hp0
 have hb:s₀<=min zz q:=le_min (by linarith) hq0
 by_cases hul:ϑ zk p-δ<u
 ·have huh:min zz q+δ<=u:=É (λhh=>AI ⟨hul,hh⟩)
  have CH:zz<=q:=by
   by_contra hh
   rw [VO (ı.mp hh).le]at huh
   linarith
  rw[min_eq_left CH]
  linarith
 ·have hul:u<=ϑ zk p-δ:=đ.mp hul
  have CH:p<=zk:=by
   by_contra hh
   rw [Ĩ (ı.mp hh).le]at hul
   linarith
  rw[ú CH]
  linarith
lemma ji {zk zz p q s u δ:ζ}
  (hδ:0<δ) (hp:p<=s) (hq:s<=q)
  (JG:zk+256*δ<u) (JH:u<zz-256*δ)
  (yJ:|u-s|<δ):
  ϑ zk p<=min zz q∧ϑ zk p-δ<u∧u< min zz q+δ:=by
 obtain ⟨hna,hnb⟩:=WS.mp yJ
 have ha:ϑ zk p<=s:=Xw (by linarith) hp
 have hb:s<=min zz q:=le_min (by linarith) hq
 exact ⟨ha.trans hb,by linarith,by linarith⟩
lemma wb {δ L M N:ζ} (hδ:0<=δ) (hN:768<=N)
  (zO:N<=M∨255*δ<=L) (yO:3*L<=M*δ):765*δ<=M*δ:=by
 rcases zO with hh| hh
 ·have:=Υ hh hδ
  nlinarith
 ·linarith
lemma vz {δ L M N:ζ} (hδ:0<=δ) (hN:768<=N)
  (zO:N<=M∨255*δ<=L) (yr:M*δ<=3*L):255*δ<=L:=by
 rcases zO with hh| hh
 ·have:=Υ hh hδ
  nlinarith
 ·exact hh
end ἀ.xD
end ἁ
namespace ἁ
open scoped Classical
open Matrix
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} (H:ἄ n) (G:ἅ n m)
 (X:κ n ->κ h ->ζ)
namespace aa
lemma kt (hX:∀v,binary (X v)) {B D:aa n}
  (hB:B.Shape H) (Bc:B.ἆ.Valid X) (hBD:B.Compatible H X D):B≠D:=by
 rintro rfl
 exact B.cY H X hX hB Bc hBD
def ao (F:ν (aa n)) (δ ε:ζ) (B:aa n):ζ:=
 if B∈F then AAcct.iz δ ε else
  AAcct.base B.aK.isSome B.ἆ.width δ
lemma gd {F:ν (aa n)}
  (hF:∀D∈F,D.ἆ.bR=Ϛ) (B:aa n) (a b:ζ):
  B.restriction a b∉F:=by
 intro hh
 have hh':=hF _ hh
 simp [restriction,ἃ.bT]at hh'
lemma fG {F:ν (aa n)}
  (hF:∀D∈F,D.ἆ.bR=Ϛ) (B:aa n) (a b δ ε:ζ):
  ao F δ ε (B.restriction a b)=
   AAcct.base B.aK.isSome (b-a) δ:=by
 rw[ao,Ϭ (gd hF B a b)]
 rfl
lemma jh {δ:ζ} {A B:aa n} (hh:A.bS H X 256 δ B):
  512*δ<B.ἆ.width:=by
 dsimp[ἃ.width]
 linarith [hh.2.1,hh.2.2]
lemma dr {δ:ζ} {A B:aa n} (hδ:0<=δ)
  (hA:A.ἆ=ἃ.ball A.ἆ.ἇ δ)
  (hh:A.bS H X 256 δ B):A.ἆ.support X⊆B.ἆ.support X:=by
 rw[hA]
 apply ἃ.dM
 ·linarith[hh.2.1]
 ·linarith[hh.2.2]
end aa
lemma fP {q:ζ} {B:aa n} (hB:B.Valid H G X q):
  H.ἐ G X q {B}:=by
 constructor
 ·intro A hA
  simpa only[ϖ.mp hA] using hB
 ·intro A hA D hD hne
  exact (hne ((ϖ.mp hA).trans (ϖ.mp hD).symm)).elim
lemma fQ {q:ζ} {Z:ν (aa n)} {B:aa n}
  (hZ:H.ἐ G X q Z) (hB:B.Valid H G X q)
  (xQ:∀D∈Z,B.Compatible H X D):
  H.ἐ G X q (ϝ B Z):=by
 rw[<-singleton_union]
 apply H.dQ G X (H.fP G X hB) hZ
 intro A hA D hD
 simpa only[ϖ.mp hA] using xQ D hD
lemma pS (hX:∀v,binary (X v))
  {q δ ε:ζ} (hδ:0<δ) (hε:ε<=δ/1536)
  {F Z:ν (aa n)} (hF:∀D∈F,
   D.ἆ.bR=Ϛ∧D.aK=Ϝ)
  (hZ:H.ἐ G X q Z) {A B:aa n}
  (hA:A.Valid H G X q) (hAF:A∈F)
  (Bl:A.ἆ=ἃ.ball A.ἆ.ἇ δ)
  (hB:B∈Z) (ym:B.aK.isSome=Ϛ)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈A.bf)
  (xr:A.bS H X 256 δ B):
  ∃Z':ν (aa n),H.ἐ G X q Z'∧
   (∑D∈Z,aa.ao F δ ε D)+AAcct.ἔ*δ<=
    ∑D∈Z',aa.ao F δ ε D∧
   ∀D∈Z',D∈Z∨D=A∨∃a b,D=B.restriction a b∧
    B.ἆ.Ἁ<=a∧b<=B.ἆ.Ἀ∧a<b:=by
 let r:=af (X A.ἆ.ἇ) (X B.ἆ.ἇ)
 let BO:=B.restriction B.ἆ.Ἁ (r-δ)
 let BN:=B.restriction (r+δ) B.ἆ.Ἀ
 have yD:=hZ.1 B hB
 have h1a:B.ἆ.Ἁ<r-δ:=by dsimp[r];linarith[xr.2.1]
 have h1b:r-δ<=B.ἆ.Ἀ:=by dsimp[r];linarith[xr.2.2]
 have h2a:B.ἆ.Ἁ<=r+δ:=by dsimp[r];linarith[xr.2.1]
 have h2b:r+δ<B.ἆ.Ἀ:=by dsimp[r];linarith[xr.2.2]
 have CQ:BO.Valid H G X q:=aa.fH H G X yD (Ϣ _) h1b h1a
 have Hy:BN.Valid H G X q:=aa.fH H G X yD h2a (Ϣ _) h2b
 have h12:BO.Compatible H X BN:=Θ
  (ἃ.bU X B.ἆ.ἇ (by linarith:r-δ<=r+δ))
 have hA1:A.Compatible H X BO:=by
  left
  change ϊ (A.ἆ.support X) ((ἃ.bT B.ἆ.ἇ B.ἆ.Ἁ (r-δ)).support X)
  rw [Bl]
  exact ἃ.bs X _ _ (by dsimp[r];linarith)
 have hA2:A.Compatible H X BN:=by
  left
  change ϊ (A.ἆ.support X) ((ἃ.bT B.ἆ.ἇ (r+δ) B.ἆ.Ἀ).support X)
  rw [Bl]
  exact ἃ.br X _ _ (Ϣ _)
 let W:ν (aa n):={A,BO,BN}
 have hW:H.ἐ G X q W:=by
  apply H.fQ G X
  ·apply H.fQ G X (H.fP G X Hy) CQ
   intro D hD
   simpa only[ϖ.mp hD] using h12
  ·exact hA
  ·intro D hD
   rcases Ϙ.mp hD with rfl| hD
   ·exact hA1
   ·simpa only[ϖ.mp hD] using hA2
 have zt:A.ai∈B.conflict H:=
  aa.bJ H hA.1 yD.1 (xq B hB) xr.1
 have xQ:∀D∈Z.erase B,∀C∈W,D.Compatible H X C:=by
  intro D hD C hC
  obtain ⟨hDB,hDZ⟩:=Ð.mp hD
  have hBC:B.Compatible H X D:=H.eB G X hZ hB hDZ hDB.symm
  apply aa.cV H X
  rcases Ϙ.mp hC with rfl| hC
  ·exact aa.jT H G X hZ hA.1 hB hDZ hDB.symm zt xq
    (aa.dr H X hδ.le Bl xr)
  rcases Ϙ.mp hC with rfl| hC
  ·exact aa.bV H X hBC
    (B.dv H X (Ϣ _) h1b).1 (Ý _)
  ·have heq:=ϖ.mp hC
   subst C
   exact aa.bV H X hBC
    (B.dv H X h2a (Ϣ _)).1 (Ý _)
 have hBF:B∉F:=by
  intro hh
  rw [(hF B hh).2]at ym
  simp at ym
 have xG:aa.ao F δ ε B+AAcct.ἔ*δ<=
   ∑D∈W,aa.ao F δ ε D:=by
  have Gu:=aa.kt H X hX CQ.1 CQ.2.2.1 h12
  have Gt:=aa.kt H X hX hA.1 hA.2.2.1 hA1
  have Gs:=aa.kt H X hX hA.1 hA.2.2.1 hA2
  have HA:A∉({BO,BN}:ν (aa n)):=by simp[Gt,Gs]
  have HB:BO∉({BN}:ν (aa n)):=by simpa using Gu
  dsimp [W]
  rw [Ŧ HA,Ŧ HB,sum_singleton]
  rw [aa.ao,Ϭ hBF,ym]
  rw [show aa.ao F δ ε A=AAcct.iz δ ε by simp[aa.ao,hAF]]
  rw[aa.fG (λD hD=>(hF D hD).1) B,
   aa.fG (λD hD=>(hF D hD).1) B,ym]
  have hh:=AAcct.uj hδ.le hε
   (aa.jh H X xr).le
   (show (r-δ-B.ἆ.Ἁ)+(B.ἆ.Ἀ-(r+δ))=B.ἆ.width-2*δ by
    dsimp[ἃ.width];ring)
  linarith
 refine ⟨Z.erase B∪W,H.ic G X hZ hW B xQ,
  H.fa G X hX hZ hB xQ _ xG,?_⟩
 intro D hD
 rcases ώ.mp hD with hD| hD
 ·exact Θ (Ϯ hD)
 right
 rcases Ϙ.mp hD with rfl| hD
 ·exact Θ rfl
 right
 rcases Ϙ.mp hD with rfl| hD
 ·exact ⟨B.ἆ.Ἁ,r-δ,rfl,Ϣ _,h1b,h1a⟩
 ·have heq:=ϖ.mp hD
  exact ⟨r+δ,B.ἆ.Ἀ,heq,h2a,Ϣ _,h2b⟩
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} (H:ἄ n) (G:ἅ n m)
 (X:κ n ->κ h ->ζ)
namespace aa
def aX (B:aa n) (a b:ζ):ν (aa n):=
 if a<b then {B.restriction a b}else ∅
lemma aJ {B D:aa n} {a b:ζ}:
  D∈B.aX a b↔a<b∧D=B.restriction a b:=by
 by_cases hh:a<b<;>simp[aX,hh]
lemma dn {q a b:ζ} {B:aa n} (hB:B.Valid H G X q)
  (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ):
  H.ἐ G X q (B.aX a b):=by
 by_cases hab:a<b
 ·rw[aX,ϭ hab]
  exact H.fP G X (fH H G X hB ha hb hab)
 ·rw[aX,Ϭ hab]
  exact H.uZ G X q
lemma da {B D:aa n} {a b:ζ}
  (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ)
  (hD:D∈B.aX a b):D.ka H X B:=by
 obtain ⟨hab,rfl⟩:=aJ.mp hD
 exact B.dv H X ha hb
lemma dq {F:ν (aa n)}
  (hF:∀D∈F,D.ἆ.bR=Ϛ) (B:aa n) (a b:ζ)
  {δ ε:ζ} (hδ:0<=δ):
  (∑D∈B.aX a b,ao F δ ε D)=
   AAcct.base B.aK.isSome (b-a) δ:=by
 by_cases hab:a<b
 ·rw[aX,ϭ hab,sum_singleton,fG hF]
 ·rw[aX,Ϭ hab,Sd,AAcct.ra _ (by linarith) hδ]
lemma fo (B:aa n) {a b c d:ζ} (hbc:b<=c)
  {D E:aa n} (hD:D∈B.aX a b) (hE:E∈B.aX c d):
  D.Compatible H X E:=by
 obtain ⟨_,rfl⟩:=aJ.mp hD
 obtain ⟨_,rfl⟩:=aJ.mp hE
 exact Θ (ἃ.bU X B.ἆ.ἇ hbc)
end aa
lemma ta (hX:∀v,binary (X v))
  {q δ ε a b:ζ} (hδ:0<δ) (hε:ε<=δ/1536)
  {F Z M:ν (aa n)} (hF:∀D∈F,
   D.ἆ.bR=Ϛ∧D.ἆ.width=δ∧D.aK=Ϝ)
  (hZ:H.ἐ G X q Z) {B:aa n} (hB:B∈Z)
  (hMZ:H.ἐ G X q M) (hMF:M⊆F)
  (CO:∀A∈M,A.ἆ=ἃ.ball A.ἆ.ἇ δ)
  (hno:B.aK=Ϝ) (yj:512*δ<B.ἆ.width)
  (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ) (hab:a<=b)
  (zo:∀A∈M,a-δ<af (X A.ἆ.ἇ) (X B.ἆ.ἇ)∧
   af (X A.ἆ.ἇ) (X B.ἆ.ἇ)<b+δ)
  (xr:∀A∈M,A.bS H X 256 δ B)
  (xq:∀A∈M,∀D∈Z,D.ai⊂A.ai ->D.ai∈A.bf)
  (xL:765*δ<=(M.card:ζ)*δ) (yO:3*(b-a)<=(M.card:ζ)*δ):
  ∃Z':ν (aa n),H.ἐ G X q Z'∧
   (∑D∈Z,aa.ao F δ ε D)+AAcct.ἔ*(M.card:ζ)*δ<=
    ∑D∈Z',aa.ao F δ ε D∧
   ∀D∈Z',D∈Z∨D∈M∨∃c d,D=B.restriction c d∧
    B.ἆ.Ἁ<=c∧d<=B.ἆ.Ἀ∧c<d:=by
 let As:=B.aX B.ἆ.Ἁ (a-2*δ)
 let Ar:=B.aX (b+2*δ) B.ἆ.Ἀ
 let W:=As∪Ar∪M
 have yD:=hZ.1 B hB
 have h1b:a-2*δ<=B.ἆ.Ἀ:=by linarith
 have h2a:B.ἆ.Ἁ<=b+2*δ:=by linarith
 have AX:H.ἐ G X q As:=
  B.dn H G X yD (Ϣ _) h1b
 have CL:H.ἐ G X q Ar:=
  B.dn H G X yD h2a (Ϣ _)
 have h12:∀D∈As,∀E∈Ar,D.Compatible H X E:=by
  intro D hD E hE
  exact B.fo H X (by linarith:a-2*δ<=b+2*δ) hD hE
 have hWM:∀D∈As∪Ar,∀A∈M,D.Compatible H X A:=by
  intro D hD A hAM
  apply aa.cV H X
  left
  rw [CO A hAM]
  rcases ώ.mp hD with hD| hD
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hD
   exact ἃ.bs X _ _ (by linarith[(zo A hAM).1])
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hD
   exact ἃ.br X _ _ (by linarith[(zo A hAM).2])
 have Hn:=H.dQ G X AX CL h12
 have hW:H.ἐ G X q W:=H.dQ G X Hn hMZ hWM
 have xQ:∀D∈Z.erase B,∀C∈W,D.Compatible H X C:=by
  intro D hD C hC
  obtain ⟨hDB,hDZ⟩:=Ð.mp hD
  have hBD:=H.eB G X hZ hB hDZ hDB.symm
  apply aa.cV H X
  rcases ώ.mp hC with hC| hC
  ·rcases ώ.mp hC with hC| hC
   ·have hh:=B.da H X (Ϣ _) h1b hC
    exact aa.bV H X hBD hh.1 hh.2
   ·have hh:=B.da H X h2a (Ϣ _) hC
    exact aa.bV H X hBD hh.1 hh.2
  ·have zt:=aa.bJ H (hMZ.1 C hC).1 yD.1
    (xq C hC B hB) (xr C hC).1
   exact aa.jT H G X hZ (hMZ.1 C hC).1 hB hDZ hDB.symm zt
    (xq C hC) (aa.dr H X hδ.le (CO C hC) (xr C hC))
 have hBF:B∉F:=by
  intro hh
  rw [(hF B hh).2.1]at yj
  linarith
 have xG:aa.ao F δ ε B+AAcct.ἔ*(M.card:ζ)*δ<=
   ∑D∈W,aa.ao F δ ε D:=by
  have IC:=H.cE G X hX AX h12
  have hdM:=H.cE G X hX Hn hWM
  dsimp only[W]
  rw[Ŋ hdM,Ŋ IC,
   aa.dq (λD hD=>(hF D hD).1) B _ _ hδ.le,
   aa.dq (λD hD=>(hF D hD).1) B _ _ hδ.le]
  have FY:(∑D∈M,aa.ao F δ ε D)=
    (M.card:ζ)*AAcct.iz δ ε:=by
   calc
    _=∑D∈M,AAcct.iz δ ε:=Ρ rfl (λD hD=>by
     simp only[aa.ao,ϭ (hMF hD)])
    _=_:=by simp
  rw[FY,aa.ao,Ϭ hBF,hno,Sp]
  exact AAcct.wc hδ.le hε (Ψ _) yj.le
   (by dsimp[ἃ.width];ring) yO xL
 refine ⟨Z.erase B∪W,H.ic G X hZ hW B xQ,
  H.fa G X hX hZ hB xQ _ xG,?_⟩
 intro D hD
 rcases ώ.mp hD with hD| hD
 ·exact Θ (Ϯ hD)
 right
 rcases ώ.mp hD with hD| hD
 ·right
  rcases ώ.mp hD with hD| hD
  ·obtain ⟨xB,heq⟩:=aa.aJ.mp hD
   exact ⟨B.ἆ.Ἁ,a-2*δ,heq,Ϣ _,h1b,xB⟩
  ·obtain ⟨xB,heq⟩:=aa.aJ.mp hD
   exact ⟨b+2*δ,B.ἆ.Ἀ,heq,h2a,Ϣ _,xB⟩
 ·exact Θ hD
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} (H:ἄ n) (G:ἅ n m)
 (X:κ n ->κ h ->ζ)
namespace aa
lemma td {B:aa n} (yl:B.Shape H) (hno:B.aK=Ϝ)
  {t:ν (κ n)} (ht:t∈B.conflict H) {a b c d:ζ}
  (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ)
  (hc:B.ἆ.Ἁ<=c) (hd:d<=B.ἆ.Ἀ):
  (B.aY t a b).ka H X B∧(B.aV t c d).ka H X B:=by
 obtain ⟨h1,h2⟩:=gy H yl hno ht a b c d
 exact ⟨⟨ἃ.ch X B.ἆ ha hb,h1▸ϕ _ _⟩,
  ⟨ἃ.ch X B.ἆ hc hd,h2▸ϕ _ _⟩⟩
lemma qF {F:ν (aa n)} (hF:∀D∈F,D.ἆ.bR=Ϛ)
  {B:aa n} (hB:B.ἆ.bR=ö) (δ ε:ζ):
  ao F δ ε B=AAcct.base B.aK.isSome B.ἆ.width δ:=by
 rw[ao,Ϭ]
 intro hh
 have:=hF B hh
 simp [hB]at this
end aa
lemma rt (hX:∀v,binary (X v))
  {q δ ε a b M:ζ} (hδ:0<δ)
  {F Z:ν (aa n)} (hF:∀D∈F,
   D.ἆ.bR=Ϛ∧D.ἆ.width=δ)
  (hZ:H.ἐ G X q Z) {B:aa n} (hB:B∈Z)
  (hno:B.aK=Ϝ) (yj:512*δ<B.ἆ.width)
  {t:ν (κ n)} (ht:t∈B.conflict H)
  (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ)
  (Av:255*δ<=b-a) (yr:M*δ<=3*(b-a))
  (zM:(B.aY t (a+δ) (b-δ)).Valid H G X q)
  (yv:(B.aV t a b).Valid H G X q):
  ∃Z':ν (aa n),H.ἐ G X q Z'∧
   (∑D∈Z,aa.ao F δ ε D)+AAcct.ἔ*M*δ<=
    ∑D∈Z',aa.ao F δ ε D∧
   ∀D∈Z',D∈Z∨D=B.aY t (a+δ) (b-δ)∨
    D=B.aV t a b∨∃c d,D=B.restriction c d∧
     B.ἆ.Ἁ<=c∧d<=B.ἆ.Ἀ∧c<d:=by
 let C:=B.aY t (a+δ) (b-δ)
 let D:=B.aV t a b
 let As:=B.aX B.ἆ.Ἁ a
 let Ar:=B.aX b B.ἆ.Ἀ
 let CW:=As∪Ar
 let CV:=ϝ C CW
 let W:=ϝ D CV
 have hab:a<=b:=by linarith
 have hv:=hZ.1 B hB
 have AX:H.ἐ G X q As:=
  aa.dn H G X hv (Ϣ _) (hab.trans hb)
 have CL:H.ἐ G X q Ar:=
  aa.dn H G X hv (ha.trans hab) (Ϣ _)
 have h12:∀E∈As,∀J∈Ar,E.Compatible H X J:=by
  intro E hE J hJ
  exact aa.fo H X B hab hE hJ
 have Hk:H.ἐ G X q CW:=H.dQ G X AX CL h12
 have hC0:∀E∈CW,C.Compatible H X E:=by
  intro E hE
  rcases ώ.mp hE with hE| hE
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hE
   exact Θ ((ἃ.bU X B.ἆ.ἇ (by linarith:a<=a+δ)).symm)
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hE
   exact Θ (ἃ.bU X B.ἆ.ἇ (by linarith:b-δ<=b))
 have Hj:H.ἐ G X q CV:=H.fQ G X Hk zM hC0
 have hD3:∀E∈CV,D.Compatible H X E:=by
  intro E hE
  rcases Ϙ.mp hE with rfl| hE
  ·exact Γ (aa.ll H hv.1 hno ht (a+δ) (b-δ) a b).symm
  rcases ώ.mp hE with hE| hE
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hE
   exact Θ ((ἃ.bU X B.ἆ.ἇ (Ϣ a)).symm)
  ·obtain ⟨_,rfl⟩:=aa.aJ.mp hE
   exact Θ (ἃ.bU X B.ἆ.ἇ (Ϣ b))
 have hW:H.ἐ G X q W:=H.fQ G X Hj yv hD3
 have hCD:=aa.td H X hv.1 hno ht
  (show B.ἆ.Ἁ<=a+δ by linarith) (show b-δ<=B.ἆ.Ἀ by linarith) ha hb
 have hWB:∀E∈W,E.ka H X B:=by
  intro E hE
  rcases Ϙ.mp hE with rfl| hE
  ·exact hCD.2
  rcases Ϙ.mp hE with rfl| hE
  ·exact hCD.1
  rcases ώ.mp hE with hE| hE
  ·exact aa.da H X (Ϣ _) (hab.trans hb) hE
  ·exact aa.da H X (ha.trans hab) (Ϣ _) hE
 have xQ:∀J∈Z.erase B,∀E∈W,J.Compatible H X E:=by
  intro J hJ E hE
  obtain ⟨hne,hJ⟩:=Ð.mp hJ
  exact aa.cV H X (aa.bV H X
   (H.eB G X hZ hB hJ hne.symm) (hWB E hE).1 (hWB E hE).2)
 have hBF:B∉F:=by
  intro hh
  rw [(hF B hh).2]at yj
  linarith
 have hDC:D∉CV:=by
  intro hh
  exact aa.cY H X D hX yv.1 yv.2.2.1 (hD3 D hh)
 have hCW:C∉CW:=by
  intro hh
  exact aa.cY H X C hX zM.1 zM.2.2.1 (hC0 C hh)
 have xG:aa.ao F δ ε B+AAcct.ἔ*M*δ<=
   ∑E∈W,aa.ao F δ ε E:=by
  have xE:=H.cE G X hX AX h12
  change _<=∑E∈ϝ D CV,_
  rw [Ŧ hDC]
  change _<=_+(∑E∈ϝ C CW,_)
  rw [Ŧ hCW]
  change _<=_+(_+(∑E∈As∪Ar,_))
  rw[Ŋ xE,
   aa.dq (λD hD=>(hF D hD).1) B _ _ hδ.le,
   aa.dq (λD hD=>(hF D hD).1) B _ _ hδ.le,
   aa.qF (λD hD=>(hF D hD).1) (show D.ἆ.bR=ö from rfl),
   aa.qF (λD hD=>(hF D hD).1) (show C.ἆ.bR=ö from rfl),
   aa.ao,Ϭ hBF]
  simp only[D,C,aa.aY,aa.aV,ἃ.bT,
   hno,Sp,Option.isSome_some,ἃ.width]
  have hh:=AAcct.vA hδ.le yj.le
   (R₁:=a-B.ἆ.Ἁ) (R₂:=B.ἆ.Ἀ-b) (L:=b-a)
   (by dsimp[ἃ.width];ring) Av yr
  rw[show b-δ-(a+δ)=b-a-2*δ by ring]
  dsimp only[ἃ.width]at hh
  linarith
 refine ⟨Z.erase B∪W,H.ic G X hZ hW B xQ,
  H.fa G X hX hZ hB xQ _ xG,?_⟩
 intro E hE
 rcases ώ.mp hE with hE| hE
 ·exact Θ (Ϯ hE)
 right
 rcases Ϙ.mp hE with heq| hE
 ·exact Γ (Θ heq)
 rcases Ϙ.mp hE with heq| hE
 ·exact Θ heq
 right;right
 rcases ώ.mp hE with hE| hE
 ·obtain ⟨xB,heq⟩:=aa.aJ.mp hE
  exact ⟨B.ἆ.Ἁ,a,heq,Ϣ _,hab.trans hb,xB⟩
 ·obtain ⟨xB,heq⟩:=aa.aJ.mp hE
  exact ⟨b,B.ἆ.Ἀ,heq,ha.trans hab,Ϣ _,xB⟩
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
open scoped Classical
open Matrix
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {δ η:ζ}
namespace ABag
lemma mn (A:H.ABag G X δ η) {u:κ n} (hu:u∈A.al):
  ∃v∈H.parent A.ai\A.ai,af (X u) (X v)<δ∧
   ∃e:κ m,(G.Ἃ e=u∧G.Ἄ e=v)∨
    (G.Ἃ e=v∧G.Ἄ e=u):=by
 obtain ⟨huT,e,he,heu,hlen⟩:=A.eR u hu
 obtain ⟨heP,heT⟩:=π.mp he
 obtain ⟨hlP,hrP⟩:=(G.ay _ _).mp heP
 rcases heu with heu| heu
 ·have hrT:G.Ἄ e∉A.ai:=by
   rcases heT with hh| hh
   ·exact hh.2
   ·exact (hh.2 (heu.symm▸huT)).elim
  refine ⟨G.Ἄ e,Φ.mpr ⟨hrP,hrT⟩,?_,e,Θ ⟨heu,rfl⟩⟩
  simpa only[heu] using hlen
 ·have hlT:G.Ἃ e∉A.ai:=by
   rcases heT with hh| hh
   ·exact (hh.2 (heu.symm▸huT)).elim
   ·exact hh.2
  refine ⟨G.Ἃ e,Φ.mpr ⟨hlP,hlT⟩,?_,e,Γ ⟨rfl,heu⟩⟩
  simpa only[heu,cp] using hlen
def cd (A:H.ABag G X δ η) (u:κ n):κ n:=
 if hu:u∈A.al then (A.mn hu).choose else u
lemma kk (A:H.ABag G X δ η) {u:κ n} (hu:u∈A.al):
  A.cd u∈H.parent A.ai\A.ai∧
   af (X u) (X (A.cd u))<δ∧
   ∃e:κ m,(G.Ἃ e=u∧G.Ἄ e=A.cd u)∨
    (G.Ἃ e=A.cd u∧G.Ἄ e=u):=by
 simpa only[cd,Ų hu] using (A.mn hu).choose_spec
lemma ie (A:H.ABag G X δ η) (P:ν (ν (κ n))):
  Ĺ (A.input P):=by
 intro u v hh
 exact Ν (λB:aa n=>B.ἆ.ἇ) hh
lemma qE (A:H.ABag G X δ η) {q:ζ}
  {P:ν (ν (κ n))} {U:ν (κ n)} (hU:U⊆A.al)
  (hvalid:∀u∈U,(A.input P u).Valid H G X q):
  H.ἐ G X q (U.image (A.input P)):=by
 constructor
 ·intro B hB
  obtain ⟨u,hu,rfl⟩:=Ε.mp hB
  exact hvalid u hu
 ·intro B hB D hD hne xW
  obtain ⟨u,hu,rfl⟩:=Ε.mp hB
  obtain ⟨v,hv,rfl⟩:=Ε.mp hD
  exact (xW (A.disjoint (hU hu) (hU hv) (λhh=>hne (Ν (A.input P) hh)))).elim
end ABag
namespace aa
lemma sC (_hX:∀v,binary (X v)) {q:ζ}
  {Z:ν (aa n)} (hZ:H.ἐ G X q Z)
  {A B D:aa n} (hA:A.Shape H) (hB:B∈Z) (hD:D∈Z)
  (xq:∀E∈Z,E.ai⊂A.ai ->E.ai∈A.bf)
  (hAB:(A.conflict H∩B.conflict H).Nonempty)
  (hAD:(A.conflict H∩D.conflict H).Nonempty)
  (xC:A.ἆ.support X⊆D.ἆ.support X)
  (AJ:¬ϊ (A.ἆ.support X) (B.ἆ.support X)):B=D:=by
 by_contra hne
 have hba:=bJ H hA (hZ.1 B hB).1 (xq B hB) hAB
 have hda:=bJ H hA (hZ.1 D hD).1 (xq D hD) hAD
 rcases H.eB G X hZ hB hD hne with hh| hh
 ·exact AJ ((hh.symm).mono_left xC)
 ·exact Ϗ.mp hh hba hda
lemma eM (hX:∀v,binary (X v))
  {A B:aa n} (hA:A.Shape H) (hB:B.Shape H)
  (hAv:A.ἆ.Valid X) (hδ:0<=δ)
  (AT:A.ἆ=ἃ.ball A.ἆ.ἇ δ)
  (xq:B.ai⊂A.ai ->B.ai∈A.bf)
  (xI:B.ai=A.ai ->ϊ (A.ἆ.support X) (B.ἆ.support X))
  (xr:A.bS H X 256 δ B):A.ai⊂B.ai:=by
 have IL:=bJ H hA hB xq xr.1
 have xC:=(H.mem_domain.mp IL).2.1
 apply Ü.mpr
 refine ⟨xC,?_⟩
 intro hh
 obtain ⟨z,hz⟩:=ἃ.cZ hX hAv
 exact ù.mp (xI hh.symm) hz
  (dr H X hδ AT xr hz)
end aa
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {δ η:ζ}
namespace ABag
lemma sS (A:H.ABag G X δ η) {q:ζ}
  (hq:0<q) (xo:H.ak G q) (hη:3072/q<=η)
  {U:ν (κ n)} (hU:U⊆A.al) (zN:A.al.card<=2*U.card):
  ∃R:ν (κ n),R⊆H.parent A.ai\A.ai∧
   G.aF R (q/4)∧768<=(U.filter (λu=>A.cd u∈R)).card:=by
 obtain ⟨J,hJ,hJc,xL⟩:=G.iE hq
  (xo (H.parent A.ai) (H.py A.ai A.cA A.jP))
  (H.nonempty A.ai A.cA) (H.gE A.ai A.cA A.jP)
 have hJn:J.Nonempty:=by
  have AI:(H.parent A.ai\A.ai).Nonempty:=
   Sm.mpr (H.gE A.ai A.cA A.jP).not_subset
  rw[<-hJ.2.2]at AI
  obtain ⟨R,hR,_⟩:=biUnion_nonempty.mp AI
  exact ⟨R,hR⟩
 have xw:∀u∈U,∃R∈J,A.cd u∈R:=by
  intro u hu
  have hh:=(A.kk (hU hu)).1
  rw [<-hJ.2.2]at hh
  simpa only[ϓ,id_eq] using hh
 have hb:=H.gh G xo A.cA A.jP
 have HP:3072<=η*q:=(ϩ hq).mp hη
 have hsum:=Υ A.assignment hq.le
 have yh:=Υ HP
  (Ψ (H.ab G A.ai).card:(0:ζ)<=_)
 have EK:(A.al.card:ζ)<=2*(U.card:ζ):=by exact_mod_cast zN
 have hmul:=Β EK hq.le
 obtain ⟨R,hR,zb⟩:=xD.nG U J
  (λu R=>A.cd u∈R) hJn xw hq (Õ hq hb)
  (by simpa[ϣ,ἄ.ab] using xL)
  (by nlinarith)
 exact ⟨R,(hJ.1 R hR).2,hJc R hR,zb⟩
lemma qf (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q:ζ} {P:ν (ν (κ n))} {U:ν (κ n)}
  {Z:ν (aa n)} (hZ:H.ἐ G X q Z)
  (yl:∀u∈U,(A.input P u).Shape H)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xr:∀u∈U,∃D∈Z,(A.input P u).bS H X 256 δ D)
  {B:aa n} (hB:B∈Z) {xU:κ n}
  (yt:(A.input P xU).bS H X 256 δ B)
  {a b:ζ} (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ)
  {u:κ n} (hu:u∈U)
  (hr:a-δ<af (X u) (X B.ἆ.ἇ)∧
   af (X u) (X B.ἆ.ἇ)<b+δ):
  (A.input P u).bS H X 256 δ B:=by
 obtain ⟨D,hD,Cm⟩:=xr u hu
 have Ha:((A.input P u).conflict H∩B.conflict H).Nonempty:=yt.1
 have AJ:¬ϊ ((A.input P u).ἆ.support X) (B.ἆ.support X):=
  ἃ.rb hX (hZ.1 B hB).2.2.1 u A.Ἂ
   (by linarith[hr.1]) (by linarith[hr.2])
 have heq:B=D:=aa.sC hX hZ (yl u hu) hB hD
  (λE hE xC=>by simpa[input,aa.bf] using xq E hE xC)
  Ha Cm.1 (aa.dr H X A.Ἂ.le rfl Cm) AJ
 exact heq.symm▸Cm
end ABag
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {δ η:ζ}
namespace ABag
lemma vD (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q:ζ} {P:ν (ν (κ n))} {U:ν (κ n)}
  (hU:U⊆A.al) {Z:ν (aa n)}
  (hZ:H.ἐ G X q Z)
  (yl:∀u∈U,(A.input P u).Shape H)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xr:∀u∈U,∃D∈Z,(A.input P u).bS H X 256 δ D)
  (hno:∀u∈U,∀D∈Z,(A.input P u).bS H X 256 δ D ->D.aK=Ϝ)
  {R:ν (κ n)} (zb:768<=(U.filter (λu=>A.cd u∈R)).card):
  ∃(B:aa n) (a b:ζ) (M:ν (κ n)) (u₁ u₂:κ n),
   B∈Z∧B.aK=Ϝ∧B.ἆ.Ἁ<=a∧b<=B.ἆ.Ἀ∧a<=b∧
   M.Nonempty∧M=U.filter (λu=>a-δ<af (X u) (X B.ἆ.ἇ)∧
    af (X u) (X B.ἆ.ἇ)<b+δ)∧
   (∀u∈M,(A.input P u).bS H X 256 δ B)∧
   (768<=M.card∨255*δ<=b-a)∧
   u₁∈U∧u₂∈U∧A.cd u₁∈R∧A.cd u₂∈R∧
   af (X (A.cd u₁)) (X B.ἆ.ἇ)<=a∧
   b<=af (X (A.cd u₂)) (X B.ἆ.ἇ)∧
   af (X u₁) (X B.ἆ.ἇ)<=a+δ∧
   b-δ<=af (X u₂) (X B.ἆ.ἇ):=by
 let K:=U.filter (λu=>A.cd u∈R)
 have hKn:K.Nonempty:=ϥ.mp (Õ (by norm_num:0<768) zb)
 obtain ⟨xU,xP⟩:=hKn
 obtain ⟨B,hB,yt⟩:=xr xU (π.mp xP).1
 let ρ:=λu=>af (X u) (X B.ἆ.ἇ)
 obtain ⟨u₁,yV,yf⟩:=K.exists_min_image (λu=>ρ (A.cd u)) ⟨xU,xP⟩
 obtain ⟨u₂,zF,xN⟩:=K.exists_max_image (λu=>ρ (A.cd u)) ⟨xU,xP⟩
 let a:=ϑ B.ἆ.Ἁ (ρ (A.cd u₁))
 let b:=min B.ἆ.Ἀ (ρ (A.cd u₂))
 let M:=U.filter (λu=>a-δ<ρ u∧ρ u<b+δ)
 have yJ (u:κ n) (hu:u∈U):|ρ u -ρ (A.cd u)|<δ:=
  (nH _ _ _).trans_lt (A.kk (hU hu)).2.1
 have DN:=xD.ji A.Ἂ (yf xU xP) (xN xU xP)
  yt.2.1 yt.2.2 (yJ xU (π.mp xP).1)
 have hMn:M.Nonempty:=⟨xU,π.mpr ⟨(π.mp xP).1,DN.2⟩⟩
 have DE:∀u∈M,(A.input P u).bS H X 256 δ B:=by
  intro u hu
  obtain ⟨hu,hr⟩:=π.mp hu
  exact A.qf hX hZ yl xq xr hB yt
   (ϰ _ _) (Uz _ _) hu hr
 have zO:768<=M.card∨255*δ<=b-a:=by
  by_cases hs:K⊆M
  ·exact Θ (zb.trans (ϛ hs))
  ·obtain ⟨u,hu,huM⟩:=Finset.not_subset.mp hs
   have hr:¬(a-δ<ρ u∧ρ u<b+δ):=
    λhh=>huM (π.mpr ⟨(π.mp hu).1,hh⟩)
   exact Γ (xD.vC A.Ἂ (yf xU xP) (xN xU xP)
    yt.2.1 yt.2.2 (yJ xU (π.mp xP).1)
    (yf u hu) (xN u hu) (yJ u (π.mp hu).1) hr)
 have Gr:=(WS.mp (yJ u₁ (π.mp yV).1)).2
 have Gq:=(WS.mp (yJ u₂ (π.mp zF).1)).1
 refine ⟨B,a,b,M,u₁,u₂,hB,hno xU (π.mp xP).1 B hB yt,
  ϰ _ _,Uz _ _,DN.1,hMn,rfl,DE,zO,
  (π.mp yV).1,(π.mp zF).1,(π.mp yV).2,(π.mp zF).2,
  û _ _,TT _ _,?_,?_⟩
 ·change ρ u₁<=a+δ
  have hh:ρ (A.cd u₁)<=a:=û _ _
  linarith
 ·change b-δ<=ρ u₂
  have hh:b<=ρ (A.cd u₂):=TT _ _
  linarith
end ABag
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
namespace aa
def dT (D B:aa n):Prop:=
 D.ἆ.ἇ=B.ἆ.ἇ∧B.ἆ.Ἁ<=D.ἆ.Ἁ∧
  D.ἆ.Ἀ<=B.ἆ.Ἀ∧D.conflict H⊆B.conflict H
lemma ps (B:aa n):B.dT (H:=H) B:=
 ⟨rfl,Ϣ _,Ϣ _,Ý _⟩
lemma jz (B:aa n) {a b:ζ}
 (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ):
 (B.restriction a b).dT (H:=H) B:=⟨rfl,ha,hb,Ý _⟩
lemma mW {B:aa n} (hB:B.Shape H) (hno:B.aK=Ϝ)
  {t:ν (κ n)} (ht:t∈B.conflict H) {a b c d:ζ}
  (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ)
  (hc:B.ἆ.Ἁ<=c) (hd:d<=B.ἆ.Ἀ):
  (B.aY t a b).dT (H:=H) B∧
   (B.aV t c d).dT (H:=H) B:=by
 obtain ⟨h1,h2⟩:=gy H hB hno ht a b c d
 refine ⟨⟨rfl,ha,hb,?_⟩,⟨rfl,hc,hd,?_⟩⟩
 ·rw[h1];exact ϕ _ _
 ·rw[h2];exact ϕ _ _
def aT (δ:ζ) (Z:ν (aa n)) (A:aa n):Prop:=
 ∃B∈Z,A.bS H X 256 δ B
end aa
def gA (F Z Z':ν (aa n)):Prop:=
 ∀D∈Z',D∈F∨∃B∈Z,D.dT (H:=H) B
def bz (t:ν (κ n)) (Z Z':ν (aa n)):Prop:=
 ∀D∈Z',D.ai=t∨∃B∈Z,D.ai=B.ai
lemma jj {δ:ζ} (hδ:0<=δ)
  {F Z Z':ν (aa n)} (hF:∀D∈F,D.ἆ.width=δ)
  (yu:gA (H:=H) F Z Z') {A:aa n}
  (hh:A.aT (H:=H) (X:=X) δ Z'):A.aT (H:=H) (X:=X) δ Z:=by
 obtain ⟨D,hD,hint⟩:=hh
 rcases yu D hD with hD| ⟨B,hB,Bg⟩
 ·exact (aa.qt H X (by norm_num:(1:ζ)<=256) hδ A D
   (hF D hD).le hint).elim
 ·exact ⟨B,hB,aa.nJ H X Bg.1 Bg.2.1 Bg.2.2.1 Bg.2.2.2 hint⟩
lemma nC {t:ν (κ n)} {P:ν (ν (κ n))}
  {Z Z':ν (aa n)} (hold:∀B∈Z,B.ai⊂t ->B.ai∈P)
  (yu:bz t Z Z'):∀B∈Z',B.ai⊂t ->B.ai∈P:=by
 intro B hB hs
 rcases yu B hB with hh| ⟨D,hD,hh⟩
 ·exact (hs.ne hh).elim
 ·rw[hh]at hs⊢
  exact hold D hD hs
namespace ABag
variable {δ η:ζ} (A:H.ABag G X δ η)
def aP (P:ν (ν (κ n))) (U:ν (κ n))
  (Z:ν (aa n)):Prop:=
 ∀u∈U,(A.input P u).aT (H:=H) (X:=X) δ Z ->
  ∀B∈Z,B.ai=A.ai ->
   ϊ ((ἃ.ball u δ).support X) (B.ἆ.support X)
lemma ff {F Z Z' Q:ν (aa n)}
  (hQ:∀D∈Q,D∈F∨∃B∈Z,D.dT (H:=H) B)
  (xV:∀D∈Z',D∈Z∨D∈Q∨∃B∈Z,∃a b,
   D=B.restriction a b∧B.ἆ.Ἁ<=a∧b<=B.ἆ.Ἀ):
  gA (H:=H) F Z Z':=by
 intro D hD
 rcases xV D hD with hD| hD| ⟨B,hB,a,b,rfl,ha,hb⟩
 ·exact Γ ⟨D,hD,D.ps⟩
 ·exact hQ D hD
 ·exact Γ ⟨B,hB,B.jz ha hb⟩
lemma ib {Z Z' Q:ν (aa n)}
  (hQ:∀D∈Q,D.ai=A.ai∨∃B∈Z,D.ai=B.ai)
  (xV:∀D∈Z',D∈Z∨D∈Q∨∃B∈Z,∃a b,
   D=B.restriction a b∧B.ἆ.Ἁ<=a∧b<=B.ἆ.Ἀ):
  bz A.ai Z Z':=by
 intro D hD
 rcases xV D hD with hD| hD| ⟨B,hB,a,b,rfl,_⟩
 ·exact Γ ⟨D,hD,rfl⟩
 ·exact hQ D hD
 ·exact Γ ⟨B,hB,rfl⟩
lemma eK {P:ν (ν (κ n))} {U V:ν (κ n)}
  (hVU:V⊆U) {Z Z' Q F:ν (aa n)}
  (hF:∀D∈F,D.ἆ.width=δ) (yu:gA (H:=H) F Z Z')
  (xI:A.aP P U Z)
  (hQ:∀D∈Q,D.ai=A.ai ->∀u∈V,
   (A.input P u).aT (H:=H) (X:=X) δ Z ->
   ϊ ((ἃ.ball u δ).support X) (D.ἆ.support X))
  (xV:∀D∈Z',D∈Z∨D∈Q∨∃B∈Z,∃a b,
   D=B.restriction a b∧B.ἆ.Ἁ<=a∧b<=B.ἆ.Ἀ):
  A.aP P V Z':=by
 intro u hu hint D hD zh
 have zi:=jj A.Ἂ.le hF yu hint
 rcases xV D hD with hD| hD| ⟨B,hB,a,b,rfl,ha,hb⟩
 ·exact xI u (hVU hu) zi D hD zh
 ·exact hQ D hD zh u hu zi
 ·exact (xI u (hVU hu) zi B hB zh).mono_right
   (ἃ.ch X B.ἆ ha hb)
end ABag
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {δ η:ζ}
namespace ABag
lemma je (A:H.ABag G X δ η) {P:ν (ν (κ n))}
  {F Z Z' Q:ν (aa n)} {M:ν (κ n)}
  (hF:∀D∈F,D.ἆ.bR=Ϛ)
  (hQ:∀D∈Q,D∈F ->∃u∈M,D=A.input P u)
  (xV:∀D∈Z',D∈Z∨D∈Q∨∃B∈Z,∃a b,
   D=B.restriction a b∧B.ἆ.Ἁ<=a∧b<=B.ἆ.Ἀ):
  ∀D∈Z',D∈F ->D∈Z∨∃u∈M,D=A.input P u:=by
 intro D hD hDF
 rcases xV D hD with hD| hD| ⟨B,hB,a,b,rfl,_⟩
 ·exact Θ hD
 ·exact Γ (hQ D hD hDF)
 ·exact (aa.gd hF B a b hDF).elim
structure iN (A:H.ABag G X δ η)
  (q ε:ζ) (P:ν (ν (κ n)))
  (F Z:ν (aa n)) (U:ν (κ n))where
 dY:ν (κ n)
 next:ν (aa n)
 nonempty:dY.Nonempty
 rm:∀u∈dY,u∈U∧
  (A.input P u).aT (H:=H) (X:=X) δ Z
 valid:H.ἐ G X (q/4) next
 credit:(∑D∈Z,aa.ao F δ ε D)+
   AAcct.ἔ*(dY.card:ζ)*δ<=
   ∑D∈next,aa.ao F δ ε D
 wQ:gA (H:=H) F Z next
 bd:bz A.ai Z next
 iz:∀D∈next,D∈F ->D∈Z∨∃u∈dY,D=A.input P u
 separation:A.aP P (U\dY) next
lemma vu (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q ε:ζ} (hε:ε<=δ/1536) {P:ν (ν (κ n))}
  {F Z:ν (aa n)} {U:ν (κ n)} (hU:U⊆A.al)
  (hF:∀D∈F,D.ἆ.bR=Ϛ∧D.ἆ.width=δ∧D.aK=Ϝ)
  (hAF:∀u∈A.al,A.input P u∈F)
  (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
  (hZ:H.ἐ G X (q/4) Z)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xI:A.aP P U Z)
  {u:κ n} (hu:u∈U) {B:aa n} (hB:B∈Z)
  (ym:B.aK.isSome=Ϛ) (xr:(A.input P u).bS H X 256 δ B):
  è (iN A q ε P F Z U):=by
 obtain ⟨Z',hZ',xG,yK⟩:=H.pS G X hX A.Ἂ hε
  (λD hD=>⟨(hF D hD).1,(hF D hD).2.2⟩) hZ (hvalid u (hU hu))
  (hAF u (hU hu)) rfl hB ym
  (λD hD hs=>by simpa[input,aa.bf] using xq D hD hs) xr
 let Q:ν (aa n):={A.input P u}
 have xV:∀D∈Z',D∈Z∨D∈Q∨∃E∈Z,∃a b,
   D=E.restriction a b∧E.ἆ.Ἁ<=a∧b<=E.ἆ.Ἀ:=by
  intro D hD
  rcases yK D hD with hD| rfl| ⟨a,b,heq,ha,hb,_⟩
  ·exact Θ hD
  ·exact Γ (Θ (ŝ _))
  ·exact Γ (Γ ⟨B,hB,a,b,heq,ha,hb⟩)
 have yu:gA (H:=H) F Z Z':=ff
  (λD hD=>Θ ((ϖ.mp hD).symm▸hAF u (hU hu))) xV
 have yc:bz A.ai Z Z':=A.ib
  (λD hD=>Θ (by rw[ϖ.mp hD];rfl)) xV
 have xY:=A.je (λD hD=>(hF D hD).1)
  (M:={u}) (by
   intro D hD _
   exact ⟨u,ŝ _,ϖ.mp hD⟩) xV
 have zH:A.aP P (U\{u}) Z':=by
  apply A.eK à (λD hD=>(hF D hD).2.1) yu xI _ xV
  intro D hD _ v hv _
  rw [ϖ.mp hD]
  obtain ⟨hv,hvu⟩:=Φ.mp hv
  exact A.disjoint (hU hv) (hU hu) (by simpa only[ϖ] using hvu)
 refine ⟨⟨{u},Z',Ÿ _,?_,hZ',?_,yu,yc,xY,zH⟩⟩
 ·intro v hv
  rw [ϖ.mp hv]
  exact ⟨hu,⟨B,hB,xr⟩⟩
 ·simpa only[QC,VE,Ϥ] using xG
end ABag
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
open scoped Classical
open Matrix
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {δ η:ζ}
namespace ABag
lemma wC (A:H.ABag G X δ η) (hX:∀v,binary (X v))
    {q ε a b:ζ} (hε:ε<=δ/1536) {P:ν (ν (κ n))}
    {F Z:ν (aa n)} {U M:ν (κ n)} (hU:U⊆A.al)
    (hF:∀D∈F,D.ἆ.bR=Ϛ∧D.ἆ.width=δ∧D.aK=Ϝ)
    (hAF:∀u∈A.al,A.input P u∈F)
    (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
    (hZ:H.ἐ G X (q/4) Z)
    (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
    (xI:A.aP P U Z)
    {B:aa n} (hB:B∈Z) (hno:B.aK=Ϝ)
    (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ) (hab:a<=b)
    (hMn:M.Nonempty) (hMU:M⊆U)
    (xr:∀u∈M,(A.input P u).bS H X 256 δ B)
    (zo:∀u∈M,a-δ<af (X u) (X B.ἆ.ἇ)∧
      af (X u) (X B.ἆ.ἇ)<b+δ)
    (xL:765*δ<=(M.card:ζ)*δ) (yO:3*(b-a)<=(M.card:ζ)*δ):
    è (iN A q ε P F Z U):=by
  let Q:=M.image (A.input P)
  have Bj:Q.card=M.card:=Tm _ (A.ie P)
  obtain ⟨xU,xP⟩:=hMn
  have yj:=aa.jh H X (xr xU xP)
  obtain ⟨Z',hZ',xG,yK⟩:=H.ta G X hX A.Ἂ hε hF hZ hB
    (A.qE (hMU.trans hU) (λu hu=>hvalid u (hU (hMU hu))))
    (by intro D hD;obtain ⟨u,hu,rfl⟩:=Ε.mp hD;exact hAF u (hU (hMU hu)))
    (by intro D hD;obtain ⟨u,hu,rfl⟩:=Ε.mp hD;rfl) hno yj ha hb hab
    (by intro D hD;obtain ⟨u,hu,rfl⟩:=Ε.mp hD;exact zo u hu)
    (by intro D hD;obtain ⟨u,hu,rfl⟩:=Ε.mp hD;exact xr u hu)
    (by intro D hD E hE hs;obtain ⟨u,hu,rfl⟩:=Ε.mp hD
        simpa [input,aa.bf] using xq E hE hs)
    (by rwa[Bj]) (by rwa[Bj])
  have xV:∀D∈Z',D∈Z∨D∈Q∨∃E∈Z,∃a b,
      D=E.restriction a b∧E.ἆ.Ἁ<=a∧b<=E.ἆ.Ἀ:=by
    intro D hD
    rcases yK D hD with hD| hD| ⟨a,b,heq,ha,hb,_⟩
    ·exact Θ hD
    ·exact Γ (Θ hD)
    ·exact Γ (Γ ⟨B,hB,a,b,heq,ha,hb⟩)
  have yu:gA (H:=H) F Z Z':=ff (by
    intro D hD
    obtain ⟨u,hu,rfl⟩:=Ε.mp hD
    exact Θ (hAF u (hU (hMU hu)))) xV
  have yc:bz A.ai Z Z':=A.ib (by
    intro D hD
    obtain ⟨u,hu,rfl⟩:=Ε.mp hD
    exact Θ rfl) xV
  have xY:=A.je (λD hD=>(hF D hD).1)
    (M:=M) (by
      intro D hD _
      obtain ⟨u,hu,rfl⟩:=Ε.mp hD
      exact ⟨u,hu,rfl⟩) xV
  have zH:A.aP P (U\M) Z':=by
    apply A.eK à (λD hD=>(hF D hD).2.1) yu xI _ xV
    intro D hD _ v hv _
    obtain ⟨u,hu,rfl⟩:=Ε.mp hD
    obtain ⟨hv,hvM⟩:=Φ.mp hv
    exact A.disjoint (hU hv) (hU (hMU hu)) (λhh=>hvM (hh▸hu))
  refine ⟨⟨M,Z',⟨xU,xP⟩,λu hu=>⟨hMU hu,⟨B,hB,xr u hu⟩⟩,
    hZ',?_,yu,yc,xY,zH⟩⟩
  rwa[Bj]at xG
lemma vR (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q ε a b:ζ} {P:ν (ν (κ n))}
  {F Z:ν (aa n)} {U M:ν (κ n)} (hU:U⊆A.al)
  (hF:∀D∈F,D.ἆ.bR=Ϛ∧D.ἆ.width=δ∧D.aK=Ϝ)
  (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
  (hZ:H.ἐ G X (q/4) Z)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xI:A.aP P U Z)
  {B:aa n} (hB:B∈Z) (hno:B.aK=Ϝ)
  (ha:B.ἆ.Ἁ<=a) (hb:b<=B.ἆ.Ἀ)
  (hMn:M.Nonempty) (hMU:M⊆U)
  (xr:∀u∈M,(A.input P u).bS H X 256 δ B)
  (EQ:∀u∈U,(A.input P u).aT (H:=H) (X:=X) δ Z ->
   a-δ<af (X u) (X B.ἆ.ἇ) ->
   af (X u) (X B.ἆ.ἇ)<b+δ ->u∈M)
  (Av:255*δ<=b-a) (yr:(M.card:ζ)*δ<=3*(b-a))
  (zM:(B.aY A.ai (a+δ) (b-δ)).Valid H G X (q/4))
  (yv:(B.aV A.ai a b).Valid H G X (q/4)):
  è (iN A q ε P F Z U):=by
 obtain ⟨xU,xP⟩:=hMn
 have hint:=xr xU xP
 have hov:=hvalid xU (hU (hMU xP))
 have ht:=aa.bJ H hov.1 (hZ.1 B hB).1
  (λhs=>by simpa[input,aa.bf] using xq B hB hs) hint.1
 have yq:A.ai⊂B.ai:=aa.eM hX
  hov.1 (hZ.1 B hB).1 hov.2.2.1 A.Ἂ.le rfl
  (λhs=>by simpa[input,aa.bf] using xq B hB hs) (xI xU (hMU xP) ⟨B,hB,hint⟩ B hB) hint
 obtain ⟨Z',hZ',xG,yK⟩:=H.rt G X hX A.Ἂ
  (λD hD=>⟨(hF D hD).1,(hF D hD).2.1⟩) hZ hB hno
  (aa.jh H X hint) ht ha hb Av yr zM yv
 let C:=B.aY A.ai (a+δ) (b-δ)
 let D:=B.aV A.ai a b
 let Q:ν (aa n):={C,D}
 have xV:∀E∈Z',E∈Z∨E∈Q∨∃K∈Z,∃c d,
   E=K.restriction c d∧K.ἆ.Ἁ<=c∧d<=K.ἆ.Ἀ:=by
  intro E hE
  rcases yK E hE with hE| rfl| rfl| ⟨c,d,heq,hc,hd,_⟩
  ·exact Θ hE
  ·exact Γ (Θ (QT _ _))
  ·exact Γ (Θ (Ż (ŝ _)))
  ·exact Γ (Γ ⟨B,hB,c,d,heq,hc,hd⟩)
 have Bg:=aa.mW (hZ.1 B hB).1 hno ht
  (by linarith[A.Ἂ]:B.ἆ.Ἁ<=a+δ)
  (by linarith[A.Ἂ]:b-δ<=B.ἆ.Ἀ) ha hb
 have yu:gA (H:=H) F Z Z':=ff (by
  intro E hE
  rcases Ϙ.mp hE with rfl| hE
  ·exact Γ ⟨B,hB,Bg.1⟩
  ·rw[ϖ.mp hE]
   exact Γ ⟨B,hB,Bg.2⟩) xV
 have yc:bz A.ai Z Z':=A.ib (by
  intro E hE
  rcases Ϙ.mp hE with rfl| hE
  ·exact Θ rfl
  ·rw[ϖ.mp hE]
   exact Γ ⟨B,hB,rfl⟩) xV
 have xY:=A.je (λD hD=>(hF D hD).1)
  (P:=P) (M:=M) (by
   intro E hE hEF
   have hh:=(hF E hEF).1
   rcases Ϙ.mp hE with rfl| hE
   ·simp[C,aa.aY,ἃ.bT]at hh
   ·rw[ϖ.mp hE]at hh
    simp [D,aa.aV,ἃ.bT]at hh) xV
 have zH:A.aP P (U\M) Z':=by
  apply A.eK à (λD hD=>(hF D hD).2.1) yu xI _ xV
  intro E hE zh u hu zi
  rcases Ϙ.mp hE with rfl| hE
  ·obtain ⟨hu,huM⟩:=Φ.mp hu
   by_cases hlo:a-δ<af (X u) (X B.ἆ.ἇ)
   ·have hhi:b+δ<=af (X u) (X B.ἆ.ἇ):=
     É (λhh=>huM (EQ u hu zi hlo hh))
    exact ἃ.bs X _ _ (by linarith[A.Ἂ])
   ·exact ἃ.br X _ _ (by
     have:=đ.mp hlo
     linarith [A.Ἂ])
  ·rw[ϖ.mp hE]at zh
   exact (yq.ne zh.symm).elim
 exact ⟨⟨M,Z',⟨xU,xP⟩,λu hu=>⟨hMU hu,⟨B,hB,xr u hu⟩⟩,
  hZ',xG,yu,yc,xY,zH⟩⟩
end ABag
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {δ η:ζ}
namespace ABag
lemma va (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q ε:ζ} (hq:0<q) (xo:H.ak G q)
  (hη:3072/q<=η) (hε:ε<=δ/1536) {P:ν (ν (κ n))}
  {F Z:ν (aa n)} {U:ν (κ n)} (hU:U⊆A.al)
  (hF:∀D∈F,D.ἆ.bR=Ϛ∧D.ἆ.width=δ∧D.aK=Ϝ)
  (hAF:∀u∈A.al,A.input P u∈F)
  (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
  (hZ:H.ἐ G X (q/4) Z)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xI:A.aP P U Z)
  (zN:A.al.card<=2*(U.filter (λu=>
   (A.input P u).aT (H:=H) (X:=X) δ Z)).card):
  è (iN A q ε P F Z U):=by
 by_cases hav:∃u∈U,∃B∈Z,B.aK.isSome=Ϛ∧
   (A.input P u).bS H X 256 δ B
 ·obtain ⟨u,hu,B,hB,hav,hint⟩:=hav
  exact A.vu hX hε hU hF hAF hvalid hZ xq xI hu hB hav hint
 let I:=U.filter (λu=>(A.input P u).aT (H:=H) (X:=X) δ Z)
 have hIU:I⊆U:=by
  intro u hu
  exact (π.mp hu).1
 have hI:∀u∈I,(A.input P u).aT (H:=H) (X:=X) δ Z:=
  λu hu=>(π.mp hu).2
 obtain ⟨R,hR,hRc,zb⟩:=A.sS hq xo hη (hIU.trans hU) zN
 have hno:∀u∈I,∀D∈Z,(A.input P u).bS H X 256 δ D ->D.aK=Ϝ:=by
  intro u hu D hD hint
  cases hh:D.aK with
  | none=>rfl
  | some t=>exact (hav ⟨u,hIU hu,D,hD,by simp[hh],hint⟩).elim
 obtain ⟨B,a,b,M,u₁,u₂,hB,Fu,ha,hb,hab,hMn,Fl,xr,zO,
  yV,zF,Az,BR,Ef,Ee,Ei,Eh⟩:=A.vD hX (hIU.trans hU) hZ
   (λu hu=>(hvalid u (hU (hIU hu))).1) xq hI hno zb
 have hMI:M⊆I:=by rw[Fl];exact ϕ _ _
 have hMU:M⊆U:=hMI.trans hIU
 have zo:∀u∈M,a-δ<af (X u) (X B.ἆ.ἇ)∧
   af (X u) (X B.ἆ.ἇ)<b+δ:=by
  intro u hu
  rw [Fl]at hu
  exact (π.mp hu).2
 have Cu:(768:ζ)<=M.card∨255*δ<=b-a:=by exact_mod_cast zO
 by_cases yO:3*(b-a)<=(M.card:ζ)*δ
 ·have xL:=xD.wb A.Ἂ.le (by norm_num:(768:ζ)<=768)
   Cu yO
  exact A.wC hX hε hU hF hAF hvalid hZ xq xI hB Fu ha hb hab
   hMn hMU xr zo xL yO
 ·have yr:(M.card:ζ)*δ<=3*(b-a):=(ı.mp yO).le
  have Av:=xD.vz A.Ἂ.le (by norm_num:(768:ζ)<=768)
   Cu yr
  obtain ⟨xU,xP⟩:=hMn
  have hint:=xr xU xP
  have hov:=hvalid xU (hU (hMU xP))
  have ht:=aa.bJ H hov.1 (hZ.1 B hB).1 (λhs=>by simpa[input,aa.bf] using xq B hB hs) hint.1
  have yq:A.ai⊂B.ai:=aa.eM hX
   hov.1 (hZ.1 B hB).1 hov.2.2.1 A.Ἂ.le rfl
   (λhs=>by simpa[input,aa.bf] using xq B hB hs) (xI xU (hMU xP) ⟨B,hB,hint⟩ B hB) hint
  obtain ⟨e,he⟩:=(A.kk (hU (hIU yV))).2.2
  obtain ⟨hin,AI⟩:=aa.vm H G X (hZ.1 B hB) Fu hq.le xo ht yq
   ha hb A.Ἂ (by linarith[A.Ἂ]) hR hRc
   (A.eR u₁ (hU (hIU yV))).1 (A.eR u₂ (hU (hIU zF))).1
   Az BR Ei Eh Ef Ee he
  apply A.vR hX hU hF hvalid hZ xq xI hB Fu ha hb ⟨xU,xP⟩ hMU
   xr _ Av yr hin AI
  intro u hu hint hlo hhi
  rw [Fl]
  exact π.mpr ⟨π.mpr ⟨hu,hint⟩,hlo,hhi⟩
end ABag
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {δ η:ζ}
lemma oy (t:ν (κ n)) (Z:ν (aa n)):bz t Z Z:=by
 intro D hD
 exact Γ ⟨D,hD,rfl⟩
lemma nB {t:ν (κ n)} {Z W V:ν (aa n)}
  (h1:bz t Z W) (h2:bz t W V):bz t Z V:=by
 intro D hD
 rcases h2 D hD with hh| ⟨E,hE,hh⟩
 ·exact Θ hh
 ·rcases h1 E hE with he| ⟨B,hB,he⟩
  ·exact Θ (hh.trans he)
  ·exact Γ ⟨B,hB,hh.trans he⟩
namespace ABag
lemma vb (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q ε:ζ} (hq:0<q) (xo:H.ak G q)
  (hη:3072/q<=η) (hε:ε<=δ/1536) {P:ν (ν (κ n))}
  {F:ν (aa n)}
  (hF:∀D∈F,D.ἆ.bR=Ϛ∧D.ἆ.width=δ∧D.aK=Ϝ)
  (hAF:∀u∈A.al,A.input P u∈F)
  (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
  (U:ν (κ n)) (hU:U⊆A.al) (Z:ν (aa n))
  (hZ:H.ἐ G X (q/4) Z)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (xI:A.aP P U Z):
  ∃(V:ν (κ n)) (Z':ν (aa n)),V⊆U∧
   H.ἐ G X (q/4) Z'∧
   2*(V.filter (λu=>(A.input P u).aT (H:=H) (X:=X) δ Z')).card<
    A.al.card∧
   (∑D∈Z,aa.ao F δ ε D)+
    AAcct.ἔ*((U.card:ζ)-(V.card:ζ))*δ<=
     ∑D∈Z',aa.ao F δ ε D∧
   (∀B:aa n,B.aT (H:=H) (X:=X) δ Z' ->
    B.aT (H:=H) (X:=X) δ Z)∧
   bz A.ai Z Z'∧
   (∀D∈Z',D∈F ->D∈Z∨∃u∈U\V,D=A.input P u)∧
   A.aP P V Z':=by
 induction U using TI generalizing Z with
 | H U ih=>
  by_cases Bt:2*(U.filter (λu=>
    (A.input P u).aT (H:=H) (X:=X) δ Z)).card<A.al.card
  ·refine ⟨U,Z,Ý _,hZ,Bt,?_,λ_ h=>h,oy _ _,
    λ_ h _=>Θ h,xI⟩
   simp
  ·obtain ⟨W⟩:=A.va hX hq xo hη hε hU hF hAF hvalid hZ xq xI
    (đ.mp Bt)
   have hMU:W.dY⊆U:=λu hu=>(W.rm u hu).1
   have hss:U\W.dY⊂U:=by
    apply Ü.mpr
    refine ⟨à,?_⟩
    intro hh
    obtain ⟨u,hu⟩:=W.nonempty
    have hm:u∈U\W.dY:=hh.symm▸hMU hu
    exact (Φ.mp hm).2 hu
   obtain ⟨V,Z',hVU,hZ',En,CA,Dl,Cf,Dn,zH⟩:=ih (U\W.dY) hss
    (à.trans hU) W.next W.valid (nC xq W.bd) W.separation
   have Aq:((U\W.dY).card:ζ)+(W.dY.card:ζ)=(U.card:ζ):=by
    exact_mod_cast OJ hMU
   refine ⟨V,Z',hVU.trans à,hZ',En,?_,?_,
    nB W.bd Cf,?_,zH⟩
   ·calc
     (∑D∈Z,aa.ao F δ ε D)+
       AAcct.ἔ*((U.card:ζ)-(V.card:ζ))*δ=
      ((∑D∈Z,aa.ao F δ ε D)+
       AAcct.ἔ*(W.dY.card:ζ)*δ)+
       AAcct.ἔ*(((U\W.dY).card:ζ)-(V.card:ζ))*δ:=by
        rw[<-Aq]
        ring
     _<=(∑D∈W.next,aa.ao F δ ε D)+
       AAcct.ἔ*(((U\W.dY).card:ζ)-(V.card:ζ))*δ:=
      Ĭ W.credit (Ϣ _)
     _<=_:=CA
   ·intro B hB
    exact jj A.Ἂ.le (λD hD=>(hF D hD).2.1)
     W.wQ (Dl B hB)
   ·intro D hD hDF
    rcases Dn D hD hDF with hD| ⟨u,hu,heq⟩
    ·rcases W.iz D hD hDF with hD| ⟨u,hu,heq⟩
     ·exact Θ hD
     ·exact Γ ⟨u,Φ.mpr ⟨hMU hu,
       λhv=>(Φ.mp (hVU hv)).2 hu⟩,heq⟩
    ·exact Γ ⟨u,Φ.mpr ⟨à (Φ.mp hu).1,
      (Φ.mp hu).2⟩,heq⟩
end ABag
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
namespace aa
def bq (r:ζ) (B:aa n):ζ:=
 AAcct.base B.aK.isSome B.ἆ.width r
def aD (F:ν (aa n)) (δ:ζ) (B:aa n):aa n:=
 if B∈F then B else B.restriction (B.ἆ.Ἁ+257*δ) (B.ἆ.Ἀ-257*δ)
def cO (F:ν (aa n)) (δ ε:ζ) (B:aa n):ζ:=
 if B∈F then AAcct.iz δ ε else
  AAcct.base B.aK.isSome (B.ἆ.width-514*δ) ε
lemma pJ {δ ε:ζ} (hδ:0<=δ) (hε:ε<=δ/1536)
  {B:aa n} (yj:B.ἆ.width=δ) (hno:B.aK=Ϝ):
  B.bq ε=AAcct.iz δ ε:=by
 simp only[bq,yj,hno,Sp,AAcct.base,
  ĸ,↓ŋ,AAcct.iz,WJ]
 exact ú (by linarith)
lemma fE {δ:ζ} (hδ:0<=δ) (F:ν (aa n)) (B:aa n):
  (B.aD F δ).ka H X B:=by
 by_cases hB:B∈F
 ·simp only[aD,ϭ hB]
  exact ⟨Set.Subset.refl _,Ý _⟩
 ·simp only[aD,Ϭ hB]
  exact B.dv H X (by linarith) (by linarith)
lemma qd {δ q:ζ} (hδ:0<=δ) {F:ν (aa n)} {B:aa n}
  (hB:B.Valid H G X q) (hw:0<(B.aD F δ).ἆ.width):
  (B.aD F δ).Valid H G X q:=by
 by_cases hf:B∈F
 ·simpa only[aD,ϭ hf] using hB
 ·simp only[aD,Ϭ hf]at hw⊢
  exact aa.fH H G X hB (by linarith) (by linarith)
   (by simpa only[restriction,ἃ.bT,ἃ.width,ÿ] using hw)
lemma vS {δ ε:ζ} (hδ:0<=δ) (hε:ε<=δ/1536)
  {F:ν (aa n)} (hF:∀B∈F,B.ἆ.width=δ∧B.aK=Ϝ)
  (B:aa n):(B.aD F δ).bq ε=B.cO F δ ε:=by
 by_cases hf:B∈F
 ·simp only[aD,cO,ϭ hf]
  exact pJ hδ hε (hF B hf).1 (hF B hf).2
 ·simp only[aD,cO,Ϭ hf,bq,restriction,ἃ.bT,
   ἃ.width]
  congr 1
  ring
lemma ng {δ ε:ζ} (hδ:0<=δ) (hε:0<=ε) (xJ:ε<=δ/1536)
  {F:ν (aa n)} (hF:∀B∈F,B.ἆ.width=δ∧B.aK=Ϝ)
  (B:aa n):
  0<=B.ao F δ ε-B.cO F δ ε∧
   B.ao F δ ε-B.cO F δ ε<=
    256*(B.bq ε-B.ao F δ ε):=by
 by_cases hf:B∈F
 ·rw[ao,cO,ϭ hf,ϭ hf,
   pJ hδ xJ (hF B hf).1 (hF B hf).2]
  simp
 ·simp only[ao,cO,Ϭ hf,bq]
  exact AAcct.ng _ hδ hε xJ
lemma tz {δ ε:ζ} (hδ:0<δ) (hε:0<=ε)
  {F:ν (aa n)} (hF:∀B∈F,B.ἆ.width=δ)
  (B:aa n) (hw:¬0<(B.aD F δ).ἆ.width):
  B.cO F δ ε=0:=by
 by_cases hf:B∈F
 ·rw[aD,ϭ hf,hF B hf]at hw
  exact (hw hδ).elim
 ·rw[cO,Ϭ hf]
  apply AAcct.ra _ _ hε
  rw [aD,Ϭ hf]at hw
  dsimp [restriction,ἃ.bT,ἃ.width]at hw⊢
  linarith [đ.mp hw]
lemma kw {δ:ζ} (_hδ:0<=δ) {F:ν (aa n)}
  (hF:∀A∈F,∀B∈F,A≠B ->ϊ (A.ἆ.support X) (B.ἆ.support X))
  {A B:aa n} (hA:A∈F) (hne:A≠B)
  (AT:A.ἆ=ἃ.ball A.ἆ.ἇ δ)
  (CI:¬A.bS H X 256 δ B):
  A.Compatible H X (B.aD F δ):=by
 by_cases hf:B∈F
 ·simp only[aD,ϭ hf]
  exact Θ (hF A hA B hf hne)
 ·simp only[aD,Ϭ hf]
  by_cases xE:ϊ (A.conflict H) (B.conflict H)
  ·exact Γ xE
  ·have AJ:(A.conflict H∩B.conflict H).Nonempty:=by
    apply Ĵ.mpr
    exact λhh=>xE (Om.mpr hh)
   left
   rw [AT]
   by_cases hlo:B.ἆ.Ἁ+256*δ<af (X A.ἆ.ἇ) (X B.ἆ.ἇ)
   ·have hhi:B.ἆ.Ἀ-256*δ<=af (X A.ἆ.ἇ) (X B.ἆ.ἇ):=
     É (λhh=>CI ⟨AJ,hlo,hh⟩)
    exact ἃ.bs X _ _ (by linarith)
   ·exact ἃ.br X _ _ (by linarith[đ.mp hlo])
end aa
def iA (F Z:ν (aa n)) (δ:ζ):ν (aa n):=
 (Z.filter (λB=>0<(B.aD F δ).ἆ.width)).image (aa.aD F δ)
lemma pk {q δ:ζ} (hδ:0<=δ) {F Z:ν (aa n)}
  (hZ:H.ἐ G X q Z):H.ἐ G X q (iA F Z δ):=by
 constructor
 ·intro D hD
  obtain ⟨B,hB,rfl⟩:=Ε.mp hD
  exact aa.qd hδ (hZ.1 B (π.mp hB).1) (π.mp hB).2
 ·intro D hD E hE hne xW
  obtain ⟨B,hB,rfl⟩:=Ε.mp hD
  obtain ⟨C,hC,rfl⟩:=Ε.mp hE
  have hh:=aa.fU H X
   (H.eB G X hZ (π.mp hB).1 (π.mp hC).1
    (λhh=>hne (Ν (aa.aD F δ) hh)))
   (aa.fE hδ F B) (aa.fE hδ F C)
  exact hh.resolve_left xW
lemma rx (hX:∀v,binary (X v)) {q δ ε:ζ}
  (hδ:0<δ) (hε:0<=ε) (xJ:ε<=δ/1536) {F Z:ν (aa n)}
  (hF:∀B∈F,B.ἆ.width=δ∧B.aK=Ϝ)
  (hZ:H.ἐ G X q Z):
  ∑D∈iA F Z δ,D.bq ε=∑B∈Z,B.cO F δ ε:=by
 have hinj:∀B∈Z.filter (λB=>0<(B.aD F δ).ἆ.width),
   ∀C∈Z.filter (λB=>0<(B.aD F δ).ἆ.width),
   B.aD F δ=C.aD F δ ->B=C:=by
  intro B hB C hC heq
  by_contra hh
  have hv:=aa.qd hδ.le (hZ.1 B (π.mp hB).1) (π.mp hB).2
  have hc:=aa.fU H X
   (H.eB G X hZ (π.mp hB).1 (π.mp hC).1 hh)
   (aa.fE hδ.le F B) (aa.fE hδ.le F C)
  rw[<-heq]at hc
  exact (B.aD F δ).cY H X hX hv.1 hv.2.2.1 hc
 rw[iA,ŉ hinj,Ã]
 apply Ρ rfl
 intro B hB
 by_cases hw:0<(B.aD F δ).ἆ.width
 ·rw[ϭ hw,aa.vS hδ.le xJ hF]
 ·rw[Ϭ hw,aa.tz hδ hε (λD hD=>(hF D hD).1) B hw]
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
universe uι BP
open scoped Classical
open Matrix
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
lemma qX (hX:∀v,binary (X v)) {q δ ε:ζ}
  (hδ:0<δ) (hε:0<=ε) (xJ:ε<=δ/1536)
  {F Z K:ν (aa n)}
  (hF:∀B∈F,B.ἆ.bR=Ϛ∧B.ἆ.width=δ∧B.aK=Ϝ)
  (Bk:∀B∈F,B.ἆ=ἃ.ball B.ἆ.ἇ δ)
  (Hs:∀A∈F,∀B∈F,A≠B ->ϊ (A.ἆ.support X) (B.ἆ.support X))
  (DF:H.ἐ G X q F)
  (hZ:H.ἐ G X q Z) (hKF:K⊆F) (hKZ:ϊ K Z)
  (CI:∀A∈K,¬A.aT (H:=H) (X:=X) δ Z):
  ∃Z':ν (aa n),H.ἐ G X q Z'∧
   (∑B∈Z,B.ao F δ ε)+AAcct.ἔ*(K.card:ζ)*δ<=
    ∑B∈Z',B.bq ε∧
   (∀D∈Z',D∈K∨∃B∈Z,D.ai=B.ai):=by
 let p:=∑B∈Z,B.ao F δ ε
 let q':=∑B∈Z,B.bq ε
 have hw:∀B∈F,B.ἆ.width=δ∧B.aK=Ϝ:=
  λB hB=>(hF B hB).2
 by_cases hex:AAcct.ἔ*(K.card:ζ)*δ<=q'-p
 ·exact ⟨Z,hZ,by dsimp[p,q']at*;linarith,λD hD=>Γ ⟨D,hD,rfl⟩⟩
 let W:=iA F Z δ
 have hW:H.ἐ G X q W:=pk hδ.le hZ
 have hK:=H.jf G X DF hKF
 have hKW:∀A∈K,∀B∈W,A.Compatible H X B:=by
  intro A hA D hD
  obtain ⟨B,hB,rfl⟩:=Ε.mp hD
  have hBZ:B∈Z:=(π.mp hB).1
  exact aa.kw hδ.le Hs (hKF hA)
   (λheq=>Ϗ.mp hKZ hA (heq.symm▸hBZ))
   (Bk A (hKF hA)) (λhh=>CI A hA ⟨B,hBZ,hh⟩)
 have xE:ϊ K W:=H.cE G X hX hK hKW
 have hsum:∑B∈W,B.bq ε=∑B∈Z,B.cO F δ ε:=
  rx hX hδ hε xJ hw hZ
 have GD:∑B∈K,B.bq ε=(K.card:ζ)*AAcct.iz δ ε:=by
  calc
   ∑B∈K,B.bq ε=∑B∈K,AAcct.iz δ ε:=
    Ρ rfl (λB hB=>aa.pJ hδ.le xJ (hw B (hKF hB)).1 (hw B (hKF hB)).2)
   _=_:=by simp
 have Ae:p-(∑B∈W,B.bq ε)<=256*(q'-p):=by
  rw[hsum]
  dsimp [p,q']
  rw [<-ï,<-ï,ϙ]
  exact Ο (λB hB=>(aa.ng hδ.le hε xJ hw B).2)
 have IB:p-(∑B∈W,B.bq ε)<=(K.card:ζ)*δ/2:=by
  have hh:=ı.mp hex
  dsimp [AAcct.ἔ]at hh
  linarith
 have Io:=AAcct.ud hδ.le xJ
  (Ψ K.card:(0:ζ)<=_) IB
 refine ⟨K∪W,H.dQ G X hK hW hKW,?_,?_⟩
 ·rw[Ŋ xE,GD]
  dsimp [p]at Io
  linarith
 ·intro D hD
  rcases ώ.mp hD with hD| hD
  ·exact Θ hD
  ·obtain ⟨B,hB,rfl⟩:=Ε.mp hD
   refine Γ ⟨B,(π.mp hB).1,?_⟩
   dsimp [aa.aD]
   split_ifs<;>rfl
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {δ η:ζ}
namespace ABag
lemma mO (A:H.ABag G X δ η) (hX:∀v,binary (X v))
  {q ε:ζ} (hq:0<q) (xo:H.ak G q)
  (hη:3072/q<=η) (hε:ε<=δ/1536) {P:ν (ν (κ n))}
  {F Z:ν (aa n)}
  (hF:∀D∈F,D.ἆ.bR=Ϛ∧D.ἆ.width=δ∧D.aK=Ϝ)
  (hAF:∀u∈A.al,A.input P u∈F)
  (hvalid:∀u∈A.al,(A.input P u).Valid H G X (q/4))
  (hZ:H.ἐ G X (q/4) Z)
  (xq:∀D∈Z,D.ai⊂A.ai ->D.ai∈P)
  (yc:∀D∈Z,D.ai≠A.ai):
  ∃(Z' K:ν (aa n)),H.ἐ G X (q/4) Z'∧
   K⊆A.al.image (A.input P)∧ϊ K Z'∧
   (∀B∈K,¬B.aT (H:=H) (X:=X) δ Z')∧
   (∑D∈Z,D.ao F δ ε)+
    (AAcct.ἔ/2)*(A.al.card:ζ)*δ<=
     (∑D∈Z',D.ao F δ ε)+AAcct.ἔ*(K.card:ζ)*δ∧
   (∀B:aa n,B.aT (H:=H) (X:=X) δ Z' ->
    B.aT (H:=H) (X:=X) δ Z)∧
   bz A.ai Z Z'∧
   (∀D∈Z',D∈F ->D∈Z∨∃u∈A.al,D=A.input P u):=by
 obtain ⟨V,Z',hVA,hZ',Bt,xG,xr,zB,xY,_⟩:=
  A.vb hX hq xo hη hε hF hAF hvalid A.al (Ý _) Z hZ xq
   (λu hu hint B hB hh=>(yc B hB hh).elim)
 let I:=V.filter (λu=>(A.input P u).aT (H:=H) (X:=X) δ Z')
 let B:=V.filter (λu=>¬(A.input P u).aT (H:=H) (X:=X) δ Z')
 let K:=B.image (A.input P)
 have hKV:∀D∈K,∃u∈V,D=A.input P u∧
   ¬D.aT (H:=H) (X:=X) δ Z':=by
  intro D hD
  obtain ⟨u,hu,rfl⟩:=Ε.mp hD
  exact ⟨u,(π.mp hu).1,rfl,(π.mp hu).2⟩
 have Fm:K.card=B.card:=Tm _ (A.ie P)
 have Aq:(I.card:ζ)+(K.card:ζ)=(V.card:ζ):=by
  rw[Fm]
  exact_mod_cast Os (s:=V)
   (p:=λu=>(A.input P u).aT (H:=H) (X:=X) δ Z')
 have hI:2*(I.card:ζ)<A.al.card:=by exact_mod_cast Bt
 have xL:(A.al.card:ζ)/2<=(A.al.card:ζ)-(V.card:ζ)+(K.card:ζ):=by
  linarith
 have yw:=Υ
  (Β xL (by norm_num[AAcct.ἔ]:
   (0:ζ)<=AAcct.ἔ)) A.Ἂ.le
 refine ⟨Z',K,hZ',?_,?_,λD hD=>(hKV D hD).choose_spec.2.2,?_,xr,zB,?_⟩
 ·intro D hD
  obtain ⟨u,hu,rfl,_⟩:=hKV D hD
  exact Ε.mpr ⟨u,hVA hu,rfl⟩
 ·rw[Ϗ]
  intro D hD hDZ
  obtain ⟨u,hu,rfl,_⟩:=hKV D hD
  rcases xY _ hDZ (hAF u (hVA hu))with hh| ⟨v,hv,heq⟩
  ·exact yc _ hh rfl
  ·have he:u=v:=A.ie P heq
   exact (Φ.mp hv).2 (he▸hu)
 ·dsimp[AAcct.ἔ]at yw xG⊢
  nlinarith
 ·intro D hD hDF
  rcases xY D hD hDF with hh| ⟨u,hu,heq⟩
  ·exact Θ hh
  ·exact Γ ⟨u,(Φ.mp hu).1,heq⟩
end ABag
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {δ η:ζ}
lemma vV {ι:Type uι} [ο ι]
  (A:ι ->H.ABag G X δ η) (P:ι ->ν (ν (κ n)))
  (hX:∀v,binary (X v)) {q ε:ζ} (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η) (hε:ε<=δ/1536)
  {F:ν (aa n)}
  (hF:∀D∈F,D.ἆ.bR=Ϛ∧D.ἆ.width=δ∧D.aK=Ϝ)
  (J:ν ι) (hAi:ý (λi=>(A i).ai) J)
  (hAF:∀i∈J,∀u∈(A i).al,(A i).input (P i) u∈F)
  (hvalid:∀i∈J,∀u∈(A i).al,((A i).input (P i) u).Valid H G X (q/4))
  (Z:ν (aa n)) (hZ:H.ἐ G X (q/4) Z)
  (xq:∀i∈J,∀D∈Z,D.ai⊂(A i).ai ->D.ai∈P i)
  (yc:∀i∈J,∀D∈Z,D.ai≠(A i).ai):
  ∃(Z' K:ν (aa n)),H.ἐ G X (q/4) Z'∧K⊆F∧
   (∀D∈K,∃i∈J,D.ai=(A i).ai)∧ϊ K Z'∧
   (∀B∈K,¬B.aT (H:=H) (X:=X) δ Z')∧
   (∑D∈Z,D.ao F δ ε)+
    (AAcct.ἔ/2)*(∑i∈J,((A i).al.card:ζ))*δ<=
     (∑D∈Z',D.ao F δ ε)+AAcct.ἔ*(K.card:ζ)*δ∧
   (∀B:aa n,B.aT (H:=H) (X:=X) δ Z' ->
    B.aT (H:=H) (X:=X) δ Z)∧
   (∀D∈Z',(∃i∈J,D.ai=(A i).ai)∨∃B∈Z,D.ai=B.ai)∧
   (∀D∈Z',D∈F ->D∈Z∨∃i∈J,∃u∈(A i).al,D=(A i).input (P i) u):=by
 induction J using TI generalizing Z with
 | H J ih=>
  by_cases hn:J.Nonempty
  ·obtain ⟨j,hj,xN⟩:=J.exists_max_image (λi=>(A i).ai.card) hn
   obtain ⟨Bm,AZ,AW,hKA,Fo,Dw,Bi,Dk,zg,BJ⟩:=
    (A j).mO hX hq xo hη hε hF (hAF j hj) (hvalid j hj)
     hZ (xq j hj) (yc j hj)
   have hKi:∀D∈AZ,∃u∈(A j).al,D=(A j).input (P j) u:=by
    intro D hD
    obtain ⟨u,hu,heq⟩:=Ε.mp (hKA hD)
    exact ⟨u,hu,heq.symm⟩
   have CP:∀D∈AZ,D.ai=(A j).ai:=by
    intro D hD
    obtain ⟨u,hu,rfl⟩:=hKi D hD
    rfl
   have Hr:AZ⊆F:=by
    intro D hD
    obtain ⟨u,hu,rfl⟩:=hKi D hD
    exact hAF j hj u hu
   have IZ:ý (λi=>(A i).ai) (J.erase j):=hAi.mono (ā _ _)
   have BG:∀i∈J.erase j,∀D∈Bm,D.ai⊂(A i).ai ->D.ai∈P i:=by
    intro i hi D hD hs
    rcases zg D hD with hh| ⟨B,hB,hh⟩
    ·rw[hh]at hs
     have xu:=TH hs
     have xN:=xN i (Ϯ hi)
     omega
    ·rw[hh]at hs⊢
     exact xq i (Ϯ hi) B hB hs
   have BF:∀i∈J.erase j,∀D∈Bm,D.ai≠(A i).ai:=by
    intro i hi D hD heq
    rcases zg D hD with hh| ⟨B,hB,hh⟩
    ·exact (Ð.mp hi).1 (hAi (Ϯ hi) hj (heq.symm.trans hh))
    ·exact yc i (Ϯ hi) B hB (hh.symm.trans heq)
   obtain ⟨BM,DG,AV,Fp,AY,Fn,Dv,zP,By,Al,Aa⟩:=
    ih (J.erase j) (Po hj) IZ
     (λi hi=>hAF i (Ϯ hi))
     (λi hi=>hvalid i (Ϯ hi)) Bm AW BG BF
   have xE:ϊ AZ DG:=by
    rw[Ϗ]
    intro D hD Hv
    obtain ⟨i,hi,heq⟩:=AY D Hv
    exact (Ð.mp hi).1 (hAi (Ϯ hi) hj (heq.symm.trans (CP D hD)))
   have hKZ:ϊ AZ BM:=by
    rw[Ϗ]
    intro D hD hDZ
    rcases Aa D hDZ (Hr hD)with Hw| ⟨i,hi,u,hu,heq⟩
    ·exact Ϗ.mp Fo hD Hw
    ·have hoi:D.ai=(A i).ai:=Ν aa.ai heq
     exact (Ð.mp hi).1 (hAi (Ϯ hi) hj (hoi.symm.trans (CP D hD)))
   refine ⟨BM,AZ∪DG,AV,RT Hr Fp,?_,RM.mpr ⟨hKZ,Fn⟩,
    ?_,?_,λB hh=>Dk B (By B hh),?_,?_⟩
   ·intro D hD
    rcases ώ.mp hD with hD| hD
    ·exact ⟨j,hj,CP D hD⟩
    ·obtain ⟨i,hi,hh⟩:=AY D hD
     exact ⟨i,Ϯ hi,hh⟩
   ·intro D hD hint
    rcases ώ.mp hD with hD| hD
    ·exact Dw D hD (By D hint)
    ·exact Dv D hD hint
   ·have hsum:=ř J (λi=>((A i).al.card:ζ)) hj
    have xu:((AZ∪DG).card:ζ)=(AZ.card:ζ)+(DG.card:ζ):=by
     exact_mod_cast ŗ xE
    rw[xu,<-hsum]
    dsimp [AAcct.ἔ]at Bi zP⊢
    nlinarith
   ·intro D hD
    rcases Al D hD with ⟨i,hi,hh⟩| ⟨B,hB,hh⟩
    ·exact Θ ⟨i,Ϯ hi,hh⟩
    ·rcases zg B hB with heq| ⟨C,hC,heq⟩
     ·exact Θ ⟨j,hj,hh.trans heq⟩
     ·exact Γ ⟨C,hC,hh.trans heq⟩
   ·intro D hD hDF
    rcases Aa D hD hDF with hD| ⟨i,hi,u,hu,heq⟩
    ·rcases BJ D hD hDF with hD| ⟨u,hu,heq⟩
     ·exact Θ hD
     ·exact Γ ⟨j,hj,u,hu,heq⟩
    ·exact Γ ⟨i,Ϯ hi,u,hu,heq⟩
  ·have he:J=∅:=MU.mp hn
   subst J
   refine ⟨Z,∅,hZ,ł _,?_,UK _,?_,?_,λ_ hh=>hh,?_,?_⟩
   ·simp
   ·simp
   ·simp
   ·intro D hD
    exact Γ ⟨D,hD,rfl⟩
   ·intro D hD _
    exact Θ hD
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {δ η:ζ}
lemma uk {ι:Type BP} [ο ι]
  (A:ι ->H.ABag G X δ η) (P:ι ->ν (ν (κ n)))
  (hX:∀v,binary (X v)) {q ε:ζ} (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η)
  (hδ:0<δ) (hε:0<=ε) (xJ:ε<=δ/1536)
  (J:ν ι) (hAi:ý (λi=>(A i).ai) J)
  (hvalid:∀i∈J,∀u∈(A i).al,((A i).input (P i) u).Valid H G X (q/4))
  (xW:∀i∈J,∀u∈(A i).al,∀j∈J,∀v∈(A j).al,
   ((A i).input (P i) u)≠((A j).input (P j) v) ->
   ϊ ((ἃ.ball u δ).support X) ((ἃ.ball v δ).support X))
  (Z:ν (aa n)) (hZ:H.ἐ G X (q/4) Z)
  (xq:∀i∈J,∀D∈Z,D.ai⊂(A i).ai ->D.ai∈P i)
  (yc:∀i∈J,∀D∈Z,D.ai≠(A i).ai):
  ∃Z':ν (aa n),H.ἐ G X (q/4) Z'∧
   (∑D∈Z,D.bq δ)+(AAcct.ἔ/2)*
    (∑i∈J,((A i).al.card:ζ))*δ<=∑D∈Z',D.bq ε∧
   (∀D∈Z',(∃i∈J,D.ai=(A i).ai)∨∃B∈Z,D.ai=B.ai):=by
 let F:=J.biUnion (λi=>((A i).al.image ((A i).input (P i))))
 have zR:∀D:aa n,D∈F↔∃i∈J,∃u∈(A i).al,D=(A i).input (P i) u:=by
  intro D
  simp only[F,ϓ,Ε]
  constructor
  ·rintro ⟨i,hi,u,hu,heq⟩
   exact ⟨i,hi,u,hu,heq.symm⟩
  ·rintro ⟨i,hi,u,hu,heq⟩
   exact ⟨i,hi,u,hu,heq.symm⟩
 have hF:∀D∈F,D.ἆ.bR=Ϛ∧D.ἆ.width=δ∧D.aK=Ϝ:=by
  intro D hD
  obtain ⟨i,hi,u,hu,rfl⟩:=(zR D).mp hD
  simp [ABag.input,ἃ.ball,ἃ.width]
 have Bk:∀B∈F,B.ἆ=ἃ.ball B.ἆ.ἇ δ:=by
  intro D hD
  obtain ⟨i,hi,u,hu,rfl⟩:=(zR D).mp hD
  rfl
 have hFg:∀B∈F,∀D∈F,B≠D ->ϊ (B.ἆ.support X) (D.ἆ.support X):=by
  intro B hB D hD hne
  obtain ⟨i,hi,u,hu,rfl⟩:=(zR B).mp hB
  obtain ⟨j,hj,v,hv,rfl⟩:=(zR D).mp hD
  exact xW i hi u hu j hj v hv hne
 have hFv:H.ἐ G X (q/4) F:=by
  refine ⟨?_,?_⟩
  ·intro D hD
   obtain ⟨i,hi,u,hu,rfl⟩:=(zR D).mp hD
   exact hvalid i hi u hu
  ·intro B hB D hD hne hh
   exact (hh (hFg B hB D hD hne)).elim
 have hAF:∀i∈J,∀u∈(A i).al,(A i).input (P i) u∈F:=
  λi hi u hu=>(zR _).mpr ⟨i,hi,u,hu,rfl⟩
 obtain ⟨Bm,K,AW,hKF,hKo,hKZ,CI,xG,hint,zh,xY⟩:=
  vV A P hX hq xo hη xJ hF J hAi hAF hvalid Z hZ xq yc
 obtain ⟨BM,AV,zP,Al⟩:=
  qX hX hδ hε xJ hF Bk hFg hFv AW hKF hKZ CI
 have hsum:∑D∈Z,D.ao F δ ε=∑D∈Z,D.bq δ:=by
  apply Ρ rfl
  intro D hD
  have hn:D∉F:=by
   intro hf
   obtain ⟨i,hi,u,hu,heq⟩:=(zR D).mp hf
   exact yc i hi D hD (Ν aa.ai heq)
  simp only[aa.ao,Ϭ hn,aa.bq]
 refine ⟨BM,AV,?_,?_⟩
 ·rw[hsum]at xG
  linarith
 ·intro D hD
  rcases Al D hD with hDK| ⟨B,hB,heq⟩
  ·exact Θ (hKo D hDK)
  ·rcases zh B hB with ⟨i,hi,hoi⟩| ⟨C,hC,hoi⟩
   ·exact Θ ⟨i,hi,heq.trans hoi⟩
   ·exact Γ ⟨C,hC,heq.trans hoi⟩
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
open scoped Classical
open Matrix
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {η:ζ}
structure ἑ (H:ἄ n) (G:ἅ n m)
  (X:κ n ->κ h ->ζ) (η:ζ)where
 Ἅ:ζ
 positive:0<Ἅ
 count:ℕ
 bag:κ count ->H.ABag G X Ἅ η
 cU:Ĺ (λi=>(bag i).ai)
 separated:∀i,∀u∈(bag i).al,∀j,∀v∈(bag j).al,
  (i≠j∨u≠v) ->ϊ ((ἃ.ball u Ἅ).support X)
   ((ἃ.ball v Ἅ).support X)
namespace ἑ
variable (F:ἑ H G X η)
def bd:ν (ν (κ n)):=ξ.image (λi=>(F.bag i).ai)
def Ἇ:ζ:=(∑i,((F.bag i).al.card:ζ))*F.Ἅ
def ax (E:ν (ν (κ n))) (i:κ F.count):ν (ν (κ n)):=
 E.filter (λS=>S⊂(F.bag i).ai)
def gF (E:ν (ν (κ n))):Prop:=
 ∀i,∀u∈(F.bag i).al,((F.bag i).input (F.ax E i) u).dU G X
lemma cA (i:κ F.count):(F.bag i).ai∈F.bd:=Ε.mpr ⟨i,Α _,rfl⟩
lemma qs:F.bd⊆H.nodes:=by
 intro S hS
 obtain ⟨i,hi,rfl⟩:=Ε.mp hS
 exact (F.bag i).cA
lemma nM {q:ζ} (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η)
  {E:ν (ν (κ n))} (hE:E⊆H.nodes) (AH:F.gF E)
  (i:κ F.count) {u:κ n} (hu:u∈(F.bag i).al):
  ((F.bag i).input (F.ax E i) u).Valid H G X (q/4):=by
 have hbound:=H.gh G xo (F.bag i).cA (F.bag i).jP
 have xR:=(F.bag i).assignment
 have hc:(3072:ζ)<=((F.bag i).al.card:ζ):=by
  have ha:=Υ hη (Ψ (H.ab G (F.bag i).ai).card)
  have hb:=Β hbound (show 0<=(3072:ζ)/q by positivity)
  have heq:(3072:ζ)/q*q=3072:=by field_simp
  rw [heq]at hb
  linarith
 apply (F.bag i).nM hX hq.le xo
  (by exact_mod_cast (show (1:ζ)<((F.bag i).al.card:ζ) by linarith))
  (λS hS=>⟨hE (π.mp hS).1,(π.mp hS).2⟩) hu (AH i u hu)
lemma phase {q ε:ζ} (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η)
  (hε:0<=ε) (xJ:ε<=F.Ἅ/1536)
  {E:ν (ν (κ n))} (hE:E⊆H.nodes) (AH:F.gF E)
  (xE:ϊ E F.bd)
  (Z:ν (aa n)) (hZ:H.ἐ G X (q/4) Z)
  (zh:∀D∈Z,D.ai∈E):
  ∃Z':ν (aa n),H.ἐ G X (q/4) Z'∧
   (∑D∈Z,D.bq F.Ἅ)+(AAcct.ἔ/2)*F.Ἇ<=
    ∑D∈Z',D.bq ε∧(∀D∈Z',D.ai∈E∪F.bd):=by
 obtain ⟨Z',hZ',hc,ho⟩:=uk F.bag (F.ax E) hX hq xo hη
  F.positive hε xJ ξ F.cU.injOn
  (λi _ u hu=>F.nM hX hq xo hη hE AH i hu)
  (by
   intro i hi u hu j hj v hv hne
   apply F.separated i u hu j v hv
   by_cases hh:i=j
   ·right
    intro he
    subst j;subst v
    exact hne rfl
   ·exact Θ hh)
  Z hZ
  (λi _ D hD hs=>π.mpr ⟨zh D hD,hs⟩)
  (λi _ D hD heq=>Ϗ.mp xE (zh D hD) (heq▸F.cA i))
 refine ⟨Z',hZ',?_,?_⟩
 ·simpa only[Ἇ,ϡ] using hc
 ·intro D hD
  rcases ho D hD with ⟨i,hi,heq⟩| ⟨B,hB,heq⟩
  ·exact Ľ _ (heq▸F.cA i)
  ·exact ĕ _ (heq▸zh B hB)
end ἑ
namespace xH
abbrev Family:=ἑ H G X η
def bO:ύ (Family (H:=H) (G:=G) (X:=X) (η:=η)) ->ζ
 | []=>0
 | F::_=>F.Ἅ
def Ἇ:ύ (Family (H:=H) (G:=G) (X:=X) (η:=η)) ->ζ
 | []=>0
 | F::L=>F.Ἇ+Ἇ L
def Geometric:ύ (Family (H:=H) (G:=G) (X:=X) (η:=η)) ->Prop
 | []=>XI
 | F::L=>bO L<=F.Ἅ/1536∧Geometric L
def wI (E:ν (ν (κ n))):ύ (Family (H:=H) (G:=G) (X:=X) (η:=η)) ->Prop
 | []=>XI
 | F::L=>ϊ E F.bd∧F.gF E∧wI (E∪F.bd) L
lemma oW (L:ύ (Family (H:=H) (G:=G) (X:=X) (η:=η))):
  0<=bO L:=by
 cases L with
 | nil=>exact Ϣ _
 | cons F L=>exact F.positive.le
lemma wR {q:ζ} (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η)
  (L:ύ (Family (H:=H) (G:=G) (X:=X) (η:=η)))
  (xW:Geometric L) (E:ν (ν (κ n))) (hE:E⊆H.nodes)
  (zI:wI E L) (Z:ν (aa n)) (hZ:H.ἐ G X (q/4) Z)
  (zh:∀D∈Z,D.ai∈E) {credit:ζ}
  (xG:credit<=∑D∈Z,D.bq (bO L)):
  ∃Z':ν (aa n),H.ἐ G X (q/4) Z'∧
   credit+(AAcct.ἔ/2)*Ἇ L<=∑D∈Z',D.ἆ.width:=by
 induction L generalizing E Z credit with
 | nil=>
  refine ⟨Z,hZ,?_⟩
  simp only[Ἇ,Í,ϧ]at*
  apply xG.trans
  exact Ο (λD hD=>AAcct.vs D.aK.isSome
   (by have hh:=(hZ.1 D hD).2.2.1.2.1;dsimp[ἃ.width];linarith) (Ϣ _))
 | cons F L ih=>
  obtain ⟨Bm,AW,DL,zg⟩:=F.phase hX hq xo hη (oW L)
   xW.1 hE zI.2.1 zI.1 Z hZ zh
  have hc:credit+(AAcct.ἔ/2)*F.Ἇ<=
    ∑D∈Bm,D.bq (bO L):=by
   change credit<=∑D∈Z,D.bq F.Ἅ at xG
   linarith
  obtain ⟨BM,AV,yP⟩:=ih xW.2 (E∪F.bd) (RT hE F.qs)
   zI.2.2 Bm AW zg hc
  refine ⟨BM,AV,?_⟩
  dsimp [Ἇ]
  linarith
lemma rQ {q:ζ} (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hη:3072/q<=η)
  (L:ύ (Family (H:=H) (G:=G) (X:=X) (η:=η)))
  (xW:Geometric L) (zI:wI ∅ L):
  (q/4096)*Ἇ L<=∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 have yd:H.ἐ G X (q/4) ∅:=by constructor<;>simp
 obtain ⟨Z,hZ,yj⟩:=wR hX hq xo hη L xW ∅ (ł _) zI
  ∅ yd (by simp) (credit:=0) (by simp)
 have he:=H.tO G X hX hZ
 have hh:=Β yj (show 0<=q/4 by positivity)
 dsimp [AAcct.ἔ]at hh
 nlinarith
end xH
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ} {η:ζ}
namespace ἑ
variable (F:ἑ H G X η)
def bC (E:ν (ν (κ n))) (i:κ F.count):ν (κ n):=
 (F.bag i).al.filter (λu=>((F.bag i).input (F.ax E i) u).dU G X)
def gz (E:ν (ν (κ n))) (i:κ F.count):ν (κ n):=
 (F.bag i).al\F.bC E i
def ju (E:ν (ν (κ n))):ℕ:=∑i,(F.gz E i).card
def aO (G:ἅ n m) (E:ν (ν (κ n))):ℕ:=
 ∑S∈E,(G.cut ξ S).card
lemma wm {E:ν (ν (κ n))} (i:κ F.count) {u:κ n}
  (hu:u∈F.gz E i):
  ∃S∈E,∃e∈G.cut ξ S,∃v:κ n,
   (v=G.Ἃ e∨v=G.Ἄ e)∧af (X v) (X u)<F.Ἅ:=by
 have hn:¬((F.bag i).input (F.ax E i) u).dU G X:=by
  intro hh
  exact (Φ.mp hu).2 (π.mpr ⟨(Φ.mp hu).1,hh⟩)
 simp only[aa.dU,not_forall]at hn
 obtain ⟨S,hS,e,he,hn⟩:=hn
 have hSE:S∈E:=(π.mp hS).1
 change¬(F.Ἅ<=af (X (G.Ἃ e)) (X u)∧
  F.Ἅ<=af (X (G.Ἄ e)) (X u))at hn
 by_cases hl:af (X (G.Ἃ e)) (X u)<F.Ἅ
 ·exact ⟨S,hSE,e,he,G.Ἃ e,Θ rfl,hl⟩
 ·exact ⟨S,hSE,e,he,G.Ἄ e,Γ rfl,ó (λhr=>hn ⟨É hl,hr⟩)⟩
lemma wq (hX:∀v,binary (X v)) (E:ν (ν (κ n))):
  F.ju E<=2*aO G E:=by
 let B:=ξ.sigma (F.gz E)
 let W:=E.biUnion (λS=>(G.cut ξ S).biUnion (λe=>{G.Ἃ e,G.Ἄ e}))
 have hBW:∀p∈B,∃v∈W,af (X v) (X p.2)<F.Ἅ:=by
  intro p hp
  obtain ⟨S,hS,e,he,v,hv,hd⟩:=F.wm p.1 (mem_sigma.mp hp).2
  refine ⟨v,ϓ.mpr ⟨S,hS,ϓ.mpr ⟨e,he,?_⟩⟩,hd⟩
  simp only[Ϙ,ϖ]
  exact hv
 choose f hfW hfd using hBW
 have hinj:∀p hp q hq,f p hp=f q hq ->p=q:=by
  intro p hp r hr heq
  by_contra hh
  have hne:p.1≠r.1∨p.2≠r.2:=by
   by_contra hn
   push Not at hn
   exact hh (Sigma.ext hn.1 (heq_of_eq hn.2))
  have hd:=F.separated p.1 p.2 (Φ.mp (mem_sigma.mp hp).2).1
   r.1 r.2 (Φ.mp (mem_sigma.mp hr).2).1 hne
  have ha:X (f p hp)∈(ἃ.ball p.2 F.Ἅ).support X:=by
   rw[ἃ.dm]
   exact ⟨aw (hX _),hfd p hp⟩
  have hb:X (f p hp)∈(ἃ.ball r.2 F.Ἅ).support X:=by
   rw[ἃ.dm,heq]
   exact ⟨aw (hX _),hfd r hr⟩
  exact ù.mp hd ha hb
 have xu:B.card<=W.card:=by
  apply QB (f:=λp:B=>(⟨f p.val p.property,hfW p.val p.property⟩:W))
  intro p r heq
  exact ñ (hinj p.val p.property r.val r.property (Ν RA heq))
 have hW:W.card<=2*aO G E:=by
  calc
   W.card<=∑S∈E,((G.cut ξ S).biUnion (λe=>{G.Ἃ e,G.Ἄ e})).card:=Pd
   _<=∑S∈E,∑e∈G.cut ξ S,({G.Ἃ e,G.Ἄ e}:ν (κ n)).card:=
    Ο (λS hS=>Pd)
   _<=∑S∈E,∑_e∈G.cut ξ S,2:=
    Ο (λS hS=>Ο (λe he=>card_le_two))
   _=_:=by simp[aO,ϙ,Nat.mul_comm]
 have heq:B.card=F.ju E:=by simp[B,ju,Finset.card_sigma]
 rw [heq]at xu
 exact xu.trans hW
lemma prune (E:ν (ν (κ n))) {η':ζ} (hη:2*η'<=η):
  ∃F':ἑ H G X η',F'.Ἅ=F.Ἅ∧F'.bd⊆F.bd∧
   (∀E'⊆E,F'.gF E')∧
   F.Ἇ-2*(F.ju E:ζ)*F.Ἅ<=F'.Ἇ:=by
 let J:=ξ.filter (λi:κ F.count=>(F.bag i).al.card<=2*(F.bC E i).card)
 let e:κ (Λ J)≃J:=(ĥ J).symm
 have Dh:∀i∈J,(F.bC E i).Nonempty:=by
  intro i hi
  apply ϥ.mp
  have hn:=ϥ.mpr (F.bag i).nonempty
  have hc:=(π.mp hi).2
  omega
 let a (i:J):H.ABag G X F.Ἅ η':={
  ai:=(F.bag i.val).ai
  cA:=(F.bag i.val).cA
  jP:=(F.bag i.val).jP
  al:=F.bC E i.val
  nonempty:=Dh i.val i.property
  Ἂ:=F.positive
  disjoint:=(F.bag i.val).disjoint.mono (ϕ _ _)
  assignment:=by
   have hc:((F.bag i.val).al.card:ζ)<=2*((F.bC E i.val).card:ζ):=by
    exact_mod_cast (π.mp i.property).2
   have hh:=Υ hη (Ψ (H.ab G (F.bag i.val).ai).card)
   have ha:=(F.bag i.val).assignment
   nlinarith
  eR:=λu hu=>(F.bag i.val).eR u (π.mp hu).1}
 let F':ἑ H G X η':={
  Ἅ:=F.Ἅ
  positive:=F.positive
  count:=Λ J
  bag:=λi=>a (e i)
  cU:=by
   intro i j hij
   apply e.injective
   apply ñ
   exact F.cU hij
  separated:=by
   intro i u hu j v hv hne
   apply F.separated (e i).val u (π.mp hu).1 (e j).val v (π.mp hv).1
   rcases hne with hne| hne
   ·left
    intro hh
    exact hne (e.injective (ñ hh))
   ·exact Γ hne}
 have hsum:∑i:κ F'.count,((F'.bag i).al.card:ζ)=
   ∑i∈J,((F.bC E i).card:ζ):=by
  change (∑i:κ (Λ J),((F.bC E (e i).val).card:ζ))=_
  rw [e.sum_comp (λi:J=>((F.bC E i.val).card:ζ))]
  exact Ă J (λi:κ F.count=>((F.bC E i).card:ζ))
 have yM:∀i,((F.bag i).al.card:ζ)<=
   (if i∈J then ((F.bC E i).card:ζ)else 0)+2*((F.gz E i).card:ζ):=by
  intro i
  have hc:((F.gz E i).card:ζ)+((F.bC E i).card:ζ)=
    ((F.bag i).al.card:ζ):=by
   exact_mod_cast OJ (ϕ (λu=>
    ((F.bag i).input (F.ax E i) u).dU G X) (F.bag i).al)
  by_cases hi:i∈J
  ·rw[ϭ hi]
   nlinarith [show (0:ζ)<=(F.gz E i).card from Ψ _]
  ·rw[Ϭ hi]
   have hh:2*(F.bC E i).card<(F.bag i).al.card:=by
    simpa only[J,π,Α,ϱ,ı] using hi
   have hh':2*((F.bC E i).card:ζ)<((F.bag i).al.card:ζ):=by exact_mod_cast hh
   linarith
 have xL:=Ο (s:=ξ) (λi _=>yM i)
 have Ap:(∑i,((F.bag i).al.card:ζ))-2*(F.ju E:ζ)<=
   ∑i∈J,((F.bC E i).card:ζ):=by
  rw[Á,<-ϙ]at xL
  have heq:(∑i,if i∈J then ((F.bC E i).card:ζ)else 0)=
    ∑i∈J,((F.bC E i).card:ζ):=by simp
  rw[heq]at xL
  apply VT.mpr
  simpa only[ju,ħ] using xL
 refine ⟨F',rfl,?_,?_,?_⟩
 ·intro S hS
  obtain ⟨i,hi,rfl⟩:=Ε.mp hS
  exact F.cA (e i).val
 ·intro E' hE' i u hu S hS edge Bz
  have hp:=(π.mp hu).2
  exact hp S (π.mpr ⟨hE' (π.mp hS).1,(π.mp hS).2⟩) edge Bz
 ·dsimp[Ἇ]
  rw [hsum]
  nlinarith [Υ Ap F.positive.le]
end ἑ
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
open scoped Classical
open Matrix
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
namespace ἑ
variable {q:ζ} (F:ἑ H G X (6144/q))
def dV (ρ:ζ):Prop:=∀i,
 (q*ρ)*((G.cut ξ (F.bag i).ai).card:ζ)<=(H.ab G (F.bag i).ai).card
lemma vo {ρ:ζ} (hq:0<q) (hR:F.dV ρ):
  6144*ρ*(aO G F.bd:ζ)*F.Ἅ<=F.Ἇ:=by
 have he:(aO G F.bd:ζ)=
   ∑i,((G.cut ξ (F.bag i).ai).card:ζ):=by
  simp only[aO,bd,ħ]
  exact ŉ F.cU.injOn
 have hi:∀i,(6144*ρ)*((G.cut ξ (F.bag i).ai).card:ζ)<=((F.bag i).al.card:ζ):=by
  intro i
  have hh:=Β (hR i) (show 0<=(6144:ζ)/q by positivity)
  have hx:(6144:ζ)/q*((q*ρ)*((G.cut ξ (F.bag i).ai).card:ζ))=
    (6144*ρ)*((G.cut ξ (F.bag i).ai).card:ζ):=by field_simp
  rw[hx]at hh
  exact hh.trans (F.bag i).assignment
 rw[he]
 dsimp [Ἇ]
 apply Υ _ F.positive.le
 rw [ϙ]
 exact Ο (λi _=>hi i)
end ἑ
namespace xH
open ἑ
variable {q:ζ}
def wK (E:ν (ν (κ n))):ύ (ἑ H G X (6144/q)) ->Prop
 | []=>XI
 | F::L=>ϊ E F.bd∧wK (E∪F.bd) L
def vM (ρ:ζ):ύ (ἑ H G X (6144/q)) ->Prop
 | []=>XI
 | F::L=>F.dV ρ∧vM ρ L
def fu {η:ζ} (ρ:ζ):ύ (ἑ H G X η) ->Prop
 | []=>XI
 | F::L=>bO L<=ρ*F.Ἅ∧fu ρ L
lemma vI {η ρ:ζ} (hρ:ρ<=1/1536)
  (L:ύ (ἑ H G X η)) (hL:fu ρ L):Geometric L:=by
 induction L with
 | nil=>trivial
 | cons F L ih=>
  refine ⟨?_,ih hL.2⟩
  have hh:=Υ hρ F.positive.le
  linarith [hL.1]
lemma tF (hX:∀v,binary (X v)) (hq:0<q)
  {ρ:ζ} (hρ:0<ρ) (xv:ρ<=1/1536)
  (L:ύ (ἑ H G X (6144/q)))
  (xW:fu ρ L) (hR:vM ρ L)
  (E E':ν (ν (κ n))) (hE:E⊆H.nodes) (hE':E'⊆E)
  (xY:wK E L):
  ∃L':ύ (ἑ H G X (3072/q)),bO L'=bO L∧
   fu ρ L'∧wI E' L'∧
   Ἇ L/2-8*(bO L)*(aO G E:ζ)<=Ἇ L':=by
 induction L generalizing E E' with
 | nil=>exact ⟨[],rfl,True.intro,True.intro,by simp[Ἇ,bO]⟩
 | cons F L ih=>
  obtain ⟨F',Et,zB,AH,xO⟩:=F.prune E (η':=3072/q) (by field_simp;ring_nf;rfl)
  have Ht:E∪F.bd⊆H.nodes:=RT hE F.qs
  obtain ⟨L',EU,Co,Ai,EN⟩:=ih xW.2 hR.2
   (E∪F.bd) (E'∪F'.bd) Ht (union_subset_union hE' zB) xY.2
  have xE:ϊ E' F'.bd:=xY.1.mono hE' zB
  have hBC:(aO G (E∪F.bd):ζ)=
    (aO G E:ζ)+(aO G F.bd:ζ):=by
   simp only[aO,Ŋ xY.1,TN]
  have hb:=F.wq hX E
  have hb':(F.ju E:ζ)<=2*(aO G E:ζ):=by exact_mod_cast hb
  have hpf:F.Ἇ-4*F.Ἅ*(aO G E:ζ)<=F'.Ἇ:=by
   have hh:=Υ hb' F.positive.le
   nlinarith
  have hr:=F.vo hq hR.1
  have BK:=oW L
  have hsc:=xW.1
  have xF:=Υ xv F.positive.le
  have Hb:4*F.Ἅ+8*bO L<=8*F.Ἅ:=by linarith
  have hB0:(0:ζ)<=aO G E:=Ψ _
  have Hz:(0:ζ)<=aO G F.bd:=Ψ _
  have hc:=Υ hsc Hz
  have Ae:8*bO L*(aO G F.bd:ζ)<=F.Ἇ/2:=by
   have xB:0<=ρ*F.Ἅ*(aO G F.bd:ζ):=
    ϐ (ϐ hρ.le F.positive.le) Hz
   nlinarith
  have Ji:=Υ Hb hB0
  refine ⟨F'::L',Et,⟨?_,Co⟩,⟨xE,AH E' hE',Ai⟩,?_⟩
  ·simpa only[EU,Et] using hsc
  ·rw[hBC]at EN
   dsimp [Ἇ,bO]
   nlinarith
lemma um (hX:∀v,binary (X v)) {q:ζ} (hq:0<q)
  (xo:H.ak G q)
  {ρ:ζ} (hρ:0<ρ) (xv:ρ<=1/1536)
  (L:ύ (ἑ H G X (6144/q)))
  (xW:fu ρ L) (hR:vM ρ L) (xY:wK ∅ L):
  (q/8192)*Ἇ L<=∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 obtain ⟨L',Et,Co,Ai,yh⟩:=tF hX hq hρ xv L xW hR ∅ ∅
  (ł _) (Ý _) xY
 have HL:=rQ hX hq xo (Ϣ (3072/q)) L' (vI xv L' Co) Ai
 have EG:Ἇ L/2<=Ἇ L':=by simpa[aO] using yh
 have hh:=Β EG (show 0<=q/4096 by positivity)
 nlinarith
end xH
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ ἀ.ἂ.ἃ
open scoped Classical
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
lemma rd (T:ν (ν (κ n))) (W:ν (κ n))
  (hW:W.Nonempty) (hT:T⊆H.nodes) (xp:∀t∈T,t≠ξ)
  (xM:∀t∈T,0<(H.ab G t).card)
  {D η:ζ} (hD:0<D)
  (xI:(W:Κ (κ n)).Pairwise (λu v=>
   ϊ ((ball u D).support X) ((ball v D).support X)))
  (yR:∀u∈W,∃t∈T,u∈t∧∃e∈H.ab G t,
   (G.Ἃ e=u∨G.Ἄ e=u)∧af (X (G.Ἃ e)) (X (G.Ἄ e))<D)
  (hη:η<=(W.card:ζ)/(2*(∑t∈T,((H.ab G t).card:ζ)))):
  ∃F:ἑ H G X η,F.Ἅ=D∧F.bd⊆T∧
   D*(W.card:ζ)/2<=F.Ἇ:=by
 obtain ⟨u0,hu0⟩:=hW
 obtain ⟨t0,ht0,HY⟩:=yR u0 hu0
 have hex:∀u:κ n,∃t∈T,u∈W ->u∈t∧∃e∈H.ab G t,
   (G.Ἃ e=u∨G.Ἄ e=u)∧af (X (G.Ἃ e)) (X (G.Ἄ e))<D:=by
  intro u
  by_cases hu:u∈W
  ·obtain ⟨t,ht,hc⟩:=yR u hu
   exact ⟨t,ht,λ_=>hc⟩
  ·exact ⟨t0,ht0,λhh=>(hu hh).elim⟩
 choose f hfT hf using hex
 let N:ζ:=∑t∈T,((H.ab G t).card:ζ)
 have hN:0<N:=sum_pos (λt ht=>by exact_mod_cast xM t ht) ⟨t0,ht0⟩
 have hW0:(0:ζ)<W.card:=by exact_mod_cast ϥ.mpr ⟨u0,hu0⟩
 let c:ζ:=W.card/(2*N)
 have hc:0<c:=ã hW0 (å (by norm_num) hN)
 obtain ⟨J,hJT,hJ,xO⟩:=oV W T f (λu _=>hfT u)
  (λt=>((H.ab G t).card:ζ))
  (λt ht=>by exact_mod_cast xM t ht) hc
 let fiber:=λt=>W.filter (λu=>f u=t)
 let e:κ (Λ J)≃J:=(ĥ J).symm
 let a (t:J):H.ABag G X D η:={
  ai:=t.val
  cA:=hT (hJT t.property)
  jP:=xp t.val (hJT t.property)
  al:=fiber t.val
  nonempty:=(hJ t.val t.property).1
  Ἂ:=hD
  disjoint:=xI.mono (ϕ _ _)
  assignment:=(Υ hη (Ψ _)).trans (hJ t.val t.property).2
  eR:=by
   intro u hu
   obtain ⟨hu,hfu⟩:=π.mp hu
   simpa only[hfu] using hf u hu}
 let F:ἑ H G X η:={
  Ἅ:=D
  positive:=hD
  count:=Λ J
  bag:=λi=>a (e i)
  cU:=by
   intro i j hij
   exact e.injective (ñ hij)
  separated:=by
   intro i u hu j v hv hne
   apply xI (π.mp hu).1 (π.mp hv).1
   intro huv
   subst v
   have hh:(e i).val=(e j).val:=
    (π.mp hu).2.symm.trans (π.mp hv).2
   rcases hne with hne| hne
   ·exact hne (e.injective (ñ hh))
   ·exact hne rfl}
 have hsum:(∑i:κ F.count,((F.bag i).al.card:ζ))=
   ∑t∈J,((fiber t).card:ζ):=by
  change (∑i:κ (Λ J),((fiber (e i).val).card:ζ))=_
  rw [e.sum_comp (λt:J=>((fiber t.val).card:ζ))]
  exact Ă J (λt=>((fiber t).card:ζ))
 refine ⟨F,rfl,?_,?_⟩
 ·intro t ht
  obtain ⟨i,hi,rfl⟩:=Ε.mp ht
  exact hJT (e i).property
 ·have heq:c*N=(W.card:ζ)/2:=by dsimp[c];field_simp
  change (W.card:ζ)-c*N<=_ at xO
  rw [heq]at xO
  change D*(W.card:ζ)/2<=(∑i:κ F.count,((F.bag i).al.card:ζ))*D
  rw [hsum]
  have hh:=Β xO hD.le
  nlinarith
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ
open scoped Classical
variable {n m:ℕ} (H:ἄ n) (G:ἅ n m)
lemma gk {A B:ν (κ n)} {u v:κ n}
  (hA:A∈H.nodes) (hB:B∈H.nodes) (hAr:A≠ξ) (hBr:B≠ξ)
  (huA:u∈A) (huB:u∈B) (hvA:v∉A) (hvB:v∉B)
  (HS:v∈H.parent A) (HR:v∈H.parent B):A=B:=by
 rcases H.qB A hA B hB with hAB| hBA| xE
 ·by_contra hne
  have hp:=H.fM A hA hAr B hB (Ü.mpr ⟨hAB,hne⟩)
  exact hvB (hp HS)
 ·by_contra hne
  have hp:=H.fM B hB hBr A hA (Ü.mpr ⟨hBA,Ϲ hne⟩)
  exact hvA (hp HR)
 ·exact (Ϗ.mp xE huA huB).elim
lemma dZ (T:ν (ν (κ n)))
  (hT:T⊆H.nodes) (xp:∀t∈T,t≠ξ) (e:κ m):
  (T.filter (λt=>e∈H.ab G t)).card<=2:=by
 let S:=T.filter (λt=>e∈H.ab G t)
 let L:=S.filter (λt=>G.Ἃ e∈t)
 let R:=S.filter (λt=>G.Ἄ e∈t)
 have hL:L.card<=1:=by
  apply card_le_one.mpr
  intro A hA B hB
  obtain ⟨hA,hlA⟩:=π.mp hA
  obtain ⟨hB,hlB⟩:=π.mp hB
  obtain ⟨hAT,heA⟩:=π.mp hA
  obtain ⟨hBT,heB⟩:=π.mp hB
  obtain ⟨EW,Cy⟩:=π.mp heA
  obtain ⟨EV,Cx⟩:=π.mp heB
  have hrA:G.Ἄ e∉A:=by rcases Cy with hh| hh;exact hh.2;exact (hh.2 hlA).elim
  have hrB:G.Ἄ e∉B:=by rcases Cx with hh| hh;exact hh.2;exact (hh.2 hlB).elim
  exact H.gk (hT hAT) (hT hBT) (xp A hAT) (xp B hBT)
   hlA hlB hrA hrB ((G.ay _ _).mp EW).2 ((G.ay _ _).mp EV).2
 have hR:R.card<=1:=by
  apply card_le_one.mpr
  intro A hA B hB
  obtain ⟨hA,hrA⟩:=π.mp hA
  obtain ⟨hB,hrB⟩:=π.mp hB
  obtain ⟨hAT,heA⟩:=π.mp hA
  obtain ⟨hBT,heB⟩:=π.mp hB
  obtain ⟨EW,Cy⟩:=π.mp heA
  obtain ⟨EV,Cx⟩:=π.mp heB
  have hlA:G.Ἃ e∉A:=by rcases Cy with hh| hh;exact (hh.2 hrA).elim;exact hh.2
  have hlB:G.Ἃ e∉B:=by rcases Cx with hh| hh;exact (hh.2 hrB).elim;exact hh.2
  exact H.gk (hT hAT) (hT hBT) (xp A hAT) (xp B hBT)
   hrA hrB hlA hlB ((G.ay _ _).mp EW).1 ((G.ay _ _).mp EV).1
 have xC:S⊆L∪R:=by
  intro A hA
  have hc:=(π.mp (π.mp hA).2).2
  rcases hc with hh| hh
  ·exact ĕ _ (π.mpr ⟨hA,hh.1⟩)
  ·exact Ľ _ (π.mpr ⟨hA,hh.1⟩)
 exact (ϛ xC).trans ((card_union_le _ _).trans (by omega))
lemma gR (T:ν (ν (κ n)))
  (hT:T⊆H.nodes) (xp:∀t∈T,t≠ξ)
  (F:ν (κ n) ->ν (κ m)) (hF:∀t∈T,F t⊆H.ab G t):
  (∑t∈T,(F t).card)<=2*(T.biUnion F).card:=by
 have An:(∑t∈T,(F t).card)=
   ∑e∈T.biUnion F,(T.filter (λt=>e∈F t)).card:=by
  simp only[ş,Ã]
  rw [ü]
  apply Ρ rfl
  intro t ht
  simp only[<-Ã]
  congr 1
  ext e
  simp only[π,ϓ]
  exact ⟨λhh=>⟨⟨t,ht,hh⟩,hh⟩,λhh=>hh.2⟩
 rw[An]
 have heq:2*(T.biUnion F).card=∑_e∈T.biUnion F,2:=by simp[ϣ]
 rw [heq]
 apply Ο
 intro e he
 apply Ō (ϛ (show T.filter (λt=>e∈F t)⊆
   T.filter (λt=>e∈H.ab G t)from by
  intro t ht
  obtain ⟨ht,he⟩:=π.mp ht
  exact π.mpr ⟨ht,hF t ht he⟩))
 exact H.dZ G T hT xp e
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ ἀ.ἂ.ἃ
open scoped Classical
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
lemma oP (T:ν (ν (κ n))) (S P:ν (κ n))
  (hS:S.Nonempty) (hT:T⊆H.nodes) (xp:∀t∈T,t≠ξ)
  (xM:∀t∈T,0<(H.ab G t).card)
  {δ c₂ η:ζ} (hδ:0<δ) (hc:0<c₂) (_hη:0<=η)
  (xI:(S:Κ (κ n)).Pairwise (λu v=>
   ϊ ((ball u δ).support X) ((ball v δ).support X)))
  (xw:∀u∈S,∃v∈P,af (X u) (X v)<=c₂)
  (hP:∀u∈P,∃t∈T,u∈t∧∃e∈H.ab G t,
   (G.Ἃ e=u∨G.Ἄ e=u)∧af (X (G.Ἃ e)) (X (G.Ἄ e))<=c₂)
  (Bo:864*η*(∑t∈T,((H.ab G t).card:ζ))<=S.card)
  (Ea:1728*η*c₂*(∑t∈T,((H.ab G t).card:ζ))<=δ*S.card):
  (∃F:cx X δ (6*ϑ δ (2*c₂)),
   δ*(S.card:ζ)/864<=δ*(∑B∈F.mf,(B.card:ζ)))∨
  (∃F:ἑ H G X η,F.Ἅ=ϑ δ (2*c₂)∧F.bd⊆T∧
   δ*(S.card:ζ)/864<=F.Ἇ):=by
 let D:=ϑ δ (2*c₂)
 have hD:0<D:=hδ.trans_le (ϰ _ _)
 have hcD:c₂<D:=Õ (by linarith) (û _ _)
 obtain ⟨u0,hu0⟩:=hS
 obtain ⟨v0,hv0,JC⟩:=xw u0 hu0
 have IQ:P.Nonempty:=⟨v0,hv0⟩
 obtain ⟨W,hWP,hW,Hl,Dz⟩:=rO X P IQ (show 0<=2*D by positivity)
 have Fc:(W:Κ (κ n)).Pairwise (λu v=>
   ϊ ((ball u D).support X) ((ball v D).support X)):=by
  intro u hu v hv huv
  exact fp X u v (Hl u hu v hv huv).le
 have Ao:∀u∈S,∃v∈W,af (X u) (X v)<=3*D:=by
  intro u hu
  obtain ⟨p,hp,hup⟩:=xw u hu
  obtain ⟨v,hv,hpv⟩:=Dz p hp
  exact ⟨v,hv,(bL (X u) (X p) (X v)).trans (by linarith)⟩
 by_cases xF:432*D*(W.card:ζ)<=δ*(S.card:ζ)
 ·obtain ⟨F,hF⟩:=sa S W ⟨u0,hu0⟩ hW hδ (ϰ _ _) xI Ao xF
  exact Θ ⟨F,(by nlinarith[show (0:ζ)<=S.card from Ψ _]:δ*(S.card:ζ)/864<=δ*(S.card:ζ)/2).trans hF⟩
 ·have zb:δ*(S.card:ζ)<432*D*(W.card:ζ):=ó xF
  have yR:∀u∈W,∃t∈T,u∈t∧∃e∈H.ab G t,
    (G.Ἃ e=u∨G.Ἄ e=u)∧af (X (G.Ἃ e)) (X (G.Ἄ e))<D:=by
   intro u hu
   obtain ⟨t,ht,hut,e,he,heu,hlen⟩:=hP u (hWP hu)
   exact ⟨t,ht,hut,e,he,heu,hlen.trans_lt hcD⟩
  let N:ζ:=∑t∈T,((H.ab G t).card:ζ)
  obtain ⟨t0,ht0,HY⟩:=hP v0 hv0
  have hN:0<N:=sum_pos (λt ht=>by exact_mod_cast xM t ht) ⟨t0,ht0⟩
  have Ip:864*η*N*D<=δ*(S.card:ζ):=by
   rcases le_total δ (2*c₂)with hh| hh
   ·dsimp[D]
    rw [Ĩ hh]
    change 1728*η*c₂*N<=δ*(S.card:ζ)at Ea
    nlinarith
   ·dsimp[D]
    rw [ú hh]
    change 864*η*N<=(S.card:ζ)at Bo
    simpa [ϣ δ] using Υ Bo hδ.le
  have xR:η<=(W.card:ζ)/(2*N):=by
   apply (Ä (å (by norm_num) hN)).mpr
   nlinarith
  obtain ⟨F,hFD,hFT,xO⟩:=rd T W hW hT xp xM hD Fc yR xR
  exact Γ ⟨F,hFD,hFT,(by nlinarith:δ*(S.card:ζ)/864<=D*(W.card:ζ)/2).trans xO⟩
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
universe uT uE uI uI2 uA uB
open scoped Classical
open Matrix
namespace ἀ.zd
open Finset
open scoped Classical
variable {T:Type uT} {E:Type uE} [ο E]
omit [ο E]in
lemma kC (F:ν E) (a:E ->ζ) {c:ζ}
  (hc:∀e∈F,(a e)^2<=c):(∑e∈F,a e)^2<=c*(F.card:ζ)^2:=by
 have hcs:=ŵ F (λ_=>(1:ζ)) a
 have hs:(∑e∈F,(a e)^2)<=(F.card:ζ)*c:=by simpa using Ο hc
 simp only[İ,Ç,Ò,Ϥ,Ϫ]at hcs
 have hm:=Β hs (Ψ F.card:(0:ζ)<=_)
 nlinarith
omit [ο E]in
lemma oY (O F:ν E) (a d:E ->ζ) {α γ c₁ c₂:ζ}
  (hF:F⊆O) (hFn:F.Nonempty) (hα:0<α) (hγ:0<γ)
  (hd:∀e∈O,0<=d e) (xN:∀e∈F,(a e)^2<=4*c₁)
  (yf:∀e∈F,c₂/4<=d e)
  (ya:α*(O.card:ζ)*(∑e∈O,d e)<=(∑e∈O,a e)^2)
  (zs:γ*(∑e∈O,a e)^2<=(∑e∈F,a e)^2):
  α*γ*(O.card:ζ)*c₂<=16*c₁*F.card:=by
 have hFc:(0:ζ)<F.card:=by exact_mod_cast ϥ.mpr hFn
 have hOc:(0:ζ)<=O.card:=Ψ _
 have hsum:(F.card:ζ)*(c₂/4)<=∑e∈O,d e:=by
  calc
   _=∑_e∈F,c₂/4:=by simp
   _<=∑e∈F,d e:=Ο yf
   _<=∑e∈O,d e:=ģ hF (λe he _=>hd e he)
 have hh1:=Β hsum (show 0<=γ*α*(O.card:ζ) by positivity)
 have hh2:=Β ya hγ.le
 have hu:=kC F a xN
 apply (ē hFc).mp
 nlinarith
lemma tT (Ts:ν T) (O F:T ->ν E) (a d:E ->ζ)
  {α γ c₁ c₂:ζ} (hα:0<α) (hγ:0<γ) (hc:0<=c₁)
  (hF:∀t∈Ts,F t⊆O t) (hFn:∀t∈Ts,(F t).Nonempty)
  (hd:∀t∈Ts,∀e∈O t,0<=d e)
  (xN:∀t∈Ts,∀e∈F t,(a e)^2<=4*c₁)
  (yf:∀t∈Ts,∀e∈F t,c₂/4<=d e)
  (ya:∀t∈Ts,α*((O t).card:ζ)*(∑e∈O t,d e)<=(∑e∈O t,a e)^2)
  (zs:∀t∈Ts,γ*(∑e∈O t,a e)^2<=(∑e∈F t,a e)^2)
  (Gv:(∑t∈Ts,(F t).card)<=2*(Ts.biUnion F).card):
  (α*γ/32)*(∑t∈Ts,((O t).card:ζ))*c₂<=c₁*(Ts.biUnion F).card∧
  (∑t∈Ts,(∑e∈F t,a e)^2/((O t).card:ζ))<=8*c₁*(Ts.biUnion F).card:=by
 have hcast:(∑t∈Ts,((F t).card:ζ))<=2*(Ts.biUnion F).card:=by exact_mod_cast Gv
 constructor
 ·have hh:=Ο (λt ht=>oY (O t) (F t) a d
   (hF t ht) (hFn t ht) hα hγ (hd t ht) (xN t ht) (yf t ht) (ya t ht) (zs t ht))
  simp only[<-ϙ,<-ě]at hh
  have hm:=Β hcast (show 0<=16*c₁ by positivity)
  nlinarith
 ·have hu:∀t∈Ts,(∑e∈F t,a e)^2/((O t).card:ζ)<=4*c₁*(F t).card:=by
   intro t ht
   have hm:(0:ζ)<(O t).card:=by exact_mod_cast ϥ.mpr ((hFn t ht).mono (hF t ht))
   have hfm:((F t).card:ζ)<=(O t).card:=by exact_mod_cast ϛ (hF t ht)
   have hs:=kC (F t) a (xN t ht)
   apply (ϩ hm).mpr
   have hh:=Β hfm (show 0<=4*c₁*(F t).card by positivity)
   nlinarith
  have hs:=Ο hu
  rw [<-ϙ]at hs
  have hh:=Β hcast (show 0<=4*c₁ by positivity)
  nlinarith
end ἀ.zd
namespace ἀ.yQ
lemma wu {s a ε C N N' c₁ c₂ b δ R:ζ}
  (hs:0<s) (ha:s<=a) (ha1:a<=1)
  (he:0<ε) (he1:ε<=1/2) (hC:0<C)
  (hN:0<N) (hN':0<N') (DD:N'<=N)
  (yA:0<c₁) (yP:0<c₂) (_hb:0<b) (hδ:0<δ)
  (xJ:a*N'=s*N) (yy:s*N*c₂<=c₁*N')
  (xu:a*N'/C<=b) (zQ:b<=2*N')
  (yh:b*δ=a^ε*c₁*N'/C)
  (xF:s^ε<=1/(1728*C)) (hR:R<=8*c₁*N'):
  864*s^(1+2*ε)*N<=b∧
  1728*s^(1+2*ε)*c₂*N<=δ*b∧
  s*c₁<=δ∧ϑ δ (2*c₂)<=2*c₁/s∧
  s^ε*R/(6912*C)<=δ*b/864:=by
 have ha0:0<a:=hs.trans_le ha
 have hs1:s<=1:=ha.trans ha1
 have Em:0<s^ε:=ϳ hs _
 have JP:0<a^ε:=ϳ ha0 _
 have FX:s^ε<=1:=We hs.le hs1 he.le
 have Hh:a^ε<=1:=We ha0.le ha1 he.le
 have BX:s^ε<=a^ε:=QH hs.le ha he.le
 have zf:=(Ä (show 0<1728*C by positivity)).mp xF
 have hη:s^(1+2*ε)=s*(s^ε)^2:=by
  rw[æ hs,Rp]
  congr 1
  rw [ϣ (2:ζ) ε,Ņ hs.le,Real.rpow_two]
 have EO:864*s^(1+2*ε)*N<=b:=by
  have hc:=(ϩ hC).mp xu
  rw [xJ]at hc
  rw [hη]
  have hh:864*(s^ε)^2*C<=1:=by nlinarith only[zf,ϐ (Ì.mpr FX) (by positivity:0<=1728*C*s^ε)]
  have hmul:=Υ hh (show 0<=s*N by positivity)
  apply (ē hC).mp
  nlinarith only[hmul,hc]
 have De:1728*s^(1+2*ε)*c₂*N<=δ*b:=by
  have hh:=Υ yy (show 0<=1728*(s^ε)^2*C by positivity)
  have hh':1728*(s^ε)^2*C<=a^ε:=by
   have hh:=Υ zf Em.le
   nlinarith only[hh,BX]
  have EL:=Υ hh' (show 0<=c₁*N' by positivity)
  have hm:=(Vm hC.ne').mp yh
  rw [hη]
  apply (ē hC).mp
  nlinarith only[hh,EL,hm]
 have za:s*c₁<=δ:=by
  have hpow:=Real.rpow_le_rpow_of_exponent_ge hs hs1 (show ε<=1-ε by linarith)
  have hex:s=s^ε*s^(1-ε):=by
   rw[<-æ hs]
   have heq:ε+(1-ε)=1:=by ring
   rw [heq,Rp]
  have hh:2*C*s<=s^ε:=by
   have hc:2*C*s^(1-ε)<=1:=by nlinarith only[zf,Β hpow hC.le]
   have hm:=Β hc Em.le
   nlinarith only[hm,Ν (λx:ζ=>2*C*x) hex]
  have hh':=Υ hh (show 0<=c₁*N' by positivity)
  have EL:=Υ BX (show 0<=c₁*N' by positivity)
  have hm:=(Vm hC.ne').mp yh
  have hbc:=Υ zQ hδ.le
  have IH:=Υ hbc hC.le
  apply (ē (show 0<2*C*N' by positivity)).mp
  nlinarith only[hh',EL,hm,IH]
 have BT:δ<=c₁/s:=by
  have hh:=Υ xu hδ.le
  have hm:=(Vm hC.ne').mp yh
  have hc:=(ϩ hC).mp xu
  have hhC:=Υ hh hC.le
  have hhA:=Υ Hh (show 0<=c₁*N' by positivity)
  have hhS:=Υ ha (show 0<=N'*δ by positivity)
  apply (Ä hs).mpr
  apply (ē hN').mp
  have IG:(a*N'/C)*δ*C=a*N'*δ:=by field_simp
  rw [IG]at hhC
  nlinarith only[hhC,hm,hhA,hhS]
 have Db:c₂<=c₁/s:=by
  have hh:=Β DD (show 0<=s*c₂ by positivity)
  apply (Ä hs).mpr
  apply (ē hN').mp
  nlinarith only[hh,yy]
 refine ⟨EO,De,za,Xw ?_ ?_,?_⟩
 ·have hh:0<=c₁/s:=by positivity
  rw [ņ]
  linarith only[hh,BT]
 ·have hh:=Β Db (show (0:ζ)<=2 by norm_num)
  simpa only[ņ] using hh
 ·have hh:=Β hR Em.le
  have hh':=Υ BX (show 0<=8*c₁*N' by positivity)
  have hm:=(Vm hC.ne').mp yh
  apply (ϩ (show 0<6912*C by positivity)).mpr
  nlinarith only[hh,hh',hm]
end ἀ.yQ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ ἀ.ἂ.ἃ
open scoped Classical
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
lemma ma {I:Type uI} [σ I]
  (a d:I ->ζ) {c₁ c₂ α:ζ}
  (yA:0<=c₁) (hα:0<=α) (ha:∀i,0<=a i)
  (yf:∀i,c₁<=(a i)^2) (hd:∀i,d i<=c₂)
  (xJ:α*c₂<=c₁):
  α*(Λ I:ζ)*(∑i,d i)<=(∑i,a i)^2:=by
 have hN:(0:ζ)<=Λ I:=Ψ _
 have hsum:(Λ I:ζ)*Μ c₁<=∑i,a i:=by
  simpa only[Ç,Ò,á] using
   Ο (λi (_:i∈ξ)=>Tu.mpr ⟨ha i,yf i⟩)
 have Gb:0<=∑i,a i:=Ϡ (λi _=>ha i)
 have Ga:c₁*(Λ I:ζ)^2<=(∑i,a i)^2:=by
  have hh:=(Wv (ϐ hN (Ę _)) Gb).mpr hsum
  rw [ŏ,ò yA]at hh
  nlinarith only[hh]
 have GU:(∑i,d i)<=(Λ I:ζ)*c₂:=by
  simpa only[Ç,Ò,á] using Ο (λi (_:i∈ξ)=>hd i)
 have h1:=Β GU (ϐ hα hN)
 have h2:=Υ xJ (ϯ (Λ I:ζ))
 nlinarith only[h1,h2,Ga]
lemma pI (T:ν (ν (κ n))) (F:ν (κ n) ->ν (κ m))
  (Y:κ n ->ϟ ζ (κ m))
  (DB:T.Nonempty) (hT:T⊆H.nodes) (xp:∀t∈T,t≠ξ)
  (hF:∀t∈T,F t⊆H.ab G t) (hFn:∀t∈T,(F t).Nonempty)
  {α γ ε c₁ c₂:ζ} (hα:0<α) (hγ:0<γ)
  (he:0<ε) (he1:ε<1/3) (yA:0<c₁) (yP:0<c₂)
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v))
  (xx:∀e,0<=(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)
  (yf:∀t∈T,∀e∈F t,c₁<=((Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2)
  (xN:∀t∈T,∀e∈F t,((Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2<=4*c₁)
  (AO:∀t∈T,∀e∈F t,c₂/4<=af (X (G.Ἃ e)) (X (G.Ἄ e)))
  (Ac:∀t∈T,∀e∈F t,af (X (G.Ἃ e)) (X (G.Ἄ e))<=c₂)
  (ya:∀t∈T,α*((H.ab G t).card:ζ)*
   (∑e∈H.ab G t,af (X (G.Ἃ e)) (X (G.Ἄ e)))<=
   (∑e∈H.ab G t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2)
  (zs:∀t∈T,γ*(∑e∈H.ab G t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2<=
   (∑e∈F t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2)
  (xF:(α*γ/32)^ε<=1/(1728*(1024/ε^2))):
  let s:=α*γ/32
  let R:=∑t∈T,(∑e∈F t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2/
   ((H.ab G t).card:ζ)
  (∃δ Δ:ζ,∃B:cx X δ Δ,
   s*c₁<=δ∧Δ<=12*c₁/s∧s^ε*R/(6912*(1024/ε^2))<=δ*(∑D∈B.mf,(D.card:ζ)))∨
  (∃B:ἑ H G X (s^(1+2*ε)),B.bd⊆T∧
   s*c₁<=B.Ἅ∧B.Ἅ<=12*c₁/s∧s^ε*R/(6912*(1024/ε^2))<=B.Ἇ):=by
 let a:κ m ->ζ:=λe=>(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e
 let d:κ m ->ζ:=λe=>af (X (G.Ἃ e)) (X (G.Ἄ e))
 let E:=T.biUnion F
 let N:ζ:=∑t∈T,((H.ab G t).card:ζ)
 let N':ζ:=E.card
 let s:=α*γ/32
 let C:ζ:=1024/ε^2
 let R:=∑t∈T,(∑e∈F t,a e)^2/((H.ab G t).card:ζ)
 have hs:0<s:=by dsimp[s];positivity
 have hC:0<C:=by dsimp[C];positivity
 have hEn:E.Nonempty:=by
  obtain ⟨t,ht⟩:=DB
  obtain ⟨e,he⟩:=hFn t ht
  exact ⟨e,ϓ.mpr ⟨t,ht,he⟩⟩
 have hN':0<N':=by dsimp[N'];exact_mod_cast ϥ.mpr hEn
 have xM:∀t∈T,0<(H.ab G t).card:=
  λt ht=>ϥ.mpr ((hFn t ht).mono (hF t ht))
 have hN:0<N:=by
  apply sum_pos (λt ht=>?_) DB
  exact_mod_cast xM t ht
 have DD:N'<=N:=by
  have h1:E.card<=∑t∈T,(F t).card:=Pd
  have h2:(∑t∈T,(F t).card)<=∑t∈T,(H.ab G t).card:=
   Ο (λt ht=>ϛ (hF t ht))
  dsimp[N',N]
  exact_mod_cast h1.trans h2
 have hd0:∀e,0<=d e:=λe=>dR _ _
 obtain ⟨yy,hR⟩:=ἀ.zd.tT T (H.ab G) F a d
  hα hγ yA.le hF hFn (λt ht e he=>hd0 e) xN AO ya zs
  (H.gR G T hT xp F hF)
 change s*N*c₂<=c₁*N' at yy
 change R<=8*c₁*N' at hR
 let yG:=s*N/N'
 have ha0:0<yG:=ã (å hs hN) hN'
 have xJ:yG*N'=s*N:=Ĥ _ hN'.ne'
 have has:s<=yG:=by
  apply (Ä hN').mpr
  exact Β DD hs.le
 have had:yG*c₂<=c₁:=by
  change (s*N/N')*c₂<=c₁
  rw [ź]
  exact (ϩ hN').mpr yy
 have DR:∀e∈E,c₁<=(a e)^2:=by
  intro e he
  obtain ⟨t,ht,he⟩:=ϓ.mp he
  exact yf t ht e he
 have Cj:∀e∈E,d e<=c₂:=by
  intro e he
  obtain ⟨t,ht,he⟩:=ϓ.mp he
  exact Ac t ht e he
 let u:E ->κ n:=λe=>G.Ἃ e.val
 let v:E ->κ n:=λe=>G.Ἄ e.val
 have hIE:Λ E=E.card:=Fintype.card_coe E
 have hI:0<Λ E:=by rw[hIE];exact ϥ.mpr hEn
 have Hg:yG*(Λ E:ζ)*(∑e:E,‖Y (u e)-Y (v e)‖^2)<=
   (∑e:E,(Y (u e)-Y (v e)).ofLp e.val)^2:=
  ma (λe:E=>a e.val) (λe:E=>‖Y (u e)-Y (v e)‖^2)
   yA.le ha0.le (λe=>xx e.val) (λe=>DR e.val e.property)
   (λe=>(xA (u e) (v e)).trans (Cj e.val e.property)) had
 obtain ⟨ha1,S,δ,hδ,hSE,hS2,hSc,yh,xI⟩:=lN X Y u v
  (λe:E=>e.val) ž hI ha0 he he1 yA
  (λe=>⟨xx e.val,DR e.val e.property⟩) Hg xA
 have hS:S.Nonempty:=ϥ.mp (by omega)
 have IN:(0:ζ)<S.card:=by exact_mod_cast (by omega:0<S.card)
 have xu:yG*N'/C<=(S.card:ζ):=by
  apply (ϩ hC).mpr
  dsimp [C]
  rw [<-ņ]
  apply (Ä (ę he)).mpr
  rw [hIE]at hSc
  change ε^2*yG*N'<=_ at hSc
  nlinarith only[hSc]
 have zQ:(S.card:ζ)<=2*N':=by
  have hh:=ϛ hSE
  have h1:=card_union_le (ξ.image u) (ξ.image v)
  have h2:=Ť (f:=u) (s:=ξ)
  have h3:=Ť (f:=v) (s:=ξ)
  simp only[á,hIE]at h2 h3
  have hSc:S.card<=2*E.card:=by omega
  dsimp [N'];exact_mod_cast hSc
 rw[hIE]at yh
 change (S.card:ζ)*δ=yG^ε*c₁*N'/C at yh
 obtain ⟨Bo,Ea,za,zm,xO⟩:=ἀ.yQ.wu
  hs has ha1 he (by linarith:ε<=1/2) hC hN hN' DD yA yP IN hδ
  xJ yy xu zQ yh xF hR
 let P:=T.biUnion (λt=>t.filter (λw=>∃e∈F t,G.Ἃ e=w∨G.Ἄ e=w))
 have hP:∀w∈P,∃t∈T,w∈t∧∃e∈H.ab G t,
   (G.Ἃ e=w∨G.Ἄ e=w)∧af (X (G.Ἃ e)) (X (G.Ἄ e))<=c₂:=by
  intro w hw
  obtain ⟨t,ht,hw⟩:=ϓ.mp hw
  obtain ⟨hwt,e,he,hew⟩:=π.mp hw
  exact ⟨t,ht,hwt,e,hF t ht he,hew,Ac t ht e he⟩
 have Hu:∀e∈E,∃w∈P,(G.Ἃ e=w∨G.Ἄ e=w):=by
  intro e he
  obtain ⟨t,ht,het⟩:=ϓ.mp he
  have hc:=(π.mp (hF t ht het)).2
  rcases hc with hc| hc
  ·exact ⟨G.Ἃ e,ϓ.mpr ⟨t,ht,π.mpr ⟨hc.1,e,het,Θ rfl⟩⟩,Θ rfl⟩
  ·exact ⟨G.Ἄ e,ϓ.mpr ⟨t,ht,π.mpr ⟨hc.1,e,het,Γ rfl⟩⟩,Γ rfl⟩
 have xw:∀w∈S,∃p∈P,af (X w) (X p)<=c₂:=by
  intro w hw
  rcases ώ.mp (hSE hw)with hw| hw
  ·obtain ⟨e,he,rfl⟩:=Ε.mp hw
   obtain ⟨p,hp,hp'⟩:=Hu e.val e.property
   refine ⟨p,hp,?_⟩
   rcases hp' with hp'| hp'
   ·simpa[u,hp',bH] using yP.le
   ·simpa[u,d,hp'] using Cj e.val e.property
  ·obtain ⟨e,he,rfl⟩:=Ε.mp hw
   obtain ⟨p,hp,hp'⟩:=Hu e.val e.property
   refine ⟨p,hp,?_⟩
   rcases hp' with hp'| hp'
   ·simpa[v,d,hp',cp] using Cj e.val e.property
   ·simpa[v,hp',bH] using yP.le
 have IV:∑t∈T,((H.ab G t).card:ζ)=N:=rfl
 have hη:0<=s^(1+2*ε):=(ϳ hs _).le
 obtain hcomp| IJ:=oP T S P hS hT xp xM hδ yP hη
  xI xw hP Bo Ea
 ·obtain ⟨B,hB⟩:=hcomp
  refine Θ ⟨δ,6*ϑ δ (2*c₂),B,za,?_,xO.trans hB⟩
  change 6*ϑ δ (2*c₂)<=12*c₁/s
  calc
   _<=6*(2*c₁/s):=Β zm (by norm_num)
   _=12*c₁/s:=by ring
 ·obtain ⟨B,hBD,hBT,hB⟩:=IJ
  refine Γ ⟨B,hBT,?_,?_,xO.trans hB⟩
  ·rw[hBD]
   exact za.trans (ϰ _ _)
  ·rw[hBD]
   have hh:0<=c₁/s:=by positivity
   calc
    ϑ δ (2*c₂)<=2*c₁/s:=zm
    _<=12*c₁/s:=by rw[ņ,ņ];linarith only[hh]
end ἀ.ἅ.ἄ
namespace ἀ.xK
open Finset
open scoped Classical
lemma nL {x:ζ} (hx:0<x):
  2^(⌊Ι 2 x⌋:ζ)<=x∧x<2*2^(⌊Ι 2 x⌋:ζ):=by
 have h1:=(Td (by norm_num) hx).mp (Xq (Ι 2 x))
 have h2:=(PZ (by norm_num) hx).mp (Uj (Ι 2 x))
 rw [æ (by norm_num),Rp]at h2
 constructor
 ·exact h1
 ·nlinarith only[h2]
lemma oB {x y:ζ} (hx:0<x) (hxy:x<=y):
  ⌊Ι 2 x⌋<=⌊Ι 2 y⌋:=
 Int.floor_mono (Qs (by norm_num) hx hxy)
lemma nK {x y K:ζ} {L:ℕ}
  (hx:0<x) (hxy:x<=y) (hK:y<=K*x)
  (hL:Ι 2 K+1<L):
  0<=⌊Ι 2 y⌋-⌊Ι 2 x⌋∧
   ⌊Ι 2 y⌋-⌊Ι 2 x⌋<L:=by
 have hy:0<y:=hx.trans_le hxy
 have hK0:0<K:=by nlinarith only[hK,hy,hx]
 have Gy:Ι 2 y<=Ι 2 K+Ι 2 x:=by
  rw[<-Xd hK0.ne' hx.ne']
  exact Qs (by norm_num) hy hK
 constructor
 ·exact Ì.mpr (oB hx hxy)
 ·have h1:=Xq (Ι 2 y)
  have h2:=Uj (Ι 2 x)
  have hh:((⌊Ι 2 y⌋-⌊Ι 2 x⌋:ℤ):ζ)<L:=by
   push_cast
   linarith only[h1,h2,Gy,hL]
  exact_mod_cast hh
lemma uC {I:Type uI2} {A:Type uA} {B:Type uB} [ο I] [ο A] [σ B]
  [ο B] [è B]
  (T:ν I) (a:I ->A) (b:I ->B) (w:I ->ζ):
  ∃choice:A ->B,
   (∑i∈T,w i)/(Λ B:ζ)<=
    ∑i∈T.filter (λi=>b i=choice (a i)),w i:=by
 have hB:(0:ζ)<Λ B:=by exact_mod_cast OA (α:=B)
 have hex:∀x:A,∃y:B,
   (∑i∈T.filter (λi=>a i=x),w i)/(Λ B:ζ)<=
    ∑i∈(T.filter (λi=>a i=x)).filter (λi=>b i=y),w i:=by
  intro x
  obtain ⟨y,hy,xO⟩:=On
   (s:=T.filter (λi=>a i=x)) (t:=ξ) (f:=b) (w:=w)
   (λ_ _=>Α _) Sy
   (b:=(∑i∈T.filter (λi=>a i=x),w i)/(Λ B:ζ)) (by
    simp only[á,Ò]
    exact (VQ _ hB.ne').le)
  exact ⟨y,xO⟩
 choose choice zC using hex
 refine ⟨choice,?_⟩
 have hs:=Ο (s:=T.image a) (λx hx=>zC x)
 rw [<-ī]at hs
 have zZ:(∑x∈T.image a,∑i∈T.filter (λi=>a i=x),w i)=∑i∈T,w i:=by
  exact PX (λi hi=>Qn a hi) w
 rw[zZ]at hs
 have Ah:(∑x∈T.image a,∑i∈(T.filter (λi=>a i=x)).filter
   (λi=>b i=choice x),w i)=∑i∈T.filter (λi=>b i=choice (a i)),w i:=by
  simp only[Ã]
  rw [ü]
  apply Ρ rfl
  intro i hi
  rw [QV (a i)]
  ·simp
  ·intro x hx hne
   simp [Ϲ hne]
  ·intro hnot
   exact (hnot (Qn a hi)).elim
 rw[Ah]at hs
 exact hs
lemma sK {H:ℕ} (_hH:0<H) {n n':ℤ}
  (hlt:n'<n) (EE:n'%H=n%H):n'<=n-H:=by
 have hd:(H:ℤ)∣n-n':=Int.ModEq.dvd EE
 have hh:=Int.le_of_dvd (ÿ.mpr hlt) hd
 omega
lemma rA {s ρ:ζ} {H:ℕ} {n n':ℤ}
  (hs:0<s) (hρ:0<ρ)
  (hH:Ι 2 (24/(ρ*s^2))<H)
  (JN:n'<=n-H):24*2^(n':ζ)/s<ρ*s*2^(n:ζ):=by
 have hpow:24/(ρ*s^2)<(2:ζ)^(H:ζ):=
  (PZ (by norm_num) (by positivity)).mp hH
 have GK:(n':ζ)+(H:ζ)<=(n:ζ):=by exact_mod_cast (by omega:n'+H<=n)
 have hle:(2:ζ)^(n':ζ)*(2:ζ)^(H:ζ)<=(2:ζ)^(n:ζ):=by
  rw[<-æ (by norm_num)]
  exact QI (by norm_num) GK
 have hp:=ϳ (by norm_num:(0:ζ)<2) (n':ζ)
 have hh:=(Rs (show 0<ρ*s^2 by positivity)).mp hpow
 have hm:=TW hh hp
 have hm':=Υ hle (show 0<=ρ*s^2 by positivity)
 apply (Rs hs).mpr
 nlinarith only[hm,hm']
end ἀ.xK
end ἁ
namespace ἁ
universe uJ uJ2 uJ3
open scoped Classical
open Matrix
namespace ἀ.ἅ
open Finset _root_.ἁ.ἀ.ἂ ἂ.ἃ
open scoped Classical
structure cQ {n h:ℕ} (X:κ n ->κ h ->ζ)where
 Ἅ:ζ
 eT:ζ
 family:cx X Ἅ eT
namespace cQ
variable {n m h:ℕ} {G:ἅ n m} {X:κ n ->κ h ->ζ}
def Ἇ (F:cQ X):ζ:=F.Ἅ*(∑D∈F.family.mf,(D.card:ζ))
lemma lS {k:ℕ} (hk:G.aC k) (hX:∀v,binary (X v))
  {q:ℕ} (F:κ q ->cQ X)
  (yo:∀i j:κ q,i.val+1=j.val ->(F j).eT<=(F i).Ἅ/12):
  (k:ζ)/4*(∑i,(F i).Ἇ)<=∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 by_cases hq:q=0
 ·subst q
  simp only[Finset.univ_eq_empty,Sd,Í]
  exact Ϡ (λe _=>dR _ _)
 ·have hq':0<q:=Qj hq
  let ind:ℕ ->κ q:=λi=>⟨i%q,Nat.mod_lt _ hq'⟩
  have hh:=oc G hk X hX q
   (λi=>(F (ind i)).Ἅ) (λi=>(F (ind i)).eT)
   (λi=>(F (ind i)).family) (by
    intro i hi
    apply yo
    simp only[ind,Tt hi,Tt (show i<q by omega)])
  have he:(∑i:κ q,(F i).Ἇ)=∑i∈í q,(F (ind i)).Ἇ:=by
   rw[<-Fin.sum_univ_eq_sum_range]
   apply Ρ rfl
   intro i hi
   have EI:ind i.val=i:=by apply Xo;exact Tt i.isLt
   rw [EI]
  rw[he]
  exact hh
lemma kj {J:Type uJ} [Wm J] {k:ℕ} (hk:G.aC k) (hX:∀v,binary (X v))
  (S:ν J) (F:S ->cQ X)
  (xW:∀i j:S,j.val< i.val ->(F j).eT<=(F i).Ἅ/12):
  (k:ζ)/4*(∑i,(F i).Ἇ)<=∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 let e:=S.orderIsoOfFin rfl
 let f:κ S.card≃S:=Fin.revPerm.trans e.toEquiv
 have hh:=lS hk hX (λi=>F (f i)) (by
  intro i j hij
  apply xW
  change (e j.rev).val<(e i.rev).val
  exact e.strictMono (WQ.mpr (show i<j by omega)))
 rw[f.sum_comp (λi=>(F i).Ἇ)]at hh
 exact hh
end cQ
namespace ἄ
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m} {X:κ n ->κ h ->ζ}
namespace ABag
variable {δ η η':ζ}
def weaken (A:H.ABag G X δ η) (hη:η'<=η):H.ABag G X δ η':=
 {A with assignment:=(Υ hη (Ψ _)).trans A.assignment}
end ABag
namespace ἑ
variable {η η':ζ}
def weaken (F:ἑ H G X η) (hη:η'<=η):ἑ H G X η' where
 Ἅ:=F.Ἅ
 positive:=F.positive
 count:=F.count
 bag:=λi=>(F.bag i).weaken hη
 cU:=F.cU
 separated:=F.separated
end ἑ
namespace xH
variable {η q ρ:ζ}
lemma xb (L:ύ (ἑ H G X η)):Ἇ L=(L.map ἑ.Ἇ).sum:=by
 induction L with
 | nil=>rfl
 | cons F L ih=>simpa only[Ἇ,UY,WZ] using Ν (F.Ἇ+·) ih
lemma mQ (hρ:0<=ρ) (L:ύ (ἑ H G X η))
  (hL:L.Pairwise (λF F'=>F'.Ἅ<=ρ*F.Ἅ)):fu ρ L:=by
 induction L with
 | nil=>trivial
 | cons F L ih=>
  refine ⟨?_,ih (Qi.mp hL).2⟩
  cases L with
  | nil=>exact ϐ hρ F.positive.le
  | cons F' L=>exact (Qi.mp hL).1 F' (by simp)
lemma uM (L:ύ (ἑ H G X (6144/q)))
  (hL:∀F∈L,F.dV ρ):vM ρ L:=by
 induction L with
 | nil=>trivial
 | cons F L ih=>exact ⟨hL F (by simp),ih (λF' hF'=>hL F' (by simp[hF']))⟩
lemma qJ (L:ύ (ἑ H G X (6144/q)))
  (hL:L.Pairwise (λF F'=>ϊ F.bd F'.bd))
  (E:ν (ν (κ n))) (hE:∀F∈L,ϊ E F.bd):wK E L:=by
 induction L generalizing E with
 | nil=>trivial
 | cons F L ih=>
  refine ⟨hE F (by simp),ih (Qi.mp hL).2 _ ?_⟩
  intro F' hF'
  exact RM.mpr ⟨hE F' (by simp[hF']),(Qi.mp hL).1 F' hF'⟩
lemma lS (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hρ:0<ρ) (xv:ρ<=1/1536)
  {r:ℕ} (F:κ r ->ἑ H G X (6144/q))
  (xW:∀i j,i<j ->(F j).Ἅ<=ρ*(F i).Ἅ)
  (hR:∀i,(F i).dV ρ)
  (xE:∀i j,i<j ->ϊ (F i).bd (F j).bd):
  (q/8192)*(∑i,(F i).Ἇ)<=∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 have hh:=um hX hq xo hρ xv (List.ofFn F)
  (mQ hρ.le _ (Vi.mpr xW))
  (uM _ (by
   intro A hA
   obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hA
   exact hR i))
  (qJ _ (Vi.mpr xE) ∅ (by simp))
 rw[xb,List.map_ofFn,List.sum_ofFn]at hh
 exact hh
lemma kj {J:Type uJ2} [Wm J] (hX:∀v,binary (X v)) (hq:0<q)
  (xo:H.ak G q) (hρ:0<ρ) (xv:ρ<=1/1536)
  (S:ν J) (F:S ->ἑ H G X (6144/q))
  (xW:∀i j:S,j.val< i.val ->(F j).Ἅ<=ρ*(F i).Ἅ)
  (hR:∀i,(F i).dV ρ)
  (xE:∀i j:S,i≠j ->ϊ (F i).bd (F j).bd):
  (q/8192)*(∑i,(F i).Ἇ)<=∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 let e:=S.orderIsoOfFin rfl
 let f:κ S.card≃S:=Fin.revPerm.trans e.toEquiv
 have hh:=lS hX hq xo hρ xv (λi=>F (f i)) (by
  intro i j hij
  apply xW
  change (e j.rev).val<(e i.rev).val
  exact e.strictMono (WQ.mpr hij))
  (λi=>hR (f i)) (λi j hij=>xE _ _ (f.injective.ne hij.ne))
 rw[f.sum_comp (λi=>(F i).Ἇ)]at hh
 exact hh
end xH
end ἄ
end ἀ.ἅ
namespace ἀ.ἅ.ἄ
open Finset _root_.ἁ.ἀ.ἂ ἂ.ἃ
open scoped Classical
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m} {X:κ n ->κ h ->ζ}
abbrev aR (H:ἄ n) (G:ἅ n m) (X:κ n ->κ h ->ζ) (η:ζ):=
 Sum (cQ X) (ἑ H G X η)
namespace aR
variable {η:ζ}
def Ἅ:aR H G X η ->ζ
 | .inl F=>F.Ἅ
 | .inr F=>F.Ἅ
def upper:aR H G X η ->ζ
 | .inl F=>F.eT
 | .inr F=>F.Ἅ
def Ἇ:aR H G X η ->ζ
 | .inl F=>F.Ἇ
 | .inr F=>F.Ἇ
def bd:aR H G X η ->ν (ν (κ n))
 | .inl _=>∅
 | .inr F=>F.bd
def wJ {q:ζ} (F:aR H G X (6144/q)) (ρ:ζ):Prop:=
 match F with
 | .inl _=>XI
 | .inr F=>F.dV ρ
lemma vZ (F:aR H G X η):0<=F.Ἇ:=by
 cases F with
 | inl F=>exact ϐ F.family.Ἂ.le (Ϡ (λD _=>Ψ _))
 | inr F=>exact ϐ (Ϡ (λi _=>Ψ _)) F.positive.le
lemma vW {J:Type uJ3} [Wm J] {q:ℕ}
  (hq:0<q) (hk:G.aC q) (hX:∀v,binary (X v))
  (xo:H.ak G q) {ρ:ζ} (hρ:0<ρ) (xv:ρ<=1/1536)
  (S:ν J) (F:S ->aR H G X (6144/q))
  (xW:∀i j:S,j.val< i.val ->(F j).upper<=ρ*(F i).Ἅ)
  (hR:∀i,(F i).wJ ρ)
  (xE:∀i j:S,i≠j ->ϊ (F i).bd (F j).bd):
  ((q:ζ)/8192)*(∑i,(F i).Ἇ)<=2*∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 let C:ν S:=ξ.filter (λi=>∃P,F i=Ď P)
 let A:ν S:=ξ\C
 have GN:∀i:C,∃P,F i.val=Ď P:=λi=>(π.mp i.property).2
 have GO:∀i:A,∃P,F i.val=ď P:=by
  intro i
  cases hh:F i.val with
  | inl P=>
   have hi:i.val∉C:=(Φ.mp i.property).2
   exact (hi (π.mpr ⟨Α _,⟨P,hh⟩⟩)).elim
  | inr P=>exact ⟨P,rfl⟩
 let FC:C ->cQ X:=λi=>Ox (GN i)
 let FA:A ->ἑ H G X (6144/q):=λi=>Ox (GO i)
 have hFC:∀i:C,F i.val=Ď (FC i):=λi=>ż (GN i)
 have hFA:∀i:A,F i.val=ď (FA i):=λi=>ż (GO i)
 have hC:=cQ.kj hk hX C FC (by
  intro i j hij
  have hh:=xW i.val j.val hij
  rw [hFC i,hFC j]at hh
  change (FC j).eT<=ρ*(FC i).Ἅ at hh
  have hr:ρ<=1/12:=xv.trans (by norm_num)
  have hm:=Υ hr (FC i).family.Ἂ.le
  exact hh.trans (by nlinarith only[hm]))
 have hA:=xH.kj hX (show (0:ζ)<q by exact_mod_cast hq)
  xo hρ xv A FA (by
   intro i j hij
   have hh:=xW i.val j.val hij
   rw [hFA i,hFA j]at hh
   exact hh)
  (by intro i;have hh:=hR i.val;rw[hFA i]at hh;exact hh)
  (by
   intro i j hij
   have hh:=xE i.val j.val (ž.ne hij)
   rw [hFA i,hFA j]at hh
   exact hh)
 have FZ:(∑i:C,(FC i).Ἇ)=∑i∈C,(F i).Ἇ:=by
  rw[<-Ă C (λi=>(F i).Ἇ)]
  apply Ρ rfl
  intro i hi
  rw [hFC i]
  rfl
 have Bs:(∑i:A,(FA i).Ἇ)=∑i∈A,(F i).Ἇ:=by
  rw[<-Ă A (λi=>(F i).Ἇ)]
  apply Ρ rfl
  intro i hi
  rw [hFA i]
  rfl
 rw[FZ]at hC
 rw [Bs]at hA
 have hCn:0<=∑i∈C,(F i).Ἇ:=Ϡ (λi _=>vZ (F i))
 have CF:(q:ζ)/8192<=(q:ζ)/4:=by
  have hh:(0:ζ)<=q:=Ψ _
  linarith
 have hC':=(Υ CF hCn).trans hC
 have he:(∑i∈A,(F i).Ἇ)+(∑i∈C,(F i).Ἇ)=∑i:S,(F i).Ἇ:=
  sum_sdiff (ô C)
 rw[<-he,Ŏ]
 linarith only[hA,hC']
end aR
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ ἀ.ἂ.ἃ
open scoped Classical
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
namespace aR
lemma vT {q:ℕ} (hq:0<q) (hk:G.aC q)
  (hX:∀v,binary (X v)) (xo:H.ak G q)
  {ρ s:ζ} (hρ:0<ρ) (xv:ρ<=1/1536) (hs:0<s)
  {R:ℕ} (hR:0<R) (yC:Ι 2 (24/(ρ*s^2))<R)
  (S:ν ℤ) (F:S ->aR H G X (6144/q))
  (yU:∀i:S,s*2^(i.val:ζ)<=(F i).Ἅ)
  (Ej:∀i:S,(F i).upper<=24*2^(i.val:ζ)/s)
  (xy:∀i,(F i).wJ ρ)
  (xE:∀i j:S,i≠j ->ϊ (F i).bd (F j).bd):
  ((q:ζ)/8192)*(∑i,(F i).Ἇ)<=
   2*R*(∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e))):=by
 let residue:ℤ ->κ R:=λi=>⟨(i%R).toNat,by
  have hn:=TZ i (show (R:ℤ)≠0 by omega)
  have hh:=Int.emod_lt_of_pos i (show (0:ℤ)<R by omega)
  omega⟩
 let C:κ R ->ν S:=λr=>ξ.filter (λi=>residue i.val=r)
 have hbound:∀r:κ R,((q:ζ)/8192)*(∑i∈C r,(F i).Ἇ)<=
   2*∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
  intro r
  have hh:=vW hq hk hX xo hρ xv (C r) (λi=>F i.val) (by
   intro i j hij
   have hi:=(π.mp i.property).2
   have hj:=(π.mp j.property).2
   have EE:j.val.val%R=i.val.val%R:=by
    have he:=Ν Fin.val (hj.trans hi.symm)
    dsimp [residue]at he
    have hn1:=TZ i.val.val (show (R:ℤ)≠0 by omega)
    have hn2:=TZ j.val.val (show (R:ℤ)≠0 by omega)
    omega
   have xI:=xK.rA hs hρ yC
    (xK.sK hR hij EE)
   exact (Ej j.val).trans (xI.le.trans (by simpa only[ϡ] using Β (yU i.val) hρ.le)))
   (λi=>xy i.val)
   (λi j hij=>xE i.val j.val (ž.ne hij))
  rw[<-Ă (C r) (λi=>(F i).Ἇ)]
  exact hh
 have hh:=Ο (s:=ξ) (λr (_:r∈ξ)=>hbound r)
 rw [<-ϙ]at hh
 have he:(∑r:κ R,∑i∈C r,(F i).Ἇ)=∑i:S,(F i).Ἇ:=by
  exact PX (λ_ _=>Α _) (λi=>(F i).Ἇ)
 rw[he]at hh
 simpa only[Ç,á,ß,Ò,ϡ,Rt] using hh
end aR
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ ἀ.ἂ.ἃ
open scoped Classical
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
lemma uc (T:ν (ν (κ n))) (F:ν (κ n) ->ν (κ m))
  (Y:κ n ->ϟ ζ (κ m))
  (DB:T.Nonempty) (hT:T⊆H.nodes) (xp:∀t∈T,t≠ξ)
  (hF:∀t∈T,F t⊆H.ab G t) (hFn:∀t∈T,(F t).Nonempty)
  {α γ ε c₁ c₂:ζ} (hα:0<α) (hγ:0<γ)
  (he:0<ε) (he1:ε<1/3) (yA:0<c₁) (yP:0<c₂)
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v))
  (xx:∀e,0<=(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)
  (yf:∀t∈T,∀e∈F t,c₁<=((Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2)
  (xN:∀t∈T,∀e∈F t,((Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2<=4*c₁)
  (AO:∀t∈T,∀e∈F t,c₂/4<=af (X (G.Ἃ e)) (X (G.Ἄ e)))
  (Ac:∀t∈T,∀e∈F t,af (X (G.Ἃ e)) (X (G.Ἄ e))<=c₂)
  (ya:∀t∈T,α*((H.ab G t).card:ζ)*
   (∑e∈H.ab G t,af (X (G.Ἃ e)) (X (G.Ἄ e)))<=
   (∑e∈H.ab G t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2)
  (zs:∀t∈T,γ*(∑e∈H.ab G t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2<=
   (∑e∈F t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2)
  (xF:(α*γ/32)^ε<=1/(1728*(1024/ε^2)))
  {q:ℕ} {ρ:ζ}
  (xR:(6144:ζ)/q<=(α*γ/32)^(1+2*ε))
  (xy:∀t∈T,(q:ζ)*ρ*((G.cut ξ t).card:ζ)<=(H.ab G t).card):
  let s:=α*γ/32
  let R:=∑t∈T,(∑e∈F t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2/
   ((H.ab G t).card:ζ)
  ∃B:aR H G X (6144/q),B.bd⊆T∧B.wJ ρ∧
   s*c₁<=B.Ἅ∧B.upper<=12*c₁/s∧s^ε*R/(6912*(1024/ε^2))<=B.Ἇ:=by
 obtain hC| hA:=pI T F Y DB hT xp hF hFn hα hγ he he1 yA yP
  xA xx yf xN AO Ac ya zs xF
 ·obtain ⟨δ,Δ,B,hl,hu,hg⟩:=hC
  exact ⟨.inl ⟨δ,Δ,B⟩,ł _,trivial,hl,hu,hg⟩
 ·obtain ⟨B,hBT,hl,hu,hg⟩:=hA
  refine ⟨.inr (B.weaken xR),hBT,?_,hl,hu,hg⟩
  intro i
  apply xy
  apply hBT
  exact Ε.mpr ⟨i,Α _,rfl⟩
end ἀ.ἅ.ἄ
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ ἀ.ἂ.ἃ
open scoped Classical
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
lemma lb {q L R:ℕ} (hq:0<q) (hL:0<L) (hR:0<R)
  (hk:G.aC q) (hX:∀v,binary (X v))
  (xo:H.ak G q)
  (T:ν (ν (κ n))) (F:ν (κ n) ->ν (κ m))
  (idx:ν (κ n) ->ℤ) (off:ν (κ n) ->κ L)
  (Y:κ n ->ϟ ζ (κ m))
  (hT:T⊆H.nodes) (xp:∀t∈T,t≠ξ)
  (hF:∀t∈T,F t⊆H.ab G t) (hFn:∀t∈T,(F t).Nonempty)
  {α γ ε ρ:ζ} (hα:0<α) (hγ:0<γ) (he:0<ε) (he1:ε<1/3)
  (hρ:0<ρ) (xv:ρ<=1/1536)
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v))
  (xx:∀e,0<=(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)
  (yf:∀t∈T,∀e∈F t,2^(idx t:ζ)<=((Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2)
  (xN:∀t∈T,∀e∈F t,((Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2<=4*2^(idx t:ζ))
  (AO:∀t∈T,∀e∈F t,2^((idx t:ζ)+(off t).val)<=af (X (G.Ἃ e)) (X (G.Ἄ e)))
  (Ac:∀t∈T,∀e∈F t,af (X (G.Ἃ e)) (X (G.Ἄ e))<=4*2^((idx t:ζ)+(off t).val))
  (ya:∀t∈T,α*((H.ab G t).card:ζ)*
   (∑e∈H.ab G t,af (X (G.Ἃ e)) (X (G.Ἄ e)))<=
   (∑e∈H.ab G t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2)
  (zs:∀t∈T,γ*(∑e∈H.ab G t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2<=
   (∑e∈F t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2)
  (xF:(α*γ/32)^ε<=1/(1728*(1024/ε^2)))
  (xR:(6144:ζ)/q<=(α*γ/32)^(1+2*ε))
  (xy:∀t∈T,(q:ζ)*ρ*((G.cut ξ t).card:ζ)<=(H.ab G t).card)
  (yC:Ι 2 (24/(ρ*(α*γ/32)^2))<R):
  let s:=α*γ/32
  let W:=∑t∈T,(∑e∈F t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2/
   ((H.ab G t).card:ζ)
  ((q:ζ)/8192)*(s^ε/(6912*(1024/ε^2)))*(W/(L:ζ))<=
   2*R*(∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e))):=by
 let:NeZero L:=⟨VF hL⟩
 let s:=α*γ/32
 let w:ν (κ n) ->ζ:=λt=>
  (∑e∈F t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2/((H.ab G t).card:ζ)
 let c:=s^ε/(6912*(1024/ε^2))
 have hs:0<s:=by dsimp[s];positivity
 have hc:0<=c:=by dsimp[c];positivity
 obtain ⟨choice,zC⟩:=xK.uC T idx off w
 simp only[ß]at zC
 let U:=T.filter (λt=>off t=choice (idx t))
 let S:=U.image idx
 let B:S ->ν (ν (κ n)):=λi=>U.filter (λt=>idx t=i.val)
 have hBT:∀i:S,B i⊆T:=λi=>(ϕ _ _).trans (ϕ _ _)
 have hBn:∀i:S,(B i).Nonempty:=by
  intro i
  obtain ⟨t,ht,heq⟩:=Ε.mp i.property
  exact ⟨t,π.mpr ⟨ht,heq⟩⟩
 have hi:∀i:S,∀t∈B i,idx t=i.val:=λi t ht=>(π.mp ht).2
 have Df:∀i:S,∀t∈B i,off t=choice i.val:=by
  intro i t ht
  have hh:=(π.mp (π.mp ht).1).2
  change off t=choice (idx t)at hh
  rw [hi i t ht]at hh
  exact hh
 have hex:∀i:S,∃P:aR H G X (6144/q),
   P.bd⊆B i∧P.wJ ρ∧s*2^(i.val:ζ)<=P.Ἅ∧
   P.upper<=12*2^(i.val:ζ)/s∧c*(∑t∈B i,w t)<=P.Ἇ:=by
  intro i
  have hp1:(0:ζ)<2^(i.val:ζ):=ϳ (by norm_num) _
  have hp2:(0:ζ)<4*2^((i.val:ζ)+(choice i.val).val):=by positivity
  obtain ⟨P,hP⟩:=uc (B i) F Y (hBn i) ((hBT i).trans hT)
   (λt ht=>xp t (hBT i ht)) (λt ht=>hF t (hBT i ht))
   (λt ht=>hFn t (hBT i ht)) hα hγ he he1 hp1 hp2 xA xx
   (by intro t ht e he;simpa only[hi i t ht] using yf t (hBT i ht) e he)
   (by intro t ht e he;simpa only[hi i t ht] using xN t (hBT i ht) e he)
   (by
    intro t ht e he
    have hh:=AO t (hBT i ht) e he
    rw [hi i t ht,Df i t ht]at hh
    simpa only[TV _ (by norm_num:(4:ζ)≠0)] using hh)
   (by intro t ht e he;simpa only[hi i t ht,Df i t ht] using Ac t (hBT i ht) e he)
   (λt ht=>ya t (hBT i ht)) (λt ht=>zs t (hBT i ht)) xF xR
   (λt ht=>xy t (hBT i ht))
  refine ⟨P,hP.1,hP.2.1,hP.2.2.1,hP.2.2.2.1,?_⟩
  simpa only[c,w,ź] using hP.2.2.2.2
 let P:S ->aR H G X (6144/q):=λi=>Ox (hex i)
 have hP:=λi=>ż (hex i)
 have hbound:=aR.vT hq hk hX xo hρ xv hs hR yC S P
  (λi=>(hP i).2.2.1)
  (by
   intro i
   apply (hP i).2.2.2.1.trans
   apply Œ _ hs.le
   exact Υ (by norm_num:(12:ζ)<=24) (ð (by norm_num) _))
  (λi=>(hP i).2.1)
  (by
   intro i j hij
   apply Ϗ.mpr
   intro t hti htj
   have he:=(hi i t ((hP i).1 hti)).symm.trans (hi j t ((hP j).1 htj))
   exact hij (ñ he))
 have zr:(∑i:S,∑t∈B i,w t)=∑t∈U,w t:=by
  rw[Ă S (λi=>∑t∈U.filter (λt=>idx t=i),w t)]
  exact PX (λt ht=>Qn idx ht) w
 have hsum:c*(∑t∈U,w t)<=∑i:S,(P i).Ἇ:=by
  have hh:=Ο (s:=ξ) (λi (_:i∈ξ)=>(hP i).2.2.2.2)
  rw [<-ϙ,zr]at hh
  exact hh
 have xO:=(Β zC hc).trans hsum
 have hq0:0<=(q:ζ)/8192:=by positivity
 have hh:=(Β xO hq0).trans hbound
 simpa only[ϡ] using hh
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
universe uE uE2 uE3 uE4
open scoped Classical
open Matrix
namespace ἀ.xT
open Finset
open scoped Classical
variable {E:Type uE} [ο E]
omit [ο E]in
lemma jy (S:ν E) (a:E ->ζ):
  (∑e∈S,a e)^2<=(S.card:ζ)*(∑e∈S,(a e)^2):=by
 simpa using ŵ S (λ_=>(1:ζ)) a
lemma sD (S:ν E) (a d:E ->ζ) {α:ζ}
  (hα:0<α) (_hα1:α<=1) (hS:S.Nonempty)
  (ha:∀e∈S,0<=a e) (hsq:∀e∈S,(a e)^2<=d e)
  (xB:0<∑e∈S,a e)
  (ya:α*(S.card:ζ)*(∑e∈S,d e)<=(∑e∈S,a e)^2):
  let μ:=(∑e∈S,a e)/(S.card:ζ)
  ∃R:ν E,R⊆S∧
   (∑e∈S,a e)/2<=∑e∈R,a e∧
   ∀e∈R,μ^2/16<=(a e)^2∧(a e)^2<=d e∧d e<=16*μ^2/α^2:=by
 let M:ζ:=S.card
 let A:ζ:=∑e∈S,a e
 let μ:=A/M
 have hM:0<M:=by dsimp[M];exact_mod_cast ϥ.mpr hS
 have hA:0<A:=xB
 have hμ:0<μ:=ã hA hM
 have HO:μ*M=A:=Ĥ _ hM.ne'
 have DV:α*(∑e∈S,d e)<=M*μ^2:=by
  apply (ē hM).mp
  change α*M*(∑e∈S,d e)<=A^2 at ya
  nlinarith [ϯ (μ*M-A)]
 let L:=S.filter (λe=>a e<μ/4)
 let H:=S.filter (λe=>16*μ^2/α^2<d e)
 let R:=S\(L∪H)
 have hd:∀e∈S,0<=d e:=λe he=>(ϯ _).trans (hsq e he)
 have Jr:(∑e∈L,a e)<=A/4:=by
  calc
   _<=∑_e∈L,μ/4:=Ο (λe he=>(π.mp he).2.le)
   _=(L.card:ζ)*μ/4:=by simp;ring
   _<=M*μ/4:=by
    have hh:(L.card:ζ)<=M:=by
     change (L.card:ζ)<=(S.card:ζ)
     exact_mod_cast ϛ (show L⊆S from ϕ _ _)
    nlinarith
   _=A/4:=by rw[ϣ M,HO]
 have Fq:(H.card:ζ)*(16*μ^2/α^2)<=∑e∈S,d e:=by
  calc
   _=∑_e∈H,16*μ^2/α^2:=by simp
   _<=∑e∈H,d e:=Ο (λe he=>(π.mp he).2.le)
   _<=∑e∈S,d e:=ģ (ϕ _ _) (λe he _=>hd e he)
 have Fr:(H.card:ζ)<=α*M/16:=by
  have hc:=Β Fq hα.le
  have Jw:0<μ^2:=ę hμ
  have heq:α*(H.card:ζ)*(16*μ^2/α^2)=(H.card:ζ)*16*μ^2/α:=by field_simp
  have hh:(H.card:ζ)*16*μ^2/α<=M*μ^2:=by
   calc
    _=α*((H.card:ζ)*(16*μ^2/α^2)):=by rw[<-ϡ,heq]
    _<=α*(∑e∈S,d e):=hc
    _<=M*μ^2:=DV
  have hh':=(ϩ hα).mp hh
  nlinarith
 have JQ:(∑e∈H,a e)^2<=(A/4)^2:=by
  have hcs:=jy H a
  have hs:∑e∈H,(a e)^2<=∑e∈S,d e:=
   (Ο (λe he=>hsq e (π.mp he).1)).trans
    (ģ (ϕ _ _) (λe he _=>hd e he))
  have hD0:0<=∑e∈S,d e:=Ϡ hd
  have hh:=Υ Fr hD0
  have hh':=Β hs (Ψ H.card:(0:ζ)<=_)
  have hb:=Β DV hM.le
  nlinarith [ϯ (μ*M-A)]
 have Js:(∑e∈H,a e)<=A/4:=by nlinarith[Ϡ (s:=H) (λe he=>ha e (π.mp he).1)]
 have hU:L∪H⊆S:=RT (ϕ _ _) (ϕ _ _)
 have hsum:∑e∈S,a e=(∑e∈R,a e)+(∑e∈L∪H,a e):=(sum_sdiff hU).symm
 have hUH:∑e∈L∪H,a e<=(∑e∈L,a e)+(∑e∈H,a e):=by
  have he:=sum_union_inter (s₁:=L) (s₂:=H) (f:=a)
  have hi:0<=∑e∈L∩H,a e:=Ϡ (λe he=>ha e (hU (ĕ _ (ϒ.mp he).1)))
  linarith
 refine ⟨R,à,?_,?_⟩
 ·change A/2<=_
  change A=_ at hsum
  linarith
 ·intro e he
  obtain ⟨heS,heU⟩:=Φ.mp he
  have hle:μ/4<=a e:=É (λhh=>heU (ĕ _ (π.mpr ⟨heS,hh⟩)))
  have hde:d e<=16*μ^2/α^2:=É (λhh=>heU (Ľ _ (π.mpr ⟨heS,hh⟩)))
  exact ⟨by change μ^2/16<=_;nlinarith[ha e heS],hsq e heS,hde⟩
end ἀ.xT
namespace ἀ.xT
open Finset
open scoped Classical
variable {E:Type uE2} [ο E]
def dF (L x:ζ):ℕ:=⌊Ι 2 (x/L)⌋₊
lemma mq {L x:ζ} (hL:0<L) (hx:L<=x):
  (2:ζ)^(dF L x:ζ)*L<=x∧
   x<2*((2:ζ)^(dF L x:ζ)*L):=by
 have xy:1<=x/L:=(Ä hL).mpr (by simpa)
 have hp:0<x/L:=Õ Ū xy
 have hg:0<=Ι 2 (x/L):=Ri (by norm_num) xy
 constructor
 ·exact (Ä hL).mp ((Td (by norm_num) hp).mp (RU hg))
 ·have hh:=(PZ (by norm_num) hp).mp (Um (Ι 2 (x/L)))
  rw [æ (by norm_num),Rp]at hh
  have hh':=(Rs hL).mp hh
  dsimp [dF]
  nlinarith
lemma nT {L U x:ζ} {J:ℕ} (hL:0<L) (hx:L<=x) (hU:x<=U)
  (hJ:Ι 2 (U/L)<J):dF L x<J:=by
 have hr:1<=x/L:=(Ä hL).mpr (by simpa)
 apply (Nat.floor_lt (Ri (by norm_num) hr)).mpr
 exact (Qs (by norm_num) (Õ Ū hr)
  ((Sa hL).mpr hU)).trans_lt hJ
lemma jN {L x y:ζ} (hL:0<L) (hx:L<=x) (hy:L<=y)
  (heq:dF L x=dF L y):x<2*y:=by
 have hh:=(mq hL hx).2
 rw [heq]at hh
 exact hh.trans_le (Β (mq hL hy).1 (by norm_num))
omit [ο E]in
lemma wa (R:ν E) (a b w:E ->ζ) {L U:ζ} {J:ℕ}
  (hL:0<L) (hJ:0<J) (hj:Ι 2 (U/L)<J)
  (ha:∀e∈R,L<=a e∧a e<=U) (hb:∀e∈R,L<=b e∧b e<=U)
  (xB:0<∑e∈R,w e):
  ∃B:ν E,B.Nonempty∧B⊆R∧
   (∑e∈R,w e)/(J:ζ)^2<=∑e∈B,w e∧
   ∀e∈B,∀f∈B,a e<2*a f∧b e<2*b f:=by
 let f:=λe=>(dF L (a e),dF L (b e))
 let T:=(í J)×ˢ(í J)
 have hT:T.Nonempty:=⟨(0,0),RR.mpr ⟨Ĝ.mpr hJ,Ĝ.mpr hJ⟩⟩
 have hf:∀e∈R,f e∈T:=by
  intro e he
  exact RR.mpr ⟨Ĝ.mpr (nT hL (ha e he).1 (ha e he).2 hj),
   Ĝ.mpr (nT hL (hb e he).1 (hb e he).2 hj)⟩
 have hJ0:(0:ζ)<J:=by exact_mod_cast hJ
 obtain ⟨i,hi,xO⟩:=On (w:=w) hf hT
  (b:=(∑e∈R,w e)/(J:ζ)^2) (by
   have hh:(T.card:ζ)=(J:ζ)^2:=by simp[T,ġ]
   rw [Ò,hh,VQ _ (Ğ (ę hJ0))])
 refine ⟨R.filter (λe=>f e=i),?_,ϕ _ _,xO,?_⟩
 ·apply ϥ.mp
  by_contra hh
  have he:(R.filter (λe=>f e=i))=∅:=Vv.mp (by omega)
  rw [he,Sd]at xO
  exact (VS (ã xB (ę hJ0))) xO
 ·intro e he g hg
  obtain ⟨he,hfe⟩:=π.mp he
  obtain ⟨hg,hfg⟩:=π.mp hg
  have heq:=hfe.trans hfg.symm
  exact ⟨jN hL (ha e he).1 (ha g hg).1 (Ν Prod.fst heq),
   jN hL (hb e he).1 (hb g hg).1 (Ν Prod.snd heq)⟩
end ἀ.xT
namespace ἀ.xT
open Finset
open scoped Classical
variable {E:Type uE3} [ο E]
lemma pH (S:ν E) (a d:E ->ζ) {α:ζ}
  (hα:0<α) (zl:α<=1) (hS:S.Nonempty)
  (ha:∀e∈S,0<=a e) (hsq:∀e∈S,(a e)^2<=d e)
  (xB:0<∑e∈S,a e)
  (ya:α*(S.card:ζ)*(∑e∈S,d e)<=(∑e∈S,a e)^2):
  let J:=1+⌈Ι 2 (256/α^2)⌉₊
  ∃B:ν E,B.Nonempty∧B⊆S∧
   (∑e∈S,a e)^2/(4*(J:ζ)^4)<=(∑e∈B,a e)^2∧
   (∀e∈B,0<(a e)^2)∧
   ∀e∈B,∀f∈B,(a e)^2<2*(a f)^2∧d e<2*d f:=by
 let J:=1+⌈Ι 2 (256/α^2)⌉₊
 let A:=∑e∈S,a e
 let μ:=A/(S.card:ζ)
 have hM:(0:ζ)<S.card:=by exact_mod_cast ϥ.mpr hS
 have hμ:0<μ:=ã xB hM
 obtain ⟨R,hRS,Ho,hR⟩:=sD S a d hα zl hS ha hsq xB ya
 have Hp:0<∑e∈R,a e:=by linarith
 have hJ:0<J:=by dsimp[J];omega
 have hJr:(0:ζ)<J:=by exact_mod_cast hJ
 have hj:Ι 2 ((16*μ^2/α^2)/(μ^2/16))<J:=by
  have he:(16*μ^2/α^2)/(μ^2/16)=256/α^2:=by field_simp;ring
  rw [he]
  have hh:=Wn (Ι 2 (256/α^2))
  dsimp [J]
  push_cast
  linarith
 obtain ⟨B,hB,hBR,xO,xy⟩:=wa R (λe=>(a e)^2) d a
  (show 0<μ^2/16 by positivity) hJ hj
  (λe he=>⟨(hR e he).1,(hR e he).2.1.trans (hR e he).2.2⟩)
  (λe he=>⟨(hR e he).1.trans (hR e he).2.1,(hR e he).2.2⟩) Hp
 refine ⟨B,hB,hBR.trans hRS,?_,?_,xy⟩
 ·change A^2/(4*(J:ζ)^4)<=_
  have hbound:A/(2*(J:ζ)^2)<=∑e∈B,a e:=by
   have hh:=Œ Ho (ϯ (J:ζ))
   have he:(A/2)/(J:ζ)^2=A/(2*(J:ζ)^2):=by ring
   change (A/2)/(J:ζ)^2<=_ at hh
   rw [he]at hh
   exact hh.trans xO
  have hA:0<A:=xB
  have Dg:0<=A/(2*(J:ζ)^2):=by positivity
  have hh:=Ú Dg hbound 2
  have he:(A/(2*(J:ζ)^2))^2=A^2/(4*(J:ζ)^4):=by ring
  rw [he]at hh
  exact hh
 ·intro e he
  exact Õ (by positivity:0<μ^2/16) (hR e (hBR he)).1
end ἀ.xT
namespace ἀ.xT
open Finset
open scoped Classical
variable {E:Type uE4} [ο E]
lemma uF (O:ν E) (a d:E ->ζ) {α:ζ}
  (hα:0<α) (zl:α<=1) (hO:O.Nonempty)
  (ha:∀e∈O,0<=a e) (hsq:∀e∈O,(a e)^2<=d e)
  (xB:0<∑e∈O,a e)
  (ya:α*(O.card:ζ)*(∑e∈O,d e)<=(∑e∈O,a e)^2)
  {L:ℕ} (hL:Ι 2 (16/(α*(1/(4*((1+⌈Ι 2 (256/α^2)⌉₊:ℕ):ζ)^4))))+1<L):
  let J:=1+⌈Ι 2 (256/α^2)⌉₊
  let γ:=1/(4*(J:ζ)^4)
  ∃B:ν E,∃idx:ℤ,∃off:κ L,
   B.Nonempty∧B⊆O∧γ*(∑e∈O,a e)^2<=(∑e∈B,a e)^2∧
   (∀e∈B,2^(idx:ζ)<=(a e)^2)∧
   (∀e∈B,(a e)^2<=4*2^(idx:ζ))∧
   (∀e∈B,2^((idx:ζ)+off.val)<=d e)∧
   (∀e∈B,d e<=4*2^((idx:ζ)+off.val)):=by
 let J:=1+⌈Ι 2 (256/α^2)⌉₊
 let γ:=1/(4*(J:ζ)^4)
 have hJ:(0:ζ)<J:=by dsimp[J];positivity
 have hγ:0<γ:=by dsimp[γ];positivity
 obtain ⟨B,hBn,hBO,xO,CK,xy⟩:=pH O a d hα zl hO ha hsq xB ya
 obtain ⟨CR,Ct,Bw⟩:=Tn B (λe=>(a e)^2) hBn
 obtain ⟨f₀,hf₀,Bv⟩:=Tn B d hBn
 let c₁:=(a CR)^2
 let c₂:=d f₀
 have yA:0<c₁:=CK CR Ct
 have AR:c₁<=c₂:=(Bw f₀ hf₀).trans (hsq f₀ (hBO hf₀))
 have yP:0<c₂:=yA.trans_le AR
 have zs:γ*(∑e∈O,a e)^2<=(∑e∈B,a e)^2:=by
  simpa only[γ,WK,inv_mul_eq_div] using xO
 have Dj:∀e∈B,(a e)^2<=4*c₁:=by
  intro e he
  have hh:=(xy e he CR Ct).1.le
  dsimp [c₁]
  nlinarith only[hh,ϯ (a CR)]
 have Ci:∀e∈B,c₂/4<=d e:=by
  intro e he
  have hh:c₂<=d e:=Bv e he
  linarith only[hh,yP]
 have EZ:=zd.oY O B a d hBO hBn hα hγ
  (λe he=>(ϯ (a e)).trans (hsq e he)) Dj Ci ya zs
 have xu:(B.card:ζ)<=O.card:=by exact_mod_cast ϛ hBO
 have Hq:(0:ζ)<O.card:=by exact_mod_cast ϥ.mpr hO
 have xJ:c₂<=(16/(α*γ))*c₁:=by
  have hm:=Β xu (show 0<=16*c₁ by positivity)
  have hh:α*γ*c₂<=16*c₁:=by
   apply (ē Hq).mp
   nlinarith only[EZ,hm]
  calc
   c₂<=16*c₁/(α*γ):=(Ä (å hα hγ)).mpr (by nlinarith only[hh])
   _=(16/(α*γ))*c₁:=by ring
 let i:=⌊Ι 2 c₁⌋
 let j:=⌊Ι 2 c₂⌋
 have Df:=xK.nK yA AR xJ hL
 let o:κ L:=⟨(j-i).toNat,by dsimp[i,j]at*;omega⟩
 have hj:((j:ℤ):ζ)=(i:ζ)+(o.val:ζ):=by
  have hh:(o.val:ℤ)=j-i:=Int.toNat_of_nonneg Df.1
  have hh':=Ν (λx:ℤ=>(x:ζ)) hh
  push_cast at hh'
  linarith only[hh']
 have hi:=xK.nL yA
 have hj':=xK.nL yP
 refine ⟨B,i,o,hBn,hBO,zs,?_,?_,?_,?_⟩
 ·intro e he
  exact hi.1.trans (Bw e he)
 ·intro e he
  have hh:=(xy e he CR Ct).1
  have hh':(a e)^2<2*c₁:=hh
  have hhi:c₁<2*2^(i:ζ):=hi.2
  nlinarith only[hh',hhi]
 ·intro e he
  rw [<-hj]
  exact hj'.1.trans (Bv e he)
 ·intro e he
  rw [<-hj]
  have hh:=(xy e he f₀ hf₀).2
  have hh':d e<2*c₂:=hh
  have hjj:c₂<2*2^(j:ζ):=hj'.2
  nlinarith only[hh',hjj]
end ἀ.xT
namespace ἀ.ἅ.ἄ
open Finset ἀ.ἂ ἀ.ἂ.ἃ
open scoped Classical
variable {n m h:ℕ} {H:ἄ n} {G:ἅ n m}
 {X:κ n ->κ h ->ζ}
def bm (α:ζ):ℕ:=1+⌈Ι 2 (256/α^2)⌉₊
def au (α:ζ):ζ:=1/(4*(bm α:ζ)^4)
lemma dH (α:ζ):0<au α:=by
 dsimp[au,bm]
 positivity
lemma tW (Y:κ n ->ϟ ζ (κ m))
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v)) (e:κ m):
  ((Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2<=af (X (G.Ἃ e)) (X (G.Ἄ e)):=by
 have hh:=Ú (Â _) (PiLp.norm_apply_le (Y (G.Ἃ e)-Y (G.Ἄ e)) e) 2
 have he:((Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2<=‖Y (G.Ἃ e)-Y (G.Ἄ e)‖^2:=by
  simpa only[Ś,WV] using hh
 exact he.trans (xA _ _)
lemma pw {q L R:ℕ} (hq:0<q) (hL:0<L) (hR:0<R)
  (hk:G.aC q) (hX:∀v,binary (X v))
  (xo:H.ak G q)
  (T:ν (ν (κ n))) (Y:κ n ->ϟ ζ (κ m))
  (hT:T⊆H.nodes) (xp:∀t∈T,t≠ξ)
  {α ε ρ:ζ} (hα:0<α) (zl:α<=1) (he:0<ε) (he1:ε<1/3)
  (hρ:0<ρ) (xv:ρ<=1/1536)
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v))
  (xx:∀e,0<=(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)
  (xB:∀t∈T,0<∑e∈H.ab G t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)
  (ya:∀t∈T,α*((H.ab G t).card:ζ)*
   (∑e∈H.ab G t,af (X (G.Ἃ e)) (X (G.Ἄ e)))<=
   (∑e∈H.ab G t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2)
  (xF:(α*au α/32)^ε<=1/(1728*(1024/ε^2)))
  (xR:(6144:ζ)/q<=(α*au α/32)^(1+2*ε))
  (xy:∀t∈T,(q:ζ)*ρ*((G.cut ξ t).card:ζ)<=(H.ab G t).card)
  (zL:Ι 2 (16/(α*au α))+1<L)
  (zK:Ι 2 (24/(ρ*(α*au α/32)^2))<R):
  let γ:=au α
  let s:=α*γ/32
  let N:=∑t∈T,(∑e∈H.ab G t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2/
   ((H.ab G t).card:ζ)
  ((q:ζ)/8192)*(s^ε/(6912*(1024/ε^2)))*(γ*N/(L:ζ))<=
   2*R*(∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e))):=by
 let γ:=au α
 let s:=α*γ/32
 let a:κ m ->ζ:=λe=>(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e
 let d:κ m ->ζ:=λe=>af (X (G.Ἃ e)) (X (G.Ἄ e))
 let O:=H.ab G
 have hγ:0<γ:=dH α
 have hs:0<s:=by dsimp[s];positivity
 have hex:∀t:ν (κ n),∃B:ν (κ m),∃i:ℤ,∃o:κ L,
   t∈T ->B.Nonempty∧B⊆O t∧γ*(∑e∈O t,a e)^2<=(∑e∈B,a e)^2∧
   (∀e∈B,2^(i:ζ)<=(a e)^2)∧
   (∀e∈B,(a e)^2<=4*2^(i:ζ))∧
   (∀e∈B,2^((i:ζ)+o.val)<=d e)∧
   (∀e∈B,d e<=4*2^((i:ζ)+o.val)):=by
  intro t
  by_cases ht:t∈T
  ·have hOn:(O t).Nonempty:=by
    by_contra hh
    have heq:O t=∅:=MU.mp hh
    have hp:=xB t ht
    change 0<∑e∈O t,a e at hp
    simp only[heq,Sd,VM]at hp
   obtain ⟨B,i,o,hB⟩:=xT.uF (O t) a d hα zl hOn
    (λe _=>xx e) (λe _=>tW Y xA e) (xB t ht) (ya t ht) zL
   exact ⟨B,i,o,λ_=>hB⟩
  ·exact ⟨∅,0,⟨0,hL⟩,λhh=>(ht hh).elim⟩
 choose F idx off hf using hex
 have hh:=lb hq hL hR hk hX xo T F idx off Y hT xp
  (λt ht=>(hf t ht).2.1) (λt ht=>(hf t ht).1) hα hγ he he1 hρ xv
  xA xx (λt ht=>(hf t ht).2.2.2.1)
  (λt ht=>(hf t ht).2.2.2.2.1) (λt ht=>(hf t ht).2.2.2.2.2.1)
  (λt ht=>(hf t ht).2.2.2.2.2.2) ya (λt ht=>(hf t ht).2.2.1)
  xF xR xy zK
 have hsum:γ*(∑t∈T,(∑e∈O t,a e)^2/((O t).card:ζ))<=
   ∑t∈T,(∑e∈F t,a e)^2/((O t).card:ζ):=by
  rw[ϙ]
  apply Ο
  intro t ht
  rw [<-ņ]
  exact Œ (hf t ht).2.2.1 (Ψ _)
 have xO:=Œ hsum (Ψ L:(0:ζ)<=L)
 have hc:0<=((q:ζ)/8192)*(s^ε/(6912*(1024/ε^2))):=by positivity
 exact (Β xO hc).trans hh
lemma mw (M:ν (ν (κ n)))
  (hM:M⊆H.nodes) (xp:∀t∈M,t≠ξ)
  (d:κ m ->ζ) (hd:∀e,0<=d e):
  (∑t∈M,∑e∈H.ab G t,d e)<=2*∑e,d e:=by
 have heq:(∑t∈M,∑e∈H.ab G t,d e)=
   ∑e,((M.filter (λt=>e∈H.ab G t)).card:ζ)*d e:=by
  calc
   _=∑t∈M,∑e:κ m,if e∈H.ab G t then d e else 0:=by
    apply Ρ rfl
    intro t ht
    rw [<-Ã]
    simp
   _=∑e:κ m,∑t∈M,if e∈H.ab G t then d e else 0:=ü
   _=_:=by
    apply Ρ rfl
    intro e he
    rw [<-Ã,Ç,Ò]
 rw[heq,ϙ]
 apply Ο
 intro e _
 apply Υ _ (hd e)
 exact_mod_cast H.dZ G M hM xp e
lemma jE {q L R:ℕ} (hq:0<q) (hL:0<L) (hR:0<R)
  (hk:G.aC q) (hX:∀v,binary (X v))
  (xo:H.ak G q)
  (M:ν (ν (κ n))) (Y:κ n ->ϟ ζ (κ m))
  (hM:M⊆H.nodes) (xp:∀t∈M,t≠ξ)
  {α ε ρ:ζ} (hα:0<α) (zl:α<=1) (he:0<ε) (he1:ε<1/3)
  (hρ:0<ρ) (xv:ρ<=1/1536)
  (xA:∀u v,‖Y u-Y v‖^2<=af (X u) (X v))
  (xx:∀e,0<=(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)
  (xF:(α*au α/32)^ε<=1/(1728*(1024/ε^2)))
  (xR:(6144:ζ)/q<=(α*au α/32)^(1+2*ε))
  (xy:∀t∈M,(q:ζ)*ρ*((G.cut ξ t).card:ζ)<=(H.ab G t).card)
  (zL:Ι 2 (16/(α*au α))+1<L)
  (zK:Ι 2 (24/(ρ*(α*au α/32)^2))<R):
  let γ:=au α
  let s:=α*γ/32
  (∑t∈M,(∑e∈H.ab G t,(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e)^2/
   ((H.ab G t).card:ζ))<=
   (2*α+2*(R:ζ)*(L:ζ)/(((q:ζ)/8192)*(s^ε/(6912*(1024/ε^2)))*γ))*
    (∑e:κ m,af (X (G.Ἃ e)) (X (G.Ἄ e))):=by
 let O:=H.ab G
 let a:κ m ->ζ:=λe=>(Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e
 let d:κ m ->ζ:=λe=>af (X (G.Ἃ e)) (X (G.Ἄ e))
 let N:ν (κ n) ->ζ:=λt=>(∑e∈O t,a e)^2/((O t).card:ζ)
 let T:=M.filter (λt=>0<∑e∈O t,a e∧
  α*((O t).card:ζ)*(∑e∈O t,d e)<=(∑e∈O t,a e)^2)
 have hTM:T⊆M:=ϕ _ _
 have yM:∀t∈M\T,N t<=α*∑e∈O t,d e:=by
  intro t ht
  have htM:=(Φ.mp ht).1
  have htT:=(Φ.mp ht).2
  have hd:0<=α*∑e∈O t,d e:=ϐ hα.le (Ϡ (λe _=>dR _ _))
  by_cases hp:0<∑e∈O t,a e
  ·have hn:¬α*((O t).card:ζ)*(∑e∈O t,d e)<=(∑e∈O t,a e)^2:=by
    intro hh;exact htT (π.mpr ⟨htM,hp,hh⟩)
   have hc:0<((O t).card:ζ):=by
    by_contra h
    have hz:(O t).card=0:=by exact_mod_cast Ϻ (É h) (Ψ _)
    have hz':O t=∅:=Vv.mp hz
    simp [hz']at hp
   apply (ϩ hc).mpr
   nlinarith only[ó hn]
  ·have hz:∑e∈O t,a e=0:=Ϻ (É hp) (Ϡ (λe _=>xx e))
   simpa [N,hz] using hd
 have hg:(∑t∈M\T,N t)<=2*α*∑e,d e:=by
  calc
   (∑t∈M\T,N t)<=∑t∈M\T,α*∑e∈O t,d e:=Ο yM
   _=α*∑t∈M\T,∑e∈O t,d e:=(ϙ _ _ _).symm
   _<=α*(2*∑e,d e):=Β
    (mw (M\T) (λ_ ht=>hM (Φ.mp ht).1)
     (λt ht=>xp t (Φ.mp ht).1) d (λ_=>dR _ _)) hα.le
   _=2*α*∑e,d e:=by ring
 have hb:=pw hq hL hR hk hX xo T Y (hTM.trans hM)
  (λt ht=>xp t (hTM ht)) hα zl he he1 hρ xv xA xx
  (λt ht=>(π.mp ht).2.1) (λt ht=>(π.mp ht).2.2)
  xF xR (λt ht=>xy t (hTM ht)) zL zK
 let γ:=au α
 let s:=α*γ/32
 let c:=((q:ζ)/8192)*(s^ε/(6912*(1024/ε^2)))*γ
 have hγ:0<γ:=dH α
 have hs:0<s:=by dsimp[s];positivity
 have hc:0<c:=by dsimp[c];positivity
 have hL':0<(L:ζ):=Þ.mpr hL
 have hb':(∑t∈T,N t)<=(2*(R:ζ)*(L:ζ)/c)*(∑e,d e):=by
  rw[ź]
  apply (Ä hc).mpr
  have hh:=(ϩ hL').mp (show c*(∑t∈T,N t)/L<=2*(R:ζ)*∑e,d e by
   convert hb using 1;dsimp[c,N,γ,s,O,a,d];ring)
  nlinarith only[hh]
 change (∑t∈M,N t)<=(2*α+2*(R:ζ)*(L:ζ)/c)*(∑e,d e)
 rw [<-sum_sdiff hTM]
 nlinarith only[hg,hb']
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
universe uE uI uJ uV uI2 uI3 uV2 uW uJ2 uV3 uE2 uT uJ3 uH uI4
namespace ἀ.Duality
open Finset
open scoped Classical
variable {E:Type uE} {I:Type uI} [ť E] [ų ζ E] [σ I]
def ck (S:Κ E) (F:I ->E ->ζ):Κ (I ->ζ):=
 {v| ∃x∈S,∀i,F i x<v i}
omit [ť E] [ų ζ E]in
lemma kD (S:Κ E) (F:I ->E ->ζ):
  IsOpen (ck S F):=by
 have he:ck S F=⋃x∈S,⋂i,{v:I ->ζ| F i x<v i}:=by
  ext v;simp[ck]
 rw[he]
 exact Xi (λx=>Xi (λ_=>Ty
  (λi=>isOpen_lt Ó (Rk i))))
omit [σ I]in
lemma kE (S:Κ E) (F:I ->E ->ζ)
  (hS:Ģ ζ S) (hF:∀i,Ġ ζ S (F i)):
  Ģ ζ (ck S F):=by
 intro u hu v hv a b ha hb hab
 obtain ⟨x,hx,hxu⟩:=hu
 obtain ⟨y,hy,hyv⟩:=hv
 refine ⟨a•x+b•y,hS hx hy ha hb hab,?_⟩
 intro i
 have hf:=(hF i).2 hx hy ha hb hab
 change F i (a•x+b•y)<a*u i+b*v i
 change F i (a•x+b•y)<=a*F i x+b*F i y at hf
 have hlt:a*F i x+b*F i y<a*u i+b*v i:=by
  by_cases ha0:a=0
  ·have hb1:b=1:=by linarith
   simpa [ha0,hb1] using hyv i
  ·have CK:0<a:=ė ha (Ϲ ha0)
   exact add_lt_add_of_lt_of_le (TW (hxu i) CK)
    (Β (hyv i).le hb)
 exact hf.trans_lt hlt
lemma fR (l:(I ->ζ)→L[ζ] ζ) (v:I ->ζ):
  l v=∑i,l (Ϸ i 1)*v i:=by
 have he:v=∑i,v i•Ϸ i (1:ζ):=by
  funext j
  simp [ľ]
 calc
  l v=l (∑i,v i•Ϸ i (1:ζ)):=Ν l he
  _=∑i,l (Ϸ i 1)*v i:=by
   rw[À]
   apply Ρ rfl
   intro i _
   rw [ĝ]
   simp only[ϔ,ϣ]
lemma pN (S:Κ E) (hS:Ģ ζ S) (hne:S.Nonempty)
  (F:I ->E ->ζ) (hF:∀i,Ġ ζ S (F i))
  (yL:¬∃x∈S,∀i,F i x<0):
  ∃w:I ->ζ,(∀i,0<=w i)∧(∑i,w i)=1∧
   ∀x∈S,0<=∑i,w i*F i x:=by
 have hzero:(0:I ->ζ)∉ck S F:=yL
 obtain ⟨l,hl⟩:=geometric_hahn_banach_point_open (kE S F hS hF)
  (kD S F) hzero
 simp only[ŭ]at hl
 let w:I ->ζ:=λi=>l (Ϸ i 1)
 obtain ⟨x₀,Au⟩:=hne
 let yi:I ->ζ:=λi=>F i x₀+1
 have zW:yi∈ck S F:=⟨x₀,Au,λi=>by dsimp[yi];linarith⟩
 have hlv:0<l yi:=hl yi zW
 have hw:∀i,0<=w i:=by
  intro i
  by_contra hh
  have hi:w i<0:=ó hh
  let t:=(l yi+1)/(-w i)
  have ht:0<=t:=ϻ (by linarith only[hlv]) (XH.mpr hi).le
  have hv:yi+t•Ϸ i 1∈ck S F:=by
   refine ⟨x₀,Au,?_⟩
   intro j
   change F j x₀<yi j+t*((Ϸ i (1:ζ):I ->ζ) j)
   have hj:0<=((Ϸ i (1:ζ):I ->ζ) j):=by simp[ľ];split_ifs<;>norm_num
   exact (show F j x₀<yi j by dsimp[yi];linarith).trans_le (OY (ϐ ht hj))
  have hh:=hl _ hv
  rw [Ĉ,ĝ]at hh
  change 0<l yi+t*w i at hh
  have hid:t*w i=-(l yi+1):=by dsimp[t];field_simp [ne_of_lt hi]
  linarith only[hh,hid]
 let W:=∑i,w i
 have hW:0<W:=by
  have Hm:0<=W:=Ϡ (λi _=>hw i)
  by_contra hh
  have hW0:W=0:=Ϻ (É hh) Hm
  have hw0:∀i,w i=0:=λi=>(SC (λi _=>hw i)).mp hW0 i (Α i)
  rw [fR]at hlv
  have hz:∑i,l (Ϸ i 1)*yi i=0:=by
   change (∑i,w i*yi i)=0
   simp [hw0]
  linarith only[hlv,hz]
 have hbound:∀x∈S,0<=∑i,w i*F i x:=by
  intro x hx
  apply le_of_forall_pos_lt_add
  intro ε hε
  have BK:0<ε/W:=ã hε hW
  have hv:(λi=>F i x+ε/W)∈ck S F:=
   ⟨x,hx,λi=>lt_add_of_pos_right _ BK⟩
  have hh:=hl _ hv
  rw [fR]at hh
  change 0<∑i,w i*(F i x+ε/W)at hh
  simp only[Ŏ,Á,<-ě]at hh
  have heq:W*(ε/W)=ε:=by field_simp
  change 0<(∑i,w i*F i x)+W*(ε/W)at hh
  rwa [heq]at hh
 refine ⟨λi=>w i/W,λi=>ϻ (hw i) hW.le,?_,?_⟩
 ·rw[<-ī]
  exact Uv hW.ne'
 ·intro x hx
  simp only[ź,<-ī]
  exact ϻ (hbound x hx) hW.le
variable {J:Type uJ} [σ J]
lemma pj (S:Κ E) (hS:Ģ ζ S)
  (f:I ->E ->ζ) (g:J ->E ->ζ)
  (hf:∀i,Ġ ζ S (f i)) (hg:∀j,Ġ ζ S (g j))
  (Ag:∃x∈S,∀j,g j x<0) (K:ζ)
  (yL:¬∃x∈S,(∀i,f i x<K)∧(∀j,g j x<0)):
  ∃lam:I ->ζ,∃y:J ->ζ,(∀i,0<=lam i)∧(∑i,lam i)=1∧
   (∀j,0<=y j)∧∀x∈S,K<=(∑i,lam i*f i x)+(∑j,y j*g j x):=by
 let F:I⊕J ->E ->ζ:=ĭ (λi x=>f i x-K) g
 have hF:∀i,Ġ ζ S (F i):=by
  intro i
  cases i with
  | inl i=>
   refine ⟨hS,?_⟩
   intro x hx y hy a b ha hb hab
   have hh:=(hf i).2 hx hy ha hb hab
   change f i (a•x+b•y)-K<=a*(f i x-K)+b*(f i y-K)
   change f i (a•x+b•y)<=a*f i x+b*f i y at hh
   nlinarith only[hh,Ν (λz:ζ=>z*K) hab]
  | inr j=>exact hg j
 have Go:¬∃x∈S,∀i,F i x<0:=by
  intro ⟨x,hx,h⟩
  apply yL
  exact ⟨x,hx,λi=>sub_neg.mp (h (Ď i)),λj=>h (ď j)⟩
 obtain ⟨x₀,Au,hg₀⟩:=Ag
 obtain ⟨w,hw,hws,hwb⟩:=pN S hS ⟨x₀,Au⟩ F hF Go
 let p:=∑i,w (Ď i)
 have Gl:0<=p:=Ϡ (λi _=>hw (Ď i))
 have hsum:p+(∑j,w (ď j))=1:=by simpa only[p,ſ] using hws
 have hp:0<p:=by
  by_contra hh
  have hp0:p=0:=Ϻ (É hh) Gl
  have HQ:∀i,w (Ď i)=0:=λi=>
   (SC (λi _=>hw (Ď i))).mp hp0 i (Α i)
  have AM:0<∑j,w (ď j):=by linarith only[hsum,hp0]
  obtain ⟨j,hj,AM⟩:=(Ra (λj _=>hw (ď j))).mp AM
  have GJ:(∑j,w (ď j)*g j x₀)<0:=by
   apply sum_neg' (λj _=>Ns (hw (ď j)) (hg₀ j).le)
   exact ⟨j,Α j,mul_neg_of_pos_of_neg AM (hg₀ j)⟩
  have hh:=hwb x₀ Au
  simp only[ſ,F,RY,RZ,HQ,þ,sum_const_zero,é]at hh
  linarith only[hh,GJ]
 refine ⟨λi=>w (Ď i)/p,λj=>w (ď j)/p,
  λi=>ϻ (hw (Ď i)) hp.le,?_,
  λj=>ϻ (hw (ď j)) hp.le,?_⟩
 ·rw[<-ī]
  exact Uv hp.ne'
 ·intro x hx
  have hh:=hwb x hx
  simp only[ſ,F,RY,RZ,Xx,ï,<-ě]at hh
  simp only[ź,<-ī,<-WI]
  apply (Ä hp).mpr
  change 0<=(∑i,w (Ď i)*f i x)-p*K+(∑j,w (ď j)*g j x)at hh
  linarith only[hh]
lemma gH (S:Κ E) (hS:Ģ ζ S)
  (f:I ->E ->ζ) (g:J ->E ->ζ)
  (hf:∀i,Ġ ζ S (f i)) (hg:∀j,Ġ ζ S (g j))
  (Ag:∃x∈S,∀j,g j x<0) (K:ζ)
  (GS:∀lam:I ->ζ,∀y:J ->ζ,(∀i,0<=lam i) ->(∑i,lam i)=1 ->
   (∀j,0<=y j) ->∃x∈S,(∑i,lam i*f i x)+(∑j,y j*g j x)<K):
  ∃x∈S,(∀i,f i x<K)∧(∀j,g j x<0):=by
 by_contra hh
 obtain ⟨lam,y,yx,AL,hy,hbound⟩:=pj S hS f g hf hg Ag K hh
 obtain ⟨x,hx,Bc⟩:=GS lam y yx AL hy
 exact (not_lt_of_ge (hbound x hx)) Bc
end ἀ.Duality
namespace ἀ.yb
open Matrix Finset
open scoped Classical MatrixOrder
variable {V:Type uV} [σ V] [ο V]
omit [ο V]in
lemma tE {D:ς V V ζ} (hD:D.IsHermitian) (x y:V ->ζ):
  x⬝ᵥ (D*ᵥ y)=y⬝ᵥ (D*ᵥ x):=by
 have HZ:D.transpose=D:=QE.mp hD
 rw [OK,È,<-Sf,HZ]
lemma solve {D:ς V V ζ} (hD:D.PosDef) (b:V ->ζ):
  D*ᵥ (D⁻¹*ᵥ b)=b:=by
 rw[Š,ķ D ((ø D).mp hD.isUnit),Ć]
lemma dD {D:ς V V ζ} (hD:D.PosDef) (b x:V ->ζ):
  2*(b⬝ᵥ x)-x⬝ᵥ (D*ᵥ x)<=b⬝ᵥ (D⁻¹*ᵥ b):=by
 let y:=D⁻¹*ᵥ b
 have hDy:D*ᵥ y=b:=solve hD b
 have hs:y⬝ᵥ (D*ᵥ x)=x⬝ᵥ b:=by rw[tE hD.isHermitian,hDy]
 have hh:=hD.posSemidef.dotProduct_mulVec_nonneg (x-y)
 simp only[Ñ,mulVec_sub,sub_dotProduct,š,hDy,hs,
  È x b,È y b]at hh
 change 2*(b⬝ᵥ x)-x⬝ᵥ (D*ᵥ x)<=b⬝ᵥ y
 linarith only[hh]
lemma jg {D:ς V V ζ} (hD:D.PosDef) (b:V ->ζ):
  b⬝ᵥ (D⁻¹*ᵥ b)=2*(b⬝ᵥ (D⁻¹*ᵥ b))-(D⁻¹*ᵥ b)⬝ᵥ (D*ᵥ (D⁻¹*ᵥ b)):=by
 rw[solve hD b,È (D⁻¹*ᵥ b) b]
 ring
omit [σ V] [ο V]in
lemma eO:Ģ ζ {D:ς V V ζ| D.PosDef}:=by
 intro X hX Y hY a b ha hb hab
 by_cases ha0:a=0
 ·have hb1:b=1:=by linarith only[hab,ha0]
  simpa [ha0,hb1] using hY
 ·exact (hX.smul (ė ha (Ϲ ha0))).add_posSemidef (hY.posSemidef.smul hb)
lemma kn (v:V ->ζ):
  Ġ ζ {D:ς V V ζ| D.PosDef} (λD=>v⬝ᵥ (D⁻¹*ᵥ v)):=by
 refine ⟨eO,?_⟩
 intro X hX Y hY a b ha hb hab
 let D:=a•X+b•Y
 have hD:D.PosDef:=eO hX hY ha hb hab
 let z:=D⁻¹*ᵥ v
 have hXv:=dD hX v z
 have hYv:=dD hY v z
 have hDv:=jg hD v
 have hf:2*(v⬝ᵥ z)-z⬝ᵥ (D*ᵥ z)=
   a*(2*(v⬝ᵥ z)-z⬝ᵥ (X*ᵥ z))+b*(2*(v⬝ᵥ z)-z⬝ᵥ (Y*ᵥ z)):=by
  dsimp[D]
  simp only[add_mulVec,ň,Uw,Ĕ,ϔ]
  nlinarith only[Ν (λt:ζ=>t*(v⬝ᵥ z)) hab]
 change v⬝ᵥ (D⁻¹*ᵥ v)<=a*(v⬝ᵥ (X⁻¹*ᵥ v))+b*(v⬝ᵥ (Y⁻¹*ᵥ v))
 rw [hDv]
 change 2*(v⬝ᵥ z)-z⬝ᵥ (D*ᵥ z)<=_
 rw [hf]
 exact Ĭ (Β hXv ha) (Β hYv hb)
omit [ο V]in
lemma nV (v:V ->ζ) (c:ζ):
  Ġ ζ {D:ς V V ζ| D.PosDef} (λD=>v⬝ᵥ (D*ᵥ v)-c):=by
 refine ⟨eO,?_⟩
 intro X hX Y hY a b ha hb hab
 simp only[add_mulVec,ň,Uw,Ĕ,ϔ]
 nlinarith only[Ν (λt:ζ=>t*c) hab]
lemma sm {A:ς V V ζ} (hA:A.PosDef):(Η A).PosDef:=by
 apply (ą A).posSemidef.posDef_iff_isUnit.mpr
 apply (WU (by decide:2≠0)).mp
 rw [CFC.sq_sqrt A hA.posSemidef.nonneg]
 exact hA.isUnit
lemma qS {A S:ς V V ζ} (hA:A.PosDef)
  (hSH:S.IsHermitian) (hSU:ì S):(S*A*S).PosDef:=by
 simpa only[hSH.eq] using hA.conjTranspose_mul_mul_same
  (OL.mpr hSU)
lemma kb {A Z:ς V V ζ} (hA:A.PosDef) (hZ:Z.PosDef):
  ∃D:ς V V ζ,D.PosDef∧
   (A*D⁻¹).trace+(Z*D).trace=
    2*(Η (Η Z*A*Η Z)).trace:=by
 let S:=Η Z
 have hS:S.PosDef:=sm hZ
 have hSS:S*S=Z:=ĺ Z hZ.posSemidef.nonneg
 have hSi:S*S⁻¹=1:=ķ _ ((ø _).mp hS.isUnit)
 have hiS:S⁻¹*S=1:=Py _ ((ø _).mp hS.isUnit)
 let C:=S*A*S
 have hC:C.PosDef:=qS hA hS.isHermitian hS.isUnit
 let T:=Η C
 have hT:T.PosDef:=sm hC
 have hTT:T*T=C:=ĺ C hC.posSemidef.nonneg
 have hTi:T*T⁻¹=1:=ķ _ ((ø _).mp hT.isUnit)
 let D:=S⁻¹*T*S⁻¹
 have hD:D.PosDef:=qS hT hS.inv.isHermitian hS.inv.isUnit
 have Hx:D⁻¹=S*T⁻¹*S:=by
  apply inv_eq_right_inv
  dsimp [D]
  simp only[ϡ,<-ϡ S⁻¹ S,hiS,<-ϡ T T⁻¹,hTi,Ϫ]
 have Je:A=S⁻¹*(T*T)*S⁻¹:=by
  rw[hTT]
  dsimp [C]
  simp only[ϡ,hSi,Ϥ,<-ϡ S⁻¹ S,hiS,Ϫ]
 have htA:(A*D⁻¹).trace=T.trace:=by
  rw[Hx,Je]
  have heq:S⁻¹*(T*T)*S⁻¹*(S*T⁻¹*S)=S⁻¹*T*S:=by
   simp only[ϡ,<-ϡ S⁻¹ S,hiS,Ϫ]
   simp only[<-ϡ T T⁻¹,hTi,Ϫ]
  rw[heq,OT,hSi,Ϫ]
 have htZ:(Z*D).trace=T.trace:=by
  rw[<-hSS]
  dsimp [D]
  have heq:S*S*(S⁻¹*T*S⁻¹)=S*T*S⁻¹:=by
   simp only[ϡ,<-ϡ S S⁻¹,hSi,Ϫ]
  rw[heq,OT,hiS,Ϫ]
 refine ⟨D,hD,?_⟩
 change (A*D⁻¹).trace+(Z*D).trace=2*T.trace
 rw [htA,htZ]
 ring
open Filter Topology
open scoped Matrix.Norms.L2Operator
lemma pZ {I:Type uI2} {l:XE I} {A:ς V V ζ}
  (hA:A.PosSemidef) {f:I ->ς V V ζ}
  (hf:ϗ f l (𝓝 A)) (hfp:∀ᶠi in l,(f i).PosSemidef):
  ϗ (λi=>Η (f i)) l (𝓝 (Η A)):=by
 apply (CFC.continuousOn_sqrt A hA.nonneg).tendsto.comp
 exact tendsto_nhdsWithin_iff.mpr ⟨hf,hfp.mono (λi hi=>hi.nonneg)⟩
lemma jL {I:Type uI3} {l:XE I} {A Z:ς V V ζ}
  (hA:A.PosSemidef) (hZ:Z.PosSemidef) {f g:I ->ς V V ζ}
  (hf:ϗ f l (𝓝 A)) (hg:ϗ g l (𝓝 Z))
  (hfp:∀ᶠi in l,(f i).PosSemidef) (hgp:∀ᶠi in l,(g i).PosSemidef):
  ϗ (λi=>2*(Η (Η (g i)*f i*Η (g i))).trace) l
   (𝓝 (2*(Η (Η Z*A*Η Z)).trace)):=by
 have hs:=pZ hZ hg hgp
 have hp:(Η Z*A*Η Z).PosSemidef:=by
  simpa only[(ą Z).posSemidef.isHermitian.eq] using
   hA.conjTranspose_mul_mul_same (Η Z)
 have hps:∀ᶠi in l,(Η (g i)*f i*Η (g i)).PosSemidef:=by
  filter_upwards [hfp]with i hi
  simpa only[(ą (g i)).posSemidef.isHermitian.eq] using
   hi.conjTranspose_mul_mul_same (Η (g i))
 have ht:=pZ hp ((hs.mul hf).mul hs) hps
 have htr:=(Qb.matrix_trace.tendsto _).comp ht
 exact htr.const_mul 2
lemma lq {A Z:ς V V ζ} (hA:A.PosSemidef) (hZ:Z.PosSemidef)
  {K:ζ} (hK:2*(Η (Η Z*A*Η Z)).trace<K):
  ∃D:ς V V ζ,D.PosDef∧(A*D⁻¹).trace+(Z*D).trace<K:=by
 let f:ζ ->ς V V ζ:=λt=>A+t•1
 let g:ζ ->ς V V ζ:=λt=>Z+t•1
 have hf:ϗ f (𝓝[>] 0) (𝓝 A):=by
  have hc:ϵ f:=by dsimp[f];fun_prop
  simpa [f] using (hc.continuousAt (x:=0)).tendsto.mono_left Ş
 have hg:ϗ g (𝓝[>] 0) (𝓝 Z):=by
  have hc:ϵ g:=by dsimp[g];fun_prop
  simpa [g] using (hc.continuousAt (x:=0)).tendsto.mono_left Ş
 have xB:∀ᶠt:ζ in 𝓝[>] 0,0<t:=ś
 have hfp:∀t,0<t ->(f t).PosDef:=by
  intro t ht
  simpa [f,Į] using (Ř.smul ht).add_posSemidef hA
 have hgp:∀t,0<t ->(g t).PosDef:=by
  intro t ht
  simpa [g,Į] using (Ř.smul ht).add_posSemidef hZ
 have hv:=jL hA hZ hf hg
  (xB.mono (λt ht=>(hfp t ht).posSemidef))
  (xB.mono (λt ht=>(hgp t ht).posSemidef))
 obtain ⟨t,ht,htK⟩:=(xB.and (hv.eventually_lt_const hK)).exists
 obtain ⟨D,hD,heq⟩:=kb (hfp t ht) (hgp t ht)
 have El:(A*D⁻¹).trace+(Z*D).trace<=((f t)*D⁻¹).trace+((g t)*D).trace:=by
  dsimp[f,g]
  simp only[ű,QS,Ϫ,trace_add,ń,ϔ]
  nlinarith only[ϐ ht.le hD.inv.posSemidef.trace_nonneg,
   ϐ ht.le hD.posSemidef.trace_nonneg]
 exact ⟨D,hD,El.trans_lt (heq.trans_lt htK)⟩
end ἀ.yb
namespace ἀ.Polar
open Matrix Finset
open scoped Classical MatrixOrder Matrix.Norms.L2Operator
variable {V:Type uV2} {W:Type uW} [σ V] [ο V] [σ W] [ο W]
lemma kF {A:ς V V ζ} (hA:A.PosSemidef):
  Η A=cfc Μ A:=by
 rw[CFC.sqrt_eq_cfc,cfc_nnreal_eq_real _ _ hA.nonneg]
 unfold Μ
 rfl
lemma kB {A:ς V V ζ} (hA:A.PosSemidef):
  (Η A).trace=(A.charpoly.roots.map Μ).sum:=by
 rw[kF hA,hA.isHermitian.cfc_eq]
 unfold Matrix.IsHermitian.cfc
 rw [RK,OT]
 simp only[SJ,Ϫ,trace_diagonal]
 rw [hA.isHermitian.roots_charpoly_eq_eigenvalues,Multiset.map_map]
 rfl
lemma oo (A:ς V W ζ) (B:ς W V ζ)
  (hAB:(A*B).PosSemidef) (hBA:(B*A).PosSemidef):
  (Η (A*B)).trace=(Η (B*A)).trace:=by
 rw[kB hAB,kB hBA]
 have heq:=Ν (λp:Ě ζ=>(p.roots.map Μ).sum)
  (Matrix.charpoly_mul_comm' A B)
 rw[Us (Wu (SX _ Uo) (A*B).charpoly_monic.ne_zero),
  Us (Wu (SX _ Uo) (B*A).charpoly_monic.ne_zero)]at heq
 have hz (n:ℕ):((n•({0}:WR ζ)).map Μ).sum=0:=by
  induction n with
  | zero=>simp
  | succ n hn=>simp[succ_nsmul,Wc,hn]
 simpa[Polynomial.roots_X_pow,Wc,hz] using heq
lemma mg (M:ς V W ζ):
  (Η (M*Mᵀ)).trace=(Η (Mᵀ*M)).trace:=by
 exact oo M Mᵀ
  (by simpa using Qw M)
  (by simpa using My M)
lemma de {A:ς V V ζ} (hA:A.IsHermitian) (f:ζ ->ζ):
  Xn f (spectrum ζ A):=by
 rw[hA.spectrum_real_eq_range_eigenvalues]
 exact (Wg _).continuousOn f
lemma iy {x:ζ} (hx:0<=x):(Μ x)⁻¹*x=Μ x:=by
 by_cases hx0:x=0
 ·simp[hx0]
 ·have hs:Μ x≠0:=Real.sqrt_ne_zero'.mpr (ė hx (Ϲ hx0))
  calc
   (Μ x)⁻¹*x=(Μ x)⁻¹*(Μ x*Μ x):=
    Ν (λt:ζ=>(Μ x)⁻¹*t) (Sr hx).symm
   _=Μ x:=by rw[<-ϡ,VL hs,Ϫ]
lemma jC {x:ζ} (hx:0<=x):
  (Μ x)⁻¹*x*(Μ x)⁻¹<=1:=by
 rw[iy hx]
 by_cases hs:Μ x=0
 ·simp[hs]
 ·simp[hs]
omit [ο W]in
lemma sO (M:ς V W ζ):
  ∃U:ς W V ζ,Uᵀ*U<=1∧
   (U*M).trace=(Η (M*Mᵀ)).trace:=by
 let H:=M*Mᵀ
 have hH:H.PosSemidef:=by simpa[H] using Qw M
 let f:ζ ->ζ:=λx=>(Μ x)⁻¹
 let P:=cfc f H
 have hid:cfc (λx:ζ=>x) H=H:=cfc_id ζ H hH.isHermitian
 have hP:P.IsHermitian:=cfc_predicate f H
 have DC:Pᵀ=P:=QE.mp hP
 have hPH:P*H=Η H:=by
  rw[kF hH]
  calc
   P*H=cfc (λx=>f x*x) H:=by
    rw[XG f (λx=>x) H (de hH.isHermitian f)
     (de hH.isHermitian (λx=>x)),hid]
   _=cfc Μ H:=cfc_congr (λx hx=>iy (SL hH.nonneg hx))
 have IS:P*H*P<=1:=by
  have heq:P*H*P=cfc (λx=>f x*x*f x) H:=by
   rw[XG (λx=>f x*x) f H (de hH.isHermitian _)
    (de hH.isHermitian _),XG f (λx=>x) H
    (de hH.isHermitian _) (de hH.isHermitian _),
    hid]
  rw[heq]
  exact cfc_le_one _ _ (λx hx=>jC (SL hH.nonneg hx))
 refine ⟨Mᵀ*P,?_,?_⟩
 ·simpa only[Tb,transpose_transpose,DC,ŀ,H] using IS
 ·rw[OT]
  change (M*Mᵀ*P).trace=(Η H).trace
  change (H*P).trace=(Η H).trace
  rw [Matrix.trace_mul_comm,hPH]
omit [ο W]in
lemma qu {U:ς W V ζ} (hU:Uᵀ*U<=1) (x:V ->ζ):
  (U*ᵥ x)⬝ᵥ (U*ᵥ x)<=x⬝ᵥ x:=by
 have hp:=(ŧ.mp hU).dotProduct_mulVec_nonneg x
 simp only[Ñ,Ro,Ć,š]at hp
 have heq:x⬝ᵥ ((Uᵀ*U)*ᵥ x)=(U*ᵥ x)⬝ᵥ (U*ᵥ x):=by
  rw[<-Š,OK,Sf]
 rw[heq]at hp
 linarith only[hp]
variable {J:Type uJ2} [σ J] [ο J]
lemma lX (C:ς V W ζ) (Y:ς J V ζ):
  (Η (Η (Yᵀ*Y)*(C*Cᵀ)*Η (Yᵀ*Y))).trace=
   (Η ((Y*C)*(Y*C)ᵀ)).trace:=by
 let S:=Η (Yᵀ*Y)
 have hZ:(Yᵀ*Y).PosSemidef:=by simpa using My Y
 have hSH:Sᵀ=S:=QE.mp (ą (Yᵀ*Y)).posSemidef.isHermitian
 have hSS:S*S=Yᵀ*Y:=ĺ _ hZ.nonneg
 have zZ:S*(C*Cᵀ)*S=(S*C)*(S*C)ᵀ:=by
  simp only[Tb,hSH,ŀ]
 change (Η (S*(C*Cᵀ)*S)).trace=_
 rw [zZ,mg,mg (Y*C)]
 congr 2
 simp only[Tb,hSH]
 calc
  (Cᵀ*S)*(S*C)=Cᵀ*(S*S)*C:=by simp only[ŀ]
  _=(Cᵀ*Yᵀ)*(Y*C):=by rw[hSS];simp only[ŀ]
lemma lB (a:W ->ζ):
  let D:ς W W ζ:=Ê (λe=>if 0<=a e then (1:ζ)else -1)
  Dᵀ*D=1:=by
 dsimp
 rw [diagonal_transpose,diagonal_mul_diagonal]
 ext i j
 by_cases hij:i=j
 ·subst j
  simp only[diagonal_apply_eq,one_apply_eq]
  split_ifs<;>norm_num
 ·simp[diagonal_apply_ne _ hij,one_apply_ne hij]
lemma pv (M:ς V W ζ) (w:W ->ζ) (hw:∀e,0<=w e):
  ∃U:ς W V ζ,Uᵀ*U<=1∧(∀e,0<=(U*M) e e)∧
   (Η ((M*Ê w)*(M*Ê w)ᵀ)).trace<=
    ∑e,w e*(U*M) e e:=by
 obtain ⟨U,hU,htr⟩:=sO (M*Ê w)
 let a:W ->ζ:=λe=>(U*M) e e
 let s:W ->ζ:=λe=>if 0<=a e then 1 else -1
 let D:ς W W ζ:=Ê s
 have hDD:Dᵀ*D=1:=lB a
 have hsa (e:W):s e*a e=|a e|:=by
  dsimp[s]
  split_ifs with he
  ·simp[Ũ he]
  ·simp[abs_of_neg (ó he)]
 have yX (e:W):((D*U)*M) e e=|a e|:=by
  rw[ŀ]
  change (Ê s*(U*M)) e e=|a e|
  rw [diagonal_mul]
  exact hsa e
 refine ⟨D*U,?_,λe=>(yX e).symm▸Vl _,?_⟩
 ·have heq:(D*U)ᵀ*(D*U)=Uᵀ*U:=by
   rw[Tb]
   calc
    (Uᵀ*Dᵀ)*(D*U)=Uᵀ*(Dᵀ*D)*U:=by simp only[ŀ]
    _=Uᵀ*U:=by rw[hDD,Matrix.mul_one]
  rw[heq]
  exact hU
 ·rw[<-htr,<-ŀ]
  unfold Xr
  apply Ο
  intro e _
  change (U*M*Ê w) e e<=w e*((D*U)*M) e e
  rw [Uh,yX]
  change a e*w e<=w e*|a e|
  rw [ϣ (a e)]
  exact Β (Wt _) (hw e)
end ἀ.Polar
namespace ἀ.ye
open Matrix Finset Filter Topology
open scoped Classical MatrixOrder Matrix.Norms.L2Operator
variable {V:Type uV3} {E:Type uE2} {T:Type uT} {J:Type uJ3} [σ V] [ο V]
 [σ E] [ο E] [σ T] [σ J]
def et (b:E ->V ->ζ) (O:T ->ν E) (t:T):ς V V ζ:=
 ((O t).card:ζ)⁻¹•∑e∈O t,ψ (b e) (b e)
def bw (b:E ->V ->ζ) (O:T ->ν E) (t:T)
  (D:ς V V ζ):ζ:=
 ((O t).card:ζ)⁻¹*∑e∈O t,b e⬝ᵥ (D⁻¹*ᵥ b e)
def cf (b:E ->V ->ζ) (O:T ->ν E) (lam:T ->ζ):ς V V ζ:=
 ∑t,lam t•et b O t
def bB (c:J ->V ->ζ) (y:J ->ζ):ς V V ζ:=
 ∑j,y j•ψ (c j) (c j)
omit [ο V]in
lemma kT (v:V ->ζ):(ψ v v).PosSemidef:=by
 simpa using œ v
omit [σ E] [ο E] [σ T]in
omit [ο V]in
lemma jH (b:E ->V ->ζ) (O:T ->ν E) (t:T):
  (et b O t).PosSemidef:=by
 apply Matrix.PosSemidef.smul _ (Vn.mpr (Ψ _))
 exact ă _ (λe _=>kT (b e))
omit [σ E] [ο E]in
omit [ο V]in
lemma ek (b:E ->V ->ζ) (O:T ->ν E)
  {lam:T ->ζ} (yx:∀t,0<=lam t):(cf b O lam).PosSemidef:=by
 exact ă _ (λt _=>(jH b O t).smul (yx t))
omit [ο V]in
lemma ds (c:J ->V ->ζ) {y:J ->ζ} (hy:∀j,0<=y j):
  (bB c y).PosSemidef:=by
 exact ă _ (λj _=>(kT (c j)).smul (hy j))
omit [ο V]in
lemma mh (v:V ->ζ) (D:ς V V ζ):
  (ψ v v*D).trace=v⬝ᵥ (D*ᵥ v):=by
 rw[VU,SD,È,OK]
omit [σ E] [ο E] [σ T]in
lemma md (b:E ->V ->ζ) (O:T ->ν E) (t:T):
  Ġ ζ {D:ς V V ζ| D.PosDef} (bw b O t):=by
 refine ⟨yb.eO,?_⟩
 intro X hX Y hY a a' ha ha' IM
 have hs:=Ο (λe (_:e∈O t)=>
  (yb.kn (b e)).2 hX hY ha ha' IM)
 dsimp[bw]
 simp only[ϔ]at hs⊢
 have h:=Β hs (Vn.mpr (Ψ (O t).card):
  0<=((O t).card:ζ)⁻¹)
 simpa only[Á,<-ϙ,Ŏ,Rt] using h
omit [σ E] [ο E]in
lemma mz (b:E ->V ->ζ) (O:T ->ν E)
  (lam:T ->ζ) (D:ς V V ζ):
  (cf b O lam*D⁻¹).trace=∑t,lam t*bw b O t D:=by
 simp only[cf,ě,QS,VZ,ń,
  et,bw,ϔ,mh]
lemma sF (c:J ->V ->ζ) (y d:J ->ζ) (D:ς V V ζ):
  (bB c y*D).trace -∑j,y j*d j=∑j,y j*(c j⬝ᵥ (D*ᵥ c j)-d j):=by
 simp only[bB,ě,QS,VZ,ń,
  ϔ,mh,Xx,ï]
lemma wD (c:J ->V ->ζ) {d:J ->ζ} (hd:∀j,0<d j):
  ∃D:ς V V ζ,D.PosDef∧∀j,c j⬝ᵥ (D*ᵥ c j)-d j<0:=by
 have yF (j:J):ϗ (λt:ζ=>t*(c j⬝ᵥ c j)) (𝓝[>] 0) (𝓝 0):=by
  have hc:ϵ (λt:ζ=>t*(c j⬝ᵥ c j)):=by fun_prop
  simpa only[þ] using (hc.tendsto 0).mono_left Ş
 have hev:∀ᶠt:ζ in 𝓝[>] 0,∀j,t*(c j⬝ᵥ c j)<d j:=
  Vr.mpr (λj=>(yF j).eventually_lt_const (hd j))
 have hup:∀ᶠt:ζ in 𝓝[>] (0:ζ),t∈Xu 0:=eventually_mem_nhdsWithin
 obtain ⟨t,htd,ht⟩:=(hev.and hup).exists
 refine ⟨t•(1:ς V V ζ),Ř.smul ht,?_⟩
 intro j
 simpa only[ň,Ć,Ĕ,ϔ,sub_lt_zero] using htd j
omit [σ E] [ο E]in
lemma kI (b:E ->V ->ζ) (O:T ->ν E)
  (c:J ->V ->ζ) (d:J ->ζ) (hd:∀j,0<d j) {K:ζ} (hK:0<=K)
  (hbound:∀lam:T ->ζ,∀y:J ->ζ,(∀t,0<=lam t) ->(∑t,lam t)=1 ->
   (∀j,0<=y j) ->
   (Η (Η (bB c y)*cf b O lam*
    Η (bB c y))).trace^2<=K*∑j,y j*d j)
  {eta:ζ} (ES:0<eta):
  ∃D:ς V V ζ,D.PosDef∧
   (∀t,bw b O t D<K+eta)∧(∀j,c j⬝ᵥ (D*ᵥ c j)<d j):=by
 have hs:=Duality.gH {D:ς V V ζ| D.PosDef}
  yb.eO (bw b O) (λj D=>c j⬝ᵥ (D*ᵥ c j)-d j)
  (md b O) (λj=>yb.nV (c j) (d j))
  (wD c hd) (K+eta)
 obtain ⟨D,hD,hf,hg⟩:=hs (by
  intro lam y yx AL hy
  let A:=cf b O lam
  let Z:=bB c y
  let N:=(Η (Η Z*A*Η Z)).trace
  let v:=∑j,y j*d j
  have hv:0<=v:=Ϡ (λj _=>ϐ (hy j) (hd j).le)
  have hN:0<=N:=(ą _).posSemidef.trace_nonneg
  have hb:N^2<=K*v:=hbound lam y yx AL hy
  have hNv:2*N<=K+v:=by nlinarith only[hb,hK,hv,hN,ϯ (K-v)]
  obtain ⟨D,hD,Bc⟩:=yb.lq
   (ek b O yx) (ds c hy)
   (show 2*N<K+eta+v by linarith only[hNv,ES])
  refine ⟨D,hD,?_⟩
  have htr:=sF c y d D
  rw [mz]at Bc
  change (∑t,lam t*bw b O t D)+(bB c y*D).trace<K+eta+v at Bc
  linarith only[Bc,htr])
 exact ⟨D,hD,hf,λj=>sub_neg.mp (hg j)⟩
lemma oj (O:T ->ν E) (lam:T ->ζ) (a:E ->ζ)
  (yx:∀t,0<=lam t) (hsum:(∑t,lam t)=1) (ha:∀e,0<=a e):
  (∑e,Μ (∑t,if e∈O t then lam t/((O t).card:ζ)else 0)*a e)^2<=
   ∑t,(∑e∈O t,a e)^2/((O t).card:ζ):=by
 let r:T ->ζ:=λt=>Μ (lam t/((O t).card:ζ))
 let c:T ->ζ:=λt=>(∑e∈O t,a e)/Μ ((O t).card:ζ)
 have hw (e:E):Μ (∑t,if e∈O t then lam t/((O t).card:ζ)else 0)<=
   ∑t,if e∈O t then r t else 0:=by
  apply Tu.mpr
  refine ⟨Ϡ (λt _=>by split_ifs;exact Ę _;exact Å),?_⟩
  calc
   (∑t,if e∈O t then lam t/((O t).card:ζ)else 0)=
     ∑t,(if e∈O t then r t else 0)^2:=by
    apply Ρ rfl
    intro t _
    split_ifs
    ·exact (ò (ϻ (yx t) (Ψ _))).symm
    ·norm_num
   _<=_:=sum_sq_le_sq_sum_of_nonneg (λt _=>by split_ifs;exact Ę _;exact Å)
 have heq:(∑e,(∑t,if e∈O t then r t else 0)*a e)=
   ∑t,Μ (lam t)*c t:=by
  simp_rw[ě]
  rw [ü]
  apply Ρ rfl
  intro t _
  calc
   (∑e,(if e∈O t then r t else 0)*a e)=r t*∑e∈O t,a e:=by
    rw[ϙ]
    simp only[ite_mul,þ]
    rw [<-Ã]
    simp
   _=Μ (lam t)*c t:=by
    dsimp[r,c]
    rw [Real.sqrt_div (yx t)]
    ring
 have hle:=Ο (λe (_:e∈(ξ:ν E))=>
  Υ (hw e) (ha e))
 rw[heq]at hle
 have hsq:=Ú (Ϡ (λe _=>
  ϐ (Ę _) (ha e))) hle 2
 have hc:=ŵ ξ (λt=>Μ (lam t)) c
 have hs:(∑t,(Μ (lam t))^2)=1:=by simpa only[ò (yx _)] using hsum
 rw [hs,Ϫ]at hc
 refine hsq.trans (hc.trans_eq ?_)
 apply Ρ rfl
 intro t _
 simp only[c,div_pow,ò (Ψ _)]
def pL (O:T ->ν E) (lam:T ->ζ) (e:E):ζ:=
 Μ (∑t,if e∈O t then lam t/((O t).card:ζ)else 0)
omit [σ V] [ο V]in
lemma ia (b:E ->V ->ζ) (O:T ->ν E) (lam:T ->ζ):
  cf b O lam=∑e,(∑t,if e∈O t then lam t/((O t).card:ζ)else 0)•
   ψ (b e) (b e):=by
 have ht (t:T):lam t•et b O t=
   ∑e,(if e∈O t then lam t/((O t).card:ζ)else 0)•ψ (b e) (b e):=by
  simp only[et,č,Č,Ł,ite_smul,UI]
  rw [<-Ã]
  simp
 simp only[cf,ht]
 rw [ü]
 simp only[RP]
omit [σ V] [ο V]in
lemma uq (b:E ->V ->ζ) (w:E ->ζ):
  let B:ς V E ζ:=λv e=>b e v
  (B*Ê w)*(B*Ê w)ᵀ=∑e,(w e)^2•ψ (b e) (b e):=by
 dsimp
 ext i j
 change (∑e,((â (λv e=>b e v))*Ê w) i e*
  ((â (λv e=>b e v))*Ê w) j e)=_
 simp only[Uh,Æ,Û,ϔ,SE,Matrix.of_apply]
 apply Ρ rfl
 intro e _
 ring
omit [σ V] [ο V]in
lemma nD (b:E ->V ->ζ) (O:T ->ν E) {lam:T ->ζ}
  (yx:∀t,0<=lam t):
  let C:ς V E ζ:=(â (λv e=>b e v))*Ê (pL O lam)
  cf b O lam=C*Cᵀ:=by
 dsimp
 rw [uq,ia]
 apply Ρ rfl
 intro e _
 have hp:0<=∑t,if e∈O t then lam t/((O t).card:ζ)else 0:=
  Ϡ (λt _=>by split_ifs;exact ϻ (yx t) (Ψ _);exact Å)
 rw[pL,ò hp]
 rfl
lemma fO (b:E ->V ->ζ) (O:T ->ν E)
  {H:Type uH} [σ H] [ο H] (X:ς H V ζ) {K:ζ}
  (hbound:∀U:ς E H ζ,Uᵀ*U<=1 ->(∀e,0<=(U*(X*(â (λv e=>b e v)))) e e) ->
   (∑t,(∑e∈O t,(U*(X*(â (λv e=>b e v)))) e e)^2/((O t).card:ζ))<=K)
  {lam:T ->ζ} (yx:∀t,0<=lam t) (hsum:(∑t,lam t)=1):
  (Η (Η (Xᵀ*X)*cf b O lam*Η (Xᵀ*X))).trace^2<=K:=by
 let B:ς V E ζ:=λv e=>b e v
 let w:=pL O lam
 have hw:∀e,0<=w e:=λe=>Ę _
 obtain ⟨U,hU,xB,htr⟩:=Polar.pv (X*B) w hw
 rw [nD b O yx,Polar.lX]
 change (Η ((X*(B*Ê w))*(X*(B*Ê w))ᵀ)).trace^2<=K
 rw [<-ŀ]
 have hsq:=Ú (ą _).posSemidef.trace_nonneg htr 2
 exact hsq.trans ((oj O lam (λe=>(U*(X*B)) e e) yx hsum xB).trans
  (hbound U hU xB))
lemma nb {A:ς V V ζ} (hA:A.PosSemidef) {s:ζ} (hs:0<=s):
  Η (s•A)=Μ s•Η A:=by
 apply CFC.sqrt_unique
 ·simp only[QS,Xj,č,
   Sr hs,ĺ A hA.nonneg]
 ·exact ((ą A).posSemidef.smul (Ę s)).nonneg
lemma pY {A Z:ς V V ζ} (hA:A.PosSemidef) (hZ:Z.PosSemidef)
  {s:ζ} (hs:0<=s):
  (Η (Η (s•Z)*A*Η (s•Z))).trace^2=
   s*(Η (Η Z*A*Η Z)).trace^2:=by
 have hp:(Η Z*A*Η Z).PosSemidef:=by
  simpa only[(ą Z).posSemidef.isHermitian.eq] using
   hA.conjTranspose_mul_mul_same (Η Z)
 rw[nb hZ hs]
 simp only[QS,Xj,č,Sr hs]
 rw [nb hp hs,ń]
 simp only[ϔ,ŏ,ò hs]
lemma mZ {I:Type uI4} {l:XE I} {A Z:ς V V ζ}
  (hA:A.PosSemidef) (hZ:Z.PosSemidef) {g:I ->ς V V ζ}
  (hg:ϗ g l (𝓝 Z)) (hgp:∀ᶠi in l,(g i).PosSemidef):
  ϗ (λi=>(Η (Η (g i)*A*Η (g i))).trace^2) l
   (𝓝 ((Η (Η Z*A*Η Z)).trace^2)):=by
 have h:=yb.jL hA hZ Qm hg
  (PR (λ_=>hA)) hgp
 have hr:=h.div_const 2
 simp only[TV _ (show (2:ζ)≠0 by norm_num)]at hr
 exact hr.pow 2
omit [σ V] [ο V]in
lemma tX (c:J ->V ->ζ) (y:J ->ζ) (s:ζ):
  bB c (λj=>s*y j)=s•bB c y:=by
 simp only[bB,Ł,č]
lemma iQ {A:ς V V ζ} (hA:A.PosSemidef)
  (c:J ->V ->ζ) (d:J ->ζ) (K:ζ)
  (hb:∀a:J ->ℕ,
   (Η (Η (bB c (λj=>(a j:ζ)))*A*
    Η (bB c (λj=>(a j:ζ))))).trace^2<=K*∑j,(a j:ζ)*d j)
  {y:J ->ζ} (hy:∀j,0<=y j):
  (Η (Η (bB c y)*A*Η (bB c y))).trace^2<=
   K*∑j,y j*d j:=by
 let a:ζ ->J ->ℕ:=λt j=>⌊y j*t⌋₊
 let z:ζ ->J ->ζ:=λt j=>(a t j:ζ)/t
 have hz (j:J):ϗ (λt=>z t j) ϊ (𝓝 (y j)):=
  tendsto_nat_floor_mul_div_atTop (hy j)
 have hg:ϗ (λt=>bB c (z t)) ϊ (𝓝 (bB c y)):=
  SZ ξ (λj _=>(hz j).smul_const (ψ (c j) (c j)))
 have hgp:∀ᶠt in ϊ,(bB c (z t)).PosSemidef:=by
  filter_upwards [Ą (0:ζ)]with t ht
  exact ds c (λj=>ϻ (Ψ _) ht.le)
 have hl:=mZ hA (ds c hy) hg hgp
 have hr:ϗ (λt=>K*∑j,z t j*d j) ϊ (𝓝 (K*∑j,y j*d j)):=
  (SZ ξ (λj _=>(hz j).mul_const (d j))).const_mul K
 apply Qc hl hr
 filter_upwards [Ą (0:ζ)]with t ht
 have heq:bB c (z t)=t⁻¹•bB c (λj=>(a t j:ζ)):=by
  simpa only[z,Č,ϣ] using
   tX c (λj=>(a t j:ζ)) t⁻¹
 rw[heq,pY hA (ds c (λj=>Ψ _))
  (Vn.mpr ht.le)]
 have hh:=Β (hb (a t)) (Vn.mpr ht.le)
 convert hh using 1
 simp only[z,Č,ϙ]
 apply Ρ rfl
 intro j _
 ring
def dO (c:J ->V ->ζ) (a:J ->ℕ):
  ς (κ (Λ (Σj,κ (a j)))) V ζ:=
 λi v=>c ((ĥ (Σj,κ (a j))).symm i).1 v
omit [σ V] [ο V]in
lemma nk (c:J ->V ->ζ) (hc:∀j v,c j v=0∨c j v=1)
  (a:J ->ℕ):∀i v,dO c a i v=0∨dO c a i v=1:=
 λ_i v=>hc _ v
omit [σ V] [ο V]in
lemma po (c:J ->V ->ζ) (a:J ->ℕ):
  (dO c a)ᵀ*dO c a=bB c (λj=>(a j:ζ)):=by
 ext v w
 change (∑i,c ((ĥ (Σj,κ (a j))).symm i).1 v*
  c ((ĥ (Σj,κ (a j))).symm i).1 w)=_
 rw[(ĥ (Σj,κ (a j))).symm.sum_comp
  (λi:(Σj,κ (a j))=>c i.1 v*c i.1 w)]
 simp only[Vz,Ç,á,ß,Ò,
  bB,Æ,Û,ϔ,SE]
omit [ο V] [ο E]in
lemma nj (b:E ->V ->ζ) (c:J ->V ->ζ) (a:J ->ℕ):
  (∑e,∑i,(dO c a*â (λv e=>b e v)) i e^2)=
   ∑j,(a j:ζ)*(∑e,(∑v,c j v*b e v)^2):=by
 rw[ü]
 change (∑i,(λj:(Σj,κ (a j))=>∑e,(∑v,c j.1 v*b e v)^2)
  ((ĥ (Σj,κ (a j))).symm i))=_
 rw[(ĥ (Σj,κ (a j))).symm.sum_comp
  (λj:(Σj,κ (a j))=>∑e,(∑v,c j.1 v*b e v)^2)]
 simp only[Vz,Ç,á,ß,Ò]
lemma ke (b:E ->V ->ζ) (O:T ->ν E)
  (c:J ->V ->ζ) (d:J ->ζ) (hc:∀j v,c j v=0∨c j v=1)
  (hd:∀j,0<d j) (Dp:∀j,(∑e,(∑v,c j v*b e v)^2)=d j)
  {K:ζ} (hK:0<=K)
  (hbound:∀h:ℕ,∀X:ς (κ h) V ζ,(∀i v,X i v=0∨X i v=1) ->
   ∀U:ς E (κ h) ζ,Uᵀ*U<=1 ->
   (∀e,0<=(U*(X*â (λv e=>b e v))) e e) ->
   (∑t,(∑e∈O t,(U*(X*â (λv e=>b e v))) e e)^2/((O t).card:ζ))<=
    K*(∑e,∑i,(X*â (λv e=>b e v)) i e^2))
  {eta:ζ} (ES:0<eta):
  ∃D:ς V V ζ,D.PosDef∧
   (∀t,bw b O t D<K+eta)∧(∀j,c j⬝ᵥ (D*ᵥ c j)<d j):=by
 apply kI b O c d hd hK _ ES
 intro lam y yx AL hy
 apply iQ (ek b O yx) c d K _ hy
 intro a
 have heq:=fO b O (dO c a)
  (hbound _ _ (nk c hc a)) yx AL
 rwa[po,nj,show
  (∑j,(a j:ζ)*(∑e,(∑v,c j v*b e v)^2))=∑j,(a j:ζ)*d j by simp_rw[Dp]]at heq
end ἀ.ye
end ἁ
namespace ἁ
namespace ἀ.ἅ
open Matrix Finset ἀ.ἂ
open scoped Classical MatrixOrder Matrix.Norms.L2Operator
variable {n m h:ℕ} (G:ἅ n m)
abbrev point (v:κ n):κ n ->ζ:=Ϸ v 1
def ag (e:κ m):κ n ->ζ:=point (G.Ἃ e) -point (G.Ἄ e)
lemma er (x:κ n ->ζ) (e:κ m):
  (∑v,x v*G.ag e v)=x (G.Ἃ e)-x (G.Ἄ e):=by
 simp[ag,point,VH,Xx,ï,ľ,mul_ite]
abbrev sf (n:ℕ):={S:ν (κ n)//S.Nonempty∧S≠ξ}
def aN (S:ν (κ n)) (v:κ n):ζ:=if v∈S then 1 else 0
lemma oI (S:ν (κ n)) (v:κ n):
  aN S v=0∨aN S v=1:=by
 by_cases hv:v∈S<;>simp[aN,hv]
lemma oH (S:ν (κ n)):
  (∑e,(∑v,aN S v*G.ag e v)^2)=((G.cut ξ S).card:ζ):=by
 simp only[G.er]
 simp only[cut,ş,ħ,Ã]
 apply Ρ rfl
 intro e _
 by_cases hl:G.Ἃ e∈S<;>by_cases hr:G.Ἄ e∈S<;>
  simp[aN,hl,hr]
lemma ob (X:ς (κ h) (κ n) ζ)
  (hX:∀i v,X i v=0∨X i v=1):
  (∑e,∑i,(X*â (λv e=>G.ag e v)) i e^2)=
   ∑e,af (λi=>X i (G.Ἃ e)) (λi=>X i (G.Ἄ e)):=by
 apply Ρ rfl
 intro e _
 unfold af
 apply Ρ rfl
 intro i _
 change (∑v,X i v*G.ag e v)^2=|X i (G.Ἃ e)-X i (G.Ἄ e)|
 rw [G.er]
 rcases hX i (G.Ἃ e)with hl| hl<;>rcases hX i (G.Ἄ e)with hr| hr<;>
  simp[hl,hr]
lemma mV (X:ς (κ h) (κ n) ζ)
  (hX:∀i v,X i v=0∨X i v=1) (U:ς (κ m) (κ h) ζ)
  (hU:Uᵀ*U<=1):
  let Y:κ n ->ϟ ζ (κ m):=λv=>ũ 2 (U*ᵥ (λi=>X i v))
  ∀u v,‖Y u-Y v‖^2<=af (λi=>X i u) (λi=>X i v):=by
 dsimp
 intro u v
 have hh:=Polar.qu hU (λi=>X i u-X i v)
 have heq:(ũ 2 (U*ᵥ (λi=>X i u)):ϟ ζ (κ m)) -
   ũ 2 (U*ᵥ (λi=>X i v))=
   ũ 2 (U*ᵥ (λi=>X i u-X i v)):=by
  rw[show (λi=>X i u-X i v)=(λi=>X i u)-(λi=>X i v)from rfl,mulVec_sub]
  rfl
 rw[heq,SA]
 have AQ:(λi=>X i u-X i v)⬝ᵥ (λi=>X i u-X i v)=
   af (λi=>X i u) (λi=>X i v):=by
  unfold Ī af
  apply Ρ rfl
  intro i _
  rcases hX i u with hu| hu<;>rcases hX i v with hv| hv<;>simp[hu,hv]
 rw[<-AQ]
 simpa only[Ī,PiLp.toLp_apply,Ś,<-ġ,WV] using hh
lemma gj (X:ς (κ h) (κ n) ζ)
  (U:ς (κ m) (κ h) ζ) (e:κ m):
  let Y:κ n ->ϟ ζ (κ m):=λv=>ũ 2 (U*ᵥ (λi=>X i v))
  (Y (G.Ἃ e)-Y (G.Ἄ e)).ofLp e=
   (U*(X*â (λv e=>G.ag e v))) e e:=by
 change (∑i,U e i*X i (G.Ἃ e))-(∑i,U e i*X i (G.Ἄ e))=_
 change (∑i,U e i*X i (G.Ἃ e))-(∑i,U e i*X i (G.Ἄ e))=
  ∑i,U e i*(∑v,X i v*G.ag e v)
 simp_rw[G.er,Xx]
 rw [ï]
namespace ἄ
variable {G:ἅ n m} {H:ἄ n}
def cz (q L R:ℕ) (α ε:ζ):ζ:=
 2*α+2*(R:ζ)*(L:ζ)/(((q:ζ)/8192)*((α*au α/32)^ε/(6912*(1024/ε^2)))*au α)
lemma iU (q L R:ℕ) {α ε:ζ} (hα:0<=α):
  0<=cz q L R α ε:=by
 unfold cz
 have hg:=(dH α).le
 positivity
lemma me {q L R:ℕ} (hq:0<q) (hL:0<L) (hR:0<R)
  (hk:G.aC q) (xo:H.ak G q)
  (M:ν (ν (κ n))) (hM:M⊆H.nodes) (xp:∀t∈M,t≠ξ)
  {α ε ρ:ζ} (hα:0<α) (zl:α<=1) (he:0<ε) (he1:ε<1/3)
  (hρ:0<ρ) (xv:ρ<=1/1536)
  (xF:(α*au α/32)^ε<=1/(1728*(1024/ε^2)))
  (xR:(6144:ζ)/q<=(α*au α/32)^(1+2*ε))
  (xy:∀t∈M,(q:ζ)*ρ*((G.cut ξ t).card:ζ)<=(H.ab G t).card)
  (zL:Ι 2 (16/(α*au α))+1<L)
  (zK:Ι 2 (24/(ρ*(α*au α/32)^2))<R)
  (X:ς (κ h) (κ n) ζ) (hX:∀i v,X i v=0∨X i v=1)
  (U:ς (κ m) (κ h) ζ) (hU:Uᵀ*U<=1)
  (xx:∀e,0<=(U*(X*â (λv e=>G.ag e v))) e e):
  (∑t:M,(∑e∈H.ab G t,(U*(X*â (λv e=>G.ag e v))) e e)^2/
   ((H.ab G t).card:ζ))<=
   cz q L R α ε*(∑e,∑i,(X*â (λv e=>G.ag e v)) i e^2):=by
 let Y:κ n ->ϟ ζ (κ m):=λv=>ũ 2 (U*ᵥ (λi=>X i v))
 have hh:=jE hq hL hR hk (λv i=>hX i v) xo M Y hM xp
  hα zl he he1 hρ xv (mV X hX U hU)
  (λe=>by simpa only[Y,G.gj] using xx e)
  xF xR xy zL zK
 rw[Ă M (λt=>(∑e∈H.ab G t,
  (U*(X*â (λv e=>G.ag e v))) e e)^2/((H.ab G t).card:ζ)),
  G.ob X hX]
 simpa only[Y,G.gj,cz] using hh
lemma kq {q L R:ℕ} (hq:0<q) (hL:0<L) (hR:0<R)
  (hk:G.aC q) (xo:H.ak G q)
  (M:ν (ν (κ n))) (hM:M⊆H.nodes) (xp:∀t∈M,t≠ξ)
  {α ε ρ:ζ} (hα:0<α) (zl:α<=1) (he:0<ε) (he1:ε<1/3)
  (hρ:0<ρ) (xv:ρ<=1/1536)
  (xF:(α*au α/32)^ε<=1/(1728*(1024/ε^2)))
  (xR:(6144:ζ)/q<=(α*au α/32)^(1+2*ε))
  (xy:∀t∈M,(q:ζ)*ρ*((G.cut ξ t).card:ζ)<=(H.ab G t).card)
  (zL:Ι 2 (16/(α*au α))+1<L)
  (zK:Ι 2 (24/(ρ*(α*au α/32)^2))<R)
  {η:ζ} (hη:0<η):
  ∃D:ς (κ n) (κ n) ζ,D.PosDef∧
   (∀t∈M,ye.bw G.ag (H.ab G) t D<
    cz q L R α ε+η)∧
   (∀S:ν (κ n),S.Nonempty ->S≠ξ ->
    aN S⬝ᵥ (D*ᵥ aN S)<((G.cut ξ S).card:ζ)):=by
 have hd (S:sf n):0<((G.cut ξ S).card:ζ):=
  Þ.mpr (hq.trans_le (hk S.val S.property.1 S.property.2))
 obtain ⟨D,hD,hb,hc⟩:=ye.ke G.ag
  (λt:M=>H.ab G t) (λS:sf n=>aN S.val)
  (λS:sf n=>((G.cut ξ S.val).card:ζ))
  (λS v=>oI S.val v) hd (λS=>G.oH S.val)
  (iU q L R hα.le)
  (λ_ X hX U hU hp=>me hq hL hR hk xo M hM xp
   hα zl he he1 hρ xv xF xR xy zL zK X hX U hU hp) hη
 exact ⟨D,hD,λt ht=>hb ⟨t,ht⟩,λS hS hS'=>hc ⟨S,hS,hS'⟩⟩
end ἄ
end ἀ.ἅ
end ἁ
namespace ἁ
universe uι
open Matrix
namespace ἀ
section Bn
variable {ι:Type uι} [σ ι] [ο ι]
omit [ο ι]in
lemma dt {X:ς ι ι ζ} (hX:X.PosSemidef)
  (x y:ι ->ζ):
  (x⬝ᵥ (X*ᵥ y))^2<=(x⬝ᵥ (X*ᵥ x))*(y⬝ᵥ (X*ᵥ y)):=by
 let:=X.toSeminormedAddCommGroup hX
 let:=X.toInnerProductSpace hX
 have h:=real_inner_mul_inner_self_le x y
 change ((X*ᵥ y)⬝ᵥ ĳ x)*((X*ᵥ y)⬝ᵥ ĳ x)<=
  ((X*ᵥ x)⬝ᵥ ĳ x)*((X*ᵥ y)⬝ᵥ ĳ y)at h
 simpa only[Ñ,È,ġ] using h
omit [ο ι]in
lemma fI (b x:ι ->ζ):
  x⬝ᵥ (ψ b b*ᵥ x)=(b⬝ᵥ x)^2:=by
 rw[Se]
 simp [Ī,ϙ,ġ,ϣ,Rt]
lemma lK {X:ς ι ι ζ} (hX:X.PosDef) (b:ι ->ζ):
  X*ᵥ (X⁻¹*ᵥ b)=b:=by
 rw[Š,ķ X ((ø X).mp hX.isUnit),
  Ć]
lemma kL {X:ς ι ι ζ} (hX:X.PosDef)
  (b:ι ->ζ) {t:ζ} (ht:0<t):
  b⬝ᵥ (X⁻¹*ᵥ b)<=t↔(t•X -ψ b b).PosSemidef:=by
 let y:=X⁻¹*ᵥ b
 have Be:X*ᵥ y=b:=lK hX b
 have hq (x:ι ->ζ):0<=x⬝ᵥ (X*ᵥ x):=by
  simpa only[Ñ] using hX.posSemidef.dotProduct_mulVec_nonneg x
 have hr:0<=b⬝ᵥ y:=by
  simpa only[Be,È] using hq y
 constructor
 ·intro h
  have hb:(ψ b b).IsHermitian:=by
   simpa only[Ñ] using (œ b).isHermitian
  refine LX
   ((hX.isHermitian.smul (isSelfAdjoint_iff.mpr (Ñ t))).sub hb) ?_
  intro x
  have hcs:=dt hX.posSemidef x y
  rw [Be]at hcs
  have hm:(x⬝ᵥ (X*ᵥ x))*(b⬝ᵥ y)<=(x⬝ᵥ (X*ᵥ x))*t:=
   Β h (hq x)
  rw[È y b,È x b]at hcs
  simp only[Ñ,Ro,š,ň,Ĕ,
   ϔ,fI]
  nlinarith
 ·intro h
  have FT:=h.dotProduct_mulVec_nonneg y
  simp only[Ñ,Ro,š,ň,Ĕ,
   ϔ,fI,Be,È y b]at FT
  change b⬝ᵥ y<=t
  nlinarith
lemma eI {X Y:ς ι ι ζ}
  (hX:X.PosDef) (hY:Y.PosDef) (hXY:(X -Y).PosSemidef) (b:ι ->ζ):
  b⬝ᵥ (X⁻¹*ᵥ b)<=b⬝ᵥ (Y⁻¹*ᵥ b):=by
 let x:=X⁻¹*ᵥ b
 let y:=Y⁻¹*ᵥ b
 have hx:X*ᵥ x=b:=lK hX b
 have hy:Y*ᵥ y=b:=lK hY b
 have hrX:0<=b⬝ᵥ x:=by
  simpa only[Ñ,hx,È] using
   hX.posSemidef.dotProduct_mulVec_nonneg x
 have hrY:0<=b⬝ᵥ y:=by
  simpa only[Ñ,hy,È] using
   hY.posSemidef.dotProduct_mulVec_nonneg y
 have hcomp:x⬝ᵥ (Y*ᵥ x)<=b⬝ᵥ x:=by
  have h:=hXY.dotProduct_mulVec_nonneg x
  simp only[Ñ,Ro,š,hx,È x b]at h
  linarith
 have hcs:=dt hY.posSemidef x y
 rw [hy,È x b,È y b]at hcs
 have hm:=Υ hcomp hrY
 change b⬝ᵥ x<=b⬝ᵥ y
 nlinarith
end Bn
end ἀ
end ἁ
namespace ἁ
universe uV
open Matrix Finset
open scoped MatrixOrder
namespace ἀ
variable {V:Type uV} [σ V] [ο V]
def bn (X:ς V V ζ) (v:V ->ζ):ζ:=v⬝ᵥ (X*ᵥ v)
omit [ο V]in
lemma oh (X Y:ς V V ζ) (v:V ->ζ):bn (X+Y) v=bn X v+bn Y v:=by
 simp[bn,add_mulVec,Uw]
omit [ο V]in
lemma og (X Y:ς V V ζ) (v:V ->ζ):bn (X-Y) v=bn X v-bn Y v:=by
 simp[bn,Ro,š]
omit [ο V]in
lemma fc (a:ζ) (X:ς V V ζ) (v:V ->ζ):bn (a•X) v=a*bn X v:=by
 simp[bn,ň,Ĕ]
omit [ο V]in
lemma fK {X:ς V V ζ} (hX:X.PosSemidef) (v:V ->ζ):0<=bn X v:=by
 simpa only[bn,Ñ] using hX.dotProduct_mulVec_nonneg v
omit [ο V]in
lemma pu {X Y:ς V V ζ} (h:X<=Y) (v:V ->ζ):bn X v<=bn Y v:=by
 have hh:=fK (ŧ.mp h) v
 rw [og]at hh
 linarith
omit [ο V]in
lemma gq (v:V ->ζ):ϵ (λX:ς V V ζ=>bn X v):=by
 unfold bn mulVec Ī
 fun_prop
lemma lH (X:ς V V ζ) (i:V):bn X (Ϸ i 1)=X i i:=by
 simp[bn]
omit [σ V] [ο V]in
lemma vE {X Y:ς V V ζ} (hX:X.PosDef) (hXY:X<=Y):Y.PosDef:=by
 convert hX.add_posSemidef (ŧ.mp hXY) using 1;abel
namespace ἅ
variable {n m:ℕ} (G:ἅ n m)
def laplacian (F:ν (κ m)):ς (κ n) (κ n) ζ:=∑e∈F,ψ (G.ag e) (G.ag e)
def an (X:ς (κ n) (κ n) ζ) (e:κ m):ζ:=bn X⁻¹ (G.ag e)
lemma uY (F:ν (κ m)):(G.laplacian F).PosSemidef:=by
 apply ă
 intro e _
 simpa only[Ñ] using œ (G.ag e)
lemma mo (F:ν (κ m)) (v:κ n ->ζ):
  bn (G.laplacian F) v=∑e∈F,(v (G.Ἃ e)-v (G.Ἄ e))^2:=by
 simp only[laplacian,bn,Sz,QN,fI]
 apply Ρ rfl
 intro e _
 rw [È]
 congr 1
 exact G.er v e
lemma kl (F:ν (κ m)) (S:ν (κ n)):
  bn (G.laplacian F) (aN S)=(G.cut F S).card:=by
 rw[G.mo]
 simp only[cut,ş,ħ,Ã]
 apply Ρ rfl
 intro e _
 by_cases hl:G.Ἃ e∈S<;>by_cases hr:G.Ἄ e∈S<;>simp[aN,hl,hr]
lemma tP (S:ν (κ n)):bn (1:ς (κ n) (κ n) ζ) (aN S)=S.card:=by
 simp only[bn,Ć,Ī,aN]
 simp
def fk:ς (κ n) (κ n) ζ:=G.laplacian ξ+(n:ζ)⁻¹•1
lemma kx (hn:0<n):G.fk.PosDef:=by
 exact Matrix.PosDef.posSemidef_add (G.uY ξ) (Ř.smul (inv_pos.mpr (Þ.mpr hn)))
lemma od (S:ν (κ n)):
  bn G.fk (aN S)=(G.cut ξ S).card+S.card/(n:ζ):=by
 rw[fk,oh,fc,G.kl,tP,ϣ,<-Č]
lemma qh {X:ς (κ n) (κ n) ζ} (hX:X.PosDef) (e:κ m):0<=G.an X e:=
 fK hX.inv.posSemidef _
lemma eI {X Y:ς (κ n) (κ n) ζ} (hX:X.PosDef) (hY:Y.PosDef)
  (h:Y<=X) (e:κ m):G.an X e<=G.an Y e:=
 ἀ.eI hX hY (ŧ.mp h) _
end ἅ
end ἀ
end ἁ
namespace ἁ
universe uV
open Matrix Finset
open scoped MatrixOrder Matrix.Norms.Elementwise
namespace ἀ
variable {V:Type uV} [σ V] [ο V]
omit [ο V]in
lemma vH:VA {X:ς V V ζ| X.PosSemidef}:=by
 have heq:{X:ς V V ζ| X.PosSemidef}=
   {X| X.IsHermitian}∩⋂v:V ->ζ,{X| 0<=bn X v}:=by
  ext X
  simp only[Set.mem_ofPred,Set.mem_inter_iff,Uu]
  exact ⟨λh=>⟨h.isHermitian,fK h⟩,λh=>
   LX h.1 (by simpa only[Ñ,bn] using h.2)⟩
 rw[heq]
 apply IsClosed.inter
 ·exact isClosed_eq Qb.matrix_conjTranspose Qb
 ·exact Ph (λv=>Uy Ó (gq v))
omit [ο V]in
lemma nI (A:ς V V ζ):VA {X:ς V V ζ| A<=X}:=
 vH.preimage (Qb.sub Ó)
lemma sL {X:ς V V ζ} (hX:X.PosSemidef) {C:ζ} (hC:0<=C)
  (yX:∀i,X i i<=C) (i j:V):|X i j|<=C:=by
 have hi:0<=X i i:=by simpa only[lH] using fK hX (Ϸ i 1)
 have hj:0<=X j j:=by simpa only[lH] using fK hX (Ϸ j 1)
 have hh:=dt hX (Ϸ i 1) (Ϸ j 1)
 simp only[mulVec_single_one,single_one_dotProduct]at hh
 change (X i j)^2<=X i i*X j j at hh
 have hm:=Sw (yX i) (yX j) hj hC
 nlinarith [WV (X i j),Vl (X i j)]
namespace ἅ
variable {n m:ℕ} (G:ἅ n m)
def aA:Κ (ς (κ n) (κ n) ζ):=
 {X| G.fk<=X∧∀S:ν (κ n),S.Nonempty ->S≠ξ ->
  bn X (aN S)<=3*(G.cut ξ S).card}
lemma lf (hn:0<n) {X:ς (κ n) (κ n) ζ} (hX:X∈G.aA):X.PosDef:=
 vE (G.kx hn) hX.1
lemma vh:VA G.aA:=by
 simp only[aA,Set.ofPred_and,Set.ofPred_forall]
 exact (nI _).inter (Ph λS=>Ph λ_=>
  Ph λ_=>Uy (gq _) Ó)
lemma vg:Ģ ζ G.aA:=by
 intro X hX Y hY a b ha hb hab
 refine ⟨?_,?_⟩
 ·have hh:=Ĭ (MS hX.1 ha) (MS hY.1 hb)
  simpa only[<-VK,hab,ğ] using hh
 ·intro S hS hS'
  rw [oh,fc,fc]
  have hh:=Ĭ (Β (hX.2 S hS hS') ha)
   (Β (hY.2 S hS hS') hb)
  simpa only[<-ű,hab,Ϫ] using hh
lemma sV (hn:0<n) (hc:G.aC 1):G.aA.Nonempty:=by
 refine ⟨G.fk,Å,?_⟩
 intro S hS hS'
 rw [G.od]
 have xS:(1:ζ)<=(G.cut ξ S).card:=by exact_mod_cast hc S hS hS'
 have xu:(S.card:ζ)<=n:=by exact_mod_cast (show S.card<=n by simpa using QY S)
 have hdiv:(S.card:ζ)/n<=1:=(ĩ (Þ.mpr hn)).mpr xu
 linarith
lemma indicator_singleton (i:κ n):aN {i}=Ϸ i 1:=by
 ext j
 simp [aN,ľ,eq_comm]
lemma qN (hn:2<=n) {X:ς (κ n) (κ n) ζ} (hX:X∈G.aA) (i:κ n):
  X i i<=3*m:=by
 have Aj:({i}:ν (κ n))≠ξ:=by
  intro he
  have hh:=Ν card he
  simp only[QC,á,ß]at hh
  omega
 have hh:=hX.2 {i} (Ÿ _) Aj
 rw [indicator_singleton,lH]at hh
 have hm:((G.cut ξ {i}).card:ζ)<=m:=by exact_mod_cast (show (G.cut ξ {i}).card<=m by simpa using QY (G.cut ξ {i}))
 linarith
lemma tV (hn:2<=n):Bornology.IsBounded G.aA:=by
 apply isBounded_iff_forall_norm_le.mpr
 refine ⟨3*m,λX hX=>?_⟩
 have hC:(0:ζ)<=3*m:=by positivity
 apply (Tj hC).mpr
 intro i
 apply (Tj hC).mpr
 intro j
 simpa only[Ś] using sL (G.lf (by omega) hX).posSemidef hC
  (G.qN hn hX) i j
lemma tU (hn:2<=n):Tq G.aA:=
 Metric.isCompact_iff_isClosed_bounded.mpr ⟨G.vh,G.tV hn⟩
lemma kN {X:ς (κ n) (κ n) ζ} (hX:X.PosDef) (e:κ m):
  Vu (λY=>G.an Y e) X:=by
 apply (gq (G.ag e)).continuousAt.comp
 apply continuousAt_matrix_inv
 simpa only[Ring.inverse_eq_inv'] using continuousAt_inv₀ hX.det_pos.ne'
lemma kM (hn:0<n) (e:κ m):Xn (λX=>G.an X e) G.aA:=
 λ_ hX=>(G.kN (G.lf hn hX) e).continuousWithinAt
end ἅ
end ἀ
end ἁ
namespace ἁ
open Finset Filter
open scoped Topology
namespace ἀ.yE
open ἅ.ἄ
lemma dE (a b:ζ) {z:ζ} (hz:0<z):
  ∀ᶠx:ζ in ϊ,a+b*Ö x<x^z:=by
 have hc:ϗ (λx:ζ=>a/x^z) ϊ (𝓝 0):=by
  simpa only[Č,Í,Pi.inv_apply] using
   ((Vq hz).inv_tendsto_atTop.const_mul a)
 have hl:=(isLittleO_log_rpow_atTop hz).tendsto_div_nhds_zero.const_mul b
 have ht:ϗ (λx:ζ=>(a+b*Ö x)/x^z) ϊ (𝓝 0):=by
  convert hc.add hl using 1<;>simp only[Í,ϧ,WI,ņ]
 filter_upwards [ht.eventually_lt_const (show (0:ζ)<1 by norm_num),Ą (0:ζ)]with x hx hxp
 exact (div_lt_one (ϳ hxp _)).mp hx
lemma ba (c:ζ) {a b:ζ} (hab:a<b):
  ∀ᶠx:ζ in ϊ,c*x^a<=x^b:=by
 have hh:=(Vq (ÿ.mpr hab)).eventually (Ħ c)
 filter_upwards [hh,Ą (0:ζ)]with x hx hxp
 calc
  c*x^a<=x^(b-a)*x^a:=Υ hx (ð hxp.le _)
  _=x^b:=by rw[<-æ hxp];congr 1;ring
lemma ee (c a b:ζ) (hc:0<c) {z:ζ} (hz:0<z):
  ∀ᶠx:ζ in ϊ,Ι 2 (c*x^a)+b<x^z:=by
 filter_upwards [dE (Ö c/Ö 2+b) (a/Ö 2) hz,
  Ą (0:ζ)]with x hx hxp
 rw[Ι,Xt hc.ne' (ϳ hxp a).ne',Xc hxp]
 convert hx using 1;ring
def alpha (x:ζ):ζ:=x^(-4/5:ζ)
def gamma (x:ζ):ζ:=au (alpha x)
def scale (x:ζ):ζ:=alpha x*gamma x/32
def rho (x:ζ):ζ:=1/(2*x^2)
def count (x:ζ):ℕ:=⌈x^(1/100:ζ)⌉₊
lemma wk (x:ζ) (hx:0<x):
  Ι 2 (256/(alpha x)^2)=Ι 2 256+(8/5:ζ)/Ö 2*Ö x:=by
 have ha:0<alpha x:=ϳ hx _
 rw[Ι,Xs (by norm_num) (SX _ ha.ne'),Real.log_pow,
  alpha,Xc hx,Ι]
 ring
lemma pK:
  ∀ᶠx:ζ in ϊ,(bm (alpha x):ζ)<=x^(1/1000:ζ):=by
 filter_upwards [dE (Ι 2 256+2) ((8/5:ζ)/Ö 2)
  (show 0<(1/1000:ζ) by norm_num),Ħ (1:ζ)]with x hh hx
 have hxp:0<x:=Ū.trans_le hx
 have yC:0<=Ι 2 (256/alpha x^2):=by
  rw[wk x hxp]
  have Jl:=WC hx
  have GA:0<Ö 2:=Real.log_pos (by norm_num)
  have HJ:0<=Ι 2 256:=Ri (by norm_num) (by norm_num)
  positivity
 have hc:=US yC
 dsimp [bm]
 push_cast
 rw [wk x hxp]at hc⊢
 linarith
lemma gamma_pos {x:ζ}:0<gamma x:=dH _
lemma rC {x:ζ} (hx:0<x):0<scale x:=by
 have ha:0<alpha x:=ϳ hx _
 have hg:0<gamma x:=gamma_pos
 dsimp [scale];positivity
lemma vJ (x:ζ):gamma x<=1:=by
 have hJ:1<=(bm (alpha x):ζ):=by
  dsimp[bm]
  push_cast
  have hh:(0:ζ)<=⌈Ι 2 (256/alpha x^2)⌉₊:=Ψ _
  linarith
 have hp:1<=(bm (alpha x):ζ)^4:=one_le_pow₀ hJ
 change 1/(4*(bm (alpha x):ζ)^4)<=1
 apply (ĩ (by positivity:(0:ζ)<4*(bm (alpha x):ζ)^4)).mpr
 linarith
lemma dK:
  ∀ᶠx:ζ in ϊ,x^(-1/100:ζ)<=gamma x:=by
 filter_upwards [pK,
  ba 4 (show (1/250:ζ)<1/100 by norm_num),
  Ą (0:ζ)]with x hJ hc hx
 have hp:4*(bm (alpha x):ζ)^4<=x^(1/100:ζ):=by
  calc
   _<=4*(x^(1/1000:ζ))^4:=Β
    (Ú (Ψ _) hJ 4) (by norm_num)
   _=4*x^(1/250:ζ):=by
    rw[<-SQ,<-Ņ hx.le]
    norm_num
   _<=_:=hc
 have hJp:0<(bm (alpha x):ζ):=by
  dsimp[bm]
  positivity
 rw[show (-1/100:ζ)=-(1/100) by ring,Va hx.le]
 change (x^(1/100:ζ))⁻¹<=1/(4*(bm (alpha x):ζ)^4)
 simpa only[WK] using one_div_le_one_div_of_le (by positivity) hp
lemma tA {x:ζ} (hx:0<x):scale x<=alpha x:=by
 have ha:0<alpha x:=ϳ hx _
 have hh:=Β (vJ x) ha.le
 dsimp [scale]
 apply (ϩ (by norm_num:(0:ζ)<32)).mpr
 nlinarith
lemma dJ:
  ∀ᶠx:ζ in ϊ,x^(-41/50:ζ)<=scale x:=by
 filter_upwards [dK,
  ba 32 (show (-41/50:ζ)< -81/100 by norm_num),
  Ą (0:ζ)]with x hg hc hx
 have ha:0<alpha x:=ϳ hx _
 have hh:=Β hg ha.le
 have heq:alpha x*x^(-1/100:ζ)=x^(-81/100:ζ):=by
  rw[alpha,<-æ hx]
  norm_num
 rw[heq]at hh
 dsimp [scale]
 apply (Ä (by norm_num:(0:ζ)<32)).mpr
 nlinarith
lemma count_pos {x:ζ} (hx:0<x):0<count x:=
 Nat.ceil_pos.mpr (ϳ hx _)
lemma wg {x:ζ} (hx:1<=x):(count x:ζ)<=2*x^(1/100:ζ):=by
 have hh:1<=x^(1/100:ζ):=Real.one_le_rpow hx (by norm_num)
 have hc:=US (ð (Wx.trans hx) (1/100:ζ))
 change (⌈x^(1/100:ζ)⌉₊:ζ)<=_
 linarith
lemma rV:
  ∀ᶠx:ζ in ϊ,(scale x)^(1/10:ζ)<=1/(1728*(1024/(1/10:ζ)^2)):=by
 have ht:ϗ (λx:ζ=>x^(-2/25:ζ)) ϊ (𝓝 0):=by
  convert Ļ (show (0:ζ)<2/25 by norm_num) using 1;norm_num
 filter_upwards [ht.eventually_lt_const (show (0:ζ)<1/(1728*(1024/(1/10:ζ)^2)) by norm_num),
  Ą (0:ζ)]with x hh hx
 have hl:=QH (rC hx).le (tA hx) (by norm_num:(0:ζ)<=1/10)
 have heq:(alpha x)^(1/10:ζ)=x^(-2/25:ζ):=by
  rw[alpha,<-Ņ hx.le]
  norm_num
 rw[heq]at hl
 exact hl.trans hh.le
lemma mR:
  ∀ᶠx:ζ in ϊ,6144/x<=(scale x)^(1+2*(1/10:ζ)):=by
 filter_upwards [dJ,
  ba 6144 (show (-1:ζ)< -123/125 by norm_num),
  Ą (0:ζ)]with x hs hc hx
 have hh:=QH (ð hx.le _) hs
  (by norm_num:(0:ζ)<=1+2*(1/10:ζ))
 rw[<-Ņ hx.le]at hh
 norm_num at hh
 norm_num only at hc⊢
 simpa only[QJ,Č] using hc.trans hh
lemma jF:
  ∀ᶠx:ζ in ϊ,Ι 2 (16/(alpha x*gamma x))+1<(count x:ζ):=by
 filter_upwards [dK,
  ee 16 (81/100) 1 (by norm_num) (show (0:ζ)<1/100 by norm_num),
  Ą (0:ζ)]with x hg hh hx
 have hb:x^(-81/100:ζ)<=alpha x*gamma x:=by
  have h:=Β hg (ð hx.le (-4/5:ζ))
  rw [<-æ hx]at h
  norm_num at h
  norm_num [alpha]at⊢
  exact h
 have CJ:16/(alpha x*gamma x)<=16*x^(81/100:ζ):=by
  calc
   _<=16/x^(-81/100:ζ):=SK (by norm_num) (ϳ hx _) hb
   _=_:=by rw[show (-81/100:ζ)=-(81/100) by ring,Va hx.le,div_inv_eq_mul]
 have hp:0<16/(alpha x*gamma x):=by
  have ha:0<alpha x:=ϳ hx _
  have hg:0<gamma x:=gamma_pos
  positivity
 have hl:=(SP (by norm_num:(1:ζ)<2) hp (hp.trans_le CJ)).mpr CJ
 have xL:=Wn (x^(1/100:ζ))
 dsimp [count]
 linarith
lemma jk:
  ∀ᶠx:ζ in ϊ,Ι 2 (24/(rho x*(scale x)^2))<(count x:ζ):=by
 filter_upwards [dJ,
  ee 48 (91/25) 0 (by norm_num) (show (0:ζ)<1/100 by norm_num),
  Ą (0:ζ)]with x hs hh hx
 have hs2:x^(-41/25:ζ)<=(scale x)^2:=by
  have h:=Ú (ð hx.le _) hs 2
  rw [<-SQ,<-Ņ hx.le]at h
  norm_num at h
  norm_num at⊢
  exact h
 have hr:0<rho x:=by dsimp[rho];positivity
 have hp:0<rho x*(scale x)^2:=å hr (ę (rC hx))
 have CJ:24/(rho x*(scale x)^2)<=48*x^(91/25:ζ):=by
  apply (ϩ hp).mpr
  calc
   24=(48*x^(91/25:ζ)*rho x)*x^(-41/25:ζ):=by
    rw[rho]
    have heq:x^(91/25:ζ)*x^(-41/25:ζ)=x^2:=by
     rw[<-æ hx]
     norm_num
    field_simp
    nlinarith only[heq]
   _<=(48*x^(91/25:ζ)*rho x)*(scale x)^2:=
    Β hs2 (by positivity)
   _=_:=by ring
 have hl:=(SP (by norm_num:(1:ζ)<2) (ã (by norm_num) hp)
  ((ã (by norm_num) hp).trans_le CJ)).mpr CJ
 exact hl.trans_lt (by simpa only[ϧ,count] using hh.trans_le (Wn _))
def fq (x:ζ):ζ:=
 2*alpha x+2*(count x:ζ)*(count x:ζ)/
  ((x/8192)*((scale x)^(1/10:ζ)/(6912*(1024/(1/10:ζ)^2)))*gamma x)
def eP:ζ:=8*8192*6912*102400
lemma tZ {x:ζ} (hx:0<x):
  fq x=2*alpha x+(2*8192*6912*102400)*((count x:ζ)^2)/(x*(scale x)^(1/10:ζ)*gamma x):=by
 unfold fq
 norm_num
 field_simp
 ring
lemma ik:
  ∀ᶠx:ζ in ϊ,x^(227/250:ζ)<=x*(scale x)^(1/10:ζ)*gamma x:=by
 filter_upwards [dJ,dK,Ą (0:ζ)]with x hs hg hx
 have hsp:=QH (ð hx.le _) hs (by norm_num:(0:ζ)<=1/10)
 rw [<-Ņ hx.le]at hsp
 have hh:=Sw (Β hsp hx.le) hg (ð hx.le _)
  (ϐ hx.le (ð (rC hx).le _))
 have heq:x*x^((-41/50:ζ)*(1/10))*x^(-1/100:ζ)=x^(227/250:ζ):=by
  calc
   _=x^((1:ζ)+(-41/50:ζ)*(1/10))*x^(-1/100:ζ):=by
    rw[æ hx,Rp]
   _=_:=by rw[<-æ hx];norm_num
 rwa[heq]at hh
lemma ip:
  ∀ᶠx:ζ in ϊ,fq x<=2*x^(-4/5:ζ)+eP*x^(-111/125:ζ):=by
 filter_upwards [ik,Ħ (1:ζ)]with x hd hx
 have hxp:0<x:=Ū.trans_le hx
 have hc:(count x:ζ)^2<=4*x^(1/50:ζ):=by
  have hh:=Ú (Ψ _) (wg hx) 2
  rw [ŏ,<-SQ (x^(1/100:ζ)) 2,<-Ņ hxp.le]at hh
  norm_num at hh
  exact hh
 rw[tZ hxp]
 apply Ĭ (Ϣ (2*alpha x))
 calc
  _<=(2*8192*6912*102400)*(4*x^(1/50:ζ))/x^(227/250:ζ):=
   div_le_div₀ (by positivity) (Β hc (by norm_num))
    (ϳ hxp _) hd
  _=eP*x^(-111/125:ζ):=by
   calc
    _=eP*(x^(1/50:ζ)/x^(227/250:ζ)):=by unfold eP;ring
    _=_:=by rw[<-Xe hxp];norm_num
lemma il:
  ∀ᶠx:ζ in ϊ,fq x<=x^(-31/40:ζ)/2:=by
 filter_upwards [ip,
  ba 8 (show (-4/5:ζ)< -31/40 by norm_num),
  ba (4*eP) (show (-111/125:ζ)< -31/40 by norm_num)]
  with x hb h1 h2
 nlinarith
lemma nQ:
  ∀ᶠx:ζ in ϊ,rho x<=1/1536:=by
 filter_upwards [Ħ (100:ζ)]with x hx
 have hp:0<2*x^2:=by positivity
 apply (ϩ hp).mpr
 nlinarith [ϯ (x-100)]
structure jw (x:ζ):Prop where
 xl:2<=x
 small:(scale x)^(1/10:ζ)<=1/(1728*(1024/(1/10:ζ)^2))
 assignment:6144/x<=(scale x)^(1+2*(1/10:ζ))
 wM:rho x<=1/1536
 wU:Ι 2 (16/(alpha x*gamma x))+1<(count x:ζ)
 wP:Ι 2 (24/(rho x*(scale x)^2))<(count x:ζ)
 qT:fq x<=x^(-31/40:ζ)/2
lemma sT:∀ᶠx:ζ in ϊ,jw x:=by
 filter_upwards [Ħ (2:ζ),rV,mR,
  nQ,jF,jk,
  il]with x h1 h2 h3 h4 h5 h6 h7
 exact ⟨h1,h2,h3,h4,h5,h6,h7⟩
lemma ve:∃qH:ℕ,2<=qH∧∀q:ℕ,qH<=q ->jw q:=by
 have hh:∀ᶠq:ℕ in ϊ,jw q:=
  (Ŵ:ϗ (λq:ℕ=>(q:ζ)) ϊ ϊ).eventually sT
 obtain ⟨qH,hqH⟩:=hh.exists_forall_of_atTop
 exact ⟨ϑ 2 qH,ϰ _ _,λq hq=>hqH q ((û _ _).trans hq)⟩
end ἀ.yE
namespace ἀ.ἅ.ἄ
open Matrix Finset yE
open scoped Classical MatrixOrder
variable {n m:ℕ} {G:ἅ n m} {H:ἄ n}
lemma eS {q:ℕ} (xo:H.ak G q):G.aC q:=by
 intro S hS hS'
 have hh:=xo ξ H.nh S hS (Ü.mpr ⟨ô _,hS'⟩)
 have heq:G.ah ξ=ξ:=by ext e;simp[ἅ.ah]
 rw [heq]at hh
 exact_mod_cast hh
lemma ox:
  ∃qH:ℕ,2<=qH∧∀q:ℕ,qH<=q ->
   ∀(n m:ℕ) (G:ἅ n m) (H:ἄ n),
   H.ak G q ->
   ∀M:ν (ν (κ n)),M⊆H.nodes ->
   (∀t∈M,t≠ξ) ->
   (∀t∈M,((G.cut ξ t).card:ζ)/q<=(H.ab G t).card) ->
   ∃D:ς (κ n) (κ n) ζ,D.PosDef∧
    (∀S:ν (κ n),S.Nonempty ->S≠ξ ->
     aN S⬝ᵥ (D*ᵥ aN S)<=((G.cut ξ S).card:ζ))∧
    (∀t∈M,ye.bw G.ag (H.ab G) t D<=
     (q:ζ)^(-31/40:ζ)):=by
 obtain ⟨qH,hqH,yM⟩:=ve
 refine ⟨qH,hqH,?_⟩
 intro q hq n m G H xo M hM xp xy
 have hg:=yM q hq
 have zX:0<q:=Õ (by omega:0<qH) hq
 have hqp:(0:ζ)<q:=Þ.mpr zX
 have hq1:(1:ζ)<=q:=Ō (by norm_num) hg.xl
 have hα:0<alpha q:=ϳ hqp _
 have zl:alpha q<=1:=Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
 have hρ:0<rho q:=by dsimp[rho];positivity
 have hr:∀t∈M,(q:ζ)*rho q*((G.cut ξ t).card:ζ)<=(H.ab G t).card:=by
  intro t ht
  have heq:(q:ζ)*rho q*((G.cut ξ t).card:ζ)=((G.cut ξ t).card:ζ)/q/2:=by
   unfold rho
   field_simp
  rw[heq]
  have hp:(0:ζ)<=((G.cut ξ t).card:ζ)/q:=ϻ (Ψ _) hqp.le
  exact (by linarith:((G.cut univ t).card:ζ)/q/2<=((G.cut univ t).card:ζ)/q).trans (xy t ht)
 have hη:0<(q:ζ)^(-31/40:ζ)/2:=by positivity
 obtain ⟨D,hD,hb,hc⟩:=kq zX (count_pos hqp) (count_pos hqp)
  (eS xo) xo M hM xp hα zl
  (by norm_num:(0:ζ)<1/10) (by norm_num:(1/10:ζ)<1/3)
  hρ hg.wM hg.small hg.assignment hr hg.wU hg.wP hη
 refine ⟨D,hD,λS hS hS'=>(hc S hS hS').le,?_⟩
 intro t ht
 have hh:=hb t ht
 have CF:cz q (count q) (count q) (alpha q) (1/10)=fq q:=rfl
 rw [CF]at hh
 linarith [hg.qT]
end ἀ.ἅ.ἄ
end ἁ
namespace ἁ
universe uE uI uV uI2
open Finset Submodule
namespace ἀ.xm
variable {E:Type uE} {I:Type uI} {V:Type uV} [σ E] [ο E] [σ I] [ο I]
 [ť V] [ų ζ V] [ϋ ζ V]
abbrev span (v:E ->V) (s:ν E):ć ζ V:=
 ċ ζ (v '' (s:Κ E))
omit [σ E] [ο E] [ϋ ζ V]in
lemma span_mono (v:E ->V) {s t:ν E} (h:s⊆t):span v s<=span v t:=
 UW (Set.image_mono h)
omit [σ E] [ϋ ζ V]in
lemma span_insert (v:E ->V) (s:ν E) (e:E):
  span v (ϝ e s)=ċ ζ (ϝ (v e) (v '' (s:Κ E))):=by
 simp only[span,Ud,Set.image_insert_eq]
omit [σ E] [ο E] [ϋ ζ V]in
lemma bK (v:E ->V) {s:ν E} {e:E} (he:e∈s):
 v e∈span v s:=Oa ⟨e,he,rfl⟩
omit [σ E] [ο E] [ϋ ζ V]in
lemma bG (v:E ->V) {s:ν E} {W:ć ζ V}:
  span v s<=W↔∀e∈s,v e∈W:=by
 rw[SS]
 constructor
 ·intro h e he;exact h ⟨e,he,rfl⟩
 ·rintro h x ⟨e,he,rfl⟩;exact h e he
omit [σ E] [ο E] [ϋ ζ V]in
lemma eo (v:E ->V) {s:ν E} (hs:Ā ζ v s):
  υ ζ (span v s)=s.card:=by
 have heq:Tv (λe:(s:Κ E)=>v e)=v '' (s:Κ E):=by
  ext x;simp
 have h:=Ux hs.linearIndependent
 change υ ζ (ċ ζ (Tv (λe:(s:Κ E)=>v e)))=_ at h
 rw [heq]at h
 simpa using h
omit [σ E] [ϋ ζ V]in
lemma rq (v:E ->V) {s:ν E}
  (hs:Ā ζ v s) {x:V} {l:E→₀ ζ}
  (hl:l∈Vy ζ ζ (s:Κ E))
  (hx:Nh ζ v l=x) {f:E} (hf:f∈l.support):
  x∉span v (s.erase f):=by
 intro h
 obtain ⟨l',hl',hx'⟩:=(MP ζ).mp h
 have Iu:l'∈Vy ζ ζ (s:Κ E):=by
  rw[Pp]at hl'⊢
  exact hl'.trans (ā _ _)
 have heq:l=l':=(linearIndepOn_iffₛ.mp hs) l hl l' Iu (hx.trans hx'.symm)
 have hz:l' f=0:=by
  apply Finsupp.notMem_support_iff.mp
  intro It
  have:=((Pp ζ l').mp hl') It
  simp at this
 exact (Qo.mp hf) (heq▸hz)
def Valid (v:E ->V) (F:I ->ν E):Prop:=
 (∀i,Ā ζ v (F i:Κ E))∧VG (λi j=>ϊ (F i) (F j))
abbrev State (v:E ->V) (I:Type uI2) [σ I]:={F:I ->ν E//Valid v F}
def eV {v:E ->V} (F:State v I):ℕ:=∑i,(F.1 i).card
def unused {v:E ->V} (F:State v I) (e:E):Prop:=∀i,e∉F.1 i
omit [σ E] [ο E] [σ I] [ο I] [ϋ ζ V]in
lemma vN (v:E ->V):Valid v (λ_:I=>∅):=by
 constructor
 ·intro i;simp
 ·intro i j h;simp
omit [σ E] [ο E] [ϋ ζ V]in
lemma pV {v:E ->V} (F:State v I) (i:I) (s:ν E)
  (hs:Ā ζ v (s:Κ E))
  (hd:∀j,j≠i ->ϊ s (F.1 j)):Valid v (Χ F.1 i s):=by
 constructor
 ·intro j
  by_cases h:j=i
  ·subst j;simpa using hs
  ·simpa[Ϧ h] using F.2.1 j
 ·intro j k hjk
  by_cases hj:j=i
  ·subst j
   simpa [Ϧ (Ϲ hjk)] using hd k (Ϲ hjk)
  ·by_cases hk:k=i
   ·subst k
    simpa [Ϧ hj] using (hd j hj).symm
   ·simpa[Ϧ hj,Ϧ hk] using F.2.2 hjk
omit [σ E] [ο I] [ϋ ζ V]in
lemma fS {v:E ->V} (F:State v I) {i:I} {s:ν E}
  (hs:s⊆F.1 i) {e:E} (he:unused F e):
  ∀j,j≠i ->ϊ (ϝ e s) (F.1 j):=by
 intro j hj
 rw [Finset.disjoint_insert_left]
 exact ⟨he j,(F.2.2 (Ϲ hj)).mono_left hs⟩
omit [σ E] [ο E] [ϋ ζ V]in
lemma sn {v:E ->V} (F:State v I) {i:I} {s:ν E}
  (h:Valid v (Χ F.1 i s)):
  eV (⟨Χ F.1 i s,h⟩:State v I)+(F.1 i).card=eV F+s.card:=by
 unfold eV
 have hsum:=Finset.sum_update_of_mem (Α i) (λj=>(F.1 j).card) s.card
 have heq:(λj=>((Χ F.1 i s) j).card)=
   Χ (λj=>(F.1 j).card) i s.card:=by
  ext j;by_cases hj:j=i<;>simp[hj,Ϧ]
 rw[heq]
 rw [<-ř _ _ (Α i)]
 rw [<-ř (ξ:ν I) _ (Α i)]
 simp only[ļ]
 have he:∑j∈ξ.erase i,
   Χ (λj=>(F.1 j).card) i s.card j=
   ∑j∈ξ.erase i,(F.1 j).card:=by
  apply Ρ rfl
  intro j hj
  exact Ϧ (Ð.mp hj).1 _ _
 rw[he]
 omega
omit [ο E] [ο I] [ϋ ζ V]in
lemma gN (v:E ->V):
  ∃F:State v I,∀F':State v I,eV F'<=eV F:=by
 classical
 let:σ (State v I):=Fintype.ofFinite _
 have hne:(ξ:ν (State v I)).Nonempty:=
  ⟨⟨λ_=>∅,vN v⟩,Α _⟩
 obtain ⟨F,_,hF⟩:=Pj (ξ:ν (State v I)) eV hne
 exact ⟨F,λF'=>hF F' (Α _)⟩
omit [σ E] [ϋ ζ V]in
lemma kX {v:E ->V} {F:State v I}
  (hF:∀F':State v I,eV F'<=eV F) {e:E} (he:unused F e) (i:I):
  v e∈span v (F.1 i):=by
 by_contra h
 have hs:Ā ζ v (ϝ e (F.1 i):ν E):=by
  simpa only[Ud] using (F.2.1 i).insert h
 have hv:=pV F i _ hs (fS F (Ý _) he)
 have hc:=sn F hv
 have hu:=hF ⟨_,hv⟩
 rw [Ng (he i)]at hc
 omega
def uo {v:E ->V} (F F':State v I):Prop:=
 ∃i e f,unused F e∧f∈F.1 i∧
  F'.1=Χ F.1 i (ϝ e ((F.1 i).erase f))
omit [σ E] [ϋ ζ V]in
lemma gb {v:E ->V} {F F':State v I} {i:I} {e f:E}
  (he:unused F e) (hf:f∈F.1 i)
  (h:F'.1=Χ F.1 i (ϝ e ((F.1 i).erase f))):unused F' f:=by
 intro j
 rw [h]
 by_cases hj:j=i
 ·subst j
  have hfe:f≠e:=by rintro rfl;exact he i hf
  simp [hfe]
 ·rw[Ϧ hj]
  exact λhfj=>Ϗ.mp (F.2.2 (Ϲ hj)) hf hfj
omit [σ E] [ϋ ζ V]in
lemma uo.xc {v:E ->V} {F F':State v I} (h:uo F F'):eV F'=eV F:=by
 obtain ⟨i,e,f,he,hf,heq⟩:=h
 have hv:Valid v (Χ F.1 i (ϝ e ((F.1 i).erase f))):=heq▸F'.2
 have hc:=sn F hv
 have zx:(⟨_,hv⟩:State v I)=F':=ñ heq.symm
 rw[zx,Ng (λhh=>he i (Ð.mp hh).2),
  OM hf]at hc
 have DU:=ϥ.mpr ⟨f,hf⟩
 omega
omit [σ E] [ϋ ζ V]in
lemma qk {v:E ->V} {F F':State v I}
  (h:Ŕ uo F F'):eV F'=eV F:=by
 induction h with
 | refl=>rfl
 | @tail F' F'' hr hm ih=>exact hm.xc.trans ih
omit [σ E] [ϋ ζ V]in
lemma qj {v:E ->V} {F F':State v I}
  (hF:∀G:State v I,eV G<=eV F)
  (h:Ŕ uo F F'):∀G:State v I,eV G<=eV F':=by
 intro G
 rw [qk h]
 exact hF G
def bc {v:E ->V} (F:State v I):ν E:=by
 classical
 exact ξ.filter λe=>∃F',Ŕ uo F F'∧unused F' e
omit [ϋ ζ V]in
lemma iF {v:E ->V} {F:State v I} {e:E}:
  e∈bc F↔∃F',Ŕ uo F F'∧unused F' e:=by
 classical
 simp[bc]
omit [ϋ ζ V]in
lemma ef {v:E ->V} {F F':State v I}
  (hF:∀G:State v I,eV G<=eV F)
  (hr:Ŕ uo F F') {e:E} (he:unused F' e) (i:I):
  v e∈span v (F'.1 i∩bc F):=by
 have hsp:=kX (qj hF hr) he i
 obtain ⟨l,hl,hle⟩:=(MP ζ).mp hsp
 apply (MP ζ).mpr
 refine ⟨l,?_,hle⟩
 rw [Pp]
 intro f hf
 have hfi:f∈F'.1 i:=(Pp ζ l).mp hl hf
 refine ϒ.mpr ⟨hfi,iF.mpr ?_⟩
 have hex:=rq v (F'.2.1 i) hl hle hf
 have hs:Ā ζ v (ϝ e ((F'.1 i).erase f):ν E):=by
  simpa only[Ud] using
   ((F'.2.1 i).mono (ā _ _)).insert hex
 have hv:=pV F' i _ hs
  (fS F' (ā _ _) he)
 let F'':State v I:=⟨_,hv⟩
 have hm:uo F' F'':=⟨i,e,f,he,hfi,rfl⟩
 exact ⟨F'',hr.tail hm,gb he hfi rfl⟩
omit [ϋ ζ V]in
lemma mL {v:E ->V} {F F' F'':State v I}
  (hF:∀G:State v I,eV G<=eV F)
  (hr:Ŕ uo F F') (hm:uo F' F'') (j:I):
  span v (F''.1 j∩bc F)=span v (F'.1 j∩bc F):=by
 obtain ⟨i,e,f,he,hf,hup⟩:=hm
 by_cases hji:j=i
 ·subst j
  have heU:v e∈span v (F'.1 i∩bc F):=ef hF hr he i
  have hfU:v f∈span v (F''.1 i∩bc F):=
   ef hF (hr.tail ⟨i,e,f,he,hf,hup⟩)
    (gb he hf hup) i
  apply Ϻ
  ·apply (bG v).mpr
   intro g hg
   have hgU:=(ϒ.mp hg).2
   have hg':=(ϒ.mp hg).1
   rw [hup,ļ]at hg'
   rcases Ϙ.mp hg' with rfl| hg'
   ·exact heU
   ·exact bK v (ϒ.mpr ⟨(Ð.mp hg').2,hgU⟩)
  ·apply (bG v).mpr
   intro g hg
   by_cases hgf:g=f
   ·subst g;exact hfU
   ·apply bK v
    apply ϒ.mpr
    refine ⟨?_,(ϒ.mp hg).2⟩
    rw [hup,ļ]
    exact Ż (Ð.mpr ⟨hgf,(ϒ.mp hg).1⟩)
 ·rw[hup,Ϧ hji]
omit [ϋ ζ V]in
lemma iZ {v:E ->V} {F F':State v I}
  (hF:∀G:State v I,eV G<=eV F)
  (hr:Ŕ uo F F') (i:I):
  span v (F'.1 i∩bc F)=span v (F.1 i∩bc F):=by
 induction hr with
 | refl=>rfl
 | @tail F' F'' hr hm ih=>exact (mL hF hr hm i).trans ih
omit [ϋ ζ V]in
lemma kG {v:E ->V} {F:State v I}
  (hF:∀G:State v I,eV G<=eV F) (i:I):
  span v (bc F)=span v (F.1 i∩bc F):=by
 apply Ϻ
 ·apply (bG v).mpr
  intro e he
  obtain ⟨F',hr,he'⟩:=iF.mp he
  rw [<-iZ hF hr i]
  exact ef hF hr he' i
 ·exact span_mono v Pe
omit [ϋ ζ V]in
lemma jo {v:E ->V} {F:State v I}
  (hF:∀G:State v I,eV G<=eV F):
  eV F=(ξ\bc F).card+
   Λ I*υ ζ (span v (bc F)):=by
 classical
 have xw:ξ\bc F=
   ξ.biUnion (λi=>F.1 i\bc F):=by
  ext e
  simp only[Φ,Α,ϱ,ϓ]
  constructor
  ·intro he
   have FL:∃i,e∈F.1 i:=by
    by_contra h
    have hu:unused F e:=by simpa only[unused,not_exists] using h
    exact he (iF.mpr ⟨F,Ss,hu⟩)
   obtain ⟨i,hi⟩:=FL
   exact ⟨i,hi,he⟩
  ·rintro ⟨i,hi,he⟩;exact he
 have GV:(↑(ξ:ν I):Κ I).PairwiseDisjoint
   (λi=>F.1 i\bc F):=by
  intro i _ j _ hij
  exact (F.2.2 hij).mono à à
 have yW (i:I):(F.1 i∩bc F).card=
   υ ζ (span v (bc F)):=by
  rw[kG hF i]
  exact (eo v ((F.2.1 i).mono PU)).symm
 rw[xw,Qf GV]
 calc
  eV F=∑i,((F.1 i\bc F).card+(F.1 i∩bc F).card):=by
   apply Ρ rfl
   intro i _
   exact (Finset.card_sdiff_add_card_inter _ _).symm
  _=(∑i,(F.1 i\bc F).card)+
    Λ I*υ ζ (span v (bc F)):=by
   simp_rw[yW,Á]
   simp
lemma om (v:E ->V)
  (xS:∀U:ν E,
   Λ I*υ ζ (span v ξ)<=
    (ξ\U).card+Λ I*υ ζ (span v U)):
  ∃F:State v I,∀i,span v (F.1 i)=span v ξ:=by
 obtain ⟨F,hF⟩:=gN (I:=I) v
 have hle (i:I):(F.1 i).card<=υ ζ (span v ξ):=by
  rw[<-eo v (F.2.1 i)]
  exact QL (span_mono v (ô _))
 have yZ:eV F=Λ I*υ ζ (span v ξ):=by
  apply Ϻ
  ·calc
    eV F<=∑_i:I,υ ζ (span v ξ):=
     Ο λi _=>hle i
    _=_:=by simp
  ·rw[jo hF]
   exact xS (bc F)
 have Aq (i:I):(F.1 i).card=υ ζ (span v ξ):=by
  apply (PS (λi (_:i∈(ξ:ν I))=>hle i)).mp ?_ i
   (Α i)
  simpa[eV] using yZ
 refine ⟨F,λi=>?_⟩
 apply Submodule.eq_of_le_of_finrank_eq (span_mono v (ô _))
 rw [eo v (F.2.1 i),Aq]
omit [σ E] [ϋ ζ V]in
lemma jS (v:E ->V) (T U:ν E):
  span (λe=>if e∈T then v e else 0) U=span v (U∩T):=by
 classical
 apply Ϻ
 ·apply (bG _).mpr
  intro e he
  by_cases heT:e∈T
  ·simp only[ϭ heT]
   exact bK v (ϒ.mpr ⟨he,heT⟩)
  ·simp[heT]
 ·apply (bG _).mpr
  intro e he
  have hm:=bK (λe=>if e∈T then v e else 0) (ϒ.mp he).1
  simpa only[ϭ (ϒ.mp he).2] using hm
lemma fA (v:E ->V) (T:ν E)
  (xS:∀U:ν E,U⊆T ->
   Λ I*υ ζ (span v T)<=
    (T\U).card+Λ I*υ ζ (span v U)):
  ∃F:I ->ν E,Valid v F∧∀i,F i⊆T∧span v (F i)=span v T:=by
 classical
 let w:E ->V:=λe=>if e∈T then v e else 0
 have Cz:∀U:ν E,Λ I*υ ζ (span w ξ)<=
   (ξ\U).card+Λ I*υ ζ (span w U):=by
  intro U
  have hw (A:ν E):span w A=span v (A∩T):=jS v T A
  rw [hw,hw,Vx]
  have h:=xS (U∩T) Pe
  apply h.trans
  apply Og
  apply ϛ
  intro e he
  simp only[Φ,ϒ,Α,ϱ]at he⊢
  tauto
 obtain ⟨F,hF⟩:=om (I:=I) w Cz
 have xC (i:I):F.1 i⊆T:=by
  intro e he
  have hz:=(F.2.1 i).ne_zero he
  by_contra h
  exact hz (by simp[w,h])
 refine ⟨F.1,⟨?_,F.2.2⟩,λi=>⟨xC i,?_⟩⟩
 ·intro i
  apply (F.2.1 i).congr
  intro e he
  simp [w,xC i he]
 ·have heq:=hF i
  simpa only[w,jS,Finset.inter_eq_left.mpr (xC i),Vx] using heq
end ἀ.xm
namespace ἀ.ἅ
variable {n m:ℕ} (G:ἅ n m)
abbrev aq (T:ν (κ m)):=xm.span G.ag T
def iv (T:ν (κ m)) (u v:κ n):Prop:=
 point u -point v∈G.aq T
lemma rE (T:ν (κ m)) (u:κ n):G.iv T u u:=by
 simp[iv]
lemma kK {T:ν (κ m)} {u v:κ n} (h:G.iv T u v):G.iv T v u:=by
 change point v -point u∈G.aq T
 simpa only[neg_sub] using (G.aq T).neg_mem h
lemma iV {T:ν (κ m)} {u v w:κ n}
  (huv:G.iv T u v) (hvw:G.iv T v w):G.iv T u w:=by
 change point u -point w∈G.aq T
 simpa only[Vp] using (G.aq T).add_mem huv hvw
def components (T:ν (κ m)):Setoid (κ n)where
 r:=G.iv T
 iseqv:=⟨G.rE T,G.kK,G.iV⟩
def rep (T:ν (κ m)) (u:κ n):κ n:=(Quotient.mk (G.components T) u).out
lemma kO (T:ν (κ m)) (u:κ n):G.iv T (G.rep T u) u:=
 Quotient.mk_out (s:=G.components T) u
lemma gp (T:ν (κ m)) (u v:κ n):G.rep T u=G.rep T v↔G.iv T u v:=by
 constructor
 ·intro h
  exact G.iV (G.kK (G.kO T u)) (h▸G.kO T v)
 ·intro h
  exact Ν Quotient.out (Quotient.sound h)
lemma iX (T:ν (κ m)) (u:κ n):G.rep T (G.rep T u)=G.rep T u:=
 (G.gp T _ _).mpr (G.kO T u)
lemma iW {T:ν (κ m)} {e:κ m} (he:e∈T):
 G.iv T (G.Ἃ e) (G.Ἄ e):=xm.bK G.ag he
lemma gC {T:ν (κ m)} {e:κ m} (he:e∈T):
  G.rep T (G.Ἃ e)=G.rep T (G.Ἄ e):=
 (G.gp T _ _).mpr (G.iW he)
abbrev ca (T:ν (κ m)) (u:κ n):κ n ->ζ:=
 point u -point (G.rep T u)
lemma qi (T:ν (κ m)) (u:κ n):G.ca T u∈G.aq T:=
 G.kK (G.kO T u)
lemma jA (T:ν (κ m)):
  VB ζ (λu:{u:κ n//G.rep T u≠u}=>G.ca T u):=by
 apply LinearIndependent.of_pairwise_dual_eq_zero_one _ (λu=>Ô u.1)
 ·intro u v huv
  have HT:u.1≠v.1:=λh=>huv (ñ h)
  have hru:u.1≠G.rep T v.1:=by
   intro h
   have:=G.iX T v.1
   rw [<-h]at this
   exact u.2 this
  simp[ca,point,HT,hru]
 ·intro u
  simp [ca,point,(Ϲ u.2)]
lemma oE (T:ν (κ m)):
  G.aq T=ċ ζ
   (Tv (λu:{u:κ n//G.rep T u≠u}=>G.ca T u)):=by
 classical
 apply Ϻ
 ·apply (xm.bG G.ag).mpr
  intro e he
  have Ad (u:κ n):G.ca T u∈ċ ζ
    (Tv (λu:{u:κ n//G.rep T u≠u}=>G.ca T u)):=by
   by_cases hu:G.rep T u=u
   ·simp[ca,hu]
   ·exact Oa ⟨⟨u,hu⟩,rfl⟩
  have h:=(ċ ζ _).sub_mem (Ad (G.Ἃ e)) (Ad (G.Ἄ e))
  have heq:G.ca T (G.Ἃ e) -G.ca T (G.Ἄ e)=G.ag e:=by
   dsimp[ca,ag]
   rw [G.gC he]
   abel
  rwa[heq]at h
 ·apply SS.mpr
  rintro x ⟨u,rfl⟩
  exact G.qi T u
def bo (T:ν (κ m)):ℕ:=(ξ.image (G.rep T)).card
lemma dh (T:ν (κ m)):
  υ ζ (G.aq T)=n -G.bo T:=by
 classical
 rw[G.oE,Ux (G.jA T),
  Fintype.card_subtype_compl]
 have heq:ξ.image (G.rep T)=ξ.filter (λu=>G.rep T u=u):=by
  ext u
  simp only[Ε,Α,ϱ,π]
  constructor
  ·rintro ⟨v,rfl⟩
   exact G.iX T v
  ·intro hu
   exact ⟨u,hu⟩
 simp only[bo,heq,ß,Fintype.card_subtype]
lemma fm (S:ν (κ n)) (v:κ n):
  (∑u∈S,Ô u:(κ n ->ζ)→ₗ[ζ] ζ) (point v)=
   if v∈S then 1 else 0:=by
 simp[UO,point,ľ,Vg]
lemma cK (T:ν (κ m)):
  G.Connected T↔∀u v,G.iv T u v:=by
 classical
 constructor
 ·intro xo u v
  by_contra huv
  let S:=ξ.filter (λw=>G.iv T w v)
  have hS:S.Nonempty:=⟨v,by simp[S,G.rE]⟩
  have zU:S≠ξ:=by
   intro heq
   have hu:u∈S:=heq▸Α u
   exact huv (by simpa[S] using hu)
  obtain ⟨e,he⟩:=xo S hS zU
  obtain ⟨heT,GQ⟩:=π.mp he
  rcases GQ with ⟨hl,hr⟩| ⟨hr,hl⟩
  ·have hl':G.iv T (G.Ἃ e) v:=by simpa[S] using hl
   have hr':=G.iV (G.kK (G.iW heT)) hl'
   exact hr (by simpa[S] using hr')
  ·have hr':G.iv T (G.Ἄ e) v:=by simpa[S] using hr
   have hl':=G.iV (G.iW heT) hr'
   exact hl (by simpa[S] using hl')
 ·intro zx S hS zU
  by_contra xS
  have yd:G.cut T S=∅:=MU.mp xS
  let f:(κ n ->ζ)→ₗ[ζ] ζ:=∑u∈S,Ô u
  have Bh:G.aq T<=Ta f:=by
   apply (xm.bG G.ag).mpr
   intro e he
   have EJ:G.Ἃ e∈S↔G.Ἄ e∈S:=by
    have h:¬((G.Ἃ e∈S∧G.Ἄ e∉S)∨
      (G.Ἄ e∈S∧G.Ἃ e∉S)):=by
     intro hc
     have:e∈G.cut T S:=π.mpr ⟨he,hc⟩
     simp [yd]at this
    tauto
   change f (G.ag e)=0
   rw [ag,Ù]
   change (∑u∈S,Ô u:(κ n ->ζ)→ₗ[ζ] ζ) (point (G.Ἃ e)) -
    (∑u∈S,Ô u:(κ n ->ζ)→ₗ[ζ] ζ) (point (G.Ἄ e))=0
   simp only[fm]
   simp only[EJ,Ů]
  obtain ⟨u,hu⟩:=hS
  have hv:∃v,v∉S:=by
   by_contra h
   push Not at h
   exact zU (Ug h)
  obtain ⟨v,hv⟩:=hv
  have hz:=Bh (zx u v)
  change f (point u -point v)=0 at hz
  rw [Ù]at hz
  change (∑w∈S,Ô w:(κ n ->ζ)→ₗ[ζ] ζ) (point u) -
   (∑w∈S,Ô w:(κ n ->ζ)→ₗ[ζ] ζ) (point v)=0 at hz
  simp[fm,hu,hv]at hz
lemma gO {T U:ν (κ m)}
  (h:G.aq T=G.aq U) (hT:G.Connected T):G.Connected U:=by
 rw[G.cK]at hT⊢
 intro u v
 change point u -point v∈G.aq U
 rw [<-h]
 exact hT u v
lemma aG (T:ν (κ m)):
  G.SpanningTree T↔G.Connected T∧Ā ζ G.ag (T:Κ (κ m)):=by
 constructor
 ·rintro ⟨xo,yf⟩
  refine ⟨xo,RF.mpr ?_⟩
  intro e he Iz
  have hd:G.ag e∈G.aq (T.erase e):=by
   simpa only[aq,xm.span,VW] using Iz
  have heq:G.aq T=G.aq (T.erase e):=by
   calc
    G.aq T=G.aq (ϝ e (T.erase e)):=by rw[UL he]
    _=G.aq (T.erase e):=by
     change xm.span G.ag (ϝ e (T.erase e))=_
     rw [xm.span_insert,Submodule.span_insert_eq_span hd]
  exact yf e he (G.gO heq xo)
 ·rintro ⟨xo,EI⟩
  refine ⟨xo,λe he IA=>?_⟩
  have hnot:=RF.mp EI e he
  apply hnot
  have zx:=(G.cK (T.erase e)).mp IA (G.Ἃ e) (G.Ἄ e)
  simpa only[iv,ag,aq,xm.span,VW] using zx
lemma di (hn:0<n) (T:ν (κ m)):0<G.bo T:=by
 apply ϥ.mpr
 exact ⟨G.rep T ⟨0,hn⟩,Ε.mpr ⟨⟨0,hn⟩,Α _,rfl⟩⟩
lemma fT (T:ν (κ m)):G.bo T<=n:=by
 exact (Ť).trans_eq (á.trans (ß n))
lemma ks {T:ν (κ m)} (hn:0<n) (hc:G.Connected T):
  G.bo T=1:=by
 apply TD.mpr
 let u:κ n:=⟨0,hn⟩
 refine ⟨G.rep T u,?_⟩
 ext v
 constructor
 ·intro hv
  obtain ⟨w,_,rfl⟩:=Ε.mp hv
  exact ϖ.mpr ((G.gp T w u).mpr ((G.cK T).mp hc w u))
 ·intro hv
  have hv':=ϖ.mp hv
  subst v
  exact Ε.mpr ⟨u,Α _,rfl⟩
lemma jq {T:ν (κ m)} (hn:0<n) (hc:G.Connected T):
  υ ζ (G.aq T)=n -1:=by
 rw[G.dh,G.ks hn hc]
lemma jM {T:ν (κ m)} (hn:0<n) (hT:G.SpanningTree T):T.card=n -1:=by
 rw[<-xm.eo G.ag ((G.aG T).mp hT).2]
 exact G.jq hn hT.1
def Ἆ (T:ν (κ m)) (p:κ n ->κ n):ν (κ m):=
 T.filter λe=>p (G.Ἃ e)≠p (G.Ἄ e)
def aZ (p:κ n ->κ n):ℕ:=(ξ.image p).card
def ar (T:ν (κ m)) (r:ℕ):Prop:=
 ∃F:κ r ->ν (κ m),
  (∀i,F i⊆T∧G.SpanningTree (F i))∧VG (λi j=>ϊ (F i) (F j))
lemma cj {T:ν (κ m)}
  (hc:G.bo T=1):G.Connected T:=by
 rw[G.cK]
 have ⟨v,hv⟩:=TD.mp hc
 intro a b
 have ha:G.rep T a∈ξ.image (G.rep T):=
  Ε.mpr ⟨a,Α _,rfl⟩
 have hb:G.rep T b∈ξ.image (G.rep T):=
  Ε.mpr ⟨b,Α _,rfl⟩
 rw[hv,ϖ]at ha hb
 exact (G.gp T a b).mp (ha.trans hb.symm)
lemma es (T U:ν (κ m)):
  G.Ἆ T (G.rep U)⊆T\U:=by
 intro e he
 obtain ⟨heT,hec⟩:=π.mp he
 exact Φ.mpr ⟨heT,λheU=>hec (G.gC heU)⟩
lemma kr (T:ν (κ m)):G.Ἆ T (G.rep T)=∅:=by
 apply RH
 intro e he
 have:=G.es T T he
 simp at this
lemma gr (T:ν (κ m)) {r:ℕ} (hr:0<r) (hn:0<n)
  (hp:∀p:κ n ->κ n,r*(aZ p -1)<=(G.Ἆ T p).card):
  G.ar T r:=by
 have hc:G.Connected T:=by
  have h:=hp (G.rep T)
  rw [G.kr,SB]at h
  change r*(G.bo T -1)<=0 at h
  have xB:=G.di hn T
  have hz:G.bo T -1=0:=by nlinarith
  exact G.cj (by omega)
 have Cz:∀U:ν (κ m),U⊆T ->
   Λ (κ r)*υ ζ (xm.span G.ag T)<=
    (T\U).card+Λ (κ r)*υ ζ (xm.span G.ag U):=by
  intro U hUT
  change Λ (κ r)*υ ζ (G.aq T)<=
   (T\U).card+Λ (κ r)*υ ζ (G.aq U)
  rw[ß,G.jq hn hc,G.dh]
  have DQ:=hp (G.rep U)
  have xZ:=ϛ (G.es T U)
  have hcp:=G.di hn U
  have JO:=G.fT U
  change r*(G.bo U -1)<=(G.Ἆ T (G.rep U)).card at DQ
  have Iq:n -1=(G.bo U -1)+(n -G.bo U):=by omega
  rw [Iq,Wo]
  exact Og (DQ.trans xZ) _
 obtain ⟨F,hv,hF⟩:=xm.fA G.ag T Cz
 refine ⟨F,λi=>?_,hv.2⟩
 refine ⟨(hF i).1,(G.aG (F i)).mpr ⟨?_,hv.1 i⟩⟩
 exact G.gO (hF i).2.symm hc
lemma pe (T:ν (κ m)) (p:κ n ->κ n):
  (∑c∈ξ.image p,(G.cut T (ξ.filter (p ·=c))).card)=
   2*(G.Ἆ T p).card:=by
 classical
 simp only[cut,Ἆ,ş,Ã,
  π,Α,ϱ]
 rw[ü]
 calc
  _=∑e∈T,if p (G.Ἃ e)≠p (G.Ἄ e)then 2 else 0:=by
   apply Ρ rfl
   intro e he
   by_cases h:p (G.Ἃ e)=p (G.Ἄ e)
   ·simp[h]
   ·rw[ϭ h]
    have hl:p (G.Ἃ e)∈ξ.image p:=Ε.mpr ⟨_,Α _,rfl⟩
    have hr:p (G.Ἄ e)∈ξ.image p:=Ε.mpr ⟨_,Α _,rfl⟩
    rw [Finset.sum_eq_add (p (G.Ἃ e)) (p (G.Ἄ e)) h]
    ·simp[h,Ϲ h]
    ·intro c hc hh
     simp [Ϲ hh.1,Ϲ hh.2]
    ·exact λhh=>(hh hl).elim
    ·exact λhh=>(hh hr).elim
  _=_:=by rw[ϙ];apply Ρ rfl;intros;split_ifs<;>omega
lemma lL (p:κ n ->κ n) (hp:1<aZ p) (c:κ n):
  ξ.filter (p ·=c)≠ξ:=by
 intro h
 have him:ξ.image p⊆{c}:=by
  intro d hd
  obtain ⟨v,hv,rfl⟩:=Ε.mp hd
  have hv':v∈ξ.filter (p ·=c):=by rw[h];exact Α v
  simpa using hv'
 have:aZ p<=1:=by simpa[aZ] using ϛ him
 omega
lemma jm {r:ℕ} (hr:0<r) (hn:0<n)
  (hc:G.aC (2*r)):G.ar ξ r:=by
 apply G.gr _ hr hn
 intro p
 by_cases hp:aZ p<=1
 ·have:aZ p -1=0:=by omega
  simp [this]
 have hp':1<aZ p:=by omega
 have hsum:(∑c∈ξ.image p,2*r)<=
   ∑c∈ξ.image p,(G.cut ξ (ξ.filter (p ·=c))).card:=by
  apply Ο
  intro c hc'
  obtain ⟨v,hv,rfl⟩:=Ε.mp hc'
  exact hc _ ⟨v,by simp⟩ (lL p hp' _)
 rw[G.pe]at hsum
 simp only[Ç,ϔ]at hsum
 change aZ p*(2*r)<=_ at hsum
 have:r*aZ p<=(G.Ἆ ξ p).card:=by nlinarith
 exact (Nat.mul_le_mul_left r (Nat.sub_le _ _)).trans this
lemma gJ {U:ν (κ m)} {p:κ n ->κ n}
  (hp:∀e∈U,p (G.Ἃ e)=p (G.Ἄ e)) {u v:κ n}
  (huv:G.iv U u v):p u=p v:=by
 classical
 by_contra h
 let S:=ξ.filter (λw=>p w=p u)
 let f:(κ n ->ζ)→ₗ[ζ] ζ:=∑w∈S,Ô w
 have Bh:G.aq U<=Ta f:=by
  apply (xm.bG G.ag).mpr
  intro e he
  change f (G.ag e)=0
  rw [ag,Ù]
  change (∑w∈S,Ô w:(κ n ->ζ)→ₗ[ζ] ζ) (point (G.Ἃ e)) -
   (∑w∈S,Ô w:(κ n ->ζ)→ₗ[ζ] ζ) (point (G.Ἄ e))=0
  simp[fm,S,hp e he]
 have hz:=Bh huv
 change f (point u -point v)=0 at hz
 rw [Ù]at hz
 change (∑w∈S,Ô w:(κ n ->ζ)→ₗ[ζ] ζ) (point u) -
  (∑w∈S,Ô w:(κ n ->ζ)→ₗ[ζ] ζ) (point v)=0 at hz
 simp[fm,S,Ϲ h]at hz
lemma iD {U:ν (κ m)} {p:κ n ->κ n}
  (hp:∀e∈U,p (G.Ἃ e)=p (G.Ἄ e)):
  aZ p<=G.bo U:=by
 apply Finset.card_le_card_of_surjOn p
 intro c hc
 obtain ⟨v,hv,rfl⟩:=Ε.mp hc
 exact ⟨G.rep U v,Ε.mpr ⟨v,Α _,rfl⟩,
  G.gJ hp (G.kO U v)⟩
lemma mB {T:ν (κ m)} (hn:0<n)
  (hT:G.SpanningTree T) (p:κ n ->κ n):
  aZ p -1<=(G.Ἆ T p).card:=by
 classical
 let U:=T\G.Ἆ T p
 have hUT:U⊆T:=à
 have hUi:=((G.aG T).mp hT).2.mono hUT
 have yW:=xm.eo G.ag hUi
 change υ ζ (G.aq U)=U.card at yW
 rw [G.dh]at yW
 have hc:=G.iD (U:=U) (p:=p) (by
  intro e he
  obtain ⟨heT,hec⟩:=Φ.mp he
  by_contra h
  exact hec (π.mpr ⟨heT,h⟩))
 have xu:U.card+(G.Ἆ T p).card=T.card:=
  OJ (ϕ _ _)
 rw[G.jM hn hT]at xu
 have hle:=G.fT U
 omega
lemma gL {T:ν (κ m)} {r:ℕ} (hn:0<n)
  (yI:G.ar T r) (p:κ n ->κ n):
  r*(aZ p -1)<=(G.Ἆ T p).card:=by
 classical
 obtain ⟨F,hF,hd⟩:=yI
 have xE:(↑(ξ:ν (κ r)):Κ (κ r)).PairwiseDisjoint
   (λi=>G.Ἆ (F i) p):=by
  intro i hi j hj hij
  exact Nn (ϕ _ _)
   (Nf (ϕ _ _) (hd hij))
 have xC:ξ.biUnion (λi=>G.Ἆ (F i) p)⊆G.Ἆ T p:=by
  apply Tk.mpr
  intro i hi
  exact Qx _ (hF i).1
 have hc:=ϛ xC
 rw [Qf xE]at hc
 have ht:(∑i:κ r,(aZ p -1))<=
   ∑i:κ r,(G.Ἆ (F i) p).card:=
  Ο (λi hi=>G.mB hn (hF i).2 p)
 simpa using ht.trans hc
end ἀ.ἅ
end ἁ
namespace ἁ
universe uE uI uV uE2 uV2
namespace ἀ.ἅ
open Finset Submodule
variable {n m:ℕ} (G:ἅ n m)
def internal (F:ν (κ m)) (A:ν (κ n)):ν (κ m):=
 F.filter (λe=>G.Ἃ e∈A∧G.Ἄ e∈A)
def cr (A:ν (κ n)) (F:ν (κ m)):Prop:=
 ∀u∈A,∀v∈A,G.iv F u v
def xh (A:ν (κ n)) (F:ν (κ m)):Prop:=
 F⊆G.internal ξ A∧G.cr A F∧Ā ζ G.ag (F:Κ (κ m))
def bE (F:ν (κ m)) (q:ℕ) (A:ν (κ n)):Prop:=
 ∃T:κ q ->ν (κ m),
  (∀i,T i⊆G.internal F A∧G.cr A (T i))∧
  ∀⦃i j⦄,i≠j ->ϊ (T i) (T j)
lemma dX {A:ν (κ n)} {F T:ν (κ m)}
  (h:G.aq F<=G.aq T) (hc:G.cr A F):G.cr A T:=by
 intro u hu v hv
 exact h (hc u hu v hv)
lemma rZ {A:ν (κ n)} {F T:ν (κ m)}
  (h:F⊆T) (hc:G.cr A F):G.cr A T:=
 G.dX (xm.span_mono G.ag h) hc
lemma iG (F:ν (κ m)):
  ∃T⊆F,Ā ζ G.ag (T:Κ (κ m))∧G.aq T=G.aq F:=by
 classical
 let h:Ā ζ G.ag (∅:Κ (κ m)):=linearIndepOn_empty ζ G.ag
 let U:=h.extend (Rj (F:Κ (κ m)))
 refine ⟨U.toFinset,?_,?_,?_⟩
 ·intro e he
  exact h.extend_subset (Rj (F:Κ (κ m))) (Set.mem_toFinset.mp he)
 ·simpa only[Wf] using h.linearIndepOn_extend (Rj (F:Κ (κ m)))
 ·simpa only[aq,xm.span,Wf] using
   h.span_image_extend_eq_span_image (Rj (F:Κ (κ m)))
lemma nA (F:ν (κ m)) (q:ℕ) (A:ν (κ n)):
  G.bE F q A↔∃T:κ q ->ν (κ m),
   (∀i,T i⊆F∧G.xh A (T i))∧
   ∀⦃i j⦄,i≠j ->ϊ (T i) (T j):=by
 classical
 constructor
 ·rintro ⟨T,hT,hd⟩
  choose U hU hi hs using λi=>G.iG (T i)
  refine ⟨U,λi=>⟨?_,?_,?_,hi i⟩,λi j hij=>
   Nn (hU i) (Nf (hU j) (hd hij))⟩
  ·exact (hU i).trans ((hT i).1.trans (ϕ _ _))
  ·intro e he
   exact π.mpr ⟨Α _,(π.mp ((hT i).1 (hU i he))).2⟩
  ·exact G.dX (le_of_eq (hs i).symm) (hT i).2
 ·rintro ⟨T,hT,hd⟩
  refine ⟨T,λi=>⟨?_,(hT i).2.2.1⟩,hd⟩
  intro e he
  exact π.mpr ⟨(hT i).1 he,(π.mp ((hT i).2.1 he)).2⟩
lemma ej (F:ν (κ m)) (q:ℕ) (u:κ n):
  G.bE F q {u}:=by
 refine ⟨λ_=>∅,λi=>⟨ł _,?_⟩,λ_ _ _=>UK _⟩
 intro v hv w hw
 simp only[ϖ]at hv hw
 subst v;subst w
 exact G.rE _ _
lemma mJ {F F':ν (κ m)} {q:ℕ} {A:ν (κ n)}
  (h:F⊆F') (hp:G.bE F q A):G.bE F' q A:=by
 obtain ⟨T,hT,hd⟩:=hp
 exact ⟨T,λi=>⟨(hT i).1.trans (Qx _ h),(hT i).2⟩,hd⟩
lemma vQ {A:ν (κ n)} {T U:ν (κ m)}
  (hT:G.cr A T):G.aq U<=G.aq (T∪(U\G.internal ξ A)):=by
 apply (xm.bG G.ag).mpr
 intro e he
 by_cases ha:e∈G.internal ξ A
 ·have heA:=(π.mp ha).2
  exact xm.span_mono G.ag Pu (hT _ heA.1 _ heA.2)
 ·exact xm.bK G.ag (Ľ _ (Φ.mpr ⟨he,ha⟩))
lemma kS {F:ν (κ m)} {q:ℕ} {A B:ν (κ n)}
  (hA:G.bE F q A) (hB:G.bE F q B) (hAB:(A∩B).Nonempty):
  G.bE F q (A∪B):=by
 classical
 obtain ⟨T,hT,hdT⟩:=hA
 obtain ⟨U,hU,hdU⟩:=hB
 obtain ⟨w,hw⟩:=hAB
 obtain ⟨hwA,hwB⟩:=ϒ.mp hw
 let W:=λi=>T i∪(U i\G.internal ξ A)
 have xo (i:κ q):G.cr (A∪B) (W i):=by
  have h1:G.cr A (W i):=G.rZ Pu (hT i).2
  have h2:G.cr B (W i):=G.dX (G.vQ (hT i).2) (hU i).2
  have hs:∀v∈A∪B,G.iv (W i) v w:=by
   intro v hv
   rcases ώ.mp hv with hv| hv
   ·exact h1 v hv w hwA
   ·exact h2 v hv w hwB
  intro u hu v hv
  exact G.iV (hs u hu) (G.kK (hs v hv))
 refine ⟨W,λi=>⟨?_,xo i⟩,?_⟩
 ·intro e he
  rcases ώ.mp he with he| he
  ·obtain ⟨heF,hl,hr⟩:=π.mp ((hT i).1 he)
   exact π.mpr ⟨heF,ĕ _ hl,ĕ _ hr⟩
  ·obtain ⟨heF,hl,hr⟩:=π.mp ((hU i).1 (Φ.mp he).1)
   exact π.mpr ⟨heF,Ľ _ hl,Ľ _ hr⟩
 ·intro i j hij
  apply Ϗ.mpr
  intro e he hi
  rcases ώ.mp he with he| he<;>rcases ώ.mp hi with hi| hi
  ·exact Ϗ.mp (hdT hij) he hi
  ·exact (Φ.mp hi).2 (π.mpr ⟨Α _,(π.mp ((hT i).1 he)).2⟩)
  ·exact (Φ.mp he).2 (π.mpr ⟨Α _,(π.mp ((hT j).1 hi)).2⟩)
  ·exact Ϗ.mp (hdU hij) (Φ.mp he).1 (Φ.mp hi).1
def cq (F:ν (κ m)) (q:ℕ) (A:ν (κ n)):Prop:=
 A.Nonempty∧G.bE F q A∧
  ∀B,A⊆B ->G.bE F q B ->B=A
def av (F:ν (κ m)) (q:ℕ):ν (ν (κ n)):=
 by classical exact ξ.filter (G.cq F q)
lemma dI {F:ν (κ m)} {q:ℕ} {A:ν (κ n)}
  (hA:A.Nonempty) (hp:G.bE F q A):
  ∃B,A⊆B∧G.cq F q B:=by
 classical
 let C:ν (ν (κ n)):=ξ.filter (λB=>A⊆B∧G.bE F q B)
 have hC:A∈C:=by simp[C,hp]
 obtain ⟨B,hB,xN⟩:=Pj C card ⟨A,hC⟩
 obtain ⟨hAB,hpB⟩:=(π.mp hB).2
 refine ⟨B,hAB,hA.mono hAB,hpB,?_⟩
 intro D hBD hpD
 have hD:D∈C:=π.mpr ⟨Α _,hAB.trans hBD,hpD⟩
 exact (PK hBD (xN D hD)).symm
lemma cn {F:ν (κ m)} {q:ℕ} {A B:ν (κ n)}
  (hA:G.cq F q A) (hB:G.cq F q B):A=B∨ϊ A B:=by
 classical
 by_cases h:ϊ A B
 ·exact Γ h
 ·have hne:(A∩B).Nonempty:=QU.mp h
  have hp:=G.kS hA.2.1 hB.2.1 hne
  exact Θ ((hA.2.2 _ Pu hp).symm.trans (hB.2.2 _ Sn hp))
lemma nF {F:ν (κ m)} {q:ℕ} {A B:ν (κ n)}
  (hA:G.cq F q A) (hB:G.bE F q B) (hAB:(A∩B).Nonempty):B⊆A:=by
 have heq:=hA.2.2 _ Pu (G.kS hA.2.1 hB hAB)
 exact heq▸Sn
lemma cy (F:ν (κ m)) (q:ℕ):
  (∀A∈G.av F q,A.Nonempty∧G.bE F q A)∧
  ((G.av F q:ν (ν (κ n))):Κ (ν (κ n))).Pairwise ϊ∧
  (G.av F q).biUnion id=ξ:=by
 classical
 refine ⟨?_,?_,?_⟩
 ·intro A hA
  exact ⟨(π.mp hA).2.1,(π.mp hA).2.2.1⟩
 ·intro A hA B hB hne
  exact (G.cn (π.mp hA).2 (π.mp hB).2).resolve_left hne
 ·apply Ug
  intro v
  obtain ⟨B,hvB,hB⟩:=G.dI (Ÿ v) (G.ej F q v)
  exact ϓ.mpr ⟨B,π.mpr ⟨Α _,hB⟩,hvB (ŝ v)⟩
lemma mH {F F':ν (κ m)} {q:ℕ} (h:F⊆F'):
  ∀A∈G.av F q,∃B∈G.av F' q,A⊆B:=by
 classical
 intro A hA
 obtain ⟨hne,hp,xN⟩:=(π.mp hA).2
 obtain ⟨B,hAB,hB⟩:=G.dI hne (G.mJ h hp)
 exact ⟨B,π.mpr ⟨Α _,hB⟩,hAB⟩
lemma lg (T:ν (κ m)):G.cr ξ T↔G.Connected T:=by
 rw[G.cK]
 simp only[cr,Α,forall_const]
lemma eX (F:ν (κ m)) (q:ℕ):
  G.bE F q ξ↔G.ar F q:=by
 rw[G.nA]
 constructor
 ·rintro ⟨T,hT,hd⟩
  refine ⟨T,λi=>⟨(hT i).1,?_⟩,hd⟩
  exact (G.aG _).mpr
   ⟨(G.lg _).mp (hT i).2.2.1,(hT i).2.2.2⟩
 ·rintro ⟨T,hT,hd⟩
  refine ⟨T,λi=>⟨(hT i).1,?_,?_,?_⟩,hd⟩
  ·simp[internal]
  ·exact (G.lg _).mpr (hT i).2.1
  ·exact ((G.aG _).mp (hT i).2).2
def gl (A:ν (κ n)):(κ n ->ζ)→ₗ[ζ] (κ n ->ζ)where
 toFun x v:=if v∈A then x v else 0
 map_add' x y:=by ext v;by_cases hv:v∈A<;>simp[hv]
 map_smul' c x:=by ext v;by_cases hv:v∈A<;>simp[hv]
lemma dG (A:ν (κ n)) (u:κ n):
  gl A (point u)=if u∈A then point u else 0:=by
 ext v
 by_cases hu:u∈A<;>by_cases hv:v∈A<;>by_cases h:v=u<;>
  simp_all[gl,point]
lemma uG {F:ν (κ m)} {A:ν (κ n)}
  (h:∀e∈F,G.Ἃ e∈A↔G.Ἄ e∈A) {x:κ n ->ζ}
  (hx:x∈G.aq F):gl A x∈G.aq (G.internal F A):=by
 induction hx using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨e,he,rfl⟩:=hx
  have he':e∈F:=he
  rw [ag,Ù,dG,dG]
  by_cases hl:G.Ἃ e∈A
  ·simp only[ϭ hl,ϭ ((h e he').mp hl)]
   exact xm.bK G.ag (π.mpr ⟨he',hl,(h e he').mp hl⟩)
  ·simp[hl,not_congr (h e he')|>.mp hl]
 | zero=>simp
 | add x y hx hy ihx ihy=>simpa only[Ĉ] using add_mem ihx ihy
 | smul c x hx ih=>simpa only[ĝ] using Rz _ c ih
lemma uK {F:ν (κ m)} {A:ν (κ n)}
  (h:∀e∈F,G.Ἃ e∈A↔G.Ἄ e∈A) {u v:κ n}
  (hu:u∈A) (hv:v∈A) (hs:G.iv F u v):G.iv (G.internal F A) u v:=by
 have hp:=G.uG h hs
 change point u -point v∈G.aq (G.internal F A)
 simpa only[Ù,dG,ϭ hu,ϭ hv] using hp
end ἀ.ἅ
namespace ἀ.xm
open Finset Submodule
variable {E:Type uE} {I:Type uI} {V:Type uV} [σ E] [ο E] [σ I] [ο I]
 [ť V] [ų ζ V] [ϋ ζ V]
omit [ϋ ζ V]in
lemma lM (v:E ->V) (T:ν E):
  ∃(F:I ->ν E) (U:ν E),Valid v F∧
   (∀i,F i⊆T)∧U⊆T∧
   (∀i,span v U=span v (F i∩U))∧
   (∑i,(F i).card)=(T\U).card+Λ I*υ ζ (span v U):=by
 classical
 let w:E ->V:=λe=>if e∈T then v e else 0
 obtain ⟨F,hF⟩:=gN (I:=I) w
 have xC (i:I):F.1 i⊆T:=by
  intro e he
  have hz:=(F.2.1 i).ne_zero he
  by_contra h
  exact hz (by simp[w,h])
 let U:=bc F∩T
 have AI {e:E} (he:e∉T):e∈bc F:=by
  apply iF.mpr
  refine ⟨F,Ss,?_⟩
  intro i hi
  exact he (xC i hi)
 have Ad:ξ\bc F=T\U:=by
  ext e
  simp only[Φ,Α,ϱ,U,ϒ]
  constructor
  ·intro h;exact ⟨by_contra (λhe=>h (AI he)),λhe=>h he.1⟩
  ·rintro ⟨hT,h⟩ hr;exact h ⟨hr,hT⟩
 refine ⟨F.1,U,⟨?_,F.2.2⟩,xC,Pe,?_,?_⟩
 ·intro i
  apply (F.2.1 i).congr
  intro e he;simp[w,xC i he]
 ·intro i
  have hs:=kG hF i
  change span v (bc F∩T)=span v (F.1 i∩(bc F∩T))
  rw [<-inter_assoc]
  simpa only[w,jS] using hs
 ·have hc:=jo hF
  rw [Ad]at hc
  change eV F=(T\U).card+Λ I*
   υ ζ (span (λe=>if e∈T then v e else 0) (bc F))at hc
  rw[jS]at hc
  exact hc
end ἀ.xm
namespace ἀ.ἅ
open Finset Submodule
variable {n m:ℕ} (G:ἅ n m)
lemma fw {F U:ν (κ m)} {q:ℕ}
  {T:κ q ->ν (κ m)} (hT:∀i,T i⊆F)
  (hd:∀⦃i j⦄,i≠j ->ϊ (T i) (T j))
  (hs:∀i,G.aq U=G.aq (T i∩U)) (v:κ n):
  G.bE F q (ξ.filter (λw=>G.rep U w=G.rep U v)):=by
 let A:=ξ.filter (λw=>G.rep U w=G.rep U v)
 refine ⟨λi=>G.internal (T i∩U) A,λi=>⟨?_,?_⟩,?_⟩
 ·exact Qx _ (PU.trans (hT i))
 ·intro u hu w hw
  have hu':G.rep U u=G.rep U v:=(π.mp hu).2
  have hw':G.rep U w=G.rep U v:=(π.mp hw).2
  have hh:G.iv (T i∩U) u w:=by
   rw[iv,<-hs i]
   exact (G.gp U u w).mp (hu'.trans hw'.symm)
  refine G.uK ?_ hu hw hh
  intro e he
  simp only[A,π,Α,ϱ,G.gC (ϒ.mp he).2]
 ·intro i j hij
  exact Nn (ϕ _ _|>.trans PU)
   (Nf (ϕ _ _|>.trans PU) (hd hij))
def partOf (F:ν (κ m)) (q:ℕ) (v:κ n):ν (κ n):=
 Ox (G.dI (Ÿ v) (G.ej F q v))
lemma aU (F:ν (κ m)) (q:ℕ) (v:κ n):
  v∈G.partOf F q v∧G.cq F q (G.partOf F q v):=by
 have h:=ż (G.dI (Ÿ v) (G.ej F q v))
 exact ⟨h.1 (ŝ _),h.2⟩
lemma kg (F:ν (κ m)) (q:ℕ) (u v:κ n):
  G.partOf F q u=G.partOf F q v↔u∈G.partOf F q v:=by
 constructor
 ·intro h;rw[<-h];exact (G.aU F q u).1
 ·intro h
  rcases G.cn (G.aU F q u).2 (G.aU F q v).2 with heq| hd
  ·exact heq
  ·exact Sj (Ϗ.mp hd (G.aU F q u).1 h)
lemma gs {F:ν (κ m)} {q:ℕ} {A:ν (κ n)}
  (hA:G.cq F q A) {v:κ n} (hv:v∈A):G.partOf F q v=A:=by
 rcases G.cn (G.aU F q v).2 hA with heq| hd
 ·exact heq
 ·exact Sj (Ϗ.mp hd (G.aU F q v).1 hv)
def aW (F:ν (κ m)) (q:ℕ) (v:κ n):κ n:=
 (G.partOf F q v).min' (G.aU F q v).2.1
lemma gD (F:ν (κ m)) (q:ℕ) (v:κ n):
 G.aW F q v∈G.partOf F q v:=min'_mem _ _
lemma cI (F:ν (κ m)) (q:ℕ) (u v:κ n):
  G.aW F q u=G.aW F q v↔G.partOf F q u=G.partOf F q v:=by
 constructor
 ·intro h
  rcases G.cn (G.aU F q u).2 (G.aU F q v).2 with heq| hd
  ·exact heq
  ·exact Sj (Ϗ.mp hd (G.gD F q u) (h▸G.gD F q v))
 ·intro h
  unfold aW
  congr 1
lemma nv (F:ν (κ m)) (q:ℕ) (v:κ n):
  G.aW F q (G.aW F q v)=G.aW F q v:=by
 apply (G.cI F q _ _).mpr
 exact (G.kg F q _ _).mpr (G.gD F q v)
lemma fL (F:ν (κ m)) (q:ℕ):
  aZ (G.aW F q)=(G.av F q).card:=by
 classical
 apply card_bij (λv _=>G.partOf F q v)
 ·intro v hv
  exact π.mpr ⟨Α _,(G.aU F q v).2⟩
 ·intro u hu v hv heq
  obtain ⟨a,ha,rfl⟩:=Ε.mp hu
  obtain ⟨b,hb,rfl⟩:=Ε.mp hv
  have h:=(G.cI F q _ _).mpr heq
  simpa only[G.nv] using h
 ·intro A hA
  have hm:G.cq F q A:=(π.mp hA).2
  obtain ⟨v,hv⟩:=hm.1
  refine ⟨G.aW F q v,Ε.mpr ⟨v,Α _,rfl⟩,?_⟩
  have heq:=G.gs hm hv
  exact (G.kg F q _ _).mpr (G.gD F q v)|>.trans heq
end ἀ.ἅ
namespace ἀ.xm
open Finset Submodule
variable {E:Type uE2} {V:Type uV2} [σ E] [ο E]
 [ť V] [ų ζ V] [ϋ ζ V]
omit [σ E] [ο E] [ϋ ζ V]in
lemma qb (v:E ->V) (T:ν E):
  υ ζ (span v T)<=T.card:=by
 classical
 have h:=Sb (R:=ζ) (T.image v)
 rw [coe_image]at h
 exact h.trans Ť
omit [σ E]in
lemma lF (v:E ->V) (T U:ν E):
  υ ζ (span v T)<=(T\U).card+υ ζ (span v U):=by
 have xC:span v T<=span v (T\U)⊔span v U:=by
  apply (bG v).mpr
  intro e he
  by_cases h:e∈U
  ·exact (show span v U<=span v (T\U)⊔span v U from le_sup_right) (bK v h)
  ·exact (show span v (T\U)<=span v (T\U)⊔span v U from le_sup_left) (bK v (Φ.mpr ⟨he,h⟩))
 exact (QL xC).trans
  ((show υ ζ (span v (T\U)⊔span v U:ć ζ V)<=
   υ ζ (span v (T\U))+υ ζ (span v U) by
   have h:=Submodule.finrank_sup_add_finrank_inf_eq (span v (T\U)) (span v U)
   omega).trans (Og (qb v _) _))
end ἀ.xm
namespace ἀ.ἅ
open Finset Submodule
variable {n m:ℕ} (G:ἅ n m)
def bX (F:ν (κ m)) (q:ℕ):ν (κ m):=
 F.filter (λe=>G.aW F q (G.Ἃ e)=G.aW F q (G.Ἄ e))
lemma ec {F:ν (κ m)} {q:ℕ} {A:ν (κ n)}
  (hA:G.cq F q A):G.internal F A⊆G.bX F q:=by
 intro e he
 obtain ⟨heF,hl,hr⟩:=π.mp he
 exact π.mpr ⟨heF,(G.cI F q _ _).mpr
  ((G.gs hA hl).trans (G.gs hA hr).symm)⟩
lemma rD {F:ν (κ m)} {q:ℕ} (hq:0<q) (u v:κ n):
  G.iv (G.bX F q) u v↔G.aW F q u=G.aW F q v:=by
 constructor
 ·exact G.gJ (λe he=>(π.mp he).2)
 ·intro h
  let A:=G.partOf F q u
  have hA:G.cq F q A:=(G.aU F q u).2
  have hu:u∈A:=(G.aU F q u).1
  have hv:v∈A:=by
   change v∈G.partOf F q u
   rw [(G.cI F q u v).mp h]
   exact (G.aU F q v).1
  obtain ⟨T,hT,hd⟩:=hA.2.1
  let i:κ q:=⟨0,hq⟩
  exact xm.span_mono G.ag
   ((hT i).1.trans (G.ec hA)) ((hT i).2 u hu v hv)
lemma ga {T:ν (κ m)} {p:κ n ->κ n}
  (h:∀u v,G.iv T u v↔p u=p v):G.bo T=aZ p:=by
 classical
 apply card_bij (λv _=>p v)
 ·intro v hv;exact Ε.mpr ⟨v,Α _,rfl⟩
 ·intro u hu v hv hp
  have hr:=(G.gp T u v).mpr ((h u v).mpr hp)
  obtain ⟨a,ha,rfl⟩:=Ε.mp hu
  obtain ⟨b,hb,rfl⟩:=Ε.mp hv
  simpa only[G.iX] using hr
 ·intro c hc
  obtain ⟨v,hv,rfl⟩:=Ε.mp hc
  exact ⟨G.rep T v,Ε.mpr ⟨v,Α _,rfl⟩,
   (h _ _).mp (G.kO T v)⟩
lemma rj {F:ν (κ m)} {q:ℕ} (hq:0<q):
  υ ζ (G.aq (G.bX F q))=
   n -(G.av F q).card:=by
 rw[G.dh,G.ga (G.rD hq),G.fL]
lemma gQ (F:ν (κ m)) (q:ℕ):
  ∃S:κ q ->ν (κ m),
   (∀i,S i⊆G.bX F q∧G.aq (S i)=G.aq (G.bX F q))∧
   ∀⦃i j⦄,i≠j ->ϊ (S i) (S j):=by
 classical
 let P:=G.av F q
 have hp (A:↥P):G.bE F q A.val:=(π.mp A.property).2.2.1
 choose T hT hd using hp
 let S:=λi=>ξ.biUnion (λA:↥P=>T A i)
 have xN (A:↥P):G.cq F q A.val:=(π.mp A.property).2
 have xC (i:κ q):S i⊆G.bX F q:=by
  apply Tk.mpr
  intro A hA
  exact (hT A i).1.trans (G.ec (xN A))
 refine ⟨S,λi=>⟨xC i,?_⟩,?_⟩
 ·apply Ϻ (xm.span_mono G.ag (xC i))
  apply (xm.bG G.ag).mpr
  intro e he
  have heq:=(G.cI F q _ _).mp (π.mp he).2
  let A:↥P:=⟨G.partOf F q (G.Ἃ e),π.mpr ⟨Α _,(G.aU F q _).2⟩⟩
  have hl:G.Ἃ e∈A.val:=(G.aU F q _).1
  have hr:G.Ἄ e∈A.val:=by
   change G.Ἄ e∈G.partOf F q (G.Ἃ e)
   rw [heq]
   exact (G.aU F q _).1
  exact xm.span_mono G.ag (subset_biUnion_of_mem (λA:↥P=>T A i) (Α A))
   ((hT A i).2 _ hl _ hr)
 ·intro i j hij
  apply Ϗ.mpr
  intro e he hi
  obtain ⟨A,hA,heA⟩:=ϓ.mp he
  obtain ⟨B,hB,heB⟩:=ϓ.mp hi
  have hlA:=(π.mp ((hT A i).1 heA)).2.1
  have hlB:=(π.mp ((hT B j).1 heB)).2.1
  have hab:A=B:=by
   apply ñ
   rcases G.cn (xN A) (xN B)with heq| hd
   ·exact heq
   ·exact Sj (Ϗ.mp hd hlA hlB)
  subst B
  exact Ϗ.mp (hd A hij) heA heB
lemma iB {F U:ν (κ m)} {q:ℕ}
  {T:κ q ->ν (κ m)} (hT:∀i,T i⊆F) (hUF:U⊆F)
  (hd:∀⦃i j⦄,i≠j ->ϊ (T i) (T j))
  (hs:∀i,G.aq U=G.aq (T i∩U)):U⊆G.bX F q:=by
 intro e he
 let A:=G.partOf F q (G.Ἃ e)
 let B:=ξ.filter (λw=>G.rep U w=G.rep U (G.Ἃ e))
 have hpB:G.bE F q B:=G.fw hT hd hs (G.Ἃ e)
 have xC:=G.nF (G.aU F q (G.Ἃ e)).2 hpB
  (show (A∩B).Nonempty from ⟨G.Ἃ e,ϒ.mpr ⟨(G.aU F q _).1,by simp[B]⟩⟩)
 have hr:G.Ἄ e∈A:=xC (by simp only[B,π,Α,ϱ];exact (G.gC he).symm)
 have zq:=(G.cI F q (G.Ἄ e) (G.Ἃ e)).mpr ((G.kg F q _ _).mpr hr)
 exact π.mpr ⟨hUF he,zq.symm⟩
end ἀ.ἅ
namespace ἀ.ἅ
open Finset Submodule
variable {n m:ℕ} (G:ἅ n m)
lemma mK {F:ν (κ m)} {q:ℕ}
  (Ak:1<(G.av F q).card):¬G.ar F q:=by
 classical
 intro hp
 have hull:=(G.eX F q).mpr hp
 have xC:G.av F q⊆{ξ}:=by
  intro A hA
  have hm:G.cq F q A:=(π.mp hA).2
  exact ϖ.mpr (hm.2.2 _ (ô _) hull).symm
 have hc:=ϛ xC
 simp only[QC]at hc
 omega
lemma tS {T:ν (κ m)} (hn:0<n)
  (hi:Ā ζ G.ag (T:Κ (κ m))):T.card<=n -1:=by
 have hr:=xm.eo G.ag hi
 change υ ζ (G.aq T)=T.card at hr
 rw [G.dh]at hr
 have hp:=G.di hn T
 omega
lemma sP {F:ν (κ m)} {q:ℕ} (hn:0<n)
  (hp:¬G.ar F q) {T:κ q ->ν (κ m)}
  (hv:xm.Valid G.ag T) (hs:∀i,T i⊆F):
  (∑i,(T i).card)<q*(n -1):=by
 classical
 have hle (i:κ q):(T i).card<=n -1:=G.tS hn (hv.1 i)
 have ht:(∑i,(T i).card)<=q*(n -1):=by
  calc
   _<=∑_i:κ q,(n -1):=Ο (λi _=>hle i)
   _=_:=by simp
 by_contra h
 have heq:(∑i,(T i).card)=∑_i:κ q,(n -1):=by simpa using (WA ht (by omega))
 have hi:=(PS (λi (_:i∈(ξ:ν (κ q)))=>hle i)).mp heq
 apply hp
 refine ⟨T,λi=>⟨hs i,(G.aG _).mpr ⟨?_,hv.1 i⟩⟩,hv.2⟩
 apply G.cj
 have hc:=hi i (Α i)
 have hr:=xm.eo G.ag (hv.1 i)
 change υ ζ (G.aq (T i))=(T i).card at hr
 rw [G.dh,hc]at hr
 have hp:=G.di hn (T i)
 have hnz:0<n:=hn
 have hcn:=G.fT (T i)
 omega
lemma ln {F U:ν (κ m)} {q:ℕ}:
  q*υ ζ (G.aq (G.bX F q))<=
   (G.bX F q\U).card+q*υ ζ (G.aq U):=by
 classical
 obtain ⟨S,hS,hd⟩:=G.gQ F q
 have hi (i:κ q):υ ζ (G.aq (G.bX F q))<=
   (S i\U).card+υ ζ (G.aq U):=by
  rw[<-(hS i).2]
  exact xm.lF G.ag (S i) U
 have hsum:=Ο (λi (_:i∈(ξ:ν (κ q)))=>hi i)
 simp only[Á,Ç,á,ß,ϔ]at hsum
 have xu:(∑i,(S i\U).card)<=(G.bX F q\U).card:=by
  rw[<-Qf]
  ·apply ϛ
   intro e he
   obtain ⟨i,hi,he⟩:=ϓ.mp he
   exact Φ.mpr ⟨(hS i).1 (Φ.mp he).1,(Φ.mp he).2⟩
  ·intro i hi j hj hij
   exact Nn à (Nf à (hd hij))
 exact hsum.trans (Og xu _)
lemma kh {F:ν (κ m)} {q:ℕ} (hq:0<q)
  (Ak:1<(G.av F q).card):
  (G.Ἆ F (G.aW F q)).card<q*((G.av F q).card -1):=by
 classical
 have hn:0<n:=by
  have hsz:=G.fL F q
  have hc:aZ (G.aW F q)<=n:=
   Ť.trans_eq (á.trans (ß n))
  omega
 obtain ⟨T,U,hv,hs,hUF,heq,Ae⟩:=
  xm.lM (I:=κ q) G.ag F
 simp only[ß]at Ae
 have hlt:=G.sP hn (G.mK Ak) hv hs
 have hUJ:=G.iB hs hUF hv.2 heq
 have hJ:=G.ln (F:=F) (U:=U) (q:=q)
 rw [G.rj hq]at hJ
 have hd:(G.bX F q\U).card+(G.Ἆ F (G.aW F q)).card=(F\U).card:=by
  have xE:ϊ (G.bX F q\U) (G.Ἆ F (G.aW F q)):=by
   apply Ϗ.mpr
   intro e he hc
   exact (π.mp hc).2 (π.mp (Φ.mp he).1).2
  rw[<-ŗ xE]
  congr 1
  ext e
  simp only[ώ,Φ,bX,Ἆ,π]
  constructor
  ·rintro (⟨⟨heF,hp⟩,heU⟩| ⟨heF,hp⟩)
   ·exact ⟨heF,heU⟩
   ·exact ⟨heF,λheU=>hp (π.mp (hUJ heU)).2⟩
  ·rintro ⟨heF,heU⟩
   by_cases hp:G.aW F q (G.Ἃ e)=G.aW F q (G.Ἄ e)
   ·exact Θ ⟨⟨heF,hp⟩,heU⟩
   ·exact Γ ⟨heF,hp⟩
 have hsz:(G.av F q).card<=n:=by
  rw[<-G.fL F q]
  exact Ť.trans_eq (á.trans (ß n))
 have hid:n -1=(n -(G.av F q).card)+((G.av F q).card -1):=by omega
 rw [hid,Wo,Ae,<-hd]at hlt
 change q*(n -(G.av F q).card)<=_+q*υ ζ (xm.span G.ag U)at hJ
 omega
end ἀ.ἅ
end ἁ
namespace ἁ
namespace ἀ.ἅ
open Finset
variable {n:ℕ}
namespace ἄ
lemma rT (N:ν (ν (κ n)))
  (hne:∀A∈N,A.Nonempty) (xp:ξ∈N)
  (GC:∀v,{v}∈N)
  (yx:∀A∈N,∀B∈N,A⊆B∨B⊆A∨ϊ A B):
  ∃H:ἄ n,H.nodes=N:=by
 classical
 have hp (A:ν (κ n)) (hA:A∈N) (hAr:A≠ξ):
   ∃B∈N,A⊂B∧∀C∈N,A⊂C ->B⊆C:=by
  let U:=N.filter (λB=>A⊂B)
  have hu:ξ∈U:=π.mpr ⟨xp,
   Ü.mpr ⟨ô _,hAr⟩⟩
  obtain ⟨B,hB,yf⟩:=Tn U card ⟨ξ,hu⟩
  obtain ⟨hBN,hAB⟩:=π.mp hB
  refine ⟨B,hBN,hAB,?_⟩
  intro C hCN hAC
  rcases yx B hBN C hCN with hBC| hCB| hd
  ·exact hBC
  ·have hc:C∈U:=π.mpr ⟨hCN,hAC⟩
   exact (PK hCB (yf C hc)).symm.subset
  ·obtain ⟨a,ha⟩:=hne A hA
   exact Sj (Ϗ.mp hd (hAB.subset ha) (hAC.subset ha))
 let par (A:ν (κ n)):=if h:A∈N∧A≠ξ then (hp A h.1 h.2).choose else ξ
 have hs (A:ν (κ n)) (hA:A∈N) (hAr:A≠ξ):
   par A∈N∧A⊂par A∧∀C∈N,A⊂C ->par A⊆C:=by
  dsimp[par]
  rw [Ų ⟨hA,hAr⟩]
  exact (hp A hA hAr).choose_spec
 exact ⟨⟨N,hne,xp,GC,yx,par,
  λA hA hAr=>(hs A hA hAr).1,
  λA hA hAr=>(hs A hA hAr).2.1,
  λA hA hAr=>(hs A hA hAr).2.2⟩,rfl⟩
end ἄ
structure bx (n:ℕ)where
 parts:ℕ ->ν (ν (κ n))
 partition:∀i,bP ξ (parts i)
 wh:∀i j,i<=j ->∀A∈parts i,∃B∈parts j,A⊆B
namespace bx
variable (P:bx n)
lemma parts_nonempty {i:ℕ} {A:ν (κ n)} (hA:A∈P.parts i):A.Nonempty:=
 ((P.partition i).1 A hA).1
lemma tI {i:ℕ} {A B:ν (κ n)}
  (hA:A∈P.parts i) (hB:B∈P.parts i) (hne:A≠B):ϊ A B:=
 (P.partition i).2.1 hA hB hne
lemma nt (i:ℕ) (v:κ n):∃A∈P.parts i,v∈A:=by
 have hv:v∈(P.parts i).biUnion id:=(P.partition i).2.2.symm▸Α v
 exact ϓ.mp hv
lemma qD {i:ℕ} {A B:ν (κ n)}
  (hA:A∈P.parts i) (hB:B∈P.parts i) (hab:(A∩B).Nonempty):A=B:=by
 by_contra h
 exact hab.ne_empty (Om.mp (P.tI hA hB h))
lemma cX {i j:ℕ} (hij:i<=j) {A B:ν (κ n)}
  (hA:A∈P.parts i) (hB:B∈P.parts j) (hab:(A∩B).Nonempty):A⊆B:=by
 obtain ⟨C,hC,hAC⟩:=P.wh i j hij A hA
 have hCB:(C∩B).Nonempty:=by
  obtain ⟨v,hv⟩:=hab
  exact ⟨v,ϒ.mpr ⟨hAC (ϒ.mp hv).1,(ϒ.mp hv).2⟩⟩
 exact P.qD hC hB hCB▸hAC
lemma qB {i j:ℕ} {A B:ν (κ n)}
  (hA:A∈P.parts i) (hB:B∈P.parts j):
  A⊆B∨B⊆A∨ϊ A B:=by
 by_cases hd:ϊ A B
 ·exact Γ (Γ hd)
 have he:=QU.mp hd
 rcases le_total i j with hij| hji
 ·exact Θ (P.cX hij hA hB he)
 ·exact Γ (Θ (P.cX hji hB hA (by simpa[inter_comm] using he)))
def nodes (I:ν ℕ):ν (ν (κ n)):=
 I.biUnion P.parts∪ξ.image (λv:κ n=>{v})
lemma dP {I:ν ℕ} {A:ν (κ n)}:
  A∈P.nodes I↔(∃i∈I,A∈P.parts i)∨∃v,A={v}:=by
 simp only[nodes,ώ,ϓ,Ε,Α,ϱ]
 constructor
 ·rintro (h| ⟨v,hv⟩)
  ·exact Θ h
  ·exact Γ ⟨v,hv.symm⟩
 ·rintro (h| ⟨v,hv⟩)
  ·exact Θ h
  ·exact Γ ⟨v,hv.symm⟩
lemma tJ {I:ν ℕ} {A:ν (κ n)} (hA:A∈P.nodes I):A.Nonempty:=by
 rcases P.dP.mp hA with ⟨i,_,hi⟩| ⟨v,rfl⟩
 ·exact P.parts_nonempty hi
 ·exact Ÿ _
lemma uP (I:ν ℕ):∀A∈P.nodes I,∀B∈P.nodes I,
  A⊆B∨B⊆A∨ϊ A B:=by
 intro A hA B hB
 rcases P.dP.mp hA with ⟨i,_,hi⟩| ⟨v,rfl⟩<;>
  rcases P.dP.mp hB with ⟨j,_,hj⟩| ⟨w,rfl⟩
 ·exact P.qB hi hj
 ·by_cases h:w∈A
  ·exact Γ (Θ (Pz.mpr h))
  ·exact Γ (Γ (disjoint_singleton_right.mpr h))
 ·by_cases h:v∈B
  ·exact Θ (Pz.mpr h)
  ·exact Γ (Γ (disjoint_singleton_left.mpr h))
 ·by_cases h:v=w
  ·exact Θ (h▸Subset.rfl)
  ·exact Γ (Γ (disjoint_singleton.mpr h))
lemma rU (I:ν ℕ) (xp:∃i∈I,ξ∈P.parts i):
  ∃H:ἄ n,H.nodes=P.nodes I:=by
 apply ἄ.rT (P.nodes I)
 ·exact λA hA=>P.tJ hA
 ·exact P.dP.mpr (Θ xp)
 ·intro v;exact P.dP.mpr (Γ ⟨v,rfl⟩)
 ·exact P.uP I
lemma nw {I:ν ℕ} {H:ἄ n} (hH:H.nodes=P.nodes I)
  {i j:ℕ} (hi:i∈I) (hj:j∈I) (_hij:i<j)
  (yo:∀k∈I,i<k ->j<=k)
  {A B:ν (κ n)} (hA:A∈P.parts i) (hB:B∈P.parts j) (hAB:A⊂B):
  H.parent A=B:=by
 have hAN:A∈H.nodes:=hH▸P.dP.mpr (Θ ⟨i,hi,hA⟩)
 have hBN:B∈H.nodes:=hH▸P.dP.mpr (Θ ⟨j,hj,hB⟩)
 have hAr:A≠ξ:=λh=>(Rc (ô _)) (h▸hAB)
 have hpB:=H.fM A hAN hAr B hBN hAB
 have hAp:=H.gE A hAN hAr
 apply Pc hpB
 have hpN:H.parent A∈P.nodes I:=hH▸H.py A hAN hAr
 rcases P.dP.mp hpN with ⟨k,hk,hp⟩| ⟨v,hp⟩
 ·have hik:i<k:=by
   by_contra h
   have hki:k<=i:=by omega
   have hin:(H.parent A∩A).Nonempty:=by
    obtain ⟨v,hv⟩:=P.parts_nonempty hA
    exact ⟨v,ϒ.mpr ⟨hAp.subset hv,hv⟩⟩
   have he:=P.cX hki hp hA hin
   exact (Rc he) hAp
  apply P.cX (yo k hk hik) hB hp
  obtain ⟨v,hv⟩:=P.parts_nonempty hA
  exact ⟨v,ϒ.mpr ⟨hAB.subset hv,hAp.subset hv⟩⟩
 ·have hc:=TH hAp
  rw [hp,QC]at hc
  have hn:=ϥ.mpr (P.parts_nonempty hA)
  omega
end bx
end ἀ.ἅ
end ἁ
namespace ἁ
namespace ἀ.ἅ.bx
open Finset
variable {n m:ℕ} (P:bx n) (G:ἅ n m)
def block (i:ℕ) (v:κ n):ν (κ n):=(P.nt i v).choose
lemma dS (i:ℕ) (v:κ n):P.block i v∈P.parts i:=(P.nt i v).choose_spec.1
lemma ez (i:ℕ) (v:κ n):v∈P.block i v:=(P.nt i v).choose_spec.2
lemma cW {i:ℕ} {A:ν (κ n)} (hA:A∈P.parts i) {v:κ n} (hv:v∈A):
 P.block i v=A:=P.qD (P.dS i v) hA ⟨v,ϒ.mpr ⟨P.ez i v,hv⟩⟩
lemma qY {i j:ℕ} (hij:i<=j) (v:κ n):P.block i v⊆P.block j v:=
 P.cX hij (P.dS i v) (P.dS j v)
  ⟨v,ϒ.mpr ⟨P.ez i v,P.ez j v⟩⟩
def Ἆ (i:ℕ):ν (κ m):=ξ.filter (λe=>P.block i (G.Ἃ e)≠P.block i (G.Ἄ e))
lemma cM (i:ℕ) (e:κ m):e∈P.Ἆ G i↔P.block i (G.Ἃ e)≠P.block i (G.Ἄ e):=by
 simp[Ἆ]
lemma jX:WL (P.Ἆ G):=by
 intro i j hij e he
 rw [P.cM]at he⊢
 intro h
 apply he
 apply P.cW (P.dS j (G.Ἄ e))
 exact P.qY hij (G.Ἄ e) (h▸P.ez i (G.Ἃ e))
lemma pb {z:ℕ} (hz:P.parts z={ξ}):P.Ἆ G z=∅:=by
 apply Sk.mpr
 intro e he
 have hl:P.block z (G.Ἃ e)=ξ:=ϖ.mp (hz▸P.dS z (G.Ἃ e))
 have hr:P.block z (G.Ἄ e)=ξ:=ϖ.mp (hz▸P.dS z (G.Ἄ e))
 exact (P.cM G z e).mp he (hl.trans hr.symm)
lemma qQ {i:ℕ} {A:ν (κ n)} (hA:A∈P.parts i):
  G.cut ξ A⊆P.Ἆ G i:=by
 intro e he
 rw [P.cM]
 intro h
 have hc:=(π.mp he).2
 rcases hc with ⟨hl,hr⟩| ⟨hr,hl⟩
 ·have hla:=P.cW hA hl
  exact hr ((h.symm.trans hla)▸P.ez i (G.Ἄ e))
 ·have hra:=P.cW hA hr
  exact hl ((h.trans hra)▸P.ez i (G.Ἃ e))
lemma te (i:ℕ):
  ∑A∈P.parts i,(G.cut ξ A).card<=2*(P.Ἆ G i).card:=by
 classical
 let C (e:κ m):=(P.parts i).filter (λA=>e∈G.cut ξ A)
 have hC (e:κ m):C e⊆{P.block i (G.Ἃ e),P.block i (G.Ἄ e)}:=by
  intro A hA
  obtain ⟨hAP,he⟩:=π.mp hA
  rcases (π.mp he).2 with ⟨hl,_⟩| ⟨hr,_⟩
  ·exact Ϙ.mpr (Θ (P.cW hAP hl).symm)
  ·exact Ϙ.mpr (Γ (ϖ.mpr (P.cW hAP hr).symm))
 have hc (e:κ m):(C e).card<=if e∈P.Ἆ G i then 2 else 0:=by
  split_ifs with he
  ·exact (ϛ (hC e)).trans (by simpa using card_insert_le (P.block i (G.Ἃ e)) {P.block i (G.Ἄ e)})
  ·have hem:C e=∅:=by
    apply Sk.mpr
    intro A hA
    obtain ⟨hAP,heA⟩:=π.mp hA
    exact he (P.qQ G hAP heA)
   simp[hem]
 have heq:(∑A∈P.parts i,(G.cut ξ A).card)=∑e:κ m,(C e).card:=by
  simp only[C,ş,Ã]
  rw [ü]
  apply Ρ rfl
  intro e _
  simp [cut]
 rw[heq]
 calc
  (∑e:κ m,(C e).card)<=∑e:κ m,if e∈P.Ἆ G i then 2 else 0:=Ο (λe _=>hc e)
  _=2*(P.Ἆ G i).card:=by rw[<-Ã];simp[ϣ]
lemma gx {I:ν ℕ} {H:ἄ n} (hH:H.nodes=P.nodes I)
  {i j:ℕ} (hi:i∈I) (hj:j∈I) (hij:i<j)
  (yo:∀k∈I,i<k ->j<=k) {e:κ m}
  (he:e∈P.Ἆ G i\P.Ἆ G j):
  ∃A∈P.parts i,e∈H.ab G A:=by
 have he1:=(P.cM G i e).mp (Φ.mp he).1
 have he2:P.block j (G.Ἃ e)=P.block j (G.Ἄ e):=by
  by_contra h
  exact (Φ.mp he).2 ((P.cM G j e).mpr h)
 have hr:G.Ἄ e∉P.block i (G.Ἃ e):=by
  intro hr
  exact he1 (P.cW (P.dS i (G.Ἃ e)) hr).symm
 have hrB:G.Ἄ e∈P.block j (G.Ἃ e):=he2▸P.ez j (G.Ἄ e)
 have yq:P.block i (G.Ἃ e)⊂P.block j (G.Ἃ e):=by
  apply Ü.mpr
  refine ⟨P.qY hij.le _,?_⟩
  intro hh
  exact hr (hh▸hrB)
 have zA:=P.nw hH hi hj hij yo (P.dS i (G.Ἃ e)) (P.dS j (G.Ἃ e)) yq
 refine ⟨P.block i (G.Ἃ e),P.dS i _,?_⟩
 change e∈G.cut (G.ah (H.parent (P.block i (G.Ἃ e)))) (P.block i (G.Ἃ e))
 rw [zA]
 exact π.mpr ⟨(G.ay _ e).mpr ⟨P.ez j _,hrB⟩,Θ ⟨P.ez i _,hr⟩⟩
end ἀ.ἅ.bx
end ἁ
namespace ἁ
namespace ἀ.ἅ
open Finset
variable {n m:ℕ} (G:ἅ n m)
lemma tc {A S:ν (κ n)} {T:ν (κ m)}
  (hc:G.cr A T) (hS:S.Nonempty) (hSA:S⊂A):(G.cut T S).Nonempty:=by
 classical
 by_contra xS
 have yd:G.cut T S=∅:=MU.mp xS
 let f:(κ n ->ζ)→ₗ[ζ] ζ:=∑u∈S,Ô u
 have Bh:G.aq T<=Ta f:=by
  apply (xm.bG G.ag).mpr
  intro e he
  have EJ:G.Ἃ e∈S↔G.Ἄ e∈S:=by
   have hh:¬((G.Ἃ e∈S∧G.Ἄ e∉S)∨(G.Ἄ e∈S∧G.Ἃ e∉S)):=by
    intro h
    have hm:e∈G.cut T S:=π.mpr ⟨he,h⟩
    simp [yd]at hm
   tauto
  change f (G.ag e)=0
  rw [ag,Ù]
  change (∑u∈S,Ô u:(κ n ->ζ)→ₗ[ζ] ζ) (point (G.Ἃ e)) -
   (∑u∈S,Ô u:(κ n ->ζ)→ₗ[ζ] ζ) (point (G.Ἄ e))=0
  simp only[fm,EJ,Ů]
 obtain ⟨u,hu⟩:=hS
 have hv:(A\S).Nonempty:=Sm.mpr (not_subset.mpr (by
  by_contra h
  push Not at h
  exact (Rc h) hSA))
 obtain ⟨v,hv⟩:=hv
 obtain ⟨hvA,hvS⟩:=Φ.mp hv
 have hz:=Bh (hc u (hSA.subset hu) v hvA)
 change f (point u-point v)=0 at hz
 rw [Ù]at hz
 change (∑w∈S,Ô w:(κ n ->ζ)→ₗ[ζ] ζ) (point u) -
  (∑w∈S,Ô w:(κ n ->ζ)→ₗ[ζ] ζ) (point v)=0 at hz
 simp[fm,hu,hvS]at hz
lemma dL {F:ν (κ m)} {q:ℕ} {A:ν (κ n)}
  (hp:G.bE F q A):G.aF A q:=by
 classical
 obtain ⟨T,hT,hd⟩:=hp
 intro S hS hSA
 have hne (i:κ q):=G.tc (hT i).2 hS hSA
 have xE:(↑(ξ:ν (κ q)):Κ (κ q)).PairwiseDisjoint (λi=>G.cut (T i) S):=by
  intro i _ j _ hij
  exact Nn (ϕ _ _) (Nf (ϕ _ _) (hd hij))
 have xC:ξ.biUnion (λi:κ q=>G.cut (T i) S)⊆G.cut (G.ah A) S:=by
  apply Tk.mpr
  intro i _ e he
  obtain ⟨het,hes⟩:=π.mp he
  have hh:=(π.mp ((hT i).1 het)).2
  exact π.mpr ⟨(G.ay A e).mpr hh,hes⟩
 have hh:=ϛ xC
 rw [Qf xE]at hh
 have hl:q<=∑i:κ q,(G.cut (T i) S).card:=by
  simpa using Ο (s:=(ξ:ν (κ q))) (f:=λ_=>1)
   (g:=λi=>(G.cut (T i) S).card) (λi _=>ϥ.mpr (hne i))
 exact_mod_cast hl.trans hh
lemma gZ (F:ν (κ m)) (q:ℕ):
  bP ξ (G.av F q):=by
 obtain ⟨hn,hd,hc⟩:=G.cy F q
 exact ⟨λA hA=>⟨(hn A hA).1,ô _⟩,hd,hc⟩
lemma pA (F:ν (κ m)) (q:ℕ):
  ∀A∈G.av F q,G.aF A q:=by
 intro A hA
 exact G.dL ((G.cy F q).1 A hA).2
lemma ny {F:ν (κ m)} {q:ℕ} (hn:0<n)
  (hp:G.ar F q):G.av F q={ξ}:=by
 classical
 have hu:(ξ:ν (κ n)).Nonempty:=⟨⟨0,hn⟩,Α _⟩
 have xN:G.cq F q ξ:=⟨hu,(G.eX F q).mpr hp,
  λB hB _=>(Pc (ô _) hB)⟩
 have hr:ξ∈G.av F q:=π.mpr ⟨Α _,xN⟩
 apply Pc
 ·intro A hA
  apply ϖ.mpr
  rcases G.cn (π.mp hA).2 xN with h| h
  ·exact h
  ·obtain ⟨v,hv⟩:=((G.cy F q).1 A hA).1
   exact Sj (Ϗ.mp h hv (Α _))
 ·exact Pz.mpr hr
end ἀ.ἅ
end ἁ
namespace ἁ
namespace ἀ.ἅ
open Finset
variable {n m:ℕ} (G:ἅ n m)
def aB (_G:ἅ n m) (R:κ m ->ζ) (s:ζ):ν (κ m):=ξ.filter (λe=>R e<=s)
def dC (R:κ m ->ζ) (i:ℕ):ν (κ m):=ξ.filter (λe=>(G.aB R (R e)).card<=i)
lemma rI (R:κ m ->ζ):Monotone (G.dC R):=by
 intro i j hij e he
 exact π.mpr ⟨Α _,(π.mp he).2.trans hij⟩
lemma rJ (R:κ m ->ζ):G.dC R m=ξ:=by
 ext e
 simp only[dC,π,Α,ϱ,iff_true]
 exact (ϛ (ô _)).trans_eq (by simp)
lemma mF (R:κ m ->ζ) (s:ζ):
  G.dC R (G.aB R s).card=G.aB R s:=by
 ext e
 change (e∈ξ.filter (λf=>(ξ.filter (λg=>R g<=R f)).card<=(ξ.filter (λg=>R g<=s)).card))↔e∈ξ.filter (λf=>R f<=s)
 simp only[π,Α,ϱ]
 constructor
 ·intro h
  by_contra he
  have hlt:s<R e:=ó he
  have xC:(ξ.filter (λf=>R f<=s))⊂(ξ.filter (λf=>R f<=R e)):=by
   apply Ü.mpr
   refine ⟨(by intro f hf;exact π.mpr ⟨Α _,(π.mp hf).2.trans hlt.le⟩),?_⟩
   intro hh
   have he':e∈ξ.filter (λf=>R f<=s):=hh▸π.mpr ⟨Α _,Å⟩
   exact he (π.mp he').2
  have hh:=TH xC
  omega
 ·intro he
  exact ϛ ((by intro f hf;exact π.mpr ⟨Α _,(π.mp hf).2.trans he⟩))
def ey (R:κ m ->ζ) (q:ℕ):bx n where
 parts i:=G.av (G.dC R i) q
 partition _i:=G.gZ _ q
 wh _i _j hij:=G.mH (G.rI R hij)
lemma pB (R:κ m ->ζ) (q:ℕ) (i:ℕ):
 ∀A∈(G.ey R q).parts i,G.aF A q:=G.pA _ q
lemma mI (R:κ m ->ζ) (q i:ℕ):
  (G.ey R q).Ἆ G i=G.Ἆ ξ (G.aW (G.dC R i) q):=by
 classical
 ext e
 rw [bx.cM]
 simp only[ἅ.Ἆ,π,Α,ϱ]
 rw [Ne,Ne,G.cI]
 have he (v:κ n):(G.ey R q).block i v=G.partOf (G.dC R i) q v:=by
  apply (G.ey R q).cW
  ·exact π.mpr ⟨Α _,(G.aU _ q v).2⟩
  ·exact (G.aU _ q v).1
 rw[he,he]
lemma kA {F F':ν (κ m)} {q:ℕ}
  (h:F⊆F') (hp:G.ar F q):G.ar F' q:=by
 obtain ⟨T,hT,hd⟩:=hp
 exact ⟨T,λi=>⟨(hT i).1.trans h,(hT i).2⟩,hd⟩
lemma fl {F:ν (κ m)} {q r:ℕ}
  (h:q<=r) (hp:G.ar F r):G.ar F q:=by
 obtain ⟨T,hT,hd⟩:=hp
 exact ⟨λi=>T (Fin.castLE h i),λi=>hT _,λi j hij=>hd (λhe=>hij (Fin.castLE_injective h he))⟩
lemma qr (R:κ m ->ζ) {q:ℕ} (hn:0<n) (hp:G.ar ξ q):
  (G.ey R q).parts m={ξ}:=by
 change G.av (G.dC R m) q={ξ}
 rw [G.rJ]
 exact G.ny hn hp
end ἀ.ἅ
end ἁ
namespace ἁ
namespace ἀ.Dyadic
open Finset
def dx (M:ℕ ->ℕ) (z:ℕ):ν ℕ:=
 ((í (z+1)).filter (λi=>0<M i)).filter
  (λi=>∀j≤z,0<M j ->ë 2 (M j)=ë 2 (M i) ->i<=j)
lemma gB {M:ℕ ->ℕ} {z i:ℕ} (hi:i∈dx M z):
  i<=z∧0<M i∧∀j≤z,0<M j ->ë 2 (M j)=ë 2 (M i) ->i<=j:=by
 simp only[dx,π,Ĝ]at hi
 exact ⟨by omega,hi.1.2,hi.2⟩
lemma pl (M:ℕ ->ℕ) (z:ℕ):
  ý (λi=>ë 2 (M i)) (dx M z):=by
 intro i hi j hj h
 obtain ⟨hiz,hip,GH⟩:=gB hi
 obtain ⟨hjz,hjp,GF⟩:=gB hj
 exact WA (GH j hjz hjp h.symm) (GF i hiz hip h)
lemma representative {M:ℕ ->ℕ} {z i:ℕ} (hiz:i<=z) (hip:0<M i):
  ∃j∈dx M z,j<=i∧ë 2 (M j)=ë 2 (M i):=by
 classical
 let C:=(í (z+1)).filter (λj=>0<M j∧ë 2 (M j)=ë 2 (M i))
 have hi:i∈C:=π.mpr ⟨Ĝ.mpr (by omega),hip,rfl⟩
 let j:=C.min' ⟨i,hi⟩
 have hj:j∈C:=min'_mem _ _
 obtain ⟨hjz,hjp,yC⟩:=π.mp hj
 refine ⟨j,?_,min'_le _ _ hi,yC⟩
 apply π.mpr
 refine ⟨π.mpr ⟨hjz,hjp⟩,?_⟩
 intro k hk hkp hkl
 exact min'_le C k (π.mpr ⟨Ĝ.mpr (by omega),hkp,hkl.trans yC⟩)
lemma tB {a b:ℕ} (hb:0<b) (h:ë 2 a=ë 2 b):a<2*b:=by
 have ha:=Tc (by decide:1<2) a
 have hl:=UT 2 (VF hb)
 rw [h,UB]at ha
 omega
lemma wx {M:ℕ ->ℕ} {z:ℕ} (Bu:WL M) {i:ℕ}
  (hi:i∈dx M z):
  (∑j∈(dx M z).filter (λj=>i<=j),(M j:ζ))<=4*(M i:ζ):=by
 classical
 let J:=(dx M z).filter (λj=>i<=j)
 let a:=ë 2 (M i)
 have hinj:ý (λj=>ë 2 (M j)) J:=
  (pl M z).mono (ϕ _ _)
 have xC:J.image (λj=>ë 2 (M j))⊆í (a+1):=by
  intro b hb
  obtain ⟨j,hj,rfl⟩:=Ε.mp hb
  exact Ĝ.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Bu (π.mp hj).2)))
 have hpow:(2:ζ)^a<=(M i:ζ):=by
  exact_mod_cast UT 2 (VF (gB hi).2.1)
 calc
  (∑j∈J,(M j:ζ))<=∑j∈J,(2:ζ)^(ë 2 (M j)+1):=by
   apply Ο
   intro j _
   exact_mod_cast (Tc (by decide:1<2) (M j)).le
  _=∑b∈J.image (λj=>ë 2 (M j)),(2:ζ)^(b+1):=
   (ŉ (f:=λb=>(2:ζ)^(b+1)) hinj).symm
  _<=∑b∈í (a+1),(2:ζ)^(b+1):=
   ģ xC (by intros;positivity)
  _=2*((2:ζ)^(a+1)-1):=by
   simp_rw[UB]
   rw [<-ě,geom_sum_eq (by norm_num:(2:ζ)≠1) (a+1)]
   ring
  _<=4*(M i:ζ):=by rw[UB];nlinarith
end ἀ.Dyadic
end ἁ
namespace ἁ
namespace ἀ.ἅ.bx
open Finset
variable {n m:ℕ} (P:bx n) (G:ἅ n m)
def nextIndex (I:ν ℕ) (i z:ℕ):ℕ:=
 if h:(I.filter (λj=>i<j)).Nonempty then (I.filter (λj=>i<j)).min' h else z
lemma tK {I:ν ℕ} {i z:ℕ} (hz:z∈I) (hiz:i<z):
  nextIndex I i z∈I∧i<nextIndex I i z∧∀j∈I,i<j ->nextIndex I i z<=j:=by
 classical
 have h:(I.filter (λj=>i<j)).Nonempty:=⟨z,π.mpr ⟨hz,hiz⟩⟩
 rw [nextIndex,Ų h]
 have hm:=min'_mem _ h
 exact ⟨(π.mp hm).1,(π.mp hm).2,λj hj hij=>min'_le _ _ (π.mpr ⟨hj,hij⟩)⟩
lemma mY {I:ν ℕ} {H:ἄ n} (hH:H.nodes=P.nodes I)
  {i j:ℕ} (hi:i∈I) (hj:j∈I) (hij:i<j)
  (yo:∀k∈I,i<k ->j<=k) (Bad:ν (κ m)) {c:ζ} (hc:0<=c)
  (zJ:∀A∈H.nodes,((Bad∩H.ab G A).card:ζ)<=c*(G.cut ξ A).card):
  ((Bad∩(P.Ἆ G i\P.Ἆ G j)).card:ζ)<=2*c*(P.Ἆ G i).card:=by
 classical
 have hs:Bad∩(P.Ἆ G i\P.Ἆ G j)⊆
   (P.parts i).biUnion (λA=>Bad∩H.ab G A):=by
  intro e he
  obtain ⟨Fv,hc⟩:=ϒ.mp he
  obtain ⟨A,hA,heA⟩:=P.gx G hH hi hj hij yo hc
  exact ϓ.mpr ⟨A,hA,ϒ.mpr ⟨Fv,heA⟩⟩
 have hh:=(ϛ hs).trans (Pd)
 calc
  ((Bad∩(P.Ἆ G i\P.Ἆ G j)).card:ζ)<=
    ∑A∈P.parts i,((Bad∩H.ab G A).card:ζ):=by exact_mod_cast hh
  _<=∑A∈P.parts i,c*(G.cut ξ A).card:=by
   apply Ο
   intro A hA
   exact zJ A (hH▸P.dP.mpr (Θ ⟨i,hi,hA⟩))
  _=c*(∑A∈P.parts i,(G.cut ξ A).card:ℕ):=by rw[ħ,ϙ]
  _<=c*(2*(P.Ἆ G i).card):=by
   apply Β _ hc
   exact_mod_cast P.te G i
  _=_:=by ring
lemma sJ {z i:ℕ} (hz:P.parts z={ξ})
  (hi:i∈Dyadic.dx (λj=>(P.Ἆ G j).card) z):i<z:=by
 obtain ⟨hiz,hip,_⟩:=Dyadic.gB hi
 have hzero:(P.Ἆ G z).card=0:=by rw[P.pb G hz,SB]
 apply ė hiz
 intro he
 subst i
 omega
lemma kJ {z:ℕ} (hz:P.parts z={ξ})
  {H:ἄ n}
  (hH:H.nodes=P.nodes (ϝ z (Dyadic.dx (λj=>(P.Ἆ G j).card) z)))
  (Bad:ν (κ m)) {c:ζ} (hc:0<=c)
  (zJ:∀A∈H.nodes,((Bad∩H.ab G A).card:ζ)<=c*(G.cut ξ A).card)
  {i:ℕ} (hi:i∈Dyadic.dx (λj=>(P.Ἆ G j).card) z):
  ((Bad∩P.Ἆ G i).card:ζ)<=8*c*(P.Ἆ G i).card:=by
 classical
 let J:=Dyadic.dx (λj=>(P.Ἆ G j).card) z
 let I:=ϝ z J
 let K:=J.filter (λj=>i<=j)
 let nx:=λj=>nextIndex I j z
 have hn (j:ℕ) (hj:j∈J):nx j∈I∧j<nx j∧∀k∈I,j<k ->nx j<=k:=
  tK (QT _ _) (P.sJ G hz hj)
 have xw:Bad∩P.Ἆ G i⊆K.biUnion (λj=>Bad∩(P.Ἆ G j\P.Ἆ G (nx j))):=by
  intro e he
  obtain ⟨Fv,hei⟩:=ϒ.mp he
  let E:=J.filter (λj=>i<=j∧e∈P.Ἆ G j)
  have Iy:i∈E:=π.mpr ⟨hi,Å,hei⟩
  let j:=E.max' ⟨i,Iy⟩
  have hjE:j∈E:=max'_mem _ _
  obtain ⟨hjJ,hij,hej⟩:=π.mp hjE
  have hen:e∉P.Ἆ G (nx j):=by
   intro hen
   rcases Ϙ.mp (hn j hjJ).1 with xp| hJ
   ·rw[xp,P.pb G hz]at hen
    exact notMem_empty e hen
   ·have hnx:nx j∈E:=π.mpr ⟨hJ,hij.trans (hn j hjJ).2.1.le,hen⟩
    have xN:=le_max' E (nx j) hnx
    have hlt:=(hn j hjJ).2.1
    omega
  exact ϓ.mpr ⟨j,π.mpr ⟨hjJ,hij⟩,ϒ.mpr ⟨Fv,Φ.mpr ⟨hej,hen⟩⟩⟩
 have xL:=(ϛ xw).trans (Pd)
 calc
  ((Bad∩P.Ἆ G i).card:ζ)<=∑j∈K,((Bad∩(P.Ἆ G j\P.Ἆ G (nx j))).card:ζ):=by
   exact_mod_cast xL
  _<=∑j∈K,2*c*(P.Ἆ G j).card:=by
   apply Ο
   intro j hj
   have hjJ:=(π.mp hj).1
   exact P.mY G hH (Ż hjJ) (hn j hjJ).1
    (hn j hjJ).2.1 (hn j hjJ).2.2 Bad hc zJ
  _=2*c*(∑j∈K,((P.Ἆ G j).card:ζ)):=by rw[ϙ]
  _<=2*c*(4*(P.Ἆ G i).card):=by
   apply Β _ (by positivity)
   exact Dyadic.wx (λ_ _ hij=>ϛ (P.jX G hij)) hi
  _=_:=by ring
lemma lA {z:ℕ} (hz:P.parts z={ξ})
  {H:ἄ n}
  (hH:H.nodes=P.nodes (ϝ z (Dyadic.dx (λj=>(P.Ἆ G j).card) z)))
  (Bad:ν (κ m)) {c:ζ} (hc:0<=c)
  (zJ:∀A∈H.nodes,((Bad∩H.ab G A).card:ζ)<=c*(G.cut ξ A).card)
  (i:ℕ) (hiz:i<=z):
  ((Bad∩P.Ἆ G i).card:ζ)<=16*c*(P.Ἆ G i).card:=by
 classical
 by_cases hzero:(P.Ἆ G i).card=0
 ·have hz':P.Ἆ G i=∅:=Vv.mp hzero
  simp [hz']
 have hip:0<(P.Ἆ G i).card:=Qj hzero
 obtain ⟨j,hj,hji,yC⟩:=Dyadic.representative (M:=λj=>(P.Ἆ G j).card) hiz hip
 have xy:=Dyadic.tB hip yC
 calc
  ((Bad∩P.Ἆ G i).card:ζ)<=((Bad∩P.Ἆ G j).card:ζ):=by
   exact_mod_cast ϛ (inter_subset_inter_left (P.jX G hji))
  _<=8*c*(P.Ἆ G j).card:=P.kJ G hz hH Bad hc zJ hj
  _<=8*c*(2*(P.Ἆ G i).card):=by
   apply Β _ (by positivity)
   exact_mod_cast xy.le
  _=_:=by ring
end ἀ.ἅ.bx
end ἁ
namespace ἁ
universe uE
open Matrix Finset
open scoped MatrixOrder
namespace ἀ
lemma pa {E:Type uE} [ο E] (B:ν E) (R:E ->ζ)
  (hR:∀e∈B,0<=R e) {t a:ζ} (ht:0<t)
  (AU:(B.card:ζ)⁻¹*(∑e∈B,R e)<=a):
  ((B.filter (λe=>t<R e)).card:ζ)<=a/t*B.card:=by
 classical
 by_cases hz:B=∅
 ·simp[hz]
 have hc:(0:ζ)<B.card:=Þ.mpr (ϥ.mpr (Ĵ.mpr hz))
 have hs:(∑e∈B,R e)<=a*B.card:=by
  rw[ϣ,<-Č]at AU
  exact (ϩ hc).mp AU
 have hm:((B.filter (λe=>t<R e)).card:ζ)*t<=∑e∈B,R e:=by
  calc
   _=∑e∈B.filter (λe=>t<R e),t:=by simp
   _<=∑e∈B.filter (λe=>t<R e),R e:=Ο (λe he=>(π.mp he).2.le)
   _<=_:=ģ (ϕ _ _) (λe he _=>hR e he)
 have hh:=(Ä ht).mpr (hm.trans hs)
 calc
  _<=(a*(B.card:ζ))/t:=hh
  _=_:=by ring
namespace ἅ
variable {n m:ℕ} (G:ἅ n m)
lemma pz (H:ἄ n) (A:ν (κ n)):H.ab G A⊆G.cut ξ A:=by
 intro e he
 exact π.mpr ⟨Α _,(π.mp he).2⟩
lemma qc (v:κ n) (q:ζ):G.aF {v} q:=by
 intro S hS hS'
 have hlt:=TH hS'
 simp only[QC]at hlt
 have hp:=ϥ.mpr hS
 omega
lemma vl (P:bx n) (I:ν ℕ) (H:ἄ n) (hH:H.nodes=P.nodes I)
  {q:ζ} (Am:∀i∈I,∀A∈P.parts i,G.aF A q):H.ak G q:=by
 intro A hA
 rw [hH]at hA
 rcases P.dP.mp hA with ⟨i,hi,hA⟩| ⟨v,rfl⟩
 ·exact Am i hi A hA
 ·exact G.qc v q
lemma qe {H:ἄ n} {q:ℕ} (hq:0<q) (hn:0<n)
  (hc:G.aC 1) {a t:ζ} (ha:0<=a) (ht:0<t)
  (D:ς (κ n) (κ n) ζ) (hD:D.PosDef)
  (xS:∀S:ν (κ n),S.Nonempty ->S≠ξ ->bn D (aN S)<=(G.cut ξ S).card)
  (AU:∀A∈H.nodes,A≠ξ ->((G.cut ξ A).card:ζ)/q<=(H.ab G A).card ->
   ye.bw G.ag (H.ab G) A D<=a):
  ∃Y∈G.aA,∀A∈H.nodes,
   (((ξ.filter (λe=>t<G.an Y e))∩H.ab G A).card:ζ)<=
   (a/t+1/(q:ζ))*(G.cut ξ A).card:=by
 let Y:=G.fk+D
 have hY:Y.PosDef:=(G.kx hn).add hD
 have hYm:Y∈G.aA:=by
  refine ⟨OY (NI.mpr hD.posSemidef),?_⟩
  intro S hS hS'
  rw [oh,G.od]
  have h1:(1:ζ)<=(G.cut ξ S).card:=by exact_mod_cast hc S hS hS'
  have xu:(S.card:ζ)<=n:=by exact_mod_cast (show S.card<=n by simpa using QY S)
  have hdiv:=(ĩ (Þ.mpr hn)).mpr xu
  linarith [xS S hS hS']
 have hRY (e:κ m):G.an Y e<=G.an D e:=by
  apply G.eI hY hD
  have hb:=NI.mpr (G.kx hn).posSemidef
  exact le_add_of_nonneg_left hb
 have zc:0<=a/t:=ϻ ha ht.le
 have hqR:(0:ζ)<q:=Þ.mpr hq
 refine ⟨Y,hYm,λA hA=>?_⟩
 have xC:=G.pz H A
 have xu:((H.ab G A).card:ζ)<=(G.cut ξ A).card:=by exact_mod_cast ϛ xC
 have Dx:(ξ.filter (λe=>t<G.an Y e))∩H.ab G A⊆
   (H.ab G A).filter (λe=>t<G.an D e):=by
  intro e he
  obtain ⟨hb,heA⟩:=ϒ.mp he
  exact π.mpr ⟨heA,(π.mp hb).2.trans_le (hRY e)⟩
 by_cases xp:A=ξ
 ·subst A
  have he:G.cut ξ ξ=∅:=by ext e;simp[cut]
  have ho:H.ab G ξ=∅:=subset_empty.mp (he▸xC)
  simp [ho,he]
 by_cases DS:((G.cut ξ A).card:ζ)/q<=(H.ab G A).card
 ·have hm:=pa (H.ab G A) (G.an D) (λe _=>G.qh hD e)
   ht (AU A hA xp DS)
  calc
   _<=(((H.ab G A).filter (λe=>t<G.an D e)).card:ζ):=by exact_mod_cast ϛ Dx
   _<=a/t*(H.ab G A).card:=hm
   _<=a/t*(G.cut ξ A).card:=Β xu zc
   _<=_:=by
    have Dh:0<=1/(q:ζ)*(G.cut ξ A).card:=by positivity
    nlinarith
 ·have hb:(((ξ.filter (λe=>t<G.an Y e))∩H.ab G A).card:ζ)<=
    (H.ab G A).card:=by exact_mod_cast ϛ (Pe)
  have hm:=(ó DS).le
  have Dh:0<=a/t*(G.cut ξ A).card:=ϐ zc (Ψ _)
  calc
   _<=((H.ab G A).card:ζ):=hb
   _<=((G.cut ξ A).card:ζ)/q:=hm
   _<=_:=by nlinarith[show ((G.cut ξ A).card:ζ)/q=(1/(q:ζ))*(G.cut ξ A).card by ring]
end ἅ
end ἀ
end ἁ
namespace ἁ
open Matrix Finset
open scoped MatrixOrder Classical
namespace ἀ.ἅ
lemma gT:∃qH:ℕ,2<=qH∧∀q:ℕ,qH<=q ->
  ∀(n m:ℕ) (G:ἅ n m),0<n ->G.ar ξ q ->
  ∀(R:κ m ->ζ) (t:ζ),0<t ->∃Y∈G.aA,∀s:ζ,
   (((ξ.filter (λe=>t<G.an Y e))∩
    G.Ἆ ξ (G.aW (G.aB R s) q)).card:ζ)<=
   16*((q:ζ)^(-31/40:ζ)/t+1/(q:ζ))*
    (G.Ἆ ξ (G.aW (G.aB R s) q)).card:=by
 obtain ⟨qH,hqH,BE⟩:=ἄ.ox
 refine ⟨qH,hqH,?_⟩
 intro q hq n m G hn yI R t ht
 have hqp:0<q:=by omega
 let P:=G.ey R q
 let I:=ϝ m (Dyadic.dx (λj=>(P.Ἆ G j).card) m)
 have xp:P.parts m={ξ}:=G.qr R hn yI
 obtain ⟨H,hH⟩:=P.rU I ⟨m,QT _ _,xp▸ŝ _⟩
 have Am:H.ak G q:=G.vl P I H hH (λi _=>G.pB R q i)
 let M:=H.nodes.filter (λA=>A≠ξ∧((G.cut ξ A).card:ζ)/q<=(H.ab G A).card)
 obtain ⟨D,hD,xS,AU⟩:=BE q hq n m G H Am M (ϕ _ _)
  (λA hA=>(π.mp hA).2.1) (λA hA=>(π.mp hA).2.2)
 have hc:G.aC 1:=λS hS hS'=>(by omega:1<=q).trans (ἄ.eS Am S hS hS')
 obtain ⟨Y,hYm,zJ⟩:=G.qe hqp hn hc (ð (Ψ q) _) ht D hD xS
  (λA hA hA' hr=>AU A (π.mpr ⟨hA,hA',hr⟩))
 refine ⟨Y,hYm,λs=>?_⟩
 have hz:(G.aB R s).card<=m:=by simpa using QY (G.aB R s)
 have hh:=P.lA G xp hH (ξ.filter (λe=>t<G.an Y e))
  (by positivity:0<=(q:ζ)^(-31/40:ζ)/t+1/(q:ζ)) zJ (G.aB R s).card hz
 have heq:P.Ἆ G (G.aB R s).card=G.Ἆ ξ (G.aW (G.aB R s) q):=by
  rw[G.mI,G.mF]
 simpa only[heq] using hh
end ἀ.ἅ
end ἁ
namespace ἁ
universe uV uV2 uW uI uV3 uV4 uV5 uE
namespace ἀ.FixedPoint
open Finset
abbrev Chain (V:Type uV):=ν V→₀ ϲ 2
variable {V:Type uV2} {W:Type uW} [ο V] [ο W]
def face (s:ν V):Chain V:=Finsupp.single s 1
def boundary:Chain V→ₗ[ϲ 2] Chain V:=
 Nh (ϲ 2) (λs:ν V=>∑v∈s,face (s.erase v))
lemma cv (s:ν V):boundary (face s)=∑v∈s,face (s.erase v):=by
 simp[face,boundary]
lemma jt:boundary (face (∅:ν V))=0:=by
 simp[cv]
def ἓ (v:V):Chain V→ₗ[ϲ 2] Chain V:=
 Nh (ϲ 2) (λs:ν V=>
  if v∈s then 0 else face (ϝ v s))
lemma dd (v:V) (s:ν V):
  ἓ v (face s)=if v∈s then 0 else face (ϝ v s):=by
 simp[ἓ,face]
omit [ο V]in
lemma add_self (c:Chain V):c+c=0:=by
 ext s
 exact CharTwo.add_self_eq_zero (c s)
lemma pO (v:V) (s:ν V):
  boundary (ἓ v (face s))+ἓ v (boundary (face s))=face s:=by
 classical
 by_cases hv:v∈s
 ·rw[dd,ϭ hv,ŭ,é,cv,À]
  rw [RS v hv]
  ·rw[dd,Ϭ (by simp),UL hv]
  ·intro w hw hwv
   rw [dd,ϭ (Ð.mpr ⟨Ϲ hwv,hv⟩)]
 ·rw[dd,Ϭ hv,cv,Ŧ hv,Finset.erase_insert hv,
   cv,À]
  simp only[dd]
  have heq:(∑w∈s,face ((ϝ v s).erase w))=
    ∑w∈s,if v∈s.erase w then 0 else face (ϝ v (s.erase w)):=by
   apply Ρ rfl
   intro w hw
   rw[Ϭ (λh=>hv (Ϯ h)),
    Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hw hv).symm]
  rw[heq,Tw,add_self,ϧ]
lemma vq (v:V) (c:Chain V):
  boundary (ἓ v c)+ἓ v (boundary c)=c:=by
 have h:boundary.comp (ἓ v)+(ἓ v).comp boundary=
   (TK:Chain V→ₗ[ϲ 2] Chain V):=by
  apply Pv
  intro s
  apply OS
  simpa [face] using pO v s
 exact Ν (λf:Chain V→ₗ[ϲ 2] Chain V=>f c) h
lemma dA (v:V) (c:Chain V):
  boundary (ἓ v c)=c+ἓ v (boundary c):=by
 have h:=Ν (λz=>z+ἓ v (boundary c)) (vq v c)
 simpa only[Tw,add_self,ϧ] using h
lemma mc (s:ν V):boundary (boundary (face s))=0:=by
 induction s using ŷ with
 | empty=>simp[jt]
 | @insert v s hv ih=>
  have hs:face (ϝ v s)=ἓ v (face s):=by simp[dd,hv]
  rw[hs,dA,Ĉ,dA,ih,ŭ,ϧ,
   add_self]
lemma boundary_boundary (c:Chain V):boundary (boundary c)=0:=by
 have h:boundary.comp boundary=(0:Chain V→ₗ[ϲ 2] Chain V):=by
  apply Pv
  intro s
  apply OS
  simpa [face] using mc s
 exact Ν (λf:Chain V→ₗ[ϲ 2] Chain V=>f c) h
def df (s:ν V):Chain (ν V):=
 if _hs:s=∅then face ∅else
  ἓ s (∑v:s,df (s.erase v.1))
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem v.2
def bk:Chain V→ₗ[ϲ 2] Chain (ν V):=
 Nh (ϲ 2) df
lemma db (s:ν V):bk (face s)=df s:=by
 simp[bk,face]
lemma lv:df (∅:ν V)=face ∅:=by rw[df,Ų rfl]
lemma mi (s:ν V) (hs:s.Nonempty):
  df s=ἓ s (bk (boundary (face s))):=by
 rw[df,dif_neg hs.ne_empty,cv]
 simp only[À,db]
 exact Ă s (λv=>ἓ s (df (s.erase v)))
lemma oQ (s:ν V):
  boundary (df s)=bk (boundary (face s)):=by
 induction s using Nu with
 | _ s ih=>
  by_cases hs:s=∅
  ·subst s
   simp [lv,jt]
  ·rw[mi s (Ĵ.mpr hs),dA]
   suffices boundary (bk (boundary (face s)))=0 by simp[this]
   rw [cv,À,À]
   simp only[db]
   have heq:(∑v∈s,boundary (df (s.erase v)))=
     bk (boundary (boundary (face s))):=by
    rw[cv,À,À]
    apply Ρ rfl
    intro v hv
    exact ih (s.erase v) (Po hv)
   rw[heq,boundary_boundary,ŭ]
lemma nX (c:Chain V):
  boundary (bk c)=bk (boundary c):=by
 have h:(boundary:Chain (ν V)→ₗ[ϲ 2] Chain (ν V)).comp bk=
   (bk:Chain V→ₗ[ϲ 2] _).comp boundary:=by
  apply Pv
  intro s
  apply OS
  change boundary (bk (face s))=bk (boundary (face s))
  rw [db]
  exact oQ s
 exact Ν (λf:Chain V→ₗ[ϲ 2] Chain (ν V)=>f c) h
def rename (f:V ->W):Chain V→ₗ[ϲ 2] Chain W:=by
 classical
 exact Nh (ϲ 2) (λs:ν V=>
  if ý f (s:Κ V)then face (s.image f)else 0)
omit [ο V]in
lemma ei (f:V ->W) (s:ν V):
  rename f (face s)=if ý f (s:Κ V)then face (s.image f)else 0:=by
 classical
 simp[rename,face]
lemma rH (f:V ->W) (v:V) (s:ν V):
  rename f (ἓ v (face s))=ἓ (f v) (rename f (face s)):=by
 classical
 by_cases hv:v∈s
 ·rw[dd,ϭ hv,ŭ,ei]
  split_ifs with h
  ·simp[dd,Qn f hv]
  ·simp
 ·rw[dd,Ϭ hv,ei,ei]
  have hinj:ý f (↑(ϝ v s):Κ V)↔
    ý f (s:Κ V)∧f v∉s.image f:=by
   simpa using (Set.injOn_insert (f:=f) (s:=(s:Κ V)) hv)
  simp only[hinj]
  by_cases hs:ý f (s:Κ V)
  ·by_cases hf:f v∈s.image f
   ·simp[hs,hf,dd]
   ·simp[hs,hf,dd,Finset.image_insert]
  ·simp[hs]
lemma sj (f:V ->W) (v:V) (c:Chain V):
  rename f (ἓ v c)=ἓ (f v) (rename f c):=by
 have h:(rename f).comp (ἓ v)=(ἓ (f v)).comp (rename f):=by
  apply Pv
  intro s
  apply OS
  simpa [face] using rH f v s
 exact Ν (λg:Chain V→ₗ[ϲ 2] Chain W=>g c) h
lemma nY (f:V ->W) (s:ν V):
  boundary (rename f (face s))=rename f (boundary (face s)):=by
 classical
 induction s using ŷ with
 | empty=>simp[ei,jt]
 | @insert v s hv ih=>
  have heq:face (ϝ v s)=ἓ v (face s):=by simp[dd,hv]
  rw [heq,sj,dA,dA,Ĉ,sj,ih]
lemma tf (f:V ->W) (c:Chain V):
  boundary (rename f c)=rename f (boundary c):=by
 have h:boundary.comp (rename f)=(rename f).comp boundary:=by
  apply Pv
  intro s
  apply OS
  simpa [face] using nY f s
 exact Ν (λg:Chain V→ₗ[ϲ 2] Chain W=>g c) h
def Supported (P:ν V ->Prop) (c:Chain V):Prop:=
 ∀s,¬P s ->c s=0
omit [ο V]in
lemma iS (P:ν V ->Prop):Supported P 0:=by
 intro s hs;rfl
omit [ο V]in
lemma fC {P:ν V ->Prop} {s:ν V} (hs:P s):
  Supported P (face s):=by
 intro t ht
 have hne:s≠t:=λh=>ht (h▸hs)
 simp [face,Ϲ hne]
omit [ο V]in
lemma uu {P:ν V ->Prop} {c d:Chain V}
  (hc:Supported P c) (hd:Supported P d):Supported P (c+d):=by
 intro s hs
 simp [hc s hs,hd s hs]
omit [ο V]in
lemma ts {P:ν V ->Prop} {c:Chain V}
  (hc:Supported P c) (a:ϲ 2):Supported P (a•c):=by
 intro s hs
 simp [hc s hs]
omit [ο V]in
lemma oT {I:Type uI} (s:ν I) (f:I ->Chain V)
  {P:ν V ->Prop} (h:∀i∈s,Supported P (f i)):
  Supported P (∑i∈s,f i):=by
 classical
 induction s using ŷ with
 | empty=>simpa using iS P
 | @insert i s hi ih=>
  rw[Ŧ hi]
  exact uu (h i (QT ..))
   (ih (λj hj=>h j (Ż hj)))
omit [ο V]in
lemma ms (c:Chain V):c=∑s∈c.support,c s•face s:=by
 simpa[Finsupp.sum,face] using (Finsupp.sum_single c).symm
omit [ο V]in
omit [ο W]in
lemma kc (L:Chain V→ₗ[ϲ 2] Chain W)
  {P:ν V ->Prop} {Q:ν W ->Prop} {c:Chain V}
  (hc:Supported P c) (hL:∀s,P s ->Supported Q (L (face s))):
  Supported Q (L c):=by
 classical
 rw[ms c,À]
 apply oT
 intro s hs
 rw [ĝ]
 apply ts
 apply hL s
 by_contra hn
 exact (Qo.mp hs) (hc s hn)
lemma tu (v:V) {P Q:ν V ->Prop} {c:Chain V}
  (hc:Supported P c) (h:∀s,P s ->v∉s ->Q (ϝ v s)):
  Supported Q (ἓ v c):=by
 apply kc (ἓ v) hc
 intro s hs
 rw [dd]
 split_ifs with hv
 ·exact iS Q
 ·exact fC (h s hs hv)
omit [ο V]in
lemma supported_mono {P Q:ν V ->Prop} {c:Chain V}
  (hc:Supported P c) (h:∀s,P s ->Q s):Supported Q c:=by
 intro s hs
 exact hc s (λhp=>hs (h s hp))
def Flag (s:ν V) (t:ν (ν V)):Prop:=
 t.card=s.card∧(∀a∈t,a.Nonempty∧a⊆s)∧
  ∀a∈t,∀b∈t,a⊆b∨b⊆a
lemma rr (s:ν V):Supported (Flag s) (df s):=by
 induction s using Nu with
 | _ s ih=>
  by_cases hs:s=∅
  ·subst s
   rw [lv]
   apply fC
   simp [Flag]
  ·rw[mi s (Ĵ.mpr hs),cv]
   simp only[À,db]
   apply oT
   intro v hv
   apply tu s (ih (s.erase v) (Po hv))
   intro t ht hst
   rcases ht with ⟨xu,xC,Gp⟩
   refine ⟨?_,?_,?_⟩
   ·rw[Ng hst,xu,OM hv]
    have xB:0<s.card:=ϥ.mpr ⟨v,hv⟩
    omega
   ·intro a ha
    rcases Ϙ.mp ha with ha| ha
    ·subst a
     exact ⟨Ĵ.mpr hs,Ý s⟩
    ·exact ⟨(xC a ha).1,(xC a ha).2.trans (ā v s)⟩
   ·intro a ha b hb
    rcases Ϙ.mp ha with ha| ha
    ·subst a
     rcases Ϙ.mp hb with hb| hb
     ·subst b
      exact Θ (Ý s)
     ·exact Γ ((xC b hb).2.trans (ā v s))
    ·rcases Ϙ.mp hb with hb| hb
     ·subst b
      exact Θ ((xC a ha).2.trans (ā v s))
     ·exact Gp a ha b hb
omit [ο V]in
lemma rp (f:V ->W) {P:ν V ->Prop} {Q:ν W ->Prop}
  {c:Chain V} (hc:Supported P c)
  (h:∀s,P s ->ý f (s:Κ V) ->Q (s.image f)):
  Supported Q (rename f c):=by
 classical
 apply kc (rename f) hc
 intro s hs
 rw [ei]
 split_ifs with hf
 ·exact fC (h s hs hf)
 ·exact iS Q
lemma oR {s:ν V} {v:V} (hv:v∈s):
  boundary (face s) (s.erase v)=1:=by
 classical
 rw[cv,Tp]
 rw [RS v hv]
 ·simp[face]
 ·intro w hw hwv
  have hne:s.erase w≠s.erase v:=λh=>hwv ((Finset.erase_inj s hw).mp h)
  simp [face,Ϲ hne]
lemma lr {c:Chain V} {s:ν V}
  (hc:Supported (λt=>t=s) c):c=c s•face s:=by
 ext t
 by_cases ht:t=s
 ·subst t;simp[face]
 ·simp[hc t ht,face,ht]
lemma uw (F:Chain V→ₗ[ϲ 2] Chain W) (f:W ->V)
  (xM:∀c,boundary (F c)=F (boundary c))
  (yd:F (face ∅)=face ∅) (s:ν V)
  (yB:∀u⊆s,Supported
   (λt=>t.card=u.card∧∀w∈t,f w∈u) (F (face u))):
  rename f (F (face s))=face s:=by
 classical
 induction s using Nu with
 | _ s ih=>
  by_cases hs:s=∅
  ·subst s
   rw [yd]
   simp [ei]
  ·have BW:Supported (λt=>t=s) (rename f (F (face s))):=by
    apply rp f (yB s (Ý s))
    intro t ht hf
    apply PK
    ·intro v hv
     obtain ⟨w,hw,rfl⟩:=Ε.mp hv
     exact ht.2 w hw
    ·rw[Finset.card_image_of_injOn hf,ht.1]
   have hb:boundary (rename f (F (face s)))=boundary (face s):=by
    rw[tf,xM,cv]
    simp only[À]
    apply Ρ rfl
    intro v hv
    exact ih (s.erase v) (Po hv)
     (λu hu=>yB u (hu.trans (ā v s)))
   obtain ⟨v,hv⟩:=Ĵ.mpr hs
   have heq:=lr BW
   rw [heq,ĝ]at hb
   have zc:=Ν (λc:Chain V=>c (s.erase v)) hb
   simp only[Finsupp.smul_apply,ϔ,oR hv,Ϥ]at zc
   rw [heq,zc,ğ]
omit [ο W]in
omit [ο V]in
lemma kY (L:Chain V→ₗ[ϲ 2] Chain W)
  (c:Chain V) (s:ν W) (hs:(L c) s≠0):
  ∃t∈c.support,(L (face t)) s≠0:=by
 classical
 by_contra! hn
 apply hs
 conv_lhs=>rw[ms c]
 rw [À,Tp]
 apply Ţ
 intro t ht
 simp [ĝ,hn t ht]
lemma sH (F:Chain V→ₗ[ϲ 2] Chain W) (f:W ->V)
  (xM:∀c,boundary (F c)=F (boundary c))
  (yd:F (face ∅)=face ∅) (s:ν V)
  (yB:∀u⊆s,Supported
   (λt=>t.card=u.card∧∀w∈t,f w∈u) (F (face u))):
  ∃t∈(F (face s)).support,ý f (t:Κ W)∧t.image f=s:=by
 classical
 have Ck:=uw F f xM yd s yB
 have zc:(rename f (F (face s))) s≠0:=by rw[Ck];simp[face]
 obtain ⟨t,ht,hn⟩:=kY (rename f) (F (face s)) s zc
 rw [ei]at hn
 split_ifs at hn with hf
 ·refine ⟨t,ht,hf,?_⟩
  by_contra heq
  exact hn (by simp[face,Ϲ heq])
 ·exact (hn rfl).elim
def rh (V:Type uV3):ℕ ->Type _
 | 0=>V
 | k+1=>ν (rh V k)
instance rP (V:Type uV4) [ο V]:
  (k:ℕ) ->ο (rh V k)
 | 0=>inferInstanceAs (ο V)
 | k+1=>letI:=rP V k
   inferInstanceAs (ο (ν (rh V k)))
def bu:(k:ℕ) ->Chain V→ₗ[ϲ 2] Chain (rh V k)
 | 0=>TK
 | k+1=>bk.comp (bu k)
lemma kv (k:ℕ) (c:Chain V):
  boundary (bu k c)=bu k (boundary c):=by
 induction k with
 | zero=>rfl
 | succ k ih=>
  change boundary (bk (bu k c))=
   bk (bu k (boundary c))
  rw[nX,ih]
lemma mP (k:ℕ):
  bu k (face (∅:ν V))=face ∅:=by
 induction k with
 | zero=>rfl
 | succ k ih=>
  change bk (bu k (face (∅:ν V)))=face ∅
  rw [ih,db,lv]
def mean (z:V ->ζ) (s:ν V):ζ:=(∑v∈s,z v)/s.card
omit [ο V]in
lemma vY {z:V ->ζ} {s:ν V} (h:∀v∈s,0<=z v):
 0<=mean z s:=ϻ (Ϡ h) (Ψ _)
omit [ο V]in
lemma wN {z:V ->ζ} {s:ν V} (h:∀v∈s,z v=0):
 mean z s=0:=by simp[mean,Ţ h]
omit [ο V]in
lemma sQ (z:V ->ζ) (a b:ν V) (ha:a.Nonempty)
  (hb:b.Nonempty):
  mean z a -mean z b=
   (∑w∈a×ˢb,(z w.1 -z w.2))/((a.card:ζ)*b.card):=by
 have hac:(a.card:ζ)≠0:=by exact_mod_cast ha.card_ne_zero
 have hbc:(b.card:ζ)≠0:=by exact_mod_cast hb.card_ne_zero
 have hsum:(∑w∈a×ˢb,(z w.1 -z w.2))=
   (b.card:ζ)*(∑v∈a,z v) -(a.card:ζ)*(∑v∈b,z v):=by
  rw[Finset.sum_product]
  simp only[ï,Ç,Ò]
  simp only[ϙ]
 rw[hsum]
 unfold mean
 field_simp
lemma wO {z:V ->ζ} {a b t:ν V} {N:ℕ} {D:ζ}
  (ha:a⊆t) (hb:b⊆t) (hab:(a∩b).Nonempty)
  (ht:t.card<=N) (hD:0<=D)
  (hz:∀u∈t,∀v∈t,|z u -z v|<=D):
  |mean z a -mean z b|<=(1 -1/(N:ζ)^2)*D:=by
 classical
 obtain ⟨w,hw⟩:=hab
 obtain ⟨hwa,hwb⟩:=ϒ.mp hw
 have Fe:a.Nonempty:=⟨w,hwa⟩
 have Hf:b.Nonempty:=⟨w,hwb⟩
 have hac:0<(a.card:ζ):=by exact_mod_cast Fe.card_pos
 have hbc:0<(b.card:ζ):=by exact_mod_cast Hf.card_pos
 have Cc:0<(a.card:ζ)*b.card:=å hac hbc
 have hN:0<(N:ζ):=by
  have:0<N:=Õ Fe.card_pos ((ϛ ha).trans ht)
  exact_mod_cast this
 have hbound:(a.card:ζ)*b.card<=(N:ζ)^2:=by
  have h1:(a.card:ζ)<=N:=by exact_mod_cast (ϛ ha).trans ht
  have h2:(b.card:ζ)<=N:=by exact_mod_cast (ϛ hb).trans ht
  nlinarith [Sw h1 h2 hbc.le hN.le]
 have Bb:(w,w)∈a×ˢb:=RR.mpr ⟨hwa,hwb⟩
 have hsum:|∑p∈a×ˢb,(z p.1 -z p.2)|<=
   ((a.card:ζ)*b.card -1)*D:=by
  rw[<-ř _ _ Bb]
  simp only[Ů,ϧ]
  calc
   |∑p∈(a×ˢb).erase (w,w),(z p.1 -z p.2)|<=
     ∑p∈(a×ˢb).erase (w,w),|z p.1 -z p.2|:=
    Rn _ _
   _<=∑_p∈(a×ˢb).erase (w,w),D:=by
    apply Ο
    intro p hp
    obtain ⟨hu,hv⟩:=RR.mp (Ϯ hp)
    exact hz p.1 (ha hu) p.2 (hb hv)
   _=((a.card:ζ)*b.card -1)*D:=by
    simp only[Ç,Ò]
    congr 1
    rw[OM Bb,Nat.cast_sub (ϥ.mpr ⟨_,Bb⟩),
     Finset.card_product,Nat.cast_mul,VE]
 rw[sQ z a b Fe Hf,abs_div,TR Cc]
 apply Ō (Œ hsum Cc.le)
 apply (ϩ Cc).mpr
 have IU:0<(N:ζ)^2:=ę hN
 have Ig:((a.card:ζ)*b.card)/(N:ζ)^2<=1:=
  (ĩ IU).mpr hbound
 have:(((a.card:ζ)*b.card)/(N:ζ)^2)*D<=D:=
  (Υ Ig hD).trans_eq (Ϫ D)
 nlinarith[show (1/(N:ζ)^2)*((a.card:ζ)*b.card)=
   ((a.card:ζ)*b.card)/(N:ζ)^2 by ring]
section Ba
variable [σ V]
def sg (s:ν V) (x:V ->ζ):Prop:=
 (∀i,0<=x i)∧(∑i,x i)=1∧∀i,i∉s ->x i=0
def se (p:W ->V ->ζ) (s:ν W):V ->ζ:=
 λi=>mean (λw=>p w i) s
omit [ο V]in
omit [ο W]in
lemma tY {s:ν V} {t:ν W} {p:W ->V ->ζ}
  (ht:t.Nonempty) (hp:∀w∈t,sg s (p w)):
  sg s (se p t):=by
 refine ⟨?_,?_,?_⟩
 ·intro i
  exact vY (λw hw=>(hp w hw).1 i)
 ·change (∑i,(∑w∈t,p w i)/(t.card:ζ))=1
  rw [<-ī,ü]
  have hsum:(∑w∈t,∑i,p w i)=(t.card:ζ):=by
   calc
    _=∑_w∈t,(1:ζ):=Ρ rfl (λw hw=>(hp w hw).2.1)
    _=_:=by simp
  rw[hsum,Uv]
  exact_mod_cast ht.card_ne_zero
 ·intro i hi
  exact wN (λw hw=>(hp w hw).2.2 i hi)
def bY:(k:ℕ) ->rh V k ->V ->ζ
 | 0=>λ(v:V) i=>if v=i then 1 else 0
 | k+1=>se (bY k)
def el (N:ℕ):ζ:=1 -1/(N:ζ)^2
lemma jR {N:ℕ} (hN:0<N):0<=el N:=by
 have hn:(1:ζ)<=N:=by exact_mod_cast hN
 have hs:0<(N:ζ)^2:=by positivity
 unfold el
 have hsq:(1:ζ)<=(N:ζ)^2:=by nlinarith
 exact Ì.mpr ((ĩ hs).mpr hsq)
lemma qy {N:ℕ} (hN:0<N):el N<1:=by
 have hn:(0:ζ)<N:=by exact_mod_cast hN
 unfold el
 have:0<1/(N:ζ)^2:=by positivity
 linarith
def fY (k:ℕ) (s:ν V) (t:ν (rh V k)):Prop:=
 t.card=s.card∧(∀v∈t,sg s (bY k v))∧
  ∀u∈t,∀v∈t,∀i,
   |bY k u i -bY k v i|<=(el (Λ V))^k
lemma eG (hV:0<Λ V) (k:ℕ) (s:ν V):
  Supported (fY k s) (bu k (face s)):=by
 classical
 induction k with
 | zero=>
  change Supported (fY 0 s) (face s)
  apply fC
  refine ⟨rfl,?_,?_⟩
  ·intro v hv
   change V at v
   refine ⟨?_,?_,?_⟩
   ·intro i
    simp only[bY]
    split_ifs<;>norm_num
   ·simp[bY]
   ·intro i hi
    have hne:v≠i:=λh=>hi (h▸hv)
    simp only[bY]
    exact Ϭ hne
  ·intro u hu v hv i
   simp only[bY,pow_zero]
   split_ifs<;>norm_num
 | succ k ih=>
  change Supported (fY (k+1) s)
   (bk (bu k (face s)))
  apply kc bk ih
  intro t ht
  rw [db]
  apply supported_mono (rr t)
  intro u hu
  refine ⟨hu.1.trans ht.1,?_,?_⟩
  ·intro a ha
   exact tY (hu.2.1 a ha).1
    (λw hw=>ht.2.1 w ((hu.2.1 a ha).2 hw))
  ·intro a ha b hb i
   change ν (rh V k)at a b
   have hab:(a∩b).Nonempty:=by
    rcases hu.2.2 a ha b hb with hab| hba
    ·obtain ⟨w,hw⟩:=(hu.2.1 a ha).1
     exact ⟨w,ϒ.mpr ⟨hw,hab hw⟩⟩
    ·obtain ⟨w,hw⟩:=(hu.2.1 b hb).1
     exact ⟨w,ϒ.mpr ⟨hba hw,hw⟩⟩
   have xu:t.card<=Λ V:=by
    rw[ht.1]
    exact QY s
   have hm:=wO (z:=λw=>bY k w i)
    (hu.2.1 a ha).2 (hu.2.1 b hb).2 hab xu
    (Sx (jR hV) k)
    (λv hv w hw=>ht.2.2 v hv w hw i)
   simpa[bY,se,el,UB,ϣ] using hm
def simplex (V:Type uV5) [σ V]:Κ (V ->ζ):=
 {x| (∀i,0<=x i)∧∑i,x i=1}
omit [ο V]in
lemma oU {x y:V ->ζ}
  (hx:x∈simplex V) (hy:y∈simplex V):
  ∃i,0<x i∧y i<=x i:=by
 by_contra! hn
 have hex:∃i,0<x i:=by
  by_contra! h
  have hs:=Vw (s:=(ξ:ν V)) (λi _=>h i)
  rw [hx.2]at hs
  norm_num at hs
 obtain ⟨i,hi⟩:=hex
 have hle:∀j,x j<=y j:=by
  intro j
  by_cases hj:0<x j
  ·exact (hn j hj).le
  ·have he:x j=0:=Ϻ (đ.mp hj) (hx.1 j)
   rw [he]
   exact hy.1 j
 have hs:=Finset.sum_lt_sum (λj (_:j∈(ξ:ν V))=>hle j)
  ⟨i,Α i,hn i hi⟩
 rw[hx.2,hy.2]at hs
 exact (Tz (1:ζ)) hs
abbrev Delta (V:Type uV5) [σ V]:={x:V ->ζ//x∈simplex V}
lemma mC [è V] (F:Delta V ->Delta V) (k:ℕ):
  ∃x:V ->Delta V,(∀i,(F (x i)).1 i<=(x i).1 i)∧
   ∀i j a,|(x i).1 a -(x j).1 a|<=(el (Λ V))^k:=by
 classical
 let label:rh V k ->V:=λv=>
  if h:bY k v∈simplex V then
   (oU h (F ⟨bY k v,h⟩).2).choose
  else VV Xh
 have zq (v:rh V k) (hv:bY k v∈simplex V):
   0<bY k v (label v)∧
   (F ⟨bY k v,hv⟩).1 (label v)<=bY k v (label v):=by
  dsimp[label]
  rw [Ų hv]
  exact (oU hv (F ⟨bY k v,hv⟩).2).choose_spec
 have hV:0<Λ V:=OA
 have yB (u:ν V) (_:u⊆ξ):
   Supported (λt=>t.card=u.card∧∀w∈t,label w∈u)
    (bu k (face u)):=by
  apply supported_mono (eG hV k u)
  intro t ht
  refine ⟨ht.1,?_⟩
  intro w hw
  have hp:=ht.2.1 w hw
  have hl:=(zq w ⟨hp.1,hp.2.1⟩).1
  by_contra hn
  rw [hp.2.2 _ hn]at hl
  exact (Tz 0) hl
 obtain ⟨t,ht,_,heq⟩:=sH (bu k) label
  (kv k) (mP k) ξ yB
 have Cn:fY k ξ t:=by
  by_contra hn
  exact (Qo.mp ht)
   (eG hV k ξ t hn)
 have Im:∀i:V,∃v∈t,label v=i:=by
  intro i
  have:i∈t.image label:=heq▸Α i
  exact Ε.mp this
 choose v hv hl using Im
 let x:V ->Delta V:=λi=>
  ⟨bY k (v i),(Cn.2.1 (v i) (hv i)).1,
   (Cn.2.1 (v i) (hv i)).2.1⟩
 refine ⟨x,?_,?_⟩
 ·intro i
  have hi:=(zq (v i) (x i).2).2
  simpa only[hl i] using hi
 ·intro i j a
  exact Cn.2.2 (v i) (hv i) (v j) (hv j) a
lemma ot [è V] (F:Delta V ->Delta V) (hF:ϵ F):
  ∃x,F x=x:=by
 classical
 have Du:VA (simplex V):=by
  have heq:simplex V=(⋂i:V,{x:V ->ζ| 0<=x i})∩
    {x:V ->ζ| ∑i,x i=1}:=by
   ext x
   simp [simplex]
  rw[heq]
  exact (Ph λi=>Uy Ó (Rk i)).inter
   (isClosed_eq (by fun_prop) Ó)
 have CE:Tq (simplex V):=
  IsCompact.of_isClosed_subset (s:=Ø (0:V ->ζ) 1) isCompact_Icc Du (by
   intro x hx
   refine ⟨hx.1,λi=>?_⟩
   change x i<=1
   exact hx.2▸Rw (λj _=>hx.1 j) (Α i))
 let:TF (Delta V):=NX.mp CE
 choose x zq Gx using mC F
 let i₀:V:=VV Xh
 obtain ⟨z,_,φ,hφ,hz⟩:=Su.tendsto_subseq
  (x:=λk=>x k i₀) (λ_=>RX _)
 have hq0:=jR (OA (α:=V))
 have hq1:=qy (OA (α:=V))
 have hpow:=(tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hφ.tendsto_atTop
 have AQ (n:ℕ) (i:V):
   î (x (φ n) i) (x (φ n) i₀)<=(el (Λ V))^(φ n):=by
  change î (x (φ n) i).1 (x (φ n) i₀).1<=_
  apply (dist_pi_le_iff (Sx hq0 _)).mpr
  intro a
  exact Gx (φ n) i i₀ a
 have yF (i:V):ϗ (λn=>x (φ n) i) ϊ (nhds z):=by
  apply OO.mpr
  have hz':=OO.mp hz
  apply Xy (λ_=>dist_nonneg)
   (λn=>(Xf _ (x (φ n) i₀) _).trans (Ĭ (AQ n i) Å))
  simpa only[é,Of] using hpow.add hz'
 have hle (i:V):(F z).1 i<=z.1 i:=by
  have hc:ϵ (λy:Delta V=>y.1 i):=
   (Rk i).comp QM
  exact Qc ((hc.comp hF).tendsto z|>.comp (yF i))
   (hc.tendsto z|>.comp (yF i)) (PR (λn=>zq (φ n) i))
 refine ⟨z,ñ (funext λi=>?_)⟩
 have he:=(PS
  (λi (_:i∈(ξ:ν V))=>hle i)).mp ((F z).2.2.trans z.2.2.symm)
 exact he i (Α i)
end Ba
section zw
variable {E:Type uE} [OV E] [NormedSpace ζ E]
lemma iu {K:Κ E} (hK:Tq K)
  (hne:K.Nonempty) (hc:Ģ ζ K) (F:K ->K) (hF:ϵ F)
  {ε:ζ} (hε:0<ε):∃x:K,î x (F x)<=ε:=by
 classical
 obtain ⟨t,htK,FR,Bq⟩:=hK.finite_cover_balls hε
 let:σ t:=FR.fintype
 have Ek:t.Nonempty:=by
  obtain ⟨x,hx⟩:=hne
  have h:=Bq hx
  simp only[QK]at h
  obtain ⟨y,hy,_⟩:=h
  exact ⟨y,hy⟩
 let:è t:=Ek.to_subtype
 let zu (x:K) (i:t):ζ:=ϑ 0 (ε -î x.1 i.1)
 let total (x:K):ζ:=∑i:t,zu x i
 have Af (x:K) (i:t):0<=zu x i:=ϰ _ _
 have yZ (x:K):0<total x:=by
  obtain ⟨y,hyx⟩:=QK.mp (Bq x.2)
  obtain ⟨hy,hxy⟩:=QK.mp hyx
  apply Finset.sum_pos' (λi _=>Af x i)
  refine ⟨⟨y,hy⟩,Α _,?_⟩
  exact Õ (ÿ.mpr hxy) (û _ _)
 let weights (x:K):Delta t:=⟨λi=>zu x i/total x,
  (λi=>ϻ (Af x i) (yZ x).le),by
   rw[<-ī]
   exact Uv (yZ x).ne'⟩
 have DY (i:t):ϵ (λx:K=>zu x i):=
  Ó.max (Ó.sub (QM.dist Ó))
 have Fw:ϵ total:=PG _ (λi _=>DY i)
 have CS:ϵ weights:=by
  apply QX
  exact Vb (λi=>(DY i).div Fw (λx=>(yZ x).ne'))
 let combo (u:Delta t):K:=⟨∑i:t,u.1 i•i.1,
  hc.sum_mem (λi _=>u.2.1 i) u.2.2 (λi _=>htK i.2)⟩
 have Fx:ϵ combo:=by
  apply QX
  apply PG
  intro i _
  exact ((Rk i).comp QM).smul Ó
 have Dy (y:K):î (combo (weights y)) y<=ε:=by
  change î (∑i:t,(weights y).1 i•i.1) y.1<=ε
  rw [Xv]
  have he:(∑i:t,(weights y).1 i•i.1) -y.1=
    ∑i:t,(weights y).1 i•(i.1 -y.1):=by
   rw[Ρ rfl (λi _=>XD _ _ _),ï,
    <-RP,(weights y).2.2,ğ]
  rw[he]
  calc
   _<=∑i:t,‖(weights y).1 i•(i.1 -y.1)‖:=norm_sum_le _ _
   _<=∑i:t,(weights y).1 i*ε:=by
    apply Ο
    intro i _
    rw [Xk,Ś,Ũ ((weights y).2.1 i)]
    by_cases hi:zu y i=0
    ·have hw:(weights y).1 i=0:=by simp[weights,hi]
     simp only[hw,þ,Ϣ]
    ·have hd:î y.1 i.1<ε:=by
      have hp:0<zu y i:=(Af y i).lt_of_ne' hi
      dsimp [zu]at hp
      exact ÿ.mp ((lt_max_iff.mp hp).resolve_left (Tz 0))
     apply Β _ ((weights y).2.1 i)
     simpa only[<-Xv,dist_comm] using hd.le
   _=ε:=by rw[<-ě,(weights y).2.2,Ϫ]
 obtain ⟨u,hu⟩:=ot (λu=>weights (F (combo u)))
  (CS.comp (hF.comp Fx))
 refine ⟨combo u,?_⟩
 have:=Dy (F (combo u))
 rwa [hu]at this
lemma jr {K:Κ E} (hK:Tq K)
  (hne:K.Nonempty) (hc:Ģ ζ K) (F:K ->K) (hF:ϵ F):
  ∃x,F x=x:=by
 classical
 let:TF K:=NX.mp hK
 have BK (n:ℕ):(0:ζ)<1/((n:ζ)+1):=by positivity
 choose x hx using λn=>iu hK hne hc F hF (BK n)
 obtain ⟨z,_,φ,hφ,hz⟩:=Su.tendsto_subseq
  (x:=x) (λ_=>RX _)
 have yF:ϗ (λn=>î (x (φ n)) (F (x (φ n))))
   ϊ (nhds 0):=
  Xy (λ_=>dist_nonneg) (λn=>hx (φ n))
   (Px.comp hφ.tendsto_atTop)
 have hzero:î z (F z)=0:=tendsto_nhds_unique
  ((Qb.dist hF).tendsto z|>.comp hz) yF
 exact ⟨z,(dist_eq_zero.mp hzero).symm⟩
end zw
end ἀ.FixedPoint
end ἁ
namespace ἁ
universe uE
open Finset
namespace ἀ
lemma ni {E:Type uE} [OV E] [NormedSpace ζ E]
  {K:Κ E} (hK:Tq K) (hne:K.Nonempty) (hc:Ģ ζ K)
  (R:K ->K) {ε:ζ} (hε:0<ε):
  ∃X:K,∃C:ν K,∃w:K ->ζ,
   (∀c∈C,0<=w c)∧(∑c∈C,w c)=1∧
   (∑c∈C,w c•(R c).val)=X.val∧
   (∀c∈C,0<w c ->î c X<ε):=by
 classical
 let:TF K:=NX.mp hK
 obtain ⟨U,_,DW,DA⟩:=(Su:Tq (XA:Κ K)).finite_cover_balls hε
 let C:=DW.toFinset
 have xw (x:K):∃c∈C,î x c<ε:=by
  obtain ⟨c,hc⟩:=QK.mp (DA (RX x))
  obtain ⟨hcU,hxc⟩:=QK.mp hc
  exact ⟨c,DW.mem_toFinset.mpr hcU,hxc⟩
 let zu (x c:K):ζ:=ϑ 0 (ε-î x c)
 let total (x:K):ζ:=∑c∈C,zu x c
 have Af (x c:K):0<=zu x c:=ϰ _ _
 have ht (x:K):0<total x:=by
  obtain ⟨c,hc,hxc⟩:=xw x
  exact sum_pos' (λc _=>Af x c) ⟨c,hc,Õ (ÿ.mpr hxc) (û _ _)⟩
 let w (x c:K):ζ:=zu x c/total x
 have hw (x c:K):0<=w x c:=ϻ (Af x c) (ht x).le
 have hw1 (x:K):(∑c∈C,w x c)=1:=by
  dsimp[w]
  rw [<-ī]
  exact Uv (ht x).ne'
 have cb (c:K):ϵ (λx=>zu x c):=
  Ó.max (Ó.sub (Qb.dist Ó))
 have ct:ϵ total:=PG _ (λc _=>cb c)
 have cw (c:K):ϵ (λx=>w x c):=(cb c).div ct (λx=>(ht x).ne')
 let F (x:K):K:=⟨∑c∈C,w x c•(R c).val,
  hc.sum_mem (λc _=>hw x c) (hw1 x) (λc _=>(R c).property)⟩
 have cF:ϵ F:=by
  apply QX
  exact PG _ (λc _=>(cw c).smul Ó)
 obtain ⟨X,hX⟩:=FixedPoint.jr hK hne hc F cF
 refine ⟨X,C,w X,λc _=>hw X c,hw1 X,Ν RA hX,?_⟩
 intro c _ xB
 have hp:0<zu X c:=(div_pos_iff_of_pos_right (ht X)).mp xB
 have hh:î X c<ε:=ÿ.mp ((lt_max_iff.mp hp).resolve_left (Tz 0))
 simpa only[dist_comm] using hh
end ἀ
end ἁ
namespace ἁ
universe uI uV uE
open Matrix Finset
open scoped MatrixOrder
namespace ἀ
variable {I:Type uI} {V:Type uV} [σ V] [ο V]
def dy (C:ν I) (w:I ->ζ) (Y:I ->ς V V ζ) (t:ζ) (b:V ->ζ):ζ:=
 ∑i∈C,if t<bn (Y i)⁻¹ b then w i else 0
lemma pE (C:ν I) (w:I ->ζ) (Y:I ->ς V V ζ)
  (hw:∀i∈C,0<=w i) (hw1:(∑i∈C,w i)=1)
  (hY:∀i∈C,(Y i).PosDef) {X:ς V V ζ} (hX:X.PosDef)
  (heq:(∑i∈C,w i•Y i)=X) {t:ζ} (ht:0<t) (b:V ->ζ)
  (hb:dy C w Y t b<=1/2):bn X⁻¹ b<=2*t:=by
 classical
 let good:I ->ζ:=λi=>if t<bn (Y i)⁻¹ b then 0 else w i
 have yk:(∑i∈C,good i)+dy C w Y t b=1:=by
  rw[dy,<-Á,<-hw1]
  apply Ρ rfl
  intro i _
  dsimp [good]
  split_ifs<;>simp
 have yM:(1/2:ζ)<=∑i∈C,good i:=by linarith
 have ho:∀i∈C,good i•ψ b b<=(t*w i)•Y i:=by
  intro i hi
  dsimp [good]
  split_ifs with h
  ·simp only[UI]
   exact smul_nonneg (ϐ ht.le (hw i hi)) (NI.mpr (hY i hi).posSemidef)
  ·have hh:ψ b b<=t•Y i:=ŧ.mpr ((kL (hY i hi) b ht).mp (É h))
   simpa only[č,ϣ] using MS hh (hw i hi)
 have hs:(∑i∈C,good i)•ψ b b<=t•X:=by
  have hh:=Ο ho
  rw [<-RP]at hh
  rw [<-heq,Ł]
  convert hh using 1
  apply Ρ rfl
  intro i _
  rw [č]
 have He:0<=ψ b b:=NI.mpr (by simpa only[Ñ] using œ b)
 have zN:(1/2:ζ)•ψ b b<=t•X:=(smul_le_smul_of_nonneg_right yM He).trans hs
 have An:=MS zN (by norm_num:(0:ζ)<=2)
 have xq:ψ b b<=(2*t)•X:=by
  simpa only[č,show (2:ζ)*(1/2)=1 by norm_num,ğ] using An
 exact (kL hX b (by positivity)).mpr (ŧ.mp xq)
lemma qv {E:Type uE} [ο E] (B:ν E) (b:E ->V ->ζ)
  (C:ν I) (w:I ->ζ) (Y:I ->ς V V ζ)
  (hw:∀i∈C,0<=w i) (hw1:(∑i∈C,w i)=1)
  (hY:∀i∈C,(Y i).PosDef) {X:ς V V ζ} (hX:X.PosDef)
  (heq:(∑i∈C,w i•Y i)=X) {t δ:ζ} (ht:0<t)
  (xL:∀i∈C,0<w i ->((B.filter (λe=>t<bn (Y i)⁻¹ (b e))).card:ζ)<=δ*B.card):
  ((B.filter (λe=>2*t<bn X⁻¹ (b e))).card:ζ)<=2*δ*B.card:=by
 classical
 by_cases hB:B=∅
 ·simp[hB]
 have hBp:(0:ζ)<B.card:=Þ.mpr (ϥ.mpr (Ĵ.mpr hB))
 let z:=λe=>dy C w Y t (b e)
 have hz (e:E):0<=z e:=Ϡ (λi hi=>by split_ifs;exact hw i hi;exact Å)
 have hsum:(∑e∈B,z e)<=δ*B.card:=by
  calc
   _=∑i∈C,w i*((B.filter (λe=>t<bn (Y i)⁻¹ (b e))).card:ζ):=by
    dsimp[z,dy]
    rw [ü]
    apply Ρ rfl
    intro i _
    rw [<-Ã]
    simp [ϣ]
   _<=∑i∈C,w i*(δ*B.card):=by
    apply Ο
    intro i hi
    rcases (hw i hi).eq_or_lt with hzero| xB
    ·simp[<-hzero]
    ·exact Β (xL i hi xB) (hw i hi)
   _=δ*B.card:=by rw[<-ě,hw1,Ϫ]
 have AU:(B.card:ζ)⁻¹*(∑e∈B,z e)<=δ:=by
  rw[ϣ,<-Č]
  exact (ϩ hBp).mpr hsum
 have hm:=pa B z (λe _=>hz e) (by norm_num:(0:ζ)<1/2) AU
 have xC:B.filter (λe=>2*t<bn X⁻¹ (b e))⊆B.filter (λe=>1/2<z e):=by
  intro e he
  obtain ⟨heB,heR⟩:=π.mp he
  refine π.mpr ⟨heB,?_⟩
  by_contra h
  have hh:=pE C w Y hw hw1 hY hX heq ht (b e) (É h)
  linarith
 have hc:((B.filter (λe=>2*t<bn X⁻¹ (b e))).card:ζ)<=(B.filter (λe=>1/2<z e)).card:=by
  exact_mod_cast ϛ xC
 nlinarith
end ἀ
end ἁ
namespace ἁ
open Matrix Finset Filter
open scoped MatrixOrder Matrix.Norms.Elementwise Topology
namespace ἀ.ἅ
variable {n m:ℕ} (G:ἅ n m)
def bb (q:ℕ) (X:ς (κ n) (κ n) ζ) (s:ζ):ν (κ m):=
 G.Ἆ ξ (G.aW (G.aB (G.an X) s) q)
lemma vL (R:κ m ->ζ) (t:ζ) (B:ν (κ m)):
  (ξ.filter (λe=>t<R e))∩B=B.filter (λe=>t<R e):=by
 ext e
 simp only[ϒ,π,Α,ϱ,and_comm]
lemma cT (hn:0<n) (e:κ m):
  ϵ (λX:G.aA=>G.an X.val e):=
 continuousOn_iff_continuous_domRestrict.mp (G.kM hn e)
lemma gG (hn:0<n) (X:G.aA) (s:ζ)
  (ym:∀e,G.an X.val e≠s):
  ∃ε:ζ,0<ε∧∀Y:G.aA,î Y X<ε ->
   G.aB (G.an Y.val) s=G.aB (G.an X.val) s:=by
 have EB:∀ᶠY:G.aA in 𝓝 X,∀e,
   (G.an Y.val e<=s↔G.an X.val e<=s):=by
  apply Vr.mpr
  intro e
  by_cases hle:G.an X.val e<=s
  ·have hlt:=ė hle (ym e)
   filter_upwards [(G.cT hn e).continuousAt.eventually_lt_const hlt]with Y hY
   exact iff_of_true hY.le hle
  ·have hlt:=ó hle
   filter_upwards [(G.cT hn e).continuousAt.eventually_const_lt hlt]with Y hY
   exact iff_of_false (ı.mpr hY) hle
 obtain ⟨ε,hε,AT⟩:=Metric.mem_nhds_iff.mp EB
 refine ⟨ε,hε,λY hY=>?_⟩
 ext e
 simp only[aB,π,Α,ϱ]
 exact AT hY e
lemma tC (hn:2<=n) (hc:G.aC 1) (q:ℕ) {t δ:ζ} (ht:0<t)
  (zn:∀X∈G.aA,∃Y∈G.aA,∀s:ζ,
   (((ξ.filter (λe=>t<G.an Y e))∩G.bb q X s).card:ζ)<=
    δ*(G.bb q X s).card):
  ∃X∈G.aA,∀s:ζ,(∀e,G.an X e≠s) ->
   (((G.bb q X s).filter (λe=>2*t<G.an X e)).card:ζ)<=
    2*δ*(G.bb q X s).card:=by
 classical
 have hnp:0<n:=by omega
 have hK:=G.tU hn
 have hne:=G.sV hnp hc
 have hcv:=G.vg
 have hr (X:G.aA):∃Y:G.aA,∀s:ζ,
   (((ξ.filter (λe=>t<G.an Y.val e))∩G.bb q X.val s).card:ζ)<=
    δ*(G.bb q X.val s).card:=by
  obtain ⟨Y,hY,h⟩:=zn X.val X.property
  exact ⟨⟨Y,hY⟩,h⟩
 choose R hR using hr
 have BK (p:ℕ):(0:ζ)<1/((p:ζ)+1):=by positivity
 choose Xp C w hw hw1 heq yJ using λp=>ni hK hne hcv R (BK p)
 let:TF G.aA:=NX.mp hK
 let:TJ (ς (κ n) (κ n) ζ):=
  inferInstanceAs (TJ (κ n ->κ n ->ζ))
 obtain ⟨X,_,φ,hφ,yF⟩:=Su.tendsto_subseq (x:=Xp) (λ_=>RX _)
 have BH:ϗ (λp=>1/((φ p:ζ)+1)+î (Xp (φ p)) X) ϊ (𝓝 0):=by
  simpa only[ŕ,ϧ] using (Px.comp hφ.tendsto_atTop).add
   (OO.mp yF)
 refine ⟨X.val,X.property,λs ym=>?_⟩
 let B:=G.bb q X.val s
 obtain ⟨ε,hε,CY⟩:=G.gG hnp X s ym
 have Dd:∀ᶠp in ϊ,∀c∈C (φ p),0<w (φ p) c ->
   G.bb q c.val s=B:=by
  filter_upwards [BH.eventually_lt_const hε]with p hp
  intro c hc hwc
  have hd:î c X<ε:=by
   have hh:=yJ (φ p) c hc hwc
   have FO:=Xf c (Xp (φ p)) X
   linarith
  unfold bb
  rw [CY c hd]
  rfl
 have Ap:∀ᶠp in ϊ,
   ((B.filter (λe=>2*t<G.an (Xp (φ p)).val e)).card:ζ)<=2*δ*B.card:=by
  filter_upwards [Dd]with p hp
  apply qv B G.ag (C (φ p)) (w (φ p)) (λc=>(R c).val)
   (hw (φ p)) (hw1 (φ p)) (λc _=>G.lf hnp (R c).property)
   (G.lf hnp (Xp (φ p)).property) (heq (φ p)) ht
  intro c hc hwc
  have hh:=hR c s
  rw [hp c hc hwc,vL]at hh
  exact hh
 let Bad:=B.filter (λe=>2*t<G.an X.val e)
 have Ce:∀ᶠp in ϊ,∀e∈Bad,2*t<G.an (Xp (φ p)).val e:=by
  apply (Filter.eventually_all_finset Bad).mpr
  intro e he
  have hgt:=(π.mp he).2
  exact ((G.cT hnp e).tendsto X|>.comp yF).eventually_const_lt hgt
 obtain ⟨p,hp,Gm⟩:=(Ap.and Ce).exists
 have xC:Bad⊆B.filter (λe=>2*t<G.an (Xp (φ p)).val e):=by
  intro e he
  exact π.mpr ⟨(π.mp he).1,Gm e he⟩
 exact (show (Bad.card:ζ)<=(B.filter (λe=>2*t<G.an (Xp (φ p)).val e)).card by
  exact_mod_cast ϛ xC).trans hp
end ἀ.ἅ
end ἁ
namespace ἁ
open Finset Matrix
open scoped MatrixOrder
namespace ἀ.ἅ
variable {n m:ℕ} (G:ἅ n m)
lemma iP {r:ℕ} (hp:G.ar ξ r):G.aC r:=by
 have hh:=G.dL ((G.eX ξ r).mpr hp)
 intro S hS hS'
 have hs:S⊂(ξ:ν (κ n)):=Ü.mpr ⟨ô _,hS'⟩
 have hc:=hh S hS hs
 have hi:G.ah ξ=ξ:=by ext e;simp[ay]
 rw [hi]at hc
 exact_mod_cast hc
lemma ki (hn:0<n) {F:ν (κ m)} {q:ℕ}
  (hc:(G.av F q).card<=1):G.ar F q:=by
 classical
 have hne:(G.av F q).Nonempty:=
  ⟨G.partOf F q ⟨0,hn⟩,π.mpr ⟨Α _,(G.aU F q ⟨0,hn⟩).2⟩⟩
 have hc1:(G.av F q).card=1:=by have:=ϥ.mpr hne;omega
 obtain ⟨A,hA⟩:=TD.mp hc1
 have hh:=(G.cy F q).2.2
 rw [hA]at hh
 have hAu:A=ξ:=by simpa using hh
 apply (G.eX F q).mp
 rw [hA]at hne
 have hp:=((G.cy F q).1 A (hA▸ŝ A)).2
 simpa only[hAu] using hp
lemma oJ (hn:0<n) {r q:ℕ} (hqp:0<q)
  (hp:G.ar ξ r) {X:ς (κ n) (κ n) ζ} {t δ s:ζ}
  (hst:2*t<s) (yw:(q:ζ)<(1-2*δ)*r)
  (xL:(((G.bb q X s).filter (λe=>2*t<G.an X e)).card:ζ)<=
   2*δ*(G.bb q X s).card):
  G.ar (G.aB (G.an X) s) q:=by
 classical
 let F:=G.aB (G.an X) s
 let p:=G.aW F q
 let B:=G.Ἆ ξ p
 by_contra hnot
 have hd:1<(G.av F q).card:=by
  by_contra hh
  exact hnot (G.ki hn (F:=F) (q:=q) (by omega))
 have zm:=G.kh hqp hd
 have za:=G.gL hn hp p
 rw [G.fL]at za
 let Bad:=B.filter (λe=>2*t<G.an X e)
 let DH:=B.filter (λe=>¬(2*t<G.an X e))
 have xC:DH⊆G.Ἆ F p:=by
  intro e he
  obtain ⟨heB,heR⟩:=π.mp he
  refine π.mpr ⟨?_,(π.mp heB).2⟩
  exact π.mpr ⟨Α _,(É heR).trans hst.le⟩
 have hsum:Bad.card+DH.card=B.card:=Os _
 have BZ:0<1-2*δ:=by
  have hr:(0:ζ)<=r:=Ψ _
  have hq:(0:ζ)<=q:=Ψ _
  nlinarith
 have hMR:(r:ζ)*((G.av F q).card-1:ℕ)<=(B.card:ζ):=by
  exact_mod_cast za
 have xB:(0:ζ)<((G.av F q).card-1:ℕ):=by
  exact_mod_cast (show 0<(G.av F q).card-1 by omega)
 have hm:=Β hMR BZ.le
 have yq:=NG yw xB
 have Jt:(DH.card:ζ)<=(G.Ἆ F p).card:=by exact_mod_cast ϛ xC
 have hu:((G.Ἆ F p).card:ζ)<(q:ζ)*((G.av F q).card-1:ℕ):=by exact_mod_cast zm
 have hs:(Bad.card:ζ)+(DH.card:ζ)=B.card:=by exact_mod_cast hsum
 change (Bad.card:ζ)<=2*δ*B.card at xL
 nlinarith
lemma fi {qH:ℕ} (hqH:2<=qH)
  (Gf:∀q:ℕ,qH<=q ->∀(n m:ℕ) (G:ἅ n m),0<n ->
   G.ar ξ q ->∀(R:κ m ->ζ) (t:ζ),0<t ->
   ∃Y∈G.aA,∀s:ζ,
   (((ξ.filter (λe=>t<G.an Y e))∩
    G.Ἆ ξ (G.aW (G.aB R s) q)).card:ζ)<=
   16*((q:ζ)^(-31/40:ζ)/t+1/q)*(G.Ἆ ξ (G.aW (G.aB R s) q)).card)
  (hn:2<=n) {r q:ℕ} (hqr:q<=r) (hq:qH<=q)
  (hp:G.ar ξ r) {t:ζ} (ht:0<t)
  (yw:(q:ζ)<(1-2*(16*((q:ζ)^(-31/40:ζ)/t+1/q)))*r):
  ∃X∈G.aA,G.ar (G.aB (G.an X) (4*t)) q:=by
 classical
 have hqp:0<q:=by omega
 have hc:G.aC 1:=λS hS hS'=>(by omega:1<=r).trans
  (G.iP hp S hS hS')
 obtain ⟨X,hX,AS⟩:=G.tC hn hc q ht (λX _=>
  Gf q hq n m G (by omega) (G.fl hqr hp) (G.an X) t ht)
 obtain ⟨s,hs,ym⟩:=(Set.Ioo_infinite (show 3*t<4*t by linarith)).exists_notMem_finite
  (Wg (G.an X))
 have ha:∀e,G.an X e≠s:=λe he=>ym ⟨e,he⟩
 have hpF:=G.oJ (by omega) hqp hp (by linarith[hs.1]:2*t<s) yw (AS s ha)
 refine ⟨X,hX,G.kA ?_ hpF⟩
 intro e he
 exact π.mpr ⟨Α _,(π.mp he).2.trans hs.2.le⟩
end ἀ.ἅ
end ἁ
namespace ἁ
open Filter
open scoped Topology
namespace ἀ
def bI (r:ℕ):ℕ:=⌊(1-(r:ζ)^(-1/16:ζ))*r⌋₊
def aL (r:ℕ):ζ:=(r:ζ)^(-1/16:ζ)
def aH (r:ℕ):ζ:=(r:ζ)^(-1/2:ζ)
lemma ij {r:ℕ} (hr:(4:ζ)<=r) (hu:aL r<=1/4):
  (r:ζ)/2<=bI r∧bI r<=r∧
  (bI r:ζ)<=(1-aL r)*r∧(1-aL r)*r-1<=bI r:=by
 have hr0:(0:ζ)<=r:=Ψ _
 have hu0:0<=aL r:=ð hr0 _
 have ha:0<=(1-aL r)*r:=ϐ (by linarith) hr0
 have hl:=Un ((1-aL r)*r)
 have hh:=RU ha
 change (bI r:ζ)<=(1-aL r)*r at hh
 change (1-aL r)*r-1<(bI r:ζ)at hl
 have hmul:=Υ hu hr0
 have Jj:=ϐ hu0 hr0
 refine ⟨by nlinarith,?_,hh,hl.le⟩
 have hqr:(bI r:ζ)<=r:=by nlinarith
 exact_mod_cast hqr
lemma lP {x y:ζ} (hx:0<x) (hxy:x/2<=y):
  y^(-31/40:ζ)<=2*x^(-31/40:ζ):=by
 have hh:=Real.rpow_le_rpow_of_nonpos (by positivity:0<x/2) hxy (by norm_num:(-31/40:ζ)<=0)
 have hp:(2:ζ)^(31/40:ζ)<=2:=Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
 have heq:(x/2)^(-31/40:ζ)=x^(-31/40:ζ)*(2:ζ)^(31/40:ζ):=by
  rw[Real.div_rpow hx.le (by norm_num),Č,<-Va (by norm_num:(0:ζ)<=2)]
  norm_num
 rw[heq]at hh
 exact hh.trans (by nlinarith[ð hx.le (-31/40:ζ)])
lemma lT {r q:ℕ} (hr:0<r) (hqr:(r:ζ)/2<=q)
  (xF:64*((r:ζ)^(-17/80:ζ)+(r:ζ)^(-15/16:ζ))<1):
  2*(16*((q:ζ)^(-31/40:ζ)/aH r+1/q))<aL r:=by
 have hrR:(0:ζ)<r:=Þ.mpr hr
 have hqR:(0:ζ)<q:=Õ (by positivity) hqr
 have ht:0<aH r:=ϳ hrR _
 have hu:0<aL r:=ϳ hrR _
 have hpow:=lP hrR hqr
 have hdiv:=Œ hpow ht.le
 have hinv:1/(q:ζ)<=2/(r:ζ):=by
  apply (SU hqR hrR).mpr
  nlinarith
 have hid:64*((r:ζ)^(-17/80:ζ)+(r:ζ)^(-15/16:ζ))*aL r=
   32*(2*(r:ζ)^(-31/40:ζ)/aH r+2/(r:ζ)):=by
  unfold aL aH
  rw [Ŏ,ű]
  have h1:(r:ζ)^(-17/80:ζ)*(r:ζ)^(-1/16:ζ)=
    (r:ζ)^(-31/40:ζ)/(r:ζ)^(-1/2:ζ):=by
   rw[<-æ hrR,<-Xe hrR]
   norm_num
  have h2:(r:ζ)^(-15/16:ζ)*(r:ζ)^(-1/16:ζ)=1/(r:ζ):=by
   rw[<-æ hrR]
   norm_num [QJ]
  calc
   _=64*((r:ζ)^(-17/80:ζ)*(r:ζ)^(-1/16:ζ))+
     64*((r:ζ)^(-15/16:ζ)*(r:ζ)^(-1/16:ζ)):=by ring
   _=_:=by rw[h1,h2];ring
 have hh:=NG xF hu
 rw [Ϫ,hid]at hh
 nlinarith
lemma iJ (qH:ℕ):∃R:ℕ,4<=R∧∀r:ℕ,R<=r ->
  qH<=bI r∧bI r<=r∧
  (bI r:ζ)<(1-2*(16*((bI r:ζ)^(-31/40:ζ)/aH r+1/bI r)))*r:=by
 have hu:ϗ (λr:ℕ=>aL r) ϊ (𝓝 0):=by
  simpa[aL,Of,VR] using (Ļ (by norm_num:(0:ζ)<1/16)).comp Ŵ
 have xF:ϗ (λr:ℕ=>64*((r:ζ)^(-17/80:ζ)+(r:ζ)^(-15/16:ζ))) ϊ (𝓝 0):=by
  simpa[Of,VR] using (((Ļ (by norm_num:(0:ζ)<17/80)).add
   (Ļ (by norm_num:(0:ζ)<15/16))).const_mul 64).comp Ŵ
 have ER:∀ᶠr:ℕ in ϊ,4<=r∧2*qH<=r∧aL r<=1/4∧
   64*((r:ζ)^(-17/80:ζ)+(r:ζ)^(-15/16:ζ))<1:=by
  filter_upwards [Ħ 4,Ħ (2*qH),
   hu.eventually_lt_const (by norm_num:(0:ζ)<1/4),
   xF.eventually_lt_const (by norm_num:(0:ζ)<1)]with r hr hq hu hs
  exact ⟨hr,hq,hu.le,hs⟩
 obtain ⟨R,hR⟩:=eventually_atTop.mp ER
 refine ⟨ϑ R 4,û _ _,λr hr=>?_⟩
 obtain ⟨hr4,hqr,hu,hs⟩:=hR r ((ϰ _ _).trans hr)
 have hrR:(4:ζ)<=r:=by exact_mod_cast hr4
 obtain ⟨Gg,Ij,Ik,_⟩:=ij hrR hu
 have zf:=lT (by omega:0<r) Gg hs
 have hqH:(qH:ζ)<=bI r:=by
  have hh:(2:ζ)*qH<=r:=by exact_mod_cast hqr
  linarith
 refine ⟨by exact_mod_cast hqH,Ij,?_⟩
 have hh:=NG zf (show (0:ζ)<r by exact_mod_cast (by omega:0<r))
 nlinarith
end ἀ
end ἁ
namespace ἁ
open Finset Matrix
open scoped MatrixOrder
namespace ἀ.ἅ
lemma extraction:∃R:ℕ,4<=R∧∀r:ℕ,R<=r ->
  ∀(n m:ℕ) (G:ἅ n m),2<=n ->G.ar ξ r ->
  ∃X∈G.aA,
   G.ar (G.aB (G.an X) (4*aH r)) (bI r):=by
 obtain ⟨qH,hqH,zn⟩:=gT
 obtain ⟨R,hR,yw⟩:=iJ qH
 refine ⟨R,hR,λr hr n m G hn hp=>?_⟩
 obtain ⟨hq,hqr,yq⟩:=yw r hr
 have ht:0<aH r:=ϳ
  (by exact_mod_cast (show 0<r by omega)) _
 exact G.fi hqH zn hn hqr hq hp ht yq
end ἀ.ἅ
end ἁ
namespace ἁ
universe uD uR uS
open Matrix Polynomial Finset
namespace ἀ.ἕ
variable {D:Type uD} {R:Type uR} {S:Type uS} [σ D] [ο D] [ϫ R] [ϫ S]
def dk (M:ς D D R):ς D D R→ₗ[R] R:=
 PY.toMultilinearMap.linearDeriv M
lemma sZ (M A:ς D D R):
  dk M A=∑i,(Wa M i (A i)).det:=by
 exact MultilinearMap.linearDeriv_apply _ M A
lemma vi (f:R→+*S) (M A:ς D D R):
  dk (M.map f) (A.map f)=f (dk M A):=by
 simp only[sZ,À]
 apply Ρ rfl
 intro i _
 rw [f.map_det]
 congr 1
 ext a b
 by_cases h:a=i<;>simp[Wa,Ï,Χ,h]
lemma jW (s:ν D) (c:D ->R) (A M:ς D D R):
  Ϩ (s.piecewise (λi j=>c i*A i j) M)=
   (∏i∈s,c i)*Ϩ (s.piecewise A M):=by
 have he:s.piecewise (λi j=>c i*A i j) M=
   â (λi j=>(if i∈s then c i else 1)*(s.piecewise A M) i j):=by
  ext i j
  by_cases hi:i∈s<;>simp[VX,hi]
 rw[he]
 have hh:=Matrix.det_mul_column (λi=>if i∈s then c i else 1)
  (â (s.piecewise A M))
 convert hh using 1<;>try rfl
 exact Ν (λz=>z*Ϩ (s.piecewise A M)) (Finset.prod_ite_mem_eq s c).symm
lemma sY (M:ς D D R) (u v:D ->R):
  (M+ψ u v).det=M.det+dk M (ψ u v):=by
 have he:=PY.toMultilinearMap.map_add_eq_map_add_linearDeriv_add
  M (ψ u v)
 change (M+ψ u v).det=M.det+dk M (ψ u v)+
  ∑s:ν D with 2<=s.card,Ϩ (s.piecewise (ψ u v) M)at he
 rw[he]
 suffices hh:∑s:ν D with 2<=s.card,Ϩ (s.piecewise (ψ u v) M)=0 by
  rw[hh,ϧ]
 apply Ţ
 intro s hs
 have hc:1<s.card:=by have hh:=(π.mp hs).2;omega
 obtain ⟨i,hi,j,hj,hij⟩:=Finset.one_lt_card.mp hc
 change Ϩ (s.piecewise (λi j=>u i*v j) M)=0
 rw [jW s u (λ_=>v) M]
 have hz:Ϩ (s.piecewise (λ_:D=>v) M)=0:=by
  apply Matrix.det_zero_of_row_eq hij
  simp [VX,hi,hj]
 rw[hz,Í]
lemma iL (M A:ς D D R):
  ((M.map ω+(Ξ:R[X])•A.map ω).det).coeff 1=dk M A:=by
 have he:=PY.toMultilinearMap.map_add_eq_map_add_linearDeriv_add
  (M.map ω) ((Ξ:R[X])•A.map ω)
 change (M.map ω+(Ξ:R[X])•A.map ω).det=
  (M.map ω).det+dk (M.map ω) ((Ξ:R[X])•A.map ω)+
  ∑s:ν D with 2<=s.card,
   Ϩ (s.piecewise ((Ξ:R[X])•A.map ω) (M.map ω))at he
 rw[he,UD,UD]
 have hc:(M.map ω).det=ω M.det:=(ω.map_det M).symm
 rw [hc,ĝ,vi,ϔ,coeff_X_mul,coeff_C_zero,coeff_C]
 simp only[SV,ite_false,é]
 suffices hz:(∑s:ν D with 2<=s.card,
   Ϩ (s.piecewise ((Ξ:R[X])•A.map ω) (M.map ω))).coeff 1=0 by
  rw[hz,ϧ]
 rw[finsetSum_coeff]
 apply Ţ
 intro s hs
 have hc:2<=s.card:=(π.mp hs).2
 have hp:Ϩ (s.piecewise ((Ξ:R[X])•A.map ω) (M.map ω))=
   (Ξ:R[X])^s.card*Ϩ (s.piecewise (A.map ω) (M.map ω)):=by
  rw[show (Ξ:R[X])•A.map ω=λi j=>Ξ*(A.map ω) i j from rfl,
   jW]
  simp
 rw[hp,coeff_X_pow_mul']
 simp [show¬s.card<=1 by omega]
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uI2 uA uD uI3 uD2
namespace ἀ.ἕ
open Finset Polynomial
open scoped Classical ComplexOrder
def Stable {I:Type uI} (p:χ I ℂ):Prop:=
 ∀z:I ->ℂ,(∀i,0<(z i).im) ->Τ z p≠0
variable {I:Type uI2} [ο I]
def slice (p:χ I ℂ) (z:I ->ℂ) (i:I):Ě ℂ:=
 PC ω (λj=>if j=i then Ξ else ω (z j)) p
lemma gm (p:χ I ℂ) (z:I ->ℂ) (i:I) (w:ℂ):
  (slice p z i).eval w=Τ (Χ z i w) p:=by
 induction p using Î with
 | C a=>simp[slice]
 | add p q hp hq=>simpa[slice,ĵ] using Ň (·+·) hp hq
 | mul_X p j hp=>
  simp only[slice]at hp
  by_cases hji:j=i
  ·subst j
   simp [slice,ĉ,hp]
  ·simp[slice,ĉ,hji,hp]
lemma ru (p:χ I ℂ) (z:I ->ℂ) (i:I):
  (slice p z i).derivative=slice (ό i p) z i:=by
 induction p using Î with
 | C a=>simp[slice]
 | add p q hp hq=>
  simp only[slice]at hp hq
  simp [slice,ĵ,hp,hq]
 | mul_X p j hp=>
  simp only[slice]at hp
  rw [Ŗ]
  by_cases hji:j=i
  ·subst j
   simp [slice,ĉ,ĵ,Ŷ,hp]
  ·simp[slice,ĉ,Ŷ,
    NZ,hji,hp]
lemma eW (p:χ I ℂ) (z:I ->ℂ) (i:I):
  (slice p z i).eval (z i)=Τ z p:=by
 simpa using gm p z i (z i)
lemma eh (p:χ I ℂ) (z:I ->ℂ) (i:I):
  (slice p z i).derivative.eval (z i)=Τ z (ό i p):=by
 rw[ru,eW]
lemma jD {z a:ℂ} (hz:0<z.im) (ha:a.im<=0):
  (1/(z-a)).im<0:=by
 have hd:0<(z-a).im:=by simp only[WO];linarith
 have hd0:z-a≠0:=λh=>by simpa[h] using hd.ne'
 simp only[WK,Complex.inv_im]
 exact div_neg_of_neg_of_pos (neg_neg_of_pos hd) (Complex.normSq_pos.mpr hd0)
lemma eF {p:Ě ℂ} {z:ℂ}
  (hz:0<z.im) (hp:∀w:ℂ,0<w.im ->p.eval w≠0):
  p.derivative.eval z/p.eval z=0∨(p.derivative.eval z/p.eval z).im<0:=by
 have hp0:p≠0:=λh=>by simpa[h] using hp z hz
 have hr:∀a∈p.roots,a.im<=0:=by
  intro a ha
  by_contra h
  exact hp a (ó h) ((Ċ hp0).mp ha)
 rw[(OR p).eval_derivative_div_eval_of_ne_zero (hp z hz)]
 by_cases yd:p.roots=0
 ·left
  simp [yd]
 ·right
  have hsum:∀s:WR ℂ,(∀a∈s,a.im<=0) ->s≠0 ->
    ((s.map (λa=>1/(z-a))).sum).im<0:=by
   intro s
   induction s using Rb with
   | empty=>simp
   | @cons a s ih=>
    intro hs _
    have ha:=jD hz (hs a (by simp))
    have hsn:∀b∈s,b.im<=0:=λb hb=>hs b (by simp[hb])
    by_cases he:s=0
    ·simp only[he,QF,VC,VD,Multiset.sum_zero,ϧ]
     exact ha
    ·have hh:=ih hsn he
     simp only[QF,VD,Sh]
     linarith
  exact hsum _ hr yd
lemma Stable.lx {p:χ I ℂ} (hp:Stable p) (i:I):
  Stable (p-ό i p):=by
 intro z hz
 have Ep:∀w:ℂ,0<w.im ->(slice p z i).eval w≠0:=by
  intro w hw
  rw [gm]
  apply hp
  intro j
  by_cases hji:j=i
  ·subst j
   simpa using hw
  ·simpa[Ϧ hji] using hz j
 have hh:=eF (hz i) Ep
 rw [eh,eW]at hh
 intro heq
 have ET:Τ z (ό i p)=Τ z p:=by
  exact (Ww.mp (by simpa only[MvPolynomial.eval_sub] using heq)).symm
 rw[ET,Uv (hp z hz)]at hh
 rcases hh with hh| hh
 ·exact SV hh
 ·simp at hh
lemma qL {z a r:ℂ} (hz:0<z.im) (hr:r.im<=0):
  ‖a-r‖<=(1+‖a-z‖/z.im)*‖z-r‖:=by
 have hzr:z.im<=‖z-r‖:=by
  have hh:=Complex.abs_im_le_norm (z-r)
  have hh':=Wt (z-r).im
  simp only[WO]at hh hh'
  linarith
 have BD:‖a-r‖<=‖a-z‖+‖z-r‖:=by
  simpa only[Vp] using norm_add_le (a-z) (z-r)
 have hh:=Β hzr (ϻ (Â (a-z)) hz.le)
 have he:(‖a-z‖/z.im)*z.im=‖a-z‖:=Ĥ _ hz.ne'
 nlinarith only[hh,he,BD]
lemma ly {p:Ě ℂ} {z:ℂ} (hz:0<z.im)
  (hp:∀w:ℂ,0<w.im ->p.eval w≠0) (a:ℂ) {D:ℕ}
  (hD:p.natDegree<=D):
  ‖p.eval a‖<=‖p.eval z‖*(1+‖a-z‖/z.im)^D:=by
 have hp0:p≠0:=λh=>by simpa[h] using hp z hz
 have hr:∀r∈p.roots,r.im<=0:=by
  intro r hr
  by_contra hh
  exact hp r (ó hh) ((Ċ hp0).mp hr)
 let C:=1+‖a-z‖/z.im
 have hC:1<=C:=OY (ϻ (Â _) hz.le)
 have hg:∀s:WR ℂ,(∀r∈s,r.im<=0) ->
   ‖(s.map (λr=>a-r)).prod‖<=C^s.card*‖(s.map (λr=>z-r)).prod‖:=by
  intro s
  induction s using Rb with
  | empty=>simp
  | @cons r s ih=>
   intro hrs
   have h1:=qL (a:=a) hz (hrs r (by simp))
   have h2:=ih (λu hu=>hrs u (by simp[hu]))
   have hm:=Sw h1 h2 (Â _) (ϐ (Wx.trans hC) (Â _))
   simpa only[QF,Vk,Vj,norm_mul,UB,
    ϡ,Rt,ϣ] using hm
 have xp:=hg p.roots hr
 have Cw:C^p.roots.card<=C^D:=by
  rw[<-(OR p).natDegree_eq_card_roots]
  exact pow_le_pow_right₀ hC hD
 rw[(OR p).eval_eq_prod_roots a,(OR p).eval_eq_prod_roots z]
 simp only[norm_mul]
 have h1:=Β xp (Â p.leadingCoeff)
 have h2:=Β Cw
  (ϐ (Â p.leadingCoeff) (Â ((p.roots.map (λr=>z-r)).prod)))
 nlinarith only[h1,h2]
lemma jb {A:Type uA} {L:XE A} [L.NeBot]
  (f:A ->Ě ℂ) (p:Ě ℂ) {D:ℕ}
  (hD:∀ᶠa in L,(f a).natDegree<=D)
  (hf:∀ᶠa in L,∀z:ℂ,0<z.im ->(f a).eval z≠0)
  (yF:∀z:ℂ,ϗ (λa=>(f a).eval z) L (nhds (p.eval z)))
  (hp:p≠0):∀z:ℂ,0<z.im ->p.eval z≠0:=by
 intro z hz hzero
 have Da:∀w:ℂ,0<w.im ->p.eval w=0:=by
  intro w hw
  have hb:‖p.eval w‖<=‖p.eval z‖*(1+‖w-z‖/z.im)^D:=
   Qc (yF w).norm ((yF z).norm.mul_const _) (by
    filter_upwards [hD,hf]with a hDa hfa
    exact ly hz hfa w hDa)
  rw[hzero,Xl,þ]at hb
  exact norm_eq_zero.mp (Ϻ hb (Â _))
 have hinj:Ĺ (λk:ℕ=>(k:ℂ)+ê):=by
  intro k l h
  have hh:=Ν Complex.re h
  simpa only[Complex.add_re,Complex.natCast_re,Vt,ϧ,Nat.cast_inj] using hh
 have Iw:=Set.infinite_range_of_injective hinj
 have Bf:Tv (λk:ℕ=>(k:ℂ)+ê)⊆{w| p.IsRoot w}:=by
  rintro w ⟨k,rfl⟩
  exact Da _ (by simp)
 exact hp (p.eq_zero_of_infinite_isRoot (Iw.mono Bf))
lemma ph (p:χ I ℂ):
  ∃D:ℕ,∀z i,(slice p z i).natDegree<=D:=by
 induction p using Î with
 | C a=>exact ⟨0,λz i=>by simp[slice]⟩
 | add p q hp hq=>
  obtain ⟨P,hP⟩:=hp
  obtain ⟨Q,hQ⟩:=hq
  refine ⟨ϑ P Q,λz i=>?_⟩
  have he:slice (p+q) z i=slice p z i+slice q z i:=by simp[slice,ĵ]
  rw [he]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (hP z i) (hQ z i))
 | mul_X p j hp=>
  obtain ⟨P,hP⟩:=hp
  refine ⟨P+1,λz i=>?_⟩
  have he:slice (p*Ω j) z i=slice p z i*(if j=i then Ξ else ω (z j)):=by
   simp[slice,ĉ]
  rw[he]
  calc
   _<=(slice p z i).natDegree+(if j=i then Ξ else ω (z j)).natDegree:=Polynomial.natDegree_mul_le
   _<=P+1:=by have hh:=hP z i;split_ifs<;>simp only[Polynomial.natDegree_X,Polynomial.natDegree_C]<;>omega
lemma Stable.nd {p:χ I ℂ} (hp:Stable p)
  (z:I ->ℂ) (hz:∀j,0<=(z j).im) (i:I)
  (h0:slice p z i≠0):
  ∀w:ℂ,0<w.im ->(slice p z i).eval w≠0:=by
 obtain ⟨D,hD⟩:=ph p
 let f:ζ ->Ě ℂ:=λt=>slice p (λj=>z j+(t:ℂ)*ê) i
 apply jb (L:=nhdsWithin (0:ζ) (Xu 0)) f (slice p z i)
  (D:=D) (PR (λt=>hD _ _)) _ _ h0
 ·filter_upwards [ś]with t ht
  intro w hw
  rw [gm]
  apply hp
  intro j
  by_cases hji:j=i
  ·subst j
   simpa using hw
  ·simp only[Ϧ hji,Sh,Qy,
    Oe,Xm,Ϥ,Pt,
    Vt,Í,ϧ]
   exact Tf (hz j) ht
 ·intro w
  have hc:ϵ (λt:ζ=>
    Τ (Χ (λj=>z j+(t:ℂ)*ê) i w) p):=by
   apply (Pg p).comp
   apply Vb
   intro j
   by_cases hji:j=i
   ·subst j
    simpa using (Ó:ϵ (λ_:ζ=>w))
   ·simp only[Ϧ hji]
    fun_prop
  have hh:=(hc.tendsto 0).mono_left (Ş (s:=Xu 0))
  simpa only[f,gm,PQ,þ,ϧ] using hh
lemma eg (p:Ě ζ)
  (hp:∀w:ℂ,0<w.im ->(p.map (ϴ ζ ℂ)).eval w≠0):p.Splits:=by
 apply Polynomial.Splits.of_splits_map (ϴ ζ ℂ) (OR _)
 intro a ha
 have xp:=Polynomial.isRoot_of_mem_roots ha
 have Ff:Polynomial.aeval a p=0:=by
  simpa only[Polynomial.IsRoot,SH,RW] using xp
 have hle:a.im<=0:=by
  by_contra hh
  exact hp a (ó hh) xp
 have hge:0<=a.im:=by
  by_contra hh
  have CD:(p.map (ϴ ζ ℂ)).eval (starRingEnd ℂ a)=0:=by
   simp only[SH,<-RW,Polynomial.aeval_conj,Ff,ŭ]
  exact hp _ (by simpa only[Complex.conj_im] using XH.mpr (ó hh)) CD
 refine ⟨a.re,?_⟩
 apply Complex.ext
 ·rfl
 ·change 0=a.im
  exact (Ϻ hle hge).symm
section Determinant
open Matrix
variable {D:Type uD} [σ D] [ο D] [σ I]
omit [ο I]in
lemma na (A:I ->ς D D ℂ)
  (hA:∀i,(A i).PosSemidef) (Fj:(∑i,A i).PosDef) (z:I ->ℂ)
  (hz:∀i,0<(z i).im):(∑i,z i•A i).det≠0:=by
 let M:=∑i,z i•A i
 have Bh:∀x:D ->ℂ,M*ᵥx=0 ->x=0:=by
  intro x hx
  by_contra hx0
  let a:I ->ℂ:=λi=>ĳ x⬝ᵥ (A i)*ᵥx
  have ha:∀i,0<=a i:=λi=>(hA i).dotProduct_mulVec_nonneg x
  have haR:∀i,0<=(a i).re:=λi=>(Ve.mp (ha i)).1
  have haI:∀i,(a i).im=0:=λi=>(Ve.mp (ha i)).2.symm
  have hs:0<∑i,(a i).re:=by
   have hh:=(Complex.pos_iff.mp (Fj.dotProduct_mulVec_pos hx0)).1
   simpa only[Sz,QN,Complex.re_sum] using hh
  obtain ⟨j,hj,AM⟩:=(Ra (λi _=>haR i)).mp hs
  have xB:0<∑i,(z i).im*(a i).re:=
   (Ra (λi _=>ϐ (hz i).le (haR i))).mpr
    ⟨j,Α _,å (hz j) AM⟩
  have hzero:∑i,z i*a i=0:=by
   have hh:=Ν (λy=>ĳ x⬝ᵥ y) hx
   simpa only[M,Sz,ň,QN,Ĕ,
    ϔ,dotProduct_zero] using hh
  have him:(∑i,(z i).im*(a i).re)=0:=by
   have hh:=Ν Complex.im hzero
   simpa only[Complex.im_sum,Qy,haI,Í,é,Complex.zero_im] using hh
  linarith only[xB,him]
 have hinj:Ĺ M.mulVec:=by
  intro x y hxy
  apply Ww.mp
  apply Bh
  rw [mulVec_sub,hxy,Ů]
 exact Vo.mp ((ø M).mp (OL.mp hinj))
def jV (A:I ->ς D D ℂ):χ I ℂ:=
 Ϩ (λa b=>∑i,Ω i*Ζ (A i a b))
omit [ο I]in
lemma lZ (A:I ->ς D D ℂ) (z:I ->ℂ):
  Τ z (jV A)=(∑i,z i•A i).det:=by
 let M:ς D D (χ I ℂ):=λa b=>∑i,Ω i*Ζ (A i a b)
 change (Τ z) M.det=_
 rw [(Τ z).map_det M]
 congr 1
 ext a b
 change (Τ z) (∑i,Ω i*Ζ (A i a b))=_
 simp [Æ,Û]
omit [ο I]in
lemma eU (A:I ->ς D D ℂ)
  (hA:∀i,(A i).PosSemidef) (Fj:(∑i,A i).PosDef):Stable (jV A):=by
 intro z hz
 rw [lZ]
 exact na A hA Fj z hz
end Determinant
end ἀ.ἕ
namespace ἀ.ἕ
open Finset Polynomial
open scoped Classical ComplexOrder
variable {I:Type uI3} [ο I]
def eL (xt:ύ I) (p:χ I ℂ):χ I ℂ:=
 xt.foldl (λq i=>q-ό i q) p
lemma Stable.eL {p:χ I ℂ} (hp:Stable p) (xt:ύ I):
  Stable (eL xt p):=by
 induction xt generalizing p with
 | nil=>exact hp
 | cons i xt ih=>exact ih (hp.lx i)
open Matrix
variable {D:Type uD2} [σ D] [ο D] [σ I]
end ἀ.ἕ
end ἁ
namespace ἁ
open Polynomial Filter Finset
open scoped Topology
namespace ἀ.ἕ.xX
lemma pW {k:ℕ} (hk:0<k):
  ∃w:ℂ,0<w.im∧w^k=ê:=by
 let θ:ζ:=ů/(2*k)
 let w:=Ui ((θ:ℂ)*ê)
 have hkp:(0:ζ)<k:=Þ.mpr hk
 have hθ:0<θ:=by dsimp[θ];positivity
 have BQ:θ<ů:=by
  dsimp[θ]
  apply (Rs (by positivity:(0:ζ)<2*k)).mpr
  have hk1:(1:ζ)<=k:=by exact_mod_cast hk
  nlinarith [Real.pi_pos]
 refine ⟨w,?_,?_⟩
 ·simpa[w,WN] using RJ hθ BQ
 ·rw[show w^k=Ui ((k:ℂ)*((θ:ℂ)*ê))from (UJ _ _).symm]
  have heq:(k:ℂ)*((θ:ℂ)*ê)=(ů:ℂ)/2*ê:=by
   dsimp[θ]
   push_cast
   have hkc:(k:ℂ)≠0:=by exact_mod_cast (by omega:k≠0)
   field_simp [hkc]
  rw[heq,RI]
lemma kz {k:ℕ} (hk:2<=k):
  ∃w:ℂ,0<w.im∧w^k=-ê:=by
 let θ:ζ:=3*ů/(2*k)
 let w:=Ui ((θ:ℂ)*ê)
 have hkp:(0:ζ)<k:=by exact_mod_cast (by omega:0<k)
 have hθ:0<θ:=by dsimp[θ];positivity
 have BQ:θ<ů:=by
  dsimp[θ]
  apply (Rs (by positivity:(0:ζ)<2*k)).mpr
  have hk2:(2:ζ)<=k:=by exact_mod_cast hk
  nlinarith [Real.pi_pos]
 refine ⟨w,?_,?_⟩
 ·simpa[w,WN] using RJ hθ BQ
 ·rw[show w^k=Ui ((k:ℂ)*((θ:ℂ)*ê))from (UJ _ _).symm]
  have heq:(k:ℂ)*((θ:ℂ)*ê)=(ů:ℂ)*ê+(ů:ℂ)/2*ê:=by
   dsimp[θ]
   push_cast
   have hkc:(k:ℂ)≠0:=by exact_mod_cast (by omega:k≠0)
   field_simp [hkc]
   norm_num
  rw[heq,Complex.exp_add,Complex.exp_pi_mul_I,RI]
  simp
lemma np {c:ζ} (hc:c≠0) {k:ℕ} (hk:0<k)
  (h:∀w:ℂ,0<w.im ->((c:ℂ)/w^k).im<=0):k=1∧0<c:=by
 obtain ⟨u,hu,BU⟩:=pW hk
 have hc0:0<=c:=by
  have hh:=h u hu
  rw [BU]at hh
  simpa [WM] using hh
 have hk1:k=1:=by
  by_contra hn
  obtain ⟨v,hv,BS⟩:=kz (by omega:2<=k)
  have hh:=h v hv
  rw [BS]at hh
  have hc1:c<=0:=by simpa[WM] using hh
  exact hc (Ϻ hc1 hc0)
 exact ⟨hk1,ė hc0 (Ϲ hc)⟩
lemma mG {c:ζ} (hc:c≠0) {k:ℕ} (hk:0<k)
  (h:∀w:ℂ,0<w.im ->((c:ℂ)*w^k).im<=0):k=1∧c<0:=by
 obtain ⟨u,hu,BU⟩:=pW hk
 have hc0:c<=0:=by simpa[BU] using h u hu
 have hk1:k=1:=by
  by_contra hn
  obtain ⟨v,hv,BS⟩:=kz (by omega:2<=k)
  have hc1:0<=c:=by simpa[BS] using h v hv
  exact hc (Ϻ hc0 hc1)
 exact ⟨hk1,ė hc0 hc⟩
def cC (p:ζ[X]) (z:ℂ):ℂ:=(p.map (ϴ ζ ℂ)).eval z
@[simp] lemma oi (p:ζ[X]) (x:ζ):cC p x=((p.eval x:ζ):ℂ):=by
 exact Polynomial.eval_map_apply (ϴ ζ ℂ) x
lemma eY (p:ζ[X]):ϵ (cC p):=(p.map (ϴ ζ ℂ)).continuous
lemma vx (a b:ζ[X]) {x:ζ} {k:ℕ} (hk:0<k)
  (ha:a.eval x≠0) (hb:b.eval x≠0)
  (h:∀z:ℂ,0<z.im ->(cC a z/((z-(x:ℂ))^k*cC b z)).im<=0):
  k=1∧0<a.eval x/b.eval x:=by
 apply np (Wr ha hb) hk
 intro w hw
 have hw0:w≠0:=by intro hh;simp[hh]at hw
 have hb0:cC b x≠0:=by simpa using hb
 have hd:w^k*cC b x≠0:=Wu (SX _ hw0) hb0
 have ht:ϗ (λr:ζ=>cC a ((x:ℂ)+r*w)/(w^k*cC b ((x:ℂ)+r*w)))
   (𝓝[>] 0) (𝓝 (((a.eval x/b.eval x:ζ):ℂ)/w^k)):=by
  have hc:Vu (λr:ζ=>(x:ℂ)+(r:ℂ)*w) 0:=by fun_prop
  have hta:=(eY a).continuousAt.comp hc
  have htb:=(eY b).continuousAt.comp hc
  have htt:=hta.tendsto.div (htb.tendsto.const_mul (w^k)) (by simpa using hd)
  dsimp only[ŕ,Pi.div_apply]at htt
  simp only[PQ]at htt
  have heq:cC a ((x:ℂ)+(0:ℂ)*w)/(w^k*cC b ((x:ℂ)+(0:ℂ)*w))=
    ((a.eval x/b.eval x:ζ):ℂ)/w^k:=by simp only[þ,ϧ,oi,Qe];ring
  rw[heq]at htt
  exact htt.mono_left Ş
 have him:=QW.continuousAt.tendsto.comp ht
 apply Vd him
 filter_upwards [ś]with r hr
 have hrp:0<r:=hr
 have hrc:(r:ℂ)≠0:=by exact_mod_cast hrp.ne'
 have hzr:0<((x:ℂ)+(r:ℂ)*w).im:=by simpa using å hrp hw
 have hh:=h _ hzr
 have heq:cC a ((x:ℂ)+r*w)/(w^k*cC b ((x:ℂ)+r*w))=
   (r:ℂ)^k*(cC a ((x:ℂ)+r*w)/(((x:ℂ)+r*w-x)^k*cC b ((x:ℂ)+r*w))):=by
  rw[add_sub_cancel_left,ŏ]
  field_simp [hrc]
 dsimp only[ŕ]
 rw [heq,<-Si,Qy]
 simp only[Oe,Pt,þ,ϧ]
 exact Ns (Sx hrp.le _) hh
@[simp] lemma qO (p q:ζ[X]) (z:ℂ):cC (p*q) z=cC p z*cC q z:=by
 simp[cC]
@[simp] lemma wV (p:ζ[X]) (n:ℕ) (z:ℂ):cC (p^n) z=(cC p z)^n:=by
 simp[cC]
@[simp] lemma qP (x:ζ) (z:ℂ):cC (Ξ-ω x) z=z-x:=by
 simp[cC]
lemma vB (a b:ζ[X]) (hb:b≠0) (hab:IsCoprime a b)
  (h:∀z:ℂ,0<z.im ->(cC a z/cC b z).im<=0):b.roots.Nodup:=by
 classical
 apply Multiset.nodup_iff_count_le_one.mpr
 intro x
 rw [count_roots]
 by_cases hx:b.IsRoot x
 ·have ha:a.eval x≠0:=by
   have ht:=Sq hab x
   simpa [RW,eval₂_at_apply,hx.eq_zero] using ht
  obtain ⟨q,hq,hq0⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd b hb x
  have hqx:q.eval x≠0:=by simpa[dvd_iff_isRoot,IsRoot] using hq0
  have hh:=vx a q ((rootMultiplicity_pos hb).mpr hx) ha hqx
   (λz hz=>by
    have he:=Ν (λp=>cC p z) hq
    simp only[qO,wV,qP]at he
    rw [<-he]
    exact h z hz)
  omega
 ·have hh:rootMultiplicity x b=0:=by
   exact Nat.eq_zero_of_not_pos (λhp=>hx ((rootMultiplicity_pos hb).mp hp))
  omega
lemma wd (p:ζ[X]) {w r:ℂ} (hw:w≠0) (hr:r≠0):
  cC p (w/r)=cC p.reverse (r/w)*(w/r)^p.natDegree:=by
 let:Invertible (w/r):=invertibleOfNonzero (Wr hw hr)
 have h:=eval₂_reverse_mul_pow (ϴ ζ ℂ) (w/r) p
 simpa only[cC,SH,<-eval₂_eq_eval_map,invOf_eq_inv,inv_div] using h.symm
lemma mj (p:ζ[X]):cC p.reverse 0=((p.leadingCoeff:ζ):ℂ):=by
 simp[cC,SH,coeff_reverse]
lemma vw (a b:ζ[X]) (hb:b≠0) (Cw:b.natDegree<=a.natDegree)
  {w:ℂ} (hw:w≠0):
  ϗ (λr:ζ=>(r:ℂ)^(a.natDegree-b.natDegree)*
   (cC a (w/r)/cC b (w/r))) (𝓝[>] 0)
   (𝓝 (((a.leadingCoeff/b.leadingCoeff:ζ):ℂ)*w^(a.natDegree-b.natDegree))):=by
 have hc:Vu (λr:ζ=>(r:ℂ)/w) 0:=by fun_prop
 have ha:=(eY a.reverse).continuousAt.comp hc
 have hb':=(eY b.reverse).continuousAt.comp hc
 have hlc:cC b.reverse ((0:ℂ)/w)≠0:=by
  simp only[zero_div,mj,ne_eq,Complex.ofReal_eq_zero]
  exact Ry.mpr hb
 have ht:=(ha.tendsto.div hb'.tendsto hlc).mul_const (w^(a.natDegree-b.natDegree))
 simp only[ŕ,zero_div,PQ,mj,<-Qe]at ht
 apply (ht.mono_left Ş).congr'
 filter_upwards [ś]with r hr
 have hr0:(r:ℂ)≠0:=by exact_mod_cast (show r≠0 from Ğ hr)
 rw [wd a hw hr0,wd b hw hr0]
 rw [show a.natDegree=b.natDegree+(a.natDegree-b.natDegree)from (Nat.add_sub_of_le Cw).symm]
 simp only[Nat.add_sub_cancel_left,pow_add,div_pow]
 field_simp
 rfl
lemma degree_le (a b:ζ[X]) (hb:b≠0)
  (h:∀z:ℂ,0<z.im ->(cC a z/cC b z).im<=0)
  (xB:∀t:ζ,0<=t ->0<=a.eval t/b.eval t):a.natDegree<=b.natDegree:=by
 by_contra Cw
 have hlt:b.natDegree<a.natDegree:=Nat.lt_of_not_ge Cw
 have ha:a≠0:=by intro hh;simp[hh]at hlt
 have hc:a.leadingCoeff/b.leadingCoeff≠0:=
  Wr (Ry.mpr ha) (Ry.mpr hb)
 have ht:=mG hc (Nat.sub_pos_of_lt hlt) (by
  intro w hw
  have hw0:w≠0:=by intro hh;simp[hh]at hw
  have hh:=QW.continuousAt.tendsto.comp (vw a b hb hlt.le hw0)
  apply Vd hh
  filter_upwards [ś]with r hr
  have hrp:0<r:=hr
  have hz:0<(w/(r:ℂ)).im:=by
   simpa[Complex.div_ofReal_im] using ã hw hrp
  have hi:=h _ hz
  dsimp only[ŕ]
  simp only[<-Si,Qy,Oe,Pt,þ,ϧ]
  exact Ns (Sx hrp.le _) hi)
 have hc0:0<=a.leadingCoeff/b.leadingCoeff:=by
  have hh:=Complex.continuous_re.continuousAt.tendsto.comp (vw a b hb hlt.le (SV:(1:ℂ)≠0))
  simp only[İ,Ϥ,Oe]at hh
  apply Xg hh
  filter_upwards [ś]with r hr
  have hrp:0<r:=hr
  dsimp only[ŕ]
  have he:(1:ℂ)/(r:ℂ)=((1/r:ζ):ℂ):=by push_cast;rfl
  rw [he,oi,oi,<-Qe,<-Si,<-Complex.ofReal_mul,Oe]
  exact ϐ (Sx hrp.le _) (xB _ (by positivity))
 linarith[ht.2]
lemma ix (b:ζ[X]) (hm:b.Monic) (hs:b.Splits)
  (hn:b.roots.Nodup):b=∏x∈b.roots.toFinset,(Ξ-ω x):=by
 classical
 conv_lhs=>rw[hs.eq_prod_roots,hm.leadingCoeff,C_1,Ϫ,Finset.prod_multiset_map_count]
 apply Finset.prod_congr rfl
 intro x hx
 rw [Multiset.count_eq_one_of_mem hn (Ps.mp hx),pow_one]
lemma nf (a b:ζ[X]) (hm:b.Monic) (hs:b.Splits)
  (hn:b.roots.Nodup) (hd:a.natDegree<=b.natDegree):
  ∃c:ζ,∃d:ζ ->ζ,a=ω c*b+∑x∈b.roots.toFinset,ω (d x)*∏y∈b.roots.toFinset.erase x,(Ξ-ω y):=by
 classical
 let s:=b.roots.toFinset
 have hb:b=∏x∈s,(Ξ-ω x):=ix b hm hs hn
 obtain ⟨q,r,hr,he⟩:=eq_quo_mul_prod_add_sum_rem_mul_prod (s:=s) a
  (g:=λx:ζ=>Ξ-ω x) (λ_ _=>monic_X_sub_C _)
  (λ_ _ _ _ hxy=>isCoprime_X_sub_C_of_isUnit_sub (Vo.mpr (SY.mpr hxy)))
 have hrC:∀x∈s,r x=ω ((r x).coeff 0):=by
  intro x hx
  by_cases h0:r x=0
  ·simp[h0]
  apply SG
  have hh:=hr x hx
  rw [degree_X_sub_C,degree_eq_natDegree h0]at hh
  have hh':(r x).natDegree<1:=WithBot.coe_lt_coe.mp hh
  omega
 have hR:(∑x∈s,r x*∏y∈s.erase x,(Ξ-ω y)).degree<b.degree:=by
  apply (degree_sum_le _ _).trans_lt
  apply Finset.sup_lt_iff (by simpa only[bot_lt_iff_ne_bot,UZ] using hm.ne_zero)|>.mpr
  intro x hx
  rw [hb,<-QZ s (λx:ζ=>Ξ-ω x) hx]
  rw [degree_mul,degree_mul]
  apply Te
  ·rw[UZ]
   exact (monic_prod_of_monic (s.erase x) _ (λy _=>monic_X_sub_C y)).ne_zero
  ·exact hr x hx
 have hq:q.natDegree=0:=by
  by_contra hq
  have hqp:0<q.degree:=natDegree_pos_iff_degree_pos.mp (Qj hq)
  have hqb:b.degree<(q*b).degree:=by
   rw[degree_mul]
   simpa using Te (by simpa[UZ] using hm.ne_zero) hqp
  have hda:a.degree<=b.degree:=by
   exact degree_le_of_natDegree_le hd|>.trans (le_of_eq (degree_eq_natDegree hm.ne_zero).symm)
  have he':a=q*b+∑x∈s,r x*∏y∈s.erase x,(Ξ-ω y):=by simpa only[<-hb] using he
  rw [he',degree_add_eq_left_of_degree_lt (hR.trans hqb)]at hda
  exact (VS hqb) hda
 refine ⟨q.coeff 0,λx=>(r x).coeff 0,?_⟩
 calc
  a=q*b+∑x∈s,r x*∏y∈s.erase x,(Ξ-ω y):=by simpa only[<-hb] using he
  _=ω (q.coeff 0)*b+∑x∈s,ω ((r x).coeff 0)*∏y∈s.erase x,(Ξ-ω y):=by
   apply Ň (·+·)
   ·exact Ν (·*b) (SG hq)
   ·exact Ρ rfl (λx hx=>Ν (·*∏y∈s.erase x,(Ξ-ω y)) (hrC x hx))
lemma oG (a b:ζ[X]) (s:ν ζ) (c:ζ) (d:ζ ->ζ)
  (hb:b=∏x∈s,(Ξ-ω x))
  (he:a=ω c*b+∑x∈s,ω (d x)*∏y∈s.erase x,(Ξ-ω y))
  {t:ζ} (ht:∀x∈s,t≠x):
  a.eval t/b.eval t=c+∑x∈s,d x/(t-x):=by
 classical
 have hb0:b.eval t≠0:=by
  rw[hb,Ŭ]
  simp only[VI,eval_X,Ő]
  exact Oz.mpr (λx hx=>SY.mpr (ht x hx))
 have he':=Ν (λp:ζ[X]=>p.eval t) he
 simp only[eval_add,TE,Ő,Uq,Ŭ,VI,eval_X]at he'
 rw [he',WI,TB _ hb0,ī]
 congr 1
 apply Ρ rfl
 intro x hx
 have hh:=Ν (λp:ζ[X]=>p.eval t) (hb.trans (QZ s (λy:ζ=>Ξ-ω y) hx).symm)
 simp only[TE,VI,eval_X,Ő,Ŭ]at hh
 have hpr:(∏y∈s.erase x,(t-y))≠0:=by
  exact Oz.mpr (λy hy=>SY.mpr (ht y (Ϯ hy)))
 rw[hh]
 field_simp
lemma uL (a b:ζ[X]) (s:ν ζ) (c:ζ) (d:ζ ->ζ)
  (hb:b=∏x∈s,(Ξ-ω x))
  (he:a=ω c*b+∑x∈s,ω (d x)*∏y∈s.erase x,(Ξ-ω y))
  {x:ζ} (hx:x∈s):
  a.eval x/(∏y∈s.erase x,(Ξ-ω y)).eval x=d x:=by
 classical
 have hb0:b.eval x=0:=by
  rw[hb,Ŭ]
  exact UM hx (by simp)
 have he':=Ν (λp:ζ[X]=>p.eval x) he
 simp only[eval_add,TE,Ő,Uq,hb0,Í,é]at he'
 rw [QV x]at he'
 ·rw[he',TB]
  rw [Ŭ]
  simp only[VI,eval_X,Ő]
  apply Oz.mpr
  intro y hy
  exact SY.mpr (Ð.mp hy).1.symm
 ·intro y hy hxy
  suffices h0:(∏z∈s.erase y,(Ξ-ω z)).eval x=0 by rw[h0,Í]
  rw [Ŭ]
  exact UM (Ð.mpr ⟨hxy.symm,hx⟩) (by simp)
 ·exact λhn=>(hn hx).elim
lemma gY (a b:ζ[X]) (hm:b.Monic) (hs:b.Splits)
  (hn:∀x∈b.roots,x<0) (hab:IsCoprime a b)
  (h:∀z:ℂ,0<z.im ->(cC a z/cC b z).im<=0)
  (xB:∀t:ζ,0<=t ->0<=a.eval t/b.eval t):
  ∃c:ζ,∃d:ζ ->ζ,0<=c∧(∀x∈b.roots.toFinset,0<d x)∧
   ∀t:ζ,0<=t ->a.eval t/b.eval t=c+∑x∈b.roots.toFinset,d x/(t-x):=by
 classical
 have Ch:=vB a b hm.ne_zero hab h
 obtain ⟨c,d,he⟩:=nf a b hm hs Ch (degree_le a b hm.ne_zero h xB)
 let s:=b.roots.toFinset
 have hb:b=∏x∈s,(Ξ-ω x):=ix b hm hs Ch
 have hv:∀t:ζ,0<=t ->a.eval t/b.eval t=c+∑x∈s,d x/(t-x):=by
  intro t ht
  exact oG a b s c d hb he (λx hx=>Ğ ((hn x (Ps.mp hx)).trans_le ht))
 have hd:∀x∈s,0<d x:=by
  intro x hx
  have hx0:b.eval x=0:=(Ċ hm.ne_zero).mp (Ps.mp hx)
  have ha:a.eval x≠0:=by
   simpa[RW,eval₂_at_apply,hx0] using Sq hab x
  let q:ζ[X]:=∏y∈s.erase x,(Ξ-ω y)
  have hqx:q.eval x≠0:=by
   dsimp[q]
   rw [Ŭ]
   simp only[VI,eval_X,Ő]
   exact Oz.mpr (λy hy=>SY.mpr (Ð.mp hy).1.symm)
  have hbe:b=(Ξ-ω x)*q:=hb.trans (QZ s (λy:ζ=>Ξ-ω y) hx).symm
  have hp:=vx a q (k:=1) (by omega) ha hqx (by
   intro z hz
   simpa only[hbe,qO,qP,pow_one] using h z hz)
  have hr:=uL a b s c d hb he hx
  exact hr▸hp.2
 have hc:0<=c:=by
  have yF:ϗ (λt:ζ=>c+∑x∈s,d x/(t-x)) ϊ (𝓝 c):=by
   simpa using Qm.add (SZ s (λx _=>
    (Qm:ϗ (λ_:ζ=>d x) ϊ (𝓝 (d x))).div_atTop (by simpa only[WW,id_eq] using tendsto_atTop_add_const_right ϊ (-x) tendsto_id)))
  apply Xg yF
  filter_upwards [Ħ (0:ζ)]with t ht
  rw [<-hv t ht]
  exact xB t ht
 exact ⟨c,d,hc,hd,hv⟩
lemma lJ (a b:ζ[X]) (hb:b≠0) (hs:b.Splits)
  (BY:∀t:ζ,0<=t ->b.eval t≠0)
  (zm:∀z:ℂ,0<z.im ->cC b z≠0)
  (h:∀z:ℂ,0<z.im ->(cC a z/cC b z).im<=0)
  (xB:∀t:ζ,0<=t ->0<=a.eval t/b.eval t):
  ∃s:ν ζ,∃c:ζ,∃d:ζ ->ζ,0<=c∧
   (∀x∈s,x<0∧0<d x)∧
   ∀t:ζ,0<=t ->a.eval t/b.eval t=c+∑x∈s,d x/(t-x):=by
 classical
 let f:XF ζ:=ϴ ζ[X] (XF ζ) a/ϴ ζ[X] (XF ζ) b
 have hf:f.num*b=a*f.denom:=(RatFunc.num_mul_eq_mul_denom_iff hb).mpr rfl
 obtain ⟨g,hg⟩:=RatFunc.denom_div_dvd a b
 change b=f.denom*g at hg
 have hcf (z:ℂ) (hz:cC b z≠0):cC f.num z/cC f.denom z=cC a z/cC b z:=by
  have hd:cC f.denom z≠0:=by
   rw[hg,qO]at hz
   exact (mul_ne_zero_iff.mp hz).1
  apply (div_eq_div_iff hd hz).mpr
  simpa only[qO] using Ν (λp=>cC p z) hf
 have hrf (t:ζ) (ht:b.eval t≠0):f.num.eval t/f.denom.eval t=a.eval t/b.eval t:=by
  have hh:=hcf (t:ℂ) (by simpa using ht)
  simpa only[oi,<-Qe,Complex.ofReal_inj] using hh
 have hds:f.denom.Splits:=hs.of_dvd hb ⟨g,hg⟩
 have hdn:∀x∈f.denom.roots,x<0:=by
  intro x hx
  by_contra hx0
  have hd0:f.denom.eval x=0:=(Ċ (RatFunc.denom_ne_zero f)).mp hx
  have hb0:b.eval x=0:=by rw[hg,TE,hd0,þ]
  exact BY x (É hx0) hb0
 have hdh:∀z:ℂ,0<z.im ->(cC f.num z/cC f.denom z).im<=0:=by
  intro z hz
  rw [hcf z (zm z hz)]
  exact h z hz
 have hdp:∀t:ζ,0<=t ->0<=f.num.eval t/f.denom.eval t:=by
  intro t ht
  rw [hrf t (BY t ht)]
  exact xB t ht
 obtain ⟨c,d,hc,hd,Ie⟩:=gY f.num f.denom (RatFunc.monic_denom f)
  hds hdn (RatFunc.isCoprime_num_denom f) hdh hdp
 refine ⟨f.denom.roots.toFinset,c,d,hc,λx hx=>⟨hdn x (Ps.mp hx),hd x hx⟩,?_⟩
 intro t ht
 rw [<-hrf t (BY t ht)]
 exact Ie t ht
end ἀ.ἕ.xX
end ἁ
namespace ἁ
universe uI uR uR2 uR3 uR4 uS uR5 uS2 uR6
open Polynomial Finset Filter
open scoped Topology
namespace ἀ.ἕ
variable {I:Type uI} [ο I]
def ἒ {R:Type uR} [ϫ R] (p:χ I R) (z:I ->R) (i:I):R[X]:=
 PC ω (λj=>ω (z j)+if j=i then Ξ else 0) p
lemma eN {R:Type uR2} [ϫ R] (p:χ I R) (z:I ->R) (i:I) (t:R):
  (ἒ p z i).eval t=Τ (Χ z i (z i+t)) p:=by
 induction p using Î with
 | C a=>simp[ἒ]
 | add p q hp hq=>simpa[ἒ,ĵ] using Ň (·+·) hp hq
 | mul_X p j hp=>
  simp only[ἒ]at hp
  by_cases hji:j=i
  ·subst j
   simp [ἒ,ĉ,hp]
  ·simp[ἒ,ĉ,hji,hp]
lemma ja {R:Type uR3} [ϫ R] (p:χ I R) (z:I ->R) (i:I):
  (ἒ p z i).derivative=ἒ (ό i p) z i:=by
 induction p using Î with
 | C a=>simp[ἒ]
 | add p q hp hq=>
  simp only[ἒ]at hp hq
  simp [ἒ,ĵ,hp,hq]
 | mul_X p j hp=>
  simp only[ἒ]at hp
  rw [Ŗ]
  by_cases hji:j=i
  ·subst j
   simp [ἒ,ĉ,ĵ,Ŷ,hp]
  ·simp[ἒ,ĉ,Ŷ,NZ,hji,hp]
lemma wG {R:Type uR4} {S:Type uS} [ϫ R] [ϫ S] (f:R→+*S)
  (p:χ I R) (z:I ->R) (i:I):
  (ἒ p z i).map f=ἒ (p.map f) (λj=>f (z j)) i:=by
 induction p using Î with
 | C a=>simp[ἒ]
 | add p q hp hq=>simpa[ἒ,ĵ] using Ň (·+·) hp hq
 | mul_X p j hp=>
  simp only[ἒ]at hp
  by_cases hji:j=i
  ·subst j
   simp [ἒ,ĉ,hp]
  ·simp[ἒ,ĉ,hp,hji]
omit [ο I]in
lemma rW {R:Type uR5} {S:Type uS2} [ϫ R] [ϫ S] (f:R→+*S)
  (p:χ I R) (z:I ->R):
  Τ (λj=>f (z j)) (p.map f)=f (Τ z p):=by
 induction p using Î with
 | C a=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p j hp=>simp[hp]
def bD (p:χ I ζ):Prop:=Stable (p.map (ϴ ζ ℂ))
def ew (p:χ I ζ) (z:I ->ζ):Prop:=
 ∀s:I ->ζ,(∀i,0<=s i) ->0<Τ (z+s) p
def aM (p:χ I ζ) (z:I ->ζ) (i:I):ζ:=
 Τ z (ό i p)/Τ z p
omit [ο I]in
lemma ew.pos {p:χ I ζ} {z:I ->ζ} (hz:ew p z):
  0<Τ z p:=by
 simpa using hz 0 (λ_=>Å)
omit [ο I]in
lemma ew.add {p:χ I ζ} {z s:I ->ζ} (hz:ew p z) (hs:∀i,0<=s i):
  ew p (z+s):=by
 intro t ht
 simpa [Tw] using hz (s+t) (λi=>add_nonneg (hs i) (ht i))
lemma ew.update {p:χ I ζ} {z:I ->ζ} (hz:ew p z) (i:I) {t:ζ} (ht:0<=t):
  ew p (Χ z i (z i+t)):=by
 have he:Χ z i (z i+t)=z+Ϸ i t:=by
  ext j
  by_cases hj:j=i
  ·subst j;simp
  ·simp[Ϧ hj,Ź hj]
 rw[he]
 exact hz.add (λj=>by by_cases hj:j=i;subst j;simp[ht];simp[Ź hj])
lemma ql (p:χ I ζ) (z:I ->ζ) (i:I):
 (ἒ p z i).eval 0=Τ z p:=by simp[eN]
lemma iY {p:χ I ζ} (hp:bD p) {z:I ->ζ}
  (hz:ew p z) (i:I):
  ∀w:ℂ,0<w.im ->xX.cC (ἒ p z i) w≠0:=by
 have hs0:slice (p.map (ϴ ζ ℂ)) (λj=>(z j:ℂ)) i≠0:=by
  intro he
  have hh:=eW (p.map (ϴ ζ ℂ)) (λj=>(z j:ℂ)) i
  rw [he]at hh
  have hm:=rW (ϴ ζ ℂ) p z
  change Τ (λj=>(z j:ℂ)) (p.map (ϴ ζ ℂ))=(Τ z p:ℂ)at hm
  rw [hm]at hh
  simp only[Ur]at hh
  exact hz.pos.ne' (by exact_mod_cast hh.symm)
 intro w hw
 have hh:=hp.nd (λj=>(z j:ℂ)) (λ_=>by simp) i hs0 ((z i:ℂ)+w)
  (by simpa using hw)
 rw[gm]at hh
 unfold xX.cC
 rw [wG,eN]
 exact hh
lemma ml {p:χ I ζ} (hp:bD p) {z:I ->ζ}
  (hz:ew p z) (i:I):(ἒ p z i).Splits:=
 eg _ (iY hp hz i)
lemma ug {p:χ I ζ} (hp:bD p) {z:I ->ζ}
  (hz:ew p z) (i:I):0<=aM p z i:=by
 let g:=ἒ p z i
 have hg0:g.eval 0≠0:=by simpa[g,ql] using hz.pos.ne'
 have hg:g.Splits:=ml hp hz i
 have EM:∀x∈g.roots,x<0:=by
  intro x hx
  by_contra hx0
  have he:g.eval x=0:=(Ċ (by intro h0;simp[h0]at hg0)).mp hx
  have hp0:=(hz.update i (É hx0)).pos
  rw [<-eN]at hp0
  exact hp0.ne' he
 have he:aM p z i=g.derivative.eval 0/g.eval 0:=by
  simp[g,ja,ql,aM]
 rw[he,hg.eval_derivative_div_eval_of_ne_zero hg0]
 apply Multiset.sum_nonneg
 intro r hr
 obtain ⟨x,hx,rfl⟩:=Multiset.mem_map.mp hr
 exact ϻ Wx (by linarith[EM x hx])
lemma Stable.qz {p:χ I ℂ} (hp:Stable p)
  (z:I ->ℂ) (hz:∀j,0<(z j).im) (i:I):
  (Τ z (ό i p)/Τ z p).im<=0:=by
 have hs:∀w:ℂ,0<w.im ->(slice p z i).eval w≠0:=by
  intro w hw
  rw [gm]
  apply hp
  intro j
  by_cases hji:j=i
  ·subst j;simpa using hw
  ·simpa[Ϧ hji] using hz j
 have hh:=eF (hz i) hs
 rw [eh,eW]at hh
 rcases hh with hh| hh
 ·simp[hh]
 ·exact hh.le
lemma mE {p:χ I ζ} (hp:bD p) {z:I ->ζ}
  (hz:ew p z) (i j:I) (w:ℂ) (hw:0<w.im):
  (xX.cC (ἒ (ό i p) z j) w/xX.cC (ἒ p z j) w).im<=0:=by
 let P:=p.map (ϴ ζ ℂ)
 let Z:ζ ->I ->ℂ:=λt=>Χ (λk=>(z k:ℂ)+(t:ℂ)*ê) j ((z j:ℂ)+w)
 have hZ:ϵ Z:=by
  apply Vb
  intro k
  by_cases hkj:k=j
  ·subst k;simp only[Z,ļ];fun_prop
  ·simp only[Z,Ϧ hkj];fun_prop
 have he (q:χ I ζ):
   xX.cC (ἒ q z j) w=Τ (Z 0) (q.map (ϴ ζ ℂ)):=by
  unfold xX.cC
  rw [wG,eN]
  simp only[Z,PQ,þ,ϧ]
  rfl
 have hD:Τ (Z 0) P≠0:=by
  exact (he p).symm▸iY hp hz j w hw
 have hA:=((Pg (ό i P)).comp hZ).continuousAt (x:=0)
 have hB:=((Pg P).comp hZ).continuousAt (x:=0)
 have yF:=QW.continuousAt.tendsto.comp (hA.tendsto.div hB.tendsto hD)
 have heq:(Τ (Z 0) (ό i P)/Τ (Z 0) P).im=
   (xX.cC (ἒ (ό i p) z j) w/xX.cC (ἒ p z j) w).im:=by
  dsimp[P]
  rw [Qr,<-he,<-he]
 dsimp only[ŕ]at yF
 rw [heq]at yF
 apply Vd (yF.mono_left (Ş (s:=Xu 0)))
 filter_upwards [ś]with t ht
 apply hp.qz
 intro k
 by_cases hkj:k=j
 ·subst k;simpa only[Z,ļ,Sh,Pt,é] using hw
 ·simpa only[Z,Ϧ hkj,Sh,Pt,Qy,
   Oe,Xm,Ϥ,Vt,Í,é,ϧ,Set.mem_Ioi] using ht
lemma eu {p:χ I ζ} (hp:bD p) {z:I ->ζ}
  (hz:ew p z) (i j:I):
  ∃s:ν ζ,∃c:ζ,∃d:ζ ->ζ,0<=c∧
   (∀x∈s,x<0∧0<d x)∧
   ∀t:ζ,0<=t ->aM p (Χ z j (z j+t)) i=c+∑x∈s,d x/(t-x):=by
 have hb:ἒ p z j≠0:=by
  intro h0
  have hh:=hz.pos
  rw [<-ql p z j,h0,Ur]at hh
  exact Tz _ hh
 have hr:∀t:ζ,0<=t ->(ἒ p z j).eval t≠0:=by
  intro t ht
  rw [eN]
  exact (hz.update j ht).pos.ne'
 obtain ⟨s,c,d,hc,hd,he⟩:=xX.lJ (ἒ (ό i p) z j)
  (ἒ p z j) hb (ml hp hz j) hr (iY hp hz j)
  (mE hp hz i j) (λt ht=>by
   simpa only[eN,aM] using ug hp (hz.update j ht) i)
 refine ⟨s,c,d,hc,hd,?_⟩
 intro t ht
 simpa only[aM,eN] using he t ht
lemma jY {p:χ I ζ} (hp:bD p) {z:I ->ζ}
  (hz:ew p z) (i j:I) {t:ζ} (ht:0<=t):
  aM p (Χ z j (z j+t)) i<=aM p z i:=by
 obtain ⟨s,c,d,_,hd,he⟩:=eu hp hz i j
 have he0:=he 0 Å
 simp only[ϧ,Qp]at he0
 rw [he t ht,he0]
 apply Ĭ Å
 apply Ο
 intro x hx
 exact SK (hd x hx).2.le (by linarith[(hd x hx).1]) (by linarith)
lemma jJ (z:I ->ζ) (i:I) (t:ζ):
  Χ z i (z i+t)=z+Ϸ i t:=by
 ext j
 by_cases hj:j=i
 ·subst j;simp
 ·simp[Ϧ hj,Ź hj]
lemma uh [σ I] {p:χ I ζ} (hp:bD p) {z s:I ->ζ}
  (hz:ew p z) (hs:∀i,0<=s i) (i:I):aM p (z+s) i<=aM p z i:=by
 have hh:∀T:ν I,aM p (z+∑j∈T,Ϸ j (s j)) i<=aM p z i:=by
  intro T
  induction T using ŷ with
  | empty=>simp
  | @insert j T hj ih=>
   have hn:∀k,0<=(∑j∈T,Ϸ j (s j)) k:=by
    intro k
    rw [To]
    exact Ϡ (λl _=>by by_cases hl:k=l;subst l;simp[hs];simp[Ź hl])
   have hu:=jY hp (hz.add hn) i j (hs j)
   rw [jJ]at hu
   rw [Ŧ hj]
   simpa only[add_left_comm,Tw,Į] using hu.trans ih
 simpa only[Finset.univ_sum_single] using hh ξ
def cN (p:χ I ζ) (z:I ->ζ) (i j:I):ζ:=
 (Τ z (ό j (ό i p))*Τ z p-
  Τ z (ό i p)*Τ z (ό j p))/(Τ z p)^2
lemma lQ (p:χ I ζ) (z:I ->ζ) (i j:I) {t:ζ}
  (ht:Τ (Χ z j (z j+t)) p≠0):
  ū (λu=>aM p (Χ z j (z j+u)) i)
   (cN p (Χ z j (z j+t)) i j) t:=by
 have hh:=((ἒ (ό i p) z j).hasDerivAt t).div ((ἒ p z j).hasDerivAt t)
  (by simpa only[eN] using ht)
 convert hh using 1<;>first| rfl| (simp [eN,ja,aM,cN]<;>rfl)
lemma qK {x d t:ζ} (hx:x<0) (hd:0<=d) (ht:0<=t):
  d/(t-x)+t*(d/(t-x)^2)<=d/(0-x):=by
 have hb:0<t-x:=by linarith
 calc
  d/(t-x)+t*(d/(t-x)^2)=d*(t-x+t)/(t-x)^2:=by field_simp
  _<=d/(0-x):=by
   rw[SU (ę hb) (by linarith)]
   nlinarith [ϐ hd (ϯ t)]
lemma oS {p:χ I ζ} (hp:bD p) {z:I ->ζ}
  (hz:ew p z) (i j:I) {t:ζ} (ht:0<t):
  cN p (Χ z j (z j+t)) i j<=0∧
   aM p (Χ z j (z j+t)) i-t*cN p (Χ z j (z j+t)) i j<=aM p z i:=by
 obtain ⟨s,c,d,_,hd,he⟩:=eu hp hz i j
 have EY:ū (λu:ζ=>c+∑x∈s,d x/(u-x))
   (-(∑x∈s,d x/(t-x)^2)) t:=by
  have hh:∀x∈s,ū (λu:ζ=>d x/(u-x)) (-(d x/(t-x)^2)) t:=by
   intro x hx
   have hu:=(Tx t (d x)).div ((Vc t).sub_const x) (by linarith[(hd x hx).1]:t-x≠0)
   convert hu using 1<;>first| rfl| simp[VR]
  simpa only[Finset.sum_neg_distrib] using
   (HasDerivAt.fun_sum hh).const_add c
 have GY:ū (λu=>aM p (Χ z j (z j+u)) i)
   (-(∑x∈s,d x/(t-x)^2)) t:=by
  apply EY.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht]with u hu
  exact he u hu.le
 have GR:=(lQ p z i j (hz.update j ht.le).pos.ne').unique GY
 rw [GR]
 constructor
 ·exact neg_nonpos.mpr (Ϡ (λx hx=>ϻ (hd x hx).2.le (ϯ _)))
 ·have he0:=he 0 Å
  simp only[ϧ,Qp]at he0
  rw [he t ht.le,he0,mul_neg,sub_neg_eq_add,Tw,ϙ,<-Á]
  exact Ĭ Å (Ο (λx hx=>qK (hd x hx).1 (hd x hx).2.le ht.le))
lemma nr {R:Type uR6} [ϫ R] (p:χ I R) (i j:I):
  ό i (ό j p)=ό j (ό i p):=by
 by_cases hij:i=j
 ·subst j;rfl
 induction p using Î with
 | C a=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p k hp=>
  by_cases hki:k=i
  ·subst k
   simp [NZ,hij,hp,Į]
  ·by_cases hkj:k=j
   ·subst k
    simp [NZ,Ϲ hij,hp,Į]
   ·simp[NZ,hki,hkj,hp]
omit [ο I]in
lemma bD.lx {p:χ I ζ} (hp:bD p) (j:I):
  bD (p-ό j p):=by
 classical
 simpa only[bD,Ù,Qr] using Stable.lx hp j
omit [ο I]in
lemma sU {p:χ I ζ} {w:I ->ζ}
  (hw:Τ w p≠0) (j:I):
  Τ w (p-ό j p)=Τ w p*(1-aM p w j):=by
 simp only[Ù,aM]
 field_simp
lemma pR {p:χ I ζ} {w:I ->ζ}
  (hw:Τ w p≠0) (i j:I) (hj:1-aM p w j≠0):
  aM (p-ό j p) w i=
   aM p w i-cN p w i j/(1-aM p w j):=by
 have hne:Τ w p-Τ w (ό j p)≠0:=by
  intro he
  have he':=Ww.mp he
  apply hj
  simp [aM,<-he',hw]
 simp only[aM,cN,Ù,nr p i j]
 field_simp
 ring
lemma vt [σ I] {p:χ I ζ} (hp:bD p) {z:I ->ζ}
  (hz:ew p z) (j:I) {δ:ζ} (hδ:0<δ) (hh:aM p z j+1/δ<=1):
  ew (p-ό j p) (Χ z j (z j+δ))∧
   ∀i,aM (p-ό j p) (Χ z j (z j+δ)) i<=aM p z i:=by
 have hzq:ew (p-ό j p) z:=by
  intro s hs
  rw [sU (hz.add hs).pos.ne']
  apply å (hz.add hs).pos
  have hm:=uh hp hz hs j
  have xB:=one_div_pos.mpr hδ
  linarith
 refine ⟨hzq.update j hδ.le,λi=>?_⟩
 let w:=Χ z j (z j+δ)
 have hw:=(hz.update j hδ.le).pos
 have hm:1/δ<=1-aM p w j:=by
  have hu:=jY hp hz j j hδ.le
  change aM p w j<=_ at hu
  linarith
 have xB:0<1-aM p w j:=Õ (one_div_pos.mpr hδ) hm
 obtain ⟨hf,ht⟩:=oS hp hz i j hδ
 change cN p w i j<=0 at hf
 change aM p w i-δ*cN p w i j<=aM p z i at ht
 rw [pR hw.ne' i j xB.ne']
 apply Ō _ ht
 change aM p w i-cN p w i j/(1-aM p w j)<=aM p w i-δ*cN p w i j
 apply sub_le_sub_left
 rw [Ä xB]
 have he:1<=δ*(1-aM p w j):=by
  simpa only[ϣ] using (ϩ hδ).mp hm
 have hm':=mul_le_mul_of_nonpos_left he hf
 nlinarith
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uR
open Matrix Polynomial Finset
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {R:Type uR} [ο I] [σ I] [σ D] [ο D] [ϫ R]
def bt (M:ς D D R) (A:I ->ς D D R):χ I R:=
 (M.map Ζ+∑i,(Ω i:χ I R)•(A i).map Ζ).det
def fx (j:I):χ I R→+*χ I R:=
 NC Ζ (Χ Ω j 0)
def fy (j:I) (p:χ I R):χ I R:=
 fx j (p-ό j p)
def view (j:I):χ I R→+*(χ I R)[X]:=
 NC (ω.comp Ζ)
  (Χ (λi=>ω (Ω i)) j Ξ)
omit [σ I] [σ D] [ο D]in
@[simp] lemma xe (j:I) (r:R):view j (Ζ r)=ω (Ζ r):=by
 simp[view]
omit [σ I] [σ D] [ο D]in
@[simp] lemma xd (j i:I):view (R:=R) j (Ω i)=
  if i=j then Ξ else ω (Ω i):=by
 simp[view,Ue]
omit [σ I] [σ D] [ο D]in
@[simp] lemma xj (j:I) (r:R):fx j (Ζ r)=Ζ r:=by
 simp[fx]
omit [σ I] [σ D] [ο D]in
@[simp] lemma xi (j i:I):fx (R:=R) j (Ω i)=
  if i=j then 0 else Ω i:=by
 simp[fx,Ue]
omit [σ I] [σ D] [ο D]in
lemma sw (j:I) (p:χ I R):
  (view j p).derivative=view j (ό j p):=by
 induction p using Î with
 | C a=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p i hp=>
  rw[ä,Ŷ,Ŗ,Ĉ,ä,ä,hp]
  by_cases hi:i=j
  ·subst i;simp
  ·simp[hi]
omit [σ I] [σ D] [ο D]in
lemma vv (j:I) (p:χ I R):
  (view j p).eval 0=fx j p:=by
 induction p using Î with
 | C a=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p i hp=>
  by_cases hi:i=j
  ·subst i;simp
  ·simp[hi,hp]
omit [σ I] [σ D] [ο D]in
lemma tn (j:I) (p:χ I R):
  fy j p=(view j p).coeff 0-(view j p).coeff 1:=by
 rw[fy,Ù,<-vv,<-vv,<-sw]
 simp [<-OF,coeff_derivative]
omit [σ D] [ο D]in
lemma pU (j:I) (c:R) (a:I ->R):
  view j (Ζ c+∑i,Ω i*Ζ (a i))=
  ω (Ζ c+∑i∈ξ.erase j,Ω i*Ζ (a i))+
   Ξ*ω (Ζ (a j)):=by
 simp only[Ĉ,À,ä,xe,xd]
 rw[<-Ru ξ
  (λi=>(if i=j then Ξ else ω (Ω i))*ω (Ζ (a i))) (Α j)]
 simp only[ite_true]
 have hh:∑i∈ξ.erase j,
   (if i=j then Ξ else ω (Ω i))*ω (Ζ (a i))=
   ∑i∈ξ.erase j,ω (Ω i)*ω (Ζ (a i)):=by
  apply Ρ rfl
  intro i hi
  rw [Ϭ (Ð.mp hi).1]
 rw[hh]
 abel
omit [σ D] [ο D]in
lemma sy (j:I) (M:ς D D R) (A:I ->ς D D R):
  (M.map Ζ+∑i,(Ω i:χ I R)•
   (A i).map Ζ).map (view j)=
   (M.map Ζ+∑i∈ξ.erase j,
    (Ω i:χ I R)•(A i).map Ζ).map ω+
    (Ξ:(χ I R)[X])•((A j).map Ζ).map ω:=by
 apply Ë
 intro a b
 simp only[Ï,Ŀ,Æ,Û,ϔ]
 exact pU j (M a b) (λi=>A i a b)
lemma sx (j:I) (M:ς D D R) (A:I ->ς D D R):
  view j (bt M A)=
   ((M.map Ζ+∑i∈ξ.erase j,
    (Ω i:χ I R)•(A i).map Ζ).map ω+
    (Ξ:(χ I R)[X])•((A j).map Ζ).map ω).det:=by
 unfold bt
 rw [(view j).map_det]
 exact Ν Ϩ (sy j M A)
lemma iw (j:I) (M:ς D D R) (A:I ->ς D D R):
  fy j (bt M A)=
   (M.map Ζ+∑i∈ξ.erase j,
    (Ω i:χ I R)•(A i).map Ζ).det-
   dk (M.map Ζ+∑i∈ξ.erase j,
    (Ω i:χ I R)•(A i).map Ζ) ((A j).map Ζ):=by
 rw[tn,sx,iL]
 congr 1
 rw[OF,show WB (0:χ I R)=NN 0 from rfl,
  (NN (0:χ I R)).map_det]
 congr 1
 apply Ë
 intro a b
 simp
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uR
open Matrix Polynomial Finset
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {R:Type uR} [ο I] [σ I] [σ D] [ο D] [ϫ R]
def aQ (xt:ύ I):χ I R→ₗ[R] χ I R:=
 xt.foldr (λj f=>f.comp (TK-(ό j).toLinearMap)) TK
omit [σ I] [σ D] [ο D]in
omit [ο I]in
@[simp] lemma sW (p:χ I R):aQ [] p=p:=rfl
omit [σ I] [σ D] [ο D]in
omit [ο I]in
@[simp] lemma cJ (j:I) (xt:ύ I) (p:χ I R):
 aQ (j::xt) p=aQ xt (p-ό j p):=rfl
omit [σ I] [σ D] [ο D]in
omit [ο I]in
lemma jU (xt:ύ I) (p:χ I R):
  aQ xt p=xt.foldl (λq j=>q-ό j q) p:=by
 induction xt generalizing p with
 | nil=>rfl
 | cons j xt ih=>exact ih _
omit [σ I] [σ D] [ο D]in
lemma rY {s t:ύ I} (h:s.Perm t) (p:χ I R):
  aQ s p=aQ t p:=by
 induction h generalizing p with
 | nil=>rfl
 | cons j h ih=>simpa only[cJ] using ih _
 | swap i j s=>
  simp only[cJ]
  apply Ν (aQ s)
  simp only[Ù]
  rw [nr p i j]
  abel
 | trans h₁ h₂ FD FB=>exact (FD p).trans (FB p)
omit [σ I] [σ D] [ο D]in
lemma qM (j:I) (p:χ I R):
  Τ (λ_=>0) (fx j p)=Τ (λ_=>0) p:=by
 induction p using Î with
 | C r=>simp
 | add p q hp hq=>simpa only[Ĉ] using Ň (·+·) hp hq
 | mul_X p i hp=>
  by_cases hi:i=j
  ·subst i;simp
  ·simp[hi]
omit [σ I] [σ D] [ο D]in
lemma tl {j i:I} (h:i≠j) (p:χ I R):
  fx j (ό i p)=ό i (fx j p):=by
 induction p using Î with
 | C r=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p k hp=>
  by_cases hk:k=j
  ·subst k;simp[Ϲ h]
  ·by_cases hki:k=i
   ·subst k;simp[h,hp]
   ·simp[hk,hki,hp]
omit [σ I] [σ D] [ο D]in
lemma oF (j:I) (xt:ύ I) (h:j∉xt) (p:χ I R):
  aQ xt (fx j p)=fx j (aQ xt p):=by
 induction xt generalizing p with
 | nil=>rfl
 | cons i xt ih=>
  have hi:i≠j:=λhe=>h (by simp[he])
  have hj:j∉xt:=λhj=>h (Uk _ hj)
  simp only[cJ]
  rw [<-tl hi,<-Ù,ih hj]
omit [σ I] [σ D] [ο D]in
lemma ep (j:I) (xt:ύ I) (h:j∉xt) (p:χ I R):
  Τ (λ_=>0) (aQ (j::xt) p)=
   Τ (λ_=>0) (aQ xt (fy j p)):=by
 rw[cJ,fy,oF j xt h,qM]
def bA (xt:ύ I) (M:ς D D R) (A:I ->ς D D R):R:=
 Τ (λ_=>0) (aQ xt (bt M A))
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uR uO uO2 uO3
open Matrix Polynomial Finset
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {R:Type uR} [ο I] [σ I] [σ D] [ο D] [ϫ R]
lemma su (j:I) (M B:ς D D R) (A:I ->ς D D R):
  fy j (bt M (Χ A j B))=
   (M.map (Ζ:R→+*χ I R)+∑i∈ξ.erase j,
    (Ω i:χ I R)•(A i).map (Ζ:R→+*χ I R)).det-
   dk (M.map (Ζ:R→+*χ I R)+∑i∈ξ.erase j,
    (Ω i:χ I R)•(A i).map (Ζ:R→+*χ I R)) (B.map (Ζ:R→+*χ I R)):=by
 rw[iw,ļ]
 have hh:∑i∈ξ.erase j,(Ω i:χ I R)•
   ((Χ A j B) i).map (Ζ:R→+*χ I R)=
   ∑i∈ξ.erase j,(Ω i:χ I R)•(A i).map (Ζ:R→+*χ I R):=by
  apply Ρ rfl
  intro i hi
  rw [Ϧ (Ð.mp hi).1]
 rw[hh]
omit [ο I] [σ I] [σ D] [ο D]in
lemma sR {O:Type uO} [σ O] (w:O ->R) (B:O ->ς D D R):
  (∑o,w o•B o).map (Ζ:R→+*χ I R)=
   ∑o,(Ζ (w o):χ I R)•(B o).map (Ζ:R→+*χ I R):=by
 apply Ë
 intro a b
 simp [Ï,Æ,Û]
lemma sv {O:Type uO2} [σ O] (j:I) (M:ς D D R)
  (A:I ->ς D D R) (w:O ->R) (B:O ->ς D D R) (hw:∑o,w o=1):
  fy j (bt M (Χ A j (∑o,w o•B o)))=
   ∑o,w o•fy j (bt M (Χ A j (B o))):=by
 simp only[su]
 let N:=M.map (Ζ:R→+*χ I R)+∑i∈ξ.erase j,
  (Ω i:χ I R)•(A i).map (Ζ:R→+*χ I R)
 change N.det-dk N ((∑o,w o•B o).map (Ζ:R→+*χ I R))=
  ∑o,w o•(N.det-dk N ((B o).map (Ζ:R→+*χ I R)))
 rw[sR,À]
 simp only[ĝ,XD,ï,<-RP,hw,ğ]
 congr 1
 apply Ρ rfl
 intro o _
 exact UQ
lemma mM {O:Type uO3} [σ O] (j:I) (xt:ύ I) (hj:j∉xt)
  (M:ς D D R) (A:I ->ς D D R) (w:O ->R) (B:O ->ς D D R)
  (hw:∑o,w o=1):
  bA (j::xt) M (Χ A j (∑o,w o•B o))=
   ∑o,w o*bA (j::xt) M (Χ A j (B o)):=by
 simp only[bA,ep j xt hj]
 rw [sv j M A w B hw,À,À]
 apply Ρ rfl
 intro o _
 rw [ĝ]
 simp only[<-UQ,ä,RQ]
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uR
open Matrix Polynomial Finset
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {R:Type uR} [ο I] [σ I] [σ D] [ο D] [ϫ R]
lemma sX (M:ς D D R) (u v:D ->R):
  (M-ψ u v).det=M.det-dk M (ψ u v):=by
 simpa only[Matrix.neg_vecMulVec,WW,map_neg] using sY M (-u) v
omit [σ D] [ο D]in
lemma lu (A:I ->ς D D R) (j:I):
  ∑i,(Ω i:χ I R)•((Χ A j 0) i).map (Ζ:R→+*χ I R)=
  ∑i∈ξ.erase j,(Ω i:χ I R)•(A i).map (Ζ:R→+*χ I R):=by
 rw[<-Ru ξ _ (Α j)]
 simp only[ļ,Matrix.map_zero,ŭ,smul_zero,é]
 apply Ρ rfl
 intro i hi
 rw [Ϧ (Ð.mp hi).1]
lemma ri (M:ς D D R) (A:I ->ς D D R) (j:I)
  (u v:D ->R) (h:A j=ψ u v):
  fy j (bt M A)=bt (M-A j) (Χ A j 0):=by
 rw[iw,bt,lu]
 have hm:(A j).map (Ζ:R→+*χ I R)=
   ψ (λa=>Ζ (u a)) (λa=>Ζ (v a)):=by
  rw[h]
  apply Ë
  intro a b
  simp [ψ,Ï]
 rw[hm,<-sX]
 apply Ν Ϩ
 rw [<-hm]
 apply Ë
 intro a b
 simp only[VY,Ï,Ŀ,Ù]
 abel
omit [ο I]in
lemma tk (M:ς D D R) (A:I ->ς D D R) (z:I ->R):
  Τ z (bt M A)=(M+∑i,z i•A i).det:=by
 unfold bt
 rw [(Τ z).map_det]
 apply Ν Ϩ
 apply Ë
 intro a b
 change Τ z ((M.map (Ζ:R→+*χ I R)+∑i,
  (Ω i:χ I R)•(A i).map (Ζ:R→+*χ I R)) a b)=_
 simp[Ï,Ŀ,Æ,Û]
omit [ο I]in
lemma uQ (M:ς D D R) (A:I ->ς D D R):bA [] M A=M.det:=by
 rw[bA,sW,tk]
 simp
lemma qw (xt:ύ I) (hd:xt.Nodup) (M:ς D D R)
  (A:I ->ς D D R) (hA:∀i∈xt,∃u v,A i=ψ u v):
  bA xt M A=(M-(xt.map A).sum).det:=by
 induction xt generalizing M A with
 | nil=>simp[uQ]
 | cons j xt ih=>
  have hj:j∉xt:=(Ua.mp hd).1
  obtain ⟨u,v,hjv⟩:=hA j (List.mem_cons_self)
  have he:bA (j::xt) M A=bA xt (M-A j) (Χ A j 0):=by
   rw[bA,ep j xt hj,ri M A j u v hjv]
   rfl
  rw[he,ih (Ua.mp hd).2]
  ·have hu:xt.map (Χ A j 0)=xt.map A:=by
    apply List.map_congr_left
    intro i hi
    exact Ϧ (show i≠j from λhe=>hj (he▸hi)) _ _
   rw[hu,UY,WZ]
   apply Ν Ϩ
   abel
  ·intro i hi
   rw [Ϧ (show i≠j from λhe=>hj (he▸hi))]
   exact hA i (Uk _ hi)
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uR uS
open Polynomial Finset Matrix
open scoped MatrixOrder ComplexOrder
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {R:Type uR} [ο I] [σ I] [σ D] [ο D]
def dW [ϫ R] (A:I ->ς D D R):χ I R:=
 Ϩ (λa b=>∑i,Ω i*Ζ (A i a b))
omit [ο I]in
lemma nq [ϫ R] (A:I ->ς D D R) (z:I ->R):
  Τ z (dW A)=(∑i,z i•A i).det:=by
 let M:ς D D (χ I R):=λa b=>∑i,Ω i*Ζ (A i a b)
 change (Τ z) M.det=_
 rw [(Τ z).map_det M]
 congr 1
 ext a b
 change (Τ z) (∑i,Ω i*Ζ (A i a b))=_
 simp [Æ,Û]
omit [ο I]in
lemma tG {S:Type uS} [ϫ R] [ϫ S] (f:R→+*S) (A:I ->ς D D R):
  (dW A).map f=dW (λi=>(A i).map f):=by
 let M:ς D D (χ I R):=λa b=>∑i,Ω i*Ζ (A i a b)
 change (Rh f) M.det=_
 rw [(Rh f).map_det M]
 unfold dW
 congr 1
 apply Ë
 intro a b
 change (Rh f) (∑i,Ω i*Ζ (A i a b))=_
 simp [Ï]
lemma fe {A:ς D D ζ} (hA:A.PosSemidef):
  (A.map (ϴ ζ ℂ)).PosSemidef:=by
 let S:=Η A
 have hS:S.IsHermitian:=(ą A).posSemidef.isHermitian
 have he:Sᴴ*S=A:=by rw[hS.eq];exact ĺ A hA.nonneg
 rw [<-he]
 have hm:(Sᴴ*S).map (ϴ ζ ℂ)=(S.map (ϴ ζ ℂ))ᴴ*S.map (ϴ ζ ℂ):=by
  rw[Matrix.map_mul]
  congr 1
  ext i j
  simp
 rw[hm]
 exact My _
omit [ο I]in
lemma pq (A:I ->ς D D ζ) (hA:∀i,(A i).PosSemidef)
  (hsum:∑i,A i=1):bD (dW A):=by
 unfold bD
 rw [tG]
 apply eU _ (λi=>fe (hA i))
 have he:∑i,(A i).map (ϴ ζ ℂ)=(1:ς D D ℂ):=by
  ext a b
  simp only[Æ,Ï]
  rw [<-À]
  rw [<-Æ,hsum]
  simp [Tr]
 rw[he]
 exact Ř
omit [ο I]in
lemma vF (A:I ->ς D D ζ) (hA:∀i,(A i).PosSemidef)
  (hsum:∑i,A i=1) {t:ζ} (ht:0<t):ew (dW A) (λ_=>t):=by
 intro s hs
 rw [nq]
 have he:∑i,((λ_:I=>t)+s) i•A i=t•(1:ς D D ζ)+∑i,s i•A i:=by
  simp only[RV,VK,Á,<-Ł,hsum]
 rw[he]
 exact ((Ř.smul ht).add_posSemidef
  (ă _ (λi _=>(hA i).smul (hs i)))).det_pos
omit [σ D] [ο D]in
lemma sG [ϫ R] (A:I ->ς D D R) (z:I ->R) (j:I) (u:R):
  ∑i,(Χ z j (z j+u)) i•A i=(∑i,z i•A i)+u•A j:=by
 classical
 have he:Χ z j (z j+u)=z+Ϸ j u:=by
  ext i
  by_cases hi:i=j
  ·subst i;simp
  ·simp[Ϧ hi,Ź hi]
 rw[he]
 simp only[RV,VK,Á]
 congr 1
 rw [QV j]
 ·simp
 ·intro i _ hi;simp[Ź hi]
 ·simp
lemma ou (A:I ->ς D D ζ) (hsum:∑i,A i=1) (j:I) (t:ζ):
  ἒ (dW A) (λ_=>t) j=((ω t:ζ[X])•(1:ς D D ζ[X])+(Ξ:ζ[X])•(A j).map ω).det:=by
 apply Polynomial.funext
 intro u
 rw [eN,nq,sG,<-Ł,hsum]
 rw [show WB u=NN u from rfl,(NN u).map_det]
 congr 1
 ext a b
 simp [Ŀ,Û,ϔ,Tr,apply_ite]
 ring
lemma qm (A:I ->ς D D ζ) (hsum:∑i,A i=1) (j:I) {t:ζ} (ht:t≠0):
  ἒ (dW A) (λ_=>t) j=ω (t^(Λ D))*(1+(Ξ:ζ[X])•((t⁻¹)•A j).map ω).det:=by
 rw[ou A hsum]
 have he:(ω t:ζ[X])•(1:ς D D ζ[X])+(Ξ:ζ[X])•(A j).map ω=
   (ω t:ζ[X])•(1+(Ξ:ζ[X])•((t⁻¹)•A j).map ω):=by
  ext a b
  simp only[Ŀ,Û,Ï,ϔ,ä]
  rw [Ŏ]
  congr 1
  rw [<-ϡ,<-ϡ,ϣ (ω t) Ξ,ϡ Ξ,<-ä,mul_inv_cancel₀ ht,map_one,Ϥ]
 rw[he,Wy,map_pow]
lemma tH (A:I ->ς D D ζ) (hsum:∑i,A i=1) (j:I) {t:ζ} (ht:t≠0):
  aM (dW A) (λ_=>t) j=(A j).trace/t:=by
 have yw:Τ (λ_=>t) (ό j (dW A))=
   t^(Λ D)*((t⁻¹)•A j).trace:=by
  rw[<-ql,<-ja,qm A hsum j ht,Ŷ]
  simp only[Polynomial.derivative_C,þ,é,TE,Ő,
   Matrix.derivative_det_one_add_X_smul]
 have EZ:Τ (λ_=>t) (dW A)=t^(Λ D):=by
  rw[nq,<-Ł,hsum,Wy,Matrix.det_one,Ϥ]
 rw[aM,yw,EZ,ń]
 simp only[ϔ]
 field_simp
def bF (xt:ύ I) (p:χ I ζ):χ I ζ:=
 xt.foldl (λq j=>q-ό j q) p
def dB (xt:ύ I) (δ:ζ):I ->ζ:=
 (xt.map (λj=>Ϸ j δ)).sum
omit [σ I]in
lemma rz (j:I) (xt:ύ I) (δ:ζ):
  dB (j::xt) δ=Ϸ j δ+dB xt δ:=by
 simp[dB]
lemma oz {p:χ I ζ} (hp:bD p) {z:I ->ζ}
  (hz:ew p z) {δ φ:ζ} (hδ:0<δ) (hφ:φ+1/δ<=1)
  (hb:∀i,aM p z i<=φ) (xt:ύ I):
  ew (bF xt p) (z+dB xt δ)∧
   ∀i,aM (bF xt p) (z+dB xt δ) i<=φ:=by
 induction xt generalizing p z with
 | nil=>simpa[bF,dB] using And.intro hz hb
 | cons j xt ih=>
  obtain ⟨hw,hb'⟩:=vt hp hz j hδ (by linarith[hb j])
  have hh:=ih (hp.lx j) hw (λi=>(hb' i).trans (hb i))
  simpa only[bF,List.foldl_cons,rz,jJ,Tw] using hh
lemma ry (δ:ζ):dB (ξ.toList:ύ I) δ=λ_=>δ:=by
 ext i
 simp [dB,To,ľ]
lemma sI (A:I ->ς D D ζ) (hA:∀i,(A i).PosSemidef)
  (hsum:∑i,A i=1) {ε:ζ} (hε:0<ε) (htr:∀i,(A i).trace<=ε):
  ew (bF ξ.toList (dW A)) (λ_=>(1+Μ ε)^2):=by
 let t:=ε+Μ ε
 let δ:=1+Μ ε
 have ht:0<t:=Tg hε (Ę _)
 have hδ:0<δ:=Tg Ū (Ę _)
 have hid:ε/t+1/δ=1:=by
  have hsq:=ò hε.le
  dsimp [t,δ]at*
  field_simp
  nlinarith
 have hb:∀i,aM (dW A) (λ_=>t) i<=ε/t:=by
  intro i
  rw [tH A hsum i ht.ne']
  exact Œ (htr i) ht.le
 have hh:=(oz (pq A hA hsum) (vF A hA hsum ht)
  hδ hid.le hb (ξ.toList:ύ I)).1
 rw[ry]at hh
 have he:(λ_:I=>t)+(λ_=>δ)=λ_=>(1+Μ ε)^2:=by
  ext i
  simp only[RV]
  dsimp [t,δ]
  nlinarith [ò hε.le]
 rwa[he]at hh
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uR uS
open Matrix Polynomial Finset
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {R:Type uR} {S:Type uS} [ο I] [σ I] [σ D] [ο D]
 [ϫ R] [ϫ S]
def bQ:χ (õ I) R→+*χ I R[X]:=
 NC (Ζ.comp ω)
  (λo=>o.elim (Ζ Ξ) Ω)
def fB:χ (õ I) R→+*R[X]:=
 NC ω (λo=>o.elim Ξ (λ_=>0))
omit [σ I] [σ D] [ο D] [ο I]in
@[simp] lemma wW (r:R):bQ (I:=I) (Ζ r)=
 Ζ (ω r):=by simp[bQ]
omit [σ I] [σ D] [ο D] [ο I]in
@[simp] lemma ua (i:õ I):bQ (R:=R) (Ω i)=
 i.elim (Ζ Ξ) Ω:=by simp[bQ]
omit [σ I] [σ D] [ο D] [ο I]in
@[simp] lemma xf (r:R):fB (I:=I) (Ζ r)=ω r:=by
 simp[fB]
omit [σ I] [σ D] [ο D] [ο I]in
@[simp] lemma wt (i:õ I):fB (R:=R) (Ω i)=
 i.elim Ξ (λ_=>0):=by simp[fB]
omit [σ I] [σ D] [ο D]in
lemma oM (i:I) (p:χ (õ I) R):
  bQ (ό (some i) p)=ό i (bQ p):=by
 induction p using Î with
 | C r=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p k hp=>
  rw[Ŗ,Ĉ,ä,ä,ä,Ŗ,hp]
  cases k with
  | none=>simp
  | some k=>by_cases hk:k=i<;>simp[hk]
omit [σ I] [σ D] [ο D]in
lemma ku (xt:ύ I) (p:χ (õ I) R):
  bQ (aQ (xt.map some) p)=aQ xt (bQ p):=by
 induction xt generalizing p with
 | nil=>rfl
 | cons i xt ih=>
  simp only[UY,cJ,ih,Ù,oM]
omit [σ I] [σ D] [ο D] [ο I]in
lemma lV (p:χ (õ I) R):
  Τ (λ_=>0) (bQ p)=fB p:=by
 induction p using Î with
 | C r=>simp
 | add p q hp hq=>simpa only[Ĉ] using Ň (·+·) hp hq
 | mul_X p k hp=>
  cases k<;>simp only[ä,ua,wt,Wq,
   RQ,UR,Í,hp]
omit [σ I] [σ D] [ο D] [ο I]in
lemma pX (f:R→+*S) (p:χ (õ I) R):
  fB (p.map f)=(fB p).map f:=by
 induction p using Î with
 | C r=>simp
 | add p q hp hq=>simp[hp,hq]
 | mul_X p k hp=>cases k<;>simp[hp]
omit [σ I] [σ D] [ο D] [ο I]in
lemma iq (f:R→+*S) (xt:ύ I) (p:χ I R):
  aQ xt (p.map f)=(aQ xt p).map f:=by
 induction xt generalizing p with
 | nil=>rfl
 | cons i xt ih=>
  simp only[cJ,Qr,<-Ù,ih]
omit [σ I] [σ D] [ο D]in
lemma jK (p:χ (õ I) ℂ):
  fB p=slice p (λ_=>0) Ϝ:=by
 change PC ω (λo:õ I=>o.elim Ξ (λ_=>0)) p=_
 unfold slice
 apply Ν (λz=>PC ω z p)
 funext i
 cases i<;>simp
end ἀ.ἕ
end ἁ
namespace ἁ
universe uα uι BP DZ
open Polynomial Finset Set
open scoped Topology
namespace ἀ.ἕ.zv
lemma oN (s:WR ζ) (hs:∀r∈s,r<0):
  (∀k,0<=((s.map (λr=>(Ξ-ω r:ζ[X]))).prod).coeff k)∧
   ∀k≤ s.card,0<((s.map (λr=>(Ξ-ω r:ζ[X]))).prod).coeff k:=by
 induction s using Rb with
 | empty=>
  simp only[VC,Multiset.prod_zero,Multiset.card_zero]
  constructor
  ·intro k;simp only[coeff_one];split_ifs<;>norm_num
  ·intro k hk
   have:k=0:=by omega
   subst k
   simp
 | @cons r s ih=>
  have hr:r<0:=hs r (Multiset.mem_cons_self _ _)
  obtain ⟨hn,hp⟩:=ih (λa ha=>hs a (Multiset.mem_cons_of_mem ha))
  simp only[QF,Vk,Vj]
  constructor
  ·intro k
   cases k with
   | zero=>simpa only[Xz,Wd,coeff_X_mul_zero,Up,zero_sub,neg_mul] using ϐ (neg_nonneg.mpr hr.le) (hn 0)
   | succ k=>
    simp only[Xz,Wd,coeff_X_mul,Up]
    exact Ì.mpr (Ō (Rl hr.le (hn _)) (hn _))
  ·intro k hk
   cases k with
   | zero=>simpa only[Xz,Wd,coeff_X_mul_zero,Up,zero_sub,neg_mul] using å (XH.mpr hr) (hp 0 (Wp _))
   | succ k=>
    simp only[Xz,Wd,coeff_X_mul,Up]
    exact ÿ.mpr (Ė (Rl hr.le (hn _)) (hp k (by omega)))
lemma cs {p:ζ[X]} (hm:p.Monic) (hs:p.Splits)
  (hr:∀r∈p.roots,r<0):∀k≤p.natDegree,0<p.coeff k:=by
 have hh:=(oN p.roots hr).2
 rw [<-hs.eq_prod_roots_of_monic hm]at hh
 simpa only[<-hs.natDegree_eq_card_roots] using hh
lemma eQ {p:ζ[X]} (hp:∀k,0<=p.coeff k) (h0:0<p.coeff 0)
  {x:ζ} (hx:0<=x):0<p.eval x:=by
 rw[Polynomial.eval_eq_sum]
 apply Õ h0
 have hm:0∈p.support:=Polynomial.mem_support_iff.mpr h0.ne'
 simpa only[Polynomial.sum,pow_zero,Ϥ] using Rw
  (λk _=>ϐ (hp k) (Sx hx k)) hm
lemma oO {p:ζ[X]} (hm:p.Monic) (hs:p.Splits)
  (hp:∀k,0<=p.coeff k) (h0:0<p.coeff 0):
  ∀k≤p.natDegree,0<p.coeff k:=by
 apply cs hm hs
 intro r hr
 by_contra hh
 exact (eQ hp h0 (É hh)).ne'
  ((Ċ hm.ne_zero).mp hr)
lemma ow {α:Type uα} [TopologicalSpace α] [VJ α]
  (p:α ->ζ[X]) (d:ℕ) (hc:∀k,ϵ (λt=>(p t).coeff k))
  (hm:∀t,(p t).Monic) (hs:∀t,(p t).Splits) (hd:∀t,(p t).natDegree=d)
  (h0:∀t,0<(p t).coeff 0) {a:α} (ha:∀k≤d,0<(p a).coeff k):
  ∀t k,k<=d ->0<(p t).coeff k:=by
 let C:Κ α:={t| ∀k≤d,0<=(p t).coeff k}
 let G:Κ α:={t| ∀k≤d,0<(p t).coeff k}
 have he:C=G:=by
  ext t
  constructor
  ·intro ht k hk
   have hp:∀k,0<=(p t).coeff k:=by
    intro k
    by_cases hk':k<=d
    ·exact ht k hk'
    ·rw[Qd (by rw[hd];omega)]
   exact oO (hm t) (hs t) hp (h0 t) k (by rwa[hd])
  ·exact λht k hk=>(ht k hk).le
 have hC:VA C:=by
  have hh:C=⋂k:κ (d+1),{t| 0<=(p t).coeff k}:=by
   ext t
   simp only[C,SR,Uu]
   exact ⟨λh k=>h k (by omega),λh k hk=>h ⟨k,by omega⟩⟩
  rw[hh]
  exact Ph (λk=>Uy Ó (hc k))
 have hG:IsOpen G:=by
  have hh:G=⋂k:κ (d+1),{t| 0<(p t).coeff k}:=by
   ext t
   simp only[G,SR,Uu]
   exact ⟨λh k=>h k (by omega),λh k hk=>h ⟨k,by omega⟩⟩
  rw[hh]
  exact Ty (λk=>isOpen_lt Ó (hc k))
 have heq:G=XA:=(IsClopen.eq_univ ⟨he▸hC,hG⟩ ⟨a,ha⟩)
 intro t
 have ht:t∈G:=heq.symm▸RX t
 exact ht
lemma oX {p q:ζ[X]} {d:ℕ}
  (hp:p.IsMonicOfDegree d) (hq:q.IsMonicOfDegree d) (t:ζ):
  ((1-t)•p+t•q).IsMonicOfDegree d:=by
 rw[isMonicOfDegree_iff]
 constructor
 ·exact natDegree_add_le_of_degree_le
   ((SO _ _).trans hp.natDegree_eq.le)
   ((SO _ _).trans hq.natDegree_eq.le)
 ·rw[UD,TO,TO]
  have hp':p.coeff d=1:=hp.natDegree_eq▸hp.monic.coeff_natDegree
  have hq':q.coeff d=1:=hq.natDegree_eq▸hq.monic.coeff_natDegree
  simp only[hp',hq',ϔ,Ϥ]
  ring
lemma lO {p q:ζ[X]} {d:ℕ}
    (hp:p.IsMonicOfDegree d) (hq:q.IsMonicOfDegree d)
    (hs:∀t∈Ø (0:ζ) 1,((1-t)•p+t•q).Splits)
    (hr:∀r∈p.roots,r<0) (h0p:0<p.coeff 0) (h0q:0<q.coeff 0):
    ∀r∈q.roots,r<0:=by
  let:VJ (Ø (0:ζ) 1):=Subtype.preconnectedSpace isPreconnected_Icc
  let f:Ø (0:ζ) 1 ->ζ[X]:=λt=>(1-t.val)•p+t.val•q
  have hh:=ow f d
    (λk=>by
      simp only[f,UD,TO,ϔ]
      fun_prop)
    (λt=>(oX hp hq t).monic)
    (λt=>hs t t.property)
    (λt=>(oX hp hq t).natDegree_eq)
    (λt=>by
      simp only[f,UD,TO,ϔ]
      have ht:=t.property
      have hh:0<(1-t.val)*p.coeff 0+t.val*q.coeff 0:=by
        by_cases ht0:t.val=0
        ·simp[ht0,h0p]
        ·exact Tf (ϐ (Ì.mpr ht.2) h0p.le)
            (å (ė ht.1 (Ϲ ht0)) h0q)
      exact hh)
    (a:=⟨0,by simp⟩)
    (by
      simpa only[f,į,ğ,UI,ϧ,hp.natDegree_eq] using
        cs hp.monic (by simpa using hs 0 (by simp)) hr)
  have zX:∀k≤d,0<q.coeff k:=by
    simpa only[f,Ů,UI,ğ,é] using hh ⟨1,by simp⟩
  intro r hrq
  by_contra hnr
  have hn:∀k,0<=q.coeff k:=by
    intro k
    by_cases hk:k<=d
    ·exact (zX k hk).le
    ·rw[Qd (by rw[hq.natDegree_eq];omega)]
  exact (eQ hn h0q (É hnr)).ne'
    ((Ċ hq.ne_zero).mp hrq)
lemma gU {p:ζ[X]} (hp:p≠0) (x r:ζ):
  r∈(p.comp (Ξ+ω x)).roots↔r+x∈p.roots:=by
 rw[Ċ (comp_X_add_C_ne_zero_iff.mpr hp),Ċ hp]
 simp [IsRoot,eval_comp]
lemma rF {p q:ζ[X]} {d:ℕ}
  (hp:p.IsMonicOfDegree d) (hq:q.IsMonicOfDegree d)
  (hs:∀t∈Ø (0:ζ) 1,((1-t)•p+t•q).Splits)
  {x:ζ} (hr:∀r∈p.roots,r<x) (hxq:0<q.eval x):
  ∀r∈q.roots,r<x:=by
 have hp':(p.comp (Ξ+ω x)).IsMonicOfDegree d:=by
  simpa using hp.comp SV (SI x)
 have hq':(q.comp (Ξ+ω x)).IsMonicOfDegree d:=by
  simpa using hq.comp SV (SI x)
 have hrp:∀r∈(p.comp (Ξ+ω x)).roots,r<0:=by
  intro r h
  have hh:=hr (r+x) ((gU hp.ne_zero x r).mp h)
  linarith
 have hps:p.Splits:=by simpa using hs 0 (by simp)
 have hp0:=cs hp'.monic (hps.comp_X_add_C x) hrp 0 (Wp _)
 have hq0:0<(q.comp (Ξ+ω x)).coeff 0:=by
  rw[OF,eval_comp]
  simpa using hxq
 have hsr:∀t∈Ø (0:ζ) 1,
   ((1-t)•p.comp (Ξ+ω x)+t•q.comp (Ξ+ω x)).Splits:=by
  intro t ht
  simpa only[add_comp,smul_comp] using (hs t ht).comp_X_add_C x
 have hh:=lO hp' hq' hsr hrp hp0 hq0
 intro r h
 have hm:r-x∈(q.comp (Ξ+ω x)).roots:=by
  rw[gU hq.ne_zero]
  simpa using h
 have hh':=hh _ hm
 linarith
lemma nR {p:ζ[X]} (hp:p.Monic) (hs:p.Splits)
  {x:ζ} (hr:∀r∈p.roots,r<x):0<p.eval x:=by
 have Es:∀r∈(p.comp (Ξ+ω x)).roots,r<0:=by
  intro r h
  have hh:=hr (r+x) ((gU hp.ne_zero x r).mp h)
  linarith
 have hh:=cs (hp.comp_X_add_C x) (hs.comp_X_add_C x)
  Es 0 (Wp _)
 simpa only[OF,eval_comp,eval_add,eval_X,Ő,é] using hh
lemma tL {ι:Type uι} [σ ι] (p:ι ->ζ[X]) {d:ℕ}
  (hp:∀i,(p i).IsMonicOfDegree d) (w:ι ->ζ) (hw:∑i,w i=1):
  (∑i,w i•p i).IsMonicOfDegree d:=by
 rw[isMonicOfDegree_iff]
 constructor
 ·exact natDegree_sum_le_of_forall_le _ _ (λi _=>
   (SO _ _).trans (hp i).natDegree_eq.le)
 ·simp only[finsetSum_coeff,TO,ϔ]
  have hh:∀i,(p i).coeff d=1:=λi=>(hp i).natDegree_eq▸(hp i).monic.coeff_natDegree
  simpa only[hh,Ϥ] using hw
lemma rB {ι:Type BP} [σ ι] (p:ι ->ζ[X]) {d:ℕ}
  (hp:∀i,(p i).IsMonicOfDegree d) (w:ι ->ζ) (hw:∀i,0<w i)
  (hsum:∑i,w i=1)
  (hs:∀i t,t∈Ø (0:ζ) 1 ->
   ((1-t)•(∑j,w j•p j)+t•p i).Splits)
  {x:ζ} (xp:∀r∈(∑i,w i•p i).roots,r<x):
  ∃i,∀r∈(p i).roots,r<x:=by
 have hne:è ι:=by
  by_contra hn
  have:IsEmpty ι:=Wj.mp hn
  simp at hsum
 let:=hne
 have hm:=tL p hp w hsum
 have yk:(∑i,w i•p i).Splits:=by
  simpa using hs (Classical.arbitrary ι) 0 (by simp)
 have he:=nR hm.monic yk xp
 have hei:∃i,0<(p i).eval x:=by
  by_contra! hh
  have hn:∑i,w i*(p i).eval x<=0:=
   Vw (λi _=>Ns (hw i).le (hh i))
  simp only[Uq,eval_smul,ϔ]at he
  linarith
 obtain ⟨i,hi⟩:=hei
 exact ⟨i,rF hm (hp i) (hs i) xp hi⟩
lemma selection {ι:Type DZ} [σ ι] (p:ι ->ζ[X]) {d:ℕ}
  (hp:∀i,(p i).IsMonicOfDegree d) (w:ι ->ζ) (hw:∀i,0<w i)
  (hsum:∑i,w i=1)
  (hs:∀i t,t∈Ø (0:ζ) 1 ->
   ((1-t)•(∑j,w j•p j)+t•p i).Splits)
  {b:ζ} (xp:∀r∈(∑i,w i•p i).roots,r<=b):
  ∃i,∀r∈(p i).roots,r<=b:=by
 classical
 by_contra! hn
 choose r hr hbr using hn
 have hne:è ι:=by
  by_contra hn
  have:IsEmpty ι:=Wj.mp hn
  simp at hsum
 let:=hne
 have yf:b<ξ.inf' Sy r:=
  (Finset.lt_inf'_iff _).mpr (λi _=>hbr i)
 obtain ⟨x,hbx,FJ⟩:=WT yf
 obtain ⟨i,hi⟩:=rB p hp w hw hsum hs (λa ha=>(xp a ha).trans_lt hbx)
 have hxi:x<r i:=FJ.trans_le (Finset.inf'_le _ (Α i))
 exact (hi (r i) (hr i)).not_gt hxi
end ἀ.ἕ.zv
end ἁ
namespace ἁ
universe uI uD uR uO uO2
open Matrix Polynomial Finset
open scoped MatrixOrder
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {R:Type uR} [ο I] [σ I] [σ D] [ο D] [ϫ R]
lemma tp (j:I):(ξ.toList:ύ I).Perm (j::(ξ.erase j).toList):=by
 apply (List.perm_ext_iff_of_nodup (RO _) (Ua.mpr
  ⟨by simp,RO _⟩)).mpr
 intro i
 simp
 tauto
lemma rL {O:Type uO} [σ O] (j:I) (M:ς D D R)
  (A:I ->ς D D R) (w:O ->R) (B:O ->ς D D R) (hw:∑o,w o=1):
  bA ξ.toList M (Χ A j (∑o,w o•B o))=
   ∑o,w o*bA ξ.toList M (Χ A j (B o)):=by
 have hh:∀A:I ->ς D D R,bA ξ.toList M A=
   bA (j::(ξ.erase j).toList) M A:=by
  intro A
  unfold bA
  rw [rY (tp j)]
 simp only[hh]
 exact mM j _ (by simp) M A w B hw
def aS (A:I ->ς D D R):R[X]:=
 bA ξ.toList ((Ξ:R[X])•(1:ς D D R[X]))
  (λi=>(A i).map ω)
omit [σ I] [σ D] [ο D]in
lemma map_update (A:I ->ς D D R) (j:I) (B:ς D D R):
  (λi=>((Χ A j B) i).map ω)=
   Χ (λi=>(A i).map ω) j (B.map ω):=by
 funext i
 by_cases hi:i=j<;>simp[hi]
lemma rN {O:Type uO2} [σ O] (j:I)
  (A:I ->ς D D R) (w:O ->R) (B:O ->ς D D R) (hw:∑o,w o=1):
  aS (Χ A j (∑o,w o•B o))=
   ∑o,ω (w o)*aS (Χ A j (B o)):=by
 have hm:(∑o,w o•B o).map ω=
   ∑o,ω (w o)•(B o).map ω:=by
  apply Ë
  intro a b
  simp [Ï,Æ,Û]
 simp only[aS,map_update,hm]
 exact rL j _ _ (λo=>ω (w o)) _ (by simpa using Ν ω hw)
lemma jQ (A:I ->ς D D R) (hA:∀i,∃u v,A i=ψ u v):
  aS A=(∑i,A i).charpoly:=by
 unfold aS
 rw [qw _ (RO _)]
 ·rw[Finset.sum_map_toList]
  have he:(∑i,(A i).map ω)=(∑i,A i).map ω:=by
   apply Ë
   intro a b
   simp [Æ,Ï]
  rw[he]
  unfold Matrix.charpoly
  apply Ν Ϩ
  apply Ë
  intro a b
  by_cases hab:a=b<;>simp[VY,Û,Ï,hab]
 ·intro i _
  obtain ⟨u,v,h⟩:=hA i
  refine ⟨λa=>ω (u a),λa=>ω (v a),?_⟩
  rw [h]
  apply Ë
  intro a b
  simp [ψ,Ï]
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uO
open Matrix Polynomial Finset
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {O:Type uO} [ο I] [σ I] [σ D] [ο D] [σ O]
lemma jd (j:I) (A:I ->ς D D ζ) (w:O ->ζ)
  (B:O ->ς D D ζ) (hw:∑o,w o=1):
  aS (Χ A j (∑o,w o•B o))=
   ∑o,w o•aS (Χ A j (B o)):=by
 simpa only[Polynomial.smul_eq_C_mul] using rN j A w B hw
lemma kU (s:ν I) (A:I ->ς D D ζ)
  (w:I ->O ->ζ) (u v:I ->O ->D ->ζ) (hw:∀i,∑o,w i o=1)
  (hA:∀i∈s,A i=∑o,w i o•ψ (u i o) (v i o))
  (yN:∀i,i∉s ->∃a b,A i=ψ a b):
  (aS A).IsMonicOfDegree (Λ D):=by
 induction s using ŷ generalizing A with
 | empty=>
  rw[jQ A (λi=>yN i (by simp))]
  exact ⟨Matrix.charpoly_natDegree_eq_dim _,Uf _⟩
 | @insert j s hj ih=>
  let B:O ->ς D D ζ:=λo=>ψ (u j o) (v j o)
  have hAj:A j=∑o,w j o•B o:=hA j (by simp)
  have he:aS A=∑o,w j o•aS (Χ A j (B o)):=by
   rw[<-jd j A (w j) B (hw j)]
   congr 1
   rw [<-hAj]
   simp
  rw[he]
  apply zv.tL _ _ (w j) (hw j)
  intro o
  apply ih
  ·intro i hi
   rw [Ϧ (show i≠j from λhe=>hj (he▸hi))]
   exact hA i (Ż hi)
  ·intro i hi
   by_cases hij:i=j
   ·subst i
    exact ⟨u j o,v j o,by simp[B]⟩
   ·rw[Ϧ hij]
    exact yN i (by simp[hij,hi])
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uR uS
open Matrix Polynomial Finset
open scoped MatrixOrder ComplexOrder
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {R:Type uR} [ο I] [σ I] [σ D] [ο D] [ϫ R]
def fh (A:I ->ς D D R):χ (õ I) R:=
 dW (λo=>o.elim 1 A)
omit [ο I]in
lemma lh (A:I ->ς D D R):
  bQ (fh A)=bt ((Ξ:R[X])•(1:ς D D R[X]))
   (λi=>(A i).map ω):=by
 let N:ς D D (χ (õ I) R):=λa b=>
  ∑i:õ I,Ω i*Ζ ((i.elim (1:ς D D R) A) a b)
 change bQ N.det=_
 unfold bt
 rw [(bQ (I:=I) (R:=R)).map_det N]
 apply Ν Ϩ
 apply Ë
 intro a b
 change bQ (∑i:õ I,Ω i*Ζ ((i.elim 1 A) a b))=_
 simp only[Vh,Wq]
 simp only[Ŀ,Æ,Ï,Û,ϔ,ä]
 by_cases h:a=b<;>simp[Tr,h]
lemma jc (A:I ->ς D D R):aS A=
  fB (aQ ((ξ.toList:ύ I).map some) (fh A)):=by
 rw[<-lV,ku,lh]
 rfl
omit [ο I]in
lemma tQ {S:Type uS} [ϫ S] (f:R→+*S) (A:I ->ς D D R):
  (fh A).map f=fh (λi=>(A i).map f):=by
 unfold fh
 rw [tG]
 congr 1
 funext i
 cases i with
 | none=>simp
 | some i=>rfl
omit [ο I]in
lemma qG (A:I ->ς D D ζ) (hA:∀i,(A i).PosSemidef):
  bD (fh A):=by
 unfold bD
 rw [tQ]
 apply eU
 ·intro i
  cases i with
  | none=>exact Pr
  | some i=>exact fe (hA i)
 ·rw[Vh]
  simpa only[Wq] using (Ř.add_posSemidef
   (ă ξ (λi _=>fe (hA i))))
lemma rM (A:I ->ς D D ζ) (hA:∀i,(A i).PosSemidef):
  (aS A).Splits:=by
 by_cases h0:aS A=0
 ·rw[h0];simp
 apply eg
 rw [jc,<-pX,<-iq]
 have hs:Stable (aQ ((ξ.toList:ύ I).map some)
   ((fh A).map (ϴ ζ ℂ))):=by
  rw[jU]
  exact (qG A hA).eL _
 rw[jK]
 apply hs.nd _ (by simp) Ϝ
 rw [<-jK,iq,pX,<-jc]
 exact Polynomial.map_ne_zero h0
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uO
open Matrix Polynomial Finset
open scoped MatrixOrder
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {O:Type uO} [ο I] [σ I] [σ D] [ο D] [σ O]
omit [ο D]in
lemma cH (v:D ->ζ):(ψ v v).PosSemidef:=by
 simpa using œ v
lemma qx (j:I) (A:I ->ς D D ζ) (B:ς D D ζ) (t:ζ):
  (1-t)•aS A+t•aS (Χ A j B)=
   aS (Χ A j ((1-t)•A j+t•B)):=by
 have hh:=jd (O:=Ϟ) j A (λb=>if b then t else 1-t)
  (λb=>if b then B else A j) (by simp)
 have hm:(∑b:Ϟ,(if b then t else 1-t)•(if b then B else A j))=
   (1-t)•A j+t•B:=by
  rw[PM]
  simp only[ĸ,↓ŋ]
  exact Į _ _
 rw[hm,PM]at hh
 simp only[ĸ,↓ŋ]at hh
 rw [Qp]at hh
 rw [hh]
 exact Į _ _
omit [σ I]in
omit [ο D]in
lemma px (s:ν I) (A:I ->ς D D ζ)
  (w:I ->O ->ζ) (v:I ->O ->D ->ζ) (hw:∀i o,0<=w i o)
  (hA:∀i∈s,A i=∑o,w i o•ψ (v i o) (v i o))
  (yN:∀i,i∉s ->∃o,A i=ψ (v i o) (v i o)):
  ∀i,(A i).PosSemidef:=by
 intro i
 by_cases hi:i∈s
 ·rw[hA i hi]
  exact ă _ (λo _=>(cH _).smul (hw i o))
 ·obtain ⟨o,ho⟩:=yN i hi
  rw [ho]
  exact cH _
lemma ko (s:ν I) (A:I ->ς D D ζ)
  (w:I ->O ->ζ) (v:I ->O ->D ->ζ) (hw:∀i o,0<w i o)
  (hsum:∀i,∑o,w i o=1)
  (hA:∀i∈s,A i=∑o,w i o•ψ (v i o) (v i o))
  (yN:∀i,i∉s ->∃o,A i=ψ (v i o) (v i o))
  {b:ζ} (xp:∀r∈(aS A).roots,r<=b):
  ∃f:I ->O,∀r∈(∑i,ψ (v i (f i)) (v i (f i))).charpoly.roots,r<=b:=by
 induction s using ŷ generalizing A with
 | empty=>
  have hh:∀i,∃o,A i=ψ (v i o) (v i o):=λi=>yN i (by simp)
  choose f hf using hh
  refine ⟨f,?_⟩
  have yW:∀i,∃a c,A i=ψ a c:=λi=>⟨_,_,hf i⟩
  rw [jQ A yW]at xp
  simpa only[hf] using xp
 | @insert j s hj ih=>
  let B:O ->ς D D ζ:=λo=>ψ (v j o) (v j o)
  let child:O ->I ->ς D D ζ:=λo=>Χ A j (B o)
  have BA:∀o i,i∈s ->child o i=∑a,w i a•ψ (v i a) (v i a):=by
   intro o i hi
   dsimp only[child]
   rw [Ϧ (show i≠j from λhe=>hj (he▸hi))]
   exact hA i (Ż hi)
  have zy:∀o i,i∉s ->∃a,child o i=ψ (v i a) (v i a):=by
   intro o i hi
   by_cases hij:i=j
   ·subst i;exact ⟨o,by simp[child,B]⟩
   ·dsimp only[child]
    rw [Ϧ hij]
    exact yN i (by simp[hij,hi])
  have Ir:∀o,(aS (child o)).IsMonicOfDegree (Λ D):=by
   intro o
   apply kU s _ w v v hsum (BA o)
   intro i hi
   obtain ⟨a,ha⟩:=zy o i hi
   exact ⟨_,_,ha⟩
  have AK:(∑o,w j o•aS (child o))=aS A:=by
   rw[<-jd j A (w j) B (hsum j),<-hA j (by simp)]
   simp
  have Gi:=px (ϝ j s) A w v (λi o=>(hw i o).le) hA yN
  have yk:∀o t,t∈Ø (0:ζ) 1 ->
    ((1-t)•(∑a,w j a•aS (child a))+t•aS (child o)).Splits:=by
   intro o t ht
   rw [AK,qx]
   apply rM
   intro i
   by_cases hij:i=j
   ·subst i
    simp only[ļ]
    exact ((Gi j).smul (Ì.mpr ht.2)).add ((cH _).smul ht.1)
   ·rw[Ϧ hij]
    exact Gi i
  obtain ⟨o,ho⟩:=zv.selection (λo=>aS (child o)) Ir (w j) (hw j) (hsum j)
   yk (by simpa only[AK] using xp)
  exact ih (child o) (BA o) (zy o) ho
lemma rR (w:I ->O ->ζ) (v:I ->O ->D ->ζ)
  (hw:∀i o,0<w i o) (hsum:∀i,∑o,w i o=1)
  {b:ζ} (xp:∀r∈(aS (λi=>∑o,w i o•ψ (v i o) (v i o))).roots,r<=b):
  ∃f:I ->O,∀r∈(∑i,ψ (v i (f i)) (v i (f i))).charpoly.roots,r<=b:=
 ko ξ _ w v hw hsum (by intros;rfl) (by simp) xp
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uR uS
open Matrix Polynomial Finset
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {R:Type uR} {S:Type uS} [ο I] [σ I] [σ D] [ο D]
 [ϫ R] [ϫ S]
omit [ο I]in
lemma uf (f:R→+*S) (M:ς D D R) (A:I ->ς D D R):
  (bt M A).map f=bt (M.map f) (λi=>(A i).map f):=by
 unfold bt
 rw [(Rh f).map_det]
 apply Ν Ϩ
 apply Ë
 intro a b
 simp [Ï,Ŀ,Æ,Û]
omit [ο I] [σ I]in
lemma eval_zero_map (f:R→+*S) (p:χ I R):
  Τ (λ_=>0) (p.map f)=f (Τ (λ_=>0) p):=by
 induction p using Î with
 | C r=>simp
 | add p q hp hq=>simp[]
 | mul_X p k hp=>simp
omit [ο I]in
lemma uX (f:R→+*S) (xt:ύ I) (M:ς D D R) (A:I ->ς D D R):
  f (bA xt M A)=bA xt (M.map f) (λi=>(A i).map f):=by
 unfold bA
 rw [<-eval_zero_map,<-iq,uf]
omit [ο I]in
lemma tM (A:I ->ς D D R) (x:R):
  (aS A).eval x=bA ξ.toList (x•(1:ς D D R)) A:=by
 unfold aS
 change NN x (bA _ _ _)=_
 rw [uX]
 congr 1
 ·apply Ë
  intro a b
  by_cases h:a=b<;>simp[Ï,Û,h]
 ·funext i
  apply Ë
  intro a b
  simp [Ï]
def translate (x:R):χ I R→+*χ I R:=
 NC Ζ (λi=>Ω i+Ζ x)
omit [σ I] [σ D] [ο D] [ο I]in
@[simp] lemma vO (x r:R):translate (I:=I) x (Ζ r)=Ζ r:=by
 simp[translate]
omit [σ I] [σ D] [ο D] [ο I]in
@[simp] lemma sh (x:R) (i:I):translate x (Ω i)=
  Ω i+Ζ x:=by
 simp[translate]
omit [σ I] [σ D] [ο D]in
lemma ro (x:R) (i:I) (p:χ I R):
  translate x (ό i p)=ό i (translate x p):=by
 induction p using Î with
 | C r=>simp[translate]
 | add p q hp hq=>simpa only[Ĉ] using Ň (·+·) hp hq
 | mul_X p k hp=>
  by_cases hk:k=i
  ·subst k
   simp only[Ŗ,Ĉ,ä,MvPolynomial.pderiv_X_self,
    Ϥ,hp]
   simp[translate]
  ·simp only[Ŗ,ä,MvPolynomial.pderiv_X_of_ne hk,
    Í,ϧ,hp]
   simp[translate,hk]
omit [σ I] [σ D] [ο D]in
lemma my (x:R) (xt:ύ I) (p:χ I R):
  translate x (aQ xt p)=aQ xt (translate x p):=by
 induction xt generalizing p with
 | nil=>rfl
 | cons i xt ih=>simp only[cJ,ih,Ù,ro]
omit [σ I] [σ D] [ο D]in
omit [ο I]in
lemma oC (x:R) (p:χ I R):
  Τ (λ_=>0) (translate x p)=Τ (λ_=>x) p:=by
 induction p using Î with
 | C r=>simp[translate]
 | add p q hp hq=>simpa only[Ĉ] using Ň (·+·) hp hq
 | mul_X p k hp=>simpa only[ä,sh,
   MvPolynomial.eval_add,UR,RQ,é] using Ν (·*x) hp
omit [σ D] [ο D]in
omit [ο I]in
lemma mX (a:I ->R) (x:R):
  translate x (∑i,Ω i*Ζ (a i))=
   (∑i,Ω i*Ζ (a i))+Ζ x*Ζ (∑i,a i):=by
 simp only[À,ä,sh,vO,ű,Á]
 rw [<-ϙ,<-À]
omit [ο I]in
lemma rn (A:I ->ς D D R) (hsum:∑i,A i=1) (x:R):
  translate x (dW A)=bt (x•(1:ς D D R)) A:=by
 let N:ς D D (χ I R):=λa b=>∑i,Ω i*Ζ (A i a b)
 change translate x N.det=_
 rw [(translate x).map_det]
 unfold bt
 apply Ν Ϩ
 apply Ë
 intro a b
 change translate x (∑i,Ω i*Ζ (A i a b))=_
 rw [mX]
 have hab:=Ν (λM:ς D D R=>M a b) hsum
 simp only[Æ]at hab
 rw [hab]
 simp only[Ŀ,Ï,Æ,Û,ϔ,ä]
 exact Į _ _
lemma kV (A:I ->ς D D R) (hsum:∑i,A i=1) (x:R):
  (aS A).eval x=Τ (λ_=>x) (aQ ξ.toList (dW A)):=by
 rw[tM,bA,<-rn A hsum x,<-my,oC]
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uO
open Matrix Polynomial Finset
open scoped MatrixOrder
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} {O:Type uO} [ο I] [σ I] [σ D] [ο D] [σ O]
lemma mN (A:I ->ς D D ζ) (hA:∀i,(A i).PosSemidef)
  (hsum:∑i,A i=1) {ε:ζ} (hε:0<ε) (htr:∀i,(A i).trace<=ε):
  ∀r∈(aS A).roots,r<=(1+Μ ε)^2:=by
 intro r hr
 by_contra! hlt
 have hp:=sI A hA hsum hε htr (λ_=>r-(1+Μ ε)^2)
  (λ_=>Ì.mpr hlt.le)
 have he:(λ_:I=>(1+Μ ε)^2)+(λ_=>r-(1+Μ ε)^2)=(λ_=>r):=by
  funext i
  simp only[RV]
  ring
 rw[he]at hp
 have hev:=(Ċ (by intro h;simp[h]at hr)).mp hr
 have hd:bF ξ.toList (dW A)=aQ ξ.toList (dW A):=
  (jU _ _).symm
 rw[hd,<-kV A hsum r,hev]at hp
 exact Tz _ hp
lemma pF {A:ς D D ζ} (hA:A.IsHermitian) {b:ζ}
  (hr:∀r∈A.charpoly.roots,r<=b):A<=b•(1:ς D D ζ):=by
 have hh:A<=ϴ ζ (ς D D ζ) b:=by
  apply le_algebraMap_of_spectrum_le (ha:=Matrix.isHermitian_iff_isSelfAdjoint.mp hA)
  intro r hr'
  exact hr r ((Ċ (Uf A).ne_zero).mpr
   (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hr'))
 simpa only[Algebra.algebraMap_eq_smul_one] using hh
lemma ux (w:I ->O ->ζ) (v:I ->O ->D ->ζ)
  (hw:∀i o,0<w i o) (Cd:∀i,∑o,w i o=1)
  (AN:∑i,∑o,w i o•ψ (v i o) (v i o)=1)
  {ε:ζ} (hε:0<ε)
  (yH:∀i,(∑o,w i o•ψ (v i o) (v i o)).trace<=ε):
  ∃f:I ->O,(∑i,ψ (v i (f i)) (v i (f i)))<=
   (1+Μ ε)^2•(1:ς D D ζ):=by
 have hA:∀i,(∑o,w i o•ψ (v i o) (v i o)).PosSemidef:=
  λi=>ă _ (λo _=>(cH _).smul (hw i o).le)
 obtain ⟨f,hf⟩:=rR w v hw Cd (mN _ hA AN hε yH)
 exact ⟨f,pF (ă _ (λi _=>cH _)).isHermitian hf⟩
end ἀ.ἕ
end ἁ
namespace ἁ
universe uD
open Matrix Finset
open scoped MatrixOrder
namespace ἀ.ἕ
variable {D:Type uD} [σ D] [ο D]
omit [σ D] [ο D]in
lemma qn (c:ζ) (v:D ->ζ):
  ψ (c•v) (c•v)=c^2•ψ v v:=by
 apply Ë
 intro a b
 simp [ψ,Û,Xb]
 ring
omit [ο D]in
lemma pg (M:ς D D ζ):
  ∑d,ψ (λa=>M a d) (λa=>M a d)=M*Mᵀ:=by
 apply Ë
 intro a b
 simp [Æ,Matrix.mul_apply,ψ,Matrix.transpose_apply]
omit [ο D]in
lemma nm (v:D ->ζ):0<=(ψ v v).trace:=by
 exact (cH v).trace_nonneg
lemma mU (R:ς D D ζ) (hR:R.PosSemidef) {ε:ζ} (hε:0<ε):
  ∃N:ℕ,∃u:κ N×D ->D ->ζ,
   (∑p,ψ (u p) (u p))=R∧
   ∀p,(ψ (u p) (u p)).trace<=ε:=by
 let S:=Η R
 have hS:S.IsHermitian:=(ą R).posSemidef.isHermitian
 have hsum:(∑d,ψ (λa=>S a d) (λa=>S a d))=R:=by
  rw[pg]
  have ht:Sᵀ=S:=by simpa only[Nq] using hS.eq
  rw [ht]
  exact ĺ R hR.nonneg
 have htr:∀d,(ψ (λa=>S a d) (λa=>S a d)).trace<=R.trace:=by
  intro d
  rw [<-hsum,VZ]
  exact Rw (λe _=>nm (λa=>S a e)) (Α d)
 obtain ⟨N,hN⟩:=exists_nat_gt (ϑ 0 (R.trace/ε))
 have DX:0<(N:ζ):=(ϰ _ _).trans_lt hN
 have IT:R.trace/(N:ζ)<=ε:=by
  have hh:R.trace/ε<=N:=(û _ _).trans hN.le
  apply (ϩ DX).mpr
  simpa only[ϣ] using (ϩ hε).mp hh
 let c:ζ:=Μ (1/(N:ζ))
 have hc:c^2=1/(N:ζ):=ò (by positivity)
 let u:κ N×D ->D ->ζ:=λp=>c•(λa=>S a p.2)
 refine ⟨N,u,?_,?_⟩
 ·simp only[u,qn,hc,Pq,<-Ł,hsum]
  simp only[Ç,á,ß]
  rw [<-Nat.cast_smul_eq_nsmul ζ,č]
  simp [DX.ne']
 ·intro p
  simp only[u,qn,hc,ń,ϔ]
  calc
   (1/(N:ζ))*(ψ (λa=>S a p.2) (λa=>S a p.2)).trace
    <=(1/(N:ζ))*R.trace:=Β (htr p.2) (by positivity)
   _=R.trace/(N:ζ):=by ring
   _<=ε:=IT
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD
open Matrix Finset
open scoped MatrixOrder
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} [σ I] [σ D] [ο D]
lemma os (v:I ->Ϟ ->D ->ζ) {ε:ζ} (hε:0<ε)
  (AN:(∑i,∑b:Ϟ,(1/2:ζ)•ψ (v i b) (v i b))<=1)
  (yH:∀i,(∑b:Ϟ,(1/2:ζ)•ψ (v i b) (v i b)).trace<=ε):
  ∃f:I ->Ϟ,(∑i,ψ (v i (f i)) (v i (f i)))<=
   (∑i,∑b:Ϟ,(1/2:ζ)•ψ (v i b) (v i b))+
   (2*Μ ε+ε)•(1:ς D D ζ):=by
 classical
 let M:=∑i,∑b:Ϟ,(1/2:ζ)•ψ (v i b) (v i b)
 have hR:(1-M).PosSemidef:=(Ì.mpr AN).posSemidef
 obtain ⟨N,u,hu,HU⟩:=mU (1-M) hR hε
 let V:I⊕(κ N×D) ->Ϟ ->D ->ζ:=ĭ v (λp _=>u p)
 have Cd:∀i:I⊕(κ N×D),∑_b:Ϟ,(1/2:ζ)=1:=by
  intro i
  norm_num [PM]
 have Dq (p:κ N×D):
   (∑b:Ϟ,(1/2:ζ)•ψ (V (.inr p) b) (V (.inr p) b))=
    ψ (u p) (u p):=by
  simp only[V,RZ,PM,<-VK]
  norm_num
 have GG:(∑i,∑b:Ϟ,(1/2:ζ)•ψ (V i b) (V i b))=1:=by
  rw[ſ]
  simp only[Dq,V,RY]
  change M+(∑p,ψ (u p) (u p))=1
  rw [hu]
  abel
 have Er:∀i,(∑b:Ϟ,(1/2:ζ)•ψ (V i b) (V i b)).trace<=ε:=by
  intro i
  cases i with
  | inl i=>exact yH i
  | inr p=>rw[Dq];exact HU p
 obtain ⟨f,hf⟩:=ux (λ_ _=>(1/2:ζ)) V (by intros;norm_num) Cd GG hε Er
 rw [ſ]at hf
 simp only[V,RY,RZ]at hf
 rw [hu]at hf
 refine ⟨λi=>f (.inl i),?_⟩
 change (∑i,ψ (v i (f (.inl i))) (v i (f (.inl i))))<=
  M+(2*Μ ε+ε)•(1:ς D D ζ)
 have hβ:(1+Μ ε)^2=1+(2*Μ ε+ε):=by
  nlinarith[ò hε.le]
 have he:(1+Μ ε)^2•(1:ς D D ζ)=
   (M+(2*Μ ε+ε)•(1:ς D D ζ))+(1-M):=by
  rw[hβ,VK,ğ]
  abel
 rw[he]at hf
 exact (add_le_add_iff_right (1-M)).mp hf
end ἀ.ἕ
end ἁ
namespace ἁ
universe uD uO uI uI2
open Matrix Finset
open scoped MatrixOrder
namespace ἀ.ἕ
variable {D:Type uD} {O:Type uO} [σ D] [ο D] [σ O] [ο O]
lemma oa (A:O ->ς D D ζ) (hA:∀o,0<=A o):
  0<=Ē A:=by
 let S:O ->ς D D ζ:=λo=>Η (A o)
 have hf:∀o,(S o)ᴴ*S o=A o:=by
  intro o
  rw [(ą (A o)).posSemidef.isHermitian.eq]
  exact ĺ (A o) (hA o)
 have he:(Ē S)ᴴ*Ē S=Ē A:=by
  rw[Matrix.blockDiagonal_conjTranspose,<-Matrix.blockDiagonal_mul]
  simp only[hf]
 rw[<-he]
 exact (My _).nonneg
lemma pP (A B:O ->ς D D ζ) (h:∀o,A o<=B o):
  Ē A<=Ē B:=by
 apply Ì.mp
 rw [<-Matrix.blockDiagonal_sub]
 exact oa _ (λo=>Ì.mpr (h o))
omit [σ D] [ο D] [σ O] [ο O]in
lemma ue {A B:ς (D×O) (D×O) ζ} (h:A<=B) (o:O):
  OC A o<=OC B o:=by
 have hh:=(Ì.mpr h).posSemidef.submatrix (λd:D=>(d,o))
 change (OC (B-A) o).PosSemidef at hh
 simpa only[Matrix.blockDiag_sub,VH,Ì] using hh.nonneg
omit [σ O] [ο O] [σ D] [ο D]in
lemma vr {I:Type uI} (s:ν I) (A:I ->ς (D×O) (D×O) ζ) (o:O):
  OC (∑i∈s,A i) o=∑i∈s,OC (A i) o:=by
 ext a b
 simp [TL,Æ]
omit [σ D] [ο D]in
def bW (v:D ->ζ) (b:Ϟ):D×Ϟ ->ζ:=
 λp=>if p.2=b then v p.1 else 0
omit [ο D]in
lemma sb (v:D ->ζ) (b:Ϟ):
  (ψ (bW v b) (bW v b)).trace=(ψ v v).trace:=by
 cases b<;>simp[Xr,Matrix.diag,ψ,bW,Pq]
omit [σ D] [ο D]in
lemma tg (v:D ->ζ):
  (∑b:Ϟ,(1/2:ζ)•ψ (bW v b) (bW v b))=
   Ē (λ_:Ϟ=>(1/2:ζ)•ψ v v):=by
 ext ⟨a,c⟩ ⟨d,b⟩
 cases c<;>cases b<;>
  simp[ψ,bW,So]
omit [σ D] [ο D]in
lemma nZ (v:D ->ζ) (b c:Ϟ):
  OC (ψ (bW v b) (bW v b)) c=
   if b=c then ψ v v else 0:=by
 cases b<;>cases c<;>ext a d<;>
  simp[TL,ψ,bW]
omit [σ O] [ο O] [σ D] [ο D]in
lemma qZ {I:Type uI2} (s:ν I) (A:I ->O ->ς D D ζ) [ο O]:
  Ē (λo=>∑i∈s,A i o)=∑i∈s,Ē (A i):=by
 ext ⟨a,b⟩ ⟨c,d⟩
 by_cases h:b=d<;>simp[So,h,Æ]
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD
open Matrix Finset
open scoped MatrixOrder
namespace ἀ.ἕ
variable {I:Type uI} {D:Type uD} [σ I] [ο I] [σ D] [ο D]
omit [ο I]in
lemma sE (w:I ->D ->ζ) {ε:ζ} (hε:0<ε)
  (AN:(∑i,ψ (w i) (w i))<=(2:ζ)•(1:ς D D ζ))
  (yH:∀i,(ψ (w i) (w i)).trace<=ε):
  ∃A:ν I,
   (1/2:ζ)•(∑i,ψ (w i) (w i)) -
    (2*Μ ε+ε)•(1:ς D D ζ)<=∑i∈A,ψ (w i) (w i)∧
   (∑i∈A,ψ (w i) (w i))<=
    (1/2:ζ)•(∑i,ψ (w i) (w i))+
    (2*Μ ε+ε)•(1:ς D D ζ):=by
 let zV:=∑i,ψ (w i) (w i)
 let τ:=2*Μ ε+ε
 have zN:(1/2:ζ)•zV<=(1:ς D D ζ):=by
  have hh:=MS AN (by norm_num:(0:ζ)<=1/2)
  simpa only[č,show (1/2:ζ)*2=1 by norm_num,ğ] using hh
 have AK:(∑i,∑b:Ϟ,(1/2:ζ)•ψ (bW (w i) b) (bW (w i) b))=
   Ē (λ_:Ϟ=>(1/2:ζ)•zV):=by
  simp_rw[tg]
  rw [<-qZ]
  simp only[zV,Ł]
 have Gw:(∑i,∑b:Ϟ,(1/2:ζ)•ψ (bW (w i) b) (bW (w i) b))<=1:=by
  rw[AK]
  simpa only[Matrix.blockDiagonal_one] using pP
   (λ_:Ϟ=>(1/2:ζ)•zV) (1:Ϟ ->ς D D ζ) (λ_=>zN)
 have ED:∀i,(∑b:Ϟ,(1/2:ζ)•ψ (bW (w i) b) (bW (w i) b)).trace<=ε:=by
  intro i
  rw [PM,Matrix.trace_add]
  simp only[ń,ϔ,sb]
  linarith [yH i]
 obtain ⟨f,hf⟩:=os (λi b=>bW (w i) b) hε Gw ED
 rw [AK]at hf
 have hb (b:Ϟ):(∑i,if f i=b then ψ (w i) (w i)else 0)<=
   (1/2:ζ)•zV+τ•(1:ς D D ζ):=by
  have hh:=ue hf b
  simpa only[vr,nZ,Matrix.blockDiag_add,RV,
   Matrix.blockDiag_blockDiagonal,Matrix.blockDiag_smul,Xb,Matrix.blockDiag_one,Pi.one_apply] using hh
 let A:ν I:=ξ.filter (λi=>f i=Ϛ)
 have hA:(∑i∈A,ψ (w i) (w i))=
   ∑i,if f i=Ϛ then ψ (w i) (w i)else 0:=by
  simp only[A,Ã]
 have hcomp:(∑i,if f i=Ϛ then ψ (w i) (w i)else 0)+
   (∑i,if f i=ö then ψ (w i) (w i)else 0)=zV:=by
  rw[<-Á]
  apply Ρ rfl
  intro i _
  cases f i<;>simp
 refine ⟨A,?_,?_⟩
 ·rw[hA]
  have hh:=hb ö
  rw [Į ((1/2:ζ)•zV),<-VT]at hh
  have he:(∑i,if f i=ö then ψ (w i) (w i)else 0) -
    (1/2:ζ)•zV=(1/2:ζ)•zV -(∑i,if f i=Ϛ then ψ (w i) (w i)else 0):=by
   have hc:(∑i,if f i=ö then ψ (w i) (w i)else 0)=
     zV-(∑i,if f i=Ϛ then ψ (w i) (w i)else 0):=by
    rw[<-hcomp];abel
   rw[hc]
   module
  rw[he]at hh
  exact (sub_le_comm.mp hh)
 ·rw[hA]
  exact hb Ϛ
end ἀ.ἕ
end ἁ
namespace ἁ
universe uI uD uE
open Matrix Finset
open scoped MatrixOrder
namespace ἀ
variable {I:Type uI} {D:Type uD} {E:Type uE} [σ I] [σ D] [σ E]
 [ο I] [ο D] [ο E]
omit [σ I] [ο I] [ο D] [σ E] [ο E]in
lemma dc (v:I ->D ->ζ) (A:ν I) (x:D ->ζ):
  bn (∑i∈A,ψ (v i) (v i)) x=∑i∈A,(x⬝ᵥ v i)^2:=by
 simp only[bn,Sz,QN]
 apply Ρ rfl
 intro i _
 rw [Se,Ĕ,È (v i) x]
 simp [ġ]
omit [σ I] [ο I] [ο D] [ο E]in
lemma cB (a x:D ->ζ) (b y:E ->ζ):
  (ĭ a b)⬝ᵥ (ĭ x y)=a⬝ᵥ x+b⬝ᵥ y:=by
 simp[Ī,ſ]
omit [ο I]in
lemma qa (a:I ->D ->ζ) (z:I ->E ->ζ) {ε:ζ}
  (hε:0<ε)
  (ha:∀x:D ->ζ,(∑i,(x⬝ᵥ a i)^2)<=x⬝ᵥ x)
  (hz:∀y:E ->ζ,(∑i,(y⬝ᵥ z i)^2)=y⬝ᵥ y)
  (yH:∀i,a i⬝ᵥ a i+z i⬝ᵥ z i<=ε):
  ∃A:ν I,
   (∀x:D ->ζ,(∑i∈A,(x⬝ᵥ a i)^2)<=
    (1/2:ζ)*(∑i,(x⬝ᵥ a i)^2)+(2*Μ ε+ε)*(x⬝ᵥ x))∧
   (∀y:E ->ζ,(1/2-(2*Μ ε+ε))*(y⬝ᵥ y)<=
    ∑i∈A,(y⬝ᵥ z i)^2):=by
 let w:I ->D⊕E ->ζ:=λi=>ĭ (a i) (z i)
 let C:ς (D⊕E) (D⊕E) ζ:=∑i,ψ (w i) (w i)
 have hC:C.PosSemidef:=ă _ (λi _=>by
  simpa only[Ñ] using œ (w i))
 have ID:C<=(2:ζ)•(1:ς (D⊕E) (D⊕E) ζ):=by
  apply ŧ.mpr
  apply LX
   ((Pr.smul (by norm_num:(0:ζ)<=2)).isHermitian.sub hC.isHermitian)
  intro v
  have hv:v=ĭ (λi=>v (.inl i)) (λj=>v (.inr j)):=by ext i;cases i<;>rfl
  rw [show ĳ v=v by rfl]
  change 0<=bn ((2:ζ)•(1:ς (D⊕E) (D⊕E) ζ)-C) v
  rw [og,fc]
  have hc:bn C v=∑i,(v⬝ᵥ w i)^2:=dc w ξ v
  rw [hc]
  have FU:=Ο (s:=ξ) (λi (_:i∈(ξ:ν I))=>
   show (v⬝ᵥ w i)^2<=2*((λj=>v (.inl j))⬝ᵥ a i)^2+
     2*((λj=>v (.inr j))⬝ᵥ z i)^2 by
    rw[hv]
    simp only[w,cB,RY,RZ]
    nlinarith [ϯ (((λj=>v (.inl j))⬝ᵥ a i)-((λj=>v (.inr j))⬝ᵥ z i))])
  rw[Á,<-ϙ,<-ϙ,hz]at FU
  have hh:=ha (λj=>v (.inl j))
  have hn:bn (1:ς (D⊕E) (D⊕E) ζ) v=
    ((λj=>v (.inl j))⬝ᵥ (λj=>v (.inl j)))+
    ((λj=>v (.inr j))⬝ᵥ (λj=>v (.inr j))):=by
   rw[bn,Ć,hv,cB]
   rfl
  rw[hn]
  linarith
 have Ec:∀i,(ψ (w i) (w i)).trace<=ε:=by
  intro i
  simpa only[SD,w,cB] using yH i
 obtain ⟨A,hlo,hhi⟩:=ἕ.sE w hε ID Ec
 have heq (x:D ->ζ) (y:E ->ζ):
   bn (1:ς (D⊕E) (D⊕E) ζ) (ĭ x y)=x⬝ᵥ x+y⬝ᵥ y:=by
  rw[bn,Ć,cB]
 refine ⟨A,?_,?_⟩
 ·intro x
  have hh:=pu hhi (ĭ x (0:E ->ζ))
  simp only[oh,fc,dc,heq,w,cB,WG,ϧ]at hh
  exact hh
 ·intro y
  have hh:=pu hlo (ĭ (0:D ->ζ) y)
  simp only[og,fc,dc,heq,w,cB,WG,é,hz]at hh
  nlinarith
end ἀ
end ἁ
namespace ἁ
universe uι uE uT uI uE2 uE3 uV uE4 uV2 uW
open Matrix Finset
open scoped BigOperators MatrixOrder Matrix.Norms.Elementwise
namespace ἀ
section Determinant
variable {ι:Type uι} [σ ι] [ο ι]
lemma iI (M:ς ι ι ζ):
  ū (λt:ζ=>(1+t•M).det) M.trace 0:=by
 let p:Ě ζ:=
  (Ϩ (1+(Ξ:Ě ζ)•M.map ω)).divX.divX
 have hp:=p.hasDerivAt (0:ζ)
 have hid:=Vc (0:ζ)
 have h:=((Tx (0:ζ) (1:ζ)).add
  (hid.const_mul M.trace)).add (hp.mul (hid.pow 2))
 have heq:(λt:ζ=>(1+t•M).det)=
   (λt:ζ=>1+M.trace*t+p.eval t*t^2):=by
  funext t
  exact Matrix.det_one_add_smul t M
 rw[heq]
 simpa using! h
lemma ld (A B:ς ι ι ζ) (hA:ì A):
  ū (λt:ζ=>(A+t•B).det)
   (A.det*(A⁻¹*B).trace) 0:=by
 have hmul:A*A⁻¹=1:=ķ A
  ((ø A).mp hA)
 have heq (t:ζ):A+t•B=A*(1+t•(A⁻¹*B)):=by
  simp[Ŏ,<-ϡ,hmul]
 have ET:(λt:ζ=>(A+t•B).det)=
   (λt:ζ=>A.det*(1+t•(A⁻¹*B)).det):=by
  funext t
  rw [heq,QD]
 rw[ET]
 exact (iI (A⁻¹*B)).const_mul A.det
lemma fj:QA ζ (Ϩ:ς ι ι ζ ->ζ):=by
 classical
 change QA ζ (λM:ς ι ι ζ=>M.det)
 simp_rw [Matrix.det_apply]
 fun_prop
lemma rS (A B:ς ι ι ζ) (hA:ì A):
  Đ ζ Ϩ A B=A.det*(A⁻¹*B).trace:=by
 have hc:ū (λt:ζ=>A+t•B) B 0:=by
  simpa using! (Tx (0:ζ) A).add
   ((Vc (0:ζ)).smul_const B)
 have hd:SN Ϩ (Đ ζ Ϩ A) (A+(0:ζ)•B):=by
  simpa using! (fj A).hasFDerivAt
 have h:=hd.comp_hasDerivAt (0:ζ) hc
 exact h.unique (ld A B hA)
lemma pC {A:ς ι ι ζ} (hA:A.PosSemidef):
  1<=(1+A).det:=by
 let U:=hA.isHermitian.eigenvectorUnitary
 let D:ς ι ι ζ:=Ê hA.isHermitian.eigenvalues
 have Gd:A=(U:ς ι ι ζ)*D*ĳ (U:ς ι ι ζ):=by
  simpa[D,U,RK] using hA.isHermitian.spectral_theorem
 have CD:1+A=(U:ς ι ι ζ)*(1+D)*ĳ (U:ς ι ι ζ):=by
  rw[Gd]
  simp [Ŏ,ű]
 rw[CD,Matrix.det_mul_comm,<-ϡ,SJ,Ϫ]
 have yX:1+D=Ê (λi=>1+hA.isHermitian.eigenvalues i):=by
  simp only[D,<-Matrix.diagonal_one,Matrix.diagonal_add]
 rw[yX,UP]
 exact Finset.one_le_prod (λi _=>by linarith[hA.eigenvalues_nonneg i])
lemma eJ {A:ς ι ι ζ} (hA:A.PosDef):
  ∃S:ς ι ι ζ,S.IsHermitian∧ì S∧S*S=A:=by
 refine ⟨Η A,(ą A).posSemidef.isHermitian,?_,
  ĺ A hA.posSemidef.nonneg⟩
 apply (WU (by decide:2≠0)).mp
 rw [CFC.sq_sqrt A hA.posSemidef.nonneg]
 exact hA.isUnit
lemma ir {A B:ς ι ι ζ}
  (hA:A.PosDef) (hB:B.PosSemidef):A.det<=(A+B).det:=by
 obtain ⟨S,hSH,hSU,hS⟩:=eJ hA
 have hSi:S*S⁻¹=1:=ķ S
  ((ø S).mp hSU)
 have hiS:S⁻¹*S=1:=Py S
  ((ø S).mp hSU)
 let Q:=S⁻¹*B*S⁻¹
 have hQ:Q.PosSemidef:=by
  simpa only[hSH.inv.eq] using hB.mul_mul_conjTranspose_same S⁻¹
 have Dr:A+B=S*(1+Q)*S:=by
  dsimp[Q]
  simp only[Ŏ,ű,Ϥ,<-ϡ,hS]
  simp only[ϡ,hSi,hiS,Ϫ,Ϥ]
 have GX:S.det*S.det=A.det:=by rw[<-QD,hS]
 have Dq:(A+B).det=A.det*(1+Q).det:=by
  rw[Dr,QD,QD]
  rw [<-GX]
  ring
 rw[Dq]
 exact le_mul_of_one_le_right hA.det_pos.le (pC hQ)
end Determinant
section zS
variable {E:Type uE} [OV E] [Pw ζ E]
 [ϋ ζ E]
open Filter
lemma fv (f:E ->ζ) (hf:QA ζ f)
  (L:ζ) (hb:∀x,L<=f x) {ε:ζ} (hε:0<ε):
  ∃x,‖Đ ζ f x‖<ε:=by
 let K:ζ:=f 0 -L
 have hK:0<=K:=Ì.mpr (hb 0)
 let γ:ζ:=ε^2/(16*(K+1))
 have hγ:0<γ:=ã (ę hε) (by positivity)
 let g:E ->ζ:=λx=>f x+γ*‖x‖^2
 have hg:ϵ g:=hf.continuous.add
  (Ó.mul (continuous_norm.pow 2))
 have Fa:ϗ (λx:E=>L+γ*‖x‖^2) (cocompact E) ϊ:=by
  have hn:ϗ (λx:E=>‖x‖^2) (cocompact E) ϊ:=by
   simpa only[ġ] using
    RL.atTop_mul_atTop₀
     (RL (E:=E))
  exact Qm.add_atTop (hn.const_mul_atTop hγ)
 have Dt:ϗ g (cocompact E) ϊ:=
  tendsto_atTop_mono (λx=>by dsimp[g];linarith[hb x]) Fa
 obtain ⟨x,hx⟩:=hg.exists_forall_le Dt
 have hx0:=hx 0
 have Eg:γ*‖x‖^2<=K:=by
  dsimp[g]at hx0
  simp only[Xl,zero_pow (by decide:2≠0),Í,ϧ]at hx0
  dsimp [K]
  linarith [hb x]
 have yf:IsLocalMin g x:=by
  exact (show IsMinOn g XA x from λy _=>hx y).isLocalMin
   (by simp)
 have EY:=yf.hasFDerivAt_eq_zero
  ((hf x).hasFDerivAt.add
   ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul γ))
 have ys:‖Đ ζ f x‖=2*γ*‖x‖:=by
  have hd:Đ ζ f x=-(γ•((2:ζ)•innerSL ζ x)):=by
   apply eq_neg_of_add_eq_zero_left
   simpa only[two_smul] using EY
  rw[hd,norm_neg,Xk,Xk,innerSL_apply_norm]
  simp only[Ś,TR hγ,TR (by norm_num:(0:ζ)<2)]
  ring
 refine ⟨x,?_⟩
 rw [ys]
 have Jg:γ*(16*(K+1))=ε^2:=by
  dsimp[γ]
  exact Ĥ _ (Ğ (by positivity))
 have Hg:=Β Eg (XC hγ)
 have Jy:4*γ*K<ε^2:=by
  nlinarith
 have FI:0<=2*γ*‖x‖:=by positivity
 nlinarith [ϯ (2*γ*‖x‖)]
end zS
section Covariance
variable {T:Type uT} {I:Type uI} [σ T] [ο T] [è T]
 [σ I] [ο I]
def fW (b:ς I I ζ) (a:I ->ζ):ς I I ζ:=
 b*Ê (λj=>ϸ (a j))*bᵀ
def bh (b:T ->ς I I ζ) (a:ϟ ζ (T×I)):
 ς I I ζ:=∑t,fW (b t) (λj=>a (t,j))
lemma ti (b:ς I I ζ) (a:I ->ζ):
  fW b a=∑j,ϸ (a j)•ψ (λi=>b i j) (λi=>b i j):=by
 apply Ë
 intro k l
 change (∑j,(b*Ê (λj=>ϸ (a j))) k j*b l j)=_
 simp only[Uh,Æ,Û,ϔ,
  SE]
 apply Ρ rfl
 intro j _
 ring
omit [ο T] [è T]in
lemma fN (b:T ->ς I I ζ) (a:ϟ ζ (T×I)):
  bh b a=∑e:T×I,ϸ (a e)•
   ψ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2):=by
 simp only[bh,ti,Pq]
omit [ο T] [è T]in
lemma eH (b:T ->ς I I ζ):
  QA ζ (bh b):=by
 have heq:bh b=λa=>∑e:T×I,ϸ (a e)•
   ψ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2):=
  funext (fN b)
 rw[heq]
 exact Differentiable.fun_sum λe _=>
  ((Ķ (𝕜:=ζ) e).differentiable.exp).smul_const _
omit [è T]in
lemma kp (b:T ->ς I I ζ)
  (a:ϟ ζ (T×I)) (e:T×I):
  Đ ζ (bh b) a (Ž e 1)=
   ϸ (a e)•ψ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2):=by
 have heq:bh b=λa=>∑e:T×I,ϸ (a e)•
   ψ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2):=
  funext (fN b)
 have hd:SN (bh b)
   (∑e:T×I,(ϸ (a e)•Ķ (𝕜:=ζ) e).smulRight
    (ψ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2))) a:=by
  rw[heq]
  exact UN λe _=>
   ((Ķ (𝕜:=ζ) e).hasFDerivAt.exp).smul_const _
 rw[hd.fderiv]
 simp
lemma eZ (b:ς I I ζ) (hb:ì b) (a:I ->ζ):
  (fW b a).PosDef:=by
 have hd:(Ê (λj=>ϸ (a j))).PosDef:=
  Matrix.PosDef.diagonal (λj=>TP _)
 simpa[fW] using hd.mul_mul_conjTranspose_same
  (Matrix.vecMul_injective_of_isUnit hb)
omit [ο T]in
lemma ea (b:T ->ς I I ζ) (hb:∀t,ì (b t))
  (a:ϟ ζ (T×I)):(bh b a).PosDef:=by
 exact Matrix.posDef_sum Sy
  (λt _=>eZ (b t) (hb t) _)
lemma vK (b:ς I I ζ) (a:I ->ζ):
  (fW b a).det=b.det^2*ϸ (∑j,a j):=by
 simp only[fW,QD,Matrix.det_transpose,UP]
 rw [Real.exp_sum]
 ring
omit [è T]in
lemma jn (b:T ->ς I I ζ)
  (hb:∀t,ì (b t)) (a:ϟ ζ (T×I)) (t:T):
  (fW (b t) (λj=>a (t,j))).det<=(bh b a).det:=by
 have hsum:bh b a=fW (b t) (λj=>a (t,j))+
   ∑u∈ξ.erase t,fW (b u) (λj=>a (u,j)):=by
  exact (Ru _ _ (Α t)).symm
 rw[hsum]
 apply ir (eZ _ (hb t) _)
 exact ă _ (λu _=>(eZ _ (hb u) _).posSemidef)
def cm (b:T ->ς I I ζ) (a:ϟ ζ (T×I)):ζ:=
 Ö (bh b a).det -(∑e,a e)/Λ T
lemma jB (b:T ->ς I I ζ) (hb:∀t,ì (b t)):
  ∀a,(∑t,Ö ((b t).det^2))/Λ T<=cm b a:=by
 intro a
 have ht (t:T):Ö ((b t).det^2)+∑j,a (t,j)<=
   Ö (bh b a).det:=by
  have hd:=(eZ (b t) (hb t) (λj=>a (t,j))).det_pos
  have hbd:=jn b hb a t
  have he:=Real.log_le_log hd hbd
  rw[vK,Xt (by
   have:=(ø _).mp (hb t)
   exact SX 2 this.ne_zero) (Ğ (TP _)),Real.log_exp]at he
  exact he
 have hs:=Ο (λt (_:t∈ξ)=>ht t)
 simp only[Á,Ç,á,Ò]at hs
 have hq:(0:ζ)<Λ T:=Þ.mpr OA
 dsimp [cm]
 rw [le_sub_iff_add_le,<-WI,ϩ hq]
 rw [ϣ]at hs
 simpa only[Pq] using hs
omit [ο T]in
lemma fZ (b:T ->ς I I ζ) (hb:∀t,ì (b t)):
  QA ζ (cm b):=by
 intro a
 apply DifferentiableAt.sub
 ·exact ((fj _).comp a (eH b a)).log
   (Ğ (ea b hb a).det_pos)
 ·have hs:DifferentiableAt ζ (λa:ϟ ζ (T×I)=>∑e,a e) a:=
   DifferentiableAt.fun_sum (λe _=>(Ķ (𝕜:=ζ) e).differentiableAt)
  simpa only[Č] using hs.mul_const ((Λ T:ζ)⁻¹)
lemma gw (b:T ->ς I I ζ) (hb:∀t,ì (b t))
  (a:ϟ ζ (T×I)) (e:T×I):
  Đ ζ (cm b) a (Ž e 1)=
   ϸ (a e)*((λi=>b e.1 i e.2)⬝ᵥ
    ((bh b a)⁻¹*ᵥ (λi=>b e.1 i e.2))) -1/Λ T:=by
 have hn:=(eH b a).hasFDerivAt
 have hd:=(fj (bh b a)).hasFDerivAt.comp a hn
 have xB:=(ea b hb a).det_pos
 have hl:=hd.log (Ğ xB)
 have hs:SN (λa:ϟ ζ (T×I)=>∑e,a e)
   (∑e,Ķ (𝕜:=ζ) e) a:=
  UN (λe _=>(Ķ (𝕜:=ζ) e).hasFDerivAt)
 have hsq:SN (λa:ϟ ζ (T×I)=>(∑e,a e)/Λ T)
   ((Λ T:ζ)⁻¹•∑e,Ķ (𝕜:=ζ) e) a:=by
  simpa only[Č,ϣ] using hs.const_mul ((Λ T:ζ)⁻¹)
 have ho:=hl.sub hsq
 have ho':SN (cm b) _ a:=ho
 rw [ho'.fderiv]
 change (bh b a).det⁻¹*
   (Đ ζ Ϩ (bh b a))
    ((Đ ζ (bh b) a) (Ž e 1)) -
   (Λ T:ζ)⁻¹*(∑j,Ķ (𝕜:=ζ) j) (Ž e 1)=_
 rw[kp]
 rw [rS _ _ (ea b hb a).isUnit]
 simp only[Wz,ń,ϔ,Ul,
  SD,È]
 simp
 field_simp
lemma lU (b:T ->ς I I ζ) (hb:∀t,ì (b t))
  {ρ:ζ} (hρ:0<ρ):
  ∃a:ϟ ζ (T×I),∀e:T×I,
   ϸ (a e)*((λi=>b e.1 i e.2)⬝ᵥ
    ((bh b a)⁻¹*ᵥ (λi=>b e.1 i e.2)))<=
   (1+ρ)/Λ T:=by
 have hq:(0:ζ)<Λ T:=Þ.mpr OA
 obtain ⟨a,ha⟩:=fv (cm b)
  (fZ b hb)
  ((∑t,Ö ((b t).det^2))/Λ T)
  (jB b hb) (ã hρ hq)
 refine ⟨a,λe=>?_⟩
 have hv:=(Đ ζ (cm b) a).le_opNorm (Ž e 1)
 simp only[PiLp.norm_single,norm_one,Ϥ,Ś]at hv
 have hu:=(Wt (Đ ζ (cm b) a (Ž e 1))).trans hv
 have hu':=Ė hu ha
 rw [gw b hb a e]at hu'
 rw [WI]
 linarith
lemma km (b:T ->ς I I ζ) (hb:∀t,ì (b t))
  {ρ:ζ} (hρ:0<ρ):
  ∃(M:ς I I ζ) (s:T×I ->ζ),ì M∧(∀e,0<s e)∧
   let z:=λe:T×I=>s e•(M*ᵥ λi=>b e.1 i e.2)
   (∑e,ψ (z e) (z e))=1∧
   (∀e,z e⬝ᵥ z e<=(1+ρ)/Λ T):=by
 obtain ⟨a,ha⟩:=lU b hb hρ
 obtain ⟨S,hSH,hSU,hS⟩:=eJ (ea b hb a)
 let M:=S⁻¹
 let s:T×I ->ζ:=λe=>ϸ (a e/2)
 have hMU:ì M:=Matrix.isUnit_nonsing_inv_iff.mpr hSU
 have hMT:Mᵀ=M:=by simpa[M] using hSH.inv.eq
 have hMS:M*S=1:=Py S
  ((ø S).mp hSU)
 have hSM:S*M=1:=ķ S
  ((ø S).mp hSU)
 have IW:M*bh b a*M=1:=by
  rw[<-hS,<-ϡ,hMS,Ϫ,hSM]
 have hMM:M*M=(bh b a)⁻¹:=by
  apply Eq.symm
  apply TM
  rw [<-hS,ϡ,<-ϡ M S S,hMS,Ϫ,hMS]
 have hs (e:T×I):s e*s e=ϸ (a e):=by
  dsimp[s]
  rw [<-Real.exp_add]
  congr 1
  ring
 have yv (e:T×I):
   ψ (s e•(M*ᵥ λi=>b e.1 i e.2))
    (s e•(M*ᵥ λi=>b e.1 i e.2))=
   M*(ϸ (a e)•ψ (λi=>b e.1 i e.2) (λi=>b e.1 i e.2))*M:=by
  simp only[Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,č,hs,
   Wz,Matrix.smul_mul,Ul,VU]
  rw[<-Sf M,hMT]
 have ys (e:T×I):
   (s e•(M*ᵥ λi=>b e.1 i e.2))⬝ᵥ (s e•(M*ᵥ λi=>b e.1 i e.2))=
   ϸ (a e)*((λi=>b e.1 i e.2)⬝ᵥ
    ((bh b a)⁻¹*ᵥ λi=>b e.1 i e.2)):=by
  simp only[smul_dotProduct,Ĕ,ϔ,<-ϡ,hs]
  congr 1
  rw[<-hMM,<-Š,OK,
   <-UC M,hMT]
  exact È _ _
 refine ⟨M,s,hMU,λe=>TP _,?_,?_⟩
 ·simp_rw[yv]
  rw [<-ě,<-ϙ,<-fN,IW]
 ·intro e
  rw [ys]
  exact ha e
end Covariance
end ἀ
namespace ἀ.xm
open Matrix Finset
open scoped BigOperators MatrixOrder Matrix.Norms.Elementwise
variable {E:Type uE2} [σ E] [ο E] {q d:ℕ}
omit [σ E]in
 lemma yT (v:E ->(κ d ->ζ)) (F:κ q ->ν E)
   (hq:0<q) (hF:∀t,Ā ζ v (F t:Κ E))
   (xu:∀t,(F t).card=d) (hd:VG (λi j=>ϊ (F i) (F j)))
   {ρ:ζ} (hρ:0<ρ):
   ∃(M:ς (κ d) (κ d) ζ) (s:E ->ζ),
    ì M∧(∀e,0<s e)∧
    let z:=λe=>s e•(M*ᵥ v e)
    (∑e∈ξ.biUnion F,ψ (z e) (z e))=1∧
    (∀e∈ξ.biUnion F,z e⬝ᵥ z e<=(1+ρ)/q):=by
  classical
  let:è (κ q):=Fin.pos_iff_nonempty.mp hq
  let B:=ξ.biUnion F
  let en (t:κ q):κ d≃↥(F t):=
   Fintype.equivOfCardEq (by simp[xu])
  let b (t:κ q):ς (κ d) (κ d) ζ:=λi j=>v (en t j) i
  have hb:∀t,ì (b t):=by
   intro t
   apply OL.mp
   apply Matrix.mulVec_injective_iff.mpr
   exact (hF t).linearIndependent.comp (en t) (en t).injective
  let f:κ q×κ d ->↥B:=λtj=>⟨en tj.1 tj.2,
   ϓ.mpr ⟨tj.1,Α _,(en tj.1 tj.2).2⟩⟩
  have hf:Function.Bijective f:=by
   constructor
   ·rintro ⟨t,j⟩ ⟨t',j'⟩ heq
    have hev:(en t j:E)=(en t' j':E):=Ν RA heq
    have ht:t=t':=by
     by_contra h
     exact Ϗ.mp (hd h) (en t j).2 (hev▸(en t' j').2)
    subst t'
    have hj:j=j':=(en t).injective (ñ hev)
    subst j';rfl
   ·intro e
    obtain ⟨t,ht,he⟩:=ϓ.mp e.2
    refine ⟨(t,(en t).symm ⟨e,he⟩),?_⟩
    apply ñ
    simp [f]
  let eb:=Equiv.ofBijective f hf
  obtain ⟨M,s₀,hM,FW,hz,ys⟩:=km b hb hρ
  let s:E ->ζ:=λe=>if he:e∈B then s₀ (eb.symm ⟨e,he⟩)else 1
  have hs:∀e,0<s e:=by
   intro e
   dsimp [s]
   split_ifs
   ·exact FW _
   ·exact Ū
  have Ge (tj:κ q×κ d):s (eb tj)=s₀ tj:=by
   simp[s,(eb tj).2]
  refine ⟨M,s,hM,hs,?_,?_⟩
  ·rw[<-Ă]
   rw [<-eb.sum_comp]
   convert hz using 1
   apply Ρ rfl
   intro tj htj
   change ψ (s (eb tj)•(M*ᵥ v (eb tj)))
    (s (eb tj)•(M*ᵥ v (eb tj)))=_
   rw[Ge]
   rfl
  ·intro e he
   have hh:=ys (eb.symm ⟨e,he⟩)
   have hv:v e=λi=>b (eb.symm ⟨e,he⟩).1 i (eb.symm ⟨e,he⟩).2:=by
    have hh:(en (eb.symm ⟨e,he⟩).1 (eb.symm ⟨e,he⟩).2:E)=e:=
     Ν RA (eb.apply_symm_apply ⟨e,he⟩)
    simp[b,hh]
   have heB:e∈B:=he
   have hsE:s e=s₀ (eb.symm ⟨e,he⟩):=by simp only[s,Ų heB]
   change (s e•(M*ᵥ v e))⬝ᵥ (s e•(M*ᵥ v e))<=_
   rw [hsE,hv]
   simpa only[ß] using hh
end ἀ.xm
namespace ἀ.ἅ
open Matrix Finset
open scoped BigOperators
variable {n m:ℕ} (G:ἅ n m)
def bl (n:ℕ):ć ζ (κ n ->ζ):=
 Ta (∑u:κ n,Ô u)
lemma kW (x:κ n ->ζ):x∈bl n↔∑u,x u=0:=by
 simp[bl,LinearMap.mem_ker,UO]
lemma aE (e:κ m):G.ag e∈bl n:=by
 rw[kW]
 simp[ag,point,VH,ï,ľ,
  Vg]
lemma oD (T:ν (κ m)):G.aq T<=bl n:=
 (xm.bG G.ag).mpr (λe _he=>G.aE e)
lemma mb {T:ν (κ m)} (hn:0<n) (hT:G.Connected T):
  G.aq T=bl n:=by
 apply Ϻ (G.oD T)
 intro x hx
 have hx0:=(kW x).mp hx
 let xU:κ n:=⟨0,hn⟩
 have hs:∑u,x u•(point u -point xU)∈G.aq T:=by
  apply Submodule.sum_mem
  intro u hu
  exact Rz _ _ ((G.cK T).mp hT u xU)
 have heq:∑u,x u•(point u -point xU)=x:=by
  simp only[XD,ï,<-RP,hx0,UI,į]
  ext u
  simp [point,ľ,To,mul_ite]
 rwa[heq]at hs
lemma ss {T:ν (κ m)} (hn:0<n) (hT:G.Connected T):
  υ ζ (bl n)=n -1:=by
 rw[<-G.mb hn hT]
 exact G.jq hn hT
lemma gv {q:ℕ} (hq:0<q) (hn:2<=n)
  (F:κ q ->ν (κ m)) (hF:∀t,G.SpanningTree (F t))
  (hd:VG (λi j=>ϊ (F i) (F j))) {ρ:ζ} (hρ:0<ρ):
  ∃(L:bl n≃ₗ[ζ] (κ (n -1) ->ζ)) (s:κ m ->ζ),
   (∀e,0<s e)∧
   let z:=λe=>s e•L ⟨G.ag e,G.aE e⟩
   (∑e∈ξ.biUnion F,ψ (z e) (z e))=1∧
   (∀e∈ξ.biUnion F,z e⬝ᵥ z e<=(1+ρ)/q):=by
 classical
 have hn':0<n:=by omega
 let L₀:bl n≃ₗ[ζ] (κ (n -1) ->ζ):=
  LinearEquiv.ofFinrankEq _ _ (by
   rw[G.ss hn' (hF ⟨0,hq⟩).1]
   simp)
 let v:=λe=>L₀ ⟨G.ag e,G.aE e⟩
 have hvi (t:κ q):Ā ζ v (F t:Κ (κ m)):=by
  have hi:=((G.aG (F t)).mp (hF t)).2.linearIndependent
  have hi':VB ζ
    (λe:↥(F t)=>(⟨G.ag e,G.aE e⟩:bl n)):=
   hi.of_comp (bl n).subtype
  exact hi'.map' L₀.toLinearMap L₀.ker
 obtain ⟨M,s,hM,hs,hi,hb⟩:=xm.yT v F hq hvi
  (λt=>G.jM hn' (hF t)) hd hρ
 let L:=L₀.trans (Matrix.toLinearEquiv' M hM.invertible)
 exact ⟨L,s,hs,hi,hb⟩
end ἀ.ἅ
namespace ἀ.xm
open scoped BigOperators
open Finset
variable {E:Type uE3} {V:Type uV} [σ E] [ο E]
 [OV V] [Pw ζ V] [ϋ ζ V]
omit [σ E]in
lemma gf (v:E ->V) (A U:ν E) {c h:ζ}
  (_hU:U⊆A) (hn:∀e∈A,‖v e‖^2<=h)
  (yU:∀x:V,c*‖x‖^2<=∑e∈A,(Ĳ ζ x (v e))^2):
  c*(υ ζ V -υ ζ (span v U):ℕ)<=
   h*(A\U).card:=by
 classical
 let W:=span v U
 let b:=Ŝ ζ Wᗮ
 let w:=λi:κ (υ ζ Wᗮ)=>(b i:V)
 have hw:Orthonormal ζ w:=by
  rw[UX]
  intro i j
  exact (UX.mp b.orthonormal) i j
 have hzero (i:κ (υ ζ Wᗮ)) (e:E) (he:e∈U):
   Ĳ ζ (w i) (v e)=0:=
  Submodule.inner_left_of_mem_orthogonal (bK v he) (b i).2
 have Bx (i:κ (υ ζ Wᗮ)):
   c<=∑e∈A\U,(Ĳ ζ (w i) (v e))^2:=by
  have hi:=yU (w i)
  rw [hw.norm_eq_one,İ,Ϥ]at hi
  have heq:∑e∈A\U,(Ĳ ζ (w i) (v e))^2=
    ∑e∈A,(Ĳ ζ (w i) (v e))^2:=by
   apply Vs à
   intro e he hne
   have heU:e∈U:=by simpa[he] using hne
   simp [hzero i e heU]
  rwa[heq]
 have hs:=Ο (s:=ξ) (λi hi=>Bx i)
 have hsb:(∑i:κ (υ ζ Wᗮ),∑e∈A\U,
   (Ĳ ζ (w i) (v e))^2)<=∑e∈A\U,h:=by
  rw[ü]
  apply Ο
  intro e he
  have hb:=hw.sum_inner_products_le (s:=ξ) (v e)
  simp only[Ś,WV]at hb
  exact hb.trans (hn e (Φ.mp he).1)
 have ht:=hs.trans hsb
 have GW:=W.finrank_add_finrank_orthogonal
 have heq:υ ζ Wᗮ=υ ζ V -υ ζ W:=by omega
 simpa [heq,ϣ,W] using ht
omit [σ E]in
lemma kZ (v:E ->V) (A:ν E) {c h:ζ} (hc:0<c)
  (hn:∀e∈A,‖v e‖^2<=h)
  (yU:∀x:V,c*‖x‖^2<=∑e∈A,(Ĳ ζ x (v e))^2):
  span v A=⊤:=by
 have hb:=gf v A A (Ý _) hn yU
 simp only[Finset.sdiff_self,SB,Xa,Í]at hb
 have hzero:(υ ζ V -υ ζ (span v A):ℕ)=0:=by
  have hh:((υ ζ V -υ ζ (span v A):ℕ):ζ)<=0:=
   by nlinarith
  exact_mod_cast (Ϻ hh (Ψ _))
 apply Submodule.eq_top_of_finrank_eq
 have hle:=(span v A).finrank_le
 omega
lemma gX (v:E ->V) (A:ν E)
  {r:ℕ} {c h:ζ} (hc:0<c) (hh:0<h) (hr:(r:ζ)*h<=c)
  (hn:∀e∈A,‖v e‖^2<=h)
  (yU:∀x:V,c*‖x‖^2<=∑e∈A,(Ĳ ζ x (v e))^2):
  ∃F:κ r ->ν E,Valid v F∧
   ∀i,F i⊆A∧span v (F i)=⊤:=by
 have Dc:=kZ v A hc hn yU
 have hp:∀U:ν E,U⊆A ->
   Λ (κ r)*υ ζ (span v A)<=
    (A\U).card+Λ (κ r)*υ ζ (span v U):=by
  intro U hU
  have ht:=gf v A U hU hn yU
  have GW:=(span v U).finrank_le
  have Ad:(r:ζ)*(υ ζ V -υ ζ (span v U):ℕ)<=
    (A\U).card:=by
   have h₁:=Υ hr
    (Ψ (υ ζ V -υ ζ (span v U)))
   have h₂:h*((r:ζ)*(υ ζ V -υ ζ (span v U):ℕ))<=
     h*(A\U).card:=by nlinarith[h₁.trans ht]
   exact (ē hh).mp h₂
  have EX:r*(υ ζ V -υ ζ (span v U))<=
    (A\U).card:=by exact_mod_cast Ad
  rw[Dc,Ws,ß]
  have heq:υ ζ V=
    (υ ζ V -υ ζ (span v U))+υ ζ (span v U):=by omega
  rw[heq,Wo]
  exact Og EX _
 obtain ⟨F,hF,hs⟩:=fA v A hp
 exact ⟨F,hF,λi=>⟨(hs i).1,(hs i).2.trans Dc⟩⟩
end ἀ.xm
namespace ἀ.xm
variable {E:Type uE4} {V:Type uV2} {W:Type uW} [σ E] [ο E]
 [ť V] [ų ζ V] [ϋ ζ V]
 [ť W] [ų ζ W] [ϋ ζ W]
omit [σ E] [ο E] [ϋ ζ V]in
lemma span_smul (v:E ->V) (s:E ->ζ) (hs:∀e,s e≠0) (U:ν E):
  span (λe=>s e•v e) U=span v U:=by
 apply Ϻ
 ·apply (bG _).mpr
  intro e he
  exact Rz _ _ (bK v he)
 ·apply (bG _).mpr
  intro e he
  have h:=Rz (span (λe=>s e•v e) U) (s e)⁻¹
   (bK (λe=>s e•v e) he)
  simpa only[č,VL (hs e),ğ] using h
omit [σ E] [ο E] [ϋ ζ V] [ϋ ζ W]in
lemma wT (v:E ->V) (L:V→ₗ[ζ] W) (U:ν E):
  span (λe=>L (v e)) U=(span v U).map L:=by
 rw[span,Submodule.map_span,<-Set.image_image]
omit [σ E] [ο E] [ϋ ζ V] [ϋ ζ W]in
lemma fb (v:E ->V) (L:V→ₗ[ζ] W)
  (hL:Ĺ L) (U:ν E):
  υ ζ (span (λe=>L (v e)) U)=υ ζ (span v U):=by
 rw[wT]
 exact (Submodule.equivMapOfInjective L hL (span v U)).finrank_eq.symm
end ἀ.xm
namespace ἀ.ἅ
open Matrix ἀ.xm
variable {n m:ℕ} (G:ἀ.ἅ n m)
lemma rG (L:bl n≃ₗ[ζ] (κ (n-1) ->ζ))
  (s:κ m ->ζ) (hs:∀e,s e≠0) (U:ν (κ m)):
  υ ζ (xm.span
   (λe=>s e•L ⟨G.ag e,G.aE e⟩) U)=
   υ ζ (G.aq U):=by
 rw[xm.span_smul _ s hs]
 change υ ζ (xm.span
  (λe=>L.toLinearMap (⟨G.ag e,G.aE e⟩:bl n)) U)=_
 rw[xm.fb _ L.toLinearMap L.injective]
 symm
 exact xm.fb
  (λe=>(⟨G.ag e,G.aE e⟩:bl n))
  (bl n).subtype ž U
lemma gn (hn:2<=n)
  (L:bl n≃ₗ[ζ] (κ (n-1) ->ζ))
  (s:κ m ->ζ) (hs:∀e,0<s e) (A:ν (κ m))
  {r:ℕ} {c h:ζ} (hc:0<c) (hh:0<h) (hr:(r:ζ)*h<=c)
  (ys:∀e∈A,let z:=s e•L ⟨G.ag e,G.aE e⟩
   z⬝ᵥ z<=h)
  (yU:∀x:κ (n-1) ->ζ,c*(x⬝ᵥ x)<=
   ∑e∈A,(x⬝ᵥ (s e•L ⟨G.ag e,G.aE e⟩))^2):
  G.ar A r:=by
 classical
 let z:=λe=>s e•L ⟨G.ag e,G.aE e⟩
 let J:=(WithLp.linearEquiv 2 ζ (κ (n-1) ->ζ)).symm
 let v:=λe=>J (z e)
 have Cg:∀e∈A,‖v e‖^2<=h:=by
  intro e he
  rw [Rd]
  simpa [v,J,z,Ī,ġ] using ys e he
 have Bx:∀x:ϟ ζ (κ (n-1)),
   c*‖x‖^2<=∑e∈A,(Ĳ ζ x (v e))^2:=by
  intro x
  rw [Rd]
  simpa[EuclideanSpace.inner_eq_star_dotProduct,
   v,J,z,Ī,ġ,ϣ] using yU x.ofLp
 have yW (U:ν (κ m)):
   υ ζ (xm.span v U)=υ ζ (G.aq U):=by
  change υ ζ (xm.span (λe=>J.toLinearMap (z e)) U)=_
  rw [xm.fb z J.toLinearMap J.injective]
  exact G.rG L s (λe=>Ğ (hs e)) U
 have Dc:=xm.kZ v A hc Cg Bx
 have Cp:υ ζ (G.aq A)=n-1:=by
  rw[<-yW,Dc,Ws]
  simp
 obtain ⟨F,hF,hFA⟩:=xm.gX v A hc hh hr Cg Bx
 refine ⟨F,?_,hF.2⟩
 intro i
 refine ⟨(hFA i).1,(G.aG (F i)).mpr ⟨?_,?_⟩⟩
 ·have GW:υ ζ (G.aq (F i))=n-1:=by
   rw[<-yW,(hFA i).2,Ws]
   simp
  apply G.cj
  have hcomp:=G.dh (F i)
  have xB:=G.di (by omega) (F i)
  omega
 ·apply linearIndependent_iff_card_eq_finrank_span.mpr
  have heq:Tv (λe:(F i:Κ (κ m))=>G.ag e)=
    G.ag '' (F i:Κ (κ m)):=by ext x;simp
  change Λ ↥(F i:Κ (κ m))=υ ζ (ċ ζ _)
  rw [heq]
  simpa [<-yW] using (xm.eo v (hF.1 i)).symm
end ἀ.ἅ
namespace ἀ.ἅ
open Matrix
variable {n m:ℕ} (G:ἀ.ἅ n m)
lemma gW (hn:2<=n) {q:ℕ} (hq:0<q)
  {ρ c:ζ} (hρ:0<ρ) (hc:0<c)
  (L:bl n≃ₗ[ζ] (κ (n-1) ->ζ)) (s:κ m ->ζ)
  (hs:∀e,0<s e) (A B:ν (κ m)) (hAB:A⊆B)
  (ys:∀e∈B,let z:=s e•L ⟨G.ag e,G.aE e⟩
   z⬝ᵥ z<=(1+ρ)/q)
  (yU:(∑e∈A,
    ψ (s e•L ⟨G.ag e,G.aE e⟩)
      (s e•L ⟨G.ag e,G.aE e⟩) -
    c•(1:ς (κ (n-1)) (κ (n-1)) ζ)).PosSemidef):
  G.ar A ⌊c*q/(1+ρ)⌋₊:=by
 have hq':(0:ζ)<q:=by exact_mod_cast hq
 have hp:0<1+ρ:=by linarith
 apply G.gn hn L s hs A hc (ã hp hq')
 ·have hf:=RU (XC (ã (å hc hq') hp))
  apply (Ä (ã hp hq')).symm.mpr
  convert hf using 1;field_simp
 ·intro e he
  exact ys e (hAB he)
 ·intro x
  have ht:=yU.dotProduct_mulVec_nonneg x
  simp only[Ñ,Ro,š,ň,
   Ć,Ĕ,Sz,QN]at ht
  suffices heq:(∑e∈A,
     x⬝ᵥ (ψ (s e•L ⟨G.ag e,G.aE e⟩)
       (s e•L ⟨G.ag e,G.aE e⟩)*ᵥ x))=
     ∑e∈A,(x⬝ᵥ (s e•L ⟨G.ag e,G.aE e⟩))^2 by
   rw[heq]at ht
   simp only[ϔ]at ht
   linarith
  apply Ρ rfl
  intro e he
  rw [Se]
  simp [Ī,ϙ,ġ,ϣ,Rt]
end ἀ.ἅ
end ἁ
namespace ἁ
universe uD
open Matrix Finset
open scoped MatrixOrder
namespace ἀ
variable {D:Type uD} [σ D] [ο D]
omit [ο D]in
lemma dw (M:ς D D ζ) (hM:Mᵀ=M) (x y:D ->ζ):
  x⬝ᵥ (M*ᵥ y)=(M*ᵥ x)⬝ᵥ y:=by
 rw[OK,<-UC,hM]
omit [ο D]in
lemma lG (S:ς D D ζ) (hS:Sᵀ=S) (x:D ->ζ):
  bn (S*S) x=(S*ᵥx)⬝ᵥ (S*ᵥx):=by
 rw[bn,<-Š,dw S hS]
namespace ἅ
variable {n m:ℕ} (G:ἅ n m)
lemma qA:G.laplacian ξ<=G.fk:=by
 apply OY
 exact (Pr.smul (by positivity:(0:ζ)<=(n:ζ)⁻¹)).nonneg
lemma pD (hn:0<n) {X:ς (κ n) (κ n) ζ}
  (hX:X∈G.aA) (B:ν (κ m)):
  ∃a:κ m ->κ n ->ζ,
   (∀x:κ n ->ζ,(∑e∈B,(x⬝ᵥ a e)^2)<=x⬝ᵥ x)∧
   (∀e,a e⬝ᵥ a e=G.an X e)∧
   (∀v:κ n ->ζ,∃x:κ n ->ζ,x⬝ᵥ x=bn X v∧
    ∀e,x⬝ᵥ a e=v⬝ᵥ G.ag e):=by
 classical
 obtain ⟨S,hSH,hSU,hSS⟩:=eJ (G.lf hn hX)
 let M:=S⁻¹
 have hST:Sᵀ=S:=by simpa only[Nq] using hSH.eq
 have hMT:Mᵀ=M:=by simpa only[M,Nq] using hSH.inv.eq
 have hMS:M*S=1:=Py S ((ø S).mp hSU)
 have hSM:S*M=1:=ķ S ((ø S).mp hSU)
 have hMM:M*M=X⁻¹:=by
  apply Eq.symm
  apply TM
  rw [<-hSS,ϡ,<-ϡ M S S,hMS,Ϫ,hMS]
 let a:κ m ->κ n ->ζ:=λe=>M*ᵥG.ag e
 refine ⟨a,?_,?_,?_⟩
 ·intro x
  have he:∀e,x⬝ᵥ a e=(M*ᵥx)⬝ᵥ G.ag e:=λe=>dw M hMT x _
  simp_rw [he]
  have hb:(∑e∈B,((M*ᵥx)⬝ᵥ G.ag e)^2)<=
    ∑e:κ m,((M*ᵥx)⬝ᵥ G.ag e)^2:=by
   exact ģ (ô B) (λ_ _ _=>ϯ _)
  have heL:(∑e:κ m,((M*ᵥx)⬝ᵥ G.ag e)^2)=bn (G.laplacian ξ) (M*ᵥx):=by
   rw[G.mo]
   apply Ρ rfl
   intro e _
   congr 1
   exact G.er (M*ᵥx) e
  rw[heL]at hb
  have hh:=hb.trans (pu (G.qA.trans hX.1) (M*ᵥx))
  rw [<-hSS,lG S hST,Š,hSM,Ć]at hh
  exact hh
 ·intro e
  change (M*ᵥG.ag e)⬝ᵥ (M*ᵥG.ag e)=bn X⁻¹ (G.ag e)
  rw [<-hMM,lG M hMT]
 ·intro v
  refine ⟨S*ᵥv,?_,?_⟩
  ·rw[<-hSS,lG S hST]
  ·intro e
   change (S*ᵥv)⬝ᵥ (M*ᵥG.ag e)=_
   rw [dw M hMT,Š,hMS,Ć]
end ἅ
end ἀ
end ἁ
namespace ἁ
open Filter
open scoped Topology
namespace ἀ
def cL (r:ℕ):ζ:=6*aH r
def bZ (r:ℕ):ζ:=2*Μ (cL r)+cL r
def cG (r:ℕ):ℕ:=⌊(1-4*aL r)*r/2⌋₊
lemma tq:ϗ aL ϊ (𝓝 0):=by
 change ϗ (λr:ℕ=>aL r) ϊ (𝓝 0)
 simpa[aL,Of,VR] using
  (Ļ (by norm_num:(0:ζ)<1/16)).comp Ŵ
lemma oq:ϗ aH ϊ (𝓝 0):=by
 change ϗ (λr:ℕ=>aH r) ϊ (𝓝 0)
 simpa[aH,Of,VR] using
  (Ļ (by norm_num:(0:ζ)<1/2)).comp Ŵ
lemma tD {r:ℕ} (hr:0<r):aH r^2=1/(r:ζ):=by
 have hrR:(0:ζ)<r:=Þ.mpr hr
 unfold aH
 rw [ġ,<-æ hrR]
 norm_num [QJ]
lemma tv {r:ℕ} (hr:0<r):
  bZ r=(2*Μ 6*(r:ζ)^(-3/16:ζ)+6*(r:ζ)^(-7/16:ζ))*aL r:=by
 have hrR:(0:ζ)<r:=Þ.mpr hr
 have hs:Μ (cL r)=Μ 6*(r:ζ)^(-1/4:ζ):=by
  rw[cL,aH,Real.sqrt_mul (by norm_num),Real.sqrt_eq_rpow ((r:ζ)^(-1/2:ζ)),<-Ņ hrR.le]
  norm_num
 rw[bZ,hs,cL,aH,aL,ű]
 have h1:(r:ζ)^(-3/16:ζ)*(r:ζ)^(-1/16:ζ)=(r:ζ)^(-1/4:ζ):=by
  rw[<-æ hrR];norm_num
 have h2:(r:ζ)^(-7/16:ζ)*(r:ζ)^(-1/16:ζ)=(r:ζ)^(-1/2:ζ):=by
  rw[<-æ hrR];norm_num
 calc
  _=2*Μ 6*((r:ζ)^(-3/16:ζ)*(r:ζ)^(-1/16:ζ))+
   6*((r:ζ)^(-7/16:ζ)*(r:ζ)^(-1/16:ζ)):=by rw[h1,h2];ring
  _=_:=by ring
lemma qC {r:ℕ} (hr:1<=r):1/(r:ζ)<=aL r:=by
 have hh:=QI
  (show (1:ζ)<=r by exact_mod_cast hr) (by norm_num:(-1:ζ)<=-1/16)
 simpa only[QJ,WK,aL] using hh
lemma uv {r:ℕ} (hr:4<=r) (hu:aL r<=1/16)
  (hτ:bZ r<=aL r/2):
  cG r<=⌊(1/2-bZ r)*(bI r:ζ)/(1+aL r)⌋₊∧
  (5/16:ζ)*r<=cG r∧(cG r:ζ)<=(r:ζ)/2∧
  (1/2+3*bZ r)*(r:ζ)<=(1+15*aL r)*cG r:=by
 have hrR:(4:ζ)<=r:=by exact_mod_cast hr
 have hrp:(0:ζ)<r:=by linarith
 have hu0:0<=aL r:=ð hrp.le _
 have ht0:0<=bZ r:=by unfold bZ cL aH;positivity
 have hc:0<=1/2-bZ r:=by linarith
 have hinv:=qC (by omega:1<=r)
 have hru:1<=aL r*r:=(ϩ hrp).mp hinv
 obtain ⟨_,_,_,hq⟩:=ij hrR (by linarith)
 have hab:0<=(1-aL r)*r-1:=by nlinarith
 have hm:=Β hq hc
 have Jv:=Υ hτ hab
 have JE:0<=(r:ζ)*(aL r)^2:=ϐ hrp.le (ϯ _)
 have yI:(1-4*aL r)*r/2<=(1/2-bZ r)*(bI r:ζ)/(1+aL r):=by
  apply (Ä (by linarith:0<1+aL r)).mpr
  nlinarith
 have Cq:=Un ((1-4*aL r)*r/2)
 have Cr:=RU (show 0<=(1-4*aL r)*r/2 by positivity[show 0<=1-4*aL r by linarith])
 change (1-4*aL r)*r/2-1<(cG r:ζ)at Cq
 change (cG r:ζ)<=(1-4*aL r)*r/2 at Cr
 have CB:(1/2-3*aL r)*r<=(cG r:ζ):=by nlinarith
 have Fz:0<=(cG r:ζ):=Ψ _
 have hul:=Υ hu hrp.le
 have hum:=ϐ hu0 (show 0<=3-45*aL r by linarith)
 have JF:=ϐ hrp.le hum
 have Gj:=Β CB (show 0<=1+15*aL r by positivity)
 refine ⟨Nat.floor_le_floor yI,by nlinarith,by nlinarith,?_⟩
 have Ju:=Υ hτ hrp.le
 nlinarith
structure oe (r:ℕ):Prop where
 xg:4<=r
 wS:aL r<=1/16
 xk:0<bI r
 size:(1+aL r)/(bI r:ζ)<=2*aH r
 vP:bZ r<=aL r/2
 wZ:cG r<=⌊(1/2-bZ r)*(bI r:ζ)/(1+aL r)⌋₊
 lower:(5/16:ζ)*r<=cG r
 upper:(cG r:ζ)<=(r:ζ)/2
 ratio:(1/2+3*bZ r)*(r:ζ)<=(1+15*aL r)*cG r
lemma mS:∃R:ℕ,∀r:ℕ,R<=r ->oe r:=by
 have HW:ϗ (λr:ℕ=>2*Μ 6*(r:ζ)^(-3/16:ζ)+6*(r:ζ)^(-7/16:ζ)) ϊ (𝓝 0):=by
  simpa[Of,VR] using
   (((Ļ (by norm_num:(0:ζ)<3/16)).const_mul (2*Μ 6)).add
    ((Ļ (by norm_num:(0:ζ)<7/16)).const_mul 6)).comp Ŵ
 have hev:∀ᶠr:ℕ in ϊ,4<=r∧aL r<=1/16∧aH r<=1/2∧
   2*Μ 6*(r:ζ)^(-3/16:ζ)+6*(r:ζ)^(-7/16:ζ)<=1/2:=by
  filter_upwards [Ħ 4,
   tq.eventually_lt_const (by norm_num:(0:ζ)<1/16),
   oq.eventually_lt_const (by norm_num:(0:ζ)<1/2),
   HW.eventually_lt_const (by norm_num:(0:ζ)<1/2)]with r hr hu ht hτ
  exact ⟨hr,hu.le,ht.le,hτ.le⟩
 obtain ⟨R,hR⟩:=eventually_atTop.mp hev
 refine ⟨R,λr hr=>?_⟩
 obtain ⟨hr4,hu,ht,hτ⟩:=hR r hr
 have hrp:0<r:=by omega
 have hrR:(0:ζ)<r:=Þ.mpr hrp
 have hu0:0<=aL r:=ð hrR.le _
 have At:bZ r<=aL r/2:=by
  rw[tv hrp]
  have hh:=Υ hτ hu0
  linarith
 obtain ⟨yI,hlo,hhi,xy⟩:=uv hr4 hu At
 obtain ⟨Gg,_,_,_⟩:=ij (by exact_mod_cast hr4) (by linarith)
 have hqp:(0:ζ)<bI r:=by linarith
 have DK:0<aH r:=ϳ hrR _
 have hinv:4/(r:ζ)<=2*aH r:=by
  have hh:=tD hrp
  have hmul:=Β ht DK.le
  rw [show 4/(r:ζ)=4*(aH r)^2 by rw[hh];ring]
  nlinarith
 have yH:(1+aL r)/(bI r:ζ)<=2*aH r:=by
  apply Ō _ hinv
  apply (SU hqp hrR).mpr
  nlinarith
 exact ⟨hr4,hu,by exact_mod_cast hqp,yH,At,yI,hlo,hhi,xy⟩
end ἀ
end ἁ
namespace ἁ
open Matrix Finset
open scoped MatrixOrder
namespace ἀ.ἅ
variable {n m:ℕ} (G:ἅ n m)
lemma oZ (B:ν (κ m)) (v:κ n ->ζ):
  bn (G.laplacian B) v=∑e∈B,(v⬝ᵥ G.ag e)^2:=
 dc G.ag B v
lemma kd (hn:2<=n) {r:ℕ} (yw:oe r)
  {X:ς (κ n) (κ n) ζ} (hX:X∈G.aA)
  (hp:G.ar (G.aB (G.an X) (4*aH r)) (bI r)):
  ∃A:ν (κ m),G.ar A (cG r)∧
   ∀S:ν (κ n),S.Nonempty ->S≠ξ ->
    ((G.cut A S).card:ζ)<=(1/2+3*bZ r)*(G.cut ξ S).card:=by
 classical
 have hrp:0<r:=by have:=yw.xg;omega
 have hrR:(0:ζ)<r:=Þ.mpr hrp
 have hu:0<aL r:=ϳ hrR _
 have ht:0<aH r:=ϳ hrR _
 have hε:0<cL r:=by unfold cL;positivity
 have HN:0<=bZ r:=by unfold bZ;positivity
 have hc:0<1/2-bZ r:=by have:=yw.wS;have:=yw.vP;linarith
 obtain ⟨F,hF,hd⟩:=hp
 let B:=ξ.biUnion F
 have hB:B⊆G.aB (G.an X) (4*aH r):=by
  intro e he
  obtain ⟨i,_,hei⟩:=ϓ.mp he
  exact (hF i).1 hei
 obtain ⟨L,s,hs,AN,ys⟩:=G.gv yw.xk hn F (λi=>(hF i).2) hd hu
 let z:κ m ->κ (n-1) ->ζ:=λe=>s e•L ⟨G.ag e,G.aE e⟩
 change (∑e∈B,ψ (z e) (z e))=1 at AN
 change∀e∈B,z e⬝ᵥ z e<=(1+aL r)/(bI r:ζ)at ys
 obtain ⟨a,ha,Fi,Fh⟩:=G.pD (by omega) hX B
 have hsum {V:Type} [WY V] (f:κ m ->V):
   (∑e:B,f e)=∑e∈B,f e:=by
  simpa only[attach_eq_univ] using sum_attach B f
 have Ez (e:B):a e⬝ᵥ a e+z e⬝ᵥ z e<=cL r:=by
  have hh:=(π.mp (hB e.property)).2
  have hz:=(ys e e.property).trans yw.size
  rw [Fi]
  unfold cL
  linarith
 have haB (x:κ n ->ζ):(∑e:B,(x⬝ᵥ a e)^2)<=x⬝ᵥ x:=by
  rw[hsum (λe=>(x⬝ᵥ a e)^2)];exact ha x
 have hzB (y:κ (n-1) ->ζ):(∑e:B,(y⬝ᵥ z e)^2)=y⬝ᵥ y:=by
  rw[hsum (λe=>(y⬝ᵥ z e)^2),<-dc,AN,bn,Ć]
 obtain ⟨DI,Jd,Jc⟩:=qa (λe:B=>a e) (λe:B=>z e) hε haB hzB Ez
 let A:ν (κ m):=DI.image RA
 have hAB:A⊆B:=by
  intro e he
  obtain ⟨i,_,rfl⟩:=Ε.mp he
  exact i.property
 have Bs {V:Type} [WY V] (f:κ m ->V):
   (∑e∈A,f e)=∑e∈DI,f e:=by
  exact ŉ (λ_ _ _ _ h=>ñ h)
 have yU:((∑e∈A,ψ (z e) (z e))-
   (1/2-bZ r)•(1:ς (κ (n-1)) (κ (n-1)) ζ)).PosSemidef:=by
  apply LX
   ((ă A (λe _=>by
    simpa only[Ñ] using œ (z e))).isHermitian.sub
    (Pr.smul hc.le).isHermitian)
  intro y
  have hh:=Jc y
  change (1/2-bZ r)*(y⬝ᵥ y)<=∑e∈DI,(y⬝ᵥ z e)^2 at hh
  rw [<-Bs (λe=>(y⬝ᵥ z e)^2)]at hh
  change 0<=bn _ y
  rw [og,dc,fc,bn,Ć]
  linarith
 have yI:=G.gW hn yw.xk hu hc L s hs A B hAB ys yU
 refine ⟨A,G.fl yw.wZ yI,?_⟩
 intro S hS hS'
 obtain ⟨x,hx,he⟩:=Fh (aN S)
 have hh:=Jd x
 change (∑e∈DI,(x⬝ᵥ a e)^2)<=
  (1/2:ζ)*(∑e:B,(x⬝ᵥ a e)^2)+bZ r*(x⬝ᵥ x)at hh
 rw[<-Bs (λe=>(x⬝ᵥ a e)^2),hsum (λe=>(x⬝ᵥ a e)^2),hx]at hh
 simp_rw [he]at hh
 rw [<-G.oZ,<-G.oZ,G.kl,G.kl]at hh
 have Ds:G.cut B S⊆G.cut ξ S:=by
  intro e he
  exact π.mpr ⟨Α _,(π.mp he).2⟩
 have xS:((G.cut B S).card:ζ)<=(G.cut ξ S).card:=by exact_mod_cast ϛ Ds
 have Jq:=Β (hX.2 S hS hS') HN
 nlinarith
end ἀ.ἅ
end ἁ
namespace ἁ
open Finset
namespace ἀ.ἅ
lemma tw:∃R:ℕ,4<=R∧∀r:ℕ,R<=r ->oe r∧
  ∀(n m:ℕ) (G:ἅ n m),2<=n ->G.ar ξ r ->
   ∃A:ν (κ m),G.ar A (cG r)∧
    ∀S:ν (κ n),S.Nonempty ->S≠ξ ->
     ((G.cut A S).card:ζ)<=(1/2+3*bZ r)*(G.cut ξ S).card:=by
 obtain ⟨RE,hRE,hE⟩:=extraction
 obtain ⟨RN,hN⟩:=mS
 refine ⟨ϑ RE RN,hRE.trans (ϰ _ _),λr hr=>?_⟩
 have hn:=hN r ((û _ _).trans hr)
 refine ⟨hn,λn m G hn' hp=>?_⟩
 obtain ⟨X,hX,yI⟩:=hE r ((ϰ _ _).trans hr) n m G hn' hp
 exact G.kd hn' hn hX yI
end ἀ.ἅ
end ἁ
namespace ἁ
open Finset
namespace ἀ.ἅ
variable {n m:ℕ} (G:ἅ n m)
def cu (F:ν (κ m)):κ F.card↪κ m:=
 F.equivFin.symm.toEmbedding.trans ⟨RA,ž⟩
def restrict (F:ν (κ m)):ἅ n F.card where
 Ἃ e:=G.Ἃ (cu F e)
 Ἄ e:=G.Ἄ (cu F e)
 loopless e:=G.loopless (cu F e)
def cR (F:ν (κ m)) (T:ν (κ F.card)):ν (κ m):=
 T.map (cu F)
def pG (F T:ν (κ m)):ν (κ F.card):=
 T.preimage (cu F) (cu F).injective.injOn
lemma vf (F:ν (κ m)) (e:κ F.card):cu F e∈F:=
 (F.equivFin.symm e).property
lemma nS (F:ν (κ m)) {e:κ m} (he:e∈F):
  ∃i:κ F.card,cu F i=e:=by
 refine ⟨F.equivFin ⟨e,he⟩,?_⟩
 change (F.equivFin.symm (F.equivFin ⟨e,he⟩)).val=e
 simp
lemma lift_univ (F:ν (κ m)):cR F ξ=F:=by
 ext e
 simp only[cR,WH,Α,ϱ]
 exact ⟨fun ⟨i,hi⟩=>hi▸vf F i,nS F⟩
lemma wA (F T:ν (κ m)) (hT:T⊆F):cR F (pG F T)=T:=by
 ext e
 simp only[cR,pG,WH,mem_preimage]
 refine ⟨fun ⟨i,hi,hie⟩=>hie▸hi,λhe=>?_⟩
 obtain ⟨i,rfl⟩:=nS F (hT he)
 exact ⟨i,he,rfl⟩
lemma lE (F:ν (κ m)) (T:ν (κ F.card)) (S:ν (κ n)):
  cR F ((G.restrict F).cut T S)=G.cut (cR F T) S:=by
 ext e
 simp only[cR,cut,WH,π]
 constructor
 ·rintro ⟨i,⟨hi,hc⟩,rfl⟩
  exact ⟨⟨i,hi,rfl⟩,hc⟩
 ·rintro ⟨⟨i,hi,rfl⟩,hc⟩
  exact ⟨i,⟨hi,hc⟩,rfl⟩
lemma jO (F:ν (κ m)) (T:ν (κ F.card)) (S:ν (κ n)):
  ((G.restrict F).cut T S).card=(G.cut (cR F T) S).card:=by
 rw[<-G.lE]
 exact (card_map _).symm
lemma dg (F:ν (κ m)) (T:ν (κ F.card)):
  (G.restrict F).Connected T↔G.Connected (cR F T):=by
 unfold Connected
 constructor<;>intro h S hS hS'
 ·rw[<-G.lE]
  exact map_nonempty.mpr (h S hS hS')
 ·apply (map_nonempty (f:=cu F)).mp
  change (cR F ((G.restrict F).cut T S)).Nonempty
  rw [G.lE]
  exact h S hS hS'
lemma mD (F:ν (κ m)) (T:ν (κ F.card)):
  (G.restrict F).SpanningTree T↔G.SpanningTree (cR F T):=by
 constructor
 ·rintro ⟨hc,yf⟩
  refine ⟨(G.dg F T).mp hc,?_⟩
  intro e he hh
  obtain ⟨i,hi,rfl⟩:=WH.mp he
  apply yf i hi
  apply (G.dg F (T.erase i)).mpr
  simpa only[cR,map_erase] using hh
 ·rintro ⟨hc,yf⟩
  refine ⟨(G.dg F T).mpr hc,?_⟩
  intro e he hh
  apply yf (cu F e) (WH.mpr ⟨e,he,rfl⟩)
  have hh':=(G.dg F (T.erase e)).mp hh
  simpa only[cR,map_erase] using hh'
lemma qg (F:ν (κ m)) {r:ℕ} (h:G.ar F r):
  (G.restrict F).ar ξ r:=by
 obtain ⟨T,hT,hd⟩:=h
 refine ⟨λi=>pG F (T i),λi=>⟨ô _,?_⟩,?_⟩
 ·apply (G.mD F _).mpr
  rw [wA F (T i) (hT i).1]
  exact (hT i).2
 ·intro i j hij
  exact disjoint_preimage (hd hij)
end ἀ.ἅ
end ἁ
namespace ἁ.ἀ.ἅ
open Finset
lemma wL (j:ℕ):∃R:ℕ,0<R∧
  ∀{n m r:ℕ} (G:ἅ n m),R<=r ->2<=n ->G.ar univ r ->
   ∃A:Finset (Fin m),G.Connected A∧
    ∀S:Finset (Fin n),S.Nonempty ->S≠univ ->
     ((G.cut A S).card:ζ)<=(3/4:ζ)^j*(G.cut univ S).card:=by
 induction j with
 | zero=>
  refine ⟨1,by decide,λ{n m r} G hr _ hp=>?_⟩
  obtain ⟨F,hF,_⟩:=hp
  let i:Fin r:=⟨0,hr⟩
  refine ⟨F i,(hF i).2.1,λS _ _=>?_⟩
  rw [pow_zero,one_mul]
  exact_mod_cast (show (G.cut (F i) S).card<=(G.cut univ S).card from
   card_le_card (filter_subset_filter _ (subset_univ (F i))))
 | succ j ih=>
  obtain ⟨R,hR,ze⟩:=ih
  obtain ⟨B,hB,yk⟩:=tw
  refine ⟨max B (4*R),by omega,λ{n m r} G hr hn hp=>?_⟩
  obtain ⟨yw,DL⟩:=yk r ((le_max_left _ _).trans hr)
  obtain ⟨A,hA,xS⟩:=DL n m G hn hp
  have BZ:(R:ζ)<=cG r:=by
   have hrr:(4*R:ζ)<=r:=by exact_mod_cast (le_max_right B (4*R)).trans hr
   linarith [yw.lower,(Nat.cast_nonneg R:(0:ζ)<=R)]
  obtain ⟨T,hT,ht⟩:=ze (G.restrict A) (Nat.cast_le.mp BZ) hn
   (G.qg A hA)
  refine ⟨cR A T,(G.dg A T).mp hT,λS hS hSu=>?_⟩
  have h₁:=ht S hS hSu
  rw [G.jO,G.jO,lift_univ]at h₁
  have h₂:((G.cut A S).card:ζ)<=(3/4:ζ)*(G.cut univ S).card:=by
   refine (xS S hS hSu).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
   linarith [yw.vP,yw.wS]
  rw[pow_succ,mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
lemma wY (ε:ζ) (hε:0<ε):∃k₀:ℕ,0<k₀∧
  ∀{n m k:ℕ} (G:ἅ n m),k₀<=k ->2<=n ->G.aC k ->
   ∃A:Finset (Fin m),G.Connected A∧
    ∀S:Finset (Fin n),S.Nonempty ->S≠univ ->
     ((G.cut A S).card:ζ)<=ε*(G.cut univ S).card:=by
 obtain ⟨j,hj⟩:=exists_pow_lt_of_lt_one hε (show (3/4:ζ)<1 by norm_num)
 obtain ⟨R,hR,ze⟩:=wL j
 refine ⟨2*R,by omega,λ{n m k} G hk hn hc=>?_⟩
 have hp:G.ar univ (k/2):=by
  apply G.jm (by omega) (by omega)
  exact λS hS hSu=>(by omega:2*(k/2)<=k).trans (hc S hS hSu)
 obtain ⟨A,hA,xS⟩:=ze G (by omega) hn hp
 exact ⟨A,hA,λS hS hSu=>(xS S hS hSu).trans
  (mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg _))⟩
end ἁ.ἀ.ἅ
namespace OMA.zj
open SimpleGraph
def Ἆ {V:Type*} (S:Set V):Set (Sym2 V):=
 {e| ∃u∈S,∃v∉S,s(u,v)=e}
@[simp] theorem cM {V:Type*} {S:Set V} {u v:V}:
  s(u,v)∈Ἆ S↔(u∈S∧v∉S)∨(v∈S∧u∉S):=by
 constructor
 ·rintro ⟨a,ha,b,hb,hab⟩
  rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩
  exacts [Or.inl ⟨ha,hb⟩,Or.inr ⟨ha,hb⟩]
 ·rintro (⟨hu,hv⟩| ⟨hv,hu⟩)
  ·exact ⟨u,hu,v,hv,rfl⟩
  ·exact ⟨v,hv,u,hu,Sym2.eq_swap⟩
def cut {V:Type*} (G:SimpleGraph V) (S:Set V):Set (Sym2 V):=
 G.edgeSet∩Ἆ S
lemma we {V:Type*} {G H:SimpleGraph V} (hle:H<=G) (S:Set V):
 cut H S⊆cut G S:=λ_ he=>⟨edgeSet_mono hle he.1,he.2⟩
lemma kP {V:Type*} {G:SimpleGraph V} {S:Set V} {u v:V}
  (h:G.Reachable u v) (hu:u∈S)
  (hS:∀⦃a b⦄,G.Adj a b ->a∈S ->b∈S):v∈S:=by
 rw[reachable_eq_reflTransGen]at h
 induction h with
 | refl=>exact hu
 | tail _ Jf ih=>exact hS Jf ih
lemma cS {V:Type*} [Finite V] (G:SimpleGraph V) (k:ℕ):
  G.IsEdgeConnected k↔
   ∀S:Set V,S.Nonempty ->Sᶜ.Nonempty ->k<=(cut G S).ncard:=by
 classical
 constructor
 ·intro h S ⟨u,hu⟩ ⟨v,hv⟩
  by_contra! hlt
  have hc:(cut G S).encard<(k:ℕ∞):=by
   rw[<-(Set.toFinite (cut G S)).cast_ncard_eq]
   exact_mod_cast hlt
  refine hv (kP (h u v hc) hu ?_)
  intro a b hab ha
  by_contra hb
  obtain ⟨hg,he⟩:=deleteEdges_adj.mp hab
  exact he ⟨hg,cM.mpr (Or.inl ⟨ha,hb⟩)⟩
 ·intro h u v X hX
  by_contra hnr
  let S:Set V:={w| (G.deleteEdges X).Reachable u w}
  have hs:cut G S⊆X:=by
   intro e he
   obtain ⟨a,ha,b,hb,rfl⟩:=he.2
   by_contra hn
   exact hb (Reachable.trans ha (deleteEdges_adj.mpr ⟨he.1,hn⟩).reachable)
  have hle:=h S ⟨u,Reachable.rfl⟩ ⟨v,hnr⟩
  have hkn:(k:ℕ∞)<=(cut G S).encard:=by
   rw[<-(Set.toFinite (cut G S)).cast_ncard_eq]
   exact_mod_cast hle
  exact (not_lt_of_ge (hkn.trans (Set.encard_mono hs))) hX
lemma tb {V:Type*} (G T:SimpleGraph V) (S:Set V):
  cut (G.deleteEdges T.edgeSet) S=cut G S\cut T S:=by
 rw[cut,edgeSet_deleteEdges]
 ext e
 simp only[cut,Set.mem_inter_iff,Set.mem_sdiff]
 tauto
lemma pn {V:Type*} [Finite V] {G T:SimpleGraph V} {k:ℕ} {ε:ζ}
  (hle:T<=G) (hG:G.IsEdgeConnected k)
  (ze:∀S:Set V,S.Nonempty ->Sᶜ.Nonempty ->
   ((cut T S).ncard:ζ)<=ε*(cut G S).ncard):
  (G.deleteEdges T.edgeSet).IsEdgeConnected ⌈(1 -ε)*(k:ζ)⌉₊:=by
 apply (cS _ _).mpr
 intro S hS hSc
 rw [tb,Nat.ceil_le]
 by_cases hε:ε<=1
 ·have xL:((cut G S\cut T S).ncard:ζ)+(cut T S).ncard=(cut G S).ncard:=by
   exact_mod_cast Set.ncard_sdiff_add_ncard_of_subset (we hle S)
  have hc:(k:ζ)<=(cut G S).ncard:=by
   exact_mod_cast (cS G k).mp hG S hS hSc
  refine (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hε)).trans ?_
  rw [sub_mul,one_mul]
  linarith only[xL,ze S hS hSc]
 ·exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg k)).trans
   (Nat.cast_nonneg _)
end OMA.zj
namespace OMA.zj
open SimpleGraph Finset ἁ.ἀ
private def eC {V I:Type*} (f:I ->Sym2 V) (A:Set I):SimpleGraph V:=
 fromEdgeSet (f '' A)
private lemma jl {V I:Type*} (f:I ->Sym2 V)
  (hf:∀i,¬(f i).IsDiag) (A:Set I):(eC f A).edgeSet=f '' A:=by
 rw[eC,edgeSet_fromEdgeSet]
 apply Disjoint.sdiff_eq_left
 apply Set.disjoint_left.mpr
 rintro _ ⟨i,_,rfl⟩ hd
 exact hf i hd
private lemma eD {n m:ℕ} (M:ἅ n m) (f:Fin m↪Sym2 (Fin n))
  (hf:∀i,s(M.Ἃ i,M.Ἄ i)=f i) (A:Finset (Fin m)) (S:Finset (Fin n)):
  (cut (eC f ↑A) (S:Set (Fin n))).ncard=(M.cut A S).card:=by
 have hf':∀i,¬(f i).IsDiag:=by
  intro i
  rw [<-hf i]
  simpa using M.loopless i
 have heq:cut (eC f ↑A) (S:Set (Fin n))=f '' (M.cut A S:Set (Fin m)):=by
  rw[cut,jl _ hf']
  ext e
  constructor
  ·rintro ⟨⟨i,hi,rfl⟩,hc⟩
   refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,rfl⟩
   rw [<-hf i,cM]at hc
   exact hc
  ·rintro ⟨i,hi,rfl⟩
   obtain ⟨hi,hc⟩:=mem_filter.mp hi
   refine ⟨⟨i,hi,rfl⟩,?_⟩
   rw [<-hf i,cM]
   exact hc
 rw[heq,Set.ncard_image_of_injective _ f.injective,Set.ncard_coe_finset]
private lemma nP {V:Type*} [Fintype V] (S:Set V)
  (hS:S.Nonempty) (hSc:Sᶜ.Nonempty):
  ∃F:Finset V,(F:Set V)=S∧F.Nonempty∧F≠Finset.univ:=by
 classical
 let F:=(Set.toFinite S).toFinset
 have hF:(F:Set V)=S:=(Set.toFinite S).coe_toFinset
 refine ⟨F,hF,?_,?_⟩
 ·obtain ⟨u,hu⟩:=hS
  exact ⟨u,show u∈(F:Set V) by rwa[hF]⟩
 ·intro hFu
  rw [<-hF,hFu,Finset.coe_univ,Set.compl_univ]at hSc
  exact Set.not_nonempty_empty hSc
private lemma tx {V:Type*} [Fintype V] {S:Finset V}
  (hS:S.Nonempty) (hSu:S≠Finset.univ):
  (S:Set V).Nonempty∧(S:Set V)ᶜ.Nonempty:=by
 refine ⟨hS,?_⟩
 by_contra h
 apply hSu
 ext x
 simp only[Finset.mem_univ,iff_true]
 by_contra hx
 exact h ⟨x,hx⟩
private lemma rv
  (ε:ζ) (hε:0<ε):∃k₀:ℕ,0<k₀∧
   ∀(k n:ℕ),k₀<=k ->2<=n ->∀G:SimpleGraph (Fin n),G.IsEdgeConnected k ->
    ∃T:SimpleGraph (Fin n),T<=G∧T.IsTree∧
     ∀S:Set (Fin n),S.Nonempty ->Sᶜ.Nonempty ->
      ((cut T S).ncard:ζ)<=ε*(cut G S).ncard:=by
 classical
 obtain ⟨k₀,Cl,ze⟩:=ἅ.wY ε hε
 refine ⟨k₀,Cl,?_⟩
 intro k n hk hn G hG
 have hne:Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
 let m:=Fintype.card G.edgeSet
 let e:Fin m≃G.edgeSet:=(Fintype.equivFin _).symm
 let f:Fin m↪Sym2 (Fin n):=e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
 have hfe:∀i,f i∈G.edgeSet:=λi=>(e i).property
 have hnd:∀i,¬(f i).IsDiag:=λi=>G.not_isDiag_of_mem_edgeSet (hfe i)
 have he:∀i,s((f i).out.1,(f i).out.2)=f i:=λi=>(f i).out_eq
 let M:ἅ n m:=⟨λi=>(f i).out.1,λi=>(f i).out.2,λi=>by
  have hi:=hnd i
  rwa [<-he i,Sym2.mk_isDiag_iff]at hi⟩
 have Cp:eC f (Finset.univ:Finset (Fin m))=G:=by
  apply edgeSet_inj.mp
  rw [jl _ hnd]
  ext a
  constructor
  ·rintro ⟨i,_,rfl⟩
   exact hfe i
  ·intro ha
   obtain ⟨i,hi⟩:=e.surjective ⟨a,ha⟩
   exact ⟨i,Finset.mem_univ i,congrArg Subtype.val hi⟩
 have hc:M.aC k:=by
  intro S hS hSu
  obtain ⟨hS',hSc⟩:=tx hS hSu
  rw [<-eD M f he,Cp]
  exact (cS G k).mp hG _ hS' hSc
 obtain ⟨A,hA,xS⟩:=ze M hk hn hc
 let H:=eC f (A:Set (Fin m))
 have hHG:H<=G:=by
  change fromEdgeSet _<=G
  rw [fromEdgeSet_le]
  rintro _ ⟨⟨i,_,rfl⟩,_⟩
  exact hfe i
 have hH:H.IsEdgeConnected 1:=(cS H 1).mpr (by
  intro S hS hSc
  obtain ⟨F,rfl,hF,hFu⟩:=nP S hS hSc
  rw [eD M f he]
  exact Finset.card_pos.mpr (hA F hF hFu))
 obtain ⟨T,hTH,hT⟩:=(hH.connected one_ne_zero).exists_isTree_le
 refine ⟨T,hTH.trans hHG,hT,?_⟩
 intro S hS hSc
 obtain ⟨F,rfl,hF,hFu⟩:=nP S hS hSc
 have ht:=xS F hF hFu
 rw [<-eD M f he,<-eD M f he,Cp]at ht
 exact (Nat.cast_le.mpr (Set.ncard_le_ncard (we hTH _))).trans ht
end OMA.zj
theorem OMA.solution : type_of% @OMA.S_mo_37782.main := by
 classical
 intro ε hε
 obtain ⟨k₀,Cl,ze⟩:=OMA.zj.rv ε hε
 refine ⟨k₀,Cl,λk n hk hn G hG=>?_⟩
 obtain ⟨T,hTG,hT,xS⟩:=ze k n hk hn G hG
 exact ⟨T,hTG,hT,_,Nat.le_ceil _,OMA.zj.pn hTG hG xS⟩
end
