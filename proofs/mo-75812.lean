import OMAStatements.S_mo_75812
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open AddCircle renaming norm_coe_eq_abs_iff->uz
open AddHom renaming coe_mk->qe
open AddSubgroup renaming mem_zmultiples_iff->uA,zmultiples->qf
open Bool renaming false_eq_true->eQ
open Bundle renaming RiemannianBundle->mg
open Bundle.Trivialization renaming continuousLinearMapAt_apply->v',linearMapAt_def_of_mem->w1
open Classical renaming choose->jc,choose_spec->jd
open ContDiff renaming sum->je
open ContDiffAt renaming comp->uC,contDiffWithinAt->qg,sum->kN
open Continuous renaming prodMk_right->gN,subtype_mk->oa
open ContinuousAt renaming comp->fO,comp_continuousWithinAt->uD
open ContinuousLinearEquiv renaming unitsEquivAut->qh
open ContinuousLinearMap renaming comp_apply->ir,contDiff->uE,id_apply->uF,inCoordinates->qi,inl->uG,norm_id->uH,opNorm_comp_le->qj,opNorm_le_bound->mh,smulRight->uI,smulRight_apply->uJ,toNormedAddCommGroup->qk,toNormedSpace->uK,zero_comp->uL
open ContinuousOn renaming const_smul->uM,measurable_piecewise->jf
open EMetricSpace renaming ofRiemannianMetric->uN
open ENNReal renaming add_lt_top->ql,add_ne_top->uO,coe_one->uQ,continuous_ofReal->qm,lintegral_mul_le_Lp_mul_Lq->uR,mul_lt_top->uS,mul_rpow_of_nonneg->mj,mul_top->kO,ofReal->L,ofReal_add->e7,ofReal_coe_nnreal->ml,ofReal_eq_ofReal_iff->uT,ofReal_eq_zero->qn,ofReal_le_iff_le_toReal->uU,ofReal_le_ofReal->bB,ofReal_le_ofReal_iff->gj,ofReal_lt_ofReal_iff->it,ofReal_lt_top->dY,ofReal_mul->aQ,ofReal_natCast->jg,ofReal_ne_top->fk,ofReal_ofNat->jR,ofReal_one->ob,ofReal_pos->kQ,ofReal_pow->iu,ofReal_rpow_of_nonneg->oc,ofReal_sum_of_nonneg->qo,ofReal_toReal->od,ofReal_zero->uV,one_lt_top->oe,one_ne_top->og,rpow_add_of_nonneg->qp,rpow_le_rpow->uW,rpow_mul->uX,rpow_natCast->oh,sum_lt_top->uY,toReal->wd,toReal_add->qq,toReal_eq_zero_iff->qr,toReal_mono->iv,toReal_nonneg->oi,toReal_ofReal->f7,toReal_one->oj,toReal_pos->uZ,zero_lt_top->u'
open EuclideanSpace renaming equiv->v0,inner_eq_star_dotProduct->qs,norm_eq->bC,single->aU,volume_preserving_symm_measurableEquiv_toLp->v1
open Fin renaming ne_of_val_ne->qt,prod_univ_three->d9,sum_univ_four->kR,sum_univ_three->cR,sum_univ_two->kS
open Finset renaming Icc->mm,add_sum_erase->eB,card_empty->v2,card_univ->kT,cons_induction->v3,induction_on->om,inf'_le->ok,le_sup'->gk,lt_inf'_iff->ol,measurableSet_biUnion->v4,measurable_sum->v5,mem_Icc->oo,mem_attach->qu,mem_cons_of_mem->qv,mem_cons_self->v6,mem_erase->ev,mem_filter->kU,mem_image->v7,mem_image_of_mem->v8,mem_insert->kV,mem_insert_of_mem->jS,mem_insert_self->mn,mem_singleton->v9,mem_univ->bQ,mk_mem_product->va,mul_sum->eg,not_nonempty_iff_eq_empty->vc,one_le_card->vd,prod_const->kW,prod_nonneg->ve,prod_pos->vg,set_biUnion_insert->vh,single_le_sum->eC,sum_add_distrib->gO,sum_apply->kX,sum_comm->vi,sum_congr->cC,sum_cons->qw,sum_const->gl,sum_const_zero->vj,sum_eq_single->jT,sum_eq_zero->cH,sum_erase_eq_sub->jh,sum_insert->qx,sum_ite_mem->vk,sum_le_sum->d4,sum_mul->mo,sum_mul_sq_le_sq_mul_sq->vm,sum_nonneg->fl,univ->ci,univ_inter->vn,univ_nonempty->vo
open Fintype renaming card_bool->vp,card_fin->kY,card_pi->kZ,card_prod->vq,mem_piFinset->qy,piFinset->qz
open Function renaming Injective->qA,Surjective->vr,comp->vs,comp_apply->mq,comp_def->vt,comp_id->gm,id_comp->gn,uncurry->vu
open Function.LeftInverse renaming injective->vv
open HasCompactSupport renaming of_support_subset_isCompact->qB
open HasDerivAt renaming comp->qC,fun_sum->qD,sum->vw
open HasFDerivAt renaming sum->vx
open Int renaming cast_abs->k',cast_sub->qE,eq_zero_of_abs_lt_dvd->qF,floor_add_intCast->qG,fract->go,fract_lt_one->l1,fract_nonneg->l2,one_le_abs->iw
open IsCompact renaming exists_bound_of_continuousOn->wa,measure_lt_top->we
open IsOpen renaming mem_nhds->wc
open IsPathConnected renaming isConnected->vz
open LinearMap renaming coe_mk->qJ,coe_toContinuousLinearMap'->qI,toContinuousLinearMap->jU
open LipschitzOnWith renaming of_dist_le_mul->vA
open List renaming isChain_cons_cons->mr,isChain_singleton->qK,length_cons->qL
open List.IsChain renaming append->vB
open Manifold renaming pathELength->gQ
open Matrix renaming cons_val->gp,cons_val_fin_one->vC,cons_val_one->fw,cons_val_zero->fm
open Measurable renaming ennreal_ofReal->wb,lintegral_prod_right'->w9,piecewise->vD,prodMk->ms
open MeasurableEquiv renaming finTwoArrow->qM,piFinSuccAbove->qN,prodAssoc->qO,refl->qP,toLp->qQ
open MeasurableSet renaming biUnion->vF,disjointed->vG,empty->vH,iInter->jV,iUnion->mu,subtype_image->vI,univ->qR
open MeasureTheory renaming Integrable->c7,IntegrableOn->ah,Ioc_ae_eq_Icc->os,IsFiniteMeasure->da,Measure->bD,MeasurePreserving->ix,MemLp->eR,ae_eq_set->l6,ae_iff->l7,ae_of_all->be,ae_restrict_iff'->dE,hasFiniteIntegral_iff_ofReal->iy,integrableOn_const->gT,integrable_const->eS,integrable_indicator_iff->gU,integrable_map_measure->qV,integral_Icc_eq_integral_Ioc->ot,integral_add->eD,integral_add_left_eq_self->qW,integral_congr_ae->ou,integral_const->gV,integral_const_mul->db,integral_eq_lintegral_pos_part_sub_lintegral_neg_part->qX,integral_eq_of_hasDerivAt_off_countable_of_le->vL,integral_iUnion_fintype->fx,integral_indicator->fQ,integral_mono->l8,integral_nonneg->cY,integral_sub->l9,lintegral_add_left->jX,lintegral_add_left'->jW,lintegral_congr->cg,lintegral_const->fR,lintegral_const_mul->eh,lintegral_const_mul''->fn,lintegral_indicator->dF,lintegral_indicator_one->qY,lintegral_lintegral_swap->eT,lintegral_map->ov,lintegral_map'->oq,lintegral_mono->gW,lintegral_mono'->my,lintegral_mono_ae->jY,lintegral_mono_set->jl,lintegral_mul_const->iz,lintegral_prod->gX,lintegral_smul_measure->la,lintegral_union->mz,measurePreserving_add_left->ow,measure_biUnion_finset_le->ox,measure_empty->lb,measure_iUnion->qZ,measure_iUnion_fintype_le->iA,measure_mono->bH,measure_mono_null->jZ,measure_ne_top->r0,measure_union_le->gq,memLp_const->k0,memLp_two_iff_integrable_sq->eU,norm_integral_le_integral_norm->lc,ofReal_integral_eq_lintegral_ofReal->cP,setIntegral_congr_fun->cZ,setIntegral_congr_set->mA,setIntegral_const->oy,setIntegral_le_integral->k1,setIntegral_mono_on->gY,setIntegral_mono_set->dM,setIntegral_union->ld,setLIntegral_congr->r1,setLIntegral_congr_fun->dc,setLIntegral_le_lintegral->oz,setLIntegral_mono'->e9,volume->vM,volume_pi->mB,volume_preserving_finTwoArrow->r3
open MeasureTheory.Integrable renaming add->qH,mono'->ji,of_bound->l3
open MeasureTheory.IntegrableOn renaming congr_fun->vy,mono_set->op
open MeasureTheory.Measure renaming addHaarScalarFactor->l4,addHaar_smul->vJ,hausdorffMeasure->dk,hausdorffMeasure_zero_or_top->vK,isAddLeftInvariant_eq_smul_of_regular->qS,le_iff->mv,map->fP,map_apply->l5,map_apply_of_aemeasurable->gR,measurePreserving_neg->qT,pi_pi->mw,real->e8,restrict_apply->jk,restrict_apply'->jj,restrict_apply_univ->co,restrict_congr_set->mx,restrict_restrict->qU,smul_apply->gS
open MeasureTheory.MeasureSpace renaming volume->M
open Metric renaming ball->bw,ball_subset_ball->gr,closedBall->k2,eball->dN,isCompact_of_isClosed_isBounded->oA,isOpen_ball->ei,isOpen_iff->iB,mem_ball->dy,mem_ball_self->dG,mem_closedBall->gZ,mem_nhds_iff->vN
open Module renaming finrank->r4,finrank_self->vO
open MulZeroClass renaming zero_mul->k3
open NNReal renaming coe_le_coe->vP,coe_nonneg->vQ,coe_one->vS
open Nat renaming cast_nonneg->fo,cast_pos->f8,cast_pow->mC,le_succ->r5
open Norm renaming norm->U
open NormedSpace renaming isVonNBounded_ball->vT
open OpenPartialHomeomorph renaming extend_coe->fS,extend_coe_symm->fT,refl->iC,refl_symm->jm,symm_symm->vU,trans_apply->oB
open Option renaming mem_def->r6
open Or renaming inl->cI,inr->cp
open Pi renaming add_apply->jn,pow_apply->lf,single_apply->oC
open PiLp renaming add_apply->dd,continuousLinearEquiv->r7,continuous_apply->ba,continuous_toLp->g',inner_apply->r8,neg_apply->r9,norm_apply_le->de,single_apply->ra,smul_apply->dz,sub_apply->dZ,volume_preserving_toLp->h5
open Prod renaming fst->ea,snd->fy
open Quotient renaming exists_rep->fz
open QuotientAddGroup renaming continuous_mk->vV,mk_add->hD,mk_sub->vW,mk_zero->lg
open Real renaming coe_toNNReal->rb,contDiffAt_sqrt->rc,continuous_sqrt->mD,dist_eq->mE,exp->oD,mul_rpow->oE,norm_eq_abs->an,norm_of_nonneg->aJ,rpow_le_rpow->mF,rpow_mul->d5,rpow_natCast->dg,rpow_nonneg->lh,rpow_one->li,rpow_two->oF,smoothTransition->b',sq_sqrt->b5,sqrt_le_sqrt->lj,sqrt_nonneg->lk,sqrt_one->k4,sqrt_pos->fU,sqrt_sq->iD,sqrt_sq_eq_abs->hG,volume_Icc->f9,volume_Ioo->rd
open Real.HolderConjugate renaming two_two->iE
open Relation renaming ReflTransGen->mG
open Relation.ReflTransGen renaming refl->vX
open RingHom renaming id_apply->vY
open Set renaming Icc->Y,Icc_subset_Icc->jo,Ioo->aw,Ioo_subset_Icc_self->bl,MapsTo->hH,countable_empty->fA,countable_iUnion->oG,disjoint_left->ej,ext_iff->rg,iUnion_iUnion_eq_or_left->rh,iUnion_subset->iF,image_mono->mH,indicator_of_mem->aG,indicator_of_notMem->bq,inter_comm->ri,inter_eq_left->oH,inter_subset_left->hI,inter_subset_right->hJ,mapsTo_image->mI,mem_iUnion->c2,mem_iUnion₂->gs,mem_image->rj,mem_image_of_mem->ew,mem_inter_iff->oI,mem_preimage->ll,mem_singleton_iff->rk,mem_union->oJ,mem_univ->eE,piecewise_eq_of_mem->iG,range->fV,range_id->fW,sdiff_eq_empty->lm,subset_univ->jp,univ->c4
open Subtype renaming val->mJ
open Sum renaming inl->hO,inr->fp
open TangentBundle renaming symmL_trivializationAt_eq_core->vZ
open TopologicalSpace renaming isOpen_iUnion_countable->oK
open WithLp renaming equiv_symm_apply->bV,toLp->k5
open WithTop renaming coe_le_coe->k6
open _root_ renaming AEMeasurable->eF,BddAbove->mL,Bool->aq,BorelSpace->jq,ChartedSpace->ln,CompactSpace->lp,ContDiff->dB,ContDiffAt->cw,ContDiffOn->fX,ContMDiff->bR,ContMDiffAt->gu,ContMDiffOn->oL,Continuous->aE,ContinuousAt->dl,ContinuousOn->aA,ContinuousWithinAt->hW,Convex->fZ,DecidableEq->mM,Disjoint->dO,EMetricSpace->jr,EuclideanSpace->cr,Fin->bE,Finset->cs,HasCompactSupport->rl,HasDerivAt->bg,HasDerivWithinAt->rm,HasFDerivAt->ek,Icc_mem_nhds->k7,Ioo_mem_nhds->mN,IsClosed->lq,IsCompact->eG,IsContMDiffRiemannianBundle->oM,IsContinuousRiemannianBundle->oN,IsManifold->oO,IsOpen->bW,IsPathConnected->rn,IsPreconnected->ro,Joined->lr,JoinedIn->g1,LipschitzOnWith->gv,MDifferentiableAt->ex,Measurable->aj,MeasurableSet->aM,MeasurableSpace->gx,NNReal->ls,NormedAddCommGroup->rp,Pairwise->eH,SecondCountableTopology->rq,Set->a9,TangentSpace->aS,TopologicalSpace->mO,WithTop->lu,abs_add_le->oP,abs_div->hX,abs_le->bS,abs_lt->ct,abs_mul->cS,abs_neg->k8,abs_nonneg->bX,abs_of_neg->eI,abs_of_nonneg->dP,abs_of_nonpos->rr,abs_of_pos->bx,abs_real_inner_le_norm->oQ,abs_sub_comm->mP,abs_sub_le->mQ,abs_sub_round->fa,abs_zero->gy,absurd->gz,add_assoc->oR,add_comm->hY,add_div->k9,add_le_add->cx,add_le_add_left->rs,add_le_add_right->iH,add_nonneg->fb,add_sub_cancel->g2,add_sub_cancel_left->c',add_sub_sub_cancel->lv,add_zero->dU,chartAt_self_eq->js,congrArg->ao,contDiffAt_const->fq,contDiffAt_id->mR,contDiffGroupoid->rt,contDiff_const->dH,contDiff_id->g3,contMDiffAt_iff->oS,continuousAt_const->oT,continuousOn_const->cD,continuousOn_id->i0,continuousOn_iff_continuous_domRestrict->lw,continuousOn_snd->oU,continuousOn_univ->mS,continuousWithinAt_const->ru,continuous_abs->iI,continuous_const->P,continuous_finsetSum->ka,continuous_fst->cj,continuous_id->bI,continuous_if_le->rv,continuous_iff_continuousAt->mT,continuous_norm->bs,continuous_pi->i4,continuous_snd->d6,continuous_subtype_val->cy,convex_ball->oV,csSup_le->lx,deriv->aN,derivWithin_of_mem_nhds->rx,dif_neg->fB,dif_pos->bh,differentiableAt_const->oW,disjoint_iff_inf_le->ry,dist->af,dist_eq_norm->bJ,dist_le_zero->rz,dist_nonneg->fr,dist_self_add_left->rA,dist_triangle->jt,dist_zero_right->g4,div_div->oX,div_eq_iff->rB,div_eq_inv_mul->mU,div_eq_mul_inv->rC,div_le_div_iff_of_pos_right->rD,div_le_div_iff₀->kb,div_le_div_of_nonneg_right->g5,div_le_iff₀->eV,div_le_one->g6,div_le_one_of_le₀->rE,div_le_self->mV,div_lt_div_iff₀->eJ,div_lt_iff₀->kc,div_lt_one->rF,div_mul_cancel₀->fC,div_mul_eq_mul_div->rG,div_nonneg->mW,div_pow->ly,dotProduct->rH,edist->br,edist_comm->oY,edist_dist->g7,edist_self->oZ,edist_triangle->o',eq_or_lt_of_le->rI,exists_nat_gt->p4,exists_prop->rJ,expNegInvGlue->dq,extChartAt->dV,fderiv->W,fderivWithin->i5,fderivWithin_univ->g8,fderiv_comp->iJ,fderiv_const_apply->rK,fderiv_id->rL,frontier->gA,gt_mem_nhds->mX,half_le_self->lz,half_lt_self->rN,half_pos->i6,hasDerivAt_const->g9,hasDerivAt_id->d',hasDerivAt_inv->p5,hasDerivAt_pow->rO,hasDerivWithinAt_const->rP,hasFDerivAt_const->ke,hasFDerivAt_id->gB,hnot->gC,hom_trivializationAt_apply->rQ,if_neg->e0,if_pos->cu,inner->cv,innerSL->mY,inner_add_left->rR,inner_zero_left->rS,interior->mZ,interior_subset->i7,intervalIntegrable_iff_integrableOn_Icc_of_le->m',inv_inv->lA,inv_mul_cancel_left₀->kf,inv_mul_cancel₀->lB,inv_mul_le_iff₀->kg,inv_mul_lt_iff₀->el,inv_ne_zero->n0,inv_nonneg->bY,inv_pos->fc,inv_pow->dQ,inv_smul_smul₀->ju,isBounded_iff_forall_norm_le->p6,isClosed_eq->p7,isClosed_le->cb,isCompact_Icc->dI,isCompact_closedBall->gD,isCompact_iff_compactSpace->rT,isCompact_univ->iL,isOpen_biUnion->rU,isOpen_iInter_of_finite->kh,isOpen_iUnion->rV,isOpen_lt->a',joinedIn_univ->p8,le_abs->n4,le_abs_self->p9,le_add_of_nonneg_left->rW,le_add_of_nonneg_right->pa,le_antisymm->fd,le_csSup->ki,le_div_iff₀->ce,le_inv_mul_iff₀->rX,le_max_left->cJ,le_max_right->cE,le_min->fs,le_mul_of_one_le_left->kj,le_of_abs_le->jv,le_of_eq->n5,le_of_forall_gt_imp_ge_of_dense->rY,le_of_not_ge->pb,le_of_not_gt->ga,le_of_sq_le_sq->cq,le_or_gt->pc,le_rfl->bz,le_sub_iff_add_le->kk,le_top->fD,le_total->lC,le_trans->b3,lt_div_iff₀->n6,lt_irrefl->lD,lt_mem_nhds->iM,lt_min->lE,lt_of_eq_of_lt->rZ,lt_of_le_of_lt->aW,lt_of_le_of_ne->dr,lt_of_lt_of_le->bF,lt_of_mul_lt_mul_left->r',lt_of_not_ge->em,lt_or_gt_of_ne->fE,lt_top_iff_ne_top->kl,lt_trans->dJ,lt_trichotomy->pd,map_smul->km,map_zero->i8,max_eq_left->iN,max_eq_right->gE,max_le->ft,measurableSet_Icc->ap,measurableSet_Ioc->s6,measurableSet_Ioo->gb,measurable_const->bj,measurable_const_mul->s7,measurable_fst->aX,measurable_id->dC,measurable_snd->bm,measurable_swap->s8,mem_nhdsWithin->s9,mfderiv->b8,mfderiv_comp->lF,min_eq_left->jw,min_eq_right->i9,min_le_left->ey,min_le_max->pe,min_le_right->fe,modelWithCornersSelf_coe->fF,modelWithCornersSelf_coe_symm->gc,mul_add->jx,mul_assoc->e3,mul_comm->eK,mul_div_cancel_left₀->pf,mul_div_cancel₀->n7,mul_inv_cancel_left₀->eW,mul_inv_cancel₀->kn,mul_le_mul->ez,mul_le_mul'->mK,mul_le_mul_left->sa,mul_le_mul_of_nonneg_left->au,mul_le_mul_of_nonneg_right->c8,mul_le_mul_right->dh,mul_le_of_le_one_left->lG,mul_le_of_le_one_right->sb,mul_le_one₀->n8,mul_left_cancel₀->sc,mul_lt_mul_of_pos_left->n9,mul_ne_zero->sd,mul_neg->pg,mul_nonneg->aI,mul_one->cz,mul_one_div->eX,mul_pos->en,mul_pow->aV,mul_zero->dR,ne_top_of_le_ne_top->lH,neg_one_mul->ko,nhdsWithin_le_iff->se,nhdsWithin_le_nhds->sf,nonpos_iff_eq_zero->sg,norm->iO,norm_add_le->iP,norm_add_sq_real->na,norm_eq_zero->sh,norm_ne_zero_iff->nb,norm_nonneg->bn,norm_pos_iff->gd,norm_smul->aT,norm_sub_le->iR,norm_sub_rev->lI,norm_sub_sq_real->si,norm_zero->fG,not_le->cK,not_lt->cF,nsmul_eq_mul->ia,ofReal_norm->jy,one_div->lJ,one_div_le_one_div_of_le->gF,one_div_lt_one_div_of_lt->ib,one_div_nonneg->sj,one_div_pos->sk,one_le_div->lK,one_le_two->nc,one_mul->bM,one_ne_zero->cG,one_pow->ph,one_smul->lL,pos_of_mul_pos_right->sl,pow_le_pow_left₀->aK,pow_lt_pow_left₀->eY,pow_mul->kp,pow_ne_zero->sm,pow_nonneg->gG,pow_pos->fu,real_inner_comm->nd,real_inner_self_eq_norm_sq->nf,real_inner_smul_left->ng,real_inner_smul_right->kq,round->ch,round_eq->kr,sSup->iS,segment->pj,smul_eq_mul->bo,smul_inv_smul₀->dW,smul_smul->nh,some->ks,sq_abs->ak,sq_eq_sq_iff_eq_or_eq_neg->lM,sq_eq_sq₀->eZ,sq_le_sq->kt,sq_nonneg->aa,sq_pos_of_ne_zero->ic,sq_pos_of_pos->ae,sub_add_eq_sub_sub->sn,sub_div->ni,sub_eq_add_neg->so,sub_mul->pk,sub_ne_zero->lN,sub_nonneg->iT,sub_nonpos->sp,sub_pos->bZ,sub_self->lO,sub_sub_sub_cancel_right->nj,sub_zero->e',trivializationAt->jz,two_ne_zero->sr,uniqueDiffWithinAt_Ici->ss,uniqueDiffWithinAt_Iic->st,unitInterval->f0,writtenInExtChartAt->eb,zero_add->gg,zero_le_one->bN,zero_lt_one->ie,zero_pow->nk,fderiv->C,Real->R,Nat->N,Int->Z
open Bundle Manifold MeasureTheory Set Metric Filter Topology
open scoped Bundle ContDiff Manifold ENNReal Topology Pointwise
noncomputable section
namespace Q
abbrev V:=ℝ≥0∞
abbrev T:=true
abbrev F:=false
abbrev F2:=Fin 2
abbrev S:=Fin 3
abbrev F4:=Fin 4
abbrev M3:=𝓡 3
abbrev M1:=𝓘(ℝ,ℝ)
abbrev K(k:N):=Fact (10≤k)
lemma o0{k}[K k]:10≤k:=Fact.out
abbrev vR{α}[MeasureSpace α]:=Measure.restrict (volume:Measure α)
lemma fY{ι}{s:Finset ι}{f:ι->R}:0≤∑i∈s,f i^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
lemma kP{k}[K k]:(0:R)<k:=Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by norm_num) (o0 (k:=k)))
lemma iY{α}[MeasurableSpace α]{μ:Measure α}{f:α->R}:0≤∫x,f x^2 ∂μ:=integral_nonneg fun _=>sq_nonneg _
lemma aY{α}[MeasurableSpace α]{μ:Measure α}{f:α->R}:∀ᵐ x ∂μ,0≤f x^2:=ae_of_all _ fun _=>sq_nonneg _
lemma iK{α E}[MeasurableSpace α][TopologicalSpace α][OpensMeasurableSpace α][T2Space α][NormedAddCommGroup E]{f:α->E}{s}{μ:Measure α}[IsFiniteMeasureOnCompacts μ](h:ContinuousOn f s)(k:IsCompact s):IntegrableOn f s μ:=h.integrableOn_compact k
abbrev tL:=(WithLp.equiv 2 (S->R)).symm
abbrev t4:=(WithLp.equiv 2 (F4->R)).symm
abbrev t2:=(WithLp.equiv 2 (F2->R)).symm
abbrev iQ:=Set.Icc (1/2:R) (3/4)
abbrev pA:=PiLp.continuous_apply 2 (fun _:S=>R)
abbrev dA:=@DifferentiableAt R _
abbrev E:=cr R (S)
abbrev E4:=cr R (F4)
def B(a b c:R):E:=tL ![a,b,c]
lemma kE(a b c:R):B a b c 0=a:=rfl
lemma kC(a b c:R):B a b c 1=b:=rfl
lemma kD(a b c:R):B a b c 2=c:=rfl
lemma cT:aE (fun p:(R × R) × R=>B p.1.1 p.1.2 p.2):=by
 refine (g' 2 (fun _:S=>R)).comp (i4 fun i=>?_)
 fin_cases i
 . exact cj.comp cj
 . exact d6.comp cj
 . exact d6
lemma bA(x:E):(U x)^2=x 0^2+x 1^2+x 2^2:=by
 rw[bC,b5 fY];simp[cR]
def jD:(R × R) × R ≃ᵐ E:=(qO.trans (((qP R).prodCongr (@qM R _).symm).trans (qN (fun _:S=>R) 0).symm)).trans (qQ 2 (S->R))
lemma sK(p:(R × R) × R):jD p=B p.1.1 p.1.2 p.2:=by
 ext i;fin_cases i<;>rfl
lemma tq:ix jD M M:=by
 have b:ix qO (M:bD ((R × R) × R)) (M:bD (R × (R × R))):=volume_preserving_prodAssoc;have a:ix ((qP R).prodCongr (@qM R _).symm) (M:bD (R × (R × R))) (M:bD (R × (F2->R))):=(MeasurePreserving.id M).prod (r3 R).symm;have d:ix (qN (fun _:S=>R) 0).symm M M:=(volume_preserving_piFinSuccAbove (fun _:S=>R) 0).symm;have c:ix (qQ 2 (S->R)) M M:=(v1 (S)).symm;exact (b.trans (a.trans d)).trans c
lemma gI{f:E->V}(d:aj f): ∫⁻x:E,f x=∫⁻a:R,∫⁻b:R,∫⁻c:R,f (B a b c):=by
 rw[<-tq.lintegral_comp d];have g:=gX (μ:=(M:bD (R × R))) (ν:=(M:bD R)) (f∘jD) (d.comp jD.measurable).aemeasurable;have e:=gX (μ:=(M:bD R)) (ν:=(M:bD R)) (fun h:R × R=>∫⁻c:R,f (jD (h,c))) (w9 (d.comp jD.measurable)).aemeasurable;exact g.trans (e.trans (by simp only[sK]))
lemma nI{b:Type*}[gx b]{μ:bD b}{f g:b->V}(i:aj f)(d:aj g): ∫⁻x,(f x*g x)^(1/2:R)∂μ ≤(∫⁻x,f x∂μ)^(1/2:R)*(∫⁻x,g x∂μ)^(1/2:R):=by
 have c:(fun x=>(f x*g x)^(1/2:R)) = fun x=>f x^(1/2:R)*g x^(1/2:R):=by
  ext x;exact mj (f x) (g x) (by norm_num)
 rw[c];have a:=uR μ iE (i.pow_const (1/2:R)).aemeasurable (d.pow_const (1/2:R)).aemeasurable;have e:∀h:b->V,(fun x=>(h x^(1/2:R))^(2:R))=h:=by
  intro h;ext x;rw[<-uX];norm_num
 simp only[Pi.mul_apply,e] at a;simpa only[lJ] using a
lemma tp{F₁ F₂ e:R × R->V}(m:aj F₁)(q:aj F₂)(o:aj e): ∫⁻a:R,∫⁻b:R,∫⁻c:R,(F₁ (b,c)*F₂ (a,c)*e (a,b))^(1/2:R) ≤(∫⁻p,F₁ p)^(1/2:R)*(∫⁻p,F₂ p)^(1/2:R) *(∫⁻p,e p)^(1/2:R):=by
 let d:R:=(1:R)/2;have r:0≤d:=by norm_num
 calc
  ∫⁻a:R,∫⁻b:R,∫⁻c:R,(F₁ (b,c)*F₂ (a,c)*e (a,b))^d ≤ ∫⁻a:R,∫⁻b:R,e (a,b)^d *((∫⁻c,F₁ (b,c))^d*(∫⁻c,F₂ (a,c))^d):=by
   refine gW fun a=>gW fun b=>?_;have h:aj (fun c=>F₁ (b,c)):=m.comp (bj.prodMk dC);have i:aj (fun c=>F₂ (a,c)):=q.comp (bj.prodMk dC);have f:(fun c=>(F₁ (b,c)*F₂ (a,c)*e (a,b))^d) = fun c=>e (a,b)^d*(F₁ (b,c)*F₂ (a,c))^d:=by
    ext c;rw[mj _ _ r,eK]
   rw[f,eh _ (by exact (h.fun_mul i).pow_const d)];exact dh (nI h i) _
  _≤∫⁻a:R,(∫⁻c,F₂ (a,c))^d *((∫⁻b,e (a,b))^d*(∫⁻p,F₁ p)^d):=by
   refine gW fun a=>?_;have f:(fun b=>e (a,b)^d *((∫⁻c,F₁ (b,c))^d*(∫⁻c,F₂ (a,c))^d)) = fun b=>(∫⁻c,F₂ (a,c))^d *(e (a,b)*∫⁻c,F₁ (b,c))^d:=by
    ext b;rw[mj _ _ r];ring
   have g:aj (fun b=>e (a,b)):=o.comp (bj.prodMk dC);have j:aj (fun b=>∫⁻c,F₁ (b,c)):=w9 m;have l:∫⁻p:R × R,F₁ p=∫⁻b:R,∫⁻c:R,F₁ (b,c):=gX (μ:=M) (ν:=M) F₁ m.aemeasurable;rw[f,eh _ ((g.fun_mul j).pow_const d),l];exact dh (nI g j) _
  _≤(∫⁻p,F₁ p)^d*(∫⁻p,F₂ p)^d*(∫⁻p,e p)^d:=by
   have k:aj (fun a=>∫⁻c,F₂ (a,c)):=w9 q;have g:aj (fun a=>∫⁻b,e (a,b)):=w9 o;have f:(fun a=>(∫⁻c,F₂ (a,c))^d *((∫⁻b,e (a,b))^d*(∫⁻p,F₁ p)^d)) = fun a=>(∫⁻p,F₁ p)^d *((∫⁻c,F₂ (a,c))*(∫⁻b,e (a,b)))^d:=by
    ext a;rw[mj _ _ r];ring
   have s:∫⁻p:R × R,F₂ p=∫⁻a:R,∫⁻c:R,F₂ (a,c):=gX (μ:=M) (ν:=M) F₂ q.aemeasurable;have n:∫⁻p:R × R,e p=∫⁻a:R,∫⁻b:R,e (a,b):=gX (μ:=M) (ν:=M) e o.aemeasurable;rw[f,eh _ ((k.fun_mul g).pow_const d),s,n,e3];exact dh (nI k g) _
lemma iU{f g:R->R}{a b:R}(d:a≤b)(o:aA f (Y a b))(j:ah g (Y a b)){c:a9 R}(q:c.Countable)(n:∀t∈aw a b\c,dA f t/\|aN f t|≤g t):
 |f b-f a|≤∫t in Y a b,g t:=by
 have i:∀ᵐ t:R,t∉c:=by
  rw[l7];simpa using q.measure_zero M
 have k:ah (aN f) (Y a b):=by
  refine j.mono' (aestronglyMeasurable_deriv f _) ?_;rw[dE ap];have r:∀ᵐ t:R,t≠a:=by simp[l7]
  have s:∀ᵐ t:R,t≠b:=by simp[l7]
  filter_upwards[r,s,i] with t p m e h
  simpa[an] using (n t ⟨⟨dr h.1 p.symm,dr h.2 m⟩,e⟩).2
 have l:∫t in a..b,aN f t=f b-f a:=vL f (aN f) d q o (fun t h=>(n t h).1.hasDerivAt) ((m' d).mpr k);rw[<-l,intervalIntegral.integral_of_le d,mx os]
 calc
  |∫t in Y a b,aN f t| ≤ ∫t in Y a b,|aN f t|:=by
   simpa[an] using lc (aN f)
  _≤∫t in Y a b,g t:=by
   rw[<-mx Ioo_ae_eq_Icc];refine integral_mono_ae (k.mono_set bl).norm (j.mono_set bl) ?_;exact (dE gb).mpr (i.mono fun t e h=>(n t ⟨h,e⟩).2)
def eo(u e:E->R)(f:a9 E):Prop:=aA u f/\aj e/\(∀x,0≤e x)/\(∀b c:R,∃d:a9 R,d.Countable/\ ∀t∉d,B t b c∈mZ f → dA (fun s=>u (B s b c)) t/\
 |aN (fun s=>u (B s b c)) t|≤e (B t b c))/\
 (∀a c:R,∃d:a9 R,d.Countable/\ ∀t∉d,B a t c∈mZ f → dA (fun s=>u (B a s c)) t/\
  |aN (fun s=>u (B a s c)) t|≤e (B a t c))/\
 (∀a b:R,∃d:a9 R,d.Countable/\ ∀t∉d,B a b t∈mZ f → dA (fun s=>u (B a b s)) t/\
  |aN (fun s=>u (B a b s)) t|≤e (B a b t))
lemma u9{u k:E->R}{j:R}(hR:0<j)(a2:∀x:E,j≤|x 0|\/j≤|x 1|\/j≤|x 2|->u x=0)(b0:c7 (fun x:E=>k x^2))(l:eo u k c4): (∫x:E,u x^6)^(1/3:R)≤16*∫x:E,k x^2:=by
 have a3:aE u:=mS.mp l.1;have ab:eG {x:E | |x 0|≤j/\|x 1|≤j/\|x 2|≤j}:=by
  refine oA ?_ ?_
  ·have hc:∀i:S,lq {x:E | |x i|≤j}:=fun i=>cb (iI.comp (ba 2 _ i)) P
   exact (hc 0).inter ((hc 1).inter (hc 2))
  ·rw[p6]
   refine⟨2*j,fun x hx=>?_⟩;have h0:x 0^2≤j^2:=kt.mpr (by simpa[bx hR] using hx.1);have h1:x 1^2≤j^2:=kt.mpr (by simpa[bx hR] using hx.2.1);have h2:x 2^2≤j^2:=kt.mpr (by simpa[bx hR] using hx.2.2);have gP:(U x)^2≤(2*j)^2:=by rw[bA];nlinarith[aa j]
   exact cq gP (by positivity)
 have cV:rl u:=by
  refine qB ab fun x hx=>?_;refine⟨?_,?_,?_⟩
  . by_contra h;exact hx (a2 x (cI ((cK.mp h).le)))
  . by_contra h;exact hx (a2 x (cp (cI ((cK.mp h).le))))
  . by_contra h;exact hx (a2 x (cp (cp ((cK.mp h).le))))
 have c1:c7 (fun x:E=>u x^6):=(a3.pow 6).integrable_of_hasCompactSupport (cV.comp_left (nk (by norm_num)));set q:E->R:=fun x=>4 * |u x| ^ 3*k x;have hg:aj q:=(((a3.abs.measurable.pow_const 3).const_mul 4).fun_mul l.2.1);have g0:∀x,0≤q x:=fun x=>aI (by positivity) (l.2.2.1 x);have ar:(fun x:E=>(4 * |u x| ^ 3)^2)=fun x=>16*u x^6:=by
  ext x;have : |u x| ^ 6=u x^6:=by
   rw[show (6:N)=2*3 from rfl,kp,kp,ak]
  linarith[show (4 * |u x| ^ 3)^2=16 * |u x| ^ 6 by ring]
 have dm:c7 q:=by
  have d2:eR (fun x:E=>4 * |u x| ^ 3) 2 M:=(eU ((a3.abs.pow 3).const_mul 4).aestronglyMeasurable).mpr (by change c7 (fun x:E=>(4 * |u x| ^ 3)^2) M;rw[ar];exact c1.const_mul 16);have cn:eR k 2 M:=(eU l.2.1.aestronglyMeasurable).mpr b0;exact d2.integrable_mul cn
 let He:E->V:=fun x=>L (q x);have v:aj He:=wb hg;let o:R × R->V:=fun p=>∫⁻a:R,He (B a p.1 p.2);let z:R × R->V:=fun p=>∫⁻b:R,He (B p.1 b p.2);let w:R × R->V:=fun p=>∫⁻c:R,He (B p.1 p.2 c);have a1:aj (fun p:(R × R) × R=>B p.1.1 p.1.2 p.2):=cT.measurable;have c0:aj o:=(v.comp (a1.comp (ms (ms bm (aX.comp aX)) (bm.comp aX)))).lintegral_prod_right';have b1:aj z:=(v.comp (a1.comp (ms (ms (aX.comp aX) bm) (bm.comp aX)))).lintegral_prod_right';have bf:aj w:=w9 (v.comp a1);have h8:∫⁻p,o p=∫⁻x,He x:=by
  have h1:=gX (μ:=M) (ν:=M) o c0.aemeasurable;rw[gI v];refine h1.trans ?_;simp only[o];have dn:(∫⁻b:R,∫⁻c:R,∫⁻a:R,He (B a b c)) =∫⁻b:R,∫⁻a:R,∫⁻c:R,He (B a b c):=cg fun b=>eT (v.comp (a1.comp ((bm.prodMk bj).prodMk aX))).aemeasurable;rw[dn];refine eT ?_;exact ((v.comp (a1.comp (((bm.comp aX).prodMk (aX.comp aX)).prodMk bm))).lintegral_prod_right').aemeasurable
 have hl:∫⁻p,z p=∫⁻x,He x:=by
  have h2:=gX (μ:=M) (ν:=M) z b1.aemeasurable;rw[gI v];refine h2.trans ?_;refine cg fun a=>eT ?_;exact (v.comp (a1.comp ((bj.prodMk bm).prodMk aX))).aemeasurable
 have ha:∫⁻p,w p=∫⁻x,He x:=by
  rw[gI v];exact gX (μ:=M) (ν:=M) w bf.aemeasurable
 have d3:∀(φ ψ:R->R),aE φ->aj ψ->(∀t,0≤ψ t) → (∀t,j≤|t|->φ t=0) → (∃n:a9 R,n.Countable/\∀t∉n,dA φ t/\|aN φ t|≤ψ t) → ∀s:R,L (φ s^4)≤∫⁻t:R,L (4 * |φ t| ^ 3*ψ t):=by
  intro φ ψ hφc hψm hψn hφ0 ⟨n,hE,hd⟩ s;set g:R->R:=fun t=>4 * |φ t| ^ 3*ψ t;have d1:∀t,0≤g t:=fun t=>aI (by positivity) (hψn t);have h9:aj g:=((hφc.abs.measurable.pow_const 3).const_mul 4).mul hψm
  by_cases b2:(∫⁻t:R,L (g t))=⊤
  . rw[b2];exact fD
  ·have df:c7 g:=⟨h9.aestronglyMeasurable,by
    rw[iy (be _ d1)];exact kl.mpr b2⟩
   by_cases hs:s≤-j
   . rw[hφ0 s (by rw[eI (by linarith)];linarith)];simp
   ·have hk : -j < s:=em hs
    have bi:=iU (f:=fun r=>φ r^4) hk.le ((hφc.pow 4).continuousOn) df.integrableOn hE fun t ⟨_,htE⟩=>by
     obtain⟨hi,d0⟩:=hd t htE;have f1:bg (fun r=>φ r^4) (4*φ t^3*aN φ t) t:=by
      simpa using hi.hasDerivAt.fun_pow 4
     refine⟨f1.differentiableAt,?_⟩;rw[f1.deriv,cS,cS,show |(4:R)| = 4 by norm_num,abs_pow];exact au d0 (by positivity)
    rw[hφ0 (-j) (by simp[bx hR]),nk (by norm_num),e',dP (by positivity)] at bi;have d0:φ s^4≤∫t,g t:=bi.trans (k1 df (be _ d1));rw[<-cP df (be _ d1)];exact bB d0
 have gf:∀a b c:R,L (u (B a b c)^6)≤(o (b,c)*z (a,c)*w (a,b))^(1/2:R):=by
  intro a b c;have hb:L (u (B a b c)^4) ≤ o (b,c):=d3 (fun s=>u (B s b c)) (fun s=>k (B s b c)) (a3.comp (by exact cT.comp ((bI.prodMk P).prodMk P))) (l.2.1.comp (a1.comp ((dC.prodMk bj).prodMk bj))) (fun s=>l.2.2.1 _) (fun s hs=>a2 _ (cI hs)) (let ⟨n,hE,hd⟩:=l.2.2.2.1 b c;⟨n,hE,fun t ht=>hd t ht (by simp)⟩) a;have hf:L (u (B a b c)^4)≤z (a,c):=d3 (fun s=>u (B a s c)) (fun s=>k (B a s c)) (a3.comp (cT.comp ((P.prodMk bI).prodMk P))) (l.2.1.comp (a1.comp ((bj.prodMk dC).prodMk bj))) (fun s=>l.2.2.1 _) (fun s hs=>a2 _ (cp (cI hs))) (let ⟨n,hE,hd⟩:=l.2.2.2.2.1 a c;⟨n,hE,fun t ht=>hd t ht (by simp)⟩) b;have he:L (u (B a b c)^4)≤w (a,b):=d3 (fun s=>u (B a b s)) (fun s=>k (B a b s)) (a3.comp (cT.comp ((P (y:=(a,b))).prodMk bI))) (l.2.1.comp (a1.comp ((bj (a:=(a,b))).prodMk dC))) (fun s=>l.2.2.1 _) (fun s hs=>a2 _ (cp (cp hs))) (let ⟨n,hE,hd⟩:=l.2.2.2.2.2 a b;⟨n,hE,fun t ht=>hd t ht (by simp)⟩) c;have e2:L ((u (B a b c)^6)^2) ≤ o (b,c)*z (a,c)*w (a,b):=by
   have:(u (B a b c)^6)^2 =u (B a b c)^4*u (B a b c)^4*u (B a b c)^4:=by ring
   rw[this,aQ (by positivity),aQ (by positivity)];exact mK (mK hb hf) he
  calc
   L (u (B a b c)^6) = (L ((u (B a b c)^6)^2))^(1/2:R):=by
    have f2:0≤u (B a b c)^6:=by positivity
    have c3:=oc (x:=(u (B a b c)^6)^2) (p:=(1:R)/2) (aa _) (by norm_num);rw[c3,<-Real.sqrt_eq_rpow,iD f2]
   _≤(o (b,c)*z (a,c)*w (a,b))^(1/2:R):=uW e2 (by norm_num)
 have f3:L (∫x:E,u x^6) ≤(L (∫x:E,q x))^(3/2:R):=by
  rw[cP c1 (be _ fun _=>by positivity),cP dm (be _ g0),gI (wb (a3.measurable.pow_const 6))]
  calc
   ∫⁻a:R,∫⁻b:R,∫⁻c:R,L (u (B a b c)^6) ≤ ∫⁻a:R,∫⁻b:R,∫⁻c:R,(o (b,c)*z (a,c)*w (a,b))^(1/2:R):=gW fun a=>gW fun b=>gW fun c=>gf a b c
   _≤(∫⁻p,o p)^(1/2:R)*(∫⁻p,z p)^(1/2:R) *(∫⁻p,w p)^(1/2:R):=tp c0 b1 bf
   _=(∫⁻x,He x)^(3/2:R):=by
    rw[h8,hl,ha,<-qp _ _ (by norm_num) (by norm_num),<-qp _ _ (by norm_num) (by norm_num)];norm_num
 set d:R:=∫x:E,u x^6;set e:R:=∫x:E,k x^2;set m:R:=∫x:E,q x;have hA:0≤d:=cY fun _=>by positivity
 have hB:0≤e:=cY fun _=>by positivity
 have hC:0 ≤ m:=cY fun _=>g0 _;have hh:d ≤ m^(3/2:R):=by
  have c3:=oc (x:=m) (p:=(3:R)/2) hC (by norm_num);rw[c3] at f3;exact (gj (lh hC _)).mp f3
 have h7:m≤4*d^(1/2:R)*e^(1/2:R):=by
  have dp:eR (fun x:E=>4 * |u x| ^ 3) 2 M:=(eU ((a3.abs.pow 3).const_mul 4).aestronglyMeasurable).mpr (by change c7 (fun x:E=>(4 * |u x| ^ 3)^2) M;rw[ar];exact c1.const_mul 16);have d2:eR (fun x:E=>4 * |u x| ^ 3) (L 2) M:=by
   simpa only[jR] using dp
  have cn:eR k (L 2) M:=by
   simpa only[jR] using (eU l.2.1.aestronglyMeasurable).mpr b0
  have hj:=MeasureTheory.integral_mul_norm_le_Lp_mul_Lq iE d2 cn
  have e1:m=∫x:E,U (4 * |u x| ^ 3)*U (k x):=ou (be _ fun x=>by
   simp[q,aJ (l.2.2.1 x)])
  have h6:(∫x:E,(U (4 * |u x| ^ 3))^(2:R))^(1/(2:R))=4*d^(1/2:R):=by
   have:(fun x:E=>(U (4 * |u x| ^ 3))^(2:R))=fun x=>16*u x^6:=by
    simpa[ak] using ar
   rw[this,db,oE (by norm_num) hA];have gw:(16:R)^(1/(2:R))=4:=by
    rw[show (16:R)=4^(2:R) by norm_num,<-d5 (by norm_num)];norm_num
   rw[gw,lJ]
  have gK:(∫x:E,(U (k x))^(2:R))^(1/(2:R))=e^(1/2:R):=by
   simp[e,ak,lJ]
  rw[e1];rwa[h6,gK] at hj
 by_cases f':d=0
 . rw[f',Real.zero_rpow (by norm_num)];positivity
 ·have _hAp:0<d:=dr hA (Ne.symm f')
  have h1:d^2 ≤ m^3:=by
   calc
    d^2≤(m^(3/2:R))^(2:R):=by
     rw[<-oF];exact mF hA hh (by norm_num)
    _=m^3:=by rw[<-d5 hC];norm_num
  have h2:m^3≤64*d^(3/2:R)*e^(3/2:R):=by
   calc
    m^3≤(4*d^(1/2:R)*e^(1/2:R))^3:=aK hC h7 3
    _=64*(d^(1/2:R))^3*(e^(1/2:R))^3:=by ring
    _=64*d^(3/2:R)*e^(3/2:R):=by
     rw[<-dg (d^_) 3,<-dg (e^_) 3,<-d5 hA,<-d5 hB];norm_num
  have h3:d^4≤4096*d^3*e^3:=by
   have:=aK (by positivity) (h1.trans h2) 2
   calc
    d^4=(d^2)^2:=by ring
    _≤(64*d^(3/2:R)*e^(3/2:R))^2:=this
    _=4096*(d^(3/2:R))^2*(e^(3/2:R))^2:=by ring
    _=4096*d^3*e^3:=by
     rw[<-dg (d^_) 2,<-dg (e^_) 2,<-d5 hA,<-d5 hB];norm_num
  have h4:d≤(16*e)^3:=le_of_mul_le_mul_right (by linarith:d*d^3≤(16*e)^3*d^3) (by positivity)
  calc
   d^(1/3:R)≤((16*e)^3)^(1/3:R):=mF hA h4 (by norm_num)
   _=16*e:=by
    rw[<-dg _ 3,<-d5 (by positivity)];norm_num
def aB(a b:S->R):a9 E:={x:E|∀i:S,x i∈Y (a i) (b i)}
def a5:a9 E:=aB 0 1
lemma bK(lo hi:S->R):aM (aB lo hi):=by
 have:aB lo hi=⋂ i:S,(fun x:E=>x i) ⁻¹' Y (lo i) (hi i):=by ext x;simp[aB]
 rw[this];exact jV fun i=>ap.preimage (ba 2 _ i).measurable
lemma dK(lo hi:S->R):eG (aB lo hi):=by
 refine oA ?_ ?_
 ·have:aB lo hi=⋂ i:S,(fun x:E=>x i) ⁻¹' Y (lo i) (hi i):=by ext x;simp[aB]
  rw[this];exact isClosed_iInter fun i=>isClosed_Icc.preimage (ba 2 _ i)
 ·set a:=(∑i:S,(|lo i| + |hi i|))+1
  rw[p6];refine⟨2*a,fun x e=>?_⟩;have d:0<a:=by positivity
  have c:∀i:S,x i^2≤a^2:=fun i=>by
   have g : |lo i| + |hi i|≤a:=b3 (eC (f:=fun l:S=>|lo l| + |hi l|) (fun _ _=>by positivity) (bQ i)) (by linarith);have b:lo i≤x i/\x i≤hi i:=e i;have h : |x i|≤a:=bS.mpr ⟨by linarith[b.1,neg_abs_le (lo i),bX (hi i)],by linarith[b.2,p9 (hi i),bX (lo i)]⟩;exact kt.mpr (by rwa[bx d])
  exact cq (by rw[bA];nlinarith[c 0,c 1,c 2]) (by positivity)
lemma jK(lo hi:S->R){f:E->V}(k:aj f): ∫⁻x in aB lo hi,f x =∫⁻a in Y (lo 0) (hi 0),∫⁻b in Y (lo 1) (hi 1), ∫⁻c in Y (lo 2) (hi 2),f (B a b c):=by
 rw[<-dF (bK lo hi),gI (k.indicator (bK lo hi))]
 symm
 simp only[<-dF ap];refine cg fun a=>?_
 by_cases g:a∈Y (lo 0) (hi 0)
 ·rw[aG g];refine cg fun b=>?_
  by_cases j:b∈Y (lo 1) (hi 1)
  ·rw[aG j];refine cg fun c=>?_
   by_cases e:c∈Y (lo 2) (hi 2)
   . rw[aG e,aG (show B a b c∈aB lo hi from fun i=>by fin_cases i<;>assumption)]
   ·have d:B a b c∉aB lo hi:=fun h=>e (h 2)
    rw[bq e,bq d]
  ·rw[bq j]
   have d:∀c,B a b c∉aB lo hi:=fun _ h=>j (h 1);simp[bq (d _)]
 ·rw[bq g]
  have d:∀b c,B a b c∉aB lo hi:=fun _ _ h=>g (h 0);simp[bq (d _ _)]
lemma cf{lo hi:S->R}(h:∀i,lo i≤hi i): M (aB lo hi)=L (∏i:S,(hi i-lo i)):=by
 have a:=jK lo hi (f:=fun _=>(1:V)) bj;simp only[fR,bM,co,f9] at a;rw[a,d9,aQ (aI (iT.mpr (h 0)) (iT.mpr (h 1))),aQ (iT.mpr (h 0))];ring
lemma nU:M a5=1:=by
 have a:∀i:S,(0:S->R) i≤(1:S->R) i:=fun _=>bN;rw[a5,cf a];simp
lemma eN{a:a9 E}(h:aM a){f:E->R}(k:aA f a):aj (a.indicator f):=by
 refine measurable_of_isOpen fun b m=>?_;obtain⟨c,i,j⟩:=continuousOn_iff'.mp k b m
 by_cases l:(0:R)∈b
 ·have d:a.indicator f ⁻¹' b=(c∩a)∪aᶜ:=by
   ext x;by_cases g:x∈a
   ·have e:x∈c↔f x∈b:=by
     have:=rg.mp j x;simp only[oI,ll,g,and_true] at this;exact this.symm
    simp[g,e]
   . simp[g,l]
  rw[d];exact (i.measurableSet.inter h).union h.compl
 ·have d:a.indicator f ⁻¹' b=c∩a:=by
   ext x;by_cases g:x∈a
   ·have e:x∈c↔f x∈b:=by
     have:=rg.mp j x;simp only[oI,ll,g,and_true] at this;exact this.symm
    simp[g,e]
   . simp[g,l]
  rw[d];exact i.measurableSet.inter h
lemma nA{ι:Type*}[mM ι](s:cs ι){t:ι->a9 E}{f:E->R}(hi:∀i∈s,ah f (t i)): ah f (⋃ i∈s,t i):=by
 induction s using om with
 | empty => simp
 | @insert a s _ ih =>
  simp only[kV,rh];exact (hi a (mn a s)).union (ih fun i b=>hi i (jS b))
lemma q3{ι:Type*}[mM ι](s:cs ι){t:ι->a9 E}{f:E->R}(e:∀i∈s,aM (t i))(hi:∀i∈s,ah f (t i))(k:∀x,0 ≤ f x): ∫x in ⋃ i∈s,t i,f x≤∑i∈s,∫x in t i,f x:=by
 induction s using om with
 | empty => simp
 | @insert a s ha ih =>
  have j:aM (⋃ i∈s,t i):=v4 s fun i b=>e i (jS b);have g:aM (t a):=e a (mn a s);have h:ah f (t a):=hi a (mn a s);have b:ah f (⋃ i∈s,t i):=nA s fun i b=>hi i (jS b);have c:t a∪(⋃ i∈s,t i)=t a∪((⋃ i∈s,t i)\t a):=Set.union_sdiff_self.symm;simp only[kV,rh,qx ha];rw[c,ld disjoint_sdiff_self_right (j.diff g) h (b.mono_set Set.sdiff_subset)];refine cx bz ((dM b (be _ k) Set.sdiff_subset.eventuallyLE).trans (ih (fun i d=>e i (jS d)) (fun i d=>hi i (jS d))))
lemma tO(μ:S->bD R)[∀i,SFinite (μ i)](y g f d h:V)(m:μ 0 c4=y)(s:μ 1 c4=g)(q:μ 2 c4=f)(hV:y*g*f=d)(j k r:R->R->V)(l:aj (fun p:R × R=>j p.1 p.2))(n:aj (fun p:R × R=>k p.1 p.2))(o:aj (fun p:R × R=>r p.1 p.2))(u:∫⁻c,∫⁻a,j c a∂μ 2∂μ 1=3*y*h)(w:∫⁻a,∫⁻b,k b a∂μ 0∂μ 2=3*g*h)(v:∫⁻b,∫⁻e,r b e∂μ 1∂μ 0=3*f*h): ∫⁻_a₁,∫⁻c,∫⁻a,∫⁻b,∫⁻e,∫⁻_c₂,(j c a+k b a+r b e)∂μ 2∂μ 1∂μ 0∂μ 2∂μ 1∂μ 0 =3*d*(y^2+g^2+f^2)*h:=by
 have ab:∀b,aj (fun e=>r b e):=fun b=>o.comp (bj.prodMk dC);have a1:∀a,aj (fun b=>k b a):=fun a=>n.comp (dC.prodMk bj);have a2:∀c,aj (fun a=>j c a):=fun c=>l.comp (bj.prodMk dC);have s5:∀c a b, ∫⁻e,(∫⁻_c₂,(j c a+k b a+r b e)∂μ 2)∂μ 1 =(j c a+k b a)*(g*f)+(∫⁻e,r b e∂μ 1)*f:=fun c a b=>by
  simp only[fR,q,add_mul];rw[jX bj,fR,s,iz f (ab b)];ring
 have s4:∀c a, ∫⁻b,((j c a+k b a)*(g*f)+(∫⁻e,r b e∂μ 1)*f)∂μ 0 =j c a*d+(∫⁻b,k b a∂μ 0)*(g*f)+(3*f*h)*f:=fun c a=>by
  simp only[add_mul];have z:aj (fun b=>j c a*(g*f)+k b a*(g*f)):=bj.add ((a1 a).mul_const _);rw[jX z,jX bj,fR,m,iz (g*f) (a1 a),iz f (w9 o),v,<-hV];ring
 have s3:∀c, ∫⁻a,(j c a*d+(∫⁻b,k b a∂μ 0)*(g*f)+(3*f*h)*f)∂μ 2 =(∫⁻a,j c a∂μ 2)*d+(3*g*h)*(g*f)+(3*f*h)*f*f:=fun c=>by
  rw[lintegral_add_right _ bj,jX ((a2 c).mul_const _),iz d (a2 c),iz (g*f) (show aj (fun a=>∫⁻b,k b a∂μ 0) from (w9 (n.comp s8))),w,fR,q]
 have s2:∫⁻c,((∫⁻a,j c a∂μ 2)*d+(3*g*h)*(g*f) +(3*f*h)*f*f)∂μ 1 =(3*y*h)*d+(3*g*h)*(g*f)*g+(3*f*h)*f*f*g:=by
  have t:aj (fun c=>(∫⁻a,j c a∂μ 2)*d):=(w9 l).mul_const d;have x:aj (fun c=>(∫⁻a,j c a∂μ 2)*d+(3*g*h)*(g*f)):=t.add bj;rw[jX x,jX t,iz d (w9 l),u,fR,fR,s]
 have a3:(∫⁻_a₁,∫⁻c,∫⁻a,∫⁻b,∫⁻e,∫⁻_c₂,(j c a+k b a+r b e)∂μ 2∂μ 1∂μ 0∂μ 2∂μ 1∂μ 0) =∫⁻_a₁,((3*y*h)*d+(3*g*h)*(g*f)*g +(3*f*h)*f*f*g)∂μ 0:=by
  refine cg fun _=>?_;rw[<-s2];refine cg fun c=>?_;rw[<-s3 c];refine cg fun a=>?_;rw[<-s4 c a];exact cg fun b=>s5 c a b
 rw[a3,fR,m,<-hV];ring
lemma m8{lo hi:S->R}(h:∀i,lo i<hi i){u m:E->R}(m1:ah (fun x=>m x^2) (aB lo hi))(z:eo u m (aB lo hi)): ∫x in aB lo hi,(u x-(wd (M (aB lo hi)))⁻¹*∫y in aB lo hi,u y)^2 ≤3*((hi 0-lo 0)^2+(hi 1-lo 1)^2+(hi 2-lo 2)^2) *∫x in aB lo hi,m x^2:=by
 set e:=aB lo hi;have hz:aM e:=bK lo hi;have hw:eG e:=dK lo hi;have i3:∀i,lo i≤hi i:=fun i=>(h i).le;set l:R:=∏i:S,(hi i-lo i);have dm:0 < l:=vg fun i _=>bZ.mpr (h i);have hg:M e=L l:=cf i3;have g0:wd (M e)=l:=by rw[hg,f7 dm.le]
 have e2:M e≠⊤:=by rw[hg];exact fk
 let w:E->R:=e.indicator u;have df:aj w:=eN hz z.1;have h6:ah u e:=z.1.integrableOn_compact hw;have cn:∀a b c:R,a∈aw (lo 0) (hi 0)->b∈aw (lo 1) (hi 1) → c∈aw (lo 2) (hi 2)->B a b c∈mZ e:=by
  intro a b c ha hb hc;have m3:bW {x:E|∀i:S,x i∈aw (lo i) (hi i)}:=by
   have:{x:E|∀i:S,x i∈aw (lo i) (hi i)} =⋂ i:S,(fun x:E=>x i) ⁻¹' aw (lo i) (hi i):=by ext x;simp
   rw[this];exact kh fun i=>isOpen_Ioo.preimage (ba 2 _ i)
  have ho:{x:E|∀i:S,x i∈aw (lo i) (hi i)}⊆e:=fun x hx i=>bl (hx i);exact interior_maximal ho m3 (fun i=>by fin_cases i<;>assumption)
 have h3:∀{a1 a2:R}(hr:a1<a2){g:R->R},aj g->(∀t,0≤g t) → ah (fun t=>g t^2) (Y a1 a2) → ∀p q:R,p∈Y a1 a2->q∈Y a1 a2 → (∫t in Y (min p q) (max p q),g t)^2≤(a2-a1)*∫t in Y a1 a2,g t^2:=by
  intro a1 a2 hr g c1 hA c3 p q hp hq;have e1:eR g (L 2) (vR (Y a1 a2)):=by
   simpa only[jR] using (eU c1.aestronglyMeasurable).mpr c3
  have gf:ah g (Y a1 a2):=((eU c1.aestronglyMeasurable).mpr c3).integrable nc;have h':∫t in Y (min p q) (max p q),g t≤∫t in Y a1 a2,g t:=dM gf (be _ hA) (jo (fs hp.1 hq.1) (ft hp.2 hq.2)).eventuallyLE;have gw:=MeasureTheory.integral_mul_norm_le_Lp_mul_Lq iE e1 (k0 (1:R));have h2:∫t in Y a1 a2,U (g t)*U (1:R)=∫t in Y a1 a2,g t:=ou (be _ fun t=>by simp[aJ (hA t)]);rw[h2] at gw;have ih:∫t in Y a1 a2,(U (1:R))^(2:R)=a2-a1:=by
   simp[e8,f9,f7 (bZ.mpr hr).le]
  rw[ih] at gw;have d3:=aK (cY fun t=>hA t) (h'.trans gw) 2;rw[aV,<-dg ((∫x in Y a1 a2,(U (g x))^(2:R))^_) 2,<-dg ((a2-a1)^_) 2,<-d5 (cY fun t:R=>lh (bn (g t)) _),<-d5 (bZ.mpr hr).le] at d3;norm_num[ak] at d3;linarith
 let v:S->bD R:=fun i=>vR (Y (lo i) (hi i));have hm:∀i:S,v i c4=L (hi i-lo i):=fun i=>by
  simp[v,f9]
 have dp:∀i:S,∀ᵐ t∂v i,t∈aw (lo i) (hi i):=fun i=>by
  rw[dE ap];have h0:∀ᵐ t:R,t≠lo i:=by simp[l7]
  have h1:∀ᵐ t:R,t≠hi i:=by simp[l7]
  filter_upwards[h0,h1] with t m2 j0 ht
  exact⟨dr ht.1 m2.symm,dr ht.2 j0⟩
 have j':∀o f b c:R,o∈aw (lo 0) (hi 0)->f∈aw (lo 0) (hi 0) → b∈aw (lo 1) (hi 1)->c∈aw (lo 2) (hi 2) → L ((w (B o b c)-w (B f b c))^2) ≤L (hi 0-lo 0)*∫⁻t,L (m (B t b c)^2)∂v 0:=by
  intro o f b c bf ab hb hc;have e1:B o b c∈e:=fun i=>by fin_cases i<;>exact bl ‹_›
  have f3:B f b c∈e:=fun i=>by fin_cases i<;>exact bl ‹_›
  simp only[w,aG e1,aG f3]
  by_cases cV:(∫⁻t,L (m (B t b c)^2)∂v 0)=⊤
  . rw[cV,kO (kQ.mpr (bZ.mpr (h 0))).ne'];exact fD
  ·have c1:aj (fun t=>m (B t b c)):=z.2.1.comp (cT.measurable.comp ((dC.prodMk bj).prodMk bj))
   have c3:ah (fun t=>m (B t b c)^2) (Y (lo 0) (hi 0)):=⟨(c1.pow_const 2).aestronglyMeasurable,by
    rw[iy (aY)]
    exact kl.mpr cV⟩
   have gf:ah (fun t=>m (B t b c)) (Y (min o f) (max o f)):=op (((eU c1.aestronglyMeasurable).mpr c3).integrable nc) (jo (fs bf.1.le ab.1.le) (ft bf.2.le ab.2.le));obtain⟨gP,hE,hd⟩:=z.2.2.2.1 b c;have h4:aA (fun s=>u (B s b c)) (Y (min o f) (max o f)):=z.1.comp (cT.comp ((bI.prodMk P).prodMk P)).continuousOn fun s hs i=>by
    fin_cases i
    . exact⟨b3 (fs bf.1.le ab.1.le) hs.1,b3 hs.2 (ft bf.2.le ab.2.le)⟩
    . exact bl hb
    . exact bl hc
   have ar:=iU (pe (a:=o) (b:=f)) h4 gf hE fun t ⟨ht,htE⟩=>hd t htE (cn t b c ⟨aW (fs bf.1.le ab.1.le) ht.1,bF ht.2 (ft bf.2.le ab.2.le)⟩ hb hc);have dn : |u (B o b c)-u (B f b c)| ≤∫t in Y (min o f) (max o f),m (B t b c):=by
    rcases lC o f with n|n
    ·rw[jw n,gE n]
     rw[gE n,jw n,mP] at ar;exact ar
    ·rw[i9 n,iN n]
     rw[iN n,i9 n] at ar;exact ar
   have d3:=(ak _).symm.le.trans ((aK (bX _) dn 2).trans (h3 (h 0) c1 (fun _=>z.2.2.1 _) c3 o f (bl bf) (bl ab)));rw[<-cP c3 (aY),<-aQ (bZ.mpr (h 0)).le];exact bB d3
 have mf:∀a j k c:R,a∈aw (lo 0) (hi 0)->j∈aw (lo 1) (hi 1) → k∈aw (lo 1) (hi 1)->c∈aw (lo 2) (hi 2) → L ((w (B a j c)-w (B a k c))^2) ≤L (hi 1-lo 1)*∫⁻t,L (m (B a t c)^2)∂v 1:=by
  intro a j k c ha b0 b1 hc;have e1:B a j c∈e:=fun i=>by fin_cases i<;>exact bl ‹_›
  have f3:B a k c∈e:=fun i=>by fin_cases i<;>exact bl ‹_›
  simp only[w,aG e1,aG f3]
  by_cases cV:(∫⁻t,L (m (B a t c)^2)∂v 1)=⊤
  . rw[cV,kO (kQ.mpr (bZ.mpr (h 1))).ne'];exact fD
  ·have c1:aj (fun t=>m (B a t c)):=z.2.1.comp (cT.measurable.comp ((bj.prodMk dC).prodMk bj))
   have c3:ah (fun t=>m (B a t c)^2) (Y (lo 1) (hi 1)):=⟨(c1.pow_const 2).aestronglyMeasurable,by
    rw[iy (aY)]
    exact kl.mpr cV⟩
   have gf:ah (fun t=>m (B a t c)) (Y (min j k) (max j k)):=op (((eU c1.aestronglyMeasurable).mpr c3).integrable nc) (jo (fs b0.1.le b1.1.le) (ft b0.2.le b1.2.le));obtain⟨gP,hE,hd⟩:=z.2.2.2.2.1 a c;have h4:aA (fun s=>u (B a s c)) (Y (min j k) (max j k)):=z.1.comp (cT.comp ((P.prodMk bI).prodMk P)).continuousOn fun s hs i=>by
    fin_cases i
    . exact bl ha
    . exact⟨b3 (fs b0.1.le b1.1.le) hs.1,b3 hs.2 (ft b0.2.le b1.2.le)⟩
    . exact bl hc
   have ar:=iU (pe (a:=j) (b:=k)) h4 gf hE fun t ⟨ht,htE⟩=>hd t htE (cn a t c ha ⟨aW (fs b0.1.le b1.1.le) ht.1,bF ht.2 (ft b0.2.le b1.2.le)⟩ hc);have dn : |u (B a j c)-u (B a k c)| ≤∫t in Y (min j k) (max j k),m (B a t c):=by
    rcases lC j k with n|n
    ·rw[jw n,gE n]
     rw[gE n,jw n,mP] at ar;exact ar
    ·rw[i9 n,iN n]
     rw[iN n,i9 n] at ar;exact ar
   have d3:=(ak _).symm.le.trans ((aK (bX _) dn 2).trans (h3 (h 1) c1 (fun _=>z.2.2.1 _) c3 j k (bl b0) (bl b1)));rw[<-cP c3 (aY),<-aQ (bZ.mpr (h 1)).le];exact bB d3
 have j1:∀a b d r:R,a∈aw (lo 0) (hi 0)->b∈aw (lo 1) (hi 1) → d∈aw (lo 2) (hi 2)->r∈aw (lo 2) (hi 2) → L ((w (B a b d)-w (B a b r))^2) ≤L (hi 2-lo 2)*∫⁻t,L (m (B a b t)^2)∂v 2:=by
  intro a b d r ha hb a3 bi;have e1:B a b d∈e:=fun i=>by fin_cases i<;>exact bl ‹_›
  have f3:B a b r∈e:=fun i=>by fin_cases i<;>exact bl ‹_›
  simp only[w,aG e1,aG f3]
  by_cases cV:(∫⁻t,L (m (B a b t)^2)∂v 2)=⊤
  . rw[cV,kO (kQ.mpr (bZ.mpr (h 2))).ne'];exact fD
  ·have c1:aj (fun t=>m (B a b t)):=z.2.1.comp (cT.measurable.comp ((bj (a:=(a,b))).prodMk dC))
   have c3:ah (fun t=>m (B a b t)^2) (Y (lo 2) (hi 2)):=⟨(c1.pow_const 2).aestronglyMeasurable,by
    rw[iy (aY)]
    exact kl.mpr cV⟩
   have gf:ah (fun t=>m (B a b t)) (Y (min d r) (max d r)):=op (((eU c1.aestronglyMeasurable).mpr c3).integrable nc) (jo (fs a3.1.le bi.1.le) (ft a3.2.le bi.2.le));obtain⟨gP,hE,hd⟩:=z.2.2.2.2.2 a b;have h4:aA (fun s=>u (B a b s)) (Y (min d r) (max d r)):=z.1.comp (cT.comp ((P (y:=(a,b))).prodMk bI)).continuousOn fun s hs i=>by
    fin_cases i
    . exact bl ha
    . exact bl hb
    . exact⟨b3 (fs a3.1.le bi.1.le) hs.1,b3 hs.2 (ft a3.2.le bi.2.le)⟩
   have ar:=iU (pe (a:=d) (b:=r)) h4 gf hE fun t ⟨ht,htE⟩=>hd t htE (cn a b t ha hb ⟨aW (fs a3.1.le bi.1.le) ht.1,bF ht.2 (ft a3.2.le bi.2.le)⟩);have dn : |u (B a b d)-u (B a b r)| ≤∫t in Y (min d r) (max d r),m (B a b t):=by
    rcases lC d r with n|n
    ·rw[jw n,gE n]
     rw[gE n,jw n,mP] at ar;exact ar
    ·rw[i9 n,iN n]
     rw[iN n,i9 n] at ar;exact ar
   have d3:=(ak _).symm.le.trans ((aK (bX _) dn 2).trans (h3 (h 2) c1 (fun _=>z.2.2.1 _) c3 d r (bl a3) (bl bi)));rw[<-cP c3 (aY),<-aQ (bZ.mpr (h 2)).le];exact bB d3
 set Ge:E->V:=fun x=>L (m x^2);have b2:aj Ge:=wb (z.2.1.pow_const 2);have f1:∫⁻a,∫⁻b,∫⁻c,Ge (B a b c)∂v 2∂v 1∂v 0 =L (∫x in e,m x^2):=by
  rw[<-jK lo hi b2,cP m1 (aY)]
 set IG:V:=L (∫x in e,m x^2);set d0:=L (hi 0-lo 0);set d1:=L (hi 1-lo 1);set d2:=L (hi 2-lo 2);have h8:∫⁻x in e,∫⁻y in e,L ((w x-w y)^2) ≤3*L l*(d0^2+d1^2+d2^2)*IG:=by
  have h9:aj (fun x:E=>∫⁻y in e,L ((w x-w y)^2)):=(((df.comp aX).sub (df.comp bm)).pow_const 2
   |>.ennreal_ofReal).lintegral_prod_right'
  rw[jK lo hi h9];have f':∀o j d:R,(∫⁻y in e,L ((w (B o j d)-w y)^2)) =∫⁻f in Y (lo 0) (hi 0),∫⁻k in Y (lo 1) (hi 1),∫⁻r in Y (lo 2) (hi 2),L ((w (B o j d)-w (B f k r))^2):=fun o j d=>jK lo hi (wb ((bj.sub df).pow_const 2));simp_rw[f'];let T1:R->R->V:=fun j d=>3*d0*∫⁻t,Ge (B t j d)∂v 0;let T2:R->R->V:=fun f d=>3*d1*∫⁻t,Ge (B f t d)∂v 1;let T3:R->R->V:=fun f k=>3*d2*∫⁻t,Ge (B f k t)∂v 2;have c0:=cT.measurable;have hU:aj (fun p:R × R=>T1 p.1 p.2):=((b2.comp (c0.comp ((bm.prodMk (aX.comp aX)).prodMk (bm.comp aX)))).lintegral_prod_right').const_mul _;have hh:aj (fun p:R × R=>T2 p.1 p.2):=((b2.comp (c0.comp (((aX.comp aX).prodMk bm).prodMk (bm.comp aX)))).lintegral_prod_right').const_mul _;have hC:aj (fun p:R × R=>T3 p.1 p.2):=(w9 (b2.comp c0)).const_mul _;have hR:∫⁻o,∫⁻j,∫⁻d,∫⁻f,∫⁻k,∫⁻r,L ((w (B o j d)-w (B f k r))^2) ∂v 2∂v 1∂v 0∂v 2∂v 1∂v 0 ≤∫⁻o,∫⁻j,∫⁻d,∫⁻f,∫⁻k,∫⁻_c₂,(T1 j d+T2 f d+T3 f k)∂v 2∂v 1∂v 0∂v 2∂v 1∂v 0:=by
   refine jY ((dp 0).mono fun o bf=>jY ((dp 1).mono fun j b0=>jY ((dp 2).mono fun d a3=>jY ((dp 0).mono fun f ab=>jY ((dp 1).mono fun k b1=>jY ((dp 2).mono fun r bi=>?_))))));have hM:(w (B o j d)-w (B f k r))^2 ≤3*(w (B o j d)-w (B f j d))^2 +3*(w (B f j d)-w (B f k d))^2 +3*(w (B f k d)-w (B f k r))^2:=by
    nlinarith[aa ((w (B o j d)-w (B f j d)) - (w (B f j d)-w (B f k d))),aa ((w (B o j d)-w (B f j d)) - (w (B f k d)-w (B f k r))),aa ((w (B f j d)-w (B f k d)) - (w (B f k d)-w (B f k r)))]
   calc
    L ((w (B o j d)-w (B f k r))^2) ≤ L (3*(w (B o j d)-w (B f j d))^2) +L (3*(w (B f j d)-w (B f k d))^2) +L (3*(w (B f k d)-w (B f k r))^2):=by
     rw[<-e7 (by positivity) (by positivity),<-e7 (by positivity) (by positivity)];exact bB hM
    _≤T1 j d+T2 f d+T3 f k:=by
     simp only[aQ (by norm_num:(0:R)≤3),jR,T1,T2,T3,e3];exact cx (cx (dh (j' o f j d bf ab b0 a3) 3) (dh (mf f j k d ab b0 b1 a3) 3)) (dh (j1 f k d r ab b1 a3 bi) 3)
  have i2:L l=d0*d1*d2:=by
   simp only[l,d9,d0,d1,d2,aQ (aI (bZ.mpr (h 0)).le (bZ.mpr (h 1)).le),aQ (bZ.mpr (h 0)).le]
  have hT:∫⁻_a₁,∫⁻j,∫⁻d,∫⁻f,∫⁻k,∫⁻_c₂,(T1 j d+T2 f d+T3 f k)∂v 2∂v 1∂v 0∂v 2∂v 1∂v 0 =3*L l*(d0^2+d1^2+d2^2)*IG:=by
   have hk:∫⁻j,∫⁻d,T1 j d∂v 2∂v 1=3*d0*IG:=by
    have hB:∀j,aj (fun d=>∫⁻t,Ge (B t j d)∂v 0):=fun j=>(b2.comp (c0.comp ((bm.prodMk bj).prodMk aX))).lintegral_prod_right';have e1:aj (fun j=>∫⁻d,∫⁻t,Ge (B t j d)∂v 0∂v 2):=((b2.comp (c0.comp ((bm.prodMk (aX.comp aX)).prodMk (bm.comp aX)))).lintegral_prod_right').lintegral_prod_right';have hl:(∫⁻j,∫⁻d,T1 j d∂v 2∂v 1) =3*d0*∫⁻j,∫⁻d,∫⁻t,Ge (B t j d)∂v 0∂v 2∂v 1:=by
     trans (∫⁻j,(3*d0)*∫⁻d,∫⁻t,Ge (B t j d)∂v 0∂v 2∂v 1)
     . exact cg fun j=>eh (3*d0) (hB j)
     . exact eh (3*d0) e1
    rw[hl];congr 1;rw[<-f1];have hF:(∫⁻j,∫⁻d,∫⁻t,Ge (B t j d)∂v 0∂v 2∂v 1) =∫⁻j,∫⁻t,∫⁻d,Ge (B t j d)∂v 2∂v 0∂v 1:=cg fun j=>eT (b2.comp (c0.comp ((bm.prodMk bj).prodMk aX))).aemeasurable;rw[hF];exact eT (((b2.comp (c0.comp (((bm.comp aX).prodMk (aX.comp aX)).prodMk bm))).lintegral_prod_right').aemeasurable)
   have hv:∫⁻d,∫⁻f,T2 f d∂v 0∂v 2=3*d1*IG:=by
    have hN:eF (vu fun d f=>T2 f d) ((v 2).prod (v 0)):=(hh.comp s8).aemeasurable;rw[eT hN];simp only[T2];have hQ:∀f,aj (fun d=>∫⁻t,Ge (B f t d)∂v 1):=fun f=>(b2.comp (c0.comp ((bj.prodMk bm).prodMk aX))).lintegral_prod_right';have f3:aj (fun f=>∫⁻d,∫⁻t,Ge (B f t d)∂v 1∂v 2):=((b2.comp (c0.comp (((aX.comp aX).prodMk bm).prodMk (bm.comp aX)))).lintegral_prod_right').lintegral_prod_right';simp_rw[eh _ (hQ _),eh _ f3];congr 1;rw[<-f1];refine cg fun f=>eT ?_;exact (b2.comp (c0.comp ((bj.prodMk bm).prodMk aX))).aemeasurable
   have hn:∫⁻f,∫⁻k,T3 f k∂v 1∂v 0=3*d2*IG:=by
    simp only[T3];have hP:∀f,aj (fun k=>∫⁻t,Ge (B f k t)∂v 2):=fun f=>(b2.comp (c0.comp ((bj.prodMk aX).prodMk bm))).lintegral_prod_right';have l0:aj (fun f=>∫⁻k,∫⁻t,Ge (B f k t)∂v 2∂v 1):=(w9 (w9 (b2.comp c0)));simp_rw[eh _ (hP _),eh _ l0];congr 1
   have j3:d0*d1*d2=L l:=by
    simp only[d0,d1,d2,l,d9];rw[<-aQ (bZ.mpr (h 0)).le,<-aQ (en (bZ.mpr (h 0)) (bZ.mpr (h 1))).le]
   exact tO v d0 d1 d2 (L l) IG (hm 0) (hm 1) (hm 2) j3 T1 T2 T3 hU hh hC hk hv hn
  exact hR.trans_eq hT
 set f2:R:=(wd (M e))⁻¹*∫y in e,u y;have gK:∀x∈e,L ((u x-f2)^2) ≤L l⁻¹*∫⁻y in e,L ((w x-w y)^2):=by
  intro x hx;have hS:ah (fun y=>(u x-u y)^2) e:=(iK ((cD.sub z.1).pow 2)) hw;have hu:∫⁻y in e,L ((w x-w y)^2) =L (∫y in e,(u x-u y)^2):=by
   rw[cP hS (aY)];refine dc hz fun y hy=>by
    simp[w,aG hx,aG hy]
  rw[hu,<-aQ (bY.mpr dm.le)];refine bB ?_;have j2:da (vR e):=⟨by rw[co];exact kl.mpr e2⟩;have h7:ah (fun _:E=>u x) e:=gT (hs:=e2);have i1:u x-f2=l⁻¹*∫y in e,(u x-u y):=by
   have h1:(∫y in e,(u x-u y))=l*u x - ∫y in e,u y:=by
    rw[show (∫y in e,(u x-u y))=(∫_y in e,u x) - ∫y in e,u y from l9 h7 h6,oy,e8,g0,bo]
   have h2:f2=l⁻¹*∫y in e,u y:=by simp only[f2,g0]
   rw[h1,h2];field_simp
  rw[i1,aV];have hV:AEStronglyMeasurable (fun y:E=>u x-u y) (vR e):=((cD (c:=u x)).sub z.1).aestronglyMeasurable hz;have hL:eR (fun y=>u x-u y) (L 2) (vR e):=by
   rw[show L (2:R)=2 by norm_num];exact (eU hV).mpr hS
  have hZ:eR (fun _:E=>(1:R)) (L 2) (vR e):=k0 (1:R);have gw:=MeasureTheory.integral_mul_norm_le_Lp_mul_Lq iE hL hZ;have kd:∫y in e,(U (1:R))^(2:R)=l:=by simp[e8,g0]
  rw[kd] at gw;have dn : |∫y in e,(u x-u y)| ≤(∫y in e,(U (u x-u y))^(2:R))^(1/(2:R))*l^(1/(2:R)):=b3 (by simpa[an] using lc (fun y=>u x-u y)) (by simpa using gw);have d3:=(ak _).symm.le.trans (aK (bX _) dn 2);rw[aV,<-dg ((∫y in e,(U (u x-u y))^(2:R))^_) 2,<-dg (l^_) 2,<-d5 (cY fun y:E=>lh (bn (u x-u y)) _),<-d5 dm.le] at d3;norm_num[ak] at d3
  calc
   l⁻¹^2*(∫y in e,(u x-u y))^2 ≤ l⁻¹^2*((∫y in e,(u x-u y)^2)*l):=au d3 (aa _)
   _=l⁻¹*∫y in e,(u x-u y)^2:=by field_simp
 have hf:ah (fun x=>(u x-f2)^2) e:=(iK ((z.1.sub cD).pow 2)) hw
 suffices he:L (∫x in e,(u x-f2)^2) ≤L (3*((hi 0-lo 0)^2+(hi 1-lo 1)^2+(hi 2-lo 2)^2) *∫x in e,m x^2) from (gj (aI (by positivity) iY)).mp he
 rw[cP hf (aY)]
 calc
  ∫⁻x in e,L ((u x-f2)^2) ≤ ∫⁻x in e,L l⁻¹*∫⁻y in e,L ((w x-w y)^2):=setLIntegral_mono_ae (((df.comp aX).sub (df.comp bm)
   |>.pow_const 2).ennreal_ofReal.lintegral_prod_right'.const_mul _).aemeasurable
   (be _ gK)
  _=L l⁻¹*∫⁻x in e,∫⁻y in e,L ((w x-w y)^2):=eh _ (((df.comp aX).sub (df.comp bm)
   |>.pow_const 2).ennreal_ofReal.lintegral_prod_right')
  _≤L l⁻¹*(3*L l*(d0^2+d1^2+d2^2)*IG):=dh h8 _
  _=3*(d0^2+d1^2+d2^2)*IG:=by
   have hK:L l⁻¹*L l=1:=by
    rw[<-aQ (bY.mpr dm.le),lB dm.ne',ob]
   calc
    L l⁻¹*(3*L l*(d0^2+d1^2+d2^2)*IG) = (L l⁻¹*L l)*(3*(d0^2+d1^2+d2^2)*IG):=by
     ring
    _=3*(d0^2+d1^2+d2^2)*IG:=by rw[hK,bM]
  _=L (3*((hi 0-lo 0)^2+(hi 1-lo 1)^2+(hi 2-lo 2)^2) *∫x in e,m x^2):=by
   have hj:d0^2+d1^2+d2^2 =L ((hi 0-lo 0)^2+(hi 1-lo 1)^2+(hi 2-lo 2)^2):=by
    simp only[d0,d1,d2,sq,<-aQ (bZ.mpr (h 0)).le,<-aQ (bZ.mpr (h 1)).le,<-aQ (bZ.mpr (h 2)).le,<-e7 (aI (bZ.mpr (h 0)).le (bZ.mpr (h 0)).le) (aI (bZ.mpr (h 1)).le (bZ.mpr (h 1)).le),<-e7 (fb (aI (bZ.mpr (h 0)).le (bZ.mpr (h 0)).le) (aI (bZ.mpr (h 1)).le (bZ.mpr (h 1)).le)) (aI (bZ.mpr (h 2)).le (bZ.mpr (h 2)).le)]
   rw[hj,aQ (by positivity),aQ (by norm_num),jR]
lemma nl{a b:a9 E}{u:E->R}(j:aM a)(k:aM b)(g:ah (fun x=>(u x-(wd (M a))⁻¹*∫y in a,u y)^2) a)(f:ah (fun x=>(u x-(wd (M b))⁻¹*∫y in b,u y)^2) b)(e:0<wd (M (a∩b))): (((wd (M a))⁻¹*∫y in a,u y) - ((wd (M b))⁻¹*∫y in b,u y))^2 ≤2/wd (M (a∩b)) *((∫x in a,(u x-(wd (M a))⁻¹*∫y in a,u y)^2) +(∫x in b,(u x-(wd (M b))⁻¹*∫y in b,u y)^2)):=by
 set c:=(wd (M a))⁻¹*∫y in a,u y;set d:=(wd (M b))⁻¹*∫y in b,u y;have i:M (a∩b)≠⊤:=fun h=>by simp[h] at e
 have l:wd (M (a∩b))*(c-d)^2 =∫_x in a∩b,(c-d)^2:=by simp[e8]
 have m:∫x in a∩b,(c-d)^2 ≤∫x in a∩b,(2*(u x-c)^2+2*(u x-d)^2):=gY (gT i) (((g.mono_set hI).const_mul 2).add ((f.mono_set hJ).const_mul 2)) (j.inter k) fun x _=>by nlinarith[aa ((u x-c)+(u x-d))]
 have n:∫x in a∩b,(2*(u x-c)^2+2*(u x-d)^2) ≤2*((∫x in a,(u x-c)^2)+(∫x in b,(u x-d)^2)):=by
  rw[eD ((g.mono_set hI).const_mul 2) ((f.mono_set hJ).const_mul 2),db,db,<-jx];refine au (cx (dM g (aY) hI.eventuallyLE) (dM f (aY) hJ.eventuallyLE)) (by norm_num)
 rw[rG,ce e,eK,l];exact m.trans n
def ay(t:R):R:=b' (t+1)*b' (2-t)
lemma kK:dB R ∞ ay:=(b'.contDiff.comp (g3.add dH)).mul (b'.contDiff.comp (dH.sub g3))
lemma fM(t:R):0≤ay t:=aI (b'.nonneg _) (b'.nonneg _)
lemma jb(t:R):ay t≤1:=n8 (b'.le_one _) (b'.nonneg _) (b'.le_one _)
lemma o7{t:R}(a:t∈Y (0:R) 1):ay t=1:=by
 simp[ay,b'.one_of_one_le (by linarith[a.1]:1≤t+1),b'.one_of_one_le (by linarith[a.2]:1≤2-t)]
lemma fL{t:R}(a:t≤-1\/2≤t):ay t=0:=by
 rcases a with h|h
 . simp[ay,b'.zero_of_nonpos (by linarith:t+1≤0)]
 . simp[ay,b'.zero_of_nonpos (by linarith:2-t≤0)]
lemma sU:∃c:R,1≤c/\∀t:R,|aN ay t|≤c:=by
 have k:aE (fun t=>|aN ay t|):=((kK.of_le (by simp):dB R 1 ay).continuous_deriv bz).abs;obtain⟨e,d⟩:=(wa (dI (a:=(-2:R)) (b:=3))) k.continuousOn;refine⟨max 1 e,cJ _ _,fun t=>?_⟩
 by_cases j:t∈Y (-2:R) 3
 . exact b3 (by simpa using d t j) (cE _ _)
 ·have h:ay =ᶠ[𝓝 t] 0:=by
   by_cases f:t < -2
   . filter_upwards[mX f] with s l;exact fL (cI (by linarith))
   ·have g:3<t:=em fun i=>j ⟨ga f,i⟩
    filter_upwards[iM g] with s l;exact fL (cp (by linarith))
  have m:aN ay t=0:=by simpa using h.deriv_eq
  rw[m,gy];exact b3 bN (cJ _ _)
def me(x:E):R:=ay (x 0)*ay (x 1)*ay (x 2)
lemma pz: ∃c0:R,0<c0/\∀(u d:E->R),ah (fun x=>d x^2) (aB (-1) 2) → eo u d c4 → (∫x in a5,u x^6)^(1/3:R) ≤c0*∫x in aB (-1) 2,(u x^2+d x^2):=by
 obtain⟨e,gw,hM⟩:=sU;refine⟨32*e^2,by positivity,fun u d dp l=>?_⟩;have d0:aE u:=mS.mp l.1;set Big:=aB (-1) 2;have q:aM Big:=bK (-1) 2;have d1:eG Big:=dK (-1) 2;set v:E->R:=fun x=>me x*u x;set f:E->R:=fun x=>Big.indicator (fun y=>e * |u y| + d y) x;have o:∀x:E,(2:R)≤|x 0|\/(2:R)≤|x 1|\/(2:R)≤|x 2|->v x=0:=by
  intro x w;have h0:∀t:R,(2:R)≤|t|->ay t=0:=fun t p=>by
   rcases n4.mp p with h|h
   . exact fL (cp h)
   . exact fL (cI (by linarith))
  rcases w with h|h|h<;>simp[v,me,h0 _ h]
 have f1:aj f:=(((d0.abs.measurable.const_mul e).add l.2.1)).indicator q;have ab:∀x,0 ≤ f x:=fun x=>by
  by_cases w:x∈Big
  . simp only[f,aG w];exact fb (by positivity) (l.2.2.1 x)
  . simp[f,bq w]
 have f':ah (fun x=>u x^2) Big:=(d0.pow 2).continuousOn.integrableOn_compact d1;have ar:∀x:E,f x^2≤Big.indicator (fun y=>2*e^2*(u y^2+d y^2)) x:=by
  intro x
  by_cases w:x∈Big
  ·simp only[f,aG w]
   have h1:(e * |u x| + d x)^2≤2*e^2*u x^2+2*d x^2:=by
    nlinarith[aa (e * |u x| - d x),ak (u x)]
   have f3:1≤e^2:=by nlinarith[gw]
   nlinarith[f3,aa (d x)]
  . simp[f,bq w]
 have r:c7 (fun x=>f x^2):=((gU q).mpr ((qH f' dp).const_mul (2*e^2))).mono' (f1.pow_const 2).aestronglyMeasurable (be _ fun x=>by rw[aJ (aa _)];exact ar x);have a2:∀t,dA ay t:=fun t=>kK.contDiffAt.differentiableAt (by simp)
 have a3:∀(n ψ:R->R) (k:R),(0≤k/\k≤1) → (∀t,t∉aw (-1:R) 2->ay t=0/\aN ay t=0) → (∀t,0≤ψ t) → ∀t,dA n t->|aN n t|≤ψ t → dA (fun s=>k*ay s*n s) t/\
  |aN (fun s=>k*ay s*n s) t| ≤(Y (-1:R) 2).indicator (fun s=>e * |n s| + ψ s) t:=by
  intro n ψ k hk g h3 t z a1;have f2:bg (fun s=>(k*ay s)*n s) (k*aN ay t*n t+k*ay t*aN n t) t:=((a2 t).hasDerivAt.const_mul k).mul z.hasDerivAt;refine⟨by simpa only[e3] using f2.differentiableAt,?_⟩;rw[show (fun s=>k*ay s*n s)=fun s=>(k*ay s)*n s from rfl,f2.deriv]
  by_cases p:t∈Y (-1:R) 2
  ·rw[aG p]
   calc
    |k*aN ay t*n t+k*ay t*aN n t| ≤ |k*aN ay t*n t| + |k*ay t*aN n t|:=oP _ _
    _=k * |aN ay t| * |n t| + k*ay t * |aN n t|:=by
     simp[cS,dP hk.1,dP (fM t)]
    _≤1*e * |n t| + 1*1*ψ t:=cx (c8 (ez hk.2 (hM t) (bX _) bN) (bX _)) (ez (by nlinarith[hk.1,hk.2,fM t,jb t]:k*ay t≤1*1) a1 (bX _) (by norm_num))
    _=e * |n t| + ψ t:=by ring
  ·have dn:t∉aw (-1:R) 2:=fun h=>p (bl h)
   rw[bq p,(g t dn).1,(g t dn).2];simp
 have g:∀t,t∉aw (-1:R) 2->ay t=0/\aN ay t=0:=by
  intro t p;have b1:t≤-1\/2≤t:=by
   by_contra hc;push Not at hc;exact p hc
  refine⟨fL b1,?_⟩;rcases b1 with h|h
  ·by_cases b0:t = -1
   ·
    subst b0;have c3:rm ay 0 (Iic (-1)) (-1):=(rP (-1:R) (Iic (-1)) (0:R)).congr (fun s hs=>fL (cI hs)) (fL (cI bz));rw[<-(a2 (-1)).hasDerivAt.hasDerivWithinAt.derivWithin (st (-1)),c3.derivWithin (st (-1))]
   ·have d2:ay =ᶠ[𝓝 t] 0:=by
     filter_upwards[mX (dr h b0)] with s hs
     exact fL (cI hs.le)
    simpa using d2.deriv_eq
  ·by_cases b0:t=2
   ·subst b0
    have c1:rm ay 0 (Ici 2) 2:=(rP (2:R) (Ici 2) (0:R)).congr (fun s hs=>fL (cp hs)) (fL (cp bz));rw[<-(a2 2).hasDerivAt.hasDerivWithinAt.derivWithin (ss 2),c1.derivWithin (ss 2)]
   ·have d2:ay =ᶠ[𝓝 t] 0:=by
     filter_upwards[iM (dr h (Ne.symm b0))] with s hs
     exact fL (cp hs.le)
    simpa using d2.deriv_eq
 have bi:eo v f c4:=by
  refine⟨(((kK.continuous.comp (ba 2 _ 0)).mul (kK.continuous.comp (ba 2 _ 1)) |>.mul (kK.continuous.comp (ba 2 _ 2))).mul d0).continuousOn,f1,ab,?_,?_,?_⟩
  ·intro b c
   obtain⟨m,hE,hd⟩:=l.2.2.2.1 b c;refine⟨m,hE,fun t b2 _=>?_⟩;obtain⟨z,a1⟩:=hd t b2 (by simp)
   by_cases df:b∈Y (-1:R) 2/\c∈Y (-1:R) 2
   ·have hl:=a3 (fun s=>u (B s b c)) (fun s=>d (B s b c)) (ay b*ay c) ⟨aI (fM b) (fM c),n8 (jb b) (fM c) (jb c)⟩ g (fun _=>l.2.2.1 _) t z a1
    have j:(fun s=>v (B s b c))=fun s=>ay b*ay c*ay s*u (B s b c):=by
     ext s;change ay s*ay b*ay c*u (B s b c)=_;ring
    rw[j];refine⟨hl.1,hl.2.trans ?_⟩
    by_cases p:t∈Y (-1:R) 2
    ·have bf:B t b c∈Big:=fun i=>by fin_cases i;exact p;exact df.1;exact df.2
     simp only[aG p,f,aG bf];exact bz
    . rw[bq p];exact ab _
   ·have h0:ay b*ay c=0:=by
     by_cases hb:b∈Y (-1:R) 2
     ·have hc:c∉aw (-1:R) 2:=fun hc=>df ⟨hb,bl hc⟩
      simp[(g c hc).1]
     . simp[(g b fun g0=>hb (bl g0)).1]
    have j:(fun s=>v (B s b c))=fun _=>0:=by
     ext s;change ay s*ay b*ay c*_=0;rw[show ay s*ay b*ay c=ay s*(ay b*ay c) by ring,h0];simp
    rw[j];exact⟨oW 0,by simp[ab _]⟩
  ·intro a c
   obtain⟨m,hE,hd⟩:=l.2.2.2.2.1 a c;refine⟨m,hE,fun t b2 _=>?_⟩;obtain⟨z,a1⟩:=hd t b2 (by simp)
   by_cases cV:a∈Y (-1:R) 2/\c∈Y (-1:R) 2
   ·have hl:=a3 (fun s=>u (B a s c)) (fun s=>d (B a s c)) (ay a*ay c) ⟨aI (fM a) (fM c),n8 (jb a) (fM c) (jb c)⟩ g (fun _=>l.2.2.1 _) t z a1
    have j:(fun s=>v (B a s c))=fun s=>ay a*ay c*ay s*u (B a s c):=by
     ext s;change ay a*ay s*ay c*u (B a s c)=_;ring
    rw[j];refine⟨hl.1,hl.2.trans ?_⟩
    by_cases p:t∈Y (-1:R) 2
    ·have bf:B a t c∈Big:=fun i=>by fin_cases i;exact cV.1;exact p;exact cV.2
     simp only[aG p,f,aG bf];exact bz
    . rw[bq p];exact ab _
   ·have h0:ay a*ay c=0:=by
     by_cases ha:a∈Y (-1:R) 2
     . simp[(g c fun hc=>cV ⟨ha,bl hc⟩).1]
     . simp[(g a fun cn=>ha (bl cn)).1]
    have j:(fun s=>v (B a s c))=fun _=>0:=by
     ext s;change ay a*ay s*ay c*_=0;rw[show ay a*ay s*ay c=ay s*(ay a*ay c) by ring,h0];simp
    rw[j];exact⟨oW 0,by simp[ab _]⟩
  ·intro a b
   obtain⟨m,hE,hd⟩:=l.2.2.2.2.2 a b;refine⟨m,hE,fun t b2 _=>?_⟩;obtain⟨z,a1⟩:=hd t b2 (by simp)
   by_cases d3:a∈Y (-1:R) 2/\b∈Y (-1:R) 2
   ·have hl:=a3 (fun s=>u (B a b s)) (fun s=>d (B a b s)) (ay a*ay b) ⟨aI (fM a) (fM b),n8 (jb a) (fM b) (jb b)⟩ g (fun _=>l.2.2.1 _) t z a1
    have j:(fun s=>v (B a b s))=fun s=>ay a*ay b*ay s*u (B a b s):=by
     ext s;simp[v,me,kE,kC,kD]
    rw[j];refine⟨hl.1,hl.2.trans ?_⟩
    by_cases p:t∈Y (-1:R) 2
    ·have bf:B a b t∈Big:=fun i=>by fin_cases i;exact d3.1;exact d3.2;exact p
     simp only[aG p,f,aG bf];exact bz
    . rw[bq p];exact ab _
   ·have h0:ay a*ay b=0:=by
     by_cases ha:a∈Y (-1:R) 2
     . simp[(g b fun hb=>d3 ⟨ha,bl hb⟩).1]
     . simp[(g a fun cn=>ha (bl cn)).1]
    have j:(fun s=>v (B a b s))=fun _=>0:=by
     ext s;change ay a*ay b*ay s*_=0;rw[h0];simp
    rw[j];exact⟨oW 0,by simp[ab _]⟩
 have e1:=u9 (by norm_num:(0:R)<2) o r bi;have gf:c7 (fun x:E=>v x^6):=by
  have dm:rl v:=qB (dK (-2) 2) fun x w i=>by
   refine bS.mp ?_
   by_contra h
   have h2:(2:R)≤|x i|:=(cK.mp h).le
   fin_cases i
   . exact w (o x (cI h2))
   . exact w (o x (cp (cI h2)))
   . exact w (o x (cp (cp h2)))
  exact ((mS.mp bi.1).pow 6).integrable_of_hasCompactSupport (dm.comp_left (nk (by norm_num)))
 have e2:∫x in a5,u x^6≤∫x:E,v x^6:=by
  calc
   ∫x in a5,u x^6=∫x in a5,v x^6:=cZ (bK 0 1) fun x w=>by
    simp[v,me,o7 (w 0),o7 (w 1),o7 (w 2)]
   _≤∫x:E,v x^6:=k1 gf (be _ fun _=>by positivity)
 have gP:∫x:E,f x^2≤2*e^2*∫x in Big,(u x^2+d x^2):=by
  calc
   ∫x:E,f x^2 ≤ ∫x:E,Big.indicator (fun y=>2*e^2*(u y^2+d y^2)) x:=by
    have gK:c7 (Big.indicator fun y=>2*e^2*(u y^2+d y^2)):=(gU q).mpr ((qH f' dp).const_mul (2*e^2));exact l8 r gK ar
   _=2*e^2*∫x in Big,(u x^2+d x^2):=by
    rw[fQ q,db]
 calc
  (∫x in a5,u x^6)^(1/3:R) ≤ (∫x:E,v x^6)^(1/3:R):=mF (cY fun _=>by positivity) e2 (by norm_num)
  _≤16*∫x:E,f x^2:=e1
  _≤32*e^2*∫x in Big,(u x^2+d x^2):=by linarith
def ds(f:E->R):Prop:=∀(x:E)(n:S->Z),f (x+tL (fun i=>(n i:R)))=f x
lemma pK{f:E->R}(hf:∀x,0 ≤ f x)(v:ah f a5)(u:ds f): ah f (aB (-1) 2)/\∫x in aB (-1) 2,f x≤27*∫x in a5,f x:=by
 let b:cs (S->S):=ci;let c:(S->S)->E:=fun m=>tL fun i=>(((m i:N):Z)-1:Z);let a:(S->S)->a9 E:=fun m=>(fun x:E=>x-c m) ⁻¹' a5;have j:aB (-1) 2⊆⋃ m∈b,a m:=by
  intro x w;simp only[c2];have a1:∀i:S,∃d:S,x i-(((d:N):Z)-1:Z)∈Y (0:R) 1:=by
   intro i;have k:=w i;change x i∈Y (-1:R) 2 at k
   by_cases h0:x i<0
   . exact⟨0,by
   simp;constructor<;>linarith[k.1]⟩
   ·by_cases h1:x i<1
    . exact⟨1,by
    simp;constructor<;>linarith⟩
    . exact⟨2,by push_cast;norm_num;constructor<;>linarith[k.2]⟩
  choose m hm using a1
  exact⟨m,bQ m,hm⟩
 have h:∀m:S->S,ah f (a m)/\∫x in a m,f x=∫x in a5,f x:=by
  intro m;let n:S->Z:=fun i=>((m i:N):Z)-1;have a3:ix (fun x:E=>x+c m) M M:=measurePreserving_add_right M (c m);have a2:(fun x:E=>x+c m) '' a5=a m:=by
   ext x;simp only[a,rj,ll];exact⟨fun⟨y,r,hxy⟩=>by rwa[<-hxy,add_sub_cancel_right],fun w=>⟨x-c m,w,sub_add_cancel _ _⟩⟩
  have t:∀y:E,f (y+c m)=f y:=fun y=>u y n;have p:aM (a m):=(bK 0 1).preimage (dC.sub_const _);have g:(fun y:E=>(a m).indicator f (y+c m))=a5.indicator f:=by
   ext y
   by_cases r:y∈a5
   ·have l:y+c m∈a m:=by simp[a,r]
    rw[aG l,aG r,t]
   ·have l:y+c m∉a m:=by simp[a,r]
    rw[bq l,bq r]
  have q:ah f (a m):=by
   rw[<-gU p];have h1:c7 (fun y:E=>(a m).indicator f (y+c m)):=by
    rw[g];exact (gU (bK 0 1)).mpr v
   simpa using h1.comp_add_right (-c m)
  refine⟨q,?_⟩;have z:(∫x:E,(a m).indicator f (x+c m))=∫x:E,(a m).indicator f x:=integral_add_right_eq_self (fun x:E=>(a m).indicator f x) (c m);rw[<-fQ p,<-z,g,fQ (s:=a5) (bK 0 1)]
 have e:ah f (⋃ m∈b,a m):=nA b fun m _=>(h m).1;refine⟨e.mono_set j,?_⟩
 calc
  ∫x in aB (-1) 2,f x ≤ ∫x in ⋃ m∈b,a m,f x:=dM e (be _ hf) j.eventuallyLE
  _≤∑m∈b,∫x in a m,f x:=q3 b (fun m _=>(bK 0 1).preimage (dC.sub_const _)) (fun m _=>(h m).1) hf
  _=27*∫x in a5,f x:=by
   simp_rw[(h _).2,gl];have o:b.card=27:=by simp[b]
   rw[o];simp
lemma sR: ∃C_tor:R,0<C_tor/\∀(u a:E->R),ds u->ds a → ah (fun x=>a x^2) a5 → eo u a c4 → (∫x in a5,u x^6)^(1/3:R) ≤C_tor*∫x in a5,(u x^2+a x^2):=by
 obtain⟨b,m,j⟩:=pz;refine⟨27*b,by
 positivity,fun u a k h i f=>?_⟩;have l:ah (fun x=>u x^2) a5:=((mS.mp f.1).pow 2).continuousOn.integrableOn_compact (dK 0 1);have g:ds (fun x=>a x^2):=fun x n=>by dsimp only;rw[h x n]
 have d:ds (fun x=>u x^2+a x^2):=fun x n=>by
  dsimp only;rw[k x n,h x n]
 obtain⟨c,_⟩:=pK (fun _=>aa _) i g;obtain⟨_,e⟩:=pK (fun x=>fb (aa (u x)) (aa (a x))) (l.add i) d
 calc
  (∫x in a5,u x^6)^(1/3:R) ≤ b*∫x in aB (-1) 2,(u x^2+a x^2):=j u a c f
  _≤b*(27*∫x in a5,(u x^2+a x^2)):=au e m.le
  _=27*b*∫x in a5,(u x^2+a x^2):=by ring
def aH(t:R):R:=if t≤0 then min 1 (-t) else if t≤1 then t else max 0 (2-t)
lemma fH:aE aH:=by
 have b:aE (fun t:R=>if t≤1 then t else max 0 (2-t)):=rv bI P i0 (P.max (P.sub bI)).continuousOn (fun _ a=>by change _=_ at a;rw[a];norm_num);exact rv bI P (P.min bI.neg).continuousOn b.continuousOn (fun _ a=>by change _=_ at a;rw[a];norm_num)
lemma sZ(t:R):aH t∈Y (0:R) 1:=by
 simp only[aH]
 split_ifs with b a
 . exact⟨fs bN (by linarith),ey _ _⟩
 . exact⟨(cK.mp b).le,a⟩
 . exact⟨cJ _ _,ft bN (by linarith)⟩
lemma lW{t:R}(a:t∈Y (0:R) 1):aH t=t:=by
 simp only[aH]
 split_ifs with b c
 . have:t=0:=fd b a.1;subst this;norm_num
 . rfl
 . exfalso;linarith[a.2]
lemma nw{t:R}(l:t∉({-1,0,1,2}:a9 R)): ∃c:R,|c|≤1/\bg aH c t/\(t∈aw (-1:R) 2->aH t∈aw (0:R) 1):=by
 have i:t≠-1:=fun h=>l (by simp[h]);have k:t≠0:=fun h=>l (by simp[h]);have e:t≠1:=fun h=>l (by simp[h]);have f:t≠2:=fun h=>l (by simp[h])
 by_cases n:t < -1
 ·refine⟨0,by norm_num,(g9 t (1:R)).congr_of_eventuallyEq ?_,fun h=>gz h.1 (cF.mpr n.le)⟩
  filter_upwards[mX n] with s a
  simp[aH,(show s≤0 by linarith),jw (by linarith:(1:R)≤-s)]
 ·by_cases o:t<0
  ·have m : -1<t:=dr (cF.mp n) i.symm
   refine⟨-1,by
   norm_num,(d' t).fun_neg.congr_of_eventuallyEq ?_,fun _=>by simp[aH,o.le,i9 (by linarith : -t≤1)];constructor<;>linarith⟩
   filter_upwards[mN m o] with s a
   simp[aH,a.2.le,i9 (by linarith[a.1] : -s≤1)]
  ·by_cases b:t<1
   ·have d:0<t:=dr (cF.mp o) k.symm
    refine⟨1,by
    norm_num,(d' t).congr_of_eventuallyEq ?_,fun _=>by rw[lW ⟨d.le,b.le⟩];exact⟨d,b⟩⟩
    filter_upwards[mN d b] with s a
    exact lW ⟨a.1.le,a.2.le⟩
   ·by_cases p:t<2
    ·have g:1<t:=dr (cF.mp b) e.symm
     have q:bg (fun s:R=>2-s) (-1) t:=by
      simpa using (g9 t (2:R)).fun_sub (d' t)
     refine⟨-1,by norm_num,q.congr_of_eventuallyEq ?_,fun _=>by
      simp[aH,cK.mpr (by linarith:0<t),cK.mpr g,gE (by linarith:0≤2-t)];constructor<;>linarith⟩
     filter_upwards[mN g p] with s a
     simp[aH,cK.mpr (by linarith[a.1]:0 < s),cK.mpr a.1,gE (by linarith[a.2]:0≤2-s)]
    ·have j:2<t:=dr (cF.mp p) f.symm
     refine⟨0,by
     norm_num,(g9 t (0:R)).congr_of_eventuallyEq ?_,fun h=>gz h.2 (cF.mpr j.le)⟩
     filter_upwards[iM j] with s a
     simp[aH,cK.mpr (by linarith:0 < s),cK.mpr (by linarith:1 < s),iN (by linarith:2-s≤0)]
def dX(x:E):E:=B (aH (x 0)) (aH (x 1)) (aH (x 2))
lemma jE(x:E):dX x∈a5:=fun i=>by
 fin_cases i<;>exact sZ _
lemma pL{f:E->R}(i:∀x,0 ≤ f x)(e:aj f)(y:ah f a5): ah (fun x=>f (dX x)) (aB (-1) 2)/\ ∫x in aB (-1) 2,f (dX x)=27*∫x in a5,f x:=by
 have q:∀g:R->V,aj g → ∫⁻t in Y (-1:R) 2,g (aH t)=3*∫⁻t in Y (0:R) 1,g t:=by
  intro g hg;have j:Y (-1:R) 2=Y (-1:R) 0∪Ioc (0:R) 2:=(Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm;have k:Ioc (0:R) 2=Ioc (0:R) 1∪Ioc (1:R) 2:=(Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm;rw[j,mz s6 (ry.mpr fun t d=>cK.mpr d.2.1 d.1.2),k,mz s6 (ry.mpr fun t d=>cK.mpr d.2.1 d.1.2),mx (os (a:=(0:R)) (b:=1))];have ha:∫⁻t in Y (-1:R) 0,g (aH t)=∫⁻t in Y (0:R) 1,g t:=by
   have hc:∫⁻t in Y (-1:R) 0,g (aH t)=∫⁻t in Y (-1:R) 0,g (-t):=dc ap fun t d=>by
    simp[aH,d.2,i9 (by linarith[d.1] : -t≤1)]
   rw[hc,<-dF ap,<-dF ap];have u:(∫⁻t:R,(Y (0:R) 1).indicator g (-t)) =∫⁻t:R,(Y (0:R) 1).indicator g t:=(qT (M:bD R)).lintegral_comp (hg.indicator ap);rw[<-u];refine cg fun t=>?_
   by_cases d:t∈Y (-1:R) 0
   ·have r : -t∈Y (0:R) 1:=⟨by linarith[d.2],by linarith[d.1]⟩
    simp[d,r]
   ·have r : -t∉Y (0:R) 1:=fun h=>d ⟨by linarith[h.2],by linarith[h.1]⟩
    simp[d,r]
  have hb:∫⁻t in Y (0:R) 1,g (aH t)=∫⁻t in Y (0:R) 1,g t:=dc ap fun t d=>by rw[lW d]
  have hc:∫⁻t in Ioc (1:R) 2,g (aH t)=∫⁻t in Y (0:R) 1,g t:=by
   rw[mx os];have h1:∫⁻t in Y (1:R) 2,g (aH t)=∫⁻t in Y (1:R) 2,g (2-t):=dc ap fun t d=>by
    by_cases v:t=1
    . subst v;norm_num[aH]
    ·have hp:1<t:=dr d.1 (Ne.symm v)
     simp[aH,cK.mpr (by linarith:0<t),cK.mpr hp,gE (by linarith[d.2]:0≤2-t)]
   rw[h1,<-dF ap,<-dF ap];have ab:ix (fun t:R=>(2:R) + -t) M M:=(ow M (2:R)).comp (qT M);have a2:(∫⁻t:R,(Y (0:R) 1).indicator g (2-t)) =∫⁻t:R,(Y (0:R) 1).indicator g t:=by
    simpa only[so] using ab.lintegral_comp (hg.indicator ap)
   rw[<-a2];refine cg fun t=>?_
   by_cases d:t∈Y (1:R) 2
   ·have p:2-t∈Y (0:R) 1:=⟨by linarith[d.2],by linarith[d.1]⟩
    simp[d,p]
   ·have p:2-t∉Y (0:R) 1:=fun h=>d ⟨by linarith[h.2],by linarith[h.1]⟩
    simp[d,p]
  rw[ha,hb,hc];ring
 have z:aj (fun x:E=>L (f (dX x))):=(e.comp (cT.comp (((fH.comp (ba 2 _ 0)).prodMk (fH.comp (ba 2 _ 1))).prodMk (fH.comp (ba 2 _ 2)))).measurable).ennreal_ofReal;have w:∫⁻x in aB (-1) 2,L (f (dX x)) =27*∫⁻x in a5,L (f x):=by
  rw[jK (-1) 2 z,a5,jK 0 1 (wb e)];have l:=cT.measurable;have m:∀a b,∫⁻c in Y (-1:R) 2,L (f (dX (B a b c))) =3*∫⁻c in Y (0:R) 1,L (f (B (aH a) (aH b) c)):=fun a b=>q (fun c=>L (f (B (aH a) (aH b) c))) ((wb e).comp (l.comp ((bj (a:=(aH a,aH b))).prodMk dC)))
  trans (∫⁻a in Y (-1:R) 2,∫⁻b in Y (-1:R) 2,3*∫⁻c in Y (0:R) 1,L (f (B (aH a) (aH b) c)))
  . exact cg fun a=>cg fun b=>m a b
  have n:∀a,∫⁻b in Y (-1:R) 2,3*∫⁻c in Y (0:R) 1,L (f (B (aH a) (aH b) c)) =9*∫⁻b in Y (0:R) 1,∫⁻c in Y (0:R) 1,L (f (B (aH a) b c)):=by
   intro a;have a1:aj (fun b=>∫⁻c in Y (0:R) 1,L (f (B (aH a) b c))):=((wb e).comp (l.comp ((bj.prodMk aX).prodMk bm))).lintegral_prod_right';rw[eh 3 (show aj (fun b=>∫⁻c in Y (0:R) 1,L (f (B (aH a) (aH b) c))) from a1.comp fH.measurable),q _ a1];ring
  trans (∫⁻a in Y (-1:R) 2,9*∫⁻b in Y (0:R) 1,∫⁻c in Y (0:R) 1,L (f (B (aH a) b c)))
  . exact cg fun a=>n a
  have a3:aj (fun a=>∫⁻b in Y (0:R) 1,∫⁻c in Y (0:R) 1,L (f (B a b c))):=(w9 (w9 ((wb e).comp l)));rw[eh 9 (show aj (fun a=>∫⁻b in Y (0:R) 1, ∫⁻c in Y (0:R) 1,L (f (B (aH a) b c))) from a3.comp fH.measurable),q _ a3,<-e3];norm_num
 have s:∫⁻x in a5,L (f x)<⊤:=by
  have:=y.2;rwa[iy (be _ i)] at this
 have o:ah (fun x=>f (dX x)) (aB (-1) 2):=⟨(e.comp (cT.comp (((fH.comp (ba 2 _ 0)).prodMk (fH.comp (ba 2 _ 1))).prodMk (fH.comp (ba 2 _ 2)))).measurable).aestronglyMeasurable,by
  rw[iy (be _ fun _=>i _),w]
  exact uS (by simp) s⟩
 refine⟨o,?_⟩;rw[<-uT (cY fun _=>i _) (aI (by norm_num) (cY fun _=>i _)),cP o (be _ fun _=>i _),aQ (by norm_num),jR,cP y (be _ i),w]
lemma sQ: ∃C_cube:R,0<C_cube/\∀(c:S->R)(s:R),0 < s → ∀u:E->R,(∀x∈aB c (fun i=>c i+s),dA u x) → aA (fun x=>U (C R u x)) (aB c (fun i=>c i+s)) → (∫x in aB c (fun i=>c i+s),(u x-(wd (M (aB c (fun i=>c i+s))))⁻¹ *∫y in aB c (fun i=>c i+s),u y)^6)^(1/3:R) ≤C_cube*∫x in aB c (fun i=>c i+s),(U (C R u x))^2:=by
 obtain⟨m,hC,h4⟩:=pz;refine⟨270*m,by positivity,fun c s hs u h8 hk=>?_⟩;let cV:E:=tL c;let e:E->E:=fun y=>cV+s•y;set g:=aB c (fun i=>c i+s);have o:∀y∈a5,e y∈g:=fun y q i=>by
  have gP:0≤y i/\y i≤1:=q i;change c i≤c i+s*y i/\c i+s*y i≤c i+s;constructor<;>nlinarith[gP.1,gP.2,hs]
 have h6:aA u g:=fun x hx=>(h8 x hx).continuousAt.continuousWithinAt;let w0:E->R:=fun y=>u (e y);set a2:R:=∫y in a5,w0 y;let w:E->R:=fun y=>w0 y-a2;let g0:E->R:=a5.indicator fun y=>s*U (C R u (e y));have f2:aE e:=(P (y:=cV)).add (bI.const_smul s);have e1:aA (fun y=>s*U (C R u (e y))) a5:=cD.mul (hk.comp f2.continuousOn o);have c1:aj g0:=eN (bK 0 1) e1;have b0:∀y,0≤g0 y:=fun y=>by
  by_cases q:y∈a5
  . simp only[g0,aG q];positivity
  . simp[g0,bq q]
 have e2:ah (fun y=>g0 y^2) a5:=by
  have hc:aA (fun y=>(s*U (C R u (e y)))^2) a5:=e1.pow 2;exact (iK hc (dK 0 1)).congr_fun (fun y q=>by dsimp only;rw[show g0 y=s*U (C R u (e y)) from aG q _]) (bK 0 1)
 have ab:∀y∈a5,∀i:S,ek w (s•(C R u (e y))) y/\U (s•C R u (e y))≤g0 y:=by
  intro y q i;have hj:ek e (s•ContinuousLinearMap.id R E) y:=((gB y).const_smul s).const_add cV;have bf:ek w (s•C R u (e y)) y:=by
   have ho:ek w ((C R u (e y)).comp (s•ContinuousLinearMap.id R E)) y:=((h8 (e y) (o y q)).hasFDerivAt.comp y hj).sub_const a2;have gK:(C R u (e y)).comp (s•ContinuousLinearMap.id R E)=s•C R u (e y):=by
    ext v;simp
   rwa[gK] at ho
  exact⟨bf,by simp only[g0,aG q,aT,aJ hs.le];exact bz⟩
 have j:∀(i:S)(a b d t:R),bg (fun r=>match i with|0 => B r b d|1 => B a r d|2 => B a b r)
  (aU i 1) t:=by
  intro i a b d t
  fin_cases i
  ·have b2:(fun r=>B r b d)=fun r=>B 0 b d+r•aU 0 (1:R):=by
    ext r l;fin_cases l<;>simp[B]
   rw[b2];simpa using ((d' t).smul_const (aU 0 (1:R))).const_add (B 0 b d)
  ·have b2:(fun r=>B a r d)=fun r=>B a 0 d+r•aU 1 (1:R):=by
    ext r l;fin_cases l<;>simp[B]
   rw[b2];simpa using ((d' t).smul_const (aU 1 (1:R))).const_add (B a 0 d)
  ·have b2:(fun r=>B a b r)=fun r=>B a b 0+r•aU 2 (1:R):=by
    ext r l;fin_cases l<;>simp[B]
   rw[b2];simpa using ((d' t).smul_const (aU 2 (1:R))).const_add (B a b 0)
 have k:eo w g0 a5:=by
  have hh:aA w a5:=(h6.comp f2.continuousOn o).sub cD;refine⟨hh,c1,b0,?_,?_,?_⟩
  ·intro b d;refine⟨∅,fA,fun t _ ht=>?_⟩
   have hm:=i7 ht;obtain⟨d1,a3⟩:=ab (B t b d) hm 0;have n:bg (fun r=>(B r b d)) (aU 0 1) t:=j 0 0 b d t;have hd:bg (fun r=>w (B r b d)) ((s•C R u (e (B t b d))) (aU 0 1)) t:=by exact d1.comp_hasDerivAt t n
   refine⟨hd.differentiableAt,?_⟩;rw[hd.deriv]
   calc
    |((s•C R u (e (B t b d))) (aU 0 1))| ≤ U (s•C R u (e (B t b d)))*U (aU (0:S) (1:R):E):=(s•C R u (e (B t b d))).le_opNorm _
    _≤g0 (B t b d):=by simp[a3]
  ·intro a d;refine⟨∅,fA,fun t _ ht=>?_⟩
   have hm:=i7 ht;obtain⟨d1,a3⟩:=ab (B a t d) hm 1;have n:bg (fun r=>(B a r d)) (aU 1 1) t:=by simpa using j 1 a 0 d t
   have hd:bg (fun r=>w (B a r d)) ((s•C R u (e (B a t d))) (aU 1 1)) t:=by exact d1.comp_hasDerivAt t n
   refine⟨hd.differentiableAt,?_⟩;rw[hd.deriv];exact b3 ((s•C R u (e (B a t d))).le_opNorm _) (by simp[a3])
  ·intro a b;refine⟨∅,fA,fun t _ ht=>?_⟩
   have hm:=i7 ht;obtain⟨d1,a3⟩:=ab (B a b t) hm 2;have n:bg (fun r=>(B a b r)) (aU 2 1) t:=by simpa using j 2 a b 0 t
   have hd:bg (fun r=>w (B a b r)) ((s•C R u (e (B a b t))) (aU 2 1)) t:=by exact d1.comp_hasDerivAt t n
   refine⟨hd.differentiableAt,?_⟩;rw[hd.deriv];exact b3 ((s•C R u (e (B a b t))).le_opNorm _) (by simp[a3])
 let wf:E->R:=fun y=>w (dX y);let gf:E->R:=fun y=>g0 (dX y);have d0:eo wf gf c4:=by
  have dp:aE dX:=cT.comp (((fH.comp (ba 2 _ 0)).prodMk (fH.comp (ba 2 _ 1))).prodMk (fH.comp (ba 2 _ 2)));refine⟨(k.1.comp dp.continuousOn fun y _=>jE y),c1.comp dp.measurable,fun y=>b0 _,?_,?_,?_⟩
  ·intro b d
   refine⟨{-1,0,1,2},(Set.toFinite _).countable,fun t ht _=>?_⟩;obtain⟨r,hr,b1,_⟩:=nw ht;obtain⟨bf,a3⟩:=ab (dX (B t b d)) (jE _) 0;have n:bg (fun s=>B s (aH b) (aH d)) (aU 0 1) (aH t):=j 0 0 (aH b) (aH d) (aH t);have a1:bg ((fun s=>w (B s (aH b) (aH d)))∘aH) (((s•C R u (e (dX (B t b d)))) (aU 0 1))*r) t:=by exact (bf.comp_hasDerivAt (aH t) n).comp t b1
   refine⟨a1.differentiableAt,?_⟩;change |aN ((fun s=>w (B s (aH b) (aH d)))∘aH) t|≤_;rw[a1.deriv,cS]
   calc
    |(s•C R u (e (dX (B t b d)))) (aU 0 1)| * |r| ≤ gf (B t b d)*1:=ez
     (b3 ((s•C R u (e _)).le_opNorm _) (by simpa using a3))
     hr (bX _) (b0 _)
    _=gf (B t b d):=cz _
  ·intro a d
   refine⟨{-1,0,1,2},(Set.toFinite _).countable,fun t ht _=>?_⟩;obtain⟨r,hr,b1,_⟩:=nw ht;obtain⟨bf,a3⟩:=ab (dX (B a t d)) (jE _) 1;have n:bg (fun s=>(B (aH a) s (aH d))) (aU 1 1) (aH t):=by simpa using j 1 (aH a) 0 (aH d) (aH t)
   have a1:bg ((fun s=>w (B (aH a) s (aH d)))∘aH) (((s•C R u (e (dX (B a t d)))) (aU 1 1))*r) t:=by exact (bf.comp_hasDerivAt (aH t) n).comp t b1
   refine⟨a1.differentiableAt,?_⟩;change |aN ((fun s=>w (B (aH a) s (aH d)))∘aH) t|≤_;rw[a1.deriv,cS];exact b3 (ez (b3 ((s•C R u (e _)).le_opNorm _) (by simp[a3])) hr (bX _) (b0 _)) (cz _).le
  ·intro a b
   refine⟨{-1,0,1,2},(Set.toFinite _).countable,fun t ht _=>?_⟩;obtain⟨r,hr,b1,_⟩:=nw ht;obtain⟨bf,a3⟩:=ab (dX (B a b t)) (jE _) 2;have n:bg (fun s=>(B (aH a) (aH b) s)) (aU 2 1) (aH t):=by simpa using j 2 (aH a) (aH b) 0 (aH t)
   have a1:bg ((fun s=>w (B (aH a) (aH b) s))∘aH) (((s•C R u (e (dX (B a b t)))) (aU 2 1))*r) t:=by exact (bf.comp_hasDerivAt (aH t) n).comp t b1
   refine⟨a1.differentiableAt,?_⟩;change |aN ((fun s=>w (B (aH a) (aH b) s))∘aH) t|≤_;rw[a1.deriv,cS];exact b3 (ez (b3 ((s•C R u (e _)).le_opNorm _) (by simp[a3])) hr (bX _) (b0 _)) (cz _).le
 have d3:∫y in a5,w y^2≤9*∫y in a5,g0 y^2:=by
  have hp:=m8 (lo:=0) (hi:=1) (fun _=>ie) e2 k;have f3:(wd (M a5))⁻¹*∫y in a5,w y=0:=by
   have h7:ah w0 a5:=(iK (h6.comp f2.continuousOn o)) (dK 0 1);have hg:ah (fun _:E=>a2) a5:=gT (hs:=by rw[nU];exact og);rw[nU,oj,inv_one,bM,show (∫y in a5,w y)=(∫y in a5,w0 y) - ∫_y in a5,a2 from l9 h7 hg,oy,e8,nU,oj,lL,lO]
  change ∫y in a5,(w y-(wd (M a5))⁻¹*∫z in a5,w z)^2≤_ at hp;rw[f3] at hp;norm_num at hp;exact hp
 have ha:aj (a5.indicator fun y=>w y^2):=eN (bK 0 1) (k.1.pow 2);obtain⟨bi,cn⟩:=pL (fun _=>aa _) (c1.pow_const 2) e2
 obtain⟨df,d2⟩:=pL (f:=a5.indicator fun y=>w y^2) (fun y=>by by_cases q:y∈a5<;>simp[q,aa])
  ha ((iK (k.1.pow 2) (dK 0 1)).congr_fun (fun y q=>(aG q _).symm) (bK 0 1))
 have c0:∫x in aB (-1) 2,wf x^2=27*∫y in a5,w y^2:=by
  have h1:∀x:E,(a5.indicator fun y=>w y^2) (dX x)=wf x^2:=fun x=>aG (jE x) _;have h2:∫y in a5,a5.indicator (fun z=>w z^2) y=∫y in a5,w y^2:=cZ (bK 0 1) fun y q=>aG q _;simpa only[h1,h2] using d2
 have c3:ah (fun x=>wf x^2) (aB (-1) 2):=df.congr_fun (fun x _=>aG (jE x) _) (bK (-1) 2);have dm:(∫y in a5,w y^6)^(1/3:R) ≤270*m*∫y in a5,g0 y^2:=by
  have h1:∫y in a5,w y^6=∫y in a5,wf y^6:=cZ (bK 0 1) fun y q=>by
   have:dX y=y:=by
    ext i;fin_cases i<;>simp[dX,kE,kC,kD,lW (q _)]
   simp[wf,this]
  rw[h1]
  calc
   (∫y in a5,wf y^6)^(1/3:R) ≤ m*∫x in aB (-1) 2,(wf x^2+gf x^2):=h4 wf gf bi d0
   _=m*((27*∫y in a5,w y^2)+(27*∫y in a5,g0 y^2)):=by
    have gw:(∫x in aB (-1) 2,(wf x^2+gf x^2)) =(∫x in aB (-1) 2,wf x^2)+∫x in aB (-1) 2,gf x^2:=eD c3 bi;rw[gw,c0,cn]
   _ ≤ m*((27*(9*∫y in a5,g0 y^2))+(27*∫y in a5,g0 y^2)):=au (cx (au d3 (by norm_num)) bz) hC.le
   _=270*m*∫y in a5,g0 y^2:=by ring
 have dn:e '' a5=g:=by
  ext x;refine⟨?_,fun hx=>⟨s⁻¹•(x-cV),fun i=>?_,by
  simp[e,dW hs.ne']⟩⟩
  . rintro⟨y,q,rfl⟩;exact o y q
  ·have h3:c i≤x i/\x i≤c i+s:=hx i
   change 0 ≤ s⁻¹*(x i-c i)/\s⁻¹*(x i-c i)≤1;refine⟨aI (bY.mpr hs.le) (by linarith[h3.1]),?_⟩;rw[kg hs,cz];linarith[h3.2]
 have ar:∀p:E->R,∫x in g,p x=s^3*∫y in a5,p (e y):=by
  intro p;rw[<-fQ (s:=g) (bK c _),<-fQ (s:=a5) (bK 0 1)];have h2:(∫x:E,g.indicator p x)=∫z:E,g.indicator p (cV+z):=(qW (fun x:E=>g.indicator p x) cV).symm;have h1:=(M:bD E).integral_comp_smul (a5.indicator fun y:E=>p (e y)) s⁻¹;have h0:r4 R E=3:=by simp
  simp only[h0,dQ,lA,bx (fu hs 3),bo] at h1;rw[h2,<-h1];congr 1;funext z
  by_cases q:s⁻¹•z∈a5
  ·have hz:cV+z=e (s⁻¹•z):=by simp[e,dW hs.ne']
   rw[aG q,hz,aG (o _ q)]
  ·have hn:cV+z∉g:=fun h=>by
    rw[<-dn] at h;obtain⟨w,hw,b2⟩:=h;have:w=s⁻¹•z:=by
     have he:s•w=z:=add_left_cancel b2;rw[<-he,ju hs.ne']
    exact q (this▸hw)
   rw[bq q,bq hn]
 have f1:wd (M g)=s^3:=by
  have h9:0≤∏i:S,(c i+s-c i):=ve fun _ _=>by linarith
  rw[cf (fun i=>by linarith),f7 h9,d9];ring
 have f':(wd (M g))⁻¹*∫y in g,u y=a2:=by
  rw[f1,ar u,kf (fu hs 3).ne']
 have hb:(∫x in g,(u x-a2)^6)^(1/3:R) = s*(∫y in a5,w y^6)^(1/3:R):=by
  have hf:(3:R)*(1/3)=1:=by norm_num
  rw[ar (fun x=>(u x-a2)^6),oE (by positivity) (cY fun _=>by positivity),<-dg s 3,<-d5 hs.le,Nat.cast_ofNat,hf,li]
 have hl:s*∫y in a5,g0 y^2=∫x in g,(U (C R u x))^2:=by
  rw[ar (fun x=>(U (C R u x))^2)];have:∫y in a5,g0 y^2=s^2*∫y in a5,(U (C R u (e y)))^2:=by
   rw[<-db];exact cZ (bK 0 1) fun y q=>by
    simp[g0,aG q];ring
  rw[this];ring
 rw[f',hb]
 calc
  s*(∫y in a5,w y^6)^(1/3:R) ≤ s*(270*m*∫y in a5,g0 y^2):=au dm hs.le
  _=270*m*(s*∫y in a5,g0 y^2):=by ring
  _=270*m*∫x in g,(U (C R u x))^2:=by rw[hl]
def ig:a9 E:={z:E|9≤(U z)^2/\(U z)^2≤12}
def bb:a9 E:={z:E|2<(U z)^2/\(U z)^2<49}
def cO:bE 6->S->R
 | 0 => ![3/2,-7/2,-7/2]
 | 1 => ![-7/2,3/2,-7/2]
 | 2 => ![-7/2,-7/2,3/2]
 | 3 => ![-7/2,-7/2,-7/2]
 | 4 => ![-7/2,-7/2,-7/2]
 | 5 => ![-7/2,-7/2,-7/2]
def cN:bE 6->S->R
 | 0 => ![7/2,7/2,7/2]
 | 1 => ![7/2,7/2,7/2]
 | 2 => ![7/2,7/2,7/2]
 | 3 => ![-3/2,7/2,7/2]
 | 4 => ![7/2,-3/2,7/2]
 | 5 => ![7/2,7/2,-3/2]
def aR(r:bE 6):a9 E:=aB (cO r) (cN r)
lemma kJ(r:bE 6)(i:S):cO r i<cN r i:=by
 fin_cases r<;>fin_cases i<;>norm_num[cO,cN]
lemma gM(r:bE 6):aR r⊆bb:=by
 intro z d;have b:cO r 0≤z 0/\z 0≤cN r 0:=d 0;have a:cO r 1≤z 1/\z 1≤cN r 1:=d 1;have c:cO r 2≤z 2/\z 2≤cN r 2:=d 2;refine⟨?_,?_⟩<;>rw[bA]
 ·have h:=aa (z 0);have e:=aa (z 1);have j:=aa (z 2)
  fin_cases r<;>(dsimp[cO,cN] at b a c;norm_num at b a c;nlinarith)
 ·have f:z 0^2≤49/4:=by fin_cases r<;>(dsimp[cO,cN] at b;norm_num at b;nlinarith)
  have i:z 1^2≤49/4:=by fin_cases r<;>(dsimp[cO,cN] at a;norm_num at a;nlinarith)
  have g:z 2^2≤49/4:=by fin_cases r<;>(dsimp[cO,cN] at c;norm_num at c;nlinarith)
  linarith
lemma sv:ig⊆⋃ r:bE 6,aR r:=by
 intro z ⟨hlo,hhi⟩;rw[bA] at hlo hhi;simp only[c2];have a:∀i:S,z i∈Y (-7/2:R) (7/2):=fun i=>by
  have g:z i^2≤(7/2:R)^2:=by
   have j:=aa (z 0);have f:=aa (z 1);have k:=aa (z 2)
   fin_cases i;(change z 0^2≤_;linarith);(change z 1^2≤_;linarith);(change z 2^2≤_;linarith)
  exact⟨by nlinarith[aa (z i-7/2)],by nlinarith[aa (z i+7/2)]⟩
 have c:(3/2:R)≤|z 0|\/(3/2:R)≤|z 1|\/(3/2:R)≤|z 2|:=by
  by_contra d;push Not at d
  have j:z 0^2<(3/2)^2:=by nlinarith[ct.mp d.1]
  have f:z 1^2<(3/2)^2:=by nlinarith[ct.mp d.2.1]
  have k:z 2^2<(3/2)^2:=by nlinarith[ct.mp d.2.2]
  linarith
 rcases c with h|h|h
 ·rcases n4.mp h with b|e
  . exact⟨0,fun i=>by fin_cases i<;>simp[cO,cN,b,(a _).1,(a _).2]⟩
  . exact⟨3,fun i=>by fin_cases i <;>(simp[cO,cN,(a _).1,(a _).2];try linarith)⟩
 ·rcases n4.mp h with b|e
  . exact⟨1,fun i=>by fin_cases i<;>simp[cO,cN,b,(a _).1,(a _).2]⟩
  . exact⟨4,fun i=>by fin_cases i <;>(simp[cO,cN,(a _).1,(a _).2];try linarith)⟩
 ·rcases n4.mp h with b|e
  . exact⟨2,fun i=>by fin_cases i<;>simp[cO,cN,b,(a _).1,(a _).2]⟩
  . exact⟨5,fun i=>by fin_cases i <;>(simp[cO,cN,(a _).1,(a _).2];try linarith)⟩
lemma m9{r:bE 6}(b:r≠3):1≤wd (M (aR 0∩aR r)):=by
 have a:aR 0∩aR r =aB (fun i=>max (cO 0 i) (cO r i)) (fun i=>min (cN 0 i) (cN r i)):=by
  ext z;exact⟨fun⟨h1,h2⟩ i=>⟨ft (h1 i).1 (h2 i).1,fs (h1 i).2 (h2 i).2⟩,fun h=>⟨fun i=>⟨b3 (cJ _ _) (h i).1,b3 (h i).2 (ey _ _)⟩,fun i=>⟨b3 (cE _ _) (h i).1,b3 (h i).2 (fe _ _)⟩⟩⟩
 rw[a,cf (fun i=>by
  fin_cases r<;>(try exact gz rfl b)<;>fin_cases i<;>norm_num[cO,cN])]
 fin_cases r<;>(try exact gz rfl b) <;>(simp[d9,cO,cN];norm_num)
lemma q4:1≤wd (M (aR 1∩aR 3)):=by
 have a:aR 1∩aR 3 =aB (fun i=>max (cO 1 i) (cO 3 i)) (fun i=>min (cN 1 i) (cN 3 i)):=by
  ext z;exact⟨fun⟨h1,h2⟩ i=>⟨ft (h1 i).1 (h2 i).1,fs (h1 i).2 (h2 i).2⟩,fun h=>⟨fun i=>⟨b3 (cJ _ _) (h i).1,b3 (h i).2 (ey _ _)⟩,fun i=>⟨b3 (cE _ _) (h i).1,b3 (h i).2 (fe _ _)⟩⟩⟩
 rw[a,cf (fun i=>by fin_cases i<;>norm_num[cO,cN])]
 simp[d9,cO,cN];norm_num
lemma q7:wd (M (aR 0))=98:=by
 rw[aR,cf (fun i=>(kJ 0 i).le)];simp[d9,cO,cN];norm_num
lemma sL: ∃C_ann:R,0<C_ann/\∀u:E->R,(∀z∈bb,dA u z) → aA (fun z=>U (C R u z)) bb → ah (fun z=>(U (C R u z))^2) bb → ∫z in ig,(u z-(98:R)⁻¹*∫w in aR 0,u w)^2 ≤C_ann*∫z in bb,(U (C R u z))^2:=by
 refine⟨6000000,by
 norm_num,fun u k cV b0=>?_⟩;set c:=(wd (M (aR 0)))⁻¹*∫w in aR 0,u w;have ab:(98:R)⁻¹*∫w in aR 0,u w=c:=by simp only[c,q7]
 rw[ab];set I:=∫z in bb,(U (C R u z))^2;have e1:0≤I:=iY;have g:∀r:bE 6, ∫z in aR r,(u z-(wd (M (aR r)))⁻¹*∫w in aR r,u w)^2≤310*I:=by
  intro r;have h:=gM r;let f:E->R:=(aR r).indicator fun z=>U (C R u z);have d0:aj f:=eN (bK _ _) (cV.mono h);have c0:ah (fun z=>f z^2) (aR r):=(b0.mono_set h).congr_fun (fun z p=>by simp[f,p]) (bK _ _);have b2:eo u f (aR r):=by
   refine⟨fun z p=>(k z (h p)).continuousAt.continuousWithinAt,d0,fun z=>by by_cases p:z∈aR r<;>simp[f,p],?_,?_,?_⟩
   ·intro b d;refine⟨∅,fA,fun t _ ht=>?_⟩
    have v:=i7 ht;have j:bg (fun s=>B s b d) (aU 0 (1:R)) t:=by
     have y:(fun s=>B s b d)=fun s=>B 0 b d+s•aU 0 (1:R):=by
      ext s l;fin_cases l<;>simp[B]
     rw[y];simpa using ((d' t).smul_const (aU 0 (1:R))).const_add (B 0 b d)
    have hd:bg (fun s=>u (B s b d)) (C R u _ (aU 0 (1:R))) t:=(k _ (h v)).hasFDerivAt.comp_hasDerivAt t j
    exact⟨hd.differentiableAt,by
     rw[hd.deriv];exact b3 ((C R u _).le_opNorm _) (by simp[f,aG v])⟩
   ·intro a d;refine⟨∅,fA,fun t _ ht=>?_⟩
    have v:=i7 ht;have j:bg (fun s=>B a s d) (aU 1 (1:R)) t:=by
     have y:(fun s=>B a s d)=fun s=>B a 0 d+s•aU 1 (1:R):=by
      ext s l;fin_cases l<;>simp[B]
     rw[y];simpa using ((d' t).smul_const (aU 1 (1:R))).const_add (B a 0 d)
    have hd:bg (fun s=>u (B a s d)) (C R u _ (aU 1 (1:R))) t:=(k _ (h v)).hasFDerivAt.comp_hasDerivAt t j
    exact⟨hd.differentiableAt,by
     rw[hd.deriv];exact b3 ((C R u _).le_opNorm _) (by simp[f,aG v])⟩
   ·intro a b;refine⟨∅,fA,fun t _ ht=>?_⟩
    have v:=i7 ht;have j:bg (fun s=>B a b s) (aU 2 (1:R)) t:=by
     have y:(fun s=>B a b s)=fun s=>B a b 0+s•aU 2 (1:R):=by
      ext s l;fin_cases l<;>simp[B]
     rw[y];simpa using ((d' t).smul_const (aU 2 (1:R))).const_add (B a b 0)
    have hd:bg (fun s=>u (B a b s)) (C R u _ (aU 2 (1:R))) t:=(k _ (h v)).hasFDerivAt.comp_hasDerivAt t j
    exact⟨hd.differentiableAt,by
     rw[hd.deriv];exact b3 ((C R u _).le_opNorm _) (by simp[f,aG v])⟩
  have hp:=m8 (kJ r) c0 b2;have bf:3*((cN r 0-cO r 0)^2+(cN r 1-cO r 1)^2 +(cN r 2-cO r 2)^2)≤310:=by
   fin_cases r<;>(dsimp[cO,cN];norm_num)
  have c3:∫z in aR r,f z^2≤I:=by
   have hc:∫z in aR r,f z^2=∫z in aR r,(U (C R u z))^2:=cZ (bK _ _) fun z p=>by simp[f,aG p]
   rw[hc];exact dM b0 (aY) h.eventuallyLE
  exact hp.trans (ez bf c3 iY (by norm_num))
 have n:∀r:bE 6,wd (M (aR r))=98:=fun r=>by
  rw[aR,cf (fun i=>(kJ r i).le)]
  fin_cases r<;>(simp[d9,cO,cN];norm_num)
 have e:∀r:bE 6,ah (fun z=>(u z-(wd (M (aR r)))⁻¹*∫w in aR r,u w)^2) (aR r):=fun r=>(((show aA u (aR r) from fun z p=>(k z (gM r p)).continuousAt.continuousWithinAt).sub cD).pow 2).integrableOn_compact (dK _ _);have o:∀r:bE 6,(c-(wd (M (aR r)))⁻¹*∫w in aR r,u w)^2≤5000*I:=by
  intro r
  by_cases hr:r=3
  ·subst hr
   set a1:=(wd (M (aR 1)))⁻¹*∫w in aR 1,u w;set a3:=(wd (M (aR 3)))⁻¹*∫w in aR 3,u w;have d1:=nl (bK _ _) (bK _ _) (e 0) (e 1) (bF ie (m9 (qt (by norm_num))));have c1:=nl (bK _ _) (bK _ _) (e 1) (e 3) (bF ie q4);have df:(c-a1)^2≤1240*I:=by
    have v:=ez (mV (by norm_num:(0:R)≤2) (m9 (r:=1) (qt (by norm_num)))) (cx (g 0) (g 1)) (fb iY iY) (by norm_num:(0:R)≤2);exact d1.trans (v.trans (show 2*(310*I+310*I)≤1240*I by linarith))
   have dp:(a1-a3)^2≤1240*I:=by
    have v:=ez (mV (by norm_num:(0:R)≤2) q4) (cx (g 1) (g 3)) (fb iY iY) (by norm_num:(0:R)≤2);exact c1.trans (v.trans (show 2*(310*I+310*I)≤1240*I by linarith))
   nlinarith[aa ((c-a1)-(a1-a3))]
  ·have d2:=nl (bK _ _) (bK _ _) (e 0) (e r) (bF ie (m9 hr))
   have dm:(c-(wd (M (aR r)))⁻¹*∫w in aR r,u w)^2≤1240*I:=by
    have v:=ez (mV (by norm_num:(0:R)≤2) (m9 hr)) (cx (g 0) (g r)) (fb iY iY) (by norm_num:(0:R)≤2);exact d2.trans (v.trans (show 2*(310*I+310*I)≤1240*I by linarith))
   linarith
 have m:∀r:bE 6,∫z in aR r,(u z-c)^2≤981000*I:=by
  intro r;set q:=(wd (M (aR r)))⁻¹*∫w in aR r,u w;have a2:M (aR r)≠⊤:=by
   rw[aR,cf (fun i=>(kJ r i).le)];exact fk
  have cn:∫z in aR r,(u z-c)^2 ≤∫z in aR r,(2*(u z-q)^2+2*(c-q)^2):=gY ((((show aA u (aR r) from fun z p=>(k z (gM r p)).continuousAt.continuousWithinAt).sub cD).pow 2).integrableOn_compact (dK _ _)) (((e r).const_mul 2).add (gT (hs:=a2))) (bK _ _) fun z _=>by nlinarith[aa ((u z-q)+(c-q))]
  have b1:∫z in aR r,(2*(u z-q)^2+2*(c-q)^2) =2*(∫z in aR r,(u z-q)^2)+98*(2*(c-q)^2):=by
   rw[show (∫z in aR r,(2*(u z-q)^2+2*(c-q)^2)) =(∫z in aR r,2*(u z-q)^2)+∫z in aR r,(2*(c-q)^2) from eD ((e r).const_mul 2) (gT (hs:=a2)),db,oy,e8,n r,bo]
  rw[b1] at cn;have dn:∫z in aR r,(u z-q)^2≤310*I:=g r;have d3:(c-q)^2≤5000*I:=o r;linarith
 have x:ah (fun z=>(u z-c)^2) (⋃ r∈(ci:cs (bE 6)),aR r):=nA ci fun r _=>((((show aA u (aR r) from fun z p=>(k z (gM r p)).continuousAt.continuousWithinAt).sub cD).pow 2).integrableOn_compact (dK _ _));have bi:ig⊆⋃ r∈(ci:cs (bE 6)),aR r:=by
  simpa using sv
 calc
  ∫z in ig,(u z-c)^2 ≤ ∫z in ⋃ r∈(ci:cs (bE 6)),aR r,(u z-c)^2:=dM x (aY) bi.eventuallyLE
  _≤∑r:bE 6,∫z in aR r,(u z-c)^2:=q3 ci (fun r _=>bK _ _) (fun r _=>((((show aA u (aR r) from fun z p=>(k z (gM r p)).continuousAt.continuousWithinAt).sub cD).pow 2).integrableOn_compact (dK _ _))) (fun _=>aa _)
  _≤∑_r:bE 6,(981000*I):=d4 fun r _=>m r
  _≤6000000*I:=by simp;linarith
lemma um(d:N){Φ:cr R (bE d)->cr R (bE d)}{f:a9 (cr R (bE d))}{b:ls}(k:gv b Φ f){a:a9 (cr R (bE d))}(h:a⊆f): M (Φ '' a)≤(b:V)^d*M a:=by
 have i:(dk (d:R):bD (cr R (bE d))) (Φ '' a) ≤(b:V)^(d:R)*dk (d:R) a:=(k.mono h).hausdorffMeasure_image_le (fo d);rw[oh] at i;set c:=L ((l4 (M:bD (cr R (bE d))) (dk (d:R)):ls):R);have g:∀e:a9 (cr R (bE d)),M e=c*dk (d:R) e:=fun e=>by
  have:=ao (fun j:bD (cr R (bE d))=>j e) (qS (M:bD (cr R (bE d))) (dk (d:R):bD (cr R (bE d))));simpa[c,ml] using this
 rw[g (Φ '' a),g a]
 calc
  c*dk (d:R) (Φ '' a) ≤ c*((b:V)^d*dk (d:R) a):=dh i c
  _=(b:V)^d*(c*dk (d:R) a):=by ring
lemma nG(d:N){Ψ Φ:cr R (bE d)->cr R (bE d)}{Sin Sout:a9 (cr R (bE d))}(e:aM Sin)(j:aA Ψ Sin)(h:hH Ψ Sin Sout)(f:∀y∈Sin,Φ (Ψ y)=y){a:ls}(n:gv a Φ Sout){g:cr R (bE d)->V}(l:aj g): ∫⁻y in Sin,g (Ψ y)≤(a:V)^d*∫⁻z in Sout,g z:=by
 have k:eF Ψ (vR Sin):=j.aemeasurable e;have c:fP Ψ (vR Sin) ≤((a:V)^d)•(vR Sout):=by
  refine mv.mpr fun b m=>?_;rw[gR k m,jj e,gS,bo,jk m,ri b Sout,ri (Ψ ⁻¹' b) Sin];have i:Sin∩Ψ ⁻¹' b⊆Φ '' (Sout∩b):=fun y ⟨hyS,hyE⟩=>⟨Ψ y,⟨h hyS,hyE⟩,f y hyS⟩;exact (bH i).trans (um d n hI)
 rw[<-oq l.aemeasurable k]
 calc
  ∫⁻z,g z∂fP Ψ (vR Sin) ≤ ∫⁻z,g z∂(((a:V)^d)•vR Sout):=my c bz
  _=(a:V)^d*∫⁻z in Sout,g z:=by rw[la,bo]
def aZ(y:E):E:=(2/(U y)^2)•y
lemma iX{y:E}(a:y≠0):(U (aZ y))^2=4/(U y)^2:=by
 have b:0<U y:=gd.mpr a;rw[aZ,aT,aJ (by positivity),aV];field_simp;norm_num
lemma pM{y:E}(a:(U y)^2=2):aZ y=y:=by
 simp[aZ,a]
lemma ta{y:E}(b:y≠0):aZ (aZ y)=y:=by
 have d:0<(U y)^2:=ae (gd.mpr b);have a:=iX b;rw[aZ,a,aZ,nh];have c:2/(4/(U y)^2)*(2/(U y)^2)=1:=by field_simp;norm_num
 rw[c,lL]
lemma t8(y:E): ek (fun z:E=>(U z)^2) ((2:R)•mY R y) y:=by
 have a:(fun z:E=>(U z)^2)=fun z=>∑i:S,z i^2:=by
  ext z;rw[bA,cR]
 rw[a];refine (vx fun i (_:i∈ci)=>((EuclideanSpace.proj (𝕜:=R) i).hasFDerivAt (x:=y)).pow 2).congr_fderiv ?_;ext v;simp[cR,r8];ring
lemma pr:dB R ∞ (fun z:E=>(U z)^2):=by
 have a:(fun z:E=>(U z)^2)=fun z=>∑i:S,z i^2:=by
  ext z;rw[bA,cR]
 rw[a];exact je fun i _=>(EuclideanSpace.proj (𝕜:=R) i).contDiff.pow 2
lemma jB{y:E}(a:y≠0):cw R ∞ aZ y:=(fq.div pr.contDiffAt (ae (gd.mpr a)).ne').smul mR
lemma t9{y:E}(j:1/4≤(U y)^2):U (C R aZ y)≤24:=by
 have f:y≠0:=fun i=>by simp[i] at j;linarith
 have a:0<(U y)^2:=by linarith
 have b:ek (fun z:E=>2/(U z)^2) ((-(4/((U y)^2)^2))•mY R y) y:=by
  have e:=((p5 a.ne').comp_hasFDerivAt y (t8 y)).const_mul 2
  refine (show ek (fun z:E=>2/(U z)^2) _ y by
   simpa only[vt,rC] using e).congr_fderiv ?_
  ext v;simp only[smul_apply,innerSL_apply_apply,bo];ring
 have c:=b.smul (gB y);change ek aZ _ y at c;rw[c.fderiv];refine mh _ (by norm_num) fun v=>?_;have d:((2/(U y)^2)•ContinuousLinearMap.id R E +((-(4/((U y)^2)^2))•mY R y).smulRight (id y)) v =(-(4/((U y)^2)^2)*cv R y v)•y+(2/(U y)^2)•v:=by
  simp[bo,hY]
 rw[d];have k:0<U y:=gd.mpr f;have e:U ((-(4/((U y)^2)^2)*cv R y v)•y)≤(4/(U y)^2)*U v:=by
  rw[aT,an,cS,k8,bx (by positivity)]
  calc
   4/((U y)^2)^2 * |cv R y v| * U y ≤ 4/((U y)^2)^2*(U y*U v)*U y:=by gcongr;exact oQ y v
   _=(4/(U y)^2)*U v:=by field_simp
 have g:U ((2/(U y)^2)•v)=(2/(U y)^2)*U v:=by
  rw[aT,aJ (by positivity)]
 have h:6/(U y)^2≤24:=by rw[eV a];linarith
 calc
  (U ((-(4/((U y)^2)^2)*cv R y v)•y+(2/(U y)^2)•v)) ≤ (4/(U y)^2)*U v+(2/(U y)^2)*U v:=(iP _ _).trans (cx e g.le)
  _=(6/(U y)^2)*U v:=by ring
  _≤24*U v:=c8 h (bn v)
lemma tb:gv 1 aZ {z:E|2≤(U z)^2}:=by
 refine vA fun b c a d=>?_;have g:0<(U b)^2:=by linarith[show 2≤(U b)^2 from c]
 have i:0<(U a)^2:=by linarith[show 2≤(U a)^2 from d]
 simp only[vS,bM,bJ,aZ];have f:(U ((2/(U b)^2)•b-(2/(U a)^2)•a))^2 =(4/((U b)^2*(U a)^2))*(U (b-a))^2:=by
  have j:U b≠0:=fun h=>by rw[h] at g;norm_num at g
  have k:U a≠0:=fun h=>by rw[h] at i;norm_num at i
  rw[si,si,aT,aT,aJ (by positivity),aJ (by positivity),ng,kq];field_simp;ring
 have e:4/((U b)^2*(U a)^2)≤1:=(g6 (en g i)).mpr (by nlinarith[show 2≤(U b)^2 from c,show 2≤(U a)^2 from d]);exact cq (by rw[f];exact (c8 e (aa _)).trans (bM _).le) (bn _)
def dT(y:E):R:=b' (9*((U y)^2-1/3))
lemma o5:dB R ∞ dT:=b'.contDiff.comp (dH.mul (pr.sub dH))
lemma qb(y:E):0≤dT y:=b'.nonneg _
lemma qa(y:E):dT y≤1:=b'.le_one _
lemma md{y:E}(h:(U y)^2≤1/3):dT y=0:=b'.zero_of_nonpos (by linarith)
lemma o6{y:E}(h:4/9≤(U y)^2):dT y=1:=b'.one_of_one_le (by linarith)
lemma sT: ∃Mζ:R,1≤Mζ/\(∀y:E,U (C R dT y)≤Mζ)/\(∀y:E,(U y)^2<1/3\/4/9<(U y)^2->C R dT y=0):=by
 have a:∀y:E,(U y)^2<1/3\/4/9<(U y)^2->C R dT y=0:=by
  intro y e;rcases e with h|h
  ·have b:dT =ᶠ[𝓝 y] fun _=>(0:R):=by
    filter_upwards[wc (a' (bs.pow 2) P) h] with z f using md f.le
   rw[b.fderiv_eq];exact rK 0
  ·have b:dT =ᶠ[𝓝 y] fun _=>(1:R):=by
    filter_upwards[wc (a' P (bs.pow 2)) h] with z f using o6 f.le
   rw[b.fderiv_eq];exact rK 1
 have g:aE (fun y:E=>U (C R dT y)):=((o5.of_le (by simp:(1:lu ENat)≤(↑(⊤:ENat):lu ENat))).continuous_fderiv cG).norm;obtain⟨d,c⟩:=wa (gD (0:E) 1) g.continuousOn;refine⟨max 1 d,cJ _ _,fun y=>?_,a⟩
 by_cases e:y∈k2 (0:E) 1
 . exact b3 (jv (c y e)) (cE _ _)
 ·have i:1<U y:=em (by simpa[gZ,g4] using e)
  rw[a y (cp (by nlinarith)),fG];exact b3 bN (cJ _ _)
def bU(u:E->R):R:=(98:R)⁻¹*∫w in aR 0,u w
def bk(u:E->R)(y:E):R:=if (U y)^2≤1/4 then bU u else if (U y)^2<2 then bU u+dT y*(u (aZ y)-bU u) else u y
def c9(a:R)(u:E->R)(y:E):R:=if (U y)^2≤1/3 then 0 else if (U y)^2≤4/9 then a * |u (aZ y)-bU u| + 24*U (C R u (aZ y)) else if (U y)^2<2 then 24*U (C R u (aZ y)) else 0
lemma sP: ∃(e a3:R),1≤e/\1≤a3/\ ∀u:E->R,aA u {z:E|2≤(U z)^2/\(U z)^2<49} → (∀z∈bb,dA u z) → aA (fun z=>U (C R u z)) bb → ah (fun z=>u z^2) bb → ah (fun z=>(U (C R u z))^2) bb → (∀y:E,2≤(U y)^2->bk u y=u y)/\aA (bk u) {y:E|(U y)^2<49}/\aj (c9 e u)/\(∀y:E,0≤c9 e u y)/\(∀y:E,(U y)^2<2 → (U y)^2≠1/3->(U y)^2≠4/9 → dA (bk u) y/\U (C R (bk u) y)≤c9 e u y)/\ah (fun y=>bk u y^2) {y:E|(U y)^2<2}/\(∫y in {y:E|(U y)^2<2},bk u y^2 ≤a3*∫z in bb,u z^2)/\ah (fun y=>c9 e u y^2) {y:E|(U y)^2<2}/\(∫y in {y:E|(U y)^2<2},c9 e u y^2 ≤a3*∫z in bb,(U (C R u z))^2):=by
 obtain⟨e,f1,i1,h8⟩:=sT;obtain⟨q,df,j1⟩:=sL;refine⟨e,2*e^2*(216*q)+250000,f1,by nlinarith[f1,df],fun u bf hB hF hC hh=>?_⟩;have k:∀y:E,2≤(U y)^2->bk u y=u y:=fun y f=>by
  have dm:¬(U y)^2≤1/4:=cK.mpr (by linarith);have h2:¬(U y)^2<2:=cF.mpr f;simp only[bk,dm,h2,↓reduceIte]
 have hL:∀y:E,1/5<(U y)^2->(U y)^2<2->aZ y∈bb:=fun y h1 h2=>by
  have hu:y≠0:=fun r=>by simp[r] at h1;linarith
  have hp:0<(U y)^2:=by linarith
  refine⟨?_,?_⟩<;>rw[iX hu]
  . rw[n6 hp];linarith
  . rw[kc hp];linarith
 have g0:aA (bk u) {y:E|(U y)^2<49}:=by
  intro y (f:(U y)^2<49);have c1:∀z:E,1/5<(U z)^2->(U z)^2≤2 → hW (fun w=>bU u+dT w*(u (aZ w)-bU u)) {w:E|1/5<(U w)^2/\(U w)^2≤2} z:=fun z ih n2=>by
   have hM:z≠0:=fun r=>by simp[r] at ih;linarith
   have h9:hW aZ {w:E|1/5<(U w)^2/\(U w)^2≤2} z:=(jB hM).continuousAt.continuousWithinAt;have h4:hH aZ {w:E|1/5<(U w)^2/\(U w)^2≤2} {w:E|2≤(U w)^2/\(U w)^2<49}:=fun w p=>by
    have hf:w≠0:=fun r=>by simp[r] at p;linarith
    have j0:0<(U w)^2:=by linarith[p.1]
    exact⟨by rw[iX hf,ce j0];linarith[p.2],by rw[iX hf,kc j0];linarith[p.1]⟩
   exact ru.add (o5.continuous.continuousWithinAt.mul ((bf.continuousWithinAt (h4 ⟨ih,n2⟩)).comp h9 h4 |>.sub ru))
  by_cases h1:(U y)^2<1/3
  ·have a2:bk u =ᶠ[𝓝 y] fun _=>bU u:=by
    filter_upwards[wc (a' (bs.pow 2) P) h1] with w p
    simp only[bk]
    split_ifs with ha hb
    . rfl
    . rw[md (le_of_lt p),k3,dU]
    . linarith[show (U w)^2<1/3 from p]
   exact (oT.congr a2.symm).continuousWithinAt
  ·by_cases h2:(U y)^2<2
   ·have c0:1/4<(U y)^2:=by linarith
    have hE:=((a' P (bs.pow 2)).inter (a' (bs.pow 2) P)).mem_nhds ⟨c0,h2⟩;have j':{w:E|1/5<(U w)^2/\(U w)^2≤2}∈𝓝 y:=Filter.mem_of_superset (((a' P (bs.pow 2)).inter (a' (bs.pow 2) P)).mem_nhds ⟨show (1:R)/5<(U y)^2 by linarith,h2⟩) fun w p=>⟨p.1,p.2.le⟩;have hc:=(c1 y (by linarith) h2.le).continuousAt j';have a2:(fun w=>bU u+dT w*(u (aZ w)-bU u)) =ᶠ[𝓝 y] bk u:=by
     filter_upwards[hE] with w p
     have dm:¬(U w)^2≤1/4:=cK.mpr p.1;have hs:(U w)^2<2:=p.2;simp only[bk,dm,hs,↓reduceIte]
    exact (hc.congr a2).continuousWithinAt
   ·by_cases a1:(U y)^2=2
    ·have pq:hW (bk u) {w:E|(U w)^2≤2} y:=by
      have mi:hW (fun w=>bU u+dT w*(u (aZ w)-bU u)) {w:E|(U w)^2≤2} y:=by
       have r:=c1 y (by linarith) a1.le;rw[hW] at r ⊢;exact r.mono_left (se.mpr (s9.mpr ⟨{w:E|1/5<(U w)^2},a' P (bs.pow 2),show (1:R)/5<(U y)^2 by linarith,fun w p=>⟨p.1,p.2⟩⟩))
      refine mi.congr_of_eventuallyEq ?_ (by
       rw[k y a1.ge,o6 (by linarith),pM a1];ring)
      filter_upwards[sf ((a' P (bs.pow 2)).mem_nhds (by linarith:(1/4:R)<(U y)^2)),self_mem_nhdsWithin] with w nu (hs:(U w)^2≤2)
      by_cases gP:(U w)^2<2
      ·have dm:¬(U w)^2≤1/4:=cK.mpr nu
       simp only[bk,dm,gP,↓reduceIte]
      ·have hj:(U w)^2=2:=fd hs (ga gP)
       rw[k w hj.ge,o6 (by linarith),pM hj];ring
     have m2:hW (bk u) {w:E|2≤(U w)^2} y:=by
      have r:hW u {w:E|2≤(U w)^2} y:=by
       have h:=bf y ⟨a1.ge,f⟩;rw[hW] at h ⊢;refine h.mono_left (se.mpr (s9.mpr ⟨{w:E|(U w)^2<49},a' (bs.pow 2) P,f,fun w p=>⟨p.2,p.1⟩⟩))
      exact r.congr (fun w p=>k w p) (k y a1.ge)
     have h6:dl (bk u) y:=by
      have n3:=pq.union m2;have kd:{w:E|(U w)^2≤2}∪{w:E|2≤(U w)^2}=c4:=by
       ext w;simp[lC]
      rwa[kd,continuousWithinAt_univ] at n3
     exact h6.continuousWithinAt
    ·have hg:2<(U y)^2:=dr (ga h2) (Ne.symm a1)
     have hE:=((a' P (bs.pow 2)).inter (a' (bs.pow 2) P)).mem_nhds ⟨hg,f⟩;have hc:dl u y:=(hB y ⟨hg,f⟩).continuousAt;have a2:u =ᶠ[𝓝 y] bk u:=by
      filter_upwards[hE] with w p using (k w p.1.le).symm
     exact (hc.congr a2).continuousWithinAt
 have b2:∀{l j:a9 E}(cV:aM l)(gw:aM j) (o:l⊆{y:E|1/3≤(U y)^2/\(U y)^2<2}) (cn:hH aZ l j) {g:E->R} (hl:aA g j) (h3:∀z∈j,0≤g z) (l0:ah g j),ah (fun y=>g (aZ y)) l/\∫y in l,g (aZ y)≤216*∫z in j,g z:=by
  intro l j cV gw o cn g hl h3 l0;have hK:aZ '' l⊆{z:E|2<(U z)^2/\(U z)^2≤12}:=by
   rintro _ ⟨y,f,rfl⟩;have r:0<(U y)^2:=by linarith[(o f).1]
   have hu:y≠0:=fun h=>by rw[h,fG] at r;norm_num at r
   change 2<(U (aZ y))^2/\(U (aZ y))^2≤12;rw[iX hu];exact⟨(n6 r).mpr (by linarith[(o f).2]),(eV r).mpr (by linarith[(o f).1])⟩
  have hP:∫⁻y in l,L (g (aZ y))≤L (216*∫z in j,g z):=by
   have p0:=wb (eN gw hl);have h1:=nG (d:=3) (Ψ:=aZ) (Φ:=aZ) (Sin:=l) (Sout:=j∩{z:E|2<(U z)^2/\(U z)^2≤12}) cV (fun y f=>(jB (fun h=>by have:=(o f).1;rw[h,fG] at this;norm_num at this)).continuousAt.continuousWithinAt) (fun y f=>⟨cn f,hK (ew _ f)⟩) (fun y f=>ta (fun h=>by have:=(o f).1;rw[h,fG] at this;norm_num at this)) (tb.mono fun _ (hz:_∈j∩{z:E|2<(U z)^2/\(U z)^2≤12})=>hz.2.1.le) p0;rw[dc cV fun y f=>by rw[aG (cn f)]] at h1;refine h1.trans ?_;have h2:(∫⁻z in j∩{z:E|2<(U z)^2/\(U z)^2≤12},L (j.indicator g z)) ≤L (∫z in j,g z):=by
    rw[cP l0 ((dE gw).mpr (be _ h3))];exact (dc (gw.inter ((a' P (bs.pow 2)).measurableSet.inter (cb (bs.pow 2) P).measurableSet)) fun z hz=>by rw[aG hz.1]).trans_le (jl hI)
   rw[uQ,ph,bM,aQ (by norm_num)];exact h2.trans (le_mul_of_one_le_left' (by rw[<-ob];exact bB (by norm_num)))
  have hi:ah (fun y=>g (aZ y)) l:=⟨(hl.comp (fun y f=>(jB (fun h=>by have:=(o f).1;rw[h,fG] at this;norm_num at this)).continuousAt.continuousWithinAt) cn).aestronglyMeasurable cV,(iy ((dE cV).mpr (be _ fun y f=>h3 _ (cn f)))).mpr (aW hP dY)⟩;exact⟨hi,(gj (aI (by norm_num) (setIntegral_nonneg gw h3))).mp ((cP hi ((dE cV).mpr (be _ fun y f=>h3 _ (cn f)))).trans_le hP)⟩
 have gf:aM bb:=((a' P (bs.pow 2)).inter (a' (bs.pow 2) P)).measurableSet;have hS:aM ig:=((cb P (bs.pow 2)).inter (cb (bs.pow 2) P)).measurableSet;set S_mid:a9 E:={y:E|1/3<(U y)^2/\(U y)^2≤4/9};set S_out:a9 E:={y:E|1/3<(U y)^2/\(U y)^2<2};set x:a9 E:={y:E|(U y)^2<2};have ab:aM S_mid:=((a' P (bs.pow 2)).measurableSet.inter (cb (bs.pow 2) P).measurableSet);have n:aM S_out:=((a' P (bs.pow 2)).inter (a' (bs.pow 2) P)).measurableSet;have b0:aM x:=(a' (bs.pow 2) P).measurableSet;have m:hH aZ S_out bb:=fun y f=>by
  have r:0<(U y)^2:=by linarith[f.1]
  rw[bb];refine⟨?_,?_⟩<;>rw[iX (fun h=>by rw[h,fG] at r;norm_num at r)]
  . exact (n6 r).mpr (by linarith[f.2])
  . exact (kc r).mpr (by linarith[f.1])
 have gK:hH aZ S_mid ig:=fun y f=>by
  have r:0<(U y)^2:=by linarith[f.1]
  refine⟨?_,?_⟩<;>rw[iX (fun h=>by rw[h,fG] at r;norm_num at r)]
  . exact (ce r).mpr (by linarith[f.2])
  . exact (eV r).mpr (by linarith[f.1])
 have hZ:aj (c9 e u):=by
  have h1:aj (S_mid.indicator fun y=>e * |u (aZ y)-bU u|):=eN ab (cD.mul (((bf.mono fun z hz=>⟨hz.1.le,hz.2⟩).comp (fun y f=>(jB (fun h=>by have:=f.1;rw[h,fG] at this;norm_num at this)).continuousAt.continuousWithinAt) (fun y f=>m ⟨f.1,by
  linarith[f.2]⟩)).sub cD).abs);have h2:aj (S_out.indicator fun y=>24*U (C R u (aZ y))):=eN n (cD.mul (hF.comp (fun y f=>(jB (fun h=>by have:=f.1;rw[h,fG] at this;norm_num at this)).continuousAt.continuousWithinAt) m));refine (show _=c9 e u from funext fun y=>?_)▸(h1.add h2);dsimp only[jn,c9]
  by_cases a:(U y)^2≤1/3
  . rw[cu a,bq (fun h:y∈S_mid=>cF.mpr a h.1),bq (fun h:y∈S_out=>cF.mpr a h.1),gg]
  ·rw[e0 a]
   by_cases b:(U y)^2≤4/9
   . rw[cu b,aG (show y∈S_mid from⟨cK.mp a,b⟩),aG (show y∈S_out from⟨cK.mp a,by
   linarith⟩)]
   ·rw[e0 b,bq (fun h:y∈S_mid=>b h.2),gg]
    by_cases c:(U y)^2<2
    . rw[cu c,aG (show y∈S_out from⟨cK.mp a,c⟩)]
    . rw[e0 c,bq (fun h:y∈S_out=>c h.2)]
 have hR:∀y,0≤c9 e u y:=fun y=>by
  unfold c9;split_ifs<;>positivity
 have hA:∀y:E,(U y)^2<2->(U y)^2≠1/3->(U y)^2≠4/9 → dA (bk u) y/\U (C R (bk u) y)≤c9 e u y:=by
  intro y hn dn rf
  by_cases gP:(U y)^2<1/3
  ·have a2:bk u =ᶠ[𝓝 y] fun _=>bU u:=by
    filter_upwards[wc (a' (bs.pow 2) P) gP] with w p
    unfold bk;split_ifs
    . rfl
    . rw[md (le_of_lt p),k3,dU]
    . linarith[show (U w)^2<1/3 from p]
   have hd:=(ke (𝕜:=R) (bU u) y).congr_of_eventuallyEq a2;exact⟨hd.differentiableAt,by rw[hd.fderiv,fG];exact hR y⟩
  ·have c0:1/3<(U y)^2:=dr (cF.mp gP) (Ne.symm dn)
   have q':y≠0:=fun h=>by rw[h,fG] at c0;norm_num at c0
   have a2:bk u =ᶠ[𝓝 y] fun w=>bU u+dT w*(u (aZ w)-bU u):=by
    filter_upwards[((a' P (bs.pow 2)).inter (a' (bs.pow 2) P)).mem_nhds ⟨c0,hn⟩] with w p
    have h1:(1/3:R)<(U w)^2:=p.1;have h2:(U w)^2<2:=p.2;unfold bk;rw[e0 (by linarith),cu h2]
   have j2:=((o5.of_le (by simp:(1:lu ENat)≤(↑(⊤:ENat):lu ENat))).differentiable cG y).hasFDerivAt;have i3:ek (fun w=>u (aZ w)-bU u) ((C R u (aZ y)).comp (C R aZ y)-0) y:=(((hB _ (m ⟨c0,hn⟩)).hasFDerivAt.comp y ((jB q').differentiableAt (by simp)).hasFDerivAt):ek (fun w=>u (aZ w)) _ y).sub (ke (𝕜:=R) (bU u) y);have hk:=((ke (𝕜:=R) (bU u) y).add (j2.mul i3)).congr_of_eventuallyEq a2;refine⟨hk.differentiableAt,?_⟩;have d2:U ((C R u (aZ y)).comp (C R aZ y))≤24*U (C R u (aZ y)):=((qj _ _).trans (au (t9 (by linarith)) (bn _))).trans_eq (eK _ _);have hN : |dT y|≤1:=by rw[dP (qb y)];exact (qa y)
   rw[hk.fderiv,gg,e',hY]
   have e2:U ((u (aZ y)-bU u)•C R dT y+dT y•(C R u (aZ y)).comp (C R aZ y)) ≤
    |u (aZ y)-bU u| * U (C R dT y)+24*U (C R u (aZ y)):=
    (iP _ _).trans (cx (by rw[aT,an]) (by rw[aT,an];exact (lG (bn _) hN).trans d2))
   unfold c9;rw[e0 (cK.mpr c0)]
   by_cases bi:(U y)^2≤4/9
   . rw[cu bi];exact e2.trans (by nlinarith[i1 y,bX (u (aZ y)-bU u)])
   . rw[e0 bi,cu hn];have m3:=h8 y (cp (cK.mp bi));rw[m3,smul_zero,gg] at e2 ⊢;rwa[fG,dR,gg] at e2
 have f':wd (M x)≤64:=by
  have o:x⊆aB (-2) 2:=fun y f i=>bS.mp <| (by simpa[an] using de y i : |y i|≤U y).trans (cq (show (U y)^2≤2^2 by linarith[show (U y)^2<2 from f]) (by norm_num));have hU:M (aB (-2) 2)=L 64:=by
   rw[cf (fun _=>by norm_num)];simp;norm_num
  exact (iv (hU▸fk) (bH o)).trans_eq (by rw[hU,f7 (by norm_num)])
 have i2:M x<⊤:=by
  have o:x⊆aB (-2) 2:=fun y f i=>bS.mp ((by simpa[an] using de y i : |y i|≤U y).trans (cq (show (U y)^2≤2^2 by linarith[show (U y)^2<2 from f]) (by norm_num)));exact aW (bH o) (by rw[cf (fun _=>by norm_num)];exact dY)
 have d3:bU u^2≤(98:R)⁻¹*∫z in bb,u z^2:=by
  have r2:da (vR (aR 0)):=⟨by
   rw[co,aR,cf (fun i=>(kJ 0 i).le)]
   exact dY⟩
  have n1:eR u (L 2) (vR (aR 0)):=by
   rw[show L (2:R)=2 by norm_num];exact (eU ((bf.mono fun z hz=>⟨(gM 0 hz).1.le,(gM 0 hz).2⟩).aestronglyMeasurable (bK _ _))).mpr (hC.mono_set (gM 0))
  have mf:eR (fun _:E=>(1:R)) (L 2) (vR (aR 0)):=k0 1;have hV:=MeasureTheory.integral_mul_norm_le_Lp_mul_Lq iE n1 mf;have m1:∫_w in aR 0,(U (1:R))^(2:R)=98:=by simp[e8,q7]
  rw[m1] at hV;have hx : |∫w in aR 0,u w|≤∫w in aR 0,U (u w):=by
   simpa[an] using lc u
  have hT : |∫w in aR 0,u w| ≤(∫w in aR 0,(U (u w))^(2:R))^(1/(2:R))*(98:R)^(1/(2:R)):=hx.trans (by simpa using hV);have hQ:=(ak _).symm.le.trans (aK (bX _) hT 2);rw[aV,<-dg ((∫w in aR 0,(U (u w))^(2:R))^_) 2,<-dg ((98:R)^_) 2,<-d5 (cY fun _=>by positivity),<-d5 (by norm_num)] at hQ;norm_num[ak] at hQ;have lo:∫w in aR 0,u w^2≤∫z in bb,u z^2:=dM hC (aY) (gM 0).eventuallyLE;rw[bU,aV];nlinarith
 obtain⟨dp,p'⟩:=b2 n gf (fun _ h=>⟨h.1.le,h.2⟩) m (g:=fun z=>u z^2) ((bf.mono fun z hz=>⟨hz.1.le,hz.2⟩).pow 2) (fun _ _=>aa _) hC;have v:∀y∈x,bk u y^2≤2*bU u^2+2*S_out.indicator (fun w=>u (aZ w)^2) y:=fun y f=>by
  by_cases dn:(U y)^2≤1/3
  ·have he:bk u y=bU u:=by
    unfold bk;split_ifs;rfl;rw[md dn,k3,dU];linarith[show (U y)^2<2 from f]
   rw[he,bq (fun h:y∈S_out=>cF.mpr dn h.1),dR,dU];nlinarith[aa (bU u)]
  ·have j3:y∈S_out:=⟨cK.mp dn,f⟩
   rw[aG j3];unfold bk;rw[e0 (cK.mpr (show (1/4:R)<(U y)^2 by linarith[j3.1])),cu (show (U y)^2<2 from f)];set t:=dT y;have ht:0≤t/\t≤1:=⟨qb y,qa y⟩;have hv:bU u+t*(u (aZ y)-bU u)=(1-t)*bU u+t*u (aZ y):=by ring
   rw[hv];have h1:((1-t)*bU u)^2≤bU u^2:=by
    rw[aV];exact lG (aa _) (by nlinarith[ht.1,ht.2])
   have h2:(t*u (aZ y))^2≤u (aZ y)^2:=by
    rw[aV];exact lG (aa _) (by nlinarith[ht.1,ht.2])
   nlinarith[aa ((1-t)*bU u-t*u (aZ y))]
 have:da (vR x):=⟨by rwa[co]⟩;have c3:ah (fun y=>2*bU u^2+2*S_out.indicator (fun w=>u (aZ w)^2) y) x:=(eS _).add (((gU n).mpr dp).integrableOn |>.const_mul 2);have b1:ah (fun y=>bk u y^2) x:=c3.mono' (((g0.mono fun y (f:(U y)^2<2)=>show (U y)^2<49 by linarith).pow 2).aestronglyMeasurable b0) ((dE b0).mpr (be _ fun y f=>by rw[aJ (aa _)];exact v y f));have d1:∫y in x,bk u y^2≤(2*e^2*q+2000)*∫z in bb,u z^2:=by
  have h1:=gY b1 c3 b0 v;have p1:=((gU n).mpr dp).integrableOn (s:=x);rw[eD (eS _) (p1.const_mul 2),gV,e8,co,bo,db,setIntegral_indicator n,inter_eq_right.mpr (show S_out⊆x from fun _ h=>h.2)] at h1;have nv:0≤∫z in bb,u z^2:=iY;have p2:0≤e^2*q:=by positivity
  nlinarith[aI p2 nv,ez f' d3 (aa _) (by norm_num)]
 have d0:ah (fun z=>(u z-bU u)^2) ig:=(iK (((bf.mono fun z hz=>⟨by linarith[hz.1],by linarith[hz.2]⟩).sub cD).pow 2)) (oA ((cb P (bs.pow 2)).inter (cb (bs.pow 2) P)) (p6.mpr ⟨4,fun z hz=>cq (by linarith[hz.2]) (by norm_num)⟩));obtain⟨hm,hr⟩:=b2 ab hS (fun _ h=>⟨h.1.le,by linarith[h.2]⟩) gK (g:=fun z=>(u z-bU u)^2) (((bf.mono fun z hz=>⟨by linarith[hz.1],by linarith[hz.2]⟩).sub cD).pow 2) (fun _ _=>aa _) d0;obtain⟨hq,ho⟩:=b2 n gf (fun _ h=>⟨h.1.le,h.2⟩) m (g:=fun z=>(U (C R u z))^2) (hF.pow 2) (fun _ _=>aa _) hh;have ar:∀y∈x,c9 e u y^2 ≤2*e^2*S_mid.indicator (fun w=>(u (aZ w)-bU u)^2) y +1152*S_out.indicator (fun w=>(U (C R u (aZ w)))^2) y:=fun y f=>by
  unfold c9
  by_cases a:(U y)^2≤1/3
  . rw[cu a,bq (fun h:y∈S_mid=>cF.mpr a h.1),bq (fun h:y∈S_out=>cF.mpr a h.1)];norm_num
  ·rw[e0 a]
   by_cases b:(U y)^2≤4/9
   ·rw[cu b,aG (show y∈S_mid from⟨cK.mp a,b⟩),aG (show y∈S_out from⟨cK.mp a,f⟩)]
    nlinarith[aa (e * |u (aZ y)-bU u| - 24*U (C R u (aZ y))),ak (u (aZ y)-bU u)]
   ·rw[e0 b,cu (show (U y)^2<2 from f),bq (fun h:y∈S_mid=>b h.2),aG (show y∈S_out from⟨cK.mp a,f⟩)]
    nlinarith[aa (U (C R u (aZ y)))]
 have f2:=(((gU ab).mpr hm).integrableOn (s:=x));have e1:=(((gU n).mpr hq).integrableOn (s:=x));have f3:ah (fun y=>c9 e u y^2) x:=((f2.const_mul (2*e^2)).add (e1.const_mul 1152)).mono' ((hZ.pow_const 2).aestronglyMeasurable) ((dE b0).mpr (be _ fun y f=>by rw[aJ (aa _)];exact ar y f));have h7:∫y in x,c9 e u y^2 ≤(2*e^2*(216*q)+250000)*∫z in bb,(U (C R u z))^2:=by
  have h1:∫y in x,c9 e u y^2≤∫y in x,(2*e^2*S_mid.indicator (fun w=>(u (aZ w)-bU u)^2) y+1152*S_out.indicator (fun w=>(U (C R u (aZ w)))^2) y):=gY f3 ((f2.const_mul (2*e^2)).add (e1.const_mul 1152)) b0 ar;rw[eD (f2.const_mul _) (e1.const_mul _),db,db,setIntegral_indicator ab,setIntegral_indicator n,inter_eq_right.mpr (show S_mid⊆x from fun _ h=>show (U _)^2<2 by linarith[h.2]),inter_eq_right.mpr (show S_out⊆x from fun _ h=>h.2)] at h1;have p3:∫z in ig,(u z-bU u)^2≤q*∫z in bb,(U (C R u z))^2:=j1 u hB hF hh;have h':0≤e^2:=aa e;have s0:e^2*∫y in S_mid,(u (aZ y)-bU u)^2 ≤e^2*(216*(q*∫z in bb,(U (C R u z))^2)):=au (hr.trans (au p3 (by norm_num))) h';have mt:0≤∫z in bb,(U (C R u z))^2:=iY;nlinarith[h',mt,ho]
 exact⟨k,g0,hZ,hR,hA,b1,d1.trans (c8 (by nlinarith[aa e,df]) iY),f3,h7⟩
def a0(a:R × R):E:=B a.1 a.2 1
def aF(c:E)(a b:R):a9 E:={x:E|x 2-c 2∈Y a b/\x 0-c 0∈Y ((1/2)*(x 2-c 2)) ((3/4)*(x 2-c 2))/\x 1-c 1∈Y ((1/2)*(x 2-c 2)) ((3/4)*(x 2-c 2))}
lemma pN(c:E)(a b:R):lq (aF c a b):=by
 have d:∀i:S,aE (fun x:E=>x i-c i):=fun i=>(ba 2 _ i).sub P;exact ((cb P (d 2)).inter (cb (d 2) P)).inter (((cb (P.mul (d 2)) (d 0)).inter (cb (d 0) (P.mul (d 2)))).inter ((cb (P.mul (d 2)) (d 1)).inter (cb (d 1) (P.mul (d 2)))))
lemma kB(c:E)(a b:R):aM (aF c a b):=(pN c a b).measurableSet
lemma nn(c:E){a b r d e:R}(l:0<a)(k:r∈Y a b)(i:d∈iQ)(j:e∈iQ): c+r•a0 (d,e)∈aF c a b:=by
 have m:0 < r:=bF l k.1;have g:(c+r•a0 (d,e)) 0-c 0=r*d:=by simp[a0,B]
 have h:(c+r•a0 (d,e)) 1-c 1=r*e:=by simp[a0,B]
 have f:(c+r•a0 (d,e)) 2-c 2=r:=by simp[a0,B]
 exact⟨by rwa[f],by rw[g,f];exact⟨by nlinarith[i.1],by nlinarith[i.2]⟩,by rw[h,f];exact⟨by nlinarith[j.1],by nlinarith[j.2]⟩⟩
lemma pn{c x:E}{a b:R}(j:0<a)(k:x∈aF c a b): (3/2)*a^2≤(U (x-c))^2/\(U (x-c))^2≤(17/8)*b^2:=by
 rcases k with⟨e,g,f⟩;set r:=x 2-c 2;have h:0 < r:=bF j e.1;have i:0<b:=bF h e.2;have d:(U (x-c))^2=(x 0-c 0)^2+(x 1-c 1)^2+r^2:=by
  rw[bA];simp[r]
 rw[d];exact⟨by nlinarith[g.1,f.1,e.1],by nlinarith[g.1,g.2,f.1,f.2,e.2]⟩
lemma m7(c:E){a b:R}(ha:0<a){g:E->V}(n:aj g): ∫⁻x in aF c a b,g x =∫⁻r in Y a b,∫⁻m in iQ,∫⁻h in iQ,L (r^2)*g (c+r•a0 (m,h)):=by
 have b1:∀(f r:R)(k:0 < r)(z:R->V)(a2:aj z), ∫⁻x in Y (f+(1/2)*r) (f+(3/4)*r),z x =L r*∫⁻ τ in iQ,z (f+r*τ):=by
  intro f r k z a2;rw[<-dF ap,<-dF ap];have c0:(∫⁻y:R,(Y (f+(1/2)*r) (f+(3/4)*r)).indicator z (f+y)) =∫⁻x:R,(Y (f+(1/2)*r) (f+(3/4)*r)).indicator z x:=(ow M f).lintegral_comp (a2.indicator ap);let ψ:R->V:=(iQ).indicator fun t=>z (f+r*t);have ar:aj ψ:=(a2.comp (bj.add (dC.const_mul r))).indicator ap;have ab:fP (fun y:R=>r⁻¹*y) (M:bD R) =L r•(M:bD R):=by
   ext s hs;rw[l5 (s7 r⁻¹) hs,gS,bo];have b0:(fun y:R=>r⁻¹*y) ⁻¹' s=r•s:=by
    ext y;constructor
    . intro hy;exact⟨r⁻¹*y,hy,eW k.ne' y⟩
    . rintro⟨t,ht,rfl⟩;show r⁻¹*(r*t)∈s;rwa[kf k.ne']
   rw[b0,vJ,vO,pow_one,bx k]
  have bi:(∫⁻y:R,ψ (r⁻¹*y))=L r*∫⁻t:R,ψ t:=by
   rw[<-ov ar (s7 r⁻¹),ab,la,bo]
  rw[<-c0,<-bi];refine cg fun y=>?_;dsimp only[ψ]
  by_cases o:r⁻¹*y∈iQ
  ·have h1:=(rX k).mp o.1
   have h2:=(kg k).mp o.2;have hx:f+y∈Y (f+(1/2)*r) (f+(3/4)*r):=⟨by linarith,by linarith⟩;rw[aG hx,aG o,eW k.ne']
  ·have hx:f+y∉Y (f+(1/2)*r) (f+(3/4)*r):=fun hx=>o ⟨(rX k).mpr (by linarith[hx.1]),(kg k).mpr (by linarith[hx.2])⟩
   rw[bq hx,bq o]
 have u:=kB c a b;have j:=cT.measurable;rw[<-dF u,gI (n.indicator u)];have c1:(∫⁻d:R,∫⁻e:R,∫⁻i:R,(aF c a b).indicator g (B d e i)) =∫⁻i:R,∫⁻d:R,∫⁻e:R,(aF c a b).indicator g (B d e i):=by
  have hF:=n.indicator u
  trans (∫⁻d:R,∫⁻i:R,∫⁻e:R,(aF c a b).indicator g (B d e i))
  . exact cg fun d=>eT (hF.comp (j.comp ((bj.prodMk aX).prodMk bm))).aemeasurable
  . exact eT ((hF.comp (j.comp (((aX.comp aX).prodMk bm).prodMk (bm.comp aX)))).lintegral_prod_right').aemeasurable
 rw[c1];have v:aj (fun i:R=>∫⁻d:R,∫⁻e:R,(aF c a b).indicator g (B d e i)):=(((n.indicator u).comp (j.comp (((bm.comp aX).prodMk bm).prodMk (aX.comp aX)))).lintegral_prod_right').lintegral_prod_right';have b2:(∫⁻r:R,∫⁻d:R,∫⁻e:R,(aF c a b).indicator g (B d e (c 2+r))) =∫⁻i:R,∫⁻d:R,∫⁻e:R,(aF c a b).indicator g (B d e i):=(ow M (c 2)).lintegral_comp v;rw[<-b2,<-dF ap];refine cg fun r=>?_
 by_cases k:r∈Y a b
 ·have a3:0 < r:=bF ha k.1
  rw[aG k];have bf:∀d:R,(∫⁻e:R,(aF c a b).indicator g (B d e (c 2+r))) =(Y (c 0+(1/2)*r) (c 0+(3/4)*r)).indicator (fun p=>L r*∫⁻h in iQ,g (B p (c 1+r*h) (c 2+r))) d:=by
   intro d
   by_cases h0:d∈Y (c 0+(1/2)*r) (c 0+(3/4)*r)
   ·rw[aG h0,<-b1 (c 1) r a3 (fun t=>g (B d t (c 2+r))) (n.comp (j.comp ((bj.prodMk dC).prodMk bj))),<-dF ap]
    refine cg fun e=>?_
    by_cases h1:e∈Y (c 1+(1/2)*r) (c 1+(3/4)*r)
    ·have q:B d e (c 2+r)∈aF c a b:=⟨by simp[B,k.1,k.2],by simp[B];exact⟨by linarith[h0.1],by linarith[h0.2]⟩,by simp[B];exact⟨by linarith[h1.1],by linarith[h1.2]⟩⟩
     rw[aG q,aG h1]
    ·have q:B d e (c 2+r)∉aF c a b:=fun q=>h1 ⟨by have:=q.2.2.1;simp[B] at this;linarith,by have:=q.2.2.2;simp[B] at this;linarith⟩
     rw[bq q,bq h1]
   ·rw[bq h0]
    have a1:∀e,B d e (c 2+r)∉aF c a b:=fun _ q=>h0 ⟨by have:=q.2.1.1;simp[B] at this;linarith,by have:=q.2.1.2;simp[B] at this;linarith⟩;simp[a1]
  simp_rw[bf,dF ap];have w:aj (fun p:R=>L r*∫⁻h in iQ,g (B p (c 1+r*h) (c 2+r))):=((n.comp (j.comp ((aX.prodMk (bj.add (bm.const_mul r))).prodMk bj))).lintegral_prod_right').const_mul _;rw[b1 (c 0) r a3 _ w,<-eh _ (show aj (fun τ=>L r*∫⁻h in iQ,g (B (c 0+r*τ) (c 1+r*h) (c 2+r))) from w.comp (bj.add (dC.const_mul r)))];refine cg fun m=>?_;rw[<-e3,<-aQ a3.le,<-sq,<-eh _ (show aj (fun h=>g (B (c 0+r*m) (c 1+r*h) (c 2+r))) from n.comp (j.comp ((bj.prodMk (bj.add (dC.const_mul r))).prodMk bj)))];refine cg fun h=>?_;congr 2;ext l;fin_cases l<;>simp[a0,B]
 ·rw[bq k]
  have a1:∀d e,B d e (c 2+r)∉aF c a b:=fun _ _ q=>k (by have:=q.1;simpa[B] using this);simp[a1]
lemma q6(c:E){a b:R}(l:0<a)(j:a≤b): M (aF c a b)=L ((b^3-a^3)/48):=by
 have h:=m7 c l (b:=b) (g:=fun _=>(1:V)) bj;rw[fR,bM,co] at h;simp_rw[cz] at h;rw[h];have d:M (iQ)=L (1/4):=by
  rw[f9];norm_num
 have e:∀r:R,(∫⁻_τ₁ in iQ,∫⁻_τ₂ in iQ,L (r^2))=L (r^2/16):=fun r=>by
  rw[fR,co,fR,co,d,e3,<-aQ (by norm_num:(0:R)≤1/4),<-aQ (aa r)];congr 1;ring
 simp_rw[e];have i:ah (fun r:R=>r^2/16) (Y a b):=((bI.pow 2).div_const 16).continuousOn.integrableOn_compact dI;rw[<-cP i (be _ fun _=>by positivity)];congr 1;rw[ot,<-intervalIntegral.integral_of_le j];have k:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r:R=>r^3/48) (f':=fun r:R=>r^2/16) (a:=a) (b:=b) (fun r _=>((rO 3 r).div_const (48:R)).congr_deriv (by ring)) (m' j |>.mpr i);rw[k];ring
lemma sA(c:E){a b:R}(w:0<a){u:E->R}(bf:∀x∈aF c a b,dA u x)(d0:aA (fun x=>U (C R u x)) (aF c a b)){d e s:R}(h1:d∈iQ)(h2:e∈iQ)(b2:a ≤ s)(k:s≤b): (u (c+s•a0 (d,e))-u (c+a•a0 (d,e)))^2 ≤(3/a)*∫r in Y a b,r^2*(U (C R u (c+r•a0 (d,e))))^2:=by
 have p:a≤b:=b3 b2 k;have hR:0<b:=bF w p;set v:=a0 (d,e)
 have hv:U v≤3/2:=cq (by
  rw[bA];have c3:v 0=d:=rfl;have d1:v 1=e:=rfl;have c1:v 2=1:=rfl
  rw[c3,d1,c1];nlinarith[h1.1,h1.2,h2.1,h2.2]) (by norm_num)
 have q:aE (fun r:R=>c+r•v):=(P (y:=c)).add (bI.smul P);have m:∀r∈Y a b,c+r•v∈aF c a b:=fun r h=>nn c w h h1 h2;set g:R->R:=fun r=>U (C R u (c+r•v));have a2:aA g (Y a b):=d0.comp q.continuousOn m;have z:=iU (f:=fun t=>u (c+t•v)) (g:=fun r=>(3/2)*g r) b2 (fun r h=>((bf _ (m r ⟨h.1,b3 h.2 k⟩)).continuousAt.comp_of_eq q.continuousAt rfl).continuousWithinAt) (iK ((a2.const_mul (3/2)).mono (jo bz k)) dI) fA fun r ⟨h,_⟩=>by
  have hl:bg (fun t:R=>c+t•v) v r:=by
   simpa using ((d' r).smul_const v).const_add c
  have hd:bg (fun t=>u (c+t•v)) (C R u (c+r•v) v) r:=(bf _ (m r ⟨h.1.le,b3 h.2.le k⟩)).hasFDerivAt.comp_hasDerivAt r hl;refine⟨hd.differentiableAt,?_⟩;rw[hd.deriv,<-an]
  calc
   (U (C R u (c+r•v) v))≤g r*U v:=(C R u (c+r•v)).le_opNorm v
   _≤g r*(3/2):=au hv (bn _)
   _=(3/2)*g r:=eK _ _
 have b0 : |u (c+s•v)-u (c+a•v)|≤(3/2)*∫r in Y a b,g r:=by
  rw[db] at z;exact z.trans (au (dM (iK a2 dI) (be _ fun _=>bn _) (jo bz k).eventuallyLE) (by norm_num))
 have l:aA (fun r:R=>r*g r) (Y a b):=i0.mul a2;have i:aA (fun r:R=>r⁻¹) (Y a b):=i0.inv₀ fun r h=>(bF w h.1).ne';have d2:eR (fun r:R=>r*g r) (L 2) (vR (Y a b)):=by
  rw[show L (2:R)=2 by norm_num];exact (eU (l.aestronglyMeasurable ap)).mpr (iK (l.pow 2) dI)
 have cn:eR (fun r:R=>r⁻¹) (L 2) (vR (Y a b)):=by
  rw[show L (2:R)=2 by norm_num];exact (eU (i.aestronglyMeasurable ap)).mpr (iK (i.pow 2) dI)
 have bi:=MeasureTheory.integral_mul_norm_le_Lp_mul_Lq iE d2 cn;have a3:∫r in Y a b,g r=∫r in Y a b,U (r*g r)*U (r⁻¹):=cZ ap fun r h=>by
  have ab:0 < r:=bF w h.1;rw[aJ (aI ab.le (bn _)),aJ (bY.mpr ab.le),eK r (g r),e3,kn ab.ne',cz]
 rw[<-a3] at bi;have j:∫r in Y a b,(U (r⁻¹))^(2:R)≤a⁻¹:=by
  have cV:ah (fun r:R=>(r^2)⁻¹) (Y a b):=((i0.pow 2).inv₀ fun r h=>(ae (bF w h.1)).ne')
   |>.integrableOn_compact dI
  have a1:∫r in Y a b,(U (r⁻¹))^(2:R)=∫r in a..b,(r^2)⁻¹:=by
   rw[intervalIntegral.integral_of_le p,<-ot];exact cZ ap fun r h=>by
    rw[aJ (bY.mpr (bF w h.1).le),oF,dQ]
  rw[a1,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r:R=>-r⁻¹) (f':=fun r:R=>(r^2)⁻¹) (fun r h=>by
   rw[Set.uIcc_of_le p] at h
   simpa using (p5 (bF w h.1).ne').fun_neg)
   ((m' p).mpr cV)]
  have:0<b⁻¹:=fc.mpr hR;linarith
 have n:=(ak _).symm.le.trans (aK (bX _) (b0.trans (au bi (by norm_num))) 2);rw[aV,aV,<-dg ((∫r in Y a b,(U (r*g r))^(2:R))^_) 2,<-dg ((∫r in Y a b,(U (r⁻¹))^(2:R))^_) 2,<-d5 (cY fun _=>by positivity),<-d5 (cY fun _=>by positivity)] at n;have c0:(1:R)/2*(2:N)=1:=by norm_num
 simp only[c0,li] at n;have o:∫r in Y a b,(U (r*g r))^(2:R)=∫r in Y a b,r^2*g r^2:=cZ ap fun r _=>by
  rw[oF,an,ak];ring
 rw[o] at n;have ar:0≤∫r in Y a b,r^2*g r^2:=cY fun _=>by positivity
 have b1:=au j ar;have d3:(3/2:R)^2*((∫r in Y a b,r^2*g r^2)*a⁻¹) ≤(3/a)*∫r in Y a b,r^2*g r^2:=by
  have h0:0≤(∫r in Y a b,r^2*g r^2)*a⁻¹:=aI ar (bY.mpr w.le);have a1:(3/a)*∫r in Y a b,r^2*g r^2 =3*((∫r in Y a b,r^2*g r^2)*a⁻¹):=by ring
  rw[a1];linarith
 exact n.trans ((au b1 (by positivity)).trans d3)
lemma sC(c:E){a b:R}(v:0<a)(b1:a≤b/2){u:E->R}(ab:∀x∈aF c a b,dA u x)(n:aA (fun x=>U (C R u x)) (aF c a b)): ∫⁻d in iQ,∫⁻e in iQ, ∫⁻s in Y (b/2) b,L (s^2*(u (c+s•a0 (d,e))-u (c+a•a0 (d,e)))^2) ≤L (b^3/a) *L (∫x in aF c a b,(U (C R u x))^2):=by
 have hR:0<b:=by linarith
 have m:∫⁻s in Y (b/2) b,L (s^2)≤L (b^3/3):=by
  have hi:ah (fun s:R=>s^2) (Y (b/2) b):=(bI.pow 2).continuousOn.integrableOn_compact dI;rw[<-cP hi (aY)];refine bB ?_;rw[ot,<-intervalIntegral.integral_of_le (by linarith)]
  rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s:R=>s^3/3) (f':=fun s:R=>s^2) (fun s _=>by
   have h:=(rO 3 s).div_const (3:R)
   exact h.congr_deriv (by ring))
   ((m' (by linarith)).mpr hi)]
  have bi:0<b^3:=fu hR 3;linarith
 have w:=kB c a b;let g:E->R:=(aF c a b).indicator fun x=>(U (C R u x))^2;have a1:aj g:=eN w (n.pow 2);have k:eG (aF c a b):=(gD c (2*b)).of_isClosed_subset (pN c a b) fun x hx=>by
  rw[gZ,bJ];have ar:=(pn v hx).2;have h4:(17/8:R)*b^2≤(2*b)^2:=by nlinarith[aa b]
  exact cq (ar.trans h4) (by positivity)
 have o:ah (fun x=>(U (C R u x))^2) (aF c a b):=(iK (n.pow 2)) k;have l:∀d∈iQ,∀e∈iQ, ∫⁻s in Y (b/2) b,L (s^2*(u (c+s•a0 (d,e))-u (c+a•a0 (d,e)))^2) ≤L (b^3/a)*∫⁻r in Y a b,L (r^2)*L (g (c+r•a0 (d,e))):=by
  intro d q e h2;set i:=∫r in Y a b,r^2*(U (C R u (c+r•a0 (d,e))))^2;have bf:0 ≤ i:=cY fun _=>by positivity
  have t:aE (fun r:R=>c+r•a0 (d,e)):=(P (y:=c)).add (bI.smul P);have b2:ah (fun r:R=>r^2*(U (C R u (c+r•a0 (d,e))))^2) (Y a b):=((i0.pow 2).mul ((n.comp t.continuousOn fun r hr=>nn c v hr q h2).pow 2)).integrableOn_compact dI;have z:L i=∫⁻r in Y a b,L (r^2)*L (g (c+r•a0 (d,e))):=by
   rw[cP b2 (be _ fun _=>by positivity)];exact dc ap fun r hr=>by
    rw[aQ (aa r)];simp[g,aG (nn c v hr q h2)]
  calc
   ∫⁻s in Y (b/2) b,L (s^2*(u (c+s•a0 (d,e))-u (c+a•a0 (d,e)))^2) ≤ ∫⁻s in Y (b/2) b,L (s^2)*L ((3/a)*i):=e9 ap fun s hs=>by
    rw[<-aQ (aa s)];exact bB (au (sA c v ab n q h2 (b3 b1 hs.1) hs.2) (aa s))
   _=(∫⁻s in Y (b/2) b,L (s^2))*L ((3/a)*i):=iz _ (wb (dC.pow_const 2))
   _≤L (b^3/3)*L ((3/a)*i):=sa m _
   _=L (b^3/a)*L i:=by
    rw[<-aQ (by positivity),<-aQ (by positivity)];congr 1;field_simp
   _=_:=by rw[z]
 have j:aj (fun p:(R × R) × R=>L (p.2^2)*L (g (c+p.2•a0 p.1))):=by
  have a2:aE (fun p:(R × R) × R=>c+p.2•a0 p.1):=(P (y:=c)).add (d6.smul (cT.comp (cj.prodMk (P (y:=(1:R))))));exact (wb (bm.pow_const 2)).mul (wb (a1.comp a2.measurable))
 have b0:∀d,aj (fun e=>∫⁻r in Y a b,L (r^2)*L (g (c+r•a0 (d,e)))):=fun d=>(w9 (j.comp ((bj.prodMk aX).prodMk bm)));have a3:aj (fun d=>∫⁻e in iQ,∫⁻r in Y a b,L (r^2)*L (g (c+r•a0 (d,e)))):=((j.comp (((aX.comp aX).prodMk (bm.comp aX)).prodMk bm)).lintegral_prod_right').lintegral_prod_right'
 calc
  _≤∫⁻d in iQ,∫⁻e in iQ,L (b^3/a)*∫⁻r in Y a b,L (r^2)*L (g (c+r•a0 (d,e))):=e9 ap fun d q=>e9 ap fun e h2=>l d q e h2
  _=L (b^3/a) *∫⁻d in iQ,∫⁻e in iQ, ∫⁻r in Y a b,L (r^2)*L (g (c+r•a0 (d,e))):=by
   trans (∫⁻d in iQ,L (b^3/a) *∫⁻e in iQ,∫⁻r in Y a b,L (r^2)*L (g (c+r•a0 (d,e))))
   . exact cg fun d=>eh _ (b0 d)
   . exact eh _ a3
  _=L (b^3/a)*L (∫x in aF c a b,(U (C R u x))^2):=by
   congr 1
   rw[cP o (aY),dc w fun x hx=>show L ((U (C R u x))^2)=L (g x) by
    simp[g,aG hx],
    m7 c v (wb a1)]
   trans (∫⁻d in iQ,∫⁻r in Y a b,∫⁻e in iQ,L (r^2)*L (g (c+r•a0 (d,e))))
   . exact cg fun d=>eT (j.comp ((bj.prodMk aX).prodMk bm)).aemeasurable
   . exact eT ((j.comp (((aX.comp aX).prodMk bm).prodMk (bm.comp aX))).lintegral_prod_right').aemeasurable
open scoped Classical
abbrev a6:=AddCircle (1:R)
abbrev ff:=S->a6
abbrev A(k:N):=S->bE k
def bL(x:E)(z:R):E4:=t4 ![x 0,x 1,x 2,z]
def bT(p:E4):E:=B (p 0) (p 1) (p 2)
def cB(p:E4):R:=p 3
lemma cL(x:E)(z:R):bT (bL x z)=x:=by
 ext i;fin_cases i<;>rfl
lemma cX(x:E)(z:R):cB (bL x z)=z:=rfl
lemma pU(p:E4):bL (bT p) (cB p)=p:=by
 ext i;fin_cases i<;>rfl
lemma jL(x:E)(z:R):(U (bL x z))^2=(U x)^2+z^2:=by
 rw[bC,b5 fY,bC,b5 fY,kR,cR];simp[bL,oR]
def gJ:E × R →L[R] E4:=jU {
 toFun:=fun p=>bL p.1 p.2
 map_add':=fun p q=>by ext i;fin_cases i<;>simp[bL]
 map_smul':=fun c p=>by ext i;fin_cases i<;>simp[bL]}
def nx:E4 →L[R] E:=jU {
 toFun:=bT
 map_add':=fun p q=>by ext i;fin_cases i<;>simp[bT,B]
 map_smul':=fun c p=>by ext i;fin_cases i<;>simp[bT,B]}
def nT:E4 →L[R] R:=jU {
 toFun:=cB
 map_add':=fun _ _=>rfl
 map_smul':=fun _ _=>rfl}
lemma np:dB R ∞ (fun p:E × R=>bL p.1 p.2):=gJ.contDiff
def aP(u:R):R:=b' (2-u)
lemma fj:dB R ∞ aP:=b'.contDiff.comp (dH.sub g3)
lemma j9{u:R}(a:u≤1):aP u=1:=b'.one_of_one_le (by linarith)
lemma cd{u:R}(a:2≤u):aP u=0:=b'.zero_of_nonpos (by linarith)
lemma q9(u:R):0≤aP u:=b'.nonneg _
lemma o3{u:R}(a:u<2):0<aP u:=b'.pos_of_pos (by linarith)
lemma o2{u:R}(a:1<u):aP u<1:=b'.lt_one_of_lt_one (by linarith)
lemma jQ:aP (3/2)=1/2:=by
 have b:(2:R)-3/2=1/2:=by norm_num
 have a:(1:R)-1/2=1/2:=by norm_num
 simp only[aP,b',b,a];have c:dq (1/2)≠0:=(dq.pos_of_pos (by norm_num)).ne';field_simp;ring
lemma pG{x:R}(b:0<x): bg dq ((x^2)⁻¹*dq x) x:=by
 have c:bg (fun t:R=>-t⁻¹) ((x^2)⁻¹) x:=by
  simpa only[neg_neg] using (p5 b.ne').fun_neg
 have h:bg (fun t:R=>oD (-t⁻¹)) ((x^2)⁻¹*oD (-x⁻¹)) x:=by
  convert c.exp using 1;ring
 have a:(fun t:R=>oD (-t⁻¹)) =ᶠ[𝓝 x] dq:=by
  filter_upwards[iM b] with t d;simp[dq,cK.mpr d]
 simpa[dq,cK.mpr b] using h.congr_of_eventuallyEq a.symm
lemma sI{x:R}(b:0<x)(a:x<1): 0<aN b' x:=by
 have d:=pG b;have e:bg (fun t=>dq (1-t)) (-(((1-x)^2)⁻¹*dq (1-x))) x:=by
  have g:=pG (bZ.mpr a);have j:bg (fun t:R=>1-t) (-1) x:=by
   simpa using (g9 x (1:R)).fun_sub (d' x)
  have f:bg (fun t=>dq (1-t)) (((1-x)^2)⁻¹*dq (1-x)*(-1)) x:=qC (h:=fun t:R=>1-t) x g j;convert f using 1;ring
 have c:dq x+dq (1-x)≠0:=(b'.pos_denom x).ne';have i:bg b' (((x^2)⁻¹*dq x*(dq x+dq (1-x)) - dq x *((x^2)⁻¹*dq x + -(((1-x)^2)⁻¹*dq (1-x)))) / (dq x+dq (1-x))^2) x:=d.div (d.add e) c;rw[i.deriv];refine div_pos ?_ (ic c);nlinarith[en (en (fc.mpr (ae b)) (dq.pos_of_pos b)) (dq.pos_of_pos (bZ.mpr a)),en (en (fc.mpr (ae (bZ.mpr a))) (dq.pos_of_pos (bZ.mpr a))) (dq.pos_of_pos b)]
lemma pu{u:R}(c:1<u)(e:u<2):aN aP u<0:=by
 have b:bg b' (aN b' (2-u)) (2-u):=((b'.contDiff (n:=1)).differentiable cG (2-u)).hasDerivAt;have d:bg (fun t:R=>2-t) (-1) u:=by
  simpa using (g9 u (2:R)).fun_sub (d' u)
 have a:bg aP (-aN b' (2-u)) u:=by
  have:=qC (h:=fun t:R=>2-t) u b d;change bg aP (aN b' (2-u)*(-1)) u at this;convert this using 1;ring
 rw[a.deriv,neg_lt_zero];exact sI (by linarith) (by linarith)
lemma mc:StrictAntiOn aP (Y 1 2):=by
 intro a k b l d
 by_cases g:a=1
 . rw[g,j9 bz];exact o2 (g▸d)
 ·by_cases f:b=2
  . rw[f,cd bz];exact o3 (f▸d)
  ·obtain⟨c,j,i⟩:=exists_deriv_eq_slope aP d fj.continuous.continuousOn (((fj.of_le (by simp):dB R 1 aP).differentiable cG).differentiableOn)
   have h:=pu (dJ (dr k.1 (Ne.symm g)) j.1) (dJ j.2 (dr l.2 f));rw[i] at h;have e:0<b-a:=bZ.mpr d;have:=mul_lt_mul_of_pos_right h e;rw[fC _ e.ne',k3] at this;linarith
lemma o4:SurjOn aP (aw 1 2) (aw 0 1):=by
 intro y a;obtain⟨u,b,rfl⟩:=intermediate_value_Icc' (by norm_num:(1:R)≤2) fj.continuous.continuousOn (by rw[cd bz,j9 bz];exact⟨a.1.le,a.2.le⟩);refine⟨u,⟨dr b.1 ?_,dr b.2 ?_⟩,rfl⟩
 . rintro rfl;exact a.2.ne (j9 bz)
 . rintro rfl;exact a.1.ne' (cd bz)
def ip(y:R):R:=if hy:y∈aw (0:R) 1 then jc (o4 hy) else 3/2
lemma n'{y:R}(a:y∈aw (0:R) 1):ip y∈aw (1:R) 2:=by
 simp only[ip,bh a];exact (jd (o4 a)).1
lemma ja{y:R}(a:y∈aw (0:R) 1):aP (ip y)=y:=by
 simp only[ip,bh a];exact (jd (o4 a)).2
lemma o1{u:R}(a:u∈aw (1:R) 2):ip (aP u)=u:=mc.injOn (bl (n' ⟨o3 a.2,o2 a.1⟩)) (bl a) (ja ⟨o3 a.2,o2 a.1⟩)
lemma ux{y:R}(k:y∈aw (0:R) 1):cw R ∞ ip y:=by
 set u:=ip y;have f:u∈aw (1:R) 2:=n' k;let j:R ≃L[R] R:=qh R (Units.mk0 (aN aP u) (pu f.1 f.2).ne);have e:(j:R →L[R] R)=uI (1:R →L[R] R) (aN aP u):=by
  ext;simp[j,qh]
 have d:HasStrictFDerivAt aP (j:R →L[R] R) u:=by
  rw[e];exact (fj.contDiffAt.hasStrictDerivAt (by simp)).hasStrictFDerivAt
 set g:=fj.contDiffAt.localInverse d.hasFDerivAt (by simp);have c:cw R ∞ g (aP u):=fj.contDiffAt.to_localInverse d.hasFDerivAt (by simp);have b:∀ᶠ z in 𝓝 (aP u),aP (g z)=z:=d.eventually_right_inverse;have i:g (aP u)=u:=d.localInverse_apply_image;have a:∀ᶠ z in 𝓝 (aP u),g z∈aw (1:R) 2:=c.continuousAt.eventually (i.symm▸mN f.1 f.2);rw[show aP u=y from ja k] at c b a;refine c.congr_of_eventuallyEq ?_
 filter_upwards[b,a] with z l h
 have:=o1 h;rwa[l] at this
def aO(w:R):R:=ip ((1-w^2)/2)
lemma ij{w:R}(a : |w| < 1):(1-w^2)/2∈aw (0:R) 1:=⟨by nlinarith[ct.mp a],by
nlinarith[aa w]⟩
lemma o8{w:R}(a : |w| < 1):cw R ∞ aO w:=(ux (ij a)).comp w (((dH.sub (g3.pow 2)).div_const 2).contDiffAt)
lemma eO{w:R}(a : |w| < 1):aO w∈aw (1:R) 2:=n' (ij a)
lemma kL:aO 0=3/2:=by
 rw[aO,show ((1:R)-0^2)/2=aP (3/2) by rw[jQ];norm_num,o1 (by norm_num)]
lemma fN{w:R}(c : |w| < 1):3/2≤aO w:=by
 have d:=eO c
 by_contra b
 have a:=mc ⟨d.1.le,d.2.le⟩ (by norm_num) (em b);rw[aO,ja (ij c),jQ] at a;nlinarith[aa w]
lemma gL{u w:R}(d : |w| < 1):w^2+2*aP u=1↔u=aO w:=by
 refine⟨fun f=>?_,fun h=>by rw[h,aO,ja (ij d)];ring⟩;have a:aP u=(1-w^2)/2:=by linarith
 have e:=ij d;have b:1<u:=by by_contra h;rw[j9 (ga h)] at a;linarith[e.2]
 have c:u<2:=by by_contra h;rw[cd (ga h)] at a;linarith[e.1]
 rw[aO,<-a,o1 ⟨b,c⟩]
lemma io{u:R}:0<1-2*aP u↔3/2<u:=by
 refine⟨fun h=>?_,fun h=>?_⟩
 ·by_contra a
  by_cases d:u≤1
  . rw[j9 d] at h;linarith
  ·rcases rI (ga a) with rfl|b
   . rw[jQ] at h;linarith
   ·have:=mc ⟨pb d,by linarith⟩ (by norm_num) b
    rw[jQ] at this;linarith
 ·by_cases c:2≤u
  . rw[cd c];norm_num
  ·have:=mc (by norm_num) ⟨by linarith,pb c⟩ h
   rw[jQ] at this;linarith
def X(x:E):ff:=fun i=>(x i:a6)
def ax(p:E4):ff × R:=(X (bT p),cB p)
lemma iV:aE X:=i4 fun i=>(vV).comp (ba 2 _ i)
lemma pt:aE ax:=(iV.comp nx.continuous).prodMk nT.continuous
lemma d8(a b:R):(a:a6)=(b:a6)↔∃n:Z,a-b=(n:R):=by
 rw[QuotientAddGroup.eq,uA];refine⟨fun⟨n,hn⟩=>⟨-n,by simp at hn;push_cast;linarith⟩,fun⟨n,hn⟩=>⟨-n,by simp;linarith⟩⟩
lemma iq(x y:E):X x=X y↔∀i:S,∃n:Z,x i-y i=(n:R):=by
 simp only[X,funext_iff,d8]
lemma cU{a b:R}(h : |a-b|≤1/2): af (a:a6) (b:a6) = |a-b|:=by
 rw[bJ,<-vW];exact (uz (p:=(1:R)) cG).mpr (by linarith)
lemma bu{a b:R}(h:a^2<b^2)(c:0≤b):a<b:=by
 nlinarith[aa a]
lemma pl{x y:E}(h:X x=X y)(a:U (x-y)<1):x=y:=by
 ext i;obtain⟨n,c⟩:=(iq x y).mp h i;have d : |x i-y i| < 1:=aW (de (x-y) i) a;rw[c] at d;have f : |n| < (1:Z):=by
  have:((|n| : Z):R)<((1:Z):R):=by rwa[k',Int.cast_one]
  exact Int.cast_lt.mp this
 have e:(0:Z)≤|n|:=bX n;have b:n=0:=abs_eq_zero.mp (by omega);simp[b] at c;linarith
lemma jH:IsOpenMap X:=by
 intro k v;rw[isOpen_pi_iff];rintro p ⟨x,hx,rfl⟩;obtain⟨r,w,h⟩:=iB.mp v x hx;set e:=min (r/2) (1/4);have m:0<e:=lE (i6 w) (by norm_num);refine⟨ci,fun i=>bw (x i:a6) e,fun i _=>⟨ei,dG m⟩,?_⟩;intro q z;have o:∀i:S,∃t:R,(t:a6)=q i/\|t-x i| < e:=by
  intro i;have l:af (q i) (x i:a6)<e:=z i (bQ i);obtain⟨s,u⟩:=fz (q i-(x i:a6));set d:=s-ch s;have f : |d|≤1/2:=fa s;have c:(d:a6)=q i-(x i:a6):=by
   have n:(d:a6)=(s:a6):=(d8 d s).mpr ⟨-ch s,by simp[d]⟩;rw[n];exact u
  have g : |d| < e:=by
   have:af (d:a6) ((0:R):a6) = |d|:=by
    simpa using cU (a:=d) (b:=0) (by simpa using f)
   rw[<-this,c,lg,bJ,e',<-bJ];exact l
  refine⟨x i+d,?_,by simpa using g⟩;have:((x i+d:R):a6)=(x i:a6)+(d:a6):=hD _ (x i) d;rw[this,c,g2]
 choose t ht using o
 let y:E:=tL t;refine⟨y,h ?_,funext fun i=>(ht i).1⟩;rw[dy,bJ];have j:(U (y-x))^2<(2*e)^2:=by
  rw[bC,b5 fY,cR];have h0:(t 0-x 0)^2<e^2:=by nlinarith[ct.mp (ht 0).2]
  have h1:(t 1-x 1)^2<e^2:=by nlinarith[ct.mp (ht 1).2]
  have h2:(t 2-x 2)^2<e^2:=by nlinarith[ct.mp (ht 2).2]
  simp only[y,an,ak];change (t 0-x 0)^2+(t 1-x 1)^2+(t 2-x 2)^2<(2*e)^2;nlinarith
 have:U (y-x)<2*e:=bu j (by positivity);exact bF this (by linarith[ey (r/2) (1/4)])
def O(k:N):R:=((k:R)^3)⁻¹
lemma dw{k:N}(a:10≤k):0<O k:=by
 have:(0:R)<k:=by exact_mod_cast (by omega:0<k)
 exact fc.mpr (fu this 3)
lemma eP(k)[K k]:(0:R)<O k:=dw o0
lemma cW{k:N}(b:10≤k):O k≤1/(100*(k:R)):=by
 have a:(10:R)≤k:=by exact_mod_cast b
 rw[O,lJ,inv_le_inv₀ (by positivity) (by positivity)];nlinarith[aa ((k:R)-10)]
def J{k:N}(j:A k):E:=tL fun i=>((j i:N):R)/(k:R)
def G{k:N}(j:A k)(p:ff):R:=∑i:S,af (p i) (J j i:a6)^2
lemma ii(k:N)(j:A k):aE (G j):=ka _ fun i _=>((continuous_apply i).dist P).pow 2
lemma f4{k:N}(hk:10≤k){e d:A k}(t:e≠d)(p:ff)(s:G e p<(1/(3*(k:R)))^2): (1/(3*(k:R)))^2≤G d p:=by
 have c:(0:R)<k:=by exact_mod_cast (by omega:0<k)
 have u:∃i:S,e i≠d i:=by
  by_contra h;apply t;funext i;exact Classical.not_not.mp (not_exists.mp h i)
 obtain⟨i,z⟩:=u
 by_contra v
 have b0:af (p i) (J e i:a6)<1/(3*(k:R)):=by
  have:af (p i) (J e i:a6)^2<(1/(3*(k:R)))^2:=aW (eC (f:=fun l:S=>af (p l) (J e l:a6)^2) (fun l _=>aa _) (bQ i)) s;exact bu this (by positivity)
 have ab:af (p i) (J d i:a6)<1/(3*(k:R)):=by
  have:af (p i) (J d i:a6)^2<(1/(3*(k:R)))^2:=aW (eC (f:=fun l:S=>af (p l) (J d l:a6)^2) (fun l _=>aa _) (bQ i)) (em v);exact bu this (by positivity)
 have r:af (J e i:a6) (J d i:a6)<2/(3*(k:R)):=by
  have ht:=dist_triangle_left (J e i:a6) (J d i:a6) (p i);have y:1/(3*(k:R))+1/(3*(k:R))=2/(3*(k:R)):=by ring
  linarith
 set a:R:=((e i:N):R);set b:R:=((d i:N):R);have q:1≤|a-b|:=by
  have:(e i:Z)≠(d i:Z):=by
   intro h;apply z;exact Fin.ext (Int.ofNat.inj h)
  have:(1:Z)≤|(e i:Z)-(d i:Z)|:=iw (lN.mpr this);have n:(1:R)≤|((e i:Z):R)-((d i:Z):R)|:=by
   rw[<-qE,<-k'];exact_mod_cast this
  simpa[a,b] using n
 have g : |a-b|≤(k:R)-1:=by
  have a1:a≤(k:R)-1:=by
   have:(e i:N)+1≤k:=(e i).isLt;have:(a:R)+1≤k:=by simp only[a];exact_mod_cast this
   linarith
  have ar:b≤(k:R)-1:=by
   have:(d i:N)+1≤k:=(d i).isLt;have:(b:R)+1≤k:=by simp only[b];exact_mod_cast this
   linarith
  have a3:0≤a:=fo _;have a2:0≤b:=fo _;exact bS.mpr ⟨by linarith,by linarith⟩
 have w:1/(k:R)≤af (J e i:a6) (J d i:a6):=by
  by_cases j : |a/k-b/k|≤1/2
  ·change 1/(k:R)≤af ((a/k:R):a6) ((b/k:R):a6)
   rw[cU j,show a/k-b/k=(a-b)/k by ring,hX,bx c];exact g5 q c.le
  ·
   by_cases x:a≥b
   ·have o : |(a/k-1)-b/k|≤1/2:=by
     have s:(a-b)/k>1/2:=by
      have:=em j;rwa[show a/k-b/k=(a-b)/k by ring,dP (by positivity)] at this
     have v:(a-b)/k≤1-1/k:=by
      rw[dP (by linarith)] at g;rw[eV c,pk,bM,fC _ c.ne'];linarith
     rw[show (a/k-1)-b/k=(a-b)/k-1 by ring,bS];constructor<;>linarith[sj.mpr c.le]
    have m:((a/k-1:R):a6)=((a/k:R):a6):=by
     rw[d8];exact⟨-1,by push_cast;ring⟩
    change 1/(k:R)≤af ((a/k:R):a6) ((b/k:R):a6)
    rw[<-m,cU o,show (a/k-1)-b/k = -((k-(a-b))/k) by
     field_simp;ring,k8,dP (by
      rw[dP (by linarith)] at g;exact mW (by linarith) c.le)]
    rw[dP (by linarith)] at g;exact g5 (by linarith) c.le
   ·have o : |a/k-(b/k-1)|≤1/2:=by
     have s:(b-a)/k>1/2:=by
      have:=em j;rwa[show a/k-b/k = -((b-a)/k) by ring,k8,dP (mW (by linarith) c.le)] at this
     have v:(b-a)/k≤1-1/k:=by
      rw[eI (by linarith)] at g;rw[eV c,pk,bM,fC _ c.ne'];linarith
     rw[show a/k-(b/k-1)=1-(b-a)/k by ring,bS];constructor<;>linarith[sj.mpr c.le]
    have m:((b/k-1:R):a6)=((b/k:R):a6):=by
     rw[d8];exact⟨-1,by push_cast;ring⟩
    change 1/(k:R)≤af ((a/k:R):a6) ((b/k:R):a6)
    rw[<-m,cU o,show a/k-(b/k-1)=(k-(b-a))/k by
     field_simp;ring,dP (by
      rw[eI (by linarith)] at g;exact mW (by linarith) c.le)]
    rw[eI (by linarith)] at g;exact g5 (by linarith) c.le
 have:1/(k:R)<2/(3*(k:R)):=aW w r;rw[eJ c (by positivity)] at this;linarith
def b9(k:N)(p:ff):R:=∑j:A k,aP (G j p/O k^2)
lemma nm{k:N}(q:10≤k):dB R ∞ (fun x:E=>b9 k (X x)):=by
 rw[contDiff_iff_contDiffAt];intro a;have p:0<O k:=dw q;have u:(0:R)<k:=by exact_mod_cast (by omega:0<k)
 have a1:4*O k<1/(3*(k:R)):=by
  calc
   4*O k≤4*(1/(100*(k:R))):=au (cW q) (by norm_num)
   _=4/(100*(k:R)):=by ring
   _<1/(3*(k:R)):=by rw[eJ (by positivity) (by positivity)];linarith
 have m:∀j:A k,cw R ∞ (fun x:E=>aP (G j (X x)/O k^2)) a:=by
  intro j
  by_cases b:G j (X a)<(3*O k)^2
  ·
   have e:∀i:S,af (a i:a6) (J j i:a6)<3*O k:=by
    intro i;exact bu (aW (eC (f:=fun l:S=>af (a l:a6) (J j l:a6)^2) (fun l _=>aa _) (bQ i)) b) (by positivity)
   have g:∀i:S,∃n:Z,|a i-(J j i+n)| < 1/4:=by
    intro i;set d:=a i-J j i;refine⟨ch d,?_⟩;have y : |d-ch d|≤1/2:=fa d;have h2:af (a i:a6) (J j i:a6) = |d-ch d|:=by
     have t:((J j i+(ch d:Z):R):a6)=(J j i:a6):=by
      rw[d8];exact⟨ch d,by push_cast;ring⟩
     have s : |a i-(J j i+(ch d:R))|≤1/2:=by
      rw[show a i-(J j i+(ch d:R))=d-ch d by simp[d];ring];exact y
     rw[<-t,cU s];congr 1;simp[d];ring
    have h3:3*O k<1/4:=by
     have:=cW q;have z:(10:R)≤k:=by exact_mod_cast q
     have:1/(100*(k:R))≤1/1000:=gF (by norm_num) (by linarith);linarith
    simpa[d,sn] using dJ (h2▸e i) h3
   choose n hn using g
   let c:E:=tL fun i=>J j i+(n i:R);have v:dB R ∞ (fun x:E=>aP ((∑i:S,(x i-c i)^2)/O k^2)):=fj.comp ((je fun i _=>(((EuclideanSpace.proj (𝕜:=R) i).contDiff.sub dH).pow 2)).div_const _);refine v.contDiffAt.congr_of_eventuallyEq ?_
   filter_upwards[Metric.ball_mem_nhds a (by norm_num:(0:R)<1/4)] with x w
   congr 2;refine cC rfl fun i _=>?_;have r : |x i-c i|≤1/2:=by
    have y : |x i-a i| < 1/4:=aW (de (x-a) i) (by simpa[bJ] using w);have h2 : |a i-c i| < 1/4:=hn i;linarith[mQ (x i) (a i) (c i)]
   have t:(c i:a6)=(J j i:a6):=by
    change ((J j i+(n i:R):R):a6)=_;rw[d8];exact⟨n i,by push_cast;ring⟩
   rw[X,<-t,cU r,ak]
  ·have h:bW {x:E|(2*O k)^2<G j (X x)}:=a' P ((ii k j).comp iV)
   have o:a∈{x:E|(2*O k)^2<G j (X x)}:=by
    change (2*O k)^2<G j (X a);nlinarith[ga b,p]
   refine fq (c:=(0:R)).congr_of_eventuallyEq ?_
   filter_upwards[wc h o] with x w
   refine cd ?_;rw[ce (ae p)];change (2*O k)^2<G j (X x) at w;nlinarith
 exact kN fun j _=>m j
lemma jA{k:N}(b:10≤k)(j:A k)(p:ff)(h:G j p<(1/(3*(k:R)))^2): b9 k p=aP (G j p/O k^2):=by
 refine jT j (fun g _ d=>?_) (by simp);have f:=f4 b d.symm p h;refine cd ?_;have e:=dw b;rw[ce (ae e)];have c:=cW b;have a:(0:R)<k:=by exact_mod_cast (by omega:0<k)
 have:2*O k<1/(3*(k:R)):=
  calc
   2*O k≤2*(1/(100*(k:R))):=au c (by norm_num)
   _=2/(100*(k:R)):=by ring
   _<1/(3*(k:R)):=by rw[eJ (by positivity) (by positivity)];linarith
 have:(2*O k)^2<(1/(3*(k:R)))^2:=sq_lt_sq.mpr (by rw[bx (by positivity),bx (by positivity)];exact this);nlinarith
lemma er{k:N}(e:10≤k)(j:A k)(y:E)(l:U y<10): G j (X (J j+O k•y))=O k^2*(U y)^2:=by
 have g:=dw e;have f:=cW e;have h:(10:R)≤k:=by exact_mod_cast e
 have b:O k≤1/1000:=b3 f (gF (by norm_num) (by linarith));simp only[G,X,bC,b5 fY,eg];refine cC rfl fun i _=>?_;have d : |y i| < 10:=aW (de y i) l;have a:(J j+O k•y) i-J j i=O k*y i:=by
  simp[dd,dz,bo]
 have c : |(J j+O k•y) i-J j i|≤1/2:=by
  rw[a,cS,bx g];nlinarith[ct.mp d]
 rw[cU c,a,ak,an,ak];ring
def Fk(k:N)(q:ff × R):R:=q.2^2-O k^2+2*O k^2*b9 k q.1
abbrev Xk(k:N):Type:={q:ff × R // Fk k q=0}
lemma sG(k:N):aE (Fk k):=(d6.pow 2 |>.sub P).add (P.mul (ka _ fun j _=>fj.continuous.comp (((ii k j).comp cj).div_const _)))
lemma sy(k:N):lp (Xk k):=by
 have a:{q:ff × R|Fk k q=0}⊆c4×ˢY (-O k) (O k):=by
  intro q e;refine⟨trivial,?_⟩;have f:0≤b9 k q.1:=fl fun j _=>q9 _;have d:q.2^2≤O k^2:=by
   change q.2^2-O k^2+2*O k^2*b9 k q.1=0 at e;nlinarith[aa (O k)]
  have b:0≤O k:=by unfold O;positivity
  exact bS.mp (by simpa[dP b] using kt.mp d)
 have c:eG {q:ff × R|Fk k q=0}:=(iL.prod dI).of_isClosed_subset (p7 (sG k) P) a;exact rT.mp c
instance (k:N):lp (Xk k):=sy k
structure ep (k:N) where
 c:OpenPartialHomeomorph (Xk k) E
 l:E->E4
 d:fX R ∞ l c.target
 proj:E4 →L[R] E
 t:E
 left_inv:∀u∈c.target,proj (l u)+t=u
 s:∀u∈c.target,(c.symm u).1=ax (l u)
lemma q5{b a:ep k}{u:E}(hu:u∈(b.c.symm.trans a.c).source): ∃f:E4,bT f=bT f/\cB f=0/\ ∀ᶠ v in 𝓝 u,a.l (a.c (b.c.symm v))=b.l v+f:=by
 have t:u∈b.c.target:=hu.1;have a1:b.c.symm u∈a.c.source:=hu.2;set g:E->E:=fun v=>a.c (b.c.symm v);have b0:g u∈a.c.target:=a.c.map_source a1;set f:E4:=a.l (g u)-b.l u;have e:∀ᶠ v in 𝓝 u,ax (a.l (g v))=ax (b.l v):=by
  filter_upwards[(b.c.symm.trans a.c).open_source.mem_nhds hu] with v hv
  have a2:a.c.symm (g v)=b.c.symm v:=a.c.left_inv hv.2;rw[<-a.s (g v) (a.c.map_source hv.2),a2,<-b.s v hv.1]
 have p:dl b.l u:=(b.d.continuousOn.continuousAt (b.c.open_target.mem_nhds t));have n:dl g u:=(a.c.continuousOn.continuousAt (a.c.open_source.mem_nhds a1)).comp (b.c.symm.continuousOn.continuousAt (b.c.open_target.mem_nhds t));have o:dl (fun v=>a.l (g v)) u:=(a.d.continuousOn.continuousAt (a.c.open_target.mem_nhds b0)).comp n;have m:dl (fun v=>a.l (g v)-b.l v) u:=o.sub p;have j:∀ᶠ v in 𝓝 u,U ((a.l (g v)-b.l v)-f)<1:=m.eventually (Metric.ball_mem_nhds f one_pos);refine⟨f,rfl,?_,?_⟩
 ·have h0:=e.self_of_nhds
  have r:a.l (g u) 3=b.l u 3:=ao fy h0;simp[cB,f,r]
 ·filter_upwards[e,j] with v z a3
  have h4:cB (a.l (g v))=cB (b.l v):=ao fy z;have h3:X (bT (a.l (g v))-bT (b.l v))=X (bT f):=by
   have bi:=(iq _ _).mp (ao ea z);have ar:=(iq _ _).mp (ao ea e.self_of_nhds);rw[iq];intro i;obtain⟨nv,ab⟩:=bi i;obtain⟨nu,b2⟩:=ar i;refine⟨nv-nu,?_⟩;push_cast
   fin_cases i<;>(dsimp[bT,B,f] at ab b2 ⊢;linarith)
  have q:U ((bT (a.l (g v))-bT (b.l v))-bT f)<1:=by
   have bf:(U ((bT (a.l (g v))-bT (b.l v))-bT f))^2 ≤(U ((a.l (g v)-b.l v)-f))^2:=by
    set w:=(a.l (g v)-b.l v)-f;have hw:(bT (a.l (g v))-bT (b.l v))-bT f=bT w:=by
     ext i;fin_cases i<;>rfl
    have b1:(U w)^2=(U (bT w))^2+cB w^2:=by
     have:=jL (bT w) (cB w);rwa[pU] at this
    rw[hw,b1];linarith[aa (cB w)]
   exact aW (cq bf (bn _)) a3
  have h:=pl h3 q;have c0:f 3=0:=by
   have r:a.l (g u) 3=b.l u 3:=ao fy e.self_of_nhds;simp[f,r]
  ext i;fin_cases i
  ·have y:=ao (fun x:E=>x 0) h
   change a.l (g v) 0-b.l v 0=a.l (g u) 0-b.l u 0 at y;change a.l (g v) 0=b.l v 0+(a.l (g u) 0-b.l u 0);linarith
  ·have y:=ao (fun x:E=>x 1) h
   change a.l (g v) 1-b.l v 1=a.l (g u) 1-b.l u 1 at y;change a.l (g v) 1=b.l v 1+(a.l (g u) 1-b.l u 1);linarith
  ·have y:=ao (fun x:E=>x 2) h
   change a.l (g v) 2-b.l v 2=a.l (g u) 2-b.l u 2 at y;change a.l (g v) 2=b.l v 2+(a.l (g u) 2-b.l u 2);linarith
  ·change a.l (g v) 3=b.l v 3+f 3
   change a.l (g v) 3=b.l v 3 at h4;linarith
lemma f5{k:N}(b a:ep k): fX R ∞ (b.c.symm.trans a.c) (b.c.symm.trans a.c).source:=by
 intro u g;refine qg ?_;obtain⟨i,_,_,f⟩:=q5 g;have h:cw R ∞ (fun v=>a.proj (b.l v+i)+a.t) u:=((a.proj.contDiff.contDiffAt.comp u ((b.d.contDiffAt (b.c.open_target.mem_nhds g.1)).add fq)).add fq);refine h.congr_of_eventuallyEq ?_
 filter_upwards[f,(b.c.symm.trans a.c).open_source.mem_nhds g] with v j e
 change a.c (b.c.symm v)=a.proj (b.l v+i)+a.t;rw[<-j,a.left_inv (a.c (b.c.symm v)) (a.c.map_source e.2)]
lemma j6{k:N}(b a:ep k){u:E}(h:u∈(b.c.symm.trans a.c).source): (C R a.l (a.c (b.c.symm u))).comp (C R (b.c.symm.trans a.c) u)=C R b.l u:=by
 obtain⟨n,_,_,i⟩:=q5 h;set g:E->E:=⇑(b.c.symm.trans a.c);have j:dA a.l (g u):=(a.d.contDiffAt (a.c.open_target.mem_nhds (a.c.map_source h.2))).differentiableAt (by simp);have e:dA g u:=((f5 b a).contDiffAt ((b.c.symm.trans a.c).open_source.mem_nhds h)).differentiableAt (by simp);have m:dA b.l u:=(b.d.contDiffAt (b.c.open_target.mem_nhds h.1)).differentiableAt (by simp);change (C R a.l (g u)).comp (C R g u)=_;have f:a.l∘g =ᶠ[𝓝 u] fun v=>b.l v+n:=i;rw[<-iJ u j e,f.fderiv_eq];exact (m.hasFDerivAt.add_const n).fderiv
lemma nS{k:N}(a:ep k){u:E}(f:u∈a.c.target): qA (C R a.l u):=by
 have e:dA a.l u:=(a.d.contDiffAt (a.c.open_target.mem_nhds f)).differentiableAt (by simp);have b:(fun v=>a.proj (a.l v)+a.t) =ᶠ[𝓝 u] id:=by
  filter_upwards[a.c.open_target.mem_nhds f] with v g;exact a.left_inv v g
 have h:a.proj.comp (C R a.l u)=ContinuousLinearMap.id R E:=by
  have:=((a.proj.hasFDerivAt.comp u e.hasFDerivAt).add_const a.t).fderiv;change C R (fun v=>a.proj (a.l v)+a.t) u=_ at this;rw[b.fderiv_eq,rL] at this;exact this.symm
 exact vv fun v=>congr($h v)
def a7(s:aq):R:=if s then 1 else -1
def dD(x:R):aq:=if 0<x then T else F
lemma fi{x:R}(h:0<x):dD x=T:=cu h
lemma fh{x:R}(h:¬0<x):dD x=F:=e0 h
lemma eM(s:aq):a7 s^2=1:=by cases s<;>norm_num[a7]
lemma w5(s:aq):a7 s≠0:=by cases s<;>norm_num[a7]
def kw(k:N)(a:E):a9 E:={x∈bw a (1/4)|0<1-2*b9 k (X x)}
lemma te{k:N}(b:10≤k)(a:E):bW (kw k a):=ei.inter (a' P (P.sub (P.mul (nm b).continuous)))
def b6(k:N)(s:aq)(x:E):E4:=bL x (a7 s*O k * √(1-2*b9 k (X x)))
lemma ny{k:N}(s:aq){x:E}(a:0<1-2*b9 k (X x)):Fk k (ax (b6 k s x))=0:=by
 simp only[Fk,ax,b6,cL,cX];rw[aV,aV,eM,bM,b5 a.le];ring
def pF(k:N)(a:E)(s:aq):a9 (Xk k):={q:Xk k|q.1.1∈X '' bw a (1/4)/\0<a7 s*q.1.2}
lemma tf(k:N)(a:E)(s:aq):bW (pF k a s):=((jH _ ei).preimage (cj.comp cy)).inter (a' P (P.mul (d6.comp cy)))
def c5(a:E)(p:ff):E:=if h:∃x∈bw a (1/4),X x=p then jc h else a
lemma kx{a:E}{p:ff}(h:∃x∈bw a (1/4),X x=p): c5 a p∈bw a (1/4)/\X (c5 a p)=p:=by
 simp only[c5,bh h];exact jd h
lemma fI{a x:E}(b:x∈bw a (1/4)):c5 a (X x)=x:=by
 obtain⟨d,c⟩:=kx ⟨x,b,rfl⟩;refine pl c ?_;rw[<-bJ]
 calc
  af (c5 a (X x)) x≤af (c5 a (X x)) a+af x a:=dist_triangle_right _ _ _
  _<1/4+1/4:=add_lt_add d b
  _<1:=by norm_num
lemma nq(a:E):aA (c5 a) (X '' bw a (1/4)):=by
 rw[lw];refine continuous_def.mpr fun b g=>?_;have i:jH (bw a (1/4)∩b) (ei.inter g) =jH (bw a (1/4)∩b) (ei.inter g):=rfl;have e:bW (X '' (bw a (1/4)∩b)):=jH _ (ei.inter g);have d:(X '' bw a (1/4)).domRestrict (c5 a) ⁻¹' b = mJ ⁻¹' (X '' (bw a (1/4)∩b)):=by
  ext ⟨p,hp⟩;change c5 a p∈b↔p∈X '' (bw a (1/4)∩b);constructor
  ·intro c
   exact⟨c5 a p,⟨(kx hp).1,c⟩,(kx hp).2⟩
  ·rintro⟨x,⟨f,h⟩,rfl⟩
   rwa[fI f]
 rw[d];exact isOpen_induced e
lemma sx{k:N}(e:10≤k): b9 k (X (B (1/(2*(k:R))) 0 0))=0:=by
 have q:=dw e;have a:(0:R)<k:=by exact_mod_cast (by omega:0<k)
 have v:(10:R)≤k:=by exact_mod_cast e
 refine cH fun j _=>cd ?_;rw[ce (ae q)];set m:R:=((j 0:N):R);have r:m≤(k:R)-1:=by
  have b:((j 0:N):R)+1≤(k:R):=by exact_mod_cast (j 0).isLt
  linarith
 have g:m/k≤1-1/k:=by
  rw[eV a,pk,bM,fC _ a.ne'];exact r
 have w:1/(4*(k:R))≤af ((1/(2*(k:R)):R):a6) ((m/k:R):a6):=by
  by_cases u : |1/(2*(k:R))-m/k|≤1/2
  ·rw[cU u]
   have d:(1:R)≤|1-2*m|:=by
    have hz:(1:Z)≤|1-2*((j 0:N):Z)|:=iw (by omega);have n:((1:Z):R)≤((|1-2*((j 0:N):Z)| : Z):R):=Int.cast_le.mpr hz;rw[k'] at n;push_cast at n;exact n
   have h:1/(2*(k:R))-m/k=(1-2*m)/(2*k):=by field_simp
   rw[h,hX,bx (by positivity:(0:R)<2*k)]
   calc
    1/(4*(k:R))≤1/(2*(k:R)):=gF (by positivity) (by linarith)
    _≤|1-2*m| / (2*(k:R)):=g5 d (by positivity)
  ·have t:1/(2*(k:R))-m/k < -1/2:=by
    have z:1/(2*(k:R))-m/k≤1/2:=by
     have:0 ≤ m/k:=by positivity
     have:1/(2*(k:R))≤1/20:=gF (by norm_num) (by linarith);linarith
    have b:=em u;rcases pc 0 (1/(2*(k:R))-m/k) with o|o
    . rw[dP o] at b;linarith
    . rw[eI o] at b;linarith
   have s : |(1/(2*(k:R))+1)-m/k|≤1/2:=by
    have c:0<1/(2*(k:R)):=by positivity
    have i:0<1/(k:R):=by positivity
    rw[bS];constructor<;>linarith
   have y:((1/(2*(k:R))+1:R):a6)=((1/(2*(k:R)):R):a6):=by
    rw[d8];exact⟨1,by push_cast;ring⟩
   rw[<-y,cU s];refine b3 ?_ (p9 _);have c:0<1/(2*(k:R)):=by positivity
   have:1/(4*(k:R))<1/(k:R):=ib a (by linarith);linarith
 have hd:(1/(4*(k:R)))^2≤G j (X (B (1/(2*(k:R))) 0 0)):=b3 (aK (by positivity) w 2) (eC (f:=fun l:S=>af (X (B (1/(2*(k:R))) 0 0) l) (J j l:a6)^2) (fun _ _=>aa _) (bQ 0));have p:=cW e
 have b:2*O k≤1/(4*(k:R)):=
  calc
   2*O k≤2*(1/(100*(k:R))):=au p (by norm_num)
   _=2/(100*(k:R)):=by ring
   _≤1/(4*(k:R)):=by rw[kb (by positivity) (by positivity)];linarith
 have x:(2*O k)^2≤(1/(4*(k:R)))^2:=aK (by positivity) b 2;nlinarith
def lP{k:N}(a:10≤k):Xk k:=⟨(X (B (1/(2*(k:R))) 0 0),O k),by
rw[Fk,sx a];ring⟩
def al{k:N}(j:10≤k)(a:E)(s:aq):ep k where
 c:={
  toFun:=fun q=>c5 a q.1.1
  invFun:=fun x=>if b:0<1-2*b9 k (X x) then ⟨ax (b6 k s x),ny s b⟩ else lP j
  source:=pF k a s
  target:=kw k a
  map_source':=fun q g=>by
   obtain⟨w,m⟩:=kx g.1;refine⟨w,?_⟩;rw[m];have f:=q.2;simp only[Fk] at f;have e:q.1.2≠0:=fun h=>by have:=g.2;simp[h] at this
   have i:0<O k^2*(1-2*b9 k q.1.1):=by
    nlinarith[ic e]
   exact sl i (aa _)
  map_target':=fun x b=>by
   simp only[bh b.2];refine⟨⟨x,b.1,by
   simp[ax,b6,cL]⟩,?_⟩;simp only[ax,b6,cX];have:a7 s*(a7 s*O k * √(1-2*b9 k (X x))) =a7 s^2*O k * √(1-2*b9 k (X x)):=by ring
   rw[this,eM,bM];exact en (dw j) (fU.mpr b.2)
  left_inv':=fun q g=>by
   obtain⟨w,m⟩:=kx g.1;have n:0<1-2*b9 k (X (c5 a q.1.1)):=by
    rw[m];have f:=q.2;simp only[Fk] at f;have e:0<q.1.2^2:=ic (fun h=>by have:=g.2;simp[h] at this);exact sl (show 0<O k^2*(1-2*b9 k q.1.1) by linarith) (aa _)
   simp only[bh n];apply Subtype.ext;refine Prod.ext (by simp[ax,b6,cL,m]) ?_;simp only[ax,b6,cX,m];have f:=q.2;simp only[Fk] at f;have o:=dw j;have r:(O k * √(1-2*b9 k q.1.1))^2=q.1.2^2:=by
    have v:0≤1-2*b9 k q.1.1:=by
     have:O k^2*(1-2*b9 k q.1.1)=q.1.2^2:=by linarith
     exact nonneg_of_mul_nonneg_right (this.symm▸aa q.1.2) (ae o)
    rw[aV,b5 v];linarith
   have p:O k * √(1-2*b9 k q.1.1) = |q.1.2|:=by
    rw[<-hG,<-r,iD (aI o.le (lk _))]
   rw[e3,p];have e:=g.2
   cases s
   ·simp only[a7,eQ,↓reduceIte] at e ⊢
    rw[eI (by linarith)];ring
   ·simp only[a7,↓reduceIte] at e ⊢
    rw[bx (by linarith)];ring
  right_inv':=fun x b=>by simp only[bh b.2,ax,b6,cL];exact fI b.1
  open_source:=tf k a s
  open_target:=te j a
  continuousOn_toFun:=(nq a).comp (cj.comp cy).continuousOn fun q g=>g.1
  continuousOn_invFun:=by
   rw[lw];refine oa ?_ _;have y:aA (fun x=>ax (b6 k s x)) (kw k a):=pt.comp_continuousOn (np.continuous.comp_continuousOn (i0.prodMk (cD.mul ((P.sub (P.mul (nm j).continuous)).continuousOn.sqrt))));refine (lw.mp y).congr fun⟨x,b⟩=>?_;change ax (b6 k s x)=(if h:0<1-2*b9 k (X x) then (⟨ax (b6 k s x),ny s h⟩:Xk k) else _).1
   rw[bh b.2]}
 l:=b6 k s
 d:=fun x b=>(np.contDiffAt.comp x (mR.prodMk (fq.mul (((dH.sub (dH.mul (nm j))).contDiffAt).sqrt b.2.ne')))).contDiffWithinAt
 proj:=nx
 t:=0
 left_inv:=fun u _=>by simp[b6,nx,cL]
 s:=fun u z=>by
  change (if h:0<1-2*b9 k (X u) then (⟨ax (b6 k s u),ny s h⟩:Xk k) else _).1=_;rw[bh z.2]
def aC(i:S)(u:E):R:=∑l∈ci.erase i,u l^2
def bP(i:S):a9 E:={u:E | |u i| < 1/\aC i u<aO (u i)}
lemma gH(i:S):bW (bP i):=by
 have c:bW {u:E | |u i| < 1}:=a' (iI.comp (ba 2 _ i)) P;refine iB.mpr fun u j=>?_;have h:dl (fun v:E=>aO (v i)) u:=fO (g:=aO) (f:=fun v:E=>v i) (o8 j.1).continuousAt (ba 2 _ i).continuousAt;have e:dl (aC i) u:=(ka _ fun l _=>(ba 2 _ l).pow 2).continuousAt;have b:dl (fun v:E=>aO (v i)-aC i v) u:=h.sub e;have d:=Filter.inter_mem (wc c j.1) (b.eventually (iM (bZ.mpr j.2)));obtain⟨r,m,a⟩:=Metric.eventually_nhds_iff_ball.mp d;exact⟨r,m,fun v k=>⟨(a v k).1,bZ.mp (a v k).2⟩⟩
def wY(i:S)(s:aq)(u:E):E:=tL fun l=>if l=i then a7 s * √(aO (u i)-aC i u) else u l
lemma gi{i:S}(s:aq){u:E}(f:aC i u≤aO (u i)): (U (wY i s u))^2=aO (u i):=by
 rw[bC,b5 fY,<-eB _ _ (bQ i)];have d:(U (wY i s u i))^2=aO (u i)-aC i u:=by
  rw[an,ak];have c:wY i s u i=a7 s * √(aO (u i)-aC i u):=by simp[wY]
  rw[c,aV,eM,bM,b5 (iT.mpr f)]
 have a:∑l∈ci.erase i,(U (wY i s u l))^2=aC i u:=cC rfl fun l e=>by
  have b:l≠i:=(ev.mp e).1;rw[an,ak];change (if l=i then _ else u l)^2=u l^2;simp[b]
 rw[d,a];ring
def bd{k:N}(j:A k)(i:S)(s:aq)(u:E):E4:=bL (J j+O k•wY i s u) (O k*u i)
lemma ef{k:N}(b:10≤k):3*O k<1/(3*(k:R)):=by
 have a:(0:R)<k:=by exact_mod_cast (by omega:0<k)
 calc
  3*O k≤3*(1/(100*(k:R))):=au (cW b) (by norm_num)
  _=3/(100*(k:R)):=by ring
  _<1/(3*(k:R)):=by rw[eJ (by positivity) (by positivity)];linarith
lemma f6{k:N}(b:10≤k):3*O k<1/4:=by
 have a:(10:R)≤k:=by exact_mod_cast b
 calc
  3*O k<1/(3*(k:R)):=ef b
  _≤1/30:=gF (by norm_num) (by linarith)
  _<1/4:=by norm_num
lemma nW{k:N}(d:10≤k)(j:A k)(i:S)(s:aq){u:E}(f:u∈bP i):Fk k (ax (bd j i s u))=0:=by
 have c:=dw d;have a:(U (wY i s u))^2=aO (u i):=gi s f.2.le;have h:aO (u i)<2:=(eO f.1).2;have e:U (wY i s u)<2:=bu (by linarith) (by norm_num);have g:G j (X (J j+O k•wY i s u))=O k^2*aO (u i):=by
  rw[er d j _ (by linarith),a]
 have b:G j (X (J j+O k•wY i s u))<(1/(3*(k:R)))^2:=by
  rw[g];have l:(3*O k)^2<(1/(3*(k:R)))^2:=eY (ef d) (by positivity) sr;nlinarith[ae c]
 simp only[Fk,ax,bd,cL,cX];rw[jA d j _ b,g,pf _ (ae c).ne',aO,ja (ij f.1)];ring
lemma lQ{i:S}(s:aq){u:E}(n:u∈bP i): cw R ∞ (wY i s) u:=by
 have c:∀l:S,cw R ∞ (fun v:E=>v l) u:=fun l=>(EuclideanSpace.proj (𝕜:=R) l).contDiff.contDiffAt;have j:cw R ∞ (fun v:E=>aO (v i)) u:=uC (g:=aO) (f:=fun v:E=>v i) u (o8 n.1) (c i);have h:cw R ∞ (aC i) u:=kN fun l _=>(c l).pow 2;have d:cw R ∞ (fun v:E=>aO (v i)-aC i v) u:=j.sub h;have a:∀l:S,cw R ∞ (fun v:E=>wY i s v l) u:=fun l=>by
  by_cases k:l=i
  ·have b:(fun v:E=>wY i s v l) = fun v=>a7 s * √(aO (v i)-aC i v):=by
    ext v;simp[wY,k]
   rw[b];exact fq.mul (d.sqrt (bZ.mpr n.2).ne')
  ·have b:(fun v:E=>wY i s v l)=fun v=>v l:=by ext v;simp[wY,k]
   rw[b];exact c l
 have e:wY i s=fun v=>∑l:S,(wY i s v l)•aU l (1:R):=by
  ext v m;simp[kX,oC]
 rw[e];exact kN fun l _=>(a l).smul fq
lemma pp(k:N)(j:A k)(i:S)(s:aq): fX R ∞ (bd j i s) (bP i):=fun u d=>by
 have b:cw R ∞ (fun v:E=>J j+O k•wY i s v) u:=(fq (c:=J j)).add ((lQ s d).const_smul (O k));have a:cw R ∞ (fun v:E=>O k*v i) u:=fq.mul (EuclideanSpace.proj (𝕜:=R) i).contDiff.contDiffAt;exact (np.contDiffAt.comp u (b.prodMk a)).contDiffWithinAt
def nX(k:N)(i:S):E4 →L[R] E:=jU {
 toFun:=fun p=>(O k)⁻¹•tL fun l=>if l=i then cB p else bT p l
 map_add':=fun p q=>by
  ext l;simp only[dd,dz,bo,bV]
  by_cases a:l=i
  . simp[a,cB,jx]
  . simp only[a,↓reduceIte];fin_cases l<;>simp[bT,B,jx]
 map_smul':=fun c p=>by
  ext l;simp only[dz,bo,bV,vY]
  by_cases a:l=i
  . simp[a,cB];ring
  . simp only[a,↓reduceIte];fin_cases l<;>(simp[bT,B];ring)}
def nY(k:N)(j:A k)(i:S):E:= -((O k)⁻¹•tL fun l=>if l=i then (0:R) else J j l)
def j8{k:N}(j:A k)(i:S)(s:aq):a9 (Xk k):={q:Xk k|q.1.1∈X '' bw (J j) (3*O k)/\
 |q.1.2| < O k/\
 0<a7 s*(c5 (J j) q.1.1 i-J j i)}
lemma th{k:N}(p:10≤k)(j:A k)(i:S)(s:aq): bW (j8 j i s):=by
 have a:bw (J j) (3*O k)⊆bw (J j) (1/4):=gr (f6 p).le;have d:bW {q:Xk k|q.1.1∈X '' bw (J j) (3*O k)}:=(jH _ ei).preimage (cj.comp cy);have b:bW {q:Xk k | |q.1.2| < O k}:=a' (iI.comp (d6.comp cy)) P;refine iB.mpr fun q h=>?_;have n:dl (fun c:Xk k=>a7 s*(c5 (J j) c.1.1 i-J j i)) q:=by
  have o:dl (fun c:Xk k=>c5 (J j) c.1.1) q:=fO (g:=c5 (J j)) (f:=fun c:Xk k=>c.1.1) ((nq (J j)).continuousAt (wc (jH _ ei) (mH a h.1))) (cj.comp cy).continuousAt;exact oT.mul (((ba 2 _ i).continuousAt.comp o).sub oT)
 have l:∀ᶠ c in 𝓝 q,c∈j8 j i s:=Filter.inter_mem (wc d h.1) (Filter.inter_mem (wc b h.2.1) (n.eventually (iM h.2.2)));obtain⟨r,m,e⟩:=Metric.eventually_nhds_iff_ball.mp l;exact⟨r,m,e⟩
def jP(k:N)(j:A k)(i:S)(q:Xk k):E:=let x:=c5 (J j) q.1.1;(O k)⁻¹•tL fun l=>if l=i then q.1.2 else x l-J j l
lemma nZ{k:N}(f:10≤k){j:A k}{i:S}{s:aq}{q:Xk k}(o:q∈j8 j i s): (U ((O k)⁻¹•(c5 (J j) q.1.1-J j)))^2 =aO ((O k)⁻¹*q.1.2):=by
 have a:=dw f;obtain⟨h,c,b⟩:=o.1;have e:h∈bw (J j) (1/4):=gr (f6 f).le c;have g:c5 (J j) q.1.1=h:=by rw[<-b,fI e]
 set y:E:=(O k)⁻¹•(h-J j);have m:h=J j+O k•y:=by simp[y,dW a.ne']
 have u:U y<3:=by
  rw[aT,aJ (bY.mpr a.le),el a,eK];simpa[bJ] using c
 have p:G j q.1.1=O k^2*(U y)^2:=by
  rw[<-b,m];exact er f j y (by linarith)
 have d:G j q.1.1<(1/(3*(k:R)))^2:=by
  rw[p];have t:O k*U y<3*O k:=by nlinarith
  have v:O k*U y<1/(3*(k:R)):=dJ t (ef f)
  calc
   O k^2*(U y)^2=(O k*U y)^2:=by ring
   _<(1/(3*(k:R)))^2:=eY v (by positivity) sr
 set w:R:=(O k)⁻¹*q.1.2;have r : |w| < 1:=by
  rw[cS,bx (fc.mpr a),el a,cz];exact o.2.1
 have n:=q.2;rw[Fk,jA f j _ d,p,pf _ (ae a).ne',show q.1.2=O k*w by simp[w,eW a.ne']] at n;have l:w^2+2*aP ((U y)^2)=1:=sc (ae a).ne' (by linarith);rw[g];exact (gL r).mp l
def b7{k:N}(e:10≤k)(j:A k)(i:S)(s:aq):ep k where
 c:={
  toFun:=jP k j i
  invFun:=fun u=>if g:u∈bP i then ⟨ax (bd j i s u),nW e j i s g⟩ else lP e
  source:=j8 j i s
  target:=bP i
  map_source':=fun q p=>by
   have a:=dw e;set u:=jP k j i q;set y:E:=(O k)⁻¹•(c5 (J j) q.1.1-J j);have o:u i=(O k)⁻¹*q.1.2:=by
    change (O k)⁻¹*(if i=i then _ else _)=_;simp
   have hw : |u i| < 1:=by
    rw[o,cS,bx (fc.mpr a),el a,cz];exact p.2.1
   refine⟨hw,?_⟩;have b:=nZ e p;rw[<-o,bC,b5 fY,<-eB _ _ (bQ i)] at b;have r:∑l∈ci.erase i,(U (y l))^2=aC i u:=cC rfl fun l n=>by
    have z:l≠i:=(ev.mp n).1;rw[an,ak];change ((O k)⁻¹*(c5 (J j) q.1.1 l-J j l))^2 =((O k)⁻¹*(if l=i then _ else _))^2;simp[z]
   have b2:0<(U (y i))^2:=by
    rw[an,ak];have z:c5 (J j) q.1.1 i-J j i≠0:=fun h=>by
     have:=p.2.2;simp[h] at this
    exact ic (sd (n0 a.ne') z)
   linarith
  map_target':=fun u g=>by
   have a:=dw e;simp only[bh g];have c0:U (wY i s u)<2:=bu (by rw[gi s g.2.le];linarith[(eO g.1).2]) (by norm_num);have v:J j+O k•wY i s u∈bw (J j) (3*O k):=by
    rw[dy,rA,aT,aJ a.le];nlinarith
   have f:J j+O k•wY i s u∈bw (J j) (1/4):=gr (f6 e).le v;refine⟨⟨_,v,by
   simp[ax,bd,cL]⟩,?_,?_⟩
   ·change |O k*u i| < O k
    rw[cS,bx a];nlinarith[g.1]
   ·simp only[ax,bd,cL,fI f]
    have bi:(J j+O k•wY i s u) i-J j i =O k*(a7 s * √(aO (u i)-aC i u)):=by
     simp[dd,dz,bo,wY]
    rw[bi,show a7 s*(O k*(a7 s * √(aO (u i)-aC i u))) =a7 s^2*O k * √(aO (u i)-aC i u) by ring,eM,bM];exact en a (fU.mpr (bZ.mpr g.2))
  left_inv':=fun q p=>by
   have a:=dw e;set u:=jP k j i q;have g:u∈bP i:=by
    set y:E:=(O k)⁻¹•(c5 (J j) q.1.1-J j);have o:u i=(O k)⁻¹*q.1.2:=by
     change (O k)⁻¹*(if i=i then _ else _)=_;simp
    refine⟨by rw[o,cS,bx (fc.mpr a),el a,cz];exact p.2.1,?_⟩;have b:=nZ e p;rw[<-o,bC,b5 fY,<-eB _ _ (bQ i)] at b;have r:∑l∈ci.erase i,(U (y l))^2=aC i u:=cC rfl fun l n=>by
     rw[an,ak];change ((O k)⁻¹*_)^2=((O k)⁻¹*(if l=i then _ else _))^2;simp[(ev.mp n).1]
    have b2:0<(U (y i))^2:=by
     rw[an,ak];exact ic (sd (n0 a.ne') (fun h=>by have hp:=p.2.2;have h0:c5 (J j) q.1.1 i-J j i=0:=h;rw[h0,dR] at hp;exact lD 0 hp))
    linarith
   simp only[bh g];apply Subtype.ext;refine Prod.ext ?_ ?_
   ·obtain⟨x',a3,x⟩:=p.1
    have b0:c5 (J j) q.1.1=x':=by
     rw[<-x,fI (gr (f6 e).le a3)]
    suffices J j+O k•wY i s u=c5 (J j) q.1.1 by
     simp only[ax,bd,cL];rw[this,b0,x]
    ext l
    by_cases n:l=i
    ·subst n
     set y:E:=(O k)⁻¹•(c5 (J j) q.1.1-J j);have o:u l=(O k)⁻¹*q.1.2:=by
      change (O k)⁻¹*(if l=l then _ else _)=_;simp
     have b:=nZ e p;rw[<-o,bC,b5 fY,<-eB _ _ (bQ l)] at b;have r:∑m∈ci.erase l,(U (y m))^2=aC l u:=cC rfl fun m hm=>by
      rw[an,ak];change ((O k)⁻¹*_)^2=((O k)⁻¹*(if m=l then _ else _))^2;simp[(ev.mp hm).1]
     have b1:y l^2=aO (u l)-aC l u:=by
      rw[an,ak] at b;linarith
     have a1 : √(aO (u l)-aC l u) = |y l|:=by
      rw[<-b1,hG]
     have a2:a7 s * |y l| = y l:=by
      have w:0<a7 s*y l:=by
       change 0<a7 s*((O k)⁻¹*(c5 (J j) q.1.1 l-J j l));have:a7 s*((O k)⁻¹*(c5 (J j) q.1.1 l-J j l)) =(O k)⁻¹*(a7 s*(c5 (J j) q.1.1 l-J j l)):=by ring
       rw[this];exact en (fc.mpr a) p.2.2
      cases s
      ·simp only[a7,eQ,↓reduceIte] at w ⊢
       rw[eI (by linarith)];ring
      ·simp only[a7,↓reduceIte] at w ⊢
       rw[bx (by linarith)];ring
     simp only[dd,dz,bo,wY,bV,↓reduceIte];rw[a1,a2];simp only[y,dz,dZ,bo];rw[eW a.ne'];ring
    ·simp only[dd,dz,bo,wY,bV,n,↓reduceIte,u,jP]
     rw[eW a.ne'];ring
   ·simp only[ax,bd,cX,u,jP,dz,bo,bV,↓reduceIte]
    exact eW a.ne' _
  right_inv':=fun u g=>by
   have a:=dw e;simp only[bh g];have c0:U (wY i s u)<2:=bu (by rw[gi s g.2.le];linarith[(eO g.1).2]) (by norm_num)
   have f:J j+O k•wY i s u∈bw (J j) (1/4):=gr (f6 e).le (by
    rw[dy,rA,aT,aJ a.le];nlinarith)
   ext l;simp only[jP,ax,bd,cL,cX,fI f];simp only[dz,bo,bV,dd]
   by_cases n:l=i
   . simp[n,kf a.ne']
   . simp[n,wY,kf a.ne']
  open_source:=th e j i s
  open_target:=gH i
  continuousOn_toFun:=by
   have ar:bw (J j) (3*O k)⊆bw (J j) (1/4):=gr (f6 e).le;have bf:aA (fun q:Xk k=>c5 (J j) q.1.1) (j8 j i s):=(nq (J j)).comp (cj.comp cy).continuousOn fun q p=>mH ar p.1;refine uM ((v0 (S) R).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun l=>?_)) (O k)⁻¹
   by_cases n:l=i
   ·simp only[n,↓reduceIte]
    exact (d6.comp cy).continuousOn
   ·simp only[n,↓reduceIte]
    exact ((ba 2 _ l).comp_continuousOn bf).sub cD
  continuousOn_invFun:=by
   rw[lw];refine oa ?_ _;have hc:aA (fun u=>ax (bd j i s u)) (bP i):=pt.comp_continuousOn (pp k j i s).continuousOn;refine (lw.mp hc).congr fun⟨u,g⟩=>?_;change ax (bd j i s u)=(if h:u∈bP i then (⟨ax (bd j i s u),nW e j i s h⟩:Xk k) else _).1
   rw[bh g]}
 l:=bd j i s
 d:=pp k j i s
 proj:=nX k i
 t:=nY k j i
 left_inv:=fun u _=>by
  have a:=(dw e).ne';ext l
  by_cases n:l=i
  ·subst n
   simp only[nX,nY,bd,cX,qI,qJ,qe,dd,r9,dz,bo,bV,↓reduceIte,dR,neg_zero,dU];exact kf (dw e).ne' _
  ·have ab:bT (bd j i s u) l=J j l+O k*u l:=by
    simp[bd,cL,wY,n]
   simp only[nX,nY,qI,qJ,qe,dd,r9,dz,bo,bV,n,↓reduceIte,ab];field_simp;ring
 s:=fun u g=>by
  change (if h:u∈bP i then (⟨ax (bd j i s u),nW e j i s h⟩:Xk k) else lP e).1=ax (bd j i s u);simp only[bh g]
lemma py{k:N}(w:10≤k)(q:Xk k): ∃m:ep k,q∈m.c.source:=by
 have h:=dw w
 by_cases hz:q.1.2≠0
 ·obtain⟨x₀,hx₀⟩:∃x₀:E,X x₀=q.1.1:=by
   choose t ht using fun i:S=>fz (q.1.1 i)
   exact⟨tL t,funext ht⟩
  let s:aq:=dD (q.1.2);refine⟨al w x₀ s,⟨x₀,dG (by norm_num),hx₀⟩,?_⟩;rcases fE hz with hn|u
  ·have:s=F:=fh (cF.mpr hn.le)
   simp[this,a7];linarith
  ·have:s=T:=fi u
   simp[this,a7,u]
 ·have a1:q.1.2=0:=Classical.not_not.mp hz
  have a3:=q.2;rw[Fk,a1] at a3;have o:b9 k q.1.1=1/2:=by
   have:2*O k^2*b9 k q.1.1=O k^2:=by linarith
   have:=sc (ae h).ne' (by linarith:O k^2*(2*b9 k q.1.1)=O k^2*1);linarith
  obtain⟨j,_,hjne⟩:∃j∈(ci:cs (A k)),aP (G j q.1.1/O k^2)≠0:=by
   by_contra e;push Not at e
   have:b9 k q.1.1=0:=cH e;linarith
  have b1:G j q.1.1<2*O k^2:=by
   by_contra b0
   exact hjne (cd ((ce (ae h)).mpr (ga b0)))
  have n:∀l:S,∃t:R,(t:a6)=q.1.1 l/\
   |t-J j l| = af (q.1.1 l) (J j l:a6):=by
   intro l;obtain⟨r,hr⟩:=fz (q.1.1 l-(J j l:a6));set d:=r-ch r;have a2:(d:a6)=q.1.1 l-(J j l:a6):=by
    rw[<-hr];change (d:a6)=(r:a6);rw[d8];exact⟨-ch r,by simp[d]⟩
   refine⟨J j l+d,?_,?_⟩
   ·change ((J j l+d:R):a6)=q.1.1 l
    rw[hD,a2,g2]
   ·rw[c']
    have h0:af (d:a6) ((0:R):a6) = |d|:=by
     simpa using cU (a:=d) (b:=0) (by simpa using fa r)
    rw[<-h0,a2,lg,g4,bJ]
  choose t ht using n
  let x:E:=tL t;have p:X x=q.1.1:=funext fun l=>(ht l).1;have y:(U (x-J j))^2=G j q.1.1:=by
   rw[bC,b5 fY,G];refine cC rfl fun l _=>?_;rw[an];change |t l-J j l| ^ 2=_;rw[(ht l).2]
  have v:x∈bw (J j) (3*O k):=by
   rw[dy,bJ];exact bu (by nlinarith[ae h]) (by positivity)
  have ab:0<G j q.1.1:=by
   by_contra ar
   have z:G j q.1.1=0:=fd (ga ar) fY
   have f:=jA w j q.1.1 (by
    rw[z];positivity [show (0:R)<k by exact_mod_cast (by omega:0<k)])
   rw[f,z,zero_div,j9 (by norm_num)] at o;linarith
  obtain⟨i,_,hi⟩:∃i∈(ci:cs (S)),x i-J j i≠0:=by
   by_contra e;push Not at e
   have:G j q.1.1=0:=by
    rw[<-y,bC,b5 fY];refine cH fun l _=>?_;rw[an];change |x l-J j l| ^ 2=0;rw[e l (bQ l)];simp
   linarith
  have g:c5 (J j) q.1.1=x:=by
   rw[<-p,fI (gr (f6 w).le v)]
  let s:aq:=dD (x i-J j i);refine⟨b7 w j i s,⟨x,v,p⟩,by
  rw[a1,gy];exact h,?_⟩;rw[g];rcases fE hi with hn|u
  . have:s=F:=fh (cF.mpr hn.le);simp[this,a7];linarith
  . have:s=T:=fi u;simp[this,a7,u]
def ca{k:N}(a:10≤k)(q:Xk k):ep k:=jc (py a q)
lemma ck{k:N}(a:10≤k)(q:Xk k):q∈(ca a q).c.source:=jd (py a q)
instance instChartedSpaceXk (k:N) [K k]:ln E (Xk k) where
 atlas:={e|∃a:ep k,a.c=e}
 chartAt q:=(ca o0 q).c
 mem_chart_source q:=ck o0 q
 chart_mem_atlas q:=⟨ca o0 q,rfl⟩
instance instHasGroupoidXk (k:N) [K k] : HasGroupoid (Xk k) (rt ∞ (M3)) where
 compatible:=by
  rintro e d ⟨a,rfl⟩ ⟨b,rfl⟩;rw[rt,mem_groupoid_of_pregroupoid];have f:fX R ∞ (⇑(M3)∘⇑(a.c.symm.trans b.c)∘⇑(M3).symm) (⇑(M3).symm ⁻¹' (a.c.symm.trans b.c).source∩fV ⇑(M3)):=by
   simpa using f5 a b
  have g:fX R ∞ (⇑(M3)∘⇑(a.c.symm.trans b.c).symm∘⇑(M3).symm) (⇑(M3).symm ⁻¹' (a.c.symm.trans b.c).target∩fV ⇑(M3)):=by
   simpa using f5 b a
  exact⟨f,g⟩
instance instIsManifoldXk (k:N) [K k]:oO (M3) ∞ (Xk k):=⟨⟩
def fK(a:E->E4)(u:E):E →L[R] E →L[R] R:=(((mY R (E:=E4)).comp (C R a u)).flip.comp (C R a u)).flip
lemma nL(a:E->E4)(u v w:E): fK a u v w=cv R (C R a u v) (C R a u w):=rfl
def ku(i j:S):E →L[R] E →L[R] R:=(EuclideanSpace.proj (𝕜:=R) i).smulRight (EuclideanSpace.proj (𝕜:=R) j)
lemma tQ(a:E->E4)(u:E): fK a u=∑i:S,∑j:S,cv R (C R a u (aU i (1:R))) (C R a u (aU j (1:R)))•ku i j:=by
 ext v w;have e:v=∑i:S,v i•aU i (1:R):=by
  ext l;simp[kX,oC]
 have d:w=∑j:S,w j•aU j (1:R):=by
  ext l;simp[kX,oC]
 simp only[nL,sum_apply,smul_apply,ku,uJ,bo]
 conv_lhs => rw[e,d]
 simp only[map_sum,km,sum_inner,inner_sum,ng,kq];rw[vi];refine cC rfl fun i _=>cC rfl fun j _=>?_;have b:EuclideanSpace.proj (𝕜:=R) i v=v i:=rfl;have c:EuclideanSpace.proj (𝕜:=R) j w=w j:=rfl;rw[b,c];ring
lemma sD{a:E->E4}{b:a9 E}(g:bW b)(l:fX R ∞ a b):fX R ∞ (fK a) b:=by
 have e:fK a=fun u=>∑i:S,∑j:S,cv R (C R a u (aU i (1:R))) (C R a u (aU j (1:R)))•ku i j:=funext (tQ a);rw[e];intro u h;have d:cw R ∞ (C R a) u:=(l.contDiffAt (wc g h)).fderiv_right (by simp);refine (kN fun i _=>kN fun j _=>?_).contDiffWithinAt;have f:cw R ∞ (fun x=>C R a x (aU i (1:R))) u:=(ContinuousLinearMap.apply R E4 (aU i (1:R))).contDiff.contDiffAt.comp u d;have k:cw R ∞ (fun x=>C R a x (aU j (1:R))) u:=(ContinuousLinearMap.apply R E4 (aU j (1:R))).contDiff.contDiffAt.comp u d
 have c:dB R ∞ (fun t:R=>t•ku i j):=let _:rp (E →L[R] R):=qk
  let _:rp (E →L[R] E →L[R] R):=qk;let _:NormedSpace R (E →L[R] E →L[R] R):=uK
  uE (F:=E →L[R] E →L[R] R) (n:=∞) ((ContinuousLinearMap.id R R).smulRight (ku i j))
 exact c.contDiffAt.comp u (f.inner R k)
def nP(k:N)[K k]: ContMDiffRiemannianMetric (M3) ∞ E (fun q:Xk k=>aS (M3) q):={
 inner:=fun q=>fK (ca o0 q).l ((ca o0 q).c q)
 symm:=fun q v w=>nd (C R (ca o0 q).l ((ca o0 q).c q) (w:E)) (C R (ca o0 q).l ((ca o0 q).c q) (v:E))
 pos:=fun q v j=>real_inner_self_pos.mpr fun h0=>j <| by
  have r:=nS (ca o0 q) ((ca o0 q).c.map_source (ck o0 q));have b0:C R (ca o0 q).l ((ca o0 q).c q) (v:E) =C R (ca o0 q).l ((ca o0 q).c q) 0:=by
   rw[i8];exact h0
  exact r b0
 isVonNBounded:=fun q=>by
  set a:=ca o0 q;set u:=a.c q;have hu:u∈a.c.target:=a.c.map_source (ck o0 q);have a2:dA a.l u:=(a.d.contDiffAt (a.c.open_target.mem_nhds hu)).differentiableAt (by simp);have ar:(fun v=>a.proj (a.l v)+a.t) =ᶠ[𝓝 u] id:=by
   filter_upwards[a.c.open_target.mem_nhds hu] with v j;exact a.left_inv v j
  have ab:a.proj.comp (C R a.l u)=ContinuousLinearMap.id R E:=by
   have n:=((a.proj.hasFDerivAt.comp u a2.hasFDerivAt).add_const a.t).fderiv;change C R (fun v=>a.proj (a.l v)+a.t) u=_ at n;rw[ar.fderiv_eq,rL] at n;exact n.symm
  have a1:{v:E|fK a.l u v v<1}⊆bw (0:E) (U a.proj+1):=by
   intro v j;change fK a.l u v v<1 at j;rw[nL,nf] at j;have hn:U (C R a.l u v)<1:=bu (by linarith) bN;have m:v=a.proj (C R a.l u v):=(congr($ab v)).symm;rw[dy,g4]
   calc
    (U v)=U (a.proj (C R a.l u v)):=ao iO m
    _≤U a.proj*U (C R a.l u v):=a.proj.le_opNorm _
    _≤U a.proj*1:=au hn.le (bn _)
    _<U a.proj+1:=by linarith
  exact (vT R E (U a.proj+1)).subset a1
 contMDiff:=fun b=>by
  set P₀:=ca o0 b;rw[contMDiffAt_totalSpace];refine⟨contMDiffAt_id,?_⟩;have a3:gu (M3) 𝓘(R,E →L[R] E →L[R] R) ∞ (fun q:Xk k=>fK P₀.l (P₀.c q)) b:=by
   have n:cw R ∞ (fK P₀.l) (P₀.c b):=(sD P₀.c.open_target P₀.d).contDiffAt (P₀.c.open_target.mem_nhds (P₀.c.map_source (ck o0 b)));have h2:gu (M3) 𝓘(R,E) ∞ (dV (M3) b) b:=contMDiffAt_extChartAt;exact n.contMDiffAt.comp b h2
  refine a3.congr_of_eventuallyEq ?_
  filter_upwards[P₀.c.open_source.mem_nhds (ck o0 b)] with q hq
  ext v w;set a:=ca o0 q;set i:=P₀.c q;have h:P₀.c.symm i=q:=P₀.c.left_inv hq;have p:i∈(P₀.c.symm.trans a.c).source:=⟨P₀.c.map_source hq,by simp only[ll,vU,h];exact ck o0 q⟩;have e:=j6 P₀ a p;rw[h] at e;have f:q∈(chartAt E b).source:=hq;have g:∀z:E,((jz E (aS (M3)) b).symmL R q z:E) =C R (P₀.c.symm.trans a.c) i z:=by
   intro z;rw[vZ f];simp only[tangentBundleCore_coordChange,fF,fW,g8]
   rfl
  have s:((jz (E →L[R] E →L[R] R) (fun x:Xk k=>aS (M3) x →L[R] aS (M3) x →L[R] R) b ⟨q,fK a.l (a.c q)⟩).2 v w) =cv R (C R a.l (a.c q) ((jz E (aS (M3)) b).symmL R q v:E)) (C R a.l (a.c q) ((jz E (aS (M3)) b).symmL R q w:E)):=by
   have o:q∈(jz (E →L[R] R) (fun x:Xk k=>aS (M3) x →L[R] R) b).baseSet:=by
    simp[f]
   have n:=rQ (𝕜₁:=R) (𝕜₂:=R) (σ:=RingHom.id R) (F₁:=E) (E₁:=aS (M3)) (F₂:=E →L[R] R) (E₂:=fun x:Xk k=>aS (M3) x →L[R] R) b ⟨q,(fK a.l (a.c q):aS (M3) q →L[R] aS (M3) q →L[R] R)⟩;have h2:∀(ℓ:aS (M3) q →L[R] R),(jz (E →L[R] R) (fun x:Xk k=>aS (M3) x →L[R] R) b).continuousLinearMapAt R q ℓ w =ℓ ((jz E (aS (M3)) b).symmL R q w):=by
    intro ℓ;rw[v',w1 _ o];have h3:=rQ (𝕜₁:=R) (𝕜₂:=R) (σ:=RingHom.id R) (F₁:=E) (E₁:=aS (M3)) (F₂:=R) (E₂:=Bundle.Trivial (Xk k) R) b ⟨q,ℓ⟩;simpa[qi] using congr($(ao fy h3) w)
   have y:=congr($(ao fy n) v);simp only[qi,ir] at y;exact congr($y w).trans (h2 _)
  rw[s,nL,g v,g w];have j:=congr($e v);have hw:=congr($e w);dsimp only[ir] at j hw
  rw[j,hw]}
instance instRiemannianBundleXk (k:N) [K k] : mg (fun q:Xk k=>aS (M3) q):=⟨(nP k).toRiemannianMetric⟩
instance instIsContMDiffRiemannianBundleXk (k:N) [K k] : oM (M3) ∞ E (fun q:Xk k=>aS (M3) q):=inferInstance
instance instIsContinuousRiemannianBundleXk (k:N) [K k] : oN E (fun q:Xk k=>aS (M3) q):=⟨(nP k).inner,(nP k).contMDiff.continuous,fun _ _ _=>rfl⟩
def ad(k:N):Type:=Xk k
instance (k:N):mO (ad k):=inferInstanceAs (mO (Xk k))
instance (k:N):T3Space (ad k):=inferInstanceAs (T3Space (Xk k))
instance (k:N):lp (ad k):=inferInstanceAs (lp (Xk k))
instance (k:N):rq (ad k):=inferInstanceAs (rq (Xk k))
instance (k:N) [K k]:ln E (ad k):=inferInstanceAs (ln E (Xk k))
instance (k:N) [K k]:oO (M3) ∞ (ad k):=inferInstanceAs (oO (M3) ∞ (Xk k))
instance (k:N) [K k]:mg (fun q:ad k=>aS (M3) q):=inferInstanceAs (mg (fun q:Xk k=>aS (M3) q))
instance (k:N) [K k] : oM (M3) ∞ E (fun q:ad k=>aS (M3) q):=inferInstanceAs (oM (M3) ∞ E (fun q:Xk k=>aS (M3) q))
instance (k:N) [K k] : oN E (fun q:ad k=>aS (M3) q):=inferInstanceAs (oN E (fun q:Xk k=>aS (M3) q))
instance (k:N) [K k]:jr (ad k):=uN (M3) (ad k)
instance (k:N) [K k]:IsRiemannianManifold (M3) (ad k):=⟨fun _ _=>rfl⟩
instance (k:N) [K k]:gx (ad k):=borel (ad k)
instance (k:N) [K k]:jq (ad k):=⟨rfl⟩
def H(d:N){a:Type*}[jr a][gx a][jq a]:bD a:=L (l4 (M:bD (cr R (bE d))) (dk (d:R):bD (cr R (bE d)))) •dk (d:R)
abbrev rM{X}[EMetricSpace X][MeasurableSpace X][BorelSpace X]:=@H 3 X _ _ _
def a8{a:Type*}[mO a][ln E a][mg (fun x:a=>aS (M3) x)](f:a->R)(x:a):R:=iS {t:R|∃v:aS (M3) x,U v≤1/\t = |show R from b8 (M3) M1 f x v|}
def su{b:Type*}[mO b][ln E b](c:a9 b):Prop:=bW c/\IsConnected c/\ ∀p∈gA c,∃a:a9 b,bW a/\p∈a/\ ∃ φ:b->R,bR (M3) M1 ∞ φ/\b8 (M3) M1 φ p≠0/\c∩a={x∈a|φ x<0}/\gA c∩a={x∈a|φ x=0}
lemma nN(d:N): (H d:bD (cr R (bE d)))=M:=by
 unfold H;rw[ml];exact (qS (M:bD (cr R (bE d))) (dk (d:R):bD (cr R (bE d)))).symm
lemma kI(d:N){e:Type*}[jr e][gx e][jq e]{j:cr R (bE d)->e}{b:a9 (cr R (bE d))}{a:R}(h:0≤a)(i:∀u∈b,∀v∈b,br (j u) (j v)≤L (a*af u v)): H d (j '' b)≤L (a^d)*M b:=by
 have n:gv a.toNNReal j b:=fun u m v l=>by
  rw[g7];have f:(a.toNNReal:V)=L a:=rfl;rw[f,<-aQ h];exact i u m v l
 have k:=n.hausdorffMeasure_image_le (d:=(d:R)) (fo d);rw[oh] at k;set c:=L (l4 (M:bD (cr R (bE d))) (dk (d:R):bD (cr R (bE d))));have g:((a.toNNReal:V)^d)=L (a^d):=by
  have f:(a.toNNReal:V)=L a:=rfl;rw[f,<-iu h]
 rw[<-nN d];simp only[H,gS,bo]
 calc
  c*dk (d:R) (j '' b) ≤ c*((a.toNNReal:V)^d*dk (d:R) b):=dh k c
  _=L (a^d)*(c*dk (d:R) b):=by
   rw[g];ring
lemma m6(d:N){e:Type*}[jr e][gx e][jq e]{f:cr R (bE d)->e}{b:a9 (cr R (bE d))}{a:R}(o:0<a)(k:∀u∈b,∀v∈b,L (a*af u v)≤br (f u) (f v)): L (a^d)*M b≤H d (f '' b):=by
 have p:InjOn f b:=fun u m v z a1=>by
  have h0:=k u m v z;rw[a1,oZ,sg,qn] at h0;exact rz.mp (by nlinarith[fr (x:=u) (y:=v)])
 classical
 let t:e->cr R (bE d):=fun q=>if h:∃u∈b,f u=q then jc h else 0;have g:∀u∈b,t (f u)=u:=fun u m=>by
  have n:∃w∈b,f w=f u:=⟨u,m,rfl⟩;simp only[t,bh n];exact p (jd n).1 m (jd n).2
 have l:gv (a⁻¹).toNNReal t (f '' b):=by
  rintro _ ⟨u,m,rfl⟩ _ ⟨v,z,rfl⟩;rw[g u m,g v z];have i:((a⁻¹).toNNReal:V)=L a⁻¹:=rfl
  by_cases j:br (f u) (f v)=⊤
  . rw[j,i,kO (kQ.mpr (fc.mpr o)).ne'];exact fD
  ·have h1:=k u m v z
   rw[g7,i,<-od j,<-aQ (bY.mpr o.le)];refine bB ?_;have h2:a*af u v≤wd (br (f u) (f v)):=(uU j).mp h1;rw[inv_mul_eq_div,le_div_iff₀' o];exact h2
 have s:b⊆t '' (f '' b):=fun u m=>⟨f u,ew f m,g u m⟩;have hh:dk (d:R) b ≤((a⁻¹).toNNReal:V)^d*dk (d:R) (f '' b):=by
  refine (bH s).trans ?_;simpa[oh] using l.hausdorffMeasure_image_le (d:=(d:R)) (fo d)
 have r:L (a^d)*((a⁻¹).toNNReal:V)^d=1:=by
  have i:((a⁻¹).toNNReal:V)=L a⁻¹:=rfl;rw[i,<-iu (bY.mpr o.le),<-aQ (fu o d).le,<-aV,kn o.ne',ph,ob]
 set c:=L (l4 (M:bD (cr R (bE d))) (dk (d:R):bD (cr R (bE d))));rw[<-nN d];simp only[H,gS,bo]
 calc
  L (a^d)*(c*dk (d:R) b) ≤ L (a^d)*(c*(((a⁻¹).toNNReal:V)^d *dk (d:R) (f '' b))):=dh (dh hh c) _
  _=(L (a^d)*((a⁻¹).toNNReal:V)^d) *(c*dk (d:R) (f '' b)):=by ring
  _=c*dk (d:R) (f '' b):=by rw[r,bM]
lemma nO{b:Type*}[jr b][gx b][jq b]{i:E->b}{c:a9 E}(f:∀u∈c,∀v∈c,br (i u) (i v)=br u v){d:a9 E}(e:d⊆c): rM (i '' d)=M d:=by
 refine fd ?_ ?_
 . simpa using kI 3 bN (fun u h v g=>by rw[f u (e h) v (e g),bM,g7])
 . simpa using m6 3 (a:=1) ie (fun u h v g=>by rw[f u (e h) v (e g),bM,g7])
lemma nH{g:Type*}[jr g][gx g][jq g]{e:E->g}{c:a9 E}(m:aM c)(s:aA e c){a b:R}(ha:0<a)(ab:a≤b)(p:∀u∈c,∀v∈c,L (a*af u v)≤br (e u) (e v))(a1:∀u∈c,∀v∈c,br (e u) (e v)≤L (b*af u v))(_:aM (e '' c)){d:g->V}(ar:aj d): L (a^3)*(∫⁻u in c,d (e u))≤∫⁻q in e '' c,d q∂rM/\ ∫⁻q in e '' c,d q∂rM≤L (b^3)*(∫⁻u in c,d (e u)):=by
 have a3:0≤b:=b3 ha.le ab;have b0:InjOn e c:=fun u w v r a2=>by
  have h0:=p u w v r;rw[a2,oZ,sg,qn] at h0;exact rz.mp (by nlinarith[fr (x:=u) (y:=v)])
 have n:eF e (vR c):=s.aemeasurable m;have j:L (a^3)•fP e (vR c) ≤(rM).restrict (e '' c):=by
  refine mv.mpr fun f t=>?_;rw[gS,bo,gR n t,jj m,jk t];have i:e '' (e ⁻¹' f∩c)=f∩e '' c:=by
   ext q;constructor
   . rintro⟨u,⟨o,h⟩,rfl⟩;exact⟨o,ew e h⟩
   . rintro⟨l,u,h,rfl⟩;exact⟨u,⟨l,h⟩,rfl⟩
  rw[<-i];exact m6 3 ha (fun u w v r=>p u w.2 v r.2)
 have k:(rM).restrict (e '' c) ≤L (b^3)•fP e (vR c):=by
  refine mv.mpr fun f t=>?_;rw[gS,bo,gR n t,jj m,jk t];have i:e '' (e ⁻¹' f∩c)=f∩e '' c:=by
   ext q;constructor
   . rintro⟨u,⟨o,h⟩,rfl⟩;exact⟨o,ew e h⟩
   . rintro⟨l,u,h,rfl⟩;exact⟨u,⟨l,h⟩,rfl⟩
  rw[<-i];exact kI 3 a3 (fun u w v r=>a1 u w.2 v r.2)
 rw[<-oq ar.aemeasurable n];refine⟨?_,?_⟩
 ·calc
   L (a^3)*∫⁻q,d q∂fP e (vR c) = ∫⁻q,d q∂(L (a^3)•fP e (vR c)):=by
    rw[la,bo]
   _≤∫⁻q in e '' c,d q∂rM:=my j bz
 ·calc
   ∫⁻q in e '' c,d q∂rM ≤ ∫⁻q,d q∂(L (b^3)•fP e (vR c)):=my k bz
   _=L (b^3)*∫⁻q,d q∂fP e (vR c):=by
    rw[la,bo]
def aD{k:N}(q:Xk k):ad k:=q
def av{k:N}(q:ad k):Xk k:=q
lemma il{k:N}[K k](q:ad k)(v:aS (M3) q): U v=U (C R (ca o0 (av q)).l ((ca o0 (av q)).c (av q)) (v:E)):=by
 have b:(U v)^2=cv R v v:=(nf v).symm;have a:cv R v v =(U (C R (ca o0 (av q)).l ((ca o0 (av q)).c (av q)) (v:E)))^2:=by
  rw[<-nf];rfl
 exact (eZ (bn _) (bn _)).mp (b.trans a)
lemma dt{k:N}[K k](a:ep k){u:E}(e:u∈a.c.target): gu (M3) (M3) ∞ (fun v:E=>aD (a.c.symm v)) u:=by
 set q:ad k:=aD (a.c.symm u);set P₀:=ca o0 (av q);rw[oS];refine⟨(a.c.symm.continuousOn.continuousAt (a.c.open_target.mem_nhds e)),?_⟩;have b:u∈(a.c.symm.trans P₀.c).source:=⟨e,ck o0 (av q)⟩;have d:cw R ∞ (a.c.symm.trans P₀.c) u:=(f5 a P₀).contDiffAt ((a.c.symm.trans P₀.c).open_source.mem_nhds b);exact d.contDiffWithinAt
lemma pW{k:N}[K k](a:ep k){c:R->E}{t:R}(j:dA c t)(m:c t∈a.c.target): U (b8 M1 (M3) (fun s:R=>aD (a.c.symm (c s))) t (1:aS M1 t)) =U (C R a.l (c t) (aN c t)):=by
 set e:R->ad k:=fun s=>aD (a.c.symm (c s));set q:ad k:=e t;set P₀:=ca o0 (av q);have b:c t∈(a.c.symm.trans P₀.c).source:=⟨m,ck o0 (av q)⟩;have g:dA (a.c.symm.trans P₀.c) (c t):=((f5 a P₀).contDiffAt ((a.c.symm.trans P₀.c).open_source.mem_nhds b)).differentiableAt (by simp);have d:ex M1 (M3) e t:=by
  have i:ex (M3) (M3) (fun v=>aD (a.c.symm v)) (c t):=(dt a m).mdifferentiableAt (by simp);have u:ex M1 (M3) c t:=j.mdifferentiableAt;exact i.comp t u
 change (U (b8 M1 (M3) e t (1:aS M1 t)))=_;rw[il q (b8 M1 (M3) e t (1:aS M1 t))];have o:(b8 M1 (M3) e t (1:aS M1 t):E) =C R (a.c.symm.trans P₀.c) (c t) (aN c t):=by
  have r:(b8 M1 (M3) e t (1:aS M1 t):E) =C R (⇑(a.c.symm.trans P₀.c)∘c) t 1:=by
   have p:b8 M1 (M3) e t = i5 R (eb M1 (M3) t e) (fV M1) (dV M1 t t):=cu d;have i:=ao (fun h:aS M1 t →L[R] aS (M3) q=>(h 1:E)) p;have f : ⇑(iC R)=id:=rfl;simp only[eb,dV,fS,fT,fF,gc,fW,g8,js,jm,f,gn,gm] at i;exact i
  rw[r,iJ t g j,ir];rfl
 have i:C R P₀.l (P₀.c (av q)) (b8 M1 (M3) e t 1) =C R P₀.l (P₀.c (av q)) (C R (a.c.symm.trans P₀.c) (c t) (aN c t)):=ao (C R P₀.l (P₀.c (av q))) o;rw[i];have n:=j6 a P₀ b;exact ao iO (congr($n (aN c t)))
lemma pV{k:N}[K k](b:ep k){e:R->ad k}{c:R->E}{t:R}(n:dA c t)(j:c t∈b.c.target)(h:e =ᶠ[𝓝 t] fun o=>aD (b.c.symm (c o))): U (b8 M1 (M3) e t 1)=U (C R b.l (c t) (aN c t)):=by
 let f:R->ad k:=fun o=>aD (b.c.symm (c o));have m:e t=f t:=h.self_of_nhds;have d:ex M1 (M3) f t:=((dt b j).mdifferentiableAt (by simp)).comp t n.mdifferentiableAt;have g:ex M1 (M3) e t:=d.congr_of_eventuallyEq h;have p:(b8 M1 (M3) e t 1:E)=(b8 M1 (M3) f t 1:E):=by
  have w:b8 M1 (M3) e t = i5 R (eb M1 (M3) t e) (fV M1) (dV M1 t t):=cu g;have x:b8 M1 (M3) f t = i5 R (eb M1 (M3) t f) (fV M1) (dV M1 t t):=cu d;have r:C R (chartAt E (e t)∘e) t=C R (chartAt E (f t)∘f) t:=by
   rw[m];exact (h.fun_comp (chartAt E (f t))).fderiv_eq
  have i : ⇑(iC R)=id:=rfl;have s:=ao (fun a:aS M1 t →L[R] aS (M3) (e t)=>(a 1:E)) w;have u:=ao (fun a:aS M1 t →L[R] aS (M3) (f t)=>(a 1:E)) x;simp only[eb,dV,fS,fT,fF,gc,fW,g8,js,jm,i,gn,gm] at s u;exact s.trans ((ao (fun a:R →L[R] E=>a 1) r).trans u.symm)
 rw[<-pW b n j,il,il];let a:ad k->E->R:=fun q v=>U (C R (ca o0 (av q)).l ((ca o0 (av q)).c (av q)) v);change a (e t) (b8 M1 (M3) e t 1:E)=a (f t) (b8 M1 (M3) f t 1:E);rw[p,m]
lemma ns{k:N}[K k](a:ep k){f:a9 E}(n:fZ R f)(i:f⊆a.c.target){b:R}(_hb:0≤b)(j:∀u∈f,U (C R a.l u)≤b){d e:E}(q:d∈f)(s:e∈f): br (aD (a.c.symm d)) (aD (a.c.symm e)) ≤L (b*af d e):=by
 let c:R->E:=fun t=>(1-t)•d+t•e;have h:∀t∈Y (0:R) 1,c t∈f:=fun t r=>by
  simpa[c] using n q s (iT.mpr r.2) r.1 (by ring)
 have g:dB R ∞ c:=((dH.sub g3).smul dH).add (g3.smul dH);let p:R->ad k:=fun t=>aD (a.c.symm (c t));have o:oL M1 (M3) 1 p (Y 0 1):=fun t r=>by
  have h1:gu (M3) (M3) 1 (fun v=>aD (a.c.symm v)) (c t):=(dt a (i (h t r))).of_le (by simp);have h2:gu M1 (M3) 1 c t:=(g.of_le (by simp):dB R 1 c).contDiffAt.contMDiffAt;exact (h1.comp t h2).contMDiffWithinAt
 have x:p 0=aD (a.c.symm d):=by simp[p,c]
 have y:p 1=aD (a.c.symm e):=by simp[p,c]
 have z:br (aD (a.c.symm d)) (aD (a.c.symm e)) ≤gQ (M3) p 0 1:=Manifold.riemannianEDist_le_pathELength o x y bN;refine z.trans ?_;rw[Manifold.pathELength_eq_lintegral_mfderiv_Icc]
 calc
  ∫⁻t in Y (0:R) 1,‖b8 M1 (M3) p t 1‖ₑ ≤ ∫⁻_t in Y (0:R) 1,L (b*af d e):=by
   refine e9 ap fun t r=>?_;rw[<-jy];have w:=pW a (g.contDiffAt.differentiableAt (by simp)) (i (h t r));change (U (b8 M1 (M3) p t 1))=_ at w;rw[w];refine bB ?_;have m:aN c t=e-d:=by
    have hd:bg c ((-1:R)•d+(1:R)•e) t:=(((d' t).const_sub 1).smul_const d).add ((d' t).smul_const e);rw[hd.deriv];simp[so,hY]
   rw[m,bJ,lI];exact ((C R a.l (c t)).le_opNorm _).trans (c8 (j (c t) (h t r)) (bn _))
  _=L (b*af d e):=by simp[f9]
def bv(b a:ad k):R:= √((∑i:S,af (b.1.1 i) (a.1.1 i)^2)+(b.1.2-a.1.2)^2)
lemma fv(b a:ad k):0≤bv b a:=lk _
lemma uf(d c e:ad k): bv d e≤bv d c+bv c e:=by
 let a:E4:=t4 ![af (d.1.1 0) (c.1.1 0),af (d.1.1 1) (c.1.1 1),af (d.1.1 2) (c.1.1 2),|d.1.2-c.1.2|];let b:E4:=t4 ![af (c.1.1 0) (e.1.1 0),af (c.1.1 1) (e.1.1 1),af (c.1.1 2) (e.1.1 2),|c.1.2-e.1.2|];have h:U a=bv d c:=by
  simp[a,bv,bC,cR,kR]
 have l:U b=bv c e:=by
  simp[b,bv,bC,cR,kR]
 have f:bv d e≤U (a+b):=by
  rw[bv,bC];refine lj ?_;simp only[cR,kR,a,b,dd,bV,an,ak];have i:=jt (d.1.1 0) (c.1.1 0) (e.1.1 0);have j:=jt (d.1.1 1) (c.1.1 1) (e.1.1 1);have t2:=jt (d.1.1 2) (c.1.1 2) (e.1.1 2);have g:=mQ d.1.2 c.1.2 e.1.2;have m:af (d.1.1 0) (e.1.1 0)^2≤(af (d.1.1 0) (c.1.1 0)+af (c.1.1 0) (e.1.1 0))^2:=aK fr i 2;have n:af (d.1.1 1) (e.1.1 1)^2≤(af (d.1.1 1) (c.1.1 1)+af (c.1.1 1) (e.1.1 1))^2:=aK fr j 2;have p:af (d.1.1 2) (e.1.1 2)^2≤(af (d.1.1 2) (c.1.1 2)+af (c.1.1 2) (e.1.1 2))^2:=aK fr t2 2;have o:(d.1.2-e.1.2)^2≤(|d.1.2-c.1.2| + |c.1.2-e.1.2|)^2:=by
   rw[<-ak (d.1.2-e.1.2)];exact aK (bX _) g 2
  simp only[fm,fw,gp];linarith
 rw[<-h,<-l];exact f.trans (iP a b)
lemma jC(x y:R):af (x:a6) (y:a6)≤|x-y|:=by
 by_cases h : |x-y|≤1/2
 . exact (cU h).le
 ·set n:Z:=ch (x-y)
  have b : |(x-n)-y|≤1/2:=by
   have:(x-(n:R))-y=(x-y)-ch (x-y):=by dsimp[n];ring
   rw[this];exact fa _
  have a:((x-(n:R):R):a6)=(x:a6):=(d8 _ _).mpr ⟨-n,by push_cast;ring⟩;rw[<-a,cU b];linarith
lemma ue{k:N}{c d:ad k}{b a:E4}(j:ax b=c.1)(l:ax a=d.1): bv c d≤U (b-a):=by
 rw[bv,bC];refine lj ?_;have e:X (bT b)=c.1.1/\cB b=c.1.2:=Prod.mk.inj j;have f:X (bT a)=d.1.1/\cB a=d.1.2:=Prod.mk.inj l;rw[<-e.1,<-f.1,<-e.2,<-f.2,cR,kR];simp only[an,ak,dZ,X,bT,cB,B,bV];have h:af (b 0:a6) (a 0:a6)^2≤(b 0-a 0)^2:=by
  rw[<-ak (b 0-a 0)];exact aK fr (jC _ _) 2
 have i:af (b 1:a6) (a 1:a6)^2≤(b 1-a 1)^2:=by
  rw[<-ak (b 1-a 1)];exact aK fr (jC _ _) 2
 have g:af (b 2:a6) (a 2:a6)^2≤(b 2-a 2)^2:=by
  rw[<-ak (b 2-a 2)];exact aK fr (jC _ _) 2
 dsimp at h i g ⊢;linarith
lemma j5{k:N}[K k](bi cn:ad k): L (bv bi cn)≤br bi cn:=by
 refine rY fun r hr=>?_
 by_cases df:r=⊤
 . rw[df];exact fD
 obtain⟨i,f',f3,ab,dm⟩:=Manifold.exists_lt_of_riemannianEDist_lt hr
 have f2:∀t∈Y (0:R) 1,∃ δ>0,∀s∈Y (0:R) 1,
  |s-t| < δ->av (i s)∈(ca o0 (av (i t))).c.source:=by
  intro t ht;set f:=ca o0 (av (i t));have d1:hW (fun s=>av (i s)) (Y 0 1) t:=(ab t ht).continuousWithinAt;obtain⟨δ,bf,h⟩:=Metric.mem_nhdsWithin_iff.mp (d1.eventually (f.c.open_source.mem_nhds (ck o0 _)));exact⟨δ,bf,fun s j h6=>h ⟨dy.mpr (by rwa[mE]),j⟩⟩
 have dn:∃e:N,0<e/\∀m<e,∃f:ep k, ∀s∈Y ((m:R)/e) (((m:R)+1)/e),av (i s)∈f.c.source:=by
  choose δ bf hmem using fun t:Y (0:R) 1=>f2 t.1 t.2
  obtain⟨z,hF⟩:=dI.elim_finite_subcover (fun t:Y (0:R) 1=>bw t.1 (δ t/2)) (fun _=>ei) (fun s j=>c2.mpr ⟨⟨s,j⟩,dG (i6 (bf ⟨s,j⟩))⟩);have c1:z.Nonempty:=by
   have:=hF (⟨bz,bN⟩:(0:R)∈Y 0 1);simp only[c2] at this;obtain⟨t,ht,_⟩:=this;exact⟨t,ht⟩
  let p:R:=z.inf' c1 fun t=>δ t/2;have w:0<p:=(ol c1).mpr fun t _=>i6 (bf t);obtain⟨e,hN⟩:=p4 (1/p);have n:0<e:=Nat.pos_of_ne_zero fun h0=>by
   simp[h0] at hN;linarith[sk.mpr w]
  refine⟨e,n,fun m hm=>?_⟩;have y:((m:R)/e)∈Y (0:R) 1:=⟨by positivity,(g6 (f8.mpr n)).mpr (by exact_mod_cast hm.le)⟩;have hc:=hF y;simp only[c2] at hc;obtain⟨t,gP,g0⟩:=hc;refine⟨ca o0 (av (i t.1)),fun s j=>hmem t s ?_ ?_⟩
  ·refine⟨b3 y.1 j.1,b3 j.2 ?_⟩
   rw[g6 (f8.mpr n)];exact_mod_cast hm
  ·have gf:1/(e:R)<p:=by
    rw[lJ] at hN ⊢;exact inv_lt_of_inv_lt₀ w hN
   have h4:p≤δ t/2:=ok _ gP;have h7 : |s-(m:R)/e|≤1/(e:R):=by
    rw[dP (by linarith[j.1])];have:((m:R)+1)/e-(m:R)/e=1/(e:R):=by ring
    linarith[j.2]
   rw[dy,mE] at g0;have:=mQ s ((m:R)/e) t.1;linarith
 obtain⟨e,n,dp⟩:=dn;have ar:(0:R)<e:=f8.mpr n;have a2:∀m<e,L (bv (i ((m:R)/e)) (i (((m:R)+1)/e))) ≤gQ (M3) i ((m:R)/e) (((m:R)+1)/e):=by
  intro m hm;obtain⟨f,q⟩:=dp m hm;set a:R:=(m:R)/e;set b:R:=((m:R)+1)/e;have u:a<b:=by dsimp[a,b];rw[div_lt_div_iff_of_pos_right ar];linarith
  have x:Y a b⊆Y 0 1:=fun s j=>⟨b3 (by positivity) j.1,b3 j.2 ((g6 ar).mpr (by exact_mod_cast hm))⟩;let c:R->E:=fun s=>f.c (av (i s));let g:R->E4:=fun s=>f.l (c s);have c3:fX R 1 c (Y a b):=by
   intro s j;have cV:ContMDiffWithinAt M1 (M3) 1 i (Y a b) s:=(ab s (x j)).mono x;set P₀:=ca o0 (av (i s));have b1:ContDiffWithinAt R 1 (fun t=>P₀.c (av (i t))) (Y a b) s:=(contMDiffWithinAt_iff.mp cV).2.mono fun _ hx=>⟨hx,mem_range_self _⟩
   have b0:P₀.c (av (i s))∈(P₀.c.symm.trans f.c).source:=⟨P₀.c.map_source (ck o0 _),by
    show P₀.c.symm (P₀.c (av (i s)))∈f.c.source
    rw[P₀.c.left_inv (ck o0 _)];exact q s j⟩
   have h3:cw R 1 (P₀.c.symm.trans f.c) (P₀.c (av (i s))):=((f5 P₀ f).contDiffAt ((P₀.c.symm.trans f.c).open_source.mem_nhds b0)).of_le (by simp);refine (h3.comp_contDiffWithinAt s b1).congr_of_eventuallyEq ?_ (by simp[c,P₀.c.left_inv (ck o0 _)])
   filter_upwards[cV.continuousWithinAt.eventually (P₀.c.open_source.mem_nhds (ck o0 _))] with t ht
   exact (ao f.c (P₀.c.left_inv ht)).symm
  have a1:fX R 1 g (Y a b):=fun s j=>((f.d.contDiffAt (f.c.open_target.mem_nhds (f.c.map_source (q s j)))).of_le (k6.mpr fD)).comp_contDiffWithinAt s (c3 s j);have b2:∀s∈aw a b,U (aN g s)=U (b8 M1 (M3) i s 1):=fun s j=>by
   have d0:s∈Y a b:=bl j;have f1:dA c s:=((c3 s d0).differentiableWithinAt cG).differentiableAt (k7 j.1 j.2);have gw:bg g (C R f.l (c s) (aN c s)) s:=((f.d.contDiffAt (f.c.open_target.mem_nhds (f.c.map_source (q s d0)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s f1.hasDerivAt;have h2:(fun t=>aD (f.c.symm (c t))) =ᶠ[𝓝 s] i:=by
    filter_upwards[k7 j.1 j.2] with t ht
    exact f.c.left_inv (q t ht)
   rw[gw.deriv];exact (pV f f1 (f.c.map_source (q s d0)) h2.symm).symm
  have o:aA (derivWithin g (Y a b)) (Y a b):=a1.continuousOn_derivWithin (uniqueDiffOn_Icc u) bz;have e2:U (g b-g a)≤∫s in aw a b,U (aN g s):=by
   have d3:U (∫s in a..b,aN g s)≤∫s in a..b,U (aN g s):=intervalIntegral.norm_integral_le_integral_norm u.le
   have h1:∫s in a..b,aN g s=g b-g a:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le u.le a1.continuousOn (fun s j=>(((a1 s (bl j)).differentiableWithinAt cG).differentiableAt (k7 j.1 j.2)).hasDerivAt) (by
    rw[intervalIntegrable_iff_integrableOn_Ioo_of_le u.le]
    exact ((iK o dI).mono_set bl).congr_fun (fun s j=>rx (k7 j.1 j.2)) gb)
   rw[h1,intervalIntegral.integral_of_le u.le,integral_Ioc_eq_integral_Ioo] at d3;exact d3
  have a3:ah (fun s=>U (aN g s)) (aw a b):=((o.norm.integrableOn_compact dI).mono_set bl).congr_fun (fun s j=>ao iO (rx (k7 j.1 j.2))) gb;have e1:bv (i a) (i b)≤U (g b-g a):=by
   rw[lI];refine ue ?_ ?_
   . rw[<-f.s (c a) (f.c.map_source (q a ⟨bz,u.le⟩)),f.c.left_inv (q a ⟨bz,u.le⟩)];rfl
   . rw[<-f.s (c b) (f.c.map_source (q b ⟨u.le,bz⟩)),f.c.left_inv (q b ⟨u.le,bz⟩)];rfl
  rw[Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  calc
   L (bv (i a) (i b)) ≤ L (∫s in aw a b,U (aN g s)):=bB (e1.trans e2)
   _=∫⁻s in aw a b,L (U (aN g s)):=cP a3 (be _ fun _=>bn _)
   _=∫⁻s in aw a b,‖b8 M1 (M3) i s 1‖ₑ:=dc gb fun s j=>by
    rw[b2 s j,jy]
 have d2:∀v≤e,L (bv (i 0) (i ((v:R)/e))) ≤gQ (M3) i 0 ((v:R)/e):=by
  intro v gK
  induction v with
  | zero => simp[bv]
  | succ m ih =>
   have hm:m<e:=Nat.lt_of_succ_le gK
   calc
    L (bv (i 0) (i (((m+1:N):R)/e))) ≤ L (bv (i 0) (i ((m:R)/e)) +bv (i ((m:R)/e)) (i (((m:R)+1)/e))):=by
     push_cast;exact bB (uf _ _ _)
    _=L (bv (i 0) (i ((m:R)/e))) +L (bv (i ((m:R)/e)) (i (((m:R)+1)/e))):=e7 (fv _ _) (fv _ _)
    _≤gQ (M3) i 0 ((m:R)/e) +gQ (M3) i ((m:R)/e) (((m:R)+1)/e):=cx (ih hm.le) (a2 m hm)
    _=gQ (M3) i 0 (((m+1:N):R)/e):=by
     push_cast;exact Manifold.pathELength_add (by positivity) (by rw[rD ar];linarith)
 have c0:=d2 e bz;rw[div_self ar.ne',f',f3] at c0;exact (c0.trans dm.le)
lemma j7{y:R}(z:aS M1 y):
 |show R from z| = U z:=by
 rw[norm_eq_sqrt_real_inner];exact (Real.sqrt_mul_self_eq_abs (z:R)).symm
lemma lZ{k:N}[K k](f:ad k->R)(q:ad k): 0≤a8 f q:=by
 set a:=b8 (M3) M1 f q;have c:mL {t:R|∃v:aS (M3) q,U v≤1/\t = |show R from a v|}:=by
  refine⟨U a,?_⟩;rintro _ ⟨v,d,rfl⟩
  calc
   |show R from a v| = U (a v):=j7 (a v)
   _≤U a*U v:=a.le_opNorm v
   _≤U a*1:=au d (bn a)
   _=U a:=cz _
 exact le_csSup_of_le c (b:=0) ⟨0,by simp,by rw[i8];exact gy.symm⟩ bz
lemma nt{k:N}[K k](a:ep k){f:ad k->R}(hf:bR (M3) M1 1 f){u:E}(hu:u∈a.c.target){b:R}(hb:0≤b)(g:U (C R a.l u)≤b): U (C R (fun v:E=>f (aD (a.c.symm v))) u) ≤b*a8 f (aD (a.c.symm u)):=by
 set q:ad k:=aD (a.c.symm u);set P₀:=ca o0 (av q);set d:=b8 (M3) M1 f q;have y:mL {t:R|∃v:aS (M3) q,U v≤1/\t = |show R from d v|}:=by
  refine⟨U d,?_⟩;rintro _ ⟨v,hv,rfl⟩
  calc
   |show R from d v| = U (d v):=j7 (d v)
   _≤U d*U v:=d.le_opNorm v
   _≤U d*1:=au hv (bn d)
   _=U d:=cz _
 refine mh _ (aI hb (lZ f q)) fun w=>?_;have h:u∈(a.c.symm.trans P₀.c).source:=⟨hu,ck o0 (av q)⟩;set vE:E:=C R (a.c.symm.trans P₀.c) u w;let v:aS (M3) q:=vE;have b2:U v=U (C R a.l u w):=by
  rw[il q v];have ab:=j6 a P₀ h;exact ao iO (congr($ab w))
 have a1:C R (fun z:E=>f (aD (a.c.symm z))) u w=(d v:R):=by
  have j:ex (M3) M1 f q:=(hf q).mdifferentiableAt cG;have e:ex (M3) (M3) (fun z=>aD (a.c.symm z)) u:=(dt a hu).mdifferentiableAt (by simp);have ar:=lF u j e;have b1:b8 (M3) (M3) (fun z=>aD (a.c.symm z)) u w=v:=by
   have hm:b8 (M3) (M3) (fun z=>aD (a.c.symm z)) u = i5 R (eb (M3) (M3) u (fun z=>aD (a.c.symm z))) (fV (M3)) (dV (M3) u u):=cu e;rw[hm];simp only[eb,dV,fS,fT,fF,gc,fW,g8,gn,gm]
   rfl
  have p:C R (fun z:E=>f (aD (a.c.symm z))) u w =(show R from b8 (M3) M1 (f∘fun z=>aD (a.c.symm z)) u w):=by
   have hm:b8 (M3) M1 (f∘fun z=>aD (a.c.symm z)) u = i5 R (eb (M3) M1 u (f∘fun z=>aD (a.c.symm z))) (fV (M3)) (dV (M3) u u):=cu (j.comp u e);rw[hm];simp only[eb,dV,fS,fT,fF,gc,fW,g8,gn,gm]
   rfl
  have x:(show R from (b8 (M3) M1 (f∘fun z=>aD (a.c.symm z)) u) w) =(d v:R):=by
   have hc:=ao (fun m:aS (M3) u →L[R] aS M1 (f q)=>(m w:R)) ar;have hr:(show R from (b8 (M3) M1 f q) ((b8 (M3) (M3) (fun z=>aD (a.c.symm z)) u) w)) =(d v:R):=ao (fun t:aS (M3) q=>(d t:R)) b1;exact hc.trans hr
  exact p.trans x
 rw[an,a1];have a2 : |show R from d v|≤a8 f q*U v:=by
  by_cases i:U v=0
  ·have r:v=0:=sh.mp i
   have a3:d v=0:=by rw[r,i8]
   have b0 : |show R from d v| = 0:=by rw[a3];exact gy
   rw[i,dR,b0]
  ·have s:0<U v:=dr (bn _) (Ne.symm i)
   have n:U ((U v)⁻¹•v)≤1:=by rw[aT,norm_inv,norm_norm,lB i]
   have o:U (d ((U v)⁻¹•v))≤a8 f q:=(j7 _).symm.trans_le (ki y ⟨(U v)⁻¹•v,n,rfl⟩);rw[km,aT,aJ (bY.mpr s.le),kg s,eK] at o;rwa[j7]
 calc
  |show R from d v|≤a8 f q*U v:=a2
  _=a8 f q*U (C R a.l u w):=by rw[b2]
  _≤a8 f q*(b*U w):=au (((C R a.l u).le_opNorm w).trans (c8 g (bn w))) (lZ f q)
  _=b*a8 f q*U w:=by ring
lemma t5{k:N}[K k](a:ep k){f:ad k->R}(hf:bR (M3) M1 1 f){u:E}(y:u∈a.c.target)(o:∀w:E,U (C R a.l u w)=U w): a8 f (aD (a.c.symm u)) =U (C R (fun v:E=>f (aD (a.c.symm v))) u):=by
 set q:ad k:=aD (a.c.symm u);set P₀:=ca o0 (av q);refine fd ?_ ?_
 ·set g:=fun v:E=>f (aD (a.c.symm v))
  refine lx ⟨0,⟨0,by simp,by
  rw[i8];exact gy.symm⟩⟩ ?_;rintro _ ⟨v,hv,rfl⟩;have ar:av q∈a.c.source:=a.c.map_target y
  have d:P₀.c (av q)∈(P₀.c.symm.trans a.c).source:=⟨P₀.c.map_source (ck o0 _),by
   show P₀.c.symm (P₀.c (av q))∈a.c.source
   rw[P₀.c.left_inv (ck o0 _)];exact ar⟩
  set w:E:=C R (P₀.c.symm.trans a.c) (P₀.c (av q)) (v:E);have h1:a.c (P₀.c.symm (P₀.c (av q)))=u:=by
   rw[P₀.c.left_inv (ck o0 _)];exact a.c.right_inv y
  have bf:U w≤1:=by
   have b1:=j6 P₀ a d;have h2:U (C R a.l (a.c (P₀.c.symm (P₀.c (av q)))) w) =U (C R P₀.l (P₀.c (av q)) (v:E)):=ao iO (congr($b1 (v:E)));rw[h1,o w,<-il q v] at h2;linarith
  have n:ex (M3) M1 f q:=(hf q).mdifferentiableAt cG;have i:ex (M3) (M3) (fun z=>aD (a.c.symm z)) u:=(dt a y).mdifferentiableAt (by simp);have ab:b8 (M3) (M3) (fun z=>aD (a.c.symm z)) u w=v:=by
   have j:u∈(a.c.symm.trans P₀.c).source:=⟨y,ck o0 _⟩;have a1:dA (a.c.symm.trans P₀.c) u:=((f5 a P₀).contDiffAt ((a.c.symm.trans P₀.c).open_source.mem_nhds j)).differentiableAt (by simp);have a2:dA (P₀.c.symm.trans a.c) (P₀.c (av q)):=((f5 P₀ a).contDiffAt ((P₀.c.symm.trans a.c).open_source.mem_nhds d)).differentiableAt (by simp);have b2:(⇑(a.c.symm.trans P₀.c))∘(⇑(P₀.c.symm.trans a.c)) =ᶠ[𝓝 (P₀.c (av q))] id:=by
    filter_upwards[(P₀.c.symm.trans a.c).open_source.mem_nhds d] with z hz
    change P₀.c (a.c.symm (a.c (P₀.c.symm z)))=z;have b0:a.c.symm (a.c (P₀.c.symm z))=P₀.c.symm z:=a.c.left_inv hz.2;rw[b0];exact P₀.c.right_inv hz.1
   have p:C R (a.c.symm.trans P₀.c) u w=(v:E):=by
    have s:(P₀.c.symm.trans a.c) (P₀.c (av q))=u:=h1;have r:dA (a.c.symm.trans P₀.c) ((P₀.c.symm.trans a.c) (P₀.c (av q))):=s.symm▸a1;have hc:=b2.fderiv_eq.symm.trans (iJ (P₀.c (av q)) r a2);have h0:=ao (fun b:E →L[R] E=>b (v:E)) ((gB _).fderiv.symm.trans hc);exact (s▸h0).symm
   have hm:b8 (M3) (M3) (fun z=>aD (a.c.symm z)) u = i5 R (eb (M3) (M3) u (fun z=>aD (a.c.symm z))) (fV (M3)) (dV (M3) u u):=cu i;have x:=ao (fun b:aS (M3) u →L[R] aS (M3) q=>(b w:E)) hm;have e : ⇑(iC E)=id:=rfl;simp only[eb,dV,fS,fT,fF,gc,fW,g8,js,jm,e,gn,gm] at x;exact x.trans p
  have a3:(show R from b8 (M3) M1 f q v)=C R g u w:=by
   have hm:b8 (M3) M1 (f∘fun z=>aD (a.c.symm z)) u = i5 R (eb (M3) M1 u (f∘fun z=>aD (a.c.symm z))) (fV (M3)) (dV (M3) u u):=cu (n.comp u i);have h1:(show R from b8 (M3) M1 f q v) =(show R from (b8 (M3) M1 (f∘fun z=>aD (a.c.symm z)) u) w):=by
    let ψ:E->ad k:=fun z=>aD (a.c.symm z);have h:b8 (M3) M1 (f∘ψ) u =(b8 (M3) M1 f q).comp (b8 (M3) (M3) ψ u):=lF u n i;have hc:=ao (fun b:aS (M3) u →L[R] aS M1 (f q)=>(b w:R)) h;have hr:(show R from b8 (M3) M1 f q (b8 (M3) (M3) ψ u w)) =(show R from b8 (M3) M1 f q v):=ao (fun t:aS (M3) q=>(show R from b8 (M3) M1 f q t)) ab;exact hr.symm.trans hc.symm
   have h2:=ao (fun b:aS (M3) u →L[R] aS M1 (f q)=>(b w:R)) hm;have e : ⇑(iC E)=id:=rfl;have m : ⇑(iC R)=id:=rfl;simp only[eb,dV,fS,fT,fF,gc,fW,g8,js,jm,e,m,gn,gm] at h2;exact h1.trans h2
  rw[a3,<-an];exact ((C R g u).le_opNorm w).trans (by simpa using au bf (bn (C R g u)))
 . simpa using nt a hf y bN (mh _ bN fun w=>by rw[o,bM])
def bt{k:N}(q:ad k):ad k:=aD ⟨(q.1.1,-q.1.2),by
have h:=q.2;simp only[Fk] at h ⊢;linarith⟩
lemma lV{k:N}(q:ad k):bt (bt q)=q:=by
 apply Subtype.ext;apply Prod.ext;rfl;exact neg_neg _
lemma sE{k:N}[K k]: bR (M3) (M3) ∞ (bt (k:=k))/\ ∀q:ad k,∀v:aS (M3) q,U (b8 (M3) (M3) (bt (k:=k)) q v)=U v:=by
 have dp:∀q:ad k,∃(e h:ep k) (g:E →L[R] E),av q∈e.c.source/\av (bt q)∈h.c.source/\(∀u∈e.c.target,av (bt (aD (e.c.symm u)))∈h.c.source/\h.c (av (bt (aD (e.c.symm u))))=g u/\h.l (g u)=bL (bT (e.l u)) (-cB (e.l u))):=by
  intro q
  by_cases hz:q.1.2≠0
  ·have hN:∃w:E,X w=q.1.1:=by
    choose t ht using fun i:S=>fz (q.1.1 i)
    exact⟨tL t,funext ht⟩
   obtain⟨w,d3⟩:=hN;let s:aq:=dD (q.1.2);have ha:av q∈(al (o0 (k:=k)) w s).c.source:=by
    refine⟨⟨w,dG (by norm_num),d3⟩,?_⟩;change 0<a7 s*q.1.2;rcases fE hz with hn|hp
    ·have hs:s=F:=fh (cF.mpr hn.le)
     simp[hs,a7];linarith
    ·have hs:s=T:=fi hp
     simp[hs,a7];linarith
   have gf:av (bt q)∈(al (o0 (k:=k)) w (!s)).c.source:=by
    refine⟨⟨w,dG (by norm_num),d3⟩,?_⟩;change 0<a7 (!s)*(-q.1.2);rcases fE hz with hn|hp
    ·have hs:s=F:=fh (cF.mpr hn.le)
     simp[hs,a7];linarith
    ·have hs:s=T:=fi hp
     simp[hs,a7];linarith
   refine⟨al (o0 (k:=k)) w s,al (o0 (k:=k)) w (!s),ContinuousLinearMap.id R E,ha,gf,fun u hu=>?_⟩;have cn:((al (o0 (k:=k)) w s).c.symm u).1=ax (b6 k s u):=(al (o0 (k:=k)) w s).s u hu;have e2:((al (o0 (k:=k)) w s).c.symm u).1.1=X u:=by
    rw[cn];simp[ax,b6,cL]
   have h6:((al (o0 (k:=k)) w s).c.symm u).1.2 =a7 s*O k * √(1-2*b9 k (X u)):=by
    rw[cn];simp[ax,b6,cX]
   have hk:a7 (!s) = -a7 s:=by cases s<;>norm_num[a7]
   have h2:0 < √(1-2*b9 k (X u)):=fU.mpr hu.2;have c3:=eP k;have hM:av (bt (aD ((al (o0 (k:=k)) w s).c.symm u))) ∈(al (o0 (k:=k)) w (!s)).c.source:=by
    refine⟨⟨u,hu.1,e2.symm⟩,?_⟩;change 0<a7 (!s) * -((al (o0 (k:=k)) w s).c.symm u).1.2;rw[h6,hk,show -a7 s * -(a7 s*O k * √(1-2*b9 k (X u))) =a7 s^2*(O k * √(1-2*b9 k (X u))) by ring,eM,bM];exact en c3 h2
   refine⟨hM,?_,?_⟩
   ·change c5 w ((al (o0 (k:=k)) w s).c.symm u).1.1=u
    rw[e2];exact fI hu.1
   ·change b6 k (!s) u=bL (bT (b6 k s u)) (-cB (b6 k s u))
    simp only[b6,hk,cL,cX];congr 1;ring
  ·push Not at hz
   have c3:=eP k;have hU:b9 k q.1.1=1/2:=by
    have hB:=q.2;simp only[Fk,hz] at hB;have:O k^2≠0:=(ae c3).ne';nlinarith[ae c3]
   have h9:∃j:A k,G j q.1.1<(2*O k)^2:=by
    by_contra c1;push Not at c1
    have h0:b9 k q.1.1=0:=cH fun j _=>cd (by rw[ce (ae c3)];nlinarith[c1 j]);linarith
   obtain⟨j,hj⟩:=h9;have h3:G j q.1.1<(3*O k)^2:=by nlinarith[ae c3]
   have a2:q.1.1∈X '' bw (J j) (3*O k):=by
    have hv:∀l:S,af (q.1.1 l) (J j l:a6)<3*O k:=fun l=>bu (aW (eC (f:=fun m:S=>af (q.1.1 m) (J j m:a6)^2) (fun _ _=>aa _) (bQ l)) h3) (by positivity)
    have dm:∀l:S,∃d:R,((J j l+d:R):a6)=q.1.1 l/\
     |d| = af (q.1.1 l) (J j l:a6):=fun l=>by
     obtain⟨r,hr⟩:=fz (q.1.1 l-(J j l:a6));set d:=r-ch r;have hZ : |d|≤1/2:=fa r;have hq:(d:a6)=q.1.1 l-(J j l:a6):=by
      rw[(d8 d r).mpr ⟨-ch r,by simp[d]⟩];exact hr
     refine⟨d,by rw[hD _ (J j l) d,hq,g2],?_⟩;have df:af (d:a6) ((0:R):a6) = |d|:=by
      simpa using cU (a:=d) (b:=0) (by simpa using hZ)
     rw[<-df,hq,lg,bJ,e',<-bJ]
    choose d hd using dm
    let x:E:=tL fun l=>J j l+d l;refine⟨x,?_,funext fun l=>(hd l).1⟩;rw[dy,bJ];refine bu ?_ (by positivity);rw[bC,b5 fY];have he:∑l:S,(U ((x-J j) l))^2=G j q.1.1:=cC rfl fun l _=>by
     simp[x,an,(hd l).2]
    rwa[he]
   have gw:c5 (J j) q.1.1≠J j:=by
    intro hC;obtain⟨x,hw,h7⟩:=a2;have hx:x=J j:=by
     rw[<-fI (gr (f6 (o0 (k:=k))).le hw),h7,hC]
    have df:G j q.1.1=0:=by rw[<-h7,hx];simp[G,X]
    have i3:b9 k q.1.1=1:=by
     have h8:10≤k:=o0;have hQ:(0:R)<k:=f8.mpr (by omega);rw[jA h8 j q.1.1 (by rw[df];positivity),df,zero_div];exact j9 (by norm_num)
    linarith
   have hc:∃i:S,c5 (J j) q.1.1 i-J j i≠0:=by
    by_contra c1;push Not at c1
    exact gw (by ext i;linarith[c1 i])
   obtain⟨i,hi⟩:=hc;let s:aq:=dD (c5 (J j) q.1.1 i-J j i);have g0:av q∈j8 j i s:=by
    refine⟨a2,by
    change |q.1.2| < O k;rw[hz,gy];exact c3,?_⟩;change 0<a7 s*(c5 (J j) q.1.1 i-J j i);rcases fE hi with hn|hp
    . simp[s,fh (cF.mpr hn.le),a7];linarith
    . simp[s,fi hp,a7];linarith
   have h4:av (bt q)∈j8 j i s:=⟨a2,by
   change |-q.1.2| < _;rw[k8];exact g0.2.1,g0.2.2⟩
   let g:E →L[R] E:=jU {
    toFun:=fun u=>tL fun l=>if l=i then -u l else u l
    map_add':=fun u v=>by ext l;by_cases hl:l=i<;>simp[hl,hY]
    map_smul':=fun c u=>by ext l;by_cases hl:l=i<;>simp[hl]}
   have z:∀(u:E)(l:S),g u l=if l=i then -u l else u l:=fun _ _=>rfl;have ar:∀u∈bP i,g u∈bP i:=fun u hu=>by
    refine⟨by rw[z,cu rfl,k8];exact hu.1,?_⟩;have ho:aC i (g u)=aC i u:=cC rfl fun l hl=>by
     rw[z,e0 (ev.mp hl).1]
    have hr:aO (g u i)=aO (u i):=by rw[z,cu rfl];simp[aO]
    rw[ho,hr];exact hu.2
   have d1:∀u:E,wY i s (g u)=wY i s u:=fun u=>by
    have ho:aC i (g u)=aC i u:=cC rfl fun l hl=>by
     rw[z,e0 (ev.mp hl).1]
    have hr:aO (g u i)=aO (u i):=by rw[z,cu rfl];simp[aO]
    ext l;by_cases hl:l=i
    . subst hl;simp only[wY,bV,↓reduceIte,ho,hr]
    . simp only[wY,bV,e0 hl,z]
   refine⟨b7 o0 j i s,b7 o0 j i s,g,g0,h4,fun u hu=>?_⟩;have cn:((b7 o0 j i s).c.symm u).1=ax (bd j i s u):=(b7 o0 j i s).s u hu;have d2:((b7 o0 j i s).c.symm (g u)).1=ax (bd j i s (g u)):=(b7 o0 j i s).s (g u) (ar u hu);have e1:av (bt (aD ((b7 o0 j i s).c.symm u))) =(b7 o0 j i s).c.symm (g u):=by
    apply Subtype.ext;change (((b7 o0 j i s).c.symm u).1.1, -((b7 o0 j i s).c.symm u).1.2)=_;rw[cn,d2];simp only[ax,bd,cL,cX,d1,z,↓reduceIte,pg]
   refine⟨e1▸(b7 o0 j i s).c.map_target (ar u hu),by rw[e1,(b7 o0 j i s).c.right_inv (ar u hu)],?_⟩;change bd j i s (g u)=bL (bT (bd j i s u)) (-cB (bd j i s u));simp only[bd,d1,z,↓reduceIte,pg,cL,cX]
 have c0:aE (bt (k:=k)):=oa ((cj.comp cy).prodMk (d6.comp cy).neg) _;have bi:bR (M3) (M3) ∞ (bt (k:=k)):=by
  intro q;obtain⟨e,h,g,b2,a3,ab⟩:=dp q;set P₀:=ca o0 (av q);set Q₀:=ca o0 (av (bt q));rw[oS];refine⟨c0.continuousAt,qg ?_⟩;set n:=P₀.c (av q)
  have o:n∈(P₀.c.symm.trans e.c).source:=⟨P₀.c.map_source (ck o0 _),by
   show P₀.c.symm n∈e.c.source
   rw[P₀.c.left_inv (ck o0 _)];exact b2⟩
  have y:g (e.c (av q))∈(h.c.symm.trans Q₀.c).source:=by
   have hp:=ab (e.c (av q)) (e.c.map_source b2);have h1:aD (e.c.symm (e.c (av q)))=q:=e.c.left_inv b2;rw[h1] at hp;refine⟨by rw[<-hp.2.1];exact h.c.map_source a3,?_⟩
   show h.c.symm (g (e.c (av q)))∈Q₀.c.source
   rw[<-hp.2.1,h.c.left_inv a3];exact ck o0 _
  have hf:cw R ∞ (P₀.c.symm.trans e.c) n:=(f5 P₀ e).contDiffAt ((P₀.c.symm.trans e.c).open_source.mem_nhds o);have hg:cw R ∞ (h.c.symm.trans Q₀.c) (g (e.c (av q))):=(f5 h Q₀).contDiffAt ((h.c.symm.trans Q₀.c).open_source.mem_nhds y);have dn:(g∘⇑(P₀.c.symm.trans e.c)) n=g (e.c (av q)):=by
   simp only[mq,oB,n,P₀.c.left_inv (ck o0 _)]
  have d0:cw R ∞ ((⇑(h.c.symm.trans Q₀.c))∘g∘(⇑(P₀.c.symm.trans e.c))) n:=(dn.symm▸hg).comp n (g.contDiff.contDiffAt.comp n hf);refine d0.congr_of_eventuallyEq ?_
  filter_upwards[(P₀.c.symm.trans e.c).open_source.mem_nhds o] with u hu
  simp only[mq,oB,dV,fS,fT,fF,gc,id_eq];have hp:=ab (e.c (P₀.c.symm u)) (e.c.map_source hu.2);have gP:aD (e.c.symm (e.c (P₀.c.symm u)))=aD (P₀.c.symm u):=e.c.left_inv hu.2;rw[gP] at hp;rw[<-hp.2.1,h.c.left_inv hp.1];rfl
 refine⟨bi,fun q v=>?_⟩;obtain⟨e,h,g,b2,a3,ab⟩:=dp q;set P₀:=ca o0 (av q);set Q₀:=ca o0 (av (bt q));set n:=P₀.c (av q);set uP:=e.c (av q)
 have o:n∈(P₀.c.symm.trans e.c).source:=⟨P₀.c.map_source (ck o0 _),by
  show P₀.c.symm n∈e.c.source
  rw[P₀.c.left_inv (ck o0 _)];exact b2⟩
 have gK:g uP=h.c (av (bt q)):=by
  have hp:=ab uP (e.c.map_source b2);have h1:aD (e.c.symm uP)=q:=e.c.left_inv b2;rw[h1] at hp;exact hp.2.1.symm
 have y:g uP∈(h.c.symm.trans Q₀.c).source:=⟨gK▸h.c.map_source a3,by
  show h.c.symm (g uP)∈Q₀.c.source
  rw[gK,h.c.left_inv a3];exact ck o0 _⟩
 rw[il (bt q),il q];set wP:E:=C R (P₀.c.symm.trans e.c) n (v:E);have hT:(b8 (M3) (M3) (bt (k:=k)) q v:E) =C R (h.c.symm.trans Q₀.c) (g uP) (g wP):=by
  have f':ex (M3) (M3) (bt (k:=k)) q:=(bi q).mdifferentiableAt (by simp);have h1:b8 (M3) (M3) (bt (k:=k)) q = i5 R (eb (M3) (M3) q (bt (k:=k))) (fV (M3)) (dV (M3) q q):=cu f';rw[h1];simp only[eb,dV,fS,fT,fF,gc,fW,g8,gn,gm];have hA:(fun u=>(chartAt E (bt q)) (bt (aD (P₀.c.symm u)))) =ᶠ[𝓝 n] (⇑(h.c.symm.trans Q₀.c))∘(⇑g∘⇑(P₀.c.symm.trans e.c)):=by
   filter_upwards[(P₀.c.symm.trans e.c).open_source.mem_nhds o] with u hu
   simp only[mq,oB];have hp:=ab (e.c (P₀.c.symm u)) (e.c.map_source hu.2);have gP:aD (e.c.symm (e.c (P₀.c.symm u)))=aD (P₀.c.symm u):=e.c.left_inv hu.2;rw[gP] at hp;rw[<-hp.2.1,h.c.left_inv hp.1];rfl
  have hm:dA (P₀.c.symm.trans e.c) n:=((f5 P₀ e).contDiffAt ((P₀.c.symm.trans e.c).open_source.mem_nhds o)).differentiableAt (by simp);have i2:dA (h.c.symm.trans Q₀.c) (g uP):=((f5 h Q₀).contDiffAt ((h.c.symm.trans Q₀.c).open_source.mem_nhds y)).differentiableAt (by simp);have cV:(P₀.c.symm.trans e.c) n=uP:=by
   simp[n,uP,P₀.c.left_inv (ck o0 _)]
  have hS:(⇑(chartAt (cr R (S)) (bt q))∘bt ∘ ⇑(chartAt (cr R (S)) q).symm) =(fun u=>(chartAt E (bt q)) (bt (aD (P₀.c.symm u)))):=rfl;have hy:dA (h.c.symm.trans Q₀.c) ((⇑g∘⇑(P₀.c.symm.trans e.c)) n):=by
   change dA _ (g ((P₀.c.symm.trans e.c) n));rwa[cV]
  have hK:=(hS▸hA.fderiv_eq).trans ((iJ n hy (g.differentiableAt.comp n hm)).trans (ao _ (iJ n g.differentiableAt hm)));have hb:C R (⇑(chartAt E (bt q))∘bt∘⇑(chartAt E q).symm) n (v:E) =C R (h.c.symm.trans Q₀.c) (g ((P₀.c.symm.trans e.c) n)) (C R (⇑g) ((P₀.c.symm.trans e.c) n) wP):=ao (fun f2:E →L[R] E=>f2 (v:E)) hK;have f1:C R (⇑g) ((P₀.c.symm.trans e.c) n)=g:=g.fderiv;rw[f1,cV] at hb;exact hb
 rw[hT];have bf:=congr($(j6 h Q₀ y) (g wP));have b0:=congr($(j6 P₀ e o) (v:E));simp only[ir] at bf b0;have hF:Q₀.c (h.c.symm (g uP))=Q₀.c (av (bt q)):=by
  rw[gK,h.c.left_inv a3]
 have hE:e.c (P₀.c.symm n)=uP:=by
  simp[n,uP,P₀.c.left_inv (ck o0 _)]
 rw[hF] at bf;rw[hE] at b0;rw[bf,<-b0]
 let a1:E4 →L[R] E4:=jU {
  toFun:=fun p=>bL (bT p) (-cB p)
  map_add':=fun h' i1=>by ext l;fin_cases l<;>simp[bL,bT,cB,B,hY]
  map_smul':=fun c p=>by ext l;fin_cases l<;>(simp[bL,bT,cB,B];try ring)}
 have b1:∀p:E4,U (a1 p)=U p:=fun p=>by
  refine (eZ (bn _) (bn _)).mp ?_;change (U (bL (bT p) (-cB p)))^2=(U p)^2;have hp:=jL (bT p) (cB p);rw[pU] at hp;rw[jL,hp];ring
 have hh:h.l∘⇑g =ᶠ[𝓝 uP] ⇑a1∘e.l:=by
  filter_upwards[e.c.open_target.mem_nhds (e.c.map_source b2)] with u hu
  exact (ab u hu).2.2
 have hR:dA h.l (g uP):=(h.d.contDiffAt (h.c.open_target.mem_nhds y.1)).differentiableAt (by simp);have hP:dA e.l uP:=(e.d.contDiffAt (e.c.open_target.mem_nhds (e.c.map_source b2))).differentiableAt (by simp);have hV:C R h.l (g uP) (g wP)=a1 (C R e.l uP wP):=by
  have:=ao (fun f3:E →L[R] E4=>f3 wP) hh.fderiv_eq;have f1:C R (⇑g) uP=g:=g.fderiv;have hL:C R (⇑a1) (e.l uP)=a1:=a1.fderiv;rwa[iJ uP hR g.differentiableAt,iJ uP a1.differentiableAt hP,f1,hL,ir,ir] at this
 rw[hV,b1];rfl
lemma tj{k:N}[K k]:Isometry (bt (k:=k)):=by
 obtain⟨j,d⟩:=sE (k:=k);have h:∀a b:ad k,br (bt a) (bt b)≤br a b:=fun a b=>by
  refine rY fun r p=>?_;obtain⟨e,m,l,c,i⟩:=Manifold.exists_lt_of_riemannianEDist_lt p;have g:oL M1 (M3) 1 (bt∘e) (Y 0 1):=(j.of_le (by simp)).comp_contMDiffOn c;have q:br (bt a) (bt b)≤gQ (M3) (bt∘e) 0 1:=Manifold.riemannianEDist_le_pathELength g (by simp[m]) (by simp[l]) bN;have f:gQ (M3) (bt∘e) 0 1=gQ (M3) e 0 1:=by
   simp only[Manifold.pathELength_eq_lintegral_mfderiv_Ioo];refine dc gb fun t o=>?_;have n:ex M1 (M3) e t:=((c t (bl o)).mdifferentiableWithinAt cG).mdifferentiableAt (k7 o.1 o.2);rw[lF t ((j (e t)).mdifferentiableAt (by simp)) n,ir,<-jy,<-jy,d (e t)]
  exact (q.trans_eq f).trans i.le
 intro a b;exact fd (h a b) (by simpa only[lV] using h (bt a) (bt b))
def sY{k:N}[K k]:ad k ≃ᵢ ad k where
 toFun:=bt
 invFun:=bt
 left_inv:=lV;right_inv:=lV
 isometry_toFun:=tj
lemma tS{k:N}[K k](a:a9 (ad k)): rM (bt '' a)=rM a:=by
 simp only[H,gS];congr 1;exact (sY (k:=k)).hausdorffMeasure_image 3 a
def D(k:N)[K k](s:aq)(x:E):ad k:=if h:∀j:A k,2*O k^2≤G j (X x) then aD ⟨(X x,a7 s*O k),by
 have a:=eP k;have b:b9 k (X x)=0:=cH fun j _=>cd ((ce (ae a)).mpr (h j))
 simp only[Fk,b,dR,dU,aV,eM,bM,lO]⟩
 else aD (lP (o0 (k:=k)))
lemma ed(k:N): bW {w:E|∀j:A k,2*O k^2<G j (X w)}:=by
 have a:{w:E|∀j:A k,2*O k^2<G j (X w)} =⋂ j:A k,{w:E|2*O k^2<G j (X w)}:=by ext w;simp
 rw[a];exact kh fun j=>a' P ((ii k j).comp iV)
lemma lU{k:N}[K k](s:aq){a:a9 E}(h:fZ R a)(e:∀x∈a,∀y∈a,U (x-y)<1/4)(b:∀x∈a,∀j:A k,2*O k^2<G j (X x)): ∀x∈a,∀y∈a,br (D k s x) (D k s y)=br x y:=by
 intro x o y q;have m:=eP k;have l:a⊆(al (o0 (k:=k)) x s).c.target:=fun z n=>by
  refine⟨by rw[dy,bJ];exact e z n x o,?_⟩;have r:b9 k (X z)=0:=cH fun j _=>cd ((ce (ae m)).mpr (b z n j).le);rw[r];norm_num
 have g:∀z∈a,D k s z=aD ((al (o0 (k:=k)) x s).c.symm z):=fun z n=>by
  have f:∀j:A k,2*O k^2≤G j (X z):=fun j=>(b z n j).le;have r:b9 k (X z)=0:=cH fun j _=>cd ((ce (ae m)).mpr (f j));apply Subtype.ext;have p:=(al (o0 (k:=k)) x s).s z (l n);simp only[D,bh f];change (X z,a7 s*O k)=((al (o0 (k:=k)) x s).c.symm z).1;rw[p];change (X z,a7 s*O k)=ax (b6 k s z);simp only[ax,b6,cL,cX,r,dR,e',k4,cz]
 have d:∀z∈a,U (C R (b6 k s) z)≤1:=fun z n=>by
  have a1:b6 k s =ᶠ[𝓝 z] fun w=>bL w (a7 s*O k):=by
   filter_upwards[wc (ed k) (b z n)] with w hw
   have r:b9 k (X w)=0:=cH fun j _=>cd ((ce (ae m)).mpr (hw j).le);simp[b6,r]
  have a2:ek (fun w:E=>bL w (a7 s*O k)) (gJ.comp (uG R E R)) z:=gJ.hasFDerivAt.comp z ((gB z).prodMk (ke _ z));rw[a1.fderiv_eq,a2.fderiv];refine mh _ bN fun v=>?_;have hn:U (bL v 0)=U v:=(eZ (bn _) (bn _)).mp (by rw[jL];ring);change (U (bL v 0))≤1*U v;rw[hn,bM]
 rw[g x o,g y q,g7];refine fd ?_ ?_
 . simpa using ns (al (o0 (k:=k)) x s) h l bN d o q
 ·refine (b3 ?_ (j5 _ _))
  refine bB (n5 ?_);rw[<-g x o,<-g y q];have a3:∀j:A k,2*O k^2≤G j (X x):=fun j=>(b x o j).le;have u:∀j:A k,2*O k^2≤G j (X y):=fun j=>(b y q j).le;have t:bv (D k s x) (D k s y)=U (x-y):=by
   simp only[bv,D,bh a3,bh u];change √((∑i:S,af (x i:a6) (y i:a6)^2) +(a7 s*O k-a7 s*O k)^2)=U (x-y);rw[lO,nk (by norm_num),dU,bC];congr 1;refine cC rfl fun i _=>?_;have hi : |x i-y i|≤1/2:=(an _▸de (x-y) i).trans (by linarith[e x o y q]);rw[cU hi,an,ak,ak,dZ]
  rw[t,bJ]
def dj(u:R):R:=b' (2*(1-u))
lemma o9:dB R ∞ dj:=b'.contDiff.comp (dH.mul (dH.sub g3))
lemma qd(u:R):0≤dj u:=b'.nonneg _
lemma uy(u:R):dj u≤1:=b'.le_one _
lemma qc{u:R}(h:u≤1/2):dj u=1:=b'.one_of_one_le (by linarith)
lemma kM{u:R}(h:1≤u):dj u=0:=b'.zero_of_nonpos (by linarith)
lemma sV:∃Mφ:R,1≤Mφ/\∀u:R,|aN dj u|≤Mφ:=by
 have j:aE (fun u=>|aN dj u|):=((o9.of_le (by simp):dB R 1 dj).continuous_deriv bz).abs;obtain⟨e,d⟩:=wa (dI (a:=(0:R)) (b:=2)) j.continuousOn;refine⟨max 1 e,cJ _ _,fun u=>?_⟩
 by_cases i:u∈Y (0:R) 2
 . exact b3 (jv (d u i)) (cE _ _)
 ·by_cases f:u<0
  ·have c:dj =ᶠ[𝓝 u] fun _=>(1:R):=by
    filter_upwards[mX f] with v k using qc (by linarith)
   rw[c.deriv_eq];simp
  ·have g:2<u:=em fun h=>i ⟨ga f,h⟩
   have c:dj =ᶠ[𝓝 u] fun _=>(0:R):=by
    filter_upwards[iM g] with v k using kM (by linarith)
   rw[c.deriv_eq];simp
def jN(v:E):E:=if v 0=0/\v 1=0 then B 1 0 0 else (√(v 0^2+v 1^2))⁻¹•B (-v 1) (v 0) 0
lemma kH(v:E):U (jN v)=1/\cv R v (jN v)=0:=by
 by_cases h:v 0=0/\v 1=0
 ·simp only[jN,cu h]
  refine⟨?_,?_⟩
  ·refine (eZ (bn _) bN).mp ?_
   rw[bC,b5 fY,cR];simp[B]
  . simp[qs,rH,cR,B,h.1]
 ·simp only[jN,e0 h]
  have b:0<v 0^2+v 1^2:=by
   by_contra d
   exact h ⟨by nlinarith[aa (v 0),aa (v 1)],by nlinarith[aa (v 0),aa (v 1)]⟩
  have a:0 < √(v 0^2+v 1^2):=fU.mpr b;refine⟨?_,?_⟩
  ·rw[aT,aJ (bY.mpr a.le)]
   have c:U (B (-v 1) (v 0) 0) = √(v 0^2+v 1^2):=by
    rw[bC,cR];congr 1;simp[B,an,ak];ring
   rw[c,lB a.ne']
  ·rw[kq]
   have:cv R v (B (-v 1) (v 0) 0)=0:=by
    simp[qs,rH,cR,B];ring
   rw[this,dR]
lemma sW{k:N}[K k](s:aq){a:R->E}(m:dB R ∞ a){h g:E}(h0:a 0=h)(h1:a 1=g)(d:∀t∈Y (0:R) 1,∀j:A k,2*O k^2<G j (X (a t))){b:R}(hB:∀t∈Y (0:R) 1,U (aN a t)≤b): br (D k s h) (D k s g)≤L b/\g1 {q:ad k|q.1.2=a7 s*O k} (D k s h) (D k s g):=by
 let n:R->ad k:=fun t=>D k s (a t);have u:=eP k;have e:∀t∈Y (0:R) 1,n =ᶠ[𝓝 t] fun r=>aD ((al (o0 (k:=k)) (a t) s).c.symm (a r)):=by
  intro t o;have b2:bW (bw (a t) (1/4) ∩{x:E|∀j:A k,2*O k^2<G j (X x)}):=ei.inter (ed k);have ar:a t∈bw (a t) (1/4) ∩{x:E|∀j:A k,2*O k^2<G j (X x)}:=⟨dG (by norm_num),d t o⟩
  filter_upwards[m.continuous.continuousAt.eventually (wc b2 ar)] with r hr
  have hb:b9 k (X (a r))=0:=cH fun j _=>cd ((ce (ae u)).mpr (hr.2 j).le);have f:a r∈kw k (a t):=⟨hr.1,by rw[hb];norm_num⟩;have a2:=(al (o0 (k:=k)) (a t) s).s (a r) f;apply Subtype.ext;simp only[n,D,bh (fun j=>(hr.2 j).le)];change (X (a r),a7 s*O k)=((al (o0 (k:=k)) (a t) s).c.symm (a r)).1;rw[a2];change (X (a r),a7 s*O k)=ax (b6 k s (a r));simp only[ax,b6,cL,cX,hb,dR,e',k4,cz]
 have i:oL M1 (M3) 1 n (Y 0 1):=fun t o=>by
  have hb:b9 k (X (a t))=0:=cH fun j _=>cd ((ce (ae u)).mpr (d t o j).le);have f:a t∈(al (o0 (k:=k)) (a t) s).c.target:=⟨dG (by norm_num),by rw[hb];norm_num⟩;have c1:gu (M3) (M3) 1 (fun x=>aD ((al (o0 (k:=k)) (a t) s).c.symm x)) (a t):=(dt (al (o0 (k:=k)) (a t) s) f).of_le (by simp);have bi:gu M1 (M3) 1 a t:=(m.of_le (by simp):dB R 1 a).contDiffAt.contMDiffAt;exact ((c1.comp t bi).congr_of_eventuallyEq (e t o)).contMDiffWithinAt
 have z:n 0=D k s h:=by simp[n,h0]
 have y:n 1=D k s g:=by simp[n,h1]
 refine⟨?_,?_⟩
 ·refine (Manifold.riemannianEDist_le_pathELength i z y bN).trans ?_
  rw[Manifold.pathELength_eq_lintegral_mfderiv_Icc];have b0:∀t∈Y (0:R) 1,‖b8 M1 (M3) n t 1‖ₑ≤L b:=by
   intro t o;have hb:b9 k (X (a t))=0:=cH fun j _=>cd ((ce (ae u)).mpr (d t o j).le);have f:a t∈(al (o0 (k:=k)) (a t) s).c.target:=⟨dG (by norm_num),by rw[hb];norm_num⟩;have a3:U (b8 M1 (M3) n t 1) =U (C R (al (o0 (k:=k)) (a t) s).l (a t) (aN a t)):=pV (al (o0 (k:=k)) (a t) s) (m.contDiffAt.differentiableAt (by simp)) f (e t o);rw[<-jy,a3];have ab:b6 k s =ᶠ[𝓝 (a t)] fun w=>bL w (a7 s*O k):=by
    filter_upwards[wc (ed k) (d t o)] with w hw
    have c0:b9 k (X w)=0:=cH fun j _=>cd ((ce (ae u)).mpr (hw j).le);simp[b6,c0]
   have c3:C R (b6 k s) (a t) (aN a t)=bL (aN a t) 0:=by
    have bf:ek (fun w:E=>bL w (a7 s*O k)) (gJ.comp ((ContinuousLinearMap.id R E).prod 0)) (a t):=gJ.hasFDerivAt.comp (a t) ((gB (a t)).prodMk (ke _ (a t)));rw[ab.fderiv_eq,bf.fderiv];rfl
   have b1:U (bL (aN a t) 0)=U (aN a t):=(eZ (bn _) (bn _)).mp (by rw[jL];ring);have a1:(al (o0 (k:=k)) (a t) s).l=b6 k s:=rfl;rw[a1,c3,b1];exact bB (hB t o)
  have v:∫⁻_t in Y (0:R) 1,L b=L b:=by
   simp[f9]
  exact (e9 ap b0).trans_eq v
 ·let p:Path (D k s h) (D k s g):={
   toFun:=fun t:f0=>n t.1
   continuous_toFun:=i.continuousOn.comp_continuous cy fun t=>t.2
   source':=z
   target':=y}
  refine⟨p,fun t=>?_⟩;change (D k s (a t.1)).1.2=a7 s*O k;simp only[D,bh (fun j=>(d t.1 t.2 j).le)];rfl
lemma t7(b v c:E)(a r t:R): bg (fun s:R=>a*dj ((U ((b+s•v)-c))^2/r^2)) (a*(aN dj ((U ((b+t•v)-c))^2/r^2) *(2*cv R ((b+t•v)-c) v/r^2))) t:=by
 have e:bg (fun s:R=>(b+s•v)-c) v t:=by
  simpa using (((d' t).smul_const v).const_add b).sub_const c
 have g:bg (fun s:R=>(U ((b+s•v)-c))^2) (2*cv R ((b+t•v)-c) v) t:=by
  have d:(fun s:R=>(U ((b+s•v)-c))^2) = fun s=>∑i:S,((b+s•v-c) i)^2:=by
   ext s;rw[bC,b5 fY];simp[an,ak]
  rw[d];refine (vw fun i (_:i∈ci)=>(((EuclideanSpace.proj (𝕜:=R) i).hasFDerivAt.comp_hasDerivAt t e).pow 2)).congr_deriv ?_;simp[cR,r8];ring
 have h:=g.div_const (r^2);have f:=(o9.contDiffAt.differentiableAt (by simp)).hasDerivAt.comp t h;exact f.const_mul a
def dx(k:N)(j:A k)(n:S->Z):E:=tL fun i=>J j i+(n i:R)
lemma u8{k:N}(n:10≤k){a d:A k}{b c:S->Z}(p:(a,b)≠(d,c)): 1/(k:R)≤U (dx k a b-dx k d c):=by
 have f:(0:R)<k:=f8.mpr (by omega)
 by_cases v:a=d
 ·subst v
  have w:∃i,b i≠c i:=by
   by_contra e;push Not at e;exact p (Prod.ext rfl (funext e))
  obtain⟨i,r⟩:=w;have u:(1:R)≤|(b i:R)-(c i:R)|:=by
   rw[<-qE,<-k'];exact_mod_cast iw (lN.mpr r)
  have g : |(dx k a b-dx k a c) i| = |(b i:R)-(c i:R)|:=by
   simp[dx]
  calc
   1/(k:R)≤1:=rE
    (by linarith[show (10:R)≤k from by exact_mod_cast n]) f.le
   _≤|(dx k a b-dx k a c) i|:=g▸u
   _≤U (dx k a b-dx k a c):=an _▸de _ i
 ·have o:∃i,a i≠d i:=by
   by_contra e;push Not at e;exact v (funext fun i=>e i)
  obtain⟨i,r⟩:=o;let m:Z:=((a i:N):Z)-((d i:N):Z)+(k:Z)*(b i-c i);have h:m≠0:=by
   intro q;have l:(k:Z) ∣ (((a i:N):Z)-((d i:N):Z)):=⟨c i-b i,by dsimp[m] at q;linarith⟩;have u:=(a i).isLt;have x:=(d i).isLt;have s : |((a i:N):Z)-((d i:N):Z)| < (k:Z):=ct.mpr ⟨by omega,by omega⟩;have y:=qF l s;exact r (Fin.ext (by omega))
  have t:(1:R)≤|(m:R)|:=by
   rw[<-k'];exact_mod_cast iw h
  have j:(dx k a b-dx k d c) i=(m:R)/k:=by
   simp only[dx,J,m,dZ,bV];push_cast;field_simp;ring
  calc
   1/(k:R)≤|(m:R)| / k:=g5 t f.le
   _ = |(dx k a b-dx k d c) i|:=by rw[j,hX,bx f]
   _≤U (dx k a b-dx k d c):=an _▸de _ i
lemma pv: ∃C_det:R,1≤C_det/\∀(k:N) [K k](s:aq) (l y:E),(∀j:A k,(3*O k)^2≤G j (X l)) → (∀j:A k,(3*O k)^2≤G j (X y)) → br (D k s l) (D k s y)≤L (C_det*U (y-l))/\g1 {q:ad k|q.1.2=a7 s*O k} (D k s l) (D k s y):=by
 obtain⟨dn,hw,hl⟩:=sV;refine⟨1+2*dn,by linarith,fun k hk s l y h4 h3=>?_⟩;have o:=eP k;have cn:10≤k:=o0;have dm:(0:R)<k:=f8.mpr (by omega);have cV:=cW cn;set v:E:=y-l;set e:E:=jN v;have a3:U e=1:=(kH v).1;have d3:cv R v e=0:=(kH v).2;let b:R->E:=fun t=>l+t•v;let a:A k->(S->Z)->E:=dx k;obtain⟨bi,hR⟩:=p4 (U l+U v+2);let p:cs (S->Z):=qz fun _=>mm (-(bi:Z)) (bi:Z);have he:∀(f3 f2:A k)(g0 f1:S->Z),(f3,g0)≠(f2,f1) → 1/(k:R)≤U (a f3 g0-a f2 f1):=fun _ _ _ _ gP=>u8 cn gP;let m:E->R:=fun c=>if 0≤cv R (l-c) e then 1 else -1;let g:E->R->R:=fun c t=>m c*(3*O k)*dj ((U (b t-c))^2/(3*O k)^2);let w:R->E:=fun t=>b t+(∑j:A k,∑n∈p,g (a j n) t)•e;have ab:dB R ∞ w:=by
  have ar:dB R ∞ b:=dH.add (g3.smul dH)
  have hb:∀c:E,dB R ∞ (fun t:R=>(U (b t-c))^2):=fun c=>(by
   have hv:(fun z:E=>(U z)^2)=fun z=>∑i:S,z i^2:=by
    ext z;rw[bC,b5 fY];simp[an,ak]
   rw[hv];exact je fun i _=>(EuclideanSpace.proj (𝕜:=R) i).contDiff.pow 2
   : dB R ∞ fun z:E=>(U z)^2).comp (ar.sub dH)
  exact ar.add ((je fun j _=>je fun n _=>dH.mul (o9.comp ((hb _).div_const _))).smul dH)
 have r:∀(t:R)(d:A k)(f:S->Z),U (b t-a d f)<4*O k → ∀(j:A k)(n:S->Z),(j,n)≠(d,f) → 3*O k<U (b t-a j n)/\g (a j n) t=0:=by
  intro t d f h0 j n gP;have ha:=he j d n f gP
  have hr:10*O k<1/(k:R):=
   calc
    10*O k≤10*(1/(100*(k:R))):=au cV (by norm_num)
    _=1/(10*(k:R)):=by ring
    _<1/(k:R):=ib dm (by linarith)
  have hC:U (a j n-a d f)≤U (b t-a j n)+U (b t-a d f):=by
   have:=iR (a j n-b t) (a d f-b t);simpa[lI] using this
  have h7:3*O k<U (b t-a j n):=by linarith
  refine⟨h7,?_⟩;have hi:1≤(U (b t-a j n))^2/(3*O k)^2:=by
   rw[lK (by positivity)];nlinarith
  simp[g,kM hi]
 have b0:w 0=l/\w 1=y:=by
  have f':∀(t:R)(x:E),b t=x → (∀j:A k,(3*O k)^2≤G j (X x))->w t=x:=by
   intro t x hf hx;have h0:∀(j:A k)(n:S->Z),g (a j n) t=0:=fun j n=>by
    have gf:(3*O k)^2≤(U (x-a j n))^2:=by
     have hp:X (a j n)=X (J j):=(iq _ _).mpr fun i=>⟨n i,by
     simp[a,dx]⟩
     calc
      (3*O k)^2≤G j (X x):=hx j
      _≤∑i:S,(x i-a j n i)^2:=d4 fun i _=>by
       have d2:(a j n i:a6)=(J j i:a6):=(d8 _ _).mpr ⟨n i,by simp[a,dx]⟩;rw[<-d2,<-ak (x i-a j n i)];exact aK fr (jC _ _) 2
      _=(U (x-a j n))^2:=by
       rw[bC,b5 fY];simp[an,ak]
    simp[g,hf,kM ((lK (by positivity)).mpr gf)]
   simp[w,hf,h0]
  exact⟨f' 0 l (by simp[b]) h4,f' 1 y (by simp[b,v]) h3⟩
 have d0:∀t∈Y (0:R) 1,∀j:A k,(2*O k)^2<G j (X (w t)):=by
  intro t ht
  by_cases b1:∃(d:A k)(f:S->Z),U (b t-a d f)<3*O k
  ·obtain⟨d,f,h0⟩:=b1
   have c3:f∈p:=by
    simp only[p,qy,oo];intro i;have hE:U (b t)≤U l+U v:=(iP _ _).trans (iH (by rw[aT,aJ ht.1];exact lG (bn _) ht.2) _);have d2 : |a d f i|≤U l+U v+1:=by
     have h1:U (a d f)≤U (b t)+3*O k:=by
      have:=iR (a d f-b t) (-b t);have h2:=norm_sub_norm_le (a d f) (b t);linarith[lI (b t) (a d f)]
     have hB:=f6 (o0 (k:=k));exact (an _▸de (a d f) i).trans (by linarith)
    have hF:0≤J d i/\J d i≤1:=⟨by simp[J];positivity,by simp[J];exact (g6 dm).mpr (by exact_mod_cast (d i).isLt.le)⟩;have hm : |(f i:R)| < bi:=by
     have:a d f i=J d i+(f i:R):=by simp[a,dx]
     rw[bS] at d2;rw[ct];constructor<;>linarith
    exact bS.mp (by exact_mod_cast hm.le)
   have a1:w t=b t+g (a d f) t•e:=by
    have hh:(∑j:A k,∑n∈p,g (a j n) t)=g (a d f) t:=by
     rw[jT d (fun j _ hj=>cH fun n _=>(r t d f (by linarith) j n (fun h=>hj (ao ea h))).2) (by simp)];exact jT f (fun n _ hn=>(r t d f (by linarith) d n (fun h=>hn (ao fy h))).2) (fun h=>gz c3 h)
    dsimp only[w];rw[hh]
   set c:=a d f;set u:=(U (b t-c))^2/(3*O k)^2;have bf:cv R (b t-c) e=cv R (l-c) e:=by
    have:b t-c=(l-c)+t•v:=by simp[b];abel
    rw[this,rR,ng,d3,dR,dU]
   have d1:m c*cv R (b t-c) e = |cv R (b t-c) e|:=by
    rw[bf];dsimp only[m]
    split_ifs with hp
    . rw[bM,dP hp]
    . rw[ko,eI (em hp)]
   have df:m c^2=1:=by dsimp only[m];split_ifs<;>norm_num
   have h9:(9/2)*O k^2≤(U (w t-c))^2:=by
    have dp:w t-c=(b t-c)+(m c*((3*O k)*dj u))•e:=by
     rw[a1];simp[g,u,e3,add_sub_right_comm]
    rw[dp,na,aT,a3,cz,kq,an,ak,aV,df,bM,show 2*(m c*(3*O k*dj u)*cv R (b t-c) e) =2*(3*O k*dj u)*(m c*cv R (b t-c) e) by ring,d1];have e2:0≤2*(3*O k*dj u) * |cv R (b t-c) e|:=aI (aI (by positivity) (aI (by positivity) (qd u))) (bX _)
    by_cases hu:u≤1/2
    ·rw[qc hu,cz] at e2 ⊢
     rw[aV];linarith[aa (U (b t-c)),ae o]
    ·have gf:(9/2)*O k^2≤(U (b t-c))^2:=by
      have:=(n6 (by positivity:0<(3*O k)^2)).mp (em hu);nlinarith
     nlinarith[aa (3*O k*dj u)]
   have h8:U (w t-c)≤6*O k:=by
    have dp:w t-c=(b t-c)+g c t•e:=by rw[a1];abel
    rw[dp];refine (iP _ _).trans ?_;rw[aT,a3,cz,an];have ho : |g c t|≤3*O k:=by
     dsimp only[g];rw[cS,cS,show |m c| = 1 by dsimp[m];split_ifs<;>norm_num,bM,bx (en (by norm_num) o),dP (qd _)]
     exact sb (by positivity) (uy _)
    linarith
   intro j
   by_cases hj:j=d
   ·subst hj
    have gK:X (w t)=X (J j+(w t-c)):=(iq _ _).mpr fun i=>⟨f i,by simp[c,a,dx];ring⟩;have c0:U ((O k)⁻¹•(w t-c))<10:=by
     rw[aT,aJ (bY.mpr o.le),el o];linarith
    have a2:=er o0 j ((O k)⁻¹•(w t-c)) c0;rw[dW o.ne',<-gK,aT,aJ (bY.mpr o.le),aV,dQ,eW (ae o).ne'] at a2;rw[a2];nlinarith[ae o]
   ·have h6:6*O k<1/(3*(k:R)):=
     calc
      6*O k≤6*(1/(100*(k:R))):=au cV (by norm_num)
      _=6/(100*(k:R)):=by ring
      _<1/(3*(k:R)):=by rw[eJ (by positivity) (by positivity)];linarith
    have hg:G d (X (w t))<(1/(3*(k:R)))^2:=by
     have gK:X (w t)=X (J d+(w t-c)):=(iq _ _).mpr fun i=>⟨f i,by simp[c,a,dx];ring⟩;have c0:U ((O k)⁻¹•(w t-c))<10:=by
      rw[aT,aJ (bY.mpr o.le),el o];linarith
     have a2:=er cn d ((O k)⁻¹•(w t-c)) c0;rw[dW o.ne',<-gK,aT,aJ (bY.mpr o.le),aV,dQ,eW (ae o).ne'] at a2;rw[a2];nlinarith[bn (w t-c)]
    have hy:=f4 cn (Ne.symm hj) (X (w t)) hg;have h2:(2*O k)^2<(1/(3*(k:R)))^2:=by nlinarith
    exact bF h2 hy
  ·push Not at b1
   have a1:w t=b t:=by
    have h0:∀(j:A k)(n:S->Z),g (a j n) t=0:=fun j n=>by
     have gf:=b1 j n;have hA:dj ((U (b t-a j n))^2/(3*O k)^2)=0:=kM ((lK (ae (en (by norm_num) o))).mpr (by nlinarith));simp only[g,hA,dR]
    simp[w,h0]
   rw[a1];intro j;let n:S->Z:=fun i=>ch (b t i-J j i);have a2:G j (X (b t))=(U (b t-a j n))^2:=by
    rw[G,bC,b5 fY];refine cC rfl fun i _=>?_;have d2:(a j n i:a6)=(J j i:a6):=(d8 _ _).mpr ⟨n i,by simp[a,dx]⟩;have hq : |b t i-a j n i|≤1/2:=by
     have:b t i-a j n i=(b t i-J j i)-ch (b t i-J j i):=by
      simp[a,dx,n];ring
     rw[this];exact fa _
    change af (b t i:a6) (J j i:a6)^2=_;rw[<-d2,cU hq,an,ak,ak,dZ]
   rw[a2];have:=b1 j n;nlinarith[ae o]
 have b2:∀t∈Y (0:R) 1,U (aN w t)≤(1+2*dn)*U v:=by
  intro t _;have hz:bg w (v+(∑j:A k,∑n∈p,(m (a j n)*(3*O k)) *(aN dj ((U (b t-a j n))^2/(3*O k)^2) *(2*cv R (b t-a j n) v/(3*O k)^2)))•e) t:=by
   have h0:bg b v t:=by simpa[b] using ((d' t).smul_const v).const_add l
   have e1:bg (fun s=>∑j:A k,∑n∈p,g (a j n) s) (∑j:A k,∑n∈p,(m (a j n)*(3*O k)) *(aN dj ((U (b t-a j n))^2/(3*O k)^2) *(2*cv R (b t-a j n) v/(3*O k)^2))) t:=qD fun j _=>qD fun n _=>t7 l v (a j n) (m (a j n)*(3*O k)) (3*O k) t;exact h0.add (e1.smul_const e)
  rw[hz.deriv];refine (iP _ _).trans ?_;rw[aT,a3,cz,an]
  suffices hsum_le : |∑j:A k,∑n∈p,m (a j n)*(3*O k) *(aN dj ((U (b t-a j n))^2/(3*O k)^2) *(2*cv R (b t-a j n) v/(3*O k)^2))|≤2*dn*U v by linarith
  have c1:∀c:E,3*O k<U (b t-c) → aN dj ((U (b t-c))^2/(3*O k)^2)=0:=fun c hc=>by
   have h7:1<(U (b t-c))^2/(3*O k)^2:=(one_lt_div (by positivity)).mpr (by nlinarith);have hs:dj =ᶠ[𝓝 ((U (b t-c))^2/(3*O k)^2)] fun _=>(0:R):=by
    filter_upwards[iM h7] with u hu using kM hu.le
   rw[hs.deriv_eq];simp
  by_cases b1:∃d:A k,∃f∈p,U (b t-a d f)≤3*O k
  ·obtain⟨d,f,gw,hd⟩:=b1
   rw[jT d (fun j _ hj=>cH fun n _=>by
    rw[c1 _ (r t d f (by linarith) j n (fun h=>hj (ao ea h))).1];ring)
    (by simp),
    jT f (fun n _ hn=>by
     rw[c1 _ (r t d f (by linarith) d n (fun h=>hn (ao fy h))).1];ring)
     (fun h=>gz gw h)]
   set c:=a d f;have ha : |m c| = 1:=by dsimp[m];split_ifs<;>norm_num
   rw[cS,cS,ha,bM,bx (en (by norm_num) o),cS,hX,bx (ae (en (by norm_num) o)),cS,bx (by norm_num:(0:R)<2)]
   calc
    3*O k*(|aN dj _| * (2 * |cv R (b t-c) v| / (3*O k)^2)) ≤ 3*O k*(dn*(2*((3*O k)*U v)/(3*O k)^2)):=by
     gcongr
     . exact hl _
     . exact (oQ _ _).trans (c8 hd (bn v))
    _=2*dn*U v:=by field_simp
  ·push Not at b1
   rw[cH fun j _=>cH fun n hn=>by
    rw[c1 _ (b1 j n hn)];ring,gy]
   positivity
 exact sW s ab b0.1 b0.2 (fun t ht j=>by have:=d0 t ht j;nlinarith[ae o]) b2
def eA(i:S)(s:aq)(u:E):E4:=bL (wY i s u) (u i)
def e5(s:aq)(y:E):E4:=bL y (a7 s * √(1-2*aP ((U y)^2)))
def az{k:N}[K k](j:A k)(i:S)(s:aq)(u:E):ad k:=aD ((b7 o0 j i s).c.symm u)
def b4(k:N)[K k](j:A k)(s:aq)(y:E):ad k:=aD ((al (o0 (k:=k)) (J j) s).c.symm (J j+O k•y))
lemma lS(i:S)(s:aq):fX R ∞ (eA i s) (bP i):=fun u a=>(gJ.contDiff.contDiffAt.comp u ((lQ s a).prodMk ((EuclideanSpace.proj (𝕜:=R) i).contDiff.contDiffAt))).contDiffWithinAt
def du:a9 E:={y:E|3/2<(U y)^2/\U y<4}
lemma jI:bW du:=(a' P (bs.pow 2)).inter (a' bs P)
lemma lR(s:aq):fX R ∞ (e5 s) du:=fun y e=>by
 have b:dB R ∞ (fun z:E=>(U z)^2):=by
  have c:(fun z:E=>(U z)^2)=fun z=>∑l:S,z l^2:=by
   ext z;rw[bC,b5 fY];simp[an,ak]
  rw[c];exact je fun l _=>(EuclideanSpace.proj (𝕜:=R) l).contDiff.pow 2
 have a:0<1-2*aP ((U y)^2):=io.mpr e.1;have d:cw R ∞ (fun z:E=>a7 s * √(1-2*aP ((U z)^2))) y:=fq.mul ((rc a.ne').comp y (fq.sub (fq.mul (fj.contDiffAt.comp y b.contDiffAt))));exact (gJ.contDiff.contDiffAt.comp y (mR.prodMk d)).contDiffWithinAt
lemma uu(k:N)(j:A k)(i:S)(s:aq)(u:E): bd j i s u=bL (J j) 0+O k•eA i s u:=by
 ext l;fin_cases l<;>simp[bd,eA,bL]
lemma pC{k:N}(e:10≤k)(j:A k)(i:S)(s:aq){u:E}(f:u∈bP i): U (C R (bd j i s) u)=O k*U (C R (eA i s) u):=by
 have c:=dw e;have d:dA (eA i s) u:=((lS i s).contDiffAt (wc (gH i) f)).differentiableAt (by simp);have a:ek (bd j i s) (O k•C R (eA i s) u) u:=by
  have b:bd j i s=fun v=>bL (J j) 0+O k•eA i s v:=funext (uu k j i s);rw[b];exact (d.hasFDerivAt.const_smul (O k)).const_add _
 rw[a.fderiv,aT,aJ c.le]
lemma e4{k:N}(d:10≤k)(j:A k){y:E}(g:y∈du): J j+O k•y∈kw k (J j)/\b9 k (X (J j+O k•y))=aP ((U y)^2):=by
 have b:=dw d;have h:(0:R)<k:=f8.mpr (by omega);have a:=cW d
 have f:4*O k<1/(3*(k:R)):=
  calc
   4*O k≤4*(1/(100*(k:R))):=au a (by norm_num)
   _<1/(3*(k:R)):=by
    rw[eX,eJ (by positivity) (by positivity)];linarith
 have i:4*O k<1/4:=by
  have:1/(3*(k:R))<1/4:=ib (by norm_num) (by linarith[show (10:R)≤k from by exact_mod_cast d]);linarith
 have c:=er d j y (dJ g.2 (by norm_num));have e:G j (X (J j+O k•y))<(1/(3*(k:R)))^2:=by
  have l:(U y)^2<16:=by nlinarith[g.2,bn y]
  rw[c]
  calc
   O k^2*(U y)^2<O k^2*16:=by nlinarith[ae b]
   _=(4*O k)^2:=by ring
   _<(1/(3*(k:R)))^2:=eY f (by positivity) (by norm_num)
 have m:b9 k (X (J j+O k•y))=aP ((U y)^2):=by
  rw[jA d j _ e,c,pf _ (ae b).ne']
 refine⟨⟨?_,by
 rw[m];exact io.mpr g.1⟩,m⟩;rw[dy,bJ,c',aT,aJ b.le]
 calc
  O k*U y<O k*4:=n9 g.2 b
  _=4*O k:=eK _ _
  _<1/4:=i
lemma ky{k:N}(b:10≤k)(j:A k)(s:aq){y:E}(a:y∈du): b6 k s (J j+O k•y)=bL (J j) 0+O k•e5 s y:=by
 rw[b6,(e4 b j a).2];ext l;fin_cases l<;>(simp[e5,bL];try ring)
lemma pB{k:N}(n:10≤k)(j:A k)(s:aq){y:E}(o:y∈du): U (C R (b6 k s) (J j+O k•y))=U (C R (e5 s) y):=by
 have d:=dw n;set a:=J j+O k•y;let c:E->E:=fun x=>(O k)⁻¹•(x-J j);have b:c a=y:=by simp[c,a,ju d.ne']
 have f:aE c:=(P (y:=(O k)⁻¹)).smul (bI.sub P);have h:b6 k s =ᶠ[𝓝 a] fun x=>bL (J j) 0+O k•e5 s (c x):=by
  filter_upwards[f.continuousAt.eventually (wc jI (b.symm▸o))] with x p
  have i:x=J j+O k•c x:=by simp[c,dW d.ne']
  conv_lhs => rw[i]
  exact ky n j s p
 have l:dA (e5 s) y:=((lR s).contDiffAt (wc jI o)).differentiableAt (by simp);have e:ek c ((O k)⁻¹•ContinuousLinearMap.id R E) a:=((gB a).sub_const (J j)).const_smul (O k)⁻¹;have m:=(((b.symm▸l.hasFDerivAt).comp a e).const_smul (O k)).const_add (bL (J j) 0);have g:C R (b6 k s) a=C R (e5 s) y:=by
  refine h.fderiv_eq.trans (m.fderiv.trans ?_);ext v;simp[dW d.ne',b]
 exact ao iO g
lemma jO{k:N}[K k](j:A k)(i:S)(s:aq): (∀a∈bP i,∀b∈bP i,L (O k*af a b)≤br (az j i s a) (az j i s b))/\(∀(e:a9 E)(d:R),fZ R e->e⊆bP i->0≤d → (∀u∈e,U (C R (eA i s) u)≤d) → ∀a∈e,∀b∈e,br (az j i s a) (az j i s b)≤L (d*O k*af a b))/\(∀(f:ad k->R),bR (M3) M1 1 f->∀(u:E)(d:R),u∈bP i->0≤d->U (C R (eA i s) u)≤d → U (C R (fun v=>f (az j i s v)) u)≤d*O k*a8 f (az j i s u)):=by
 have o:=eP k;refine⟨fun a g b h=>?_,fun e d a3 a2 q r a g b h=>?_,fun f hf u d hu q r=>?_⟩
 ·refine (bB ?_).trans (j5 _ _)
  have x:((b7 o0 j i s).c.symm a).1=ax (bd j i s a):=(b7 o0 j i s).s a g;have a1:((b7 o0 j i s).c.symm b).1=ax (bd j i s b):=(b7 o0 j i s).s b h;refine cq ?_ (fv _ _);rw[bv,b5 (by positivity),aV,bJ,bC,b5 fY];have hz:((az j i s a).1.2-(az j i s b).1.2)^2 =O k^2*(a i-b i)^2:=by
   have h1:(az j i s a).1.2=O k*a i:=by
    change ((b7 o0 j i s).c.symm a).1.2=_;rw[x];simp[ax,bd,cX]
   have h2:(az j i s b).1.2=O k*b i:=by
    change ((b7 o0 j i s).c.symm b).1.2=_;rw[a1];simp[ax,bd,cX]
   rw[h1,h2];ring
  have y:∀l∈ci.erase i,O k^2*(a l-b l)^2 =af ((az j i s a).1.1 l) ((az j i s b).1.1 l)^2:=fun l z=>by
   have w:=(ev.mp z).1;have h1:(az j i s a).1.1 l=((J j l+O k*a l:R):a6):=by
    change ((b7 o0 j i s).c.symm a).1.1 l=_;rw[x];simp[ax,bd,cL,X,wY,w]
   have h2:(az j i s b).1.1 l=((J j l+O k*b l:R):a6):=by
    change ((b7 o0 j i s).c.symm b).1.1 l=_;rw[a1];simp[ax,bd,cL,X,wY,w]
   have b0:a l^2<2:=aW (eC (f:=fun m=>a m^2) (fun _ _=>aa _) z) (dJ g.2 (eO g.1).2);have b1:b l^2<2:=aW (eC (f:=fun m=>b m^2) (fun _ _=>aa _) z) (dJ h.2 (eO h.1).2);have t : |(J j l+O k*a l)-(J j l+O k*b l)|≤1/2:=by
    have ar : |a l|≤2:=bS.mpr ⟨by nlinarith,by nlinarith⟩;have ab : |b l|≤2:=bS.mpr ⟨by nlinarith,by
    nlinarith⟩;have h3:=f6 (o0 (k:=k));rw[show (J j l+O k*a l)-(J j l+O k*b l) =O k*(a l-b l) by ring,cS,bx o];have : |a l-b l|≤4:=by rw[bS] at ar ab ⊢;constructor<;>linarith
    nlinarith
   rw[h1,h2,cU t,ak];ring
  rw[hz,<-eB _ (fun l=>af ((az j i s a).1.1 l) ((az j i s b).1.1 l)^2) (bQ i),<-eB _ (fun l=>(U ((a-b) l))^2) (bQ i),jx,eg];have n:∑l∈ci.erase i,O k^2*(U ((a-b) l))^2 =∑l∈ci.erase i,af ((az j i s a).1.1 l) ((az j i s b).1.1 l)^2:=cC rfl fun l z=>by
   rw[an,ak,dZ];exact y l z
  have p:O k^2*(U ((a-b) i))^2=O k^2*(a i-b i)^2:=by
   rw[an,ak,dZ]
  rw[n,p];linarith[aa (af ((az j i s a).1.1 i) ((az j i s b).1.1 i))]
 ·exact ns (b7 o0 j i s) a3 a2 (aI q o.le) (fun u hu=>by
   change (U (C R (bd j i s) u))≤d*O k;rw[pC o0 j i s (a2 hu),eK d]
   exact au (r u hu) o.le) g h
 ·exact nt (b7 o0 j i s) hf hu (aI q o.le) (by
   change (U (C R (bd j i s) u))≤d*O k;rw[pC o0 j i s hu,eK d]
   exact au r o.le)
lemma kz{k:N}[K k](j:A k)(s:aq): (∀b∈du,∀d∈du,L (O k*af b d)≤br (b4 k j s b) (b4 k j s d))/\(∀(h:a9 E)(e:R),fZ R h->h⊆du->0≤e → (∀y∈h,U (C R (e5 s) y)≤e) → ∀b∈h,∀d∈h,br (b4 k j s b) (b4 k j s d)≤L (e*O k*af b d))/\(∀(f:ad k->R),bR (M3) M1 1 f->∀(y:E)(e:R),y∈du->0≤e->U (C R (e5 s) y)≤e → U (C R (fun z=>f (b4 k j s z)) y)≤e*O k*a8 f (b4 k j s y)):=by
 have n:=eP k;refine⟨fun b m d i=>?_,fun h e a3 a1 q u b m d i=>?_,fun f hf y e t q u=>?_⟩
 ·refine (bB ?_).trans (j5 _ _)
  have a2:((al (o0 (k:=k)) (J j) s).c.symm (J j+O k•b)).1 =ax (b6 k s (J j+O k•b)):=(al (o0 (k:=k)) (J j) s).s _ (e4 o0 j m).1;have c1:((al (o0 (k:=k)) (J j) s).c.symm (J j+O k•d)).1 =ax (b6 k s (J j+O k•d)):=(al (o0 (k:=k)) (J j) s).s _ (e4 o0 j i).1;refine cq ?_ (fv _ _);rw[bv,b5 (by positivity),aV,bJ,bC,b5 fY,eg];have w:∑l:S,O k^2*(U ((b-d) l))^2 =∑l:S,af ((b4 k j s b).1.1 l) ((b4 k j s d).1.1 l)^2:=cC rfl fun l _=>by
   have h1:(b4 k j s b).1.1 l=((J j l+O k*b l:R):a6):=by
    change ((al (o0 (k:=k)) (J j) s).c.symm _).1.1 l=_;rw[a2];simp[ax,b6,cL,X]
   have h2:(b4 k j s d).1.1 l=((J j l+O k*d l:R):a6):=by
    change ((al (o0 (k:=k)) (J j) s).c.symm _).1.1 l=_;rw[c1];simp[ax,b6,cL,X]
   have cV : |b l-d l|≤8:=(an _▸de (b-d) l).trans ((iR b d).trans (by linarith[m.2,i.2]));have h3:O k≤1/1000:=by
    have:=cW (o0 (k:=k));have cn:(10:R)≤k:=by exact_mod_cast o0
    exact this.trans (gF (by norm_num) (by linarith))
   have hd : |(J j l+O k*b l)-(J j l+O k*d l)|≤1/2:=by
    rw[show (J j l+O k*b l)-(J j l+O k*d l) =O k*(b l-d l) by ring,cS,bx n];nlinarith
   rw[h1,h2,cU hd,an,ak,ak,dZ];ring
  rw[w];linarith[aa ((b4 k j s b).1.2-(b4 k j s d).1.2)]
 ·let a:E->E:=fun y=>J j+O k•y
  have bf:fZ R (a '' h):=a3.affine_image {
   toFun:=a
   linear:=O k•LinearMap.id
   map_vadd':=fun p v=>by simp[a,vadd_eq_add,smul_add];abel}
  have ar:a '' h⊆(al (o0 (k:=k)) (J j) s).c.target:=by
   rintro _ ⟨y,t,rfl⟩;exact (e4 o0 j (a1 t)).1
  have c3:∀x∈a '' h,U (C R (b6 k s) x)≤e:=by
   rintro _ ⟨y,t,rfl⟩;rw[pB o0 j s (a1 t)];exact u y t
  have hd:=ns (al (o0 (k:=k)) (J j) s) bf ar q c3 (ew a m) (ew a i);have r:af (a b) (a d)=O k*af b d:=by
   simp[a,bJ,<-smul_sub,aT,aJ n.le]
  rw[r,<-e3] at hd;exact hd
 ·let g:E->R:=fun x=>f (aD ((al (o0 (k:=k)) (J j) s).c.symm x))
  let a:E->E:=fun z=>J j+O k•z;have o:=(e4 o0 j t).1;have b0:dA g (a y):=by
   have bi:ex (M3) M1 f (b4 k j s y):=(hf _).mdifferentiableAt cG;have ab:ex (M3) (M3) (fun x=>aD ((al (o0 (k:=k)) (J j) s).c.symm x)) (a y):=(dt (al (o0 (k:=k)) (J j) s) o).mdifferentiableAt (by simp);exact (bi.comp (a y) ab).differentiableAt
  have b2:ek a (O k•ContinuousLinearMap.id R E) y:=((gB y).const_smul (O k)).const_add (J j);have b1:C R (g∘a) y=(C R g (a y)).comp (O k•ContinuousLinearMap.id R E):=(b0.hasFDerivAt.comp y b2).fderiv;have c0:U (C R g (a y))≤e*a8 f (b4 k j s y):=nt (al (o0 (k:=k)) (J j) s) hf o q (by change (U (C R (b6 k s) (a y)))≤e;rw[pB o0 j s t];exact u);change (U (C R (g∘a) y))≤_;rw[b1];refine (qj _ _).trans ?_;rw[aT,aJ n.le,uH,cz]
  calc
   (U (C R g (a y)))*O k≤(e*a8 f (b4 k j s y))*O k:=c8 c0 n.le
   _=e*O k*a8 f (b4 k j s y):=by ring
lemma jF{k:N}[K k](j:A k)(s:aq){y:E}(r:2≤(U y)^2)(e:U y<4): b4 k j s y=D k s (J j+O k•y):=by
 have t:y∈du:=⟨by linarith,e⟩;have a:10≤k:=o0;have g:=dw a;have p:(0:R)<k:=f8.mpr (by omega);have b:=cW a
 have u:4*O k<1/(3*(k:R)):=
  calc
   4*O k≤4*(1/(100*(k:R))):=au b (by norm_num)
   _<1/(3*(k:R)):=by
    rw[eX,eJ (by positivity) (by positivity)];linarith
 have d:=er a j y (dJ e (by norm_num));have f:∀q:A k,2*O k^2≤G q (X (J j+O k•y)):=by
  intro q
  by_cases n:q=j
  . subst n;rw[d];nlinarith[ae g]
  ·have v:O k*U y<1/(3*(k:R)):=by
    have:=n9 e g;linarith
   have o:G j (X (J j+O k•y))<(1/(3*(k:R)))^2:=by
    rw[d,<-aV];exact eY v (by positivity) (by norm_num)
   have i:=f4 a (Ne.symm n) _ o;have l:2*O k^2≤(1/(3*(k:R)))^2:=by nlinarith[ae g]
   exact l.trans i
 have h:((al a (J j) s).c.symm (J j+O k•y)).1 =ax (b6 k s (J j+O k•y)):=(al a (J j) s).s _ (e4 a j t).1;apply Subtype.ext;change ((al a (J j) s).c.symm _).1=_;rw[h,ky a j s t];simp only[D,bh f,e5,cd r,dR,e',k4,cz];apply Prod.ext
 ·exact funext fun m=>by
   fin_cases m <;>exact (hD (N:=qf (1:R)) _ _).symm
 . simp[ax,bL,cB,eK];rfl
def di:a9 (E × R):={p:E × R|U p.1≤3/\p.2^2+2*aP ((U p.1)^2)=1}
lemma kG{k:N}[K k](j:A k){q:ad k}(x:G j q.1.1≤9*O k^2): ∃p∈di,q.1=(X (J j+O k•p.1),O k*p.2)/\(U p.1)^2=G j q.1.1/O k^2:=by
 have c:=eP k
 have f:∀l:S,∃d:R,((J j l+d:R):a6)=q.1.1 l/\
  |d| = af (q.1.1 l) (J j l:a6):=fun l=>by
  obtain⟨r,v⟩:=fz (q.1.1 l-(J j l:a6));set d:=r-ch r;have i:(d:a6)=q.1.1 l-(J j l:a6):=by
   rw[(d8 d r).mpr ⟨-ch r,by simp[d]⟩];exact v
  refine⟨d,by rw[hD _ (J j l) d,i,g2],?_⟩;have n:af (d:a6) ((0:R):a6) = |d|:=by
   simpa using cU (a:=d) (b:=0) (by simpa using fa r)
  rw[<-n,i,lg,bJ,e',<-bJ]
 choose d hd using f
 let y:E:=tL fun l=>(O k)⁻¹*d l;have e:(U y)^2=G j q.1.1/O k^2:=by
  rw[bC,b5 fY,G,mU,<-dQ,eg];refine cC rfl fun l _=>?_;simp only[y,bV,an,ak,aV,<-ak (d l),(hd l).2]
 have t:U y≤3:=cq (by rw[e,eV (ae c)];linarith) (by norm_num);have o:X (J j+O k•y)=q.1.1:=funext fun l=>by
  simp only[X,dd,dz,y,bV,bo,eW c.ne',(hd l).1]
 let w:R:=(O k)⁻¹*q.1.2;have m:w^2+2*aP ((U y)^2)=1:=by
  have h:G j q.1.1<(1/(3*(k:R)))^2:=aW x (by
   have:=ef (o0 (k:=k));nlinarith[ae c])
  have z:b9 k q.1.1=aP ((U y)^2):=by
   rw[jA o0 j q.1.1 h,e]
  have g:=q.2;simp only[Fk,z] at g;have s:q.1.2=O k*w:=by simp[w,eW c.ne']
  rw[s,aV] at g;have u:0<O k^2:=ae c;nlinarith
 exact⟨(y,w),⟨t,m⟩,Prod.ext o.symm (by simp[w,eW c.ne']),e⟩
lemma t6{k:N}[K k](j:A k){q:ad k}{p:E × R}(e:p∈di)(l:q.1=(X (J j+O k•p.1),O k*p.2))(h:p.2≠0): p.1∈du/\b4 k j (dD (p.2)) p.1=q:=by
 have o:=eP k;have n:0<p.2^2:=ic h;have a:p.1∈du:=⟨io.mp (by linarith[e.2]),aW e.1 (by norm_num)⟩;refine⟨a,?_⟩;let s:=dD (p.2);have d:((al (o0 (k:=k)) (J j) s).c.symm (J j+O k•p.1)).1 =ax (b6 k s (J j+O k•p.1)):=(al (o0 (k:=k)) (J j) s).s _ (e4 o0 j a).1;apply Subtype.ext;change ((al (o0 (k:=k)) (J j) s).c.symm _).1=q.1;rw[d,ky o0 j s a,l];have g : √(1-2*aP ((U p.1)^2)) = |p.2|:=by
  rw[show 1-2*aP ((U p.1)^2)=p.2^2 by linarith[e.2],hG]
 have f:a7 s * |p.2| = p.2:=by
  rcases fE h with i|b
  . simp[s,fh (cF.mpr i.le),a7,eI i]
  . simp[s,fi b,a7,bx b]
 ext:1
 . ext m;fin_cases m<;>simp[ax,e5,bL,bT,B,X]
 ·simp only[ax,e5,bL,cB,dd,dz,bV,gp,bo,gg,g]
  calc
   O k*(a7 s * |p.2|)=O k*(a7 s * |p.2|):=rfl
   _=O k*p.2:=by rw[f]
lemma uw{k:N}[K k](j:A k)(i:S)(s:aq){q:ad k}{p:E × R}(o:p∈di)(t:q.1=(X (J j+O k•p.1),O k*p.2))(n : |p.2| < 1)(hi:0<a7 s*p.1 i): let u:E:=tL fun l=>if l=i then p.2 else p.1 l;u∈bP i/\wY i s u=p.1/\az j i s u=q:=by
 intro u;have f:(U p.1)^2=aO p.2:=(gL n).mp o.2;have b:aC i u=(U p.1)^2-p.1 i^2:=by
  have r:(U p.1)^2=p.1 i^2+∑l∈ci.erase i,p.1 l^2:=by
   rw[bC,b5 fY,<-eB _ _ (bQ i)];simp[an,ak]
  have w:aC i u=∑l∈ci.erase i,p.1 l^2:=cC rfl fun l h=>by simp[u,(ev.mp h).1]
  linarith
 have m:0<p.1 i^2:=ic fun v=>by rw[v,dR] at hi;exact lD 0 hi
 have a:u i=p.2:=by simp[u]
 have d:u∈bP i:=⟨by rwa[a],by rw[a,b,<-f];linarith⟩;have g:wY i s u=p.1:=by
  ext l;by_cases h:l=i
  ·subst h
   simp only[wY,bV,↓reduceIte,a,b,<-f,show (U p.1)^2-((U p.1)^2-p.1 l^2)=p.1 l^2 by ring,hG]
   cases s<;>simp only[a7,↓reduceIte,eQ] at hi ⊢
   . rw[eI (by linarith)];ring
   . rw[bx (by linarith),bM]
  . simp[wY,u,h]
 refine⟨d,g,?_⟩;have e:((b7 o0 j i s).c.symm u).1=ax (bd j i s u):=(b7 o0 j i s).s u d;apply Subtype.ext;change ((b7 o0 j i s).c.symm u).1=q.1;rw[e,t];simp[ax,bd,cL,cX,g,a]
def cQ(k:N):a9 (ad k):={q:ad k|q.1.2<0}
lemma nE(k:N):bW (cQ k):=a' (d6.comp cy) P
def eu(k:N):E:=B (1/(2*(k:R))) (1/(2*(k:R))) (1/(2*(k:R)))
lemma nQ{k:N}(r:10≤k)(j:A k): (3*O k)^2≤G j (X (eu k)):=by
 have o:(0:R)<k:=f8.mpr (by omega);have b:=cW r;have i:1/(2*(k:R))≤af (eu k 0:a6) (J j 0:a6):=by
  set a:=eu k 0-J j 0;let n:Z:=ch a;have q : |a-n|≤1/2:=fa a;have h:af (eu k 0:a6) (J j 0:a6) = |a-n|:=by
   have s:((J j 0+(n:R):R):a6)=(J j 0:a6):=(d8 _ _).mpr ⟨n,by ring⟩;rw[<-s,cU (by convert q using 2;dsimp[a];ring)];congr 1;dsimp[a];ring
  rw[h];let m:Z:=1-2*((j 0:N):Z)-2*((k:Z)*n);have e:m≠0:=fun u=>by
   have:m % 2=1:=by dsimp[m];omega
   omega
  have g:(1:R)≤|(m:R)|:=by exact_mod_cast iw e
  have p:a-(n:R)=(m:R)/(2*(k:R)):=by
   simp only[a,eu,B,J,m,bV,fm];push_cast;field_simp
  have c:0<2*(k:R):=by positivity
  rw[p,hX,bx c];exact g5 g c.le
 have t:3*O k≤1/(2*(k:R)):=
  calc
   3*O k≤3*(1/(100*(k:R))):=au b (by norm_num)
   _≤1/(2*(k:R)):=by
    rw[eX,kb (by positivity) (by positivity)];linarith
 have d:0≤3*O k:=aI (by norm_num) (dw r).le
 calc
  (3*O k)^2≤(1/(2*(k:R)))^2:=aK d t 2
  _≤af (eu k 0:a6) (J j 0:a6)^2:=aK (by positivity) i 2
  _≤G j (X (eu k)):=eC (f:=fun l:S=>af (eu k l:a6) (J j l:a6)^2) (fun _ _=>aa _) (bQ 0)
lemma jJ{k:N}[K k](s:aq){q:ad k}(hq:0<a7 s*q.1.2): g1 {n:ad k|0<a7 s*n.1.2} q (D k s (eu k)):=by
 obtain⟨_,_,v⟩:=pv;have g:=eP k;have a:{n:ad k|n.1.2=a7 s*O k} ⊆{n:ad k|0<a7 s*n.1.2}:=fun n (cn:n.1.2=_)=>by
  change 0<a7 s*n.1.2;rw[cn,<-e3,<-sq,eM,bM];exact g
 by_cases h:∀j:A k,(3*O k)^2≤G j q.1.1
 ·choose t ht using fun l:S=>fz (q.1.1 l)
  let x:E:=tL t;have ab:X x=q.1.1:=funext ht;have c0:∀j:A k,(3*O k)^2≤G j (X x):=fun j=>ab.symm▸h j;have z:∀j:A k,2*O k^2≤G j (X x):=fun j=>by
   have:=c0 j;nlinarith[ae g]
  have d1:q=D k s x:=by
   have hb:b9 k q.1.1=0:=cH fun j _=>cd ((ce (ae g)).mpr (ab▸z j));have c1:=q.2;simp only[Fk,hb,dR,dU] at c1;have hz:q.1.2=a7 s*O k:=by
    cases s<;>simp only[a7,↓reduceIte,eQ] at hq ⊢<;>nlinarith
   apply Subtype.ext;simp only[D,bh z];exact Prod.ext ab.symm hz
  rw[d1];exact (v k s x (eu k) c0 (nQ (o0 (k:=k)))).2.mono a
 ·push Not at h;obtain⟨j,hj⟩:=h
  obtain⟨p,hp,b2,_⟩:=kG j (by linarith:G j q.1.1≤9*O k^2);have a2:0<a7 s*p.2:=by
   have hz:q.1.2=O k*p.2:=ao fy b2;rw[hz] at hq;nlinarith
  have a3:p.2≠0:=fun h0=>by rw[h0,dR] at a2;exact lD 0 a2
  have a1:dD (p.2)=s:=by
   cases s<;>simp only[a7,↓reduceIte,eQ] at a2 ⊢
   . exact fh (by linarith)
   . exact fi (by linarith)
  obtain⟨w,r⟩:=t6 j hp b2 a3;rw[a1] at r;have o:0<U p.1:=gd.mpr fun h0=>by have:=w.1;simp[h0] at this;linarith
  let d:E:=(3/U p.1)•p.1;have b:U d=3:=by
   rw[aT,aJ (by positivity),fC _ o.ne']
  let c:R->E:=fun t=>(1-t+t*(3/U p.1))•p.1;have f:∀t∈Y (0:R) 1,c t∈du:=fun t ht=>by
   have d3:1≤3/U p.1:=(lK o).mpr hp.1;have m:1≤1-t+t*(3/U p.1)/\1-t+t*(3/U p.1)≤3/U p.1:=⟨by nlinarith[ht.1,ht.2],by nlinarith[ht.1,ht.2]⟩;have bi:U (c t)=(1-t+t*(3/U p.1))*U p.1:=by
    rw[aT,aJ (by linarith)]
   refine⟨?_,?_⟩
   ·rw[bi,aV]
    exact bF w.1 (kj (aa _) (by nlinarith[m.1]))
   ·rw[bi]
    calc
     (1-t+t*(3/U p.1))*U p.1≤(3/U p.1)*U p.1:=c8 m.2 o.le
     _=3:=fC _ o.ne'
     _<4:=by norm_num
  have ar:aE (fun t:f0=>b4 k j s (c t.1)):=by
   have d0:aE (fun t:f0=>J j+O k•c t.1):=(P (y:=J j)).add ((P (y:=O k)).smul ((((P (y:=(1:R))).sub cy).add (cy.mul P)).smul P));exact (al (o0 (k:=k)) (J j) s).c.symm.continuousOn.comp_continuous d0 fun t=>(e4 o0 j (f t.1 t.2)).1
  have bf:g1 {n:ad k|0<a7 s*n.1.2} q (D k s (J j+O k•d)):=by
   refine⟨{
    toFun:=fun t=>b4 k j s (c t.1)
    continuous_toFun:=ar
    source':=by simpa[c] using r
    target':=by
     have d2:c 1=d:=by simp[c,d]
     change b4 k j s (c 1)=_
     rw[d2];exact jF j s (by rw[b];norm_num) (by rw[b];norm_num)},
    fun t=>?_⟩
   have u:=(e4 o0 j (f t.1 t.2)).1;have b0:((al (o0 (k:=k)) (J j) s).c.symm (J j+O k•c t.1)).1 =ax (b6 k s (J j+O k•c t.1)):=(al (o0 (k:=k)) (J j) s).s _ u;change 0<a7 s*((al (o0 (k:=k)) (J j) s).c.symm _).1.2;rw[b0];simp only[ax,b6,cX];have c3:a7 s*(a7 s*O k * √(1-2*b9 k (X (J j+O k•c t.1)))) =a7 s^2*(O k * √(1-2*b9 k (X (J j+O k•c t.1)))):=by ring
   rw[c3,eM,bM];exact en g (fU.mpr u.2)
  have e:∀j':A k,(3*O k)^2≤G j' (X (J j+O k•d)):=by
   intro j';have i:=er o0 j d (by rw[b];norm_num);rw[b] at i
   by_cases b1:j'=j
   . subst b1;rw[i];linarith
   ·have h3:=ef (o0 (k:=k))
    have cV:G j (X (J j+O k•d))<(1/(3*(k:R)))^2:=by
     rw[i];nlinarith[ae g]
    have:=f4 o0 (Ne.symm b1) _ cV;nlinarith[ae g]
  exact bf.trans ((v k s _ (eu k) e (nQ (o0 (k:=k)))).2.mono a)
lemma mb{k:N}[K k]{q:ad k}(y:q.1.2=0): ∃(j:A k)(i:S)(s:aq)(a:E),a∈bP i/\a i=0/\aC i a≤1/\az j i s a=q:=by
 have d:=eP k;have o:∃j:A k,G j q.1.1≤9*O k^2:=by
  by_contra b;push Not at b
  have hb:b9 k q.1.1=0:=cH fun j _=>cd ((ce (ae d)).mpr (by nlinarith[b j,ae d]));have r:=q.2;simp only[Fk,y,hb] at r;nlinarith[ae d]
 obtain⟨j,z⟩:=o;obtain⟨p,v,h,_⟩:=kG j z;have c:p.2=0:=by
  have:q.1.2=O k*p.2:=ao fy h;rw[y] at this;exact (mul_eq_zero.mp this.symm).resolve_left d.ne'
 have w:(U p.1)^2=3/2:=by
  rw[<-kL,<-c];exact (gL (by rw[c];norm_num)).mp v.2
 have m:∃i:S,1/2≤p.1 i^2:=by
  by_contra b;push Not at b
  have:(U p.1)^2=p.1 0^2+p.1 1^2+p.1 2^2:=by
   rw[bC,b5 fY,cR];simp[an,ak]
  linarith[b 0,b 1,b 2]
 obtain⟨i,x⟩:=m;have t:p.1 i≠0:=fun h0=>by rw[h0] at x;norm_num at x
 let s:aq:=dD (p.1 i);have u:0<a7 s*p.1 i:=by
  rcases fE t with hn|e
  . simp[s,fh (cF.mpr hn.le),a7];linarith
  . simp[s,fi e,a7];linarith
 obtain⟨g,_,f⟩:=uw j i s v h (by rw[c];norm_num) u;set a:E:=tL fun l=>if l=i then p.2 else p.1 l;have n:aC i a≤1:=by
  have a1:(U p.1)^2=p.1 i^2+aC i a:=by
   rw[bC,b5 fY,<-eB _ _ (bQ i),aC];congr 1
   . simp[an,ak]
   ·exact cC rfl fun l hl=>by
     simp[a,(ev.mp hl).1,an,ak]
  linarith
 exact⟨j,i,s,a,g,by simp[a,c],n,f⟩
lemma lX(k:N)[K k]: gA (cQ k)={q:ad k|q.1.2=0}:=by
 have y:=eP k;ext q;constructor
 ·intro hq
  have v:q.1.2≤0:=closure_minimal (fun(q':ad k)(r:q'.1.2<0)=>r.le) (cb (d6.comp cy) P) hq.1;have gC:¬q.1.2<0:=fun w=>hq.2 ((nE k).interior_eq.symm▸w);exact eq_of_le_of_not_lt v gC
 ·intro (hz:q.1.2=0)
  refine⟨mem_closure_iff.mpr fun h u a2=>?_,?_⟩
  ·obtain⟨j,i,s,g,f,z,_,m⟩:=mb hz
   let a:R->E:=fun t=>g+t•aU i (1:R);have e:aE a:=P.add (bI.smul P);have b:a 0=g:=by simp[a]
   have d:dl (az j i s∘a) 0:=fO ((b7 o0 j i s).c.symm.continuousOn.continuousAt (wc (gH i) (b.symm▸f))) e.continuousAt;have o:=d.eventually (wc u (show az j i s (a 0)∈h by rwa[b,m]));have n:=e.continuousAt.eventually (wc (gH i) (b.symm▸f));obtain⟨δ,a3,p⟩:=vN.mp (Filter.inter_mem o n);set t:R:=-(δ/2);have ht:t∈bw (0:R) δ:=by
    rw[dy,mE,e',eI (by dsimp[t];linarith)];dsimp[t];linarith
   obtain⟨x,a1⟩:=p ht;refine⟨az j i s (a t),x,?_⟩;have l:((b7 o0 j i s).c.symm (a t)).1=ax (bd j i s (a t)):=(b7 o0 j i s).s (a t) a1;change ((b7 o0 j i s).c.symm (a t)).1.2<0;rw[l];simp only[ax,bd,cX,a,dd,dz,ra,↓reduceIte,z,gg,bo,cz];exact mul_neg_of_pos_of_neg y (by dsimp[t];linarith)
  . rw[(nE k).interior_eq];change ¬q.1.2<0;linarith
lemma ps(k:N)[K k]: bR (M3) M1 ∞ (fun q:ad k=>q.1.2):=fun q=>by
 set P₀:=ca o0 (av q);rw[oS];refine⟨(d6.comp cy).continuousAt,?_⟩;have a:P₀.c (av q)∈P₀.c.target:=P₀.c.map_source (ck o0 _);have b:cw R ∞ (nT∘P₀.l) (P₀.c (av q)):=nT.contDiff.contDiffAt.comp _ (P₀.d.contDiffAt (P₀.c.open_target.mem_nhds a))
 refine b.contDiffWithinAt.congr_of_eventuallyEq ?_ (by
  change (P₀.c.symm (P₀.c (av q))).1.2=cB (P₀.l (P₀.c (av q)))
  rw[P₀.s _ a];rfl)
 filter_upwards[sf (P₀.c.open_target.mem_nhds a)] with u e
 change (P₀.c.symm u).1.2=cB (P₀.l u);rw[P₀.s u e];rfl
lemma w7(k:N)[K k]:su (cQ k):=by
 have w:=eP k;have y:(D k F (eu k))∈cQ k:=by
  have ar:∀j:A k,2*O k^2≤G j (X (eu k)):=fun j=>by
   have:=nQ (o0 (k:=k)) j;nlinarith[ae w]
  change (D k F (eu k)).1.2<0;simp only[D,bh ar,a7,eQ,↓reduceIte];change (-1:R)*O k<0;linarith
 have a2:rn (cQ k):=by
  refine⟨D k F (eu k),y,fun q hq=>?_⟩;have hj:=jJ F (q:=q) (by simp[a7];exact hq);exact (hj.mono fun q' v=>by simp[a7] at v;exact v).symm
 refine⟨nE k,a2.isConnected,fun p hp=>⟨c4,isOpen_univ,eE p,fun q:ad k=>q.1.2,ps k,?_,by ext q;simp[cQ],by
 rw[lX];ext q;simp⟩⟩;rw[lX] at hp;obtain⟨j,i,s,l,h,ab,_,g⟩:=mb hp;intro h0;let f:ad k->R:=fun q=>q.1.2;let a:R->E:=fun t=>l+t•aU i (1:R);have m:dB R ∞ a:=dH.add (g3.smul dH);have n:a 0=l:=by simp[a]
 have a3:(f∘az j i s∘a) =ᶠ[𝓝 (0:R)] fun t=>O k*t:=by
  filter_upwards[m.continuous.continuousAt.eventually (wc (gH i) (n.symm▸h))] with t ht
  have u:((b7 o0 j i s).c.symm (a t)).1=ax (bd j i s (a t)):=(b7 o0 j i s).s (a t) ht;change ((b7 o0 j i s).c.symm (a t)).1.2=O k*t;rw[u];simp[ax,bd,cX,a,ab]
 have b:ex (M3) M1 f (az j i s (a 0)):=by
  rw[show az j i s (a 0)=p by simp[a,g]];exact (ps k p).mdifferentiableAt (by simp)
 have e:ex M1 (M3) (az j i s∘a) 0:=((dt (b7 o0 j i s) (n.symm▸h)).mdifferentiableAt (by simp)).comp 0 (m.contDiffAt.differentiableAt (by simp)).mdifferentiableAt;have x:=lF (0:R) b e;have d:b8 (M3) M1 f ((az j i s∘a) 0)=0:=by
  rw[show (az j i s∘a) 0=p by simp[mq,a,g]];exact h0
 rw[d,uL] at x;have a1:aN (f∘az j i s∘a) 0=O k:=by
  rw[a3.deriv_eq];simp
 have z:aN (f∘az j i s∘a) 0=0:=by
  have hm:b8 M1 M1 (f∘az j i s∘a) 0 = i5 R (eb M1 M1 0 (f∘az j i s∘a)) (fV M1) (dV M1 (0:R) 0):=cu (b.comp 0 e);have h1:(b8 M1 M1 (f∘az j i s∘a) 0) 1=0:=by rw[x];rfl
  have h2:=(ao (fun o:aS M1 (0:R) →L[R] aS M1 ((f∘az j i s∘a) 0)=>(o 1:R)) hm).symm.trans h1;have r : ⇑(iC R)=id:=rfl;simp only[eb,dV,fS,fT,fF,gc,fW,g8,js,jm,r,gn,gm] at h2;exact h2
 exact w.ne (z.symm.trans a1)
instance instConnectedSpaceXkR (k:N) [K k]:ConnectedSpace (ad k):=by
 have a:10≤k:=o0;have b2:=dw a;refine connectedSpace_iff_univ.mpr (vz ?_);set h:=D k F (eu k);set n:=D k T (eu k);have g:lr h n:=by
  let d:A k:=fun _=>⟨0,by omega⟩;let u:R->E:=fun t=>B t 0 0;have r:∀t∈Y (-1/2:R) (1/2),u t∈bP 0:=fun t v=>by
   have b : |t| < 1:=ct.mpr ⟨by linarith[v.1],by linarith[v.2]⟩;refine⟨by simpa[u,B] using b,?_⟩;have z:aC 0 (u t)=0:=by
    simp[aC,jh (bQ (0:S)),cR,u,B]
   rw[z];linarith[fN (show |(u t) 0| < 1 by simpa[u,B] using b)]
  let c:R->E:=fun s=>u (-1/2+s);have f:∀s∈Y (0:R) 1,c s∈bP 0:=fun s hs=>r _ ⟨by linarith[hs.1],by
  linarith[hs.2]⟩
  have e:aE (fun s:f0=>az d 0 T (c s.1)):=(b7 a d 0 T).c.symm.continuousOn.comp_continuous ((g' 2 (fun _:S=>R)).comp (i4 fun i=>by
   fin_cases i;exacts [P.add cy,P,P])) fun s=>f s.1 s.2
  have w:lr (az d 0 T (c 0)) (az d 0 T (c 1)):=⟨{
   toFun:=fun s=>az d 0 T (c s.1)
   continuous_toFun:=e,source':=rfl,target':=rfl}⟩
  have b1:(az d 0 T (c 0)).1.2<0:=by
   have a2:((b7 a d 0 T).c.symm (c 0)).1=ax (bd d 0 T (c 0)):=(b7 a d 0 T).s _ (f 0 ⟨bz,bN⟩);change ((b7 a d 0 T).c.symm (c 0)).1.2<0;rw[a2];simp[ax,bd,cX,c,u,B];linarith
  have b0:0<(az d 0 T (c 1)).1.2:=by
   have o:((b7 a d 0 T).c.symm (c 1)).1=ax (bd d 0 T (c 1)):=(b7 a d 0 T).s _ (f 1 ⟨bN,bz⟩);change 0<((b7 a d 0 T).c.symm (c 1)).1.2;rw[o];simp[ax,bd,cX,c,u,B];linarith
  have ar:lr h (az d 0 T (c 0)):=((jJ F (by simp[a7];linarith)).joined).symm;have a1:lr (az d 0 T (c 1)) n:=(jJ T (by simp[a7];linarith)).joined;exact (ar.trans w).trans a1
 refine⟨h,eE _,fun q _=>?_⟩;rcases pd q.1.2 0 with hn|hz|hp
 . exact p8.mpr (jJ F (by simp[a7];exact hn)).joined.symm
 ·obtain⟨j,i,s,m,_,y,_,p⟩:=mb hz
  let c:R->E:=fun t=>m+(-(1/2)*t)•aU i (1:R);have f:∀t∈Y (0:R) 1,c t∈bP i:=fun t v=>by
   have ab:c t i = -(1/2)*t:=by simp[c,y]
   have b : |c t i| < 1:=by rw[ab];exact ct.mpr ⟨by linarith[v.2],by
   linarith[v.1]⟩
   have z:aC i (c t)=aC i m:=cC rfl fun l hl=>by
    simp[c,(ev.mp hl).1]
   exact⟨b,by rw[z];linarith[fN b]⟩
  have e:aE (fun t:f0=>az j i s (c t.1)):=(b7 a j i s).c.symm.continuousOn.comp_continuous (P.add ((P.mul cy).smul P)) fun t=>f t.1 t.2
  have a3:lr q (az j i s (c 1)):=⟨{
   toFun:=fun t=>az j i s (c t.1),continuous_toFun:=e
   source':=by simpa[c] using p,target':=rfl}⟩
  have x:(az j i s (c 1)).1.2<0:=by
   have o:((b7 a j i s).c.symm (c 1)).1=ax (bd j i s (c 1)):=(b7 a j i s).s _ (f 1 ⟨bN,bz⟩);change ((b7 a j i s).c.symm (c 1)).1.2<0;rw[o];simp[ax,bd,cX,c,y];linarith
  exact p8.mpr ((jJ F (by simp[a7];exact x)).joined.symm.trans a3.symm)
 . exact p8.mpr (g.trans (jJ T (by simp[a7];exact hp)).joined.symm)
abbrev E2:=cr R (F2)
def es(i:S)(v:E2):E:=match i with
 | 0 => B 0 (v 0) (v 1)
 | 1 => B (v 0) 0 (v 1)
 | 2 => B (v 0) (v 1) 0
lemma kv(i:S)(v:E2): (es i v) i=0/\aC i (es i v)=(U v)^2:=by
 have a:(U v)^2=v 0^2+v 1^2:=by
  rw[bC,b5 fY,kS];simp[an,ak]
 fin_cases i <;>simp[es,B,aC,jh (bQ _),cR,a]
lemma sJ(i:S)(a b:E2):af (es i a) (es i b)=af a b:=by
 refine (eZ fr fr).mp ?_;simp only[bJ,bC,cR,kS,an,ak]
 fin_cases i<;>simp[es,B]
lemma tR{b:Type*}[jr b][gx b][jq b]{a:a9 b}(h:H 2 a<⊤):rM a=0:=by
 have c:(0:V)<H 2 (bw (0:E2) 1):=by
  rw[nN 2];exact Metric.measure_ball_pos (M:bD E2) (0:E2) ie
 unfold rM;unfold H at c h ⊢;rw[gS,bo] at c h ⊢;have f:L (l4 (M:bD (cr R (F2))) (dk ((2:N):R)))≠0:=fun i=>by
  rw[i,k3] at c;exact lD 0 c
 have g:dk ((2:N):R) a<⊤:=kl.mpr fun d=>by rw[d,kO f] at h;exact lD ⊤ h
 have e:dk ((3:N):R) a=0:=(vK (by norm_num:((2:N):R)<((3:N):R)) a).resolve_right g.ne;rw[e,dR]
lemma sM: ∃C_area:R,0<C_area/\∀(k:N) [K k],(wd (H 2 (gA (cQ k))))≤C_area*O k/\rM (gA (cQ k))=0:=by
 let K3:S->a9 E:=fun i=>{u:E | |u i|≤1/4/\aC i u≤11/10};have m:∀i,K3 i⊆bP i:=fun i u n=>⟨by linarith[n.1],aW n.2 (bF (by norm_num) (fN (by linarith[n.1])))⟩;have o:∀i,fZ R (K3 i):=fun i=>by
  intro u n v hv a b ha hb e2;refine⟨?_,?_⟩
  ·simp only[dd,dz,bo]
   exact (oP _ _).trans (by
    rw[cS,cS,dP ha,dP hb]
    nlinarith[n.1,hv.1])
  ·calc
    aC i (a•u+b•v) ≤ a*aC i u+b*aC i v:=by
     simp only[aC,eg,<-gO];refine d4 fun l _=>?_;simp only[dd,dz,bo];have:a*u l^2+b*v l^2-(a*u l+b*v l)^2 =a*b*(u l-v l)^2:=by
      have d1:b=1-a:=by linarith
      subst d1;ring
     nlinarith[aa (u l-v l),aI ha hb]
    _≤a*(11/10)+b*(11/10):=cx (au n.2 ha) (au hv.2 hb)
    _=11/10:=by linarith
 have t:∀i,eG (K3 i):=fun i=>(gD (0:E) 2).of_isClosed_subset ((cb (iI.comp (ba 2 _ i)) P).inter (cb (ka _ fun l _=>(ba 2 _ l).pow 2) P)) fun u n=>by
  rw[gZ,g4];refine cq ?_ (by norm_num);rw[bC,b5 fY,<-eB _ _ (bQ i)];have df : |u i|≤1/4:=n.1;have dp:u i^2≤1/16:=by rw[<-ak];nlinarith[bX (u i)]
  have ho:∑l∈ci.erase i,(U (u l))^2=aC i u:=cC rfl fun _ _=>by rw[an,ak]
  have f1:aC i u≤11/10:=n.2;rw[ho,an,ak];linarith
 have c1:∀(i:S)(s:aq),∃c:R,1≤c/\ ∀u∈K3 i,U (C R (eA i s) u)≤c:=fun i s=>by
  have hc:aA (fun u=>U (C R (eA i s) u)) (K3 i):=fun u n=>((((lS i s).contDiffAt (wc (gH i) (m i n))).of_le (by simp:(1:lu ENat)≤(⊤:ENat))).continuousAt_fderiv cG).norm.continuousWithinAt;obtain⟨a3,hM⟩:=wa (t i) hc;exact⟨max 1 a3,cJ _ _,fun u n=>(jv (hM u n)).trans (cE _ _)⟩
 choose Lf hLf1 hLf using fun p:S × aq=>c1 p.1 p.2
 let c:R:=ci.sup' vo Lf;have dn:1≤c:=b3 (hLf1 (0,T)) (gk Lf (bQ (0,T)));refine⟨96*c^2,by positivity,fun k hk=>?_⟩;have b2:10≤k:=o0;have e1:=dw b2;let z:a9 E2:={v:E2|(U v)^2≤1};have x:M z≤L 16:=by
  let Q2:a9 E2:={v:E2|v 0∈Y (-2:R) 2/\v 1∈Y (-2:R) 2};have ar:z⊆Q2:=fun v (hv:(U v)^2≤1)=>by
   have hn:U v≤1:=cq (by linarith) bN;have h0 : |v 0|≤1:=(an _▸de v 0).trans hn;have h1 : |v 1|≤1:=(an _▸de v 1).trans hn;exact⟨bS.mp (show |v 0|≤2 by linarith),bS.mp (show |v 1|≤2 by linarith)⟩
  have c3:aM Q2:=((cb P (ba 2 _ 0)).inter (cb (ba 2 _ 0) P)).inter ((cb P (ba 2 _ 1)).inter (cb (ba 2 _ 1) P)) |>.measurableSet;refine (bH ar).trans ?_;rw[<-(h5 (ι:=F2)).map_eq,l5 (h5 (ι:=F2)).measurable c3];have bi:(k5 2:(F2->R)->E2) ⁻¹' Q2 =(Set.univ:a9 (F2)).pi fun _:F2=>Y (-2:R) 2:=by
   ext f;simp only[Q2,ll,mem_univ_pi];exact⟨fun h l=>by fin_cases l;exact h.1;exact h.2,fun h=>⟨h 0,h 1⟩⟩
  rw[bi,mB,mw,Fin.prod_univ_two,f9];norm_num
 have cn:gA (cQ k) ⊆⋃ j:A k,⋃ p:S × aq,(fun v:E2=>az j p.1 p.2 (es p.1 v)) '' z:=by
  intro q hq;rw[lX] at hq;obtain⟨j,i,s,d,_,r,bf,b0⟩:=mb hq;refine c2.mpr ⟨j,c2.mpr ⟨(i,s),?_⟩⟩
  let v:E2:=match i with
   | 0 => t2 ![d 1,d 2]
   | 1 => t2 ![d 0,d 2]
   | 2 => t2 ![d 0,d 1]
  have a1:es i v=d:=by
   fin_cases i
   . change d 0=0 at r;ext l;fin_cases l<;>simp[es,v,B,r]
   . change d 1=0 at r;ext l;fin_cases l<;>simp[es,v,B,r]
   . change d 2=0 at r;ext l;fin_cases l<;>simp[es,v,B,r]
  have d3:v∈z:=by
   change (U v)^2≤1;rw[<-(kv i v).2,a1];exact bf
  exact⟨v,d3,by dsimp;rw[a1,b0]⟩
 have y:∀(j:A k)(p:S × aq),H 2 ((fun v:E2=>az j p.1 p.2 (es p.1 v)) '' z) ≤L (16*(c*O k)^2):=fun j p=>by
  have b1:∀e∈z,∀g∈z,br (az j p.1 p.2 (es p.1 e)) (az j p.1 p.2 (es p.1 g)) ≤L ((c*O k)*af e g):=fun e ab g a2=>by
   have d2:es p.1 e∈K3 p.1:=⟨by rw[(kv p.1 e).1];norm_num,by rw[(kv p.1 e).2];linarith[show (U e)^2≤1 from ab]⟩;have d0:es p.1 g∈K3 p.1:=⟨by rw[(kv p.1 g).1];norm_num,by
   rw[(kv p.1 g).2];linarith[show (U g)^2≤1 from a2]⟩;rw[<-sJ p.1 e g]
   exact (jO j p.1 p.2).2.1 (K3 p.1) c (o p.1) (m p.1) (by linarith) (fun u n=>(hLf p u n).trans (gk Lf (bQ p)))
    _ d2 _ d0
  calc
   H 2 _≤L ((c*O k)^2)*M z:=kI 2 (by positivity) b1
   _≤L ((c*O k)^2)*L 16:=dh x _
   _=L (16*(c*O k)^2):=by
    rw[<-aQ (by positivity),eK]
 have c0:H 2 (gA (cQ k))≤L (96*c^2*O k):=by
  calc
   H 2 (gA (cQ k)) ≤ ∑j:A k,∑p:S × aq,H 2 ((fun v:E2=>az j p.1 p.2 (es p.1 v)) '' z):=(bH cn).trans ((iA _ _).trans
    (d4 fun j _=>iA _ _))
   _≤∑_j:A k,∑_p:S × aq,L (16*(c*O k)^2):=d4 fun j _=>d4 fun p _=>y j p
   _=L (96*c^2*O k):=by
    simp only[gl,kT,kZ,kY,vq,vp,kW,ia];have w:((k:V)^3)*((6:V)*L (16*(c*O k)^2)) =L ((k:R)^3*(96*(c*O k)^2)):=by
     rw[show (6:V)=L 6 by norm_num,show ((k:V)^3)=L ((k:R)^3) by
      rw[iu (fo k),jg],
      <-aQ (by norm_num),<-aQ (by positivity)]
     congr 1;ring
    have dm:(k:R)^3≠0:=sm 3 (f8.mpr (by omega)).ne';have cV:(k:R)^3*(96*(c*O k)^2)=96*c^2*O k:=by
     simp only[O];field_simp
    rw[cV] at w;convert w using 2;· norm_cast
    . norm_num
 exact⟨(iv fk c0).trans (by rw[f7 (by positivity)]),tR (aW c0 dY)⟩
def ai(k:N):a9 E:={x:E|(∀i:S,x i∈aw (0:R) 1)/\∀j:A k,2*O k^2<G j (X x)}
lemma dv(k:N):bW (ai k):=by
 have a:bW {x:E|∀i:S,x i∈aw (0:R) 1}:=by
  have:{x:E|∀i:S,x i∈aw (0:R) 1} =⋂ i:S,{x:E|0<x i/\x i<1}:=by ext x;simp[aw]
  rw[this];exact kh fun i=>(a' P (ba 2 _ i)).inter (a' (ba 2 _ i) P)
 exact a.inter (ed k)
lemma m0(k:N)[K k](s:aq): InjOn (D k s) (ai k):=fun x e y c a=>by
 have g:∀j:A k,2*O k^2≤G j (X x):=fun j=>(e.2 j).le;have d:∀j:A k,2*O k^2≤G j (X y):=fun j=>(c.2 j).le;simp only[D,bh g,bh d] at a;have b:X x=X y:=ao (fun q:ad k=>q.1.1) a;ext i;obtain⟨n,l⟩:=(iq x y).mp b i;have f : |(n:R)| < 1:=by
  rw[<-l,ct];constructor<;>linarith[(e.1 i).1,(e.1 i).2,(c.1 i).1,(c.1 i).2]
 have h:n=0:=qF (dvd_refl 1|>fun _=>one_dvd n) (by exact_mod_cast f);simp[h] at l;linarith
lemma eL(k:N)[K k](s:aq): aA (D k s) (ai k):=fun x e=>by
 have a:∀y∈ai k,(D k s y).1=(X y,a7 s*O k):=fun y b=>by
  have c:∀j:A k,2*O k^2≤G j (X y):=fun j=>(b.2 j).le;simp only[D,bh c];rfl
 have d:dl (fun y:E=>(D k s y).1) x:=((iV.prodMk (P (y:=a7 s*O k))).continuousAt).congr (by filter_upwards[wc (dv k) e] with y b using (a y b).symm)
 exact ((Topology.IsInducing.subtypeVal.continuousAt_iff (f:=D k s)).mpr d).continuousWithinAt
lemma i'(k:N)[K k](s:aq){a:a9 E}(a2:aM a)(f:a⊆ai k): aM (D k s '' a):=by
 have v:∀x∈ai k,∃r:R,0 < r/\r<1/16/\k2 x r⊆ai k:=fun x hx=>by
  obtain⟨δ,a3,u⟩:=iB.mp (dv k) x hx;refine⟨min (δ/2) (1/32),by positivity,aW (fe _ _) (by norm_num),(Metric.closedBall_subset_ball (aW (ey _ _) (rN a3))).trans u⟩
 choose r hr0 hr16 c using fun x:ai k=>v x.1 x.2
 have hU:ai k=⋃ x:ai k,bw x.1 (r x):=by
  ext y;constructor
  . intro hy;exact c2.mpr ⟨⟨y,hy⟩,dG (hr0 ⟨y,hy⟩)⟩
  . rintro⟨_,⟨x,rfl⟩,hy⟩;exact c x (Metric.ball_subset_closedBall hy)
 obtain⟨e,ab,ar⟩:=oK (fun x:ai k=>bw x.1 (r x)) (fun _=>ei);have n:D k s '' a=⋃ x∈e,D k s '' (a∩k2 x.1 (r x)):=by
  ext q;constructor
  ·rintro⟨y,d,rfl⟩
   have p:y∈⋃ x∈e,bw x.1 (r x):=by rw[ar,<-hU];exact f d
   simp only[c2] at p ⊢;obtain⟨x,b0,a1⟩:=p;exact⟨x,b0,y,⟨d,Metric.ball_subset_closedBall a1⟩,rfl⟩
  ·simp only[c2]
   rintro⟨x,_,y,⟨d,_⟩,rfl⟩;exact⟨y,d,rfl⟩
 rw[n];refine vF ab fun x _=>?_;set b:=k2 x.1 (r x);have:lp b:=rT.mp (gD x.1 (r x));let gK:b->ad k:=fun z=>D k s z.1;have o:aE gK:=((eL k s).mono (c x)).comp_continuous cy fun z=>z.2;have j:qA gK:=fun w m h=>Subtype.ext ((m0 k s) (c x w.2) (c x m.2) h);have l:Topology.IsClosedEmbedding gK:=o.isClosedEmbedding j;have t:aM ((mJ:b->E) ⁻¹' a):=cy.measurable a2;have i:D k s '' (a∩b)=gK '' ((mJ:b->E) ⁻¹' a):=by
  ext q;constructor
  . rintro⟨y,⟨d,g⟩,rfl⟩;exact⟨⟨y,g⟩,d,rfl⟩
  . rintro⟨⟨y,g⟩,d,rfl⟩;exact⟨y,⟨d,g⟩,rfl⟩
 rw[i];exact l.measurableEmbedding.measurableSet_image.mpr t
lemma iZ(k:N)[K k](s:aq): fP (D k s) (vR (ai k)) =(rM).restrict (D k s '' ai k):=by
 have c1:aM (ai k):=(dv k).measurableSet;have f3:eF (D k s) (vR (ai k)):=(eL k s).aemeasurable c1;have df:∀x:ai k,∃r:R,0 < r/\r<1/16/\bw x.1 r⊆ai k:=fun x=>by
  obtain⟨δ,f1,d3⟩:=iB.mp (dv k) x.1 x.2;exact⟨min (δ/2) (1/32),by positivity,aW (fe _ _) (by norm_num),(gr ((ey _ _).trans (lz f1.le))).trans d3⟩
 choose r hr0 hr16 g using df
 obtain⟨d,f2,f'⟩:=oK (fun x:ai k=>bw x.1 (r x)) (fun _=>ei);have d1:ai k=⋃ x∈d,bw x.1 (r x):=by
  rw[f'];ext y;constructor
  . intro hy;exact c2.mpr ⟨⟨y,hy⟩,dG (hr0 ⟨y,hy⟩)⟩
  . rintro⟨_,⟨x,rfl⟩,hy⟩;exact g x hy
 have:Countable d:=f2.to_subtype;obtain⟨a3,d2⟩:=exists_injective_nat d
 let b:N->a9 E:=fun n=>if h:∃t:d,a3 t=n then
  let t:=jc h;bw t.1.1 (r t.1)
  else ∅
 have dn:∀n,aM (b n):=fun n=>by
  dsimp only[b];split_ifs;exact ei.measurableSet;exact vH
 have w:∀n,b n⊆ai k:=fun n=>by
  dsimp only[b];split_ifs with h;exact g (jc h).1;exact empty_subset _
 have p:⋃ n:N,b n=ai k:=by
  ext y;simp only[c2];constructor
  . rintro⟨n,hy⟩;exact w n hy
  ·intro hy;rw[d1] at hy;simp only[c2] at hy
   obtain⟨x,c0,h1⟩:=hy;refine⟨a3 ⟨x,c0⟩,?_⟩;have dm:∃t:d,a3 t=a3 ⟨x,c0⟩:=⟨⟨x,c0⟩,rfl⟩;simp only[b,bh dm];have e1:=d2 (jd dm);rwa[e1]
 have b1:∀(n:N)(a:a9 E),a⊆b n->rM (D k s '' a)=M a:=by
  intro n a ab;dsimp only[b] at ab
  split_ifs at ab with h
  ·set x:=(jc h).1
   refine nO (lU s (oV x.1 (r x)) (fun u hu v hv=>?_) (fun u hu=>(g x hu).2)) ab;have h0:U (u-x.1)<1/16:=(by simpa[dy,bJ] using hu:U (u-x.1) < r x).trans (hr16 x);have gK:U (v-x.1)<1/16:=(by simpa[dy,bJ] using hv:U (v-x.1) < r x).trans (hr16 x);have:=iR (u-x.1) (v-x.1);simp only[nj] at this;linarith
  . rw[subset_empty_iff.mp ab];simp
 let c:N->a9 E:=disjointed b;have c3:∀n,aM (c n):=vG dn;have j:eH (Function.onFun dO c):=disjoint_disjointed b;have o:∀n,c n⊆b n:=disjointed_subset b;have e:⋃ n,c n=ai k:=by rw[iUnion_disjointed,p]
 ext f bi;rw[gR f3 bi,jj c1,jk bi];set a:=D k s ⁻¹' f∩ai k;have cV:aM a:=by
  let gP:ai k->ad k:=fun z=>D k s z.1;have cn:aE gP:=(eL k s).comp_continuous cy fun z=>z.2;have ar:a=(mJ:ai k->E) '' (gP ⁻¹' f):=by
   ext y;constructor
   . rintro⟨b2,l⟩;exact⟨⟨y,l⟩,b2,rfl⟩
   . rintro⟨⟨z,g0⟩,e2,rfl⟩;exact⟨e2,g0⟩
  rw[ar];exact vI c1 (cn.measurable bi)
 have a2:f∩D k s '' ai k=⋃ n,D k s '' (a∩c n):=by
  ext q;simp only[oI,c2,rj];constructor
  ·rintro⟨dp,y,l,rfl⟩
   have gw:y∈⋃ n,c n:=e.symm▸l;obtain⟨n,gf⟩:=c2.mp gw;exact⟨n,y,⟨⟨dp,l⟩,gf⟩,rfl⟩
  . rintro⟨n,y,⟨⟨b2,l⟩,_⟩,rfl⟩;exact⟨b2,y,l,rfl⟩
 have b0:a=⋃ n,a∩c n:=by rw[<-inter_iUnion,e,oH.mpr hJ]
 have i:eH (Function.onFun dO fun n=>D k s '' (a∩c n)):=fun m n bf=>ej.mpr fun _ ⟨u,hu,hqu⟩ ⟨v,hv,hqv⟩=>ej.mp (j bf) hu.2 (m0 k s hu.1.2 hv.1.2 (hqu.trans hqv.symm)▸hv.2);have a1:eH (Function.onFun dO fun n=>a∩c n):=fun m n bf=>(j bf).mono hJ hJ;have d0:M a=∑' n,M (a∩c n):=by
  conv_lhs => rw[b0]
  exact qZ a1 (fun n=>cV.inter (c3 n))
 rw[a2,qZ i (fun n=>i' k s (cV.inter (c3 n)) (hJ.trans ((o n).trans (w n)))),d0];exact tsum_congr fun n=>(b1 n (a∩c n) (hJ.trans (o n))).symm
def c6(k:N)(j:A k):a9 (ad k):={q:ad k|G j q.1.1≤2*O k^2}
def bG{k:N}(j:A k):a9 (ad k):={q:ad k|G j q.1.1≤9*O k^2}
def bc{k:N}(j:A k):a9 (ad k):={q:ad k|G j q.1.1≤15*O k^2}
lemma m5{k:N}(j:A k):lq (bc j):=cb ((ii k j).comp (cj.comp cy)) P
lemma tc{k:N}(j:A k):lq (bG j):=cb ((ii k j).comp (cj.comp cy)) P
lemma m4{k:N}(j:A k):lq (c6 k j):=cb ((ii k j).comp (cj.comp cy)) P
lemma kF{k:N}(e:10≤k): eH (Function.onFun dO (fun j:A k=>bc j)):=fun c a f=>ej.mpr fun q (h:G c q.1.1≤15*O k^2) (l:G a q.1.1≤15*O k^2)=>by
 have g:=dw e;have d:(0:R)<k:=f8.mpr (by omega)
 have i:4*O k<1/(3*(k:R)):=
  calc
   4*O k≤4*(1/(100*(k:R))):=au (cW e) (by norm_num)
   _<1/(3*(k:R)):=by
    rw[eX,eJ (by positivity) (by positivity)];linarith
 have b:15*O k^2<(1/(3*(k:R)))^2:=bF (by nlinarith[ae g]:15*O k^2<(4*O k)^2) (aK (by positivity) i.le 2);exact cF.mpr (f4 e f q.1.1 (aW h b)) (aW l b)
lemma q0{k:N}[K k](s:aq){b:a9 E}(hZ:M b=0): rM (D k s '' (b∩{w:E|∀j:A k,2*O k^2<G j (X w)}))=0:=by
 set a:={w:E|∀j:A k,2*O k^2<G j (X w)};have h:∀x:a,∃r:R,0 < r/\r<1/16/\bw x.1 r⊆a:=fun x=>by
  obtain⟨δ,m,d⟩:=iB.mp (ed k) x.1 x.2;exact⟨min (δ/2) (1/32),by positivity,aW (fe _ _) (by norm_num),(gr ((ey _ _).trans (lz m.le))).trans d⟩
 choose r hr0 hr16 hrsub using h
 obtain⟨c,n,o⟩:=oK (fun x:a=>bw x.1 (r x)) (fun _=>ei);have d:D k s '' (b∩a)⊆⋃ x∈c,D k s '' (b∩bw x.1 (r x)):=by
  rintro _ ⟨y,⟨i,e⟩,rfl⟩;have g:y∈⋃ x∈c,bw x.1 (r x):=o▸c2.mpr ⟨⟨y,e⟩,dG (hr0 ⟨y,e⟩)⟩;simp only[c2] at g ⊢;obtain⟨x,p,l⟩:=g;exact⟨x,p,y,⟨i,l⟩,rfl⟩
 refine jZ d ((measure_biUnion_null_iff n).mpr fun x _=>?_)
 have f:=lU s (oV x.1 (r x)) (fun u q v hv=>by
  have z:U (u-x.1)<1/16:=(by simpa[dy,bJ] using q:U (u-x.1) < r x).trans (hr16 x);have t:U (v-x.1)<1/16:=(by simpa[dy,bJ] using hv:U (v-x.1) < r x).trans (hr16 x)
  have:=iR (u-x.1) (v-x.1);simp only[nj] at this;linarith)
  (fun u q=>hrsub x q)
 rw[nO f hJ];exact jZ hI hZ
lemma ma: M (a5\{x:E|∀i:S,x i∈aw (0:R) 1})=0:=by
 set a:a9 E:={x:E|∀i:S,x i∈aw (0:R) 1};have c:a⊆a5:=fun x h i=>bl (h i);have d:aM a:=by
  have:a=⋂ i:S,{x:E|0<x i/\x i<1}:=by ext x;simp[a,aw]
  rw[this];exact jV fun i=>((a' P (ba 2 _ i)).inter (a' (ba 2 _ i) P)).measurableSet
 have b:M a=1:=by
  rw[<-(h5 (ι:=S)).map_eq,l5 (h5 (ι:=S)).measurable d];have g:(k5 2:(S->R)->E) ⁻¹' a=(c4:a9 (S)).pi fun _=>aw (0:R) 1:=by
   ext f;simp[a]
  rw[g,mB,mw,d9,rd];norm_num
 have e:M a5=1:=by
  unfold a5;rw[cf (lo:=0) (hi:=1) (fun _=>bN),d9];norm_num
 rw[measure_sdiff c d.nullMeasurableSet (by rw[b];exact og),e,b,tsub_self]
lemma nM(k:N)[K k]: rM ((c4:a9 (ad k)) \ (D k T '' ai k∪D k F '' ai k∪⋃ j:A k,c6 k j))=0:=by
 have u:=eP k;set a:=a5\{x:E|∀i:S,x i∈aw (0:R) 1};set b:={w:E|∀j:A k,2*O k^2<G j (X w)};have m:(c4:a9 (ad k)) \ (D k T '' ai k∪D k F '' ai k∪⋃ j:A k,c6 k j) ⊆D k T '' (a∩b)∪D k F '' (a∩b):=by
  intro q ⟨_,gC⟩;have f:∀j:A k,2*O k^2<G j q.1.1:=fun j=>em fun t=>gC (cp (c2.mpr ⟨j,t⟩))
  choose r hr using fun i:S=>fz (q.1.1 i)
  let x:E:=tL fun i=>go (r i);have l:X x=q.1.1:=funext fun i=>by
   rw[<-hr i];exact (d8 (go (r i)) (r i)).mpr ⟨-⌊r i⌋,by rw[go];push_cast;ring⟩
  have n:x∈a5:=fun i=>⟨l2 _,(l1 _).le⟩;have e:x∈b:=fun j=>l.symm▸f j;have y:b9 k q.1.1=0:=cH fun j _=>cd ((ce (ae u)).mpr (f j).le);have o:=q.2;simp only[Fk,y,dR,dU] at o;have v:q.1.2=O k\/q.1.2 = -O k:=lM.mp (by linarith);have g:∀j:A k,2*O k^2≤G j (X x):=fun j=>(e j).le;rcases v with s|p
  ·have d:q=D k T x:=by
    apply Subtype.ext;simp only[D,bh g,a7,↓reduceIte,bM];exact Prod.ext l.symm s
   have h:x∈a:=⟨n,fun c=>gC (cI (cI ⟨x,⟨c,e⟩,d.symm⟩))⟩;exact cI ⟨x,⟨h,e⟩,d.symm⟩
  ·have d:q=D k F x:=by
    apply Subtype.ext;simp only[D,bh g,a7,eQ,↓reduceIte,ko];exact Prod.ext l.symm p
   have h:x∈a:=⟨n,fun c=>gC (cI (cp ⟨x,⟨c,e⟩,d.symm⟩))⟩;exact cp ⟨x,⟨h,e⟩,d.symm⟩
 exact jZ m (measure_union_null (q0 T ma) (q0 F ma))
lemma pJ{k:N}[K k]{a:a9 (ad k)}(f:aM a)(d:rM a<⊤){g:ad k->R}(c:aE g): ah g a (rM):=by
 have:da ((rM).restrict a):=⟨by rwa[co]⟩;obtain⟨b,e⟩:=wa iL c.continuousOn;exact l3 c.aestronglyMeasurable b ((dE f).mpr (be _ fun q _=>e q (eE q)))
lemma kA{lo hi:S->R}{g:E->R}(b:aA g (aB lo hi)): ah g (aB lo hi):=by
 have c:M (aB lo hi)<⊤:=by
  by_cases h:∀i,lo i≤hi i
  . rw[cf h];exact dY
  ·have ⟨i,hlt⟩:∃i,hi i < lo i:=by simpa only[not_forall,cK] using h
   have f:aB lo hi=∅:=eq_empty_iff_forall_notMem.mpr fun x d=>hlt.not_ge ((d i).1.trans (d i).2);rw[f,lb];exact u'
 have:da (vR (aB lo hi)):=⟨by rwa[co]⟩;obtain⟨a,e⟩:=wa (dK lo hi) b;exact l3 (b.aestronglyMeasurable (bK lo hi)) a ((dE (bK lo hi)).mpr (be _ e))
lemma ur:M a5=1:=by
 unfold a5;rw[cf (lo:=0) (hi:=1) (fun _=>bN),d9];norm_num
lemma l'{a:R->E}{v:E}{t:R}: bg a v t↔∀l:S,bg (fun s=>a s l) (v l) t:=by
 constructor
 ·intro h l
  exact (((ContinuousLinearMap.proj l:(S->R) →L[R] R).comp (r7 2 R (fun _:S=>R)).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t h)
 ·intro h
  exact ((r7 2 R (fun _:S=>R)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (by rw[hasDerivAt_iff_isLittleO_nhds_zero];exact Asymptotics.isLittleO_pi.mpr fun i=>hasDerivAt_iff_isLittleO_nhds_zero.mp (h i)))
lemma pH(b c t:R):bg (fun s=>B s b c) (B 1 0 0) t:=l'.mpr fun l=>by fin_cases l;exact d' t;exact g9 t b;exact g9 t c
lemma pI(a c t:R):bg (fun s=>B a s c) (B 0 1 0) t:=l'.mpr fun l=>by fin_cases l;exact g9 t a;exact d' t;exact g9 t c
lemma nz(a b t:R):bg (fun s=>B a b s) (B 0 0 1) t:=l'.mpr fun l=>by fin_cases l;exact g9 t a;exact g9 t b;exact d' t
lemma tU{e aP:Type*}[gx e][mM aP](μ:bD e)(c:cs aP)(d:aP->a9 e)(g:e->V): ∫⁻x in ⋃ b∈c,d b,g x∂μ≤∑b∈c,∫⁻x in d b,g x∂μ:=by
 induction c using om with
 | empty => simp
 | @insert a s ha ih =>
  rw[vh,qx ha];exact (lintegral_union_le g (d a) _).trans (iH ih _)
lemma d7{k:N}[K k]{f:ad k->R}(hf:bR (M3) M1 1 f):aE (a8 f):=by
 refine mT.mpr fun bi=>?_;set a:=ca o0 (av bi);set g:E->R:=fun v=>f (aD (a.c.symm v));let S1:a9 E:=Metric.sphere (0:E) 1;have c1:eG S1:=isCompact_sphere 0 1
 have n:S1.Nonempty:=⟨B 1 0 0,by
  rw[Metric.mem_sphere,g4]
  exact (eZ (bn _) bN).mp (by rw[bA];simp[B])⟩
 let j:E × E->R:=fun p=>|C R g p.1 p.2| / U (C R a.l p.1 p.2);have c3:aA j (a.c.target×ˢS1):=fun p ⟨hu,o⟩=>by
  have gw:cw R 1 g p.1:=((hf _).comp p.1 ((dt a hu).of_le (by simp))).contDiffAt;have h6:cw R 1 a.l p.1:=(a.d.contDiffAt (a.c.open_target.mem_nhds hu)).of_le (k6.mpr fD);have h3:dl (fun x:E × E=>|C R g x.1 x.2|) p:=(((gw.continuousAt_fderiv cG).comp cj.continuousAt).clm_apply d6.continuousAt).abs;have f2:dl (fun x:E × E=>U (C R a.l x.1 x.2)) p:=(((h6.continuousAt_fderiv cG).comp cj.continuousAt).clm_apply d6.continuousAt).norm;have c0:U (C R a.l p.1 p.2)≠0:=nb.mpr fun h0=>by
   have d3:p.2=0:=nS a hu (by rwa[i8]);have:U p.2=1:=by simpa[S1,Metric.mem_sphere,g4] using o
   simp[d3] at this
  exact (h3.div f2 c0).continuousWithinAt
 have b1:∀u∈a.c.target,a8 f (aD (a.c.symm u))=iS ((fun w=>j (u,w)) '' S1):=fun u hu=>by
  set q:=aD (a.c.symm u);set P₀:=ca o0 (av q);have a2:u∈(a.c.symm.trans P₀.c).source:=⟨hu,ck o0 _⟩
  have s:P₀.c (av q)∈(P₀.c.symm.trans a.c).source:=⟨P₀.c.map_source (ck o0 _),by
   show P₀.c.symm (P₀.c (av q))∈a.c.source
   rw[P₀.c.left_inv (ck o0 _)];exact a.c.map_target hu⟩
  let i:E →L[R] E:=C R (a.c.symm.trans P₀.c) u;have d1:∀w:E,C R g u w=(show R from b8 (M3) M1 f q (i w:aS (M3) q)):=fun w=>by
   have f':ex (M3) M1 f q:=(hf q).mdifferentiableAt cG;have df:ex (M3) (M3) (fun z=>aD (a.c.symm z)) u:=(dt a hu).mdifferentiableAt (by simp);let ψ:E->ad k:=fun z=>aD (a.c.symm z);have ab : ⇑(iC E)=id:=rfl;have d0 : ⇑(iC R)=id:=rfl;have hj:b8 (M3) (M3) ψ u w=(i w:aS (M3) q):=by
    have h0:b8 (M3) (M3) ψ u=_:=cu df;have h1:=ao (fun h:aS (M3) u →L[R] aS (M3) q=>(h w:E)) h0;simp only[eb,dV,fS,fT,fF,gc,fW,g8,js,jm,ab,gn,gm] at h1;exact h1
   have b2:b8 (M3) M1 (f∘ψ) u =(b8 (M3) M1 f q).comp (b8 (M3) (M3) ψ u):=lF u f' df;have hc:(show R from b8 (M3) M1 (f∘ψ) u w) =(show R from b8 (M3) M1 f q (i w:aS (M3) q)):=(ao (fun h:aS (M3) u →L[R] aS M1 (f q)=>(h w:R)) b2).trans (ao (fun t:aS (M3) q=>(show R from b8 (M3) M1 f q t)) hj);have h0:b8 (M3) M1 (f∘ψ) u=_:=cu (f'.comp u df);have h1:=ao (fun h:aS (M3) u →L[R] aS M1 (f q)=>(h w:R)) h0;simp only[eb,dV,fS,fT,fF,gc,fW,g8,js,jm,ab,d0,gn,gm] at h1;exact h1.symm.trans hc
  have h7:∀w:E,U (show aS (M3) q from i w)=U (C R a.l u w):=fun w=>by
   rw[il];exact ao iO (congr($(j6 a P₀ a2) w))
  have cn:vr i:=fun v=>by
   let w:=C R (P₀.c.symm.trans a.c) (P₀.c (av q)) v;refine⟨w,?_⟩;have hb:(⇑(a.c.symm.trans P₀.c))∘(⇑(P₀.c.symm.trans a.c)) =ᶠ[𝓝 (P₀.c (av q))] id:=by
    filter_upwards[(P₀.c.symm.trans a.c).open_source.mem_nhds s] with z hz
    change P₀.c (a.c.symm (a.c (P₀.c.symm z)))=z;have he:a.c.symm (a.c (P₀.c.symm z))=P₀.c.symm z:=a.c.left_inv hz.2;rw[he];exact P₀.c.right_inv hz.1
   have h1:(P₀.c.symm.trans a.c) (P₀.c (av q))=u:=by
    change a.c (P₀.c.symm (P₀.c (av q)))=u;have he:P₀.c.symm (P₀.c (av q))=a.c.symm u:=P₀.c.left_inv (ck o0 _);rw[he];exact a.c.right_inv hu
   have hm:dA (a.c.symm.trans P₀.c) u:=((f5 a P₀).contDiffAt ((a.c.symm.trans P₀.c).open_source.mem_nhds a2)).differentiableAt (by simp);have hh:dA (P₀.c.symm.trans a.c) (P₀.c (av q)):=((f5 P₀ a).contDiffAt ((P₀.c.symm.trans a.c).open_source.mem_nhds s)).differentiableAt (by simp);have hc:=(gB _).fderiv.symm.trans (hb.fderiv_eq.symm.trans (iJ (P₀.c (av q)) (h1.symm▸hm) hh));exact (h1▸ao (fun h:E →L[R] E=>h v) hc).symm
  have a3:eG ((fun w=>j (u,w)) '' S1):=c1.image_of_continuousOn fun w o=>(c3 (u,w) ⟨hu,o⟩).comp (gN u).continuousWithinAt (fun z hz=>⟨hu,hz⟩);set b:=b8 (M3) M1 f q;have gK:mL {t:R|∃v:aS (M3) q,U v≤1/\t = |show R from b v|}:=⟨U b,by
  rintro _ ⟨v,hv,rfl⟩;rw[j7];exact (b.le_opNorm v).trans (sb (bn b) hv)⟩;refine fd ?_ ?_
  ·refine lx ⟨0,⟨0,by simp,by rw[i8];exact gy.symm⟩⟩ ?_
   rintro _ ⟨v,hv,rfl⟩
   by_cases d2:(v:E)=0
   ·have h0:v=0:=d2
    rcases n with⟨gf,dp⟩;refine b3 (by rw[h0,i8];exact gy.le) (b3 (show 0≤j (u,gf) from mW (bX _) (bn _)) (ki a3.bddAbove (ew _ dp)))
   ·obtain⟨w,o⟩:=cn (v:E)
    have dm:(show aS (M3) q from i w)=v:=o;have f3:w≠0:=fun h0=>d2 (by rw[<-dm,h0,i8];rfl);have cV:0<U w:=gd.mpr f3;let ar:E:=(U w)⁻¹•w;have e2:ar∈S1:=by
     simp[S1,ar,aT,lB cV.ne']
    have hn:U v=U (C R a.l u w):=by rw[<-dm];exact h7 w
    have h9:0<U v:=gd.mpr fun h0=>d2 h0
    calc
     |show R from b v| = |C R g u w|:=by rw[d1 w];exact ao (fun t:aS (M3) q=>|show R from b t|) dm.symm
     _≤|C R g u w| / U (C R a.l u w):=by
      rw[<-hn];exact le_div_self (bX _) h9 hv
     _=j (u,ar):=by
      simp only[j,ar,km,bo,cS,aT,bx (fc.mpr cV),aJ (bY.mpr cV.le)];exact (mul_div_mul_left _ _ (n0 cV.ne')).symm
     _ ≤ iS ((fun w=>j (u,w)) '' S1):=ki a3.bddAbove (ew _ e2)
  ·refine lx (n.image _) ?_
   rintro _ ⟨w,o,rfl⟩;have c0:0<U (C R a.l u w):=gd.mpr fun h0=>by
    have d3:w=0:=nS a hu (by rwa[i8]);have:U w=1:=by simpa[S1,Metric.mem_sphere,g4] using o
    simp[d3] at this
   let e1:aS (M3) q:=i w;let v:aS (M3) q:=(U (C R a.l u w))⁻¹•e1
   have hg:U v≤1:=n5 (by
    rw[aT,aJ (bY.mpr c0.le),h7 w,lB c0.ne'])
   have hd : |show R from b v| = j (u,w):=by
    have hl:b v=(U (C R a.l u w))⁻¹•b e1:=km b _ e1;rw[j7,hl,aT,aJ (bY.mpr c0.le),<-j7,<-d1 w];simp only[j,mU]
   change j (u,w)≤a8 f q;rw[<-hd];exact ki gK ⟨v,hg,rfl⟩
 set e:=a.c (av bi);have f1:e∈a.c.target:=a.c.map_source (ck o0 _);obtain⟨r,hr,dn⟩:=iB.mp a.c.open_target e f1;set m:=k2 e (r/2);have a1:m⊆a.c.target:=(Metric.closedBall_subset_ball (rN hr)).trans dn;have hi:=Metric.uniformContinuousOn_iff.mp ((gD e (r/2)).prod c1 |>.uniformContinuousOn_of_continuous (c3.mono (Set.prod_mono a1 Subset.rfl)));have y:dl (fun u=>iS ((fun w=>j (u,w)) '' S1)) e:=by
  rw[Metric.continuousAt_iff];intro ε ha;obtain⟨δ,hk,h4⟩:=hi (ε/2) (i6 ha);refine⟨min δ (r/2),lE hk (i6 hr),fun u hu=>?_⟩;have gP:u∈m:=gZ.mpr (b3 hu.le (fe _ _));have b0:e∈m:=Metric.mem_closedBall_self (i6 hr).le;have h8:∀v∈m,mL ((fun w=>j (v,w)) '' S1):=fun v hv=>(c1.image_of_continuousOn fun w o=>(c3 (v,w) ⟨a1 hv,o⟩).comp (gN v).continuousWithinAt (fun z hz=>⟨a1 hv,hz⟩)).bddAbove;have g0:∀w∈S1,|j (u,w)-j (e,w)| < ε/2:=fun w o=>h4 (u,w) ⟨gP,o⟩ (e,w) ⟨b0,o⟩ (by simpa[Prod.dist_eq] using bF hu (ey _ _));have h1:iS ((fun w=>j (u,w)) '' S1) ≤ iS ((fun w=>j (e,w)) '' S1)+ε/2:=by
   refine lx (n.image _) ?_;rintro _ ⟨w,o,rfl⟩;linarith[(ct.mp (g0 w o)).2,ki (h8 e b0) (ew (fun z=>j (e,z)) o)]
  have h2:iS ((fun w=>j (e,w)) '' S1) ≤ iS ((fun w=>j (u,w)) '' S1)+ε/2:=by
   refine lx (n.image _) ?_;rintro _ ⟨w,o,rfl⟩;linarith[(ct.mp (g0 w o)).1,ki (h8 u gP) (ew (fun z=>j (u,z)) o)]
  rw[mE,ct];constructor<;>linarith
 have bf:dl (fun q:ad k=>a.c (av q)) bi:=a.c.continuousOn.continuousAt (a.c.open_source.mem_nhds (ck o0 _));refine (fO y bf).congr ?_
 filter_upwards[a.c.open_source.mem_nhds (ck o0 _)] with q hq
 have h1:=b1 (a.c (av q)) (a.c.map_source hq);have h2:aD (a.c.symm (a.c (av q)))=q:=a.c.left_inv hq;rw[h2] at h1;exact h1.symm
lemma lY{k:N}[K k](s:aq){f:ad k->R}(z:bR (M3) M1 1 f){x:E}(u:∀j:A k,2*O k^2<G j (X x)): a8 f (D k s x)=U (C R (fun y=>f (D k s y)) x)/\dA (fun y=>f (D k s y)) x:=by
 have d:=eP k;have t:bW (bw x (1/4)∩{w:E|∀j:A k,2*O k^2<G j (X w)}):=ei.inter (ed k);have r:x∈bw x (1/4)∩{w:E|∀j:A k,2*O k^2<G j (X w)}:=⟨dG (by norm_num),u⟩;have o:(fun y=>D k s y) =ᶠ[𝓝 x] fun y=>aD ((al (o0 (k:=k)) x s).c.symm y):=by
  filter_upwards[wc t r] with y n
  have p:b9 k (X y)=0:=cH fun j _=>cd ((ce (ae d)).mpr (n.2 j).le);have h:y∈(al (o0 (k:=k)) x s).c.target:=⟨n.1,by rw[p];norm_num⟩;have g:((al (o0 (k:=k)) x s).c.symm y).1=ax (b6 k s y):=(al (o0 (k:=k)) x s).s y h;apply Subtype.ext;simp only[D,bh (fun j=>(n.2 j).le)];change (X y,a7 s*O k)=((al (o0 (k:=k)) x s).c.symm y).1;rw[g];simp[ax,b6,cL,cX,p]
 have q:b9 k (X x)=0:=cH fun j _=>cd ((ce (ae d)).mpr (u j).le);have a:x∈(al (o0 (k:=k)) x s).c.target:=⟨dG (by norm_num),by rw[q];norm_num⟩;have b:(fun y=>f (D k s y)) =ᶠ[𝓝 x] fun y=>f (aD ((al (o0 (k:=k)) x s).c.symm y)):=o.fun_comp f;have i:∀w:E,U (C R (al (o0 (k:=k)) x s).l x w)=U w:=fun w=>by
  have m:b6 k s =ᶠ[𝓝 x] fun y=>bL y (a7 s*O k):=by
   filter_upwards[wc (ed k) u] with y n
   have p:b9 k (X y)=0:=cH fun j _=>cd ((ce (ae d)).mpr (n j).le);simp[b6,p]
  have v:ek (fun y:E=>bL y (a7 s*O k)) (gJ.comp ((ContinuousLinearMap.id R E).prod 0)) x:=gJ.hasFDerivAt.comp x ((gB x).prodMk (ke _ x));have h1:C R (b6 k s) x w=bL w 0:=by rw[m.fderiv_eq,v.fderiv];rfl
  change (U (C R (b6 k s) x w))=U w;rw[h1];exact (eZ (bn _) (bn _)).mp (by rw[jL];ring)
 have hd:dA (fun y=>f (aD ((al (o0 (k:=k)) x s).c.symm y))) x:=(((z _).mdifferentiableAt cG).comp x ((dt (al (o0 (k:=k)) x s) a).mdifferentiableAt (by simp))).differentiableAt;refine⟨?_,hd.congr_of_eventuallyEq b⟩;have e:D k s x=aD ((al (o0 (k:=k)) x s).c.symm x):=o.self_of_nhds;rw[b.fderiv_eq,e,(t5 (al (o0 (k:=k)) x s) z a i).symm]
lemma td:eG di:=((gD (0:E) 3).prod (dI (a:=(-1:R)) (b:=1))).of_isClosed_subset ((cb (bs.comp cj) P).inter (p7 ((d6.pow 2).add (P.mul (fj.continuous.comp ((bs.comp cj).pow 2)))) P)) fun p c=>⟨by simpa[gZ,g4] using c.1,bS.mp (by rw[<-abs_one];exact kt.mp (by linarith[c.2,q9 ((U p.1)^2)]))⟩
lemma ub{c d:E}(p:U c=3)(h2:U d=3)(s:aq): g1 di (c,a7 s) (d,a7 s):=by
 have f:∀a b:E,U a=3->U b=3->a+b≠0 → g1 di (a,a7 s) (b,a7 s):=fun a b q u e=>by
  have o:∀t∈Y (0:R) 1,(1-t)•a+t•b≠0:=fun t r m=>by
   have k:cv R ((1-t)•a+t•b) a=0:=by rw[m,rS]
   have j:cv R ((1-t)•a+t•b) b=0:=by rw[m,rS]
   simp only[rR,ng,nf,q,u,nd b a] at k j;have b0:cv R a b≤9:=(p9 _).trans ((oQ a b).trans (by rw[q,u];norm_num));have ab:cv R a b = -9:=by
    have x:0<t:=dr r.1 fun h=>by rw[<-h] at k;norm_num at k
    have w:0<1-t:=bZ.mpr (dr r.2 fun h=>by rw[h] at j;norm_num at j);have ar:cv R b a=cv R a b:=nd a b;nlinarith[en x w]
   have a1:(U (a+b))^2=0:=by rw[na,q,u,ab];norm_num
   exact e (sh.mp (sq_eq_zero_iff.mp a1))
  let l:R->E:=fun t=>(3/U ((1-t)•a+t•b))•((1-t)•a+t•b);have g:∀t∈Y (0:R) 1,U (l t)=3:=fun t r=>by
   have hp:=gd.mpr (o t r);rw[aT,aJ (by positivity),fC _ hp.ne']
  have i:aE (fun t:f0=>(1-t.1)•a+t.1•b):=((P.sub cy).smul P).add (cy.smul P);have n:aE (fun t:f0=>(l t.1,a7 s)):=((P.div i.norm fun t=>nb.mpr (o t.1 t.2)).smul i).prodMk P
  refine⟨{
   toFun:=fun t=>(l t.1,a7 s),continuous_toFun:=n
   source':=by simp[l,q],target':=by simp[l,u]},fun t=>?_⟩
  exact⟨(g t.1 t.2).le,by change (a7 s)^2+2*aP ((U (l t.1))^2)=1;rw[g t.1 t.2,eM,cd (by norm_num)];norm_num⟩
 by_cases e:c+d≠0
 . exact f c d p h2 e
 ·push Not at e
  let z:E:=(3:R)•jN c;have v:U z=3:=by rw[aT,(kH c).1];norm_num
  have y:c+z≠0:=fun m=>by
   have:(U (c+z))^2=18:=by
    rw[na,p,v,kq,(kH c).2];norm_num
   simp[m] at this
  have a2:z+d≠0:=fun m=>by
   have a3:d = -c:=eq_neg_of_add_eq_zero_right e;have:(U (z+d))^2=18:=by
    rw[a3,na,v,norm_neg,p,inner_neg_right,nd,kq,(kH c).2];norm_num
   simp[m] at this
  exact (f c z p v y).trans (f z d v h2 a2)
lemma ti:ro di:=by
 have q:(B 3 0 0,(1:R))∈di:=by
  have x:U (B 3 0 0)=3:=(eZ (bn _) (by norm_num)).mp (by
   rw[bA];simp[B])
  exact⟨x.le,by rw[x,cd (by norm_num)];norm_num⟩
 suffices hpc:rn di from hpc.isConnected.isPreconnected
 have dp:U (B 3 0 0)=3:=(eZ (bn _) (by norm_num)).mp (by
  rw[bA];simp[B])
 have e:∀p∈di,p.2≠0 → g1 di p (B 3 0 0,a7 (dD (p.2))):=fun p hp hw=>by
  let s:=dD (p.2);have r:3/2<(U p.1)^2:=io.mp (by nlinarith[hp.2,ic hw]);have n:0<U p.1:=gd.mpr fun h0=>by simp[h0] at r;linarith
  let y:R->E:=fun t=>(1-t+t*(3/U p.1))•p.1;let a:R->E × R:=fun t=>(y t,a7 s * √(1-2*aP ((U (y t))^2)));have a3:∀t∈Y (0:R) 1,U p.1≤U (y t)/\U (y t)≤3:=fun t j=>by
   have h1:1≤3/U p.1:=(lK n).mpr hp.1;have e2:1≤1-t+t*(3/U p.1):=by nlinarith[j.1,j.2]
   have dn:1-t+t*(3/U p.1)≤3/U p.1:=by nlinarith[j.1,j.2]
   rw[aT,aJ (by linarith)];exact⟨kj n.le e2,(c8 dn n.le).trans_eq (fC _ n.ne')⟩
  have bi:aE (fun t:f0=>y t.1):=(((P.sub cy).add (cy.mul P)).smul P);have d:aE (fun t:f0=>a t.1):=bi.prodMk (P.mul (mD.comp (P.sub (P.mul (fj.continuous.comp (bi.norm.pow 2))))));have ab:a 0=p:=by
   have e1:a7 s * |p.2| = p.2:=by
    rcases fE hw with x|b
    . simp[s,fh (cF.mpr x.le),a7,eI x]
    . simp[s,fi b,a7,bx b]
   apply Prod.ext;· simp[a,y]
   . simp only[a,y,e',k3,dU,lL,show 1-2*aP ((U p.1)^2)=p.2^2 by linarith[hp.2],hG,e1]
  have b0:U (y 1)=3:=by
   simp only[y,lO,bM,gg,aT,aJ (by positivity:0≤3/U p.1),fC _ n.ne']
  have b1:a 1=(y 1,a7 s):=by
   apply Prod.ext;· rfl
   . simp[a,b0,cd (by norm_num:(2:R)≤3^2)]
  have h:g1 di p (y 1,a7 s):=⟨{toFun:=fun t=>a t.1,continuous_toFun:=d,source':=ab,target':=b1},fun t=>by
   have hb:=a3 t.1 t.2;have b:0≤1-2*aP ((U (y t.1))^2):=(io.mpr (bF r (aK n.le hb.1 2))).le
   exact⟨hb.2,by dsimp[a];rw[aV,eM,bM,b5 b];ring⟩⟩
  exact h.trans (ub b0 dp s)
 have o:g1 di (B 3 0 0,(-1:R)) (B 3 0 0,(1:R)):=by
  let a:R->E × R:=fun t=>let w:=-1/2+t;(B (√(aO w)) 0 0,w);have hw:∀t∈Y (0:R) 1,|-1/2+t| < 1:=fun t j=>ct.mpr ⟨by linarith[j.1],by linarith[j.2]⟩;have cV:aE (fun t:f0=>aO (-1/2+t.1)):=mT.mpr fun t=>fO (g:=aO) (f:=fun s:f0=>-1/2+s.1) (o8 (hw t.1 t.2)).continuousAt (P.add cy).continuousAt;have d:aE (fun t:f0=>a t.1):=(cT.comp (((mD.comp cV).prodMk P).prodMk P)).prodMk (P.add cy);have c:∀t∈Y (0:R) 1,a t∈di:=fun t j=>by
   have c1:=eO (hw t j);have v:(U (B (√(aO (-1/2+t))) 0 0))^2=aO (-1/2+t):=by
    rw[bA];simp[B,b5 (by linarith[c1.1]:0≤aO (-1/2+t))]
   exact⟨cq (by change (U (B _ 0 0))^2≤_;linarith[c1.2]) (by norm_num),by dsimp[a];rw[v];exact (gL (hw t j)).mpr rfl⟩
  have bf:g1 di (a 0) (a 1):=⟨{toFun:=fun t=>a t.1,continuous_toFun:=d,source':=rfl,target':=rfl},fun t=>c t.1 t.2⟩;have cn:=e (a 0) (c 0 ⟨bz,bN⟩) (by simp[a]);have h:=e (a 1) (c 1 ⟨bN,bz⟩) (by simp[a];norm_num);have df:a7 (dD ((a 0).2)) = -1:=by simp[a,a7,dD]
  have d1:a7 (dD ((a 1).2))=1:=by simp[a,a7,dD];norm_num
  rw[df] at cn;rw[d1] at h;exact (cn.symm.trans bf).trans h
 refine⟨(B 3 0 0,1),q,fun p hp=>?_⟩;rcases pd p.2 0 with x|hz|b
 ·have hj:=e p hp x.ne
  rw[show a7 (dD (p.2)) = -1 by simp[fh (cF.mpr x.le),a7]] at hj;exact o.symm.trans hj.symm
 ·have v:(U p.1)^2=3/2:=by
   rw[<-kL,<-hz];exact (gL (by rw[hz];norm_num)).mp hp.2
  have hi:∃i:S,1/2≤p.1 i^2:=by
   by_contra k;push Not at k
   rw[bA] at v;linarith[k 0,k 1,k 2]
  obtain⟨i,hi⟩:=hi;let s:=dD (p.1 i);let u:R->E:=fun t=>tL fun l=>if l=i then t/2 else p.1 l;have z:∀t∈Y (0:R) 1,u t∈bP i:=fun t j=>by
   have a1 : |(u t) i| < 1:=by
    simp only[u,bV,↓reduceIte];exact ct.mpr ⟨by linarith[j.1],by linarith[j.2]⟩
   have ho:aC i (u t)=(U p.1)^2-p.1 i^2:=by
    rw[bC,b5 fY,<-eB _ _ (bQ i),aC];simp only[an,ak,c'];exact cC rfl fun l hl=>by simp[u,(ev.mp hl).1]
   exact⟨a1,by rw[ho];linarith[fN a1]⟩
  have d2:aE (fun t:f0=>u t.1):=(g' 2 (fun _:S=>R)).comp <| i4 fun l=>by
   by_cases hl:l=i
   . subst hl;simpa[u] using cy.div_const (2:R)
   . simpa[u,hl] using P
  let a:R->E × R:=fun t=>(wY i s (u t),t/2);have d:aE (fun t:f0=>a t.1):=(mT.mpr fun t=>fO (g:=wY i s) (f:=fun τ:f0=>u τ.1) (lQ s (z t.1 t.2)).continuousAt d2.continuousAt).prodMk (cy.div_const 2);have c:∀t∈Y (0:R) 1,a t∈di:=fun t j=>by
   have hd:=z t j;have a2:=gi s hd.2.le;have c3:(u t) i=t/2:=by simp[u]
   rw[c3] at a2;have b2 : |t/2| < 1:=by simpa only[c3] using hd.1
   exact⟨cq (show (U (wY i s (u t)))^2≤3^2 by rw[a2];linarith[(eO b2).2]) (by norm_num),by change (t/2)^2+2*aP ((U (wY i s (u t)))^2)=1;rw[a2];exact (gL b2).mpr rfl⟩
  have h0:a 0=p:=by
   apply Prod.ext
   ·ext l;by_cases hl:l=i
    ·subst hl
     have ho:aC l (u 0)=(U p.1)^2-p.1 l^2:=by
      rw[bC,b5 fY,<-eB _ _ (bQ l),aC];simp only[an,ak,c'];exact cC rfl fun m hm=>by simp[u,(ev.mp hm).1]
     have d0:p.1 l≠0:=fun h0=>by rw[h0] at hi;norm_num at hi
     have d3:(a 0).1 l=a7 s * √(aO ((u 0) l)-aC l (u 0)):=by simp[a,wY]
     rw[d3];have ar:(u 0) l=0:=by simp[u]
     rw[ar,kL,ho,v,show (3/2:R)-(3/2-p.1 l^2)=p.1 l^2 by ring,hG];rcases fE d0 with c0|r
     . simp[s,fh (cF.mpr c0.le),a7,eI c0]
     . simp[s,fi r,a7,bx r]
    . simp[a,wY,u,hl]
   . simp[a,hz]
  have dm:g1 di p (a 1):=⟨{toFun:=fun t=>a t.1,continuous_toFun:=d,source':=h0,target':=rfl},fun t=>c t.1 t.2⟩;have h:=e (a 1) (c 1 ⟨bN,bz⟩) (by simp[a]);rw[show a7 (dD ((a 1).2))=1 by simp[a,a7,dD]] at h;exact (dm.trans h).symm
 ·have hj:=e p hp b.ne'
  rw[show a7 (dD (p.2))=1 by simp[fi b,a7]] at hj;exact hj.symm
lemma tT{ι:Type*}[mM ι]{e:a9 (E × R)}(a3:ro e){c:cs ι}{d:ι->a9 (E × R)}(r:∀n∈c,bW (d n))(w:e⊆⋃ n∈c,d n){f:ι}(m:f∈c)(v:(e∩d f).Nonempty){n:ι}(z:n∈c)(o:(e∩d n).Nonempty): mG (fun a b=>a∈c/\b∈c/\(e∩(d a∩d b)).Nonempty) f n:=by
 let i:=fun a b=>a∈c/\b∈c/\(e∩(d a∩d b)).Nonempty;let h:a9 (E × R):=⋃ (b∈c) (_:mG i f b),d b;let g:a9 (E × R):=⋃ (b∈c) (_:¬mG i f b),d b;have ar:bW h:=rU fun b hb=>rV fun _=>r b hb;have a2:bW g:=rU fun b hb=>rV fun _=>r b hb;have t:e⊆h∪g:=fun p hp=>by
  obtain⟨b,k,l⟩:=by simpa only[c2] using w hp
  by_cases hr:mG i f b
  . exact cI (gs.mpr ⟨b,k,c2.mpr ⟨hr,l⟩⟩)
  . exact cp (gs.mpr ⟨b,k,c2.mpr ⟨hr,l⟩⟩)
 have u:(e∩h).Nonempty:=let ⟨p,j,hpU⟩:=v;⟨p,j,gs.mpr ⟨f,m,c2.mpr ⟨vX,hpU⟩⟩⟩
 by_contra x
 have q:(e∩g).Nonempty:=let ⟨p,j,hpU⟩:=o;⟨p,j,gs.mpr ⟨n,z,c2.mpr ⟨x,hpU⟩⟩⟩;obtain⟨p,j,a1,b1⟩:=a3 h g ar a2 t u q;obtain⟨a,ab,y,b0⟩:=by simpa only[h,c2,rJ] using a1
 obtain⟨b,k,s,l⟩:=by simpa only[g,c2,rJ] using b1
 exact s (y.tail ⟨ab,k,⟨p,j,b0,l⟩⟩)
structure aL where
 k:(S × aq) ⊕ aq
 a:E
 h:R
def a4(b:aL):a9 E:=aB (fun l=>b.a l-b.h) (fun l=>b.a l+b.h)
def cA(b:aL):a9 E:={u:E|∀l:S,|u l-b.a l| < b.h/2}
def bO(a:aL):a9 E:=match a.k with
 | hO (i,_) => {u∈bP i|(U (wY i T u))^2<15}
 | fp _ => {y∈du|(U y)^2<15}
def bp(a:aL)(u:E):E × R:=match a.k with
 | hO (i,s) => (wY i s u,u i)
 | fp s => (u,a7 s * √(1-2*aP ((U u)^2)))
def cl(a:aL)(p:E × R):E:=match a.k with
 | hO (i,_) => tL fun l=>if l=i then p.2 else p.1 l
 | fp _ => p.1
def cm(a:aL):a9 (E × R):=match a.k with
 | hO (i,s) => {p:E × R|0<a7 s*p.1 i/\cl a p∈cA a∩bO a}
 | fp s => {p:E × R|0<a7 s*p.2/\p.1∈cA a∩bO a}
def am(a:aL){k:N}[K k](j:A k):E->ad k:=match a.k with
 | hO (i,s) => az j i s
 | fp s => b4 k j s
def ee(a:aL):E->E4:=match a.k with
 | hO (i,s) => eA i s
 | fp s => e5 s
def dL(a:aL):Prop:=0<a.h/\a4 a⊆bO a
def ag:aL:=⟨fp T,B 2 0 0,1/4⟩
lemma dS{a:aL}(h:0<a.h):cA a⊆a4 a:=fun u b l=>by
 have:=ct.mp (b l);exact⟨by linarith,by linarith⟩
lemma pP(b:aL):bW (cA b):=by
 have:cA b=⋂ l:S,{u:E | |u l-b.a l| < b.h/2}:=by ext u;simp[cA]
 rw[this];exact kh fun l=>a' (iI.comp ((ba 2 _ l).sub P)) P
lemma pO(a:aL):bW (bO a):=by
 cases h:a.k with
 | inl is =>
  rcases is with⟨i,s⟩;simp only[bO,h];convert gH i using 1;ext u;exact and_iff_left_of_imp fun b=>by rw[gi T b.2.le];linarith[(eO b.1).2]
 | inr s =>
  simp only[bO,h];exact jI.inter (a' (bs.pow 2) P)
lemma nD(a:aL):bW (cm a):=by
 have b:aE (cl a):=by
  cases hk:a.k with
  | inl is =>
   have:cl a=fun p:E × R=>tL fun l=>if l=is.1 then p.2 else p.1 l:=by
    ext p l;simp[cl,hk]
   rw[this];exact (g' 2 (fun _:S=>R)).comp <| i4 fun l=>by
    by_cases d:l=is.1
    . subst d;simpa using d6
    . simp only[e0 d];exact (pA l).comp cj
  | inr _ =>
   have:cl a=ea:=by ext p l;simp[cl,hk]
   rw[this];exact cj
 have c:bW (cA a∩bO a):=(pP a).inter (pO a)
 cases hk:a.k with
 | inl is =>
  rcases is with⟨i,s⟩;have:cm a={p|0<a7 s*p.1 i}∩cl a ⁻¹' (cA a∩bO a):=by
   ext p;simp[cm,hk]
  rw[this];exact (a' P (P.mul ((ba 2 _ i).comp cj))).inter (c.preimage b)
 | inr s =>
  have:cm a={p|0<a7 s*p.2}∩ea ⁻¹' (cA a∩bO a):=by
   ext p;simp[cm,hk]
  rw[this];exact (a' P (P.mul d6)).inter (c.preimage cj)
lemma pX(a:aL):aA (bp a) (bO a):=by
 unfold bp bO;cases hk:a.k with
 | inl is =>
  rcases is with⟨i,s⟩;dsimp only;exact fun u b=>((lQ s b.1).continuousAt.prodMk (ba 2 _ i).continuousAt).continuousWithinAt
 | inr s =>
  dsimp only;exact i0.prodMk (cD.mul (mD.comp (P.sub (P.mul (fj.continuous.comp (bs.pow 2))))).continuousOn)
lemma pY{a:aL}(p:dL a){u:E}(n:u∈cA a): bp a u∈cm a/\cl a (bp a u)=u/\(bp a u).2^2+2*aP ((U ((bp a u).1))^2)=1/\(U ((bp a u).1))^2<15:=by
 have b:u∈bO a:=p.2 (dS p.1 n)
 cases hk:a.k with
 | inl is =>
  rcases is with⟨i,s⟩;simp only[bp,cl,cm,bO,hk] at b ⊢;have d:(tL fun l=>if l=i then u i else wY i s u l)=u:=by
   ext l;by_cases r:l=i<;>simp[wY,r]
  have o:0<a7 s*wY i s u i:=by
   simp only[wY,bV,↓reduceIte,<-e3,<-sq,eM,bM];exact fU.mpr (bZ.mpr b.1.2)
  have f:=gi s b.1.2.le;exact⟨⟨o,by rw[d];exact⟨n,b⟩⟩,d,(gL b.1.1).mpr f,by rw[f];linarith[(eO b.1.1).2]⟩
 | inr s =>
  have g:u∈du/\(U u)^2<15:=by simp only[bO,hk] at b;exact b
  have c:0<1-2*aP ((U u)^2):=io.mpr g.1.1;have q:0<a7 s*(a7 s * √(1-2*aP ((U u)^2))):=by
   rw[<-e3,<-sq,eM,bM];exact fU.mpr c
  have t:(a7 s * √(1-2*aP ((U u)^2)))^2+2*aP ((U u)^2)=1:=by
   rw[aV,eM,bM,b5 c.le];ring
  have h:bp a u∈cm a:=by simp only[bp,cm,hk];exact⟨q,n,b⟩
  have j:cl a (bp a u)=u:=by simp only[bp,cl,hk]
  have e:(bp a u).1=u:=by simp only[bp,hk]
  have m:(bp a u).2=a7 s * √(1-2*aP ((U u)^2)):=by simp only[bp,hk]
  exact⟨h,j,by rw[e,m];exact t,by rw[e];exact g.2⟩
lemma jM{a:aL}{p:E × R}(b:p.2^2+2*aP ((U p.1)^2)=1)(c:p∈cm a): cl a p∈cA a/\bp a (cl a p)=p:=by
 cases hk:a.k with
 | inl is =>
  rcases is with⟨i,s⟩;simp only[cm,cl,bp,bO,hk] at c ⊢;set u:E:=tL fun l=>if l=i then p.2 else p.1 l;have d:u i=p.2:=by simp[u]
  have g : |p.2| < 1:=d▸c.2.2.1.1;have f:(U p.1)^2=aO p.2:=(gL g).mp b;have h:aC i u=(U p.1)^2-p.1 i^2:=by
   rw[bC,b5 fY,<-eB _ _ (bQ i),aC];simp only[an,ak,c'];exact cC rfl fun l e=>by simp[u,(ev.mp e).1]
  refine⟨c.2.1,Prod.ext ?_ d⟩;ext l;by_cases e:l=i
  ·subst e
   simp only[wY,bV,↓reduceIte,d,h,<-f,show (U p.1)^2-((U p.1)^2-p.1 l^2)=p.1 l^2 by ring,hG]
   cases s<;>simp only[a7,↓reduceIte,eQ] at c ⊢
   . rw[eI (by linarith[c.1])];ring
   . rw[bx (by linarith[c.1]),bM]
  . simp[wY,u,e]
 | inr s =>
  simp only[cm,cl,bp,bO,hk] at c ⊢;refine⟨c.2.1,Prod.ext rfl ?_⟩;rw[show 1-2*aP ((U p.1)^2)=p.2^2 by linarith[b],hG]
  cases s<;>simp only[a7,↓reduceIte,eQ] at c ⊢
  . rw[eI (by linarith[c.1])];ring
  . rw[bx (by linarith[c.1]),bM]
lemma j4{a:aL}(h:dL a)(k:N)[K k](j:A k){u:E}(i:u∈a4 a): (am a j u).1=(X (J j+O k•(bp a u).1),O k*(bp a u).2)/\am a j u∈bc j:=by
 have b:u∈bO a:=h.2 i;have f:(U ((bp a u).1))^2<15:=by
  cases hkP:a.k with
  | inl is =>
   simp only[bp,bO,hkP] at b ⊢;rw[gi is.2 b.1.2.le];linarith[(eO b.1.1).2]
  | inr s => simp only[bO,hkP] at b;simp only[bp,hkP];exact b.2
 have d:(am a j u).1 =(X (J j+O k•(bp a u).1),O k*(bp a u).2):=by
  cases hkP:a.k with
  | inl is =>
   simp only[am,bp,bO,hkP] at b ⊢;have g:=(b7 o0 j is.1 is.2).s u b.1;change ((b7 o0 j is.1 is.2).c.symm u).1=_;rw[g];change (X (bT (bd j is.1 is.2 u)),cB (bd j is.1 is.2 u))=_;simp[bd,cL,cX]
  | inr s =>
   simp only[am,bp,bO,hkP] at b ⊢;have e:((al (o0 (k:=k)) (J j) s).c.symm (J j+O k•u)).1 =ax (b6 k s (J j+O k•u)):=(al (o0 (k:=k)) (J j) s).s _ (e4 o0 j b.1).1;change ((al (o0 (k:=k)) (J j) s).c.symm _).1=_;rw[e,ky o0 j s b.1]
   refine Prod.ext (funext fun m=>by
    fin_cases m<;>exact (hD (N:=qf (1:R)) _ _).symm)
    (by simp[ax,e5,bL,cB])
 refine⟨d,?_⟩;change G j (am a j u).1.1≤15*O k^2;rw[ao ea d,er o0 j _ (bu (dJ f (by norm_num)) (by norm_num))];nlinarith[aa (O k)]
lemma et{d:aL}(q:dL d){e:R}(b1:1≤e)(p:∀u∈a4 d,U (C R (ee d) u)≤e)(k:N)[K k](j:A k): aA (am d j) (a4 d)/\aM (am d j '' a4 d)/\(∀i∈a4 d,∀m∈a4 d,L (O k*af i m)≤br (am d j i) (am d j m))/\(∀i∈a4 d,∀m∈a4 d,br (am d j i) (am d j m)≤L (e*O k*af i m))/\(∀f:ad k->R,bR (M3) M1 1 f → (∀u∈a4 d,dA (fun v=>f (am d j v)) u)/\aA (fun u=>U (C R (fun v=>f (am d j v)) u)) (a4 d)/\(∀u∈a4 d,U (C R (fun v=>f (am d j v)) u) ≤e*O k*a8 f (am d j u))):=by
 have r:fZ R (a4 d):=by
  intro u n v q a b ha hb a1 l;have h1:=au (n l).1 ha;have h2:=au (q l).1 hb;have h3:=au (n l).2 ha;have h4:=au (q l).2 hb;have b2:a*(d.a l-d.h)+b*(d.a l-d.h)=d.a l-d.h:=by linear_combination (d.a l-d.h)*a1
  have b0:a*(d.a l+d.h)+b*(d.a l+d.h)=d.a l+d.h:=by linear_combination (d.a l+d.h)*a1
  simp only[dd,dz,bo];exact⟨by linarith,by linarith⟩
 have a3:eG (a4 d):=dK _ _;have w:0≤e:=by linarith
 have o:∀u∈a4 d,gu (M3) (M3) ∞ (am d j) u:=fun u n=>by
  have hd:=q.2 n
  cases g:d.k with
  | inl is =>
   simp only[am,bO,g] at hd ⊢;exact dt (b7 o0 j is.1 is.2) hd.1
  | inr s =>
   simp only[am,bO,g] at hd ⊢;have hT:dB R ∞ (fun z:E=>J j+O k•z):=dH.add (g3.const_smul (O k));have ab:gu (M3) (M3) ∞ (fun z:E=>J j+O k•z) u:=contMDiffAt_iff_contDiffAt.mpr hT.contDiffAt;have ar:gu (M3) (M3) ∞ (fun v:E=>aD ((al (o0 (k:=k)) (J j) s).c.symm v)) (J j+O k•u):=dt (al (o0 (k:=k)) (J j) s) (e4 o0 j hd.1).1;exact ar.comp (f:=fun z:E=>J j+O k•z) u ab
 have t:aA (am d j) (a4 d):=fun u n=>(o u n).continuousAt.continuousWithinAt;have x:aM (am d j '' a4 d):=(a3.image_of_continuousOn t).isClosed.measurableSet;have y:∀(f:ad k->R),bR (M3) M1 1 f → (∀u∈a4 d,dA (fun v=>f (am d j v)) u)/\aA (fun u=>U (C R (fun v=>f (am d j v)) u)) (a4 d):=fun f hf=>by
  have a2:∀u∈a4 d,cw R 1 (fun v=>f (am d j v)) u:=fun u n=>((hf _).comp u ((o u n).of_le (by simp))).contDiffAt;exact⟨fun u n=>(a2 u n).differentiableAt cG,fun u n=>((a2 u n).continuousAt_fderiv cG).norm.continuousWithinAt⟩
 refine⟨t,x,?_,?_,fun f hf=>⟨(y f hf).1,(y f hf).2,?_⟩⟩
 ·cases g:d.k with
  | inl is =>
   simp only[am,g];exact fun i h1 m h2=>(jO j is.1 is.2).1 i (by have:=q.2 h1;simp only[bO,g] at this;exact this.1) m (by have:=q.2 h2;simp only[bO,g] at this;exact this.1)
  | inr s =>
   simp only[am,g];exact fun i h1 m h2=>(kz j s).1 i (by have:=q.2 h1;simp only[bO,g] at this;exact this.1) m (by have:=q.2 h2;simp only[bO,g] at this;exact this.1)
 ·cases g:d.k with
  | inl is =>
   simp only[am,ee,g] at p ⊢;exact (jO j is.1 is.2).2.1 (a4 d) e r (fun u n=>by have:=q.2 n;simp only[bO,g] at this;exact this.1) w p
  | inr s =>
   simp only[am,ee,g] at p ⊢;exact (kz j s).2.1 (a4 d) e r (fun u n=>by have:=q.2 n;simp only[bO,g] at this;exact this.1) w p
 ·intro u n
  cases g:d.k with
  | inl is =>
   simp only[am,ee,g] at p ⊢;exact (jO j is.1 is.2).2.2 f hf u e (by have:=q.2 n;simp only[bO,g] at this;exact this.1) w (p u n)
  | inr s =>
   simp only[am,ee,g] at p ⊢;exact (kz j s).2.2 f hf u e (by have:=q.2 n;simp only[bO,g] at this;exact this.1) w (p u n)
lemma fJ:dL ag/\(∀y∈a4 ag,2<(U y)^2/\(U y)^2<9)/\(B 2 0 0,(1:R))∈di∩cm ag:=by
 have c:∀y∈a4 ag,2<(U y)^2/\(U y)^2<9:=fun y d=>by
  have f:=d 0;have e:=d 1;have g:=d 2;simp only[ag,B,bV,fm,fw,gp,mem_Icc] at f e g;rw[bA];exact⟨by nlinarith,by nlinarith⟩
 have b:dL ag:=⟨by simp[ag],fun y d=>by
  have h:=c y d
  exact⟨⟨by linarith,bu (by linarith) (by norm_num)⟩,by linarith⟩⟩
 refine⟨b,c,?_⟩;have i:(U (B 2 0 0))^2=4:=by rw[bA];simp[B];norm_num
 have a:B 2 0 0∈cA ag:=fun l=>by simp[ag]
 exact⟨⟨cq (by linarith) (by norm_num),by rw[i,cd (by norm_num)];norm_num⟩,⟨by simp[a7],a,b.2 (dS b.1 a)⟩⟩
lemma ut{i:S}(s:aq){u:E}{d:R}(e:0<d)(z:u∈bP i)(a1:aB (fun l=>u l-d) (fun l=>u l+d)⊆bP i){y:E}(k : |y i-wY i s u i| < d):0<a7 s*y i:=by
 let a:S:=if i=0 then 1 else 0;have o:a≠i:=by fin_cases i<;>norm_num[a]
 let j:R:=if 0≤u a then 1 else -1;let g:E:=u+(j*d)•aU a (1:R);have b:g a=u a+j*d:=by simp[g]
 have c:∀l:S,l≠a->g l=u l:=fun l v=>by simp[g,v]
 have x:g∈bP i:=a1 fun l=>by
  by_cases v:l=a
  ·subst v
   have p : -d≤j*d/\j*d≤d:=by by_cases n:0≤u a<;>simp[j,n,e.le]
   exact⟨by linarith[b,p.1],by linarith[b,p.2]⟩
  . have he:=c l v;exact⟨by linarith,by linarith⟩
 have q:g i=u i:=c i (Ne.symm o);have r:aC i u+d^2≤aC i g:=by
  have h:a∈ci.erase i:=ev.mpr ⟨o,bQ _⟩;rw[aC,<-eB _ _ h,aC,<-eB _ _ h];have w:∑m∈(ci.erase i).erase a,u m^2 =∑m∈(ci.erase i).erase a,g m^2:=cC rfl fun m hm=>by rw[c m (ev.mp hm).1]
  have t:u a^2+d^2≤g a^2:=by
   rw[b];by_cases n:0≤u a
   . rw[show j=1 from cu n];nlinarith[aI n e.le]
   . rw[show j = -1 from e0 n];nlinarith[aI (neg_nonneg.mpr (pb n)) e.le]
  linarith
 have f:d<a7 s*wY i s u i:=by
  simp only[wY,bV,↓reduceIte,<-e3,<-sq,eM,bM]
  exact bu (by
   rw[b5 (bZ.mpr z.2).le]
   have:=x.2;rw[q] at this;linarith) (lk _)
 have a2:=ct.mp k
 cases s<;>simp only[a7,↓reduceIte,eQ] at f ⊢<;>linarith
lemma tM{n:aL}(q:dL n)(k:N)[K k](j:A k){u:E}(bf:u∈cA n){h:R}(e2:0<h)(he:h≤1/4)(o:aB (fun l=>u l-h) (fun l=>u l+h)⊆a4 n)(gK:∀s:aq,n.k=fp s->h≤√(1-2*aP ((U u)^2))): dN (am n j u) (L (O k*h)) ⊆am n j '' aB (fun l=>u l-h) (fun l=>u l+h):=by
 have p:=eP k;set Qb:a9 E:=aB (fun l=>u l-h) (fun l=>u l+h);intro g cV;rw[Metric.mem_eball] at cV;have w:bv g (am n j u)<O k*h:=(it (by positivity)).mp (aW (j5 _ _) cV)
 cases hkP:n.k with
 | inl is =>
  rcases is with⟨i,s⟩;have a2:u∈bP i:=by
   have:=q.2 (dS q.1 bf);simp only[bO,hkP] at this;exact this.1
  have t:av g∈(b7 o0 j i s).c.source:=by
   have e:=(j4 q k j (dS q.1 bf)).1;simp only[am,bp,hkP] at e w ⊢
   have gw:∀l:S,af (g.1.1 l) ((J j+O k•wY i s u) l:a6) <O k*h:=fun l=>bu (aW (by
    have h1:af (g.1.1 l) ((az j i s u).1.1 l)^2≤bv g (az j i s u)^2:=by
     rw[bv,b5 (by positivity)];linarith[eC (f:=fun m:S=>af (g.1.1 m) ((az j i s u).1.1 m)^2) (fun _ _=>aa _) (bQ l),aa (g.1.2-(az j i s u).1.2)]
    rwa[ao ea e] at h1)
    (eY w (fv _ _) (by norm_num))) (by positivity)
   have dn : |g.1.2-O k*u i| < O k*h:=bu (aW (by
    have b1:(az j i s u).1.2=O k*u i:=ao fy e;rw[<-b1,bv,b5 (by positivity),ak]
    linarith[show 0≤∑m:S,af (g.1.1 m) ((az j i s u).1.1 m)^2 from fY])
    (eY w (fv _ _) (by norm_num))) (by positivity)
   have gf:U (wY i s u) < √2:=bu (by
    rw[b5 (by norm_num),gi s a2.2.le];exact (eO a2.1).2) (by positivity)
   have c0:G j g.1.1≤(O k*(U (wY i s u)+2*h))^2:=by
    have hi : √(G j g.1.1)≤√(G j (az j i s u).1.1)+bv g (az j i s u):=by
     let a:E:=tL fun l=>af ((az j i s u).1.1 l) (J j l:a6);let b:E:=tL fun l=>af (g.1.1 l) ((az j i s u).1.1 l);have ha:U a = √(G j (az j i s u).1.1):=by
      simp[a,G,bC]
     have hb:U b≤bv g (az j i s u):=by
      rw[bC,bv];refine lj ?_;simp only[b,bV,an,ak];linarith[aa (g.1.2-(az j i s u).1.2)]
     have hc : √(G j g.1.1)≤U (a+b):=by
      rw[G,bC];refine lj (d4 fun l _=>?_);simp only[a,b,dd,bV,an,ak];exact aK fr (by rw[hY];exact jt (g.1.1 l) _ _) 2
     exact hc.trans ((iP a b).trans (by linarith))
    have h8 : √(G j (az j i s u).1.1)=O k*U (wY i s u):=by
     rw[ao ea e,er o0 j _ (dJ gf (bu (by norm_num) (by norm_num))),<-aV,iD (by positivity)]
    have h9 : √(G j g.1.1)≤O k*(U (wY i s u)+2*h):=by nlinarith
    have h7:0≤G j g.1.1:=fY;rw[<-b5 h7];exact aK (lk _) h9 2
   have hh : √2<3/2:=bu (by norm_num) (by norm_num)
   have h4:G j g.1.1<(3*O k)^2:=aW c0 (by
    rw[show (3*O k)^2=(O k*3)^2 by ring]
    exact eY (n9 (by linarith) p) (by positivity) (by norm_num))
   obtain⟨x,cn,a1,_⟩:=kG j (by linarith:G j g.1.1≤9*O k^2)
   have dp:g.1.1∈X '' bw (J j) (3*O k):=⟨J j+O k•x.1,by
    rw[dy,bJ,c',aT,aJ p.le]
    have hk:U x.1<3:=bu (by
     have hd:=er o0 j x.1 (aW cn.1 (by norm_num));have g0:g.1.1=X (J j+O k•x.1):=ao ea a1;rw[<-g0] at hd
     nlinarith[ae p]) (by norm_num)
    nlinarith,(ao ea a1).symm⟩
   have y:u+h•aU i (1:R)∈bP i/\u-h•aU i (1:R)∈bP i:=⟨by
    have hm:u+h•aU i (1:R)∈Qb:=fun l=>by
     by_cases hl:l=i
     ·subst hl;have d0:(aU l (1:R):E) l=1:=by simp
      change u l+h*(aU l (1:R):E) l∈Y (u l-h) (u l+h);rw[d0];exact⟨by linarith,by linarith⟩
     ·have d3:(aU i (1:R):E) l=0:=by simp[hl]
      change u l+h*(aU i (1:R):E) l∈Y (u l-h) (u l+h);rw[d3];exact⟨by linarith,by linarith⟩
    have:=q.2 (o hm);simp only[bO,hkP] at this;exact this.1,
    by
     have hm:u-h•aU i (1:R)∈Qb:=fun l=>by
      by_cases hl:l=i
      ·subst hl;have d0:(aU l (1:R):E) l=1:=by simp
       change u l-h*(aU l (1:R):E) l∈Y (u l-h) (u l+h);rw[d0];exact⟨by linarith,by linarith⟩
      ·have d3:(aU i (1:R):E) l=0:=by simp[hl]
       change u l-h*(aU i (1:R):E) l∈Y (u l-h) (u l+h);rw[d3];exact⟨by linarith,by linarith⟩
     have:=q.2 (o hm);simp only[bO,hkP] at this;exact this.1⟩
   have dm : |g.1.2| < O k:=by
    have h1:=ct.mp y.1.1;have h2:=ct.mp y.2.1;have hj:u i+h<1:=by simpa using h1.2
    have hn : -1<u i-h:=by simpa using h2.1
    rw[ct] at dn ⊢;constructor<;>nlinarith
   have a3:∀l:S,|x.1 l-wY i s u l| < h:=fun l=>by
    have ab:=gw l;rw[ao ea a1] at ab;have d2 : |(J j l+O k*x.1 l)-(J j l+O k*wY i s u l)|≤1/2:=by
     have h1 : |x.1 l|≤3:=(an _▸de x.1 l).trans cn.1;have h2 : |wY i s u l|≤2:=(an _▸de (wY i s u) l).trans (by linarith);have h3:O k≤1/1000:=(cW (o0 (k:=k))).trans (gF (by norm_num) (by linarith[show (10:R)≤k from by exact_mod_cast o0]));rw[show (J j l+O k*x.1 l)-(J j l+O k*wY i s u l) =O k*(x.1 l-wY i s u l) by ring,cS,bx p];have f2 : |x.1 l-wY i s u l|≤5:=bS.mpr ⟨by linarith[(bS.mp h1).1,(bS.mp h2).2],by linarith[(bS.mp h1).2,(bS.mp h2).1]⟩;exact (au f2 p.le).trans (by linarith)
    change af ((J j l+O k*x.1 l:R):a6) ((J j l+O k*wY i s u l:R):a6)<O k*h at ab;rw[cU d2,show (J j l+O k*x.1 l) - (J j l+O k*wY i s u l)=O k*(x.1 l-wY i s u l) by ring,cS,bx p] at ab;exact r' ab p.le
   have e1:0<a7 s*x.1 i:=ut s e2 a2 (fun z hz=>by
    have:=q.2 (o hz);simp only[bO,hkP] at this;exact this.1)
    (a3 i)
   have b2:c5 (J j) g.1.1=J j+O k•x.1:=by
    rw[ao ea a1];refine fI ?_;rw[dy,bJ,c',aT,aJ p.le];exact (au cn.1 p.le).trans_lt (by linarith[f6 (o0 (k:=k))])
   exact⟨dp,dm,by
    change 0<a7 s*(c5 (J j) g.1.1 i-J j i);rw[b2];simp only[dd,dz,bo,c']
    nlinarith⟩
  set v:=(b7 o0 j i s).c (av g);have gP:v∈bP i:=(b7 o0 j i s).c.map_source t;have c1:az j i s v=g:=(b7 o0 j i s).c.left_inv t;refine⟨v,fun l=>?_,by simpa[am,hkP] using c1⟩;have d1:O k*af v u<O k*h:=(it (by positivity)).mp (aW ((jO j i s).1 v gP u a2) (by simpa[am,hkP,c1] using cV));have f1 : |v l-u l|≤h:=(an _▸de (v-u) l).trans (bJ v u▸(r' d1 p.le).le);exact⟨by linarith[(bS.mp f1).1],by linarith[(bS.mp f1).2]⟩
 | inr s =>
  have a2:u∈du:=by
   have:=q.2 (dS q.1 bf);simp only[bO,hkP] at this;exact this.1
  have e:=(j4 q k j (dS q.1 bf)).1;simp only[am,bp,hkP] at e w ⊢;have h8 : √(G j (b4 k j s u).1.1)=O k*U u:=by
   rw[ao ea e,er o0 j u (dJ a2.2 (by norm_num)),<-aV,iD (by positivity)]
  have bi:∀l:S,∃vl:R,|vl-u l| < h/\((J j l+O k*vl:R):a6)=g.1.1 l:=fun l=>by
   have ab:af (g.1.1 l) ((J j l+O k*u l:R):a6)<O k*h:=bu (aW (by
    have h1:af (g.1.1 l) ((b4 k j s u).1.1 l)^2≤bv g (b4 k j s u)^2:=by
     rw[bv,b5 (by positivity)];linarith[eC (f:=fun m:S=>af (g.1.1 m) ((b4 k j s u).1.1 m)^2) (fun _ _=>aa _) (bQ l),aa (g.1.2-(b4 k j s u).1.2)]
    simpa[ao ea e,X] using h1)
    (eY w (fv _ _) (by norm_num))) (by positivity)
   obtain⟨r,hr⟩:=fz (g.1.1 l-((J j l+O k*u l:R):a6));set d:=r-ch r;have f':(d:a6)=g.1.1 l-((J j l+O k*u l:R):a6):=by
    rw[(d8 d r).mpr ⟨-ch r,by simp[d]⟩];exact hr
   have hf : |d| = af (g.1.1 l) ((J j l+O k*u l:R):a6):=by
    have h0:af (d:a6) ((0:R):a6) = |d|:=by
     simpa using cU (a:=d) (b:=0) (by simpa using fa r)
    rw[<-h0,f',lg,bJ,e',<-bJ]
   refine⟨u l+(O k)⁻¹*d,?_,?_⟩
   ·simp only[c',cS,bx (fc.mpr p),hf]
    rwa[el p]
   . rw[show J j l+O k*(u l+(O k)⁻¹*d) =(J j l+O k*u l)+d by rw[jx,eW p.ne',oR],hD,f',g2]
  choose vf hvf1 hvf2 using bi
  let v:E:=tL vf;have f3:v∈Qb:=fun l=>by
   have:=ct.mp (hvf1 l);dsimp only[v,bV];exact⟨by linarith,by linarith⟩
  have ar:v∈du:=by
   have:=q.2 (o f3);simp only[bO,hkP] at this;exact this.1
  have c3:X (J j+O k•v)=g.1.1:=funext hvf2
  have dn : |g.1.2-O k*(a7 s * √(1-2*aP ((U u)^2)))| < O k*h:=bu (aW (by
   have b1:(b4 k j s u).1.2=O k*(a7 s * √(1-2*aP ((U u)^2))):=ao fy e;rw[<-b1,bv,b5 (by positivity),ak]
   linarith[show 0≤∑m:S,af (g.1.1 m) ((b4 k j s u).1.1 m)^2 from fY])
   (eY w (fv _ _) (by norm_num))) (by positivity)
  have b0:0<a7 s*g.1.2:=by
   have hg:h≤√(1-2*aP ((U u)^2)):=gK s hkP;have df:=ct.mp dn
   cases s<;>simp only[a7,↓reduceIte,eQ,bM,ko,pg] at df ⊢<;>nlinarith
  have t:av g∈(al (o0 (k:=k)) (J j) s).c.source:=⟨⟨J j+O k•v,(e4 o0 j ar).1.1,c3⟩,b0⟩;have c1:b4 k j s v=g:=by
   have hl:=(al (o0 (k:=k)) (J j) s).c.left_inv t;have h6:(al (o0 (k:=k)) (J j) s).c (av g)=J j+O k•v:=by
    change c5 (J j) g.1.1=_;rw[<-c3];exact fI (e4 o0 j ar).1.1
   rw[h6] at hl;exact hl
  exact⟨v,f3,c1⟩
lemma ec{a:aL}{g:E->R}(b:aA g (a4 a)): ah g (a4 a):=kA b
lemma ik(a:aL):aM (a4 a):=bK _ _
lemma ts(k:N)[K k](j:A k)(f:ad k->R)(hf:bR (M3) M1 1 f)(m:N)(_:m≠0): ∫y in a4 ag,|f (am ag j y)| ^ m ≤(O k^3)⁻¹*∫x in {x:E|2*O k^2<(U (x-J j))^2/\(U (x-J j))^2<9*O k^2},|f (D k T x)| ^ m:=by
 have c:=eP k;let gP:aL->E->R:=fun p u=>f (am p j u);set a:a9 E:={x:E|2*O k^2<(U (x-J j))^2/\(U (x-J j))^2<9*O k^2};have e:aM a:=((a' P ((bs.comp (bI.sub P)).pow 2)).inter (a' ((bs.comp (bI.sub P)).pow 2) P)).measurableSet;have l:ah (fun x=>|f (D k T x)| ^ m) a:=by
  have h:∀x∈a,∀r:A k,2*O k^2<G r (X x):=fun x q r=>by
   let y:E:=(O k)⁻¹•(x-J j);have c1:x=J j+O k•y:=by simp[y,dW c.ne']
   have bf:O k^2*(U y)^2=(U (x-J j))^2:=by
    simp[y,aT,aJ (bY.mpr c.le),aV,eW (ae c).ne']
   have b0:U y<3:=bu (by nlinarith[q.2,ae c]) (by norm_num);have hd:=er o0 j y (dJ b0 (by norm_num));rw[<-c1,bf] at hd
   by_cases v:r=j
   . subst v;rw[hd];exact q.1
   ·have h3:=ef (o0 (k:=k))
    have b1:G j (X x)<(1/(3*(k:R)))^2:=by
     rw[hd];nlinarith[q.2,ae c]
    exact bF (by nlinarith[ae c]) (f4 o0 (Ne.symm v) _ b1)
  have bi:aA (fun x=>|f (D k T x)| ^ m) a:=fun x q=>by
   have a3:∀w,(∀r:A k,2*O k^2<G r (X w)) → (D k T w).1=(X w,O k):=fun w hw=>by
    simp only[D,bh (fun r=>(hw r).le),a7,↓reduceIte,bM];rfl
   have d1:dl (D k T) x:=(Topology.IsInducing.subtypeVal.continuousAt_iff (f:=D k T)).mpr (((iV.prodMk P).continuousAt).congr (by
    filter_upwards[wc (ed k) (h x q)] with w hw using (a3 w hw).symm))
   exact ((hf.continuous.continuousAt.comp d1).abs.pow m).continuousWithinAt
  obtain⟨g,hM⟩:=wa iL hf.continuous.continuousOn
  have d3:M a<⊤:=aW (bH (fun x q=>by
   rw[gZ,bJ];exact cq (by linarith[q.2]) (by positivity) :
   a⊆k2 (J j) (3*O k)))
   (we (gD _ _))
  have:da (vR a):=⟨by rwa[co]⟩
  exact ji (eS (max 0 g^m)) (bi.aestronglyMeasurable e) (be _ fun x=>by
   rw[aJ (by positivity)]
   exact aK (bX _) ((an _▸hM (D k T x) (eE _)).trans (cE _ _)) m)
 let b:E->E:=fun y=>J j+O k•y;let d:E->E:=fun x=>(O k)⁻¹•(x-J j);have s:hH b (a4 ag) a:=fun y o=>by
  have hb:=fJ.2.1 y o;have c3:(U (b y-J j))^2=O k^2*(U y)^2:=by
   simp[b,aT,aJ c.le,aV]
  change 2*_<_/\_<_;rw[c3];exact⟨by nlinarith[ae c],by nlinarith[ae c]⟩
 have ar:∀y∈a4 ag,d (b y)=y:=fun y _=>by simp[d,b,ju c.ne']
 have c0:gv ((O k)⁻¹).toNNReal d a:=fun dm _ df _=>by
  rw[g7,g7];have hc:(((O k)⁻¹).toNNReal:V)=L (O k)⁻¹:=rfl;rw[hc,<-aQ (bY.mpr c.le)];refine bB (n5 ?_);simp[d,bJ,<-smul_sub,nj,aT,aJ (bY.mpr c.le)]
 let i:E->R:=a.indicator fun x=>|f (D k T x)| ^ m;have dp:aE b:=(P (y:=J j)).add ((P (y:=O k)).smul bI);have n:∀y∈a4 ag,|gP ag y| ^ m = |f (D k T (b y))| ^ m:=fun y o=>by
  have hb:=fJ.2.1 y o;have:am ag j y=D k T (b y):=jF j T hb.1.le (bu (by linarith[hb.2]) (by norm_num));simp[gP,this]
 have dn:=(M:bD E).integral_comp_smul (fun z=>i (J j+z)) (O k)⁻¹;have cV:=qW (μ:=(M:bD E)) (fun x=>i x) (J j);have ab:c7 i:=l.integrable_indicator e;have d0:∫y in a4 ag,|gP ag y| ^ m≤∫y:E,i (b y):=by
  rw[<-fQ (ik _)]
  have cn:c7 ((a4 ag).indicator fun y=>|gP ag y| ^ m):=((((hf.continuous.comp_continuousOn (by
   have d2:∀u∈a4 ag,cw R 1 (ee ag) u:=fun u t=>((lR T u (fJ.1.2 t).1).contDiffAt (wc jI (fJ.1.2 t).1)).of_le (by simp);obtain⟨g,hM⟩:=wa (dK _ _) (fun u t=>((d2 u t).continuousAt_fderiv cG).norm.continuousWithinAt)
   exact (et fJ.1 (cJ 1 g) (fun u t=>(aJ (bn (C R (ee ag) u))▸hM u t).trans (cE 1 g)) k j).1)).abs.pow m)|>ec).integrable_indicator (ik _))
  have b2:c7 (fun y:E=>i (b y)):=by
   have h1:c7 (fun z:E=>i (J j+z)):=ab.comp_add_left (J j);simpa[b,lA] using h1.comp_smul c.ne'
  exact l8 cn b2 fun y=>by
   by_cases o:y∈a4 ag
   . simp only[aG o,n y o,i,aG (s o),bz]
   . rw[bq o];exact indicator_nonneg (fun _ _=>by positivity) _
 have a2:∫y:E,i (b y)=(O k^3)⁻¹*∫x in a,|f (D k T x)| ^ m:=by
  have a1:∫y:E,i (J j+O k•y) =(O k)⁻¹^3*∫z:E,i (J j+z):=by
   simpa[bx c,bo] using (M:bD E).integral_comp_smul (fun z:E=>i (J j+z)) (O k)
  rw[show (fun y=>i (b y))=fun y=>i (J j+O k•y) from rfl,a1,cV,fQ e,dQ]
 exact d0.trans_eq a2
lemma q1(k:N)[K k](s:aq): rM (D k s '' ai k)≤1:=by
 have a:=ao (fun μ:bD (ad k)=>μ c4) (iZ k s);rw[gR ((eL k s).aemeasurable (dv k).measurableSet) qR,preimage_univ,co,co] at a;rw[<-a,<-ur];exact bH (μ:=M) fun x b i=>bl (b.1 i)
lemma pT{b d:Type*}[gx b][Fintype d](a:bD b)(s:d->a9 b)(c:R)(h:∀i,a (s i)≤L c): a (⋃ i,s i)<⊤:=aW ((iA a s).trans (d4 fun i _=>h i)) (uY.mpr fun _ _=>dY)
lemma q2(k:N)[K k]{c:R}(b:∀j:A k,rM (bG j)≤L c): rM (c4:a9 (ad k))<⊤:=by
 let a:=(D k T '' ai k∪D k F '' ai k)∪⋃ j:A k,c6 k j;have d:rM (c4:a9 (ad k))≤(rM (D k T '' ai k) + rM (D k F '' ai k))+rM (⋃ j:A k,c6 k j):=((bH fun x _=>if h:x∈a then cI h else cp ⟨trivial,h⟩).trans ((gq a (c4\a)).trans_eq (by rw[nM k,dU]))).trans ((gq _ _).trans (rs (gq _ _) _))
 exact aW d (ql.mpr ⟨ql.mpr ⟨aW (q1 k T) oe,aW (q1 k F) oe⟩,pT (rM) (c6 k) c fun j=>by
  have e:c6 k j⊆bG j:=fun _ (h:_≤2*_)=>b3 h (c8 (by norm_num:(2:R)≤9) (aa _))
  exact (bH (μ:=rM) e).trans (b j)⟩)
lemma sw{g:E->R}(j:aA g (a4 ag)){a:R}(b:0<a)(c:wd (M (a4 ag))=a)(d:(a⁻¹*∫y in a4 ag,g y)^2≤a⁻¹*∫y in a4 ag,|g y| ^ 2): (a⁻¹*∫y in a4 ag,g y)^6≤a⁻¹*∫y in a4 ag,|g y| ^ 6:=by
 have n:aA (fun y=>g y^2) (a4 ag):=j.pow 2;have o:(L 3:V)≠0:=ne_of_gt (kQ.mpr (by norm_num));have p:M (a4 ag)<⊤:=by
  unfold a4;rw[cf (fun _=>by linarith[fJ.1.1])];exact dY
 have:da (vR (a4 ag)):=⟨by rwa[co]⟩;have f:Real.HolderConjugate 3 (3/2):=by
  rw[Real.holderConjugate_iff];constructor<;>norm_num
 have e:eR (fun y=>g y^2) (L 3) (vR (a4 ag)):=⟨n.aestronglyMeasurable (bK _ _),by
  rw[eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) fk,f7 (by norm_num)];have k:aA (fun y=>(U (g y^2))^(3:R)) (a4 ag):=fun y r=>(n y r).norm.rpow_const (cp (by norm_num));have l:=(iy (be _ fun y=>lh (bn (g y^2)) (3:R))).mp (ec k).hasFiniteIntegral;refine rZ (cg fun y=>?_) l
  rw[<-jy,oc (bn _) (by norm_num)]⟩
 have h:=MeasureTheory.integral_mul_norm_le_Lp_mul_Lq f e (k0 (1:R));have q:∫y in a4 ag,|g y| ^ 2 ≤(∫y in a4 ag,|g y| ^ 6)^(1/3:R)*a^(2/3:R):=by
  refine (n5 (cZ (bK _ _) fun y _=>by
   rw[ak,norm_one,cz,aJ (aa _)])).trans (h.trans_eq ?_)
  congr 1
  ·congr 1
   refine cZ (ik _) fun y _=>?_;rw[aJ (aa _),<-ak,<-dg |g y| 2,<-d5 (bX _)];norm_num
  ·have m:∫_y in a4 ag,(U (1:R))^((3/2:R))=a:=by
    simp[e8,c]
   rw[m];congr 1;norm_num
 have s:(a⁻¹*∫y in a4 ag,|g y| ^ 2)^3≤a⁻¹*∫y in a4 ag,|g y| ^ 6:=by
  have i:0≤∫y in a4 ag,|g y| ^ 6:=cY fun _=>by positivity
  calc
   (a⁻¹*∫y in a4 ag,|g y| ^ 2)^3 ≤ (a⁻¹*((∫y in a4 ag,|g y| ^ 6)^(1/3:R)*a^(2/3:R)))^3:=aK (by positivity) (au q (by positivity)) 3
   _=a⁻¹^3*((a^(2/3:R))^3*((∫y in a4 ag,|g y| ^ 6)^(1/3:R))^3):=by ring
   _=a⁻¹*∫y in a4 ag,|g y| ^ 6:=by
    rw[<-dg (a^_) 3,<-d5 b.le,<-dg ((∫y in _,_)^_) 3,<-d5 i];norm_num;field_simp
 exact (show (a⁻¹*∫y in a4 ag,g y)^6=((a⁻¹*∫y in a4 ag,g y)^2)^3 by ring) ▸(aK (aa _) d 3).trans s
lemma sO(q:di):∃b:aL,dL b/\q.1∈cm b:=by
 have x:∀p:di,∃b:aL,dL b/\p.1∈cm b:=fun⟨p,hp⟩=>by
  have d:∀(v:(S × aq) ⊕ aq) (a:E),a∈bO ⟨v,a,1⟩->∃m>0,dL ⟨v,a,m⟩:=fun v a j=>by
   obtain⟨r,hr,t⟩:=iB.mp (pO ⟨v,a,1⟩) a j;refine⟨r/4,by positivity,by positivity,fun u n=>t ?_⟩;rw[dy,bJ];refine bu ?_ hr.le;rw[bA];have h0 : |u 0-a 0| ≤ r/4:=bS.mpr ⟨by linarith[(n 0).1],by linarith[(n 0).2]⟩;have h1 : |u 1-a 1| ≤ r/4:=bS.mpr ⟨by linarith[(n 1).1],by linarith[(n 1).2]⟩;have h2 : |u 2-a 2| ≤ r/4:=bS.mpr ⟨by linarith[(n 2).1],by
   linarith[(n 2).2]⟩;have s0:(u 0-a 0)^2≤(r/4)^2:=by rw[<-ak];exact aK (bX _) h0 2
   have s1:(u 1-a 1)^2≤(r/4)^2:=by rw[<-ak];exact aK (bX _) h1 2
   have s2:(u 2-a 2)^2≤(r/4)^2:=by rw[<-ak];exact aK (bX _) h2 2
   simp only[dZ];nlinarith[ae hr]
  by_cases k:p.2=0
  ·have o:(U p.1)^2=3/2:=by
    rw[<-kL,<-k];exact (gL (by rw[k];norm_num)).mp hp.2
   have w:∃i:S,1/2≤p.1 i^2:=by
    by_contra e;push Not at e;rw[bA] at o;linarith[e 0,e 1,e 2]
   obtain⟨i,w⟩:=w;have y:p.1 i≠0:=fun h0=>by rw[h0] at w;norm_num at w
   let s:=dD (p.1 i);have a1:0<a7 s*p.1 i:=by
    rcases fE y with z|f
    . simp[s,fh (cF.mpr z.le),a7];linarith
    . simp[s,fi f,a7];linarith
   let a:E:=tL fun l=>if l=i then p.2 else p.1 l;have ho:aC i a=(U p.1)^2-p.1 i^2:=by
    rw[bC,b5 fY,<-eB _ _ (bQ i),aC];simp only[an,ak,c'];exact cC rfl fun l hl=>by simp[a,(ev.mp hl).1]
   have h:a∈bP i:=⟨by simp[a,k],by rw[ho,o];simp only[a,bV,↓reduceIte,k,kL];linarith⟩;have c:a∈bO ⟨hO (i,s),a,1⟩:=⟨h,by rw[gi T h.2.le];linarith[(eO h.1).2]⟩;obtain⟨m,a2,g⟩:=d (hO (i,s)) a c;refine⟨⟨hO (i,s),a,m⟩,g,a1,⟨fun l=>?_,c⟩⟩;change |a l-a l| < m/2;rw[lO,gy];linarith
  ·let s:=dD (p.2)
   have ab:0<a7 s*p.2:=by
    rcases fE k with z|f
    . simp[s,fh (cF.mpr z.le),a7];linarith
    . simp[s,fi f,a7];linarith
   have a3:3/2<(U p.1)^2:=io.mp (by nlinarith[hp.2,ic k]);have c:p.1∈bO ⟨fp s,p.1,1⟩:=⟨⟨a3,aW hp.1 (by norm_num)⟩,aW (aK (bn _) hp.1 2) (by norm_num)⟩;obtain⟨m,a2,g⟩:=d (fp s) p.1 c;exact⟨⟨fp s,p.1,m⟩,g,ab,fun l=>by simp;try positivity,c⟩
 exact x q
lemma tz(i:cs aL)(adj:aL->aL->Prop)(f e:R)(_:1 ≤ f)(_:0<e)(k:N)[K k](j:A k)(_:∀c d,adj c d->0<wd (M {u:E|u∈cA c/\bp c u∈cm d})/\aM {u:E|u∈cA c/\bp c u∈cm d}/\{u:E|u∈cA c/\bp c u∈cm d}⊆a4 c)(o:∀c d,adj c d->∀u∈{u:E|u∈cA c/\bp c u∈cm d},cl d (bp c u)∈cA d/\am c j u=am d j (cl d (bp c u)))(t:∀c∈i,dL c)(m:∀c d,adj c d->c∈i/\d∈i/\(di∩(cm c∩cm d)).Nonempty)(g:∀c∈i,∀u₁∈a4 c,∀u₂∈a4 c,br (am c j u₁) (am c j u₂)≤L (4*f*e*O k)): ∀(l:List aL),l.IsChain adj → ∀c d,c∈i->l.head?=ks c->l.getLast?=ks d → ∀u∈a4 c,∀v∈a4 d,br (am c j u) (am d j v) ≤L ((l.length:R)*(4*f*e*O k)):=by
 have ab:=eP k;intro l;induction l with
 | nil => intro _ _ _ _ h;simp at h
 | cons a tl ih =>
  intro hc c d a2 hP hQ u hu v hv;simp only[List.head?_cons,Option.some.injEq] at hP;subst a
  cases tl with
  | nil =>
   simp only[List.getLast?_singleton,Option.some.injEq] at hQ;subst d;simpa using g c a2 u hu v hv
  | cons b rest =>
   have n:adj c b:=(mr.mp hc).1;have a3:(b :: rest).IsChain adj:=(mr.mp hc).2;obtain⟨p,x,a1,s⟩:=(m _ _ n).2.2;obtain⟨r,w⟩:=jM x.2 a1;have z:cl c p∈{u:E|u∈cA c/\bp c u∈cm b}:=⟨r,w.symm▸s⟩;obtain⟨y,q⟩:=o c b n _ z
   calc
    br (am c j u) (am d j v) ≤ br (am c j u) (am c j (cl c p)) +br (am b j (cl b (bp c (cl c p)))) (am d j v):=by
     rw[<-q];exact o' _ _ _
    _≤L (4*f*e*O k) +L (((b :: rest).length:R)*(4*f*e*O k)):=cx (g c (m c b n).1 u hu _ (dS (t c (m c b n).1).1 r)) (ih a3 b d (m c b n).2.1 rfl (by simpa using hQ) _ (dS (t b (m c b n).2.1).1 y) v hv)
    _=L (((c :: b :: rest).length:R)*(4*f*e*O k)):=by
     rw[<-e7 (by positivity) (by positivity)];congr 1;simp[qL];ring
lemma tF(g:cs aL)(a3:∀a∈g,dL a){c d z_min:R}(c0:1≤c)(p:0<d)(c1:∀a∈g,∀u∈a4 a,U (C R (ee a) u)≤c)(a2:∀a∈g,d≤a.h/2)(b0:∀a∈g,∀s:aq,a.k=fp s->∀y∈a4 a,z_min≤√(1-2*aP ((U y)^2)))(k:N)[K k](j:A k)(o:∀q∈bG j,∃a∈g,∃u∈cA a,am a j u=q): let z:=min (min (d/(2*c)) (1/4)) z_min;∀q∈bG j,∀e:R,0<e->e≤z → L ((O k*e)^3) ≤ rM (dN q (L (2*c*O k*e)))/\rM (dN q (L (O k*e))) ≤L ((2*c*O k*e)^3):=fun q hq e ab x=>by
 have c3:=eP k;let z:R:=min (min (d/(2*c)) (1/4)) z_min
 obtain⟨a,m,u,t,rfl⟩:=o q hq;have ar:=et (a3 a m) c0 (c1 a m) k j;have a1:e≤a.h/2:=by
  have h1:e≤d/(2*c):=x.trans ((ey _ _).trans (ey _ _));have h2:d/(2*c)≤d:=mV p.le (by linarith);have h3:d≤a.h/2:=a2 a m;linarith
 let Qs:a9 E:=aB (fun l=>u l-e/2) (fun l=>u l+e/2);have i:Qs⊆a4 a:=fun v hv l=>by
  have:=ct.mp (t l);exact⟨by linarith[(hv l).1],by linarith[(hv l).2]⟩
 have bf:M Qs=L (e^3):=by
  dsimp only[Qs];rw[cf (fun _=>by linarith),d9];congr 1;simp only[lv];ring
 refine⟨?_,?_⟩
 ·have b1:am a j '' Qs ⊆dN (am a j u) (L (2*c*O k*e)):=by
   rintro _ ⟨v,hv,rfl⟩;rw[Metric.mem_eball,oY];have hd:af u v<2*e:=by
    rw[bJ];refine bu ?_ (by positivity);rw[bA];have b:∀l:S,(u l-v l)^2≤(e/2)^2:=fun l=>by
     have : |u l-v l|≤e/2:=bS.mpr ⟨by linarith[(hv l).2],by linarith[(hv l).1]⟩;rw[<-ak];exact aK (bX _) this 2
    simp only[dZ];nlinarith[b 0,b 1,b 2,ae ab]
   refine aW (ar.2.2.2.1 u (dS (a3 a m).1 t) v (i hv)) ?_
   exact (it (by positivity)).mpr (by
    have:=n9 hd (show 0<c*O k by positivity);linarith)
  calc
   L ((O k*e)^3) = L (O k^3)*M Qs:=by
    rw[bf,<-aQ (by positivity)];congr 1;ring
   _ ≤ rM (am a j '' Qs):=m6 3 c3 (fun r h1 w h2=>ar.2.2.1 r (i h1) w (i h2))
   _ ≤ rM _:=bH b1
 ·let Qb:a9 E:=aB (fun l=>u l-e) (fun l=>u l+e)
  have b2:e≤a.h/2:=a1;have f:Qb⊆a4 a:=fun v hv l=>by
   have:=ct.mp (t l);exact⟨by linarith[(hv l).1],by linarith[(hv l).2]⟩
  have n:dN (am a j u) (L (O k*e)) ⊆am a j '' Qb:=tM (a3 a m) k j t ab (x.trans ((ey _ _).trans (fe _ _))) f (fun s cn=>(x.trans (fe _ _)).trans (b0 a m s cn u (dS (a3 a m).1 t)));have bi:M Qb=L ((2*e)^3):=by
   dsimp only[Qb];rw[cf (fun _=>by linarith),d9];congr 1;simp only[lv];ring
  calc
   rM (dN (am a j u) (L (O k*e))) ≤ rM (am a j '' Qb):=bH n
   _≤L ((c*O k)^3)*M Qb:=kI 3 (by positivity) (fun r h1 w h2=>ar.2.2.2.1 r (f h1) w (f h2))
   _=L ((2*c*O k*e)^3):=by
    rw[bi,<-aQ (by positivity)];congr 1;ring
lemma tu(d:cs aL)(s:∀a∈d,dL a){b:R}(r:1≤b)(y:∀a∈d,∀u∈a4 a,U (C R (ee a) u)≤b)(k:N)[K k](j:A k)(f:ad k->R)(t:bR (M3) M1 1 f)(e:ah (fun q=>a8 f q^2) (bc j) (rM))(a:aL)(l:a∈d): ∫u in a4 a,(U (C R (fun v=>f (am a j v)) u))^2 ≤b^2*(O k)⁻¹*∫q in bc j,a8 f q^2∂rM:=by
 have o:=eP k;let gP:aL->E->R:=fun a u=>f (am a j u);let p:R:=∫q in bc j,a8 f q^2∂rM;have g:0≤p:=iY;have c:=et (s a l) r (y a l) k j;have i:=c.2.2.2.2 f t;have w:=(nH (ik _) c.1 o (kj o.le r) c.2.2.1 c.2.2.2.1 c.2.1 (((d7 t).pow 2).measurable.ennreal_ofReal)).1;have h:am a j '' a4 a⊆bc j:=by
  rintro _ ⟨u,hu,rfl⟩;exact (j4 (s a l) k j hu).2
 have n:∫u in a4 a,a8 f (am a j u)^2≤(O k^3)⁻¹*p:=by
  have hi:ah (fun u=>a8 f (am a j u)^2) (a4 a):=(((d7 t).pow 2).continuousOn.comp c.1 (mI _ _))|>ec;have z:L (O k^3*∫u in a4 a,a8 f (am a j u)^2) ≤L p:=by
   rw[aQ (by positivity),cP hi (aY),cP e (aY)];exact w.trans (jl h)
  have m:=(gj g).mp z;rw[<-kg (fc.mpr (fu o 3)),lA];exact m
 have x:ah (fun u=>(U (C R (gP a) u))^2) (a4 a):=(i.2.1.pow 2)|>ec;have a1:ah (fun u=>(b*O k)^2*a8 f (am a j u)^2) (a4 a):=((((d7 t).pow 2).continuousOn.comp c.1 (mI _ _)).const_mul _)|>ec
 calc
  ∫u in a4 a,(U (C R (gP a) u))^2 ≤ ∫u in a4 a,(b*O k)^2*a8 f (am a j u)^2:=gY x a1 (bK _ _) fun u hu=>by
   have:=aK (bn _) (i.2.2 u hu) 2;simpa[aV,e3] using this
  _=(b*O k)^2*∫u in a4 a,a8 f (am a j u)^2:=db _ _
  _≤(b*O k)^2*((O k^3)⁻¹*p):=au n (by positivity)
  _=b^2*(O k)⁻¹*p:=by field_simp
lemma tx(b:cs aL)(r:∀a∈b,dL a){c i:R}(n:1≤c)(v:∀a∈b,∀u∈a4 a,U (C R (ee a) u)≤c)(k:N)[K k](j:A k)(d:∀q∈bG j,∃a∈b,∃u∈cA a,am a j u=q)(e:rM (bG j)≤L (i*O k^3))(f:ad k->R)(hf:bR (M3) M1 1 f)(m:N): ∫q in bG j,|f q| ^ m∂rM ≤(c*O k)^3*∑a∈b,∫u in a4 a,|f (am a j u)| ^ m:=by
 have o:=eP k;let w:aL->E->R:=fun a u=>f (am a j u);have l:aE (fun q:ad k=>|f q| ^ m):=(hf.continuous.abs).pow m;have p:bG j⊆⋃ a∈b,am a j '' a4 a:=fun q z=>by
  obtain⟨a,h,u,y,rfl⟩:=d q z;exact gs.mpr ⟨a,h,ew _ (dS (r a h).1 y)⟩
 have x:L (∫q in bG j,|f q| ^ m∂rM) ≤L ((c*O k)^3*∑a∈b,∫u in a4 a,|w a u| ^ m):=by
  rw[cP (pJ (tc j).measurableSet (aW e dY) l) (be _ fun _=>by positivity)]
  calc
   ∫⁻q in bG j,L (|f q| ^ m)∂rM ≤ ∑a∈b,∫⁻q in am a j '' a4 a,L (|f q| ^ m)∂rM:=(jl p).trans (tU _ b _ _)
   _≤∑a∈b,L ((c*O k)^3) *L (∫u in a4 a,|w a u| ^ m):=d4 fun a h=>by
    have g:=et (r a h) n (v a h) k j;have t:=(nH (ik _) g.1 o (kj o.le n) g.2.2.1 g.2.2.2.1 g.2.1 l.measurable.ennreal_ofReal).2;have s:ah (fun u=>|f (am a j u)| ^ m) (a4 a):=ec (l.continuousOn.comp g.1 (mI _ _));rwa[<-cP s (be _ fun _=>by positivity)] at t
   _=L ((c*O k)^3*∑a∈b,∫u in a4 a,|w a u| ^ m):=by
    rw[<-eg,aQ (by positivity),qo fun a _=>cY fun _=>by positivity]
 exact (gj (aI (by positivity) (fl fun a _=>cY fun _=>by positivity))).mp x
lemma tt(p:cs aL)(dm:∀d∈p,dL d){o m n q:R}(d1:1 ≤ o)(b0:0 < m)(d3:∀d∈p,∀u∈a4 d,U (C R (ee d) u) ≤ o)(a2:∀d∈p,wd (M (a4 d))=(2*d.h)^3)(w:∀(c:S->R)(s:R),0 < s->∀u:E->R,(∀x∈aB c fun i=>c i+s,dA u x) → aA (fun x=>U (C R u x)) (aB c fun i=>c i+s) → (∫x in aB c fun i=>c i+s,(u x-(wd (M (aB c fun i=>c i+s)))⁻¹*∫y in aB c fun i=>c i+s,u y)^6)^(1/3:R) ≤ m*∫x in aB c fun i=>c i+s,(U (C R u x))^2)(k:N)[K k](j:A k)(f:ad k->R)(hf:bR (M3) M1 1 f){r I6:R}(cV:0 ≤ r)(_:0≤I6)(_:0≤n)(_:0<q)(t:∀d∈p,∫u in a4 d,(U (C R (fun v=>f (am d j v)) u))^2 ≤ o^2*(O k)⁻¹*r)(ab:∀d∈p,((wd (M (a4 d)))⁻¹*∫u in a4 d,f (am d j u))^2 ≤2*((wd (M (a4 ag)))⁻¹*∫u in a4 ag,f (am ag j u))^2+n*(O k)⁻¹*r)(a1:((wd (M (a4 ag)))⁻¹*∫u in a4 ag,f (am ag j u))^6 ≤q⁻¹*(O k^3)⁻¹*I6)(d:aL)(a3:d∈p): ∫u in a4 d,|f (am d j u)| ^ 6 ≤(32*m^3*o^6+32*(2*d.h)^3*(5*n^3))*(O k^3)⁻¹*r^3 +(1024*(2*d.h)^3*q⁻¹)*(O k^3)⁻¹*I6:=by
 have e2:=eP k;let z:aL->E->R:=fun d u=>f (am d j u);let e:aL->R:=fun d=>(wd (M (a4 d)))⁻¹*∫u in a4 d,z d u;have hv:=dm d a3;have bi:=et hv d1 (d3 d a3) k j;have b1:=bi.2.2.2.2 f hf;have hc:=hf.continuous.comp_continuousOn bi.1;have c1:M (a4 d)<⊤:=by
  unfold a4;rw[cf (fun _=>by linarith[hv.1])];exact dY
 have:da (vR (a4 d)):=⟨by rwa[co]⟩;have f1:∫u in a4 d,|z d u| ^ 6 ≤32*(∫u in a4 d,(z d u-e d)^6)+32*(2*d.h)^3*e d^6:=by
  have h6:∀a b:R,|a+b| ^ 6≤32*a^6+32*b^6:=fun a b=>by
   have h2:(a+b)^2≤2*(a^2+b^2):=by nlinarith[aa (a-b)]
   have h3:(a^2+b^2)^3≤4*(a^6+b^6):=by
    have:4*(a^6+b^6)-(a^2+b^2)^3 =3*(a^2+b^2)*(a^2-b^2)^2:=by ring
    nlinarith[aa a,aa b,aa (a^2-b^2)]
   calc
    |a+b| ^ 6=((a+b)^2)^3:=by rw[<-ak];ring
    _≤(2*(a^2+b^2))^3:=aK (aa _) h2 3
    _=8*(a^2+b^2)^3:=by ring
    _≤8*(4*(a^6+b^6)):=by linarith
    _=32*a^6+32*b^6:=by ring
  have df:=ec (g:=fun u=>(z d u-e d)^6) ((hc.sub cD).pow 6);have cn:c7 (fun _:E=>32*e d^6) (vR (a4 d)):=gT c1.ne;have b2:c7 (fun u:E=>32*(z d u-e d)^6) (vR (a4 d)):=df.const_mul 32;have c3:=gY (ec (hc.abs.pow 6)) (b2.add cn) (bK _ _) fun u _=>by
   change |z d u| ^ 6≤32*(z d u-e d)^6+32*e d^6;simpa using h6 (z d u-e d) (e d)
  change ∫u in a4 d,|z d u| ^ 6≤∫u in a4 d,(32*(z d u-e d)^6+32*e d^6) at c3;rw[eD b2 cn,db,gV,e8,co,a2 d a3,bo] at c3;linarith
 have d0:∫u in a4 d,(z d u-e d)^6 ≤ m^3*o^6*(O k^3)⁻¹*r^3:=by
  have ar:aB (fun l=>d.a l-d.h) (fun l=>(d.a l-d.h)+2*d.h) =a4 d:=by congr 1;ext l;ring
  have hs:=w (fun l=>d.a l-d.h) (2*d.h) (by linarith[hv.1]) (z d) (by rw[ar];exact b1.1) (by rw[ar];exact b1.2.1);rw[ar] at hs;have bf:=aK (by positivity) hs 3;rw[<-dg _ 3,<-d5 (cY fun _=>by positivity)] at bf;norm_num at bf
  calc
   ∫u in a4 d,(z d u-e d)^6 ≤ (m*∫u in a4 d,(U (C R (z d) u))^2)^3:=bf
   _≤(m*(o^2*(O k)⁻¹*r))^3:=aK (by positivity) (au (t d a3) b0.le) 3
   _=m^3*o^6*(O k^3)⁻¹*r^3:=by rw[<-dQ];ring
 have e1:e d^6≤4*(2*e ag^2)^3+4*(n*(O k)⁻¹*r)^3:=by
  have h3:∀x y:R,0≤x->0≤y->(x+y)^3≤4*x^3+4*y^3:=fun x y hx hy=>by
   have:4*x^3+4*y^3-(x+y)^3=3*(x+y)*(x-y)^2:=by ring
   nlinarith[aa (x-y)]
  calc
   e d^6=(e d^2)^3:=by ring
   _≤(2*e ag^2+n*(O k)⁻¹*r)^3:=aK (aa _) (ab d a3) 3
   _≤_:=h3 _ _ (by positivity) (by positivity)
 have dp:e ag^6≤q⁻¹*(O k^3)⁻¹*I6:=a1;have d2:0<(2*d.h)^3:=by linarith[fu hv.1 3]
 have c0:e d^6≤32*(q⁻¹*(O k^3)⁻¹*I6) +4*n^3*(O k^3)⁻¹*r^3:=by
  have h1:4*(2*e ag^2)^3=32*e ag^6:=by ring
  have h2:4*(n*(O k)⁻¹*r)^3=4*n^3*(O k^3)⁻¹*r^3:=by
   rw[<-dQ];ring
  linarith
 calc
  ∫u in a4 d,|z d u| ^ 6 ≤ 32*(m^3*o^6*(O k^3)⁻¹*r^3) +32*(2*d.h)^3*(32*(q⁻¹*(O k^3)⁻¹*I6) +4*n^3*(O k^3)⁻¹*r^3):=by
   nlinarith[au c0 d2.le]
  _≤_:=by
   have dn:0≤(2*d.h)^3*n^3*(O k^3)⁻¹*r^3:=by positivity
   linarith
lemma tn{adj:aL->aL->Prop}{avgP:aL->R}{e:R}(_:0≤e)(f:∀c d,adj c d->|avgP c-avgP d|≤√e): ∀l:List aL,l.IsChain adj->∀c d,l.head?=ks c->l.getLast?=ks d →
 |avgP c-avgP d|≤(l.length:R) * √e:=by
 intro l;induction l with
 | nil => intro _ _ _ h;simp at h
 | cons a tl ih =>
  intro j c d m k;simp only[List.head?_cons,Option.some.injEq] at m;subst a
  cases tl with
  | nil =>
   simp only[List.getLast?_singleton,Option.some.injEq] at k;subst d
   simp;try positivity
  | cons b rest =>
   have g:adj c b:=(mr.mp j).1;have i:(b :: rest).IsChain adj:=(mr.mp j).2;have n : |avgP c-avgP b|≤√e:=f c b g
   calc
    |avgP c-avgP d|≤|avgP c-avgP b| + |avgP b-avgP d|:=mQ _ _ _
    _≤√e+((b :: rest).length:R) * √e:=cx n (ih i b d rfl (by simpa using k))
    _=(((c :: b :: rest).length:R)) * √e:=by simp[qL];ring
lemma ty(y:cs aL)(x:∀a∈y,dL a){c b1:R}(a3:1≤c)(ar:∀a∈y,∀u∈a4 a,U (C R (ee a) u)≤c){adj:aL->aL->Prop}(c1:∀a b,adj a b->a∈y/\b∈y)(bf:∀a b,adj a b->0<wd (M {u:E|u∈cA a/\bp a u∈cm b})/\aM {u:E|u∈cA a/\bp a u∈cm b}/\{u:E|u∈cA a/\bp a u∈cm b}⊆a4 a)(e2:∀a b,adj a b->(2+2*c^3)/wd (M {u:E|u∈cA a/\bp a u∈cm b})≤b1)(k:N)[K k](j:A k)(i:∀a b,adj a b->∀u∈{u:E|u∈cA a/\bp a u∈cm b},cl b (bp a u)∈cA b/\am a j u=am b j (cl b (bp a u)))(f:ad k->R)(hf:bR (M3) M1 1 f)(a b:aL)(m:adj a b): let n:aL->E->R:=fun a u=>f (am a j u);let avgP:aL->R:=fun a=>(wd (M (a4 a)))⁻¹*∫u in a4 a,n a u;let e:aL->R:=fun a=>∫u in a4 a,(n a u-avgP a)^2;(avgP a-avgP b)^2≤b1*(e a+e b):=by
 have h6:=eP k;let d:aL->aL->a9 E:=fun a b=>{u:E|u∈cA a/\bp a u∈cm b};let n:aL->E->R:=fun a u=>f (am a j u);let avgP:aL->R:=fun a=>(wd (M (a4 a)))⁻¹*∫u in a4 a,n a u;let e:aL->R:=fun a=>∫u in a4 a,(n a u-avgP a)^2;have q:=(c1 a b m).1;have c3:=(c1 a b m).2;have h:∀df,0≤e df:=fun _=>iY;obtain⟨d2,s,g⟩:=bf a b m;let t:E->E:=fun u=>cl b (bp a u);let Φ:E->E:=fun v=>cl a (bp b v);have a1:hH t (d a b) (a4 b):=fun u hu=>dS (x b c3).1 (i a b m u hu).1;have a2:∀u∈d a b,Φ (t u)=u:=fun u hu=>by
  have hm:=pY (x a q) hu.1;obtain⟨_,gf⟩:=jM hm.2.2.1 hu.2;dsimp only[Φ,t];rw[gf];exact hm.2.1
 have dp:aA t (d a b):=by
  have cV:aE (cl b):=by
   cases hkQ:b.k with
   | inl is =>
    have:cl b=fun p:E × R=>tL fun l=>if l=is.1 then p.2 else p.1 l:=by
     ext p l;simp[cl,hkQ]
    rw[this]
    exact (g' 2 (fun _:S=>R)).comp (i4 fun l=>by
     by_cases hl:l=is.1
     . subst hl;simpa using d6
     . simp only[e0 hl];exact (pA l).comp cj)
   | inr _ =>
    have:cl b=ea:=by ext p l;simp[cl,hkQ]
    rw[this];exact cj
  exact cV.comp_continuousOn ((pX a).mono (g.trans (x a q).2))
 let d0:a9 E:=t '' d a b;have bi:gv c.toNNReal Φ d0:=by
  rintro _ ⟨o,h1,rfl⟩ _ ⟨r,h2,rfl⟩;rw[a2 o h1,a2 r h2,g7,g7,<-ml,rb c (by linarith:0≤c),<-aQ (by linarith:0≤c)];refine bB ?_;have b0:=et (x a q) a3 (ar a q) k j;have b2:=et (x b c3) a3 (ar b c3) k j;have h0:=(i a b m o h1).2;have g0:=(i a b m r h2).2;have h3:L (O k*af o r) ≤L (c*O k*af (t o) (t r)):=(b0.2.2.1 o (g h1) r (g h2)).trans (by rw[h0,g0];exact b2.2.2.2.1 _ (a1 h1) _ (a1 h2));have hr:=(gj (by positivity)).mp h3;rw[show c*O k*af (t o) (t r)=O k*(c*af (t o) (t r)) by ring] at hr;exact le_of_mul_le_mul_left hr h6
 have f':∫u in d a b,(n b (t u)-avgP b)^2≤c^3*e b:=by
  have b2:=et (x b c3) a3 (ar b c3) k j;have e1:aA (fun v=>(n b v-avgP b)^2) (a4 b):=(((hf.continuous.comp_continuousOn b2.1).sub cD).pow 2);let hQ:E->R:=(a4 b).indicator fun v=>(n b v-avgP b)^2;have f1:aj hQ:=eN (bK _ _) e1;have h1:=nG 3 s dp (mI t _) a2 bi (wb f1)
  have h2:∫⁻v in d0,L (hQ v)≤L (e b):=(jl (image_subset_iff.mpr a1)).trans_eq (by
   rw[dc (ik _) fun v hv=>by
    change L ((a4 b).indicator (fun w=>(n b w-avgP b)^2) v) =L ((n b v-avgP b)^2)
    rw[aG hv]]
   exact (cP (ec e1) (aY)).symm)
  have d3:ah (fun u=>(n b (t u)-avgP b)^2) (d a b):=by
   have b0:=et (x a q) a3 (ar a q) k j;exact (ec (((hf.continuous.comp_continuousOn b0.1).sub cD).pow 2)).mono_set g |>.congr_fun (fun u hu=>ao (fun z=>(z-avgP b)^2) (ao f (i a b m u hu).2)) s
  have dm:((c.toNNReal:V)^3)=L (c^3):=by
   have:(c.toNNReal:V)=L c:=rfl;rw[this,iu (by linarith)]
  have h4:L (∫u in d a b,(n b (t u)-avgP b)^2) ≤L (c^3*e b):=by
   rw[cP d3 (aY),dc s fun u hu=>show L ((n b (t u)-avgP b)^2)=L (hQ (t u)) by
    simp[hQ,aG (a1 hu)],
    aQ (by positivity),<-dm]
   exact h1.trans (dh h2 _)
  exact (gj (aI (by positivity) (h b))).mp h4
 have d1:ah (fun u=>(n a u-avgP a)^2) (a4 a):=((((hf.continuous.comp_continuousOn (et (x a q) a3 (ar a q) k j).1).sub cD).pow 2)|>ec)
 have ab:ah (fun u=>(n b (t u)-avgP b)^2) (d a b):=((((hf.continuous.comp_continuousOn (et (x a q) a3 (ar a q) k j).1).sub cD).pow 2)|>ec).mono_set g
  |>.congr_fun (fun u hu=>ao (fun z=>(z-avgP b)^2) (ao f (i a b m u hu).2)) s
 have f2:wd (M (d a b))*(avgP a-avgP b)^2 ≤2*e a+2*(c^3*e b):=by
  have h1:∫_u in d a b,(avgP a-avgP b)^2 ≤∫u in d a b,(2*(n a u-avgP a)^2+2*(n b (t u)-avgP b)^2):=gY (gT (by
   exact lH (by
    unfold a4;rw[cf (fun _=>by linarith[(x a q).1])];exact fk)
    (bH g)))
   (((d1.mono_set g).const_mul 2).add (ab.const_mul 2)) s fun u hu=>by
    have gw:n a u=n b (t u):=ao f (i a b m u hu).2;have f3:(avgP a-avgP b)^2=((n a u-avgP a)-(n b (t u)-avgP b))^2:=by rw[gw];ring
    rw[f3];nlinarith[aa ((n a u-avgP a)+(n b (t u)-avgP b))]
  simp only[gV,e8,co,bo] at h1;rw[eD ((d1.mono_set g).const_mul 2) (ab.const_mul 2),db,db] at h1;have gK:∫u in d a b,(n a u-avgP a)^2≤e a:=dM d1 (aY) g.eventuallyLE;linarith
 have c0:0≤e a+e b:=fb (h a) (h b);have dn:(avgP a-avgP b)^2 ≤((2+2*c^3)/wd (M (d a b)))*(e a+e b):=by
  rw[rG,ce d2];have:=(h a);have:=(h b);have:1≤c^3:=one_le_pow₀ a3;nlinarith
 have cn:(2+2*c^3)/wd (M (d a b))≤b1:=by
  exact e2 a b m
 exact dn.trans (c8 cn c0)
lemma tw(e:cs aL)(_:∀c∈e,dL c){d g l m i:R}(w:1≤d)(_:0 < m)(a1:(∑c∈e,d^3*(32*g^3*d^6+32*(2*c.h)^3*(5*l^3))) ≤ i)(z:(∑c∈e,d^3*(1024*(2*c.h)^3*m⁻¹)) ≤ i)(k:N)[K k](j:A k)(f:ad k->R){r p:R}(n:0 ≤ r)(v:0≤p)(o:∫q in bG j,|f q| ^ 6∂rM ≤(d*O k)^3*∑c∈e,∫u in a4 c,|f (am c j u)| ^ 6)(x:∀c∈e,∫u in a4 c,|f (am c j u)| ^ 6 ≤(32*g^3*d^6+32*(2*c.h)^3*(5*l^3))*(O k^3)⁻¹*r^3 +(1024*(2*c.h)^3*m⁻¹)*(O k^3)⁻¹*p): ∫q in bG j,|f q| ^ 6∂rM ≤ i*(r^3+p):=by
 have t:=eP k
 calc
  ∫q in bG j,|f q| ^ 6∂rM ≤ (d*O k)^3*∑c∈e,((32*g^3*d^6+32*(2*c.h)^3*(5*l^3))*(O k^3)⁻¹*r^3 +(1024*(2*c.h)^3*m⁻¹)*(O k^3)⁻¹*p):=o.trans (au (d4 x)
   (gG (aI (bN.trans w) t.le) 3))
  _=(∑c∈e,d^3*(32*g^3*d^6+32*(2*c.h)^3*(5*l^3)))*r^3 +(∑c∈e,d^3*(1024*(2*c.h)^3*m⁻¹))*p:=by
   have s:O k^3*(O k^3)⁻¹=1:=kn (fu t 3).ne';have y:∀a b:R,(d*O k)^3*(a*(O k^3)⁻¹*b)=d^3*a*b:=fun a b=>by
    calc
     (d*O k)^3*(a*(O k^3)⁻¹*b) = d^3*a*b*(O k^3*(O k^3)⁻¹):=by ring
     _=d^3*a*b:=by rw[s,cz]
   rw[gO,jx,eg,eg];simp only[y,<-mo]
  _ ≤ i*(r^3+p):=by nlinarith[gG n 3]
lemma tv(b:cs aL)(c0:∀a∈b,dL a){c d e g l:R}(b0:1≤c)(_:0<g)(_:0≤e)(bf:∀a∈b,∀u∈a4 a,U (C R (ee a) u)≤c)(n:∀a∈b,wd (M (a4 a))=(2*a.h)^3)(cn:(∑a∈b,c^3*(2*d+2*(2*a.h)^3*e)) ≤ l)(c3:(∑a∈b,c^3*(4*(2*a.h)^3*g⁻¹)) ≤ l)(k:N)[K k](j:A k)(f:ad k->R)(hf:bR (M3) M1 1 f){m o:R}(s:0 ≤ m)(_:0 ≤ o)(x:∫q in bG j,|f q| ^ 2∂rM ≤(c*O k)^3*∑a∈b,∫u in a4 a,|f (am a j u)| ^ 2)(y:∀a∈b,∫u in a4 a,(f (am a j u)-(wd (M (a4 a)))⁻¹*∫v in a4 a,f (am a j v))^2 ≤d*(O k)⁻¹*m)(r:∀a∈b,((wd (M (a4 a)))⁻¹*∫u in a4 a,f (am a j u))^2 ≤2*((wd (M (a4 ag)))⁻¹*∫u in a4 ag,f (am ag j u))^2 +e*(O k)⁻¹*m)(c1:((wd (M (a4 ag)))⁻¹*∫u in a4 ag,f (am ag j u))^2 ≤g⁻¹*(O k^3)⁻¹*o): ∫q in bG j,|f q| ^ 2∂rM ≤ l*(O k^2*m+o):=by
 have bi:=eP k;let t:aL->E->R:=fun a u=>f (am a j u);let i:aL->R:=fun a=>(wd (M (a4 a)))⁻¹*∫u in a4 a,t a u;have b2:∀a∈b,∫u in a4 a,|t a u| ^ 2 ≤(2*d+2*(2*a.h)^3*e)*(O k)⁻¹*m +(4*(2*a.h)^3*g⁻¹)*(O k^3)⁻¹*o:=fun a p=>by
  have hv:=c0 a p;have hc:=hf.continuous.comp_continuousOn (et hv b0 (bf a p) k j).1;have z:M (a4 a)<⊤:=by
   unfold a4;rw[cf (fun _=>by linarith[hv.1])];exact dY
  have:da (vR (a4 a)):=⟨by rwa[co]⟩;have a2:c7 (fun u=>(t a u-i a)^2) (vR (a4 a)):=ec ((hc.sub cD).pow 2);have ar:c7 (fun _:E=>2*i a^2) (vR (a4 a)):=gT z.ne;have ab:=gY (ec (hc.abs.pow 2)) ((a2.const_mul 2).add ar) (bK _ _) fun u _=>by
   change |t a u| ^ 2≤2*(t a u-i a)^2+2*i a^2;rw[ak];nlinarith[aa ((t a u-i a)-i a)]
  change ∫u in a4 a,|t a u| ^ 2≤∫u in a4 a,(2*(t a u-i a)^2+2*i a^2) at ab;rw[eD (a2.const_mul 2) ar,db,gV,e8,co,n a p,bo] at ab;have b1:0≤(2*a.h)^3:=gG (by linarith[hv.1]) 3;have h1:=y a p;have h2:i a^2≤2*(g⁻¹*(O k^3)⁻¹*o)+e*(O k)⁻¹*m:=(r a p).trans (by linarith)
  calc
   ∫u in a4 a,|t a u| ^ 2 ≤ 2*(d*(O k)⁻¹*m) +2*(2*a.h)^3*(2*(g⁻¹*(O k^3)⁻¹*o)+e*(O k)⁻¹*m):=by
    nlinarith[au h2 b1]
   _=_:=by ring
 have w:O k≠0:=bi.ne';have a3:O k^3*(O k)⁻¹=O k^2:=by
  rw[show O k^3=O k^2*O k by ring,e3,kn w,cz]
 have a1:O k^3*(O k^3)⁻¹=1:=kn (sm 3 w)
 calc
  ∫q in bG j,|f q| ^ 2∂rM ≤ (c*O k)^3*∑a∈b,((2*d+2*(2*a.h)^3*e)*(O k)⁻¹*m +(4*(2*a.h)^3*g⁻¹)*(O k^3)⁻¹*o):=x.trans (au (d4 b2) (by positivity))
  _=(∑a∈b,c^3*(2*d+2*(2*a.h)^3*e))*(O k^2*m) +(∑a∈b,c^3*(4*(2*a.h)^3*g⁻¹))*o:=by
   rw[gO,jx,eg,eg,mo,mo];congr 1<;>refine cC rfl fun a _=>?_
   ·calc
     (c*O k)^3*((2*d+2*(2*a.h)^3*e)*(O k)⁻¹*m) = c^3*(2*d+2*(2*a.h)^3*e)*((O k^3*(O k)⁻¹)*m):=by ring
     _=_:=by rw[a3]
   ·calc
     (c*O k)^3*((4*(2*a.h)^3*g⁻¹)*(O k^3)⁻¹*o) = c^3*(4*(2*a.h)^3*g⁻¹)*(O k^3*(O k^3)⁻¹)*o:=by ring
     _=_:=by rw[a1,cz]
  _ ≤ l*(O k^2*m+o):=by
   nlinarith[aI (aa (O k)) s]
lemma lT: ∃(ab e1 f1 b2 f2 i2:R),1≤ab/\1≤e1/\1 ≤ f1/\1≤b2/\0 < f2/\1 ≤ i2/\ ∀(k:N) [K k](j:A k),rM (bG j)≤L (ab*O k^3)/\(∀q∈bG j,br q (D k T (J j+O k•B 2 0 0)) ≤L (b2*O k))/\(∀q∈bG j,∀ ρ:R,0<ρ->ρ ≤ f2 → L ((O k*ρ)^3) ≤ rM (dN q (L (2*i2*O k*ρ)))/\rM (dN q (L (O k*ρ))) ≤L ((2*i2*O k*ρ)^3))/\(∀f:ad k->R,bR (M3) M1 1 f → (∫q in bG j,|f q| ^ 6∂rM ≤e1*((∫q in bc j,a8 f q^2∂rM)^3 +∫x in {x:E|2*O k^2<(U (x-J j))^2/\(U (x-J j))^2<9*O k^2},|f (D k T x)| ^ 6))/\(∫q in bG j,|f q| ^ 2∂rM ≤ f1*(O k^2*(∫q in bc j,a8 f q^2∂rM) +∫x in {x:E|2*O k^2<(U (x-J j))^2/\(U (x-J j))^2<9*O k^2},|f (D k T x)| ^ 2))):=by
 classical
 choose Pf hPfv hPfu using sO
 obtain⟨F₀,n2⟩:=td.elim_finite_subcover (fun x=>cm (Pf x)) (fun x=>nD (Pf x)) (fun p hp=>c2.mpr ⟨⟨p,hp⟩,hPfu ⟨p,hp⟩⟩);let e:cs aL:=insert ag ((F₀.image Pf).filter fun d=>(di∩cm d).Nonempty);have r:ag∈e:=mn _ _;have w:∀d∈e,dL d:=fun d hP=>by
  rcases kV.mp hP with rfl|p3
  . exact fJ.1
  . obtain⟨x,_,rfl⟩:=v7.mp (kU.mp p3).1;exact hPfv x
 have mt:∀d∈e,(di∩cm d).Nonempty:=fun d hP=>by
  rcases kV.mp hP with rfl|p3
  . exact⟨_,fJ.2.2⟩
  . exact (kU.mp p3).2
 have ha:di⊆⋃ d∈e,cm d:=fun p hp=>by
  obtain⟨x,hx,rf⟩:=by simpa only[c2] using n2 hp
  exact gs.mpr ⟨Pf x,jS (kU.mpr ⟨v8 Pf hx,⟨p,hp,rf⟩⟩),rf⟩
 have n:e.Nonempty:=⟨ag,r⟩;have p2:∀d:aL,∃i:R,1 ≤ i/\(dL d->∀u∈a4 d,U (C R (ee d) u) ≤ i):=fun d=>by
  by_cases hv:dL d
  ·have hc:aA (fun u=>U (C R (ee d) u)) (a4 d):=fun u hu=>by
    have hd:=hv.2 hu
    cases hkP:d.k with
    | inl is =>
     simp only[ee,bO,hkP] at hd ⊢;exact ((((lS is.1 is.2).contDiffAt (wc (gH is.1) hd.1)).of_le (k6.mpr fD)).continuousAt_fderiv cG).norm.continuousWithinAt
    | inr s =>
     simp only[ee,bO,hkP] at hd ⊢;exact ((((lR s).contDiffAt (wc jI hd.1)).of_le (k6.mpr fD)).continuousAt_fderiv cG).norm.continuousWithinAt
   obtain⟨nu,hM⟩:=wa (dK _ _) hc;exact⟨max 1 nu,cJ _ _,fun _ u hu=>(jv (hM u hu)).trans (cE _ _)⟩
  . exact⟨1,bz,fun h=>gz h hv⟩
 choose LP hLP1 hLP using p2
 let i:R:=e.sup' n LP;have bf:1 ≤ i:=(hLP1 ag).trans (gk LP r);have d0:∀d∈e,∀u∈a4 d,U (C R (ee d) u) ≤ i:=fun d hP u hu=>(hLP d (w d hP) u hu).trans (gk LP hP);let hA:R:=(e.inf' n fun d=>d.h)/2;have h':0<hA:=i6 ((ol n).mpr fun d hP=>(w d hP).1);let v:R:=e.sup' n fun d=>d.h;have l0:0<v:=bF (w ag r).1 (gk (fun d:aL=>d.h) r);have b1:∀d∈e,wd (M (a4 d))=(2*d.h)^3:=fun d hP=>by
  have hh:=(w d hP).1;unfold a4;rw[cf (fun _=>by linarith),d9];simp only[lv];rw[f7 (by positivity)];ring
 let adj:aL->aL->Prop:=fun d g=>d∈e/\g∈e/\(di∩(cm d∩cm g)).Nonempty;let a3:aL->aL->a9 E:=fun d g=>{u∈cA d|bp d u∈cm g};have h7:∀d g,adj d g->0<wd (M (a3 d g))/\aM (a3 d g)/\a3 d g⊆a4 d:=fun d g ⟨o,hQF,⟨p,he,hpP,hpQ⟩⟩=>by
  have j3:=w d o;have hQ:a3 d g⊆a4 d:=fun u hu=>dS j3.1 hu.1;have tr:bW (a3 d g):=by
   have hc:aA (bp d) (cA d):=(pX d).mono ((dS j3.1).trans j3.2);exact hc.isOpen_inter_preimage (pP d) (nD g)
  obtain⟨cn,f'⟩:=jM he.2 hpP;have p0:cl d p∈a3 d g:=⟨cn,f'.symm▸hpQ⟩;have r2:0<M (a3 d g):=tr.measure_pos M ⟨_,p0⟩
  have hS:M (a3 d g)<⊤:=aW (bH hQ) (by
   unfold a4;rw[cf (fun _=>by linarith[j3.1])];exact dY)
  exact⟨uZ r2.ne' hS.ne,tr.measurableSet,hQ⟩
 let f3:aL × aL->R:=fun pq=>if h:adj pq.1 pq.2 then (2+2*i^3)/wd (M (a3 pq.1 pq.2)) else 1;let hC:R:=(e.product e).sup' (n.product n) f3;let hB:R:=max 1 hC;have t3:∀d:aL,∃z0:R,0<z0/\(dL d->∀s:aq,d.k=fp s → ∀y∈a4 d,z0≤√(1-2*aP ((U y)^2))):=fun d=>by
  by_cases hv:dL d
  ·cases hkP:d.k with
   | inl _ => exact⟨1,ie,fun _ _ h=>by simp at h⟩
   | inr s =>
    let zf:E->R:=fun y=>√(1-2*aP ((U y)^2));have s4:aA zf (a4 d):=(mD.comp (P.sub (P.mul (fj.continuous.comp (bs.pow 2))))).continuousOn;have p0:(a4 d).Nonempty:=⟨d.a,fun l=>by simp[hv.1.le]⟩;obtain⟨mf,nv,sq⟩:=(dK _ _).exists_isMinOn p0 s4;have u3:mf∈du:=by have:=hv.2 nv;simp only[bO,hkP] at this;exact this.1
    exact⟨zf mf,fU.mpr (io.mpr u3.1),fun _ _ _ y hy=>sq hy⟩
  . exact⟨1,ie,fun h=>gz h hv⟩
 choose zP hzP0 hzP using t3
 let z_min:R:=e.inf' n zP;have uB:0<z_min:=(ol n).mpr fun d _=>hzP0 d;have kd:∀d∈e,∃l:List aL,l.IsChain adj/\l.head?=ks ag/\l.getLast?=ks d:=fun d hP=>by
  have hr:=tT ti (fun g _=>nD g) ha r (mt ag r) hP (mt d hP);clear hP
  induction hr with
  | refl => exact⟨[ag],qK _,rfl,rfl⟩
  | @tail a b _ hU ih =>
   obtain⟨l,wj,w0,wg⟩:=ih;have us:l≠[]:=fun h0=>by simp[h0] at w0
   refine⟨l ++ [b],vB wj (qK b) fun x hx y hy=>?_,by rwa[List.head?_append_of_ne_nil _ us],List.getLast?_concat⟩;rw[wg] at hx;simp only[r6,Option.some.injEq] at hx;simp only[List.head?_cons,r6,Option.some.injEq] at hy;subst hx;subst hy;exact hU
 choose chList hchC hchH hchL using fun d:e=>kd d.1 d.2
 let bi:N:=e.attach.sup' n.attach fun d=>(chList d).length;obtain⟨hE,hF,ho⟩:=sQ;let ab:R:=max 1 (∑d∈e,i^3*(2*d.h)^3);let a2:R:=36*v^2*i^2;let b0:R:=4*((bi:R)+1)^2*hB*a2*(e.card:R);let f1:R:=max 1 ((∑d∈e,i^3*(2*a2+2*(2*d.h)^3*b0)) +(∑d∈e,i^3*(5*(2*d.h)^3*((2*ag.h)^3)⁻¹)));let e1:R:=max 1 ((∑d∈e,i^3*(32*hE^3*i^6 +32*(2*d.h)^3*(5*b0^3))) +(∑d∈e,i^3*(1024*(2*d.h)^3*((2*ag.h)^3)⁻¹)));let b2:R:=max 1 (((bi:R)+1)*(4*i*v));let f2:R:=min (min (hA/(2*i)) (1/4)) z_min
 refine⟨ab,e1,f1,b2,f2,i,cJ _ _,cJ _ _,cJ _ _,cJ _ _,by positivity,bf,fun k hk j=>?_⟩;have uP:=eP k;have c3:∀q∈bG j,∃d∈e,∃u∈cA d,am d j u=q:=fun q hq=>by
  obtain⟨p,he,n1,_⟩:=kG j hq;obtain⟨d,o,n3⟩:=by simpa only[c2] using ha he
  obtain⟨cn,f'⟩:=jM he.2 n3;refine⟨d,o,cl d p,cn,?_⟩;apply Subtype.ext;rw[(j4 (w d o) k j (dS (w d o).1 cn)).1,f',n1]
 have hL:∀d g,adj d g->∀u∈a3 d g,cl g (bp d u)∈cA g/\am d j u=am g j (cl g (bp d u)):=fun d g ⟨o,hQF,_⟩ u ⟨cn,huQ⟩=>by
  have hm:=pY (w d o) cn;obtain⟨s2,vf⟩:=jM hm.2.2.1 huQ;refine⟨s2,Subtype.ext ?_⟩;rw[(j4 (w d o) k j (dS (w d o).1 cn)).1,(j4 (w g hQF) k j (dS (w g hQF).1 s2)).1,vf]
 have dn:∀j':A k,rM (bG j')≤L (ab*O k^3):=fun j'=>by
  have hQ:bG j'⊆⋃ d∈e,am d j' '' a4 d:=fun q hq=>by
   obtain⟨p,he,n1,_⟩:=kG j' hq;obtain⟨d,o,n3⟩:=by simpa only[c2] using ha he
   obtain⟨cn,f'⟩:=jM he.2 n3;exact gs.mpr ⟨d,o,cl d p,dS (w d o).1 cn,Subtype.ext (by rw[(j4 (w d o) k j' (dS (w d o).1 cn)).1,f',n1])⟩
  calc
   rM (bG j') ≤ ∑d∈e,rM (am d j' '' a4 d):=(bH hQ).trans (ox e _)
   _≤∑d∈e,L ((i*O k)^3*(2*d.h)^3):=d4 fun d o=>by
    have dm:=et (w d o) bf (d0 d o) k j';have h1:=kI 3 (by positivity) dm.2.2.2.1;have hv:M (a4 d)=L ((2*d.h)^3):=by
     rw[<-b1 d o,od];unfold a4;rw[cf (fun _=>by linarith[(w d o).1])];exact fk
    rw[hv,<-aQ (by positivity)] at h1;exact h1
   _=L ((∑d∈e,i^3*(2*d.h)^3)*O k^3):=by
    rw[<-qo fun d o=>by
     have:=(w d o).1;positivity]
    congr 1;rw[mo];exact cC rfl fun d _=>by ring
   _≤L (ab*O k^3):=bB (c8 (cE _ _) (by positivity))
 have c0:=dn j;have hw:∀d∈e,∀d3∈a4 d,∀cV∈a4 d,br (am d j d3) (am d j cV)≤L (4*i*v*O k):=fun d o d3 h1 cV h2=>by
  have dm:=et (w d o) bf (d0 d o) k j;have s':d.h≤v:=gk (fun g:aL=>g.h) o;have hd:af d3 cV≤4*v:=by
   rw[bJ];refine cq ?_ (by positivity);rw[bA];have b:∀l:S,(d3 l-cV l)^2≤(2*d.h)^2:=fun l=>by
    have : |d3 l-cV l|≤2*d.h:=bS.mpr ⟨by linarith[(h1 l).1,(h2 l).2],by linarith[(h1 l).2,(h2 l).1]⟩;rw[<-ak];exact aK (bX _) this 2
   have wo:(2*d.h)^2≤(2*v)^2:=aK (by linarith[(w d o).1]) (by linarith) 2;simp only[dZ];linarith[b 0,b 1,b 2,aa v]
  exact (dm.2.2.2.1 d3 h1 cV h2).trans (bB (by
   calc
    i*O k*af d3 cV ≤ i*O k*(4*v):=au hd (by positivity)
    _=4*i*v*O k:=by ring))
 have gf:=tz e adj i v bf l0 k j h7 hL w (fun _ _ h=>h) hw;have hz:∀q∈bG j,br q (D k T (J j+O k•B 2 0 0)) ≤L (b2*O k):=fun q hq=>by
  obtain⟨d,o,u,cn,rfl⟩:=c3 q hq;have hZ:am ag j (B 2 0 0) =D k T (J j+O k•B 2 0 0):=by
   have hn:(U (B 2 0 0))^2=4:=by rw[bA];simp[B];norm_num
   exact jF j T (by linarith) (bu (by linarith) (by norm_num))
  rw[<-hZ,oY];have m2:B 2 0 0∈a4 ag:=dS fJ.1.1 (fun l=>by simp[ag]);have hd:=gf (chList ⟨d,o⟩) (hchC ⟨d,o⟩) ag d r (hchH ⟨d,o⟩) (hchL ⟨d,o⟩) (B 2 0 0) m2 u (dS (w d o).1 cn);have hT:((chList ⟨d,o⟩).length:R)≤(bi:R)+1:=by
   have:(chList ⟨d,o⟩).length≤bi:=gk (fun g:e=>(chList g).length) (qu e ⟨d,o⟩);exact_mod_cast this.trans (r5 _)
  refine hd.trans (bB ?_)
  calc
   ((chList ⟨d,o⟩).length:R)*(4*i*v*O k) ≤ ((bi:R)+1)*(4*i*v)*O k:=by
    have:=c8 hT (show 0≤4*i*v*O k by positivity);linarith
   _≤b2*O k:=c8 (cE _ _) uP.le
 have gw:=tF (z_min:=z_min) e w bf h' d0 (fun d hP=>g5 (ok (fun g:aL=>g.h) hP) (by norm_num)) (fun d hP s hs y hy=>(ok zP hP).trans (hzP d (w d hP) s hs y hy)) k j c3;refine⟨c0,hz,gw,fun f hf=>?_⟩;let gP:aL->E->R:=fun d u=>f (am d j u);let avgP:aL->R:=fun d=>(wd (M (a4 d)))⁻¹*∫u in a4 d,gP d u;let h6:aL->R:=fun d=>∫u in a4 d,(gP d u-avgP d)^2;set gK:a9 E:={x:E|2*O k^2<(U (x-J j))^2/\(U (x-J j))^2<9*O k^2};have hg:rM (bc j)<⊤:=aW (bH (jp _)) (q2 k dn);have:da ((rM).restrict (bc j)):=⟨by rwa[co]⟩;have:da ((rM).restrict (bG j)):=⟨by rw[co];exact aW c0 dY⟩;set GW:R:=∫q in bc j,a8 f q^2∂rM;have e2:0≤GW:=iY;have hV:ah (fun q=>a8 f q^2) (bc j) (rM):=pJ (m5 j).measurableSet hg ((d7 hf).pow 2);have d1:∀d∈e,∫u in a4 d,(U (C R (gP d) u))^2 ≤ i^2*(O k)⁻¹*GW:=tu e w bf d0 k j f hf hV;have c1:∀d∈e,0≤h6 d/\h6 d≤a2*(O k)⁻¹*GW:=fun d o=>by
  refine⟨iY,?_⟩;have hv:=w d o;have dm:=(et hv bf (d0 d o) k j).2.2.2.2 f hf;let G0:E->R:=(a4 d).indicator fun u=>U (C R (gP d) u);have s3:aj G0:=eN (bK _ _) dm.2.1;have uj:ah (fun u=>G0 u^2) (a4 d):=(ec (show aA (fun u=>(U (C R (gP d) u))^2) (a4 d) from dm.2.1.pow 2)).congr_fun (fun u hu=>by dsimp only[G0];rw[aG hu]) (ik _);have u2:eo (gP d) G0 (a4 d):=by
   refine⟨fun u hu=>(dm.1 u hu).continuousAt.continuousWithinAt,s3,fun u=>by dsimp only[G0,Set.indicator];split_ifs;exact bn _;exact bz,fun b c=>⟨∅,fA,fun t _ ht=>?_⟩,fun a c=>⟨∅,fA,fun t _ ht=>?_⟩,fun a b=>⟨∅,fA,fun t _ ht=>?_⟩⟩
   ·have hm:=i7 ht
    have hl:bg (fun s=>B s b c) (B 1 0 0) t:=by
     exact pH b c t
    have hd:=(dm.1 _ hm).hasFDerivAt.comp_hasDerivAt t hl;refine⟨hd.differentiableAt,?_⟩;have j0:U (B 1 0 0)=1:=(eZ (bn _) bN).mp (by rw[bA];simp[B]);change |aN (gP d∘_) t|≤_;rw[hd.deriv,<-an];dsimp only[G0];rw[aG hm];simpa[j0] using (C R (gP d) (B t b c)).le_opNorm (B 1 0 0)
   ·have hm:=i7 ht
    have hl:bg (fun s=>B a s c) (B 0 1 0) t:=by
     exact pI a c t
    have hd:=(dm.1 _ hm).hasFDerivAt.comp_hasDerivAt t hl;refine⟨hd.differentiableAt,?_⟩;have j0:U (B 0 1 0)=1:=(eZ (bn _) bN).mp (by rw[bA];simp[B]);change |aN (gP d∘_) t|≤_;rw[hd.deriv,<-an];dsimp only[G0];rw[aG hm];simpa[j0] using (C R (gP d) (B a t c)).le_opNorm (B 0 1 0)
   ·have hm:=i7 ht
    have hl:bg (fun s=>B a b s) (B 0 0 1) t:=by
     exact nz a b t
    have hd:=(dm.1 _ hm).hasFDerivAt.comp_hasDerivAt t hl;refine⟨hd.differentiableAt,?_⟩;have j0:U (B 0 0 1)=1:=(eZ (bn _) bN).mp (by rw[bA];simp[B]);change |aN (gP d∘_) t|≤_;rw[hd.deriv,<-an];dsimp only[G0];rw[aG hm];simpa[j0] using (C R (gP d) (B a b t)).le_opNorm (B 0 0 1)
  have hp:=m8 (lo:=fun l=>d.a l-d.h) (hi:=fun l=>d.a l+d.h) (fun _=>by linarith[hv.1]) uj u2;have t0:∫u in a4 d,G0 u^2=∫u in a4 d,(U (C R (gP d) u))^2:=cZ (ik _) fun u hu=>by dsimp only[G0];rw[aG hu]
  have s':d.h≤v:=gk (fun g:aL=>g.h) o;have p1:3*(((d.a 0+d.h)-(d.a 0-d.h))^2 +((d.a 1+d.h)-(d.a 1-d.h))^2 +((d.a 2+d.h)-(d.a 2-d.h))^2)≤36*v^2:=by
   have:d.h^2≤v^2:=aK hv.1.le s' 2;linarith
  change ∫x in aB (fun l=>d.a l-d.h) (fun l=>d.a l+d.h),G0 x^2=_ at t0;rw[t0] at hp
  calc
   h6 d≤(36*v^2)*∫u in a4 d,(U (C R (gP d) u))^2:=hp.trans (c8 p1 iY)
   _≤(36*v^2)*(i^2*(O k)⁻¹*GW):=au (d1 d o) (by positivity)
   _=a2*(O k)⁻¹*GW:=by dsimp[a2];ring
 have h3:∀d g,adj d g->(avgP d-avgP g)^2≤hB*(h6 d+h6 g):=ty e w bf d0 (fun _ _ h=>⟨h.1,h.2.1⟩) h7 (fun d g hR=>by
  have h1:f3 (d,g)≤hC:=gk f3 (va hR.1 hR.2.1)
  simpa only[f3,bh hR] using h1.trans (cE _ _))
  k j hL f hf
 set hb:R:=2*(hB*((e.card:R)*(a2*(O k)⁻¹*GW)));have i1:0≤hb:=by positivity
 have hj:=tn (adj:=adj) (avgP:=avgP) i1 fun d b hU=>by
  rw[<-hG];refine lj ?_;have m1:(1:R)≤e.card:=by exact_mod_cast vd.mpr n
  have wn:=(c1 d hU.1).2;have wp:=(c1 b hU.2.1).2;have hs:=h3 d b hU;have wl:a2*(O k)⁻¹*GW≤(e.card:R)*(a2*(O k)⁻¹*GW):=kj (by positivity) m1;have wi:0≤hB:=b3 bN (cJ _ _);dsimp only[hb];nlinarith
 have g0:∀d∈e,avgP d^2≤2*avgP ag^2+b0*(O k)⁻¹*GW:=fun d o=>by
  have hd:=hj (chList ⟨d,o⟩) (hchC ⟨d,o⟩) ag d (hchH ⟨d,o⟩) (hchL ⟨d,o⟩);have hT:((chList ⟨d,o⟩).length:R)≤(bi:R)+1:=by
   have:(chList ⟨d,o⟩).length≤bi:=gk (fun g:e=>(chList g).length) (qu e ⟨d,o⟩);exact_mod_cast this.trans (r5 _)
  have q':(avgP d-avgP ag)^2≤b0/2*(O k)⁻¹*GW:=by
   rw[<-ak,mP];have h2:=aK (bX _) (hd.trans (c8 hT (lk _))) 2;rw[aV,b5 i1] at h2;refine h2.trans_eq ?_;dsimp only[hb,b0];ring
  nlinarith[aa (avgP ag-(avgP d-avgP ag))]
 have df:=ts k j f hf;set a1:R:=(2*ag.h)^3;have z:0<a1:=by dsimp[a1,ag];norm_num
 have ar:wd (M (a4 ag))=a1:=b1 ag r;have d2:avgP ag^2≤a1⁻¹*∫y in a4 ag,|gP ag y| ^ 2:=by
  have hc:aA (gP ag) (a4 ag):=hf.continuous.comp_continuousOn (et fJ.1 bf (d0 ag r) k j).1;have hS:M (a4 ag)<⊤:=by
   unfold a4;rw[cf (fun _=>by linarith[fJ.1.1])];exact dY
  have:da (vR (a4 ag)):=⟨by rwa[co]⟩;have hi:ah (fun y=>(gP ag y-avgP ag)^2) (a4 ag):=((hc.sub cD).pow 2)|>ec;have h0:0≤∫y in a4 ag,(gP ag y-avgP ag)^2:=iY;have wm:∫y in a4 ag,(gP ag y-avgP ag)^2 =(∫y in a4 ag,|gP ag y| ^ 2)-a1*avgP ag^2:=by
   have vl:∀y,(gP ag y-avgP ag)^2 =(|gP ag y| ^ 2-2*avgP ag*gP ag y)+avgP ag^2:=fun y=>by rw[ak];ring
   have wh:=(hc.abs.pow 2)|>ec;have vE:=hc|>ec;simp_rw[vl];have m3:c7 (fun y=>|gP ag y| ^ 2) (vR (a4 ag)):=wh;have mi:c7 (fun y=>2*avgP ag*gP ag y) (vR (a4 ag)):=vE.const_mul _;have j1:c7 (fun y=>|gP ag y| ^ 2-2*avgP ag*gP ag y) (vR (a4 ag)):=m3.sub mi;have tl:c7 (fun _:E=>avgP ag^2) (vR (a4 ag)):=gT hS.ne;rw[eD j1 tl,l9 m3 mi,db,gV,e8,co,ar,bo];have t1:a1*avgP ag=∫y in a4 ag,gP ag y:=by
    dsimp[avgP];rw[ar,eW z.ne']
   have vb:2*avgP ag*∫y in a4 ag,gP ag y=2*(a1*avgP ag^2):=by rw[<-t1];ring
   linarith
  rw[<-kg (fc.mpr z),lA];linarith
 have h9:avgP ag^6≤a1⁻¹*∫y in a4 ag,|gP ag y| ^ 6:=by
  rw[show avgP ag=a1⁻¹*∫y in a4 ag,gP ag y by simp[avgP,ar]];exact sw (hf.continuous.comp_continuousOn (et (w _ r) bf (d0 _ r) k j).1) z ar (by simpa[avgP,ar] using d2)
 have dp:∀m:N,∫q in bG j,|f q| ^ m∂rM≤(i*O k)^3*∑d∈e,∫u in a4 d,|gP d u| ^ m:=tx e w bf d0 k j c3 c0 f hf;set I6:R:=∫x in gK,|f (D k T x)| ^ 6;set I2:R:=∫x in gK,|f (D k T x)| ^ 2;have hK:0≤I6:=cY fun _=>by positivity
 have j2:0≤I2:=cY fun _=>by positivity
 have i3:0 ≤ i^3:=gG (bN.trans bf) 3;have h8:0≤a1⁻¹:=bY.mpr z.le;have hN:0≤b0:=by positivity
 have h4:∀d∈e,0≤(2*d.h)^3:=fun d hP=>gG (by linarith[(w d hP).1]) 3;have s0:0≤∑d∈e,i^3*(32*hE^3*i^6+32*(2*d.h)^3*(5*b0^3)):=fl fun d hP=>aI i3 (fb (aI (aI (by norm_num) (gG hF.le 3)) (gG (bN.trans bf) 6)) (aI (aI (by norm_num) (h4 d hP)) (aI (by norm_num) (gG hN 3))));have s5:0≤∑d∈e,i^3*(1024*(2*d.h)^3*a1⁻¹):=fl fun d hP=>aI i3 (aI (aI (by norm_num) (h4 d hP)) h8);have u1:0≤∑d∈e,i^3*(2*a2+2*(2*d.h)^3*b0):=fl fun d hP=>aI i3 (fb (aI (by norm_num) (by positivity)) (aI (aI (by norm_num) (h4 d hP)) hN));have p':0≤∑d∈e,i^3*(5*(2*d.h)^3*a1⁻¹):=fl fun d hP=>aI i3 (aI (aI (by norm_num) (h4 d hP)) h8);have s1:(∑d∈e,i^3*(4*(2*d.h)^3*a1⁻¹)) ≤∑d∈e,i^3*(5*(2*d.h)^3*a1⁻¹):=d4 fun d hP=>au (c8 (by linarith[h4 d hP]) h8) i3;have wk:avgP ag^6≤a1⁻¹*(O k^3)⁻¹*I6:=by
  have h1:=au (df 6 (by norm_num)) h8;rw[<-e3] at h1;exact h9.trans h1
 have wf:avgP ag^2≤a1⁻¹*(O k^3)⁻¹*I2:=by
  have h1:=au (df 2 (by norm_num)) h8;rw[<-e3] at h1;exact d2.trans h1
 exact⟨tw e w bf z ((pa s5).trans (cE _ _)) ((rW s0).trans (cE _ _)) k j f e2 hK (dp 6) (tt e w bf hF d0 b1 ho k j f hf e2 hK hN z d1 g0 wk),tv e w bf z hN d0 b1 ((pa p').trans (cE _ _)) (s1.trans ((rW u1).trans (cE _ _))) k j f hf e2 j2 (dp 2) (fun d o=>(c1 d o).2) g0 wf⟩
lemma pw:∃a:R,∀(k:N) [K k](j:A k),rM (bG j)≤L (a*O k^3):=by
 obtain⟨a,_,_,_,_,_,_,_,_,_,_,_,h⟩:=lT;exact⟨a,fun k _ j=>(h k j).1⟩
lemma w6(k:N)[K k]: rM (⋃ j:A k,c6 k j)<⊤:=by
 obtain⟨a,b⟩:=pw;exact pT (rM) (c6 k) (a*O k^3) fun j=>by
  have c:c6 k j⊆bG j:=fun _ (h:_≤2*_)=>b3 h (c8 (by norm_num:(2:R)≤9) (aa _));exact (bH (μ:=rM) c).trans (b k j)
lemma e6(k:N)[K k]:da (rM:bD (ad k)):=let ⟨_,hnk⟩:=pw;⟨q2 k (hnk k)⟩
lemma fg{k:N}[K k]{g:ad k->R}(b:aE g): c7 g (rM):=by
 have:da (rM:bD (ad k)):=e6 k;obtain⟨a,c⟩:=wa iL b.continuousOn;exact l3 b.aestronglyMeasurable a (be _ fun q=>c q (eE q))
lemma gh(k:N)[K k]{a:ad k->R}(p:aE a): ∫q,a q∂rM =(∫x in ai k,a (D k T x)) +(∫x in ai k,a (D k F x)) +∑j:A k,∫q in c6 k j,a q∂rM:=by
 have:=e6 k;have t:=eP k;have l:c7 a (rM):=fg p;set c:=D k T '' ai k;set d:=D k F '' ai k;set e:=⋃ j:A k,c6 k j;have a1:aM c:=i' k T (dv k).measurableSet Subset.rfl;have u:aM d:=i' k F (dv k).measurableSet Subset.rfl;have v:aM e:=mu fun j=>(m4 j).measurableSet;have r:dO c d:=ej.mpr fun _ ⟨x,hx,h1⟩ ⟨y,hy,h2⟩=>by
  have hz:=ao (fun q:ad k=>q.1.2) (h1.trans h2.symm);simp only[D,bh (fun j=>(hx.2 j).le),bh (fun j=>(hy.2 j).le),a7] at hz;change (1:R)*O k=(-1:R)*O k at hz;linarith
 have i:∀s:aq,dO (D k s '' ai k) e:=fun s=>ej.mpr fun q ⟨x,hx,hqx⟩ hq3=>by
  obtain⟨j,z⟩:=c2.mp hq3;have w:q.1.1=X x:=by
   rw[<-hqx];simp only[D,bh (fun j'=>(hx.2 j').le)];rfl
  change G j q.1.1≤2*O k^2 at z;rw[w] at z;linarith[hx.2 j]
 have m:dO (c∪d) e:=(i T).union_left (i F);have n:∫q,a q∂rM=∫q in (c∪d)∪e,a q∂rM:=by
  rw[<-setIntegral_univ];exact (mA (l6.mpr ⟨by simpa only[union_assoc] using nM k,by rw[lm.mpr (jp _),lb]⟩))
 have b:∀s:aq,∫q in D k s '' ai k,a q∂rM =∫x in ai k,a (D k s x):=fun s=>by
  rw[<-iZ k s,integral_map ((eL k s).aemeasurable (dv k).measurableSet) p.aestronglyMeasurable]
 have f:eH (Function.onFun dO (c6 k)):=fun h g o=>(kF (o0 (k:=k)) o).mono (fun q (hq:G h q.1.1≤_)=>show G h q.1.1≤15*O k^2 by nlinarith[ae t]) (fun q (hq:G g q.1.1≤_)=>show G g q.1.1≤15*O k^2 by nlinarith[ae t]);rw[n,ld m v l.integrableOn l.integrableOn,ld r u l.integrableOn l.integrableOn,b T,b F,fx (fun j=>(m4 j).measurableSet) (fun h g o=>f o) (fun j=>l.integrableOn)]
lemma uo(k:N)(hk:10≤k): (1:R)-512*O k^2≤wd (M (ai k)):=by
 have ar:=dw hk;set a:a9 E:={x:E|∀i:S,x i∈aw (0:R) 1};let c:A k->(S->F2)->a9 E:=fun j b=>aB (fun i=>J j i+((b i:N):R)-2*O k) (fun i=>J j i+((b i:N):R)+2*O k);have w:a⊆ai k∪⋃ (j:A k) (b:S->F2),c j b:=fun x r=>by
  by_cases z:∀j:A k,2*O k^2<G j (X x)
  . exact cI ⟨r,z⟩
  ·push Not at z;obtain⟨j,hj⟩:=z
   refine cp (c2.mpr ⟨j,?_⟩);have hb:∀i:S,∃bi:F2,|x i-(J j i+((bi:N):R))|≤2*O k:=fun i=>by
    have d:af (x i:a6) (J j i:a6)≤2*O k:=cq (b3 (eC (f:=fun l:S=>af (x i:a6) (J j i:a6)^2|>fun _=>af (x l:a6) (J j l:a6)^2) (fun _ _=>aa _) (bQ i)) (by nlinarith[ae ar]:G j (X x)≤(2*O k)^2)) (by positivity);set n:Z:=ch (x i-J j i);have p : |x i-(J j i+(n:R))|≤1/2:=by
     simpa only[n,sn] using fa (x i-J j i)
    have hc:((J j i+(n:R):R):a6)=(J j i:a6):=(d8 _ _).mpr ⟨n,by ring⟩;rw[<-hc,cU p] at d;have b1:0≤J j i/\J j i<1:=⟨by simp[J];positivity,by simp[J];exact (rF (f8.mpr (by omega))).mpr (by exact_mod_cast (j i).isLt)⟩;have h3:=f6 hk;have e:(-1:R)<(n:R)/\(n:R)<2:=by
     have c3:0<x i:=(r i).1;have c1:x i<1:=(r i).2;rw[bS] at d;have cn : -(2*O k)≤x i-(J j i+(n:R)):=d.1;have c0:x i-(J j i+(n:R))≤2*O k:=d.2;have a2:((j i:N):R)+1≤k:=by exact_mod_cast (j i).isLt
     have g:(0:R)<k:=f8.mpr (by omega);have m:J j i≤1-1/(k:R):=by
      change ((j i:N):R)/(k:R)≤1-1/(k:R);rw[kk,<-k9,g6 g];exact a2
     have o:2*O k<1/(k:R):=by have cV:=ef hk;have:1/(3*(k:R))<1/(k:R):=ib g (by linarith);linarith
     exact⟨by linarith[m,o],by linarith[b1.1]⟩
    have t:n=0\/n=1:=by
     have h1:(-1:Z)<n:=by exact_mod_cast e.1
     have h2:n<2:=by exact_mod_cast e.2
     omega
    rcases t with b0|ab
    . exact⟨0,by
    simpa[b0] using d⟩
    . exact⟨1,by simpa[ab] using d⟩
   choose bf hbf using hb
   exact c2.mpr ⟨bf,fun i=>by
    have:=bS.mp (hbf i);exact⟨by linarith,by linarith⟩⟩
 have u:M a=1:=by
  have s:M a5=1:=by
   unfold a5;rw[cf (lo:=0) (hi:=1) (fun _=>bN),d9];norm_num
  have v:a⊆a5:=fun x r i=>bl (r i);have q:M a≤M a5:=bH v;have y:M a5≤M a+M (a5\a):=(bH (by simp)).trans (gq _ _);rw[ma,dU] at y;exact fd (s▸q) (s▸y)
 have q:(1:V)≤M (ai k)+L (512*O k^2):=by
  calc
   (1:V)=M a:=u.symm
   _≤M (ai k)+∑j:A k,∑b:S->F2,M (c j b):=((bH (μ:=M) w).trans (gq _ _)).trans (iH ((iA _ _).trans (d4 fun _ _=>iA _ _)) _)
   _=M (ai k)+L (512*O k^2):=by
    congr 1;have a3:∀j b,M (c j b)=L (64*O k^3):=fun j b=>by
     dsimp only[c];rw[cf (fun _=>by linarith),d9];congr 1;ring
    simp_rw[a3];simp only[gl,kT,kZ,kY,kW,ia];have h8:((2^3:N):V)=L 8:=by norm_num
    have a1:((k^3:N):V)=L ((k:R)^3):=by
     rw[mC,<-jg,iu (fo k)]
    rw[a1,h8,<-aQ (by norm_num:(0:R)≤8),<-aQ (by positivity:(0:R)≤(k:R)^3)];congr 1;have b2:(0:R)<(k:R)^3:=fu (f8.mpr (by omega)) 3;simp only[O];field_simp;ring
 have h:M (ai k)≠⊤:=lH (by change M a≠⊤;rw[u];exact og) (bH fun x r=>r.1);have hr:=iv (uO.mpr ⟨h,fk⟩) q;rw[oj,qq h fk,f7 (by positivity)] at hr;linarith
lemma w8(k:N)[K k]: (wd (rM (cQ k)))=(1/2:R)*wd (rM (c4:a9 (ad k)))/\(1/2:R)≤wd (rM (cQ k)):=by
 have:=e6 k;obtain⟨_,_,i⟩:=sM;have f:rM (gA (cQ k))=0:=(i k).2;have a:bt '' cQ k={q:ad k|0<q.1.2}:=by
  ext q;constructor
  . rintro⟨p,l,rfl⟩;change 0 < -p.1.2;change p.1.2<0 at l;linarith
  . intro (hq:0<q.1.2);exact⟨bt q,show -q.1.2<0 by linarith,lV q⟩
 have b:(c4:a9 (ad k))=(cQ k∪bt '' cQ k)∪gA (cQ k):=by
  rw[a,lX];ext q;simp only[eE,oJ,cQ,true_iff];rcases pd q.1.2 0 with h|h|h
  . exact cI (cI h)
  . exact cp h
  . exact cI (cp h)
 have c:dO (cQ k) (bt '' cQ k):=by
  rw[a];exact ej.mpr fun q (o:q.1.2<0) (r:0<q.1.2)=>by linarith
 have n:rM (c4:a9 (ad k))=rM (cQ k)+rM (cQ k):=by
  have o:rM (c4:a9 (ad k)) ≤ rM (cQ k∪bt '' cQ k):=by
   conv_lhs => rw[b]
   exact (gq _ _).trans_eq (by rw[f,dU])
  have r:rM (cQ k∪bt '' cQ k) ≤ rM (c4:a9 (ad k)):=bH (jp _)
  rw[fd o r,measure_union c (by
   rw[a];have v:bW {q:ad k|0<(av q).1.2}:=a' P (d6.comp cy);exact v.measurableSet),
   tS]
 refine⟨?_,?_⟩
 ·have e:rM (cQ k)≠⊤:=lH (e6 k).measure_univ_lt_top.ne (bH (jp _))
  rw[n,qq e e];ring
 ·have g:D k F '' ai k⊆cQ k:=by
   rintro _ ⟨x,y,rfl⟩;change (D k F x).1.2<0;simp only[D,bh (fun j=>(y.2 j).le),a7,eQ,↓reduceIte];change (-1:R)*O k<0;linarith[eP k]
  have d:rM (D k F '' ai k)=M (ai k):=by
   have z:=ao (fun u:bD (ad k)=>u c4) (iZ k F);simpa[gR ((eL k F).aemeasurable (dv k).measurableSet) qR] using z.symm
  have m:=iv (lH (e6 k).measure_univ_lt_top.ne (bH (jp _))) (bH g);rw[d] at m;have t:O k≤1/1000:=(cW (o0 (k:=k))).trans (gF (by norm_num) (by linarith[show (10:R)≤k from by exact_mod_cast o0]));have s:=eP k;have w:=uo k o0;nlinarith
lemma tB{l Lm:R}(n:l∈aw (3/2:R) 2)(f2:1≤Lm)(d0:∀(s:aq),∀y∈{y:E|(l+3/2)/2≤(U y)^2/\(U y)^2≤9},U (C R (e5 s) y)≤Lm)(a3:∀d∈iQ,∀e∈iQ,4/5≤√l/U (a0 (d,e))/\√l/U (a0 (d,e))≤2/\(√l/U (a0 (d,e))*d)^2+(√l/U (a0 (d,e))*e)^2≤6/5)(k:N)[K k](j:A k)(f:ad k->R)(hf:bR (M3) M1 1 f)(s:aq): ∫⁻d in iQ,∫⁻e in iQ,L ((f (D k s (J j+(2*O k)•a0 (d,e))) - f (b4 k j s ((√l/U (a0 (d,e)))•a0 (d,e))))^2) ≤L (5*Lm^2*(O k)⁻¹*∫q in bc j,a8 f q^2∂rM):=by
 have:=e6 k;have gK:=eP k;set d3:R:=√l;have ab:d3^2=l:=b5 (by linarith[n.1]);let o:R × R->R:=fun τ=>d3/U (a0 τ);let Krad:a9 E:={y:E|(l+3/2)/2≤(U y)^2/\(U y)^2≤9};have h:Krad⊆du:=fun y w=>⟨by linarith[w.1,n.1],bu (by linarith[w.2]) (by norm_num)⟩;have m:aM Krad:=((cb P (bs.pow 2)).inter (cb (bs.pow 2) P)).measurableSet;set GW:R:=∫q in bc j,a8 f q^2∂rM;have df:ah (fun q=>a8 f q^2) (bc j) (rM):=(fg ((d7 hf).pow 2)).integrableOn;have c3:L GW=∫⁻q in bc j,L (a8 f q^2)∂rM:=cP df (aY);let g:E->R:=fun y=>f (b4 k j s y);have h9:∀y∈Krad,U (C R (e5 s) y)≤Lm:=fun y w=>by
  cases s
  . exact d0 F y w
  . exact d0 T y w
 have x:∀y∈du,cw R 1 g y:=fun y w=>((hf _).comp y (((dt (al (o0 (k:=k)) (J j) s) (e4 o0 j w).1).comp y (dH.add (g3.const_smul (O k))).contDiffAt.contMDiffAt).of_le (by simp))).contDiffAt;let Dg:E->R:=Krad.indicator fun y=>(U (C R g y))^2;have d1:aj Dg:=eN m (fun y w=>(((x y (h w)).continuousAt_fderiv cG).norm.pow 2).continuousWithinAt);have hj:∀d∈iQ,∀e∈iQ,L ((f (D k s (J j+(2*O k)•a0 (d,e))) - f (b4 k j s (o (d,e)•a0 (d,e))))^2) ≤L 5*∫⁻r in Y (4/5:R) 2,L (r^2)*L (Dg (r•a0 (d,e))):=fun d h1 e h2=>by
  have a1:=a3 d h1 e h2;have hn:(U (a0 (d,e)))^2≤17/8:=by
   rw[bA];simp only[a0,B,bV,fm,fw,gp];nlinarith[h1.1,h1.2,h2.1,h2.2]
  have b0:∀r∈Y (o (d,e)) 2,r•a0 (d,e)∈Krad:=fun r hr=>by
   have hg:0 < r:=bF (by norm_num) (b3 a1.1 hr.1);have hb:(U (r•a0 (d,e)))^2=r^2*(U (a0 (d,e)))^2:=by
    rw[aT,aJ hg.le,aV]
   have h3:o (d,e)^2*(U (a0 (d,e)))^2=l:=by
    have f3:0<(U (a0 (d,e)))^2:=by
     rw[bA];simp only[a0,B,bV,fm,fw,gp];positivity
    simp[o,ly,ab,fC _ f3.ne']
   refine⟨?_,?_⟩<;>rw[hb]
   ·have:o (d,e)^2*(U (a0 (d,e)))^2 ≤ r^2*(U (a0 (d,e)))^2:=c8 (aK (by linarith[a1.1]) hr.1 2) (aa _)
    linarith[n.1]
   ·have:r^2≤4:=by nlinarith[hr.1,hr.2,a1.1]
    nlinarith[aa (U (a0 (d,e)))]
  have bi:f (D k s (J j+(2*O k)•a0 (d,e))) =g ((2:R)•a0 (d,e)):=by
   have hk:=b0 2 ⟨a1.2.1,bz⟩
   have h6:=jF (y:=(2:R)•a0 (d,e)) j s (by
    rw[aT,aJ (by norm_num:(0:R)≤2),aV,bA]
    simp only[a0,B,bV,fm,fw,gp];nlinarith[h1.1,h2.1])
    (bu (show (U ((2:R)•a0 (d,e)))^2<4^2 by linarith[hk.2]) (by norm_num))
   simp only[g,h6,nh];rw[eK (2:R) (O k)]
  rw[bi];have h0:(g ((2:R)•a0 (d,e))-g (o (d,e)•a0 (d,e)))^2 ≤5*∫r in Y (o (d,e)) 2,r^2*(U (C R g (r•a0 (d,e))))^2:=by
   set a:=o (d,e);set v:=a0 (d,e);have ha:4/5≤a:=a1.1;have cn:a≤2:=a1.2.1;have hv:U v≤3/2:=cq (by linarith) (by norm_num);have dp:aE (fun r:R=>r•v):=bI.smul P;have c0:aA (fun r:R=>U (C R g (r•v))) (Y a 2):=fun r hr=>(fO (f:=fun r:R=>r•v) (g:=fun y=>U (C R g y)) ((x _ (h (b0 r hr))).continuousAt_fderiv cG).norm dp.continuousAt).continuousWithinAt;have d2:=iU (f:=fun r=>g (r•v)) (g:=fun r=>(3/2)*U (C R g (r•v))) cn (fun r hr=>(fO (f:=fun r:R=>r•v) (g:=g) (x _ (h (b0 r hr))).continuousAt dp.continuousAt).continuousWithinAt) (iK (c0.const_mul _) dI) fA fun r ⟨hr,_⟩=>by
    have hd:=((x _ (h (b0 r ⟨hr.1.le,hr.2.le⟩))).differentiableAt cG).hasFDerivAt.comp_hasDerivAt r ((d' r).smul_const v);refine⟨hd.differentiableAt,?_⟩;have hm:aN (fun y:R=>g (y•v)) r=(C R g (r•v)) ((1:R)•v):=hd.deriv;rw[hm,lL,<-an];exact ((C R g (r•v)).le_opNorm v).trans ((au hv (bn _)).trans_eq (eK _ _))
   rw[db] at d2;have ho:da (vR (Y a 2)):=⟨by rw[co,f9];exact dY⟩;have hh:eR (fun r=>U (C R g (r•v))) (L 2) (vR (Y a 2)):=by
    rw[show L (2:R)=2 by norm_num];exact (eU (c0.aestronglyMeasurable ap)).mpr (iK (c0.pow 2) dI)
   have hc:=MeasureTheory.integral_mul_norm_le_Lp_mul_Lq iE hh (k0 1);have f1:∫r in Y a 2,U (C R g (r•v)) ≤(∫r in Y a 2,(U (C R g (r•v)))^2)^(1/(2:R))*(2-a)^(1/(2:R)):=by
    convert hc using 1
    . exact cZ ap fun r _=>by simp
    ·congr 1
     . congr 1;exact cZ ap fun r _=>by simp
     . simp[e8,f9,f7 (iT.mpr cn)]
   have e1:=(ak _).symm.le.trans (aK (bX _) (d2.trans (au f1 (by norm_num))) 2);rw[aV,aV,<-dg ((∫r in Y a 2,_)^_) 2,<-dg ((2-a)^_) 2,<-d5 iY,<-d5 (iT.mpr cn)] at e1;norm_num at e1;have dm:∫r in Y a 2,(U (C R g (r•v)))^2 ≤(25/16)*∫r in Y a 2,r^2*(U (C R g (r•v)))^2:=by
    rw[<-db];exact gY (iK (c0.pow 2) dI) (iK ((i0.pow 2).mul (c0.pow 2) |>.const_mul _) dI) ap fun r hr=>by
     have:(1:R)≤(25/16)*r^2:=by nlinarith[hr.1,ha]
     nlinarith[aa (U (C R g (r•v)))]
   have h4:0≤∫r in Y a 2,r^2*(U (C R g (r•v)))^2:=cY fun _=>by positivity
   have hl:2-a≤6/5:=by linarith
   have he:(∫r in Y a 2,(U (C R g (r•v)))^2)*(2-a) ≤((25/16)*∫r in Y a 2,r^2*(U (C R g (r•v)))^2)*(6/5):=ez dm hl (iT.mpr cn) (aI (by norm_num) h4);linarith
  refine (bB h0).trans ?_;rw[aQ (by norm_num)];refine dh ?_ _;have hi:ah (fun r:R=>r^2*(U (C R g (r•a0 (d,e))))^2) (Y (o (d,e)) 2):=((i0.pow 2).mul (fun r hr=>(fO (f:=fun r:R=>r•a0 (d,e)) (g:=fun y=>(U (C R g y))^2) (((x _ (h (b0 r hr))).continuousAt_fderiv cG).norm.pow 2) (bI.smul P).continuousAt).continuousWithinAt)).integrableOn_compact dI
  rw[cP hi (be _ fun _=>by positivity),dc ap fun r hr=>show L (r^2*(U (C R g (r•a0 (d,e))))^2) =L (r^2)*L (Dg (r•a0 (d,e))) by
   rw[aQ (aa r)];simp[Dg,aG (b0 r hr)]]
  exact jl (jo a1.1 bz)
 have t:aj (fun p:(R × R) × R=>L (p.2^2)*L (Dg (p.2•a0 p.1))):=(wb (bm.pow_const 2)).mul ((d1.comp (d6.smul ((g' 2 (fun _:S=>R)).comp (i4 fun i=>by fin_cases i;exacts [cj.comp cj,d6.comp cj,P]))).measurable).ennreal_ofReal)
 have ar:∫⁻d in iQ,∫⁻e in iQ, ∫⁻r in Y (4/5:R) 2,L (r^2)*L (Dg (r•a0 (d,e))) =∫⁻y in aF 0 (4/5) 2,L (Dg y):=by
  have gw:=m7 0 (a:=4/5) (b:=2) (by norm_num) (wb d1);simp only[gg] at gw;rw[gw]
  trans (∫⁻d in iQ,∫⁻r in Y (4/5:R) 2, ∫⁻e in iQ,L (r^2)*L (Dg (r•a0 (d,e))))
  . exact cg fun d=>eT (t.comp ((bj.prodMk aX).prodMk bm)).aemeasurable
  . exact eT ((t.comp (((aX.comp aX).prodMk bm).prodMk (bm.comp aX))).lintegral_prod_right').aemeasurable
 have b1:∫⁻y in Krad,L ((U (C R g y))^2) ≤L (Lm^2*(O k)⁻¹*GW):=by
  have h8:aA (b4 k j s) Krad:=fun y w=>(fO (f:=fun z:E=>J j+O k•z) (dt (al (o0 (k:=k)) (J j) s) (e4 o0 j (h w)).1).continuousAt (P.add (bI.const_smul (O k))).continuousAt).continuousWithinAt;have cV:aj fun q:ad k=>L (a8 f q^2):=((d7 hf).pow 2).measurable.ennreal_ofReal;have a2:eF (b4 k j s) (vR Krad):=h8.aemeasurable m;have bf:L (O k^3)•fP (b4 k j s) (vR Krad) ≤(rM).restrict (b4 k j s '' Krad):=mv.mpr fun b2 hE=>by
   rw[gS,bo,gR a2 hE,jj m,jk hE];have e2:b4 k j s '' (b4 k j s ⁻¹' b2∩Krad)=b2∩b4 k j s '' Krad:=by
    ext q;exact⟨by rintro⟨u,⟨h1,h2⟩,rfl⟩;exact⟨h1,u,h2,rfl⟩,by rintro⟨h1,u,h2,rfl⟩;exact⟨u,⟨h1,h2⟩,rfl⟩⟩
   rw[<-e2];exact m6 3 gK fun f' h1 g0 h2=>(kz j s).1 f' (h h1.2) g0 (h h2.2)
  have h7:L (O k^3) *(∫⁻y in Krad,L (a8 f (b4 k j s y)^2)) ≤∫⁻q in b4 k j s '' Krad,L (a8 f q^2)∂rM:=by
   rw[<-oq cV.aemeasurable a2,<-bo,<-la];exact my bf bz
  have c1:b4 k j s '' Krad⊆bc j:=by
   rintro _ ⟨y,w,rfl⟩;have gf:=h w;have dn:((al (o0 (k:=k)) (J j) s).c.symm (J j+O k•y)).1 =ax (b6 k s (J j+O k•y)):=(al (o0 (k:=k)) (J j) s).s _ (e4 o0 j gf).1;change G j ((al (o0 (k:=k)) (J j) s).c.symm (J j+O k•y)).1.1 ≤15*O k^2;rw[ao ea dn,show (ax (b6 k s (J j+O k•y))).1 =X (J j+O k•y) by simp[ax,b6,cL],er o0 j y (bu (by linarith[w.2]) (by norm_num))];nlinarith[w.2,ae gK]
  calc
   ∫⁻y in Krad,L ((U (C R g y))^2) ≤ ∫⁻y in Krad,L ((Lm*O k)^2) *L (a8 f (b4 k j s y)^2):=e9 m fun y w=>by
    rw[<-aQ (by positivity)];have gP:=aK (bn _) ((kz j s).2.2 f hf y Lm (h w) (bN.trans f2) (h9 y w)) 2;rw[aV] at gP;exact bB gP
   _=L ((Lm*O k)^2) *∫⁻y in Krad,L (a8 f (b4 k j s y)^2):=fn _ (cV.aemeasurable.comp_aemeasurable a2)
   _=L (Lm^2*(O k)⁻¹) *(L (O k^3) *∫⁻y in Krad,L (a8 f (b4 k j s y)^2)):=by
    rw[<-e3,<-aQ (by positivity)];congr 2;field_simp
   _≤L (Lm^2*(O k)⁻¹)*L GW:=dh (h7.trans ((jl c1).trans_eq c3.symm)) _
   _=L (Lm^2*(O k)⁻¹*GW):=by
    rw[<-aQ (by positivity)]
 calc
  _≤∫⁻d in iQ,∫⁻e in iQ,L 5*∫⁻r in Y (4/5:R) 2,L (r^2)*L (Dg (r•a0 (d,e))):=e9 ap fun d h1=>e9 ap fun e h2=>hj d h1 e h2
  _=L 5*∫⁻y in aF 0 (4/5) 2,L (Dg y):=by
   rw[<-ar]
   trans (∫⁻d in iQ,L 5 *∫⁻e in iQ,∫⁻r in Y (4/5:R) 2,L (r^2)*L (Dg (r•a0 (d,e))))
   . exact cg fun d=>eh _ (w9 (t.comp ((bj.prodMk aX).prodMk bm)))
   . exact eh _ ((t.comp (((aX.comp aX).prodMk (bm.comp aX)).prodMk bm)).lintegral_prod_right').lintegral_prod_right'
  _≤L 5*∫⁻y in Krad,L ((U (C R g y))^2):=dh (by
   calc
    ∫⁻y in aF 0 (4/5) 2,L (Dg y) ≤ ∫⁻y:E,L (Dg y):=oz _ _
    _=∫⁻y in Krad,L ((U (C R g y))^2):=by
     have:(fun y=>L (Dg y)) =Krad.indicator fun y=>L ((U (C R g y))^2):=by
      ext y;by_cases w:y∈Krad<;>simp[Dg,w]
     rw[this,dF m]) _
  _≤L (5*Lm^2*(O k)⁻¹*GW):=by
   refine (dh b1 _).trans_eq ?_;rw[<-aQ (by norm_num)];congr 1;ring
lemma sS{c:R}(j:3/2<c): ∃LΦ:ls,gv LΦ (fun z:E2=>(√(c-(U z)^2))⁻¹•z) {z:E2|(U z)^2≤6/5}:=by
 let q:E2->E2:=fun z=>(√(c-(U z)^2))⁻¹•z;let i:a9 E2:={z:E2|(U z)^2≤6/5};have f:3/2<c:=j;have d:fZ R i:=fun g u e v a b r t x=>by
  change (U (a•g+b•e))^2≤6/5
  calc
   (U (a•g+b•e))^2≤(a*U g+b*U e)^2:=aK (bn _) ((iP _ _).trans
    (by rw[aT,aT,aJ r,aJ t])) 2
   _≤a*(U g)^2+b*(U e)^2:=by
    have s:b=1-a:=by linarith
    subst s;nlinarith[aa (U g-U e),aI r t]
   _≤a*(6/5)+b*(6/5):=cx (au u r) (au v t)
   _=6/5:=by linarith
 have h:∀z∈{z:E2|(U z)^2<7/5},cw R ∞ q z:=fun z (p:(U z)^2<7/5)=>by
  have o:dB R ∞ (fun w:E2=>(U w)^2):=by
   have:(fun w:E2=>(U w)^2)=fun w=>∑l:F2,w l^2:=by
    ext w;rw[bC,b5 fY];simp[an,ak]
   rw[this];exact je fun l _=>(EuclideanSpace.proj (𝕜:=R) l).contDiff.pow 2
  have k:0<c-(U z)^2:=by linarith[f]
  exact (((rc k.ne').comp z (fq.sub o.contDiffAt)).inv (fU.mpr k).ne').smul mR
 have n:eG i:=(gD (0:E2) 2).of_isClosed_subset (cb (bs.pow 2) P) fun z (p:(U z)^2≤6/5)=>by
  rw[gZ,g4];exact cq (by linarith) (by norm_num)
 obtain⟨m,y⟩:=wa n fun z (p:(U z)^2≤6/5)=>((h z (show (U z)^2<7/5 by linarith)).continuousAt_fderiv (by simp)).norm.continuousWithinAt;refine⟨(max 1 m).toNNReal,?_⟩
 exact d.lipschitzOnWith_of_nnnorm_fderiv_le (fun z (p:(U z)^2≤6/5)=>(h z (show (U z)^2<7/5 by linarith)).differentiableAt (by simp)) (fun z p=>by
  rw[<-vP,rb _ (b3 bN (cJ _ _)),coe_nnnorm]
  exact (jv (y z p)).trans (cE _ _))
lemma tE{d:R}(c:d∈aw (3/2:R) 2): ∀b∈iQ,∀a∈iQ,4/5≤√d/U (a0 (b,a))/\√d/U (a0 (b,a))≤2/\(√d/U (a0 (b,a))*b)^2+(√d/U (a0 (b,a))*a)^2≤6/5:=fun b k a l=>by
 set h:R:=√d;have g:h^2=d:=b5 (by linarith[c.1]);have i:0<h:=fU.mpr (by linarith[c.1]);let f:R × R->R:=fun p=>h/U (a0 p);have j:3/2≤(U (a0 (b,a)))^2/\(U (a0 (b,a)))^2≤17/8:=by
  rw[bA];simp only[a0,B,bV,fm,fw,gp];exact⟨by nlinarith[k.1,l.1],by nlinarith[k.1,k.2,l.1,l.2]⟩
 have n:0<U (a0 (b,a)):=gd.mpr fun q=>by simp[q] at j;linarith
 have e:f (b,a)^2=d/(U (a0 (b,a)))^2:=by
  simp[f,ly,g]
 refine⟨cq (by rw[e,ce (by positivity)];nlinarith[c.1,j.2]) (by positivity),cq (by rw[e,eV (by positivity)];nlinarith[c.2,j.1]) (by norm_num),?_⟩;have o:b^2+a^2≤9/8:=by nlinarith[k.1,k.2,l.1,l.2]
 have m:(U (a0 (b,a)))^2=b^2+a^2+1:=by
  rw[bA];simp[a0,B]
 calc
  (f (b,a)*b)^2+(f (b,a)*a)^2 = f (b,a)^2*(b^2+a^2):=by ring
  _=d*(b^2+a^2)/(b^2+a^2+1):=by rw[e,m];ring
  _≤6/5:=by rw[eV (by positivity)];nlinarith[c.2,aa b,aa a]
lemma tA(k:N)[K k](j:A k)(d:aO (1/4)∈aw (3/2:R) 2)(h:∀a∈iQ,∀b∈iQ,4/5≤√(aO (1/4))/U (a0 (a,b))/\√(aO (1/4))/U (a0 (a,b))≤2/\(√(aO (1/4))/U (a0 (a,b))*a)^2+(√(aO (1/4))/U (a0 (a,b))*b)^2≤6/5): ∀(s:aq),∀a∈iQ,∀b∈iQ,az j 2 T (B (√(aO (1/4))/U (a0 (a,b))*a) (√(aO (1/4))/U (a0 (a,b))*b) (a7 s*(1/4))) =b4 k j s ((√(aO (1/4))/U (a0 (a,b)))•a0 (a,b)):=fun s a h1 b h2=>by
 set f:R:=aO (1/4);set p:R:=√f;have i:p^2=f:=b5 (by linarith[d.1]);let e:R × R->R:=fun τ=>p/U (a0 τ);let Kwst:a9 E:={u:E | |u 2|≤1/4/\aC 2 u≤6/5};have g:Kwst⊆bP 2:=fun u hu=>⟨by linarith[hu.1],aW hu.2 (bF (by norm_num) (fN (by linarith[hu.1])))⟩;have q:=h a h1 b h2;set y:=e (a,b)•a0 (a,b);set w:=a7 s*(1/4:R);have o:(U y)^2=f:=by
  have x:0<(U (a0 (a,b)))^2:=by
   rw[bA];simp only[a0,B,bV,fm,fw,gp];positivity
  rw[aT,aJ (by linarith[q.1]),aV];simp[e,ly,i,fC _ x.ne']
 have r:w^2=(1/4:R)^2:=by simp[w,aV,eM]
 have v:aO w=f:=by simp[aO,f,r]
 set u:=B (e (a,b)*a) (e (a,b)*b) w
 have a1:u∈Kwst:=⟨by
  simp[u,B,w,cS,show |a7 s| = 1 by cases s<;>norm_num[a7]],by
  have ho:aC 2 u=(e (a,b)*a)^2+(e (a,b)*b)^2:=by
   simp[aC,jh (bQ (2:S)),cR,u,B]
  rw[ho];exact q.2.2⟩
 have ab:wY 2 T u=y:=by
  have ho:aC 2 u=(e (a,b)*a)^2+(e (a,b)*b)^2:=by
   simp[aC,jh (bQ (2:S)),cR,u,B]
  have z:aO (u 2)-aC 2 u=e (a,b)^2:=by
   have:u 2=w:=rfl;rw[this,v,ho,<-o,bA];simp[y,a0,B]
  ext l;fin_cases l
  . simp[wY,u,y,a0,B]
  . simp[wY,u,y,a0,B]
  ·simp only[wY,bV,↓reduceIte,a7,bM,z,iD (by linarith[q.1]:0≤e (a,b))]
   simp[y,a0,B]
 have n:y∈du:=⟨by linarith[d.1],bu (by linarith[d.2]) (by norm_num)⟩;have a3:((b7 o0 j 2 T).c.symm u).1=ax (bd j 2 T u):=(b7 o0 j 2 T).s u (g a1);have a2:((al (o0 (k:=k)) (J j) s).c.symm (J j+O k•y)).1 =ax (b6 k s (J j+O k•y)):=(al (o0 (k:=k)) (J j) s).s _ (e4 o0 j n).1;have t : √(1-2*aP f)=1/4:=by
  dsimp only[f,aO];rw[ja (ij (by norm_num)),show (1:R)-2*((1-(1/4)^2)/2)=(1/4)^2 by ring,iD (by norm_num)]
 apply Subtype.ext;change ((b7 o0 j 2 T).c.symm u).1 =((al (o0 (k:=k)) (J j) s).c.symm (J j+O k•y)).1;rw[a3,a2,ky o0 j s n];apply Prod.ext
 . ext m;fin_cases m<;>simp[ax,bd,e5,bL,bT,B,X,ab]
 . simp[ax,bd,e5,bL,cB,u,B,w,o,t]
lemma pR{g:E2->V}(b:aj g): ∫⁻z:E2,g z=∫⁻c:R,∫⁻d:R,g (t2 ![c,d]):=by
 have e:ix (k5 2:(F2->R)->E2) M M:=h5 (ι:=F2);have h:=(r3 R).symm;have a:aj (fun f:F2->R=>g (k5 2 f)):=b.comp e.measurable;rw[<-e.map_eq,ov b e.measurable,<-h.lintegral_comp a];exact gX _ (a.comp h.measurable).aemeasurable
lemma pS:aM {u:E | |u 2|≤1/4/\aC 2 u≤6/5}:=by
 have a:∀l:S,aE (fun u:E=>u l):=ba 2 _;have b:aE (fun u:E=>aC 2 u):=(((a 0).pow 2).add ((a 1).pow 2)).congr fun u=>by
  dsimp only[jn,lf];simp only[aC,cR,jh,bQ];ring
 exact ((cb (iI.comp (a 2)) P).inter (cb b P)).measurableSet
lemma uv(k:N)[K k](j:A k): az j 2 T '' {u:E | |u 2|≤1/4/\aC 2 u≤6/5}⊆bc j:=by
 rintro _ ⟨u,g,rfl⟩;have f:=eP k;have a:u∈bP 2:=⟨by linarith[g.1],aW g.2 (bF (by norm_num) (fN (by linarith[g.1])))⟩;have b:((b7 o0 j 2 T).c.symm u).1=ax (bd j 2 T u):=(b7 o0 j 2 T).s u a;change G j ((b7 o0 j 2 T).c.symm u).1.1≤15*O k^2;have e:(U (wY 2 T u))^2<2:=by rw[gi T a.2.le];exact (eO a.1).2
 have d:(ax (bd j 2 T u)).1=X (J j+O k•wY 2 T u):=by
  ext l;simp only[ax,bd,cL,X]
 rw[ao ea b,d,er o0 j _ (bu (dJ e (by norm_num)) (by norm_num))];nlinarith[ae f]
lemma tH{e:R}(i:1≤e)(h:eG ({u:E | |u 2|≤1/4/\aC 2 u≤6/5}:a9 E))(g:fZ R ({u:E | |u 2|≤1/4/\aC 2 u≤6/5}:a9 E))(w:∀u∈({u:E | |u 2|≤1/4/\aC 2 u≤6/5}:a9 E),U (C R (eA 2 T) u)≤e)(k:N)[K k](j:A k)(f:ad k->R)(hf:bR (M3) M1 1 f): ∫⁻u in {u:E | |u 2|≤1/4/\aC 2 u≤6/5},L ((U (C R (fun v=>f (az j 2 T v)) u))^2) ≤L (e^2*(O k)⁻¹*∫q in bc j,a8 f q^2∂rM):=by
 have:=e6 k;have l:=eP k;let Kwst:a9 E:={u:E | |u 2|≤1/4/\aC 2 u≤6/5};let gw:E->R:=fun u=>f (az j 2 T u);have a:Kwst⊆bP 2:=fun u p=>⟨by linarith[p.1],aW p.2 (bF (by norm_num) (fN (by linarith[p.1])))⟩;have d:aM Kwst:=pS;set GW:R:=∫q in bc j,a8 f q^2∂rM;have r:ah (fun q=>a8 f q^2) (bc j) (rM):=(fg ((d7 hf).pow 2)).integrableOn;have n:L GW=∫⁻q in bc j,L (a8 f q^2)∂rM:=cP r (aY);have t:aA (az j 2 T) Kwst:=fun u p=>(dt (b7 o0 j 2 T) (a p)).continuousAt.continuousWithinAt;have s:=jO (k:=k) j 2 T;have o:aM (az j 2 T '' Kwst):=(h.image_of_continuousOn t).isClosed.measurableSet;have x:aj (fun q:ad k=>L (a8 f q^2)):=(wb (((d7 hf).pow 2).measurable));have a3:∀b∈Kwst,∀c∈Kwst,L (O k*af b c)≤br (az j 2 T b) (az j 2 T c):=fun b h1 c h2=>s.1 b (a h1) c (a h2);have z:∀b∈Kwst,∀c∈Kwst,br (az j 2 T b) (az j 2 T c)≤L (e*O k*af b c):=fun b h1 c h2=>s.2.1 Kwst e g a (bN.trans i) w b h1 c h2;have a1:=(nH d t l (kj l.le i) a3 z o x).1;have m:az j 2 T '' Kwst⊆bc j:=uv k j
 calc
  ∫⁻u in Kwst,L ((U (C R gw u))^2) ≤ ∫⁻u in Kwst,L ((e*O k)^2) *L (a8 f (az j 2 T u)^2):=e9 d fun u p=>by
   rw[<-aQ (aa _)];refine bB ?_;have hb:=s.2.2 f hf u e (a p) (bN.trans i) (w u p);have hp:=aK (bn _) hb 2;rwa[aV] at hp
  _=L ((e*O k)^2) *∫⁻u in Kwst,L (a8 f (az j 2 T u)^2):=fn _ (x.comp_aemeasurable (t.aemeasurable d))
  _=L (e^2*(O k)⁻¹) *(L (O k^3)*∫⁻u in Kwst,L (a8 f (az j 2 T u)^2)):=by
   have a2:0≤e^2*(O k)⁻¹:=aI (aa e) (bY.mpr l.le);have y:(e*O k)^2=e^2*(O k)⁻¹*O k^3:=by
    calc
     (e*O k)^2=e^2*(O k*(O k)⁻¹)*O k^2:=by
      rw[kn l.ne'];ring
     _=e^2*(O k)⁻¹*O k^3:=by ring
   rw[<-e3,<-aQ a2,y]
  _≤L (e^2*(O k)⁻¹)*L GW:=dh (a1.trans ((jl m).trans_eq n.symm)) _
  _=L (e^2*(O k)⁻¹*GW):=by
   rw[<-aQ (aI (aa e) (bY.mpr l.le))]
lemma tI(k:N)[K k](j:A k)(f:ad k->R)(hf:bR (M3) M1 1 f): let Kwst:a9 E:={u:E | |u 2|≤1/4/\aC 2 u≤6/5};let b:E->R:=fun u=>f (az j 2 T u);let m:E->R:=Kwst.indicator fun u=>(U (C R b u))^2;∀z:E2,(U z)^2≤6/5 → L ((b (B (z 0) (z 1) (1/4))-b (B (z 0) (z 1) (-1/4)))^2) ≤∫⁻w in Y (-1/4:R) (1/4),L (m (B (z 0) (z 1) w)):=fun z hz=>by
 let Kwst:a9 E:={u:E | |u 2|≤1/4/\aC 2 u≤6/5};let b:E->R:=fun u=>f (az j 2 T u);have a:Kwst⊆bP 2:=fun u q=>⟨by linarith[q.1],aW q.2 (bF (by norm_num) (fN (by linarith[q.1])))⟩;have c:∀u∈bP 2,cw R 1 b u:=fun u q=>((hf _).comp u ((dt (b7 o0 j 2 T) q).of_le (by simp))).contDiffAt;let m:E->R:=Kwst.indicator fun u=>(U (C R b u))^2
 have e:∀w∈Y (-1/4:R) (1/4),B (z 0) (z 1) w∈Kwst:=fun w d=>⟨show |w|≤1/4 from bS.mpr ⟨by linarith[d.1],by linarith[d.2]⟩,by
  have ho:aC 2 (B (z 0) (z 1) w)=(U z)^2:=by
   rw[bC,b5 fY,kS];simp[aC,jh (bQ (2:S)),cR,B,an,ak]
  rw[ho];exact hz⟩
 have o:aE (fun w:R=>B (z 0) (z 1) w):=cT.comp ((P.prodMk P).prodMk bI);have h:aA (fun w:R=>U (C R b (B (z 0) (z 1) w))) (Y (-1/4) (1/4)):=fun w d=>(((c _ (a (e w d))).continuousAt_fderiv cG).norm.comp o.continuousAt).continuousWithinAt;have p:=iU (f:=fun w=>b (B (z 0) (z 1) w)) (g:=fun w=>U (C R b (B (z 0) (z 1) w))) (by norm_num:(-1/4:R)≤1/4) (fun w d=>((c _ (a (e w d))).continuousAt.comp o.continuousAt).continuousWithinAt) (iK h dI) fA fun w ⟨d,_⟩=>by
  have hl:bg (fun s=>B (z 0) (z 1) s) (B 0 0 1) w:=nz (z 0) (z 1) w;have y:=((c _ (a (e w ⟨d.1.le,d.2.le⟩))).differentiableAt cG).hasFDerivAt.comp_hasDerivAt w hl;have t:U (B 0 0 1)=1:=(eZ (bn _) bN).mp (by rw[bA];simp[B]);refine⟨y.differentiableAt,?_⟩;change |aN (b∘fun s=>B (z 0) (z 1) s) w|≤_;rw[y.deriv,<-an];exact ((C R b _).le_opNorm (B 0 0 1)).trans_eq (by rw[t,cz])
 have x:da (vR (Y (-1/4:R) (1/4))):=⟨by rw[co,f9];exact dY⟩;have v:eR (fun w=>U (C R b (B (z 0) (z 1) w))) (L 2) (vR (Y (-1/4) (1/4))):=by
  rw[show L (2:R)=2 by norm_num];exact (eU (h.aestronglyMeasurable ap)).mpr (iK (h.pow 2) dI)
 have r:=MeasureTheory.integral_mul_norm_le_Lp_mul_Lq iE v (k0 1);have n:∫w in Y (-1/4:R) (1/4),U (C R b (B (z 0) (z 1) w)) ≤(∫w in Y (-1/4:R) (1/4),(U (C R b (B (z 0) (z 1) w)))^2)^(1/(2:R)) *(1/2:R)^(1/(2:R)):=by
  convert r using 1
  . exact cZ ap fun w _=>by simp
  ·congr 1
   . congr 1;exact cZ ap fun w _=>by simp
   . simp[e8,f9];norm_num
 have l:=(ak _).symm.le.trans (aK (bX _) (p.trans n) 2);rw[aV,<-dg ((∫w in _,_)^_) 2,<-dg ((1/2:R)^_) 2,<-d5 iY,<-d5 (by norm_num)] at l;norm_num at l
 have i:(b (B (z 0) (z 1) (1/4))-b (B (z 0) (z 1) (-(1/4))))^2 ≤∫w in Y (-1/4:R) (1/4),(U (C R b (B (z 0) (z 1) w)))^2:=l.trans (by
  have a1:0≤∫w in Y (-1/4:R) (1/4),(U (C R b (B (z 0) (z 1) w)))^2:=iY
  linarith)
 rw[show -(1/4:R) = -1/4 by norm_num] at i;refine (bB i).trans_eq ?_;rw[cP (iK (show aA (fun w=>(U (C R b (B (z 0) (z 1) w)))^2) _ from h.pow 2) dI) (aY)];exact dc ap fun w d=>by
  dsimp only[m];rw[aG (e w d)]
lemma tG{r:NNReal}{c i:E2->E2}(g:aA c {t:E2|t 0∈iQ/\t 1∈iQ})(_:Set.MapsTo c {t:E2|t 0∈iQ/\t 1∈iQ} {z:E2|(U z)^2≤6/5})(_:∀t∈({t:E2|t 0∈iQ/\t 1∈iQ}:a9 E2),i (c t)=t)(_:gv r i {z:E2|(U z)^2≤6/5}){H2:E2->V}(j:aj H2): let e:R × R->E2:=fun p=>t2 ![p.1,p.2];∫⁻b in iQ,∫⁻a in iQ,H2 (c (e (b,a))) =∫⁻t in {t:E2|t 0∈iQ/\t 1∈iQ},H2 (c t):=by
 let e:R × R->E2:=fun p=>t2 ![p.1,p.2];let Sin2:a9 E2:={t:E2|t 0∈iQ/\t 1∈iQ};let s:a9 E2:={z:E2|(U z)^2≤6/5};have d:aM Sin2:=(ap.preimage (ba 2 (fun _:F2=>R) 0).measurable).inter (ap.preimage (ba 2 (fun _:F2=>R) 1).measurable);let k:E2->V:=Sin2.indicator fun t=>H2 (c t);have l:aj k:=by
  classical
  have u:aj (Sin2.piecewise c 0):=jf g cD d;have h:aj (fun t:E2=>H2 (Sin2.piecewise c 0 t)):=j.comp u;have w:k=Sin2.piecewise (fun t:E2=>H2 (Sin2.piecewise c 0 t)) 0:=by
   ext t;by_cases f:t∈Sin2
   ·rw[iG _ _ _ f];dsimp only[k]
    rw[Set.indicator_of_mem f,iG _ _ _ f]
   . rw[Set.piecewise_eq_of_notMem _ _ _ f];dsimp only[k];rw[Set.indicator_of_notMem f];rfl
  rw[w];exact vD d h bj
 change (∫⁻b in iQ,∫⁻a in iQ,H2 (c (e (b,a))))=∫⁻t in Sin2,H2 (c t)
 symm;rw[<-dF d]
 rw[pR l,<-dF ap];refine cg fun b=>?_
 by_cases m:b∈iQ
 ·rw[aG m,<-dF ap]
  refine cg fun a=>?_
  by_cases o:a∈iQ
  ·have f:e (b,a)∈Sin2:=⟨m,o⟩
   rw[aG o];exact aG f _
  ·have f:e (b,a)∉Sin2:=fun f=>o f.2
   rw[bq o];exact bq f _
 ·rw[bq m]
  have v:∀a,k (e (b,a))=0:=fun a=>bq (fun f=>m f.1) _;simp only[e] at v;simp only[v,lintegral_zero]
lemma tJ{Kwst:a9 E}(a:aM Kwst){g:E->R}(j:aA g Kwst)(d:a9 E2): let b:E->R:=Kwst.indicator g;∫⁻z in d,(∫⁻w in Y (-1/4:R) (1/4),L (b (B (z 0) (z 1) w))) ≤∫⁻u in Kwst,L (g u):=by
 intro b;have c:aj b:=eN a j;let H2:E2->V:=fun z=>∫⁻w in Y (-1/4:R) (1/4),L (b (B (z 0) (z 1) w));have l:aE (fun p:E2 × R=>p.1 0):=(ba 2 (fun _:F2=>R) 0).comp cj;have m:aE (fun p:E2 × R=>p.1 1):=(ba 2 (fun _:F2=>R) 1).comp cj;have k:aE (fun p:E2 × R=>B (p.1 0) (p.1 1) p.2):=cT.comp ((l.prodMk m).prodMk d6);have h:aj H2:=w9 (wb (c.comp k.measurable))
 calc
  ∫⁻z in d,H2 z≤∫⁻z:E2,H2 z:=oz _ _
  _≤∫⁻e:R,∫⁻f:R,∫⁻w:R,L (b (B e f w)):=by
   rw[pR h];exact gW fun e=>gW fun f=>oz _ _
  _=∫⁻u in Kwst,L (g u):=by
   rw[<-gI (wb c),<-dF a];refine cg fun u=>?_
   by_cases i:u∈Kwst
   . dsimp only[b];rw[aG i,aG i]
   . dsimp only[b];rw[bq i,bq i,uV]
lemma tK(a:R): aA (fun t:E2=>t2 ![a/U (a0 (t 0,t 1))*t 0,a/U (a0 (t 0,t 1))*t 1]) {t:E2|t 0∈iQ/\t 1∈iQ}:=by
 have e:aE (fun t:E2=>t 0):=ba 2 (fun _:F2=>R) 0;have f:aE (fun t:E2=>t 1):=ba 2 (fun _:F2=>R) 1;have c:aE (fun t:E2=>U (a0 (t 0,t 1))):=(cT.comp ((e.prodMk f).prodMk (P:aE fun _:E2=>(1:R)))).norm;have b:aE (fun t:E2=>a/U (a0 (t 0,t 1))):=P.div c fun t=>nb.mpr fun g=>by
  have d:(a0 (t 0,t 1)) 2=1:=rfl;rw[g] at d;exact cG d.symm
 refine ((g' 2 (fun _:F2=>R)).comp (i4 fun l=>?_)).continuousOn
 fin_cases l
 . exact b.mul e
 . exact b.mul f
lemma tC{Lm:R}(c3:1≤Lm)(n:eG ({u:E | |u 2|≤1/4/\aC 2 u≤6/5}:a9 E))(i:fZ R ({u:E | |u 2|≤1/4/\aC 2 u≤6/5}:a9 E))(b1:∀u∈{u:E | |u 2|≤1/4/\aC 2 u≤6/5},U (C R (eA 2 T) u)≤Lm)(l:aO (1/4)∈aw (3/2:R) 2)(m:∀a∈iQ,∀b∈iQ,4/5≤√(aO (1/4))/U (a0 (a,b))/\√(aO (1/4))/U (a0 (a,b))≤2/\(√(aO (1/4))/U (a0 (a,b))*a)^2+(√(aO (1/4))/U (a0 (a,b))*b)^2≤6/5)(g:hH (fun t:E2=>t2 ![√(aO (1/4))/U (a0 (t 0,t 1))*t 0,√(aO (1/4))/U (a0 (t 0,t 1))*t 1]) {t:E2|t 0∈iQ/\t 1∈iQ} {z:E2|(U z)^2≤6/5})(v:∀t∈{t:E2|t 0∈iQ/\t 1∈iQ},(fun z:E2=>(√(aO (1/4)-(U z)^2))⁻¹•z) (t2 ![√(aO (1/4))/U (a0 (t 0,t 1))*t 0,√(aO (1/4))/U (a0 (t 0,t 1))*t 1])=t){a2:ls}(b2:gv a2 (fun z:E2=>(√(aO (1/4)-(U z)^2))⁻¹•z) {z:E2|(U z)^2≤6/5})(k:N)[K k](j:A k)(f:ad k->R)(hf:bR (M3) M1 1 f): ∫⁻a in iQ,∫⁻b in iQ,L ((f (b4 k j T ((√(aO (1/4))/U (a0 (a,b)))•a0 (a,b))) - f (b4 k j F ((√(aO (1/4))/U (a0 (a,b)))•a0 (a,b))))^2) ≤L ((a2:R)^2*Lm^2*(O k)⁻¹ *∫q in bc j,a8 f q^2∂rM):=by
 have:=e6 k;have dm:=eP k;let o:R:=aO (1/4);let ar:R:=√o;let a3:R × R->R:=fun τ=>ar/U (a0 τ);let e:R × R->E2:=fun p=>t2 ![p.1,p.2];let x:E2->E2:=fun t=>e (a3 (t 0,t 1)*t 0,a3 (t 0,t 1)*t 1);let df:E2->E2:=fun z=>(√(o-(U z)^2))⁻¹•z;let Sin2:a9 E2:={t:E2|t 0∈iQ/\t 1∈iQ};let d:a9 E2:={z:E2|(U z)^2≤6/5};let Kwst:a9 E:={u:E | |u 2|≤1/4/\aC 2 u≤6/5};have c:Kwst⊆bP 2:=fun u hu=>⟨by linarith[hu.1],aW hu.2 (bF (by norm_num) (fN (by linarith[hu.1])))⟩;have h:aM Kwst:=pS;set GW:R:=∫q in bc j,a8 f q^2∂rM;have d1:∀u∈Kwst,U (C R (eA 2 T) u)≤Lm:=b1;let gw:E->R:=fun u=>f (az j 2 T u);have s:∀u∈bP 2,cw R 1 gw u:=fun u hu=>((hf _).comp u ((dt (b7 o0 j 2 T) hu).of_le (by simp))).contDiffAt;let bi:E->R:=Kwst.indicator fun u=>(U (C R gw u))^2;have c0:aj bi:=eN h (fun u hu=>(((s u (c hu)).continuousAt_fderiv cG).norm.pow 2).continuousWithinAt);have r:=tA k j l m;have d3:∀z∈d,_:=tI k j f hf;let H2:E2->V:=fun z=>∫⁻w in Y (-1/4:R) (1/4),L (bi (B (z 0) (z 1) w));have d2:aE (fun p:E2 × R=>p.1 0):=(ba 2 (fun _:F2=>R) 0).comp cj;have cV:aE (fun p:E2 × R=>p.1 1):=(ba 2 (fun _:F2=>R) 1).comp cj;have d0:aE (fun p:E2 × R=>B (p.1 0) (p.1 1) p.2):=cT.comp ((d2.prodMk cV).prodMk d6);have bf:aj H2:=w9 (wb (c0.comp d0.measurable));have b0:aM Sin2:=((ap.preimage (ba 2 (fun _:F2=>R) 0).measurable).inter (ap.preimage (ba 2 (fun _:F2=>R) 1).measurable));have ab:aA x Sin2:=tK ar;have cn:=tG ab g v b2 bf;have y:∫⁻z in d,H2 z≤∫⁻u in Kwst,L ((U (C R gw u))^2):=tJ h (fun u hu=>(((s u (c hu)).continuousAt_fderiv cG).norm.pow 2).continuousWithinAt) d;have a1:=tH c3 n i d1 k j f hf
 calc
  _≤∫⁻a in iQ,∫⁻b in iQ,H2 (x (e (a,b))):=e9 ap fun a h1=>e9 ap fun b h2=>by
   rw[<-r T a h1 b h2,<-r F a h1 b h2];have hz:x (e (a,b))∈d:=g (⟨h1,h2⟩:e (a,b)∈Sin2);have c1:=d3 (x (e (a,b))) hz;dsimp only[gw,a7,x,e,H2,a3,ar,o,bi,Kwst] at c1 ⊢;simpa only[bV,PiLp.toLp_apply,fm,fw,vC,if_true,eQ,if_false,bM,ko,neg_div] using c1
  _=∫⁻t in Sin2,H2 (x t):=cn
  _≤(a2:V)^2*∫⁻z in d,H2 z:=nG 2 b0 ab g v b2 bf
  _≤L ((a2:R)^2)*L (Lm^2*(O k)⁻¹*GW):=by
   rw[iu (vQ a2),ml];exact dh (y.trans a1) _
  _=L ((a2:R)^2*Lm^2*(O k)⁻¹*GW):=by
   rw[<-aQ (by positivity)];congr 1;ring
lemma sN: ∃a1:R,1≤a1/\∀(k:N) [K k](j:A k) (f:ad k->R),bR (M3) M1 1 f → ∫⁻d in iQ,∫⁻e in iQ,L ((f (D k T (J j+(2*O k)•a0 (d,e))) - f (D k F (J j+(2*O k)•a0 (d,e))))^2) ≤L (a1*(O k)⁻¹*∫q in bc j,a8 f q^2∂rM):=by
 set o:R:=aO (1/4);have g:o∈aw (3/2:R) 2:=by
  have hm:=eO (by norm_num : |(1/4:R)| < 1);have hC:=fN (by norm_num : |(1/4:R)| < 1);have hP:o≠3/2:=fun hK=>by
   have hb:aP o=(1-(1/4:R)^2)/2:=ja (ij (by norm_num));rw[hK,jQ] at hb;norm_num at hb
  exact⟨dr hC hP.symm,hm.2⟩
 set d1:R:=√o;have ab:d1^2=o:=b5 (by linarith[g.1]);have h3:0<d1:=fU.mpr (by linarith[g.1]);let Krad:a9 E:={y:E|(o+3/2)/2≤(U y)^2/\(U y)^2≤9};have b2:Krad⊆du:=fun y hy=>⟨by linarith[g.1,hy.1],bu (by linarith[hy.2]) (by norm_num)⟩;have hd:aM Krad:=((cb P (bs.pow 2)).inter (cb (bs.pow 2) P)).measurableSet;have bi:eG Krad:=(gD (0:E) 3).of_isClosed_subset ((cb P (bs.pow 2)).inter (cb (bs.pow 2) P)) fun y hy=>by rw[gZ,g4];exact cq (show (U y)^2≤3^2 by linarith[hy.2]) (by norm_num)
 let Kwst:a9 E:={u:E | |u 2|≤1/4/\aC 2 u≤6/5};have bf:Kwst⊆bP 2:=fun u hu=>⟨by linarith[hu.1],aW hu.2 (by linarith[fN (show |u 2| < 1 by linarith[hu.1])])⟩;have h9:aM Kwst:=((cb (iI.comp (ba 2 _ 2)) P).inter (cb (ka _ fun l _=>(ba 2 _ l).pow 2) P)).measurableSet;have a2:eG Kwst:=(gD (0:E) 2).of_isClosed_subset ((cb (iI.comp (ba 2 _ 2)) P).inter (cb (ka _ fun l _=>(ba 2 _ l).pow 2) P)) fun u hu=>by
  rw[gZ,g4];refine cq ?_ (by norm_num);have ho:aC 2 u=u 0^2+u 1^2:=by
   simp[aC,jh (bQ (2:S)),cR]
  have i2:u 2^2≤1/16:=by rw[<-ak];nlinarith[hu.1,bX (u 2)]
  rw[bA];linarith[hu.2]
 have b0:fZ R Kwst:=fun u hu v hv a b ha hb h'=>⟨(oP _ _).trans (by
  have h1 : |(a•u) 2| = a * |u 2|:=by rw[dz,bo,cS,dP ha]
  have h2 : |(b•v) 2| = b * |v 2|:=by rw[dz,bo,cS,dP hb]
  change |(a•u) 2| + |(b•v) 2|≤1/4;rw[h1,h2];nlinarith[hu.1,hv.1]),
  by
   calc
    aC 2 (a•u+b•v)≤a*aC 2 u+b*aC 2 v:=by
     simp only[aC,eg,<-gO];refine d4 fun l _=>?_;simp only[dd,dz,bo];have hR:b=1-a:=by linarith
     subst hR;nlinarith[aa (u l-v l),aI ha hb]
    _≤a*(6/5)+b*(6/5):=cx (au hu.2 ha) (au hv.2 hb)
    _=6/5:=by linarith⟩
 have d0:∀s:aq,∃ar:R,1≤ar/\∀y∈Krad,U (C R (e5 s) y)≤ar:=fun s=>by
  obtain⟨ar,hM⟩:=wa bi fun y hy=>((((lR s).contDiffAt (wc jI (b2 hy))).of_le (k6.mpr fD)).continuousAt_fderiv cG).norm.continuousWithinAt;exact⟨max 1 ar,cJ _ _,fun y hy=>(jv (hM y hy)).trans (cE _ _)⟩
 obtain⟨hL,hV,gP⟩:=d0 T;obtain⟨hE,hZ,h6⟩:=d0 F;obtain⟨Mw,hQ⟩:=wa a2 fun u hu=>((((lS 2 T).contDiffAt (wc (gH 2) (bf hu))).of_le (k6.mpr fD)).continuousAt_fderiv cG).norm.continuousWithinAt;let Lm:R:=max (max hL hE) (max 1 Mw);have g0:1≤Lm:=b3 (cJ _ _) (cE _ _);let c0:R × R->E2:=fun p=>t2 ![p.1,p.2];let i:R × R->R:=fun τ=>d1/U (a0 τ);let a3:E2->E2:=fun t=>c0 (i (t 0,t 1)*t 0,i (t 0,t 1)*t 1);let hx:E2->E2:=fun z=>(√(o-(U z)^2))⁻¹•z;let Sin2:a9 E2:={t:E2|t 0∈iQ/\t 1∈iQ};let h4:a9 E2:={z:E2|(U z)^2≤6/5};have n:=tE g;have f3:hH a3 Sin2 h4:=fun t ht=>by
  change (U (a3 t))^2≤6/5;rw[bC,b5 fY,kS];have hb:=(n (t 0) ht.1 (t 1) ht.2).2.2;simp only[a3,c0,bV,fm,fw,an,ak];exact hb
 have f':∀t∈Sin2,hx (a3 t)=t:=fun t ht=>by
  have d3:(U (a3 t))^2=i (t 0,t 1)^2*(t 0^2+t 1^2):=by
   rw[bC,b5 fY,kS];simp only[a3,c0,bV,fm,fw,an,ak];ring
  have hh:(U (a0 (t 0,t 1)))^2=t 0^2+t 1^2+1:=by
   rw[bA];simp[a0,B]
  have gf:0<(U (a0 (t 0,t 1)))^2:=by rw[hh];positivity
  have hs:o-(U (a3 t))^2=i (t 0,t 1)^2:=by
   rw[d3];simp only[i,ly,ab,hh];field_simp;ring
  have gw:0 < i (t 0,t 1):=bF (by norm_num) (n (t 0) ht.1 (t 1) ht.2).1;ext l;change (√(o-(U (a3 t))^2))⁻¹*(a3 t) l=t l;rw[hs,iD gw.le]
  fin_cases l<;>simp[a3,c0,kf gw.ne']
 have c3:=sS g.1;obtain⟨cn,hj⟩:=c3;let a1:R:=max 1 ((30+3*((cn:R)^2))*Lm^2);refine⟨a1,cJ _ _,fun k hk j f hf=>?_⟩;have:=e6 k;have hB:=eP k;set GW:R:=∫q in bc j,a8 f q^2∂rM;have gK:ah (fun q=>a8 f q^2) (bc j) (rM):=(fg ((d7 hf).pow 2)).integrableOn;have hw:L GW=∫⁻q in bc j,L (a8 f q^2)∂rM:=cP gK (aY)
 have b1:∀s:aq, ∫⁻d in iQ,∫⁻e in iQ,L ((f (D k s (J j+(2*O k)•a0 (d,e))) - f (b4 k j s (i (d,e)•a0 (d,e))))^2) ≤L (5*Lm^2*(O k)⁻¹*GW):=tB g g0 (fun s y hy=>by
  cases s
  . exact (h6 y hy).trans ((cE _ _).trans (cJ _ _))
  . exact (gP y hy).trans ((cJ _ _).trans (cJ _ _)))
  n k j f hf
 have df:=tC g0 a2 b0 (fun u hu=>(aJ (bn (C R (eA 2 T) u))▸hQ u hu).trans ((cE _ _).trans (cE _ _))) g n f3 f' hj k j f hf;have f1:0≤GW:=iY;let F1:R->R->V:=fun d e=>L ((f (D k T (J j+(2*O k)•a0 (d,e))) - f (b4 k j T (i (d,e)•a0 (d,e))))^2);let F2:R->R->V:=fun d e=>L ((f (b4 k j T (i (d,e)•a0 (d,e))) - f (b4 k j F (i (d,e)•a0 (d,e))))^2);let F3:R->R->V:=fun d e=>L ((f (b4 k j F (i (d,e)•a0 (d,e))) - f (D k F (J j+(2*O k)•a0 (d,e))))^2);have h7:aE (fun p:R × R=>i p):=P.div (cT.comp (bI.prodMk P)).norm fun p=>nb.mpr fun h0=>by have:(a0 p) 2=1:=rfl;rw[h0] at this;simp at this
 have m:∀s:aq,aA (fun p:R × R=>f (b4 k j s (i p•a0 p))) (iQ×ˢiQ):=fun s p hp=>by
  have hF:=n p.1 hp.1 p.2 hp.2;have f2:i p•a0 p∈du:=by
   have gf:0<(U (a0 p))^2:=by
    rw[bA];simp only[a0,B,bV,fm,fw,gp];positivity
   have d3:(U (i p•a0 p))^2=o:=by
    rw[aT,aJ (by linarith[hF.1]),aV];simp[i,ly,ab,fC _ gf.ne']
   exact⟨by linarith[g.1],bu (by linarith[g.2]) (by norm_num)⟩
  have hg:aE a0:=cT.comp (bI.prodMk P);have hN:aE (fun q:R × R=>J j+O k•(i q•a0 q)):=P.add ((h7.smul hg).const_smul (O k));have hT:dl (fun w:E=>f (aD ((al (o0 (k:=k)) (J j) s).c.symm w))) (J j+O k•(i p•a0 p)):=hf.continuous.continuousAt.comp (dt (al (o0 (k:=k)) (J j) s) (e4 o0 j f2).1).continuousAt;exact (hT.comp_of_eq hN.continuousAt rfl).continuousWithinAt
 have x:∀s:aq,aA (fun p:R × R=>f (D k s (J j+(2*O k)•a0 p))) (iQ×ˢiQ):=fun s p hp=>by
  have c1:∀q:R × R,q.1∈iQ->q.2∈iQ → 2≤(U ((2:R)•a0 q))^2/\U ((2:R)•a0 q)<4:=fun q h1 h2=>by
   have d3:(U ((2:R)•a0 q))^2=4*(q.1^2+q.2^2+1):=by
    rw[aT,aJ (by norm_num:(0:R)≤2),aV,bA];simp only[a0,kE,kC,kD];ring
   exact⟨by rw[d3];nlinarith[h1.1,h2.1],bu (by rw[d3];nlinarith[h1.1,h1.2,h2.1,h2.2]) (by norm_num)⟩
  have f2:(2:R)•a0 p∈du:=⟨by linarith[(c1 p hp.1 hp.2).1],(c1 p hp.1 hp.2).2⟩;have he:dl (fun w:E=>f (aD ((al (o0 (k:=k)) (J j) s).c.symm w))) (J j+O k•((2:R)•a0 p)):=hf.continuous.continuousAt.comp (dt (al (o0 (k:=k)) (J j) s) (e4 o0 j f2).1).continuousAt;have hl:aE (fun q:R × R=>J j+O k•((2:R)•a0 q)):=P.add (((cT.comp (bI.prodMk P):aE a0).const_smul (2:R)).const_smul (O k))
  refine ((he.comp_of_eq hl.continuousAt rfl).continuousWithinAt).congr (fun q hq=>by
   have h:=jF j s (c1 q hq.1 hq.2).1 (c1 q hq.1 hq.2).2;dsimp only[b4] at h
   rw[show (2*O k)•a0 q=O k•((2:R)•a0 q) by
    rw[nh,eK]]
   exact ao f h.symm) (by
   have h:=jF j s (c1 p hp.1 hp.2).1 (c1 p hp.1 hp.2).2;dsimp only[b4] at h
   rw[show (2*O k)•a0 p=O k•((2:R)•a0 p) by
    rw[nh,eK]]
   exact ao f h.symm)
 have dn:∀d∈iQ,eF (fun e=>L 3*F1 d e) (vR (Y (1/2) (3/4))):=fun d h1=>((((x T).sub (m T)).pow 2).comp (gN d).continuousOn (fun e h2=>⟨h1,h2⟩)
  |>.aestronglyMeasurable ap).aemeasurable.ennreal_ofReal.const_mul _
 have hi:∀d∈iQ,eF (fun e=>L 3*F2 d e) (vR (Y (1/2) (3/4))):=fun d h1=>((((m T).sub (m F)).pow 2).comp (gN d).continuousOn (fun e h2=>⟨h1,h2⟩)
  |>.aestronglyMeasurable ap).aemeasurable.ennreal_ofReal.const_mul _
 have hU:∀d∈iQ,eF (fun e=>L 3*F3 d e) (vR (Y (1/2) (3/4))):=fun d h1=>((((m F).sub (x F)).pow 2).comp (gN d).continuousOn (fun e h2=>⟨h1,h2⟩)
  |>.aestronglyMeasurable ap).aemeasurable.ennreal_ofReal.const_mul _
 have d2:∀(Fc:R × R->R),aA Fc (iQ×ˢiQ) → eF (fun d=>L 3 *∫⁻e in iQ,L (Fc (d,e)^2)) (vR (Y (1/2) (3/4))):=fun Fc hz=>by
  let r:=iQ×ˢiQ;have hS:aM r:=ap.prod ap;have hm:aj (r.piecewise (fun p=>Fc p^2) fun _=>0):=jf (hz.pow 2) cD hS
  refine (((wb hm).lintegral_prod_right').const_mul _).aemeasurable.congr ((dE ap).mpr (be _ fun d h1=>ao _ (dc ap fun e h2=>by
   rw[iG _ _ _ (show (d,e)∈r from⟨h1,h2⟩)])))
 calc
  _≤∫⁻d in iQ,(L 3*(∫⁻e in iQ,F1 d e) +L 3*(∫⁻e in iQ,F2 d e) +L 3*(∫⁻e in iQ,F3 d e)):=by
   refine e9 ap fun d h1=>?_
   calc
    _≤∫⁻e in iQ,(L 3*F1 d e+L 3*F2 d e+L 3*F3 d e):=e9 ap fun e _=>by
     dsimp only[F1,F2,F3];simp only[<-aQ (by norm_num:(0:R)≤3)];rw[<-e7 (by positivity) (by positivity),<-e7 (by positivity) (by positivity)]
     exact bB (by
      set a:=f (D k T (J j+(2*O k)•a0 (d,e))) - f (b4 k j T (i (d,e)•a0 (d,e)));set b:=f (b4 k j T (i (d,e)•a0 (d,e))) - f (b4 k j F (i (d,e)•a0 (d,e)));set c:=f (b4 k j F (i (d,e)•a0 (d,e))) - f (D k F (J j+(2*O k)•a0 (d,e)));have:f (D k T (J j+(2*O k)•a0 (d,e))) - f (D k F (J j+(2*O k)•a0 (d,e)))=a+b+c:=by ring
      rw[this];nlinarith[aa (a-b),aa (a-c),aa (b-c)])
    _=_:=by
     have e1:=jW ((dn d h1).add (hi d h1)) (fun e=>L 3*F3 d e);have e2:=jW (dn d h1) (fun e=>L 3*F2 d e);dsimp only[jn] at e1 e2
     rw[e1,e2,fn _ (by
      have:=dn d h1;exact ((((x T).sub (m T)).pow 2).comp (gN d).continuousOn (fun e h2=>⟨h1,h2⟩)
       |>.aestronglyMeasurable ap).aemeasurable.ennreal_ofReal),
      fn (f:=F2 d) _ ((((m T).sub (m F)).pow 2).comp (gN d).continuousOn (fun e h2=>⟨h1,h2⟩)
       |>.aestronglyMeasurable ap).aemeasurable.ennreal_ofReal,
      fn (f:=F3 d) _ ((((m F).sub (x F)).pow 2).comp (gN d).continuousOn (fun e h2=>⟨h1,h2⟩)
       |>.aestronglyMeasurable ap).aemeasurable.ennreal_ofReal]
  _≤L 3*L (5*Lm^2*(O k)⁻¹*GW) +L 3*L ((cn:R)^2*Lm^2*(O k)⁻¹*GW) +L 3*L (5*Lm^2*(O k)⁻¹*GW):=by
   have hn:=d2 (fun p=>f (D k T (J j+(2*O k)•a0 p))-f (b4 k j T (i p•a0 p))) ((x T).sub (m T));have hA:=d2 (fun p=>f (b4 k j T (i p•a0 p))-f (b4 k j F (i p•a0 p))) ((m T).sub (m F));have i1:=d2 (fun p=>f (b4 k j F (i p•a0 p))-f (D k F (J j+(2*O k)•a0 p))) ((m F).sub (x F));have dm:=jW (μ:=vR (iQ)) (hn.add hA) (fun d=>L 3*∫⁻e in iQ,F3 d e);have dp:=jW (μ:=vR (iQ)) hn (fun d=>L 3*∫⁻e in iQ,F2 d e);dsimp only[jn] at dm dp;rw[dm,dp];refine cx (cx ?_ ?_) ?_
   ·rw[fn _ (by
     let r:=iQ×ˢiQ
     exact ((wb (jf (((x T).sub (m T)).pow 2) cD (ap.prod ap))).lintegral_prod_right').aemeasurable.congr ((dE ap).mpr (be _ fun d h1=>dc ap fun e h2=>by
      exact ao L (iG r _ (fun _=>0) ⟨h1,h2⟩))))]
    exact dh (b1 T) _
   ·rw[fn _ (by
     let r:=iQ×ˢiQ
     exact ((wb (jf (((m T).sub (m F)).pow 2) cD (ap.prod ap))).lintegral_prod_right').aemeasurable.congr ((dE ap).mpr (be _ fun d h1=>dc ap fun e h2=>by
      exact ao L (iG r _ (fun _=>0) ⟨h1,h2⟩))))]
    exact dh df _
   ·rw[fn _ (by
     let r:=iQ×ˢiQ
     exact ((wb (jf (((m F).sub (x F)).pow 2) cD (ap.prod ap))).lintegral_prod_right').aemeasurable.congr ((dE ap).mpr (be _ fun d h1=>dc ap fun e h2=>by
      exact ao L (iG r _ (fun _=>0) ⟨h1,h2⟩))))]
    have cV:∀d e,F3 d e=L ((f (D k F (J j+(2*O k)•a0 (d,e))) - f (b4 k j F (i (d,e)•a0 (d,e))))^2):=fun _ _=>by dsimp[F3];congr 1;ring
    simp_rw[cV];exact dh (b1 F) _
  _≤L (a1*(O k)⁻¹*GW):=by
   have h8:0≤3*(5*Lm^2*(O k)⁻¹*GW):=aI (by norm_num) (aI (by positivity) f1);have hr:0≤3*((cn:R)^2*Lm^2*(O k)⁻¹*GW):=aI (by norm_num) (aI (by positivity) f1);simp only[<-aQ (by norm_num:(0:R)≤3)];rw[<-e7 h8 hr,<-e7 (fb h8 hr) h8];refine bB ?_;have hc:(30+3*(cn:R)^2)*Lm^2≤a1:=cE _ _;have:3*(5*Lm^2*(O k)⁻¹*GW)+3*((cn:R)^2*Lm^2*(O k)⁻¹*GW) +3*(5*Lm^2*(O k)⁻¹*GW) =((30+3*(cn:R)^2)*Lm^2)*((O k)⁻¹*GW):=by ring
   rw[this,show a1*(O k)⁻¹*GW=a1*((O k)⁻¹*GW) by ring];exact c8 hc (aI (bY.mpr hB.le) f1)
lemma sH{k:N}(j:A k)(x y:E): √(G j (X x))≤√(G j (X y))+U (x-y):=by
 have g:∀i:S,af (x i:a6) (J j i:a6) ≤af (y i:a6) (J j i:a6) + |x i-y i|:=fun i=>(jt (x i:a6) (y i:a6) _).trans ((hY _ _).trans_le (iH (jC _ _) _));refine cq ?_ (by positivity);have b:0≤G j (X y):=fY;have l:G j (X x)≤G j (X y)+(U (x-y))^2 +2*∑i:S,af (y i:a6) (J j i:a6) * |x i-y i|:=by
  have a:G j (X x) ≤∑i:S,(af (y i:a6) (J j i:a6) + |x i-y i|)^2:=d4 fun i _=>aK fr (g i) 2;rw[bA];simp only[G,X,cR,dZ] at a ⊢;nlinarith[ak (x 0-y 0),ak (x 1-y 1),ak (x 2-y 2)]
 have e:(∑i:S,af (y i:a6) (J j i:a6) * |x i-y i|)^2 ≤G j (X y)*(U (x-y))^2:=by
  have h:=vm (ci:cs (S)) (fun i=>af (y i:a6) (J j i:a6)) (fun i=>|x i-y i|);have c:(U (x-y))^2=∑i:S,(x i-y i)^2:=by rw[bA,cR];simp
  rw[G,c];simpa only[X,ak] using h
 have f:∑i:S,af (y i:a6) (J j i:a6) * |x i-y i| ≤ √(G j (X y))*U (x-y):=cq (by rw[aV,b5 b];exact e) (by positivity);have d:0≤G j (X x):=fY;rw[add_sq,b5 d,b5 b];linarith
lemma q8(p:ff){a:R}(hR:0<a): M {x∈a5|∀i:S,af (x i:a6) (p i)≤a} ≤L ((6*a)^3):=by
 have l:∀q:a6,vM {t∈Y (0:R) 1|af (t:a6) q≤a} ≤L (6*a):=fun q=>by
  by_cases v:1/2≤a
  ·calc
    M {t∈Y (0:R) 1|af (t:a6) q≤a} ≤ M (Y (0:R) 1):=bH fun _ h=>h.1
    _=L 1:=by simp[f9]
    _≤L (6*a):=bB (by linarith)
  ·obtain⟨e,k⟩:=fz q
   set b:R:=go e;have g:(b:a6)=q:=((d8 b e).mpr ⟨-⌊e⌋,by simp only[b,go];push_cast;ring⟩).trans k;have d:0≤b/\b<1:=⟨l2 _,l1 _⟩;have r:{t∈Y (0:R) 1|af (t:a6) q≤a} ⊆⋃ n∈({-1,0,1}:cs Z),Y (b+(n:R)-a) (b+(n:R)+a):=by
    rintro t ⟨w,z⟩;set n:Z:=ch (t-b);have j : |t-(b+(n:R))|≤1/2:=by
     rw[show t-(b+(n:R))=t-b-(n:R) by ring];exact fa (t-b)
    have s:((b+(n:R):R):a6)=q:=((d8 _ b).mpr ⟨n,by
    ring⟩).trans g;rw[<-s,cU j] at z;have y:=bS.mp z;have a2:(-2:Z)<n:=by exact_mod_cast (show (-2:R)<n by linarith[w.1,d.2])
    have a1:n<(2:Z):=by exact_mod_cast (show (n:R)<2 by linarith[w.2,d.1])
    have m:n∈({-1,0,1}:cs Z):=by
     simp only[kV,v9];omega
    exact gs.mpr ⟨n,m,by linarith,by linarith⟩
   calc
    M {t∈Y (0:R) 1|af (t:a6) q≤a} ≤ ∑n∈({-1,0,1}:cs Z),M (Y (b+(n:R)-a) (b+(n:R)+a)):=(bH r).trans (ox _ _)
    _=∑_n∈({-1,0,1}:cs Z),L (2*a):=cC rfl fun n _=>by rw[f9];congr 1;ring
    _=L (6*a):=by
     simp only[gl,ia];have s:({-1,0,1}:cs Z).card=3:=by norm_num
     rw[s,show ((3:N):V)=L 3 by norm_num,<-aQ (by norm_num)];congr 1;ring
 set c:a9 E:={x∈a5|∀i:S,af (x i:a6) (p i)≤a};have u:aM c:=by
  have:c=a5∩⋂ i:S,{x:E|af (x i:a6) (p i)≤a}:=by ext x;simp[c]
  rw[this];exact (bK _ _).inter (jV fun i=>(cb ((continuous_quot_mk.comp (ba 2 _ i)).dist P) P).measurableSet)
 rw[<-(h5 (ι:=S)).map_eq,l5 (h5 (ι:=S)).measurable u];have o:(k5 2:(S->R)->E) ⁻¹' c =(c4:a9 (S)).pi fun i=>{t∈Y (0:R) 1|af (t:a6) (p i)≤a}:=by
  ext f;simp[c,a5,aB,forall_and]
 rw[o,mB,mw,d9]
 calc
  _≤L (6*a)*L (6*a)*L (6*a):=mK (mK (l _) (l _)) (l _)
  _=L ((6*a)^3):=by
   rw[<-aQ (by positivity),<-aQ (by positivity)];congr 1;ring
lemma pQ{k:N}[K k]{q:ad k}(hs:∀j:A k,2*O k^2<G j q.1.1): ∃(s:aq)(a:E),(∀i:S,0≤a i/\a i<1)/\X a=q.1.1/\D k s a=q:=by
 have f:=eP k
 choose rf hrf using fun i:S=>fz (q.1.1 i)
 let a:E:=tL fun i=>go (rf i);have b:X a=q.1.1:=funext fun i=>((d8 (go (rf i)) (rf i)).mpr ⟨-⌊rf i⌋,by
 rw[go];push_cast;ring⟩).trans (hrf i);have g:b9 k q.1.1=0:=cH fun j _=>cd ((ce (ae f)).mpr (hs j).le);have e:=q.2;simp only[Fk,g,dR,dU] at e;have c:∀j:A k,2*O k^2≤G j (X a):=fun j=>b.symm▸(hs j).le;rcases lM.mp (show q.1.2^2=O k^2 by linarith) with d|d
 . exact⟨T,a,fun i=>⟨l2 _,l1 _⟩,b,Subtype.ext (by simp only[D,bh c,a7,↓reduceIte,bM];exact Prod.ext b d.symm)⟩
 . exact⟨F,a,fun i=>⟨l2 _,l1 _⟩,b,Subtype.ext (by simp only[D,bh c,a7,eQ,↓reduceIte,ko];exact Prod.ext b d.symm)⟩
lemma pE{k:N}[K k]{q:ad k}(ab:∀j:A k,9*O k^2<G j q.1.1){l:R}(f:0 < l)(cV:l≤O k/4): L (l^3) ≤ rM (dN q (L l))/\rM (dN q (L l))≤L (8*l^3):=by
 have z:=eP k;have d3:=f6 (o0 (k:=k));obtain⟨s,c,_,d1,b2⟩:=pQ (fun j=>dJ (by nlinarith[ae z]) (ab j));set e:a9 E:=bw c l;have g:∀u∈e,∀j:A k,2*O k^2<G j (X u):=fun u o j=>by
  have dm:U (u-c)<O k/4:=bF (by simpa[e,dy,bJ] using o) cV;have bf:=sH j c u;rw[lI] at bf;have h3:3*O k < √(G j (X c)):=by
   rw[d1,<-iD (by positivity:0≤3*O k)];exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith[ab j])
  have n:2*O k < √(G j (X u)):=by linarith
  have c0:=eY n (by positivity) (by norm_num:2≠0);rw[b5 (show 0≤G j (X u) from fY)] at c0;nlinarith[ae z]
 have t:∀u∈e,∀v∈e,br (D k s u) (D k s v)=br u v:=lU s (oV c l) (fun u o v hv=>by
  have a1:U (u-c) < l:=by simpa[e,dy,bJ] using o
  have d2:U (v-c) < l:=by simpa[e,dy,bJ] using hv
  have:=iR (u-c) (v-c);simp only[nj] at this
  linarith) g
 have c1:D k s '' e=dN q (L l):=by
  ext q';constructor
  ·rintro⟨u,o,rfl⟩
   rw[Metric.mem_eball,<-b2,t u o c (dG f),g7];exact (it f).mpr o
  ·intro a2
   rw[Metric.mem_eball,<-b2] at a2;have w:bv q' (D k s c) < l:=(it f).mp ((j5 _ _).trans_lt a2);have a3:(D k s c).1=(X c,a7 s*O k):=by
    simp only[D,bh (fun j=>(g c (dG f) j).le)];rfl
   have p:∀i:S,∃d:R,((c i+d:R):a6)=q'.1.1 i/\
    |d| = af (q'.1.1 i) (c i:a6):=fun i=>by
    obtain⟨r,hr⟩:=fz (q'.1.1 i-(c i:a6));set d:=r-(ch r:R);have b0 : |d|≤1/2:=fa r;have b1:(d:a6)=q'.1.1 i-(c i:a6):=((d8 d r).mpr ⟨-ch r,by
    simp[d]⟩).trans hr
    exact⟨d,by
     rw[hD,b1,g2],by
     have:=cU (a:=c i+d) (b:=c i) (by simpa using b0)
     rw[hD,b1,g2] at this;simpa using this.symm⟩
   choose df hdf1 hdf2 using p
   let u:E:=tL fun i=>c i+df i;have y:u∈e:=by
    rw[dy,bJ];refine bu ?_ f.le;have h1:(U (u-c))^2≤bv q' (D k s c)^2:=by
     rw[bA,bv,b5 (by positivity),ao ea a3];have m:∑i:S,(u i-c i)^2 =∑i:S,af (q'.1.1 i) (c i:a6)^2:=cC rfl fun i _=>by
      have a1:u i-c i=df i:=by simp[u]
      rw[a1,<-ak,hdf2 i]
     rw[cR] at m;simp only[dZ];rw[m];simp only[X];linarith[aa (q'.1.2-(D k s c).1.2)]
    exact h1.trans_lt (eY w (fv _ _) (by norm_num))
   have x:X u=q'.1.1:=funext hdf1;have d0:b9 k q'.1.1=0:=cH fun j _=>cd ((ce (ae z)).mpr (x▸(g u y j).le));have bi:=q'.2;simp only[Fk,d0,dR,dU] at bi
   have cn : |q'.1.2-a7 s*O k| < l:=bu ((by
    rw[bv,b5 (by positivity),ao fy a3,ak]
    linarith[show 0≤∑i:S,af (q'.1.1 i) ((D k s c).1.1 i)^2 from fY] :
    |q'.1.2-a7 s*O k| ^ 2≤bv q' (D k s c)^2).trans_lt
    (eY w (fv _ _) (by norm_num))) f.le
   have c3:q'.1.2=a7 s*O k:=by
    have ar:=ct.mp cn;rcases lM.mp (show q'.1.2^2=O k^2 by linarith) with h|h <;>cases s<;>simp only[a7,↓reduceIte,eQ,bM,ko] at ar ⊢ <;>linarith
   refine⟨u,y,Subtype.ext ?_⟩;simp only[D,bh (fun j=>(g u y j).le)];exact Prod.ext x c3.symm
 rw[<-c1,nO t Subset.rfl];refine⟨?_,?_⟩
 ·set Qs:=aB (fun i=>c i-l/2) (fun i=>c i+l/2)
  have n:Qs⊆e:=fun u o=>by
   rw[dy,bJ];refine bu ?_ f.le;rw[bA];have b:∀i:S,(u i-c i)^2≤(l/2)^2:=fun i=>by
    rw[<-ak];exact aK (bX _) (bS.mpr ⟨by linarith[(o i).1],by linarith[(o i).2]⟩) 2
   simp only[dZ];nlinarith[b 0,b 1,b 2,ae f]
  refine le_of_eq_of_le ?_ (bH n);rw[cf (fun _=>by linarith),d9];congr 1;simp only[lv];ring
 ·set Qb:=aB (fun i=>c i-l) (fun i=>c i+l)
  have n:e⊆Qb:=fun u o i=>by
   have : |u i-c i| ≤ l:=(an _▸de (u-c) i).trans (by simpa[e,dy,bJ] using o.le);have h:=bS.mp this;exact⟨by linarith,by linarith⟩
  refine (bH n).trans_eq ?_;rw[cf (fun _=>by linarith),d9];congr 1;simp only[lv];ring
lemma tD{k:N}[K k](j:A k): br (D k T (J j+O k•B 2 0 0)) (D k T (J j+O k•B 3 0 0))=L (O k):=by
 have g:=eP k;have h3:=ef (o0 (k:=k));have b1:=f6 (o0 (k:=k));set d:E:=J j+O k•B 2 0 0;set c:E:=J j+O k•B 3 0 0;have s:∀w∈pj R d c,∀j':A k,2*O k^2<G j' (X w):=by
  rintro _ ⟨a,b,ha,hb,t,rfl⟩ j';set y:E:=B (2*a+3*b) 0 0;have o:a=1-b:=by linarith
  have hw:a•d+b•c=J j+O k•y:=by
   ext i;fin_cases i
   . change a*(J j 0+O k*2)+b*(J j 0+O k*3)=J j 0+O k*(2*a+3*b);rw[o];ring
   . change a*(J j 1+O k*0)+b*(J j 1+O k*0)=J j 1+O k*0;rw[o];ring
   . change a*(J j 2+O k*0)+b*(J j 2+O k*0)=J j 2+O k*0;rw[o];ring
  rw[hw];have r:(U y)^2=(2*a+3*b)^2:=by rw[bA];simp[y,B]
  have b2:4≤(U y)^2/\(U y)^2≤9:=⟨by rw[r];nlinarith,by
  rw[r];nlinarith⟩;have hd:=er o0 j y (bu (show (U y)^2<10^2 by linarith) (by norm_num))
  by_cases q:j'=j
  . subst q;rw[hd];nlinarith[ae g]
  ·have a2:G j (X (J j+O k•y))<(1/(3*(k:R)))^2:=aW (show _≤(3*O k)^2 by rw[hd];nlinarith[ae g]) (eY h3 (by positivity) (by norm_num))
   exact bF (show 2*O k^2<(3*O k)^2 by nlinarith[ae g]) ((aK (by positivity) h3.le 2).trans (f4 o0 (Ne.symm q) _ a2))
 have l:U (d-c)=O k:=by
  have h:d-c=(-O k)•B 1 0 0:=by ext i;fin_cases i<;>(simp[d,c,B];try ring)
  have ar:U (B 1 0 0)=1:=(eZ (bn _) bN).mp (by rw[bA];simp[B]);rw[h,aT,an,k8,bx g,ar,cz]
 have p:∀u∈pj R d c,∀v∈pj R d c,U (u-v)<1/4:=by
  rintro _ ⟨n,f,b0,a1,z,rfl⟩ _ ⟨m,e,ab,a3,x,rfl⟩;have h:(n•d+f•c)-(m•d+e•c)=(e-f)•(d-c):=by
   have e1:n=1-f:=by linarith
   have e2:m=1-e:=by linarith
   rw[e1,e2];ext i;simp only[dZ,dd,dz,bo];ring
  rw[h,aT,an,l];have t : |e-f|≤1:=bS.mpr ⟨by linarith,by linarith⟩;exact aW (lG g.le t) (by linarith)
 rw[lU T (convex_segment d c) p s d (left_mem_segment R d c) c (right_mem_segment R d c),g7,bJ,l]
lemma ug{b m g:R}(hc:1≤b)(dm:0 < m)(hh:1≤g)(d0:∀(k:N) [K k](j:A k),rM (bG j)≤L (b*O k^3))(gw:∀(k:N) [K k](j:A k),∀q∈bG j,∀ ρ:R,0<ρ->ρ ≤ m → rM (dN q (L (O k*ρ))) ≤L ((2*g*O k*ρ)^3)){k:N}[K k](x:ad k){r:R}(a1:0 < r)(hf:r<1): rM (dN x (L r)) ≤L (max (432+b*(6*(1+3/min m (1/4)))^3) (max ((2*g)^3) 8)*r^3):=by
 have e2:=eP k;have n:(0:R)<k:=kP;set e:R:=min m (1/4);have ab:0<e:=lE dm (by norm_num);set d:R:=1+3/e;set f1:R:=max (432+b*(6*d)^3) (max ((2*g)^3) 8)
 by_cases dn:e*O k ≤ r
 ·set a:=dN x (L r)
  have v:∀s:aq,rM (a∩D k s '' ai k) ≤L (216*r^3):=fun s=>by
   have f':a∩D k s '' ai k =D k s '' (ai k∩D k s ⁻¹' a):=by
    ext q;exact⟨by rintro⟨hB,y,w,rfl⟩;exact⟨y,⟨w,hB⟩,rfl⟩,by rintro⟨y,⟨w,hB⟩,rfl⟩;exact⟨hB,y,w,rfl⟩⟩
   have hm:aM (ai k∩D k s ⁻¹' a):=((eL k s).isOpen_inter_preimage (dv k) Metric.isOpen_eball).measurableSet;have h4:rM (D k s '' (ai k∩D k s ⁻¹' a)) =M (ai k∩D k s ⁻¹' a):=by
    have h1:=ao (fun μ:bD (ad k)=>μ (D k s '' (ai k∩D k s ⁻¹' a))) (iZ k s);simp only[jk (i' k s hm hI),oH.mpr (mH hI)] at h1;rw[<-h1,gR ((eL k s).aemeasurable (dv k).measurableSet) (i' k s hm hI),jj (dv k).measurableSet];congr 1;ext y;constructor
    ·rintro⟨⟨z,hz,he⟩,w⟩
     exact (m0 k s hz.1 w he)▸hz
    . intro w;exact⟨ew _ w,w.1⟩
   have a2:ai k∩D k s ⁻¹' a ⊆{y∈a5|∀i:S,af (y i:a6) (x.1.1 i) ≤ r}:=by
    rintro y ⟨w,gP⟩;refine⟨fun i=>bl (w.1 i),fun i=>?_⟩;have e1:br (D k s y) x<L r:=gP;have ht:bv (D k s y) x < r:=(it a1).mp ((j5 _ _).trans_lt e1);have h7:(D k s y).1.1=X y:=by
     have hb:∀j:A k,2*O k^2≤G j (X y):=fun j=>(w.2 j).le;unfold D;rw[bh hb];rfl
    refine cq ?_ a1.le
    calc
     af (y i:a6) (x.1.1 i)^2 = af ((D k s y).1.1 i) (x.1.1 i)^2:=by rw[h7];rfl
     _≤bv (D k s y) x^2:=by
      rw[bv,b5 (by positivity)];linarith[eC (f:=fun l:S=>af ((D k s y).1.1 l) (x.1.1 l)^2) (fun _ _=>aa _) (bQ i),aa ((D k s y).1.2-x.1.2)]
     _ ≤ r^2:=aK (fv _ _) ht.le 2
   rw[f',h4];refine (bH a2).trans ((q8 x.1.1 a1).trans_eq ?_);congr 1;ring
  set c:cs (A k):=ci.filter fun j=>(a∩c6 k j).Nonempty;let t:A k->a9 E:=fun j=>aB (J j) (fun i=>J j i+O k);have h8:(c.card:R)*O k^3≤(6*d)^3*r^3:=by
   have b1:O k<1/(k:R):=aW (cW (o0 (k:=k))) (ib n (by linarith));have a2:(⋃ j∈c,t j) ⊆{y∈a5|∀i:S,af (y i:a6) (x.1.1 i)≤d*r}:=by
    intro y w;obtain⟨j,h9,a3⟩:=gs.mp w;obtain⟨q,gK,g0⟩:=(kU.mp h9).2;have ht:bv q x < r:=(it a1).mp ((j5 _ _).trans_lt (Metric.mem_eball.mp gK));refine⟨fun i=>⟨b3 (by simp[J];positivity) (a3 i).1,?_⟩,fun i=>?_⟩
    ·have gf:((j i:N):R)+1≤k:=by exact_mod_cast (j i).isLt
     have ha:J j i≤1-1/(k:R):=by
      change ((j i:N):R)/(k:R)≤1-1/(k:R);rw[kk,<-k9,g6 n];exact gf
     have b1:O k<1/(k:R):=by have:=ef (o0 (k:=k));linarith
     have f2:y i≤J j i+O k:=(a3 i).2;exact f2.trans (show J j i+O k≤1 by linarith[ha,b1])
    ·have d1:af (y i:a6) (J j i:a6)≤O k:=(jC _ _).trans (bS.mpr ⟨by linarith[(a3 i).1],by linarith[(a3 i).2]⟩)
     have d2:af (J j i:a6) (q.1.1 i)≤2*O k:=by
      rw[dist_comm];refine cq ?_ (by positivity);exact (eC (f:=fun l:S=>af (q.1.1 l) (J j l:a6)^2) (fun _ _=>aa _) (bQ i)).trans (by change G j q.1.1≤_;nlinarith[show G j q.1.1≤2*O k^2 from g0])
     have d3:af (q.1.1 i) (x.1.1 i) ≤ r:=cq ((by
      rw[bv,b5 (by positivity)]
      linarith[eC (f:=fun l:S=>af (q.1.1 l) (x.1.1 l)^2) (fun _ _=>aa _) (bQ i),aa (q.1.2-x.1.2)]:_≤bv q x^2).trans
      (aK (fv _ _) ht.le 2)) a1.le
     have hd:O k ≤ r/e:=(ce ab).mpr (by linarith)
     calc
      af (y i:a6) (x.1.1 i) ≤ af (y i:a6) (J j i:a6) +(af (J j i:a6) (q.1.1 i)+af (q.1.1 i) (x.1.1 i)):=(jt _ (J j i:a6) _).trans (iH (jt _ (q.1.1 i) _) _)
      _ ≤ r+3*(r/e):=by linarith
      _=d*r:=by dsimp[d];ring
   have c1:(c:a9 (A k)).PairwiseDisjoint t:=fun p _ o _ bf=>ej.mpr fun y h1 h2=>by
    have:∃i:S,p i≠o i:=by
     by_contra h;push Not at h;exact bf (funext h)
    obtain⟨i,hi⟩:=this;have b2:1/(k:R)≤|J p i-J o i|:=by
     change 1/(k:R)≤|((p i:N):R)/(k:R)-((o i:N):R)/(k:R)|;rw[<-ni,hX,bx n];refine g5 ?_ n.le;have:(1:Z)≤|((p i:N):Z)-((o i:N):Z)|:=iw (lN.mpr fun h=>hi (Fin.ext (by omega)));exact_mod_cast this
    rcases pc (J p i) (J o i) with c3|h6
    . rw[rr (sp.mpr c3)] at b2;linarith[(h1 i).2,(h2 i).1]
    . rw[bx (bZ.mpr h6)] at b2;linarith[(h2 i).2,(h1 i).1]
   have cV:M (⋃ j∈c,t j)=L ((c.card:R)*O k^3):=by
    rw[measure_biUnion_finset c1 (fun _ _=>bK _ _)];have hv:∀j:A k,M (t j)=L (O k^3):=fun j=>by
     dsimp only[t];rw[cf (fun _=>by linarith),d9];congr 1;simp only[c'];ring
    simp_rw[hv];rw[gl,ia,<-jg,<-aQ (fo _)]
   have c3:=cV▸(bH a2).trans (q8 x.1.1 (show 0<d*r by positivity));exact ((gj (by positivity)).mp c3).trans_eq (by ring)
  have b0:∑j:A k,rM (a∩c6 k j) ≤L (b*(6*d)^3*r^3):=by
   have c0:∀j:A k,rM (a∩c6 k j) ≤ if j∈c then L (b*O k^3) else 0:=fun j=>by
    by_cases hj:j∈c
    ·rw[cu hj]
     have ar:a∩c6 k j⊆bG j:=fun q hq=>by
      have hg:G j q.1.1≤2*O k^2:=hq.2
      show G j q.1.1≤9*O k^2;nlinarith[aa (O k)]
     exact (bH ar).trans (d0 k j)
    ·rw[e0 hj]
     have dp:a∩c6 k j=∅:=not_nonempty_iff_eq_empty.mp fun bf=>hj (kU.mpr ⟨bQ j,bf⟩);simp[dp]
   calc
    ∑j:A k,rM (a∩c6 k j) ≤ ∑j:A k,if j∈c then L (b*O k^3) else 0:=d4 fun j _=>c0 j
    _=L (b*((c.card:R)*O k^3)):=by
     rw[vk,vn,gl,ia,<-jg,<-aQ (fo _)];congr 1;ring
    _≤L (b*(6*d)^3*r^3):=bB (by nlinarith)
  set u:=D k T '' ai k∪D k F '' ai k ∪⋃ j:A k,c6 k j;have bi:a⊆(a∩D k T '' ai k) ∪(a∩D k F '' ai k)∪(⋃ j:A k,a∩c6 k j)∪(c4\u):=fun q hq=>by
   by_cases hU:q∈u
   ·refine cI ?_
    rcases hU with (h1|h2)|h3
    . exact cI (cI ⟨hq,h1⟩)
    . exact cI (cp ⟨hq,h2⟩)
    ·obtain⟨j,hj⟩:=c2.mp h3
     exact cp (c2.mpr ⟨j,hq,hj⟩)
   . exact cp ⟨eE q,hU⟩
  calc
   rM a ≤ rM (a∩D k T '' ai k) + rM (a∩D k F '' ai k) +(∑j:A k,rM (a∩c6 k j))+rM (c4\u):=by
    refine (bH bi).trans ((gq _ _).trans (rs ?_ _));exact (gq _ _).trans (cx (gq _ _) (iA _ _))
   _≤L (216*r^3)+L (216*r^3) +L (b*(6*d)^3*r^3)+0:=cx (cx (cx (v T) (v F)) b0) (nM k).le
   _=L ((432+b*(6*d)^3)*r^3):=by
    rw[dU,<-e7 (by positivity) (by positivity),<-e7 (by positivity) (by positivity)];congr 1;ring
   _≤L (f1*r^3):=bB (c8 (cJ _ _) (by positivity))
 ·have h0:r<e*O k:=em dn
  by_cases cn:∃j:A k,x∈bG j
  ·obtain⟨j,hj⟩:=cn
   have f3:r/O k ≤ m:=((eV e2).mpr h0.le).trans (ey _ _);have h2:=gw k j x hj (r/O k) (by positivity) f3
   rw[n7 _ e2.ne',show 2*g*O k*(r/O k)=2*g*r by
    field_simp] at h2
   refine h2.trans (bB ?_);rw[aV];exact c8 ((cJ _ _).trans (cE _ _)) (by positivity)
  ·push Not at cn
   have df:r≤O k/4:=by
    have:e≤1/4:=fe _ _;nlinarith
   refine (pE (fun j=>em (cn j)) a1 df).2.trans (bB ?_);exact c8 ((cE ((2*g)^3) 8).trans (cE _ _)) (by positivity)
lemma uh{b:R}(_:1≤b)(l:∀(k:N) [K k](j:A k),∀q∈bG j,br q (D k T (J j+O k•B 2 0 0))≤L (b*O k)){h r:R}(a2:4*(b+4)≤h){k:N}[K k](x:ad k)(ab:h*O k ≤ r): ∃(s:aq)(a:E),(∀i:S,0≤a i/\a i<1)/\(∀j:A k,(3*O k)^2≤G j (X a))/\br x (D k s a)≤L (r/4):=by
 have n:=eP k;have z:(0:R)<k:=kP
 by_cases g:∃j:A k,x∈bG j
 ·obtain⟨j,hj⟩:=g
  have a1:=l k j x hj;set p2:E:=J j+O k•B 2 0 0;set f:E:=J j+O k•B 3 0 0;have v:br (D k T p2) (D k T f)=L (O k):=tD j;have c:∀d:A k,(3*O k)^2≤G d (X f):=fun d=>by
   have t:(U (B 3 0 0))^2=9:=by rw[bA];simp[B];norm_num
   have hd:=er o0 j (B 3 0 0) (bu (by linarith) (by norm_num))
   by_cases p:d=j
   . subst p;rw[hd,t];ring_nf;exact bz
   ·have h3:=ef (o0 (k:=k))
    exact (aK (by
     positivity) h3.le 2).trans (f4 o0 (Ne.symm p) _ (by
     rw[hd,t]
     exact rZ (show O k^2*9=(3*O k)^2 by ring) (eY h3 (by positivity) (by norm_num))))
  let a:E:=tL fun i=>go (f i);have e:X a=X f:=funext fun i=>(d8 _ _).mpr ⟨-⌊f i⌋,by simp only[a,bV,go];push_cast;ring⟩;have u:D k T a=D k T f:=by
   have o:∀d:A k,2*O k^2≤G d (X f):=fun d=>b3 (by nlinarith[ae n]) (c d);have w:∀d:A k,2*O k^2≤G d (X a):=fun d=>e.symm▸o d;apply Subtype.ext;simp only[D,bh w,bh o];exact Prod.ext e rfl
  refine⟨T,a,fun i=>⟨l2 _,l1 _⟩,fun d=>e.symm▸c d,?_⟩;rw[u]
  calc
   br x (D k T f) ≤ br x (D k T p2)+br (D k T p2) (D k T f):=o' _ _ _
   _≤L (b*O k)+L (O k):=cx a1 v.le
   _≤L (r/4):=by
    rw[<-e7 (by positivity) n.le];exact bB (by nlinarith)
 ·push Not at g
  obtain⟨s,a,m,a3,y⟩:=pQ (fun j=>dJ (by nlinarith[ae n]) (em (g j)));exact⟨s,a,m,fun j=>by have h9:9*O k^2<G j x.1.1:=em (g j);rw[a3];linarith,by rw[y,oZ];exact bot_le⟩
lemma ul{k:N}[K k]{c:R}(b:30*O k≤c){a:N}(j:(a:R)≤(max 2 (3*(k:R)*c))^3): (a:R)*(216*O k^3)≤(1/2:R)*c^3:=by
 have i:=eP k;have e:(0:R)<k:=kP;refine (c8 j (by positivity)).trans ?_;rcases lC (3*(k:R)*c) 2 with f|f
 ·rw[iN f]
  have l:(30*O k)^3≤c^3:=aK (by positivity) b 3;nlinarith[fu i 3]
 ·rw[gE f]
  have h:(k:R)*O k≤1/100:=by
   calc
    (k:R)*O k≤(k:R)*(1/(100*(k:R))):=au (cW (o0 (k:=k))) e.le
    _=1/100:=by field_simp
  have g:((k:R)*O k)^3≤(1/100:R)^3:=aK (by positivity) h 3;have d:0≤c^3:=gG (bF (by positivity) b).le 3
  calc
   (3*(k:R)*c)^3*(216*O k^3) = 5832*((k:R)*O k)^3*c^3:=by ring
   _≤5832*(1/100:R)^3*c^3:=c8 (au g (by norm_num)) d
   _≤(1/2:R)*c^3:=c8 (by norm_num) d
lemma uk{k:N}[K k]{b:R}(n:0<b)(f:30*O k≤b)(a:S->R): let c:S->cs Z:=fun i=>mm ⌈(k:R)*(a i-3*O k)⌉ ⌊(k:R)*(a i+b+3*O k)⌋;∀i:S,((c i).card:R) ≤ if (k:R)*b≤1 then 2 else 3*(k:R)*b:=fun i=>by
 have s:=eP k;have d:(0:R)<k:=kP;let c:S->cs Z:=fun i=>mm ⌈(k:R)*(a i-3*O k)⌉ ⌊(k:R)*(a i+b+3*O k)⌋
 by_cases h:(c i).Nonempty
 ·obtain⟨m,e⟩:=h
  have u:=oo.mp e;have o:((c i).card:R)≤(k:R)*(b+6*O k)+1:=by
   have l:((c i).card:Z) =⌊(k:R)*(a i+b+3*O k)⌋+1 - ⌈(k:R)*(a i-3*O k)⌉:=by
    rw[Int.card_Icc,Int.toNat_of_nonneg (by omega)]
   have q:((c i).card:R) =(⌊(k:R)*(a i+b+3*O k)⌋:R)+1 - (⌈(k:R)*(a i-3*O k)⌉:R):=by exact_mod_cast l
   have r:=Int.floor_le ((k:R)*(a i+b+3*O k));have p:=Int.le_ceil ((k:R)*(a i-3*O k));linarith
  have t:(k:R)*(6*O k)≤(1/5:R)*((k:R)*b):=by
   have:=au f d.le;linarith
  split_ifs with j
  ·have g:((c i).card:R)<3:=by linarith
   have:(c i).card<3:=by exact_mod_cast g
   exact_mod_cast (show (c i).card≤2 by omega)
  . linarith
 ·change ((c i).card:R)≤_
  rw[vc.mp h,v2,Nat.cast_zero]
  split_ifs with j<;>positivity
lemma un(a:S->R){c:R}(d:0<c): M ({y:E|∀i:S,y i∈aw (a i) (a i+c)})=L (c^3):=by
 let b:a9 E:={y:E|∀i:S,y i∈aw (a i) (a i+c)};change M b=_;have g:aM b:=by
  have:b=⋂ i:S,{y:E|a i<y i/\y i<a i+c}:=by ext y;simp[b,aw]
  rw[this];exact jV fun i=>(a' P (ba 2 _ i)).inter (a' (ba 2 _ i) P) |>.measurableSet
 rw[<-(h5 (ι:=S)).map_eq,l5 (h5 (ι:=S)).measurable g];have e:(k5 2:(S->R)->E) ⁻¹' b =(c4:a9 (S)).pi fun i=>aw (a i) (a i+c):=by ext f;simp[b]
 rw[e,mB,mw,d9];simp only[rd,c'];rw[<-aQ d.le,<-aQ (by positivity)];congr 1;ring
lemma ui{g a3 a2:R}(h6:1≤g)(e2:∀(k:N) [K k](s:aq) (u v:E),(∀j:A k,(3*O k)^2≤G j (X u)) → (∀j:A k,(3*O k)^2≤G j (X v)) → br (D k s u) (D k s v)≤L (g*U (v-u)))(_:960*g≤a3)(f3:a2≤1/(1024*g^3)){k:N}[K k](x:ad k){r:R}(h0:0 < r)(_:r<1)(h3:a3*O k ≤ r)(d2:∃(s:aq)(d:E),(∀i:S,0≤d i/\d i<1)/\(∀j:A k,(3*O k)^2≤G j (X d))/\br x (D k s d)≤L (r/4)): L (a2*r^3) ≤ rM (dN x (L r)):=by
 have f2:=eP k;have w:(0:R)<k:=kP;obtain⟨s,d,a1,bf,gw⟩:=d2;set o:R:=r/(8*g);have bi:0 < o:=by positivity
 have h2:o<1/8:=by
  rw[kc (by positivity)];nlinarith
 have df:30*O k ≤ o:=by
  rw[ce (by positivity)];have:240*g*O k≤a3*O k:=c8 (by linarith) f2.le;linarith
 let a:S->R:=fun i=>if d i≤1/2 then d i else d i-o;set h:a9 E:={y:E|∀i:S,y i∈aw (a i) (a i+o)};set c:a9 E:={y∈h|∀j:A k,(3*O k)^2≤G j (X y)};have c1:∀y∈h,∀i:S,y i∈aw (0:R) 1/\|y i-d i| ≤ o:=fun y p i=>by
  have hi:=p i;dsimp[a] at hi
  split_ifs at hi with hle
  . exact⟨⟨by linarith[(a1 i).1,hi.1],by linarith[hi.2]⟩,bS.mpr ⟨by linarith[hi.1],by
  linarith[hi.2]⟩⟩
  . exact⟨⟨by linarith[hi.1],by linarith[(a1 i).2,hi.2]⟩,bS.mpr ⟨by linarith[hi.1],by linarith[hi.2]⟩⟩
 have e:c⊆ai k:=fun y p=>⟨fun i=>(c1 y p.1 i).1,fun j=>bF (by nlinarith[ae f2]:2*O k^2<(3*O k)^2) (p.2 j)⟩;have t:D k s '' c⊆dN x (L r):=by
  rintro _ ⟨y,p,rfl⟩;rw[Metric.mem_eball,oY]
  have h8:U (y-d)≤2*o:=cq (by
   rw[bA];have b:∀i:S,(y i-d i)^2 ≤ o^2:=fun i=>by
    rw[<-ak];exact aK (bX _) (c1 y p.1 i).2 2
   have h7:3*o^2≤(2*o)^2:=by nlinarith[aa o]
   simp only[dZ];linarith[b 0,b 1,b 2]) (by positivity)
  have gP:br (D k s d) (D k s y)≤L (r/4):=(e2 k s d y bf p.2).trans (bB (by
   have:g*(2*o)=r/4:=by dsimp[o];field_simp;ring
   nlinarith))
  calc
   br x (D k s y) ≤ br x (D k s d)+br (D k s d) (D k s y):=o' _ _ _
   _≤L (r/4)+L (r/4):=cx gw gP
   _<L r:=by
    rw[<-e7 (by positivity) (by positivity)];exact (it h0).mpr (by linarith)
 have c0:aM c:=by
  have g0:bW h:=by
   have:h=⋂ i:S,{y:E|a i<y i/\y i<a i+o}:=by ext y;simp[h,aw]
   rw[this];exact kh fun i=>(a' P (ba 2 _ i)).inter (a' (ba 2 _ i) P)
  have gK:aM {y:E|∀j:A k,(3*O k)^2≤G j (X y)}:=by
   have he:{y:E|∀j:A k,(3*O k)^2≤G j (X y)} =⋂ j:A k,{y:E|(3*O k)^2≤G j (X y)}:=by ext y;simp
   rw[he];exact jV fun j=>(cb P ((ii k j).comp iV)).measurableSet
  exact g0.measurableSet.inter gK
 have b0:rM (D k s '' c)=M c:=by
  have h1:=ao (fun μ:bD (ad k)=>μ (D k s '' c)) (iZ k s);simp only[jk (i' k s c0 e),oH.mpr (mH e)] at h1;rw[<-h1,gR ((eL k s).aemeasurable (dv k).measurableSet) (i' k s c0 e),jj (dv k).measurableSet];congr 1;ext y;exact⟨by rintro⟨⟨z,hz,he⟩,p⟩;exact (m0 k s (e hz) p he)▸hz,fun p=>⟨ew _ p,e p⟩⟩
 let Mi:S->cs Z:=fun i=>mm ⌈(k:R)*(a i-3*O k)⌉ ⌊(k:R)*(a i+o+3*O k)⌋;let S3:cs (S->Z):=qz Mi;let q:(S->Z)->a9 E:=fun m=>aB (fun i=>(m i:R)/(k:R)-3*O k) (fun i=>(m i:R)/(k:R)+3*O k);have d0:h⊆c∪⋃ m∈S3,q m:=fun y p=>by
  by_cases d3:∀j:A k,(3*O k)^2≤G j (X y)
  . exact cI ⟨p,d3⟩
  ·push Not at d3;obtain⟨j,hj⟩:=d3
   have hm:∀i:S,∃mi∈Mi i,|y i-(mi:R)/(k:R)|≤3*O k:=fun i=>by
    have ar:af (y i:a6) (J j i:a6)≤3*O k:=cq ((eC (f:=fun l:S=>af (y l:a6) (J j l:a6)^2) (fun _ _=>aa _) (bQ i)).trans hj.le) (by positivity);set n:Z:=ch (y i-J j i);have cV : |y i-(J j i+(n:R))|≤1/2:=by
     rw[show y i-(J j i+(n:R))=y i-J j i-(n:R) by ring];exact fa _
    have hc:((J j i+(n:R):R):a6)=(J j i:a6):=(d8 _ _).mpr ⟨n,by ring⟩;rw[<-hc,cU cV] at ar;let mi:Z:=(j i:Z)+(k:Z)*n;have dn:J j i+(n:R)=(mi:R)/(k:R):=by
     change ((j i:N):R)/(k:R)+(n:R)=(((j i:Z)+(k:Z)*n:Z):R)/(k:R);push_cast;field_simp
    rw[dn] at ar;have h4:=bS.mp ar;have c3:(k:R)*(a i-3*O k)≤(mi:R):=by
     have:a i-3*O k≤(mi:R)/(k:R):=by linarith[(p i).1]
     linarith[(ce w).mp this]
    have dm:(mi:R)≤(k:R)*(a i+o+3*O k):=by
     have:(mi:R)/(k:R)≤a i+o+3*O k:=by linarith[(p i).2]
     linarith[(eV w).mp this]
    exact⟨mi,oo.mpr ⟨Int.ceil_le.mpr c3,Int.le_floor.mpr dm⟩,ar⟩
   choose mf hmf1 hmf2 using hm
   exact cp (gs.mpr ⟨mf,qy.mpr hmf1,fun i=>by
    have:=bS.mp (hmf2 i);exact⟨by linarith,by linarith⟩⟩)
 have b2:∀i:S,((Mi i).card:R) ≤ if (k:R)*o≤1 then 2 else 3*(k:R)*o:=uk bi df a
 have f':(S3.card:R)*(216*O k^3)≤(1/2:R)*o^3:=ul (by
  linarith) (by
  have hc:(S3.card:R)=∏i:S,((Mi i).card:R):=by simp[S3]
  have cn:∀i,((Mi i).card:R) ≤ max 2 (3*(k:R)*o):=fun i=>(b2 i).trans (by split_ifs;exact cJ _ _;exact cE _ _)
  have e1:∀i,(0:R)≤((Mi i).card:R):=fun _=>fo _;have d1:(0:R) ≤ max 2 (3*(k:R)*o):=b3 (by norm_num) (cJ _ _);rw[hc,d9,show max 2 (3*(k:R)*o)^3 = max 2 (3*(k:R)*o)*max 2 (3*(k:R)*o)*max 2 (3*(k:R)*o) by ring]
  exact ez (ez (cn 0) (cn 1) (e1 1) d1) (cn 2) (e1 2) (aI d1 d1))
 have f1:M h=L (o^3):=un a bi;have ab:L (o^3)≤M c+L ((1/2:R)*o^3):=by
  calc
   L (o^3)=M h:=f1.symm
   _≤M c+∑m∈S3,M (q m):=((bH d0).trans (gq _ _)).trans (iH (ox S3 q) (M c))
   _=M c+L ((S3.card:R)*(216*O k^3)):=by
    congr 1;have gf:∀m,M (q m)=L (216*O k^3):=fun m=>by
     dsimp only[q];rw[cf (fun _=>by linarith),d9];congr 1;ring
    simp_rw[gf];rw[gl,ia,<-jg,<-aQ (fo _)]
   _≤M c+L ((1/2:R)*o^3):=iH (bB f') _
 have b1:L ((1/2:R)*o^3)≤M c:=by
  have dp:M c≠⊤:=lH (by rw[f1];exact fk) (bH fun y p=>p.1);rw[<-od dp] at ab ⊢;rw[<-e7 oi (by positivity)] at ab;exact bB (by linarith[(gj (by positivity)).mp ab])
 calc
  L (a2*r^3) ≤ L ((1/(1024*g^3))*r^3):=bB (c8 (f3) (by positivity))
  _=L ((1/2:R)*o^3):=by congr 1;dsimp[o];field_simp;ring
  _≤M c:=b1
  _ ≤ rM (dN x (L r)):=b0▸bH t
lemma w4: ∃ κ:R,0<κ/\∀(k:N) [K k](x:ad k) (r:R),0 < r->r<1 → κ*r^3≤wd (rM (dN x (L r)))/\(wd (rM (dN x (L r))))≤κ⁻¹*r^3:=by
 obtain⟨l,_,_,y,m,d,b2,_,_,bi,a2,dn,w⟩:=lT;obtain⟨i,c1,c0⟩:=pv;set c:R:=min m (1/4);have dm:0<c:=lE a2 (by norm_num);set ar:R:=1+3/c;set e:R:=max (432+l*(6*ar)^3) (max ((2*d)^3) 8);have f3:1≤e:=b3 (by norm_num) ((cE _ _).trans (cE _ _));set a:R:=4*(y+240*i+4);have f2:1≤a:=by dsimp[a];linarith
 set t:R:=min (1/(4*d)) (min (c/a) (1/(8*a)));have f':0<t:=by positivity
 set g:R:=min (1/(1024*i^3)) (t^3);have d3:0<g:=by positivity
 set κ:R:=min g e⁻¹;have d1:0<κ:=lE d3 (fc.mpr (by linarith));refine⟨κ,d1,fun k hk x r n b0=>?_⟩;have:=e6 k;have d0:=eP k;have dp:(0:R)<k:=kP;have e2:rM (dN x (L r))≤L (e*r^3):=ug b2 a2 dn (fun k _ j=>(w k j).1) (fun k _ j q hq ρ o h2=>((w k j).2.2.1 q hq ρ o h2).2) x n b0;have f1:L (g*r^3) ≤ rM (dN x (L r)):=by
  by_cases h:a*O k ≤ r
  ·have a3:=uh bi (fun k _ j=>(w k j).2.1) (by dsimp[a];linarith) x h
   exact ui c1 (fun k _ s u v hu hv=>(c0 k s u v hu hv).1) (by dsimp[a];linarith) (ey _ _) x n b0 h a3
  ·have cV:r<a*O k:=em h
   set b:R:=t*r;have z:0<b:=by positivity
   have d2:t≤1/(4*d):=ey _ _;have bf:t≤c/a:=(fe _ _).trans (ey _ _);have cn:t≤1/(8*a):=(fe _ _).trans (fe _ _);have c3:2*d*b ≤ r:=by
    calc
     2*d*(t*r)≤2*d*((1/(4*d))*r):=au (c8 d2 n.le) (by positivity)
     _=r/2:=by field_simp;ring
     _ ≤ r:=by linarith
   have p:b ≤ r:=by nlinarith
   have f:L (g*r^3)≤L (b^3):=bB (by
    dsimp[b];rw[aV]
    exact c8 (fe _ _) (by positivity))
   by_cases ab:∃j:A k,x∈bG j
   ·obtain⟨j,hj⟩:=ab
    have df:b/O k ≤ m:=by
     have o:b≤c*O k:=
      calc
       t*r≤(c/a)*(a*O k):=ez bf cV.le n.le (by positivity)
       _=c*O k:=by field_simp
     exact ((eV d0).mpr o).trans (ey _ _)
    have o:=((w k j).2.2.1 x hj (b/O k) (by positivity) df).1;rw[n7 _ d0.ne',show 2*d*O k*(b/O k)=2*d*b by field_simp] at o;exact f.trans (o.trans (bH (Metric.eball_subset_eball (bB c3))))
   ·push Not at ab
    have a1:b≤O k/4:=by
     have:b≤O k/8:=
      calc
       t*r≤(1/(8*a))*(a*O k):=ez cn cV.le n.le (by positivity)
       _=O k/8:=by field_simp
     linarith
    exact f.trans ((pE (fun j=>em (ab j)) z a1).1.trans (bH (Metric.eball_subset_eball (bB p))))
 have b1:rM (dN x (L r))≠⊤:=r0 _ _;refine⟨?_,?_⟩
 ·have o:=iv b1 f1
  rw[f7 (by positivity)] at o;exact b3 (c8 (ey _ _) (by positivity)) o
 ·have h2:=iv fk e2
  rw[f7 (by positivity)] at h2;have e1:e≤κ⁻¹:=by
   have:κ≤e⁻¹:=fe _ _;simpa using inv_anti₀ d1 this
  exact h2.trans (c8 e1 (by positivity))
def cc(k:N):a9 E:={x:E|∀i:S,x i∈aw (-(1/(2*(k:R)))) (1-1/(2*(k:R)))}
def cM(k:N):a9 E:={x∈cc k|∀j:A k,2*O k^2<G j (X x)}
lemma tg(k:N):bW (cc k):=by
 have:cc k=⋂ i:S,{x:E|-(1/(2*(k:R)))<x i/\x i<1-1/(2*(k:R))}:=by
  ext x;simp[cc,aw]
 rw[this];exact kh fun i=>(a' P (ba 2 _ i)).inter (a' (ba 2 _ i) P)
lemma nF{d:R}(q:0<d)(s:d<1){g:R->V}(m:aj g)(f:∀t:R,g (t+1)=g t): ∫⁻t in aw (-d) (1-d),g t=∫⁻t in Y (0:R) 1,g t:=by
 have b:∫⁻t in aw (-d) (1-d),g t =(∫⁻t in aw (-d) 0,g t)+∫⁻t in aw 0 (1-d),g t:=by
  rw[<-mz gb (ej.mpr fun t k o=>by linarith[k.2,o.1])];refine r1 (l6.mpr ⟨?_,?_⟩)
  ·have k:aw (-d) (1-d)\(aw (-d) 0∪aw 0 (1-d))⊆{(0:R)}:=by
    intro t ⟨a,hn⟩;simp only[oJ,mem_Ioo,not_or,not_and] at hn;exact rk.mpr (fd (cF.mp fun p=>hn.2 p a.2) (cF.mp (hn.1 a.1)))
   exact jZ k (by simp)
  ·rw[lm.mpr fun t a=>by
    rcases a with h|h<;>exact⟨by linarith[h.1],by linarith[h.2]⟩,lb]
 have n:∫⁻t in aw (-d) 0,g t=∫⁻t in aw (1-d) 1,g t:=by
  have i:=MeasureTheory.measurePreserving_add_right (M:bD R) (1:R);rw[<-dF gb,<-dF gb]
  conv_rhs => rw[<-i.map_eq]
  rw[ov (m.indicator gb) i.measurable];refine cg fun t=>?_
  by_cases a:t∈aw (-d) 0
  ·have e:t+1∈aw (1-d) 1:=⟨by linarith[a.1],by linarith[a.2]⟩
   rw[aG a,aG e,f t]
  ·have e:t+1∉aw (1-d) 1:=fun h=>a ⟨by linarith[h.1],by linarith[h.2]⟩
   rw[bq a,bq e]
 have c:(∫⁻t in aw (1-d) 1,g t)+(∫⁻t in aw 0 (1-d),g t) =∫⁻t in Y (0:R) 1,g t:=by
  rw[hY,<-mz gb (ej.mpr fun t k o=>by linarith[k.2,o.1])];refine r1 (l6.mpr ⟨?_,?_⟩)
  ·have:(aw 0 (1-d)∪aw (1-d) 1)\Y (0:R) 1=∅:=lm.mpr fun t a=>by rcases a with h|h<;>exact⟨by linarith[h.1],by linarith[h.2]⟩
   simp[this]
  ·have j:Y (0:R) 1\(aw 0 (1-d)∪aw (1-d) 1)⊆{0,1-d,1}:=by
    intro t ⟨a,hn⟩;simp only[oJ,mem_Ioo,not_or,not_and] at hn;simp only[mem_insert_iff,rk];rcases rI a.1 with rfl|r
    . exact cI rfl
    ·rcases lt_or_eq_of_le (cF.mp (hn.1 r)) with l|rfl
     . exact cp (cp (fd a.2 (cF.mp (hn.2 l))))
     . exact cp (cI rfl)
   exact jZ j ((Set.toFinite _).measure_zero M)
 rw[b,n,c]
lemma tk{k:N}(hk:10≤k){l:E->V}(v:aj l)(u:∀(x:E)(i:S),l (x+aU i (1:R))=l x): ∫⁻x in cc k,l x=∫⁻x in a5,l x:=by
 set d:R:=1/(2*(k:R));have z:0<d:=by dsimp[d];positivity
 have a2:d<1:=by
  dsimp[d];rw[rF (by positivity)];linarith[show (10:R)≤k from by exact_mod_cast hk]
 let q:=aw (-d) (1-d);let I:=Y (0:R) 1;have y:aj fun p:(R × R) × R=>B p.1.1 p.1.2 p.2:=cT.measurable;have w:∀(e:a9 R)(r:aM e)(m:a9 E),(∀x:E,x∈m↔∀i:S,x i∈e) → ∫⁻x in m,l x=∫⁻f in e,∫⁻g in e,∫⁻j in e,l (B f g j):=by
  intro e r m hS;have ar:aM m:=by
   have:m=⋂ i:S,(fun x:E=>x i) ⁻¹' e:=by ext x;simp[hS]
   rw[this];exact jV fun i=>r.preimage (ba 2 _ i).measurable
  rw[<-dF ar,gI (v.indicator ar)];have b1:∀f g j:R,m.indicator l (B f g j) =e.indicator (fun n=>e.indicator (fun o=>e.indicator (fun s=>l (B n o s)) j) g) f:=by
   intro f g j;have ab:B f g j∈m↔f∈e/\g∈e/\j∈e:=by
    rw[hS];exact⟨fun h=>⟨by simpa[B] using h 0,by simpa[B] using h 1,by simpa[B] using h 2⟩,fun⟨a,b,c⟩ i=>by fin_cases i<;>simpa[B]⟩
   by_cases h0:f∈e<;>by_cases h1:g∈e<;>by_cases h2:j∈e <;>simp[indicator,ab,h0,h1,h2]
  simp_rw[b1]
  calc
   ∫⁻f,∫⁻g,∫⁻j,e.indicator (fun n=>e.indicator (fun o=>e.indicator (fun s=>l (B n o s)) j) g) f = ∫⁻f,e.indicator (fun n=>∫⁻g,e.indicator (fun o=>∫⁻j in e,l (B n o j)) g) f:=cg fun f=>by
    by_cases h0:f∈e
    ·simp only[aG h0];refine cg fun g=>?_
     by_cases h1:g∈e<;>simp[aG,bq,h1,dF r]
    . simp[bq h0]
   _=∫⁻f in e,∫⁻g in e,∫⁻j in e,l (B f g j):=by
    rw[dF r];exact dc r fun f _=>by rw[dF r]
 have b2:∀a b c:R,B (a+1) b c=B a b c+aU 0 1:=by
  intro a b c;ext i;fin_cases i<;>simp[B]
 have bf:∀a b c:R,B a (b+1) c=B a b c+aU 1 1:=by
  intro a b c;ext i;fin_cases i<;>simp[B]
 have b0:∀a b c:R,B a b (c+1)=B a b c+aU 2 1:=by
  intro a b c;ext i;fin_cases i<;>simp[B]
 rw[w q gb (cc k) (fun _=>Iff.rfl),w I ap a5 (fun _=>Iff.rfl)];have a1:∀f g:R,∫⁻j in q,l (B f g j)=∫⁻j in I,l (B f g j):=fun f g=>nF z a2 (v.comp (y.comp ((@bj (R × R) R _ _ (f,g)).prodMk dC))) (fun t=>by rw[b0,u]);simp_rw[a1];have a3:∀f:R,∫⁻g in q,∫⁻j in I,l (B f g j) =∫⁻g in I,∫⁻j in I,l (B f g j):=fun f=>nF z a2 ((w9 (v.comp (y.comp (((@bj R (R × R) _ _ f).prodMk aX).prodMk bm))))) (fun t=>cg fun j=>by rw[bf,u]);simp_rw[a3];exact nF z a2 ((((v.comp (y.comp ((aX.comp aX).prodMk (bm.comp aX) |>.prodMk bm))).lintegral_prod_right').lintegral_prod_right')) (fun t=>cg fun g=>cg fun j=>by rw[b2,u])
lemma jG{k:N}(q:10≤k){h:E->R}(b:aj h)(a:ds h)(c:ah h (cc k)): ah h a5/\∫x in cc k,h x=∫x in a5,h x:=by
 have m:∀(g:E->R),aj g->ds g → ∫⁻x in cc k,L (g x)=∫⁻x in a5,L (g x):=fun g o p=>tk q (wb o) fun x i=>by
  have r:aU i (1:R)=tL (fun l=>((if l=i then (1:Z) else 0:Z):R)):=by
   ext l;by_cases s:l=i<;>simp[s]
  rw[r];exact ao L (p x _)
 have d:∫⁻x in a5,‖h x‖ₑ=∫⁻x in cc k,‖h x‖ₑ:=by
  simp_rw[<-jy];exact (m _ b.norm fun x n=>ao iO (a x n)).symm
 have f:ah h a5:=⟨b.aestronglyMeasurable,by change (∫⁻x in a5,‖h x‖ₑ)<⊤;rw[d];exact c.2⟩;have e:=m h b a;have j:=m (fun x=>-h x) b.neg (fun x n=>ao Neg.neg (a x n));rw[qX c,qX f,e,j];exact⟨f,rfl⟩
lemma uq(k:N):M (cc k)<⊤:=aW (bH (fun x a i=>bl (a i) : cc k⊆aB (fun _=>-(1/(2*(k:R)))) (fun _=>1-1/(2*(k:R))))) (by change M (aB (fun _=>-(1/(2*(k:R)))) (fun _=>1-1/(2*(k:R))))<⊤;rw[cf (fun _=>by norm_num)];exact dY)
lemma nB{k:N}[K k]{h:E->R}(u:aA h {x:E|∀j:A k,2*O k^2<G j (X x)})(q:ds h)(p:∃b:R,∀x,(∀j:A k,2*O k^2<G j (X x))->|h x|≤b): ∫x in cM k,h x=∫x in ai k,h x:=by
 set a:a9 E:={x:E|∀j:A k,2*O k^2<G j (X x)};have d:bW a:=ed k;set g:E->R:=a.indicator h;have m:aj g:=eN d.measurableSet u;have t:ds g:=fun x n=>by
  set v:E:=tL fun l=>(n l:R);have r:X (x+v)=X x:=funext fun l=>(d8 (x l+(n l:R)) (x l)).mpr ⟨n l,by
  ring⟩
  by_cases e:x∈a
  ·have f:x+v∈a:=fun j=>r.symm▸e j
   simp only[g,aG e,aG f];exact q x n
  ·have f:x+v∉a:=fun h'=>e fun j=>r▸h' j
   simp[g,bq e,bq f]
 obtain⟨b,hM⟩:=p;have y:∀x,U (g x) ≤ max b 0:=fun x=>by
  by_cases e:x∈a
  . simp only[g,aG e,an];exact (hM x e).trans (cJ _ _)
  . simp[g,bq e]
 have o:M (cc k)<⊤:=uq k;have w:ah g (cc k):=by
  have:da (vR (cc k)):=⟨by rwa[co]⟩;exact ji (eS (max b 0)) m.aestronglyMeasurable (be _ y)
 have s:=(jG o0 m t w).2;have hl:∫x in cc k,g x=∫x in cM k,h x:=by
  rw[fQ d.measurableSet,qU d.measurableSet];congr 2;ext x;exact and_comm
 have hr:∫x in a5,g x=∫x in ai k,h x:=by
  set c:a9 E:={x:E|∀i:S,x i∈aw (0:R) 1};have z:∫x in a5,g x=∫x in c,g x:=(mA (l6.mpr ⟨by rw[lm.mpr (show c⊆a5 from fun x e i=>bl (e i)),lb],ma⟩)).symm;rw[z,fQ d.measurableSet,qU d.measurableSet];congr 2;ext x;exact and_comm
 rw[<-hl,s,hr]
lemma uc(c:E)(j:R): M {x:E|(U (x-c))^2=j}=0:=by
 set f:a9 E:={x:E|(U (x-c))^2=j};have i:aM f:=(p7 ((bI.sub P).norm.pow 2) P).measurableSet;rw[<-qY i,gI (measurable_one.indicator i)];have m:∀a b:R,∫⁻t:R,f.indicator 1 (B a b t)=0:=fun a b=>by
  set d:R:=j-(a-c 0)^2-(b-c 1)^2;set e:a9 R:={c 2 + √d,c 2 - √d};have g:∀t:R,B a b t∈f->t∈e:=fun t l=>by
   change (U (B a b t-c))^2=j at l;rw[bA] at l;simp only[dZ,B,bV,fm,fw,gp] at l;have k:(t-c 2)^2 = √d^2:=by
    rw[b5 (by dsimp[d];nlinarith[aa (t-c 2)])];dsimp[d];linarith
   rcases lM.mp k with h|h
   . exact cI (show t=c 2 + √d by linarith)
   . exact cp (show t=c 2 - √d by linarith)
  refine fd ?_ bot_le
  calc
   ∫⁻t:R,f.indicator 1 (B a b t) ≤ ∫⁻t:R,e.indicator 1 t:=gW fun t=>by
    by_cases h:B a b t∈f
    . simp[aG h,aG (g t h)]
    . simp[bq h]
   _=M e:=qY (Set.toFinite e).measurableSet
   _=0:=(Set.toFinite e).measure_zero M
 simp[m]
lemma nR(k:N)[K k]: ∀(j:A k)(y:E),(U y)^2<49 → J j+O k•y∈cc k/\G j (X (J j+O k•y))=O k^2*(U y)^2/\ ∀t≠j,(3*O k)^2≤G t (X (J j+O k•y)):=fun j y z=>by
 have l:=eP k;have d:(0:R)<k:=kP;have h3:=ef (o0 (k:=k));have c:7*O k<1/(2*(k:R)):=aW (au (cW (o0 (k:=k))) (by norm_num)) (by rw[eX,eJ (by positivity) (by positivity)];linarith);have x:U y<7:=bu (show (U y)^2<7^2 by linarith) (by norm_num);have q:U (O k•y)<7*O k:=by
  rw[aT,aJ l.le];nlinarith
 have p:J j+O k•y∈cc k:=fun i=>by
  have r : |O k*y i| < 1/(2*(k:R)):=aW (by simpa[an] using de (O k•y) i) (q.trans c);have h0:0≤J j i:=by simp[J];positivity
  have o:((j i:N):R)+1≤k:=by exact_mod_cast (j i).isLt
  have g:J j i≤1-1/(k:R):=by
   change ((j i:N):R)/(k:R)≤1-1/(k:R);rw[kk,<-k9,g6 d];exact o
  have m:=ct.mp r;have f:1/(k:R)=2*(1/(2*(k:R))):=by ring
  change -(1/(2*(k:R)))<J j i+O k*y i/\J j i+O k*y i<1-1/(2*(k:R));exact⟨by linarith[m.1],by linarith[m.2,f]⟩
 have s:G j (X (J j+O k•y))=O k^2*(U y)^2:=by
  simp only[G,X]
  have e:∀i:S,af (((J j+O k•y) i:R):a6) (J j i:a6) =
   |O k*y i|:=fun i=>by
   have w : |O k*y i|≤U (O k•y):=by
    simpa[an] using de (O k•y) i
   have u:(10:R)≤k:=by exact_mod_cast o0
   have v:7*O k<1/4:=c.trans (by rw[eJ (by positivity) (by norm_num)];linarith);have r : |O k*y i|≤1/2:=by linarith
   have g:=cU (a:=J j i+O k*y i) (b:=J j i) (by rwa[c']);rw[c'] at g;exact g
  simp_rw[e,ak,aV,<-eg];rw[bA,cR]
 refine⟨p,s,fun t n=>?_⟩;have h:G j (X (J j+O k•y))<(1/(3*(k:R)))^2:=by
  rw[s]
  exact bF (by nlinarith[ae l]:O k^2*(U y)^2<(7*O k)^2) (aK (by
   positivity) (by
   have g:=cW (o0 (k:=k))
   exact (au g (by norm_num)).trans (by rw[eX,kb (by positivity) (by positivity)];linarith)) 2)
 exact (aK (by positivity) (ef (o0 (k:=k))).le 2).trans (f4 o0 (Ne.symm n) _ h)
lemma tZ(k:N)[K k](a:R)(w:0≤a)(h:∀(j:A k)(y:E),(U y)^2<49 → J j+O k•y∈cc k/\G j (X (J j+O k•y))=O k^2*(U y)^2/\ ∀j':A k,j'≠j->(3*O k)^2≤G j' (X (J j+O k•y)))(l g:A k->a9 E)(p:∀j,bW (l j))(s:∀j,bW (g j))(i:eH (Function.onFun dO l))(d:eH (Function.onFun dO g))(b:∀j,g j⊆cM k)(m:∀j,l j={x:E|(U (x-J j))^2<2*O k^2})(_:aM (cM k))(e:(cM k∪⋃ j:A k,l j:a9 E) =ᵐ[M] cc k): ∀(Ψ:E->R),aj Ψ->ds Ψ->(∀x,0≤Ψ x) → ah Ψ (cM k) → (∀j,ah Ψ (l j)/\∫x in l j,Ψ x≤a*∫x in g j,Ψ x) → ah Ψ a5/\ ∫x in a5,Ψ x≤(1+a)*∫x in cM k,Ψ x:=by
 have o:=eP k;have a3:(0:R)<k:=kP;intro Ψ t a1 v c hB;have f:dO (cM k) (⋃ j:A k,l j):=ej.mpr fun x a2 hb=>by
  obtain⟨j,hj⟩:=c2.mp hb;rw[m j] at hj;have ab:(U ((O k)⁻¹•(x-J j)))^2<2:=by
   rw[aT,aJ (bY.mpr o.le),aV,dQ];exact (el (ae o)).mpr (by change (U (x-J j))^2<_ at hj;linarith)
  have hd:=(h j _ (dJ ab (by norm_num))).2.1;simp only[dW o.ne'] at hd;have:=a2.2 j;rw[g2] at hd;rw[hd] at this;nlinarith[ae o]
 have q:ah Ψ (⋃ j:A k,l j):=by
  rw[show (⋃ j:A k,l j)=⋃ j∈(ci:cs (A k)),l j by simp];exact integrableOn_finset_iUnion.mpr fun j _=>(hB j).1
 have r:ah Ψ (cc k):=(c.union q).congr_set_ae e.symm;obtain⟨ar,u⟩:=jG o0 t a1 r;have z:∫x in cc k,Ψ x =(∫x in cM k,Ψ x)+∑j:A k,∫x in l j,Ψ x:=by
  rw[<-mA e,ld f (mu fun j=>(p j).measurableSet) c q,fx (fun j=>(p j).measurableSet) i (fun j=>(hB j).1)]
 have n:∑j:A k,∫x in g j,Ψ x≤∫x in cM k,Ψ x:=by
  rw[<-fx (fun j=>(s j).measurableSet) d (fun j=>c.mono_set (b j))];exact dM c (be _ v) (iF b).eventuallyLE
 refine⟨ar,?_⟩;rw[<-u,z]
 calc
  (∫x in cM k,Ψ x)+∑j:A k,∫x in l j,Ψ x ≤ (∫x in cM k,Ψ x)+a*∑j:A k,∫x in g j,Ψ x:=by
   rw[eg];exact iH (d4 fun j _=>(hB j).2) _
  _≤(1+a)*∫x in cM k,Ψ x:=by linarith[au n w]
lemma tY(k:N)[K k](s:aq)(f:ad k->R)(hf:aE f)(c:E->R)(g:ds c)(b:aE c)(o:∀x:E,(∀j:A k,2*O k^2≤G j (X x))->c x=f (D k s x))(_:ah (fun x=>c x^2) a5)(m:∀(j:A k)(y:E),(U y)^2<49 → J j+O k•y∈cc k/\G j (X (J j+O k•y))=O k^2*(U y)^2/\ ∀j':A k,j'≠j->(3*O k)^2≤G j' (X (J j+O k•y)))(u:(cM k∪⋃ j:A k,{x:E|(U (x-J j))^2<2*O k^2}:a9 E) =ᵐ[M] cc k):
 |(∫x in a5,c x) - ∫x in ai k,f (D k s x)| ^ 2 ≤64*O k^2*∫x in a5,c x^2:=by
 have n:=eP k;have c1:(0:R)<k:=kP;let B2:A k->a9 E:=fun j=>{x:E|(U (x-J j))^2<2*O k^2};have ab:∀j,bW (B2 j):=fun j=>a' ((bI.sub P).norm.pow 2) P;have q:∀j,B2 j⊆cc k:=fun j x (p:(U (x-J j))^2<_)=>by
  have h:=(m j ((O k)⁻¹•(x-J j)) (by
   rw[aT,aJ (bY.mpr n.le),aV,dQ,el (ae n)];nlinarith[ae n])).1
  rwa[dW n.ne',g2] at h
 have d:ah c (cc k):=by
  have b0:=dK (fun _:S=>-(1/(2*(k:R)))) (fun _:S=>1-1/(2*(k:R)));exact (b.continuousOn|>kA).mono_set fun x p i=>bl (p i)
 have e:ah (fun x=>c x^2) (cc k):=((b.pow 2).continuousOn.integrableOn_compact (dK (fun _:S=>-(1/(2*(k:R)))) (fun _:S=>1-1/(2*(k:R))))).mono_set fun x p i=>bl (p i);set a:a9 E:=⋃ j:A k,B2 j;have d0:aM a:=mu fun j=>(ab j).measurableSet;have l:a⊆cc k:=iF q;have a2:dO (cM k) a:=ej.mpr fun x b1 hb=>by
  obtain⟨j,hj⟩:=c2.mp hb;have cn:(U ((O k)⁻¹•(x-J j)))^2<2:=by
   rw[aT,aJ (bY.mpr n.le),aV,dQ];exact (el (ae n)).mpr (by change (U (x-J j))^2<_ at hj;linarith)
  have hd:=(m j _ (dJ cn (by norm_num))).2.1;simp only[dW n.ne'] at hd;have:=b1.2 j;rw[g2] at hd;rw[hd] at this;nlinarith[ae n]
 have a3:(∫x in a5,c x) - ∫x in ai k,f (D k s x) =∫x in a,c x:=by
  rw[<-(jG o0 b.measurable g d).2,<-mA u,ld a2 d0 (d.mono_set fun _ h=>h.1) (d.mono_set l)];have w:∫x in cM k,c x=∫x in ai k,f (D k s x):=by
   obtain⟨Mf,cV⟩:=wa iL hf.continuousOn;rw[nB b.continuousOn g ⟨Mf,fun x p=>by rw[o x fun j=>(p j).le];simpa using cV _ (eE _)⟩];exact cZ (dv k).measurableSet fun x p=>o x fun j=>(p.2 j).le
  rw[w];ring
 have d1:wd (M a)≤64*O k^2:=by
  have d3:M a≤L (64*O k^2):=by
   calc
    M a≤∑j:A k,M (B2 j):=iA _ _
    _≤∑j:A k,M (aB (fun i=>J j i-2*O k) (fun i=>J j i+2*O k)):=d4 fun j _=>bH (fun x p i=>by
     have _:(U (x-J j))^2<2*O k^2:=p;have : |x i-J j i|≤2*O k:=(an _▸de (x-J j) i).trans (cq (by nlinarith[ae n]) (by positivity))
     have h:=bS.mp this;exact⟨by linarith,by linarith⟩)
    _=L (64*O k^2):=by
     have hv:∀j:A k,M (aB (fun i=>J j i-2*O k) (fun i=>J j i+2*O k))=L (64*O k^3):=fun j=>by rw[cf (fun _=>by linarith),d9];congr 1;ring
     simp_rw[hv];simp only[gl,kT,kZ,kY,kW,ia];have c3:((k^3:N):V)=L ((k:R)^3):=by
      rw[mC,<-jg,iu (fo k)]
     rw[c3,<-aQ (by positivity)];congr 1;simp only[O];field_simp
  exact (iv fk d3).trans_eq (f7 (by positivity))
 have r:M a<⊤:=aW (bH l) (aW (bH (fun x p i=>bl (p i) : cc k⊆aB (fun _=>-(1/(2*(k:R)))) (fun _=>1-1/(2*(k:R))))) (by change M (aB (fun _=>-(1/(2*(k:R)))) (fun _=>1-1/(2*(k:R))))<⊤;rw[cf (fun _=>by norm_num)];exact dY));have dm:(∫x in a,|c x|)^2≤wd (M a)*∫x in a,c x^2:=by
  have:da (vR a):=⟨by rwa[co]⟩;set v:=wd (M a);set I2:=∫x in a,c x^2;have dp:0≤I2:=iY
  by_cases a1:v=0
  ·have bf:M a=0:=(qr _).mp a1 |>.resolve_right r.ne
   simp[bf,a1]
  ·have d2:0<v:=dr oi (Ne.symm a1)
   have hq:∀t:R,0≤v*t^2-2*t*(∫x in a,|c x|)+I2:=fun t=>by
    have ar:ah (fun x=>|c x|) a:=(d.mono_set l).abs;have c0:ah (fun x=>c x^2) a:=e.mono_set l;have h0:0≤∫x in a,(t - |c x|)^2:=iY;have bi:(fun x=>(t - |c x|)^2)=fun x=>(t^2-2*t * |c x|)+c x^2:=by
     ext x;simp[sub_sq,ak]
    have df:c7 (fun x=>t^2-2*t * |c x|) (vR a):=(eS _).sub (ar.const_mul _);rw[bi,eD df c0,l9 (eS _) (ar.const_mul _),gV,db,e8,co,bo] at h0;dsimp[v,I2];linarith
   have:=hq ((∫x in a,|c x|)/v);have dn:=au this d2.le;have b2:v*(v*((∫x in a,|c x|)/v)^2 - 2*((∫x in a,|c x|)/v)*(∫x in a,|c x|)+I2) =v*I2-(∫x in a,|c x|)^2:=by field_simp;ring
   linarith
 have z:∫x in a,c x^2≤∫x in a5,c x^2:=by
  rw[<-(jG (h:=fun x=>c x^2) o0 (b.pow 2).measurable (fun i x=>ao (·^2) (g i x)) e).2];exact dM e (aY) l.eventuallyLE
 rw[a3]
 calc
  |∫x in a,c x| ^ 2 ≤ (∫x in a,|c x|)^2:=aK (bX _)
   (by simpa[an] using lc c) 2
  _≤wd (M a)*∫x in a,c x^2:=dm
  _≤64*O k^2*∫x in a5,c x^2:=ez d1 z iY (by positivity)
lemma u0(k:N)[K k]: ∀(j:A k)(a:a9 E)(_:aM a)(d:E->R),aj d->(∀x,0≤d x) → ah (fun y=>d (J j+O k•y)) a → ah d ((fun y=>J j+O k•y) '' a)/\ ∫x in (fun y=>J j+O k•y) '' a,d x =O k^3*∫y in a,d (J j+O k•y):=fun j a h d _ _ l=>by
 have c:=eP k;let b:E->E:=fun y=>J j+O k•y;have e:∀x,(b '' a).indicator d x=a.indicator (d∘b) ((O k)⁻¹•(x-J j)):=fun x=>by
  by_cases i:(O k)⁻¹•(x-J j)∈a
  ·have f:x∈b '' a:=⟨_,i,by simp[b,dW c.ne']⟩
   rw[aG f,aG i];simp[vs,b,dW c.ne']
  ·have f:x∉b '' a:=by rintro⟨y,q,rfl⟩;exact i (by simpa[b,ju c.ne'] using q)
   rw[bq f,bq i]
 have m:aM (b '' a):=by
  have:b '' a=(fun x=>(O k)⁻¹•(x-J j)) ⁻¹' a:=by
   ext x;constructor
   . rintro⟨y,q,rfl⟩;simpa[b,ju c.ne'] using q
   . intro i;exact⟨_,i,by simp[b,dW c.ne']⟩
  rw[this];exact h.preimage (by fun_prop)
 have p:c7 (fun x=>a.indicator (d∘b) ((O k)⁻¹•x)):=(l.integrable_indicator h).comp_smul (n0 c.ne');have o:c7 ((b '' a).indicator d):=(p.comp_sub_right (J j)).congr (be _ fun x=>(e x).symm);refine⟨(gU m).mp o,?_⟩;rw[<-fQ m,ou (be _ e),integral_sub_right_eq_self (fun z=>a.indicator (d∘b) ((O k)⁻¹•z)) (J j)];have g:=(M:bD E).integral_comp_smul (a.indicator (d∘b)) (O k)⁻¹;have n:r4 R E=3:=by simp
 rw[n] at g;simp only[dQ,lA,bo,bx (fu c 3)] at g;rw[g,fQ h];rfl
lemma tV(k:N)[K k]: eH (Function.onFun dO fun j:A k=>{x:E|(U (x-J j))^2<49*O k^2}):=by
 have n:=eP k;have c:(0:R)<k:=kP;have r:=ef (o0 (k:=k));have m:(10:R)≤k:=by exact_mod_cast o0
 have o:7*O k<1/(2*(k:R)):=aW (au (cW (o0 (k:=k))) (by norm_num)) (by rw[eX,eJ (by positivity) (by positivity)];linarith);intro b a hne;refine ej.mpr fun x e d=>?_;change (U (x-J b))^2<_ at e;change (U (x-J a))^2<_ at d;have:∃i:S,b i≠a i:=by by_contra h;push Not at h;exact hne (funext h)
 obtain⟨i,l⟩:=this;have g:1/(k:R)≤|J b i-J a i|:=by
  change 1/(k:R)≤|((b i:N):R)/(k:R)-((a i:N):R)/(k:R)|;rw[<-ni,hX,bx c];refine g5 ?_ c.le;have:(1:Z)≤|((b i:N):Z)-((a i:N):Z)|:=iw (lN.mpr fun h=>l (Fin.ext (by omega)));exact_mod_cast this
 have q:U (x-J b)<7*O k:=bu (by change (U (x-J b))^2<_ at e;linarith) (by positivity);have p:U (x-J a)<7*O k:=bu (by change (U (x-J a))^2<_ at d;linarith) (by positivity);have f : |J b i-J a i|≤U (x-J b)+U (x-J a):=by
  have:=iR (x-J a) (x-J b);simp only[sub_sub_sub_cancel_left] at this;exact (show |(J b-J a) i|≤U (J b-J a) by simpa only[an] using de (J b-J a) i).trans (by rwa[hY])
 have:1/(2*(k:R))+1/(2*(k:R))=1/(k:R):=by ring
 linarith
lemma nr(k:N)[K k](j:A k)(a:E)(_:G j (X a)≤2*O k^2): ∃n:S->Z,(U (a-(J j+tL fun i=>(n i:R))))^2 =G j (X a):=by
 let n:S->Z:=fun i=>ch (a i-J j i);have c:∀i:S,((a-(J j+tL fun l=>(n l:R))) i)^2 =af ((a i:R):a6) ((J j i:R):a6)^2:=fun i=>by
  have b : |a i-(J j i+(n i:R))|≤1/2:=by
   rw[show a i-(J j i+(n i:R))=a i-J j i-(n i:R) by ring];exact fa _
  have d:((J j i+(n i:R):R):a6)=(J j i:a6):=(d8 _ _).mpr ⟨n i,by ring⟩;rw[<-d,cU b,ak];simp only[dZ,dd,bV]
 refine⟨n,?_⟩;rw[bA,c 0,c 1,c 2];change _=∑i:S,af ((a i:R):a6) ((J j i:R):a6)^2;rw[cR]
lemma u4(k:N)[K k]: (cM k∪⋃ j:A k,{x:E|(U (x-J j))^2<2*O k^2}:a9 E) =ᵐ[M] cc k:=by
 have d:=eP k;have a3:(10:R)≤k:=by exact_mod_cast o0
 have a:(0:R)<k:=by positivity
 have m:7*O k<1/(2*(k:R)):=aW (au (cW (o0 (k:=k))) (by norm_num)) (by rw[eX,eJ (by positivity) (by positivity)];linarith);have r:(tL fun _:S=>((0:Z):R))=(0:E):=by ext i;simp
 have a:(0:R)<k:=kP;have b:=nR k;let B2:A k->a9 E:=fun j=>{x:E|(U (x-J j))^2<2*O k^2};have c:∀j,B2 j⊆cc k:=fun j x (hx:(U (x-J j))^2<_)=>by
  have h:=(b j ((O k)⁻¹•(x-J j)) (by
   rw[aT,aJ (bY.mpr d.le),aV,dQ,el (ae d)];nlinarith[ae d])).1
  rwa[dW d.ne',g2] at h
 refine l6.mpr ⟨?_,?_⟩
 . rw[lm.mpr (union_subset (fun _ (h:_∈cM k)=>h.1) (iF c)),lb]
 ·have q:cc k\(cM k∪⋃ j:A k,B2 j) ⊆⋃ j:A k,{x:E|(U (x-J j))^2=2*O k^2}:=by
   intro x ⟨hxs,hnu⟩;have p:¬∀j:A k,2*O k^2<G j (X x):=fun hp=>hnu (cI ⟨hxs,hp⟩);push Not at p;obtain⟨j,hj⟩:=p;obtain⟨n,g⟩:=nr k j x hj;have z:n=0:=funext fun i=>by
    have f : |x i-(J j i+(n i:R))| < 1/(2*(k:R)):=aW (show |(x-(J j+tL fun l=>(n l:R))) i|≤U (x-(J j+tL fun l=>(n l:R))) by simpa only[an] using de (x-(J j+tL fun l=>(n l:R))) i) ((bu (by rw[g];nlinarith[ae d]:_<(7*O k)^2) (by positivity)).trans m);have a1:0≤J j i:=by simp[J];positivity
    have v:((j i:N):R)+1≤k:=by exact_mod_cast (j i).isLt
    have a2:J j i≤1-1/(k:R):=by
     change ((j i:N):R)/(k:R)≤1-1/(k:R);rw[kk,<-k9,g6 a];exact v
    have ab:=ct.mp f
    have e:0≤J j i/\J j i≤1-1/(k:R):=⟨by
     change 0≤((j i:N):R)/k;positivity,by
     change ((j i:N):R)/k≤_;rw[one_sub_div a.ne',rD a]
     have:((j i:N):R)+1≤k:=by exact_mod_cast (j i).isLt
     linarith⟩
    have u : -(1/(2*(k:R)))<x i:=by have:=(hxs i).1;linarith
    have y:x i<1-1/(2*(k:R)):=(hxs i).2;have w:=(ct.mp f).1;have s:=(ct.mp f).2;have o:1/(2*(k:R))+1/(2*(k:R))=1/(k:R):=by ring
    have h1:(-1:Z)<n i:=by exact_mod_cast (show (-1:R)<n i by linarith[e.2,u,s,o])
    have h2:n i<(1:Z):=by exact_mod_cast (show (n i:R)<1 by linarith[e.1,y,w,o])
    change n i=0;omega
   subst z;rw[show (tL fun i:S=>(((0:S->Z) i:Z):R))=0 by ext l;simp,dU] at g;have t:¬(U (x-J j))^2<2*O k^2:=fun hb=>hnu (cp (c2.mpr ⟨j,hb⟩));exact c2.mpr ⟨j,fd (g.trans_le hj) (cF.mp t)⟩
  exact jZ q (measure_iUnion_null fun j=>uc (J j) (2*O k^2))
lemma sX(k:N)[K k](s:aq)(j:A k)(b:∀z∈bb,∀d:A k,2*O k^2<G d (X (J j+O k•z))): aA (fun z=>D k s (J j+O k•z)) bb:=fun z p=>by
 have h:=eP k;have f:=b z p;set a:=J j+O k•z;have r:b9 k (X a)=0:=cH fun d _=>cd ((ce (ae h)).mpr (f d).le);have l:a∈(al (o0 (k:=k)) a s).c.target:=⟨dG (by norm_num),by
 rw[r];norm_num⟩;have i:aE (fun y:E=>J j+O k•y):=P.add (bI.const_smul (O k));have q:dl (fun y=>aD ((al (o0 (k:=k)) a s).c.symm (J j+O k•y))) z:=fO (g:=fun w=>aD ((al (o0 (k:=k)) a s).c.symm w)) (dt (al (o0 (k:=k)) a s) l).continuousAt i.continuousAt
 exact (q.congr (by
  filter_upwards[i.continuousAt.eventually (wc (ei.inter (ed k)) ⟨dG (by norm_num:(0:R)<1/4),f⟩)] with y ⟨n,m⟩
  have e:b9 k (X (J j+O k•y))=0:=cH fun d _=>cd ((ce (ae h)).mpr (m d).le);have o:J j+O k•y∈(al (o0 (k:=k)) a s).c.target:=⟨n,by
  rw[e];norm_num⟩;apply Subtype.ext;change ((al (o0 (k:=k)) a s).c.symm _).1=_;rw[(al (o0 (k:=k)) a s).s _ o];change _=(D k s (J j+O k•y)).1;unfold D;rw[bh (fun d=>(m d).le)];dsimp only[al,ax,b6,aD]
  simp only[cL,cX,e,dR,e',k4,cz])).continuousWithinAt
lemma nC:aM bb/\da (vR bb):=by
 have d:aM bb:=((a' P (bs.pow 2)).inter (a' (bs.pow 2) P)).measurableSet;have a:bb⊆aB (fun _=>(-7:R)) (fun _=>(7:R)):=fun z c i=>by
  have b : |z i|≤U z:=by rw[<-an];exact de z i
  exact bS.mp (b.trans (cq (show (U z)^2≤7^2 by linarith[c.2]) (by norm_num)))
 exact⟨d,⟨by
  rw[co]
  exact aW (bH a) (by rw[cf (fun _=>by norm_num)];exact dY)⟩⟩
lemma pD(k:N)[K k](s:aq)(j:A k)(f:ad k->R)(h:bR (M3) M1 1 f){z:E}(b:∀j':A k,2*O k^2<G j' (X (J j+O k•z))): dA (fun y=>f (D k s (J j+O k•y))) z/\U (C R (fun y=>f (D k s (J j+O k•y))) z) =O k*a8 f (D k s (J j+O k•z)):=by
 have d:=eP k;obtain⟨c,g⟩:=lY s h b;have a:ek (fun y:E=>J j+O k•y) (O k•ContinuousLinearMap.id R E) z:=((gB z).const_smul (O k)).const_add (J j);have e:=g.hasFDerivAt.comp z a;refine⟨e.differentiableAt,?_⟩;change (U (C R ((fun w=>f (D k s w))∘fun y=>J j+O k•y) z))=_
 rw[e.fderiv,show (C R (fun w=>f (D k s w)) (J j+O k•z)).comp (O k•ContinuousLinearMap.id R E) =O k•C R (fun w=>f (D k s w)) (J j+O k•z) by
  ext v;simp only[ir,smul_apply,uF,km],
  aT,aJ d.le,<-c]
lemma u7{e a:R}(w:∀u:E->R,aA u {z:E|2≤(U z)^2/\(U z)^2<49} → (∀z∈bb,dA u z) → aA (fun z=>U (C R u z)) bb → ah (fun z=>u z^2) bb → ah (fun z=>(U (C R u z))^2) bb → (∀y:E,2≤(U y)^2->bk u y=u y)/\aA (bk u) {y:E|(U y)^2<49}/\aj (c9 e u)/\(∀y:E,0≤c9 e u y)/\(∀y:E,(U y)^2<2->(U y)^2≠1/3->(U y)^2≠4/9 → dA (bk u) y/\U (C R (bk u) y)≤c9 e u y)/\ah (fun y=>bk u y^2) {y:E|(U y)^2<2}/\(∫y in {y:E|(U y)^2<2},bk u y^2≤a*∫z in bb,u z^2)/\ah (fun y=>c9 e u y^2) {y:E|(U y)^2<2}/\(∫y in {y:E|(U y)^2<2},c9 e u y^2≤a*∫z in bb,(U (C R u z))^2))(k:N)[K k](s:aq)(f:ad k->R)(hf:bR (M3) M1 1 f)(m:aA (fun x=>f (D k s x)) {x:E|∀j:A k,2*O k^2≤G j (X x)}){Mf Mg:R}(a3:∀q∈(c4:a9 (ad k)),U (f q)≤Mf)(a2:∀q∈(c4:a9 (ad k)),U (a8 f q)≤Mg)(j:A k): let d:A k->E->R:=fun j y=>f (D k s (J j+O k•y)); (∀y:E,2≤(U y)^2->bk (d j) y=d j y)/\aA (bk (d j)) {y:E|(U y)^2<49}/\aj (c9 e (d j))/\(∀y:E,0≤c9 e (d j) y)/\(∀y:E,(U y)^2<2->(U y)^2≠1/3->(U y)^2≠4/9 → dA (bk (d j)) y/\U (C R (bk (d j)) y)≤c9 e (d j) y)/\ah (fun y=>bk (d j) y^2) {y:E|(U y)^2<2}/\(∫y in {y:E|(U y)^2<2},bk (d j) y^2 ≤a*∫z in bb,d j z^2)/\ah (fun y=>c9 e (d j) y^2) {y:E|(U y)^2<2}/\(∫y in {y:E|(U y)^2<2},c9 e (d j) y^2 ≤a*∫z in bb,(U (C R (d j) z))^2):=by
 have o:=eP k;have g:=nR k;let d:A k->E->R:=fun j y=>f (D k s (J j+O k•y));have b:∀z∈bb,∀j':A k,2*O k^2<G j' (X (J j+O k•z)):=fun z n j'=>by
  obtain⟨_,hd,t⟩:=g j z n.2
  by_cases r:j'=j
  . subst r;rw[hd];nlinarith[n.1,ae o]
  . exact bF (by nlinarith[ae o]) (t j' r)
 have v:aA (d j) {z:E|2≤(U z)^2/\(U z)^2<49}:=m.comp (P.add (bI.const_smul (O k))).continuousOn fun z n j'=>by
  obtain⟨_,hd,t⟩:=g j z n.2
  by_cases r:j'=j
  . subst r;rw[hd];nlinarith[n.1,ae o]
  . exact b3 (by nlinarith[ae o]) (t j' r)
 have i:∀z∈bb,dA (d j) z/\U (C R (d j) z)=O k*a8 f (D k s (J j+O k•z)):=fun z n=>pD k s j f hf (b z n);have p:aA (fun z=>U (C R (d j) z)) bb:=((cD (c:=O k)).mul ((d7 hf).comp_continuousOn (sX k s j b))).congr fun z n=>(i z n).2;have l:aM bb:=nC.1;have a1:da (vR bb):=nC.2
 have ar:ah (fun z=>d j z^2) bb:=ji (μ:=vR bb) (eS (Mf^2)) (((v.mono fun z n=>⟨n.1.le,n.2⟩).pow 2).aestronglyMeasurable l) (be _ fun z=>by
  have hm:=a3 (D k s (J j+O k•z)) (eE _);rw[an] at hm;rw[aJ (aa _),<-ak]
  exact aK (bX _) hm 2)
 have ab:ah (fun z=>(U (C R (d j) z))^2) bb:=ji (μ:=vR bb) (eS ((O k*Mg)^2)) ((p.pow 2).aestronglyMeasurable l) ((dE l).mpr (be _ fun z n=>by
  have hm:=jv (by have h:=a2 (D k s (J j+O k•z)) (eE _);rwa[an] at h);rw[aJ (aa _),(i z n).2]
  exact aK (aI o.le (lZ f _)) (au hm o.le) 2))
 exact w (d j) v (fun z n=>(i z n).1) p ar ab
lemma tX(k:N)[K k](s:aq)(d1:R)(f:ad k->R)(hf:bR (M3) M1 1 f)(uj:A k->E->R)(Fe Ge:E->R)(a3:∀x:E,(∀j:A k,2*O k^2≤G j (X x))->Fe x=f (D k s x))(a2:∀x:E,(∀j:A k,2*O k^2<G j (X x))->Ge x=a8 f (D k s x))(q:∀(j:A k)(y:E),(U y)^2<2->(U y)^2≠1/3->(U y)^2≠4/9 → dA (bk (uj j)) y/\U (C R (bk (uj j)) y)≤c9 d1 (uj j) y)(c:∀(j:A k)(n:S->Z)(x:E),let b:E:=J j+tL fun i=>(n i:R);(U (x-b))^2<49*O k^2 → Fe x=bk (uj j) ((O k)⁻¹•(x-b))/\((U (x-b))^2<2*O k^2 → Ge x=(O k)⁻¹*c9 d1 (uj j) ((O k)⁻¹•(x-b))))(a:R->E)(i:S)(m:∀t,bg a (aU i (1:R)) t)(d2:∀t₁ t₂,a t₁ i-a t₂ i=t₁-t₂): ∃w:a9 R,w.Countable/\∀t,t∉w → dA (Fe∘a) t/\|aN (Fe∘a) t|≤Ge (a t):=by
 have e:=eP k;have v:=nr k;let ab:A k->(S->Z)->S->a9 R:=fun j n r=>{t:R|(U (a t-(J j+tL fun l=>(n l:R))))^2 =([(1/3:R),4/9,2].getD (r:N) 0)*O k^2};have p:∀j n r,(ab j n r).Countable:=fun j n r=>by
  set b:E:=J j+tL fun l=>(n l:R);set R2:R:=([(1/3:R),4/9,2].getD (r:N) 0)*O k^2;have c3:∀t:R,∑l∈ci.erase i,(a t l-b l)^2 =∑l∈ci.erase i,(a 0 l-b l)^2:=fun t=>cC rfl fun l hl=>by
   have dm:l≠i:=(ev.mp hl).1;have o:∀u:R,bg (fun τ=>a τ l) 0 u:=fun u=>by
    have:=(l'.mp (m u)) l;simpa[ra,dm] using this
   have dn:a t l=a 0 l:=is_const_of_deriv_eq_zero (fun u=>(o u).differentiableAt) (fun u=>(o u).deriv) t 0;rw[dn]
  set g:R:=R2 - ∑l∈ci.erase i,(a 0 l-b l)^2;set d:R:=b i-a 0 i;refine Set.Countable.mono (s₂:={d + √g,d - √g}) (fun t ht=>?_) (Set.toFinite _).countable;change (U (a t-b))^2=R2 at ht;rw[bC,b5 fY,<-eB ci (fun l:S=>(U ((a t-b) l))^2) (bQ i)] at ht;simp only[an,ak,dZ] at ht;rw[c3 t] at ht;have f2:a t i-b i=t-d:=by have:=d2 t 0;simp only[d];linarith
  have df:(t-d)^2 = √g^2:=by
   rw[b5 (by linarith[aa (a t i-b i)]),<-f2];linarith
  rcases lM.mp df with h|h
  . exact Set.mem_insert_iff.mpr (cI (by linarith))
  . exact Set.mem_insert_iff.mpr (cp (Set.mem_singleton_iff.mpr (by linarith)))
 refine⟨⋃ (j:A k) (n:S->Z) (r:S),ab j n r,oG fun j=>oG fun n=>oG fun r=>p j n r,fun t ht=>?_⟩;have gC:∀j n r,t∉ab j n r:=fun j n r h=>ht (c2.mpr ⟨j,c2.mpr ⟨n,c2.mpr ⟨r,h⟩⟩⟩);have b0:U (aU i (1:R):E)=1:=by simp
 by_cases a1:∀j:A k,2*O k^2<G j (X (a t))
 ·obtain⟨f1,hd⟩:=lY s hf a1
  have bf:Fe =ᶠ[𝓝 (a t)] fun x=>f (D k s x):=by
   filter_upwards[wc (ed k) a1] with x hx
   exact a3 x fun j=>(hx j).le
  have b1:ek Fe (C R (fun x=>f (D k s x)) (a t)) (a t):=hd.hasFDerivAt.congr_of_eventuallyEq bf;have hc:=b1.comp_hasDerivAt t (m t);have bi:Ge (a t)=a8 f (D k s (a t)):=a2 (a t) a1;refine⟨hc.differentiableAt,?_⟩;rw[hc.deriv,bi,f1,<-an];simpa[b0] using (C R (fun x=>f (D k s x)) (a t)).le_opNorm (aU i (1:R))
 ·push Not at a1;obtain⟨j,hj⟩:=a1
  obtain⟨n,e1⟩:=v j (a t) hj;set b:E:=J j+tL fun l=>(n l:R);have c1:(U (a t-b))^2≠2*O k^2:=by simpa[ab,b] using gC j n 2
  have z:(U (a t-b))^2<2*O k^2:=dr (e1.trans_le hj) c1;set y:E:=(O k)⁻¹•(a t-b);have b2:(U y)^2=(U (a t-b))^2/O k^2:=by
   rw[aT,aJ (bY.mpr e.le),aV,dQ,mU]
  have e2:(U y)^2<2:=by rw[b2,kc (ae e)];linarith
  have cV:(U y)^2≠1/3:=fun h=>gC j n 0 (by
   change (U (a t-b))^2=(1/3:R)*O k^2
   rw[b2,rB (ae e).ne'] at h;exact h)
  have d0:(U y)^2≠4/9:=fun h=>gC j n 1 (by
   change (U (a t-b))^2=(4/9:R)*O k^2
   rw[b2,rB (ae e).ne'] at h;exact h)
  obtain⟨f3,ar⟩:=q j y e2 cV d0;have dp:bW {x:E|(U (x-b))^2<49*O k^2}:=a' ((bI.sub P).norm.pow 2) P;have bf:Fe =ᶠ[𝓝 (a t)] fun x=>bk (uj j) ((O k)⁻¹•(x-b)):=by
   filter_upwards[wc dp (dJ z (by nlinarith[ae e]))] with x hx
   exact (c j n x hx).1
  have c0:bg (fun τ=>(O k)⁻¹•(a τ - b)) ((O k)⁻¹•aU i (1:R)) t:=((m t).sub_const b).const_smul (O k)⁻¹;have d3:(Fe∘a) =ᶠ[𝓝 t] (fun τ=>bk (uj j) ((O k)⁻¹•(a τ - b))):=(m t).continuousAt.eventually bf;have hc:=(f3.hasFDerivAt.comp_hasDerivAt t c0).congr_of_eventuallyEq d3;refine⟨hc.differentiableAt,?_⟩;rw[hc.deriv,(c j n (a t) (dJ z (by nlinarith[ae e]))).2 z,<-an,km,aT,aJ (bY.mpr e.le)];exact au (((C R (bk (uj j)) y).le_opNorm _).trans (by rw[b0,cz];exact ar)) (bY.mpr e.le)
lemma tW(k:N)[K k](s:aq)(g:R)(f:ad k->R)(hf:bR (M3) M1 1 f)(u:A k->E->R)(n:∀j,aj (c9 g (u j))): let d:A k->E->E:=fun j x=>tL fun i=>(x i-J j i)-(ch (x i-J j i):R);aj (fun x:E=>if h:∃j:A k,G j (X x)<2*O k^2 then (O k)⁻¹*c9 g (u h.choose) ((O k)⁻¹•d h.choose x) else if ∀j:A k,2*O k^2<G j (X x) then a8 f (D k s x) else 0):=by
 have p:=eP k;let d:A k->E->E:=fun j x=>tL fun i=>(x i-J j i)-(ch (x i-J j i):R);let Ge:E->R:=fun x=>if h:∃j:A k,G j (X x)<2*O k^2 then (O k)⁻¹*c9 g (u h.choose) ((O k)⁻¹•d h.choose x) else if ∀j:A k,2*O k^2<G j (X x) then a8 f (D k s x) else 0;change aj Ge;let r:A k->a9 E:=fun j=>{x:E|G j (X x)<2*O k^2};have a2:∀j,bW (r j):=fun j=>a' ((ii k j).comp iV) P;have o:∀j,aj (d j):=fun j=>by
  refine (g' 2 (fun _:S=>R)).measurable.comp (measurable_pi_lambda _ fun i=>?_);have h1:aj fun x:E=>x i-J j i:=(ba 2 _ i).measurable.sub bj;have b0:aj (fun t:R=>(ch t:R)):=by have:(fun t:R=>(ch t:R))=fun t=>((⌊t+1/2⌋:Z):R):=funext fun t=>ao _ (kr t);rw[this];exact (measurable_of_countable (fun z:Z=>(z:R))).comp ((show aj (Int.floor:R->Z) from measurable_to_countable' fun z=>by rw[show Int.floor ⁻¹' ({z}:a9 Z)=Set.Ico (z:R) ((z:R)+1) by ext;simp];exact measurableSet_Ico).comp (dC.add_const (1/2:R)))
  exact h1.sub (b0.comp h1)
 let a:E->R:=(ed k|>fun _=>{x:E|∀j:A k,2*O k^2<G j (X x)}).indicator fun x=>a8 f (D k s x)
 have v:aj a:=eN (ed k).measurableSet (fun b m=>by
  have hb:b9 k (X b)=0:=cH fun j _=>cd ((ce (ae p)).mpr (m j).le);have a1:b∈(al (o0 (k:=k)) b s).c.target:=⟨dG (by norm_num),by
  rw[hb];norm_num⟩
  exact (((d7 hf).continuousAt.comp (dt (al (o0 (k:=k)) b s) a1).continuousAt).congr (by
   filter_upwards[wc (ei.inter (ed k)) ⟨dG (by norm_num:(0:R)<1/4),m⟩] with x ⟨ab,a3⟩
   have y:b9 k (X x)=0:=cH fun j _=>cd ((ce (ae p)).mpr (a3 j).le);have b2:x∈(al (o0 (k:=k)) b s).c.target:=⟨ab,by
   rw[y];norm_num⟩;refine ao (a8 f) (Subtype.ext ?_);change ((al (o0 (k:=k)) b s).c.symm x).1=_;rw[(al (o0 (k:=k)) b s).s x b2];change _=(D k s x).1;unfold D;rw[bh (fun j=>(a3 j).le)];dsimp only[al,ax,b6,aD]
   simp only[cL,cX,y,dR,e',k4,cz])).continuousWithinAt)
 have l:Ge=a+∑j:A k,(r j).indicator (fun x=>(O k)⁻¹*c9 g (u j) ((O k)⁻¹•d j x)):=by
  ext x;simp only[jn,kX]
  by_cases e:∃j:A k,G j (X x)<2*O k^2
  ·have ar:a x=0:=bq (fun h=>by obtain⟨j,hj⟩:=e;linarith[h j]) _
   rw[ar,gg,jT e.choose]
   . have hx:x∈r e.choose:=e.choose_spec;rw[aG hx];simp only[Ge,bh e]
   ·intro j _ hne;refine bq (fun(hj:x∈r j)=>?_) _
    have _:G j (X x)<2*O k^2:=hj;have h3:=ef (o0 (k:=k));have hd:=f4 o0 hne.symm (X x) (dJ e.choose_spec (bF (by nlinarith[ae p]) (aK (by positivity) h3.le 2)));have bf:G j (X x)<2*O k^2:=hj;nlinarith[ae p]
   . intro h;exact gz (bQ _) h
  ·have h0:∀j:A k,(r j).indicator (fun x=>(O k)⁻¹*c9 g (u j) ((O k)⁻¹•d j x)) x=0:=fun j=>bq (show x∉r j from fun hj=>e ⟨j,hj⟩) _
   simp only[h0,vj,dU,Ge,fB e,a]
   by_cases b1:∀j:A k,2*O k^2<G j (X x)<;>simp[b1]
 have q:Ge=fun x=>a x+∑j:A k,(r j).indicator (fun w=>(O k)⁻¹*c9 g (u j) ((O k)⁻¹•d j w)) x:=by
  ext x;rw[l];simp only[jn,kX]
 rw[q];exact v.add (v5 ci fun j _=>(((n j).comp ((o j).const_smul (O k)⁻¹)).const_mul (O k)⁻¹).indicator (a2 j).measurableSet)
lemma sF(k:N)[K k](s:aq)(f:ad k->R)(l:bR (M3) M1 1 f): aA (fun x=>a8 f (D k s x)) {x:E|∀j:A k,2*O k^2<G j (X x)}:=fun x i=>by
 have a:=eP k;have m:b9 k (X x)=0:=cH fun j _=>cd ((ce (ae a)).mpr (i j).le);have d:x∈(al (o0 (k:=k)) x s).c.target:=⟨dG (by norm_num),by
 rw[m];norm_num⟩
 exact (((d7 l).continuousAt.comp (dt (al (o0 (k:=k)) x s) d).continuousAt).congr (by
  filter_upwards[wc (ei.inter (ed k)) ⟨dG (by norm_num:(0:R)<1/4),i⟩] with w ⟨h,b⟩
  have e:b9 k (X w)=0:=cH fun j _=>cd ((ce (ae a)).mpr (b j).le);have g:w∈(al (o0 (k:=k)) x s).c.target:=⟨h,by
  rw[e];norm_num⟩;refine ao (a8 f) (Subtype.ext ?_);change ((al (o0 (k:=k)) x s).c.symm w).1=(D k s w).1;rw[(al (o0 (k:=k)) x s).s w g];unfold D;rw[bh (fun j=>(b j).le)];dsimp only[al,ax,b6,aD]
  simp only[cL,cX,e,dR,e',k4,cz])).continuousWithinAt
lemma u5(k:N)[K k](s:aq)(f:ad k->R)(t:bR (M3) M1 1 f){i m:E->R}(d:ds i)(c:ds m)(b:∀x,(∀j:A k,2*O k^2<G j (X x))->i x=f (D k s x))(a:∀x,(∀j:A k,2*O k^2<G j (X x))->m x=a8 f (D k s x))(g:aE i){p r:R}(o:∀q∈(c4:a9 (ad k)),U (f q)≤p)(l:∀q∈(c4:a9 (ad k)),U (a8 f q) ≤ r): (∫x in cM k,i x^2=∫x in ai k,|f (D k s x)| ^ 2)/\(∫x in cM k,m x^2=∫x in ai k,a8 f (D k s x)^2):=⟨(nB (g.pow 2).continuousOn (fun x n=>ao (·^2) (d x n)) ⟨p^2,fun x e=>by
 dsimp only[lf];rw[dP (aa _),b x e,<-ak];have h:=o (D k s x) (eE _);rw[an] at h
 exact aK (bX _) h 2⟩).trans
 (cZ (dv k).measurableSet fun x e=>by
  dsimp only[lf];rw[ak,b x e.2]),
 (nB (((sF k s f t).pow 2).congr fun x e=>ao (·^2) (a x e)) (fun x n=>ao (·^2) (c x n)) ⟨r^2,fun x e=>by
  rw[dP (aa _),a x e,<-ak];have h:=l (D k s x) (eE _);rw[an] at h
  exact aK (bX _) h 2⟩).trans
  (cZ (dv k).measurableSet fun x e=>ao (·^2) (a x e.2))⟩
lemma px: ∃C_ext:R,1≤C_ext/\∀(k:N) [K k](s:aq) (f:ad k->R),bR (M3) M1 1 f → ∃Fe w:E->R,ds Fe/\ds w/\aE Fe/\aj w/\(∀x,0≤w x)/\eo Fe w c4/\(∀x:E,(∀j:A k,2*O k^2≤G j (X x)) → Fe x=f (D k s x))/\ah (fun x=>Fe x^2) a5/\ah (fun x=>w x^2) a5/\(∫x in a5,Fe x^2 ≤C_ext*∫x in ai k,|f (D k s x)| ^ 2)/\(∫x in a5,w x^2 ≤C_ext*∫x in ai k,a8 f (D k s x)^2)/\(|(∫x in a5,Fe x) - ∫x in ai k,f (D k s x)| ^ 2 ≤C_ext*O k^2*∫x in a5,Fe x^2):=by
 obtain⟨h8,p,s3,s1,l0⟩:=sP;refine⟨max (1+p) 64,b3 (by norm_num) (cE _ _),fun k hk s f hf=>?_⟩;have d:=eP k;have q':(0:R)<k:=kP
 have s0:7*O k<1/(3*(k:R)):=
  calc
   7*O k≤7*(1/(100*(k:R))):=au (cW (o0 (k:=k))) (by norm_num)
   _<1/(3*(k:R)):=by
    rw[eX,eJ (by positivity) (by positivity)];linarith
 have kd:7*O k<1/(2*(k:R)):=
  calc
   7*O k≤7*(1/(100*(k:R))):=au (cW (o0 (k:=k))) (by norm_num)
   _<1/(2*(k:R)):=by
    rw[eX,eJ (by positivity) (by positivity)];linarith
 have s2:7*O k<1/4:=kd.trans (ib (by norm_num) (by linarith[show (10:R)≤k from by exact_mod_cast o0]));have ar:∀(x:E)(n:S->Z),X (x+tL fun i=>(n i:R))=X x:=fun x n=>funext fun i=>(d8 _ _).mpr ⟨n i,by simp⟩;have b1:∀(x:E)(n:S->Z),(∀j:A k,2*O k^2≤G j (X x)) → D k s (x+tL fun i=>(n i:R))=D k s x:=fun x n mf=>by
  have c3:∀j:A k,2*O k^2 ≤G j (X (x+tL fun i=>(n i:R))):=fun j=>(ar x n).symm▸mf j;apply Subtype.ext;simp only[D,bh mf,bh c3];exact Prod.ext (ar x n) rfl
 have b2:aA (fun x=>f (D k s x)) {x:E|∀j:A k,2*O k^2≤G j (X x)}:=fun m hR=>by
  have hw:∀x∈bw m (1/4),(∀j:A k,2*O k^2≤G j (X x)) → x∈(al (o0 (k:=k)) m s).c.target/\D k s x=aD ((al (o0 (k:=k)) m s).c.symm x):=fun x i3 hV=>by
   have hb:b9 k (X x)=0:=cH fun j _=>cd ((ce (ae d)).mpr (hV j));have hd:x∈(al (o0 (k:=k)) m s).c.target:=⟨i3,by
   rw[hb];norm_num⟩;refine⟨hd,Subtype.ext ?_⟩;have nu:=(al (o0 (k:=k)) m s).s x hd;change (D k s x).1=((al (o0 (k:=k)) m s).c.symm x).1;have p3:(D k s x).1=(X x,a7 s*O k):=by unfold D;rw[bh hV];rfl
   have r2:(al (o0 (k:=k)) m s).l x=b6 k s x:=rfl;rw[p3,nu,r2];simp[ax,b6,hb,cL,cX]
  have hc:dl (fun x=>f (aD ((al (o0 (k:=k)) m s).c.symm x))) m:=hf.continuous.continuousAt.comp (dt (al (o0 (k:=k)) m s) (hw m (dG (by norm_num)) hR).1).continuousAt
  exact (hc.continuousWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr (by
   filter_upwards[Metric.ball_mem_nhds m (by norm_num:(0:R)<1/4)] with x i3 hV
   exact ao f (hw x i3 hV).2))
   (ao f (hw m (dG (by norm_num)) hR).2))
 obtain⟨Mf,j2⟩:=wa iL hf.continuous.continuousOn;obtain⟨Mg,hT⟩:=wa iL (d7 hf).continuousOn;have v:=nR k;let uj:A k->E->R:=fun j y=>f (D k s (J j+O k•y));have e:=u7 l0 k s f hf b2 j2 hT;let c1:A k->E->E:=fun j x=>tL fun i=>(x i-J j i)-(ch (x i-J j i):R);have f1:∀(j:A k)(n:S->Z)(x:E),(∀i:S,|x i-(J j i+(n i:R))| < 1/2) → c1 j x=x-(J j+tL fun i=>(n i:R)):=fun j n x hx=>by
  ext i;have h1:x i-J j i=(x i-(J j i+(n i:R)))+(n i:Z):=by
   push_cast;ring
  have nv:ch (x i-(J j i+(n i:R)))=0:=by rw[kr];exact Int.floor_eq_iff.mpr (by have:=ct.mp (hx i);exact⟨by push_cast;linarith,by
  push_cast;linarith⟩)
  simp only[c1,bV,dZ,dd];rw[h1,kr,show (x i-(J j i+(n i:R)))+(n i:R)+1/2=((x i-(J j i+(n i:R)))+1/2)+(n i:R) by ring,qG,<-kr,nv,gg];push_cast;ring
 let Fe:E->R:=fun x=>if h:∃j:A k,G j (X x)<2*O k^2 then bk (uj h.choose) ((O k)⁻¹•c1 h.choose x) else f (D k s x);let w:E->R:=fun x=>if h:∃j:A k,G j (X x)<2*O k^2 then (O k)⁻¹*c9 h8 (uj h.choose) ((O k)⁻¹•c1 h.choose x) else if ∀j:A k,2*O k^2<G j (X x) then a8 f (D k s x) else 0;have a1:∀(j:A k)(n:S->Z)(x:E),let cn:E:=J j+tL fun i=>(n i:R);(U (x-cn))^2<49*O k^2 → Fe x=bk (uj j) ((O k)⁻¹•(x-cn))/\((U (x-cn))^2<2*O k^2 → w x=(O k)⁻¹*c9 h8 (uj j) ((O k)⁻¹•(x-cn))):=by
  intro j n x cn n3;set y:E:=(O k)⁻¹•(x-cn);have dp:(U y)^2<49:=by
   rw[aT,aJ (bY.mpr d.le),aV,dQ];exact (el (ae d)).mpr (by linarith)
  have m1:J j+O k•y +(tL fun i=>(n i:R))=x:=by
   simp only[y,dW d.ne',cn];abel
  have hK:X x=X (J j+O k•y):=by rw[<-m1,ar]
  obtain⟨_,hd,dn⟩:=v j y dp;have hh:c1 j x=x-cn:=f1 j n x fun i=>aW (by simpa[cn,an,oR] using de (x-cn) i) ((bu (by linarith:(U (x-cn))^2<(7*O k)^2) (by positivity)).trans (by linarith));have hn:∀j':A k,G j' (X x)<2*O k^2->j'=j:=fun j' hS=>by
   by_contra dm
   have:=dn j' dm;rw[<-hK] at this;nlinarith[ae d]
  by_cases h2:(U y)^2<2
  ·have b0:∃j':A k,G j' (X x)<2*O k^2:=⟨j,by rw[hK,hd];nlinarith[ae d]⟩
   have h9:b0.choose=j:=hn b0.choose b0.choose_spec;refine⟨?_,fun _=>?_⟩
   . simp only[Fe,bh b0,h9,hh];rfl
   . simp only[w,bh b0,h9,hh];rfl
  ·have i1:2≤(U y)^2:=cF.mp h2
   have ab:¬∃j':A k,G j' (X x)<2*O k^2:=by
    rintro⟨j',hS⟩;have p0:=hn j' hS;subst p0;have h1:G j' (X x)=O k^2*(U y)^2:=by rw[hK,hd]
    linarith[au i1 (ae d).le]
   have ih:∀j':A k,2*O k^2≤G j' (X (J j+O k•y)):=fun j'=>by
    by_cases ho:j'=j
    . subst ho;rw[hd];nlinarith[ae d]
    . exact b3 (by nlinarith[ae d]) (dn j' ho)
   refine⟨?_,fun lo=>gz (show (U y)^2<2 by
    rw[aT,aJ (bY.mpr d.le),aV,dQ]
    exact (el (ae d)).mpr (by linarith)) h2⟩
   simp only[Fe,fB ab];rw[(e j).1 y i1];dsimp only[uj];rw[<-b1 _ n ih,m1]
 have a2:∀x:E,(∀j:A k,2*O k^2≤G j (X x)) → Fe x=f (D k s x):=fun x hx=>fB (by rintro⟨j,hj⟩;linarith[hx j]);have d2:∀(j:A k)(x:E)(n:S->Z),c1 j (x+tL fun i=>(n i:R))=c1 j x:=fun j x n=>by
  ext l;simp only[c1,bV,dd];have hr:ch (x l+(n l:R)-J j l)=ch (x l-J j l)+n l:=by
   rw[kr,show x l+(n l:R)-J j l+1/2=(x l-J j l+1/2)+(n l:R) by ring,qG,<-kr]
  rw[hr];push_cast;ring
 have bf:ds Fe:=fun x n=>by
  have c0:X (x+tL fun i=>(n i:R))=X x:=ar x n
  by_cases b0:∃j:A k,G j (X x)<2*O k^2
  ·have u:∃j:A k,G j (X (x+tL fun i=>(n i:R)))<2*O k^2:=by rwa[c0]
   have h9:u.choose=b0.choose:=by
    by_contra dm
    set j1:=u.choose;have h0:G j1 (X (x+tL fun i=>(n i:R)))<2*O k^2:=u.choose_spec;have h1:G j1 (X x)<2*O k^2:=c0▸h0;have h3:=ef (o0 (k:=k));have hd:=f4 o0 dm (X x) (dJ h1 (bF (by nlinarith[ae d]) (aK (by positivity) h3.le 2)));nlinarith[b0.choose_spec,ae d]
   simp only[Fe,bh b0,bh u];rw[h9,d2]
  ·have u:¬∃j:A k,G j (X (x+tL fun i=>(n i:R)))<2*O k^2:=by rwa[c0]
   have ih:∀j:A k,2*O k^2≤G j (X x):=fun j=>ga fun h=>b0 ⟨j,h⟩;simp only[Fe,fB b0,fB u,b1 x n ih]
 have d0:ds w:=fun x n=>by
  have c0:X (x+tL fun i=>(n i:R))=X x:=ar x n
  by_cases b0:∃j:A k,G j (X x)<2*O k^2
  ·have u:∃j:A k,G j (X (x+tL fun i=>(n i:R)))<2*O k^2:=by rwa[c0]
   have h9:u.choose=b0.choose:=by
    by_contra dm
    set j1:=u.choose;have h0:G j1 (X (x+tL fun i=>(n i:R)))<2*O k^2:=u.choose_spec;have h1:G j1 (X x)<2*O k^2:=c0▸h0;have h3:=ef (o0 (k:=k));have hd:=f4 o0 dm (X x) (dJ h1 (bF (by nlinarith[ae d]) (aK (by positivity) h3.le 2)));nlinarith[b0.choose_spec,ae d]
   simp only[w,bh b0,bh u];rw[h9,d2]
  ·have u:¬∃j:A k,G j (X (x+tL fun i=>(n i:R)))<2*O k^2:=by rwa[c0]
   have i2:(∀j:A k,2*O k^2<G j (X (x+tL fun i=>(n i:R)))) ↔(∀j:A k,2*O k^2<G j (X x)):=by simp only[c0]
   simp only[w,fB b0,fB u]
   by_cases c3:∀j:A k,2*O k^2<G j (X x)
   . rw[cu (i2.mpr c3),cu c3,b1 x n fun j=>(c3 j).le]
   . rw[e0 (mt i2.mp c3),e0 c3]
 have h7:=nr k;have g:aE Fe:=mT.mpr fun m=>by
  by_cases c3:∀j:A k,2*O k^2<G j (X m)
  ·exact ((b2.mono fun x (hx:∀j,2*O k^2<G j (X x)) j=>(hx j).le).continuousAt (wc (ed k) c3)).congr (by
    filter_upwards[wc (ed k) c3] with x hx
    exact (a2 x fun j=>(hx j).le).symm)
  ·push Not at c3;obtain⟨j,hj⟩:=c3
   obtain⟨n,p1⟩:=h7 j m hj;set cn:E:=J j+tL fun i=>(n i:R);have n3:(U (m-cn))^2<49*O k^2:=by rw[p1];nlinarith[ae d]
   have p':bW {x:E|(U (x-cn))^2<49*O k^2}:=a' ((bI.sub P).norm.pow 2) P;have dp:(U ((O k)⁻¹•(m-cn)))^2<49:=by
    rw[aT,aJ (bY.mpr d.le),aV,dQ];exact (el (ae d)).mpr (by linarith)
   have h1:dl (bk (uj j)) ((O k)⁻¹•(m-cn)):=((e j).2.1).continuousAt (wc (a' (bs.pow 2) P) dp);have h2:dl (fun x:E=>(O k)⁻¹•(x-cn)) m:=((bI.sub P).const_smul (O k)⁻¹).continuousAt;have pq:dl (fun x:E=>bk (uj j) ((O k)⁻¹•(x-cn))) m:=h1.comp_of_eq h2 rfl;exact pq.congr (by filter_upwards[wc p' n3] with x hx using (a1 j n x hx).1.symm)
 have gK:∀x,0≤w x:=fun x=>by
  dsimp only[w];split_ifs with h1 h2
  . exact aI (bY.mpr d.le) ((e h1.choose).2.2.2.1 _)
  . exact lZ f _
  . exact bz
 have o:aj w:=tW k s h8 f hf uj (fun j=>(e j).2.2.1)
 have f3:=tX k s h8 f hf uj Fe w a2 (fun x hs=>by
  have ab:¬∃j:A k,G j (X x)<2*O k^2:=by rintro⟨j,hj⟩;linarith[hs j]
  simp only[w,fB ab,cu hs])
  (fun j=>(e j).2.2.2.2.1) a1
 have n1:eo Fe w c4:=⟨g.continuousOn,o,gK,fun b c=>by
  obtain⟨d1,hN,hE⟩:=f3 (fun t=>B t b c) 0 (fun t=>by convert pH b c t;ext l;fin_cases l<;>simp[B])
   (fun _ _=>by simp[B])
  exact⟨d1,hN,fun t ht _=>hE t ht⟩,
  fun a c=>by
   obtain⟨d1,hN,hE⟩:=f3 (fun t=>B a t c) 1 (fun t=>by convert pI a c t;ext l;fin_cases l<;>simp[B])
    (fun _ _=>by simp[B])
   exact⟨d1,hN,fun t ht _=>hE t ht⟩,
  fun a b=>by
   obtain⟨d1,hN,hE⟩:=f3 (fun t=>B a b t) 2 (fun t=>by convert nz a b t;ext l;fin_cases l<;>simp[B])
    (fun _ _=>by simp[B])
   exact⟨d1,hN,fun t ht _=>hE t ht⟩⟩
 let B2:A k->a9 E:=fun j=>{x:E|(U (x-J j))^2<2*O k^2};let df:A k->a9 E:=fun j=>{x:E|2*O k^2<(U (x-J j))^2/\(U (x-J j))^2<49*O k^2};have mi:∀j,bW (B2 j):=fun j=>a' ((bI.sub P).norm.pow 2) P;have j3:∀j,bW (df j):=fun j=>(a' P ((bI.sub P).norm.pow 2)).inter (a' ((bI.sub P).norm.pow 2) P);have gf:(tL fun _:S=>((0:Z):R))=(0:E):=by
  ext i;simp
 have n2:∀j,B2 j⊆cc k:=fun j x hx=>by
  have dp:(U ((O k)⁻¹•(x-J j)))^2<49:=by
   rw[aT,aJ (bY.mpr d.le),aV,dQ];exact (el (ae d)).mpr (dJ hx (by nlinarith[ae d]))
  simpa[dW d.ne'] using (v j _ dp).1
 have r:∀j,df j⊆cM k:=fun j x hx=>by
  set y:E:=(O k)⁻¹•(x-J j);have dp:(U y)^2=(U (x-J j))^2/O k^2:=by
   rw[aT,aJ (bY.mpr d.le),aV,dQ,mU]
  have p2:J j+O k•y=x:=by simp[y,dW d.ne']
  obtain⟨m2,hd,dn⟩:=v j y (by rw[dp,kc (ae d)];linarith[hx.2]);rw[p2] at m2 hd dn;refine⟨m2,fun j'=>?_⟩
  by_cases ho:j'=j
  . subst ho;rw[hd,dp,n7 _ (ae d).ne'];exact hx.1
  . exact bF (by nlinarith[ae d]) (dn j' ho)
 have d3:=tV k;have he:eH (Function.onFun dO B2):=fun hv hu dm=>ej.mpr fun x (h1:(U (x-J hv))^2<2*O k^2) (h2:(U (x-J hu))^2<2*O k^2)=>ej.mp (d3 dm) (show (U (x-J hv))^2<49*O k^2 by nlinarith[ae d]) (show (U (x-J hu))^2<49*O k^2 by nlinarith[ae d]);have f2:eH (Function.onFun dO df):=fun hv hu dm=>ej.mpr fun _ h1 h2=>ej.mp (d3 dm) h1.2 h2.2;have f':(cM k∪⋃ j:A k,B2 j:a9 E) =ᵐ[M] cc k:=u4 k;have cV:=u0 k;have e2:∀j,(fun y=>J j+O k•y) '' {y:E|(U y)^2<2}=B2 j:=fun j=>by
  ext x;constructor
  ·rintro⟨y,hy,rfl⟩
   change (U (J j+O k•y-J j))^2<2*O k^2;rw[c',aT,aJ d.le,aV];have:(U y)^2<2:=hy;nlinarith[ae d]
  ·intro hx;refine⟨(O k)⁻¹•(x-J j),?_,by simp[dW d.ne']⟩
   change (U ((O k)⁻¹•(x-J j)))^2<2;rw[aT,aJ (bY.mpr d.le),aV,dQ];exact (el (ae d)).mpr (by change (U (x-J j))^2<_ at hx;linarith)
 have q:∀j,(fun y=>J j+O k•y) '' bb=df j:=fun j=>by
  ext x;constructor
  ·rintro⟨y,⟨h1,h2⟩,rfl⟩
   change 2*O k^2<(U (J j+O k•y-J j))^2/\(U (J j+O k•y-J j))^2<49*O k^2;rw[c',aT,aJ d.le,aV];exact⟨by nlinarith[ae d],by nlinarith[ae d]⟩
  ·rintro⟨h1,h2⟩
   refine⟨(O k)⁻¹•(x-J j),?_,by simp[dW d.ne']⟩;change 2<(U ((O k)⁻¹•(x-J j)))^2/\(U ((O k)⁻¹•(x-J j)))^2<49;rw[aT,aJ (bY.mpr d.le),aV,dQ];exact⟨(lt_inv_mul_iff₀ (ae d)).mpr (by linarith),(el (ae d)).mpr (by linarith)⟩
 have bi:aM {y:E|(U y)^2<(2:R)}:=(a' (bs.pow 2) P).measurableSet;have a3:aM bb:=((a' P (bs.pow 2)).inter (a' (bs.pow 2) P)).measurableSet
 have m3:da (vR (cM k)):=⟨by
  rw[co]
  exact aW (bH (fun x hx i=>bl (hx.1 i) : cM k⊆aB (fun _=>-(1/(2*(k:R)))) (fun _=>1-1/(2*(k:R))))) (by change M (aB (fun _=>-(1/(2*(k:R)))) (fun _=>1-1/(2*(k:R))))<⊤;rw[cf (fun _=>by norm_num)];exact dY)⟩
 have h':aM (cM k):=((tg k).inter (ed k)).measurableSet
 have hg:ah (fun x=>Fe x^2) (cM k):=(g.pow 2).continuousOn.integrableOn_compact (dK (fun _=>-(1/(2*(k:R)))) (fun _=>1-1/(2*(k:R))))
  |>.mono_set fun x hx i=>bl (hx.1 i)
 have hP:ah (fun x=>w x^2) (cM k):=ji (eS (Mg^2)) (o.pow_const 2).aestronglyMeasurable ((dE h').mpr (be _ fun x hx=>by
  have ab:¬∃j:A k,G j (X x)<2*O k^2:=fun⟨j,hj⟩=>by linarith[hx.2 j]
  have hF:w x=a8 f (D k s x):=by simp[w,fB ab,hx.2]
  rw[aJ (aa _),hF,<-ak]
  exact aK (bX _) (by simpa using hT _ (eE _)) 2))
 have:da (vR bb):=nC.2;have hM:∀j,ah (fun x=>Fe x^2) (B2 j)/\ ∫x in B2 j,Fe x^2≤p*∫x in df j,Fe x^2:=fun j=>by
  have gw:∀y∈({y:E|(U y)^2<(2:R)}:a9 E),Fe (J j+O k•y)^2=bk (uj j) y^2:=fun y hy=>by
   have h6:J j+(tL fun _:S=>((0:Z):R))=J j:=by
    rw[gf,dU]
   have h1:=(a1 j (fun _=>0) (J j+O k•y) (by
    rw[h6,c',aT,aJ d.le,aV]
    change (U y)^2<2 at hy;nlinarith[ae d])).1
   rw[h6,c',ju d.ne'] at h1;rw[h1]
  have hC:ah (fun y=>Fe (J j+O k•y)^2) {y:E|(U y)^2<2}:=(e j).2.2.2.2.2.1.congr_fun (fun y hy=>(gw y hy).symm) bi;obtain⟨h2,h1⟩:=cV j _ bi (fun x=>Fe x^2) (g.pow 2).measurable (fun _=>aa _) hC;rw[e2 j] at h1 h2;refine⟨h2,?_⟩;rw[h1,cZ bi gw]
  have hq:ah (fun z=>Fe (J j+O k•z)^2) bb:=ji (eS (Mf^2)) (((g.pow 2).comp (P.add (bI.const_smul (O k)))).continuousOn.aestronglyMeasurable a3) ((dE a3).mpr (be _ fun z hz=>by
   rw[aJ (aa _),a2 _ fun j'=>((r j (q j▸ew _ hz)).2 j').le,<-ak];have hm:=j2 (D k s (J j+O k•z)) (eE _);rw[an] at hm
   exact aK (bX _) hm 2))
  have ha:=(cV j bb a3 (fun x=>Fe x^2) (g.pow 2).measurable (fun _=>aa _) hq).2;rw[q j] at ha;have hL:∀z∈bb,Fe (J j+O k•z)^2=uj j z^2:=fun z hz=>by
   rw[a2 _ fun j'=>((r j (q j▸ew _ hz)).2 j').le]
  rw[cZ a3 hL] at ha
  calc
   O k^3*∫y in {y:E|(U y)^2<2},bk (uj j) y^2 ≤ O k^3*(p*∫z in bb,uj j z^2):=au (e j).2.2.2.2.2.2.1 (by positivity)
   _=p*∫x in df j,Fe x^2:=by rw[ha];ring
 have hB:∀j,ah (fun x=>w x^2) (B2 j)/\ ∫x in B2 j,w x^2≤p*∫x in df j,w x^2:=fun j=>by
  have gP:∀y∈({y:E|(U y)^2<(2:R)}:a9 E),w (J j+O k•y)^2=(O k)⁻¹^2*c9 h8 (uj j) y^2:=fun y hy=>by
   have lo:(U ((J j+O k•y)-J j))^2<2*O k^2:=by
    simp only[c',aT,aJ d.le,aV];change (U y)^2<2 at hy;nlinarith[ae d]
   have h6:J j+(tL fun _:S=>((0:Z):R))=J j:=by
    rw[gf,dU]
   have h1:=(a1 j (fun _=>0) (J j+O k•y) (by rw[h6];linarith[ae d])).2 (by rwa[h6]);rw[h6,c',ju d.ne'] at h1;rw[h1,aV]
  have hC:ah (fun y=>w (J j+O k•y)^2) {y:E|(U y)^2<2}:=vy ((e j).2.2.2.2.2.2.2.1.const_mul ((O k)⁻¹^2)) (fun y hy=>(gP y hy).symm) bi;obtain⟨h2,h1⟩:=cV j _ bi (fun x=>w x^2) (o.pow_const 2) (fun _=>aa _) hC;rw[e2 j] at h1 h2;refine⟨h2,?_⟩;rw[h1,cZ bi gP,db]
  have hq:ah (fun z=>w (J j+O k•z)^2) bb:=ji (eS (Mg^2)) (((o.pow_const 2).comp (bj.add (dC.const_smul (O k)))).aestronglyMeasurable) ((dE a3).mpr (be _ fun z hz=>by
   have h4:=(r j (q j▸ew _ hz)).2;have ab:¬∃j':A k,G j' (X (J j+O k•z))<2*O k^2:=fun⟨j',hS⟩=>by linarith[h4 j']
   have hF:w (J j+O k•z)=a8 f (D k s (J j+O k•z)):=by
    dsimp only[w];rw[fB ab,cu h4]
   rw[aJ (aa _),hF,<-ak];have hm:=hT (D k s (J j+O k•z)) (eE _);rw[an] at hm
   exact aK (bX _) hm 2))
  have ha:=(cV j bb a3 (fun x=>w x^2) (o.pow_const 2) (fun _=>aa _) hq).2;rw[q j] at ha;have hl:∀z∈bb,(U (C R (uj j) z))^2 =O k^2*w (J j+O k•z)^2:=fun z hz=>by
   have h4:=(r j (q j▸ew _ hz)).2;have rf:=(pD k s j f hf h4).2;have ab:¬∃j':A k,G j' (X (J j+O k•z))<2*O k^2:=fun⟨j',hS⟩=>by linarith[h4 j']
   have hF:w (J j+O k•z)=a8 f (D k s (J j+O k•z)):=by
    dsimp only[w];rw[fB ab,cu h4]
   change (U (C R (fun y=>f (D k s (J j+O k•y))) z))^2=_;rw[rf,hF,aV]
  calc
   O k^3*((O k)⁻¹^2*∫y in {y:E|(U y)^2<2},c9 h8 (uj j) y^2) ≤ O k^3*((O k)⁻¹^2*(p*∫z in bb,(U (C R (uj j) z))^2)):=au (au (e j).2.2.2.2.2.2.2.2
    (by positivity)) (by positivity)
   _=p*(O k^3*∫z in bb,w (J j+O k•z)^2):=by
    rw[cZ a3 hl,db];field_simp
   _=p*∫x in df j,w x^2:=by rw[ha]
 have e1:=tZ k p (by linarith) v B2 df mi j3 he f2 r (fun _=>rfl) h' f';obtain⟨g0,hi⟩:=e1 _ (g.pow 2).measurable (fun x n=>ao (·^2) (bf x n)) (fun _=>aa _) hg hM;obtain⟨hZ,hA⟩:=e1 _ (o.pow_const 2) (fun x n=>ao (·^2) (d0 x n)) (fun _=>aa _) hP hB;have hU:∀x,(∀j:A k,2*O k^2<G j (X x)) → w x=a8 f (D k s x):=fun x hx=>by
  have ab:¬∃j:A k,G j (X x)<2*O k^2:=fun⟨j,hj⟩=>by linarith[hx j]
  dsimp only[w];rw[fB ab,cu hx]
 obtain⟨hQ,hp⟩:=u5 k s f hf bf d0 (fun x hx=>a2 x fun j=>(hx j).le) hU g j2 hT;have j0:=tY k s f hf.continuous Fe bf g a2 g0 v f';exact⟨Fe,w,bf,d0,g,o,gK,n1,a2,g0,hZ,(hQ▸hi).trans (c8 (cJ _ _) iY),(hp▸hA).trans (c8 (cJ _ _) iY),j0.trans (c8 (c8 (cE _ _) (by positivity)) iY)⟩
lemma nV:M a5=1/\da (vR a5):=by
 have a:M a5=1:=by
  unfold a5;rw[cf (lo:=0) (hi:=1) (fun _=>bN),d9];norm_num
 exact⟨a,⟨by rw[co,a];exact oe⟩⟩
lemma iW{g:E->R}(b:aE g):ah g a5:=by
 have:da (vR a5):=nV.2;obtain⟨a,c⟩:=wa (dK (0:S->R) 1) b.continuousOn;exact l3 b.aestronglyMeasurable a ((dE (bK _ _)).mpr (be _ c))
lemma pm{k:N}[K k]: let m:A k->a9 E:=fun j=>{x:E|2*O k^2<(U (x-J j))^2/\(U (x-J j))^2<9*O k^2};(∀j,bW (m j))/\(∀j,m j⊆cM k)/\eH (Function.onFun dO m):=by
 intro m;have d:=eP k;have c:(0:R)<k:=kP;have h3:=ef (o0 (k:=k));have g:3*O k<1/(2*(k:R)):=h3.trans (ib (by positivity) (by linarith));have ho:∀j,bW (m j):=fun j=>(a' P ((bI.sub P).norm.pow 2)).inter (a' ((bI.sub P).norm.pow 2) P);have p:∀j,m j⊆cM k:=fun j x z=>by
  have hn:U (x-J j)<3*O k:=bu (show (U (x-J j))^2<(3*O k)^2 by nlinarith[z.2]) (by positivity);refine⟨fun i=>?_,fun j'=>?_⟩
  ·have q:=ct.mp (aW (an _▸de (x-J j) i) (hn.trans g))
   have h0:0≤J j i:=by simp[J];positivity
   have u:((j i:N):R)+1≤k:=by exact_mod_cast (j i).isLt
   have a2:J j i≤1-1/(k:R):=by
    change ((j i:N):R)/(k:R)≤1-1/(k:R);rw[kk,<-k9,g6 c];exact u
   have v:1/(k:R)=2*(1/(2*(k:R))):=by ring
   have b0 : -(1/(2*(k:R)))<x i-J j i:=q.1;have ab:x i-J j i<1/(2*(k:R)):=q.2;exact⟨by linarith,by linarith⟩
  ·set y:E:=(O k)⁻¹•(x-J j)
   have w:J j+O k•y=x:=by simp[y,dW d.ne']
   have s:U y<3:=by
    rw[aT,aJ (bY.mpr d.le)];exact (el d).mpr (by linarith)
   have hd:=er o0 j y (s.trans (by norm_num));rw[w,aT,aJ (bY.mpr d.le),aV,dQ,eW (ae d).ne'] at hd
   by_cases o:j'=j
   . subst o;rw[hd];exact z.1
   ·have t:G j (X x)<(1/(3*(k:R)))^2:=by
     rw[hd];exact (show (U (x-J j))^2<(3*O k)^2 by nlinarith[z.2]).trans (eY h3 (by positivity) (by norm_num))
    exact bF (show 2*O k^2<(3*O k)^2 by nlinarith[ae d]) ((aK (by positivity) h3.le 2).trans (f4 o0 (Ne.symm o) _ t))
 have l:eH (Function.onFun dO m):=fun b a r=>ej.mpr fun x h1 h2=>by
  have n1:U (x-J b)<3*O k:=bu (show _<(3*O k)^2 by nlinarith[h1.2]) (by positivity);have n2:U (x-J a)<3*O k:=bu (show _<(3*O k)^2 by nlinarith[h2.2]) (by positivity);have n:U (J b-J a)<6*O k:=by
   have:=iR (x-J a) (x-J b);rw[show (x-J a)-(x-J b)=J b-J a by abel] at this;linarith
  have a1:∃i,b i≠a i:=by by_contra e;push Not at e;exact r (funext e)
  obtain⟨i,q⟩:=a1;have ar:1/(k:R)≤|J b i-J a i|:=by
   have f:(1:R)≤|((b i:N):R)-((a i:N):R)|:=by
    have:(b i:N)≠(a i:N):=Fin.val_ne_of_ne q;rcases fE this with h|h
    ·have h':((b i:N):R)+1≤(a i:N):=by exact_mod_cast h
     rw[eI (by linarith)];linarith
    ·have h':((a i:N):R)+1≤(b i:N):=by exact_mod_cast h
     rw[bx (by linarith)];linarith
   change 1/(k:R)≤|((b i:N):R)/k-((a i:N):R)/k|;rw[<-ni,hX,bx c];exact g5 f c.le
  have b1 : |J b i-J a i| < 6*O k:=(an _▸de (J b-J a) i).trans_lt n;have a3:6*O k<1/(k:R):=by linarith[show 2*(1/(3*(k:R)))<1/(k:R) by rw[show 2*(1/(3*(k:R)))=(2/3)*(1/(k:R)) by ring];linarith[sk.mpr c]]
  linarith
 exact⟨ho,p,l⟩
lemma ua{b a:R}(t:0<b)(d0:1≤a)(a3:∀(u c:E->R),ds u->ds c → ah (fun x=>c x^2) a5->eo u c c4 → (∫x in a5,u x^6)^(1/3:R)≤b*∫x in a5,(u x^2+c x^2))(k:N)[K k](f:ad k->R)(hf:bR (M3) M1 1 f): ∀(s:aq)(d n:E->R),ds d->ds n->aE d → eo d n c4 → ah (fun x=>d x^2) a5->ah (fun x=>n x^2) a5 → (∫x in a5,d x^2≤a*∫x in ai k,|f (D k s x)| ^ 2) → (∫x in a5,n x^2≤a*∫x in ai k,a8 f (D k s x)^2) → (∀x:E,(∀j:A k,2*O k^2≤G j (X x))->d x=f (D k s x)) → ∫x in a5,d x^6≤(b*a)^3*(∫x,(|f x| ^ 2+a8 f x^2)∂rM)^3/\ ∫x in ai k,|f (D k s x)| ^ 6≤∫x in a5,d x^6:=by
 have:=e6 k;set g:R:=∫x,(|f x| ^ 2+a8 f x^2)∂rM;have ab:0≤g:=cY fun _=>by positivity
 have a2:=@gh k _;intro s d n bi b2 v z c3 w cn cV m;have y:=a3 d n bi b2 w z;have b1:ah (fun x=>d x^6) a5:=(v.pow 6)|>iW;have e:0≤∫x in a5,d x^6:=cY fun _=>by positivity
 have r:(∫x in ai k,|f (D k s x)| ^ 2) +(∫x in ai k,a8 f (D k s x)^2)≤g:=by
  have bf:ah (fun x=>|f (D k s x)| ^ 2) (ai k):=by
   refine ((v.pow 2)|>iW |>.mono_set fun x p i=>bl (p.1 i)).congr_fun (fun x p=>by change d x^2=_;rw[ak,m x fun j=>(p.2 j).le]) (dv k).measurableSet
  have ar:ah (fun x=>a8 f (D k s x)^2) (ai k):=by
   obtain⟨c1,a1⟩:=wa iL ((d7 hf).pow 2).continuousOn;have h1:ah (fun q=>a8 f q^2) c4 (rM):=(l3 ((d7 hf).pow 2).aestronglyMeasurable c1 (be _ fun q=>a1 q (eE q))).integrableOn;have h2:c7 (fun q=>a8 f q^2) ((rM).restrict (D k s '' ai k)):=h1.mono_set (jp _);rw[<-iZ k s] at h2;exact (qV h2.1 ((eL k s).aemeasurable (dv k).measurableSet)).mp h2
  rw[<-eD bf ar];have h:∀s':aq,0≤∫x in ai k,(|f (D k s' x)| ^ 2+a8 f (D k s' x)^2):=fun _=>cY fun _=>by positivity
  have o:0≤∑j:A k,∫q in c6 k j,(|f q| ^ 2+a8 f q^2)∂rM:=fl fun _ _=>cY fun _=>by positivity
  have c0:g=(∫x in ai k,(|f (D k T x)| ^ 2+a8 f (D k T x)^2))+(∫x in ai k,(|f (D k F x)| ^ 2+a8 f (D k F x)^2))+∑j:A k,∫q in c6 k j,(|f q| ^ 2+a8 f q^2)∂rM:=a2 ((hf.continuous.abs.pow 2).add ((d7 hf).pow 2))
  cases s<;>linarith[c0,h T,h F,o]
 have b0:(∫x in a5,d x^6)^(1/3:R)≤b*a*g:=by
  calc
   (∫x in a5,d x^6)^(1/3:R) ≤ b*((∫x in a5,d x^2)+∫x in a5,n x^2):=by
    rwa[eD c3 w] at y
   _≤b*(a*g):=au (by nlinarith) t.le
   _=b*a*g:=by ring
 have l:=aK (lh e _) b0 3;rw[<-dg,<-d5 e,show (1:R)/3*(3:N)=1 by norm_num,li,aV] at l;refine⟨l,?_⟩
 calc
  ∫x in ai k,|f (D k s x)| ^ 6 = ∫x in ai k,d x^6:=cZ (dv k).measurableSet fun x p=>by
   rw[m x fun j=>(p.2 j).le,show |(f (D k s x))| ^ 6=f (D k s x)^6 by
    have:(6:N)=2*3:=rfl;rw[this,kp,kp,ak]]
  _≤∫x in a5,d x^6:=dM b1 (be _ fun _=>by positivity) (show ai k⊆a5 from fun x p i=>bl (p.1 i)).eventuallyLE
lemma w3: ∃C_S:R,0<C_S/\∀(k:N) [K k](f:ad k->R),bR (M3) M1 1 f → (∫x,|f x| ^ ((2*(3:R))/((3:R)-2))∂rM) ^(((3:R)-2)/(3:R)) ≤C_S*∫x,(|f x| ^ 2+a8 f x^2)∂rM:=by
 obtain⟨e,e1,a3⟩:=px;obtain⟨g,d3,f3⟩:=sR;obtain⟨_,d,_,_,_,_,_,h3,_,_,_,_,h1⟩:=lT;set c:R:=(2+d)*(g*e)^3+d;have hK:0<c:=by positivity
 refine⟨c^(1/3:R),by
 positivity,fun k hk f hf=>?_⟩;have:=e6 k;have h2:=eP k;have gw:(0:R)<k:=kP;have b0:(2*(3:R))/((3:R)-2)=(6:N):=by norm_num
 have c3:((3:R)-2)/(3:R)=(1:R)/3:=by norm_num
 simp_rw[b0,dg,c3];set b:R:=∫x,(|f x| ^ 2+a8 f x^2)∂rM;have r:0≤b:=cY fun _=>by positivity
 have d2:=gh k (((hf.continuous.abs.pow 2).add ((d7 hf).pow 2)));obtain⟨Fp,Gp,ar,df,y,_,_,d1,a2,f2,dn,c0,bi,_⟩:=a3 k T f hf;obtain⟨Fm,Gm,f',dp,e2,_,_,cV,c1,dm,f1,b1,cn,_⟩:=a3 k F f hf;have p:=ua d3 e1 f3 k f hf;have hp:=p T Fp Gp ar df y d1 f2 dn c0 bi a2;have hm:=p F Fm Gm f' dp e2 cV dm f1 b1 cn c1;let A9:A k->a9 E:=fun j=>{x:E|2*O k^2<(U (x-J j))^2/\(U (x-J j))^2<9*O k^2}
 have g0:3*O k<1/(2*(k:R)):=
  calc
   3*O k≤3*(1/(100*(k:R))):=au (cW (o0 (k:=k))) (by norm_num)
   _<1/(2*(k:R)):=by
    rw[eX,eJ (by positivity) (by positivity)];linarith
 obtain⟨_,t,u⟩:=pm (k:=k);have o:∀j,A9 j⊆cc k/\∀x∈A9 j,∀j':A k,2*O k^2<G j' (X x):=fun j=>⟨fun x hx=>(t j hx).1,fun x hx=>(t j hx).2⟩;have ab:∀j,aM (A9 j):=fun j=>((a' P ((bI.sub P).norm.pow 2)).inter (a' ((bI.sub P).norm.pow 2) P)).measurableSet;have m:ah (fun x=>Fp x^6) (cc k):=((y.pow 6).continuousOn.integrableOn_compact (dK (fun _=>-(1/(2*(k:R)))) (fun _=>1-1/(2*(k:R))))).mono_set fun x hx i=>bl (hx i);have z:∑j:A k,∫x in A9 j,|f (D k T x)| ^ 6 ≤∫x in a5,Fp x^6:=by
  have gf:∀j,∫x in A9 j,|f (D k T x)| ^ 6=∫x in A9 j,Fp x^6:=fun j=>cZ (ab j) fun x hx=>by
   rw[a2 x fun j'=>((o j).2 x hx j').le];have:(6:N)=2*3:=rfl;rw[this,kp,kp,ak]
  simp_rw[gf];rw[<-fx ab u (fun j=>m.mono_set (o j).1),<-(jG (h:=fun x=>Fp x^6) o0 (y.pow 6).measurable (fun x n=>ao (·^6) (ar x n)) m).2];exact dM m (be _ fun _=>by positivity) (iF fun j=>(o j).1).eventuallyLE
 have v:∑j:A k,(∫q in bc j,a8 f q^2∂rM)^3≤b^3:=by
  have b2:∑j:A k,∫q in bc j,a8 f q^2∂rM≤b:=by
   have d0:c7 (fun q=>a8 f q^2) (rM):=(fg ((d7 hf).pow 2));have gP:c7 (fun q=>|f q| ^ 2+a8 f q^2) (rM):=(fg ((hf.continuous.abs.pow 2).add ((d7 hf).pow 2)));rw[<-fx (fun j=>(m5 j).measurableSet) (kF (o0 (k:=k))) (fun j=>d0.integrableOn)];exact (k1 d0 (aY)).trans (l8 d0 gP fun q=>by linarith[aa |f q|])
  have s:∀(l:cs (A k)) (a:A k->R),(∀j∈l,0≤a j) → ∑j∈l,a j^3≤(∑j∈l,a j)^3:=by
   intro l a;induction l using v3 with
   | empty => simp
   | cons j₀ w hj₀ ih =>
    intro ha;rw[qw,qw];have gK:0≤∑j∈w,a j:=fl fun j hj=>ha j (qv hj);have h0:0≤a j₀:=ha j₀ (v6 _ _);have h4:=ih fun j hj=>ha j (qv hj);nlinarith[aI h0 (aa (∑j∈w,a j)),aI (aa (a j₀)) gK]
  exact (s ci _ fun _ _=>iY).trans (aK (fl fun _ _=>iY) b2 3)
 have bf:∫x,|f x| ^ 6∂rM≤c*b^3:=by
  rw[gh k (show aE fun x:ad k=>|f x| ^ 6 from (hf.continuous.abs.pow 6))];have a1:∑j:A k,∫q in c6 k j,|f q| ^ 6∂rM ≤d*(b^3+(g*e)^3*b^3):=by
   calc
    ∑j:A k,∫q in c6 k j,|f q| ^ 6∂rM ≤ ∑j:A k,∫q in bG j,|f q| ^ 6∂rM:=d4 fun j _=>dM
     (fg ((hf.continuous.abs.pow 6))).integrableOn
     (be _ fun _=>by positivity)
     (show c6 k j⊆bG j from fun q (hq:G j q.1.1≤2*O k^2)=>show G j q.1.1≤9*O k^2 by nlinarith[ae h2]).eventuallyLE
    _≤∑j:A k,d*((∫q in bc j,a8 f q^2∂rM)^3 +∫x in A9 j,|f (D k T x)| ^ 6):=d4 fun j _=>((h1 k j).2.2.2 f hf).1
    _=d*((∑j:A k,(∫q in bc j,a8 f q^2∂rM)^3) +∑j:A k,∫x in A9 j,|f (D k T x)| ^ 6):=by
     rw[<-eg,gO]
    _≤d*(b^3+(g*e)^3*b^3):=au (cx v (z.trans hp.1)) (by linarith)
  calc
   (∫x in ai k,|f (D k T x)| ^ 6) +(∫x in ai k,|f (D k F x)| ^ 6) +∑j:A k,∫q in c6 k j,|f q| ^ 6∂rM ≤ (g*e)^3*b^3+(g*e)^3*b^3 +d*(b^3+(g*e)^3*b^3):=cx (cx (hp.2.trans hp.1) (hm.2.trans hm.1)) a1
   _=c*b^3:=by dsimp[c];ring
 calc
  (∫x,|f x| ^ 6∂rM)^(1/3:R) ≤ (c*b^3)^(1/3:R):=mF (cY fun _=>by positivity) bf (by norm_num)
  _=c^(1/3:R)*b:=by
   rw[oE hK.le (gG r 3),<-dg b 3,<-d5 r,show (3:N)*(1/3:R)=1 by norm_num,li]
lemma po(k:N)[K k]: let a:=2*O k;let c:=1/(8*(k:R));∀j:A k,aF (J j) a c⊆ai k:=by
 have s:=eP k;have h:(0:R)<k:=kP;set a:R:=2*O k;set c:R:=1/(8*(k:R));have q:0<a:=by positivity
 have u:0<c:=by positivity
 have z:a≤c/2:=by
  dsimp only[a,c]
  calc
   2*O k≤2*(1/(100*(k:R))):=au (cW (o0 (k:=k))) (by norm_num)
   _≤1/(8*(k:R))/2:=by
    rw[eX,oX,kb (by positivity) (by positivity)];linarith
 have b1:a≤c:=by linarith
 have f:∀j:A k,aF (J j) a c⊆ai k:=fun j x n=>by
  have l:=pn q n;set r:R:=x 2-J j 2;have hr:r∈Y a c:=n.1;have g:0 < r:=bF q hr.1;set d:R:=(x 0-J j 0)/r;set e:R:=(x 1-J j 1)/r;have o:d∈iQ:=⟨(ce g).mpr n.2.1.1,(eV g).mpr n.2.1.2⟩;have h2:e∈iQ:=⟨(ce g).mpr n.2.2.1,(eV g).mpr n.2.2.2⟩;have t:x=J j+r•a0 (d,e):=by
   ext i;fin_cases i<;>simp[a0,B,r,d,e,n7 _ g.ne']
  rw[t] at l ⊢
  have h0:∀i:S,0≤J j i/\J j i≤1-1/(k:R):=fun i=>⟨by
   simp[J];positivity,by
   have v:((j i:N):R)+1≤k:=by exact_mod_cast (j i).isLt
   change ((j i:N):R)/(k:R)≤1-1/(k:R);rw[kk,<-k9,g6 h];exact v⟩
  have m:∀i:S,0<(r•a0 (d,e)) i/\(r•a0 (d,e)) i≤c:=fun i=>by
   have ar:r≤c:=hr.2;have a2:1/2≤d:=o.1;have y:d≤3/4:=o.2;have ab:1/2≤e:=h2.1;have a1:e≤3/4:=h2.2
   fin_cases i
   . change 0 < r*d/\r*d≤c;exact⟨en g (by linarith),by
   nlinarith⟩
   . change 0 < r*e/\r*e≤c;exact⟨en g (by linarith),by
   nlinarith⟩
   . change 0 < r*1/\r*1≤c;exact⟨by linarith,by linarith⟩
  refine⟨fun i=>⟨by
   simp only[dd];linarith[(h0 i).1,(m i).1],by
   have:c<1/(k:R):=by
    dsimp[c];exact ib h (by linarith)
   simp only[dd];linarith[(h0 i).2,(m i).2]⟩,fun j'=>?_⟩
  have hd:G j (X (J j+r•a0 (d,e)))=(U (r•a0 (d,e)))^2:=by
   have b0:(10:R)≤k:=by exact_mod_cast o0
   have a3:c≤1/2:=by
    dsimp only[c];exact gF (by norm_num:(0:R)<2) (by linarith)
   have w:U (r•a0 (d,e))<1/2:=bu (by
    have:17/8*c^2<1/4:=by
     have:c≤1/80:=by
      dsimp only[c];exact gF (by norm_num:(0:R)<80) (by linarith)
     nlinarith[u]
    have hs:(U (J j+r•a0 (d,e)-J j))^2=(U (r•a0 (d,e)))^2:=by
     rw[c']
    linarith[l.2]) (by norm_num)
   rw[bC,b5 fY,G];refine cC rfl fun i _=>?_;have b2 : |(r•a0 (d,e)) i|≤1/2:=(show |(r•a0 (d,e)) i|≤U (r•a0 (d,e)) by simpa only[an] using de (r•a0 (d,e)) i).trans w.le;have o:=cU (a:=J j i+(r•a0 (d,e)) i) (b:=J j i) (by rwa[c']);rw[c'] at o;change af ((J j i+(r•a0 (d,e)) i:R):a6) _^2=_;rw[o,an]
  by_cases p:j'=j
  . subst p;rw[hd];rw[c'] at l;dsimp[a] at l;nlinarith[l.1,ae s]
  ·exact bF (by nlinarith[ae s]) ((aK (by
    positivity) (ef (o0 (k:=k))).le 2).trans (f4 o0 (Ne.symm p) _ (by
    rw[hd];rw[c'] at l;refine aW l.2 ?_;dsimp only[c];rw[show (17/8:R)*(1/(8*(k:R)))^2=(17/512)/(k:R)^2 by ring,show (1/(3*(k:R)))^2=(1/9)/(k:R)^2 by ring]
    exact div_lt_div_of_pos_right (by norm_num) (ae h))))
 exact f
lemma sz(k:N)[K k]: eH (Function.onFun dO fun j:A k=>aF (J j) (2*O k) (1/(8*(k:R)))):=by
 have a2:=eP k;have f:(0:R)<k:=kP;set a:R:=2*O k;set b:R:=1/(8*(k:R));have n:0<a:=by positivity
 have z:0<b:=by positivity
 have e:eH (Function.onFun dO fun j:A k=>aF (J j) a b):=fun d c m=>ej.mpr fun x q r=>by
  have:∃i:S,d i≠c i:=by by_contra h;push Not at h;exact m (funext h)
  obtain⟨i,y⟩:=this;have g:∀(j:A k),x∈aF (J j) a b → J j i<x i/\x i≤J j i+b:=fun j t=>by
   have u:0<x 2-J j 2:=bF n t.1.1;rcases t with⟨⟨_,v⟩,⟨ab,w⟩,⟨a3,a1⟩⟩
   fin_cases i
   . change J j 0<x 0/\x 0≤J j 0+b;exact⟨by linarith,by
   linarith⟩
   . change J j 1<x 1/\x 1≤J j 1+b;exact⟨by linarith,by
   linarith⟩
   . change J j 2<x 2/\x 2≤J j 2+b;exact⟨by linarith,by linarith⟩
  have s:b<1/(k:R):=by dsimp[b];exact ib f (by linarith)
  have l:1/(k:R)≤|J d i-J c i|:=by
   change 1/(k:R)≤|((d i:N):R)/(k:R)-((c i:N):R)/(k:R)|;rw[<-ni,hX,bx f];refine g5 ?_ f.le;have:(1:Z)≤|((d i:N):Z)-((c i:N):Z)|:=iw (lN.mpr fun h=>y (Fin.ext (by omega)));exact_mod_cast this
  rcases pc (J d i) (J c i) with o|p
  ·rw[rr (sp.mpr o)] at l
   linarith[(g d q).2,(g c r).1]
  ·rw[bx (bZ.mpr p)] at l
   linarith[(g c r).2,(g d q).1]
 exact e
lemma ud(k:N)[K k](f:ad k->R)(c:bR (M3) M1 1 f): ∑j:A k,∫q in bc j,a8 f q^2∂rM≤∫x,a8 f x^2∂rM:=by
 have:=e6 k;set b:R:=∫x,a8 f x^2∂rM;have a:c7 (fun q=>a8 f q^2) (rM):=(fg ((d7 c).pow 2));rw[<-fx (fun j=>(m5 j).measurableSet) (kF (o0 (k:=k))) (fun j=>a.integrableOn)];exact k1 a (aY)
lemma nJ{a b:R}(e:(R × R) × R->R)(l:aA e ((iQ×ˢiQ)×ˢY a b)): (∀c∈iQ,∀d∈iQ,eF (fun r=>L (e ((c,d),r))) (vR (Y a b)))/\(∀c∈iQ,eF (fun d=>∫⁻r in Y a b,L (e ((c,d),r))) (vR (iQ)))/\eF (fun c=>∫⁻d in iQ, ∫⁻r in Y a b,L (e ((c,d),r))) (vR (iQ)):=by
 classical
 let f:=(iQ×ˢiQ)×ˢY a b;have m:aM f:=(ap.prod ap).prod ap;have k:aj (f.piecewise e 0):=jf l cD m;have g:∀{c d r},c∈iQ->d∈iQ → r∈Y a b->L (f.piecewise e 0 ((c,d),r))=L (e ((c,d),r)):=fun j i h=>ao L (iG f e 0 ⟨⟨j,i⟩,h⟩);exact⟨fun c j d i=>((wb k).comp (bj.prodMk dC)).aemeasurable.congr ((dE ap).mpr (be _ fun r h=>g j i h)),fun c j=>(((wb k).comp ((bj.prodMk aX).prodMk bm)).lintegral_prod_right').aemeasurable.congr ((dE ap).mpr (be _ fun d i=>dc ap fun r h=>g j i h)),(w9 ((wb k).lintegral_prod_right')).aemeasurable.congr ((dE ap).mpr (be _ fun c j=>dc ap fun d i=>dc ap fun r h=>g j i h))⟩
lemma nK(c:E){d e a b r:R}(f:d∈iQ)(g:e∈iQ)(h:r∈Y a b)(i:0 ≤ r): c+r•a0 (d,e)∈aF c a b:=by
 refine⟨?_,?_,?_⟩ <;>simp only[a0,dd,dz,bo,kE,kC,kD,cz,c']
 . exact h
 . exact⟨by nlinarith[f.1],by
 nlinarith[f.2]⟩
 . exact⟨by nlinarith[g.1],by nlinarith[g.2]⟩
lemma tm{a b:R}{l F2 m:(R × R) × R->R}(v:aA l ((iQ×ˢiQ)×ˢY a b))(o:aA F2 ((iQ×ˢiQ)×ˢY a b))(u:aA m ((iQ×ˢiQ)×ˢY a b)){f:R->R->R->V}(n:∀c∈iQ,∀d∈iQ,∀r∈Y a b,f c d r≤L 3*L (l ((c,d),r)) +L 3*L (F2 ((c,d),r)) +L 3*L (m ((c,d),r))): ∫⁻c in iQ,∫⁻d in iQ,∫⁻r in Y a b,f c d r ≤L 3*(∫⁻c in iQ,∫⁻d in iQ,∫⁻r in Y a b,L (l ((c,d),r))) +L 3*(∫⁻c in iQ,∫⁻d in iQ,∫⁻r in Y a b,L (F2 ((c,d),r))) +L 3*(∫⁻c in iQ,∫⁻d in iQ,∫⁻r in Y a b,L (m ((c,d),r))):=by
 have p:=nJ l v;have t:=nJ F2 o;have q:=nJ m u;set e:V:=L 3;refine (e9 ap fun c g=>e9 ap fun d h=>e9 ap (n c g d h)).trans_eq ?_;have w:∀(μ:bD R) {k i j:R->V},eF k μ->eF i μ->eF j μ → ∫⁻x,(e*k x+e*i x+e*j x)∂μ =e*(∫⁻x,k x∂μ)+e*(∫⁻x,i x∂μ)+e*(∫⁻x,j x∂μ):=fun μ k i j s y a3=>by
  have e1:=jW (μ:=μ) ((s.const_mul e).add (y.const_mul e)) (fun x=>e*j x);have z:=jW (μ:=μ) (s.const_mul e) (fun x=>e*i x);dsimp only[jn] at e1 z;rw[e1,z,fn e s,fn e y,fn e a3]
 refine (dc ap fun c g=>(dc ap fun d h=>w _ (p.1 c g d h) (t.1 c g d h) (q.1 c g d h)).trans (w _ (p.2.1 c g) (t.2.1 c g) (q.2.1 c g))).trans (w _ p.2.2 t.2.2 q.2.2)
lemma tN(r c b d a:R): L (r^2)*L ((c-d)^2) ≤L 3*L (r^2*(c-b)^2) +L 3*L (r^2*(b-a)^2) +L 3*L (r^2*(d-a)^2):=by
 have e:=aa r;have g:0≤3*(r^2*(c-b)^2):=aI (by norm_num) (aI e (aa _));have f:0≤3*(r^2*(b-a)^2):=aI (by norm_num) (aI e (aa _));have h:0≤3*(r^2*(d-a)^2):=aI (by norm_num) (aI e (aa _));simp only[<-aQ e,<-aQ (by norm_num:(0:R)≤3)];rw[<-e7 g f,<-e7 (fb g f) h];refine bB ?_;have i:(c-d)^2≤3*(c-b)^2+3*(b-a)^2+3*(d-a)^2:=by
  nlinarith[aa ((c-b)-(b-a)),aa ((c-b)-(a-d)),aa ((b-a)-(a-d))]
 have j:=au i e;linarith
lemma sB{m:R}(f2:1 ≤ m)(dm:∀(k:N) [K k](j:A k) (f:ad k->R),bR (M3) M1 1 f → ∫⁻c in iQ,∫⁻d in iQ,L ((f (D k T (J j+(2*O k)•a0 (c,d))) - f (D k F (J j+(2*O k)•a0 (c,d))))^2) ≤L (m*(O k)⁻¹*∫q in bc j,a8 f q^2∂rM))(k:N)[K k](f:ad k->R)(hf:bR (M3) M1 1 f)(Fp Fm:E->R)(a3:aE Fp)(a1:aE Fm)(cV:∀x:E,(∀j:A k,2*O k^2≤G j (X x))->Fp x=f (D k T x))(cn:∀x:E,(∀j:A k,2*O k^2≤G j (X x))->Fm x=f (D k F x)): ∀j:A k, ∫x in aF (J j) (1/(8*(k:R))/2) (1/(8*(k:R))),(Fp x-Fm x)^2 ≤3*m*((∫x in aF (J j) (2*O k) (1/(8*(k:R))),a8 f (D k T x)^2) +(∫x in aF (J j) (2*O k) (1/(8*(k:R))),a8 f (D k F x)^2) +∫q in bc j,a8 f q^2∂rM):=fun j=>by
 have:=e6 k;have h3:=eP k;have gf:(0:R)<k:=kP;have h:=po k;set a:R:=2*O k;set e:R:=1/(8*(k:R));have dn:0<a:=by positivity
 have d2:0<e:=by positivity
 have bf:a≤e/2:=by
  dsimp only[a,e]
  calc
   2*O k≤2*(1/(100*(k:R))):=au (cW (o0 (k:=k))) (by norm_num)
   _≤1/(8*(k:R))/2:=by
    rw[eX,oX,kb (by positivity) (by positivity)];linarith
 have e2:a≤e:=by linarith
 have g0:e^3/a=1/1024:=by dsimp[a,e,O];field_simp;ring
 have d3:e^3*(O k)⁻¹=1/512:=by dsimp[e,O];field_simp;ring
 have n:∀j:A k,aF (J j) (e/2) e⊆aF (J j) a e:=fun j x o=>⟨⟨b3 bf o.1.1,o.1.2⟩,o.2⟩;have u:∀j:A k,aF (J j) (e/2) e⊆a5:=fun j x o=>fun i=>bl ((h j (n j o)).1 i);have b1:∀s:aq, ∫⁻c in iQ,∫⁻d in iQ, ∫⁻r in Y (e/2) (1/(8*(k:R))),L (r^2*(f (D k s (J j+r•a0 (c,d))) - f (D k s (J j+a•a0 (c,d))))^2) ≤L ((1/1024:R) *∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k s x)^2):=fun s=>by
  let us:E->R:=fun x=>f (D k s x);have y:∀x∈aF (J j) a (1/(8*(k:R))),dA us x/\U (C R us x)=a8 f (D k s x):=fun x o=>⟨(lY s hf (h j o).2).2,(lY s hf (h j o).2).1.symm⟩
  have d1:aA (fun x=>U (C R us x)) (aF (J j) a e):=ContinuousOn.congr (f:=fun x=>a8 f (D k s x)) (fun x o=>by
   have hc:=(eL k s x (h j o)).mono (h j)
   exact (d7 hf).continuousAt.comp_continuousWithinAt hc)
   fun x o=>(y x o).2
  have h1:=sC (J j) dn bf (fun x o=>(y x o).1) d1;rw[g0,cZ (kB _ a e) (fun x o=>ao (·^2) (y x o).2),<-aQ (by norm_num:(0:R)≤1/1024)] at h1;exact h1
 have df : ∫⁻c in iQ,∫⁻d in iQ, ∫⁻r in Y (e/2) (1/(8*(k:R))),L (r^2*(f (D k T (J j+a•a0 (c,d))) - f (D k F (J j+a•a0 (c,d))))^2) ≤L (m*∫q in bc j,a8 f q^2∂rM):=by
  have bi:∫⁻r in Y (e/2) (1/(8*(k:R))),L (r^2)≤L (e^3):=by
   calc
    ∫⁻r in Y (e/2) (1/(8*(k:R))),L (r^2) ≤ ∫⁻_r in Y (e/2) (1/(8*(k:R))),L (e^2):=e9 ap fun r hr=>bB (aK (by linarith[hr.1]) hr.2 2)
    _=L (e^2)*L (e/2):=by
     rw[setLIntegral_const,f9];congr 2;ring
    _≤L (e^3):=by
     rw[<-aQ (by positivity)];exact bB (by nlinarith[fu d2 3])
  let v:R × R->V:=fun p=>L ((f (D k T (J j+a•a0 p)) - f (D k F (J j+a•a0 p)))^2);have gK:∀c d,∫⁻r in Y (e/2) (1/(8*(k:R))),L (r^2*(f (D k T (J j+a•a0 (c,d))) - f (D k F (J j+a•a0 (c,d))))^2) ≤L (e^3)*v (c,d):=fun c d=>by
   have:∀r:R,L (r^2*(f (D k T (J j+a•a0 (c,d)))-f (D k F (J j+a•a0 (c,d))))^2)=L (r^2)*v (c,d):=fun r=>aQ (aa r);simp_rw[this];rw[iz (v (c,d)) (show aj fun r:R=>L (r^2) by fun_prop)];exact sa bi _
  have c0:aE a0:=by
   refine (g' 2 fun _:S=>R).comp (i4 fun l=>?_)
   fin_cases l;exact cj;exact d6;exact P
  have ab:∀s:aq,aA (fun p:R × R=>f (D k s (J j+a•a0 p))) (iQ×ˢiQ):=fun s p z=>by
   have o:J j+a•a0 p∈ai k:=h j (by
    refine⟨?_,?_⟩
    ·change a≤J j 2+a*1-J j 2/\J j 2+a*1-J j 2≤e
     simp only[c',cz];exact⟨bz,e2⟩
    ·simp only[a0,dd,dz,bo,kE,kC,kD,c',cz]
     exact⟨⟨by nlinarith[z.1.1],by nlinarith[z.1.2]⟩,⟨by nlinarith[z.2.1],by nlinarith[z.2.2]⟩⟩)
   have b1:aE (fun q:R × R=>J j+a•a0 q):=P.add (c0.const_smul a);exact uD (g:=fun w=>f (D k s w)) ((hf.continuous.comp_continuousOn (eL k s)).continuousAt (wc (dv k) o)) b1.continuousWithinAt
  have f1:aA (fun p:R × R=>(f (D k T (J j+a•a0 p)) - f (D k F (J j+a•a0 p)))^2) (iQ×ˢiQ):=((ab T).sub (ab F)).pow 2;have f':eF (fun c=>∫⁻d in iQ,v (c,d)) (vR (iQ)):=by
   let ar:=iQ×ˢiQ;have hm:aj (ar.piecewise (fun p:R × R=>(f (D k T (J j+a•a0 p)) - f (D k F (J j+a•a0 p)))^2) fun _=>0):=jf f1 cD (ap.prod ap)
   exact ((wb hm).lintegral_prod_right').aemeasurable.congr ((dE ap).mpr (be _ fun c h1=>dc ap fun d h2=>by
    dsimp only[v];rw[iG _ _ _ (show (c,d)∈ar from⟨h1,h2⟩)]))
  calc
   _≤∫⁻c in iQ,∫⁻d in iQ,L (e^3)*v (c,d):=e9 ap fun c _=>e9 ap fun d _=>gK c d
   _=L (e^3) *∫⁻c in iQ,∫⁻d in iQ,v (c,d):=by
    rw[<-fn _ f'];exact dc ap fun c h1=>fn _ ((f1.comp (gN c).continuousOn fun d h2=>⟨h1,h2⟩).aestronglyMeasurable ap).aemeasurable.ennreal_ofReal
   _≤L (e^3) *L (m*(O k)⁻¹*∫q in bc j,a8 f q^2∂rM):=dh (dm k j f hf) _
   _≤L (m*∫q in bc j,a8 f q^2∂rM):=by
    have h0:0≤∫q in bc j,a8 f q^2∂rM:=iY;rw[<-aQ (by positivity)];refine bB ?_;have:e^3*(m*(O k)⁻¹*∫q in bc j,a8 f q^2∂rM) =(e^3*(O k)⁻¹)*(m*∫q in bc j,a8 f q^2∂rM):=by ring
    have gP:0 ≤ m*∫q in bc j,a8 f q^2∂rM:=aI (by linarith) iY;rw[this,d3];linarith
 have dp:∫⁻x in aF (J j) (e/2) (1/(8*(k:R))),L ((Fp x-Fm x)^2) ≤L (3*m *((∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k T x)^2) +(∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k F x)^2) +∫q in bc j,a8 f q^2∂rM)):=by
  have gw:=m7 (J j) (a:=e/2) (b:=1/(8*(k:R))) (by positivity) (g:=fun x=>L ((Fp x-Fm x)^2)) (((a3.sub a1).pow 2).measurable.ennreal_ofReal);rw[gw];have b0:aj (fun q:R × R × R=>L (q.1^2) *L ((Fp (J j+q.1•a0 (q.2.1,q.2.2)) - Fm (J j+q.1•a0 (q.2.1,q.2.2)))^2)):=by
   have t:aE (fun q:R × R × R=>J j+q.1•a0 (q.2.1,q.2.2)):=P.add (cj.smul (cT.comp (((cj.comp d6).prodMk (d6.comp d6)).prodMk P)));exact (qm.comp (cj.pow 2)).measurable.mul (qm.comp (((a3.comp t).sub (a1.comp t)).pow 2)).measurable
  rw[eT ((b0.comp ((aX.comp aX).prodMk ((bm.comp aX).prodMk bm))).lintegral_prod_right'.aemeasurable)]
  conv_lhs => arg 2;ext c;rw[eT (show aj (fun p:R × R=>L (p.1^2) *L ((Fp (J j+p.1•a0 (c,p.2)) - Fm (J j+p.1•a0 (c,p.2)))^2)) from b0.comp (aX.prodMk (bj.prodMk bm))).aemeasurable]
  let K1:R->R->R->V:=fun c d r=>L (r^2*(f (D k T (J j+r•a0 (c,d))) - f (D k T (J j+a•a0 (c,d))))^2);let K2:R->R->R->V:=fun c d r=>L (r^2*(f (D k T (J j+a•a0 (c,d))) - f (D k F (J j+a•a0 (c,d))))^2);let K3:R->R->R->V:=fun c d r=>L (r^2*(f (D k F (J j+r•a0 (c,d))) - f (D k F (J j+a•a0 (c,d))))^2);let a2:=(iQ×ˢiQ)×ˢY (e/2) (1/(8*(k:R)));have t:aE (fun p:(R × R) × R=>a0 p.1):=(cT.comp (bI.prodMk P)).comp cj;have e1:∀s:aq,aA (fun p:(R × R) × R=>f (D k s (J j+p.2•a0 p.1))) a2:=fun s=>hf.continuous.comp_continuousOn ((eL k s).comp (P.add (d6.smul t)).continuousOn fun p z=>h j (n j (nK _ z.1.1 z.1.2 z.2 (b3 (by positivity) z.2.1))));have b2:∀s:aq,aA (fun p:(R × R) × R=>f (D k s (J j+a•a0 p.1))) a2:=fun s=>hf.continuous.comp_continuousOn ((eL k s).comp (P.add (t.const_smul a)).continuousOn fun p z=>h j (nK _ z.1.1 z.1.2 ⟨bz,e2⟩ dn.le));have f3:∀c∈iQ,∀d∈iQ, ∀r∈Y (e/2) (1/(8*(k:R))),L (r^2)*L ((Fp (J j+r•a0 (c,d))-Fm (J j+r•a0 (c,d)))^2) ≤L 3*K1 c d r+L 3*K2 c d r+L 3*K3 c d r:=fun c h1 d h2 r hr=>by
   have d0:=h j (n j (nK _ h1 h2 hr (b3 (i6 d2).le hr.1)));rw[cV _ fun j'=>(d0.2 j').le,cn _ fun j'=>(d0.2 j').le];exact tN r _ _ _ _
  set c3:V:=L 3
  calc
   ∫⁻c in iQ,∫⁻d in iQ, ∫⁻r in Y (e/2) (1/(8*(k:R))),L (r^2)*L
    ((Fp (J j+r•a0 (c,d))-Fm (J j+r•a0 (c,d)))^2)
    ≤ c3*(∫⁻c in iQ,∫⁻d in iQ,∫⁻r in Y (e/2) (1/(8*(k:R))),K1 c d r) +c3*(∫⁻c in iQ,∫⁻d in iQ,∫⁻r in Y (e/2) (1/(8*(k:R))),K2 c d r) +c3*(∫⁻c in iQ,∫⁻d in iQ,∫⁻r in Y (e/2) (1/(8*(k:R))),K3 c d r):=tm ((oU.pow 2).mul (((e1 T).sub (b2 T)).pow 2)) ((oU.pow 2).mul (((b2 T).sub (b2 F)).pow 2)) ((oU.pow 2).mul (((e1 F).sub (b2 F)).pow 2)) f3
   _≤c3*L ((1/1024:R) *∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k T x)^2) +c3*L (m*∫q in bc j,a8 f q^2∂rM) +c3*L ((1/1024:R) *∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k F x)^2):=cx (cx (dh (b1 T) _) (dh df _)) (dh (b1 F) _)
   _≤L (3*m *((∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k T x)^2) +(∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k F x)^2) +∫q in bc j,a8 f q^2∂rM)):=by
    have i1:0≤∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k T x)^2:=iY;have i2:0≤∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k F x)^2:=iY;have i3:0≤∫q in bc j,a8 f q^2∂rM:=iY;have n1:0≤3*((1/1024:R)*∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k T x)^2):=aI (by norm_num) (aI (by norm_num) i1);have n2:0≤3*(m*∫q in bc j,a8 f q^2∂rM):=aI (by norm_num) (aI (bN.trans f2) i3);have n3:0≤3*((1/1024:R)*∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k F x)^2):=aI (by norm_num) (aI (by norm_num) i2);simp only[c3,<-aQ (by norm_num:(0:R)≤3)];rw[<-e7 n1 n2,<-e7 (fb n1 n2) n3];exact bB (by nlinarith)
 have c1:ah (fun x=>(Fp x-Fm x)^2) (aF (J j) (e/2) e):=(((a3.sub a1).pow 2)|>iW).mono_set (u j);rw[<-cP c1 (aY)] at dp
 exact (gj (by
  have:0≤(∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k T x)^2) +(∫x in aF (J j) a (1/(8*(k:R))),a8 f (D k F x)^2) +∫q in bc j,a8 f q^2∂rM:=fb (fb iY iY) iY
  exact aI (by linarith) this)).mp dp
lemma t'{e g:R}(_:1≤e)(d3:1≤g)(d2:∀(k:N) [K k](j:A k) (f:ad k->R),bR (M3) M1 1 f → ∫⁻z in iQ,∫⁻ab in iQ,L ((f (D k T (J j+(2*O k)•a0 (z,ab))) - f (D k F (J j+(2*O k)•a0 (z,ab))))^2) ≤L (g*(O k)⁻¹*∫q in bc j,a8 f q^2∂rM))(k:N)[K k](f:ad k->R)(hf:bR (M3) M1 1 f)(n Gp o Gm:E->R)(_:ds n)(u:aE n)(_:eo n Gp c4)(c0:∀x:E,(∀j:A k,2*O k^2≤G j (X x))->n x=f (D k T x))(_:ah (fun x=>Gp x^2) a5)(_:∫x in a5,Gp x^2≤e*∫x in ai k,a8 f (D k T x)^2)(_:ds o)(t:aE o)(_:eo o Gm c4)(bf:∀x:E,(∀j:A k,2*O k^2≤G j (X x))->o x=f (D k F x))(_:ah (fun x=>Gm x^2) a5)(_:∫x in a5,Gm x^2≤e*∫x in ai k,a8 f (D k F x)^2)(p v:R)(a2:∫x in a5,(n x-p)^2≤9*e*∫x,a8 f x^2∂rM)(a3:∫x in a5,(o x-v)^2≤9*e*∫x,a8 f x^2∂rM): (p-v)^2≤((196608/7:R)*(54*e+18*g))*∫x,a8 f x^2∂rM:=by
 have:=e6 k;have gw:=eP k;have e2:(0:R)<k:=kP;set d:R:=∫x,a8 f x^2∂rM;have f1:0≤d:=iY;have y:=gh k ((d7 hf).pow 2);set bi:R:=(196608/7:R)*(54*e+18*g);set a:R:=2*O k;set b:R:=1/(8*(k:R));have gf:0<a:=by positivity
 have ar:0<b:=by positivity
 have cn:a≤b/2:=by
  dsimp only[a,b]
  calc
   2*O k≤2*(1/(100*(k:R))):=au (cW (o0 (k:=k))) (by norm_num)
   _≤1/(8*(k:R))/2:=by
    rw[eX,oX,kb (by positivity) (by positivity)];linarith
 have gK:a≤b:=by linarith
 have g0:b^3/a=1/1024:=by dsimp[a,b,O];field_simp;ring
 have f2:b^3*(O k)⁻¹=1/512:=by dsimp[b,O];field_simp;ring
 have l:=po k;have m:=sz k;have h:∀j:A k,aF (J j) (b/2) b⊆aF (J j) a b:=fun j x hx=>⟨⟨cn.trans hx.1.1,hx.1.2⟩,hx.2⟩;have c:∀j:A k,aF (J j) (b/2) b⊆a5:=fun j x hx=>fun i=>bl ((l j (h j hx)).1 i);have w:=sB d3 d2 k f hf n o u t c0 bf;have a1:∀j:A k,wd (M (aF (J j) (b/2) b)) =(7/196608:R)*((k:R)^3)⁻¹:=fun j=>by
  rw[q6 (J j) (by positivity) (lz ar.le),f7 (by nlinarith[aK (i6 ar).le (lz ar.le) 3])];dsimp[b];field_simp;ring
 have b2:∀j:A k,(7/196608:R)*((k:R)^3)⁻¹*(p-v)^2 ≤3*(∫x in aF (J j) (b/2) b,(n x-p)^2) +3*(∫x in aF (J j) (b/2) b,(n x-o x)^2) +3*(∫x in aF (J j) (b/2) b,(o x-v)^2):=fun j=>by
  set Cj:=aF (J j) (b/2) b
  have:da (vR Cj):=⟨by
   rw[co,q6 _ (by positivity) (lz ar.le)]
   exact dY⟩
  have i1:ah (fun x=>(n x-p)^2) Cj:=(((u.sub P).pow 2).continuousOn|>kA).mono_set (c j);have i2:ah (fun x=>(n x-o x)^2) Cj:=(((u.sub t).pow 2).continuousOn|>kA).mono_set (c j);have i3:ah (fun x=>(o x-v)^2) Cj:=(((t.sub P).pow 2).continuousOn|>kA).mono_set (c j);have h1:∫_x in Cj,(p-v)^2 ≤∫x in Cj,(3*(n x-p)^2+3*(n x-o x)^2+3*(o x-v)^2):=l8 (eS _) (((i1.const_mul 3).add (i2.const_mul 3)).add (i3.const_mul 3)) fun x=>by
   set u1:=p-n x;set u2:=n x-o x;set u3:=o x-v;have:p-v=u1+u2+u3:=by ring
   rw[this];nlinarith[aa (u1-u2),aa (u1-u3),aa (u2-u3)]
  have j1:c7 (fun x=>3*(n x-p)^2) (vR (aF (J j) (b/2) b)):=i1.const_mul 3;have j2:c7 (fun x=>3*(n x-o x)^2) (vR (aF (J j) (b/2) b)):=i2.const_mul 3;have j3:c7 (fun x=>3*(o x-v)^2) (vR (aF (J j) (b/2) b)):=i3.const_mul 3;rw[gV,e8,co,a1 j,bo] at h1;have e1:c7 (fun x=>3*(n x-p)^2+3*(n x-o x)^2) (vR (aF (J j) (b/2) b)):=j1.add j2;rw[eD e1 j3,eD j1 j2,db,db,db] at h1;exact h1
 have b0:=d4 (s:=(ci:cs (A k))) fun j _=>b2 j;have d0:∑_j:A k,(7/196608:R)*((k:R)^3)⁻¹*(p-v)^2 =(7/196608:R)*(p-v)^2:=by
  simp only[gl,kT,kZ,kY,kW,ia,mC];field_simp
 have r:eH (Function.onFun dO fun j:A k=>aF (J j) (b/2) b):=fun cV c1 dp=>(m dp).mono (h cV) (h c1);have b1:∀j:A k,aM (aF (J j) (b/2) b):=fun j=>kB _ _ _;have df:∀j:A k,aM (aF (J j) a b):=fun j=>kB _ _ _;have f3:∑j:A k,∫x in aF (J j) (b/2) b,(n x-p)^2 ≤9*e*d:=by
  have hi:ah (fun x=>(n x-p)^2) a5:=((u.sub P).pow 2)|>iW;rw[<-fx b1 r (fun j=>hi.mono_set (c j))];exact (dM hi (aY) (iF c).eventuallyLE).trans a2
 have f':∑j:A k,∫x in aF (J j) (b/2) b,(o x-v)^2 ≤9*e*d:=by
  have hi:ah (fun x=>(o x-v)^2) a5:=((t.sub P).pow 2)|>iW;rw[<-fx b1 r (fun j=>hi.mono_set (c j))];exact (dM hi (aY) (iF c).eventuallyLE).trans a3
 have d1:∀s:aq, ∑j:A k,∫x in aF (J j) a b,a8 f (D k s x)^2 ≤∫x in ai k,a8 f (D k s x)^2:=fun s=>by
  have hi:ah (fun x=>a8 f (D k s x)^2) (ai k):=by
   have h1:c7 (fun q=>a8 f q^2) ((rM).restrict (D k s '' ai k)):=(fg (((d7 hf).pow 2))).integrableOn;rw[<-iZ k s] at h1;exact (qV h1.1 ((eL k s).aemeasurable (dv k).measurableSet)).mp h1
  rw[<-fx df m (fun j=>hi.mono_set (l j))];exact dM hi (aY) (iF l).eventuallyLE
 have c3:∑j:A k,∫q in bc j,a8 f q^2∂rM≤d:=ud k f hf;have dn:∑j:A k,∫x in aF (J j) (b/2) b,(n x-o x)^2 ≤6*g*d:=by
  calc
   _≤∑j:A k,3*g *((∫x in aF (J j) a b,a8 f (D k T x)^2) +(∫x in aF (J j) a b,a8 f (D k F x)^2) +∫q in bc j,a8 f q^2∂rM):=d4 fun j _=>w j
   _=3*g*((∑j,∫x in aF (J j) a b,a8 f (D k T x)^2) +(∑j,∫x in aF (J j) a b,a8 f (D k F x)^2) +∑j,∫q in bc j,a8 f q^2∂rM):=by
    rw[<-eg,gO,gO]
   _≤3*g*(d+d):=au (by
    have dm:0≤∑j:A k,∫q in c6 k j,a8 f q^2∂rM:=fl fun _ _=>iY
    dsimp only[d,lf] at y ⊢;linarith[d1 T,d1 F,c3,y,dm]) (by positivity)
   _=6*g*d:=by ring
 rw[d0] at b0;simp only[gO,<-eg] at b0;dsimp only[bi,d] at *;linarith
lemma u6{a b:R}(df:1≤a)(_:1≤b)(a1:∀(k:N) [K k](j:A k),rM (bG j)≤L (b*O k^3))(k:N)[K k](f:ad k->R)(hf:bR (M3) M1 1 f)(Fp Fm:E->R)(Ap Am:R)(y:∫x in a5,Fp x^2≤a*∫x in ai k,|f (D k T x)| ^ 2)(s:∫x in a5,Fm x^2≤a*∫x in ai k,|f (D k F x)| ^ 2)(a3 : |Ap - ∫x in ai k,f (D k T x)| ^ 2 ≤a*O k^2*∫x in a5,Fp x^2)(ab : |Am - ∫x in ai k,f (D k F x)| ^ 2 ≤a*O k^2*∫x in a5,Fm x^2): (Ap+Am)^2≤4*(∫x,f x∂rM)^2 +4*(2*a^2+b)*O k^2*∫x,|f x| ^ 2∂rM:=by
 have:=e6 k;have z:=eP k;have c0:(0:R)<k:=kP;set g:R:=∫x,|f x| ^ 2∂rM;set d:R:=∫x,f x∂rM;have ar:0≤g:=iY;have i:g=(∫x in ai k,|f (D k T x)| ^ 2)+(∫x in ai k,|f (D k F x)| ^ 2)+∑j:A k,∫q in c6 k j,|f q| ^ 2∂rM:=gh k (hf.continuous.abs.pow 2);have t:=gh k hf.continuous;set l:R:=Ap - ∫x in ai k,f (D k T x);set m:R:=Am - ∫x in ai k,f (D k F x);set p:R:=∑j:A k,∫q in c6 k j,f q∂rM;have d0:Ap+Am=d+l+m-p:=by dsimp[l,m,p];linarith[t]
 have e1:l^2≤a^2*O k^2*g:=by
  have b2:∫x in ai k,|f (D k T x)| ^ 2≤g:=by
   linarith[i,show 0≤∫x in ai k,|f (D k F x)| ^ 2 from iY,show 0≤∑j:A k,∫q in c6 k j,|f q| ^ 2∂rM from fl fun _ _=>iY]
  calc
   l^2≤|l| ^ 2:=by rw[ak]
   _≤a*O k^2*(a*g):=a3.trans (au (y.trans (au b2 (by linarith))) (by positivity))
   _=a^2*O k^2*g:=by ring
 have e2:m^2≤a^2*O k^2*g:=by
  have b0:∫x in ai k,|f (D k F x)| ^ 2≤g:=by
   linarith[i,show 0≤∫x in ai k,|f (D k T x)| ^ 2 from iY,show 0≤∑j:A k,∫q in c6 k j,|f q| ^ 2∂rM from fl fun _ _=>iY]
  calc
   m^2≤|m| ^ 2:=by rw[ak]
   _≤a*O k^2*(a*g):=ab.trans (au (s.trans (au b0 (by linarith))) (by positivity))
   _=a^2*O k^2*g:=by ring
 have f2:p^2≤b*O k^2*g:=by
  set c:a9 (ad k):=⋃ j:A k,c6 k j;have f1:aM c:=mu fun j=>(m4 j).measurableSet;have o:eH (Function.onFun dO (c6 k)):=fun d3 d2 b1=>(kF (o0 (k:=k)) b1).mono (fun q (h:G _ q.1.1≤2*O k^2)=>show G _ q.1.1≤15*O k^2 by nlinarith[ae z]) (fun q (h:G _ q.1.1≤2*O k^2)=>show G _ q.1.1≤15*O k^2 by nlinarith[ae z]);have w:c7 f (rM):=fg hf.continuous;have r:c7 (fun q=>|f q| ^ 2) (rM):=(fg (hf.continuous.abs.pow 2));have n:p=∫q in c,f q∂rM:=(fx (fun j=>(m4 j).measurableSet) o (fun _=>w.integrableOn)).symm;have d1:wd (rM c)≤b*O k^2:=by
   have cn:rM c≤L (b*O k^2):=by
    calc
     rM c≤∑j:A k,rM (bG j):=(iA _ _).trans (d4 fun j _=>bH (μ:=rM) fun q (h:G j q.1.1≤2*O k^2)=>show G j q.1.1≤9*O k^2 by nlinarith[ae z])
     _≤∑_j:A k,L (b*O k^3):=d4 fun j _=>a1 k j
     _=L (b*O k^2):=by
      simp only[gl,kT,kZ,kY,kW,ia];have c1:((k^3:N):V)=L ((k:R)^3):=by
       rw[mC,<-jg,iu (fo k)]
      rw[c1,<-aQ (by positivity)];congr 1;simp only[O];field_simp
   exact (iv fk cn).trans_eq (f7 (by positivity))
  set v:=wd (rM c);set e:=∫q in c,|f q|∂rM;set I2:=∫q in c,|f q| ^ 2∂rM;have cV:e^2≤v*I2:=by
   by_cases u:v=0
   ·have bf:rM c=0:=((qr _).mp u).resolve_right (r0 _ _)
    simp[e,u,bf]
   ·have c3:0<v:=dr oi (Ne.symm u)
    have h0:0≤∫q in c,(e/v - |f q|)^2∂rM:=iY;have bi:(fun q=>(e/v - |f q|)^2) = fun q=>((e/v)^2-2*(e/v) * |f q|) + |f q| ^ 2:=by
     ext q;ring
    rw[bi,eD (show c7 (fun q=>(e/v)^2-2*(e/v) * |f q|) ((rM).restrict c) from (eS _).sub (w.abs.integrableOn.const_mul _)) r.integrableOn,l9 (eS _) (w.abs.integrableOn.const_mul _),gV,db,e8,co,bo] at h0;have hm:=au h0 c3.le;have hs:v*(v*(e/v)^2-2*(e/v)*e+I2)=v*I2-e^2:=by
     field_simp;ring
    dsimp[v,e,I2] at hm hs ⊢;linarith
  have a2:I2≤g:=k1 r (aY);rw[n]
  calc
   (∫q in c,f q∂rM)^2 ≤ e^2:=by
    rw[<-ak];exact aK (bX _) (by simpa[an] using lc f) 2
   _≤v*I2:=cV
   _≤b*O k^2*g:=ez d1 a2 iY (by positivity)
 have h4:(d+l+m-p)^2≤4*d^2+4*l^2+4*m^2+4*p^2:=by
  nlinarith[aa (d-l),aa (d-m),aa (d+p),aa (l-m),aa (l+p),aa (m+p)]
 rw[d0];linarith
lemma tP{a:R}(_:1≤a)(t:∀(k:N) [K k](j:A k) (f:ad k->R),bR (M3) M1 1 f → ∫q in bG j,|f q| ^ 2∂rM ≤a*(O k^2*(∫q in bc j,a8 f q^2∂rM) +∫x in {x:E|2*O k^2<(U (x-J j))^2/\(U (x-J j))^2<9*O k^2},|f (D k T x)| ^ 2))(k:N)[K k](f:ad k->R)(hf:bR (M3) M1 1 f)(l:E->R)(u:ds l)(n:aE l)(r:∀x:E,(∀j:A k,2*O k^2≤G j (X x))->l x=f (D k T x)): ∑j:A k,∫q in c6 k j,|f q| ^ 2∂rM ≤a*((∫x,a8 f x^2∂rM)+∫x in a5,l x^2):=by
 have:=e6 k;have a3:=eP k;have a1:(0:R)<k:=kP;set d:R:=∫x,a8 f x^2∂rM;have a2:0≤d:=iY;let m:A k->a9 E:=fun j=>{x:E|2*O k^2<(U (x-J j))^2/\(U (x-J j))^2<9*O k^2}
 have y:3*O k<1/(2*(k:R)):=
  calc
   3*O k≤3*(1/(100*(k:R))):=au (cW (o0 (k:=k))) (by norm_num)
   _<1/(2*(k:R)):=by
    rw[eX,eJ (by positivity) (by positivity)];linarith
 obtain⟨_,e,g⟩:=pm (k:=k);have c:∀j,m j⊆cc k/\∀x∈m j,∀j':A k,2*O k^2≤G j' (X x):=fun j=>⟨fun x p=>(e j p).1,fun x p j'=>((e j p).2 j').le⟩;have o:∀j,aM (m j):=fun j=>((a' P ((bI.sub P).norm.pow 2)).inter (a' ((bI.sub P).norm.pow 2) P)).measurableSet;have b:ah (fun x=>l x^2) (cc k):=((n.pow 2).continuousOn.integrableOn_compact (dK (fun _=>-(1/(2*(k:R)))) (fun _=>1-1/(2*(k:R))))).mono_set fun x p i=>bl (p i);have w:∑j:A k,∫x in m j,|f (D k T x)| ^ 2≤∫x in a5,l x^2:=by
  have z:∀j,∫x in m j,|f (D k T x)| ^ 2=∫x in m j,l x^2:=fun j=>cZ (o j) fun x p=>by rw[ak,r x ((c j).2 x p)]
  simp_rw[z];rw[<-fx o g (fun j=>b.mono_set (c j).1),<-(jG (h:=fun x=>l x^2) o0 (n.pow 2).measurable (fun i x=>ao (·^2) (u i x)) b).2];exact dM b (aY) (iF fun j=>(c j).1).eventuallyLE
 have s:O k^2*∑j:A k,∫q in bc j,a8 f q^2∂rM≤d:=by
  have v:c7 (fun q=>a8 f q^2) (rM):=(fg ((d7 hf).pow 2));have h1:∑j:A k,∫q in bc j,a8 f q^2∂rM≤d:=by
   rw[<-fx (fun j=>(m5 j).measurableSet) (kF (o0 (k:=k))) (fun j=>v.integrableOn)];exact k1 v (aY)
  have ab:O k^2≤1:=by
   have:O k≤1:=(cW (o0 (k:=k))).trans (rE (by have:(10:R)≤k:=(by exact_mod_cast o0);linarith) (by positivity));nlinarith
  exact (au h1 (aa _)).trans (by nlinarith)
 calc
  ∑j:A k,∫q in c6 k j,|f q| ^ 2∂rM ≤ ∑j:A k,∫q in bG j,|f q| ^ 2∂rM:=d4 fun j _=>dM
   (fg ((hf.continuous.abs.pow 2))).integrableOn
   (aY)
   (show c6 k j⊆bG j from fun _ h=>show G j _≤9*O k^2 from b3 (h:G j _≤2*O k^2) (by nlinarith[ae a3])).eventuallyLE
  _≤∑j:A k,a*(O k^2*(∫q in bc j,a8 f q^2∂rM) +∫x in m j,|f (D k T x)| ^ 2):=d4 fun j _=>t k j f hf
  _=a*(O k^2*(∑j,∫q in bc j,a8 f q^2∂rM) +∑j,∫x in m j,|f (D k T x)| ^ 2):=by
   rw[<-eg,gO,<-eg]
  _≤a*(d+∫x in a5,l x^2):=au (cx s w) (by linarith)
lemma pZ{e:R}(ab:1≤e)(k:N)[K k](s:aq)(f:ad k->R)(hf:bR (M3) M1 1 f)(m u:E->R)(r:aE m)(l:eo m u c4)(a1:ah (fun x=>u x^2) a5)(a3:∫x in a5,u x^2≤e*∫x in ai k,a8 f (D k s x)^2): let d:=∫x in a5,m x;let g:=∫x,a8 f x^2∂rM;(∫x in a5,(m x-d)^2≤9*e*g)/\(∫x in a5,m x^2≤18*e*g+2*d^2):=by
 have:=e6 k;have o:wd (M a5)=1:=by rw[nV.1];simp
 have a2:da (vR a5):=nV.2;set d:R:=∫x in a5,m x;set g:R:=∫x,a8 f x^2∂rM;have y:g=(∫x in ai k,a8 f (D k T x)^2) +(∫x in ai k,a8 f (D k F x)^2) +∑j:A k,∫q in c6 k j,a8 f q^2∂rM:=gh k ((d7 hf).pow 2);have z:∫x in ai k,a8 f (D k s x)^2≤g:=by
  have b0:0≤∫x in ai k,a8 f (D k T x)^2:=iY;have b1:0≤∫x in ai k,a8 f (D k F x)^2:=iY;have ar:0≤∑j:A k,∫q in c6 k j,a8 f q^2∂rM:=fl fun _ _=>iY
  cases s<;>linarith
 have p:eo m u a5:=⟨l.1.mono (jp _),l.2.1,l.2.2.1,fun b c=>let ⟨i,hE,h⟩:=l.2.2.2.1 b c;⟨i,hE,fun t v _=>h t v (by simp)⟩,fun a c=>let ⟨i,hE,h⟩:=l.2.2.2.2.1 a c;⟨i,hE,fun t v _=>h t v (by simp)⟩,fun a b=>let ⟨i,hE,h⟩:=l.2.2.2.2.2 a b;⟨i,hE,fun t v _=>h t v (by simp)⟩⟩;have n:=m8 (lo:=0) (hi:=1) (fun _=>ie) a1 p;simp only[Pi.one_apply,Pi.zero_apply,e',ph] at n;change ∫x in a5,(m x-(wd (M a5))⁻¹*d)^2 ≤3*(1+1+1)*∫x in a5,u x^2 at n;rw[o,inv_one,bM] at n;have hp:∫x in a5,(m x-d)^2≤9*e*g:=n.trans (by nlinarith[au z (by linarith:0≤e)]);refine⟨hp,?_⟩;have hi:ah (fun x=>(m x-d)^2) a5:=iW ((r.sub P).pow 2);have w:ah (fun _:E=>2*d^2) a5:=eS _
 calc
  ∫x in a5,m x^2 ≤ ∫x in a5,(2*(m x-d)^2+2*d^2):=l8 (iW (r.pow 2)) ((hi.const_mul 2).add w)
   fun x=>by nlinarith[aa (m x-2*d)]
  _=2*(∫x in a5,(m x-d)^2)+2*d^2:=by
   rw[eD (hi.const_mul 2) w,db,gV,e8,co,o,lL]
  _≤18*e*g+2*d^2:=by linarith
lemma w2: ∃(h0:R)(n:N),0<h0/\10≤n/\ ∀(k:N),n≤k->∀[K k](f:ad k->R),bR (M3) M1 1 f → ∫x,|f x| ^ 2∂rM ≤h0*((∫x,a8 f x^2∂rM)+(∫x,f x∂rM)^2):=by
 obtain⟨c,q,cn⟩:=px;obtain⟨h,_,a,_,_,_,dp,_,gP,_,_,_,f3⟩:=lT;obtain⟨dn,gf,f'⟩:=sN;set d:R:=(196608/7:R)*(54*c+18*dn);set o:R:=(1+a)*(36*c+d+4)+a;set e:R:=4*(1+a)*(2*c^2+h);obtain⟨l,hN⟩:=p4 ((2*e)^(1/6:R)+10);let n:N:=max 10 l;refine⟨2*o,n,by positivity,cJ _ _,fun k ar hk f s=>?_⟩;have:=e6 k;have he:=eP k;have dm:(0:R)<k:=kP;set L2:R:=∫x,|f x| ^ 2∂rM;set b:R:=∫x,a8 f x^2∂rM;set g:R:=∫x,f x∂rM;have b1:0≤L2:=iY;have d0:0≤b:=iY;have t:=gh k (s.continuous.abs.pow 2);have h9:=gh k ((d7 s).pow 2);have h7:=gh k s.continuous;obtain⟨Fp,Gp,c3,_,u,_,_,ab,m,e2,c0,d3,y,e1⟩:=cn k T f s;obtain⟨Fm,Gm,f2,_,c1,_,_,w,z,gK,bi,cV,a3,gw⟩:=cn k F f s;have ha:wd (M a5)=1:=by
  rw[a5,cf (lo:=0) (hi:=1) (fun _=>bN),d9];norm_num
 set Ap:R:=∫x in a5,Fp x;set Am:R:=∫x in a5,Fm x;obtain⟨v,bf⟩:=pZ q k T f s Fp Gp u ab c0 y;obtain⟨a1,b0⟩:=pZ q k F f s Fm Gm c1 w bi a3;have hc:(Ap-Am)^2≤d*b:=t' q gf (fun k _=>f' k) k f s Fp Gp Fm Gm c3 u ab m c0 y f2 c1 w z bi a3 Ap Am v a1;have df:=u6 q dp (fun k _ j=>(f3 k j).1) k f s Fp Fm Ap Am d3 cV e1 gw;have p:=tP gP (fun k _ j f s=>((f3 k j).2.2.2 f s).2) k f s Fp c3 u m;have d2:∫x in ai k,|f (D k T x)| ^ 2≤∫x in a5,Fp x^2:=by
  rw[cZ (dv k).measurableSet fun x hx=>(ak _).trans (ao (·^2) (m x fun j=>(hx.2 j).le).symm)];exact dM e2 (aY) (show ai k⊆a5 from fun x hx i=>bl (hx.1 i)).eventuallyLE
 have d1:∫x in ai k,|f (D k F x)| ^ 2≤∫x in a5,Fm x^2:=by
  rw[cZ (dv k).measurableSet fun x hx=>(ak _).trans (ao (·^2) (z x fun j=>(hx.2 j).le).symm)];exact dM gK (aY) (show ai k⊆a5 from fun x hx i=>bl (hx.1 i)).eventuallyLE
 have a2:(∫x in a5,Fp x^2)+∫x in a5,Fm x^2 ≤(36*c+d)*b+4*g^2 +4*(2*c^2+h)*O k^2*L2:=by
  have h1:=bf;have h2:=b0;have hb:2*Ap^2+2*Am^2=(Ap+Am)^2+(Ap-Am)^2:=by ring
  linarith
 have g0:L2 ≤ o*(b+g^2)+e*O k^2*L2:=by
  have h4:0≤∫x in a5,Fp x^2:=iY;have h6:0≤∫x in a5,Fm x^2:=iY;have h3:L2≤(1+a)*((∫x in a5,Fp x^2)+∫x in a5,Fm x^2) +a*b:=by
   have:L2≤(∫x in a5,Fp x^2)+(∫x in a5,Fm x^2) +a*(b+∫x in a5,Fp x^2):=by
    dsimp only[L2,b,lf] at t p ⊢;linarith[t,d2,d1,p]
   nlinarith
  have b2:L2≤(1+a)*((36*c+d)*b+4*g^2)+a*b +e*O k^2*L2:=by
   have:=au a2 (show 0≤1+a by positivity);dsimp only[e];linarith
  refine b2.trans (cx ?_ bz);have hg:0≤d:=by positivity
  have h1:(1+a)*(36*c+d)+a ≤ o:=cx (au (by linarith) (by linarith)) bz;have h2:(1+a)*4 ≤ o:=(au (by linarith) (by linarith)).trans (pa (by linarith));have p1:=c8 h1 d0;have p2:=c8 h2 (aa g);linarith
 have r:e*O k^2≤1/2:=by
  have h8:((2*e)^(1/6:R):R)<(k:R):=by
   have:(l:R)≤(k:R):=by exact_mod_cast (cE 10 l).trans ar
   linarith
  have hd:2*e≤(k:R)^6:=by
   have h1:=aK (by positivity) h8.le 6;rw[<-dg,<-d5 (by positivity),show (1:R)/6*(6:N)=1 by norm_num,li] at h1;exact h1
  have f1:O k^2=((k:R)^6)⁻¹:=by simp only[O];ring
  rw[f1,<-rC,eV (fu dm 6)];linarith
 have:e*O k^2*L2≤(1/2:R)*L2:=c8 r b1;linarith
end Q
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75812.main) := by
  intro hmain
  obtain ⟨κ, hκ, hvol⟩ := Q.w4
  obtain ⟨C_S, hCS, hsob⟩ := Q.w3
  obtain ⟨C_P, k₀, hCP, hk₀, hpoin⟩ := Q.w2
  obtain ⟨C_area, hCa, harea⟩ := Q.sM
  obtain ⟨I, hI, hiso⟩ := hmain 3 (by norm_num) κ C_S C_P hκ hCS hCP
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * C_area ^ 3 / I) ^ (1 / 9 : ℝ) + 1)
  let k : ℕ := max k₀ (N + 1)
  have hk10 : Fact (10 ≤ k) := ⟨le_trans hk₀ (le_max_left _ _)⟩
  have hres := hiso (Q.ad k) (hvol k) (hsob k) (hpoin k (le_max_left _ _))
    (Q.cQ k) (Q.w7 k) (Q.w8 k).1.le
  have har : 0 ≤ (Q.H 2 (frontier (Q.cQ k))).toReal := ENNReal.toReal_nonneg
  have hvΩ : (1 / 2 : ℝ) ≤ (Q.H 3 (Q.cQ k)).toReal := (Q.w8 k).2
  have hquot : (OMA.S_mo_75812.riemannianMeasure (3 - 1) (frontier (Q.cQ k))).toReal ^ 3 /
      (OMA.S_mo_75812.riemannianMeasure 3 (Q.cQ k)).toReal ^ (3 - 1) ≤
      4 * C_area ^ 3 * Q.O k ^ 3 := by
    change (Q.H 2 (frontier (Q.cQ k))).toReal ^ 3 /
        (Q.H 3 (Q.cQ k)).toReal ^ 2 ≤ _
    have hnum : (Q.H 2 (frontier (Q.cQ k))).toReal ^ 3 ≤
        (C_area * Q.O k) ^ 3 :=
      pow_le_pow_left₀ har (harea k).1 3
    have hden : (1 / 4 : ℝ) ≤ (Q.H 3 (Q.cQ k)).toReal ^ 2 := by nlinarith
    calc (Q.H 2 (frontier (Q.cQ k))).toReal ^ 3 /
          (Q.H 3 (Q.cQ k)).toReal ^ 2
        ≤ (C_area * Q.O k) ^ 3 / (1 / 4 : ℝ) :=
          div_le_div₀ (by have := Q.dw hk10.out; positivity) hnum (by norm_num) hden
      _ = 4 * C_area ^ 3 * Q.O k ^ 3 := by ring
  have hlt : 4 * C_area ^ 3 * Q.O k ^ 3 < I := by
    have hkgt : (4 * C_area ^ 3 / I) ^ (1 / 9 : ℝ) < (k : ℝ) := by
      have : (N : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _)
      linarith
    have hk9 : 4 * C_area ^ 3 / I < (k : ℝ) ^ 9 := by
      have h1 := pow_lt_pow_left₀ hkgt (by positivity) (by norm_num : 9 ≠ 0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 : ℝ) / 9 * (9 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := hk10.out; omega)
    have hε3 : Q.O k ^ 3 = ((k : ℝ) ^ 9)⁻¹ := by simp only [Q.O]; ring
    rw [hε3, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hkpos 9)]
    linarith [(div_lt_iff₀ hI).mp hk9]
  linarith
end
