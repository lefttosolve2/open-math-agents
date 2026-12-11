import CompatibleRows
import LowRowRank
import LowPhysicalMatch
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower
namespace LowPhysical
private theorem equiv_filter_card {n : ℕ} (p : Fin n≃Fin n) (f : Fin n→Prop) [DecidablePred f] :
    (Finset.univ.filter (fun v => f (p v))).card=(Finset.univ.filter f).card := by
  have e := p.sum_comp (fun v => if f v then (1:ℕ) else 0)
  simpa using e

private theorem AxisFlowData.sort {n D : ℕ} {w a : Fin n→ℤ} (F : AxisFlowData D w a)
    (p : Fin n≃Fin n) {s : Fin n→ℤ} (hs : ∀ v,s v=w (p v)) : AxisFlowData D s (a ∘ p) := by
  have card := equiv_filter_card p
  constructor
  · intro v; simpa [hs] using F.bounds (p v)
  · intro h
    simpa only [Function.comp_apply,hs,p.sum_comp (fun v=> if a v=h then w v else 0)] using
      (p.sum_comp (fun v=> if a v=h then w v else 0)).trans (F.edge h)
  · intro h
    simp only [Function.comp_apply,hs]
    rw [card (fun v=>a v+w v=h),card (fun v=>a v=h)]
    exact F.degree h
  · change 2≤(Finset.univ.filter (fun v=>a (p v)=0)).card
    rw [card (fun v=>a v=0)]
    exact F.outer

end LowPhysical

theorem compatible_rows_with_match_count (perfect : HasPerfectDissection 14) :
    ∃ P : CompatibleRows 14, ∀ S : Finset (Fin 3), (∀ k∈S,5≤(P.row k).r) →
      3*S.card≤(Finset.univ.filter (fun v=>P.w v<0 ∧ ∃u,P.w u= -P.w v)).card := by
  classical
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,unique,L,hL,sides⟩ := dissection_corners_equilateral (by decide) perfect
  have orient (v) := orientations_of_tiling b shape cov dis (e:=f 0) (corn 0).1.ne' (corn 0).2.2 v
  let tile (v : Fin 14) : OrientedTile b (T v) :=
    if hu : Nonempty (UpTriangle b (T v)) then Sum.inl hu.some else Sum.inr ((orient v).resolve_left hu).some
  obtain ⟨D,w,a,pd,bound,wi,ai,_,_⟩ := integer_vertex_grid b shape cov dis per tile
  have pos : (0:ℝ)<D := by exact_mod_cast pd
  have nonzero (v) : w v≠0 := by
    intro e; have h := wi v; rw [e,Int.cast_zero] at h
    exact mul_ne_zero pos.ne' (tile v).signed_ne_zero h
  have inj : Function.Injective w := by
    intro x y eq
    by_contra ne
    have hw := mul_left_cancel₀ pos.ne' ((wi x).trans (eq ▸ (wi y).symm))
    obtain ⟨v,hv⟩ := (tile x).translate_of_equal_signed_width (tile y) hw
    exact per x y ne v hv
  have corner (j) : b j∈T (f j) := by
    rw [(corn j).2.2]
    exact ⟨b j,subset_convexHull ℝ _ (mem_range_self _),homothety_apply_same ..⟩
  obtain ⟨p,s,hs⟩ := sort_signed_widths w inj
  have sr (i) : ∃ R : OrderedAxisRow D s, ∀ v,R.height (R.tail v)=a i (p v) :=
    ordered_row_of_flow pd (fun v => hs v ▸ nonzero (p v)) s.injective
      (LowPhysical.AxisFlowData.sort (axis_flow_of_tiling b shape cov dis tile pd w (a i) i wi (ai i) f corner) p hs)
  choose row boundRow using sr
  have upIff (v) : 0<w v ↔ Nonempty (UpTriangle b (T v)) := by
    have e := wi v
    by_cases hu : Nonempty (UpTriangle b (T v))
    · rw [show tile v=Sum.inl hu.some by simp [tile,hu]] at e
      change (D:ℝ)*hu.some.g=(w v:ℝ) at e
      exact iff_of_true (by exact_mod_cast e ▸ mul_pos pos hu.some.pos) hu
    · let V := ((orient v).resolve_left hu).some
      rw [show tile v=Sum.inr V by simp [tile,hu,V]] at e
      change (D:ℝ)* -V.g=(w v:ℝ) at e
      have neg : w v<0 := by exact_mod_cast (e ▸ mul_neg_of_pos_of_neg pos (neg_neg_of_pos V.pos) : (w v:ℝ)<0)
      exact iff_of_false (by omega) hu
  have dnIff (v) : w v<0 ↔ ¬Nonempty (UpTriangle b (T v)) := by rw [←upIff]; have := nonzero v; omega
  have upCard := seven_uprights_required b t f T side shape cov dis per corn unique hL sides
  have dnCard := four_inverted_required b t f T side shape cov dis per corn unique hL sides
  rw [Fintype.card_subtype] at dnCard
  let P : CompatibleRows 14 := by
    refine ⟨D,pd,bound,s,fun v => hs v ▸ nonzero (p v),?_,?_,row,?_⟩
    · simp_rw [hs,upIff]
      rw [LowPhysical.equiv_filter_card p (fun v => Nonempty (UpTriangle b (T v)))]
      exact upCard
    · simp_rw [hs,dnIff]
      rw [LowPhysical.equiv_filter_card p (fun v => ¬Nonempty (UpTriangle b (T v)))]
      exact dnCard
    intro v
    simp_rw [boundRow,hs]
    have eq : (w (p v):ℝ)+∑ i,(a i (p v):ℝ)=D := by
      simp_rw [←wi,←ai,←Finset.mul_sum,←mul_add,(tile _).level_sum,mul_one]
    exact_mod_cast eq

  refine ⟨P,?_⟩
  intro S high
  let inv (z : {z : Fin 14 // ¬Nonempty (UpTriangle b (T z))}) := ((orient z.val).resolve_left z.property).some
  have count := physical_match_count shape cov dis per tile inv f corner S (by
    intro i hi
    rw [OrderedAxisRow.physical_rank (row i) pd (fun z=>(tile z).level i) p (fun v=>by
      rw [boundRow]; exact (ai i (p v)).symm)]
    exact high i hi)
  have hz (u) : w u<0 ↔ (tile u).signedWidth<0 := by
    have h := wi u
    rw [←Int.cast_lt_zero (R:=ℝ),←h]
    simpa only [mul_zero] using (mul_lt_mul_iff_right₀ pos : (D:ℝ)*(tile u).signedWidth < (D:ℝ)*0 ↔ (tile u).signedWidth<0)
  have pair (u v) : w u= -w v ↔ (tile u).signedWidth= -(tile v).signedWidth := by
    rw [←Int.cast_inj (α:=ℝ),Int.cast_neg,←wi,←wi,←mul_neg,mul_right_inj' pos.ne']
  have eq (v) : (s v<0 ∧ ∃u,s u= -s v) ↔ ((tile (p v)).signedWidth<0 ∧
      ∃u,(tile u).signedWidth= -(tile (p v)).signedWidth) := by
    rw [hs,hz]
    constructor
    · rintro ⟨hn,u,hu⟩
      exact ⟨hn,p u,(pair _ _).mp (by simpa only [hs] using hu)⟩
    · rintro ⟨hn,u,hu⟩
      exact ⟨hn,p.symm u,by simpa only [hs,p.apply_symm_apply] using (pair u (p v)).mpr hu⟩
  change 3*S.card≤(Finset.univ.filter (fun v=>s v<0 ∧ ∃u,s u= -s v)).card
  simp_rw [eq]
  rw [LowPhysical.equiv_filter_card p (fun v => (tile v).signedWidth<0 ∧ ∃u,(tile u).signedWidth= -(tile v).signedWidth)]
  exact count
end TriLower
