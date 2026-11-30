import OMAStatements.S_mo_357041
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic

open Set MeasureTheory
open scoped Pointwise Matrix

namespace OMA357041

abbrev Pt := ℝ × ℝ

def sq : Set Pt := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The open and closed reference triangles for the determinant area formula. -/
def simplex (strict : Bool) : Set Pt :=
  if strict then {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}
  else {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

theorem closed_simplex_meas : MeasurableSet (simplex false) := by
  change MeasurableSet ({q : Pt | 0 ≤ q.1} ∩ ({q | 0 ≤ q.2} ∩ {q | q.1 + q.2 ≤ 1}))
  exact (isClosed_le continuous_const continuous_fst).measurableSet.inter
    ((isClosed_le continuous_const continuous_snd).measurableSet.inter
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet)

theorem half_integral : (∫ x in (0 : ℝ)..1, (1 - x)) = 1 / 2 := by
  have hf : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have hg : Continuous (fun x : ℝ => x) := continuous_id
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)]
  norm_num [intervalIntegral.integral_const, integral_id]

theorem simplex_vol (b : Bool) : volume (simplex b) = ENNReal.ofReal (1/2) := by
  cases b
  · change (volume : Measure ℝ).prod volume (simplex false) = _
    rw [Measure.prod_apply closed_simplex_meas]
    have h : (fun x : ℝ => volume (Prod.mk x ⁻¹' simplex false)) =
        (Icc (0:ℝ) 1).indicator (fun x => ENNReal.ofReal (1-x)) := by
      funext x
      by_cases hx : x ∈ Icc (0:ℝ) 1
      · rw [indicator_of_mem hx]
        have hs : Prod.mk x ⁻¹' simplex false = Icc 0 (1-x) := by
          ext y
          change (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) ↔ _
          simp only [mem_Icc, hx.1, true_and]
          constructor <;> rintro ⟨hy, h⟩ <;> exact ⟨hy, by linarith⟩
        rw [hs, Real.volume_Icc, sub_zero]
      · rw [indicator_of_notMem hx]
        by_cases h0 : 0 ≤ x
        · have h1 : 1 < x := lt_of_not_ge fun h => hx ⟨h0,h⟩
          have hs : Prod.mk x ⁻¹' simplex false = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            rintro y ⟨_, hy, hxy⟩
            linarith
          rw [hs, measure_empty]
        · have hs : Prod.mk x ⁻¹' simplex false = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            rintro y ⟨hy, _, _⟩
            exact h0 hy
          rw [hs, measure_empty]
    rw [h, lintegral_indicator measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal
        (by exact (continuous_const.sub continuous_id).integrableOn_Icc)]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, half_integral]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using sub_nonneg.mpr hx.2
  · have hs : simplex true = regionBetween (fun _ => 0) (fun x => 1-x) (Ioo 0 1) := by
      ext q
      rcases q with ⟨x,y⟩
      change (0 < x ∧ 0 < y ∧ x + y < 1) ↔ ((x ∈ Ioo (0:ℝ) 1) ∧ y ∈ Ioo 0 (1-x))
      simp only [mem_Ioo]
      constructor
      · rintro ⟨hx,hy,hxy⟩
        exact ⟨⟨hx,by linarith⟩,hy,by linarith⟩
      · rintro ⟨⟨hx,_⟩,hy,hxy⟩
        exact ⟨hx,hy,by linarith⟩
    change (volume : Measure ℝ).prod volume (simplex true) = _
    rw [hs, volume_regionBetween_eq_integral
      (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((show Continuous (fun x : ℝ => 1-x) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo (fun x hx => sub_nonneg.mpr hx.2.le)]
    simp only [Pi.sub_apply, sub_zero]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, half_integral]

def xyMat (u v : Pt) : Matrix (Fin 2) (Fin 2) ℝ := !![u.1,v.1;u.2,v.2]

def jac (u v : Pt) : ℝ := u.1*v.2 - u.2*v.1

def pairMap (u v : Pt) (q : Pt) : Pt := q.1 • u + q.2 • v

theorem pairMap_mat (u v q : Pt) :
    pairMap u v q =
      MeasurableEquiv.finTwoArrow ((xyMat u v).toLin' (MeasurableEquiv.finTwoArrow.symm q)) := by
  rcases q with ⟨x,y⟩
  ext <;> simp [pairMap, xyMat, Matrix.toLin'_apply]

theorem volume_equiv_image {A B : Type*} [MeasureSpace A] [MeasureSpace B]
    (e : A ≃ᵐ B) (he : MeasurePreserving e volume volume) (s : Set A) :
    volume (e '' s) = volume s := by
  conv_lhs => rw [← he.map_eq, MeasurableEquiv.map_apply, Set.preimage_image_eq _ e.injective]

theorem translate_area (p : Pt) (s : Set Pt) :
    volume ((fun q => p+q) '' s) = volume s := by
  let e := (MeasurableEquiv.addLeft p.1).prodCongr (MeasurableEquiv.addLeft p.2)
  have hp : MeasurePreserving e (volume : Measure Pt) volume :=
    (measurePreserving_add_left (volume : Measure ℝ) p.1).prod
      (measurePreserving_add_left (volume : Measure ℝ) p.2)
  exact volume_equiv_image e hp s

/-- An affine image scales plane Lebesgue measure by the absolute determinant. -/
theorem area_image (p u v : Pt) (s : Set Pt) :
    volume ((fun q => p + pairMap u v q) '' s) = ENNReal.ofReal |jac u v| * volume s := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have he := volume_preserving_finTwoArrow ℝ
  have hm : (fun q => p + pairMap u v q) '' s =
      (fun z => p + z) '' (e '' ((xyMat u v).toLin' '' (e.symm '' s))) := by
    simp only [image_image]
    congr 1
    funext q
    exact congrArg (fun z => p + z) (pairMap_mat u v q)
  rw [hm, translate_area, volume_equiv_image e he, Measure.addHaar_image_linearMap,
    volume_equiv_image e.symm (he.symm e), LinearMap.det_toLin']
  congr 2
  simp [xyMat, jac, Matrix.det_fin_two, mul_comm]

def tri (strict : Bool) (a b c : Pt) : Set Pt :=
  (fun q => a + pairMap (b-a) (c-a) q) '' simplex strict

theorem tri_coords (a b c : Pt) (s t : ℝ) :
    a + pairMap (b-a) (c-a) (s,t) = (1-s-t) • a + s • b + t • c := by
  ext <;> simp [pairMap] <;> ring

theorem convex_tri_mem {K : Set Pt} (hK : Convex ℝ K) {a b c : Pt}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (strict : Bool) : tri strict a b c ⊆ K := by
  rintro q ⟨⟨s,t⟩,h,rfl⟩
  have h' : 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 := by
    cases strict
    · exact h
    · exact ⟨h.1.le,h.2.1.le,h.2.2.le⟩
  change a + pairMap (b-a) (c-a) (s,t) ∈ K
  rw [tri_coords]
  let w : Fin 3 → ℝ := ![1-s-t,s,t]
  let v : Fin 3 → Pt := ![a,b,c]
  have hw (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
    fin_cases i <;> simp [w] <;> linarith [h'.1,h'.2.1,h'.2.2]
  have hv (i : Fin 3) (_ : i ∈ Finset.univ) : v i ∈ K := by
    fin_cases i <;> simp [v,ha,hb,hc]
  have hs : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three]; ring
  simpa [w,v,Fin.sum_univ_three] using hK.sum_mem hw hs hv

def lm (u v : Pt) : Pt →ₗ[ℝ] Pt :=
  (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap.comp
    ((xyMat u v).toLin'.comp (LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap)

def am (p u v : Pt) : Pt →ᵃ[ℝ] Pt :=
  (AffineEquiv.vaddConst ℝ p).toAffineMap.comp (lm u v).toAffineMap

theorem am_apply (p u v q : Pt) : am p u v q = p + pairMap u v q := by
  rw [pairMap_mat]
  change _ + p = p + _
  exact add_comm _ _

noncomputable def ae (p u v : Pt) (h : jac u v ≠ 0) : Pt ≃ᵃ[ℝ] Pt :=
  let em := ((xyMat u v).toLin').equivOfDetNeZero
    (by simpa [LinearMap.det_toLin', xyMat, jac, Matrix.det_fin_two, mul_comm] using h)
  (((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans em).trans
    (LinearEquiv.finTwoArrow ℝ ℝ)).toAffineEquiv.trans (AffineEquiv.vaddConst ℝ p)

theorem ae_apply (p u v q : Pt) (h : jac u v ≠ 0) :
    ae p u v h q = p + pairMap u v q :=
  am_apply p u v q

theorem closed_simplex_hull :
    simplex false = convexHull ℝ ({(0,0),(1,0),(0,1)} : Set Pt) := by
  have hconv : Convex ℝ (simplex false) := by
    rintro ⟨x,y⟩ hx ⟨z,w⟩ hz a b ha hb hab
    change 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 at hx
    change 0 ≤ z ∧ 0 ≤ w ∧ z+w ≤ 1 at hz
    change 0 ≤ a*x+b*z ∧ 0 ≤ a*y+b*w ∧ a*x+b*z+(a*y+b*w) ≤ 1
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hz.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hz.2.1), ?_⟩
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.2), mul_nonneg hb (sub_nonneg.mpr hz.2.2)]
  apply Subset.antisymm
  · have htri : tri false (0,0) (1,0) (0,1) = simplex false := by
      unfold tri
      have hf : (fun q : Pt => (0,0) + pairMap ((1,0)-(0,0)) ((0,1)-(0,0)) q) = id := by
        funext q
        ext <;> simp [pairMap]
      rw [hf, image_id]
    rw [← htri]
    apply convex_tri_mem (convex_convexHull _ _)
    all_goals apply subset_convexHull ℝ; simp
  · apply convexHull_min _ hconv
    intro q hq
    simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num [simplex]

theorem tri_eq (a b c : Pt) : tri false a b c = OMA.S_mo_357041.triangle a b c := by
  unfold tri OMA.S_mo_357041.triangle
  simp_rw [← am_apply]
  rw [closed_simplex_hull, AffineMap.image_convexHull]
  congr 1
  simp only [image_insert_eq, image_singleton]
  have h0 : am a (b-a) (c-a) (0,0) = a := by rw [am_apply]; simp [pairMap]
  have h1 : am a (b-a) (c-a) (1,0) = b := by rw [am_apply]; simp [pairMap]
  have h2 : am a (b-a) (c-a) (0,1) = c := by rw [am_apply]; simp [pairMap]
  rw [h0,h1,h2]

theorem tri_volume (strict : Bool) (a b c : Pt) :
    volume (tri strict a b c) = ENNReal.ofReal (|jac (b-a) (c-a)| / 2) := by
  rw [tri, area_image, simplex_vol, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

theorem sq_volume : volume sq = 1 := by
  rw [sq, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc]

theorem parallel_eq (p u v : Pt) :
    OMA.S_mo_357041.parallelogram p u v = (fun q => p + pairMap u v q) '' sq := by
  ext q
  constructor
  · rintro ⟨s,t,hs,hs',ht,ht',rfl⟩
    exact ⟨(s,t),⟨⟨hs,hs'⟩,⟨ht,ht'⟩⟩,by simp [pairMap,add_assoc]⟩
  · rintro ⟨⟨s,t⟩,⟨⟨hs,hs'⟩,⟨ht,ht'⟩⟩,rfl⟩
    exact ⟨s,t,hs,hs',ht,ht',by simp [pairMap,add_assoc]⟩

theorem unit_parallel_jac {p u v : Pt}
    (h : volume (OMA.S_mo_357041.parallelogram p u v) = 1) : |jac u v| = 1 := by
  rw [parallel_eq,area_image,sq_volume,mul_one] at h
  have q := congrArg ENNReal.toReal h
  simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using q

/-- Reflect a coordinate so that the selected side of the square is at coordinate 1. -/
def ref (d : Bool) (x : ℝ) : ℝ := if d then x else 1-x

def edge (d : Bool) : ℝ := if d then 1 else 0

def wingX (d : Bool) (p : Pt) : Set Pt :=
  if 1 < ref d p.1 then tri true (edge d,0) (edge d,1) p else ∅

def wingY (d : Bool) (p : Pt) : Set Pt :=
  if 1 < ref d p.2 then tri true (0,edge d) (1,edge d) p else ∅

theorem wingX_data {d : Bool} {p q : Pt} (hq : q ∈ wingX d p) (e : Bool) :
    ∃ t : ℝ, 0 < t ∧ 1 < ref d p.1 ∧ ref d q.1 - 1 = t * (ref d p.1 - 1) ∧
      ref e q.2 - 1 < t * (ref e p.2 - 1) := by
  unfold wingX at hq
  split at hq
  next hp =>
    rcases hq with ⟨⟨s,t⟩,hs,rfl⟩
    change 0 < s ∧ 0 < t ∧ s+t < 1 at hs
    dsimp only
    rw [tri_coords]
    refine ⟨t,hs.2.1,hp,?_,?_⟩
    · cases d <;> simp [ref,edge]
      ring
    · cases e <;> simp [ref,edge] <;> linarith [hs.1,hs.2.2]
  next => exact False.elim hq

theorem wingY_data {d : Bool} {p q : Pt} (hq : q ∈ wingY d p) (e : Bool) :
    ∃ t : ℝ, 0 < t ∧ 1 < ref d p.2 ∧ ref d q.2 - 1 = t * (ref d p.2 - 1) ∧
      ref e q.1 - 1 < t * (ref e p.1 - 1) := by
  unfold wingY at hq
  split at hq
  next hp =>
    rcases hq with ⟨⟨s,t⟩,hs,rfl⟩
    change 0 < s ∧ 0 < t ∧ s+t < 1 at hs
    dsimp only
    rw [tri_coords]
    refine ⟨t,hs.2.1,hp,?_,?_⟩
    · cases d <;> simp [ref,edge]
      ring
    · cases e <;> simp [ref,edge] <;> linarith [hs.1,hs.2.2]
  next => exact False.elim hq

/-- Adjacent exterior triangles are disjoint when their apices maximize the
respective reflected coordinates. A common point would force each apex
coefficient to be strictly smaller than the other. -/
theorem wing_cross {d e : Bool} {p r : Pt}
    (hx : ref d r.1 ≤ ref d p.1) (hy : ref e p.2 ≤ ref e r.2) :
    Disjoint (wingX d p) (wingY e r) := by
  rw [Set.disjoint_left]
  intro q hxq hyq
  obtain ⟨s,hs,hp,hqs,hqsy⟩ := wingX_data hxq e
  obtain ⟨t,ht,hr,hqt,hqtx⟩ := wingY_data hyq d
  have hst : s < t := (mul_lt_mul_iff_of_pos_right (sub_pos.mpr hp)).mp <|
    calc
      _ = ref d q.1 - 1 := hqs.symm
      _ < t * (ref d r.1-1) := hqtx
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hx 1) ht.le
  have hts : t < s := (mul_lt_mul_iff_of_pos_right (sub_pos.mpr hr)).mp <|
    calc
      _ = ref e q.2 - 1 := hqt.symm
      _ < s * (ref e p.2-1) := hqsy
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hy 1) hs.le
  exact (lt_asymm hst hts)

theorem wingX_out {d : Bool} {p q : Pt} (h : q ∈ wingX d p) : 1 < ref d q.1 := by
  obtain ⟨t,ht,hp,hq,_⟩ := wingX_data h true
  exact sub_pos.mp (hq ▸ mul_pos ht (sub_pos.mpr hp))

theorem wingY_out {d : Bool} {p q : Pt} (h : q ∈ wingY d p) : 1 < ref d q.2 := by
  obtain ⟨t,ht,hp,hq,_⟩ := wingY_data h true
  exact sub_pos.mp (hq ▸ mul_pos ht (sub_pos.mpr hp))

theorem wingX_vol (d : Bool) (p : Pt) (h : 1 ≤ ref d p.1) :
    volume.real (wingX d p) = (ref d p.1 - 1) / 2 := by
  unfold wingX Measure.real
  split
  next hp =>
    rw [tri_volume]
    have hj : |jac ((edge d,1) - (edge d,0)) (p - (edge d,0))| =
        ref d p.1 - 1 := by
      cases d
      · have hh : p.1 < 0 := by simp [ref] at hp; linarith
        simp [edge, ref, jac, abs_of_nonneg (neg_nonneg.mpr hh.le)]
      · have hh : 1 < p.1 := hp
        simp [edge, ref, jac, abs_of_nonpos (sub_nonpos.mpr hh.le)]
    rw [hj, ENNReal.toReal_ofReal (by linarith)]
  next hp =>
    rw [measure_empty, ENNReal.toReal_zero]
    linarith

theorem wingY_vol (d : Bool) (p : Pt) (h : 1 ≤ ref d p.2) :
    volume.real (wingY d p) = (ref d p.2 - 1) / 2 := by
  unfold wingY Measure.real
  split
  next hp =>
    rw [tri_volume]
    have hj : |jac ((1,edge d) - (0,edge d)) (p - (0,edge d))| =
        ref d p.2 - 1 := by
      cases d
      · have hh : p.2 < 0 := by simp [ref] at hp; linarith
        simp [edge, ref, jac, abs_of_nonpos hh.le]
      · have hh : 1 < p.2 := hp
        simp [edge, ref, jac, abs_of_nonneg (sub_nonneg.mpr hh.le)]
    rw [hj, ENNReal.toReal_ofReal (by linarith)]
  next hp =>
    rw [measure_empty, ENNReal.toReal_zero]
    linarith

theorem simplex_open : IsOpen (simplex true) := by
  change IsOpen ({q : Pt | 0 < q.1} ∩ ({q | 0 < q.2} ∩ {q | q.1 + q.2 < 1}))
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

theorem tri_open {a b c : Pt} (h : jac (b-a) (c-a) ≠ 0) : IsOpen (tri true a b c) := by
  unfold tri
  simp_rw [← ae_apply a (b-a) (c-a) _ h]
  change IsOpen ((ae a (b-a) (c-a) h).toEquiv '' simplex true)
  rw [Equiv.image_eq_preimage_symm]
  exact simplex_open.preimage (ae a (b-a) (c-a) h).symm.continuous_of_finiteDimensional

theorem wingX_open (d : Bool) (p : Pt) : IsOpen (wingX d p) := by
  unfold wingX
  split
  next h =>
    apply tri_open
    cases d <;> simp [edge,ref,jac] at h ⊢ <;> linarith
  next => exact isOpen_empty

theorem wingY_open (d : Bool) (p : Pt) : IsOpen (wingY d p) := by
  unfold wingY
  split
  next h =>
    apply tri_open
    cases d <;> simp [edge,ref,jac] at h ⊢ <;> linarith
  next => exact isOpen_empty

theorem edge_Icc (d : Bool) : edge d ∈ Icc (0 : ℝ) 1 := by
  cases d <;> norm_num [edge]

theorem wingX_sub {K : Set Pt} (hc : Convex ℝ K) (hs : sq ⊆ K)
    (d : Bool) {p : Pt} (hp : p ∈ K) : wingX d p ⊆ K := by
  unfold wingX
  split
  · exact convex_tri_mem hc (hs ⟨edge_Icc d,by norm_num⟩)
      (hs ⟨edge_Icc d,by norm_num⟩) hp true
  · exact empty_subset _

theorem wingY_sub {K : Set Pt} (hc : Convex ℝ K) (hs : sq ⊆ K)
    (d : Bool) {p : Pt} (hp : p ∈ K) : wingY d p ⊆ K := by
  unfold wingY
  split
  · exact convex_tri_mem hc (hs ⟨by norm_num,edge_Icc d⟩)
      (hs ⟨by norm_num,edge_Icc d⟩) hp true
  · exact empty_subset _
open scoped Function

theorem allocate {ι : Type} [Fintype ι] {B H : Set Pt} {T : ι → Set Pt}
    (hf : volume B ≠ ⊤) (hH : H ⊆ B) (hT : ∀ i, T i ⊆ B)
    (hm : ∀ i, MeasurableSet (T i)) (hp : Pairwise (Disjoint on T))
    (hd : ∀ i, Disjoint H (T i)) :
    volume.real H + ∑ i, volume.real (T i) ≤ volume.real B := by
  have hU : (⋃ i, T i) ⊆ B := iUnion_subset hT
  rw [← measureReal_iUnion_fintype hp hm
    (fun i => ((measure_mono (hT i)).trans_lt (lt_top_iff_ne_top.mpr hf)).ne)]
  rw [← measureReal_union (Set.disjoint_iUnion_right.mpr hd) (MeasurableSet.iUnion hm)
    ((measure_mono hH).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
    ((measure_mono hU).trans_lt (lt_top_iff_ne_top.mpr hf)).ne]
  exact measureReal_mono (union_subset hH hU) hf

/-- The square and the four exterior triangles give the half-sum of the widths. -/
theorem width_bound {K : Set Pt} (hc : Convex ℝ K) (hfin : volume K ≠ ⊤) (hs : sq ⊆ K)
    (x y : Bool → Pt) (hx : ∀ d, x d ∈ K) (hy : ∀ d, y d ∈ K)
    (hX : ∀ d q, q ∈ K → ref d q.1 ≤ ref d (x d).1)
    (hY : ∀ d q, q ∈ K → ref d q.2 ≤ ref d (y d).2) :
    ((x true).1 - (x false).1 + ((y true).2 - (y false).2)) / 2 ≤ volume.real K := by
  have hsX (d : Bool) : 1 ≤ ref d (x d).1 := by
    have h := hX d (edge d,0) (hs ⟨edge_Icc d,by norm_num⟩)
    cases d <;> simpa [edge,ref] using h
  have hsY (d : Bool) : 1 ≤ ref d (y d).2 := by
    have h := hY d (0,edge d) (hs ⟨by norm_num,edge_Icc d⟩)
    cases d <;> simpa [edge,ref] using h
  let T : Bool × Bool → Set Pt := fun (b,d) =>
    if b then wingX d (x d) else wingY d (y d)
  have hT (i : Bool × Bool) : T i ⊆ K := by
    rcases i with ⟨b,d⟩
    cases b
    · exact wingY_sub hc hs d (hy d)
    · exact wingX_sub hc hs d (hx d)
  have hm (i : Bool × Bool) : MeasurableSet (T i) := by
    rcases i with ⟨b,d⟩
    cases b
    · exact (wingY_open d (y d)).measurableSet
    · exact (wingX_open d (x d)).measurableSet
  have hp : Pairwise (Disjoint on T) := by
    rintro ⟨b,d⟩ ⟨c,e⟩ hne
    cases b <;> cases c
    · have hd : d ≠ e := fun h => hne (by rw [h])
      rw [Function.onFun, Set.disjoint_left]
      intro q hq hr
      have hq' := wingY_out hq
      have hr' := wingY_out hr
      cases d <;> cases e <;> simp_all [ref] <;> linarith
    · exact (wing_cross (hX e _ (hy d)) (hY d _ (hx e))).symm
    · exact wing_cross (hX d _ (hy e)) (hY e _ (hx d))
    · have hd : d ≠ e := fun h => hne (by rw [h])
      rw [Function.onFun, Set.disjoint_left]
      intro q hq hr
      have hq' := wingX_out hq
      have hr' := wingX_out hr
      cases d <;> cases e <;> simp_all [ref] <;> linarith
  have hd (i : Bool × Bool) : Disjoint sq (T i) := by
    rw [Set.disjoint_left]
    rintro q ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩ hq
    rcases i with ⟨b,d⟩
    cases b
    · have ho := wingY_out hq
      cases d <;> simp [ref] at ho <;> linarith
    · have ho := wingX_out hq
      cases d <;> simp [ref] at ho <;> linarith
  have ha := allocate hfin hs hT hm hp hd
  have hsq : volume.real sq = 1 := by simp [Measure.real,sq_volume]
  simp only [hsq, Fintype.sum_prod_type, Fintype.sum_bool, T, Bool.false_eq_true, if_false, if_true,
    wingX_vol _ _ (hsX _), wingY_vol _ _ (hsY _), ref] at ha
  linarith

/-- Sort the vertices vertically to bound the determinant using only the two widths. -/
theorem det_bound_sorted {a b c : Pt} {W H : ℝ}
    (hw : ∀ x ∈ ({a,b,c} : Set Pt), ∀ y ∈ ({a,b,c} : Set Pt), |x.1-y.1| ≤ W)
    (hh : ∀ x ∈ ({a,b,c} : Set Pt), ∀ y ∈ ({a,b,c} : Set Pt), y.2-x.2 ≤ H)
    (hW : 0 ≤ W) (hab : a.2 ≤ b.2) (hbc : b.2 ≤ c.2) :
    |jac (b-a) (c-a)| ≤ W*H := by
  have e : jac (b-a) (c-a) = (b.1-a.1)*(c.2-b.2)+(b.1-c.1)*(b.2-a.2) := by
    simp [jac]
    ring
  rw [e]
  have h₁ := hw b (by simp) a (by simp)
  have h₂ := hw b (by simp) c (by simp)
  have h₃ := hh a (by simp) c (by simp)
  calc
    _ ≤ |(b.1-a.1)*(c.2-b.2)| + |(b.1-c.1)*(b.2-a.2)| := abs_add_le _ _
    _ = |b.1-a.1| * (c.2-b.2) + |b.1-c.1| * (b.2-a.2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hbc), abs_of_nonneg (sub_nonneg.mpr hab)]
    _ ≤ W * (c.2-b.2) + W * (b.2-a.2) := add_le_add
      (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hbc))
      (mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hab))
    _ = W * (c.2-a.2) := by ring
    _ ≤ W * H := mul_le_mul_of_nonneg_left h₃ hW

theorem det_cycle (a b c : Pt) : jac (b-a) (c-a) = jac (c-b) (a-b) := by
  simp [jac]
  ring

theorem det_flip (a b c : Pt) : jac (b-a) (c-a) = -jac (c-a) (b-a) := by
  simp [jac]
  ring

theorem det_bound {K : Set Pt} {a b c : Pt} {W H : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hw : ∀ x ∈ K, ∀ y ∈ K, |x.1-y.1| ≤ W)
    (hh : ∀ x ∈ K, ∀ y ∈ K, y.2-x.2 ≤ H) (hW : 0 ≤ W) :
    |jac (b-a) (c-a)| ≤ W*H := by
  have hs (a b c : Pt) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
      (hab : a.2 ≤ b.2) (hbc : b.2 ≤ c.2) :
      |jac (b-a) (c-a)| ≤ W*H := by
    have hsub : ({a,b,c} : Set Pt) ⊆ K := by
      intro q hq
      simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    exact det_bound_sorted (fun x hx y hy => hw x (hsub hx) y (hsub hy))
      (fun x hx y hy => hh x (hsub hx) y (hsub hy)) hW hab hbc
  have cyc (a b c : Pt) : |jac (b-a) (c-a)| = |jac (c-b) (a-b)| :=
    congrArg abs (det_cycle a b c)
  have flip (a b c : Pt) : |jac (b-a) (c-a)| = |jac (c-a) (b-a)| := by
    rw [det_flip a b c,abs_neg]
  rcases le_total a.2 b.2 with hab | hba
  · rcases le_total b.2 c.2 with hbc | hcb
    · exact hs a b c ha hb hc hab hbc
    · rcases le_total a.2 c.2 with hac | hca
      · rw [flip a b c]
        exact hs a c b ha hc hb hac hcb
      · rw [← cyc c a b]
        exact hs c a b hc ha hb hca hab
  · rcases le_total a.2 c.2 with hac | hca
    · rw [cyc a b c, flip b c a]
      exact hs b a c hb ha hc hba hac
    · rcases le_total b.2 c.2 with hbc | hcb
      · rw [cyc a b c]
        exact hs b c a hb hc ha hbc hca
      · rw [← cyc c a b, flip c a b]
        exact hs c b a hc hb ha hcb hba

theorem normalized_bound {K : Set Pt} (hk : IsCompact K) (hc : Convex ℝ K) (hs : sq ⊆ K)
    {a b c : Pt} (ha : a ∈ K) (hb : b ∈ K) (hcc : c ∈ K)
    (hvol : volume (OMA.S_mo_357041.triangle a b c) = 1) :
    Real.sqrt 2 ≤ volume.real K := by
  have hne : K.Nonempty := ⟨(0,0), hs (by norm_num [sq])⟩
  obtain ⟨xl,hxl,hxlmin⟩ := hk.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨xr,hxr,hxrmax⟩ := hk.exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨yb,hyb,hybmin⟩ := hk.exists_isMinOn hne continuous_snd.continuousOn
  obtain ⟨yt,hyt,hytmax⟩ := hk.exists_isMaxOn hne continuous_snd.continuousOn
  let W := xr.1-xl.1
  let H := yt.2-yb.2
  have hW : 0 ≤ W := sub_nonneg.mpr (hxlmin hxr)
  have hH : 0 ≤ H := sub_nonneg.mpr (hybmin hyt)
  have hwidth : (W+H)/2 ≤ volume.real K := by
    apply width_bound hc (hk.measure_ne_top (μ := volume)) hs
      (fun d => if d then xr else xl) (fun d => if d then yt else yb)
    · intro d; cases d <;> assumption
    · intro d; cases d <;> assumption
    · intro d q hq
      have hmin : xl.1 ≤ q.1 := hxlmin hq
      have hmax : q.1 ≤ xr.1 := hxrmax hq
      cases d <;> simp [ref] <;> linarith
    · intro d q hq
      have hmin : yb.2 ≤ q.2 := hybmin hq
      have hmax : q.2 ≤ yt.2 := hytmax hq
      cases d <;> simp [ref] <;> linarith
  have width_x (x y : Pt) (hx : x ∈ K) (hy : y ∈ K) : |x.1-y.1| ≤ W := by
    have hxlx : xl.1 ≤ x.1 := hxlmin hx
    have hxly : xl.1 ≤ y.1 := hxlmin hy
    have hxrx : x.1 ≤ xr.1 := hxrmax hx
    have hxry : y.1 ≤ xr.1 := hxrmax hy
    exact abs_le.mpr ⟨by dsimp [W]; linarith, by dsimp [W]; linarith⟩
  have width_y (x y : Pt) (hx : x ∈ K) (hy : y ∈ K) : y.2-x.2 ≤ H := by
    have hl : yb.2 ≤ x.2 := hybmin hx
    have hr : y.2 ≤ yt.2 := hytmax hy
    dsimp [H]
    linarith
  have hdet := det_bound ha hb hcc (fun x hx y hy => width_x x y hx hy)
    (fun x hx y hy => width_y x y hx hy) hW
  rw [← tri_eq, tri_volume] at hvol
  have he := congrArg ENNReal.toReal hvol
  simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ |jac (b-a) (c-a)| / 2),
    ENNReal.toReal_one] at he
  have hp : 2 ≤ W*H := by linarith
  have hh : 2 ≤ ((W+H)/2)^2 := by nlinarith [sq_nonneg (W-H)]
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,hh⟩).trans hwidth
open OMA.S_mo_357041

theorem sq_mem_convex {K : Set Pt} (hc : Convex ℝ K)
    (h00 : (0,0) ∈ K) (h10 : (1,0) ∈ K) (h01 : (0,1) ∈ K) (h11 : (1,1) ∈ K) :
    sq ⊆ K := by
  rintro ⟨x,y⟩ ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
  have hbot : (x,0) ∈ K := by
    have h := hc h00 h10 (sub_nonneg.mpr hx1) hx0 (show 1-x+x=1 by ring)
    convert h using 1
    ext <;> simp
  have htop : (x,1) ∈ K := by
    have h := hc h01 h11 (sub_nonneg.mpr hx1) hx0 (show 1-x+x=1 by ring)
    convert h using 1
    ext <;> simp
  have h := hc hbot htop (sub_nonneg.mpr hy1) hy0 (show 1-y+y=1 by ring)
  convert h using 1
  ext <;> simp
  ring

theorem sq_hull : sq = convexHull ℝ ({(0,0),(1,0),(0,1),(1,1)} : Set Pt) := by
  apply Subset.antisymm
  · apply sq_mem_convex (convex_convexHull _ _)
    all_goals apply subset_convexHull ℝ; simp
  · refine convexHull_min ?_ ((convex_Icc (𝕜 := ℝ) (0:ℝ) 1).prod (convex_Icc 0 1))
    intro q hq
    simp only [mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num [sq]

theorem normalized_hull_compact (a b c : Pt) :
    IsCompact (convexHull ℝ (sq ∪ triangle a b c)) := by
  rw [sq_hull, triangle, convexHull_convexHull_union_left, convexHull_convexHull_union_right]
  have hsq : ({(0,0),(1,0),(0,1),(1,1)} : Set Pt).Finite := by simp
  have htri : ({a,b,c} : Set Pt).Finite := by simp
  exact (hsq.union htri).isCompact_convexHull ℝ

theorem area_ae (p u v : Pt) (h : jac u v ≠ 0) (hJ : |jac u v| = 1) (s : Set Pt) :
    volume (ae p u v h '' s) = volume s := by
  simp_rw [ae_apply, area_image, hJ, ENNReal.ofReal_one, one_mul]

theorem affine_triangle (e : Pt ≃ᵃ[ℝ] Pt) (a b c : Pt) :
    e '' triangle a b c = triangle (e a) (e b) (e c) := by
  change e.toAffineMap '' convexHull ℝ ({a,b,c} : Set Pt) =
    convexHull ℝ ({e a,e b,e c} : Set Pt)
  rw [AffineMap.image_convexHull]
  simp only [image_insert_eq,image_singleton,AffineEquiv.coe_toAffineMap]

/-- The unit-area parallelogram is the affine image of the square by a
transformation whose absolute determinant is one. -/
theorem lower (p u v a b c : Pt) (hp : volume (parallelogram p u v) = 1)
    (ht : volume (triangle a b c) = 1) :
    Real.sqrt 2 ≤ volume.real (convexHull ℝ (parallelogram p u v ∪ triangle a b c)) := by
  have hJ := unit_parallel_jac hp
  have hn : jac u v ≠ 0 := by
    intro he
    simp [he] at hJ
  let e := ae p u v hn
  let a' := e.symm a
  let b' := e.symm b
  let c' := e.symm c
  have hes : e '' sq = parallelogram p u v := by
    rw [parallel_eq]
    simp_rw [e, ae_apply]
  have het : e '' triangle a' b' c' = triangle a b c := by
    rw [affine_triangle]
    simp [a',b',c']
  have hvol : volume (triangle a' b' c') = 1 := by
    calc
      _ = volume (e '' triangle a' b' c') := (area_ae p u v hn hJ _).symm
      _ = 1 := by rw [het,ht]
  let K := convexHull ℝ (sq ∪ triangle a' b' c')
  have mem (q : Pt) (hq : q ∈ ({a',b',c'} : Set Pt)) : q ∈ K :=
    subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _ hq))
  have hK := normalized_bound (normalized_hull_compact a' b' c') (convex_convexHull ℝ _)
    (show sq ⊆ K from subset_union_left.trans (subset_convexHull ℝ _))
    (mem a' (by simp)) (mem b' (by simp)) (mem c' (by simp)) hvol
  have heK : e '' K = convexHull ℝ (parallelogram p u v ∪ triangle a b c) := by
    change e.toAffineMap '' convexHull ℝ (sq ∪ triangle a' b' c') = _
    rw [AffineMap.image_convexHull, AffineEquiv.coe_toAffineMap, image_union, hes, het]
  rw [← heK,Measure.real,area_ae p u v hn hJ K]
  exact hK

theorem sq_parallelogram : parallelogram (0,0) (1,0) (0,1) = sq := by
  rw [parallel_eq]
  have hf : (fun q : Pt => (0,0) + pairMap (1,0) (0,1) q) = id := by
    funext q
    ext <;> simp [pairMap]
  rw [hf,image_id]

/-- Cut the attaining configuration along the diagonal of the square. -/
theorem witness (r : ℝ) (hr : r = Real.sqrt 2) :
    volume.real (convexHull ℝ (sq ∪ triangle (0,0) (r,0) (0,r))) = r := by
  have hp : 0 < r := by rw [hr]; positivity
  have hs : r^2 = 2 := by rw [hr,Real.sq_sqrt (by norm_num)]
  have h1 : 1 ≤ r := by nlinarith
  have h2 : r ≤ 2 := by nlinarith
  have ht : volume (triangle (0,0) (r,0) (0,r)) = 1 := by
    rw [← tri_eq,tri_volume]
    have hd : jac ((r,0)-(0,0)) ((0,r)-(0,0)) = 2 := by simp [jac]; nlinarith
    rw [hd]
    norm_num
  apply le_antisymm
  · let R : Set Pt := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
      q.1+(r-1)*q.2 ≤ r ∧ q.2+(r-1)*q.1 ≤ r}
    have hc : Convex ℝ R := by
      intro x hx y hy a b ha hb hab
      change _ ∧ _ ∧ _ ∧ _ at hx hy
      change 0 ≤ a*x.1+b*y.1 ∧ 0 ≤ a*x.2+b*y.2 ∧
        a*x.1+b*y.1+(r-1)*(a*x.2+b*y.2) ≤ r ∧
        a*x.2+b*y.2+(r-1)*(a*x.1+b*y.1) ≤ r
      refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
        add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),?_,?_⟩
      · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.2.1),
          mul_nonneg hb (sub_nonneg.mpr hy.2.2.1), congrArg (fun z => z*r) hab]
      · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2.2.2),
          mul_nonneg hb (sub_nonneg.mpr hy.2.2.2), congrArg (fun z => z*r) hab]
    have hsub : convexHull ℝ (sq ∪ triangle (0,0) (r,0) (0,r)) ⊆ R := by
      apply convexHull_min _ hc
      apply union_subset
      · rintro ⟨x,y⟩ ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
        exact ⟨hx0,hy0,
          by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hy1)],
          by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx1)]⟩
      · apply convexHull_min _ hc
        intro q hq
        simp only [mem_insert_iff, mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;> simp [R,hp.le] <;>
          nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h2)]
    let T := tri false (0,0) (r,0) (1,1)
    let U := tri false (0,0) (0,r) (1,1)
    have hR : R ⊆ T ∪ U := by
      rintro ⟨x,y⟩ ⟨hx,hy,hxy,hyx⟩
      rcases le_total y x with h | h
      · left
        refine ⟨((x-y)/r,y),⟨div_nonneg (sub_nonneg.mpr h) hp.le,hy,?_⟩,?_⟩
        · change (x-y)/r+y ≤ 1
          have hineq : (((x-y)/r+y) * r) ≤ 1*r := by
            rw [add_mul,div_mul_cancel₀ _ hp.ne']
            nlinarith
          exact (mul_le_mul_iff_of_pos_right hp).mp hineq
        · dsimp only
          rw [tri_coords]
          ext <;> simp [hp.ne']
      · right
        refine ⟨((y-x)/r,x),⟨div_nonneg (sub_nonneg.mpr h) hp.le,hx,?_⟩,?_⟩
        · change (y-x)/r+x ≤ 1
          have hineq : (((y-x)/r+x) * r) ≤ 1*r := by
            rw [add_mul,div_mul_cancel₀ _ hp.ne']
            nlinarith
          exact (mul_le_mul_iff_of_pos_right hp).mp hineq
        · dsimp only
          rw [tri_coords]
          ext <;> simp [hp.ne']
    have hT : volume T = ENNReal.ofReal (r/2) := by
      rw [tri_volume]
      simp [jac,abs_of_nonneg hp.le]
    have hU : volume U = ENNReal.ofReal (r/2) := by
      rw [tri_volume]
      simp [jac,abs_of_nonneg hp.le]
    have harea := (measure_mono (hsub.trans hR) (μ := volume)).trans (measure_union_le T U)
    rw [hT,hU,← ENNReal.ofReal_add (by positivity) (by positivity)] at harea
    have harea' := ENNReal.toReal_mono ENNReal.ofReal_ne_top harea
    simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ r/2+r/2),
      show r/2+r/2 = r by ring, ENNReal.toReal_ofReal hp.le] using harea'
  · have h := lower (0,0) (1,0) (0,1) (0,0) (r,0) (0,r) (by rw [sq_parallelogram,sq_volume]) ht
    rw [sq_parallelogram] at h
    exact hr.le.trans h

end OMA357041

open OMA.S_mo_357041 OMA357041

theorem OMA.solution : type_of% @OMA.S_mo_357041.main := by
  refine ⟨?_,?_⟩
  · refine ⟨(0,0),(1,0),(0,1),(0,0),(Real.sqrt 2,0),(0,Real.sqrt 2),?_,?_,?_⟩
    · rw [sq_parallelogram,sq_volume]
    · rw [← tri_eq,tri_volume]
      have hd : jac ((Real.sqrt 2,0)-(0,0)) ((0,Real.sqrt 2)-(0,0)) = 2 := by
        simp [jac]
      rw [hd]
      norm_num
    · rw [sq_parallelogram]
      exact (witness _ rfl).symm
  · rintro _ ⟨p,u,v,a,b,c,hp,ht,rfl⟩
    exact lower p u v a b c hp ht
