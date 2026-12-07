import OMAReductions.R_mo_327324_R1
import Mathlib

/-!
For the open octahedron, use its concentric closed octahedron of radius 7/8 as the
protected set. Every cup contains a vertex. There are eight central face patches
of uniformly positive surface measure. A cup cannot intersect two of them,
since the midpoint of two such points belongs to the protected set.
-/

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace OMA.Octahedron

abbrev Pt := EuclideanSpace ℝ (Fin 3)

def gauge (x : Pt) : ℝ := ∑ i, |x i|
def domain : Set Pt := {x | gauge x < 1}
def polytope : Set Pt := {x | gauge x ≤ 1}
def protectedSet : Set Pt := {x | gauge x ≤ 7/8}

theorem continuous_gauge : Continuous gauge := by
  unfold gauge
  exact continuous_finsetSum _ (fun i _ => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).abs)

theorem gauge_nonneg (x : Pt) : 0 ≤ gauge x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gauge_smul (t : ℝ) (x : Pt) : gauge (t • x) = |t| * gauge x := by
  simp [gauge, Finset.mul_sum, abs_mul]

theorem gauge_add_le (x y : Pt) : gauge (x + y) ≤ gauge x + gauge y := by
  simp only [gauge, ← Finset.sum_add_distrib, PiLp.add_apply]
  exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (y i)

theorem domain_nonempty : domain.Nonempty := ⟨0, by simp [domain, gauge]⟩

theorem domain_open : IsOpen domain := isOpen_lt continuous_gauge continuous_const

theorem polytope_closed : IsClosed polytope := isClosed_le continuous_gauge continuous_const

theorem protected_closed : IsClosed protectedSet := isClosed_le continuous_gauge continuous_const

theorem gauge_combo_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : Pt) :
    gauge (a • x + b • y) ≤ a * gauge x + b * gauge y := by
  simpa only [gauge_smul, abs_of_nonneg ha, abs_of_nonneg hb] using
    gauge_add_le (a • x) (b • y)

theorem domain_convex : Convex ℝ domain := by
  intro x hx y hy a b ha hb hab
  change gauge x < 1 at hx
  change gauge y < 1 at hy
  change gauge (a • x + b • y) < 1
  calc
    _ ≤ a * gauge x + b * gauge y := gauge_combo_le ha hb x y
    _ < 1 := by
      have ha' := mul_le_mul_of_nonneg_left hx.le ha
      have hb' := mul_le_mul_of_nonneg_left hy.le hb
      rcases ha.eq_or_lt with h | h
      · have hb0 : 0 < b := by linarith
        have := mul_lt_mul_of_pos_left hy hb0
        linarith
      · have := mul_lt_mul_of_pos_left hx h
        linarith

theorem polytope_convex : Convex ℝ polytope := by
  intro x hx y hy a b ha hb hab
  change gauge x ≤ 1 at hx
  change gauge y ≤ 1 at hy
  change gauge (a • x + b • y) ≤ 1
  calc
    _ ≤ a * gauge x + b * gauge y := gauge_combo_le ha hb x y
    _ ≤ 1 := by
      have ha' := mul_le_mul_of_nonneg_left hx ha
      have hb' := mul_le_mul_of_nonneg_left hy hb
      linarith

def basisVec (i : Fin 3) : Pt := PiLp.single 2 i 1

@[simp] theorem basisVec_apply (i j : Fin 3) : basisVec i j = if j = i then 1 else 0 := by
  simp [basisVec, PiLp.single_apply]

theorem basis_expansion (x : Pt) : ∑ i, x i • basisVec i = x := by
  ext i
  change (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) i : Pt →ₗ[ℝ] ℝ) (∑ j, x j • basisVec j) = x i
  rw [map_sum]
  simp [basisVec_apply, mul_ite]

@[simp] theorem gauge_basisVec (i : Fin 3) : gauge (basisVec i) = 1 := by
  unfold gauge
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem norm_le_gauge (x : Pt) : ‖x‖ ≤ gauge x := by
  calc
    ‖x‖ = ‖∑ i, x i • basisVec i‖ := by rw [basis_expansion]
    _ ≤ ∑ i, ‖x i • basisVec i‖ := norm_sum_le _ _
    _ = gauge x := by simp [norm_smul, basisVec, gauge, Real.norm_eq_abs]

theorem polytope_bounded : Bornology.IsBounded polytope := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt)) (r := 1)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_gauge x).trans hx

theorem domain_bounded : Bornology.IsBounded domain :=
  polytope_bounded.subset fun _ hx => (show gauge _ < 1 from hx).le

theorem protected_compact : IsCompact protectedSet := by
  refine Metric.isCompact_of_isClosed_isBounded protected_closed (polytope_bounded.subset ?_)
  intro x hx
  change gauge x ≤ 7/8 at hx
  change gauge x ≤ 1
  linarith

theorem protected_subset : protectedSet ⊆ domain := by
  intro x hx
  change gauge x ≤ 7/8 at hx
  change gauge x < 1
  linarith

theorem closure_domain : closure domain = polytope := by
  apply Subset.antisymm (closure_minimal (fun _ hx => (show gauge _ < 1 from hx).le) polytope_closed)
  intro x hx
  let c : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa [c] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcx : Tendsto (fun n => c n • x) atTop (𝓝 x) := by
    simpa using hc.smul (tendsto_const_nhds (x := x))
  apply mem_closure_of_tendsto hcx
  filter_upwards with n
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_iff₀ hp]; norm_num
  have hc0 : 0 ≤ c n := by dsimp [c]; linarith
  have hc1 : c n < 1 := by
    dsimp [c]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  change gauge (c n • x) < 1
  rw [gauge_smul, abs_of_nonneg hc0]
  exact (mul_le_of_le_one_right hc0 hx).trans_lt hc1
end OMA.Octahedron

namespace OMA.Octahedron

def sign (b : Bool) : ℝ := if b then 1 else -1
def patch (s : Fin 3 → Bool) : Set Pt :=
  {x | gauge x = 1 ∧ ∀ i, 1/4 ≤ sign (s i) * x i}

theorem patch_frontier (s : Fin 3 → Bool) : patch s ⊆ frontier domain := by
  intro x hx
  rw [frontier, closure_domain, domain_open.interior_eq]
  exact ⟨hx.1.le, by change ¬ gauge x < 1; rw [hx.1]; norm_num⟩

theorem midpoint_protected {s t : Fin 3 → Bool} (hst : s ≠ t)
    {x y : Pt} (hx : x ∈ patch s) (hy : y ∈ patch t) :
    (1/2 : ℝ) • (x + y) ∈ protectedSet := by
  classical
  have hf : ¬ ∀ i, s i = t i := fun h => hst (funext h)
  obtain ⟨i, hi⟩ := not_forall.mp hf
  have hit := hx.2 i
  have hiy := hy.2 i
  have hcoord : |x i + y i| + 1/2 ≤ |x i| + |y i| := by
    have opposite : (1/4 ≤ x i ∧ y i ≤ -1/4) ∨ (x i ≤ -1/4 ∧ 1/4 ≤ y i) := by
      cases hsi : s i <;> cases hti : t i
      · exact (hi (hsi.trans hti.symm)).elim
      · right
        simp [hsi, hti, sign] at hit hiy
        constructor <;> linarith
      · left
        simp [hsi, hti, sign] at hit hiy
        constructor <;> linarith
      · exact (hi (hsi.trans hti.symm)).elim
    rcases opposite with h | h
    all_goals
      have hh : |x i + y i| ≤ |x i| + |y i| - 1/2 := by
        apply abs_le.mpr
        constructor <;> linarith [le_abs_self (x i), neg_le_abs (x i),
          le_abs_self (y i), neg_le_abs (y i), h.1, h.2]
      linarith
  have hs : ∑ j : Fin 3, (|x j + y j| + if j = i then 1/2 else 0) ≤
      ∑ j : Fin 3, (|x j| + |y j|) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i
    · simpa [hj] using hcoord
    · simpa [hj] using abs_add_le (x j) (y j)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  change gauge ((1/2 : ℝ) • (x + y)) ≤ 7/8
  rw [gauge_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hxs : (∑ j, |x j|) = 1 := hx.1
  have hys : (∑ j, |y j|) = 1 := hy.1
  rw [hxs, hys] at hs
  unfold gauge
  simp only [PiLp.add_apply]
  linarith

end OMA.Octahedron


open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace OMA.Octahedron

theorem upper_component (l : Pt →L[ℝ] ℝ) (t : ℝ) (x : Pt)
    (hx : x ∈ polytope) (ht : t < l x) :
    connectedComponentIn (polytope ∩ {y | l y ≠ t}) x = polytope ∩ {y | t < l y} := by
  let S := polytope ∩ {y | l y ≠ t}
  let U := polytope ∩ {y | t < l y}
  have hU : Convex ℝ U := polytope_convex.inter (convex_halfSpace_gt l.toLinearMap.isLinear t)
  have hxU : x ∈ U := ⟨hx, ht⟩
  have hUS : U ⊆ S := fun y hy => ⟨hy.1, ne_of_gt hy.2⟩
  apply Subset.antisymm ?_ (hU.isPreconnected.subset_connectedComponentIn hxU hUS)
  intro y hy
  have hsub := connectedComponentIn_subset S x hy
  refine ⟨hsub.1, ?_⟩
  change t < l y
  by_contra! hle
  have hconn := isPreconnected_connectedComponentIn (F := S) (x := x)
  have himg := hconn.image l l.continuous.continuousOn
  have hxC := mem_connectedComponentIn (hUS hxU)
  have hmem : t ∈ l '' connectedComponentIn S x :=
    himg.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hxC, rfl⟩ ⟨hle, ht.le⟩
  rcases hmem with ⟨z, hz, hz_eq⟩
  exact (connectedComponentIn_subset S x hz).2 hz_eq

open OMA.S_mo_327324

theorem cup_upper {C : Set Pt} (h : IsCup domain C) :
    ∃ (l : Pt →L[ℝ] ℝ) (t : ℝ), C = polytope ∩ {y | t < l y} := by
  rcases h with ⟨l, t, x, _, hx, hxt, rfl⟩
  rw [closure_domain] at hx ⊢
  rcases hxt.lt_or_gt with h | h
  · have hs : {y : Pt | l y ≠ t} = {y | (-l) y ≠ -t} := by ext y; simp
    rw [hs]
    exact ⟨-l, -t, upper_component (-l) (-t) x hx (by simpa using h)⟩
  · exact ⟨l, t, upper_component l t x hx h⟩

theorem cup_convex {C : Set Pt} (hc : IsCup domain C) : Convex ℝ C := by
  rcases cup_upper hc with ⟨l, t, rfl⟩
  exact polytope_convex.inter (convex_halfSpace_gt l.toLinearMap.isLinear t)

def vertex (v : Fin 3 × Bool) : Pt := sign v.2 • basisVec v.1

theorem vertex_polytope (v : Fin 3 × Bool) : vertex v ∈ polytope := by
  change gauge (vertex v) ≤ 1
  have hv : |sign v.2| = 1 := by cases h : v.2 <;> norm_num [h, sign]
  simp [vertex, gauge_smul, hv]

theorem cup_has_vertex {C : Set Pt} (hc : IsCup domain C) (hK : Disjoint C protectedSet) :
    ∃ v, vertex v ∈ C := by
  obtain ⟨y, hy⟩ : C.Nonempty := by
    rcases hc with ⟨l, t, x, _, hx, hxt, rfl⟩
    exact ⟨x, mem_connectedComponentIn ⟨hx, hxt⟩⟩
  rcases cup_upper hc with ⟨l, t, rfl⟩
  have ht : 0 ≤ t := by
    by_contra! ht
    have hc0 : (0 : Pt) ∈ polytope ∩ {y | t < l y} :=
      ⟨by simp [polytope, gauge], by simpa using ht⟩
    exact Set.disjoint_left.mp hK hc0 (by norm_num [protectedSet, gauge])
  by_contra! hNo
  have hv : ∀ i : Fin 3, l (basisVec i) ≤ t ∧ -l (basisVec i) ≤ t := by
    intro i
    have hv (b : Bool) : l (vertex (i, b)) ≤ t :=
      le_of_not_gt fun h => hNo (i, b) ⟨vertex_polytope _, h⟩
    exact ⟨by simpa [vertex, sign] using hv true, by simpa [vertex, sign] using hv false⟩
  have hl : l y = ∑ i, y i * l (basisVec i) := by
    conv_lhs => rw [← basis_expansion y]
    simp
  have hs : (∑ i, y i * l (basisVec i)) ≤ ∑ i, |y i| * t := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_or_gt 0 (y i) with h | h
    · rw [abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (hv i).1 h
    · rw [abs_of_neg h, ← neg_mul_neg (y i) (l (basisVec i))]
      exact mul_le_mul_of_nonneg_left (hv i).2 (by linarith)
  rw [← Finset.sum_mul] at hs
  have ht' : l y ≤ t := by
    rw [hl]
    exact hs.trans (mul_le_of_le_one_left ht hy.1)
  exact (not_lt_of_ge ht') hy.2

end OMA.Octahedron


namespace OctahedronPatchMeasure

open Set MeasureTheory
open scoped BigOperators

private abbrev Pt := EuclideanSpace ℝ (Fin 3)

theorem patch_lower (s : Fin 3 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ENNReal.ofReal (1/900) ≤ Measure.hausdorffMeasure 2
      {x : Pt | (∑ i, |x i|) = 1 ∧ ∀ i, (1/4 : ℝ) ≤ s i * x i} := by
  let U : Set Pt := {x : Pt | (∑ i, |x i|) = 1 ∧ ∀ i, (1/4 : ℝ) ≤ s i * x i}
  let π : Pt →L[ℝ] (ℝ × ℝ) :=
    (s 0 • PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).prod
      (s 1 • PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1)
  let I : Set ℝ := Icc (3/10) (1/3)
  have square (i : Fin 3) : s i * s i = 1 := by
    rcases hs i with h | h <;> norm_num [h]
  have abs_sign (i : Fin 3) : |s i| = 1 := by
    rcases hs i with h | h <;> norm_num [h]
  have image : I ×ˢ I ⊆ π '' U := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change (3/10 : ℝ) ≤ a ∧ a ≤ (1/3 : ℝ) at ha
    change (3/10 : ℝ) ≤ b ∧ b ≤ (1/3 : ℝ) at hb
    let c : ℝ := 1-a-b
    have hc : (1/4 : ℝ) ≤ c := by dsimp [c]; linarith [ha.2, hb.2]
    let y : Fin 3 → ℝ := ![a,b,c]
    let x : Pt := WithLp.toLp 2 (fun i : Fin 3 => s i * y i)
    have hx (i : Fin 3) : x i = s i * y i := rfl
    have hpos (i : Fin 3) : (1/4 : ℝ) ≤ y i := by
      fin_cases i
      · exact le_trans (by norm_num) ha.1
      · exact le_trans (by norm_num) hb.1
      · exact hc
    have scaled (i : Fin 3) : s i * x i = y i := by
      rw [hx, ← mul_assoc, square, one_mul]
    refine ⟨x, ⟨?_, fun i => (scaled i).symm ▸ hpos i⟩, ?_⟩
    · calc
        ∑ i, |x i| = ∑ i, y i := Finset.sum_congr rfl fun i _ => by
          rw [hx, abs_mul, abs_sign, one_mul, abs_of_nonneg (by linarith [hpos i])]
        _ = 1 := by simp only [Fin.sum_univ_three]; change a+b+c = 1; dsimp [c]; ring
    · change (s 0 * x 0, s 1 * x 1) = (a,b)
      rw [scaled 0, scaled 1]
      rfl
  have volumeBox : (volume : Measure (ℝ × ℝ)) (I ×ˢ I) = ENNReal.ofReal (1/900) := by
    rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod, show volume I =
      ENNReal.ofReal ((1/3 : ℝ) - 3/10) by exact Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/3 : ℝ) - 3/10)]
    norm_num
  have hL : LipschitzWith 1 π := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, Prod.norm_def, NNReal.coe_one, one_mul]
    change max |s 0 * (x-y) 0| |s 1 * (x-y) 1| ≤ ‖x-y‖
    rw [abs_mul, abs_mul, abs_sign, abs_sign, one_mul, one_mul]
    exact max_le (PiLp.norm_apply_le (x-y) 0) (PiLp.norm_apply_le (x-y) 1)
  have upper := hL.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) U
  calc
    ENNReal.ofReal (1/900) = (volume : Measure (ℝ × ℝ)) (I ×ˢ I) := volumeBox.symm
    _ ≤ (volume : Measure (ℝ × ℝ)) (π '' U) := measure_mono image
    _ ≤ Measure.hausdorffMeasure 2 U := by simpa [hausdorffMeasure_prod_real] using upper

theorem patch_pos (s : Fin 3 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    0 < Measure.hausdorffMeasure 2
      {x : Pt | (∑ i, |x i|) = 1 ∧ ∀ i, (1/4 : ℝ) ≤ s i * x i} :=
  (by positivity : 0 < ENNReal.ofReal (1/900)).trans_le (patch_lower s hs)

end OctahedronPatchMeasure

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace OMA.Octahedron

open OMA.S_mo_327324

theorem not_canPeel : ¬ CanPeel domain := by
  classical
  intro peel
  obtain ⟨m, C, hC, hdis, hsmall⟩ :=
    peel protectedSet protected_compact protected_subset (1/900) (by norm_num)
  have covers (s : Fin 3 → Bool) : ∃ i, ∃ x ∈ patch s, x ∈ C i := by
    by_contra! hno
    have hsub : patch s ⊆ frontier domain \ ⋃ i, C i := by
      intro x hx
      refine ⟨patch_frontier s hx, ?_⟩
      intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
      exact hno j x hx hj
    have hlower : ENNReal.ofReal (1/900) ≤ Measure.hausdorffMeasure 2 (patch s) := by
      simpa only [patch, gauge, Function.comp_apply] using
        OctahedronPatchMeasure.patch_lower (sign ∘ s) (fun i => by cases h : s i <;> simp [Function.comp_apply, sign, h])
    have hlarge := hlower.trans (measure_mono hsub)
    norm_num at hsmall
    exact (not_lt_of_ge hlarge) hsmall
  choose i x hx hxC using covers
  have hi : Function.Injective i := by
    intro s t he
    by_contra! hn
    have hmem : (1/2 : ℝ) • (x s + x t) ∈ C (i s) := by
      have hy : x t ∈ C (i s) := he ▸ hxC t
      have hm := cup_convex (hC (i s)).1 (hxC s) hy (a := 1/2) (b := 1/2)
        (by norm_num) (by norm_num) (by norm_num)
      rw [smul_add]
      exact hm
    exact Set.disjoint_left.mp (hC (i s)).2 hmem (midpoint_protected hn (hx s) (hx t))
  have hv := fun j : Fin m => cup_has_vertex (hC j).1 (hC j).2
  choose v hvC using hv
  have hvInj : Function.Injective v := by
    intro j k hvEq
    by_contra! hn
    exact Set.disjoint_left.mp (hdis hn) (hvC j) (hvEq ▸ hvC k)
  have hcard := Fintype.card_le_of_injective (v ∘ i) (hvInj.comp hi)
  norm_num [Fintype.card_pi] at hcard

end OMA.Octahedron

theorem OMA.solution : OMA.R_mo_327324_R1.H2 :=
  ⟨3, OMA.Octahedron.domain, by norm_num, OMA.Octahedron.domain_nonempty,
    OMA.Octahedron.domain_open, OMA.Octahedron.domain_bounded, OMA.Octahedron.domain_convex,
    OMA.Octahedron.not_canPeel⟩
