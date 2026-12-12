import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Circle
open Set Topology
open scoped Manifold

namespace SurfaceDiskChart


theorem boundary_transport
    (preserve : ∀ (e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)) (p : (EuclideanHalfSpace 2)), p ∈ e.source →
      (p.val 0 = 0 ↔ (e p).val 0 = 0))
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] {x y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    y ∈ (modelWithCornersEuclideanHalfSpace 2).boundary M ↔ ((chartAt (EuclideanHalfSpace 2) x) y).val 0 = 0 := by
  change (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint y ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = ((chartAt (EuclideanHalfSpace 2) y) y).val 0 ↔ _
  let a := chartAt (EuclideanHalfSpace 2) y
  let b := chartAt (EuclideanHalfSpace 2) x
  have ha : y ∈ a.source := mem_chart_source (EuclideanHalfSpace 2) y
  have hta : a y ∈ (a.symm.trans b).source := by
    refine ⟨a.mapsTo ha, ?_⟩
    change a.symm (a y) ∈ b.source
    rw [a.left_inv ha]
    exact hy
  have hi := preserve (a.symm.trans b) (a y) hta
  change (a y).val 0 = 0 ↔ (b (a.symm (a y))).val 0 = 0 at hi
  rw [a.left_inv ha] at hi
  exact eq_comm.trans hi

theorem restrict_to_ball {M : Type} [TopologicalSpace M] (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (x : M) (hx : x ∈ e.source) (r : ℝ) (hr : 0 < r)
    (hsub : ∀ z : (EuclideanHalfSpace 2), z.val ∈ Metric.ball (e x).val r → z ∈ e.target) :
    ∃ (U : Set M), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
      ∃ h : U ≃ₜ ({p ∈ Metric.ball (e x).val r | 0 ≤ p 0} : Set (EuclideanSpace ℝ (Fin 2))),
        ∀ y, (h y).val = (e y.val).val := by
  let W : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' Metric.ball (e x).val r
  let U := e.source ∩ e ⁻¹' W
  have hw : IsOpen W := Metric.isOpen_ball.preimage continuous_subtype_val
  refine ⟨U, e.isOpen_inter_preimage hw, ⟨hx, Metric.mem_ball_self hr⟩, inter_subset_left, ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {p ∈ Metric.ball (e x).val r | 0 ≤ p 0}
  let toB (y : U) : B := ⟨(e y.val).val, y.property.2, (e y.val).property⟩
  let half (p : B) : (EuclideanHalfSpace 2) := ⟨p.val, p.property.2⟩
  have hhalf (p : B) : half p ∈ e.target := hsub _ p.property.1
  let fromB (p : B) : U :=
    ⟨e.symm (half p), e.mapsTo_symm (hhalf p), by
      change (e (e.symm (half p))).val ∈ Metric.ball (e x).val r
      rw [e.right_inv (hhalf p)]
      exact p.property.1⟩
  have c1 : Continuous (fun y : U => e y.val) := e.continuousOn.comp_continuous
    continuous_subtype_val (fun y => y.property.1)
  have c2 : Continuous (fun p : B => e.symm (half p)) := e.continuousOn_symm.comp_continuous
    (continuous_subtype_val.subtype_mk _) hhalf
  let h : U ≃ₜ B :=
    { toFun := toB, invFun := fromB
      left_inv := fun y => Subtype.ext (e.left_inv y.property.1)
      right_inv := fun p => by
        apply Subtype.ext
        change (e (e.symm (half p))).val = p.val
        rw [e.right_inv (hhalf p)]
      continuous_toFun := (continuous_subtype_val.comp c1).subtype_mk _
      continuous_invFun := c2.subtype_mk _ }
  exact ⟨h,fun y => rfl⟩

end SurfaceDiskChart

open Set Topology

namespace SurfaceDiskChart


theorem choose_radius {M : Type} [TopologicalSpace M] (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (x : M) (hx : x ∈ e.source) :
    ∃ (r : ℝ) (b : Bool), 0 < r ∧ (if b then (e x).val 0 = 0 else r ≤ (e x).val 0) ∧
      ∀ z : (EuclideanHalfSpace 2), z.val ∈ Metric.ball (e x).val r → z ∈ e.target := by
  obtain ⟨O, hO, heq⟩ := isOpen_induced_iff.mp e.open_target
  have hxo : (e x).val ∈ O := by
    change e x ∈ Subtype.val ⁻¹' O
    rw [heq]
    exact e.mapsTo hx
  obtain ⟨R, hr, hball⟩ := Metric.isOpen_iff.mp hO _ hxo
  by_cases h : (e x).val 0 = 0
  · refine ⟨R, true, hr, h, fun z hz => ?_⟩
    rw [← heq]
    exact hball hz
  · have hc : 0 < (e x).val 0 := lt_of_le_of_ne (e x).property (Ne.symm h)
    refine ⟨min R ((e x).val 0), false, lt_min hr hc, min_le_right _ _, fun z hz => ?_⟩
    rw [← heq]
    exact hball (Metric.ball_subset_ball (min_le_left _ _) hz)

theorem finish_from_chart_cores {M : Type} [TopologicalSpace M] [CompactSpace M] 
    (boundary : Set M)
    (D : Bool → Set (EuclideanSpace ℝ (Fin 2)))
    (localCores : ∀ x : M, ∃ (b : Bool) (U : Set M) (_ho : IsOpen U) (hx : x ∈ U) (h : U ≃ₜ D b),
      (∀ y : U, y.val ∈ boundary ↔ b = true ∧ (h y).val 0 = 0) ∧ (h ⟨x,hx⟩).val = 0) :
    ∃ I : Finset (Set M),
      (∀ K ∈ I, ∃ (b : Bool) (U : Set M) (_ho : IsOpen U) (h : U ≃ₜ D b),
        (∀ y : U, y.val ∈ boundary ↔ b = true ∧ (h y).val 0 = 0) ∧
        K = Subtype.val '' {y : U | (h y).val ∈ Metric.closedBall 0 (1 / 2)}) ∧
      (⋃ K ∈ I, K) = univ := by
  classical
  choose b U ho hx h hbd hzero using localCores
  let K (x : M) := Subtype.val '' {y : U x | (h x y).val ∈ Metric.closedBall 0 (1 / 2)}
  let O (x : M) := Subtype.val '' {y : U x | (h x y).val ∈ Metric.ball 0 (1 / 2)}
  have hO (x : M) : IsOpen (O x) := (ho x).isOpenMap_subtype_val _
    (Metric.isOpen_ball.preimage (continuous_subtype_val.comp (h x).continuous))
  have hxo (x : M) : x ∈ O x :=
    ⟨⟨x,hx x⟩, by change (h x ⟨x, hx x⟩).val ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) (1 / 2); rw [hzero x]; exact Metric.mem_ball_self (by norm_num), rfl⟩
  obtain ⟨L, hL⟩ := isCompact_univ.elim_finite_subcover O hO
    (fun x _ => mem_iUnion.mpr ⟨x, hxo x⟩)
  refine ⟨L.image K, ?_, eq_univ_of_forall ?_⟩
  · intro k hk
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨b x,U x,ho x,h x,hbd x,rfl⟩
  · intro x
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hL (mem_univ x))
    apply mem_iUnion₂.mpr
    refine ⟨K j, Finset.mem_image_of_mem _ hj, ?_⟩
    obtain ⟨y,hy,rfl⟩ := hxj
    exact ⟨y,Metric.ball_subset_closedBall hy,rfl⟩

end SurfaceDiskChart

open Set Metric

namespace SurfaceDiskChart

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def unitDisk (b : Bool) : Set Plane :=
  if b then {p ∈ ball (0 : Plane) 1 | 0 ≤ p 0} else ball (0 : Plane) 1

noncomputable def normalize (c : Plane) (r : ℝ) (hr : 0 < r) : Plane ≃ₜ Plane :=
  ((Homeomorph.smulOfNeZero r hr.ne').trans
    (IsometryEquiv.vaddConst c).toHomeomorph).symm

theorem normalize_apply (c p : Plane) (r : ℝ) (hr : 0 < r) :
    normalize c r hr p = r⁻¹ • (p - c) := rfl

@[simp] theorem normalize_center (c : Plane) (r : ℝ) (hr : 0 < r) :
    normalize c r hr c = 0 := by simp [normalize_apply]

theorem normalize_coord (c p : Plane) (r : ℝ) (hr : 0 < r) :
    normalize c r hr p 0 = r⁻¹ * (p 0 - c 0) := rfl

theorem normalize_ball (c p : Plane) (r : ℝ) (hr : 0 < r) :
    normalize c r hr p ∈ ball (0 : Plane) 1 ↔ p ∈ ball c r := by
  rw [mem_ball_zero_iff, normalize_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul, div_lt_iff₀ hr, one_mul,
    mem_ball, dist_eq_norm]

theorem pos_coord_of_mem (c p : Plane) (r : ℝ) (h : r ≤ c 0) (hp : p ∈ ball c r) :
    0 < p 0 := by
  have hd := (PiLp.dist_apply_le p c (0 : Fin 2)).trans_lt (mem_ball.mp hp)
  rw [Real.dist_eq] at hd
  linarith [(abs_lt.mp hd).1]

theorem normalize_mem (c p : Plane) (r : ℝ) (hr : 0 < r) (b : Bool)
    (hkind : if b then c 0 = 0 else r ≤ c 0) :
    normalize c r hr p ∈ unitDisk b ↔ p ∈ {p ∈ ball c r | 0 ≤ p 0} := by
  cases b with
  | false =>
    change normalize c r hr p ∈ ball 0 1 ↔ p ∈ ball c r ∧ 0 ≤ p 0
    rw [normalize_ball]
    exact ⟨fun hp ↦ ⟨hp, (pos_coord_of_mem c p r hkind hp).le⟩, And.left⟩
  | true =>
    change c 0 = 0 at hkind
    change (_ ∈ ball 0 1 ∧ 0 ≤ normalize c r hr p 0) ↔ p ∈ ball c r ∧ 0 ≤ p 0
    rw [normalize_ball, normalize_coord, hkind, sub_zero, mul_nonneg_iff_of_pos_left (inv_pos.mpr hr)]

theorem normalize_image (c : Plane) (r : ℝ) (hr : 0 < r) (b : Bool)
    (hkind : if b then c 0 = 0 else r ≤ c 0) :
    normalize c r hr '' {p ∈ ball c r | 0 ≤ p 0} = unitDisk b := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (normalize_mem c p r hr b hkind).2 hp
  · intro hq
    let e := normalize c r hr
    refine ⟨e.symm q, (normalize_mem c _ r hr b hkind).1 ?_, e.apply_symm_apply q⟩
    simpa only [← show e = normalize c r hr from rfl, e.apply_symm_apply] using hq

theorem normalize_boundary (c p : Plane) (r : ℝ) (hr : 0 < r) (b : Bool)
    (hkind : if b then c 0 = 0 else r ≤ c 0) (hp : p ∈ ball c r) :
    p 0 = 0 ↔ b = true ∧ normalize c r hr p 0 = 0 := by
  cases b with
  | false => simp [(pos_coord_of_mem c p r hkind hp).ne']
  | true =>
    change c 0 = 0 at hkind
    simp [normalize_coord, hkind, hr.ne']

noncomputable def normalizeDisk (c : Plane) (r : ℝ) (hr : 0 < r) (b : Bool)
    (hkind : if b then c 0 = 0 else r ≤ c 0) :
    {p ∈ ball c r | 0 ≤ p 0} ≃ₜ unitDisk b :=
  ((normalize c r hr).image _).trans (.setCongr (normalize_image c r hr b hkind))

@[simp] theorem normalizeDisk_apply (c : Plane) (r : ℝ) (hr : 0 < r) (b : Bool)
    (hkind : if b then c 0 = 0 else r ≤ c 0) (p : {p ∈ ball c r | 0 ≤ p 0}) :
    (normalizeDisk c r hr b hkind p).1 = normalize c r hr p.1 := rfl

end SurfaceDiskChart

/-- Round charts in the closed half-plane preserve the boundary coordinate under normalization. -/
theorem SurfaceDiskChart.normalization_exists (c : SurfaceDiskChart.Plane) (r : ℝ) (b : Bool)
    (hr : 0 < r) (hc : 0 ≤ c 0) (hkind : if b then c 0 = 0 else r ≤ c 0) :
    ∃ h : {p ∈ Metric.ball c r | 0 ≤ p 0} ≃ₜ SurfaceDiskChart.unitDisk b,
      (h ⟨c, Metric.mem_ball_self hr, hc⟩).val = 0 ∧
      ∀ p, p.val 0 = 0 ↔ b = true ∧ (h p).val 0 = 0 := by
  refine ⟨SurfaceDiskChart.normalizeDisk c r hr b hkind, ?_, ?_⟩
  · exact SurfaceDiskChart.normalize_center c r hr
  · exact fun p => SurfaceDiskChart.normalize_boundary c p.val r hr b hkind p.property.1

open Set Topology

namespace SurfaceDiskChart

theorem circle_exp_no_section (s : Circle → ℝ) (hs : Continuous s)
    (h : ∀ z, Circle.exp (s z) = z) : False := by
  let a := s 1
  let f : ℝ → ℝ := fun t => s (Circle.exp t)
  let g : ℝ → ℝ := fun t => t + a
  have hf : Continuous f := hs.comp Circle.exp.continuous
  have hg : Continuous g := continuous_id.add continuous_const
  have he : Circle.exp ∘ f = Circle.exp ∘ g := by
    funext t
    change Circle.exp (s (Circle.exp t)) = Circle.exp (t + s 1)
    rw [h, Circle.exp_add, h, mul_one]
  have eq := Circle.isCoveringMap_exp.eq_of_comp_eq hf hg he 0 (by simp [f, g, a])
  have h0 := congrFun eq (2 * Real.pi)
  simp only [f, g, a, Circle.exp_two_pi] at h0
  linarith [Real.pi_pos]

theorem no_circle_retract {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (u : C(Circle,Y)) (v : C(Y,Circle))
    (huv : ∀ z, v (u z) = z) : False := by
  have hp : Circle.exp 0 = v (u 1) := by simp [huv]
  obtain ⟨s, hs, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts v (u 1) 0 hp
  apply circle_exp_no_section (fun z => s (u z)) (s.continuous.comp u.continuous)
  intro z
  exact (congrFun hs.2 (u z)).trans (huv z)

end SurfaceDiskChart


theorem SurfaceDiskChart.no_circle_retract_contractible {Y : Type*} [TopologicalSpace Y]
    [ContractibleSpace Y] (u : C(Circle, Y)) (v : C(Y, Circle)) (huv : ∀ z, v (u z) = z) :
    False := by
  have hcomp : v.comp ((ContinuousMap.id Y).comp u) = ContinuousMap.id Circle :=
    ContinuousMap.ext huv
  have : ContractibleSpace Circle := (contractible_iff_id_nullhomotopic Circle).2 <|
    hcomp ▸ (((id_nullhomotopic Y).comp_left u).comp_right v)
  let : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  exact SurfaceDiskChart.no_circle_retract (ContinuousMap.id Circle) (ContinuousMap.id Circle)
    (fun _ => rfl)

open Set Topology
namespace SurfaceDiskChart

theorem halfBallPuncture_contractible (c : (EuclideanSpace ℝ (Fin 2))) (r : ℝ) (hc : c 0 = 0) (hr : 0 < r) :
    ContractibleSpace ({p ∈ Metric.ball c r | 0 ≤ p 0} \ {c} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let v : (EuclideanSpace ℝ (Fin 2)) := PiLp.single 2 (0 : Fin 2) (r / 2)
  let d := c + v
  have hd : 0 < d 0 := by simpa [d, v, PiLp.add_apply, hc] using half_pos hr
  have hdb : d ∈ Metric.ball c r := by
    simpa [d, v, Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos (half_pos hr), abs_of_pos hr] using half_lt_self hr
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {p ∈ Metric.ball c r | 0 ≤ p 0}
  have hconv : Convex ℝ B := (convex_ball c r).inter EuclideanHalfSpace.convex
  have hdB : d ∈ B := ⟨hdb, hd.le⟩
  have hdc : d ≠ c := by intro e; exact (ne_of_gt hd) ((congrArg (fun w : (EuclideanSpace ℝ (Fin 2)) => w 0) e).trans hc)
  have hne : (B \ {c}).Nonempty := ⟨d, hdB, hdc⟩
  refine StarConvex.contractibleSpace (x := d) ?_ hne
  intro p hp a b ha hb hab
  refine ⟨hconv hdB hp.1 ha hb hab, ?_⟩
  change a • d + b • p ≠ c
  rcases eq_or_lt_of_le ha with ha | ha
  · subst a
    have heq : b = 1 := by simpa using hab
    simpa [heq] using hp.2
  · intro e
    have ev := congrArg (fun w : (EuclideanSpace ℝ (Fin 2)) => w 0) e
    have hpos := add_pos_of_pos_of_nonneg (mul_pos ha hd) (mul_nonneg hb hp.1.2)
    exact (ne_of_gt hpos) (by simpa [PiLp.add_apply, PiLp.smul_apply, hc] using ev)

end SurfaceDiskChart

open Set Topology
namespace SurfaceDiskChart

theorem circle_retract_of_ball_subset {s : Set (EuclideanSpace ℝ (Fin 2))} (c : (EuclideanSpace ℝ (Fin 2))) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball c r ⊆ s) :
    ∃ (u : C(Circle, (s \ {c} : Set (EuclideanSpace ℝ (Fin 2))))) (v : C((s \ {c} : Set (EuclideanSpace ℝ (Fin 2))), Circle)), ∀ z, v (u z) = z := by
  let e := Complex.orthonormalBasisOneI.repr
  let a := r / 2
  have ha : 0 < a := half_pos hr
  let p (z : Circle) := c + a • e (z : ℂ)
  have hdist (z : Circle) : dist (p z) c = a := by
    simp [p, dist_eq_norm, norm_smul, abs_of_pos ha, Real.norm_eq_abs, Circle.norm_coe]
  let u : C(Circle, (s \ {c} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨fun z => ⟨p z, hball (by simpa [Metric.mem_ball, hdist, a] using half_lt_self hr),
      dist_pos.mp (by rw [hdist]; exact ha)⟩, by
      apply Continuous.subtype_mk
      exact continuous_const.add ((e.continuous.comp (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ)))).const_smul a)⟩
  let t (y : (s \ {c} : Set (EuclideanSpace ℝ (Fin 2)))) : ℂ := e.symm (y.val - c)
  have tne (y : (s \ {c} : Set (EuclideanSpace ℝ (Fin 2)))) : t y ≠ 0 := by
    intro h
    exact y.property.2 (sub_eq_zero.mp (e.symm.map_eq_zero_iff.mp h))
  have ht : Continuous t := e.symm.continuous.comp (continuous_subtype_val.sub continuous_const)
  let v : C((s \ {c} : Set (EuclideanSpace ℝ (Fin 2))), Circle) :=
    ⟨fun y => ⟨t y / (‖t y‖ : ℂ), mem_sphere_zero_iff_norm.mpr
        (by simp [norm_ne_zero_iff.mpr (tne y)])⟩,
      (ht.div (Complex.continuous_ofReal.comp ht.norm) (by intro y; simpa using (norm_ne_zero_iff.mpr (tne y)))).subtype_mk _⟩
  refine ⟨u, v, fun z => Circle.ext ?_⟩
  change (t (u z) / (‖t (u z)‖ : ℂ)) = (z : ℂ)
  have eq : t (u z) = a • (z : ℂ) := by simp [t,u,p]
  rw [eq, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos ha, Complex.real_smul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast ha.ne')

end SurfaceDiskChart

namespace SurfaceDiskChart


theorem puncture_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (h : s ≃ₜ t) (a : s) :
    Nonempty (((s \ {a.val} : Set X)) ≃ₜ ((t \ {(h a).val} : Set Y))) := by
  let f (x : (s \ {a.val} : Set X)) : s := ⟨x.val,x.property.1⟩
  let g (y : (t \ {(h a).val} : Set Y)) : t := ⟨y.val,y.property.1⟩
  refine ⟨{ toFun := fun x => ⟨(h (f x)).val, (h (f x)).property,
              fun hc => x.property.2 (congrArg Subtype.val (h.injective (Subtype.ext hc)))⟩
            invFun := fun y => ⟨(h.symm (g y)).val, (h.symm (g y)).property, ?_⟩
            left_inv := fun x => by
              apply Subtype.ext
              change (h.symm (h (f x))).val = (f x).val
              exact congrArg (fun w : s => w.val) (h.symm_apply_apply (f x))
            right_inv := fun y => by
              apply Subtype.ext
              change (h (h.symm (g y))).val = (g y).val
              exact congrArg (fun w : t => w.val) (h.apply_symm_apply (g y))
            continuous_toFun := (continuous_subtype_val.comp (h.continuous.comp
              (continuous_subtype_val.subtype_mk _))).subtype_mk _
            continuous_invFun := (continuous_subtype_val.comp (h.symm.continuous.comp
              (continuous_subtype_val.subtype_mk _))).subtype_mk _ }⟩
  intro hy
  apply y.property.2
  have he : h.symm (g y) = a := Subtype.ext hy
  exact congrArg Subtype.val ((h.apply_symm_apply (g y)).symm.trans (congrArg h he))

theorem boundary_to_boundary (e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)) (p : (EuclideanHalfSpace 2)) (hp : p ∈ e.source)
    (hp0 : p.val 0 = 0) : (e p).val 0 = 0 := by
  by_contra hn
  have hpos : 0 < (e p).val 0 := lt_of_le_of_ne (e p).property (Ne.symm hn)
  obtain ⟨r,b,hr,_,hsub⟩ := choose_radius e.symm (e p) (e.mapsTo hp)
  obtain ⟨U, hU, hqU, _, h', hcoord⟩ := restrict_to_ball e.symm (e p) (e.mapsTo hp) r hr hsub
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {x ∈ Metric.ball p.val r | 0 ≤ x 0}
  let h : U ≃ₜ B := h'.trans (.setCongr (by rw [e.left_inv hp]))
  let a : U := ⟨e p,hqU⟩
  have hcenter : (h a).val = p.val := (hcoord a).trans (congrArg Subtype.val (e.left_inv hp))
  let W : Set (EuclideanSpace ℝ (Fin 2)) := Subtype.val '' U
  let i : U ≃ₜ W := Topology.IsEmbedding.subtypeVal.homeomorphImage U
  let j := i.symm.trans h
  obtain ⟨d⟩ := puncture_homeomorph j (i a)
  have heq : (j (i a)).val = p.val := by simpa [j] using hcenter
  have hi : (i a).val = (e p).val := rfl
  rw [heq,hi] at d
  let : ContractibleSpace (W \ {(e p).val} : Set (EuclideanSpace ℝ (Fin 2))) :=
    d.contractibleSpace_iff.mpr (halfBallPuncture_contractible p.val r hp0 hr)
  obtain ⟨V, hV, hv⟩ := isOpen_induced_iff.mp hU
  have hqv : (e p).val ∈ V := by change e p ∈ Subtype.val ⁻¹' V; rwa [hv]
  obtain ⟨R,hR,hVball⟩ := Metric.isOpen_iff.mp hV _ hqv
  let s := min R ((e p).val 0)
  have hs : 0 < s := lt_min hR hpos
  have hwb : Metric.ball (e p).val s ⊆ W := by
    intro z hz
    have hz0 := pos_coord_of_mem (e p).val z s (min_le_right _ _) hz
    refine ⟨⟨z, hz0.le⟩, ?_, rfl⟩
    rw [← hv]
    exact hVball (Metric.ball_subset_ball (min_le_left _ _) hz)
  obtain ⟨u,v,id⟩ := circle_retract_of_ball_subset (e p).val hs hwb
  exact no_circle_retract_contractible u v id

theorem boundary_chart_invariant (e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanHalfSpace 2)) (p : (EuclideanHalfSpace 2)) (hp : p ∈ e.source) :
    p.val 0 = 0 ↔ (e p).val 0 = 0 := by
  refine ⟨boundary_to_boundary e p hp, fun h => ?_⟩
  simpa [e.left_inv hp] using boundary_to_boundary e.symm (e p) (e.mapsTo hp) h

end SurfaceDiskChart

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1_H1_R1.H1 := by
  let preserve := SurfaceDiskChart.boundary_chart_invariant
  let normalize := SurfaceDiskChart.normalization_exists
  intro M t hT hC hK cs manifold
  let D (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
    if b then {p ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 | 0 ≤ p 0} else Metric.ball 0 1
  apply SurfaceDiskChart.finish_from_chart_cores ((modelWithCornersEuclideanHalfSpace 2).boundary M) D
  intro x
  let e := chartAt (EuclideanHalfSpace 2) x
  have hx : x ∈ e.source := mem_chart_source (EuclideanHalfSpace 2) x
  obtain ⟨r, b, hr, hkind, hsub⟩ := SurfaceDiskChart.choose_radius e x hx
  obtain ⟨U,ho,hxu,heU,h,hp⟩ := SurfaceDiskChart.restrict_to_ball e x hx r hr hsub
  obtain ⟨w, hw, hwb⟩ := normalize (e x).val r b hr (e x).property hkind
  refine ⟨b, U, ho, hxu, h.trans w, ?_, ?_⟩
  · intro y
    change y.val ∈ _ ↔ b = true ∧ (w (h y)).val 0 = 0
    rw [SurfaceDiskChart.boundary_transport preserve (heU y.property), ← hwb]
    exact Iff.of_eq (congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0 = 0) (hp y).symm)
  · change (w (h ⟨x, hxu⟩)).val = 0
    have hh : h ⟨x,hxu⟩ = ⟨(e x).val, Metric.mem_ball_self hr, (e x).property⟩ := Subtype.ext (hp _)
    rw [hh]
    exact hw

