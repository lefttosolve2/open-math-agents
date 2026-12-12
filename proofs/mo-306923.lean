import OMAStatements.S_mo_306923
import Mathlib

-- Problem: mo-306923
-- Upstream: https://mathoverflow.net/questions/306923
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Set Topology unitInterval
noncomputable section


namespace OMA.Aux_mo_306923

open OMA.S_mo_306923

noncomputable section

/-- The exit point of the ray from height two over the horizontal center is obtained
by dividing the ray displacement by the largest normalized face coordinate. -/
private def faceSize {n : ℕ} (z : Cylinder n) : Option (Fin n) → ℝ
  | none => (2 - (z.1 : ℝ)) / 2
  | some i => |2 * (z.2 i : ℝ) - 1|

private def boxSize {n : ℕ} (z : Cylinder n) : ℝ :=
  Finset.univ.sup' ⟨none, Finset.mem_univ _⟩ (faceSize z)

private theorem face_le_box {n : ℕ} (z : Cylinder n) (i : Option (Fin n)) :
    faceSize z i ≤ boxSize z :=
  Finset.le_sup' _ (Finset.mem_univ i)

private theorem box_pos {n : ℕ} (z : Cylinder n) : 0 < boxSize z := by
  have h := face_le_box z none
  change (2 - (z.1 : ℝ)) / 2 ≤ _ at h
  linarith [z.1.2.2]

private theorem box_le_one {n : ℕ} (z : Cylinder n) : boxSize z ≤ 1 := by
  apply Finset.sup'_le
  intro i _
  cases i with
  | none =>
    change (2 - (z.1 : ℝ)) / 2 ≤ 1
    linarith [z.1.2.1]
  | some i =>
    change |2 * (z.2 i : ℝ) - 1| ≤ 1
    exact abs_le.mpr ⟨by linarith [(z.2 i).2.1], by linarith [(z.2 i).2.2]⟩

private theorem continuous_boxSize (n : ℕ) : Continuous (boxSize (n := n)) := by
  apply Continuous.finset_sup'_apply
  intro i _
  cases i with
  | none =>
    change Continuous (fun z : Cylinder n => (2 - (z.1 : ℝ)) / 2)
    fun_prop
  | some i =>
    change Continuous (fun z : Cylinder n => |2 * (z.2 i : ℝ) - 1|)
    fun_prop

private def stretch {n : ℕ} (z : Cylinder n) : Cylinder n :=
  (⟨2 - (2 - (z.1 : ℝ)) / boxSize z, by
    have h := face_le_box z none
    change (2 - (z.1 : ℝ)) / 2 ≤ _ at h
    constructor
    · have h' : (2 - (z.1 : ℝ)) / boxSize z ≤ 2 :=
        (div_le_iff₀ (box_pos z)).2 (by linarith)
      linarith
    · have h' : 1 ≤ (2 - (z.1 : ℝ)) / boxSize z :=
        (le_div_iff₀ (box_pos z)).2 (by linarith [box_le_one z, z.1.2.2])
      linarith⟩,
  fun i => ⟨(1 + (2 * (z.2 i : ℝ) - 1) / boxSize z) / 2, by
    have h := abs_le.mp (face_le_box z (some i))
    have hlo : -1 ≤ (2 * (z.2 i : ℝ) - 1) / boxSize z :=
      (le_div_iff₀ (box_pos z)).2 (by linarith [h.1])
    have hhi : (2 * (z.2 i : ℝ) - 1) / boxSize z ≤ 1 :=
      (div_le_iff₀ (box_pos z)).2 (by linarith [h.2])
    constructor <;> linarith⟩)

private theorem stretch_mem {n : ℕ} (z : Cylinder n) : stretch z ∈ horn n := by
  have hpos := box_pos z
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    (H := ⟨none, Finset.mem_univ _⟩) (faceSize z)
  change boxSize z = faceSize z i at hi
  cases i with
  | none =>
    left
    apply Subtype.ext
    change 2 - (2 - (z.1 : ℝ)) / boxSize z = 0
    change boxSize z = (2 - (z.1 : ℝ)) / 2 at hi
    apply (sub_eq_zero.mpr _)
    apply (eq_div_iff (ne_of_gt hpos)).2
    linarith
  | some i =>
    right
    refine ⟨i, ?_⟩
    change boxSize z = |2 * (z.2 i : ℝ) - 1| at hi
    rcases le_total (2 * (z.2 i : ℝ) - 1) 0 with h | h
    · left
      apply Subtype.ext
      change (1 + (2 * (z.2 i : ℝ) - 1) / boxSize z) / 2 = 0
      rw [abs_of_nonpos h] at hi
      have hh : (2 * (z.2 i : ℝ) - 1) / boxSize z = -1 :=
        (div_eq_iff (ne_of_gt hpos)).2 (by linarith)
      rw [hh]
      norm_num
    · right
      apply Subtype.ext
      change (1 + (2 * (z.2 i : ℝ) - 1) / boxSize z) / 2 = 1
      rw [abs_of_nonneg h] at hi
      rw [← hi, div_self (ne_of_gt hpos)]
      norm_num

private def retractHorn (n : ℕ) : C(Cylinder n, horn n) :=
  ⟨fun z => ⟨stretch z, stretch_mem z⟩, Continuous.subtype_mk (by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      change Continuous (fun z : Cylinder n => 2 - (2 - (z.1 : ℝ)) / boxSize z)
      have hd := continuous_boxSize n
      exact continuous_const.sub ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).div hd (fun z => ne_of_gt (box_pos z)))
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      change Continuous (fun z : Cylinder n => (1 + (2 * (z.2 i : ℝ) - 1) / boxSize z) / 2)
      have hx : Continuous (fun z : Cylinder n => (z.2 i : ℝ)) := by fun_prop
      exact (continuous_const.add (((continuous_const.mul hx).sub continuous_const).div
        (continuous_boxSize n) (fun z => ne_of_gt (box_pos z)))).div_const _) _⟩

private theorem retractHorn_fix {n : ℕ} (z : horn n) : retractHorn n z.1 = z := by
  have hb : boxSize z.1 = 1 := by
    apply le_antisymm (box_le_one z.1)
    rcases z.2 with ht | ⟨i, hi⟩
    · have h := face_le_box z.1 none
      change (2 - (z.1.1 : ℝ)) / 2 ≤ _ at h
      simpa [ht] using h
    · have h := face_le_box z.1 (some i)
      change |2 * (z.1.2 i : ℝ) - 1| ≤ _ at h
      rcases hi with hi | hi <;> norm_num [hi] at h <;> exact h
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (z.1.1 : ℝ)) / boxSize z.1 = _
    rw [hb]
    ring
  · funext i
    apply Subtype.ext
    change (1 + (2 * (z.1.2 i : ℝ) - 1) / boxSize z.1) / 2 = _
    rw [hb]
    ring

private def shrink (t x : I) : I :=
  ⟨(1 - (t : ℝ)) * (x : ℝ), mul_nonneg (sub_nonneg.mpr t.2.2) x.2.1,
    by nlinarith [mul_nonneg t.2.1 x.2.1, x.2.2]⟩

private def contractHorn (n : ℕ) : C(I × horn n, horn n) :=
  (retractHorn n).comp ⟨fun tz =>
    (shrink tz.1 tz.2.1.1, fun i => shrink tz.1 (tz.2.1.2 i)), by
      apply Continuous.prodMk
      · apply Continuous.subtype_mk
        change Continuous (fun tz : I × horn n => (1 - (tz.1 : ℝ)) * (tz.2.1.1 : ℝ))
        fun_prop
      · apply continuous_pi
        intro i
        apply Continuous.subtype_mk
        change Continuous (fun tz : I × horn n => (1 - (tz.1 : ℝ)) * (tz.2.1.2 i : ℝ))
        fun_prop⟩

private theorem shrink_zero (x : I) : shrink 0 x = x := by
  apply Subtype.ext
  change (1 - 0) * (x : ℝ) = _
  ring

private theorem shrink_one (x : I) : shrink 1 x = 0 := by
  apply Subtype.ext
  change (1 - 1) * (x : ℝ) = 0
  ring

private theorem contractHorn_zero {n : ℕ} (z : horn n) : contractHorn n (0, z) = z := by
  change retractHorn n (shrink 0 z.1.1, fun i => shrink 0 (z.1.2 i)) = z
  simpa only [shrink_zero, Prod.eta] using retractHorn_fix z

private theorem contractHorn_one {n : ℕ} (z : horn n) :
    contractHorn n (1, z) = hornCorner n := by
  change retractHorn n (shrink 1 z.1.1, fun i => shrink 1 (z.1.2 i)) = hornCorner n
  simpa only [shrink_one] using (show retractHorn n (0, fun _ => 0) = hornCorner n from retractHorn_fix (hornCorner n))

private theorem radial_zero {n : ℕ} (z : Cylinder n) : radial n 0 z = z := by
  have h (x : I) : radialCoord 0 x = x := by
    apply Subtype.ext
    change (1 - 0) * (x : ℝ) + 0 / 2 = _
    ring
  simp only [radial, h, Prod.eta]

private theorem radial_one {n : ℕ} (z : Cylinder n) : radial n 1 z = center n := by
  have h (x : I) : radialCoord 1 x = S_mo_306923.midpoint := by
    apply Subtype.ext
    change (1 - 1) * (x : ℝ) + 1 / 2 = 1 / 2
    ring
  simp only [radial, S_mo_306923.center, h]

private theorem continuous_radial (n : ℕ) :
    Continuous (fun tz : I × Cylinder n => radial n tz.1 tz.2) := by
  have h : Continuous (fun tx : I × I => radialCoord tx.1 tx.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun tx : I × I =>
      (1 - (tx.1 : ℝ)) * (tx.2 : ℝ) + (tx.1 : ℝ) / 2)
    fun_prop
  exact (h.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    (continuous_pi fun i => h.comp (continuous_fst.prodMk
      ((continuous_apply i).comp continuous_snd.snd)))

private theorem glueClosed {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (cover : ∀ y, y ∈ A ∨ y ∈ B) (a : C(A, Z)) (b : C(B, Z))
    (agree : ∀ y (ha : y ∈ A) (hb : y ∈ B), a ⟨y, ha⟩ = b ⟨y, hb⟩) :
    ∃ c : C(Y, Z), (∀ y : A, c y = a y) ∧ (∀ y : B, c y = b y) := by
  classical
  let c (y : Y) := if ha : y ∈ A then a ⟨y, ha⟩
    else b ⟨y, (cover y).resolve_left ha⟩
  have ca (y) (ha : y ∈ A) : c y = a ⟨y, ha⟩ := dif_pos ha
  have cb (y) (hb : y ∈ B) : c y = b ⟨y, hb⟩ := by
    by_cases ha : y ∈ A
    · exact (ca y ha).trans (agree y ha hb)
    · exact dif_neg ha
  have hca : ContinuousOn c A := continuousOn_iff_continuous_domRestrict.mpr
    (a.continuous.congr fun y => (ca y y.2).symm)
  have hcb : ContinuousOn c B := continuousOn_iff_continuous_domRestrict.mpr
    (b.continuous.congr fun y => (cb y y.2).symm)
  have hu : A ∪ B = univ := eq_univ_of_forall cover
  have hc := (continuousOn_union_iff_of_isClosed hA hB).2 ⟨hca, hcb⟩
  rw [hu, continuousOn_univ] at hc
  exact ⟨⟨c, hc⟩, fun y => ca y y.2, fun y => cb y y.2⟩

private theorem closedRim (n : ℕ) : IsClosed (rim n) := by
  have he : rim n = ⋃ i : Fin n,
      {x : Cube n | x i = 0} ∪ {x : Cube n | x i = 1} := by
    ext x
    simp [rim]
  rw [he]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

private theorem closedHorn (n : ℕ) : IsClosed (horn n) :=
  (isClosed_eq continuous_fst continuous_const).union
    ((closedRim n).preimage continuous_snd)

private def topPoint {n : ℕ} (x : Cube n) : boundary n := ⟨(1, x), Or.inr rfl⟩

private theorem continuous_topPoint (n : ℕ) : Continuous (topPoint (n := n)) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

private def rimPoint {n : ℕ} (x : Cube n) (hx : x ∈ rim n) : horn n :=
  ⟨(1, x), Or.inr hx⟩

/-- Extend a boundary lift by filling the time cylinder over the top face, then
gluing to the lift already prescribed over the other faces. -/
private theorem fillBoundary {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X))
    (fill : ∀ (n : ℕ) (base : C(Cylinder n, X)) (a : C(horn n, E)),
      (∀ z : horn n, p (a z) = base z.1) →
      ∃ c : C(Cylinder n, E), (∀ z, p (c z) = base z) ∧ (∀ z : horn n, c z.1 = a z))
    {n : ℕ} (base : C(I × boundary n, X)) (a : C(boundary n, E))
    (s : C(I × horn n, E))
    (ha : ∀ b, p (a b) = base (0, b))
    (hs : ∀ t z, p (s (t, z)) = base (t, hornInclusion n z))
    (compat : ∀ z, s (0, z) = a (hornInclusion n z)) :
    ∃ c : C(I × boundary n, E),
      (∀ t b, p (c (t, b)) = base (t, b)) ∧
      (∀ b, c (0, b) = a b) ∧ (∀ t z, c (t, hornInclusion n z) = s (t, z)) := by
  let A : Set (horn n) := {z | z.1.1 = 0}
  let B : Set (horn n) := {z | z.1.2 ∈ rim n}
  let a' : C(A, E) := ⟨fun z => a (topPoint z.1.1.2),
    a.continuous.comp ((continuous_topPoint n).comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))⟩
  let s' : C(B, E) := ⟨fun z => s (z.1.1.1, rimPoint z.1.1.2 z.2),
    s.continuous.comp ((continuous_fst.comp (continuous_subtype_val.comp
      continuous_subtype_val)).prodMk
      ((continuous_const.prodMk (continuous_snd.comp (continuous_subtype_val.comp
        continuous_subtype_val))).subtype_mk _))⟩
  obtain ⟨d, da, ds⟩ := glueClosed (A := A) (B := B)
    (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const)
    ((closedRim n).preimage (continuous_snd.comp continuous_subtype_val))
    (fun z => z.2) a' s' (by
      intro z hz h
      change z.1.1 = 0 at hz
      change a (topPoint z.1.2) = s (z.1.1, rimPoint z.1.2 h)
      rw [hz, compat]
      rfl)
  let topBase : C(Cylinder n, X) :=
    ⟨fun z => base (z.1, topPoint z.2),
      base.continuous.comp (continuous_fst.prodMk ((continuous_topPoint n).comp continuous_snd))⟩
  obtain ⟨u, up, ud⟩ := fill n topBase d (by
    intro z
    rcases z.2 with hz | hz
    · rw [da ⟨z, hz⟩]
      change p (a (topPoint z.1.2)) = base (z.1.1, topPoint z.1.2)
      rw [hz, ha]
    · rw [ds ⟨z, hz⟩]
      exact hs z.1.1 (rimPoint z.1.2 hz))
  let A' : Set (I × boundary n) := {z | z.2.1 ∈ horn n}
  let B' : Set (I × boundary n) := {z | z.2.1.1 = 1}
  let sideMap : C(A', E) := ⟨fun z => s (z.1.1, ⟨z.1.2.1, z.2⟩),
    s.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))⟩
  let topMap : C(B', E) := ⟨fun z => u (z.1.1, z.1.2.1.2),
    u.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))))⟩
  have eqTop (b : boundary n) (hb : b.1.1 = 1) : topPoint b.1.2 = b :=
    Subtype.ext (Prod.ext hb.symm rfl)
  obtain ⟨c, cs, ct⟩ := glueClosed (A := A') (B := B')
    ((closedHorn n).preimage (continuous_subtype_val.comp continuous_snd))
    (isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const)
    (fun z => z.2.2) sideMap topMap (by
      intro z hA hB
      change z.2.1.1 = 1 at hB
      have hr : z.2.1.2 ∈ rim n := by
        rcases hA with h | h
        · have hh : (1 : I) = 0 := hB.symm.trans h
          exact (one_ne_zero hh).elim
        · exact h
      let w : horn n := ⟨(z.1, z.2.1.2), Or.inr hr⟩
      change s (z.1, ⟨z.2.1, hA⟩) = u w.1
      rw [ud w, ds ⟨w, hr⟩]
      change s (z.1, ⟨z.2.1, hA⟩) = s (z.1, rimPoint z.2.1.2 hr)
      congr 2
      exact Subtype.ext (Prod.ext hB rfl))
  refine ⟨c, ?_, ?_, ?_⟩
  · intro t b
    rcases b.2 with hb | hb
    · rw [cs ⟨(t, b), hb⟩]
      exact hs t ⟨b.1, hb⟩
    · rw [ct ⟨(t, b), hb⟩]
      change p (u (t, b.1.2)) = _
      rw [up]
      change base (t, topPoint b.1.2) = base (t, b)
      rw [eqTop b hb]
  · intro b
    rcases b.2 with hb | hb
    · rw [cs ⟨(0, b), hb⟩]
      exact compat ⟨b.1, hb⟩
    · rw [ct ⟨(0, b), hb⟩]
      let w : horn n := ⟨(0, b.1.2), Or.inl rfl⟩
      change u w.1 = _
      rw [ud w, da ⟨w, rfl⟩]
      change a (topPoint b.1.2) = a b
      rw [eqTop b hb]
  · intro t z
    exact cs ⟨(t, hornInclusion n z), z.2⟩

private def atTime {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (H : C(I × Y, Z)) (t : I) : C(Y, Z) :=
  H.comp ⟨fun y => (t, y), continuous_const.prodMk continuous_id⟩

private def reverseTime {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (H : C(I × Y, Z)) : C(I × Y, Z) :=
  H.comp ⟨fun z => (unitInterval.symm z.1, z.2),
    (continuous_symm.comp continuous_fst).prodMk continuous_snd⟩

private def contractMap {Y : Type*} [TopologicalSpace Y] {n : ℕ} (a : C(horn n, Y)) :
    a.Homotopy (ContinuousMap.const (horn n) (a (hornCorner n))) where
  toContinuousMap := a.comp (contractHorn n)
  map_zero_left z := by
    change a (contractHorn n (0, z)) = a z
    rw [contractHorn_zero]
  map_one_left z := by
    change a (contractHorn n (1, z)) = a (hornCorner n)
    rw [contractHorn_one]

/-- Join the two restrictions through the horn contraction and extend that
homotopy over the boundary using the open-box retraction. -/
private theorem adjustEndpoint {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (f : C(boundary n, Y)) (q : C(horn n, Y))
    (join : Joined (f (boundaryCorner n)) (q (hornCorner n))) :
    ∃ g : C(boundary n, Y), (∀ z, g (hornInclusion n z) = q z) ∧ g.Homotopic f := by
  obtain ⟨γ⟩ := join
  let k : (ContinuousMap.const (horn n) (f (boundaryCorner n))).Homotopy
      (ContinuousMap.const (horn n) (q (hornCorner n))) :=
    { toContinuousMap := ⟨fun z => γ z.1, γ.continuous.comp continuous_fst⟩
      map_zero_left := fun _ => γ.source
      map_one_left := fun _ => γ.target }
  let h := ((contractMap (f.comp (hornInclusion n))).trans k).trans (contractMap q).symm
  let p : C(Y, Unit) := ContinuousMap.const Y ()
  obtain ⟨c, _, c0, cs⟩ := fillBoundary p
    (fun m _ a _ => ⟨a.comp (retractHorn m), fun _ => Subsingleton.elim _ _,
      fun z => congrArg a (retractHorn_fix z)⟩)
    (ContinuousMap.const (I × boundary n) ()) f h.toContinuousMap
    (fun _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    (fun z => h.map_zero_left z)
  let g := atTime c 1
  refine ⟨g, fun z => (cs 1 z).trans (h.map_one_left z), ?_⟩
  exact (show f.Homotopic g from ⟨{
    toContinuousMap := c
    map_zero_left := c0
    map_one_left := fun _ => rfl }⟩).symm

private theorem characterize {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)) (hp : Serre p) (n : ℕ) (φ : C(Cylinder n, X))
    (s : C(horn n, E)) (hs : ∀ z : horn n, p (s z) = φ z.1)
    (f : C(boundary n, Fiber p (φ (S_mo_306923.center n)))) :
    (Prescribes p φ s f ↔
      ∃ L : HornLift p φ s,
        ∃ h : p (L.lift (1, hornCorner n)) = φ (S_mo_306923.center n),
          Joined (f (boundaryCorner n)) ⟨L.lift (1, hornCorner n), h⟩) ∧
    ((∀ a b : Fiber p (φ (S_mo_306923.center n)), Joined a b) → Prescribes p φ s f) := by
  let base : C(I × Cylinder n, X) :=
    ⟨fun tz => φ (radial n tz.1 tz.2), φ.continuous.comp (continuous_radial n)⟩
  let onBoundary : C(I × boundary n, X) :=
    base.comp ⟨fun z => (z.1, z.2.1),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have terminal (L : HornLift p φ s) (z : horn n) :
      p (L.lift (1, z)) = φ (S_mo_306923.center n) :=
    (L.projects 1 z).trans (congrArg φ (radial_one z.1))
  have forward : Prescribes p φ s f → ∃ L : HornLift p φ s,
      ∃ h : p (L.lift (1, hornCorner n)) = φ (S_mo_306923.center n),
        Joined (f (boundaryCorner n)) ⟨L.lift (1, hornCorner n), h⟩ := by
    rintro ⟨ext, j, g, _, es, jp, j0, j1, ⟨h⟩⟩
    let L : HornLift p φ s :=
      { lift := j.comp ⟨fun z => (z.1, hornInclusion n z.2),
          continuous_fst.prodMk ((hornInclusion n).continuous.comp continuous_snd)⟩
        projects := fun t z => jp t (hornInclusion n z)
        initial := fun z => (j0 (hornInclusion n z)).trans (es z) }
    refine ⟨L, terminal L (hornCorner n), ?_⟩
    have e : (⟨L.lift (1, hornCorner n), terminal L (hornCorner n)⟩ :
        Fiber p (φ (S_mo_306923.center n))) = g (boundaryCorner n) :=
      Subtype.ext (j1 (boundaryCorner n))
    rw [e]
    exact ⟨h.symm.evalAt (boundaryCorner n)⟩
  have backward (L : HornLift p φ s)
      (join : Joined (f (boundaryCorner n)) ⟨L.lift (1, hornCorner n), terminal L (hornCorner n)⟩) :
      Prescribes p φ s f := by
    let q : C(horn n, Fiber p (φ (S_mo_306923.center n))) :=
      ⟨fun z => ⟨L.lift (1, z), terminal L z⟩, (atTime L.lift 1).continuous.subtype_mk _⟩
    obtain ⟨g, gq, gh⟩ := adjustEndpoint f q join
    let a : C(boundary n, E) := ⟨fun b => (g b).1, continuous_subtype_val.comp g.continuous⟩
    obtain ⟨v, vp, v0, vs⟩ := fillBoundary p hp.1 (reverseTime onBoundary) a
      (reverseTime L.lift) (by
        intro b
        change p (g b).1 = φ (radial n (unitInterval.symm 0) b.1)
        rw [symm_zero, radial_one]
        exact (g b).2)
      (fun t z => L.projects (unitInterval.symm t) z) (by
        intro z
        change L.lift (unitInterval.symm 0, z) = (g (hornInclusion n z)).1
        rw [symm_zero]
        exact congrArg Subtype.val (gq z).symm)
    refine ⟨atTime v 1, reverseTime v, g, ?_, ?_, ?_, ?_, ?_, gh⟩
    · intro b
      change p (v (1, b)) = φ b.1
      rw [vp]
      change φ (radial n (unitInterval.symm 1) b.1) = _
      rw [symm_one, radial_zero]
    · intro z
      change v (1, hornInclusion n z) = s z
      rw [vs]
      change L.lift (unitInterval.symm 1, z) = _
      rw [symm_one]
      exact L.initial z
    · intro t b
      change p (v (unitInterval.symm t, b)) = _
      rw [vp]
      change φ (radial n (unitInterval.symm (unitInterval.symm t)) b.1) = _
      rw [symm_symm]
    · intro b
      change v (unitInterval.symm 0, b) = v (1, b)
      rw [symm_zero]
    · intro b
      change v (unitInterval.symm 1, b) = (g b).1
      rw [symm_one]
      exact v0 b
  refine ⟨⟨forward, ?_⟩, ?_⟩
  · rintro ⟨L, _, join⟩
    exact backward L join
  · intro connected
    obtain ⟨a, ap, as⟩ := hp.1 n φ s hs
    obtain ⟨v, vp, v0⟩ := hp.2 n base a (by
      intro z
      change p (a z) = φ (radial n 0 z)
      rw [radial_zero]
      exact ap z)
    let L : HornLift p φ s :=
      { lift := v.comp ⟨fun z => (z.1, z.2.1),
          continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
        projects := fun t z => vp (t, z.1)
        initial := fun z => (v0 z.1).trans (as z) }
    exact backward L (connected _ _)

end

end OMA.Aux_mo_306923

theorem OMA.solution : type_of% @OMA.S_mo_306923.main := by
  exact OMA.Aux_mo_306923.characterize
