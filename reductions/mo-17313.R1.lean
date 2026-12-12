import OMAStatements.S_mo_17313
import Mathlib

/-!
# Center-containing dissections via finite exact-cover constraints

Taking closures of a finite dissection gives a compact template whose isometric
copies cover the closed disk. On a smaller central ball, only one copy can occur.
For a fixed template, mark a point only if all its copies lie in the open disk.
Each disk point imposes an exact-one condition on its finitely many possible
preimages. Finite consistency of those conditions gives a global assignment by
compactness of the Boolean product, with no regularity required of the pieces.
-/

namespace OMA.R_mo_17313_R1

open OMA.S_mo_17313 Set Metric

private abbrev disk : Set P := ball 0 1

/-- A compact template and the geometry of its isometric copies. -/
private structure Template where
  k : ℕ
  motion : Fin (k + 2) → P ≃ᵢ P
  shape : Set P
  compact_shape : IsCompact shape
  covers : (⋃ i, motion i '' shape) = closedBall 0 1
  central : Fin (k + 2)
  radius : ℝ
  radius_pos : 0 < radius
  radius_le_one : radius ≤ 1
  exclusive : ∀ x ∈ ball (0 : P) radius, ∀ i ≠ central, x ∉ motion i '' shape

/-- A selected template point must contribute all of its copies to the open disk. -/
private def eligible (w : Template) (y : P) : Prop := y ∈ w.shape ∧ ∀ i, w.motion i y ∈ disk

private def selected (w : Template) (x : P) (mark : P → Bool) (i : Fin (w.k + 2)) : Prop :=
  eligible w ((w.motion i).symm x) ∧ mark ((w.motion i).symm x) = true

/-- Every finite test set admits a choice of template points covering each tested
point exactly once. A different marking may be used for each finite test. -/
private def FiniteFeasible (w : Template) : Prop :=
  ∀ F : Finset disk, ∃ T : Finset P, ∀ x ∈ F, ∃! i,
    eligible w ((w.motion i).symm x.val) ∧ (w.motion i).symm x.val ∈ T

private theorem isClosed_selected (w : Template) (x : P) (i : Fin (w.k + 2)) :
    IsClosed {mark : P → Bool | selected w x mark i} := by
  by_cases hi : eligible w ((w.motion i).symm x)
  · have hcont : Continuous (fun mark : P → Bool => mark ((w.motion i).symm x)) := continuous_apply _
    convert (isClosed_singleton (x := true)).preimage hcont using 1
    ext mark
    simp [selected, hi]
  · convert (isClosed_empty : IsClosed (∅ : Set (P → Bool))) using 1
    ext mark
    simp [selected, hi]

private theorem isClosed_not_selected (w : Template) (x : P) (i : Fin (w.k + 2)) :
    IsClosed {mark : P → Bool | ¬ selected w x mark i} := by
  by_cases hi : eligible w ((w.motion i).symm x)
  · have hcont : Continuous (fun mark : P → Bool => mark ((w.motion i).symm x)) := continuous_apply _
    convert (isClopen_discrete ({true} : Set Bool)).compl.1.preimage hcont using 1
    ext mark
    simp [selected, hi]
  · convert (isClosed_univ : IsClosed (univ : Set (P → Bool))) using 1
    ext mark
    simp [selected, hi]

private theorem isClosed_exact_one (w : Template) (x : P) :
    IsClosed {mark : P → Bool | ∃! i, selected w x mark i} := by
  have h : {mark : P → Bool | ∃! i, selected w x mark i} =
      ⋃ i, {mark | selected w x mark i} ∩ ⋂ j : {j // j ≠ i}, {mark | ¬ selected w x mark j.val} := by
    ext mark
    constructor
    · rintro ⟨i, hi, hunique⟩
      exact mem_iUnion.mpr ⟨i, hi, mem_iInter.mpr fun j hj => j.property (hunique j hj)⟩
    · intro hm
      obtain ⟨i, hi, hj⟩ := mem_iUnion.mp hm
      exact ⟨i, hi, fun j hsel => by_contra fun hji => mem_iInter.mp hj ⟨j, hji⟩ hsel⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_selected w x i).inter (isClosed_iInter fun j => isClosed_not_selected w x j.val)

/-- Finite consistency yields a single choice of template points on the disk. -/
theorem finiteConstraintsCompact (w : Template) (hw : FiniteFeasible w) :
    ∃ mark : P → Bool, ∀ x ∈ disk, ∃! i, selected w x mark i := by
  classical
  let C (x : disk) : Set (P → Bool) := {mark | ∃! i, selected w x.val mark i}
  have hc : ∀ x, IsClosed (C x) := fun x => isClosed_exact_one w x.val
  obtain ⟨mark, hmark⟩ := CompactSpace.iInter_nonempty hc (fun F => by
    obtain ⟨T, hT⟩ := hw F
    refine ⟨fun y => if y ∈ T then true else false, mem_iInter₂.mpr fun x hx => ?_⟩
    simpa [C, selected] using hT x hx)
  exact ⟨mark, fun x hx => mem_iInter.mp hmark ⟨x, hx⟩⟩

private theorem partitionOfAssignment (w : Template) (mark : P → Bool)
    (hmark : ∀ x ∈ disk, ∃! i, selected w x mark i) : type_of% @OMA.S_mo_17313.main := by
  let seed : Set P := {y | eligible w y ∧ mark y = true}
  let A (i : Fin (w.k + 2)) := w.motion i '' seed
  have hA (i : Fin (w.k + 2)) (x : P) : x ∈ A i ↔ selected w x mark i := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [selected, IsometryEquiv.symm_apply_apply, seed, mem_ofPred_eq] using hy
    · intro hx
      exact ⟨(w.motion i).symm x, hx, (w.motion i).apply_symm_apply x⟩
  have hsub (i : Fin (w.k + 2)) : A i ⊆ disk := by
    rintro x ⟨y, hy, rfl⟩
    exact hy.1.2 i
  refine ⟨w.k, A, ?_, ?_, ?_, w.central, w.radius, w.radius_pos, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨k, _, hk⟩ := hmark x (hsub i hi)
    exact hij ((hk i ((hA i x).mp hi)).trans (hk j ((hA j x).mp hj)).symm)
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hsub i hi
    · intro hx
      obtain ⟨i, hi, _⟩ := hmark x hx
      exact mem_iUnion.mpr ⟨i, (hA i x).mpr hi⟩
  · intro i
    refine ⟨(w.motion 0).symm.trans (w.motion i), ?_⟩
    change w.motion i '' seed = _
    rw [show A 0 = w.motion 0 '' seed from rfl, image_image]
    simp only [IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply]
  · intro x hx
    obtain ⟨j, hj, _⟩ := hmark x (ball_subset_ball w.radius_le_one hx)
    have hjc : j = w.central := by
      by_contra hne
      exact w.exclusive x hx j hne
        ⟨(w.motion j).symm x, hj.1.1, (w.motion j).apply_symm_apply x⟩
    exact (hA w.central x).mpr (hjc ▸ hj)

/-- Taking closures supplies a compact template for any genuine dissection,
and its tile membership gives every finite exact-cover witness. -/
theorem templateOfPartition (h : type_of% @OMA.S_mo_17313.main) :
    ∃ w : Template, FiniteFeasible w := by
  classical
  obtain ⟨k, A, hdisj, hcover, hc, center, r, hr, hcent⟩ := h
  choose f hf using hc
  have hA (i : Fin (k + 2)) : A i ⊆ disk := by
    rw [show disk = ⋃ j, A j from hcover.symm]
    exact subset_iUnion A i
  have hcl (i : Fin (k + 2)) : f i '' closure (A 0) = closure (A i) := by
    rw [hf i]
    exact (f i).toHomeomorph.image_closure (A 0)
  let w : Template := {
    k := k
    motion := f
    shape := closure (A 0)
    compact_shape := (isCompact_closedBall (0 : P) 1).of_isClosed_subset isClosed_closure
      ((closure_mono (hA 0)).trans closure_ball_subset_closedBall)
    covers := by simp_rw [hcl, ← closure_iUnion_of_finite, hcover, closure_ball _ one_ne_zero]
    central := center
    radius := min r 1
    radius_pos := lt_min hr zero_lt_one
    radius_le_one := min_le_right _ _
    exclusive := by
      intro x hx i hi hxi
      rw [hcl, _root_.mem_closure_iff] at hxi
      have hx' := ball_subset_ball (min_le_left r 1) hx
      obtain ⟨y, hy, hyi⟩ := hxi (ball 0 r) isOpen_ball hx'
      exact Set.disjoint_left.mp (hdisj i center hi) hyi (hcent hy) }
  refine ⟨w, fun F => ?_⟩
  let T := (F.biUnion fun x => Finset.univ.image fun i => (f i).symm (x : P)).filter (· ∈ A 0)
  refine ⟨T, fun x hx => ?_⟩
  have hT (i : Fin (k + 2)) : (f i).symm x.val ∈ T ↔ (f i).symm x.val ∈ A 0 := by
    simp only [T, Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩, h⟩⟩
  have hsel (i : Fin (k + 2)) :
      (eligible w ((f i).symm x.val) ∧ (f i).symm x.val ∈ T) ↔ x.val ∈ A i := by
    rw [hf i]
    constructor
    · intro hi
      have hp := (hT i).mp hi.2
      exact ⟨(f i).symm x.val, hp, (f i).apply_symm_apply x.val⟩
    · rintro ⟨y, hy, hxy⟩
      have hinv : (f i).symm x.val = y := by rw [← hxy, IsometryEquiv.symm_apply_apply]
      refine ⟨?_, (hT i).mpr (hinv.symm ▸ hy)⟩
      simpa [eligible, w, hinv] using
        (show y ∈ closure (A 0) ∧ ∀ j, f j y ∈ disk from
          ⟨subset_closure hy, fun j => hA j ((hf j).symm ▸ mem_image_of_mem (f j) hy)⟩)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (show x.val ∈ ⋃ i, A i by rw [hcover]; exact x.property)
  exact ⟨i, (hsel i).mpr hi, fun j hj => by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj j i hne) ((hsel j).mp hj) hi⟩

/-- The exact dissection question is equivalent to finite solvability for some
one fixed compact template. -/
theorem finiteCertificate_iff : (∃ w : Template, FiniteFeasible w) ↔
    type_of% @OMA.S_mo_17313.main := by
  refine ⟨?_, templateOfPartition⟩
  rintro ⟨w, hw⟩
  obtain ⟨mark, hmark⟩ := finiteConstraintsCompact w hw
  exact partitionOfAssignment w mark hmark

/-- A compact disk covering with congruent copies and an exclusive central ball. -/
def H1 : Prop := Nonempty Template

/-- A compact covering can be refined or replaced by one passing every finite
exact-cover test. The compact geometry alone imposes no disjointness outside
its central ball. -/
def H2 : Prop := Template → ∃ w : Template, FiniteFeasible w

theorem main : H1 → H2 → type_of% @OMA.S_mo_17313.main := by
  rintro ⟨w⟩ h
  exact finiteCertificate_iff.mp (h w)

end OMA.R_mo_17313_R1
