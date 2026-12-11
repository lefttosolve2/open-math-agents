import OMAStatements.S_mo_510708
import Mathlib

/-!
The tiles meeting a bounded ball form a finite patch: a fixed interior ball
of the prototile gives separated centers in a bounded region. An increasing
sequence of compatible patches gives a full tiling by union. Consequently a
pair of translated copies is excluded from all full tilings if some finite
radius already excludes that particular pair from all covering patches.
-/

namespace OMA.R_mo_510708_R1

open OMA.S_mo_510708 Set

private theorem finite_meeting_ball {shape : Set Plane} {tiles : Set (Set Plane)}
    (hc : IsCompact shape) (hne : (interior shape).Nonempty)
    (h : TilesPlane shape tiles) (R : ℝ) :
    {U ∈ tiles | (U ∩ Metric.closedBall 0 R).Nonempty}.Finite := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨B, hB⟩ := hc.isBounded.subset_closedBall x
  choose f hf using fun U : tiles => h.1 U U.property
  let c (U : tiles) := f U x
  have hinner (U : tiles) : Metric.ball (c U) r ⊆ interior (U : Set Plane) := by
    change Metric.ball (f U x) r ⊆ interior (U : Set Plane)
    rw [hf U, ← (f U).image_ball]
    change (f U).toHomeomorph '' Metric.ball x r ⊆ interior ((f U).toHomeomorph '' shape)
    rw [← (f U).toHomeomorph.image_interior]
    exact image_mono hball
  have hout (U : tiles) {y : Plane} (hy : y ∈ (U : Set Plane)) : dist (c U) y ≤ B := by
    obtain ⟨z, hz, rfl⟩ := (hf U) ▸ hy
    change dist (f U x) (f U z) ≤ B
    rw [(f U).dist_eq, dist_comm]
    exact hB hz
  have hsep {U V : tiles} (hUV : U ≠ V) : r ≤ dist (c U) (c V) := by
    by_contra! hlt
    have hU : c V ∈ interior (U : Set Plane) :=
      hinner U (Metric.mem_ball.mpr (by rwa [dist_comm]))
    have hV : c V ∈ interior (V : Set Plane) := hinner V (Metric.mem_ball_self hr)
    exact disjoint_left.mp (h.2.2 U U.property V V.property
      (fun heq => hUV (Subtype.ext heq))) hU hV
  let S : Set tiles := {U | ((U : Set Plane) ∩ Metric.closedBall 0 R).Nonempty}
  have hcenters (U : S) : c U.1 ∈ Metric.closedBall (0 : Plane) (R + B) := by
    obtain ⟨y, hy, hyR⟩ := U.property
    exact Metric.mem_closedBall.mpr ((dist_triangle (c U.1) y 0).trans
      (by linarith [hout U.1 hy, Metric.mem_closedBall.mp hyR]))
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : Plane) (R + B)).totallyBounded (r / 2) (by positivity)
  have hnear (U : S) : ∃ z ∈ T, dist (c U.1) z < r / 2 := by
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hcover (hcenters U))
    obtain ⟨hzT, hzr⟩ := mem_iUnion.mp hz
    exact ⟨z, hzT, hzr⟩
  choose near hnearT hnearDist using hnear
  let label (U : S) : T := ⟨near U, hnearT U⟩
  have hinj : Function.Injective label := by
    intro U V hUV
    by_contra hne
    have hsame : near U = near V := congrArg Subtype.val hUV
    have hfar := hsep (fun heq => hne (Subtype.ext heq))
    have htri := dist_triangle (c U.1) (near U) (c V.1)
    have hv := hnearDist V
    rw [← hsame] at hv
    rw [dist_comm (near U) (c V.1)] at htri
    linarith [hnearDist U]
  let _ : Finite T := hT.to_subtype
  let _ : Finite S := Finite.of_injective label hinj
  have hfinite := (Set.toFinite S).image (Subtype.val : tiles → Set Plane)
  convert hfinite using 1
  ext U
  constructor
  · rintro ⟨hU, hmeet⟩
    exact ⟨⟨U, hU⟩, hmeet, rfl⟩
  · rintro ⟨U, hmeet, rfl⟩
    exact ⟨U.property, hmeet⟩

private theorem tiling_of_exhaustion {shape : Set Plane} (patch : ℕ → Set (Set Plane))
    (hmono : Monotone patch)
    (hcopy : ∀ n, ∀ U ∈ patch n, ∃ f : Plane ≃ᵢ Plane, U = f '' shape)
    (hcover : ∀ n : ℕ, Metric.closedBall 0 (n : ℝ) ⊆ ⋃₀ patch n)
    (hdisj : ∀ n, (patch n).Pairwise (fun U V => Disjoint (interior U) (interior V))) :
    TilesPlane shape (⋃ n, patch n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨n, hn⟩ := mem_iUnion.mp hU
    exact hcopy n U hn
  · apply Subset.antisymm (subset_univ _)
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : Plane))
    obtain ⟨U, hU, hx⟩ := mem_sUnion.mp (hcover n (Metric.mem_closedBall.mpr hn.le))
    exact mem_sUnion.mpr ⟨U, mem_iUnion.mpr ⟨n, hU⟩, hx⟩
  · intro U hU V hV hne
    obtain ⟨n, hn⟩ := mem_iUnion.mp hU
    obtain ⟨m, hm⟩ := mem_iUnion.mp hV
    exact hdisj (max n m) (hmono (le_max_left n m) hn) (hmono (le_max_right n m) hm) hne

private theorem finite_patch_with_pair {shape : Set Plane} {tiles : Set (Set Plane)}
    (hc : IsCompact shape) (hne : (interior shape).Nonempty) (h : TilesPlane shape tiles)
    {U V : Set Plane} (hU : U ∈ tiles) (hV : V ∈ tiles) (R : ℝ) :
    ∃ P : Set (Set Plane), P.Finite ∧ P ⊆ tiles ∧
      Metric.closedBall 0 R ⊆ ⋃₀ P ∧ U ∈ P ∧ V ∈ P := by
  let nearTiles : Set (Set Plane) := {W ∈ tiles | (W ∩ Metric.closedBall 0 R).Nonempty}
  have hfinite : nearTiles.Finite := finite_meeting_ball hc hne h R
  refine ⟨insert U (insert V nearTiles), (hfinite.insert V).insert U, ?_, ?_, ?_, ?_⟩
  · intro W hW
    rcases mem_insert_iff.mp hW with rfl | hW
    · exact hU
    rcases mem_insert_iff.mp hW with rfl | hW
    · exact hV
    exact hW.1
  · intro x hx
    have hxT : x ∈ ⋃₀ tiles := h.2.1.symm ▸ mem_univ x
    obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp hxT
    exact mem_sUnion.mpr ⟨W, mem_insert_of_mem _ (mem_insert_of_mem _ ⟨hW, ⟨x, hxW, hx⟩⟩), hxW⟩
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_insert _ _)

/-- Pass from finite patches covering each prescribed ball to one increasing
sequence of compatible patches. -/
def H1 : Prop :=
  ∀ shape : Set Plane, IsCompact shape → (interior shape).Nonempty →
    closure (interior shape) = shape →
    (∀ n : ℕ, ∃ P : Set (Set Plane), P.Finite ∧
      (∀ U ∈ P, ∃ f : Plane ≃ᵢ Plane, U = f '' shape) ∧
      Metric.closedBall 0 (n : ℝ) ⊆ ⋃₀ P ∧
      P.Pairwise (fun U V => Disjoint (interior U) (interior V))) →
    ∃ patch : ℕ → Set (Set Plane), Monotone patch ∧ (∀ n, (patch n).Finite) ∧
      (∀ n, ∀ U ∈ patch n, ∃ f : Plane ≃ᵢ Plane, U = f '' shape) ∧
      (∀ n : ℕ, Metric.closedBall 0 (n : ℝ) ⊆ ⋃₀ patch n) ∧
      ∀ n, (patch n).Pairwise (fun U V => Disjoint (interior U) (interior V))

/-- Construct a shape with finite patches of every radius and a finite-radius
obstruction for each specified pair of distinct translated copies. -/
def H2 : Prop :=
  ∃ shape : Set Plane, IsCompact shape ∧ (interior shape).Nonempty ∧
    closure (interior shape) = shape ∧
    (∀ n : ℕ, ∃ P : Set (Set Plane), P.Finite ∧
      (∀ U ∈ P, ∃ f : Plane ≃ᵢ Plane, U = f '' shape) ∧
      Metric.closedBall 0 (n : ℝ) ⊆ ⋃₀ P ∧
      P.Pairwise (fun U V => Disjoint (interior U) (interior V))) ∧
    ∀ U V : Set Plane, U ≠ V → (∃ v : Plane, (fun x => x + v) '' U = V) →
      ∃ n : ℕ, ∀ P : Set (Set Plane), P.Finite →
        (∀ W ∈ P, ∃ f : Plane ≃ᵢ Plane, W = f '' shape) →
        Metric.closedBall 0 (n : ℝ) ⊆ ⋃₀ P →
        P.Pairwise (fun X Y => Disjoint (interior X) (interior Y)) → U ∈ P → V ∉ P

theorem main : H1 → H2 → type_of% @OMA.S_mo_510708.main := by
  intro hcompat hshape
  obtain ⟨shape, hc, hne, hreg, hpatch, hforbid⟩ := hshape
  obtain ⟨patch, hmono, _, hcopy, hcover, hdisj⟩ := hcompat shape hc hne hreg hpatch
  refine ⟨shape, hc, hne, hreg,
    ⟨⋃ n, patch n, tiling_of_exhaustion patch hmono hcopy hcover hdisj⟩, ?_⟩
  intro tiles h U hU V hV hUV v heq
  obtain ⟨n, hn⟩ := hforbid U V hUV ⟨v, heq⟩
  obtain ⟨P, hP, hsub, hcov, hUP, hVP⟩ := finite_patch_with_pair hc hne h hU hV n
  exact hn P hP (fun W hW => h.1 W (hsub hW)) hcov
    (fun X hX Y hY hXY => h.2.2 X (hsub hX) Y (hsub hY) hXY) hUP hVP

end OMA.R_mo_510708_R1
