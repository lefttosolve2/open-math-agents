import OMAStatements.S_mo_417087
import Mathlib

-- Credit: @mjkang-estrella

namespace OMA.S_mo_417087

open Set Metric
open scoped Pointwise

variable {X : Type*} [MetricSpace X]

private abbrev GeodesicSegments (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : Icc (0 : ℝ) (dist x y) → X,
    Isometry γ ∧ γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
      γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y

private theorem mem_cf_iff {f : X → ℝ} :
    f ∈ Cf X ↔ Continuous f ∧ ∃ K : Set X, IsCompact K ∧ (f '' Kᶜ).Finite := by
  constructor
  · rintro ⟨hf, _, K, hK, hfin⟩
    exact ⟨hf, K, hK, hfin⟩
  · rintro ⟨hf, K, hK, hfin⟩
    refine ⟨hf, ((hK.image hf).isBounded.union hfin.isBounded).subset ?_, K, hK, hfin⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ K
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩

private theorem cc_subset_cf : Cc X ⊆ Cf X := by
  rintro f ⟨hf, K, hK, hzero⟩
  refine mem_cf_iff.mpr ⟨hf, K, hK, (Set.finite_singleton (0 : ℝ)).subset ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hzero x hx

private theorem locallyConstant_of_finite_range {Y : Type*} [TopologicalSpace Y]
    {f : Y → ℝ} (hf : Continuous f) (hfin : (range f).Finite) :
    IsLocallyConstant f := by
  intro s
  have heq : f ⁻¹' s = (f ⁻¹' (range f \ s))ᶜ := by
    ext x
    simp
  rw [heq]
  exact (hfin.sdiff.isClosed.preimage hf).isOpen_compl

private theorem cf_subset_cd : Cf X ⊆ Cd X := by
  intro f hf
  obtain ⟨hcont, K, hK, hfin⟩ := mem_cf_iff.mp hf
  refine ⟨hcont, K, hK, locallyConstant_of_finite_range (hcont.comp continuous_subtype_val) ?_⟩
  refine hfin.subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨x, x.property, rfl⟩

-- A geodesic tail stays outside the compact exceptional set and meets the sphere.
private theorem value_on_sphere (geo : GeodesicSegments X) {f : X → ℝ} {K : Set X}
    (hf : IsLocallyConstant (fun x : ↥(Kᶜ) => f x)) {o x : X} {R : ℝ} (hR : 0 ≤ R)
    (hKR : K ⊆ closedBall o R) (hx : R + 1 ≤ dist x o) :
    ∃ y ∈ sphere o (R + 1), f y = f x := by
  obtain ⟨γ, hγ, hstart, hend⟩ := geo o x
  have hdist (t : Icc (0 : ℝ) (dist o x)) : dist (γ t) o = (t : ℝ) := by
    calc
      dist (γ t) o = dist (γ t) (γ ⟨0, le_rfl, dist_nonneg⟩) :=
        congrArg (dist (γ t)) hstart.symm
      _ = dist (t : ℝ) 0 := hγ.dist_eq _ _
      _ = (t : ℝ) := by simp [abs_of_nonneg t.property.1]
  let T := Icc (R + 1) (dist o x)
  have hT : T ⊆ Icc (0 : ℝ) (dist o x) := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  let tail : T → X := γ ∘ Set.inclusion hT
  have tail_dist (t : T) : dist (tail t) o = (t : ℝ) := hdist (Set.inclusion hT t)
  have tail_outside (t : T) : tail t ∈ Kᶜ := by
    intro ht
    have hle := mem_closedBall.mp (hKR ht)
    rw [tail_dist] at hle
    linarith [t.property.1]
  have htail : Continuous tail := hγ.continuous.comp (continuous_inclusion hT)
  have hlc : IsLocallyConstant (fun t : T => f (tail t)) :=
    hf.comp_continuous (htail.subtype_mk tail_outside)
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hx' : R + 1 ≤ dist o x := by rwa [dist_comm]
  let a : T := ⟨R + 1, le_rfl, hx'⟩
  let b : T := ⟨dist o x, hx', le_rfl⟩
  refine ⟨tail a, mem_sphere.mpr (tail_dist a), ?_⟩
  calc
    f (tail a) = f (tail b) := hlc.apply_eq_of_preconnectedSpace a b
    _ = f x := congrArg f hend

private theorem finite_radial_image [ProperSpace X] (geo : GeodesicSegments X)
    {f : X → ℝ} {K : Set X} (hf : IsLocallyConstant (fun x : ↥(Kᶜ) => f x))
    {o : X} {R : ℝ} (hR : 0 ≤ R) (hKR : K ⊆ closedBall o R) :
    (f '' {x | R + 1 ≤ dist x o}).Finite := by
  let S := sphere o (R + 1)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere o (R + 1))
  have hS : S ⊆ Kᶜ := by
    intro x hx hxK
    have hr := mem_sphere.mp hx
    have hle := mem_closedBall.mp (hKR hxK)
    linarith
  have hlc : IsLocallyConstant (fun x : S => f x) :=
    hf.comp_continuous (continuous_inclusion hS)
  refine hlc.range_finite.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hval⟩ := value_on_sphere geo hf hR hKR hx
  exact ⟨⟨y, hy⟩, hval⟩

private theorem bf_subset_sum [ProperSpace X] (geo : GeodesicSegments X) :
    Bf X ⊆ Cf X + Bc X := by
  intro f hf
  rcases isEmpty_or_nonempty X with hempty | hnonempty
  · let := hempty
    refine Set.mem_add.mpr ⟨0, cc_subset_cf ?_, 0, ⟨∅, isCompact_empty, fun _ _ => rfl⟩, ?_⟩
    · exact ⟨continuous_const, ∅, isCompact_empty, fun _ _ => rfl⟩
    · ext x
      exact isEmptyElim x
  obtain ⟨o⟩ := hnonempty
  obtain ⟨K, hK, hlocal⟩ := hf
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall o).mp hK.isBounded
  let R := max 0 r
  have hR : 0 ≤ R := le_max_left _ _
  have hKR : K ⊆ closedBall o R := hr.trans (closedBall_subset_closedBall (le_max_right _ _))
  let cutoff (x : X) := min 1 (max 0 (dist x o - (R + 1)))
  let g (x : X) := cutoff x * f x
  have hcut : Continuous cutoff :=
    continuous_const.min (continuous_const.max ((continuous_id.dist continuous_const).sub
      continuous_const))
  have hg_outside : ContinuousOn g Kᶜ :=
    hcut.continuousOn.mul (continuousOn_iff_continuous_domRestrict.mpr hlocal.continuous)
  have hg_zero : EqOn g (fun _ => 0) (ball o (R + 1)) := by
    intro x hx
    have hdist : dist x o - (R + 1) ≤ 0 := sub_nonpos.mpr (mem_ball.mp hx).le
    simp [g, cutoff, max_eq_left hdist]
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ K
    · have hxball : x ∈ ball o (R + 1) := by
        have hle := mem_closedBall.mp (hKR hx)
        exact mem_ball.mpr (by linarith)
      exact (continuousOn_const.congr hg_zero).continuousAt (isOpen_ball.mem_nhds hxball)
    · exact hg_outside.continuousAt (hK.isClosed.isOpen_compl.mem_nhds hx)
  let L := closedBall o (R + 2)
  have hL : IsCompact L := isCompact_closedBall o (R + 2)
  have hfar (x : X) (hx : x ∈ Lᶜ) : R + 2 < dist x o :=
    lt_of_not_ge (fun h => hx (mem_closedBall.mpr h))
  have hg_agrees (x : X) (hx : x ∈ Lᶜ) : g x = f x := by
    have h1 : 1 ≤ dist x o - (R + 1) := by linarith [hfar x hx]
    simp [g, cutoff, min_eq_left (h1.trans (le_max_right _ _))]
  have hg_finite : (g '' Lᶜ).Finite := by
    refine (finite_radial_image geo hlocal hR hKR).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hradius : R + 1 ≤ dist x o := by linarith [hfar x hx]
    exact ⟨x, hradius, (hg_agrees x hx).symm⟩
  refine Set.mem_add.mpr ⟨g, mem_cf_iff.mpr ⟨hg, L, hL, hg_finite⟩, f - g, ?_, ?_⟩
  · refine ⟨L, hL, fun x hx => ?_⟩
    change f x - g x = 0
    rw [hg_agrees x hx, sub_self]
  · abel

private theorem sum_subset_bf : Cf X + Bc X ⊆ Bf X := by
  intro f hf
  obtain ⟨g, hg, h, hh, rfl⟩ := Set.mem_add.mp hf
  obtain ⟨Kg, hKg, hlocal⟩ := (cf_subset_cd hg).2
  obtain ⟨Kh, hKh, hzero⟩ := hh
  refine ⟨Kg ∪ Kh, hKg.union hKh, ?_⟩
  have hsub : (Kg ∪ Kh)ᶜ ⊆ Kgᶜ := fun _ hx hxg => hx (Or.inl hxg)
  have heq : (fun x : ↥((Kg ∪ Kh)ᶜ) => (g + h) x) =
      (fun x : ↥((Kg ∪ Kh)ᶜ) => g (Set.inclusion hsub x)) := by
    funext x
    change g x + h x = g x
    rw [hzero x (fun hx => x.property (Or.inr hx)), add_zero]
  rw [heq]
  exact hlocal.comp_continuous (continuous_inclusion hsub)

theorem main_proof {X : Type*} [MetricSpace X] [ProperSpace X] (geo : GeodesicSegments X) :
    Bf X = Cf X + Bc X ∧
      Cc X = Bc X ∩ Cd X ∧
      Cc X = Bc X ∩ Cf X ∧
      Cc X = Bc X ∩ {f | Continuous f} := by
  refine ⟨Subset.antisymm (bf_subset_sum geo) sum_subset_bf, ?_, ?_, ?_⟩
  · ext f
    exact ⟨fun hf => ⟨hf.2, cf_subset_cd (cc_subset_cf hf)⟩, fun hf => ⟨hf.2.1, hf.1⟩⟩
  · ext f
    exact ⟨fun hf => ⟨hf.2, cc_subset_cf hf⟩, fun hf => ⟨hf.2.1, hf.1⟩⟩
  · ext f
    exact and_comm

end OMA.S_mo_417087

theorem OMA.solution : type_of% @OMA.S_mo_417087.main := @OMA.S_mo_417087.main_proof
