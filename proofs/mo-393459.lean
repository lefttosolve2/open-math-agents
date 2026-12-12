import OMAStatements.S_mo_393459
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Proof of MO-393459: Characterizations of metric trees

Complete proof of `OMA.S_mo_393459.main` establishing the equivalence of:
- `UniqueArc X`
- `NoEmbeddedCircle X`
- `ZeroSlimTriangles X`
- `IsZeroHyperbolic X`
for every geodesic metric space `X`, together with `IsZeroHyperbolic X → HasTripodCenters X`
and `IsZeroHyperbolic X → ClosedBallInterIsBall X`.
-/

namespace OMA.P_mo_393459

open OMA.S_mo_393459

section GeodesicHelpers

private lemma geodesic_dist_left {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment x y γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (dist x y)) :
    dist x (γ t) = t := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨le_rfl, dist_nonneg⟩
  rw [← hγ.1, hγ.2.2 0 h0 t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]

private lemma geodesic_dist_right {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment x y γ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (dist x y)) :
    dist (γ t) y = dist x y - t := by
  have h1 : dist x y ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨dist_nonneg, le_rfl⟩
  calc dist (γ t) y = dist (γ t) (γ (dist x y)) := by rw [hγ.2.1]
    _ = |t - dist x y| := hγ.2.2 t ht (dist x y) h1
    _ = dist x y - t := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]

private lemma geodesic_continuousOn {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment x y γ) : ContinuousOn γ (Set.Icc (0 : ℝ) (dist x y)) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε, hε, fun s hs hst => ?_⟩
  rw [hγ.2.2 s hs t ht]
  simpa [Real.dist_eq] using hst

private lemma geodesic_reverse {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment x y γ) :
    IsGeodesicSegment y x (fun t => γ (dist x y - t)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hγ.2.1]
  · simp [dist_comm, hγ.1]
  · intro s hs t ht
    have hs' : dist x y - s ∈ Set.Icc (0 : ℝ) (dist x y) := by
      rw [dist_comm] at hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht' : dist x y - t ∈ Set.Icc (0 : ℝ) (dist x y) := by
      rw [dist_comm] at ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [hγ.2.2 _ hs' _ ht']
    have : (dist x y - s) - (dist x y - t) = -(s - t) := by ring
    rw [this, abs_neg]

private lemma geodesic_subArc {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment x y γ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ dist x y) :
    IsArc (γ a) (γ b) (fun t : Set.Icc (0 : ℝ) 1 => γ (a + t.1 * (b - a))) := by
  have hmem : ∀ t : Set.Icc (0 : ℝ) 1, a + t.1 * (b - a) ∈ Set.Icc (0 : ℝ) (dist x y) := by
    intro t
    have h1 : 0 ≤ t.1 * (b - a) := mul_nonneg t.2.1 (sub_nonneg.mpr hab.le)
    have h2 : t.1 * (b - a) ≤ b - a := by nlinarith [t.2.2, hab]
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : Continuous (fun t : Set.Icc (0 : ℝ) 1 => a + t.1 * (b - a)) :=
      continuous_const.add ((continuous_subtype_val).mul continuous_const)
    exact (geodesic_continuousOn hγ).comp_continuous hlin hmem
  · intro t₁ t₂ heq
    dsimp only at heq
    have hd : dist (γ (a + t₁.1 * (b - a))) (γ (a + t₂.1 * (b - a))) = 0 := by
      rw [heq, dist_self]
    rw [hγ.2.2 _ (hmem t₁) _ (hmem t₂)] at hd
    have hsub : (a + t₁.1 * (b - a)) - (a + t₂.1 * (b - a)) = 0 := abs_eq_zero.mp hd
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hval : t₁.1 = t₂.1 := by
      have : (t₁.1 - t₂.1) * (b - a) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hba)
    exact Subtype.ext hval
  · simp
  · simp

private lemma geodesic_subArc_range {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hab : a < b) :
    Set.range (fun t : Set.Icc (0 : ℝ) 1 => γ (a + t.1 * (b - a))) =
      γ '' Set.Icc a b := by
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨⟨t, ht0, ht1⟩, rfl⟩
    exact ⟨a + t * (b - a), ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
    have hba : 0 < b - a := sub_pos.mpr hab
    refine ⟨⟨(s - a) / (b - a), div_nonneg (sub_nonneg.mpr hsa) hba.le,
      (div_le_one hba).mpr (by linarith)⟩, ?_⟩
    simp only
    rw [div_mul_cancel₀ _ hba.ne', add_sub_cancel]

end GeodesicHelpers

section ZeroHyperbolicImpliesOthers

private lemma isZeroHyperbolic_hasTripodCenters {X : Type*} [MetricSpace X]
    (hgeo : IsGeodesicSpace X) (hhyp : IsZeroHyperbolic X) :
    HasTripodCenters X := by
  intro x y z
  obtain ⟨γ, hγ⟩ := hgeo x y
  let r₁ : ℝ := (dist x y + dist x z - dist y z) / 2
  have hr₁_ge : 0 ≤ r₁ := by
    have := dist_triangle_left y z x
    dsimp only [r₁]
    linarith [dist_comm y x, dist_comm z x, dist_comm y z]
  have hr₁_le : r₁ ≤ dist x y := by
    have := dist_triangle x y z
    dsimp only [r₁]
    linarith [dist_comm y z]
  let c : X := γ r₁
  have hxc : dist x c = r₁ := geodesic_dist_left hγ ⟨hr₁_ge, hr₁_le⟩
  have hcy : dist c y = dist x y - r₁ := geodesic_dist_right hγ ⟨hr₁_ge, hr₁_le⟩
  have h4 := hhyp x y z c
  have hzc_le : dist z c ≤ (dist x z + dist y z - dist x y) / 2 := by
    have hmax : max (dist x z + dist y c) (dist x c + dist y z) =
        (dist x y + dist x z + dist y z) / 2 := by
      have h1 : dist x z + dist y c = (dist x y + dist x z + dist y z) / 2 := by
        rw [dist_comm y c, hcy]; dsimp only [r₁]; ring
      have h2 : dist x c + dist y z = (dist x y + dist x z + dist y z) / 2 := by
        rw [hxc]; dsimp only [r₁]; ring
      rw [h1, h2, max_self]
    rw [hmax] at h4
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · linarith
  · have htri : dist y z ≤ dist y c + dist c z := dist_triangle y c z
    rw [dist_comm y c, dist_comm c z] at htri ⊢
    dsimp only [r₁] at hcy
    linarith
  · have htri : dist z x ≤ dist z c + dist c x := dist_triangle z c x
    rw [dist_comm z x, dist_comm c x] at htri ⊢
    dsimp only [r₁] at hxc
    linarith

private lemma isZeroHyperbolic_closedBallInterIsBall {X : Type*} [MetricSpace X]
    (hgeo : IsGeodesicSpace X) (hhyp : IsZeroHyperbolic X) :
    ClosedBallInterIsBall X := by
  intro x y r₁ r₂ hr₁ hr₂ ⟨w, hw₁, hw₂⟩
  rw [Metric.mem_closedBall] at hw₁ hw₂
  have hxy_le : dist x y ≤ r₁ + r₂ := by
    calc dist x y ≤ dist x w + dist w y := dist_triangle x w y
      _ = dist w x + dist w y := by rw [dist_comm x w, dist_comm w y]
      _ ≤ r₁ + r₂ := add_le_add hw₁ hw₂
  by_cases h1 : r₁ + dist x y ≤ r₂
  · refine ⟨x, r₁, hr₁, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, and_iff_left_iff_imp]
    intro hz
    have htri := dist_triangle z x y
    linarith
  · by_cases h2 : r₂ + dist x y ≤ r₁
    · refine ⟨y, r₂, hr₂, ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Metric.mem_closedBall, and_iff_right_iff_imp]
      intro hz
      have htri := dist_triangle z y x
      rw [dist_comm y x] at htri
      linarith
    · push Not at h1 h2
      obtain ⟨γ, hγ⟩ := hgeo x y
      let t : ℝ := (dist x y + r₁ - r₂) / 2
      let R : ℝ := (r₁ + r₂ - dist x y) / 2
      have ht_mem : t ∈ Set.Icc (0 : ℝ) (dist x y) := by dsimp only [t]; exact ⟨by linarith, by linarith⟩
      have hR : 0 ≤ R := by dsimp only [R]; linarith
      let m : X := γ t
      have hxm : dist x m = t := geodesic_dist_left hγ ht_mem
      have hmy : dist m y = dist x y - t := geodesic_dist_right hγ ht_mem
      refine ⟨m, R, hR, ?_⟩
      ext z
      simp only [Set.mem_inter_iff, Metric.mem_closedBall]
      constructor
      · rintro ⟨hz₁, hz₂⟩
        have h4 := hhyp m z x y
        rw [dist_comm m x, hxm, dist_comm z y, dist_comm z x, dist_comm m z] at h4
        have hle1 : t + dist y z ≤ dist x y + R := by
          rw [dist_comm y z]; dsimp only [t, R]; linarith
        have hle2 : dist m y + dist x z ≤ dist x y + R := by
          rw [dist_comm x z]; dsimp only [t, R] at hmy ⊢; linarith
        have hmax : max (t + dist y z) (dist m y + dist x z) ≤ dist x y + R := max_le hle1 hle2
        linarith
      · intro hzm
        constructor
        · have htri := dist_triangle z m x
          rw [dist_comm m x, hxm] at htri
          dsimp only [t, R] at htri hzm ⊢
          linarith
        · have htri := dist_triangle z m y
          rw [hmy] at htri
          dsimp only [t, R] at htri hzm ⊢
          linarith

private lemma isZeroHyperbolic_path_hits_midpoint {X : Type*} [MetricSpace X]
    (hhyp : IsZeroHyperbolic X) {x y m : X}
    (hxm : 0 < dist x m) (hsum : dist x m + dist m y = dist x y)
    {α : Set.Icc (0 : ℝ) 1 → X} (hα : Continuous α)
    (hα0 : α ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = x)
    (hα1 : α ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = y) :
    ∃ t : Set.Icc (0 : ℝ) 1, α t = m := by
  by_contra hmiss
  push Not at hmiss
  let C : Set X := {w : X | dist x m + dist m w = dist x w}
  let A : Set (Set.Icc (0 : ℝ) 1) := α ⁻¹' C
  let B : Set (Set.Icc (0 : ℝ) 1) := α ⁻¹' (Cᶜ)
  have hC_closed : IsClosed C :=
    isClosed_eq (continuous_const.add (continuous_const.dist continuous_id))
      (continuous_const.dist continuous_id)
  have hA_closed : IsClosed A := hC_closed.preimage hα
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hne : α t ≠ m := hmiss t
    have hpos : 0 < dist m (α t) := dist_pos.mpr hne.symm
    have hball_pre : α ⁻¹' Metric.ball (α t) (dist m (α t) / 2) ∈ nhds t :=
      hα.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (α t) (half_pos hpos))
    filter_upwards [hball_pre] with s hs
    rw [Set.mem_preimage, Metric.mem_ball] at hs
    change dist x m + dist m (α s) = dist x (α s)
    have ht_eq : dist x m + dist m (α t) = dist x (α t) := ht
    have h4 := hhyp x (α t) m (α s)
    have hcase1 : ¬ (dist x (α t) + dist m (α s) ≤ dist x m + dist (α t) (α s)) := by
      intro hle
      have htri : dist m (α t) ≤ dist m (α s) + dist (α s) (α t) := dist_triangle m (α s) (α t)
      rw [dist_comm (α t) (α s)] at hle
      linarith
    have hbranch : dist x (α t) + dist m (α s) ≤ dist x (α s) + dist (α t) m := by
      rcases le_max_iff.mp h4 with h1 | h2
      · exact absurd h1 hcase1
      · exact h2
    rw [dist_comm (α t) m] at hbranch
    have htri : dist x (α s) ≤ dist x m + dist m (α s) := dist_triangle x m (α s)
    linarith
  have hB_open : IsOpen B := hA_closed.isOpen_compl
  have hconn : IsPreconnected (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
    have hIcc : IsConnected (Set.Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
    have hpre : IsPreconnected (Set.Icc (0 : ℝ) 1) := hIcc.isPreconnected
    exact isPreconnected_iff_preconnectedSpace.mp hpre |>.isPreconnected_univ
  have hcov : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ⊆ A ∪ B := fun t _ => by
    by_cases ht : α t ∈ C
    · exact Or.inl ht
    · exact Or.inr ht
  have hneA : (Set.univ ∩ A).Nonempty := by
    refine ⟨⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _, ?_⟩
    change dist x m + dist m (α ⟨1, _⟩) = dist x (α ⟨1, _⟩)
    rw [hα1, hsum]
  have hneB : (Set.univ ∩ B).Nonempty := by
    refine ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _, ?_⟩
    change ¬ (dist x m + dist m (α ⟨0, _⟩) = dist x (α ⟨0, _⟩))
    rw [hα0, dist_self, dist_comm m x]
    linarith
  obtain ⟨t, _, htA, htB⟩ := hconn A B hA_open hB_open hcov hneA hneB
  exact htB htA

private lemma isZeroHyperbolic_noEmbeddedCircle {X : Type*} [MetricSpace X]
    (hgeo : IsGeodesicSpace X) (hhyp : IsZeroHyperbolic X) :
    NoEmbeddedCircle X := by
  rintro ⟨f, hf_cont, hf_inj⟩
  let p₀ : UnitCircle := ⟨(1, 0), by norm_num⟩
  let p₁ : UnitCircle := ⟨(-1, 0), by norm_num⟩
  have hp_ne : p₀ ≠ p₁ := by
    intro h
    have := congr_arg (fun p : UnitCircle => p.1.1) h
    norm_num [p₀, p₁] at this
  let x : X := f p₀
  let y : X := f p₁
  have hxy_ne : x ≠ y := fun h => hp_ne (hf_inj h)
  have hxy_pos : 0 < dist x y := dist_pos.mpr hxy_ne
  obtain ⟨γ, hγ⟩ := hgeo x y
  let m : X := γ (dist x y / 2)
  have hmid_mem : dist x y / 2 ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨by linarith, by linarith⟩
  have hxm : dist x m = dist x y / 2 := geodesic_dist_left hγ hmid_mem
  have hmy : dist m y = dist x y / 2 := by
    rw [geodesic_dist_right hγ hmid_mem]; ring
  have hxm_pos : 0 < dist x m := by linarith
  have hmy_pos : 0 < dist m y := by linarith
  have hsum : dist x m + dist m y = dist x y := by linarith
  have hdenom_pos : ∀ t : ℝ, 0 < (1 - t) ^ 2 + t ^ 2 := fun t => by
    have : (1 - t) ^ 2 + t ^ 2 = 2 * (t - 1 / 2) ^ 2 + 1 / 2 := by ring
    nlinarith [sq_nonneg (t - 1 / 2)]
  let upper : Set.Icc (0 : ℝ) 1 → UnitCircle := fun t =>
    ⟨(((1 - t.1) ^ 2 - t.1 ^ 2) / ((1 - t.1) ^ 2 + t.1 ^ 2),
      (2 * t.1 * (1 - t.1)) / ((1 - t.1) ^ 2 + t.1 ^ 2)), by
      have hd : (1 - t.1) ^ 2 + t.1 ^ 2 ≠ 0 := (hdenom_pos t.1).ne'
      field_simp [hd]
      ring⟩
  let lower : Set.Icc (0 : ℝ) 1 → UnitCircle := fun t =>
    ⟨(((1 - t.1) ^ 2 - t.1 ^ 2) / ((1 - t.1) ^ 2 + t.1 ^ 2),
      -(2 * t.1 * (1 - t.1)) / ((1 - t.1) ^ 2 + t.1 ^ 2)), by
      have hd : (1 - t.1) ^ 2 + t.1 ^ 2 ≠ 0 := (hdenom_pos t.1).ne'
      field_simp [hd]
      ring⟩
  have hupper_cont : Continuous upper := by
    refine Continuous.subtype_mk ?_ _
    have hd_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (1 - t.1) ^ 2 + t.1 ^ 2) :=
      ((continuous_const.sub continuous_subtype_val).pow 2).add (continuous_subtype_val.pow 2)
    have h1 : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        ((1 - t.1) ^ 2 - t.1 ^ 2) / ((1 - t.1) ^ 2 + t.1 ^ 2)) :=
      (((continuous_const.sub continuous_subtype_val).pow 2).sub
        (continuous_subtype_val.pow 2)).div hd_cont (fun t => (hdenom_pos t.1).ne')
    have h2 : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        (2 * t.1 * (1 - t.1)) / ((1 - t.1) ^ 2 + t.1 ^ 2)) :=
      ((continuous_const.mul continuous_subtype_val).mul
        (continuous_const.sub continuous_subtype_val)).div hd_cont (fun t => (hdenom_pos t.1).ne')
    exact h1.prodMk h2
  have hlower_cont : Continuous lower := by
    refine Continuous.subtype_mk ?_ _
    have hd_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (1 - t.1) ^ 2 + t.1 ^ 2) :=
      ((continuous_const.sub continuous_subtype_val).pow 2).add (continuous_subtype_val.pow 2)
    have h1 : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        ((1 - t.1) ^ 2 - t.1 ^ 2) / ((1 - t.1) ^ 2 + t.1 ^ 2)) :=
      (((continuous_const.sub continuous_subtype_val).pow 2).sub
        (continuous_subtype_val.pow 2)).div hd_cont (fun t => (hdenom_pos t.1).ne')
    have h2 : Continuous (fun t : Set.Icc (0 : ℝ) 1 =>
        -(2 * t.1 * (1 - t.1)) / ((1 - t.1) ^ 2 + t.1 ^ 2)) :=
      (((continuous_const.mul continuous_subtype_val).mul
        (continuous_const.sub continuous_subtype_val)).neg).div hd_cont (fun t => (hdenom_pos t.1).ne')
    exact h1.prodMk h2
  have hup0 : f (upper ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) = x := by
    congr 1; apply Subtype.ext; ext <;> norm_num [upper, p₀]
  have hup1 : f (upper ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) = y := by
    congr 1; apply Subtype.ext; ext <;> norm_num [upper, p₁]
  have hlo0 : f (lower ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) = x := by
    congr 1; apply Subtype.ext; ext <;> norm_num [lower, p₀]
  have hlo1 : f (lower ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) = y := by
    congr 1; apply Subtype.ext; ext <;> norm_num [lower, p₁]
  obtain ⟨t₁, ht₁⟩ := isZeroHyperbolic_path_hits_midpoint hhyp hxm_pos hsum
    (hf_cont.comp hupper_cont) hup0 hup1
  obtain ⟨t₂, ht₂⟩ := isZeroHyperbolic_path_hits_midpoint hhyp hxm_pos hsum
    (hf_cont.comp hlower_cont) hlo0 hlo1
  have ht₁_pos : 0 < t₁.1 := by
    by_contra h0
    have heq : t₁ = ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ :=
      Subtype.ext (le_antisymm (not_lt.mp h0) t₁.2.1)
    rw [heq] at ht₁
    have : x = m := hup0.symm.trans ht₁
    rw [this, dist_self] at hxm_pos
    exact lt_irrefl 0 hxm_pos
  have ht₁_lt : t₁.1 < 1 := by
    by_contra h1
    have heq : t₁ = ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ :=
      Subtype.ext (le_antisymm t₁.2.2 (not_lt.mp h1))
    rw [heq] at ht₁
    have : y = m := hup1.symm.trans ht₁
    rw [this, dist_self] at hmy_pos
    exact lt_irrefl 0 hmy_pos
  have hpt_eq : upper t₁ = lower t₂ := hf_inj (ht₁.trans ht₂.symm)
  have hy_eq := congr_arg (fun p : UnitCircle => p.1.2) hpt_eq
  dsimp only [upper, lower] at hy_eq
  have hpos_y : 0 < (2 * t₁.1 * (1 - t₁.1)) / ((1 - t₁.1) ^ 2 + t₁.1 ^ 2) :=
    div_pos (by nlinarith) (hdenom_pos t₁.1)
  have hnonpos_y : -(2 * t₂.1 * (1 - t₂.1)) / ((1 - t₂.1) ^ 2 + t₂.1 ^ 2) ≤ 0 := by
    have hnum : -(2 * t₂.1 * (1 - t₂.1)) ≤ 0 := by nlinarith [t₂.2.1, t₂.2.2]
    exact div_nonpos_of_nonpos_of_nonneg hnum (hdenom_pos t₂.1).le
  linarith

end ZeroHyperbolicImpliesOthers

section NoEmbeddedCircleImpliesUniqueArc

private lemma noEmbeddedCircle_uniqueArc {X : Type*} [MetricSpace X]
    (hnc : NoEmbeddedCircle X) : UniqueArc X := by
  intro x y _ α β hα hβ
  have hsub : ∀ {α' β' : Set.Icc (0 : ℝ) 1 → X},
      IsArc x y α' → IsArc x y β' → Set.range α' ⊆ Set.range β' := by
    intro α' β' hα' hβ'
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨z, ⟨t₀, rfl⟩, hz_not⟩ := hnot
    have hrange_closed : IsClosed (Set.range β') :=
      (isCompact_range hβ'.1).isClosed
    let S : Set ℝ := {t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, α' ⟨t, ht⟩ ∈ Set.range β'}
    have hS_closed : IsClosed S := by
      have hsub_closed : IsClosed (α' ⁻¹' Set.range β') := hrange_closed.preimage hα'.1
      have hS_eq : S = Subtype.val '' (α' ⁻¹' Set.range β') := by
        ext t
        simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Subtype.exists]
        constructor
        · rintro ⟨ht, hmem⟩; exact ⟨t, ht, hmem, rfl⟩
        · rintro ⟨s, hs, hmem, rfl⟩; exact ⟨hs, hmem⟩
      rw [hS_eq]
      have hcomp : IsCompact (α' ⁻¹' Set.range β') :=
        (isCompact_univ : IsCompact (Set.univ : Set (Set.Icc (0 : ℝ) 1))).of_isClosed_subset
          hsub_closed (Set.subset_univ _)
      exact (hcomp.image continuous_subtype_val).isClosed
    have h0S : (0 : ℝ) ∈ S :=
      ⟨Set.left_mem_Icc.mpr zero_le_one, ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩,
        hβ'.2.2.1.trans hα'.2.2.1.symm⟩⟩
    have h1S : (1 : ℝ) ∈ S :=
      ⟨Set.right_mem_Icc.mpr zero_le_one, ⟨⟨1, Set.right_mem_Icc.mpr zero_le_one⟩,
        hβ'.2.2.2.trans hα'.2.2.2.symm⟩⟩
    have ht0_notS : t₀.1 ∉ S := fun ⟨_, hmem⟩ => hz_not hmem
    let S_left : Set ℝ := S ∩ Set.Icc (0 : ℝ) t₀.1
    let S_right : Set ℝ := S ∩ Set.Icc t₀.1 1
    have hSL_closed : IsClosed S_left := hS_closed.inter isClosed_Icc
    have hSR_closed : IsClosed S_right := hS_closed.inter isClosed_Icc
    have hSL_ne : S_left.Nonempty := ⟨0, h0S, le_rfl, t₀.2.1⟩
    have hSR_ne : S_right.Nonempty := ⟨1, h1S, t₀.2.2, le_rfl⟩
    have hSL_bdd : BddAbove S_left := ⟨t₀.1, fun _ h => h.2.2⟩
    have hSR_bdd : BddBelow S_right := ⟨t₀.1, fun _ h => h.2.1⟩
    let a : ℝ := sSup S_left
    let b : ℝ := sInf S_right
    have ha_mem : a ∈ S_left := hSL_closed.csSup_mem hSL_ne hSL_bdd
    have hb_mem : b ∈ S_right := hSR_closed.csInf_mem hSR_ne hSR_bdd
    have ha_lt : a < t₀.1 := lt_of_le_of_ne ha_mem.2.2 (fun h => ht0_notS (h ▸ ha_mem.1))
    have ht0_lt : t₀.1 < b := lt_of_le_of_ne hb_mem.2.1 (fun h => ht0_notS (h.symm ▸ hb_mem.1))
    have hab : a < b := lt_trans ha_lt ht0_lt
    have hopen_miss : ∀ t ∈ Set.Ioo a b, t ∉ S := by
      intro t ⟨hat, htb⟩ htS
      by_cases hle : t ≤ t₀.1
      · have : t ∈ S_left := ⟨htS, le_trans ha_mem.2.1 hat.le, hle⟩
        exact not_lt_of_ge (le_csSup hSL_bdd this) hat
      · push Not at hle
        have : t ∈ S_right := ⟨htS, hle.le, le_trans htb.le hb_mem.2.2⟩
        exact not_lt_of_ge (csInf_le hSR_bdd this) htb
    obtain ⟨ha_Icc, u, hu⟩ := ha_mem.1
    obtain ⟨hb_Icc, v, hv⟩ := hb_mem.1
    have huv : u ≠ v := by
      intro heq
      have hα_eq : α' ⟨a, ha_Icc⟩ = α' ⟨b, hb_Icc⟩ := by rw [← hu, ← hv, heq]
      have := congr_arg Subtype.val (hα'.2.1 hα_eq)
      linarith
    have hp1_mem : ∀ p : UnitCircle, p.1.1 ∈ Set.Icc (-1 : ℝ) 1 := by
      intro p
      have hsq : p.1.1 ^ 2 ≤ 1 := by nlinarith [p.2, sq_nonneg p.1.2]
      exact ⟨by nlinarith, by nlinarith⟩
    let topMap : UnitCircle → X := fun p =>
      α' ⟨a + ((p.1.1 + 1) / 2) * (b - a), by
        have hp := hp1_mem p
        have hs0 : 0 ≤ (p.1.1 + 1) / 2 := by linarith [hp.1]
        have hs1 : (p.1.1 + 1) / 2 ≤ 1 := by linarith [hp.2]
        exact ⟨by nlinarith [ha_Icc.1], by nlinarith [hb_Icc.2]⟩⟩
    let botMap : UnitCircle → X := fun p =>
      β' ⟨u.1 + ((p.1.1 + 1) / 2) * (v.1 - u.1), by
        have hp := hp1_mem p
        have hs0 : 0 ≤ (p.1.1 + 1) / 2 := by linarith [hp.1]
        have hs1 : (p.1.1 + 1) / 2 ≤ 1 := by linarith [hp.2]
        have hlin : u.1 + ((p.1.1 + 1) / 2) * (v.1 - u.1) =
            (1 - (p.1.1 + 1) / 2) * u.1 + ((p.1.1 + 1) / 2) * v.1 := by ring
        rw [hlin]
        exact ⟨by nlinarith [u.2.1, v.2.1], by nlinarith [u.2.2, v.2.2]⟩⟩
    have htop_cont : Continuous topMap := by
      refine hα'.1.comp (Continuous.subtype_mk ?_ _)
      exact continuous_const.add
        ((((continuous_fst.comp continuous_subtype_val).add continuous_const).div_const 2).mul
          continuous_const)
    have hbot_cont : Continuous botMap := by
      refine hβ'.1.comp (Continuous.subtype_mk ?_ _)
      exact continuous_const.add
        ((((continuous_fst.comp continuous_subtype_val).add continuous_const).div_const 2).mul
          continuous_const)
    have hagree : ∀ p : UnitCircle, p.1.2 = 0 → topMap p = botMap p := by
      intro p hp2
      have hsq : p.1.1 ^ 2 = 1 := by nlinarith [p.2, hp2]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · have h1' : topMap p = α' ⟨b, hb_Icc⟩ := by
          dsimp only [topMap]; congr 1; apply Subtype.ext; simp [h1]
        have h2' : botMap p = β' v := by
          dsimp only [botMap]; congr 1; apply Subtype.ext; simp [h1]
        rw [h1', h2', hv]
      · have h1' : topMap p = α' ⟨a, ha_Icc⟩ := by
          dsimp only [topMap]; congr 1; apply Subtype.ext; simp [hm1]
        have h2' : botMap p = β' u := by
          dsimp only [botMap]; congr 1; apply Subtype.ext; simp [hm1]
        rw [h1', h2', hu]
    let f : UnitCircle → X := fun p => if 0 ≤ p.1.2 then topMap p else botMap p
    have hf_cont : Continuous f := by
      rw [← continuousOn_univ]
      let Upos : Set UnitCircle := {p | 0 ≤ p.1.2}
      let Uneg : Set UnitCircle := {p | p.1.2 ≤ 0}
      have hUpos_cl : IsClosed Upos :=
        isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)
      have hUneg_cl : IsClosed Uneg :=
        isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const
      have hcov : (Set.univ : Set UnitCircle) = Upos ∪ Uneg := by
        ext p; simp only [Set.mem_univ, Set.mem_union, true_iff, Upos, Uneg, Set.mem_ofPred_eq]
        exact le_total 0 p.1.2
      rw [hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ hUpos_cl hUneg_cl
      · exact htop_cont.continuousOn.congr (fun p hp => if_pos hp)
      · refine hbot_cont.continuousOn.congr fun p hp => ?_
        by_cases h0 : 0 ≤ p.1.2
        · have hp2 : p.1.2 = 0 := le_antisymm hp h0
          simp [f, h0, hagree p hp2]
        · simp [f, h0]
    have hf_inj : Function.Injective f := by
      intro p q hpq
      by_cases hp : 0 ≤ p.1.2 <;> by_cases hq : 0 ≤ q.1.2
      · simp only [f, hp, hq, ↓reduceIte] at hpq
        have harg := congr_arg Subtype.val (hα'.2.1 hpq)
        have hx : p.1.1 = q.1.1 := by nlinarith [hab]
        have hy_sq : p.1.2 ^ 2 = q.1.2 ^ 2 := by have hp' := p.2; have hq' := q.2; rw [hx] at hp'; linarith
        have hy : p.1.2 = q.1.2 := by nlinarith
        exact Subtype.ext (Prod.ext hx hy)
      · simp only [f, hp, hq, ↓reduceIte] at hpq
        have htop_in_beta : topMap p ∈ Set.range β' := ⟨_, hpq.symm⟩
        by_cases hp2 : p.1.2 = 0
        · rw [hagree p hp2] at hpq
          have harg := congr_arg Subtype.val (hβ'.2.1 hpq)
          have hvu : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr (fun h => huv (Subtype.ext h.symm))
          have hx : p.1.1 = q.1.1 := by
            have : ((p.1.1 - q.1.1) / 2) * (v.1 - u.1) = 0 := by linarith
            linarith [(mul_eq_zero.mp this).resolve_right hvu]
          have hy_sq : q.1.2 ^ 2 = 0 := by have hp' := p.2; have hq' := q.2; rw [hx, hp2] at hp'; linarith
          have hq2 : q.1.2 = 0 := sq_eq_zero_iff.mp hy_sq
          linarith [not_le.mp hq]
        · have hp2_pos : 0 < p.1.2 := lt_of_le_of_ne hp (Ne.symm hp2)
          have hp1_lt : p.1.1 ^ 2 < 1 := by nlinarith [p.2, hp2_pos]
          have hp1_lo : -1 < p.1.1 := by nlinarith
          have hp1_hi : p.1.1 < 1 := by nlinarith
          have harg_mem : a + ((p.1.1 + 1) / 2) * (b - a) ∈ Set.Ioo a b :=
            ⟨by nlinarith, by nlinarith⟩
          exact absurd ⟨_, htop_in_beta⟩ (hopen_miss _ harg_mem)
      · simp only [f, hp, hq, ↓reduceIte] at hpq
        have htop_in_beta : topMap q ∈ Set.range β' := ⟨_, hpq⟩
        by_cases hq2 : q.1.2 = 0
        · rw [hagree q hq2] at hpq
          have harg := congr_arg Subtype.val (hβ'.2.1 hpq)
          have hvu : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr (fun h => huv (Subtype.ext h.symm))
          have hx : p.1.1 = q.1.1 := by
            have : ((p.1.1 - q.1.1) / 2) * (v.1 - u.1) = 0 := by linarith
            linarith [(mul_eq_zero.mp this).resolve_right hvu]
          have hy_sq : p.1.2 ^ 2 = 0 := by have hp' := p.2; have hq' := q.2; rw [← hx, hq2] at hq'; linarith
          have hp2 : p.1.2 = 0 := sq_eq_zero_iff.mp hy_sq
          linarith [not_le.mp hp]
        · have hq2_pos : 0 < q.1.2 := lt_of_le_of_ne hq (Ne.symm hq2)
          have hq1_lt : q.1.1 ^ 2 < 1 := by nlinarith [q.2, hq2_pos]
          have hq1_lo : -1 < q.1.1 := by nlinarith
          have hq1_hi : q.1.1 < 1 := by nlinarith
          have harg_mem : a + ((q.1.1 + 1) / 2) * (b - a) ∈ Set.Ioo a b :=
            ⟨by nlinarith, by nlinarith⟩
          exact absurd ⟨_, htop_in_beta⟩ (hopen_miss _ harg_mem)
      · simp only [f, hp, hq, ↓reduceIte] at hpq
        have harg := congr_arg Subtype.val (hβ'.2.1 hpq)
        have hvu : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr (fun h => huv (Subtype.ext h.symm))
        have hx : p.1.1 = q.1.1 := by
          have : ((p.1.1 - q.1.1) / 2) * (v.1 - u.1) = 0 := by linarith
          linarith [(mul_eq_zero.mp this).resolve_right hvu]
        have hy_sq : p.1.2 ^ 2 = q.1.2 ^ 2 := by have hp' := p.2; have hq' := q.2; rw [hx] at hp'; linarith
        have hy : p.1.2 = q.1.2 := by nlinarith [not_le.mp hp, not_le.mp hq]
        exact Subtype.ext (Prod.ext hx hy)
    exact hnc ⟨f, hf_cont, hf_inj⟩
  exact Set.Subset.antisymm (hsub hα hβ) (hsub hβ hα)

end NoEmbeddedCircleImpliesUniqueArc

section UniqueArcImpliesZeroSlim

private lemma uniqueArc_zeroSlim {X : Type*} [MetricSpace X]
    (hua : UniqueArc X) : ZeroSlimTriangles X := by
  intro x y z γxy γyz γzx hxy hyz hzx t ht
  by_cases hxy_eq : x = y
  · subst hxy_eq
    have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
    subst ht0
    right
    exact ⟨dist z x, ⟨dist_nonneg, le_rfl⟩, hxy.1.trans hzx.2.1.symm⟩
  · have hdxy_pos : 0 < dist x y := dist_pos.mpr hxy_eq
    let αxy : Set.Icc (0 : ℝ) 1 → X := fun u => γxy (0 + u.1 * (dist x y - 0))
    have hαxy : IsArc x y αxy := by
      have h := geodesic_subArc hxy le_rfl hdxy_pos le_rfl
      simpa only [hxy.1, hxy.2.1] using h
    have hαxy_range : Set.range αxy = γxy '' Set.Icc 0 (dist x y) :=
      geodesic_subArc_range hdxy_pos
    let γxz : ℝ → X := fun s => γzx (dist z x - s)
    have hxz : IsGeodesicSegment x z γxz := geodesic_reverse hzx
    let γzy : ℝ → X := fun s => γyz (dist y z - s)
    have hzy : IsGeodesicSegment z y γzy := geodesic_reverse hyz
    have himg_xz : γxz '' Set.Icc 0 (dist x z) = γzx '' Set.Icc 0 (dist z x) := by
      ext w
      simp only [Set.mem_image, Set.mem_Icc, γxz]
      constructor
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        rw [dist_comm] at hs1
        exact ⟨dist z x - s, ⟨by linarith, by linarith⟩, rfl⟩
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        refine ⟨dist z x - s, ⟨by linarith, by rw [dist_comm]; linarith⟩, ?_⟩
        simp
    have himg_zy : γzy '' Set.Icc 0 (dist z y) = γyz '' Set.Icc 0 (dist y z) := by
      ext w
      simp only [Set.mem_image, Set.mem_Icc, γzy]
      constructor
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        rw [dist_comm] at hs1
        exact ⟨dist y z - s, ⟨by linarith, by linarith⟩, rfl⟩
      · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
        refine ⟨dist y z - s, ⟨by linarith, by rw [dist_comm]; linarith⟩, ?_⟩
        simp
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) (dist x z) | γxz s ∈ γzy '' Set.Icc 0 (dist z y)}
    have hzy_closed : IsClosed (γzy '' Set.Icc 0 (dist z y)) :=
      (isCompact_Icc.image_of_continuousOn (geodesic_continuousOn hzy)).isClosed
    have hS_closed : IsClosed S := by
      have h1 : IsClosed ((Set.Icc (0 : ℝ) (dist x z)).domRestrict γxz ⁻¹'
          (γzy '' Set.Icc 0 (dist z y))) :=
        hzy_closed.preimage ((continuousOn_iff_continuous_domRestrict).mp (geodesic_continuousOn hxz))
      have hS_eq : S = Subtype.val '' ((Set.Icc (0 : ℝ) (dist x z)).domRestrict γxz ⁻¹'
          (γzy '' Set.Icc 0 (dist z y))) := by
        ext s
        simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Subtype.exists,
          Set.domRestrict_apply]
        constructor
        · rintro ⟨hs, hmem⟩; exact ⟨s, hs, hmem, rfl⟩
        · rintro ⟨u, hu, hmem, rfl⟩; exact ⟨hu, hmem⟩
      rw [hS_eq]
      have hcomp : IsCompact ((Set.Icc (0 : ℝ) (dist x z)).domRestrict γxz ⁻¹'
          (γzy '' Set.Icc 0 (dist z y))) :=
        (isCompact_iff_compactSpace.mp (isCompact_Icc (a := (0 : ℝ)) (b := dist x z)) |> fun _ => isCompact_univ).of_isClosed_subset
          h1 (Set.subset_univ _)
      exact (hcomp.image continuous_subtype_val).isClosed
    have hS_ne : S.Nonempty :=
      ⟨dist x z, ⟨dist_nonneg, le_rfl⟩, ⟨0, ⟨le_rfl, dist_nonneg⟩, hzy.1.trans hxz.2.1.symm⟩⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h => h.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    obtain ⟨ht₁_Icc, t₂, ht₂_Icc, ht₁₂_eq⟩ := ht₁_mem
    have ht₁_min : ∀ s ∈ Set.Icc (0 : ℝ) (dist x z), s < t₁ →
        γxz s ∉ γzy '' Set.Icc 0 (dist z y) := by
      intro s hs hlt hmem
      exact not_lt_of_ge (csInf_le hS_bdd ⟨hs, hmem⟩) hlt
    have hmem_target : γxy t ∈ γyz '' Set.Icc 0 (dist y z) ∪ γzx '' Set.Icc 0 (dist z x) →
        (∃ s ∈ Set.Icc (0 : ℝ) (dist y z), γxy t = γyz s) ∨
        (∃ s ∈ Set.Icc (0 : ℝ) (dist z x), γxy t = γzx s) := by
      rintro (⟨s, hs, heq⟩ | ⟨s, hs, heq⟩)
      · exact Or.inl ⟨s, hs, heq.symm⟩
      · exact Or.inr ⟨s, hs, heq.symm⟩
    apply hmem_target
    rw [← himg_zy, ← himg_xz]
    by_cases ht₁_zero : t₁ = 0
    · have ht₂_lt : t₂ < dist z y := by
        refine lt_of_le_of_ne ht₂_Icc.2 ?_
        intro heq
        have : x = y := by
          rw [← hxz.1, ← ht₁_zero, ← ht₁₂_eq, heq, hzy.2.1]
        exact hxy_eq this
      let β : Set.Icc (0 : ℝ) 1 → X := fun u => γzy (t₂ + u.1 * (dist z y - t₂))
      have hβ : IsArc x y β := by
        have h := geodesic_subArc hzy ht₂_Icc.1 ht₂_lt le_rfl
        have hstart : γzy t₂ = x := by rw [ht₁₂_eq, ht₁_zero, hxz.1]
        simpa [hstart, hzy.2.1] using h
      have hreq := hua x y hxy_eq αxy β hαxy hβ
      have hpt : γxy t ∈ Set.range β := by
        rw [← hreq, hαxy_range]; exact ⟨t, ht, rfl⟩
      rw [geodesic_subArc_range ht₂_lt] at hpt
      obtain ⟨s, hs, hseq⟩ := hpt
      exact Or.inl ⟨s, ⟨le_trans ht₂_Icc.1 hs.1, hs.2⟩, hseq⟩
    · by_cases ht₂_end : t₂ = dist z y
      · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_Icc.1 (Ne.symm ht₁_zero)
        let β : Set.Icc (0 : ℝ) 1 → X := fun u => γxz (0 + u.1 * (t₁ - 0))
        have hβ : IsArc x y β := by
          have h := geodesic_subArc hxz le_rfl ht₁_pos ht₁_Icc.2
          have hend : γxz t₁ = y := by rw [← ht₁₂_eq, ht₂_end, hzy.2.1]
          simpa only [hxz.1, hend] using h
        have hreq := hua x y hxy_eq αxy β hαxy hβ
        have hpt : γxy t ∈ Set.range β := by
          rw [← hreq, hαxy_range]; exact ⟨t, ht, rfl⟩
        rw [geodesic_subArc_range ht₁_pos] at hpt
        obtain ⟨s, hs, hseq⟩ := hpt
        exact Or.inr ⟨s, ⟨hs.1, le_trans hs.2 ht₁_Icc.2⟩, hseq⟩
      · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_Icc.1 (Ne.symm ht₁_zero)
        have ht₂_lt : t₂ < dist z y := lt_of_le_of_ne ht₂_Icc.2 ht₂_end
        let β : Set.Icc (0 : ℝ) 1 → X := fun u =>
          if u.1 ≤ 1 / 2 then γxz (2 * u.1 * t₁)
          else γzy (t₂ + (2 * u.1 - 1) * (dist z y - t₂))
        have hβ_cont : Continuous β := by
          rw [← continuousOn_univ]
          let U₁ : Set (Set.Icc (0 : ℝ) 1) := {u | u.1 ≤ 1 / 2}
          let U₂ : Set (Set.Icc (0 : ℝ) 1) := {u | 1 / 2 ≤ u.1}
          have hU₁ : IsClosed U₁ := isClosed_le continuous_subtype_val continuous_const
          have hU₂ : IsClosed U₂ := isClosed_le continuous_const continuous_subtype_val
          have hcov : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = U₁ ∪ U₂ := by
            ext u; simp only [Set.mem_univ, Set.mem_union, true_iff, U₁, U₂, Set.mem_ofPred_eq]
            exact le_total u.1 (1 / 2)
          rw [hcov]
          refine ContinuousOn.union_of_isClosed ?_ ?_ hU₁ hU₂
          · have h1 : ContinuousOn (fun u : Set.Icc (0 : ℝ) 1 => γxz (2 * u.1 * t₁)) U₁ := by
              refine (geodesic_continuousOn hxz).comp
                ((continuous_const.mul continuous_subtype_val).mul continuous_const).continuousOn ?_
              intro u hu
              have hu' : u.1 ≤ 1 / 2 := hu
              dsimp only
              exact ⟨by nlinarith [u.2.1], by nlinarith [hu', ht₁_Icc.2]⟩
            exact h1.congr (fun u hu => if_pos hu)
          · have h2 : ContinuousOn
                (fun u : Set.Icc (0 : ℝ) 1 => γzy (t₂ + (2 * u.1 - 1) * (dist z y - t₂))) U₂ := by
              refine (geodesic_continuousOn hzy).comp
                (continuous_const.add
                  (((continuous_const.mul continuous_subtype_val).sub continuous_const).mul
                    continuous_const)).continuousOn ?_
              intro u hu
              have hu' : 1 / 2 ≤ u.1 := hu
              dsimp only
              exact ⟨by nlinarith [hu', ht₂_Icc.1, ht₂_lt], by nlinarith [u.2.2, ht₂_lt]⟩
            refine h2.congr fun u hu => ?_
            by_cases hle : u.1 ≤ 1 / 2
            · have heq : u.1 = 1 / 2 := le_antisymm hle hu
              dsimp only [β]
              rw [if_pos hle, heq]
              have h1' : 2 * ((1 : ℝ) / 2) * t₁ = t₁ := by ring
              have h2' : t₂ + (2 * ((1 : ℝ) / 2) - 1) * (dist z y - t₂) = t₂ := by ring
              rw [h1', h2', ← ht₁₂_eq]
            · simp only [β, hle, ↓reduceIte]
        have hβ_inj : Function.Injective β := by
          intro u v huv
          by_cases hu : u.1 ≤ 1 / 2 <;> by_cases hv : v.1 ≤ 1 / 2
          · simp only [β, hu, hv, ↓reduceIte] at huv
            have hd : dist (γxz (2 * u.1 * t₁)) (γxz (2 * v.1 * t₁)) = 0 := by rw [huv, dist_self]
            rw [hxz.2.2 _ ⟨by nlinarith [u.2.1], by nlinarith [hu, ht₁_Icc.2]⟩
              _ ⟨by nlinarith [v.2.1], by nlinarith [hv, ht₁_Icc.2]⟩] at hd
            have h0 := abs_eq_zero.mp hd
            exact Subtype.ext (by nlinarith)
          · simp only [β, hu, hv, ↓reduceIte] at huv
            have hv_gt : 1 / 2 < v.1 := not_le.mp hv
            by_cases hu_eq : u.1 = 1 / 2
            · have h1 : 2 * u.1 * t₁ = t₁ := by rw [hu_eq]; ring
              rw [h1, ← ht₁₂_eq] at huv
              have hd : dist (γzy t₂) (γzy (t₂ + (2 * v.1 - 1) * (dist z y - t₂))) = 0 := by
                rw [huv, dist_self]
              rw [hzy.2.2 _ ht₂_Icc
                _ ⟨by nlinarith [ht₂_Icc.1, ht₂_lt], by nlinarith [v.2.2, ht₂_lt]⟩] at hd
              have h0 := abs_eq_zero.mp hd
              nlinarith
            · have hu_lt : u.1 < 1 / 2 := lt_of_le_of_ne hu hu_eq
              have hs_lt : 2 * u.1 * t₁ < t₁ := by nlinarith
              have hs_mem : 2 * u.1 * t₁ ∈ Set.Icc (0 : ℝ) (dist x z) :=
                ⟨by nlinarith [u.2.1], by nlinarith [ht₁_Icc.2]⟩
              have hmem : γxz (2 * u.1 * t₁) ∈ γzy '' Set.Icc 0 (dist z y) :=
                ⟨t₂ + (2 * v.1 - 1) * (dist z y - t₂),
                  ⟨by nlinarith [ht₂_Icc.1, ht₂_lt], by nlinarith [v.2.2, ht₂_lt]⟩, huv.symm⟩
              exact absurd hmem (ht₁_min _ hs_mem hs_lt)
          · simp only [β, hu, hv, ↓reduceIte] at huv
            have hu_gt : 1 / 2 < u.1 := not_le.mp hu
            by_cases hv_eq : v.1 = 1 / 2
            · have h1 : 2 * v.1 * t₁ = t₁ := by rw [hv_eq]; ring
              rw [h1, ← ht₁₂_eq] at huv
              have hd : dist (γzy (t₂ + (2 * u.1 - 1) * (dist z y - t₂))) (γzy t₂) = 0 := by
                rw [huv, dist_self]
              rw [hzy.2.2 _ ⟨by nlinarith [ht₂_Icc.1, ht₂_lt], by nlinarith [u.2.2, ht₂_lt]⟩
                _ ht₂_Icc] at hd
              have h0 := abs_eq_zero.mp hd
              nlinarith
            · have hv_lt : v.1 < 1 / 2 := lt_of_le_of_ne hv hv_eq
              have hs_lt : 2 * v.1 * t₁ < t₁ := by nlinarith
              have hs_mem : 2 * v.1 * t₁ ∈ Set.Icc (0 : ℝ) (dist x z) :=
                ⟨by nlinarith [v.2.1], by nlinarith [ht₁_Icc.2]⟩
              have hmem : γxz (2 * v.1 * t₁) ∈ γzy '' Set.Icc 0 (dist z y) :=
                ⟨t₂ + (2 * u.1 - 1) * (dist z y - t₂),
                  ⟨by nlinarith [ht₂_Icc.1, ht₂_lt], by nlinarith [u.2.2, ht₂_lt]⟩, huv⟩
              exact absurd hmem (ht₁_min _ hs_mem hs_lt)
          · simp only [β, hu, hv, ↓reduceIte] at huv
            have hu_gt : 1 / 2 < u.1 := not_le.mp hu
            have hv_gt : 1 / 2 < v.1 := not_le.mp hv
            have hd : dist (γzy (t₂ + (2 * u.1 - 1) * (dist z y - t₂)))
                (γzy (t₂ + (2 * v.1 - 1) * (dist z y - t₂))) = 0 := by rw [huv, dist_self]
            rw [hzy.2.2 _ ⟨by nlinarith [ht₂_Icc.1, ht₂_lt], by nlinarith [u.2.2, ht₂_lt]⟩
              _ ⟨by nlinarith [ht₂_Icc.1, ht₂_lt], by nlinarith [v.2.2, ht₂_lt]⟩] at hd
            have h0 := abs_eq_zero.mp hd
            exact Subtype.ext (by nlinarith)
        have hβ : IsArc x y β := by
          refine ⟨hβ_cont, hβ_inj, ?_, ?_⟩
          · simp only [β]
            rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            simp [hxz.1]
          · simp only [β]
            rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
            have : t₂ + (2 * (1 : ℝ) - 1) * (dist z y - t₂) = dist z y := by ring
            rw [this, hzy.2.1]
        have hreq := hua x y hxy_eq αxy β hαxy hβ
        have hpt : γxy t ∈ Set.range β := by
          rw [← hreq, hαxy_range]; exact ⟨t, ht, rfl⟩
        obtain ⟨u, hu_eq⟩ := hpt
        rw [← hu_eq]
        by_cases hu : u.1 ≤ 1 / 2
        · simp only [β, hu, ↓reduceIte]
          exact Or.inr ⟨2 * u.1 * t₁, ⟨by nlinarith [u.2.1], by nlinarith [ht₁_Icc.2]⟩, rfl⟩
        · simp only [β, hu, ↓reduceIte]
          have hu_gt : 1 / 2 < u.1 := not_le.mp hu
          exact Or.inl ⟨t₂ + (2 * u.1 - 1) * (dist z y - t₂),
            ⟨by nlinarith [ht₂_Icc.1, ht₂_lt], by nlinarith [u.2.2, ht₂_lt]⟩, rfl⟩

end UniqueArcImpliesZeroSlim

section ZeroSlimImpliesZeroHyperbolic

private lemma zeroSlim_unique_geodesic_point {X : Type*} [MetricSpace X]
    (hgeo : IsGeodesicSpace X) (hslim : ZeroSlimTriangles X)
    {x y : X} {γ₁ γ₂ : ℝ → X} (h₁ : IsGeodesicSegment x y γ₁) (h₂ : IsGeodesicSegment x y γ₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (dist x y)) : γ₁ t = γ₂ t := by
  obtain ⟨γyy, hyy⟩ := hgeo y y
  have hγ₂_rev : IsGeodesicSegment y x (fun s => γ₂ (dist x y - s)) := geodesic_reverse h₂
  rcases hslim x y y γ₁ γyy (fun s => γ₂ (dist x y - s)) h₁ hyy hγ₂_rev t ht with
    ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩
  · have hs0 : s = 0 := le_antisymm (by simpa using hs.2) hs.1
    rw [hs0, hyy.1] at heq
    have ht_eq : t = dist x y := by
      have := geodesic_dist_left h₁ ht
      rw [heq] at this
      exact this.symm
    rw [ht_eq, h₁.2.1, h₂.2.1]
  · have hs_mem : dist x y - s ∈ Set.Icc (0 : ℝ) (dist x y) := by
      rw [dist_comm] at hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht_eq : t = dist x y - s := by
      have hL := geodesic_dist_left h₁ ht
      have hR := geodesic_dist_left h₂ hs_mem
      rw [heq] at hL
      linarith
    rw [heq, ht_eq]

private lemma zeroSlim_tripod_center {X : Type*} [MetricSpace X]
    (hgeo : IsGeodesicSpace X) (hslim : ZeroSlimTriangles X) (x y z : X) :
    ∃ c : X,
      dist x c + dist c y = dist x y ∧
      dist y c + dist c z = dist y z ∧
      dist z c + dist c x = dist z x := by
  obtain ⟨γxy, hxy⟩ := hgeo x y
  obtain ⟨γyz, hyz⟩ := hgeo y z
  obtain ⟨γzx, hzx⟩ := hgeo z x
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (dist x y) | γxy t ∈ γyz '' Set.Icc 0 (dist y z)}
  let B : Set ℝ := {t ∈ Set.Icc (0 : ℝ) (dist x y) | γxy t ∈ γzx '' Set.Icc 0 (dist z x)}
  have hyz_cl : IsClosed (γyz '' Set.Icc 0 (dist y z)) :=
    (isCompact_Icc.image_of_continuousOn (geodesic_continuousOn hyz)).isClosed
  have hzx_cl : IsClosed (γzx '' Set.Icc 0 (dist z x)) :=
    (isCompact_Icc.image_of_continuousOn (geodesic_continuousOn hzx)).isClosed
  let f : Set.Icc (0 : ℝ) (dist x y) → X := (Set.Icc (0 : ℝ) (dist x y)).domRestrict γxy
  have hf_cont : Continuous f :=
    (continuousOn_iff_continuous_domRestrict).mp (geodesic_continuousOn hxy)
  let A' : Set (Set.Icc (0 : ℝ) (dist x y)) := f ⁻¹' (γyz '' Set.Icc 0 (dist y z))
  let B' : Set (Set.Icc (0 : ℝ) (dist x y)) := f ⁻¹' (γzx '' Set.Icc 0 (dist z x))
  have hA'_cl : IsClosed A' := hyz_cl.preimage hf_cont
  have hB'_cl : IsClosed B' := hzx_cl.preimage hf_cont
  have hcov : (Set.univ : Set (Set.Icc (0 : ℝ) (dist x y))) ⊆ A' ∪ B' := by
    intro t _
    rcases hslim x y z γxy γyz γzx hxy hyz hzx t.1 t.2 with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩
    · exact Or.inl ⟨s, hs, heq.symm⟩
    · exact Or.inr ⟨s, hs, heq.symm⟩
  have hneA' : A'.Nonempty :=
    ⟨⟨dist x y, dist_nonneg, le_rfl⟩, ⟨0, ⟨le_rfl, dist_nonneg⟩, hyz.1.trans hxy.2.1.symm⟩⟩
  have hneB' : B'.Nonempty :=
    ⟨⟨0, le_rfl, dist_nonneg⟩, ⟨dist z x, ⟨dist_nonneg, le_rfl⟩, hzx.2.1.trans hxy.1.symm⟩⟩
  have hinter : (A' ∩ B').Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hA'_open : IsOpen A' := by
      have : A' = B'ᶜ := by
        ext t
        constructor
        · intro htA htB
          exact Set.notMem_empty t (hempty ▸ ⟨htA, htB⟩)
        · intro htB
          rcases hcov (Set.mem_univ t) with h | h
          · exact h
          · exact absurd h htB
      rw [this]
      exact hB'_cl.isOpen_compl
    have hB'_open : IsOpen B' := by
      have : B' = A'ᶜ := by
        ext t
        constructor
        · intro htB htA
          exact Set.notMem_empty t (hempty ▸ ⟨htA, htB⟩)
        · intro htA
          rcases hcov (Set.mem_univ t) with h | h
          · exact absurd h htA
          · exact h
      rw [this]
      exact hA'_cl.isOpen_compl
    have hconn : IsPreconnected (Set.univ : Set (Set.Icc (0 : ℝ) (dist x y))) :=
      (isPreconnected_iff_preconnectedSpace.mp (isConnected_Icc (dist_nonneg (x := x) (y := y))).isPreconnected).isPreconnected_univ
    obtain ⟨t, _, htA, htB⟩ := hconn A' B' hA'_open hB'_open hcov
      (by simpa using hneA') (by simpa using hneB')
    exact Set.notMem_empty t (hempty ▸ ⟨htA, htB⟩)
  obtain ⟨t, ⟨s₁, hs₁, heq₁⟩, ⟨s₂, hs₂, heq₂⟩⟩ := hinter
  refine ⟨γxy t.1, ?_, ?_, ?_⟩
  · rw [geodesic_dist_left hxy t.2, geodesic_dist_right hxy t.2]; ring
  · change γyz s₁ = γxy t.1 at heq₁
    rw [← heq₁, geodesic_dist_left hyz hs₁, geodesic_dist_right hyz hs₁]; ring
  · change γzx s₂ = γxy t.1 at heq₂
    rw [← heq₂, geodesic_dist_left hzx hs₂, geodesic_dist_right hzx hs₂]; ring

private lemma zeroSlim_between_on_geodesic {X : Type*} [MetricSpace X]
    (hgeo : IsGeodesicSpace X) (hslim : ZeroSlimTriangles X)
    {x y p : X} (hp : dist x p + dist p y = dist x y)
    {γ : ℝ → X} (hγ : IsGeodesicSegment x y γ) :
    γ (dist x p) = p := by
  obtain ⟨γ₁, h₁⟩ := hgeo x p
  obtain ⟨γ₂, h₂⟩ := hgeo p y
  let γcat : ℝ → X := fun s => if s ≤ dist x p then γ₁ s else γ₂ (s - dist x p)
  have hcat : IsGeodesicSegment x y γcat := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [γcat, if_pos dist_nonneg, h₁.1]
    · simp only [γcat]
      by_cases h0 : dist x y ≤ dist x p
      · rw [if_pos h0]
        have hpy : dist p y = 0 := by linarith [dist_nonneg (x := p) (y := y)]
        have hp_eq : p = y := dist_eq_zero.mp hpy
        have hxy_eq : dist x y = dist x p := by linarith
        rw [hxy_eq, h₁.2.1, hp_eq]
      · rw [if_neg h0]
        have : dist x y - dist x p = dist p y := by linarith
        rw [this, h₂.2.1]
    · intro s hs t ht
      by_cases hsp : s ≤ dist x p <;> by_cases htp : t ≤ dist x p
      · simp only [γcat, hsp, htp, ↓reduceIte]
        exact h₁.2.2 s ⟨hs.1, hsp⟩ t ⟨ht.1, htp⟩
      · simp only [γcat, hsp, htp, ↓reduceIte]
        have htp' : dist x p < t := not_le.mp htp
        have hs1 : s ∈ Set.Icc (0 : ℝ) (dist x p) := ⟨hs.1, hsp⟩
        have ht2 : t - dist x p ∈ Set.Icc (0 : ℝ) (dist p y) := ⟨by linarith, by linarith [ht.2]⟩
        have hle : dist (γ₁ s) (γ₂ (t - dist x p)) ≤ t - s := by
          calc dist (γ₁ s) (γ₂ (t - dist x p))
              ≤ dist (γ₁ s) p + dist p (γ₂ (t - dist x p)) := dist_triangle _ _ _
            _ = (dist x p - s) + (t - dist x p) := by
                rw [geodesic_dist_right h₁ hs1, geodesic_dist_left h₂ ht2]
            _ = t - s := by ring
        have hge : t - s ≤ dist (γ₁ s) (γ₂ (t - dist x p)) := by
          have htri1 : dist x y ≤ dist x (γ₁ s) + dist (γ₁ s) (γ₂ (t - dist x p)) +
              dist (γ₂ (t - dist x p)) y := by
            have t1 := dist_triangle x (γ₁ s) y
            have t2 := dist_triangle (γ₁ s) (γ₂ (t - dist x p)) y
            linarith
          rw [geodesic_dist_left h₁ hs1, geodesic_dist_right h₂ ht2] at htri1
          linarith
        rw [abs_of_neg (by linarith : s - t < 0)]
        linarith
      · simp only [γcat, hsp, htp, ↓reduceIte]
        have hsp' : dist x p < s := not_le.mp hsp
        have ht1 : t ∈ Set.Icc (0 : ℝ) (dist x p) := ⟨ht.1, htp⟩
        have hs2 : s - dist x p ∈ Set.Icc (0 : ℝ) (dist p y) := ⟨by linarith, by linarith [hs.2]⟩
        have hle : dist (γ₂ (s - dist x p)) (γ₁ t) ≤ s - t := by
          calc dist (γ₂ (s - dist x p)) (γ₁ t)
              ≤ dist (γ₂ (s - dist x p)) p + dist p (γ₁ t) := dist_triangle _ _ _
            _ = (s - dist x p) + (dist x p - t) := by
                rw [dist_comm (γ₂ _) p, geodesic_dist_left h₂ hs2,
                  dist_comm p (γ₁ t), geodesic_dist_right h₁ ht1]
            _ = s - t := by ring
        have hge : s - t ≤ dist (γ₂ (s - dist x p)) (γ₁ t) := by
          have htri1 : dist x y ≤ dist x (γ₁ t) + dist (γ₁ t) (γ₂ (s - dist x p)) +
              dist (γ₂ (s - dist x p)) y := by
            have t1 := dist_triangle x (γ₁ t) y
            have t2 := dist_triangle (γ₁ t) (γ₂ (s - dist x p)) y
            linarith
          rw [geodesic_dist_left h₁ ht1, geodesic_dist_right h₂ hs2,
            dist_comm (γ₁ t) (γ₂ _)] at htri1
          linarith
        rw [abs_of_pos (by linarith : 0 < s - t)]
        linarith
      · simp only [γcat, hsp, htp, ↓reduceIte]
        have hsp' : dist x p < s := not_le.mp hsp
        have htp' : dist x p < t := not_le.mp htp
        rw [h₂.2.2 (s - dist x p) ⟨by linarith, by linarith [hs.2]⟩
          (t - dist x p) ⟨by linarith, by linarith [ht.2]⟩]
        congr 1; ring
  have hmem : dist x p ∈ Set.Icc (0 : ℝ) (dist x y) := ⟨dist_nonneg, by linarith [dist_nonneg (x := p) (y := y)]⟩
  have heq := zeroSlim_unique_geodesic_point hgeo hslim hγ hcat hmem
  simpa [γcat, h₁.2.1] using heq

private lemma zeroSlim_isZeroHyperbolic {X : Type*} [MetricSpace X]
    (hgeo : IsGeodesicSpace X) (hslim : ZeroSlimTriangles X) :
    IsZeroHyperbolic X := by
  intro x y z w
  obtain ⟨c₁, hc₁_xy, hc₁_yz, hc₁_zx⟩ := zeroSlim_tripod_center hgeo hslim x y z
  obtain ⟨c₂, hc₂_zw, hc₂_wx, hc₂_xz⟩ := zeroSlim_tripod_center hgeo hslim z w x
  obtain ⟨γxz, hxz⟩ := hgeo x z
  have hc₁_on : γxz (dist x c₁) = c₁ :=
    zeroSlim_between_on_geodesic hgeo hslim (by linarith [dist_comm z c₁, dist_comm c₁ x, dist_comm z x]) hxz
  have hc₂_on : γxz (dist x c₂) = c₂ :=
    zeroSlim_between_on_geodesic hgeo hslim (by linarith [dist_comm z c₂, dist_comm c₂ x, dist_comm z x]) hxz
  have hc₁_mem : dist x c₁ ∈ Set.Icc (0 : ℝ) (dist x z) :=
    ⟨dist_nonneg, by linarith [dist_nonneg (x := c₁) (y := z), dist_comm z c₁, dist_comm c₁ x, dist_comm z x]⟩
  have hc₂_mem : dist x c₂ ∈ Set.Icc (0 : ℝ) (dist x z) :=
    ⟨dist_nonneg, by linarith [dist_nonneg (x := c₂) (y := z), dist_comm z c₂, dist_comm c₂ x, dist_comm z x]⟩
  have hdc : dist c₁ c₂ = |dist x c₁ - dist x c₂| := by
    calc dist c₁ c₂ = dist (γxz (dist x c₁)) (γxz (dist x c₂)) := by rw [hc₁_on, hc₂_on]
      _ = |dist x c₁ - dist x c₂| := hxz.2.2 _ hc₁_mem _ hc₂_mem
  by_cases hle : dist x c₁ ≤ dist x c₂
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdc
    have hxw : dist x w = dist x c₁ + dist c₁ c₂ + dist c₂ w := by
      linarith [dist_comm w c₂, dist_comm c₂ x, dist_comm w x]
    have hyz : dist y z = dist y c₁ + dist c₁ c₂ + dist c₂ z := by
      have hz1 : dist c₁ z = dist c₁ c₂ + dist c₂ z := by
        linarith [dist_comm z c₁, dist_comm c₁ x, dist_comm z x, dist_comm z c₂, dist_comm c₂ x]
      linarith
    have hge : dist x y + dist z w ≤ dist x w + dist y z := by
      linarith [dist_nonneg (x := c₁) (y := c₂), dist_comm y c₁, dist_comm c₁ y, dist_comm z c₂, dist_comm c₂ z]
    exact le_trans hge (le_max_right _ _)
  · push Not at hle
    rw [abs_of_pos (sub_pos.mpr hle)] at hdc
    -- c₂ is between x and c₁, and c₁ is between c₂ and z
    have hxc₁ : dist x c₂ + dist c₂ c₁ = dist x c₁ := by rw [dist_comm c₂ c₁]; linarith
    have hc₂z : dist c₂ c₁ + dist c₁ z = dist c₂ z := by
      rw [dist_comm c₂ c₁]
      linarith [dist_comm z c₁, dist_comm c₁ x, dist_comm z x, dist_comm z c₂, dist_comm c₂ x]
    have hwc₁ : dist w c₂ + dist c₂ c₁ = dist w c₁ := by
      -- c₂ lies on [w, z] and c₁ lies on [c₂, z], so apply triangle inequality?
      -- Wait: check c₁ on [w, z]: dist w z = dist w c₂ + dist c₂ z = dist w c₂ + dist c₂ c₁ + dist c₁ z
      have htri1 : dist w c₁ ≤ dist w c₂ + dist c₂ c₁ := dist_triangle w c₂ c₁
      have htri2 : dist w z ≤ dist w c₁ + dist c₁ z := dist_triangle w c₁ z
      linarith [dist_comm z w, dist_comm z c₂, dist_comm c₂ w]
    have hc₂y : dist c₂ c₁ + dist c₁ y = dist c₂ y := by
      have htri1 : dist c₂ y ≤ dist c₂ c₁ + dist c₁ y := dist_triangle c₂ c₁ y
      have htri2 : dist x y ≤ dist x c₂ + dist c₂ y := dist_triangle x c₂ y
      linarith
    -- Apply 0-slim to triangle (c₂, y, w) at point c₁ ∈ [c₂, y]
    obtain ⟨γc₂y, hc₂y_g⟩ := hgeo c₂ y
    obtain ⟨γyw, hyw_g⟩ := hgeo y w
    obtain ⟨γwc₂, hwc₂_g⟩ := hgeo w c₂
    have hc₁_on_c₂y : γc₂y (dist c₂ c₁) = c₁ :=
      zeroSlim_between_on_geodesic hgeo hslim hc₂y hc₂y_g
    have hc₁_mem_c₂y : dist c₂ c₁ ∈ Set.Icc (0 : ℝ) (dist c₂ y) :=
      ⟨dist_nonneg, by linarith [dist_nonneg (x := c₁) (y := y)]⟩
    rcases hslim c₂ y w γc₂y γyw γwc₂ hc₂y_g hyw_g hwc₂_g (dist c₂ c₁) hc₁_mem_c₂y with
      ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩
    · rw [hc₁_on_c₂y] at heq
      have hyw : dist y w = dist y c₁ + dist c₁ w := by
        rw [heq, geodesic_dist_left hyw_g hs, geodesic_dist_right hyw_g hs]; ring
      have heq_sum : dist x y + dist z w = dist x z + dist y w := by
        linarith [dist_comm y c₁, dist_comm c₁ y, dist_comm c₁ w, dist_comm w c₁,
          dist_comm z c₂, dist_comm c₂ z, dist_comm z c₁, dist_comm c₁ z,
          dist_comm c₁ x, dist_comm x c₁, dist_comm z x, dist_comm x z,
          dist_comm w c₂, dist_comm c₂ w]
      exact le_trans (le_of_eq heq_sum) (le_max_left _ _)
    · rw [hc₁_on_c₂y] at heq
      have hwc₂ : dist w c₂ = dist w c₁ + dist c₁ c₂ := by
        rw [heq, geodesic_dist_left hwc₂_g hs, geodesic_dist_right hwc₂_g hs]; ring
      -- Combined with hwc₁ : dist w c₂ + dist c₂ c₁ = dist w c₁, this forces dist c₁ c₂ = 0!
      have hdc0 : dist c₁ c₂ = 0 := by linarith [dist_comm c₁ c₂]
      linarith [dist_comm c₁ c₂, dist_comm c₂ x, dist_comm x c₂]

end ZeroSlimImpliesZeroHyperbolic

private theorem main_proof :
    ∀ (X : Type) [MetricSpace X], IsGeodesicSpace X →
      (UniqueArc X ↔ NoEmbeddedCircle X) ∧
      (NoEmbeddedCircle X ↔ ZeroSlimTriangles X) ∧
      (ZeroSlimTriangles X ↔ IsZeroHyperbolic X) ∧
      (IsZeroHyperbolic X → HasTripodCenters X) ∧
      (IsZeroHyperbolic X → ClosedBallInterIsBall X) := by
  intro X _ hgeo
  have h1 : NoEmbeddedCircle X → UniqueArc X := noEmbeddedCircle_uniqueArc
  have h2 : UniqueArc X → ZeroSlimTriangles X := uniqueArc_zeroSlim
  have h3 : ZeroSlimTriangles X → IsZeroHyperbolic X := zeroSlim_isZeroHyperbolic hgeo
  have h4 : IsZeroHyperbolic X → NoEmbeddedCircle X := isZeroHyperbolic_noEmbeddedCircle hgeo
  exact ⟨⟨fun h => h4 (h3 (h2 h)), h1⟩,
    ⟨fun h => h2 (h1 h), fun h => h4 (h3 h)⟩,
    ⟨h3, fun h => h2 (h1 (h4 h))⟩,
    isZeroHyperbolic_hasTripodCenters hgeo,
    isZeroHyperbolic_closedBallInterIsBall hgeo⟩

end OMA.P_mo_393459

theorem OMA.solution : type_of% @OMA.S_mo_393459.main :=
  OMA.P_mo_393459.main_proof
