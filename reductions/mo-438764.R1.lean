import OMAStatements.S_mo_438764
import Mathlib

/-!
# Contact criterion for a rigid disk packing

At each disk, use the supporting walls it already touches and its tangencies
with disks of smaller index. If these contact normals block every unit
velocity, compactness of the unit circle gives a positive blocking margin.
That linear margin dominates the quadratic correction in the disk distance
constraint, making the center isolated with the smaller-index centers fixed.
Connectedness of the time interval and induction now fix every disk during
an arbitrary continuous joint motion.

The path-isolation observation was previously noted by @isaiahadams7 on the
desk (note 1379793). The contact criterion and its uniform margin are proved
here.
-/

namespace OMA.R_mo_438764_R1

open OMA.S_mo_438764 Set Metric

private def WallContact (frame : Set Plane) (center : Plane) (r : ℝ) (b : Plane) : Prop :=
  ‖b‖ = 1 ∧ ∀ y ∈ frame, inner ℝ b (y - (center + r • b)) ≤ 0

private def BlockingNormal (frame : Set Plane) (p : ℕ → Plane) (i : ℕ) (b : Plane) : Prop :=
  WallContact frame (p i) (radius i) b ∨
    ∃ j < i, dist (p i) (p j) = radius i + radius j ∧ b = p j - p i

private def ContactPinned (frame : Set Plane) (p : ℕ → Plane) : Prop :=
  ∀ i (u : Plane), ‖u‖ = 1 →
    ∃ b, BlockingNormal frame p i b ∧ 0 < inner ℝ b u

private theorem radius_pos (i : ℕ) : 0 < radius i := by
  unfold radius
  positivity

private theorem uniformMargin {B : Plane → Prop}
    (h : ∀ u : Plane, ‖u‖ = 1 → ∃ b, B b ∧ 0 < inner ℝ b u) :
    ∃ ε > 0, ∀ u : Plane, ‖u‖ = 1 → ∃ b, B b ∧ ε < inner ℝ b u := by
  let U (n : ℕ) : Set Plane := ⋃ b : {b // B b}, {u | 1 / ((n : ℝ) + 1) < inner ℝ b.val u}
  have hU (n : ℕ) : IsOpen (U n) :=
    isOpen_iUnion fun b => isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hcover : sphere (0 : Plane) 1 ⊆ ⋃ n, U n := by
    intro u hu
    obtain ⟨b, hb, hbu⟩ := h u (mem_sphere_zero_iff_norm.mp hu)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hbu
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨b, hb⟩, hn⟩⟩
  obtain ⟨F, hF⟩ := (isCompact_sphere (0 : Plane) 1).elim_finite_subcover U hU hcover
  refine ⟨1 / ((F.sup id : ℕ) + 1 : ℝ), by positivity, fun u hu => ?_⟩
  obtain ⟨n, hnF, hn⟩ := mem_iUnion₂.mp (hF (mem_sphere_zero_iff_norm.mpr hu))
  obtain ⟨b, hb⟩ := mem_iUnion.mp hn
  have hnle : n ≤ F.sup id := Finset.le_sup (f := id) hnF
  have hmargin : (1 : ℝ) / ((F.sup id : ℕ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnle)
  exact ⟨b.val, b.property, hmargin.trans_lt hb⟩

private theorem wallConstraint {frame : Set Plane} {p x b : Plane} {r : ℝ}
    (hr : 0 ≤ r) (hb : WallContact frame p r b) (hx : closedBall x r ⊆ frame) :
    inner ℝ b (x - p) ≤ 0 := by
  have hy : x + r • b ∈ closedBall x r := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hr, hb.1, mul_one]
  have he : (x + r • b) - (p + r • b) = x - p := by abel
  simpa only [he] using hb.2 _ (hx hy)

private theorem contactConstraint {p x q : Plane} {r : ℝ}
    (htouch : dist p q = r) (hsep : r ≤ dist x q) :
    2 * inner ℝ (q - p) (x - p) ≤ ‖x - p‖ ^ 2 := by
  have hnorm : ‖p - q‖ ≤ ‖x - q‖ := by simpa only [dist_eq_norm] using htouch.le.trans hsep
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
  have he : x - q = (x - p) - (q - p) := by abel
  have hpq : ‖p - q‖ = ‖q - p‖ := norm_sub_rev _ _
  rw [hpq, he, norm_sub_sq_real (x - p) (q - p), real_inner_comm (q - p) (x - p)] at hsq
  linarith

/-- With earlier centers fixed, a sufficiently small nonzero displacement
violates either a wall or a tangency inequality. -/
private theorem center_isolated {frame : Set Plane} {p : ℕ → Plane}
    (hp : ContactPinned frame p) (i : ℕ) :
    ∃ ε > 0, ∀ x : Plane, dist x (p i) < ε →
      closedBall x (radius i) ⊆ frame →
      (∀ j < i, radius i + radius j ≤ dist x (p j)) → x = p i := by
  obtain ⟨ε, hε, hmargin⟩ := uniformMargin (hp i)
  refine ⟨ε, hε, fun x hx hxframe hxsep => ?_⟩
  by_contra hne
  let d := x - p i
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsmall : ‖d‖ < ε := by simpa only [d, dist_eq_norm] using hx
  let u := ‖d‖⁻¹ • d
  have hu : ‖u‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']
  have hdu : ‖d‖ • u = d := by
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  obtain ⟨b, hb, hbu⟩ := hmargin u hu
  have hdot : ε * ‖d‖ < inner ℝ b d := by
    calc
      ε * ‖d‖ < ‖d‖ * inner ℝ b u := by
        rw [mul_comm ε]
        exact mul_lt_mul_of_pos_left hbu hd
      _ = inner ℝ b d := by rw [← real_inner_smul_right, hdu]
  rcases hb with hw | ⟨j, hj, hcontact, rfl⟩
  · have := wallConstraint (radius_pos i).le hw hxframe
    exact (not_lt_of_ge this) ((mul_pos hε hd).trans hdot)
  · have hcontact' := contactConstraint hcontact (hxsep j hj)
    have hsquare := mul_lt_mul_of_pos_right hsmall hd
    change 2 * inner ℝ (p j - p i) d ≤ ‖d‖ ^ 2 at hcontact'
    nlinarith [mul_pos hε hd]

/-- Connectedness of time upgrades per-center isolation to invariance under
an arbitrary continuous simultaneous motion. -/
private theorem constant_motion {frame : Set Plane} {p : ℕ → Plane} (hp : ContactPinned frame p)
    (motion : C(unitInterval, ℕ → Plane)) (hstart : motion 0 = p)
    (hpacking : ∀ t, IsPacking frame (motion t)) : ∀ t, motion t = p := by
  have fixed (i : ℕ) : ∀ t, motion t i = p i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      obtain ⟨ε, hε, hlocal⟩ := center_isolated hp i
      let f (t : unitInterval) := motion t i
      have hf : Continuous f := (continuous_apply i).comp motion.continuous
      have hiso : ∀ t, f t ∈ ball (p i) ε → f t = p i := by
        intro t ht
        apply hlocal (f t) ht ((hpacking t).1 i)
        intro j hj
        simpa only [ih j hj t] using (hpacking t).2 i j (Nat.ne_of_gt hj)
      let T : Set unitInterval := f ⁻¹' {p i}
      have hEq : T = f ⁻¹' ball (p i) ε := by
        ext t
        constructor
        · intro ht
          change f t = p i at ht
          change f t ∈ ball (p i) ε
          rw [ht]
          exact mem_ball_self hε
        · exact fun ht => hiso t ht
      have hcl : IsClopen T := ⟨isClosed_singleton.preimage hf, by rw [hEq]; exact isOpen_ball.preimage hf⟩
      have hne : T.Nonempty := ⟨0, congrFun hstart i⟩
      intro t
      have ht : t ∈ T := by rw [hcl.eq_univ hne]; exact mem_univ t
      exact ht
  exact fun t => funext fun i => fixed i t

private def PrefixPacking (frame : Set Plane) (p : ℕ → frame) (N : ℕ) : Prop :=
  (∀ i ≤ N, closedBall (p i : Plane) (radius i) ⊆ frame) ∧
  (∀ i ≤ N, ∀ j ≤ N, i ≠ j → radius i + radius j ≤ dist (p i : Plane) (p j : Plane))

private theorem isClosed_centers {frame : Set Plane} (hc : IsClosed frame) (r : ℝ) (i : ℕ) :
    IsClosed {p : ℕ → frame | closedBall (p i : Plane) r ⊆ frame} := by
  have h : {p : ℕ → frame | closedBall (p i : Plane) r ⊆ frame} =
      ⋂ y : closedBall (0 : Plane) r, {p | (p i : Plane) + (y : Plane) ∈ frame} := by
    ext p
    refine ⟨fun hp => mem_iInter.mpr fun y => hp ?_, fun hp y hy => ?_⟩
    · have hy := y.property
      simpa only [mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_left] using hy
    · have hd : y - (p i : Plane) ∈ closedBall (0 : Plane) r := by
        simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hy
      have he := mem_iInter.mp hp ⟨y - (p i : Plane), hd⟩
      change (p i : Plane) + (y - (p i : Plane)) ∈ frame at he
      rwa [show (p i : Plane) + (y - (p i : Plane)) = y by abel] at he
  rw [h]
  exact isClosed_iInter fun y => hc.preimage ((continuous_subtype_val.comp (continuous_apply i)).add continuous_const)

private theorem isClosed_prefix {frame : Set Plane} (hc : IsClosed frame) (N : ℕ) :
    IsClosed {p : ℕ → frame | PrefixPacking frame p N} := by
  have h : {p : ℕ → frame | PrefixPacking frame p N} =
      (⋂ (i : ℕ) (_ : i ≤ N), {p | closedBall (p i : Plane) (radius i) ⊆ frame}) ∩
      (⋂ (i : ℕ) (_ : i ≤ N) (j : ℕ) (_ : j ≤ N) (_ : i ≠ j),
        {p | radius i + radius j ≤ dist (p i : Plane) (p j : Plane)}) := by
    ext p
    simp only [mem_ofPred_eq, PrefixPacking, mem_inter_iff, mem_iInter]
  rw [h]
  refine (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_centers hc _ i).inter ?_
  refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const ((continuous_subtype_val.comp (continuous_apply i)).dist
    (continuous_subtype_val.comp (continuous_apply j)))

/-- A common compact frame permitting every finite prefix admits the full
infinite packing. All containment and separation constraints are closed. -/
private theorem packingOfPrefixes {frame : Set Plane} (hc : IsCompact frame)
    (h : ∀ N, ∃ p : ℕ → frame, PrefixPacking frame p N) :
    ∃ p : ℕ → Plane, IsPacking frame p := by
  let : CompactSpace frame := isCompact_iff_compactSpace.mp hc
  obtain ⟨p, hp⟩ := CompactSpace.iInter_nonempty (isClosed_prefix hc.isClosed) (fun F => by
    obtain ⟨p, hp⟩ := h (F.sup id)
    refine ⟨p, mem_iInter₂.mpr fun N hN => ?_⟩
    have hle : N ≤ F.sup id := Finset.le_sup (f := id) hN
    exact ⟨fun i hi => hp.1 i (hi.trans hle), fun i hi j hj => hp.2 i (hi.trans hle) j (hj.trans hle)⟩)
  have hfull : ∀ N, PrefixPacking frame p N := mem_iInter.mp hp
  refine ⟨fun i => p i, fun i => (hfull i).1 i le_rfl, fun i j hij => ?_⟩
  exact (hfull (max i j)).2 i (le_max_left _ _) j (le_max_right _ _) hij

/-- One compact convex frame admits each finite prefix as a packing. -/
def H1 : Prop :=
  ∃ frame : Set Plane, IsCompact frame ∧ Convex ℝ frame ∧
    ∀ N, ∃ p : ℕ → frame, PrefixPacking frame p N

/-- A packed compact convex frame can be replaced by one whose contact normals
block every direction at each disk, using only walls and earlier disks. -/
def H2 : Prop :=
  ∀ (frame : Set Plane) (p : ℕ → Plane), IsCompact frame → Convex ℝ frame → IsPacking frame p →
    ∃ (K : Set Plane) (q : ℕ → Plane), IsCompact K ∧ Convex ℝ K ∧ IsPacking K q ∧ ContactPinned K q

theorem main : H1 → H2 → type_of% @OMA.S_mo_438764.main := by
  rintro ⟨frame, hc, hv, hprefix⟩ h
  obtain ⟨p, hp⟩ := packingOfPrefixes hc hprefix
  obtain ⟨K, q, hKc, hKv, hKp, hpin⟩ := h frame p hc hv hp
  exact ⟨K, q, hKc, hKv, hKp, constant_motion hpin⟩

end OMA.R_mo_438764_R1
