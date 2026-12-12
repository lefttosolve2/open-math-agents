import OMAStatements.S_mo_435078

/-!
Reduce the strict improvement to a ball contained in the convex hull of
32 unit vectors. The comparison radius comes from an explicit reference
direction (0, tilt, 1). H1 proves the required lower bound for the reference.
H2 asks for the improving polytope. Containment suffices because each unit
direction then has a vertex whose dot product reaches the ball radius.
The reference coordinates are those of Oscar Lanzi's question, formalized
by @ryouiki. -- Credit: @sunidhiashtekar
-/

namespace Sphere32

open OMA.S_mo_435078
open scoped RealInnerProductSpace

theorem cover_of_ball {C : Finset Space} {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≤ 1) (hc : (C : Set Space) ⊆ Metric.sphere 0 1)
    (hball : Metric.closedBall (0 : Space) t ⊆ convexHull ℝ (C : Set Space)) :
    coveringRadius C ≤ Real.sqrt (2-2*t) := by
  unfold coveringRadius
  refine csSup_le ((show (Metric.sphere (0:Space) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one).image (Metric.infDist · (C : Set Space))) ?_
  rintro _ ⟨x,hx,rfl⟩
  have xu : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  have inside : t • x ∈ convexHull ℝ (C : Set Space) := by
    apply hball
    simp [Metric.mem_closedBall,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,xu]
  have witness : ∃ c ∈ C, t ≤ ⟪x,c⟫ := by
    by_contra! bad
    have cv : Convex ℝ {v : Space | ⟪x,v⟫ < t} := by
      apply convex_halfSpace_lt
      exact ⟨fun a b => inner_add_right _ _ _, fun r v => real_inner_smul_right _ _ _⟩
    have falseLt : ⟪x,t • x⟫ < t :=
      convexHull_min (fun c hc => bad c hc) cv inside
    simp [real_inner_smul_right,xu] at falseLt
  obtain ⟨c,hc',hDot⟩ := witness
  apply (Metric.infDist_le_dist_of_mem (show c ∈ (C : Set Space) from hc')).trans
  have cn : ‖c‖=1 := by simpa [Metric.mem_sphere] using hc hc'
  apply (Real.le_sqrt (dist_nonneg) (by linarith : 0 ≤ 2-2*t)).2
  rw [dist_eq_norm,norm_sub_sq_real,xu,cn]
  linarith

end Sphere32

namespace OMA.R_mo_435078_R1

open OMA.S_mo_435078 Sphere32

def H1 : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let slope := φ * (Real.sqrt (φ+2) / Real.sqrt 3 - 1)
  let cutoff := (φ / Real.sqrt 3) / ‖point 0 slope 1‖
  Real.sqrt (2-2*cutoff) ≤ coveringRadius centers

def H2 : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let slope := φ * (Real.sqrt (φ+2) / Real.sqrt 3 - 1)
  let cutoff := (φ / Real.sqrt 3) / ‖point 0 slope 1‖
  ∃ (C : Finset Space) (t : ℝ), C.card = 32 ∧
    (C : Set Space) ⊆ Metric.sphere 0 1 ∧ cutoff < t ∧ t ≤ 1 ∧
    Metric.closedBall (0 : Space) t ⊆ convexHull ℝ (C : Set Space)

theorem main : H1 → H2 → type_of% @OMA.S_mo_435078.main := by
  rintro old ⟨C,t,card,sphere,better,t1,ball⟩
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let slope := φ * (Real.sqrt (φ+2) / Real.sqrt 3 - 1)
  let cutoff := (φ / Real.sqrt 3) / ‖point 0 slope 1‖
  change Real.sqrt (2-2*cutoff) ≤ coveringRadius centers at old
  change cutoff < t at better
  have posCut : 0 ≤ cutoff := by dsimp only [cutoff,φ]; positivity
  refine ⟨C,card,sphere,(cover_of_ball (posCut.trans better.le) t1 sphere ball).trans_lt ?_⟩
  exact (Real.sqrt_lt_sqrt (by linarith) (by linarith : 2-2*t < 2-2*cutoff)).trans_le old

end OMA.R_mo_435078_R1
