import OMAStatements.S_mo_32955

/-!
A ball of a left-invariant metric group has isometric small neighborhoods
where left translation stays within the ball. In particular, it cannot
have multiple midpoints near its uniquely determined center and only
unique midpoints on a translated ball of the same radius.
-/

namespace OMA.R_mo_32955_R1

open OMA.S_mo_32955 Metric
open scoped Topology

private theorem not_group_ball_of_midpoints {T : Type} [MetricSpace T] (o q : T) (r : ℝ)
    (hcenter : ∀ c : T, (∀ z : T, dist c z ≤ 1) → c = o)
    (hr : dist q o + r ≤ 1)
    (hbad : ∃ a b m n : closedBall o r, m ≠ n ∧
      dist a m = dist a b / 2 ∧ dist m b = dist a b / 2 ∧
      dist a n = dist a b / 2 ∧ dist n b = dist a b / 2)
    (hgood : ∀ a b m n : closedBall q r,
      dist a m = dist a b / 2 → dist m b = dist a b / 2 →
      dist a n = dist a b / 2 → dist n b = dist a b / 2 → m = n) :
    ¬ IsGroupUnitBall T := by
  rintro ⟨G, _, _, hleft, ⟨e⟩⟩
  let center : closedBall (1 : G) 1 := ⟨1, mem_closedBall_self zero_le_one⟩
  have hc : e.symm center = o := hcenter _ fun z => by
    calc
      dist (e.symm center) z = dist center (e z) := by rw [← e.dist_eq, e.apply_symm_apply]
      _ = dist (1 : G) (e z).val := rfl
      _ ≤ 1 := by rw [dist_comm]; exact (e z).property
  have ho : e o = center := by rw [← hc, e.apply_symm_apply]
  have hdist (z : T) : dist (e z).val (1 : G) = dist z o := by
    change dist (e z) center = dist z o
    rw [← ho, e.dist_eq]
  have htranslate (z : T) : dist ((e q).val * (e z).val) (e q).val = dist z o := by
    simpa only [mul_one, hdist] using hleft (e q).val (e z).val 1
  let shift (z : closedBall o r) : closedBall (1 : G) 1 :=
    ⟨(e q).val * (e z.val).val, by
      change dist ((e q).val * (e z.val).val) 1 ≤ 1
      calc
        _ ≤ dist ((e q).val * (e z.val).val) (e q).val + dist (e q).val 1 :=
          dist_triangle _ _ _
        _ = dist z.val o + dist q o := by rw [htranslate, hdist]
        _ ≤ 1 := by linarith [show dist z.val o ≤ r from z.property]⟩
  have hshift (z : closedBall o r) : dist (e.symm (shift z)) q ≤ r := by
    rw [← e.dist_eq, e.apply_symm_apply]
    change dist ((e q).val * (e z.val).val) (e q).val ≤ r
    rw [htranslate]
    exact z.property
  let toBall (z : closedBall o r) : closedBall q r := ⟨e.symm (shift z), hshift z⟩
  have hiso : Isometry toBall := Isometry.of_dist_eq fun x y => by
    change dist (e.symm (shift x)) (e.symm (shift y)) = dist x.val y.val
    rw [e.symm.dist_eq]
    change dist ((e q).val * (e x.val).val) ((e q).val * (e y.val).val) = dist x.val y.val
    rw [hleft]
    exact e.dist_eq _ _
  obtain ⟨a, b, m, n, hne, ham, hmb, han, hnb⟩ := hbad
  apply hne (hiso.injective (hgood (toBall a) (toBall b) (toBall m) (toBall n) ?_ ?_ ?_ ?_))
  · simpa only [hiso.dist_eq] using ham
  · simpa only [hiso.dist_eq] using hmb
  · simpa only [hiso.dist_eq] using han
  · simpa only [hiso.dist_eq] using hnb

/-- Construct the surface and compact models along reciprocal scales. The
models have dense open unit balls and the stated midpoint contrast. -/
def H1 : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : Nonempty X) (_ : CompleteSpace X)
    (_ : LocallyCompactSpace X) (_ : SecondCountableTopology X)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X),
    ∀ x : X, ∃ (T : Type) (_ : MetricSpace T) (_ : CompactSpace T) (o : T),
      Dense (ball o 1) ∧
      (∀ c : T, (∀ z : T, dist c z ≤ 1) → c = o) ∧
      (∃ (q : T) (r : ℝ), dist q o + r ≤ 1 ∧
        (∃ a b m n : closedBall o r, m ≠ n ∧
          dist a m = dist a b / 2 ∧ dist m b = dist a b / 2 ∧
          dist a n = dist a b / 2 ∧ dist n b = dist a b / 2) ∧
        ∀ a b m n : closedBall q r,
          dist a m = dist a b / 2 → dist m b = dist a b / 2 →
          dist a n = dist a b / 2 → dist n b = dist a b / 2 → m = n) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
        let r : ℝ := 1 / ((k : ℝ) + 1)
        let hr : 0 ≤ r := by dsimp [r]; positivity
        ∃ R : closedBall x r → T → Prop,
          R ⟨x, mem_closedBall_self hr⟩ o ∧
          (∀ u, ∃ v, R u v) ∧ (∀ v, ∃ u, R u v) ∧
          ∀ u u' v v', R u v → R u' v' → |dist u u' / r - dist v v'| < ε

/-- Interpolate convergence at reciprocal scales to convergence at all
small radii. Density of the open unit ball gives interior approximants
for points on the model boundary when restricting a correspondence. -/
def H2 : Prop :=
  ∀ (X T : Type) [MetricSpace X] [MetricSpace T] [CompactSpace T] (x : X) (o : T),
    Dense (ball o 1) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N,
      let r : ℝ := 1 / ((k : ℝ) + 1)
      let hr : 0 ≤ r := by dsimp [r]; positivity
      ∃ R : closedBall x r → T → Prop,
        R ⟨x, mem_closedBall_self hr⟩ o ∧
        (∀ u, ∃ v, R u v) ∧ (∀ v, ∃ u, R u v) ∧
        ∀ u u' v v', R u v → R u' v' → |dist u u' / r - dist v v'| < ε) →
    TangentProfile x o

theorem main : H1 → H2 → type_of% @OMA.S_mo_32955.main := by
  rintro ⟨X, mx, hn, hcomp, hloc, hcount, hchart, hmodels⟩ hinterpolate
  refine ⟨X, mx, hn, hcomp, hloc, hcount, hchart, ?_⟩
  intro x
  obtain ⟨T, mt, hT, o, hdense, hcenter, ⟨q, r, hr, hbad, hgood⟩, hseq⟩ := hmodels x
  exact ⟨T, mt, hT, o, hinterpolate X T x o hdense hseq,
    not_group_ball_of_midpoints o q r hcenter hr hbad hgood⟩

end OMA.R_mo_32955_R1
