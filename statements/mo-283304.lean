import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Convex caps with prescribed edges and curvature
Source: https://mathoverflow.net/questions/283304
For a fixed face-to-face subdivision of a convex polygon, a cap is encoded
by its vertex heights and the supporting affine plane of each maximal face.
For each vertex the corner list records the pairs of neighboring vertices
in the triangles of a triangulation of its incident faces. Added diagonals
only enter the angle calculation. The algebraic test uses half-angle
coordinates of the prescribed curvature, with sign checks to avoid winding.
-/
namespace OMA.S_mo_283304

structure Subdivision (n m : ℕ) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  boundary : Fin n → Prop
  incident : Fin m → Fin n → Prop
  corners : Fin n → List (Fin n × Fin n)

/-- A concave graph over the prescribed base, with exactly these maximal faces. -/
def IsCap {n m : ℕ} (P : Subdivision n m) (h : Fin n → ℝ) : Prop :=
  (∀ i, P.boundary i → h i = 0) ∧
  ∃ a b c : Fin m → ℝ, ∀ f i,
    (P.incident f i → h i = a f * P.x i + b f * P.y i + c f) ∧
    (¬ P.incident f i → h i < a f * P.x i + b f * P.y i + c f)

noncomputable def length₃ (x y z : ℝ) : ℝ := Real.sqrt (x^2 + y^2 + z^2)

/-- Normalized scalar product of the two lifted edges of a triangle corner. -/
noncomputable def cornerCos {n m : ℕ} (P : Subdivision n m) (h : Fin n → ℝ)
    (v : Fin n) (jk : Fin n × Fin n) : ℝ :=
  let x := P.x jk.1 - P.x v
  let y := P.y jk.1 - P.y v
  let z := h jk.1 - h v
  let X := P.x jk.2 - P.x v
  let Y := P.y jk.2 - P.y v
  let Z := h jk.2 - h v
  max (-1) (min 1 ((x*X + y*Y + z*Z) / (length₃ x y z * length₃ X Y Z)))

noncomputable def totalAngle (qs : List ℝ) : ℝ :=
  (qs.map Real.arccos).sum

/-- Running product of the points on the upper unit semicircle representing
half-angles. The third component records that no partial product crossed pi.
Evaluate the list from its end, which preserves the total angle. -/
noncomputable def rotation : List ℝ → ℝ × ℝ × Prop
  | [] => (1, 0, True)
  | q :: qs =>
    let (x, y, valid) := rotation qs
    let c := Real.sqrt ((1+q)/2)
    let s := Real.sqrt ((1-q)/2)
    (c*x-s*y, s*x+c*y, valid ∧ 0 ≤ s*x+c*y)

/-- A finite real-algebraic feasibility criterion for the full curvature image.
The only trigonometric input on the right is the encoding of the target data. -/
theorem main :
    ∀ {n m : ℕ} (P : Subdivision n m) (k : Fin n → ℝ),
    (∀ v, ¬ P.boundary v → 0 ≤ k v ∧ k v ≤ 2 * Real.pi) →
    ((∃ h, IsCap P h ∧ ∀ v, ¬ P.boundary v →
        k v = 2 * Real.pi - totalAngle ((P.corners v).map (cornerCos P h v))) ↔
     ∃ h, IsCap P h ∧ ∀ v, ¬ P.boundary v →
        let r := rotation ((P.corners v).map (cornerCos P h v))
        r.2.2 ∧ r.1 = -Real.cos (k v / 2)) := by
  sorry

end OMA.S_mo_283304
