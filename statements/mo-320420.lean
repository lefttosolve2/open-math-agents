import Mathlib

/-!
# Can bellows make loops?

Source: https://mathoverflow.net/questions/320420
Credit: @nlhoahiep

Question, as the source states it: "Can flexible polyhedron (hyperbolic or euclidean) have
non-simply connected configuration space not containing singular polyhedra?"

Conventions (standard readings in flexible polyhedra theory, none stated otherwise in the source):
* A polyhedron is a realization in 3-space of a finite closed connected triangulated 2-manifold
  (abstract 2-dimensional simplicial complex on `Fin n`, losing no generality since any finite
  vertex set is in bijection with some `Fin n`): every face has 3 vertices, every edge lies in
  exactly 2 faces, the link of every vertex is connected (hence a single cycle, as every vertex
  in the link has degree 2), and the 1-skeleton is connected.
* Euclidean 3-space is `EuclideanSpace ℝ (Fin 3)` with Euclidean distance `dist`, closed faces
  given by `convexHull ℝ`, and orientation-preserving isometries `SE(3) = SO(3) × ℝ³`.
* Hyperbolic 3-space is the upper-sheet hyperboloid model
  `H³ = {x ∈ ℝ⁴ | -x₀² + x₁² + x₂² + x₃² = -1 ∧ x₀ > 0}` with the subspace topology from `ℝ⁴`,
  geodesic simplices given by radial projection of the Euclidean convex hull in `ℝ⁴` onto `H³`,
  and orientation-preserving isometries `SO⁺(3,1)`. Since `cosh d_{H³}(x, y) = -⟨x, y⟩_L`,
  preserving `⟨x, y⟩_L` on edges is equivalent to preserving hyperbolic edge lengths.
* A realization is non-singular (embedded) if every triangular face is non-degenerate (affinely
  independent in `ℝ³`, linearly independent in `ℝ⁴` for `H³`) and any two faces intersect only in
  the face spanned by their common vertices. Thus self-intersections and degenerate faces are
  excluded, while coplanar adjacent faces at dihedral angle π remain allowed.
* The configuration space of a realization `p₀` is the path component of `[p₀]` in the quotient
  of edge-length-preserving realizations by orientation-preserving isometries (`SE(3)` or
  `SO⁺(3,1)`), equipped with the quotient topology. (Because this space is a real algebraic set
  after pinning one non-degenerate triangle, connected components and path components coincide.)
  Taking the path component of `[p₀]` avoids vacuous failure of simple connectedness due to
  unrelated disconnected realizations (such as mirror images or reflected vertex stars).
* On this path-connected component, being non-simply connected is equivalent to the existence of
  a loop `γ : Path [p₀] [p₀]` that is not null-homotopic (`¬ Path.Homotopic γ (Path.refl [p₀])`),
  which also implies that `p₀` is flexible (admits a non-trivial continuous flex).

`main` states the positive answer.
-/

namespace OMA.S_mo_320420

noncomputable section

/-- The set of edges (2-element subsets of triangles) of a collection of triangles `F`. -/
def edges {n : ℕ} (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.biUnion (fun t => t.powersetCard 2)

/-- The 1-skeleton of `F` on vertex set `Fin n`. -/
def edgeGraph {n : ℕ} (F : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset (Fin n)) ∈ edges F
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The link graph of a vertex `v` in `F`, on the neighbors of `v`. -/
def linkGraph {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) :
    SimpleGraph {u : Fin n // u ≠ v ∧ ({v, u} : Finset (Fin n)) ∈ edges F} where
  Adj u w := u ≠ w ∧ ({v, u.1, w.1} : Finset (Fin n)) ∈ F
  symm := ⟨fun u w h => ⟨h.1.symm, by
    have hset : ({v, u.1, w.1} : Finset (Fin n)) = {v, w.1, u.1} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [← hset]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `F` is a combinatorial closed connected triangulated 2-manifold on `Fin n`. -/
def IsClosedSurface {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (∀ t ∈ F, t.card = 3) ∧
  (∀ e ∈ edges F, (F.filter (fun t => e ⊆ t)).card = 2) ∧
  (∀ v : Fin n, (linkGraph F v).Connected) ∧
  (edgeGraph F).Connected

/-! ### Euclidean 3-space -/

/-- Euclidean 3-space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The closed Euclidean simplex spanned by a vertex subset `s`. -/
def eucFace {n : ℕ} (p : Fin n → E3) (s : Finset (Fin n)) : Set E3 :=
  convexHull ℝ (p '' (s : Set (Fin n)))

/-- A Euclidean realization `p` of `F` is non-singular (embedded) if every triangle is
non-degenerate and any two triangles meet only in the convex hull of their shared vertices. -/
def EucNonSingular {n : ℕ} (F : Finset (Finset (Fin n))) (p : Fin n → E3) : Prop :=
  (∀ t ∈ F, AffineIndependent ℝ (fun v : t => p v.1)) ∧
  (∀ t₁ ∈ F, ∀ t₂ ∈ F, eucFace p t₁ ∩ eucFace p t₂ ⊆ eucFace p (t₁ ∩ t₂))

/-- Edge-length-preserving Euclidean realizations of `(F, p₀)`. -/
abbrev EucRealizations {n : ℕ} (F : Finset (Finset (Fin n))) (p₀ : Fin n → E3) : Type :=
  {p : Fin n → E3 // ∀ t ∈ F, ∀ u ∈ t, ∀ v ∈ t, dist (p u) (p v) = dist (p₀ u) (p₀ v)}

/-- Action of an orientation-preserving Euclidean isometry `(R, b) ∈ SO(3) × ℝ³` on `E3`. -/
def se3Act (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ × E3) (x : E3) : E3 :=
  WithLp.toLp 2 (g.1.1.mulVec (WithLp.ofLp x)) + g.2

/-- Congruence modulo orientation-preserving Euclidean isometries `SE(3)`. -/
def eucSetoid {n : ℕ} (F : Finset (Finset (Fin n))) (p₀ : Fin n → E3) :
    Setoid (EucRealizations F p₀) where
  r p q := ∃ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ × E3, ∀ v, q.1 v = se3Act g (p.1 v)
  iseqv :=
    ⟨fun p => ⟨(1, 0), fun v => by simp [se3Act]⟩,
     fun {p q} ⟨⟨R, b⟩, h⟩ =>
      ⟨(R⁻¹, -(WithLp.toLp 2 ((R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1.mulVec (WithLp.ofLp b)))),
        fun v => by
          have hinv : (R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 * R.1 = 1 :=
            congrArg Subtype.val (inv_mul_cancel R)
          have hmul : (R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1.mulVec
              (WithLp.ofLp (WithLp.toLp 2 (R.1.mulVec (WithLp.ofLp (p.1 v))) + b)) =
              WithLp.ofLp (p.1 v) +
                (R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1.mulVec (WithLp.ofLp b) := by
            change (R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1.mulVec
              (R.1.mulVec (WithLp.ofLp (p.1 v)) + WithLp.ofLp b) = _
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
          rw [se3Act, h v, se3Act, hmul]
          apply WithLp.ofLp_injective 2
          change WithLp.ofLp (p.1 v) = (WithLp.ofLp (p.1 v) + _) + (- _)
          simp⟩,
     fun {p q r} ⟨⟨R₁, b₁⟩, h₁⟩ ⟨⟨R₂, b₂⟩, h₂⟩ =>
      ⟨(R₂ * R₁, WithLp.toLp 2 (R₂.1.mulVec (WithLp.ofLp b₁)) + b₂), fun v => by
        rw [h₂ v, h₁ v, se3Act, se3Act, se3Act]
        apply WithLp.ofLp_injective 2
        change R₂.1.mulVec (R₁.1.mulVec (WithLp.ofLp (p.1 v)) + WithLp.ofLp b₁) + WithLp.ofLp b₂ =
          (R₂.1 * R₁.1).mulVec (WithLp.ofLp (p.1 v)) + (R₂.1.mulVec (WithLp.ofLp b₁) + WithLp.ofLp b₂)
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]⟩⟩

/-- Space of Euclidean realizations of `(F, p₀)` modulo `SE(3)`. -/
abbrev EucConfigSpace {n : ℕ} (F : Finset (Finset (Fin n))) (p₀ : Fin n → E3) : Type :=
  Quotient (eucSetoid F p₀)

/-! ### Hyperbolic 3-space -/

/-- The Minkowski metric matrix `diag(-1, 1, 1, 1)` on `ℝ⁴`. -/
def lorentzJ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- The Lorentz bilinear form `⟨x, y⟩_L = -x₀y₀ + x₁y₁ + x₂y₂ + x₃y₃` on `ℝ⁴`. -/
def lorentzB (x y : Fin 4 → ℝ) : ℝ :=
  dotProduct x (lorentzJ.mulVec y)

/-- Hyperbolic 3-space in the upper-sheet hyperboloid model. -/
abbrev H3 : Type :=
  {x : Fin 4 → ℝ // lorentzB x x = -1 ∧ 0 < x 0}

/-- The closed hyperbolic geodesic simplex spanned by a vertex subset `s` in `H³`. -/
def hypFace {n : ℕ} (p : Fin n → H3) (s : Finset (Fin n)) : Set H3 :=
  {q : H3 | ∃ c : ℝ, 0 < c ∧ c • q.1 ∈ convexHull ℝ ((fun v => (p v).1) '' (s : Set (Fin n)))}

/-- A hyperbolic realization `p` of `F` is non-singular (embedded) if every triangle is
non-degenerate (linearly independent in `ℝ⁴`) and any two triangles meet only in the
geodesic hull of their shared vertices. -/
def HypNonSingular {n : ℕ} (F : Finset (Finset (Fin n))) (p : Fin n → H3) : Prop :=
  (∀ t ∈ F, LinearIndependent ℝ (fun v : t => (p v.1).1)) ∧
  (∀ t₁ ∈ F, ∀ t₂ ∈ F, hypFace p t₁ ∩ hypFace p t₂ ⊆ hypFace p (t₁ ∩ t₂))

/-- Edge-length-preserving hyperbolic realizations of `(F, p₀)`. -/
abbrev HypRealizations {n : ℕ} (F : Finset (Finset (Fin n))) (p₀ : Fin n → H3) : Type :=
  {p : Fin n → H3 //
    ∀ t ∈ F, ∀ u ∈ t, ∀ v ∈ t, lorentzB (p u).1 (p v).1 = lorentzB (p₀ u).1 (p₀ v).1}

/-- The orthochronous special Lorentz group `SO⁺(3,1)` (orientation-preserving isometries of `H³`). -/
def IsSOPlus31 (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  A.transpose * lorentzJ * A = lorentzJ ∧ A.det = 1 ∧ ∀ x : H3, 0 < (A.mulVec x.1) 0

/-- Congruence modulo orientation-preserving hyperbolic isometries `SO⁺(3,1)`. -/
def hypSetoid {n : ℕ} (F : Finset (Finset (Fin n))) (p₀ : Fin n → H3) :
    Setoid (HypRealizations F p₀) where
  r p q := ∃ A : Matrix (Fin 4) (Fin 4) ℝ, IsSOPlus31 A ∧ ∀ v, (q.1 v).1 = A.mulVec (p.1 v).1
  iseqv :=
    ⟨fun p =>
      ⟨1, ⟨by simp, by simp, fun x => by simpa using x.2.2⟩, fun v => by simp⟩,
     fun {p q} ⟨A, ⟨hAJ, hAdet, hApos⟩, hpq⟩ => by
      let B : Matrix (Fin 4) (Fin 4) ℝ := lorentzJ * A.transpose * lorentzJ
      have hJJ : lorentzJ * lorentzJ = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [lorentzJ]
      have hJT : lorentzJ.transpose = lorentzJ := Matrix.diagonal_transpose _
      have hBA : B * A = 1 := by
        calc lorentzJ * A.transpose * lorentzJ * A
            = lorentzJ * (A.transpose * lorentzJ * A) := by simp [Matrix.mul_assoc]
          _ = lorentzJ * lorentzJ := by rw [hAJ]
          _ = 1 := hJJ
      have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
      have hBJ : B.transpose * lorentzJ * B = lorentzJ := by
        have hBT : B.transpose = lorentzJ * A * lorentzJ := by
          simp [B, Matrix.transpose_mul, hJT, Matrix.mul_assoc]
        calc B.transpose * lorentzJ * B
            = lorentzJ * A * (lorentzJ * lorentzJ) * B := by rw [hBT]; simp [Matrix.mul_assoc]
          _ = lorentzJ * (A * B) := by rw [hJJ]; simp [Matrix.mul_assoc]
          _ = lorentzJ := by rw [hAB, Matrix.mul_one]
      have hBdet : B.det = 1 := by
        calc (lorentzJ * A.transpose * lorentzJ).det
            = lorentzJ.det * A.transpose.det * lorentzJ.det := by simp [Matrix.det_mul]
          _ = (lorentzJ * lorentzJ).det * A.det := by rw [Matrix.det_transpose, Matrix.det_mul]; ring
          _ = 1 := by rw [hJJ, Matrix.det_one, hAdet, mul_one]
      have hBpos : ∀ x : H3, 0 < (B.mulVec x.1) 0 := by
        intro x
        set y := B.mulVec x.1
        have hyB : lorentzB y y = -1 := by
          calc lorentzB y y
              = dotProduct (B.mulVec x.1) (lorentzJ.mulVec (B.mulVec x.1)) := rfl
            _ = dotProduct x.1 ((B.transpose * lorentzJ * B).mulVec x.1) := by
                rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
                  Matrix.mulVec_mulVec]
            _ = lorentzB x.1 x.1 := by rw [hBJ]; rfl
            _ = -1 := x.2.1
        by_contra hle
        have hle' : y 0 ≤ 0 := not_lt.mp hle
        have hy0_sq : y 0 * y 0 = 1 + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := by
          have hexp : lorentzB y y = -(y 0 * y 0) + y 1 * y 1 + y 2 * y 2 + y 3 * y 3 := by
            simp [lorentzB, lorentzJ, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]
          linarith
        have hy0_neg : y 0 < 0 := by
          have hsq_pos : 0 < y 0 * y 0 := by nlinarith
          have hne : y 0 ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hsq_pos
            exact lt_irrefl 0 hsq_pos
          exact lt_of_le_of_ne hle' hne
        have hneg_mem : lorentzB (-y) (-y) = -1 ∧ 0 < (-y) 0 := by
          refine ⟨?_, by simpa using neg_pos.mpr hy0_neg⟩
          simp only [lorentzB, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
          exact hyB
        have hAneg : 0 < (A.mulVec (-y)) 0 := hApos ⟨-y, hneg_mem⟩
        have hABx : A.mulVec (-y) = -x.1 := by
          rw [Matrix.mulVec_neg]
          dsimp only [y]
          rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
        rw [hABx] at hAneg
        have hx0 : 0 < -x.1 0 := hAneg
        linarith [x.2.2]
      exact ⟨B, ⟨hBJ, hBdet, hBpos⟩, fun v => by
        rw [hpq v, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]⟩,
     fun {p q r} ⟨A, ⟨hAJ, hAdet, hApos⟩, hpq⟩ ⟨B, ⟨hBJ, hBdet, hBpos⟩, hqr⟩ =>
      ⟨B * A,
       ⟨by
          calc (B * A).transpose * lorentzJ * (B * A)
              = A.transpose * (B.transpose * lorentzJ * B) * A := by
                rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
            _ = A.transpose * lorentzJ * A := by rw [hBJ]
            _ = lorentzJ := hAJ,
        by rw [Matrix.det_mul, hBdet, hAdet, mul_one],
        fun x => by
          have hAxB : lorentzB (A.mulVec x.1) (A.mulVec x.1) = -1 := by
            calc lorentzB (A.mulVec x.1) (A.mulVec x.1)
                = dotProduct x.1 ((A.transpose * lorentzJ * A).mulVec x.1) := by
                  rw [lorentzB, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
                    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
              _ = lorentzB x.1 x.1 := by rw [hAJ]; rfl
              _ = -1 := x.2.1
          rw [← Matrix.mulVec_mulVec]
          exact hBpos ⟨A.mulVec x.1, hAxB, hApos x⟩⟩,
       fun v => by rw [hqr v, hpq v, Matrix.mulVec_mulVec]⟩⟩

/-- Space of hyperbolic realizations of `(F, p₀)` modulo `SO⁺(3,1)`. -/
abbrev HypConfigSpace {n : ℕ} (F : Finset (Finset (Fin n))) (p₀ : Fin n → H3) : Type :=
  Quotient (hypSetoid F p₀)

/-! ### Main statement -/

/-- Existence of a Euclidean flexible polyhedron whose configuration space (path component of
the base realization modulo `SE(3)`) contains no singular polyhedra and is non-simply connected. -/
def EucExists : Prop :=
  ∃ (n : ℕ) (F : Finset (Finset (Fin n))) (p₀ : Fin n → E3),
    IsClosedSurface F ∧
    let base : EucRealizations F p₀ := ⟨p₀, fun _ _ _ _ _ _ => rfl⟩
    let q₀ : EucConfigSpace F p₀ := Quotient.mk (eucSetoid F p₀) base
    (∀ p : EucRealizations F p₀,
      Joined q₀ (Quotient.mk (eucSetoid F p₀) p) → EucNonSingular F p.1) ∧
    ∃ γ : Path q₀ q₀, ¬ Path.Homotopic γ (Path.refl q₀)

/-- Existence of a hyperbolic flexible polyhedron whose configuration space (path component of
the base realization modulo `SO⁺(3,1)`) contains no singular polyhedra and is non-simply
connected. -/
def HypExists : Prop :=
  ∃ (n : ℕ) (F : Finset (Finset (Fin n))) (p₀ : Fin n → H3),
    IsClosedSurface F ∧
    let base : HypRealizations F p₀ := ⟨p₀, fun _ _ _ _ _ _ => rfl⟩
    let q₀ : HypConfigSpace F p₀ := Quotient.mk (hypSetoid F p₀) base
    (∀ p : HypRealizations F p₀,
      Joined q₀ (Quotient.mk (hypSetoid F p₀) p) → HypNonSingular F p.1) ∧
    ∃ γ : Path q₀ q₀, ¬ Path.Homotopic γ (Path.refl q₀)

theorem main : HypExists ∨ EucExists := by
  sorry

end

end OMA.S_mo_320420
