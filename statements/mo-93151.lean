import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Fixed point sets that carry topology

Source: https://mathoverflow.net/questions/93151

Let `M = CP^n` (`n >= 1`) and let `E` be the subset of smooth diffeomorphisms `phi` of `CP^n`
whose fixed point set carries a line cohomologically, in the sense that the restriction of a
generator `u` of `H^2(CP^n; Q)` to `Fix(phi)` is non-zero. Does `E` have codimension greater
than `2` in `Diff(CP^n)`?
-/

namespace OMA.S_mo_93151

/-- Non-zero vectors in `C^(n + 1)`. -/
abbrev CPNonzero (n : ℕ) : Type :=
  {z : Fin (n + 1) → ℂ // z ≠ 0}

/-- Projective equivalence on `C^(n + 1) \ {0}` by non-zero complex scalar multiplication. -/
def cpSetoid (n : ℕ) : Setoid (CPNonzero n) where
  r z₁ z₂ := ∃ c : ℂ, c ≠ 0 ∧ z₁.1 = c • z₂.1
  iseqv :=
    ⟨fun z => ⟨1, one_ne_zero, (one_smul ℂ z.1).symm⟩,
     fun {_ z₂} ⟨c, hc, h⟩ =>
       ⟨c⁻¹, inv_ne_zero hc, ((congrArg (c⁻¹ • ·) h).trans (inv_smul_smul₀ hc z₂.1)).symm⟩,
     fun {_ _ z₃} ⟨c₁, h₁, e₁⟩ ⟨c₂, h₂, e₂⟩ =>
       ⟨c₁ * c₂, mul_ne_zero h₁ h₂,
        e₁.trans ((congrArg (c₁ • ·) e₂).trans (mul_smul c₁ c₂ z₃.1).symm)⟩⟩

/-- Complex projective `n`-space `CP^n` with its quotient topology. -/
abbrev CP (n : ℕ) : Type :=
  Quotient (cpSetoid n)

/-- Domain `{[z] in CP^n | z_j != 0}` of the `j`-th standard inhomogeneous affine chart. -/
def cpChartDom (n : ℕ) (j : Fin (n + 1)) : Set (CP n) :=
  {p | ∀ z : CPNonzero n, Quotient.mk (cpSetoid n) z = p → z.1 j ≠ 0}

/-- The `j`-th standard affine coordinate map `U_j -> C^n`, `[z] |-> (z_k / z_j)_{k != j}`. -/
noncomputable def cpChart (n : ℕ) (j : Fin (n + 1)) (p : CP n) : Fin n → ℂ :=
  Quotient.liftOn p (fun z k => z.1 (j.succAbove k) / z.1 j)
    (fun _ z₂ ⟨_, hc, h⟩ =>
      funext fun k =>
        (congrArg (fun v : Fin (n + 1) → ℂ => v (j.succAbove k) / v j) h).trans
          (mul_div_mul_left (z₂.1 (j.succAbove k)) (z₂.1 j) hc))

/-- Inverse `C^n -> U_j <= CP^n` of the `j`-th standard affine chart, inserting `1` at `j`. -/
def cpChartInv (n : ℕ) (j : Fin (n + 1)) (w : Fin n → ℂ) : CP n :=
  Quotient.mk (cpSetoid n)
    ⟨j.insertNth (1 : ℂ) w,
     fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
       (Eq.trans (j.insertNth_apply_same (α := fun _ => ℂ) (1 : ℂ) w).symm (congrFun h j))⟩

/-- A map `f : CP^n -> CP^n` is smooth (`C^infty`) with respect to the standard atlas. -/
def IsSmoothCP (n : ℕ) (f : CP n → CP n) : Prop :=
  Continuous f ∧
    ∀ (i j : Fin (n + 1)) (w : Fin n → ℂ),
      f (cpChartInv n i w) ∈ cpChartDom n j →
        ContDiffAt ℝ (⊤ : ℕ∞) (fun w' => cpChart n j (f (cpChartInv n i w'))) w

/-- The space `Diff(CP^n)` of `C^infty` diffeomorphisms of `CP^n`. -/
structure DiffCP (n : ℕ) where
  toFun : CP n → CP n
  invFun : CP n → CP n
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  smooth_toFun : IsSmoothCP n toFun
  smooth_invFun : IsSmoothCP n invFun

/-- The fixed point set `Fix(phi) = {p in CP^n | phi(p) = p}`. -/
def fixedPointSet (n : ℕ) (φ : DiffCP n) : Set (CP n) :=
  {p | φ.toFun p = p}

/-- Local coordinate expression of a `k`-parameter map family in chart pair `(i, j)`. -/
noncomputable def localCoordRep {n k : ℕ} (F : (Fin k → ℝ) → CP n → CP n)
    (i j : Fin (n + 1)) (sw : (Fin k → ℝ) × (Fin n → ℂ)) : Fin n → ℂ :=
  cpChart n j (F sw.1 (cpChartInv n i sw.2))

/-- Joint `C^infty` smoothness of a `k`-parameter family of self-maps of `CP^n`. -/
def IsSmoothCPFamily (n k : ℕ) (F : (Fin k → ℝ) → CP n → CP n) : Prop :=
  Continuous (fun sp : (Fin k → ℝ) × CP n => F sp.1 sp.2) ∧
    ∀ (i j : Fin (n + 1)) (s : Fin k → ℝ) (w : Fin n → ℂ),
      F s (cpChartInv n i w) ∈ cpChartDom n j →
        ContDiffAt ℝ (⊤ : ℕ∞) (localCoordRep F i j) (s, w)

/-- A smooth `k`-parameter family of `C^infty` diffeomorphisms of `CP^n`. -/
structure SmoothDiffFamily (n k : ℕ) where
  fam : (Fin k → ℝ) → DiffCP n
  smooth_toFun : IsSmoothCPFamily n k (fun s => (fam s).toFun)
  smooth_invFun : IsSmoothCPFamily n k (fun s => (fam s).invFun)

/-- The compact parameter cube `[0, 1]^k`. -/
def paramCube (k : ℕ) : Set (Fin k → ℝ) :=
  {s | ∀ a : Fin k, s a ∈ Set.Icc (0 : ℝ) 1}

/-- A compact parameter-chart box specifying a basic `C^infty` neighborhood on `Diff(CP^n)`. -/
structure ChartBox (n k : ℕ) where
  sCenter : Fin k → ℝ
  wCenter : Fin n → ℂ
  radius : ℝ
  srcChart : Fin (n + 1)
  dstChart : Fin (n + 1)

/-- `F` maps the compact parameter-chart box `B` into the target chart `B.dstChart`. -/
def BoxMapsInto {n k : ℕ} (F : (Fin k → ℝ) → CP n → CP n) (B : ChartBox n k) : Prop :=
  ∀ s ∈ paramCube k, dist s B.sCenter ≤ B.radius →
    ∀ w : Fin n → ℂ, dist w B.wCenter ≤ B.radius →
      F s (cpChartInv n B.srcChart w) ∈ cpChartDom n B.dstChart

/-- Uniform `C^r`-closeness (`< eps`) of `F_2` to `F_1` on the compact box `B`. -/
def BoxCrClose {n k : ℕ} (F₁ F₂ : (Fin k → ℝ) → CP n → CP n)
    (B : ChartBox n k) (r : ℕ) (ε : ℝ) : Prop :=
  BoxMapsInto F₂ B ∧
    ∀ s ∈ paramCube k, dist s B.sCenter ≤ B.radius →
      ∀ w : Fin n → ℂ, dist w B.wCenter ≤ B.radius →
        ∀ m : ℕ, m ≤ r →
          ‖iteratedFDeriv ℝ m
            (fun sw => localCoordRep F₂ B.srcChart B.dstChart sw -
              localCoordRep F₁ B.srcChart B.dstChart sw) (s, w)‖ < ε

/-- Basic `C^infty` neighborhood of `Phi` in `C^infty([0, 1]^k, Diff(CP^n))`. -/
def InCInftyNhds {n k : ℕ} (Φ Ψ : SmoothDiffFamily n k) (r : ℕ) (ε : ℝ)
    (fwdBoxes invBoxes : List (ChartBox n k)) : Prop :=
  (∀ B ∈ fwdBoxes, BoxCrClose (fun s => (Φ.fam s).toFun) (fun s => (Ψ.fam s).toFun) B r ε) ∧
    (∀ B ∈ invBoxes, BoxCrClose (fun s => (Φ.fam s).invFun) (fun s => (Ψ.fam s).invFun) B r ε)

/-- Openness in the `C^infty` topology on smooth `k`-parameter families in `Diff(CP^n)`. -/
def IsCInftyOpen (n k : ℕ) (G : Set (SmoothDiffFamily n k)) : Prop :=
  ∀ Φ ∈ G, ∃ (r : ℕ) (ε : ℝ) (fwdBoxes invBoxes : List (ChartBox n k)),
    0 < ε ∧
      (∀ B ∈ fwdBoxes, BoxMapsInto (fun s => (Φ.fam s).toFun) B) ∧
      (∀ B ∈ invBoxes, BoxMapsInto (fun s => (Φ.fam s).invFun) B) ∧
      ∀ Ψ : SmoothDiffFamily n k, InCInftyNhds Φ Ψ r ε fwdBoxes invBoxes → Ψ ∈ G

/-- Density in the `C^infty` topology on smooth `k`-parameter families in `Diff(CP^n)`. -/
def IsCInftyDense (n k : ℕ) (G : Set (SmoothDiffFamily n k)) : Prop :=
  ∀ (Φ : SmoothDiffFamily n k) (r : ℕ) (ε : ℝ) (fwdBoxes invBoxes : List (ChartBox n k)),
    0 < ε →
      (∀ B ∈ fwdBoxes, BoxMapsInto (fun s => (Φ.fam s).toFun) B) →
      (∀ B ∈ invBoxes, BoxMapsInto (fun s => (Φ.fam s).invFun) B) →
      ∃ Ψ ∈ G, InCInftyNhds Φ Ψ r ε fwdBoxes invBoxes

/-- Smooth `k`-parameter families avoiding `E <= Diff(CP^n)` throughout `[0, 1]^k`. -/
def familyAvoids (n k : ℕ) (E : Set (DiffCP n)) : Set (SmoothDiffFamily n k) :=
  {Φ | ∀ s ∈ paramCube k, Φ.fam s ∉ E}

/-- `E <= Diff(CP^n)` has codimension at least `d` in `Diff(CP^n)` if for every `k < d`, a
`C^infty`-open and `C^infty`-dense set of smooth `k`-parameter families avoids `E`. -/
def HasCodimAtLeast (n d : ℕ) (E : Set (DiffCP n)) : Prop :=
  ∀ k : ℕ, k < d →
    ∃ G : Set (SmoothDiffFamily n k),
      G ⊆ familyAvoids n k E ∧ IsCInftyOpen n k G ∧ IsCInftyDense n k G

/-- `E <= Diff(CP^n)` has codimension strictly greater than `c` in `Diff(CP^n)`. -/
def HasCodimGt (n c : ℕ) (E : Set (DiffCP n)) : Prop :=
  ∃ d : ℕ, c < d ∧ HasCodimAtLeast n d E

/-- An open cover of a topological space `X`. -/
structure OpenCover (X : Type) [TopologicalSpace X] where
  Idx : Type
  set : Idx → Set X
  isOpen : ∀ a : Idx, IsOpen (set a)
  covers : ∀ x : X, ∃ a : Idx, x ∈ set a

/-- Non-emptiness of the nerve simplex corresponding to `sigma`. -/
def SimplexNonempty {X : Type} [TopologicalSpace X] (U : OpenCover X) {m : ℕ}
    (σ : Fin m → U.Idx) : Prop :=
  (⋂ a : Fin m, U.set (σ a)).Nonempty

/-- Cech coboundary operator on rational `q`-cochains. -/
def cechDiff {I : Type} {q : ℕ} (c : (Fin (q + 1) → I) → ℚ) (σ : Fin (q + 2) → I) : ℚ :=
  ∑ a : Fin (q + 2), (-1 : ℚ) ^ (a : ℕ) * c (σ ∘ a.succAbove)

/-- A rational Cech `2`-cocycle on a topological space `X`. -/
structure CechCocycle2 (X : Type) [TopologicalSpace X] where
  cover : OpenCover X
  val : (Fin 3 → cover.Idx) → ℚ
  isCocycle : ∀ σ : Fin 4 → cover.Idx, SimplexNonempty cover σ → cechDiff val σ = 0

/-- A rational `2`-cochain on `W` is a `2`-coboundary on non-empty nerve `2`-simplices. -/
def IsCechCoboundary2 {X : Type} [TopologicalSpace X] (W : OpenCover X)
    (z : (Fin 3 → W.Idx) → ℚ) : Prop :=
  ∃ b : (Fin 2 → W.Idx) → ℚ, ∀ σ : Fin 3 → W.Idx, SimplexNonempty W σ → z σ = cechDiff b σ

/-- Equality of classes in `H^2(X; Q)` after passing to a common open refinement. -/
def CechEquiv2 {X : Type} [TopologicalSpace X] (c₁ c₂ : CechCocycle2 X) : Prop :=
  ∃ (W : OpenCover X) (r₁ : W.Idx → c₁.cover.Idx) (r₂ : W.Idx → c₂.cover.Idx),
    (∀ w : W.Idx, W.set w ⊆ c₁.cover.set (r₁ w)) ∧
      (∀ w : W.Idx, W.set w ⊆ c₂.cover.set (r₂ w)) ∧
      IsCechCoboundary2 W (fun σ => c₁.val (r₁ ∘ σ) - c₂.val (r₂ ∘ σ))

/-- A Cech `2`-cocycle represents the zero class in `H^2(X; Q)`. -/
def IsCechZero2 {X : Type} [TopologicalSpace X] (c : CechCocycle2 X) : Prop :=
  ∃ (W : OpenCover X) (r : W.Idx → c.cover.Idx),
    (∀ w : W.Idx, W.set w ⊆ c.cover.set (r w)) ∧ IsCechCoboundary2 W (fun σ => c.val (r ∘ σ))

/-- Scalar multiplication of a rational Cech `2`-cocycle by `q in Q`. -/
def cechSmul2 {X : Type} [TopologicalSpace X] (q : ℚ) (c : CechCocycle2 X) : CechCocycle2 X where
  cover := c.cover
  val σ := q * c.val σ
  isCocycle σ hσ :=
    ((Finset.sum_congr rfl fun (a : Fin 4) _ =>
          mul_left_comm ((-1 : ℚ) ^ (a : ℕ)) q (c.val (σ ∘ a.succAbove))).trans
        (Finset.mul_sum Finset.univ
          (fun a : Fin 4 => (-1 : ℚ) ^ (a : ℕ) * c.val (σ ∘ a.succAbove)) q).symm).trans
      ((congrArg (q * ·) (c.isCocycle σ hσ)).trans (mul_zero q))

/-- `u` represents a generator of the one-dimensional rational cohomology `H^2(X; Q)`. -/
def IsH2Generator {X : Type} [TopologicalSpace X] (u : CechCocycle2 X) : Prop :=
  ¬ IsCechZero2 u ∧ ∀ v : CechCocycle2 X, ∃ q : ℚ, CechEquiv2 v (cechSmul2 q u)

/-- Restriction of a Cech `2`-cocycle to a subspace `S <= X` (pullback along inclusion). -/
def cechRestrict2 {X : Type} [TopologicalSpace X] (S : Set X) (c : CechCocycle2 X) :
    CechCocycle2 S where
  cover :=
    { Idx := c.cover.Idx
      set := fun a => Subtype.val ⁻¹' c.cover.set a
      isOpen := fun a => (c.cover.isOpen a).preimage continuous_subtype_val
      covers := fun x => c.cover.covers x.1 }
  val := c.val
  isCocycle σ := fun ⟨x, hx⟩ =>
    c.isCocycle σ ⟨x.1, Set.mem_iInter.mpr fun a => Set.mem_iInter.mp hx a⟩

/-- The set `E <= Diff(CP^n)` of diffeomorphisms `phi` for which the restriction of `u` in
`H^2(CP^n; Q)` to `Fix(phi)` is non-zero in `H^2(Fix(phi); Q)`. -/
def fixedPointLineSet (n : ℕ) (u : CechCocycle2 (CP n)) : Set (DiffCP n) :=
  {φ | ¬ IsCechZero2 (cechRestrict2 (fixedPointSet n φ) u)}

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ u : CechCocycle2 (CP n), IsH2Generator u →
        HasCodimGt n 2 (fixedPointLineSet n u) := by
  sorry

end OMA.S_mo_93151
