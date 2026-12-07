import OMAStatements.S_mo_352267
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# On the Proportion of Simplicial d-Polytopes on n Labelled Vertices

We resolve the diagonal limit question of Guillermo Pineda-Villavicencio (MathOverflow question
352267, clarified with M. Winter) for the proportion `c_s(n, d) / c(n, d)` of combinatorial types
of simplicial `d`-polytopes among all full-dimensional convex `d`-polytopes on `n` labelled
vertices along `n = d + 3`, and establish the complete labelled enumeration and sharp asymptotic
laws across coranks `n - d in {1, 2, 3}` together with fixed dimension `d = 2`:

1. From first-principles supporting-hyperplane definitions of faces, facets, and combinatorial
   types of full-dimensional convex polytopes in `Fin d -> R`, we prove affine Gale duality in
   arbitrary dimension and corank, equivalence between proper-face affine independence and facet
   cardinality `d`, and the pyramid apex decomposition.
2. We determine the exact labelled counts and limiting proportions for `n = d + 1` (`lim = 1`),
   fixed `d = 2` (`c_s(n, 2) = c(n, 2) = (n - 1)! / 2`, `lim = 1`), and `n = d + 2`
   (`c_s(d + 2, d) = 2^(d + 1) - d - 3`, explicit closed form for `c(d + 2, d)`, and asymptotic
   proportion `(4 / 9) * (2 / 3)^d -> 0`).
3. For `n = d + 3` (`d >= 2`), we prove an exact bijection between labelled combinatorial types
   of apex-free `d`-polytopes on `d + 3` vertices and free `D_{2r}`-orbits (of size `4 r`) of
   contracted two-dimensional standard Gale diagrams, derive explicit closed-form integer formulas
   and real-analytic exponential generating functions for `c_s(d + 3, d)`, apex-free `c_0(d + 3)`,
   and `c(d + 3, d)` via a twisted diameter transfer matrix, and evaluate `d = 2, 3, 4, 5`
   (`c_s = 12, 195, 2145, 23170`; `c_0 = 12, 1155, 36270, 820225`;
   `c = 12, 1227, 44607, 1143397`).
4. Letting `u_*` denote the unique real root of the inverse-Tribonacci cubic `u^3 + u^2 + u = 1`
   (`u_* approx 0.543689012692`), `x_* = log (1 + u_*)`, and `rho_* = x_* / log 2 approx 0.626382`,
   we establish via complex singularity subtraction and Cauchy coefficient bounds the exponential-
   error asymptotics `c_s(d + 3, d) ~ (d + 2)! / (4 * (log 2)^(d + 3))` and
   `c_0(d + 3) ~ (d + 2)! / (4 * x_*^(d + 3))`, the `Poisson(x_*)` pyramid-apex distribution, the
   sharp second-order law
   `c_s(d + 3, d) / c(d + 3, d) =
   (1 / (1 + u_*)) * rho_*^(d + 3) * (1 - x_* / (d + 3) + O((d + 3)^(-2)))`,
   the `d`-th root limit `rho_*`, and `lim_{d -> infty} c_s(d + 3, d) / c(d + 3, d) = 0`.
-/

namespace Mathoverflow352267

/-! ### Public definitions -/

/-- A configuration `x : Fin n -> Fin d -> R` realizes a full-dimensional convex `d`-polytope on
`n` labelled vertices if its affine span is all of `Fin d -> R`, its points are pairwise distinct,
and no point lies in the convex hull of the remaining points. -/
def IsLabelledPolytope {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  affineSpan ℝ (Set.range x) = ⊤ ∧ Function.Injective x ∧
    ∀ i : Fin n, x i ∉ convexHull ℝ (x '' {j : Fin n | j ≠ i})

/-- A vertex subset `F : Finset (Fin n)` is a face of the polytope realized by `x` if some linear
functional obeys the upper bound `alpha` on every vertex and attains `alpha` precisely on `F`
(the zero functional gives both the empty face and the improper face `Finset.univ`). -/
def IsPolytopeFace {n d : ℕ} (x : Fin n → Fin d → ℝ) (F : Finset (Fin n)) : Prop :=
  ∃ (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (α : ℝ),
    (∀ i : Fin n, φ (x i) ≤ α) ∧ ∀ i : Fin n, i ∈ F ↔ φ (x i) = α

/-- The labelled combinatorial type (vertex-face incidence system) of `x`. -/
def faceLattice {n d : ℕ} (x : Fin n → Fin d → ℝ) : Set (Finset (Fin n)) :=
  {F : Finset (Fin n) | IsPolytopeFace x F}

/-- A facet of `x` is an inclusion-maximal proper face of `x`. -/
def IsPolytopeFacet {n d : ℕ} (x : Fin n → Fin d → ℝ) (F : Finset (Fin n)) : Prop :=
  IsPolytopeFace x F ∧ F ≠ Finset.univ ∧
    ∀ G : Finset (Fin n), IsPolytopeFace x G → G ≠ Finset.univ → F ⊆ G → F = G

/-- A realized labelled polytope `x` is simplicial if every proper face is affinely independent. -/
def IsSimplicialPolytope {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  ∀ F : Finset (Fin n), IsPolytopeFace x F → F ≠ Finset.univ →
    AffineIndependent ℝ (fun i : {j : Fin n // j ∈ F} => x i.1)

/-- The set of all combinatorial types of full-dimensional convex `d`-polytopes on `n` labelled
vertices. -/
def labelledPolytopeTypes (n d : ℕ) : Set (Set (Finset (Fin n))) :=
  {L : Set (Finset (Fin n)) |
    ∃ x : Fin n → Fin d → ℝ, IsLabelledPolytope x ∧ faceLattice x = L}

/-- The set of all combinatorial types of simplicial full-dimensional convex `d`-polytopes on `n`
labelled vertices. -/
def labelledSimplicialTypes (n d : ℕ) : Set (Set (Finset (Fin n))) :=
  {L : Set (Finset (Fin n)) |
    ∃ x : Fin n → Fin d → ℝ,
      IsLabelledPolytope x ∧ IsSimplicialPolytope x ∧ faceLattice x = L}

/-- The number `c(n, d)` of combinatorial types of full-dimensional convex `d`-polytopes on `n`
labelled vertices. -/
noncomputable def c (n d : ℕ) : ℕ :=
  (labelledPolytopeTypes n d).ncard

/-- The number `c_s(n, d)` of combinatorial types of simplicial full-dimensional convex
`d`-polytopes on `n` labelled vertices. -/
noncomputable def cs (n d : ℕ) : ℕ :=
  (labelledSimplicialTypes n d).ncard

/-- A vertex `i : Fin n` is a pyramid apex of `x` if the complementary vertex subset
`Finset.univ.erase i` is a face of `x`. -/
def IsPyramidApex {n d : ℕ} (x : Fin n → Fin d → ℝ) (i : Fin n) : Prop :=
  IsPolytopeFace x (Finset.univ.erase i)

/-- The set of pyramid apices of a labelled combinatorial type `L`. -/
def apexSet {n : ℕ} (L : Set (Finset (Fin n))) : Set (Fin n) :=
  {i : Fin n | Finset.univ.erase i ∈ L}

/-- A realized labelled polytope `x` is apex-free (not a pyramid over any proper face) if no
vertex is a pyramid apex. -/
def IsApexFreePolytope {n d : ℕ} (x : Fin n → Fin d → ℝ) : Prop :=
  ∀ i : Fin n, ¬ IsPyramidApex x i

/-- The set of combinatorial types of full-dimensional `d`-polytopes on `n` labelled vertices
having exactly `z` pyramid apices. -/
def labelledPolytopeTypesWithApexCount (n d z : ℕ) : Set (Set (Finset (Fin n))) :=
  {L : Set (Finset (Fin n)) |
    L ∈ labelledPolytopeTypes n d ∧ (apexSet L).ncard = z}

/-- The number of combinatorial types of full-dimensional `d`-polytopes on `n` labelled vertices
with exactly `z` pyramid apices. -/
noncomputable def cWithApexCount (n d z : ℕ) : ℕ :=
  (labelledPolytopeTypesWithApexCount n d z).ncard

/-- The number `c_0(d + 3)` of combinatorial types of apex-free full-dimensional `d`-polytopes on
`d + 3` labelled vertices (indexed by `d` via `cApexFree (d + 3) d`). -/
noncomputable def cApexFree (n d : ℕ) : ℕ :=
  cWithApexCount n d 0

/-- A ray partition `B : ZMod (2 * r) -> Finset (Fin m)` is a contracted two-dimensional standard
Gale diagram on `m` labelled vertices with `r` diameters if `r >= 2`, the sets `B j` partition
`Fin m`, every diameter `{j, j + r}` is occupied, no two cyclically adjacent rays `j, j + 1` are
both empty, and every open semicircle `{j + 1, ..., j + r - 1}` carries at least two labels. -/
def IsStandardGaleDiagram {m : ℕ} (r : ℕ) (B : ZMod (2 * r) → Finset (Fin m)) : Prop :=
  2 ≤ r ∧
    (∀ j₁ j₂ : ZMod (2 * r), j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
    (∀ a : Fin m, ∃ j : ZMod (2 * r), a ∈ B j) ∧
    (∀ j : ZMod (2 * r), (B j).Nonempty ∨ (B (j + (r : ZMod (2 * r)))).Nonempty) ∧
    (∀ j : ZMod (2 * r), (B j).Nonempty ∨ (B (j + 1)).Nonempty) ∧
    ∀ j : ZMod (2 * r),
      2 ≤ ∑ t ∈ Finset.Ico 1 r, (B (j + (t : ZMod (2 * r)))).card

/-- A contracted two-dimensional standard Gale diagram is simplicial if no diameter carries labels
on both opposite rays. -/
def IsSimplicialGaleDiagram {m : ℕ} (r : ℕ) (B : ZMod (2 * r) → Finset (Fin m)) : Prop :=
  IsStandardGaleDiagram r B ∧
    ∀ j : ZMod (2 * r), ¬ ((B j).Nonempty ∧ (B (j + (r : ZMod (2 * r)))).Nonempty)

/-- Two ray partitions indexed by `ZMod (2 * r)` are dihedrally equivalent if they lie in the same
orbit of the dihedral group `D_{2r}` of order `4 r` generated by rotations and reflections. -/
def DihedralGaleEquiv {m r : ℕ} (B₁ B₂ : ZMod (2 * r) → Finset (Fin m)) : Prop :=
  ∃ (s : ZMod (2 * r)) (rev : Bool),
    ∀ j : ZMod (2 * r), B₂ j = B₁ (if rev then s - j else s + j)

/-- The number of labelled contracted two-dimensional standard Gale diagrams on `Fin m` with `r`
diameters (prior to quotienting by the free `D_{2r}`-action of size `4 r`). -/
noncomputable def standardGaleCount (m r : ℕ) : ℕ :=
  {B : ZMod (2 * r) → Finset (Fin m) | IsStandardGaleDiagram r B}.ncard

/-- Stirling numbers of the second kind `S(n, k)`, counting partitions of an `n`-element set into
`k` nonempty blocks. -/
def stirlingSecond : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => stirlingSecond n k + (k + 1) * stirlingSecond n (k + 1)

/-- Explicit closed-form integer formula for `c_s(n, n - 3)` (`n >= 5`). -/
def simplicialCorankThreeFormula (n : ℕ) : ℕ :=
  (stirlingSecond n 3 + Nat.choose n 2 - n * stirlingSecond (n - 1) 2) +
    ∑ m ∈ Finset.Icc 2 ((n - 1) / 2),
      (Nat.factorial (2 * m) / 2) * stirlingSecond n (2 * m + 1)

/-- Closed-form exponential generating function of `c_s(n, n - 3)` (`n >= 5`), defined for
`|x| < log 2`. -/
noncomputable def simplicialCorankThreeEGF (x : ℝ) : ℝ :=
  let u : ℝ := Real.exp x - 1;
  -(1 / 4) * Real.log (2 - Real.exp x) + x / 4 - u / 2 -
    (x / 2) * u ^ 2 + (x ^ 2 / 2) * u - x ^ 3 / 6

/-- Exponential generating coefficients `m! * [x^m] (u + u^2 + u^3)^k` for `u = exp x - 1`,
counting ordered `k`-tuples of nonempty blocks of types `u`, `u^2`, and `u^3` on `m` labels. -/
def tribonacciBlockCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, m =>
      ∑ j ∈ Finset.Icc 1 m,
        Nat.choose m j * (3 ^ j + 2 - 2 * 2 ^ j) * tribonacciBlockCoeff k (m - j)

/-- Explicit closed-form integer formula for the apex-free count `c_0(m) = cApexFree m (m - 3)`
(`m >= 5`). -/
def apexFreeCorankThreeFormula (m : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 1 m, tribonacciBlockCoeff k m / k) / 4 +
    Nat.choose m 2 * (1 + 9 * stirlingSecond (m - 2) 2 + 6 * stirlingSecond (m - 2) 3) -
    (2 ^ (m - 2) + 3 * stirlingSecond m 3 +
      m * (stirlingSecond (m - 1) 2 + 12 * stirlingSecond (m - 1) 3 +
        36 * stirlingSecond (m - 1) 4 + 60 * stirlingSecond (m - 1) 5) +
      6 * Nat.choose m 3)

/-- Explicit closed-form integer formula for `c(n, n - 3)` (`n >= 5`) obtained by binomial
convolution of `apexFreeCorankThreeFormula` over all pyramid-apex sets of size `0 <= z <= n - 5`. -/
def generalCorankThreeFormula (n : ℕ) : ℕ :=
  ∑ z ∈ Finset.range (n - 4), Nat.choose n z * apexFreeCorankThreeFormula (n - z)

/-- The entire `13`-term correction polynomial in `(x, exp x - 1)` accounting for the `r = 1`
trace term and the exact half-plane vertex constraint at `r in {2, 3, 4}`. -/
noncomputable def galeSmallCorrection (x : ℝ) : ℝ :=
  let u : ℝ := Real.exp x - 1;
  -(1 / 2) * u - (1 / 4) * u ^ 2 - (1 / 2) * u ^ 3 -
    x * ((1 / 2) * u ^ 2 + 2 * u ^ 3 + (3 / 2) * u ^ 4 + (1 / 2) * u ^ 5) +
    x ^ 2 * ((1 / 2) * u + (9 / 4) * u ^ 2 + (1 / 2) * u ^ 3) -
    x ^ 3 * (1 / 6 + u) + (1 / 8) * x ^ 4

/-- Closed-form exponential generating function of the apex-free count `c_0(m)` (`m >= 5`),
convergent on `|x| < log (1 + u_*)`. -/
noncomputable def apexFreeCorankThreeEGF (x : ℝ) : ℝ :=
  let u : ℝ := Real.exp x - 1;
  -(1 / 4) * Real.log (1 - u - u ^ 2 - u ^ 3) + x / 4 + galeSmallCorrection x

/-- Closed-form exponential generating function `exp x * C_0(x)` of `c(n, n - 3)` (`n >= 5`),
convergent on `|x| < log (1 + u_*)`. -/
noncomputable def generalCorankThreeEGF (x : ℝ) : ℝ :=
  Real.exp x * apexFreeCorankThreeEGF x

/-- The inverse Tribonacci constant `u_* approx 0.543689012692`, characterized as the unique real
root of `u^3 + u^2 + u = 1`. -/
noncomputable def invTribonacci : ℝ :=
  sInf {u : ℝ | 0 < u ∧ 1 ≤ u + u ^ 2 + u ^ 3}

/-- The dominant exponential generating function singularity `x_* = log (1 + u_*)` of labelled
`(d + 3)`-vertex `d`-polytopes (`x_* approx 0.434175014665`). -/
noncomputable def galeSingularity : ℝ :=
  Real.log (1 + invTribonacci)

/-- The exponential decay base `rho_* = log (1 + u_*) / log 2` of the simplicial proportion
`c_s(d + 3, d) / c(d + 3, d)` (`rho_* approx 0.626382140536`). -/
noncomputable def simplicialRatioBase : ℝ :=
  galeSingularity / Real.log 2

/-- The leading constant prefactor `C_* = 1 / (1 + u_*)` of the simplicial proportion
`c_s(d + 3, d) / c(d + 3, d)` (`C_* approx 0.647798871261`), also equal to the asymptotic
proportion of apex-free `(d + 3)`-vertex `d`-polytopes. -/
noncomputable def simplicialRatioPrefactor : ℝ :=
  1 / (1 + invTribonacci)

section
open Finset Filter Real Nat ZMod Function Metric intervalIntegral Module
private def q0 {k : ℕ} (u v : Fin k → ℝ) : ℝ := ∑ t : Fin k, u t*v t
private theorem qu {k : ℕ} (u v : Fin k → ℝ) : q0 u v = q0 v u := by
 unfold q0; exact sum_congr rfl fun t _ => mul_comm (u t) (v t)
private theorem q01 {k : ℕ} (u₁ u₂ v : Fin k → ℝ) :
 q0 (u₁ + u₂) v = q0 u₁ v + q0 u₂ v := by
 simp [q0,add_mul,sum_add_distrib]
private theorem qr {k : ℕ} (a : ℝ) (u v : Fin k → ℝ) :
 q0 (a • u) v = a * q0 u v := by
 simp [q0,mul_assoc,mul_sum]
private theorem q08 {k : ℕ} {u : Fin k → ℝ} :
 q0 u u = 0 ↔ u = 0 := by
 constructor
 · intro h; funext t
   have e : ∀ s ∈ (univ : Finset (Fin k)), 0 ≤ u s*u s := fun s _ => mul_self_nonneg (u s)
   have i := (sum_eq_zero_iff_of_nonneg e).mp h t (mem_univ t); exact mul_self_eq_zero.mp i
 · rintro rfl; simp [q0]
private theorem q0n {ι : Type*} {k : ℕ} (s : Finset ι) (u : Fin k → ℝ)
 (f : ι → Fin k → ℝ) :
 q0 u (∑ i ∈ s, f i) = ∑ i ∈ s, q0 u (f i) := by
 simp only [q0,Finset.sum_apply,mul_sum]; exact sum_comm
private theorem q2 {k : ℕ} (a : ℝ) (u v : Fin k → ℝ) :
 q0 u (a • v) = a * q0 u v := by
 rw [qu,qr,qu]
private def q1l {d : ℕ} (w : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
 toFun v := q0 w v
 map_add' v₁ v₂ := by rw [qu,q01,qu v₁,qu v₂]
 map_smul' a v := by simp [q2]
private def qm {n d : ℕ} (x : Fin n → Fin d → ℝ) :
 (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ where
 toFun α := (∑ i : Fin n,α i • x i,∑ i : Fin n,α i)
 map_add' α β := by
  ext t <;> simp [add_smul,sum_add_distrib]
 map_smul' c α := by
  ext t <;> simp [mul_smul,mul_sum,smul_sum]
private def qd {n d : ℕ} (x : Fin n → Fin d → ℝ) :
 ((Fin d → ℝ) × ℝ) →ₗ[ℝ] (Fin n → ℝ) where
 toFun p i := q0 p.1 (x i)+p.2
 map_add' p q := by
  funext i; simp [q01]; ring
 map_smul' c p := by
  funext i; simp [qr]; ring
private def q7 {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
 Submodule ℝ (Fin n → ℝ) where
 carrier := {h : Fin n → ℝ | ∀ w ∈ W, q0 h w = 0}
 add_mem' ha hb w hw := by rw [q01,ha w hw,hb w hw,add_zero]
 zero_mem' w _ := by simp [q0]
 smul_mem' c _ ha w hw := by rw [qr,ha w hw,mul_zero]
private theorem qN {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
 finrank ℝ W + finrank ℝ (q7 W) = n := by
 let e : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ W :=
  { toFun := fun h =>
     { toFun := fun w => q0 h w.1
       map_add' := fun w₁ w₂ => by simp [qu h,q01]
       map_smul' := fun c w => by simp [q2] }
    map_add' := fun h₁ h₂ => by ext w; simp [q01]
    map_smul' := fun c h => by ext w; simp [qr] }
 have j : LinearMap.ker e = q7 W := by
  ext h; simp [e,q7,LinearMap.ext_iff]
 have B : finrank ℝ (LinearMap.range e) ≤ finrank ℝ W := by
  calc
   finrank ℝ (LinearMap.range e)
    ≤ finrank ℝ (Module.Dual ℝ W) := Submodule.finrank_le _
   _ = finrank ℝ W := Subspace.dual_finrank_eq
 have o := LinearMap.finrank_range_add_finrank_ker e; rw [finrank_pi,Fintype.card_fin,j] at o
 have D : n ≤ finrank ℝ W+finrank ℝ (q7 W) := by omega
 have i : Disjoint W (q7 W) := by
  rw [Submodule.disjoint_def]; intro w E A; exact q08.mp (A w E)
 have p := Submodule.finrank_sup_add_finrank_inf_eq W (q7 W)
 rw [i.eq_bot,(Submodule.finrank_eq_zero.mpr rfl),add_zero] at p
 have y : finrank ℝ ↥(W ⊔ q7 W) ≤ n := by
  simpa only [finrank_pi,Fintype.card_fin] using Submodule.finrank_le (W ⊔ q7 W)
 omega
private theorem q1G {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
 q7 (q7 W) = W := by
 have e : W ≤ q7 (q7 W) := by
  intro w i h j; rw [qu]; exact j w i
 symm; apply Submodule.eq_of_le_of_finrank_eq e; have o := qN W; have p := qN (q7 W); omega
private theorem q06 {n d : ℕ} (x : Fin n → Fin d → ℝ) :
 LinearMap.range (qd x) = q7 (LinearMap.ker (qm x)) := by
 have o : LinearMap.range (qd x) ≤ q7 (LinearMap.ker (qm x)) := by
  rintro _ ⟨⟨w,α⟩,rfl⟩ β hβ; rw [LinearMap.mem_ker] at hβ
  have y : ∑ i : Fin n, β i • x i = 0 := congrArg Prod.fst hβ
  have A : ∑ i : Fin n, β i = 0 := congrArg Prod.snd hβ
  have j : q0 (qd x (w,α)) β = q0 w (∑ i : Fin n,β i • x i) + α * ∑ i : Fin n, β i := by
   rw [q0n]
   simp only [q0,qd,LinearMap.coe_mk,AddHom.coe_mk,add_mul,sum_add_distrib, mul_sum, Pi.smul_apply,
    smul_eq_mul]
   congr 1
   · exact sum_congr rfl fun i _ => by
      simp only [sum_mul]; exact sum_congr rfl fun t _ => by ring
  rw [j,y,A,mul_zero,add_zero]; simp [q0]
 have e : q7 (LinearMap.range (qd x)) = LinearMap.ker (qm x) := by
  ext β; constructor
  · intro h; rw [LinearMap.mem_ker]; apply Prod.ext
    · funext t; have B := h _ ⟨(Pi.single t 1,0),rfl⟩
      simpa [qm,q0,qd,Pi.single_apply,mul_comm] using B
    · have D := h _ ⟨(0,1),rfl⟩; simpa [qm,q0,qd] using D
  · rintro hβ _ ⟨p,rfl⟩; rw [qu]; exact o ⟨p,rfl⟩ β hβ
 calc
  LinearMap.range (qd x)
   = q7 (q7 (LinearMap.range (qd x))) :=
    (q1G _).symm
  _ = q7 (LinearMap.ker (qm x)) := by rw [e]
private theorem q0d {n d : ℕ} {x : Fin n → Fin d → ℝ}
 (e : affineSpan ℝ (Set.range x) = ⊤) :
 Injective (qd x) := by
 rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]; rintro ⟨w,α⟩ h; rw [LinearMap.mem_ker] at h
 have o : ∀ v ∈ affineSpan ℝ (Set.range x), q0 w v + α = 0 := by
  intro v A; refine affineSpan_induction A (fun _ ⟨i,hi⟩ => hi ▸ congrFun h i) ?_
  intro c u p₁ p₂ hu hp₁ hp₂; change q0 w (c • (u-p₁)+p₂) + α = 0
  have B : q0 w (c • (u-p₁)+p₂) = c*(q0 w u-q0 w p₁)+q0 w p₂ := by
   simp only [q0,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
   rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have y : q0 w u-q0 w p₁ = 0 := by linarith
  rw [B,y,mul_zero,zero_add,hp₂]
 have j : α = 0 := by
  have := o 0 (by rw [e]; trivial)
  simpa [q0] using this
 have D : w = 0 := by
  funext t; have := o (Pi.single t 1) (by rw [e]; trivial)
  simpa [q0,j,Pi.single_apply] using this
 exact Prod.ext D j
private theorem q15 {n d : ℕ} {x : Fin n → Fin d → ℝ}
 (e : affineSpan ℝ (Set.range x) = ⊤) : d + 1 ≤ n := by
 have i := q0d e; have o := LinearMap.finrank_range_of_inj i
 have j := Submodule.finrank_le (LinearMap.range (qd x))
 rw [o,Module.finrank_prod,finrank_pi,Fintype.card_fin,Module.finrank_self,finrank_pi,
  Fintype.card_fin] at j
 exact j
private theorem q1H {n d : ℕ} {x : Fin n → Fin d → ℝ}
 (e : affineSpan ℝ (Set.range x) = ⊤) :
 finrank ℝ (LinearMap.ker (qm x)) = n - (d + 1) := by
 have i := q0d e; have j := LinearMap.finrank_range_of_inj i
 rw [q06,Module.finrank_prod,finrank_pi,Fintype.card_fin, Module.finrank_self] at j
 have o := qN (LinearMap.ker (qm x)); omega
private def qJ {n d k : ℕ} (x : Fin n → Fin d → ℝ) (g : Fin n → Fin k → ℝ) : Prop := (∀ u : Fin k →
 ℝ,(fun i => q0 u (g i)) ∈ LinearMap.ker (qm x)) ∧ (∀ u : Fin k → ℝ,(∀ i : Fin n,q0 u (g i) = 0) → u
 = 0) ∧ ∀ β ∈ LinearMap.ker (qm x), ∃ u : Fin k → ℝ, ∀ i : Fin n, β i = q0 u (g i)
private def qY {n k : ℕ} (g : Fin n → Fin k → ℝ) : Prop := (∀ u : Fin k → ℝ,(∀ i : Fin n,q0 u (g i)
 = 0) → u = 0) ∧ (∑ i : Fin n,g i) = 0 ∧ ∀ u : Fin k → ℝ, u ≠ 0 → 2 ≤ (univ.filter fun i : Fin n =>
 0 < q0 u (g i)).card
private def q03 {n k : ℕ} (g : Fin n → Fin k → ℝ) (C : Finset (Fin n)) : Prop := C.Nonempty ∧ ∃ lam
 : Fin n → ℝ, (∀ i ∈ C,0 < lam i) ∧ ∑ i ∈ C, lam i • g i = 0
private def q0t {n k : ℕ} (g : Fin n → Fin k → ℝ) : Set (Finset (Fin n)) := {F : Finset (Fin n) | F
 = univ ∨ q03 g Fᶜ}
private theorem qs {n d k : ℕ} {x : Fin n → Fin d → ℝ}
 (o : affineSpan ℝ (Set.range x) = ⊤) (B : k = n - (d + 1)) :
 ∃ g : Fin n → Fin k → ℝ, qJ x g := by
 have y : finrank ℝ (LinearMap.ker (qm x)) = finrank ℝ (Fin k → ℝ) := by
  rw [q1H o,finrank_pi,Fintype.card_fin,B]
 let e := LinearEquiv.ofFinrankEq (Fin k → ℝ) (LinearMap.ker (qm x)) y.symm
 refine ⟨fun i t => (e (Pi.single t 1)).1 i,?_,?_,?_⟩
 · intro u; have j : (fun i => q0 u (fun t => (e (Pi.single t 1)).1 i)) = (e u).1 := by
    have A : u = ∑ t : Fin k, u t • Pi.single t (1 : ℝ) := by
     funext s; simp [Pi.single_apply]
    funext i; conv_rhs => rw [A,map_sum]
    simp [q0,map_smul]
   rw [j]; exact (e u).2
 · intro u A; apply e.injective; apply Subtype.ext; funext i
   have p : u = ∑ t : Fin k, u t • Pi.single t (1 : ℝ) := by
    funext s; simp [Pi.single_apply]
   have j : (e u).1 i = q0 u (fun t => (e (Pi.single t 1)).1 i) := by
    conv_lhs => rw [p,map_sum]
    simp [q0,map_smul]
   rw [j,A i,map_zero]
   rfl
 · intro β hβ; refine ⟨e.symm ⟨β,hβ⟩,fun i => ?_⟩
   set u := e.symm ⟨β,hβ⟩; have p : u = ∑ t : Fin k, u t • Pi.single t (1 : ℝ) := by
    funext s; simp [Pi.single_apply]
   have j : (e u).1 i = q0 u (fun t => (e (Pi.single t 1)).1 i) := by
    conv_lhs => rw [p,map_sum]
    simp [q0,map_smul]
   rw [← j]; simp [u]
private theorem qq {ι : Type*} [Fintype ι] [DecidableEq ι]
 {F : Finset ι}
 (h : F ≠ univ) : Fᶜ.Nonempty := by
 by_contra j; rw [not_nonempty_iff_eq_empty] at j; apply h; ext i; simp only [mem_univ,iff_true]
 by_contra e; have : i ∈ Fᶜ := mem_compl.mpr e; simp [j] at this
private theorem q0M {α β : Type*} (s : Finset α)
 (f : α → Set β) (B : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b))
 (A : ∀ a ∈ s, (f a).Finite) :
 (⋃ a ∈ (s : Set α), f a).ncard = ∑ a ∈ s, (f a).ncard := by
 let _ := Classical.decEq α; induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
  have i : a ∈ insert a s := mem_insert_self a s
  have e : ∀ x ∈ s, x ∈ insert a s := fun x j => mem_insert_of_mem j
  have D : (⋃ x ∈ ((insert a s : Finset α) : Set α),f x) = f a ∪ ⋃ x ∈ (s : Set α), f x := by simp
  have p : Disjoint (f a) (⋃ x ∈ (s : Set α),f x) := Set.disjoint_iUnion₂_right.mpr fun x j => B a i
   x (e x j) (fun h => ha (h ▸ j))
  have o : (⋃ x ∈ (s : Set α),f x).Finite := s.finite_toSet.biUnion fun x j => A x (e x j)
  rw [D,Set.ncard_union_eq p (A a i) o,sum_insert ha,ih (fun x j y E => B x (e x j) y (e y E)) (fun
   x j => A x (e x j))]
private theorem q0R {n d k : ℕ} {x : Fin n → Fin d → ℝ} {g : Fin n → Fin k → ℝ}
 (O : qJ x g) (F : Finset (Fin n)) :
 IsPolytopeFace x F ↔ F = univ ∨ q03 g Fᶜ := by
 rcases eq_or_ne F univ with rfl | G
 · refine ⟨fun _ => Or.inl rfl,fun _ => ⟨0,0,fun _ => le_rfl,fun _ => by simp⟩⟩
 · have H : Fᶜ.Nonempty := qq G; simp only [G,false_or]; constructor
   · rintro ⟨vphi,α,M,p⟩; refine ⟨H,fun i => α - vphi (x i),?_,?_⟩
     · intro i B; rw [mem_compl] at B
       exact lt_of_le_of_ne (sub_nonneg.mpr (M i))
        (sub_ne_zero.mpr fun P => B ((p i).mpr P.symm)).symm
     · funext t; have j := O.1 (Pi.single t 1); rw [LinearMap.mem_ker] at j
       have Q : ∑ i : Fin n, g i t • x i = 0 := by
        simpa [qm,q0,Pi.single_apply] using congrArg Prod.fst j
       have S : ∑ i : Fin n, g i t = 0 := by
        simpa [qm,q0,Pi.single_apply] using congrArg Prod.snd j
       have D : ∑ i : Fin n, (α - vphi (x i))*g i t = 0 := by
        have : ∑ i : Fin n, (α - vphi (x i))*g i t = α * (∑ i : Fin n,g i t)-vphi (∑ i : Fin n,g i t
         • x i) := by
         simp only [sub_mul,sum_sub_distrib,mul_sum,map_sum,map_smul,smul_eq_mul]; congr 1
         exact sum_congr rfl fun i _ => mul_comm _ _
        rw [this,Q,S,mul_zero,map_zero,sub_zero]
       have o : ∑ i ∈ Fᶜ, (α - vphi (x i))*g i t = ∑ i : Fin n, (α - vphi (x i))*g i t := by
        refine sum_subset (subset_univ _) fun i _ B => ?_
        rw [mem_compl,Classical.not_not] at B; rw [(p i).mp B,sub_self,zero_mul]
       simpa using o.trans D
   · rintro ⟨_,lam,y,J⟩; let h : Fin n → ℝ := fun i => if i ∈ Fᶜ then lam i else 0
     have e : h ∈ q7 (LinearMap.ker (qm x)) := by
      intro β hβ; obtain ⟨u,T⟩ := O.2.2 β hβ; have : q0 h β = q0 u (∑ i ∈ Fᶜ,lam i • g i) := by
       rw [q0n]; simp only [q0,h,T,ite_mul,zero_mul,sum_ite_mem,univ_inter]
       exact sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply,smul_eq_mul,mul_sum]; exact sum_congr rfl fun _ _ => by ring
      rw [this,J]; simp [q0]
     rw [← q06] at e; obtain ⟨⟨w,α⟩,hw⟩ := e; refine ⟨q1l (-w),α,fun i => ?_,fun i => ?_⟩
     · have B : q0 w (x i) + α = h i := congrFun hw i; have U : 0 ≤ h i := by
        by_cases A : i ∈ Fᶜ
        · dsimp only [h]; rw [if_pos A]; exact (y i A).le
        · dsimp only [h]; rw [if_neg A]
       have N : q0 (-w) (x i) = -q0 w (x i) := by
        simpa using qr (-1 : ℝ) w (x i)
       change q0 (-w) (x i) ≤ α; linarith
     · have B : q0 w (x i) + α = h i := congrFun hw i; have N : q0 (-w) (x i) = -q0 w (x i) := by
        simpa using qr (-1 : ℝ) w (x i)
       change i ∈ F ↔ q0 (-w) (x i) = α
       have K : q0 (-w) (x i) = α ↔ h i = 0 := by constructor <;> intro P <;> linarith
       rw [K]; by_cases A : i ∈ F
       · have V : i ∉ Fᶜ := fun E => (mem_compl.mp E) A; simp [A,h]
       · have E : i ∈ Fᶜ := mem_compl.mpr A; simp [A,h,(y i E).ne']
private theorem qE {n d k : ℕ} {x : Fin n → Fin d → ℝ} {g : Fin n → Fin k → ℝ}
 (e : qJ x g) :
 faceLattice x = q0t g := by
 ext F; exact q0R e F
private theorem qQ {n d k : ℕ} {x : Fin n → Fin d → ℝ}
 {g : Fin n → Fin k → ℝ} (T : IsLabelledPolytope x) (K : qJ x g) :
 qY g := by
 refine ⟨K.2.1,?_,?_⟩
 · funext t; have e := K.1 (Pi.single t 1); rw [LinearMap.mem_ker] at e
   simpa [qm,q0,Pi.single_apply] using congrArg Prod.snd e
 · intro u U; have e := K.1 u; rw [LinearMap.mem_ker] at e
   have V : ∑ i : Fin n, q0 u (g i) • x i = 0 := congrArg Prod.fst e
   have Q : ∑ i : Fin n, q0 u (g i) = 0 := congrArg Prod.snd e
   set P := univ.filter fun i : Fin n => 0 < q0 u (g i); by_contra M
   push Not at M
   have p : P.card = 0 ∨ P.card = 1 := by omega
   rcases p with h0 | E
   · rw [Finset.card_eq_zero] at h0; have A : ∀ i : Fin n, q0 u (g i) ≤ 0 := by
      intro i; by_contra F
      push Not at F
      have : i ∈ P := mem_filter.mpr ⟨mem_univ i,F⟩; simp [h0] at this
     have G : ∀ i : Fin n, q0 u (g i) = 0 := by
      intro i
      have o : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ -q0 u (g j) := fun j _ => neg_nonneg.mpr (A j)
      have N : ∑ j : Fin n, -q0 u (g j) = 0 := by simp [Q]
      exact neg_eq_zero.mp ((sum_eq_zero_iff_of_nonneg o).mp N i (mem_univ i))
     exact U (K.2.1 u G)
   · rw [card_eq_one] at E; obtain ⟨i₀,hi₀⟩ := E
     have hi₀_mem : i₀ ∈ P := hi₀ ▸ mem_singleton_self i₀
     have hi₀_pos : 0 < q0 u (g i₀) := (mem_filter.mp hi₀_mem).2
     have A : ∀ j : Fin n, j ≠ i₀ → q0 u (g j) ≤ 0 := by
      intro j H; by_contra F
      push Not at F
      have : j ∈ P := mem_filter.mpr ⟨mem_univ j,F⟩; rw [hi₀,mem_singleton] at this; exact H this
     let S : Finset (Fin n) := univ.erase i₀
     let w : Fin n → ℝ := fun j => (-q0 u (g j))/q0 u (g i₀)
     have B : ∀ j ∈ S, 0 ≤ w j := fun j H => div_nonneg (neg_nonneg.mpr (A j (Finset.ne_of_mem_erase
      H))) hi₀_pos.le
     have y : ∑ j ∈ S, w j = 1 := by
      change (∑ j ∈ S,-q0 u (g j)/q0 u (g i₀)) = 1; rw [← sum_div,div_eq_iff hi₀_pos.ne',one_mul]
      have := add_sum_erase univ (fun j => q0 u (g j)) (mem_univ i₀); rw [Q] at this
      have N : ∑ j ∈ S, -q0 u (g j) = -(∑ j ∈ S,q0 u (g j)) := sum_neg_distrib _; rw [N]; linarith
     have D : ∑ j ∈ S, w j • x j = x i₀ := by
      have := add_sum_erase univ (fun j => q0 u (g j) • x j)
       (mem_univ i₀)
      rw [V] at this
      have O : ∑ j ∈ S, q0 u (g j) • x j = -(q0 u (g i₀) • x i₀) := eq_neg_of_add_eq_zero_right this
      calc
       ∑ j ∈ S, w j • x j
        = (q0 u (g i₀))⁻¹ • ∑ j ∈ S, (-q0 u (g j)) • x j := by
         rw [smul_sum]; exact sum_congr rfl fun j _ => by simp [w,div_eq_inv_mul,mul_smul]
       _ = (q0 u (g i₀))⁻¹ • (q0 u (g i₀) • x i₀) := by
        congr 1; have o : ∑ j ∈ S, (-q0 u (g j)) • x j = -(∑ j ∈ S,q0 u (g j) • x j) := by
         simp [neg_smul,sum_neg_distrib]
        rw [o,O,neg_neg]
       _ = x i₀ := inv_smul_smul₀ hi₀_pos.ne' (x i₀)
     have J : x i₀ ∈ convexHull ℝ (x '' {j : Fin n | j ≠ i₀}) := by
      rw [← D]; refine (convex_convexHull ℝ _).sum_mem B y fun j H => ?_
      exact subset_convexHull ℝ _ ⟨j,Finset.ne_of_mem_erase H,rfl⟩
     exact T.2.2 i₀ J
private theorem qK {n d k : ℕ} {g : Fin n → Fin k → ℝ}
 (p : qY g) (hn : d + 1 + k = n) :
 ∃ x : Fin n → Fin d → ℝ, IsLabelledPolytope x ∧ qJ x g := by
 let γ : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  { toFun := fun u i => q0 u (g i)
    map_add' := fun u₁ u₂ => by funext i; simp [q01]
    map_smul' := fun c u => by funext i; simp [qr] }
 have hγ_inj : Injective γ := by
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]; intro u hu; exact p.1 u fun i => congrFun hu i
 let W := LinearMap.range γ; have aa : finrank ℝ W = k := by
  rw [LinearMap.finrank_range_of_inj hγ_inj,finrank_pi,Fintype.card_fin]
 have B : finrank ℝ (q7 W) = d+1 := by
  have := qN W; omega
 let e : Fin n → ℝ := fun _ => 1; have N : e ≠ 0 := by
  have o : 0 < n := by omega
  intro h0; have : (1 : ℝ) = 0 := congrFun h0 ⟨0,o⟩; norm_num at this
 have D : e ∈ q7 W := by
  rintro _ ⟨u,rfl⟩; have : q0 e (γ u) = q0 u (∑ i : Fin n,g i) := by
   rw [q0n]; simp [q0,e,γ]
  rw [this,p.2.1]; simp [q0]
 let L₁ : Submodule ℝ (q7 W) := Submodule.span ℝ {⟨e,D⟩}
 obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl L₁
 have hL₁_fr : finrank ℝ L₁ = 1 := finrank_span_singleton (Subtype.coe_ne_coe.mp N)
 have O : finrank ℝ Q = d := by
  have := Submodule.finrank_sup_add_finrank_inf_eq L₁ Q
  have a7 : finrank ℝ (⊥ : Submodule ℝ (q7 W)) = 0 := Submodule.finrank_eq_zero.mpr rfl
  rw [hQ.sup_eq_top,hQ.inf_eq_bot,finrank_top,a7,add_zero,B,hL₁_fr] at this; omega
 have ab : finrank ℝ (Fin d → ℝ) = finrank ℝ Q := by
  rw [finrank_pi,Fintype.card_fin,O]
 let Q' : Submodule ℝ (Fin n → ℝ) := Q.map (q7 W).subtype
 have X : finrank ℝ (Fin d → ℝ) = finrank ℝ Q' := by
  rw [finrank_pi,Fintype.card_fin,Submodule.finrank_map_subtype_eq (q7 W) Q, O]
 let G : (Fin d → ℝ) ≃ₗ[ℝ] Q' := LinearEquiv.ofFinrankEq (Fin d → ℝ) Q' X
 let x : Fin n → Fin d → ℝ := fun i s => (G (Pi.single s 1)).1 i
 have y : LinearMap.range (qd x) = q7 W := by
  ext h; simp only [LinearMap.mem_range,Prod.exists]; constructor
  · rintro ⟨w,α,rfl⟩; have ac : qd x (w,α) = (G w).1 + α • e := by
     have hw : w = ∑ s : Fin d, w s • Pi.single s (1 : ℝ) := by
      funext s'; simp [Pi.single_apply]
     funext i; conv_rhs => rw [hw,map_sum]
     simp [qd,q0,x,e,map_smul]
    rw [ac]; have ad : (G w).1 ∈ q7 W := by
     obtain ⟨q,_,ae⟩ := (G w).2; exact ae ▸ q.2
    exact (q7 W).add_mem ad ((q7 W).smul_mem α D)
  · intro hh; have J : (⟨h,hh⟩ : q7 W) ∈ L₁ ⊔ Q := by rw [hQ.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at J; obtain ⟨l,hl,q,hq,af⟩ := J; rw [Submodule.mem_span_singleton] at hl
    obtain ⟨α,rfl⟩ := hl; have ag : q.1 ∈ Q' := ⟨q,hq,rfl⟩; let w := G.symm ⟨q.1,ag⟩
    refine ⟨w,α,?_⟩; have hw : w = ∑ s : Fin d, w s • Pi.single s (1 : ℝ) := by
     funext s'; simp [Pi.single_apply]
    funext i; have ak : (G w).1 i = q.1 i := by simp [w]
    have al : α * 1+q.1 i = h i := by
     have := congrArg (fun v : q7 W => v.1 i) af; simpa [e] using this
    have am : qd x (w,α) i = (G w).1 i + α * 1 := by
     conv_rhs => rw [hw,map_sum]
     simp [qd,q0,x,map_smul]
    linarith
 have F : LinearMap.ker (qm x) = W := by
  have h1 := q06 x; rw [y] at h1; have h2 := congrArg q7 h1; rw [q1G,q1G] at h2; exact h2.symm
 have P : qJ x g := by
  refine ⟨fun u => ?_,p.1,fun β hβ => ?_⟩
  · change γ u ∈ LinearMap.ker (qm x); rw [F]; exact ⟨u,rfl⟩
  · rw [F] at hβ; obtain ⟨u,rfl⟩ := hβ; exact ⟨u,fun _ => rfl⟩
 have a1 : affineSpan ℝ (Set.range x) = ⊤ := by
  by_contra S
  obtain ⟨a0,α,hφ_ne,hφ_eq⟩ :
   ∃ (w : Fin d → ℝ) (α : ℝ), w ≠ 0 ∧ ∀ i : Fin n, q0 w (x i) + α = 0 := by
   have T : (affineSpan ℝ (Set.range x)).direction ≠ ⊤ := by
    intro J; apply S; have o : 0 < n := by omega
    have K : x ⟨0,o⟩ ∈ affineSpan ℝ (Set.range x) := subset_affineSpan ℝ _ ⟨⟨0,o⟩,rfl⟩; ext v
    simp only [AffineSubspace.mem_top,iff_true]
    have hv : v -ᵥ x ⟨0,o⟩ ∈ (affineSpan ℝ (Set.range x)).direction := by
     rw [J]; trivial
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv K
   have H : 0 < finrank ℝ
    (q7 (affineSpan ℝ (Set.range x)).direction) := by
    have Y := Submodule.finrank_lt T; rw [finrank_pi,Fintype.card_fin] at Y
    have := qN (affineSpan ℝ (Set.range x)).direction; omega
   obtain ⟨⟨w,hw⟩,hw_ne⟩ := @exists_ne _ (Module.nontrivial_of_finrank_pos H)
     (0 : q7 (affineSpan ℝ (Set.range x)).direction)
   have o : 0 < n := by omega
   let i₀ : Fin n := ⟨0,o⟩; refine ⟨w,-q0 w (x i₀),Subtype.coe_ne_coe.mpr hw_ne,fun i => ?_⟩
   have U : x i -ᵥ x i₀ ∈ (affineSpan ℝ (Set.range x)).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨i,rfl⟩)
     (subset_affineSpan ℝ _ ⟨i₀,rfl⟩)
   have hd : q0 w (x i-x i₀) = 0 := hw _ U; have : q0 w (x i-x i₀) = q0 w (x i)-q0 w (x i₀) := by
    simp [q0,mul_sub,sum_sub_distrib]
   linarith
  have M : qd x (a0,α) = 0 := funext hφ_eq; have V : Injective (qd x) := by
   have a9 : finrank ℝ (LinearMap.range (qd x)) = finrank ℝ ((Fin d → ℝ) × ℝ) := by
    rw [y,B,Module.finrank_prod,finrank_pi,Fintype.card_fin,Module.finrank_self]
   have aj := LinearMap.finrank_range_add_finrank_ker (qd x)
   have a2 : finrank ℝ (LinearMap.ker (qd x)) = 0 := by omega
   rw [← LinearMap.ker_eq_bot]; exact Submodule.finrank_eq_zero.mp a2
  have : (a0,α) = (0,0) := V (M.trans (map_zero _).symm); exact hφ_ne (congrArg Prod.fst this)
 have A : ∀ i : Fin n, x i ∉ convexHull ℝ (x '' {j : Fin n | j ≠ i}) := by
  intro i K; rw [_root_.convexHull_eq] at K; obtain ⟨ι,s,w,z,a3,E,Z,a4⟩ := K
  choose idx hidx_ne hidx_eq using fun a : {b // b ∈ s} => Z a.1 a.2
  let μ : Fin n → ℝ := fun j => ∑ a : {b // b ∈ s}, if idx a = j then w a.1 else 0
  have hμ_i : μ i = 0 := by
   refine sum_eq_zero fun a _ => if_neg (hidx_ne a)
  have hμ_nn : ∀ j : Fin n, 0 ≤ μ j := fun j => sum_nonneg fun a _ => by
   split_ifs <;> [exact a3 a.1 a.2; exact le_rfl]
  have hμ_sum : ∑ j : Fin n, μ j = 1 := by
   simp only [μ]; rw [sum_comm]; simp only [sum_ite_eq,mem_univ,↓reduceIte]
   rw [← sum_coe_sort s w] at E; exact E
  have hμ_pt : ∑ j : Fin n, μ j • x j = x i := by
   simp only [μ,Finset.sum_smul]; rw [sum_comm]
   have : ∑ a : {b // b ∈ s}, ∑ j : Fin n, (if idx a = j then w a.1 else 0) • x j = ∑ a : {b // b ∈
    s}, w a.1 • z a.1 := by
    refine sum_congr rfl fun a _ => ?_
    simp [hidx_eq a]
   rw [this,sum_coe_sort s (fun b => w b • z b)]
   simpa [Finset.centerMass_eq_of_sum_1 _ _ E] using a4
  let β : Fin n → ℝ := fun j => (if j = i then 1 else 0) - μ j
  have hβ_ker : β ∈ LinearMap.ker (qm x) := by
   rw [LinearMap.mem_ker]; apply Prod.ext
   · simp [qm,β,sub_smul,sum_sub_distrib,hμ_pt]
   · simp [qm,β,sum_sub_distrib,hμ_sum]
  obtain ⟨u,hu⟩ := P.2.2 β hβ_ker; have ah : q0 u (g i) = 1 := by
   have := hu i; simp [β,hμ_i] at this; exact this.symm
  have a5 : u ≠ 0 := by
   rintro rfl; simp [q0] at ah
  have U : (univ.filter fun j : Fin n => 0 < q0 u (g j)) ⊆ {i} := by
   intro j hj; rw [mem_filter] at hj; rw [mem_singleton]; by_contra S
   have : q0 u (g j) = -μ j := by
    have := hu j; simp [β,S] at this; exact this.symm
   linarith [hμ_nn j,hj.2]
  have a6 := card_le_card U; have an := p.2.2 u a5; simp at a6; omega
 have a8 : Injective x := by
  intro i j ai; by_contra S; exact A i (subset_convexHull ℝ _ ⟨j,Ne.symm S,ai.symm⟩)
 exact ⟨x,⟨a1,a8,A⟩,P⟩
private theorem q09 {n d k : ℕ} {x : Fin n → Fin d → ℝ}
 {g : Fin n → Fin k → ℝ} (D : qJ x g) (F : Finset (Fin n)) :
 AffineIndependent ℝ (fun i : {j : Fin n // j ∈ F} => x i.1) ↔ ∀ u : Fin k → ℝ, (∀ j ∈ Fᶜ, q0 u (g
  j) = 0) → u = 0 := by
 rw [affineIndependent_iff]; constructor
 · intro E u B; let s : Finset {j : Fin n // j ∈ F} := univ
   let w : {j : Fin n // j ∈ F} → ℝ := fun i => q0 u (g i.1); have y := D.1 u
   rw [LinearMap.mem_ker] at y; have K : ∑ i : Fin n, q0 u (g i) • x i = 0 := congrArg Prod.fst y
   have M : ∑ i : Fin n, q0 u (g i) = 0 := congrArg Prod.snd y; have o : ∑ i ∈ s, w i = 0 := by
    rw [sum_coe_sort F (fun j => q0 u (g j)),← M]; apply sum_subset (subset_univ _); intro j _ p
    exact B j (mem_compl.mpr p)
   have e : ∑ i ∈ s, w i • x i.1 = 0 := by
    simp only [s,w]; rw [sum_coe_sort F (fun j => q0 u (g j) • x j),← K]
    apply sum_subset (subset_univ _); intro j _ p; rw [B j (mem_compl.mpr p),zero_smul]
   have A := E s w o e; refine D.2.1 u fun j => ?_
   by_cases p : j ∈ F
   · exact A ⟨j,p⟩ (mem_univ _)
   · exact B j (mem_compl.mpr p)
 · intro G s w o e
   let β : Fin n → ℝ := fun j => if p : j ∈ F then if ⟨j,p⟩ ∈ s then w ⟨j,p⟩ else 0 else 0
   have hβ_sum : ∑ j : Fin n, β j = 0 := by
    have : ∑ j : Fin n, β j = ∑ i ∈ s, w i := by
     calc
      ∑ j : Fin n, β j
       = ∑ j ∈ F, β j := (sum_subset (subset_univ _)
        fun j _ p => dif_neg p).symm
      _ = ∑ i ∈ F.attach, if i ∈ s then w i else 0 := by
       rw [← Finset.sum_attach F]; exact sum_congr rfl fun i _ => dif_pos i.2
      _ = ∑ i ∈ s, w i := by
       rw [attach_eq_univ,sum_ite_mem,univ_inter]
    rw [this,o]
   have hβ_pt : ∑ j : Fin n, β j • x j = 0 := by
    have : ∑ j : Fin n, β j • x j = ∑ i ∈ s, w i • x i.1 := by
     calc
      ∑ j : Fin n, β j • x j
       = ∑ j ∈ F, β j • x j := (sum_subset (subset_univ _)
        fun j _ p => by simp [β,p]).symm
      _ = ∑ i ∈ F.attach, (if i ∈ s then w i else 0) • x i.1 := by
       rw [← Finset.sum_attach F]; exact sum_congr rfl fun i _ => by
        dsimp only [β]; rw [dif_pos i.2]
      _ = ∑ i ∈ s, w i • x i.1 := by
       simp only [ite_smul,zero_smul]; rw [attach_eq_univ,sum_ite_mem,univ_inter]
    rw [this,e]
   obtain ⟨u,B⟩ := D.2.2 β (LinearMap.mem_ker.mpr (Prod.ext hβ_pt hβ_sum))
   have H : u = 0 := G u fun j p => by
    have J : j ∉ F := mem_compl.mp p; have := B j; simp [β,J] at this; exact this.symm
   intro i N; have := B i.1; rw [H] at this; simpa [β,i.2,N,q0] using this
private theorem q0q {n d k : ℕ} {x : Fin n → Fin d → ℝ}
 {g : Fin n → Fin k → ℝ} (p : qJ x g) :
 IsSimplicialPolytope x ↔ ∀ C : Finset (Fin n), q03 g C → ∀ u : Fin k → ℝ, (∀ j ∈ C, q0 u (g j) = 0)
  → u = 0 := by
 constructor
 · intro A C y; have e : IsPolytopeFace x Cᶜ := (q0R p Cᶜ).mpr (Or.inr (by simpa using y))
   have i : Cᶜ ≠ univ := by
    intro o; obtain ⟨j,B⟩ := y.1; have : j ∉ C := by
     have : j ∈ Cᶜ := by rw [o]; exact mem_univ j
     exact mem_compl.mp this
    exact this B
   have := (q09 p Cᶜ).mp (A Cᶜ e i); simpa using this
 · intro A F D i; have y : q03 g Fᶜ := ((q0R p F).mp D).resolve_left i; exact (q09 p F).mpr (A Fᶜ y)
private theorem q17 {n k : ℕ} {g : Fin n → Fin k → ℝ}
 {C : Finset (Fin n)} (hC : q03 g C)
 (V : ∀ D : Finset (Fin n), D ⊂ C → ¬ q03 g D) :
 C.card ≤ finrank ℝ (Submodule.span ℝ (g '' (C : Set (Fin n)))) + 1 := by
 by_contra W
 push Not at W
 obtain ⟨_,o,B,a8⟩ := hC; let S := Submodule.span ℝ (g '' (C : Set (Fin n)))
 let N : (C → ℝ) →ₗ[ℝ] S × ℝ :=
  { toFun := fun μ =>
     (⟨∑ j : C,μ j • g j.1, Submodule.sum_mem S fun j _ => S.smul_mem (μ j) (Submodule.subset_span
      ⟨j.1,j.2,rfl⟩)⟩, ∑ j : C, μ j)
    map_add' := fun μ₁ μ₂ => by ext <;> simp [add_smul,sum_add_distrib]
    map_smul' := fun c μ => by ext <;> simp [mul_smul,smul_sum,mul_sum] }
 have A : 0 < finrank ℝ (LinearMap.ker N) := by
  have K := LinearMap.finrank_range_add_finrank_ker N
  have M := Submodule.finrank_le (LinearMap.range N)
  have Z : finrank ℝ (LinearMap.range N) + finrank ℝ (LinearMap.ker N) = C.card := by
   rw [finrank_pi,Fintype.card_coe] at K; exact K
  have a0 : finrank ℝ (LinearMap.range N) ≤ finrank ℝ S+1 := by
   rw [Module.finrank_prod,Module.finrank_self] at M; exact M
  change finrank ℝ S+1 < C.card at W; omega
 obtain ⟨⟨μ,hμ⟩,hμ_ne⟩ := @exists_ne _ (Module.nontrivial_of_finrank_pos A) (0 : LinearMap.ker N)
 rw [LinearMap.mem_ker] at hμ
 have hμ_vec : ∑ j : C, μ j • g j.1 = 0 := congrArg (fun p => p.1.1) hμ
 have hμ_zero : ∑ j : C, μ j = 0 := congrArg Prod.snd hμ
 obtain ⟨j_nz,E⟩ : ∃ j : C, μ j ≠ 0 := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hμ_ne)
 have F : ∃ j : C, 0 < μ j := by
  by_contra hall; push Not at hall
  have X : ∀ j ∈ (univ : Finset C), 0 ≤ -μ j := fun j _ => neg_nonneg.mpr (hall j)
  have hs : ∑ j : C, -μ j = 0 := by rw [sum_neg_distrib,hμ_zero,neg_zero]
  exact E (neg_eq_zero.mp ((sum_eq_zero_iff_of_nonneg X).mp hs j_nz (mem_univ j_nz)))
 have G : ∃ j : C, μ j < 0 := by
  by_contra hall; push Not at hall
  exact E ((sum_eq_zero_iff_of_nonneg fun j _ => hall j).mp hμ_zero j_nz (mem_univ j_nz))
 let Pset : Finset C := univ.filter fun j : C => 0 < μ j; obtain ⟨jp,a1⟩ := F
 obtain ⟨j₀,hj₀P,hj₀_min⟩ := Pset.exists_min_image (fun j => o j.1 / μ j)
  ⟨jp,mem_filter.mpr ⟨mem_univ _,a1⟩⟩
 have hj₀_pos : 0 < μ j₀ := (mem_filter.mp hj₀P).2; let t : ℝ := o j₀.1 / μ j₀
 have y : 0 < t := div_pos (B j₀.1 j₀.2) hj₀_pos; have a2 : ∀ j : C, 0 ≤ o j.1-t * μ j := by
  intro j; by_cases U : 0 < μ j
  · have := (le_div_iff₀ U).mp (hj₀_min j (mem_filter.mpr ⟨mem_univ _,U⟩)); linarith
  · push Not at U
    linarith [mul_nonpos_of_nonneg_of_nonpos y.le U,B j.1 j.2]
 let e : Fin n → ℝ := fun i => if O : i ∈ C then o i-t * μ ⟨i,O⟩ else 0
 let D : Finset (Fin n) := C.filter fun i => 0 < e i; have H : D ⊂ C := by
  rw [ssubset_iff_subset_ne]; refine ⟨filter_subset _ C,fun a3 => ?_⟩
  have hj₀D : j₀.1 ∈ D := by rw [a3]; exact j₀.2
  have a9 : 0 < o j₀.1-t * μ j₀ := by
   simpa [e,j₀.2] using (mem_filter.mp hj₀D).2
  have aa : o j₀.1-t * μ j₀ = 0 := by
   simp [t,div_mul_cancel₀ _ hj₀_pos.ne']
  linarith
 obtain ⟨Y,a4⟩ := G; have Q : D.Nonempty := ⟨Y.1,mem_filter.mpr ⟨Y.2,by
  simp only [e,dif_pos Y.2]; linarith [mul_neg_of_pos_of_neg y a4,B Y.1 Y.2]⟩⟩
 have J : ∑ i ∈ D, e i • g i = 0 := by
  have T : ∑ i ∈ C, e i • g i = 0 := by
   rw [← sum_coe_sort C (fun i => e i • g i)]
   have : ∑ j : C, e j.1 • g j.1 = ∑ j : C, (o j.1-t * μ j) • g j.1 := sum_congr rfl fun j _ => by
    simp [e,j.2]
   rw [this]; simp only [sub_smul,sum_sub_distrib,mul_smul,← smul_sum,hμ_vec,smul_zero, sub_zero]
   rwa [sum_coe_sort C (fun i => o i • g i)]
  rw [← T]; apply sum_subset (filter_subset _ C); intro i O a5
  have a6 : e i ≤ 0 := le_of_not_gt fun U => a5 (mem_filter.mpr ⟨O,U⟩)
  have a7 : 0 ≤ e i := by simpa [e,O] using a2 ⟨i,O⟩
  rw [le_antisymm a6 a7,zero_smul]
 exact V D H ⟨Q,e,fun i O => (mem_filter.mp O).2,J⟩
private theorem q1N {n d : ℕ} {x : Fin n → Fin d → ℝ} {F : Finset (Fin n)}
 (o : IsPolytopeFace x F) (j : F ≠ univ) :
 ∃ G : Finset (Fin n), F ⊆ G ∧ IsPolytopeFacet x G := by
 let _ := Classical.propDecidable
 let S : Finset (Finset (Fin n)) := univ.filter fun G => IsPolytopeFace x G ∧ G ≠ univ ∧ F ⊆ G
 obtain ⟨G,e,i⟩ := S.exists_max_image Finset.card
  ⟨F,mem_filter.mpr ⟨mem_univ _,o,j,Finset.Subset.refl F⟩⟩
 rw [mem_filter] at e; refine ⟨G,e.2.2.2,e.2.1,e.2.2.1,fun H hH hHne hGH => ?_⟩
 exact eq_of_subset_of_card_le hGH
  (i H (mem_filter.mpr ⟨mem_univ _,hH,hHne,e.2.2.2.trans hGH⟩))
private theorem q1I {n k : ℕ} {g : Fin n → Fin k → ℝ}
 {C : Finset (Fin n)} (E : q03 g C) :
 finrank ℝ ↥(Submodule.span ℝ (g '' (C : Set (Fin n)))) < C.card := by
 obtain ⟨⟨j₀,hj₀⟩,lam,hpos,hsum⟩ := E
 let S : Submodule ℝ (Fin k → ℝ) := Submodule.span ℝ (g '' (C : Set (Fin n)))
 let y : (C → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  { toFun := fun μ => ∑ j : C, μ j • g j.1
    map_add' := fun _ _ => by simp [add_smul,sum_add_distrib]
    map_smul' := fun _ _ => by simp [mul_smul,smul_sum] }
 have o : LinearMap.range y = S := le_antisymm
  (by rintro _ ⟨μ,rfl⟩; exact Submodule.sum_mem S fun j _ =>
   S.smul_mem (μ j) (Submodule.subset_span ⟨j.1,j.2,rfl⟩))
  (by rw [Submodule.span_le]; rintro _ ⟨j,hj,rfl⟩
      exact ⟨Pi.single ⟨j,hj⟩ 1,by simp [y,Pi.single_apply]⟩)
 have B : finrank ℝ S+finrank ℝ ↥(LinearMap.ker y) = C.card := by
  have h := LinearMap.finrank_range_add_finrank_ker y; rw [o,finrank_pi,Fintype.card_coe] at h
  exact h
 by_contra A; have D : C.card ≤ finrank ℝ S := not_lt.mp A
 have p : LinearMap.ker y = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
 have e : (fun j : C => lam j.1) ∈ LinearMap.ker y := by
  rw [LinearMap.mem_ker]; change ∑ j : C, lam j.1 • g j.1 = 0
  rwa [sum_coe_sort C (fun i => lam i • g i)]
 rw [p,Submodule.mem_bot] at e; exact (hpos j₀ hj₀).ne' (congrFun e ⟨j₀,hj₀⟩)
private theorem q1n {n k : ℕ} (g : Fin n → Fin k → ℝ)
 (C : Finset (Fin n)) :
 (∀ u : Fin k → ℝ, (∀ j ∈ C, q0 u (g j) = 0) → u = 0) ↔ finrank ℝ ↥(Submodule.span ℝ (g '' (C : Set
  (Fin n)))) = k := by
 set S : Submodule ℝ (Fin k → ℝ) := Submodule.span ℝ (g '' (C : Set (Fin n)))
 refine ⟨fun y => ?_,fun F u A => ?_⟩
 · by_contra B; have E : finrank ℝ S ≤ k := by
    simpa only [finrank_pi,Fintype.card_fin] using Submodule.finrank_le S
   have e : 0 < finrank ℝ ↥(q7 S) := by
    have G := qN S; omega
   obtain ⟨⟨u,A⟩,hu_ne⟩ := @exists_ne _ (Module.nontrivial_of_finrank_pos e) (0 : q7 S)
   exact Subtype.coe_ne_coe.mpr hu_ne
    (y u fun j D => A (g j) (Submodule.subset_span ⟨j,mem_coe.mpr D,rfl⟩))
 · by_contra o; have i : S ≤ LinearMap.ker (q1l u) := by
    rw [Submodule.span_le]; rintro _ ⟨j,D,rfl⟩; exact A j (mem_coe.mp D)
   have p : LinearMap.ker (q1l u) ≠ ⊤ := fun H => o (q08.mp (show u ∈ LinearMap.ker (q1l u) by
    rw [H]; trivial))
   have J : finrank ℝ S ≤ finrank ℝ ↥(LinearMap.ker (q1l u)) := Submodule.finrank_mono i
   have K : finrank ℝ ↥(LinearMap.ker (q1l u)) < k := by
    simpa only [finrank_pi,Fintype.card_fin] using Submodule.finrank_lt p
   omega
private theorem q1w {n d k : ℕ} {x : Fin n → Fin d → ℝ}
 {g : Fin n → Fin k → ℝ} (B : qJ x g) (P : d + 1 + k = n)
 {F : Finset (Fin n)} (E : IsPolytopeFacet x F) :
 d ≤ F.card ∧ (F.card = d ↔ AffineIndependent ℝ (fun i : {j : Fin n // j ∈ F} => x i.1)) := by
 have K : q03 g Fᶜ := ((q0R B F).mp E.1).resolve_left E.2.1
 have o : ∀ D : Finset (Fin n), D ⊂ Fᶜ → ¬ q03 g D := by
  intro D hD hDp; have e : IsPolytopeFace x Dᶜ := (q0R B Dᶜ).mpr (Or.inr (by simpa using hDp))
  have p : Dᶜ ≠ univ := fun y => by
   obtain ⟨j,G⟩ := hDp.1; exact (mem_compl.mp (y ▸ mem_univ j)) G
  have H := E.2.2 Dᶜ e p fun j G => mem_compl.mpr fun J => (mem_compl.mp (hD.subset J)) G
  exact hD.ne (compl_injective (H.symm.trans (compl_compl F).symm))
 have M := q17 K o; have N := q1I K
 set r : ℕ := finrank ℝ ↥(Submodule.span ℝ (g '' ((Fᶜ : Finset (Fin n)) : Set (Fin n))))
 have O : r ≤ k := by
  simpa only [finrank_pi,Fintype.card_fin] using Submodule.finrank_le (Submodule.span ℝ (g '' ((Fᶜ :
   Finset (Fin n)) : Set (Fin n))))
 have A : F.card+Fᶜ.card = n := by simp [Finset.card_add_card_compl]
 refine ⟨by omega,?_⟩
 rw [q09 B,q1n g Fᶜ]; change F.card = d ↔ r = k; omega
private theorem q1e {n d : ℕ} {x : Fin n → Fin d → ℝ} (e : IsLabelledPolytope x)
 {F : Finset (Fin n)} (o : IsPolytopeFacet x F) :
 d ≤ F.card ∧ (F.card = d ↔ AffineIndependent ℝ (fun i : {j : Fin n // j ∈ F} => x i.1)) := by
 have p : d+1 ≤ n := q15 e.1; obtain ⟨g,y⟩ := qs e.1 (rfl : n-(d+1) = n-(d+1))
 exact q1w y (by omega) o
private theorem qv {n d : ℕ} {x : Fin n → Fin d → ℝ}
 (A : IsLabelledPolytope x) :
 IsSimplicialPolytope x ↔ ∀ F : Finset (Fin n), IsPolytopeFacet x F → F.card = d := by
 refine ⟨fun D F e => (q1e A e).2.mpr (D F e.1 e.2.1),fun E F e o => ?_⟩
 obtain ⟨G,p,B⟩ := q1N e o
 let y : {j : Fin n // j ∈ F} ↪ {j : Fin n // j ∈ G} := ⟨fun i => ⟨i.1,p i.2⟩,fun _ _ h =>
  Subtype.ext (by simpa using h)⟩
 exact ((q1e A B).2.mp (E G B)).comp_embedding y
private theorem q1m {n d : ℕ} {x y : Fin n → Fin d → ℝ}
 (i : IsLabelledPolytope x) (j : IsLabelledPolytope y)
 (o : faceLattice x = faceLattice y) :
 IsSimplicialPolytope x ↔ IsSimplicialPolytope y := by
 rw [qv i,qv j]
 have e : ∀ G : Finset (Fin n), IsPolytopeFace x G ↔ IsPolytopeFace y G := fun G => Set.ext_iff.mp o
  G
 simp only [IsPolytopeFacet,e]
private theorem qf {n d k : ℕ} {x : Fin n → Fin d → ℝ}
 {g : Fin n → Fin k → ℝ} (y : qJ x g) (i : Fin n) :
 i ∈ apexSet (faceLattice x) ↔ g i = 0 := by
 change IsPolytopeFace x (univ.erase i) ↔ g i = 0; rw [q0R y]
 have o : univ.erase i ≠ univ := fun h => (notMem_erase i univ) (h.symm ▸ mem_univ i)
 have e : (univ.erase i)ᶜ = ({i} : Finset (Fin n)) := by
  ext j; simp
 simp only [o,false_or,e,q03,singleton_nonempty,true_and,mem_singleton, forall_eq, sum_singleton]
 exact ⟨fun ⟨_,hpos,p⟩ => (smul_eq_zero.mp p).resolve_left hpos.ne', fun p => ⟨fun _ =>
  1,zero_lt_one,by simp [p]⟩⟩
private theorem q1A {n m k : ℕ} {Z : Finset (Fin n)}
 (e : Fin m ≃o {i : Fin n // i ∈ Zᶜ})
 {g : Fin n → Fin k → ℝ} {g₀ : Fin m → Fin k → ℝ}
 (E : ∀ a : Fin m, g (e a).1 = g₀ a) (J : ∀ i ∈ Z, g i = 0) :
 {F : Finset (Fin n) |
  univ.filter (fun a : Fin m => (e a).1 ∈ F) ∈ q0t g₀} =
 q0t g := by
 have y : Injective (fun a : Fin m => (e a).1) := fun _ _ h => e.injective (Subtype.ext h)
 have j : ∀ i ∈ Zᶜ, ∃ a : Fin m, (e a).1 = i := fun i B => ⟨e.symm ⟨i,B⟩,congrArg Subtype.val
  (e.apply_symm_apply ⟨i,B⟩)⟩
 ext F; change (_ ∨ _) ↔ (_ ∨ _); set A : Finset (Fin m) := univ.filter fun a : Fin m => (e a).1 ∈ F
 rcases eq_or_ne A univ with T | K
 · simp only [T,true_or,true_iff]; rcases eq_or_ne F univ with P | M
   · exact Or.inl P
   · refine Or.inr ⟨qq M,fun _ => 1, fun _ _ => zero_lt_one, sum_eq_zero fun i B => ?_⟩
     have p : i ∈ Z := by
      by_contra N; obtain ⟨a,G⟩ := j i (mem_compl.mpr N); have : a ∈ A := T ▸ mem_univ a
      exact (mem_compl.mp B) (G ▸ (mem_filter.mp this).2)
     simp [J i p]
 · have M : F ≠ univ := fun P => K (by ext a; simp [A,P])
   simp only [K,M,false_or]; constructor
   · rintro ⟨⟨a₀,ha₀⟩,lam₀,hpos₀,hsum₀⟩
     have ha₀' : (e a₀).1 ∈ Fᶜ := mem_compl.mpr fun H => (mem_compl.mp ha₀) (mem_filter.mpr
      ⟨mem_univ _,H⟩)
     refine ⟨⟨(e a₀).1,ha₀'⟩, fun i => if B : i ∈ Zᶜ then lam₀ (e.symm ⟨i,B⟩) else 1, ?_, ?_⟩
     · intro i B; by_cases p : i ∈ Zᶜ
       · simp only [dif_pos p]; refine hpos₀ _ (mem_compl.mpr fun H => (mem_compl.mp B) ?_)
         have V := (mem_filter.mp H).2
         rwa [show (e (e.symm ⟨i,p⟩)).1 = i from congrArg Subtype.val (e.apply_symm_apply ⟨i,p⟩)]
          at V
       · simp [p]
     · have D : ∑ i ∈ Fᶜ, (if B : i ∈ Zᶜ then lam₀ (e.symm ⟨i,B⟩) else 1) • g i = ∑ i ∈ Fᶜ.filter (·
        ∈ Zᶜ), (if B : i ∈ Zᶜ then lam₀ (e.symm ⟨i,B⟩) else 1) • g i := by
        symm; apply sum_subset (filter_subset _ _); intro i B N; have p : i ∈ Z := by
         by_contra Q; exact N (mem_filter.mpr ⟨B,mem_compl.mpr Q⟩)
        simp [J i p]
       rw [D,← hsum₀]; symm
       refine sum_bij (fun a _ => (e a).1)
        (fun a G => mem_filter.mpr ⟨mem_compl.mpr fun H => (mem_compl.mp G) (mem_filter.mpr
         ⟨mem_univ _,H⟩), (e a).2⟩)
        (fun _ _ _ _ h => y h)
        (fun i B => by
         obtain ⟨S,p⟩ := mem_filter.mp B; obtain ⟨a,G⟩ := j i p
         exact ⟨a,mem_compl.mpr fun H => (mem_compl.mp S) (G ▸ (mem_filter.mp H).2), G⟩)
        (fun a _ => by simp [(e a).2,E a])
   · rintro ⟨_,lam,U,O⟩; obtain ⟨a₀,ha₀⟩ := qq K
     refine ⟨⟨a₀,ha₀⟩,fun a => lam (e a).1, fun a G => U (e a).1 (mem_compl.mpr fun H =>
      (mem_compl.mp G) (mem_filter.mpr ⟨mem_univ _,H⟩)), ?_⟩
     have D : ∑ i ∈ Fᶜ, lam i • g i = ∑ i ∈ Fᶜ.filter (· ∈ Zᶜ), lam i • g i := by
      symm; apply sum_subset (filter_subset _ _); intro i B N; have p : i ∈ Z := by
       by_contra Q; exact N (mem_filter.mpr ⟨B,mem_compl.mpr Q⟩)
      simp [J i p]
     rw [D] at O; rw [← O]
     exact sum_bij (fun a _ => (e a).1)
      (fun a G => mem_filter.mpr ⟨mem_compl.mpr fun H => (mem_compl.mp G) (mem_filter.mpr ⟨mem_univ
       _,H⟩), (e a).2⟩)
      (fun _ _ _ _ h => y h)
      (fun i B => by
       obtain ⟨S,p⟩ := mem_filter.mp B; obtain ⟨a,G⟩ := j i p
       exact ⟨a,mem_compl.mpr fun H => (mem_compl.mp S) (G ▸ (mem_filter.mp H).2), G⟩)
      (fun a _ => by rw [E a])
private theorem q1x {n d z : ℕ} (Z : Finset (Fin n))
 (hz : Z.card = z) (a5 : z ≤ d) :
 {L : Set (Finset (Fin n)) | L ∈ labelledPolytopeTypes n d ∧ apexSet L = Z}.ncard = cApexFree (n -
  z) (d - z) := by
 let m : ℕ := n-z; have T : Zᶜ.card = m := by
  have := Finset.card_add_card_compl Z; rw [Fintype.card_fin] at this; omega
 let e : Fin m ≃o {i : Fin n // i ∈ Zᶜ} := Zᶜ.orderIsoOfFin T
 have y : Injective (fun a : Fin m => (e a).1) := fun _ _ h => e.injective (Subtype.ext h)
 have p : ∀ i ∈ Zᶜ, ∃ a : Fin m, (e a).1 = i := fun i D => ⟨e.symm ⟨i,D⟩,congrArg Subtype.val
  (e.apply_symm_apply ⟨i,D⟩)⟩
 let B : Set (Finset (Fin m)) → Set (Finset (Fin n)) := fun L₀ => {F : Finset (Fin n) | univ.filter
  (fun a : Fin m => (e a).1 ∈ F) ∈ L₀}
 have N : Set.BijOn B (labelledPolytopeTypesWithApexCount m (d-z) 0)
  {L | L ∈ labelledPolytopeTypes n d ∧ apexSet L = Z} := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨⟨x₀,hx₀,rfl⟩,J⟩; have a6 : (d-z)+1 ≤ m := q15 hx₀.1; let k : ℕ := m-((d-z)+1)
    obtain ⟨g₀,hg₀⟩ := qs hx₀.1 (rfl : k = m-((d-z)+1)); have hv₀ := qQ hx₀ hg₀
    have hg₀_nz : ∀ a : Fin m, g₀ a ≠ 0 := fun a H => by
     have O := (qf hg₀ a).mpr H; rw [Set.ncard_eq_zero] at J; simp [J] at O
    let g : Fin n → Fin k → ℝ := fun i => if D : i ∈ Zᶜ then g₀ (e.symm ⟨i,D⟩) else 0
    have E : ∀ a : Fin m, g (e a).1 = g₀ a := fun a => by
     dsimp only [g]; rw [dif_pos (e a).2]; simp
    have K : ∀ i ∈ Z, g i = 0 := fun i D => dif_neg (fun hc => (mem_compl.mp hc) D)
    have Q : qY g := by
     refine ⟨fun u U => hv₀.1 u fun a => by rw [← E a]; exact U (e a).1,?_,?_⟩
     · have V : ∑ i : Fin n, g i = ∑ i ∈ Zᶜ, g i := (sum_subset (subset_univ _) fun i _ D => by
         rw [mem_compl,Classical.not_not] at D; exact K i D).symm
       rw [V,← sum_coe_sort Zᶜ g,Fintype.sum_equiv e.symm _ g₀ (fun j => by
        dsimp only [g]; rw [dif_pos j.2]; simp),hv₀.2.1]
     · intro u U
       have W : (univ.filter fun a : Fin m => 0 < q0 u (g₀ a)).card = (univ.filter fun i : Fin n =>
        0 < q0 u (g i)).card := card_bij (fun a _ => (e a).1)
         (fun a H => mem_filter.mpr ⟨mem_univ _,by rw [E]; exact (mem_filter.mp H).2⟩)
         (fun _ _ _ _ h => y h)
         (fun i D => by
          have G := (mem_filter.mp D).2; have S : i ∈ Zᶜ := mem_compl.mpr fun hZ => by
           rw [K i hZ] at G; simp [q0] at G
          obtain ⟨a,H⟩ := p i S; exact ⟨a,mem_filter.mpr ⟨mem_univ _,by rwa [← H,E] at G⟩, H⟩)
       rw [← W]; exact hv₀.2.2 u U
    obtain ⟨x,hx,a0⟩ := qK Q (by omega : d+1+k = n)
    have P : B (faceLattice x₀) = faceLattice x := by
     simp only [B,qE a0,qE hg₀]; exact q1A e E K
    refine ⟨⟨x,hx,P.symm⟩,?_⟩; rw [P]; ext i; rw [qf a0]; by_cases D : i ∈ Z
    · change g i = 0 ↔ i ∈ Z; simp [D,K i D]
    · have S : i ∈ Zᶜ := mem_compl.mpr D; change g i = 0 ↔ i ∈ Z; simp [g,D,hg₀_nz]
  · intro L₁ _ L₂ _ h; ext A; have O := Set.ext_iff.mp h (A.image fun a => (e a).1)
    have X :
     univ.filter (fun a : Fin m => (e a).1 ∈ A.image fun b => (e b).1) = A := by
     ext a; simp [y.eq_iff]
    simpa [B,X] using O
  · rintro _ ⟨⟨x,hx,rfl⟩,a1⟩; have a7 : d+1 ≤ n := q15 hx.1; let k : ℕ := n-(d+1)
    obtain ⟨g,hg⟩ := qs hx.1 (rfl : k = n-(d+1)); have hv := qQ hx hg
    have M : ∀ i : Fin n, g i = 0 ↔ i ∈ Z := fun i => by
     rw [← mem_coe,← a1,qf hg]
    let g₀ : Fin m → Fin k → ℝ := fun a => g (e a).1; have hv₀ : qY g₀ := by
     refine ⟨fun u U => hv.1 u fun i => ?_,?_,fun u U => ?_⟩
     · by_cases D : i ∈ Z
       · rw [(M i).mpr D]; simp [q0]
       · obtain ⟨a,H⟩ := p i (mem_compl.mpr D); rw [← H]; exact U a
     · have V : ∑ i : Fin n, g i = ∑ i ∈ Zᶜ, g i := (sum_subset (subset_univ _) fun i _ D => by
         rw [mem_compl,Classical.not_not] at D; exact (M i).mpr D).symm
       have a2 : ∑ i ∈ Zᶜ, g i = ∑ a : Fin m, g₀ a := by
        rw [← sum_coe_sort Zᶜ g]; exact Fintype.sum_equiv e.symm _ g₀ fun j => by simp [g₀]
       rw [← a2,← V,hv.2.1]
     · have W : (univ.filter fun a : Fin m => 0 < q0 u (g₀ a)).card = (univ.filter fun i : Fin n =>
        0 < q0 u (g i)).card := card_bij (fun a _ => (e a).1)
         (fun a H => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp H).2⟩)
         (fun _ _ _ _ h => y h)
         (fun i D => by
          have G := (mem_filter.mp D).2; have S : i ∈ Zᶜ := mem_compl.mpr fun hZ => by
           rw [(M i).mpr hZ] at G; simp [q0] at G
          obtain ⟨a,H⟩ := p i S; refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,H⟩; simpa [g₀,H] using G)
       rw [W]; exact hv.2.2 u U
    have Y : (d-z)+1+k = m := by
     rcases eq_or_ne k 0 with a3 | _
     · exfalso; have a4 : Z = univ := by
        ext i; simp [(M i).mp (funext fun t => Fin.elim0 (a3 ▸ t))]
       have : z = n := by rw [← hz,a4,Finset.card_univ,Fintype.card_fin]
       omega
     · omega
    obtain ⟨x₀,hx₀,htr₀⟩ := qK hv₀ Y; have J : (apexSet (faceLattice x₀)).ncard = 0 := by
     rw [Set.ncard_eq_zero,Set.eq_empty_iff_forall_notMem]; intro a H
     exact (mem_compl.mp (e a).2) ((M (e a).1).mp ((qf htr₀ a).mp H))
    refine ⟨faceLattice x₀,⟨⟨x₀,hx₀,rfl⟩,J⟩,?_⟩; simp only [B,qE htr₀,qE hg]
    exact q1A e (fun _ => rfl) (fun i D => (M i).mpr D)
 exact (Set.ncard_congr (fun L _ => B L) N.mapsTo (fun _ _ h₁ h₂ he => N.injOn h₁ h₂ he) (fun L hL
  => (N.surjOn hL).imp fun _ h => ⟨h.1,h.2⟩)).symm
private theorem q0i {n d z : ℕ} (p : z ≤ d) :
 cWithApexCount n d z = Nat.choose n z * cApexFree (n - z) (d - z) := by
 unfold cWithApexCount labelledPolytopeTypesWithApexCount
 let j : Finset (Fin n) → Set (Set (Finset (Fin n))) := fun Z => {L | L ∈ labelledPolytopeTypes n d
  ∧ apexSet L = (Z : Set (Fin n))}
 let Zs : Finset (Finset (Fin n)) := Finset.powersetCard z univ
 have e : {L | L ∈ labelledPolytopeTypes n d ∧ (apexSet L).ncard = z} = ⋃ Z ∈ (Zs : Set (Finset (Fin
  n))), j Z := by
  ext L; simp only [Set.mem_iUnion,mem_coe,Zs,mem_powersetCard,subset_univ,true_and]; constructor
  · rintro ⟨hL,hc⟩; let Z : Finset (Fin n) := (Set.toFinite (apexSet L)).toFinset
    have i : (Z : Set (Fin n)) = apexSet L := Set.Finite.coe_toFinset _
    have o : Z.card = z := by rw [← Set.ncard_coe_finset,i,hc]
    exact ⟨Z,o,hL,i.symm⟩
  · rintro ⟨Z,o,hL,hZ⟩; exact ⟨hL,by rw [hZ,Set.ncard_coe_finset,o]⟩
 rw [e,q0M Zs j (fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ h₁ h₂ => hne (Finset.coe_injective
  (h₁.2.symm.trans h₂.2))) (fun _ _ => Set.toFinite _)]
 calc
  ∑ Z ∈ Zs, (j Z).ncard
   = ∑ _Z ∈ Zs, cApexFree (n-z) (d-z) :=
    sum_congr rfl fun Z hZ => q1x Z (mem_powersetCard.mp hZ).2 p
  _ = n.choose z*cApexFree (n-z) (d-z) := by
   rw [sum_const,smul_eq_mul,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
private theorem q0G (n d : ℕ) :
 c n d = ∑ z ∈ range (n + 1), cWithApexCount n d z := by
 let i : ℕ → Set (Set (Finset (Fin n))) := fun z => labelledPolytopeTypesWithApexCount n d z
 unfold c cWithApexCount
 have e : labelledPolytopeTypes n d = ⋃ z ∈ (range (n+1) : Set ℕ), i z := by
  ext L; simp only [Set.mem_iUnion,mem_coe,mem_range]
  refine ⟨fun j => ⟨(apexSet L).ncard,?_,j,rfl⟩,fun ⟨_,_,j,_⟩ => j⟩
  have o : (apexSet L).ncard ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ
   _)
  rw [Set.ncard_univ,Nat.card_fin] at o; omega
 rw [e,q0M (range (n+1)) i (fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ h₁ h₂ => hne
  (h₁.2.symm.trans h₂.2)) (fun _ _ => Set.toFinite _)]
private theorem q0H (d : ℕ) :
 cs (d + 1) d = 1 ∧ c (d + 1) d = 1 := by
 let p : Fin (d+1) → Fin 0 → ℝ := fun _ t => Fin.elim0 t
 have o : qY p := ⟨fun _ _ => funext fun t => Fin.elim0 t, funext fun t => Fin.elim0 t, fun u A =>
  absurd (funext fun t => Fin.elim0 t) A⟩
 obtain ⟨x₀,hx₀,htr₀⟩ := qK o (by omega : d+1+0 = d+1)
 have e : ∀ (x : Fin (d+1) → Fin d → ℝ) (g : Fin (d+1) → Fin 0 → ℝ), qJ x g → faceLattice x =
  Set.univ := by
  intro x g y; rw [qE y]; ext F; simp only [Set.mem_univ,iff_true]
  rcases eq_or_ne F univ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨qq h,fun _ => 1,fun _ _ => zero_lt_one, funext fun t => Fin.elim0 t⟩
 have hsimp₀ : IsSimplicialPolytope x₀ := (q0q htr₀).mpr fun _ _ _ _ => funext fun t => Fin.elim0 t
 have i : labelledPolytopeTypes (d+1) d = {Set.univ} := by
  ext L; refine ⟨?_,fun h => by rw [Set.mem_singleton_iff.mp h]; exact ⟨x₀,hx₀,e x₀ p htr₀⟩⟩
  rintro ⟨x,hx,rfl⟩; obtain ⟨g,y⟩ := qs hx.1 (by omega : 0 = d+1-(d+1))
  exact Set.mem_singleton_iff.mpr (e x g y)
 have j : labelledSimplicialTypes (d+1) d = {Set.univ} := by
  ext L; refine ⟨fun ⟨x,hx,_,hL⟩ => i ▸ ⟨x,hx,hL⟩,fun h => ?_⟩
  rw [Set.mem_singleton_iff.mp h]; exact ⟨x₀,hx₀,hsimp₀,e x₀ p htr₀⟩
 unfold cs c; rw [i,j,Set.ncard_singleton]; exact ⟨rfl,rfl⟩
private theorem q1d {m : ℕ} (hm : 4 ≤ m) :
 cApexFree m (m - 2) = 2 ^ (m - 1) - m - 1 ∧ cs m (m - 2) = 2 ^ (m - 1) - m - 1 := by
 let e : Finset (Fin m) → Set (Finset (Fin m)) := fun S => {F | F = univ ∨ ((Fᶜ ∩ S).Nonempty ∧ (Fᶜ
  ∩ Sᶜ).Nonempty)}
 let Good : Finset (Finset (Fin m)) := univ.powerset.filter fun S => 2 ≤ S.card ∧ S.card ≤ m-2
 have M : ∀ (g : Fin m → Fin 1 → ℝ), (∀ i,g i 0 ≠ 0) → ∀ C : Finset (Fin m), C.Nonempty → (q03 g C ↔
  (C ∩ univ.filter fun i => 0 < g i 0).Nonempty ∧ (C ∩ (univ.filter fun i => 0 < g i 0)ᶜ).Nonempty)
  := fun g p C hC => by
  set S := univ.filter fun i => 0 < g i 0; have hn : ∀ i, i ∈ Sᶜ ↔ g i 0 < 0 := fun i => by
   simp only [S,mem_compl,mem_filter,mem_univ,true_and,not_lt]
   exact ⟨fun h => lt_of_le_of_ne h (p i),le_of_lt⟩
  refine ⟨fun ⟨_,w,hwp,hws⟩ => ?_,fun ⟨ha,hb⟩ => ?_⟩
  · have h0 : ∑ i ∈ C, w i*g i 0 = 0 := by simpa using congrFun hws 0
    refine ⟨by by_contra h; linarith [sum_neg (fun i o => mul_neg_of_pos_of_neg
     (hwp i o) ((hn i).mp (mem_compl.mpr fun Y => h ⟨i,mem_inter.mpr ⟨o,Y⟩⟩))) hC], by
      by_contra h; linarith [sum_pos (fun i o => mul_pos
     (hwp i o) (by
      have Y : i ∈ S := by
       by_contra Y; exact h ⟨i,mem_inter.mpr ⟨o,mem_compl.mpr Y⟩⟩
      exact (mem_filter.mp Y).2)) hC]⟩
  · let P := ∑ i ∈ C ∩ S, g i 0; let N := ∑ j ∈ C ∩ Sᶜ, (-g j 0)
    have hP : 0 < P := sum_pos (fun i o => (mem_filter.mp (mem_inter.mp o).2).2) ha
    have hN : 0 < N := sum_pos (fun j Z => neg_pos.mpr ((hn j).mp (mem_inter.mp Z).2)) hb
    refine ⟨hC,fun i => if i ∈ S then N else P, fun i _ => by
     dsimp only; split_ifs <;> positivity, funext fun t => ?_⟩
    fin_cases t; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have h1 : ∑ i ∈ C.filter (· ∈ S), (if i ∈ S then N else P)*g i 0 = N*P := by
     rw [show C.filter (· ∈ S) = C ∩ S by ext i; simp,
      sum_congr rfl fun i o => by rw [if_pos (mem_inter.mp o).2], ← mul_sum]
    have h2 : ∑ j ∈ C.filter (fun j => ¬ j ∈ S), (if j ∈ S then N else P)*g j 0 = -(P*N) := by
     rw [show C.filter (fun j => ¬ j ∈ S) = C ∩ Sᶜ by ext j; simp,
      sum_congr rfl fun j Z => by rw [if_neg (mem_compl.mp (mem_inter.mp Z).2)],
      ← mul_sum, show ∑ j ∈ C ∩ Sᶜ, g j 0 = -N by simp [N,sum_neg_distrib]]; ring
    change ∑ i ∈ C, (if i ∈ S then N else P)*g i 0 = 0
    rw [← sum_filter_add_sum_filter_not C (· ∈ S),h1,h2]; ring
 have B : Fin m := ⟨0,by omega⟩
 have O : ∀ S ∈ Good, ∃ x : Fin m → Fin (m-2) → ℝ, IsLabelledPolytope x ∧ IsSimplicialPolytope x ∧
  (apexSet (faceLattice x)).ncard = 0 ∧ faceLattice x = e S := by
  intro S hS; obtain ⟨h1,h2⟩ := (mem_filter.mp hS).2
  have a0 : Sᶜ.card = m-S.card := by simp [card_compl]
  let g : Fin m → Fin 1 → ℝ := fun i _ => if i ∈ S then (Sᶜ.card : ℝ) else -(S.card : ℝ)
  have p : ∀ i, g i 0 ≠ 0 := fun i => by
   dsimp only [g]; split_ifs
   · exact cast_ne_zero.mpr (by omega)
   · exact neg_ne_zero.mpr (cast_ne_zero.mpr (by omega))
  have T : (univ.filter fun i => 0 < g i 0) = S := by
   ext i; simp only [mem_filter,mem_univ,true_and,g]
   split_ifs with o <;> simp [o,show 0 < Sᶜ.card by omega]
  have ad : ∀ u : Fin 1 → ℝ, (∀ i,q0 u (g i) = 0) → u = 0 := fun u hu => by
   have : u 0*g B 0 = 0 := by simpa [q0] using hu B
   exact funext fun t => by fin_cases t; exact (_root_.mul_eq_zero.mp this).resolve_right (p B)
  have ae : ∑ i : Fin m, g i = 0 := funext fun t => by
   fin_cases t; simp only [Finset.sum_apply,Pi.zero_apply,g]
   rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
   have e1 : univ.filter (· ∈ S) = S := by ext i; simp
   have e2 : univ.filter (fun i => i ∉ S) = Sᶜ := by ext i; simp
   rw [e1,e2,sum_congr rfl (fun _ o => if_pos o),sum_congr rfl (fun _ o => if_neg (mem_compl.mp
    o)),sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  have J : qY g := ⟨ad,ae,fun u hu => by
   have af : u 0 ≠ 0 := fun h => hu (funext fun t => by fin_cases t; exact h)
   rcases lt_or_gt_of_ne af with hl | X
   · have : (univ.filter fun i => 0 < q0 u (g i)) = Sᶜ := by
      ext i; simp only [q0,univ_unique,Fin.default_eq_zero,Fin.isValue,sum_singleton, mem_filter,
       mem_univ, true_and, ← T,mem_compl, not_lt]
      exact ⟨fun h => le_of_lt (neg_of_mul_pos_right h hl.le), fun h => mul_pos_of_neg_of_neg hl
       (lt_of_le_of_ne h (p i))⟩
     rw [this]; omega
   · have : (univ.filter fun i => 0 < q0 u (g i)) = S := by
      ext i; simp only [q0,univ_unique,Fin.default_eq_zero,Fin.isValue,sum_singleton, mem_filter,
       mem_univ, true_and, ← T]
      exact ⟨fun h => pos_of_mul_pos_right h X.le,mul_pos X⟩
     rw [this]; omega⟩
  obtain ⟨x,D,y⟩ := qK (d := m-2) J (by omega); have E : faceLattice x = e S := by
   rw [qE y]; ext F; by_cases K : F = univ
   · simp [q0t,e,K]
   · exact or_congr_right (by rw [M g p Fᶜ (qq K),T])
  have U : apexSet (faceLattice x) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun i o => p i
   (congrFun ((qf y i).mp o) 0)
  have G : IsSimplicialPolytope x := (qv D).mpr
   fun F K => le_antisymm (by
    have a1 : F ∈ e S := E ▸ K.1; obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := a1.resolve_left K.2.1
    have ag : a ≠ b := fun h => mem_compl.mp (mem_inter.mp (h ▸ hb)).2
     (mem_inter.mp ha).2
    have : 2 ≤ Fᶜ.card := one_lt_card.mpr
     ⟨a,(mem_inter.mp ha).1,b,(mem_inter.mp hb).1,ag⟩
    have := card_compl F; simp at this; omega) (q1e D K).1
  exact ⟨x,D,G,by rw [U,Set.ncard_empty],E⟩
 have Q : {L ∈ labelledPolytopeTypes m (m-2) | (apexSet L).ncard = 0} = e '' (Good : Set (Finset
  (Fin m))) := by
  ext L; refine ⟨fun ⟨⟨x,D,hL⟩,hz⟩ => ?_,fun ⟨S,hS,hL⟩ => ?_⟩
  · subst hL; obtain ⟨g,y⟩ := qs (k := 1) D.1 (by omega); have J := qQ D y
    have U : apexSet (faceLattice x) = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hz
    have p : ∀ i, g i 0 ≠ 0 := fun i h => Set.notMem_empty i (U ▸ (qf y i).mpr (funext fun t => by
     fin_cases t; exact h))
    set S := univ.filter fun i => 0 < g i 0; have ah : 2 ≤ S.card := by
     simpa [S,q0] using J.2.2 (fun _ => 1) (fun h => one_ne_zero (congrFun h 0))
    have am : 2 ≤ Sᶜ.card := by
     have h := J.2.2 (fun _ => -1) (fun h => by
      have : (-1 : ℝ) = 0 := congrFun h 0; norm_num at this)
     have he : (univ.filter fun i => 0 < q0 (fun _ : Fin 1 => (-1 : ℝ)) (g i)) = Sᶜ := by
      ext i; simp only [q0,univ_unique,Fin.default_eq_zero,Fin.isValue,sum_singleton, neg_mul,
       one_mul, neg_pos, S, mem_compl,mem_filter, mem_univ, true_and, not_lt]
      exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (p i)⟩
     rwa [he] at h
    have H := card_compl S; simp at H
    refine ⟨S,mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),ah,by omega⟩), ?_⟩
    rw [qE y]; ext F; by_cases K : F = univ
    · simp [q0t,e,K]
    · exact or_congr_right (M g p Fᶜ (qq K)).symm
  · obtain ⟨x,D,_,hz,E⟩ := O S hS; exact ⟨⟨x,D,E.trans hL⟩,hL ▸ E ▸ hz⟩
 have a2 : labelledSimplicialTypes m (m-2) = e '' (Good : Set (Finset (Fin m))) := by
  ext L; refine ⟨fun ⟨x,D,G,hL⟩ => Q ▸ ⟨⟨x,D,hL⟩,?_⟩,fun ⟨S,hS,hL⟩ => ?_⟩
  · subst hL; obtain ⟨g,y⟩ := qs (k := 1) D.1 (by omega); have h0 := (q0q y).mp G
    rw [(Set.ncard_eq_zero (Set.toFinite _)).mpr (Set.eq_empty_iff_forall_notMem.mpr fun i o => by
     have a3 := (qf y i).mp o
     have ai : q03 g {i} := ⟨⟨i,by simp⟩,fun _ => 1,fun _ _ => zero_lt_one,by simp [a3]⟩
     exact one_ne_zero (congrFun (h0 {i} ai (fun _ => 1) (by simp [a3,q0])) 0))]
  · obtain ⟨x,D,G,_,E⟩ := O S hS; exact ⟨x,D,G,E.trans hL⟩
 let G0 := Good.filter (B ∈ ·)
 have a4 : e '' (Good : Set (Finset (Fin m))) = e '' (G0 : Set (Finset (Fin m))) := by
  ext L; simp only [Set.mem_image,mem_coe,G0,mem_filter]
  refine ⟨fun ⟨S,hS,hL⟩ => ?_,fun ⟨S,⟨hS,_⟩,hL⟩ => ⟨S,hS,hL⟩⟩
  by_cases o : B ∈ S
  · exact ⟨S,⟨hS,o⟩,hL⟩
  · have a0 : Sᶜ ∈ Good := by
     obtain ⟨h1,h2⟩ := (mem_filter.mp hS).2
     refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
     simp only [card_compl,Fintype.card_fin]; omega
    refine ⟨Sᶜ,⟨a0,mem_compl.mpr o⟩,(show e Sᶜ = e S from ?_).trans hL⟩
    ext F; simp only [e,compl_compl,and_comm]
 have a5 : Set.InjOn e (G0 : Set (Finset (Fin m))) := fun S₁ h1 S₂ h2 hL => by
  have a6 := (mem_filter.mp h1).2; have a7 := (mem_filter.mp h2).2; ext j; by_cases Z : j = B
  · subst Z; exact iff_of_true a6 a7
  · have a8 : ({B,j}ᶜ ∈ e S₁ ↔ {B,j}ᶜ ∈ e S₂) := by rw [hL]
    have aj : ({B,j}ᶜ : Finset (Fin m)) ≠ univ := fun h => mem_compl.mp (h ▸ mem_univ B) (by simp)
    have hm : ∀ S : Finset (Fin m), B ∈ S → ({B,j}ᶜ ∈ e S ↔ j ∉ S) := fun S o => by
     change ({B,j}ᶜ = univ ∨ _) ↔ _; simp only [aj,false_or,compl_compl]
     refine ⟨fun ⟨_,⟨x,D⟩⟩ => ?_,fun ak => ⟨⟨B,mem_inter.mpr ⟨by simp,o⟩⟩, ⟨j,mem_inter.mpr ⟨by
      simp,mem_compl.mpr ak⟩⟩⟩⟩
     obtain ⟨V,W⟩ := mem_inter.mp D; rcases mem_insert.mp V with rfl | al
     · exact (mem_compl.mp W o).elim
     · rw [mem_singleton.mp al] at W; exact mem_compl.mp W
    exact not_iff_not.mp ((hm S₁ a6).symm.trans (a8.trans (hm S₂ a7)))
 have an : 2*G0.card = Good.card := by
  rw [two_mul,← card_filter_add_card_filter_not (s := Good) (B ∈ ·)]
  congr 1; refine card_bij (fun S _ => Sᶜ) (fun S hS => ?_)
   (fun _ _ _ _ h => compl_inj_iff.mp h) (fun S hS => ⟨Sᶜ,?_,compl_compl S⟩)
  · obtain ⟨X,o⟩ := mem_filter.mp hS; obtain ⟨a,b⟩ := (mem_filter.mp X).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by
     simp [card_compl]; omega⟩, by simp [o]⟩
  · obtain ⟨X,o⟩ := mem_filter.mp hS; obtain ⟨a,b⟩ := (mem_filter.mp X).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by
     simp [card_compl]; omega⟩, by simpa using o⟩
 have ao : Good.card = 2^m-2*m-2 := by
  have A : ∀ k, ((univ : Finset (Fin m)).powerset.filter (·.card = k)).card = m.choose k := fun k =>
   by simp
  have a9 : (univ.powerset \ Good).card = 2*m+2 := by
   have he : univ.powerset \ Good = ((univ.powerset.filter (·.card = 0) ∪ univ.powerset.filter
    (·.card = 1)) ∪ univ.powerset.filter (·.card = m-1)) ∪ univ.powerset.filter (·.card = m) := by
    ext S; simp only [Good,Finset.mem_sdiff,mem_powerset,subset_univ,true_and, mem_filter,
     mem_union]
    have : S.card ≤ m := by simpa using card_le_univ S
    omega
   rw [he]; repeat rw [card_union_of_disjoint (disjoint_left.mpr fun S a b => by
    simp only [mem_union,mem_filter] at a b; omega)]
   have aa : m.choose (m-1) = m := by
    rw [← choose_symm (by omega : m-1 ≤ m),show m-(m-1) = 1 by omega,
     choose_one_right]
   rw [A 0,A 1,A (m-1),A m,choose_zero_right,choose_one_right,aa, choose_self]; omega
  have H := card_sdiff_add_card_eq_card (show Good ⊆ univ.powerset from filter_subset _ _)
  rw [a9,card_powerset,Finset.card_univ,Fintype.card_fin] at H; omega
 have ab : G0.card = 2^(m-1)-m-1 := by
  have : 2^m = 2*2^(m-1) := by rw [← _root_.pow_succ',show m-1+1 = m by omega]
  omega
 have ac : (e '' (Good : Set (Finset (Fin m)))).ncard = 2^(m-1)-m-1 := by
  rw [a4,a5.ncard_image,Set.ncard_coe_finset,ab]
 exact ⟨by unfold cApexFree cWithApexCount labelledPolytopeTypesWithApexCount; rw [Q,ac],
  by unfold cs; rw [a2,ac]⟩
private theorem q0I {d : ℕ} (hd : 2 ≤ d) :
 cs (d + 2) d = 2 ^ (d + 1) - d - 3 ∧ 2 * c (d + 2) d + (d + 4) * 2 ^ (d + 2) = 3 ^ (d + 2) + 1 + (d
  + 2) * (d + 3) := by
 have S := (q1d (by omega : 4 ≤ d+2)).2; rw [show d+2-2 = d by omega,show d+2-1 = d+1 by omega] at S
 refine ⟨by omega,?_⟩
 rw [q0G (d+2) d]; have y : ∀ z : ℕ, d-1 ≤ z → cWithApexCount (d+2) d z = 0 := by
  intro z o; unfold cWithApexCount labelledPolytopeTypesWithApexCount
  rw [Set.ncard_eq_zero,Set.eq_empty_iff_forall_notMem]; rintro _ ⟨⟨x,hx,rfl⟩,T⟩
  obtain ⟨g,hg⟩ := qs hx.1 (by omega : 1 = d+2-(d+1))
  have hv := qQ hx hg; let Sp := univ.filter fun i : Fin (d+2) => 0 < q0 (fun _ => 1) (g i)
  let Sn := univ.filter fun i : Fin (d+2) => 0 < q0 (fun _ => -1) (g i)
  let Sz := (Set.toFinite (apexSet (faceLattice x))).toFinset
  have O : 2 ≤ Sp.card := hv.2.2 (fun _ => 1) fun h => by have := congrFun h 0; norm_num at this
  have hn : 2 ≤ Sn.card := hv.2.2 (fun _ => -1) fun h => by have := congrFun h 0; norm_num at this
  have U : Sz.card = z := by rw [← Set.ncard_coe_finset,Set.Finite.coe_toFinset,T]
  have V : Disjoint Sp Sn := disjoint_left.mpr fun _ W D => by
   have a := (mem_filter.mp W).2; have b := (mem_filter.mp D).2
   simp only [q0,Fin.sum_univ_one,one_mul,neg_one_mul] at a b; linarith
  have X : Disjoint (Sp ∪ Sn) Sz := disjoint_left.mpr fun i W D => by
   have h0 : g i = 0 := (qf hg i).mp ((Set.Finite.mem_toFinset _).mp D)
   rcases mem_union.mp W with h | h <;> (have := (mem_filter.mp h).2; simp [h0,q0] at this)
  have Y : (Sp ∪ Sn ∪ Sz).card ≤ d+2 := by simpa using card_le_univ (Sp ∪ Sn ∪ Sz)
  rw [card_union_of_disjoint X,card_union_of_disjoint V,U] at Y; omega
 have A : ∑ z ∈ range (d+3), cWithApexCount (d+2) d z = ∑ z ∈ range (d-1), (d+2).choose
  z*(2^(d+1-z)-(d+2-z)-1) := by
  rw [← sum_subset (range_mono (by omega : d-1 ≤ d+3)) fun z _ o => y z (by
   rw [mem_range] at o; omega)]
  refine sum_congr rfl fun z o => ?_
  rw [mem_range] at o; rw [q0i (by omega)]; have E := (q1d (by omega : 4 ≤ d+2-z)).1
  rw [show d+2-z-2 = d-z by omega,show d+2-z-1 = d+1-z by omega] at E; rw [E]
 rw [A]; set n : ℕ := d+2; have hn : 4 ≤ n := by omega
 have e : ∀ r : ℕ, 4 ≤ r → r+1 ≤ 2^(r-1) := by
  intro r hr; induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
   rw [show r+1-1 = (r-1)+1 by omega,_root_.pow_succ']; omega
 let f : ℕ → ℤ := fun m => (n.choose m : ℤ)*((2 : ℤ)^m-2*(m : ℤ)-2)
 have B : 2*((∑ z ∈ range (n-3), n.choose z*(2^(n-1-z)-(n-z)-1) : ℕ) : ℤ) = ∑ m ∈ Ico 4 (n+1), f m
  := by
  rw [cast_sum,mul_sum]
  refine sum_bij (fun z _ => n-z)
   (fun z o => by rw [mem_range] at o; rw [mem_Ico]; omega)
   (fun z₁ h₁ z₂ h₂ _ => by rw [mem_range] at h₁ h₂; omega)
   (fun m P => ⟨n-m,mem_range.mpr (by rw [mem_Ico] at P; omega), by rw [mem_Ico] at P; omega⟩)
   (fun z o => ?_)
  rw [mem_range] at o; have F := e (n-z) (by omega); rw [show n-z-1 = n-1-z by omega] at F
  have G : ((2^(n-1-z)-(n-z)-1 : ℕ) : ℤ) = (2 : ℤ)^(n-1-z)-((n-z : ℕ) : ℤ)-1 := by
   rw [Nat.sub_sub,Nat.cast_sub F,Nat.cast_pow,Nat.cast_add]; push_cast; ring
  have T : n.choose (n-z) = n.choose z := choose_symm (by omega)
  have O : (2 : ℤ)^(n-z) = 2*(2 : ℤ)^(n-1-z) := by
   rw [show n-z = (n-1-z)+1 by omega,_root_.pow_succ']
  dsimp only [f]; rw [T,O,Nat.cast_mul,G]; ring
 have Q := Finset.sum_range_add_sum_Ico f (by omega : 4 ≤ n+1)
 have a2 : ∑ m ∈ range 4, f m = -1-2*(n : ℤ)-(n : ℤ)*((n : ℤ)-1) := by
  have a3 : 2*(n.choose 2 : ℤ) = (n : ℤ)*((n : ℤ)-1) := by
   have Z : 2 ∣ n*(n-1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self n)
   have H : 2*n.choose 2 = n*(n-1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' Z
   have J : ((2*n.choose 2 : ℕ) : ℤ) = ((n*(n-1) : ℕ) : ℤ) := congrArg Nat.cast H
   rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)] at J; simpa using J
  simp only [sum_range_succ,sum_range_zero,f,choose_zero_right,choose_one_right]; norm_num; linarith
 have a0 : ∑ m ∈ range (n+1), f m = (3 : ℤ)^n-((n : ℤ)+2)*(2 : ℤ)^n := by
  have h3 : ∑ m ∈ range (n+1), (n.choose m : ℤ)*(2 : ℤ)^m = (3 : ℤ)^n := by
   have p := add_pow (2 : ℤ) 1 n; rw [show (2 : ℤ)+1 = 3 by norm_num] at p
   rw [p]; exact sum_congr rfl fun _ _ => by ring
  have D : ∑ m ∈ range (n+1), (n.choose m : ℤ) = (2 : ℤ)^n := by
   have p := add_pow (1 : ℤ) 1 n; rw [show (1 : ℤ)+1 = 2 by norm_num] at p
   rw [p]; exact sum_congr rfl fun _ _ => by simp
  have P : ∑ m ∈ range (n+1), (n.choose m : ℤ)*(m : ℤ) = (n : ℤ)*(2 : ℤ)^(n-1) := by
   rw [Finset.sum_range_succ']; simp only [CharP.cast_eq_zero,mul_zero,add_zero]
   have j : ∑ k ∈ range n, (n.choose (k+1) : ℤ)*((k+1 : ℕ) : ℤ) = ∑ k ∈ range n, (n :
    ℤ)*((n-1).choose k : ℤ) := sum_congr rfl fun k _ => by
     have hs := Nat.add_one_mul_choose_eq (n-1) k; rw [show n-1+1 = n by omega] at hs
     have K : ((n*(n-1).choose k : ℕ) : ℤ) = ((n.choose (k+1)*(k+1) : ℕ) : ℤ) := congrArg Nat.cast
      hs
     push_cast at K; exact K.symm
   rw [j,← mul_sum]; congr 1; have p := add_pow (1 : ℤ) 1 (n-1)
   rw [show (1 : ℤ)+1 = 2 by norm_num,show n-1+1 = n by omega] at p
   rw [p]; exact sum_congr rfl fun _ _ => by simp
  have M : ∑ m ∈ range (n+1), f m = (∑ m ∈ range (n+1),(n.choose m : ℤ)*(2 : ℤ)^m) - 2*(∑ m ∈ range
   (n+1),(n.choose m : ℤ)*(m : ℤ)) - 2*(∑ m ∈ range (n+1),(n.choose m : ℤ)) := by
   rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
   exact sum_congr rfl fun _ _ => by dsimp only [f]; ring
  have O : (2 : ℤ)^n = 2*(2 : ℤ)^(n-1) := by
   conv_lhs => rw [show n = (n-1)+1 by omega,_root_.pow_succ']
  rw [M,h3,P,D,O]; ring
 have N : (2 * ∑ z ∈ range (n-3), n.choose z*(2^(n-1-z)-(n-z)-1)+(n+2)*2^n : ℤ) = (3 : ℤ)^n+1+(n :
  ℤ)*((n : ℤ)+1) := by
  push_cast at B ⊢; linarith
 have a1 : ∑ z ∈ range (d-1), (d+2).choose z*(2^(d+1-z)-(d+2-z)-1) = ∑ z ∈ range (n-3), n.choose
  z*(2^(n-1-z)-(n-z)-1) := by
  rw [show d-1 = n-3 by omega]; exact sum_congr rfl fun z _ => by rw [show d+1-z = n-1-z by omega]
 rw [a1,show d+4 = n+2 by omega,show d+3 = n+1 by omega]; exact_mod_cast N
private theorem q13 :
 Tendsto
  (fun d : ℕ => ((cs (d + 2) d : ℝ) / (c (d + 2) d : ℝ)) / ((4 / 9 : ℝ) * (2 / 3 : ℝ) ^ d))
  atTop (nhds 1) ∧
 Tendsto (fun d : ℕ => (cs (d + 2) d : ℝ) / (c (d + 2) d : ℝ))
  atTop (nhds 0) := by
 have e : ∀ (p : ℕ) (q : ℝ), 0 ≤ q → q < 1 → Tendsto (fun d : ℕ => (d : ℝ)^p*q^d) atTop (nhds 0) :=
  fun p q H J => tendsto_pow_const_mul_const_pow_of_lt_one p H J
 have B : Tendsto (fun d : ℕ => (cs (d+2) d : ℝ)/(2 : ℝ)^(d+1))
  atTop (nhds 1) := by
  have o : (fun d : ℕ => (cs (d+2) d : ℝ)/(2 : ℝ)^(d+1)) =ᶠ[atTop]
   fun d : ℕ => 1-(1/2)*((d : ℝ)^1*(1/2 : ℝ)^d) - (3/2)*((d : ℝ)^0*(1/2 : ℝ)^d) := by
   filter_upwards [eventually_ge_atTop 3] with d K
   rw [(q0I (by omega)).1]; have M : d+3 ≤ 2^(d+1) := by
    induction d, K using Nat.le_induction with
    | base => norm_num
    | succ _ _ ih => rw [_root_.pow_succ']; omega
   rw [Nat.sub_sub,Nat.cast_sub M]; push_cast; have N : (2 : ℝ)^d ≠ 0 := pow_ne_zero d (by norm_num)
   simp only [one_div,inv_pow,pow_succ,pow_zero,one_mul]; field_simp [N]; ring
  rw [Filter.tendsto_congr' o]
  have O := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((e 1 (1/2) (by norm_num) (by
   norm_num)).const_mul (1/2))).sub
   ((e 0 (1/2) (by norm_num) (by norm_num)).const_mul (3/2))
  have P : (1 : ℝ)-1/2*0-3/2*0 = 1 := by norm_num
  rwa [P] at O
 have D : Tendsto
  (fun d : ℕ => (c (d+2) d : ℝ)/((1/2 : ℝ)*(3 : ℝ)^(d+2)))
  atTop (nhds 1) := by
  have o : (fun d : ℕ => (c (d+2) d : ℝ)/((1/2 : ℝ)*(3 : ℝ)^(d+2)))
   =ᶠ[atTop] fun d : ℕ => 1+((1/9)*((d : ℝ)^2*(1/3 : ℝ)^d) + (5/9)*((d : ℝ)^1*(1/3 : ℝ)^d) +
    (7/9)*((d : ℝ)^0*(1/3 : ℝ)^d)) - ((4/9)*((d : ℝ)^1*(2/3 : ℝ)^d) + (16/9)*((d : ℝ)^0*(2/3 :
    ℝ)^d)) := by
   filter_upwards [eventually_ge_atTop 2] with d K
   have y : 2*(c (d+2) d : ℝ)+((d : ℝ)+4)*(2 : ℝ)^(d+2) = (3 : ℝ)^(d+2)+1+((d : ℝ)+2)*((d : ℝ)+3) :=
    by
    exact_mod_cast (q0I K).2
   have E : (3 : ℝ)^d ≠ 0 := pow_ne_zero d (by norm_num)
   simp only [one_div,inv_pow,div_pow,pow_one,pow_zero,one_mul]
   have Q : (3 : ℝ)^(d+2) = 9*(3 : ℝ)^d := by rw [pow_add]; ring
   have S : (2 : ℝ)^(d+2) = 4*(2 : ℝ)^d := by rw [pow_add]; ring
   rw [Q] at y ⊢; rw [S] at y; have F : ((3 : ℝ)^d)⁻¹ * (3 : ℝ)^d = 1 := inv_mul_cancel₀ E
   have G : (2 : ℝ)^d/(3 : ℝ)^d*(3 : ℝ)^d = (2 : ℝ)^d := div_mul_cancel₀ _ E
   rw [div_eq_iff (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) E))]
   linear_combination (1/2 : ℝ)*y - ((1/2 : ℝ)*(d : ℝ)^2+(5/2 : ℝ)*(d : ℝ)+(7/2 : ℝ))*F + (2*(d :
    ℝ)+8)*G
  rw [Filter.tendsto_congr' o]
  have T := (((e 2 (1/3) (by norm_num) (by norm_num)).const_mul (1/9)).add ((e 1 (1/3) (by norm_num)
   (by norm_num)).const_mul (5/9))).add
   ((e 0 (1/3) (by norm_num) (by norm_num)).const_mul (7/9))
  have U := ((e 1 (2/3) (by norm_num) (by norm_num)).const_mul (4/9)).add
   ((e 0 (2/3) (by norm_num) (by norm_num)).const_mul (16/9))
  have O := ((tendsto_const_nhds (x := (1 : ℝ))).add T).sub U
  have P : (1 : ℝ)+(1/9*0+5/9*0+7/9*0) - (4/9*0+16/9*0) = 1 := by norm_num
  rwa [P] at O
 have i : Tendsto
  (fun d : ℕ => ((cs (d+2) d : ℝ)/(c (d+2) d : ℝ))/((4/9 : ℝ)*(2/3 : ℝ)^d))
  atTop (nhds 1) := by
  have V := B.div D one_ne_zero; rw [div_one] at V; refine V.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d _
  have N : (2 : ℝ)^d ≠ 0 := by positivity
  have E : (3 : ℝ)^d ≠ 0 := by positivity
  dsimp only [Pi.div_apply]
  rw [div_pow,show (2 : ℝ)^(d+1) = 2*(2 : ℝ)^d by rw [pow_succ]; ring,
   show (3 : ℝ)^(d+2) = 9*(3 : ℝ)^d by rw [pow_add]; ring]
  field_simp [N,E]; ring
 refine ⟨i,?_⟩
 have A : Tendsto (fun d : ℕ => (4/9 : ℝ)*(2/3 : ℝ)^d)
  atTop (nhds 0) := by
  have W := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2/3) (by
   norm_num : (2/3 : ℝ) < 1)).const_mul (4/9)
  rwa [mul_zero] at W
 have j := i.mul A; rw [mul_zero] at j; exact j.congr' (by
  filter_upwards [eventually_ge_atTop 0] with d _
  exact div_mul_cancel₀ _ (by positivity))
private theorem qO {k : ℕ} (u v₁ v₂ : Fin k → ℝ) :
 q0 u (v₁ + v₂) = q0 u v₁ + q0 u v₂ := by
 rw [qu,q01,qu v₁,qu v₂]
private def q6 (w : Fin 2 → ℝ) : Fin 2 → ℝ := fun t => if t = 0 then -w 1 else w 0
private theorem q0z (w : Fin 2 → ℝ) :
 q6 w 0 = -w 1 ∧ q6 w 1 = w 0 :=
 ⟨rfl,if_neg (Fin.ne_of_val_ne (by norm_num))⟩
private theorem qF {w : Fin 2 → ℝ} (j : w ≠ 0) :
 0 < q0 (q6 w) (q6 w) := by
 obtain ⟨o,p⟩ := q0z w; rw [q0,Fin.sum_univ_two,o,p]; by_cases e : w 0 = 0
 · have i : w 1 ≠ 0 := fun h => j (funext fun t => by fin_cases t <;> assumption)
   nlinarith [sq_pos_of_ne_zero i]
 · nlinarith [sq_pos_of_ne_zero e]
private theorem qc (w : Fin 2 → ℝ) :
 q0 (q6 w) w = 0 := by
 obtain ⟨e,i⟩ := q0z w; rw [q0,Fin.sum_univ_two,e,i]; ring
private theorem qz {w p q : Fin 2 → ℝ} (G : w ≠ 0)
 (i : q0 w p = q0 w q) (j : q0 (q6 w) p = q0 (q6 w) q) :
 p = q := by
 have e := qF G; obtain ⟨o,y⟩ := q0z w; simp only [q0,Fin.sum_univ_two,o,y] at i j e
 have F : 0 < w 0^2+w 1^2 := by linarith
 have A : (w 0^2+w 1^2)*(p 0-q 0) = 0 := by
  linear_combination w 0*i-w 1*j
 have B : (w 0^2+w 1^2)*(p 1-q 1) = 0 := by
  linear_combination w 1*i+w 0*j
 have D : p 0 = q 0 := sub_eq_zero.mp ((_root_.mul_eq_zero.mp A).resolve_left F.ne')
 have E : p 1 = q 1 := sub_eq_zero.mp ((_root_.mul_eq_zero.mp B).resolve_left F.ne')
 funext t; fin_cases t
 · exact D
 · exact E
private theorem q04 {k : ℕ} (u v₁ v₂ : Fin k → ℝ) :
 q0 u (v₁ - v₂) = q0 u v₁ - q0 u v₂ := by
 simp only [q0,Pi.sub_apply,mul_sub,sum_sub_distrib]
private theorem qw {n : ℕ} {x : Fin n → Fin 2 → ℝ}
 {F : Finset (Fin n)} :
 IsPolytopeFace x F ↔ F = univ ∨ ∃ (w : Fin 2 → ℝ) (α : ℝ), w ≠ 0 ∧ (∀ i ∈ F, q0 w (x i) + α = 0) ∧
  (∀ i ∉ F, q0 w (x i) + α < 0) := by
 constructor
 · rintro ⟨vphi,β,B,e⟩; by_cases J : F = univ
   · exact Or.inl J
   · right; obtain ⟨j₀,hj₀⟩ := qq J; have hj₀n : j₀ ∉ F := mem_compl.mp hj₀
     let w : Fin 2 → ℝ := fun t => vphi (Pi.single t 1)
     have hφ : ∀ v : Fin 2 → ℝ, vphi v = q0 w v := fun v => by
      conv_lhs => rw [show v = ∑ t : Fin 2,v t • Pi.single t 1 by
       funext s; simp [Finset.sum_apply,Pi.single_apply]]
      simp [map_smul,q0,w,mul_comm]
     by_cases D : F = ∅
     · subst D; let w₁ : Fin 2 → ℝ := fun _ => 1
       let S : Finset ℝ := univ.image fun i => q0 w₁ (x i)
       have E : S.Nonempty := ⟨_,mem_image_of_mem _ (mem_univ j₀)⟩
       refine ⟨w₁,-(S.max' E+1), fun h => by have := congrFun h 0; norm_num at this,
        fun _ h => by simp at h, fun i _ => by
         linarith [Finset.le_max' S _ (mem_image_of_mem _ (mem_univ i))]⟩
     · obtain ⟨i₀,hi₀⟩ := nonempty_iff_ne_empty.mpr D; have G : w ≠ 0 := fun H => by
        have y := lt_of_le_of_ne (B j₀) fun A => hj₀n ((e j₀).mpr A); have A := (e i₀).mp hi₀
        rw [hφ,H] at A y; simp [q0] at A y; linarith
       refine ⟨w,-β,G,fun i o => by rw [← hφ,(e i).mp o]; ring,
        fun i o => by
         have y := lt_of_le_of_ne (B i) fun A => o ((e i).mpr A); rw [← hφ]; linarith⟩
 · rintro (rfl | ⟨w,α,_,H,p⟩)
   · exact ⟨0,0,fun _ => le_rfl,fun _ => by simp⟩
   · refine ⟨q1l w,-α,fun i => ?_,fun i => ?_⟩
     · change q0 w (x i) ≤ -α; by_cases o : i ∈ F
       · linarith [H i o]
       · linarith [p i o]
     · change i ∈ F ↔ q0 w (x i) = -α; refine ⟨fun o => by linarith [H i o],fun A => ?_⟩
       by_contra o; linarith [p i o]
private def qh {n : ℕ} (σ : Fin n ≃ Fin n) : Set (Finset (Fin n)) := {F : Finset (Fin n) |
  F = univ ∨ F = ∅ ∨ (∃ i : Fin n,F = {i}) ∨ ∃ k : Fin n, F = {σ k, σ ⟨(k.1+1) % n,mod_lt _
   (pos_of_ne_zero fun h => Fin.elim0 (h ▸ k))⟩}}
private noncomputable def q02 (n : ℕ) (k : Fin n) : Fin 2 → ℝ := fun t => if t = 0 then cos
 (2*Real.pi*(k.1 : ℝ)/(n : ℝ))
  else sin (2*Real.pi*(k.1 : ℝ)/(n : ℝ))
private theorem q0J (n : ℕ) (k : Fin n) (θ : ℝ) :
 q0 (fun t : Fin 2 => if t = 0 then cos θ else sin θ) (q02 n k) = cos (2 * Real.pi * (k.1 : ℝ) / (n
  : ℝ) - θ) := by
 rw [cos_sub]; simp [q0,Fin.sum_univ_two,q02,mul_comm]
private theorem q16 {α β : ℝ} (hα0 : 0 ≤ α) (hα : α < β)
 (hβ : β < 2 * Real.pi - α) :
 cos β < cos α := by
 by_cases e : β ≤ Real.pi
 · exact strictAntiOn_cos (Set.mem_Icc.mpr ⟨hα0,by linarith⟩)
    (Set.mem_Icc.mpr ⟨by linarith,e⟩) hα
 · have i : cos (2*Real.pi - β) = cos β := Real.cos_two_pi_sub β; rw [← i]
   exact strictAntiOn_cos (Set.mem_Icc.mpr ⟨hα0,by linarith⟩)
    (Set.mem_Icc.mpr ⟨by linarith,by linarith⟩) (by linarith)
private theorem q1o {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
 let x : Fin n → Fin 2 → ℝ := fun i => q02 n (σ.symm i)
 (∀ k : Fin n,IsPolytopeFace x {σ k}) ∧
 (∀ k : Fin n,IsPolytopeFace x {σ k,σ ⟨(k.1+1) % n,mod_lt _ (by omega)⟩}) := by
 have e : (0 : ℝ) < n := cast_pos.mpr (by omega); have a4 : 0 < Real.pi := pi_pos; intro x
 let o : Fin n → Fin n := fun k => ⟨(k.1+1) % n,mod_lt _ (by omega)⟩
 have p : ∀ θ : ℝ, (fun t : Fin 2 => if t = 0 then cos θ else sin θ) ≠ 0 := by
  intro θ N; have S : cos θ = 0 := by simpa using congrFun N 0
  have T : sin θ = 0 := by simpa using congrFun N 1
  have O := cos_sq_add_sin_sq θ; rw [S,T] at O; norm_num at O
 refine ⟨fun k => ?_,fun k => ?_⟩
 · let θ : ℝ := 2*Real.pi*(k.1 : ℝ)/(n : ℝ)
   let w : Fin 2 → ℝ := fun t => if t = 0 then cos θ else sin θ
   refine qw.mpr (Or.inr ⟨w,-1,p θ, fun i A => ?_, fun i A => ?_⟩)
   · rw [mem_singleton.mp A]; have U : q0 w (x (σ k)) = cos 0 := by
      simpa [x,w,θ] using q0J n k θ
     rw [U,cos_zero]; ring
   · have V : σ.symm i ≠ k := fun P => A (mem_singleton.mpr (by rw [← P]; simp))
     rw [q0J n (σ.symm i) θ]; have Q : cos (2*Real.pi*((σ.symm i).1 : ℝ)/(n : ℝ) - θ) < cos 0 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne V) with D | D
      · rw [← cos_neg]
        have E : (0 : ℝ) < (k.1 : ℝ)-((σ.symm i).1 : ℝ) := sub_pos.mpr (cast_lt.mpr D)
        have hb : (k.1 : ℝ)-((σ.symm i).1 : ℝ) < (n : ℝ) := by
         linarith [show (k.1 : ℝ) < n from cast_lt.mpr k.2,show (0 : ℝ) ≤ ((σ.symm i).1 : ℝ) from
          cast_nonneg _]
        have F : -(2*Real.pi*((σ.symm i).1 : ℝ)/(n : ℝ) - θ) = 2*Real.pi*((k.1 : ℝ)-((σ.symm i).1 :
         ℝ))/(n : ℝ) := by
         dsimp only [θ]; ring
        rw [F]; refine q16 le_rfl (by positivity) ?_; rw [sub_zero,div_lt_iff₀ e]; nlinarith
      · have E : (0 : ℝ) < ((σ.symm i).1 : ℝ)-(k.1 : ℝ) := sub_pos.mpr (cast_lt.mpr D)
        have hb : ((σ.symm i).1 : ℝ)-(k.1 : ℝ) < (n : ℝ) := by
         linarith [show ((σ.symm i).1 : ℝ) < n from cast_lt.mpr (σ.symm i).2,show (0 : ℝ) ≤ (k.1 :
          ℝ) from cast_nonneg _]
        have F : 2*Real.pi*((σ.symm i).1 : ℝ)/(n : ℝ) - θ = 2*Real.pi*(((σ.symm i).1 : ℝ)-(k.1 :
         ℝ))/(n : ℝ) := by
         dsimp only [θ]; ring
        rw [F]; refine q16 le_rfl (by positivity) ?_; rw [sub_zero,div_lt_iff₀ e]; nlinarith
     rw [cos_zero] at Q; linarith
 · let θ : ℝ := 2*Real.pi*((k.1 : ℝ)+1/2)/(n : ℝ)
   let w : Fin 2 → ℝ := fun t => if t = 0 then cos θ else sin θ
   refine qw.mpr (Or.inr ⟨w,-cos (Real.pi/(n : ℝ)), p θ, fun i A => ?_, fun i A => ?_⟩)
   · rcases mem_insert.mp A with rfl | W
     · have U : q0 w (x (σ k)) = cos (-(Real.pi/(n : ℝ))) := by
        rw [show x (σ k) = q02 n k by simp [x],q0J]
        congr 1; dsimp only [θ]; field_simp [e.ne']; ring
       rw [U,cos_neg]; ring
     · rw [mem_singleton.mp W,show x (σ (o k)) = q02 n (o k) by simp [x], q0J]
       by_cases G : k.1+1 < n
       · have X : ((o k).1 : ℝ) = (k.1 : ℝ)+1 := by simp [o,mod_eq_of_lt G]
         have E : 2*Real.pi*((o k).1 : ℝ)/(n : ℝ) - θ = Real.pi/(n : ℝ) := by
          rw [X]; dsimp only [θ]; field_simp [e.ne']; ring
         rw [E]; ring
       · have B : k.1+1 = n := by have := k.2; omega
         have X : ((o k).1 : ℝ) = 0 := by simp [o,B]
         have Y : (k.1 : ℝ) = (n : ℝ)-1 := by
          have : (k.1 : ℝ)+1 = (n : ℝ) := by exact_mod_cast B
          linarith
         have E : 2*Real.pi*((o k).1 : ℝ)/(n : ℝ) - θ = Real.pi/(n : ℝ)-2*Real.pi := by
          rw [X]; dsimp only [θ]; rw [Y]; field_simp [e.ne']; ring
         rw [E,Real.cos_sub_two_pi]; ring
   · let m := σ.symm i; have Z : m ≠ k := fun P => A (by rw [← P]; simp [m])
     have a0 : m ≠ o k := fun P => A (mem_insert_of_mem (mem_singleton.mpr (by
      change i = σ (o k); rw [← P]; simp [m])))
     rw [show x i = q02 n m from rfl,q0J]; let j : ℕ := (m.1+n-k.1) % n; have H : 2 ≤ j := by
      have := m.2; have := k.2; have a2 : j ≠ 0 := fun N => Z (Fin.ext (by
       dsimp only [j] at N; by_cases J : k.1 ≤ m.1
       · rw [show m.1+n-k.1 = (m.1-k.1)+n by omega,add_mod_right,
          mod_eq_of_lt (by omega)] at N; omega
       · rw [mod_eq_of_lt (by omega : m.1+n-k.1 < n)] at N; omega))
      have a3 : j ≠ 1 := fun D => a0 (Fin.ext (by
       dsimp only [j] at D; dsimp only [o]; by_cases J : k.1 ≤ m.1
       · rw [show m.1+n-k.1 = (m.1-k.1)+n by omega,add_mod_right,
          mod_eq_of_lt (by omega)] at D
         rw [show k.1+1 = m.1 by omega,mod_eq_of_lt m.2]
       · rw [mod_eq_of_lt (by omega : m.1+n-k.1 < n)] at D
         rw [show k.1+1 = m.1+n by omega,add_mod_right,mod_eq_of_lt m.2]))
      omega
     have a1 : j < n := mod_lt _ (by omega); let β : ℝ := 2*Real.pi*((j : ℝ)-1/2)/(n : ℝ)
     have y : cos (2*Real.pi*(m.1 : ℝ)/(n : ℝ) - θ) = cos β := by
      have := m.2; have := k.2; by_cases J : k.1 ≤ m.1
      · have K : (j : ℝ) = (m.1 : ℝ)-(k.1 : ℝ) := by
         have M : j = m.1-k.1 := by
          dsimp only [j]
          rw [show m.1+n-k.1 = (m.1-k.1)+n by omega,add_mod_right,
           mod_eq_of_lt (by omega : m.1-k.1 < n)]
         rw [M,Nat.cast_sub J]
        congr 1; dsimp only [θ,β]; rw [K]; field_simp [e.ne']; ring
      · have K : (j : ℝ) = (m.1 : ℝ)+(n : ℝ)-(k.1 : ℝ) := by
         have M : j = m.1+n-k.1 := mod_eq_of_lt (by omega : m.1+n-k.1 < n)
         rw [M,Nat.cast_sub (by omega),Nat.cast_add]
        have E : 2*Real.pi*(m.1 : ℝ)/(n : ℝ) - θ = β - 2*Real.pi := by
         dsimp only [θ,β]; rw [K]; field_simp [e.ne']; ring
        rw [E,Real.cos_sub_two_pi]
     rw [y]; have a5 : (2 : ℝ) ≤ (j : ℝ) := ofNat_le_cast.mpr H; have a6 : (j : ℝ) ≤ (n : ℝ)-1 := by
      have hc : (j : ℝ) ≤ ((n-1 : ℕ) : ℝ) := cast_le.mpr (by omega)
      rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hc
     have Q : cos β < cos (Real.pi/(n : ℝ)) := by
      refine q16 (by positivity) ?_ ?_
      · dsimp only [β]; rw [div_lt_div_iff_of_pos_right e]; nlinarith
      · dsimp only [β]; have hr : 2*Real.pi-Real.pi/(n : ℝ) = (2*(n : ℝ)-1)*Real.pi/(n : ℝ) := by
         field_simp [e.ne']
        rw [hr,div_lt_div_iff_of_pos_right e]; nlinarith
     linarith
private theorem q1p {n : ℕ} {x : Fin n → Fin 2 → ℝ}
 (hx : IsLabelledPolytope x) {F : Finset (Fin n)}
 (hF : IsPolytopeFace x F) (O : F ≠ univ) :
 F.card ≤ 2 := by
 have E : Injective x := fun i j P => by
  by_contra M; exact hx.2.2 i (subset_convexHull ℝ _ ⟨j,Ne.symm M,P.symm⟩)
 rcases qw.mp hF with h | ⟨w,_,G,h0,_⟩
 · exact absurd h O
 · by_contra a2; obtain ⟨T,H,Q⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ F.card)
   obtain ⟨a,b,c,S,U,V,rfl⟩ := card_eq_three.mp Q; let u : Fin 2 → ℝ := q6 w
   have W : 0 < q0 u u := qF G; have y : a ∈ F := H (by simp); have A : b ∈ F := H (by simp)
   have B : c ∈ F := H (by simp); have e : ∀ i ∈ F, x i = x a+(q0 u (x i-x a)/q0 u u) • u := by
    intro i X; have Y : q0 w (x i-x a) = 0 := by
     rw [q04]; linarith [h0 i X,h0 a y]
    have D : x i-x a = (q0 u (x i-x a)/q0 u u) • u := qz G
      (by rw [Y,q2,qu w u,qc,mul_zero])
      (by rw [q2,div_mul_cancel₀ _ W.ne'])
    funext t; have ht := congrFun D t; simp only [Pi.sub_apply,Pi.add_apply] at ht ⊢; linarith
   let τ : Fin n → ℝ := fun i => q0 u (x i-x a)/q0 u u
   have hτ_inj : ∀ i ∈ F, ∀ j ∈ F, τ i = τ j → i = j := fun i X j hj he => E (by
    rw [e i X,e j hj]; exact congrArg (fun r => x a+r • u) he)
   have o : ∀ p q r : Fin n, p ∈ F → q ∈ F → r ∈ F → τ p < τ q → τ q < τ r → False := by
    intro p q r hp hq hr Z a0; have a1 : q ≠ p := fun h => Z.ne (h ▸ rfl)
    have N : q ≠ r := fun h => a0.ne (h ▸ rfl); let θ : ℝ := (τ r - τ q)/(τ r - τ p)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith); have hθ1 : 0 ≤ 1 - θ := by
     have : 1 - θ = (τ q - τ p)/(τ r - τ p) := by
      dsimp only [θ]; field_simp [show τ r - τ p ≠ 0 by linarith]; ring
     rw [this]; exact div_nonneg (by linarith) (by linarith)
    have J : x q = θ • x p+(1 - θ) • x r := by
     have K : θ * τ p+(1 - θ) * τ r = τ q := by
      dsimp only [θ]; field_simp [show τ r - τ p ≠ 0 by linarith]; ring
     rw [e q hq,e p hp,e r hr]; funext t; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
     linear_combination u t*K.symm
    exact hx.2.2 q (J ▸ (convex_convexHull ℝ _) (subset_convexHull ℝ (x '' {j : Fin n | j ≠ q})
     ⟨p,a1.symm,rfl⟩) (subset_convexHull ℝ (x '' {j : Fin n | j ≠ q}) ⟨r,N.symm,rfl⟩) hθ0 hθ1 (by
     ring))
   rcases lt_or_gt_of_ne (fun h => S (hτ_inj a y b A h)) with h1 | h1 <;> rcases lt_or_gt_of_ne (fun
    h => V (hτ_inj b A c B h)) with h2 | h2 <;> rcases lt_or_gt_of_ne (fun h => U (hτ_inj a y c B
    h)) with h3 | h3
   · exact o a b c y A B h1 h2
   · linarith
   · exact o a c b y B A h3 h2
   · exact o c a b B y A h3 h1
   · exact o b a c A y B h1 h3
   · exact o b c a A B y h2 h3
   · linarith
   · exact o c b a B A y h2 h1
private theorem q1u {n : ℕ} (T : 3 ≤ n)
 {x : Fin n → Fin 2 → ℝ} (O : IsLabelledPolytope x) (i : Fin n) :
 IsPolytopeFace x {i} := by
 let S : Finset (Fin n) := univ.erase i
 let e : (S → ℝ) → (Fin 2 → ℝ) := fun μ => ∑ j : S, μ j • x j.1
 have B : Continuous e := continuous_finsetSum _ fun j _ => (continuous_apply j).smul
  continuous_const
 have D : convexHull ℝ (x '' {j : Fin n | j ≠ i}) = e '' stdSimplex ℝ S := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ((convex_stdSimplex ℝ S).linear_image
     { toFun := e
       map_add' := fun _ _ => by simp [e,add_smul,sum_add_distrib]
       map_smul' := fun _ _ => by simp [e,mul_smul,smul_sum] })
    rintro _ ⟨j,p,rfl⟩; have K : j ∈ S := mem_erase.mpr ⟨p,mem_univ j⟩
    refine ⟨Pi.single ⟨j,K⟩ 1, ⟨fun k => by simp only [Pi.single_apply]; split_ifs <;> norm_num,
      by simp [Pi.single_apply]⟩,
     by simp [e,Pi.single_apply]⟩
  · rintro _ ⟨μ,⟨M,y⟩,rfl⟩
    have G : ∀ j ∈ (univ : Finset S), x j.1 ∈ x '' {k : Fin n | k ≠ i} := fun j _ =>
     ⟨j.1,(mem_erase.mp j.2).1,rfl⟩
    have N := (convex_convexHull ℝ (x '' {k : Fin n | k ≠ i})).centerMass_mem
     (t := (univ : Finset S)) (w := μ) (z := fun j : S => x j.1)
     (fun j _ => M j) (by rw [y]; exact zero_lt_one)
     (fun j p => subset_convexHull ℝ _ (G j p))
    rwa [Finset.centerMass_eq_of_sum_1 _ _ y] at N
 have o : IsClosed (convexHull ℝ (x '' {j : Fin n | j ≠ i})) := by
  rw [D]; exact ((isCompact_stdSimplex ℝ S).image B).isClosed
 obtain ⟨A,_,hφ,E⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) o (O.2.2 i)
 let w : Fin 2 → ℝ := fun t => A (Pi.single t 1)
 have hφ_eq : ∀ v : Fin 2 → ℝ, A v = q0 w v := fun v => by
  have P : v = v 0 • Pi.single 0 1+v 1 • Pi.single 1 1 := by
   funext t; fin_cases t <;> simp
  conv_lhs => rw [P]
  simp [map_add,map_smul,w,q0,Fin.sum_univ_two,mul_comm]
 have F : (univ.erase i).Nonempty := Finset.card_pos.mp (by simp; omega)
 have H : w ≠ 0 := fun Q => by
  obtain ⟨j,p⟩ := F; have J := hφ (x j) (subset_convexHull ℝ _ ⟨j,(mem_erase.mp p).1,rfl⟩)
  rw [hφ_eq,Q] at J E; simp [q0] at J E; linarith
 refine qw.mpr (Or.inr ⟨w,-q0 w (x i),H, fun j p => by rw [mem_singleton.mp p]; ring,
  fun j p => ?_⟩)
 have J := hφ (x j)
  (subset_convexHull ℝ _ ⟨j,fun h => p (mem_singleton.mpr h),rfl⟩)
 rw [hφ_eq] at J E; linarith
private theorem q1Y (u₁ u₂ v : Fin 2 → ℝ) :
 q0 (q6 u₂) u₁ • v = q0 (q6 v) u₁ • u₂ + q0 (q6 u₂) v • u₁ := by
 ext i; fin_cases i <;> simp [q0,q6,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply] <;> ring
private theorem q0K {n : ℕ} (hn : 3 ≤ n)
 {x : Fin n → Fin 2 → ℝ} (hx : IsLabelledPolytope x) :
 ∃ σ : Fin n ≃ Fin n, faceLattice x = qh σ := by
 have a8 : 0 < n := by omega
 let E : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ ∀ k : Fin n, k ≠ i → k ≠ j → 0 < q0 (q6 (x j-x
  i)) (x k-x i)
 have a9 : ∀ i j, ¬ (E i j ∧ E j i) := fun i j ⟨⟨J,H⟩,⟨_,N⟩⟩ => by
  obtain ⟨k,A,B⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
   obtain ⟨k,O,B⟩ := exists_mem_ne (s := univ.erase i) (by
    rw [card_erase_of_mem (mem_univ _),Finset.card_fin]; omega) j
   exact ⟨k,(mem_erase.mp O).1,B⟩
  have p1 := H k A B; have p2 := N k B A
  simp only [q0,q6,Fin.sum_univ_two,Fin.isValue,↓reduceIte,one_ne_zero,Pi.sub_apply] at p1 p2;
   linarith
 have a3 : ∀ i j k : Fin n, i ≠ j → k ≠ i → k ≠ j → q0 (q6 (x j-x i)) (x k-x i) = 0 → False := fun i
  j k J A B h0 => by
  have U : x j-x i ≠ 0 := sub_ne_zero.mpr (hx.2.1.ne J.symm)
  have au : 0 < q0 (x j-x i) (x j-x i) := lt_of_le_of_ne
   (sum_nonneg fun a _ => mul_self_nonneg _)
   (fun h => U (q08.mp h.symm))
  let t := q0 (x j-x i) (x k-x i)/q0 (x j-x i) (x j-x i)
  have hl : x k-x i = t • (x j-x i) := qz U
   (by rw [q2,div_mul_cancel₀ _ au.ne'])
   (by rw [q2,qc,mul_zero]; exact h0)
  have V : ∀ (p q r : Fin n) (s : ℝ), p ≠ q → p ≠ r → 0 ≤ s → s ≤ 1 → x p = (1-s) • x q+s • x r →
   False := fun p q r s av aw ax aS hp => hx.2.2 p (hp ▸ convex_convexHull ℝ (x '' {u : Fin n | u ≠
   p}) (subset_convexHull ℝ _ ⟨q,av.symm,rfl⟩) (subset_convexHull ℝ _ ⟨r,aw.symm,rfl⟩) (by linarith)
   ax (by ring))
  rcases lt_or_ge t 0 with ht | ht
  · exact V i k j (t/(t-1)) A.symm J (div_nonneg_of_nonpos ht.le (by linarith))
     (by rw [div_le_one_of_neg (by linarith)]; linarith) (by
      ext a; have ha := congrFun hl a
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ha ⊢
      field_simp [show t-1 ≠ 0 by linarith]; linarith)
  · rcases le_or_gt t 1 with aa | aa
    · exact V k i j t A B ht aa (by
       ext a; have ha := congrFun hl a
       simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ha ⊢; linarith)
    · exact V j i k (1/t) J.symm B.symm (by positivity)
       (div_le_one_of_le₀ aa.le (by linarith)) (by
        ext a; have ha := congrFun hl a
        simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at ha ⊢
        field_simp [show t ≠ 0 by linarith]; linarith)
 have W : ∀ i j : Fin n, i ≠ j → (IsPolytopeFace x {i,j} ↔ E i j ∨ E j i) := by
  intro i j J; rw [qw]; have ab : ({i,j} : Finset (Fin n)) ≠ univ := fun h => by
   have := congrArg Finset.card h; rw [card_pair J,Finset.card_fin] at this; omega
  simp only [ab,false_or]; refine ⟨fun ⟨w,α,_,H,N⟩ => ?_,fun h => ?_⟩
  · have hi := H i (by simp); have hj := H j (by simp)
    have h0 : q0 w (x j-x i) = 0 := by rw [q04]; linarith
    have U : x j-x i ≠ 0 := sub_ne_zero.mpr (hx.2.1.ne J.symm); let p := q6 (x j-x i)
    have ay : 0 < q0 p p := qF U; let c := q0 p w/q0 p p
    have az : w = c • p := qz U
     (by rw [qu (x j-x i) w,h0,q2,qu,qc,mul_zero])
     (by rw [q2]; dsimp only [c,p]; rw [div_mul_cancel₀ _ ay.ne'])
    have T : ∀ k, k ≠ i → k ≠ j → c*q0 p (x k-x i) < 0 := fun k A B => by
     have O := N k (by simp [A,B]); have : q0 w (x k-x i) < 0 := by rw [q04]; linarith
     rwa [az,qr] at this
    have aA : c ≠ 0 := fun hc => by
     obtain ⟨k,O,B⟩ := exists_mem_ne (s := univ.erase i) (by
      rw [card_erase_of_mem (mem_univ _),Finset.card_fin]; omega) j
     have := T k (mem_erase.mp O).1 B; simp [hc] at this
    rcases lt_or_gt_of_ne aA with aT | aU
    · exact Or.inl ⟨J,fun k A B => by nlinarith [T k A B]⟩
    · refine Or.inr ⟨J.symm,fun k B A => ?_⟩
      have hn : q0 p (x k-x i) < 0 := by nlinarith [T k A B]
      simp only [p,q0,q6,Fin.sum_univ_two,Fin.isValue,↓reduceIte,one_ne_zero,Pi.sub_apply] at hn ⊢
      linarith
  · have ak : ∀ a b : Fin n, E a b → ∃ (w : Fin 2 → ℝ) (α : ℝ), w ≠ 0 ∧ (∀ k ∈ ({a,b} : Finset (Fin
     n)),q0 w (x k) + α = 0) ∧ (∀ k ∉ ({a,b} : Finset (Fin n)),q0 w (x k) + α < 0) := fun a b ⟨X,hd⟩
     => by
     let w := -q6 (x b-x a); have al : w ≠ 0 := fun h => by
      have := qF (sub_ne_zero.mpr (hx.2.1.ne X.symm))
      rw [neg_eq_zero.mp h] at this; simp [q0] at this
     have aB : q0 w (x b) = q0 w (x a) := by
      have : q0 w (x b-x a) = 0 := by simp [w,q0,q6,Fin.sum_univ_two]; ring
      rw [q04] at this; linarith
     refine ⟨w,-q0 w (x a),al,fun k O => ?_,fun k O => ?_⟩
     · rcases mem_insert.mp O with rfl | h
       · ring
       · rw [mem_singleton.mp h,aB]; ring
     · simp only [mem_insert,mem_singleton,not_or] at O; have hp := hd k O.1 O.2
       have : q0 w (x k)-q0 w (x a) = -q0 (q6 (x b-x a)) (x k-x a) := by
        rw [← q04]; simp [w,q0,Fin.sum_univ_two]
       linarith
    rcases h with H | N
    · exact ak i j H
    · simpa [pair_comm] using ak j i N
 have M : ∀ i j₁ j₂, E i j₁ → E i j₂ → j₁ = j₂ := fun i j₁ j₂ ⟨H,d1⟩ ⟨N,d2⟩ => by
  by_contra a2; have p1 := d1 j₂ (Ne.symm N) (Ne.symm a2); have p2 := d2 j₁ (Ne.symm H) a2
  simp only [q0,q6,Fin.sum_univ_two,Fin.isValue,↓reduceIte,one_ne_zero,Pi.sub_apply] at p1 p2;
   linarith
 have ac : ∀ i : Fin n, (∃ j,E i j) ∧ (∃ j,E j i) := fun i => by
  have ab : ({i} : Finset (Fin n)) ≠ univ := fun h => by
   have := congrArg Finset.card h; simp at this; omega
  obtain ⟨u,α,am,aC,aD⟩ := ((qw.mp (q1u hn hx i)).resolve_left ab); let w := -u
  have Y : ∀ k ≠ i, 0 < q0 w (x k-x i) := fun k O => by
   have H := aC i (by simp); have N := aD k (by simp [O])
   simp only [w,q0,Fin.sum_univ_two,Pi.neg_apply,Pi.sub_apply] at H N ⊢; linarith
  have al : 0 < q0 w w := by
   let k0 : Fin n := if i.1 = 0 then ⟨1,by omega⟩ else ⟨0,a8⟩
   have aE : k0 ≠ i := by
    intro h; have := congrArg Fin.val h; dsimp only [k0] at this; split_ifs at this with g <;> simp
    at this <;> omega
   have hp := Y k0 aE; exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) fun h => by
    rw [q08.mp h.symm] at hp; simp [q0] at hp
  let S := univ.erase i; have an : S.Nonempty := by
   rw [← Finset.card_pos,card_erase_of_mem (mem_univ _),Finset.card_fin]; omega
  let q : Fin n → ℝ := fun k => q0 (q6 w) (x k-x i)/q0 w (x k-x i)
  have aV : 0 < q0 w w := lt_of_le_of_ne (sum_nonneg fun a _ => mul_self_nonneg _)
   (fun h => am (neg_eq_zero.mp (q08.mp h.symm)))
  have ao : ∀ a b, q0 (q6 w) a*q0 w b-q0 (q6 w) b*q0 w a = -q0 w w*q0 (q6 a) b := fun a b => by
   simp [q0,q6,Fin.sum_univ_two]; ring
  obtain ⟨j₁,hj₁S,hj₁max⟩ := S.exists_min_image q an
  obtain ⟨j₂,hj₂S,hj₂min⟩ := S.exists_max_image q an; have ad : j₁ ≠ i := (mem_erase.mp hj₁S).1
  have ae : j₂ ≠ i := (mem_erase.mp hj₂S).1
  refine ⟨⟨j₁,Ne.symm ad,fun k A B => ?_⟩,⟨j₂,ae,fun k B A => ?_⟩⟩
  · have Z := hj₁max k (mem_erase.mpr ⟨A,mem_univ _⟩)
    dsimp only [q] at Z; rw [div_le_div_iff₀ (Y j₁ ad) (Y k A)] at Z
    have af : 0 ≤ q0 (q6 (x j₁ - x i)) (x k-x i) := by
     have := ao (x j₁ - x i) (x k-x i); nlinarith
    exact lt_of_le_of_ne af fun h => a3 i j₁ k (Ne.symm ad) A B h.symm
  · have Z := hj₂min k (mem_erase.mpr ⟨A,mem_univ _⟩)
    dsimp only [q] at Z; rw [div_le_div_iff₀ (Y k A) (Y j₂ ae)] at Z
    have af : 0 ≤ q0 (q6 (x i-x j₂)) (x k-x j₂) := by
     have H : 0 ≤ q0 (q6 (x k-x i)) (x j₂ - x i) := by
      have := ao (x k-x i) (x j₂ - x i); nlinarith
     simp only [q0,q6,Fin.sum_univ_two,Fin.isValue,↓reduceIte,one_ne_zero,Pi.sub_apply] at H ⊢;
      linarith
    exact lt_of_le_of_ne af fun h => a3 j₂ i k ae B A h.symm
 let o : Fin n → Fin n := fun i => (ac i).1.choose
 have D : ∀ i, E i (o i) := fun i => (ac i).1.choose_spec; have ag : Surjective o := fun i => by
  obtain ⟨j,hj⟩ := (ac i).2; exact ⟨j,M j (o j) i (D j) hj⟩
 have a4 : Injective o := Finite.injective_iff_surjective.mpr ag; let P : Fin n := ⟨0,a8⟩
 let c : ℕ → Fin n := fun k => o^[k] P
 have G : ∀ k, c (k+1) = o (c k) := fun k => Function.iterate_succ_apply' o k P
 have K : ∃ m, 1 ≤ m ∧ c m = P := by
  obtain ⟨a,b,X,a0⟩ : ∃ a b : Fin (n+1), a ≠ b ∧ c a.1 = c b.1 := by
   by_contra h; have := Fintype.card_le_of_injective (fun a : Fin (n+1) => c a.1)
    (fun a b e => by_contra fun ne => h ⟨a,b,ne,e⟩)
   simp at this
  wlog T : a.1 < b.1 generalizing a b
  · exact this b a X.symm a0.symm (by omega)
  refine ⟨b.1-a.1,by omega,a4.iterate a.1 ?_⟩
  change o^[a.1] (o^[b.1-a.1] P) = c a.1
  rw [← Function.iterate_add_apply,show a.1+(b.1-a.1) = b.1 by omega]; exact a0.symm
 let m := Nat.find K; have aW : 1 ≤ m := (Nat.find_spec K).1
 have ah : c m = P := (Nat.find_spec K).2; have Q : ∀ k, c (k % m) = c k := fun k => by
  conv_rhs => rw [← div_add_mod k m]
  generalize k/m = q; induction q with
  | zero => simp
  | succ q ih =>
   dsimp only [c] at ih ⊢
   rw [Nat.mul_succ,add_right_comm,Function.iterate_add_apply,show o^[m] P = P from ah]; exact ih
 have ai : ∀ a < m, ∀ b < m, c a = c b → a = b := fun a ha b hb a0 => by
  by_contra a2
  wlog T : a < b generalizing a b
  · exact this b hb a ha a0.symm (Ne.symm a2) (by omega)
  have : c (b-a) = P := a4.iterate a (by
   change o^[a] (o^[b-a] P) = c a
   rw [← Function.iterate_add_apply,show a+(b-a) = b by omega]; exact a0.symm)
  exact Nat.find_min K (show b-a < m by omega) ⟨by omega,this⟩
 have aX : 3 ≤ m := by
  by_contra T; rcases (show m = 1 ∨ m = 2 by omega) with H | N
  · exact (D P).1 (by simpa [c,H] using ah.symm)
  · have e1 : o (c 1) = P := by simpa [G,N] using ah
    exact a9 P (c 1) ⟨D P,e1 ▸ D (c 1)⟩
 let S := (range m).image c; have aj : ∀ p : Fin n, p ∈ S := fun p => by
  by_contra hp
  have aF : x p ∉ convexHull ℝ (x '' (S : Set (Fin n))) := fun h => hx.2.2 p (convexHull_mono
   (Set.image_mono fun q hq (hqp : q = p) => hp (hqp ▸ mem_coe.mp hq)) h)
  obtain ⟨f,α,aG,aH⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
   ((S.finite_toSet.image x).isCompact_convexHull (𝕜 := ℝ)).isClosed aF
  let w : Fin 2 → ℝ := fun i => f (Pi.single i 1)
  have aI : ∀ y : Fin 2 → ℝ, f y = q0 w y := fun y => by
   have : y = y 0 • Pi.single 0 1+y 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
   conv_lhs => rw [this]
   simp [map_add,map_smul,q0,Fin.sum_univ_two,w,mul_comm]
  obtain ⟨s₁,hs₁,a5⟩ := S.exists_max_image (fun s => q0 w (x s))
   ⟨P,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩
  obtain ⟨k,O,rfl⟩ := mem_image.mp hs₁; have aJ : k < m := mem_range.mp O
  let s₀ := c ((k+m-1) % m); let s₂ := o (c k); have a1 : o s₀ = c k := by
   change o (c ((k+m-1) % m)) = c k; rw [← G,← Q ((k+m-1) % m+1),mod_add_mod,show k+m-1+1 = k+1*m by
    omega, add_mul_mod_self_right, mod_eq_of_lt aJ]
  have a6 : s₀ ∈ S := mem_image.mpr ⟨_,mem_range.mpr (mod_lt _ (by omega)),rfl⟩
  have a7 : s₂ ∈ S := mem_image.mpr ⟨(k+1) % m, mem_range.mpr (mod_lt _ (by omega)), by rw [Q,G]⟩
  have aK : s₀ ≠ s₂ := fun h => by
   have e : c ((k+m-1) % m) = c ((k+1) % m) := by rw [Q (k+1),G]; exact h
   have := ai _ (mod_lt _ (by omega)) _ (mod_lt _ (by omega)) e
   have d1 : (k+m-1) % m = if k = 0 then m-1 else k-1 := by
    split_ifs with h0
    · rw [h0,zero_add]; exact mod_eq_of_lt (by omega)
    · rw [show k+m-1 = (k-1)+1*m by omega,add_mul_mod_self_right,mod_eq_of_lt (by omega)]
   have d2 : (k+1) % m = if k+1 = m then 0 else k+1 := by
    split_ifs with H
    · rw [H,mod_self]
    · exact mod_eq_of_lt (by omega)
   rw [d1,d2] at this; split_ifs at this <;> omega
  have ap : p ≠ c k := fun h => hp (h ▸ hs₁); have aq : p ≠ s₀ := fun h => hp (h ▸ a6)
  have ar : p ≠ s₂ := fun h => hp (h ▸ a7)
  let u₁ := x s₀ - x (c k); let u₂ := x s₂ - x (c k); let v := x p-x (c k)
  have aL : 0 < q0 (q6 u₂) u₁ := (D (c k)).2 s₀ (by rw [← a1]; exact (D s₀).1) aK
  have aM : 0 < q0 (q6 u₂) v := (D (c k)).2 p ap ar; have aN : 0 < q0 (q6 v) u₁ := by
   have := (D s₀).2 p aq (by rwa [a1]); rw [a1] at this
   simp only [u₁,v,q0,q6,Fin.sum_univ_two,Fin.isValue,↓reduceIte,one_ne_zero,Pi.sub_apply] at this ⊢
   linarith
  have wv : 0 < q0 w v := by
   have H := aG (x (c k)) (subset_convexHull ℝ _ ⟨c k,hs₁,rfl⟩); rw [aI] at H aH; rw [q04]; linarith
  have aO : q0 w u₁ ≤ 0 := by rw [q04]; linarith [a5 s₀ a6]
  have aP : q0 w u₂ ≤ 0 := by rw [q04]; linarith [a5 s₂ a7]
  have aQ := congrArg (q0 w) (q1Y u₁ u₂ v); simp only [qO,q2] at aQ
  nlinarith [mul_pos aL wv,mul_nonpos_of_nonneg_of_nonpos aN.le aP,mul_nonpos_of_nonneg_of_nonpos
   aM.le aO]
 have aR : m = n := by
  have H : S.card = n := by
   rw [show S = univ from Finset.eq_univ_iff_forall.mpr aj,Finset.card_fin]
  have N : S.card = m := by
   rw [Finset.card_image_of_injOn fun a ha b hb => ai a (mem_range.mp ha) b (mem_range.mp hb),
    card_range]
  omega
 let σ : Fin n ≃ Fin n := Equiv.ofBijective (fun k : Fin n => c k.1)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => Fin.ext (ai a.1 (by omega) b.1 (by
   omega) h),rfl⟩)
 refine ⟨σ,?_⟩; have hσn : ∀ k : Fin n, σ ⟨(k.1+1) % n,mod_lt _ a8⟩ = o (σ k) := fun k => by
  change c ((k.1+1) % n) = o (c k.1); have := Q (k.1+1); rwa [aR,G] at this
 ext F; simp only [faceLattice,qh]; refine ⟨fun hF => ?_,?_⟩
 · by_cases as : F = univ
   · exact Or.inl as
   · have hc := q1p hx hF as
     rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with h0 | H | N
     · exact Or.inr (Or.inl (Finset.card_eq_zero.mp h0))
     · obtain ⟨i,rfl⟩ := card_eq_one.mp H; exact Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))
     · obtain ⟨a,b,X,rfl⟩ := card_eq_two.mp N; refine Or.inr (Or.inr (Or.inr ?_))
       rcases (W a b X).mp hF with hd | hd
       · exact ⟨σ.symm a,by rw [hσn,σ.apply_symm_apply,M a (o a) b (D a) hd]⟩
       · exact ⟨σ.symm b,by rw [hσn,σ.apply_symm_apply,M b (o b) a (D b) hd,pair_comm]⟩
 · rintro (rfl | rfl | ⟨i,rfl⟩ | ⟨k,rfl⟩)
   · exact ⟨0,0,fun _ => le_rfl,fun _ => by simp⟩
   · exact ⟨0,1,fun _ => by norm_num,fun _ => by simp⟩
   · exact q1u hn hx i
   · rw [hσn]; exact (W _ _ (D (σ k)).1).mpr (Or.inl (D (σ k)))
private theorem q23 {n : ℕ} (Z : 3 ≤ n) {σ₁ σ₂ : Fin n ≃ Fin n}
 (V : qh σ₁ = qh σ₂) :
 let p : 0 < n := by omega
 ∃ (s : Fin n) (rev : Bool), ∀ k : Fin n, σ₂ k = σ₁ ⟨(if rev then s.1+n-k.1 else s.1+k.1) % n,mod_lt
  _ p⟩ := by
 intro p; let e : Fin n → Fin n := fun k => ⟨(k.1+1) % n,mod_lt _ p⟩
 let F : Fin n → Fin n → Prop := fun a b => b = e a ∨ a = e b
 have B : ∀ (σ : Fin n ≃ Fin n) (a b : Fin n), a ≠ b → ({σ a,σ b} ∈ qh σ ↔ F a b) := fun σ a b A =>
  by
  change (_ ∨ _ ∨ _ ∨ _) ↔ _; have M : ({σ a,σ b} : Finset (Fin n)) ≠ univ := fun h => by
   have := congrArg Finset.card h; rw [card_pair (σ.injective.ne A),Finset.card_fin] at this; omega
  have N : ({σ a,σ b} : Finset (Fin n)) ≠ ∅ := Finset.insert_ne_empty _ _
  have O : ¬ ∃ i, ({σ a,σ b} : Finset (Fin n)) = {i} := fun ⟨i,h⟩ => by
   have := congrArg Finset.card h; rw [card_pair (σ.injective.ne A),card_singleton] at this; omega
  simp only [M,N,O,false_or]; refine ⟨fun ⟨k,G⟩ => ?_,fun h => ?_⟩
  · have S : σ a ∈ ({σ k,σ (e k)} : Finset (Fin n)) := G ▸ by simp
    have T : σ b ∈ ({σ k,σ (e k)} : Finset (Fin n)) := G ▸ by simp
    simp only [mem_insert,mem_singleton,σ.injective.eq_iff] at S T
    rcases S with rfl | rfl <;> rcases T with rfl | rfl
    · exact (A rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (A rfl).elim
  · rcases h with rfl | rfl
    · exact ⟨a,rfl⟩
    · exact ⟨b,pair_comm _ _⟩
 let τ : Fin n ≃ Fin n := σ₂.trans σ₁.symm; have D : ∀ k : Fin n, F (τ k) (τ (e k)) := fun k => by
  have G : k ≠ e k := fun h => by
   have := congrArg Fin.val h; dsimp [e] at this
   have W := k.2; by_cases g : k.1+1 < n <;> [rw [mod_eq_of_lt g] at this; rw [show k.1+1 = n by
    omega,mod_self] at this] <;> omega
  have X : {σ₂ k, σ₂ (e k)} ∈ qh σ₁ := V ▸ (B σ₂ k (e k) G).mpr (Or.inl rfl)
  have Y : ({σ₂ k,σ₂ (e k)} : Finset (Fin n)) = {σ₁ (τ k), σ₁ (τ (e k))} := by
   simp [τ]
  exact (B σ₁ _ _ (τ.injective.ne G)).mp (Y ▸ X)
 let s := τ ⟨0,p⟩
 have o : ∀ a b : Fin n, F a b ↔ b = e a ∨ b = ⟨(a.1+n-1) % n,mod_lt _ p⟩ := fun a b => by
  refine ⟨?_,?_⟩
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · refine Or.inr (Fin.ext ?_); dsimp only [e]; rw [show (b.1+1) % n+n-1 = (b.1+1) % n+(n-1) by
       omega,mod_add_mod,show b.1+1+(n-1) = b.1+1*n by omega,
       add_mul_mod_self_right, mod_eq_of_lt b.2]
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · refine Or.inr (Fin.ext ?_); dsimp only [e]
      rw [mod_add_mod,show a.1+n-1+1 = a.1+1*n by omega,
       add_mul_mod_self_right, mod_eq_of_lt a.2]
 have y : ∀ (b : Bool), τ ⟨1,by omega⟩ = ⟨(if b then s.1+n-1 else s.1+1) % n,mod_lt _ p⟩ → ∀ j, (H :
  j < n) → τ ⟨j,H⟩ = ⟨(if b then s.1+n-j else s.1+j) % n,mod_lt _ p⟩ := by
  intro b P j; induction j using Nat.strong_induction_on with
  | h j ih =>
   intro H; rcases j with _ | _ | k
   · apply Fin.ext; cases b <;> simp [s,mod_eq_of_lt s.2]
   · exact P
   · have K := ih (k+1) (by omega) (by omega); have U := ih k (by omega) (by omega)
     have Q : e ⟨k+1,by omega⟩ = ⟨k+2,H⟩ := Fin.ext (mod_eq_of_lt H)
     have E : τ ⟨k+2,H⟩ ≠ τ ⟨k,by omega⟩ := τ.injective.ne (fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega)
     rcases (o _ _).mp (Q ▸ D ⟨k+1,by omega⟩) with hf | J <;> cases b
     · rw [hf,K]; apply Fin.ext; simp [e,add_assoc]
     · exfalso; apply E; rw [hf,K,U]; apply Fin.ext; simp only [↓reduceIte,e]
       have := s.2; rw [mod_add_mod,show s.1+n-(k+1)+1 = s.1+n-k by omega]
     · exfalso; apply E; rw [J,K,U]; apply Fin.ext; simp only [Bool.false_eq_true,↓reduceIte]
       rw [show (s.1+(k+1)) % n+n-1 = (s.1+(k+1)) % n+(n-1) by
        omega,mod_add_mod,show s.1+(k+1)+(n-1) = s.1+k+1*n by omega,
        add_mul_mod_self_right]
     · rw [J,K]; apply Fin.ext; simp only [↓reduceIte]
       have := s.2; rw [show (s.1+n-(k+1)) % n+n-1 = (s.1+n-(k+1)) % n+(n-1) by
        omega,mod_add_mod,show s.1+n-(k+1)+(n-1) = (s.1+n-(k+2))+1*n by omega,
        add_mul_mod_self_right]
 rcases (o s (τ ⟨1,by omega⟩)).mp
  (by simpa [s,e,mod_eq_of_lt (by omega : 1 < n)] using D ⟨0,p⟩) with h1 | h1
 · exact ⟨s,false,fun k => σ₁.symm.injective (by
    simpa [τ] using y false (by simpa [e] using h1) k.1 k.2)⟩
 · exact ⟨s,true,fun k => σ₁.symm.injective (by simpa [τ] using y true (by simpa using h1) k.1 k.2)⟩
private theorem q1Q {n : ℕ} (Q : 3 ≤ n) :
 (Set.range (qh (n := n))).ncard = (n-1).factorial/2 := by
 have o : 0 < n := by omega
 let H : Fin n := ⟨0,o⟩
 let e : (Fin n × Bool) → (Fin n ≃ Fin n) := fun ⟨s,b⟩ => Equiv.ofBijective (fun k : Fin n => ⟨(if b
  then s.1+n-k.1 else s.1+k.1) % n,mod_lt _ o⟩)
   ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => Fin.ext (by
    have B := congrArg Fin.val h; dsimp only at B; have := i.2; have := j.2; have := s.2
    have y : ∀ x < 2*n, x % n = if x < n then x else x-n := fun x hx => by
     split_ifs with g
     · exact mod_eq_of_lt g
     · conv_lhs => rw [show x = (x-n)+1*n by omega]
       rw [add_mul_mod_self_right,mod_eq_of_lt (by omega)]
    cases b <;> simp only [↓reduceIte,Bool.false_eq_true] at B
    · rw [y _ (by omega),y _ (by omega)] at B; split_ifs at B <;> omega
    · rw [y _ (by omega),y _ (by omega)] at B; split_ifs at B <;> omega), rfl⟩)
 have J : ∀ p (σ : Fin n ≃ Fin n), qh ((e p).trans σ) = qh σ := by
  rintro ⟨s,b⟩ σ; have A : ∀ p (τ : Fin n ≃ Fin n), qh ((e p).trans τ) ⊆ qh τ := by
   rintro ⟨s,b⟩ τ F; rintro (rfl | rfl | ⟨i,rfl⟩ | ⟨k,rfl⟩)
   · exact Or.inl rfl
   · exact Or.inr (Or.inl rfl)
   · exact Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))
   · refine Or.inr (Or.inr (Or.inr ?_)); cases b
     · refine ⟨e (s,false) k,?_⟩; simp only [Equiv.trans_apply]
       exact congrArg (insert (τ (e (s,false) k))) (congrArg (fun z => ({z} : Finset (Fin n)))
        (congrArg τ (Fin.ext (by
        simp only [e,Equiv.ofBijective_apply,Bool.false_eq_true,↓reduceIte];
        rw [mod_add_mod,add_assoc,add_mod_mod]))))
     · let K : Fin n := ⟨(k.1+1) % n,mod_lt _ o⟩
       refine ⟨e (s,true) K,?_⟩; rw [pair_comm]; simp only [Equiv.trans_apply]
       refine congrArg (insert (τ (e (s,true) K))) (congrArg (fun z => ({z} : Finset (Fin n)))
        (congrArg τ (Fin.ext ?_)))
       simp only [e,Equiv.ofBijective_apply,↓reduceIte,K]; have := s.2; symm; by_cases S : k.1+1 < n
       · rw [mod_eq_of_lt S,mod_add_mod,show s.1+n-(k.1+1)+1 = s.1+n-k.1 by omega]
       · rw [show k.1+1 = n by omega,mod_self,Nat.sub_zero,mod_add_mod,
          show s.1+n+1 = (s.1+1)+1*n by omega, add_mul_mod_self_right,
          show s.1+n-k.1 = s.1+1 by omega]
  refine Set.Subset.antisymm (A (s,b) σ) ?_
  let q : Fin n × Bool := if b then (s,true) else (⟨(n-s.1) % n,mod_lt _ o⟩,false)
  have D : (e q).trans ((e (s,b)).trans σ) = σ := by
   apply Equiv.ext; intro k; change σ _ = σ k; apply congrArg σ; apply Fin.ext
   have := s.2; cases b <;> simp only [q,e,Equiv.ofBijective_apply,↓reduceIte,Bool.false_eq_true]
   · rw [mod_add_mod,add_mod_mod,show s.1+(n-s.1+k.1) = k.1+1*n by
      omega,add_mul_mod_self_right,mod_eq_of_lt k.2]
   · by_cases T : k.1 ≤ s.1
     · rw [show (s.1+n-k.1) % n = s.1-k.1 by
        rw [show s.1+n-k.1 = (s.1-k.1)+1*n by omega,add_mul_mod_self_right,
         mod_eq_of_lt (by omega)],
        show s.1+n-(s.1-k.1) = k.1+1*n by omega, add_mul_mod_self_right,
        mod_eq_of_lt k.2]
     · rw [mod_eq_of_lt (by omega : s.1+n-k.1 < n),show s.1+n-(s.1+n-k.1) = k.1 by
        omega, mod_eq_of_lt k.2]
  simpa [D] using A q ((e (s,b)).trans σ)
 let _ := Classical.decEq (Set (Finset (Fin n)))
 let Lset := (univ : Finset (Fin n ≃ Fin n)).image qh
 have E : ∀ L ∈ Lset, ((univ : Finset (Fin n ≃ Fin n)).filter (fun σ => qh σ = L)).card = 2*n := fun
  L hL => by
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hL
  have M : (univ.filter fun τ => qh τ = qh σ) = (univ : Finset (Fin n × Bool)).image (fun p => (e
   p).trans σ) := by
   ext τ; simp only [mem_filter,mem_image,mem_univ,true_and]
   refine ⟨fun h => ?_,fun ⟨p,hp⟩ => hp ▸ J p σ⟩
   obtain ⟨s,b,N⟩ := q23 Q h.symm; exact ⟨(s,b),Equiv.ext fun k => (N k).symm⟩
  rw [M,card_image_of_injective _ fun ⟨s₁,b₁⟩ ⟨s₂,b₂⟩ h => by
   have U : (e (s₁,b₁) H).1 = (e (s₂,b₂) H).1 := congrArg Fin.val (σ.injective (Equiv.congr_fun h
    H))
   have V : s₁ = s₂ := Fin.ext (by
    cases b₁ <;> cases b₂ <;> simpa [e,H,mod_eq_of_lt s₁.2,mod_eq_of_lt s₂.2] using U)
   subst V; refine Prod.ext rfl ?_
   have O : (e (s₁,b₁) ⟨1,by omega⟩).1 = (e (s₁,b₂) ⟨1,by omega⟩).1 := congrArg Fin.val (σ.injective
    (Equiv.congr_fun h ⟨1,by omega⟩))
   by_contra hb; cases b₁ <;> cases b₂ <;> try exact hb rfl
   all_goals
    simp only [e,Equiv.ofBijective_apply,↓reduceIte,Bool.false_eq_true] at O; have := s₁.2
    have W : (s₁.1+1) % n = if s₁.1+1 < n then s₁.1+1 else 0 := by
     split_ifs with g <;> [exact mod_eq_of_lt g; rw [show s₁.1+1 = n by omega,mod_self]]
    have X : (s₁.1+n-1) % n = if s₁.1 = 0 then n-1 else s₁.1-1 := by
     split_ifs with g <;> [rw [g,zero_add,mod_eq_of_lt (by omega)]; rw [show s₁.1+n-1 = (s₁.1-1)+1*n
      by omega,add_mul_mod_self_right,mod_eq_of_lt (by omega)]]
    rw [W,X] at O; split_ifs at O <;> omega]
  simp [Fintype.card_prod,mul_comm]
 have P : Lset.card*(2*n) = n.factorial := by
  have h := Finset.card_eq_sum_card_image qh (univ : Finset (Fin n ≃ Fin n))
  rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin,sum_congr rfl E, sum_const, smul_eq_mul]
   at h; exact h.symm
 have G : Set.range (qh (n := n)) = (Lset : Set (Set (Finset (Fin n)))) := by
  ext L; simp [Lset]
 have Y : n.factorial = n*(n-1).factorial := by
  have : n = (n-1)+1 := by omega
  conv_lhs => rw [this,factorial_succ]
  rw [← this]
 have Z : Lset.card*2 = (n-1).factorial := Nat.eq_of_mul_eq_mul_left o (by linarith)
 rw [G,Set.ncard_coe_finset,← Z,Nat.mul_div_cancel _ two_pos]
private theorem q1v {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
 ∃ x : Fin n → Fin 2 → ℝ, IsLabelledPolytope x ∧ IsSimplicialPolytope x ∧ faceLattice x = qh σ := by
 have o : 0 < n := by omega
 let x : Fin n → Fin 2 → ℝ := fun i => q02 n (σ.symm i); obtain ⟨Z,P⟩ := q1o hn σ
 have aa : affineSpan ℝ (Set.range x) = ⊤ := by
  let D := q02 n ⟨0,o⟩; let Q := q02 n ⟨1,by omega⟩
  let S := q02 n ⟨2,by omega⟩
  have H : (0 : ℝ) < n := cast_pos.mpr o; let θ := Real.pi/n
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (div_pos pi_pos H)
   (by have h3 : (3 : ℝ) ≤ n := ofNat_le_cast.mpr hn; rw [div_lt_iff₀ H]; nlinarith [pi_pos])
  have X : 0 < cos θ := cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr (div_pos pi_pos two_pos))
   (div_pos pi_pos H),by
   have h3 : (3 : ℝ) ≤ n := ofNat_le_cast.mpr hn
   change Real.pi/n < Real.pi/2; rw [div_lt_div_iff₀ H two_pos]; nlinarith [pi_pos]⟩
  have hd : q0 (q6 (S-D)) (Q-D) ≠ 0 := by
   have e1 : 2*Real.pi*(1 : ℝ)/n = 2 * θ := by dsimp [θ]; ring
   have e2 : 2*Real.pi*(2 : ℝ)/n = 2*(2 * θ) := by dsimp [θ]; ring
   simp only [D,Q,S,q02,q0,q6,Fin.sum_univ_two,Fin.isValue,Pi.sub_apply, ↓reduceIte, one_ne_zero,
    Nat.cast_zero, Nat.cast_one, cast_ofNat, mul_zero, zero_div,e1, e2, cos_zero, sin_zero,
    sin_two_mul, cos_two_mul]
   have ak := sin_sq_add_cos_sq θ
   have hv : -(2*(2*sin θ * cos θ)*(2*cos θ ^ 2-1)-0) * (2*cos θ ^ 2-1-1)+(2*(2*cos θ ^ 2-1)^2-1-1)
    * (2*sin θ * cos θ - 0) = -8*sin θ ^ 3*cos θ := by
    rw [show cos θ ^ 2 = 1-sin θ ^ 2 by linarith]; ring
   rw [hv]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hs.ne')) X.ne'
  rw [eq_top_iff]; intro q _; have ab := q1Y (Q-D) (S-D) (q-D)
  have hq : q -ᵥ D = (q0 (q6 (q-D)) (Q-D)/q0 (q6 (S-D)) (Q-D)) •
   (S -ᵥ D)+(q0 (q6 (S-D)) (q-D)/q0 (q6 (S-D)) (Q-D)) •
   (Q -ᵥ D) := by
   ext i; have Y := congrFun ab i
   simp only [vsub_eq_sub,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at Y ⊢; field_simp [hd]; linarith
  have N : ∀ k : Fin n, q02 n k ∈ affineSpan ℝ (Set.range x) := fun k => subset_affineSpan ℝ _ ⟨σ
   k,by simp [x]⟩
  have ac := AffineSubspace.vadd_mem_of_mem_direction (hq ▸ Submodule.add_mem _ (Submodule.smul_mem
   _ _ (AffineSubspace.vsub_mem_direction (N ⟨2,by omega⟩) (N ⟨0,o⟩))) (Submodule.smul_mem _ _
   (AffineSubspace.vsub_mem_direction (N ⟨1,by omega⟩) (N ⟨0,o⟩)))) (N ⟨0,o⟩)
  rwa [vsub_vadd] at ac
 have a0 : ∀ i, IsPolytopeFace x {i} := fun i => by simpa using Z (σ.symm i)
 have J : IsLabelledPolytope x := ⟨aa,fun i j ad => by
  have T : ({i} : Finset (Fin n)) ≠ univ := fun h => by
   have := congrArg Finset.card h; simp at this; omega
  obtain ⟨w,α,_,h1,h2⟩ := (qw.mp (a0 i)).resolve_left T; by_contra ae
  have e1 := h1 i (mem_singleton_self i); have e2 := h2 j (notMem_singleton.mpr (Ne.symm ae));
   rw [ad] at e1; linarith,
  fun i Y => by
   have T : ({i} : Finset (Fin n)) ≠ univ := fun h => by
    have := congrArg Finset.card h; simp at this; omega
   obtain ⟨w,α,_,h1,h2⟩ := (qw.mp (a0 i)).resolve_left T
   have G : x '' {j : Fin n | j ≠ i} ⊆ {p : Fin 2 → ℝ | q0 w p < -α} := by
    rintro _ ⟨j,(hj : j ≠ i),rfl⟩; change q0 w (x j) < -α; linarith [h2 j (notMem_singleton.mpr hj)]
   have af : Convex ℝ {p : Fin 2 → ℝ | q0 w p < -α} := fun p hp q hq a b ha hb B => by
    change q0 w _ < -α; rw [qO,q2,q2]; have ep : q0 w p < -α := hp; have eq : q0 w q < -α := hq
    rcases eq_or_lt_of_le ha with rfl | K
    · simp only [zero_mul,zero_add] at B ⊢; rw [B,one_mul]; exact eq
    · have c1 := mul_lt_mul_of_pos_left ep K; have c2 := mul_le_mul_of_nonneg_left eq.le hb
      linarith [show a * -α + b * -α = -α by rw [← add_mul,B,one_mul]]
   have al : q0 w (x i) < -α := convexHull_min G af Y; linarith [h1 i (mem_singleton_self i)]⟩
 obtain ⟨τ,a1⟩ := q0K hn J; have G : qh σ ⊆ qh τ := by
  rintro F (rfl | rfl | ⟨i,rfl⟩ | ⟨k,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))
  · exact a1 ▸ P k
 let E : (Fin n ≃ Fin n) → Finset (Finset (Fin n)) := fun A => univ.image fun k : Fin n => {A k, A
  ⟨(k.1+1) % n,mod_lt _ o⟩}
 have M : ∀ y < 2*n, y % n = if y < n then y else y-n := fun y hy => by
  split_ifs with g
  · exact mod_eq_of_lt g
  · conv_lhs => rw [show y = (y-n)+1*n by omega]
    rw [add_mul_mod_self_right,mod_eq_of_lt (by omega)]
 have a2 : ∀ k : Fin n, k ≠ ⟨(k.1+1) % n,mod_lt _ o⟩ := fun k h => by
  have hv := congrArg Fin.val h; dsimp only at hv
  have := k.2; rw [M _ (by omega)] at hv; split_ifs at hv <;> omega
 have a3 : ∀ A : Fin n ≃ Fin n, (E A).card = n := fun A => by
  rw [card_image_of_injective _ fun a b h => by
   by_contra B; have ha : A a ∈ ({A b,A ⟨(b.1+1) % n,mod_lt _ o⟩} : Finset (Fin n)) := h ▸ by simp
   have K : A ⟨(a.1+1) % n,mod_lt _ o⟩ ∈ ({A b,A ⟨(b.1+1) % n,mod_lt _ o⟩} : Finset (Fin n)) := h ▸
    by simp
   simp only [mem_insert,mem_singleton,A.injective.eq_iff,Fin.ext_iff] at ha K
   have ea := ha.resolve_left (Fin.val_ne_of_ne B)
   have eb := K.resolve_right fun e => B (Fin.ext (by
    have := a.2; have := b.2; rw [M _ (by omega),M _ (by omega)] at e; split_ifs at e <;> omega))
   have := b.2; rw [ea,mod_add_mod,M _ (by omega)] at eb
   split_ifs at eb <;> omega, Finset.card_fin]
 have U : E σ ⊆ E τ := fun F hF => by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hF
  have X : ({σ k,σ ⟨(k.1+1) % n,mod_lt _ o⟩} : Finset (Fin n)).card = 2 := card_pair (σ.injective.ne
   (a2 k))
  rcases G (Or.inr (Or.inr (Or.inr ⟨k,rfl⟩))) with h | h | ⟨i,h⟩ | ⟨j,h⟩
  · rw [h,Finset.card_fin] at X; omega
  · simp [h] at X
  · simp [h] at X
  · exact h ▸ mem_image_of_mem _ (mem_univ j)
 have a4 : E σ = E τ := eq_of_subset_of_card_le U (by rw [a3 σ,a3 τ])
 have ag : qh τ = qh σ := Set.Subset.antisymm (fun F hF => by
  rcases hF with rfl | rfl | ⟨i,rfl⟩ | ⟨k,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))
  · have N : {τ k, τ ⟨(k.1+1) % n,mod_lt _ o⟩} ∈ E τ := mem_image_of_mem _ (mem_univ k)
    rw [← a4] at N; obtain ⟨j,_,hj⟩ := mem_image.mp N; exact Or.inr (Or.inr (Or.inr ⟨j,hj.symm⟩))) G
 refine ⟨x,J,fun F hF hFu => ?_,a1.trans ag⟩
 have X := q1p J hF hFu; by_cases h1 : F.card ≤ 1
 · have : Subsingleton F := ⟨fun a b => Subtype.ext (card_le_one.mp h1 a.1 a.2 b.1 b.2)⟩
   exact affineIndependent_of_subsingleton ℝ _
 · obtain ⟨a,b,B,rfl⟩ := card_eq_two.mp (show F.card = 2 by omega)
   have ah : x a ≠ x b := J.2.1.ne B; rw [affineIndependent_iff]; intro s w ai aj
   let V : ({a,b} : Finset (Fin n)) := ⟨a,by simp⟩
   let W : ({a,b} : Finset (Fin n)) := ⟨b,by simp⟩
   have a5 : V ≠ W := fun h => B (congrArg Subtype.val h)
   have a6 : (univ : Finset ({a,b} : Finset (Fin n))) = {V, W} := by
    ext ⟨u,hu⟩; simp only [mem_univ,mem_insert,mem_singleton,Subtype.ext_iff, V, W, true_iff]
    exact (mem_insert.mp hu).imp id mem_singleton.mp
   have a7 : ∑ i : ({a,b} : Finset (Fin n)), (if i ∈ s then w i else 0) = 0 := by
    rwa [sum_ite_mem,univ_inter]
   have O : ∑ i : ({a,b} : Finset (Fin n)), (if i ∈ s then w i else 0) • x i.1 = 0 := by
    have : s.weightedVSub (fun i : ({a,b} : Finset (Fin n)) => x i.1) w = ∑ i ∈ s, w i • x i.1 := by
     rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ ai (0 : Fin 2 → ℝ)]
     simp [Finset.weightedVSubOfPoint_apply]
    simp_rw [ite_smul,zero_smul]; rw [sum_ite_mem,univ_inter]; exact this ▸ aj
   rw [a6,sum_pair a5] at a7 O; set wa := if V ∈ s then w V else 0
   set wb := if W ∈ s then w W else 0; have a8 : wb = -wa := by linarith
   have a9 : wa = 0 := by
    have : wa • (x a-x b) = 0 := by
     rw [smul_sub,sub_eq_add_neg,← neg_smul,← a8]; simpa [V,W] using O
    exact (smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr ah)
   intro i Y; have : i = V ∨ i = W := by simpa [a6] using mem_univ i
   rcases this with rfl | rfl
   · simpa [wa,Y] using a9
   · simpa [wb,Y,a9] using a8
private theorem q0Y {n : ℕ} (p : 3 ≤ n) :
 cs n 2 = (n - 1).factorial / 2 ∧ c n 2 = (n - 1).factorial / 2 := by
 have e : labelledPolytopeTypes n 2 = Set.range (qh (n := n)) := by
  ext L; refine ⟨fun ⟨x,i,j⟩ => ?_,fun ⟨σ,hσ⟩ => ?_⟩
  · obtain ⟨σ,hσ⟩ := q0K p i; exact ⟨σ,hσ.symm.trans j⟩
  · obtain ⟨x,i,_,j⟩ := q1v p σ; exact ⟨x,i,j.trans hσ⟩
 have o : labelledSimplicialTypes n 2 = Set.range (qh (n := n)) := by
  ext L; refine ⟨fun ⟨x,i,_,j⟩ => e ▸ ⟨x,i,j⟩,fun ⟨σ,hσ⟩ => ?_⟩
  obtain ⟨x,i,y,j⟩ := q1v p σ; exact ⟨x,i,y,j.trans hσ⟩
 unfold cs c; rw [e,o,q1Q p]; exact ⟨rfl,rfl⟩
private theorem q1F :
 Tendsto (fun n : ℕ => (cs n 2 : ℝ) / (c n 2 : ℝ)) atTop (nhds 1) := by
 refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
 filter_upwards [eventually_ge_atTop 3] with n j
 obtain ⟨o,p⟩ := q0Y j; rw [o,p]
 have e : 2 ≤ (n-1).factorial := (show 2 = factorial 2 from rfl) ▸ Nat.factorial_le (by
  omega : 2 ≤ n-1)
 have i : 0 < (n-1).factorial/2 := Nat.div_pos e (by norm_num)
 exact (div_self (cast_ne_zero.mpr i.ne')).symm
private theorem qa {N : ℕ} (e : 0 < N) (j : ZMod N) : j.val < N := @ZMod.val_lt N ⟨e.ne'⟩ j
private theorem q4 {N : ℕ} (e : 0 < N) (j : ZMod N) :
 ((j.val : ℕ) : ZMod N) = j :=
 @natCast_zmod_val N ⟨e.ne'⟩ j
private theorem qb {N a : ℕ} (e : a < N)
 (h : (a : ZMod N) = 0) : a = 0 := by
 have i := congrArg ZMod.val h; rwa [val_natCast,mod_eq_of_lt e,val_zero] at i
private theorem q3 {N : ℕ} {a b : ℕ} (e : a < N) (i : b < N)
 (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
 have j := congrArg ZMod.val h; rwa [val_natCast,val_natCast,mod_eq_of_lt e,mod_eq_of_lt i] at j
private theorem q1y {N : ℕ} (e : 0 < N) (a b : ZMod N) :
 (a + b).val = (a.val + b.val) % N :=
 @val_add N ⟨e.ne'⟩ a b
private def qD (N : ℕ) : Finset (ZMod N) := (range N).image Nat.cast
private theorem qx {N : ℕ} (e : 0 < N) (j : ZMod N) : j ∈ qD N := mem_image.mpr ⟨j.val,mem_range.mpr
 (qa e j),q4 e j⟩
private theorem q18 {N : ℕ} (e : 0 < N) : (qD N).card = N := by
 have _ := e; unfold qD
 rw [Finset.card_image_of_injOn fun a i b j h => q3 (mem_range.mp i) (mem_range.mp j) h, card_range]
private def q12 {m : ℕ} (r : ℕ) (B : ZMod (2 * r) → Finset (Fin m)) : Prop := 2 ≤ r ∧ (∀ j₁ j₂ :
 ZMod (2*r),j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧ (∀ a : Fin m,∃ j : ZMod (2*r),a ∈ B j) ∧ (∀ j : ZMod
 (2*r),(B j).Nonempty ∨ (B (j+(r : ZMod (2*r)))).Nonempty) ∧ ∀ j : ZMod (2*r), 2 ≤ ∑ t ∈ Ico 1 r, (B
 (j+(t : ZMod (2*r)))).card
private theorem q1J {m : ℕ} {r : ℕ} {B : ZMod (2 * r) → Finset (Fin m)} :
 IsStandardGaleDiagram r B ↔ q12 r B ∧ ∀ j : ZMod (2 * r), (B j).Nonempty ∨ (B (j + 1)).Nonempty :=
  by
 unfold IsStandardGaleDiagram q12; tauto
private def qt {m : ℕ} (r : ℕ) (B : ZMod (2 * r) → Finset (Fin m))
 (C : Finset (Fin m)) (j : ZMod (2 * r)) : Prop :=
 ∃ t ∈ Ico 1 r, (C ∩ B (j+(t : ZMod (2*r)))).Nonempty
private def q0b {m : ℕ} (r : ℕ) (B : ZMod (2 * r) → Finset (Fin m))
 (C : Finset (Fin m)) : Prop :=
 C.Nonempty ∧ ∀ j : ZMod (2*r), qt r B C j → qt r B C (j+(r : ZMod (2*r)))
private def q1 {m : ℕ} (r : ℕ) (B : ZMod (2 * r) → Finset (Fin m)) :
 Set (Finset (Fin m)) :=
 {F : Finset (Fin m) | F = univ ∨ q0b r B Fᶜ}
private def q1O (r : ℕ) (v : ZMod (2 * r) → Fin 2 → ℝ) : Prop := 2 ≤ r ∧ (∀ j : ZMod (2*r),v j ≠ 0)
 ∧ (∀ j : ZMod (2*r),v (j+(r : ZMod (2*r))) = -v j) ∧ ∀ (j : ZMod (2*r)) (t : ℕ), 1 ≤ t → t < r → 0
 < q0 (q6 (v j)) (v (j+(t : ZMod (2*r))))
private theorem q0u {m r : ℕ} (hr : 2 ≤ r)
 {B : ZMod (2 * r) → Finset (Fin m)}
 (J : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂))
 (o : ∀ a : Fin m, ∃ j, a ∈ B j)
 {v : ZMod (2 * r) → Fin 2 → ℝ} (E : q1O r v) (C : Finset (Fin m)) :
 q03 (fun a => v (o a).choose) C ↔ q0b r B C := by
 have P : 0 < 2*r := by omega
 have a2 : ∀ k : ZMod (2*r), k+(r : ZMod (2*r))+(r : ZMod (2*r)) = k := fun k => by
  rw [add_assoc,← Nat.cast_add,← two_mul,natCast_self,add_zero]
 let p : Fin m → ZMod (2*r) := fun a => (o a).choose
 have e : ∀ a j, a ∈ B j → p a = j := fun a j K => by
  by_contra h; exact disjoint_left.mp (J _ _ h) (o a).choose_spec K
 refine ⟨fun ⟨hC,w,hwp,hws⟩ => ⟨hC,fun j ⟨t,M,a,K⟩ => ?_⟩,fun ⟨hC,hst⟩ => ?_⟩
 · have ⟨ht1,htr⟩ := mem_Ico.mp M; obtain ⟨Q,a3⟩ := mem_inter.mp K
   have hp : q0 (q6 (v j)) (∑ i ∈ C,w i • v (p i)) = 0 := by
    rw [hws]; simp [q0]
   rw [q0n] at hp; have a1 : 0 < q0 (q6 (v j)) (w a • v (p a)) := by
    rw [q2,e a _ a3]; exact mul_pos (hwp a Q) (E.2.2.2 j t ht1 htr)
   by_contra a4; have a5 : ∀ i ∈ C, 0 ≤ q0 (q6 (v j)) (w i • v (p i)) := fun i y => by
    rw [q2]; refine mul_nonneg (hwp i y).le ?_; let d := (p i-j).val; have hd : d < 2*r := qa P _
    have S : p i = j+(d : ZMod (2*r)) := by
     dsimp [d]; rw [q4 P]; ring
    rw [S]; by_cases h0 : d = 0
    · rw [h0,Nat.cast_zero,add_zero,qc]
    · by_cases a6 : d < r
      · exact (E.2.2.2 j d (by omega) a6).le
      · by_cases a7 : d = r
        · rw [a7,E.2.2.1,show -v j = (-1 : ℝ) • v j by simp,q2,
           qc, mul_zero]
        · exfalso; exact a4 ⟨d-r,mem_Ico.mpr ⟨by omega,by omega⟩,i, mem_inter.mpr ⟨y,by
            rw [add_assoc,← Nat.cast_add,show r+(d-r) = d by omega,← S]
            exact (o i).choose_spec⟩⟩
   linarith [single_le_sum (f := fun i => q0 (q6 (v j)) (w i • v (p i))) a5 Q]
 · have T : ∀ a ∈ C, ∃ f : Fin m → ℝ, (∀ i,0 ≤ f i) ∧ 0 < f a ∧ ∑ i ∈ C, f i • v (p i) = 0 := fun a
    K => by
    let j := p a
    have G : ∀ k : ZMod (2*r), qt r B C (k+(r : ZMod (2*r))) → qt r B C k := fun k hk => by
     rw [← a2 k]; exact hst _ hk
    by_cases N : (C ∩ B (j+(r : ZMod (2*r)))).Nonempty
    · obtain ⟨b,H⟩ := N; obtain ⟨U,A⟩ := mem_inter.mp H
      have a8 : b ≠ a := fun h => absurd (qb (by omega : r < 2*r) (by
       have := e a _ (h ▸ A); linear_combination -this)) (by omega)
      let f : Fin m → ℝ := fun i => if i = a ∨ i = b then 1 else 0
      refine ⟨f,fun i => by dsimp only [f]; split_ifs <;> norm_num,by simp [f],?_⟩
      rw [← sum_subset (show ({a,b} : Finset (Fin m)) ⊆ C by
       intro i y; rcases mem_insert.mp y with rfl | h
       · exact K
       · exact mem_singleton.mp h ▸ U)
       (fun i _ y => by simp only [mem_insert,mem_singleton,not_or] at y; simp [f,y.1,y.2]),
       sum_pair a8.symm]
      simp only [f,true_or,or_true,↓reduceIte,one_smul,e b _ A,E.2.2.1]; exact add_neg_cancel (v j)
    · have V : qt r B C j := by
       obtain ⟨s,O,b,H⟩ := hst (j-1) ⟨1,mem_Ico.mpr ⟨le_rfl,hr⟩, a, mem_inter.mpr ⟨K,by
        simpa using (o a).choose_spec⟩⟩
       have ⟨hs1,hsr⟩ := mem_Ico.mp O; have ae : 2 ≤ s := by
        by_contra h; have a9 : s = 1 := by omega
        subst a9; rw [Nat.cast_one,show j-1+(r : ZMod (2*r))+1 = j+↑r by ring] at H
        exact N ⟨b,H⟩
       exact G j ⟨s-1,mem_Ico.mpr ⟨by omega,by omega⟩,b, mem_inter.mpr ⟨(mem_inter.mp H).1,by
         have : j+(r : ZMod (2*r))+((s-1 : ℕ) : ZMod (2*r)) = j-1+↑r+↑s := by
          rw [Nat.cast_sub hs1,Nat.cast_one]; ring
         simpa [this] using (mem_inter.mp H).2⟩⟩
      have aa : qt r B C (j+(r : ZMod (2*r))) := hst j V
      let S1 := (Ico 1 r).filter fun s : ℕ => (C ∩ B (j+(s : ZMod (2*r)))).Nonempty
      let S2 := (Ico 1 r).filter fun t : ℕ => (C ∩ B (j+((r+t : ℕ) : ZMod (2*r)))).Nonempty
      have W : S1.Nonempty := by
       obtain ⟨s,hs,hn⟩ := V; exact ⟨s,mem_filter.mpr ⟨hs,hn⟩⟩
      have X : S2.Nonempty := by
       obtain ⟨t,ht,hn⟩ := aa; exact ⟨t,mem_filter.mpr ⟨ht,by rwa [add_assoc,← Nat.cast_add] at hn⟩⟩
      let s := S1.max' W; let t := S2.min' X; obtain ⟨O,b,H⟩ := mem_filter.mp (Finset.max'_mem S1 W)
      obtain ⟨M,c,hc⟩ := mem_filter.mp (Finset.min'_mem S2 X)
      have ⟨hs1,hsr⟩ := mem_Ico.mp O; have ⟨ht1,htr⟩ := mem_Ico.mp M
      obtain ⟨U,A⟩ := mem_inter.mp H; obtain ⟨af,D⟩ := mem_inter.mp hc; have ag : t < s := by
       by_contra ah
       obtain ⟨u,ab,F⟩ := G (j+(s : ZMod (2*r)))
        ⟨r-s,mem_Ico.mpr ⟨by omega,by omega⟩,a,mem_inter.mpr ⟨K,by
         have : j+(s : ZMod (2*r))+↑r+((r-s : ℕ) : ZMod (2*r)) = j := by
          rw [add_assoc,add_assoc,← Nat.cast_add,← Nat.cast_add,show s+(r+(r-s)) = 2*r by
           omega, natCast_self, add_zero]
         simpa [this] using (o a).choose_spec⟩⟩
       have ⟨hu1,hur⟩ := mem_Ico.mp ab; rw [add_assoc,← Nat.cast_add] at F
       rcases lt_trichotomy (s+u) r with hl | he | hg
       · exact absurd (Finset.le_max' S1 _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hl⟩,F⟩)) (by
          omega)
       · rw [he] at F; exact N F
       · exact absurd (Finset.min'_le S2 (s+u-r) (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
          by rwa [show r+(s+u-r) = s+u by omega]⟩)) (by omega)
      let u₀ := v j; let u₁ := v (j+(s : ZMod (2*r))); let u₂ := v (j+((r+t : ℕ) : ZMod (2*r)))
      have ac : u₂ = -v (j+(t : ZMod (2*r))) := by
       dsimp only [u₂]; rw [show j+((r+t : ℕ) : ZMod (2*r)) = j+↑t+↑r by push_cast; ring,E.2.2.1]
      have w0 : 0 < q0 (q6 u₁) u₂ := by
       dsimp only [u₁,u₂]; rw [show j+((r+t : ℕ) : ZMod (2*r)) = j+↑s+((r+t-s : ℕ) : ZMod (2*r)) by
         rw [add_assoc,← Nat.cast_add,show s+(r+t-s) = r+t by omega]]
       exact E.2.2.2 (j+↑s) (r+t-s) (by omega) (by omega)
      have w1 : 0 < q0 (q6 u₂) u₀ := by
       have : 0 < q0 (q6 (v (j+(t : ZMod (2*r))))) (-u₀) := by
        rw [← E.2.2.1,show j+(r : ZMod (2*r)) = j+↑t+((r-t : ℕ) : ZMod (2*r)) by
          rw [add_assoc,← Nat.cast_add,show t+(r-t) = r by omega]]
        exact E.2.2.2 (j+↑t) (r-t) (by omega) (by omega)
       rw [ac]
       simp only [q0,q6,Fin.sum_univ_two,Fin.isValue,↓reduceIte,one_ne_zero,Pi.neg_apply] at this ⊢
       linarith
      have w2 : 0 < q0 (q6 u₀) u₁ := E.2.2.2 j s hs1 hsr
      have ad : q0 (q6 u₁) u₂ • u₀ + q0 (q6 u₂) u₀ • u₁ + q0 (q6 u₀) u₁ • u₂ = 0 := by
       ext i; fin_cases i <;> simp [q0,q6,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply] <;> ring
      have Y : a ≠ b := fun h => absurd (qb (by omega : s < 2*r) (by
       rw [← h] at A; have := e a _ A; linear_combination -this)) (by omega)
      have Z : a ≠ c := fun h => absurd (qb (by omega : r+t < 2*r) (by
       rw [← h] at D; have := e a _ D; linear_combination -this)) (by omega)
      have a0 : b ≠ c := fun h => absurd (q3 (by omega : s < 2*r) (by omega : r+t < 2*r) (by
       rw [← h] at D; have e1 := e b _ A; have e2 := e b _ D; linear_combination e1.symm.trans e2))
       (by omega)
      let f : Fin m → ℝ := fun i => if i = a then q0 (q6 u₁) u₂
       else if i = b then q0 (q6 u₂) u₀
       else if i = c then q0 (q6 u₀) u₁ else 0
      refine ⟨f,fun _ => by dsimp only [f]; split_ifs <;> linarith,by simp [f,w0],?_⟩
      rw [← sum_subset (show ({a,b,c} : Finset (Fin m)) ⊆ C by
       intro i y; simp only [mem_insert,mem_singleton] at y
       rcases y with rfl | rfl | rfl <;> assumption)
       (fun i _ y => by simp only [mem_insert,mem_singleton,not_or] at y; simp [f,y.1,y.2.1,y.2.2]),
       sum_insert (by simp [Y,Z]), sum_insert (by simp [a0]),
       sum_singleton]
      simpa only [f,↓reduceIte,Y.symm,Z.symm,a0.symm,e b _ A,e c _ D,add_assoc] using ad
   choose f hf using fun a : C => T a.1 a.2
   refine ⟨hC,fun i => ∑ a : C,f a i,fun i y => sum_pos' (fun a _ => (hf a).1 i) ⟨⟨i,y⟩,mem_univ
    _,(hf ⟨i,y⟩).2.1⟩, ?_⟩
   simp only [Finset.sum_smul]; rw [sum_comm]; exact sum_eq_zero fun a _ => (hf a).2.2
private noncomputable def q9 (r : ℕ) (j : ZMod (2 * r)) : Fin 2 → ℝ := fun t => if t = 0 then cos
 (Real.pi*(j.val : ℝ)/(r : ℝ))
  else sin (Real.pi*(j.val : ℝ)/(r : ℝ))
private theorem q1R {r : ℕ} (A : 2 ≤ r) (j : ZMod (2 * r)) (t : ℕ) :
 ∃ z : ℤ, Real.pi * ((j + (t : ZMod (2 * r))).val : ℝ) / (r : ℝ) = Real.pi * (j.val : ℝ) / (r : ℝ) +
  Real.pi * (t : ℝ) / (r : ℝ) + (z : ℝ) * (2 * Real.pi) := by
 have p : 0 < 2*r := by omega
 have y : (0 : ℝ) < r := cast_pos.mpr (by omega)
 have i : (j+(t : ZMod (2*r))).val = (j.val+t) % (2*r) := by
  rw [q1y p,val_natCast,add_mod_mod]
 let q : ℕ := (j.val+t)/(2*r); have o : (2*r)*q+(j+(t : ZMod (2*r))).val = j.val+t := by
  rw [i]; exact div_add_mod (j.val+t) (2*r)
 have e : ((j+(t : ZMod (2*r))).val : ℝ) = (j.val : ℝ)+(t : ℝ)-2*(r : ℝ)*(q : ℝ) := by
  have B : (2*(r : ℝ))*(q : ℝ)+((j+(t : ZMod (2*r))).val : ℝ) = (j.val : ℝ)+(t : ℝ) := by
   exact_mod_cast o
  linarith
 refine ⟨-(q : ℤ),?_⟩; rw [e]; push_cast; field_simp [y.ne']; ring
private theorem qi {r : ℕ} (p : 2 ≤ r) (j : ZMod (2 * r)) (t : ℕ) :
 q0 (q9 r j) (q9 r (j + (t : ZMod (2 * r)))) = cos (Real.pi * (t : ℝ) / (r : ℝ)) ∧
 q0 (q6 (q9 r j)) (q9 r (j + (t : ZMod (2 * r)))) = sin (Real.pi * (t : ℝ) / (r : ℝ)) := by
 obtain ⟨z,o⟩ := q1R p j t; set α : ℝ := Real.pi*(j.val : ℝ)/(r : ℝ)
 set β : ℝ := Real.pi*(t : ℝ)/(r : ℝ); obtain ⟨y,A⟩ := q0z (q9 r j)
 have B : cos (α + β + (z : ℝ)*(2*Real.pi)) = cos (α + β) := Real.cos_add_int_mul_two_pi (α + β) z
 have D : sin (α + β + (z : ℝ)*(2*Real.pi)) = sin (α + β) := Real.sin_add_int_mul_two_pi (α + β) z
 have e : q9 r j 0 = cos α ∧ q9 r j 1 = sin α := ⟨rfl,if_neg (Fin.ne_of_val_ne (by norm_num))⟩
 have i : q9 r (j+(t : ZMod (2*r))) 0 = cos (α + β) ∧ q9 r (j+(t : ZMod (2*r))) 1 = sin (α + β) :=
  ⟨by change cos _ = _; rw [o,B],
   by dsimp only [q9]; rw [if_neg (Fin.ne_of_val_ne (by norm_num)),o,D]⟩
 refine ⟨?_,?_⟩
 · rw [q0,Fin.sum_univ_two,e.1,e.2,i.1,i.2,cos_add,sin_add]
   linear_combination cos β * cos_sq_add_sin_sq α
 · rw [q0,Fin.sum_univ_two,y,A,e.1,e.2,i.1,i.2,cos_add,sin_add]
   linear_combination sin β * cos_sq_add_sin_sq α
private theorem q0T {r : ℕ} (o : 2 ≤ r) :
 q1O r (q9 r) := by
 have e : (0 : ℝ) < r := cast_pos.mpr (by omega)
 have p : ∀ j : ZMod (2*r), q9 r j ≠ 0 := fun j B => by
  have D : q0 (q9 r j) (q9 r (j+((0 : ℕ) : ZMod (2*r)))) = cos 0 := by simpa using (qi o j 0).1
  simp [B,q0,cos_zero] at D
 refine ⟨o,p,fun j => ?_,fun j t E A => ?_⟩
 · have ⟨hd,hp⟩ := qi o j r
   have y : Real.pi*(r : ℝ)/(r : ℝ) = Real.pi := mul_div_cancel_right₀ _ e.ne'; rw [y,cos_pi] at hd
   rw [y,sin_pi] at hp; have i : q0 (q9 r j) (q9 r j) = 1 := by
    simpa [cos_zero] using (qi o j 0).1
   exact qz (p j)
    (by rw [hd,show -q9 r j = (-1 : ℝ) • q9 r j by simp,
         q2, i]; ring)
    (by rw [hp,show -q9 r j = (-1 : ℝ) • q9 r j by simp,
         q2, qc, mul_zero])
 · rw [(qi o j t).2]
   exact sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos pi_pos (cast_pos.mpr (by omega))) e)
    ((div_lt_iff₀ e).mpr (by
     have F : (t : ℝ) < r := cast_lt.mpr A; nlinarith [pi_pos]))
private theorem q0U {m r : ℕ} (hm : 5 ≤ m)
 {B : ZMod (2 * r) → Finset (Fin m)} (H : IsStandardGaleDiagram r B) :
 ∃ x : Fin m → Fin (m - 3) → ℝ, IsLabelledPolytope x ∧ (apexSet (faceLattice x)).ncard = 0 ∧
  faceLattice x = q1 r B ∧ (IsSimplicialPolytope x ↔ IsSimplicialGaleDiagram r B) := by
 have S : 2 ≤ r := H.1; have D := q0T S; let E : Fin m → ZMod (2*r) := fun a => (H.2.2.1 a).choose
 have J : ∀ a, a ∈ B (E a) := fun a => (H.2.2.1 a).choose_spec
 have o : ∀ a j, a ∈ B j → E a = j := fun a j T => by
  by_contra h; exact disjoint_left.mp (H.2.1 _ _ h) (J a) T
 have K : ∀ j : ZMod (2*r), ∃ t ∈ Ico 1 r, (B (j+(t : ZMod (2*r)))).Nonempty := fun j => by
   have M : ∑ t ∈ Ico 1 r, (B (j+(t : ZMod (2*r)))).card ≠ 0 := by
    have := H.2.2.2.2.2 j; omega
   obtain ⟨t,ht,U⟩ := exists_ne_zero_of_sum_ne_zero M
   exact ⟨t,ht,Finset.card_pos.mp (pos_of_ne_zero U)⟩
 have V : q03 (fun a => q9 r (E a)) univ := (q0u S H.2.1 H.2.2.1 D univ).mpr
   ⟨⟨⟨0,by omega⟩,mem_univ _⟩,fun j _ => by
    obtain ⟨t,ht,a,T⟩ := K (j+(r : ZMod (2*r))); exact ⟨t,ht,a,mem_inter.mpr ⟨mem_univ a,T⟩⟩⟩
 obtain ⟨_,w,hwp',a1⟩ := V; have y : ∀ i, 0 < w i := fun i => hwp' i (mem_univ i)
 let g : Fin m → Fin 2 → ℝ := fun i => w i • q9 r (E i)
 have ad : ∀ i, g i ≠ 0 := fun i h => D.2.1 (E i) ((smul_eq_zero.mp h).resolve_left (y i).ne')
 have W : ∀ C : Finset (Fin m), q03 g C ↔ q0b r B C := fun C => by
  rw [← q0u S H.2.1 H.2.2.1 D]
  refine ⟨fun ⟨hC,lam,hlp,hs⟩ => ⟨hC,fun i => lam i*w i, fun i A => mul_pos (hlp i A) (y i), by
   simpa only [g,mul_smul] using hs⟩, fun ⟨hC,mu,hmp,hs⟩ => ⟨hC,fun i => mu i/w i, fun i A =>
   div_pos (hmp i A) (y i), by
     refine (sum_congr rfl fun i _ => ?_).trans hs
     dsimp only [g]; rw [smul_smul,div_mul_cancel₀ _ (y i).ne']⟩⟩
 have a2 : ∀ (j : ZMod (2*r)) (t : ℕ), q9 r (j+(t : ZMod (2*r))) = cos (Real.pi*t/r) • q9 r j + sin
  (Real.pi*t/r) • q6 (q9 r j) := fun j t => qz (D.2.1 j)
   (by simp [qO,q2,(qi S j t).1,
    show q0 (q9 r j) (q9 r j) = 1 by
     simpa using (qi S j 0).1,
    qu (q9 r j) (q6 _), qc])
   (by simp [qO,q2,(qi S j t).2,
    qc, show q0 (q6 (q9 r j)) (q6 (q9 r j)) = 1 by
     have e : q0 (q9 r j) (q9 r j) = 1 := by simpa using (qi S j 0).1
     simp only [q0,q6,Fin.sum_univ_two,Fin.isValue,↓reduceIte,one_ne_zero] at e ⊢; linarith])
 have N : ∀ (u : Fin 2 → ℝ) (j : ZMod (2*r)) {t : ℕ}, 1 ≤ t → t < r → q0 u (q9 r j) = 0 → q0 u (q9 r
  (j+(t : ZMod (2*r)))) = 0 → u = 0 := fun u j {t} ht1 G h1 h2 => by
  have ae : 0 < sin (Real.pi*t/r) := by
   simpa [(qi S j t).2] using D.2.2.2 j t ht1 G
  rw [a2 j t,qO,q2,q2,h1,mul_zero,zero_add] at h2
  exact qz (D.2.1 j)
   (by rw [qu,h1]; simp [q0])
   (by rw [qu,(_root_.mul_eq_zero.mp h2).resolve_left ae.ne']; simp [q0])
 have a3 : ∀ u : Fin 2 → ℝ, (∀ i,q0 u (g i) = 0) → u = 0 := fun u X => by
  let a0 : Fin m := ⟨0,by omega⟩
  obtain ⟨t,Y,b0,af⟩ := K (E a0); have ⟨ht1,G⟩ := mem_Ico.mp Y
  exact N u (E a0) ht1 G
   ((_root_.mul_eq_zero.mp (by simpa [g,q2] using X a0)).resolve_left (y a0).ne')
   ((_root_.mul_eq_zero.mp (by simpa [g,o b0 _ af,q2] using X b0)).resolve_left (y b0).ne')
 have a4 : ∀ i : Fin m, q03 g {i}ᶜ := fun i => (W {i}ᶜ).mpr
  ⟨qq fun h => by have := congrArg Finset.card h; simp at this; omega,
   fun k _ => by
    have as := H.2.2.2.2.2 (k+(r : ZMod (2*r))); set O := k+(r : ZMod (2*r))
    have h1 : ∀ t, (B (O+(t : ZMod (2*r)))).card = ({i}ᶜ ∩ B (O+(t : ZMod (2*r)))).card + (if i ∈ B
     (O+↑t) then 1 else 0) := fun t => by
     by_cases A : i ∈ B (O+(t : ZMod (2*r)))
     · have he : {i}ᶜ ∩ B (O+(t : ZMod (2*r))) = (B (O+↑t)).erase i := by
        ext x; simp
       rw [if_pos A,he,card_erase_add_one A]
     · have he : {i}ᶜ ∩ B (O+(t : ZMod (2*r))) = B (O+↑t) := by
        ext x; simp only [mem_inter,mem_compl,mem_singleton]
        exact ⟨fun h => h.2,fun h => ⟨fun hx => A (hx ▸ h),h⟩⟩
       rw [if_neg A,he,add_zero]
    have P : ∑ t ∈ Ico 1 r, (B (O+(t : ZMod (2*r)))).card ≤ 1 + ∑ t ∈ Ico 1 r, ({i}ᶜ ∩ B (O+(t :
     ZMod (2*r)))).card := by
     simp_rw [h1]; rw [sum_add_distrib,add_comm]
     refine Nat.add_le_add_right ?_ _; rw [sum_boole,Nat.cast_id]
     refine card_le_one.mpr fun t₁ h1' t₂ h2' => ?_
     have e := (o i _ (mem_filter.mp h1').2).symm.trans
      (o i _ (mem_filter.mp h2').2)
     have ⟨_,l1⟩ := mem_Ico.mp (mem_filter.mp h1').1
     have ⟨_,l2⟩ := mem_Ico.mp (mem_filter.mp h2').1
     exact q3 (by omega : t₁ < 2*r) (by omega : t₂ < 2*r) (by linear_combination e)
    have M : ∑ t ∈ Ico 1 r, ({i}ᶜ ∩ B (O+(t : ZMod (2*r)))).card ≠ 0 := by omega
    obtain ⟨t,ht,U⟩ := exists_ne_zero_of_sum_ne_zero M
    exact ⟨t,ht,Finset.card_pos.mp (pos_of_ne_zero U)⟩⟩
 have ag : qY g := ⟨a3,a1,fun u X => by
  have Z : ∑ i : Fin m, q0 u (g i) = 0 := by
   rw [← q0n,a1]; simp [q0]
  have ⟨a,T⟩ : ∃ a, 0 < q0 u (g a) := by
   by_contra h; have P : ∀ i, q0 u (g i) ≤ 0 := fun i => not_lt.mp fun p => h ⟨i,p⟩
   obtain ⟨i,A⟩ : ∃ i, q0 u (g i) ≠ 0 := by
    by_contra U; exact X (a3 u fun i => not_not.mp fun p => U ⟨i,p⟩)
   have hs := sum_lt_sum (f := fun j => q0 u (g j)) (g := fun _ => (0 : ℝ)) (fun j _ => P j)
    ⟨i,mem_univ i,lt_of_le_of_ne (P i) A⟩
   simp only [sum_const_zero] at hs; linarith
  obtain ⟨_,c,a5,ah⟩ := a4 a; have a6 : ∑ i ∈ {a}ᶜ, c i*q0 u (g i) = 0 := by
   simp_rw [← q2]; rw [← q0n,ah]; simp [q0]
  have ⟨b,hba,Q⟩ : ∃ b ≠ a, 0 < q0 u (g b) := by
   by_contra h
   have P : ∀ i ∈ ({a}ᶜ : Finset (Fin m)), c i*q0 u (g i) ≤ 0 := fun i A =>
    mul_nonpos_of_nonneg_of_nonpos (a5 i A).le
     (not_lt.mp fun p => h ⟨i,mem_singleton.not.mp (mem_compl.mp A),p⟩)
   have a7 := (Finset.sum_eq_zero_iff_of_nonpos P).mp a6
   have : ∀ i ∈ ({a}ᶜ : Finset (Fin m)), q0 u (g i) = 0 := fun i A => (_root_.mul_eq_zero.mp (a7 i
    A)).resolve_left (a5 i A).ne'
   rw [← add_sum_erase _ _ (mem_univ a),sum_eq_zero fun i A => this i (by
    simp [(mem_erase.mp A).1]),add_zero] at Z
   linarith
  exact one_lt_card.mpr
   ⟨a,mem_filter.mpr ⟨mem_univ a,T⟩, b, mem_filter.mpr ⟨mem_univ b,Q⟩, hba.symm⟩⟩
 obtain ⟨x,hx,G⟩ := qK (d := m-3) ag (by omega); have ai : faceLattice x = q1 r B := by
  rw [qE G]; ext F; change (F = univ ∨ q03 g Fᶜ) ↔ F = univ ∨ q0b r B Fᶜ; by_cases hF : F = univ
  · simp [hF]
  · simp only [hF,false_or,W Fᶜ]
 have aj : (apexSet (faceLattice x)).ncard = 0 := (Set.ncard_eq_zero (Set.toFinite _)).mpr
  (Set.eq_empty_iff_forall_notMem.mpr fun i A => ad i ((qf G i).mp A))
 refine ⟨x,hx,aj,ai,?_⟩; rw [q0q G]; unfold IsSimplicialGaleDiagram
 refine ⟨fun ak => ⟨H,fun j ⟨⟨a,T⟩,⟨b,Q⟩⟩ => ?_⟩,fun ⟨_,hno⟩ C hC u X => ?_⟩
 · have M : j ≠ j+(r : ZMod (2*r)) := fun h => absurd (qb (by omega : r < 2*r) (by
    linear_combination -h)) (by omega)
   have a8 : a ≠ b := fun h => disjoint_left.mp (H.2.1 _ _ M) T (h ▸ Q)
   have a9 : q03 g {a, b} := ⟨⟨a,by simp⟩, fun i => if i = a then (w a)⁻¹ else (w b)⁻¹, fun i _ =>
    by dsimp only; split_ifs <;> [exact inv_pos.mpr (y a); exact inv_pos.mpr (y b)], by
     rw [sum_pair a8]
     simp only [↓reduceIte,a8.symm,g,smul_smul,inv_mul_cancel₀ (y a).ne',inv_mul_cancel₀ (y
      b).ne',one_smul, o a _ T, o b _ Q, D.2.2.1, add_neg_cancel]⟩
   have hp := ak {a, b} a9 (q6 (q9 r j)) fun i A => by
    simp only [g,q2]; rcases mem_insert.mp A with al | am
    · rw [al,o a _ T,qc,mul_zero]
    · rw [mem_singleton.mp am,o b _ Q,D.2.2.1,show -q9 r j = (-1 : ℝ) • q9 r j by simp, q2,
       qc, mul_zero, mul_zero]
   have U : q0 (q9 r j) (q9 r j) = 0 := by
    have e0 : -q9 r j 1 = 0 := congrFun hp 0; have e1 : q9 r j 0 = 0 := congrFun hp 1
    have an : q9 r j 1 = 0 := neg_eq_zero.mp e0; simp [q0,Fin.sum_univ_two,e1,an]
   linarith [(show q0 (q9 r j) (q9 r j) = 1 by
    simpa using (qi S j 0).1)]
 · have ⟨⟨a,haC⟩,_⟩ := hC; have aa := ((W C).mp hC).2; let j := E a
   have ao : q0 u (q9 r j) = 0 := (_root_.mul_eq_zero.mp (by
    simpa [g,j,q2] using X a haC)).resolve_left (y a).ne'
   have ab : ∃ t ∈ Ico 1 r, (C ∩ B (j+(t : ZMod (2*r)))).Nonempty := by
    by_contra U; obtain ⟨s,ap,b,Q⟩ := aa (j-1) ⟨1,mem_Ico.mpr ⟨le_rfl,S⟩, a, mem_inter.mpr ⟨haC,by
     simpa using J a⟩⟩
    have ⟨hs1,hsr⟩ := mem_Ico.mp ap; by_cases ac : s = 1
    · subst ac; exact hno j ⟨⟨a,J a⟩,⟨b,by
       have : j-1+(r : ZMod (2*r))+(1 : ZMod (2*r)) = j+↑r := by ring
       simpa [this] using (mem_inter.mp Q).2⟩⟩
    · obtain ⟨c,hc⟩ := aa (j+(r : ZMod (2*r)))
       ⟨s-1,mem_Ico.mpr ⟨by omega,by omega⟩, b, mem_inter.mpr ⟨(mem_inter.mp Q).1,by
         have : j+(r : ZMod (2*r))+((s-1 : ℕ) : ZMod (2*r)) = j-1+↑r+↑s := by
          rw [Nat.cast_sub hs1,Nat.cast_one]; ring
         simpa [this] using (mem_inter.mp Q).2⟩⟩
      rw [show j+(r : ZMod (2*r))+(r : ZMod (2*r)) = j by
       rw [add_assoc,← Nat.cast_add,← two_mul,natCast_self,add_zero]] at hc
      exact U ⟨c,hc⟩
   obtain ⟨t,Y,b,Q⟩ := ab; have ⟨ht1,htr'⟩ := mem_Ico.mp Y; obtain ⟨aq,ar⟩ := mem_inter.mp Q
   exact N u j ht1 htr' ao
    ((_root_.mul_eq_zero.mp (by simpa [g,o b _ ar,q2] using X b aq)).resolve_left (y b).ne')
private theorem q1Va {r : ℕ} (a9 : 2 ≤ r) {p : Fin r → Fin 2 → ℝ}
 (hpn : ∀ k : Fin r, q0 (p k) (p k) = 1)
 (M : ∀ k₁ k₂ : Fin r, k₁ < k₂ → 0 < q0 (q6 (p k₁)) (p k₂)) :
 ∃ v : ZMod (2 * r) → Fin 2 → ℝ, q1O r v ∧ Injective v ∧
  (∀ k : Fin r, v (k.1 : ZMod (2 * r)) = p k) ∧
  ∀ j : ZMod (2 * r), ∃ k : Fin r, v j = p k ∨ v j = -p k := by
 have V : 0 < 2 * r := by omega
 let v : ZMod (2 * r) → Fin 2 → ℝ := fun j =>
  if hj : j.val < r then p ⟨j.val, hj⟩ else -p ⟨j.val - r, by have := qa V j; omega⟩
 have D : q1O r v := by
  have aI : ∀ j : ZMod (2 * r), v j ≠ 0 := fun j h0 => by
   dsimp only [v] at h0
   split_ifs at h0 with hj
   · have h1 := hpn ⟨j.val, hj⟩; simp [h0, q0] at h1
   · have h1 := hpn ⟨j.val - r, by have := qa V j; omega⟩
     have aZ : p ⟨j.val - r, _⟩ = 0 := neg_eq_zero.mp h0
     simp [aZ, q0] at h1
  have ap : ∀ j : ZMod (2 * r), v (j + (r : ZMod (2 * r))) = -v j := fun j => by
   have al := qa V j
   have H : (j + (r : ZMod (2 * r))).val = (j.val + r) % (2 * r) := by
    rw [q1y V, val_natCast, mod_eq_of_lt (by omega : r < 2 * r)]
   by_cases hj : j.val < r
   · have aJ : (j + (r : ZMod (2 * r))).val = j.val + r := by
      rw [H]
      exact mod_eq_of_lt (by omega)
     have b2 : ¬ (j + (r : ZMod (2 * r))).val < r := by omega
     dsimp only [v]
     rw [dif_neg b2, dif_pos hj]
     congr 2; apply Fin.ext; dsimp only; omega
   · have aJ : (j + (r : ZMod (2 * r))).val = j.val - r := by
      rw [H, show j.val + r = (j.val - r) + 2 * r by omega, add_mod_right,
       mod_eq_of_lt (by omega)]
     have b3 : (j + (r : ZMod (2 * r))).val < r := by omega
     dsimp only [v]
     rw [dif_pos b3, dif_neg hj, neg_neg]; congr 1; apply Fin.ext; exact aJ
  refine ⟨a9, aI, ap, fun j t bm aK => ?_⟩
  have al := qa V j; have H : (j + (t : ZMod (2 * r))).val = (j.val + t) % (2 * r) := by
   rw [q1y V, val_natCast, mod_eq_of_lt (by omega : t < 2 * r)]
  have W : ∀ w : Fin 2 → ℝ, q6 (-w) = -q6 w := fun w => by
   funext s; fin_cases s <;> simp [q6]
  have Q : ∀ a b : Fin 2 → ℝ, q0 (-a) b = -q0 a b := fun a b => by
   rw [show -a = (-1 : ℝ) • a by simp, qr]; ring
  have S : ∀ a b : Fin 2 → ℝ, q0 a (-b) = -q0 a b := fun a b => by
   rw [show -b = (-1 : ℝ) • b by simp, q2]; ring
  have X : ∀ a b : Fin 2 → ℝ, q0 (q6 b) a = -q0 (q6 a) b := fun a b => by
   obtain ⟨a0, a1⟩ := q0z a; obtain ⟨b0, b1⟩ := q0z b
   simp only [q0, Fin.sum_univ_two, a0, a1, b0, b1]; ring
  by_cases hj : j.val < r
  · by_cases am : j.val + t < r
    · have aq : (j + (t : ZMod (2 * r))).val = j.val + t := by
       rw [H, mod_eq_of_lt (by omega)]
      dsimp only [v]; rw [dif_pos hj, dif_pos (by omega : (j + _).val < r)]
      exact M ⟨j.val, hj⟩ ⟨_, _⟩ (Fin.mk_lt_mk.mpr (by omega))
    · have aq : (j + (t : ZMod (2 * r))).val = j.val + t := by
       rw [H, mod_eq_of_lt (by omega)]
      dsimp only [v]; rw [dif_pos hj, dif_neg (by omega : ¬ (j + _).val < r), S, ← X]
      exact M ⟨_, _⟩ ⟨j.val, hj⟩ (by change _ - r < j.val; omega)
  · by_cases am : j.val + t < 2 * r
    · have aq : (j + (t : ZMod (2 * r))).val = j.val + t := by rw [H, mod_eq_of_lt am]
      dsimp only [v]; rw [dif_neg hj, dif_neg (by omega : ¬ (j + _).val < r), W, Q, S, neg_neg]
      exact M ⟨j.val - r, _⟩ ⟨_, _⟩ (Fin.mk_lt_mk.mpr (by omega))
    · have aq : (j + (t : ZMod (2 * r))).val = j.val + t - 2 * r := by
       rw [H]; conv_lhs => rw [show j.val + t = (j.val + t - 2 * r) + 2 * r by omega]
       rw [add_mod_right, mod_eq_of_lt (by omega)]
      dsimp only [v]; rw [dif_neg hj, dif_pos (by omega : (j + _).val < r), W, Q, ← X]
      exact M ⟨_, _⟩ ⟨j.val - r, _⟩ (Fin.mk_lt_mk.mpr (by omega))
 have a8 : Injective v := fun j₁ j₂ heq => by
  by_contra a5; let d : ℕ := (j₂ - j₁).val; have be : d < 2 * r := qa V _
  have ah : j₂ = j₁ + (d : ZMod (2 * r)) := by dsimp only [d]; rw [q4 V]; ring
  have bn : d ≠ 0 := fun h0 => a5 (by rw [ah, h0]; simp)
  by_cases b4 : d = r
  · rw [ah, b4, D.2.2.1] at heq; exact D.2.1 j₁ (funext fun t => by
     have hc : v j₁ t + v j₁ t = 0 := add_eq_zero_iff_eq_neg.mpr (congrFun heq t)
     change v j₁ t = 0; linarith)
  · by_cases ag : d < r
    · have Y := D.2.2.2 j₁ d (by omega) ag; rw [← ah, ← heq, qc] at Y; linarith
    · have b5 : j₁ = j₂ + ((2 * r - d : ℕ) : ZMod (2 * r)) := by
       rw [ah, add_assoc, ← Nat.cast_add, show d + (2 * r - d) = 2 * r by omega,
        natCast_self, add_zero]
      have Y := D.2.2.2 j₂ (2 * r - d) (by omega) (by omega); rw [← b5, heq, qc] at Y; linarith
 refine ⟨v, D, a8, fun k => ?_, fun j => ?_⟩
 · have H : ((k.1 : ZMod (2 * r))).val = k.1 := by
    rw [val_natCast, mod_eq_of_lt (by omega : k.1 < 2 * r)]
   dsimp only [v]; rw [dif_pos (by omega : ((k.1 : ZMod (2 * r))).val < r)]
   congr 1; exact Fin.ext H
 · by_cases hj : j.val < r
   · exact ⟨⟨j.val, hj⟩, Or.inl (dif_pos hj)⟩
   · exact ⟨⟨j.val - r, by have := qa V j; omega⟩, Or.inr (dif_neg hj)⟩
private theorem q1Vb {m r : ℕ} {g u : Fin m → Fin 2 → ℝ} {s : Fin m → ℝ}
 (hv : qY g) (hs : ∀ a : Fin m, 0 < s a) (hgu : ∀ a : Fin m, g a = s a • u a)
 {v : ZMod (2 * r) → Fin 2 → ℝ} (D : q1O r v) (a8 : Injective v)
 (hcov : ∀ a : Fin m, ∃ j : ZMod (2 * r), u a = v j)
 (hocc : ∀ j : ZMod (2 * r), ∃ a : Fin m, u a = v j ∨ u a = -v j) :
 ∃ B : ZMod (2 * r) → Finset (Fin m), q12 r B ∧ q0t g = q1 r B := by
 have a9 : 2 ≤ r := D.1
 have V : 0 < 2 * r := by omega
 let B : ZMod (2 * r) → Finset (Fin m) := fun j => univ.filter fun a => u a = v j
 have Z : q12 r B := by
  refine ⟨a9, fun j₁ j₂ a5 => disjoint_left.mpr fun a h1 h2 =>
   a5 (a8 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)),
   fun a => let ⟨j', hj'⟩ := hcov a; ⟨j', mem_filter.mpr ⟨mem_univ _, hj'⟩⟩,
   fun j => ?_, fun j => ?_⟩
  · obtain ⟨a, ha | ha⟩ := hocc j
    · exact Or.inl ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    · exact Or.inr ⟨a, mem_filter.mpr ⟨mem_univ _, by rw [D.2.2.1, ha]⟩⟩
  · have aL : q6 (v j) ≠ 0 := fun h0 => by
     have Y := qF (D.2.1 j); simp [h0, q0] at Y
    have aa := hv.2.2 (q6 (v j)) aL
    let U : Finset (Fin m) := (Ico 1 r).biUnion fun t => B (j + (t : ZMod (2 * r)))
    have aM : (univ.filter fun a => 0 < q0 (q6 (v j)) (g a)) ⊆ U := by
     intro a ha; have a3 := (mem_filter.mp ha).2; rw [hgu a, q2] at a3
     have ad : 0 < q0 (q6 (v j)) (u a) := by
      by_contra au; linarith [mul_nonpos_of_nonneg_of_nonpos (hs a).le (not_lt.mp au)]
     obtain ⟨j', hj'⟩ := hcov a
     let t : ℕ := (j' - j).val; have bf : t < 2 * r := qa V _
     have ae : j' = j + (t : ZMod (2 * r)) := by dsimp only [t]; rw [q4 V]; ring
     rw [hj', ae] at ad
     have hneg : ∀ w : Fin 2 → ℝ, q0 (q6 (v j)) (-w) = -q0 (q6 (v j)) w := fun w => by
      rw [show -w = (-1 : ℝ) • w by simp, q2]; ring
     have b6 : t ∈ Ico 1 r := by
      refine mem_Ico.mpr ⟨?_, ?_⟩
      · by_contra h0; have b7 : t = 0 := by omega
        rw [b7] at ad; simp [qc] at ad
      · by_contra b8; rcases eq_or_lt_of_le (not_lt.mp b8) with aK | as
        · rw [show (t : ZMod (2 * r)) = (r : ZMod (2 * r)) from congrArg Nat.cast aK.symm,
           D.2.2.1, hneg, qc] at ad; linarith
        · have b9 : j + (t : ZMod (2 * r)) = j + ((t - r : ℕ) : ZMod (2 * r)) + (r : ZMod (2 * r))
           := by rw [add_assoc, ← Nat.cast_add, show t - r + r = t by omega]
          rw [b9, D.2.2.1, hneg] at ad
          linarith [D.2.2.2 j (t - r) (by omega) (by omega)]
     exact mem_biUnion.mpr ⟨t, b6, mem_filter.mpr ⟨mem_univ _, by rw [hj', ae]⟩⟩
    have aj : U.card = ∑ t ∈ Ico 1 r, (B (j + (t : ZMod (2 * r)))).card :=
     card_biUnion fun t₁ h₁ t₂ h₂ a5 => disjoint_left.mpr fun a ba bb =>
      a5 (q3 (by have := (mem_Ico.mp h₁).2; omega) (by have := (mem_Ico.mp h₂).2; omega)
       (add_left_cancel (a8 ((mem_filter.mp ba).2.symm.trans (mem_filter.mp bb).2))))
    exact aa.trans ((card_le_card aM).trans_eq aj)
 refine ⟨B, Z, ?_⟩; ext F
 refine or_congr_right ((Iff.intro
  (fun ⟨hC, w, Y, hs'⟩ => ⟨hC, fun a => w a * s a, fun a ha => mul_pos (Y a ha) (hs a), by
    refine (sum_congr rfl fun a _ => ?_).trans hs'
    dsimp only; rw [← (mem_filter.mp (Z.2.2.1 a).choose_spec).2, hgu a, smul_smul, mul_comm]⟩)
  (fun ⟨hC, w, Y, hs'⟩ => ⟨hC, fun a => w a / s a, fun a ha => div_pos (Y a ha) (hs a), by
    refine (sum_congr rfl fun a _ => ?_).trans hs'
    dsimp only; rw [← (mem_filter.mp (Z.2.2.1 a).choose_spec).2, hgu a, smul_smul,
     div_mul_cancel₀ _ (hs a).ne']⟩)).trans
  (q0u Z.1 Z.2.1 Z.2.2.1 D Fᶜ))
private theorem q1V {m : ℕ} (hm : 5 ≤ m)
 {g : Fin m → Fin 2 → ℝ} (hv : qY g) (aO : ∀ a : Fin m, g a ≠ 0) :
 ∃ (r : ℕ) (B : ZMod (2 * r) → Finset (Fin m)), r ≤ m ∧ q12 r B ∧ q0t g = q1 r B := by
 let a₀ : Fin m := ⟨0, by omega⟩
 have E : ∀ a : Fin m, 0 < sqrt (q0 (g a) (g a)) := fun a => sqrt_pos.mpr (lt_of_le_of_ne
  (sum_nonneg fun _ _ => mul_self_nonneg _) fun h => aO a (q08.mp h.symm))
 let u : Fin m → Fin 2 → ℝ := fun a => (sqrt (q0 (g a) (g a)))⁻¹ • g a
 have hgu : ∀ a : Fin m, g a = sqrt (q0 (g a) (g a)) • u a := fun a => by
  dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (E a).ne', one_smul]
 have N : ∀ a : Fin m, q0 (u a) (u a) = 1 := fun a => by
  have ar : 0 ≤ q0 (g a) (g a) := sum_nonneg fun _ _ => mul_self_nonneg _; have Y := E a
  have a5 : q0 (g a) (g a) ≠ 0 := by linarith [sq_sqrt ar, sq_pos_of_pos Y]
  dsimp only [u]; rw [qr, q2, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt ar, inv_mul_cancel₀ a5]
 let e₁ : Fin 2 → ℝ := u a₀; let e₂ : Fin 2 → ℝ := q6 e₁; have he₁ : q0 e₁ e₁ = 1 := N a₀
 have he₁_nz : e₁ ≠ 0 := fun h0 => by simp [h0, q0] at he₁
 have he₂ : q0 e₂ e₂ = 1 := by
  obtain ⟨p0, p1⟩ := q0z e₁; rw [q0, Fin.sum_univ_two] at he₁ ⊢; dsimp only [e₂]; rw [p0, p1]
  linarith
 have he₁₂ : q0 e₁ e₂ = 0 := by rw [qu]; exact qc e₁
 have a7 : ∀ w : Fin 2 → ℝ, w = q0 e₁ w • e₁ + q0 e₂ w • e₂ := fun w => qz he₁_nz
   (by simp only [qO, q2]
       rw [show q0 e₁ e₁ = 1 from he₁, show q0 e₁ e₂ = 0 from he₁₂]; ring)
   (by change _ = q0 e₂ _; simp only [qO, q2]
       rw [qu e₂ e₁, show q0 e₁ e₂ = 0 from he₁₂, show q0 e₂ e₂ = 1 from he₂]; ring)
 have O : ∀ w : Fin 2 → ℝ, (q0 e₁ w) ^ 2 + (q0 e₂ w) ^ 2 = q0 w w := fun w => by
  conv_rhs => rw [a7 w]
  simp only [q01, qO, qr, q2]
  rw [show q0 e₁ e₁ = 1 from he₁, show q0 e₂ e₂ = 1 from he₂, show q0 e₁ e₂ = 0 from he₁₂,
   qu e₂ e₁, show q0 e₁ e₂ = 0 from he₁₂]; ring
 let y : Fin m → Fin 2 → ℝ := fun a =>
  if 0 < q0 e₂ (u a) ∨ (q0 e₂ (u a) = 0 ∧ 0 < q0 e₁ (u a)) then u a else -u a
 have A : ∀ a : Fin m, (y a = u a ∨ y a = -u a) ∧ q0 (y a) (y a) = 1 ∧
  (0 < q0 e₂ (y a) ∨ (q0 e₂ (y a) = 0 ∧ q0 e₁ (y a) = 1)) := by
  intro a; dsimp only [y]; have af := (O (u a)).trans (N a)
  by_cases h : 0 < q0 e₂ (u a) ∨ (q0 e₂ (u a) = 0 ∧ 0 < q0 e₁ (u a))
  · rw [if_pos h]; refine ⟨Or.inl rfl, N a, ?_⟩; rcases h with Y | ⟨hz, bg⟩
    · exact Or.inl Y
    · right; refine ⟨hz, ?_⟩; rw [hz] at af; nlinarith
  · rw [if_neg h]; have a2 : ∀ w : Fin 2 → ℝ, q0 w (-u a) = -q0 w (u a) := fun w => by
     rw [show -u a = (-1 : ℝ) • u a by simp, q2]; ring
    refine ⟨Or.inr rfl, by rw [show -u a = (-1 : ℝ) • u a by simp, qr, q2, N a]; ring, ?_⟩
    rcases lt_trichotomy (q0 e₂ (u a)) 0 with ag | hz | as
    · left; rw [a2]; linarith
    · right; rw [a2, a2, hz, neg_zero]
      have au : q0 e₁ (u a) ≤ 0 := not_lt.mp fun Y => h (Or.inr ⟨hz, Y⟩)
      rw [hz] at af; exact ⟨rfl, by nlinarith⟩
    · exact absurd (Or.inl as) h
 have P : ∀ a b : Fin m, q0 e₁ (y a) = q0 e₁ (y b) → y a = y b := by
  intro a b he; have ha := A a; have hb := A b
  have af := (O (y a)).trans ha.2.1; have bh := (O (y b)).trans hb.2.1
  have aP : 0 ≤ q0 e₂ (y a) := by rcases ha.2.2 with h | ⟨h, _⟩ <;> linarith
  have aQ : 0 ≤ q0 e₂ (y b) := by rcases hb.2.2 with h | ⟨h, _⟩ <;> linarith
  have bi : q0 e₂ (y a) ^ 2 = q0 e₂ (y b) ^ 2 := by rw [he] at af; linarith
  have aR : q0 e₂ (y a) = q0 e₂ (y b) := by nlinarith
  rw [a7 (y a), a7 (y b), he, aR]
 let K : Finset ℝ := univ.image fun a : Fin m => -q0 e₁ (y a); let r : ℕ := K.card
 have an : r ≤ m := card_image_le.trans (by simp)
 have a9 : 2 ≤ r := by
  by_contra bc
  have aN : 0 < r := Finset.card_pos.mpr ⟨_, mem_image_of_mem _ (mem_univ a₀)⟩
  have aS : r = 1 := by omega
  obtain ⟨c0, av⟩ := card_eq_one.mp aS
  have ak : ∀ a : Fin m, y a = y a₀ := fun a => P a a₀ (by
   have ha : -q0 e₁ (y a) = c0 := mem_singleton.mp (av ▸ mem_image_of_mem _ (mem_univ a))
   have h0 : -q0 e₁ (y a₀) = c0 := mem_singleton.mp (av ▸ mem_image_of_mem _ (mem_univ a₀))
   linarith)
  have aw : q6 (y a₀) ≠ 0 := fun h0 => by
   have := qF (show y a₀ ≠ 0 from fun h => by have h1 := (A a₀).2.1; simp [h, q0] at h1)
   simp [h0, q0] at this
  have aa := hv.2.2 (q6 (y a₀)) aw
  have ax : (univ.filter fun a => 0 < q0 (q6 (y a₀)) (g a)) = ∅ := by
   rw [Finset.eq_empty_iff_forall_notMem]; intro a ha; have a3 := (mem_filter.mp ha).2
   have aT : q0 (q6 (y a₀)) (u a) = 0 := by
    rcases (A a).1 with h | h
    · rw [← h, ak a, qc]
    · rw [show u a = (-1 : ℝ) • y a₀ by rw [← ak a, h]; simp, q2, qc, mul_zero]
   rw [hgu a, q2, aT, mul_zero] at a3; linarith
  rw [ax, card_empty] at aa; omega
 let T : Fin r ≃o K := K.orderIsoOfFin rfl
 let p : Fin r → Fin 2 → ℝ := fun k => y (mem_image.mp (T k).2).choose
 have J : ∀ k : Fin r, -q0 e₁ (p k) = (T k).1 := fun k => (mem_image.mp (T k).2).choose_spec.2
 have G : ∀ k : Fin r, q0 (p k) (p k) = 1 ∧ (0 < q0 e₂ (p k) ∨ (q0 e₂ (p k) = 0 ∧ q0 e₁ (p k) = 1))
  := fun k => let Y := A (mem_image.mp (T k).2).choose; ⟨Y.2.1, Y.2.2⟩
 have M : ∀ k₁ k₂ : Fin r, k₁ < k₂ → 0 < q0 (q6 (p k₁)) (p k₂) := by
  intro k₁ k₂ ag; have ay : (T k₁).1 < (T k₂).1 := T.strictMono ag; rw [← J k₁, ← J k₂] at ay
  obtain ⟨az, aU⟩ := G k₁; obtain ⟨aV, aA⟩ := G k₂
  have aW := (O (p k₁)).trans az; have bj := (O (p k₂)).trans aV
  have aG : 0 ≤ q0 e₂ (p k₁) := by rcases aU with h | ⟨h, _⟩ <;> linarith
  have aB : 0 < q0 e₂ (p k₂) := by
   rcases aA with Y | ⟨_, h1⟩
   · exact Y
   · exfalso; nlinarith
  have aC : q0 (q6 (p k₁)) (p k₂) = q0 e₁ (p k₁) * q0 e₂ (p k₂) - q0 e₂ (p k₁) * q0 e₁ (p k₂) := by
   have aD : q6 (p k₁) = q0 e₁ (p k₁) • e₂ + (-q0 e₂ (p k₁)) • e₁ := by
    conv_lhs => rw [a7 (p k₁)]
    funext i; fin_cases i <;> (simp only [q6, e₂, Fin.zero_eta, Fin.mk_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, neg_smul, Pi.neg_apply, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 from Fin.ne_of_val_ne (by norm_num)]; ring)
   rw [aD, q01, qr (q0 e₁ (p k₁)) e₂ (p k₂), qr (-q0 e₂ (p k₁)) e₁ (p k₂)]; ring
  rw [aC]
  by_cases bk : 0 ≤ q0 e₁ (p k₂)
  · have : q0 e₂ (p k₁) < q0 e₂ (p k₂) := by nlinarith
    nlinarith
  · by_cases aX : 0 ≤ q0 e₁ (p k₁)
    · rcases eq_or_lt_of_le aX with bl | aY
      · have : 0 < q0 e₂ (p k₁) := by nlinarith
        nlinarith
      · nlinarith [mul_pos aY aB, mul_nonneg aG (show 0 ≤ -q0 e₁ (p k₂) by linarith)]
    · have : q0 e₂ (p k₂) < q0 e₂ (p k₁) := by nlinarith
      nlinarith
 obtain ⟨v, D, a8, hvk, hvj⟩ := q1Va a9 (fun k => (G k).1) M
 have hcov : ∀ a : Fin m, ∃ j : ZMod (2 * r), u a = v j := fun a => by
  have a4 : -q0 e₁ (y a) ∈ K := mem_image_of_mem _ (mem_univ a)
  let k : Fin r := T.symm ⟨-q0 e₁ (y a), a4⟩
  have hk : -q0 e₁ (p k) = -q0 e₁ (y a) := by
   rw [J k]; exact congrArg Subtype.val (T.apply_symm_apply ⟨_, a4⟩)
  have ab : y a = p k := P a _ (by linarith)
  rcases (A a).1 with a3 | a2
  · exact ⟨k.1, by rw [hvk k, ← ab, a3]⟩
  · exact ⟨(k.1 : ZMod (2 * r)) + (r : ZMod (2 * r)), by rw [D.2.2.1, hvk k, ← ab, a2, neg_neg]⟩
 have hocc : ∀ j : ZMod (2 * r), ∃ a : Fin m, u a = v j ∨ u a = -v j := fun j => by
  obtain ⟨k, hk | hk⟩ := hvj j
  · let a := (mem_image.mp (T k).2).choose
    rcases (A a).1 with ha | ha
    · exact ⟨a, Or.inl (by rw [hk, ← ha])⟩
    · exact ⟨a, Or.inr (by rw [hk, ← neg_eq_iff_eq_neg.mp ha.symm])⟩
  · let a := (mem_image.mp (T k).2).choose
    rcases (A a).1 with ha | ha
    · exact ⟨a, Or.inr (by rw [hk, neg_neg, ← ha])⟩
    · exact ⟨a, Or.inl (by rw [hk, show p k = y a from rfl, ha, neg_neg])⟩
 obtain ⟨B, Z, hL⟩ := q1Vb hv E hgu D a8 hcov hocc
 exact ⟨r, B, an, Z, hL⟩
private theorem q1S {m r : ℕ}
 {B : ZMod (2 * r) → Finset (Fin m)} (K : q12 r B) :
 ∃ (r' : ℕ) (B' : ZMod (2 * r') → Finset (Fin m)), r' ≤ r ∧ IsStandardGaleDiagram r' B' ∧ q1 r' B' =
  q1 r B := by
 induction r using Nat.strong_induction_on with
 | h r ih =>
  by_cases a5 : ∀ j : ZMod (2*r), (B j).Nonempty ∨ (B (j+1)).Nonempty
  · exact ⟨r,B,le_rfl,q1J.mpr ⟨K,a5⟩,rfl⟩
  · have ⟨j₀,hj₀⟩ : ∃ j : ZMod (2*r), B j = ∅ ∧ B (j+1) = ∅ := by
     by_contra h; exact a5 fun j => by
      by_cases h0 : (B j).Nonempty
      · exact Or.inl h0
      · refine Or.inr (nonempty_iff_ne_empty.mpr fun h1 => h ⟨j,not_nonempty_iff_eq_empty.mp h0,h1⟩)
    have an : 4 ≤ r := by
     have := K.1; by_contra ao; rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
     · have := K.2.2.2.2 j₀; simp [show Ico 1 2 = {1} from rfl,hj₀.2] at this
     · have h5 := K.2.2.2.2 (j₀ - 1)
       rw [show Ico 1 3 = {1,2} from rfl,sum_pair (by omega),Nat.cast_one, cast_ofNat, show j₀ - 1+1
        = j₀ by ring,
        show j₀ - 1+2 = j₀ + 1 by ring, hj₀.1, hj₀.2] at h5
       simp at h5
    let q := r-1; have hq : r = q+1 := by omega
    have T : 0 < 2*r := by omega
    have H : 0 < 2*q := by omega
    let D : ℕ → Finset (Fin m) := fun k => B (j₀ + (k : ZMod (2*r)))
    have U : D 0 = ∅ := by simpa [D] using hj₀.1
    have Z : D 1 = ∅ := by simpa [D] using hj₀.2
    have N : ∀ k, D (k % (2*r)) = D k := fun k => by simp [D,natCast_mod]
    have M : ∀ k, D (k+2*r) = D k := fun k => by
     rw [← N (k+2*r),add_mod_right,N]
    let f : ℕ → Finset (Fin m) := fun k => if k = 0 then ∅ else if k < q then D (k+1)
     else if k = q then D r ∪ D (r+1) else D (k+2)
    let B' : ZMod (2 * q) → Finset (Fin m) := fun j => f j.val
    let o : ℕ → ℕ := fun k => if k = 0 then 0 else if k < q then k+1 else k+2
    have a6 : ∀ (C : Finset (Fin m)) (k : ℕ), k < 2*q → ∑ t ∈ Ico 1 q, (C ∩ B' (k+t : ℕ)).card = ∑ t
     ∈ Ico 1 r, (C ∩ D (o k+t)).card := fun C k X => by
     have af : Disjoint (C ∩ D r) (C ∩ D (r+1)) := disjoint_left.mpr fun x a b => disjoint_left.mp
      (K.2.1 _ _ fun h => absurd (q3 (by omega : r < 2*r) (by omega : r+1 < 2*r) (by
      linear_combination h)) (by omega))
       (mem_inter.mp a).2 (mem_inter.mp b).2
     have P : ∀ u < 2*q, (C ∩ B' (u : ZMod (2*q))).card = if u = 0 then 0 else if u < q then (C ∩ D
      (u+1)).card
      else if u = q then (C ∩ D r).card+(C ∩ D (r+1)).card
      else (C ∩ D (u+2)).card := fun u J => by
      simp only [B',val_natCast,mod_eq_of_lt J,f]
      split_ifs <;> simp [inter_union_distrib_left,card_union_of_disjoint af]
     have aa : ∀ a b, a ≤ b → ∀ g : ℕ → ℕ, ∑ t ∈ Ico a b, g t = ∑ i ∈ range (b-a), g (a+i) := fun a
      b ap g => sum_bij (fun t _ => t-a) (fun t Y => mem_range.mpr (by have := mem_Ico.mp Y; omega))
       (fun t₁ h1 t₂ h2 e => by have := mem_Ico.mp h1; have := mem_Ico.mp h2; omega)
       (fun i V => ⟨a+i,mem_Ico.mpr ⟨by omega,
        by have := mem_range.mp V; omega⟩, by omega⟩)
       (fun t Y => by rw [show a+(t-a) = t by have := mem_Ico.mp Y; omega])
     have Q : ∀ (n p : ℕ) (g : ℕ → ℕ), p < n → ∑ i ∈ range n, g i = (∑ i ∈ range p,g i)+g p + ∑ i ∈
      range (n-1-p), g (p+1+i) := fun n p g hp => by
      have e1 : n = (p+1)+(n-1-p) := by omega
      conv_lhs => rw [e1]
      rw [sum_range_add,sum_range_succ]
     rw [aa 1 q (by omega),aa 1 r (by omega),show q-1 = q-1 from rfl,(show r-1 = q by omega)]
     by_cases S : k = 0
     · subst S; simp only [o,↓reduceIte,zero_add]
       rw [Q q 0 _ (by omega),sum_range_zero,zero_add,Z,inter_empty,card_empty, zero_add, (show
        q-1-0 = q-1 by omega)]
       exact sum_congr rfl fun i V => by
        have := mem_range.mp V; rw [P (1+i) (by omega),if_neg (by omega),if_pos (by omega)]
        congr 3; omega
     · by_cases a0 : k < q
       · simp only [o,S,a0,↓reduceIte]
         rw [Q (q-1) (q-1-k) _ (by omega),Q q (q-1-k) _ (by omega),Q (q-1-(q-1-k)) 0 _ (by omega),
          sum_range_zero, zero_add]
         have m1 : (C ∩ B' ((k+(1+(q-1-k)) : ℕ) : ZMod (2*q))).card = (C ∩ D r).card+(C ∩ D
          (r+1)).card := by
          rw [(show k+(1+(q-1-k)) = q by omega),P q (by omega)]
          simp [(show q ≠ 0 by omega)]
         rw [m1,(show k+1+(1+(q-1-k)) = r by omega),(show k+1+(1+(q-1-k+1+0)) = r+1 by omega)]
         have s1 : ∑ i ∈ range (q-1-k), (C ∩ B' ((k+(1+i) : ℕ) : ZMod (2*q))).card = ∑ i ∈ range
          (q-1-k), (C ∩ D (k+1+(1+i))).card := sum_congr rfl fun i V => by
           have := mem_range.mp V
           rw [P _ (by omega),if_neg (by omega),if_pos (by omega)]; congr 3; omega
         have s2 : ∑ i ∈ range (q-1-1-(q-1-k)), (C ∩ B' ((k+(1+(q-1-k+1+i)) : ℕ) : ZMod (2*q))).card
          = ∑ i ∈ range (q-1-(q-1-k)-1-0), (C ∩ D (k+1+(1+(q-1-k+1+(0+1+i))))).card := by
          rw [(show q-1-(q-1-k)-1-0 = q-1-1-(q-1-k) by omega)]
          exact sum_congr rfl fun i V => by
           have := mem_range.mp V
           rw [P _ (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]; congr 3; omega
         rw [s1,s2]; omega
       · by_cases a7 : k = q
         · simp only [o,a7,(show q ≠ 0 by omega),lt_irrefl,↓reduceIte]
           rw [Q q (q-1) _ (by omega),(show q-1-(q-1) = 0 by omega),sum_range_zero, add_zero, (show
            q+2+(1+(q-1)) = 0+2*r by omega),M, U, inter_empty, card_empty, add_zero]
           exact sum_congr rfl fun i V => by
            have := mem_range.mp V
            rw [P _ (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
            congr 3; omega
         · simp only [o,S,a0,↓reduceIte]
           rw [Q (q-1) (2*q-1-k) _ (by omega),Q q (2*q-1-k) _ (by omega),Q (q-1-(2*q-1-k)) 0 _ (by
            omega), sum_range_zero, zero_add]
           have m0 : (C ∩ B' ((k+(1+(2*q-1-k)) : ℕ) : ZMod (2*q))).card = 0 := by
            rw [(show k+(1+(2*q-1-k)) = 2*q by omega),natCast_self,← Nat.cast_zero, P 0 H, if_pos
             rfl]
           rw [m0,(show k+2+(1+(2*q-1-k)) = 0+2*r by omega),M,U,(show k+2+(1+(2*q-1-k+1+0)) = 1+2*r
            by omega), M, Z,inter_empty, card_empty]
           have s1 : ∑ i ∈ range (2*q-1-k), (C ∩ B' ((k+(1+i) : ℕ) : ZMod (2*q))).card = ∑ i ∈ range
            (2*q-1-k), (C ∩ D (k+2+(1+i))).card := sum_congr rfl fun i V => by
             have := mem_range.mp V
             rw [P _ (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
             congr 3; omega
           have s2 : ∑ i ∈ range (q-1-1-(2*q-1-k)), (C ∩ B' ((k+(1+(2*q-1-k+1+i)) : ℕ) : ZMod
            (2*q))).card = ∑ i ∈ range (q-1-(2*q-1-k)-1-0), (C ∩ D
            (k+2+(1+(2*q-1-k+1+(0+1+i))))).card := by
            rw [(show q-1-(2*q-1-k)-1-0 = q-1-1-(2*q-1-k) by omega)]
            exact sum_congr rfl fun i V => by
             have := mem_range.mp V
             rw [(show k+(1+(2*q-1-k+1+i)) = (1+i)+2*q by omega),Nat.cast_add, natCast_self,
              add_zero, P (1+i) (by omega),if_neg (by omega), if_pos (by omega),(show
              k+2+(1+(2*q-1-k+1+(0+1+i))) = (i+2)+2*r by omega),M]; congr 3; omega
           rw [s1,s2]; omega
    have a8 : ∀ a b, a < 2*r → b < 2*r → a ≠ b → Disjoint (D a) (D b) := fun a b ha hb h => K.2.1 _
     _ fun e => h (q3 ha hb (by linear_combination e))
    have a9 : q12 q B' := ⟨by omega,fun j₁ j₂ y => by
     have l1 := qa H j₁; have l2 := qa H j₂; have hv : j₁.val ≠ j₂.val := fun h => y (by
      rw [← q4 H j₁,← q4 H j₂,h])
     simp only [B',f]
     split_ifs <;> try simp
      only [disjoint_empty_left,disjoint_empty_right,disjoint_union_left,disjoint_union_right]
     all_goals first | omega | trivial | exact a8 _ _ (by omega) (by omega) (by omega) |
      exact ⟨a8 _ _ (by omega) (by omega) (by omega), a8 _ _ (by omega) (by omega) (by omega)⟩,
     fun a => by
      obtain ⟨j,hj⟩ := K.2.2.1 a; let d := (j-j₀).val; have aq := qa T (j-j₀)
      have ha : a ∈ D d := by simpa [D,d,q4 T] using hj
      have ar : 2 ≤ d := by
       by_contra h; rcases (show d = 0 ∨ d = 1 by omega) with e | e <;> simp [e,U,Z] at ha
      let u := if d ≤ r then d-1 else d-2; refine ⟨(u : ZMod (2*q)),?_⟩
      have ag : u < 2*q := by dsimp only [u]; split_ifs <;> omega
      simp only [B',val_natCast,mod_eq_of_lt ag,f,u]; by_cases h1 : d < r
      · simp [(show d ≤ r by omega),(show d-1 ≠ 0 by omega),(show d-1 < q by omega),(show d-1+1 = d
         by omega), ha]
      · by_cases h2 : d = r
        · rw [h2] at ha ⊢; simp only [le_rfl,↓reduceIte,(show r-1 = q from rfl),(show q ≠ 0 by
           omega),lt_irrefl,mem_union,ha,true_or]
        · by_cases h3 : d = r+1
          · rw [h3] at ha ⊢; simp only [(show ¬ r+1 ≤ r by omega),↓reduceIte,(show r+1-2 = q by
             omega),(show q ≠ 0 by omega),lt_irrefl,mem_union,ha,or_true]
          · simp [(show ¬ d ≤ r by omega),(show d-2 ≠ 0 by omega),(show ¬ d-2 < q by omega),(show
             d-2 ≠ q by omega), (show d-2+2 = d by omega), ha],
     fun j => by
      let k := j.val; have X := qa H j; have ah : j = ↑k := (q4 H j).symm
      have a1 : ∀ u < 2*r, (D u).Nonempty ∨ (D ((u+r) % (2*r))).Nonempty := fun u _ => by
       have h' := K.2.2.2.1 (j₀ + ↑u); rw [show j₀ + (u : ZMod (2*r))+↑r = j₀ + ↑(u+r) by
        push_cast; ring] at h'; rwa [N (u+r)]
      rw [ah,← Nat.cast_add]; by_cases h0 : k = 0
      · rw [h0]; right; simp only [B',zero_add,val_natCast,mod_eq_of_lt (by omega : q < 2*q), f,
         (show q ≠ 0 by omega), lt_irrefl,↓reduceIte, union_nonempty]
        exact Or.inl (by
         have := (a1 0 T).resolve_left (by simp [U]); rwa [zero_add,mod_eq_of_lt (by
         omega : r < 2*r)] at this)
      · by_cases h1 : k < q
        · simpa only [B',val_natCast,mod_eq_of_lt (show k < 2*q from X),mod_eq_of_lt (by
           omega : k+q < 2*q), f, h0, h1,(show k+q ≠ 0 by omega), (show ¬ k+q < q by omega), (show
           k+q ≠ q by omega),↓reduceIte, mod_eq_of_lt (by omega : k+1+r < 2*r),(show k+q+2 = k+1+r
           by omega)] using a1 (k+1) (by omega)
        · by_cases h2 : k = q
          · rw [h2]; left; simp only [B',val_natCast,mod_eq_of_lt (by omega : q < 2*q),f,(show q ≠ 0
             by omega),lt_irrefl, ↓reduceIte, union_nonempty]
            exact Or.inl (by
             have := (a1 0 T).resolve_left (by simp [U]); rwa [zero_add,mod_eq_of_lt (by
             omega : r < 2*r)] at this)
          · have := a1 (k+2) (by omega); rw [show (k+2+r) % (2*r) = k-q+1 by
             rw [(show k+2+r = (k-q+1)+1*(2*r) by omega),add_mul_mod_self_right, mod_eq_of_lt (by
              omega)]] at this
            rw [show ((k+q : ℕ) : ZMod (2*q)) = ↑(k-q) by
             rw [(show k+q = (k-q)+2*q by omega),Nat.cast_add,natCast_self, add_zero]]
            simp only [B',val_natCast,mod_eq_of_lt (show k < 2*q from X),mod_eq_of_lt (by
             omega : k-q < 2*q),f,h0,h1,h2,(show k-q ≠ 0 by omega),(show k-q < q by
             omega),↓reduceIte]
            exact this,
     fun j => by
      have X := qa H j; have hs := a6 univ j.val X
      simp only [univ_inter,Nat.cast_add,q4 H,D,← add_assoc] at hs
      exact (K.2.2.2.2 (j₀ + ↑(o j.val))).trans hs.symm.le⟩
    have ab : q1 q B' = q1 r B := by
     have a2 : ∀ (C : Finset (Fin m)) (k : ℕ), k < 2*q → (qt q B' C ↑k ↔ 0 < ∑ t ∈ Ico 1 r,(C ∩ D (o
      k+t)).card) := fun C k X => by
       rw [← a6 C k X,sum_pos_iff]
       exact ⟨fun ⟨t,Y,h⟩ => ⟨t,Y,by rw [Nat.cast_add]; exact Finset.card_pos.mpr h⟩, fun ⟨t,Y,h⟩ =>
        ⟨t,Y,by rw [← Nat.cast_add]; exact Finset.card_pos.mp h⟩⟩
     have a3 : ∀ (C : Finset (Fin m)) (s : ℕ), (qt r B C (j₀ + ↑s) ↔ 0 < ∑ t ∈ Ico 1 r,(C ∩ D
      (s+t)).card) := fun C s => by
       rw [sum_pos_iff]
       exact ⟨fun ⟨t,Y,h⟩ => ⟨t,Y,Finset.card_pos.mpr (by simpa [D,add_assoc] using h)⟩, fun ⟨t,Y,h⟩
        => ⟨t,Y,Finset.card_pos.mp (by simpa [D,add_assoc] using h)⟩⟩
     ext F; change (F = univ ∨ q0b q B' Fᶜ) ↔ F = univ ∨ q0b r B Fᶜ; by_cases hF : F = univ
     · simp [hF]
     · simp only [hF,false_or,q0b,qq hF,true_and]; let C := Fᶜ
       have E : ∀ s, (0 < ∑ t ∈ Ico 1 r,(C ∩ D (s+t)).card) ↔ ∃ t ∈ Ico 1 r, (C ∩ D (s+t)).Nonempty
        := fun s => by
        simp [sum_pos_iff,Finset.card_pos]
       have W : ∀ u, (C ∩ D u).Nonempty → u % (2*r) ≠ 0 ∧ u % (2*r) ≠ 1 := fun u h => by
        rw [← N u] at h; exact ⟨fun e => by simp [e,U] at h,fun e => by simp [e,Z] at h⟩
       refine ⟨fun h' j => ?_,fun h j => ?_⟩
       · let s := (j-j₀).val; have as := qa T (j-j₀)
         have hj : j = j₀ + ↑s := by dsimp [s]; rw [q4 T]; ring
         rw [hj,a3 C s,show j₀ + (s : ZMod (2*r))+↑r = j₀ + ↑(s+r) by push_cast; ring,
          a3 C (s+r), E, E]
         have G : ∀ k < 2*q, (∃ t ∈ Ico 1 r,(C ∩ D (o k+t)).Nonempty) → ∃ t ∈ Ico 1 r, (C ∩ D (o
          ((k+q) % (2*q))+t)).Nonempty := fun k X hx => by
           have := h' (k : ZMod (2*q)) ((a2 C k X).mpr ((E _).mpr hx))
           rw [← Nat.cast_add,← natCast_mod,a2 C _ (mod_lt _ H),E] at this; exact this
         rintro ⟨t,O,y⟩; have ⟨ht1,htr⟩ := mem_Ico.mp O; by_cases ai : s = 0
         · rw [ai] at y ⊢; obtain ⟨u,A,J⟩ := G 0 H ⟨t,O,y⟩; have ⟨l,u'⟩ := mem_Ico.mp A
           simp only [zero_add,mod_eq_of_lt (by omega : q < 2*q),o,(show q ≠ 0 by
            omega),lt_irrefl,↓reduceIte] at J
           have : u ≠ r-1 := fun e => (W _ J).1 (by rw [(show q+2+u = 2*r by omega),mod_self])
           exact ⟨u+1,mem_Ico.mpr ⟨by omega,by omega⟩,by rwa [(show 0+r+(u+1) = q+2+u by omega)]⟩
         · by_cases aj : s = 1
           · rw [aj] at y ⊢; by_cases ak : t = r-1
             · obtain ⟨u,A,J⟩ := G 1 (by omega) ⟨r-2,mem_Ico.mpr ⟨by omega,
                by omega⟩, by simpa [o,(show (1 : ℕ) < q by omega),
                 (show 1+1+(r-2) = 1+t by omega)] using y⟩
               have ⟨l,u'⟩ := mem_Ico.mp A; rw [mod_eq_of_lt (by omega : 1+q < 2*q)] at J
               simp only [o,(show 1+q ≠ 0 by omega),(show ¬ 1+q < q by omega),↓reduceIte] at J
               have : u ≠ r-1 := fun e => (W _ J).2 (by
                rw [(show 1+q+2+u = 1+1*(2*r) by omega),add_mul_mod_self_right, mod_eq_of_lt (by
                 omega : 1 < 2*r)])
               exact ⟨u+1,mem_Ico.mpr ⟨by omega,by omega⟩, by
                rwa [(show 1+r+(u+1) = 1+q+2+u by omega)]⟩
             · obtain ⟨u,A,J⟩ := G 0 H ⟨t+1,mem_Ico.mpr ⟨by omega,by omega⟩, by
                simpa [o,add_comm] using y⟩
               exact ⟨u,A,by
                simpa [mod_eq_of_lt (by omega : q < 2*q),o,(show q ≠ 0 by omega),(show 1+r = q+2 by
                omega)] using J⟩
           · by_cases am : s < r
             · obtain ⟨u,A,J⟩ := G (s-1) (by omega) ⟨t,O, by
                simpa [o,(show s-1 ≠ 0 by omega),(show s-1 < q by omega),
                 (show s-1+1 = s by omega)] using y⟩
               refine ⟨u,A,?_⟩; rw [mod_eq_of_lt (by omega : s-1+q < 2*q)] at J
               simp only [o,(show s-1+q ≠ 0 by omega),(show ¬ s-1+q < q by omega),↓reduceIte] at J
               rwa [(show s+r = s-1+q+2 by omega)]
             · by_cases al : s = r
               · rw [al] at y ⊢; by_cases ac : t = 1
                 · rw [ac] at y; obtain ⟨u,A,J⟩ := G (q-1) (by omega) ⟨2, mem_Ico.mpr ⟨by
                    omega,by omega⟩, by simpa [o,
                     (show q-1 ≠ 0 by omega), (show q-1 < q by omega),
                     (show q-1+1+2 = r+1 by omega)] using y⟩
                   have ⟨l,u'⟩ := mem_Ico.mp A
                   simp only [mod_eq_of_lt (by omega : q-1+q < 2*q),o,(show q-1+q ≠ 0 by omega),
                    (show ¬ q-1+q < q by omega), ↓reduceIte] at J
                   have : 2 ≤ u := by
                    by_contra hc; exact (W _ J).1 (by
                     rw [(show q-1+q+2+u = 2*r by omega),mod_self])
                   exact ⟨u-1,mem_Ico.mpr ⟨by omega,by omega⟩, by
                    rwa [(show r+r+(u-1) = q-1+q+2+u by omega)]⟩
                 · obtain ⟨u,A,J⟩ := G q (by omega) ⟨t-1, mem_Ico.mpr ⟨by omega,by omega⟩, by
                    simpa [o,
                     (show q ≠ 0 by omega), (show q+2+(t-1) = r+t by omega)] using y⟩
                   rw [show (q+q) % (2*q) = 0 by rw [← two_mul,mod_self]] at J
                   exact ⟨u,A,by rw [(show r+r+u = u+2*r by omega),M]; simpa [o] using J⟩
               · by_cases ad : s = r+1
                 · rw [ad] at y ⊢; obtain ⟨u,A,J⟩ := G q (by omega) ⟨t,O, by
                    simpa [o,(show q ≠ 0 by omega),(show q+2 = r+1 by omega)] using y⟩
                   have ⟨l,u'⟩ := mem_Ico.mp A
                   rw [show (q+q) % (2*q) = 0 by rw [← two_mul,mod_self]] at J
                   simp only [o,↓reduceIte,zero_add] at J; have : 2 ≤ u := by
                    by_contra hc; exact (W u J).2 (by
                     rw [(show u = 1 by omega),mod_eq_of_lt (by omega : 1 < 2*r)])
                   exact ⟨u-1,mem_Ico.mpr ⟨by omega,by omega⟩,by
                    rwa [(show r+1+r+(u-1) = u+2*r by omega),M]⟩
                 · obtain ⟨u,A,J⟩ := G (s-2) (by omega) ⟨t,O, by
                    simpa [o,(show s-2 ≠ 0 by omega),(show ¬ s-2 < q by omega),
                     (show s-2+2 = s by omega)] using y⟩
                   have he : (s-2+q) % (2*q) = s-2-q := by
                    rw [(show s-2+q = (s-2-q)+1*(2*q) by omega),add_mul_mod_self_right, mod_eq_of_lt
                     (by omega)]
                   rw [he] at J; simp only [o,(show s-2-q ≠ 0 by omega),(show s-2-q < q by omega),
                    ↓reduceIte] at J
                   exact ⟨u,A,by rwa [(show s+r+u = (s-2-q+1+u)+2*r by omega),M]⟩
       · let k := j.val; have X := qa H j
         rw [show j = ↑k from (q4 H j).symm,a2 C k X,← Nat.cast_add,← natCast_mod,a2 C ((k+q) %
          (2*q)) (mod_lt _ H), E, E]
         have a4 : ∀ s, (∃ t ∈ Ico 1 r,(C ∩ D (s+t)).Nonempty) → ∃ t ∈ Ico 1 r, (C ∩ D
          (s+r+t)).Nonempty := fun s hx => by
          have := h (j₀ + (s : ZMod (2*r))) ((a3 C s).mpr ((E s).mpr hx))
          rwa [show j₀ + (s : ZMod (2*r))+↑r = j₀ + ↑(s+r) by push_cast; ring,
           a3 C (s+r), E (s+r)] at this
         rintro ⟨t,O,y⟩; have ⟨ht1,htr⟩ := mem_Ico.mp O; by_cases S : k = 0
         · rw [show k = 0 from S] at y ⊢; simp only [o,↓reduceIte,zero_add,mod_eq_of_lt (by
            omega : q < 2*q),(show q ≠ 0 by omega),lt_irrefl] at y ⊢
           have : 2 ≤ t := by
            by_contra hc; exact (W t y).2 (by
            rw [(show t = 1 by omega),mod_eq_of_lt (by omega : 1 < 2*r)])
           simpa [(show q+2 = 1+r by omega)] using a4 1
            ⟨t-1,mem_Ico.mpr ⟨by omega,by omega⟩, by rwa [(show 1+(t-1) = t by omega)]⟩
         · by_cases a0 : k < q
           · obtain ⟨u,A,J⟩ := a4 (k+1) ⟨t,O,by simpa only [o,S,a0,↓reduceIte] using y⟩
             rw [mod_eq_of_lt (by omega : k+q < 2*q)]
             simp only [o,(show k+q ≠ 0 by omega),(show ¬ k+q < q by omega),↓reduceIte]
             exact ⟨u,A,by rwa [(show k+q+2 = k+1+r by omega)]⟩
           · by_cases a7 : k = q
             · rw [show k = q from a7] at y ⊢; rw [show (q+q) % (2*q) = 0 by
                rw [← two_mul,mod_self]]
               simp only [o,(show q ≠ 0 by omega),lt_irrefl,↓reduceIte,zero_add] at y ⊢
               have : t ≠ r-1 := fun e => (W _ y).1 (by rw [(show q+2+t = 2*r by omega),mod_self])
               obtain ⟨u,A,J⟩ := a4 r ⟨t+1,mem_Ico.mpr ⟨by omega,by omega⟩, by
                rwa [(show r+(t+1) = q+2+t by omega)]⟩
               exact ⟨u,A,by rwa [(show r+r+u = u+2*r by omega),M] at J⟩
             · obtain ⟨u,A,J⟩ := a4 (k+2) ⟨t,O, by simpa [o,S,(show ¬ k < q by omega)] using y⟩
               rw [show (k+q) % (2*q) = k-q by
                rw [(show k+q = (k-q)+1*(2*q) by omega),add_mul_mod_self_right,mod_eq_of_lt (by
                 omega)]]
               simp only [o,(show k-q ≠ 0 by omega),(show k-q < q by omega),↓reduceIte]
               exact ⟨u,A,by rwa [(show k+2+r+u = (k-q+1+u)+2*r by omega),M] at J⟩
    obtain ⟨r',B',au,ae,hL'⟩ := ih q (by omega) a9; exact ⟨r',B',by omega,ae,hL'.trans ab⟩
private theorem q0e {m : ℕ} (D : 5 ≤ m) :
 labelledPolytopeTypesWithApexCount m (m - 3) 0 = {L : Set (Finset (Fin m)) | ∃ r ∈ Icc 2 m, ∃ B :
  ZMod (2 * r) → Finset (Fin m),
    IsStandardGaleDiagram r B ∧ L = q1 r B} := by
 ext L; constructor
 · rintro ⟨⟨x,j,rfl⟩,i⟩; obtain ⟨g,p⟩ := qs j.1 (by omega : 2 = m-(m-3+1))
   have E := qQ j p; have y : ∀ a : Fin m, g a ≠ 0 := fun a F => by
    have A := (qf p a).mpr F; rw [Set.ncard_eq_zero] at i; simp [i] at A
   obtain ⟨r₀,B₀,hr₀,hpre₀,hL₀⟩ := q1V D E y; obtain ⟨r,B,hrr₀,e,o⟩ := q1S hpre₀
   exact ⟨r,mem_Icc.mpr ⟨e.1,hrr₀.trans hr₀⟩,B,e, (qE p).trans (hL₀.trans o.symm)⟩
 · rintro ⟨r,_,B,e,rfl⟩; obtain ⟨x,j,i,o,_⟩ := q0U D e; exact ⟨⟨x,j,o⟩,o ▸ i⟩
private def q19 {m : ℕ} (L : Set (Finset (Fin m))) (a b : Fin m) : Prop := a ≠ b ∧ ({a,b} : Finset
 (Fin m))ᶜ ∈ L
private def q1h {m : ℕ} (L : Set (Finset (Fin m))) (a b c : Fin m) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
 ¬ q19 L a b ∧ ¬ q19 L a c ∧ ¬ q19 L b c ∧ ({a,b,c} : Finset (Fin m))ᶜ ∈ L
private def qT {m : ℕ} (L : Set (Finset (Fin m))) (a b : Fin m) : Prop := (∀ x : Fin m,q19 L a x ↔
 q19 L b x) ∧ (∀ x y : Fin m,q1h L a x y ↔ q1h L b x y)
private def q24 (r t₁ t₂ : ℕ) : Prop := 1 ≤ t₁ ∧ t₁ < r ∧ 1 ≤ t₂ ∧ t₂ < r ∧ r < t₁ + t₂ ∧ t₁ + t₂ <
 2*r
private theorem q8 {m r : ℕ} (hm : 5 ≤ m)
 {B : ZMod (2 * r) → Finset (Fin m)} (y : IsStandardGaleDiagram r B) (a b : Fin m) :
 q19 (q1 r B) a b ↔ ∃ j : ZMod (2 * r), a ∈ B j ∧ b ∈ B (j + (r : ZMod (2 * r))) := by
 have G := y.1; have M : 0 < 2*r := by omega
 have H : ({a,b} : Finset (Fin m))ᶜ ≠ univ := fun hu => (mem_compl.mp (hu ▸ mem_univ a)) (by simp)
 have p : q0b r B {a, b} ↔ q03 (fun i => q9 r (y.2.2.1 i).choose) {a, b} :=
(q0u G y.2.1 y.2.2.1 (q0T G) {a,b}).symm
 have e : ∀ (i : Fin m) (j : ZMod (2*r)), i ∈ B j → (y.2.2.1 i).choose = j := fun i j S => by
   by_contra T; exact disjoint_left.mp (y.2.1 _ _ T) (y.2.2.1 i).choose_spec S
 have _ := hm; unfold q19 q1
 change (a ≠ b ∧ (({a,b} : Finset (Fin m))ᶜ = univ ∨ q0b r B ({a,b})ᶜᶜ)) ↔ _
 rw [compl_compl,or_iff_right H,p]; have J := q0T G; constructor
 · rintro ⟨D,_,lam,E,A⟩; rw [sum_pair D] at A; let o := (y.2.2.1 a).choose
   let N := (y.2.2.1 b).choose; let t : ℕ := (N-o).val; have ht : t < 2*r := qa M _
   have K : N = o+(t : ZMod (2*r)) := by
    dsimp only [t]; rw [q4 M]; ring
   have a5 : 0 < lam a := E a (by simp); have U : 0 < lam b := E b (by simp)
   have V : sin (Real.pi*(t : ℝ)/(r : ℝ)) = 0 := by
    have h0 : q0 (q6 (q9 r o))
     (lam a • q9 r o+lam b • q9 r N) = 0 := by
     rw [A]; simp [q0]
    rw [qO,q2,q2,qc,mul_zero, zero_add, K, (qi G o t).2] at h0
    exact (_root_.mul_eq_zero.mp h0).resolve_left U.ne'
   have W : t = r := by
    by_contra X; have Y : (0 : ℝ) < r := cast_pos.mpr (by omega); by_cases Z : t = 0
    · have F : q0 (q9 r o)
       (lam a • q9 r o+lam b • q9 r N) = 0 := by
       rw [A]; simp [q0]
      rw [K,Z,Nat.cast_zero,add_zero,qO,q2,q2] at F; have a0 : q0 (q9 r o) (q9 r o) = 1 := by
       simpa [cos_zero] using (qi G o 0).1
      rw [a0] at F; linarith
    · by_cases a1 : t < r
      · have a2 : 0 < sin (Real.pi*(t : ℝ)/(r : ℝ)) := by
         rw [← (qi G o t).2]; exact J.2.2.2 o t (by omega) a1
        linarith
      · have a2 : sin (Real.pi*(t : ℝ)/(r : ℝ)) < 0 := by
         have Q : Real.pi*(t : ℝ)/(r : ℝ) = Real.pi+Real.pi*((t-r : ℕ) : ℝ)/(r : ℝ) := by
          rw [Nat.cast_sub (by omega : r ≤ t)]; have O := Y.ne'; field_simp [O]; ring
         rw [Q,add_comm Real.pi,sin_add_pi,← (qi G o (t-r)).2]
         linarith [J.2.2.2 o (t-r) (by omega) (by omega)]
        linarith
   exact ⟨o,(y.2.2.1 a).choose_spec,by
    have a3 : o+(r : ZMod (2*r)) = N := by
     have a4 : (r : ZMod (2*r)) = (t : ZMod (2*r)) := congrArg Nat.cast W.symm; rw [a4,← K]
    exact a3.symm ▸ (y.2.2.1 b).choose_spec⟩
 · rintro ⟨j,Q,hb⟩
   have P : j ≠ j+(r : ZMod (2*r)) := fun h => absurd (qb (by omega) (show (r : ZMod (2*r)) = 0 by
    linear_combination -h)) (by omega)
   have D : a ≠ b := fun h => disjoint_left.mp (y.2.1 _ _ P) Q (h ▸ hb)
   refine ⟨D,⟨a,by simp⟩,fun _ => 1,fun _ _ => zero_lt_one,?_⟩
   simp only [sum_pair D,one_smul]; rw [e a j Q,e b _ hb,J.2.2.1,add_neg_cancel]
private theorem qW {m r : ℕ} (hm : 5 ≤ m)
 {B : ZMod (2 * r) → Finset (Fin m)} (V : IsStandardGaleDiagram r B) (a b c : Fin m) :
 q1h (q1 r B) a b c ↔ ∃ (j : ZMod (2 * r)) (t₁ t₂ : ℕ), q24 r t₁ t₂ ∧ a ∈ B j ∧ ((b ∈ B (j + (t₁ :
  ZMod (2 * r))) ∧ c ∈ B (j + ((t₁ + t₂ : ℕ) : ZMod (2 * r)))) ∨ (c ∈ B (j + (t₁ : ZMod (2 * r))) ∧
  b ∈ B (j + ((t₁ + t₂ : ℕ) : ZMod (2 * r))))) := by
 have hr := V.1; have K : 0 < 2*r := by omega
 have e : ∀ (i : Fin m) (j : ZMod (2*r)), i ∈ B j → (V.2.2.1 i).choose = j := fun i j az => by
   by_contra ae; exact disjoint_left.mp (V.2.1 _ _ ae) (V.2.2.1 i).choose_spec az
 have af : ({a,b,c} : Finset (Fin m))ᶜ ≠ univ := fun hu => (mem_compl.mp (hu ▸ mem_univ a)) (by
  simp)
 have A : ∀ {x y : Fin m} {k₁ k₂ : ℕ}, k₁ < 2*r → k₂ < 2*r → k₁ ≠ k₂ → (k₁ + r) % (2*r) ≠ k₂ → ∀ j :
  ZMod (2*r), x ∈ B (j+(k₁ : ZMod (2*r))) → y ∈ B (j+(k₂ : ZMod (2*r))) → x ≠ y ∧ ¬ q19 (q1 r B) x y
  := by
  intro x y k₁ k₂ hk1 hk2 ae hnopp j P hy
  have aA : x ≠ y := fun h => disjoint_left.mp (V.2.1 _ _ fun hj => ae (q3 hk1 hk2 (by
   linear_combination hj))) P (h ▸ hy)
  refine ⟨aA,fun ao => ?_⟩
  rw [q8 hm V] at ao; obtain ⟨j',ag,aB⟩ := ao
  have h1 : j' = j+(k₁ : ZMod (2*r)) := (e x j' ag).symm.trans (e x _ P)
  have h2 : j'+(r : ZMod (2*r)) = j+(k₂ : ZMod (2*r)) := (e y _ aB).symm.trans (e y _ hy)
  have h3 : (((k₁ + r) % (2*r) : ℕ) : ZMod (2*r)) = (k₂ : ZMod (2*r)) := by
   rw [natCast_mod,Nat.cast_add]; linear_combination h2-h1
  exact hnopp (q3 (mod_lt _ K) hk2 h3)
 constructor
 · rintro ⟨a6,a7,ap,W,X,Q,aq⟩; have J : q0b r B {a, b, c} := by
    rcases aq with hu | hp
    · exact absurd hu af
    · simpa using hp
   let j := (V.2.2.1 a).choose; have ha : a ∈ B j := (V.2.2.1 a).choose_spec
   let F : ℕ := ((V.2.2.1 b).choose-j).val; let H : ℕ := ((V.2.2.1 c).choose-j).val
   have a1 : F < 2*r := qa K _; have a2 : H < 2*r := qa K _
   have U : b ∈ B (j+(F : ZMod (2*r))) := by
    have : j+(F : ZMod (2*r)) = (V.2.2.1 b).choose := by
     dsimp only [F]; rw [q4 K]; ring
    rw [this]; exact (V.2.2.1 b).choose_spec
   have S : c ∈ B (j+(H : ZMod (2*r))) := by
    have : j+(H : ZMod (2*r)) = (V.2.2.1 c).choose := by
     dsimp only [H]; rw [q4 K]; ring
    rw [this]; exact (V.2.2.1 c).choose_spec
   have aM : F ≠ r := fun h => W ((q8 hm V a b).mpr ⟨j,ha,by simpa only [h] using U⟩)
   have aN : H ≠ r := fun h => X ((q8 hm V a c).mpr ⟨j,ha,by simpa only [h] using S⟩)
   have aO : F ≠ 0 := fun h => by
    have ar : b ∈ B j := by simpa [h] using U
    rcases eq_or_ne H 0 with h0 | aS
    · have ah : c ∈ B j := by simpa [h0] using S
      obtain ⟨t,G,x,P⟩ := J.2 (j-1) ⟨1,mem_Ico.mpr ⟨le_rfl,hr⟩, a, mem_inter.mpr ⟨by
       simp,by simpa using ha⟩⟩
      obtain ⟨Y,a0⟩ := mem_Ico.mp G; obtain ⟨D,E⟩ := mem_inter.mp P; have ag : x ∈ B j := by
       simp only [mem_insert,mem_singleton] at D; rcases D with rfl | rfl | rfl <;> assumption
      have o := (e x j ag).symm.trans (e x _ E); have as : ((r+t-1 : ℕ) : ZMod (2*r)) = 0 := by
       rw [Nat.cast_sub (by omega : 1 ≤ r+t),Nat.cast_add,Nat.cast_one]; linear_combination -o
      exact absurd (qb (by omega) as) (by omega)
    · by_cases ai : H < r
      · obtain ⟨t,G,x,P⟩ := J.2 j ⟨H,mem_Ico.mpr ⟨by omega,ai⟩, c, mem_inter.mpr ⟨by simp,S⟩⟩
        obtain ⟨Y,a0⟩ := mem_Ico.mp G; obtain ⟨D,E⟩ := mem_inter.mp P; have o := e x _ E
        simp only [mem_insert,mem_singleton] at D; rcases D with M | N | O
        · have : ((r+t : ℕ) : ZMod (2*r)) = 0 := by
           rw [Nat.cast_add]; linear_combination -(e a j ha).symm.trans (M.symm ▸ o)
          exact absurd (qb (by omega) this) (by omega)
        · have : ((r+t : ℕ) : ZMod (2*r)) = 0 := by
           rw [Nat.cast_add]; linear_combination -(e b j ar).symm.trans (N.symm ▸ o)
          exact absurd (qb (by omega) this) (by omega)
        · have aC : ((r+t : ℕ) : ZMod (2*r)) = (H : ZMod (2*r)) := by
           rw [Nat.cast_add]; linear_combination -(e c _ S).symm.trans (O.symm ▸ o)
          exact absurd (q3 (by omega) a2 aC) (by omega)
      · obtain ⟨t,G,x,P⟩ := J.2 (j+(r : ZMod (2*r)))
         ⟨H-r,mem_Ico.mpr ⟨by omega,by omega⟩,c,mem_inter.mpr ⟨by simp,by
          rwa [add_assoc,← Nat.cast_add,show r+(H-r) = H by omega]⟩⟩
        obtain ⟨Y,a0⟩ := mem_Ico.mp G; obtain ⟨D,E⟩ := mem_inter.mp P
        rw [add_assoc j,← Nat.cast_add r r,show r+r = 2*r by omega,
         natCast_self, add_zero] at E
        have o := e x _ E; simp only [mem_insert,mem_singleton] at D; rcases D with M | N | O
        · exact absurd (qb (by omega) (show (t : ZMod (2*r)) = 0 by
           linear_combination -(e a j ha).symm.trans (M.symm ▸ o))) (by omega)
        · exact absurd (qb (by omega) (show (t : ZMod (2*r)) = 0 by
           linear_combination -(e b j ar).symm.trans (N.symm ▸ o))) (by omega)
        · exact absurd (q3 (by omega) a2 (show (t : ZMod (2*r)) = H by
           linear_combination -(e c _ S).symm.trans (O.symm ▸ o))) (by omega)
   have aP : H ≠ 0 := fun h => by
    have ah : c ∈ B j := by simpa [h] using S
    by_cases ai : F < r
    · obtain ⟨t,G,x,P⟩ := J.2 j ⟨F,mem_Ico.mpr ⟨by omega,ai⟩, b, mem_inter.mpr ⟨by simp,U⟩⟩
      obtain ⟨Y,a0⟩ := mem_Ico.mp G; obtain ⟨D,E⟩ := mem_inter.mp P; have o := e x _ E
      simp only [mem_insert,mem_singleton] at D; rcases D with M | N | O
      · have he : j+((r+t : ℕ) : ZMod (2*r)) = j+0 := by
         rw [Nat.cast_add,← add_assoc,← o,M,e a j ha,add_zero]
        exact absurd (qb (by omega) (add_left_cancel he)) (by omega)
      · have he : j+((r+t : ℕ) : ZMod (2*r)) = j+(F : ZMod (2*r)) := by
         rw [Nat.cast_add,← add_assoc,← o,N,e b _ U]
        exact absurd (q3 (by omega) a1 (add_left_cancel he)) (by omega)
      · have he : j+((r+t : ℕ) : ZMod (2*r)) = j+0 := by
         rw [Nat.cast_add,← add_assoc,← o,O,e c j ah,add_zero]
        exact absurd (qb (by omega) (add_left_cancel he)) (by omega)
    · obtain ⟨t,G,x,P⟩ := J.2 (j+(r : ZMod (2*r)))
       ⟨F-r,mem_Ico.mpr ⟨by omega,by omega⟩,b,mem_inter.mpr ⟨by simp,by
        rwa [add_assoc,← Nat.cast_add,show r+(F-r) = F by omega]⟩⟩
      obtain ⟨Y,a0⟩ := mem_Ico.mp G; obtain ⟨D,E⟩ := mem_inter.mp P
      rw [add_assoc j,← Nat.cast_add r r,show r+r = 2*r by omega,
       natCast_self, add_zero] at E
      have o := e x _ E; simp only [mem_insert,mem_singleton] at D; rcases D with M | N | O
      · exact absurd (qb (by omega) (show (t : ZMod (2*r)) = 0 by
         linear_combination -(e a j ha).symm.trans (M.symm ▸ o))) (by omega)
      · exact absurd (q3 (by omega) a1 (show (t : ZMod (2*r)) = F by
         linear_combination -(e b _ U).symm.trans (N.symm ▸ o))) (by omega)
      · exact absurd (qb (by omega) (show (t : ZMod (2*r)) = 0 by
         linear_combination -(e c j ah).symm.trans (O.symm ▸ o))) (by omega)
   have aj : (F < r ∧ r < H) ∨ (H < r ∧ r < F) := by
    by_cases a3 : F < r
    · left; refine ⟨a3,?_⟩; by_contra ak
      obtain ⟨t,G,x,P⟩ := J.2 j ⟨F,mem_Ico.mpr ⟨by omega,a3⟩, b, mem_inter.mpr ⟨by simp,U⟩⟩
      obtain ⟨Y,a0⟩ := mem_Ico.mp G; obtain ⟨D,E⟩ := mem_inter.mp P; have o := e x _ E
      simp only [mem_insert,mem_singleton] at D; rcases D with M | N | O
      · have he : j+((r+t : ℕ) : ZMod (2*r)) = j+0 := by
         rw [Nat.cast_add,← add_assoc,← o,M,e a j ha,add_zero]
        exact absurd (qb (by omega) (add_left_cancel he)) (by omega)
      · have he : j+((r+t : ℕ) : ZMod (2*r)) = j+(F : ZMod (2*r)) := by
         rw [Nat.cast_add,← add_assoc,← o,N,e b _ U]
        exact absurd (q3 (by omega) a1 (add_left_cancel he)) (by omega)
      · have he : j+((r+t : ℕ) : ZMod (2*r)) = j+(H : ZMod (2*r)) := by
         rw [Nat.cast_add,← add_assoc,← o,O,e c _ S]
        exact absurd (q3 (by omega) a2 (add_left_cancel he)) (by omega)
    · right; refine ⟨?_,by omega⟩
      by_contra au
      obtain ⟨t,G,x,P⟩ := J.2 (j+(r : ZMod (2*r)))
       ⟨F-r,mem_Ico.mpr ⟨by omega,by omega⟩,b,mem_inter.mpr ⟨by simp,by
        rwa [add_assoc,← Nat.cast_add,show r+(F-r) = F by omega]⟩⟩
      obtain ⟨Y,a0⟩ := mem_Ico.mp G; obtain ⟨D,E⟩ := mem_inter.mp P
      rw [add_assoc j,← Nat.cast_add r r,show r+r = 2*r by omega,
       natCast_self, add_zero] at E
      have o := e x _ E; simp only [mem_insert,mem_singleton] at D; rcases D with M | N | O
      · exact absurd (qb (by omega) (show (t : ZMod (2*r)) = 0 by
         linear_combination -(e a j ha).symm.trans (M.symm ▸ o))) (by omega)
      · exact absurd (q3 (by omega) a1 (show (t : ZMod (2*r)) = F by
         linear_combination -(e b _ U).symm.trans (N.symm ▸ o))) (by omega)
      · exact absurd (q3 (by omega) a2 (show (t : ZMod (2*r)) = H by
         linear_combination -(e c _ S).symm.trans (O.symm ▸ o))) (by omega)
   have aa : ∀ (p q : ℕ) (x y : Fin m), 1 ≤ p → p < r → r < q → q < 2*r → x ∈ B (j+(p : ZMod (2*r)))
    → y ∈ B (j+(q : ZMod (2*r))) → ({a,x,y} : Finset (Fin m)) = {a, b, c} → ¬ q19 (q1 r B) x y → q-p
    < r := by
    intro p q x y aT aU aV aD P hy Z av
    have ay : q-p ≠ r := fun he => av ((q8 hm V x y).mpr ⟨j+(p : ZMod (2*r)),P,by
     rwa [add_assoc,← Nat.cast_add,show p+r = q by omega]⟩)
    by_contra aW; have aX : r < q-p := by omega
    obtain ⟨t,G,z,hz⟩ := J.2 (j+(p : ZMod (2*r))+(r : ZMod (2*r)))
     ⟨r-p,mem_Ico.mpr ⟨by omega,by omega⟩,a,mem_inter.mpr ⟨by simp,by
      have : j+(p : ZMod (2*r))+(r : ZMod (2*r)) + ((r-p : ℕ) : ZMod (2*r)) = j := by
       rw [show j+(p : ZMod (2*r))+(r : ZMod (2*r)) + ((r-p : ℕ) : ZMod (2*r)) = j+((p+r+(r-p) : ℕ)
        : ZMod (2*r)) by push_cast; ring,
        show p+r+(r-p) = 2*r by omega, natCast_self, add_zero]
      rwa [this]⟩⟩
    obtain ⟨Y,a0⟩ := mem_Ico.mp G; obtain ⟨al,aE⟩ := mem_inter.mp hz; rw [← Z] at al
    have aw : z ∈ B (j+((p+t : ℕ) : ZMod (2*r))) := by
     have : j+(p : ZMod (2*r))+(r : ZMod (2*r))+(r : ZMod (2*r)) + (t : ZMod (2*r)) = j+((p+t : ℕ) :
      ZMod (2*r)) := by
      rw [add_assoc (j+_),← Nat.cast_add r r,show r+r = 2*r by omega,
       natCast_self, add_zero, add_assoc, Nat.cast_add]
     rwa [this] at aE
    have o := e z _ aw; simp only [mem_insert,mem_singleton] at al; rcases al with aF | aG | aH
    · have he : j+((p+t : ℕ) : ZMod (2*r)) = j+0 := by
       rw [← o,aF,e a j ha,add_zero]
      exact absurd (qb (by omega) (add_left_cancel he)) (by omega)
    · exact absurd (q3 (by omega) (by omega) (add_left_cancel (a := j) (((e x _ P).symm.trans
       (aG.symm ▸ o)).symm))) (by omega)
    · exact absurd (q3 (by omega) aD (add_left_cancel (a := j) (((e y _ hy).symm.trans (aH.symm ▸
       o)).symm))) (by omega)
   rcases aj with ⟨a3,au⟩ | ⟨ak,aI⟩
   · have hd := aa F H b c (by omega) a3 au a2 U S rfl Q
     exact ⟨j,F,H-F,⟨by omega,a3,by omega,hd,by omega,by omega⟩,ha, Or.inl ⟨U,by
      rwa [show F+(H-F) = H by omega]⟩⟩
   · have Z : ({a,c,b} : Finset (Fin m)) = {a, b, c} := by ext i; simp; tauto
     have a4 : ¬ q19 (q1 r B) c b := fun h => Q ⟨h.1.symm,by rw [pair_comm]; exact h.2⟩
     have hd := aa H F c b (by omega) ak aI a1 S U Z a4
     exact ⟨j,H,F-H,⟨by omega,ak,by omega,hd,by omega,by omega⟩,ha, Or.inr ⟨S,by
      rwa [show H+(F-H) = F by omega]⟩⟩
 · rintro ⟨j,t₁,t₂,⟨Y,aQ,aY,aR,aZ,a8⟩,ha,a9⟩
   have a5 : a ∈ B (j+((0 : ℕ) : ZMod (2*r))) := by simpa using ha
   have T : ∀ {x y : Fin m}, x ∈ B (j+(t₁ : ZMod (2*r))) → y ∈ B (j+((t₁ + t₂ : ℕ) : ZMod (2*r))) →
    q0b r B {a, x, y} := by
    intro x y P hy; refine ⟨⟨a,by simp⟩,fun j' ⟨u,huI,z,hz⟩ => ?_⟩
    obtain ⟨b0,b1⟩ := mem_Ico.mp huI; let s : ℕ := (j'-j).val; have hs : s < 2*r := qa K _
    have aJ : j' = j+(s : ZMod (2*r)) := by dsimp only [s]; rw [q4 K]; ring
    have am : ∃ k ∈ ({0,t₁,t₁ + t₂} : Finset ℕ), (s+r < k ∧ k < s+2*r) ∨ (s+r < k+2*r ∧ k+2*r <
     s+2*r) := by
     by_cases h0 : s = 0
     · exact ⟨t₁ + t₂,by simp,Or.inl (by omega)⟩
     · by_cases h1 : s < r
       · exact ⟨0,by simp,Or.inr (by omega)⟩
       · by_cases h2 : s < t₁ + r
         · exact ⟨t₁,by simp,Or.inr (by omega)⟩
         · exact ⟨t₁ + t₂,by simp,Or.inr (by omega)⟩
    obtain ⟨k,ax,b2⟩ := am; let w : ℕ := if s+r < k then k-(s+r) else k+2*r-(s+r)
    have aK : w ∈ Ico 1 r := mem_Ico.mpr (by
     dsimp only [w]; split_ifs <;> omega)
    have an : j'+(r : ZMod (2*r))+(w : ZMod (2*r)) = j+(k : ZMod (2*r)) := by
     rw [aJ,add_assoc,add_assoc,← Nat.cast_add r,← Nat.cast_add s]; dsimp only [w]; split_ifs with S
     · rw [show s+(r+(k-(s+r))) = k by omega]
     · rw [show s+(r+(k+2*r-(s+r))) = k+2*r by omega,
        Nat.cast_add, natCast_self, add_zero]
    refine ⟨w,aK,?_⟩; rw [an]; simp only [mem_insert,mem_singleton] at ax
    rcases ax with rfl | rfl | rfl
    · exact ⟨a,mem_inter.mpr ⟨by simp,a5⟩⟩
    · exact ⟨x,mem_inter.mpr ⟨by simp,P⟩⟩
    · exact ⟨y,mem_inter.mpr ⟨by simp,hy⟩⟩
   have ab : (0+r) % (2*r) ≠ t₁ := by rw [Nat.zero_add,mod_eq_of_lt (by omega)]; omega
   have ac : (0+r) % (2*r) ≠ t₁ + t₂ := by
    rw [Nat.zero_add,mod_eq_of_lt (by omega)]; omega
   have ad : (t₁ + r) % (2*r) ≠ t₁ + t₂ := by
    rw [mod_eq_of_lt (by omega)]; omega
   rcases a9 with ⟨U,S⟩ | ⟨S,U⟩
   · obtain ⟨a6,W⟩ := A K (by omega) (by omega) ab j a5 U
     obtain ⟨a7,X⟩ := A K a8 (by omega) ac j a5 S
     obtain ⟨ap,Q⟩ := A (by omega) a8 (by omega) ad j U S
     exact ⟨a6,a7,ap,W,X,Q,Or.inr (by simpa using T U S)⟩
   · obtain ⟨a7,X⟩ := A K (by omega) (by omega) ab j a5 S
     obtain ⟨a6,W⟩ := A K a8 (by omega) ac j a5 U
     obtain ⟨aL,a4⟩ := A (by omega) a8 (by omega) ad j S U
     have Q : ¬ q19 (q1 r B) b c := fun h => a4 ⟨h.1.symm,by rw [pair_comm]; exact h.2⟩
     have Z : ({a,c,b} : Finset (Fin m)) = {a, b, c} := by ext i; simp; tauto
     exact ⟨a6,a7,aL.symm,W,X,Q, Or.inr (by rw [compl_compl,← Z]; exact T S U)⟩
private theorem q5 {m r : ℕ} (G : 5 ≤ m)
 {B : ZMod (2 * r) → Finset (Fin m)} (o : IsStandardGaleDiagram r B) (a b : Fin m) :
 qT (q1 r B) a b ↔ ∃ j : ZMod (2 * r), a ∈ B j ∧ b ∈ B j := by
 have hr := o.1; have N : 0 < 2*r := by omega
 constructor
 · rintro ⟨V,a0⟩; obtain ⟨i,H⟩ := o.2.2.1 a; obtain ⟨j,F⟩ := o.2.2.1 b
   suffices hij : i = j from ⟨i,H,hij ▸ F⟩; by_contra O
   by_cases D : (B (i+(r : ZMod (2*r)))).Nonempty
   · obtain ⟨x,J⟩ := D
     have a1 := (q8 G o b x).mp
      ((V x).mp ((q8 G o a x).mpr ⟨i,H,J⟩))
     obtain ⟨j',hbj',hxj'⟩ := a1; have P : j' = j := by
      by_contra h'; exact disjoint_left.mp (o.2.1 _ _ h') hbj' F
     have Q : j'+(r : ZMod (2*r)) = i+(r : ZMod (2*r)) := by
      by_contra h'; exact disjoint_left.mp (o.2.1 _ _ h') hxj' J
     exact O (by linear_combination -Q+P)
   · by_cases E : (B (j+(r : ZMod (2*r)))).Nonempty
     · obtain ⟨x,J⟩ := E
       obtain ⟨i',hai',hxi'⟩ := (q8 G o a x).mp
        ((V x).mpr ((q8 G o b x).mpr ⟨j,F,J⟩))
       have P : i' = i := by
        by_contra h'; exact disjoint_left.mp (o.2.1 _ _ h') hai' H
       have Q : i'+(r : ZMod (2*r)) = j+(r : ZMod (2*r)) := by
        by_contra h'; exact disjoint_left.mp (o.2.1 _ _ h') hxi' J
       exact O (by linear_combination Q-P)
     · have aa : 3 ≤ r := by
        by_contra hlt3; have W : r = 2 := by omega
        have Z := o.2.2.2.2.2 (i+1); have a2 : Ico 1 r = {1} := by rw [W]; rfl
        rw [a2,sum_singleton,add_assoc] at Z
        have a3 : (1 : ZMod (2*r))+((1 : ℕ) : ZMod (2*r)) = (r : ZMod (2*r)) := by
         rw [W]; norm_num
        rw [a3] at Z; exact D (Finset.card_pos.mp (by omega))
       obtain ⟨x,J⟩ : (B (i+((r-1 : ℕ) : ZMod (2*r)))).Nonempty := (o.2.2.2.2.1 (i+((r-1 : ℕ) : ZMod
        (2*r)))).resolve_right (by
         rwa [add_assoc,← Nat.cast_add_one,show r-1+1 = r by omega])
       obtain ⟨y,hy⟩ : (B (i+((r+1 : ℕ) : ZMod (2*r)))).Nonempty := by
        have h := (o.2.2.2.2.1 (i+(r : ZMod (2*r)))).resolve_left D
        rwa [add_assoc,← Nat.cast_add_one] at h
       have X : q1h (q1 r B) a x y := (qW G o a x y).mpr
         ⟨i,r-1,2,⟨by omega,by omega,by omega,by omega,by omega,by omega⟩, H, Or.inl ⟨J,by
          rwa [show r-1+2 = r+1 by omega]⟩⟩
       obtain ⟨j',t₁,t₂,⟨ht1,ht1r,ht2,ht2r,hs1,hs2⟩,hbj',hxy⟩ := (qW G o b x y).mp ((a0 x y).mp X)
       have Y : j' = j := by
        by_contra h'; exact disjoint_left.mp (o.2.1 _ _ h') hbj' F
       rw [Y] at hxy; let d : ℕ := (j-i).val; have hd : d < 2*r := qa N _
       have A : j = i+(d : ZMod (2*r)) := by dsimp only [d]; rw [q4 N]; ring
       have ab : d ≠ 0 := fun h0 => O (by rw [A,h0]; simp)
       have ac : d ≠ r := fun h => D ⟨b,by rwa [A,h] at F⟩
       have ad : d ≠ 1 := fun h => E ⟨y,by rwa [A,h,add_assoc,← Nat.cast_add,
        show 1+r = r+1 by omega]⟩
       have a4 : d ≠ 2*r-1 := fun h => E ⟨x,by
        have U : j+(r : ZMod (2*r)) = i+((r-1 : ℕ) : ZMod (2*r)) := by
         rw [A,h,add_assoc,← Nat.cast_add,show 2*r-1+r = (r-1)+2*r by omega, Nat.cast_add,
          natCast_self, add_zero]
        rwa [U]⟩
       have e : ∀ {u v : ℕ}, v < 2*r → i+(d : ZMod (2*r))+(u : ZMod (2*r)) = i+(v : ZMod (2*r)) →
        (d+u) % (2*r) = v := fun hv he => q3 (mod_lt _ N) hv (by
         rw [natCast_mod,Nat.cast_add]; linear_combination he)
       have K : ∀ {u v : Fin m} {p q : ZMod (2*r)}, u ∈ B p → u ∈ B q → p = q := fun h1 Z => by
        by_contra h'; exact disjoint_left.mp (o.2.1 _ _ h') h1 Z
       rcases hxy with ⟨a5,a6⟩ | ⟨a7,a8⟩
       · have M := e (by omega) (A ▸ K (v := x) a5 J); have S := e (by omega) (A ▸ K (v := y) a6 hy)
         by_cases a9 : d < r
         · rw [mod_eq_of_lt (by omega : d+t₁ < 2*r)] at M
           rw [mod_eq_of_lt (by omega : d+(t₁ + t₂) < 2*r)] at S; omega
         · have : d+t₁ = (r-1)+2*r := by
            by_cases U : d+t₁ < 2*r
            · rw [mod_eq_of_lt U] at M; omega
            · rw [show d+t₁ = (d+t₁ - 2*r)+2*r by omega,add_mod_right,
               mod_eq_of_lt (by omega)] at M; omega
           have : d+(t₁ + t₂) = (r+1)+2*r := by
            rw [show d+(t₁ + t₂) = (d+(t₁ + t₂)-2*r)+2*r by omega,
             add_mod_right, mod_eq_of_lt (by omega)] at S; omega
           omega
       · have M := e (by omega) (A ▸ K (v := y) a7 hy); have S := e (by omega) (A ▸ K (v := x) a8 J)
         by_cases a9 : d < r
         · have : d+t₁ = r+1 := by
            rw [mod_eq_of_lt (by omega : d+t₁ < 2*r)] at M; exact M
           by_cases U : d+(t₁ + t₂) < 2*r
           · rw [mod_eq_of_lt U] at S; omega
           · rw [show d+(t₁ + t₂) = (d+(t₁ + t₂)-2*r)+2*r by omega,
              add_mod_right, mod_eq_of_lt (by omega)] at S; omega
         · have : d+(t₁ + t₂) = (r-1)+2*r := by
            by_cases U : d+(t₁ + t₂) < 4*r
            · by_cases T : d+(t₁ + t₂) < 2*r
              · rw [mod_eq_of_lt T] at S; omega
              · rw [show d+(t₁ + t₂) = (d+(t₁ + t₂)-2*r)+2*r by omega,
                 add_mod_right, mod_eq_of_lt (by omega)] at S; omega
            · omega
           by_cases T : d+t₁ < 2*r
           · rw [mod_eq_of_lt T] at M; omega
           · rw [show d+t₁ = (d+t₁ - 2*r)+2*r by omega,add_mod_right,
              mod_eq_of_lt (by omega)] at M; omega
 · rintro ⟨j,H,F⟩; refine ⟨fun x => ?_,fun x y => ?_⟩
   · rw [q8 G o,q8 G o]; refine ⟨fun ⟨j',haj',hxj'⟩ => ⟨j,F,?_⟩,fun ⟨j',hbj',hxj'⟩ => ⟨j,H,?_⟩⟩
     · have : j' = j := by by_contra h; exact disjoint_left.mp (o.2.1 _ _ h) haj' H
       rwa [← this]
     · have : j' = j := by by_contra h; exact disjoint_left.mp (o.2.1 _ _ h) hbj' F
       rwa [← this]
   · simp only [qW G o]
     refine ⟨fun ⟨j',t₁,t₂,ht,haj',hxy⟩ => ⟨j,t₁,t₂,ht,F,?_⟩, fun ⟨j',t₁,t₂,ht,hbj',hxy⟩ =>
      ⟨j,t₁,t₂,ht,H,?_⟩⟩
     · have : j' = j := by by_contra h; exact disjoint_left.mp (o.2.1 _ _ h) haj' H
       rwa [← this]
     · have : j' = j := by by_contra h; exact disjoint_left.mp (o.2.1 _ _ h) hbj' F
       rwa [← this]
private theorem q14 {m r : ℕ} (Y : 5 ≤ m)
 {B : ZMod (2 * r) → Finset (Fin m)} (F : IsStandardGaleDiagram r B) :
 let L := q1 r B
 let G : Finset (Finset (Fin m)) := univ.image fun a => @Finset.filter _ (fun b => qT L a b)
  (Classical.decPred _) univ
 let i := @Finset.filter _ (fun X => ∃ a ∈ X,∃ y : Fin m,q19 L a y) (Classical.decPred _) G
 let single := @Finset.filter _ (fun X => ¬ ∃ a ∈ X,∃ y : Fin m,q19 L a y) (Classical.decPred _) G
 2*r = i.card+2*single.card := by
 have hr := F.1; have J : 0 < 2*r := by omega
 intro L G i single; have p : G = ((qD (2*r)).filter fun j => (B j).Nonempty).image B := by
  ext X; simp only [G,mem_image,mem_filter,mem_univ,true_and]; constructor
  · rintro ⟨a,rfl⟩; obtain ⟨j,E⟩ := F.2.2.1 a; refine ⟨j,⟨qx J j,a,E⟩,?_⟩; ext b
    have a0 : b ∈ @Finset.filter _ (qT (q1 r B) a)
     (Classical.decPred _) univ ↔ qT (q1 r B) a b := by
     rw [@mem_filter]; exact and_iff_right (mem_univ b)
    exact (a0.trans ((q5 Y F a b).trans ⟨fun ⟨j',H,K⟩ => by
      have : j' = j := by by_contra h; exact disjoint_left.mp (F.2.1 _ _ h) H E
      rwa [← this],
      fun N => ⟨j,E,N⟩⟩)).symm
  · rintro ⟨j,⟨_,a,E⟩,rfl⟩; refine ⟨a,?_⟩; ext b
    exact (@mem_filter _ _ (Classical.decPred _) univ b).trans
     ((and_iff_right (mem_univ b)).trans ((q5 Y F a b).trans
     ⟨fun ⟨j',H,K⟩ => by
      have : j' = j := by by_contra h; exact disjoint_left.mp (F.2.1 _ _ h) H E
      rwa [← this],
      fun N => ⟨j,E,N⟩⟩))
 have D : Set.InjOn B (((qD (2*r)).filter fun j => (B j).Nonempty) : Set (ZMod (2*r))) := fun j₁ h₁
  j₂ _ heq => by
  obtain ⟨a,Z⟩ := (mem_filter.mp h₁).2
  by_contra hne; exact disjoint_left.mp (F.2.1 _ _ hne) Z (heq ▸ Z)
 have e : ∀ j : ZMod (2*r), (B j).Nonempty → ((∃ a ∈ B j,∃ y : Fin m,q19 L a y) ↔ (B (j+(r : ZMod
  (2*r)))).Nonempty) := by
  intro j ⟨a₀,ha₀⟩; constructor
  · rintro ⟨a,Z,y,a1⟩; obtain ⟨j',haj',hyj'⟩ := (q8 Y F a y).mp a1
    have : j' = j := by by_contra h; exact disjoint_left.mp (F.2.1 _ _ h) haj' Z
    exact ⟨y,this ▸ hyj'⟩
  · rintro ⟨y,hy⟩; exact ⟨a₀,ha₀,y,(q8 Y F a₀ y).mpr ⟨j,ha₀,hy⟩⟩
 let Jp := (qD (2*r)).filter fun j => (B j).Nonempty ∧ (B (j+(r : ZMod (2*r)))).Nonempty
 let Js := (qD (2*r)).filter fun j => (B j).Nonempty ∧ ¬ (B (j+(r : ZMod (2*r)))).Nonempty
 let Je := (qD (2*r)).filter fun j => ¬ (B j).Nonempty; have O : i = Jp.image B := by
  ext X; simp only [i,p,Jp,mem_filter,mem_image]; constructor
  · rintro ⟨⟨j,⟨A,o⟩,rfl⟩,hp⟩; exact ⟨j,⟨A,o,(e j o).mp hp⟩,rfl⟩
  · rintro ⟨j,⟨A,o,P⟩,rfl⟩; exact ⟨⟨j,⟨A,o⟩,rfl⟩,(e j o).mpr P⟩
 have Q : single = Js.image B := by
  ext X; simp only [single,p,Js,mem_filter,mem_image]; constructor
  · rintro ⟨⟨j,⟨A,o⟩,rfl⟩,a2⟩; exact ⟨j,⟨A,o,fun P => a2 ((e j o).mpr P)⟩,rfl⟩
  · rintro ⟨j,⟨A,o,T⟩,rfl⟩; exact ⟨⟨j,⟨A,o⟩,rfl⟩,fun hp => T ((e j o).mp hp)⟩
 have U : i.card = Jp.card := by
  rw [O]; exact Finset.card_image_of_injOn (D.mono fun j M => by
   have ⟨H,K,_⟩ := mem_filter.mp M; exact mem_filter.mpr ⟨H,K⟩)
 have V : single.card = Js.card := by
  rw [Q]; exact Finset.card_image_of_injOn (D.mono fun j M => by
   have ⟨H,K,_⟩ := mem_filter.mp M; exact mem_filter.mpr ⟨H,K⟩)
 have W : ∀ j : ZMod (2*r), j+(r : ZMod (2*r))+(r : ZMod (2*r)) = j := fun j => by
  rw [add_assoc,← Nat.cast_add,show r+r = 2*r by omega,natCast_self,add_zero]
 have a4 : Js.card = Je.card := card_bij (fun j _ => j+(r : ZMod (2*r)))
  (fun j M => mem_filter.mpr ⟨qx J _,(mem_filter.mp M).2.2⟩)
  (fun j₁ _ j₂ _ h => by linear_combination h)
  (fun j M => ⟨j+(r : ZMod (2*r)),mem_filter.mpr ⟨qx J _, (F.2.2.2.1 j).resolve_left (mem_filter.mp
   M).2, by
    rw [W]; exact (mem_filter.mp M).2⟩, W j⟩)
 have S : Jp ∪ (Js ∪ Je) = qD (2*r) := by
  ext j; simp only [Jp,Js,Je,mem_union,mem_filter]; tauto
 have a3 : Jp.card+Js.card+Je.card = 2*r := by
  have hc := congrArg Finset.card S
  rw [q18 J,card_union_of_disjoint (disjoint_left.mpr fun j H K => by
   simp only [Jp,Js,Je,mem_union,mem_filter] at H K; tauto),
   card_union_of_disjoint (disjoint_left.mpr fun j H K => by
    simp only [Js,Je,mem_filter] at H K; tauto)] at hc
  omega
 omega
private theorem qn {m r : ℕ} (P : 2 ≤ r)
 {B₁ B₂ : ZMod (2 * r) → Finset (Fin m)} (N : DihedralGaleEquiv B₁ B₂) :
 q1 r B₁ = q1 r B₂ := by
 have H : 0 < 2*r := by omega
 have p : (r : ZMod (2*r))+(r : ZMod (2*r)) = 0 := by
  rw [← Nat.cast_add,show r+r = 2*r by omega,natCast_self]
 have i : ∀ (B : ZMod (2 * r) → Finset (Fin m)) (s : ZMod (2*r))
  (C : Finset (Fin m)) (j : ZMod (2*r)),
  qt r (fun k => B (s+k)) C j ↔ qt r B C (s+j) := by
  intro B s C j; unfold qt; exact exists_congr fun t => and_congr_right fun _ => by rw [add_assoc]
 have e : ∀ (B : ZMod (2 * r) → Finset (Fin m)) (s : ZMod (2*r))
  (C : Finset (Fin m)) (j : ZMod (2*r)),
  qt r (fun k => B (s-k)) C j ↔ qt r B C (s-j+(r : ZMod (2*r))) := by
  intro B s C j; unfold qt; constructor
  · rintro ⟨t,ht,hn⟩; obtain ⟨J,K⟩ := mem_Ico.mp ht; refine ⟨r-t,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    have M : s-j+(r : ZMod (2*r))+((r-t : ℕ) : ZMod (2*r)) = s-(j+(t : ZMod (2*r))) := by
     have : (r : ZMod (2*r))+((r-t : ℕ) : ZMod (2*r))+(t : ZMod (2*r)) = 0 := by
      rw [add_assoc,← Nat.cast_add (r-t),show r-t+t = r by omega,p]
     linear_combination this
    rwa [M]
  · rintro ⟨t,ht,hn⟩; obtain ⟨J,K⟩ := mem_Ico.mp ht; refine ⟨r-t,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    have M : s-(j+((r-t : ℕ) : ZMod (2*r))) = s-j+(r : ZMod (2*r))+(t : ZMod (2*r)) := by
     have : (r : ZMod (2*r))+((r-t : ℕ) : ZMod (2*r))+(t : ZMod (2*r)) = 0 := by
      rw [add_assoc,← Nat.cast_add (r-t),show r-t+t = r by omega,p]
     linear_combination -this
    dsimp only; rwa [M]
 have _ := H; obtain ⟨s,A,hB₂⟩ := N
 have D : B₂ = fun j => B₁ (if A then s-j else s+j) := funext hB₂; rw [D]; ext F
 refine or_congr_right (and_congr_right fun _ => ?_)
 cases A
 · simp only [Bool.false_eq_true,↓reduceIte]
   refine ⟨fun h j E => (i B₁ s Fᶜ (j+(r : ZMod (2*r)))).mpr ?_,?_⟩
   · rw [← add_assoc]; exact h (s+j) ((i B₁ s Fᶜ j).mp E)
   · intro h j; have y := h (j-s)
     simp only [i,show s+(j-s) = j by ring,
      show s+(j-s+(r : ZMod (2*r))) = j+(r : ZMod (2*r)) by ring] at y
     exact y
 · simp only [↓reduceIte]
   have o : ∀ j : ZMod (2*r), s-(j+(r : ZMod (2*r)))+(r : ZMod (2*r)) = s-j := fun j => by ring
   constructor
   · intro h j E; rw [e,o]; have y := h (s-j+(r : ZMod (2*r))) ((e B₁ s Fᶜ j).mp E)
     rwa [add_assoc,p,add_zero] at y
   · intro h j E; have y := h (s-j+(r : ZMod (2*r)))
     have O : qt r (fun k => B₁ (s-k)) Fᶜ (s-j+(r : ZMod (2*r))) := by
      rw [e,show s-(s-j+(r : ZMod (2*r)))+(r : ZMod (2*r)) = j by ring]
      exact E
     have G := y O; rw [e,o] at G; rwa [show s-(s-j+(r : ZMod (2*r))) = j+(r : ZMod (2*r)) by
      linear_combination -p] at G
private theorem q00 {m r : ℕ}
 {B : ZMod (2 * r) → Finset (Fin m)} (N : IsSimplicialGaleDiagram r B) :
 r % 2 = 1 ∧ 3 ≤ r ∧ ∀ j : ZMod (2 * r), (B (j + 1)).Nonempty ↔ ¬ (B j).Nonempty := by
 obtain ⟨E,F⟩ := N; have Q := E.1
 have e : ∀ j : ZMod (2*r), (B (j+(r : ZMod (2*r)))).Nonempty ↔ ¬ (B j).Nonempty := fun j => ⟨fun o
  p => F j ⟨p,o⟩,fun p => (E.2.2.2.1 j).resolve_left p⟩
 have i : ∀ j : ZMod (2*r), (B (j+1)).Nonempty ↔ ¬ (B j).Nonempty := fun j => by
  refine ⟨fun o G => ?_,fun G => (E.2.2.2.2.1 j).resolve_left G⟩
  have H : ¬ (B (j+(r : ZMod (2*r)))).Nonempty := (e j).not.mpr (not_not.mpr G)
  have y : ¬ (B (j+1+(r : ZMod (2*r)))).Nonempty := (e (j+1)).not.mpr (not_not.mpr o)
  rw [show j+1+(r : ZMod (2*r)) = j+(r : ZMod (2*r))+1 by ring] at y
  exact (E.2.2.2.2.1 (j+(r : ZMod (2*r)))).elim H y
 have A : ∀ k : ℕ, ((B (k : ZMod (2*r))).Nonempty ↔ (if k % 2 = 0 then (B 0).Nonempty else ¬ (B
  0).Nonempty)) := by
  intro k; induction k with
  | zero => simp
  | succ k' ih =>
   rw [Nat.cast_succ,i,ih]; by_cases M : k' % 2 = 0
   · have O : (k'+1) % 2 ≠ 0 := by omega
     simp [M,O]
   · have J : (k'+1) % 2 = 0 := by omega
     simp only [M,J,↓reduceIte,not_not]
 have D : r % 2 = 1 := by
  by_contra P; have K : r % 2 = 0 := by omega
  have o := A r; rw [if_pos K] at o; have p := e 0; rw [zero_add] at p; tauto
 exact ⟨D,by omega,i⟩
private theorem q0N {m r : ℕ} {B₁ B₂ : ZMod (2 * r) → Finset (Fin m)}
 (h : DihedralGaleEquiv B₁ B₂) : DihedralGaleEquiv B₂ B₁ := by
 obtain ⟨s,e,i⟩ := h; cases e
 · exact ⟨-s,false,fun j => by simp [i]⟩
 · exact ⟨s,true,fun j => by simp [i]⟩
private theorem q0f {m r : ℕ} {B₁ B₂ B₃ : ZMod (2 * r) → Finset (Fin m)}
 (e : DihedralGaleEquiv B₁ B₂) (i : DihedralGaleEquiv B₂ B₃) :
 DihedralGaleEquiv B₁ B₃ := by
 obtain ⟨s₁,b₁,h₁⟩ := e; obtain ⟨s₂,b₂,h₂⟩ := i; cases b₁ <;> cases b₂
 · exact ⟨s₁ + s₂,false,fun j => by simp [h₂,h₁,add_assoc]⟩
 · exact ⟨s₁ + s₂,true,fun j => by simp [h₂,h₁]; congr 1; ring⟩
 · exact ⟨s₁ - s₂,true,fun j => by simp [h₂,h₁]; congr 1; ring⟩
 · exact ⟨s₁ - s₂,false,fun j => by simp [h₂,h₁]; congr 1; ring⟩
private theorem qG {m r : ℕ} {B₁ B₂ : ZMod (2 * r) → Finset (Fin m)}
 (hB₁ : IsStandardGaleDiagram r B₁) (H : DihedralGaleEquiv B₁ B₂) :
 IsStandardGaleDiagram r B₂ := by
 obtain ⟨s,i,o⟩ := H; have J := hB₁.1
 let e : ZMod (2 * r) → ZMod (2*r) := fun j => if i then s-j else s+j
 have y : Injective e := fun j₁ j₂ h => by
  cases i
  · simp only [e,Bool.false_eq_true,↓reduceIte] at h; linear_combination h
  · simp only [e,↓reduceIte] at h; linear_combination -h
 have p : Surjective e := fun k => by
  cases i
  · exact ⟨k-s,by dsimp only [e]; simp⟩
  · exact ⟨s-k,by dsimp only [e]; simp⟩
 have A : (r : ZMod (2*r))+(r : ZMod (2*r)) = 0 := by
  rw [← Nat.cast_add,show r+r = 2*r by omega,natCast_self]
 refine ⟨J, fun j₁ j₂ hne => by rw [o,o]; exact hB₁.2.1 _ _ (y.ne hne),
  fun a => let ⟨k,hk⟩ := hB₁.2.2.1 a; let ⟨j,hj⟩ := p k;
   ⟨j,by rw [o]; change a ∈ B₁ (e j); rwa [hj]⟩,
  fun j => by
   rw [o,o]; have hφr : e (j+(r : ZMod (2*r))) = e j+(r : ZMod (2*r)) := by
    cases i
    · dsimp only [e]; simp [add_assoc]
    · dsimp only [e]; simp only [↓reduceIte]; linear_combination -A
   change (B₁ (e j)).Nonempty ∨ (B₁ (e (j+(r : ZMod (2*r))))).Nonempty
   rw [hφr]; exact hB₁.2.2.2.1 (e j),
  fun j => by
   rw [o,o]; cases i
   · simpa [e,add_assoc] using hB₁.2.2.2.2.1 (s+j)
   · have F := hB₁.2.2.2.2.1 (s-(j+1)); rw [show s-(j+1)+1 = s-j by ring] at F
     simpa [e] using F.symm,
  fun j => ?_⟩
 cases i
 · have D : ∑ t ∈ Ico 1 r, (B₂ (j+(t : ZMod (2*r)))).card = ∑ t ∈ Ico 1 r, (B₁ (s+j+(t : ZMod
    (2*r)))).card := sum_congr rfl fun t _ => by rw [o]; simp [add_assoc]
   rw [D]; exact hB₁.2.2.2.2.2 (s+j)
 · have D : ∑ t ∈ Ico 1 r, (B₂ (j+(t : ZMod (2*r)))).card = ∑ u ∈ Ico 1 r, (B₁ (s-j+(r : ZMod
    (2*r))+(u : ZMod (2*r)))).card := sum_bij (fun t _ => r-t)
     (fun t E => mem_Ico.mpr (by have := mem_Ico.mp E; omega))
     (fun t₁ h₁ t₂ h₂ _ => by
      have := mem_Ico.mp h₁; have := mem_Ico.mp h₂; omega)
     (fun u G => ⟨r-u,mem_Ico.mpr (by have := mem_Ico.mp G; omega), by have := mem_Ico.mp G; omega⟩)
     (fun t E => by
      have := mem_Ico.mp E; rw [o]; simp only [↓reduceIte]; congr 2
      have K : (r : ZMod (2*r))+((r-t : ℕ) : ZMod (2*r)) + (t : ZMod (2*r)) = 0 := by
       rw [add_assoc,← Nat.cast_add (r-t),show r-t+t = r by omega,A]
      linear_combination -K)
   rw [D]; exact hB₁.2.2.2.2.2 _
private theorem q0A {m r : ℕ} (H : 5 ≤ m)
 {B₁ B₂ : ZMod (2 * r) → Finset (Fin m)} (hS₁ : IsSimplicialGaleDiagram r B₁)
 (hB₂ : IsStandardGaleDiagram r B₂)
 (hL : q1 r B₁ = q1 r B₂) :
 DihedralGaleEquiv B₁ B₂ := by
 have hB₁ := hS₁.1; obtain ⟨ap,aq,halt₁⟩ := q00 hS₁; have E : 0 < 2*r := by omega
 have hS₂ : IsSimplicialGaleDiagram r B₂ := ⟨hB₂,fun j ⟨⟨a,ha⟩,⟨b,hb⟩⟩ => by
  obtain ⟨k,F,hb'⟩ := (q8 H hB₁ a b).mp
   (hL.symm ▸ (q8 H hB₂ a b).mpr ⟨j,ha,hb⟩)
  exact hS₁.2 k ⟨⟨a,F⟩,⟨b,hb'⟩⟩⟩
 obtain ⟨_,_,halt₂⟩ := q00 hS₂
 have a8 : ∀ {B : ZMod (2 * r) → Finset (Fin m)}, IsSimplicialGaleDiagram r B → ∀ s : ZMod (2*r), (B
  s).Nonempty → ∃ B' : ZMod (2 * r) → Finset (Fin m), IsSimplicialGaleDiagram r B' ∧
  DihedralGaleEquiv B B' ∧ B' 0 = B s ∧ (∀ j : ZMod (2*r),(B' j).Nonempty ↔ j.val % 2 = 0) ∧ q1 r B'
  = q1 r B := fun {B} hS s hs => by
  let B' : ZMod (2 * r) → Finset (Fin m) := fun j => B (s+j)
  have a4 : DihedralGaleEquiv B B' := ⟨s,false,fun j => by simp [B']⟩
  have aj : IsStandardGaleDiagram r B' := qG hS.1 a4
  have a9 : IsSimplicialGaleDiagram r B' := ⟨aj,fun j ⟨K,h2⟩ => hS.2 (s+j) ⟨K,by
   simpa [B',add_assoc] using h2⟩⟩
  obtain ⟨_,_,aa⟩ := q00 a9; have Y : ∀ k < 2*r, (B' (k : ZMod (2*r))).Nonempty ↔ k % 2 = 0 := by
   intro k; induction k with
   | zero => intro _; simpa [B'] using hs
   | succ k ih =>
    intro P; rw [Nat.cast_succ,aa,ih (by omega)]; omega
  exact ⟨B',a9,a4,by simp [B'],fun j => by simpa [q4 E] using Y j.val (qa E j),
   (qn hS.1.1 a4).symm⟩
 obtain ⟨s₁,hs₁⟩ := hB₁.2.2.1 ⟨0,by omega⟩
 obtain ⟨C₁,hSC₁,hd₁,_,hp₁,hL₁⟩ := a8 hS₁ s₁ ⟨_,hs₁⟩
 let a : Fin r → Fin m := fun u => ((hp₁ ((2*u.1 : ℕ) : ZMod (2*r))).mpr (by
  have := u.2; rw [val_natCast,mod_eq_of_lt (by omega : 2*u.1 < 2*r)]; omega)).choose
 have ha₁ : ∀ u : Fin r, a u ∈ C₁ ((2*u.1 : ℕ) : ZMod (2*r)) := fun u => ((hp₁ _).mpr (by
  have := u.2; rw [val_natCast,mod_eq_of_lt (by omega : 2*u.1 < 2*r)]; omega)).choose_spec
 obtain ⟨s₂,hs₂⟩ := hB₂.2.2.1 (a ⟨0,by omega⟩)
 obtain ⟨C₂,hSC₂,hd₂,hC₂0,hp₂,hL₂⟩ := a8 hS₂ s₂ ⟨_,hs₂⟩
 have Q : q1 r C₁ = q1 r C₂ := by rw [hL₁,hL,hL₂]
 suffices hC : DihedralGaleEquiv C₁ C₂ from q0f hd₁ (q0f hC (q0N hd₂)); let L := q1 r C₁
 let D : Fin m → Fin m → Prop := fun x y => ¬ qT L x y ∧ ∃ z, q1h L x y z ∧ ∀ w, q1h L x y w → qT L
  z w
 have M : ∀ {C : ZMod (2 * r) → Finset (Fin m)}, IsSimplicialGaleDiagram r C → (∀ j : ZMod (2*r),(C
  j).Nonempty ↔ j.val % 2 = 0) → q1 r C = L → ∀ (p : Fin r → Fin m), (∀ u,p u ∈ C ((2*u.1 : ℕ) :
  ZMod (2*r))) → ∀ u v : Fin r, D (p u) (p v) ↔ v.1 = (u.1+1) % r ∨ u.1 = (v.1+1) % r := fun {C} hSC
  hpC hCL p hp u v => by
  have A : ∀ x < 2*r, x % r = if x < r then x else x-r := fun x hx => by
   split_ifs with g
   · exact mod_eq_of_lt g
   · conv_lhs => rw [show x = (x-r)+1*r by omega]
     rw [add_mul_mod_self_right,mod_eq_of_lt (by omega)]
  have o : ∀ (x : Fin m) (j : ZMod (2*r)), x ∈ C j → ∀ k, x ∈ C k → j = k := fun x j S k P =>
   by_contra fun h => disjoint_left.mp (hSC.1.2.1 _ _ h) S P
  have G : ∀ u₁ u₂ : Fin r, qT L (p u₁) (p u₂) ↔ u₁ = u₂ := fun u₁ u₂ => by
   rw [← hCL,q5 H hSC.1]; refine ⟨fun ⟨j,K,h2⟩ => Fin.ext ?_,fun h => ⟨_,hp u₁,h ▸ hp u₂⟩⟩
   have := q3 (by have := u₁.2; omega) (by have := u₂.2; omega)
    ((o _ _ (hp u₁) _ K).trans (o _ _ (hp u₂) _ h2).symm); omega
  have T : ∀ (u₁ u₂ : Fin r) (d : ℕ), 1 ≤ d → 2*d < r → u₂.1 = (u₁.1+d) % r → ∀ w : Fin m, q1h L (p
   u₁) (p u₂) w ↔ ∃ t < d, w ∈ C ((2*u₁.1+(r+1+2*t) : ℕ) : ZMod (2*r)) := by
   intro u₁ u₂ d hd1 hd2 i w
   have a5 : ((2*u₂.1 : ℕ) : ZMod (2*r)) = ((2*u₁.1 : ℕ) : ZMod (2*r))+↑(2*d) := by
    rw [i]; by_cases ab : u₁.1+d < r
    · rw [mod_eq_of_lt ab,← Nat.cast_add]; congr 1; omega
    · have := u₁.2; rw [A _ (by omega),if_neg ab,show 2*u₁.1 = 2*(u₁.1+d-r)+2*r-2*d by omega]
      have : ((2*(u₁.1+d-r) : ℕ) : ZMod (2*r)) = ((2*(u₁.1+d-r)+2*r : ℕ) : ZMod (2*r)) := by
       rw [Nat.cast_add,natCast_self,add_zero]
      rw [this,Nat.cast_sub (by omega : 2*d ≤ 2*(u₁.1+d-r)+2*r)]; ring
   rw [← hCL,qW H hSC.1]
   refine ⟨fun ⟨j,t₁,t₂,⟨l1,u1,l2,u2,sr,lt2⟩,F,hbc⟩ => ?_,fun ⟨t,htd,hw⟩ => ?_⟩
   · have S := o _ _ (hp u₁) _ F; subst S; rcases hbc with ⟨hb,hc⟩ | ⟨hc,hb⟩
     · have ar : t₁ = 2*d := q3 (by omega : t₁ < 2*r) (by omega : 2*d < 2*r)
        (by have := o _ _ (hp u₂) _ hb; rw [a5] at this; linear_combination -this)
       have Y : (2*u₁.1+(t₁ + t₂)) % 2 = 0 := by
        have := (hpC _).mp ⟨w,by rwa [← Nat.cast_add] at hc⟩
        rw [val_natCast] at this
        have as := Nat.mod_mod_of_dvd (2*u₁.1+(t₁ + t₂)) (⟨r,by ring⟩ : 2 ∣ 2*r)
        omega
       refine ⟨(t₁ + t₂ - (r+1))/2,by omega,?_⟩
       rwa [show r+1+2*((t₁ + t₂ - (r+1))/2) = t₁ + t₂ by omega,Nat.cast_add]
     · exfalso; have := q3 (by omega : 2*d < 2*r) lt2
        (by have := o _ _ (hp u₂) _ hb; rw [a5] at this; linear_combination this); omega
   · refine ⟨_,2*d,r+1+2*t-2*d,⟨by omega,by omega,by omega,by omega,
      by omega, by omega⟩, hp u₁, Or.inl ⟨a5 ▸ hp u₂,?_⟩⟩
     rwa [show 2*d+(r+1+2*t-2*d) = r+1+2*t by omega,← Nat.cast_add]
  have N : ∀ (u₁ u₂ : Fin r) (d : ℕ), 1 ≤ d → 2*d < r → u₂.1 = (u₁.1+d) % r → (D (p u₁) (p u₂) ↔ d =
   1) := fun u₁ u₂ d hd1 hd2 i => by
   have U : u₁ ≠ u₂ := fun h => by
    have := u₁.2; rw [← h,A _ (by omega)] at i; split_ifs at i <;> omega
   have a6 : ∀ t < d, (C ((2*u₁.1+(r+1+2*t) : ℕ) : ZMod (2*r))).Nonempty := fun t _ => (hpC _).mpr
    (by
     rw [val_natCast]; have := Nat.mod_mod_of_dvd (2*u₁.1+(r+1+2*t)) (⟨r,by ring⟩ : 2 ∣ 2*r)
     omega)
   refine ⟨fun ⟨_,z,hz,hun⟩ => ?_,fun hd => ?_⟩
   · by_contra au; obtain ⟨z₀,hz₀⟩ := a6 0 (by omega); obtain ⟨z₁,hz₁⟩ := a6 1 (by omega)
     have s0 := hun z₀ ((T u₁ u₂ d hd1 hd2 i z₀).mpr ⟨0,by omega,hz₀⟩)
     have s1 := hun z₁ ((T u₁ u₂ d hd1 hd2 i z₁).mpr ⟨1,by omega,hz₁⟩)
     rw [← hCL,q5 H hSC.1] at s0 s1; obtain ⟨j₀,a0,b0⟩ := s0; obtain ⟨j₁,a1,b1⟩ := s1
     have he := (o _ _ hz₀ _ b0).trans ((o _ _ a0 _ a1).trans (o _ _ hz₁ _ b1).symm)
     have := q3 (by omega : r+1 < 2*r) (by omega : r+3 < 2*r) (show ((r+1 : ℕ) : ZMod (2*r)) =
      ↑(r+3) by push_cast at he ⊢; linear_combination he); omega
   · subst hd; obtain ⟨z₀,hz₀⟩ := a6 0 (by omega)
     refine ⟨(G u₁ u₂).not.mpr U,z₀,(T u₁ u₂ 1 le_rfl hd2 i z₀).mpr ⟨0,by omega,hz₀⟩, fun w hw =>
      ?_⟩
     obtain ⟨t,ht,ac⟩ := (T u₁ u₂ 1 le_rfl hd2 i w).mp hw; rw [show t = 0 by omega] at ac
     exact (hCL ▸ q5 H hSC.1 z₀ w).mpr ⟨_,hz₀,ac⟩
  by_cases ad : u = v
  · subst ad; refine ⟨fun h => (h.1 ((G u u).mpr rfl)).elim,fun h => ?_⟩
    have := u.2; rcases h with h | h <;> (rw [A _ (by omega)] at h; split_ifs at h <;> omega)
  · let d := (v.1+r-u.1) % r; have av : d < r := mod_lt _ (by omega)
    have aw : d ≠ 0 := fun h => ad (Fin.ext (by
     have := u.2; have := v.2; dsimp [d] at h; rw [A _ (by omega)] at h; split_ifs at h <;> omega))
    have i : v.1 = (u.1+d) % r := by
     dsimp [d]; rw [add_mod_mod,show u.1+(v.1+r-u.1) = v.1+1*r by omega,
      add_mul_mod_self_right, mod_eq_of_lt v.2]
    by_cases ak : 2*d < r
    · rw [N u v d (by omega) ak i]; refine ⟨fun h => Or.inl (h ▸ i),fun h => ?_⟩
      rcases h with h | h
      · have := u.2; rw [h,A _ (by omega),A _ (by omega)] at i; split_ifs at i <;> omega
      · have := u.2; have := v.2; rw [A _ (by omega)] at h; rw [A _ (by omega)] at i; split_ifs
         at h i <;> omega
    · have ae : D (p u) (p v) ↔ D (p v) (p u) := by
       have al : ∀ x y z, q1h L x y z ↔ q1h L y x z := fun x y z => by
        have am : ∀ q s, q19 L q s ↔ q19 L s q := fun q s => ⟨fun ⟨a,b⟩ => ⟨a.symm,by
         rwa [pair_comm]⟩, fun ⟨a,b⟩ => ⟨a.symm,by rwa [pair_comm]⟩⟩
        simp only [q1h,ne_comm (a := x) (b := y),am x y,show ({y,x,z} : Finset (Fin m)) = {x, y, z}
         by ext; simp; tauto]; tauto
       simp only [D,al,show (qT L (p u) (p v) ↔ qT L (p v) (p u)) by
        rw [G,G,eq_comm]]
      have V : u.1 = (v.1+(r-d)) % r := by
       rw [i,mod_add_mod,show u.1+d+(r-d) = u.1+1*r by omega,
        add_mul_mod_self_right, mod_eq_of_lt u.2]
      rw [ae,N v u (r-d) (by omega) (by omega) V]
      refine ⟨fun h => Or.inr (by rwa [h] at V),fun h => ?_⟩
      rcases h with h | h
      · have := u.2; rw [h,A _ (by omega),A _ (by omega)] at i; split_ifs at i <;> omega
      · have := v.2; rw [h,A _ (by omega),A _ (by omega)] at V; split_ifs at V <;> omega
 have Z : ∀ u : Fin r, ∃ v : Fin r, a u ∈ C₂ ((2*v.1 : ℕ) : ZMod (2*r)) := fun u => by
  obtain ⟨j,S⟩ := hSC₂.1.2.2.1 (a u); have he := (hp₂ j).mp ⟨_,S⟩; have af := qa E j
  exact ⟨⟨j.val/2,by omega⟩,by
   rwa [show 2*(j.val/2) = j.val by omega,q4 E]⟩
 let τ : Fin r → Fin r := fun u => (Z u).choose
 have hτ : ∀ u, a u ∈ C₂ ((2*(τ u).1 : ℕ) : ZMod (2*r)) := fun u => (Z u).choose_spec
 have hτ_inj : Injective τ := fun u₁ u₂ h => by
  have G : qT L (a u₁) (a u₂) := (Q.symm ▸ q5 H hSC₂.1 _ _).mpr ⟨_,hτ u₁,h ▸ hτ u₂⟩
  obtain ⟨j,b1,b2⟩ := (q5 H hSC₁.1 _ _).mp G
  have W : j = ↑(2*u₁.1) := by_contra fun X => disjoint_left.mp (hSC₁.1.2.1 _ _ X) b1 (ha₁ u₁)
  have e2 : j = ↑(2*u₂.1) := by_contra fun X => disjoint_left.mp (hSC₁.1.2.1 _ _ X) b2 (ha₁ u₂)
  exact Fin.ext (by have := q3 (by have := u₁.2; omega) (by have := u₂.2; omega)
                     (W.symm.trans e2); omega)
 have hτ0 : (τ ⟨0,by omega⟩).1 = 0 := by
  have h0 : a ⟨0,by omega⟩ ∈ C₂ 0 := hC₂0.symm ▸ hs₂
  have e : ((2*(τ ⟨0,by omega⟩).1 : ℕ) : ZMod (2*r)) = 0 := by_contra fun X => disjoint_left.mp
   (hSC₂.1.2.1 _ _ X) (hτ ⟨0,by omega⟩) h0
  have := qb (by have := (τ ⟨0,by omega⟩).2; omega) e; omega
 have a2 : ∀ u : Fin r, let J : Fin r := ⟨(u.1+1) % r,mod_lt _ (by omega)⟩
  (τ J).1 = ((τ u).1+1) % r ∨ (τ J).1 = ((τ u).1+r-1) % r := fun u => by
  intro J; have hc : D (a u) (a J) := (M hSC₁ hp₁ rfl a ha₁ u J).mpr (Or.inl rfl)
  let eτ := Equiv.ofBijective τ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hτ_inj,rfl⟩)
  have heτ : ∀ w, eτ w = τ w := fun _ => rfl
  rcases (M hSC₂ hp₂ Q.symm (fun v => a (eτ.symm v)) (fun v => by
   have h := hτ (eτ.symm v); rwa [← heτ,eτ.apply_symm_apply] at h) (eτ u) (eτ J)).mp (by
   simpa only [eτ.symm_apply_apply] using hc) with h | h
  · exact Or.inl h
  · right; change (τ u).1 = ((τ J).1+1) % r at h; rw [h,show ((τ J).1+1) % r+r-1 = ((τ J).1+1) %
     r+(r-1) by
     omega,mod_add_mod,show (τ J).1+1+(r-1) = (τ J).1+1*r by
     omega,add_mul_mod_self_right,mod_eq_of_lt (τ J).2]
 have O : ∀ b : Bool, (τ ⟨1,by omega⟩).1 = (if b then r-1 else 1) → ∀ k, (P : k < r) → (τ ⟨k,P⟩).1 =
  (if b then (r-k) % r else k) := by
  intro b an k; induction k using Nat.strong_induction_on with
  | h k ih =>
   intro P; rcases k with _ | _ | k
   · cases b <;> simp [hτ0]
   · cases b <;> simpa [mod_eq_of_lt (by omega : r-1 < r)] using an
   · have W := ih (k+1) (by omega) (by omega); have e0 := ih k (by omega) (by omega)
     have U : (τ ⟨k+2,P⟩).1 ≠ (τ ⟨k,by omega⟩).1 := fun h => absurd (congrArg Fin.val (@hτ_inj
      ⟨k+2,P⟩ ⟨k,by omega⟩ (Fin.ext h))) (by dsimp; omega)
     have F := a2 ⟨k+1,by omega⟩
     simp only [mod_eq_of_lt P] at F
     rcases F with hf | ag <;> cases b <;> simp only [↓reduceIte,Bool.false_eq_true] at W e0 ⊢
     · rw [hf,W,mod_eq_of_lt P]
     · exfalso; apply U; rw [hf,W,e0,mod_eq_of_lt (by omega : r-(k+1) < r),show r-(k+1)+1 = r-k by
        omega]
     · exfalso; apply U; rw [ag,W,e0,show k+1+r-1 = k+1*r by omega,
        add_mul_mod_self_right, mod_eq_of_lt (by omega)]
     · rw [ag,W,mod_eq_of_lt (by omega : r-(k+1) < r),show r-(k+1)+r-1 = (r-(k+2))+1*r by omega,
        add_mul_mod_self_right]
 have ah : ∀ (u v : Fin r), a u ∈ C₂ ((2*v.1 : ℕ) : ZMod (2*r)) → C₁ ((2*u.1 : ℕ) : ZMod (2*r)) = C₂
  ((2*v.1 : ℕ) : ZMod (2*r)) := fun u v hv => by
  ext x; refine ⟨fun hx => ?_,fun hx => ?_⟩
  · have : qT L (a u) x := (q5 H hSC₁.1 _ _).mpr ⟨_,ha₁ u,hx⟩
    obtain ⟨j,K,h2⟩ := (Q ▸ q5 H hSC₂.1 _ _).mp this
    rwa [show ((2*v.1 : ℕ) : ZMod (2*r)) = j from by_contra fun X => disjoint_left.mp (hSC₂.1.2.1 _
     _ X) hv K]
  · have : qT L (a u) x := (Q.symm ▸ q5 H hSC₂.1 _ _).mpr ⟨_,hv,hx⟩
    obtain ⟨j,K,h2⟩ := (q5 H hSC₁.1 _ _).mp this
    rwa [show ((2*u.1 : ℕ) : ZMod (2*r)) = j from by_contra fun X => disjoint_left.mp (hSC₁.1.2.1 _
     _ X) (ha₁ u) K]
 have a3 : ∀ b : Bool, (∀ u : Fin r,(τ u).1 = if b then (r-u.1) % r else u.1) → DihedralGaleEquiv C₁
  C₂ := fun b hb => q0N ⟨0,b,fun j => by
  have af := qa E j; by_cases he : j.val % 2 = 0
  · let u : Fin r := ⟨j.val/2,by omega⟩
    have S : j = ((2*u.1 : ℕ) : ZMod (2*r)) := by
     rw [show 2*u.1 = j.val by dsimp [u]; omega,q4 E]
    have ht := ah u (τ u) (hτ u); rw [← S] at ht; rw [ht]; congr 1
    have a7 := hb u; cases b <;> simp only [↓reduceIte,Bool.false_eq_true,zero_sub,zero_add] at a7 ⊢
    · rw [a7,S]
    · rw [a7,S]; by_cases ao : u.1 = 0
      · simp [ao]
      · rw [mod_eq_of_lt (by omega : r-u.1 < r),show 2*(r-u.1) = 2*r-2*u.1 by
         omega, Nat.cast_sub (by omega),
         natCast_self, zero_sub]
  · have W : C₁ j = ∅ := not_nonempty_iff_eq_empty.mp (mt (hp₁ j).mp he)
    have e2 : C₂ (if b then 0-j else 0+j) = ∅ := not_nonempty_iff_eq_empty.mp
     (mt (hp₂ _).mp (by
      cases b <;> simp only [↓reduceIte,Bool.false_eq_true,zero_add,zero_sub]
      · exact he
      · have : (-j).val = 2*r-j.val := by
         have ax : j.val ≠ 0 := by omega
         rw [show -j = ((2*r-j.val : ℕ) : ZMod (2*r)) by
          rw [Nat.cast_sub af.le,natCast_self,q4 E,zero_sub],
          val_natCast, mod_eq_of_lt (by omega)]
        omega))
    rw [W,e2]⟩
 have ai := a2 ⟨0,by omega⟩
 simp only [zero_add,mod_eq_of_lt (by omega : 1 < r),hτ0,mod_eq_of_lt (by omega : r-1 < r)] at ai
 rcases ai with K | K
 · exact a3 false fun u => O false K u.1 u.2
 · exact a3 true fun u => O true K u.1 u.2
private theorem q0r {m r : ℕ} (Y : 5 ≤ m)
 {B₁ B₂ : ZMod (2 * r) → Finset (Fin m)} (hB₁ : IsStandardGaleDiagram r B₁)
 (hB₂ : IsStandardGaleDiagram r B₂)
 {j₁ : ZMod (2 * r)} {a₀ a₁ : Fin m} (ha₀₁ : a₀ ∈ B₁ j₁)
 (ha₁₁ : a₁ ∈ B₁ (j₁ + (r : ZMod (2 * r))))
 (hL : q1 r B₁ = q1 r B₂) :
 DihedralGaleEquiv B₁ B₂ := by
 have hr : 2 ≤ r := hB₁.1; have E : 0 < 2*r := by omega
 obtain ⟨j₂,ha₀₂,ha₁₂⟩ := (q8 Y hB₂ a₀ a₁).mp
  (hL ▸ (q8 Y hB₁ a₀ a₁).mpr ⟨j₁,ha₀₁,ha₁₁⟩)
 let C₁ : ZMod (2 * r) → Finset (Fin m) := fun j => B₁ (j₁ + j)
 have hd₁ : DihedralGaleEquiv B₁ C₁ := ⟨j₁,false,fun _ => rfl⟩; have hC₁ := qG hB₁ hd₁
 have hL₁ := (qn hB₁.1 hd₁).symm
 have o : a₀ ∈ C₁ 0 ∧ a₁ ∈ C₁ (r : ZMod (2*r)) := ⟨by simpa [C₁] using ha₀₁,ha₁₁⟩
 obtain ⟨t₀,ht₀I,x₀,hx₀⟩ : ∃ t ∈ Ico 1 r, ∃ x, x ∈ C₁ (t : ZMod (2*r)) := by
  have aj : ∑ t ∈ Ico 1 r, (C₁ (0+(t : ZMod (2*r)))).card ≠ 0 := by have := hC₁.2.2.2.2.2 0; omega
  obtain ⟨t,W,h0⟩ := exists_ne_zero_of_sum_ne_zero aj
  obtain ⟨x,G⟩ := Finset.card_pos.mp (pos_of_ne_zero h0); exact ⟨t,W,x,by simpa using G⟩
 obtain ⟨k₀,hk₀⟩ := hB₂.2.2.1 x₀; let P : Bool := if (k₀ - j₂).val < r then false else true
 let C₂ : ZMod (2 * r) → Finset (Fin m) := fun j => B₂ (if P then j₂ - j else j₂ + j)
 have hd₂ : DihedralGaleEquiv B₂ C₂ := ⟨j₂,P,fun _ => rfl⟩; have hC₂ := qG hB₂ hd₂
 have hL₂ := (qn hB₂.1 hd₂).symm; have ak : -(r : ZMod (2*r)) = (r : ZMod (2*r)) := by
  rw [neg_eq_iff_add_eq_zero,← Nat.cast_add,← two_mul,natCast_self]
 have p : a₀ ∈ C₂ 0 ∧ a₁ ∈ C₂ (r : ZMod (2*r)) := ⟨by cases P <;> simpa [C₂] using ha₀₂,
   by cases P <;> simpa [C₂,sub_eq_add_neg,ak] using ha₁₂⟩
 have K : q1 r C₁ = q1 r C₂ := by rw [hL₁,hL,hL₂]
 let L := q1 r C₁; let idx₁ : Fin m → ℕ := fun x => (hC₁.2.2.1 x).choose.val
 let idx₂ : Fin m → ℕ := fun x => (hC₂.2.2.1 x).choose.val
 have hi₁ : ∀ x, idx₁ x < 2*r ∧ x ∈ C₁ (idx₁ x : ZMod (2*r)) := fun x => ⟨qa E _,by
  simpa [idx₁,q4 E] using (hC₁.2.2.1 x).choose_spec⟩
 have hi₂ : ∀ x, idx₂ x < 2*r ∧ x ∈ C₂ (idx₂ x : ZMod (2*r)) := fun x => ⟨qa E _,by
  simpa [idx₂,q4 E] using (hC₂.2.2.1 x).choose_spec⟩
 have heq₁ : ∀ x k, k < 2*r → x ∈ C₁ (k : ZMod (2*r)) → idx₁ x = k := fun x k hk G => q3 (hi₁ x).1
  hk (by_contra fun H => disjoint_left.mp (hC₁.2.1 _ _ H) (hi₁ x).2 G)
 have heq₂ : ∀ x k, k < 2*r → x ∈ C₂ (k : ZMod (2*r)) → idx₂ x = k := fun x k hk G => q3 (hi₂ x).1
  hk (by_contra fun H => disjoint_left.mp (hC₂.2.1 _ _ H) (hi₂ x).2 G)
 have A : ∀ {C : ZMod (2 * r) → Finset (Fin m)} (hC : IsStandardGaleDiagram r C)
  (f : Fin m → ℕ), (∀ x,f x < 2*r ∧ x ∈ C (f x : ZMod (2*r))) →
  a₀ ∈ C 0 → a₁ ∈ C (r : ZMod (2*r)) → q1 r C = L →
  ∀ x y, f x ∉ ({0,r} : Finset ℕ) → f y ∉ ({0,r} : Finset ℕ) → (q1h L a₀ x y ↔ (f x < r ∧ r < f y ∧
   f y-r < f x) ∨ (f y < r ∧ r < f x ∧ f x-r < f y)) ∧ (q1h L a₁ x y ↔ (f x < r ∧ r < f y ∧ f x < f
   y-r) ∨ (f y < r ∧ r < f x ∧ f y < f x-r)) := by
  intro C hC f hf h0 U hCL x y G hy
  have Z : ∀ z k, k < 2*r → z ∈ C (k : ZMod (2*r)) → f z = k := fun z k hk hz => q3 (hf z).1 hk
   (by_contra fun H => disjoint_left.mp (hC.2.1 _ _ H) (hf z).2 hz)
  simp only [mem_insert,mem_singleton,not_or] at G hy; have aB := (hf x).1; have aC := (hf y).1
  constructor
  · rw [← hCL,qW Y hC]; refine ⟨fun ⟨j,t₁,t₂,⟨l1,u1,l2,u2,sr,lt2⟩,ha,hbc⟩ => ?_,fun h => ?_⟩
    · have al : j = 0 := by_contra fun H => disjoint_left.mp (hC.2.1 _ _ H) ha h0
      subst al; simp only [zero_add] at hbc; rcases hbc with ⟨b1,b2⟩ | ⟨b1,b2⟩
      · have e1 := Z x t₁ (by omega) b1; have e2 := Z y (t₁ + t₂) lt2 b2; left; omega
      · have e1 := Z y t₁ (by omega) b1; have e2 := Z x (t₁ + t₂) lt2 b2; right; omega
    · rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
      · exact ⟨0,f x,f y-f x,⟨by omega,h1,by omega,by omega,by omega,by omega⟩,h0, Or.inl ⟨by
         simpa using (hf x).2,by simpa [show f x+(f y-f x) = f y by omega] using (hf y).2⟩⟩
      · exact ⟨0,f y,f x-f y,⟨by omega,h1,by omega,by omega,by omega,by omega⟩,h0, Or.inr ⟨by
         simpa using (hf y).2,by simpa [show f y+(f x-f y) = f x by omega] using (hf x).2⟩⟩
  · rw [← hCL,qW Y hC]; refine ⟨fun ⟨j,t₁,t₂,⟨l1,u1,l2,u2,sr,lt2⟩,ha,hbc⟩ => ?_,fun h => ?_⟩
    · have am : j = ↑r := by_contra fun H => disjoint_left.mp (hC.2.1 _ _ H) ha U; subst am
      have a2 : ∀ z s, s < 2*r → z ∈ C ((r : ZMod (2*r))+↑s) → f z = (r+s) % (2*r) := fun z s _ hz
       => Z z _ (mod_lt _ E) (by rwa [natCast_mod,Nat.cast_add])
      rcases hbc with ⟨b1,b2⟩ | ⟨b1,b2⟩
      · have e1 := a2 x t₁ (by omega) b1; have e2 := a2 y (t₁ + t₂) lt2 b2
        rw [mod_eq_of_lt (by omega : r+t₁ < 2*r)] at e1
        rw [show (r+(t₁ + t₂)) % (2*r) = t₁ + t₂ - r by
         rw [show r+(t₁ + t₂) = (t₁ + t₂ - r)+1*(2*r) by omega,
          add_mul_mod_self_right, mod_eq_of_lt (by omega)]] at e2; right; omega
      · have e1 := a2 y t₁ (by omega) b1; have e2 := a2 x (t₁ + t₂) lt2 b2
        rw [mod_eq_of_lt (by omega : r+t₁ < 2*r)] at e1
        rw [show (r+(t₁ + t₂)) % (2*r) = t₁ + t₂ - r by
         rw [show r+(t₁ + t₂) = (t₁ + t₂ - r)+1*(2*r) by omega,
          add_mul_mod_self_right, mod_eq_of_lt (by omega)]] at e2; left; omega
    · rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
      · refine ⟨↑r,f y-r,r+f x-(f y-r),⟨by omega,by omega,by omega,by omega,
         by omega, by omega⟩, U, Or.inr ⟨?_,?_⟩⟩
        · rw [← Nat.cast_add,show r+(f y-r) = f y by omega]; exact (hf y).2
        · rw [← Nat.cast_add,show r+(f y-r+(r+f x-(f y-r))) = f x+2*r by omega,
           Nat.cast_add, natCast_self, add_zero]; exact (hf x).2
      · refine ⟨↑r,f x-r,r+f y-(f x-r),⟨by omega,by omega,by omega,by omega,
         by omega, by omega⟩, U, Or.inl ⟨?_,?_⟩⟩
        · rw [← Nat.cast_add,show r+(f x-r) = f x by omega]; exact (hf x).2
        · rw [← Nat.cast_add,show r+(f x-r+(r+f y-(f x-r))) = f y+2*r by omega,
           Nat.cast_add, natCast_self, add_zero]; exact (hf y).2
 have i : ∀ x, (idx₁ x = 0 ↔ idx₂ x = 0) ∧ (idx₁ x = r ↔ idx₂ x = r) := fun x => by
  have s0 : qT L a₀ x ↔ idx₁ x = 0 := by
   rw [q5 Y hC₁]; exact ⟨fun ⟨j,a,b⟩ => heq₁ x 0 E (by
    rw [show j = 0 from by_contra fun H => disjoint_left.mp (hC₁.2.1 _ _ H) a o.1] at b; simpa using
    b),fun h => ⟨0,o.1,by have := (hi₁ x).2; rwa [h,Nat.cast_zero] at this⟩⟩
  have an : qT L a₀ x ↔ idx₂ x = 0 := by
   dsimp only [L]; rw [K,q5 Y hC₂]; exact ⟨fun ⟨j,a,b⟩ => heq₂ x 0 E (by
    rw [show j = 0 from by_contra fun H => disjoint_left.mp (hC₂.2.1 _ _ H) a p.1] at b; simpa using
    b),fun h => ⟨0,p.1,by have := (hi₂ x).2; rwa [h,Nat.cast_zero] at this⟩⟩
  have s1 : qT L a₁ x ↔ idx₁ x = r := by
   rw [q5 Y hC₁]
   exact ⟨fun ⟨j,a,b⟩ => heq₁ x r (by omega) (by rwa [show j = ↑r from by_contra fun H =>
    disjoint_left.mp (hC₁.2.1 _ _ H) a o.2] at b), fun h => ⟨↑r,o.2,by
     have := (hi₁ x).2; rwa [h] at this⟩⟩
  have ao : qT L a₁ x ↔ idx₂ x = r := by
   dsimp only [L]; rw [K,q5 Y hC₂]
   exact ⟨fun ⟨j,a,b⟩ => heq₂ x r (by omega) (by rwa [show j = ↑r from by_contra fun H =>
    disjoint_left.mp (hC₂.2.1 _ _ H) a p.2] at b), fun h => ⟨↑r,p.2,by
     have := (hi₂ x).2; rwa [h] at this⟩⟩
  exact ⟨s0.symm.trans an,s1.symm.trans ao⟩
 have a7 : idx₁ x₀ = t₀ := heq₁ x₀ t₀ (by have := (mem_Ico.mp ht₀I).2; omega) hx₀
 have V : idx₁ x₀ ∉ ({0,r} : Finset ℕ) := by
  have ⟨l,u⟩ := mem_Ico.mp ht₀I; simp; omega
 have ap : 1 ≤ idx₂ x₀ ∧ idx₂ x₀ < r := by
  have aq : idx₂ x₀ ≠ 0 ∧ idx₂ x₀ ≠ r := by
   simpa only [mem_insert,mem_singleton,not_or,(i x₀).1,(i x₀).2] using V
  let d := (k₀ - j₂).val; have ab := qa E (k₀ - j₂)
  have ac : k₀ = j₂ + ↑d := by dsimp [d]; rw [q4 E]; ring
  by_cases ad : d < r
  · have ar : P = false := by simp [P,d,ad]
    have : idx₂ x₀ = d := heq₂ x₀ d ab (by simpa [C₂,ar,← ac] using hk₀); omega
  · have as : P = true := by simp [P,d,ad]
    have aD : d ≠ 0 := by omega
    have : idx₂ x₀ = 2*r-d := heq₂ x₀ (2*r-d) (by omega) (by
     simp only [C₂,as,↓reduceIte]
     rwa [Nat.cast_sub ab.le,natCast_self,show j₂ - (0-(d : ZMod (2*r))) = j₂ + ↑d by ring,← ac])
    have aE : d ≠ r := fun h => aq.2 (by omega); omega
 have F : ∀ {C : ZMod (2 * r) → Finset (Fin m)} (hC : IsStandardGaleDiagram r C)
  (f : Fin m → ℕ), (∀ x,f x < 2*r ∧ x ∈ C (f x : ZMod (2*r))) →
  q1 r C = L → ∀ x y, q19 L x y ↔ f y = (f x+r) % (2*r) := by
  intro C hC f hf hCL x y; rw [← hCL,q8 Y hC]
  refine ⟨fun ⟨j,a,b⟩ => ?_,fun h => ⟨↑(f x),(hf x).2,by
   rw [← Nat.cast_add,← natCast_mod,← h]; exact (hf y).2⟩⟩
  have ej : j = ↑(f x) := by_contra fun H => disjoint_left.mp (hC.2.1 _ _ H) a (hf x).2
  subst ej; exact q3 (hf y).1 (mod_lt _ E) (by_contra fun H => disjoint_left.mp (hC.2.1 _ _ H) (hf
   y).2 (by rwa [natCast_mod,Nat.cast_add]))
 have J : ∀ x, idx₁ x ∉ ({0,r} : Finset ℕ) → (idx₁ x < r ↔ idx₂ x < r) := fun x G => by
  have a0 : idx₂ x ∉ ({0,r} : Finset ℕ) := by
   simpa only [mem_insert,mem_singleton,not_or,← (i x).1,← (i x).2] using G
  have a1 : idx₂ x₀ ∉ ({0,r} : Finset ℕ) := by simp; omega
  have au : (¬ q19 L x₀ x ∧ ¬ q1h L a₀ x₀ x ∧ ¬ q1h L a₁ x₀ x) ↔ idx₁ x < r := by
   rw [(F hC₁ idx₁ hi₁ rfl x₀ x),(A hC₁ idx₁ hi₁ o.1 o.2 rfl x₀ x V G).1,(A hC₁ idx₁ hi₁ o.1 o.2 rfl
    x₀ x V G).2]
   have ⟨l,u⟩ := mem_Ico.mp ht₀I; have := (hi₁ x).1; rw [a7,mod_eq_of_lt (by omega : t₀ + r < 2*r)]
   simp only [mem_insert,mem_singleton,not_or] at G; omega
  have ae : (¬ q19 L x₀ x ∧ ¬ q1h L a₀ x₀ x ∧ ¬ q1h L a₁ x₀ x) ↔ idx₂ x < r := by
   rw [(F hC₂ idx₂ hi₂ K.symm x₀ x),(A hC₂ idx₂ hi₂ p.1 p.2 K.symm x₀ x a1 a0).1,(A hC₂ idx₂ hi₂ p.1
    p.2 K.symm x₀ x a1 a0).2]
   have := (hi₂ x).1; rw [mod_eq_of_lt (by omega : idx₂ x₀ + r < 2*r)]
   simp only [mem_insert,mem_singleton,not_or] at a0; omega
  exact au.symm.trans ae
 let δ : (Fin m → ℕ) → Fin m → ℕ := fun f x => if f x < r then f x else f x-r
 have Q : ∀ t ∈ Ico 1 r, ∃ x, δ idx₁ x = t := fun t W => by
  have ⟨l,u⟩ := mem_Ico.mp W; rcases hC₁.2.2.2.1 (t : ZMod (2*r)) with ⟨x,G⟩ | ⟨x,G⟩
  · exact ⟨x,by simp [δ,heq₁ x t (by omega) G,u]⟩
  · rw [← Nat.cast_add] at G
    exact ⟨x,by simp [δ,heq₁ x (t+r) (by omega) G,show ¬ t+r < r by omega]⟩
 have hδ_congr : ∀ x y, idx₁ x ∉ ({0,r} : Finset ℕ) → idx₁ y ∉ ({0,r} : Finset ℕ) → δ idx₁ x = δ
  idx₁ y → δ idx₂ x = δ idx₂ y := fun x y G hy he => by
  have av : qT L x y ∨ q19 L x y := by
   dsimp only [δ] at he; have := (hi₁ x).1; have := (hi₁ y).1; by_cases h : idx₁ x = idx₁ y
   · exact Or.inl ((q5 Y hC₁ x y).mpr ⟨_,(hi₁ x).2,h ▸ (hi₁ y).2⟩)
   · refine Or.inr ((F hC₁ idx₁ hi₁ rfl x y).mpr ?_); split_ifs at he with c1 c2 c2
     · omega
     · rw [mod_eq_of_lt (by omega)]; omega
     · rw [show (idx₁ x+r) % (2*r) = idx₁ x-r by
        rw [show idx₁ x+r = (idx₁ x-r)+1*(2*r) by omega,
         add_mul_mod_self_right, mod_eq_of_lt (by omega)]]; omega
     · omega
  dsimp only [δ]; have := (hi₂ x).1; have := (hi₂ y).1; rcases av with hs | hc
  · obtain ⟨j,a,b⟩ := (K ▸ q5 Y hC₂ x y).mp hs
    have e : idx₂ x = idx₂ y := heq₂ x _ (hi₂ y).1 (by rwa [show (idx₂ y : ZMod (2*r)) = j from
     by_contra fun H => disjoint_left.mp (hC₂.2.1 _ _ H) (hi₂ y).2 b])
    rw [e]
  · have e := (F hC₂ idx₂ hi₂ K.symm x y).mp hc; split_ifs with c1 c2 c2
    · rw [mod_eq_of_lt (by omega)] at e; omega
    · rw [mod_eq_of_lt (by omega)] at e; omega
    · rw [show (idx₂ x+r) % (2*r) = idx₂ x-r by
       rw [show idx₂ x+r = (idx₂ x-r)+1*(2*r) by omega,
        add_mul_mod_self_right, mod_eq_of_lt (by omega)]] at e; omega
    · rw [show (idx₂ x+r) % (2*r) = idx₂ x-r by
       rw [show idx₂ x+r = (idx₂ x-r)+1*(2*r) by omega,
        add_mul_mod_self_right, mod_eq_of_lt (by omega)]] at e; omega
 let g : ℕ → ℕ := fun t => if W : t ∈ Ico 1 r then δ idx₂ (Q t W).choose else 0
 have D : ∀ x, idx₁ x ∉ ({0,r} : Finset ℕ) → g (δ idx₁ x) = δ idx₂ x := fun x G => by
  have W : δ idx₁ x ∈ Ico 1 r := by
   dsimp [δ]; have := (hi₁ x).1; simp at G; split_ifs <;> (rw [mem_Ico]; omega)
  dsimp only [g]; rw [dif_pos W]; let y := (Q _ W).choose
  have M : (if idx₁ y < r then idx₁ y else idx₁ y-r) = δ idx₁ x := (Q _ W).choose_spec
  have a3 : idx₁ y ∉ ({0,r} : Finset ℕ) := by
   have ⟨l,u⟩ := mem_Ico.mp W; simp only [mem_insert,mem_singleton,not_or]
   exact ⟨fun e => by rw [e] at M; split_ifs at M <;> omega,
    fun e => by rw [e] at M; split_ifs at M <;> omega⟩
  exact hδ_congr _ x a3 G M
 have X : ∀ t ∈ Ico 1 r, g t ∈ Ico 1 r := fun t W => by
  let x := (Q t W).choose; have M : δ idx₁ x = t := (Q t W).choose_spec; have ⟨l,u⟩ := mem_Ico.mp W
  have af : idx₁ x ∉ ({0,r} : Finset ℕ) := by dsimp [δ] at M; simp; split_ifs at M <;> omega
  have a0 : idx₂ x ∉ ({0,r} : Finset ℕ) := by
   simpa only [mem_insert,mem_singleton,not_or,← (i x).1,← (i x).2] using af
  rw [← M,D x af]; dsimp [δ]; have := (hi₂ x).1; simp at a0; split_ifs <;> (rw [mem_Ico]; omega)
 have S : ∀ t, 1 ≤ t → t+1 < r → g t < g (t+1) := fun t a4 a5 => by
  have a6 : ∀ (u v : Fin m), u ∈ C₁ ↑t → v ∈ C₁ ↑(r+(t+1)) → g t < g (t+1) := fun u v hu hv => by
    have iu := heq₁ u t (by omega) hu; have iv := heq₁ v (r+(t+1)) (by omega) hv
    have N : idx₁ u ∉ ({0,r} : Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or,iu]; omega
    have O : idx₁ v ∉ ({0,r} : Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or,iv]; omega
    have a8 : idx₂ u ∉ ({0,r} : Finset ℕ) := by
     simpa only [mem_insert,mem_singleton,not_or,← (i u).1,← (i u).2] using N
    have a9 : idx₂ v ∉ ({0,r} : Finset ℕ) := by
     simpa only [mem_insert,mem_singleton,not_or,← (i v).1,← (i v).2] using O
    have aa : q1h L a₁ u v := (A hC₁ idx₁ hi₁ o.1 o.2 rfl u v N O).2.mpr
     (Or.inl ⟨by omega,by omega,by omega⟩)
    have su : idx₂ u < r := (J u N).mp (by omega)
    have sv : ¬ idx₂ v < r := (J v O).not.mp (by omega)
    have h2 := ((A hC₂ idx₂ hi₂ p.1 p.2 K.symm u v a8 a9).2.mp aa).resolve_right
     fun h => sv h.1
    have eu := D u N; have ev := D v O
    simp only [δ,iu,iv,show t < r by omega,show ¬ r+(t+1) < r by omega,
     show r+(t+1)-r = t+1 by omega, su, sv, ↓reduceIte] at eu ev; omega
  by_cases h1 : (C₁ ↑t).Nonempty ∧ (C₁ ↑(r+(t+1))).Nonempty
  · obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h1; exact a6 u v hu hv
  · have ⟨u,hu⟩ : (C₁ ↑(r+t)).Nonempty := by
     rcases hC₁.2.2.2.1 ↑t with h | h
     · rcases hC₁.2.2.2.2.1 ↑(r+t) with h' | h'
       · exact h'
       · exact (h1 ⟨h,by rwa [← Nat.cast_one,← Nat.cast_add,add_assoc] at h'⟩).elim
     · simpa [← Nat.cast_add,add_comm] using h
    have ⟨v,hv⟩ : (C₁ ↑(t+1)).Nonempty := by
     rcases hC₁.2.2.2.1 ↑(t+1) with h | h
     · exact h
     · rcases hC₁.2.2.2.2.1 ↑t with h' | h'
       · exact (h1 ⟨h',by simpa [← Nat.cast_add,add_comm] using h⟩).elim
       · rwa [← Nat.cast_one,← Nat.cast_add] at h'
    have iu := heq₁ u (r+t) (by omega) hu; have iv := heq₁ v (t+1) (by omega) hv
    have N : idx₁ u ∉ ({0,r} : Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or,iu]; omega
    have O : idx₁ v ∉ ({0,r} : Finset ℕ) := by simp only [mem_insert,mem_singleton,not_or,iv]; omega
    have a8 : idx₂ u ∉ ({0,r} : Finset ℕ) := by
     simpa only [mem_insert,mem_singleton,not_or,← (i u).1,← (i u).2] using N
    have a9 : idx₂ v ∉ ({0,r} : Finset ℕ) := by
     simpa only [mem_insert,mem_singleton,not_or,← (i v).1,← (i v).2] using O
    have aa : q1h L a₀ v u := (A hC₁ idx₁ hi₁ o.1 o.2 rfl v u O N).1.mpr
     (Or.inl ⟨by omega,by omega,by omega⟩)
    have su : ¬ idx₂ u < r := (J u N).not.mp (by omega)
    have sv : idx₂ v < r := (J v O).mp (by omega)
    have h2 := ((A hC₂ idx₂ hi₂ p.1 p.2 K.symm v u a9 a8).1.mp aa).resolve_right
     fun h => su h.1
    have eu := D u N; have ev := D v O
    simp only [δ,iu,iv,show t+1 < r by omega,show ¬ r+t < r by omega,
     show r+t-r = t by omega, su, sv, ↓reduceIte] at eu ev; omega
 have aw : ∀ t, 1 ≤ t → t < r → t ≤ g t := by
  intro t; induction t with
  | zero => omega
  | succ t ih =>
   intro _ a5; by_cases ax : t = 0
   · subst ax; exact (mem_Ico.mp (X 1 (mem_Ico.mpr ⟨le_rfl,a5⟩))).1
   · have := ih (by omega) (by omega); have := S t (by omega) a5; omega
 have ay : ∀ d, ∀ t, 1 ≤ t → t+d = r-1 → g t ≤ t := by
  intro d; induction d with
  | zero =>
   intro t a4 hd; have a5 : t = r-1 := by omega
   have := (mem_Ico.mp (X t (mem_Ico.mpr ⟨a4,by omega⟩))).2; omega
  | succ d ih =>
   intro t a4 hd; have := ih (t+1) (by omega) (by omega); have := S t a4 (by omega); omega
 have T : ∀ x, idx₁ x = idx₂ x := fun x => by
  by_cases h0 : idx₁ x = 0
  · exact h0.trans ((i x).1.mp h0).symm
  · by_cases U : idx₁ x = r
    · exact U.trans ((i x).2.mp U).symm
    · have a3 : idx₁ x ∉ ({0,r} : Finset ℕ) := by simp [h0,U]
      have az : δ idx₁ x ∈ Ico 1 r := by
       dsimp [δ]; have := (hi₁ x).1; split_ifs <;> (rw [mem_Ico]; omega)
      have ⟨l,u⟩ := mem_Ico.mp az
      have aA : g (δ idx₁ x) = δ idx₁ x := le_antisymm (ay (r-1 - δ idx₁ x) _ l (by omega))
       (aw _ l u)
      have ag : δ idx₂ x = δ idx₁ x := (D x a3).symm.trans aA
      have hs := J x a3; dsimp [δ] at ag; have := (hi₁ x).1; have := (hi₂ x).1
      split_ifs at ag with c1 c2 c2 <;> [omega; exact absurd (hs.mpr c1) c2; exact absurd (hs.mp c2)
       c1; omega]
 have ah : DihedralGaleEquiv C₁ C₂ := ⟨0,false,fun j => by
  simp only [Bool.false_eq_true,↓reduceIte,zero_add]; have ai := qa E j; ext x
  refine ⟨fun G => ?_,fun G => ?_⟩
  · have e := (T x).trans (heq₂ x j.val ai (by rwa [q4 E])); have h := (hi₁ x).2; rwa [e,q4 E] at h
  · have e := (T x).symm.trans (heq₁ x j.val ai (by rwa [q4 E]))
    have h := (hi₂ x).2; rwa [e,q4 E] at h⟩
 exact q0f hd₁ (q0f ah (q0N hd₂))
private theorem q0O {m r₁ r₂ : ℕ} (e : 5 ≤ m)
 {B₁ : ZMod (2 * r₁) → Finset (Fin m)} {B₂ : ZMod (2 * r₂) → Finset (Fin m)}
 (hB₁ : IsStandardGaleDiagram r₁ B₁) (hB₂ : IsStandardGaleDiagram r₂ B₂)
 (j : q1 r₁ B₁ = q1 r₂ B₂) :
 r₁ = r₂ := by
 have i := q14 e hB₁; have o := q14 e hB₂; dsimp only at i o; rw [j] at i; omega
private theorem q0m {m r : ℕ} (i : 5 ≤ m)
 {B₁ B₂ : ZMod (2 * r) → Finset (Fin m)}
 (hB₁ : IsStandardGaleDiagram r B₁) (hB₂ : IsStandardGaleDiagram r B₂) :
 q1 r B₁ = q1 r B₂ ↔ DihedralGaleEquiv B₁ B₂ := by
 refine ⟨fun o => ?_,qn hB₁.1⟩
 by_cases e : ∀ j : ZMod (2*r), ¬ ((B₁ j).Nonempty ∧ (B₁ (j+(r : ZMod (2*r)))).Nonempty)
 · exact q0A i ⟨hB₁,e⟩ hB₂ o
 · push Not at e
   obtain ⟨j₁,⟨a₀,ha₀⟩,⟨a₁,ha₁⟩⟩ := e; exact q0r i hB₁ hB₂ ha₀ ha₁ o
private theorem q0L {m r : ℕ} (hm : 5 ≤ m)
 {B₀ : ZMod (2 * r) → Finset (Fin m)} (hB₀ : IsStandardGaleDiagram r B₀) :
 {B : ZMod (2 * r) → Finset (Fin m) | DihedralGaleEquiv B₀ B}.ncard = 4 * r := by
 have hr := hB₀.1; have F : 0 < 2*r := by omega
 let A : ZMod (2*r) × Bool → (ZMod (2 * r) → Finset (Fin m)) := fun p j => B₀ (if p.2 then p.1-j
  else p.1+j)
 let G : Finset (ZMod (2*r) × Bool) := qD (2*r) ×ˢ univ; have o : G.card = 4*r := by
  rw [card_product,q18 F,Finset.card_univ,Fintype.card_bool]; omega
 have H : {B : ZMod (2 * r) → Finset (Fin m) | DihedralGaleEquiv B₀ B} = A '' (G : Set (ZMod (2*r) ×
  Bool)) := by
  ext B; simp only [Set.mem_ofPred_eq,Set.mem_image,mem_coe,G,Finset.mem_product,mem_univ, and_true]
  exact ⟨fun ⟨s,b,h⟩ => ⟨(s,b),qx F s,funext fun j => (h j).symm⟩, fun ⟨⟨s,b⟩,_,h⟩ => ⟨s,b,fun j =>
   congrFun h.symm j⟩⟩
 have J : Set.InjOn A (G : Set (ZMod (2*r) × Bool)) := by
  rintro ⟨s₁,b₁⟩ _ ⟨s₂,b₂⟩ _ P
  have K : ∀ (j : ZMod (2*r)), (B₀ j).Nonempty → ∀ k : ZMod (2*r), B₀ k = B₀ j → k = j := fun j
   ⟨a,ha⟩ k hk => by
   by_contra hne; exact disjoint_left.mp (hB₀.2.1 _ _ hne) (hk ▸ ha) ha
  obtain ⟨j₀,hj₀⟩ := hB₀.2.2.1 ⟨0,by omega⟩
  have hj₀_ne : (B₀ j₀).Nonempty := ⟨⟨0,by omega⟩,hj₀⟩
  have i : ∀ j : ZMod (2*r), (B₀ j).Nonempty → (if b₂ then s₂ - (if b₁ then s₁ - j else j-s₁) else
   s₂ + (if b₁ then s₁ - j else j-s₁)) = j := fun j M => by
   let k := if b₁ then s₁ - j else j-s₁
   have Q : (if b₁ then s₁ - k else s₁ + k) = j := by cases b₁ <;> simp [k]
   have S := congrFun P k; dsimp only [A] at S; rw [Q] at S; exact K j M _ S.symm
  have e : ∀ t : ZMod (2*r), (∀ j : ZMod (2*r),(B₀ j).Nonempty → t-j = j) → False := fun t y => by
   have D := y j₀ hj₀_ne; have N := hB₀.2.2.2.2.2 j₀
   obtain ⟨u,T,W⟩ := exists_ne_zero_of_sum_ne_zero
    (ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < 2) N))
   have U : 0 < (B₀ (j₀ + (u : ZMod (2*r)))).card := by omega
   obtain ⟨X,Y⟩ := mem_Ico.mp T; have Z := y (j₀ + (u : ZMod (2*r))) (Finset.card_pos.mp U)
   have E : ((2*u : ℕ) : ZMod (2*r)) = 0 := by
    rw [Nat.cast_mul,cast_ofNat]; linear_combination D-Z
   by_cases V : 2*u < 2*r
   · exact absurd (qb V E) (by omega)
   · have O : ((2*u-2*r : ℕ) : ZMod (2*r)) = 0 := by
      rw [show 2*u = (2*u-2*r)+2*r by omega,Nat.cast_add,
       natCast_self, add_zero] at E
      exact E
     exact absurd (qb (by omega) O) (by omega)
  cases b₁ <;> cases b₂
  · have D := i j₀ hj₀_ne; simp only [Bool.false_eq_true,↓reduceIte] at D
    exact Prod.ext (by linear_combination -D) rfl
  · exfalso; refine e (s₂ + s₁) fun j M => ?_
    have h := i j M; simp only [Bool.false_eq_true,↓reduceIte] at h; linear_combination h
  · exfalso; refine e (s₂ + s₁) fun j M => ?_
    have h := i j M; simp only [Bool.false_eq_true,↓reduceIte] at h; linear_combination h
  · have D := i j₀ hj₀_ne; simp only [↓reduceIte] at D
    exact Prod.ext (by linear_combination -D) rfl
 rw [H,J.ncard_image,Set.ncard_coe_finset,o]
private theorem q0v {m : ℕ} (T : 5 ≤ m) :
 (∀ r : ℕ, 4 * r ∣ standardGaleCount m r) ∧
 (∀ r : ℕ, m < r → standardGaleCount m r = 0) ∧
 cApexFree m (m - 3) = ∑ r ∈ Icc 2 m, standardGaleCount m r / (4 * r) ∧
 ∀ r ∈ Icc 2 m, {L : Set (Finset (Fin m)) | ∃ B : ZMod (2 * r) → Finset (Fin m),
  IsStandardGaleDiagram r B ∧ L = q1 r B}.ncard * (4 * r) = standardGaleCount m r := by
 have i : ∀ r : ℕ, 2 ≤ r → {B : ZMod (2 * r) → Finset (Fin m) | IsStandardGaleDiagram r B}.Finite :=
  fun r j => let _ : Finite (ZMod (2*r)) := (@ZMod.fintype (2*r) ⟨by omega⟩).finite
  Set.toFinite _
 have o : ∀ r : ℕ, 2 ≤ r → {L : Set (Finset (Fin m)) | ∃ B : ZMod (2 * r) → Finset (Fin m),
  IsStandardGaleDiagram r B ∧ L = q1 r B}.ncard*(4*r) = standardGaleCount m r := by
  intro r j; let S : Finset (ZMod (2 * r) → Finset (Fin m)) := (i r j).toFinset
  let Ls : Finset (Set (Finset (Fin m))) := @Finset.image _ _ (Classical.decEq _) (q1 r) S
  have D : (Ls : Set (Set (Finset (Fin m)))) = {L | ∃ B, IsStandardGaleDiagram r B ∧ L = q1 r B} :=
   by
   ext L; simp only [Ls,S,Finset.coe_image,Set.Finite.coe_toFinset,Set.mem_image,Set.mem_ofPred_eq,
    eq_comm]
  have G : ∀ L ∈ Ls, (@Finset.filter _ (fun B => q1 r B = L) (Classical.decPred _) S).card = 4*r :=
   by
   intro L hL; obtain ⟨B₀,hB₀S,rfl⟩ := mem_image.mp hL
   have hB₀ : IsStandardGaleDiagram r B₀ := (Set.Finite.mem_toFinset (i r j)).mp hB₀S
   have K : ((@Finset.filter _ (fun B => q1 r B = q1 r B₀) (Classical.decPred _) S) : Set (ZMod (2 *
    r) → Finset (Fin m))) = {B | DihedralGaleEquiv B₀ B} := by
    ext B; simp only [mem_coe,mem_filter,S,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    exact ⟨fun ⟨E,H⟩ => (q0m T hB₀ E).mp H.symm, fun V => ⟨qG hB₀ V, (qn j V).symm⟩⟩
   rw [← Set.ncard_coe_finset,K,q0L T hB₀]
  have y : S.card = ∑ L ∈ Ls, (@Finset.filter _ (fun B => q1 r B = L) (Classical.decPred _) S).card
   := by
   let _ := Classical.decEq (ZMod (2 * r) → Finset (Fin m))
   rw [← card_biUnion (fun L₁ _ L₂ _ hne => disjoint_left.mpr fun B h1 h2 => hne ((mem_filter.mp
    h1).2.symm.trans (mem_filter.mp h2).2))]
   congr 1; ext B; simp only [mem_biUnion,mem_filter,Ls,mem_image]
   exact ⟨fun E => ⟨_,⟨B,E,rfl⟩,E,rfl⟩,fun ⟨_,_,E,_⟩ => E⟩
  rw [sum_congr rfl G,sum_const,smul_eq_mul] at y; rw [← D,Set.ncard_coe_finset,← y]
  unfold standardGaleCount; rw [← Set.ncard_coe_finset (s := S),Set.Finite.coe_toFinset]
 have A : ∀ r : ℕ, m < r → standardGaleCount m r = 0 := by
  intro r W; unfold standardGaleCount
  suffices hem : {B : ZMod (2 * r) → Finset (Fin m) | IsStandardGaleDiagram r B} = ∅ by
   rw [hem,Set.ncard_empty]
  rw [Set.eq_empty_iff_forall_notMem]; intro B E; have X : 0 < 2*r := by omega
  have M : r ≤ ∑ k ∈ range r, ((B (k : ZMod (2*r))).card+(B (k+r : ℕ)).card) := by
   calc
    r = ∑ _k ∈ range r, 1 := by simp
    _ ≤ _ := sum_le_sum fun k _ => by
     rcases E.2.2.2.1 (k : ZMod (2*r)) with hn | hn
     · have := Finset.card_pos.mpr hn; omega
     · rw [← Nat.cast_add] at hn; have := Finset.card_pos.mpr hn; omega
  have N : ∑ k ∈ range r, ((B (k : ZMod (2*r))).card+(B (k+r : ℕ)).card) = ∑ k ∈ range (2*r), (B (k
   : ZMod (2*r))).card := by
   have O : range (2*r) = range (r+r) := congrArg range (two_mul r)
   rw [sum_add_distrib,O,sum_range_add]
   congr 1; exact sum_congr rfl fun k _ => by rw [add_comm r k]
  have P : ∑ k ∈ range (2*r), (B (k : ZMod (2*r))).card ≤ m := by
   rw [← card_biUnion fun k₁ h₁ k₂ h₂ hne => E.2.1 _ _ fun Y => hne (q3 (mem_range.mp h₁)
    (mem_range.mp h₂) Y)]
   exact (card_le_univ _).trans (by simp)
  omega
 have Q : ∀ r : ℕ, 4*r ∣ standardGaleCount m r := fun r => by
  by_cases j : 2 ≤ r
  · exact ⟨_,by rw [mul_comm,o r j]⟩
  · have Z : standardGaleCount m r = 0 := by
     unfold standardGaleCount
     suffices hem : {B : ZMod (2 * r) → Finset (Fin m) | IsStandardGaleDiagram r B} = ∅ by
      rw [hem,Set.ncard_empty]
     exact Set.eq_empty_iff_forall_notMem.mpr fun B E => j E.1
    rw [Z]; exact dvd_zero _
 refine ⟨Q,A,?_,fun r j => o r (mem_Icc.mp j).1⟩
 let F : ℕ → Finset (Set (Finset (Fin m))) := fun r => if j : 2 ≤ r then @Finset.image _ _
  (Classical.decEq _) (q1 r) (i r j).toFinset
  else ∅
 have e : ∀ r ∈ Icc 2 m, ∀ L, L ∈ F r ↔ ∃ B : ZMod (2 * r) → Finset (Fin m), IsStandardGaleDiagram r
  B ∧ L = q1 r B := by
  intro r j L; have J := (mem_Icc.mp j).1
  simp only [F,dif_pos J,mem_image,Set.Finite.mem_toFinset,Set.mem_ofPred_eq, eq_comm]
 have p : ∀ r ∈ Icc 2 m, (F r).card = standardGaleCount m r/(4*r) := by
  intro r j; have J := (mem_Icc.mp j).1; have hq := o r J
  have U : (F r).card = {L | ∃ B : ZMod (2 * r) → Finset (Fin m),
   IsStandardGaleDiagram r B ∧ L = q1 r B}.ncard := by
   rw [← Set.ncard_coe_finset]; congr 1; ext L; exact e r j L
  rw [← hq,U,Nat.mul_div_cancel _ (by omega : 0 < 4*r)]
 have hU : labelledPolytopeTypesWithApexCount m (m-3) 0 = ((@Finset.biUnion _ _ (Classical.decEq _)
  (Icc 2 m) F : Finset (Set (Finset (Fin m)))) : Set (Set (Finset (Fin m)))) := by
  rw [q0e T]; ext L; simp only [Set.mem_ofPred_eq,mem_coe,mem_biUnion]
  exact ⟨fun ⟨r,j,h⟩ => ⟨r,j,(e r j L).mpr h⟩, fun ⟨r,j,h⟩ => ⟨r,j,(e r j L).mp h⟩⟩
 unfold cApexFree cWithApexCount
 rw [hU,Set.ncard_coe_finset,card_biUnion (fun r₁ h₁ r₂ h₂ hne => disjoint_left.mpr fun L hL1 hL2 =>
  by
   obtain ⟨B₁,hB₁,rfl⟩ := (e r₁ h₁ L).mp hL1; obtain ⟨B₂,hB₂,H⟩ := (e r₂ h₂ _).mp hL2
   exact hne (q0O T hB₁ hB₂ H)),
  sum_congr rfl p]
private theorem qS {d : ℕ} (Q : 2 ≤ d) :
 (∀ z : ℕ, d - 1 ≤ z → cWithApexCount (d + 3) d z = 0) ∧
 (∀ z : ℕ, z < d - 1 → cWithApexCount (d + 3) d z = (d + 3).choose z * cApexFree (d + 3 - z) (d -
  z)) ∧
 c (d + 3) d = ∑ z ∈ range (d - 1), (d + 3).choose z * cApexFree (d + 3 - z) (d - z) := by
 have j : ∀ z : ℕ, d-1 ≤ z → cWithApexCount (d+3) d z = 0 := by
  intro z y; unfold cWithApexCount labelledPolytopeTypesWithApexCount
  rw [Set.ncard_eq_zero,Set.eq_empty_iff_forall_notMem]; rintro _ ⟨⟨x,hx,rfl⟩,hc⟩
  obtain ⟨g,E⟩ := qs hx.1 (by omega : 2 = d+3-(d+1))
  have F := qQ hx E; have o : ∃ i₀ : Fin (d+3), g i₀ ≠ 0 := by
   have A := F.2.2 (fun _ => 1) fun h => by have := congrFun h 0; norm_num at this
   obtain ⟨i₀,hi₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 2) A)
   exact ⟨i₀,fun D => by have := (mem_filter.mp hi₀).2; simp [D,q0] at this⟩
  obtain ⟨i₀,hi₀⟩ := o; let u : Fin 2 → ℝ := q6 (g i₀); have p : u ≠ 0 := fun D => by
   have P := qF hi₀; simp [u,D,q0] at P
  let Sp := univ.filter fun i : Fin (d+3) => 0 < q0 u (g i)
  let Sn := univ.filter fun i : Fin (d+3) => 0 < q0 (-u) (g i)
  let Sz := (Set.toFinite (apexSet (faceLattice x))).toFinset; have P : 2 ≤ Sp.card := F.2.2 u p
  have S : 2 ≤ Sn.card := F.2.2 (-u) (neg_ne_zero.mpr p)
  have G : Sz.card = z := by rw [← Set.ncard_coe_finset,Set.Finite.coe_toFinset,hc]
  have e : ∀ v : Fin 2 → ℝ, q0 (-u) v = -q0 u v := fun v => by
   rw [show -u = (-1 : ℝ) • u by simp,qr]; ring
  have H : Disjoint Sp Sn := disjoint_left.mpr fun i J A => by
   have a := (mem_filter.mp J).2; have b := (mem_filter.mp A).2; rw [e] at b; linarith
  have K : Disjoint (Sp ∪ Sn) (insert i₀ Sz) := disjoint_left.mpr fun i J A => by
   have D : q0 u (g i) = 0 := by
    rcases mem_insert.mp A with M | N
    · rw [M]; exact qc (g i₀)
    · rw [(qf E i).mp ((Set.Finite.mem_toFinset (Set.toFinite (apexSet (faceLattice x)))).mp N)]
      simp [q0]
   rcases mem_union.mp J with h | h
   · have := (mem_filter.mp h).2; linarith
   · have := (mem_filter.mp h).2; rw [e] at this; linarith
  have hi₀_nS : i₀ ∉ Sz := fun N => hi₀ ((qf E i₀).mp ((Set.Finite.mem_toFinset _).mp N))
  have O : ((Sp ∪ Sn) ∪ insert i₀ Sz).card ≤ d+3 := (card_le_univ _).trans (by simp)
  rw [card_union_of_disjoint K,card_union_of_disjoint H,card_insert_of_notMem hi₀_nS, G] at O; omega
 have B : ∀ z : ℕ, z < d-1 → cWithApexCount (d+3) d z = (d+3).choose z*cApexFree (d+3-z) (d-z) :=
  fun z y => q0i (by omega)
 refine ⟨j,B,?_⟩
 rw [q0G (d+3) d,← sum_subset (range_mono (by omega : d-1 ≤ d+4)) fun z _ y => j z (by
  rw [mem_range] at y; omega)]
 exact sum_congr rfl fun z y => B z (mem_range.mp y)
private theorem q0g {n : ℕ} (H : 5 ≤ n) :
 cs n (n - 3) = ∑ r ∈ Icc 2 n, {B : ZMod (2 * r) → Finset (Fin n) | IsSimplicialGaleDiagram r
  B}.ncard / (4 * r) ∧
 ∀ r ∈ Icc 2 n, 4 * r ∣ {B : ZMod (2 * r) → Finset (Fin n) | IsSimplicialGaleDiagram r B}.ncard :=
  by
 have i : ∀ r : ℕ, 2 ≤ r → {B : ZMod (2 * r) → Finset (Fin n) | IsSimplicialGaleDiagram r B}.Finite
  := fun r o => let _ : Finite (ZMod (2*r)) := (@ZMod.fintype (2*r) ⟨by omega⟩).finite
  Set.toFinite _
 have e : ∀ (r : ℕ) {B₁ B₂ : ZMod (2 * r) → Finset (Fin n)}, IsSimplicialGaleDiagram r B₁ →
  DihedralGaleEquiv B₁ B₂ → IsSimplicialGaleDiagram r B₂ := by
  intro r B₁ B₂ ⟨hB₁,hno⟩ M; refine ⟨qG hB₁ M,fun j ⟨⟨a,U⟩,⟨b,V⟩⟩ => ?_⟩
  have W : q19 (q1 r B₁) a b := by
   rw [qn hB₁.1 M]; exact (q8 H (qG hB₁ M) a b).mpr ⟨j,U,V⟩
  obtain ⟨j',ha',hb'⟩ := (q8 H hB₁ a b).mp W; exact hno j' ⟨⟨a,ha'⟩,⟨b,hb'⟩⟩
 have D : ∀ (r : ℕ) (o : 2 ≤ r), (@Finset.image _ _ (Classical.decEq _) (q1 r) (i r
  o).toFinset).card*(4*r) = {B : ZMod (2 * r) → Finset (Fin n) | IsSimplicialGaleDiagram r B}.ncard
  := by
  intro r o; let S := (i r o).toFinset; let Ls := @Finset.image _ _ (Classical.decEq _) (q1 r) S
  have E : ∀ L ∈ Ls, (@Finset.filter _ (fun B => q1 r B = L) (Classical.decPred _) S).card = 4*r :=
   by
   intro L N; obtain ⟨B₀,hB₀S,rfl⟩ := mem_image.mp N
   have hS₀ : IsSimplicialGaleDiagram r B₀ := (Set.Finite.mem_toFinset (i r o)).mp hB₀S
   have P : ((@Finset.filter _ (fun B => q1 r B = q1 r B₀) (Classical.decPred _) S) : Set (ZMod (2 *
    r) → Finset (Fin n))) = {B | DihedralGaleEquiv B₀ B} := by
    ext B; simp only [mem_coe,mem_filter,S,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    exact ⟨fun ⟨hS,K⟩ => (q0m H hS₀.1 hS.1).mp K.symm, fun M => ⟨e r hS₀ M, (qn o M).symm⟩⟩
   rw [← Set.ncard_coe_finset,P,q0L H hS₀.1]
  have p : S.card = ∑ L ∈ Ls, (@Finset.filter _ (fun B => q1 r B = L) (Classical.decPred _) S).card
   := by
   let _ := Classical.decEq (ZMod (2 * r) → Finset (Fin n))
   rw [← card_biUnion (fun L₁ _ L₂ _ hne => disjoint_left.mpr fun B h1 h2 => hne ((mem_filter.mp
    h1).2.symm.trans (mem_filter.mp h2).2))]
   congr 1; ext B; simp only [mem_biUnion,mem_filter,Ls,mem_image]
   exact ⟨fun O => ⟨_,⟨B,O,rfl⟩,O,rfl⟩,fun ⟨_,_,O,_⟩ => O⟩
  rw [sum_congr rfl E,sum_const,smul_eq_mul] at p
  rw [← p,← Set.ncard_coe_finset (s := S),Set.Finite.coe_toFinset]
 let A : ℕ → Finset (Set (Finset (Fin n))) := fun r => if o : 2 ≤ r then @Finset.image _ _
  (Classical.decEq _) (q1 r) (i r o).toFinset else ∅
 have hU : labelledSimplicialTypes n (n-3) = ((@Finset.biUnion _ _ (Classical.decEq _) (Icc 2 n) A :
  Finset (Set (Finset (Fin n)))) : Set (Set (Finset (Fin n)))) := by
  ext L; simp only [mem_coe,mem_biUnion]; constructor
  · rintro ⟨x,Q,hs,rfl⟩; have X : (apexSet (faceLattice x)).ncard = 0 := by
     obtain ⟨g,hg⟩ := qs Q.1 (by omega : 2 = n-(n-3+1))
     rw [Set.ncard_eq_zero,Set.eq_empty_iff_forall_notMem]; intro a U; have h0 := (qf hg a).mp U
     have Y : q03 g {a} := ⟨singleton_nonempty a,fun _ => 1,fun _ _ => zero_lt_one,by simp [h0]⟩
     have hu := (q0q hg).mp hs {a} Y (fun _ => 1) fun b V => by
      rw [mem_singleton.mp V,h0]; simp [q0]
     have := congrFun hu 0; norm_num at this
    have J : faceLattice x ∈ labelledPolytopeTypesWithApexCount n (n-3) 0 := ⟨⟨x,Q,rfl⟩,X⟩
    rw [q0e H] at J; obtain ⟨r,o,B,O,N⟩ := J; obtain ⟨y,hy,_,Z,a0⟩ := q0U H O
    have F : IsSimplicialGaleDiagram r B := a0.mp ((q1m Q hy (N.trans Z.symm)).mp hs)
    refine ⟨r,o,?_⟩; simp only [A,dif_pos (mem_Icc.mp o).1,mem_image,Set.Finite.mem_toFinset]
    exact ⟨B,F,N.symm⟩
  · rintro ⟨r,o,T⟩; have G := (mem_Icc.mp o).1
    simp only [A,dif_pos G,mem_image,Set.Finite.mem_toFinset] at T; obtain ⟨B,F,rfl⟩ := T
    obtain ⟨x,Q,_,N,a1⟩ := q0U H F.1; exact ⟨x,Q,a1.mpr F,N⟩
 refine ⟨?_,fun r o => ⟨_,(D r (mem_Icc.mp o).1).symm.trans (mul_comm _ _)⟩⟩
 unfold cs
 rw [hU,Set.ncard_coe_finset,card_biUnion (fun r₁ h₁ r₂ h₂ hne => disjoint_left.mpr fun L hL1 hL2 =>
  by
   simp only [A,dif_pos (mem_Icc.mp h₁).1,mem_image,Set.Finite.mem_toFinset] at hL1
   simp only [A,dif_pos (mem_Icc.mp h₂).1,mem_image,Set.Finite.mem_toFinset] at hL2
   obtain ⟨B₁,hS₁,rfl⟩ := hL1; obtain ⟨B₂,hS₂,K⟩ := hL2; exact hne (q0O H hS₁.1 hS₂.1 K.symm))]
 refine sum_congr rfl fun r o => ?_
 have G := (mem_Icc.mp o).1; simp only [A,dif_pos G]
 rw [← D r G,Nat.mul_div_cancel _ (by omega : 0 < 4*r)]
private theorem qL : ∀ {n k : ℕ}, n < k → stirlingSecond n k = 0
 | 0, _ + 1, _ => rfl
 | n + 1, k + 1, h => by
  simp only [stirlingSecond, qL (Nat.lt_of_succ_lt_succ h),qL (lt_succ_of_lt (Nat.lt_of_succ_lt_succ
   h)),mul_zero, add_zero]
private theorem qA : ∀ {n : ℕ}, 1 ≤ n → stirlingSecond n 1 = 1
 | 1, _ => rfl
 | n + 2, _ => by
  change stirlingSecond (n + 1) 0 + 1 * stirlingSecond (n + 1) 1 = 1
  rw [qA (succ_le_succ (zero_le n))]; rfl
private theorem q1c : ∀ {n : ℕ}, 1 ≤ n → stirlingSecond n 2 = 2 ^ (n - 1) - 1
 | 1, _ => rfl
 | n + 2, _ => by
  have e := q1c (succ_le_succ (zero_le n)); have i := qA (succ_le_succ (zero_le n))
  have j : 1 ≤ 2^n := Nat.one_le_two_pow
  change stirlingSecond (n+1) 1+2*stirlingSecond (n+1) 2 = 2^(n+1)-1
  rw [i,e,show n.succ-1 = n from rfl,show 2^(n+1) = 2*2^n by ring]; omega
private theorem q0s : ∀ (n k : ℕ), (k + 1) * stirlingSecond n (k + 1) = ∑ j ∈ Icc 1 n, n.choose j *
 stirlingSecond (n - j) k
 | 0, _ => by simp [stirlingSecond]
 | n + 1, k => by
  change (k + 1) * (stirlingSecond n k + (k + 1) * stirlingSecond n (k + 1)) = _
  rw [mul_add, q0s n k, mul_sum]
  have A : ∑ j ∈ Icc 1 (n + 1), (n + 1).choose j * stirlingSecond (n + 1 - j) k = ∑ j ∈ Icc 1 (n +
   1), n.choose (j - 1) * stirlingSecond (n - (j - 1)) k + ∑ j ∈ Icc 1 (n + 1), n.choose j *
   stirlingSecond (n + 1 - j) k := by
   rw [← sum_add_distrib]; refine sum_congr rfl fun j e => ?_
   rcases j with _ | j'
   · simp at e
   · rw [choose_succ_succ,Nat.add_sub_cancel,add_mul]
     have : n+1-(j'+1) = n-j' := Nat.succ_sub_succ n j'; rw [this]
  rw [A]
  have D : ∑ j ∈ Icc 1 (n+1), n.choose (j-1)*stirlingSecond (n-(j-1)) k = stirlingSecond n k + ∑ j ∈
   Icc 1 n, n.choose j*stirlingSecond (n-j) k := by
   have p : ∑ j ∈ Icc 1 (n+1), n.choose (j-1)*stirlingSecond (n-(j-1)) k = ∑ i ∈ range (n+1),
    n.choose i*stirlingSecond (n-i) k := sum_bij (fun j _ => j-1)
     (fun j e => mem_range.mpr (by have := mem_Icc.mp e; omega))
     (fun a E b F h => by
      have := mem_Icc.mp E; have := mem_Icc.mp F; omega)
     (fun i B => ⟨i+1,mem_Icc.mpr ⟨by omega,by have := mem_range.mp B; omega⟩, Nat.add_sub_cancel i
      1⟩)
     (fun _ _ => rfl)
   rw [p,Finset.sum_range_succ',choose_zero_right,Nat.sub_zero,one_mul,add_comm]; congr 1
   exact sum_bij (fun i _ => i+1)
    (fun i B => mem_Icc.mpr ⟨by omega,by have := mem_range.mp B; omega⟩)
    (fun _ _ _ _ h => Nat.succ.inj h)
    (fun j e => ⟨j-1,mem_range.mpr (by have := mem_Icc.mp e; omega), by
     have := mem_Icc.mp e; omega⟩)
    (fun _ _ => rfl)
  have G : ∑ j ∈ Icc 1 (n+1), n.choose j*stirlingSecond (n+1-j) k = k*stirlingSecond n k + ∑ j ∈ Icc
   1 n, (k*(n.choose j*stirlingSecond (n-j) k)) := by
   have o : ∑ j ∈ Icc 1 (n+1), n.choose j*stirlingSecond (n+1-j) k = ∑ j ∈ Icc 1 n, n.choose
    j*stirlingSecond (n-j+1) k := by
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),choose_eq_zero_of_lt (lt_succ_self n), zero_mul,
     add_zero]
    exact sum_congr rfl fun j e => by
     rw [show n+1-j = n-j+1 by have := mem_Icc.mp e; omega]
   rw [o]; rcases k with _ | k'
   · simp [stirlingSecond]
   · have y : ∑ j ∈ Icc 1 n, n.choose j*stirlingSecond (n-j+1) (k'+1) = ∑ j ∈ Icc 1 n, n.choose
      j*stirlingSecond (n-j) k' + ∑ j ∈ Icc 1 n, (k'+1)*(n.choose j*stirlingSecond (n-j) (k'+1)) :=
      by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by simp only [stirlingSecond]; ring
     rw [y,← q0s n k']
  rw [D,G]
  have H : ∑ j ∈ Icc 1 n, n.choose j*stirlingSecond (n-j) k + ∑ j ∈ Icc 1 n, k*(n.choose
   j*stirlingSecond (n-j) k) = ∑ j ∈ Icc 1 n, (k+1)*(n.choose j*stirlingSecond (n-j) k) := by
   rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  linarith
private def qj (m a b : ℕ) : Finset (Fin m → Fin (a + b)) := univ.filter fun f => ∀ t : Fin (a+b),
 (if t.1 < a then 2 else 1) ≤ (univ.filter fun i => f i = t).card
private theorem q1f (m a b c : ℕ) (hc : 1 ≤ c) :
 (univ.filter fun f : Fin m → Fin (a + b + 1) => (∀ t : Fin (a + b), (if t.1 < a then 2 else 1) ≤
  (univ.filter fun i => f i = t.castSucc).card) ∧ c ≤ (univ.filter fun i => f i = Fin.last (a +
  b)).card).card =
 ∑ j ∈ Icc c m, m.choose j * (qj (m - j) a b).card := by
 let All := univ.filter fun f : Fin m → Fin (a+b+1) => (∀ t : Fin (a+b),(if t.1 < a then 2 else 1) ≤
  (univ.filter fun i => f i = t.castSucc).card) ∧ c ≤ (univ.filter fun i => f i = Fin.last
  (a+b)).card
 let D : Finset (Fin m) → Finset (Fin m → Fin (a+b+1)) := fun T => All.filter fun f => (univ.filter
  fun i => f i = Fin.last (a+b)) = T
 let Ts : Finset (Finset (Fin m)) := univ.filter fun T => c ≤ T.card
 have E : All.card = ∑ T ∈ Ts, (D T).card := by
  rw [← card_biUnion fun T₁ _ T₂ _ hne => disjoint_left.mpr fun f K M => hne ((mem_filter.mp
   K).2.symm.trans (mem_filter.mp M).2)]
  congr 1; ext f; simp only [mem_biUnion,D,Ts,mem_filter,mem_univ,true_and]
  exact ⟨fun J => ⟨_,(mem_filter.mp J).2.2,J,rfl⟩,fun ⟨_,_,J,_⟩ => J⟩
 have N : ∀ T ∈ Ts, (D T).card = (qj (m-T.card) a b).card := by
  intro T _; have V : Tᶜ.card = m-T.card := by rw [card_compl,Fintype.card_fin]
  let e : Fin (m-T.card) ≃ {i : Fin m // i ∈ Tᶜ} := (Fintype.equivFinOfCardEq (by
   rw [Fintype.card_coe,V])).symm
  let o : (Fin (m-T.card) → Fin (a+b)) → (Fin m → Fin (a+b+1)) := fun g i => if B : i ∈ T then
   Fin.last (a+b)
   else (g (e.symm ⟨i,mem_compl.mpr B⟩)).castSucc
  symm; refine card_bij (fun g _ => o g) ?_ ?_ ?_
  · intro g hg; have W := (mem_filter.mp hg).2
    have A : (univ.filter fun i => o g i = Fin.last (a+b)) = T := by
     ext i; simp only [mem_filter,mem_univ,true_and,o]; split_ifs with B
     · simp [B]
     · simp [B,Fin.castSucc_ne_last]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨fun t => ?_,?_⟩⟩, A⟩
    · have F : (univ.filter fun i => o g i = t.castSucc).card = (univ.filter fun u => g u = t).card
       := (card_bij (fun u _ => (e u).1) (fun u X => mem_filter.mpr ⟨mem_univ _,by
         dsimp only [o]; rw [dif_neg (mem_compl.mp (e u).2),Equiv.symm_apply_apply, (mem_filter.mp
          X).2]⟩)
        (fun u₁ _ u₂ _ h => e.injective (Subtype.ext h))
        (fun i B => by
         have y := (mem_filter.mp B).2; have p : i ∉ T := fun ht => by
          dsimp only [o] at y; rw [dif_pos ht] at y; exact (Fin.castSucc_ne_last t).symm y
         refine ⟨e.symm ⟨i,mem_compl.mpr p⟩,mem_filter.mpr ⟨mem_univ _,?_⟩, by simp⟩
         dsimp only [o] at y; rw [dif_neg p] at y; exact Fin.castSucc_inj.mp y)).symm
      rw [F]; exact W t
    · rw [A]; exact (mem_filter.mp (by assumption : T ∈ Ts)).2
  · intro g₁ _ g₂ _ heq; funext u; have p : (e u).1 ∉ T := mem_compl.mp (e u).2
    have O := congrFun heq (e u).1; have K : o g₁ (e u).1 = (g₁ u).castSucc := by simp [o,p]
    have M : o g₂ (e u).1 = (g₂ u).castSucc := by simp [o,p]
    rw [K,M] at O; exact Fin.castSucc_inj.mp O
  · intro f J; obtain ⟨Y,G⟩ := mem_filter.mp J; have Z := (mem_filter.mp Y).2.1
    have H : ∀ u : Fin (m-T.card), f (e u).1 ≠ Fin.last (a+b) := fun u h => by
     have a0 : (e u).1 ∈ univ.filter (fun j => f j = Fin.last (a+b)) := mem_filter.mpr ⟨mem_univ
      _,h⟩
     have P : (e u).1 ∈ T := G ▸ a0; exact mem_compl.mp (e u).2 P
    let g : Fin (m-T.card) → Fin (a+b) := fun u => ⟨(f (e u).1).1,Nat.lt_of_le_of_ne
     (le_sub_one_of_lt (f (e u).1).2) fun h => H u (Fin.ext h)⟩
    have a5 : ∀ u, (g u).castSucc = f (e u).1 := fun u => Fin.ext rfl
    have a1 : o g = f := funext fun i => by
     dsimp only [o]; split_ifs with B
     · have a2 : i ∈ univ.filter (fun j => f j = Fin.last (a+b)) := by rwa [G]
       exact (mem_filter.mp a2).2.symm
     · exact Fin.ext (by simp [g])
    refine ⟨g,mem_filter.mpr ⟨mem_univ _,fun t => ?_⟩,a1⟩
    have F : (univ.filter fun u => g u = t).card = (univ.filter fun i => f i = t.castSucc).card :=
     card_bij (fun u _ => (e u).1)
      (fun u X => mem_filter.mpr ⟨mem_univ _,by
       have a3 := (mem_filter.mp X).2; exact Fin.ext (by simpa [g] using congrArg Fin.val a3)⟩)
      (fun u₁ _ u₂ _ h => e.injective (Subtype.ext h))
      (fun i B => by
       have Q := (mem_filter.mp B).2; have p : i ∉ T := fun ht => by
        have hT : i ∈ univ.filter (fun j => f j = Fin.last (a+b)) := by
         rwa [G]
        exact Fin.castSucc_ne_last t (Q.symm.trans (mem_filter.mp hT).2)
       exact ⟨e.symm ⟨i,mem_compl.mpr p⟩,mem_filter.mpr ⟨mem_univ _,Fin.ext (by simp [g,Q])⟩, by
        simp⟩)
    rw [F]; exact Z t
 have _ := hc; rw [E,sum_congr rfl N]
 have S : ∑ T ∈ Ts, (qj (m-T.card) a b).card = ∑ j ∈ Icc c m, ∑ _T ∈ (univ.filter fun T : Finset
  (Fin m) => T.card = j), (qj (m-j) a b).card := by
  have U : Ts = (Icc c m).biUnion
   (fun j => univ.filter fun T : Finset (Fin m) => T.card = j) := by
   ext T; simp only [Ts,mem_biUnion,mem_Icc,mem_filter,mem_univ, true_and]
   exact ⟨fun h => ⟨T.card,⟨h,(card_le_univ T).trans (by simp)⟩,rfl⟩, fun ⟨_,h,he⟩ => he ▸ h.1⟩
  rw [U,sum_biUnion fun j₁ _ j₂ _ hne => disjoint_left.mpr fun T K M => hne ((mem_filter.mp
   K).2.symm.trans (mem_filter.mp M).2)]
  exact sum_congr rfl fun j _ => sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2]
 rw [S]; refine sum_congr rfl fun j _ => ?_
 have a4 : (univ.filter fun T : Finset (Fin m) => T.card = j) = (univ : Finset (Fin m)).powersetCard
  j := by
  ext T; simp [mem_powersetCard]
 rw [sum_const,smul_eq_mul,a4,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
private theorem q0P (m a b : ℕ) :
 (qj m a (b + 1)).card = ∑ j ∈ Icc 1 m, m.choose j * (qj (m - j) a b).card := by
 rw [← q1f m a b 1 le_rfl]; congr 1; ext f; simp only [qj,mem_filter,mem_univ,true_and]
 refine ⟨fun h => ⟨fun t => by simpa [Nat.add_assoc] using h t.castSucc,
  by simpa [Fin.last,show ¬ a+b < a by omega] using h (Fin.last (a+b))⟩,
  fun ⟨h1,h2⟩ t => ?_⟩
 rcases Fin.lastCases (motive := fun t => t = Fin.last (a+b) ∨ ∃ s : Fin (a+b), t = s.castSucc)
  (Or.inl rfl) (fun s => Or.inr ⟨s,rfl⟩) t with rfl | ⟨s,rfl⟩
 · simpa [Fin.last,show ¬ a+b < a by omega] using h2
 · exact h1 s
private theorem q1z (m a : ℕ) :
 (qj m (a + 1) 0).card = ∑ j ∈ Icc 2 m, m.choose j * (qj (m - j) a 0).card := by
 rw [← q1f m a 0 2 (by norm_num)]; have D : a+1+0 = a+0+1 := by omega
 let e : Fin (a+1+0) ≃ Fin (a+0+1) := finCongr D; refine card_bij (fun f _ i => e (f i)) ?_ ?_ ?_
 · intro f E; have y := (mem_filter.mp E).2; refine mem_filter.mpr ⟨mem_univ _,fun t => ?_,?_⟩
   · have := y (e.symm t.castSucc); have o : (e.symm t.castSucc).1 < a+1 := by dsimp [e]; omega
     have p : t.1 < a := by omega
     simp only [o,p,↓reduceIte] at this ⊢
     refine le_of_le_of_eq this (congrArg Finset.card ?_); ext i
     simp only [mem_filter,mem_univ,true_and]
     exact ⟨fun h => by rw [h,Equiv.apply_symm_apply],
      fun h => by rw [← h,Equiv.symm_apply_apply]⟩
   · have := y (e.symm (Fin.last (a+0)))
     have o : (e.symm (Fin.last (a+0))).1 < a+1 := by dsimp [e]; omega
     simp only [o,↓reduceIte] at this; refine le_of_le_of_eq this (congrArg Finset.card ?_); ext i
     simp only [mem_filter,mem_univ,true_and]
     exact ⟨fun h => by rw [h,Equiv.apply_symm_apply],
      fun h => by rw [← h,Equiv.symm_apply_apply]⟩
 · intro f₁ _ f₂ _ h; funext i; exact e.injective (congrFun h i)
 · intro g F; obtain ⟨G,H⟩ := (mem_filter.mp F).2
   refine ⟨fun i => e.symm (g i),mem_filter.mpr ⟨mem_univ _,fun t => ?_⟩, funext fun i =>
    Equiv.apply_symm_apply e (g i)⟩
   have p : t.1 < a+1 := by omega
   simp only [p,↓reduceIte]; by_cases o : t.1 < a
   · have B := G ⟨t.1,by omega⟩
     simp only [o,↓reduceIte] at B; refine le_of_le_of_eq B (congrArg Finset.card ?_); ext i
     simp only [mem_filter,mem_univ,true_and]
     exact ⟨fun h => by simpa [e] using congrArg e h,
      fun h => e.injective (by simpa [e] using h)⟩
   · convert H using 1; congr 1; ext i; simp only [mem_filter,mem_univ,true_and]
     have A : e t = Fin.last (a+0) := Fin.ext (by dsimp [e]; omega)
     exact ⟨fun h => by rw [← A,← h,Equiv.apply_symm_apply],
      fun h => e.injective (by rw [Equiv.apply_symm_apply,h,A])⟩
private theorem q0k (m : ℕ) :
 (qj m 0 0).card = if m = 0 then 1 else 0 := by
 rcases m with _ | m'
 · simp only [↓reduceIte,qj]; have : (univ : Finset (Fin 0 → Fin 0)).card = 1 := by simp
   convert this; ext f; simp
 · simp only [succ_ne_zero,↓reduceIte,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
   exact fun f _ => Fin.elim0 (f 0)
private theorem qC (m : ℕ) : ∀ b : ℕ, (qj m 0 b).card = b.factorial * stirlingSecond m b
 | 0 => by rcases m with _ | m' <;> simp [q0k, stirlingSecond]
 | b + 1 => by
  rw [q0P, factorial_succ,mul_comm (b + 1) b.factorial, mul_assoc, q0s, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [qC (m - j) b]; ring
private theorem q0c {m N : ℕ} (S F : Finset (ZMod N)) (P : F ⊆ S) :
 {B : ZMod N → Finset (Fin m) |
  (∀ j₁ j₂ : ZMod N, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
  (∀ i : Fin m, ∃ j : ZMod N, i ∈ B j) ∧
  (∀ j : ZMod N, (B j).Nonempty ↔ j ∈ S) ∧
  (∀ j ∈ F, 2 ≤ (B j).card)}.ncard =
 (qj m F.card (S \ F).card).card := by
 let a := F.card; let b := (S \ F).card
 let Q : Fin a ≃ {j : ZMod N // j ∈ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
 let T : Fin b ≃ {j : ZMod N // j ∈ S \ F} := (Fintype.equivFinOfCardEq (Fintype.card_coe (S \
  F))).symm
 let e : Fin (a+b) → ZMod N := fun t => if h : t.1 < a then (Q ⟨t.1,h⟩).1 else (T ⟨t.1-a,by
  omega⟩).1
 have A : ∀ t, e t ∈ S := fun t => by
  dsimp only [e]; split_ifs with h
  · exact P (Q ⟨t.1,h⟩).2
  · exact (Finset.mem_sdiff.mp (T ⟨t.1-a,by omega⟩).2).1
 have y : ∀ t, e t ∈ F ↔ t.1 < a := fun t => by
  dsimp only [e]; split_ifs with h
  · simp [h,(Q ⟨t.1,h⟩).2]
  · simp [h,(Finset.mem_sdiff.mp (T ⟨t.1-a,by omega⟩).2).2]
 have p : Injective e := fun t₁ t₂ he => by
  have H : t₁.1 < a ↔ t₂.1 < a := by rw [← y,← y,he]
  by_cases O : t₁.1 < a
  · have U := H.mp O; simp only [e,O,U,↓reduceDIte] at he
    exact Fin.ext (Fin.mk.inj (Q.injective (Subtype.ext he)))
  · have U : ¬ t₂.1 < a := fun h => O (H.mpr h); simp only [e,O,U,↓reduceDIte] at he
    have := Fin.mk.inj (T.injective (Subtype.ext he)); apply Fin.ext; omega
 have o : ∀ j ∈ S, ∃ t : Fin (a+b), e t = j := fun j G => by
  by_cases hF : j ∈ F
  · let u := Q.symm ⟨j,hF⟩; exact ⟨⟨u.1,by omega⟩,by simp [e,u.2,u]⟩
  · let u := T.symm ⟨j,Finset.mem_sdiff.mpr ⟨G,hF⟩⟩
    exact ⟨⟨a+u.1,by omega⟩,by simp [e,show ¬ a+u.1 < a by omega,u]⟩
 let D : (Fin m → Fin (a+b)) → (ZMod N → Finset (Fin m)) := fun f j => univ.filter fun i => e (f i)
  = j
 have V : {B : ZMod N → Finset (Fin m) |
  (∀ j₁ j₂,j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧ (∀ i,∃ j,i ∈ B j) ∧
  (∀ j,(B j).Nonempty ↔ j ∈ S) ∧ (∀ j ∈ F,2 ≤ (B j).card)} =
  D '' (qj m a b : Set (Fin m → Fin (a+b))) := by
  ext B; simp only [Set.mem_ofPred_eq,Set.mem_image,mem_coe]; constructor
  · rintro ⟨K,W,E,a0⟩; have M : ∀ i : Fin m, ∃ t : Fin (a+b), i ∈ B (e t) := fun i => by
     obtain ⟨j,G⟩ := W i; obtain ⟨t,rfl⟩ := o j ((E j).mp ⟨i,G⟩); exact ⟨t,G⟩
    let f : Fin m → Fin (a+b) := fun i => (M i).choose; have J : D f = B := funext fun j => by
     ext i; simp only [D,mem_filter,mem_univ,true_and]
     exact ⟨fun h => h ▸ (M i).choose_spec,fun h => by
      by_contra hne; exact disjoint_left.mp (K _ _ hne) (M i).choose_spec h⟩
    refine ⟨f,mem_filter.mpr ⟨mem_univ _,fun t => ?_⟩,J⟩
    have a1 : (univ.filter fun i => f i = t) = B (e t) := by
     rw [← J]; ext i; simp [D,p.eq_iff]
    rw [a1]; split_ifs with h
    · exact a0 _ ((y t).mpr h)
    · exact Finset.card_pos.mpr ((E _).mpr (A t))
  · rintro ⟨f,hf,rfl⟩; have X := (mem_filter.mp hf).2
    have Y : ∀ t, D f (e t) = univ.filter fun i => f i = t := fun t => by
     ext i; simp [D,p.eq_iff]
    refine ⟨fun j₁ j₂ hne => disjoint_left.mpr fun i O U => hne ((mem_filter.mp O).2.symm.trans
     (mem_filter.mp U).2), fun i => ⟨e (f i),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩, fun j => ⟨fun ⟨i,hi⟩
     => (mem_filter.mp hi).2 ▸ A (f i), fun G => by
       obtain ⟨t,rfl⟩ := o j G; rw [Y]
       exact Finset.card_pos.mp (lt_of_lt_of_le (by split_ifs <;> norm_num) (X t))⟩,
     fun j G => by
      obtain ⟨t,rfl⟩ := o j (P G); rw [Y]; have := X t; rwa [if_pos ((y t).mp G)] at this⟩
 have Z : Set.InjOn D (qj m a b : Set (Fin m → Fin (a+b))) := fun f₁ _ f₂ _ heq => funext fun i => p
  (by
   have : i ∈ D f₂ (e (f₁ i)) := heq ▸ mem_filter.mpr ⟨mem_univ _,rfl⟩
   exact (mem_filter.mp this).2.symm)
 rw [V,Z.ncard_image,Set.ncard_coe_finset]
private theorem q0E {A B : ℕ → ℝ} {x SA SB : ℝ}
 (K : HasSum (fun m => A m * x ^ m / (m.factorial : ℝ)) SA)
 (M : HasSum (fun m => B m * x ^ m / (m.factorial : ℝ)) SB)
 (i : Summable fun m => ‖A m * x ^ m / (m.factorial : ℝ)‖)
 (o : Summable fun m => ‖B m * x ^ m / (m.factorial : ℝ)‖) :
 HasSum (fun m => (∑ j ∈ range (m + 1), (m.choose j : ℝ) * A j * B (m - j)) * x ^ m / (m.factorial :
  ℝ)) (SA * SB) := by
 have e : Summable fun m : ℕ => ∑ ij ∈ antidiagonal m, (A ij.1*x^ij.1/(ij.1.factorial : ℝ)) * (B
  ij.2*x^ij.2/(ij.2.factorial : ℝ)) := Summable.of_norm (by
   have y := summable_sum_mul_antidiagonal_of_summable_norm'
    (f := fun m => ‖A m*x^m/(m.factorial : ℝ)‖)
    (g := fun m => ‖B m*x^m/(m.factorial : ℝ)‖)
    (by simpa only [norm_norm] using i) i (by simpa only [norm_norm] using o) o
   exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)) y)
 have D : HasSum (fun m : ℕ => ∑ ij ∈ antidiagonal m, (A ij.1*x^ij.1/(ij.1.factorial : ℝ)) * (B
  ij.2*x^ij.2/(ij.2.factorial : ℝ))) (SA*SB) := by
  rw [← K.tsum_eq,← M.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm i o]
  exact e.hasSum
 refine D.congr_fun fun m => ?_
 rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul,sum_div]
 refine sum_congr rfl fun j N => ?_
 have p : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp N)
 have E : (m.choose j : ℝ)*(j.factorial : ℝ)*((m-j).factorial : ℝ) = (m.factorial : ℝ) := by
  exact_mod_cast choose_mul_factorial_mul_factorial p
 have F : (j.factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero j)
 have G : ((m-j).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
 have H : (m.factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero m)
 have J : x^m = x^j*x^(m-j) := by rw [← pow_add,Nat.add_sub_of_le p]
 rw [J]; field_simp [F,G,H]; linear_combination A j*B (m-j)*x^j*x^(m-j)*E
private theorem qV (x : ℝ) :
 HasSum (fun m : ℕ => x ^ m / (m.factorial : ℝ)) (exp x) := by
 rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
private theorem q0S (x : ℝ) :
 HasSum (fun m : ℕ => (if 1 ≤ m then (1 : ℝ) else 0) * x ^ m / (m.factorial : ℝ))
  (exp x - 1) := by
 have e : HasSum (fun m : ℕ => (if m = 0 then (1 : ℝ) else 0)*x^m/(m.factorial : ℝ)) 1 := by
  simpa using hasSum_single (α := ℝ) 0
   (f := fun m : ℕ => (if m = 0 then (1 : ℝ) else 0)*x^m/(m.factorial : ℝ))
   (fun m i => by simp [i])
 simpa using ((qV x).sub e).congr_fun fun m => by
  rcases m with _ | m' <;> simp
private theorem q1L (x : ℝ) :
 HasSum (fun m : ℕ => (if 2 ≤ m then (1 : ℝ) else 0) * x ^ m / (m.factorial : ℝ))
  (exp x - 1 - x) := by
 have e : HasSum (fun m : ℕ => (if m = 1 then (1 : ℝ) else 0)*x^m/(m.factorial : ℝ)) x := by
  convert hasSum_single (α := ℝ) 1 (f := fun m : ℕ => (if m = 1 then (1 : ℝ) else
   0)*x^m/(m.factorial : ℝ)) (fun m i => by simp [i]) using 1
  simp
 exact ((q0S x).sub e).congr_fun fun m => by
  rcases m with _ | _ | m' <;> simp
private theorem qM {c : ℕ → ℝ} (e : ∀ m, 0 ≤ c m) (x : ℝ) (m : ℕ) :
 ‖c m * x ^ m / (m.factorial : ℝ)‖ = c m * |x| ^ m / (m.factorial : ℝ) := by
 have i : (0 : ℝ) ≤ (m.factorial : ℝ) := cast_nonneg _
 rw [norm_eq_abs,abs_div,abs_mul,abs_pow,abs_of_nonneg (e m),abs_of_nonneg i]
private theorem qR (a b : ℕ) (x : ℝ) :
 HasSum (fun m : ℕ => ((qj m a b).card : ℝ) * x ^ m / (m.factorial : ℝ))
  ((exp x - 1 - x) ^ a * (exp x - 1) ^ b) := by
 have i : ∀ k : ℕ, ∀ y : ℝ, HasSum (fun m : ℕ => ((qj m k 0).card : ℝ)*y^m/(m.factorial : ℝ))
   ((exp y-1-y)^k) := by
  intro k; induction k with
  | zero =>
   intro y; simp only [pow_zero]
   convert hasSum_single (α := ℝ) 0
    (f := fun m : ℕ => ((qj m 0 0).card : ℝ)*y^m/(m.factorial : ℝ))
    (fun m p => by simp [q0k,p]) using 1
   simp [q0k]
  | succ k' ih =>
   intro y
   have e := q0E (q1L y) (ih y)
    ((q1L |y|).summable.congr fun m => (qM (c := fun k => if 2 ≤ k then 1 else 0) (fun k => by
     split_ifs <;> norm_num) y m).symm)
    ((ih |y|).summable.congr fun m => (qM (fun _ => cast_nonneg _) y m).symm)
   rw [_root_.pow_succ']; refine e.congr_fun fun m => ?_
   congr 2; rw [q1z,cast_sum]; symm; have o : (range (m+1)).filter (fun j => 2 ≤ j) = Icc 2 m := by
    ext j; simp only [mem_filter,mem_range,mem_Icc]; omega
   rw [← o,sum_filter]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
 revert x; induction b with
 | zero => exact fun x => by simpa using i a x
 | succ b' ih =>
  intro x
  have e := q0E (q0S x) (ih x)
   ((q0S |x|).summable.congr fun m => (qM (c := fun k => if 1 ≤ k then 1 else 0) (fun k => by
    split_ifs <;> norm_num) x m).symm)
   ((ih |x|).summable.congr fun m => (qM (fun _ => cast_nonneg _) x m).symm)
  rw [_root_.pow_succ',show (exp x-1-x)^a*((exp x-1)*(exp x-1)^b') = (exp x-1)*((exp x-1-x)^a*(exp
   x-1)^b') by ring]
  refine e.congr_fun fun m => ?_
  congr 2; rw [q0P,cast_sum]; symm; have o : (range (m+1)).filter (fun j => 1 ≤ j) = Icc 1 m := by
   ext j; simp only [mem_filter,mem_range,mem_Icc]; omega
  rw [← o,sum_filter]; exact sum_congr rfl fun j _ => by split_ifs <;> simp
private theorem qH (k : ℕ) (x : ℝ) :
 HasSum (fun m : ℕ => ((k.factorial * stirlingSecond m k : ℕ) : ℝ) * x ^ m / (m.factorial : ℝ))
  ((exp x - 1) ^ k) := by
 simpa [qC] using qR 0 k x
private theorem qk (p q : ℕ) (x : ℝ) :
 HasSum (fun m : ℕ => ((m.descFactorial p * (q.factorial * stirlingSecond (m - p) q) : ℕ) : ℝ) * x ^
  m / (m.factorial : ℝ))
  (x ^ p * (exp x - 1) ^ q) := by
 have y := (qH q x).mul_left (x^p); rw [← hasSum_nat_add_iff' p,sum_eq_zero (fun i A => by
  rw [descFactorial_eq_zero_iff_lt.mpr (mem_range.mp A),zero_mul,Nat.cast_zero, zero_mul,
   zero_div]), sub_zero]
 refine y.congr_fun fun t => ?_
 have e : ((t+p).descFactorial p : ℝ)*(t.factorial : ℝ) = ((t+p).factorial : ℝ) := by
  have h := factorial_mul_descFactorial (Nat.le_add_left p t)
  rw [Nat.add_sub_cancel] at h; rw [mul_comm]; exact_mod_cast h
 have o : (t.factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero t)
 have j : ((t+p).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
 rw [Nat.add_sub_cancel,Nat.cast_mul,pow_add]; field_simp [o,j]
 linear_combination ((q.factorial*stirlingSecond t q : ℕ) : ℝ)*x^t*x^p*e
private theorem q25 {a b : ℕ → ℝ} {A B x : ℝ}
 (e : HasSum (fun k => a k * x ^ k / (k.factorial : ℝ)) A)
 (i : HasSum (fun k => b k * x ^ k / (k.factorial : ℝ)) B) :
 HasSum (fun k => ((a k + b k) / (k.factorial : ℝ)) * x ^ k) (A + B) :=
 (e.add i).congr_fun fun k => by ring
private theorem q1Z {a b c : ℕ → ℝ} {A B C x : ℝ}
 (e : HasSum (fun k => a k * x ^ k / (k.factorial : ℝ)) A)
 (i : HasSum (fun k => b k * x ^ k / (k.factorial : ℝ)) B)
 (j : HasSum (fun k => c k * x ^ k / (k.factorial : ℝ)) C) :
 HasSum (fun k => ((a k + b k + c k) / (k.factorial : ℝ)) * x ^ k) (A + B + C) :=
 ((e.add i).add j).congr_fun fun k => by ring
private theorem q0j {f g : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
 (h : ∀ x : ℝ, |x| < δ → ∃ S : ℝ, HasSum (fun m => f m * x ^ m) S ∧ HasSum (fun m => g m * x ^ m) S)
  :
 ∀ m : ℕ, f m = g m := by
 let d : ℕ → ℝ := fun m => f m-g m
 have F : ∀ x : ℝ, |x| < δ → HasSum (fun m => d m*x^m) 0 := fun x V => by
  obtain ⟨S,W,X⟩ := h x V; simpa [d,sub_mul] using W.sub X
 let r : ℝ := δ / 2; have O : 0 < r := half_pos hδ; have y : Summable fun m : ℕ => |d m| * r^m := by
  let r₁ : ℝ := 3 * δ / 4; have G : 0 < r₁ := by positivity
  have i := (F r₁ (by rw [abs_of_pos G]; dsimp [r₁]; linarith)).summable.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at i; obtain ⟨N,Y⟩ := i 1 zero_lt_one
  have D : Summable fun m : ℕ => (2/3 : ℝ)^m := summable_geometric_of_lt_one (by norm_num) (by
   norm_num)
  refine Summable.of_norm_bounded_eventually_nat (g := fun m => (2/3 : ℝ)^m) D ?_
  rw [eventually_atTop]; refine ⟨N,fun m Z => ?_⟩
  have U : |d m| * r₁ ^ m ≤ 1 := by
   have := (Y m Z).le; simpa [Real.dist_eq,abs_mul,abs_of_pos G] using this
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg O.le m)),show r = r₁ * (2/3) by
   dsimp [r,r₁]; ring, mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (by norm_num) m) U
 suffices hall : ∀ m : ℕ, d m = 0 from fun m => sub_eq_zero.mp (hall m)
 intro m; induction m using Nat.strong_induction_on with
 | h m ih =>
  let C : ℝ := ∑' k : ℕ, |d (k+(m+1))| * r^k
  have E : Summable fun k : ℕ => |d (k+(m+1))| * r^k := by
   have hs := (summable_nat_add_iff (m+1)).mpr y
   exact ((hs.mul_right ((r^(m+1))⁻¹)).congr fun k => by
    rw [pow_add,mul_assoc,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ O.ne'),mul_one])
  have H : 0 ≤ C := tsum_nonneg fun k => mul_nonneg (abs_nonneg _) (pow_nonneg O.le k)
  have A : ∀ x : ℝ, 0 < x → x ≤ r → |d m| ≤ x*C := fun x e J => by
   have hxδ : |x| < δ := by rw [abs_of_pos e]; dsimp [r] at J; linarith
   have K := (hasSum_nat_add_iff' (m+1)).mpr (F x hxδ)
   rw [sum_range_succ,sum_eq_zero (fun j hj => by
    rw [ih j (mem_range.mp hj),zero_mul]), zero_add, zero_sub] at K
   have P : d m*x^m = -(∑' k : ℕ,d (k+(m+1))*x^(k+(m+1))) := by linarith [K.tsum_eq]
   have M : ∑' k : ℕ, d (k+(m+1))*x^(k+(m+1)) = x^(m+1) * ∑' k : ℕ, d (k+(m+1))*x^k := by
    rw [← tsum_mul_left]; congr 1; ext k; rw [pow_add]; ring
   have Q : d m = -(x * ∑' k : ℕ,d (k+(m+1))*x^k) := mul_right_cancel₀ (pow_ne_zero m e.ne') (by
    rw [P,M,pow_succ]; ring)
   rw [Q,abs_neg,abs_mul,abs_of_pos e]; refine mul_le_mul_of_nonneg_left ?_ e.le
   have o : ∀ k : ℕ, ‖d (k+(m+1))*x^k‖ ≤ |d (k+(m+1))| * r^k := fun k => by
    rw [norm_eq_abs,abs_mul,abs_pow,abs_of_pos e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e.le J k) (abs_nonneg _)
   exact (norm_tsum_le_tsum_norm (E.of_nonneg_of_le (fun _ => norm_nonneg _) o)).trans
    (Summable.tsum_le_tsum o (E.of_nonneg_of_le (fun _ => norm_nonneg _) o) E)
  by_contra T; have B : 0 < |d m| := abs_pos.mpr T; let x₀ : ℝ := min r (|d m| / (2*(C+1)))
  have hx₀p : 0 < x₀ := lt_min O (div_pos B (by positivity)); have U := A x₀ hx₀p (min_le_left _ _)
  have a0 : x₀ * C < |d m| := calc
   x₀ * C ≤ (|d m| / (2*(C+1)))*C := mul_le_mul_of_nonneg_right (min_le_right _ _) H
   _ ≤ (|d m| / (2*(C+1)))*(C+1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
   _ = |d m| / 2 := by field_simp [show C+1 ≠ 0 by linarith]
   _ < |d m| := half_lt_self B
  linarith
private theorem q0Q {n : ℕ} (N : 5 ≤ n) :
 (qj n 3 0).card = 6 * (stirlingSecond n 3 + n.choose 2 - n * stirlingSecond (n - 1) 2) := by
 have i := q0j (δ := 1) zero_lt_one (fun x _ => by
  let u := exp x-1; refine ⟨(u-x)^3+3*x*u^2+x^3,?_,?_⟩
  · have A := qR 3 0 x; have B := (qk 1 2 x).mul_left 3
    have D : HasSum (fun m : ℕ => (if m = 3 then (6 : ℝ) else 0)*x^m/(m.factorial : ℝ))
     (x^3) := by
     convert hasSum_single (α := ℝ) 3
      (f := fun m : ℕ => (if m = 3 then (6 : ℝ) else 0)*x^m/(m.factorial : ℝ))
      (fun m K => by simp [K]) using 1
     norm_num
    rw [show (u-x)^3+3*x*u^2+x^3 = (exp x-1-x)^3*(exp x-1)^0 + 3*(x^1*(exp x-1)^2)+x^3 by
     dsimp only [u]; ring]
    have e : HasSum (fun m : ℕ => (3*((m.descFactorial 1 * (factorial 2*stirlingSecond (m-1) 2) : ℕ)
     : ℝ))*x^m/(m.factorial : ℝ))
     (3*(x^1*(exp x-1)^2)) := B.congr_fun fun m => by ring
    exact q1Z A e D
  · have A := qH 3 x; have B := (qk 2 1 x).mul_left 3
    have j : (exp x-1)^3+3*(x^2*(exp x-1)^1) = (u-x)^3+3*x*u^2+x^3 := by dsimp only [u]; ring
    rw [← j]
    have e : HasSum (fun m : ℕ => (3*((m.descFactorial 2 * (factorial 1*stirlingSecond (m-2) 1) : ℕ)
     : ℝ))*x^m/(m.factorial : ℝ))
     (3*(x^2*(exp x-1)^1)) := B.congr_fun fun m => by ring
    exact q25 A e) n
 have o : (n.factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero n)
 have D : n ≠ 3 := by omega
 have E : n.descFactorial 1 = n := descFactorial_one n
 have p : 3*(n.descFactorial 2*(1*stirlingSecond (n-2) 1)) = 6*n.choose 2 := by
  rw [qA (by omega),mul_one,mul_one,Nat.choose_two_right,descFactorial_succ, descFactorial_one]
  have F : 2 ∣ n*(n-1) := by
   rcases even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
   · exact ⟨k*(k+k-1),by ring⟩
   · exact ⟨(2*k+1)*k,by rw [Nat.add_sub_cancel]; ring⟩
  obtain ⟨q,M⟩ := F; rw [mul_comm (n-1) n,M,Nat.mul_div_cancel_left _ (by norm_num)]; ring
 simp only [if_neg D,E,factorial_succ,factorial_zero,mul_one,zero_add] at i
 have G : ((qj n 3 0).card : ℝ)+6*((n*stirlingSecond (n-1) 2 : ℕ) : ℝ) = 6*(stirlingSecond n 3 :
  ℝ)+6*(n.choose 2 : ℝ) := by
  have H := congrArg (· * (n.factorial : ℝ)) i; rw [div_mul_cancel₀ _ o,div_mul_cancel₀ _ o] at H
  rw [one_mul] at p
  have y : (3 : ℝ)*((n.descFactorial 2*stirlingSecond (n-2) 1 : ℕ) : ℝ) = 6*(n.choose 2 : ℝ) := by
   exact_mod_cast p
  push_cast at H y ⊢; linarith
 have J : (qj n 3 0).card+6*(n*stirlingSecond (n-1) 2) = 6*(stirlingSecond n 3+n.choose 2) := by
  exact_mod_cast (show ((qj n 3 0).card : ℝ) + 6*((n*stirlingSecond (n-1) 2 : ℕ) : ℝ) =
   6*((stirlingSecond n 3 : ℝ)+(n.choose 2 : ℝ)) by linarith)
 omega
private theorem q1M (x : ℝ) :
 HasSum (fun m : ℕ => (if 1 ≤ m then ((3 ^ m + 2 - 2 * 2 ^ m : ℕ) : ℝ) else 0) * x ^ m /
  (m.factorial : ℝ))
  (let u := exp x-1; u+u^2+u^3) := by
 have j : ∀ m : ℕ, 2*2^m ≤ 3^m+2 := fun m => by
  induction m with
  | zero => norm_num
  | succ m' ih =>
   rcases m' with _ | m''
   · norm_num
   · have D : 3 ≤ 3^(m''+1) := by
      rw [pow_succ]; have := Nat.one_le_pow m'' 3 (by norm_num); omega
     rw [show 2^(m''+1+1) = 2*2^(m''+1) by ring,
      show 3^(m''+1+1) = 3*3^(m''+1) by ring]; omega
 have o := qV (3*x); have p := (qV (2*x)).mul_left 2; have y := (qV x).mul_left 2
 have A : HasSum (fun m : ℕ => (if m = 0 then (1 : ℝ) else 0)*x^m/(m.factorial : ℝ)) 1 := by
  simpa using hasSum_single (α := ℝ) 0
   (f := fun m : ℕ => (if m = 0 then (1 : ℝ) else 0)*x^m/(m.factorial : ℝ))
   (fun m B => by simp [B])
 have e := ((o.sub p).add y).sub A
 have i : exp (3*x)-2*exp (2*x)+2*exp x-1 = (let u := exp x-1; u+u^2+u^3) := by
  simp only [show 3*x = (3 : ℕ)*x by norm_num,show 2*x = (2 : ℕ)*x by norm_num,
   exp_nat_mul]; ring
 rw [← i]; refine e.congr_fun fun m => ?_
 rcases m with _ | m'
 · simp
 · simp only [Nat.le_add_left,↓reduceIte,succ_ne_zero,Nat.cast_sub (j (m'+1)),Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, cast_ofNat, mul_pow]
   ring
private theorem q1b : ∀ (k : ℕ) (x : ℝ), HasSum (fun m : ℕ => (tribonacciBlockCoeff k m : ℝ) * x ^ m
 / (m.factorial : ℝ))
  ((let u := exp x-1; u+u^2+u^3)^k)
 | 0, x => by
  simp only [pow_zero]
  convert hasSum_single (α := ℝ) 0
   (f := fun m : ℕ => (tribonacciBlockCoeff 0 m : ℝ)*x^m/(m.factorial : ℝ))
   (fun m o => by
    rcases m with _ | m'; · exact absurd rfl o
    · simp [tribonacciBlockCoeff])
   using 1
  simp [tribonacciBlockCoeff]
 | k+1, x => by
  have e := q0E (q1M x) (q1b k x)
   ((q1M |x|).summable.congr fun m => (qM (c := fun j => if 1 ≤ j then ((3^j+2-2*2^j : ℕ) : ℝ) else
    0) (fun j => by split_ifs <;> positivity) x m).symm)
   ((q1b k |x|).summable.congr fun m => (qM (fun _ => cast_nonneg _) x m).symm)
  rw [_root_.pow_succ']; refine e.congr_fun fun m => ?_
  congr 2; simp only [tribonacciBlockCoeff,cast_sum]
  have i : (range (m+1)).filter (fun j => 1 ≤ j) = Icc 1 m := by
   ext j; simp only [mem_filter,mem_range,mem_Icc]; omega
  rw [← i,sum_filter]; exact sum_congr rfl fun j _ => by split_ifs <;> simp [mul_assoc]
private theorem qg : ∀ {k m : ℕ}, m < k → tribonacciBlockCoeff k m = 0
 | _ + 1, 0, _ => by simp [tribonacciBlockCoeff]
 | k + 1, m + 1, h => by
  simp only [tribonacciBlockCoeff]; exact sum_eq_zero fun j e => by
   have i := (mem_Icc.mp e).1; rw [qg (by omega : m+1-j < k),mul_zero]
private theorem q0Z : ∀ (k m : ℕ), tribonacciBlockCoeff (k + 1) (m + 1) = (k + 1) * ∑ j ∈ range (m +
 1), m.choose j * (3 ^ (j + 1) + 2 - 2 * 2 ^ (j + 1)) * tribonacciBlockCoeff k (m - j)
 | 0, m => by
  simp only [zero_add, one_mul, tribonacciBlockCoeff]; rw [sum_eq_single (m + 1) (fun j e A => by
    have G := (mem_Icc.mp e).2
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m+1-j ≠ 0) with ⟨t,ht⟩
    rw [ht]; simp [tribonacciBlockCoeff])
   (fun h => absurd (mem_Icc.mpr ⟨by omega,le_rfl⟩) h),
   sum_eq_single m
    (fun j e A => by
     have H := mem_range.mp e; rcases Nat.exists_eq_succ_of_ne_zero (by omega : m-j ≠ 0) with ⟨t,ht⟩
     rw [ht]; simp [tribonacciBlockCoeff])
    (fun h => absurd (mem_range.mpr (lt_succ_self m)) h),
   choose_self, choose_self, Nat.sub_self, Nat.sub_self]
 | k+1, m => by
  let w : ℕ → ℕ := fun j => 3^j+2-2*2^j
  change ∑ a ∈ Icc 1 (m+1), (m+1).choose a*w a*tribonacciBlockCoeff (k+1) (m+1-a) = (k+2) * ∑ j ∈
   range (m+1), m.choose j*w (j+1)*tribonacciBlockCoeff (k+1) (m-j)
  have B : ∑ a ∈ Icc 1 (m+1), (m+1).choose a*w a*tribonacciBlockCoeff (k+1) (m+1-a) = ∑ j ∈ range
   (m+1), m.choose j*w (j+1)*tribonacciBlockCoeff (k+1) (m-j) + ∑ a ∈ Icc 1 m, m.choose a*w
   a*tribonacciBlockCoeff (k+1) (m-a+1) := by
   have D : ∑ a ∈ Icc 1 (m+1), (m+1).choose a*w a*tribonacciBlockCoeff (k+1) (m+1-a) = ∑ j ∈ range
    (m+1), (m.choose j+m.choose (j+1))*w (j+1) * tribonacciBlockCoeff (k+1) (m-j) := sum_bij (fun
    a _ => a-1)
     (fun a i => mem_range.mpr (by have := mem_Icc.mp i; omega))
     (fun a i b J h => by
      have := mem_Icc.mp i; have := mem_Icc.mp J; omega)
     (fun j e => ⟨j+1,mem_Icc.mpr ⟨by omega,by have := mem_range.mp e; omega⟩, Nat.add_sub_cancel j
      1⟩)
     (fun a i => by
      have E := (mem_Icc.mp i).1; obtain ⟨j,rfl⟩ : ∃ j, a = j+1 := ⟨a-1,by omega⟩
      simp only [Nat.add_sub_cancel,choose_succ_succ,Nat.add_sub_add_right])
   rw [D,sum_congr rfl (fun j _ => by rw [add_mul,add_mul]),sum_add_distrib]
   congr 1; rw [sum_range_succ,choose_eq_zero_of_lt (lt_succ_self m),zero_mul, zero_mul, add_zero]
   exact sum_bij (fun j _ => j+1)
    (fun j e => mem_Icc.mpr ⟨by omega,by have := mem_range.mp e; omega⟩)
    (fun _ _ _ _ h => Nat.succ.inj h)
    (fun a i => ⟨a-1,mem_range.mpr (by have := mem_Icc.mp i; omega), by
     have := mem_Icc.mp i; omega⟩)
    (fun j e => by
     rw [show m-j = m-(j+1)+1 by have := mem_range.mp e; omega])
  have y : ∑ a ∈ Icc 1 m, m.choose a*w a*tribonacciBlockCoeff (k+1) (m-a+1) = (k+1) * ∑ b ∈ range
   (m+1), m.choose b*w (b+1)*tribonacciBlockCoeff (k+1) (m-b) := by
   simp_rw [q0Z k]
   have o : ∑ a ∈ Icc 1 m, m.choose a*w a*((k+1) * ∑ b ∈ range (m-a+1), (m-a).choose b*w
    (b+1)*tribonacciBlockCoeff k (m-a-b)) = (k+1) * ∑ a ∈ Icc 1 m, ∑ b ∈ range (m-a+1), m.choose
    a*(m-a).choose b*w a*w (b+1) * tribonacciBlockCoeff k (m-a-b) := by
    rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
    simp only [mul_sum]; exact sum_congr rfl fun b _ => by ring
   rw [o]; congr 1
   rw [Finset.sum_sigma',show (∑ b ∈ range (m+1),m.choose b*w (b+1)*tribonacciBlockCoeff (k+1)
    (m-b)) = ∑ b ∈ range (m+1), ∑ a ∈ Icc 1 (m-b),m.choose b*(m-b).choose a*w (b+1)*w a *
    tribonacciBlockCoeff k (m-b-a) from sum_congr rfl fun b _ => by
     simp only [tribonacciBlockCoeff,mul_sum]
     exact sum_congr rfl fun a _ => by ring, Finset.sum_sigma']
   refine sum_bij (fun p _ => ⟨p.2,p.1⟩)
    (fun ⟨a,b⟩ h => by
     simp only [Finset.mem_sigma,mem_Icc,mem_range] at h ⊢; omega)
    (fun ⟨_,_⟩ _ ⟨_,_⟩ _ h => by
     simp only [Sigma.mk.inj_iff,heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1))
    (fun ⟨b,a⟩ h => ⟨⟨a,b⟩,by
     simp only [Finset.mem_sigma,mem_Icc,mem_range] at h ⊢; omega, rfl⟩)
    (fun ⟨a,b⟩ h => by
     simp only [Finset.mem_sigma,mem_Icc,mem_range] at h
     have F : m.choose a*(m-a).choose b = m.choose b*(m-b).choose a := by
      have E := Nat.choose_mul (n := m) (k := a+b) (s := a) (by omega)
      have y := Nat.choose_mul (n := m) (k := a+b) (s := b) (by omega)
      rw [Nat.add_sub_cancel_left] at E; rw [Nat.add_sub_cancel_right] at y
      rw [← E,← y,show (a+b).choose b = (a+b).choose a from by
       simpa using (Nat.choose_symm_add (a := a) (b := b)).symm]
     rw [F,show m-a-b = m-b-a by omega]; ring)
  rw [B,y]; ring
private theorem q1E (k m : ℕ) :
 (k + 1) ∣ tribonacciBlockCoeff (k + 1) m := by
 rcases m with _ | m'
 · simp [tribonacciBlockCoeff]
 · exact ⟨_,q0Z k m'⟩
private theorem q0w {n r : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r) :
 {B : ZMod (2 * r) → Finset (Fin n) | IsSimplicialGaleDiagram r B}.ncard = if r % 2 = 0 then 0
  else if r = 3 then 2 * (qj n 3 0).card
  else 2 * (r.factorial * stirlingSecond n r) := by
 by_cases T : r % 2 = 0
 · rw [if_pos T]
   suffices hem : {B : ZMod (2 * r) → Finset (Fin n) | IsSimplicialGaleDiagram r B} = ∅ by
    rw [hem,Set.ncard_empty]
   exact Set.eq_empty_iff_forall_notMem.mpr fun B hS => by
    have := (q00 hS).1; omega
 · rw [if_neg T]; have E : 0 < 2*r := by omega
   have a8 : r % 2 = 1 := by omega
   let Se : Finset (ZMod (2*r)) := (range r).image fun u => ((2*u : ℕ) : ZMod (2*r))
   let So : Finset (ZMod (2*r)) := (range r).image fun u => ((2*u+1 : ℕ) : ZMod (2*r))
   have F : Se.card = r := by
    rw [Finset.card_image_of_injOn fun a ha b hb h => by
     have := q3 (by have := mem_range.mp ha; omega)
      (by have := mem_range.mp hb; omega) h; omega, card_range]
   have G : So.card = r := by
    rw [Finset.card_image_of_injOn fun a ha b hb h => by
     have := q3 (by have := mem_range.mp ha; omega)
      (by have := mem_range.mp hb; omega) h; omega, card_range]
   have e : ∀ (p : ℕ) (H : p < 2) (j : ZMod (2*r)), j ∈ (if p = 0 then Se else So) ↔ j.val % 2 = p
    := fun p H j => by
    have S := qa E j; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · simp only [↓reduceIte,Se,mem_image,mem_range]; exact ⟨fun ⟨u,hu,U⟩ => by
       have O : 2*u < 2*r := by omega
       rw [← U,val_natCast,mod_eq_of_lt O]; omega,
       fun U => ⟨j.val/2,by omega,by
        rw [show 2*(j.val/2) = j.val by omega,q4 E]⟩⟩
    · simp only [one_ne_zero,↓reduceIte,So,mem_image,mem_range]; exact ⟨fun ⟨u,hu,U⟩ => by
       have O : 2*u+1 < 2*r := by omega
       rw [← U,val_natCast,mod_eq_of_lt O]; omega,
       fun U => ⟨j.val/2,by omega,by
        rw [show 2*(j.val/2)+1 = j.val by omega,q4 E]⟩⟩
   have o : ∀ (j : ZMod (2*r)) (t : ℕ), (j+(t : ZMod (2*r))).val % 2 = (j.val+t) % 2 := fun j t =>
    by
    rw [q1y E,val_natCast]; have N := congrArg (· % 2) (div_add_mod t (2*r))
    have P := congrArg (· % 2) (div_add_mod (j.val+t % (2*r)) (2*r))
    rw [mul_assoc 2 r] at N P; omega
   let Fp : ℕ → Finset (ZMod (2*r)) := fun p => if r = 3 then (if p = 0 then Se else So) else ∅
   let Sp : ℕ → Set (ZMod (2 * r) → Finset (Fin n)) := fun p => {B | (∀ j₁ j₂,j₁ ≠ j₂ → Disjoint (B
    j₁) (B j₂)) ∧ (∀ i,∃ j,i ∈ B j) ∧
     (∀ j,(B j).Nonempty ↔ j ∈ (if p = 0 then Se else So)) ∧
     (∀ j ∈ Fp p,2 ≤ (B j).card)}
   have J : {B : ZMod (2 * r) → Finset (Fin n) | IsSimplicialGaleDiagram r B} = Sp 0 ∪ Sp 1 := by
    ext B; simp only [Set.mem_ofPred_eq,Set.mem_union]; constructor
    · intro hS; obtain ⟨_,_,V⟩ := q00 hS; have W := hS.1
      let p : ℕ := if (B 0).Nonempty then 0 else 1
      have H : p < 2 := by dsimp only [p]; split_ifs <;> norm_num
      have X : ∀ k : ℕ, (B (k : ZMod (2*r))).Nonempty ↔ k % 2 = p := fun k => by
       induction k with
       | zero => dsimp only [p]; split_ifs with h0 <;> simp [h0]
       | succ k' ih => rw [Nat.cast_add,Nat.cast_one,V,ih]; omega
      have D : ∀ j, (B j).Nonempty ↔ j ∈ (if p = 0 then Se else So) := fun j => by
       rw [e p H]; simpa only [q4 E] using X j.val
      have K : ∀ j ∈ Fp p, 2 ≤ (B j).card := fun j S => by
       dsimp only [Fp] at S; by_cases y : r = 3
       · rw [if_pos y] at S; have a9 : j.val % 2 = p := (e p H j).mp S; have P := W.2.2.2.2.2 (j-1)
         have a6 : Ico 1 r = {1, 2} := by rw [y]; ext k; simp; omega
         rw [a6,sum_pair (by norm_num),show j-1+((1 : ℕ) : ZMod (2*r)) = j by push_cast; ring,
          show j-1+((2 : ℕ) : ZMod (2*r)) = j+((1 : ℕ) : ZMod (2*r)) by
           push_cast; ring] at P
         have Y : B (j+((1 : ℕ) : ZMod (2*r))) = ∅ := not_nonempty_iff_eq_empty.mp fun a7 => by
           have := (e p H _).mp ((D _).mp a7); rw [o] at this; omega
         rw [Y,card_empty,add_zero] at P; exact P
       · rw [if_neg y] at S; exact absurd S (notMem_empty j)
      rcases (show p = 0 ∨ p = 1 by omega) with h0 | N
      · exact Or.inl ⟨W.2.1,W.2.2.1,by simpa [p,h0] using D,
         by simpa [p,h0] using K⟩
      · exact Or.inr ⟨W.2.1,W.2.2.1,by simpa [p,N] using D,
         by simpa [p,N] using K⟩
    · have Z : ∀ (p : ℕ) (H : p < 2) {B}, B ∈ Sp p → IsSimplicialGaleDiagram r B := by
       rintro p H B ⟨Q,a0,D,K⟩
       have A : ∀ j, (B j).Nonempty ↔ j.val % 2 = p := fun j => (D j).trans (e p H j)
       refine ⟨⟨hr,Q,a0,fun j => ?_,fun j => ?_,fun j => ?_⟩,fun j ⟨N,P⟩ => ?_⟩
       · simp only [A,o]; omega
       · rw [show j+1 = j+((1 : ℕ) : ZMod (2*r)) by simp]
         simp only [A,o]; omega
       · by_cases y : r = 3
         · let t₀ : ℕ := if (j.val+1) % 2 = p then 1 else 2
           have ht₀ : t₀ ∈ Ico 1 r := mem_Ico.mpr (by dsimp [t₀]; split_ifs <;> omega)
           have a1 : j+(t₀ : ZMod (2*r)) ∈ Fp p := by
            simp only [Fp,if_pos y,e p H,o]; dsimp [t₀]; split_ifs <;> omega
           exact (K _ a1).trans (single_le_sum (f := fun t : ℕ => (B (j+(t : ZMod (2*r)))).card)
            (fun _ _ => zero_le _) ht₀)
         · have aa : 5 ≤ r := by omega
           let t₁ : ℕ := if (j.val+1) % 2 = p then 1 else 2; let t₂ : ℕ := t₁ + 2
           have a2 : ({t₁,t₂} : Finset ℕ) ⊆ Ico 1 r := fun t ht => by
            simp only [mem_insert,mem_singleton] at ht
            refine mem_Ico.mpr ?_; dsimp [t₁,t₂] at ht; split_ifs at ht <;> omega
           calc
            2 = 1+1 := rfl
            _ ≤ (B (j+(t₁ : ZMod (2*r)))).card+(B (j+(t₂ : ZMod (2*r)))).card :=
             Nat.add_le_add
              (Finset.card_pos.mpr ((A _).mpr (by
               rw [o]; dsimp [t₁]; split_ifs <;> omega)))
              (Finset.card_pos.mpr ((A _).mpr (by
               rw [o]; dsimp [t₂,t₁]; split_ifs <;> omega)))
            _ = ∑ t ∈ ({t₁,t₂} : Finset ℕ), (B (j+(t : ZMod (2*r)))).card := by
             rw [sum_pair (show t₁ ≠ t₂ by change t₁ ≠ t₁ + 2; omega)]
            _ ≤ _ := sum_le_sum_of_subset a2
       · have e1 := (A j).mp N; have e2 := (A (j+(r : ZMod (2*r)))).mp P; rw [o] at e2; omega
      exact fun h => h.elim (Z 0 (by norm_num)) (Z 1 (by norm_num))
   have M : Disjoint (Sp 0) (Sp 1) := Set.disjoint_left.mpr fun B h0 N => by
    have a3 : (B 0).Nonempty := (h0.2.2.1 0).mpr ((e 0 (by norm_num) 0).mpr (by simp))
    have hc := (e 1 (by norm_num) 0).mp ((N.2.2.1 0).mp a3); simp at hc
   let _ : Finite (ZMod (2*r)) := (@ZMod.fintype (2*r) ⟨E.ne'⟩).finite; have _ := hn
   rw [J,Set.ncard_union_eq M (Set.toFinite _) (Set.toFinite _)]
   have a4 := q0c (m := n) Se (Fp 0) (by dsimp [Fp]; split_ifs <;> simp)
   have a5 := q0c (m := n) So (Fp 1) (by dsimp [Fp]; split_ifs <;> simp)
   change (Sp 0).ncard = _ at a4; change (Sp 1).ncard = _ at a5; rw [a4,a5]; by_cases y : r = 3
   · have e0 : Fp 0 = Se := by simp [Fp,y]
     have e1 : Fp 1 = So := by simp [Fp,y]
     rw [if_pos y,e0,e1,Finset.sdiff_self,Finset.sdiff_self,card_empty,F, G, y, two_mul]
   · have e0 : Fp 0 = ∅ := by simp [Fp,y]
     have e1 : Fp 1 = ∅ := by simp [Fp,y]
     rw [if_neg y,e0,e1,card_empty,Finset.sdiff_empty,Finset.sdiff_empty,F, G, qC, two_mul]
private theorem qP {d : ℕ} (M : 2 ≤ d) :
 cs (d + 3) d = simplicialCorankThreeFormula (d + 3) := by
 set n := d+3; have e : 5 ≤ n := by omega
 obtain ⟨j,_⟩ := q0g e; rw [show d = n-3 by omega,j]; unfold simplicialCorankThreeFormula
 have D : {B : ZMod (2 * 3) → Finset (Fin n) | IsSimplicialGaleDiagram 3 B}.ncard/(4*3) =
  stirlingSecond n 3+n.choose 2-n*stirlingSecond (n-1) 2 := by
  rw [q0w e (by norm_num),if_neg (by norm_num),if_pos rfl,q0Q e]; omega
 have p : ∑ r ∈ Icc 2 n, {B : ZMod (2 * r) → Finset (Fin n) | IsSimplicialGaleDiagram r
  B}.ncard/(4*r) = {B : ZMod (2 * 3) → Finset (Fin n) | IsSimplicialGaleDiagram 3 B}.ncard/(4*3) + ∑
  r ∈ (Icc 4 n).filter (fun r => r % 2 = 1), {B : ZMod (2 * r) → Finset (Fin n) |
  IsSimplicialGaleDiagram r B}.ncard/(4*r) := by
  have E : {B : ZMod (2 * 2) → Finset (Fin n) | IsSimplicialGaleDiagram 2 B}.ncard/(4*2) = 0 := by
   rw [q0w e le_rfl,if_pos rfl,Nat.zero_div]
  have F : Icc 2 n = insert 2 (insert 3 (Icc 4 n)) := by
   ext r; simp only [mem_Icc,mem_insert]; omega
  rw [F,sum_insert (by simp),sum_insert (by simp),E,zero_add]; congr 1; rw [sum_filter]
  refine sum_congr rfl fun r i => ?_
  have y : 2 ≤ r := by have := mem_Icc.mp i; omega
  split_ifs with N
  · rfl
  · rw [q0w e y,if_pos (by omega),Nat.zero_div]
 rw [p,D]; congr 1
 refine sum_bij (fun r _ => (r-1)/2)
  (fun r i => by
   simp only [mem_filter,mem_Icc] at i ⊢; omega)
  (fun r₁ h₁ r₂ h₂ he => by
   simp only [mem_filter,mem_Icc] at h₁ h₂; omega)
  (fun k G => ⟨2*k+1,by
   simp only [mem_filter,mem_Icc] at G ⊢; omega, by omega⟩)
  (fun r i => by
   simp only [mem_filter,mem_Icc] at i; let k := (r-1)/2
   have H : r = 2*k+1 := by have := i.2; omega
   have J : 2 ≤ k := by omega
   rw [q0w e (by omega),if_neg (by omega),if_neg (by omega),show 2*k = r-1 by omega]
   have o : r.factorial = r*(r-1).factorial := (mul_factorial_pred (by omega)).symm
   rw [show r-1+1 = r by omega]
   have A : 2 ∣ (r-1).factorial := dvd_factorial (by norm_num) (by omega); obtain ⟨q,K⟩ := A
   rw [o,K,Nat.mul_div_cancel_left q (by norm_num),show 2*(r*(2*q)*stirlingSecond n r) =
    (4*r)*(q*stirlingSecond n r) by ring,
    Nat.mul_div_cancel_left _ (by omega)])
private theorem q1W {F : ℕ → ℕ → ℝ}
 (i : Summable (fun p : ℕ × ℕ => ‖F p.1 p.2‖)) :
 Summable (fun m => ∑' k, F k m) := by
 have e : Summable (fun p : ℕ × ℕ => ‖F p.2 p.1‖) := (Equiv.prodComm ℕ ℕ).summable_iff.mpr i
 have j : Summable (fun m => ∑' k,‖F k m‖) := ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖F
  p.2 p.1‖) (fun _ => norm_nonneg _)).mp e).2
 exact Summable.of_norm_bounded j fun m => norm_tsum_le_tsum_norm
  (i.comp_injective fun _ _ h => (Prod.mk.inj h).1)
private theorem q1r {F : ℕ → ℕ → ℝ} {S : ℝ}
 (e : Summable (fun p : ℕ × ℕ => ‖F p.1 p.2‖))
 (i : HasSum (fun k => ∑' m, F k m) S) :
 HasSum (fun m => ∑' k, F k m) S := by
 have o : Summable (fun p : ℕ × ℕ => F p.1 p.2) := Summable.of_norm e
 have j : Summable (fun p : ℕ × ℕ => F p.2 p.1) := (Equiv.prodComm ℕ ℕ).summable_iff.mpr o
 have y : ∀ k, Summable (fun m => F k m) := fun k => o.comp_injective fun _ _ h => (Prod.mk.inj h).2
 have A : ∀ m, Summable (fun k => F k m) := fun m => o.comp_injective fun _ _ h => (Prod.mk.inj h).1
 have B : (∑' k,∑' m,F k m) = ∑' m, ∑' k, F k m := by
  rw [← o.tsum_prod' y,← j.tsum_prod' A]
  exact ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => F p.1 p.2)).symm
 rw [← i.tsum_eq,B]; exact (q1W e).hasSum
private theorem qX {u : ℝ} (e : |u| < 1) :
 HasSum (fun r : ℕ => u ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) (-Real.log (1 - u)) := by
 simpa using hasSum_pow_div_log_of_abs_lt_one e
private theorem q0C {x : ℝ} (hx : |x| < Real.log 2) :
 HasSum (fun n : ℕ => (if 5 ≤ n then (cs n (n - 3) : ℝ) else 0) * x ^ n / (n.factorial : ℝ))
  (simplicialCorankThreeEGF x) := by
 have T : exp x < 2 := by
  calc
   exp x ≤ exp |x| := exp_le_exp.mpr (le_abs_self x)
   _ < exp (Real.log 2) := exp_lt_exp.mpr hx
   _ = 2 := exp_log two_pos
 have U : 1/2 < exp x := by
  have : -Real.log 2 < x := (abs_lt.mp hx).1; rw [← log_inv] at this
  simpa [one_div] using (exp_log (by norm_num : (0 : ℝ) < 2⁻¹)) ▸ exp_lt_exp.mpr this
 let u : ℝ := exp x-1
 have hu : |u| < 1 := abs_lt.mpr ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
 have a0 : |exp |x| - 1| < 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_exp (abs_nonneg x)))]
  have := exp_lt_exp.mpr hx; rw [exp_log two_pos] at this; linarith
 have o : HasSum (fun k : ℕ => u^(2*k+1)/(2*((2*k+1 : ℕ) : ℝ)))
  (-(1/4)*Real.log (2-exp x)+x/4) := by
  have K := qX hu; have h2 := qX (by rwa [abs_neg] : |-u| < 1)
  have V := ((K.sub h2).mul_left (1/4 : ℝ))
  have p : (1/4 : ℝ)*(-Real.log (1-u) - -Real.log (1 - -u)) = -(1/4)*Real.log (2-exp x)+x/4 := by
   have a1 : 1-u = 2-exp x := by dsimp [u]; ring
   have a2 : 1 - -u = exp x := by dsimp [u]; ring
   rw [a1,a2,log_exp]; ring
  rw [← p]
  have e : ∀ r : ℕ, (1/4 : ℝ)*(u^(r+1)/((r+1 : ℕ) : ℝ) - (-u)^(r+1)/((r+1 : ℕ) : ℝ)) = if r % 2 = 0
   then u^(r+1)/(2*((r+1 : ℕ) : ℝ)) else 0 := fun r => by
   by_cases Z : r % 2 = 0
   · obtain ⟨k,rfl⟩ := even_iff.mpr Z
     rw [if_pos Z,show k+k+1 = 2*k+1 by ring,Odd.neg_pow ⟨k,rfl⟩]; ring
   · have ho : Odd r := odd_iff.mpr (by omega); obtain ⟨k,rfl⟩ := ho
     rw [if_neg Z,show 2*k+1+1 = 2*(k+1) by ring,
      Even.neg_pow ⟨k+1,by ring⟩]; ring
  have W : Injective (fun k : ℕ => 2*k) := fun a b (hab : 2*a = 2*b) => by omega
  let g0 : ℕ → ℝ := fun r => (1/4)*(u^(r+1)/((r+1 : ℕ) : ℝ)-(-u)^(r+1)/((r+1 : ℕ) : ℝ))
  have M : ∀ r ∉ Set.range (fun k : ℕ => 2*k), g0 r = 0 := fun r hr => by
   dsimp only [g0]; rw [e,if_neg]; intro Z; exact hr ⟨r/2,by dsimp only; omega⟩
  have N : HasSum (g0 ∘ fun k : ℕ => 2*k)
   ((1/4 : ℝ)*(-Real.log (1-u) - -Real.log (1 - -u))) :=
   (W.hasSum_iff M).mpr V
  exact N.congr_fun fun k => by
   simp only [comp_apply,g0,e,mul_mod_right,↓reduceIte]
 have y : HasSum (fun k : ℕ => u^(2*(k+2)+1)/(2*((2*(k+2)+1 : ℕ) : ℝ)))
  (-(1/4)*Real.log (2-exp x)+x/4-u/2-u^3/6) := by
  have hs := (hasSum_nat_add_iff' 2).mpr o; simp only [sum_range_succ,sum_range_zero,zero_add] at hs
  rwa [show -(1/4)*Real.log (2-exp x)+x/4-(u^(2*0+1) / (2*((2*0+1 : ℕ) : ℝ))+u^(2*1+1)/(2*((2*1+1 :
   ℕ) : ℝ))) = -(1/4)*Real.log (2-exp x)+x/4-u/2-u^3/6 by push_cast; ring] at hs
 let F : ℕ → ℕ → ℝ := fun k n => (((2*(k+2)).factorial/2*stirlingSecond n (2*(k+2)+1) : ℕ) : ℝ) *
  x^n/(n.factorial : ℝ)
 have a3 : ∀ k : ℕ, HasSum (F k)
  (u^(2*(k+2)+1)/(2*((2*(k+2)+1 : ℕ) : ℝ))) := fun k => by
  let m := k+2; have K := (qH (2*m+1) x).div_const (2*((2*m+1 : ℕ) : ℝ))
  refine K.congr_fun fun n => ?_
  dsimp only [F]; have O : 2 ∣ (2*m).factorial := dvd_factorial (by norm_num) (by omega)
  obtain ⟨q,S⟩ := O; have A : (2*m+1).factorial = (2*m+1)*(2*q) := by
   rw [factorial_succ,S]
  have B : (2*((2*m+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [A,S,Nat.mul_div_cancel_left q (by norm_num)]; push_cast; field_simp [B]; dsimp only [m]; ring
 have D : Summable (Function.uncurry fun k n => ‖F k n‖) := by
  let X := exp |x| - 1
  have j : ∀ k : ℕ, HasSum (fun n => ‖F k n‖)
   (X^(2*(k+2)+1)/(2*((2*(k+2)+1 : ℕ) : ℝ))) := fun k => by
   let m := k+2; have K := (qH (2*m+1) |x|).div_const (2*((2*m+1 : ℕ) : ℝ))
   refine K.congr_fun fun n => ?_
   dsimp only [F]; rw [qM (c := fun n => (((2*m).factorial/2*stirlingSecond n (2*m+1) : ℕ) : ℝ))
    (fun _ => cast_nonneg _)]
   have O : 2 ∣ (2*m).factorial := dvd_factorial (by norm_num) (by omega); obtain ⟨q,S⟩ := O
   have A : (2*m+1).factorial = (2*m+1)*(2*q) := by rw [factorial_succ,S]
   have B : (2*((2*m+1 : ℕ) : ℝ)) ≠ 0 := by positivity
   dsimp only [m,F] at A S B ⊢; rw [A,S,Nat.mul_div_cancel_left q (by norm_num)]
   push_cast; field_simp [B]
  have E : Summable fun k : ℕ => X^(2*(k+2)+1)/(2*((2*(k+2)+1 : ℕ) : ℝ)) := by
   have hg : Summable fun r : ℕ => X^r := summable_geometric_of_lt_one (sub_nonneg.mpr (one_le_exp
    (abs_nonneg x)))
     (by simpa [X,abs_of_nonneg (sub_nonneg.mpr (one_le_exp (abs_nonneg x)))] using a0)
   exact Summable.of_nonneg_of_le (fun k => by
    have : 0 ≤ X := sub_nonneg.mpr (one_le_exp (abs_nonneg x)); positivity)
    (fun k => div_le_self (pow_nonneg (sub_nonneg.mpr (one_le_exp (abs_nonneg x))) _) (by
     norm_cast; omega))
    (hg.comp_injective fun _ _ h => by omega)
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
   ⟨fun k => (j k).summable,by simpa only [fun k => (j k).tsum_eq] using E⟩
 have P : HasSum (fun n : ℕ => ∑' k : ℕ,F k n)
  (-(1/4)*Real.log (2-exp x)+x/4-u/2-u^3/6) := by
  exact q1r D (y.congr_fun fun k => (a3 k).tsum_eq)
 have G := (qR 3 0 x).div_const 6; have J := G.add P
 have p : ((exp x-1-x)^3*(exp x-1)^0)/6 + (-(1/4)*Real.log (2-exp x)+x/4-u/2-u^3/6) =
  simplicialCorankThreeEGF x := by unfold simplicialCorankThreeEGF; dsimp only [u]; ring
 rw [p] at J; refine J.congr_fun fun n => ?_
 have Y : ∑' k : ℕ, F k n = (∑ m ∈ Icc 2 ((n-1)/2), (((2*m).factorial/2*stirlingSecond n (2*m+1) :
  ℕ) : ℝ)) * x^n/(n.factorial : ℝ) := by
  by_cases H : 5 ≤ n
  · rw [tsum_eq_sum (s := range ((n-1)/2-1)) fun k hk => by
     simp only [mem_range,not_lt] at hk; simp [F,qL (by omega : n < 2*(k+2)+1)]]
    rw [sum_mul,sum_div]
    exact sum_bij (fun k _ => k+2)
     (fun k hk => mem_Icc.mpr ⟨by omega,by have := mem_range.mp hk; omega⟩)
     (fun _ _ _ _ h => by omega)
     (fun m hm => ⟨m-2,mem_range.mpr (by have := mem_Icc.mp hm; omega), by
      have := mem_Icc.mp hm; omega⟩)
     (fun _ _ => rfl)
  · have Q : Icc 2 ((n-1)/2) = ∅ := by
     ext m; simp only [mem_Icc,notMem_empty,iff_false]; omega
    rw [Q,sum_empty,zero_mul,zero_div]; have h0 : ∀ k : ℕ, F k n = 0 := fun k => by
     simp [F,qL (by omega : n < 2*(k+2)+1)]
    simp [h0]
 rw [Y]; by_cases H : 5 ≤ n
 · have a4 : cs n (n-3) = simplicialCorankThreeFormula n := by
    simpa only [show n-3+3 = n by omega] using qP (d := n-3) (by omega)
   rw [if_pos H,a4,q0Q H]; unfold simplicialCorankThreeFormula; push_cast; ring
 · rw [if_neg H]; have a5 : (qj n 3 0).card = 0 := by
    rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]; intro f hf
    have a6 := (mem_filter.mp hf).2
    have h6 : 6 ≤ ∑ t : Fin 3, (univ.filter fun i => f i = t).card := by
     calc
      6 = ∑ _t : Fin 3, 2 := by norm_num
      _ ≤ _ := sum_le_sum fun t _ => by simpa [t.2] using a6 t
    have a7 : ∑ t : Fin 3, (univ.filter fun i => f i = t).card = n := by
     rw [← card_biUnion fun t₁ _ t₂ _ hne => disjoint_left.mpr fun i K h2 => hne ((mem_filter.mp
      K).2.symm.trans (mem_filter.mp h2).2)]
     have hu : univ.biUnion
      (fun t : Fin 3 => univ.filter fun i : Fin n => f i = t) = univ := by
      ext i; simp
     rw [hu]; simp
    omega
   have Q : Icc 2 ((n-1)/2) = ∅ := by
    ext m; simp only [mem_Icc,notMem_empty,iff_false]; omega
   simp [a5,Q]
private def qB (r : ℕ) (S : Finset (ZMod (2 * r))) : Prop := (∀ j : ZMod (2*r),j ∈ S ∨ j+(r : ZMod
 (2*r)) ∈ S) ∧ (∀ j : ZMod (2*r),j ∈ S ∨ j+1 ∈ S)
private def q21 {m : ℕ} (r : ℕ) (B : ZMod (2 * r) → Finset (Fin m)) : Prop := 1 ≤ r ∧ (∀ j₁ j₂ :
 ZMod (2*r),j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧ (∀ a : Fin m,∃ j : ZMod (2*r),a ∈ B j) ∧ (∀ j : ZMod
 (2*r),(B j).Nonempty ∨ (B (j+(r : ZMod (2*r)))).Nonempty) ∧ (∀ j : ZMod (2*r),(B j).Nonempty ∨ (B
 (j+1)).Nonempty)
private noncomputable def qI (m r : ℕ) : ℕ := {B : ZMod (2 * r) → Finset (Fin m) | q21 r B}.ncard
private theorem q0B (m : ℕ) {r : ℕ} (H : 1 ≤ r) :
 qI m r = ∑ S ∈ @Finset.filter _ (qB r) (Classical.decPred _) (qD (2 * r)).powerset,
  S.card.factorial * stirlingSecond m S.card := by
 have A : 0 < 2*r := by omega
 let _ : Fintype (ZMod (2*r)) := @ZMod.fintype (2*r) ⟨A.ne'⟩
 let Ms := @Finset.filter _ (qB r) (Classical.decPred _) (qD (2*r)).powerset
 let o : Finset (ZMod (2*r)) → Set (ZMod (2 * r) → Finset (Fin m)) := fun S => {B | (∀ j₁ j₂,j₁ ≠ j₂
  → Disjoint (B j₁) (B j₂)) ∧ (∀ i,∃ j,i ∈ B j) ∧
   (∀ j,(B j).Nonempty ↔ j ∈ S) ∧ (∀ j ∈ (∅ : Finset (ZMod (2*r))),2 ≤ (B j).card)}
 have y : ∀ S, (o S).ncard = S.card.factorial*stirlingSecond m S.card := fun S => by
  rw [q0c S ∅ (empty_subset S),card_empty,Finset.sdiff_empty,qC]
 have E : {B : ZMod (2 * r) → Finset (Fin m) | q21 r B} = ⋃ S ∈ Ms, o S := by
  ext B; simp only [Set.mem_ofPred_eq,Set.mem_iUnion]; constructor
  · intro D; let S := (qD (2*r)).filter fun j => (B j).Nonempty
    have p : ∀ j, j ∈ S ↔ (B j).Nonempty := fun j => by simp [S,qx A]
    refine ⟨S,(@mem_filter _ _ (Classical.decPred _)).mpr ⟨mem_powerset.mpr fun j J =>
     (mem_filter.mp J).1, fun j => by simp only [p]; exact D.2.2.2.1 j,
      fun j => by simp only [p]; exact D.2.2.2.2 j⟩,
     D.2.1, D.2.2.1, fun j => (p j).symm, fun _ h => by simp at h⟩
  · rintro ⟨S,hS,h1,h2,h3,_⟩; have F := ((@mem_filter _ _ (Classical.decPred _)).mp hS).2
    exact ⟨H,h1,h2,fun j => by simp only [h3]; exact F.1 j,
     fun j => by simp only [h3]; exact F.2 j⟩
 have e : ∀ (T : Finset (Finset (ZMod (2*r)))), (∀ S₁ ∈ T,∀ S₂ ∈ T,S₁ ≠ S₂ → Disjoint (o S₁) (o S₂))
  → (⋃ S ∈ T,o S).ncard = ∑ S ∈ T, (o S).ncard := fun T => by
  let _ := Classical.decEq (Finset (ZMod (2*r))); induction T using Finset.induction_on with
  | empty => simp
  | @insert S₀ T' hns ih =>
   intro G
   rw [Finset.set_biUnion_insert,Set.ncard_union_eq (Set.disjoint_iUnion₂_right.mpr fun S hS => G S₀
    (mem_insert_self _ _) S (mem_insert_of_mem hS) (fun K => hns (K ▸ hS))) (Set.toFinite _)
    (Set.toFinite _),ih (fun S₁ h₁ S₂ h₂ => G S₁ (mem_insert_of_mem h₁) S₂ (mem_insert_of_mem
    h₂)),sum_insert hns]
 unfold qI
 rw [E,e Ms fun S₁ _ S₂ _ hne => Set.disjoint_left.mpr fun B h1 h2 => hne (Finset.ext fun j =>
  (h1.2.2.1 j).symm.trans (h2.2.2.1 j))]
 exact sum_congr rfl fun S _ => y S
private def qo (a b : Fin 3) : Bool := !(a == 0 && b == 0) && !(a == 1 && b == 1)
private def ql (u : ℝ) : ℕ → Fin 3 → Fin 3 → ℝ
 | 0, a, b => if a = b then 1 else 0
 | k + 1, a, c =>
  ∑ b : Fin 3, ql u k a b * (if qo b c = true then (if c = 2 then u ^ 2 else u) else 0)
private def q0X (u : ℝ) : ℕ → ℝ
 | 0 => 2
 | 1 => u + u ^ 2
 | r + 2 => (u + u ^ 2) * q0X u (r + 1) + u ^ 3 * q0X u r
private theorem q1K (u : ℝ) (r : ℕ) :
 ql u r 0 1 + ql u r 1 0 + ql u r 2 2 = q0X u r - (-u) ^ r := by
 have i : ∀ k : ℕ, ql u k 1 0 = ql u k 0 1 ∧ ql u k 1 1 = ql u k 0 0 ∧ ql u k 1 2 = ql u k 0 2 ∧ ql
  u k 0 0-ql u k 0 1 = (-u)^k ∧ ql u k 2 0 = ql u k 2 1 := fun k => by
  induction k with
  | zero =>
   refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [ql]
  | succ k' ih =>
   obtain ⟨y,A,j,D,E⟩ := ih; simp only [ql,Fin.sum_univ_three,Fin.isValue,qo]
   have B : (-u)^(k'+1) = (-u)^k'*(-u) := pow_succ (-u) k'
   refine ⟨?_,?_,?_,?_,?_⟩ <;> (norm_num [Fin.ext_iff]; try rw [B]; try linarith)
   · rw [A,j]
   · rw [y,j]
   · rw [y,A,j]; ring
   · linear_combination -u*D
   · left; exact E.symm
 let p : ℕ → ℝ := fun k => ql u k 0 0+ql u k 0 1; let v : ℕ → ℝ := fun k => ql u k 0 2
 let w : ℕ → ℝ := fun k => ql u k 2 0+ql u k 2 1; let q : ℕ → ℝ := fun k => ql u k 2 2
 have e : ∀ k : ℕ, p (k+1) = u*p k+2*u*v k ∧ v (k+1) = u^2*p k+u^2*v k ∧ w (k+1) = u*w k+2*u*q k ∧ q
  (k+1) = u^2*w k+u^2*q k := fun k => by
  dsimp only [p,v,w,q]; simp only [ql,Fin.sum_univ_three,Fin.isValue,qo]
  refine ⟨?_,?_,?_,?_⟩ <;> (norm_num [Fin.ext_iff]; ring)
 have o : ∀ k : ℕ, p k+q k = q0X u k := fun k => by
  induction k using Nat.strong_induction_on with
  | h k ih =>
   rcases k with _ | _ | k'
   · dsimp [p,q,ql,q0X]; norm_num
   · obtain ⟨F,_,_,G⟩ := e 0; rw [F,G]; dsimp [p,v,w,q,ql,q0X]; norm_num
   · obtain ⟨H,J,K,M⟩ := e k'; obtain ⟨N,_,_,O⟩ := e (k'+1)
     change p (k'+2)+q (k'+2) = (u+u^2)*q0X u (k'+1)+u^3*q0X u k'
     rw [← ih k' (by omega),← ih (k'+1) (by omega),N,O,H,J,K,M]; ring
 obtain ⟨P,_,_,B,_⟩ := i r; linarith [o r]
private theorem q1C {r : ℕ} (hr : 1 ≤ r) (u : ℝ) :
 ∑ S ∈ @Finset.filter _ (qB r) (Classical.decPred _) (qD (2 * r)).powerset, u ^ S.card = q0X u r -
  (-u) ^ r := by
 have A : 0 < 2*r := by omega
 let Q : Fin 3 → ℝ := fun c => if c = 2 then u^2 else u
 have P : ∀ (k : ℕ) (a c : Fin 3), ql u (k+1) a c = ∑ o ∈ (univ : Finset (Fin (k+1) → Fin 3)).filter
  (fun o => qo a (o ⟨0,zero_lt_succ k⟩) = true ∧ o ⟨k,lt_succ_self k⟩ = c ∧ ∀ i : ℕ, (E : i < k) →
  qo (o ⟨i,lt_succ_of_lt E⟩) (o ⟨i+1,succ_lt_succ E⟩) = true), ∏ t : Fin (k+1), Q (o t) := by
  intro k; induction k with
  | zero =>
   intro a c; rw [ql]; have a8 : ∀ o : Fin 1 → Fin 3, ∏ t : Fin 1, Q (o t) = Q (o 0) := fun o => by
    simp [univ_unique]
   by_cases X : qo a c = true
   · rw [sum_eq_single a (fun b _ h => by simp [ql,h.symm]) (fun h => absurd (mem_univ a)
      h),sum_eq_single (fun _ : Fin 1 => c) (fun o J N => absurd (funext fun i => by
        rw [Fin.eq_zero i]; exact (mem_filter.mp J).2.2.1) N)
       (fun h => absurd (mem_filter.mpr ⟨mem_univ _,X,rfl, fun _ E => absurd E (Nat.not_lt_zero _)⟩)
        h), a8]
     simp [ql,X,Q]
   · rw [sum_eq_zero fun b _ => by
      by_cases a3 : a = b
      · subst a3; simp [ql,X]
      · simp [ql,a3],
      sum_eq_zero fun o J => by
       have ⟨H,M,_⟩ := (mem_filter.mp J).2; rw [M] at H; exact absurd H X]
  | succ k' ih =>
   intro a c; rw [ql,sum_congr rfl fun b _ => by rw [ih a b]]
   have a4 : ∀ b : Fin 3, (∑ o ∈ univ.filter (fun o : Fin (k'+1) → Fin 3 => qo a (o ⟨0,zero_lt_succ
    k'⟩) = true ∧ o ⟨k',lt_succ_self k'⟩ = b ∧ ∀ i : ℕ, (E : i < k') → qo (o ⟨i,lt_succ_of_lt E⟩) (o
    ⟨i+1,succ_lt_succ E⟩) = true), ∏ t : Fin (k'+1), Q (o t)) * (if qo b c = true then Q c else 0) =
    ∑ o ∈ univ.filter (fun o : Fin (k'+2) → Fin 3 => (qo a (o ⟨0,zero_lt_succ _⟩) = true ∧ o
    ⟨k'+1,lt_succ_self _⟩ = c ∧ ∀ i : ℕ, (E : i < k'+1) → qo (o ⟨i,lt_succ_of_lt E⟩) (o
    ⟨i+1,succ_lt_succ E⟩) = true) ∧ o ⟨k',by omega⟩ = b), ∏ t : Fin (k'+2), Q (o t) := fun b => by
    by_cases Y : qo b c = true
    · rw [if_pos Y,sum_mul]
      refine sum_bij (fun o _ => Fin.snoc o c)
       (fun o J => by
        obtain ⟨h0,W,G⟩ := (mem_filter.mp J).2
        refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_,fun i E => ?_⟩,?_⟩
        · simpa [Fin.snoc] using h0
        · simp [Fin.snoc]
        · by_cases a9 : i < k'
          · simpa [Fin.snoc,show i < k'+1 by omega,show i+1 < k'+1 by omega] using G i a9
          · have aa : i = k' := by omega
            subst aa; simp [Fin.snoc,W,Y]
        · simpa [Fin.snoc] using W)
       (fun s₁ _ s₂ _ he => funext fun t => by
        simpa [Fin.snoc,t.2] using congrFun he t.castSucc)
       (fun o J => by
        obtain ⟨⟨h0,W,G⟩,hkb⟩ := (mem_filter.mp J).2
        refine ⟨Fin.init o,mem_filter.mpr ⟨mem_univ _,h0,hkb, fun i E => G i (lt_succ_of_lt E)⟩,
         funext fun t => ?_⟩
        rcases Fin.lastCases (motive := fun t : Fin (k'+2) => t = Fin.last (k'+1) ∨ ∃ s : Fin
         (k'+1), t = s.castSucc)
         (Or.inl rfl) (fun s => Or.inr ⟨s,rfl⟩) t with rfl | ⟨s,rfl⟩
        · simp [Fin.snoc,Fin.last,W]
        · simp [Fin.snoc,Fin.init,s.2])
       (fun o _ => by
        conv_rhs => rw [Fin.prod_univ_castSucc]
        refine congrArg₂ ((· * ·) : ℝ → ℝ → ℝ) (prod_congr rfl fun i _ => ?_) ?_
        · simp [Fin.snoc,Nat.le_of_lt_succ i.2]
        · simp [Fin.snoc])
    · rw [if_neg Y,mul_zero]; symm; refine sum_eq_zero fun o J => ?_
      obtain ⟨⟨_,W,G⟩,hkb⟩ := (mem_filter.mp J).2
      have := G k' (lt_succ_self k'); rw [hkb,W] at this; exact absurd this Y
   change (∑ b : Fin 3,_*(if qo b c = true then Q c else 0)) = _
   rw [sum_congr rfl fun b _ => a4 b,← sum_biUnion fun b₁ _ b₂ _ N => disjoint_left.mpr fun o H M =>
    N ((mem_filter.mp H).2.2.symm.trans (mem_filter.mp M).2.2)]
   congr 1; ext o; simp
 rw [← q1K u r]; let k := r-1; have ab : r = k+1 := by omega
 let F : Fin 3 → Fin 3 := fun c => if c = 0 then 1 else if c = 1 then 0 else 2
 have ac : ql u r 0 1+ql u r 1 0+ql u r 2 2 = ∑ o ∈ (univ : Finset (Fin (k+1) → Fin 3)).filter (fun
  o => qo (F (o ⟨k,lt_succ_self k⟩)) (o ⟨0,zero_lt_succ k⟩) = true ∧ ∀ i : ℕ, (E : i < k) → qo (o
  ⟨i,lt_succ_of_lt E⟩) (o ⟨i+1,succ_lt_succ E⟩) = true), ∏ t : Fin (k+1), Q (o t) := by
  conv_lhs => rw [ab]
  have h3 : ∑ c : Fin 3, ∑ o ∈ (univ : Finset (Fin (k+1) → Fin 3)).filter (fun o => qo (F c) (o
   ⟨0,zero_lt_succ k⟩) = true ∧ o ⟨k,lt_succ_self k⟩ = c ∧ ∀ i : ℕ, (E : i < k) → qo (o
   ⟨i,lt_succ_of_lt E⟩) (o ⟨i+1,succ_lt_succ E⟩) = true), ∏ t : Fin (k+1), Q (o t) = ql u (k+1) 1
   0+ql u (k+1) 0 1+ql u (k+1) 2 2 := by
   rw [Fin.sum_univ_three]
   have f0 : F 0 = 1 := rfl; have f1 : F 1 = 0 := rfl; have f2 : F 2 = 2 := rfl
   rw [f0,f1,f2,← P k 1 0,← P k 0 1,← P k 2 2]
  have U : ql u (k+1) 0 1+ql u (k+1) 1 0+ql u (k+1) 2 2 = ∑ c : Fin 3, ∑ o ∈ univ.filter (fun o :
   Fin (k+1) → Fin 3 => qo (F c) (o ⟨0,zero_lt_succ k⟩) = true ∧ o ⟨k,lt_succ_self k⟩ = c ∧ ∀ i : ℕ,
   (E : i < k) → qo (o ⟨i,lt_succ_of_lt E⟩) (o ⟨i+1,succ_lt_succ E⟩) = true), ∏ t : Fin (k+1), Q (o
   t) := by
   symm; rw [h3]; ring
  refine U.trans ((sum_biUnion (s := univ) (f := fun o : Fin (k+1) → Fin 3 => ∏ t : Fin (k+1),Q (o
   t)) (fun c₁ _ c₂ _ N => disjoint_left.mpr fun o H M => N ((mem_filter.mp H).2.2.1.symm.trans
   (mem_filter.mp M).2.2.1))).symm.trans ?_)
  congr 1; ext o; simp only [mem_biUnion,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨c,H,hc,M⟩ => ⟨hc ▸ H,M⟩,fun ⟨H,M⟩ => ⟨_,H,rfl,M⟩⟩
 rw [ac]
 let B : (Fin (k+1) → Fin 3) → Finset (ZMod (2*r)) := fun o => (qD (2*r)).filter fun j => if h :
  j.val < r then o ⟨j.val,by omega⟩ ≠ 1
   else o ⟨j.val-r,by have := qa A j; omega⟩ ≠ 0
 symm; refine sum_bij (fun o _ => B o) ?_ ?_ ?_ ?_
 · intro o J; obtain ⟨hw,G⟩ := (mem_filter.mp J).2
   have D : ∀ (a : ℕ) (O : a < r), (((a : ZMod (2*r)) ∈ B o ↔ o ⟨a,by omega⟩ ≠ 1) ∧ (((a+r : ℕ) :
    ZMod (2*r)) ∈ B o ↔ o ⟨a,by omega⟩ ≠ 0)) := fun a O => by
    simp only [B,mem_filter,qx A,true_and,val_natCast,mod_eq_of_lt (by omega : a < 2*r),
     mod_eq_of_lt (by omega : a+r < 2*r),O, show ¬ a+r < r by
     omega, ↓reduceDIte, Nat.add_sub_cancel]
   refine (@mem_filter _ _ (Classical.decPred _)).mpr
    ⟨mem_powerset.mpr fun j hj => (mem_filter.mp hj).1,fun j => ?_,fun j => ?_⟩
   · have hj := qa A j; by_cases W : j.val < r
     · have H := D j.val W; rw [q4 A] at H
       rw [show j+(r : ZMod (2*r)) = ((j.val+r : ℕ) : ZMod (2*r)) by
        rw [Nat.cast_add,q4 A], H.1, H.2]
       have := (o ⟨j.val,by omega⟩).2; omega
     · have H := D (j.val-r) (by omega); have a5 : ((j.val-r+r : ℕ) : ZMod (2*r)) = j := by
        rw [show j.val-r+r = j.val by omega,q4 A]
       have ad : j+(r : ZMod (2*r)) = ((j.val-r : ℕ) : ZMod (2*r)) := by
        have e := congrArg (· + (r : ZMod (2*r))) a5.symm
        rwa [← Nat.cast_add,show j.val-r+r+r = (j.val-r)+2*r by
         omega,Nat.cast_add,natCast_self,add_zero] at e
       have ae := H.1; have a6 := H.2; rw [a5] at a6; rw [ad,ae,a6]
       generalize o ⟨j.val-r,by omega⟩ = sv; fin_cases sv <;> norm_num
   · have hj := qa A j; have Z : j+1 = ((j.val+1 : ℕ) : ZMod (2*r)) := by
      rw [Nat.cast_add,q4 A,Nat.cast_one]
     have K : ∀ x y : Fin 3, qo x y = true → (x ≠ 1 ∨ y ≠ 1) ∧ (x ≠ 0 ∨ y ≠ 0) := by
      intro x y h; fin_cases x <;> fin_cases y <;> simp [qo] at h ⊢
     by_cases H : j.val < k
     · rw [Z]; conv_lhs => rw [← q4 A j]
       rw [(D j.val (by omega)).1,(D (j.val+1) (by omega)).1]; exact (K _ _ (G j.val H)).1
     · by_cases M : j.val = k
       · rw [Z]; conv_lhs => rw [← q4 A j]
         rw [M,show k+1 = 0+r by omega,
          (D k (by omega)).1, (D 0 (by omega)).2]
         have := K _ _ hw; generalize o ⟨k,lt_succ_self k⟩ = sk, o ⟨0,zero_lt_succ k⟩ = s0 at hw ⊢
         fin_cases sk <;> fin_cases s0 <;> simp [F,qo] at hw ⊢
       · by_cases h3 : j.val < r+k
         · have O : j.val-r < k := by omega
           rw [Z]; conv_lhs => rw [← q4 A j]
           rw [show j.val+1 = (j.val-r+1)+r by omega,
            show j.val = (j.val-r)+r by omega,
            show j.val-r+r-r = j.val-r by omega,
            (D (j.val-r) (by omega)).2, (D (j.val-r+1) (by omega)).2]
           exact (K _ _ (G (j.val-r) O)).2
         · have a0 : j.val = r+k := by omega
           rw [Z]; conv_lhs => rw [← q4 A j]
           rw [a0,show ((r+k+1 : ℕ) : ZMod (2*r)) = ((0 : ℕ) : ZMod (2*r)) by
             rw [show r+k+1 = 2*r by omega,natCast_self,Nat.cast_zero],
            show r+k = k+r by omega, (D k (by omega)).2, (D 0 (by omega)).1]
           generalize o ⟨k,lt_succ_self k⟩ = sk, o ⟨0,zero_lt_succ k⟩ = s0 at hw ⊢
           fin_cases sk <;> fin_cases s0 <;> simp [F,qo] at hw ⊢
 · intro s₁ _ s₂ _ heq; funext t
   have H : (t.1 : ZMod (2*r)) ∈ B s₁ ↔ (t.1 : ZMod (2*r)) ∈ B s₂ := by rw [heq]
   have M : ((t.1+r : ℕ) : ZMod (2*r)) ∈ B s₁ ↔ ((t.1+r : ℕ) : ZMod (2*r)) ∈ B s₂ := by rw [heq]
   have := t.2; have e1 : (s₁ t ≠ 1) ↔ (s₂ t ≠ 1) := by
    simpa [B,qx A,val_natCast,mod_eq_of_lt (by omega : t.1 < 2*r), show t.1 < r by omega] using H
   have e2 : (s₁ t ≠ 0) ↔ (s₂ t ≠ 0) := by
    have a7 : ((t.1+r : ℕ) : ZMod (2*r)) ∈ B s₁ ↔ ((t.1+r : ℕ) : ZMod (2*r)) ∈ B s₂ := by
     simpa only [Nat.cast_add] using M
    simp only [B,mem_filter,qx A,true_and,val_natCast,mod_eq_of_lt (by omega : t.1+r < 2*r), show ¬
     t.1+r < r by omega,
     ↓reduceDIte, Nat.add_sub_cancel] at a7
    exact a7
   generalize s₁ t = a, s₂ t = b at e1 e2; fin_cases a <;> fin_cases b <;> simp at e1 e2 ⊢
 · intro S hS; obtain ⟨af,H,M⟩ := (@mem_filter _ _ (Classical.decPred _)).mp hS; let _ := af
   let o : Fin (k+1) → Fin 3 := fun t => if (t.1 : ZMod (2*r)) ∈ S then (if ((t.1+r : ℕ) : ZMod
    (2*r)) ∈ S then 2 else 0)
    else 1
   have p : ∀ t : Fin (k+1), ((o t ≠ 1 ↔ (t.1 : ZMod (2*r)) ∈ S) ∧ (o t ≠ 0 ↔ ((t.1+r : ℕ) : ZMod
    (2*r)) ∈ S)) := fun t => by
    have ho := H (t.1 : ZMod (2*r)); rw [← Nat.cast_add] at ho
    dsimp only [o]; by_cases O : (t.1 : ZMod (2*r)) ∈ S
    · by_cases T : ((t.1+r : ℕ) : ZMod (2*r)) ∈ S
      · simp only [O,T,↓reduceIte,ne_eq,Fin.ext_iff,iff_true]; norm_num
      · simp only [O,T,↓reduceIte,ne_eq,Fin.ext_iff,not_true_eq_false,iff_self,iff_true]; norm_num
    · have T : ((t.1+r : ℕ) : ZMod (2*r)) ∈ S := ho.resolve_left O
      simp only [O,T,↓reduceIte,ne_eq,Fin.ext_iff,not_true_eq_false,iff_self,iff_true]; norm_num
   have ag : B o = S := by
    ext j; have hj := qa A j; simp only [B,mem_filter,qx A,true_and]; split_ifs with W
    · rw [(p ⟨j.val,by omega⟩).1,q4 A]
    · rw [(p ⟨j.val-r,by omega⟩).2,show j.val-r+r = j.val by omega,
       q4 A]
   refine ⟨o,mem_filter.mpr ⟨mem_univ _,?_,fun i E => ?_⟩,ag⟩
   · have O := M (k : ZMod (2*r)); have T := M ((k+r : ℕ) : ZMod (2*r))
     rw [show (k : ZMod (2*r))+1 = ((0+r : ℕ) : ZMod (2*r)) by
      rw [← Nat.cast_add_one,show k+1 = 0+r by omega]] at O
     rw [show ((k+r : ℕ) : ZMod (2*r))+1 = ((0 : ℕ) : ZMod (2*r)) by
      rw [← Nat.cast_add_one,show k+r+1 = 2*r by omega,natCast_self,
       Nat.cast_zero]] at T
     rw [← (p ⟨k,lt_succ_self k⟩).1,← (p ⟨0,zero_lt_succ k⟩).2] at O
     rw [← (p ⟨k,lt_succ_self k⟩).2,← (p ⟨0,zero_lt_succ k⟩).1] at T
     generalize o ⟨k,lt_succ_self k⟩ = sk, o ⟨0,zero_lt_succ k⟩ = s0 at O T
     fin_cases sk <;> fin_cases s0 <;> simp [F,qo] at O T ⊢
   · have O := M (i : ZMod (2*r)); have T := M ((i+r : ℕ) : ZMod (2*r))
     rw [← Nat.cast_add_one,← (p ⟨i,lt_succ_of_lt E⟩).1,← (p ⟨i+1,succ_lt_succ E⟩).1] at O
     rw [← Nat.cast_add_one,show i+r+1 = i+1+r by omega,
      ← (p ⟨i,lt_succ_of_lt E⟩).2,
      ← (p ⟨i+1,succ_lt_succ E⟩).2] at T
     generalize o ⟨i,lt_succ_of_lt E⟩ = si, o ⟨i+1,succ_lt_succ E⟩ = si1 at O T
     fin_cases si <;> fin_cases si1 <;> simp [qo] at O T ⊢
 · intro o _; have a1 : (B o).card = ∑ t : Fin (k+1), if o t = 2 then 2 else 1 := by
    have V : ∀ t : Fin (k+1), (t.1 : ZMod (2*r)) ≠ ((t.1+r : ℕ) : ZMod (2*r)) := fun t h => absurd
     (q3 (by omega) (by omega) h) (by omega)
    have ah : B o = univ.biUnion fun t : Fin (k+1) => (if o t ≠ 1 then {(t.1 : ZMod (2*r))} else ∅)
     ∪ (if o t ≠ 0 then {((t.1+r : ℕ) : ZMod (2*r))} else ∅) := by
     ext j; have hj := qa A j
     simp only [B,mem_filter,qx A,true_and,mem_biUnion,mem_univ, mem_union]; split_ifs with W
     · refine ⟨fun h => ⟨⟨j.val,by omega⟩,Or.inl (by simp [h,q4 A])⟩,?_⟩
       rintro ⟨t,h | h⟩ <;> split_ifs at h with hs
       · have := t.2
         have he := q3 (by omega) (by omega)
          ((q4 A j).trans (mem_singleton.mp h))
         have : (⟨j.val,by omega⟩ : Fin (k+1)) = t := Fin.ext he; rwa [this]
       · simp at h
       · exfalso; have := t.2; have := q3 (by omega) (by omega)
          ((q4 A j).trans (mem_singleton.mp h)); omega
       · simp at h
     · refine ⟨fun h => ⟨⟨j.val-r,by omega⟩,Or.inr (by
        simp [h,show j.val-r+r = j.val by omega,q4 A])⟩, ?_⟩
       rintro ⟨t,h | h⟩ <;> split_ifs at h with hs
       · exfalso; have := t.2; have := q3 hj (by omega)
          ((q4 A j).trans (mem_singleton.mp h)); omega
       · simp at h
       · have := t.2
         have he := q3 hj (by omega)
          ((q4 A j).trans (mem_singleton.mp h))
         have a2 : (⟨j.val-r,by omega⟩ : Fin (k+1)) = t := Fin.ext (by dsimp; omega)
         rwa [a2]
       · simp at h
    rw [ah,card_biUnion fun t₁ _ t₂ _ N => disjoint_left.mpr fun j H M => by
     have hv : ∀ t : Fin (k+1), j ∈ (if o t ≠ 1 then {(t.1 : ZMod (2*r))} else ∅) ∪ (if o t ≠ 0 then
      {((t.1+r : ℕ) : ZMod (2*r))} else ∅) → j.val % r = t.1 := fun t ht => by
      rcases mem_union.mp ht with h | h <;> split_ifs at h
      · rw [mem_singleton.mp h,val_natCast,mod_eq_of_lt (by omega : t.1 < 2*r), mod_eq_of_lt (by
         omega)]
      · simp at h
      · rw [mem_singleton.mp h,val_natCast,mod_eq_of_lt (by omega : t.1+r < 2*r),
         add_mod_right,mod_eq_of_lt (by omega)]
      · simp at h
     exact N (Fin.ext ((hv t₁ H).symm.trans (hv t₂ M)))]
    refine sum_congr rfl fun t _ => ?_
    have N := V t; have := t.2; generalize o t = c; fin_cases c
    · simp
    · simp
    · simpa using card_pair N
   rw [a1,← prod_pow_eq_pow_sum]; exact prod_congr rfl fun t _ => by split_ifs <;> simp [Q, *]
private theorem q0o {r : ℕ} (e : 1 ≤ r) (x : ℝ) :
 HasSum (fun m : ℕ => (qI m r : ℝ) * x ^ m / (m.factorial : ℝ))
  (q0X (exp x - 1) r - (-(exp x - 1)) ^ r) := by
 rw [← q1C e (exp x-1)]; let Ms := @Finset.filter _ (qB r) (Classical.decPred _) (qD (2*r)).powerset
 exact (hasSum_sum fun S (_ : S ∈ Ms) => qH S.card x).congr_fun fun m => by
  rw [q0B m e,cast_sum,sum_mul,sum_div]
private theorem q1X (u : ℝ) (D : |u| ≤ 1 / 2) :
 ∃ μ₁ μ₂ : ℂ, (1 - μ₁) * (1 - μ₂) = ((1 - u - u ^ 2 - u ^ 3 : ℝ) : ℂ) ∧ ‖μ₁‖ ≤ 2 * |u| ∧ ‖μ₂‖ ≤ 2 *
  |u| ∧ (∀ r : ℕ, ((q0X u r : ℝ) : ℂ) = μ₁ ^ r + μ₂ ^ r) := by
 let e : ℂ := u; let i : ℂ := (e+e^2)^2+4*e^3; let δ : ℂ := i^((1/2 : ℝ) : ℂ)
 have hδ2 : δ ^ 2 = i := by
  dsimp only [δ]; rw [← Complex.cpow_nat_mul]; norm_num
 let μ₁ : ℂ := (e+e^2 + δ)/2; let μ₂ : ℂ := (e+e^2 - δ)/2
 have j : μ₁ + μ₂ = e+e^2 := by dsimp [μ₁,μ₂]; ring
 have o : μ₁ * μ₂ = -e^3 := by
  have : 4*(μ₁ * μ₂) = (e+e^2)^2 - δ ^ 2 := by dsimp [μ₁,μ₂]; ring
  rw [hδ2] at this; dsimp [i] at this; linear_combination this/4
 have y : ∀ r : ℕ, ((q0X u r : ℝ) : ℂ) = μ₁ ^ r + μ₂ ^ r := fun r => by
  induction r using Nat.strong_induction_on with
  | h r ih =>
   rcases r with _ | _ | r'
   · simp [q0X]; norm_num
   · simp [q0X,e,← j]
   · simp only [q0X,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow]
     rw [ih (r'+1) (by omega),ih r' (by omega)]
     change (e+e^2)*(μ₁ ^ (r'+1) + μ₂ ^ (r'+1)) + e^3*(μ₁ ^ r' + μ₂ ^ r') = μ₁ ^ (r'+2) + μ₂ ^
      (r'+2)
     rw [← j,show e^3 = -(μ₁ * μ₂) by rw [o,neg_neg]]; ring
 have A : ‖μ₁‖ ≤ 2 * |u| ∧ ‖μ₂‖ ≤ 2 * |u| := by
  have p : ‖e‖ = |u| := Complex.norm_real u
  have E : |u| ^ 2 ≤ (1/2) * |u| := by nlinarith [abs_nonneg u]
  have F : ‖i‖ ≤ (9/4)^2 * |u| ^ 2 := by
   calc
    ‖i‖ ≤ ‖(e+e^2)^2‖ + ‖4*e^3‖ := norm_add_le _ _
    _ ≤ (|u| + |u| ^ 2)^2+4 * |u| ^ 3 := by
     rw [norm_pow,norm_mul,norm_pow,p,Complex.norm_ofNat]
     gcongr; exact (norm_add_le _ _).trans (by rw [norm_pow,p])
    _ ≤ (9/4)^2 * |u| ^ 2 := by
     have G : |u| ^ 3 ≤ (1/2) * |u| ^ 2 := by nlinarith [sq_nonneg |u|]
     nlinarith [abs_nonneg u,sq_nonneg |u|]
  have hδn : ‖δ‖ ≤ (9/4) * |u| := by
   have H : ‖δ‖ ^ 2 = ‖i‖ := by rw [← norm_pow,hδ2]
   nlinarith [norm_nonneg δ,abs_nonneg u]
  have B : ‖e+e^2‖ ≤ (3/2) * |u| := ((norm_add_le _ _).trans (by rw [norm_pow,p])).trans (by
   linarith)
  refine ⟨?_,?_⟩
  · dsimp only [μ₁]; rw [norm_div,Complex.norm_ofNat]; linarith [norm_add_le (e+e^2) δ,abs_nonneg u]
  · dsimp only [μ₂]; rw [norm_div,Complex.norm_ofNat]; linarith [norm_sub_le (e+e^2) δ,abs_nonneg u]
 refine ⟨μ₁,μ₂,?_,A.1,A.2,y⟩; push_cast; change (1 - μ₁)*(1 - μ₂) = 1-e-e^2-e^3
 linear_combination -j+o
private theorem q1i {x : ℝ} (hx : |x| < 1 / 5) :
 let u : ℝ := exp x-1
 HasSum (fun r : ℕ => (q0X u (r+1)-(-u)^(r+1))/(4*((r+1 : ℕ) : ℝ)))
  (-(1/4)*Real.log (1-u-u^2-u^3)+x/4) := by
 intro u; have U : |x| ≤ 1 := by linarith
 have Q : |u| < 1/4 := by
  have hb := exp_bound U (n := 2) (by norm_num)
  simp only [sum_range_succ,sum_range_zero,factorial,pow_zero,pow_one,Nat.cast_one, div_one,
   zero_add] at hb
  have : |u-x| ≤ |x| ^ 2*(3/4) := by
   convert hb using 1
   · exact congrArg abs (by dsimp only [u]; ring)
   · norm_num
  have h1 : |u| ≤ |x| + |x| ^ 2*(3/4) := by
   have := abs_add_le (u-x) x; rw [sub_add_cancel] at this; linarith
  nlinarith [abs_nonneg x]
 obtain ⟨μ₁,μ₂,F,a4,a5,p⟩ := q1X u (by linarith); have a6 : ‖μ₁‖ < 1 := by linarith
 have a7 : ‖μ₂‖ < 1 := by linarith
 let w : ℝ := u+u^2+u^3; have S : |w| < 1 := by
  have : |w| ≤ |u| + |u| ^ 2 + |u| ^ 3 := by
   dsimp only [w]; linarith [abs_add_le (u+u^2) (u^3),abs_add_le u (u^2),abs_pow u 2,abs_pow u 3]
  nlinarith [abs_nonneg u]
 have j : HasSum (fun r : ℕ => q0X u (r+1)/((r+1 : ℕ) : ℝ))
  (-Real.log (1-w)) := by
  have A : μ₁ + μ₂ = ((u+u^2 : ℝ) : ℂ) := by
   have G := p 1; rw [pow_one,pow_one] at G; rw [← G]; rfl
  have H : μ₁ * μ₂ = ((-u^3 : ℝ) : ℂ) := by
   have : (1 - μ₁)*(1 - μ₂) = 1-(μ₁ + μ₂) + μ₁ * μ₂ := by ring
   rw [F,A] at this; push_cast at this ⊢; linear_combination -this
  let g : ℝ → ℝ := fun t => (u+u^2+2*t*u^3)/(1-t*(u+u^2)-t^2*u^3)
  have e : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1-t*(u+u^2)-t^2*u^3 := fun t i => by
    have J : |t| ≤ 1 := by rw [abs_of_nonneg i.1]; exact i.2
    have h1 : |t*(u+u^2)| ≤ |u| + |u| ^ 2 := by
     rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) J).trans
      ((abs_add_le _ _).trans (by rw [abs_pow]))
    have h2 : |t^2*u^3| ≤ |u| ^ 3 := by
     rw [abs_mul,abs_pow,abs_pow]
     exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg t) J)
    have a8 : |u| ^ 2 < 1/16 := by nlinarith [abs_nonneg u]
    have a9 : |u| ^ 3 < 1/64 := by nlinarith [abs_nonneg u]
    linarith [le_abs_self (t*(u+u^2)),le_abs_self (t^2*u^3)]
  have V : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasSum (fun r : ℕ => q0X u (r+1)*t^r) (g t) := fun t i => by
   have aa : ‖(t : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,norm_eq_abs,abs_of_nonneg i.1]; exact i.2
   have W := (hasSum_geometric_of_norm_lt_one (ξ := (t : ℂ) * μ₁) (by
    rw [norm_mul]; nlinarith [norm_nonneg μ₁])).mul_left μ₁
   have X := (hasSum_geometric_of_norm_lt_one (ξ := (t : ℂ) * μ₂) (by
    rw [norm_mul]; nlinarith [norm_nonneg μ₂])).mul_left μ₂
   have Y : HasSum (fun r : ℕ => ((q0X u (r+1)*t^r : ℝ) : ℂ)) ((g t : ℝ) : ℂ) := by
    have Z : HasSum (fun r : ℕ => ((q0X u (r+1)*t^r : ℝ) : ℂ))
     (μ₁ * (1-(t : ℂ) * μ₁)⁻¹ + μ₂ * (1-(t : ℂ) * μ₂)⁻¹) :=
     (W.add X).congr_fun fun r => by
      simp only [Complex.ofReal_mul,Complex.ofReal_pow,p (r+1)]
      change (μ₁ ^ (r+1) + μ₂ ^ (r+1))*(t : ℂ)^r = μ₁ * ((t : ℂ) * μ₁)^r + μ₂ * ((t : ℂ) * μ₂)^r
      rw [mul_pow,mul_pow]; ring
    suffices hv : ((g t : ℝ) : ℂ) = μ₁ * (1-(t : ℂ) * μ₁)⁻¹ + μ₂ * (1-(t : ℂ) * μ₂)⁻¹ by
     rwa [← hv] at Z
    have K : 1-(t : ℂ) * μ₁ ≠ 0 := sub_ne_zero.mpr fun h => by
     have := congrArg norm h.symm; rw [norm_one,norm_mul] at this; nlinarith [norm_nonneg μ₁]
    have M : 1-(t : ℂ) * μ₂ ≠ 0 := sub_ne_zero.mpr fun h => by
     have := congrArg norm h.symm; rw [norm_one,norm_mul] at this; nlinarith [norm_nonneg μ₂]
    have B : (1-(t : ℂ) * μ₁)*(1-(t : ℂ) * μ₂) = ((1-t*(u+u^2)-t^2*u^3 : ℝ) : ℂ) := by
     calc
      (1-(t : ℂ) * μ₁)*(1-(t : ℂ) * μ₂)
       = 1-(t : ℂ)*(μ₁ + μ₂)+(t : ℂ)^2*(μ₁ * μ₂) := by ring
      _ = _ := by rw [A,H]; push_cast; ring
    have D : μ₁ * (1-(t : ℂ) * μ₂) + μ₂ * (1-(t : ℂ) * μ₁) = ((u+u^2+2*t*u^3 : ℝ) : ℂ) := by
     calc
      μ₁ * (1-(t : ℂ) * μ₂) + μ₂ * (1-(t : ℂ) * μ₁)
       = (μ₁ + μ₂)-2*(t : ℂ)*(μ₁ * μ₂) := by ring
      _ = _ := by rw [A,H]; push_cast; ring
    dsimp only [g]; rw [Complex.ofReal_div,← B,← D,inv_eq_one_div,inv_eq_one_div,mul_one_div,
     mul_one_div, div_add_div _ _ K M, mul_comm (1-(t : ℂ) * μ₁) μ₂]
   simpa only [comp_def,Complex.reCLM_apply,Complex.ofReal_re] using Complex.reCLM.hasSum Y
  have N : HasSum (fun r : ℕ => ∫ t : ℝ in (0 : ℝ)..1,q0X u (r+1)*t^r)
   (∫ t : ℝ in (0 : ℝ)..1,g t) := by
   refine hasSum_integral_of_dominated_convergence
    (fun r _ => 2*(1/2 : ℝ)^r)
    (fun r => (continuous_const.mul (continuous_pow r)).aestronglyMeasurable)
    (fun r => Eventually.of_forall fun t i => ?_)
    (Eventually.of_forall fun _ _ => (summable_geometric_of_lt_one (by norm_num) (by
     norm_num)).mul_left 2)
    intervalIntegrable_const
    (Eventually.of_forall fun t i => by
     rw [Set.uIoc_of_le zero_le_one] at i; exact V t ⟨i.1.le,i.2⟩)
   rw [Set.uIoc_of_le zero_le_one] at i; have a0 : |q0X u (r+1)| ≤ 2*(1/2 : ℝ)^(r+1) := by
    have Y : ‖((q0X u (r+1) : ℝ) : ℂ)‖ ≤ ‖μ₁‖ ^ (r+1) + ‖μ₂‖ ^ (r+1) := by
     rw [p (r+1)]; exact (norm_add_le _ _).trans (by rw [norm_pow,norm_pow])
    rw [Complex.norm_real,norm_eq_abs] at Y
    have h1 : ‖μ₁‖ ^ (r+1) ≤ (1/2 : ℝ)^(r+1) := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    have h2 : ‖μ₂‖ ^ (r+1) ≤ (1/2 : ℝ)^(r+1) := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
    linarith
   rw [norm_eq_abs,abs_mul,abs_pow,abs_of_pos i.1]
   calc
    |q0X u (r+1)| * t^r ≤ (2*(1/2 : ℝ)^(r+1))*1 := mul_le_mul a0 (pow_le_one₀ i.1.le i.2)
     (pow_nonneg i.1.le r) (by positivity)
    _ ≤ 2*(1/2 : ℝ)^r := by
     rw [pow_succ]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1/2 by norm_num) r]
  have a1 : ∀ r : ℕ, ∫ t : ℝ in (0 : ℝ)..1, q0X u (r+1)*t^r = q0X u (r+1)/((r+1 : ℕ) : ℝ) := fun r
   => by
   have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
    (fun y : ℝ => (q0X u (r+1)/((r+1 : ℕ) : ℝ))*y^(r+1))
    (q0X u (r+1)*t^r) t := fun t _ => by
    have a2 : ((r+1 : ℕ) : ℝ) ≠ 0 := cast_ne_zero.mpr (succ_ne_zero r)
    have T := (hasDerivAt_pow (r+1) t).const_mul (q0X u (r+1)/((r+1 : ℕ) : ℝ))
    rw [Nat.add_sub_cancel] at T; exact T.congr_deriv (by field_simp [a2])
   rw [integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul (continuous_pow
    r)).intervalIntegrable 0 1)]
   simp only [one_pow,mul_one,ne_eq,Nat.add_eq_zero_iff,one_ne_zero,and_false,not_false_eq_true,
    zero_pow, mul_zero, sub_zero]
  have O : ∫ t : ℝ in (0 : ℝ)..1, g t = -Real.log (1-w) := by
   have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => -Real.log (1-y*(u+u^2)-y^2*u^3)) (g
    t) t := fun t i => by
     rw [Set.uIcc_of_le zero_le_one] at i
     have hp : HasDerivAt (fun y : ℝ => 1-y*(u+u^2)-y^2*u^3)
      (-(u+u^2+2*t*u^3)) t := by
      have T := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const (u+u^2))).sub
       ((hasDerivAt_pow 2 t).mul_const (u^3)))
      exact T.congr_deriv (by push_cast; ring)
     exact (hp.log (e t i).ne').neg.congr_deriv (by dsimp only [g]; ring)
   have a3 : ContinuousOn g (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuous_const.add ((continuous_const.mul continuous_id).mul
     continuous_const)).continuousOn.div
     (((continuous_const.sub (continuous_id.mul continuous_const)).sub ((continuous_pow 2).mul
      continuous_const)).continuousOn)
     fun t i => (e t i).ne'
   rw [integral_eq_sub_of_hasDerivAt hd a3.intervalIntegrable]
   simp only [one_mul,one_pow,zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow, log_one, neg_zero, w]
   congr 2; ring
  rw [← O]; exact N.congr_fun fun r => (a1 r).symm
 have o : HasSum (fun r : ℕ => (-u)^(r+1)/((r+1 : ℕ) : ℝ)) (-x) := by
  have := qX (show |-u| < 1 by rw [abs_neg]; linarith)
  rwa [show 1 - -u = exp x by dsimp [u]; ring,log_exp] at this
 have E := (j.sub o).mul_left (1/4 : ℝ)
 have P : HasSum (fun r : ℕ => (q0X u (r+1)-(-u)^(r+1))/(4*((r+1 : ℕ) : ℝ)))
  ((1/4)*(-Real.log (1-w) - -x)) :=
  E.congr_fun fun r => by ring
 rw [show 1-w = 1-u-u^2-u^3 by dsimp only [w]; ring,
  show (1/4 : ℝ)*(-Real.log (1-u-u^2-u^3) - -x) = -(1/4)*Real.log (1-u-u^2-u^3)+x/4 by ring] at P
 exact P
private theorem q1a {m r : ℕ} (A : 5 ≤ r) :
 standardGaleCount m r = qI m r := by
 unfold standardGaleCount qI; congr 1; ext B
 refine ⟨fun h => ⟨by omega,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩, fun h => ⟨by
  omega,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,fun j => ?_⟩⟩
 have o : 1 ≤ (B (j+((1 : ℕ) : ZMod (2*r)))).card + (B (j+((2 : ℕ) : ZMod (2*r)))).card := by
  rcases h.2.2.2.2 (j+((1 : ℕ) : ZMod (2*r))) with hn | hn
  · have := Finset.card_pos.mpr hn; omega
  · rw [add_assoc,show ((1 : ℕ) : ZMod (2*r))+1 = ((2 : ℕ) : ZMod (2*r)) by
     push_cast; ring] at hn
    have := Finset.card_pos.mpr hn; omega
 have p : 1 ≤ (B (j+((3 : ℕ) : ZMod (2*r)))).card + (B (j+((4 : ℕ) : ZMod (2*r)))).card := by
  rcases h.2.2.2.2 (j+((3 : ℕ) : ZMod (2*r))) with hn | hn
  · have := Finset.card_pos.mpr hn; omega
  · rw [add_assoc,show ((3 : ℕ) : ZMod (2*r))+1 = ((4 : ℕ) : ZMod (2*r)) by
     push_cast; ring] at hn
    have := Finset.card_pos.mpr hn; omega
 have e : ({1,2,3,4} : Finset ℕ) ⊆ Ico 1 r := fun t y => by
  simp only [mem_insert,mem_singleton] at y; refine mem_Ico.mpr ?_; omega
 have i : ∑ t ∈ ({1,2,3,4} : Finset ℕ), (B (j+(t : ZMod (2*r)))).card = (B (j+((1 : ℕ) : ZMod
  (2*r)))).card+(B (j+((2 : ℕ) : ZMod (2*r)))).card + ((B (j+((3 : ℕ) : ZMod (2*r)))).card+(B (j+((4
  : ℕ) : ZMod (2*r)))).card) := by
  simp only [sum_insert (by norm_num : (1 : ℕ) ∉ ({2,3,4} : Finset ℕ)),sum_insert (by
   norm_num : (2 : ℕ) ∉ ({3,4} : Finset ℕ)),sum_pair (by norm_num : (3 : ℕ) ≠ 4)]; omega
 exact (by omega : 2 ≤ _).trans (i ▸ sum_le_sum_of_subset e)
private def qe (r : ℕ) (S : Finset (ZMod (2 * r))) : Finset (ZMod (2 * r)) := if r = 2 then S
 else if r = 3 then S.filter fun j => j-1 ∉ S ∨ j+1 ∉ S
 else if r = 4 then S.filter fun j => j-1 ∉ S ∧ j+1 ∉ S
 else ∅
private theorem q0x (m : ℕ) {r : ℕ} (U : 3 ≤ r) (V : r ≤ 4) :
 standardGaleCount m r = ∑ S ∈ @Finset.filter _ (qB r) (Classical.decPred _) (qD (2 * r)).powerset,
  (qj m (qe r S).card (S \ qe r S).card).card := by
 have K : 0 < 2*r := by omega
 let _ : Fintype (ZMod (2*r)) := @ZMod.fintype (2*r) ⟨K.ne'⟩
 let Ms := @Finset.filter _ (qB r) (Classical.decPred _) (qD (2*r)).powerset
 let F : Finset (ZMod (2*r)) → Set (ZMod (2 * r) → Finset (Fin m)) := fun S => {B | (∀ j₁ j₂,j₁ ≠ j₂
  → Disjoint (B j₁) (B j₂)) ∧ (∀ i,∃ j,i ∈ B j) ∧
   (∀ j,(B j).Nonempty ↔ j ∈ S) ∧ (∀ j ∈ qe r S,2 ≤ (B j).card)}
 have O : ∀ S, qe r S ⊆ S := fun S => by
  unfold qe; split_ifs <;> simp [filter_subset]
 have p : ∀ S, qB r S → ∀ B : ZMod (2 * r) → Finset (Fin m), (∀ j,(B j).Nonempty ↔ j ∈ S) → ((∀ j :
  ZMod (2*r),2 ≤ ∑ t ∈ Ico 1 r,(B (j+(t : ZMod (2*r)))).card) ↔ (∀ j ∈ qe r S,2 ≤ (B j).card)) :=
  fun S o B hsup => by
  have y : ∀ j, j ∉ S → (B j).card = 0 := fun j M => Finset.card_eq_zero.mpr
   (not_nonempty_iff_eq_empty.mp (mt (hsup j).mp M))
  have e : ∀ j, j ∈ S → 1 ≤ (B j).card := fun j M => Finset.card_pos.mpr ((hsup j).mpr M)
  rcases (show r = 3 ∨ r = 4 by omega) with rfl | rfl
  · simp only [qe,show (3 : ℕ) ≠ 2 by norm_num,↓reduceIte,mem_filter,
     show Ico 1 3 = {1, 2} by ext t; simp; omega,
     sum_pair (by norm_num : (1 : ℕ) ≠ 2), Nat.cast_one, cast_ofNat]
    refine ⟨fun h j ⟨_,ho⟩ => ?_,fun h j => ?_⟩
    · rcases ho with G | H
      · have := h (j-2)
        rw [show j-2+(1 : ZMod 6) = j-1 by ring,
         show j-2+(2 : ZMod 6) = j by ring, y _ G, zero_add] at this; exact this
      · have := h (j-1)
        rw [show j-1+(1 : ZMod 6) = j by ring,
         show j-1+(2 : ZMod 6) = j+1 by ring, y _ H, add_zero] at this; exact this
    · by_cases E : j+1 ∈ S <;> by_cases D : j+2 ∈ S
      · have := e _ E; have := e _ D; omega
      · have := h (j+1) ⟨E,Or.inr (by rwa [show j+1+1 = j+2 by ring])⟩; omega
      · have := h (j+2) ⟨D,Or.inl (by rwa [show j+2-1 = j+1 by ring])⟩; omega
      · exact absurd (o.2 (j+1)) (by rw [show j+1+1 = j+2 by ring]; simp [E,D])
  · simp only [qe,show (4 : ℕ) ≠ 2 by norm_num,show (4 : ℕ) ≠ 3 by norm_num,
     ↓reduceIte, mem_filter,
     show Ico 1 4 = {1, 2, 3} by ext t; simp; omega,
     sum_insert (by norm_num : (1 : ℕ) ∉ ({2,3} : Finset ℕ)),
     sum_pair (by norm_num : (2 : ℕ) ≠ 3), Nat.cast_one, cast_ofNat]
    refine ⟨fun h j ⟨_,G,H⟩ => ?_,fun h j => ?_⟩
    · have := h (j-2)
      rw [show j-2+(1 : ZMod 8) = j-1 by ring,show j-2+(2 : ZMod 8) = j by ring,
       show j-2+(3 : ZMod 8) = j+1 by ring, y _ G, y _ H] at this; omega
    · by_cases E : j+1 ∈ S <;> by_cases J : j+3 ∈ S
      · have := e _ E; have := e _ J; omega
      · have D : j+2 ∈ S := by
         have := o.2 (j+2); rw [show j+2+1 = j+3 by ring] at this; exact this.resolve_right J
        have := e _ E; have := e _ D; omega
      · have D : j+2 ∈ S := by
         simpa [show j+1+1 = j+2 by ring] using (o.2 (j+1)).resolve_left E
        have := e _ D; have := e _ J; omega
      · have D : j+2 ∈ S := by
         simpa [show j+1+1 = j+2 by ring] using (o.2 (j+1)).resolve_left E
        have := h (j+2) ⟨D,by rwa [show j+2-1 = j+1 by ring],
         by rwa [show j+2+1 = j+3 by ring]⟩; omega
 have P : {B : ZMod (2 * r) → Finset (Fin m) | IsStandardGaleDiagram r B} = ⋃ S ∈ Ms, F S := by
  ext B; simp only [Set.mem_ofPred_eq,Set.mem_iUnion]; constructor
  · intro N; let S := (qD (2*r)).filter fun j => (B j).Nonempty
    have A : ∀ j, j ∈ S ↔ (B j).Nonempty := fun j => by simp [S,qx K]
    have o : qB r S := ⟨fun j => by simp only [A]; exact N.2.2.2.1 j,
     fun j => by simp only [A]; exact N.2.2.2.2.1 j⟩
    refine ⟨S,(@mem_filter _ _ (Classical.decPred _)).mpr ⟨mem_powerset.mpr fun j M =>
     (mem_filter.mp M).1,o⟩, N.2.1, N.2.2.1, fun j => (A j).symm, (p S o B fun j => (A j).symm).mp
     N.2.2.2.2.2⟩
  · rintro ⟨S,hS,E,D,J,h4⟩; have o := ((@mem_filter _ _ (Classical.decPred _)).mp hS).2
    exact ⟨by omega,E,D,fun j => by simp only [J]; exact o.1 j,
     fun j => by simp only [J]; exact o.2 j, (p S o B J).mpr h4⟩
 have Q : ∀ T : Finset (Finset (ZMod (2*r))), (∀ S₁ ∈ T,∀ S₂ ∈ T,S₁ ≠ S₂ → Disjoint (F S₁) (F S₂)) →
  (⋃ S ∈ T,F S).ncard = ∑ S ∈ T, (F S).ncard := fun T => by
  let _ := Classical.decEq (Finset (ZMod (2*r)))
  refine Finset.induction_on T (by simp) fun S₀ T' hns ih hd => ?_
  rw [Finset.set_biUnion_insert,Set.ncard_union_eq (Set.disjoint_iUnion₂_right.mpr fun S hS => hd S₀
   (mem_insert_self _ _) S (mem_insert_of_mem hS) fun W => hns (W ▸ hS)) (Set.toFinite _)
   (Set.toFinite _),ih fun S₁ h₁ S₂ h₂ => hd S₁ (mem_insert_of_mem h₁) S₂ (mem_insert_of_mem
   h₂),sum_insert hns]
 unfold standardGaleCount
 rw [P,Q Ms fun S₁ _ S₂ _ hne => Set.disjoint_left.mpr fun B E D => hne (Finset.ext fun j =>
  (E.2.2.1 j).symm.trans (D.2.2.1 j))]
 exact sum_congr rfl fun S _ => q0c S (qe r S) (O S)
private def q0h (p : Fin 3 × Fin 3 × Fin 3) (k : ℕ) : Bool := match k % 6 with
 | 0 => !(p.1 == 1) | 1 => !(p.2.1 == 1) | 2 => !(p.2.2 == 1)
 | 3 => !(p.1 == 0) | 4 => !(p.2.1 == 0) | _ => !(p.2.2 == 0)
private def q26 (p : Fin 3 × Fin 3 × Fin 3) : Bool := (q0h p 0 || q0h p 1) && (q0h p 1 || q0h p 2)
 && (q0h p 2 || q0h p 3) &&
 (q0h p 3 || q0h p 4) && (q0h p 4 || q0h p 5) && (q0h p 5 || q0h p 0)
private def q22 (p : Fin 3 × Fin 3 × Fin 3) (i : Fin 6) : Bool := q0h p i.1 && (!q0h p (i.1+5) ||
 !q0h p (i.1+1))
private def q27 (p : Fin 3 × Fin 3 × Fin 3) : ℕ := ∑ i : Fin 6, if q22 p i = true then 1 else 0
private def q28 (p : Fin 3 × Fin 3 × Fin 3) : ℕ := ∑ i : Fin 6, if (q0h p i.1 && !q22 p i) = true
 then 1 else 0
private theorem q1P (x : ℝ) :
 let u : ℝ := exp x-1
 HasSum (fun m : ℕ => (standardGaleCount m 3 : ℝ)*x^m/(m.factorial : ℝ))
  (2*(u-x)^3+6*((u-x)^3*u)+6*((u-x)^2*u^3)+u^6) := by
 intro u; let Ms := @Finset.filter _ (qB 3) (Classical.decPred _) (qD (2*3)).powerset
 have hs : HasSum (fun m : ℕ => (standardGaleCount m 3 : ℝ)*x^m/(m.factorial : ℝ))
  (∑ S ∈ Ms,(u-x)^(qe 3 S).card*u^(S \ qe 3 S).card) :=
  (hasSum_sum fun S (_ : S ∈ Ms) => qR (qe 3 S).card (S \ qe 3 S).card x).congr_fun fun m => by
    rw [q0x (r := 3) m le_rfl (by norm_num),cast_sum,sum_mul, sum_div]
 convert hs using 1; symm
 let e : Fin 3 × Fin 3 × Fin 3 → Finset (ZMod 6) := fun p => (qD 6).filter fun j => q0h p j.val =
  true
 let B : Prop → Prop → Fin 3 := fun P Q => @ite _ P (Classical.propDecidable P) (@ite _ Q
  (Classical.propDecidable Q) 2 0) 1
 let y : Finset (ZMod 6) → Fin 3 × Fin 3 × Fin 3 := fun S => (B (0 ∈ S) (3 ∈ S),B (1 ∈ S) (4 ∈ S),B
  (2 ∈ S) (5 ∈ S))
 have G : ∀ p k, q0h p (k % 6) = q0h p k := fun p k => by
  dsimp only [q0h]; rw [mod_mod]
 have o : ∀ p (j : ZMod 6), j ∈ e p ↔ q0h p j.val = true := fun p j => by
  simp only [e,mem_filter,qx (by norm_num : 0 < 6),true_and]
 have D : ∀ (p) (j : ZMod 6) (d : ℕ), (j+(d : ZMod 6)) ∈ e p ↔ q0h p (j.val+d) = true := fun p j d
  => by
  rw [o,val_add,val_natCast,add_mod_mod,G]
 have F : ∀ S : Finset (ZMod 6), qB 3 S → e (y S) = S := fun S M => by
  have K : ∀ (a b : ZMod 6), a ∈ S ∨ b ∈ S → (!(B (a ∈ S) (b ∈ S) == 1) = true ↔ a ∈ S) ∧ (!(B (a ∈
   S) (b ∈ S) == 0) = true ↔ b ∈ S) := fun a b a0 => by
   dsimp only [B]; by_cases H : a ∈ S <;> by_cases Z : b ∈ S
   · simp [H,Z]
   · simp [H,Z]
   · simp [H,Z]
   · exact (a0.elim H Z).elim
  have h0 := K 0 3 (by simpa using M.1 0)
  have J := K 1 4 (by simpa only [show (1 : ZMod 6)+(3 : ℕ) = 4 by norm_num] using M.1 1)
  have h2 := K 2 5 (by simpa only [show (2 : ZMod 6)+(3 : ℕ) = 5 by norm_num] using M.1 2)
  ext j; rw [o]; have T := qa (by norm_num : 0 < 6) j
  have U : j = (j.val : ZMod 6) := (natCast_zmod_val j).symm
  rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 by omega) with
   h | h | h | h | h | h <;> rw [h] at U ⊢ <;> rw [U]
  · simpa [q0h,y] using h0.1
  · simpa [q0h,y] using J.1
  · simpa [q0h,y] using h2.1
  · simpa [q0h,y] using h0.2
  · simpa [q0h,y] using J.2
  · simpa [q0h,y] using h2.2
 have V : ∑ S ∈ Ms, (u-x)^(qe 3 S).card*u^(S \ qe 3 S).card = ∑ p ∈ univ.filter (fun p => q26 p =
  true), (u-x)^q27 p*u^q28 p := by
  symm; refine sum_bij' (fun p _ => e p) (fun S _ => y S) ?_ ?_ ?_ ?_ ?_
  · intro p hp; have E : q26 p = true := (mem_filter.mp hp).2
    simp only [q26,Bool.and_eq_true,Bool.or_eq_true] at E
    refine (@mem_filter _ _ (Classical.decPred _)).mpr
     ⟨mem_powerset.mpr fun j _ => qx (by norm_num) j,fun j => ?_,fun j => ?_⟩
    · rw [o,D p j 3]; have N : ∀ a : Fin 3, !(a == 1) = true ∨ !(a == 0) = true := by
       intro a; fin_cases a <;> simp
      have T := qa (by norm_num : 0 < 6) j
      rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 by omega)
       with h | h | h | h | h | h <;> rw [h] <;> dsimp only [q0h]
      · simpa using N p.1
      · simpa using N p.2.1
      · simpa using N p.2.2
      · simpa using (N p.1).symm
      · simpa using (N p.2.1).symm
      · simpa using (N p.2.2).symm
    · have J := D p j 1; rw [Nat.cast_one] at J; rw [o,J]; have T := qa (by norm_num : 0 < 6) j
      rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 by omega)
       with h | h | h | h | h | h <;> rw [h]
      · exact E.1.1.1.1.1
      · exact E.1.1.1.1.2
      · exact E.1.1.1.2
      · exact E.1.1.2
      · exact E.1.2
      · simpa [← G p 6] using E.2
  · intro S hS; have M : qB 3 S := ((@mem_filter _ _ (Classical.decPred _)).mp hS).2
    have a1 := F S M; refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have H : ∀ k : Fin 6, q0h (y S) k.1 = true ∨ q0h (y S) (k.1+1) = true := fun k => by
     have := M.2 (k.1 : ZMod 6); rw [← a1] at this
     have J := D (y S) (k.1 : ZMod 6) 1; rw [Nat.cast_one] at J
     rwa [o,J,val_natCast,mod_eq_of_lt k.2] at this
    simp only [q26,Bool.and_eq_true,Bool.or_eq_true]
    exact ⟨⟨⟨⟨⟨H 0,H 1⟩,H 2⟩,H 3⟩,H 4⟩,by simpa [← G (y S) 6] using H 5⟩
  · intro p _; have K : ∀ a : Fin 3, B ((!(a == 1)) = true) ((!(a == 0)) = true) = a := by
     intro a; fin_cases a <;> simp [B]
    have O : ∀ (z : ZMod 6) (k : ℕ), z.val = k → (z ∈ e p ↔ q0h p k = true) := fun z k W => by
     rw [o,W]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change B (0 ∈ e p) (3 ∈ e p) = p.1; rw [O 0 0 rfl,O 3 3 rfl]; exact K p.1
    · change B (1 ∈ e p) (4 ∈ e p) = p.2.1; rw [O 1 1 rfl,O 4 4 rfl]; exact K p.2.1
    · change B (2 ∈ e p) (5 ∈ e p) = p.2.2; rw [O 2 2 rfl,O 5 5 rfl]; exact K p.2.2
  · exact fun S hS => F S ((@mem_filter _ _ (Classical.decPred _)).mp hS).2
  · intro p _
    have X : ∀ j : ZMod 6, j ∈ qe 3 (e p) ↔ q22 p ⟨j.val,qa (by norm_num : 0 < 6) j⟩ = true := fun j
     => by
     have a2 : j-1 = j+((5 : ℕ) : ZMod 6) := by
      rw [sub_eq_add_neg,show (-1 : ZMod 6) = ((5 : ℕ) : ZMod 6) from rfl]
     have a3 : j+1 = j+((1 : ℕ) : ZMod 6) := by push_cast; ring
     rw [show qe 3 (e p) = (e p).filter (fun k => k-1 ∉ e p ∨ k+1 ∉ e p) from rfl, mem_filter, a2,
      a3, D, D, o]
     simp only [q22,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.not_eq_true]
    have Y : ∀ (A : Finset (ZMod 6)) (b : Fin 6 → Bool), (∀ j : ZMod 6,j ∈ A ↔ b ⟨j.val,qa (by
     norm_num : 0 < 6) j⟩ = true) → A.card = ∑ i : Fin 6, if b i = true then 1 else 0 := fun A b
     hiff => by
     rw [sum_boole,Nat.cast_id]
     exact card_bij (fun j _ => ⟨j.val,qa (by norm_num : 0 < 6) j⟩)
      (fun j hj => mem_filter.mpr ⟨mem_univ _,(hiff j).mp hj⟩)
      (fun j₁ _ j₂ _ h => by
       rw [← natCast_zmod_val j₁,← natCast_zmod_val j₂,Fin.mk.inj h])
      (fun i hi => ⟨(i.1 : ZMod 6),(hiff _).mpr (by
       simpa [val_natCast,mod_eq_of_lt i.2] using (mem_filter.mp hi).2),
       Fin.ext (by simp [val_natCast,mod_eq_of_lt i.2])⟩)
    rw [Y _ _ X,Y _ (fun i => q0h p i.1 && !q22 p i) fun j => by
     rw [Finset.mem_sdiff,o,X,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true]]; dsimp
      only [q27,q28]
 have a4 : ∀ a b c : Fin 3, (if q26 (a,b,c) = true then (u-x)^q27 (a,b,c)*u^q28 (a,b,c) else 0) =
  match a.1, b.1, c.1 with
  | 0, 1, 0 | 1, 0, 1 => (u-x)^3
  | 2, 0, 1 | 2, 1, 0 | 0, 2, 0 | 1, 2, 1 | 0, 1, 2 | 1, 0, 2 => (u-x)^3*u
  | 2, 2, 0 | 2, 2, 1 | 2, 0, 2 | 2, 1, 2 | 0, 2, 2 | 1, 2, 2 => (u-x)^2*u^3
  | 2, 2, 2 => u^6
  | _, _, _ => 0 := fun a b c => by
  have W : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i => by fin_cases i <;> simp
  rcases W a with rfl | rfl | rfl <;> rcases W b with rfl | rfl | rfl <;> rcases W c with rfl |
   rfl | rfl <;> first | (rw [if_neg (by intro h; exact Bool.false_ne_true h)]; rfl) |
    (change (if true = true then _ else _) = _; simp
     only [↓reduceIte,q27,q28,Fin.sum_univ_six,q22,q0h,Fin.isValue,Fin.val_zero, Fin.val_one,
     Fin.val_two]; norm_num [Fin.ext_iff])
 rw [V,sum_filter,Fintype.sum_prod_type]
 simp only [Fintype.sum_prod_type,a4,Fin.sum_univ_three,Fin.isValue,Fin.val_zero, Fin.val_one,
  Fin.val_two]; ring
private theorem q1s (x : ℝ) :
 HasSum (fun m : ℕ => (((∑ r ∈ Icc 2 4, (standardGaleCount m r : ℝ) / (4 * (r : ℝ))) - (∑ r ∈ Icc 1
  4, (qI m r : ℝ) / (4 * (r : ℝ)))) * x ^ m / (m.factorial : ℝ)))
  (galeSmallCorrection x) := by
 let u : ℝ := exp x-1
 have af : HasSum (fun m : ℕ => (standardGaleCount m 2 : ℝ)*x^m/(m.factorial : ℝ))
  ((u-x)^4) := by
  have ag : ∀ m : ℕ, standardGaleCount m 2 = (qj m 4 0).card := fun m => by
   unfold standardGaleCount
   have a5 : {B : ZMod (2 * 2) → Finset (Fin m) | IsStandardGaleDiagram 2 B} = {B | (∀ j₁ j₂,j₁ ≠ j₂
    → Disjoint (B j₁) (B j₂)) ∧ (∀ i,∃ j,i ∈ B j) ∧ (∀ j,(B j).Nonempty ↔ j ∈ qD 4) ∧
     (∀ j ∈ qD 4,2 ≤ (B j).card)} := by
    ext B; simp only [Set.mem_ofPred_eq,qx (by norm_num : 0 < 4),iff_true]
    refine ⟨fun h => ⟨h.2.1,h.2.2.1,fun j => ?_,fun j => ?_⟩, fun ⟨h1,h2,h3,h4⟩ => ⟨le_rfl,h1,h2,fun
     j => Or.inl (h3 j), fun j => Or.inl (h3 j), fun j => by
       simpa [show Ico 1 2 = {1} from rfl] using h4 (j+1)⟩⟩
    · have := h.2.2.2.2.2 (j-1)
      rw [show Ico 1 2 = {1} from rfl,sum_singleton,Nat.cast_one,sub_add_cancel] at this
      exact Finset.card_pos.mp (by omega)
    · intro _; have := h.2.2.2.2.2 (j-1)
      rwa [show Ico 1 2 = {1} from rfl,sum_singleton,Nat.cast_one,sub_add_cancel] at this
   change {B : ZMod 4 → Finset (Fin m) | IsStandardGaleDiagram 2 B}.ncard = _
   rw [a5,q0c (qD 4) (qD 4) Finset.Subset.rfl,Finset.sdiff_self, card_empty, q18 (by norm_num)]
  simpa [ag,u] using qR 4 0 x
 have ah := q1P x
 have ai : HasSum (fun m : ℕ => ((standardGaleCount m 4 : ℝ)-(qI m 4 : ℝ))*x^m/(m.factorial : ℝ))
  (-8*x*(u^4+u^5)) := by
  let Ms := @Finset.filter _ (qB 4) (Classical.decPred _) (qD (2*4)).powerset
  have aj : HasSum (fun m : ℕ => (standardGaleCount m 4 : ℝ)*x^m/(m.factorial : ℝ))
   (∑ S ∈ Ms,(u-x)^(qe 4 S).card*u^(S \ qe 4 S).card) :=
   (hasSum_sum fun S (_ : S ∈ Ms) => qR (qe 4 S).card (S \ qe 4 S).card x).congr_fun fun m => by
     rw [q0x (r := 4) m (by norm_num) le_rfl,cast_sum,sum_mul, sum_div]
  have ak : HasSum (fun m : ℕ => (qI m 4 : ℝ)*x^m/(m.factorial : ℝ))
   (∑ S ∈ Ms,u^S.card) :=
   (hasSum_sum fun S (_ : S ∈ Ms) => qH S.card x).congr_fun
   fun m => by
    rw [q0B (r := 4) m (by norm_num),cast_sum,sum_mul, sum_div]
  have a6 : HasSum (fun m : ℕ => ((standardGaleCount m 4 : ℝ)-(qI m 4 : ℝ))*x^m/(m.factorial : ℝ))
   ((∑ S ∈ Ms,(u-x)^(qe 4 S).card*u^(S \ qe 4 S).card) - ∑ S ∈ Ms, u^S.card) :=
   (aj.sub ak).congr_fun fun m => by ring
  convert a6 using 1; rw [← sum_sub_distrib]
  have G : ∀ S : Finset (ZMod 8), S ∈ Ms ↔ qB 4 S := fun S => by
   simp only [Ms,@mem_filter _ _ (Classical.decPred _),mem_powerset]
   exact ⟨fun h => h.2,fun h => ⟨fun j _ => qx (by norm_num) j,h⟩⟩
  have a7 : ∀ S ∈ Ms, (qe 4 S).card ≤ 1 := fun S hS => by
   have Q := (G S).mp hS; refine card_le_one.mpr fun a Y b K => ?_
   simp only [qe,show (4 : ℕ) ≠ 2 by norm_num,show (4 : ℕ) ≠ 3 by norm_num,
    ↓reduceIte, mem_filter] at Y K
   by_contra al; let d : ℕ := (b-a).val; have hd : d < 8 := qa (by norm_num) _
   have H : b = a+(d : ZMod 8) := by
    dsimp [d]; rw [q4 (by norm_num : 0 < 8)]; ring
   have av : d ≠ 0 := fun h => al (show b = a by rw [H,h]; simp).symm
   have aw : d ≠ 1 := fun h => Y.2.2 (by rw [H,h] at K; simpa using K.1)
   have ax : d ≠ 2 := fun h => by
    have h3 : a+3 ∉ S := by rw [H,h,cast_ofNat,add_assoc] at K; exact K.2.2
    have := Q.1 (a-1); rw [cast_ofNat,show a-1+(4 : ZMod 8) = a+3 by ring] at this
    exact this.elim Y.2.1 h3
   have ay : d ≠ 3 := fun h => by
    have h2 : a+2 ∉ S := by
     rw [H,h] at K; simpa [show a+(3 : ZMod 8)-1 = a+2 by ring] using K.2.1
    have := Q.2 (a+1); rw [show a+1+1 = a+2 by ring] at this; exact this.elim Y.2.2 h2
   have az : d ≠ 4 := fun h => by
    have h5 : a+5 ∉ S := by rw [H,h,cast_ofNat,add_assoc] at K; exact K.2.2
    have := Q.1 (a+1); rw [cast_ofNat,show a+1+(4 : ZMod 8) = a+5 by ring] at this
    exact this.elim Y.2.2 h5
   have aA : d ≠ 5 := fun h => by
    have h6 : a+6 ∉ S := by rw [H,h,cast_ofNat,add_assoc] at K; exact K.2.2
    have := Q.2 (a+6); rw [add_assoc,show (6 : ZMod 8)+1 = -1 from rfl,← sub_eq_add_neg] at this
    exact this.elim h6 Y.2.1
   have aB : d ≠ 6 := fun h => by
    have h5 : a+5 ∉ S := by
     rw [H,h] at K; simpa [show a+(6 : ZMod 8)-1 = a+5 by ring] using K.2.1
    have := Q.1 (a+1); rw [cast_ofNat,show a+1+(4 : ZMod 8) = a+5 by ring] at this
    exact this.elim Y.2.2 h5
   have aC : d ≠ 7 := fun h => Y.2.1 (by
    rw [H,h,cast_ofNat,show (7 : ZMod 8) = -1 from rfl,← sub_eq_add_neg] at K; exact K.1)
   omega
  let A : ZMod 8 → Finset (ZMod 8) := fun j => {j, j+2, j+3, j+5, j+6}
  let p : ZMod 8 → Finset (ZMod 8) := fun j => {j, j+2, j+3, j+4, j+5, j+6}
  let W5 : Finset (Finset (ZMod 8)) := (qD 8).image A
  let W6 : Finset (Finset (ZMod 8)) := (qD 8).image p
  have D : ∀ j : ZMod 8, ((qB 4 (A j) ∧ (A j).card = 5 ∧ qe 4 (A j) = {j}) ∧ (qB 4 (p j) ∧ (p
   j).card = 6 ∧ qe 4 (p j) = {j})) ∧ (∀ x : ZMod 8,x = j ∨ x = j+1 ∨ x = j+2 ∨ x = j+3 ∨ x = j+4 ∨
   x = j+5 ∨ x = j+6 ∨ x = j-1) ∧ (j+1 ∉ p j ∧ j-1 ∉ p j ∧ j+1 ∉ A j ∧ j+4 ∉ A j ∧ j-1 ∉ A j) := fun
   j => by
    have vj : ∀ a b : ZMod 8, a = b ↔ a.val = b.val := fun _ _ => Fin.ext_iff
    have h0 : ∀ y : ZMod 8, j+y = j ↔ y.val = 0 := fun y => by rw [add_eq_left,vj]; rfl
    have E : ∀ x, x ∈ A j ↔ (x-j).val = 0 ∨ (x-j).val = 2 ∨ (x-j).val = 3 ∨ (x-j).val = 5 ∨
     (x-j).val = 6 := fun x => by
     conv_lhs => rw [show x = j+(x-j) by ring]
     simp only [A,mem_insert,mem_singleton,h0,add_right_inj]; simp only [vj]; rfl
    have F : ∀ x, x ∈ p j ↔ (x-j).val = 0 ∨ (x-j).val = 2 ∨ (x-j).val = 3 ∨ (x-j).val = 4 ∨
     (x-j).val = 5 ∨ (x-j).val = 6 := fun x => by
     conv_lhs => rw [show x = j+(x-j) by ring]
     simp only [p,mem_insert,mem_singleton,h0,add_right_inj]; simp only [vj]; rfl
    have J : ∀ x : ZMod 8, ((x+1-j).val = ((x-j).val+1) % 8) ∧ ((x+4-j).val = ((x-j).val+4) % 8) ∧
     ((x-1-j).val = ((x-j).val+7) % 8) := fun x => by
     rw [show x+1-j = (x-j)+1 by ring,show x+4-j = (x-j)+4 by ring,
      show x-1-j = (x-j)-1 by ring]
     generalize x-j = y; fin_cases y <;> exact ⟨rfl,rfl,rfl⟩
    have M : ∀ x : ZMod 8, (x-j).val < 8 := fun x => (x-j).2; have am : (A j).card = 5 := by
     rw [show A j = ({0,2,3,5,6} : Finset (ZMod 8)).image (j + ·) by ext x; simp [A],
      card_image_of_injective _ (add_right_injective j)]; rfl
    have an : (p j).card = 6 := by
     rw [show p j = ({0,2,3,4,5,6} : Finset (ZMod 8)).image (j + ·) by ext x; simp [p],
      card_image_of_injective _ (add_right_injective j)]; rfl
    refine ⟨⟨⟨⟨fun x => by
     change x ∈ A j ∨ x+4 ∈ A j; rw [E,E,(J x).2.1]; have := M x; omega,
     fun x => by
      change x ∈ A j ∨ x+1 ∈ A j; rw [E,E,(J x).1]; have := M x; omega⟩, am,
     by
      ext x
      rw [show qe 4 (A j) = (A j).filter (fun y => y-1 ∉ A j ∧ y+1 ∉ A j) from rfl,mem_filter,
       mem_singleton, ← sub_eq_zero, vj, E, E, E,(J x).2.2, (J x).1]
      have : (0 : ZMod 8).val = 0 := rfl; have := M x; omega⟩,
     ⟨⟨fun x => by
      change x ∈ p j ∨ x+4 ∈ p j; rw [F,F,(J x).2.1]; have := M x; omega,
      fun x => by
       change x ∈ p j ∨ x+1 ∈ p j; rw [F,F,(J x).1]; have := M x; omega⟩, an,
      by
       ext x
       rw [show qe 4 (p j) = (p j).filter (fun y => y-1 ∉ p j ∧ y+1 ∉ p j) from rfl,mem_filter,
        mem_singleton, ← sub_eq_zero, vj, F, F, F,(J x).2.2, (J x).1]
       have : (0 : ZMod 8).val = 0 := rfl; have := M x; omega⟩⟩,
     fun x => by
      have hx : x = j+(x-j) := by ring
      have T : ∀ c : ZMod 8, (x-j).val = c.val → x = j+c := fun c e => by rwa [← (vj _ _).mpr e]
      have h7 : j+(7 : ZMod 8) = j-1 := by rw [show (7 : ZMod 8) = -1 from rfl,← sub_eq_add_neg]
      have := M x
      rcases (show (x-j).val = 0 ∨ (x-j).val = 1 ∨ (x-j).val = 2 ∨ (x-j).val = 3 ∨ (x-j).val = 4 ∨
       (x-j).val = 5 ∨ (x-j).val = 6 ∨ (x-j).val = 7 by omega) with
       e | e | e | e | e | e | e | e
      · exact Or.inl (by simpa using T 0 e)
      · exact Or.inr (Or.inl (T 1 e))
      · exact Or.inr (Or.inr (Or.inl (T 2 e)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (T 3 e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (T 4 e)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (T 5 e))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (T 6 e)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h7 ▸ T 7 e))))))),
     ⟨by rw [F,add_sub_cancel_left,show (1 : ZMod 8).val = 1 from rfl]; omega,
      by rw [F,show j-1-j = (-1 : ZMod 8) by ring,show (-1 : ZMod 8).val = 7 from rfl]; omega,
      by rw [E,add_sub_cancel_left,show (1 : ZMod 8).val = 1 from rfl]; omega,
      by rw [E,add_sub_cancel_left,show (4 : ZMod 8).val = 4 from rfl]; omega,
      by rw [E,show j-1-j = (-1 : ZMod 8) by ring,show (-1 : ZMod 8).val = 7 from rfl]; omega⟩⟩
  have o := fun j : ZMod 8 => (D j).1; have Z : W5.card = 8 := by
   rw [card_image_of_injective _ fun j₁ j₂ h => singleton_injective (by
    rw [← (o j₁).1.2.2,← (o j₂).1.2.2,h]), q18 (by norm_num)]
  have a0 : W6.card = 8 := by
   rw [card_image_of_injective _ fun j₁ j₂ h => singleton_injective (by
    rw [← (o j₁).2.2.2,← (o j₂).2.2.2,h]), q18 (by norm_num)]
  have U : Disjoint W5 W6 := disjoint_left.mpr fun S h5 h6 => by
   obtain ⟨j₁,_,rfl⟩ := mem_image.mp h5; obtain ⟨j₂,_,T⟩ := mem_image.mp h6
   have c1 := (o j₁).1.2.1; have c2 := (o j₂).2.2.1; rw [T] at c2; omega
  have a1 : Ms.filter (fun S => (qe 4 S).card = 1) = W5 ∪ W6 := by
   ext S; simp only [mem_filter,mem_union,G]; constructor
   · rintro ⟨Q,ao⟩; obtain ⟨j,ap⟩ := card_eq_one.mp ao
     have hj : j ∈ qe 4 S := ap ▸ mem_singleton_self j; obtain ⟨a8,V,W⟩ := mem_filter.mp hj
     have a9 : j+2 ∈ S := by
      simpa [show j+1+1 = j+2 by ring] using (Q.2 (j+1)).resolve_left W
     have aa : j+3 ∈ S := by
      have := (Q.1 (j-1)).resolve_left V; rwa [cast_ofNat,show j-1+(4 : ZMod 8) = j+3 by ring]
       at this
     have ab : j+5 ∈ S := by
      have := (Q.1 (j+1)).resolve_left W; rwa [cast_ofNat,show j+1+(4 : ZMod 8) = j+5 by ring]
       at this
     have ac : j+6 ∈ S := by
      have := Q.2 (j+6); rw [add_assoc,show (6 : ZMod 8)+1 = -1 from rfl,← sub_eq_add_neg] at this;
       exact this.resolve_right V
     by_cases ad : j+4 ∈ S
     · right; refine mem_image.mpr ⟨j,qx (by norm_num) j,?_⟩; ext x; obtain ⟨_,O,a2,a3,_,_,_⟩ := D j
       rcases O x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · simp [p,a8]
       · exact ⟨fun h => absurd h a2,fun h => absurd h W⟩
       · simp [p,a9]
       · simp [p,aa]
       · simp [p,ad]
       · simp [p,ab]
       · simp [p,ac]
       · exact ⟨fun h => absurd h a3,fun h => absurd h V⟩
     · left; refine mem_image.mpr ⟨j,qx (by norm_num) j,?_⟩; ext x; obtain ⟨_,O,_,_,a2,aq,a3⟩ := D j
       rcases O x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · simp [A,a8]
       · exact ⟨fun h => absurd h a2,fun h => absurd h W⟩
       · simp [A,a9]
       · simp [A,aa]
       · exact ⟨fun h => absurd h aq,fun h => absurd h ad⟩
       · simp [A,ab]
       · simp [A,ac]
       · exact ⟨fun h => absurd h a3,fun h => absurd h V⟩
   · rintro (h | h)
     · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact ⟨(o j).1.1,by rw [(o j).1.2.2,card_singleton]⟩
     · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact ⟨(o j).2.1,by rw [(o j).2.2.2,card_singleton]⟩
  change _ = ∑ S ∈ Ms, ((u-x)^(qe 4 S).card*u^(S \ qe 4 S).card - u^S.card)
  have N : ∑ S ∈ Ms, ((u-x)^(qe 4 S).card*u^(S \ qe 4 S).card-u^S.card) = ∑ S ∈ Ms.filter (fun S =>
   (qe 4 S).card = 1), ((u-x)^(qe 4 S).card*u^(S \ qe 4 S).card-u^S.card) := (sum_subset
   (filter_subset _ Ms) fun S hS hnf => by
    have hl := a7 S hS; have h0 : (qe 4 S).card = 0 := by
     simp only [mem_filter,hS,true_and] at hnf; omega
    rw [Finset.card_eq_zero.mp h0]; simp).symm
  rw [N,a1,sum_union U,sum_congr (s₁ := W5) rfl (fun S hS => by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hS; have X := (o j).1
    have a4 : (A j \ qe 4 (A j)).card = 4 := by
     rw [X.2.2,card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (by
      simp [A])),X.2.1,card_singleton]
    rw [a4,X.2.1,X.2.2,card_singleton]; ring : ∀ S ∈ W5, _ = -x*u^4),
   sum_congr (s₁ := W6) rfl (fun S hS => by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hS; have X := (o j).2
    have a4 : (p j \ qe 4 (p j)).card = 5 := by
     rw [X.2.2,card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (by
      simp [p])),X.2.1,card_singleton]
    rw [a4,X.2.1,X.2.2,card_singleton]; ring : ∀ S ∈ W6, _ = -x*u^5),
   sum_const, sum_const, Z, a0, nsmul_eq_mul, nsmul_eq_mul]
  push_cast; ring
 have ar := q0o (r := 1) le_rfl x; have as := q0o (r := 2) (by norm_num) x
 have au := q0o (r := 3) (by norm_num) x
 have P := (((af.div_const 8).add (ah.div_const 12)).add (ai.div_const 16)).sub
  (((ar.div_const 4).add (as.div_const 8)).add (au.div_const 12))
 have ae : (u-x)^4/8 + (2*(u-x)^3+6*((u-x)^3*u)+6*((u-x)^2*u^3)+u^6)/12 + (-8*x*(u^4+u^5))/16 -
  ((q0X u 1-(-u)^1)/4+(q0X u 2-(-u)^2)/8+(q0X u 3-(-u)^3)/12) = galeSmallCorrection x := by
  unfold galeSmallCorrection; simp only [q0X]; dsimp only [u]; ring
 rw [ae] at P; refine P.congr_fun fun m => ?_
 simp only [sum_Icc_succ_top (by norm_num : 2 ≤ 4),sum_Icc_succ_top (by norm_num : 2 ≤ 3),
  Finset.Icc_self, sum_singleton,sum_Icc_succ_top (by norm_num : 1 ≤ 4),sum_Icc_succ_top (by
  norm_num : 1 ≤ 3),sum_Icc_succ_top (by norm_num : 1 ≤ 2)]
 push_cast; ring
private theorem qU :
 0 < invTribonacci ∧
 invTribonacci + invTribonacci ^ 2 + invTribonacci ^ 3 = 1 ∧
 (∀ u : ℝ, u + u ^ 2 + u ^ 3 = 1 → u = invTribonacci) ∧
 (54368 : ℝ) / 100000 < invTribonacci ∧ invTribonacci < (54369 : ℝ) / 100000 := by
 let P : ℝ → ℝ := fun u => u+u^2+u^3; have e : StrictMono P := fun a b o => by
  have : P b-P a = (b-a)*(1+(a+b)+(a^2+a*b+b^2)) := by dsimp [P]; ring
  have j : 0 < 1+(a+b)+(a^2+a*b+b^2) := by
   have : 1+(a+b)+(a^2+a*b+b^2) = (1/2)*(a+1)^2+(1/2)*(b+1)^2+(1/2)*(a+b)^2 := by ring
   nlinarith [sq_nonneg (a+1),sq_nonneg (b+1),sq_nonneg (a+b)]
  linarith [mul_pos (sub_pos.mpr o) j]
 have i : Continuous P := by dsimp [P]; fun_prop
 let a : ℝ := 54368/100000; let b : ℝ := 54369/100000; have p : P a < 1 := by dsimp [P,a]; norm_num
 have y : 1 < P b := by dsimp [P,b]; norm_num
 obtain ⟨u₀,⟨hau,hub⟩,hu₀⟩ := intermediate_value_Icc (by dsimp [a,b]; norm_num : a ≤ b)
  i.continuousOn ⟨p.le,y.le⟩
 have B : {u : ℝ | 0 < u ∧ 1 ≤ P u} = Set.Ici u₀ := by
  ext u; simp only [Set.mem_ofPred_eq,Set.mem_Ici]
  exact ⟨fun ⟨_,h⟩ => e.le_iff_le.mp (hu₀.symm ▸ h), fun h => ⟨lt_of_lt_of_le (by
   dsimp [a]; norm_num) (hau.trans h), hu₀ ▸ e.monotone h⟩⟩
 have A : invTribonacci = u₀ := by
  unfold invTribonacci; change sInf {u : ℝ | 0 < u ∧ 1 ≤ P u} = u₀; rw [B,csInf_Ici]
 rw [A]
 exact ⟨by dsimp [a] at hau; linarith,hu₀,
  fun u D => e.injective (D.trans hu₀.symm),
  lt_of_le_of_ne hau (fun h => by rw [← h] at hu₀; linarith),
  lt_of_le_of_ne hub (fun h => by rw [h] at hu₀; linarith)⟩
private theorem q1j {x : ℝ} (hx : |x| < 1 / 5) :
 HasSum (fun m : ℕ => (if 5 ≤ m then (cApexFree m (m - 3) : ℝ) else 0) * x ^ m / (m.factorial : ℝ))
  (apexFreeCorankThreeEGF x) := by
 let G : ℕ → ℕ → ℝ := fun r m => (qI m (r+1) : ℝ)/(4*((r+1 : ℕ) : ℝ))*x^m/(m.factorial : ℝ)
 have V : ∀ r : ℕ, HasSum (G r)
  ((q0X (exp x-1) (r+1)-(-(exp x-1))^(r+1)) / (4*((r+1 : ℕ) : ℝ))) := fun r =>
  ((q0o (succ_le_succ (zero_le r)) x).div_const (4*((r+1 : ℕ) : ℝ))).congr_fun fun m => by
   dsimp [G]; ring
 have D : Summable (Function.uncurry fun r m => ‖G r m‖) := by
  have W : |(|x|)| < 1/5 := by rwa [abs_abs]
  have o : ∀ r : ℕ, HasSum (fun m => ‖G r m‖)
   ((q0X (exp |x| - 1) (r+1)-(-(exp |x| - 1))^(r+1)) / (4*((r+1 : ℕ) : ℝ))) := fun r =>
   ((q0o (succ_le_succ (zero_le r)) |x|).div_const (4*((r+1 : ℕ) : ℝ))).congr_fun fun m => by
    dsimp only [G]; rw [qM (c := fun m => (qI m (r+1) : ℝ)/(4*((r+1 : ℕ) : ℝ))) (fun _ => by
     positivity)]; ring
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
   ⟨fun r => (o r).summable, by simpa only [fun r => (o r).tsum_eq] using (q1i W).summable⟩
 have p : HasSum (fun m : ℕ => ∑' r : ℕ,G r m)
  (-(1/4)*Real.log (1-(exp x-1)-(exp x-1)^2 - (exp x-1)^3)+x/4) := by
  exact q1r D
   ((q1i hx).congr_fun fun r => (V r).tsum_eq)
 have y := p.add (q1s x); change HasSum _ (apexFreeCorankThreeEGF x) at y
 refine y.congr_fun fun m => ?_
 have A : ∀ r : ℕ, m < r → qI m r = 0 := fun r a1 => by
  rw [q0B m (by omega)]; refine sum_eq_zero fun S hS => ?_
  have hv := ((@mem_filter _ _ (Classical.decPred _)).mp hS).2; have a2 : r ≤ S.card := by
   have X : 0 < 2*r := by omega
   calc
    r = ∑ _k ∈ range r, 1 := by simp
    _ ≤ ∑ k ∈ range r,
     (S ∩ {(k : ZMod (2*r)),((k+r : ℕ) : ZMod (2*r))}).card :=
     sum_le_sum fun k _ => Finset.card_pos.mpr (by
      rcases hv.1 (k : ZMod (2*r)) with h | h
      · exact ⟨_,mem_inter.mpr ⟨h,by simp⟩⟩
      · rw [← Nat.cast_add] at h; exact ⟨_,mem_inter.mpr ⟨h,by simp⟩⟩)
    _ = (Finset.biUnion (range r) fun k =>
     S ∩ {(k : ZMod (2*r)), ((k+r : ℕ) : ZMod (2*r))}).card :=
     (card_biUnion fun k₁ h₁ k₂ h₂ hne => disjoint_left.mpr fun j a b => hne (by
      have J : ∀ k, k < r → j ∈ S ∩ {(k : ZMod (2*r)), ((k+r : ℕ) : ZMod (2*r))} → j.val % r = k :=
       fun k K Y => by
        rcases mem_insert.mp (mem_inter.mp Y).2 with h' | h'
        · rw [h',val_natCast,mod_eq_of_lt (by omega : k < 2*r),mod_eq_of_lt K]
        · rw [mem_singleton.mp h',val_natCast,mod_eq_of_lt (by omega : k+r < 2*r),add_mod_right,
           mod_eq_of_lt K]
      exact (J k₁ (mem_range.mp h₁) a).symm.trans
       (J k₂ (mem_range.mp h₂) b))).symm
    _ ≤ S.card := card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
     inter_subset_left)
  rw [qL (by omega),mul_zero]
 have E : ∑' r : ℕ, G r m = (∑ r ∈ Icc 1 (max m 4),(qI m r : ℝ)/(4*(r : ℝ))) * x^m/(m.factorial : ℝ)
  := by
  rw [tsum_eq_sum (s := range (max m 4)) fun r i => by
   simp only [mem_range,not_lt] at i; simp [G,A (r+1) (by omega)]]
  rw [sum_mul,sum_div]
  exact sum_bij (fun r _ => r+1)
   (fun r i => mem_Icc.mpr ⟨by omega,by have := mem_range.mp i; omega⟩)
   (fun _ _ _ _ h => Nat.succ.inj h)
   (fun r i => ⟨r-1,mem_range.mpr (by have := mem_Icc.mp i; omega), by have := mem_Icc.mp i; omega⟩)
   (fun _ _ => rfl)
 rw [E]; by_cases F : 5 ≤ m
 · rw [if_pos F,max_eq_left (by omega : 4 ≤ m)]; obtain ⟨M,_,N,_⟩ := q0v F
   have H : (cApexFree m (m-3) : ℝ) = ∑ r ∈ Icc 2 m, (standardGaleCount m r : ℝ)/(4*(r : ℝ)) := by
    rw [N,cast_sum]; refine sum_congr rfl fun r i => ?_
    have Z := (mem_Icc.mp i).1; obtain ⟨q,hq⟩ := M r; rw [hq,Nat.mul_div_cancel_left q (by
     omega),Nat.cast_mul,Nat.cast_mul,cast_ofNat,mul_div_cancel_left₀ _ (by positivity)]
   have O : ∑ r ∈ Icc 1 m, (qI m r : ℝ)/(4*(r : ℝ)) = ∑ r ∈ Icc 1 4, (qI m r : ℝ)/(4*(r : ℝ)) + ∑ r
    ∈ Icc 5 m, (standardGaleCount m r : ℝ)/(4*(r : ℝ)) := by
    have hu : Icc 1 m = Icc 1 4 ∪ Icc 5 m := by
     ext r; simp only [mem_Icc,mem_union]; omega
    rw [hu,sum_union (disjoint_left.mpr fun r a b => by
     simp only [mem_Icc] at a b; omega)]
    congr 1; exact sum_congr rfl fun r i => by
     rw [q1a (mem_Icc.mp i).1]
   have P : ∑ r ∈ Icc 2 m, (standardGaleCount m r : ℝ)/(4*(r : ℝ)) = ∑ r ∈ Icc 2 4,
    (standardGaleCount m r : ℝ)/(4*(r : ℝ)) + ∑ r ∈ Icc 5 m, (standardGaleCount m r : ℝ)/(4*(r : ℝ))
    := by
    have hu : Icc 2 m = Icc 2 4 ∪ Icc 5 m := by
     ext r; simp only [mem_Icc,mem_union]; omega
    rw [hu,sum_union (disjoint_left.mpr fun r a b => by
     simp only [mem_Icc] at a b; omega)]
   rw [H,O,P]; ring
 · rw [if_neg F,max_eq_right (by omega : m ≤ 4)]
   have Q : ∀ r ∈ Icc 2 4, standardGaleCount m r = 0 := fun r i => by
    have Z := (mem_Icc.mp i).1; unfold standardGaleCount
    suffices hem : {B : ZMod (2 * r) → Finset (Fin m) | IsStandardGaleDiagram r B} = ∅ by
     rw [hem,Set.ncard_empty]
    refine Set.eq_empty_iff_forall_notMem.mpr fun B hB => ?_
    have X : 0 < 2*r := by omega
    obtain ⟨j₀,hj₀⟩ : ∃ j₀ : ZMod (2*r), (B j₀).Nonempty := by
     rcases hB.2.2.2.1 0 with h | h
     · exact ⟨0,h⟩
     · exact ⟨_,h⟩
    have h1 := hB.2.2.2.2.2 j₀; have h2 := hB.2.2.2.2.2 (j₀ + (r : ZMod (2*r)))
    have a3 : 1+(∑ t ∈ Ico 1 r,(B (j₀ + (t : ZMod (2*r)))).card) + (∑ t ∈ Ico 1 r,(B (j₀ + (r : ZMod
     (2*r))+(t : ZMod (2*r)))).card) ≤ m := by
     have a0 := Finset.card_pos.mpr hj₀
     have T : ∑ k ∈ range (2*r), (B (j₀ + (k : ZMod (2*r)))).card ≤ m := by
      rw [← card_biUnion fun k₁ h₁ k₂ h₂ hne => hB.2.1 _ _ fun Y => hne (q3 (mem_range.mp h₁)
       (mem_range.mp h₂) (add_left_cancel Y))]
      exact (card_le_univ _).trans (by simp)
     have U : insert 0 (Ico 1 r ∪ (Ico 1 r).image (· + r)) ⊆ range (2*r) := fun k K => by
      simp only [mem_insert,mem_union,mem_Ico,mem_image,mem_range] at K ⊢
      rcases K with rfl | h | ⟨t,ht,rfl⟩ <;> omega
     have e := (sum_le_sum_of_subset (f := fun k : ℕ => (B (j₀ + (k : ZMod (2*r)))).card) U).trans T
     rw [sum_insert (by simp),sum_union (disjoint_left.mpr fun k a b => by
      simp only [mem_Ico,mem_image] at a b; omega),sum_image (fun _ _ _ _ h => by omega)] at e
     simp only [Nat.cast_zero,add_zero,Nat.cast_add,← add_assoc j₀] at e
     have : ∑ x ∈ Ico 1 r, (B (j₀ + (x : ZMod (2*r))+(r : ZMod (2*r)))).card = ∑ x ∈ Ico 1 r, (B (j₀
      + (r : ZMod (2*r))+(x : ZMod (2*r)))).card := sum_congr rfl fun x _ => by congr 2; ring
     omega
    omega
   rw [sum_eq_zero (s := Icc 2 4) fun r i => by simp [Q r i]]; ring
private theorem q0F {x : ℝ} (S : |x| < galeSingularity) :
 let u : ℝ := exp x-1
 HasSum (fun m : ℕ => (if 1 ≤ m then ((∑ k ∈ Icc 1 m,tribonacciBlockCoeff k m/k : ℕ) : ℝ)/4 else 0)
  * x^m/(m.factorial : ℝ))
  (-(1/4)*Real.log (1-u-u^2-u^3)) := by
 intro u; obtain ⟨T,D,_,_,_⟩ := qU; let e : ℝ := exp |x| - 1
 have J : 0 ≤ e := sub_nonneg.mpr (one_le_exp (abs_nonneg x)); have K : e < invTribonacci := by
  have := exp_lt_exp.mpr S; rw [galeSingularity,exp_log (by linarith)] at this; dsimp [e]; linarith
 have i : e+e^2+e^3 < 1 := by
  calc
   e+e^2+e^3 < invTribonacci+invTribonacci^2+invTribonacci^3 := by
    have M : e^2 < invTribonacci^2 := by nlinarith
    have U : e^3 < invTribonacci^3 := by nlinarith
    linarith
   _ = 1 := D
 have j : 0 ≤ e+e^2+e^3 := by positivity
 have N : |u| ≤ e := by
  have A := q0S x; have M := q0S |x|; dsimp only [u,e]; rw [← A.tsum_eq,← M.tsum_eq]
  have E : ∀ m : ℕ, ‖(if 1 ≤ m then (1 : ℝ) else 0)*x^m/(m.factorial : ℝ)‖ ≤ (if 1 ≤ m then (1 : ℝ)
   else 0) * |x| ^ m/(m.factorial : ℝ) := fun m => by
   simp only [norm_eq_abs,abs_div,abs_mul,abs_pow,Nat.abs_cast]; gcongr; split_ifs <;> norm_num
  exact (norm_tsum_le_tsum_norm A.summable.norm).trans
   (Summable.tsum_le_tsum E A.summable.norm M.summable)
 have o : |u+u^2+u^3| < 1 := by
  calc
   |u+u^2+u^3| ≤ |u+u^2| + |u^3| := abs_add_le _ _
   _ ≤ |u| + |u| ^ 2 + |u| ^ 3 := by
    rw [abs_pow]; linarith [abs_add_le u (u^2),abs_pow u 2]
   _ ≤ e+e^2+e^3 := by
    have M : |u| ^ 2 ≤ e^2 := by nlinarith [abs_nonneg u]
    have U : |u| ^ 3 ≤ e^3 := by nlinarith [abs_nonneg u]
    linarith
   _ < 1 := i
 let H : ℕ → ℕ → ℝ := fun k m => (tribonacciBlockCoeff (k+1) m : ℝ)/(4*((k+1 : ℕ) :
  ℝ))*x^m/(m.factorial : ℝ)
 have O : ∀ k : ℕ, HasSum (H k)
  ((u+u^2+u^3)^(k+1)/(4*((k+1 : ℕ) : ℝ))) := fun k =>
  ((q1b (k+1) x).div_const (4*((k+1 : ℕ) : ℝ))).congr_fun
   fun m => by dsimp [H]; ring
 have p : Summable (Function.uncurry fun k m => ‖H k m‖) := by
  have F : ∀ k : ℕ, HasSum (fun m => ‖H k m‖)
   ((e+e^2+e^3)^(k+1)/(4*((k+1 : ℕ) : ℝ))) := fun k =>
   ((q1b (k+1) |x|).div_const (4*((k+1 : ℕ) : ℝ))).congr_fun fun m => by
    dsimp only [H]; rw [qM (c := fun m => (tribonacciBlockCoeff (k+1) m : ℝ)/(4*((k+1 : ℕ) : ℝ)))
     (fun _ => by positivity)]; ring
  have P : Summable (fun k : ℕ => (e+e^2+e^3)^(k+1)/(4*((k+1 : ℕ) : ℝ))) := ((qX (u := e+e^2+e^3)
   (by rwa [abs_of_nonneg j])).mul_left (1/4 : ℝ)).summable.congr
    fun k => by ring
  exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
   ⟨fun k => (F k).summable,P.congr fun k => (F k).tsum_eq.symm⟩
 have G : HasSum (fun k : ℕ => (u+u^2+u^3)^(k+1)/(4*((k+1 : ℕ) : ℝ)))
  (-(1/4)*Real.log (1-u-u^2-u^3)) := by
  have A := (qX (u := u+u^2+u^3) o).mul_left (1/4 : ℝ)
  rw [show (1/4 : ℝ) * -Real.log (1-(u+u^2+u^3)) = -(1/4)*Real.log (1-u-u^2-u^3) by
   rw [show 1-u-u^2-u^3 = 1-(u+u^2+u^3) by ring]; ring] at A
  exact A.congr_fun fun k => by ring
 have y : HasSum (fun m : ℕ => ∑' k : ℕ,H k m)
  (-(1/4)*Real.log (1-u-u^2-u^3)) :=
  q1r p (G.congr_fun fun k => (O k).tsum_eq)
 refine y.congr_fun fun m => ?_
 rcases m with _ | m'
 · simp [H,tribonacciBlockCoeff]
 · simp only [Nat.le_add_left,↓reduceIte]; rw [tsum_eq_sum (s := range (m'+1)) fun k B => by
    simp only [mem_range,not_lt] at B; simp [H,qg (by omega : m'+1 < k+1)]]
   rw [cast_sum,sum_div,sum_mul,sum_div]; symm
   refine sum_nbij (· + 1)
    (fun k B => mem_Icc.mpr ⟨by omega,by have := mem_range.mp B; omega⟩)
    (fun _ _ _ _ h => Nat.succ.inj h)
    (fun k B => ⟨k-1,mem_coe.mpr (mem_range.mpr (by have := mem_Icc.mp B; omega)), by
     dsimp only; have := mem_Icc.mp B; omega⟩)
    (fun k _ => ?_)
   dsimp only [H]; obtain ⟨q,V⟩ := q1E k (m'+1); have Q : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
   rw [V,Nat.mul_div_cancel_left q (by omega),Nat.cast_mul]; field_simp [Q]
private theorem q0p (x : ℝ) :
 HasSum (fun m : ℕ => (-(1 / 2 : ℝ) * ((1 * stirlingSecond m 1 : ℕ) : ℝ) - (1 / 4 : ℝ) * ((2 *
  stirlingSecond m 2 : ℕ) : ℝ) - (1 / 2 : ℝ) * ((6 * stirlingSecond m 3 : ℕ) : ℝ) - ((1 / 2 : ℝ) *
  ((m.descFactorial 1 * (2 * stirlingSecond (m - 1) 2) : ℕ) : ℝ) + 2 * ((m.descFactorial 1 * (6 *
  stirlingSecond (m - 1) 3) : ℕ) : ℝ) + (3 / 2 : ℝ) * ((m.descFactorial 1 * (24 * stirlingSecond (m
  - 1) 4) : ℕ) : ℝ) + (1 / 2 : ℝ) * ((m.descFactorial 1 * (120 * stirlingSecond (m - 1) 5) : ℕ) :
  ℝ)) + ((1 / 2 : ℝ) * ((m.descFactorial 2 * (1 * stirlingSecond (m - 2) 1) : ℕ) : ℝ) + (9 / 4 : ℝ)
  * ((m.descFactorial 2 * (2 * stirlingSecond (m - 2) 2) : ℕ) : ℝ) + (1 / 2 : ℝ) * ((m.descFactorial
  2 * (6 * stirlingSecond (m - 2) 3) : ℕ) : ℝ)) - ((if m = 3 then (1 : ℝ) else 0) +
  ((m.descFactorial 3 * (1 * stirlingSecond (m - 3) 1) : ℕ) : ℝ)) + (if m = 4 then (3 : ℝ) else 0))
  * x ^ m / (m.factorial : ℝ))
  (galeSmallCorrection x) := by
 have i := (qH 1 x).mul_left (-(1/2 : ℝ)); have j := (qH 2 x).mul_left (-(1/4 : ℝ))
 have o := (qH 3 x).mul_left (-(1/2 : ℝ)); have p := (qk 1 2 x).mul_left (1/2 : ℝ)
 have y := (qk 1 3 x).mul_left 2; have A := (qk 1 4 x).mul_left (3/2 : ℝ)
 have B := (qk 1 5 x).mul_left (1/2 : ℝ); have D := (qk 2 1 x).mul_left (1/2 : ℝ)
 have E := (qk 2 2 x).mul_left (9/4 : ℝ); have F := (qk 2 3 x).mul_left (1/2 : ℝ)
 have G : HasSum (fun m : ℕ => (if m = 3 then (1 : ℝ) else 0)*x^m/(m.factorial : ℝ))
  (x^3/6) := by
  convert hasSum_single (α := ℝ) 3
   (f := fun m : ℕ => (if m = 3 then (1 : ℝ) else 0)*x^m/(m.factorial : ℝ))
   (fun m H => by simp [H]) using 1
  simp [factorial]
 have J := qk 3 1 x
 have K : HasSum (fun m : ℕ => (if m = 4 then (3 : ℝ) else 0)*x^m/(m.factorial : ℝ))
  ((1/8 : ℝ)*x^4) := by
  convert hasSum_single (α := ℝ) 4
   (f := fun m : ℕ => (if m = 4 then (3 : ℝ) else 0)*x^m/(m.factorial : ℝ))
   (fun m H => by simp [H]) using 1
  simp [factorial]; ring
 have e := ((((((i.add j).add o).sub (((p.add y).add A).add B)).add ((D.add E).add F)).sub (G.add
  J)).add K)
 have M : -(1/2)*(exp x-1)^1 + -(1/4)*(exp x-1)^2 + -(1/2)*(exp x-1)^3 - (1/2*(x^1*(exp
  x-1)^2)+2*(x^1*(exp x-1)^3) + 3/2*(x^1*(exp x-1)^4)+1/2*(x^1*(exp x-1)^5)) + (1/2*(x^2*(exp
  x-1)^1)+9/4*(x^2*(exp x-1)^2) + 1/2*(x^2*(exp x-1)^3)) - (x^3/6+x^3*(exp x-1)^1)+1/8*x^4 =
  galeSmallCorrection x := by
  unfold galeSmallCorrection; ring
 rw [M] at e; refine e.congr_fun fun m => ?_
 dsimp only [factorial]; ring
private theorem q10 : 1 / 5 < galeSingularity := by
 obtain ⟨_,_,_,i,_⟩ := qU; unfold galeSingularity; have j : exp (1/5 : ℝ) < 1+invTribonacci := by
  have e := exp_bound (x := (1/5 : ℝ)) (by norm_num) (n := 2) (by norm_num)
  simp only [sum_range_succ,sum_range_zero,factorial,pow_zero,pow_one,Nat.cast_one, div_one,
   zero_add, abs_of_pos (by norm_num : (0 : ℝ) < 1/5)] at e
  linarith [(abs_le.mp e).2]
 simpa using log_lt_log (exp_pos _) j
private theorem qp {m : ℕ} (G : 5 ≤ m) :
 cApexFree m (m - 3) = apexFreeCorankThreeFormula m := by
 have p : ∀ x : ℝ, HasSum (fun k : ℕ => (if k = 1 then (1/4 : ℝ) else 0) * x^k/(k.factorial : ℝ))
  (x/4) := fun x => by
  convert hasSum_single (α := ℝ) 1
   (f := fun k : ℕ => (if k = 1 then (1/4 : ℝ) else 0)*x^k/(k.factorial : ℝ))
   (fun k H => by simp [H]) using 1
  simp; ring
 have y := q0j (δ := 1/5) (by norm_num) (fun x E => ⟨apexFreeCorankThreeEGF x, (q1j E).congr_fun
  (fun k => (mul_div_right_comm _ _ _).symm), q1Z (q0F (E.trans q10)) (p x) (q0p x)⟩) m
 have j : (m.factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero m)
 have e := congrArg (fun z : ℝ => z*(m.factorial : ℝ)) y
 rw [div_mul_cancel₀ _ j,div_mul_cancel₀ _ j,if_pos G,if_pos (by omega : 1 ≤ m),if_neg (by
  omega : m ≠ 1), if_neg (by omega : m ≠ 3), if_neg (by omega : m ≠ 4),qA (by omega : 1 ≤ m), qA (by
  omega : 1 ≤ m-2),qA (by omega : 1 ≤ m-3), q1c (by omega : 1 ≤ m)] at e
 simp only [descFactorial_one,mul_one] at e
 have A : (m.descFactorial 2 : ℝ) = 2*(m.choose 2 : ℝ) := by
  exact_mod_cast (show m.descFactorial 2 = 2*m.choose 2 by
   rw [Nat.choose_eq_descFactorial_div_factorial]
   exact (Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial m 2)).symm)
 have B : (m.descFactorial 3 : ℝ) = 6*(m.choose 3 : ℝ) := by
  exact_mod_cast (show m.descFactorial 3 = 6*m.choose 3 by
   rw [Nat.choose_eq_descFactorial_div_factorial]
   exact (Nat.mul_div_cancel' (Nat.factorial_dvd_descFactorial m 3)).symm)
 have J : -(1/2 : ℝ)-(1/4 : ℝ)*((2*(2^(m-1)-1) : ℕ) : ℝ) = -((2^(m-2) : ℕ) : ℝ) := by
  have D : 1 ≤ 2^(m-1) := Nat.one_le_pow _ 2 (by norm_num); have i : 2^(m-1) = 2*2^(m-2) := by
   conv_lhs => rw [show m-1 = (m-2)+1 by omega,_root_.pow_succ']
  rw [Nat.cast_mul,Nat.cast_sub D,i]; push_cast; ring
 let S_log : ℕ := ∑ k ∈ Icc 1 m, tribonacciBlockCoeff k m/k
 let Pos : ℕ := m.choose 2*(1+9*stirlingSecond (m-2) 2+6*stirlingSecond (m-2) 3)
 let Neg : ℕ := 2^(m-2)+3*stirlingSecond m 3 + m*(stirlingSecond (m-1) 2+12*stirlingSecond (m-1) 3 +
  36*stirlingSecond (m-1) 4+60*stirlingSecond (m-1) 5)+6*m.choose 3
 have o : 4*((cApexFree m (m-3)+Neg : ℕ) : ℝ) = (S_log : ℝ)+4*(Pos : ℝ) := by
  push_cast [Pos,Neg,S_log] at e ⊢; rw [A,B] at e
  have D : 1 ≤ 2^(m-1) := Nat.one_le_pow _ 2 (by norm_num)
  have i : (2 : ℝ)^(m-1) = 2*(2 : ℝ)^(m-2) := by
   rw [show m-1 = (m-2)+1 by omega,_root_.pow_succ']
  simp only [Nat.cast_sub D,Nat.cast_pow,cast_ofNat,Nat.cast_one,i] at e; linarith
 have F : 4*(cApexFree m (m-3)+Neg) = S_log+4*Pos := by exact_mod_cast o
 unfold apexFreeCorankThreeFormula; change cApexFree m (m-3) = S_log/4+Pos-Neg; omega
private theorem q05 {d : ℕ} (e : 2 ≤ d) :
 c (d + 3) d = generalCorankThreeFormula (d + 3) := by
 rw [(qS e).2.2]; unfold generalCorankThreeFormula; rw [show d+3-4 = d-1 by omega]
 refine sum_congr rfl fun z i => ?_
 have j := mem_range.mp i; rw [show d-z = d+3-z-3 by omega,qp (by omega)]
private theorem qZ {x : ℝ} (B : |x| < galeSingularity) :
 HasSum (fun m : ℕ => (if 5 ≤ m then (cApexFree m (m - 3) : ℝ) else 0) * x ^ m / (m.factorial : ℝ))
  (apexFreeCorankThreeEGF x) := by
 have o : ∀ y : ℝ, HasSum (fun k : ℕ => (if k = 1 then (1/4 : ℝ) else 0) * y^k/(k.factorial : ℝ))
  (y/4) := fun y => by
  convert hasSum_single (α := ℝ) 1
   (f := fun k : ℕ => (if k = 1 then (1/4 : ℝ) else 0)*y^k/(k.factorial : ℝ))
   (fun k D => by simp [D]) using 1
  simp; ring
 have A : ∀ y : ℝ, |y| < galeSingularity → HasSum (fun m : ℕ => _*y^m/(m.factorial : ℝ))
  (apexFreeCorankThreeEGF y) := fun y j => (((q0F j).add (o y)).add (q0p y)).congr_fun fun m => by
  rw [← add_div,← add_div,← add_mul,
    ← add_mul]
 have e := q0j (δ := 1/5) (by norm_num) (fun y j => ⟨apexFreeCorankThreeEGF y, (q1j j).congr_fun fun
  m => by rw [mul_div_right_comm],
   (A y (j.trans q10)).congr_fun fun m => by rw [mul_div_right_comm]⟩)
 refine (A x B).congr_fun fun m => ?_
 have i := congrArg (· * (m.factorial : ℝ)) (e m)
 have p : (m.factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero m)
 simp only [div_mul_cancel₀ _ p] at i; rw [← i]
private theorem q1t {x : ℝ} (A : |x| < galeSingularity) :
 HasSum (fun n : ℕ => (if 5 ≤ n then (c n (n - 3) : ℝ) else 0) * x ^ n / (n.factorial : ℝ))
  (generalCorankThreeEGF x) := by
 have i := q0E ((qV x).congr_fun fun m => by rw [one_mul])
  (qZ A)
  ((qV |x|).summable.congr fun m => by
   simpa only [one_mul] using (qM (fun _ => zero_le_one) x m).symm)
  ((qZ (by rwa [abs_abs] : |(|x|)| < galeSingularity)).summable.congr fun m => (qM (c := fun k => if
   5 ≤ k then (cApexFree k (k-3) : ℝ) else 0) (fun k => by split_ifs <;> positivity) x m).symm)
 unfold generalCorankThreeEGF; refine i.congr_fun fun n => ?_
 congr 2; by_cases o : 5 ≤ n
 · have e : c n (n-3) = generalCorankThreeFormula n := by
    simpa [show n-3+3 = n by omega] using q05 (d := n-3) (by omega)
   rw [if_pos o,e]; unfold generalCorankThreeFormula
   have p : ∑ j ∈ range (n+1), (n.choose j : ℝ)*1*(if 5 ≤ n-j then (cApexFree (n-j) (n-j-3) : ℝ)
    else 0) = ∑ z ∈ range (n-4), (n.choose z : ℝ)*(apexFreeCorankThreeFormula (n-z) : ℝ) := by
    have y : (range (n+1)).filter (fun j => 5 ≤ n-j) = range (n-4) := by
     ext j; simp only [mem_filter,mem_range]; omega
    rw [show (∑ j ∈ range (n+1),(n.choose j : ℝ)*1*(if 5 ≤ n-j then (cApexFree (n-j) (n-j-3) : ℝ)
     else 0)) = ∑ j ∈ (range (n+1)).filter (fun j => 5 ≤ n-j),(n.choose j : ℝ)*(cApexFree (n-j)
     (n-j-3) : ℝ) by
     rw [sum_filter]; exact sum_congr rfl fun j _ => by split_ifs <;> simp, y]
    exact sum_congr rfl fun z B => by
     have := mem_range.mp B; rw [qp (by omega)]
   rw [p,cast_sum]; simp [Nat.cast_mul]
 · rw [if_neg o]; symm; exact sum_eq_zero fun j _ => by rw [if_neg (by omega),mul_zero]
private theorem q1D :
 (cs 5 2 = 12 ∧ cs 6 3 = 195 ∧ cs 7 4 = 2145 ∧ cs 8 5 = 23170) ∧
 (cApexFree 5 2 = 12 ∧ cApexFree 6 3 = 1155 ∧ cApexFree 7 4 = 36270 ∧ cApexFree 8 5 = 820225) ∧
 (c 5 2 = 12 ∧ c 6 3 = 1227 ∧ c 7 4 = 44607 ∧ c 8 5 = 1143397) := by
 have P : ∀ n k, stirlingSecond (n+1) (k+1) = stirlingSecond n k+(k+1)*stirlingSecond n (k+1) := fun
  _ _ => rfl
 have e : (∀ k,stirlingSecond 0 (k+1) = 0) ∧ (∀ n,stirlingSecond (n+1) 0 = 0) ∧ stirlingSecond 0 0 =
  1 := ⟨fun _ => rfl,fun _ => rfl,rfl⟩
 have a0 : cs 5 2 = 12 ∧ cs 6 3 = 195 ∧ cs 7 4 = 2145 ∧ cs 8 5 = 23170 := by
  refine ⟨?_,?_,?_,?_⟩ <;> (
   rw [qP (by norm_num)]; unfold simplicialCorankThreeFormula
   simp [P,e,sum_Icc_succ_top,factorial,Nat.choose])
 have o : ∀ m, tribonacciBlockCoeff 1 m = if 1 ≤ m then 3^m+2-2*2^m else 0 := fun m => by
  rcases m with _ | m'
  · simp [tribonacciBlockCoeff]
  · simp only [Nat.le_add_left,↓reduceIte,tribonacciBlockCoeff]
    rw [sum_eq_single (m'+1) (fun j Q a1 => by
      have := (mem_Icc.mp Q).2
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m'+1-j ≠ 0) with ⟨t,ht⟩
      rw [ht]; simp [tribonacciBlockCoeff])
     (fun h => absurd (mem_Icc.mpr ⟨by omega,le_rfl⟩) h),
     choose_self, Nat.sub_self]; simp [tribonacciBlockCoeff]
 have V : ∀ k m, tribonacciBlockCoeff (k+2) m = ∑ j ∈ Icc 1 (m-(k+1)), m.choose
  j*(3^j+2-2*2^j)*tribonacciBlockCoeff (k+1) (m-j) := fun k m => by
  change ∑ j ∈ Icc 1 m, _ = _; symm; refine sum_subset (fun j Q => by
   simp only [mem_Icc] at Q ⊢; omega)
   fun j Q W => ?_
  simp only [mem_Icc] at Q W; rw [qg (by omega : m-j < k+1),mul_zero]
 have _ := e
 have p : ∀ {b : ℕ} (f : ℕ → ℕ), (∑ j ∈ Icc 1 1,f j = f 1) ∧ (∑ j ∈ Icc 1 2,f j = f 1+f 2) ∧ (∑ j ∈
  Icc 1 3,f j = f 1+f 2+f 3) ∧ (∑ j ∈ Icc 1 4,f j = f 1+f 2+f 3+f 4) ∧ (∑ j ∈ Icc 1 5,f j = f 1+f
  2+f 3+f 4+f 5) ∧ (∑ j ∈ Icc 1 6,f j = f 1+f 2+f 3+f 4+f 5+f 6) ∧ (∑ j ∈ Icc 1 7,f j = f 1+f 2+f
  3+f 4+f 5+f 6+f 7) ∧ (∑ j ∈ Icc 1 8,f j = f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8) := fun {_} f => by
  have Z : ∑ j ∈ Icc 1 1, f j = f 1 := by simp
  have e2 : ∑ j ∈ Icc 1 2, f j = f 1+f 2 := by
   rw [sum_Icc_succ_top (by norm_num : 1 ≤ 2),Z]
  have e3 : ∑ j ∈ Icc 1 3, f j = f 1+f 2+f 3 := by
   rw [sum_Icc_succ_top (by norm_num : 1 ≤ 3),e2]
  have e4 : ∑ j ∈ Icc 1 4, f j = f 1+f 2+f 3+f 4 := by
   rw [sum_Icc_succ_top (by norm_num : 1 ≤ 4),e3]
  have e5 : ∑ j ∈ Icc 1 5, f j = f 1+f 2+f 3+f 4+f 5 := by
   rw [sum_Icc_succ_top (by norm_num : 1 ≤ 5),e4]
  have e6 : ∑ j ∈ Icc 1 6, f j = f 1+f 2+f 3+f 4+f 5+f 6 := by
   rw [sum_Icc_succ_top (by norm_num : 1 ≤ 6),e5]
  have e7 : ∑ j ∈ Icc 1 7, f j = f 1+f 2+f 3+f 4+f 5+f 6+f 7 := by
   rw [sum_Icc_succ_top (by norm_num : 1 ≤ 7),e6]
  have e8 : ∑ j ∈ Icc 1 8, f j = f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8 := by
   rw [sum_Icc_succ_top (by norm_num : 1 ≤ 8),e7]
  exact ⟨Z,e2,e3,e4,e5,e6,e7,e8⟩
 have X : ∑ m ∈ Icc 2 2, (factorial (2*m)/2)*stirlingSecond 5 (2*m+1) = 12*stirlingSecond 5 5 := by
  simp [factorial]
 have S : ∑ m ∈ Icc 2 2, (factorial (2*m)/2)*stirlingSecond 6 (2*m+1) = 12*stirlingSecond 6 5 := by
  simp [factorial]
 have T : ∑ m ∈ Icc 2 3, (factorial (2*m)/2)*stirlingSecond 7 (2*m+1) = 12*stirlingSecond 7
  5+360*stirlingSecond 7 7 := by
  rw [sum_Icc_succ_top (by norm_num : 2 ≤ 3)]; simp [factorial]
 have U : ∑ m ∈ Icc 2 3, (factorial (2*m)/2)*stirlingSecond 8 (2*m+1) = 12*stirlingSecond 8
  5+360*stirlingSecond 8 7 := by
  rw [sum_Icc_succ_top (by norm_num : 2 ≤ 3)]; simp [factorial]
 have i : ∀ k m : ℕ, tribonacciBlockCoeff (k+1) m = ∑ j ∈ Icc 1 m, m.choose j*(3^j+2-2*2^j) *
  tribonacciBlockCoeff k (m-j) := fun _ _ => rfl
 have y : tribonacciBlockCoeff 2 2 = 2 ∧ tribonacciBlockCoeff 2 3 = 18 ∧ tribonacciBlockCoeff 2 4 =
  158 ∧ tribonacciBlockCoeff 2 5 = 1290 ∧ tribonacciBlockCoeff 2 6 = 10142 ∧ tribonacciBlockCoeff 2
  7 = 77658 ∧ tribonacciBlockCoeff 2 8 = 577838 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (rw [i]; norm_num [@p 0,o,Nat.choose])
 have A : tribonacciBlockCoeff 3 3 = 6 ∧ tribonacciBlockCoeff 3 4 = 108 ∧ tribonacciBlockCoeff 3 5 =
  1590 ∧ tribonacciBlockCoeff 3 6 = 21060 ∧ tribonacciBlockCoeff 3 7 = 263886 ∧ tribonacciBlockCoeff
  3 8 = 3192588 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> (rw [i]; norm_num [@p 0,y,
    qg, Nat.choose])
 have B : tribonacciBlockCoeff 4 4 = 24 ∧ tribonacciBlockCoeff 4 5 = 720 ∧ tribonacciBlockCoeff 4 6
  = 15960 ∧ tribonacciBlockCoeff 4 7 = 307440 ∧ tribonacciBlockCoeff 4 8 = 5484024 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> (rw [i]; norm_num [@p 0,A,
    qg, Nat.choose])
 have D : tribonacciBlockCoeff 5 5 = 120 ∧ tribonacciBlockCoeff 5 6 = 5400 ∧ tribonacciBlockCoeff 5
  7 = 168000 ∧ tribonacciBlockCoeff 5 8 = 4410000 := by
  refine ⟨?_,?_,?_,?_⟩ <;> (rw [i]; norm_num [@p 0,B,
    qg, Nat.choose])
 have M : tribonacciBlockCoeff 6 6 = 720 ∧ tribonacciBlockCoeff 6 7 = 45360 ∧ tribonacciBlockCoeff 6
  8 = 1884960 := by
  refine ⟨?_,?_,?_⟩ <;> (rw [i]; norm_num [@p 0,D,
    qg, Nat.choose])
 have O : tribonacciBlockCoeff 7 7 = 5040 ∧ tribonacciBlockCoeff 7 8 = 423360 := by
  refine ⟨?_,?_⟩ <;> (rw [i]; norm_num [@p 0,M,
    qg, Nat.choose])
 have Y : tribonacciBlockCoeff 8 8 = 40320 := by
  rw [i]; norm_num [@p 0,O,qg, Nat.choose]
 have E : apexFreeCorankThreeFormula 5 = 12 := by
  unfold apexFreeCorankThreeFormula; norm_num [@p 0,o, y, A, B, D, P, e, Nat.choose]
 have F : apexFreeCorankThreeFormula 6 = 1155 := by
  unfold apexFreeCorankThreeFormula; norm_num [@p 0,o, y, A, B, D, M, P, e, Nat.choose]
 have G : apexFreeCorankThreeFormula 7 = 36270 := by
  unfold apexFreeCorankThreeFormula; norm_num [@p 0,o, y, A, B, D, M, O, P, e, Nat.choose]
 have H : apexFreeCorankThreeFormula 8 = 820225 := by
  unfold apexFreeCorankThreeFormula; norm_num [@p 0,o, y, A, B, D, M, O, Y, P, e, Nat.choose]
 have J : cs 5 2 = 12 ∧ cs 6 3 = 195 ∧ cs 7 4 = 2145 ∧ cs 8 5 = 23170 := by
  rw [qP (d := 2) le_rfl,qP (d := 3) (by norm_num),qP (d := 4) (by norm_num), qP (d := 5) (by
   norm_num)]
  unfold simplicialCorankThreeFormula
  simp only [show (5-1)/2 = 2 by norm_num,show (7-1)/2 = 3 by norm_num,
   X, S, T, U]
  norm_num [P,e,Nat.choose]
 have K : cApexFree 5 2 = 12 ∧ cApexFree 6 3 = 1155 ∧ cApexFree 7 4 = 36270 ∧ cApexFree 8 5 = 820225
  := ⟨(qp (m := 5) le_rfl).trans E, (qp (m := 6) (by norm_num)).trans F, (qp (m := 7) (by
  norm_num)).trans G, (qp (m := 8) (by norm_num)).trans H⟩
 have N : c 5 2 = 12 ∧ c 6 3 = 1227 ∧ c 7 4 = 44607 ∧ c 8 5 = 1143397 := by
  rw [q05 (d := 2) le_rfl,q05 (d := 3) (by norm_num),q05 (d := 4) (by norm_num), q05 (d := 5) (by
   norm_num)]
  unfold generalCorankThreeFormula; simp only [sum_range_succ,sum_range_zero,E,F,G,H]
  norm_num [Nat.choose]
 exact ⟨J,K,N⟩
private theorem q1g {t : ℝ} (p : 0 < t) (y : t < 1) (K : ℕ) :
 (∑ k ∈ range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1)) ≤ Real.log ((1 + t) / (1 - t))
  ∧
 Real.log ((1 + t) / (1 - t)) ≤ (∑ k ∈ range K, (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1))
  + 2 * t ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - t ^ 2)) := by
 let f : ℕ → ℝ := fun k => (2 : ℝ)*(1/(2*(k : ℝ)+1))*t^(2*k+1)
 have o : Real.log ((1+t)/(1-t)) = Real.log (1+t)-Real.log (1-t) := log_div (by linarith) (by
  linarith)
 have A : HasSum f (Real.log ((1+t)/(1-t))) := by
  rw [o]; exact hasSum_log_sub_log_of_abs_lt_one (by rw [abs_of_pos p]; exact y)
 have B : ∀ k, 0 ≤ f k := fun k => by dsimp only [f]; positivity
 have e : HasSum (fun j => f (j+K))
  (Real.log ((1+t)/(1-t)) - ∑ k ∈ range K,f k) := by
  have h := (hasSum_nat_add_iff' K).mpr A; exact h
 have D : t^2 < 1 := by nlinarith
 have i : HasSum (fun j : ℕ => (2*t^(2*K+1)/(2*(K : ℝ)+1))*(t^2)^j)
  (2*t^(2*K+1)/((2*(K : ℝ)+1)*(1-t^2))) := by
  have F := (hasSum_geometric_of_lt_one (sq_nonneg t) D).mul_left
   (2*t^(2*K+1)/(2*(K : ℝ)+1))
  rwa [← div_eq_mul_inv,div_div] at F
 have E : ∀ j : ℕ, f (j+K) ≤ (2*t^(2*K+1)/(2*(K : ℝ)+1))*(t^2)^j := fun j => by
  dsimp only [f]; have G : t^(2*(j+K)+1) = t^(2*K+1)*(t^2)^j := by
   rw [← pow_mul,← pow_add]; congr 1; ring
  rw [G]; have H : (1 : ℝ)/(2*((j+K : ℕ) : ℝ)+1) ≤ 1/(2*(K : ℝ)+1) := one_div_le_one_div_of_le (by
   positivity) (by push_cast; linarith)
  calc
   (2 : ℝ)*(1/(2*((j+K : ℕ) : ℝ)+1))*(t^(2*K+1)*(t^2)^j)
    ≤ 2*(1/(2*(K : ℝ)+1))*(t^(2*K+1)*(t^2)^j) :=
     mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H zero_le_two) (by positivity)
   _ = (2*t^(2*K+1)/(2*(K : ℝ)+1))*(t^2)^j := by ring
 refine ⟨?_,?_⟩
 · linarith [e.nonneg fun j => B (j+K)]
 · linarith [hasSum_le E e i]
private theorem qy :
 ((543689 : ℝ) / 1000000 < invTribonacci ∧ invTribonacci < (543690 : ℝ) / 1000000) ∧
 ((693147 : ℝ) / 1000000 < Real.log 2 ∧ Real.log 2 < (693148 : ℝ) / 1000000) ∧
 ((43417 : ℝ) / 100000 < galeSingularity ∧ galeSingularity < (43418 : ℝ) / 100000) ∧
 ((62638 : ℝ) / 100000 < simplicialRatioBase ∧ simplicialRatioBase < (62639 : ℝ) / 100000) ∧
 ((64779 : ℝ) / 100000 < simplicialRatioPrefactor ∧ simplicialRatioPrefactor < (64780 : ℝ) / 100000)
  := by
 obtain ⟨S,o,_,_,_⟩ := qU; let P : ℝ → ℝ := fun u => u+u^2+u^3
 have i : StrictMono P := fun a b J => by
  have K : P b-P a = (b-a) * ((1/2)*(a+1)^2+(1/2)*(b+1)^2+(1/2)*(a+b)^2) := by
   dsimp only [P]; ring
  have A : 0 < (1/2)*(a+1)^2+(1/2)*(b+1)^2+(1/2)*(a+b)^2 := by
   rcases ne_or_eq a (-1) with ha | rfl
   · have : 0 < (a+1)^2 := sq_pos_of_ne_zero (by intro h; apply ha; linarith)
     positivity
   · have : 0 < (b+1)^2 := sq_pos_of_ne_zero (by linarith); positivity
  linarith [mul_pos (sub_pos.mpr J) A]
 have B : (543689 : ℝ)/1000000 < invTribonacci := by
  by_contra h; rw [not_lt] at h
  have := i.monotone h; dsimp only [P] at this; rw [o] at this; norm_num at this
 have D : invTribonacci < (543690 : ℝ)/1000000 := by
  by_contra h; rw [not_lt] at h
  have := i.monotone h; dsimp only [P] at this; rw [o] at this; norm_num at this
 have j : (693147 : ℝ)/1000000 < Real.log 2 ∧ Real.log 2 < (693148 : ℝ)/1000000 := by
  obtain ⟨M,N⟩ := q1g (t := 1/3) (by norm_num) (by norm_num) 6
  rw [show ((1 : ℝ)+1/3)/(1-1/3) = 2 by norm_num] at M N
  simp only [sum_range_succ,sum_range_zero] at M N
  exact ⟨by norm_num at M ⊢; linarith,by norm_num at N ⊢; linarith⟩
 have e : (4341745 : ℝ)/10000000 < galeSingularity ∧ galeSingularity < (4341759 : ℝ)/10000000 := by
  unfold galeSingularity; set a : ℝ := 2137403/10000000; set b : ℝ := 2137407/10000000
  obtain ⟨E,_⟩ := q1g (t := a) (by positivity) (by norm_num [a]) 4
  obtain ⟨_,F⟩ := q1g (t := b) (by positivity) (by norm_num [b]) 4
  have O : Real.log ((1+a)/(1-a)) < Real.log (1+invTribonacci) := log_lt_log (by norm_num [a]) (by
   norm_num [a]; linarith)
  have Q : Real.log (1+invTribonacci) < Real.log ((1+b)/(1-b)) := log_lt_log (by linarith) (by
   norm_num [b]; linarith)
  simp only [sum_range_succ,sum_range_zero,a,b] at E F
  exact ⟨by norm_num at E ⊢; linarith,by norm_num at F ⊢; linarith⟩
 have G : (62638 : ℝ)/100000 < simplicialRatioBase ∧ simplicialRatioBase < (62639 : ℝ)/100000 := by
  unfold simplicialRatioBase; have p : 0 < Real.log 2 := by linarith [j.1]
  refine ⟨?_,?_⟩
  · rw [lt_div_iff₀ p]; linarith [e.1,j.2]
  · rw [div_lt_iff₀ p]; linarith [e.2,j.1]
 have y : (64779 : ℝ)/100000 < simplicialRatioPrefactor ∧ simplicialRatioPrefactor < (64780 :
  ℝ)/100000 := by
  unfold simplicialRatioPrefactor; have H : 0 < 1+invTribonacci := by linarith
  refine ⟨?_,?_⟩
  · rw [lt_div_iff₀ H]; linarith
  · rw [div_lt_iff₀ H]; linarith
 exact ⟨⟨B,D⟩,j,⟨by linarith [e.1],by linarith [e.2]⟩,G,y⟩
private theorem q0D (p : ℕ) {a q : ℝ} (G : 0 < a) (B : 0 < q) :
 ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ p * a ^ m / ((m - 1).factorial : ℝ) ≤ C * q ^ m := by
 let b : ℝ := exp 1*(a/q); have H : 0 < b := by positivity
 have i : Tendsto (fun k : ℕ => b^(k+1)/(k.factorial : ℝ))
  atTop (nhds 0) := by
  simpa only [pow_succ,mul_div_right_comm,zero_mul] using (Real.summable_pow_div_factorial
   b).tendsto_atTop_zero.mul_const b
 obtain ⟨N,D⟩ := Metric.tendsto_atTop.mp i 1 zero_lt_one
 have e : ∀ k : ℕ, N ≤ k → b^(k+1)/(k.factorial : ℝ) ≤ 1 := fun k y => by
  have h := D k y; rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at h; exact h.le
 let M : ℝ := (range (N+1)).sup' ⟨0,mem_range.mpr (succ_pos N)⟩
  (fun k => max 1 (b^(k+1)/(k.factorial : ℝ)))
 have A : 1 ≤ M := le_trans (le_max_left _ _)
  (le_sup' (f := fun k => max 1 (b^(k+1)/(k.factorial : ℝ))) (mem_range.mpr (succ_pos N)))
 have o : ∀ k : ℕ, b^(k+1)/(k.factorial : ℝ) ≤ M := fun k => by
  by_cases y : k ≤ N
  · exact le_trans (le_max_right _ _)
     (le_sup' (f := fun j => max 1 (b^(j+1)/(j.factorial : ℝ))) (mem_range.mpr (Nat.lt_succ_of_le
      y)))
  · exact (e k (by omega)).trans A
 refine ⟨(p.factorial : ℝ)*M,by positivity,fun m J => ?_⟩
 have E : (m : ℝ)^p ≤ (p.factorial : ℝ)*(exp 1)^m := by
  rw [← exp_nat_mul,mul_one]; have h := Real.pow_div_factorial_le_exp (m : ℝ) (cast_nonneg m) p
  rwa [div_le_iff₀ (cast_pos.mpr (factorial_pos p)),mul_comm] at h
 obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
 simp only [Nat.add_sub_cancel]
 have F := mul_le_mul_of_nonneg_left (o k)
  (mul_nonneg (cast_nonneg p.factorial) (pow_nonneg B.le (k+1)))
 calc
  ((k+1 : ℕ) : ℝ)^p*a^(k+1)/(k.factorial : ℝ)
   ≤ ((p.factorial : ℝ)*(exp 1)^(k+1))*a^(k+1)/(k.factorial : ℝ) := by
    gcongr
  _ = (p.factorial : ℝ)*q^(k+1)*(b^(k+1)/(k.factorial : ℝ)) := by
   dsimp only [b]; rw [mul_pow,div_pow]; field_simp [B.ne',(cast_ne_zero.mpr (factorial_ne_zero k))]
  _ ≤ (p.factorial : ℝ)*M*q^(k+1) := by linarith
private theorem q0W
 {g : ℂ → ℂ} {L : ℕ → ℝ} {α r R δ : ℝ}
 (hg : Differentiable ℂ g) (ag : g 0 = 0) (hgα : g (α : ℂ) = 1)
 (hdα : deriv g (α : ℂ) ≠ 0)
 (hα : 0 < α) (hαr : α < r) (a3 : r < R) (hδ : 0 < δ)
 (J : ∀ x : ℝ, (g (x : ℂ)).im = 0 ∧ (deriv g (x : ℂ)).im = 0)
 (X : ∀ z ∈ ball (0 : ℂ) R, g z = 1 → z = (α : ℂ))
 (a4 : ∀ x : ℝ, |x| < min δ α → (g (x : ℂ)).re < 1)
 (hL : ∀ x : ℝ, |x| < min δ α → HasSum (fun m : ℕ => L m * x ^ m / (m.factorial : ℝ)) (-Real.log (1
  - (g (x : ℂ)).re))) :
 ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m → |L m / (((m - 1).factorial : ℝ) / α ^ m) - 1| ≤ K * (α / r) ^ m
  := by
 let c : ℂ := (α : ℂ)
 have e : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ (dslope f c) := fun hf =>
  differentiableOn_univ.mp
   ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn)
 have ah : Differentiable ℂ (deriv g) := differentiableOn_univ.mp (hg.differentiableOn.deriv
  isOpen_univ)
 let g₁ : ℂ → ℂ := dslope g c; let g₂ : ℂ → ℂ := dslope g₁ c; let d₁ : ℂ → ℂ := dslope (deriv g) c
 have hg₁ : Differentiable ℂ g₁ := e hg; have hg₂ : Differentiable ℂ g₂ := e hg₁
 have hd₁ : Differentiable ℂ d₁ := e ah; have hg₁c : g₁ c = deriv g c := dslope_same g c
 have hg₁_ne : ∀ z ∈ ball (0 : ℂ) R, g₁ z ≠ 0 := fun z hz h0 => by
  by_cases N : z = c
  · rw [N,hg₁c] at h0; exact hdα h0
  · have Y : g z-1 = (z-c)*g₁ z := by
     have h := (sub_smul_dslope g c z).symm; rw [hgα,smul_eq_mul] at h; exact h
    rw [h0,mul_zero] at Y; exact N (X z hz (sub_eq_zero.mp Y))
 let q : ℂ → ℂ := fun z => (g₂ z-d₁ z)/g₁ z
 have O : DifferentiableOn ℂ q (ball (0 : ℂ) R) := (hg₂.sub hd₁).differentiableOn.div
  hg₁.differentiableOn hg₁_ne
 have Z : ∀ z ∈ ball (0 : ℂ) R, z ≠ c → q z = deriv g z/(1-g z)-1/(c-z) := fun z hz N => by
  have ay : 1-g z ≠ 0 := sub_ne_zero.mpr fun h => N (X z hz h.symm)
  have a0 : c-z ≠ 0 := sub_ne_zero.mpr N.symm; have ai : g z-1 = (z-c)*g₁ z := by
   have h := (sub_smul_dslope g c z).symm; rw [hgα,smul_eq_mul] at h; exact h
  have hg₁z : g₁ z-deriv g c = (z-c)*g₂ z := by
   simpa only [g₂,hg₁c,smul_eq_mul] using (sub_smul_dslope g₁ c z).symm
  have aj : deriv g z-deriv g c = (z-c)*d₁ z := by
   simpa only [d₁,smul_eq_mul] using (sub_smul_dslope (deriv g) c z).symm
  have hg₁0 : g₁ z ≠ 0 := hg₁_ne z hz; have a5 : 1-g z = (c-z)*g₁ z := by linear_combination -ai
  have a6 : g₁ z-deriv g z = (z-c)*(g₂ z-d₁ z) := by linear_combination hg₁z-aj
  dsimp only [q]; rw [a5,div_sub_div _ _ (mul_ne_zero a0 hg₁0) a0]; field_simp [a0,hg₁0]
  linear_combination a6
 have D : 0 < r := lt_trans hα hαr; let S : NNReal := ⟨r,D.le⟩; have a7 : 0 < S := D
 have j : DifferentiableOn ℂ q (closedBall (0 : ℂ) S) := O.mono (closedBall_subset_ball a3)
 let p := cauchyPowerSeries q 0 r
 have hp : HasFPowerSeriesOnBall q p 0 S := j.hasFPowerSeriesOnBall a7
 let M : ℝ := max 1 ((2*Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2*Real.pi, ‖q (circleMap 0 r θ)‖)
 have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
 let b : ℕ → ℝ := fun k => (p.coeff k).re; have o : ∀ k : ℕ, |b k| ≤ M/r^k := fun k => by
  calc
   |b k| ≤ ‖p.coeff k‖ := Complex.abs_re_le_norm _
   _ = ‖p k‖ := (p.norm_apply_eq_norm_coef (n := k)).symm
   _ ≤ ((2*Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2*Real.pi,‖q (circleMap 0 r θ)‖) *
    |r|⁻¹ ^ k := norm_cauchyPowerSeries_le q 0 r k
   _ ≤ M*r⁻¹ ^ k := by
    rw [abs_of_pos D]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
   _ = M/r^k := by rw [inv_pow,div_eq_mul_inv]
 have T : ∀ t : ℝ, |t| < r → HasSum (fun k : ℕ => b k*t^k) (q (t : ℂ)).re := fun t H => by
   have a8 : (t : ℂ) ∈ eball (0 : ℂ) S := by
    rw [eball_coe,mem_ball_zero_iff,Complex.norm_real,norm_eq_abs]; exact H
   have hs := Complex.reCLM.hasSum (by simpa only [zero_add] using hp.hasSum a8)
   refine hs.congr_fun fun k => ?_
   simp only [Complex.reCLM_apply]
   rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,←
    Complex.ofReal_pow,smul_eq_mul,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_comm]
 let ρ : ℝ := min δ α; have hρ : 0 < ρ := lt_min hδ hα
 have hρr : ρ < r := lt_of_le_of_lt (min_le_right δ α) hαr
 have A : ∀ x : ℝ, |x| < ρ → HasSum (fun m : ℕ => (if m = 0 then (0 : ℝ) else 1/((m : ℝ) * α ^ m)+b
  (m-1)/(m : ℝ))*x^m)
   (-Real.log (1-(g (x : ℂ)).re)) := fun x hx => by
  have a1 : |x| < r := lt_trans hx hρr; have hxα : |x| < α := lt_of_lt_of_le hx (min_le_right δ α)
  have i : ∀ t ∈ Set.uIcc (0 : ℝ) x, |t| ≤ |x| := fun t H => by
   rw [Set.mem_uIcc] at H; rw [abs_le]; have az := neg_abs_le x; have aA := le_abs_self x
   rcases H with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> constructor <;> linarith
  have E : HasSum (fun k : ℕ => ∫ t : ℝ in (0 : ℝ)..x,b k*t^k)
   (∫ t : ℝ in (0 : ℝ)..x,(q (t : ℂ)).re) := by
   refine hasSum_integral_of_dominated_convergence
    (fun k _ => M*(|x| / r)^k)
    (fun k => (continuous_const.mul (continuous_pow k)).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun t H => ?_)
    (Eventually.of_forall fun _ _ => (summable_geometric_of_lt_one (by positivity) ((div_lt_one
     D).mpr a1)).mul_left M)
    intervalIntegrable_const
    (Eventually.of_forall fun t H => T t (lt_of_le_of_lt (i t (Set.uIoc_subset_uIcc H)) a1))
   rw [norm_eq_abs,abs_mul,abs_pow]
   calc
    |b k| * |t| ^ k ≤ (M/r^k) * |x| ^ k := mul_le_mul (o k) (pow_le_pow_left₀ (abs_nonneg t) (i t
     (Set.uIoc_subset_uIcc H)) k) (by positivity) (by positivity)
    _ = M*(|x| / r)^k := by rw [div_pow]; ring
  have U : ∀ k : ℕ, ∫ t : ℝ in (0 : ℝ)..x, b k*t^k = (b k/((k+1 : ℕ) : ℝ))*x^(k+1) := fun k => by
   have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun y : ℝ => (b k/((k+1 : ℕ) : ℝ))*y^(k+1)) (b
    k*t^k) t := fun t _ => by
     have h1 := (hasDerivAt_pow (k+1) t).const_mul (b k/((k+1 : ℕ) : ℝ))
     have ak : ((k+1 : ℕ) : ℝ) ≠ 0 := cast_ne_zero.mpr (succ_ne_zero k)
     rw [Nat.add_sub_cancel] at h1; exact h1.congr_deriv (by field_simp [ak])
   rw [integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul (continuous_pow
    k)).intervalIntegrable 0 x)]
   rw [zero_pow (succ_ne_zero k),mul_zero,sub_zero]
  have a9 : ∫ t : ℝ in (0 : ℝ)..x, (q (t : ℂ)).re = -Real.log (1-(g (x : ℂ)).re)+Real.log (1-x / α)
   := by
   let F : ℝ → ℝ := fun t => -Real.log (1-(g (t : ℂ)).re)+Real.log (1-t / α)
   have al : F 0 = 0 := by
    simp only [F,Complex.ofReal_zero,ag,Complex.zero_re,sub_zero,log_one,neg_zero,zero_div,
     add_zero]
   have am : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt F (q (t : ℂ)).re t := fun t H => by
    have htρ : |t| < ρ := lt_of_le_of_lt (i t H) hx
    have htα : |t| < α := lt_of_lt_of_le htρ (min_le_right δ α)
    have an : (t : ℂ) ∈ ball (0 : ℂ) R := by
     rw [mem_ball_zero_iff,Complex.norm_real,norm_eq_abs]; exact lt_trans htρ (lt_trans hρr a3)
    have ao : (t : ℂ) ≠ c := fun h => by
     have : t = α := Complex.ofReal_injective h; linarith [lt_of_abs_lt htα]
    have ap : HasDerivAt (fun y : ℝ => (g (y : ℂ)).re) (deriv g (t : ℂ)).re t := by
     have aq : HasDerivAt (fun y : ℝ => g (y : ℂ)) (deriv g (t : ℂ)) t := by
      have h0 := HasDerivAt.comp (h := fun y : ℝ => (y : ℂ)) t
       hg.differentiableAt.hasDerivAt Complex.ofRealCLM.hasDerivAt
      simpa only [comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using h0
     exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t aq
    have aa : 0 < 1-(g (t : ℂ)).re := sub_pos.mpr (a4 t htρ)
    have h1tα : 0 < 1-t / α := sub_pos.mpr ((div_lt_one hα).mpr (lt_of_abs_lt htα))
    have ab : HasDerivAt (fun y : ℝ => -Real.log (1-(g (y : ℂ)).re))
     ((deriv g (t : ℂ)).re/(1-(g (t : ℂ)).re)) t := by
     exact (((hasDerivAt_const t (1 : ℝ)).sub ap).log aa.ne').neg.congr_deriv
      (by simp only [Pi.sub_apply]; ring)
    have ac : HasDerivAt (fun y : ℝ => Real.log (1-y / α)) (-1/(α - t)) t := by
     have ad : HasDerivAt (fun y : ℝ => 1-y / α) (-(1 / α)) t := by
      exact ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const α)).congr_deriv (by ring)
     convert ad.log h1tα.ne' using 1; have hαt : α - t ≠ 0 := by linarith [lt_of_abs_lt htα]
     field_simp [hα.ne',hαt,h1tα.ne']
    have ae : (q (t : ℂ)).re = (deriv g (t : ℂ)).re/(1-(g (t : ℂ)).re)-1/(α - t) := by
     rw [Z (t : ℂ) an ao,Complex.sub_re]
     have ar : (1-g (t : ℂ)) = ((1-(g (t : ℂ)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [(J t).1]
     have as : deriv g (t : ℂ) = ((deriv g (t : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [(J t).2]
     have au : c-(t : ℂ) = ((α - t : ℝ) : ℂ) := by simp [c]
     rw [ar,as,au,← Complex.ofReal_div,Complex.ofReal_re,show (1 : ℂ)/((α - t : ℝ) : ℂ) = ((1/(α -
      t) : ℝ) : ℂ) by push_cast; rfl]
     simp only [Complex.ofReal_re]
    rw [ae,sub_eq_add_neg,neg_div']; exact ab.add ac
   have P : ContinuousOn (fun t : ℝ => (q (t : ℂ)).re) (Set.uIcc 0 x) :=
    Complex.continuous_re.comp_continuousOn
     (j.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t H => by
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,norm_eq_abs]; exact (i t H).trans a1.le)
   rw [integral_eq_sub_of_hasDerivAt am (P.intervalIntegrable), al, sub_zero]
  have V : HasSum (fun k : ℕ => (b k/((k+1 : ℕ) : ℝ))*x^(k+1))
   (-Real.log (1-(g (x : ℂ)).re)+Real.log (1-x / α)) := by
   rw [← a9]; exact E.congr_fun fun k => (U k).symm
  have G : HasSum (fun k : ℕ => (1/(((k+1 : ℕ) : ℝ) * α ^ (k+1)))*x^(k+1)) (-Real.log (1-x / α)) :=
   by
   have hl := qX (u := x / α)
    (by rwa [abs_div,abs_of_pos hα,div_lt_one hα])
   exact hl.congr_fun fun k => by rw [div_pow]; ring
  have Q := (G.add V).congr_fun fun k => by
   rw [← add_mul]
  rw [show -Real.log (1-x / α)+(-Real.log (1-(g (x : ℂ)).re)+Real.log (1-x / α)) = -Real.log (1-(g
   (x : ℂ)).re) by ring] at Q
  refine ((hasSum_nat_add_iff' 1).mp ?_); simp only [sum_range_one,↓reduceIte,zero_mul,sub_zero]
  refine Q.congr_fun fun k => ?_
  simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel]
 have W := q0j hρ (fun x hx => ⟨-Real.log (1-(g (x : ℂ)).re), (hL x hx).congr_fun (fun m => by
  rw [mul_div_right_comm]), A x hx⟩)
 refine ⟨M*r,mul_pos hM D,fun m hm => ?_⟩
 have B := W m; rw [if_neg (by omega : m ≠ 0)] at B
 have av : (m : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega)
 have aw : ((m-1).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
 have hαm : α ^ m ≠ 0 := pow_ne_zero m hα.ne'
 have af : (m.factorial : ℝ) = (m : ℝ)*((m-1).factorial : ℝ) := by
  exact_mod_cast (mul_factorial_pred (by omega : m ≠ 0)).symm
 have a2 : L m/(((m-1).factorial : ℝ) / α ^ m)-1 = b (m-1) * α ^ m := by
  rw [af] at B; have h1 : L m/((m-1).factorial : ℝ) = 1 / α ^ m+b (m-1) := by
   have := congrArg (fun z : ℝ => (m : ℝ)*z) B; field_simp [av,aw,hαm] at this ⊢; linarith
  rw [div_div_eq_mul_div,mul_comm (L m),mul_div_assoc,h1,mul_add,mul_one_div,div_self hαm,
   add_sub_cancel_left, mul_comm]
 rw [a2,abs_mul,abs_of_pos (pow_pos hα m)]
 calc
  |b (m-1)| * α ^ m ≤ (M/r^(m-1)) * α ^ m := mul_le_mul_of_nonneg_right (o (m-1)) (by positivity)
  _ = M*r*(α / r)^m := by
   have ax : r^m = r*r^(m-1) := by
    conv_lhs => rw [show m = (m-1)+1 by omega,_root_.pow_succ']
   rw [div_pow,ax]; field_simp [D.ne']
private theorem q11 :
 ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 2 ≤ d → |(cs (d + 3) d : ℝ) / (((d + 2).factorial : ℝ) / (4 * (Real.log
  2) ^ (d + 3))) - 1| ≤ K * (3 / 4 : ℝ) ^ (d + 3) := by
 let g : ℂ → ℂ := fun z => Complex.exp z-1; have F := qy.2.1
 have e : 0 < Real.log 2 := by linarith [F.1]
 have hg : Differentiable ℂ g := Complex.differentiable_exp.sub (differentiable_const 1)
 have H : ∀ z : ℂ, deriv g z = Complex.exp z := fun z => by
  simpa only [g,sub_zero] using ((Complex.hasDerivAt_exp z).sub_const 1).deriv
 have J : ∀ z ∈ ball (0 : ℂ) (3/2), g z = 1 → z = ((Real.log 2 : ℝ) : ℂ) := fun z hz M => by
   have V : Complex.exp z = 2 := by dsimp only [g] at M; linear_combination M
   have W : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_exp,exp_log two_pos]; norm_num
   have U : Complex.exp (z-((Real.log 2 : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_sub,V,W,div_self two_ne_zero]
   obtain ⟨k,X⟩ := Complex.exp_eq_one_iff.mp U; have Y : z.im = (k : ℝ)*(2*Real.pi) := by
    have := congrArg Complex.im X
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.mul_im,Complex.intCast_re,
     Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,zero_add, add_zero] at this
    have N : ((2 : ℂ)*(Real.pi : ℂ)).re = 2*Real.pi := by simp
    rw [N] at this; linarith
   have O : |z.im| < 3/2 := lt_of_le_of_lt (Complex.abs_im_le_norm z)
    (by simpa [mem_ball_zero_iff] using hz)
   have af : (2 : ℝ) ≤ Real.pi := two_le_pi; have Z : k = 0 := by
    by_contra a0; have ag : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs a0
    have a1 : (0 : ℝ) < 2*Real.pi := by linarith
    rw [Y,abs_mul,abs_of_pos a1] at O; nlinarith
   rw [Z,Int.cast_zero,zero_mul] at X; exact sub_eq_zero.mp X
 let p : ℕ → ℝ := fun m => (if m = 1 then (1/4 : ℝ) else 0)-(1/2)*(if 1 ≤ m then (1 : ℝ) else 0) -
  (1/2)*(if 1 ≤ m then (m : ℝ)*((2*stirlingSecond (m-1) 2 : ℕ) : ℝ) else 0) + (1/2)*(if 2 ≤ m then
  ((m*(m-1) : ℕ) : ℝ) * ((1*stirlingSecond (m-2) 1 : ℕ) : ℝ) else 0) - (if m = 3 then (1 : ℝ) else
  0)
 let L' : ℕ → ℝ := fun m => 4*((if 5 ≤ m then (cs m (m-3) : ℝ) else 0)-p m)
 have i : ∀ x : ℝ, |x| < Real.log 2 → HasSum (fun m : ℕ => L' m*x^m/(m.factorial : ℝ))
   (-Real.log (1-(g (x : ℂ)).re)) := fun x G => by
  let u : ℝ := exp x-1
  have U : HasSum (fun m : ℕ => (if m = 1 then (1/4 : ℝ) else 0)*x^m / (m.factorial : ℝ)) (x/4) :=
   by
   convert hasSum_single (α := ℝ) 1
    (f := fun m : ℕ => (if m = 1 then (1/4 : ℝ) else 0)*x^m/(m.factorial : ℝ))
    (fun m hm => by simp [if_neg hm]) using 1; norm_num; ring
  have h5 : HasSum (fun m : ℕ => (-(if m = 3 then (1 : ℝ) else 0))*x^m / (m.factorial : ℝ))
   (-(x^3/6)) := by
   convert hasSum_single (α := ℝ) 3
    (f := fun m : ℕ => (-(if m = 3 then (1 : ℝ) else 0))*x^m/(m.factorial : ℝ))
    (fun m hm => by simp [if_neg hm]) using 1; norm_num [factorial]; ring
  have o : HasSum (fun m : ℕ => p m*x^m/(m.factorial : ℝ))
   (x/4-u/2-(x/2)*u^2+(x^2/2)*u-x^3/6) := by
   convert (((U.add ((q0S x).mul_left (-(1/2)))).add ((qk 1 2 x).mul_left (-(1/2)))).add ((qk 2 1
    x).mul_left (1/2))).add h5 using 1
   · ext m; change p m*x^m/(m.factorial : ℝ) = _+_+_+_+_
     have a2 : m.descFactorial 2 = m*(m-1) := by
      simp only [descFactorial_succ,descFactorial_zero,Nat.sub_zero,mul_one,mul_comm]
     have a3 : m.descFactorial 1 = m := descFactorial_one m
     have a4 : factorial 1 = 1 := rfl; have a5 : factorial 2 = 2 := rfl
     dsimp only [p]; rw [a3,a2,a4,a5]; rcases m with _ | _ | m''
     · simp
     · norm_num [stirlingSecond]; ring
     · simp only [show 1 ≤ m''+2 by omega,show 2 ≤ m''+2 by omega,↓reduceIte]; push_cast; ring
   · dsimp only [u]; ring
  have hs := ((q0C G).sub o).mul_left 4; have P : 1-(g (x : ℂ)).re = 2-exp x := by
   simp only [g,Complex.sub_re,← Complex.ofReal_exp,Complex.ofReal_re,Complex.one_re]; ring
  rw [show 4*(simplicialCorankThreeEGF x - (x/4-u/2-(x/2)*u^2+(x^2/2)*u-x^3/6)) = -Real.log (1-(g (x
   : ℂ)).re) by
   rw [P]; unfold simplicialCorankThreeEGF; dsimp only [u]; ring] at hs
  exact hs.congr_fun fun m => by dsimp only [L']; ring
 obtain ⟨K₀,hK₀,y⟩ := q0W (g := g) (L := L')
  (α := Real.log 2) (r := 1) (R := 3/2) (δ := Real.log 2)
  hg (by simp [g])
  (by dsimp only [g]; rw [← Complex.ofReal_exp,exp_log two_pos]; norm_num)
  (by rw [H,← Complex.ofReal_exp,exp_log two_pos]; norm_num)
  e (by linarith [F.2]) (by norm_num) e
  (fun x => by simp [g,H,← Complex.ofReal_exp])
  J
  (fun x G => by
   rw [min_self] at G
   simp only [g,Complex.sub_re,← Complex.ofReal_exp,Complex.ofReal_re,Complex.one_re]
   have : exp x < 2 := by
    calc
     exp x ≤ exp |x| := exp_le_exp.mpr (le_abs_self x)
     _ < exp (Real.log 2) := exp_lt_exp.mpr G
     _ = 2 := exp_log two_pos
   linarith)
  (fun x G => by rw [min_self] at G; exact i x G)
 obtain ⟨C₁,hC₁,hC₁b⟩ := q0D 2
  (a := 2*Real.log 2) (q := 3/4) (by positivity) (by norm_num)
 refine ⟨K₀ + 16*C₁,by positivity,fun d hd => ?_⟩
 set n := d+3; have a6 : 5 ≤ n := by omega
 have j := y n (by omega); have A : 4*(cs n d : ℝ) = L' n+4*p n := by
  dsimp only [L']; rw [if_pos a6,show n-3 = d by omega]; ring
 have B : (2*stirlingSecond (n-1) 2 : ℝ) ≤ (2 : ℝ)^n := by
  have h := qC (n-1) 2; have a7 : (qj (n-1) 0 2).card ≤ 2^(n-1) := by
   exact (card_le_univ _).trans_eq (by simp)
  have hr : ((2*stirlingSecond (n-1) 2 : ℕ) : ℝ) ≤ (2 : ℝ)^(n-1) := by
   have a8 : 2*stirlingSecond (n-1) 2 = factorial 2*stirlingSecond (n-1) 2 := rfl
   rw [a8,← h]; exact_mod_cast a7
  calc
   (2*stirlingSecond (n-1) 2 : ℝ) ≤ (2 : ℝ)^(n-1) := by exact_mod_cast hr
   _ ≤ (2 : ℝ)^n := pow_le_pow_right₀ (by norm_num) (by omega)
 have a9 : |4*p n| ≤ 16*(n : ℝ)^2*(2 : ℝ)^n := by
  dsimp only [p]
  simp only [show n ≠ 1 by omega,show 1 ≤ n by omega,show 2 ≤ n by omega,
   show n ≠ 3 by omega, ↓reduceIte, qA (by omega : 1 ≤ n-2)]
  have ah : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have Q : (1 : ℝ) ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  have aa : ((n*(n-1) : ℕ) : ℝ) ≤ (n : ℝ)^2 := by
   have : n*(n-1) ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left n (sub_le n 1)
   exact_mod_cast this
  have D : (0 : ℝ) ≤ ((2*stirlingSecond (n-1) 2 : ℕ) : ℝ) := cast_nonneg _
  have S : ((2*stirlingSecond (n-1) 2 : ℕ) : ℝ) ≤ (2 : ℝ)^n := by
   push_cast; exact B
  have T : (1 : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  have ai : (1 : ℝ) ≤ (n : ℝ)^2*(2 : ℝ)^n := one_le_mul_of_one_le_of_one_le T Q
  have aj : (n : ℝ)*((2*stirlingSecond (n-1) 2 : ℕ) : ℝ) ≤ (n : ℝ)^2*(2 : ℝ)^n := mul_le_mul (by
   nlinarith) S D (by positivity)
  have ak : ((n*(n-1) : ℕ) : ℝ) ≤ (n : ℝ)^2*(2 : ℝ)^n := aa.trans (le_mul_of_one_le_right (sq_nonneg
   _) Q)
  have ae : (0 : ℝ) ≤ (n : ℝ)*((2*stirlingSecond (n-1) 2 : ℕ) : ℝ) := by positivity
  simp only [mul_one,Nat.cast_one] at *
  rw [abs_le]; constructor <;> linarith
 have hA : 0 < ((n-1).factorial : ℝ)/(Real.log 2)^n := by positivity
 have E : (cs n d : ℝ)/(((d+2).factorial : ℝ)/(4*(Real.log 2)^n))-1 = (L' n/(((n-1).factorial :
  ℝ)/(Real.log 2)^n)-1) + (4*p n)*(Real.log 2)^n/((n-1).factorial : ℝ) := by
  have ab : ((n-1).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
  have ac : (Real.log 2)^n ≠ 0 := pow_ne_zero n e.ne'
  have ad : ((d+2).factorial : ℝ) = ((n-1).factorial : ℝ) := by
   rw [show d+2 = n-1 by omega]
  rw [ad]; field_simp [ab,ac]; linear_combination (Real.log 2)^n*A
 rw [E]; have U : |L' n/(((n-1).factorial : ℝ)/(Real.log 2)^n)-1| ≤ K₀ * (3/4 : ℝ)^n := by
  rw [div_one] at j
  exact j.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e.le (by linarith [F.2]) n) hK₀.le)
 have h2 : |(4*p n)*(Real.log 2)^n/((n-1).factorial : ℝ)| ≤ 16*C₁ * (3/4 : ℝ)^n := by
  rw [abs_div,abs_mul,abs_of_pos (pow_pos e n),abs_of_nonneg (show (0 : ℝ) ≤ ((n-1).factorial : ℝ)
   from cast_nonneg _)]
  calc
   |4*p n| * (Real.log 2)^n/((n-1).factorial : ℝ)
    ≤ (16*(n : ℝ)^2*(2 : ℝ)^n)*(Real.log 2)^n/((n-1).factorial : ℝ) := by
     gcongr
   _ = 16*((n : ℝ)^2*(2*Real.log 2)^n/((n-1).factorial : ℝ)) := by
    rw [mul_pow]; ring
   _ ≤ 16*(C₁ * (3/4 : ℝ)^n) :=
    mul_le_mul_of_nonneg_left (hC₁b n (by omega)) (by norm_num)
   _ = 16*C₁ * (3/4 : ℝ)^n := by ring
 exact (abs_add_le _ _).trans (by linarith)
private theorem q1T (j k : ℕ) (i : 1 ≤ k) :
 ((k.factorial * stirlingSecond j k : ℕ) : ℝ) ≤ (k : ℝ) ^ j := by
 have e : (qj j 0 k).card ≤ k^j := by
  exact (card_le_univ _).trans_eq (by simp)
 rw [← qC j k]; have _ := i; exact_mod_cast e
private theorem q1U {m P N : ℕ} (J : 5 ≤ m)
 (K : P = m.choose 2 * (1 + 9 * stirlingSecond (m - 2) 2 + 6 * stirlingSecond (m - 2) 3))
 (M : N = 2 ^ (m - 2) + 3 * stirlingSecond m 3 + m * (stirlingSecond (m - 1) 2 + 12 * stirlingSecond
  (m - 1) 3 + 36 * stirlingSecond (m - 1) 4 + 60 * stirlingSecond (m - 1) 5) + 6 * m.choose 3) :
 |(4 : ℝ) * ((P : ℝ) - (N : ℝ))| ≤ 1600 * (m : ℝ) ^ 3 * (5 : ℝ) ^ m := by
 have o : (1 : ℝ) ≤ (5 : ℝ)^m := one_le_pow₀ (by norm_num)
 have i : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
 have O : (m : ℝ) ≤ (m : ℝ)^3 := by nlinarith [sq_nonneg ((m : ℝ)-1)]
 have e : ∀ j k, j ≤ m → 1 ≤ k → k ≤ 5 → (k.factorial : ℝ)*(stirlingSecond j k : ℝ) ≤ (5 : ℝ)^m :=
  fun j k Q p y => ((show _ = ((k.factorial*stirlingSecond j k : ℕ) : ℝ) by push_cast; rfl).trans_le
  (q1T j k p)).trans
   ((pow_le_pow_left₀ (cast_nonneg k) (by exact_mod_cast y) j).trans (pow_le_pow_right₀ (by
    norm_num) Q))
 have V : (P : ℝ) ≤ 10*(m : ℝ)^3*(5 : ℝ)^m := by
  have A : (m.choose 2 : ℝ) ≤ (m : ℝ)^2 := by
   exact_mod_cast (show m.choose 2 ≤ m^2 by
    rw [Nat.choose_two_right,sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left m (sub_le m 1)))
  have := e (m-2) 2 (by omega) (by norm_num) (by norm_num)
  have := e (m-2) 3 (by omega) (by norm_num) (by norm_num)
  simp only [factorial] at *; rw [K]; push_cast at *
  exact (mul_le_mul A (show _ ≤ 10*(5 : ℝ)^m by linarith) (by positivity) (by positivity)).trans
   ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ i (by omega : 2 ≤ 3)) (by positivity)).trans_eq
   (by ring))
 have W : (N : ℝ) ≤ 20*(m : ℝ)^3*(5 : ℝ)^m := by
  have S : (2 : ℝ)^(m-2) ≤ (5 : ℝ)^m := (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 5)
   _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have T : 6*(m.choose 3 : ℝ) ≤ (m : ℝ)^3*(5 : ℝ)^m := by
   have B := Nat.descFactorial_eq_factorial_mul_choose m 3
   simp only [descFactorial_succ,descFactorial_zero,Nat.sub_zero,show factorial 3 = 6 from rfl] at B
   exact (show 6*(m.choose 3 : ℝ) ≤ (m : ℝ)^3 by
    exact_mod_cast (show 6*m.choose 3 ≤ m^3 by
     rw [← B,mul_one,show m^3 = m*(m*m) by ring]
     exact Nat.mul_le_mul (sub_le m 2) (Nat.mul_le_mul (sub_le m 1) le_rfl))).trans
    (le_mul_of_one_le_right (by positivity) o)
  have D := e m 3 le_rfl (by norm_num) (by norm_num)
  have E := e (m-1) 2 (by omega) (by norm_num) (by norm_num)
  have F := e (m-1) 3 (by omega) (by norm_num) (by norm_num)
  have G := e (m-1) 4 (by omega) (by norm_num) (by norm_num)
  have H := e (m-1) 5 (by omega) (by norm_num) (by norm_num)
  simp only [factorial] at D E F G H; push_cast at D E F G H
  have U : (m : ℝ)*((stirlingSecond (m-1) 2 : ℝ)+12*(stirlingSecond (m-1) 3 : ℝ) +
   36*(stirlingSecond (m-1) 4 : ℝ)+60*(stirlingSecond (m-1) 5 : ℝ)) ≤ 5*(m : ℝ)^3*(5 : ℝ)^m :=
   (mul_le_mul_of_nonneg_left (show _ ≤ 5*(5 : ℝ)^m by linarith) (by positivity)).trans
    (by nlinarith)
  have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (5 : ℝ)^m) (one_le_pow₀ i (n := 3))
  rw [M]; push_cast; linarith
 have : (0 : ℝ) ≤ P := cast_nonneg P; have : (0 : ℝ) ≤ N := cast_nonneg N
 rw [abs_le]; constructor <;> linarith
private theorem q07 :
 ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 2 ≤ d → |(cApexFree (d + 3) d : ℝ) / (((d + 2).factorial : ℝ) / (4 *
  galeSingularity ^ (d + 3))) - 1| ≤ K * (9 / 10 : ℝ) ^ (d + 3) := by
 obtain ⟨U,D,_,_,_⟩ := qU; obtain ⟨⟨hulo,huhi⟩,_,⟨hxlo,hxhi⟩,_,_⟩ := qy
 have E : 0 < galeSingularity := by linarith
 have e : exp galeSingularity = 1+invTribonacci := exp_log (by linarith)
 let g : ℂ → ℂ := fun z => let u : ℂ := Complex.exp z-1; u+u^2+u^3
 let dg : ℂ → ℂ := fun z => let u : ℂ := Complex.exp z-1; Complex.exp z*(1+2*u+3*u^2)
 have a1 : ∀ z : ℂ, HasDerivAt g (dg z) z := fun z => by
  let hu : HasDerivAt (fun w : ℂ => Complex.exp w-1) (Complex.exp z) z := (Complex.hasDerivAt_exp
   z).sub_const 1
  have h2 : HasDerivAt (fun w : ℂ => (Complex.exp w-1)^2)
   (2*(Complex.exp z-1)^1*Complex.exp z) z := hu.pow 2
  have h3 : HasDerivAt (fun w : ℂ => (Complex.exp w-1)^3)
   (3*(Complex.exp z-1)^2*Complex.exp z) z := hu.pow 3
  exact ((hu.add h2).add h3).congr_deriv (by dsimp only [dg]; ring)
 have hg : Differentiable ℂ g := fun z => (a1 z).differentiableAt
 have A : ∀ z : ℂ, deriv g z = dg z := fun z => (a1 z).deriv
 have hgα : g (galeSingularity : ℂ) = 1 := by
  dsimp only [g]; rw [← Complex.ofReal_exp,e]
  have : ((1+invTribonacci : ℝ) : ℂ)-1 = (invTribonacci : ℂ) := by push_cast; ring
  rw [this]; exact_mod_cast D
 have hdα : deriv g (galeSingularity : ℂ) ≠ 0 := by
  rw [A]; dsimp only [dg]; rw [← Complex.ofReal_exp,e]
  have a2 : (0 : ℝ) < (1+invTribonacci)*(1+2*invTribonacci+3*invTribonacci^2) := by positivity
  have ah : (((1+invTribonacci : ℝ) : ℂ)) * (1+2*(((1+invTribonacci : ℝ) : ℂ)-1) +
   3*(((1+invTribonacci : ℝ) : ℂ)-1)^2) = (((1+invTribonacci)*(1+2*invTribonacci+3*invTribonacci^2)
   : ℝ) : ℂ) := by
   push_cast; ring
  rw [ah]; exact Complex.ofReal_ne_zero.mpr a2.ne'
 have a3 : ∀ z ∈ ball (0 : ℂ) (11/20), g z = 1 → z = (galeSingularity : ℂ) := fun z hz ai => by
   have V : ‖z‖ < 11/20 := by simpa [mem_ball_zero_iff] using hz
   set u : ℂ := Complex.exp z-1
   have a4 : (u-(invTribonacci : ℂ)) * ((u+((1+invTribonacci : ℝ) : ℂ)/2)^2 +
    (((3+2*invTribonacci+3*invTribonacci^2)/4 : ℝ) : ℂ)) = 0 := by
    have aj : (invTribonacci : ℂ)+(invTribonacci : ℂ)^2+(invTribonacci : ℂ)^3 = 1 := by
     exact_mod_cast D
    have ak : u+u^2+u^3 = 1 := ai; push_cast; linear_combination ak-aj
   have F : exp z.re < 9/5 := by
    have al : z.re ≤ 11/20 := (le_abs_self _).trans
     ((Complex.abs_re_le_norm z).trans V.le)
    have a5 := exp_bound (x := 11/20) (by norm_num) (n := 4) (by norm_num)
    simp only [sum_range_succ,sum_range_zero,factorial] at a5; have am : exp (11/20) < 9/5 := by
     have U := (abs_le.mp a5).2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 11/20)] at U
     norm_num at U; linarith
    exact lt_of_le_of_lt (exp_le_exp.mpr al) am
   have a6 : |u.im| < 1 := by
    have H : u.im = exp z.re*sin z.im := by
     simp [u,Complex.exp_im]
    have B : |sin z.im| ≤ |z.im| := by
     let f : ℝ → ℂ := fun t => Complex.exp ((t : ℂ)*Complex.I)
     let f' : ℝ → ℂ := fun t => Complex.exp ((t : ℂ)*Complex.I)*Complex.I
     have hd : ∀ t ∈ Set.uIcc (0 : ℝ) z.im, HasDerivAt f (f' t) t := fun t _ => by
      have a7 : HasDerivAt (fun y : ℝ => (y : ℂ)*Complex.I) Complex.I t := by
       simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
        Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
      exact HasDerivAt.comp t (Complex.hasDerivAt_exp _) a7
     have an : Continuous f' := (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul
      continuous_const)).mul continuous_const
     have hi := integral_eq_sub_of_hasDerivAt hd
      (an.intervalIntegrable 0 z.im)
     have ao : f 0 = 1 := by simp [f]
     have hb := norm_integral_le_of_norm_le_const (a := 0) (b := z.im)
      (C := 1) (f := f') fun t _ => by
       simp only [f',norm_mul,Complex.norm_I,mul_one,Complex.norm_exp_ofReal_mul_I, le_rfl]
     rw [hi,ao,sub_zero,one_mul] at hb; have W : (f z.im-1).im = sin z.im := by
      simp [f,Complex.exp_mul_I,← Complex.ofReal_sin]
     exact (W ▸ Complex.abs_im_le_norm (f z.im-1)).trans hb
    have a8 : |sin z.im| ≤ 11/20 := B.trans ((Complex.abs_im_le_norm z).trans V.le)
    rw [H,abs_mul,abs_of_pos (exp_pos z.re)]
    calc
     exp z.re * |sin z.im| ≤ (9/5)*(11/20) := mul_le_mul F.le a8 (abs_nonneg _) (by norm_num)
     _ < 1 := by norm_num
   have X : (u+((1+invTribonacci : ℝ) : ℂ)/2)^2 + (((3+2*invTribonacci+3*invTribonacci^2)/4 : ℝ) :
    ℂ) ≠ 0 := fun h0 => by
    set w : ℂ := u+((1+invTribonacci : ℝ) : ℂ)/2; have a9 : w.im = u.im := by simp [w]
    have Q := congrArg Complex.re h0
    simp only [sq,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.zero_re] at Q
    rw [a9] at Q; have aA : 0 ≤ w.re*w.re := mul_self_nonneg _
    have aB : u.im*u.im < 1 := by nlinarith [abs_lt.mp a6]
    have aC : (1 : ℝ) < (3+2*invTribonacci+3*invTribonacci^2)/4 := by nlinarith
    linarith
   have G : u = (invTribonacci : ℂ) := sub_eq_zero.mp ((_root_.mul_eq_zero.mp a4).resolve_right X)
   have ap : Complex.exp z = Complex.exp (galeSingularity : ℂ) := by
    rw [← Complex.ofReal_exp,e]; dsimp only [u] at G; push_cast; linear_combination G
   have h1 : Complex.exp (z-(galeSingularity : ℂ)) = 1 := by
    rw [Complex.exp_sub,ap,div_self (Complex.exp_ne_zero _)]
   obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h1; have aq : z.im = (k : ℝ)*(2*Real.pi) := by
    have := congrArg Complex.im hk
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.mul_im,Complex.intCast_re,
     Complex.intCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,zero_add, add_zero] at this
    have aa : ((2 : ℂ)*(Real.pi : ℂ)).re = 2*Real.pi := by simp
    rw [aa] at this; linarith
   have ab : |z.im| < 11/20 := lt_of_le_of_lt (Complex.abs_im_le_norm z) V
   have aD : (2 : ℝ) ≤ Real.pi := two_le_pi; have ar : k = 0 := by
    by_contra as; have aE : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs as
    have au : (0 : ℝ) < 2*Real.pi := by linarith
    rw [aq,abs_mul,abs_of_pos au] at ab; nlinarith
   rw [ar,Int.cast_zero,zero_mul] at hk; exact sub_eq_zero.mp hk
 let L₂ : ℕ → ℝ := fun m => if 1 ≤ m then ((∑ k ∈ Icc 1 m,tribonacciBlockCoeff k m/k : ℕ) : ℝ) else
  0
 have o : ∀ x : ℝ, (g (x : ℂ)).re = (exp x-1)+(exp x-1)^2+(exp x-1)^3 := fun x => by
  have : g (x : ℂ) = (((exp x-1)+(exp x-1)^2 + (exp x-1)^3 : ℝ) : ℂ) := by
   dsimp only [g]; rw [← Complex.ofReal_exp]; push_cast; ring
  rw [this,Complex.ofReal_re]
 obtain ⟨K₀,hK₀,J⟩ := q0W (g := g) (L := L₂)
  (α := galeSingularity) (r := 1/2) (R := 11/20) (δ := galeSingularity)
  hg (by simp [g]) hgα hdα E (by linarith) (by norm_num) E
  (fun x => by
   have h1 : g (x : ℂ) = (((exp x-1)+(exp x-1)^2 + (exp x-1)^3 : ℝ) : ℂ) := by
    dsimp only [g]; rw [← Complex.ofReal_exp]; push_cast; ring
   have h2 : deriv g (x : ℂ) = ((exp x*(1+2*(exp x-1) + 3*(exp x-1)^2) : ℝ) : ℂ) := by
    rw [A]; dsimp only [dg]; rw [← Complex.ofReal_exp]; push_cast; ring
   rw [h1,h2]; exact ⟨Complex.ofReal_im _,Complex.ofReal_im _⟩)
  a3
  (fun x T => by
   rw [min_self] at T; rw [o]; have aF : exp x-1 < invTribonacci := by
    have : exp x < 1+invTribonacci := by
     rw [← e]; exact lt_of_le_of_lt (exp_le_exp.mpr (le_abs_self x)) (exp_lt_exp.mpr T)
    linarith
   have ag : (-1 : ℝ) < exp x-1 := by linarith [exp_pos x]
   set M : ℝ := exp x-1
   have Y : 1-(M+M^2+M^3) = (invTribonacci-M) * ((1/2)*(M+1)^2+(1/2)*(invTribonacci+1)^2 +
    (1/2)*(M+invTribonacci)^2) := by linear_combination D.symm
   have : 0 < 1-(M+M^2+M^3) := by rw [Y]; positivity
   linarith)
  (fun x T => by
   rw [min_self] at T
   have hs : HasSum (fun m : ℕ => L₂ m*x^m/(m.factorial : ℝ))
    (4*(-(1/4)*Real.log (1-(exp x-1)-(exp x-1)^2 - (exp x-1)^3))) :=
    ((q0F T).mul_left 4).congr_fun fun m => by
     dsimp only [L₂]; split_ifs <;> ring
   rw [o]
   rwa [show 4*(-(1/4)*Real.log (1-(exp x-1)-(exp x-1)^2 - (exp x-1)^3)) = -Real.log (1-((exp
    x-1)+(exp x-1)^2 + (exp x-1)^3)) by
    rw [show 1-(exp x-1)-(exp x-1)^2-(exp x-1)^3 = 1-((exp x-1)+(exp x-1)^2+(exp x-1)^3) by ring]
    ring] at hs)
 obtain ⟨C₂,hC₂,hC₂b⟩ := q0D 3
  (a := 5*galeSingularity) (q := 9/10) (by positivity) (by norm_num)
 refine ⟨K₀ + 1600*C₂,by positivity,fun d hd => ?_⟩
 set m := d+3; have Z : 5 ≤ m := by omega
 have a0 := J m (by omega); have N : cApexFree m d = apexFreeCorankThreeFormula m := by
  simpa only [show m-3 = d by omega] using qp Z
 set S : ℕ := ∑ k ∈ Icc 1 m, tribonacciBlockCoeff k m/k
 set i : ℕ := m.choose 2*(1+9*stirlingSecond (m-2) 2+6*stirlingSecond (m-2) 3)
 set j : ℕ := 2^(m-2)+3*stirlingSecond m 3 + m*(stirlingSecond (m-1) 2+12*stirlingSecond (m-1) 3 +
  36*stirlingSecond (m-1) 4+60*stirlingSecond (m-1) 5)+6*m.choose 3
 have ac : 4*(cApexFree m d : ℝ) = L₂ m+4*((i : ℝ)-(j : ℝ)) := by
  have _ := N
  have h1 : ∀ x : ℝ, HasSum (fun k : ℕ => (if k = 1 then (1/4 : ℝ) else 0)*x^k / (k.factorial : ℝ))
   (x/4) := fun x => by
   convert hasSum_single (α := ℝ) 1
    (f := fun k : ℕ => (if k = 1 then (1/4 : ℝ) else 0)*x^k/(k.factorial : ℝ))
    (fun k hk => by simp [if_neg hk]) using 1; norm_num; ring
  have av := q0j E (fun x T => ⟨apexFreeCorankThreeEGF x, (qZ T).congr_fun (fun k =>
   (mul_div_right_comm _ _ _).symm), q1Z (q0F T) (h1 x) (q0p x)⟩) m
  have O : (m.factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero m)
  have p := congrArg (fun z : ℝ => z*(m.factorial : ℝ)) av; dsimp only [L₂] at p ⊢
  rw [div_mul_cancel₀ _ O,div_mul_cancel₀ _ O,if_pos Z,if_pos (by omega : 1 ≤ m),if_neg (by
   omega : m ≠ 1), if_neg (by omega : m ≠ 3), if_neg (by omega : m ≠ 4)] at p
  rw [if_pos (by omega : 1 ≤ m)]
  have ad : ((m.choose 2 : ℕ) : ℝ) = ((m.descFactorial 2 : ℕ) : ℝ)/2 := by
   have h2 := Nat.descFactorial_eq_factorial_mul_choose m 2
   have aG : ((m.descFactorial 2 : ℕ) : ℝ) = 2*((m.choose 2 : ℕ) : ℝ) := by
    exact_mod_cast h2
   linarith
  have ae : (6 : ℝ)*((m.choose 3 : ℕ) : ℝ) = ((m.descFactorial 3 : ℕ) : ℝ) := by
   exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m 3).symm
  have aw : ((2^(m-2) : ℕ) : ℝ) = ((stirlingSecond m 2 : ℝ)+1)/2 := by
   rw [q1c (by omega : 1 ≤ m),Nat.cast_sub Nat.one_le_two_pow,Nat.cast_pow,cast_ofNat, show m-1 =
    (m-2)+1 by omega, pow_succ]; push_cast; ring
  have ax : m.descFactorial 1 = m := descFactorial_one m
  simp only [show m-3 = d by omega,ax,
   qA (by omega : 1 ≤ m), qA (by omega : 1 ≤ m-2),
   qA (by omega : 1 ≤ d)] at p
  change 4*(cApexFree m d : ℝ) = (S : ℝ)+4*((i : ℝ)-(j : ℝ)); dsimp only [S,i,j] at p ⊢
  push_cast at p ⊢; rw [ad,ae,show (2 : ℝ)^(m-2) = ((2^(m-2) : ℕ) : ℝ) by push_cast; rfl,aw];
   linarith
 have af : |4*((i : ℝ)-(j : ℝ))| ≤ 1600*(m : ℝ)^3*(5 : ℝ)^m := q1U Z rfl rfl
 have P : (cApexFree m d : ℝ)/(((d+2).factorial : ℝ)/(4*galeSingularity^m))-1 = (L₂
  m/(((m-1).factorial : ℝ)/galeSingularity^m)-1) + (4*((i : ℝ)-(j :
  ℝ)))*galeSingularity^m/((m-1).factorial : ℝ) := by
  have O : ((m-1).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
  have ay : galeSingularity^m ≠ 0 := pow_ne_zero m E.ne'
  have az : ((d+2).factorial : ℝ) = ((m-1).factorial : ℝ) := by
   rw [show d+2 = m-1 by omega]
  rw [az]; field_simp [O,ay]; linear_combination galeSingularity^m*ac
 rw [P]
 have h1 : |L₂ m/(((m-1).factorial : ℝ)/galeSingularity^m)-1| ≤ K₀ * (9/10 : ℝ)^m := a0.trans
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m) hK₀.le)
 have h2 : |(4*((i : ℝ)-(j : ℝ)))*galeSingularity^m/((m-1).factorial : ℝ)| ≤ 1600*C₂ * (9/10 : ℝ)^m
  := by
  rw [abs_div,abs_mul,abs_of_pos (pow_pos E m),abs_of_nonneg (show (0 : ℝ) ≤ ((m-1).factorial : ℝ)
   from cast_nonneg _)]
  calc
   |4*((i : ℝ)-(j : ℝ))| * galeSingularity^m/((m-1).factorial : ℝ)
    ≤ (1600*(m : ℝ)^3*(5 : ℝ)^m)*galeSingularity^m/((m-1).factorial : ℝ) := by
     gcongr
   _ = 1600*((m : ℝ)^3*(5*galeSingularity)^m/((m-1).factorial : ℝ)) := by
    rw [mul_pow]; ring
   _ ≤ 1600*(C₂ * (9/10 : ℝ)^m) :=
    mul_le_mul_of_nonneg_left (hC₂b m (by omega)) (by norm_num)
   _ = 1600*C₂ * (9/10 : ℝ)^m := by ring
 exact (abs_add_le _ _).trans (by linarith)
private theorem q20 (a : ℝ) :
 HasSum (fun z : ℕ => (z : ℝ) * a ^ z / (z.factorial : ℝ)) (a * exp a) := by
 have i := ((qV a).mul_left a).congr_fun fun k => by
  have j : ((k+1).factorial : ℝ) = ((k+1 : ℕ) : ℝ)*(k.factorial : ℝ) := by
   exact_mod_cast factorial_succ k
  have e : ((k+1 : ℕ) : ℝ) ≠ 0 := cast_ne_zero.mpr (succ_ne_zero k)
  rw [show a*(a^k/(k.factorial : ℝ)) = ((k+1 : ℕ) : ℝ)*a^(k+1)/((k+1).factorial : ℝ) by
   rw [j,_root_.pow_succ']; field_simp [e]]
 rw [← hasSum_nat_add_iff' 1]
 simpa only [sum_range_one,Nat.cast_zero,zero_mul,zero_div,sub_zero] using i
private theorem q0y (p : ℕ) {a : ℝ} (i : 0 < a) :
 Summable (fun z : ℕ => (z : ℝ) ^ p * a ^ z / (z.factorial : ℝ)) := by
 refine Summable.of_nonneg_of_le (fun z => by positivity)
  (fun z => ?_) ((Real.summable_pow_div_factorial (exp 1*a)).mul_left (p.factorial : ℝ))
 have e : (z : ℝ)^p ≤ (p.factorial : ℝ)*(exp 1)^z := by
  rw [← exp_nat_mul,mul_one]; have h := Real.pow_div_factorial_le_exp (z : ℝ) (cast_nonneg z) p
  rwa [div_le_iff₀ (cast_pos.mpr (factorial_pos p)),mul_comm] at h
 calc
  (z : ℝ)^p*a^z/(z.factorial : ℝ)
   ≤ ((p.factorial : ℝ)*(exp 1)^z)*a^z/(z.factorial : ℝ) := by gcongr
  _ = (p.factorial : ℝ)*((exp 1*a)^z/(z.factorial : ℝ)) := by rw [mul_pow]; ring
private theorem q1k (p : ℕ) {a : ℝ} (A : 0 < a) {n K0 : ℕ}
 (H : 1 ≤ n) (J : n ≤ 2 * K0) :
 (∑' j : ℕ, ((j + K0 : ℕ) : ℝ) ^ p * (a ^ (j + K0) / ((j + K0).factorial : ℝ))) ≤ (4 / (n : ℝ) ^ 2)
  * (∑' z : ℕ, (z : ℝ) ^ (p + 2) * a ^ z / (z.factorial : ℝ)) := by
 have o : (0 : ℝ) < (n : ℝ) := cast_pos.mpr (by omega)
 have y : Summable (fun z : ℕ => (z : ℝ)^p*(a^z/(z.factorial : ℝ))) := (q0y p A).congr fun z => by
  ring
 have e : Summable (fun z : ℕ => (z : ℝ)^(p+2)*a^z/(z.factorial : ℝ)) := q0y (p+2) A
 have i : Summable (fun j : ℕ => ((j+K0 : ℕ) : ℝ)^(p+2)*a^(j+K0)/((j+K0).factorial : ℝ)) :=
  (summable_nat_add_iff K0).mpr e
 have B : (∑' j : ℕ,((j+K0 : ℕ) : ℝ)^p*(a^(j+K0)/((j+K0).factorial : ℝ))) ≤ (4/(n : ℝ)^2) * ∑' j :
  ℕ, ((j+K0 : ℕ) : ℝ)^(p+2)*a^(j+K0)/((j+K0).factorial : ℝ) := by
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j => ?_)
   ((summable_nat_add_iff K0).mpr y) (i.mul_left _)
  have D : (n : ℝ) ≤ 2*((j+K0 : ℕ) : ℝ) := by
   exact_mod_cast (show n ≤ 2*(j+K0) by omega)
  have E : (1 : ℝ) ≤ (4/(n : ℝ)^2)*((j+K0 : ℕ) : ℝ)^2 := by
   rw [div_mul_eq_mul_div,one_le_div (sq_pos_of_pos o)]; nlinarith
  calc
   ((j+K0 : ℕ) : ℝ)^p*(a^(j+K0)/((j+K0).factorial : ℝ))
    ≤ ((4/(n : ℝ)^2)*((j+K0 : ℕ) : ℝ)^2) *
     (((j+K0 : ℕ) : ℝ)^p*(a^(j+K0)/((j+K0).factorial : ℝ))) :=
     le_mul_of_one_le_left (by positivity) E
   _ = (4/(n : ℝ)^2)*(((j+K0 : ℕ) : ℝ)^(p+2)*a^(j+K0) /
    ((j+K0).factorial : ℝ)) := by rw [pow_add]; ring
 have F : (∑' j : ℕ,((j+K0 : ℕ) : ℝ)^(p+2)*a^(j+K0) / ((j+K0).factorial : ℝ)) ≤ ∑' z : ℕ, (z :
  ℝ)^(p+2)*a^z/(z.factorial : ℝ) := by
  have h := ((hasSum_nat_add_iff' K0).mpr e.hasSum).tsum_eq
  have G : 0 ≤ ∑ k ∈ range K0, (k : ℝ)^(p+2)*a^k/(k.factorial : ℝ) := sum_nonneg fun k _ => by
   positivity
  linarith
 exact B.trans (mul_le_mul_of_nonneg_left F (by positivity))
private theorem q0l :
 ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 2 ≤ d → |(c (d + 3) d : ℝ) / (((1 + invTribonacci) / 4) * ((d +
  2).factorial : ℝ) / galeSingularity ^ (d + 3)) - (1 + galeSingularity / ((d : ℝ) + 3))| ≤ K / ((d
  : ℝ) + 3) ^ 2 := by
 obtain ⟨au,_,_,_,_⟩ := qU; obtain ⟨_,_,⟨hxlo,hxhi⟩,_,_⟩ := qy; set x := galeSingularity
 have o : 0 < x := by linarith
 have J : exp x = 1+invTribonacci := exp_log (by linarith)
 have X : 0 < 1+invTribonacci := by linarith
 obtain ⟨K₂,hK₂,hK₂b⟩ := q07
 have ac : Summable (fun z : ℕ => (z : ℝ)^2*x^z/(z.factorial : ℝ)) := q0y 2 o
 have ad : Summable (fun z : ℕ => (z : ℝ)^3*x^z/(z.factorial : ℝ)) := q0y 3 o
 set M₂ : ℝ := ∑' z : ℕ, (z : ℝ)^2*x^z/(z.factorial : ℝ)
 set M₃ : ℝ := ∑' z : ℕ, (z : ℝ)^3*x^z/(z.factorial : ℝ)
 have hM₂ : 0 ≤ M₂ := tsum_nonneg fun z => by positivity
 have hM₃ : 0 ≤ M₃ := tsum_nonneg fun z => by positivity
 have i : ∃ Cg : ℝ, 0 < Cg ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ)^3*(9/10 : ℝ)^n ≤ Cg := by
  have Y : Tendsto (fun n : ℕ => (n : ℝ)^3*(9/10 : ℝ)^n)
   atTop (nhds 0) := by
   exact tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp Y 1 zero_lt_one
  let Cg : ℝ := (range (N+1)).sup' ⟨0,mem_range.mpr (succ_pos N)⟩
   (fun k => max 1 ((k : ℝ)^3*(9/10 : ℝ)^k))
  have D : 1 ≤ Cg := le_trans (le_max_left _ _)
   (le_sup' (f := fun k : ℕ => max 1 ((k : ℝ)^3*(9/10 : ℝ)^k)) (mem_range.mpr (succ_pos N)))
  refine ⟨Cg,lt_of_lt_of_le zero_lt_one D,fun n _ => ?_⟩
  by_cases hn : n ≤ N
  · exact le_trans (le_max_right _ _)
     (le_sup' (f := fun k : ℕ => max 1 ((k : ℝ)^3*(9/10 : ℝ)^k)) (mem_range.mpr (Nat.lt_succ_of_le
      hn)))
  · have ht := hN n (by omega); rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at ht
    exact ht.le.trans D
 obtain ⟨Cg,av,Z⟩ := i; let Kraw : ℝ := 2*M₂ + 2*M₃ + 4*M₂ + 4*M₃ + K₂ * Cg*exp ((10/9)*x)+1
 have O : 0 < Kraw := by positivity
 have a0 : ∀ d : ℕ, 5 ≤ d → |(c (d+3) d : ℝ) / (((1+invTribonacci)/4)*((d+2).factorial : ℝ)/x^(d+3))
  - (1+x/((d : ℝ)+3))| ≤ Kraw/((d : ℝ)+3)^2 := fun d hd => by
  set n : ℕ := d+3; have aw : 8 ≤ n := by omega
  have ae : (n : ℝ) = (d : ℝ)+3 := by simp [n]
  have e : (0 : ℝ) < (n : ℝ) := by positivity
  let A : ℕ → ℝ := fun m => ((m-1).factorial : ℝ)/(4*x^m)
  let ε : ℕ → ℝ := fun m => (cApexFree m (m-3) : ℝ)/A m-1
  have hεb : ∀ m : ℕ, 5 ≤ m → |ε m| ≤ K₂ * (9/10 : ℝ)^m := fun m hm => by
   have hb := hK₂b (m-3) (by omega); rwa [show m-3+3 = m by omega,show m-3+2 = m-1 by omega] at hb
  let K0 : ℕ := d-1
  have P : (c n d : ℝ)/A n = ∑ z ∈ range K0, (x^z/(z.factorial : ℝ))*((n : ℝ)/((n-z : ℕ) : ℝ))*(1 +
   ε (n-z)) := by
   rw [(qS (by omega : 2 ≤ d)).2.2,cast_sum,sum_div]; refine sum_congr rfl fun z Q => ?_
   have S : z < d-1 := mem_range.mp Q; have ax : 5 ≤ n-z := by omega
   have af : 0 < A (n-z) := by dsimp only [A]; positivity
   have ag : (cApexFree (n-z) (d-z) : ℝ) = A (n-z)*(1 + ε (n-z)) := by
    dsimp only [ε]; rw [show n-z-3 = d-z by omega]; field_simp [af.ne']; ring
   have a1 : (n.choose z : ℝ)*(z.factorial : ℝ)*(((n-z).factorial : ℝ)) = (n.factorial : ℝ) := by
    exact_mod_cast choose_mul_factorial_mul_factorial (by omega : z ≤ n)
   have ah : (n.factorial : ℝ) = (n : ℝ)*((n-1).factorial : ℝ) := by
    exact_mod_cast (mul_factorial_pred (by omega : n ≠ 0)).symm
   have ai : ((n-z).factorial : ℝ) = ((n-z : ℕ) : ℝ)*((n-z-1).factorial : ℝ) := by
    exact_mod_cast (mul_factorial_pred (by omega : n-z ≠ 0)).symm
   have T : x^n = x^z*x^(n-z) := by
    rw [← pow_add,show z+(n-z) = n by omega]
   rw [Nat.cast_mul,ag]; dsimp only [A]
   have aj : (z.factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero z)
   have a2 : ((n-1).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
   have a3 : ((n-z-1).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
   have y : ((n-z : ℕ) : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega)
   have ak : x^z ≠ 0 := pow_ne_zero z o.ne'; have a4 : x^(n-z) ≠ 0 := pow_ne_zero (n-z) o.ne'
   rw [ah,ai] at a1; rw [T]; field_simp [aj,a2,a3,y,ak,a4]; linear_combination (1 + ε (n-z))*a1
  let w : ℕ → ℝ := fun z => x^z/(z.factorial : ℝ)
  have E : (c n d : ℝ)/A n-(1+invTribonacci)*(1+x/(n : ℝ)) = -(∑' j : ℕ,w (j+K0)) - (1/(n : ℝ))*(∑'
   j : ℕ,((j+K0 : ℕ) : ℝ)*w (j+K0)) + (∑ z ∈ range K0,w z*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ)))) +
   (∑ z ∈ range K0,w z*((n : ℝ)/((n-z : ℕ) : ℝ)) * ε (n-z)) := by
   have al : ∑ z ∈ range K0, w z = (1+invTribonacci) - ∑' j : ℕ, w (j+K0) := by
    have h := ((hasSum_nat_add_iff' K0).mpr (qV x)).tsum_eq
    rw [J] at h; dsimp only [w] at h ⊢; linarith
   have am : ∑ z ∈ range K0, (z : ℝ)*w z = x*(1+invTribonacci) - ∑' j : ℕ, ((j+K0 : ℕ) : ℝ)*w (j+K0)
    := by
    have an : HasSum (fun z : ℕ => (z : ℝ)*w z) (x*(1+invTribonacci)) := by
     rw [← J]; exact (q20 x).congr_fun fun z => by dsimp only [w]; ring
    have h := ((hasSum_nat_add_iff' K0).mpr an).tsum_eq; linarith
   have U : ∀ z ∈ range K0, w z*((n : ℝ)/((n-z : ℕ) : ℝ))*(1 + ε (n-z)) = w z+(1/(n : ℝ))*((z : ℝ)*w
    z) + w z*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ))) + w z*((n : ℝ)/((n-z : ℕ) : ℝ)) * ε (n-z) := fun
    z Q => by
    have S : z < d-1 := mem_range.mp Q
    have V : ((n-z : ℕ) : ℝ) = (n : ℝ)-(z : ℝ) := Nat.cast_sub (by omega)
    have y : (n : ℝ)-(z : ℝ) ≠ 0 := by
     have : (z : ℝ) < (n : ℝ) := by exact_mod_cast (show z < n by omega)
     linarith
    rw [V]; field_simp [e.ne',y]; ring
   rw [P,sum_congr rfl U,sum_add_distrib,sum_add_distrib,sum_add_distrib, ← mul_sum, al, am]; ring
  have ay : d-1 = K0 := rfl; have az : |∑' j : ℕ, w (j+K0)| ≤ 4*M₂ / (n : ℝ)^2 := by
   rw [abs_of_nonneg (tsum_nonneg fun j => by dsimp only [w]; positivity)]
   have h0 := q1k 0 o (n := n) (K0 := K0) (by omega) (by omega)
   simp only [pow_zero,one_mul,zero_add] at h0; exact h0.trans_eq (by dsimp only [M₂]; ring)
  have aA : |(1/(n : ℝ)) * ∑' j : ℕ, ((j+K0 : ℕ) : ℝ)*w (j+K0)| ≤ 4*M₃ / (n : ℝ)^2 := by
   rw [abs_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun j => by
    dsimp only [w]; positivity))]
   have D := q1k 1 o (n := n) (K0 := K0) (by omega) (by omega); simp only [pow_one] at D
   have ao : (1 : ℝ)/(n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ n by omega)) e.le
   calc
    (1/(n : ℝ)) * ∑' j : ℕ, ((j+K0 : ℕ) : ℝ)*w (j+K0)
     ≤ 1*((4/(n : ℝ)^2)*M₃) := mul_le_mul ao D
      (tsum_nonneg fun j => by dsimp only [w]; positivity) zero_le_one
    _ = 4*M₃ / (n : ℝ)^2 := by ring
  have aB : |∑ z ∈ range K0, w z*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ)))| ≤ (2*M₂ + 2*M₃)/(n : ℝ)^2 :=
   by
   rw [abs_of_nonneg (sum_nonneg fun z _ => by dsimp only [w]; positivity)]
   have W : ∀ z ∈ range K0, w z*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ))) ≤ (2/(n : ℝ)^2)*((z :
    ℝ)^2*x^z/(z.factorial : ℝ) + (z : ℝ)^3*x^z/(z.factorial : ℝ)) := fun z Q => by
    have S : z < K0 := mem_range.mp Q; dsimp only [w]; by_cases aC : 2*z ≤ n
    · have V : (n : ℝ)/2 ≤ ((n-z : ℕ) : ℝ) := by
       have : n ≤ 2*(n-z) := by omega
       have hr : (n : ℝ) ≤ 2*((n-z : ℕ) : ℝ) := by exact_mod_cast this
       linarith
      have D : (z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ)) ≤ (2/(n : ℝ)^2)*(z : ℝ)^2 := by
       calc
        (z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ))
         ≤ (z : ℝ)^2/((n : ℝ)*((n : ℝ)/2)) := by
          by_cases ap : z = 0
          · simp [ap]
          · have : 0 < (z : ℝ)^2 := sq_pos_of_pos (cast_pos.mpr (by omega))
            exact div_le_div_of_nonneg_left this.le (by positivity)
             (mul_le_mul_of_nonneg_left V e.le)
        _ = (2/(n : ℝ)^2)*(z : ℝ)^2 := by field_simp [e.ne']
      have a5 : 0 ≤ (z : ℝ)^3*x^z/(z.factorial : ℝ) := by positivity
      calc
       (x^z/(z.factorial : ℝ))*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ)))
        ≤ (x^z/(z.factorial : ℝ))*((2/(n : ℝ)^2)*(z : ℝ)^2) :=
         mul_le_mul_of_nonneg_left D (by positivity)
       _ = (2/(n : ℝ)^2)*((z : ℝ)^2*x^z/(z.factorial : ℝ)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right a5) (by positivity)
    · have B : (1 : ℝ) ≤ ((n-z : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n-z by omega)
      have aD : (n : ℝ) ≤ 2*(z : ℝ) := by exact_mod_cast (show n ≤ 2*z by omega)
      have D : (z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ)) ≤ (2/(n : ℝ)^2)*(z : ℝ)^3 := by
       calc
        (z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ))
         ≤ (z : ℝ)^2/((n : ℝ)*1) := div_le_div_of_nonneg_left (sq_nonneg _)
          (mul_pos e zero_lt_one) (mul_le_mul_of_nonneg_left B e.le)
        _ = ((z : ℝ)^2*(n : ℝ))/(n : ℝ)^2 := by field_simp [e.ne']
        _ ≤ ((z : ℝ)^2*(2*(z : ℝ)))/(n : ℝ)^2 := by gcongr
        _ = (2/(n : ℝ)^2)*(z : ℝ)^3 := by ring
      have a6 : 0 ≤ (z : ℝ)^2*x^z/(z.factorial : ℝ) := by positivity
      calc
       (x^z/(z.factorial : ℝ))*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ)))
        ≤ (x^z/(z.factorial : ℝ))*((2/(n : ℝ)^2)*(z : ℝ)^3) :=
         mul_le_mul_of_nonneg_left D (by positivity)
       _ = (2/(n : ℝ)^2)*((z : ℝ)^3*x^z/(z.factorial : ℝ)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left a6) (by positivity)
   have F : ∑ z ∈ range K0, (z : ℝ)^2*x^z/(z.factorial : ℝ) ≤ M₂ := ac.sum_le_tsum _ fun _ _ => by
    positivity
   have G : ∑ z ∈ range K0, (z : ℝ)^3*x^z/(z.factorial : ℝ) ≤ M₃ := ad.sum_le_tsum _ fun _ _ => by
    positivity
   calc
    ∑ z ∈ range K0, w z*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ)))
     ≤ (2/(n : ℝ)^2)*(M₂ + M₃) := by
      refine (sum_le_sum W).trans ?_; rw [← mul_sum,sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add F G) (by positivity)
    _ = (2*M₂ + 2*M₃)/(n : ℝ)^2 := by ring
  have aE : |∑ z ∈ range K0, w z*((n : ℝ)/((n-z : ℕ) : ℝ)) * ε (n-z)| ≤ K₂ * Cg*exp ((10/9)*x)/(n :
   ℝ)^2 := by
   have W : ∀ z ∈ range K0, |w z*((n : ℝ)/((n-z : ℕ) : ℝ)) * ε (n-z)| ≤ K₂ * (n : ℝ)*(9/10 : ℝ)^n *
    (((10/9)*x)^z/(z.factorial : ℝ)) := fun z Q => by
    have S : z < K0 := mem_range.mp Q
    have B : (1 : ℝ) ≤ ((n-z : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n-z by omega)
    have a7 : (n : ℝ)/((n-z : ℕ) : ℝ) ≤ (n : ℝ) := div_le_self e.le B
    rw [abs_mul,abs_mul,abs_of_nonneg (by dsimp only [w]; positivity),abs_of_nonneg (by positivity)]
    have he := hεb (n-z) (by omega); have a8 : (9/10 : ℝ)^(n-z) = (9/10 : ℝ)^n*(10/9 : ℝ)^z := by
     have : (9/10 : ℝ)^n = (9/10 : ℝ)^(n-z)*(9/10 : ℝ)^z := by
      rw [← pow_add,show n-z+z = n by omega]
     rw [this,mul_assoc,← mul_pow]; norm_num
    calc
     w z*((n : ℝ)/((n-z : ℕ) : ℝ)) * |ε (n-z)|
      ≤ w z*(n : ℝ)*(K₂ * (9/10 : ℝ)^(n-z)) :=
       mul_le_mul (mul_le_mul_of_nonneg_left a7 (by dsimp only [w]; positivity)) he
        (abs_nonneg _) (by dsimp only [w]; positivity)
     _ = K₂ * (n : ℝ)*(9/10 : ℝ)^n *
      (((10/9)*x)^z/(z.factorial : ℝ)) := by
      dsimp only [w]; rw [a8,mul_pow]; ring
   have p : ∑ z ∈ range K0, (((10/9)*x)^z/(z.factorial : ℝ)) ≤ exp ((10/9)*x) := by
    rw [← (qV ((10/9)*x)).tsum_eq]
    exact (qV ((10/9)*x)).summable.sum_le_tsum _ fun _ _ => by positivity
   have aF : (n : ℝ)*(9/10 : ℝ)^n ≤ Cg/(n : ℝ)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos e)]
    simpa only [show (n : ℝ)*(9/10 : ℝ)^n*(n : ℝ)^2 = (n : ℝ)^3*(9/10 : ℝ)^n by ring] using Z n (by
     omega)
   calc
    |∑ z ∈ range K0, w z*((n : ℝ)/((n-z : ℕ) : ℝ)) * ε (n-z)|
     ≤ ∑ z ∈ range K0, |w z*((n : ℝ)/((n-z : ℕ) : ℝ)) * ε (n-z)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ K₂ * ((n : ℝ)*(9/10 : ℝ)^n)*exp ((10/9)*x) := by
     refine (sum_le_sum W).trans ?_; rw [← mul_sum]
     calc
      K₂ * (n : ℝ)*(9/10 : ℝ)^n * ∑ z ∈ range K0, ((10/9)*x)^z/(z.factorial : ℝ)
       ≤ K₂ * (n : ℝ)*(9/10 : ℝ)^n*exp ((10/9)*x) :=
        mul_le_mul_of_nonneg_left p (by positivity)
      _ = _ := by ring
    _ ≤ K₂ * (Cg/(n : ℝ)^2)*exp ((10/9)*x) := by gcongr
    _ = K₂ * Cg*exp ((10/9)*x)/(n : ℝ)^2 := by ring
  have a9 : |(c n d : ℝ)/A n-(1+invTribonacci)*(1+x/(n : ℝ))| ≤ Kraw/(n : ℝ)^2 := by
   rw [E]
   have as : |-(∑' j : ℕ,w (j+K0)) - (1/(n : ℝ))*(∑' j : ℕ,((j+K0 : ℕ) : ℝ)*w (j+K0)) + (∑ z ∈ range
    K0,w z*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ)))) + (∑ z ∈ range K0,w z*((n : ℝ)/((n-z : ℕ) : ℝ)) *
    ε (n-z))| ≤ |∑' j : ℕ, w (j+K0)| + |(1/(n : ℝ))*(∑' j : ℕ,((j+K0 : ℕ) : ℝ)*w (j+K0))| + |∑ z ∈
    range K0, w z*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ)))| + |∑ z ∈ range K0, w z*((n : ℝ)/((n-z : ℕ)
    : ℝ)) * ε (n-z)| := by
    have t1 := abs_add_le (-(∑' j : ℕ,w (j+K0)) - (1/(n : ℝ))*(∑' j : ℕ,((j+K0 : ℕ) : ℝ)*w (j+K0)) +
     (∑ z ∈ range K0,w z*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ)))))
     (∑ z ∈ range K0,w z*((n : ℝ)/((n-z : ℕ) : ℝ)) * ε (n-z))
    have t2 := abs_add_le (-(∑' j : ℕ,w (j+K0)) - (1/(n : ℝ))*(∑' j : ℕ,((j+K0 : ℕ) : ℝ)*w (j+K0)))
     (∑ z ∈ range K0,w z*((z : ℝ)^2/((n : ℝ)*((n-z : ℕ) : ℝ))))
    have t3 := abs_add_le (-(∑' j : ℕ,w (j+K0)))
     (-((1/(n : ℝ))*(∑' j : ℕ,((j+K0 : ℕ) : ℝ)*w (j+K0))))
    rw [← sub_eq_add_neg,abs_neg,abs_neg] at t3; linarith
   have ab : 4*M₂ / (n : ℝ)^2+4*M₃ / (n : ℝ)^2 + (2*M₂ + 2*M₃)/(n : ℝ)^2 + K₂ * Cg*exp ((10/9)*x)/(n
    : ℝ)^2 ≤ Kraw/(n : ℝ)^2 := by
    rw [← add_div,← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by dsimp only [Kraw]; linarith) (by positivity)
   linarith
  have aa : (c n d : ℝ)/(((1+invTribonacci)/4)*((d+2).factorial : ℝ)/x^n) - (1+x/(n : ℝ)) = ((c n d
   : ℝ)/A n-(1+invTribonacci)*(1+x/(n : ℝ)))/(1+invTribonacci) := by
   dsimp only [A]; rw [show n-1 = d+2 by omega]
   have aq : ((d+2).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
   have T : x^n ≠ 0 := pow_ne_zero n o.ne'; field_simp [X.ne',aq,T]
  rw [← ae,aa,abs_div,abs_of_pos X]
  calc
   |(c n d : ℝ)/A n-(1+invTribonacci)*(1+x/(n : ℝ))| / (1+invTribonacci)
    ≤ |(c n d : ℝ)/A n-(1+invTribonacci)*(1+x/(n : ℝ))| :=
     div_le_self (abs_nonneg _) (by linarith)
   _ ≤ Kraw/(n : ℝ)^2 := a9
 let H : ℕ → ℝ := fun d => |(c (d+3) d : ℝ) / (((1+invTribonacci)/4)*((d+2).factorial : ℝ)/x^(d+3))
  - (1+x/((d : ℝ)+3))| * ((d : ℝ)+3)^2
 let Kfin : ℝ := max Kraw (max (H 2) (max (H 3) (H 4)))
 refine ⟨Kfin,lt_of_lt_of_le O (le_max_left _ _),fun d hd => ?_⟩
 by_cases ar : 5 ≤ d
 · exact (a0 d ar).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
 · have aG : H d ≤ Kfin := by
    rcases (show d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl | rfl | rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
   rwa [le_div_iff₀ (by positivity : (0 : ℝ) < ((d : ℝ)+3)^2)]
private theorem q1B :
 Tendsto (fun d : ℕ => (c (d + 3) d : ℝ) / (((1 + invTribonacci) / 4) * ((d + 2).factorial : ℝ) /
  galeSingularity ^ (d + 3)))
  atTop (nhds 1) := by
 obtain ⟨K,_,o⟩ := q0l
 have e : Tendsto (fun d : ℕ => ((d : ℝ)+3)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp
   (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
 have p : Tendsto (fun d : ℕ => galeSingularity/((d : ℝ)+3)) atTop (nhds 0) := by
  simpa only [div_eq_mul_inv,mul_zero] using e.const_mul galeSingularity
 have y : Tendsto (fun d : ℕ => K/((d : ℝ)+3)^2) atTop (nhds 0) := by
  simpa only [sq,mul_inv,div_eq_mul_inv,mul_zero] using (e.mul e).const_mul K
 have j : Tendsto (fun d : ℕ => (c (d+3) d : ℝ) / (((1+invTribonacci)/4)*((d+2).factorial :
  ℝ)/galeSingularity^(d+3)) - (1+galeSingularity/((d : ℝ)+3))) atTop (nhds 0) := squeeze_zero_norm'
  (by
   filter_upwards [eventually_ge_atTop 2] with d A
   rw [norm_eq_abs]; exact o d A) y
 have i := j.add ((tendsto_const_nhds (x := (1 : ℝ))).add p); simp only [zero_add,add_zero] at i
 exact i.congr fun d => by ring
private theorem q1q (z : ℕ) :
 Tendsto (fun d : ℕ => (cWithApexCount (d + 3) d z : ℝ) / (c (d + 3) d : ℝ))
  atTop (nhds (simplicialRatioPrefactor * galeSingularity ^ z / (z.factorial : ℝ))) := by
 obtain ⟨X,_,_,_,_⟩ := qU; obtain ⟨_,_,⟨hxlo,_⟩,_,_⟩ := qy
 have o : 0 < galeSingularity := by linarith
 have H : 0 < 1+invTribonacci := by linarith
 obtain ⟨K₂,_,hK₂b⟩ := q07
 have i : Tendsto (fun d : ℕ => (cApexFree (d+3-z) (d-z) : ℝ) / (((d+2-z).factorial :
  ℝ)/(4*galeSingularity^(d+3-z))))
  atTop (nhds 1) := by
  have Y : Tendsto (fun d : ℕ => K₂ * (9/10 : ℝ)^(d+3-z))
   atTop (nhds 0) := by
   have Z : Tendsto (fun k : ℕ => K₂ * (9/10 : ℝ)^k) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by
     norm_num)).const_mul K₂
   exact Z.comp (Filter.tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b+z,fun d J => by omega⟩)
  have M : Tendsto (fun d : ℕ => (cApexFree (d+3-z) (d-z) : ℝ) / (((d+2-z).factorial :
   ℝ)/(4*galeSingularity^(d+3-z)))-1)
   atTop (nhds 0) :=
   squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (z+2)] with d J
    rw [norm_eq_abs]; have hb := hK₂b (d-z) (by omega)
    rwa [show d-z+3 = d+3-z by omega,show d-z+2 = d+2-z by omega] at hb) Y
  simpa using M.add (tendsto_const_nhds (x := (1 : ℝ)))
 have p : Tendsto (fun d : ℕ => ((d : ℝ)+3)/((d : ℝ)+3-(z : ℝ)))
  atTop (nhds 1) := by
  have y : Tendsto (fun d : ℕ => (z : ℝ)*((d : ℝ)+3)⁻¹) atTop (nhds 0) := by
   simpa only [comp_def,mul_zero] using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right
    _ 3 tendsto_natCast_atTop_atTop)).const_mul (z : ℝ)
  have A : Tendsto (fun d : ℕ => 1-(z : ℝ)*((d : ℝ)+3)⁻¹)
   atTop (nhds 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub y
  have W := A.inv₀ one_ne_zero; rw [inv_one] at W; refine W.congr' ?_
  filter_upwards [eventually_ge_atTop (z+2)] with d J
  have G : (0 : ℝ) < (d : ℝ)+3 := by positivity
  have N : (0 : ℝ) < (d : ℝ)+3-(z : ℝ) := by
   have : (z : ℝ) < (d : ℝ)+3 := by exact_mod_cast (show z < d+3 by omega)
   linarith
  field_simp [G.ne',N.ne']
 have j := (((tendsto_const_nhds (x := simplicialRatioPrefactor*galeSingularity^z/(z.factorial :
  ℝ))).mul p).mul i).div q1B one_ne_zero
 simp only [mul_one,div_one] at j; refine j.congr' ?_
 filter_upwards [eventually_ge_atTop (z+2)] with d J
 dsimp only [Pi.div_apply]; rw [(qS (by omega : 2 ≤ d)).2.1 z (by omega),Nat.cast_mul]
 unfold simplicialRatioPrefactor
 have B : ((d+3).choose z : ℝ)*(z.factorial : ℝ)*(((d+3-z).factorial : ℝ)) = ((d+3).factorial : ℝ)
  := by
  exact_mod_cast choose_mul_factorial_mul_factorial (by omega : z ≤ d+3)
 have O : ((d+3).factorial : ℝ) = ((d : ℝ)+3)*((d+2).factorial : ℝ) := by
  have := factorial_succ (d+2); push_cast [this]; ring
 have P : ((d+3-z).factorial : ℝ) = ((d : ℝ)+3-(z : ℝ))*((d+2-z).factorial : ℝ) := by
  have G := (mul_factorial_pred (by omega : d+3-z ≠ 0)).symm
  rw [show d+3-z-1 = d+2-z by omega] at G; have N : ((d+3-z : ℕ) : ℝ) = (d : ℝ)+3-(z : ℝ) := by
   rw [Nat.cast_sub (by omega : z ≤ d+3)]; push_cast; ring
  rw [← N]; exact_mod_cast G
 have e : galeSingularity^(d+3) = galeSingularity^z*galeSingularity^(d+3-z) := by
  rw [← pow_add,show z+(d+3-z) = d+3 by omega]
 have Q : (z.factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero z)
 have S : ((d+2).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
 have T : ((d+2-z).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
 have U : galeSingularity^z ≠ 0 := pow_ne_zero z o.ne'
 have D : galeSingularity^(d+3-z) ≠ 0 := pow_ne_zero _ o.ne'
 have V : (d : ℝ)+3 ≠ 0 := by positivity
 have E : (d : ℝ)+3-(z : ℝ) ≠ 0 := by
  have : (z : ℝ) < (d : ℝ)+3 := by exact_mod_cast (show z < d+3 by omega)
  linarith
 by_cases F : (c (d+3) d : ℝ) = 0
 · simp [F]
 · rw [O,P] at B
   change ((1/(1+invTribonacci)*galeSingularity^z/(z.factorial : ℝ)) * (((d : ℝ)+3)/((d : ℝ)+3-(z :
    ℝ))) * ((cApexFree (d+3-z) (d-z) : ℝ) / (((d+2-z).factorial : ℝ)/(4*galeSingularity^(d+3-z)))))
    / ((c (d+3) d : ℝ) / (((1+invTribonacci)/4)*((d+2).factorial : ℝ)/galeSingularity^(d+3))) = _
   rw [e]; field_simp [Q,S,T,U,D,V,E,H.ne',F]; linear_combination -(cApexFree (d+3-z) (d-z) : ℝ)*B
private theorem q0a :
 (∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 2 ≤ d → |((cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ)) /
  (simplicialRatioPrefactor * simplicialRatioBase ^ (d + 3)) - (1 - galeSingularity / ((d : ℝ) +
  3))| ≤ K / ((d : ℝ) + 3) ^ 2) ∧
 Tendsto (fun d : ℕ => ((cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ)) / (simplicialRatioPrefactor *
  simplicialRatioBase ^ (d + 3)))
  atTop (nhds 1) ∧
 Tendsto (fun d : ℕ => ((cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ)) ^ (1 / (d : ℝ)))
  atTop (nhds simplicialRatioBase) := by
 obtain ⟨aj,_,_,_,_⟩ := qU; obtain ⟨_,⟨hl2lo,_⟩,⟨hxlo,hxhi⟩,⟨hrholo,hrhohi⟩,⟨hclo,_⟩⟩ := qy
 have X : 0 < Real.log 2 := by linarith
 have a7 : 0 < galeSingularity := by linarith
 have A : 0 < simplicialRatioBase := by linarith
 have a8 : 0 < simplicialRatioPrefactor := by linarith
 have a9 : 0 < 1+invTribonacci := by linarith
 obtain ⟨K₁,hK₁,hK₁b⟩ := q11; obtain ⟨K₃,hK₃,hK₃b⟩ := q0l
 have B : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ)^2*(3/4 : ℝ)^n ≤ C₁ := by
  have Y : Tendsto (fun n : ℕ => (n : ℝ)^2*(3/4 : ℝ)^n)
   atTop (nhds 0) :=
   tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp Y 1 zero_lt_one
  let C₁ : ℝ := (range (N+1)).sup' ⟨0,mem_range.mpr (succ_pos N)⟩
   (fun k => max 1 ((k : ℝ)^2*(3/4 : ℝ)^k))
  have P : 1 ≤ C₁ := le_trans (le_max_left _ _)
   (le_sup' (f := fun k : ℕ => max 1 ((k : ℝ)^2*(3/4 : ℝ)^k)) (mem_range.mpr (succ_pos N)))
  refine ⟨C₁,lt_of_lt_of_le zero_lt_one P,fun n _ => ?_⟩
  by_cases hn : n ≤ N
  · exact le_trans (le_max_right _ _)
     (le_sup' (f := fun k : ℕ => max 1 ((k : ℝ)^2*(3/4 : ℝ)^k)) (mem_range.mpr (Nat.lt_succ_of_le
      hn)))
  · have ht := hN n (by omega); rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at ht
    exact ht.le.trans P
 obtain ⟨C₁,hC₁,hC₁b⟩ := B
 have o : ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 2 ≤ d → |((cs (d+3) d : ℝ)/(c (d+3) d : ℝ)) /
  (simplicialRatioPrefactor*simplicialRatioBase^(d+3)) - (1-galeSingularity/((d : ℝ)+3))| ≤ K/((d :
  ℝ)+3)^2 := by
  let D₀ : ℕ := Nat.ceil (sqrt (2*K₃))+2; let Ktail : ℝ := 2*(K₁ * C₁ + 2*K₃ + 1)
  have aa : 0 < Ktail := by positivity
  have S : ∀ d : ℕ, D₀ ≤ d → |((cs (d+3) d : ℝ)/(c (d+3) d : ℝ)) /
   (simplicialRatioPrefactor*simplicialRatioBase^(d+3)) - (1-galeSingularity/((d : ℝ)+3))| ≤
   Ktail/((d : ℝ)+3)^2 := fun d Z => by
   have a0 : 2 ≤ d := by omega
   set N : ℝ := (d : ℝ)+3; have T : 0 < N := by positivity
   let As : ℝ := ((d+2).factorial : ℝ)/(4*(Real.log 2)^(d+3))
   let Ac : ℝ := ((1+invTribonacci)/4)*((d+2).factorial : ℝ) / galeSingularity^(d+3)
   let a : ℝ := (cs (d+3) d : ℝ)/As-1; let b : ℝ := (c (d+3) d : ℝ)/Ac-(1+galeSingularity/N)
   have ha : |a| ≤ K₁ * C₁ / N^2 := by
    have P := hK₁b d a0; have h2 : (3/4 : ℝ)^(d+3) ≤ C₁ / N^2 := by
     rw [le_div_iff₀ (sq_pos_of_pos T),mul_comm]
     simpa only [N,Nat.cast_add,cast_ofNat] using hC₁b (d+3) (by omega)
    calc
     |a| ≤ K₁ * (3/4 : ℝ)^(d+3) := P
     _ ≤ K₁ * (C₁ / N^2) := mul_le_mul_of_nonneg_left h2 hK₁.le
     _ = K₁ * C₁ / N^2 := by ring
   have hb : |b| ≤ K₃ / N^2 := hK₃b d a0; have E : |b| ≤ 1/2 := by
    have ab : sqrt (2*K₃) ≤ N := by
     have : (Nat.ceil (sqrt (2*K₃)) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show Nat.ceil (sqrt (2*K₃)) ≤ d by omega)
     linarith [Nat.le_ceil (sqrt (2*K₃))]
    have ak : 2*K₃ ≤ N^2 := by
     calc
      2*K₃ = (sqrt (2*K₃))^2 := (sq_sqrt (by positivity)).symm
      _ ≤ N^2 := sq_le_sq' (by linarith [sqrt_nonneg (2*K₃)]) ab
    exact hb.trans (by rw [div_le_iff₀ (sq_pos_of_pos T)]; linarith)
   have a1 : 1/2 ≤ 1+galeSingularity/N+b := by
    have : 0 ≤ galeSingularity/N := by positivity
    linarith [(abs_le.mp E).1]
   have a2 : 0 < Ac := by dsimp only [Ac]; positivity
   have ac : 0 < As := by dsimp only [As]; positivity
   have a3 : 0 < (c (d+3) d : ℝ) := by
    have : (c (d+3) d : ℝ)/Ac = 1+galeSingularity/N+b := by dsimp only [b]; ring
    have hq : 0 < (c (d+3) d : ℝ)/Ac := by linarith
    exact (div_pos_iff_of_pos_right a2).mp hq
   have F : ((cs (d+3) d : ℝ)/(c (d+3) d : ℝ)) /
    (simplicialRatioPrefactor*simplicialRatioBase^(d+3)) = (1+a)/(1+galeSingularity/N+b) := by
    have P : (cs (d+3) d : ℝ) = As*(1+a) := by
     dsimp only [a]; field_simp [ac.ne']; ring
    have h2 : (c (d+3) d : ℝ) = Ac*(1+galeSingularity/N+b) := by
     dsimp only [b]; field_simp [a2.ne']; ring
    have h3 : As/Ac = simplicialRatioPrefactor*simplicialRatioBase^(d+3) := by
     dsimp only [As,Ac]; unfold simplicialRatioPrefactor simplicialRatioBase; rw [div_pow]
     have ad : ((d+2).factorial : ℝ) ≠ 0 := cast_ne_zero.mpr (factorial_ne_zero _)
     field_simp [ad,a9.ne',(pow_ne_zero (d+3) X.ne'),(pow_ne_zero (d+3) a7.ne')]
    rw [P,h2,mul_div_mul_comm,h3]
    have O : simplicialRatioPrefactor*simplicialRatioBase^(d+3) ≠ 0 := by positivity
    field_simp [O]
   have G : 0 < 1+galeSingularity/N+b := by linarith
   have a4 : (1+a)/(1+galeSingularity/N+b)-(1-galeSingularity/N) =
    (a-b+(galeSingularity/N)^2+(galeSingularity/N)*b) / (1+galeSingularity/N+b) := by
    rw [div_sub' G.ne']; congr 1; ring
   rw [F,a4,abs_div,abs_of_pos G]
   have a5 : galeSingularity/N ≤ 1 := div_le_one_of_le₀
    (by have : (0 : ℝ) ≤ (d : ℝ) := cast_nonneg d; dsimp only [N]; linarith) T.le
   have H : |a-b+(galeSingularity/N)^2+(galeSingularity/N)*b| ≤ (K₁ * C₁ + 2*K₃ + 1)/N^2 := by
    have t1 := abs_add_le (a-b+(galeSingularity/N)^2) ((galeSingularity/N)*b)
    have t2 := abs_add_le (a-b) ((galeSingularity/N)^2); have t3 := abs_sub a b
    rw [abs_mul,abs_of_pos (show 0 < galeSingularity/N by positivity)] at t1
    rw [abs_of_nonneg (sq_nonneg (galeSingularity/N))] at t2
    have h4 : (galeSingularity/N) * |b| ≤ K₃ / N^2 := (mul_le_of_le_one_left (abs_nonneg b)
     a5).trans hb
    have h5 : (galeSingularity/N)^2 ≤ 1/N^2 := by
     rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h6 : K₁ * C₁ / N^2+K₃ / N^2+1/N^2+K₃ / N^2 = (K₁ * C₁ + 2*K₃ + 1)/N^2 := by ring
    linarith
   calc
    |a-b+(galeSingularity/N)^2+(galeSingularity/N)*b| / (1+galeSingularity/N+b)
     ≤ ((K₁ * C₁ + 2*K₃ + 1)/N^2)/(1/2) :=
      div_le_div₀ (by positivity) H (by norm_num) a1
    _ = Ktail/N^2 := by dsimp only [Ktail]; ring
  let p : ℕ → ℝ := fun d => |((cs (d+3) d : ℝ)/(c (d+3) d : ℝ)) /
   (simplicialRatioPrefactor*simplicialRatioBase^(d+3)) - (1-galeSingularity/((d : ℝ)+3))| * ((d :
   ℝ)+3)^2
  let K : ℝ := (range (D₀ + 1)).sup' ⟨0,mem_range.mpr (succ_pos D₀)⟩
   (fun d => max Ktail (if 2 ≤ d then p d else 0))
  have Q : Ktail ≤ K := le_trans (le_max_left _ _)
   (le_sup' (f := fun d => max Ktail (if 2 ≤ d then p d else 0)) (mem_range.mpr (succ_pos D₀)))
  refine ⟨K,lt_of_lt_of_le aa Q,fun d Z => ?_⟩
  by_cases ae : D₀ ≤ d
  · exact (S d ae).trans (div_le_div_of_nonneg_right Q (by positivity))
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((d : ℝ)+3)^2)]
    have hm := le_sup' (f := fun k => max Ktail (if 2 ≤ k then p k else 0))
     (mem_range.mpr (show d < D₀ + 1 by omega))
    have hr : p d ≤ max Ktail (if 2 ≤ d then p d else 0) := by
     simpa only [if_pos Z] using le_max_right Ktail (p d)
    exact hr.trans hm
 have i : Tendsto (fun d : ℕ => ((cs (d+3) d : ℝ)/(c (d+3) d : ℝ)) /
  (simplicialRatioPrefactor*simplicialRatioBase^(d+3)))
  atTop (nhds 1) := by
  obtain ⟨K,_,af⟩ := o
  have j : Tendsto (fun d : ℕ => ((d : ℝ)+3)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  have P : Tendsto (fun d : ℕ => galeSingularity/((d : ℝ)+3))
   atTop (nhds 0) := by
   simpa only [div_eq_mul_inv,mul_zero] using j.const_mul galeSingularity
  have h2 : Tendsto (fun d : ℕ => K/((d : ℝ)+3)^2) atTop (nhds 0) := by
   simpa only [sq,mul_inv,div_eq_mul_inv,mul_zero] using (j.mul j).const_mul K
  have U : Tendsto (fun d : ℕ => ((cs (d+3) d : ℝ)/(c (d+3) d : ℝ)) /
   (simplicialRatioPrefactor*simplicialRatioBase^(d+3)) - (1-galeSingularity/((d : ℝ)+3))) atTop
   (nhds 0) := squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop 2] with d Z
    rw [norm_eq_abs]; exact af d Z) h2
  have hs := U.add ((tendsto_const_nhds (x := (1 : ℝ))).sub P); simp only [sub_zero,zero_add] at hs
  exact hs.congr fun d => by ring
 have V : Tendsto (fun d : ℕ => ((cs (d+3) d : ℝ)/(c (d+3) d : ℝ))^(1/(d : ℝ)))
  atTop (nhds simplicialRatioBase) := by
  let R : ℕ → ℝ := fun d => ((cs (d+3) d : ℝ)/(c (d+3) d : ℝ)) /
   (simplicialRatioPrefactor*simplicialRatioBase^(d+3))
  have W : Tendsto (fun d : ℕ => Real.log (R d)) atTop (nhds 0) := by
   simpa only [comp_def,log_one] using (continuousAt_log one_ne_zero).tendsto.comp i
  have a6 : Tendsto (fun d : ℕ => (1 : ℝ)/(d : ℝ)) atTop (nhds 0) := by
   simpa only [comp_def,one_div] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have y : Tendsto (fun d : ℕ => (Real.log (R d)+Real.log simplicialRatioPrefactor + 3*Real.log
   simplicialRatioBase)*(1/(d : ℝ)) + Real.log simplicialRatioBase) atTop (nhds (Real.log
   simplicialRatioBase)) := by
   have H : Tendsto (fun d : ℕ => Real.log (R d)+Real.log simplicialRatioPrefactor + 3*Real.log
    simplicialRatioBase) atTop
    (nhds (0+Real.log simplicialRatioPrefactor+3*Real.log simplicialRatioBase)) :=
    (W.add tendsto_const_nhds).add tendsto_const_nhds
   simpa only [mul_zero,zero_add] using (H.mul a6).add (tendsto_const_nhds (x := Real.log
    simplicialRatioBase))
  have e := (Real.continuous_exp.tendsto _).comp y; rw [exp_log A] at e
  have J : ∀ᶠ d : ℕ in atTop, 0 < R d := i.eventually (lt_mem_nhds zero_lt_one); refine e.congr' ?_
  filter_upwards [eventually_ge_atTop 2,J] with d Z ag
  have ah : (0 : ℝ) < (d : ℝ) := cast_pos.mpr (by omega)
  have O : 0 < simplicialRatioPrefactor*simplicialRatioBase^(d+3) := by positivity
  have M : (cs (d+3) d : ℝ)/(c (d+3) d : ℝ) = R
   d*(simplicialRatioPrefactor*simplicialRatioBase^(d+3)) := by
   dsimp only [R]; field_simp [O.ne']
  have ai : 0 < (cs (d+3) d : ℝ)/(c (d+3) d : ℝ) := by rw [M]; positivity
  rw [rpow_def_of_pos ai,M,log_mul ag.ne' O.ne',log_mul a8.ne' (pow_ne_zero _ A.ne'), Real.log_pow]
  refine congrArg exp ?_; push_cast; field_simp [ah.ne']; ring
 exact ⟨o,i,V⟩
private theorem q0V :
 Tendsto (fun d : ℕ => (cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ))
  atTop (nhds 0) := by
 obtain ⟨_,_,_,⟨hrholo,hrhohi⟩,_⟩ := qy; have e := q0a.2.1
 have i : Tendsto (fun d : ℕ => simplicialRatioPrefactor*simplicialRatioBase^(d+3)) atTop (nhds 0)
  := by
  have p : Tendsto (fun n : ℕ => simplicialRatioBase^n) atTop (nhds 0) :=
   tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa only [comp_def,mul_zero] using (p.comp (Filter.tendsto_add_atTop_nat 3)).const_mul
   simplicialRatioPrefactor
 have o := e.mul i; rw [mul_zero] at o; refine o.congr fun d => ?_
 have j : simplicialRatioPrefactor*simplicialRatioBase^(d+3) ≠ 0 := by
  have y : 0 < simplicialRatioPrefactor := by linarith [qy.2.2.2.2.1]
  have A : 0 < simplicialRatioBase := by linarith
  positivity
 exact div_mul_cancel₀ _ j
end

/-! ### Exported main theorems -/

/-- A full-dimensional convex `d`-polytope on `n` labelled vertices is simplicial (every proper
face is affinely independent) if and only if every facet contains exactly `d` vertices. -/
theorem simplicial_iff_facet_card {n d : ℕ} {x : Fin n → Fin d → ℝ}
    (hx : IsLabelledPolytope x) :
    IsSimplicialPolytope x ↔ ∀ F : Finset (Fin n), IsPolytopeFacet x F → F.card = d :=
  qv hx

/-- Pyramid-apex characterization and binomial decomposition of labelled combinatorial types by
pyramid-apex count `z`. -/
theorem pyramid_apex_decomposition {n d : ℕ} :
    (∀ (x : Fin n → Fin d → ℝ) (i : Fin n),
      IsPyramidApex x i ↔ i ∈ apexSet (faceLattice x)) ∧
    (∀ x : Fin n → Fin d → ℝ,
      IsApexFreePolytope x ↔ apexSet (faceLattice x) = ∅) ∧
    (∀ z : ℕ, z ≤ d →
      cWithApexCount n d z = Nat.choose n z * cApexFree (n - z) (d - z)) ∧
    c n d = ∑ z ∈ Finset.range (n + 1), cWithApexCount n d z :=
  ⟨fun _ _ => Iff.rfl,
   fun _ => Set.eq_empty_iff_forall_notMem.symm,
   fun _ hz => q0i hz,
   q0G n d⟩

/-- Exact labelled counts and limiting simplicial proportion `1` in corank `1` (`n = d + 1`,
simplices) and in fixed dimension `d = 2` (`c_s(n, 2) = c(n, 2) = (n - 1)! / 2` for `n >= 3`). -/
theorem corank_one_and_fixed_dim_two :
    (∀ d : ℕ, cs (d + 1) d = 1 ∧ c (d + 1) d = 1) ∧
    Filter.Tendsto (fun d : ℕ => (cs (d + 1) d : ℝ) / (c (d + 1) d : ℝ))
      Filter.atTop (nhds 1) ∧
    (∀ n : ℕ, 3 ≤ n → cs n 2 = (n - 1).factorial / 2 ∧ c n 2 = (n - 1).factorial / 2) ∧
    Filter.Tendsto (fun n : ℕ => (cs n 2 : ℝ) / (c n 2 : ℝ)) Filter.atTop (nhds 1) := by
  refine ⟨q0H, ?_, fun _ hn => q0Y hn,
    q1F⟩
  exact (tendsto_const_nhds (x := (1 : ℝ))).congr fun d => by
    rw [(q0H d).1, (q0H d).2]; norm_num

/-- Exact closed-form labelled counts for `(d + 2)`-vertex `d`-polytopes (`d >= 2`) and the sharp
exponential asymptotic `c_s(d + 2, d) / c(d + 2, d) ~ (4 / 9) * (2 / 3)^d -> 0`. -/
theorem corank_two_exact_and_asymptotic :
    (∀ d : ℕ, 2 ≤ d →
      cs (d + 2) d = 2 ^ (d + 1) - d - 3 ∧
      2 * c (d + 2) d + (d + 4) * 2 ^ (d + 2) = 3 ^ (d + 2) + 1 + (d + 2) * (d + 3)) ∧
    Filter.Tendsto
      (fun d : ℕ => ((cs (d + 2) d : ℝ) / (c (d + 2) d : ℝ)) / ((4 / 9 : ℝ) * (2 / 3 : ℝ) ^ d))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun d : ℕ => (cs (d + 2) d : ℝ) / (c (d + 2) d : ℝ))
      Filter.atTop (nhds 0) :=
  ⟨fun _ hd => q0I hd,
   q13.1, q13.2⟩

/-- Reduction of labelled `(d + 3)`-vertex `d`-polytopes (`d >= 2`) to free `D_{2r}`-orbits (each
of cardinality `4 * r`) of contracted two-dimensional standard Gale diagrams, together with the
simplicial restriction and the pyramid-apex binomial convolution. -/
theorem corank_three_standard_gale_reduction :
    (∀ (m r : ℕ) (B₀ : ZMod (2 * r) → Finset (Fin m)),
      5 ≤ m → IsStandardGaleDiagram r B₀ →
      {B : ZMod (2 * r) → Finset (Fin m) | DihedralGaleEquiv B₀ B}.ncard = 4 * r) ∧
    (∀ m : ℕ, 5 ≤ m →
      (∀ r : ℕ, 4 * r ∣ standardGaleCount m r) ∧
      cApexFree m (m - 3) = ∑ r ∈ Finset.Icc 2 m, standardGaleCount m r / (4 * r) ∧
      cs m (m - 3) = ∑ r ∈ Finset.Icc 2 m,
        {B : ZMod (2 * r) → Finset (Fin m) | IsSimplicialGaleDiagram r B}.ncard / (4 * r)) ∧
    ∀ d : ℕ, 2 ≤ d →
      c (d + 3) d = ∑ z ∈ Finset.range (d - 1),
        Nat.choose (d + 3) z * cApexFree (d + 3 - z) (d - z) := by
  refine ⟨fun _ _ _ hm hB => q0L hm hB, fun m hm => ?_,
    fun _ hd => (qS hd).2.2⟩
  obtain ⟨hdvd, _, hc0, _⟩ := q0v hm
  exact ⟨hdvd, hc0, (q0g hm).1⟩

/-- Exact closed-form Stirling sum and exponential generating function `simplicialCorankThreeEGF`
for labelled simplicial `(d + 3)`-vertex `d`-polytopes `c_s(d + 3, d)` (`d >= 2`). -/
theorem corank_three_simplicial_exact_and_egf :
    (∀ d : ℕ, 2 ≤ d → cs (d + 3) d = simplicialCorankThreeFormula (d + 3)) ∧
    ∀ x : ℝ, |x| < Real.log 2 →
      HasSum (fun n : ℕ =>
        (if 5 ≤ n then (cs n (n - 3) : ℝ) else 0) * x ^ n / (n.factorial : ℝ))
        (simplicialCorankThreeEGF x) :=
  ⟨fun _ hd => qP hd, fun _ hx => q0C hx⟩

/-- Exact closed-form integer formula and logarithmic Tribonacci exponential generating function
`apexFreeCorankThreeEGF` for labelled apex-free `(d + 3)`-vertex `d`-polytopes (`d >= 2`). -/
theorem corank_three_apex_free_exact_and_egf :
    (∀ d : ℕ, 2 ≤ d → cApexFree (d + 3) d = apexFreeCorankThreeFormula (d + 3)) ∧
    ∀ x : ℝ, |x| < galeSingularity →
      HasSum (fun m : ℕ =>
        (if 5 ≤ m then (cApexFree m (m - 3) : ℝ) else 0) * x ^ m / (m.factorial : ℝ))
        (apexFreeCorankThreeEGF x) :=
  ⟨fun d hd => qp (by omega : 5 ≤ d + 3),
   fun _ hx => qZ hx⟩

/-- Exact closed-form formula and exponential generating function
`generalCorankThreeEGF x = exp x * apexFreeCorankThreeEGF x` for all labelled `(d + 3)`-vertex
`d`-polytopes `c(d + 3, d)` (`d >= 2`). -/
theorem corank_three_general_exact_and_egf :
    (∀ d : ℕ, 2 ≤ d → c (d + 3) d = generalCorankThreeFormula (d + 3)) ∧
    ∀ x : ℝ, |x| < galeSingularity →
      HasSum (fun n : ℕ =>
        (if 5 ≤ n then (c n (n - 3) : ℝ) else 0) * x ^ n / (n.factorial : ℝ))
        (generalCorankThreeEGF x) :=
  ⟨fun _ hd => q05 hd, fun _ hx => q1t hx⟩

/-- Exact low-dimensional evaluations of `c_s(d + 3, d)`, `c_0(d + 3)`, and `c(d + 3, d)` for
`d = 2, 3, 4, 5` (`n = 5, 6, 7, 8`). -/
theorem corank_three_small_dimensions :
    (cs 5 2 = 12 ∧ cs 6 3 = 195 ∧ cs 7 4 = 2145 ∧ cs 8 5 = 23170) ∧
    (cApexFree 5 2 = 12 ∧ cApexFree 6 3 = 1155 ∧ cApexFree 7 4 = 36270 ∧
      cApexFree 8 5 = 820225) ∧
    (c 5 2 = 12 ∧ c 6 3 = 1227 ∧ c 7 4 = 44607 ∧ c 8 5 = 1143397) :=
  q1D

/-- Defining cubic uniqueness of `invTribonacci` (`u_* + u_*^2 + u_*^3 = 1`) and certified
five-decimal enclosures for `u_*`, `x_* = log (1 + u_*)`, `rho_* = x_* / log 2`, and
`C_* = 1 / (1 + u_*)`. -/
theorem asymptotic_constants_and_bounds :
    invTribonacci + invTribonacci ^ 2 + invTribonacci ^ 3 = 1 ∧
    (∀ u : ℝ, u + u ^ 2 + u ^ 3 = 1 → u = invTribonacci) ∧
    ((543689 : ℝ) / 1000000 < invTribonacci ∧ invTribonacci < (543690 : ℝ) / 1000000) ∧
    ((43417 : ℝ) / 100000 < galeSingularity ∧ galeSingularity < (43418 : ℝ) / 100000) ∧
    ((62638 : ℝ) / 100000 < simplicialRatioBase ∧ simplicialRatioBase < (62639 : ℝ) / 100000) ∧
    ((64779 : ℝ) / 100000 < simplicialRatioPrefactor ∧
      simplicialRatioPrefactor < (64780 : ℝ) / 100000) := by
  obtain ⟨_, heq, huniq, _, _⟩ := qU
  obtain ⟨hu, _, hx, hr, hc⟩ := qy
  exact ⟨heq, huniq, hu, hx, hr, hc⟩

/-- Exponential-error asymptotics for `c_s(d + 3, d)` and `c_0(d + 3)` together with the sharp
second-order asymptotic expansion of `c(d + 3, d)` as `d -> infty`. -/
theorem corank_three_simplicial_and_general_asymptotics :
    (∃ K₁ : ℝ, 0 < K₁ ∧ ∀ d : ℕ, 2 ≤ d →
      |(cs (d + 3) d : ℝ) / (((d + 2).factorial : ℝ) / (4 * (Real.log 2) ^ (d + 3))) - 1| ≤
        K₁ * (3 / 4 : ℝ) ^ (d + 3)) ∧
    (∃ K₂ : ℝ, 0 < K₂ ∧ ∀ d : ℕ, 2 ≤ d →
      |(cApexFree (d + 3) d : ℝ) /
        (((d + 2).factorial : ℝ) / (4 * galeSingularity ^ (d + 3))) - 1| ≤
        K₂ * (9 / 10 : ℝ) ^ (d + 3)) ∧
    ∃ K₃ : ℝ, 0 < K₃ ∧ ∀ d : ℕ, 2 ≤ d →
      |(c (d + 3) d : ℝ) /
        (((1 + invTribonacci) / 4) * ((d + 2).factorial : ℝ) / galeSingularity ^ (d + 3)) -
        (1 + galeSingularity / ((d : ℝ) + 3))| ≤ K₃ / ((d : ℝ) + 3) ^ 2 :=
  ⟨q11, q07, q0l⟩

/-- Limiting `Poisson(x_*)` distribution of the number of pyramid apices in a uniformly random
labelled `(d + 3)`-vertex `d`-polytope (`exp (-x_*) = 1 / (1 + u_*) = simplicialRatioPrefactor`). -/
theorem corank_three_poisson_apex_distribution (z : ℕ) :
    Filter.Tendsto (fun d : ℕ => (cWithApexCount (d + 3) d z : ℝ) / (c (d + 3) d : ℝ))
      Filter.atTop (nhds (simplicialRatioPrefactor * galeSingularity ^ z / (z.factorial : ℝ))) :=
  q1q z

/-- Sharp second-order asymptotic expansion, leading asymptotic equivalence, and `d`-th root decay
rate `rho_* = log (1 + u_*) / log 2` for the simplicial proportion `c_s(d + 3, d) / c(d + 3, d)`. -/
theorem corank_three_proportion_second_order_asymptotic :
    (∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 2 ≤ d →
      |((cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ)) /
        (simplicialRatioPrefactor * simplicialRatioBase ^ (d + 3)) -
        (1 - galeSingularity / ((d : ℝ) + 3))| ≤ K / ((d : ℝ) + 3) ^ 2) ∧
    Filter.Tendsto (fun d : ℕ =>
      ((cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ)) /
        (simplicialRatioPrefactor * simplicialRatioBase ^ (d + 3)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun d : ℕ =>
      ((cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ)) ^ (1 / (d : ℝ)))
      Filter.atTop (nhds simplicialRatioBase) :=
  q0a

/-- Main resolution of MathOverflow question 352267 in the labelled model: the proportion
`c_s(d + 3, d) / c(d + 3, d)` of combinatorial types of simplicial `d`-polytopes among all
full-dimensional convex `d`-polytopes on `d + 3` labelled vertices tends to `0` as `d -> infty`. -/
theorem corank_three_proportion_tendsto_zero :
    Filter.Tendsto (fun d : ℕ => (cs (d + 3) d : ℝ) / (c (d + 3) d : ℝ))
      Filter.atTop (nhds 0) :=
  q0V

end Mathoverflow352267

theorem OMA.solution : type_of% @OMA.S_mo_352267.main :=
  Mathoverflow352267.corank_three_proportion_tendsto_zero
