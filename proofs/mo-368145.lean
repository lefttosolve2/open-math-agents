import OMAStatements.S_mo_368145
import Mathlib

/-!
Source: https://mathoverflow.net/questions/368145
The construction below certifies the full registered counterexample by an explicit affine map.
From the November 2026 asternberg proof archive. Submitted for the length comparison only.
-/

/-!
# A triangle whose affine three-cycle has no isometric inverse conjugation

MathOverflow 368145, formalized by @Aryan-Poonacha. The affine map cycles the
vertices (0,0), (1,0), and (0,2). Their longest edge is unique. Its endpoints
cannot be swapped by an isometry into the triangle, because the origin would
then have incompatible distances to those endpoints. The derivative is a
constant matrix of determinant one with two distinct singular values.
-/

noncomputable section
namespace TriangleCycle
open Set
open scoped ContDiff
abbrev E := EuclideanSpace ℝ (Fin 2)
def pt (x y : ℝ) : E := WithLp.toLp 2 ![x,y]
@[simp] lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl
lemma ext2 {a b : E} (hx : a 0 = b 0) (hy : a 1 = b 1) : a = b := by
  ext i
  fin_cases i <;> assumption
def U : Set E := {p | 0 < p 0 ∧ 0 < p 1 ∧ 2 * p 0 + p 1 < 2}
def T : Set E := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 2 * p 0 + p 1 ≤ 2}
lemma cproj (i : Fin 2) : Continuous (fun p : E => p i) := (EuclideanSpace.proj i).continuous
lemma uopen : IsOpen U :=
  (isOpen_lt continuous_const (cproj 0)).inter ((isOpen_lt continuous_const (cproj 1)).inter
    (isOpen_lt ((continuous_const.mul (cproj 0)).add (cproj 1)) continuous_const))
lemma tclosed : IsClosed T :=
  (isClosed_le continuous_const (cproj 0)).inter ((isClosed_le continuous_const (cproj 1)).inter
    (isClosed_le ((continuous_const.mul (cproj 0)).add (cproj 1)) continuous_const))
lemma uconv : Convex ℝ U := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx,hy',hz⟩ := hx
  obtain ⟨hx',hy,hz'⟩ := hy
  change 0 < a * x 0 + b * y 0 ∧ 0 < a * x 1 + b * y 1 ∧
    2 * (a * x 0 + b * y 0) + (a * x 1 + b * y 1) < 2
  rcases eq_or_lt_of_le ha with rfl | ha
  · norm_num at hab
    simpa [hab] using And.intro hx' (And.intro hy hz')
  · refine ⟨by positivity, by positivity, ?_⟩
    nlinarith [mul_pos ha (sub_pos.mpr hz), mul_nonneg hb (sub_nonneg.mpr hz'.le)]
lemma uconn : IsConnected U := uconv.isConnected ⟨pt (1/4) (1/4), by norm_num [U]⟩
lemma ut : U ⊆ T := fun _ ⟨hx, hy, hz⟩ => ⟨hx.le, hy.le, hz.le⟩
lemma clos : closure U = T := by
  refine le_antisymm (closure_minimal ut tclosed) ?_
  intro p hp
  obtain ⟨hx,hy,hz⟩ := hp
  let c := pt (1/4) (1/4)
  apply closure_mono (s := openSegment ℝ p c) ?_ (segment_subset_closure_openSegment (left_mem_segment ℝ p c))
  rintro z ⟨a,b,ha,hb,hab,rfl⟩
  change 0 < a * p 0 + b * (1/4) ∧ 0 < a * p 1 + b * (1/4) ∧
    2 * (a * p 0 + b * (1/4)) + (a * p 1 + b * (1/4)) < 2
  refine ⟨by positivity, by positivity, ?_⟩
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hz)]
lemma ubdd : Bornology.IsBounded U := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨3, fun z hz => ?_⟩
  obtain ⟨hx,hy,hxy⟩ := ut hz
  have hx' : z 0 ≤ 1 := by linarith
  have hy' : z 1 ≤ 2 := by linarith
  have h := EuclideanSpace.norm_sq_eq z
  rw [Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  nlinarith [sq_nonneg (‖z‖-3), mul_nonneg hx (sub_nonneg.mpr hx'), mul_nonneg hy (sub_nonneg.mpr hy')]
def L : E →L[ℝ] E :=
  ({toFun := fun p => pt (-(p 0) - p 1/2) (2*p 0)
    map_add' := by intro x y; apply ext2 <;> simp [pt] <;> ring
    map_smul' := by intro a x; apply ext2 <;> simp [pt] <;> ring} : E →ₗ[ℝ] E).toContinuousLinearMap
def f (p : E) : E := pt 1 0 + L p
def g (p : E) := f (f p)
@[simp] lemma f0 (p : E) : f p 0 = 1 + (-p 0 - p 1 / 2) := rfl
@[simp] lemma f1 (p : E) : f p 1 = 2*p 0 := by change (0:ℝ) + 2*p 0 = 2*p 0; ring
lemma fff (p : E) : f (f (f p)) = p := by apply ext2 <;> simp <;> ring
lemma fmaps : MapsTo f U U := by
  intro p hp
  rcases hp with ⟨hx,hy,hz⟩
  simp only [U, mem_ofPred_eq, f0, f1]
  exact ⟨by linarith, by linarith, by linarith⟩
lemma fsmooth : ContDiff ℝ ∞ f := contDiff_const.add L.contDiff
lemma fder (p : E) : fderiv ℝ f p = L := by
  exact (L.hasFDerivAt.const_add (pt 1 0)).fderiv
end TriangleCycle

namespace TriangleCycle
open Set
lemma dsq (x y : E) : dist x y ^ 2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]
lemma vertices {x y : E} (hx : x ∈ T) (hy : y ∈ T) (hd : dist x y ^ 2 = 5) :
    (x = pt 1 0 ∧ y = pt 0 2) ∨ (y = pt 1 0 ∧ x = pt 0 2) := by
  obtain ⟨hx0,hx1,hx2⟩ := hx
  obtain ⟨hy0,hy1,hy2⟩ := hy
  rw [dsq] at hd
  have h₀ : (x 0 - y 0)^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + (x 0 - y 0) by linarith) (show 0 ≤ 1 - (x 0 - y 0) by linarith)]
  have h₁ : (x 1 - y 1)^2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 + (x 1 - y 1) by linarith) (show 0 ≤ 2 - (x 1 - y 1) by linarith)]
  have pm : (x 0-y 0-1)*(x 0-y 0+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp pm with hp | hm
  · have x₀ : x 0 = 1 := by linarith
    have x₁ : x 1 = 0 := by linarith
    have y₀ : y 0 = 0 := by linarith
    have y₁ : y 1 = 2 := by
      rw [x₀,x₁,y₀] at hd
      nlinarith
    exact Or.inl ⟨ext2 x₀ x₁, ext2 y₀ y₁⟩
  · have y₀ : y 0 = 1 := by linarith
    have y₁ : y 1 = 0 := by linarith
    have x₀ : x 0 = 0 := by linarith
    have x₁ : x 1 = 2 := by
      rw [x₀,y₁,y₀] at hd
      nlinarith
    exact Or.inr ⟨ext2 y₀ y₁, ext2 x₀ x₁⟩
lemma rigid (φ : AffineIsometry ℝ E E) (hφ : MapsTo φ U U) : φ (pt 1 0) = pt 1 0 ∧ φ (pt 0 2) = pt 0 2 := by
  have hc := hφ.closure φ.continuous
  rw [clos] at hc
  have ho := hc (show pt 0 0 ∈ T by norm_num [T])
  have hb := hc (show pt 1 0 ∈ T by norm_num [T])
  have hq := hc (show pt 0 2 ∈ T by norm_num [T])
  have hdist (x y : E) : dist (φ x) (φ y) = dist x y := φ.isometry.dist_eq _ _
  have hbc : dist (φ (pt 1 0)) (φ (pt 0 2)) ^ 2 = 5 := by rw [hdist, dsq]; norm_num
  rcases vertices hb hq hbc with ok | ⟨hs,ht⟩
  · exact ok
  · exfalso
    let z := φ (pt 0 0)
    obtain ⟨hx,hy,hxy⟩ : z ∈ T := ho
    have h1 : dist z (pt 0 2) ^ 2 = 1 := by rw [← ht, hdist, dsq]; norm_num
    have h2 : dist z (pt 1 0) ^ 2 = 4 := by rw [← hs, hdist, dsq]; norm_num
    simp [dsq] at h1 h2
    have h : z 0 = 2*z 1-3 := by nlinarith
    rw [h] at h1
    have eq : (z 1-2)*(5*z 1-6) = 0 := by nlinarith
    rcases mul_eq_zero.mp eq with hl | hr <;> linarith
end TriangleCycle

namespace TriangleCycle
open Set
def small : ℝ := (Real.sqrt 29 - Real.sqrt 13)/4
def large : ℝ := (Real.sqrt 29 + Real.sqrt 13)/4
lemma small_pos : 0 < small := by
  have h : Real.sqrt 13 < Real.sqrt 29 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold small
  linarith
lemma small_lt : small < large := by
  have h : 0 < Real.sqrt 13 := by positivity
  unfold small large
  linarith
lemma prod_sl : small * large = 1 := by
  unfold small large
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤29), Real.sq_sqrt (by norm_num : (0:ℝ)≤13)]
lemma sum_sl : small ^ 2 + large ^ 2 = 21/4 := by
  unfold small large
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤29), Real.sq_sqrt (by norm_num : (0:ℝ)≤13)]
lemma matrix_f (x : E) :
  (fun i j : Fin 2 => fderiv ℝ f x (EuclideanSpace.single j (1:ℝ)) i) =
    (!![-1, -(1/2); 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [fder]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [L, pt, EuclideanSpace.single_apply]
lemma spectral (x : E) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => fderiv ℝ f x (EuclideanSpace.single j 1) i
    (A.transpose * A).charpoly = (Polynomial.X - Polynomial.C (small^2))*(Polynomial.X-Polynomial.C (large^2)) := by
  dsimp only
  rw [matrix_f, Matrix.charpoly_fin_two]
  have ht : (((!![-1, -(1/2); 2, 0] : Matrix (Fin 2) (Fin 2) ℝ).transpose * !![-1, -(1/2); 2, 0]).trace = 21/4) := by
    norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply]
  have hd : (((!![-1, -(1/2); 2, 0] : Matrix (Fin 2) (Fin 2) ℝ).transpose * !![-1, -(1/2); 2, 0]).det = 1) := by
    norm_num [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [ht, hd, ← sum_sl]
  have hp : small^2 * large^2 = 1 := by rw [← mul_pow, prod_sl]; norm_num
  rw [← hp, map_add, map_mul]
  ring
end TriangleCycle

open Set TriangleCycle
theorem OMA.solution : type_of% @OMA.S_mo_368145.main := by
  intro h
  obtain ⟨φ, ψ, hφ, hψ, he⟩ := h U small large f g uopen uconn ubdd small_pos small_lt prod_sl
    fmaps (fmaps.comp fmaps) (fun x _ => fff x) (fun x _ => fff x)
    fsmooth.contDiffOn (fsmooth.comp fsmooth).contDiffOn (fun x _ => spectral x)
  have hcl : EqOn (fun x => φ (f (ψ x))) g (closure U) :=
    Set.EqOn.closure (fun x hx => he x hx) (φ.continuous.comp (fsmooth.continuous.comp ψ.continuous))
      (fsmooth.continuous.comp fsmooth.continuous)
  have hb : pt 1 0 ∈ closure U := by rw [clos]; norm_num [T]
  have h1 := hcl hb
  obtain ⟨_,hφC⟩ := rigid φ hφ
  obtain ⟨hψB,_⟩ := rigid ψ hψ
  have fb : f (pt 1 0) = pt 0 2 := by apply ext2 <;> norm_num
  have fc : f (pt 0 2) = pt 0 0 := by apply ext2 <;> norm_num
  change φ (f (ψ (pt 1 0))) = f (f (pt 1 0)) at h1
  rw [hψB,fb,fc,hφC] at h1
  have := congrArg (fun v : E => v 1) h1
  norm_num at this
