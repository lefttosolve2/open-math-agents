import OMAStatements.S_mo_368145

/-! A counterexample for Asaf Shachar's question on conjugacy to the inverse.
The affine map cycles the vertices of a scalene triangle. The map has distinct reciprocal
singular values, but the triangle admits only the identity isometry into itself.
Credit to Asaf Shachar for the question and conjectured answer and to Aryan-Poonacha for
the registered Lean statement and its account of the counterexample. -/

/-! Rigidity of a scalene open triangle for Asaf Shachar's question, formalized on the
desk by Aryan-Poonacha. An isometric self-embedding must preserve the longest side. -/

open Set
namespace Scalene368145

abbrev E := EuclideanSpace ℝ (Fin 2)

def U : Set E := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0+p 1/2<1}

private def K : Set E := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0+p 1/2≤1}

private def pt (a b : ℝ) : E := WithLp.toLp 2 ![a,b]

private theorem eq_pt {p : E} {a b : ℝ} (h : p 0 = a) (k : p 1 = b) : p = pt a b := by
  ext i; fin_cases i
  · exact h
  · exact k

private theorem K_closed : IsClosed K := by
  change IsClosed ({p : E | 0 ≤ p 0} ∩ ({p : E | 0 ≤ p 1} ∩ {p : E | p 0 + p 1/2 ≤ 1}))
  exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
     (isClosed_le ((PiLp.continuous_apply 2 _ 0).add
       ((PiLp.continuous_apply 2 _ 1).div_const 2)) continuous_const))

private theorem closureU : closure U = K := by
  have hu : U ⊆ K := fun _ hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  apply subset_antisymm (closure_minimal hu K_closed)
  intro x hx
  let y := pt (1/4) (1/4)
  apply closure_mono (s := openSegment ℝ x y) (t := U) ?_
    (segment_subset_closure_openSegment (left_mem_segment ℝ x y))
  rintro z ⟨a,b,ha,hb,hab,rfl⟩
  obtain ⟨hx0,hx1,hx2⟩ := hx
  change 0 < a*x 0+b*(1/4) ∧ 0 < a*x 1+b*(1/4) ∧
    (a*x 0+b*(1/4))+(a*x 1+b*(1/4))/2<1
  refine ⟨by positivity,by positivity,?_⟩
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx2)]

private theorem sqDist (x y : E) : dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private theorem fixed_distance (φ : AffineIsometry ℝ E E) (x y : E) :
    (φ x 0 - φ y 0)^2 + (φ x 1 - φ y 1)^2 = (x 0-y 0)^2+(x 1-y 1)^2 := by
  rw [← sqDist, ← sqDist, φ.dist_map]

private theorem diameter {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (hd : (x 0-y 0)^2 + (x 1-y 1)^2 = 5) :
    (x = pt 1 0 ∧ y = pt 0 2) ∨ (x = pt 0 2 ∧ y = pt 1 0) := by
  obtain ⟨hx0,hx1,hx2⟩ := hx
  obtain ⟨hy0,hy1,hy2⟩ := hy
  have ux : x 0 ≤ 1 := by linarith
  have uy : y 0 ≤ 1 := by linarith
  have vx : x 1 ≤ 2 := by linarith
  have vy : y 1 ≤ 2 := by linarith
  have h₁ : (x 0-y 0)^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-(x 0-y 0) by linarith) (show 0 ≤ 1+(x 0-y 0) by linarith)]
  have h₂ : (x 1-y 1)^2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 2-(x 1-y 1) by linarith) (show 0 ≤ 2+(x 1-y 1) by linarith)]
  have hxsign : (x 0-y 0-1)*(x 0-y 0+1)=0 := by nlinarith
  have hysign : (x 1-y 1-2)*(x 1-y 1+2)=0 := by nlinarith
  rcases mul_eq_zero.mp hxsign with h|h <;> rcases mul_eq_zero.mp hysign with k|k
  · exfalso; linarith
  · exact Or.inl ⟨eq_pt (by linarith) (by linarith), eq_pt (by linarith) (by linarith)⟩
  · exact Or.inr ⟨eq_pt (by linarith) (by linarith), eq_pt (by linarith) (by linarith)⟩
  · exfalso; linarith

theorem rigid (φ : AffineIsometry ℝ E E) (h : MapsTo φ U U) : ∀ x, φ x = x := by
  have hK := h.closure_of_continuousOn φ.continuous.continuousOn
  rw [closureU] at hK
  let A := pt 0 0; let B := pt 1 0; let C := pt 0 2
  have fa : φ A ∈ K := hK (by norm_num [A,pt,K])
  have fb : φ B ∈ K := hK (by norm_num [B,pt,K])
  have fc : φ C ∈ K := hK (by norm_num [C,pt,K])
  have ab := fixed_distance φ A B
  have ac := fixed_distance φ A C
  have bc := fixed_distance φ B C
  change _ = (0-1 : ℝ)^2+(0-0)^2 at ab
  change _ = (0-0 : ℝ)^2+(0-2)^2 at ac
  change _ = (1-0 : ℝ)^2+(0-2)^2 at bc
  norm_num at ab ac bc
  obtain ⟨fa0,fa1,fa2⟩ := fa
  rcases diameter fb fc bc with ⟨hB,hC⟩|⟨hB,hC⟩
  · change φ B = B at hB
    change φ C = C at hC
    rw [hB] at ab; rw [hC] at ac
    change (φ A 0-1)^2+(φ A 1-0)^2=1 at ab
    change (φ A 0-0)^2+(φ A 1-2)^2=4 at ac
    have lin : φ A 0 = 2*φ A 1 := by nlinarith
    rw [lin] at ab
    have hfac : φ A 1 * (5*φ A 1-4)=0 := by nlinarith
    have hA : φ A = A := by
      rcases mul_eq_zero.mp hfac with h0|h0
      · exact eq_pt (by linarith) h0
      · exfalso; linarith
    intro x
    have xa := fixed_distance φ x A
    have xb := fixed_distance φ x B
    have xc := fixed_distance φ x C
    rw [hA] at xa; rw [hB] at xb; rw [hC] at xc
    change (φ x 0-0)^2+(φ x 1-0)^2=(x 0-0)^2+(x 1-0)^2 at xa
    change (φ x 0-1)^2+(φ x 1-0)^2=(x 0-1)^2+(x 1-0)^2 at xb
    change (φ x 0-0)^2+(φ x 1-2)^2=(x 0-0)^2+(x 1-2)^2 at xc
    ext i; fin_cases i
    · change φ x 0 = x 0; nlinarith
    · change φ x 1 = x 1; nlinarith
  · rw [hB] at ab; rw [hC] at ac
    change (φ A 0-0)^2+(φ A 1-2)^2=1 at ab
    change (φ A 0-1)^2+(φ A 1-0)^2=4 at ac
    have lin : φ A 0 = 2*φ A 1-3 := by nlinarith
    rw [lin] at ab
    have hfac : (5*φ A 1-6)*(φ A 1-2)=0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0|h0 <;> exfalso <;> linarith

end Scalene368145

open Set Polynomial
open scoped ContDiff Matrix
noncomputable section
namespace TriangleMap
abbrev E := EuclideanSpace ℝ (Fin 2)
def U : Set E := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 / 2 < 1}
def vec (a b : ℝ) : E := WithLp.toLp 2 ![a,b]
def lin : E →L[ℝ] E := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap).comp
  (ContinuousLinearMap.pi ![-EuclideanSpace.proj 0 - (1/2 : ℝ) • EuclideanSpace.proj 1,
    (2 : ℝ) • EuclideanSpace.proj 0])
def f (p : E) := lin p + vec 1 0
def g (p : E) := f (f p)
@[simp] theorem lin_zero (p : E) : lin p 0 = -p 0 - (1/2) * p 1 := rfl
@[simp] theorem lin_one (p : E) : lin p 1 = 2 * p 0 := rfl
@[simp] theorem f_zero (p : E) : f p 0 = -p 0 - (1/2) * p 1 + 1 := rfl
@[simp] theorem f_one (p : E) : f p 1 = 2 * p 0 := by change 2*p 0 + 0 = _; ring
theorem fp (p : E) : f (f (f p)) = p := by
  ext i
  fin_cases i <;> simp <;> ring
theorem maps : MapsTo f U U := by
  intro x hx
  obtain ⟨ha,hb,hc⟩ := hx
  change 0 < f x 0 ∧ 0 < f x 1 ∧ f x 0 + f x 1 / 2 < 1
  simp only [f_zero,f_one]
  exact ⟨by linarith,by linarith,by linarith⟩
theorem smooth : ContDiff ℝ ∞ f := lin.contDiff.add contDiff_const
theorem deriv (x : E) : fderiv ℝ f x = lin := (lin.hasFDerivAt.add_const _).fderiv
def small : ℝ := (Real.sqrt 29 - Real.sqrt 13)/4
def large : ℝ := (Real.sqrt 29 + Real.sqrt 13)/4
theorem svals : 0 < small ∧ small < large ∧ small*large = 1 ∧ small^2+large^2=21/4 := by
  have a := Real.sq_sqrt (show (0:ℝ) ≤ 29 by norm_num)
  have b := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have c : Real.sqrt 13 < Real.sqrt 29 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have d : 0 < Real.sqrt 13 := Real.sqrt_pos.2 (by norm_num)
  dsimp [small,large]
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
theorem charpoly (x : E) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => fderiv ℝ f x (EuclideanSpace.single j (1:ℝ)) i
    (A.transpose*A).charpoly = (Polynomial.X - Polynomial.C (small^2)) *
      (Polynomial.X - Polynomial.C (large^2)) := by
  dsimp only
  rw [deriv, Matrix.charpoly_fin_two]
  have sum := svals.2.2.2
  have prod : small^2*large^2 = 1 := by rw [← mul_pow,svals.2.2.1,one_pow]
  have p1 := congrArg (Polynomial.C : ℝ → ℝ[X]) sum
  have p2 := congrArg (Polynomial.C : ℝ → ℝ[X]) prod
  simp only [map_add, map_mul, map_one] at p1 p2
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1/2; 2, 0]
  have hA : (fun (i j : Fin 2) => lin (EuclideanSpace.single j (1:ℝ)) i) = A := by
    funext i j
    fin_cases i <;> fin_cases j
    · change -(1:ℝ) - (1/2)*0 = -1
      norm_num
    · change -(0:ℝ) - (1/2)*1 = -1/2
      norm_num
    · change (2:ℝ)*1 = 2
      norm_num
    · change (2:ℝ)*0 = 0
      norm_num
  rw [hA]
  have ht : (A.transpose*A).trace = 21/4 := by
    norm_num [A, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have hd : (A.transpose*A).det = 1 := by
    norm_num [A, Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  rw [ht, hd, Polynomial.C_1]
  linear_combination (Polynomial.X : ℝ[X])*p1 - p2

end TriangleMap

open Set TriangleMap
open scoped ContDiff

namespace TriangleMap
theorem openU : IsOpen U := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt continuous_const h1).inter (isOpen_lt (h0.add (h1.div_const _)) continuous_const))

theorem connU : IsConnected U := by
  apply Convex.isConnected
  · intro x hx y hy a b ha hb hab
    obtain ⟨x0,x1,xs⟩ := hx
    obtain ⟨y0,y1,ys⟩ := hy
    change 0 < a*x 0+b*y 0 ∧ 0 < a*x 1+b*y 1 ∧ a*x 0+b*y 0+(a*x 1+b*y 1)/2<1
    rcases eq_or_lt_of_le ha with haz | hap
    · have haz' : a=0 := haz.symm
      have hb' : b=1 := by linarith
      simpa [haz',hb'] using And.intro y0 (And.intro y1 ys)
    · refine ⟨by positivity,by positivity,?_⟩
      nlinarith [mul_lt_mul_of_pos_left xs hap, mul_le_mul_of_nonneg_left ys.le hb]
  · exact ⟨vec (1/4) (1/4), by change 0<(1/4:ℝ) ∧ 0<(1/4:ℝ) ∧ 1/4+(1/4)/2<(1:ℝ); norm_num⟩

theorem boundedU : Bornology.IsBounded U := by
  apply (show Bornology.IsBounded (Metric.closedBall (0:E) 3) from Metric.isBounded_closedBall).subset
  intro x hx
  obtain ⟨a,b,c⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  apply (Real.sqrt_le_iff).2
  refine ⟨by norm_num,?_⟩
  have h0 : x 0 ≤ 1 := by linarith
  have h1 : x 1 ≤ 2 := by linarith
  nlinarith [sq_le_sq' (by linarith : -(1:ℝ) ≤ x 0) h0, sq_le_sq' (by linarith : -(2:ℝ) ≤ x 1) h1]
end TriangleMap

theorem OMA.solution : type_of% @OMA.S_mo_368145.main := by
  intro h
  obtain ⟨φ,ψ,hφ,hψ,heq⟩ := h U small large f g openU connU boundedU svals.1 svals.2.1
    svals.2.2.1 maps (maps.comp maps) (fun x _ => fp x) (fun x _ => fp x)
    smooth.contDiffOn (smooth.comp smooth).contDiffOn (fun x _ => charpoly x)
  let p := vec (1/4) (1/4)
  have hp : p ∈ U := by change 0<(1/4:ℝ) ∧ 0<(1/4:ℝ) ∧ 1/4+(1/4)/2<(1:ℝ); norm_num
  have eq := heq p hp
  rw [Scalene368145.rigid ψ hψ p, Scalene368145.rigid φ hφ] at eq
  have first := congrArg (fun x : E => x 0) eq
  change f p 0 = f (f p) 0 at first
  simp only [f_zero,f_one] at first
  norm_num [p,vec] at first
