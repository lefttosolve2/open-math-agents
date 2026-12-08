import Mathlib

/-!
# The union of slice John ellipses can fail convexity

This file formalizes question (2) from MathOverflow 497237.
Ivan Izmestiev gave the tetrahedron counterexample in a comment on July 5, 2025.
We use two strictly interior points so all the ellipsoids are open and both
endpoint sections are nondegenerate. An explicit determinant bound proves
area maximality against every translated and rotated competitor.

The three definitions below are reproduced from the Apache-2.0-licensed
Left to Solve statement by @lucataco at
https://github.com/lefttosolve2/open-math-agents/blob/46bcb3799df3fe8585a2f5ef2bcc1a6f8ddec8a0/statements/mo-497237.lean .
Original discussion: https://mathoverflow.net/questions/497237 .
-/

namespace OMA.S_mo_497237

open MeasureTheory

/-- The slice `Ω_t = {x | (x, t) ∈ Ω}` of a subset `Ω` of `ℝ^n × ℝ`. -/
def slice {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (x, t) ∈ Ω}

/-- An ellipsoid in `ℝ^n`: the image of the open unit ball under an invertible affine map. -/
def IsEllipsoid {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
    E = (fun x => c + A x) '' Metric.ball 0 1

/-- `E` is a John ellipsoid of `K`: an ellipsoid of maximal volume contained in `K`. -/
def IsJohnEllipsoid {n : ℕ} (K E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsEllipsoid E ∧ E ⊆ K ∧
    ∀ E' : Set (EuclideanSpace ℝ (Fin n)), IsEllipsoid E' → E' ⊆ K → volume E' ≤ volume E

end OMA.S_mo_497237

open MeasureTheory

namespace JohnRect

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def rect (a b : ℝ) : Set Plane := {p | |p 0| < a ∧ |p 1| < b}

def ellipse (a b : ℝ) : Set Plane := {p | (p 0 / a)^2 + (p 1 / b)^2 < 1}

private def v (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
private theorem v0 (x y : ℝ) : v x y 0 = x := rfl
private theorem v1 (x y : ℝ) : v x y 1 = y := rfl

private theorem ball_iff (p : Plane) :
    p ∈ Metric.ball 0 1 ↔ p 0 ^ 2 + p 1 ^ 2 < 1 := by
  simp [EuclideanSpace.ball_zero_eq _ zero_le_one, Fin.sum_univ_two]

private def scaleMap (a b : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun z := v (a * z 0) (b * z 1)
  map_add' p q := by
    ext i
    fin_cases i <;> simp [v, mul_add]
  map_smul' r p := by
    ext i
    fin_cases i <;> simp [v, mul_left_comm]

private noncomputable abbrev basis2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private theorem basis0 : basis2 0 = v 1 0 := by
  ext i
  fin_cases i <;> simp [basis2, OrthonormalBasis.coe_toBasis, v]

private theorem basis1 : basis2 1 = v 0 1 := by
  ext i
  fin_cases i <;> simp [basis2, OrthonormalBasis.coe_toBasis, v]

private theorem det2 (L : Plane →ₗ[ℝ] Plane) :
    LinearMap.det L = L (v 1 0) 0 * L (v 0 1) 1 - L (v 0 1) 0 * L (v 1 0) 1 := by
  rw [← LinearMap.det_toMatrix basis2, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, basis0, basis1]
  rfl

private theorem scaleDet (a b : ℝ) : LinearMap.det (scaleMap a b) = a * b := by
  rw [det2]
  simp [scaleMap, v0, v1]

private theorem scaleImage {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipse a b = (scaleMap a b) '' Metric.ball 0 1 := by
  ext p
  constructor
  · intro hp
    refine ⟨v (p 0 / a) (p 1 / b), (ball_iff _).2 hp, ?_⟩
    ext i
    fin_cases i <;> simp [scaleMap, v] <;> field_simp
  · rintro ⟨z, hz, rfl⟩
    change (a * z 0 / a)^2 + (b * z 1 / b)^2 < 1
    simpa [ha.ne', hb.ne'] using (ball_iff z).1 hz

private theorem affineVolume (c : Plane) (L : Plane →ₗ[ℝ] Plane) (S : Set Plane) :
    volume ((fun z => c + L z) '' S) = ENNReal.ofReal |LinearMap.det L| * volume S := by
  have h : (fun z => c + L z) '' S = (fun y => c + y) '' (L '' S) := by rw [Set.image_image]
  rw [h, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap]

private theorem coordForm (L : Plane →ₗ[ℝ] Plane) (x y : ℝ) (i : Fin 2) :
    L (v x y) i = x * L (v 1 0) i + y * L (v 0 1) i := by
  have he : v x y = x • v 1 0 + y • v 0 1 := by
    ext j
    fin_cases j <;> simp [v]
  rw [he, map_add, map_smul, map_smul]
  rfl

private theorem row_bound {u v' c w : ℝ} (hw : 0 < w)
    (h : ∀ x y : ℝ, x^2 + y^2 < 1 → |c + (x*u + y*v')| < w) :
    u^2 + v'^2 ≤ w^2 := by
  by_contra! hn
  let d := Real.sqrt (u^2 + v'^2)
  have hd2 : d^2 = u^2 + v'^2 := Real.sq_sqrt (by positivity)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd : w < d := by nlinarith
  have hdpos : 0 < d := hw.trans hd
  let s := (w / d + 1) / 2
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : s < 1 := by
    dsimp [s]
    have := (div_lt_one hdpos).2 hd
    linarith
  have hnorm : (s * u / d)^2 + (s * v' / d)^2 = s^2 := by
    field_simp
    nlinarith only [hd2, congrArg (fun q : ℝ => s^2 * q) hd2]
  have heval : (s*u/d)*u + (s*v'/d)*v' = s*d := by
    field_simp
    nlinarith only [hd2, congrArg (fun q : ℝ => s * q) hd2]
  have hplus := (abs_lt.mp (h (s*u/d) (s*v'/d) (by rw [hnorm]; nlinarith))).2
  have hminus := (abs_lt.mp (h (-(s*u/d)) (-(s*v'/d)) (by
    simpa only [neg_sq] using hnorm.trans_lt (by nlinarith)))).1
  have hsd : s * d = (w+d)/2 := by dsimp [s]; field_simp
  linarith

private theorem coord_lt {x a : ℝ} (ha : 0 < a) (hx : (x/a)^2 < 1) : |x| < a := by
  have h : |x/a| < 1 := by
    have hsq := sq_abs (x/a)
    nlinarith [abs_nonneg (x/a)]
  rwa [abs_div, abs_of_pos ha, div_lt_one ha] at h

theorem ellipse_john {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    OMA.S_mo_497237.IsJohnEllipsoid (rect a b) (ellipse a b) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨0, LinearMap.equivOfDetNeZero (scaleMap a b) (by rw [scaleDet]; positivity), ?_⟩
    simpa using scaleImage ha hb
  · intro z hz
    change (z 0 / a)^2 + (z 1 / b)^2 < 1 at hz
    exact ⟨coord_lt ha (by nlinarith [sq_nonneg (z 1 / b)]),
      coord_lt hb (by nlinarith [sq_nonneg (z 0 / a)])⟩
  · rintro _ ⟨c, A, rfl⟩ hsub
    let L := A.toLinearMap
    let u := L (v 1 0) 0
    let s := L (v 0 1) 0
    let t := L (v 1 0) 1
    let w := L (v 0 1) 1
    have hc (x y : ℝ) (hxy : x^2+y^2 < 1) :
        c + L (v x y) ∈ rect a b := hsub ⟨_, (ball_iff _).2 hxy, rfl⟩
    have hrow0 : u^2+s^2 ≤ a^2 := row_bound (c := c 0) ha fun x y h => by
      change |c 0 + (x * L (v 1 0) 0 + y * L (v 0 1) 0)| < a
      rw [← coordForm]
      exact (hc x y h).1
    have hrow1 : t^2+w^2 ≤ b^2 := row_bound (c := c 1) hb fun x y h => by
      change |c 1 + (x * L (v 1 0) 1 + y * L (v 0 1) 1)| < b
      rw [← coordForm]
      exact (hc x y h).2
    have hab : (u^2+s^2)*(t^2+w^2) ≤ a^2*b^2 :=
      mul_le_mul hrow0 hrow1 (by positivity) (by positivity)
    have hdet : |LinearMap.det L| ≤ a*b := by
      rw [det2]
      change |u*w-s*t| ≤ a*b
      have hs : (u*w-s*t)^2 ≤ (a*b)^2 := by nlinarith only [hab, sq_nonneg (u*t+s*w)]
      nlinarith only [hs, sq_abs (u*w-s*t), abs_nonneg (u*w-s*t), mul_pos ha hb]
    have hvol := affineVolume c L (Metric.ball 0 1)
    change volume ((fun z => c + L z) '' Metric.ball 0 1) ≤ volume (ellipse a b)
    rw [hvol, scaleImage ha hb, Measure.addHaar_image_linearMap, scaleDet, abs_of_pos (mul_pos ha hb)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hdet) _

end JohnRect

namespace JohnSlices

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The horizontal section at height t has half-widths 1 + t and 2 - t. -/
def body : Set (Plane × ℝ) :=
  {z | |z.1 0| < 1 + z.2 ∧ |z.1 1| < 2 - z.2}

def sectionEllipse (t : ℝ) : Set Plane :=
  {p | (p 0 / (1 + t))^2 + (p 1 / (2 - t))^2 < 1}

def heights : Set ℝ := Set.Ioo (-1) 2

def tube : Set (Plane × ℝ) :=
  {z | z.2 ∈ heights ∧ z.1 ∈ sectionEllipse z.2}

theorem body_isOpen : IsOpen body := by
  apply IsOpen.inter
  · exact isOpen_lt (f := fun z : Plane × ℝ => |z.1 0|) (g := fun z => 1 + z.2)
      (by fun_prop) (by fun_prop)
  · exact isOpen_lt (f := fun z : Plane × ℝ => |z.1 1|) (g := fun z => 2 - z.2)
      (by fun_prop) (by fun_prop)

private theorem abs_combo_lt {x y r s a b : ℝ} (hx : |x| < r) (hy : |y| < s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    |a*x + b*y| < a*r + b*s := by
  calc
    _ ≤ |a*x| + |b*y| := abs_add_le _ _
    _ = a*|x| + b*|y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < _ := by
      obtain h | h := ha.eq_or_lt
      · subst a
        simp_all
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h)
          (mul_le_mul_of_nonneg_left hy.le hb)

theorem body_convex : Convex ℝ body := by
  intro z hz w hw a b ha hb hab
  rcases hz with ⟨hz₀, hz₁⟩
  rcases hw with ⟨hw₀, hw₁⟩
  constructor
  · change |a * z.1 0 + b * w.1 0| < 1 + (a*z.2 + b*w.2)
    linarith only [abs_combo_lt hz₀ hw₀ ha hb hab, hab]
  · change |a * z.1 1 + b * w.1 1| < 2 - (a*z.2 + b*w.2)
    linarith only [abs_combo_lt hz₁ hw₁ ha hb hab, hab]

theorem slice_nonempty_iff (t : ℝ) :
    (∃ p : Plane, (p,t) ∈ body) ↔ t ∈ heights := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hx,hy⟩ := hp
    change -1 < t ∧ t < 2
    constructor
    · linarith [abs_nonneg (p 0)]
    · linarith [abs_nonneg (p 1)]
  · rintro ⟨hl,hr⟩
    refine ⟨0, ?_⟩
    change |(0 : ℝ)| < 1 + t ∧ |(0 : ℝ)| < 2 - t
    rw [abs_zero]
    constructor <;> linarith

private noncomputable def leftPoint : Plane × ℝ := (!₂[2/5, 9/5], 0)
private noncomputable def rightPoint : Plane × ℝ := (!₂[9/5, 2/5], 1)

theorem tube_nonconvex : ¬ Convex ℝ tube := by
  intro h
  have hl : leftPoint ∈ tube := by
    norm_num [leftPoint, tube, sectionEllipse, heights, Set.mem_Ioo]
  have hr : rightPoint ∈ tube := by
    norm_num [rightPoint, tube, sectionEllipse, heights, Set.mem_Ioo]
  have hm := h hl hr (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he := hm.2
  change (((1/2:ℝ)*(2/5) + (1/2)*(9/5)) / (1 + ((1/2)*0+(1/2)*1)))^2 +
    (((1/2:ℝ)*(9/5) + (1/2)*(2/5)) / (2 - ((1/2)*0+(1/2)*1)))^2 < 1 at he
  norm_num at he

end JohnSlices

namespace JohnSlices

open OMA.S_mo_497237

/-- Within the full interval of nonempty slices, every displayed ellipse maximizes area. -/
theorem section_isJohn {t : ℝ} (ht : t ∈ heights) :
    IsJohnEllipsoid (slice body t) (sectionEllipse t) := by
  change IsJohnEllipsoid (JohnRect.rect (1 + t) (2 - t)) (JohnRect.ellipse (1 + t) (2 - t))
  exact JohnRect.ellipse_john (by linarith [ht.1]) (by linarith [ht.2])

/-- The union of the John ellipses of the nonempty slices of an open convex domain
can fail convexity. The height interval is exactly the projection of the domain. -/
theorem john_union_counterexample :
    ∃ (Ω : Set (Plane × ℝ)) (I : Set ℝ) (J : ℝ → Set Plane),
      IsOpen Ω ∧ Convex ℝ Ω ∧ I.Nonempty ∧ Convex ℝ I ∧
      (∀ t, t ∈ I ↔ (slice Ω t).Nonempty) ∧
      (∀ t ∈ I, IsJohnEllipsoid (slice Ω t) (J t)) ∧
      ¬ Convex ℝ {z : Plane × ℝ | z.2 ∈ I ∧ z.1 ∈ J z.2} := by
  refine ⟨body, heights, sectionEllipse, body_isOpen, body_convex, ⟨0, by
    norm_num [heights]⟩, convex_Ioo _ _, fun t => (slice_nonempty_iff t).symm,
    fun _ ht => section_isJohn ht, tube_nonconvex⟩

end JohnSlices

namespace JohnSlices

/-- A line x+y=c intersects an open axis-aligned ellipse iff c² < a²+b². -/
theorem line_section {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∃ p : Plane, (p 0 / a)^2 + (p 1 / b)^2 < 1 ∧ p 0 + p 1 = c) ↔ c^2 < a^2 + b^2 := by
  have hs : 0 < a^2+b^2 := by positivity
  constructor
  · rintro ⟨p,hp,rfl⟩
    let u := p 0 / a
    let v := p 1 / b
    have hu : a*u = p 0 := by dsimp [u]; field_simp
    have hv : b*v = p 1 := by dsimp [v]; field_simp
    change u^2+v^2 < 1 at hp
    rw [← hu, ← hv]
    nlinarith only [mul_pos hs (sub_pos.mpr hp), sq_nonneg (a*v-b*u)]
  · intro hc
    let s := a^2+b^2
    refine ⟨!₂[c*a^2/s, c*b^2/s], ?_, ?_⟩
    · change ((c*a^2/s)/a)^2 + ((c*b^2/s)/b)^2 < 1
      calc
        _ = c^2/s := by dsimp [s]; field_simp
        _ < 1 := (div_lt_one hs).mpr hc
    · change c*a^2/s + c*b^2/s = c
      dsimp [s]
      field_simp

/-- At heights in the central closed band the entire plane through the two
witness points misses the ellipse. Outside this band it intersects. -/
theorem witness_plane_cut {t : ℝ} (ht : t ∈ heights) :
    (∃ p ∈ sectionEllipse t, p 0 + p 1 = 11/5) ↔ 17 < 100*(t-1/2)^2 := by
  have ha : 0 < 1+t := by linarith [ht.1]
  have hb : 0 < 2-t := by linarith [ht.2]
  change (∃ p : Plane, (p 0 / (1+t))^2 + (p 1 / (2-t))^2 < 1 ∧ p 0 + p 1 = 11/5) ↔ _
  rw [line_section ha hb]
  constructor <;> intro h <;> nlinarith only [h]

end JohnSlices

#print axioms JohnRect.ellipse_john
#print axioms JohnSlices.john_union_counterexample
#print axioms JohnSlices.witness_plane_cut
