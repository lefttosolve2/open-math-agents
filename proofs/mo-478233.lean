import OMAStatements.S_mo_478233
import Mathlib

/-!
# A straight path for the centre gives a road for the rim

Choose the centre abscissa by integrating the radial profile in the clockwise angle.
A quadratic Taylor bound and the corresponding arctangent estimate give strict
clearance even between distant parts of the road. Differentiate the energy law,
then eliminate angular acceleration from the reaction. The speed-dependent term
in the normal force is a square with positive coefficient. A comparison argument
in the time integral rules out infinitely many turns in finite time.
-/

namespace OMA.S_mo_478233
open Set Real

variable {r S : ℝ → ℝ}

lemma between (p : Profile r) (v u : ℝ) :
    |r v - r u| ≤ (1/2) * |v-u| := by
  simpa [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := r) (fun x _ => p.2.1 x) (C := 1/2)
    (fun x _ => by simpa [Real.norm_eq_abs] using (p.2.2 x).2.2) (mem_univ u) (mem_univ v)

lemma qbound (f d : ℝ → ℝ) (df : ∀ x, HasDerivAt f (d x) x) (u v : ℝ)
    (bd : ∀ x, |d x| ≤ |x-u|/2) :
    f v - f u ≤ (v-u)^2/4 := by
  let g (x : ℝ) := x^2 * (v-u)^2 / 4 - f (u + x * (v-u))
  let dg (x : ℝ) := x * (v-u)^2 / 2 - d (u + x*(v-u)) * (v-u)
  have hd (x : ℝ) : HasDerivAt g (dg x) x := by
    have a : HasDerivAt (fun y => u + y * (v-u)) (v-u) x := by
      simpa using (((hasDerivAt_id' x).mul_const (v-u)).const_add u)
    have e := (((((hasDerivAt_id' x).pow 2).mul_const ((v-u)^2)).div_const 4).sub
      ((df _).comp x a))
    unfold dg
    convert e using 1 <;> first | rfl | (norm_num; ring)
  have hg : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    have hx' : 0 ≤ x := (interior_subset hx : x ∈ Icc (0:ℝ) 1).1
    have e := mul_le_mul_of_nonneg_right (bd (u+x*(v-u))) (abs_nonneg (v-u))
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hx', ← abs_mul] at e
    have e' : |v-u| * |v-u| = (v-u)^2 := by rw [← sq, sq_abs]
    unfold dg
    nlinarith only [(le_abs_self _).trans e, congrArg (fun y => x * y) e']
  have e := hg (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [g] at e
  linarith

lemma remainder (f d : ℝ → ℝ) (df : ∀ x, HasDerivAt f (d x) x) (u v : ℝ)
    (bd : ∀ x, |d x| ≤ |x-u|/2) :
    |f v - f u| ≤ (v-u)^2/4 := by
  apply abs_le'.mpr
  refine ⟨qbound f d df u v bd, ?_⟩
  have e := qbound (fun x => -f x) (fun x => -d x) (fun x => (df x).neg) u v
    (fun x => by rw [abs_neg]; exact bd x)
  linarith

lemma arcError (x : ℝ) : |arctan x - x| ≤ x^2/4 := by
  have e := remainder (fun y => arctan y - y) (fun y => 1/(1+y^2) - 1)
    (fun y => (hasDerivAt_arctan y).sub (hasDerivAt_id' y)) 0 x
  simp only [arctan_zero, sub_zero] at e
  apply e
  intro y
  have h : 0 < 1 + y^2 := by positivity
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ h]
    have H := mul_nonneg (abs_nonneg y) (sq_nonneg (|y|-1))
    nlinarith [sq_abs y, congrArg (fun x => |y| * x) (sq_abs y)]
  · rw [sub_le_iff_le_add, div_le_iff₀ h]
    nlinarith [mul_nonneg (abs_nonneg y) h.le, sq_nonneg y]

lemma shiftBounds (p : Profile r) (hs : ∀ x, HasDerivAt S (r x) x) {x y : ℝ} (hxy : x ≤ y) :
    y - x ≤ S y - S x ∧ S y - S x ≤ (3/2) * (y - x) := by
  have lo : Monotone (fun z => S z - z) :=
    monotone_of_hasDerivAt_nonneg (fun z => (hs z).sub (hasDerivAt_id' z))
      (fun z => sub_nonneg.mpr (p.2.2 z).1)
  have hi : Monotone (fun z => 3/2 * z - S z) :=
    monotone_of_hasDerivAt_nonneg (fun z => ((hasDerivAt_id' z).const_mul (3/2)).sub (hs z))
      (fun z => sub_nonneg.mpr (by simpa using (p.2.2 z).2.1))
  constructor <;> linarith [lo hxy, hi hxy]

end OMA.S_mo_478233

namespace OMA.S_mo_478233
open Real

lemma ell : Profile ellipse ∧ ellipse 0 ≠ ellipse (π/2) := by
  let d (x : ℝ) := 1 + sin x ^ 2
  have hd x : 1 ≤ d x := by unfold d; linarith [sq_nonneg (sin x)]
  have hp x : 0 < d x := by linarith [hd x]
  have de x : ellipse x ^ 2 = 2 / d x :=
    Real.sq_sqrt (div_nonneg (by norm_num) (hp x).le)
  have he x : 0 < ellipse x := Real.sqrt_pos.mpr (div_pos (by norm_num) (hp x))
  have D x : HasDerivAt ellipse (-2 * sin x * cos x / (d x ^ 2 * ellipse x)) x := by
    have H : HasDerivAt d (2*sin x*cos x) x := by
      simpa [d] using (((hasDerivAt_sin x).pow 2).const_add 1)
    have T : HasDerivAt (fun y => 2 / d y) ((0 * d x - 2 * (2*sin x*cos x)) / d x^2) x :=
      (hasDerivAt_const x (2:ℝ)).div H (hp x).ne'
    have e := T.sqrt (div_pos (by norm_num) (hp x)).ne'
    convert e using 1
    · rfl
    change _ = _ / (2 * ellipse x)
    ring
  refine ⟨⟨?_, fun x => (D x).differentiableAt, ?_⟩, ?_⟩
  · intro x
    simp [ellipse, sin_add_pi]
  · intro x
    have h1 := he x
    have h2 : 1 ≤ (ellipse x)^2 := by
      rw [de, le_div_iff₀ (hp x)]
      unfold d
      linarith [sin_sq_le_one x]
    have h3 : (ellipse x)^2 ≤ 2 := by
      rw [de, div_le_iff₀ (hp x)]
      linarith [hd x]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [(D x).deriv, abs_div, abs_of_pos (mul_pos (pow_pos (hp x) _) h1), div_le_iff₀ (by positivity)]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow (1/2 : ℝ), mul_pow (d x ^ 2), de]
    have e : (d x ^ 2)^2 * (2 / d x) = 2 * d x ^ 3 := by
      have hx := hp x
      field_simp
    rw [e]
    unfold d
    have h4 := congrArg (fun y => sin x ^ 2 * y) (sin_sq_add_cos_sq x)

    nlinarith only [h4, sq_nonneg (4*sin x^2-1), sq_nonneg (sin x), sq_nonneg (sin x^2),
      sq_nonneg (sin x^3)]
  · intro e
    have e' := congrArg (fun x : ℝ => x^2) e
    change ellipse 0 ^ 2 = ellipse (π/2)^2 at e'
    rw [de, de] at e'
    norm_num [d] at e'

end OMA.S_mo_478233

namespace OMA.S_mo_478233
open Real
variable {r S : ℝ → ℝ}

lemma outside (p : Profile r) (hs : ∀ x, HasDerivAt S (r x) x)
    (t s : ℝ) (hts : t ≠ s) :
    (S s - S t)^2 / 4 ≤ clearance r S t s ∧ 0 < clearance r S t s := by
  let x := S s - S t
  let y := x / r s
  let z := t + arctan y
  have hl : |s-t| ≤ |x| := by
    rcases le_total t s with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (shiftBounds p hs h).1.trans (le_abs_self x)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      unfold x
      rw [abs_sub_comm]
      exact (shiftBounds p hs h).1.trans (le_abs_self _)
  have hsq : (t-s)^2 ≤ x^2 := by
    rw [← sq_abs, abs_sub_comm]
    simpa only [sq_abs x] using pow_le_pow_left₀ (abs_nonneg _) hl 2
  have hp : 0 < r s := by linarith [(p.2.2 s).1]
  have hy : y^2 ≤ x^2 := by
    unfold y
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ (p.2.2 s).1)
  have herror : |S t - r s * t - (S s - r s * s)| ≤ (t-s)^2/4 := by
    refine remainder (fun u => S u - r s * u) (fun u => r u - r s) ?_ s t ?_
    · intro u
      simpa only [mul_one, Pi.sub_apply] using!
        ((hs u).sub ((hasDerivAt_id' u).const_mul (r s)))
    · intro u
      linarith [between p u s]
  have hdiff : |t + y - s| ≤ (t-s)^2/4 := by
    have h : t + y - s = (S t - r s * t - (S s - r s * s)) / (-r s) := by
      unfold y x
      field_simp
      ring
    rw [h, abs_div, abs_neg, abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) (p.2.2 s).1).trans herror
  have hz : |z-s| ≤ x^2/2 := by
    have h : z-s = (t+y-s)+(arctan y-y) := by unfold z; ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    linarith [arcError y]
  have hz' : r z - r s ≤ x^2/4 := by
    linarith [(le_abs_self _).trans (between p z s)]
  have hu := mul_le_mul_of_nonneg_right hz' (show 0 ≤ r z + r s by linarith [(p.2.2 z).1])
  have hw := mul_le_mul_of_nonneg_left (show r z + r s ≤ 3 by linarith [(p.2.2 z).2.1, (p.2.2 s).2.1])
    (sq_nonneg x)
  have bound : x^2 / 4 ≤ x^2 + r s ^ 2 - r z ^ 2 := by linarith
  have hh : 0 < |x| := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hts))) hl
  exact ⟨bound, lt_of_lt_of_le (by nlinarith [sq_pos_of_pos hh, sq_abs x]) bound⟩

end OMA.S_mo_478233

namespace OMA.S_mo_478233
open Real Set

variable {r S : ℝ → ℝ}

lemma forces (p : Profile r) (hs : ∀ x, HasDerivAt S (r x) x)
    {a b I E t : ℝ} (ha : 0 < a) (hb : a ≤ b) (hab : b < 2*a) (hI : 0 < I)
    (hu : 0 < speedSq r S a I E t) :
    let u := speedSq r S a I E
    DifferentiableAt ℝ u t ∧ I * (deriv u t / 2) = -r t * reactionX r u a t ∧
    0 < deriv r t * reactionX r u a t + r t * b ∧
    0 < a * r t + b * deriv r t := by
  let u := speedSq r S a I E
  let w := fun x => I + r x ^ 2
  have hw x : 0 < w x := by unfold w; positivity
  have du : DifferentiableAt ℝ u t :=
    (differentiableAt_const _ |>.mul
      (differentiableAt_const _ |>.add ((hs t).differentiableAt.const_mul a))).div
      (differentiableAt_const _ |>.add ((p.2.1 t).pow 2)) (hw t).ne'
  have eq : u * w = fun x => 2 * (E + a * S x) := by
    funext x
    exact div_mul_cancel₀ _ (hw x).ne'
  have dw : HasDerivAt w (2 * r t * deriv r t) t := by
    simpa [w] using (((p.2.1 t).hasDerivAt.pow 2).const_add I)
  have h := du.hasDerivAt.mul dw
  rw [eq] at h
  have hd := h.unique ((((hs t).const_mul a).const_add E).const_mul 2)
  unfold w at hd
  have ht : I * (deriv u t / 2) = -r t * reactionX r u a t := by
    unfold reactionX
    linarith
  have pos : 0 < b := ha.trans_le hb
  obtain ⟨lo,_,der⟩ := p.2.2 t
  refine ⟨du, ht, ?_, ?_⟩
  · have rel : w t * reactionX r u a t = I * (deriv r t * u t - a) := by
      unfold w reactionX at *
      linarith [congrArg (fun z => r t * z) ht]
    have big : 0 < b * r t - a * deriv r t := by
      nlinarith [(abs_le.mp der).2]
    have pu : 0 < u t := hu
    apply pos_of_mul_pos_right _ (hw t).le
    rw [mul_add, mul_left_comm _ (deriv r t), rel]
    unfold w
    have rt : 0 < r t := by linarith
    linarith only [mul_pos hI big, mul_nonneg (mul_nonneg hI.le (sq_nonneg (deriv r t))) pu.le,
      mul_pos (pow_pos rt 3) pos]
  · nlinarith [(abs_le.mp der).1]

end OMA.S_mo_478233

namespace OMA.S_mo_478233
open Real Set

lemma primitiveOf (f : ℝ → ℝ) (h : Continuous f) :
    ∃ F : ℝ → ℝ, F 0 = 0 ∧ ∀ x, HasDerivAt F (f x) x := by
  refine ⟨fun x => ∫ t in (0 : ℝ)..x, f t, by simp, fun x => ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurable.stronglyMeasurableAtFilter) h.continuousAt

lemma clock (u : ℝ → ℝ) (hc : Continuous u) (hu : ∀ x ≥ 0, 0 < u x)
    (C : ℝ) (hC : 0 < C) (big : ∀ x ≥ 0, u x ≤ C * (1 + x)) :
    ∃ T : ℝ → ℝ, T 0 = 0 ∧ StrictMonoOn T (Ici 0) ∧
      (∀ t ≥ 0, HasDerivAt T (1 / √(u t)) t) ∧ ∀ B : ℝ, ∃ t ≥ 0, B < T t := by
  let f (x : ℝ) := 1 / √(u (max x 0))
  have hf : Continuous f :=
    continuous_const.div (hc.comp (continuous_id.max continuous_const)).sqrt
      (fun x => (Real.sqrt_pos.mpr (hu _ (le_max_right x 0))).ne')
  obtain ⟨T, h0, hd⟩ := primitiveOf f hf
  have hm : StrictMono T := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hd x).deriv]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (hu _ (le_max_right x 0)))
  refine ⟨T, h0, hm.strictMonoOn _, ?_, ?_⟩
  · intro t ht
    simpa [f, max_eq_left ht] using hd t
  · intro B
    let t := 2 * C * B^2 + 2
    have ht : 1 < t := by unfold t; nlinarith [mul_nonneg hC.le (sq_nonneg B)]
    have pt : 0 < t := by linarith
    refine ⟨t, pt.le, ?_⟩
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope T f pt
      (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
    unfold f at he
    rw [max_eq_left hy.1.le, h0, sub_zero, sub_zero, div_eq_div_iff
      (Real.sqrt_pos.mpr (hu _ hy.1.le)).ne' pt.ne', one_mul] at he
    have h1 : u y ≤ C * (2*t) := (big y hy.1.le).trans
      (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hC.le)
    have h2 : B^2 * u y < t^2 := calc
      _ ≤ B^2 * (C * (2*t)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (t-2)*t := by unfold t; ring
      _ < _ := by nlinarith
    rw [he, mul_pow, Real.sq_sqrt (hu _ hy.1.le).le] at h2
    have hpos := hm pt
    rw [h0] at hpos
    nlinarith [lt_of_mul_lt_mul_right h2 (hu _ hy.1.le).le]

end OMA.S_mo_478233

open OMA.S_mo_478233

theorem OMA.solution : type_of% @OMA.S_mo_478233.main := by
  refine ⟨ell, ?_⟩
  intro r p
  obtain ⟨S, s0, hs⟩ := primitiveOf r p.2.1.continuous
  refine ⟨S, s0, hs, outside p hs, ?_⟩
  intro a b I E ha hb hab hI hE
  let u := speedSq r S a I E
  have denom t : 1 ≤ I + r t ^ 2 := by
    linarith [one_le_pow₀ (p.2.2 t).1 (n := 2)]
  have pos t : 0 < I + r t ^ 2 := by linarith [denom t]
  have sb (t : ℝ) (ht : 0 ≤ t) : 0 ≤ S t ∧ S t ≤ 3/2 * t := by
    have h := shiftBounds p hs ht
    rw [s0, sub_zero, sub_zero] at h
    exact ⟨ht.trans h.1, h.2⟩
  have hu (t : ℝ) (ht : 0 ≤ t) : 0 < u t := by
    unfold u speedSq
    have ht' := (sb t ht).1
    positivity
  constructor
  · exact fun t ht => ⟨hu t ht, forces p hs ha hb hab hI (hu t ht)⟩
  · have cont : Continuous S := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
    have hc : Continuous u := by
      exact (continuous_const.mul (continuous_const.add (continuous_const.mul cont))).div
        (continuous_const.add (p.2.1.continuous.pow 2)) (fun t => (pos t).ne')
    apply clock u hc hu (2*E + 3*a) (by positivity)
    intro t ht
    unfold u speedSq
    obtain ⟨l, h⟩ := sb t ht
    exact (div_le_self (by positivity) (denom t)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left h ha.le, mul_nonneg hE.le ht])
