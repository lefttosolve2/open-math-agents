import OMAStatements.S_mo_427859

open Set
open scoped ComplexOrder

namespace MO427859

private noncomputable def r : ℝ := Real.sqrt (1 / 2)

private theorem r_pos : 0 < r := Real.sqrt_pos.2 (by norm_num)
private theorem r_sq : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

-- A real harmonic quadratic with zero mean is nonpositive on some closed quarter circle.
set_option maxHeartbeats 800000 in
private theorem canonical_arc (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 + y ^ 2 = 1 →
        -a * (u*x + v*y) - b * (-v*x + u*y) -
          c * ((u*x + v*y)^2 - (-v*x + u*y)^2) ≤ 0 := by
  by_cases hab : b ≤ a
  · refine ⟨r, r, by linarith [r_sq], ?_⟩
    intro x y hx hy _
    have hlin := mul_nonneg hx (mul_nonneg r_pos.le (sub_nonneg.mpr hab))
    have hlin' := mul_nonneg hy (mul_nonneg r_pos.le (add_nonneg ha hb))
    have hquad := mul_nonneg (mul_nonneg hx hy) (mul_nonneg hc (sq_nonneg r))
    nlinarith only [hlin, hlin', hquad]
  · let f (v : ℝ) := -a * Real.sqrt (1-v^2) + b*v - c*((1-v^2)-v^2)
    have hf : Continuous f := by fun_prop
    have hr : Real.sqrt (1-r^2) = r := by
      have h : 1 - r^2 = 1 / 2 := by linarith [r_sq]
      rw [h]
      rfl
    have hf0 : f 0 ≤ 0 := by simp [f]; linarith
    have hfr : 0 ≤ f r := by
      dsimp [f]
      rw [hr, r_sq]
      nlinarith [mul_nonneg r_pos.le (sub_nonneg.mpr (le_of_not_ge hab))]
    obtain ⟨v, hv, hfv⟩ := intermediate_value_Icc r_pos.le hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f 0) (f r) from ⟨hf0, hfr⟩)
    have hv2 : v ^ 2 ≤ 1 / 2 := by
      rw [← r_sq]
      exact pow_le_pow_left₀ hv.1 hv.2 _
    let u := Real.sqrt (1-v^2)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by linarith)
    have hvu : v ≤ u := (sq_le_sq₀ hv.1 hu).mp (by linarith)
    refine ⟨u, v, by linarith, ?_⟩
    intro x y hx hy hxy
    let L := -a*u + b*v
    let M := -a*v - b*u
    have hL : L = c*(u^2-v^2) := by
      dsimp [f] at hfv
      change -a*u + b*v - c*((1-v^2)-v^2) = 0 at hfv
      dsimp [L]
      rw [hu2]
      linarith
    have hL0 : 0 ≤ L := by
      rw [hL]
      exact mul_nonneg hc (sub_nonneg.mpr (pow_le_pow_left₀ hv.1 hvu _))
    have hM : M ≤ -L := by
      dsimp [M, L]
      nlinarith [mul_nonneg hb (sub_nonneg.mpr hvu), mul_nonneg ha (add_nonneg hu hv.1)]
    have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
    have hy1 : y ≤ 1 := by nlinarith [sq_nonneg x]
    have hcross : 0 ≤ c*u*v*(x*y) := mul_nonneg (mul_nonneg (mul_nonneg hc hu) hv.1) (mul_nonneg hx hy)
    have heq : -a * (u*x + v*y) - b * (-v*x + u*y) -
        c * ((u*x + v*y)^2 - (-v*x + u*y)^2) =
        L*(x-x^2) + (M*y + L*y^2) - 4*c*u*v*(x*y) := by
      dsimp [L, M] at hL ⊢
      linear_combination (x^2-y^2) * hL
    rw [heq]
    by_cases hh : 2*v ≤ u
    · have hM' : M ≤ -(2*L) := by
        dsimp [M, L]
        nlinarith [mul_nonneg hb (sub_nonneg.mpr hh), mul_nonneg ha hu, mul_nonneg ha hv.1]
      have hfirst := mul_le_mul_of_nonneg_left (show x-x^2 ≤ y^2 by linarith) hL0
      have hsecond := mul_le_mul_of_nonneg_right hM' hy
      have hthird := mul_nonneg hL0 (mul_nonneg hy (sub_nonneg.mpr hy1))
      nlinarith only [hfirst, hsecond, hthird, hcross]
    · have huv : u^2-v^2 ≤ 4*u*v := by
        nlinarith [mul_nonneg hu (sub_nonneg.mpr (le_of_not_ge hh)), sq_nonneg v]
      have hcoeff : L ≤ 4*c*u*v := by
        rw [hL]
        nlinarith [mul_le_mul_of_nonneg_left huv hc]
      have hxy1 : 1 ≤ x+y :=
        (sq_le_sq₀ (by norm_num) (add_nonneg hx hy)).mp (by nlinarith [mul_nonneg hx hy])
      have hfirst := mul_le_mul_of_nonneg_left
        (show x-x^2 ≤ x*y by nlinarith [mul_le_mul_of_nonneg_left hxy1 hx]) hL0
      have hsecond := mul_le_mul_of_nonneg_right hM hy
      have hthird := mul_nonneg hL0 (mul_nonneg hy (sub_nonneg.mpr hy1))
      have hfourth := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hx hy)
      nlinarith only [hfirst, hsecond, hthird, hfourth]

private theorem unit_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using
    (Complex.normSq_eq_norm_sq z).trans (by rw [hz]; norm_num)

private theorem unit_norm {z : ℂ} (hz : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply, ← pow_two, ← pow_two, hz] at h
  nlinarith [norm_nonneg z]

private theorem rotate_second (D : ℂ) : ∃ q : ℂ, ‖q‖ = 1 ∧ D*q^2 = -(‖D‖ : ℂ) := by
  by_cases hz : D = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (-(‖D‖ : ℂ) / D) zero_lt_two
  have hn : ‖q‖ ^ 2 = 1 := by
    rw [← norm_pow, hq, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg D), div_self (norm_ne_zero_iff.mpr hz)]
  refine ⟨q, by nlinarith [norm_nonneg q], ?_⟩
  rw [hq, mul_comm, div_mul_cancel₀ _ hz]

private theorem orient (a : ℝ) : ∃ e : ℝ, e^2 = 1 ∧ a*e = -|a| := by
  by_cases ha : 0 ≤ a
  · exact ⟨-1, by norm_num, by simp [abs_of_nonneg ha]⟩
  · exact ⟨1, by norm_num, by simp [abs_of_neg (lt_of_not_ge ha)]⟩

private theorem cap_intersects (S : Set ℂ) (hS : IsCompact S)
    (hdisk : {z : ℂ | ‖z‖ ≤ 1 / Real.sqrt 2} ⊆ convexHull ℝ S)
    {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ z ∈ S, r ≤ (star w * z).re := by
  have hr : r = 1 / Real.sqrt 2 := by
    simp [r]
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hdisk
    have h := hdisk (show (0:ℂ) ∈ {z : ℂ | ‖z‖ ≤ 1 / Real.sqrt 2} by
      change ‖(0:ℂ)‖ ≤ 1 / Real.sqrt 2
      rw [← hr, norm_zero]
      exact r_pos.le)
    simp at h
  let f : ℂ → ℝ := fun z => (star w * z).re
  obtain ⟨z, hz, hmax⟩ := hS.exists_isMaxOn hne (f := f) (by fun_prop)
  have hc : Convex ℝ {t : ℂ | f t ≤ f z} := by
    intro p hp q hq a b ha hb hab
    change f p ≤ f z at hp
    change f q ≤ f z at hq
    change f (a • p + b • q) ≤ f z
    have he : f (a • p + b • q) = a * f p + b * f q := by
      simp [f, Complex.mul_re, Complex.add_re, Complex.add_im]
      ring
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb,
      congrArg (· * f z) hab]
  have hnorm : ‖r • w‖ = r := by rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos r_pos]
  have hm : r • w ∈ convexHull ℝ S :=
    hdisk (show ‖r • w‖ ≤ 1 / Real.sqrt 2 by rw [hnorm, hr])
  have hle : f (r • w) ≤ f z := convexHull_min (fun t ht => hmax ht) hc hm
  have hstar : star w * w = 1 := by
    have h := Complex.mul_conj w
    rw [Complex.normSq_eq_norm_sq, hw] at h
    simpa [mul_comm] using h
  have he : f (r • w) = r := by
    change (star w * ((r : ℂ) * w)).re = r
    rw [mul_left_comm, hstar, mul_one, Complex.ofReal_re]
  exact ⟨z, hz, he ▸ hle⟩

private theorem quarter_circle (S : Set ℂ) (hS : IsCompact S)
    (hcircle : S ⊆ {z : ℂ | ‖z‖ = 1})
    (hdisk : {z : ℂ | ‖z‖ ≤ 1 / Real.sqrt 2} ⊆ convexHull ℝ S)
    (A D : ℂ) : ∃ z ∈ S, (A*z + D*z^2).re ≤ 0 := by
  obtain ⟨q,hq,hqD⟩ := rotate_second D
  obtain ⟨e,he,heA⟩ := orient (A*q).re
  obtain ⟨d,hd,hdA⟩ := orient (-(A*q).im)
  obtain ⟨u,v,huv,hpoly⟩ := canonical_arc |(A*q).re| |-(A*q).im| ‖D‖
    (abs_nonneg _) (abs_nonneg _) (norm_nonneg _)
  let w₀ : ℂ := ⟨e*(r*(u+v)), d*(r*(u-v))⟩
  have hw₀ : ‖w₀‖ = 1 := by
    apply unit_norm
    change (e*(r*(u+v)))^2 + (d*(r*(u-v)))^2 = 1
    simp only [mul_pow, he, hd, r_sq, one_mul]
    linarith only [show (u+v)^2+(u-v)^2 = 2*(u^2+v^2) by ring, huv]
  obtain ⟨z,hz,hcap⟩ := cap_intersects S hS hdisk (w := q*w₀) (by rw [norm_mul,hq,hw₀,one_mul])
  let t := star q * z
  have ht : ‖t‖ = 1 := by rw [norm_mul, norm_star, hq, hcircle hz, one_mul]
  have htq : q*t = z := by
    have h := Complex.mul_conj q
    rw [Complex.normSq_eq_norm_sq, hq] at h
    have h1 : q * star q = 1 := by simpa using h
    dsimp only [t]
    rw [← mul_assoc, h1, one_mul]
  let x := e*t.re
  let y := d*t.im
  let X := u*x-v*y
  let Y := v*x+u*y
  have hxy : x^2 + y^2 = 1 := by
    simpa only [x,y,mul_pow,he,hd,one_mul] using unit_sq ht
  have hXY : X^2 + Y^2 = 1 := by
    calc
      _ = (u^2+v^2)*(x^2+y^2) := by dsimp [X,Y]; ring
      _ = 1 := by rw [huv,hxy,one_mul]
  have hcap' : r ≤ r*(X+Y) := by
    have h1 : (star (q*w₀)*z).re = (star w₀*t).re := by
      rw [star_mul, mul_assoc]
    rw [h1] at hcap
    convert hcap using 1
    simp only [Complex.mul_re]
    change r*(X+Y) = (e*(r*(u+v)))*t.re - (-(d*(r*(u-v))))*t.im
    dsimp [X,Y,x,y]
    ring
  have hsum : 1 ≤ X+Y := le_of_mul_le_mul_left (by simpa only [mul_one] using hcap') r_pos
  have hX : 0 ≤ X := by nlinarith [sq_nonneg (Y-1)]
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg (X-1)]
  have hx : u*X+v*Y = x := by
    calc
      _ = (u^2+v^2)*x := by dsimp [X,Y]; ring
      _ = x := by rw [huv,one_mul]
  have hy : -v*X+u*Y = y := by
    calc
      _ = (u^2+v^2)*y := by dsimp [X,Y]; ring
      _ = y := by rw [huv,one_mul]
  have heq : (A*z + D*z^2).re =
      -|(A*q).re| *x - |-(A*q).im| *y - ‖D‖*(x^2-y^2) := by
    have ht_form : t = ⟨e*x,d*y⟩ := by
      apply Complex.ext
      · change t.re = e*(e*t.re)
        rw [← mul_assoc, ← pow_two, he, one_mul]
      · change t.im = d*(d*t.im)
        rw [← mul_assoc, ← pow_two, hd, one_mul]
    have hcombine : A*z+D*z^2 = (A*q)*t + (D*q^2)*t^2 := by rw [← htq]; ring
    rw [hcombine,hqD,ht_form]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
      pow_two, Complex.mul_im]
    simp only [Complex.mul_re, Complex.mul_im] at heA hdA
    linear_combination x*heA + y*hdA - ‖D‖*x^2*he + ‖D‖*y^2*hd
  refine ⟨z,hz,?_⟩
  rw [heq,← hx,← hy]
  exact hpoly X Y hX hY hXY

open Matrix

private def pair (x y : Fin 2 → ℂ) : ℂ := star x ⬝ᵥ y

private theorem pair_swap (x y : Fin 2 → ℂ) : star (pair x y) = pair y x :=
  (star_dotProduct y x).symm

private theorem pair_expand (z : ℂ) (hz : z*star z = 1) (u v p q : Fin 2 → ℂ) :
    pair (u - star z • v) (p - star z • q) =
      pair u p - star z * pair u q - z * pair v p + pair v q := by
  simp only [pair, star_sub, star_smul, star_star, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  linear_combination (star v ⬝ᵥ q) * hz

private theorem pair_self_re (v : Fin 2 → ℂ) : (pair v v).re = ∑ i, ‖v i‖^2 := by
  simp only [pair, dotProduct, Complex.re_sum, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  change ((v i) * (starRingEnd ℂ) (v i)).re = _
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem pair_conjTranspose (B : Matrix (Fin 2) (Fin 2) ℂ) (w : Fin 2 → ℂ) :
    pair w (B.conjTranspose.mulVec w) = star (pair w (B.mulVec w)) := by
  unfold pair
  rw [mulVec_conjTranspose, dotProduct_star, dotProduct_mulVec, star_star]

private theorem contractive (S : Set ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : IsCompact S) (hcircle : S ⊆ {z : ℂ | ‖z‖ = 1})
    (hdisk : {z : ℂ | ‖z‖ ≤ 1 / Real.sqrt 2} ⊆ convexHull ℝ S)
    (hpos : ∀ z ∈ S, ((1 : Matrix (Fin 2) (Fin 2) ℂ) + z • B +
      (star z) • B.conjTranspose).PosSemidef)
    (v : Fin 2 → ℂ) : (∑ i, ‖(B.mulVec v) i‖^2) ≤ ∑ i, ‖v i‖^2 := by
  let u := B.mulVec v
  let A := 2 * pair u (B.mulVec u)
  let D := -2 * pair v (B.mulVec u)
  obtain ⟨z,hz,hpoly⟩ := quarter_circle S hS hcircle hdisk A D
  have hz1 : z*star z = 1 := by
    have h := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hcircle hz] at h
    simpa using h
  -- Testing at u minus the rotated vector v makes the constant term the difference of squared norms.
  let w := u - star z • v
  have hp := (Complex.nonneg_iff.mp ((hpos z hz).dotProduct_mulVec_nonneg w)).1
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hp
  change 0 ≤ (pair w w + z * pair w (B.mulVec w) +
    star z * pair w (B.conjTranspose.mulVec w)).re at hp
  have hB : z * pair w (B.mulVec w) =
      z*pair u (B.mulVec u) - pair u u - z^2*pair v (B.mulVec u) + z*pair v u := by
    dsimp only [w]
    rw [mulVec_sub, mulVec_smul, pair_expand z hz1]
    change z*(pair u (B.mulVec u) - star z*pair u u -
      z*pair v (B.mulVec u) + pair v u) = _
    linear_combination -(pair u u)*hz1
  have hI := pair_expand z hz1 u v u v
  change pair w w = _ at hI
  have hcross : (star z * pair u v).re = (z*pair v u).re := by
    rw [← pair_swap v u, ← star_mul, mul_comm (pair v u) z]
    rfl
  have hpoly' : 2 * (z*pair u (B.mulVec u)).re -
      2 * (z^2*pair v (B.mulVec u)).re ≤ 0 := by
    have he : A*z+D*z^2 = 2*(z*pair u (B.mulVec u)) - 2*(z^2*pair v (B.mulVec u)) := by
      dsimp [A,D]; ring
    rw [he] at hpoly
    simpa [Complex.sub_re, Complex.mul_re] using hpoly
  rw [pair_conjTranspose, mul_comm (star z) (star (pair w (B.mulVec w))), ← star_mul] at hp
  simp only [hB, hI, Complex.add_re, Complex.sub_re,
    show ∀ t : ℂ, (star t).re = t.re from fun _ => rfl] at hp
  rw [hcross] at hp
  rw [← pair_self_re u, ← pair_self_re v]
  linarith only [hp, hpoly']

end MO427859

theorem OMA.solution : type_of% @OMA.S_mo_427859.main := MO427859.contractive
