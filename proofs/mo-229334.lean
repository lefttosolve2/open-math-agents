import OMAStatements.S_mo_229334


/-!
# Solution to MathOverflow 229334

We prove affirmatively that for every closed orientable surface `S` of genus `g ≥ 2` and every
marked hyperbolic metric `h ∈ T(S)`, the Liouville current `L_h` belongs to `GC(S)` and its Bonahon
intersection length functional `i(L_h, -) : 𝒮 → ℝ≥0` is uniformly continuous with respect to
Bonahon's weak* uniform structure on `𝒮 ⊂ GC(S)`.

In fact, we prove that `μ ↦ i(L_h, μ)` is realized on the entire space `GC(S)` of geodesic currents
as integration `μ(f_h) = ∫ f_h dμ` against a single nonnegative continuous compactly supported
function `f_h ∈ C_c(G(ℍ²), ℝ)` obtained by integrating a continuous compactly supported
`h(Γ)`-partition of unity `χ : ℍ² → [0, ∞)` with respect to hyperbolic arclength along each
geodesic (via Tonelli's theorem, fundamental-domain cancellation, an exact one-dimensional Crofton
identity for the `PSL₂(ℝ)`-invariant Liouville measure, and uniform chord/parameter cutoffs in the
Poincaré disk), then pulling back along `h`'s equivariant boundary homeomorphism `φ : ∂ℍ² ≃ₜ ∂ℍ²`.
Since `|μ(f_h) - ν(f_h)|` is a single defining semi-distance of Bonahon's weak* uniformity on
`GC(S)`, `i(L_h, -)` is uniformly continuous (indeed `1`-Lipschitz in `d_{f_h}`) on all of `GC(S)`
and hence on `𝒮 ⊂ GC(S)`.
-/

namespace MO229334

open OMA.S_mo_229334 MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

universe u

/-! ### Section 1: `SL₂(ℝ)` Möbius action on `ℍ²`, `∂ℍ²`, and `G(ℍ²)` -/

private def sym2Pair {α : Type*} (p : α × α) : Sym2 α := Quot.mk (Sym2.Rel α) p

private lemma continuous_sym2Pair {α : Type*} [TopologicalSpace α] :
    Continuous (sym2Pair : α × α → Sym2 α) :=
  continuous_quot_mk

private lemma isQuotientMap_sym2Pair {α : Type*} [TopologicalSpace α] :
    Topology.IsQuotientMap (sym2Pair : α × α → Sym2 α) :=
  ⟨⟨rfl⟩, Quot.mk_surjective⟩

private lemma isOpenMap_sym2Pair {α : Type*} [TopologicalSpace α] :
    IsOpenMap (sym2Pair : α × α → Sym2 α) := by
  intro U hU
  change IsOpen (sym2Pair ⁻¹' (sym2Pair '' U))
  have hpre : sym2Pair ⁻¹' (sym2Pair '' U) = U ∪ Prod.swap ⁻¹' U := by
    ext ⟨a, b⟩
    change (∃ p ∈ U, s(p.1, p.2) = s(a, b)) ↔ (a, b) ∈ U ∨ (b, a) ∈ U
    simp only [Prod.exists, Sym2.eq, Sym2.rel_iff']
    refine ⟨?_, fun h => h.elim (fun h => ⟨a, b, h, Or.inl rfl⟩)
      (fun h => ⟨b, a, h, Or.inr rfl⟩)⟩
    rintro ⟨x, y, h, h1 | h2⟩
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact Or.inl h
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact Or.inr h
  rw [hpre]
  exact hU.union (hU.preimage continuous_swap)

private lemma pairToGeodesic_val {x y : ℝ} (hxy : x < y) :
    (pairToGeodesic (x, y)).1 = s((x : BoundaryCircle), (y : BoundaryCircle)) :=
  congr_arg Subtype.val (dif_pos hxy)

private lemma sl2_det (A : SL2R) : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h := A.2
  rwa [Matrix.det_fin_two] at h

private lemma mobius_denom_ne_zero (A : SL2R) (z : HypPlane) :
    (A.1 1 0 : ℂ) * z.1 + (A.1 1 1 : ℂ) ≠ 0 := by
  intro h0
  have him : A.1 1 0 * z.1.im = 0 := by
    have := congr_arg Complex.im h0
    simpa using this
  have hc : A.1 1 0 = 0 := (mul_eq_zero.mp him).resolve_right z.2.ne'
  have hd : A.1 1 1 = 0 := by
    have := congr_arg Complex.re h0
    simpa [hc] using this
  have hdet := sl2_det A
  simp [hc, hd] at hdet

private lemma mobiusComplex_im (A : SL2R) (z : HypPlane) :
    (mobiusComplex A z.1).im =
      z.1.im / Complex.normSq ((A.1 1 0 : ℂ) * z.1 + (A.1 1 1 : ℂ)) := by
  unfold mobiusComplex
  rw [Complex.div_im]
  have hdet := sl2_det A
  have h1 : ((A.1 0 0 : ℂ) * z.1 + (A.1 0 1 : ℂ)).im *
        ((A.1 1 0 : ℂ) * z.1 + (A.1 1 1 : ℂ)).re -
      ((A.1 0 0 : ℂ) * z.1 + (A.1 0 1 : ℂ)).re *
        ((A.1 1 0 : ℂ) * z.1 + (A.1 1 1 : ℂ)).im =
      (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) * z.1.im := by
    simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hns : 0 < Complex.normSq ((A.1 1 0 : ℂ) * z.1 + (A.1 1 1 : ℂ)) :=
    Complex.normSq_pos.mpr (mobius_denom_ne_zero A z)
  rw [← sub_div, h1, hdet, one_mul]

private lemma mobiusComplex_im_pos (A : SL2R) (z : HypPlane) :
    0 < (mobiusComplex A z.1).im := by
  rw [mobiusComplex_im]
  exact div_pos z.2 (Complex.normSq_pos.mpr (mobius_denom_ne_zero A z))

private lemma mobiusAct_coe (A : SL2R) (z : HypPlane) :
    (mobiusAct A z).1 = mobiusComplex A z.1 :=
  congr_arg Subtype.val (dif_pos (mobiusComplex_im_pos A z))

private lemma mobiusAct_one (z : HypPlane) : mobiusAct 1 z = z := by
  apply Subtype.ext
  rw [mobiusAct_coe]
  unfold mobiusComplex
  simp

private lemma mobiusAct_neg (A : SL2R) (z : HypPlane) : mobiusAct (-A) z = mobiusAct A z := by
  apply Subtype.ext
  rw [mobiusAct_coe, mobiusAct_coe]
  unfold mobiusComplex
  have h1 : (((-A).1 0 0 : ℂ) * z.1 + ((-A).1 0 1 : ℂ)) =
      -((A.1 0 0 : ℂ) * z.1 + (A.1 0 1 : ℂ)) := by simp; ring
  have h2 : (((-A).1 1 0 : ℂ) * z.1 + ((-A).1 1 1 : ℂ)) =
      -((A.1 1 0 : ℂ) * z.1 + (A.1 1 1 : ℂ)) := by simp; ring
  rw [h1, h2, neg_div_neg_eq]

private lemma mobiusAct_mul (A B : SL2R) (z : HypPlane) :
    mobiusAct (A * B) z = mobiusAct A (mobiusAct B z) := by
  apply Subtype.ext
  rw [mobiusAct_coe, mobiusAct_coe, mobiusAct_coe]
  let a : ℂ := A.1 0 0; let b : ℂ := A.1 0 1; let c : ℂ := A.1 1 0; let d : ℂ := A.1 1 1
  let p : ℂ := B.1 0 0; let q : ℂ := B.1 0 1; let r : ℂ := B.1 1 0; let t : ℂ := B.1 1 1
  have hdB : r * z.1 + t ≠ 0 := mobius_denom_ne_zero B z
  have hdA : c * ((p * z.1 + q) / (r * z.1 + t)) + d ≠ 0 := by
    simpa [mobiusAct_coe, mobiusComplex, c, d, p, q, r, t] using
      mobius_denom_ne_zero A (mobiusAct B z)
  have hdAB : (c * p + d * r) * z.1 + (c * q + d * t) ≠ 0 :=
    by simpa [Matrix.mul_apply, Fin.sum_univ_two, c, d, p, q, r, t] using
      mobius_denom_ne_zero (A * B) z
  have hlhs : mobiusComplex (A * B) z.1 =
      ((a * p + b * r) * z.1 + (a * q + b * t)) / ((c * p + d * r) * z.1 + (c * q + d * t)) := by
    simp [mobiusComplex, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, p, q, r, t]
  have hrhs : mobiusComplex A (mobiusComplex B z.1) =
      (a * ((p * z.1 + q) / (r * z.1 + t)) + b) / (c * ((p * z.1 + q) / (r * z.1 + t)) + d) :=
    rfl
  have _ := hdAB
  rw [hlhs, hrhs]
  have h1 : a * ((p * z.1 + q) / (r * z.1 + t)) + b =
      ((a * p + b * r) * z.1 + (a * q + b * t)) / (r * z.1 + t) := by
    rw [mul_div_assoc', div_add' _ _ _ hdB]; congr 1; ring
  have h2 : c * ((p * z.1 + q) / (r * z.1 + t)) + d =
      ((c * p + d * r) * z.1 + (c * q + d * t)) / (r * z.1 + t) := by
    rw [mul_div_assoc', div_add' _ _ _ hdB]; congr 1; ring
  have _ := hdA
  rw [h1, h2, div_div_div_cancel_right₀ hdB]

private lemma mobiusAct_continuous (A : SL2R) : Continuous (mobiusAct A) := by
  have hf : Continuous fun z : HypPlane =>
      (⟨mobiusComplex A z.1, mobiusComplex_im_pos A z⟩ : HypPlane) :=
    Continuous.subtype_mk
      (((continuous_const.mul continuous_subtype_val).add continuous_const).div
        ((continuous_const.mul continuous_subtype_val).add continuous_const)
        (mobius_denom_ne_zero A)) _
  exact hf.congr fun z => Subtype.ext (mobiusAct_coe A z).symm

private lemma sl2_eq_one_or_neg_one_of_fix (A : SL2R) (h : ∀ z : HypPlane, mobiusAct A z = z) :
    A = 1 ∨ A = -1 := by
  let a := A.1 0 0; let b := A.1 0 1; let c := A.1 1 0; let d := A.1 1 1
  have hfix : ∀ t : ℝ, 0 < t →
      ((a : ℂ) * (Complex.I * (t : ℂ)) + (b : ℂ)) =
        ((c : ℂ) * (Complex.I * (t : ℂ)) + (d : ℂ)) * (Complex.I * (t : ℂ)) := by
    intro t ht
    let zt : HypPlane := ⟨Complex.I * (t : ℂ), by simp [ht]⟩
    have hz : mobiusComplex A zt.1 = zt.1 :=
      (mobiusAct_coe A zt).symm.trans (congr_arg Subtype.val (h zt))
    simpa only [zt, a, b, c, d, mul_comm (Complex.I * (t : ℂ))] using
      (div_eq_iff (mobius_denom_ne_zero A zt)).mp hz
  have hre : ∀ t : ℝ, 0 < t → b = -(c * t * t) := fun t ht => by
    have := congr_arg Complex.re (hfix t ht)
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at this
    linarith
  have h1re := hre 1 one_pos
  have h2re := hre 2 zero_lt_two
  have hc : c = 0 := by linarith
  have hb : b = 0 := by linarith
  have had : a = d := by
    have := congr_arg Complex.im (hfix 1 one_pos)
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at this
    linarith
  have hdet : a * a = 1 := by
    have h0 : a * d - b * c = 1 := sl2_det A
    rw [hb, hc, ← had] at h0; linarith
  rcases mul_self_eq_one_iff.mp hdet with ha | ha
  · left
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, hb, hc, ← had]
  · right
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, hb, hc, ← had]

private lemma sl2_eq_or_neg_of_mobiusAct_eq (A B : SL2R)
    (h : ∀ z : HypPlane, mobiusAct A z = mobiusAct B z) :
    A = B ∨ A = -B := by
  have hfix : ∀ z : HypPlane, mobiusAct (B⁻¹ * A) z = z := fun z => by
    rw [mobiusAct_mul, h, ← mobiusAct_mul, inv_mul_cancel, mobiusAct_one]
  rcases sl2_eq_one_or_neg_one_of_fix (B⁻¹ * A) hfix with h1 | h1
  · left; calc A = B * (B⁻¹ * A) := by group
      _ = B := by rw [h1, mul_one]
  · right
    refine Subtype.ext ?_
    have hm : B⁻¹.1 * A.1 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := congr_arg Subtype.val h1
    have hBB : B.1 * B⁻¹.1 = 1 := congr_arg Subtype.val (mul_inv_cancel B)
    calc A.1 = B.1 * (B⁻¹.1 * A.1) := by rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]
      _ = -B.1 := by rw [hm, Matrix.mul_neg, Matrix.mul_one]

private lemma boundaryAct_coe (A : SL2R) (x : ℝ) :
    boundaryAct A (x : BoundaryCircle) =
      if A.1 1 0 * x + A.1 1 1 = 0 then (none : BoundaryCircle)
      else ((A.1 0 0 * x + A.1 0 1) / (A.1 1 0 * x + A.1 1 1) : ℝ) := rfl

private lemma boundaryAct_infty (A : SL2R) :
    boundaryAct A (none : BoundaryCircle) =
      if A.1 1 0 = 0 then (none : BoundaryCircle)
      else (A.1 0 0 / A.1 1 0 : ℝ) := rfl

private lemma boundaryAct_one (ξ : BoundaryCircle) : boundaryAct 1 ξ = ξ := by
  have h00 : (1 : SL2R).1 0 0 = 1 := rfl
  have h01 : (1 : SL2R).1 0 1 = 0 := rfl
  have h10 : (1 : SL2R).1 1 0 = 0 := rfl
  have h11 : (1 : SL2R).1 1 1 = 1 := rfl
  cases ξ with
  | none => rw [boundaryAct_infty, h10, if_pos rfl]
  | some x =>
    change boundaryAct 1 (x : BoundaryCircle) = (x : BoundaryCircle)
    rw [boundaryAct_coe, h00, h01, h10, h11, if_neg (by norm_num)]
    exact congr_arg OnePoint.some (by ring)

private lemma boundaryAct_neg (A : SL2R) (ξ : BoundaryCircle) :
    boundaryAct (-A) ξ = boundaryAct A ξ := by
  cases ξ with
  | none =>
    rw [boundaryAct_infty, boundaryAct_infty]
    have h10 : (-A).1 1 0 = -A.1 1 0 := rfl
    have h00 : (-A).1 0 0 = -A.1 0 0 := rfl
    rw [h10, h00]
    by_cases hc : A.1 1 0 = 0
    · rw [if_pos (neg_eq_zero.mpr hc), if_pos hc]
    · rw [if_neg (neg_ne_zero.mpr hc), if_neg hc, neg_div_neg_eq]
  | some x =>
    change boundaryAct (-A) (x : BoundaryCircle) = boundaryAct A (x : BoundaryCircle)
    rw [boundaryAct_coe, boundaryAct_coe]
    have hd : (-A).1 1 0 * x + (-A).1 1 1 = -(A.1 1 0 * x + A.1 1 1) := by
      change (-A.1 1 0) * x + (-A.1 1 1) = _; ring
    have hn : (-A).1 0 0 * x + (-A).1 0 1 = -(A.1 0 0 * x + A.1 0 1) := by
      change (-A.1 0 0) * x + (-A.1 0 1) = _; ring
    rw [hd, hn]
    by_cases hc : A.1 1 0 * x + A.1 1 1 = 0
    · rw [if_pos (neg_eq_zero.mpr hc), if_pos hc]
    · rw [if_neg (neg_ne_zero.mpr hc), if_neg hc, neg_div_neg_eq]

private lemma boundaryAct_mul (A B : SL2R) (ξ : BoundaryCircle) :
    boundaryAct (A * B) ξ = boundaryAct A (boundaryAct B ξ) := by
  let a := A.1 0 0; let b := A.1 0 1; let c := A.1 1 0; let d := A.1 1 1
  let p := B.1 0 0; let q := B.1 0 1; let r := B.1 1 0; let t := B.1 1 1
  have hdetB : p * t - q * r = 1 := sl2_det B
  have h00 : (A * B).1 0 0 = a * p + b * r := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, p, r]
  have h01 : (A * B).1 0 1 = a * q + b * t := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, q, t]
  have h10 : (A * B).1 1 0 = c * p + d * r := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, c, d, p, r]
  have h11 : (A * B).1 1 1 = c * q + d * t := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, c, d, q, t]
  cases ξ with
  | none =>
    rw [boundaryAct_infty, boundaryAct_infty, h00, h10]
    change (if c * p + d * r = 0 then (none : BoundaryCircle)
        else (((a * p + b * r) / (c * p + d * r) : ℝ) : BoundaryCircle)) =
      boundaryAct A (if r = 0 then none else ((p / r : ℝ) : BoundaryCircle))
    by_cases hr : r = 0
    · have hp : p ≠ 0 := fun hp0 => by simp [hr, hp0] at hdetB
      simp only [hr, mul_zero, add_zero, ↓reduceIte, boundaryAct_infty]
      by_cases hc : c = 0
      · simp [hc, show A.1 1 0 = 0 from hc]
      · have hcp : c * p ≠ 0 := mul_ne_zero hc hp
        exact (if_neg hcp).trans ((congr_arg OnePoint.some (mul_div_mul_right a c hp)).trans
          (if_neg (show A.1 1 0 ≠ 0 from hc)).symm)
    · simp only [hr, ↓reduceIte, boundaryAct_coe]
      have heq1 : A.1 1 0 * (p / r) + A.1 1 1 = (c * p + d * r) / r := by
        change c * (p / r) + d = _; field_simp [hr]
      have heq2 : A.1 0 0 * (p / r) + A.1 0 1 = (a * p + b * r) / r := by
        change a * (p / r) + b = _; field_simp [hr]
      by_cases hcp : c * p + d * r = 0
      · have h1 : A.1 1 0 * (p / r) + A.1 1 1 = 0 := by rw [heq1, hcp, zero_div]
        exact (if_pos hcp).trans (if_pos h1).symm
      · have h1 : A.1 1 0 * (p / r) + A.1 1 1 ≠ 0 := by rw [heq1]; exact div_ne_zero hcp hr
        refine (if_neg hcp).trans (Eq.trans ?_ (if_neg h1).symm)
        exact congr_arg OnePoint.some (by rw [heq1, heq2, div_div_div_cancel_right₀ hr])
  | some x =>
    change boundaryAct (A * B) (x : BoundaryCircle) =
      boundaryAct A (boundaryAct B (x : BoundaryCircle))
    rw [boundaryAct_coe, boundaryAct_coe, h00, h01, h10, h11]
    change (if (c * p + d * r) * x + (c * q + d * t) = 0 then (none : BoundaryCircle)
        else ((((a * p + b * r) * x + (a * q + b * t)) /
          ((c * p + d * r) * x + (c * q + d * t)) : ℝ) : BoundaryCircle)) =
      boundaryAct A
        (if r * x + t = 0 then none else (((p * x + q) / (r * x + t) : ℝ) : BoundaryCircle))
    by_cases hrt : r * x + t = 0
    · have hpxq : p * x + q ≠ 0 := by
        intro h0
        have : r * (p * x + q) - p * (r * x + t) = -1 := by nlinarith
        simp [hrt, h0] at this
      have hcd : (c * p + d * r) * x + (c * q + d * t) = c * (p * x + q) := by
        linear_combination d * hrt
      have hab : (a * p + b * r) * x + (a * q + b * t) = a * (p * x + q) := by
        linear_combination b * hrt
      refine Eq.trans ?_ (congr_arg (boundaryAct A) (if_pos hrt)).symm
      rw [boundaryAct_infty, hcd, hab]
      by_cases hc : c = 0
      · exact (if_pos (by rw [hc, zero_mul])).trans (if_pos (show A.1 1 0 = 0 from hc)).symm
      · exact (if_neg (mul_ne_zero hc hpxq)).trans
          ((congr_arg OnePoint.some (mul_div_mul_right a c hpxq)).trans
            (if_neg (show A.1 1 0 ≠ 0 from hc)).symm)
    · refine Eq.trans ?_ (congr_arg (boundaryAct A) (if_neg hrt)).symm
      rw [boundaryAct_coe]
      have heq1 : A.1 1 0 * ((p * x + q) / (r * x + t)) + A.1 1 1 =
          ((c * p + d * r) * x + (c * q + d * t)) / (r * x + t) := by
        change c * ((p * x + q) / (r * x + t)) + d = _
        rw [mul_div_assoc', div_add' _ _ _ hrt]; congr 1; ring
      have heq2 : A.1 0 0 * ((p * x + q) / (r * x + t)) + A.1 0 1 =
          ((a * p + b * r) * x + (a * q + b * t)) / (r * x + t) := by
        change a * ((p * x + q) / (r * x + t)) + b = _
        rw [mul_div_assoc', div_add' _ _ _ hrt]; congr 1; ring
      by_cases hcd : (c * p + d * r) * x + (c * q + d * t) = 0
      · have h1 : A.1 1 0 * ((p * x + q) / (r * x + t)) + A.1 1 1 = 0 := by
          rw [heq1, hcd, zero_div]
        exact (if_pos hcd).trans (if_pos h1).symm
      · have h1 : A.1 1 0 * ((p * x + q) / (r * x + t)) + A.1 1 1 ≠ 0 := by
          rw [heq1]; exact div_ne_zero hcd hrt
        refine (if_neg hcd).trans (Eq.trans ?_ (if_neg h1).symm)
        exact congr_arg OnePoint.some (by rw [heq1, heq2, div_div_div_cancel_right₀ hrt])

private lemma boundaryAct_left_inv (A : SL2R) :
    Function.LeftInverse (boundaryAct A⁻¹) (boundaryAct A) := fun ξ => by
  rw [← boundaryAct_mul, inv_mul_cancel, boundaryAct_one]

private lemma boundaryAct_injective (A : SL2R) : Function.Injective (boundaryAct A) :=
  (boundaryAct_left_inv A).injective

/-! Elementary generators of `SL₂(ℝ)`: translations, diagonal scalings, and inversion. -/

private noncomputable def transMat (t : ℝ) : SL2R :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

private noncomputable def diagMat (a : ℝ) (ha : a ≠ 0) : SL2R :=
  ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩

private noncomputable def invMat : SL2R :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private lemma mat2_entries (a b c d : ℝ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = a ∧
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = b ∧
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = c ∧
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma sl2_factor (A : SL2R) :
    (∃ (a : ℝ) (ha : a ≠ 0) (t : ℝ), A = transMat t * diagMat a ha) ∨
      ∃ (t₁ t₂ a : ℝ) (ha : a ≠ 0),
        A = transMat t₁ * (diagMat a ha * (invMat * transMat t₂)) := by
  let a := A.1 0 0; let b := A.1 0 1; let c := A.1 1 0; let d := A.1 1 1
  have hdet : a * d - b * c = 1 := sl2_det A
  have hmul_eq : ∀ X Y Z : SL2R,
      X.1 0 0 = Y.1 0 0 * Z.1 0 0 + Y.1 0 1 * Z.1 1 0 →
      X.1 0 1 = Y.1 0 0 * Z.1 0 1 + Y.1 0 1 * Z.1 1 1 →
      X.1 1 0 = Y.1 1 0 * Z.1 0 0 + Y.1 1 1 * Z.1 1 0 →
      X.1 1 1 = Y.1 1 0 * Z.1 0 1 + Y.1 1 1 * Z.1 1 1 → X = Y * Z := by
    intro X Y Z h00 h01 h10 h11
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> assumption
  by_cases hc : c = 0
  · left
    have ha : a ≠ 0 := fun h0 => by simp [hc, h0] at hdet
    have had : a * d = 1 := by rw [hc, mul_zero, sub_zero] at hdet; exact hdet
    have hd : d = a⁻¹ := eq_inv_of_mul_eq_one_right had
    refine ⟨a, ha, b * a, hmul_eq A (transMat (b * a)) (diagMat a ha) ?_ ?_ ?_ ?_⟩
    · change a = 1 * a + b * a * 0; ring
    · change b = 1 * 0 + b * a * a⁻¹; rw [mul_assoc, mul_inv_cancel₀ ha]; ring
    · change c = 0 * a + 1 * 0; rw [hc]; ring
    · change d = 0 * 0 + 1 * a⁻¹; rw [hd]; ring
  · right
    have hci : c⁻¹ ≠ 0 := inv_ne_zero hc
    let M₁ : SL2R := invMat * transMat (d / c)
    have hM₁ : M₁.1 0 0 = 0 ∧ M₁.1 0 1 = -1 ∧ M₁.1 1 0 = 1 ∧ M₁.1 1 1 = d / c := by
      simp only [M₁, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      exact ⟨by change (0 : ℝ) * 1 + -1 * 0 = 0; ring,
        by change (0 : ℝ) * (d / c) + -1 * 1 = -1; ring,
        by change (1 : ℝ) * 1 + 0 * 0 = 1; ring,
        by change (1 : ℝ) * (d / c) + 0 * 1 = d / c; ring⟩
    let M₂ : SL2R := diagMat c⁻¹ hci * M₁
    have hM₂ : M₂.1 0 0 = 0 ∧ M₂.1 0 1 = -c⁻¹ ∧ M₂.1 1 0 = c ∧ M₂.1 1 1 = d := by
      simp only [M₂, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        hM₁.1, hM₁.2.1, hM₁.2.2.1, hM₁.2.2.2]
      refine ⟨by change c⁻¹ * 0 + 0 * 1 = 0; ring,
        by change c⁻¹ * -1 + 0 * (d / c) = -c⁻¹; ring,
        by change (0 : ℝ) * 0 + (c⁻¹)⁻¹ * 1 = c; simp,
        by change (0 : ℝ) * -1 + (c⁻¹)⁻¹ * (d / c) = d; rw [inv_inv, mul_div_cancel₀ d hc]; ring⟩
    refine ⟨a / c, d / c, c⁻¹, hci, hmul_eq A (transMat (a / c)) M₂ ?_ ?_ ?_ ?_⟩
    · rw [hM₂.1, hM₂.2.2.1]; change a = 1 * 0 + a / c * c; field_simp [hc]; ring
    · rw [hM₂.2.1, hM₂.2.2.2]; change b = 1 * -c⁻¹ + a / c * d
      field_simp [hc]; linarith
    · rw [hM₂.1, hM₂.2.2.1]; change c = 0 * 0 + 1 * c; ring
    · rw [hM₂.2.1, hM₂.2.2.2]; change d = 0 * -c⁻¹ + 1 * d; ring

private lemma tendsto_coe_cocompact_infty :
    Tendsto (fun x : ℝ => (x : BoundaryCircle)) (cocompact ℝ) (𝓝 (none : BoundaryCircle)) :=
by
  refine Filter.tendsto_def.mpr fun s hs => ?_
  obtain ⟨U, hUs, hUo, hinfU⟩ := mem_nhds_iff.mp hs
  have hinf' : (none : OnePoint ℝ) ∈ U := hinfU
  have hcl : IsCompact ((OnePoint.some : ℝ → OnePoint ℝ) ⁻¹' Uᶜ) :=
    ((OnePoint.isOpen_iff_of_mem' hinf').mp hUo).1
  exact Filter.mem_of_superset hcl.compl_mem_cocompact fun x (hx : (x : OnePoint ℝ) ∉ Uᶜ) =>
    hUs (not_not.mp hx)

private lemma boundaryAct_trans_coe (t x : ℝ) :
    boundaryAct (transMat t) (x : BoundaryCircle) = ((x + t : ℝ) : BoundaryCircle) := by
  rw [boundaryAct_coe]
  have h1 : (transMat t).1 1 0 * x + (transMat t).1 1 1 = 1 := by change (0 : ℝ) * x + 1 = 1; ring
  have h2 : (transMat t).1 0 0 * x + (transMat t).1 0 1 = x + t := by
    change (1 : ℝ) * x + t = x + t; ring
  exact (if_neg (by rw [h1]; exact one_ne_zero)).trans
    (congr_arg OnePoint.some (by rw [h1, h2, div_one]))

private lemma boundaryAct_trans_infty (t : ℝ) :
    boundaryAct (transMat t) none = none := by
  rw [boundaryAct_infty]; exact if_pos rfl

private lemma boundaryAct_diag_coe (a : ℝ) (ha : a ≠ 0) (x : ℝ) :
    boundaryAct (diagMat a ha) (x : BoundaryCircle) = ((a * a * x : ℝ) : BoundaryCircle) := by
  rw [boundaryAct_coe]
  change (if (0 : ℝ) * x + a⁻¹ = 0 then none
    else (((a * x + 0) / (0 * x + a⁻¹) : ℝ) : BoundaryCircle)) = _
  simp only [zero_mul, zero_add, add_zero, inv_eq_zero, ha, ↓reduceIte, div_inv_eq_mul]
  exact congr_arg _ (by ring)

private lemma boundaryAct_diag_infty (a : ℝ) (ha : a ≠ 0) :
    boundaryAct (diagMat a ha) none = none := by
  rw [boundaryAct_infty]; exact if_pos rfl

private lemma boundaryAct_inv_infty :
    boundaryAct invMat none = ((0 : ℝ) : BoundaryCircle) := by
  rw [boundaryAct_infty]
  have h1 : invMat.1 1 0 = 1 := rfl
  have h0 : invMat.1 0 0 = 0 := rfl
  exact (if_neg (by rw [h1]; exact one_ne_zero)).trans
    (congr_arg OnePoint.some (by rw [h1, h0, zero_div]))

private lemma boundaryAct_inv_zero :
    boundaryAct invMat ((0 : ℝ) : BoundaryCircle) = none := by
  rw [boundaryAct_coe]
  change (if (1 : ℝ) * 0 + 0 = 0 then none else _) = none
  simp

private lemma boundaryAct_inv_ne (x : ℝ) (hx : x ≠ 0) :
    boundaryAct invMat (x : BoundaryCircle) = ((-x⁻¹ : ℝ) : BoundaryCircle) := by
  rw [boundaryAct_coe]
  have h1 : invMat.1 1 0 * x + invMat.1 1 1 = x := by change (1 : ℝ) * x + 0 = x; ring
  have h2 : invMat.1 0 0 * x + invMat.1 0 1 = -1 := by change (0 : ℝ) * x + -1 = -1; ring
  exact (if_neg (by rw [h1]; exact hx)).trans
    (congr_arg OnePoint.some (by rw [h1, h2, neg_div, one_div]))

private lemma continuous_from_boundaryCircle {Y : Type*} [TopologicalSpace Y]
    {f : BoundaryCircle → Y}
    (hinf : Tendsto (fun x : ℝ => f (x : BoundaryCircle)) (cocompact ℝ) (𝓝 (f none)))
    (hcoe : Continuous fun x : ℝ => f (x : BoundaryCircle)) : Continuous f := by
  rw [continuous_def]
  intro V hV
  by_cases hmem : (none : OnePoint ℝ) ∈ f ⁻¹' V
  · rw [OnePoint.isOpen_iff_of_mem' hmem]
    refine ⟨?_, hV.preimage hcoe⟩
    obtain ⟨K, hK, hsub⟩ := Filter.hasBasis_cocompact.mem_iff.mp (hinf (hV.mem_nhds hmem))
    exact hK.of_isClosed_subset (hV.preimage hcoe).isClosed_compl fun x (hx : f x ∉ V) =>
      Classical.byContradiction fun hKx => hx (hsub hKx)
  · have hsub : f ⁻¹' V = (OnePoint.some : ℝ → OnePoint ℝ) '' ((fun x : ℝ => f x) ⁻¹' V) := by
      ext ξ; cases ξ with
      | none => exact ⟨fun h => False.elim (hmem h),
          fun ⟨_, _, h⟩ => False.elim (Option.some_ne_none _ h)⟩
      | some x => exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, he⟩ => OnePoint.coe_injective he ▸ hy⟩
    rw [hsub]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (hV.preimage hcoe)

private lemma boundaryAct_continuous_trans (t : ℝ) : Continuous (boundaryAct (transMat t)) := by
  refine continuous_from_boundaryCircle ?_ ?_
  · simp_rw [boundaryAct_trans_coe, boundaryAct_trans_infty]
    refine tendsto_coe_cocompact_infty.comp
      (Filter.hasBasis_cocompact.tendsto_right_iff.mpr fun K hK => ?_)
    exact Filter.mem_of_superset
      (hK.image (f := fun y : ℝ => y - t) (continuous_id.sub continuous_const)).compl_mem_cocompact
      fun x hx hm => hx ⟨x + t, hm, by ring⟩
  · simp_rw [boundaryAct_trans_coe]
    exact OnePoint.continuous_coe.comp (continuous_id.add continuous_const)

private lemma boundaryAct_continuous_diag (a : ℝ) (ha : a ≠ 0) :
    Continuous (boundaryAct (diagMat a ha)) := by
  have ha2 : a * a ≠ 0 := mul_ne_zero ha ha
  refine continuous_from_boundaryCircle ?_ ?_
  · simp_rw [boundaryAct_diag_coe a ha, boundaryAct_diag_infty a ha]
    refine tendsto_coe_cocompact_infty.comp (Filter.hasBasis_cocompact.tendsto_right_iff.mpr ?_)
    intro K hK
    exact Filter.mem_of_superset
      (hK.image (f := fun y : ℝ => (a * a)⁻¹ * y)
      (continuous_const.mul continuous_id)).compl_mem_cocompact
      fun x hx hm => hx ⟨a * a * x, hm, by field_simp [ha2]⟩
  · simp_rw [boundaryAct_diag_coe]
    exact OnePoint.continuous_coe.comp (continuous_const.mul continuous_id)

private lemma boundaryAct_continuous_inv : Continuous (boundaryAct invMat) := by
  have hrc : Tendsto (fun x : ℝ => -x⁻¹) (cocompact ℝ) (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine Filter.mem_of_superset
      (isCompact_Icc (a := -(ε⁻¹)) (b := ε⁻¹)).compl_mem_cocompact fun x hx => ?_
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    change dist (-x⁻¹) 0 < ε
    rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_inv, ← inv_inv ε]
    refine inv_strictAnti₀ (inv_pos.mpr hε) ?_
    rcases hx with h1 | h2
    · rw [abs_of_neg (lt_trans h1 (neg_neg_of_pos (inv_pos.mpr hε)))]; linarith
    · exact lt_of_lt_of_le h2 (le_abs_self x)
  have hr0 : Tendsto (fun x : ℝ => -x⁻¹) (𝓝[≠] (0 : ℝ)) (cocompact ℝ) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    have hM0 : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
    let R : ℝ := max M 1 + 1
    have hR : 0 < R := by positivity
    refine Filter.mem_of_superset
      (Filter.inter_mem_inf (Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr hR))
        (Filter.mem_principal_self ({(0 : ℝ)}ᶜ))) ?_
    rintro x ⟨hx1, hx2⟩ hxK
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx1
    have hpos : 0 < |x| := abs_pos.mpr hx2
    have hleM : |x|⁻¹ ≤ M := by
      have := hM hxK
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_inv] at this
    have hleR : |x|⁻¹ < R := lt_of_le_of_lt (le_trans hleM (le_max_left M 1)) (by simp [R])
    have _ := hM0
    linarith [(lt_inv_comm₀ hpos hR).mp hx1]
  refine continuous_from_boundaryCircle ?_ (continuous_iff_continuousAt.mpr fun x => ?_)
  · rw [boundaryAct_inv_infty]
    have hfn : (fun x : ℝ => boundaryAct invMat (x : BoundaryCircle)) =ᶠ[cocompact ℝ]
        fun x : ℝ => ((-x⁻¹ : ℝ) : BoundaryCircle) :=
      Filter.mem_of_superset (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact
        fun x hx => boundaryAct_inv_ne x (by simpa using hx)
    exact (OnePoint.continuous_coe.continuousAt.tendsto.comp hrc).congr' hfn.symm
  · by_cases hx : x = 0
    · subst hx
      change Tendsto (fun y : ℝ => boundaryAct invMat (y : BoundaryCircle)) (𝓝 0)
        (𝓝 (boundaryAct invMat ((0 : ℝ) : BoundaryCircle)))
      rw [boundaryAct_inv_zero]
      have hsp : 𝓝 (0 : ℝ) = 𝓝[≠] (0 : ℝ) ⊔ pure (0 : ℝ) := by
        rw [← nhdsWithin_univ, ← compl_union_self ({(0 : ℝ)} : Set ℝ),
          nhdsWithin_union, nhdsWithin_singleton]
      rw [hsp, tendsto_sup]
      refine ⟨?_, fun s hs => by
        change boundaryAct invMat ((0 : ℝ) : BoundaryCircle) ∈ s
        rw [boundaryAct_inv_zero]; exact mem_of_mem_nhds hs⟩
      have hfn : (fun y : ℝ => boundaryAct invMat (y : BoundaryCircle)) =ᶠ[𝓝[≠] (0 : ℝ)]
          fun y : ℝ => ((-y⁻¹ : ℝ) : BoundaryCircle) :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun y hy =>
          boundaryAct_inv_ne y (by simpa using hy)
      exact (tendsto_coe_cocompact_infty.comp hr0).congr' hfn.symm
    · change Tendsto (fun y : ℝ => boundaryAct invMat (y : BoundaryCircle)) (𝓝 x)
        (𝓝 (boundaryAct invMat (x : BoundaryCircle)))
      rw [boundaryAct_inv_ne x hx]
      have hfn : (fun y : ℝ => boundaryAct invMat (y : BoundaryCircle)) =ᶠ[𝓝 x]
          fun y : ℝ => ((-y⁻¹ : ℝ) : BoundaryCircle) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy =>
          boundaryAct_inv_ne y (by simpa using hy)
      exact (OnePoint.continuous_coe.continuousAt.tendsto.comp
        ((continuousAt_inv₀ hx).neg)).congr' hfn.symm

private lemma boundaryAct_continuous (A : SL2R) : Continuous (boundaryAct A) := by
  have hmul : ∀ X Y : SL2R, Continuous (boundaryAct X) → Continuous (boundaryAct Y) →
      Continuous (boundaryAct (X * Y)) := fun X Y hX hY => by
    have heq : boundaryAct (X * Y) = boundaryAct X ∘ boundaryAct Y :=
      funext (boundaryAct_mul X Y)
    rw [heq]; exact hX.comp hY
  rcases sl2_factor A with ⟨a, ha, t, rfl⟩ | ⟨t₁, t₂, a, ha, rfl⟩
  · exact hmul _ _ (boundaryAct_continuous_trans t) (boundaryAct_continuous_diag a ha)
  · exact hmul _ _ (boundaryAct_continuous_trans t₁)
      (hmul _ _ (boundaryAct_continuous_diag a ha)
        (hmul _ _ boundaryAct_continuous_inv (boundaryAct_continuous_trans t₂)))

private noncomputable def boundaryHomeo (A : SL2R) : BoundaryCircle ≃ₜ BoundaryCircle where
  toFun := boundaryAct A
  invFun := boundaryAct A⁻¹
  left_inv := boundaryAct_left_inv A
  right_inv := fun ξ => by rw [← boundaryAct_mul, mul_inv_cancel, boundaryAct_one]
  continuous_toFun := boundaryAct_continuous A
  continuous_invFun := boundaryAct_continuous A⁻¹

private lemma geodesicMap_continuous {f : BoundaryCircle → BoundaryCircle}
    (hf : Function.Injective f) (hfc : Continuous f) :
    Continuous (geodesicMap f hf) :=
  ((isQuotientMap_sym2Pair.continuous_iff.mpr (continuous_sym2Pair.comp (hfc.prodMap hfc))).comp
    continuous_subtype_val).subtype_mk _

private def geodesicHomeo (φ : BoundaryCircle ≃ₜ BoundaryCircle) :
    GeodesicSpace ≃ₜ GeodesicSpace where
  toFun := geodesicMap φ φ.injective
  invFun := geodesicMap φ.symm φ.symm.injective
  left_inv := fun c => Subtype.ext (by simp [geodesicMap, Sym2.map_map])
  right_inv := fun c => Subtype.ext (by simp [geodesicMap, Sym2.map_map])
  continuous_toFun := geodesicMap_continuous φ.injective φ.continuous
  continuous_invFun := geodesicMap_continuous φ.symm.injective φ.symm.continuous

private lemma geodesicAct_eq (A : SL2R) (c : GeodesicSpace) :
    geodesicAct A c = geodesicMap (boundaryAct A) (boundaryAct_injective A) c := by
  unfold geodesicAct
  rw [dif_pos (boundaryAct_injective A)]

private lemma geodesicAct_val (A : SL2R) (c : GeodesicSpace) :
    (geodesicAct A c).1 = Sym2.map (boundaryAct A) c.1 :=
  congr_arg Subtype.val (geodesicAct_eq A c)

private lemma geodesicAct_eq_homeo (A : SL2R) :
    geodesicAct A = geodesicHomeo (boundaryHomeo A) :=
  funext (geodesicAct_eq A)

private lemma geodesicAct_one (c : GeodesicSpace) : geodesicAct 1 c = c := by
  rw [geodesicAct_eq]
  refine Subtype.ext ?_
  have h : boundaryAct 1 = id := funext boundaryAct_one
  simp [geodesicMap, h]

private lemma geodesicAct_neg (A : SL2R) (c : GeodesicSpace) :
    geodesicAct (-A) c = geodesicAct A c := by
  rw [geodesicAct_eq, geodesicAct_eq]
  refine Subtype.ext ?_
  have h : boundaryAct (-A) = boundaryAct A := funext (boundaryAct_neg A)
  simp [geodesicMap, h]

private lemma geodesicAct_mul (A B : SL2R) (c : GeodesicSpace) :
    geodesicAct (A * B) c = geodesicAct A (geodesicAct B c) := by
  rw [geodesicAct_eq, geodesicAct_eq, geodesicAct_eq]
  refine Subtype.ext ?_
  have h : boundaryAct (A * B) = boundaryAct A ∘ boundaryAct B := funext (boundaryAct_mul A B)
  simp [geodesicMap, Sym2.map_map, h]

private lemma marking_rho_mul {Γ : Type u} [Group Γ] (h : FuchsianMarking Γ) (γ₁ γ₂ : Γ) :
    h.rho (γ₁ * γ₂) = h.rho γ₁ * h.rho γ₂ ∨ h.rho (γ₁ * γ₂) = -(h.rho γ₁ * h.rho γ₂) :=
  sl2_eq_or_neg_of_mobiusAct_eq _ _ fun z => by rw [h.map_mul, mobiusAct_mul]

private lemma marking_mobius_inv {Γ : Type u} [Group Γ] (h : FuchsianMarking Γ)
    (γ : Γ) (z : HypPlane) :
    mobiusAct (h.rho γ⁻¹) (mobiusAct (h.rho γ) z) = z := by
  rw [← h.map_mul, inv_mul_cancel, h.map_one]

private lemma marking_geodesic_one {Γ : Type u} [Group Γ] (h : FuchsianMarking Γ)
    (c : GeodesicSpace) :
    geodesicAct (h.rho 1) c = c := by
  rcases sl2_eq_one_or_neg_one_of_fix (h.rho 1) h.map_one with h1 | h1
  · rw [h1, geodesicAct_one]
  · rw [h1, geodesicAct_neg, geodesicAct_one]

private lemma marking_geodesic_mul {Γ : Type u} [Group Γ] (h : FuchsianMarking Γ)
    (γ₁ γ₂ : Γ) (c : GeodesicSpace) :
    geodesicAct (h.rho (γ₁ * γ₂)) c = geodesicAct (h.rho γ₁) (geodesicAct (h.rho γ₂) c) := by
  rcases marking_rho_mul h γ₁ γ₂ with hm | hm
  · rw [hm, geodesicAct_mul]
  · rw [hm, geodesicAct_neg, geodesicAct_mul]

private lemma marking_geodesic_inv {Γ : Type u} [Group Γ] (h : FuchsianMarking Γ)
    (γ : Γ) (c : GeodesicSpace) :
    geodesicAct (h.rho γ⁻¹) (geodesicAct (h.rho γ) c) = c := by
  rw [← marking_geodesic_mul, inv_mul_cancel, marking_geodesic_one]

/-! ### Section 2: Cayley homeomorphisms, compact exhaustion, and transverse intersections -/

private abbrev UnitDisk : Type := {w : ℂ // ‖w‖ < 1}

private abbrev UnitCircle : Type := {w : ℂ // ‖w‖ = 1}

private instance : CompactSpace UnitCircle :=
  isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_eq continuous_norm continuous_const)
      fun _ (hw : ‖_‖ = 1) => by simp [Metric.mem_closedBall, dist_zero_right, hw])

private lemma add_I_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := by
  intro h0
  have := congr_arg Complex.im h0
  simp at this
  linarith

private lemma normSq_sub_I_lt_add_I {z : ℂ} (hz : 0 < z.im) :
    ‖z - Complex.I‖ < ‖z + Complex.I‖ := by
  have hpos : 0 ≤ ‖z - Complex.I‖ := norm_nonneg _
  have hsq : Complex.normSq (z - Complex.I) < Complex.normSq (z + Complex.I) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  rw [← Complex.sq_norm, ← Complex.sq_norm] at hsq
  nlinarith [norm_nonneg (z + Complex.I)]

private noncomputable def cayleyToDisk (z : HypPlane) : UnitDisk :=
  ⟨(z.1 - Complex.I) / (z.1 + Complex.I), by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (add_I_ne_zero_of_im_nonneg z.2.le))]
    exact normSq_sub_I_lt_add_I z.2⟩

private lemma one_sub_ne_zero_of_disk (w : UnitDisk) : (1 : ℂ) - w.1 ≠ 0 := by
  intro h0
  have hw : w.1 = 1 := (sub_eq_zero.mp h0).symm
  have := w.2
  simp [hw] at this

private lemma disk_to_hyp_im (w : UnitDisk) :
    0 < (Complex.I * (1 + w.1) / (1 - w.1)).im := by
  rw [Complex.div_im]
  have hns : 0 < Complex.normSq (1 - w.1) :=
    Complex.normSq_pos.mpr (one_sub_ne_zero_of_disk w)
  have hnum : (Complex.I * (1 + w.1)).im * (1 - w.1).re -
      (Complex.I * (1 + w.1)).re * (1 - w.1).im = 1 - Complex.normSq w.1 := by
    simp [Complex.normSq_apply]; ring
  have hw2 : Complex.normSq w.1 < 1 := by
    rw [← Complex.sq_norm]; nlinarith [w.2, norm_nonneg w.1]
  rw [← sub_div, hnum]
  exact div_pos (by linarith) hns

private noncomputable def cayleyFromDisk (w : UnitDisk) : HypPlane :=
  ⟨Complex.I * (1 + w.1) / (1 - w.1), disk_to_hyp_im w⟩

private noncomputable def cayleyDisk : HypPlane ≃ₜ UnitDisk where
  toFun := cayleyToDisk
  invFun := cayleyFromDisk
  left_inv := fun z => Subtype.ext (by
    change Complex.I * (1 + (z.1 - Complex.I) / (z.1 + Complex.I)) /
        (1 - (z.1 - Complex.I) / (z.1 + Complex.I)) = z.1
    have hz := add_I_ne_zero_of_im_nonneg z.2.le
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hz]
    ring)
  right_inv := fun w => Subtype.ext (by
    change (Complex.I * (1 + w.1) / (1 - w.1) - Complex.I) /
        (Complex.I * (1 + w.1) / (1 - w.1) + Complex.I) = w.1
    have hw := one_sub_ne_zero_of_disk w
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hw]
    ring)
  continuous_toFun := Continuous.subtype_mk
    (((continuous_subtype_val.sub continuous_const).div
      (continuous_subtype_val.add continuous_const)
      fun z => add_I_ne_zero_of_im_nonneg z.2.le)) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_const.mul (continuous_const.add continuous_subtype_val)).div
      (continuous_const.sub continuous_subtype_val) one_sub_ne_zero_of_disk) _

private lemma real_cayley_norm (x : ℝ) : ‖((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)‖ = 1 := by
  have hne : (x : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hne)]
  have hsq : Complex.normSq ((x : ℂ) - Complex.I) = Complex.normSq ((x : ℂ) + Complex.I) := by
    simp [Complex.normSq_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rwa [← Complex.sq_norm, ← Complex.sq_norm] at hsq)

private noncomputable def cayleyCircleFun : BoundaryCircle → UnitCircle
  | some x => ⟨((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I), real_cayley_norm x⟩
  | none => ⟨1, norm_one⟩

private lemma cayleyCircleFun_bijective : Function.Bijective cayleyCircleFun := by
  refine ⟨?_, ?_⟩
  · intro ξ₁ ξ₂ h
    have hv := congr_arg Subtype.val h
    cases ξ₁ with
    | none =>
      cases ξ₂ with
      | none => rfl
      | some y =>
        exfalso
        have hne : (y : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
        have h1 : (1 : ℂ) * ((y : ℂ) + Complex.I) = (y : ℂ) - Complex.I :=
          (eq_div_iff hne).mp hv
        have := congr_arg Complex.im h1; simp at this; linarith
    | some x =>
      cases ξ₂ with
      | none =>
        exfalso
        have hne : (x : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
        have h1 : (x : ℂ) - Complex.I = (1 : ℂ) * ((x : ℂ) + Complex.I) :=
          (div_eq_iff hne).mp hv
        have := congr_arg Complex.im h1; simp at this; linarith
      | some y =>
        have hx : (x : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
        have hy : (y : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
        have hxy : ((x : ℂ) - Complex.I) * ((y : ℂ) + Complex.I) =
            ((y : ℂ) - Complex.I) * ((x : ℂ) + Complex.I) := (div_eq_div_iff hx hy).mp hv
        have him := congr_arg Complex.im hxy
        simp at him
        exact congr_arg some (by linarith)
  · rintro ⟨w, hw⟩
    by_cases hw1 : w = 1
    · exact ⟨none, Subtype.ext hw1.symm⟩
    · have hns : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw, one_pow]
      have hre1 : 1 - w.re ≠ 0 := by
        intro h0
        have hr : w.re = 1 := by linarith
        have hi : w.im = 0 := by
          simp only [Complex.normSq_apply, hr] at hns; nlinarith
        exact hw1 (Complex.ext hr hi)
      let x : ℝ := -w.im / (1 - w.re)
      refine ⟨some x, Subtype.ext ?_⟩
      change ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) = w
      have hne : (x : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
      rw [div_eq_iff hne]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, x]
        simp only [Complex.normSq_apply] at hns
        field_simp [hre1]; nlinarith
      · simp only [Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, x]
        simp only [Complex.normSq_apply] at hns
        field_simp [hre1]; nlinarith

private lemma cayleyCircleFun_continuous : Continuous cayleyCircleFun := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_from_boundaryCircle ?_ ?_
  · change Tendsto (fun x : ℝ => ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I))
      (cocompact ℝ) (𝓝 (1 : ℂ))
    rw [Metric.tendsto_nhds]
    intro ε hε
    refine Filter.mem_of_superset
      ((isCompact_Icc (a := -(2 / ε)) (b := 2 / ε)).compl_mem_cocompact) ?_
    intro x hx
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    have hne : (x : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
    have hdiff : ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) - 1 =
        (-2 * Complex.I) / ((x : ℂ) + Complex.I) := by field_simp [hne]; ring
    change dist (((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) 1 < ε
    rw [dist_eq_norm, hdiff, norm_div]
    have hnum : ‖(-2 : ℂ) * Complex.I‖ = 2 := by simp
    have hxabs : 2 / ε < |x| := by
      rcases hx with h1 | h2
      · rw [abs_of_neg (lt_trans h1 (neg_neg_of_pos (div_pos two_pos hε)))]; linarith
      · exact lt_of_lt_of_le h2 (le_abs_self x)
    have hden : |x| ≤ ‖(x : ℂ) + Complex.I‖ := by
      simpa using Complex.abs_re_le_norm ((x : ℂ) + Complex.I)
    rw [hnum, div_lt_iff₀ (norm_pos_iff.mpr hne)]
    have : 2 < |x| * ε := (div_lt_iff₀ hε).mp hxabs
    nlinarith
  · exact ((Complex.continuous_ofReal.sub continuous_const).div
      (Complex.continuous_ofReal.add continuous_const)
      fun x => add_I_ne_zero_of_im_nonneg (by simp))

private noncomputable def cayleyCircle : BoundaryCircle ≃ₜ UnitCircle :=
  let e : BoundaryCircle ≃ UnitCircle :=
    Equiv.ofBijective cayleyCircleFun cayleyCircleFun_bijective
  { toEquiv := e
    continuous_toFun := cayleyCircleFun_continuous
    continuous_invFun := by
      rw [continuous_iff_isClosed]
      intro F hF
      have himg : e.symm ⁻¹' F = cayleyCircleFun '' F := by
        ext w; constructor
        · intro hw; exact ⟨e.symm w, hw, e.apply_symm_apply w⟩
        · rintro ⟨ξ, hξ, rfl⟩; simpa [e] using hξ
      change IsClosed (e.symm ⁻¹' F)
      rw [himg]
      exact (hF.isCompact.image cayleyCircleFun_continuous).isClosed }

/-- Continuous chord-length function `‖C(ξ) - C(η)‖` on `G(ℍ²)`, strictly positive everywhere. -/
private noncomputable def geodChord (c : GeodesicSpace) : ℝ :=
  Sym2.lift ⟨fun a b : BoundaryCircle => ‖(cayleyCircle a).1 - (cayleyCircle b).1‖,
    fun a b => norm_sub_rev (cayleyCircle a).1 (cayleyCircle b).1⟩ c.1

private lemma geodChord_continuous : Continuous geodChord := by
  have hpair : Continuous fun p : BoundaryCircle × BoundaryCircle =>
      ‖(cayleyCircle p.1).1 - (cayleyCircle p.2).1‖ :=
    ((continuous_subtype_val.comp (cayleyCircle.continuous.comp continuous_fst)).sub
      (continuous_subtype_val.comp (cayleyCircle.continuous.comp continuous_snd))).norm
  have hlift : Continuous (Sym2.lift
      ⟨fun a b : BoundaryCircle => ‖(cayleyCircle a).1 - (cayleyCircle b).1‖,
        fun a b => norm_sub_rev (cayleyCircle a).1 (cayleyCircle b).1⟩) :=
    isQuotientMap_sym2Pair.continuous_iff.mpr hpair
  exact hlift.comp continuous_subtype_val

private lemma geodChord_pos (c : GeodesicSpace) : 0 < geodChord c := by
  rcases c with ⟨p, hp⟩
  induction p using Sym2.ind with
  | _ ξ η =>
    have hne : ξ ≠ η := fun h => hp (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
    have hcne : (cayleyCircle ξ).1 ≠ (cayleyCircle η).1 := fun h =>
      hne (cayleyCircle.injective (Subtype.ext h))
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hcne)

/-- Compact subset `{c ∈ G(ℍ²) | δ ≤ geodChord c}` for every `δ > 0`. -/
private lemma isCompact_geodChord_ge {δ : ℝ} (hδ : 0 < δ) :
    IsCompact {c : GeodesicSpace | δ ≤ geodChord c} := by
  let S : Set (BoundaryCircle × BoundaryCircle) :=
    {p | δ ≤ ‖(cayleyCircle p.1).1 - (cayleyCircle p.2).1‖}
  have hS_closed : IsClosed S :=
    isClosed_le continuous_const
      ((continuous_subtype_val.comp (cayleyCircle.continuous.comp continuous_fst)).sub
        (continuous_subtype_val.comp (cayleyCircle.continuous.comp continuous_snd))).norm
  have hS_comp : IsCompact S := hS_closed.isCompact
  have hnot_diag : ∀ p ∈ S, ¬ (s(p.1, p.2)).IsDiag := by
    rintro ⟨ξ, η⟩ hp hd
    have hEq : ξ = η := Sym2.mk_isDiag_iff.mp hd
    change δ ≤ ‖(cayleyCircle ξ).1 - (cayleyCircle η).1‖ at hp
    rw [hEq, sub_self, norm_zero] at hp
    linarith
  let f : S → GeodesicSpace := fun p => ⟨s(p.1.1, p.1.2), hnot_diag p.1 p.2⟩
  have hf_cont : Continuous f :=
    (continuous_sym2Pair.comp continuous_subtype_val).subtype_mk _
  have himg : Set.range f = {c : GeodesicSpace | δ ≤ geodChord c} := by
    ext ⟨q, hq⟩
    induction q using Sym2.ind with
    | _ ξ η =>
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨ξ', η'⟩, hp'⟩, heq⟩
        have hsym : s(ξ', η') = s(ξ, η) := congr_arg Subtype.val heq
        change δ ≤ geodChord ⟨s(ξ, η), hq⟩
        change δ ≤ Sym2.lift _ s(ξ, η)
        rw [← hsym]
        exact hp'
      · intro hge
        exact ⟨⟨(ξ, η), hge⟩, rfl⟩
  rw [← himg]
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  exact isCompact_range hf_cont

private lemma geodesicSpace_t2 : T2Space GeodesicSpace := by
  have hcircle_t2 : T2Space BoundaryCircle := cayleyCircle.symm.t2Space
  refine ⟨fun c₁ c₂ hne => ?_⟩
  rcases c₁ with ⟨q₁, hq₁⟩; rcases c₂ with ⟨q₂, hq₂⟩
  have hqne : q₁ ≠ q₂ := fun h => hne (Subtype.ext h)
  induction q₁ using Sym2.ind with
  | _ ξ₁ η₁ =>
    induction q₂ using Sym2.ind with
    | _ ξ₂ η₂ =>
      have hsep' : ∃ φ : Sym2 BoundaryCircle → ℝ, Continuous φ ∧
          φ (s(ξ₁, η₁)) ≠ φ (s(ξ₂, η₂)) := by
        by_cases h1 : ξ₁ ≠ ξ₂ ∧ ξ₁ ≠ η₂
        · refine ⟨Sym2.lift ⟨fun a b => min (dist (cayleyCircle ξ₁).1 (cayleyCircle a).1)
              (dist (cayleyCircle ξ₁).1 (cayleyCircle b).1), fun a b => min_comm _ _⟩,
            isQuotientMap_sym2Pair.continuous_iff.mpr
              ((continuous_const.dist
                  (continuous_subtype_val.comp (cayleyCircle.continuous.comp continuous_fst))).min
                (continuous_const.dist
                  (continuous_subtype_val.comp (cayleyCircle.continuous.comp continuous_snd)))),
            ?_⟩
          have hl : min (dist (cayleyCircle ξ₁).1 (cayleyCircle ξ₁).1)
              (dist (cayleyCircle ξ₁).1 (cayleyCircle η₁).1) = 0 := by
            simp [dist_self]
          have hr : 0 < min (dist (cayleyCircle ξ₁).1 (cayleyCircle ξ₂).1)
              (dist (cayleyCircle ξ₁).1 (cayleyCircle η₂).1) :=
            lt_min
              (dist_pos.mpr fun h => h1.1 (cayleyCircle.injective (Subtype.ext h)))
              (dist_pos.mpr fun h => h1.2 (cayleyCircle.injective (Subtype.ext h)))
          exact ne_of_lt (hl.trans_lt hr)
        · have hne1 : ξ₁ ≠ η₁ := fun h => hq₁ (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
          have hne2 : ξ₂ ≠ η₂ := fun h => hq₂ (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
          have h2 : η₁ ≠ ξ₂ ∧ η₁ ≠ η₂ := by
            have hnot : ¬ ((ξ₁ = ξ₂ ∧ η₁ = η₂) ∨ (ξ₁ = η₂ ∧ η₁ = ξ₂)) := by
              intro hh; exact hqne (Sym2.eq.mpr (Sym2.rel_iff'.mpr
                (hh.imp (fun h => Prod.ext h.1 h.2) (fun h => Prod.ext h.1 h.2))))
            by_cases ha : ξ₁ = ξ₂
            · subst ha
              exact ⟨hne1.symm, fun hb => hnot (Or.inl ⟨rfl, hb⟩)⟩
            · have hb : ξ₁ = η₂ := by tauto
              subst hb
              exact ⟨fun hc => hnot (Or.inr ⟨rfl, hc⟩), hne1.symm⟩
          refine ⟨Sym2.lift ⟨fun a b => min (dist (cayleyCircle η₁).1 (cayleyCircle a).1)
              (dist (cayleyCircle η₁).1 (cayleyCircle b).1), fun a b => min_comm _ _⟩,
            isQuotientMap_sym2Pair.continuous_iff.mpr
              ((continuous_const.dist
                  (continuous_subtype_val.comp (cayleyCircle.continuous.comp continuous_fst))).min
                (continuous_const.dist
                  (continuous_subtype_val.comp (cayleyCircle.continuous.comp continuous_snd)))),
            ?_⟩
          have hl : min (dist (cayleyCircle η₁).1 (cayleyCircle ξ₁).1)
              (dist (cayleyCircle η₁).1 (cayleyCircle η₁).1) = 0 := by
            simp [dist_self]
          have hr : 0 < min (dist (cayleyCircle η₁).1 (cayleyCircle ξ₂).1)
              (dist (cayleyCircle η₁).1 (cayleyCircle η₂).1) :=
            lt_min
              (dist_pos.mpr fun h => h2.1 (cayleyCircle.injective (Subtype.ext h)))
              (dist_pos.mpr fun h => h2.2 (cayleyCircle.injective (Subtype.ext h)))
          exact ne_of_lt (hl.trans_lt hr)
      obtain ⟨φ, hφ, hneφ⟩ := hsep'
      obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hneφ
      let ψ : GeodesicSpace → ℝ := φ ∘ Subtype.val
      have hψ : Continuous ψ := hφ.comp continuous_subtype_val
      exact ⟨ψ ⁻¹' U, ψ ⁻¹' V, hU.preimage hψ, hV.preimage hψ, hxU, hyV, hUV.preimage ψ⟩

private instance instT2GeodesicSpace : T2Space GeodesicSpace := geodesicSpace_t2

private instance instT2HypPlane : T2Space HypPlane :=
  inferInstanceAs (T2Space {z : ℂ // 0 < z.im})

private instance instBorelHypPlane : BorelSpace HypPlane := Subtype.borelSpace _

private instance instSecondCountableGeodesicSpace : SecondCountableTopology GeodesicSpace := by
  have hsc_circle : SecondCountableTopology BoundaryCircle :=
    cayleyCircle.isInducing.secondCountableTopology
  obtain ⟨B, hB_cnt, hB_nontriv, hB_basis⟩ :=
    TopologicalSpace.exists_countable_basis (BoundaryCircle × BoundaryCircle)
  have _ := hB_nontriv
  have hbasis_sym : TopologicalSpace.IsTopologicalBasis ((fun U => sym2Pair '' U) '' B) :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨U, hUB, rfl⟩; exact isOpenMap_sym2Pair U (hB_basis.isOpen hUB))
      (by
        intro q W hqW hWo
        obtain ⟨p, rfl⟩ := Quot.mk_surjective q
        obtain ⟨U, hUB, hpU, hUW⟩ := hB_basis.exists_subset_of_mem_open
          (show p ∈ sym2Pair ⁻¹' W from hqW) (hWo.preimage continuous_sym2Pair)
        exact ⟨sym2Pair '' U, ⟨U, hUB, rfl⟩, ⟨p, hpU, rfl⟩, image_subset_iff.mpr hUW⟩)
  have hsc_sym : SecondCountableTopology (Sym2 BoundaryCircle) :=
    ⟨⟨(fun U => sym2Pair '' U) '' B, hB_cnt.image _, hbasis_sym.eq_generateFrom⟩⟩
  have hind : Topology.IsInducing (Subtype.val : GeodesicSpace → Sym2 BoundaryCircle) := ⟨rfl⟩
  exact hind.secondCountableTopology

private lemma sigmaFinite_of_finiteOnCompacts {μ : Measure GeodesicSpace}
    (hμ : IsFiniteMeasureOnCompacts μ) : SigmaFinite μ :=
  ⟨⟨{ set := fun n : ℕ => {c : GeodesicSpace | (1 / ((n : ℝ) + 1)) ≤ geodChord c}
      set_mem := fun _ => trivial
      finite := fun n => hμ.lt_top_of_isCompact (isCompact_geodChord_ge (by positivity))
      spanning := by
        ext c
        simp only [mem_iUnion, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (geodChord_pos c)
        exact ⟨n, hn.le⟩ }⟩⟩

/-! Transverse intersection geometry and equivariance. -/

private lemma onGeodesicEndpoints_symm (ξ η : BoundaryCircle) (z : HypPlane) :
    onGeodesicEndpoints ξ η z ↔ onGeodesicEndpoints η ξ z := by
  cases ξ with
  | none => cases η <;> rfl
  | some x =>
    cases η with
    | none => rfl
    | some y =>
      exact ⟨fun ⟨hne, heq⟩ => ⟨hne.symm, by linear_combination heq⟩,
        fun ⟨hne, heq⟩ => ⟨hne.symm, by linear_combination heq⟩⟩

private lemma mem_geodesicLocus_mk {ξ η : BoundaryCircle} (h : ¬ (s(ξ, η)).IsDiag)
    (z : HypPlane) :
    z ∈ geodesicLocus ⟨s(ξ, η), h⟩ ↔ onGeodesicEndpoints ξ η z := by
  refine ⟨?_, fun hz => ⟨ξ, η, rfl, hz⟩⟩
  rintro ⟨ξ', η', heq, hz⟩
  rw [Sym2.eq, Sym2.rel_iff'] at heq
  rcases heq with h1 | h2
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact hz
  · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact (onGeodesicEndpoints_symm _ _ _).mp hz

private lemma onGeodesicEndpoints_iff_eq (x y : ℝ) (hxy : x ≠ y) (z : HypPlane) :
    onGeodesicEndpoints (x : BoundaryCircle) (y : BoundaryCircle) z ↔
      (z.1.re ^ 2 + z.1.im ^ 2) - (x + y) * z.1.re + x * y = 0 := by
  exact ⟨fun h => by linarith [h.2], fun h => ⟨hxy, by linarith⟩⟩

private lemma mem_geodesicLocus_act (A : SL2R) (c : GeodesicSpace) (z : HypPlane) :
    mobiusAct A z ∈ geodesicLocus (geodesicAct A c) ↔ z ∈ geodesicLocus c := by
  suffices hfwd : ∀ (B : SL2R) (c' : GeodesicSpace) (z' : HypPlane),
      z' ∈ geodesicLocus c' → mobiusAct B z' ∈ geodesicLocus (geodesicAct B c') by
    refine ⟨fun h => ?_, hfwd A c z⟩
    have h' := hfwd A⁻¹ (geodesicAct A c) (mobiusAct A z) h
    rwa [← mobiusAct_mul, ← geodesicAct_mul, inv_mul_cancel, mobiusAct_one,
      geodesicAct_one] at h'
  have hcomp : ∀ X Y : SL2R,
      (∀ c' z', z' ∈ geodesicLocus c' → mobiusAct X z' ∈ geodesicLocus (geodesicAct X c')) →
      (∀ c' z', z' ∈ geodesicLocus c' → mobiusAct Y z' ∈ geodesicLocus (geodesicAct Y c')) →
      ∀ c' z', z' ∈ geodesicLocus c' →
        mobiusAct (X * Y) z' ∈ geodesicLocus (geodesicAct (X * Y) c') := by
    intro X Y hX hY c' z' hz'
    rw [mobiusAct_mul, geodesicAct_mul]
    exact hX _ _ (hY _ _ hz')
  have hact_pair : ∀ (B : SL2R) (ξ η : BoundaryCircle) (hq : ¬ s(ξ, η).IsDiag),
      (geodesicAct B ⟨s(ξ, η), hq⟩).1 = s(boundaryAct B ξ, boundaryAct B η) :=
    fun B ξ η hq => (geodesicAct_val B ⟨s(ξ, η), hq⟩).trans (Sym2.map_mk _ ξ η)
  have htrans : ∀ (t : ℝ) (c' : GeodesicSpace) (z' : HypPlane),
      z' ∈ geodesicLocus c' →
        mobiusAct (transMat t) z' ∈ geodesicLocus (geodesicAct (transMat t) c') := by
    intro t ⟨q, hq⟩ z' hz'
    have hcz : (mobiusAct (transMat t) z').1 = z'.1 + (t : ℂ) := by
      rw [mobiusAct_coe]
      unfold mobiusComplex
      have h00 : (transMat t).1 0 0 = 1 := rfl
      have h01 : (transMat t).1 0 1 = t := rfl
      have h10 : (transMat t).1 1 0 = 0 := rfl
      have h11 : (transMat t).1 1 1 = 1 := rfl
      rw [h00, h01, h10, h11]; simp
    have hre : (mobiusAct (transMat t) z').1.re = z'.1.re + t := by
      rw [hcz, Complex.add_re, Complex.ofReal_re]
    have him : (mobiusAct (transMat t) z').1.im = z'.1.im := by
      rw [hcz, Complex.add_im, Complex.ofReal_im, add_zero]
    induction q using Sym2.ind with
    | _ ξ η =>
      have hz' : onGeodesicEndpoints ξ η z' := (mem_geodesicLocus_mk hq z').mp hz'
      refine ⟨boundaryAct (transMat t) ξ, boundaryAct (transMat t) η,
        (geodesicAct_val _ ⟨s(ξ, η), hq⟩).trans (Sym2.map_mk _ ξ η), ?_⟩
      cases ξ with
      | none =>
        cases η with
        | none => exact False.elim (hq (Sym2.mk_isDiag_iff.mpr rfl))
        | some y =>
          change z'.1.re = y at hz'
          change onGeodesicEndpoints (boundaryAct (transMat t) none)
            (boundaryAct (transMat t) (y : BoundaryCircle)) _
          rw [boundaryAct_trans_infty, boundaryAct_trans_coe]
          change (mobiusAct (transMat t) z').1.re = y + t; linarith
      | some x =>
        cases η with
        | none =>
          change z'.1.re = x at hz'
          change onGeodesicEndpoints (boundaryAct (transMat t) (x : BoundaryCircle))
            (boundaryAct (transMat t) none) _
          rw [boundaryAct_trans_coe, boundaryAct_trans_infty]
          change (mobiusAct (transMat t) z').1.re = x + t; linarith
        | some y =>
          obtain ⟨hxy, heq⟩ : x ≠ y ∧
            (z'.1.re - (x + y) / 2) ^ 2 + z'.1.im ^ 2 = ((y - x) / 2) ^ 2 := hz'
          change onGeodesicEndpoints (boundaryAct (transMat t) (x : BoundaryCircle))
            (boundaryAct (transMat t) (y : BoundaryCircle)) _
          rw [boundaryAct_trans_coe, boundaryAct_trans_coe]
          refine ⟨fun h => hxy (by linarith), ?_⟩
          show ((mobiusAct (transMat t) z').1.re - _) ^ 2 +
            (mobiusAct (transMat t) z').1.im ^ 2 = _
          rw [hre, him]; linear_combination heq
  have hdiag : ∀ (a : ℝ) (ha : a ≠ 0) (c' : GeodesicSpace) (z' : HypPlane),
      z' ∈ geodesicLocus c' →
        mobiusAct (diagMat a ha) z' ∈ geodesicLocus (geodesicAct (diagMat a ha) c') := by
    intro a ha ⟨q, hq⟩ z' hz'
    have ha2 : a * a ≠ 0 := mul_ne_zero ha ha
    have hcz : (mobiusAct (diagMat a ha) z').1 = ((a * a : ℝ) : ℂ) * z'.1 := by
      rw [mobiusAct_coe]
      unfold mobiusComplex
      have h00 : (diagMat a ha).1 0 0 = a := rfl
      have h01 : (diagMat a ha).1 0 1 = 0 := rfl
      have h10 : (diagMat a ha).1 1 0 = 0 := rfl
      have h11 : (diagMat a ha).1 1 1 = a⁻¹ := rfl
      rw [h00, h01, h10, h11, Complex.ofReal_zero, Complex.ofReal_inv,
        zero_mul, zero_add, add_zero, div_inv_eq_mul]; push_cast; ring
    have hre : (mobiusAct (diagMat a ha) z').1.re = a * a * z'.1.re := by
      rw [hcz, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have him : (mobiusAct (diagMat a ha) z').1.im = a * a * z'.1.im := by
      rw [hcz, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    induction q using Sym2.ind with
    | _ ξ η =>
      have hz' : onGeodesicEndpoints ξ η z' := (mem_geodesicLocus_mk hq z').mp hz'
      refine ⟨boundaryAct (diagMat a ha) ξ, boundaryAct (diagMat a ha) η,
        (geodesicAct_val _ ⟨s(ξ, η), hq⟩).trans (Sym2.map_mk _ ξ η), ?_⟩
      cases ξ with
      | none =>
        cases η with
        | none => exact False.elim (hq (Sym2.mk_isDiag_iff.mpr rfl))
        | some y =>
          change z'.1.re = y at hz'
          change onGeodesicEndpoints (boundaryAct (diagMat a ha) none)
            (boundaryAct (diagMat a ha) (y : BoundaryCircle)) _
          rw [boundaryAct_diag_infty, boundaryAct_diag_coe]
          change (mobiusAct (diagMat a ha) z').1.re = a * a * y; rw [hre, hz']
      | some x =>
        cases η with
        | none =>
          change z'.1.re = x at hz'
          change onGeodesicEndpoints (boundaryAct (diagMat a ha) (x : BoundaryCircle))
            (boundaryAct (diagMat a ha) none) _
          rw [boundaryAct_diag_coe, boundaryAct_diag_infty]
          change (mobiusAct (diagMat a ha) z').1.re = a * a * x; rw [hre, hz']
        | some y =>
          obtain ⟨hxy, heq⟩ : x ≠ y ∧
            (z'.1.re - (x + y) / 2) ^ 2 + z'.1.im ^ 2 = ((y - x) / 2) ^ 2 := hz'
          change onGeodesicEndpoints (boundaryAct (diagMat a ha) (x : BoundaryCircle))
            (boundaryAct (diagMat a ha) (y : BoundaryCircle)) _
          rw [boundaryAct_diag_coe, boundaryAct_diag_coe]
          refine ⟨fun h => hxy (mul_left_cancel₀ ha2 h), ?_⟩
          show ((mobiusAct (diagMat a ha) z').1.re - _) ^ 2 +
            (mobiusAct (diagMat a ha) z').1.im ^ 2 = _
          rw [hre, him]; linear_combination (a * a) ^ 2 * heq
  have hinv : ∀ (c' : GeodesicSpace) (z' : HypPlane),
      z' ∈ geodesicLocus c' →
        mobiusAct invMat z' ∈ geodesicLocus (geodesicAct invMat c') := by
    intro ⟨q, hq⟩ z' hz'
    let r2 : ℝ := z'.1.re ^ 2 + z'.1.im ^ 2
    have hr2 : 0 < r2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z'.2)
    have hns : Complex.normSq z'.1 = r2 := by simp [Complex.normSq_apply, r2, sq]
    have hcz : (mobiusAct invMat z').1 = (-1 : ℂ) / z'.1 := by
      rw [mobiusAct_coe]; unfold mobiusComplex
      have h00 : invMat.1 0 0 = 0 := rfl; have h01 : invMat.1 0 1 = -1 := rfl
      have h10 : invMat.1 1 0 = 1 := rfl; have h11 : invMat.1 1 1 = 0 := rfl
      rw [h00, h01, h10, h11]; simp
    have hre : (mobiusAct invMat z').1.re = -z'.1.re / r2 := by
      rw [hcz, Complex.div_re, hns]
      have h1 : (-1 : ℂ).re = -1 := by norm_num
      have h2 : (-1 : ℂ).im = 0 := by norm_num
      rw [h1, h2]; ring
    have him : (mobiusAct invMat z').1.im = z'.1.im / r2 := by
      rw [hcz, Complex.div_im, hns]
      have h1 : (-1 : ℂ).re = -1 := by norm_num
      have h2 : (-1 : ℂ).im = 0 := by norm_num
      rw [h1, h2]; ring
    have hr2' : (mobiusAct invMat z').1.re ^ 2 + (mobiusAct invMat z').1.im ^ 2 = r2⁻¹ := by
      rw [hre, him]; have hdef : z'.1.re ^ 2 + z'.1.im ^ 2 = r2 := rfl
      field_simp [hr2.ne']; linarith
    induction q using Sym2.ind with
    | _ ξ η =>
      have hz' : onGeodesicEndpoints ξ η z' := (mem_geodesicLocus_mk hq z').mp hz'
      refine ⟨boundaryAct invMat ξ, boundaryAct invMat η,
        (geodesicAct_val _ ⟨s(ξ, η), hq⟩).trans (Sym2.map_mk _ ξ η), ?_⟩
      cases ξ with
      | none =>
        cases η with
        | none => exact False.elim (hq (Sym2.mk_isDiag_iff.mpr rfl))
        | some y =>
          change z'.1.re = y at hz'
          change onGeodesicEndpoints (boundaryAct invMat none)
            (boundaryAct invMat (y : BoundaryCircle)) _
          by_cases hy : y = 0
          · have hb2 : boundaryAct invMat (y : BoundaryCircle) = none := hy ▸ boundaryAct_inv_zero
            rw [boundaryAct_inv_infty, hb2]
            change (mobiusAct invMat z').1.re = 0; rw [hre, hz', hy]; simp
          · have hne0 : (0 : ℝ) ≠ -y⁻¹ := fun h => hy (inv_eq_zero.mp (neg_eq_zero.mp h.symm))
            rw [boundaryAct_inv_infty, boundaryAct_inv_ne y hy,
              onGeodesicEndpoints_iff_eq _ _ hne0, hr2', hre]
            field_simp [hr2.ne', hy]; linarith
      | some x =>
        cases η with
        | none =>
          change z'.1.re = x at hz'
          change onGeodesicEndpoints (boundaryAct invMat (x : BoundaryCircle))
            (boundaryAct invMat none) _
          by_cases hx : x = 0
          · have hb1 : boundaryAct invMat (x : BoundaryCircle) = none := hx ▸ boundaryAct_inv_zero
            rw [hb1, boundaryAct_inv_infty]
            change (mobiusAct invMat z').1.re = 0; rw [hre, hz', hx]; simp
          · have hne0 : -x⁻¹ ≠ (0 : ℝ) := neg_ne_zero.mpr (inv_ne_zero hx)
            rw [boundaryAct_inv_ne x hx, boundaryAct_inv_infty,
              onGeodesicEndpoints_iff_eq _ _ hne0, hr2', hre]
            field_simp [hr2.ne', hx]; linarith
        | some y =>
          have hxy : x ≠ y := hz'.1
          have hquad : r2 - (x + y) * z'.1.re + x * y = 0 :=
            (onGeodesicEndpoints_iff_eq x y hxy z').mp hz'
          change onGeodesicEndpoints (boundaryAct invMat (x : BoundaryCircle))
            (boundaryAct invMat (y : BoundaryCircle)) _
          by_cases hx : x = 0
          · have hy : y ≠ 0 := fun h => hxy (hx.trans h.symm)
            have h1 : boundaryAct invMat (x : BoundaryCircle) = none := hx ▸ boundaryAct_inv_zero
            rw [h1, boundaryAct_inv_ne y hy]
            show (mobiusAct invMat z').1.re = -y⁻¹
            rw [hre]; simp only [hx, zero_add, zero_mul, add_zero] at hquad
            field_simp [hr2.ne', hy]; linarith
          · by_cases hy : y = 0
            · have h2 : boundaryAct invMat (y : BoundaryCircle) = none := hy ▸ boundaryAct_inv_zero
              rw [boundaryAct_inv_ne x hx, h2]
              show (mobiusAct invMat z').1.re = -x⁻¹
              rw [hre]; simp only [hy, add_zero, mul_zero] at hquad
              field_simp [hr2.ne', hx]; linarith
            · have hne' : -x⁻¹ ≠ -y⁻¹ := fun h => hxy (inv_inj.mp (neg_inj.mp h))
              rw [boundaryAct_inv_ne x hx, boundaryAct_inv_ne y hy,
                onGeodesicEndpoints_iff_eq _ _ hne', hr2', hre]
              field_simp [hr2.ne', hx, hy]; linarith
  intro B
  rcases sl2_factor B with ⟨a, ha, t, rfl⟩ | ⟨t₁, t₂, a, ha, rfl⟩
  · exact hcomp _ _ (htrans t) (hdiag a ha)
  · exact hcomp _ _ (htrans t₁)
      (hcomp _ _ (hdiag a ha) (hcomp _ _ hinv (htrans t₂)))

private lemma isTransverseAt_act (A : SL2R) (c₁ c₂ : GeodesicSpace) (z : HypPlane) :
    IsTransverseAt (geodesicAct A c₁) (geodesicAct A c₂) (mobiusAct A z) ↔
      IsTransverseAt c₁ c₂ z := by
  have hinj : Function.Injective (geodesicAct A) := by
    rw [geodesicAct_eq_homeo]; exact (geodesicHomeo (boundaryHomeo A)).injective
  exact ⟨fun ⟨hne, h1, h2⟩ => ⟨fun h => hne (h ▸ rfl),
      (mem_geodesicLocus_act A c₁ z).mp h1, (mem_geodesicLocus_act A c₂ z).mp h2⟩,
    fun ⟨hne, h1, h2⟩ => ⟨fun h => hne (hinj h),
      (mem_geodesicLocus_act A c₁ z).mpr h1, (mem_geodesicLocus_act A c₂ z).mpr h2⟩⟩

/-- The standard vertical geodesic `{0, ∞}` and unit-speed ray `t ↦ i e^t`. -/
private noncomputable def stdGeod : GeodesicSpace :=
  ⟨s(((0 : ℝ) : BoundaryCircle), none),
    fun hd => Option.some_ne_none _ (Sym2.mk_isDiag_iff.mp hd)⟩

private noncomputable def vertGeod (t : ℝ) : HypPlane :=
  ⟨Complex.I * (Real.exp t : ℂ), by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    exact Real.exp_pos t⟩

/-- Explicit `SL₂(ℝ)` element sending `{x, y}` (`x < y`) to `{0, ∞}`. -/
private noncomputable def pairMoveMat (x y : ℝ) (hxy : x < y) : SL2R :=
  let r := Real.sqrt (y - x)
  ⟨!![r⁻¹, -x * r⁻¹; -r⁻¹, y * r⁻¹], by
    have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hxy)
    have hr2 : r * r = y - x := Real.mul_self_sqrt (sub_pos.mpr hxy).le
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hr.ne']
    linarith⟩

private lemma geodesicAct_pairMoveMat (x y : ℝ) (hxy : x < y) :
    geodesicAct (pairMoveMat x y hxy) (pairToGeodesic (x, y)) = stdGeod := by
  let r := (Real.sqrt (y - x))⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr hxy)).ne'
  have hne : -r * x + y * r ≠ 0 := by
    have : -r * x + y * r = (y - x) * r := by ring
    rw [this]; exact mul_ne_zero (sub_pos.mpr hxy).ne' hr
  have hx : boundaryAct (pairMoveMat x y hxy) (x : BoundaryCircle) =
      ((0 : ℝ) : BoundaryCircle) := by
    rw [boundaryAct_coe]
    have h1 : (pairMoveMat x y hxy).1 1 0 * x + (pairMoveMat x y hxy).1 1 1 = -r * x + y * r := rfl
    have h2 : (pairMoveMat x y hxy).1 0 0 * x + (pairMoveMat x y hxy).1 0 1 = 0 := by
      change r * x + (-x * r) = 0; ring
    exact (if_neg (by rw [h1]; exact hne)).trans
      (congr_arg OnePoint.some (by rw [h1, h2, zero_div]))
  have hy : boundaryAct (pairMoveMat x y hxy) (y : BoundaryCircle) = none := by
    rw [boundaryAct_coe]
    have h1 : (pairMoveMat x y hxy).1 1 0 * y + (pairMoveMat x y hxy).1 1 1 = 0 := by
      change -r * y + y * r = 0; ring
    exact if_pos h1
  apply Subtype.ext
  rw [geodesicAct_val, pairToGeodesic_val hxy, Sym2.map_mk, hx, hy]
  rfl

private lemma geodesicAct_transMat_infty (x : ℝ)
    (h : ¬ (s((x : BoundaryCircle), (none : BoundaryCircle))).IsDiag) :
    geodesicAct (transMat (-x)) ⟨s((x : BoundaryCircle), none), h⟩ = stdGeod := by
  apply Subtype.ext
  exact (geodesicAct_val (transMat (-x)) ⟨s((x : BoundaryCircle), none), h⟩).trans
    ((Sym2.map_mk (boundaryAct (transMat (-x))) (x : BoundaryCircle)
      (none : BoundaryCircle)).trans (by
        rw [boundaryAct_trans_coe, add_neg_cancel, boundaryAct_trans_infty]; rfl))

private lemma geodesic_cases (c : GeodesicSpace) :
    (∃ x y : ℝ, x < y ∧ c = pairToGeodesic (x, y)) ∨
      ∃ (x : ℝ) (h : ¬ (s((x : BoundaryCircle), (none : BoundaryCircle))).IsDiag),
        c = ⟨s((x : BoundaryCircle), none), h⟩ := by
  rcases c with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ ξ η =>
    cases ξ with
    | none =>
      cases η with
      | none => exact False.elim (hq (Sym2.mk_isDiag_iff.mpr rfl))
      | some y =>
        right
        have hy : ¬ s((y : BoundaryCircle), (none : BoundaryCircle)).IsDiag :=
          fun hd => hq (Sym2.eq_swap ▸ hd)
        exact ⟨y, hy, Subtype.ext Sym2.eq_swap⟩
    | some x =>
      cases η with
      | none => exact Or.inr ⟨x, hq, rfl⟩
      | some y =>
        have hxy : x ≠ y := fun h => hq (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact Or.inl ⟨x, y, hlt, Subtype.ext (pairToGeodesic_val hlt).symm⟩
        · refine Or.inl ⟨y, x, hgt, ?_⟩
          exact Subtype.ext ((Sym2.eq_swap).trans (pairToGeodesic_val hgt).symm)

private lemma exists_moveToStd (c : GeodesicSpace) :
    ∃ A : SL2R, geodesicAct A c = stdGeod := by
  rcases geodesic_cases c with ⟨x, y, hxy, rfl⟩ | ⟨x, hx, rfl⟩
  · exact ⟨pairMoveMat x y hxy, geodesicAct_pairMoveMat x y hxy⟩
  · exact ⟨transMat (-x), geodesicAct_transMat_infty x hx⟩

private lemma isTransverseAt_stdGeod_iff (c : GeodesicSpace) (z : HypPlane) :
    IsTransverseAt c stdGeod z ↔
      ∃ x y : ℝ, x < 0 ∧ 0 < y ∧ c = pairToGeodesic (x, y) ∧
        z.1 = Complex.I * (Real.sqrt (-x * y) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, hc, hs⟩
    have hzre : z.1.re = 0 := (mem_geodesicLocus_mk stdGeod.2 z).mp hs
    rcases geodesic_cases c with ⟨x, y, hxy, rfl⟩ | ⟨x, hx, rfl⟩
    · have hmem : onGeodesicEndpoints (x : BoundaryCircle) (y : BoundaryCircle) z := by
        simp only [pairToGeodesic, hxy, ↓reduceDIte] at hc
        exact (mem_geodesicLocus_mk _ z).mp hc
      have hquad := (onGeodesicEndpoints_iff_eq x y hxy.ne z).mp hmem
      rw [hzre] at hquad
      have hxy_eq : -x * y = z.1.im ^ 2 := by linarith
      have hprod_neg : x * y < 0 := by nlinarith [sq_pos_of_pos z.2]
      have hx0 : x < 0 := by
        by_contra hge; push Not at hge
        have hy0 : 0 < y := lt_of_le_of_lt hge hxy
        nlinarith
      have hy0 : 0 < y := by nlinarith
      have hsqrt : Real.sqrt (-x * y) = z.1.im := by
        rw [hxy_eq, Real.sqrt_sq z.2.le]
      refine ⟨x, y, hx0, hy0, rfl, ?_⟩
      apply Complex.ext
      · rw [hzre]; simp
      · rw [← hsqrt]; simp
    · have hx0 : z.1.re = x := (mem_geodesicLocus_mk hx z).mp hc
      have hx0' : x = 0 := hx0.symm.trans hzre
      subst hx0'
      exact False.elim (hne (Subtype.ext
        (show s(((0 : ℝ) : BoundaryCircle), none) = stdGeod.1 from rfl)))
  · rintro ⟨x, y, hx0, hy0, rfl, hz⟩
    have hxy : x < y := lt_trans hx0 hy0
    have hne : pairToGeodesic (x, y) ≠ stdGeod := by
      intro h
      have hs : s((x : BoundaryCircle), (y : BoundaryCircle)) =
          s(((0 : ℝ) : BoundaryCircle), (none : BoundaryCircle)) :=
        (pairToGeodesic_val hxy).symm.trans (congr_arg Subtype.val h)
      rcases Sym2.eq_iff.mp hs with ⟨_, hh⟩ | ⟨hh, _⟩ <;> exact Option.some_ne_none _ hh
    have hzre : z.1.re = 0 := by rw [hz]; simp
    have hzim : z.1.im = Real.sqrt (-x * y) := by rw [hz]; simp
    refine ⟨hne, ?_, (mem_geodesicLocus_mk stdGeod.2 z).mpr hzre⟩
    refine ⟨(x : BoundaryCircle), (y : BoundaryCircle), pairToGeodesic_val hxy, ?_⟩
    exact (onGeodesicEndpoints_iff_eq x y hxy.ne z).mpr
      (by rw [hzre, hzim, Real.sq_sqrt (by nlinarith)]; ring)

private lemma isTransverseAt_unique {c₁ c₂ : GeodesicSpace} {z₁ z₂ : HypPlane}
    (h₁ : IsTransverseAt c₁ c₂ z₁) (h₂ : IsTransverseAt c₁ c₂ z₂) : z₁ = z₂ := by
  obtain ⟨A, hA⟩ := exists_moveToStd c₂
  have h₁' := (isTransverseAt_act A c₁ c₂ z₁).mpr h₁
  have h₂' := (isTransverseAt_act A c₁ c₂ z₂).mpr h₂
  rw [hA] at h₁' h₂'
  obtain ⟨x₁, y₁, hx₁, hy₁, hc₁, hz₁⟩ := (isTransverseAt_stdGeod_iff _ _).mp h₁'
  obtain ⟨x₂, y₂, hx₂, hy₂, hc₂, hz₂⟩ := (isTransverseAt_stdGeod_iff _ _).mp h₂'
  have hpair : (x₁, y₁) = (x₂, y₂) := by
    have hs : s((x₁ : BoundaryCircle), (y₁ : BoundaryCircle)) =
        s((x₂ : BoundaryCircle), (y₂ : BoundaryCircle)) := by
      have := congr_arg Subtype.val (hc₁.symm.trans hc₂)
      exact (pairToGeodesic_val (lt_trans hx₁ hy₁)).symm.trans
        (this.trans (pairToGeodesic_val (lt_trans hx₂ hy₂)))
    rw [Sym2.eq, Sym2.rel_iff'] at hs
    rcases hs with h | h
    · exact Prod.ext (OnePoint.coe_injective (Prod.mk.inj h).1)
        (OnePoint.coe_injective (Prod.mk.inj h).2)
    · linarith [OnePoint.coe_injective (Prod.mk.inj h).1,
        OnePoint.coe_injective (Prod.mk.inj h).2]
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  have hm : mobiusAct A z₁ = mobiusAct A z₂ := Subtype.ext (hz₁.trans hz₂.symm)
  calc z₁ = mobiusAct A⁻¹ (mobiusAct A z₁) := by
        rw [← mobiusAct_mul, inv_mul_cancel, mobiusAct_one]
    _ = mobiusAct A⁻¹ (mobiusAct A z₂) := by rw [hm]
    _ = z₂ := by rw [← mobiusAct_mul, inv_mul_cancel, mobiusAct_one]

/-- Topological circle-linking characterization of transverse intersection. -/
private def CircleLinked (c₁ c₂ : GeodesicSpace) : Prop :=
  (∀ ξ : BoundaryCircle, ¬ (ξ ∈ c₁.1 ∧ ξ ∈ c₂.1)) ∧
    ∀ S : Set BoundaryCircle, IsConnected S → (∀ ξ ∈ c₂.1, ξ ∉ S) →
      ¬ (∀ η ∈ c₁.1, η ∈ S)

private lemma exists_isTransverseAt_iff_circleLinked (c₁ c₂ : GeodesicSpace) :
    (∃ z : HypPlane, IsTransverseAt c₁ c₂ z) ↔ CircleLinked c₁ c₂ := by
  have hlink_homeo : ∀ (φ : BoundaryCircle ≃ₜ BoundaryCircle) (a b : GeodesicSpace),
      CircleLinked (geodesicHomeo φ a) (geodesicHomeo φ b) ↔ CircleLinked a b := by
    suffices hdir : ∀ (φ : BoundaryCircle ≃ₜ BoundaryCircle) (a b : GeodesicSpace),
        CircleLinked a b → CircleLinked (geodesicHomeo φ a) (geodesicHomeo φ b) from
      fun φ a b => ⟨fun h => by
        have hh := hdir φ.symm _ _ h
        have h1 : geodesicHomeo φ.symm (geodesicHomeo φ a) = a := (geodesicHomeo φ).left_inv a
        have h2 : geodesicHomeo φ.symm (geodesicHomeo φ b) = b := (geodesicHomeo φ).left_inv b
        rwa [h1, h2] at hh, hdir φ a b⟩
    intro φ a b ⟨hdisj, hsep⟩
    refine ⟨?_, ?_⟩
    · intro ξ ⟨h1, h2⟩
      obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp h1
      obtain ⟨u₂, hu₂, heq⟩ := Sym2.mem_map.mp h2
      exact hdisj u₁ ⟨hu₁, φ.injective heq ▸ hu₂⟩
    · intro S hS hb ha
      refine hsep (φ.symm '' S) (hS.image φ.symm φ.symm.continuous.continuousOn) ?_ ?_
      · intro ξ hξ ⟨w, hw, hwξ⟩
        have hmem : w ∈ (geodesicHomeo φ b).1 :=
          Sym2.mem_map.mpr ⟨ξ, hξ, by rw [← hwξ, φ.apply_symm_apply]⟩
        exact hb w hmem hw
      · intro η hη
        have hmem : φ η ∈ (geodesicHomeo φ a).1 := Sym2.mem_map.mpr ⟨η, hη, rfl⟩
        exact ⟨φ η, ha (φ η) hmem, φ.symm_apply_apply η⟩
  obtain ⟨A, hA⟩ := exists_moveToStd c₂
  have hlhs : (∃ z, IsTransverseAt c₁ c₂ z) ↔
      ∃ w, IsTransverseAt (geodesicAct A c₁) stdGeod w := by
    rw [← hA]
    exact ⟨fun ⟨z, hz⟩ => ⟨mobiusAct A z, (isTransverseAt_act A c₁ c₂ z).mpr hz⟩,
      fun ⟨w, hw⟩ => ⟨mobiusAct A⁻¹ w, (isTransverseAt_act A c₁ c₂ _).mp
        (by rwa [← mobiusAct_mul, mul_inv_cancel, mobiusAct_one])⟩⟩
  have hrhs : CircleLinked c₁ c₂ ↔ CircleLinked (geodesicAct A c₁) stdGeod := by
    rw [← hA, geodesicAct_eq_homeo]
    exact (hlink_homeo (boundaryHomeo A) c₁ c₂).symm
  rw [hlhs, hrhs]
  set d := geodesicAct A c₁
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨x, y, hx0, hy0, hd_eq, _⟩ := (isTransverseAt_stdGeod_iff d w).mp hw
    rw [hd_eq]
    have hxy : x < y := lt_trans hx0 hy0
    refine ⟨?_, ?_⟩
    · intro ξ ⟨h1, h2⟩
      rw [pairToGeodesic_val hxy, Sym2.mem_iff] at h1
      have h2' : ξ = ((0 : ℝ) : BoundaryCircle) ∨ ξ = (none : BoundaryCircle) :=
        Sym2.mem_iff.mp h2
      rcases h1 with h1 | h1 <;> rcases h2' with h | h
      · exact hx0.ne (OnePoint.coe_injective (h1.symm.trans h))
      · exact Option.some_ne_none _ (h1.symm.trans h)
      · exact hy0.ne' (OnePoint.coe_injective (h1.symm.trans h))
      · exact Option.some_ne_none _ (h1.symm.trans h)
    · intro S hS hb ha
      have h0S : ((0 : ℝ) : BoundaryCircle) ∉ S :=
        hb _ (Sym2.mem_mk_left ((0 : ℝ) : BoundaryCircle) (none : BoundaryCircle))
      have hinfS : (none : BoundaryCircle) ∉ S :=
        hb _ (Sym2.mem_mk_right ((0 : ℝ) : BoundaryCircle) (none : BoundaryCircle))
      let T : Set ℝ := OnePoint.some ⁻¹' S
      have hST : S = OnePoint.some '' T := by
        ext ξ; cases ξ with
        | none =>
          exact ⟨fun h => False.elim (hinfS h),
            fun ⟨r, _, hr⟩ => False.elim (Option.some_ne_none r hr)⟩
        | some r =>
          exact ⟨fun h => ⟨r, h, rfl⟩, fun ⟨r', h, hr⟩ => (Option.some.inj hr) ▸ h⟩
      have hT_conn : IsPreconnected T := by
        intro U V hU hV hsub hTU hTV
        have hU' : IsOpen (OnePoint.some '' U) := OnePoint.isOpenEmbedding_coe.isOpenMap U hU
        have hV' : IsOpen (OnePoint.some '' V) := OnePoint.isOpenEmbedding_coe.isOpenMap V hV
        obtain ⟨ξ, hξS, hξU, hξV⟩ := hS.2 _ _ hU' hV'
          (by rw [hST]; intro w ⟨r, hr, hwr⟩; rw [← hwr]
              rcases hsub hr with hrU | hrV
              · exact Or.inl ⟨r, hrU, rfl⟩
              · exact Or.inr ⟨r, hrV, rfl⟩)
          (let ⟨r, hrT, hrU⟩ := hTU; ⟨r, hST ▸ ⟨r, hrT, rfl⟩, ⟨r, hrU, rfl⟩⟩)
          (let ⟨r, hrT, hrV⟩ := hTV; ⟨r, hST ▸ ⟨r, hrT, rfl⟩, ⟨r, hrV, rfl⟩⟩)
        obtain ⟨r₁, hr₁, h1⟩ := hξU
        obtain ⟨r₂, hr₂, h2⟩ := hξV
        have h12 : r₁ = r₂ := OnePoint.coe_injective (h1.trans h2.symm)
        subst h12; rw [← h1] at hξS; exact ⟨r₁, hξS, hr₁, hr₂⟩
      have hxT : x ∈ T := ha _ (by rw [pairToGeodesic_val hxy]; simp)
      have hyT : y ∈ T := ha _ (by rw [pairToGeodesic_val hxy]; simp)
      have h0T : (0 : ℝ) ∈ T := hT_conn.Icc_subset hxT hyT ⟨hx0.le, hy0.le⟩
      exact h0S h0T
  · rintro ⟨hdisj, hsep⟩
    rcases geodesic_cases d with ⟨x, y, hxy, hd_eq⟩ | ⟨x, hx, hd_eq⟩ <;> rw [hd_eq] at hdisj hsep ⊢
    · have h0m : ((0 : ℝ) : BoundaryCircle) ∈ stdGeod.1 :=
        Sym2.mem_mk_left ((0 : ℝ) : BoundaryCircle) (none : BoundaryCircle)
      have hx0 : x ≠ 0 := fun h => hdisj ((0 : ℝ) : BoundaryCircle)
        ⟨by rw [pairToGeodesic_val hxy, h]; exact Sym2.mem_mk_left _ _, h0m⟩
      have hy0 : y ≠ 0 := fun h => hdisj ((0 : ℝ) : BoundaryCircle)
        ⟨by rw [pairToGeodesic_val hxy, h]; exact Sym2.mem_mk_right _ _, h0m⟩
      by_cases hneg : y < 0
      · exfalso
        refine hsep (OnePoint.some '' Iio (0 : ℝ))
          (isConnected_Iio.image _ OnePoint.continuous_coe.continuousOn) ?_ ?_
        · intro ξ hξ ⟨r, hr, hξr⟩
          rcases (Sym2.mem_iff.mp hξ :
            ξ = ((0 : ℝ) : BoundaryCircle) ∨ ξ = (none : BoundaryCircle)) with h1 | h1
          · exact hr.ne (OnePoint.coe_injective (hξr.trans h1))
          · exact Option.some_ne_none _ (hξr.trans h1)
        · intro η hη
          rw [pairToGeodesic_val hxy, Sym2.mem_iff] at hη
          rcases hη with hη | hη
          · exact ⟨x, lt_trans hxy hneg, hη.symm⟩
          · exact ⟨y, hneg, hη.symm⟩
      · have hy_pos : 0 < y := lt_of_le_of_ne (not_lt.mp hneg) hy0.symm
        by_cases hpos : 0 < x
        · exfalso
          refine hsep (OnePoint.some '' Ioi (0 : ℝ))
            (isConnected_Ioi.image _ OnePoint.continuous_coe.continuousOn) ?_ ?_
          · intro ξ hξ ⟨r, hr, hξr⟩
            rcases (Sym2.mem_iff.mp hξ :
              ξ = ((0 : ℝ) : BoundaryCircle) ∨ ξ = (none : BoundaryCircle)) with h1 | h1
            · exact hr.ne' (OnePoint.coe_injective (hξr.trans h1))
            · exact Option.some_ne_none _ (hξr.trans h1)
          · intro η hη
            rw [pairToGeodesic_val hxy, Sym2.mem_iff] at hη
            rcases hη with rfl | rfl
            · exact ⟨x, hpos, rfl⟩
            · exact ⟨y, hy_pos, rfl⟩
        · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx0
          refine ⟨⟨Complex.I * (Real.sqrt (-x * y) : ℂ),
            by simpa using Real.sqrt_pos.mpr (by nlinarith : 0 < -x * y)⟩,
            (isTransverseAt_stdGeod_iff _ _).mpr ⟨x, y, hx_neg, hy_pos, rfl, rfl⟩⟩
    · exact False.elim (hdisj (none : BoundaryCircle)
        ⟨Sym2.mem_mk_right (x : BoundaryCircle) (none : BoundaryCircle),
         Sym2.mem_mk_right ((0 : ℝ) : BoundaryCircle) (none : BoundaryCircle)⟩)

private lemma exists_isTransverseAt_geodesicHomeo (φ : BoundaryCircle ≃ₜ BoundaryCircle)
    (c₁ c₂ : GeodesicSpace) :
    (∃ z : HypPlane, IsTransverseAt (geodesicHomeo φ c₁) (geodesicHomeo φ c₂) z) ↔
      ∃ z : HypPlane, IsTransverseAt c₁ c₂ z := by
  simp only [exists_isTransverseAt_iff_circleLinked]
  suffices hdir : ∀ (ψ : BoundaryCircle ≃ₜ BoundaryCircle) (a b : GeodesicSpace),
      CircleLinked a b → CircleLinked (geodesicHomeo ψ a) (geodesicHomeo ψ b) from
    ⟨fun h => by
      have hh := hdir φ.symm _ _ h
      have h1 : geodesicHomeo φ.symm (geodesicHomeo φ c₁) = c₁ := (geodesicHomeo φ).left_inv c₁
      have h2 : geodesicHomeo φ.symm (geodesicHomeo φ c₂) = c₂ := (geodesicHomeo φ).left_inv c₂
      rwa [h1, h2] at hh, hdir φ c₁ c₂⟩
  intro ψ a b ⟨hdisj, hsep⟩
  refine ⟨?_, ?_⟩
  · intro ξ ⟨h1, h2⟩
    obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp h1
    obtain ⟨u₂, hu₂, heq⟩ := Sym2.mem_map.mp h2
    exact hdisj u₁ ⟨hu₁, ψ.injective heq ▸ hu₂⟩
  · intro S hS hb ha
    refine hsep (ψ.symm '' S) (hS.image ψ.symm ψ.symm.continuous.continuousOn) ?_ ?_
    · intro ξ hξ ⟨w, hw, hwξ⟩
      exact hb w (Sym2.mem_map.mpr ⟨ξ, hξ, by rw [← hwξ, ψ.apply_symm_apply]⟩) hw
    · intro η hη
      exact ⟨ψ η, ha (ψ η) (Sym2.mem_map.mpr ⟨η, hη, rfl⟩), ψ.symm_apply_apply η⟩

/-- Measurability of the transverse-intersection locus and its intersection-point map. -/
private def transSet : Set (GeodesicSpace × GeodesicSpace) :=
  {p | ∃ z : HypPlane, IsTransverseAt p.1 p.2 z}

private lemma isOpen_transIn {V : Set HypPlane} (hV : IsOpen V) :
    IsOpen {p : GeodesicSpace × GeodesicSpace | ∃ z ∈ V, IsTransverseAt p.1 p.2 z} := by
  -- Every point has open neighborhood via `measurable` - let's prove `IsOpen` directly!
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨c₁₀, c₂₀⟩ ⟨z₀, hz₀V, hz₀⟩
  obtain ⟨A, hA⟩ := exists_moveToStd c₂₀
  have hzA := (isTransverseAt_act A c₁₀ c₂₀ z₀).mpr hz₀
  rw [hA] at hzA
  obtain ⟨x₀, y₀, hx₀, hy₀, hc₁A, _⟩ := (isTransverseAt_stdGeod_iff _ _).mp hzA
  let t₀ : ℝ := max 1 (1 - x₀)
  have ht0 : 0 < t₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have htx : 0 < x₀ + t₀ := by have := le_max_right 1 (1 - x₀); linarith
  have hty : 0 < y₀ + t₀ := by linarith
  let B : SL2R := invMat * transMat t₀ * A
  let finSet : Set GeodesicSpace := {c | (none : BoundaryCircle) ∉ c.1}
  let u₁₀ : ℝ := -(x₀ + t₀)⁻¹; let v₁₀ : ℝ := -(y₀ + t₀)⁻¹
  let u₂₀ : ℝ := -t₀⁻¹; let v₂₀ : ℝ := 0
  have hu1 : u₁₀ < u₂₀ := neg_lt_neg (inv_strictAnti₀ htx (by linarith))
  have hu2 : u₂₀ < v₁₀ := neg_lt_neg (inv_strictAnti₀ ht0 (by linarith))
  have hu3 : v₁₀ < v₂₀ := neg_neg_of_pos (inv_pos.mpr hty)
  let mapPt : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun r =>
    let den := (r.1.1 + r.1.2) - (r.2.1 + r.2.2)
    (((r.1.1 * r.1.2 - r.2.1 * r.2.2) / den : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt ((r.1.2 - r.2.1) * (r.2.2 - r.1.2) *
        (r.2.2 - r.1.1) * (r.2.1 - r.1.1)) / (-den) : ℝ) : ℂ)
  let Dom : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {r | r.1.1 < r.2.1 ∧ r.2.1 < r.1.2 ∧ r.1.2 < r.2.2}
  have hDom_open : IsOpen Dom :=
    (isOpen_lt continuous_fst.fst continuous_snd.fst).inter
      ((isOpen_lt continuous_snd.fst continuous_fst.snd).inter
        (isOpen_lt continuous_fst.snd continuous_snd.snd))
  have hr₀ : ((u₁₀, v₁₀), (u₂₀, v₂₀)) ∈ Dom := ⟨hu1, hu2, hu3⟩
  have hmap_im : ∀ r ∈ Dom, 0 < (mapPt r).im := by
    intro r ⟨h1, h2, h3⟩
    simp only [mapPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact div_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (by linarith)) (by linarith))) (by linarith)
  let mapHyp : (ℝ × ℝ) × (ℝ × ℝ) → HypPlane := fun r =>
    if h : 0 < (mapPt r).im then ⟨mapPt r, h⟩ else ⟨Complex.I, by simp [Complex.I_im]⟩
  have hmap_trans : ∀ r ∈ Dom,
      IsTransverseAt (pairToGeodesic r.1) (pairToGeodesic r.2) (mapHyp r) := by
    intro r hr
    rcases hr with ⟨h1, h2, h3⟩
    have hl1 : r.1.1 < r.1.2 := lt_trans h1 h2
    have hl2 : r.2.1 < r.2.2 := lt_trans h2 h3
    have hden : (r.1.1 + r.1.2) - (r.2.1 + r.2.2) < 0 := by linarith
    have him := hmap_im r ⟨h1, h2, h3⟩
    have hval : (mapHyp r).1 = mapPt r := congr_arg Subtype.val (dif_pos him)
    have hre : (mapHyp r).1.re = (r.1.1 * r.1.2 - r.2.1 * r.2.2) /
        ((r.1.1 + r.1.2) - (r.2.1 + r.2.2)) := by
      rw [hval]; simp only [mapPt, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
    have hpos_p : 0 ≤ (r.1.2 - r.2.1) * (r.2.2 - r.1.2) * (r.2.2 - r.1.1) * (r.2.1 - r.1.1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
    have him2 : (mapHyp r).1.im ^ 2 =
        (r.1.2 - r.2.1) * (r.2.2 - r.1.2) * (r.2.2 - r.1.1) * (r.2.1 - r.1.1) /
          ((r.1.1 + r.1.2) - (r.2.1 + r.2.2)) ^ 2 := by
      rw [hval]; simp only [mapPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, div_pow,
        Real.sq_sqrt hpos_p, neg_sq]
    have hne : pairToGeodesic r.1 ≠ pairToGeodesic r.2 := by
      intro he
      have hs : s((r.1.1 : BoundaryCircle), (r.1.2 : BoundaryCircle)) =
          s((r.2.1 : BoundaryCircle), (r.2.2 : BoundaryCircle)) := by
        exact (pairToGeodesic_val hl1).symm.trans
          ((congr_arg Subtype.val he).trans (pairToGeodesic_val hl2))
      rw [Sym2.eq, Sym2.rel_iff'] at hs
      rcases hs with h | h <;> linarith [OnePoint.coe_injective (Prod.mk.inj h).1]
    refine ⟨hne, ?_, ?_⟩
    · refine ⟨(r.1.1 : BoundaryCircle), (r.1.2 : BoundaryCircle), pairToGeodesic_val hl1,
        (onGeodesicEndpoints_iff_eq _ _ hl1.ne _).mpr ?_⟩
      set d := r.1.1 + r.1.2 - (r.2.1 + r.2.2)
      have hd : d ≠ 0 := hden.ne
      have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
      rw [hre, him2, div_pow]
      apply fun hm => (mul_eq_zero.mp hm).resolve_right hd2
      calc (((r.1.1 * r.1.2 - r.2.1 * r.2.2) ^ 2 / d ^ 2 +
            (r.1.2 - r.2.1) * (r.2.2 - r.1.2) * (r.2.2 - r.1.1) * (r.2.1 - r.1.1) / d ^ 2 -
            (r.1.1 + r.1.2) * ((r.1.1 * r.1.2 - r.2.1 * r.2.2) / d) + r.1.1 * r.1.2) * d ^ 2)
          = (r.1.1 * r.1.2 - r.2.1 * r.2.2) ^ 2 +
            (r.1.2 - r.2.1) * (r.2.2 - r.1.2) * (r.2.2 - r.1.1) * (r.2.1 - r.1.1) -
            (r.1.1 + r.1.2) * (r.1.1 * r.1.2 - r.2.1 * r.2.2) * d + r.1.1 * r.1.2 * d ^ 2 := by
              field_simp [hd]
        _ = 0 := by simp only [d]; ring
    · refine ⟨(r.2.1 : BoundaryCircle), (r.2.2 : BoundaryCircle), pairToGeodesic_val hl2,
        (onGeodesicEndpoints_iff_eq _ _ hl2.ne _).mpr ?_⟩
      set d := r.1.1 + r.1.2 - (r.2.1 + r.2.2)
      have hd : d ≠ 0 := hden.ne
      have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
      rw [hre, him2, div_pow]
      apply fun hm => (mul_eq_zero.mp hm).resolve_right hd2
      calc (((r.1.1 * r.1.2 - r.2.1 * r.2.2) ^ 2 / d ^ 2 +
            (r.1.2 - r.2.1) * (r.2.2 - r.1.2) * (r.2.2 - r.1.1) * (r.2.1 - r.1.1) / d ^ 2 -
            (r.2.1 + r.2.2) * ((r.1.1 * r.1.2 - r.2.1 * r.2.2) / d) + r.2.1 * r.2.2) * d ^ 2)
          = (r.1.1 * r.1.2 - r.2.1 * r.2.2) ^ 2 +
            (r.1.2 - r.2.1) * (r.2.2 - r.1.2) * (r.2.2 - r.1.1) * (r.2.1 - r.1.1) -
            (r.2.1 + r.2.2) * (r.1.1 * r.1.2 - r.2.1 * r.2.2) * d + r.2.1 * r.2.2 * d ^ 2 := by
              field_simp [hd]
        _ = 0 := by simp only [d]; ring
  have hmap_cont : ContinuousOn (fun r => mobiusAct B⁻¹ (mapHyp r)) Dom := by
    have hpt : ContinuousOn mapPt Dom := by
      have hd : ∀ r ∈ Dom, (r.1.1 + r.1.2) - (r.2.1 + r.2.2) ≠ 0 :=
        fun r ⟨h1, h2, h3⟩ => by linarith
      have hnd : ∀ r ∈ Dom, -((r.1.1 + r.1.2) - (r.2.1 + r.2.2)) ≠ 0 :=
        fun r hr => neg_ne_zero.mpr (hd r hr)
      refine (Complex.continuous_ofReal.comp_continuousOn
          (((continuousOn_fst.fst.mul continuousOn_fst.snd).sub
            (continuousOn_snd.fst.mul continuousOn_snd.snd)).div
            ((continuousOn_fst.fst.add continuousOn_fst.snd).sub
              (continuousOn_snd.fst.add continuousOn_snd.snd)) hd)).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          ((Real.continuous_sqrt.comp_continuousOn
            (((((continuousOn_fst.snd.sub continuousOn_snd.fst).mul
              (continuousOn_snd.snd.sub continuousOn_fst.snd)).mul
              (continuousOn_snd.snd.sub continuousOn_fst.fst)).mul
              (continuousOn_snd.fst.sub continuousOn_fst.fst)))).div
            ((continuousOn_fst.fst.add continuousOn_fst.snd).sub
              (continuousOn_snd.fst.add continuousOn_snd.snd)).neg hnd)))
    have hsub_cont : ContinuousOn mapHyp Dom := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact Continuous.congr
        ((continuousOn_iff_continuous_domRestrict.mp hpt).subtype_mk fun r => hmap_im r.1 r.2)
        fun r => (dif_pos (hmap_im r.1 r.2)).symm
    exact (mobiusAct_continuous B⁻¹).comp_continuousOn hsub_cont
  have hB1 : geodesicAct B c₁₀ = pairToGeodesic (u₁₀, v₁₀) := by
    rw [show B = invMat * (transMat t₀ * A) from mul_assoc _ _ _,
      geodesicAct_mul, geodesicAct_mul, hc₁A]
    apply Subtype.ext
    rw [geodesicAct_val, geodesicAct_val, pairToGeodesic_val (lt_trans hx₀ hy₀),
      pairToGeodesic_val (lt_trans hu1 hu2), Sym2.map_mk, Sym2.map_mk,
      boundaryAct_trans_coe, boundaryAct_trans_coe,
      boundaryAct_inv_ne _ htx.ne', boundaryAct_inv_ne _ hty.ne']
  have hB2 : geodesicAct B c₂₀ = pairToGeodesic (u₂₀, v₂₀) := by
    rw [show B = invMat * (transMat t₀ * A) from mul_assoc _ _ _,
      geodesicAct_mul, geodesicAct_mul, hA]
    apply Subtype.ext
    rw [geodesicAct_val, geodesicAct_val, pairToGeodesic_val (lt_trans hu2 hu3)]
    have h1 : Sym2.map (boundaryAct (transMat t₀)) stdGeod.1 =
        s((t₀ : BoundaryCircle), (none : BoundaryCircle)) := by
      refine (Sym2.map_mk (boundaryAct (transMat t₀))
        ((0 : ℝ) : BoundaryCircle) (none : BoundaryCircle)).trans ?_
      rw [boundaryAct_trans_coe, zero_add, boundaryAct_trans_infty]
    rw [h1, Sym2.map_mk (boundaryAct invMat) (t₀ : BoundaryCircle) (none : BoundaryCircle),
      boundaryAct_inv_ne _ ht0.ne', boundaryAct_inv_infty]
  have hr₀_val : mobiusAct B⁻¹ (mapHyp ((u₁₀, v₁₀), (u₂₀, v₂₀))) = z₀ := by
    have ht := hmap_trans _ hr₀
    rw [← hB1, ← hB2] at ht
    have ht' := (isTransverseAt_act B⁻¹ _ _ _).mpr ht
    rw [← geodesicAct_mul, ← geodesicAct_mul, inv_mul_cancel, geodesicAct_one,
      geodesicAct_one] at ht'
    exact isTransverseAt_unique ht' hz₀
  have hDomV : IsOpen (Dom ∩ (fun r => mobiusAct B⁻¹ (mapHyp r)) ⁻¹' V) :=
    hmap_cont.isOpen_inter_preimage hDom_open hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hDomV _ ⟨hr₀, by simp [hr₀_val, hz₀V]⟩
  let G₁ : Set GeodesicSpace := Subtype.val ⁻¹' (sym2Pair ''
    ((OnePoint.some '' Metric.ball u₁₀ ε) ×ˢ (OnePoint.some '' Metric.ball v₁₀ ε)))
  let G₂ : Set GeodesicSpace := Subtype.val ⁻¹' (sym2Pair ''
    ((OnePoint.some '' Metric.ball u₂₀ ε) ×ˢ (OnePoint.some '' Metric.ball v₂₀ ε)))
  have hG₁ : IsOpen G₁ := (isOpenMap_sym2Pair _
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).prod
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball))).preimage
    continuous_subtype_val
  have hG₂ : IsOpen G₂ := (isOpenMap_sym2Pair _
    ((OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).prod
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball))).preimage
    continuous_subtype_val
  have hBc : Continuous (geodesicAct B) := by
    rw [geodesicAct_eq_homeo]; exact (geodesicHomeo (boundaryHomeo B)).continuous
  let U : Set (GeodesicSpace × GeodesicSpace) := (geodesicAct B ⁻¹' G₁) ×ˢ (geodesicAct B ⁻¹' G₂)
  refine ⟨U, ?_, (hG₁.preimage hBc).prod (hG₂.preimage hBc), ?_⟩
  · rintro ⟨c₁, c₂⟩ ⟨h1, h2⟩
    obtain ⟨⟨_, _⟩, ⟨⟨a₁, ha₁, rfl⟩, ⟨b₁, hb₁, rfl⟩⟩, he1⟩ := h1
    obtain ⟨⟨_, _⟩, ⟨⟨a₂, ha₂, rfl⟩, ⟨b₂, hb₂, rfl⟩⟩, he2⟩ := h2
    have hmem_ball : ((a₁, b₁), (a₂, b₂)) ∈ Metric.ball ((u₁₀, v₁₀), (u₂₀, v₂₀)) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, Prod.dist_eq,
        max_lt_iff, max_lt_iff]
      exact ⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩
    obtain ⟨hD, hV'⟩ := hball hmem_ball
    have hl1 : a₁ < b₁ := lt_trans hD.1 hD.2.1
    have hl2 : a₂ < b₂ := lt_trans hD.2.1 hD.2.2
    have hp1 : geodesicAct B c₁ = pairToGeodesic (a₁, b₁) :=
      Subtype.ext (he1.symm.trans (pairToGeodesic_val hl1).symm)
    have hp2 : geodesicAct B c₂ = pairToGeodesic (a₂, b₂) :=
      Subtype.ext (he2.symm.trans (pairToGeodesic_val hl2).symm)
    have ht := hmap_trans ((a₁, b₁), (a₂, b₂)) hD
    rw [← hp1, ← hp2] at ht
    have ht' := (isTransverseAt_act B⁻¹ _ _ _).mpr ht
    rw [← geodesicAct_mul, ← geodesicAct_mul, inv_mul_cancel, geodesicAct_one,
      geodesicAct_one] at ht'
    exact ⟨mobiusAct B⁻¹ (mapHyp ((a₁, b₁), (a₂, b₂))), hV', ht'⟩
  · refine ⟨?_, ?_⟩
    · show (geodesicAct B c₁₀).1 ∈ sym2Pair '' _
      rw [hB1, pairToGeodesic_val (lt_trans hu1 hu2)]
      exact ⟨_, ⟨⟨u₁₀, Metric.mem_ball_self hε, rfl⟩, ⟨v₁₀, Metric.mem_ball_self hε, rfl⟩⟩, rfl⟩
    · show (geodesicAct B c₂₀).1 ∈ sym2Pair '' _
      rw [hB2, pairToGeodesic_val (lt_trans hu2 hu3)]
      exact ⟨_, ⟨⟨u₂₀, Metric.mem_ball_self hε, rfl⟩, ⟨v₂₀, Metric.mem_ball_self hε, rfl⟩⟩, rfl⟩

private lemma isOpen_transSet : IsOpen transSet := by
  have h := isOpen_transIn isOpen_univ
  convert h using 1; ext p; simp [transSet]

private lemma continuous_interPt :
    Continuous (fun p : transSet => Classical.choose p.2) := by
  rw [continuous_def]
  intro V hV
  have heq : (fun p : transSet => Classical.choose p.2) ⁻¹' V =
      Subtype.val ⁻¹' {p | ∃ z ∈ V, IsTransverseAt p.1 p.2 z} := by
    ext p
    refine ⟨fun h => ⟨Classical.choose p.2, h, Classical.choose_spec p.2⟩, ?_⟩
    rintro ⟨z, hzV, hz⟩
    have heq' : Classical.choose p.2 = z := isTransverseAt_unique (Classical.choose_spec p.2) hz
    change Classical.choose p.2 ∈ V; rwa [heq']
  rw [heq]
  exact (isOpen_transIn hV).preimage continuous_subtype_val

private lemma measurableSet_transIn (F : Set HypPlane) (hF : MeasurableSet F) :
    MeasurableSet {p : GeodesicSpace × GeodesicSpace | ∃ z ∈ F, IsTransverseAt p.1 p.2 z} := by
  let interPt : transSet → HypPlane := fun p => Classical.choose p.2
  have himg : {p : GeodesicSpace × GeodesicSpace | ∃ z ∈ F, IsTransverseAt p.1 p.2 z} =
      Subtype.val '' (interPt ⁻¹' F) := by
    ext p
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hzF, hz⟩
      have hp : p ∈ transSet := ⟨z, hz⟩
      exact ⟨⟨p, hp⟩,
        by change Classical.choose hp ∈ F
           rwa [isTransverseAt_unique (Classical.choose_spec hp) hz], rfl⟩
    · rintro ⟨⟨p', hp'⟩, hm, rfl⟩
      exact ⟨interPt ⟨p', hp'⟩, hm, Classical.choose_spec hp'⟩
  rw [himg]
  exact (MeasurableEmbedding.subtype_coe isOpen_transSet.measurableSet).measurableSet_image.mpr
    (hF.preimage continuous_interPt.measurable)

/-! ### Section 3: Local finiteness and `SL₂(ℝ)`-invariance of `liouvilleMeasure` -/

private lemma measurable_liouvilleDensity : Measurable liouvilleDensity :=
  Measurable.ite (isOpen_lt continuous_fst continuous_snd).measurableSet
    (((measurable_snd.sub measurable_fst).pow_const 2).inv.ennreal_ofReal) measurable_const

private lemma measurable_pairToGeodesic : Measurable pairToGeodesic := by
  have hcont : ContinuousOn pairToGeodesic {p : ℝ × ℝ | p.1 < p.2} := by
    have hf : Continuous fun p : ℝ × ℝ =>
        s((p.1 : BoundaryCircle), (p.2 : BoundaryCircle)) :=
      continuous_sym2Pair.comp ((OnePoint.continuous_coe.comp continuous_fst).prodMk
        (OnePoint.continuous_coe.comp continuous_snd))
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr
      ((hf.comp continuous_subtype_val).subtype_mk
        fun p hd => p.2.ne (OnePoint.coe_injective (Sym2.mk_isDiag_iff.mp hd))) fun p =>
      Subtype.ext (pairToGeodesic_val p.2).symm
  intro S hS
  have hopen : IsOpen {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd
  have h1 : MeasurableSet ({p : ℝ × ℝ | p.1 < p.2} ∩ pairToGeodesic ⁻¹' S) := by
    have hm : Measurable (Set.domRestrict {p : ℝ × ℝ | p.1 < p.2} pairToGeodesic) :=
      (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
    have heq : {p : ℝ × ℝ | p.1 < p.2} ∩ pairToGeodesic ⁻¹' S =
        Subtype.val '' ((Set.domRestrict {p : ℝ × ℝ | p.1 < p.2} pairToGeodesic) ⁻¹' S) := by
      ext p; constructor
      · rintro ⟨hp, hm⟩; exact ⟨⟨p, hp⟩, hm, rfl⟩
      · rintro ⟨⟨p, hp⟩, hm, rfl⟩; exact ⟨hp, hm⟩
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe hopen.measurableSet).measurableSet_image.mpr
      (hS.preimage hm)
  let c₀ : GeodesicSpace :=
    ⟨s(((0 : ℝ) : BoundaryCircle), ((1 : ℝ) : BoundaryCircle)),
      fun hd => zero_ne_one (OnePoint.coe_injective (Sym2.mk_isDiag_iff.mp hd))⟩
  have h2 : MeasurableSet ({p : ℝ × ℝ | ¬ p.1 < p.2} ∩ pairToGeodesic ⁻¹' S) := by
    by_cases hc : c₀ ∈ S
    · have : {p : ℝ × ℝ | ¬ p.1 < p.2} ∩ pairToGeodesic ⁻¹' S = {p | ¬ p.1 < p.2} := by
        ext p; simp only [mem_inter_iff, mem_preimage, and_iff_left_iff_imp]
        intro hn; rw [show pairToGeodesic p = c₀ from dif_neg hn]; exact hc
      rw [this]; exact hopen.measurableSet.compl
    · have : {p : ℝ × ℝ | ¬ p.1 < p.2} ∩ pairToGeodesic ⁻¹' S = ∅ := by
        ext p; refine ⟨fun ⟨hn, hm⟩ => hc ?_, False.elim⟩
        have he : pairToGeodesic p = c₀ := dif_neg hn
        exact he ▸ hm
      rw [this]; exact MeasurableSet.empty
  convert h1.union h2 using 1
  ext p; by_cases hp : p.1 < p.2
  · exact ⟨fun h => Or.inl ⟨hp, h⟩, fun h => h.elim And.right And.right⟩
  · exact ⟨fun h => Or.inr ⟨hp, h⟩, fun h => h.elim And.right And.right⟩

private lemma lintegral_liouvilleMeasure {f : GeodesicSpace → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ c, f c ∂liouvilleMeasure =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        (if x < y then ENNReal.ofReal (((y - x) ^ 2)⁻¹) * f (pairToGeodesic (x, y)) else 0)
        ∂volume ∂volume := by
  unfold liouvilleMeasure
  rw [lintegral_map hf measurable_pairToGeodesic]
  change ∫⁻ a : ℝ × ℝ, (f ∘ pairToGeodesic) a
    ∂(volume.prod volume).withDensity liouvilleDensity = _
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_liouvilleDensity
    (hf.comp measurable_pairToGeodesic)]
  change ∫⁻ p : ℝ × ℝ, (liouvilleDensity * (f ∘ pairToGeodesic)) p ∂(volume.prod volume) = _
  rw [lintegral_prod]
  · refine lintegral_congr fun x => lintegral_congr fun y => ?_
    simp only [Pi.mul_apply, liouvilleDensity]
    split_ifs <;> simp
  · exact (measurable_liouvilleDensity.mul (hf.comp measurable_pairToGeodesic)).aemeasurable

private lemma real_cayley_dist_sq (x y : ℝ) :
    ‖(cayleyCircle (x : BoundaryCircle)).1 - (cayleyCircle (y : BoundaryCircle)).1‖ ^ 2 =
      4 * (y - x) ^ 2 / ((1 + x ^ 2) * (1 + y ^ 2)) := by
  have hx : (x : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have hy : (y : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have hdiff : (cayleyCircle (x : BoundaryCircle)).1 - (cayleyCircle (y : BoundaryCircle)).1 =
      (-2 * Complex.I * ((y : ℂ) - (x : ℂ))) /
        (((x : ℂ) + Complex.I) * ((y : ℂ) + Complex.I)) := by
    change ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) -
      ((y : ℂ) - Complex.I) / ((y : ℂ) + Complex.I) = _
    field_simp [hx, hy]; ring
  rw [hdiff, Complex.sq_norm, map_div₀, Complex.normSq.map_mul (-2 * Complex.I),
    Complex.normSq.map_mul ((x : ℂ) + Complex.I)]
  have h1 : Complex.normSq (-2 * Complex.I) = 4 := by simp [Complex.normSq_apply]; norm_num
  have h2 : Complex.normSq ((y : ℂ) - (x : ℂ)) = (y - x) ^ 2 := by
    simp [Complex.normSq_apply]; ring
  have h3 : Complex.normSq ((x : ℂ) + Complex.I) = 1 + x ^ 2 := by
    simp [Complex.normSq_apply]; ring
  have h4 : Complex.normSq ((y : ℂ) + Complex.I) = 1 + y ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [h1, h2, h3, h4]

private lemma liouvilleMeasure_isFiniteMeasureOnCompacts :
    IsFiniteMeasureOnCompacts liouvilleMeasure := by
  refine ⟨fun K hK => ?_⟩
  by_cases hne : K.Nonempty
  · obtain ⟨c₀, _, hc₀⟩ := hK.exists_isMinOn hne geodChord_continuous.continuousOn
    let δ : ℝ := geodChord c₀
    have hδ : 0 < δ := geodChord_pos c₀
    let S : Set GeodesicSpace := {c | δ ≤ geodChord c}
    have hKS : K ⊆ S := fun c hc => hc₀ hc
    have hS_meas : MeasurableSet S :=
      (isClosed_le continuous_const geodChord_continuous).measurableSet
    refine lt_of_le_of_lt (measure_mono hKS) ?_
    rw [← lintegral_indicator_one hS_meas,
      lintegral_liouvilleMeasure (measurable_one.indicator hS_meas)]
    have hbd : ∀ x y : ℝ,
        (if x < y then ENNReal.ofReal (((y - x) ^ 2)⁻¹) *
            (S.indicator (1 : GeodesicSpace → ℝ≥0∞) (pairToGeodesic (x, y))) else 0) ≤
          ENNReal.ofReal (4 / δ ^ 2) *
            (ENNReal.ofReal ((1 + x ^ 2)⁻¹) * ENNReal.ofReal ((1 + y ^ 2)⁻¹)) := by
      intro x y
      split_ifs with hxy
      · by_cases hmem : pairToGeodesic (x, y) ∈ S
        · rw [indicator_of_mem hmem, Pi.one_apply, mul_one,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hch : δ ≤ ‖(cayleyCircle (x : BoundaryCircle)).1 -
              (cayleyCircle (y : BoundaryCircle)).1‖ := by
            change δ ≤ Sym2.lift _ (pairToGeodesic (x, y)).1 at hmem
            rwa [pairToGeodesic_val hxy] at hmem
          have hsq : δ ^ 2 ≤ 4 * (y - x) ^ 2 / ((1 + x ^ 2) * (1 + y ^ 2)) := by
            rw [← real_cayley_dist_sq]
            nlinarith [norm_nonneg ((cayleyCircle (x : BoundaryCircle)).1 -
              (cayleyCircle (y : BoundaryCircle)).1)]
          have h1x : 0 < 1 + x ^ 2 := by positivity
          have h1y : 0 < 1 + y ^ 2 := by positivity
          have hyx : 0 < (y - x) ^ 2 := sq_pos_of_pos (sub_pos.mpr hxy)
          rw [le_div_iff₀ (mul_pos h1x h1y)] at hsq
          calc ((y - x) ^ 2)⁻¹ = 1 / (y - x) ^ 2 := (one_div _).symm
            _ ≤ 4 / (δ ^ 2 * ((1 + x ^ 2) * (1 + y ^ 2))) := by
                rw [div_le_div_iff₀ hyx (mul_pos (sq_pos_of_pos hδ) (mul_pos h1x h1y))]; nlinarith
            _ = 4 / δ ^ 2 * ((1 + x ^ 2)⁻¹ * (1 + y ^ 2)⁻¹) := by field_simp [hδ.ne']
        · rw [indicator_of_notMem hmem, mul_zero]; exact bot_le
      · exact bot_le
    have h1d : ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2)⁻¹) ∂volume < ⊤ := by
      have hi : ∫⁻ x : ℝ, ‖(1 + x ^ 2)⁻¹‖ₑ ∂volume < ⊤ := integrable_inv_one_add_sq.2
      convert hi using 1
      exact lintegral_congr fun x => (Real.enorm_eq_ofReal (by positivity)).symm
    refine lt_of_le_of_lt
      (lintegral_mono fun x => lintegral_mono fun y => hbd x y) ?_
    have hm1d : Measurable fun u : ℝ => ENNReal.ofReal ((1 + u ^ 2)⁻¹) :=
      ((measurable_const.add (measurable_id.pow_const 2)).inv).ennreal_ofReal
    have hpull : (∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (4 / δ ^ 2) *
        (ENNReal.ofReal ((1 + x ^ 2)⁻¹) * ENNReal.ofReal ((1 + y ^ 2)⁻¹)) ∂volume ∂volume) =
        ENNReal.ofReal (4 / δ ^ 2) *
          (∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2)⁻¹) ∂volume) *
          (∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2)⁻¹) ∂volume) := by
      have hin : ∀ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (4 / δ ^ 2) *
          (ENNReal.ofReal ((1 + x ^ 2)⁻¹) * ENNReal.ofReal ((1 + y ^ 2)⁻¹)) ∂volume) =
          (ENNReal.ofReal (4 / δ ^ 2) * ENNReal.ofReal ((1 + x ^ 2)⁻¹)) *
            ∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2)⁻¹) ∂volume := fun x => by
        simp_rw [← mul_assoc]; exact lintegral_const_mul _ hm1d
      simp_rw [hin]
      rw [lintegral_mul_const _ (hm1d.const_mul _), lintegral_const_mul _ hm1d]
    rw [hpull]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1d) h1d
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact ENNReal.zero_lt_top

/-- 1D change of variables `x ↦ -x⁻¹` on `(0, ∞)` and `(-∞, 0)` for `lintegral`. -/
private lemma lintegral_ioi_inv (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((x ^ 2)⁻¹) * g (x⁻¹) ∂volume =
      ∫⁻ u in Ioi (0 : ℝ), g u ∂volume := by
  have himg : (fun x : ℝ => x⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨x, hx, hxu⟩ => hxu ▸ inv_pos.mpr hx,
      fun hu => ⟨u⁻¹, inv_pos.mpr hu, inv_inv u⟩⟩
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) (Ioi 0) x :=
    fun x hx => (hasDerivAt_inv (mem_Ioi.mp hx).ne').hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x⁻¹) (Ioi (0 : ℝ)) := fun _ _ _ _ h => inv_inj.mp h
  conv_rhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj g]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  rw [abs_neg, abs_of_pos (by positivity)]

private lemma liouvilleMeasure_map_geodesicAct (A : SL2R) :
    Measure.map (geodesicAct A) liouvilleMeasure = liouvilleMeasure := by
  have hmeas : ∀ B : SL2R, Measurable (geodesicAct B) := fun B => by
    rw [geodesicAct_eq_homeo]; exact (geodesicHomeo (boundaryHomeo B)).continuous.measurable
  have hcomp : ∀ X Y : SL2R,
      Measure.map (geodesicAct X) liouvilleMeasure = liouvilleMeasure →
      Measure.map (geodesicAct Y) liouvilleMeasure = liouvilleMeasure →
      Measure.map (geodesicAct (X * Y)) liouvilleMeasure = liouvilleMeasure := by
    intro X Y hX hY
    have heq : geodesicAct (X * Y) = geodesicAct X ∘ geodesicAct Y := funext (geodesicAct_mul X Y)
    rw [heq, ← Measure.map_map (hmeas X) (hmeas Y), hY, hX]
  have hext_of_lintegral : ∀ B : SL2R,
      (∀ f : GeodesicSpace → ℝ≥0∞, Measurable f →
        ∫⁻ c, f (geodesicAct B c) ∂liouvilleMeasure = ∫⁻ c, f c ∂liouvilleMeasure) →
      Measure.map (geodesicAct B) liouvilleMeasure = liouvilleMeasure := by
    intro B h
    ext S hS
    rw [Measure.map_apply (hmeas B) hS, ← lintegral_indicator_one hS,
      ← h _ (measurable_one.indicator hS),
      ← lintegral_indicator_one (hS.preimage (hmeas B))]
    rfl
  have htrans : ∀ t : ℝ,
      Measure.map (geodesicAct (transMat t)) liouvilleMeasure = liouvilleMeasure := by
    intro t
    refine hext_of_lintegral (transMat t) fun f hf => ?_
    change (∫⁻ c, (f ∘ geodesicAct _) c ∂liouvilleMeasure) = _
    rw [lintegral_liouvilleMeasure (hf.comp (hmeas _)), lintegral_liouvilleMeasure hf]
    have hact : ∀ x y : ℝ, x < y →
        geodesicAct (transMat t) (pairToGeodesic (x, y)) = pairToGeodesic (x + t, y + t) := by
      intro x y hxy
      have hlt : x + t < y + t := by linarith
      apply Subtype.ext
      rw [geodesicAct_val, pairToGeodesic_val hxy, pairToGeodesic_val hlt,
        Sym2.map_mk, boundaryAct_trans_coe, boundaryAct_trans_coe]
    have step1 : ∀ x : ℝ,
        (∫⁻ y : ℝ, (if x < y then ENNReal.ofReal (((y - x) ^ 2)⁻¹) *
          f (geodesicAct (transMat t) (pairToGeodesic (x, y))) else 0) ∂volume) =
        ∫⁻ y : ℝ, (if x + t < y then ENNReal.ofReal (((y - (x + t)) ^ 2)⁻¹) *
          f (pairToGeodesic (x + t, y)) else 0) ∂volume := by
      intro x
      rw [← lintegral_add_right_eq_self (fun y =>
        if x + t < y then ENNReal.ofReal (((y - (x + t)) ^ 2)⁻¹) *
          f (pairToGeodesic (x + t, y)) else 0) t]
      refine lintegral_congr fun y => ?_
      by_cases hxy : x < y
      · have hlt : x + t < y + t := by linarith
        rw [if_pos hxy, if_pos hlt, hact x y hxy, show y + t - (x + t) = y - x by ring]
      · have hnlt : ¬ x + t < y + t := fun h => hxy (by linarith)
        rw [if_neg hxy, if_neg hnlt]
    dsimp only [Function.comp_apply]
    rw [lintegral_congr step1]
    exact lintegral_add_right_eq_self (fun u =>
      ∫⁻ y : ℝ, (if u < y then ENNReal.ofReal (((y - u) ^ 2)⁻¹) *
        f (pairToGeodesic (u, y)) else 0) ∂volume) t
  have hdiag : ∀ (a : ℝ) (ha : a ≠ 0),
      Measure.map (geodesicAct (diagMat a ha)) liouvilleMeasure = liouvilleMeasure := by
    intro a ha
    have hc : 0 < a * a := mul_self_pos.mpr ha
    refine hext_of_lintegral (diagMat a ha) fun f hf => ?_
    change (∫⁻ c, (f ∘ geodesicAct _) c ∂liouvilleMeasure) = _
    rw [lintegral_liouvilleMeasure (hf.comp (hmeas _)), lintegral_liouvilleMeasure hf]
    have hact : ∀ x y : ℝ, x < y →
        geodesicAct (diagMat a ha) (pairToGeodesic (x, y)) =
          pairToGeodesic (a * a * x, a * a * y) := by
      intro x y hxy
      have hlt : a * a * x < a * a * y := mul_lt_mul_of_pos_left hxy hc
      apply Subtype.ext
      rw [geodesicAct_val, pairToGeodesic_val hxy, pairToGeodesic_val hlt, Sym2.map_mk,
        boundaryAct_diag_coe, boundaryAct_diag_coe]
    have hscale : ∀ g : ℝ → ℝ≥0∞,
        ∫⁻ u : ℝ, g (a * a * u) ∂volume = ENNReal.ofReal ((a * a)⁻¹) * ∫⁻ u : ℝ, g u ∂volume := by
      intro g
      have him : (fun u : ℝ => a * a * u) '' univ = univ := by
        ext v; exact ⟨fun _ => trivial, fun _ => ⟨(a * a)⁻¹ * v, trivial, by field_simp [hc.ne']⟩⟩
      have hd : ∀ u ∈ (univ : Set ℝ),
          HasDerivWithinAt (fun w : ℝ => a * a * w) (a * a) univ u := fun u _ =>
        (by simpa using (hasDerivAt_id u).const_mul (a * a) : HasDerivAt _ _ u).hasDerivWithinAt
      have hinj : InjOn (fun u : ℝ => a * a * u) univ :=
        fun _ _ _ _ h => mul_left_cancel₀ hc.ne' h
      have h1 := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hinj g
      rw [him, setLIntegral_univ, setLIntegral_univ] at h1
      simp_rw [abs_of_pos hc] at h1
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
      rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le,
        inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
    calc _ = ∫⁻ x : ℝ, ENNReal.ofReal (a * a) *
          ∫⁻ y : ℝ, (if a * a * x < y then ENNReal.ofReal (((y - a * a * x) ^ 2)⁻¹) *
            f (pairToGeodesic (a * a * x, y)) else 0) ∂volume ∂volume := by
          refine lintegral_congr fun x => ?_
          have hs := hscale fun y =>
            if a * a * x < y then ENNReal.ofReal (((y - a * a * x) ^ 2)⁻¹) *
              f (pairToGeodesic (a * a * x, y)) else 0
          have hlhs : (∫⁻ y : ℝ, (if x < y then ENNReal.ofReal (((y - x) ^ 2)⁻¹) *
              f (geodesicAct (diagMat a ha) (pairToGeodesic (x, y))) else 0) ∂volume) =
              ENNReal.ofReal ((a * a) ^ 2) *
                ∫⁻ y : ℝ, (if a * a * x < a * a * y then
                  ENNReal.ofReal (((a * a * y - a * a * x) ^ 2)⁻¹) *
                  f (pairToGeodesic (a * a * x, a * a * y)) else 0) ∂volume := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun y => ?_
            by_cases hxy : x < y
            · have hlt : a * a * x < a * a * y := mul_lt_mul_of_pos_left hxy hc
              rw [if_pos hxy, if_pos hlt, hact x y hxy, ← mul_assoc,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 2; have hyx : y - x ≠ 0 := (sub_pos.mpr hxy).ne'
              field_simp [hc.ne', hyx]
            · have hnlt : ¬ a * a * x < a * a * y := fun h => hxy (lt_of_mul_lt_mul_left h hc.le)
              rw [if_neg hxy, if_neg hnlt, mul_zero]
          dsimp only [Function.comp_apply]
          rw [hlhs, hs, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [hc.ne']
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ,
            (if x < y then ENNReal.ofReal (((y - x) ^ 2)⁻¹) * f (pairToGeodesic (x, y)) else 0)
            ∂volume ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            hscale (fun u => ∫⁻ y : ℝ, (if u < y then ENNReal.ofReal (((y - u) ^ 2)⁻¹) *
              f (pairToGeodesic (u, y)) else 0) ∂volume), ← mul_assoc,
            ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
  have hinv : Measure.map (geodesicAct invMat) liouvilleMeasure = liouvilleMeasure := by
    refine hext_of_lintegral invMat fun f hf => ?_
    change (∫⁻ c, (f ∘ geodesicAct _) c ∂liouvilleMeasure) = _
    rw [lintegral_liouvilleMeasure (hf.comp (hmeas _)), lintegral_liouvilleMeasure hf]
    let G : (GeodesicSpace → ℝ≥0∞) → ℝ → ℝ → ℝ≥0∞ := fun h x y =>
      if x < y then ENNReal.ofReal (((y - x) ^ 2)⁻¹) * h (pairToGeodesic (x, y)) else 0
    have hG_meas : ∀ h : GeodesicSpace → ℝ≥0∞, Measurable h →
        Measurable fun p : ℝ × ℝ => G h p.1 p.2 := fun h hh =>
      Measurable.ite (isOpen_lt continuous_fst continuous_snd).measurableSet
        ((((measurable_snd.sub measurable_fst).pow_const 2).inv.ennreal_ofReal).mul
          (hh.comp measurable_pairToGeodesic)) measurable_const
    -- Split `ℝ` a.e. into `Iio 0 ⊔ Ioi 0` (since `{0}` has measure 0)
    have hsplit : ∀ k : ℝ → ℝ≥0∞,
        ∫⁻ x : ℝ, k x ∂volume =
          (∫⁻ x in Ioi (0 : ℝ), k (-x) ∂volume) + ∫⁻ x in Ioi (0 : ℝ), k x ∂volume := by
      intro k
      have hae : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
        have hae0 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume := by simp [mem_ae_iff]
        refine Filter.eventually_of_mem hae0 ?_
        intro x (hx : x ≠ 0)
        exact propext ⟨fun _ => trivial, fun _ => lt_or_gt_of_ne hx⟩
      rw [← setLIntegral_univ, ← setLIntegral_congr hae,
        lintegral_union measurableSet_Ioi (disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_Iio, mem_Ioi] at h1 h2; linarith)]
      congr 1
      rw [← lintegral_indicator measurableSet_Iio, ← lintegral_neg_eq_self,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x => ?_
      change (Iio (0 : ℝ)).indicator k (-x) = (Ioi (0 : ℝ)).indicator (fun y => k (-y)) x
      by_cases hx : 0 < x
      · have hnx : -x ∈ Iio (0 : ℝ) := neg_neg_of_pos hx
        have hpx : x ∈ Ioi (0 : ℝ) := hx
        rw [indicator_of_mem hnx, indicator_of_mem hpx]
      · have hnx : -x ∉ Iio (0 : ℝ) := fun (h : -x < 0) => hx (neg_lt_zero.mp h)
        have hpx : x ∉ Ioi (0 : ℝ) := hx
        rw [indicator_of_notMem hnx, indicator_of_notMem hpx]
    -- Compute each of the 3 non-vanishing quadrants `(x<0,y<0)`, `(x<0,y>0)`, `(x>0,y>0)`!
    have hquad : ∀ (h : GeodesicSpace → ℝ≥0∞), Measurable h →
        (∫⁻ x : ℝ, ∫⁻ y : ℝ, G h x y ∂volume ∂volume) =
          (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), G h (-u) (-v) ∂volume ∂volume) +
          (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), G h (-u) v ∂volume ∂volume) +
          (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), G h u v ∂volume ∂volume) := by
      intro h hm
      rw [hsplit]
      simp_rw [hsplit (G h _)]
      have hzero : ∀ u ∈ Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), G h u (-v) ∂volume = 0 := by
        intro u (hu : 0 < u)
        refine (setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_).trans
          lintegral_zero
        exact if_neg (by linarith)
      have h4 : (∫⁻ u in Ioi (0 : ℝ),
          ((∫⁻ v in Ioi (0 : ℝ), G h u (-v) ∂volume) +
            ∫⁻ v in Ioi (0 : ℝ), G h u v ∂volume) ∂volume) =
          ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), G h u v ∂volume ∂volume :=
        setLIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [hzero u hu, zero_add]
      rw [h4]
      have hm1 : Measurable fun u : ℝ => ∫⁻ v in Ioi (0 : ℝ), G h (-u) (-v) ∂volume :=
          ((hG_meas h hm).comp
            (measurable_fst.neg.prodMk measurable_snd.neg)).lintegral_prod_right'
      rw [lintegral_add_left hm1, add_assoc]
    change (∫⁻ x : ℝ, ∫⁻ y : ℝ, G (f ∘ geodesicAct invMat) x y ∂volume ∂volume) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, G f x y ∂volume ∂volume
    rw [hquad (f ∘ geodesicAct invMat) (hf.comp (hmeas _)), hquad f hf]
    have hq1 : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        G (f ∘ geodesicAct invMat) (-u) (-v) ∂volume ∂volume) =
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), G f u v ∂volume ∂volume := by
      have hinner : ∀ u ∈ Ioi (0 : ℝ),
          (∫⁻ v in Ioi (0 : ℝ), G (f ∘ geodesicAct invMat) (-u) (-v) ∂volume) =
            ENNReal.ofReal ((u ^ 2)⁻¹) *
              ∫⁻ w in Ioi (0 : ℝ), G f (u⁻¹) w ∂volume := by
        intro u (hu : 0 < u)
        rw [← lintegral_ioi_inv (fun w => G f (u⁻¹) w),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
        simp only [G, Function.comp_apply]
        have hiff : -u < -v ↔ u⁻¹ < v⁻¹ :=
          ⟨fun h => inv_strictAnti₀ hv (by linarith),
            fun h => neg_lt_neg (by simpa using inv_strictAnti₀ (inv_pos.mpr hu) h)⟩
        by_cases hlt : -u < -v
        · have hlt' : u⁻¹ < v⁻¹ := hiff.mp hlt
          have hact : geodesicAct invMat (pairToGeodesic (-u, -v)) =
              pairToGeodesic (u⁻¹, v⁻¹) := by
            apply Subtype.ext
            rw [geodesicAct_val, pairToGeodesic_val hlt, pairToGeodesic_val hlt', Sym2.map_mk,
              boundaryAct_inv_ne _ (neg_ne_zero.mpr hu.ne'),
              boundaryAct_inv_ne _ (neg_ne_zero.mpr hv.ne'), neg_inv, neg_neg, neg_inv, neg_neg]
          rw [if_pos hlt, if_pos hlt', hact, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [hu.ne', hv.ne']; ring
        · rw [if_neg hlt, if_neg (mt hiff.mpr hlt), mul_zero, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      exact lintegral_ioi_inv (fun x => ∫⁻ w in Ioi (0 : ℝ), G f x w ∂volume)
    have hq3 : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        G (f ∘ geodesicAct invMat) u v ∂volume ∂volume) =
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), G f (-u) (-v) ∂volume ∂volume := by
      have hinner : ∀ u ∈ Ioi (0 : ℝ),
          (∫⁻ v in Ioi (0 : ℝ), G (f ∘ geodesicAct invMat) u v ∂volume) =
            ENNReal.ofReal ((u ^ 2)⁻¹) *
              ∫⁻ w in Ioi (0 : ℝ), G f (-(u⁻¹)) (-w) ∂volume := by
        intro u (hu : 0 < u)
        rw [← lintegral_ioi_inv (fun w => G f (-(u⁻¹)) (-w)),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
        simp only [G, Function.comp_apply]
        have hiff : u < v ↔ -(u⁻¹) < -(v⁻¹) :=
          ⟨fun h => neg_lt_neg (inv_strictAnti₀ hu h),
            fun h => by
              rw [← inv_inv u, ← inv_inv v]
              exact inv_strictAnti₀ (inv_pos.mpr hv) (neg_lt_neg_iff.mp h)⟩
        by_cases hlt : u < v
        · have hlt' : -(u⁻¹) < -(v⁻¹) := hiff.mp hlt
          have hact : geodesicAct invMat (pairToGeodesic (u, v)) =
              pairToGeodesic (-(u⁻¹), -(v⁻¹)) := by
            apply Subtype.ext
            rw [geodesicAct_val, pairToGeodesic_val hlt, pairToGeodesic_val hlt', Sym2.map_mk,
              boundaryAct_inv_ne _ hu.ne', boundaryAct_inv_ne _ hv.ne']
          rw [if_pos hlt, if_pos hlt', hact, ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp [hu.ne', hv.ne']; ring
        · rw [if_neg hlt, if_neg (mt hiff.mpr hlt), mul_zero, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
      exact lintegral_ioi_inv (fun x => ∫⁻ w in Ioi (0 : ℝ), G f (-x) (-w) ∂volume)
    have hq2 : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
        G (f ∘ geodesicAct invMat) (-u) v ∂volume ∂volume) =
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), G f (-u) v ∂volume ∂volume := by
      have hinner : ∀ u ∈ Ioi (0 : ℝ),
          (∫⁻ v in Ioi (0 : ℝ), G (f ∘ geodesicAct invMat) (-u) v ∂volume) =
            ENNReal.ofReal ((u ^ 2)⁻¹) *
              ∫⁻ w in Ioi (0 : ℝ), G f (-w) (u⁻¹) ∂volume := by
        intro u (hu : 0 < u)
        rw [← lintegral_ioi_inv (fun w => G f (-w) (u⁻¹)),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
        simp only [G, Function.comp_apply]
        have hlt : -u < v := by linarith
        have hlt' : -(v⁻¹) < u⁻¹ := lt_trans (neg_neg_of_pos (inv_pos.mpr hv)) (inv_pos.mpr hu)
        have hact : geodesicAct invMat (pairToGeodesic (-u, v)) =
            pairToGeodesic (-(v⁻¹), u⁻¹) := by
          apply Subtype.ext
          rw [geodesicAct_val, pairToGeodesic_val hlt, pairToGeodesic_val hlt', Sym2.map_mk,
            boundaryAct_inv_ne _ (neg_ne_zero.mpr hu.ne'), boundaryAct_inv_ne _ hv.ne',
            neg_inv, neg_neg, Sym2.eq_swap]
        rw [if_pos hlt, if_pos hlt', hact, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp [hu.ne', hv.ne']
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
        lintegral_ioi_inv (fun y => ∫⁻ w in Ioi (0 : ℝ), G f (-w) y ∂volume),
        lintegral_lintegral_swap (f := fun y w => G f (-w) y)
          ((hG_meas f hf).comp (measurable_snd.neg.prodMk measurable_fst)).aemeasurable]
    rw [hq1, hq2, hq3]; ac_rfl
  rcases sl2_factor A with ⟨a, ha, t, rfl⟩ | ⟨t₁, t₂, a, ha, rfl⟩
  · exact hcomp _ _ (htrans t) (hdiag a ha)
  · exact hcomp _ _ (htrans t₁)
      (hcomp _ _ (hdiag a ha) (hcomp _ _ hinv (htrans t₂)))

private lemma isGeodesicCurrent_liouville {Γ : Type u} [Group Γ]
    {h₀ : FuchsianMarking Γ} (h : MarkedHyperbolic h₀) :
    IsGeodesicCurrent h₀ (liouvilleCurrentMeasure h) := by
  let Φ : GeodesicSpace ≃ₜ GeodesicSpace := geodesicHomeo h.phi.symm
  have hL : liouvilleCurrentMeasure h = Measure.map Φ liouvilleMeasure := rfl
  refine ⟨⟨fun K hK => ?_⟩, fun γ => ?_⟩
  · rw [hL, Measure.map_apply Φ.continuous.measurable hK.isClosed.measurableSet]
    have hpre : Φ ⁻¹' K = Φ.symm '' K := by
      ext c; exact ⟨fun h => ⟨Φ c, h, Φ.symm_apply_apply c⟩,
        fun ⟨d, hd, he⟩ => by change Φ c ∈ K; rwa [← he, Φ.apply_symm_apply]⟩
    rw [hpre]
    exact liouvilleMeasure_isFiniteMeasureOnCompacts.lt_top_of_isCompact
      (hK.image Φ.symm.continuous)
  · have hact_m : ∀ B : SL2R, Measurable (geodesicAct B) := fun B => by
      rw [geodesicAct_eq_homeo]; exact (geodesicHomeo (boundaryHomeo B)).continuous.measurable
    have hintertwine : geodesicAct (h₀.rho γ) ∘ Φ = Φ ∘ geodesicAct (h.marking.rho γ) := by
      ext c
      have hb : ∀ ξ : BoundaryCircle,
          boundaryAct (h₀.rho γ) (h.phi.symm ξ) =
            h.phi.symm (boundaryAct (h.marking.rho γ) ξ) := fun ξ =>
        h.phi.injective (by rw [h.equivariant, h.phi.apply_symm_apply, h.phi.apply_symm_apply])
      simp only [Function.comp_apply, geodesicAct_eq, Φ, geodesicHomeo,
        geodesicMap]
      apply Subtype.ext
      change Sym2.map (boundaryAct (h₀.rho γ)) (Sym2.map h.phi.symm c.1) =
        Sym2.map h.phi.symm (Sym2.map (boundaryAct (h.marking.rho γ)) c.1)
      rw [Sym2.map_map, Sym2.map_map,
        show (boundaryAct (h₀.rho γ) ∘ h.phi.symm) =
          (h.phi.symm ∘ boundaryAct (h.marking.rho γ)) from funext hb]
    rw [hL, Measure.map_map (hact_m _) Φ.continuous.measurable, hintertwine,
      ← Measure.map_map Φ.continuous.measurable (hact_m _),
      liouvilleMeasure_map_geodesicAct]

/-! ### Section 4: Fundamental domain, partition of unity, and Tonelli reduction -/

private lemma exists_fundamentalDomain {Γ : Type u} [Group Γ] [Countable Γ]
    (h₀ : FuchsianMarking Γ) :
    ∃ F : Set HypPlane, IsFundamentalDomain h₀ F := by
  obtain ⟨K, hK, hcov⟩ := h₀.cocompact
  let lexLe : ℂ → ℂ → Prop := fun z w => z.re < w.re ∨ (z.re = w.re ∧ z.im ≤ w.im)
  let F : Set HypPlane :=
    {z | z ∈ K ∧ ∀ γ : Γ, mobiusAct (h₀.rho γ) z ∈ K → lexLe z.1 (mobiusAct (h₀.rho γ) z).1}
  have hF_meas : MeasurableSet F := by
    have heq : F = K ∩ ⋂ γ : Γ,
        ((mobiusAct (h₀.rho γ) ⁻¹' K)ᶜ ∪
          ({z : HypPlane | z.1.re < (mobiusAct (h₀.rho γ) z).1.re} ∪
            ({z : HypPlane | z.1.re = (mobiusAct (h₀.rho γ) z).1.re} ∩
              {z : HypPlane | z.1.im ≤ (mobiusAct (h₀.rho γ) z).1.im}))) := by
      ext z
      simp only [F, lexLe, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
        mem_preimage]
      exact and_congr_right' (forall_congr' fun γ => imp_iff_not_or)
    rw [heq]
    refine hK.isClosed.measurableSet.inter (MeasurableSet.iInter fun γ => ?_)
    have hc : Continuous (mobiusAct (h₀.rho γ)) := mobiusAct_continuous _
    have hre1 : Continuous fun z : HypPlane => z.1.re :=
      Complex.continuous_re.comp continuous_subtype_val
    have him1 : Continuous fun z : HypPlane => z.1.im :=
      Complex.continuous_im.comp continuous_subtype_val
    have hre2 : Continuous fun z : HypPlane => (mobiusAct (h₀.rho γ) z).1.re := hre1.comp hc
    have him2 : Continuous fun z : HypPlane => (mobiusAct (h₀.rho γ) z).1.im := him1.comp hc
    exact (hK.isClosed.preimage hc).measurableSet.compl.union
      ((isOpen_lt hre1 hre2).measurableSet.union
        ((isClosed_eq hre1 hre2).measurableSet.inter (isClosed_le him1 him2).measurableSet))
  refine ⟨F, hF_meas, fun z => ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := hcov z
  let S : Set Γ := {γ | mobiusAct (h₀.rho γ) z ∈ K}
  have hS_fin : S.Finite := by
    have hprop := h₀.proper K hK
    let f : Γ → Γ := fun γ => γ * γ₀⁻¹
    have hfin' : (f ⁻¹' {δ : Γ | (K ∩ (mobiusAct (h₀.rho δ) '' K)).Nonempty}).Finite :=
      hprop.preimage (mul_left_injective γ₀⁻¹).injOn
    refine hfin'.subset fun γ (hγ : mobiusAct (h₀.rho γ) z ∈ K) => ?_
    refine ⟨mobiusAct (h₀.rho γ) z, hγ, mobiusAct (h₀.rho γ₀) z, hγ₀, ?_⟩
    change mobiusAct (h₀.rho (γ * γ₀⁻¹)) (mobiusAct (h₀.rho γ₀) z) = mobiusAct (h₀.rho γ) z
    rw [← h₀.map_mul, inv_mul_cancel_right]
  have hS_ne : S.Nonempty := ⟨γ₀, hγ₀⟩
  -- Pick lex-minimum element in the finite nonempty set `S`
  have hex_min : ∃ γ₁ ∈ S, ∀ γ ∈ S,
      lexLe (mobiusAct (h₀.rho γ₁) z).1 (mobiusAct (h₀.rho γ) z).1 := by
    let fs : Finset Γ := hS_fin.toFinset
    have hfs_ne : fs.Nonempty := hS_fin.toFinset_nonempty.mpr hS_ne
    have hlin : ∀ a b : ℂ, lexLe a b ∨ lexLe b a := fun a b => by
      rcases lt_trichotomy a.re b.re with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total a.im b.im with hi | hi
        · exact Or.inl (Or.inr ⟨h, hi⟩)
        · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
      · exact Or.inr (Or.inl h)
    have htrans : ∀ a b c : ℂ, lexLe a b → lexLe b c → lexLe a c := by
      rintro a b c (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (h2 ▸ h1)
      · exact Or.inl (h1.symm ▸ h2)
      · exact Or.inr ⟨h1.trans h2, le_trans h1' h2'⟩
    have hfin_min : ∀ (t : Finset Γ), t.Nonempty →
        ∃ γ₁ ∈ t, ∀ γ ∈ t, lexLe (mobiusAct (h₀.rho γ₁) z).1 (mobiusAct (h₀.rho γ) z).1 := by
      classical
      intro t
      refine Finset.induction_on t (fun h => False.elim (Finset.not_nonempty_empty h)) ?_
      intro a s _ ih _
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact ⟨a, Finset.mem_singleton_self a, fun γ hγ => by
          rw [Finset.mem_singleton.mp hγ]; exact Or.inr ⟨rfl, le_rfl⟩⟩
      · obtain ⟨b, hb, hmin⟩ := ih hsne
        rcases hlin (mobiusAct (h₀.rho a) z).1 (mobiusAct (h₀.rho b) z).1 with hab | hba
        · refine ⟨a, Finset.mem_insert_self a s, fun γ hγ => ?_⟩
          rcases Finset.mem_insert.mp hγ with rfl | hγs
          · exact Or.inr ⟨rfl, le_rfl⟩
          · exact htrans _ _ _ hab (hmin γ hγs)
        · refine ⟨b, Finset.mem_insert_of_mem hb, fun γ hγ => ?_⟩
          rcases Finset.mem_insert.mp hγ with rfl | hγs
          · exact hba
          · exact hmin γ hγs
    obtain ⟨γ₁, h1, hm⟩ := hfin_min fs hfs_ne
    exact ⟨γ₁, hS_fin.mem_toFinset.mp h1, fun γ hγ => hm γ (hS_fin.mem_toFinset.mpr hγ)⟩
  obtain ⟨γ₁, hγ₁S, hγ₁min⟩ := hex_min
  refine ⟨γ₁, ⟨hγ₁S, fun δ hδ => ?_⟩, fun γ₂ ⟨hγ₂S, hγ₂min⟩ => ?_⟩
  · rw [← h₀.map_mul] at hδ ⊢
    exact hγ₁min (δ * γ₁) hδ
  · have h12 : lexLe (mobiusAct (h₀.rho γ₁) z).1 (mobiusAct (h₀.rho γ₂) z).1 := hγ₁min γ₂ hγ₂S
    have h21 : lexLe (mobiusAct (h₀.rho γ₂) z).1 (mobiusAct (h₀.rho γ₁) z).1 := by
      have hmem : mobiusAct (h₀.rho (γ₁ * γ₂⁻¹)) (mobiusAct (h₀.rho γ₂) z) ∈ K := by
        rwa [← h₀.map_mul, inv_mul_cancel_right]
      have := hγ₂min (γ₁ * γ₂⁻¹) hmem
      rwa [← h₀.map_mul, inv_mul_cancel_right] at this
    have heq_c : (mobiusAct (h₀.rho γ₁) z).1 = (mobiusAct (h₀.rho γ₂) z).1 := by
      rcases h12 with h1 | ⟨h1, h1'⟩ <;> rcases h21 with h2 | ⟨h2, h2'⟩
      · exact False.elim (lt_asymm h1 h2)
      · linarith
      · linarith
      · exact Complex.ext h1 (le_antisymm h1' h2')
    have hfix : mobiusAct (h₀.rho (γ₂ * γ₁⁻¹)) (mobiusAct (h₀.rho γ₁) z) =
        mobiusAct (h₀.rho γ₁) z := by
      rw [← h₀.map_mul, inv_mul_cancel_right]
      exact Subtype.ext heq_c.symm
    by_contra hne
    have hne1 : γ₂ * γ₁⁻¹ ≠ 1 := fun h1 => hne (eq_of_mul_inv_eq_one h1)
    exact h₀.free (γ₂ * γ₁⁻¹) hne1 _ hfix

private lemma exists_partitionOfUnity {Γ : Type u} [Group Γ] (h : FuchsianMarking Γ) :
    ∃ (χ : HypPlane → ℝ) (R₀ : ℝ),
      Continuous χ ∧ (∀ z, 0 ≤ χ z) ∧ 0 ≤ R₀ ∧ R₀ < 1 ∧
      (∀ z : HypPlane, R₀ < ‖(cayleyDisk z).1‖ → χ z = 0) ∧
      (∀ z : HypPlane, ∑' γ : Γ, χ (mobiusAct (h.rho γ) z) = 1) := by
  obtain ⟨K, hK, hcov⟩ := h.cocompact
  have hK_disk : IsCompact (cayleyDisk '' K) := hK.image cayleyDisk.continuous
  obtain ⟨R₁, hR₁_ge, hR₁_lt, hR₁_bd⟩ :
      ∃ R₁ : ℝ, 0 ≤ R₁ ∧ R₁ < 1 ∧ ∀ z ∈ K, ‖(cayleyDisk z).1‖ ≤ R₁ := by
    by_cases hne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀⟩ := hK.exists_isMaxOn hne
        (continuous_norm.comp (continuous_subtype_val.comp cayleyDisk.continuous)).continuousOn
      exact ⟨‖(cayleyDisk z₀).1‖, norm_nonneg _, (cayleyDisk z₀).2, fun z hz => hz₀ hz⟩
    · exact ⟨0, le_rfl, one_pos, fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  let R₀ : ℝ := (R₁ + 1) / 2
  have hR₀_ge : 0 ≤ R₀ := by positivity
  have hR₀_lt : R₀ < 1 := by change (R₁ + 1) / 2 < 1; linarith
  have hR₁_R₀ : R₁ < R₀ := by change R₁ < (R₁ + 1) / 2; linarith
  let φ₀ : HypPlane → ℝ := fun z => max 0 (R₀ - ‖(cayleyDisk z).1‖)
  have hφ₀_cont : Continuous φ₀ :=
    continuous_const.max
      (continuous_const.sub
        (continuous_norm.comp (continuous_subtype_val.comp cayleyDisk.continuous)))
  have hφ₀_nonneg : ∀ z, 0 ≤ φ₀ z := fun _ => le_max_left _ _
  have hφ₀_van : ∀ z, R₀ < ‖(cayleyDisk z).1‖ → φ₀ z = 0 := fun z hz =>
    max_eq_left (by linarith)
  let K₀ : Set HypPlane := {z | ‖(cayleyDisk z).1‖ ≤ R₀}
  have hK₀_comp : IsCompact K₀ := by
    let D₀ : Set UnitDisk := Subtype.val ⁻¹' Metric.closedBall (0 : ℂ) R₀
    have hD₀ : IsCompact D₀ := by
      have hcb : IsCompact (Metric.closedBall (0 : ℂ) R₀) := isCompact_closedBall 0 R₀
      have hsub : ∀ w ∈ Metric.closedBall (0 : ℂ) R₀, ‖w‖ < 1 := fun w hw => by
        rw [Metric.mem_closedBall, dist_zero_right] at hw; linarith
      have hind : Topology.IsInducing (Subtype.val : UnitDisk → ℂ) := ⟨rfl⟩
      rw [hind.isCompact_iff]
      have him : Subtype.val '' D₀ = Metric.closedBall (0 : ℂ) R₀ := by
        ext w; exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun h => ⟨⟨w, hsub w h⟩, h, rfl⟩⟩
      rw [him]; exact hcb
    have heq : K₀ = cayleyDisk.symm '' D₀ := by
      ext z; exact ⟨fun (h : ‖(cayleyDisk z).1‖ ≤ R₀) =>
        ⟨cayleyDisk z, by simpa [D₀, Metric.mem_closedBall, dist_zero_right] using h,
          cayleyDisk.symm_apply_apply z⟩,
        fun ⟨w, hw, he⟩ => by
          show ‖(cayleyDisk z).1‖ ≤ R₀
          rw [← he, cayleyDisk.apply_symm_apply]
          simpa [D₀, Metric.mem_closedBall, dist_zero_right] using hw⟩
    rw [heq]; exact hD₀.image cayleyDisk.symm.continuous
  have hloc_fin : ∀ z₀ : HypPlane,
      ∃ (V : Set HypPlane) (s : Finset Γ), V ∈ 𝓝 z₀ ∧
        ∀ z ∈ V, ∀ γ : Γ, γ ∉ s → φ₀ (mobiusAct (h.rho γ) z) = 0 := by
    intro z₀
    let r : ℝ := (‖(cayleyDisk z₀).1‖ + 1) / 2
    have hr_lt : r < 1 := by
      have : ‖(cayleyDisk z₀).1‖ < 1 := (cayleyDisk z₀).2; dsimp only [r]; linarith
    have hz₀_r : ‖(cayleyDisk z₀).1‖ < r := by
      have : ‖(cayleyDisk z₀).1‖ < 1 := (cayleyDisk z₀).2; dsimp only [r]; linarith
    let KV : Set HypPlane := {z | ‖(cayleyDisk z).1‖ ≤ r}
    have hKV_comp : IsCompact KV := by
      have hcb : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
      let emb : Metric.closedBall (0 : ℂ) r → UnitDisk := fun w => ⟨w.1, by
        have hw := w.2; rw [Metric.mem_closedBall, dist_zero_right] at hw; linarith⟩
      have hD : IsCompact {w : UnitDisk | ‖w.1‖ ≤ r} := by
        have hind : Topology.IsInducing (Subtype.val : UnitDisk → ℂ) := ⟨rfl⟩
        rw [hind.isCompact_iff]
        have him : Subtype.val '' {w : UnitDisk | ‖w.1‖ ≤ r} = Metric.closedBall (0 : ℂ) r := by
          ext w; rw [Metric.mem_closedBall, dist_zero_right]
          exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun h => ⟨⟨w, lt_of_le_of_lt h hr_lt⟩, h, rfl⟩⟩
        rw [him]; exact hcb
      have heq : KV = cayleyDisk.symm '' {w : UnitDisk | ‖w.1‖ ≤ r} := by
        ext z; refine ⟨fun h => ⟨cayleyDisk z, h, cayleyDisk.symm_apply_apply z⟩,
          fun ⟨w, hw, he⟩ => ?_⟩
        change ‖(cayleyDisk z).1‖ ≤ r; rw [← he, cayleyDisk.apply_symm_apply]; exact hw
      rw [heq]; exact hD.image cayleyDisk.symm.continuous
    have hKV_nhds : KV ∈ 𝓝 z₀ :=
      Filter.mem_of_superset
        ((isOpen_lt (continuous_norm.comp
          (continuous_subtype_val.comp cayleyDisk.continuous)) continuous_const).mem_nhds hz₀_r)
        fun z (hz : _ < r) => hz.le
    have hfin := h.proper (KV ∪ K₀) (hKV_comp.union hK₀_comp)
    refine ⟨KV, hfin.toFinset, hKV_nhds, fun z hz γ hγ => ?_⟩
    by_contra hne
    have hle : ‖(cayleyDisk (mobiusAct (h.rho γ) z)).1‖ ≤ R₀ := by
      by_contra hgt; push Not at hgt; exact hne (hφ₀_van _ hgt)
    refine hγ (hfin.mem_toFinset.mpr ?_)
    exact ⟨mobiusAct (h.rho γ) z, Or.inr hle, z, Or.inl hz, rfl⟩
  let S : HypPlane → ℝ := fun z => ∑' γ : Γ, φ₀ (mobiusAct (h.rho γ) z)
  have hS_cont : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨V, s, hV, hvan⟩ := hloc_fin z₀
    have heq : S =ᶠ[𝓝 z₀] fun z => ∑ γ ∈ s, φ₀ (mobiusAct (h.rho γ) z) :=
      Filter.eventually_of_mem hV fun z hz => tsum_eq_sum (hvan z hz)
    refine ContinuousAt.congr ?_ heq.symm
    exact (continuous_finsetSum s fun γ _ =>
      hφ₀_cont.comp (mobiusAct_continuous (h.rho γ))).continuousAt
  have hS_pos : ∀ z, 0 < S z := by
    intro z
    obtain ⟨V, s, hV, hvan⟩ := hloc_fin z
    have hzV : z ∈ V := mem_of_mem_nhds hV
    obtain ⟨γ₀, hγ₀⟩ := hcov z
    have hpos : 0 < φ₀ (mobiusAct (h.rho γ₀) z) :=
      lt_max_of_lt_right (sub_pos.mpr (lt_of_le_of_lt (hR₁_bd _ hγ₀) hR₁_R₀))
    have hmem : γ₀ ∈ s := by by_contra hns; linarith [hvan z hzV γ₀ hns]
    change 0 < ∑' γ : Γ, φ₀ (mobiusAct (h.rho γ) z)
    rw [tsum_eq_sum (hvan z hzV)]
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun γ => φ₀ (mobiusAct (h.rho γ) z))
        (fun _ _ => hφ₀_nonneg _) hmem)
  have hS_inv : ∀ (δ : Γ) (z : HypPlane), S (mobiusAct (h.rho δ) z) = S z := by
    intro δ z
    change (∑' γ : Γ, φ₀ (mobiusAct (h.rho γ) (mobiusAct (h.rho δ) z))) =
      ∑' γ : Γ, φ₀ (mobiusAct (h.rho γ) z)
    simp_rw [← h.map_mul]
    exact Equiv.tsum_eq (Equiv.mulRight δ) fun γ => φ₀ (mobiusAct (h.rho γ) z)
  let χ : HypPlane → ℝ := fun z => φ₀ z / S z
  refine ⟨χ, R₀, hφ₀_cont.div hS_cont fun z => (hS_pos z).ne',
    fun z => div_nonneg (hφ₀_nonneg z) (hS_pos z).le, hR₀_ge, hR₀_lt,
    fun z hz => by simp [χ, hφ₀_van z hz], fun z => ?_⟩
  simp only [χ, hS_inv, div_eq_mul_inv]
  rw [tsum_mul_right]
  exact mul_inv_cancel₀ (hS_pos z).ne'

open scoped Classical in
/-- Nonnegative integrand `(c₁, c₂) ↦ χ(c₁ ∩ c₂)` on `G(ℍ²) × G(ℍ²)` (zero off `transSet`). -/
private noncomputable def dgIntegrand (χ : HypPlane → ℝ)
    (c₁ c₂ : GeodesicSpace) : ℝ≥0∞ :=
  if hp : (c₁, c₂) ∈ transSet then ENNReal.ofReal (χ (Classical.choose hp)) else 0

private lemma measurable_dgIntegrand {χ : HypPlane → ℝ} (hχ : Continuous χ) :
    Measurable fun p : GeodesicSpace × GeodesicSpace => dgIntegrand χ p.1 p.2 := by
  let g : transSet → ℝ≥0∞ := fun p => ENNReal.ofReal (χ (Classical.choose p.2))
  have hg : Measurable g := (hχ.comp continuous_interPt).measurable.ennreal_ofReal
  intro S hS
  have h1 : MeasurableSet (transSet ∩ (fun p : GeodesicSpace × GeodesicSpace =>
      dgIntegrand χ p.1 p.2) ⁻¹' S) := by
    have heq : transSet ∩ (fun p : GeodesicSpace × GeodesicSpace =>
        dgIntegrand χ p.1 p.2) ⁻¹' S = Subtype.val '' (g ⁻¹' S) := by
      ext p; constructor
      · rintro ⟨hp, hmem⟩
        exact ⟨⟨p, hp⟩, by simpa [g, dgIntegrand, hp] using hmem, rfl⟩
      · rintro ⟨⟨p, hp⟩, hmem, rfl⟩
        exact ⟨hp, by simpa [g, dgIntegrand, hp] using hmem⟩
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe isOpen_transSet.measurableSet).measurableSet_image.mpr
      (hS.preimage hg)
  have h2 : MeasurableSet (transSetᶜ ∩ (fun p : GeodesicSpace × GeodesicSpace =>
      dgIntegrand χ p.1 p.2) ⁻¹' S) := by
    by_cases h0 : (0 : ℝ≥0∞) ∈ S
    · have : transSetᶜ ∩ (fun p : GeodesicSpace × GeodesicSpace =>
          dgIntegrand χ p.1 p.2) ⁻¹' S = transSetᶜ := by
        ext p; simp only [mem_inter_iff, mem_compl_iff, mem_preimage, and_iff_left_iff_imp]
        intro hn; show dgIntegrand χ p.1 p.2 ∈ S; unfold dgIntegrand; rwa [dif_neg hn]
      rw [this]; exact isOpen_transSet.measurableSet.compl
    · have : transSetᶜ ∩ (fun p : GeodesicSpace × GeodesicSpace =>
          dgIntegrand χ p.1 p.2) ⁻¹' S = ∅ := by
        ext p; refine ⟨fun ⟨hn, hm⟩ => h0 ?_, False.elim⟩
        have h0 : dgIntegrand χ p.1 p.2 = 0 := by unfold dgIntegrand; exact dif_neg hn
        change dgIntegrand χ p.1 p.2 ∈ S at hm; rwa [h0] at hm
      rw [this]; exact MeasurableSet.empty
  convert h1.union h2 using 1
  ext p; by_cases hp : p ∈ transSet <;> simp [hp]

private lemma dgIntegrand_eq_of_trans {χ : HypPlane → ℝ} {c₁ c₂ : GeodesicSpace} {z : HypPlane}
    (hz : IsTransverseAt c₁ c₂ z) :
    dgIntegrand χ c₁ c₂ = ENNReal.ofReal (χ z) := by
  have hp : (c₁, c₂) ∈ transSet := ⟨z, hz⟩
  unfold dgIntegrand; rw [dif_pos hp, isTransverseAt_unique (Classical.choose_spec hp) hz]

private lemma dgIntegrand_act (χ : HypPlane → ℝ) (A : SL2R) (c₁ c₂ : GeodesicSpace) :
    dgIntegrand χ (geodesicAct A c₁) (geodesicAct A c₂) =
      dgIntegrand (fun z => χ (mobiusAct A z)) c₁ c₂ := by
  by_cases hp : (c₁, c₂) ∈ transSet
  · obtain ⟨z, hz⟩ := hp
    rw [dgIntegrand_eq_of_trans hz,
      dgIntegrand_eq_of_trans ((isTransverseAt_act A c₁ c₂ z).mpr hz)]
  · have hp' : (geodesicAct A c₁, geodesicAct A c₂) ∉ transSet := by
      rintro ⟨w, hw⟩
      refine hp ⟨mobiusAct A⁻¹ w, (isTransverseAt_act A c₁ c₂ _).mp ?_⟩
      rwa [← mobiusAct_mul, mul_inv_cancel, mobiusAct_one]
    unfold dgIntegrand; rw [dif_neg hp', dif_neg hp]

private lemma bonahonIntersection_liouville_lintegral {Γ : Type u} [Group Γ] [Countable Γ]
    (h₀ : FuchsianMarking Γ) (h : MarkedHyperbolic h₀) (L_h : GeodesicCurrent h₀)
    (hL : L_h.1 = liouvilleCurrentMeasure h)
    {χ : HypPlane → ℝ} (hχ_cont : Continuous χ) (hχ_nn : ∀ z, 0 ≤ χ z)
    (hχ_sum : ∀ z : HypPlane, ∑' γ : Γ, χ (mobiusAct (h.marking.rho γ) z) = 1)
    (μ : GeodesicCurrent h₀) :
    bonahonIntersection h₀ L_h μ =
      (∫⁻ c₂ : GeodesicSpace,
        (∫⁻ c₁ : GeodesicSpace, dgIntegrand χ c₁ c₂ ∂liouvilleMeasure)
        ∂(Measure.map (geodesicHomeo h.phi) μ.1)).toReal := by
  have hexF : ∃ F : Set HypPlane, IsFundamentalDomain h₀ F := exists_fundamentalDomain h₀
  unfold bonahonIntersection
  rw [dif_pos hexF]
  congr 1
  set F := Classical.choose hexF
  have ⟨hF_meas, hF_uniq⟩ : IsFundamentalDomain h₀ F := Classical.choose_spec hexF
  let E : Set (GeodesicSpace × GeodesicSpace) := {p | ∃ z ∈ F, IsTransverseAt p.1 p.2 z}
  have hE_meas : MeasurableSet E := measurableSet_transIn F hF_meas
  let Ψ : GeodesicSpace ≃ₜ GeodesicSpace := geodesicHomeo h.phi
  let E' : Set (GeodesicSpace × GeodesicSpace) :=
    {q | (Ψ.symm q.1, Ψ.symm q.2) ∈ E}
  have hE'_meas : MeasurableSet E' :=
    hE_meas.preimage ((Ψ.symm.continuous.comp continuous_fst).prodMk
      (Ψ.symm.continuous.comp continuous_snd)).measurable
  let ν : Measure GeodesicSpace := Measure.map Ψ μ.1
  have hν_fin : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [Measure.map_apply Ψ.continuous.measurable hK.isClosed.measurableSet]
    have hpre : Ψ ⁻¹' K = Ψ.symm '' K := by
      ext c; exact ⟨fun h => ⟨Ψ c, h, Ψ.symm_apply_apply c⟩,
        fun ⟨d, hd, he⟩ => by change Ψ c ∈ K; rwa [← he, Ψ.apply_symm_apply]⟩
    rw [hpre]
    exact μ.2.1.lt_top_of_isCompact (hK.image Ψ.symm.continuous)⟩
  have hact_m : ∀ B : SL2R, Measurable (geodesicAct B) := fun B => by
    rw [geodesicAct_eq_homeo]; exact (geodesicHomeo (boundaryHomeo B)).continuous.measurable
  have hintertwine : ∀ γ : Γ,
      Ψ ∘ geodesicAct (h₀.rho γ) = geodesicAct (h.marking.rho γ) ∘ Ψ := fun γ => by
    ext c
    simp only [Function.comp_apply, geodesicAct_eq, Ψ, geodesicHomeo,
      geodesicMap]
    apply Subtype.ext
    change Sym2.map h.phi (Sym2.map (boundaryAct (h₀.rho γ)) c.1) =
      Sym2.map (boundaryAct (h.marking.rho γ)) (Sym2.map h.phi c.1)
    rw [Sym2.map_map, Sym2.map_map,
      show (h.phi ∘ boundaryAct (h₀.rho γ)) =
        (boundaryAct (h.marking.rho γ) ∘ h.phi) from funext (h.equivariant γ)]
  have hν_inv : ∀ γ : Γ, Measure.map (geodesicAct (h.marking.rho γ)) ν = ν := fun γ => by
    rw [Measure.map_map (hact_m _) Ψ.continuous.measurable, ← hintertwine γ,
      ← Measure.map_map Ψ.continuous.measurable (hact_m _), μ.2.2 γ]
  -- Step 1: Push `(L_h, μ)` on `E` forward along `Ψ × Ψ` to `(liouvilleMeasure, ν)` on `E'`
  have hstep1 : (∫⁻ c₁, μ.1 {c₂ | (c₁, c₂) ∈ E} ∂L_h.1) =
      ∫⁻ d₁, ν {d₂ | (d₁, d₂) ∈ E'} ∂liouvilleMeasure := by
    have hslice : ∀ d₁ : GeodesicSpace,
        μ.1 {c₂ | (Ψ.symm d₁, c₂) ∈ E} = ν {d₂ | (d₁, d₂) ∈ E'} := fun d₁ => by
      have hm : MeasurableSet {d₂ : GeodesicSpace | (d₁, d₂) ∈ E'} :=
        hE'_meas.preimage (continuous_const.prodMk continuous_id).measurable
      rw [Measure.map_apply Ψ.continuous.measurable hm]
      congr 1; ext c₂; simp [E', Ψ]
    have hL' : L_h.1 = Measure.map Ψ.symm liouvilleMeasure := hL
    have hm1 : Measurable fun c₁ : GeodesicSpace => μ.1 {c₂ | (c₁, c₂) ∈ E} := by
      have : SigmaFinite μ.1 := sigmaFinite_of_finiteOnCompacts μ.2.1
      have hfn : (fun c₁ : GeodesicSpace => μ.1 {c₂ | (c₁, c₂) ∈ E}) =
          fun c₁ => ∫⁻ c₂, E.indicator 1 (c₁, c₂) ∂μ.1 :=
        funext fun c₁ => (lintegral_indicator_one
          (hE_meas.preimage (continuous_const.prodMk continuous_id).measurable)).symm
      rw [hfn]; exact (measurable_one.indicator hE_meas).lintegral_prod_right'
    rw [hL', lintegral_map hm1 Ψ.symm.continuous.measurable]
    exact lintegral_congr hslice
  change (∫⁻ c₁, μ.1 {c₂ | (c₁, c₂) ∈ E} ∂L_h.1) = _
  rw [hstep1]
  -- Step 2: `E'` is a fundamental domain for the diagonal `h.marking`-action on `transSet`!
  have hE'_sub : E' ⊆ transSet := fun ⟨d₁, d₂⟩ ⟨z, _, hz⟩ =>
    (exists_isTransverseAt_geodesicHomeo h.phi (Ψ.symm d₁) (Ψ.symm d₂)).mpr ⟨z, hz⟩ |>.imp
      fun w hw => by simpa [Ψ, geodesicHomeo, geodesicMap, Sym2.map_map] using hw
  have hE'_fund : ∀ q ∈ transSet,
      ∃! γ : Γ, (geodesicAct (h.marking.rho γ) q.1, geodesicAct (h.marking.rho γ) q.2) ∈ E' := by
    rintro ⟨d₁, d₂⟩ hq
    have hq0 : (Ψ.symm d₁, Ψ.symm d₂) ∈ transSet :=
      (exists_isTransverseAt_geodesicHomeo h.phi.symm d₁ d₂).mpr hq
    obtain ⟨z₀, hz₀⟩ := hq0
    have hiff : ∀ γ : Γ,
        (geodesicAct (h.marking.rho γ) d₁, geodesicAct (h.marking.rho γ) d₂) ∈ E' ↔
          mobiusAct (h₀.rho γ) z₀ ∈ F := by
      intro γ
      have hsymm : ∀ d : GeodesicSpace,
          Ψ.symm (geodesicAct (h.marking.rho γ) d) = geodesicAct (h₀.rho γ) (Ψ.symm d) :=
        fun d => Ψ.injective (by
          simpa [Function.comp_apply] using (congr_fun (hintertwine γ) (Ψ.symm d)).symm)
      change (∃ z ∈ F, IsTransverseAt (Ψ.symm (geodesicAct (h.marking.rho γ) d₁))
        (Ψ.symm (geodesicAct (h.marking.rho γ) d₂)) z) ↔ _
      rw [hsymm d₁, hsymm d₂]
      have htγ : IsTransverseAt (geodesicAct (h₀.rho γ) (Ψ.symm d₁))
          (geodesicAct (h₀.rho γ) (Ψ.symm d₂)) (mobiusAct (h₀.rho γ) z₀) :=
        (isTransverseAt_act (h₀.rho γ) _ _ z₀).mpr hz₀
      exact ⟨fun ⟨z, hzF, hz⟩ => isTransverseAt_unique htγ hz ▸ hzF,
        fun hzF => ⟨_, hzF, htγ⟩⟩
    obtain ⟨γ₁, hγ₁, huniq⟩ := hF_uniq z₀
    exact ⟨γ₁, (hiff γ₁).mpr hγ₁, fun γ₂ h2 => huniq γ₂ ((hiff γ₂).mp h2)⟩
  -- Step 3: Insert `∑' γ, ofReal (χ (h(γ) z)) = 1`, swap with `∫⁻`, change variables by `γ`!
  have htsum_chi : ∀ q : GeodesicSpace × GeodesicSpace, q ∈ transSet →
      (∑' γ : Γ, dgIntegrand χ (geodesicAct (h.marking.rho γ) q.1)
        (geodesicAct (h.marking.rho γ) q.2)) = 1 := by
    rintro ⟨d₁, d₂⟩ ⟨z, hz⟩
    have hterm : ∀ γ : Γ, dgIntegrand χ (geodesicAct (h.marking.rho γ) d₁)
        (geodesicAct (h.marking.rho γ) d₂) =
        ENNReal.ofReal (χ (mobiusAct (h.marking.rho γ) z)) := fun γ => by
      rw [dgIntegrand_act, dgIntegrand_eq_of_trans hz]
    simp_rw [hterm]
    have hsm : Summable fun γ : Γ => χ (mobiusAct (h.marking.rho γ) z) := by
      by_contra hns
      have := tsum_eq_zero_of_not_summable hns
      linarith [hχ_sum z]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun γ => hχ_nn _) hsm, hχ_sum z, ENNReal.ofReal_one]
  have htsum_E' : ∀ q : GeodesicSpace × GeodesicSpace, q ∈ transSet →
      (∑' γ : Γ, E'.indicator (1 : GeodesicSpace × GeodesicSpace → ℝ≥0∞)
        (geodesicAct (h.marking.rho γ⁻¹) q.1, geodesicAct (h.marking.rho γ⁻¹) q.2)) = 1 := by
    intro q hq
    obtain ⟨γ₀, hγ₀, huniq⟩ := hE'_fund q hq
    rw [tsum_eq_single γ₀⁻¹]
    · rw [inv_inv, indicator_of_mem hγ₀, Pi.one_apply]
    · intro γ hγ
      refine indicator_of_notMem (f := (1 : GeodesicSpace × GeodesicSpace → ℝ≥0∞)) fun hm => hγ ?_
      have : γ⁻¹ = γ₀ := huniq γ⁻¹ hm; rw [← this, inv_inv]
  have hdg_m : Measurable fun p : GeodesicSpace × GeodesicSpace => dgIntegrand χ p.1 p.2 :=
    measurable_dgIntegrand hχ_cont
  have : SigmaFinite liouvilleMeasure :=
    sigmaFinite_of_finiteOnCompacts liouvilleMeasure_isFiniteMeasureOnCompacts
  have : SigmaFinite ν := sigmaFinite_of_finiteOnCompacts hν_fin
  calc (∫⁻ d₁, ν {d₂ | (d₁, d₂) ∈ E'} ∂liouvilleMeasure)
      = ∫⁻ d₁, ∫⁻ d₂, E'.indicator 1 (d₁, d₂) ∂ν ∂liouvilleMeasure :=
          lintegral_congr fun d₁ => (lintegral_indicator_one
            (hE'_meas.preimage (continuous_const.prodMk continuous_id).measurable)).symm
    _ = ∫⁻ d₁, ∫⁻ d₂, ∑' γ : Γ, E'.indicator 1 (d₁, d₂) *
          dgIntegrand χ (geodesicAct (h.marking.rho γ) d₁)
            (geodesicAct (h.marking.rho γ) d₂) ∂ν ∂liouvilleMeasure := by
          refine lintegral_congr fun d₁ => lintegral_congr fun d₂ => ?_
          by_cases hmem : (d₁, d₂) ∈ E'
          · rw [indicator_of_mem hmem, Pi.one_apply]
            simp_rw [one_mul]
            exact (htsum_chi (d₁, d₂) (hE'_sub hmem)).symm
          · rw [indicator_of_notMem hmem]; simp
    _ = ∑' γ : Γ, ∫⁻ d₁, ∫⁻ d₂, E'.indicator 1 (d₁, d₂) *
          dgIntegrand χ (geodesicAct (h.marking.rho γ) d₁)
            (geodesicAct (h.marking.rho γ) d₂) ∂ν ∂liouvilleMeasure := by
          have hm : ∀ γ : Γ, Measurable fun p : GeodesicSpace × GeodesicSpace =>
              E'.indicator 1 p * dgIntegrand χ (geodesicAct (h.marking.rho γ) p.1)
                (geodesicAct (h.marking.rho γ) p.2) := fun γ =>
            (measurable_one.indicator hE'_meas).mul
              (hdg_m.comp (((hact_m _).comp measurable_fst).prodMk
                ((hact_m _).comp measurable_snd)))
          have h1 : ∀ d₁, (∫⁻ d₂, ∑' γ : Γ, E'.indicator 1 (d₁, d₂) *
              dgIntegrand χ (geodesicAct (h.marking.rho γ) d₁)
                (geodesicAct (h.marking.rho γ) d₂) ∂ν) =
              ∑' γ : Γ, ∫⁻ d₂, E'.indicator 1 (d₁, d₂) *
                dgIntegrand χ (geodesicAct (h.marking.rho γ) d₁)
                  (geodesicAct (h.marking.rho γ) d₂) ∂ν := fun d₁ => by
            have hmd : ∀ γ : Γ, AEMeasurable (fun d₂ : GeodesicSpace =>
                E'.indicator 1 (d₁, d₂) * dgIntegrand χ (geodesicAct (h.marking.rho γ) d₁)
                  (geodesicAct (h.marking.rho γ) d₂)) ν :=
              fun γ => ((hm γ).comp (measurable_const.prodMk measurable_id)).aemeasurable
            exact lintegral_tsum hmd
          rw [lintegral_congr h1]
          exact lintegral_tsum fun γ =>
            (Measurable.lintegral_prod_right' (f := fun p : GeodesicSpace × GeodesicSpace =>
              E'.indicator 1 p * dgIntegrand χ (geodesicAct (h.marking.rho γ) p.1)
                (geodesicAct (h.marking.rho γ) p.2)) (hm γ)).aemeasurable
    _ = ∑' γ : Γ, ∫⁻ u₁, ∫⁻ u₂,
          E'.indicator 1 (geodesicAct (h.marking.rho γ⁻¹) u₁,
            geodesicAct (h.marking.rho γ⁻¹) u₂) * dgIntegrand χ u₁ u₂ ∂ν ∂liouvilleMeasure := by
          refine tsum_congr fun γ => ?_
          let Fγ : GeodesicSpace → GeodesicSpace → ℝ≥0∞ := fun u₁ u₂ =>
            E'.indicator 1 (geodesicAct (h.marking.rho γ⁻¹) u₁,
              geodesicAct (h.marking.rho γ⁻¹) u₂) * dgIntegrand χ u₁ u₂
          have hFγ : Measurable fun p : GeodesicSpace × GeodesicSpace => Fγ p.1 p.2 :=
            ((measurable_one.indicator hE'_meas).comp
              (((hact_m _).comp measurable_fst).prodMk
                ((hact_m _).comp measurable_snd))).mul hdg_m
          have hsub : ∀ u₁, ∫⁻ u₂, Fγ u₁ u₂ ∂ν =
              ∫⁻ d₂, Fγ u₁ (geodesicAct (h.marking.rho γ) d₂) ∂ν := fun u₁ => by
            conv_lhs => rw [← hν_inv γ]
            exact lintegral_map (hFγ.comp (measurable_const.prodMk measurable_id)) (hact_m _)
          have houter : ∫⁻ u₁, ∫⁻ u₂, Fγ u₁ u₂ ∂ν ∂liouvilleMeasure =
              ∫⁻ d₁, ∫⁻ u₂, Fγ (geodesicAct (h.marking.rho γ) d₁) u₂ ∂ν ∂liouvilleMeasure := by
            conv_lhs => rw [← liouvilleMeasure_map_geodesicAct (h.marking.rho γ)]
            exact lintegral_map hFγ.lintegral_prod_right' (hact_m _)
          rw [houter]
          refine lintegral_congr fun d₁ => ?_
          rw [hsub]
          refine lintegral_congr fun d₂ => ?_
          simp only [Fγ, marking_geodesic_inv]
    _ = ∫⁻ u₁, ∫⁻ u₂, dgIntegrand χ u₁ u₂ ∂ν ∂liouvilleMeasure := by
          have hm : ∀ γ : Γ, Measurable fun p : GeodesicSpace × GeodesicSpace =>
              E'.indicator 1 (geodesicAct (h.marking.rho γ⁻¹) p.1,
                geodesicAct (h.marking.rho γ⁻¹) p.2) * dgIntegrand χ p.1 p.2 := fun γ =>
            ((measurable_one.indicator hE'_meas).comp
              (((hact_m _).comp measurable_fst).prodMk
                ((hact_m _).comp measurable_snd))).mul hdg_m
          rw [← lintegral_tsum fun γ => (hm γ).lintegral_prod_right'.aemeasurable]
          refine lintegral_congr fun u₁ => ?_
          have hm_u : ∀ γ : Γ, AEMeasurable (fun u₂ : GeodesicSpace =>
              E'.indicator 1 (geodesicAct (h.marking.rho γ⁻¹) u₁,
                geodesicAct (h.marking.rho γ⁻¹) u₂) * dgIntegrand χ u₁ u₂) ν :=
            fun γ => ((hm γ).comp (measurable_const.prodMk measurable_id)).aemeasurable
          rw [← lintegral_tsum hm_u]
          refine lintegral_congr fun u₂ => ?_
          by_cases hp : (u₁, u₂) ∈ transSet
          · rw [ENNReal.tsum_mul_right, htsum_E' (u₁, u₂) hp, one_mul]
          · have h0 : dgIntegrand χ u₁ u₂ = 0 := by unfold dgIntegrand; exact dif_neg hp
            simp [h0]
    _ = ∫⁻ c₂, ∫⁻ c₁, dgIntegrand χ c₁ c₂ ∂liouvilleMeasure ∂ν :=
          lintegral_lintegral_swap hdg_m.aemeasurable

/-! ### Section 5: Exact 1D-FTC Crofton–Liouville identity -/

private lemma rational_ioi_lintegral (t : ℝ) :
    ∫⁻ y in Ioi (0 : ℝ),
      ENNReal.ofReal (2 * Real.exp (2 * t) * y / (y ^ 2 + Real.exp (2 * t)) ^ 2) ∂volume = 1 := by
  let a : ℝ := Real.exp (2 * t)
  have ha : 0 < a := Real.exp_pos (2 * t)
  let F : ℝ → ℝ := fun y => -a / (y ^ 2 + a)
  let f : ℝ → ℝ := fun y => 2 * a * y / (y ^ 2 + a) ^ 2
  have hderiv : ∀ y : ℝ, HasDerivAt F (f y) y := by
    intro y
    have hden : y ^ 2 + a ≠ 0 := by positivity
    have hd : HasDerivAt (fun u : ℝ => u ^ 2 + a) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).add_const a
    have hq := (hasDerivAt_const y (-a)).div hd hden
    have hfeq : f y = (0 * (y ^ 2 + a) - -a * (2 * y)) / (y ^ 2 + a) ^ 2 := by dsimp [f]; ring
    rwa [hfeq]
  have hf_nn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ f y := fun y (hy : 0 < y) => by
    simp only [f]; positivity
  have htend : Tendsto F atTop (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atTop]
    refine ⟨Real.sqrt (a / ε) + 1, fun y hy => ?_⟩
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
    have hsq : a / ε < y ^ 2 := by
      have : Real.sqrt (a / ε) < y := by linarith
      calc a / ε = (Real.sqrt (a / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < y ^ 2 := by nlinarith [Real.sqrt_nonneg (a / ε)]
    rw [dist_zero_right, Real.norm_eq_abs]
    have hpos : 0 < a / (y ^ 2 + a) := div_pos ha (by positivity)
    have hdenp : 0 < y ^ 2 + a := by positivity
    simp only [F, neg_div, abs_neg]
    rw [abs_of_pos hpos, div_lt_iff₀ hdenp]
    have : a < y ^ 2 * ε := (div_lt_iff₀ hε).mp hsq
    nlinarith
  have hval : ∫ y in Ioi (0 : ℝ), f y = 1 := by
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun y _ => hderiv y) hf_nn htend
    have hF0 : F 0 = -1 := by dsimp only [F]; rw [sq, mul_zero, zero_add, neg_div, div_self ha.ne']
    linarith
  have hint_f : IntegrableOn f (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
      (fun y _ => hderiv y) hf_nn htend
  have heq := ofReal_integral_eq_lintegral_ofReal hint_f
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hf_nn))
  change ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (f y) ∂volume = 1
  rw [← heq, hval, ENNReal.ofReal_one]

private lemma crofton_stdGeod {χ : HypPlane → ℝ} (hχ_cont : Continuous χ)
    (_hχ_nn : ∀ z, 0 ≤ χ z) :
    ∫⁻ c₁ : GeodesicSpace, dgIntegrand χ c₁ stdGeod ∂liouvilleMeasure =
      ∫⁻ t : ℝ, ENNReal.ofReal (χ (vertGeod t)) ∂volume := by
  rw [lintegral_liouvilleMeasure (f := fun c => dgIntegrand χ c stdGeod)
    ((measurable_dgIntegrand hχ_cont).comp (measurable_id.prodMk measurable_const))]
  let k : ℝ → ℝ≥0∞ := fun s =>
    if hs : 0 < s then ENNReal.ofReal (χ ⟨Complex.I * (Real.sqrt s : ℂ),
      by simpa using Real.sqrt_pos.mpr hs⟩)
    else 0
  have hterm : ∀ x y : ℝ,
      (if x < y then ENNReal.ofReal (((y - x) ^ 2)⁻¹) *
        dgIntegrand χ (pairToGeodesic (x, y)) stdGeod else 0) =
      if x < 0 ∧ 0 < y then
        ENNReal.ofReal (((y - x) ^ 2)⁻¹) * k (-x * y)
      else 0 := by
    intro x y
    by_cases hxy0 : x < 0 ∧ 0 < y
    · rcases hxy0 with ⟨hx0, hy0⟩
      have hxy : x < y := lt_trans hx0 hy0
      let z : HypPlane := ⟨Complex.I * (Real.sqrt (-x * y) : ℂ),
        by simpa using Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr hx0) hy0)⟩
      have htr : IsTransverseAt (pairToGeodesic (x, y)) stdGeod z :=
        (isTransverseAt_stdGeod_iff _ z).mpr ⟨x, y, hx0, hy0, rfl, rfl⟩
      have hsp : 0 < -x * y := mul_pos (neg_pos.mpr hx0) hy0
      rw [if_pos hxy, if_pos ⟨hx0, hy0⟩, dgIntegrand_eq_of_trans htr]
      dsimp only [k]; rw [dif_pos hsp]
    · rw [if_neg hxy0]
      by_cases hxy : x < y
      · rw [if_pos hxy]
        have hnt : (pairToGeodesic (x, y), stdGeod) ∉ transSet := by
          rintro ⟨z, hz⟩
          obtain ⟨x', y', hx', hy', heq, _⟩ := (isTransverseAt_stdGeod_iff _ z).mp hz
          have hs : s((x : BoundaryCircle), (y : BoundaryCircle)) =
              s((x' : BoundaryCircle), (y' : BoundaryCircle)) := by
            exact (pairToGeodesic_val hxy).symm.trans
              ((congr_arg Subtype.val heq).trans (pairToGeodesic_val (lt_trans hx' hy')))
          rw [Sym2.eq, Sym2.rel_iff'] at hs
          rcases hs with h | h
          · exact hxy0 ⟨OnePoint.coe_injective (Prod.mk.inj h).1 ▸ hx',
              OnePoint.coe_injective (Prod.mk.inj h).2 ▸ hy'⟩
          · linarith [OnePoint.coe_injective (Prod.mk.inj h).1,
              OnePoint.coe_injective (Prod.mk.inj h).2]
        simp [dgIntegrand, hnt]
      · rw [if_neg hxy]
  -- Substitute `x = -w` (`w > 0`), swap `(w, y)`, and substitute `w = exp(2t) / y`.

  have hk_m : Measurable k := by
    let gPos : Ioi (0 : ℝ) → ℝ≥0∞ := fun s =>
      ENNReal.ofReal (χ ⟨Complex.I * (Real.sqrt s.1 : ℂ),
        by simpa using Real.sqrt_pos.mpr s.2⟩)
    have hgPos : Continuous gPos :=
      ENNReal.continuous_ofReal.comp (hχ_cont.comp (Continuous.subtype_mk
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (Real.continuous_sqrt.comp continuous_subtype_val))) _))
    intro S hS
    have h1 : MeasurableSet (Ioi (0 : ℝ) ∩ k ⁻¹' S) := by
      have heq : Ioi (0 : ℝ) ∩ k ⁻¹' S = Subtype.val '' (gPos ⁻¹' S) := by
        ext s; constructor
        · rintro ⟨(hs : 0 < s), hm⟩
          refine ⟨⟨s, hs⟩, ?_, rfl⟩
          change k s ∈ S at hm; dsimp only [k] at hm; rwa [dif_pos hs] at hm
        · rintro ⟨⟨s, (hs : 0 < s)⟩, hm, rfl⟩
          refine ⟨hs, ?_⟩
          change k s ∈ S; dsimp only [k]; rwa [dif_pos hs]
      rw [heq]
      exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr
        (hS.preimage hgPos.measurable)
    have h2 : MeasurableSet ((Ioi (0 : ℝ))ᶜ ∩ k ⁻¹' S) := by
      by_cases h0 : (0 : ℝ≥0∞) ∈ S
      · have : (Ioi (0 : ℝ))ᶜ ∩ k ⁻¹' S = (Ioi (0 : ℝ))ᶜ := by
          ext s; simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, mem_preimage,
            and_iff_left_iff_imp]; intro hn; simp [k, hn, h0]
        rw [this]; exact measurableSet_Ioi.compl
      · have : (Ioi (0 : ℝ))ᶜ ∩ k ⁻¹' S = ∅ := by
          ext s; simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, mem_preimage,
            mem_empty_iff_false, iff_false, not_and]; intro hn; simp [k, hn, h0]
        rw [this]; exact MeasurableSet.empty
    convert h1.union h2 using 1
    ext s; by_cases hs : (s ∈ Ioi (0 : ℝ))
    · exact ⟨fun h => Or.inl ⟨hs, h⟩, fun h => h.elim And.right And.right⟩
    · exact ⟨fun h => Or.inr ⟨hs, h⟩, fun h => h.elim And.right And.right⟩
  have hrewrite : (∫⁻ x : ℝ, ∫⁻ y : ℝ,
      (if x < y then ENNReal.ofReal (((y - x) ^ 2)⁻¹) *
        dgIntegrand χ (pairToGeodesic (x, y)) stdGeod else 0) ∂volume ∂volume) =
      ∫⁻ w in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (((y + w) ^ 2)⁻¹) * k (w * y) ∂volume ∂volume := by
    simp_rw [hterm]
    rw [← lintegral_neg_eq_self]
    have h1 : ∀ w : ℝ,
        (∫⁻ y : ℝ, (if -w < 0 ∧ 0 < y then
            ENNReal.ofReal (((y - -w) ^ 2)⁻¹) * k (-(-w) * y)
          else 0) ∂volume) =
        (Ioi (0 : ℝ)).indicator (fun u =>
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (((y + u) ^ 2)⁻¹) * k (u * y) ∂volume) w := by
      intro w
      by_cases hw : 0 < w
      · have hnw : -w < 0 := neg_neg_of_pos hw
        have hw' : w ∈ Ioi (0 : ℝ) := hw
        rw [indicator_of_mem hw', ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun y => ?_
        by_cases hy : 0 < y
        · have hwy : 0 < w * y := mul_pos hw hy
          simp [hnw, hy, k, hwy, sub_neg_eq_add]
        · simp [hnw, hy]
      · have hnw : ¬ -w < 0 := by linarith
        simp [hw, hnw]
    simp_rw [h1]
    exact lintegral_indicator measurableSet_Ioi _
  rw [hrewrite]
  have hmeas2 : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (((p.2 + p.1) ^ 2)⁻¹) * k (p.1 * p.2) :=
    (((measurable_snd.add measurable_fst).pow_const 2).inv.ennreal_ofReal).mul
      (hk_m.comp (measurable_fst.mul measurable_snd))
  rw [lintegral_lintegral_swap hmeas2.aemeasurable]
  -- For each `y > 0`, substitute `t ↦ exp(2 t) / y : ℝ → Ioi 0`!
  have hsub_y : ∀ y ∈ Ioi (0 : ℝ),
      (∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (((y + w) ^ 2)⁻¹) * k (w * y) ∂volume) =
        ∫⁻ t : ℝ, ENNReal.ofReal (2 * Real.exp (2 * t) * y / (y ^ 2 + Real.exp (2 * t)) ^ 2) *
          ENNReal.ofReal (χ (vertGeod t)) ∂volume := by
    intro y (hy : 0 < y)
    let ψ : ℝ → ℝ := fun t => Real.exp (2 * t) / y
    have himg : ψ '' univ = Ioi (0 : ℝ) := by
      ext w; simp only [ψ, mem_image, mem_univ, true_and, mem_Ioi]
      refine ⟨fun ⟨t, ht⟩ => ht ▸ div_pos (Real.exp_pos _) hy, fun hw => ?_⟩
      refine ⟨Real.log (w * y) / 2, ?_⟩
      rw [show 2 * (Real.log (w * y) / 2) = Real.log (w * y) by ring,
        Real.exp_log (mul_pos hw hy), mul_div_cancel_right₀ w hy.ne']
    have hderiv : ∀ t ∈ (univ : Set ℝ),
        HasDerivWithinAt ψ (2 * Real.exp (2 * t) / y) univ t := fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have h2 : HasDerivAt ψ (Real.exp (2 * t) * 2 / y) t :=
        ((Real.hasDerivAt_exp (2 * t)).comp t h1).div_const y
      rw [show Real.exp (2 * t) * 2 / y = 2 * Real.exp (2 * t) / y by ring] at h2
      exact h2.hasDerivWithinAt
    have hinj : InjOn ψ univ := fun t₁ _ t₂ _ h => by
      have he : Real.exp (2 * t₁) = Real.exp (2 * t₂) :=
        (div_left_inj' hy.ne').mp h
      linarith [Real.exp_injective he]
    let g : ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (((y + w) ^ 2)⁻¹) * k (w * y)
    have hg : Measurable g :=
      (((measurable_const.add measurable_id).pow_const 2).inv.ennreal_ofReal).mul
        (hk_m.comp (measurable_id.mul measurable_const))
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj g,
      setLIntegral_univ]
    refine lintegral_congr fun t => ?_
    have hpos_d : 0 < 2 * Real.exp (2 * t) / y := by positivity
    rw [abs_of_pos hpos_d]
    simp only [g, ψ, ← mul_assoc]
    rw [← ENNReal.ofReal_mul hpos_d.le]
    have hwy : Real.exp (2 * t) / y * y = Real.exp (2 * t) := div_mul_cancel₀ _ hy.ne'
    have hsqrt : Real.sqrt (Real.exp (2 * t)) = Real.exp t := by
      rw [show 2 * t = t + t by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos t).le]
    have hk_eq : k (Real.exp (2 * t) / y * y) = ENNReal.ofReal (χ (vertGeod t)) := by
      rw [hwy]; simp only [k, Real.exp_pos (2 * t), ↓reduceDIte]
      congr 2; exact Subtype.ext (by simp [vertGeod, hsqrt])
    rw [hk_eq]
    congr 2
    have hden : y ^ 2 + Real.exp (2 * t) ≠ 0 := by positivity
    field_simp [hy.ne', hden]
  rw [setLIntegral_congr_fun measurableSet_Ioi hsub_y]
  have hmeas_ty : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (2 * Real.exp (2 * p.2) * p.1 / (p.1 ^ 2 + Real.exp (2 * p.2)) ^ 2) *
        ENNReal.ofReal (χ (vertGeod p.2)) := by
    have hv : Continuous vertGeod := Continuous.subtype_mk
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp)) _
    have h1 : Continuous fun p : ℝ × ℝ =>
        2 * Real.exp (2 * p.2) * p.1 / (p.1 ^ 2 + Real.exp (2 * p.2)) ^ 2 :=
      Continuous.div (by fun_prop) (by fun_prop) fun p => by positivity
    exact h1.measurable.ennreal_ofReal.mul
      ((hχ_cont.comp (hv.comp continuous_snd)).measurable.ennreal_ofReal)
  rw [lintegral_lintegral_swap hmeas_ty.aemeasurable]
  refine lintegral_congr fun t => ?_
  have hmf : Measurable fun x : ℝ =>
      ENNReal.ofReal (2 * Real.exp (2 * t) * x / (x ^ 2 + Real.exp (2 * t)) ^ 2) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity).measurable.ennreal_ofReal
  rw [lintegral_mul_const _ hmf, rational_ioi_lintegral t, one_mul]

/-! ### Section 6: The continuous compactly supported chord transform `ψ_χ ∈ C_c(G(ℍ²), ℝ)` -/

private noncomputable def diskMid (u v : ℂ) : ℂ :=
  (u + v) / ((2 + ‖v - u‖ : ℝ) : ℂ)

private noncomputable def diskTan (u v : ℂ) : ℂ :=
  (v - u) / (‖v - u‖ : ℂ)

private noncomputable def diskGeodRaw (u v : ℂ) (t : ℝ) : ℂ :=
  let s : ℂ := (Real.tanh (t / 2) : ℂ)
  (s * diskTan u v + diskMid u v) / (1 + star (diskMid u v) * (s * diskTan u v))

private lemma unitCircle_ortho {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (star (diskMid u v) * diskTan u v).re = 0 := by
  by_cases hne : v - u = 0
  · simp [diskTan, hne]
  · have hd1 : 0 < 2 + ‖v - u‖ := by positivity
    have hd2 : 0 < ‖v - u‖ := norm_pos_iff.mpr hne
    have hre : (star (u + v) * (v - u)).re = 0 := by
      have h1 : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu, one_pow]
      have h2 : Complex.normSq v = 1 := by rw [← Complex.sq_norm, hv, one_pow]
      simp only [Complex.normSq_apply] at h1 h2
      change ((starRingEnd ℂ) (u + v) * (v - u)).re = 0
      simp only [map_add, Complex.mul_re, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      linarith
    have heq : star (diskMid u v) * diskTan u v =
        (star (u + v) * (v - u)) * (((((2 + ‖v - u‖) * ‖v - u‖)⁻¹ : ℝ)) : ℂ) := by
      change (starRingEnd ℂ) ((u + v) / ((2 + ‖v - u‖ : ℝ) : ℂ)) * ((v - u) / (‖v - u‖ : ℂ)) =
        ((starRingEnd ℂ) (u + v) * (v - u)) * _
      rw [map_div₀, Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_mul]
      have hd1c : ((2 + ‖v - u‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd1.ne'
      have hd2c : (‖v - u‖ : ℂ) ≠ 0 := by exact_mod_cast hd2.ne'
      field_simp [hd1c, hd2c]
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      hre, zero_mul]

private lemma diskMid_norm_sq {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖diskMid u v‖ ^ 2 = (2 - ‖v - u‖) / (2 + ‖v - u‖) := by
  have hpar : ‖u + v‖ ^ 2 + ‖v - u‖ ^ 2 = 4 := by
    have h1 : Complex.normSq u = 1 := by rw [← Complex.sq_norm, hu, one_pow]
    have h2 : Complex.normSq v = 1 := by rw [← Complex.sq_norm, hv, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] at h1 h2 ⊢
    linarith
  have hle : ‖v - u‖ ≤ 2 := by
    calc ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
      _ = 2 := by rw [hu, hv]; norm_num
  have hd : 0 < 2 + ‖v - u‖ := by positivity
  simp only [diskMid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, div_pow]
  have hnum : ‖u + v‖ ^ 2 = (2 - ‖v - u‖) * (2 + ‖v - u‖) := by linarith
  rw [hnum]; field_simp [hd.ne']

private lemma diskGeodRaw_norm_sq {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    (t : ℝ) :
    ‖diskGeodRaw u v t‖ ^ 2 =
      ((Real.tanh (t / 2)) ^ 2 + ‖diskMid u v‖ ^ 2) /
        (1 + ‖diskMid u v‖ ^ 2 * (Real.tanh (t / 2)) ^ 2) ∧
      1 + star (diskMid u v) * ((Real.tanh (t / 2) : ℂ) * diskTan u v) ≠ 0 := by
  set m := diskMid u v
  set τ := diskTan u v
  set σ := Real.tanh (t / 2)
  have hτ : ‖τ‖ = 1 := by
    have hvne : v - u ≠ 0 := sub_ne_zero.mpr hne.symm
    simp [τ, diskTan, div_self (norm_ne_zero_iff.mpr hvne)]
  have horth : (star m * τ).re = 0 := unitCircle_ortho hu hv
  have hden_ns : Complex.normSq (1 + star m * ((σ : ℂ) * τ)) =
      1 + ‖m‖ ^ 2 * σ ^ 2 := by
    let w : ℂ := star m * τ
    have hw_re : w.re = 0 := horth
    have hw_ns : w.im ^ 2 = ‖m‖ ^ 2 := by
      have : Complex.normSq w = ‖m‖ ^ 2 := by
        rw [← Complex.sq_norm]; simp [w, hτ]
      simp only [Complex.normSq_apply, hw_re] at this; linarith
    have heq : 1 + star m * ((σ : ℂ) * τ) = 1 + (σ : ℂ) * w := by simp [w]; ring
    rw [heq]; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hw_re]
    nlinarith [hw_ns]
  have hden_pos : 0 < 1 + ‖m‖ ^ 2 * σ ^ 2 := by positivity
  have hden_ne : 1 + star m * ((σ : ℂ) * τ) ≠ 0 :=
    Complex.normSq_pos.mp (hden_ns.symm ▸ hden_pos)
  have hnum_ns : Complex.normSq ((σ : ℂ) * τ + m) = σ ^ 2 + ‖m‖ ^ 2 := by
    have h1 : Complex.normSq ((σ : ℂ) * τ) = σ ^ 2 := by
      rw [← Complex.sq_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, hτ, mul_one, sq_abs]
    have h2 : Complex.normSq m = ‖m‖ ^ 2 := (Complex.sq_norm m).symm
    have hcross : ((σ : ℂ) * τ).re * m.re + ((σ : ℂ) * τ).im * m.im = 0 := by
      have : (star m * τ).re = m.re * τ.re + m.im * τ.im := by simp
      have h0 : m.re * τ.re + m.im * τ.im = 0 := this.symm.trans horth
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      linear_combination σ * h0
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im] at h1 h2 ⊢
    nlinarith
  refine ⟨?_, hden_ne⟩
  rw [diskGeodRaw, Complex.sq_norm, map_div₀, hnum_ns, hden_ns]

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x)]
  have h : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have h2 : |Real.sinh x| ^ 2 < Real.cosh x ^ 2 := by rw [sq_abs]; linarith
  nlinarith [abs_nonneg (Real.sinh x), Real.cosh_pos x]

private lemma diskGeodRaw_norm_lt_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    (t : ℝ) :
    ‖diskGeodRaw u v t‖ < 1 := by
  have hm2 : ‖diskMid u v‖ ^ 2 < 1 := by
    rw [diskMid_norm_sq hu hv, div_lt_one (by positivity)]
    have : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    linarith
  have hs2 : (Real.tanh (t / 2)) ^ 2 < 1 := by
    have := abs_tanh_lt_one (t / 2)
    nlinarith [abs_nonneg (Real.tanh (t / 2)), sq_abs (Real.tanh (t / 2))]
  have hsq : ‖diskGeodRaw u v t‖ ^ 2 < 1 := by
    rw [(diskGeodRaw_norm_sq hu hv hne t).1, div_lt_one (by positivity)]
    nlinarith
  nlinarith [norm_nonneg (diskGeodRaw u v t)]

private lemma diskGeodRaw_swap (u v : ℂ) (t : ℝ) :
    diskGeodRaw v u t = diskGeodRaw u v (-t) := by
  have hm : diskMid v u = diskMid u v := by simp [diskMid, add_comm, norm_sub_rev]
  have hτ : diskTan v u = -diskTan u v := by
    simp only [diskTan, norm_sub_rev, ← neg_div]; congr 1; ring
  have hs : (Real.tanh (-t / 2) : ℂ) = -(Real.tanh (t / 2) : ℂ) := by
    rw [neg_div, Real.tanh_neg, Complex.ofReal_neg]
  simp only [diskGeodRaw, hm, hτ, hs, mul_neg, neg_mul]

/-- Closed-form identification of `cayleyDisk.symm (diskGeodRaw (C x) (C y) t)` for `x < y`. -/
private lemma cayley_diskGeod_finite (x y : ℝ) (hxy : x < y) (t : ℝ) :
    (cayleyDisk.symm ⟨diskGeodRaw (cayleyCircle (x : BoundaryCircle)).1
        (cayleyCircle (y : BoundaryCircle)).1 t,
      diskGeodRaw_norm_lt_one (cayleyCircle _).2 (cayleyCircle _).2
        (fun h => hxy.ne (OnePoint.coe_injective (cayleyCircle.injective (Subtype.ext h)))) t⟩).1 =
      (mobiusAct (pairMoveMat x y hxy)⁻¹
        (vertGeod (t + Real.log (Real.sqrt ((1 + x ^ 2) / (1 + y ^ 2)))))).1 := by
  let rx : ℝ := Real.sqrt (1 + x ^ 2)
  let ry : ℝ := Real.sqrt (1 + y ^ 2)
  have hrx : 0 < rx := Real.sqrt_pos.mpr (by positivity)
  have hry : 0 < ry := Real.sqrt_pos.mpr (by positivity)
  have hrx2 : rx ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hry2 : ry ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hxI : (x : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have hyI : (y : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have hyx : 0 < y - x := sub_pos.mpr hxy
  set u : ℂ := (cayleyCircle (x : BoundaryCircle)).1
  set v : ℂ := (cayleyCircle (y : BoundaryCircle)).1
  have hvu : v - u = (2 * Complex.I * ((y : ℂ) - (x : ℂ))) /
      (((x : ℂ) + Complex.I) * ((y : ℂ) + Complex.I)) := by
    change ((y : ℂ) - Complex.I) / ((y : ℂ) + Complex.I) -
      ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) = _
    field_simp [hxI, hyI]; ring
  have hvu_norm : ‖v - u‖ = 2 * (y - x) / (rx * ry) := by
    have hsq := real_cayley_dist_sq x y
    rw [norm_sub_rev] at hsq
    have h2 : (2 * (y - x) / (rx * ry)) ^ 2 = 4 * (y - x) ^ 2 / ((1 + x ^ 2) * (1 + y ^ 2)) := by
      rw [div_pow, mul_pow, mul_pow, hrx2, hry2]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans h2.symm)
  have hτ : diskTan u v = (Complex.I * (rx : ℂ) * (ry : ℂ)) /
      (((x : ℂ) + Complex.I) * ((y : ℂ) + Complex.I)) := by
    unfold diskTan; rw [hvu_norm, hvu]
    have hyx_c : (y : ℂ) - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxy.ne')
    have hrx_c : (rx : ℂ) ≠ 0 := by exact_mod_cast hrx.ne'
    have hry_c : (ry : ℂ) ≠ 0 := by exact_mod_cast hry.ne'
    push_cast; field_simp [hxI, hyI, hyx_c, hrx_c, hry_c]
  have hd_pos : 0 < rx * ry + (y - x) := by positivity
  have hd_c : ((rx : ℂ) * (ry : ℂ) + ((y : ℂ) - (x : ℂ))) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hm : diskMid u v = ((((x * y + 1) * rx * ry : ℝ) : ℂ)) /
      (((rx : ℂ) * (ry : ℂ) + ((y : ℂ) - (x : ℂ))) *
        ((x : ℂ) + Complex.I) * ((y : ℂ) + Complex.I)) := by
    have huv : u + v = (2 * ((x : ℂ) * (y : ℂ) + 1)) /
        (((x : ℂ) + Complex.I) * ((y : ℂ) + Complex.I)) := by
      change ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) +
        ((y : ℂ) - Complex.I) / ((y : ℂ) + Complex.I) = _
      field_simp [hxI, hyI]; ring_nf; simp [Complex.I_sq]; ring
    rw [diskMid, huv, hvu_norm]
    have hrx_c : (rx : ℂ) ≠ 0 := by exact_mod_cast hrx.ne'
    have hry_c : (ry : ℂ) ≠ 0 := by exact_mod_cast hry.ne'
    push_cast; field_simp [hxI, hyI, hrx_c, hry_c, hd_c]
  have hmτ : star (diskMid u v) * diskTan u v =
      (Complex.I * ((x * y + 1 : ℝ) : ℂ)) /
        ((rx : ℂ) * (ry : ℂ) + ((y : ℂ) - (x : ℂ))) := by
    have hcx : ((x : ℂ) - Complex.I) * ((x : ℂ) + Complex.I) = (rx : ℂ) ^ 2 := by
      have : (rx : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by exact_mod_cast hrx2
      rw [this]; apply Complex.ext <;> simp [sq, add_comm]
    have hcy : ((y : ℂ) - Complex.I) * ((y : ℂ) + Complex.I) = (ry : ℂ) ^ 2 := by
      have : (ry : ℂ) ^ 2 = 1 + (y : ℂ) ^ 2 := by exact_mod_cast hry2
      rw [this]; apply Complex.ext <;> simp [sq, add_comm]
    have hcx_ne : (x : ℂ) - Complex.I ≠ 0 := by
      intro h0; have := congr_arg Complex.im h0; simp at this
    have hcy_ne : (y : ℂ) - Complex.I ≠ 0 := by
      intro h0; have := congr_arg Complex.im h0; simp at this
    have hsm : star (diskMid u v) = (((x * y + 1) * rx * ry : ℝ) : ℂ) /
        (((rx : ℂ) * (ry : ℂ) + ((y : ℂ) - (x : ℂ))) *
          ((x : ℂ) - Complex.I) * ((y : ℂ) - Complex.I)) := by
      rw [hm, star_div₀, star_mul, star_mul]
      simp [Complex.conj_ofReal, sub_eq_add_neg]; ring
    rw [hsm, hτ]
    field_simp [hxI, hyI, hcx_ne, hcy_ne, hd_c]
    push_cast
    have hrxc : (rx : ℂ) ^ 2 = ((x : ℂ) - Complex.I) * ((x : ℂ) + Complex.I) := hcx.symm
    have hryc : (ry : ℂ) ^ 2 = ((y : ℂ) - Complex.I) * ((y : ℂ) + Complex.I) := hcy.symm
    calc ((x : ℂ) * y + 1) * rx * ry * rx * ry
        = ((x : ℂ) * y + 1) * (rx : ℂ) ^ 2 * (ry : ℂ) ^ 2 := by ring
      _ = _ := by rw [hrxc, hryc]; ring
  -- Evaluate RHS
  have hrhs : (mobiusAct (pairMoveMat x y hxy)⁻¹
      (vertGeod (t + Real.log (rx / ry)))).1 =
      ((y : ℂ) * Complex.I * (rx : ℂ) * (Real.exp t : ℂ) + (x : ℂ) * (ry : ℂ)) /
        (Complex.I * (rx : ℂ) * (Real.exp t : ℂ) + (ry : ℂ)) := by
    rw [mobiusAct_coe]
    have hinv : (pairMoveMat x y hxy)⁻¹.1 =
        let r := (Real.sqrt (y - x))⁻¹
        !![y * r, x * r; r, r] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pairMoveMat]
    have hexp : Real.exp (t + Real.log (rx / ry)) = Real.exp t * (rx / ry) := by
      rw [Real.exp_add, Real.exp_log (div_pos hrx hry)]
    have hr_ne : ((Real.sqrt (y - x))⁻¹ : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr hyx).ne'
    have hry_c : (ry : ℂ) ≠ 0 := by exact_mod_cast hry.ne'
    have hden1 : Complex.I * (rx : ℂ) * (Real.exp t : ℂ) + (ry : ℂ) ≠ 0 := by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    have hden2 : ((Real.sqrt (y - x))⁻¹ : ℂ) *
        (Complex.I * ((Real.exp t * (rx / ry) : ℝ) : ℂ)) +
        ((Real.sqrt (y - x))⁻¹ : ℂ) ≠ 0 := by
      intro h0; have := congr_arg Complex.re h0; simp at this
      exact (Real.sqrt_pos.mpr hyx).ne' this
    unfold mobiusComplex vertGeod
    simp only [hinv, hexp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hsq_ne : (Real.sqrt (y - x) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hyx).ne'
    push_cast; field_simp [hr_ne, hsq_ne, hry_c, hden1, hden2]
  have hlog : Real.sqrt ((1 + x ^ 2) / (1 + y ^ 2)) = rx / ry :=
    Real.sqrt_div (by positivity) _
  rw [hlog, hrhs]
  -- Evaluate LHS and verify algebraic equality by `ring`!
  set w := diskGeodRaw u v t
  have hw_lt : ‖w‖ < 1 := diskGeodRaw_norm_lt_one (cayleyCircle _).2 (cayleyCircle _).2
    (fun h => hxy.ne (OnePoint.coe_injective (cayleyCircle.injective (Subtype.ext h)))) t
  have h1w : (1 : ℂ) - w ≠ 0 := one_sub_ne_zero_of_disk ⟨w, hw_lt⟩
  change Complex.I * (1 + w) / (1 - w) = _
  have htanh : (Real.tanh (t / 2) : ℂ) = ((Real.exp t : ℂ) - 1) / ((Real.exp t : ℂ) + 1) := by
    have he1 : Real.exp t + 1 ≠ 0 := by positivity
    have hreal : Real.tanh (t / 2) = (Real.exp t - 1) / (Real.exp t + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
      have he2 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
        rw [← Real.exp_add]; ring_nf
      rw [Real.exp_neg]; field_simp [hpos, he1]; nlinarith [he2]
    rw [hreal]; push_cast; rfl
  have hw_eq : w = (((Real.tanh (t / 2) : ℂ) * diskTan u v + diskMid u v) /
      (1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u v) * diskTan u v))) := by
    simp only [w, diskGeodRaw]; ring_nf
  have hden_w : 1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u v) * diskTan u v) ≠ 0 := by
    convert (diskGeodRaw_norm_sq (cayleyCircle _).2 (cayleyCircle _).2
      (fun h => hxy.ne (OnePoint.coe_injective (cayleyCircle.injective (Subtype.ext h)))) t).2
      using 1
    ring
  have hden_r : Complex.I * (rx : ℂ) * (Real.exp t : ℂ) + (ry : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this; linarith
  have hep1 : (Real.exp t : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by positivity : Real.exp t + 1 ≠ 0)
  rw [div_eq_div_iff h1w hden_r]
  have h1pw : (1 + w) * (1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u v) * diskTan u v)) =
      1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u v) * diskTan u v) +
        ((Real.tanh (t / 2) : ℂ) * diskTan u v + diskMid u v) := by
    rw [hw_eq, add_mul, one_mul, div_mul_cancel₀ _ hden_w]
  have h1mw : (1 - w) * (1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u v) * diskTan u v)) =
      1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u v) * diskTan u v) -
        ((Real.tanh (t / 2) : ℂ) * diskTan u v + diskMid u v) := by
    rw [hw_eq, sub_mul, one_mul, div_mul_cancel₀ _ hden_w]
  apply mul_right_cancel₀ hden_w
  calc Complex.I * (1 + w) * (Complex.I * rx * Real.exp t + ry) *
          (1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u v) * diskTan u v))
      = Complex.I * ((1 + w) *
          (1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u v) * diskTan u v))) *
          (Complex.I * rx * Real.exp t + ry) := by ring
    _ = ((y : ℂ) * Complex.I * rx * Real.exp t + x * ry) *
          ((1 - w) *
            (1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u v) * diskTan u v))) := by
        rw [h1pw, h1mw, hmτ, hm, hτ, htanh]
        have hrx2c : (rx : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by exact_mod_cast hrx2
        have hry2c : (ry : ℂ) ^ 2 = 1 + (y : ℂ) ^ 2 := by exact_mod_cast hry2
        have hrx3c : (rx : ℂ) ^ 3 = rx * (1 + (x : ℂ) ^ 2) := by rw [pow_succ', hrx2c]
        have hry3c : (ry : ℂ) ^ 3 = ry * (1 + (y : ℂ) ^ 2) := by rw [pow_succ', hry2c]
        have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
        have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ', hI2]; ring
        have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by simp
        have hI5 : (Complex.I : ℂ) ^ 5 = Complex.I := by rw [pow_succ', hI4, mul_one]
        field_simp [hd_c, hxI, hyI, hep1]
        push_cast
        ring_nf
        simp only [hrx2c, hry2c, hrx3c, hry3c, hI2, hI3, hI4, hI5]
        ring
    _ = _ := by ring

private lemma cayley_diskGeod_infty (x : ℝ) (t : ℝ) :
    (cayleyDisk.symm ⟨diskGeodRaw (cayleyCircle (x : BoundaryCircle)).1 1 t,
      diskGeodRaw_norm_lt_one (cayleyCircle _).2 norm_one
        (fun h => OnePoint.coe_ne_infty (x := x)
          (cayleyCircle.injective (Subtype.ext (h : _ = (cayleyCircle none).1)))) t⟩).1 =
      (mobiusAct (transMat (-x))⁻¹
        (vertGeod (t + Real.log (Real.sqrt (1 + x ^ 2))))).1 := by
  let rx : ℝ := Real.sqrt (1 + x ^ 2)
  have hrx : 0 < rx := Real.sqrt_pos.mpr (by positivity)
  have hrx2 : rx ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hrx2c : (rx : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by exact_mod_cast hrx2
  have hxI : (x : ℂ) + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  set u : ℂ := (cayleyCircle (x : BoundaryCircle)).1
  have hvu : (1 : ℂ) - u = (2 * Complex.I) / ((x : ℂ) + Complex.I) := by
    change 1 - ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) = _
    field_simp [hxI]; ring
  have hvu_norm : ‖(1 : ℂ) - u‖ = 2 / rx := by
    rw [hvu, norm_div]
    have h1 : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
    have h2 : ‖(x : ℂ) + Complex.I‖ = rx := by
      have : ‖(x : ℂ) + Complex.I‖ ^ 2 = rx ^ 2 := by
        rw [hrx2, Complex.sq_norm]; simp [Complex.normSq_apply]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) hrx.le).mp this
    rw [h1, h2]
  have hrx_c : (rx : ℂ) ≠ 0 := by exact_mod_cast hrx.ne'
  have hd_c : (rx : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : rx + 1 ≠ 0)
  have hτ : diskTan u 1 = (Complex.I * (rx : ℂ)) / ((x : ℂ) + Complex.I) := by
    unfold diskTan; rw [hvu_norm, hvu]; push_cast; field_simp [hxI, hrx_c]
  have hm : diskMid u 1 = ((x : ℂ) * (rx : ℂ)) / (((rx : ℂ) + 1) * ((x : ℂ) + Complex.I)) := by
    have hu1 : u + 1 = (2 * (x : ℂ)) / ((x : ℂ) + Complex.I) := by
      change ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) + 1 = _
      field_simp [hxI]; ring
    rw [diskMid, hu1, hvu_norm]; push_cast; field_simp [hxI, hrx_c, hd_c]
  have hmτ : star (diskMid u 1) * diskTan u 1 = (Complex.I * (x : ℂ)) / ((rx : ℂ) + 1) := by
    have hcx : ((x : ℂ) - Complex.I) * ((x : ℂ) + Complex.I) = (rx : ℂ) ^ 2 := by
      rw [hrx2c]; apply Complex.ext <;> simp [sq, add_comm]
    have hcx_ne : (x : ℂ) - Complex.I ≠ 0 := by
      intro h0; have := congr_arg Complex.im h0; simp at this
    have hsm : star (diskMid u 1) = ((x : ℂ) * (rx : ℂ)) /
        (((rx : ℂ) + 1) * ((x : ℂ) - Complex.I)) := by
      rw [hm, star_div₀, star_mul]
      simp [Complex.conj_ofReal, sub_eq_add_neg]; ring
    rw [hsm, hτ]
    field_simp [hxI, hcx_ne, hd_c]
    rw [← hcx]; ring
  have hrhs : (mobiusAct (transMat (-x))⁻¹ (vertGeod (t + Real.log rx))).1 =
      (x : ℂ) + Complex.I * (rx : ℂ) * (Real.exp t : ℂ) := by
    have hinv : (transMat (-x))⁻¹ = transMat x := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp [transMat]
    rw [hinv, mobiusAct_coe]
    have hexp : Real.exp (t + Real.log rx) = Real.exp t * rx := by
      rw [Real.exp_add, Real.exp_log hrx]
    unfold mobiusComplex
    change ((1 : ℂ) * (Complex.I * (Real.exp (t + Real.log rx) : ℂ)) + (x : ℂ)) /
      ((0 : ℂ) * (Complex.I * (Real.exp (t + Real.log rx) : ℂ)) + (1 : ℂ)) = _
    rw [hexp]; push_cast; ring
  rw [hrhs]
  set w := diskGeodRaw u 1 t
  have hw_lt : ‖w‖ < 1 := diskGeodRaw_norm_lt_one (cayleyCircle _).2 norm_one
    (fun h => OnePoint.coe_ne_infty (x := x)
      (cayleyCircle.injective (Subtype.ext (h : _ = (cayleyCircle none).1)))) t
  have h1w : (1 : ℂ) - w ≠ 0 := one_sub_ne_zero_of_disk ⟨w, hw_lt⟩
  change Complex.I * (1 + w) / (1 - w) = _
  rw [div_eq_iff h1w]
  have htanh : (Real.tanh (t / 2) : ℂ) = ((Real.exp t : ℂ) - 1) / ((Real.exp t : ℂ) + 1) := by
    have he1 : Real.exp t + 1 ≠ 0 := by positivity
    have hreal : Real.tanh (t / 2) = (Real.exp t - 1) / (Real.exp t + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : Real.exp (t / 2) ≠ 0 := (Real.exp_pos _).ne'
      have he2 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
        rw [← Real.exp_add]; ring_nf
      rw [Real.exp_neg]; field_simp [hpos, he1]; nlinarith [he2]
    rw [hreal]; push_cast; rfl
  have hep1 : (Real.exp t : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by positivity : Real.exp t + 1 ≠ 0)
  have hden_w : 1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u 1) * diskTan u 1) ≠ 0 := by
    convert (diskGeodRaw_norm_sq (cayleyCircle _).2 norm_one
      (fun h => OnePoint.coe_ne_infty (x := x)
      (cayleyCircle.injective (Subtype.ext (h : _ = (cayleyCircle none).1)))) t).2 using 1
    ring
  have hw_eq : w = ((Real.tanh (t / 2) : ℂ) * diskTan u 1 + diskMid u 1) /
      (1 + (Real.tanh (t / 2) : ℂ) * (star (diskMid u 1) * diskTan u 1)) := by
    simp only [w, diskGeodRaw]; ring_nf
  rw [hw_eq, one_add_div hden_w, one_sub_div hden_w, mul_div_assoc', mul_div_assoc',
    div_eq_div_iff hden_w hden_w]
  rw [hmτ, hm, hτ, htanh]; field_simp [hd_c, hxI, hep1]
  have hrx3 : rx ^ 3 = rx * (1 + x ^ 2) := by rw [pow_succ', hrx2]
  have hrx4 : rx ^ 4 = (1 + x ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hrx2]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ', hI2]; ring
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by simp
  have hrx2' : (rx : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := hrx2c
  have hrx3' : (rx : ℂ) ^ 3 = rx * (1 + (x : ℂ) ^ 2) := by exact_mod_cast hrx3
  have hrx4' : (rx : ℂ) ^ 4 = (1 + (x : ℂ) ^ 2) ^ 2 := by exact_mod_cast hrx4
  ring_nf
  simp only [hrx2', hrx3', hrx4', hI2, hI3, hI4]
  ring

private noncomputable def croftonEvalLine (χ : HypPlane → ℝ)
    (p : {p : BoundaryCircle × BoundaryCircle // p.1 ≠ p.2}) (t : ℝ) : ℝ :=
  χ (cayleyDisk.symm ⟨diskGeodRaw (cayleyCircle p.1.1).1 (cayleyCircle p.1.2).1 t,
    diskGeodRaw_norm_lt_one (cayleyCircle _).2 (cayleyCircle _).2
      (fun h => p.2 (cayleyCircle.injective (Subtype.ext h))) t⟩)

open scoped Classical in
private noncomputable def croftonPairFn (χ : HypPlane → ℝ) (T₀ : ℝ)
    (p : BoundaryCircle × BoundaryCircle) : ℝ :=
  if hp : p.1 ≠ p.2 then ∫ t in (-T₀)..T₀, croftonEvalLine χ ⟨p, hp⟩ t else 0

private lemma crofton_whole_lintegral {g : ℝ → ℝ} {T₀ : ℝ}
    (hgc : Continuous g) (hgnn : ∀ t, 0 ≤ g t) (hT₀ : 0 < T₀)
    (hvan : ∀ t, T₀ < |t| → g t = 0) :
    (∫⁻ t : ℝ, ENNReal.ofReal (g t) ∂volume) = ENNReal.ofReal (∫ t in (-T₀)..T₀, g t) := by
  have hcs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_Icc (a := -T₀) (b := T₀)) fun t ht =>
      hvan t (by by_contra hle; exact ht (abs_le.mp (not_lt.mp hle)))
  have hint : Integrable g volume := hgc.integrable_of_hasCompactSupport hcs
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hgnn)]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith : -T₀ ≤ T₀),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hae : ({-T₀}ᶜ : Set ℝ) ∈ ae volume := by simp [mem_ae_iff]
  refine Filter.eventually_of_mem hae fun t (ht : t ≠ -T₀) => ?_
  by_cases hmem : t ∈ Ioc (-T₀) T₀
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem]
    refine hvan t ?_
    rcases not_and_or.mp hmem with h1 | h2
    · have hlt : t < -T₀ := lt_of_le_of_ne (not_lt.mp h1) ht
      rw [abs_of_neg (by linarith)]; linarith
    · have hgt : T₀ < t := not_le.mp h2
      rw [abs_of_pos (lt_trans hT₀ hgt)]; exact hgt

private lemma croftonEvalLine_continuous {χ : HypPlane → ℝ} (hχ_cont : Continuous χ) :
    Continuous (Function.uncurry (croftonEvalLine χ)) := by
  let U := {p : BoundaryCircle × BoundaryCircle // p.1 ≠ p.2}
  have hu : Continuous fun q : U × ℝ => (cayleyCircle q.1.1.1).1 :=
    continuous_subtype_val.comp (cayleyCircle.continuous.comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
  have hv : Continuous fun q : U × ℝ => (cayleyCircle q.1.1.2).1 :=
    continuous_subtype_val.comp (cayleyCircle.continuous.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
  have hvne : ∀ q : U × ℝ, ‖(cayleyCircle q.1.1.2).1 - (cayleyCircle q.1.1.1).1‖ ≠ 0 :=
    fun q => norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h =>
      q.1.2 (cayleyCircle.injective (Subtype.ext h.symm)))
  have hm : Continuous fun q : U × ℝ =>
      diskMid (cayleyCircle q.1.1.1).1 (cayleyCircle q.1.1.2).1 :=
    (hu.add hv).div
      (Complex.continuous_ofReal.comp (continuous_const.add (hv.sub hu).norm))
      fun q => Complex.ofReal_ne_zero.mpr (by positivity)
  have hτ : Continuous fun q : U × ℝ =>
      diskTan (cayleyCircle q.1.1.1).1 (cayleyCircle q.1.1.2).1 :=
    (hv.sub hu).div (Complex.continuous_ofReal.comp (hv.sub hu).norm)
      fun q => Complex.ofReal_ne_zero.mpr (hvne q)
  have htc : Continuous Real.tanh := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'
  have hs : Continuous fun q : U × ℝ => (Real.tanh (q.2 / 2) : ℂ) :=
    Complex.continuous_ofReal.comp (htc.comp (continuous_snd.div_const 2))
  have hraw : Continuous fun q : U × ℝ =>
      diskGeodRaw (cayleyCircle q.1.1.1).1 (cayleyCircle q.1.1.2).1 q.2 :=
    ((hs.mul hτ).add hm).div
      (continuous_const.add ((continuous_star.comp hm).mul (hs.mul hτ)))
      fun q => (diskGeodRaw_norm_sq (cayleyCircle _).2 (cayleyCircle _).2
        (fun h => q.1.2 (cayleyCircle.injective (Subtype.ext h))) q.2).2
  exact hχ_cont.comp (cayleyDisk.symm.continuous.comp (hraw.subtype_mk _))

private lemma croftonPairFn_symm (χ : HypPlane → ℝ) (T₀ : ℝ) (ξ η : BoundaryCircle) :
    croftonPairFn χ T₀ (ξ, η) = croftonPairFn χ T₀ (η, ξ) := by
  by_cases h : ξ ≠ η
  · have h' : η ≠ ξ := h.symm
    unfold croftonPairFn; rw [dif_pos h, dif_pos h']
    have hswap : ∀ t : ℝ,
        croftonEvalLine χ ⟨(η, ξ), h'⟩ t = croftonEvalLine χ ⟨(ξ, η), h⟩ (-t) := fun t => by
      simp only [croftonEvalLine]
      congr 2; exact Subtype.ext (diskGeodRaw_swap _ _ t)
    simp_rw [hswap]
    have hcn := intervalIntegral.integral_comp_neg
      (fun t => croftonEvalLine χ ⟨(ξ, η), h⟩ t) (a := -T₀) (b := T₀)
    rw [neg_neg] at hcn
    exact hcn.symm
  · have h' : ¬ η ≠ ξ := fun he => h he.symm
    unfold croftonPairFn; rw [dif_neg h, dif_neg h']

private noncomputable def croftonPsiFn (χ : HypPlane → ℝ) (T₀ : ℝ) (c : GeodesicSpace) : ℝ :=
  Sym2.lift ⟨fun ξ η => croftonPairFn χ T₀ (ξ, η), croftonPairFn_symm χ T₀⟩ c.1

private lemma croftonPsiFn_continuous {χ : HypPlane → ℝ} (hχ_cont : Continuous χ) (T₀ : ℝ) :
    Continuous (croftonPsiFn χ T₀) := by
  have hcont_U : Continuous fun p : {p : BoundaryCircle × BoundaryCircle // p.1 ≠ p.2} =>
      ∫ t in (-T₀)..T₀, croftonEvalLine χ p t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := croftonEvalLine χ) (croftonEvalLine_continuous hχ_cont) (-T₀) T₀
  have hopen_U : IsOpen {p : BoundaryCircle × BoundaryCircle | p.1 ≠ p.2} := by
    have : T2Space BoundaryCircle := cayleyCircle.symm.t2Space
    exact isOpen_ne_fun continuous_fst continuous_snd
  have hopen_mk : IsOpenMap (sym2Pair : BoundaryCircle × BoundaryCircle →
      Sym2 BoundaryCircle) := by
    intro W hW
    rw [← (isQuotientMap_sym2Pair (α := BoundaryCircle)).isOpen_preimage]
    have hpre : sym2Pair ⁻¹' (sym2Pair '' W) = W ∪ Prod.swap ⁻¹' W := by
      ext ⟨a, b⟩
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, y⟩, h, hr⟩
        rcases Sym2.eq_iff.mp (hr : s(x, y) = s(a, b)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨(a, b), h, rfl⟩
        · exact ⟨(b, a), h, Sym2.eq_swap⟩
    rw [hpre]; exact hW.union (hW.preimage continuous_swap)
  rw [continuous_def]
  intro V hV
  let W : Set (BoundaryCircle × BoundaryCircle) :=
    Subtype.val '' ((fun p : {p : BoundaryCircle × BoundaryCircle // p.1 ≠ p.2} =>
      ∫ t in (-T₀)..T₀, croftonEvalLine χ p t) ⁻¹' V)
  have hW_open : IsOpen W := hopen_U.isOpenMap_subtype_val _ (hV.preimage hcont_U)
  have heq : croftonPsiFn χ T₀ ⁻¹' V = Subtype.val ⁻¹' (sym2Pair '' W) := by
    ext ⟨q, hq⟩; induction q using Sym2.ind with
    | _ ξ η =>
      have hne : ξ ≠ η := fun h => hq (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      have hpf : croftonPairFn χ T₀ (ξ, η) =
          ∫ t in (-T₀)..T₀, croftonEvalLine χ ⟨(ξ, η), hne⟩ t := by
        unfold croftonPairFn; exact dif_pos hne
      refine ⟨fun h => ⟨(ξ, η), ⟨⟨(ξ, η), hne⟩, ?_, rfl⟩, rfl⟩, ?_⟩
      · change croftonPairFn χ T₀ (ξ, η) ∈ V at h; rwa [hpf] at h
      · rintro ⟨⟨ξ', η'⟩, ⟨⟨⟨a, b⟩, hab⟩, hmem, heq1⟩, heq2⟩
        rcases Prod.mk.inj heq1 with ⟨rfl, rfl⟩
        change Sym2.lift ⟨fun x y => croftonPairFn χ T₀ (x, y),
          croftonPairFn_symm χ T₀⟩ s(ξ, η) ∈ V
        have heq2' : s(a, b) = s(ξ, η) := heq2
        rw [← heq2']; change croftonPairFn χ T₀ (a, b) ∈ V
        unfold croftonPairFn; rw [dif_pos hab]; exact hmem
  rw [heq]
  exact (hopen_mk W hW_open).preimage continuous_subtype_val

private lemma croftonPsiFn_hasCompactSupport {χ : HypPlane → ℝ} {R₀ : ℝ}
    (hR₀_ge : 0 ≤ R₀) (hR₀_lt : R₀ < 1)
    (hχ_van : ∀ z, R₀ < ‖(cayleyDisk z).1‖ → χ z = 0) (T₀ : ℝ) :
    HasCompactSupport (croftonPsiFn χ T₀) := by
  let δ₀ : ℝ := 2 * (1 - R₀ ^ 2) / (1 + R₀ ^ 2)
  have hδ₀ : 0 < δ₀ := div_pos (by nlinarith) (by positivity)
  refine HasCompactSupport.intro (isCompact_geodChord_ge hδ₀) fun c hc => ?_
  have hlt : geodChord c < δ₀ := lt_of_not_ge hc
  rcases c with ⟨q, hq⟩; induction q using Sym2.ind with
  | _ ξ η =>
    have hne : ξ ≠ η := fun h => hq (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
    change croftonPairFn χ T₀ (ξ, η) = 0
    unfold croftonPairFn; rw [dif_pos hne]
    have hne_c : (cayleyCircle ξ).1 ≠ (cayleyCircle η).1 :=
      fun h => hne (cayleyCircle.injective (Subtype.ext h))
    have hch : ‖(cayleyCircle η).1 - (cayleyCircle ξ).1‖ < δ₀ := by
      rw [norm_sub_rev]; exact hlt
    have hm2_gt : R₀ ^ 2 < ‖diskMid (cayleyCircle ξ).1 (cayleyCircle η).1‖ ^ 2 := by
      rw [diskMid_norm_sq (cayleyCircle _).2 (cayleyCircle _).2, lt_div_iff₀ (by positivity)]
      have h1 : ‖(cayleyCircle η).1 - (cayleyCircle ξ).1‖ * (1 + R₀ ^ 2) <
          2 * (1 - R₀ ^ 2) := (lt_div_iff₀ (by positivity)).mp hch
      nlinarith
    have hm_lt : ‖diskMid (cayleyCircle ξ).1 (cayleyCircle η).1‖ ^ 2 < 1 := by
      rw [diskMid_norm_sq (cayleyCircle _).2 (cayleyCircle _).2, div_lt_one (by positivity)]
      have := norm_pos_iff.mpr (sub_ne_zero.mpr hne_c.symm); linarith
    have hzero : ∀ t : ℝ, croftonEvalLine χ ⟨(ξ, η), hne⟩ t = 0 := fun t => by
      refine hχ_van _ ?_
      rw [cayleyDisk.apply_symm_apply]
      change R₀ < ‖diskGeodRaw (cayleyCircle ξ).1 (cayleyCircle η).1 t‖
      have hge : ‖diskMid (cayleyCircle ξ).1 (cayleyCircle η).1‖ ^ 2 ≤
          ‖diskGeodRaw (cayleyCircle ξ).1 (cayleyCircle η).1 t‖ ^ 2 := by
        rw [(diskGeodRaw_norm_sq (cayleyCircle _).2 (cayleyCircle _).2 hne_c t).1,
          le_div_iff₀ (by positivity)]
        have hprod : 0 ≤ Real.tanh (t / 2) ^ 2 *
            (1 - ‖diskMid (cayleyCircle ξ).1 (cayleyCircle η).1‖ ^ 2) *
            (1 + ‖diskMid (cayleyCircle ξ).1 (cayleyCircle η).1‖ ^ 2) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
        nlinarith
      nlinarith [norm_nonneg (diskGeodRaw (cayleyCircle ξ).1 (cayleyCircle η).1 t)]
    rw [intervalIntegral.integral_congr fun t _ => hzero t]
    exact intervalIntegral.integral_zero

private lemma croftonEvalLine_vanish_t {χ : HypPlane → ℝ} {R₀ : ℝ}
    (hR₀_ge : 0 ≤ R₀) (hR₀_lt : R₀ < 1)
    (hχ_van : ∀ z, R₀ < ‖(cayleyDisk z).1‖ → χ z = 0)
    (p : {p : BoundaryCircle × BoundaryCircle // p.1 ≠ p.2}) (t : ℝ)
    (ht : 2 * (Real.log (2 / (1 - R₀)) + 1) < |t|) :
    croftonEvalLine χ p t = 0 := by
  have h1m : 0 < 1 - R₀ := sub_pos.mpr hR₀_lt
  have hlog : Real.log (2 / (1 - R₀)) < |t| / 2 := by linarith
  have hexp : 2 / (1 - R₀) < Real.exp (|t| / 2) := by
    rw [← Real.exp_log (div_pos two_pos h1m)]
    exact Real.exp_lt_exp.mpr hlog
  have htpos : 0 < |t| :=
    lt_trans (by
      have := Real.log_pos ((one_lt_div h1m).mpr (by linarith : 1 - R₀ < 2)); positivity) ht
  have he2 : 2 / (1 - R₀) < Real.exp |t| :=
    lt_trans hexp (Real.exp_lt_exp.mpr (by linarith))
  have hs_gt : R₀ < |Real.tanh (t / 2)| := by
    have hta : |Real.tanh (t / 2)| = Real.tanh (|t| / 2) := by
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg]
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le
      · rw [abs_of_nonpos h, show -t / 2 = -(t / 2) by ring, Real.tanh_neg, abs_of_nonpos]
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_nonpos_of_nonpos_of_nonneg
          (Real.sinh_nonpos_iff.mpr (by linarith)) (Real.cosh_pos _).le
    have hform : Real.tanh (|t| / 2) = (Real.exp |t| - 1) / (Real.exp |t| + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      have hep : 0 < Real.exp (|t| / 2) := Real.exp_pos _
      have hsq : Real.exp (|t| / 2) * Real.exp (|t| / 2) = Real.exp |t| := by
        rw [← Real.exp_add, add_halves]
      field_simp [hep.ne']; nlinarith
    rw [hta, hform, lt_div_iff₀ (by positivity)]
    have : 2 < Real.exp |t| * (1 - R₀) := (div_lt_iff₀ h1m).mp he2
    nlinarith [Real.exp_pos |t|]
  refine hχ_van _ ?_
  rw [cayleyDisk.apply_symm_apply]
  change R₀ < ‖diskGeodRaw (cayleyCircle p.1.1).1 (cayleyCircle p.1.2).1 t‖
  have hne_c : (cayleyCircle p.1.1).1 ≠ (cayleyCircle p.1.2).1 :=
    fun h => p.2 (cayleyCircle.injective (Subtype.ext h))
  have hge : Real.tanh (t / 2) ^ 2 ≤
      ‖diskGeodRaw (cayleyCircle p.1.1).1 (cayleyCircle p.1.2).1 t‖ ^ 2 := by
    rw [(diskGeodRaw_norm_sq (cayleyCircle _).2 (cayleyCircle _).2 hne_c t).1,
      le_div_iff₀ (by positivity)]
    have hs_lt : Real.tanh (t / 2) ^ 2 < 1 := by
      have := abs_tanh_lt_one (t / 2); nlinarith [sq_abs (Real.tanh (t / 2))]
    have hprod : 0 ≤ ‖diskMid (cayleyCircle p.1.1).1 (cayleyCircle p.1.2).1‖ ^ 2 *
        (1 - Real.tanh (t / 2) ^ 2) * (1 + Real.tanh (t / 2) ^ 2) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
    nlinarith
  have hR2 : R₀ ^ 2 < Real.tanh (t / 2) ^ 2 := by
    rw [← sq_abs (Real.tanh (t / 2))]; nlinarith
  nlinarith [norm_nonneg (diskGeodRaw (cayleyCircle p.1.1).1 (cayleyCircle p.1.2).1 t)]

private noncomputable def croftonCutoff (R₀ : ℝ) : ℝ :=
  2 * (Real.log (2 / (1 - R₀)) + 1)

private lemma croftonCutoff_pos {R₀ : ℝ} (hR₀_ge : 0 ≤ R₀) (hR₀_lt : R₀ < 1) :
    0 < croftonCutoff R₀ := by
  unfold croftonCutoff
  have h1 : 1 < 2 / (1 - R₀) := (one_lt_div (sub_pos.mpr hR₀_lt)).mpr (by linarith)
  have h2 : 0 < Real.log (2 / (1 - R₀)) := Real.log_pos h1
  positivity

private lemma crofton_shift_identity {χ : HypPlane → ℝ} (T₀ : ℝ)
    (hχ_cont : Continuous χ) (hχ_nn : ∀ z, 0 ≤ χ z) (hT₀ : 0 < T₀)
    (c₂ : GeodesicSpace) (A : SL2R) (hc : geodesicAct A c₂ = stdGeod)
    (p : {p : BoundaryCircle × BoundaryCircle // p.1 ≠ p.2})
    (hvan : ∀ t, T₀ < |t| → croftonEvalLine χ p t = 0)
    (heq_c : c₂.1 = s(p.1.1, p.1.2)) (s : ℝ)
    (hparam : ∀ t : ℝ, croftonEvalLine χ p t = χ (mobiusAct A⁻¹ (vertGeod (t + s)))) :
    ∫⁻ c₁ : GeodesicSpace, dgIntegrand χ c₁ c₂ ∂liouvilleMeasure =
      ENNReal.ofReal (croftonPsiFn χ T₀ c₂) := by
  have hAinv_m : Measurable (geodesicAct A⁻¹) := by
    rw [geodesicAct_eq_homeo]
    exact (geodesicHomeo (boundaryHomeo A⁻¹)).continuous.measurable
  have hc₂_eq : c₂ = geodesicAct A⁻¹ stdGeod := by
    rw [← hc, ← geodesicAct_mul, inv_mul_cancel, geodesicAct_one]
  have hstep1 : ∫⁻ c₁, dgIntegrand χ c₁ c₂ ∂liouvilleMeasure =
      ∫⁻ d₁, dgIntegrand (fun z => χ (mobiusAct A⁻¹ z)) d₁ stdGeod ∂liouvilleMeasure := by
    have hmap := liouvilleMeasure_map_geodesicAct A⁻¹
    have hfm : Measurable (fun c₁ : GeodesicSpace => dgIntegrand χ c₁ c₂) :=
      (measurable_dgIntegrand hχ_cont).comp (measurable_id.prodMk measurable_const)
    calc ∫⁻ c₁, dgIntegrand χ c₁ c₂ ∂liouvilleMeasure
        = ∫⁻ c₁, dgIntegrand χ c₁ c₂ ∂(Measure.map (geodesicAct A⁻¹) liouvilleMeasure) := by
            rw [hmap]
      _ = ∫⁻ d₁, dgIntegrand χ (geodesicAct A⁻¹ d₁) c₂ ∂liouvilleMeasure :=
            lintegral_map hfm hAinv_m
      _ = _ := lintegral_congr fun d₁ => by rw [hc₂_eq, dgIntegrand_act]
  have hstep2 : ∫⁻ d₁, dgIntegrand (fun z => χ (mobiusAct A⁻¹ z)) d₁ stdGeod ∂liouvilleMeasure =
      ∫⁻ t : ℝ, ENNReal.ofReal (χ (mobiusAct A⁻¹ (vertGeod t))) ∂volume :=
    crofton_stdGeod (hχ_cont.comp (mobiusAct_continuous A⁻¹)) (fun _ => hχ_nn _)
  have hstep3 : ∫⁻ t : ℝ, ENNReal.ofReal (χ (mobiusAct A⁻¹ (vertGeod t))) ∂volume =
      ∫⁻ t : ℝ, ENNReal.ofReal (croftonEvalLine χ p t) ∂volume := by
    have htr := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun t => ENNReal.ofReal (χ (mobiusAct A⁻¹ (vertGeod t)))) s
    exact htr.symm.trans (lintegral_congr fun t => (congr_arg ENNReal.ofReal (hparam t)).symm)
  have hv_cont : Continuous vertGeod :=
    Continuous.subtype_mk
      (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_exp))
      fun u => (vertGeod u).2
  have hp_cont : Continuous (croftonEvalLine χ p) :=
    ((hχ_cont.comp (mobiusAct_continuous A⁻¹)).comp
      (hv_cont.comp (continuous_id.add continuous_const))).congr fun t => (hparam t).symm
  have hstep4 : (∫⁻ t : ℝ, ENNReal.ofReal (croftonEvalLine χ p t) ∂volume) =
      ENNReal.ofReal (∫ t in (-T₀)..T₀, croftonEvalLine χ p t) :=
    crofton_whole_lintegral hp_cont (fun _ => hχ_nn _) hT₀ hvan
  have hstep5 : croftonPsiFn χ T₀ c₂ = ∫ t in (-T₀)..T₀, croftonEvalLine χ p t := by
    unfold croftonPsiFn
    rw [heq_c, Sym2.lift_mk]
    unfold croftonPairFn
    exact dif_pos p.2
  rw [hstep1, hstep2, hstep3, hstep4, hstep5]

private lemma exists_crofton_testFn {χ : HypPlane → ℝ} {R₀ : ℝ}
    (hχ_cont : Continuous χ) (hχ_nn : ∀ z, 0 ≤ χ z)
    (hR₀_ge : 0 ≤ R₀) (hR₀_lt : R₀ < 1)
    (hχ_van : ∀ z, R₀ < ‖(cayleyDisk z).1‖ → χ z = 0) :
    ∃ ψ : CompactlySupportedFn, (∀ c, 0 ≤ ψ.1 c) ∧
      ∀ c₂ : GeodesicSpace,
        ∫⁻ c₁ : GeodesicSpace, dgIntegrand χ c₁ c₂ ∂liouvilleMeasure =
          ENNReal.ofReal (ψ.1 c₂) := by
  have hpos : 0 < croftonCutoff R₀ := croftonCutoff_pos hR₀_ge hR₀_lt
  have hnn : ∀ c, 0 ≤ croftonPsiFn χ (croftonCutoff R₀) c := by
    rintro ⟨q, hq⟩; induction q using Sym2.ind with
    | _ ξ η =>
      have hne : ξ ≠ η := fun h => hq (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      change 0 ≤ croftonPairFn χ (croftonCutoff R₀) (ξ, η)
      unfold croftonPairFn; rw [dif_pos hne]
      exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => hχ_nn _
  refine ⟨⟨croftonPsiFn χ (croftonCutoff R₀),
    croftonPsiFn_continuous hχ_cont _,
    croftonPsiFn_hasCompactSupport hR₀_ge hR₀_lt hχ_van _⟩, hnn, fun c₂ => ?_⟩
  rcases geodesic_cases c₂ with ⟨x, y, hxy, rfl⟩ | ⟨x, hx, rfl⟩
  · have hne : (x : BoundaryCircle) ≠ (y : BoundaryCircle) :=
      fun h => hxy.ne (OnePoint.coe_injective h)
    exact crofton_shift_identity (croftonCutoff R₀) hχ_cont hχ_nn hpos _
      (pairMoveMat x y hxy) (geodesicAct_pairMoveMat x y hxy)
      ⟨((x : BoundaryCircle), (y : BoundaryCircle)), hne⟩
      (croftonEvalLine_vanish_t hR₀_ge hR₀_lt hχ_van _) (pairToGeodesic_val hxy)
      (Real.log (Real.sqrt ((1 + x ^ 2) / (1 + y ^ 2))))
      fun t => congr_arg χ (Subtype.ext (cayley_diskGeod_finite x y hxy t))
  · have hne : (x : BoundaryCircle) ≠ none := OnePoint.coe_ne_infty x
    exact crofton_shift_identity (croftonCutoff R₀) hχ_cont hχ_nn hpos _
      (transMat (-x)) (geodesicAct_transMat_infty x hx)
      ⟨((x : BoundaryCircle), none), hne⟩
      (croftonEvalLine_vanish_t hR₀_ge hR₀_lt hχ_van _) rfl
      (Real.log (Real.sqrt (1 + x ^ 2)))
      fun t => congr_arg χ (Subtype.ext (cayley_diskGeod_infty x t))

/-! ### Section 7: Uniform continuity of `i(L_h, -)` on `GC(S)` and on `𝒮 ⊂ GC(S)` -/

theorem prove_main : type_of% @OMA.S_mo_229334.main.{u} := by
  intro g _hg Γ _instGrp hsurf h₀ h
  obtain ⟨π, hπ_surj, _⟩ := hsurf
  have : Countable Γ := hπ_surj.countable
  let L_h : GeodesicCurrent h₀ := ⟨liouvilleCurrentMeasure h, isGeodesicCurrent_liouville h⟩
  obtain ⟨χ, R₀, hχ_cont, hχ_nn, hR₀_ge, hR₀_lt, hχ_van, hχ_sum⟩ :=
    exists_partitionOfUnity h.marking
  obtain ⟨ψ, hψ_nn, hψ_crofton⟩ :=
    exists_crofton_testFn hχ_cont hχ_nn hR₀_ge hR₀_lt hχ_van
  let Φ : GeodesicSpace ≃ₜ GeodesicSpace := geodesicHomeo h.phi
  let fh : CompactlySupportedFn :=
    ⟨ψ.1 ∘ Φ, ψ.2.1.comp Φ.continuous, ψ.2.2.comp_homeomorph Φ⟩
  have hrep : ∀ μ : GeodesicCurrent h₀, bonahonIntersection h₀ L_h μ = currentEval μ fh := by
    intro μ
    rw [bonahonIntersection_liouville_lintegral h₀ h L_h rfl hχ_cont hχ_nn hχ_sum μ]
    simp_rw [hψ_crofton]
    rw [lintegral_map (ψ.2.1.measurable.ennreal_ofReal) Φ.continuous.measurable]
    have hfh_nn : ∀ c : GeodesicSpace, 0 ≤ fh.1 c := fun c => hψ_nn (Φ c)
    have : T2Space GeodesicSpace := geodesicSpace_t2
    have : IsFiniteMeasureOnCompacts μ.1 := μ.2.1
    have hint : Integrable fh.1 μ.1 := fh.2.1.integrable_of_hasCompactSupport fh.2.2
    have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hfh_nn)
    have hnn_int : 0 ≤ ∫ c, fh.1 c ∂μ.1 := integral_nonneg hfh_nn
    change (∫⁻ c, ENNReal.ofReal (fh.1 c) ∂μ.1).toReal = ∫ c, fh.1 c ∂μ.1
    rw [← heq, ENNReal.toReal_ofReal hnn_int]
  have huc_eval : UniformContinuous fun μ : GeodesicCurrent h₀ => currentEval μ fh :=
    uniformContinuous_iInf_dom (i := fh) uniformContinuous_comap
  have huc_GC : UniformContinuous fun μ : GeodesicCurrent h₀ => bonahonIntersection h₀ L_h μ := by
    simpa only [funext hrep] using huc_eval
  have hnn_GC : ∀ μ : GeodesicCurrent h₀, 0 ≤ bonahonIntersection h₀ L_h μ := fun μ => by
    rw [hrep μ]; exact integral_nonneg fun c => hψ_nn (Φ c)
  let len_h : SimpleClosedCurve h₀ → NNReal :=
    fun α => ⟨bonahonIntersection h₀ L_h α.1, hnn_GC α.1⟩
  have huc_sub : UniformContinuous fun α : SimpleClosedCurve h₀ =>
      bonahonIntersection h₀ L_h α.1 :=
    huc_GC.comp uniformContinuous_subtype_val
  have huc_len : UniformContinuous len_h :=
    huc_sub.subtype_mk fun α => hnn_GC α.1
  exact ⟨L_h, len_h, rfl, fun _ => rfl, huc_len⟩

end MO229334

/-- Affirmative solution to MathOverflow 229334. -/
theorem OMA.solution : type_of% @OMA.S_mo_229334.main :=
  MO229334.prove_main
