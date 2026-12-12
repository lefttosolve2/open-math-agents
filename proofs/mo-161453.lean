import OMAStatements.S_mo_161453

/- Crux:
   ∀ (f g : ℝ → ℝ) (y : V) (d e : ℝ),
     HasDerivAt f d (energy y) → HasDerivAt g e (energy y) →
     bracket f g y =
       (d * radial y (f (energy y)) (g (energy y)) - f (energy y) * g (energy y)) •
         (-y.2, y.1)
-/

noncomputable section

namespace OMA.S_mo_161453

private theorem line_fst (y a : V) :
    HasDerivAt (fun s : ℝ => (y + s • a).1) a.1 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a.1).const_add y.1)

private theorem line_snd (y a : V) :
    HasDerivAt (fun s : ℝ => (y + s • a).2) a.2 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a.2).const_add y.2)

private theorem line_dot (y a b : V) :
    HasDerivAt (fun s : ℝ => dot (y + s • a) b) (dot a b) 0 := by
  exact ((line_fst y a).mul_const b.1).add ((line_snd y a).mul_const b.2)

private theorem line_energy (y a : V) :
    HasDerivAt (fun s : ℝ => energy (y + s • a)) (dot y a) 0 := by
  have hx := line_fst y a
  have hy := line_snd y a
  have h : HasDerivAt (fun s : ℝ => energy (y + s • a))
      ((a.1 * y.1 + y.1 * a.1 + (a.2 * y.2 + y.2 * a.2)) / 2) 0 := by
    simpa only [energy, dot, Pi.mul_apply, Pi.add_apply, zero_smul, add_zero] using
      ((hx.mul hx).add (hy.mul hy)).div_const (2 : ℝ)
  convert h using 1
  unfold dot
  ring

private theorem line_comp {f : ℝ → ℝ} {d : ℝ} {y : V}
    (hf : HasDerivAt f d (energy y)) (a : V) :
    HasDerivAt (fun s : ℝ => f (energy (y + s • a))) (d * dot y a) 0 := by
  have h : HasDerivAt f d (energy (y + (0 : ℝ) • a)) := by
    simpa only [zero_smul, add_zero] using hf
  exact h.comp 0 (line_energy y a)

private theorem column_along {f g : ℝ → ℝ} {y : V} {d e : ℝ}
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y)) (a b : V) :
    along (column f g b) y a =
      (d * dot y a * b.1 + (e * dot y a * dot y b + g (energy y) * dot a b) * y.1 +
        g (energy y) * dot y b * a.1,
       d * dot y a * b.2 + (e * dot y a * dot y b + g (energy y) * dot a b) * y.2 +
        g (energy y) * dot y b * a.2) := by
  have hd := (line_comp hg a).mul (line_dot y a b)
  have h₁ := ((line_comp hf a).mul_const b.1).add (hd.mul (line_fst y a))
  have h₂ := ((line_comp hf a).mul_const b.2).add (hd.mul (line_snd y a))
  simpa only [along, column, G, Pi.mul_apply, Pi.add_apply, zero_smul, add_zero, add_assoc] using
    (h₁.prodMk h₂).deriv

private theorem bracket_formula {f g : ℝ → ℝ} {y : V} {d e : ℝ}
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y)) :
    bracket f g y =
      (d * radial y (f (energy y)) (g (energy y)) - f (energy y) * g (energy y)) •
        (-y.2, y.1) := by
  unfold bracket
  rw [column_along hf hg, column_along hf hg]
  apply Prod.ext <;> simp [column, G, dot, radial, energy] <;> ring

private theorem bracket_zero_iff {f g : ℝ → ℝ} {y : V} {d e : ℝ}
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y))
    (hu : 0 < f (energy y)) :
    bracket f g y = 0 ↔ y = 0 ∨
      (2 * energy y * d - f (energy y) ≠ 0 ∧
        g (energy y) = prescription (energy y) (f (energy y)) d) := by
  let u := f (energy y)
  let v := g (energy y)
  let q := 2 * energy y * d - u
  let c := u * d + q * v
  change 0 < u at hu
  have hc_formula : d * radial y u v - u * v = c := by
    dsimp [radial, c, q]
    ring
  rw [bracket_formula hf hg, hc_formula]
  change c • (-y.2, y.1) = 0 ↔ y = 0 ∨
    (q ≠ 0 ∧ v = -u * d / q)
  constructor
  · intro h
    by_cases hy : y = 0
    · exact Or.inl hy
    right
    have hc : c = 0 := by
      by_contra hne
      have h₁ : c * -y.2 = 0 := congrArg Prod.fst h
      have h₂ : c * y.1 = 0 := congrArg Prod.snd h
      apply hy
      exact Prod.ext ((mul_eq_zero.mp h₂).resolve_left hne)
        (neg_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hne))
    have hq : q ≠ 0 := by
      intro hz
      have hud : u * d = 0 := by simpa [c, hz] using hc
      have hd : d = 0 := (mul_eq_zero.mp hud).resolve_left (ne_of_gt hu)
      simp [q, hd, ne_of_gt hu] at hz
    refine ⟨hq, (eq_div_iff hq).mpr ?_⟩
    dsimp [c] at hc
    linear_combination hc
  · rintro (rfl | ⟨hq, hv⟩)
    · simp
    · have hmul := (eq_div_iff hq).mp hv
      have hc : c = 0 := by
        dsimp [c]
        linear_combination hmul
      rw [hc, zero_smul]

private theorem det_eq (y : V) (u v : ℝ) : detG y u v = u * radial y u v := by
  unfold detG radial energy
  ring

private theorem inverse_pair {y : V} {u v : ℝ} (hdet : detG y u v ≠ 0) (a : V) :
    G y u v (H y u v a) = a ∧ H y u v (G y u v a) = a := by
  constructor <;> apply Prod.ext <;>
    simp only [G, H, dot] <;>
    field_simp [hdet] <;> unfold detG dot <;> ring

private theorem dot_comm (a b : V) : dot a b = dot b a := by
  unfold dot
  ring

private theorem dot_neg_left (a b : V) : dot (-a) b = -dot a b := by
  simp [dot, neg_add, add_comm]

private theorem dot_neg_right (a b : V) : dot a (-b) = -dot a b := by
  rw [dot_comm a (-b), dot_neg_left, dot_comm b a]

private theorem G_neg (y : V) (u v : ℝ) (a : V) : G y u v (-a) = -G y u v a := by
  apply Prod.ext <;> simp [G, dot_neg_right] <;> ring

private theorem G_adjoint (y : V) (u v : ℝ) (a b : V) :
    dot (G y u v a) b = dot a (G y u v b) := by
  simp only [G, dot]
  ring

private theorem H_adjoint (y : V) (u v : ℝ) (a b : V) :
    dot (H y u v a) b = dot a (H y u v b) := by
  simp only [H, dot, div_eq_mul_inv]
  ring

private theorem dot_self_pos {a : V} (ha : a ≠ 0) : 0 < dot a a := by
  by_cases h₁ : a.1 = 0
  · have h₂ : a.2 ≠ 0 := fun h => ha (Prod.ext h₁ h)
    simpa [dot, h₁, pow_two] using sq_pos_of_ne_zero h₂
  · simpa only [dot, pow_two] using
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg a.2)

private theorem G_pos {y : V} {u v : ℝ} (hu : 0 < u) (hr : 0 < radial y u v)
    {a : V} (ha : a ≠ 0) : 0 < dot (G y u v a) a := by
  by_cases hv : 0 ≤ v
  · have h : dot (G y u v a) a = u * dot a a + v * (dot y a)^2 := by
      simp only [G, dot]
      ring
    rw [h]
    exact add_pos_of_pos_of_nonneg (mul_pos hu (dot_self_pos ha))
      (mul_nonneg hv (sq_nonneg _))
  · have h : dot (G y u v a) a =
        radial y u v * dot a a + (-v) * (y.1 * a.2 - y.2 * a.1)^2 := by
      simp only [G, radial, energy, dot]
      ring
    rw [h]
    exact add_pos_of_pos_of_nonneg (mul_pos hr (dot_self_pos ha))
      (mul_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hv))) (sq_nonneg _))

private theorem metric_properties (y : V) (u v : ℝ) (hu : 0 < u)
    (hr : 0 < radial y u v) :
    0 < detG y u v ∧
      (∀ a, G y u v (H y u v a) = a ∧ H y u v (G y u v a) = a) ∧
      (∀ a, a ≠ 0 → 0 < metric y u v a a) ∧
      (∀ a b, metric y u v a b = metric y u v b a ∧
        J y u v (J y u v a) = -a ∧
        metric y u v (J y u v a) (J y u v b) = metric y u v a b ∧
        metric y u v (J y u v a) b = dot a.1 b.2 - dot a.2 b.1) := by
  have hdet : 0 < detG y u v := by rw [det_eq]; exact mul_pos hu hr
  have hi := inverse_pair hdet.ne'
  refine ⟨hdet, hi, ?_, ?_⟩
  · have hH (x : V) (hx : x ≠ 0) : 0 < dot (H y u v x) x := by
      have hHx : H y u v x ≠ 0 := by
        intro hz
        apply hx
        rw [← (hi x).1, hz]
        simp [G, dot]
      calc
        0 < dot (G y u v (H y u v x)) (H y u v x) := G_pos hu hr hHx
        _ = dot (H y u v x) x := by rw [(hi x).1, dot_comm x]
    intro a ha
    unfold metric
    by_cases hx : a.1 = 0
    · have hy : a.2 ≠ 0 := fun h => ha (Prod.ext hx h)
      simpa [hx, dot] using hH a.2 hy
    · by_cases hy : a.2 = 0
      · simpa [hy, dot] using G_pos hu hr hx
      · exact add_pos (G_pos hu hr hx) (hH a.2 hy)
  · intro a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold metric
      rw [G_adjoint y u v a.1 b.1, H_adjoint y u v a.2 b.2,
        dot_comm a.1, dot_comm a.2]
    · apply Prod.ext
      · change -H y u v (G y u v a.1) = -a.1
        rw [(hi a.1).2]
      · change G y u v (-H y u v a.2) = -a.2
        rw [G_neg, (hi a.2).1]
    · simp only [metric, J]
      rw [G_neg, (hi a.2).1, (hi a.1).2, dot_neg_left, dot_neg_right, neg_neg,
        ← H_adjoint y u v a.2 b.2, ← G_adjoint y u v a.1 b.1, add_comm]
    · simp only [metric, J]
      rw [G_neg, (hi a.2).1, (hi a.1).2, dot_neg_left]
      ring

private theorem prescribed_radial {y : V} {u d v : ℝ} (hu : 0 < u)
    (hq : 2 * energy y * d - u ≠ 0) (hv : v * (2 * energy y * d - u) = -u * d) :
    (0 < radial y u v ↔ 2 * energy y * d < u) ∧ detG y u v ≠ 0 := by
  have hrad : radial y u v = -(u^2) / (2 * energy y * d - u) := by
    apply (eq_div_iff hq).mpr
    unfold radial
    linear_combination (2 * energy y) * hv
  have hneg : -(u^2) < 0 := neg_lt_zero.mpr (pow_pos hu 2)
  refine ⟨?_, ?_⟩
  · rw [hrad]
    constructor
    · intro h
      by_contra! hn
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hn))) h
    · intro h
      exact div_pos_of_neg_of_neg hneg (sub_neg.mpr h)
  · rw [det_eq, hrad]
    exact mul_ne_zero hu.ne' (div_ne_zero hneg.ne hq)

private theorem imag_derivative {f : ℝ → ℝ} {y : V} {d v : ℝ}
    (hf : HasDerivAt f d (energy y)) (hu : f (energy y) ≠ 0)
    (hv : v * (2 * energy y * d - f (energy y)) = -f (energy y) * d)
    (hdet : detG y (f (energy y)) v ≠ 0) (a : V) :
    HasDerivAt (fun s : ℝ => imag f (y + s • a)) (H y (f (energy y)) v a) 0 := by
  let u := f (energy y)
  change u ≠ 0 at hu
  change v * (2 * energy y * d - u) = -u * d at hv
  let b : V := ((a.1 * u - y.1 * (d * dot y a)) / u^2,
    (a.2 * u - y.2 * (d * dot y a)) / u^2)
  have hdot : dot y b = (u - 2 * energy y * d) * dot y a / u^2 := by
    dsimp [b, energy, dot]
    ring
  have hcoef : v * (u - 2 * energy y * d) = u * d := by
    linear_combination -hv
  have hcoord (x z : ℝ) :
      u * ((x * u - z * (d * dot y a)) / u^2) + v * dot y b * z = x := by
    rw [hdot]
    calc
      _ = (u * (x * u - z * (d * dot y a)) +
          (v * (u - 2 * energy y * d)) * dot y a * z) / u^2 := by ring
      _ = x := by
        rw [hcoef]
        apply (div_eq_iff (pow_ne_zero 2 hu)).mpr
        ring
  have hG : G y u v b = a := Prod.ext (hcoord a.1 y.1) (hcoord a.2 y.2)
  have hb : H y u v a = b := by
    rw [← hG, (inverse_pair hdet b).2]
  have hfu : f (energy (y + (0 : ℝ) • a)) ≠ 0 := by
    simpa only [zero_smul, add_zero] using hu
  have h₁ := (line_fst y a).div (line_comp hf a) hfu
  have h₂ := (line_snd y a).div (line_comp hf a) hfu
  change HasDerivAt _ (H y u v a) 0
  rw [hb]
  simpa only [imag, b, u, Pi.div_apply, zero_smul, add_zero] using h₁.prodMk h₂

private theorem tangent_properties {y : V} {u v : ℝ} (hdet : detG y u v ≠ 0) :
    Function.Bijective (tangent y u v) ∧
      (∀ a, tangent y u v (J y u v a) = standard (tangent y u v a)) := by
  let inv (a : W) : W := (a.1, G y u v a.2)
  have hleft : Function.LeftInverse inv (tangent y u v) :=
    fun a => Prod.ext rfl (inverse_pair hdet a.2).1
  have hright : Function.RightInverse inv (tangent y u v) :=
    fun a => Prod.ext rfl (inverse_pair hdet a.2).2
  exact ⟨⟨hleft.injective, hright.surjective⟩, fun a => Prod.ext rfl (inverse_pair hdet a.1).2⟩

end OMA.S_mo_161453

open OMA.S_mo_161453 in
theorem OMA.solution : type_of% @OMA.S_mo_161453.main := by
  refine ⟨metric_properties, ?_, ?_, ?_, ?_⟩
  · intro f g y d e hf hg hu
    exact bracket_zero_iff hf hg hu
  · intro f y d v hf hu hq hv
    unfold prescription at hv
    have hmul := (eq_div_iff hq).mp hv
    obtain ⟨hrad, hdet⟩ := prescribed_radial hu hq hmul
    obtain ⟨hbij, hJ⟩ := tangent_properties hdet
    exact ⟨hrad, imag_derivative hf hu.ne' hmul hdet, hbij, hJ⟩
  · intro y
    have hd : HasDerivAt (fun t : ℝ => 2 * t) 2 (energy y) := by
      simpa using (hasDerivAt_id (energy y)).const_mul (2 : ℝ)
    refine ⟨hd, ?_, ?_, ?_⟩
    · unfold energy dot
      ring
    · rintro rfl
      norm_num [energy, dot]
    · intro hy
      have ht : 0 < energy y := div_pos (dot_self_pos hy) (by norm_num)
      have hq : 2 * energy y * 2 - 2 * energy y ≠ 0 := by linarith
      refine ⟨hq, ?_, ?_, ?_⟩
      · unfold prescription
        apply (div_eq_iff hq).mpr
        ring
      · unfold radial
        linarith
      · unfold radial
        ring
  · intro y
    have hG (a : V) : G y 1 0 a = a := by
      apply Prod.ext <;> simp [G]
    have hH (a : V) : H y 1 0 a = a := by
      apply Prod.ext <;> simp [H, detG]
    refine ⟨hasDerivAt_const (energy y) (1 : ℝ), ?_, ?_, ?_, ?_⟩
    · simp [prescription]
    · simp [radial]
    · funext a
      simp [J, standard, hG, hH]
    · intro a b
      simp [metric, hG, hH]
