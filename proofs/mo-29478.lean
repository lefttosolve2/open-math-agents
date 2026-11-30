import OMAStatements.S_mo_29478
import Mathlib

/-!
A counterexample to Wadim Zudilin's pointwise representation question.
Max Alekseyev proposed n = 4, k = 3, j = 1 and investigated this case
computationally. The argument below covers products of arbitrary finite length.
The cyclotomic automorphism sending zeta_26 to its ninth power sends every
allowed factor to a positive real number, but sends the target to a negative one.
Source: https://mathoverflow.net/questions/29478
Credit: @mikaeldusenne
-/

namespace OMA.MO29478Cyclotomic

noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 26)

theorem zeta_primitive : IsPrimitiveRoot zeta 26 :=
  Complex.isPrimitiveRoot_exp 26 (by norm_num)

noncomputable def K := IntermediateField.adjoin ℚ ({zeta} : Set ℂ)

noncomputable def z : K := ⟨zeta, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

theorem z_primitive : IsPrimitiveRoot z 26 := by
  rw [← IsPrimitiveRoot.coe_submonoidClass_iff]
  exact zeta_primitive

noncomputable instance : IsCyclotomicExtension {26} ℚ K := by
  have hz : IsIntegral ℚ zeta := IsIntegral.of_pow (n := 26) (by norm_num)
    (by rw [zeta_primitive.pow_eq_one]; exact isIntegral_one)
  change IsCyclotomicExtension {26} ℚ (IntermediateField.adjoin ℚ {zeta}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hz.isAlgebraic]
  exact zeta_primitive.adjoin_isCyclotomicExtension ℚ

theorem exists_sigma : ∃ σ : K ≃ₐ[ℚ] K, σ z = z ^ 9 := by
  have hz9 : IsPrimitiveRoot (z ^ 9) 26 := z_primitive.pow_of_coprime 9 (by decide)
  have hirr := Polynomial.cyclotomic.irreducible_rat (n := 26) (by norm_num)
  have hmin : minpoly ℚ (z_primitive.powerBasis ℚ).gen =
      minpoly ℚ (hz9.powerBasis ℚ).gen := by
    simp only [IsPrimitiveRoot.powerBasis_gen]
    rw [← z_primitive.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← hz9.minpoly_eq_cyclotomic_of_irreducible hirr]
  refine ⟨(z_primitive.powerBasis ℚ).equivOfMinpoly (hz9.powerBasis ℚ) hmin, ?_⟩
  simpa only [IsPrimitiveRoot.powerBasis_gen] using
    (z_primitive.powerBasis ℚ).equivOfMinpoly_gen (hz9.powerBasis ℚ) hmin

noncomputable def d (m : ℕ) : K := z ^ m - (z ^ m)⁻¹

noncomputable def ratio (m l : ℕ) : K := d m / d l

theorem coe_d (m : ℕ) : (d m : ℂ) =
    (2 * Complex.I) * (Real.sin (Real.pi * m / 13) : ℂ) := by
  change zeta ^ m - (zeta ^ m)⁻¹ = _
  rw [zeta, ← Complex.exp_nat_mul, ← Complex.exp_neg]
  have hm : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 26) =
      ((Real.pi * m / 13 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hm, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  ring

theorem coe_ratio (m l : ℕ) : (ratio m l : ℂ) =
    (Real.sin (Real.pi * m / 13) / Real.sin (Real.pi * l / 13) : ℝ) := by
  change (d m : ℂ) / (d l : ℂ) = _
  rw [coe_d, coe_d, mul_div_mul_left _ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  push_cast
  rfl

theorem sigma_d (σ : K ≃ₐ[ℚ] K) (hσ : σ z = z ^ 9) (m : ℕ) :
    σ (d m) = d (9 * m) := by
  simp only [d, map_sub, map_inv₀, map_pow, hσ, ← pow_mul]

theorem sigma_ratio (σ : K ≃ₐ[ℚ] K) (hσ : σ z = z ^ 9) (m l : ℕ) :
    (σ (ratio m l) : ℂ) =
    (Real.sin (Real.pi * (9 * m) / 13) / Real.sin (Real.pi * (9 * l) / 13) : ℝ) := by
  rw [ratio, map_div₀, sigma_d σ hσ, sigma_d σ hσ]
  simpa only [ratio, Nat.cast_mul, Nat.cast_ofNat] using coe_ratio (9 * m) (9 * l)

end OMA.MO29478Cyclotomic


namespace OMA.MO29478Bounds

theorem image_bounds :
    (0 < Real.sin (Real.pi * 5 / 13) / Real.sin (Real.pi * 6 / 13) ∧
      Real.sin (Real.pi * 5 / 13) / Real.sin (Real.pi * 6 / 13) < 1) ∧
    (0 < (Real.sin (Real.pi * 5 / 13) * Real.sin (Real.pi / 13)) /
        (Real.sin (Real.pi * 3 / 13) * Real.sin (Real.pi * 6 / 13)) ∧
      (Real.sin (Real.pi * 5 / 13) * Real.sin (Real.pi / 13)) /
        (Real.sin (Real.pi * 3 / 13) * Real.sin (Real.pi * 6 / 13)) < 1) ∧
    -(Real.sin (Real.pi * 4 / 13) / Real.sin (Real.pi * 6 / 13)) < 0 := by
  have h1 : 0 < Real.sin (Real.pi / 13) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  have h3 : 0 < Real.sin (Real.pi * 3 / 13) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  have h4 : 0 < Real.sin (Real.pi * 4 / 13) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  have h5 : 0 < Real.sin (Real.pi * 5 / 13) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  have h6 : 0 < Real.sin (Real.pi * 6 / 13) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  have h13 : Real.sin (Real.pi / 13) < Real.sin (Real.pi * 3 / 13) := by
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [Real.pi_pos]
  have h56 : Real.sin (Real.pi * 5 / 13) < Real.sin (Real.pi * 6 / 13) := by
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [Real.pi_pos]
  refine ⟨⟨div_pos h5 h6, (div_lt_one h6).2 h56⟩, ?_, neg_neg_of_pos (div_pos h4 h6)⟩
  refine ⟨div_pos (mul_pos h5 h1) (mul_pos h3 h6), (div_lt_one (mul_pos h3 h6)).2 ?_⟩
  calc
    Real.sin (Real.pi * 5 / 13) * Real.sin (Real.pi / 13) <
        Real.sin (Real.pi * 6 / 13) * Real.sin (Real.pi / 13) :=
      mul_lt_mul_of_pos_right h56 h1
    _ < Real.sin (Real.pi * 6 / 13) * Real.sin (Real.pi * 3 / 13) :=
      mul_lt_mul_of_pos_left h13 h6
    _ = Real.sin (Real.pi * 3 / 13) * Real.sin (Real.pi * 6 / 13) := mul_comm _ _

theorem mapped_ratios :
    Real.sin (Real.pi * 18 / 13) / Real.sin (Real.pi * 45 / 13) =
      Real.sin (Real.pi * 5 / 13) / Real.sin (Real.pi * 6 / 13) ∧
    (Real.sin (Real.pi * 18 / 13) * Real.sin (Real.pi * 27 / 13)) /
        (Real.sin (Real.pi * 36 / 13) * Real.sin (Real.pi * 45 / 13)) =
      (Real.sin (Real.pi * 5 / 13) * Real.sin (Real.pi / 13)) /
        (Real.sin (Real.pi * 3 / 13) * Real.sin (Real.pi * 6 / 13)) ∧
    Real.sin (Real.pi * 9 / 13) / Real.sin (Real.pi * 45 / 13) =
      -(Real.sin (Real.pi * 4 / 13) / Real.sin (Real.pi * 6 / 13)) := by
  have h18 : Real.sin (Real.pi * 18 / 13) = -Real.sin (Real.pi * 5 / 13) := by
    rw [show Real.pi * 18 / 13 = Real.pi * 5 / 13 + Real.pi by ring, Real.sin_add_pi]
  have h27 : Real.sin (Real.pi * 27 / 13) = Real.sin (Real.pi / 13) := by
    rw [show Real.pi * 27 / 13 = Real.pi / 13 + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have h36 : Real.sin (Real.pi * 36 / 13) = Real.sin (Real.pi * 3 / 13) := by
    rw [show Real.pi * 36 / 13 = (Real.pi - Real.pi * 3 / 13) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_sub]
  have h45 : Real.sin (Real.pi * 45 / 13) = -Real.sin (Real.pi * 6 / 13) := by
    rw [show Real.pi * 45 / 13 = (Real.pi * 6 / 13 + Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_pi]
  have h9 : Real.sin (Real.pi * 9 / 13) = Real.sin (Real.pi * 4 / 13) := by
    rw [show Real.pi * 9 / 13 = Real.pi - Real.pi * 4 / 13 by ring, Real.sin_pi_sub]
  simp [h18, h27, h36, h45, h9, div_neg, neg_div]

end OMA.MO29478Bounds

namespace OMA.MO29478Cyclotomic

noncomputable def sigma : K ≃ₐ[ℚ] K := exists_sigma.choose

theorem sigma_z : sigma z = z ^ 9 := exists_sigma.choose_spec

noncomputable def f : K →+* ℂ := K.subtype
noncomputable def g : K →+* ℂ := f.comp sigma.toRingHom

noncomputable def b (i : ℕ) : K :=
  if i = 2 then ratio 2 4 * ratio 3 5 else ratio 2 5

noncomputable def r (i : ℕ) : ℝ :=
  if i = 2 then
    (Real.sin (Real.pi * 5 / 13) * Real.sin (Real.pi / 13)) /
      (Real.sin (Real.pi * 3 / 13) * Real.sin (Real.pi * 6 / 13))
  else Real.sin (Real.pi * 5 / 13) / Real.sin (Real.pi * 6 / 13)

noncomputable def X : K := ratio 1 5
noncomputable def y : ℝ := -(Real.sin (Real.pi * 4 / 13) / Real.sin (Real.pi * 6 / 13))

theorem f_ratio (m l : ℕ) : f (ratio m l) =
    (Real.sin (Real.pi * m / 13) / Real.sin (Real.pi * l / 13) : ℝ) := coe_ratio m l

theorem g_ratio (m l : ℕ) : g (ratio m l) =
    (Real.sin (Real.pi * (9 * m) / 13) / Real.sin (Real.pi * (9 * l) / 13) : ℝ) :=
  sigma_ratio sigma sigma_z m l

theorem f_b_one : f (b 1) =
    (Real.sin (Real.pi * 2 / 13) / Real.sin (Real.pi * 5 / 13) : ℝ) := by
  simp only [b, show (1 : ℕ) ≠ 2 by decide, ite_false]
  exact f_ratio 2 5

theorem f_b_two : f (b 2) =
    (Real.sin (Real.pi * 2 / 13) * Real.sin (Real.pi * 3 / 13) /
      (Real.sin (Real.pi * 4 / 13) * Real.sin (Real.pi * 5 / 13)) : ℝ) := by
  simp only [b, ite_true, map_mul, f_ratio]
  push_cast
  ring

theorem f_b_three : f (b 3) =
    (Real.sin (Real.pi * 2 / 13) / Real.sin (Real.pi * 5 / 13) : ℝ) := by
  simp only [b, show (3 : ℕ) ≠ 2 by decide, ite_false]
  exact f_ratio 2 5

theorem f_X : f X = (Real.sin (Real.pi / 13) / Real.sin (Real.pi * 5 / 13) : ℝ) := by
  simpa only [X, Nat.cast_one, Nat.cast_ofNat, mul_one] using f_ratio 1 5

theorem g_b (i : ℕ) : g (b i) = (r i : ℂ) := by
  by_cases hi : i = 2
  · simp only [b, r, hi, ite_true, map_mul, g_ratio]
    norm_num only [Nat.cast_ofNat]
    rw [← Complex.ofReal_mul, div_mul_div_comm]
    exact congrArg Complex.ofReal OMA.MO29478Bounds.mapped_ratios.2.1
  · simp only [b, r, hi, ite_false, g_ratio]
    norm_num only [Nat.cast_ofNat]
    exact congrArg Complex.ofReal OMA.MO29478Bounds.mapped_ratios.1

theorem r_bounds (i : ℕ) : 0 < r i ∧ r i < 1 := by
  by_cases hi : i = 2
  · simpa only [r, hi, ite_true] using OMA.MO29478Bounds.image_bounds.2.1
  · simpa only [r, hi, ite_false] using OMA.MO29478Bounds.image_bounds.1

theorem g_X : g X = (y : ℂ) := by
  rw [X, g_ratio]
  norm_num only [Nat.cast_ofNat]
  exact congrArg Complex.ofReal OMA.MO29478Bounds.mapped_ratios.2.2

theorem y_negative : y < 0 := OMA.MO29478Bounds.image_bounds.2.2

end OMA.MO29478Cyclotomic

namespace OMA.MO29478Sign

open OMA.S_mo_29478

variable {K : Type*} [Field K] (f g : K →+* ℂ)

def PositiveLift (x : ℝ) : Prop :=
  ∃ z : K, ∃ t : ℝ, f z = (x : ℂ) ∧ g z = (t : ℂ) ∧ 0 < t

lemma product_image {ι : Type*} (s : List ι) (b : ι → K) (r : ι → ℝ)
    (h : ∀ i ∈ s, f (b i) = (r i : ℂ)) :
    f (s.map b).prod = ((s.map r).prod : ℂ) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.map_cons, List.prod_cons, map_mul, h.1, ih h.2, Complex.ofReal_mul]

lemma positiveLift_prod (s : List ℝ) (h : ∀ x ∈ s, PositiveLift f g x) :
    PositiveLift f g s.prod := by
  induction s with
  | nil => exact ⟨1, 1, by simp, by simp, by norm_num⟩
  | cons x s ih =>
    obtain ⟨z, t, hf, hg, ht⟩ := h x (by simp)
    obtain ⟨z', t', hf', hg', ht'⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨z*z', t*t', by simp [hf, hf'], by simp [hg, hg'], mul_pos ht ht'⟩

lemma factor_positiveLift {n : ℕ} (x : Idx n → ℝ) (b : Idx n → K) (r : Idx n → ℝ)
    (hf : ∀ i, f (b i) = (x i : ℂ))
    (hg : ∀ i, g (b i) = (r i : ℂ))
    (hr : ∀ i, 0 < r i ∧ r i < 1)
    (t : Factor n) : PositiveLift f g (factor x t) := by
  let s := t.2.1 :: t.2.2
  have hfs := product_image f s b x (fun i _ => hf i)
  have hgs := product_image g s b r (fun i _ => hg i)
  have hpos : 0 < (s.map r).prod := List.prod_pos (by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact (hr i).1)
  have hlt : (s.map r).prod < 1 := by
    simpa using List.prod_map_lt_prod_map (by simp [s]) r (fun _ => (1 : ℝ))
      (fun i _ => (hr i).1) (fun i _ => (hr i).2)
  have ht : factor x t = if t.1 then 1 + (s.map x).prod else 1 - (s.map x).prod := by
    simp only [factor, s, List.map_cons, List.prod_cons]
  rw [ht]
  cases t.1
  · exact ⟨1 - (s.map b).prod, 1 - (s.map r).prod,
      by simp [hfs], by simp [hgs], sub_pos.mpr hlt⟩
  · exact ⟨1 + (s.map b).prod, 1 + (s.map r).prod,
      by simp [hfs], by simp [hgs], by positivity⟩

lemma not_representable {n : ℕ} (x : Idx n → ℝ) (a : ℝ)
    (b : Idx n → K) (X : K) (r : Idx n → ℝ) (y : ℝ)
    (hf : ∀ i, f (b i) = (x i : ℂ))
    (hg : ∀ i, g (b i) = (r i : ℂ))
    (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hX : f X = (a : ℂ)) (gX : g X = (y : ℂ)) (hy : y < 0) :
    ¬ ∃ P Q : List (Factor n), outerProd x Q ≠ 0 ∧
      a = outerProd x P / outerProd x Q := by
  rintro ⟨P, Q, _, heq⟩
  obtain ⟨U, tu, hfU, hgU, htu⟩ := positiveLift_prod f g (P.map (factor x))
    (by
      intro v hv
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
      exact factor_positiveLift f g x b r hf hg hr t)
  obtain ⟨V, tv, hfV, hgV, htv⟩ := positiveLift_prod f g (Q.map (factor x))
    (by
      intro v hv
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
      exact factor_positiveLift f g x b r hf hg hr t)
  have hquot : X = U / V := f.injective (by
    rw [hX, heq, map_div₀, hfU, hfV, Complex.ofReal_div]
    rfl)
  have hyquot : y = tu / tv := Complex.ofReal_injective (by
    rw [← gX, hquot, map_div₀, hgU, hgV, Complex.ofReal_div])
  have hpos : 0 < y := by rw [hyquot]; exact div_pos htu htv
  exact (not_lt_of_ge hpos.le) hy

end OMA.MO29478Sign


namespace OMA.MO29478Normalize
open OMA.S_mo_29478

lemma bracket_ne_zero (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 6) :
    Real.sin (Real.pi * (m : ℝ) / 13) ≠ 0 := by
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hmR : (m : ℝ) ≤ 6 := by exact_mod_cast hm'
    nlinarith [Real.pi_pos]

lemma a_values :
    a (bracket 4 3) 4 3 1 = Real.sin (Real.pi * 2 / 13) / Real.sin (Real.pi * 5 / 13) ∧
    a (bracket 4 3) 4 3 2 = (Real.sin (Real.pi * 2 / 13) / Real.sin (Real.pi * 4 / 13)) *
      (Real.sin (Real.pi * 3 / 13) / Real.sin (Real.pi * 5 / 13)) ∧
    a (bracket 4 3) 4 3 3 = Real.sin (Real.pi * 2 / 13) / Real.sin (Real.pi * 5 / 13) := by
  have h1 := bracket_ne_zero 1 (by decide) (by decide)
  have h2 := bracket_ne_zero 2 (by decide) (by decide)
  have h3 := bracket_ne_zero 3 (by decide) (by decide)
  have h4 := bracket_ne_zero 4 (by decide) (by decide)
  have h5 := bracket_ne_zero 5 (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5
  constructor
  · norm_num [a, sineFact, Finset.prod_range_succ, bracket]
    field_simp
  constructor
  · norm_num [a, sineFact, Finset.prod_range_succ, bracket]
    field_simp
  · norm_num [a, sineFact, Finset.prod_range_succ, bracket]
    field_simp

lemma sin_product_identity (t : ℝ) :
    Real.sin (3*t) * Real.sin (5*t) - Real.sin (2*t) * Real.sin (6*t) =
      Real.sin t * Real.sin (3*t) := by
  have prod (x y : ℝ) : 2 * Real.sin x * Real.sin y =
      Real.cos (x-y) - Real.cos (x+y) := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  have h35 := prod (3*t) (5*t)
  have h26 := prod (2*t) (6*t)
  have h13 := prod t (3*t)
  rw [show 3*t-5*t= -(2*t) by ring, show 3*t+5*t=8*t by ring,
    Real.cos_neg] at h35
  rw [show 2*t-6*t= -(4*t) by ring, show 2*t+6*t=8*t by ring,
    Real.cos_neg] at h26
  rw [show t-3*t= -(2*t) by ring, show t+3*t=4*t by ring,
    Real.cos_neg] at h13
  linarith

lemma A_value : target (bracket 4 3) 4 3 1 = Real.sin (Real.pi / 13) / Real.sin (Real.pi * 5 / 13) := by
  have h3 := bracket_ne_zero 3 (by decide) (by decide)
  have h5 := bracket_ne_zero 5 (by decide) (by decide)
  norm_num at h3 h5
  have h := sin_product_identity (Real.pi / 13)
  simp_rw [← mul_div_assoc] at h
  rw [mul_comm 3 Real.pi, mul_comm 5 Real.pi, mul_comm 2 Real.pi, mul_comm 6 Real.pi] at h
  norm_num [target, bracket]
  field_simp
  linarith

end OMA.MO29478Normalize

open OMA.S_mo_29478 OMA.MO29478Cyclotomic OMA.MO29478Normalize in
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29478.main) := by
  intro h
  apply OMA.MO29478Sign.not_representable f g
    (fun i : Idx 4 => a (bracket 4 3) 4 3 i.val)
    (target (bracket 4 3) 4 3 1)
    (fun i : Idx 4 => b i.val) X (fun i : Idx 4 => r i.val) y
    ?_ (fun i => g_b i.val) (fun i => r_bounds i.val) ?_ g_X y_negative
    (h 4 3 (by decide) (by decide) ⟨1, by decide⟩)
  · intro ⟨i, hi, hi'⟩
    change f (b i) = (a (bracket 4 3) 4 3 i : ℂ)
    interval_cases i
    · rw [a_values.1]
      exact f_b_one
    · rw [a_values.2.1, div_mul_div_comm]
      exact f_b_two
    · rw [a_values.2.2]
      exact f_b_three
  · rw [A_value]
    exact f_X
