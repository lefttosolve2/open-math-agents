import OMAStatements.S_oeis_a279392

namespace OMA.X_oeis_a279392

open Finset
open scoped GaussianInt

def ii : GaussianInt := ⟨0, 1⟩

@[simp] lemma re_ii : ii.re = 0 := rfl
@[simp] lemma im_ii : ii.im = 1 := rfl
@[simp] lemma ii_sq : ii ^ 2 = -1 := by decide
@[simp] lemma ii_cube : ii ^ 3 = -ii := by decide
@[simp] lemma ii_fourth : ii ^ 4 = 1 := by decide

lemma ii_primitive : IsPrimitiveRoot ii 4 := by
  refine ⟨ii_fourth, fun k hk => Nat.dvd_iff_mod_eq_zero.mpr ?_⟩
  have hpow : ii ^ (k % 4) = 1 := by
    calc
      ii ^ (k % 4) = ii ^ (k % 4 + 4 * (k / 4)) := by
        rw [pow_add, pow_mul, ii_fourth, one_pow, mul_one]
      _ = 1 := by rw [Nat.mod_add_div, hk]
  have hlt : k % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : k % 4
  · rfl
  · exact ((by decide : ii ^ 1 ≠ 1) (by simpa [h] using hpow)).elim
  · exact ((by decide : ii ^ 2 ≠ 1) (by simpa [h] using hpow)).elim
  · exact ((by decide : ii ^ 3 ≠ 1) (by simpa [h] using hpow)).elim

lemma gauss_unit_cases {z : GaussianInt} (hz : IsUnit z) :
    z = 1 ∨ z = -1 ∨ z = ii ∨ z = -ii := by
  have hN := (Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) z).mpr hz
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [Zsqrtd.norm_def, pow_two] using hN
  have hr : |z.re| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by decide : (0 : ℤ) ≤ 1), sq_abs]
    nlinarith [sq_nonneg z.im]
  have hi : |z.im| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by decide : (0 : ℤ) ≤ 1), sq_abs]
    nlinarith [sq_nonneg z.re]
  obtain ⟨hr₀, hr₁⟩ := abs_le.mp hr
  obtain ⟨hi₀, hi₁⟩ := abs_le.mp hi
  interval_cases hrz : z.re <;> interval_cases hiz : z.im <;>
    norm_num [hrz, hiz] at h <;> simp [Zsqrtd.ext_iff, hrz, hiz]

section Characters

variable {F : Type*} [Field F]

def eta (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F GaussianInt :=
  (quadraticChar F).ringHomComp (Int.castRingHom GaussianInt)

lemma eta_apply [Fintype F] [DecidableEq F] (x : F) : eta F x = (quadraticChar F x : GaussianInt) := rfl

lemma eta_quadratic [Fintype F] [DecidableEq F] : (eta F).IsQuadratic :=
  (quadraticChar_isQuadratic F).comp _

lemma eta_nontrivial [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) : eta F ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)

lemma quadratic_value_on_generator (θ : MulChar F GaussianInt)
    (hθ : θ.IsQuadratic) (hn : θ ≠ 1)
    (g : Fˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    θ g = -1 := by
  rcases hθ (g : F) with h | h | h
  · exact (not_isUnit_zero (h ▸ g.isUnit.map θ)).elim
  · exact (hn ((MulChar.eq_iff hg θ 1).2 (by simpa using h))).elim
  · exact h

/-- A quartic character squares to the quadratic character. The element `-4` is a fourth power. -/
lemma quartic_structure [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2) {d : ℕ} (hd : 0 < d)
    (hcard : Fintype.card F = 4 * d + 1) :
    ∃ χ : MulChar F GaussianInt, orderOf χ = 4 ∧ χ ^ 2 = eta F ∧
      χ (-1) = (-1) ^ d ∧ χ (-4) = 1 := by
  have hdvd : 4 ∣ Fintype.card F - 1 := ⟨d, by omega⟩
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf F hdvd ii_primitive
  have hc4 : χ ^ 4 = 1 := by simpa only [hχ] using pow_orderOf_eq_one χ
  have hc2 : χ ^ 2 ≠ 1 := by
    intro h
    have H := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at H
    norm_num at H
  have hquadratic : (χ ^ 2).IsQuadratic :=
    MulChar.isQuadratic_iff_sq_eq_one.mpr (by rw [← pow_mul]; exact hc4)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hgc : (χ ^ 2) g = -1 := quadratic_value_on_generator _ hquadratic hc2 g hg
  have heq : χ ^ 2 = eta F := (MulChar.eq_iff hg (χ ^ 2) (eta F)).2
    (hgc.trans (quadratic_value_on_generator _ eta_quadratic (eta_nontrivial hF) g hg).symm)
  have hgOrder : orderOf g = 4 * d := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
    omega
  have hhalf : (g : F) ^ (2 * d) = -1 := by
    have hsq : ((g : F) ^ (2 * d)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * d * 2 = orderOf g by omega, ← Units.val_pow_eq_pow_val,
        pow_orderOf_eq_one, Units.val_one]
    refine (sq_eq_one_iff.mp hsq).resolve_left ?_
    intro H
    have hh : g ^ (2 * d) = 1 := Units.ext (by simpa using H)
    have hp := Nat.le_of_dvd (show 0 < 2 * d by omega) (orderOf_dvd_of_pow_eq_one hh)
    omega
  have hneg : χ (-1) = (-1) ^ d := by
    rw [← hhalf, map_pow, pow_mul, ← χ.pow_apply_coe]
    exact congrArg (· ^ d) hgc
  have h4 : χ (-4) = 1 := by
    have hSquare : IsSquare (-1 : F) :=
      FiniteField.isSquare_neg_one_iff.mpr (by omega : Fintype.card F % 4 ≠ 3)
    obtain ⟨r, hmul⟩ := hSquare
    have hr : (-1 : F) = r ^ 2 := by simpa [pow_two] using hmul
    have hrne : 1 + r ≠ 0 := by
      intro h
      have h' : r = -1 := by linear_combination h
      rw [h'] at hr
      apply Ring.two_ne_zero hF
      linear_combination -hr
    have hroot : (1 + r) ^ 4 = (-4 : F) := by
      calc
        (1 + r) ^ 4 = ((1 + r) ^ 2) ^ 2 := by ring
        _ = (2 * r) ^ 2 := by rw [add_sq, ← hr]; ring
        _ = -4 := by rw [mul_pow, ← hr]; ring
    rw [← hroot, map_pow, ← χ.pow_apply' (by decide : (4 : ℕ) ≠ 0), hc4,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hrne)]
  exact ⟨χ, hχ, heq, hneg, h4⟩

lemma jacobi_norm [Fintype F] (hF : ringChar F ≠ 0) {χ θ : MulChar F GaussianInt}
    (hc : χ ≠ 1) (ht : θ ≠ 1) (hm : χ * θ ≠ 1) :
    (jacobiSum χ θ).norm = (Fintype.card F : ℤ) := by
  let c := χ.ringHomComp GaussianInt.toComplex
  let t := θ.ringHomComp GaussianInt.toComplex
  have hinj := GaussianInt.toComplex_injective
  have hct : c * t ≠ 1 := by
    change χ.ringHomComp _ * θ.ringHomComp _ ≠ 1
    rw [← MulChar.ringHomComp_mul]
    exact (MulChar.ringHomComp_ne_one_iff hinj).mpr hm
  have hchar : ringChar ℂ ≠ ringChar F := by simpa using hF.symm
  have hJ := jacobiSum_mul_jacobiSum_inv hchar
    ((MulChar.ringHomComp_ne_one_iff hinj).mpr hc)
    ((MulChar.ringHomComp_ne_one_iff hinj).mpr ht) hct
  have hstar : star (jacobiSum c t) = jacobiSum c⁻¹ t⁻¹ := by
    simp [jacobiSum, star_sum, star_mul, MulChar.star_apply', mul_comm]
  rw [← hstar] at hJ
  have hnorm := Zsqrtd.norm_eq_mul_conj (jacobiSum χ θ)
  apply_fun GaussianInt.toComplex at hnorm
  rw [map_intCast, map_mul, ← jacobiSum_ringHomComp] at hnorm
  change ((jacobiSum χ θ).norm : ℂ) = jacobiSum c t *
    (↑(star (jacobiSum χ θ)) : ℂ) at hnorm
  rw [GaussianInt.toComplex_star, ← jacobiSum_ringHomComp] at hnorm
  change ((jacobiSum χ θ).norm : ℂ) = jacobiSum c t * star (jacobiSum c t) at hnorm
  exact_mod_cast hnorm.trans hJ

end Characters

def negativeIndex (z : GaussianInt) : ℕ := if z.re + z.im = -1 then 1 else 0

def imaginaryIndex (z : GaussianInt) : ℕ := if z.re = 0 then 1 else 0

lemma unit_statistics (z : GaussianInt) (hz : IsUnit z) :
    z = (-1) ^ negativeIndex z * ii ^ imaginaryIndex z ∧
      z.re + z.im = 1 - 2 * (negativeIndex z : ℤ) ∧
      z.im % 2 = (imaginaryIndex z : ℤ) % 2 := by
  rcases gauss_unit_cases hz with rfl | rfl | rfl | rfl <;>
    norm_num [negativeIndex, imaginaryIndex]

lemma collection_statistics {X : Type*} (s : Finset X) (f : X → GaussianInt)
    (hf : ∀ x ∈ s, IsUnit (f x)) :
    (∏ x ∈ s, f x) = (-1) ^ (∑ x ∈ s, negativeIndex (f x)) *
      ii ^ (∑ x ∈ s, imaginaryIndex (f x)) ∧
    (∑ x ∈ s, f x).re + (∑ x ∈ s, f x).im =
      (s.card : ℤ) - 2 * ((∑ x ∈ s, negativeIndex (f x) : ℕ) : ℤ) ∧
    (∑ x ∈ s, f x).im % 2 = ((∑ x ∈ s, imaginaryIndex (f x) : ℕ) : ℤ) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    obtain ⟨hp, hs, hi⟩ := ih (fun y hy => hf y (mem_insert_of_mem hy))
    obtain ⟨hxp, hxs, hxi⟩ := unit_statistics (f x) (hf x (mem_insert_self _ _))
    simp only [prod_insert hx, sum_insert hx, card_insert_of_notMem hx, Nat.cast_add,
      Nat.cast_one, Zsqrtd.re_add, Zsqrtd.im_add, pow_add]
    refine ⟨?_, by omega, by omega⟩
    conv_lhs =>
      rw [hxp, hp]
    ac_rfl

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def punctured (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  univ \ {0, 1}

lemma mem_punctured {x : F} : x ∈ punctured F ↔ x ≠ 0 ∧ x ≠ 1 := by
  simp [punctured]

lemma punctured_card : (punctured F).card = Fintype.card F - 2 := by
  rw [punctured, card_sdiff_of_subset (subset_univ _), card_univ, card_pair zero_ne_one]

lemma prod_punctured : ∏ x ∈ punctured F, x = (-1 : F) := by
  have h1 : (1 : F) ∈ univ.erase 0 := by simp
  have hD : punctured F = (univ.erase 0).erase 1 := by
    ext x
    simp [mem_punctured, and_comm]
  have hh : (∏ x ∈ punctured F, x) = ∏ x ∈ univ.erase (0 : F), x := by
    simpa [hD] using prod_erase_mul (univ.erase (0 : F)) (fun x : F => x) h1
  rw [hh]
  have heq : (∏ x : Fˣ, (x : F)) = ∏ x ∈ univ.erase (0 : F), x := by
    refine prod_bij (fun x _ => (x : F)) ?_ ?_ ?_ ?_
    · intro x _
      simp [Units.ne_zero x]
    · intro x _ y _ hxy
      exact Units.ext hxy
    · intro x hx
      exact ⟨Units.mk0 x (mem_erase.mp hx).1, mem_univ _, rfl⟩
    · intro x _
      rfl
  rw [← heq]
  change (∏ x : Fˣ, Units.coeHom F x) = -1
  rw [← map_prod, FiniteField.prod_univ_units_id_eq_neg_one]
  simp

lemma prod_punctured_sub : ∏ x ∈ punctured F, (1 - x) = (-1 : F) := by
  rw [← prod_punctured]
  refine prod_bij (fun x _ => 1 - x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h0, h1⟩ := mem_punctured.mp hx
    exact mem_punctured.mpr ⟨sub_ne_zero.mpr h1.symm, by
      intro h
      exact h0 (by linear_combination -h)⟩
  · intro x _ y _ h
    linear_combination -h
  · intro y hy
    obtain ⟨h0, h1⟩ := mem_punctured.mp hy
    exact ⟨1 - y, mem_punctured.mpr ⟨sub_ne_zero.mpr h1.symm, by
      intro h
      exact h0 (by linear_combination -h)⟩, by ring⟩
  · intro _ _
    rfl

lemma sum_punctured_quadratic (hF : ringChar F ≠ 2) :
    ∑ x ∈ punctured F, quadraticChar F x = -1 := by
  rw [punctured, sum_sdiff_eq_sub (subset_univ _), quadraticChar_sum_zero hF,
    sum_pair zero_ne_one, quadraticChar_zero, map_one]
  norm_num

lemma eta_at_neg_one {χ : MulChar F GaussianInt} {d : ℕ}
    (hc : χ ^ 2 = eta F) (hn : χ (-1) = (-1) ^ d) : eta F (-1) = 1 := by
  rw [← hc, χ.pow_apply' two_ne_zero, hn, ← pow_mul, mul_comm d 2, pow_mul]
  simp

lemma imaginary_index_term {χ : MulChar F GaussianInt} (hc : χ ^ 2 = eta F)
    {x : F} (hx : x ∈ punctured F) :
    2 * (imaginaryIndex (χ x * eta F (1 - x)) : ℤ) = 1 - quadraticChar F x := by
  obtain ⟨h0, h1⟩ := mem_punctured.mp hx
  have hx_unit : IsUnit (χ x) := (isUnit_iff_ne_zero.mpr h0).map χ
  have hsq : χ x ^ 2 = (quadraticChar F x : GaussianInt) := by
    rw [← χ.pow_apply' two_ne_zero, hc, eta_apply]
  have hr := congrArg Zsqrtd.re hsq
  have hy := quadraticChar_dichotomy (F := F) (sub_ne_zero.mpr h1.symm)
  rcases gauss_unit_cases hx_unit with hχ | hχ | hχ | hχ <;> rcases hy with hη | hη <;>
    simp [hχ, eta_apply, hη] at hr ⊢ <;>
    norm_num [imaginaryIndex, Zsqrtd.re_mul] <;> omega

/-- The product of the unit summands determines the parity of their negative signs. -/
lemma jacobi_primary {χ : MulChar F GaussianInt} {d : ℕ} (hF : ringChar F ≠ 2)
    (hcard : Fintype.card F = 4 * d + 1) (hd : 0 < d)
    (hc : χ ^ 2 = eta F) (hn : χ (-1) = (-1) ^ d) :
    (jacobiSum χ (eta F)).im % 2 = 0 ∧
      ((jacobiSum χ (eta F)).re + (jacobiSum χ (eta F)).im) % 4 = 3 := by
  let f (x : F) := χ x * eta F (1 - x)
  let s := punctured F
  let a := ∑ x ∈ s, negativeIndex (f x)
  let b := ∑ x ∈ s, imaginaryIndex (f x)
  have hs : (s.card : ℤ) = 4 * (d : ℤ) - 1 := by
    dsimp [s]
    rw [punctured_card, hcard]
    omega
  have hU : ∀ x ∈ s, IsUnit (f x) := by
    intro x hx
    obtain ⟨h0, h1⟩ := mem_punctured.mp hx
    exact ((isUnit_iff_ne_zero.mpr h0).map χ).mul
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h1.symm)).map (eta F))
  have hb : b = 2 * d := by
    have hsum : 2 * (b : ℤ) =
      (s.card : ℤ) - ∑ x ∈ s, quadraticChar F x := by
      calc
        2 * (b : ℤ) = ∑ x ∈ s, 2 * (imaginaryIndex (f x) : ℤ) := by
          simp only [b, Nat.cast_sum, mul_sum]
        _ = ∑ x ∈ s, (1 - quadraticChar F x) :=
          sum_congr rfl (fun x hx => imaginary_index_term hc hx)
        _ = _ := by simp [sum_sub_distrib]
    rw [sum_punctured_quadratic hF, hs] at hsum
    omega
  obtain ⟨hp, hsum, him⟩ := collection_statistics s f hU
  change (∏ x ∈ s, f x) = (-1)^a * ii^b at hp
  change (∑ x ∈ s, f x).re + (∑ x ∈ s, f x).im = (s.card : ℤ) - 2 * a at hsum
  change (∑ x ∈ s, f x).im % 2 = (b : ℤ) % 2 at him
  have hprod : (∏ x ∈ s, f x) = (-1)^d := by
    dsimp [s, f]
    rw [prod_mul_distrib, ← map_prod, ← map_prod, prod_punctured, prod_punctured_sub,
      eta_at_neg_one hc hn, mul_one, hn]
  have hpa : (-1 : GaussianInt) ^ a = 1 := by
    rw [hprod, hb, pow_mul, ii_sq] at hp
    exact mul_right_cancel₀ (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero))
      (by simpa using hp.symm)
  have ha : a % 2 = 0 := by
    rcases Nat.even_or_odd a with he | ho
    · exact Nat.even_iff.mp he
    · rw [ho.neg_one_pow] at hpa
      exact ((by decide : (-1 : GaussianInt) ≠ 1) hpa).elim
  rw [jacobiSum_eq_sum_sdiff]
  change (∑ x ∈ s, f x).im % 2 = 0 ∧
    ((∑ x ∈ s, f x).re + (∑ x ∈ s, f x).im) % 4 = 3
  rw [hb] at him
  constructor <;> omega

end FiniteField

lemma re_sum {X : Type*} (s : Finset X) (g : X → GaussianInt) :
    (∑ x ∈ s, g x).re = ∑ x ∈ s, (g x).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [hx, ih]

lemma quartic_times_quadratic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {χ : MulChar F GaussianInt} (hc : χ ^ 2 = eta F) (x : F) :
    χ x * eta F x = star (χ x) := by
  have hsq : χ x ^ 2 = eta F x := by rw [← hc, χ.pow_apply' two_ne_zero]
  by_cases hx : x = 0
  · simp [hx, MulChar.map_zero]
  · have hu : IsUnit (χ x) := ((isUnit_iff_ne_zero).mpr hx).map χ
    rcases gauss_unit_cases hu with h | h | h | h <;>
      rw [← hsq, h] <;>
      simp [ii, pow_two, Zsqrtd.ext_iff, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.star_mk]

section Trace

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Group the point-count character sum by the square of the input. -/
lemma gaussian_trace (hF : ringChar F ≠ 2) {χ : MulChar F GaussianInt}
    (hc : χ ^ 2 = eta F) (hχ : χ (-4) = 1) :
    ∑ x : F, eta F (x ^ 3 + 4 * x) = jacobiSum χ (eta F) + star (jacobiSum χ (eta F)) := by
  classical
  let g (x : F) := eta F (x ^ 3 + 4 * x)
  have hfiber (y : F) :
      ∑ x ∈ (univ.filter (fun x : F => x ^ 2 = y)), g x =
        (χ y + star (χ y)) * eta F (y + 4) := by
    let fiber := univ.filter (fun x : F => x ^ 2 = y)
    have hpoint (x : F) (hx : x ∈ fiber) : g x = χ y * eta F (y + 4) := by
      have he : x ^ 2 = y := (mem_filter.mp hx).2
      have hχx : eta F x = χ (x ^ 2) := by
        rw [← hc, χ.pow_apply' two_ne_zero, map_pow]
      dsimp [g]
      rw [show x ^ 3 + 4 * x = x * (x ^ 2 + 4) by ring, map_mul, hχx, he]
    have hcard : (fiber.card : ℤ) = quadraticChar F y + 1 :=
      by simpa [fiber, Set.toFinset_ofPred] using quadraticChar_card_sqrts hF y
    change ∑ x ∈ fiber, g x = _
    rw [sum_congr rfl hpoint, sum_const, nsmul_eq_mul]
    have hcardG := congrArg (Int.castRingHom GaussianInt) hcard
    simp only [map_natCast, map_add, map_one] at hcardG
    change (fiber.card : GaussianInt) = (quadraticChar F y : GaussianInt) + 1 at hcardG
    rw [hcardG, ← eta_apply, ← quartic_times_quadratic hc y]
    ring
  have hS : ∑ x : F, g x = ∑ y : F, (χ y + star (χ y)) * eta F (y + 4) := by
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset F)) (t := univ)
      (g := fun x : F => x ^ 2) (fun _ _ => mem_univ _) g]
    exact sum_congr rfl (fun y _ => hfiber y)
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = (2 : F) ^ 2 by norm_num]
    exact pow_ne_zero _ (Ring.two_ne_zero hF)
  have hη4 : eta F 4 = 1 := by
    rw [eta_apply, show (4 : F) = (2 : F) ^ 2 by norm_num,
      quadraticChar_sq_one' (Ring.two_ne_zero hF), Int.cast_one]
  have hchange :
      ∑ y : F, (χ y + star (χ y)) * eta F (y + 4) =
        ∑ u : F, (χ u + star (χ u)) * eta F (1 - u) := by
    let v (y : F) := (χ y + star (χ y)) * eta F (y + 4)
    change ∑ y : F, v y = _
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ (-4 : F) (neg_ne_zero.mpr h4)) v]
    refine sum_congr rfl (fun u _ => ?_)
    change (χ ((-4) * u) + star (χ ((-4) * u))) * eta F ((-4) * u + 4) = _
    rw [map_mul χ, hχ, one_mul, show (-4 : F) * u + 4 = 4 * (1 - u) by ring,
      map_mul (eta F), hη4, one_mul]
  rw [hS, hchange]
  simp only [jacobiSum, star_sum, star_mul, add_mul, sum_add_distrib]
  congr 1
  refine sum_congr rfl (fun x _ => ?_)
  have hs : star (eta F (1 - x)) = eta F (1 - x) := by
    rcases eta_quadratic (F := F) (1 - x) with h | h | h <;> simp [h]
  rw [hs, mul_comm]

end Trace

lemma prime_of_gauss_norm {z : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hN : z.norm = p) : Prime z := by
  have hP : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  apply irreducible_iff_prime.mp
  refine ⟨?_, ?_⟩
  · intro hz
    have h := (Zsqrtd.norm_eq_one_iff' (by decide) z).mpr hz
    exact hp.ne_one (by exact_mod_cast hN.symm.trans h)
  · intro a b hz
    have hmul : (p : ℤ) = a.norm * b.norm := by rw [← hN, hz, Zsqrtd.norm_mul]
    simpa only [Zsqrtd.isUnit_iff_norm_isUnit] using hP.irreducible.isUnit_or_isUnit hmul

lemma gauss_components_of_dvd {z w : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hz : z.norm = p) (hw : w.norm = p) (hzi : z.im % 2 = 0) (hwr : w.re % 2 = 1)
    (h : z ∣ w) :
    (z.re = w.re ∨ z.re = -w.re) ∧ (z.im = w.im ∨ z.im = -w.im) := by
  obtain ⟨u, hu⟩ := h
  have huN : u.norm = 1 := by
    have h := hw
    rw [hu, Zsqrtd.norm_mul, hz] at h
    exact mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
      (by simpa using h)
  have huU := (Zsqrtd.norm_eq_one_iff' (by decide) u).mp huN
  have hr := congrArg Zsqrtd.re hu
  have hi := congrArg Zsqrtd.im hu
  rcases gauss_unit_cases huU with h | h | h | h <;>
    norm_num [h, Zsqrtd.re_mul, Zsqrtd.im_mul] at hr hi <;> omega

lemma gaussian_real_negative {p A B : ℕ} (hp : p.Prime) (hAB : p = A ^ 2 + B ^ 2)
    (hA : A % 2 = 1) (hB : B % 2 = 0) (hs : (A + B) % 4 = 1)
    {z : GaussianInt} (hz : z.norm = p) (hzi : z.im % 2 = 0)
    (hzm : (z.re + z.im) % 4 = 3) : z.re = -(A : ℤ) := by
  let w : GaussianInt := ⟨A, B⟩
  have hw : w.norm = p := by
    simp [w, Zsqrtd.norm_def]
    exact_mod_cast (by simpa [pow_two] using hAB.symm : A * A + B * B = p)
  have hprime := prime_of_gauss_norm hp hz
  have hwMul : w * star w = z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, ← Zsqrtd.norm_eq_mul_conj, hw, hz]
  have hdvd : z ∣ w ∨ z ∣ star w :=
    hprime.dvd_mul.mp ⟨star z, hwMul⟩
  have hodd : w.re % 2 = 1 := by
    change ((A : ℤ) % 2) = 1
    exact_mod_cast hA
  have hcases : (z.re = (A : ℤ) ∨ z.re = -(A : ℤ)) ∧
        (z.im = (B : ℤ) ∨ z.im = -(B : ℤ)) := by
    rcases hdvd with h | h
    · exact gauss_components_of_dvd hp hz hw hzi hodd h
    · have hh := gauss_components_of_dvd hp hz
        (by rw [Zsqrtd.norm_conj, hw] : (star w).norm = p) hzi
        (by simpa using hodd : (star w).re % 2 = 1) h
      simpa [w, or_comm] using hh
  have hB' : (B : ℤ) % 2 = 0 := by exact_mod_cast hB
  have hs' : ((A : ℤ) + B) % 4 = 1 := by exact_mod_cast hs
  rcases hcases with ⟨hr | hr, hi | hi⟩ <;> omega

section PointCount

variable {p : ℕ} [Fact p.Prime]

def fieldSolutions (q : ℕ) [NeZero q] : Finset (ZMod q × ZMod q) :=
  univ.filter (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + 4 * xy.1)

lemma mem_fieldSolutions {xy : ZMod p × ZMod p} :
    xy ∈ fieldSolutions p ↔ xy.2 ^ 2 = xy.1 ^ 3 + 4 * xy.1 := by simp [fieldSolutions]

lemma residue_condition (x y : ℕ) :
    (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + 4 * (x : ZMod p) ↔
      y ^ 2 % p = (x ^ 3 + 4 * x) % p := by
  exact_mod_cast ZMod.natCast_eq_natCast_iff' (y ^ 2) (x ^ 3 + 4 * x) p

lemma count_to_field : OMA.S_oeis_a279392.numSol p = (fieldSolutions p).card := by
  unfold OMA.S_oeis_a279392.numSol
  refine card_bij (fun xy _ => ((xy.1 : ZMod p), (xy.2 : ZMod p))) ?_ ?_ ?_
  · intro xy hx
    exact mem_fieldSolutions.mpr ((residue_condition _ _).mpr (mem_filter.mp hx).2)
  · intro xy hx zw hz he
    have hxy := mem_product.mp (mem_filter.mp hx).1
    have hzw := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨hh1, hh2⟩ := Prod.mk.inj he
    apply Prod.ext
    · apply_fun ZMod.val at hh1
      simpa [ZMod.val_natCast_of_lt (mem_range.mp hxy.1),
        ZMod.val_natCast_of_lt (mem_range.mp hzw.1)] using hh1
    · apply_fun ZMod.val at hh2
      simpa [ZMod.val_natCast_of_lt (mem_range.mp hxy.2),
        ZMod.val_natCast_of_lt (mem_range.mp hzw.2)] using hh2
  · intro xy hxy
    refine ⟨(xy.1.val, xy.2.val), ?_, by simp⟩
    have h := mem_fieldSolutions.mp hxy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (ZMod.val_lt _),
      mem_range.mpr (ZMod.val_lt _)⟩, (residue_condition _ _).mp ?_⟩
    simpa using h

lemma fiber_solution_card (x : ZMod p) :
    ((fieldSolutions p).filter (fun xy => xy.1 = x)).card =
      (univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 4 * x)).card := by
  refine card_bij (fun xy _ => xy.2) ?_ ?_ ?_
  · intro xy hxy
    have hx := (mem_filter.mp hxy).2
    have hy := mem_fieldSolutions.mp (mem_filter.mp hxy).1
    exact mem_filter.mpr ⟨mem_univ _, by simpa [hx] using hy⟩
  · intro xy hxy zw hzw h
    exact Prod.ext ((mem_filter.mp hxy).2.trans (mem_filter.mp hzw).2.symm) h
  · intro y hy
    exact ⟨(x, y), mem_filter.mpr
      ⟨mem_fieldSolutions.mpr (mem_filter.mp hy).2, rfl⟩, rfl⟩

lemma count_via_character (hp2 : p ≠ 2) :
    (OMA.S_oeis_a279392.numSol p : ℤ) =
      (p : ℤ) + ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + 4 * x) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [count_to_field, card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := (univ : Finset (ZMod p))) (fun _ _ => mem_univ _), Nat.cast_sum]
  simp_rw [fiber_solution_card]
  have hterm (x : ZMod p) :
      ((univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 4 * x)).card : ℤ) =
      quadraticChar (ZMod p) (x ^ 3 + 4 * x) + 1 := by
    simpa [Set.toFinset_ofPred] using
      quadraticChar_card_sqrts hchar (x ^ 3 + 4 * x)
  simp_rw [hterm, sum_add_distrib]
  simp [ZMod.card, add_comm]

end PointCount

theorem defect_positive (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1)
    (A B : ℕ) (hAB : p = A ^ 2 + B ^ 2) (hA : A % 2 = 1) (hB : B % 2 = 0)
    (hs : (A + B) % 4 = 1) : 0 < (p : ℤ) - (OMA.S_oeis_a279392.numSol p : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let F := ZMod p
  let d := p / 4
  have h2p : 2 ≤ p := hp.two_le
  have hp2 : p ≠ 2 := by omega
  have hc2 : ringChar F ≠ 2 := by simpa [F, ZMod.ringChar_zmod_n] using hp2
  have hc0 : ringChar F ≠ 0 := by simpa [F, ZMod.ringChar_zmod_n] using hp.ne_zero
  have hd : 0 < d := by dsimp [d]; omega
  have hcard : Fintype.card F = 4 * d + 1 := by simp [F, ZMod.card, d]; omega
  obtain ⟨χ, hχ, he, hneg, hfour⟩ := quartic_structure hc2 hd hcard
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    simp at hχ
  have hχe : χ * eta F ≠ 1 := by
    rw [← he, ← pow_succ']
    intro h
    have hh := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at hh
    norm_num at hh
  have hnorm := jacobi_norm hc0 hχ1 (eta_nontrivial hc2) hχe
  have hnorm' : (jacobiSum χ (eta F)).norm = (p : ℤ) := by
    simpa [F, ZMod.card] using hnorm
  obtain ⟨hEven, hPrimary⟩ := jacobi_primary hc2 hcard hd he hneg
  have hSign := gaussian_real_negative hp hAB hA hB hs hnorm' hEven hPrimary
  have hTrace := congrArg Zsqrtd.re (gaussian_trace hc2 he hfour)
  simp only [re_sum, Zsqrtd.re_add, Zsqrtd.re_star, eta_apply, Zsqrtd.re_intCast] at hTrace
  have hCount := count_via_character hp2
  change ∑ x : F, quadraticChar F (x ^ 3 + 4 * x) =
    (jacobiSum χ (eta F)).re + (jacobiSum χ (eta F)).re at hTrace
  change (OMA.S_oeis_a279392.numSol p : ℤ) =
    (p : ℤ) + ∑ x : F, quadraticChar F (x ^ 3 + 4 * x) at hCount
  omega

end OMA.X_oeis_a279392


theorem OMA.solution : type_of% @OMA.S_oeis_a279392.main := by
  intro p hp h4 A B hAB hA hB hs _
  exact OMA.X_oeis_a279392.defect_positive p hp h4 A B hAB hA hB hs
