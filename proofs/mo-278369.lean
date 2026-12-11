import OMAStatements.S_mo_278369
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open OMA.S_mo_278369

namespace OMA.Mo278369

variable {F : Type*} [Field F] (D : DiscreteValField F)

private theorem val_one : D.v 1 = 0 := by
  have h := D.v_mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

private theorem val_inv {x : F} (hx : x ≠ 0) : D.v x⁻¹ = -D.v x := by
  have h := D.v_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, val_one] at h
  omega

private theorem val_pow {x : F} (hx : x ≠ 0) (n : ℕ) :
    D.v (x ^ n) = (n : ℤ) * D.v x := by
  induction n with
  | zero => simp [val_one]
  | succ n ih =>
    rw [pow_succ, D.v_mul _ _ (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

private theorem val_tpow (n : ℕ) : D.v (D.t ^ n) = (n : ℤ) := by
  rw [val_pow D D.t_ne_zero, D.v_t, mul_one]

private theorem val_sq {x : F} (hx : x ≠ 0) : D.v (x ^ 2) = 2 * D.v x := by
  simpa using val_pow D hx 2

private theorem int_mul {x y : F} (hx : isInt D x) (hy : isInt D y) :
    isInt D (x * y) := by
  by_cases x0 : x = 0
  · exact Or.inl (by simp [x0])
  by_cases y0 : y = 0
  · exact Or.inl (by simp [y0])
  exact Or.inr (by
    rw [D.v_mul _ _ x0 y0]
    exact add_nonneg (hx.resolve_left x0) (hy.resolve_left y0))

private theorem int_add {x y : F} (hx : isInt D x) (hy : isInt D y) :
    isInt D (x + y) := by
  by_cases x0 : x = 0
  · simpa [x0] using hy
  by_cases y0 : y = 0
  · simpa [y0] using hx
  by_cases h : x + y = 0
  · exact Or.inl h
  refine Or.inr (le_trans ?_ (D.v_add_ge _ _ x0 y0 h))
  exact le_min (hx.resolve_left x0) (hy.resolve_left y0)

private theorem int_tpow (n : ℕ) : isInt D (D.t ^ n) :=
  Or.inr (by rw [val_tpow]; exact Int.natCast_nonneg n)

private theorem val_prod {ι : Type*} (s : Finset ι) (f : ι → F)
    (hf : ∀ i, f i ≠ 0) : D.v (∏ i ∈ s, f i) = ∑ i ∈ s, D.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      D.v_mul _ _ (hf i) (Finset.prod_ne_zero_iff.mpr fun j _ => hf j), ih]

private theorem int_det {r : ℕ} {A : Matrix (Fin r) (Fin r) F}
    (hA : isIntMat D A) : isInt D A.det := by
  classical
  rw [Matrix.det_apply']
  generalize (Finset.univ : Finset (Equiv.Perm (Fin r))) = s
  induction s using Finset.induction_on with
  | empty => simp [isInt]
  | insert p s hp ih =>
    rw [Finset.sum_insert hp]
    refine int_add D (int_mul D ?_ ?_) ih
    · rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
      · simp [h, isInt, val_one]
      · simp [h, isInt, D.v_neg 1 one_ne_zero, val_one]
    · generalize (Finset.univ : Finset (Fin r)) = u
      induction u using Finset.induction_on with
      | empty => simp [isInt, val_one]
      | insert i u hi ih' =>
        rw [Finset.prod_insert hi]
        exact int_mul D (hA _ _) ih'

private theorem det_unit {r : ℕ} {U V : Matrix (Fin r) (Fin r) F}
    (hU : isIntMat D U) (hV : isIntMat D V) (h : U * V = 1) :
    U.det ≠ 0 ∧ D.v U.det = 0 := by
  have hmul : U.det * V.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hu : U.det ≠ 0 := by intro hz; simp [hz] at hmul
  have hv : V.det ≠ 0 := by intro hz; simp [hz] at hmul
  have hu' := (int_det D hU).resolve_left hu
  have hv' := (int_det D hV).resolve_left hv
  have hh := D.v_mul _ _ hu hv
  rw [hmul, val_one] at hh
  exact ⟨hu, by omega⟩

private theorem part1 : Part1 := by
  intro F _ D r G hG
  have gram (A : Matrix (Fin r) (Fin r) F) (hA : A.det ≠ 0) :
      (A.transpose * G * A).det = A.det ^ 2 * G.det ∧
      (A.transpose * G * A).det ≠ 0 ∧
      D.v (A.transpose * G * A).det - D.v G.det = 2 * D.v A.det := by
    have he : (A.transpose * G * A).det = A.det ^ 2 * G.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    refine ⟨he, he ▸ mul_ne_zero (pow_ne_zero _ hA) hG, ?_⟩
    rw [he, D.v_mul _ _ (pow_ne_zero _ hA) hG, val_sq D hA]
    omega
  refine ⟨gram, ?_, ?_, ?_⟩
  · intro U V hU hV h
    obtain ⟨hu, hv⟩ := det_unit D hU hV h
    have hh := (gram U hu).2.2
    exact ⟨hu, hv, by omega⟩
  · intro A U Ui V Vi a hU hUi hUU hV hVi hVV hA
    obtain ⟨hu, huv⟩ := det_unit D hU hUi hUU
    obtain ⟨hv, hvv⟩ := det_unit D hV hVi hVV
    have hd : (Matrix.diagonal (fun i => D.t ^ a i)).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ D.t_ne_zero
    have he : A.det = (U.det * (Matrix.diagonal (fun i => D.t ^ a i)).det) * V.det := by
      rw [hA, Matrix.det_mul, Matrix.det_mul]
    have hn : A.det ≠ 0 := by
      rw [he]
      exact mul_ne_zero (mul_ne_zero hu hd) hv
    refine ⟨hn, ?_⟩
    rw [(gram A hn).2.2, he, D.v_mul _ _ (mul_ne_zero hu hd) hv,
      D.v_mul _ _ hu hd, huv, hvv, zero_add, add_zero, Matrix.det_diagonal,
      val_prod D Finset.univ _ (fun i => pow_ne_zero (a i) D.t_ne_zero)]
    simp only [val_tpow]
  · intros
    omega

private theorem commute (d : ℕ) (X : Mat2 F) :
    mul2 X (regElem D d) = mul2 (regElem D d) X ↔
      X.a = X.d ∧ X.b = X.c * D.t ^ d := by
  constructor
  · intro h
    have ha := congrArg Mat2.c h
    have hb := congrArg Mat2.a h
    exact ⟨by simpa [mul2, regElem, eq_comm] using ha,
      by simpa [mul2, regElem, mul_comm] using hb⟩
  · rintro ⟨ha, hb⟩
    cases X
    simp_all [mul2, regElem, mul_comm]

private theorem int_matrix (n : ℕ) (x z : F) :
    isIntMat2 D ⟨x, z * D.t ^ n, z, x⟩ ↔ isInt D x ∧ isInt D z := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2.1⟩
  · rintro ⟨hx, hz⟩
    exact ⟨hx, int_mul D hz (int_tpow D n), hz, hx⟩

private theorem val_lt_add {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : D.v a < D.v b) : a + b ≠ 0 ∧ D.v (a + b) = D.v a := by
  have hn : a + b ≠ 0 := by
    intro hz
    have he : a = -b := eq_neg_of_add_eq_zero_left hz
    have hv : D.v a = D.v b := by rw [he, D.v_neg _ hb]
    omega
  have hle := D.v_add_ge a b ha hb hn
  rw [min_eq_left (le_of_lt h)] at hle
  refine ⟨hn, le_antisymm ?_ hle⟩
  by_contra! hgt
  have he : a + b + -b = a := by ring
  have hh := D.v_add_ge (a + b) (-b) hn (neg_ne_zero.mpr hb) (by rwa [he])
  rw [he, D.v_neg _ hb] at hh
  exact (not_lt_of_ge hh) (lt_min hgt h)

private theorem killing_smul (d : ℕ) (c : F) :
    sl2Killing (smul2 c (regElem D d)) (smul2 c (regElem D d)) =
      (2 : F) ^ 3 * c ^ 2 * D.t ^ d := by
  simp [sl2Killing, tr2, mul2, smul2, regElem]
  ring

private theorem val_killing (h2 : (2 : F) ≠ 0) (hv2 : D.v 2 = 0)
    (d : ℕ) (c : F) (hc : c ≠ 0) :
    sl2Killing (smul2 c (regElem D d)) (smul2 c (regElem D d)) ≠ 0 ∧
    D.v (sl2Killing (smul2 c (regElem D d)) (smul2 c (regElem D d))) =
      2 * D.v c + (d : ℤ) := by
  have h3 := pow_ne_zero 3 h2
  have hc2 := pow_ne_zero 2 hc
  rw [killing_smul]
  refine ⟨mul_ne_zero (mul_ne_zero h3 hc2) (pow_ne_zero _ D.t_ne_zero), ?_⟩
  rw [D.v_mul _ _ (mul_ne_zero h3 hc2) (pow_ne_zero _ D.t_ne_zero),
    D.v_mul _ _ h3 hc2, val_pow D h2, hv2, mul_zero, zero_add, val_sq D hc, val_tpow]

private theorem part2 : Part2 := by
  intro F _ D h2 hv2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d _
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X
      rw [commute D]
      constructor
      · rintro ⟨ht, ha, hb⟩
        have hx : X.a = 0 := by
          have hh : (2 : F) * X.a = 0 := by
            rw [two_mul]
            simpa only [tr2, ← ha] using ht
          exact (mul_eq_zero.mp hh).resolve_left h2
        refine ⟨X.c, ?_⟩
        cases X
        simp_all [smul2, regElem]
      · rintro ⟨c, rfl⟩
        simp [smul2, regElem, tr2]
    · intro c
      have he : -det2 (smul2 c (regElem D d)) = c ^ 2 * D.t ^ d := by
        simp [det2, smul2, regElem]
        ring
      rw [he]
      by_cases hc : c = 0
      · simp [hc, isInt]
      · have hp := pow_ne_zero d D.t_ne_zero
        have hd : ((d / 2 : ℕ) : ℤ) = (d : ℤ) / 2 := by omega
        simp only [isInt, mul_ne_zero (pow_ne_zero 2 hc) hp, hc, false_or,
          D.v_mul _ _ (pow_ne_zero 2 hc) hp, val_sq D hc, val_tpow, hd]
        omega
    · intro c
      simpa [smul2, regElem, isIntMat2, isInt] using
        (int_matrix D d 0 c)
    · have hN : smul2 (1 : F) (regElem D d) = regElem D d := by
        simp [smul2, regElem]
      obtain ⟨hn, hvn⟩ := val_killing D h2 hv2 d 1 one_ne_zero
      rw [hN] at hn hvn
      rw [val_one, mul_zero, zero_add] at hvn
      have hp := pow_ne_zero (d / 2) D.t_ne_zero
      obtain ⟨he, hve⟩ := val_killing D h2 hv2 d _ (inv_ne_zero hp)
      rw [val_inv D hp, val_tpow] at hve
      exact ⟨hn, he, hvn, by omega, by omega⟩
  · intro d g _
    rw [commute D]
    constructor
    · rintro ⟨hd, ha, hb⟩
      have hg : g = ⟨g.a, g.c * D.t ^ d, g.c, g.a⟩ := by
        cases g
        simp_all [eq_comm]
      refine ⟨g.a, g.c, hg, ?_⟩
      conv at hd => lhs; rw [hg]
      convert hd using 1
      simp only [det2]
      ring
    · rintro ⟨x, z, rfl, h⟩
      refine ⟨?_, rfl, rfl⟩
      convert h using 1
      simp only [det2]
      ring
  · intro m x z h
    have result : x ≠ 0 ∧ D.v x = 0 ∧ (z = 0 ∨ -(m : ℤ) ≤ D.v z) := by
      by_cases hz : z = 0
      · have hx2 : x ^ 2 = 1 := by simpa [hz] using h
        have hx : x ≠ 0 := by intro hx; simp [hx] at hx2
        have hv := val_sq D hx
        rw [hx2, val_one] at hv
        exact ⟨hx, by omega, Or.inl hz⟩
      · let q := z ^ 2 * D.t ^ (2 * m + 1)
        have hq : q ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ D.t_ne_zero)
        have hvq : D.v q = 2 * D.v z + (2 * (m : ℤ) + 1) := by
          dsimp [q]
          rw [D.v_mul _ _ (pow_ne_zero _ hz) (pow_ne_zero _ D.t_ne_zero),
            val_sq D hz, val_tpow]
          push_cast
          ring
        have hxq : x ^ 2 = 1 + q := by
          change x ^ 2 - q = 1 at h
          exact sub_eq_iff_eq_add.mp h
        have hpos : 0 < D.v q := by
          by_contra! hle
          have hlt : D.v q < D.v (1 : F) := by rw [val_one]; omega
          obtain ⟨hn, hv⟩ := val_lt_add D hq one_ne_zero hlt
          rw [add_comm q 1, ← hxq] at hn hv
          have hx : x ≠ 0 := by intro he; simp [he] at hn
          rw [val_sq D hx] at hv
          omega
        obtain ⟨hn, hv⟩ := val_lt_add D one_ne_zero hq (by rwa [val_one])
        rw [← hxq] at hn hv
        have hx : x ≠ 0 := by intro he; simp [he] at hn
        rw [val_sq D hx, val_one] at hv
        exact ⟨hx, by omega, Or.inr (by omega)⟩
    obtain ⟨hx, hvx, hb⟩ := result
    have hxi : isInt D x := Or.inr (by omega)
    exact ⟨hx, hvx, hb, by rw [int_matrix, and_iff_right hxi]⟩
  · intro m x z h
    dsimp only
    let l := x + z * D.t ^ m
    change l ≠ 0 ∧ x - z * D.t ^ m = l⁻¹ ∧
      x = (l + l⁻¹) / 2 ∧ z * D.t ^ m = (l - l⁻¹) / 2 ∧ _
    have hlm : l * (x - z * D.t ^ m) = 1 := by
      rw [two_mul, pow_add] at h
      calc
        _ = x ^ 2 - z ^ 2 * (D.t ^ m * D.t ^ m) := by dsimp [l]; ring
        _ = 1 := h
    have hl : l ≠ 0 := by intro he; simp [he] at hlm
    have hi : x - z * D.t ^ m = l⁻¹ := (inv_eq_of_mul_eq_one_right hlm).symm
    have hx : x = (l + l⁻¹) / 2 := by
      rw [← hi]
      dsimp [l]
      field_simp
      ring
    have hz : z * D.t ^ m = (l - l⁻¹) / 2 := by
      rw [← hi]
      dsimp [l]
      field_simp
      ring
    have hzz : (l - l⁻¹) / (2 * D.t ^ m) = z := by
      rw [← hi]
      dsimp [l]
      field_simp [pow_ne_zero m D.t_ne_zero]
      ring
    refine ⟨hl, hi, hx, hz, ?_⟩
    change isIntMat2 D _ ↔ D.v l = 0 ∧ isInt D ((l - l⁻¹) / (2 * D.t ^ m))
    rw [hzz, int_matrix]
    constructor
    · rintro ⟨hxi, hzi⟩
      have hp := int_mul D hzi (int_tpow D m)
      have hn : isInt D (-(z * D.t ^ m)) := by
        rcases hp with he | he
        · exact Or.inl (by simp [he])
        · by_cases hh : z * D.t ^ m = 0
          · exact Or.inl (by simp [hh])
          · exact Or.inr (by rwa [D.v_neg _ hh])
      have hli : isInt D l := int_add D hxi hp
      have hii : isInt D l⁻¹ := by
        rw [← hi, sub_eq_add_neg]
        exact int_add D hxi hn
      have hv := hli.resolve_left hl
      have hvi := hii.resolve_left (inv_ne_zero hl)
      rw [val_inv D hl] at hvi
      exact ⟨by omega, hzi⟩
    · rintro ⟨hv, hzi⟩
      have hvl : isInt D l := Or.inr (by omega)
      have hvi : isInt D l⁻¹ := Or.inr (by rw [val_inv D hl, hv, neg_zero])
      have hvd : isInt D (2 : F)⁻¹ := Or.inr (by rw [val_inv D h2, hv2, neg_zero])
      refine ⟨?_, hzi⟩
      rw [hx, div_eq_mul_inv]
      exact int_mul D (int_add D hvl hvi) hvd

end OMA.Mo278369

theorem OMA.solution : type_of% @OMA.S_mo_278369.main :=
  ⟨OMA.Mo278369.part1, OMA.Mo278369.part2⟩
