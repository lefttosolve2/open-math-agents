import OMAStatements.S_mo_507808

namespace OMA.S_mo_507808.Disproof

open Polynomial MvPolynomial OMA.S_mo_507808

/-! ### Part 1: Base field `F = 𝔽₂(u, v)` and linear independence of `{1, u, v, uv}` over `F²` -/

private abbrev P2 : Type := MvPolynomial (Fin 2) (ZMod 2)
private abbrev F : Type := FractionRing P2

private noncomputable def U : P2 := MvPolynomial.X 0
private noncomputable def V : P2 := MvPolynomial.X 1

private noncomputable def u : F := algebraMap P2 F U
private noncomputable def v : F := algebraMap P2 F V

private lemma char2_add_self {R : Type*} [CommRing R] [CharP R 2] (x : R) : x + x = 0 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc x + x = (2 : R) * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma char2_sub_eq_add {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    x - y = x + y := by
  rw [sub_eq_add_neg, (eq_neg_of_add_eq_zero_left (char2_add_self y)).symm]

private lemma charP_two_of_injective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) [CharP A 2] : CharP B 2 := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff A 2 n]
  constructor
  · intro h
    apply hf
    rw [map_natCast, map_zero, h]
  · intro h
    rw [← map_natCast f n, h, map_zero]

private lemma charP_two_of_injective_domain {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Injective f) [CharP B 2] : CharP A 2 := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff B 2 n]
  constructor
  · intro h
    rw [← map_natCast f n, h, map_zero]
  · intro h
    apply hf
    rw [map_natCast, map_zero, h]

private lemma char2_add_sq {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  calc (x + y) ^ 2 = x ^ 2 + (2 : R) * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + 0 * (x * y) + y ^ 2 := by rw [h2]
    _ = x ^ 2 + y ^ 2 := by ring

private lemma mvpoly_sq_coeff_even (p : P2) (s : Fin 2 →₀ ℕ) :
    (p ^ 2).coeff (2 • s) = p.coeff s := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    have hr : r ^ 2 = r := by fin_cases r <;> rfl
    rw [sq, MvPolynomial.monomial_mul, ← sq, hr, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
    have heq : d + d = 2 • s ↔ d = s := by
      constructor
      · intro h
        ext i
        have hi := DFunLike.congr_fun h i
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
        omega
      · intro h
        subst h
        ext i
        simp [two_mul]
    simp [heq]
  | add p q hp hq =>
    rw [char2_add_sq, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]

private lemma mvpoly_sq_coeff_odd (p : P2) (m : Fin 2 →₀ ℕ) (hodd : m 0 % 2 = 1 ∨ m 1 % 2 = 1) :
    (p ^ 2).coeff m = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [sq, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
    rw [if_neg]
    intro h
    rcases hodd with h0 | h1
    · have hi := DFunLike.congr_fun h 0
      simp only [Finsupp.coe_add, Pi.add_apply] at hi
      omega
    · have hi := DFunLike.congr_fun h 1
      simp only [Finsupp.coe_add, Pi.add_apply] at hi
      omega
  | add p q hp hq =>
    rw [char2_add_sq, MvPolynomial.coeff_add, hp, hq, add_zero]

private lemma coeff_X_mul_aux (i : Fin 2) (p : P2) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.X i * p).coeff m =
      if 1 ≤ m i then p.coeff (m - Finsupp.single i 1) else 0 := by
  have hle : Finsupp.single i 1 ≤ m ↔ 1 ≤ m i := by
    constructor
    · intro h; simpa using h i
    · intro h j
      by_cases hj : j = i
      · subst hj; simpa using h
      · simp [Ne.symm hj]
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
  simp [hle]

private lemma mvpoly_sq_indep (a b c d : P2)
    (h : a ^ 2 + U * b ^ 2 + V * c ^ 2 + U * V * d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hUV : ∀ (p : P2) (m : Fin 2 →₀ ℕ),
      (U * p).coeff m = if 1 ≤ m 0 then p.coeff (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) else 0 :=
    fun p m => coeff_X_mul_aux 0 p m
  have hVV : ∀ (p : P2) (m : Fin 2 →₀ ℕ),
      (V * p).coeff m = if 1 ≤ m 1 then p.coeff (m - Finsupp.single (1 : Fin 2) (1 : ℕ)) else 0 :=
    fun p m => coeff_X_mul_aux 1 p m
  have hUVmul : ∀ (p : P2) (m : Fin 2 →₀ ℕ),
      (U * V * p).coeff m =
        if 1 ≤ m 0 ∧ 1 ≤ m 1 then
          p.coeff (m - Finsupp.single (0 : Fin 2) (1 : ℕ) - Finsupp.single (1 : Fin 2) (1 : ℕ)) else 0 := by
    intro p m
    rw [mul_assoc, hUV]
    by_cases h0 : 1 ≤ m 0
    · rw [if_pos h0, hVV]
      have h1eq : (m - Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = m 1 := by
        simp
      rw [h1eq]
      by_cases h1 : 1 ≤ m 1 <;> simp [h0, h1]
    · simp [h0]
  have h00 : ∀ s : Fin 2 →₀ ℕ, a.coeff s = 0 := by
    intro s
    have hc := congr_arg (fun q : P2 => q.coeff (2 • s)) h
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hc
    rw [mvpoly_sq_coeff_even, hUV, hVV, hUVmul] at hc
    have hb : (if 1 ≤ (2 • s) 0 then (b ^ 2).coeff (2 • s - Finsupp.single (0 : Fin 2) 1) else 0) = 0 := by
      split_ifs with h0
      · refine mvpoly_sq_coeff_odd b _ (Or.inl ?_)
        simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h0 ⊢
        omega
      · rfl
    have hc' : (if 1 ≤ (2 • s) 1 then (c ^ 2).coeff (2 • s - Finsupp.single (1 : Fin 2) 1) else 0) = 0 := by
      split_ifs with h1
      · refine mvpoly_sq_coeff_odd c _ (Or.inr ?_)
        simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h1 ⊢
        omega
      · rfl
    have hd : (if 1 ≤ (2 • s) 0 ∧ 1 ≤ (2 • s) 1 then
        (d ^ 2).coeff (2 • s - Finsupp.single (0 : Fin 2) 1 - Finsupp.single (1 : Fin 2) 1) else 0) = 0 := by
      split_ifs with h01
      · refine mvpoly_sq_coeff_odd d _ (Or.inl ?_)
        simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
          Fin.reduceEq, ↓reduceIte, Nat.sub_zero] at h01 ⊢
        omega
      · rfl
    rw [hb, hc', hd] at hc
    simpa using hc
  have h10 : ∀ s : Fin 2 →₀ ℕ, b.coeff s = 0 := by
    intro s
    set m : Fin 2 →₀ ℕ := 2 • s + Finsupp.single (0 : Fin 2) 1
    have hc := congr_arg (fun q : P2 => q.coeff m) h
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hc
    have ha : (a ^ 2).coeff m = 0 := mvpoly_sq_coeff_odd a m (Or.inl (by simp [m]))
    have hm0 : 1 ≤ m 0 := by simp [m]
    have hmsub0 : m - Finsupp.single (0 : Fin 2) 1 = 2 • s := by
      ext i; fin_cases i <;> simp [m]
    have hb : (U * b ^ 2).coeff m = b.coeff s := by
      rw [hUV, if_pos hm0, hmsub0, mvpoly_sq_coeff_even]
    have hc' : (V * c ^ 2).coeff m = 0 := by
      rw [hVV]
      split_ifs with h1
      · refine mvpoly_sq_coeff_odd c _ (Or.inl ?_)
        simp [m]
      · rfl
    have hd : (U * V * d ^ 2).coeff m = 0 := by
      rw [hUVmul]
      split_ifs with h01
      · refine mvpoly_sq_coeff_odd d _ (Or.inr ?_)
        simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, add_zero, Nat.sub_zero] at h01 ⊢
        omega
      · rfl
    rw [ha, hb, hc', hd] at hc
    simpa using hc
  have h01 : ∀ s : Fin 2 →₀ ℕ, c.coeff s = 0 := by
    intro s
    set m : Fin 2 →₀ ℕ := 2 • s + Finsupp.single (1 : Fin 2) 1
    have hc := congr_arg (fun q : P2 => q.coeff m) h
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hc
    have ha : (a ^ 2).coeff m = 0 := mvpoly_sq_coeff_odd a m (Or.inr (by simp [m]))
    have hb : (U * b ^ 2).coeff m = 0 := by
      rw [hUV]
      split_ifs with h0
      · refine mvpoly_sq_coeff_odd b _ (Or.inr ?_)
        simp [m]
      · rfl
    have hm1 : 1 ≤ m 1 := by simp [m]
    have hmsub1 : m - Finsupp.single (1 : Fin 2) 1 = 2 • s := by
      ext i; fin_cases i <;> simp [m]
    have hc' : (V * c ^ 2).coeff m = c.coeff s := by
      rw [hVV, if_pos hm1, hmsub1, mvpoly_sq_coeff_even]
    have hd : (U * V * d ^ 2).coeff m = 0 := by
      rw [hUVmul]
      split_ifs with h01
      · refine mvpoly_sq_coeff_odd d _ (Or.inl ?_)
        simp only [m, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, add_zero, Nat.sub_zero] at h01 ⊢
        omega
      · rfl
    rw [ha, hb, hc', hd] at hc
    simpa using hc
  have h11 : ∀ s : Fin 2 →₀ ℕ, d.coeff s = 0 := by
    intro s
    set m : Fin 2 →₀ ℕ := 2 • s + Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1
    have hc := congr_arg (fun q : P2 => q.coeff m) h
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at hc
    have ha : (a ^ 2).coeff m = 0 := mvpoly_sq_coeff_odd a m (Or.inl (by simp [m]))
    have hb : (U * b ^ 2).coeff m = 0 := by
      rw [hUV]
      split_ifs with h0
      · refine mvpoly_sq_coeff_odd b _ (Or.inr ?_)
        simp [m]
      · rfl
    have hc' : (V * c ^ 2).coeff m = 0 := by
      rw [hVV]
      split_ifs with h1
      · refine mvpoly_sq_coeff_odd c _ (Or.inl ?_)
        simp [m]
      · rfl
    have hm01 : 1 ≤ m 0 ∧ 1 ≤ m 1 := by simp [m]
    have hmsub : m - Finsupp.single (0 : Fin 2) 1 - Finsupp.single (1 : Fin 2) 1 = 2 • s := by
      ext i; fin_cases i <;> simp [m]
    have hd : (U * V * d ^ 2).coeff m = d.coeff s := by
      rw [hUVmul, if_pos hm01, hmsub, mvpoly_sq_coeff_even]
    rw [ha, hb, hc', hd] at hc
    simpa using hc
  refine ⟨MvPolynomial.ext _ _ fun s => by simp [h00 s],
          MvPolynomial.ext _ _ fun s => by simp [h10 s],
          MvPolynomial.ext _ _ fun s => by simp [h01 s],
          MvPolynomial.ext _ _ fun s => by simp [h11 s]⟩

private instance : CharP F 2 :=
  charP_two_of_injective (algebraMap P2 F) (IsFractionRing.injective P2 F)

private lemma frac_sq_indep (a b c d : F)
    (h : a ^ 2 + u * b ^ 2 + v * c ^ 2 + u * v * d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨⟨na, da⟩, ha⟩ := IsLocalization.surj (nonZeroDivisors P2) a
  obtain ⟨⟨nb, db⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors P2) b
  obtain ⟨⟨nc, dc⟩, hc⟩ := IsLocalization.surj (nonZeroDivisors P2) c
  obtain ⟨⟨nd, dd⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors P2) d
  set D : P2 := da.1 * db.1 * dc.1 * dd.1
  have hD_ne : D ≠ 0 := by
    have hda : da.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp da.2
    have hdb : db.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp db.2
    have hdc : dc.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp dc.2
    have hdd : dd.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp dd.2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hda hdb) hdc) hdd
  set pa : P2 := na * (db.1 * dc.1 * dd.1)
  set pb : P2 := nb * (da.1 * dc.1 * dd.1)
  set pc : P2 := nc * (da.1 * db.1 * dd.1)
  set pd : P2 := nd * (da.1 * db.1 * dc.1)
  have hpa : a * algebraMap P2 F D = algebraMap P2 F pa := by
    dsimp only [D, pa]
    simp only [map_mul]
    calc a * (algebraMap P2 F da.1 * algebraMap P2 F db.1 * algebraMap P2 F dc.1 * algebraMap P2 F dd.1)
        = (a * algebraMap P2 F da.1) * (algebraMap P2 F db.1 * algebraMap P2 F dc.1 * algebraMap P2 F dd.1) := by ring
      _ = algebraMap P2 F na * (algebraMap P2 F db.1 * algebraMap P2 F dc.1 * algebraMap P2 F dd.1) := by rw [ha]
  have hpb : b * algebraMap P2 F D = algebraMap P2 F pb := by
    dsimp only [D, pb]; simp only [map_mul]
    calc b * (algebraMap P2 F da.1 * algebraMap P2 F db.1 * algebraMap P2 F dc.1 * algebraMap P2 F dd.1)
        = (b * algebraMap P2 F db.1) * (algebraMap P2 F da.1 * algebraMap P2 F dc.1 * algebraMap P2 F dd.1) := by ring
      _ = algebraMap P2 F nb * (algebraMap P2 F da.1 * algebraMap P2 F dc.1 * algebraMap P2 F dd.1) := by rw [hb]
  have hpc : c * algebraMap P2 F D = algebraMap P2 F pc := by
    dsimp only [D, pc]; simp only [map_mul]
    calc c * (algebraMap P2 F da.1 * algebraMap P2 F db.1 * algebraMap P2 F dc.1 * algebraMap P2 F dd.1)
        = (c * algebraMap P2 F dc.1) * (algebraMap P2 F da.1 * algebraMap P2 F db.1 * algebraMap P2 F dd.1) := by ring
      _ = algebraMap P2 F nc * (algebraMap P2 F da.1 * algebraMap P2 F db.1 * algebraMap P2 F dd.1) := by rw [hc]
  have hpd : d * algebraMap P2 F D = algebraMap P2 F pd := by
    dsimp only [D, pd]; simp only [map_mul]
    calc d * (algebraMap P2 F da.1 * algebraMap P2 F db.1 * algebraMap P2 F dc.1 * algebraMap P2 F dd.1)
        = (d * algebraMap P2 F dd.1) * (algebraMap P2 F da.1 * algebraMap P2 F db.1 * algebraMap P2 F dc.1) := by ring
      _ = algebraMap P2 F nd * (algebraMap P2 F da.1 * algebraMap P2 F db.1 * algebraMap P2 F dc.1) := by rw [hd]
  have hmap : algebraMap P2 F (pa ^ 2 + U * pb ^ 2 + V * pc ^ 2 + U * V * pd ^ 2) = 0 := by
    simp only [map_add, map_mul, map_pow]
    change (algebraMap P2 F pa) ^ 2 + u * (algebraMap P2 F pb) ^ 2 +
        v * (algebraMap P2 F pc) ^ 2 + u * v * (algebraMap P2 F pd) ^ 2 = 0
    rw [← hpa, ← hpb, ← hpc, ← hpd]
    calc (a * algebraMap P2 F D) ^ 2 + u * (b * algebraMap P2 F D) ^ 2 +
          v * (c * algebraMap P2 F D) ^ 2 + u * v * (d * algebraMap P2 F D) ^ 2
        = (a ^ 2 + u * b ^ 2 + v * c ^ 2 + u * v * d ^ 2) * (algebraMap P2 F D) ^ 2 := by ring
      _ = 0 * (algebraMap P2 F D) ^ 2 := by rw [h]
      _ = 0 := zero_mul _
  have hzero : pa ^ 2 + U * pb ^ 2 + V * pc ^ 2 + U * V * pd ^ 2 = 0 :=
    (IsFractionRing.injective P2 F) (by simpa using hmap)
  obtain ⟨h1, h2, h3, h4⟩ := mvpoly_sq_indep pa pb pc pd hzero
  have hDF_ne : algebraMap P2 F D ≠ 0 := by
    intro hz
    exact hD_ne ((IsFractionRing.injective P2 F) (by simpa using hz))
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hDF_ne; rw [hpa, h1, map_zero, zero_mul]
  · apply mul_right_cancel₀ hDF_ne; rw [hpb, h2, map_zero, zero_mul]
  · apply mul_right_cancel₀ hDF_ne; rw [hpc, h3, map_zero, zero_mul]
  · apply mul_right_cancel₀ hDF_ne; rw [hpd, h4, map_zero, zero_mul]

private lemma poly_sq_coeff_even (p : Polynomial F) (k : ℕ) :
    (p ^ 2).coeff (2 * k) = (p.coeff k) ^ 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [char2_add_sq, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, char2_add_sq]
  | monomial n r =>
    rw [sq, Polynomial.monomial_mul_monomial, ← sq, Polynomial.coeff_monomial,
        Polynomial.coeff_monomial]
    have heq : n + n = 2 * k ↔ n = k := by omega
    by_cases hnk : n = k
    · subst hnk; simp [two_mul]
    · simp [hnk, show n + n ≠ 2 * k by omega]

private lemma poly_sq_indep (a b c d : Polynomial F)
    (h : a ^ 2 + Polynomial.C u * b ^ 2 + Polynomial.C v * c ^ 2 +
         Polynomial.C (u * v) * d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hcoeff : ∀ k : ℕ, a.coeff k = 0 ∧ b.coeff k = 0 ∧ c.coeff k = 0 ∧ d.coeff k = 0 := by
    intro k
    have hc := congr_arg (fun q : Polynomial F => q.coeff (2 * k)) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
      poly_sq_coeff_even] at hc
    exact frac_sq_indep _ _ _ _ hc
  refine ⟨Polynomial.ext fun k => by simp [(hcoeff k).1],
          Polynomial.ext fun k => by simp [(hcoeff k).2.1],
          Polynomial.ext fun k => by simp [(hcoeff k).2.2.1],
          Polynomial.ext fun k => by simp [(hcoeff k).2.2.2]⟩

/-! ### Part 2: The residue field `F(√u)` and the quadratic ring `A = F[Y, X] / (X² + vY² + u)` -/

private structure ResField : Type where
  a : F
  b : F

private lemma resField_ext {x y : ResField} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

private noncomputable instance : Zero ResField := ⟨⟨0, 0⟩⟩
private noncomputable instance : One ResField := ⟨⟨1, 0⟩⟩
private noncomputable instance : Add ResField := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private noncomputable instance : Neg ResField := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private noncomputable instance : Sub ResField := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
private noncomputable instance : Mul ResField := ⟨fun x y => ⟨x.a * y.a + u * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

@[simp] private lemma rf_zero_a : (0 : ResField).a = 0 := rfl
@[simp] private lemma rf_zero_b : (0 : ResField).b = 0 := rfl
@[simp] private lemma rf_one_a : (1 : ResField).a = 1 := rfl
@[simp] private lemma rf_one_b : (1 : ResField).b = 0 := rfl
@[simp] private lemma rf_add_a (x y : ResField) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma rf_add_b (x y : ResField) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma rf_neg_a (x : ResField) : (-x).a = -x.a := rfl
@[simp] private lemma rf_neg_b (x : ResField) : (-x).b = -x.b := rfl
@[simp] private lemma rf_sub_a (x y : ResField) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma rf_sub_b (x y : ResField) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma rf_mul_a (x y : ResField) : (x * y).a = x.a * y.a + u * x.b * y.b := rfl
@[simp] private lemma rf_mul_b (x y : ResField) : (x * y).b = x.a * y.b + x.b * y.a := rfl

private noncomputable instance : CommRing ResField where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by apply resField_ext <;> simp <;> ring
  zero_add _ := by apply resField_ext <;> simp
  add_zero _ := by apply resField_ext <;> simp
  neg_add_cancel _ := by apply resField_ext <;> simp
  sub_eq_add_neg _ _ := by apply resField_ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by apply resField_ext <;> simp <;> ring
  left_distrib _ _ _ := by apply resField_ext <;> simp <;> ring
  right_distrib _ _ _ := by apply resField_ext <;> simp <;> ring
  zero_mul _ := by apply resField_ext <;> simp
  mul_zero _ := by apply resField_ext <;> simp
  mul_assoc _ _ _ := by apply resField_ext <;> simp <;> ring
  one_mul _ := by apply resField_ext <;> simp
  mul_one _ := by apply resField_ext <;> simp
  mul_comm _ _ := by apply resField_ext <;> simp <;> ring

private lemma resField_norm_ne_zero {x : ResField} (hx : x ≠ 0) :
    x.a ^ 2 + u * x.b ^ 2 ≠ 0 := by
  intro h
  have h0 := frac_sq_indep x.a x.b 0 0 (by simpa using h)
  apply hx
  exact resField_ext h0.1 h0.2.1

private lemma resField_isUnit {x : ResField} (hx : x ≠ 0) : IsUnit x := by
  have hn : x.a ^ 2 + u * x.b ^ 2 ≠ 0 := resField_norm_ne_zero hx
  let inv : ResField := ⟨x.a * (x.a ^ 2 + u * x.b ^ 2)⁻¹, x.b * (x.a ^ 2 + u * x.b ^ 2)⁻¹⟩
  refine isUnit_iff_exists_inv.mpr ⟨inv, ?_⟩
  apply resField_ext
  · simp only [rf_mul_a, rf_one_a, inv]
    field_simp [hn]
  · simp only [rf_mul_b, rf_one_b, inv]
    have h2 := char2_add_self (x.a * (x.b * (x.a ^ 2 + u * x.b ^ 2)⁻¹))
    convert h2 using 2
    ring

private lemma resField_mul_ne_zero {x y : ResField} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have h1 := resField_isUnit hx
  have h2 := resField_isUnit hy
  have h3 : IsUnit (x * y) := h1.mul h2
  rw [h] at h3
  have h01 : (0 : ResField) = 1 := isUnit_zero_iff.mp h3
  have : (0 : F) = 1 := congr_arg ResField.a h01
  exact zero_ne_one this

/-- `A = F[Y][X] / (X² + v Y² + u)`, represented as pairs `(p, q)` of polynomials in `Y`. -/
private structure QuadRing : Type where
  p : Polynomial F
  q : Polynomial F

private lemma quadRing_ext {x y : QuadRing} (hp : x.p = y.p) (hq : x.q = y.q) : x = y := by
  cases x; cases y; congr

private noncomputable def Dpoly : Polynomial F :=
  Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2

private noncomputable instance : Zero QuadRing := ⟨⟨0, 0⟩⟩
private noncomputable instance : One QuadRing := ⟨⟨1, 0⟩⟩
private noncomputable instance : Add QuadRing := ⟨fun x y => ⟨x.p + y.p, x.q + y.q⟩⟩
private noncomputable instance : Neg QuadRing := ⟨fun x => ⟨-x.p, -x.q⟩⟩
private noncomputable instance : Sub QuadRing := ⟨fun x y => ⟨x.p - y.p, x.q - y.q⟩⟩
private noncomputable instance : Mul QuadRing :=
  ⟨fun x y => ⟨x.p * y.p + Dpoly * x.q * y.q, x.p * y.q + x.q * y.p⟩⟩

@[simp] private lemma qr_zero_p : (0 : QuadRing).p = 0 := rfl
@[simp] private lemma qr_zero_q : (0 : QuadRing).q = 0 := rfl
@[simp] private lemma qr_one_p : (1 : QuadRing).p = 1 := rfl
@[simp] private lemma qr_one_q : (1 : QuadRing).q = 0 := rfl
@[simp] private lemma qr_add_p (x y : QuadRing) : (x + y).p = x.p + y.p := rfl
@[simp] private lemma qr_add_q (x y : QuadRing) : (x + y).q = x.q + y.q := rfl
@[simp] private lemma qr_neg_p (x : QuadRing) : (-x).p = -x.p := rfl
@[simp] private lemma qr_neg_q (x : QuadRing) : (-x).q = -x.q := rfl
@[simp] private lemma qr_sub_p (x y : QuadRing) : (x - y).p = x.p - y.p := rfl
@[simp] private lemma qr_sub_q (x y : QuadRing) : (x - y).q = x.q - y.q := rfl
@[simp] private lemma qr_mul_p (x y : QuadRing) : (x * y).p = x.p * y.p + Dpoly * x.q * y.q := rfl
@[simp] private lemma qr_mul_q (x y : QuadRing) : (x * y).q = x.p * y.q + x.q * y.p := rfl

private noncomputable instance : CommRing QuadRing where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by apply quadRing_ext <;> simp <;> ring
  zero_add _ := by apply quadRing_ext <;> simp
  add_zero _ := by apply quadRing_ext <;> simp
  neg_add_cancel _ := by apply quadRing_ext <;> simp
  sub_eq_add_neg _ _ := by apply quadRing_ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by apply quadRing_ext <;> simp <;> ring
  left_distrib _ _ _ := by apply quadRing_ext <;> simp <;> ring
  right_distrib _ _ _ := by apply quadRing_ext <;> simp <;> ring
  zero_mul _ := by apply quadRing_ext <;> simp
  mul_zero _ := by apply quadRing_ext <;> simp
  mul_assoc _ _ _ := by apply quadRing_ext <;> simp <;> ring
  one_mul _ := by apply quadRing_ext <;> simp
  mul_one _ := by apply quadRing_ext <;> simp
  mul_comm _ _ := by apply quadRing_ext <;> simp <;> ring

private instance : CharP QuadRing 2 := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro h
    have hp : ((n : QuadRing).p) = 0 := congr_arg QuadRing.p h
    have hcast : ∀ m : ℕ, (m : QuadRing).p = (m : Polynomial F) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        simp only [Nat.cast_succ, qr_add_p, qr_one_p, ih]
    rw [hcast] at hp
    exact (CharP.cast_eq_zero_iff (Polynomial F) 2 n).mp hp
  · intro h
    have hp : (n : Polynomial F) = 0 := (CharP.cast_eq_zero_iff (Polynomial F) 2 n).mpr h
    have hcast : ∀ m : ℕ, (m : QuadRing) = ⟨(m : Polynomial F), 0⟩ := by
      intro m; induction m with
      | zero => apply quadRing_ext <;> simp
      | succ m ih =>
        simp only [Nat.cast_succ, ih]
        apply quadRing_ext <;> simp
    rw [hcast, hp]
    rfl

private noncomputable def evalZero : QuadRing →+* ResField where
  toFun x := ⟨x.p.eval 0, x.q.eval 0⟩
  map_one' := by apply resField_ext <;> simp
  map_mul' x y := by
    apply resField_ext <;> simp [Dpoly]
  map_zero' := by apply resField_ext <;> simp
  map_add' x y := by apply resField_ext <;> simp

private noncomputable def Yelem : QuadRing := ⟨Polynomial.X, 0⟩
private noncomputable def Xelem : QuadRing := ⟨0, 1⟩

private noncomputable def embA : F →+* QuadRing where
  toFun c := ⟨Polynomial.C c, 0⟩
  map_one' := by apply quadRing_ext <;> simp
  map_mul' a b := by apply quadRing_ext <;> simp
  map_zero' := by apply quadRing_ext <;> simp
  map_add' a b := by apply quadRing_ext <;> simp

private lemma Yelem_mul (x : QuadRing) : Yelem * x = ⟨Polynomial.X * x.p, Polynomial.X * x.q⟩ := by
  apply quadRing_ext <;> simp [Yelem]

private lemma factor_Yelem (x : QuadRing) (hx : x ≠ 0) :
    ∃ (n : ℕ) (m : QuadRing), evalZero m ≠ 0 ∧ x = Yelem ^ n * m := by
  have haux : ∀ k : ℕ, ∀ x : QuadRing, x ≠ 0 → x.p.natDegree + x.q.natDegree ≤ k →
      ∃ (n : ℕ) (m : QuadRing), evalZero m ≠ 0 ∧ x = Yelem ^ n * m := by
    intro k
    induction k with
    | zero =>
      intro x hx hdeg
      have hp0 : x.p.natDegree = 0 := by omega
      have hq0 : x.q.natDegree = 0 := by omega
      refine ⟨0, x, ?_, by simp⟩
      intro hz
      have hpz : x.p.eval 0 = 0 := congr_arg ResField.a hz
      have hqz : x.q.eval 0 = 0 := congr_arg ResField.b hz
      have hp : x.p = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hp0] at hpz ⊢
        simpa using hpz
      have hq : x.q = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq0] at hqz ⊢
        simpa using hqz
      exact hx (quadRing_ext hp hq)
    | succ k ih =>
      intro x hx hdeg
      by_cases h0 : evalZero x = 0
      · have hp0 : x.p.eval 0 = 0 := congr_arg ResField.a h0
        have hq0 : x.q.eval 0 = 0 := congr_arg ResField.b h0
        have hdp : Polynomial.X ∣ x.p := by
          simpa using Polynomial.dvd_iff_isRoot.mpr hp0
        have hdq : Polynomial.X ∣ x.q := by
          simpa using Polynomial.dvd_iff_isRoot.mpr hq0
        obtain ⟨p', hp'⟩ := hdp
        obtain ⟨q', hq'⟩ := hdq
        let x' : QuadRing := ⟨p', q'⟩
        have hx'eq : x = Yelem * x' := by
          rw [Yelem_mul]; exact quadRing_ext hp' hq'
        have hx'_ne : x' ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hx'eq; exact hx hx'eq
        have hdeg_lt : x'.p.natDegree + x'.q.natDegree ≤ k := by
          have hp_le : p'.natDegree ≤ x.p.natDegree := by
            by_cases hp'0 : p' = 0
            · simp [hp'0]
            · rw [hp', Polynomial.natDegree_X_mul hp'0]; omega
          have hq_le : q'.natDegree ≤ x.q.natDegree := by
            by_cases hq'0 : q' = 0
            · simp [hq'0]
            · rw [hq', Polynomial.natDegree_X_mul hq'0]; omega
          have hstrict : p'.natDegree + q'.natDegree < x.p.natDegree + x.q.natDegree := by
            by_cases hp'0 : p' = 0
            · have hq'0 : q' ≠ 0 := fun h => hx'_ne (quadRing_ext hp'0 h)
              rw [hq', Polynomial.natDegree_X_mul hq'0]; omega
            · rw [hp', Polynomial.natDegree_X_mul hp'0]; omega
          dsimp only [x']
          omega
        obtain ⟨n, m, hm, hxm⟩ := ih x' hx'_ne hdeg_lt
        refine ⟨n + 1, m, hm, ?_⟩
        rw [hx'eq, hxm, pow_succ', mul_assoc]
      · exact ⟨0, x, h0, by simp⟩
  exact haux (x.p.natDegree + x.q.natDegree) x hx le_rfl

private lemma Yelem_pow_mul (n : ℕ) (x : QuadRing) :
    Yelem ^ n * x = ⟨Polynomial.X ^ n * x.p, Polynomial.X ^ n * x.q⟩ := by
  induction n with
  | zero => apply quadRing_ext <;> simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, Yelem_mul]
    apply quadRing_ext <;> simp [pow_succ', mul_assoc]

private lemma quadRing_mul_ne_zero {x y : QuadRing} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  obtain ⟨nx, mx, hmx, rfl⟩ := factor_Yelem x hx
  obtain ⟨ny, my, hmy, rfl⟩ := factor_Yelem y hy
  have hmxy : evalZero (mx * my) ≠ 0 := by
    rw [map_mul]
    exact resField_mul_ne_zero hmx hmy
  have hmxy_ne : mx * my ≠ 0 := fun h => hmxy (by simp [h])
  have hprod : (Yelem ^ nx * mx) * (Yelem ^ ny * my) = Yelem ^ (nx + ny) * (mx * my) := by
    rw [pow_add]; ring
  rw [hprod, Yelem_pow_mul]
  intro h0
  have hp0 : Polynomial.X ^ (nx + ny) * (mx * my).p = 0 := congr_arg QuadRing.p h0
  have hq0 : Polynomial.X ^ (nx + ny) * (mx * my).q = 0 := congr_arg QuadRing.q h0
  have hXn : (Polynomial.X : Polynomial F) ^ (nx + ny) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hp : (mx * my).p = 0 := (mul_eq_zero.mp hp0).resolve_left hXn
  have hq : (mx * my).q = 0 := (mul_eq_zero.mp hq0).resolve_left hXn
  exact hmxy_ne (quadRing_ext hp hq)

private instance : NoZeroDivisors QuadRing where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    exact quadRing_mul_ne_zero ha hb hab

private instance : Nontrivial QuadRing :=
  ⟨⟨1, 0, fun h => zero_ne_one (congr_arg QuadRing.p h).symm⟩⟩

private instance : IsDomain QuadRing :=
  NoZeroDivisors.to_isDomain QuadRing

/-! ### Part 3: Localization `R = A_𝔪` is a DVR (hence PID and UFD) -/

private noncomputable def multSet : Submonoid QuadRing where
  carrier := {x : QuadRing | evalZero x ≠ 0}
  one_mem' := by
    show evalZero 1 ≠ 0
    rw [map_one]
    intro h
    have : (1 : F) = 0 := congr_arg ResField.a h
    exact one_ne_zero this
  mul_mem' {a b} ha hb := by
    show evalZero (a * b) ≠ 0
    rw [map_mul]
    exact resField_mul_ne_zero ha hb

private lemma multSet_le_nonZeroDivisors : multSet ≤ nonZeroDivisors QuadRing := by
  intro x hx
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h0
  exact hx (by simp [h0])

private abbrev LocR : Type := Localization multSet

private instance : IsDomain LocR :=
  IsLocalization.isDomain_of_le_nonZeroDivisors LocR multSet_le_nonZeroDivisors

private instance : CharP LocR 2 :=
  charP_two_of_injective (algebraMap QuadRing LocR)
    (IsLocalization.injective LocR multSet_le_nonZeroDivisors)

private noncomputable def Y_R : LocR := algebraMap QuadRing LocR Yelem

private lemma factor_LocR (r : LocR) (hr : r ≠ 0) :
    ∃ (n : ℕ) (w : LocR), IsUnit w ∧ r = Y_R ^ n * w := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj multSet r
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    have hs_ne : algebraMap QuadRing LocR s.1 ≠ 0 := by
      intro hs0
      have hs0' : algebraMap QuadRing LocR s.1 = algebraMap QuadRing LocR 0 :=
        hs0.trans (map_zero _).symm
      have := IsLocalization.injective LocR multSet_le_nonZeroDivisors hs0'
      exact s.2 (by simp [this])
    exact hr ((mul_eq_zero.mp h).resolve_right hs_ne)
  obtain ⟨n, m, hm, ha_eq⟩ := factor_Yelem a ha_ne
  have hm_unit : IsUnit (algebraMap QuadRing LocR m) :=
    IsLocalization.map_units LocR (⟨m, hm⟩ : multSet)
  have hs_unit : IsUnit (algebraMap QuadRing LocR s.1) :=
    IsLocalization.map_units LocR s
  obtain ⟨um, hum⟩ := hm_unit
  obtain ⟨us, hus⟩ := hs_unit
  refine ⟨n, (um * us⁻¹ : LocRˣ).val, Units.isUnit _, ?_⟩
  apply mul_right_cancel₀ (show (us : LocR) ≠ 0 from Units.ne_zero us)
  rw [hus, h, ha_eq, map_mul, map_pow, ← hum]
  simp only [Y_R, Units.val_mul]
  rw [mul_assoc, mul_assoc, ← hus, Units.inv_mul, mul_one]

private instance : IsPrincipalIdealRing LocR := by
  constructor
  intro I
  by_cases hI : I = ⊥
  · subst hI
    exact ⟨0, by simp⟩
  · have hex : ∃ n : ℕ, ∃ w : LocR, IsUnit w ∧ Y_R ^ n * w ∈ I := by
      have hne : ∃ r ∈ I, r ≠ 0 := by
        by_contra h
        apply hI
        ext r
        simp only [Submodule.mem_bot]
        refine ⟨fun hr => ?_, fun hr => by rw [hr]; exact I.zero_mem⟩
        by_contra hr0
        exact h ⟨r, hr, hr0⟩
      obtain ⟨r, hrI, hr0⟩ := hne
      obtain ⟨n, w, hw, rfl⟩ := factor_LocR r hr0
      exact ⟨n, w, hw, hrI⟩
    classical
    let n₀ := Nat.find hex
    obtain ⟨w₀, hw₀, hmem₀⟩ := Nat.find_spec hex
    have hY_mem : Y_R ^ n₀ ∈ I := by
      obtain ⟨u₀, hu₀⟩ := hw₀
      have := I.mul_mem_right (u₀⁻¹ : LocRˣ).val hmem₀
      simpa [← hu₀, mul_assoc] using this
    refine ⟨Y_R ^ n₀, ?_⟩
    apply le_antisymm
    · intro r hr
      by_cases hr0 : r = 0
      · subst hr0; exact Ideal.zero_mem _
      · obtain ⟨n, w, hw, rfl⟩ := factor_LocR r hr0
        have hn : n₀ ≤ n := Nat.find_min' hex ⟨w, hw, hr⟩
        rw [Ideal.mem_span_singleton]
        refine ⟨Y_R ^ (n - n₀) * w, ?_⟩
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hn]
    · rw [Ideal.span_singleton_le_iff_mem]
      exact hY_mem

private lemma locR_ufd : UniqueFactorizationMonoid LocR :=
  PrincipalIdealRing.to_uniqueFactorizationMonoid

/-! ### Part 4: Residue map `π : LocR →+* ResField`, non-squares in `K = Frac(LocR)`, and `IsMaximalSubfield` -/

private noncomputable def piR : LocR →+* ResField :=
  IsLocalization.lift (M := multSet) (g := evalZero) (fun y => resField_isUnit y.2)

private lemma piR_algebraMap (a : QuadRing) : piR (algebraMap QuadRing LocR a) = evalZero a :=
  IsLocalization.lift_eq _ a

private noncomputable def embR : F →+* LocR :=
  (algebraMap QuadRing LocR).comp embA

private lemma piR_embR (c : F) : piR (embR c) = ⟨c, 0⟩ := by
  simp only [embR, RingHom.comp_apply, piR_algebraMap, evalZero, embA, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, Polynomial.eval_C, Polynomial.eval_zero]

private lemma embR_injective : Function.Injective embR := by
  intro a b hab
  have h := congr_arg piR hab
  rw [piR_embR, piR_embR] at h
  exact congr_arg ResField.a h

private noncomputable def subS : Subring LocR := embR.range

private lemma subS_isField : IsField subS := by
  refine ⟨⟨⟨1, 1, map_one embR⟩, ⟨0, 0, map_zero embR⟩, ?_⟩, mul_comm, ?_⟩
  · intro h
    have : (1 : LocR) = 0 := congr_arg Subtype.val h
    exact one_ne_zero this
  · rintro ⟨_, c, rfl⟩ hc
    have hc0 : c ≠ 0 := fun h0 => hc (Subtype.ext (by simp [h0]))
    refine ⟨⟨embR c⁻¹, c⁻¹, rfl⟩, Subtype.ext ?_⟩
    show embR c * embR c⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hc0, map_one]

private noncomputable instance : Field subS := subS_isField.toField

private instance : CharP subS 2 :=
  charP_two_of_injective_domain subS.subtype Subtype.val_injective

private noncomputable abbrev K : Type := FractionRing LocR

private instance : CharP K 2 :=
  charP_two_of_injective (algebraMap LocR K) (IsFractionRing.injective LocR K)

private lemma quadRing_sq (x : QuadRing) :
    x ^ 2 = ⟨x.p ^ 2 + Dpoly * x.q ^ 2, 0⟩ := by
  rw [sq]
  apply quadRing_ext
  · simp only [qr_mul_p]
    ring
  · simp only [qr_mul_q]
    have h := char2_add_self (x.p * x.q)
    convert h using 2
    ring

private lemma not_sq_u_in_A (a b : QuadRing) (hb : b ≠ 0) :
    a ^ 2 ≠ embA u * b ^ 2 := by
  intro h
  rw [quadRing_sq, quadRing_sq] at h
  have hp : a.p ^ 2 + Dpoly * a.q ^ 2 = Polynomial.C u * (b.p ^ 2 + Dpoly * b.q ^ 2) := by
    have := congr_arg QuadRing.p h
    simpa [embA] using this
  have hzero :
      (a.p + Polynomial.C u * b.q) ^ 2 +
      Polynomial.C u * (a.q + b.p) ^ 2 +
      Polynomial.C v * (Polynomial.X * a.q) ^ 2 +
      Polynomial.C (u * v) * (Polynomial.X * b.q) ^ 2 = 0 := by
    have hsub : (a.p ^ 2 + Dpoly * a.q ^ 2) + Polynomial.C u * (b.p ^ 2 + Dpoly * b.q ^ 2) = 0 := by
      rw [hp]; exact char2_add_self _
    have hexp :
        (a.p + Polynomial.C u * b.q) ^ 2 +
        Polynomial.C u * (a.q + b.p) ^ 2 +
        Polynomial.C v * (Polynomial.X * a.q) ^ 2 +
        Polynomial.C (u * v) * (Polynomial.X * b.q) ^ 2 =
        (a.p ^ 2 + Dpoly * a.q ^ 2) + Polynomial.C u * (b.p ^ 2 + Dpoly * b.q ^ 2) := by
      simp only [char2_add_sq, Dpoly, map_mul]
      ring
    rw [hexp, hsub]
  obtain ⟨h1, h2, h3, h4⟩ := poly_sq_indep _ _ _ _ hzero
  have haq : a.q = 0 := (mul_eq_zero.mp h3).resolve_left Polynomial.X_ne_zero
  have hbq : b.q = 0 := (mul_eq_zero.mp h4).resolve_left Polynomial.X_ne_zero
  have hbp : b.p = 0 := by simpa [haq] using h2
  exact hb (quadRing_ext hbp hbq)

private lemma not_sq_v_in_A (a b : QuadRing) (hb : b ≠ 0) :
    a ^ 2 ≠ embA v * b ^ 2 := by
  intro h
  rw [quadRing_sq, quadRing_sq] at h
  have hp : a.p ^ 2 + Dpoly * a.q ^ 2 = Polynomial.C v * (b.p ^ 2 + Dpoly * b.q ^ 2) := by
    have := congr_arg QuadRing.p h
    simpa [embA] using this
  have hzero :
      (a.p + Polynomial.C v * Polynomial.X * b.q) ^ 2 +
      Polynomial.C u * a.q ^ 2 +
      Polynomial.C v * (Polynomial.X * a.q + b.p) ^ 2 +
      Polynomial.C (u * v) * b.q ^ 2 = 0 := by
    have hsub : (a.p ^ 2 + Dpoly * a.q ^ 2) + Polynomial.C v * (b.p ^ 2 + Dpoly * b.q ^ 2) = 0 := by
      rw [hp]; exact char2_add_self _
    have hexp :
        (a.p + Polynomial.C v * Polynomial.X * b.q) ^ 2 +
        Polynomial.C u * a.q ^ 2 +
        Polynomial.C v * (Polynomial.X * a.q + b.p) ^ 2 +
        Polynomial.C (u * v) * b.q ^ 2 =
        (a.p ^ 2 + Dpoly * a.q ^ 2) + Polynomial.C v * (b.p ^ 2 + Dpoly * b.q ^ 2) := by
      simp only [char2_add_sq, Dpoly, map_mul]
      ring
    rw [hexp, hsub]
  obtain ⟨_, h2, h3, h4⟩ := poly_sq_indep _ _ _ _ hzero
  have hbp : b.p = 0 := by simpa [h2] using h3
  exact hb (quadRing_ext hbp h4)

private lemma not_sq_in_K {c : F}
    (hA : ∀ a b : QuadRing, b ≠ 0 → a ^ 2 ≠ embA c * b ^ 2) :
    ∀ z : K, z ^ 2 ≠ algebraMap LocR K (embR c) := by
  intro z hz
  obtain ⟨⟨r₁, r₂⟩, hr⟩ := IsLocalization.surj (nonZeroDivisors LocR) z
  have hr₂_ne : r₂.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp r₂.2
  have hR_eq : r₁ ^ 2 = embR c * r₂.1 ^ 2 := by
    apply IsFractionRing.injective LocR K
    simp only [map_pow, map_mul]
    rw [← hr, mul_pow, hz]
  obtain ⟨⟨a₁, m₁⟩, hm₁⟩ := IsLocalization.surj multSet r₁
  obtain ⟨⟨a₂, m₂⟩, hm₂⟩ := IsLocalization.surj multSet r₂.1
  have hm₁_ne : m₁.1 ≠ 0 := fun h => m₁.2 (by simp [h])
  have hm₂_ne : m₂.1 ≠ 0 := fun h => m₂.2 (by simp [h])
  have ha₂_ne : a₂ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hm₂
    have hm₂R : algebraMap QuadRing LocR m₂.1 ≠ 0 := by
      intro hz2
      have hz2' : algebraMap QuadRing LocR m₂.1 = algebraMap QuadRing LocR 0 :=
        hz2.trans (map_zero _).symm
      exact hm₂_ne (IsLocalization.injective LocR multSet_le_nonZeroDivisors hz2')
    exact hr₂_ne ((mul_eq_zero.mp hm₂).resolve_right hm₂R)
  have hA_eq : (a₁ * m₂.1) ^ 2 = embA c * (a₂ * m₁.1) ^ 2 := by
    apply IsLocalization.injective LocR multSet_le_nonZeroDivisors
    simp only [map_pow, map_mul]
    rw [← hm₁, ← hm₂]
    change (r₁ * algebraMap QuadRing LocR m₁.1 * algebraMap QuadRing LocR m₂.1) ^ 2 =
        embR c * (r₂.1 * algebraMap QuadRing LocR m₂.1 * algebraMap QuadRing LocR m₁.1) ^ 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hR_eq]
    ring
  exact hA (a₁ * m₂.1) (a₂ * m₁.1) (mul_ne_zero ha₂_ne hm₁_ne) hA_eq

private lemma not_sq_u_in_K : ∀ z : K, z ^ 2 ≠ algebraMap LocR K (embR u) :=
  not_sq_in_K not_sq_u_in_A

private lemma not_sq_v_in_K : ∀ z : K, z ^ 2 ≠ algebraMap LocR K (embR v) :=
  not_sq_in_K not_sq_v_in_A

private lemma subS_isMaximalSubfield : IsMaximalSubfield subS := by
  refine ⟨subS_isField, fun T hT hST => ?_⟩
  apply le_antisymm _ hST
  intro r hrT
  have hker_zero : ∀ d ∈ T, piR d = 0 → d = 0 := by
    intro d hdT hpi
    by_contra hd0
    obtain ⟨⟨d', hd'T⟩, hdd'⟩ := hT.mul_inv_cancel (show (⟨d, hdT⟩ : T) ≠ 0 from fun h => hd0 (congr_arg Subtype.val h))
    have h1 : d * d' = 1 := congr_arg Subtype.val hdd'
    have hpi1 : piR (d * d') = piR 1 := congr_arg piR h1
    rw [map_mul, hpi, zero_mul, map_one] at hpi1
    have : (0 : F) = 1 := congr_arg ResField.a hpi1
    exact zero_ne_one this
  set a₀ : F := (piR r).a
  set b₀ : F := (piR r).b
  by_cases hb0 : b₀ = 0
  · have hdT : r - embR a₀ ∈ T := T.sub_mem hrT (hST ⟨a₀, rfl⟩)
    have hpid : piR (r - embR a₀) = 0 := by
      rw [map_sub, piR_embR]
      apply resField_ext
      · change a₀ - a₀ = 0; ring
      · change b₀ - 0 = 0; simp [hb0]
    have hd0 : r - embR a₀ = 0 := hker_zero _ hdT hpid
    exact ⟨a₀, (sub_eq_zero.mp hd0).symm⟩
  · let w : LocR := embR b₀⁻¹ * (r - embR a₀)
    have hwT : w ∈ T := T.mul_mem (hST ⟨b₀⁻¹, rfl⟩) (T.sub_mem hrT (hST ⟨a₀, rfl⟩))
    have hpiw : piR w = ⟨0, 1⟩ := by
      simp only [w, map_mul, map_sub, piR_embR]
      apply resField_ext
      · change b₀⁻¹ * (a₀ - a₀) + u * 0 * (b₀ - 0) = 0; ring
      · change b₀⁻¹ * (b₀ - 0) + 0 * (a₀ - a₀) = 1
        simp [inv_mul_cancel₀ hb0]
    have hw2T : w ^ 2 - embR u ∈ T := T.sub_mem (T.pow_mem hwT 2) (hST ⟨u, rfl⟩)
    have hpiw2 : piR (w ^ 2 - embR u) = 0 := by
      rw [map_sub, map_pow, hpiw, piR_embR, sq]
      apply resField_ext <;> simp
    have hw2 : w ^ 2 = embR u := sub_eq_zero.mp (hker_zero _ hw2T hpiw2)
    have hK : (algebraMap LocR K w) ^ 2 = algebraMap LocR K (embR u) := by
      rw [← map_pow, hw2]
    exact absurd hK (not_sq_u_in_K (algebraMap LocR K w))

/-! ### Part 5: Irreducibility of `X² - c`, isomorphism over `K`, non-isomorphism over `S` -/

private lemma irreducible_X_sq_sub_C {L : Type*} [Field L] {c : L}
    (hns : ∀ z : L, z ^ 2 ≠ c) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C c : Polynomial L) := by
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial L).natDegree = 2 := by
    compute_degree!
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hpq
      have := congr_arg Polynomial.natDegree hpq
      simp [hdeg] at this
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpq
      have := congr_arg Polynomial.natDegree hpq
      simp [hdeg] at this
    have hsum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_cases hp1 : p.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp1]
      have hne : p.coeff 0 ≠ 0 := by
        intro hc0; apply hp0; rw [Polynomial.eq_C_of_natDegree_eq_zero hp1, hc0, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)
    · by_cases hq1 : q.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq1]
        have hne : q.coeff 0 ≠ 0 := by
          intro hc0; apply hq0; rw [Polynomial.eq_C_of_natDegree_eq_zero hq1, hc0, map_zero]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)
      · exfalso
        have hp_deg1 : p.natDegree = 1 := by omega
        have hp_form : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
          ext k
          match k with
          | 0 => simp
          | 1 => simp
          | k + 2 =>
            have hlt : p.natDegree < k + 2 := by omega
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
              Polynomial.coeff_C]
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        have ha_ne : p.coeff 1 ≠ 0 := by
          intro h0
          have := Polynomial.leadingCoeff_ne_zero.mpr hp0
          rw [Polynomial.leadingCoeff, hp_deg1] at this
          exact this h0
        let z : L := -(p.coeff 0) / p.coeff 1
        have hpz : p.eval z = 0 := by
          rw [hp_form]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, z]
          field_simp [ha_ne]
          ring
        have hfz : (Polynomial.X ^ 2 - Polynomial.C c : Polynomial L).eval z = 0 := by
          rw [hpq, Polynomial.eval_mul, hpz, zero_mul]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hfz
        exact hns z (sub_eq_zero.mp hfz)

private noncomputable def quadAlgEquiv {L : Type*} [Field L] [CharP L 2]
    {uL vL xL yL : L} (hy : yL ≠ 0) (hrel : xL ^ 2 + vL * yL ^ 2 = uL) :
    (Polynomial L ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C uL}) ≃ₐ[L]
    (Polynomial L ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C vL}) := by
  let I1 : Ideal (Polynomial L) := Ideal.span {Polynomial.X ^ 2 - Polynomial.C uL}
  let I2 : Ideal (Polynomial L) := Ideal.span {Polynomial.X ^ 2 - Polynomial.C vL}
  let mk1 : Polynomial L →ₐ[L] (Polynomial L ⧸ I1) := Ideal.Quotient.mkₐ L I1
  let mk2 : Polynomial L →ₐ[L] (Polynomial L ⧸ I2) := Ideal.Quotient.mkₐ L I2
  let t1 : Polynomial L ⧸ I1 := mk1 Polynomial.X
  let t2 : Polynomial L ⧸ I2 := mk2 Polynomial.X
  have ht1_sq : t1 ^ 2 = algebraMap L (Polynomial L ⧸ I1) uL := by
    have h0 : mk1 (Polynomial.X ^ 2 - Polynomial.C uL) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_pow, ← Polynomial.algebraMap_eq, AlgHom.commutes] at h0
    exact sub_eq_zero.mp h0
  have ht2_sq : t2 ^ 2 = algebraMap L (Polynomial L ⧸ I2) vL := by
    have h0 : mk2 (Polynomial.X ^ 2 - Polynomial.C vL) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_pow, ← Polynomial.algebraMap_eq, AlgHom.commutes] at h0
    exact sub_eq_zero.mp h0
  have hcharQ1 : ∀ z : Polynomial L ⧸ I1, z + z = 0 := fun z => by
    have h11 : (1 : L) + 1 = 0 := char2_add_self 1
    calc z + z = algebraMap L (Polynomial L ⧸ I1) (1 + 1) * z := by
          rw [map_add, map_one]; ring
      _ = 0 * z := by rw [h11, map_zero]
      _ = 0 := zero_mul z
  have hcharQ2 : ∀ z : Polynomial L ⧸ I2, z + z = 0 := fun z => by
    have h11 : (1 : L) + 1 = 0 := char2_add_self 1
    calc z + z = algebraMap L (Polynomial L ⧸ I2) (1 + 1) * z := by
          rw [map_add, map_one]; ring
      _ = 0 * z := by rw [h11, map_zero]
      _ = 0 := zero_mul z
  let img1 : Polynomial L ⧸ I2 :=
    algebraMap L (Polynomial L ⧸ I2) xL + algebraMap L (Polynomial L ⧸ I2) yL * t2
  let ev1 : Polynomial L →ₐ[L] (Polynomial L ⧸ I2) := Polynomial.aeval img1
  have hev1_ker : ∀ p ∈ I1, ev1 p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul]
    have hf0 : ev1 (Polynomial.X ^ 2 - Polynomial.C uL) = 0 := by
      rw [map_sub, map_pow]
      simp only [ev1, Polynomial.aeval_X, Polynomial.aeval_C]
      have hsq : img1 ^ 2 = algebraMap L (Polynomial L ⧸ I2) uL := by
        have hcross : (algebraMap L (Polynomial L ⧸ I2) xL * (algebraMap L (Polynomial L ⧸ I2) yL * t2)) +
            (algebraMap L (Polynomial L ⧸ I2) xL * (algebraMap L (Polynomial L ⧸ I2) yL * t2)) = 0 := hcharQ2 _
        calc img1 ^ 2
            = (algebraMap L (Polynomial L ⧸ I2) xL) ^ 2 + (algebraMap L (Polynomial L ⧸ I2) yL) ^ 2 * t2 ^ 2 +
                ((algebraMap L (Polynomial L ⧸ I2) xL * (algebraMap L (Polynomial L ⧸ I2) yL * t2)) +
                 (algebraMap L (Polynomial L ⧸ I2) xL * (algebraMap L (Polynomial L ⧸ I2) yL * t2))) := by
              dsimp only [img1]; ring
          _ = (algebraMap L (Polynomial L ⧸ I2) xL) ^ 2 + (algebraMap L (Polynomial L ⧸ I2) yL) ^ 2 * algebraMap L (Polynomial L ⧸ I2) vL + 0 := by
              rw [ht2_sq, hcross]
          _ = algebraMap L (Polynomial L ⧸ I2) (xL ^ 2 + vL * yL ^ 2) := by
              simp only [map_add, map_mul, map_pow]; ring
          _ = algebraMap L (Polynomial L ⧸ I2) uL := by rw [hrel]
      rw [hsq, sub_self]
    rw [hf0, zero_mul]
  let φ : (Polynomial L ⧸ I1) →ₐ[L] (Polynomial L ⧸ I2) := Ideal.Quotient.liftₐ I1 ev1 hev1_ker
  let img2 : Polynomial L ⧸ I1 :=
    algebraMap L (Polynomial L ⧸ I1) yL⁻¹ * (t1 + algebraMap L (Polynomial L ⧸ I1) xL)
  let ev2 : Polynomial L →ₐ[L] (Polynomial L ⧸ I1) := Polynomial.aeval img2
  have hev2_ker : ∀ p ∈ I2, ev2 p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul]
    have hg0 : ev2 (Polynomial.X ^ 2 - Polynomial.C vL) = 0 := by
      rw [map_sub, map_pow]
      simp only [ev2, Polynomial.aeval_X, Polynomial.aeval_C]
      have hsq : img2 ^ 2 = algebraMap L (Polynomial L ⧸ I1) vL := by
        have hcross : t1 * algebraMap L (Polynomial L ⧸ I1) xL + t1 * algebraMap L (Polynomial L ⧸ I1) xL = 0 := hcharQ1 _
        have hux : uL + xL ^ 2 = vL * yL ^ 2 := by
          rw [← hrel]
          have h2 := char2_add_self (xL ^ 2)
          calc xL ^ 2 + vL * yL ^ 2 + xL ^ 2 = (xL ^ 2 + xL ^ 2) + vL * yL ^ 2 := by ring
            _ = 0 + vL * yL ^ 2 := by rw [h2]
            _ = vL * yL ^ 2 := zero_add _
        calc img2 ^ 2
            = (algebraMap L (Polynomial L ⧸ I1) yL⁻¹) ^ 2 *
                (t1 ^ 2 + (algebraMap L (Polynomial L ⧸ I1) xL) ^ 2 +
                  (t1 * algebraMap L (Polynomial L ⧸ I1) xL + t1 * algebraMap L (Polynomial L ⧸ I1) xL)) := by
              dsimp only [img2]; ring
          _ = (algebraMap L (Polynomial L ⧸ I1) yL⁻¹) ^ 2 * (algebraMap L (Polynomial L ⧸ I1) uL + (algebraMap L (Polynomial L ⧸ I1) xL) ^ 2 + 0) := by
              rw [ht1_sq, hcross]
          _ = algebraMap L (Polynomial L ⧸ I1) ((yL⁻¹) ^ 2 * (uL + xL ^ 2)) := by
              simp only [map_add, map_mul, map_pow]; ring
          _ = algebraMap L (Polynomial L ⧸ I1) ((yL⁻¹) ^ 2 * (vL * yL ^ 2)) := by rw [hux]
          _ = algebraMap L (Polynomial L ⧸ I1) vL := by
              congr 1; field_simp [hy]
      rw [hsq, sub_self]
    rw [hg0, zero_mul]
  let ψ : (Polynomial L ⧸ I2) →ₐ[L] (Polynomial L ⧸ I1) := Ideal.Quotient.liftₐ I2 ev2 hev2_ker
  have hφt1 : φ t1 = img1 := by
    change Ideal.Quotient.lift I1 ev1.toRingHom hev1_ker (Ideal.Quotient.mk I1 Polynomial.X) = img1
    rw [Ideal.Quotient.lift_mk]
    exact Polynomial.aeval_X img1
  have hψt2 : ψ t2 = img2 := by
    change Ideal.Quotient.lift I2 ev2.toRingHom hev2_ker (Ideal.Quotient.mk I2 Polynomial.X) = img2
    rw [Ideal.Quotient.lift_mk]
    exact Polynomial.aeval_X img2
  have hψφ : ψ.comp φ = AlgHom.id L (Polynomial L ⧸ I1) := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change ψ (φ t1) = t1
    rw [hφt1]
    simp only [img1, map_add, map_mul, AlgHom.commutes, hψt2, img2]
    have hy1 : algebraMap L (Polynomial L ⧸ I1) yL * algebraMap L (Polynomial L ⧸ I1) yL⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hy, map_one]
    have hx2 : algebraMap L (Polynomial L ⧸ I1) xL + algebraMap L (Polynomial L ⧸ I1) xL = 0 := hcharQ1 _
    calc algebraMap L (Polynomial L ⧸ I1) xL + algebraMap L (Polynomial L ⧸ I1) yL * (algebraMap L (Polynomial L ⧸ I1) yL⁻¹ * (t1 + algebraMap L (Polynomial L ⧸ I1) xL))
        = algebraMap L (Polynomial L ⧸ I1) xL + (algebraMap L (Polynomial L ⧸ I1) yL * algebraMap L (Polynomial L ⧸ I1) yL⁻¹) * (t1 + algebraMap L (Polynomial L ⧸ I1) xL) := by ring
      _ = algebraMap L (Polynomial L ⧸ I1) xL + 1 * (t1 + algebraMap L (Polynomial L ⧸ I1) xL) := by rw [hy1]
      _ = t1 + (algebraMap L (Polynomial L ⧸ I1) xL + algebraMap L (Polynomial L ⧸ I1) xL) := by ring
      _ = t1 + 0 := by rw [hx2]
      _ = t1 := add_zero _
  have hφψ : φ.comp ψ = AlgHom.id L (Polynomial L ⧸ I2) := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change φ (ψ t2) = t2
    rw [hψt2]
    simp only [img2, map_add, map_mul, AlgHom.commutes, hφt1, img1]
    have hy1 : algebraMap L (Polynomial L ⧸ I2) yL⁻¹ * algebraMap L (Polynomial L ⧸ I2) yL = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hy, map_one]
    have hx2 : algebraMap L (Polynomial L ⧸ I2) xL + algebraMap L (Polynomial L ⧸ I2) xL = 0 := hcharQ2 _
    calc algebraMap L (Polynomial L ⧸ I2) yL⁻¹ * (algebraMap L (Polynomial L ⧸ I2) xL + algebraMap L (Polynomial L ⧸ I2) yL * t2 + algebraMap L (Polynomial L ⧸ I2) xL)
        = algebraMap L (Polynomial L ⧸ I2) yL⁻¹ * ((algebraMap L (Polynomial L ⧸ I2) xL + algebraMap L (Polynomial L ⧸ I2) xL) + algebraMap L (Polynomial L ⧸ I2) yL * t2) := by ring
      _ = algebraMap L (Polynomial L ⧸ I2) yL⁻¹ * (0 + algebraMap L (Polynomial L ⧸ I2) yL * t2) := by rw [hx2]
      _ = (algebraMap L (Polynomial L ⧸ I2) yL⁻¹ * algebraMap L (Polynomial L ⧸ I2) yL) * t2 := by ring
      _ = 1 * t2 := by rw [hy1]
      _ = t2 := one_mul _
  exact AlgEquiv.ofAlgHom φ ψ hφψ hψφ

private lemma main_disproof : ¬ (∀ (R : Type) [CommRing R] [IsDomain R],
      UniqueFactorizationMonoid R →
      ∀ (S : Subring R),
        IsMaximalSubfield S →
        ∀ f g : Polynomial S,
          let K := FractionRing R
          let emb : S →+* K := (algebraMap R K).comp S.subtype
          Irreducible f → Irreducible g →
          Irreducible (f.map emb) → Irreducible (g.map emb) →
          Nonempty ((Polynomial K ⧸ Ideal.span {f.map emb}) ≃ₐ[K]
            (Polynomial K ⧸ Ideal.span {g.map emb})) →
          Nonempty ((Polynomial S ⧸ Ideal.span {f}) ≃ₐ[S]
            (Polynomial S ⧸ Ideal.span {g}))) := by
  intro hmain
  let embSK : subS →+* K := (algebraMap LocR K).comp subS.subtype
  let uS : subS := ⟨embR u, u, rfl⟩
  let vS : subS := ⟨embR v, v, rfl⟩
  let fS : Polynomial subS := Polynomial.X ^ 2 - Polynomial.C uS
  let gS : Polynomial subS := Polynomial.X ^ 2 - Polynomial.C vS
  have hmap_f : fS.map embSK = Polynomial.X ^ 2 - Polynomial.C (algebraMap LocR K (embR u)) := by
    simp [fS, embSK, uS]
  have hmap_g : gS.map embSK = Polynomial.X ^ 2 - Polynomial.C (algebraMap LocR K (embR v)) := by
    simp [gS, embSK, vS]
  have hf_irr : Irreducible fS := by
    refine irreducible_X_sq_sub_C fun z hz => ?_
    have hK : (embSK z) ^ 2 = algebraMap LocR K (embR u) := by
      rw [← map_pow, hz]; rfl
    exact not_sq_u_in_K (embSK z) hK
  have hg_irr : Irreducible gS := by
    refine irreducible_X_sq_sub_C fun z hz => ?_
    have hK : (embSK z) ^ 2 = algebraMap LocR K (embR v) := by
      rw [← map_pow, hz]; rfl
    exact not_sq_v_in_K (embSK z) hK
  have hfK_irr : Irreducible (fS.map embSK) := by
    rw [hmap_f]
    exact irreducible_X_sq_sub_C not_sq_u_in_K
  have hgK_irr : Irreducible (gS.map embSK) := by
    rw [hmap_g]
    exact irreducible_X_sq_sub_C not_sq_v_in_K
  -- Build K-algebra isomorphism K[T]/(T² - u) ≃ₐ[K] K[T]/(T² - v) using X² + vY² = u in K!
  have hisoK : Nonempty ((Polynomial K ⧸ Ideal.span {fS.map embSK}) ≃ₐ[K]
      (Polynomial K ⧸ Ideal.span {gS.map embSK})) := by
    let xK : K := algebraMap LocR K (algebraMap QuadRing LocR Xelem)
    let yK : K := algebraMap LocR K (algebraMap QuadRing LocR Yelem)
    let uK : K := algebraMap LocR K (embR u)
    let vK : K := algebraMap LocR K (embR v)
    have hrelA : Xelem ^ 2 + embA v * Yelem ^ 2 = embA u := by
      rw [quadRing_sq, quadRing_sq]
      apply quadRing_ext
      · simp only [qr_add_p, qr_mul_p, Xelem, Yelem, embA, Dpoly]
        have h2 := char2_add_self (Polynomial.C v * Polynomial.X ^ 2)
        calc 0 ^ 2 + (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * 1 ^ 2 +
              (Polynomial.C v * (Polynomial.X ^ 2 + (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * 0 ^ 2) +
                (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * 0 * 0)
            = Polynomial.C u + (Polynomial.C v * Polynomial.X ^ 2 + Polynomial.C v * Polynomial.X ^ 2) := by ring
          _ = Polynomial.C u + 0 := by rw [h2]
          _ = Polynomial.C u := add_zero _
      · simp [Xelem, Yelem, embA]
    have hrelK : xK ^ 2 + vK * yK ^ 2 = uK := by
      have h := congr_arg (algebraMap LocR K ∘ algebraMap QuadRing LocR) hrelA
      simpa [xK, yK, uK, vK, embR] using h
    have hyK_ne : yK ≠ 0 := by
      intro h0
      have h1 : Yelem = 0 :=
        IsLocalization.injective LocR multSet_le_nonZeroDivisors
          (IsFractionRing.injective LocR K (by simpa [yK] using h0))
      exact Polynomial.X_ne_zero (congr_arg QuadRing.p h1)
    rw [hmap_f, hmap_g]
    exact ⟨quadAlgEquiv hyK_ne hrelK⟩
  -- Apply hmain to obtain an S-algebra isomorphism S[X]/(fS) ≃ₐ[S] S[X]/(gS)
  obtain ⟨eS⟩ := hmain LocR locR_ufd subS subS_isMaximalSubfield fS gS hf_irr hg_irr hfK_irr hgK_irr hisoK
  -- Extract a contradiction: eS(X̄) gives c₀ + c₁ √v with (c₀ + c₁ √v)² = u in F!
  let I1S : Ideal (Polynomial subS) := Ideal.span {fS}
  let I2S : Ideal (Polynomial subS) := Ideal.span {gS}
  let mk1S : Polynomial subS →ₐ[subS] (Polynomial subS ⧸ I1S) := Ideal.Quotient.mkₐ subS I1S
  let mk2S : Polynomial subS →ₐ[subS] (Polynomial subS ⧸ I2S) := Ideal.Quotient.mkₐ subS I2S
  -- Every element of Q2S is represented by a polynomial of degree < 2 (via Euclidean division by gS)
  have hdeg_g : gS.natDegree = 2 := by
    dsimp only [gS]; compute_degree!
  have hg_monic : gS.Monic := by
    dsimp only [gS]
    exact Polynomial.monic_X_pow_sub_C vS (by norm_num)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (eS (mk1S Polynomial.X))
  let rem := p %ₘ gS
  have hrem_deg : rem.natDegree < 2 := by
    have hg_ne1 : gS ≠ 1 := fun h => by rw [h, Polynomial.natDegree_one] at hdeg_g; omega
    have hlt := Polynomial.natDegree_modByMonic_lt p hg_monic hg_ne1
    dsimp only [rem]
    omega
  have hrem_eq : mk2S rem = eS (mk1S Polynomial.X) := by
    have hdiv := Polynomial.modByMonic_add_div p gS
    have h0 : mk2S (gS * (p /ₘ gS)) = 0 := by
      rw [map_mul]
      have hg0 : mk2S gS = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [hg0, zero_mul]
    have hmk : mk2S rem = mk2S p := by
      have := congr_arg mk2S hdiv
      rw [map_add, h0, add_zero] at this
      exact this
    rw [hmk]
    exact hp
  let c₀ : subS := rem.coeff 0
  let c₁ : subS := rem.coeff 1
  have hrem_form : rem = Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X := by
    refine Polynomial.ext fun k => ?_
    match k with
    | 0 => simp [c₀]
    | 1 => simp [c₁]
    | k + 2 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        mul_zero, add_zero, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
        show (1 : ℕ) ≠ k + 2 by omega]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (show rem.natDegree < k + 2 by omega)
  -- Since (mk1S X)² = uS, we have (mk2S rem)² = uS, so gS ∣ (rem² - uS)!
  have hsq1 : (mk1S Polynomial.X) ^ 2 = algebraMap subS (Polynomial subS ⧸ I1S) uS := by
    have h0 : mk1S fS = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    dsimp only [fS] at h0
    rw [map_sub, map_pow, ← Polynomial.algebraMap_eq, AlgHom.commutes] at h0
    exact sub_eq_zero.mp h0
  have hsq2 : (mk2S rem) ^ 2 = algebraMap subS (Polynomial subS ⧸ I2S) uS := by
    rw [hrem_eq, ← map_pow, hsq1]
    exact AlgEquiv.commutes eS uS
  have hmem_span : rem ^ 2 - Polynomial.C uS ∈ I2S := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change mk2S (rem ^ 2 - Polynomial.C uS) = 0
    rw [map_sub, map_pow, ← Polynomial.algebraMap_eq, AlgHom.commutes, hsq2, sub_self]
  rw [Ideal.mem_span_singleton] at hmem_span
  obtain ⟨q, hq⟩ := hmem_span
  have hrem_sq : rem ^ 2 - Polynomial.C uS =
      Polynomial.C (c₁ ^ 2) * Polynomial.X ^ 2 + Polynomial.C (c₀ ^ 2 - uS) := by
    rw [hrem_form]
    rw [char2_add_sq]
    simp only [mul_pow, ← map_pow, map_sub]
    ring
  -- Compare coeff 2 and coeff 0 of rem² - uS = gS * q by polynomial division!
  have hrem_mod : (rem ^ 2 - Polynomial.C uS) =
      Polynomial.C (c₁ ^ 2) * gS + Polynomial.C (c₀ ^ 2 + c₁ ^ 2 * vS - uS) := by
    rw [hrem_sq]
    dsimp only [gS]
    simp only [map_sub, map_add, map_mul, map_pow]
    ring
  have hconst_dvd : gS ∣ Polynomial.C (c₀ ^ 2 + c₁ ^ 2 * vS - uS) := by
    have h1 : Polynomial.C (c₀ ^ 2 + c₁ ^ 2 * vS - uS) = gS * (q - Polynomial.C (c₁ ^ 2)) := by
      rw [mul_sub, ← hq, hrem_mod]
      ring
    exact ⟨q - Polynomial.C (c₁ ^ 2), h1⟩
  have hconst_zero : c₀ ^ 2 + c₁ ^ 2 * vS - uS = 0 := by
    by_contra hne
    obtain ⟨w, hw⟩ := hconst_dvd
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hw
      exact hne (Polynomial.C_eq_zero.mp hw)
    have hdeg_le : gS.natDegree ≤ (Polynomial.C (c₀ ^ 2 + c₁ ^ 2 * vS - uS)).natDegree := by
      rw [hw, Polynomial.natDegree_mul (hg_monic.ne_zero) hw0]
      omega
    rw [hdeg_g, Polynomial.natDegree_C] at hdeg_le
    omega
  -- Pull c₀, c₁ back to F via embR!
  obtain ⟨f₀, hf₀⟩ := c₀.2
  obtain ⟨f₁, hf₁⟩ := c₁.2
  have hF_eq : f₀ ^ 2 + u * 1 ^ 2 + v * f₁ ^ 2 + u * v * 0 ^ 2 = 0 := by
    apply embR_injective
    have hsub : (c₀ : LocR) ^ 2 + (c₁ : LocR) ^ 2 * (vS : LocR) - (uS : LocR) = 0 :=
      congr_arg Subtype.val hconst_zero
    have hsub' : embR f₀ ^ 2 + embR f₁ ^ 2 * embR v - embR u = 0 := by
      rw [hf₀, hf₁]
      exact hsub
    rw [char2_sub_eq_add] at hsub'
    simp only [map_add, map_mul, map_pow, map_one, map_zero]
    calc embR f₀ ^ 2 + embR u * 1 ^ 2 + embR v * embR f₁ ^ 2 + embR u * embR v * 0 ^ 2
        = embR f₀ ^ 2 + embR f₁ ^ 2 * embR v + embR u := by ring
      _ = 0 := hsub'
  have h10 := (frac_sq_indep f₀ 1 f₁ 0 hF_eq).2.1
  exact one_ne_zero h10

end OMA.S_mo_507808.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507808.main) :=
  OMA.S_mo_507808.Disproof.main_disproof
