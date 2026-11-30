import OMAStatements.S_mo_312554

-- Problem: discriminant of an order vs. discriminants of the basis elements (MathOverflow 312554)
-- Upstream: formal-conjectures statements/mo-312554.lean (declaration OMA.S_mo_312554.main)
-- Credit: @yhay81
-- Disproof: K = Q(zeta_8) = Q(i, sqrt 2), O = Z[i, sqrt 2] with basis 1, i, sqrt 2, i sqrt 2.
-- Each non-unit basis element w has w^2 in Z, so 1, w, w^2, w^3 are dependent and D(w) = 0;
-- the gcd is 0, while disc(O) = det diag(4, -4, 8, -8) = 1024.

namespace OMA.P312554

open Polynomial

abbrev K := CyclotomicField 8 ℚ

instance ne8 : NeZero ((8 : ℕ) : ℚ) := ⟨by norm_num⟩

instance cyc8 : IsCyclotomicExtension {8} ℚ K := CyclotomicField.isCyclotomicExtension 8 ℚ

noncomputable def z : K := IsCyclotomicExtension.zeta 8 ℚ K

theorem hz : IsPrimitiveRoot z 8 := IsCyclotomicExtension.zeta_spec 8 ℚ K

theorem z4 : z ^ 4 = -1 := by
  have h8 : (z ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
  have h4 : z ^ 4 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have : (z ^ 4 - 1) * (z ^ 4 + 1) = 0 := by linear_combination h8
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) h4
  · linear_combination h

theorem finrank_K : Module.finrank ℚ K = 4 := by
  rw [IsCyclotomicExtension.finrank (n := 8) (L := K) (cyclotomic.irreducible_rat (n := 8) (by norm_num))]
  decide

theorem minpoly_deg : (minpoly ℚ z).natDegree = 4 := by
  rw [← cyclotomic_eq_minpoly_rat hz (by norm_num), natDegree_cyclotomic]
  decide

theorem indep (a0 a1 a2 a3 : ℚ)
    (h : (a0 : K) + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  set p : ℚ[X] := C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 with hp
  have hev : aeval z p = 0 := by
    simp only [hp, map_add, map_mul, aeval_C, aeval_X, map_pow]
    simpa [Algebra.algebraMap_eq_smul_one] using h
  by_contra hne
  have p0 : p ≠ 0 := by
    intro h0
    apply hne
    have c0 := congrArg (fun q => coeff q 0) h0
    have c1 := congrArg (fun q => coeff q 1) h0
    have c2 := congrArg (fun q => coeff q 2) h0
    have c3 := congrArg (fun q => coeff q 3) h0
    simp [hp, coeff_X, coeff_X_pow, coeff_C] at c0 c1 c2 c3
    exact ⟨c0, c1, c2, c3⟩
  have hd := minpoly.degree_le_of_ne_zero ℚ z p0 hev
  have hdeg : p.degree ≤ 3 := by
    simp only [hp]
    compute_degree
  have : (minpoly ℚ z).degree = 4 := by
    rw [degree_eq_natDegree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) z)), minpoly_deg]
    rfl
  have := le_trans hd hdeg
  rw [‹(minpoly ℚ z).degree = 4›] at this
  exact absurd this (by decide)

noncomputable def ii : K := z ^ 2
noncomputable def sq : K := z - z ^ 3
noncomputable def tt : K := z + z ^ 3

/-- `g 0 + g 1 * i + g 2 * √2 + g 3 * i√2`. -/
noncomputable def E (g : Fin 4 → ℤ) : K :=
  (g 0 : K) + (g 1 : K) * ii + (g 2 : K) * sq + (g 3 : K) * tt

def mulv (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 0 - a 1 * b 1 + 2 * a 2 * b 2 - 2 * a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + 2 * a 2 * b 3 + 2 * a 3 * b 2,
    a 0 * b 2 + a 2 * b 0 - a 1 * b 3 - a 3 * b 1,
    a 0 * b 3 + a 3 * b 0 + a 1 * b 2 + a 2 * b 1]

theorem ii2 : ii * ii = -1 := by have h4 := z4; simp only [ii]; linear_combination h4
theorem sq2 : sq * sq = 2 := by have h4 := z4; simp only [sq]; linear_combination (z ^ 2 - 2) * h4
theorem tt2 : tt * tt = -2 := by have h4 := z4; simp only [tt]; linear_combination (z ^ 2 + 2) * h4
theorem iisq : ii * sq = tt := by have h4 := z4; simp only [ii, sq, tt]; linear_combination (-z) * h4
theorem iitt : ii * tt = -sq := by have h4 := z4; simp only [ii, sq, tt]; linear_combination z * h4
theorem sqtt : sq * tt = 2 * ii := by
  have h4 := z4; simp only [ii, sq, tt]; linear_combination (-z ^ 2) * h4

theorem E_mul (a b : Fin 4 → ℤ) : E a * E b = E (mulv a b) := by
  have e0 : mulv a b 0 = a 0 * b 0 - a 1 * b 1 + 2 * a 2 * b 2 - 2 * a 3 * b 3 := rfl
  have e1 : mulv a b 1 = a 0 * b 1 + a 1 * b 0 + 2 * a 2 * b 3 + 2 * a 3 * b 2 := rfl
  have e2 : mulv a b 2 = a 0 * b 2 + a 2 * b 0 - a 1 * b 3 - a 3 * b 1 := rfl
  have e3 : mulv a b 3 = a 0 * b 3 + a 3 * b 0 + a 1 * b 2 + a 2 * b 1 := rfl
  simp only [E, e0, e1, e2, e3]
  push_cast
  linear_combination (↑(a 1) * ↑(b 1) : K) * ii2 + (↑(a 2) * ↑(b 2) : K) * sq2 +
    (↑(a 3) * ↑(b 3) : K) * tt2 + (↑(a 1) * ↑(b 2) + ↑(a 2) * ↑(b 1) : K) * iisq +
    (↑(a 1) * ↑(b 3) + ↑(a 3) * ↑(b 1) : K) * iitt +
    (↑(a 2) * ↑(b 3) + ↑(a 3) * ↑(b 2) : K) * sqtt

theorem E_add (a b : Fin 4 → ℤ) : E (a + b) = E a + E b := by
  simp only [E, Pi.add_apply, Int.cast_add]; ring

theorem E_neg (a : Fin 4 → ℤ) : E (-a) = -E a := by
  simp only [E, Pi.neg_apply, Int.cast_neg]; ring

theorem E_zero : E 0 = 0 := by simp [E]

theorem E_one : E ![1, 0, 0, 0] = 1 := by simp [E]

theorem E_inj (g : Fin 4 → ℤ) (h : E g = 0) : g = 0 := by
  have h4 := z4
  have key : ((g 0 : ℚ) : K) + ((g 2 + g 3 : ℤ) : ℚ) * z + ((g 1 : ℤ) : ℚ) * z ^ 2 +
      ((g 3 - g 2 : ℤ) : ℚ) * z ^ 3 = 0 := by
    rw [← h]
    simp only [E, ii, sq, tt]
    push_cast
    ring
  obtain ⟨h0, h1, h2, h3⟩ := indep _ _ _ _ key
  have e0 : g 0 = 0 := by exact_mod_cast h0
  have e1 : g 2 + g 3 = 0 := by exact_mod_cast h1
  have e2 : g 1 = 0 := by exact_mod_cast h2
  have e3 : g 3 - g 2 = 0 := by exact_mod_cast h3
  funext k
  fin_cases k <;> simp <;> omega

/-- The order `ℤ[i, √2]`. -/
noncomputable def O : Subring K where
  carrier := Set.range E
  one_mem' := ⟨![1, 0, 0, 0], E_one⟩
  zero_mem' := ⟨0, E_zero⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, E_add a b⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, E_neg a⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨mulv a b, (E_mul a b).symm⟩

noncomputable def L : (Fin 4 → ℤ) →ₗ[ℤ] O where
  toFun g := ⟨E g, g, rfl⟩
  map_add' a b := Subtype.ext (E_add a b)
  map_smul' c a := by
    apply Subtype.ext
    simp only [E, Pi.smul_apply, smul_eq_mul, Int.cast_mul, eq_intCast, SubringClass.coe_intCast,
      Subring.coe_mul, Subring.coe_add, zsmul_eq_mul]
    push_cast
    ring

theorem L_coe (g : Fin 4 → ℤ) : ((L g : O) : K) = E g := rfl

theorem L_bij : Function.Bijective L := by
  constructor
  · intro a b h
    have h' : E (a - b) = 0 := by
      rw [sub_eq_add_neg, E_add, E_neg]
      have := congrArg Subtype.val h
      simp only [L_coe] at this
      rw [this]; ring
    exact sub_eq_zero.1 (E_inj _ h')
  · rintro ⟨_, g, rfl⟩
    exact ⟨g, rfl⟩

noncomputable def eqv : (Fin 4 → ℤ) ≃ₗ[ℤ] O := LinearEquiv.ofBijective L L_bij

noncomputable def bas : Module.Basis (Fin 4) ℤ O := Module.Basis.ofEquivFun eqv.symm

theorem bas_apply (k : Fin 4) : bas k = L (Pi.single k 1) := by
  simp [bas, eqv, Module.Basis.ofEquivFun]

theorem bas_repr (g : Fin 4 → ℤ) (k : Fin 4) : bas.repr (L g) k = g k := by
  have : bas.equivFun (L g) = g := by
    simp [bas, Module.Basis.equivFun_ofEquivFun, eqv]
  calc bas.repr (L g) k = bas.equivFun (L g) k := rfl
    _ = g k := by rw [this]

theorem L_mul (a b : Fin 4 → ℤ) : L a * L b = L (mulv a b) :=
  Subtype.ext (E_mul a b)

theorem trace_L (g : Fin 4 → ℤ) : Algebra.trace ℤ O (L g) = 4 * g 0 := by
  rw [Algebra.trace_eq_matrix_trace bas, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, bas_apply, L_mul, bas_repr,
    Fin.sum_univ_four]
  simp [mulv]
  ring

theorem bas_zero : bas 0 = 1 := by
  rw [bas_apply]
  apply Subtype.ext
  rw [L_coe]
  simp [E]

theorem discr_bas : Algebra.discr ℤ bas = 1024 := by
  have hM : Algebra.traceMatrix ℤ bas = !![4, 0, 0, 0; 0, -4, 0, 0; 0, 0, 8, 0; 0, 0, 0, -8] := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, bas_apply, bas_apply, L_mul, trace_L]
    fin_cases i <;> fin_cases j <;> simp [mulv]
  rw [Algebra.discr_def, hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]

theorem pow_discr (β : O) (c : ℤ) (h : (β : K) * β = c) :
    Algebra.discr ℤ (fun i : Fin 4 => β ^ (i : ℕ)) = 0 := by
  apply Algebra.discr_zero_of_not_linearIndependent
  rw [Fintype.not_linearIndependent_iff]
  refine ⟨![-c, 0, 1, 0], ?_, 2, by simp⟩
  apply Subtype.ext
  simp [Fin.sum_univ_four, pow_two, h]

theorem coe_bas (k : Fin 4) : ((bas k : O) : K) = E (Pi.single k 1) := by
  rw [bas_apply, L_coe]

theorem pows_zero (j : Fin 3) : Algebra.discr ℤ (fun i : Fin 4 => bas j.succ ^ (i : ℕ)) = 0 := by
  fin_cases j
  · apply pow_discr _ (-1)
    rw [coe_bas]; simp [E, ii2]
  · apply pow_discr _ 2
    rw [coe_bas]; simp [E, sq2]
  · apply pow_discr _ (-2)
    rw [coe_bas]; simp [E, tt2]

end OMA.P312554

open OMA.S_mo_312554 OMA.P312554 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312554.main) := by
  intro h
  have hc := h K 3 O bas (by norm_num) finrank_K bas_zero
  rw [discr_bas] at hc
  have h0 : (Finset.univ.gcd fun j : Fin 3 =>
      (Algebra.discr ℤ fun i : Fin (3 + 1) => bas j.succ ^ (i : ℕ)).natAbs) = 0 := by
    rw [Finset.gcd_eq_zero_iff]
    intro j _
    simp [pows_zero j]
  rw [h0] at hc
  norm_num at hc
