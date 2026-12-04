import OMAReductions.R_Hilbert17_hilbert_17th_problem_R1_H3_R1
import Mathlib

-- Step Hilbert17.hilbert_17th_problem.R1.H3.R1.H1 (Polynomial IVT for real closed fields)
-- Credit: @green-notes

/-!
Proves the Intermediate Value Theorem for polynomials over any ordered real closed field
(`Hilbert17.hilbert_17th_problem.R1.H3.R1.H1`) by showing every irreducible polynomial over `R`
has degree at most `2` (via Galois theory and 2-Sylow subgroups on the splitting field of
`(X ^ 2 + 1) * f`), then applying strong induction on polynomial degree.
-/


open Polynomial

private lemma q1 {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Irreducible (X ^ 2 + 1 : R[X]) := by
  have z67 : (X ^ 2 + 1 : R[X]).natDegree = 2 := by compute_degree!
  have z62 : ∀ r : R, (X ^ 2 + 1 : R[X]).eval r ≠ 0 := by
    intro r
    simp only [eval_add, eval_pow, eval_X, eval_one]
    have : 0 < r ^ 2 + 1 := by positivity
    exact this.ne'
  have z61 : (X ^ 2 + 1 : R[X]) ≠ 0 := fun h => z62 0 (by simp [h])
  have z89 : ¬ IsUnit (X ^ 2 + 1 : R[X]) := by
    intro hu
    have hd := natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨z89, fun a b z27 => ?_⟩
  have z26 : a ≠ 0 := fun h => z61 (by simp [z27, h])
  have z38 : b ≠ 0 := fun h => z61 (by simp [z27, h])
  have z98 : a.natDegree + b.natDegree = 2 := by
    rw [← natDegree_mul z26 z38, ← z27, z67]
  by_cases ha : a.natDegree = 0
  · left
    obtain ⟨c, hceq⟩ := Polynomial.natDegree_eq_zero.mp ha
    rw [← hceq] at z26 ⊢
    exact Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using z26))
  · by_cases hb : b.natDegree = 0
    · right
      obtain ⟨c, hceq⟩ := Polynomial.natDegree_eq_zero.mp hb
      rw [← hceq] at z38 ⊢
      exact Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using z38))
    · have z80 : a.natDegree = 1 := by omega
      have z87 : a.coeff 1 ≠ 0 := by
        simpa [leadingCoeff, z80] using leadingCoeff_ne_zero.mpr z26
      have z48 : a = C (a.coeff 1) * X + C (a.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp
        · simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C_succ, mul_ite, mul_one, mul_zero, add_zero]
          simp [coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n + 2)]
      let r : R := -(a.coeff 0) / a.coeff 1
      have z82 : a.eval r = 0 := by
        rw [z48]
        simp only [eval_add, eval_mul, eval_C, eval_X, r]
        rw [mul_div_cancel₀ _ z87]
        ring
      exfalso
      apply z62 r
      rw [z27, eval_mul, z82, zero_mul]

private lemma q2 {R L : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] [Field L] [Algebra R L] {i_L : L} (hi : i_L ^ 2 + 1 = 0)
    (z : IntermediateField.adjoin R {i_L}) : IsSquare z := by
  have z45 : ∀ p : R[X], ∃ a b : R, aeval i_L p = algebraMap R L a + algebraMap R L b * i_L := by
    intro p
    let q := p % (X ^ 2 + 1)
    have z95 : q.natDegree < 2 := by
      have z3 : (X ^ 2 + 1 : R[X]).natDegree = 2 := by compute_degree!
      rw [← z3]
      exact natDegree_mod_lt p (by simp [z3])
    have z90 : aeval i_L p = aeval i_L q := by
      have z69 := EuclideanDomain.div_add_mod p (X ^ 2 + 1)
      conv_lhs => rw [← z69]
      simp [q, hi]
    have z9 : q = C (q.coeff 0) + C (q.coeff 1) * X := by
      ext n
      rcases n with _ | _ | n
      · simp
      · simp
      · simp only [coeff_add, coeff_C_succ, coeff_C_mul_X, zero_add]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    refine ⟨q.coeff 0, q.coeff 1, ?_⟩
    rw [z90, z9]
    simp
  obtain ⟨p, s, hzs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := R) (α := i_L) (z : L)).mp z.2
  obtain ⟨a₁, b₁, hp1⟩ := z45 p
  obtain ⟨a₂, b₂, hs1⟩ := z45 s
  have z35 : ∃ a b : R, (z : L) = algebraMap R L a + algebraMap R L b * i_L := by
    by_cases h0 : a₂ = 0 ∧ b₂ = 0
    · refine ⟨0, 0, ?_⟩
      rw [hzs, hs1, h0.1, h0.2]
      simp
    · have z17 : 0 < a₂ ^ 2 + b₂ ^ 2 := by
        rcases not_and_or.mp h0 with z81 | z83
        · have : 0 < a₂ ^ 2 := sq_pos_of_ne_zero z81
          nlinarith [sq_nonneg b₂]
        · have : 0 < b₂ ^ 2 := sq_pos_of_ne_zero z83
          nlinarith [sq_nonneg a₂]
      have z54 : aeval i_L s ≠ 0 := by
        intro z63
        rw [hs1] at z63
        have z8 : (algebraMap R L a₂ + algebraMap R L b₂ * i_L) *
            (algebraMap R L a₂ - algebraMap R L b₂ * i_L) = algebraMap R L (a₂ ^ 2 + b₂ ^ 2) := by
          simp only [map_add, map_pow]
          linear_combination -(algebraMap R L b₂ ^ 2) * hi
        rw [z63, zero_mul] at z8
        have z59 : algebraMap R L (a₂ ^ 2 + b₂ ^ 2) = 0 := z8.symm
        have : a₂ ^ 2 + b₂ ^ 2 = 0 := (map_eq_zero (algebraMap R L)).mp z59
        linarith
      let z1 := a₂ ^ 2 + b₂ ^ 2
      refine ⟨(a₁ * a₂ + b₁ * b₂) / z1, (b₁ * a₂ - a₁ * b₂) / z1, ?_⟩
      rw [hzs, div_eq_iff z54]
      rw [hp1, hs1]
      have z6 : (z1 : R) ≠ 0 := z17.ne'
      have z31 : algebraMap R L ((a₁ * a₂ + b₁ * b₂) / z1 * a₂ - (b₁ * a₂ - a₁ * b₂) / z1 * b₂) =
          algebraMap R L a₁ := by
        congr 1
        field_simp [z6]
        ring
      have z22 : algebraMap R L ((a₁ * a₂ + b₁ * b₂) / z1 * b₂ + (b₁ * a₂ - a₁ * b₂) / z1 * a₂) =
          algebraMap R L b₁ := by
        congr 1
        field_simp [z6]
        ring
      calc
        algebraMap R L a₁ + algebraMap R L b₁ * i_L
          = algebraMap R L ((a₁ * a₂ + b₁ * b₂) / z1 * a₂ - (b₁ * a₂ - a₁ * b₂) / z1 * b₂) +
            algebraMap R L ((a₁ * a₂ + b₁ * b₂) / z1 * b₂ + (b₁ * a₂ - a₁ * b₂) / z1 * a₂) * i_L := by
              rw [z31, z22]
        _ = (algebraMap R L ((a₁ * a₂ + b₁ * b₂) / z1) +
              algebraMap R L ((b₁ * a₂ - a₁ * b₂) / z1) * i_L) *
            (algebraMap R L a₂ + algebraMap R L b₂ * i_L) := by
              simp only [map_sub, map_add, map_mul]
              linear_combination -(algebraMap R L ((b₁ * a₂ - a₁ * b₂) / z1) * algebraMap R L b₂) * hi
  obtain ⟨a, b, hz_eq⟩ := z35
  have z85 : ∃ d : R, 0 ≤ d ∧ d ^ 2 = a ^ 2 + b ^ 2 := by
    obtain ⟨d, hd⟩ := (IsRealClosed.nonneg_iff_isSquare (R := R)).mp (by positivity : 0 ≤ a ^ 2 + b ^ 2)
    rcases le_total 0 d with z76 | hd0
    · exact ⟨d, z76, by linear_combination -hd⟩
    · exact ⟨-d, neg_nonneg.mpr hd0, by linear_combination -hd⟩
  obtain ⟨d, hd0, hdsq⟩ := z85
  have z84 : a ^ 2 ≤ d ^ 2 := by nlinarith [sq_nonneg b]
  have z37 : |a| ≤ d := by
    rw [← abs_of_nonneg hd0]
    exact sq_le_sq.mp z84
  have z65 : 0 ≤ (d + a) / 2 := by
    have := neg_le_of_abs_le z37
    linarith
  have z66 : 0 ≤ (d - a) / 2 := by
    have := le_of_abs_le z37
    linarith
  have z56 : ∃ u : R, 0 ≤ u ∧ u ^ 2 = (d + a) / 2 := by
    obtain ⟨u, hu⟩ := (IsRealClosed.nonneg_iff_isSquare (R := R)).mp z65
    rcases le_total 0 u with z77 | hu0
    · exact ⟨u, z77, by linear_combination -hu⟩
    · exact ⟨-u, neg_nonneg.mpr hu0, by linear_combination -hu⟩
  have z58 : ∃ v : R, 0 ≤ v ∧ v ^ 2 = (d - a) / 2 := by
    obtain ⟨v, hv⟩ := (IsRealClosed.nonneg_iff_isSquare (R := R)).mp z66
    rcases le_total 0 v with z78 | hv0
    · exact ⟨v, z78, by linear_combination -hv⟩
    · exact ⟨-v, neg_nonneg.mpr hv0, by linear_combination -hv⟩
  obtain ⟨u, hu0, husq⟩ := z56
  obtain ⟨v, hv0, hvsq⟩ := z58
  have z14 : (2 * u * v) ^ 2 = b ^ 2 := by
    have : 4 * (u ^ 2 * v ^ 2) = d ^ 2 - a ^ 2 := by rw [husq, hvsq]; ring
    nlinarith [hdsq]
  have z13 : 2 * u * v = |b| := by
    have h0 : 0 ≤ 2 * u * v := by positivity
    rw [← sq_abs b] at z14
    exact (sq_eq_sq₀ h0 (abs_nonneg b)).mp z14
  let v' : R := if 0 ≤ b then v else -v
  have z57 : v' ^ 2 = (d - a) / 2 := by
    by_cases hb : 0 ≤ b <;> simp [v', hb, hvsq]
  have z73 : 2 * u * v' = b := by
    by_cases hb : 0 ≤ b
    · simp only [v', hb, ↓reduceIte]
      rw [z13, abs_of_nonneg hb]
    · simp only [v', hb, ↓reduceIte, mul_neg]
      rw [z13, abs_of_neg (lt_of_not_ge hb), neg_neg]
  let wL : L := algebraMap R L u + algebraMap R L v' * i_L
  have z34 : wL ∈ IntermediateField.adjoin R {i_L} := by
    apply add_mem
    · exact IntermediateField.algebraMap_mem _ u
    · exact mul_mem (IntermediateField.algebraMap_mem _ v') (IntermediateField.mem_adjoin_simple_self R i_L)
  refine ⟨⟨wL, z34⟩, Subtype.ext ?_⟩
  simp only [MulMemClass.coe_mul, wL]
  calc
    (z : L) = algebraMap R L a + algebraMap R L b * i_L := hz_eq
    _ = algebraMap R L (u ^ 2 - v' ^ 2) + algebraMap R L (2 * u * v') * i_L := by
        rw [husq, z57, z73]
        have : (d + a) / 2 - (d - a) / 2 = a := by ring
        rw [this]
    _ = (algebraMap R L u + algebraMap R L v' * i_L) * (algebraMap R L u + algebraMap R L v' * i_L) := by
        simp only [map_sub, map_pow, map_mul, map_ofNat]
        linear_combination -(algebraMap R L v' ^ 2) * hi

private lemma q3 {R : Type} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {f : R[X]} (hf : Irreducible f) :
    f.natDegree ≤ 2 := by
  let g : R[X] := (X ^ 2 + 1) * f
  have z86 : f ≠ 0 := hf.ne_zero
  have z60 : g ≠ 0 := mul_ne_zero (q1 (R := R)).ne_zero z86
  let L := g.SplittingField
  have : FiniteDimensional R L := inferInstance
  have : Normal R L := inferInstance
  have : Algebra.IsSeparable R L := inferInstance
  have : IsGalois R L := ⟨⟩
  let G := L ≃ₐ[R] L
  have : Finite G := inferInstance
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have z29 : IsPGroup 2 G := by
    obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 2 G))
    let E := IntermediateField.fixedField (S : Subgroup G)
    have z36 : Module.finrank R E = (S : Subgroup G).index := by
      have h1 : Module.finrank R E * Module.finrank E L = Module.finrank R L :=
        Module.finrank_mul_finrank R E L
      have h2 : Module.finrank E L = Nat.card (S : Subgroup G) :=
        IntermediateField.finrank_fixedField_eq_card (S : Subgroup G)
      have h3 : Module.finrank R L = Nat.card G :=
        (IsGalois.card_aut_eq_finrank R L).symm
      have h4 : (S : Subgroup G).index * Nat.card (S : Subgroup G) = Nat.card G :=
        Subgroup.index_mul_card (S : Subgroup G)
      have z44 : 0 < Nat.card (S : Subgroup G) := Nat.card_pos
      nlinarith
    have z72 : Odd (Module.finrank R E) := by
      rw [z36, Nat.odd_iff]
      have z94 : ¬ 2 ∣ (S : Subgroup G).index := S.not_dvd_index
      omega
    obtain ⟨α, hα⟩ := Field.exists_primitive_element R E
    have z21 : (minpoly R α).natDegree = Module.finrank R E := by
      rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite R α), hα, IntermediateField.finrank_top']
    have z23 : Odd (minpoly R α).natDegree := z21 ▸ z72
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree z23
    have z71 : Irreducible (minpoly R α) := minpoly.irreducible (IsIntegral.of_finite R α)
    have z93 : (minpoly R α).natDegree = 1 := by
      obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      rcases z71.isUnit_or_isUnit hs with z0 | z0
      · exfalso
        have := natDegree_eq_zero_of_isUnit z0
        rw [natDegree_X_sub_C] at this
        omega
      · rw [hs, natDegree_mul (X_sub_C_ne_zero r) z0.ne_zero, natDegree_X_sub_C,
          natDegree_eq_zero_of_isUnit z0]
    have z52 : (S : Subgroup G).index = 1 := by omega
    have z47 : (S : Subgroup G) = ⊤ := Subgroup.index_eq_one.mp z52
    have z46 : IsPGroup 2 (⊤ : Subgroup G) := z47 ▸ S.isPGroup'
    exact z46.of_equiv Subgroup.topEquiv
  have z4 : Splits (g.map (algebraMap R L)) := Polynomial.SplittingField.splits g
  have z12 : Splits ((X ^ 2 + 1 : R[X]).map (algebraMap R L)) :=
    z4.of_dvd (Polynomial.map_ne_zero z60) (Polynomial.map_dvd _ (dvd_mul_right _ _))
  obtain ⟨i_L, hi_L⟩ := z12.exists_eval_eq_zero (by
    rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree (q1 (R := R)).ne_zero]
    have : (X ^ 2 + 1 : R[X]).natDegree = 2 := by compute_degree!
    simp [this])
  have z7 : i_L ^ 2 + 1 = 0 := by
    simpa [Polynomial.eval_map] using hi_L
  let K₀ : IntermediateField R L := IntermediateField.adjoin R {i_L}
  have : FiniteDimensional K₀ L := FiniteDimensional.right R K₀ L
  have z5 : Module.finrank K₀ L = 1 := by
    obtain ⟨k, hk⟩ := z29.exists_card_eq
    have z19 : Module.finrank K₀ L ∣ 2 ^ k := by
      rw [← hk, IsGalois.card_aut_eq_finrank R L, ← Module.finrank_mul_finrank R K₀ L]
      exact dvd_mul_left _ _
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp z19
    by_cases hm0 : m = 0
    · rw [hm, hm0, pow_zero]
    · exfalso
      have z88 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      let G₀ := L ≃ₐ[K₀] L
      have : Finite G₀ := inferInstance
      have z16 : Nat.card G₀ = 2 ^ m := by
        rw [IsGalois.card_aut_eq_finrank K₀ L, hm]
      have z20 : 2 ^ (m - 1) ∣ Nat.card G₀ := by
        rw [z16]
        exact Nat.pow_dvd_pow 2 (Nat.sub_le m 1)
      obtain ⟨M, hMcard⟩ := Sylow.exists_subgroup_card_pow_prime 2 z20
      let K₁ : IntermediateField K₀ L := IntermediateField.fixedField M
      have z41 : Module.finrank K₁ L = 2 ^ (m - 1) := by
        rw [IntermediateField.finrank_fixedField_eq_card]
        exact hMcard
      have z10 : Module.finrank K₀ K₁ = 2 := by
        have z8 : Module.finrank K₀ K₁ * Module.finrank K₁ L = Module.finrank K₀ L :=
          Module.finrank_mul_finrank K₀ K₁ L
        rw [z41, hm] at z8
        have z97 : 2 ^ m = 2 * 2 ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel z88, pow_succ']
        have z44 : 0 < 2 ^ (m - 1) := by positivity
        nlinarith
      have z70 : FiniteDimensional K₀ K₁ :=
        Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K₀ K₁)
      have z32 : (⊥ : IntermediateField K₀ K₁) ≠ ⊤ := by
        intro z64
        have := congrArg (fun E : IntermediateField K₀ K₁ => Module.finrank K₀ E) z64
        simp only [IntermediateField.finrank_bot, IntermediateField.finrank_top', z10] at this
        omega
      have z30 : ∃ β : K₁, β ∉ (⊥ : IntermediateField K₀ K₁) := by
        by_contra hall
        push Not at hall
        apply z32
        ext x
        simp [hall x]
      obtain ⟨β, hβ⟩ := z30
      have z2 : IsIntegral K₀ β := IsIntegral.of_finite K₀ β
      have z50 : (minpoly K₀ β).natDegree ∣ 2 := by
        rw [← z10]
        exact minpoly.degree_dvd z2
      have z68 : (minpoly K₀ β).natDegree ≠ 1 := by
        intro h1
        apply hβ
        have z55 : Module.finrank K₀ (IntermediateField.adjoin K₀ {β}) = 1 := by
          rw [IntermediateField.adjoin.finrank z2, h1]
        have z49 : IntermediateField.adjoin K₀ {β} = ⊥ :=
          IntermediateField.finrank_eq_one_iff.mp z55
        rw [← z49]
        exact IntermediateField.mem_adjoin_simple_self K₀ β
      have z3 : (minpoly K₀ β).natDegree = 2 := by
        have z44 : 0 < (minpoly K₀ β).natDegree := minpoly.natDegree_pos z2
        have z96 : (minpoly K₀ β).natDegree ≤ 2 := Nat.le_of_dvd (by norm_num) z50
        omega
      let q := minpoly K₀ β
      have z25 : q.Monic := minpoly.monic z2
      have z75 : q.natDegree = 2 := z3
      have z91 : q.coeff 2 = 1 := by simpa [q, z3] using z25.coeff_natDegree
      have z9 : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
        ext n
        rcases n with _ | _ | _ | n
        · simp
        · simp
        · simp [z91]
        · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C_succ,
            mul_ite, mul_one, mul_zero, add_zero]
          have h2 : n + 3 ≠ 2 := by omega
          simp [h2, coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 3)]
      let z15 : K₀ := (q.coeff 1) ^ 2 - 4 * q.coeff 0
      obtain ⟨d, hd⟩ := q2 z7 z15
      have z28 : d ^ 2 = z15 := by linear_combination -hd
      let r : K₀ := (-(q.coeff 1) + d) / 2
      have z33 : q.IsRoot r := by
        rw [Polynomial.IsRoot]
        have h2 : (2 : K₀) ≠ 0 := two_ne_zero
        have h4 : 4 * q.eval r = (2 * r + q.coeff 1) ^ 2 - ((q.coeff 1) ^ 2 - 4 * q.coeff 0) := by
          conv_lhs => rw [z9]
          simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
          ring
        have z92 : 2 * r + q.coeff 1 = d := by
          dsimp [r]
          rw [mul_div_cancel₀ _ h2]
          ring
        have z79 : 4 * q.eval r = 0 := by rw [h4, z92]; dsimp [z15] at z28; rw [z28, sub_self]
        exact (mul_eq_zero.mp z79).resolve_left (by norm_num)
      have z43 : Irreducible q := minpoly.irreducible z2
      have z74 : q.natDegree = 1 := by
        obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr z33
        rcases z43.isUnit_or_isUnit hs with z0 | z0
        · exfalso
          have := natDegree_eq_zero_of_isUnit z0
          rw [natDegree_X_sub_C] at this
          omega
        · rw [hs, natDegree_mul (X_sub_C_ne_zero r) z0.ne_zero, natDegree_X_sub_C,
            natDegree_eq_zero_of_isUnit z0]
      omega
  have z40 : Module.finrank R K₀ ≤ 2 := by
    have z42 : IsIntegral R i_L := ⟨X ^ 2 + 1, by monicity!, by simp [z7]⟩
    rw [IntermediateField.adjoin.finrank z42]
    have z39 : minpoly R i_L ∣ (X ^ 2 + 1 : R[X]) := minpoly.dvd R i_L (by simp [z7])
    have z53 := Polynomial.natDegree_le_of_dvd z39 (q1 (R := R)).ne_zero
    exact z53.trans (by compute_degree!)
  have z51 : Module.finrank R L ≤ 2 := by
    rw [← Module.finrank_mul_finrank R K₀ L, z5, mul_one]
    exact z40
  have z11 : Splits (f.map (algebraMap R L)) :=
    z4.of_dvd (Polynomial.map_ne_zero z60) (Polynomial.map_dvd _ (dvd_mul_left _ _))
  have z18 : f.natDegree ∣ Module.finrank R L := hf.natDegree_dvd_finrank z11
  have z24 : 0 < Module.finrank R L := Module.finrank_pos
  exact (Nat.le_of_dvd z24 z18).trans z51


open Polynomial in
theorem OMA.solution : OMA.R_Hilbert17_hilbert_17th_problem_R1_H3_R1.H1 := by
  intro R _ _ _ _ p a b z34 ha hb
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_cases hdeg0 : p.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
      simp only [eval_C] at ha hb
      linarith
    · by_cases hirr : Irreducible p
      · have z35 : p.natDegree ≤ 2 := q3 hirr
        have z8 : p.natDegree = 1 ∨ p.natDegree = 2 := by omega
        rcases z8 with h1 | h2
        · let u := p.coeff 1
          let v := p.coeff 0
          have hu : u ≠ 0 := by
            intro h
            have z9 : p.leadingCoeff = 0 := by simpa [u, leadingCoeff, h1] using h
            exact leadingCoeff_ne_zero.mpr hirr.ne_zero z9
          have z0 : p = C u * X + C v := by
            ext n
            rcases n with _ | _ | n
            · simp [v]
            · simp [u]
            · simp only [coeff_add, coeff_C_mul_X, coeff_C_succ, add_zero]
              split_ifs with h
              · omega
              · exact coeff_eq_zero_of_natDegree_lt (by omega)
          have z36 : u * a + v < 0 := by simpa [z0] using ha
          have z37 : 0 < u * b + v := by simpa [z0] using hb
          have z5 : 0 < u := by nlinarith
          refine ⟨-v / u, ?_, ?_, ?_⟩
          · rw [lt_div_iff₀ z5]; linarith
          · rw [div_lt_iff₀ z5]; linarith
          · simp [z0, mul_div_cancel₀ _ hu]
        · let u := p.coeff 2
          let v := p.coeff 1
          let w := p.coeff 0
          have hu : u ≠ 0 := by
            intro h
            have z9 : p.leadingCoeff = 0 := by simpa [u, leadingCoeff, h2] using h
            exact leadingCoeff_ne_zero.mpr hirr.ne_zero z9
          have z0 : p = C u * X ^ 2 + C v * X + C w := by
            ext n
            rcases n with _ | _ | _ | n
            · simp [w]
            · simp [v]
            · simp [u]
            · simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, mul_ite, mul_one, mul_zero,
                coeff_C_succ]
              have h2 : n + 3 ≠ 2 := by omega
              simp [h2, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 3)]
          have z18 : v ^ 2 - 4 * u * w < 0 := by
            by_contra hdisc
            have z6 : 0 ≤ v ^ 2 - 4 * u * w := le_of_not_gt hdisc
            obtain ⟨z1, hd⟩ := (IsRealClosed.nonneg_iff_isSquare (R := R)).mp z6
            have z21 : z1 ^ 2 = v ^ 2 - 4 * u * w := by linear_combination -hd
            let r : R := (-v + z1) / (2 * u)
            have z7 : p.IsRoot r := by
              rw [Polynomial.IsRoot]
              have z25 : 2 * u ≠ 0 := mul_ne_zero two_ne_zero hu
              have h4 : 4 * u * p.eval r = (2 * u * r + v) ^ 2 - (v ^ 2 - 4 * u * w) := by
                rw [z0]
                simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
                ring
              have z28 : 2 * u * r + v = z1 := by
                dsimp [r]
                rw [mul_div_cancel₀ _ z25]
                ring
              have z26 : 4 * u * p.eval r = 0 := by rw [h4, z28, z21, sub_self]
              exact (mul_eq_zero.mp z26).resolve_left (mul_ne_zero (by norm_num) hu)
            have : p.natDegree = 1 := by
              obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr z7
              rcases hirr.isUnit_or_isUnit hs with z2 | z2
              · exfalso
                have := natDegree_eq_zero_of_isUnit z2
                rw [natDegree_X_sub_C] at this
                omega
              · rw [hs, natDegree_mul (X_sub_C_ne_zero r) z2.ne_zero, natDegree_X_sub_C,
                  natDegree_eq_zero_of_isUnit z2]
            omega
          have z31 : 0 < 4 * u * p.eval a := by
            rw [z0]
            simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
            nlinarith [sq_nonneg (2 * u * a + v)]
          have z32 : 0 < 4 * u * p.eval b := by
            rw [z0]
            simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
            nlinarith [sq_nonneg (2 * u * b + v)]
          nlinarith
      · have z19 : p ≠ 0 := by intro h; simp [h] at ha
        have z22 : ¬ IsUnit p := fun hu => hdeg0 (natDegree_eq_zero_of_isUnit hu)
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨q, r, hpqr, hqnu, hrnu⟩ := hirr z22
        have z10 : q ≠ 0 := fun h => z19 (by simp [hpqr, h])
        have z13 : r ≠ 0 := fun h => z19 (by simp [hpqr, h])
        have z29 : 0 < q.natDegree := by
          by_contra h0
          obtain ⟨c, hceq⟩ := Polynomial.natDegree_eq_zero.mp (by omega : q.natDegree = 0)
          rw [← hceq] at hqnu z10
          exact hqnu (Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using z10)))
        have z30 : 0 < r.natDegree := by
          by_contra h0
          obtain ⟨c, hceq⟩ := Polynomial.natDegree_eq_zero.mp (by omega : r.natDegree = 0)
          rw [← hceq] at hrnu z13
          exact hrnu (Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using z13)))
        have z33 : q.natDegree + r.natDegree = d := by
          rw [← natDegree_mul z10 z13, ← hpqr, hn]
        have z27 : q.eval a ≠ 0 := fun h => by
          have : p.eval a = 0 := by rw [hpqr, eval_mul, h, zero_mul]
          linarith
        have z20 : q.eval b ≠ 0 := fun h => by
          have : p.eval b = 0 := by rw [hpqr, eval_mul, h, zero_mul]
          linarith
        have z38 : r.eval a ≠ 0 := fun h => by
          have : p.eval a = 0 := by rw [hpqr, eval_mul, h, mul_zero]
          linarith
        have z39 : r.eval b ≠ 0 := fun h => by
          have : p.eval b = 0 := by rw [hpqr, eval_mul, h, mul_zero]
          linarith
        have z23 : q.eval a * r.eval a < 0 := by simpa [hpqr] using ha
        have z24 : 0 < q.eval b * r.eval b := by simpa [hpqr] using hb
        rcases lt_or_gt_of_ne z27 with z12 | z11
        · rcases lt_or_gt_of_ne z20 with z4 | z3
          · have z14 : 0 < r.eval a := by nlinarith
            have z17 : r.eval b < 0 := by nlinarith
            obtain ⟨c, hac, hcb, hrc⟩ := ih r.natDegree (by omega) (-r) (by simp [z14]) (by simp [z17]) (natDegree_neg r)
            exact ⟨c, hac, hcb, by rw [hpqr, eval_mul, show r.eval c = 0 by simpa using hrc, mul_zero]⟩
          · obtain ⟨c, hac, hcb, hqc⟩ := ih q.natDegree (by omega) q z12 z3 rfl
            exact ⟨c, hac, hcb, by rw [hpqr, eval_mul, hqc, zero_mul]⟩
        · rcases lt_or_gt_of_ne z20 with z4 | z3
          · obtain ⟨c, hac, hcb, hqc⟩ := ih q.natDegree (by omega) (-q) (by simp [z11]) (by simp [z4]) (natDegree_neg q)
            exact ⟨c, hac, hcb, by rw [hpqr, eval_mul, show q.eval c = 0 by simpa using hqc, zero_mul]⟩
          · have z15 : r.eval a < 0 := by nlinarith
            have z16 : 0 < r.eval b := by nlinarith
            obtain ⟨c, hac, hcb, hrc⟩ := ih r.natDegree (by omega) r z15 z16 rfl
            exact ⟨c, hac, hcb, by rw [hpqr, eval_mul, hrc, mul_zero]⟩
