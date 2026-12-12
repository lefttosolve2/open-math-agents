import OMAStatements.S_mo_364760
import Mathlib

namespace OMA.Sol364760
open OMA.S_mo_364760 Polynomial

theorem flat_mul (p q : Qtu) (hp : InFlatFamily p) (hq : InFlatFamily q) :
    ((p * q).coeff 1) = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp

theorem flatI (p q : Qtu) (hp : InFlatFamily p) (hq : InFlatFamily q) :
    InFlatFamily (p * q) := by
  unfold InFlatFamily at *
  rw [flat_mul p q hp hq, coeff_add, mul_coeff_zero, mul_coeff_zero, hp, hq]; ring

theorem nil_mul (p q : Qtu) (hp : InFlatFamily p) (hq : InFlatFamily q) :
    specFiberNilp (p * q) = (p.coeff 0).coeff 0 * specFiberNilp q +
      specFiberNilp p * (q.coeff 0).coeff 0 := by
  unfold specFiberNilp
  unfold InFlatFamily at hp hq
  rw [flat_mul p q hp hq, coeff_add, coeff_mul, coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, hp, hq]
  try ring

abbrev mkLES (a b : ℕ) : CohomologyPair where
  H0 := Fin a → ℚ
  H1 := Fin b → ℚ
  addCommGroup0 := inferInstance
  moduleRat0 := inferInstance
  finiteDim0 := inferInstance
  addCommGroup1 := inferInstance
  moduleRat1 := inferInstance
  finiteDim1 := inferInstance

abbrev mkX (a b : ℕ) : CohomologyPair where
  H0 := (Fin 1 → ℚ) × (Fin a → ℚ)
  H1 := Fin b → ℚ
  addCommGroup0 := inferInstance
  moduleRat0 := inferInstance
  finiteDim0 := inferInstance
  addCommGroup1 := inferInstance
  moduleRat1 := inferInstance
  finiteDim1 := inferInstance

theorem h0mk (a b : ℕ) : h0 (mkLES a b) = a := by
  unfold h0; exact Module.finrank_fin_fun ℚ
theorem h1mk (a b : ℕ) : h1 (mkLES a b) = b := by
  unfold h1; exact Module.finrank_fin_fun ℚ

def les (a b : ℕ) : CohomologyLES (mkLES 1 0) (mkX a b) (mkLES a b) where
  i0 := LinearMap.inl ℚ (Fin 1 → ℚ) (Fin a → ℚ)
  p0 := LinearMap.snd ℚ (Fin 1 → ℚ) (Fin a → ℚ)
  delta := 0
  i1 := 0
  p1 := LinearMap.id
  i0_injective := LinearMap.inl_injective
  exact_at_HX0 := by
    unfold IsExactAt
    exact (LinearMap.ker_snd ℚ _ _).symm
  exact_at_HC0 := by
    unfold IsExactAt
    rw [LinearMap.ker_zero, LinearMap.range_eq_top]
    exact LinearMap.snd_surjective
  exact_at_HK1 := by
    unfold IsExactAt
    rw [LinearMap.ker_zero, LinearMap.range_zero]
    exact (Submodule.eq_bot_of_subsingleton).symm
  exact_at_HX1 := by
    unfold IsExactAt
    rw [LinearMap.range_zero, LinearMap.ker_id]
  p1_surjective := Function.surjective_id

theorem les_dims (HK HX HC : CohomologyPair) (L : CohomologyLES HK HX HC)
    (hK : IsLengthOneSkyscraper HK) : h0 HX = h0 HC + 1 ∧ h1 HX = h1 HC := by
  obtain ⟨hk0, hk1⟩ := hK
  unfold h0 h1 at *
  have hsub : Subsingleton HK.H1 := Module.finrank_zero_iff.mp hk1
  -- p0 surjective
  have hp0 : LinearMap.range L.p0 = ⊤ := by
    rw [L.exact_at_HC0]
    exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)
  have hi1 : LinearMap.range L.i1 = ⊥ := by
    rw [LinearMap.range_eq_bot]; ext x; exact (congrArg L.i1 (Subsingleton.elim x 0)).trans (map_zero _)
  constructor
  · have rn := LinearMap.finrank_range_add_finrank_ker L.p0
    rw [hp0, finrank_top, ← L.exact_at_HX0, LinearMap.finrank_range_of_inj L.i0_injective, hk0] at rn
    omega
  · have hp1 : LinearMap.ker L.p1 = ⊥ := by rw [← L.exact_at_HX1, hi1]
    have rn := LinearMap.finrank_range_add_finrank_ker L.p1
    rw [hp1, finrank_bot, LinearMap.range_eq_top.mpr L.p1_surjective, finrank_top] at rn
    omega

def hc0 (m : ℤ) : ℕ := if m = 0 then 1 else if 1 ≤ m then (3 * m).toNat else 0
def hc1 (m : ℤ) : ℕ := if m = 0 then 1 else if 1 ≤ m then 0 else (-3 * m).toNat
def hx0 (m : ℤ) : ℕ := if 0 ≤ m then (3 * m + 1).toNat else 0
def hx1 (m : ℤ) : ℕ := if 0 ≤ m then 0 else (-3 * m - 1).toNat

end OMA.Sol364760

/-- The flat family is `ℚ[t][u]` with the coefficient of `u` vanishing at `t = 0`: closure,
the cusp relations and the special-fibre algebra are coefficient computations, kernels are
handled via `C`-divisibility of coefficients; cohomology dimensions follow from rank–nullity
on the long exact sequence with a length-one skyscraper, and an explicit model realises it. -/
theorem OMA.solution : type_of% @OMA.S_mo_364760.main := by
  open OMA.S_mo_364760 OMA.Sol364760 Polynomial in
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simp [InFlatFamily], by simp [InFlatFamily, coeff_one], by simp [InFlatFamily, famT],
      by simp [InFlatFamily, famX, coeff_X_pow], by simp [InFlatFamily, famY, coeff_X_pow],
      by simp [InFlatFamily, famZ], ?_, by simp only [famX, famY]; ring,
      by simp only [famT, famX, famY, famZ]; ring, by simp only [famT, famX, famY, famZ]; ring,
      by simp only [famT, famY, famZ]; ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q hp hq
      refine ⟨?_, ?_, flatI p q hp hq⟩
      · unfold InFlatFamily at *; rw [coeff_add, coeff_add, hp, hq, add_zero]
      · unfold InFlatFamily at *; rw [coeff_neg, coeff_neg, hp, neg_zero]
    · intro p hp h
      rcases mul_eq_zero.mp h with h | h
      · simp [famT] at h
      · exact h
    · intro p q hp hq
      refine ⟨?_, ?_, ?_⟩
      · unfold InCuspidalCubic specFiberProj
        rw [coeff_map, constantCoeff_apply]; exact hp
      · unfold specialFiberMul specFiberProj
        rw [Polynomial.map_mul, nil_mul p q hp hq]
        simp only [coeff_map, Prod.mk.injEq, true_and]
        simp only [constantCoeff_apply]
      · constructor
        · rintro ⟨h1, h2⟩
          have hd : C X ∣ p := by
            rw [C_dvd_iff_dvd_coeff]
            intro i
            rw [X_dvd_iff]
            have := congrArg (fun f => f.coeff i) h1
            simpa [specFiberProj, coeff_map, constantCoeff_apply] using this
          obtain ⟨r, rfl⟩ := hd
          refine ⟨r, ?_, rfl⟩
          unfold specFiberNilp at h2
          rw [coeff_C_mul, coeff_X_mul] at h2
          exact h2
        · rintro ⟨r, hr, rfl⟩
          refine ⟨?_, ?_⟩
          · unfold specFiberProj famT
            rw [Polynomial.map_mul, map_C]
            simp
          · unfold specFiberNilp famT
            rw [coeff_C_mul, coeff_X_mul]
            exact hr
    · intro q c hq
      refine ⟨q.map C + C (C c * X) * X, ?_, ?_, ?_⟩
      · unfold InFlatFamily
        rw [coeff_add, coeff_C_mul_X, coeff_map]
        unfold InCuspidalCubic at hq
        simp [hq]
      · unfold specFiberProj
        rw [Polynomial.map_add, Polynomial.map_map, Polynomial.map_mul, map_C, map_X]
        have e : (constantCoeff : ℚ[X] →+* ℚ).comp C = RingHom.id ℚ := by ext; simp
        rw [e, Polynomial.map_id]
        simp
      · unfold specFiberNilp
        rw [coeff_add, coeff_C_mul_X, coeff_map]
        simp
    · simp [specFiberProj, famZ]
    · simp [specFiberNilp, famZ]
    · simp [specialFiberMul, specFiberProj, specFiberNilp, famZ]
    · simp [specialFiberMul, specFiberProj, specFiberNilp, famZ, famX, coeff_X_pow]
    · simp [specialFiberMul, specFiberProj, specFiberNilp, famZ, famY, coeff_X_pow]
    · intro t0 ht0
      refine ⟨?_, ?_⟩
      · intro q
        refine ⟨q.map C - C (C (q.coeff 1)) * X + C (C (q.coeff 1 / t0) * X) * X, ?_, ?_⟩
        · unfold InFlatFamily
          rw [coeff_add, coeff_sub, coeff_C_mul_X, coeff_C_mul_X, coeff_map]
          simp
        · unfold evalAt
          rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_mul,
            Polynomial.map_mul, map_C, map_C, map_X]
          have e : (evalRingHom t0).comp C = RingHom.id ℚ := by ext; simp
          rw [e, Polynomial.map_id]
          simp only [coe_evalRingHom, eval_C, eval_mul, eval_X]
          rw [div_mul_cancel₀ _ ht0]; ring
      · intro p hp
        have hT : famT - C (C t0) = C (X - C t0) := by simp [famT]
        rw [hT]
        constructor
        · intro h
          have hd : C (X - C t0) ∣ p := by
            rw [C_dvd_iff_dvd_coeff]
            intro i
            rw [dvd_iff_isRoot]
            have := congrArg (fun f => f.coeff i) h
            simpa [evalAt, coeff_map] using this
          obtain ⟨r, rfl⟩ := hd
          refine ⟨r, ?_, rfl⟩
          unfold InFlatFamily at hp ⊢
          rw [coeff_C_mul, mul_coeff_zero] at hp
          simp at hp
          rcases hp with hp | hp
          · exact absurd hp ht0
          · exact hp
        · rintro ⟨r, hr, rfl⟩
          unfold evalAt
          rw [Polynomial.map_mul, map_C]
          simp
  · intro HK HX0 HC HXt hL hK hC hXt
    have D : ∀ m, h0 (HX0 m) = h0 (HC m) + 1 ∧ h1 (HX0 m) = h1 (HC m) := fun m =>
      les_dims _ _ _ (hL m).some (hK m)
    obtain ⟨⟨c00, c01⟩, cpos, cneg⟩ := hC
    obtain ⟨xpos, xneg⟩ := hXt
    have x0 := xpos 0 le_rfl
    simp only [mul_zero, zero_add] at x0
    refine ⟨D, by rw [x0.1]; rfl, x0.2, by rw [(D 0).1, c00], by rw [(D 0).2, c01],
      by rw [x0.1, (D 0).1, c00]; decide, by rw [x0.2, (D 0).2, c01]; decide, ?_, ?_, ?_⟩
    · intro m
      unfold chi
      rw [(D m).1, (D m).2]
      rcases lt_trichotomy m 0 with hm | rfl | hm
      · rw [(cneg m (by omega)).1, (cneg m (by omega)).2, (xneg m (by omega)).1,
          (xneg m (by omega)).2]
        constructor <;> omega
      · rw [c00, c01, x0.1, x0.2]; constructor <;> norm_num
      · rw [(cpos m (by omega)).1, (cpos m (by omega)).2, (xpos m (by omega)).1,
          (xpos m (by omega)).2]
        constructor <;> omega
    · intro m hm
      rw [(D m).1, (D m).2, (cpos m hm).1, (cpos m hm).2, (xpos m (by omega)).1,
        (xpos m (by omega)).2]
      constructor <;> omega
    · intro m hm
      rw [(D m).1, (D m).2]
      rcases lt_or_eq_of_le hm with hm | rfl
      · rw [(cneg m (by omega)).1, (cneg m (by omega)).2, (xneg m (by omega)).1,
          (xneg m (by omega)).2]
        constructor <;> omega
      · rw [c00, c01, x0.1, x0.2]; decide
  · refine ⟨fun _ => mkLES 1 0, fun m => mkX (hc0 m) (hc1 m), fun m => mkLES (hc0 m) (hc1 m),
      fun m => mkLES (hx0 m) (hx1 m), fun m => ⟨les _ _⟩, fun m => ⟨h0mk _ _, h1mk _ _⟩, ?_, ?_⟩
    · refine ⟨⟨by simp [hc0, hc1, h0mk, h1mk], by simp [hc0, hc1, h0mk, h1mk]⟩, ?_, ?_⟩
      · intro m hm
        have : m ≠ 0 := by omega
        simp [hc0, hc1, h0mk, h1mk, this, hm]
      · intro m hm
        have : m ≠ 0 := by omega
        have : ¬ 1 ≤ m := by omega
        simp [hc0, hc1, h0mk, h1mk, *]
    · refine ⟨?_, ?_⟩
      · intro m hm
        simp [hx0, hx1, h0mk, h1mk, hm]
      · intro m hm
        have : ¬ 0 ≤ m := by omega
        simp [hx0, hx1, h0mk, h1mk, this]
