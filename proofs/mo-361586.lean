import OMAStatements.S_mo_361586
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

namespace OMA.S_mo_361586

open LaurentPolynomial

private lemma varL_mul_varLinv : varL * varLinv = 1 := by
  unfold varL varLinv
  rw [← map_mul, ← T_add]
  norm_num

private lemma varLinv_mul_varL : varLinv * varL = 1 := by
  rw [mul_comm, varL_mul_varLinv]

private lemma varM_mul_varMinv : varM * varMinv = 1 := by
  unfold varM varMinv
  rw [← T_add]
  norm_num

private lemma varMinv_mul_varM : varMinv * varM = 1 := by
  rw [mul_comm, varM_mul_varMinv]

private lemma C_lAddInv : C lAddInv = varL + varLinv := by
  simp [lAddInv, varL, varLinv, map_add]

private lemma deltaFactor_eq :
    deltaFactor = -(C (T 2 : LPoly)) * (T 2 - C (lAddInv ^ 2)) := by
  have hl : (T 2 : LPoly) * lAddInv ^ 2 = T 4 + 2 * T 2 + 1 := by
    have h1 : lAddInv ^ 2 = (T 2 : LPoly) + 2 + T (-2) := by
      unfold lAddInv
      have h2 : (T 1 : LPoly) ^ 2 = T 2 := by rw [T_pow]; norm_num
      have h3 : (T (-1) : LPoly) ^ 2 = T (-2) := by rw [T_pow]; norm_num
      have h4 : (T 1 : LPoly) * T (-1) = 1 := by rw [← T_add]; norm_num
      calc (T 1 + T (-1) : LPoly) ^ 2
          = (T 1) ^ 2 + 2 * (T 1 * T (-1)) + (T (-1)) ^ 2 := by ring
        _ = T 2 + 2 + T (-2) := by rw [h2, h3, h4]; ring
    rw [h1]
    have h5 : (T 2 : LPoly) * T 2 = T 4 := by rw [← T_add]; norm_num
    have h6 : (T 2 : LPoly) * T (-2) = 1 := by rw [← T_add]; norm_num
    calc (T 2 : LPoly) * (T 2 + 2 + T (-2))
        = T 2 * T 2 + 2 * T 2 + T 2 * T (-2) := by ring
      _ = T 4 + 2 * T 2 + 1 := by rw [h5, h6]
  unfold deltaFactor
  calc C (T 4 + 2 * T 2 + 1 : LPoly) - C (T 2 : LPoly) * T 2
      = C ((T 2 : LPoly) * lAddInv ^ 2) - C (T 2 : LPoly) * T 2 := by rw [hl]
    _ = C (T 2 : LPoly) * C (lAddInv ^ 2) - C (T 2 : LPoly) * T 2 := by rw [map_mul]
    _ = -(C (T 2 : LPoly)) * (T 2 - C (lAddInv ^ 2)) := by ring

private lemma deltaFactor_dvd_iff (f : HomflyRing) :
    deltaFactor ∣ f ↔ (T 2 - C (lAddInv ^ 2)) ∣ f := by
  rw [deltaFactor_eq]
  have hu : (-(C (T 2 : LPoly)) : HomflyRing) * (-(C (T (-2) : LPoly))) = 1 := by
    have hu' : (C (T 2 : LPoly) : HomflyRing) * C (T (-2) : LPoly) = 1 := by
      rw [← map_mul, ← T_add]; norm_num
    calc -(C (T 2 : LPoly)) * -(C (T (-2) : LPoly))
        = (C (T 2 : LPoly) : HomflyRing) * C (T (-2) : LPoly) := by ring
      _ = 1 := hu'
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨-(C (T 2 : LPoly)) * q, ?_⟩
    rw [hq]; ring
  · rintro ⟨q, hq⟩
    refine ⟨-(C (T (-2) : LPoly)) * q, ?_⟩
    calc f = (T 2 - C (lAddInv ^ 2)) * q := hq
      _ = 1 * ((T 2 - C (lAddInv ^ 2)) * q) := (one_mul _).symm
      _ = (-(C (T 2 : LPoly)) * -(C (T (-2) : LPoly))) * ((T 2 - C (lAddInv ^ 2)) * q) := by
            rw [hu]
      _ = -(C (T 2 : LPoly)) * (T 2 - C (lAddInv ^ 2)) * (-(C (T (-2) : LPoly)) * q) := by ring

private lemma homfly_unlink_zero : homfly (.unlink 0) = 1 := by
  simp [homfly]

private lemma skein_posSplit {n : ℕ} (L_neg : SkeinLink n) (L_zero : SkeinLink (n + 1)) :
    varL * homfly (.posSplit L_neg L_zero) + varLinv * homfly L_neg +
      varM * homfly L_zero = 0 := by
  simp only [homfly]
  have h1 : varL * -(varLinv ^ 2) = -varLinv := by
    calc varL * -(varLinv ^ 2) = -(varL * varLinv) * varLinv := by ring
      _ = -varLinv := by rw [varL_mul_varLinv]; ring
  have h2 : varL * (varLinv * varM) = varM := by
    rw [← mul_assoc, varL_mul_varLinv, one_mul]
  calc varL * (-(varLinv ^ 2) * homfly L_neg - varLinv * varM * homfly L_zero) +
        varLinv * homfly L_neg + varM * homfly L_zero
      = (varL * -(varLinv ^ 2)) * homfly L_neg - (varL * (varLinv * varM)) * homfly L_zero +
        varLinv * homfly L_neg + varM * homfly L_zero := by ring
    _ = 0 := by rw [h1, h2]; ring

private lemma skein_posMerge {n : ℕ} (L_neg : SkeinLink (n + 1)) (L_zero : SkeinLink n) :
    varL * homfly (.posMerge L_neg L_zero) + varLinv * homfly L_neg +
      varM * homfly L_zero = 0 := by
  simp only [homfly]
  have h1 : varL * -(varLinv ^ 2) = -varLinv := by
    calc varL * -(varLinv ^ 2) = -(varL * varLinv) * varLinv := by ring
      _ = -varLinv := by rw [varL_mul_varLinv]; ring
  have h2 : varL * (varLinv * varM) = varM := by
    rw [← mul_assoc, varL_mul_varLinv, one_mul]
  calc varL * (-(varLinv ^ 2) * homfly L_neg - varLinv * varM * homfly L_zero) +
        varLinv * homfly L_neg + varM * homfly L_zero
      = (varL * -(varLinv ^ 2)) * homfly L_neg - (varL * (varLinv * varM)) * homfly L_zero +
        varLinv * homfly L_neg + varM * homfly L_zero := by ring
    _ = 0 := by rw [h1, h2]; ring

private lemma skein_negSplit {n : ℕ} (L_pos : SkeinLink n) (L_zero : SkeinLink (n + 1)) :
    varL * homfly L_pos + varLinv * homfly (.negSplit L_pos L_zero) +
      varM * homfly L_zero = 0 := by
  simp only [homfly]
  have h1 : varLinv * -(varL ^ 2) = -varL := by
    calc varLinv * -(varL ^ 2) = -(varLinv * varL) * varL := by ring
      _ = -varL := by rw [varLinv_mul_varL]; ring
  have h2 : varLinv * (varL * varM) = varM := by
    rw [← mul_assoc, varLinv_mul_varL, one_mul]
  calc varL * homfly L_pos +
        varLinv * (-(varL ^ 2) * homfly L_pos - varL * varM * homfly L_zero) +
        varM * homfly L_zero
      = varL * homfly L_pos + (varLinv * -(varL ^ 2)) * homfly L_pos -
        (varLinv * (varL * varM)) * homfly L_zero + varM * homfly L_zero := by ring
    _ = 0 := by rw [h1, h2]; ring

private lemma skein_negMerge {n : ℕ} (L_pos : SkeinLink (n + 1)) (L_zero : SkeinLink n) :
    varL * homfly L_pos + varLinv * homfly (.negMerge L_pos L_zero) +
      varM * homfly L_zero = 0 := by
  simp only [homfly]
  have h1 : varLinv * -(varL ^ 2) = -varL := by
    calc varLinv * -(varL ^ 2) = -(varLinv * varL) * varL := by ring
      _ = -varL := by rw [varLinv_mul_varL]; ring
  have h2 : varLinv * (varL * varM) = varM := by
    rw [← mul_assoc, varLinv_mul_varL, one_mul]
  calc varL * homfly L_pos +
        varLinv * (-(varL ^ 2) * homfly L_pos - varL * varM * homfly L_zero) +
        varM * homfly L_zero
      = varL * homfly L_pos + (varLinv * -(varL ^ 2)) * homfly L_pos -
        (varLinv * (varL * varM)) * homfly L_zero + varM * homfly L_zero := by ring
    _ = 0 := by rw [h1, h2]; ring

private lemma splitUnion_connSum {n₁ n₂ : ℕ} (L₁ : SkeinLink n₁) (L₂ : SkeinLink n₂) :
    varM * homfly (.splitUnion L₁ L₂) = -(varL + varLinv) * homfly (.connSum L₁ L₂) := by
  simp only [homfly, C_lAddInv]
  calc varM * (-(varL + varLinv) * varMinv * homfly L₁ * homfly L₂)
      = (varM * varMinv) * (-(varL + varLinv) * (homfly L₁ * homfly L₂)) := by ring
    _ = -(varL + varLinv) * (homfly L₁ * homfly L₂) := by rw [varM_mul_varMinv, one_mul]

/-! ### Evaluation Homomorphisms `evalPlus` and `evalMinus` -/

private lemma evalPlus_C (a : LPoly) :
    evalPlus (C a) = algebraMap LPoly EvalRing a := by
  rw [C_eq_algebraMap, AlgHom.commutes]

private lemma evalMinus_C (a : LPoly) :
    evalMinus (C a) = algebraMap LPoly EvalRing a := by
  rw [C_eq_algebraMap, AlgHom.commutes]

private lemma evalPlus_T (k : ℤ) :
    evalPlus (T k) =
      (((IsLocalization.Away.algebraMap_isUnit (S := EvalRing) lAddInv).unit ^ k : EvalRingˣ) :
        EvalRing) := by
  unfold evalPlus T
  rw [AddMonoidAlgebra.lift_single]
  simp

private lemma evalMinus_T (k : ℤ) :
    evalMinus (T k) =
      (((-(IsLocalization.Away.algebraMap_isUnit (S := EvalRing) lAddInv).unit) ^ k : EvalRingˣ) :
        EvalRing) := by
  unfold evalMinus T
  rw [AddMonoidAlgebra.lift_single]
  simp

private lemma evalPlus_varM :
    evalPlus varM = algebraMap LPoly EvalRing lAddInv := by
  unfold varM
  rw [evalPlus_T, zpow_one, IsUnit.unit_spec]

private lemma evalMinus_varM :
    evalMinus varM = -algebraMap LPoly EvalRing lAddInv := by
  unfold varM
  rw [evalMinus_T, zpow_one, Units.val_neg, IsUnit.unit_spec]

private lemma evalPlus_unlink_base :
    evalPlus (-(C lAddInv) * varMinv) = -1 := by
  have hu : evalPlus (C lAddInv) * evalPlus varMinv = 1 := by
    rw [evalPlus_C, ← evalPlus_varM, ← map_mul, varM_mul_varMinv, map_one]
  rw [map_mul, map_neg]
  calc -(evalPlus (C lAddInv)) * evalPlus varMinv
      = -(evalPlus (C lAddInv) * evalPlus varMinv) := by ring
    _ = -1 := by rw [hu]

private lemma evalMinus_unlink_base :
    evalMinus (-(C lAddInv) * varMinv) = 1 := by
  have hu : evalMinus (-(C lAddInv)) * evalMinus varMinv = 1 := by
    rw [map_neg, evalMinus_C, ← evalMinus_varM, ← map_mul, varM_mul_varMinv, map_one]
  rw [map_mul]
  exact hu

private lemma evalPlus_deltaFactor : evalPlus deltaFactor = 0 := by
  rw [deltaFactor_eq, map_mul, map_sub]
  have h1 : evalPlus (T 2) = algebraMap LPoly EvalRing (lAddInv ^ 2) := by
    have hT : (T 2 : HomflyRing) = varM ^ 2 := by
      unfold varM; rw [T_pow]; norm_num
    rw [hT, map_pow, evalPlus_varM, map_pow]
  rw [h1, evalPlus_C, sub_self, mul_zero]

private lemma evalMinus_deltaFactor : evalMinus deltaFactor = 0 := by
  rw [deltaFactor_eq, map_mul, map_sub]
  have h1 : evalMinus (T 2) = algebraMap LPoly EvalRing (lAddInv ^ 2) := by
    have hT : (T 2 : HomflyRing) = varM ^ 2 := by
      unfold varM; rw [T_pow]; norm_num
    rw [hT, map_pow, evalMinus_varM, neg_sq, map_pow]
  rw [h1, evalMinus_C, sub_self, mul_zero]

private lemma eval_eq_zero_of_deltaFactor_dvd (f : HomflyRing) (h : deltaFactor ∣ f) :
    evalPlus f = 0 ∧ evalMinus f = 0 := by
  rcases h with ⟨q, rfl⟩
  exact ⟨by rw [map_mul, evalPlus_deltaFactor, zero_mul],
         by rw [map_mul, evalMinus_deltaFactor, zero_mul]⟩

private lemma evalPlus_varLinv_mul_varM :
    evalPlus varLinv * evalPlus varM = 1 + evalPlus varLinv ^ 2 := by
  rw [evalPlus_varM, varLinv, evalPlus_C, ← map_mul, ← map_pow]
  have hl : (T (-1) : LPoly) * lAddInv = 1 + (T (-1) : LPoly) ^ 2 := by
    unfold lAddInv
    have h1 : (T (-1) : LPoly) * T 1 = 1 := by rw [← T_add]; norm_num
    calc (T (-1) : LPoly) * (T 1 + T (-1))
        = T (-1) * T 1 + T (-1) * T (-1) := by ring
      _ = 1 + (T (-1)) ^ 2 := by rw [h1, sq]
  rw [hl, map_add, map_one]

private lemma evalMinus_varLinv_mul_varM :
    evalMinus varLinv * evalMinus varM = -(1 + evalMinus varLinv ^ 2) := by
  rw [evalMinus_varM, varLinv, evalMinus_C, mul_neg, ← map_mul, ← map_pow]
  have hl : (T (-1) : LPoly) * lAddInv = 1 + (T (-1) : LPoly) ^ 2 := by
    unfold lAddInv
    have h1 : (T (-1) : LPoly) * T 1 = 1 := by rw [← T_add]; norm_num
    calc (T (-1) : LPoly) * (T 1 + T (-1))
        = T (-1) * T 1 + T (-1) * T (-1) := by ring
      _ = 1 + (T (-1)) ^ 2 := by rw [h1, sq]
  rw [hl, map_add, map_one]

private lemma evalPlus_varL_mul_varM :
    evalPlus varL * evalPlus varM = evalPlus varL ^ 2 + 1 := by
  rw [evalPlus_varM, varL, evalPlus_C, ← map_mul, ← map_pow]
  have hl : (T 1 : LPoly) * lAddInv = (T 1 : LPoly) ^ 2 + 1 := by
    unfold lAddInv
    have h1 : (T 1 : LPoly) * T (-1) = 1 := by rw [← T_add]; norm_num
    calc (T 1 : LPoly) * (T 1 + T (-1))
        = T 1 * T 1 + T 1 * T (-1) := by ring
      _ = (T 1) ^ 2 + 1 := by rw [h1, sq]
  rw [hl, map_add, map_one]

private lemma evalMinus_varL_mul_varM :
    evalMinus varL * evalMinus varM = -(evalMinus varL ^ 2 + 1) := by
  rw [evalMinus_varM, varL, evalMinus_C, mul_neg, ← map_mul, ← map_pow]
  have hl : (T 1 : LPoly) * lAddInv = (T 1 : LPoly) ^ 2 + 1 := by
    unfold lAddInv
    have h1 : (T 1 : LPoly) * T (-1) = 1 := by rw [← T_add]; norm_num
    calc (T 1 : LPoly) * (T 1 + T (-1))
        = T 1 * T 1 + T 1 * T (-1) := by ring
      _ = (T 1) ^ 2 + 1 := by rw [h1, sq]
  rw [hl, map_add, map_one]

/-! ### Coefficient Helpers and Pure `m`-Parity Lemmas -/

private lemma coeff_mul_T_eq (f : HomflyRing) (m k : ℤ) :
    (f * T m).coeff k = f.coeff (k - m) := by
  unfold T
  rw [AddMonoidAlgebra.coeff_mul]
  have hinner : ∀ m₁ r₁,
      ((AddMonoidAlgebra.single m (1 : LPoly)).coeff.sum fun m₂ r₂ =>
        if m₁ + m₂ = k then r₁ * r₂ else 0) =
      if m₁ + m = k then r₁ else 0 := by
    intro m₁ r₁
    change (Finsupp.single m (1 : LPoly)).sum (fun m₂ r₂ => if m₁ + m₂ = k then r₁ * r₂ else 0) = _
    rw [Finsupp.sum_single_index]
    · simp
    · simp
  simp_rw [hinner]
  rw [Finsupp.sum]
  by_cases hmem : k - m ∈ f.coeff.support
  · rw [Finset.sum_eq_single (k - m)]
    · simp
    · intro b _ hbm
      rw [if_neg]; omega
    · intro hnot; exact absurd hmem hnot
  · have hzero : f.coeff (k - m) = 0 := by
      simpa [Finsupp.mem_support_iff] using hmem
    rw [hzero]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro hbk
    apply hmem
    have : b = k - m := by omega
    rwa [← this]

private lemma toLaurent_coeff_eq (q : Polynomial LPoly) (k : ℕ) :
    q.toLaurent.coeff (k : ℤ) = q.coeff k := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hr]
  | monomial n a =>
      rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T, Polynomial.coeff_monomial]
      change (Finsupp.single (n : ℤ) a) (k : ℤ) = if n = k then a else 0
      simp [Finsupp.single_apply]

private lemma hasMParity_congr {f : HomflyRing} {p q : ℕ}
    (hpq : Even ((p : ℤ) - (q : ℤ))) (hf : HasMParity f p) : HasMParity f q := by
  intro k hk
  have h1 := hf k hk
  have h2 : k - (q : ℤ) = (k - (p : ℤ)) + ((p : ℤ) - (q : ℤ)) := by ring
  rw [h2]
  exact h1.add hpq

private lemma hasMParity_add {f g : HomflyRing} {p : ℕ}
    (hf : HasMParity f p) (hg : HasMParity g p) : HasMParity (f + g) p := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hk
  by_cases hfk : f.coeff k = 0
  · rw [hfk, zero_add] at hk
    exact hg k hk
  · exact hf k hfk

private lemma hasMParity_neg {f : HomflyRing} {p : ℕ}
    (hf : HasMParity f p) : HasMParity (-f) p := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hk
  exact hf k hk

private lemma hasMParity_sub {f g : HomflyRing} {p : ℕ}
    (hf : HasMParity f p) (hg : HasMParity g p) : HasMParity (f - g) p := by
  rw [sub_eq_add_neg]
  exact hasMParity_add hf (hasMParity_neg hg)

private lemma hasMParity_C (a : LPoly) : HasMParity (C a) 0 := by
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0; simp
  · exfalso
    apply hk
    rw [← single_eq_C]
    change (Finsupp.single (0 : ℤ) a) k = 0
    exact Finsupp.single_eq_of_ne hk0

private lemma hasMParity_T (k : ℤ) (p : ℕ) (h : Even (k - (p : ℤ))) :
    HasMParity (T k) p := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk; exact h
  · exfalso
    apply hj
    unfold T
    change (Finsupp.single k (1 : LPoly)) j = 0
    exact Finsupp.single_eq_of_ne hjk

private lemma hasMParity_one : HasMParity (1 : HomflyRing) 0 := by
  rw [← map_one C]
  exact hasMParity_C 1

private lemma hasMParity_mul {f g : HomflyRing} {p q : ℕ}
    (hf : HasMParity f p) (hg : HasMParity g q) : HasMParity (f * g) (p + q) := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul] at hk
  rw [Finsupp.sum] at hk
  have hne : ∃ a ∈ f.coeff.support,
      (g.coeff.sum fun b y => if a + b = k then f.coeff a * y else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hk
    exact Finset.sum_eq_zero hall
  rcases hne with ⟨a, ha, hne'⟩
  rw [Finsupp.sum] at hne'
  have hne'' : ∃ b ∈ g.coeff.support, (if a + b = k then f.coeff a * g.coeff b else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne'
    exact Finset.sum_eq_zero hall
  rcases hne'' with ⟨b, hb, hab⟩
  have hsum : a + b = k := by
    by_contra hneq
    rw [if_neg hneq] at hab
    exact hab rfl
  have hfa : f.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hgb : g.coeff b ≠ 0 := Finsupp.mem_support_iff.mp hb
  have he1 := hf a hfa
  have he2 := hg b hgb
  have hrewrite : k - ((p + q : ℕ) : ℤ) = (a - (p : ℤ)) + (b - (q : ℤ)) := by
    push_cast; linarith
  rw [hrewrite]
  exact he1.add he2

private lemma hasMParity_pow_one {f : HomflyRing} (hf : HasMParity f 1) :
    ∀ n : ℕ, HasMParity (f ^ n) n
  | 0 => by simpa using hasMParity_one
  | n + 1 => by
      rw [pow_succ]
      exact hasMParity_mul (hasMParity_pow_one hf n) hf

/-! ### Part 2: Specializations and `m`-Parity for Every `SkeinLink` -/

private lemma eval_and_parity_homfly :
    ∀ {n : ℕ} (L : SkeinLink n),
      evalPlus (homfly L) = (-1 : EvalRing) ^ n ∧
      evalMinus (homfly L) = 1 ∧
      HasMParity (homfly L) n
  | _, .unlink n => by
      refine ⟨?_, ?_, ?_⟩
      · simp only [homfly, map_pow, evalPlus_unlink_base]
      · simp only [homfly, map_pow, evalMinus_unlink_base, one_pow]
      · simp only [homfly]
        apply hasMParity_pow_one
        have hbase : HasMParity (-(C lAddInv) * varMinv) (0 + 1) :=
          hasMParity_mul (hasMParity_neg (hasMParity_C lAddInv))
            (hasMParity_T (-1) 1 ⟨-1, by norm_num⟩)
        simpa using hbase
  | n, .posSplit L_neg L_zero => by
      rcases eval_and_parity_homfly L_neg with ⟨hpN, hmN, hparN⟩
      rcases eval_and_parity_homfly L_zero with ⟨hpZ, hmZ, hparZ⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [homfly, map_sub, map_mul, map_neg, map_pow, hpN, hpZ]
        rw [pow_succ]
        calc -(evalPlus varLinv ^ 2) * (-1) ^ n -
              evalPlus varLinv * evalPlus varM * ((-1) ^ n * -1)
            = -(evalPlus varLinv ^ 2) * (-1) ^ n +
              (evalPlus varLinv * evalPlus varM) * (-1) ^ n := by ring
          _ = (-1) ^ n := by rw [evalPlus_varLinv_mul_varM]; ring
      · simp only [homfly, map_sub, map_mul, map_neg, map_pow, hmN, hmZ]
        calc -(evalMinus varLinv ^ 2) * 1 - evalMinus varLinv * evalMinus varM * 1
            = -(evalMinus varLinv ^ 2) - (evalMinus varLinv * evalMinus varM) := by ring
          _ = 1 := by rw [evalMinus_varLinv_mul_varM]; ring
      · simp only [homfly]
        have h1 : HasMParity (-(varLinv ^ 2) * homfly L_neg) n := by
          have h0 : HasMParity (-(varLinv ^ 2)) 0 := by
            apply hasMParity_neg
            unfold varLinv
            rw [← map_pow]
            exact hasMParity_C ((T (-1) : LPoly) ^ 2)
          simpa using hasMParity_mul h0 hparN
        have h2 : HasMParity (varLinv * varM * homfly L_zero) n := by
          have h0 : HasMParity (varLinv * varM) 1 := by
            unfold varLinv varM
            simpa using hasMParity_mul (hasMParity_C (T (-1) : LPoly))
              (hasMParity_T 1 1 ⟨0, by norm_num⟩)
          have h12 : HasMParity (varLinv * varM * homfly L_zero) (1 + (n + 1)) :=
            hasMParity_mul h0 hparZ
          exact hasMParity_congr ⟨1, by push_cast; ring⟩ h12
        exact hasMParity_sub h1 h2
  | _, .posMerge (n := n) L_neg L_zero => by
      rcases eval_and_parity_homfly L_neg with ⟨hpN, hmN, hparN⟩
      rcases eval_and_parity_homfly L_zero with ⟨hpZ, hmZ, hparZ⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [homfly, map_sub, map_mul, map_neg, map_pow, hpN, hpZ]
        rw [pow_succ]
        calc -(evalPlus varLinv ^ 2) * ((-1) ^ n * -1) -
              evalPlus varLinv * evalPlus varM * (-1) ^ n
            = (evalPlus varLinv ^ 2 - evalPlus varLinv * evalPlus varM) * (-1) ^ n := by ring
          _ = (-1) ^ n * -1 := by rw [evalPlus_varLinv_mul_varM]; ring
      · simp only [homfly, map_sub, map_mul, map_neg, map_pow, hmN, hmZ]
        calc -(evalMinus varLinv ^ 2) * 1 - evalMinus varLinv * evalMinus varM * 1
            = -(evalMinus varLinv ^ 2) - (evalMinus varLinv * evalMinus varM) := by ring
          _ = 1 := by rw [evalMinus_varLinv_mul_varM]; ring
      · simp only [homfly]
        have h1 : HasMParity (-(varLinv ^ 2) * homfly L_neg) (n + 1) := by
          have h0 : HasMParity (-(varLinv ^ 2)) 0 := by
            apply hasMParity_neg
            unfold varLinv
            rw [← map_pow]
            exact hasMParity_C ((T (-1) : LPoly) ^ 2)
          simpa using hasMParity_mul h0 hparN
        have h2 : HasMParity (varLinv * varM * homfly L_zero) (n + 1) := by
          have h0 : HasMParity (varLinv * varM) 1 := by
            unfold varLinv varM
            simpa using hasMParity_mul (hasMParity_C (T (-1) : LPoly))
              (hasMParity_T 1 1 ⟨0, by norm_num⟩)
          have h12 := hasMParity_mul h0 hparZ
          rwa [Nat.add_comm] at h12
        exact hasMParity_sub h1 h2
  | n, .negSplit L_pos L_zero => by
      rcases eval_and_parity_homfly L_pos with ⟨hpP, hmP, hparP⟩
      rcases eval_and_parity_homfly L_zero with ⟨hpZ, hmZ, hparZ⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [homfly, map_sub, map_mul, map_neg, map_pow, hpP, hpZ]
        rw [pow_succ]
        calc -(evalPlus varL ^ 2) * (-1) ^ n -
              evalPlus varL * evalPlus varM * ((-1) ^ n * -1)
            = (-(evalPlus varL ^ 2) + evalPlus varL * evalPlus varM) * (-1) ^ n := by ring
          _ = (-1) ^ n := by rw [evalPlus_varL_mul_varM]; ring
      · simp only [homfly, map_sub, map_mul, map_neg, map_pow, hmP, hmZ]
        calc -(evalMinus varL ^ 2) * 1 - evalMinus varL * evalMinus varM * 1
            = -(evalMinus varL ^ 2) - (evalMinus varL * evalMinus varM) := by ring
          _ = 1 := by rw [evalMinus_varL_mul_varM]; ring
      · simp only [homfly]
        have h1 : HasMParity (-(varL ^ 2) * homfly L_pos) n := by
          have h0 : HasMParity (-(varL ^ 2)) 0 := by
            apply hasMParity_neg
            unfold varL
            rw [← map_pow]
            exact hasMParity_C ((T 1 : LPoly) ^ 2)
          simpa using hasMParity_mul h0 hparP
        have h2 : HasMParity (varL * varM * homfly L_zero) n := by
          have h0 : HasMParity (varL * varM) 1 := by
            unfold varL varM
            simpa using hasMParity_mul (hasMParity_C (T 1 : LPoly))
              (hasMParity_T 1 1 ⟨0, by norm_num⟩)
          have h12 : HasMParity (varL * varM * homfly L_zero) (1 + (n + 1)) :=
            hasMParity_mul h0 hparZ
          exact hasMParity_congr ⟨1, by push_cast; ring⟩ h12
        exact hasMParity_sub h1 h2
  | _, .negMerge (n := n) L_pos L_zero => by
      rcases eval_and_parity_homfly L_pos with ⟨hpP, hmP, hparP⟩
      rcases eval_and_parity_homfly L_zero with ⟨hpZ, hmZ, hparZ⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [homfly, map_sub, map_mul, map_neg, map_pow, hpP, hpZ]
        rw [pow_succ]
        calc -(evalPlus varL ^ 2) * ((-1) ^ n * -1) -
              evalPlus varL * evalPlus varM * (-1) ^ n
            = (evalPlus varL ^ 2 - evalPlus varL * evalPlus varM) * (-1) ^ n := by ring
          _ = (-1) ^ n * -1 := by rw [evalPlus_varL_mul_varM]; ring
      · simp only [homfly, map_sub, map_mul, map_neg, map_pow, hmP, hmZ]
        calc -(evalMinus varL ^ 2) * 1 - evalMinus varL * evalMinus varM * 1
            = -(evalMinus varL ^ 2) - (evalMinus varL * evalMinus varM) := by ring
          _ = 1 := by rw [evalMinus_varL_mul_varM]; ring
      · simp only [homfly]
        have h1 : HasMParity (-(varL ^ 2) * homfly L_pos) (n + 1) := by
          have h0 : HasMParity (-(varL ^ 2)) 0 := by
            apply hasMParity_neg
            unfold varL
            rw [← map_pow]
            exact hasMParity_C ((T 1 : LPoly) ^ 2)
          simpa using hasMParity_mul h0 hparP
        have h2 : HasMParity (varL * varM * homfly L_zero) (n + 1) := by
          have h0 : HasMParity (varL * varM) 1 := by
            unfold varL varM
            simpa using hasMParity_mul (hasMParity_C (T 1 : LPoly))
              (hasMParity_T 1 1 ⟨0, by norm_num⟩)
          have h12 := hasMParity_mul h0 hparZ
          rwa [Nat.add_comm] at h12
        exact hasMParity_sub h1 h2
  | _, .splitUnion (n₁ := n₁) (n₂ := n₂) L₁ L₂ => by
      rcases eval_and_parity_homfly L₁ with ⟨hp1, hm1, hpar1⟩
      rcases eval_and_parity_homfly L₂ with ⟨hp2, hm2, hpar2⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [homfly]
        rw [map_mul, map_mul, evalPlus_unlink_base, hp1, hp2, pow_succ, pow_add]
        ring
      · simp only [homfly]
        rw [map_mul, map_mul, evalMinus_unlink_base, hm1, hm2]
        ring
      · simp only [homfly]
        have hbase : HasMParity (-(C lAddInv) * varMinv) 1 := by
          unfold varMinv
          simpa using hasMParity_mul (hasMParity_neg (hasMParity_C lAddInv))
            (hasMParity_T (-1) 1 ⟨-1, by norm_num⟩)
        have h1 := hasMParity_mul (hasMParity_mul hbase hpar1) hpar2
        have hpeq : (1 + n₁) + n₂ = n₁ + n₂ + 1 := by omega
        rwa [hpeq] at h1
  | _, .connSum (n₁ := n₁) (n₂ := n₂) L₁ L₂ => by
      rcases eval_and_parity_homfly L₁ with ⟨hp1, hm1, hpar1⟩
      rcases eval_and_parity_homfly L₂ with ⟨hp2, hm2, hpar2⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [homfly, map_mul, hp1, hp2, pow_add]
      · simp only [homfly, map_mul, hm1, hm2, mul_one]
      · simp only [homfly]
        exact hasMParity_mul hpar1 hpar2

/-! ### Part 3: Exact Divisibility Characterization in `HomflyRing` -/

private lemma lAddInv_ne_zero : lAddInv ≠ 0 := by
  intro h
  have h1 : lAddInv.coeff 1 = (0 : LPoly).coeff 1 := congrArg (fun p => p.coeff 1) h
  unfold lAddInv T at h1
  simp [AddMonoidAlgebra.coeff_add] at h1

private lemma algebraMap_evalRing_injective :
    Function.Injective (algebraMap LPoly EvalRing) := by
  apply IsLocalization.injective EvalRing (M := Submonoid.powers lAddInv)
  rintro x ⟨n, rfl⟩
  exact pow_mem (mem_nonZeroDivisors_of_ne_zero lAddInv_ne_zero) n

private lemma evalPlus_toLaurent (q : Polynomial LPoly) :
    evalPlus q.toLaurent = algebraMap LPoly EvalRing (q.eval lAddInv) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
      rw [map_add, map_add, Polynomial.eval_add, map_add, hp, hr]
  | monomial n a =>
      rw [Polynomial.toLaurent_C_mul_T, Polynomial.eval_monomial, map_mul, map_mul,
          map_pow, evalPlus_C]
      have hT : (T (n : ℤ) : HomflyRing) = varM ^ n := by
        unfold varM; rw [T_pow]; simp
      rw [hT, map_pow, evalPlus_varM]

private lemma exists_comp_X_sq_of_even_coeffs (q : Polynomial LPoly)
    (heven : ∀ k : ℕ, ¬ Even k → q.coeff k = 0) :
    ∃ h : Polynomial LPoly, q = h.comp (Polynomial.X ^ 2) := by
  refine ⟨∑ j ∈ Finset.range (q.natDegree + 1), Polynomial.monomial j (q.coeff (2 * j)), ?_⟩
  apply Polynomial.ext
  intro k
  rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      ((Polynomial.monomial j (q.coeff (2 * j))).comp (Polynomial.X ^ 2)).coeff k =
        if 2 * j = k then q.coeff (2 * j) else 0 := by
    intro j
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
  simp_rw [hterm]
  by_cases hk : Even k
  · rcases hk with ⟨m, rfl⟩
    have h2m : m + m = 2 * m := by omega
    rw [h2m]
    by_cases hm : m < q.natDegree + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm
        rw [if_neg]; omega
      · intro hm'
        exfalso; exact hm' (Finset.mem_range.mpr hm)
    · have hgt : q.natDegree < 2 * m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [if_neg]; omega
  · rw [heven k hk]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro h2j
    exact hk ⟨j, by omega⟩

private lemma deltaFactor_dvd_of_even_and_evalPlus_eq_zero
    (f : HomflyRing) (hpar : HasMParity f 0) (heval : evalPlus f = 0) :
    deltaFactor ∣ f := by
  rw [deltaFactor_dvd_iff]
  rcases LaurentPolynomial.exists_T_pow f with ⟨N, q₀, hq₀⟩
  let q : Polynomial LPoly := q₀ * Polynomial.X ^ N
  have hq : q.toLaurent = f * T (2 * (N : ℤ)) := by
    simp only [q, map_mul, Polynomial.toLaurent_X_pow, hq₀, mul_assoc, ← T_add]
    congr 2
    ring
  have hq_even : ∀ k : ℕ, ¬ Even k → q.coeff k = 0 := by
    intro k hk
    have hc : q.coeff k = q.toLaurent.coeff (k : ℤ) := (toLaurent_coeff_eq q k).symm
    rw [hc, hq, coeff_mul_T_eq]
    by_contra hne
    have hev := hpar ((k : ℤ) - 2 * (N : ℤ)) hne
    rcases hev with ⟨m, hm⟩
    apply hk
    simp only [Nat.cast_zero, sub_zero] at hm
    have hkeq : (k : ℤ) = 2 * (m + (N : ℤ)) := by linarith
    refine ⟨(m + (N : ℤ)).toNat, ?_⟩
    have hnn : 0 ≤ m + (N : ℤ) := by omega
    omega
  rcases exists_comp_X_sq_of_even_coeffs q hq_even with ⟨h, hcomp⟩
  have hroot : h.eval (lAddInv ^ 2) = 0 := by
    apply algebraMap_evalRing_injective
    have hev_eq : h.eval (lAddInv ^ 2) = q.eval lAddInv := by
      rw [hcomp, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hev_eq, ← evalPlus_toLaurent, hq, map_mul, heval, zero_mul, map_zero]
  have hdvd : (Polynomial.X - Polynomial.C (lAddInv ^ 2)) ∣ h :=
    Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨r, hr⟩
  have hqdvd : q = (Polynomial.X ^ 2 - Polynomial.C (lAddInv ^ 2)) * r.comp (Polynomial.X ^ 2) := by
    rw [hcomp, hr, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp]
  have hldvd : f * T (2 * (N : ℤ)) =
      (T 2 - C (lAddInv ^ 2)) * (r.comp (Polynomial.X ^ 2)).toLaurent := by
    rw [← hq, hqdvd, map_mul, map_sub, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C]
    rfl
  refine ⟨(r.comp (Polynomial.X ^ 2)).toLaurent * T (-(2 * (N : ℤ))), ?_⟩
  calc f = f * T (2 * (N : ℤ)) * T (-(2 * (N : ℤ))) := by
        rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
    _ = (T 2 - C (lAddInv ^ 2)) * ((r.comp (Polynomial.X ^ 2)).toLaurent * T (-(2 * (N : ℤ)))) := by
        rw [hldvd, mul_assoc]

private lemma deltaFactor_dvd_iff_evalPlus_eq_zero (f : HomflyRing) (p : ℕ)
    (hpar : HasMParity f p) :
    deltaFactor ∣ f ↔ evalPlus f = 0 := by
  constructor
  · intro hd
    exact (eval_eq_zero_of_deltaFactor_dvd f hd).1
  · intro heval
    have hpar' : HasMParity (f * T (-(p : ℤ))) 0 := by
      intro k hk
      rw [coeff_mul_T_eq] at hk
      have h1 := hpar (k - -(p : ℤ)) hk
      simp only [Nat.cast_zero]
      have h2 : k - (0 : ℤ) = (k - -(p : ℤ) - (p : ℤ)) := by ring
      rw [h2]
      exact h1
    have heval' : evalPlus (f * T (-(p : ℤ))) = 0 := by
      rw [map_mul, heval, zero_mul]
    have hd' : deltaFactor ∣ (f * T (-(p : ℤ))) :=
      deltaFactor_dvd_of_even_and_evalPlus_eq_zero (f * T (-(p : ℤ))) hpar' heval'
    rcases hd' with ⟨q, hq⟩
    refine ⟨q * T (p : ℤ), ?_⟩
    calc f = f * T (-(p : ℤ)) * T (p : ℤ) := by
          rw [mul_assoc, ← T_add, neg_add_cancel, T_zero, mul_one]
      _ = deltaFactor * (q * T (p : ℤ)) := by rw [hq, mul_assoc]

/-! ### Part 4: Main HOMFLY-PT Divisibility Theorem -/

private lemma deltaFactor_dvd_homfly_sub {n : ℕ} (L₁ L₂ : SkeinLink n) :
    deltaFactor ∣ (homfly L₁ - homfly L₂) := by
  rcases eval_and_parity_homfly L₁ with ⟨hp1, _, hpar1⟩
  rcases eval_and_parity_homfly L₂ with ⟨hp2, _, hpar2⟩
  rw [deltaFactor_dvd_iff_evalPlus_eq_zero _ n (hasMParity_sub hpar1 hpar2)]
  rw [map_sub, hp1, hp2, sub_self]

/-! ### Part 5: Concrete Knot/Link Quotients & Non-Divisibility Witness -/

private lemma hopfPos_eq :
    homfly hopfPos = C (T (-1) + T (-3) : LPoly) * varMinv - varLinv * varM := by
  have hdef : homfly hopfPos =
      -(varLinv ^ 2) * (-(C lAddInv) * varMinv) - varLinv * varM := by
    simp [hopfPos, homfly]
  rw [hdef]
  simp only [varLinv, varM, varMinv, lAddInv]
  have ha : C (T (-1) : LPoly) ^ 2 * C (T 1 + T (-1) : LPoly) =
      C (T (-1) + T (-3) : LPoly) := by
    rw [← map_pow, T_pow, ← map_mul, mul_add]
    have h1 : (T ((2 : ℕ) * (-1 : ℤ)) : LPoly) * T 1 = T (-1) := by rw [← T_add]; norm_num
    have h2 : (T ((2 : ℕ) * (-1 : ℤ)) : LPoly) * T (-1) = T (-3) := by rw [← T_add]; norm_num
    rw [h1, h2]
  calc -(C (T (-1) : LPoly) ^ 2) * (-(C (T 1 + T (-1) : LPoly)) * T (-1)) -
        C (T (-1) : LPoly) * T 1
      = (C (T (-1) : LPoly) ^ 2 * C (T 1 + T (-1) : LPoly)) * T (-1) -
        C (T (-1) : LPoly) * T 1 := by ring
    _ = C (T (-1) + T (-3) : LPoly) * T (-1) - C (T (-1) : LPoly) * T 1 := by rw [ha]

private lemma hopfPos_sub_unlink :
    homfly hopfPos - homfly (.unlink 1) =
      deltaFactor * (C (T (-3) : LPoly) * varMinv) := by
  rw [hopfPos_eq]
  simp only [homfly, pow_one, deltaFactor, varLinv, varM, varMinv, lAddInv]
  have h3 : C (T 4 + 2 * T 2 + 1 : LPoly) * C (T (-3) : LPoly) =
      C (T 1 + 2 * T (-1) + T (-3) : LPoly) := by
    rw [← map_mul, add_mul, add_mul, mul_assoc, one_mul]
    have ha : (T 4 : LPoly) * T (-3) = T 1 := by rw [← T_add]; norm_num
    have hb : (T 2 : LPoly) * T (-3) = T (-1) := by rw [← T_add]; norm_num
    rw [ha, hb]
  have h4 : C (T 2 : LPoly) * C (T (-3) : LPoly) = C (T (-1) : LPoly) := by
    rw [← map_mul, ← T_add]; norm_num
  have h5 : (T 2 : HomflyRing) * T (-1) = T 1 := by
    rw [← T_add]; norm_num
  calc C (T (-1) + T (-3) : LPoly) * T (-1) - C (T (-1) : LPoly) * T 1 -
        -(C (T 1 + T (-1) : LPoly)) * T (-1)
      = (C (T (-1) + T (-3) : LPoly) + C (T 1 + T (-1) : LPoly)) * T (-1) -
          C (T (-1) : LPoly) * T 1 := by ring
    _ = C (T 1 + 2 * T (-1) + T (-3) : LPoly) * T (-1) - C (T (-1) : LPoly) * T 1 := by
          rw [← map_add]; congr 2; ring
    _ = (C (T 4 + 2 * T 2 + 1 : LPoly) * C (T (-3) : LPoly)) * T (-1) -
          (C (T 2 : LPoly) * C (T (-3) : LPoly)) * (T 2 * T (-1)) := by
          rw [h3, h4, h5]
    _ = (C (T 4 + 2 * T 2 + 1 : LPoly) - C (T 2 : LPoly) * T 2) *
          (C (T (-3) : LPoly) * T (-1)) := by ring

private lemma trefoilR_sub_unlink :
    homfly trefoilR - homfly (.unlink 0) =
      deltaFactor * (-C (T (-4) : LPoly)) := by
  simp only [trefoilR, homfly, pow_zero, hopfPos_eq]
  simp only [deltaFactor, varLinv, varM, varMinv]
  have h1 : C (T (-1) : LPoly) ^ 2 = C (T (-2) : LPoly) := by
    rw [← map_pow, T_pow]; norm_num
  have h2 : C (T (-1) : LPoly) * C (T (-1) + T (-3) : LPoly) = C (T (-2) + T (-4) : LPoly) := by
    rw [← map_mul, mul_add]
    have ha : (T (-1) : LPoly) * T (-1) = T (-2) := by rw [← T_add]; norm_num
    have hb : (T (-1) : LPoly) * T (-3) = T (-4) := by rw [← T_add]; norm_num
    rw [ha, hb]
  have h3 : (T 1 : HomflyRing) * T (-1) = 1 := by rw [← T_add]; norm_num
  have h4 : (T 1 : HomflyRing) * T 1 = T 2 := by rw [← T_add]; norm_num
  have h5 : C (T 4 + 2 * T 2 + 1 : LPoly) * C (T (-4) : LPoly) =
      C (1 + 2 * T (-2) + T (-4) : LPoly) := by
    rw [← map_mul, add_mul, add_mul, mul_assoc, one_mul]
    have ha : (T 4 : LPoly) * T (-4) = 1 := by rw [← T_add]; norm_num
    have hb : (T 2 : LPoly) * T (-4) = T (-2) := by rw [← T_add]; norm_num
    rw [ha, hb]
  have h6 : C (T 2 : LPoly) * C (T (-4) : LPoly) = C (T (-2) : LPoly) := by
    rw [← map_mul, ← T_add]; norm_num
  calc -(C (T (-1) : LPoly) ^ 2) * 1 -
        C (T (-1) : LPoly) * T 1 *
          (C (T (-1) + T (-3) : LPoly) * T (-1) - C (T (-1) : LPoly) * T 1) - 1
      = -(C (T (-1) : LPoly) ^ 2) -
        (C (T (-1) : LPoly) * C (T (-1) + T (-3) : LPoly)) * (T 1 * T (-1)) +
        (C (T (-1) : LPoly) ^ 2) * (T 1 * T 1) - C (1 : LPoly) := by rw [map_one]; ring
    _ = -C (T (-2) : LPoly) - C (T (-2) + T (-4) : LPoly) +
        C (T (-2) : LPoly) * T 2 - C (1 : LPoly) := by rw [h1, h2, h3, h4, mul_one]
    _ = -C (1 + 2 * T (-2) + T (-4) : LPoly) + C (T (-2) : LPoly) * T 2 := by
          have hs : C (T (-2) : LPoly) + C (T (-2) + T (-4) : LPoly) + C (1 : LPoly) =
              C (1 + 2 * T (-2) + T (-4) : LPoly) := by
            rw [← map_add, ← map_add]; congr 1; ring
          rw [← hs]; ring
    _ = -(C (T 4 + 2 * T 2 + 1 : LPoly) * C (T (-4) : LPoly)) +
        (C (T 2 : LPoly) * C (T (-4) : LPoly)) * T 2 := by rw [h5, h6]
    _ = (C (T 4 + 2 * T 2 + 1 : LPoly) - C (T 2 : LPoly) * T 2) * -C (T (-4) : LPoly) := by ring

private lemma trefoilL_sub_unlink :
    homfly trefoilL - homfly (.unlink 0) = deltaFactor * (-1) := by
  have hdef : homfly trefoilL - homfly (.unlink 0) =
      -(varL ^ 2) * 1 - varL * varM * (-(varL ^ 2) * (-(C lAddInv) * varMinv) - varL * varM * 1) - 1 := by
    simp [trefoilL, hopfNeg, homfly]
  rw [hdef]
  simp only [deltaFactor, varL, varM, varMinv, lAddInv]
  have h1 : C (T 1 : LPoly) ^ 2 = C (T 2 : LPoly) := by
    rw [← map_pow, T_pow]; norm_num
  have h2 : C (T 1 : LPoly) ^ 3 = C (T 3 : LPoly) := by
    rw [← map_pow, T_pow]; norm_num
  have h3 : C (T 3 : LPoly) * C (T 1 + T (-1) : LPoly) = C (T 4 + T 2 : LPoly) := by
    rw [← map_mul, mul_add]
    have ha : (T 3 : LPoly) * T 1 = T 4 := by rw [← T_add]; norm_num
    have hb : (T 3 : LPoly) * T (-1) = T 2 := by rw [← T_add]; norm_num
    rw [ha, hb]
  have h4 : (T 1 : HomflyRing) * T (-1) = 1 := by rw [← T_add]; norm_num
  have h5 : (T 1 : HomflyRing) * T 1 = T 2 := by rw [← T_add]; norm_num
  calc -(C (T 1 : LPoly) ^ 2) * 1 -
        C (T 1 : LPoly) * T 1 *
          (-(C (T 1 : LPoly) ^ 2) * (-(C (T 1 + T (-1) : LPoly)) * T (-1)) -
            C (T 1 : LPoly) * T 1 * 1) - 1
      = -(C (T 1 : LPoly) ^ 2) -
        (C (T 1 : LPoly) ^ 3 * C (T 1 + T (-1) : LPoly)) * (T 1 * T (-1)) +
        (C (T 1 : LPoly) ^ 2) * (T 1 * T 1) - C (1 : LPoly) := by rw [map_one]; ring
    _ = -C (T 2 : LPoly) - C (T 4 + T 2 : LPoly) +
        C (T 2 : LPoly) * T 2 - C (1 : LPoly) := by rw [h1, h2, h3, h4, h5, mul_one]
    _ = -C (T 4 + 2 * T 2 + 1 : LPoly) + C (T 2 : LPoly) * T 2 := by
          have hs : C (T 2 : LPoly) + C (T 4 + T 2 : LPoly) + C (1 : LPoly) =
              C (T 4 + 2 * T 2 + 1 : LPoly) := by
            rw [← map_add, ← map_add]; congr 1; ring
          rw [← hs]; ring
    _ = (C (T 4 + 2 * T 2 + 1 : LPoly) - C (T 2 : LPoly) * T 2) * -1 := by ring

private lemma figureEight_sub_unlink :
    homfly figureEight - homfly (.unlink 0) =
      deltaFactor * (-C (T (-2) : LPoly)) := by
  simp only [figureEight, homfly, pow_zero, hopfPos_eq]
  simp only [deltaFactor, varL, varLinv, varM, varMinv]
  have h1 : C (T 1 : LPoly) ^ 2 = C (T 2 : LPoly) := by
    rw [← map_pow, T_pow]; norm_num
  have h2 : C (T 1 : LPoly) * C (T (-1) + T (-3) : LPoly) = C (1 + T (-2) : LPoly) := by
    rw [← map_mul, mul_add]
    have ha : (T 1 : LPoly) * T (-1) = 1 := by rw [← T_add]; norm_num
    have hb : (T 1 : LPoly) * T (-3) = T (-2) := by rw [← T_add]; norm_num
    rw [ha, hb]
  have h3 : C (T 1 : LPoly) * C (T (-1) : LPoly) = 1 := by
    rw [← map_mul, ← T_add]; norm_num
  have h4 : (T 1 : HomflyRing) * T (-1) = 1 := by rw [← T_add]; norm_num
  have h5 : (T 1 : HomflyRing) * T 1 = T 2 := by rw [← T_add]; norm_num
  have h6 : C (T 4 + 2 * T 2 + 1 : LPoly) * C (T (-2) : LPoly) =
      C (T 2 + 2 + T (-2) : LPoly) := by
    rw [← map_mul, add_mul, add_mul, mul_assoc, one_mul]
    have ha : (T 4 : LPoly) * T (-2) = T 2 := by rw [← T_add]; norm_num
    have hb : (T 2 : LPoly) * T (-2) = 1 := by rw [← T_add]; norm_num
    rw [ha, hb, mul_one]
  have h7 : C (T 2 : LPoly) * C (T (-2) : LPoly) = 1 := by
    rw [← map_mul, ← T_add]; norm_num
  calc -(C (T 1 : LPoly) ^ 2) * 1 -
        C (T 1 : LPoly) * T 1 *
          (C (T (-1) + T (-3) : LPoly) * T (-1) - C (T (-1) : LPoly) * T 1) - 1
      = -(C (T 1 : LPoly) ^ 2) -
        (C (T 1 : LPoly) * C (T (-1) + T (-3) : LPoly)) * (T 1 * T (-1)) +
        (C (T 1 : LPoly) * C (T (-1) : LPoly)) * (T 1 * T 1) - C (1 : LPoly) := by
          rw [map_one]; ring
    _ = -C (T 2 : LPoly) - C (1 + T (-2) : LPoly) + T 2 - C (1 : LPoly) := by
          rw [h1, h2, h3, h4, h5, mul_one, one_mul]
    _ = -C (T 2 + 2 + T (-2) : LPoly) + T 2 := by
          have hs : C (T 2 : LPoly) + C (1 + T (-2) : LPoly) + C (1 : LPoly) =
              C (T 2 + 2 + T (-2) : LPoly) := by
            rw [← map_add, ← map_add]; congr 1; ring
          rw [← hs]; ring
    _ = -(C (T 4 + 2 * T 2 + 1 : LPoly) * C (T (-2) : LPoly)) +
        (C (T 2 : LPoly) * C (T (-2) : LPoly)) * T 2 := by rw [h6, h7, one_mul]
    _ = (C (T 4 + 2 * T 2 + 1 : LPoly) - C (T 2 : LPoly) * T 2) * -C (T (-2) : LPoly) := by ring

private lemma not_deltaFactor_dvd_unlink_diff :
    ¬ (deltaFactor ∣ (homfly (.unlink 1) - homfly (.unlink 0))) := by
  intro hd
  have hev := (eval_eq_zero_of_deltaFactor_dvd _ hd).1
  have h1 := (eval_and_parity_homfly (.unlink 1)).1
  have h0 := (eval_and_parity_homfly (.unlink 0)).1
  rw [map_sub, h1, h0] at hev
  have h2 : algebraMap LPoly EvalRing (-2 : LPoly) = algebraMap LPoly EvalRing (0 : LPoly) := by
    rw [map_neg, map_ofNat, map_zero]
    have h10 : (-1 : EvalRing) ^ 1 - (-1 : EvalRing) ^ 0 = -2 := by ring
    rw [← h10]
    exact hev
  have h3 : (-2 : LPoly) = 0 := algebraMap_evalRing_injective h2
  have h4 : (-2 : LPoly).coeff 0 = (0 : LPoly).coeff 0 := congrArg (fun p => p.coeff 0) h3
  have h5 : (-2 : LPoly) = C (-2 : ℤ) := by
    rw [map_neg, map_ofNat]
  rw [h5, ← single_eq_C] at h4
  simp at h4

end OMA.S_mo_361586

theorem OMA.solution : type_of% @OMA.S_mo_361586.main :=
  ⟨OMA.S_mo_361586.homfly_unlink_zero,
   OMA.S_mo_361586.skein_posSplit,
   OMA.S_mo_361586.skein_posMerge,
   OMA.S_mo_361586.skein_negSplit,
   OMA.S_mo_361586.skein_negMerge,
   OMA.S_mo_361586.splitUnion_connSum,
   OMA.S_mo_361586.eval_and_parity_homfly,
   OMA.S_mo_361586.deltaFactor_dvd_iff_evalPlus_eq_zero,
   OMA.S_mo_361586.eval_eq_zero_of_deltaFactor_dvd,
   OMA.S_mo_361586.deltaFactor_dvd_homfly_sub,
   OMA.S_mo_361586.hopfPos_sub_unlink,
   OMA.S_mo_361586.trefoilR_sub_unlink,
   OMA.S_mo_361586.trefoilL_sub_unlink,
   OMA.S_mo_361586.figureEight_sub_unlink,
   OMA.S_mo_361586.not_deltaFactor_dvd_unlink_diff⟩
