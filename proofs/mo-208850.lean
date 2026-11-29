import OMAStatements.S_mo_208850
import Mathlib

/-!
Intermediate fields of a pure real radical extension `ℚ(x) / ℚ`.

Given `a ∈ ℚ` with `0 < a`, `n > 0` such that `X ^ n - a` is irreducible over `ℚ`, and `x > 0`
in `ℝ` with `x ^ n = a`, every intermediate field `E` of `ℚ(x) / ℚ` has the form `ℚ(y)` where
`y = x ^ m > 0`, `d = [E : ℚ] ∣ n`, `d * m = n`, and `y ^ d = a`.

The key step is to examine the constant term `c ∈ E` of the minimal polynomial `p` of `x` over
`E`. Every complex root `r` of `p` satisfies `r ^ n = a = x ^ n` and hence `‖r‖ = x`. By Vieta,
`|c| = x ^ m`, so `y = x ^ m = ±c ∈ E`. Comparing degrees via the tower law then forces `E = ℚ(y)`.
-/

open Polynomial IntermediateField

private lemma adjoin_simple_eq_top_of_intermediate {x : ℝ}
    (E : IntermediateField ℚ ℚ⟮x⟯) :
    IntermediateField.adjoin E ({⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩} : Set ℚ⟮x⟯) = ⊤ := by
  set xK : ℚ⟮x⟯ := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  set T : IntermediateField E ℚ⟮x⟯ := IntermediateField.adjoin E ({xK} : Set ℚ⟮x⟯)
  rw [eq_top_iff]
  intro z _
  have hle : ℚ⟮x⟯ ≤ (T.restrictScalars ℚ).map ℚ⟮x⟯.val := by
    rw [IntermediateField.adjoin_le_iff]
    intro r hr
    simp only [Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨xK, IntermediateField.mem_adjoin_simple_self E xK, rfl⟩
  obtain ⟨w, hw, hwz⟩ := hle z.2
  have : w = z := Subtype.ext hwz
  rwa [← this]

theorem OMA.solution : type_of% @OMA.S_mo_208850.main := by
  intro a n ha hn hirr x hx hxn E
  set xK : ℚ⟮x⟯ := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  -- Step 1: minpoly ℚ x = X ^ n - C a and [ℚ⟮x⟯ : ℚ] = n
  have hP_monic : ((X : ℚ[X]) ^ n - C a).Monic := monic_X_pow_sub_C a hn.ne'
  have hP_aeval : aeval x ((X : ℚ[X]) ^ n - C a) = 0 := by
    simp [hxn]
  have hint_x : IsIntegral ℚ x := ⟨(X : ℚ[X]) ^ n - C a, hP_monic, hP_aeval⟩
  have hmin_x : minpoly ℚ x = (X : ℚ[X]) ^ n - C a :=
    (minpoly.eq_of_irreducible_of_monic hirr hP_aeval hP_monic).symm
  have hfin_K : Module.finrank ℚ ℚ⟮x⟯ = n := by
    rw [IntermediateField.adjoin.finrank hint_x, hmin_x, natDegree_X_pow_sub_C]
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint_x
  -- Step 2: Tower law d * m = n
  set d := Module.finrank ℚ E
  set m := Module.finrank E ℚ⟮x⟯
  have hdm : d * m = n := by
    rw [Module.finrank_mul_finrank ℚ E ℚ⟮x⟯, hfin_K]
  have hdn : d ∣ n := ⟨m, hdm.symm⟩
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hdm.symm ▸ hn)
  -- Step 3: Minimal polynomial p of xK over E
  have hxK_pow : xK ^ n = (a : ℚ⟮x⟯) := by
    apply Subtype.ext
    simpa [xK] using hxn
  set Q : E[X] := (X : E[X]) ^ n - C (a : E)
  have hQ_monic : Q.Monic := monic_X_pow_sub_C (a : E) hn.ne'
  have hQ_aeval : aeval xK Q = 0 := by
    simp [Q, hxK_pow]
  have hint_xK : IsIntegral E xK := ⟨Q, hQ_monic, hQ_aeval⟩
  set p : E[X] := minpoly E xK
  have hp_monic : p.Monic := minpoly.monic hint_xK
  have hp_dvd : p ∣ Q := minpoly.dvd E xK hQ_aeval
  have hp_deg : p.natDegree = m := by
    have h1 := IntermediateField.adjoin.finrank hint_xK
    have htop := adjoin_simple_eq_top_of_intermediate E
    have h2 : Module.finrank E (IntermediateField.adjoin E ({xK} : Set ℚ⟮x⟯)) = m := by
      rw [htop]
      exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    exact h1.symm.trans h2
  -- Map p into ℂ[X]
  let φ : E →+* ℂ := (algebraMap ℝ ℂ).comp (ℚ⟮x⟯.val.toRingHom.comp E.val.toRingHom)
  set pC : ℂ[X] := p.map φ
  have hpC_monic : pC.Monic := hp_monic.map φ
  have hpC_deg : pC.natDegree = m := by
    rw [hp_monic.natDegree_map, hp_deg]
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  have hroots_card : pC.roots.card = m := by
    rw [← hpC_deg, hpC_splits.natDegree_eq_card_roots]
  have hroot_norm : ∀ r ∈ pC.roots, ‖r‖ = x := by
    intro r hr
    have hrc : pC.IsRoot r := (Polynomial.mem_roots hpC_monic.ne_zero).mp hr
    have hQ_map : Q.map φ = (X : ℂ[X]) ^ n - C (a : ℂ) := by
      simp [Q, φ]
    have hdvdC : pC ∣ (X : ℂ[X]) ^ n - C (a : ℂ) := by
      rw [← hQ_map]
      exact Polynomial.map_dvd φ hp_dvd
    have hevalQ : eval r ((X : ℂ[X]) ^ n - C (a : ℂ)) = 0 := by
      obtain ⟨q, hq⟩ := hdvdC
      rw [hq, eval_mul, hrc.eq_zero, zero_mul]
    have hrn : r ^ n = (x : ℂ) ^ n := by
      have h1 : r ^ n = (a : ℂ) := sub_eq_zero.mp (by simpa using hevalQ)
      rw [h1]
      exact_mod_cast hxn.symm
    have hnorm_pow : ‖r‖ ^ n = x ^ n := by
      rw [← norm_pow, hrn, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    exact (pow_left_inj₀ (norm_nonneg r) hx.le hn.ne').mp hnorm_pow
  -- Constant term of p has absolute value x ^ m
  set c : E := p.coeff 0
  have hnorm_prod : ∀ s : Multiset ℂ, (∀ r ∈ s, ‖r‖ = x) → ‖s.prod‖ = x ^ s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons r s ih =>
      intro h
      simp [h r (Multiset.mem_cons_self r s),
        ih (fun t ht => h t (Multiset.mem_cons_of_mem ht)), pow_succ']
  have hphi_c_norm : ‖φ c‖ = x ^ m := by
    have h0 : φ c = (-1 : ℂ) ^ pC.natDegree * pC.roots.prod := by
      rw [← coeff_map, hpC_splits.coeff_zero_eq_prod_roots_of_monic hpC_monic]
    rw [h0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hnorm_prod pC.roots hroot_norm, hroots_card]
  have hc_abs : |((c : ℚ⟮x⟯) : ℝ)| = x ^ m := by
    have h1 : ‖φ c‖ = |((c : ℚ⟮x⟯) : ℝ)| := by
      simp [φ]
    rw [← h1, hphi_c_norm]
  -- Step 4: y = xK ^ m ∈ E and satisfies all conditions
  set y : ℚ⟮x⟯ := xK ^ m
  have hy_val : (y : ℝ) = x ^ m := by
    simp [y, xK]
  have hyE : y ∈ E := by
    rcases eq_or_eq_neg_of_abs_eq (hc_abs.trans hy_val.symm) with hpos | hneg
    · have : y = (c : ℚ⟮x⟯) := Subtype.ext hpos.symm
      rw [this]
      exact c.2
    · have : y = -(c : ℚ⟮x⟯) := Subtype.ext (by simp [hneg])
      rw [this]
      exact E.neg_mem c.2
  refine ⟨d, hdn, y, ?_, ?_, ?_⟩
  · rw [hy_val]
    exact pow_pos hx m
  · apply Subtype.ext
    have h1 : ((y ^ d : ℚ⟮x⟯) : ℝ) = x ^ (m * d) := by
      simp [hy_val, pow_mul]
    rw [h1, mul_comm, hdm, hxn]
    rfl
  · -- Show E = ℚ⟮y⟯ by degree comparison
    have hle : ℚ⟮y⟯ ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      rwa [hz]
    set y' : ℚ⟮y⟯ := ⟨y, IntermediateField.mem_adjoin_simple_self ℚ y⟩
    set R : ℚ⟮y⟯[X] := (X : ℚ⟮y⟯[X]) ^ m - C y'
    have hR_monic : R.Monic := monic_X_pow_sub_C y' hm_pos.ne'
    have hR_aeval : aeval xK R = 0 := by
      simp [R, y', y]
    have hint_y : IsIntegral ℚ⟮y⟯ xK := ⟨R, hR_monic, hR_aeval⟩
    have hfin_yK : Module.finrank ℚ⟮y⟯ ℚ⟮x⟯ ≤ m := by
      have h1 := IntermediateField.adjoin.finrank hint_y
      have htop := adjoin_simple_eq_top_of_intermediate ℚ⟮y⟯
      have h2 : Module.finrank ℚ⟮y⟯ ℚ⟮x⟯ = (minpoly ℚ⟮y⟯ xK).natDegree := by
        rw [← h1, htop]
        exact (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm
      rw [h2]
      calc (minpoly ℚ⟮y⟯ xK).natDegree
          ≤ R.natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ⟮y⟯ xK hR_aeval) hR_monic.ne_zero
        _ = m := natDegree_X_pow_sub_C
    have htower_y : Module.finrank ℚ ℚ⟮y⟯ * Module.finrank ℚ⟮y⟯ ℚ⟮x⟯ = d * m := by
      rw [Module.finrank_mul_finrank ℚ ℚ⟮y⟯ ℚ⟮x⟯, hfin_K, hdm]
    have hfin_y_ge : d ≤ Module.finrank ℚ ℚ⟮y⟯ := by
      nlinarith
    have hsub_eq : ℚ⟮y⟯.toSubmodule = E.toSubmodule :=
      Submodule.eq_of_le_of_finrank_le hle hfin_y_ge
    ext z
    exact (SetLike.ext_iff.mp hsub_eq z).symm
