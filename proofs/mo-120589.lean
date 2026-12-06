import OMAStatements.S_mo_120589
import Mathlib

open Polynomial

private lemma isPrimitive_of_irreducible_pos {f : ℤ[X]} (hf : Irreducible f)
    (hdeg : 0 < f.natDegree) : f.IsPrimitive := by
  intro r hr
  rcases hr with ⟨q, hq⟩
  rcases hf.isUnit_or_isUnit hq with hu | hu
  · exact Polynomial.isUnit_C.mp hu
  · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hdeg_le : f.natDegree ≤ (C r).natDegree + q.natDegree := by
      rw [hq]
      exact Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_C, hq0, zero_add] at hdeg_le
    omega

private lemma clearDenom_spec (p : ℚ[X]) (M : ℕ) (hM : ∀ i ∈ p.support, (p.coeff i).den ∣ M) :
    let P : ℤ[X] := ∑ i ∈ p.support, C ((p.coeff i).num * (M / (p.coeff i).den : ℕ)) * X ^ i
    P.map (Int.castRingHom ℚ) = C (M : ℚ) * p := by
  intro P
  ext k
  simp only [P, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.finset_sum_coeff]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · obtain ⟨t, ht⟩ := hM k hk
      have hden : (p.coeff k).den ≠ 0 := (p.coeff k).den_ne_zero
      have hdiv : M / (p.coeff k).den = t := by
        rw [ht, Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hden)]
      rw [hdiv, Polynomial.coeff_C_mul_X_pow, if_pos rfl, Polynomial.coeff_C_mul, ht]
      have hdenq : ((p.coeff k).den : ℚ) ≠ 0 := by exact_mod_cast hden
      have hnum : ((p.coeff k).num : ℚ) = ((p.coeff k).den : ℚ) * p.coeff k := by
        calc ((p.coeff k).num : ℚ) = ((p.coeff k).den : ℚ) * (((p.coeff k).num : ℚ) / ((p.coeff k).den : ℚ)) :=
              (mul_div_cancel₀ _ hdenq).symm
          _ = ((p.coeff k).den : ℚ) * p.coeff k := by rw [Rat.num_div_den]
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [hnum]
      ring
    · intro i _ hik
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hik)]
    · intro hk2
      exact False.elim (hk2 hk)
  · have hpk : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [Polynomial.coeff_C_mul, hpk, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hik : k ≠ i := fun h => hk (h ▸ hi)
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hik]

theorem OMA.solution : type_of% @OMA.S_mo_120589.main := by
  intro f g hf hg hnot
  by_cases hf0 : f.natDegree = 0
  · have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf0
    have hne : f.coeff 0 ≠ 0 := by
      intro hc
      apply hf.ne_zero
      rw [hfC, hc, C_0]
    have hne_abs : (f.coeff 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
    refine (f.coeff 0).natAbs.divisors.finite_toSet.subset ?_
    intro p hp
    rcases hp with ⟨_, n, hpf, _⟩
    rw [hfC, Polynomial.eval_C] at hpf
    have hpdvd : p ∣ (f.coeff 0).natAbs := Int.natCast_dvd.mp hpf
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hpdvd, hne_abs⟩)
  · by_cases hg0 : g.natDegree = 0
    · have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg0
      have hne : g.coeff 0 ≠ 0 := by
        intro hc
        apply hg.ne_zero
        rw [hgC, hc, C_0]
      have hne_abs : (g.coeff 0).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
      refine (g.coeff 0).natAbs.divisors.finite_toSet.subset ?_
      intro p hp
      rcases hp with ⟨_, n, _, hpg⟩
      rw [hgC, Polynomial.eval_C] at hpg
      have hpdvd : p ∣ (g.coeff 0).natAbs := Int.natCast_dvd.mp hpg
      exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hpdvd, hne_abs⟩)
    · have hf_prim : f.IsPrimitive :=
        isPrimitive_of_irreducible_pos hf (Nat.pos_of_ne_zero hf0)
      have hg_prim : g.IsPrimitive :=
        isPrimitive_of_irreducible_pos hg (Nat.pos_of_ne_zero hg0)
      let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
      let gQ : ℚ[X] := g.map (Int.castRingHom ℚ)
      have hfQ : Irreducible fQ :=
        (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_prim).mp hf
      have hgQ : Irreducible gQ :=
        (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg_prim).mp hg
      have h_not_assocQ : ¬ Associated fQ gQ := by
        rintro ⟨u, hu⟩
        obtain ⟨q, hq_unit, hq_eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
        have hq_ne : q ≠ 0 := hq_unit.ne_zero
        have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
        have hmul : fQ * C (q.num : ℚ) = gQ * C (q.den : ℚ) := by
          have h1 : fQ * C q = gQ := by
            rw [hq_eq]
            exact hu
          have h2 : C (q.den : ℚ) * (fQ * C q) = C (q.den : ℚ) * gQ := congrArg (C (q.den : ℚ) * ·) h1
          have h3 : (q.den : ℚ) * q = (q.num : ℚ) := by
            calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den]
              _ = (q.num : ℚ) := mul_div_cancel₀ _ hden_ne
          calc fQ * C (q.num : ℚ) = fQ * C ((q.den : ℚ) * q) := by rw [h3]
            _ = C (q.den : ℚ) * (fQ * C q) := by rw [map_mul]; ring
            _ = C (q.den : ℚ) * gQ := h2
            _ = gQ * C (q.den : ℚ) := mul_comm _ _
        have hint : f * C q.num = g * C (q.den : ℤ) := by
          apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
          simpa [fQ, gQ, Polynomial.map_mul, Polynomial.map_C] using hmul
        have hcop_int : IsCoprime q.num (q.den : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr q.reduced
        have hcop_poly : IsCoprime (C q.num) (C (q.den : ℤ)) :=
          hcop_int.map C
        have hdvd_g : C q.num ∣ g := by
          apply hcop_poly.dvd_of_dvd_mul_right
          exact ⟨f, by rw [← hint, mul_comm]⟩
        have hdvd_f : C (q.den : ℤ) ∣ f := by
          apply hcop_poly.symm.dvd_of_dvd_mul_right
          exact ⟨g, by rw [hint, mul_comm]⟩
        have hua : IsUnit (C q.num) := Polynomial.isUnit_C.mpr (hg_prim q.num hdvd_g)
        have hub : IsUnit (C (q.den : ℤ)) := Polynomial.isUnit_C.mpr (hf_prim (q.den : ℤ) hdvd_f)
        obtain ⟨ua, hua'⟩ := hua
        obtain ⟨ub, hub'⟩ := hub
        apply hnot
        refine ⟨ua * ub⁻¹, ?_⟩
        calc f * ↑(ua * ub⁻¹) = (f * ↑ua) * ↑ub⁻¹ := by rw [Units.val_mul, mul_assoc]
          _ = (f * C q.num) * ↑ub⁻¹ := by rw [hua']
          _ = (g * C (q.den : ℤ)) * ↑ub⁻¹ := by rw [hint]
          _ = g * (↑ub * ↑ub⁻¹) := by rw [hub', mul_assoc]
          _ = g := by simp
      let d := EuclideanDomain.gcd fQ gQ
      have hd_unit : IsUnit d := by
        have hdf : d ∣ fQ := EuclideanDomain.gcd_dvd_left fQ gQ
        have hdg : d ∣ gQ := EuclideanDomain.gcd_dvd_right fQ gQ
        rcases hdf with ⟨q, hq⟩
        rcases hfQ.isUnit_or_isUnit hq with hu | hqu
        · exact hu
        · have hf_dvd_d : fQ ∣ d := by
            rcases hqu with ⟨v, hv⟩
            exact ⟨↑v⁻¹, by rw [hq, ← hv, mul_assoc, Units.mul_inv, mul_one]⟩
          have hf_dvd_g : fQ ∣ gQ := dvd_trans hf_dvd_d hdg
          rcases hf_dvd_g with ⟨r, hr⟩
          rcases hgQ.isUnit_or_isUnit hr with hfu | hru
          · exact False.elim (hfQ.not_isUnit hfu)
          · exact False.elim (h_not_assocQ ⟨hru.unit, hr.symm⟩)
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv'.mp hd_unit
      let uQ := v * EuclideanDomain.gcdA fQ gQ
      let vQ := v * EuclideanDomain.gcdB fQ gQ
      have hbez : uQ * fQ + vQ * gQ = 1 := by
        have h := EuclideanDomain.gcd_eq_gcd_ab fQ gQ
        calc uQ * fQ + vQ * gQ = v * (fQ * EuclideanDomain.gcdA fQ gQ + gQ * EuclideanDomain.gcdB fQ gQ) := by
              dsimp [uQ, vQ]; ring
          _ = v * d := by rw [← h]
          _ = 1 := hv
      let D : ℕ := (∏ i ∈ uQ.support, (uQ.coeff i).den) * (∏ i ∈ vQ.support, (vQ.coeff i).den)
      have hD_pos : 0 < D := by
        dsimp [D]
        apply Nat.mul_pos <;> apply Finset.prod_pos <;> intro i _ <;> exact Nat.pos_of_ne_zero (Rat.den_ne_zero _)
      have hDu : ∀ i ∈ uQ.support, (uQ.coeff i).den ∣ D := fun i hi =>
        dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hi) _
      have hDv : ∀ i ∈ vQ.support, (vQ.coeff i).den ∣ D := fun i hi =>
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
      let U : ℤ[X] := ∑ i ∈ uQ.support, C ((uQ.coeff i).num * (D / (uQ.coeff i).den : ℕ)) * X ^ i
      let V : ℤ[X] := ∑ i ∈ vQ.support, C ((vQ.coeff i).num * (D / (vQ.coeff i).den : ℕ)) * X ^ i
      have hU_map : U.map (Int.castRingHom ℚ) = C (D : ℚ) * uQ := clearDenom_spec uQ D hDu
      have hV_map : V.map (Int.castRingHom ℚ) = C (D : ℚ) * vQ := clearDenom_spec vQ D hDv
      have hbezZ : U * f + V * g = C (D : ℤ) := by
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
        change U.map (Int.castRingHom ℚ) * fQ + V.map (Int.castRingHom ℚ) * gQ =
          C ((Int.castRingHom ℚ) (D : ℤ))
        rw [hU_map, hV_map, eq_intCast, Int.cast_natCast]
        calc C (D : ℚ) * uQ * fQ + C (D : ℚ) * vQ * gQ = C (D : ℚ) * (uQ * fQ + vQ * gQ) := by ring
          _ = C (D : ℚ) * 1 := by rw [hbez]
          _ = C (D : ℚ) := mul_one _
      refine D.divisors.finite_toSet.subset ?_
      intro p hp
      rcases hp with ⟨_, n, hpf, hpg⟩
      have hev : (U.eval n) * (f.eval n) + (V.eval n) * (g.eval n) = (D : ℤ) := by
        have h := congrArg (Polynomial.eval n) hbezZ
        simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using h
      have hpdvdZ : (p : ℤ) ∣ (D : ℤ) := by
        rw [← hev]
        exact dvd_add (dvd_mul_of_dvd_right hpf _) (dvd_mul_of_dvd_right hpg _)
      have hpdvd : p ∣ D := Int.ofNat_dvd.mp hpdvdZ
      exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hpdvd, Nat.ne_of_gt hD_pos⟩)
