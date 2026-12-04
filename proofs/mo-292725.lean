import OMAStatements.S_mo_292725

namespace OMA.P_mo_292725

open OMA.S_mo_292725 Polynomial

theorem solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf_irr hu
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  -- Step 1: Shift by a: g = f.comp (X + C a) is irreducible with g.coeff 0 = u (a unit)!
  obtain ⟨u, hu_eq⟩ := hu
  let g : R[X] := f.comp (X + C a)
  have hfg : g.comp (X - C a) = f := by
    simp [g, Polynomial.comp_assoc]
  have hg_irr : Irreducible g := by
    refine ⟨fun hgu => hf_irr.not_isUnit ?_, fun p q hpq => ?_⟩
    · rcases hgu with ⟨v, hv⟩
      rw [← hfg]
      exact isUnit_iff_exists_inv.mpr ⟨(v⁻¹ : R[X]ˣ).1.comp (X - C a), by
        rw [← Polynomial.mul_comp, ← hv, Units.mul_inv, Polynomial.one_comp]⟩
    · have h1 : f = p.comp (X - C a) * q.comp (X - C a) := by
        rw [← Polynomial.mul_comp, ← hpq, hfg]
      rcases hf_irr.isUnit_or_isUnit h1 with hp | hq
      · left
        rcases hp with ⟨v, hv⟩
        refine isUnit_iff_exists_inv.mpr ⟨(v⁻¹ : R[X]ˣ).1.comp (X + C a), ?_⟩
        have hcomp : (p.comp (X - C a)).comp (X + C a) = p := by simp [Polynomial.comp_assoc]
        rw [← hcomp, ← Polynomial.mul_comp, ← hv, Units.mul_inv, Polynomial.one_comp]
      · right
        rcases hq with ⟨v, hv⟩
        refine isUnit_iff_exists_inv.mpr ⟨(v⁻¹ : R[X]ˣ).1.comp (X + C a), ?_⟩
        have hcomp : (q.comp (X - C a)).comp (X + C a) = q := by simp [Polynomial.comp_assoc]
        rw [← hcomp, ← Polynomial.mul_comp, ← hv, Units.mul_inv, Polynomial.one_comp]
  have hg0 : g.coeff 0 = (u : R) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add]
    exact hu_eq.symm
  have hg_ne : g ≠ 0 := hg_irr.ne_zero
  have hg_deg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hgC : g = C (u : R) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hg0]
    exact hg_irr.not_isUnit (hgC ▸ isUnit_C.mpr u.isUnit)
  -- Step 2: Suffices to prove Irreducible (g.map ι) (since f.map ι = (g.map ι).comp (X - C (ι a)))!
  have hg_map_irr : Irreducible (g.map ι) := by
    have hdeg_map : (g.map ι).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hι_inj _
    have hnot_unit : ¬ IsUnit (g.map ι) := by
      intro h
      have := Polynomial.natDegree_eq_zero_of_isUnit h
      omega
    refine ⟨hnot_unit, fun p q hpq => ?_⟩
    by_contra hneither
    push Not at hneither
    obtain ⟨hp_nu, hq_nu⟩ := hneither
    have hgmap_ne : g.map ι ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hdeg_map; omega
    have hp_ne : p ≠ 0 := fun h => hgmap_ne (by rw [hpq, h, zero_mul])
    have hq_ne : q ≠ 0 := fun h => hgmap_ne (by rw [hpq, h, mul_zero])
    have hp_deg : 0 < p.natDegree :=
      Nat.pos_of_ne_zero fun h => hp_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hp_ne, h]; rfl))
    have hq_deg : 0 < q.natDegree :=
      Nat.pos_of_ne_zero fun h => hq_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hq_ne, h]; rfl))
    have hcoeff0 : p.coeff 0 * q.coeff 0 = ι (u : R) := by
      have := congrArg (fun r : K[X] => r.coeff 0) hpq
      simp only [Polynomial.coeff_map, hg0, Polynomial.mul_coeff_zero] at this
      exact this.symm
    have hp0_ne : p.coeff 0 ≠ 0 := fun h => by
      rw [h, zero_mul] at hcoeff0
      exact (map_ne_zero_iff ι hι_inj).mpr u.ne_zero hcoeff0.symm
    have hq0_ne : q.coeff 0 ≠ 0 := fun h => by
      rw [h, mul_zero] at hcoeff0
      exact (map_ne_zero_iff ι hι_inj).mpr u.ne_zero hcoeff0.symm
    -- Define h = C u⁻¹ * g.reverse ∈ R[X]; h is MONIC!
    let h : R[X] := C ((u⁻¹ : Rˣ) : R) * g.reverse
    have hrev_deg : g.reverse.natDegree = g.natDegree := by
      refine le_antisymm (Polynomial.reverse_natDegree_le _) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self, hg0]
      exact u.ne_zero
    have hrev_lc : g.reverse.leadingCoeff = (u : R) := by
      rw [Polynomial.leadingCoeff, hrev_deg, Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self, hg0]
    have hh_monic : h.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hrev_lc]
      exact Units.inv_mul u
    have hh_map : h.map ι = C (ι ((u⁻¹ : Rˣ) : R)) * (g.map ι).reverse := by
      rw [Polynomial.map_mul, Polynomial.map_C]
      congr 1
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg_map,
        Polynomial.coeff_map]
    -- Reverse factorization: (g.map ι).reverse = p.reverse * q.reverse!
    have hrev_mul : (g.map ι).reverse = p.reverse * q.reverse := by
      rw [hpq, Polynomial.reverse_mul_of_domain]
    have hpr_dvd : p.reverse ∣ h.map ι := by
      refine ⟨C (ι ((u⁻¹ : Rˣ) : R)) * q.reverse, ?_⟩
      rw [hh_map, hrev_mul]; ring
    have hqr_dvd : q.reverse ∣ h.map ι := by
      refine ⟨C (ι ((u⁻¹ : Rˣ) : R)) * p.reverse, ?_⟩
      rw [hh_map, hrev_mul]; ring
    obtain ⟨p', hp'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := K) hh_monic hpr_dvd
    obtain ⟨q', hq'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := K) hh_monic hqr_dvd
    -- Show p' * q' = h in R[X]!
    have hpr_deg : p.reverse.natDegree = p.natDegree := by
      refine le_antisymm (Polynomial.reverse_natDegree_le _) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rwa [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    have hqr_deg : q.reverse.natDegree = q.natDegree := by
      refine le_antisymm (Polynomial.reverse_natDegree_le _) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rwa [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    have hpr_lc : p.reverse.leadingCoeff = p.coeff 0 := by
      rw [Polynomial.leadingCoeff, hpr_deg, Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    have hqr_lc : q.reverse.leadingCoeff = q.coeff 0 := by
      rw [Polynomial.leadingCoeff, hqr_deg, Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    have hpq'_eq : p' * q' = h := by
      apply Polynomial.map_injective ι hι_inj
      have hmul : (p' * q').map ι * C (ι (u : R)) = h.map ι * C (ι (u : R)) := by
        calc (p' * q').map ι * C (ι (u : R))
            = (p'.map ι * C p.reverse.leadingCoeff) * (q'.map ι * C q.reverse.leadingCoeff) := by
              rw [Polynomial.map_mul, hpr_lc, hqr_lc, ← hcoeff0, map_mul]; ring
          _ = p.reverse * q.reverse := by rw [hp', hq']
          _ = (g.map ι).reverse := hrev_mul.symm
          _ = h.map ι * C (ι (u : R)) := by
              rw [hh_map, mul_comm (C _), mul_assoc, ← C_mul, ← map_mul, Units.inv_mul, map_one,
                C_1, mul_one]
      have hCu_ne : C (ι (u : R)) ≠ (0 : K[X]) := by
        simp [(map_ne_zero_iff ι hι_inj).mpr u.ne_zero]
      exact mul_right_cancel₀ hCu_ne hmul
    -- Reverse back: g = (C u * p'.reverse) * q'.reverse!
    have hp'_ne : p' ≠ 0 := fun h0 => hh_monic.ne_zero (by rw [← hpq'_eq, h0, zero_mul])
    have hq'_ne : q' ≠ 0 := fun h0 => hh_monic.ne_zero (by rw [← hpq'_eq, h0, mul_zero])
    have hp'_deg : p'.natDegree = p.natDegree := by
      have h1 : (p'.map ι).natDegree = p.reverse.natDegree := by
        have hlc_ne : p.reverse.leadingCoeff ≠ 0 := hpr_lc ▸ hp0_ne
        have := congrArg Polynomial.natDegree hp'
        rw [Polynomial.natDegree_mul_C hlc_ne] at this
        exact this
      rw [Polynomial.natDegree_map_eq_of_injective hι_inj] at h1
      exact h1.trans hpr_deg
    have hq'_deg : q'.natDegree = q.natDegree := by
      have h1 : (q'.map ι).natDegree = q.reverse.natDegree := by
        have hlc_ne : q.reverse.leadingCoeff ≠ 0 := hqr_lc ▸ hq0_ne
        have := congrArg Polynomial.natDegree hq'
        rw [Polynomial.natDegree_mul_C hlc_ne] at this
        exact this
      rw [Polynomial.natDegree_map_eq_of_injective hι_inj] at h1
      exact h1.trans hqr_deg
    have hh0 : h.coeff 0 ≠ 0 := by
      simp only [h, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse]
      exact mul_ne_zero u⁻¹.ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg_ne)
    have hp'0 : p'.coeff 0 ≠ 0 := fun h0 => hh0 (by
      rw [← hpq'_eq, Polynomial.mul_coeff_zero, h0, zero_mul])
    have hq'0 : q'.coeff 0 ≠ 0 := fun h0 => hh0 (by
      rw [← hpq'_eq, Polynomial.mul_coeff_zero, h0, mul_zero])
    have hg_rev_rev : g.reverse.reverse = g := by
      ext k
      rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse, hrev_deg, Polynomial.revAt_invol]
    have hfac_g : g = (C (u : R) * p'.reverse) * q'.reverse := by
      have hrev_h : h.reverse = C ((u⁻¹ : Rˣ) : R) * g := by
        dsimp only [h]
        rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, hg_rev_rev]
      have h1 : p'.reverse * q'.reverse = C ((u⁻¹ : Rˣ) : R) * g := by
        rw [← Polynomial.reverse_mul_of_domain, hpq'_eq, hrev_h]
      calc g = C (u : R) * (C ((u⁻¹ : Rˣ) : R) * g) := by
            rw [← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
        _ = C (u : R) * (p'.reverse * q'.reverse) := by rw [← h1]
        _ = (C (u : R) * p'.reverse) * q'.reverse := by ring
    have hpr'_deg : p'.reverse.natDegree = p'.natDegree := by
      refine le_antisymm (Polynomial.reverse_natDegree_le _) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rwa [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    have hqr'_deg : q'.reverse.natDegree = q'.natDegree := by
      refine le_antisymm (Polynomial.reverse_natDegree_le _) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rwa [Polynomial.coeff_reverse, Polynomial.revAt_le le_rfl, Nat.sub_self]
    rcases hg_irr.isUnit_or_isUnit hfac_g with h1 | h2
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit h1
      rw [Polynomial.natDegree_C_mul u.ne_zero, hpr'_deg, hp'_deg] at h0
      omega
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit h2
      rw [hqr'_deg, hq'_deg] at h0
      omega
  -- Transfer irreducibility from g.map ι back to f.map ι!
  have hf_map_eq : f.map ι = (g.map ι).comp (X - C (ι a)) := by
    rw [← hfg, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hg_map_eq : g.map ι = (f.map ι).comp (X + C (ι a)) := by
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  rw [hf_map_eq]
  refine ⟨fun hfu => hg_map_irr.not_isUnit ?_, fun p q hpq => ?_⟩
  · rcases hfu with ⟨v, hv⟩
    have hg_eq : g.map ι = ((g.map ι).comp (X - C (ι a))).comp (X + C (ι a)) := by
      simp [Polynomial.comp_assoc]
    rw [hg_eq]
    exact isUnit_iff_exists_inv.mpr ⟨(v⁻¹ : K[X]ˣ).1.comp (X + C (ι a)), by
      rw [← Polynomial.mul_comp, ← hv, Units.mul_inv, Polynomial.one_comp]⟩
  · have h1 : g.map ι = p.comp (X + C (ι a)) * q.comp (X + C (ι a)) := by
      rw [← Polynomial.mul_comp, ← hpq, Polynomial.comp_assoc]; simp
    rcases hg_map_irr.isUnit_or_isUnit h1 with hp | hq
    · left
      rcases hp with ⟨v, hv⟩
      refine isUnit_iff_exists_inv.mpr ⟨(v⁻¹ : K[X]ˣ).1.comp (X - C (ι a)), ?_⟩
      have hcomp : (p.comp (X + C (ι a))).comp (X - C (ι a)) = p := by simp [Polynomial.comp_assoc]
      rw [← hcomp, ← Polynomial.mul_comp, ← hv, Units.mul_inv, Polynomial.one_comp]
    · right
      rcases hq with ⟨v, hv⟩
      refine isUnit_iff_exists_inv.mpr ⟨(v⁻¹ : K[X]ˣ).1.comp (X - C (ι a)), ?_⟩
      have hcomp : (q.comp (X + C (ι a))).comp (X - C (ι a)) = q := by simp [Polynomial.comp_assoc]
      rw [← hcomp, ← Polynomial.mul_comp, ← hv, Units.mul_inv, Polynomial.one_comp]

end OMA.P_mo_292725

theorem OMA.solution : type_of% @OMA.S_mo_292725.main :=
  OMA.P_mo_292725.solution
