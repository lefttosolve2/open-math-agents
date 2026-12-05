import OMAStatements.S_mo_392320

namespace OMA.P_mo_392320

open OMA.S_mo_392320 Polynomial

theorem solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hgirr
  let _ : Fact (Irreducible g) := ⟨hgirr⟩
  let K := AdjoinRoot g
  let ι : ℚ →+* K := algebraMap ℚ K
  have hdeg_map : (f.map ι).natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective, hf]
  constructor
  · intro hred
    by_cases hfirr : Irreducible f
    · right
      let _ : Fact (Irreducible f) := ⟨hfirr⟩
      -- f.map ι has degree 3 and is reducible, hence has a root α ∈ K!
      have hnot_unit : ¬ IsUnit (f.map ι) := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      have hne0 : f.map ι ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_map; omega
      rw [irreducible_iff] at hred
      push Not at hred
      obtain ⟨p, q, hpq, hp_nu, hq_nu⟩ := hred hnot_unit
      change f.map ι = p * q at hpq
      have hp0 : p ≠ 0 := fun h => hne0 (by rw [hpq, h, zero_mul])
      have hq0 : q ≠ 0 := fun h => hne0 (by rw [hpq, h, mul_zero])
      have hp_deg : 0 < p.natDegree :=
        Nat.pos_of_ne_zero fun h => hp_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [Polynomial.degree_eq_natDegree hp0, h]; rfl))
      have hq_deg : 0 < q.natDegree :=
        Nat.pos_of_ne_zero fun h => hq_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
          rw [Polynomial.degree_eq_natDegree hq0, h]; rfl))
      have hsum_deg : p.natDegree + q.natDegree = 3 := by
        rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg_map]
      have hlin : ∃ r : K[X], r.natDegree = 1 ∧ r ∣ f.map ι := by
        rcases (show p.natDegree = 1 ∨ q.natDegree = 1 by omega) with h1 | h1
        · exact ⟨p, h1, ⟨q, hpq⟩⟩
        · exact ⟨q, h1, ⟨p, by rw [hpq, mul_comm]⟩⟩
      obtain ⟨r, hr_deg, s, hs⟩ := hlin
      -- Linear polynomial r = C (r.coeff 1) * X + C (r.coeff 0) has root -(r.coeff 0) / (r.coeff 1)
      have hr1 : r.coeff 1 ≠ 0 := by
        rw [← hr_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; rw [h] at hr_deg; simp at hr_deg)
      let α : K := -(r.coeff 0) / r.coeff 1
      have hr_eval : r.eval α = 0 := by
        have hr_eq : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) :=
          Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (le_of_eq hr_deg))
        rw [hr_eq]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, α]
        rw [mul_div_cancel₀ _ hr1]
        ring
      have hf_eval : Polynomial.aeval α f = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hs, Polynomial.eval_mul, hr_eval, zero_mul]
      let φ : AdjoinRoot f →ₐ[ℚ] K := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) α hf_eval
      have hφ_inj : Function.Injective φ := φ.toRingHom.injective
      have hfin_f : Module.finrank ℚ (AdjoinRoot f) = 3 := by
        change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {f}) = 3
        rw [finrank_quotient_span_eq_natDegree, hf]
      have hfin_g : Module.finrank ℚ K = 3 := by
        change Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {g}) = 3
        rw [finrank_quotient_span_eq_natDegree, hg]
      have hφ_surj : Function.Surjective φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
          (hfin_f.trans hfin_g.symm)).mp hφ_inj
      exact ⟨AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩
    · exact Or.inl hfirr
  · rintro (hfred | he)
    · intro hirr_map
      apply hfred
      have hf_nu : ¬ IsUnit f := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      refine ⟨hf_nu, fun a b hab => ?_⟩
      have hmap_eq : f.map ι = a.map ι * b.map ι := by rw [hab, Polynomial.map_mul]
      rcases hirr_map.isUnit_or_isUnit hmap_eq with ha | hb
      · left
        have ha0 : (a.map ι).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit ha
        rw [Polynomial.natDegree_map_eq_of_injective ι.injective] at ha0
        have ha_ne : a ≠ 0 := fun h => by
          rw [h, zero_mul] at hab; rw [hab, Polynomial.natDegree_zero] at hf; omega
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree ha_ne, ha0]; rfl)
      · right
        have hb0 : (b.map ι).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hb
        rw [Polynomial.natDegree_map_eq_of_injective ι.injective] at hb0
        have hb_ne : b ≠ 0 := fun h => by
          rw [h, mul_zero] at hab; rw [hab, Polynomial.natDegree_zero] at hf; omega
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hb_ne, hb0]; rfl)
    · intro hirr_map
      obtain ⟨e⟩ := he
      let α : K := e (AdjoinRoot.root f)
      have hroot : (f.map ι).IsRoot α := by
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
        have h1 : Polynomial.aeval (AdjoinRoot.root f) f = 0 := by
          rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
        change Polynomial.aeval (e.toAlgHom (AdjoinRoot.root f)) f = 0
        rw [Polynomial.aeval_algHom_apply, h1, map_zero]
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      rcases hirr_map.isUnit_or_isUnit hq with h1 | h2
      · have := Polynomial.natDegree_eq_zero_of_isUnit h1
        simp at this
      · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h2
        have hq_ne : q ≠ 0 := h2.ne_zero
        have hdeg := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hq_ne,
          Polynomial.natDegree_X_sub_C, hq0, hdeg_map] at hdeg
        omega

end OMA.P_mo_392320

theorem OMA.solution : type_of% @OMA.S_mo_392320.main :=
  OMA.P_mo_392320.solution
