import OMAStatements.S_mo_177761

namespace OMA.P_mo_177761

open OMA.S_mo_177761 Polynomial

theorem solution : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (f : K[X]),
  (∃ a : K, f.eval a=0) ↔ 0 < (gcd f (X^(Fintype.card K)-X)).natDegree := by
  intro K _ _ _ f
  let P : K[X] := X ^ (Fintype.card K) - X
  have hP_eval : ∀ a : K, P.eval a = 0 := fun a => by
    simp only [P, eval_sub, eval_pow, eval_X]
    exact sub_eq_zero.mpr (FiniteField.pow_card a)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcard : 1 < Fintype.card K := Fintype.one_lt_card
    have hc := congr_arg (fun q : K[X] => q.coeff 1) h0
    simp only [P, coeff_sub, coeff_X_pow, coeff_X, coeff_zero] at hc
    rw [if_neg (by omega)] at hc
    norm_num at hc
  have hP_splits : P = ∏ a : K, (X - C a) := by
    have hprod_dvd : (∏ a : K, (X - C a)) ∣ P := by
      refine Finset.prod_dvd_of_coprime ?_ fun a _ => dvd_iff_isRoot.mpr (hP_eval a)
      intro a _ b _ hab
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
    have hmonic_P : P.Monic := by
      have hcard : 1 < Fintype.card K := Fintype.one_lt_card
      exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hcard)
    have hmonic_prod : (∏ a : K, (X - C a)).Monic :=
      monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
    -- Simpler: use degree comparison via eq_of_monic_of_dvd_of_natDegree_le
    obtain ⟨q, hq⟩ := hprod_dvd
    have hq0 : q ≠ 0 := fun h => hP_ne (by rw [hq, h, mul_zero])
    have hdeg_prod : (∏ a : K, (X - C a)).natDegree = Fintype.card K := by
      rw [natDegree_prod _ _ fun a _ => X_sub_C_ne_zero a]
      simp
    have hdeg_P' : P.natDegree ≤ Fintype.card K := by
      have := Fintype.one_lt_card (α := K)
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) (by rw [natDegree_X]; omega))
    have hq_deg : q.natDegree = 0 := by
      have := congr_arg natDegree hq
      rw [natDegree_mul hmonic_prod.ne_zero hq0, hdeg_prod] at this
      omega
    have hq_monic : q.Monic := by
      have hlc := congr_arg leadingCoeff hq
      rw [leadingCoeff_mul, hmonic_P.leadingCoeff, hmonic_prod.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq1, mul_one]
  constructor
  · rintro ⟨a, ha⟩
    have hdvd : X - C a ∣ gcd f P :=
      dvd_gcd (dvd_iff_isRoot.mpr ha) (dvd_iff_isRoot.mpr (hP_eval a))
    have hne : gcd f P ≠ 0 := fun h0 => hP_ne (by
      have := gcd_dvd_right f P
      rw [h0] at this; exact zero_dvd_iff.mp this)
    have hle := natDegree_le_of_dvd hdvd hne
    rw [natDegree_X_sub_C] at hle
    change 0 < (gcd f P).natDegree
    omega
  · intro hpos
    set g := gcd f P
    change 0 < g.natDegree at hpos
    have hg_ne : g ≠ 0 := by
      intro h0
      have : g.natDegree = 0 := by rw [h0, natDegree_zero]
      omega
    have hg_not_unit : ¬ IsUnit g := fun hu => by
      have h0 : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_ne
    have hp_dvd_P : p ∣ ∏ a : K, (X - C a) := by
      rw [← hP_splits]
      exact hp_dvd.trans (gcd_dvd_right f P)
    obtain ⟨a, _, ha_dvd⟩ := hp_irr.prime.dvd_finsetProd_iff _ |>.mp hp_dvd_P
    have hX_irr : Irreducible (X - C a) := irreducible_X_sub_C a
    have hassoc : Associated p (X - C a) := hp_irr.associated_of_dvd hX_irr ha_dvd
    have ha_dvd_f : X - C a ∣ f := (hassoc.symm.dvd.trans hp_dvd).trans (gcd_dvd_left f P)
    exact ⟨a, dvd_iff_isRoot.mp ha_dvd_f⟩

end OMA.P_mo_177761

theorem OMA.solution : type_of% @OMA.S_mo_177761.main := OMA.P_mo_177761.solution
