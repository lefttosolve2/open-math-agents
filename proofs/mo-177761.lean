import OMAStatements.S_mo_177761
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hdeg_big : (X ^ Fintype.card K - X : K[X]).natDegree = Fintype.card K := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp; omega
  have hpoly_ne : (X ^ Fintype.card K - X : K[X]) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg_big; omega
  constructor
  · rintro ⟨a, ha⟩
    have hd1 : X - C a ∣ f := dvd_iff_isRoot.mpr ha
    have hd2 : X - C a ∣ X ^ Fintype.card K - X := by
      rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]
    have hdg : X - C a ∣ gcd f (X ^ Fintype.card K - X) := dvd_gcd hd1 hd2
    have hgne : gcd f (X ^ Fintype.card K - X) ≠ 0 := by
      intro hg0
      exact hpoly_ne (zero_dvd_iff.mp (hg0 ▸ gcd_dvd_right _ _))
    have hle := natDegree_le_of_dvd hdg hgne
    rw [natDegree_X_sub_C] at hle
    omega
  · intro hpos
    set g := gcd f (X ^ Fintype.card K - X)
    have hnotu : ¬ IsUnit g := fun hu => by
      have := natDegree_eq_zero_of_isUnit hu
      omega
    have hgne : g ≠ 0 := by
      intro hg0; rw [hg0, natDegree_zero] at hpos; omega
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hgne
    have hfac : (X ^ Fintype.card K - X : K[X]) = ∏ a : K, (X - C a) := by
      have hdvd_prod : (∏ a : K, (X - C a)) ∣ (X ^ Fintype.card K - X) := by
        refine Finset.prod_dvd_of_coprime ?_ (fun a _ => ?_)
        · intro a _ b _ hab
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
        · rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]
      have hmon1 : (X ^ Fintype.card K - X : K[X]).Monic :=
        (monic_X_pow (Fintype.card K)).sub_of_left (by simp; omega)
      have hmon2 : (∏ a : K, (X - C a) : K[X]).Monic :=
        monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
      have hdeg2 : (∏ a : K, (X - C a) : K[X]).natDegree = Fintype.card K := by
        rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
        simp [natDegree_X_sub_C]
      exact eq_of_monic_of_dvd_of_natDegree_le hmon2 hmon1 hdvd_prod (by omega)
    have hp_prod : p ∣ ∏ a : K, (X - C a) := by
      rw [← hfac]
      exact hp_dvd.trans (gcd_dvd_right _ _)
    obtain ⟨a, _, hp_a⟩ := (hp_irr.prime.dvd_finsetProd_iff _).mp hp_prod
    have hdeg_p : 0 < p.natDegree := by
      by_contra h0
      have hdeg0 : p.natDegree = 0 := by omega
      have hpne : p ≠ 0 := hp_irr.ne_zero
      have hC := eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : p.coeff 0 ≠ 0 := by intro hc; rw [hC, hc, map_zero] at hpne; exact hpne rfl
      exact hp_irr.not_isUnit (by rw [hC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    have hdeg_le := natDegree_le_of_dvd hp_a (X_sub_C_ne_zero a)
    rw [natDegree_X_sub_C] at hdeg_le
    have hxa_dvd : X - C a ∣ p := by
      obtain ⟨u, hu⟩ := hp_a
      have hu_ne : u ≠ 0 := by intro hu0; rw [hu0, mul_zero] at hu; exact X_sub_C_ne_zero a hu
      have hu_deg : u.natDegree = 0 := by
        have h1 : (X - C a).natDegree = p.natDegree + u.natDegree := by
          rw [hu, natDegree_mul hp_irr.ne_zero hu_ne]
        rw [natDegree_X_sub_C] at h1
        omega
      have hu_unit : IsUnit u := by
        rw [eq_C_of_natDegree_eq_zero hu_deg]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 => hu_ne (by rw [eq_C_of_natDegree_eq_zero hu_deg, h0, map_zero]))
      obtain ⟨v, hv⟩ := hu_unit
      exact ⟨(v⁻¹ : K[X]ˣ), by rw [hu, mul_assoc, ← hv, Units.mul_inv, mul_one]⟩
    have hf_dvd : X - C a ∣ f := hxa_dvd.trans (hp_dvd.trans (gcd_dvd_left _ _))
    exact ⟨a, dvd_iff_isRoot.mp hf_dvd⟩
