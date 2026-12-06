import OMAStatements.S_mo_177761
import Mathlib

/-!
# Proof of MO 177761: Finite-field roots and the gcd test

Over a finite field `K` of size `q = Fintype.card K`, `g = X ^ q - X` equals
`∏ a : K, (X - C a)` (by `FiniteField.pow_card` and degree comparison).
- If `f.eval a = 0`, then `X - C a ∣ gcd f g`, forcing `0 < (gcd f g).natDegree`.
- If `0 < (gcd f g).natDegree`, an irreducible factor `p` of `gcd f g` divides
  `∏ a : K, (X - C a)`, hence divides `X - C a` for some `a : K`, giving `f.eval a = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  let q : ℕ := Fintype.card K
  let g : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hq : 1 < q := Fintype.one_lt_card
  have hg_monic : g.Monic := Polynomial.monic_X_pow_sub (by simp [hq])
  have hg0 : g ≠ 0 := hg_monic.ne_zero
  have hg_deg : g.natDegree = q := by
    dsimp [g]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp [hq]
  have hroots : ∀ a : K, Polynomial.IsRoot g a := by
    intro a
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      FiniteField.pow_card, sub_self]
  constructor
  · rintro ⟨a, ha⟩
    have hdvd_f : Polynomial.X - Polynomial.C a ∣ f := Polynomial.dvd_iff_isRoot.mpr ha
    have hdvd_g : Polynomial.X - Polynomial.C a ∣ g := Polynomial.dvd_iff_isRoot.mpr (hroots a)
    have hdvd_gcd : Polynomial.X - Polynomial.C a ∣ gcd f g :=
      dvd_gcd hdvd_f hdvd_g
    have hgcd0 : gcd f g ≠ 0 := fun h0 => hg0 (by
      have := gcd_dvd_right f g
      rw [h0, zero_dvd_iff] at this
      exact this)
    have hle := Polynomial.natDegree_le_of_dvd hdvd_gcd hgcd0
    rw [Polynomial.natDegree_X_sub_C] at hle
    exact lt_of_lt_of_le one_pos hle
  · intro hdeg
    let Q : Polynomial K := ∏ a : K, (Polynomial.X - Polynomial.C a)
    have hQ_monic : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
    have hQ_deg : Q.natDegree = q := by
      dsimp [Q]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
      simp [q]
    have hQ_dvd : Q ∣ g := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro a _ b _ hab
        have hdiff : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
        refine ⟨Polynomial.C ((b - a)⁻¹), -Polynomial.C ((b - a)⁻¹), ?_⟩
        calc
          Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a) +
              (-Polynomial.C ((b - a)⁻¹)) * (Polynomial.X - Polynomial.C b) =
              Polynomial.C ((b - a)⁻¹ * (b - a)) := by
            rw [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hdiff, map_one]
      · intro a _
        exact Polynomial.dvd_iff_isRoot.mpr (hroots a)
    rcases hQ_dvd with ⟨R, hR⟩
    have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hg0)
    have hR_deg : R.natDegree = 0 := by
      have hsum := Polynomial.natDegree_mul hQ_monic.ne_zero hR0
      rw [← hR, hQ_deg, hg_deg] at hsum
      omega
    have hR_lc : R.leadingCoeff = 1 := by
      have hl := congrArg Polynomial.leadingCoeff hR
      rw [hg_monic, Polynomial.leadingCoeff_mul, hQ_monic, one_mul] at hl
      exact hl.symm
    have hR1 : R = 1 := by
      have hc0 : R.coeff 0 = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg, Polynomial.leadingCoeff_C] at hR_lc
        exact hR_lc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg, hc0, map_one]
    have hgQ : g = Q := by rw [hR, hR1, mul_one]
    have hnotUnit : ¬ IsUnit (gcd f g) := by
      intro hu
      have h0 : (gcd f g).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      dsimp [g, q] at h0
      omega
    have hgcd0 : gcd f g ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hdeg
      exact Nat.not_lt_zero 0 hdeg
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotUnit hgcd0
    have hp_dvd_Q : p ∣ ∏ a : K, (Polynomial.X - Polynomial.C a) :=
      hp_dvd.trans ((gcd_dvd_right f g).trans (dvd_of_eq hgQ))
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    obtain ⟨a, _, ha_dvd⟩ := (hp_prime.dvd_finsetProd_iff _).mp hp_dvd_Q
    have ha_irr : Irreducible (Polynomial.X - Polynomial.C a) :=
      Polynomial.irreducible_X_sub_C a
    have hxa_dvd_p : Polynomial.X - Polynomial.C a ∣ p :=
      (hp_irr.associated_of_dvd ha_irr ha_dvd).symm.dvd
    have hdvd_f : Polynomial.X - Polynomial.C a ∣ f :=
      hxa_dvd_p.trans (hp_dvd.trans (gcd_dvd_left f g))
    exact ⟨a, Polynomial.dvd_iff_isRoot.mp hdvd_f⟩
