import OMAStatements.S_mo_383048

/-!
# Proof of MathOverflow 383048 (Non-existence of a global completion ring over ℤ)

Suppose a commutative ring `S` satisfies `GlobalCompletion S`, so that for every prime `p`,
localizing `S` at the integers not divisible by `p` yields a ring isomorphic to `ℤ_[p]`.
Using `p = 3`, we obtain a ring homomorphism `S →+* ℤ_[3] →+* ℚ_[3]` sending every nonzero integer
to a nonzero element (hence a unit) in `ℚ_[3]`. By the universal property of localization at
`denominators 5` (whose elements are integers invertible mod `5`, hence nonzero), this lifts to
a ring homomorphism `Φ : ℤ_[5] →+* ℚ_[3]`.

By Hensel's lemma over `ℤ_[5]`, `11` has a square root `z ∈ ℤ_[5]` (`1^2 - 11 = -10`, while
`2 * 1` satisfies `4/5 ≤ ‖(2 : ℤ_[5])‖`). Pushing `z` along `Φ` gives `w : ℚ_[3]` with
`w^2 = 11`. Taking `3`-adic norms shows `‖w‖ ≤ 1`, so `w ∈ ℤ_[3]`, and reducing modulo `3`
gives a square root of `11 ≡ 2` in `ZMod 3`, a contradiction.
-/

namespace OMA.P_mo_383048

open OMA.S_mo_383048
open scoped Polynomial

private lemma mem_denominators_ne_zero {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hn : n ∈ denominators p) : n ≠ 0 := by
  intro h0
  subst h0
  simp only [denominators, Submonoid.mem_comap, map_zero, IsUnit.mem_submonoid_iff] at hn
  exact not_isUnit_zero hn

private lemma exists_sq_eq_eleven_padicInt5 [Fact (Nat.Prime 5)] :
    ∃ z : ℤ_[5], z ^ 2 = (11 : ℤ_[5]) := by
  let F : ℤ_[5][X] := Polynomial.X ^ 2 - Polynomial.C (11 : ℤ_[5])
  have h5_norm : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by
    simpa using (PadicInt.norm_p (p := 5))
  have hF1 : Polynomial.aeval (1 : ℤ_[5]) F = -(5 : ℤ_[5]) * 2 := by
    simp [F]
    norm_num
  have hdF1 : Polynomial.aeval (1 : ℤ_[5]) (Polynomial.derivative F) = (2 : ℤ_[5]) := by
    simp [F]
    norm_num
  have hnorm_F : ‖Polynomial.aeval (1 : ℤ_[5]) F‖ ≤ (5 : ℝ)⁻¹ := by
    rw [hF1, norm_mul, norm_neg, h5_norm]
    have h2 : ‖(2 : ℤ_[5])‖ ≤ 1 := PadicInt.norm_le_one _
    have h5pos : (0 : ℝ) ≤ (5 : ℝ)⁻¹ := by positivity
    nlinarith
  have hnorm_dF : (4 : ℝ) / 5 ≤ ‖Polynomial.aeval (1 : ℤ_[5]) (Polynomial.derivative F)‖ := by
    rw [hdF1]
    have h16 : (1 : ℤ_[5]) + (5 : ℤ_[5]) = (2 : ℤ_[5]) * (3 : ℤ_[5]) := by norm_num
    have hsub : (1 : ℝ) - ‖(5 : ℤ_[5])‖ ≤ ‖(1 : ℤ_[5]) + (5 : ℤ_[5])‖ := by
      have htri := norm_sub_le ((1 : ℤ_[5]) + 5) (5 : ℤ_[5])
      have h1 : ‖(1 : ℤ_[5])‖ = 1 := by simp
      have hcancel : (1 : ℤ_[5]) + 5 - 5 = 1 := by ring
      rw [hcancel, h1] at htri
      linarith
    have hmul : ‖(1 : ℤ_[5]) + (5 : ℤ_[5])‖ ≤ ‖(2 : ℤ_[5])‖ := by
      rw [h16, norm_mul]
      have h3 : ‖(3 : ℤ_[5])‖ ≤ 1 := PadicInt.norm_le_one _
      have h2nn : 0 ≤ ‖(2 : ℤ_[5])‖ := norm_nonneg _
      nlinarith
    have h45 : (4 : ℝ) / 5 = 1 - ‖(5 : ℤ_[5])‖ := by
      rw [h5_norm]
      norm_num
    calc
      (4 : ℝ) / 5 = 1 - ‖(5 : ℤ_[5])‖ := h45
      _ ≤ ‖(1 : ℤ_[5]) + 5‖ := hsub
      _ ≤ ‖(2 : ℤ_[5])‖ := hmul
  have hcond : ‖Polynomial.aeval (1 : ℤ_[5]) F‖ <
      ‖Polynomial.aeval (1 : ℤ_[5]) (Polynomial.derivative F)‖ ^ 2 := by
    have hsq : ((4 : ℝ) / 5) ^ 2 ≤ ‖Polynomial.aeval (1 : ℤ_[5]) (Polynomial.derivative F)‖ ^ 2 := by
      nlinarith
    have hnum : ((5 : ℕ) : ℝ)⁻¹ < ((4 : ℝ) / 5) ^ 2 := by norm_num
    calc
      ‖Polynomial.aeval (1 : ℤ_[5]) F‖ ≤ ((5 : ℕ) : ℝ)⁻¹ := hnorm_F
      _ < ((4 : ℝ) / 5) ^ 2 := hnum
      _ ≤ ‖Polynomial.aeval (1 : ℤ_[5]) (Polynomial.derivative F)‖ ^ 2 := hsq
  obtain ⟨z, hz, _⟩ := hensels_lemma (p := 5) hcond
  refine ⟨z, ?_⟩
  simp only [F, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, sub_eq_zero] at hz
  exact hz

private lemma zmod3_sq_ne_eleven : ¬ ∃ a : ZMod 3, a ^ 2 = (11 : ZMod 3) := by
  decide

private lemma not_exists_sq_eq_eleven_padic3 [Fact (Nat.Prime 3)] :
    ¬ ∃ w : ℚ_[3], w ^ 2 = (11 : ℚ_[3]) := by
  rintro ⟨w, hw⟩
  have h11 : ‖(11 : ℚ_[3])‖ ≤ 1 := by
    change ‖((11 : ℤ_[3]) : ℚ_[3])‖ ≤ 1
    exact PadicInt.norm_le_one _
  have hw_norm_sq : ‖w‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, hw]
    exact h11
  have hw_le : ‖w‖ ≤ 1 := by
    nlinarith [norm_nonneg w]
  let z : ℤ_[3] := ⟨w, hw_le⟩
  have hz : z ^ 2 = (11 : ℤ_[3]) := by
    apply PadicInt.ext
    have hcoe11 : ((11 : ℤ_[3]) : ℚ_[3]) = (11 : ℚ_[3]) := by norm_cast
    rw [PadicInt.coe_pow, hcoe11]
    exact hw
  have hmod := congrArg (PadicInt.toZMod) hz
  simp only [map_pow, map_ofNat] at hmod
  exact zmod3_sq_ne_eleven ⟨PadicInt.toZMod z, hmod⟩

private theorem no_global_completion :
    ¬ ∃ (S : Type) (_ : CommRing S) (_ : IsNoetherianRing S), GlobalCompletion S := by
  rintro ⟨S, _, _, hGC⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨e3⟩ := hGC 3
  obtain ⟨e5⟩ := hGC 5
  let g3 : S →+* ℚ_[3] :=
    (algebraMap ℤ_[3] ℚ_[3]).comp
      (e3.toRingHom.comp (algebraMap S (Localization ((denominators 3).map (Int.castRingHom S)))))
  have hg5 : ∀ y : (denominators 5).map (Int.castRingHom S), IsUnit (g3 y) := by
    rintro ⟨y, n, hn, rfl⟩
    have hn0 : n ≠ 0 := mem_denominators_ne_zero hn
    have hgn : g3 ((Int.castRingHom S) n) = (n : ℚ_[3]) := map_intCast g3 n
    rw [hgn]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hn0)
  let Φ5 : Localization ((denominators 5).map (Int.castRingHom S)) →+* ℚ_[3] :=
    IsLocalization.lift (S := Localization ((denominators 5).map (Int.castRingHom S))) hg5
  let Φ : ℤ_[5] →+* ℚ_[3] := Φ5.comp e5.symm.toRingHom
  obtain ⟨z, hz⟩ := exists_sq_eq_eleven_padicInt5
  apply not_exists_sq_eq_eleven_padic3
  refine ⟨Φ z, ?_⟩
  rw [← map_pow, hz]
  simpa using (map_ofNat Φ 11)

end OMA.P_mo_383048

theorem OMA.solution : type_of% @OMA.S_mo_383048.main :=
  OMA.P_mo_383048.no_global_completion
