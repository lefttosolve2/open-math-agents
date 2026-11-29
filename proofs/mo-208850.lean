import OMAStatements.S_mo_208850

/-!
# Proof of MO 208850

Proves `OMA.S_mo_208850.main`: for `a > 0` in `ℚ`, `X^n - a` irreducible, and `x > 0` in `ℝ`
with `x^n = a`, any intermediate field `E` of `K = ℚ(x)` over `ℚ` equals `ℚ(x^r)` where
`r = [K : E]` and `d = [E : ℚ]` satisfy `d * r = n`. Taking `u = N_{K/E}(x)` gives
`u^n = a^r = x^(rn)`, whence `|u| = x^r` in `ℝ`, so `x^r = ±u ∈ E` and `[K : ℚ(x^r)] ≤ r = [K : E]`.
-/

open Polynomial IntermediateField Module

theorem OMA.solution : type_of% @OMA.S_mo_208850.main := by
  intro a n ha hn hirr x hx hxn E
  let K := ℚ⟮x⟯
  let z : K := AdjoinSimple.gen ℚ x
  have hev : aeval x ((X : ℚ[X]) ^ n - C a) = 0 := by
    simp [hxn]
  have hmon : ((X : ℚ[X]) ^ n - C a).Monic :=
    Polynomial.monic_X_pow_sub_C a hn.ne'
  have hint : IsIntegral ℚ x := ⟨(X : ℚ[X]) ^ n - C a, hmon, hev⟩
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional hint
  have hnK : finrank ℚ K = n := by
    rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible_of_monic hirr hev hmon,
      natDegree_X_pow_sub_C]
  let r : ℕ := finrank E K
  let d : ℕ := finrank ℚ E
  have hdr : d * r = n := (finrank_mul_finrank ℚ E K).trans hnK
  have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hdr.symm ▸ hn)
  have hz_pow : z ^ n = (a : K) := Subtype.ext (by simpa [z] using hxn)
  let u : E := Algebra.norm E z
  have hu : u ^ n = (a : E) ^ r := by
    calc u ^ n = Algebra.norm E (z ^ n) := (map_pow (Algebra.norm E) z n).symm
      _ = Algebra.norm E (algebraMap E K (a : E)) := by
          apply congrArg (Algebra.norm E)
          simpa only [map_ratCast] using hz_pow
      _ = (a : E) ^ r := Algebra.norm_algebraMap (a : E)
  have hreal : ((u : K) : ℝ) ^ n = (a : ℝ) ^ r := by
    exact_mod_cast congrArg (fun b : E => ((b : K) : ℝ)) hu
  have hmag : |((u : K) : ℝ)| = x ^ r := by
    apply (pow_left_inj₀ (abs_nonneg _) (pow_nonneg hx.le _) hn.ne').mp
    rw [← abs_pow, hreal, ← hxn, abs_of_nonneg (by positivity), ← pow_mul, ← pow_mul,
      Nat.mul_comm]
  have hmem : z ^ r ∈ E := by
    rcases abs_choice ((u : K) : ℝ) with hpos | hneg
    · have heq : z ^ r = (u : K) := Subtype.ext (by simpa [z] using (hmag.symm.trans hpos))
      exact heq ▸ u.property
    · have heq : z ^ r = -(u : K) := Subtype.ext (by simpa [z] using (hmag.symm.trans hneg))
      exact heq ▸ E.neg_mem u.property
  refine ⟨d, ⟨r, hdr.symm⟩, z ^ r, pow_pos hx r, ?_, ?_⟩
  · rw [← pow_mul, Nat.mul_comm, hdr, hz_pow]
  · let F := ℚ⟮z ^ r⟯
    have hFE : F ≤ E := adjoin_simple_le_iff.mpr hmem
    refine (eq_of_le_of_finrank_le' hFE ?_).symm
    have hgen : ℚ⟮z⟯ = ⊤ :=
      top_le_iff.mp ((adjoin.powerBasis hint).adjoin_gen_eq_top.symm.trans_le <|
        IntermediateField.algebra_adjoin_le_adjoin ℚ {z})
    have hgenF : F⟮z⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top ℚ hgen
    have hintFz : IsIntegral F z := IsIntegral.of_finite F z
    have hdeg_le : (minpoly F z).natDegree ≤ r := by
      let yF : F := ⟨z ^ r, mem_adjoin_simple_self ℚ (z ^ r)⟩
      let g : F[X] := X ^ r - C yF
      have hg_mon : g.Monic := Polynomial.monic_X_pow_sub_C yF hr_pos.ne'
      have hg_ev : aeval z g = 0 := by
        simp [g, yF, sub_self]
      have hdvd : minpoly F z ∣ g := minpoly.dvd F z hg_ev
      calc (minpoly F z).natDegree ≤ g.natDegree :=
            Polynomial.natDegree_le_of_dvd hdvd hg_mon.ne_zero
        _ = r := natDegree_X_pow_sub_C
    have hrank_F : finrank F F⟮z⟯ = finrank F K := by
      rw [hgenF, IntermediateField.finrank_top']
    rw [← hrank_F, adjoin.finrank hintFz]
    exact hdeg_le
