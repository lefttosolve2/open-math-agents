import OMAStatements.S_mo_468368

/-!
# Proof for MathOverflow 468368

In any complex Hilbert space `H`, `H →L[ℂ] H` is a unital complex Banach algebra.
If `Subsingleton H`, then `A = 0` so `‖A‖ = 0` and both sides fail.
Otherwise `Nontrivial (H →L[ℂ] H)`:
- If `0 < n` and `‖A ^ n‖ < ‖A‖ ^ n`, then every `z ∈ spectrum ℂ A` satisfies
  `‖z‖ ^ n = ‖z ^ n‖ ≤ ‖A ^ n‖ < ‖A‖ ^ n`, so `(spectralRadius ℂ A).toReal < ‖A‖`.
- Conversely, if `(spectralRadius ℂ A).toReal < ‖A‖`, then by Gelfand's spectral
  radius formula `‖A ^ n‖ ^ (1 / n) → (spectralRadius ℂ A).toReal < ‖A‖`, giving
  `n > 0` with `‖A ^ n‖ ^ (1 / n) < ‖A‖`, i.e., `‖A ^ n‖ < ‖A‖ ^ n`.
-/

namespace OMA.S_mo_468368_Proof

open scoped ENNReal

private lemma mem_spectrum_pow {A : Type*} [Ring A] [Algebra ℂ A] (a : A)
    {z : ℂ} (hz : z ∈ spectrum ℂ a) (n : ℕ) :
    z ^ n ∈ spectrum ℂ (a ^ n) := by
  intro hunit
  apply hz
  let s : A := ∑ i ∈ Finset.range n, algebraMap ℂ A (z ^ i) * a ^ (n - 1 - i)
  have hcomm : Commute (algebraMap ℂ A z) a := Algebra.commutes z a
  have hmul : (algebraMap ℂ A z - a) * s = algebraMap ℂ A (z ^ n) - a ^ n := by
    simpa [s, map_pow] using hcomm.mul_geom_sum₂ n
  have hcomm_s : Commute (algebraMap ℂ A z - a) s := by
    have ha : Commute a s := by
      refine Commute.sum_right _ _ _ fun k _ => ?_
      have hc1 : Commute a (algebraMap ℂ A (z ^ k)) := (Algebra.commutes _ a).symm
      exact hc1.mul_right (Commute.pow_self a (n - 1 - k)).symm
    have hzs : Commute (algebraMap ℂ A z) s := Algebra.commutes z s
    exact hzs.sub_left ha
  have hunit_mul : IsUnit ((algebraMap ℂ A z - a) * s) := by
    rw [hmul]
    exact hunit
  exact (hcomm_s.isUnit_mul_iff.mp hunit_mul).1

private lemma main_iff (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) :
    0 < ‖A‖ - (spectralRadius ℂ A).toReal ↔ ∃ n : ℕ, 0 < n ∧ ‖A ^ n‖ < ‖A‖ ^ n := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have hA : A = 0 := Subsingleton.elim _ _
    subst hA
    constructor
    · intro h
      have h0 : 0 ≤ (spectralRadius ℂ (0 : H →L[ℂ] H)).toReal := ENNReal.toReal_nonneg
      simp at h
    · rintro ⟨n, hn, hlt⟩
      simp [hn.ne'] at hlt
  · have : Nontrivial (H →L[ℂ] H) := by
      refine ⟨⟨1, 0, fun h => ?_⟩⟩
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      exact hx (by simpa using DFunLike.congr_fun h x)
    constructor
    · intro hgap
      have hr_lt : (spectralRadius ℂ A).toReal < ‖A‖ := by linarith
      have htend := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A
      have htop : spectralRadius ℂ A ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm A)
      have ht := (ENNReal.tendsto_toReal htop).comp htend
      have hreal : Filter.Tendsto (fun n : ℕ => (‖A ^ n‖ : ℝ) ^ (1 / (n : ℝ))) Filter.atTop
          (nhds (spectralRadius ℂ A).toReal) := by
        refine ht.congr (fun n => ?_)
        rw [Function.comp_apply, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, coe_nnnorm]
      have hlt_ev := hreal.eventually (Iio_mem_nhds hr_lt)
      obtain ⟨n, hnlt, hn1⟩ := (hlt_ev.and (Filter.eventually_ge_atTop 1)).exists
      refine ⟨n, hn1, ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hpow_lt := Real.rpow_lt_rpow (by positivity) hnlt hn_pos
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow_lt
      exact hpow_lt
    · rintro ⟨n, hn, hlt⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hAnorm_pos : 0 < ‖A‖ := by
        by_contra! hle
        have h0 : ‖A‖ = 0 := le_antisymm hle (norm_nonneg _)
        rw [h0, zero_pow hn.ne'] at hlt
        linarith [norm_nonneg (A ^ n)]
      have hle_spec : ∀ z ∈ spectrum ℂ A,
          (‖z‖₊ : ENNReal) ≤ ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) := by
        intro z hz
        have hzn : z ^ n ∈ spectrum ℂ (A ^ n) := mem_spectrum_pow A hz n
        have hnorm : ‖z ^ n‖ ≤ ‖A ^ n‖ := spectrum.norm_le_norm_of_mem hzn
        rw [norm_pow] at hnorm
        have hle_rpow : ‖z‖ ≤ ‖A ^ n‖ ^ (1 / (n : ℝ)) := by
          calc ‖z‖ = (‖z‖ ^ n) ^ (1 / (n : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
                  mul_one_div_cancel hn_pos.ne', Real.rpow_one]
            _ ≤ ‖A ^ n‖ ^ (1 / (n : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hnorm (by positivity)
        have h := ENNReal.ofReal_le_ofReal hle_rpow
        rwa [← coe_nnnorm z, ENNReal.ofReal_coe_nnreal] at h
      have hsr_le : spectralRadius ℂ A ≤ ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) := by
        unfold spectralRadius
        exact iSup₂_le hle_spec
      have htoReal_le : (spectralRadius ℂ A).toReal ≤ ‖A ^ n‖ ^ (1 / (n : ℝ)) := by
        calc (spectralRadius ℂ A).toReal
            ≤ (ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ)))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hsr_le
          _ = ‖A ^ n‖ ^ (1 / (n : ℝ)) := ENNReal.toReal_ofReal (by positivity)
      have hlt_rpow : ‖A ^ n‖ ^ (1 / (n : ℝ)) < ‖A‖ := by
        calc ‖A ^ n‖ ^ (1 / (n : ℝ))
            < (‖A‖ ^ n) ^ (1 / (n : ℝ)) :=
              Real.rpow_lt_rpow (norm_nonneg _) hlt (one_div_pos.mpr hn_pos)
          _ = ‖A‖ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hAnorm_pos.le,
                mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      linarith

end OMA.S_mo_468368_Proof

theorem OMA.solution : type_of% @OMA.S_mo_468368.main :=
  OMA.S_mo_468368_Proof.main_iff
