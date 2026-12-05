import OMAStatements.S_mo_468368
open OMA.S_mo_468368
namespace OMAAux_S_mo_468368
open Filter Topology
theorem main_aux :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →L[ℂ] H),
      0 < ‖A‖ - (spectralRadius ℂ A).toReal ↔
        ∃ n : ℕ, 0 < n ∧ ‖A ^ n‖ < ‖A‖ ^ n  := by
  intro H _ _ _ A
  rcases subsingleton_or_nontrivial H with hH | hH
  · have h0 : ‖A‖ = 0 := by rw [Subsingleton.elim A 0, norm_zero]
    constructor
    · intro h
      have := ENNReal.toReal_nonneg (a := spectralRadius ℂ A)
      linarith
    · rintro ⟨n, hn, h⟩
      rw [h0, zero_pow hn.ne'] at h
      exact absurd h (not_lt.2 (norm_nonneg _))
  have hle : spectralRadius ℂ A ≤ ENNReal.ofReal ‖A‖ := by
    rw [ofReal_norm_eq_enorm]
    exact spectrum.spectralRadius_le_nnnorm A
  have hfin : spectralRadius ℂ A ≠ ⊤ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hroot : ∀ n : ℕ, 0 < n → (‖A ^ n‖ ^ (1 / n : ℝ) < ‖A‖ ↔ ‖A ^ n‖ < ‖A‖ ^ n) := by
    intro n hn
    have hn0 : n ≠ 0 := hn.ne'
    have e : (‖A ^ n‖ ^ (1 / n : ℝ)) ^ n = ‖A ^ n‖ := by
      rw [one_div]
      exact Real.rpow_inv_natCast_pow (norm_nonneg _) hn0
    rw [← pow_lt_pow_iff_left₀ (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg A) hn0, e]
  rw [sub_pos]
  constructor
  · intro h
    have hlt : spectralRadius ℂ A < ENNReal.ofReal ‖A‖ := (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 h
    have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
    obtain ⟨n, hn1, hn2⟩ := ((ht.eventually (eventually_lt_nhds hlt)).and (eventually_gt_atTop 0)).exists
    exact ⟨n, hn2, (hroot n hn2).1 (ENNReal.ofReal_lt_ofReal_iff'.1 hn1).1⟩
  · rintro ⟨n, hn, h⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A m
    rw [nnnorm_one, ENNReal.coe_one, ENNReal.one_rpow, mul_one, ← enorm_eq_nnnorm,
      ← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)] at h1
    have h2 := (hroot (m + 1) hn).2 h
    push_cast at h2
    have h3 := h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff'.2
      ⟨h2, lt_of_le_of_lt (Real.rpow_nonneg (norm_nonneg _) _) h2⟩))
    exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 h3
end OMAAux_S_mo_468368

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by exact @OMAAux_S_mo_468368.main_aux
