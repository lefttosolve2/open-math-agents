import OMAReductions.R_Erdos364_erdos_364_variants_strong_R3_H1_R1

-- Credit: @longvvy

/-! An elementary algebraic separation estimate for `s^3 * v^2` from squares. -/

theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R3_H1_R1.H1 := by
  intro s v q d r hv hd hr hne hsmall
  let T : ℤ := (d : ℤ) ^ 2 * (s : ℤ)
  let δ : ℤ := T - (r : ℤ) ^ 2
  have hdist_pos : 1 ≤ Nat.dist (d ^ 2 * s) (r ^ 2) := by
    dsimp [Nat.dist]
    omega
  have hdist_sq : ((Nat.dist (d ^ 2 * s) (r ^ 2) : ℤ) ^ 2) = δ ^ 2 := by
    rcases le_total (d ^ 2 * s) (r ^ 2) with h | h
    · have hd1 : Nat.dist (d ^ 2 * s) (r ^ 2) = r ^ 2 - d ^ 2 * s := by
        dsimp [Nat.dist]; omega
      rw [hd1, Int.ofNat_sub h]
      dsimp [δ, T]
      ring
    · have hd1 : Nat.dist (d ^ 2 * s) (r ^ 2) = d ^ 2 * s - r ^ 2 := by
        dsimp [Nat.dist]; omega
      have hcast : ((d ^ 2 * s : ℕ) : ℤ) - ((r ^ 2 : ℕ) : ℤ) = δ := rfl
      rw [hd1, Int.ofNat_sub h, hcast]
  have hr_ge : 4 * (v : ℤ) ≤ (r : ℤ) := by
    have h1 : 4 * v ≤ r := by
      have hsq : 1 ≤ (Nat.dist (d ^ 2 * s) (r ^ 2)) ^ 2 := Nat.one_le_pow 2 _ hdist_pos
      nlinarith
    exact_mod_cast h1
  have hsmallZ : 4 * (v : ℤ) * δ ^ 2 ≤ (r : ℤ) := by
    rw [← hdist_sq]
    exact_mod_cast hsmall
  have hT_nonneg : 0 ≤ T := by positivity
  have hr2_le : (r : ℤ) ^ 2 ≤ 2 * T := by
    dsimp [T]
    exact_mod_cast hr
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply hne
    have h1 : (r : ℤ) ^ 2 = (d : ℤ) ^ 2 * (s : ℤ) := by
      dsimp [δ, T] at h0
      linarith
    exact_mod_cast h1
  have hδ_sq_ge : 1 ≤ δ ^ 2 := by
    have : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ_ne
    omega
  let A : ℤ := (v : ℤ) * (r : ℤ) * (3 * T - (r : ℤ) ^ 2)
  let B : ℤ := 2 * (d : ℤ) ^ 3 * (q : ℤ)
  have hAT : (v : ℤ) * (r : ℤ) * T ≤ A := by
    have h3 : T ≤ 3 * T - (r : ℤ) ^ 2 := by linarith
    have hvr : 0 ≤ (v : ℤ) * (r : ℤ) := by positivity
    dsimp [A]
    exact mul_le_mul_of_nonneg_left h3 hvr
  have hAT_lower : 4 * (v : ℤ) ^ 2 * T ≤ A := by
    have h1 : 4 * (v : ℤ) ^ 2 * T ≤ (v : ℤ) * (r : ℤ) * T := by
      have hvt : 0 ≤ (v : ℤ) * T := by positivity
      nlinarith
    exact h1.trans hAT
  have hA0 : 0 ≤ A := hAT_lower.trans' (by positivity)
  have hident : 4 * T ^ 3 * (v : ℤ) ^ 2 - B ^ 2 =
      (A ^ 2 - B ^ 2) + (v : ℤ) ^ 2 * δ ^ 2 * (4 * T - (r : ℤ) ^ 2) := by
    dsimp [A, B, δ]
    ring
  have hmainZ : 2 * (v : ℤ) ^ 2 * T ≤ |4 * T ^ 3 * (v : ℤ) ^ 2 - B ^ 2| := by
    rcases lt_trichotomy A B with hAB | hAB | hBA
    · have hBA1 : A + 1 ≤ B := by omega
      have hsq_diff : 2 * A + 1 ≤ B ^ 2 - A ^ 2 := by nlinarith
      have herr_le : (v : ℤ) ^ 2 * δ ^ 2 * (4 * T - (r : ℤ) ^ 2) ≤ A := by
        have h1 : (v : ℤ) ^ 2 * δ ^ 2 * (4 * T - (r : ℤ) ^ 2) ≤
            (v : ℤ) ^ 2 * δ ^ 2 * (4 * T) := by
          apply mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (r : ℤ)]) (by positivity)
        have h2 : (v : ℤ) ^ 2 * δ ^ 2 * (4 * T) =
            (v : ℤ) * (4 * (v : ℤ) * δ ^ 2) * T := by ring
        have h3 : (v : ℤ) * (4 * (v : ℤ) * δ ^ 2) * T ≤ (v : ℤ) * (r : ℤ) * T := by
          have hvt : 0 ≤ (v : ℤ) * T := by positivity
          nlinarith
        exact h1.trans (h2 ▸ h3.trans hAT)
      have hvt0 : 0 ≤ (v : ℤ) ^ 2 * T := by positivity
      have hneg : 2 * (v : ℤ) ^ 2 * T ≤ B ^ 2 - 4 * T ^ 3 * (v : ℤ) ^ 2 := by
        linarith only [hident, hsq_diff, herr_le, hAT_lower, hvt0]
      exact hneg.trans (le_trans (by linarith) (neg_le_abs _))
    · have hAB0 : A ^ 2 - B ^ 2 = 0 := by rw [hAB]; ring
      have h4T : 2 * T ≤ 4 * T - (r : ℤ) ^ 2 := by linarith
      have hpos : 2 * (v : ℤ) ^ 2 * T ≤ (v : ℤ) ^ 2 * δ ^ 2 * (4 * T - (r : ℤ) ^ 2) := by
        have h1 : 2 * (v : ℤ) ^ 2 * T ≤ (v : ℤ) ^ 2 * 1 * (4 * T - (r : ℤ) ^ 2) := by nlinarith
        have h2 : (v : ℤ) ^ 2 * 1 * (4 * T - (r : ℤ) ^ 2) ≤
            (v : ℤ) ^ 2 * δ ^ 2 * (4 * T - (r : ℤ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_left hδ_sq_ge (by positivity)
        exact h1.trans h2
      have hpos' : 2 * (v : ℤ) ^ 2 * T ≤ 4 * T ^ 3 * (v : ℤ) ^ 2 - B ^ 2 := by linarith
      exact hpos'.trans (le_abs_self _)
    · have hB0 : 0 ≤ B := by positivity
      have hsq_diff : A ≤ A ^ 2 - B ^ 2 := by nlinarith
      have herr_nonneg : 0 ≤ (v : ℤ) ^ 2 * δ ^ 2 * (4 * T - (r : ℤ) ^ 2) := by
        apply mul_nonneg (by positivity) (by linarith)
      have hvt0 : 0 ≤ (v : ℤ) ^ 2 * T := by positivity
      have hpos' : 2 * (v : ℤ) ^ 2 * T ≤ 4 * T ^ 3 * (v : ℤ) ^ 2 - B ^ 2 := by
        linarith only [hident, hsq_diff, herr_nonneg, hAT_lower, hvt0]
      exact hpos'.trans (le_abs_self _)
  have hdist_q : |(s : ℤ) ^ 3 * (v : ℤ) ^ 2 - (q : ℤ) ^ 2| =
      (Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) : ℤ) := by
    rcases le_total (s ^ 3 * v ^ 2) (q ^ 2) with h | h
    · have hd1 : Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) = q ^ 2 - s ^ 3 * v ^ 2 := by
        dsimp [Nat.dist]; omega
      have hleZ : (s : ℤ) ^ 3 * (v : ℤ) ^ 2 - (q : ℤ) ^ 2 ≤ 0 := by
        have : (s : ℤ) ^ 3 * (v : ℤ) ^ 2 ≤ (q : ℤ) ^ 2 := by exact_mod_cast h
        linarith
      rw [hd1, Int.ofNat_sub h, abs_of_nonpos hleZ]
      push_cast
      ring
    · have hd1 : Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) = s ^ 3 * v ^ 2 - q ^ 2 := by
        dsimp [Nat.dist]; omega
      have hgeZ : 0 ≤ (s : ℤ) ^ 3 * (v : ℤ) ^ 2 - (q : ℤ) ^ 2 := by
        have : (q : ℤ) ^ 2 ≤ (s : ℤ) ^ 3 * (v : ℤ) ^ 2 := by exact_mod_cast h
        linarith
      rw [hd1, Int.ofNat_sub h, abs_of_nonneg hgeZ]
      push_cast
      ring
  have hscale : |4 * T ^ 3 * (v : ℤ) ^ 2 - B ^ 2| =
      (4 * (d : ℤ) ^ 6) * |(s : ℤ) ^ 3 * (v : ℤ) ^ 2 - (q : ℤ) ^ 2| := by
    have h4d : (0 : ℤ) ≤ 4 * (d : ℤ) ^ 6 := by positivity
    rw [← abs_of_nonneg h4d, ← abs_mul]
    congr 1
    dsimp [T, B]
    ring
  rw [hscale, hdist_q] at hmainZ
  have hfinalZ : (v : ℤ) ^ 2 * (s : ℤ) ≤
      2 * (d : ℤ) ^ 4 * (Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) : ℤ) := by
    have hd2 : 0 < 2 * (d : ℤ) ^ 2 := by positivity
    apply le_of_mul_le_mul_left _ hd2
    have h1 : 2 * (d : ℤ) ^ 2 * ((v : ℤ) ^ 2 * (s : ℤ)) = 2 * (v : ℤ) ^ 2 * T := by
      dsimp [T]; ring
    have h2 : 2 * (d : ℤ) ^ 2 * (2 * (d : ℤ) ^ 4 * (Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) : ℤ)) =
        4 * (d : ℤ) ^ 6 * (Nat.dist (s ^ 3 * v ^ 2) (q ^ 2) : ℤ) := by ring
    linarith
  exact_mod_cast hfinalZ
