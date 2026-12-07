import OMAStatements.S_mo_418037

open OMA.S_mo_418037

private lemma sobolev_gt_two {N : ℕ} (hN : 2 < N) : 2 < sobolevExponent N := by
  unfold sobolevExponent
  have hN' : (2 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < (N : ℝ) - 2 := by linarith
  rw [lt_div_iff₀ hden]
  nlinarith

private lemma moser_closed (a s q : ℝ) (hsa : a = s / 2) (ha : a ≠ 1) :
    ∀ k : ℕ, moserExponent s q k =
      a ^ k * s + (2 - q) * a * ((a ^ k - 1) / (a - 1)) := by
  intro k
  induction k with
  | zero =>
      simp [moserExponent]
  | succ k ih =>
      rw [show moserExponent s q (k + 1) =
        (s / 2) * (moserExponent s q k - q + 2) from rfl]
      rw [ih, ← hsa, pow_succ]
      have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
      field_simp [ha1]
      ring

private lemma printed_closed (a s q : ℝ) (hsa : a = s / 2) (ha : a ≠ 1) :
    ∀ k : ℕ, 0 < k →
      printedExponent s q k =
        a ^ k * s + (2 - q) * a * ((a ^ (k - 1) - 1) / (a - 1)) := by
  intro k hk
  unfold printedExponent
  rw [← hsa]
  have hratio : (1 - a ^ (k - 1)) / (1 - a) =
      (a ^ (k - 1) - 1) / (a - 1) := by
    rw [show 1 - a ^ (k - 1) = -(a ^ (k - 1) - 1) by ring,
        show 1 - a = -(a - 1) by ring, neg_div_neg_eq]
  rw [hratio]

private lemma printed_sub_moser (a s q : ℝ) (ha : a ≠ 1) (n : ℕ) :
    (a ^ (n + 1) * s + (2 - q) * a * ((a ^ n - 1) / (a - 1))) -
      (a ^ (n + 1) * s + (2 - q) * a * ((a ^ (n + 1) - 1) / (a - 1))) =
        (q - 2) * a ^ (n + 1) := by
  rw [pow_succ]
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  field_simp [ha1]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_418037.main := by
  intro N hN
  dsimp only
  set s : ℝ := sobolevExponent N with hs
  have hs_gt : 2 < s := by
    simpa [hs] using sobolev_gt_two hN
  have ha_gt : 1 < s / 2 := by linarith
  have ha_ne : s / 2 ≠ 1 := ne_of_gt ha_gt
  intro γ p q hγ hγs hγp hp hγq hqmin k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hq2 : 0 < q - 2 := by linarith
  have ha_pos : 0 < s / 2 := by linarith
  have hpow_pos : 0 < (s / 2) ^ (n + 1) := pow_pos ha_pos _
  have hpos : 0 < (q - 2) * (s / 2) ^ (n + 1) := mul_pos hq2 hpow_pos
  have hM := moser_closed (s / 2) s q rfl ha_ne (n + 1)
  have hP := printed_closed (s / 2) s q rfl ha_ne (n + 1) (Nat.succ_pos n)
  have hP' : printedExponent s q (n + 1) =
      (s / 2) ^ (n + 1) * s +
        (2 - q) * (s / 2) * (((s / 2) ^ n - 1) / ((s / 2) - 1)) := by
    simpa [Nat.succ_sub_one] using hP
  have hdiff := printed_sub_moser (s / 2) s q ha_ne n
  have heq : printedExponent s q (n + 1) - moserExponent s q (n + 1) =
      (q - 2) * (s / 2) ^ (n + 1) := by
    rw [hP', hM]
    exact hdiff
  have hlt : moserExponent s q (n + 1) < printedExponent s q (n + 1) := by
    have hsub : 0 < printedExponent s q (n + 1) - moserExponent s q (n + 1) := by
      rw [heq]
      exact hpos
    linarith
  exact ⟨heq, hlt⟩
