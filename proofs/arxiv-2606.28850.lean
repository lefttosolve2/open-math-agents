import OMAStatements.S_arxiv_2606_28850

namespace OMA.S_arxiv_2606_28850

theorem positive_zero_of_signs {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : Continuous f) (h0 : f 0 < 0) (hT' : 0 < f T) :
    ∃ k : ℝ, 0 < k ∧ f k = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f T) := ⟨h0.le, hT'.le⟩
  obtain ⟨k, hk, hz⟩ := intermediate_value_Icc hT.le hf.continuousOn hmem
  refine ⟨k, lt_of_le_of_ne hk.1 ?_, hz⟩
  intro heq
  rw [← heq] at hz
  exact h0.ne hz

end OMA.S_arxiv_2606_28850

open OMA.S_arxiv_2606_28850

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850.main := by
  intro ω c b p hb hp hadm
  let a : ℝ := ω - c ^ (2 : ℕ) / 4
  change (∃! k : ℝ, 0 < k ∧ turning a b c p k = 0) ∧
    (∀ k > 0, turning a b c p k = 0 → 0 < reaction a b c p k)
  have haCases : 0 < a ∨ (a = 0 ∧ 0 < c) :=
    hadm.imp id (fun h => ⟨h.1, h.2.2⟩)
  have ha : 0 ≤ a := haCases.elim le_of_lt (fun h => h.1.symm.le)
  have hp₂ : 0 < p - 2 := by linarith
  have hden : 0 < p + 2 := by linarith
  let d : ℝ := 2 * b / (p + 2)
  have hd : 0 ≤ d := div_nonneg (mul_nonneg (by norm_num) hb) hden.le
  let g (t : ℝ) : ℝ := -c / 4 + t ^ 2 / 16 + d * t ^ (p - 2)
  have hg : Continuous g :=
    (continuous_const.add ((continuous_id.pow 2).div_const 16)).add
      (continuous_const.mul (Real.continuous_rpow_const hp₂.le))
  have hfactor (t : ℝ) (ht : 0 < t) :
      turning a b c p t = -a + t ^ 2 * g t := by
    have hpow : t ^ p = t ^ (2 : ℕ) * t ^ (p - 2) := by
      rw [← Real.rpow_two t, ← Real.rpow_add ht]
      congr 1
      ring
    unfold turning g d
    rw [hpow]
    ring
  let T : ℝ := 16 * (a + |c| + 1)
  have hT : 1 ≤ T := by
    dsimp only [T]
    linarith [abs_nonneg c]
  have hTpos : 0 < T := by linarith
  have hT_sq : T ≤ T ^ 2 := by
    rw [pow_two]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hT hTpos.le
  have hgT : a < g T := by
    have hn : 0 ≤ d * T ^ (p - 2) :=
      mul_nonneg hd (Real.rpow_nonneg hTpos.le _)
    have hT_def : T = 16 * (a + |c| + 1) := rfl
    dsimp only [g]
    linarith [le_abs_self c, abs_nonneg c]
  have hroot : ∃ k : ℝ, 0 < k ∧ turning a b c p k = 0 := by
    rcases haCases with hapos | ⟨haz, hc⟩
    · let f (t : ℝ) : ℝ := -a + t ^ 2 * g t
      have hf : Continuous f := continuous_const.add ((continuous_id.pow 2).mul hg)
      have hf0 : f 0 < 0 := by simpa [f] using neg_neg_of_pos hapos
      have hfT : 0 < f T := by
        have hle : g T ≤ T ^ 2 * g T := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (hT.trans hT_sq) (ha.trans hgT.le)
        change 0 < -a + T ^ 2 * g T
        linarith
      obtain ⟨k, hk, hz⟩ := positive_zero_of_signs hTpos hf hf0 hfT
      exact ⟨k, hk, (hfactor k hk).trans hz⟩
    · have hg0 : g 0 < 0 := by
        simpa [g, Real.zero_rpow hp₂.ne'] using (show -c / 4 < 0 by linarith)
      obtain ⟨k, hk, hz⟩ := positive_zero_of_signs hTpos hg hg0 (ha.trans_lt hgT)
      refine ⟨k, hk, ?_⟩
      rw [hfactor k hk, haz, hz]
      ring
  have hmono : StrictMonoOn (fun t : ℝ => g t - a / t ^ 2) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hxpos : 0 < x := hx
    have hsq := pow_lt_pow_left₀ hxy hxpos.le (by norm_num : (2 : ℕ) ≠ 0)
    have hdiv := div_le_div_of_nonneg_left ha (pow_pos hxpos 2) hsq.le
    have hpow := Real.rpow_le_rpow hxpos.le hxy.le hp₂.le
    have hmul := mul_le_mul_of_nonneg_left hpow hd
    dsimp only [g]
    linarith
  have hquot (t : ℝ) (ht : 0 < t) (hz : turning a b c p t = 0) :
      g t - a / t ^ 2 = 0 := by
    apply sub_eq_zero.mpr
    apply (eq_div_iff (pow_ne_zero 2 ht.ne')).mpr
    rw [hfactor t ht, mul_comm (t ^ 2) (g t)] at hz
    linarith
  obtain ⟨k, hk, hzk⟩ := hroot
  refine ⟨⟨k, ⟨hk, hzk⟩, ?_⟩, ?_⟩
  · intro y hy
    exact hmono.injOn (show y ∈ Set.Ioi 0 from hy.1) (show k ∈ Set.Ioi 0 from hk)
      ((hquot y hy.1 hy.2).trans (hquot k hk hzk).symm)
  · intro t ht hz
    have hidentity :
        reaction a b c p t =
          2 * t * turning a b c p t + (a * t + t ^ 5 / 16 +
            (b * (p - 2) / (p + 2)) * t ^ (p + 1)) := by
      unfold turning reaction
      rw [Real.rpow_add_one ht.ne']
      field_simp [hden.ne']
      ring
    rw [hidentity, hz, mul_zero, zero_add]
    have hnonneg : 0 ≤ (b * (p - 2) / (p + 2)) * t ^ (p + 1) :=
      mul_nonneg (div_nonneg (mul_nonneg hb hp₂.le) hden.le) (Real.rpow_nonneg ht.le _)
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg ha ht.le) (by positivity)) hnonneg
