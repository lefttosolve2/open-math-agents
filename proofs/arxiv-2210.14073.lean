import OMAStatements.S_arxiv_2210_14073

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14073.main := by
  intro b hb
  let f (x : ℝ) := x ^ (-b)
  have h₀ : 0 < b - 1 := by linarith
  refine ⟨1 + 1 / (b - 1), by positivity, fun k => ?_⟩
  let N := k + 1
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hneg : -b < -1 := by linarith
  have hz (t : ℝ) (_ : t ∈ Ioi (N : ℝ)) : 0 ≤ f t := by
    apply Real.rpow_nonneg
    have : (N : ℝ) < t := ‹t ∈ Ioi (N : ℝ)›
    linarith
  have hanti : AntitoneOn f (Ici (N : ℝ)) := fun _ hx _ _ hxy =>
    Real.rpow_le_rpow_of_nonpos (hN.trans_le hx) hxy (by linarith)
  have hs : Summable (fun j : ℕ => f j) := Real.summable_nat_rpow.mpr hneg
  have hi : IntegrableOn f (Ioi (N : ℝ)) := integrableOn_Ioi_rpow_of_lt hneg hN
  have hInt : (∫ t in Ioi (N : ℝ), f t) = 1 / (b - 1) * (N : ℝ) ^ (1 - b) := by
    rw [show (∫ t in Ioi (N : ℝ), f t) = -(N : ℝ) ^ (-b + 1) / (-b + 1)
      from integral_Ioi_rpow_of_lt hneg hN, show -b + 1 = 1 - b by ring]
    field_simp [show 1 - b ≠ 0 by linarith]
    ring
  have ft (j : ℕ) : f (j + N : ℕ) = 1 / (((j + k + 1 : ℕ) : ℝ) ^ b) := by
    rw [show j + N = j + k + 1 by omega]
    rw [show f ↑(j + k + 1) = ((j + k + 1 : ℕ) : ℝ) ^ (-b) from rfl,
      Real.rpow_neg (by positivity), one_div]
  simp only
  rw [← tsum_congr ft]
  rw [show (k : ℝ) + 1 = (N : ℝ) by simp [N]]
  change 1 / (b - 1) * (N : ℝ) ^ (1 - b) ≤ _ ∧ _ ≤
    (1 + 1 / (b - 1)) * (N : ℝ) ^ (1 - b)
  refine ⟨hInt ▸ hanti.integral_le_tsum_comp_add N hs hz, ?_⟩
  have htail := hanti.tsum_comp_add_le_integral N hi hz
  have hass : Summable (fun j : ℕ => f (j + N : ℕ)) := (summable_nat_add_iff N).2 hs
  rw [hass.tsum_eq_zero_add, zero_add]
  have hfirst : f N ≤ (N : ℝ) ^ (1 - b) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have htail' : (∑' j : ℕ, f (j + 1 + N : ℕ)) ≤ 1 / (b - 1) * (N : ℝ) ^ (1 - b) := by
    rw [← hInt]
    simpa only [add_right_comm] using htail
  linarith
