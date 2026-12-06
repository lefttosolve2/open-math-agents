import OMAStatements.S_mo_161931
import Mathlib

/-!
# Ratio of Germain-admissible residues among twin-prime residues

Proves `OMA.S_mo_161931.main` for every prime `q ≥ 5` by counting the excluded
residues in `ZMod q`: `0`, `-2`, and `-(2 : ZMod q)⁻¹` are three distinct elements
since `q ∤ 2` and `q ∤ 3`. Consequently `base.card = q - 1`, `twins.card = q - 2`,
`germain.card = q - 2`, and `both.card = q - 3`, yielding both the exact ratio
`1 - 1 / (q - 2)^2` and strict inequality `twinFraction < baseFraction`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q _ hq
  dsimp only
  set base := Finset.univ.filter (fun x : ZMod q => x ≠ 0)
  set twins := base.filter (fun x => x + 2 ≠ 0)
  set germain := base.filter (fun x => 2 * x + 1 ≠ 0)
  set both := twins.filter (fun x => 2 * x + 1 ≠ 0)
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h)
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  let g0 : ZMod q := -(2 : ZMod q)⁻¹
  have hg0_iff : ∀ x : ZMod q, 2 * x + 1 = 0 ↔ x = g0 := by
    intro x
    constructor
    · intro hx
      have h2x : 2 * x = -1 := eq_neg_of_add_eq_zero_left hx
      calc
        x = (2 : ZMod q)⁻¹ * (2 * x) := by rw [inv_mul_cancel_left₀ h2_ne]
        _ = (2 : ZMod q)⁻¹ * (-1) := by rw [h2x]
        _ = g0 := by simp [g0]
    · rintro rfl
      simp [g0, mul_inv_cancel₀ h2_ne]
  have hg0_ne0 : g0 ≠ 0 := neg_ne_zero.2 (inv_ne_zero h2_ne)
  have hneg2_ne0 : (-2 : ZMod q) ≠ 0 := neg_ne_zero.2 h2_ne
  have hg0_ne_neg2 : g0 ≠ -2 := by
    intro heq
    have h0 : 2 * (-2 : ZMod q) + 1 = 0 := by
      rw [← heq]
      exact (hg0_iff g0).2 rfl
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -h0
    have hdvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).1 h3
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  have hbase_eq : base = Finset.univ.erase (0 : ZMod q) := by
    ext x
    simp [base, Finset.mem_erase]
  have hbase_card : base.card = q - 1 := by
    rw [hbase_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card q]
  have htwins_eq : twins = base.erase (-2 : ZMod q) := by
    ext x
    simp only [twins, Finset.mem_filter, Finset.mem_erase, ne_eq, add_eq_zero_iff_eq_neg]
    exact and_comm
  have htwins_card : twins.card = q - 2 := by
    have hmem : (-2 : ZMod q) ∈ base := Finset.mem_filter.2 ⟨Finset.mem_univ _, hneg2_ne0⟩
    rw [htwins_eq, Finset.card_erase_of_mem hmem, hbase_card]
    omega
  have hgermain_eq : germain = base.erase g0 := by
    ext x
    simp only [germain, Finset.mem_filter, Finset.mem_erase, ne_eq, hg0_iff]
    exact and_comm
  have hgermain_card : germain.card = q - 2 := by
    have hmem : g0 ∈ base := Finset.mem_filter.2 ⟨Finset.mem_univ _, hg0_ne0⟩
    rw [hgermain_eq, Finset.card_erase_of_mem hmem, hbase_card]
    omega
  have hboth_eq : both = twins.erase g0 := by
    ext x
    simp only [both, Finset.mem_filter, Finset.mem_erase, ne_eq, hg0_iff]
    exact and_comm
  have hboth_card : both.card = q - 3 := by
    have hmem_base : g0 ∈ base := Finset.mem_filter.2 ⟨Finset.mem_univ _, hg0_ne0⟩
    have hg0_add2 : g0 + 2 ≠ 0 := by
      intro h
      exact hg0_ne_neg2 (eq_neg_of_add_eq_zero_left h)
    have hmem_twins : g0 ∈ twins := Finset.mem_filter.2 ⟨hmem_base, hg0_add2⟩
    rw [hboth_eq, Finset.card_erase_of_mem hmem_twins, htwins_card]
    omega
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hbaseR : (base.card : ℝ) = (q : ℝ) - 1 := by
    rw [hbase_card, Nat.cast_sub (by omega)]
    norm_num
  have htwinsR : (twins.card : ℝ) = (q : ℝ) - 2 := by
    rw [htwins_card, Nat.cast_sub (by omega)]
    norm_num
  have hgermainR : (germain.card : ℝ) = (q : ℝ) - 2 := by
    rw [hgermain_card, Nat.cast_sub (by omega)]
    norm_num
  have hbothR : (both.card : ℝ) = (q : ℝ) - 3 := by
    rw [hboth_card, Nat.cast_sub (by omega)]
    norm_num
  rw [hbaseR, htwinsR, hgermainR, hbothR]
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq2 : (q : ℝ) - 2 ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith [sq_nonneg ((q : ℝ) - 2), show ((q : ℝ) - 3) * ((q : ℝ) - 1) = ((q : ℝ) - 2) * ((q : ℝ) - 2) - 1 from by ring]
