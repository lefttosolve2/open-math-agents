import OMAStatements.S_mo_161931

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q hq hq5
  dsimp only
  have hp : q.Prime := hq.out
  -- Show 0, -2, -(2⁻¹) are three distinct elements of ZMod q
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h3ne : (3 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
    have : q ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  let neg2 : ZMod q := -2
  let negHalf : ZMod q := -(2 : ZMod q)⁻¹
  have h0_neg2 : (0 : ZMod q) ≠ neg2 := by
    intro h; apply h2ne
    have : (-2 : ZMod q) = 0 := h.symm
    linear_combination -this
  have h0_negHalf : (0 : ZMod q) ≠ negHalf := by
    intro h
    have : (2 : ZMod q)⁻¹ = 0 := by
      have : -(2 : ZMod q)⁻¹ = 0 := h.symm
      linear_combination -this
    exact inv_ne_zero h2ne this
  have hneg2_negHalf : neg2 ≠ negHalf := by
    intro h
    have hmul := congrArg (fun x : ZMod q => 2 * x) h
    simp only [neg2, negHalf, mul_neg, mul_inv_cancel₀ h2ne] at hmul
    apply h3ne
    have : (3 : ZMod q) = -(2 * 2) + 1 + 2 * 3 := by ring
    linear_combination -hmul
  have hcond_twins : ∀ x : ZMod q, x + 2 ≠ 0 ↔ x ≠ neg2 := by
    intro x; simp only [neg2, ne_eq]
    constructor <;> intro h hx <;> apply h <;> linear_combination hx
  have hcond_germ : ∀ x : ZMod q, 2 * x + 1 ≠ 0 ↔ x ≠ negHalf := by
    intro x; simp only [negHalf, ne_eq]
    constructor
    · intro h hx; apply h; rw [hx, mul_neg, mul_inv_cancel₀ h2ne, neg_add_cancel]
    · intro h hx; apply h
      have : 2 * x = -1 := by linear_combination hx
      calc x = (2 : ZMod q)⁻¹ * (2 * x) := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
        _ = (2 : ZMod q)⁻¹ * (-1) := by rw [this]
        _ = -(2 : ZMod q)⁻¹ := by ring
  -- Compute exact cardinalities
  have hbase_eq : (Finset.univ.filter (fun x : ZMod q => x ≠ 0)) = Finset.univ.erase 0 := by
    ext x; simp [and_comm]
  have htwins_eq : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)) =
      (Finset.univ.erase 0).erase neg2 := by
    ext x; simp [hcond_twins, and_comm]
  have hgerm_eq : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0)) =
      (Finset.univ.erase 0).erase negHalf := by
    ext x; simp [hcond_germ, and_comm]
  have hboth_eq : (((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).filter
      (fun x => 2 * x + 1 ≠ 0)) = ((Finset.univ.erase 0).erase neg2).erase negHalf := by
    ext x; simp [hcond_twins, hcond_germ]; tauto
  have hbase_card : (Finset.univ.filter (fun x : ZMod q => x ≠ 0)).card = q - 1 := by
    rw [hbase_eq, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have htwins_card : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).card = q - 2 := by
    rw [htwins_eq, card_erase_of_mem (mem_erase.mpr ⟨h0_neg2.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; omega
  have hgerm_card : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0)).card = q - 2 := by
    rw [hgerm_eq, card_erase_of_mem (mem_erase.mpr ⟨h0_negHalf.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; omega
  have hboth_card : (((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter (fun x => x + 2 ≠ 0)).filter
      (fun x => 2 * x + 1 ≠ 0)).card = q - 3 := by
    rw [hboth_eq,
      card_erase_of_mem (mem_erase.mpr ⟨hneg2_negHalf.symm, mem_erase.mpr ⟨h0_negHalf.symm, mem_univ _⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨h0_neg2.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; omega
  rw [hbase_card, htwins_card, hgerm_card, hboth_card]
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hq3 : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hq1, hq2, hq3]
  have hqr : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have h1pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have h2pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  constructor
  · field_simp [h1pos.ne', h2pos.ne']
    ring
  · rw [div_lt_div_iff₀ h2pos h1pos]
    nlinarith
