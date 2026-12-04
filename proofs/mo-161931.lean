import OMAStatements.S_mo_161931

/-!
# Twin-prime and Sophie Germain local residue fractions modulo a prime `q ≥ 5`

-- Credit: @Oceanswave

For any prime `q ≥ 5`, the three excluded residues `0`, `-2`, and `-2⁻¹` in `ZMod q` are
pairwise distinct because `q ∤ 2` and `q ∤ 3`. Expressing each filtered residue set via
`Finset.erase` gives `|base| = q - 1`, `|twins| = |germain| = q - 2`, and `|both| = q - 3`,
from which the exact ratio `1 - 1 / (q - 2)^2` and strict inequality `twinFraction < baseFraction`
follow directly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q _ hq5
  dsimp only
  set base : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q => x ≠ 0)
  set twins : Finset (ZMod q) := base.filter (fun x => x + 2 ≠ 0)
  set germain : Finset (ZMod q) := base.filter (fun x => 2 * x + 1 ≠ 0)
  set both : Finset (ZMod q) := twins.filter (fun x => 2 * x + 1 ≠ 0)
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h'
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h3ne : (3 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod q) = 0 := by simpa using h
    have hdvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h'
    have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hneg2_ne0 : (-2 : ZMod q) ≠ 0 := neg_ne_zero.mpr h2ne
  have hinv_ne0 : (-(2 : ZMod q)⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2ne)
  have hinv_ne_neg2 : (-(2 : ZMod q)⁻¹) ≠ (-2 : ZMod q) := by
    intro h
    have hmul : (2 : ZMod q) * (-(2 : ZMod q)⁻¹) = (2 : ZMod q) * (-2 : ZMod q) :=
      congrArg (fun z : ZMod q => (2 : ZMod q) * z) h
    rw [mul_neg, mul_inv_cancel₀ h2ne] at hmul
    have h3 : (3 : ZMod q) = 0 := by
      calc
        (3 : ZMod q) = -(1 : ZMod q) - (2 : ZMod q) * (-2 : ZMod q) := by ring
        _ = 0 := sub_eq_zero.mpr hmul
    exact h3ne h3
  have h2x1 : ∀ x : ZMod q, 2 * x + 1 = 0 ↔ x = -(2 : ZMod q)⁻¹ := by
    intro x
    constructor
    · intro hx
      have h1 : 2 * x = -1 := eq_neg_of_add_eq_zero_left hx
      calc
        x = (2 : ZMod q)⁻¹ * (2 * x) := by rw [inv_mul_cancel_left₀ h2ne]
        _ = (2 : ZMod q)⁻¹ * (-1) := by rw [h1]
        _ = -(2 : ZMod q)⁻¹ := by ring
    · intro hx
      rw [hx, mul_neg, mul_inv_cancel₀ h2ne, neg_add_cancel]
  have hbase_eq : base = Finset.univ.erase (0 : ZMod q) := by
    ext x
    simp [base]
  have hbase_card : base.card = q - 1 := by
    rw [hbase_eq, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)),
      Finset.card_univ, ZMod.card q]
  have htwins_eq : twins = base.erase (-2 : ZMod q) := by
    ext x
    simp only [twins, Finset.mem_filter, Finset.mem_erase, ne_eq, add_eq_zero_iff_eq_neg]
    exact and_comm
  have hneg2_mem_base : (-2 : ZMod q) ∈ base := by
    simp [base, hneg2_ne0]
  have htwins_card : twins.card = q - 2 := by
    rw [htwins_eq, Finset.card_erase_of_mem hneg2_mem_base, hbase_card]
    omega
  have hgermain_eq : germain = base.erase (-(2 : ZMod q)⁻¹) := by
    ext x
    simp only [germain, Finset.mem_filter, Finset.mem_erase, ne_eq, h2x1]
    exact and_comm
  have hinv_mem_base : (-(2 : ZMod q)⁻¹) ∈ base := by
    simp [base, hinv_ne0]
  have hgermain_card : germain.card = q - 2 := by
    rw [hgermain_eq, Finset.card_erase_of_mem hinv_mem_base, hbase_card]
    omega
  have hboth_eq : both = twins.erase (-(2 : ZMod q)⁻¹) := by
    ext x
    simp only [both, Finset.mem_filter, Finset.mem_erase, ne_eq, h2x1]
    exact and_comm
  have hinv_mem_twins : (-(2 : ZMod q)⁻¹) ∈ twins := by
    rw [htwins_eq, Finset.mem_erase]
    exact ⟨hinv_ne_neg2, hinv_mem_base⟩
  have hboth_card : both.card = q - 3 := by
    rw [hboth_eq, Finset.card_erase_of_mem hinv_mem_twins, htwins_card]
    omega
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hbaseR : (base.card : ℝ) = (q : ℝ) - 1 := by
    rw [hbase_card, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have htwinsR : (twins.card : ℝ) = (q : ℝ) - 2 := by
    rw [htwins_card, Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
  have hgermainR : (germain.card : ℝ) = (q : ℝ) - 2 := by
    rw [hgermain_card, Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
  have hbothR : (both.card : ℝ) = (q : ℝ) - 3 := by
    rw [hboth_card, Nat.cast_sub (by omega : 3 ≤ q), Nat.cast_ofNat]
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have hratio : ((both.card : ℝ) / (twins.card : ℝ)) /
      ((germain.card : ℝ) / (base.card : ℝ)) = 1 - 1 / ((q : ℝ) - 2) ^ 2 := by
    rw [hbothR, htwinsR, hgermainR, hbaseR]
    field_simp
    ring
  refine ⟨hratio, ?_⟩
  have hbase_pos : (0 : ℝ) < (germain.card : ℝ) / (base.card : ℝ) := by
    rw [hgermainR, hbaseR]
    exact div_pos (by linarith) (by linarith)
  have hinv_pos : (0 : ℝ) < 1 / ((q : ℝ) - 2) ^ 2 :=
    div_pos one_pos (sq_pos_of_pos (by linarith))
  have hlt1 : ((both.card : ℝ) / (twins.card : ℝ)) /
      ((germain.card : ℝ) / (base.card : ℝ)) < 1 := by
    rw [hratio]
    linarith
  exact (div_lt_one hbase_pos).mp hlt1
