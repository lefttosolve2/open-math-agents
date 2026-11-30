import OMAStatements.S_mo_161931

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q hq h5
  classical
  let base := Finset.univ.filter (fun x : ZMod q => x ≠ 0)
  let twins := base.filter (fun x => x + 2 ≠ 0)
  let germain := base.filter (fun x => 2 * x + 1 ≠ 0)
  let both := twins.filter (fun x => 2 * x + 1 ≠ 0)
  let a : ZMod q := -2
  let b : ZMod q := -(2 : ZMod q)⁻¹
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have he := congrArg ZMod.val h
    rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) from rfl,
      ZMod.val_natCast_of_lt (by omega : 2 < q), ZMod.val_zero] at he
    omega
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have he := congrArg ZMod.val h
    rw [show (3 : ZMod q) = ((3 : ℕ) : ZMod q) from rfl,
      ZMod.val_natCast_of_lt (by omega : 3 < q), ZMod.val_zero] at he
    omega
  have ha : a ≠ 0 := neg_ne_zero.mpr h2
  have hb : b ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2)
  have heq (x : ZMod q) : 2 * x + 1 = 0 ↔ x = b := by
    have hi : (2 : ZMod q) * b = -1 := by dsimp [b]; simp [h2]
    constructor
    · intro hx
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (2 : ZMod q) * (x - b) = 0 by linear_combination hx - hi)).resolve_left h2
    · intro hx
      rw [hx, hi, neg_add_cancel]
  have hab : a ≠ b := by
    intro h
    apply h3
    have hh := (heq a).mpr h
    dsimp [a] at hh
    linear_combination -hh
  have hbase : base = (Finset.univ : Finset (ZMod q)).erase 0 := by ext x; simp [base]
  have htwins : twins = base.erase a := by
    ext x
    simp [twins, a, eq_neg_iff_add_eq_zero, and_comm]
  have hgermain : germain = base.erase b := by ext x; simp [germain, heq, and_comm]
  have hboth : both = twins.erase b := by ext x; simp [both, heq, and_comm]
  have hbc : base.card = q - 1 := by
    rw [hbase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have ha' : a ∈ base := by simp [base, ha]
  have hb' : b ∈ base := by simp [base, hb]
  have htc : twins.card = q - 2 := by rw [htwins, Finset.card_erase_of_mem ha', hbc]; omega
  have hgc : germain.card = q - 2 := by rw [hgermain, Finset.card_erase_of_mem hb', hbc]; omega
  have hbtc : both.card = q - 3 := by
    have hbt : b ∈ twins := by simp [htwins, hab.symm, hb']
    rw [hboth, Finset.card_erase_of_mem hbt, htc]
    omega
  change ((both.card : ℝ) / twins.card) / ((germain.card : ℝ) / base.card) = _ ∧
    (both.card : ℝ) / twins.card < (germain.card : ℝ) / base.card
  have hqr : 5 ≤ (q : ℝ) := by exact_mod_cast h5
  rw [hbtc, htc, hgc, hbc, Nat.cast_sub (by omega : 3 ≤ q),
    Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub (by omega : 1 ≤ q)]
  push_cast
  constructor
  · have h2r : (q : ℝ) - 2 ≠ 0 := by linarith
    have h1r : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp [h1r, h2r]
    <;> ring
  · apply (div_lt_div_iff₀ (by linarith : 0 < (q : ℝ) - 2)
      (by linarith : 0 < (q : ℝ) - 1)).2
    nlinarith
