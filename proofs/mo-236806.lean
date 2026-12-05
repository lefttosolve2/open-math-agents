import OMAStatements.S_mo_236806

lemma mo236806_denom_prod {F : Type*} [Field F] [CharZero F] (N : ℕ) (z : F) :
    (2 : F) ^ (1 + N) * (∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : F) * z ^ j)) =
      ∏ t ∈ Finset.Icc 1 N, (2 - z ^ t) := by
  induction N with
  | zero =>
      norm_num
  | succ N ih =>
      have hfactor : (2 : F) * (1 - (1 / 2 : F) * z ^ (N + 1)) = 2 - z ^ (N + 1) := by
        ring
      calc
        (2 : F) ^ (1 + (N + 1)) *
            (∏ j ∈ Finset.range (1 + (N + 1)), (1 - (1 / 2 : F) * z ^ j))
            = ((2 : F) ^ (1 + N) * (∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : F) * z ^ j))) *
              ((2 : F) * (1 - (1 / 2 : F) * z ^ (N + 1))) := by
              rw [show 1 + (N + 1) = (1 + N) + 1 by omega]
              rw [Finset.prod_range_succ, pow_succ]
              ac_rfl
        _ = (∏ t ∈ Finset.Icc 1 N, (2 - z ^ t)) * ((2 : F) * (1 - (1 / 2 : F) * z ^ (N + 1))) := by
              rw [ih]
        _ = (∏ t ∈ Finset.Icc 1 N, (2 - z ^ t)) * (2 - z ^ (N + 1)) := by
              rw [hfactor]
        _ = ∏ t ∈ Finset.Icc 1 (N + 1), (2 - z ^ t) := by
              rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)) (fun t => 2 - z ^ t)]

lemma mo236806_prod_inverse {F : Type*} [Field F] [CharZero F] (N : ℕ) (z : F) :
    ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)) =
      1 / ((2 : F) ^ (1 + N) * (∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : F) * z ^ j))) := by
  calc
    ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t))
        = ∏ t ∈ Finset.Icc 1 N, (2 - z ^ t)⁻¹ := by
            simp [one_div]
    _ = (∏ t ∈ Finset.Icc 1 N, (2 - z ^ t))⁻¹ := Finset.prod_inv_distrib _
    _ = ((2 : F) ^ (1 + N) * (∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : F) * z ^ j)))⁻¹ := by
            rw [mo236806_denom_prod N z]
    _ = 1 / ((2 : F) ^ (1 + N) * (∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : F) * z ^ j))) :=
            (one_div _).symm

theorem OMA.solution : type_of% @OMA.S_mo_236806.main := by
  intro N
  constructor
  · intro z
    exact mo236806_prod_inverse N z
  · intro k
    have hfun :
        (fun z : ℝ => ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t))) =
          fun z : ℝ => 1 / ((2 : ℝ) ^ (1 + N) * (∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : ℝ) * z ^ j))) := by
      funext z
      exact mo236806_prod_inverse N z
    rw [hfun]
