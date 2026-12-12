import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R2.H3 := by
  have hlin {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ j : ℕ, (1 + x) ^ j ≤ 1 + ((2 : ℚ) ^ j - 1) * x := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have : (1 : ℚ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x)
      have h2 := mul_le_mul_of_nonneg_left (show x * x ≤ x by nlinarith) (show (0 : ℚ) ≤ 2 ^ j - 1 by linarith)
      rw [pow_succ]; linarith [
        show (1 + ((2 : ℚ) ^ j - 1) * x) * (1 + x) = 1 + 2 ^ j * x + (2 ^ j - 1) * (x * x) by ring,
        show 1 + 2 ^ j * x + (2 ^ j - 1) * x = 1 + ((2 : ℚ) ^ (j + 1) - 1) * x by rw [pow_succ]; ring]
  intro k
  induction k with
  | zero =>
    exact fun _ => (Set.finite_singleton ∅).subset fun _ hT => Finset.card_eq_zero.1 (Nat.le_zero.1 hT.1)
  | succ k ih =>
    intro r
    set B := ⌈(2 : ℚ) ^ (k + 1) / (r - 1)⌉₊
    refine ((Set.finite_singleton ∅).union ((Finset.range (B + 1)).finite_toSet.biUnion fun m _ =>
      (ih (r / (1 + 1 / (m : ℚ)))).image (insert m))).subset fun T hT => ?_
    rcases T.eq_empty_or_nonempty with hE | hne
    · exact Or.inl hE
    right
    obtain ⟨hcard, hpos, hprod⟩ := hT
    set m := T.min' hne
    have hm : m ∈ T := T.min'_mem hne
    have hm0 : 0 < m := hpos m hm
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm0
    have hlow : 1 + 1 / (m : ℚ) ≤ r := by
      rw [← hprod, ← Finset.mul_prod_erase T _ hm]
      exact le_mul_of_one_le_right (by positivity) (Finset.one_le_prod fun q _ => by linarith [show (0 : ℚ) ≤ 1 / (q : ℚ) by positivity])
    have h1 : r ≤ (1 + 1 / (m : ℚ)) ^ T.card := by
      rw [← hprod, ← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun q hq =>
        add_le_add le_rfl (one_div_le_one_div_of_le hmq (show (m : ℚ) ≤ q by exact_mod_cast T.min'_le q hq))
    have hup := h1.trans ((pow_le_pow_right₀ (by linarith [show (0 : ℚ) ≤ 1 / (m : ℚ) by positivity]) hcard).trans
      (hlin (by positivity) (by rw [div_le_one hmq]; exact_mod_cast hm0) (k + 1)))
    have hr : 0 < r - 1 := by linarith [show (0 : ℚ) < 1 / (m : ℚ) by positivity]
    have key : (m : ℚ) * (r - 1) ≤ (2 : ℚ) ^ (k + 1) := by
      have := mul_le_mul_of_nonneg_right (show r - 1 ≤ ((2 : ℚ) ^ (k + 1) - 1) * (1 / (m : ℚ)) by linarith) hmq.le
      field_simp at this; linarith
    have hB : m ≤ B := Nat.cast_le.1 (((le_div_iff₀ hr).2 key).trans (Nat.le_ceil _))
    simp only [Set.mem_iUnion, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    refine ⟨m, by omega, T.erase m, ⟨by rw [Finset.card_erase_of_mem hm]; omega,
      fun q hq => hpos q (Finset.mem_of_mem_erase hq), ?_⟩, Finset.insert_erase hm⟩
    rw [eq_div_iff (by positivity : (1 : ℚ) + 1 / (m : ℚ) ≠ 0), mul_comm]
    exact (Finset.mul_prod_erase T (fun q : ℕ => 1 + 1 / (q : ℚ)) hm).trans hprod
