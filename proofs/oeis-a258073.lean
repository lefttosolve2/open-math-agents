import OMAStatements.S_oeis_a258073

open OMA.S_oeis_a258073
theorem OMA.solution : type_of% @OMA.S_oeis_a258073.main := by
  intro n h
  have key : ∀ q, ∀ r < 36, ∃ p ∈ [3, 5, 7, 13, 19, 37, 73], p ∣ a (r + 36 * q) := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      intro r hr
      obtain ⟨p, hp, hd⟩ := ih r hr
      refine ⟨p, hp, ?_⟩
      rw [show a (r + 36 * (q + 1)) = a (r + 36 * q) + 78557 * 2 ^ (r + 36 * q) * 68719476735 by
        simp only [a]; ring]
      exact dvd_add hd (Dvd.dvd.mul_left ((by decide : ∀ p ∈ [3, 5, 7, 13, 19, 37, 73],
        p ∣ 68719476735) p hp) _)
  obtain ⟨p, hp, hd⟩ := key (n / 36) (n % 36) (Nat.mod_lt n (by norm_num))
  rw [Nat.mod_add_div] at hd
  have h1 := (by decide : ∀ p ∈ [3, 5, 7, 13, 19, 37, 73], 1 < p ∧ p < 78558) p hp
  have h2 := h.eq_one_or_self_of_dvd p hd
  have h3 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  unfold a at h2
  omega
