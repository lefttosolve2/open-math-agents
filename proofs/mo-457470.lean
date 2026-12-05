import OMAStatements.S_mo_457470

/-- Proof that `closest p q N` attains the maximum `p ^ a * q ^ b ≤ N`. -/
theorem OMA.solution : type_of% @OMA.S_mo_457470.main := by
  intro p q N hp hq _ hN
  let f : ℕ → ℕ := fun b => p ^ Nat.log p (N / q ^ b) * q ^ b
  let s : Finset ℕ := Finset.range (Nat.log q N + 1)
  let S : Set ℕ := {m : ℕ | m ≤ N ∧ ∃ a b : ℕ, m = p ^ a * q ^ b}
  have hf_mem : ∀ b ∈ s, f b ∈ S := by
    intro b hb
    have hb_le : b ≤ Nat.log q N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hqb : q ^ b ≤ N :=
      le_trans (Nat.pow_le_pow_right hq.pos hb_le) (Nat.pow_log_le_self q hN.ne')
    have hdiv_pos : 0 < N / q ^ b := Nat.div_pos hqb (pow_pos hq.pos b)
    have hpa : p ^ Nat.log p (N / q ^ b) ≤ N / q ^ b :=
      Nat.pow_log_le_self p hdiv_pos.ne'
    refine ⟨?_, Nat.log p (N / q ^ b), b, rfl⟩
    exact le_trans (Nat.mul_le_mul_right (q ^ b) hpa) (Nat.div_mul_le_self N (q ^ b))
  have hsup_aux : ∀ t : Finset ℕ, (∀ b ∈ t, f b ∈ S) → t.sup f = 0 ∨ t.sup f ∈ S := by
    intro t ht
    induction t using Finset.induction with
    | empty => exact Or.inl rfl
    | @insert b t _ ih =>
      rw [Finset.sup_insert]
      have hbS : f b ∈ S := ht b (Finset.mem_insert_self b t)
      have htS : t.sup f = 0 ∨ t.sup f ∈ S :=
        ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
      rcases le_total (f b) (t.sup f) with hle | hle
      · rw [sup_eq_right.mpr hle]
        exact htS
      · rw [sup_eq_left.mpr hle]
        exact Or.inr hbS
  have hmem : OMA.S_mo_457470.closest p q N ∈ S := by
    change s.sup f ∈ S
    have h0mem : 0 ∈ s := Finset.mem_range.mpr (Nat.succ_pos _)
    have hpos : 0 < f 0 := mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
    have hne : s.sup f ≠ 0 := ne_of_gt (lt_of_lt_of_le hpos (Finset.le_sup h0mem))
    exact (hsup_aux s hf_mem).resolve_left hne
  refine ⟨hmem, fun m hm => ?_⟩
  rcases hm with ⟨hmN, a, b, rfl⟩
  have hqb_le : q ^ b ≤ N := le_trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos a)) hmN
  have hb_mem : b ∈ s := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hq.one_lt hqb_le))
  have hdiv_pos : 0 < N / q ^ b := Nat.div_pos hqb_le (pow_pos hq.pos b)
  have hpa_le : p ^ a ≤ N / q ^ b := (Nat.le_div_iff_mul_le (pow_pos hq.pos b)).mpr hmN
  have ha_le : a ≤ Nat.log p (N / q ^ b) :=
    Nat.le_log_of_pow_le hp.one_lt hpa_le
  have hle_fb : p ^ a * q ^ b ≤ f b :=
    Nat.mul_le_mul_right (q ^ b) (Nat.pow_le_pow_right hp.pos ha_le)
  exact le_trans hle_fb (Finset.le_sup hb_mem)
