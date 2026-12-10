import OMAReductions.R_oeis_a292569_R1

namespace OMA_aux_a292569

theorem dcons (d A : ℕ) (hd : d < 10) (h : d ≠ 0 ∨ A ≠ 0) :
    Nat.digits 10 (d + 10 * A) = d :: Nat.digits 10 A :=
  Nat.digits_add 10 (by norm_num) d A hd h

/-- A nodup digit list has at most ten entries, so the number is below `10^10`. -/
theorem lt_of_nodup (A : ℕ) (h : (Nat.digits 10 A).Nodup) : A < 10 ^ 10 := by
  have hlen : (Nat.digits 10 A).length ≤ 10 := by
    rw [← List.toFinset_card_of_nodup h]
    have hsub : (Nat.digits 10 A).toFinset ⊆ Finset.range 10 := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_range.mpr (Nat.digits_lt_base (by norm_num) hx)
    simpa using Finset.card_le_card hsub
  calc A < 10 ^ (Nat.digits 10 A).length := Nat.lt_base_pow_length_digits (by norm_num)
    _ ≤ 10 ^ 10 := Nat.pow_le_pow_right (by norm_num) hlen

/-- Canonical representative: same digit set, zero iff zero, no repeated digit. -/
theorem canon (A : ℕ) : ∃ A' : ℕ, (A' = 0 ↔ A = 0) ∧
    (∀ d, d ∈ Nat.digits 10 A' ↔ d ∈ Nat.digits 10 A) ∧ (Nat.digits 10 A').Nodup := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    rcases Nat.eq_zero_or_pos A with hA | hA
    · exact ⟨0, by simp [hA], by simp [hA], by simp⟩
    · have hsplit : A = A % 10 + 10 * (A / 10) := (Nat.mod_add_div A 10).symm
      have hd : A % 10 < 10 := Nat.mod_lt _ (by norm_num)
      obtain ⟨C', hz, hm, hn⟩ := ih (A / 10) (Nat.div_lt_self hA (by norm_num))
      by_cases hC : A / 10 = 0
      · have hdA : A % 10 = A := by omega
        refine ⟨A, Iff.rfl, fun _ => Iff.rfl, ?_⟩
        rw [Nat.digits_of_lt 10 A (by omega) (by omega)]
        simp
      · have hC' : C' ≠ 0 := fun e => hC (hz.mp e)
        have hdigA : Nat.digits 10 A = A % 10 :: Nat.digits 10 (A / 10) := by
          conv_lhs => rw [hsplit]
          exact dcons _ _ hd (Or.inr hC)
        by_cases hmem : A % 10 ∈ Nat.digits 10 C'
        · refine ⟨C', ⟨fun e => absurd e hC', fun e => by omega⟩, ?_, hn⟩
          intro x
          rw [hdigA, List.mem_cons, hm x]
          constructor
          · intro h; exact Or.inr h
          · rintro (h | h)
            · subst h; exact (hm _).mp hmem
            · exact h
        · refine ⟨A % 10 + 10 * C', ⟨fun e => by omega, fun e => by omega⟩, ?_, ?_⟩
          · intro x
            rw [dcons _ _ hd (Or.inr hC'), hdigA, List.mem_cons, List.mem_cons, hm x]
          · rw [dcons _ _ hd (Or.inr hC')]
            exact List.nodup_cons.mpr ⟨hmem, hn⟩

/-- Last digit not 9: compress the prefix, keep the last digit. -/
theorem nonnine (B : ℕ) (h9 : B % 10 ≠ 9) : ∃ B' : ℕ, B' < 10 ^ 11 ∧ (B' = 0 ↔ B = 0) ∧
    (∀ d, d ∈ Nat.digits 10 B' ↔ d ∈ Nat.digits 10 B) ∧
    (∀ d, d ∈ Nat.digits 10 (B' + 1) ↔ d ∈ Nat.digits 10 (B + 1)) := by
  obtain ⟨C', hz, hm, hn⟩ := canon (B / 10)
  have hC'lt := lt_of_nodup C' hn
  have hsplit : B = B % 10 + 10 * (B / 10) := (Nat.mod_add_div B 10).symm
  have hd : B % 10 < 10 := Nat.mod_lt _ (by norm_num)
  by_cases hC : B / 10 = 0
  · have hC0 : C' = 0 := hz.mpr hC
    refine ⟨B, by omega, Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · have hC' : C' ≠ 0 := fun e => hC (hz.mp e)
    refine ⟨B % 10 + 10 * C', by omega, ⟨fun e => by omega, fun e => by omega⟩, ?_, ?_⟩
    · intro x
      conv_rhs => rw [hsplit]
      rw [dcons _ _ hd (Or.inr hC'), dcons _ _ hd (Or.inr hC), List.mem_cons, List.mem_cons, hm x]
    · intro x
      have e1 : B % 10 + 10 * C' + 1 = (B % 10 + 1) + 10 * C' := by ring
      have e2 : B + 1 = (B % 10 + 1) + 10 * (B / 10) := by omega
      rw [e1, e2, dcons _ _ (by omega) (Or.inr hC'), dcons _ _ (by omega) (Or.inr hC),
        List.mem_cons, List.mem_cons, hm x]

/-- Strip trailing nines, up to the digit 9 in the number and 0 in its successor. -/
theorem strip (B : ℕ) : ∃ B' : ℕ, B' < 10 ^ 11 ∧
    (∀ d, (d ∈ Nat.digits 10 B' ∨ d = 9) ↔ (d ∈ Nat.digits 10 B ∨ d = 9)) ∧
    (∀ d, (d ∈ Nat.digits 10 (B' + 1) ∨ d = 0) ↔ (d ∈ Nat.digits 10 (B + 1) ∨ d = 0)) := by
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    by_cases h9 : B % 10 = 9
    · have hB : B = 9 + 10 * (B / 10) := by omega
      obtain ⟨C', hlt, h1, h2⟩ := ih (B / 10) (by omega)
      refine ⟨C', hlt, ?_, ?_⟩
      · intro x
        have hdB : Nat.digits 10 B = 9 :: Nat.digits 10 (B / 10) := by
          conv_lhs => rw [hB]
          exact dcons 9 _ (by norm_num) (Or.inl (by norm_num))
        rw [hdB, List.mem_cons]
        have := h1 x
        tauto
      · intro x
        have hdB : Nat.digits 10 (B + 1) = 0 :: Nat.digits 10 (B / 10 + 1) := by
          have e : B + 1 = 0 + 10 * (B / 10 + 1) := by omega
          rw [e]
          exact dcons 0 _ (by norm_num) (Or.inr (by omega))
        rw [hdB, List.mem_cons]
        have := h2 x
        tauto
    · obtain ⟨B', hlt, _, h1, h2⟩ := nonnine B h9
      exact ⟨B', hlt, fun x => by rw [h1 x], fun x => by rw [h2 x]⟩

theorem pair_rep : OMA.R_oeis_a292569_R1.H1 := by
  intro p
  by_cases h9 : p % 10 = 9
  · have hp : p = 9 + 10 * (p / 10) := by omega
    obtain ⟨B', hlt, h1, h2⟩ := strip (p / 10)
    have hdp : Nat.digits 10 p = 9 :: Nat.digits 10 (p / 10) := by
      conv_lhs => rw [hp]
      exact dcons 9 _ (by norm_num) (Or.inl (by norm_num))
    have hdp1 : Nat.digits 10 (p + 1) = 0 :: Nat.digits 10 (p / 10 + 1) := by
      have e : p + 1 = 0 + 10 * (p / 10 + 1) := by omega
      rw [e]
      exact dcons 0 _ (by norm_num) (Or.inr (by omega))
    have hdq : Nat.digits 10 (9 + 10 * B') = 9 :: Nat.digits 10 B' :=
      dcons 9 _ (by norm_num) (Or.inl (by norm_num))
    have hdq1 : Nat.digits 10 (9 + 10 * B' + 1) = 0 :: Nat.digits 10 (B' + 1) := by
      have e : 9 + 10 * B' + 1 = 0 + 10 * (B' + 1) := by ring
      rw [e]
      exact dcons 0 _ (by norm_num) (Or.inr (by omega))
    refine ⟨9 + 10 * B', by omega, ⟨fun e => by omega, fun e => by omega⟩, ?_, ?_⟩
    · intro x
      rw [hdq, hdp, List.mem_cons, List.mem_cons]
      have := h1 x
      tauto
    · intro x
      rw [hdq1, hdp1, List.mem_cons, List.mem_cons]
      have := h2 x
      tauto
  · obtain ⟨q, hlt, hz, h1, h2⟩ := nonnine p h9
    exact ⟨q, by omega, hz, h1, h2⟩

end OMA_aux_a292569

theorem OMA.solution : OMA.R_oeis_a292569_R1.H1 := by
  exact OMA_aux_a292569.pair_rep
