import OMAReductions.R_oeis_a286341_R1

-- Step oeis-a286341.R1.H1: hypothesis H1 of reduction oeis-a286341.R1
-- Credit: @jeroenwollaars

namespace OMA.Proof_oeis_a286341_R1_H1

open OMA.S_oeis_a286341

private lemma tm_lt_two (n : ℕ) : tm n = 0 ∨ tm n = 1 := by
  unfold tm
  omega

private lemma tm_two_mul (q : ℕ) : tm (2 * q) = tm q := by
  unfold tm
  rcases eq_or_ne q 0 with rfl | hq
  · rfl
  · have hd : Nat.digits 2 (0 + 2 * q) = 0 :: Nat.digits 2 q :=
      Nat.digits_add 2 (by decide) 0 q (by decide) (Or.inr hq)
    rw [zero_add] at hd
    rw [hd, List.count_cons]
    simp

private lemma tm_two_mul_add_one (q : ℕ) : tm (2 * q + 1) = (tm q + 1) % 2 := by
  unfold tm
  have hd : Nat.digits 2 (1 + 2 * q) = 1 :: Nat.digits 2 q :=
    Nat.digits_add 2 (by decide) 1 q (by decide) (Or.inl (by decide))
  rw [Nat.add_comm 1 (2 * q)] at hd
  rw [hd, List.count_cons]
  simp only [beq_self_eq_true, ↓reduceIte]
  omega

private lemma tm_no_three_zeros (m : ℕ) : tm m = 1 ∨ tm (m + 1) = 1 ∨ tm (m + 2) = 1 := by
  by_cases hm : m % 2 = 0
  · have h0 : m = 2 * (m / 2) := by omega
    rw [h0, tm_two_mul, tm_two_mul_add_one]
    have := tm_lt_two (m / 2)
    omega
  · have h1 : m + 1 = 2 * ((m + 1) / 2) := by omega
    have h2 : m + 2 = 2 * ((m + 1) / 2) + 1 := by omega
    rw [h1, h2, tm_two_mul, tm_two_mul_add_one]
    have := tm_lt_two ((m + 1) / 2)
    omega

private lemma pos_succ_of_w_ne_one {k : ℕ} (hk : w k ≠ 1) :
    tm (pos k) ≠ 1 ∧ pos (k + 1) = pos k + 1 := by
  unfold w at hk
  split_ifs at hk with h
  · exact absurd rfl hk
  · refine ⟨hk, ?_⟩
    simp only [pos, h, ↓reduceIte]

private lemma w_no_three_zeros (k : ℕ) : w k = 1 ∨ w (k + 1) = 1 ∨ w (k + 2) = 1 := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨ht0, hp1⟩ := pos_succ_of_w_ne_one h0
  obtain ⟨ht1, hp2⟩ := pos_succ_of_w_ne_one h1
  obtain ⟨ht2, _⟩ := pos_succ_of_w_ne_one h2
  rw [hp1] at ht1 hp2
  rw [hp2] at ht2
  rcases tm_no_three_zeros (pos k) with hc | hc | hc
  · exact ht0 hc
  · exact ht1 hc
  · exact ht2 hc

private lemma w_infinite : Set.Infinite {k : ℕ | w k = 1} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  rcases w_no_three_zeros (n + 1) with h | h | h
  · exact ⟨n + 1, h, by omega⟩
  · exact ⟨n + 2, h, by omega⟩
  · exact ⟨n + 3, h, by omega⟩

end OMA.Proof_oeis_a286341_R1_H1

theorem OMA.solution : OMA.R_oeis_a286341_R1.H1 := by
  open OMA.S_oeis_a286341 OMA.Proof_oeis_a286341_R1_H1 in
  intro n hn
  let P : ℕ → Prop := fun k => w k = 1
  have hinf : Set.Infinite {k : ℕ | P k} := w_infinite
  set i := n - 2
  have hn1 : n - 1 = i + 1 := by omega
  have hn2 : n - 1 - 1 = i := by omega
  unfold a
  rw [hn2, hn1]
  set x := Nat.nth P i
  set y := Nat.nth P (i + 1)
  have hlt : x < y := Nat.nth_strictMono hinf (Nat.lt_succ_self i)
  have hle : y ≤ x + 3 := by
    by_contra hgt
    push Not at hgt
    have hex : ∃ z, x < z ∧ z < y ∧ P z := by
      rcases w_no_three_zeros (x + 1) with h | h | h
      · exact ⟨x + 1, by omega, by omega, h⟩
      · exact ⟨x + 2, by omega, by omega, h⟩
      · exact ⟨x + 3, by omega, by omega, h⟩
    obtain ⟨z, hxz, hzy, hPz⟩ := hex
    have hcz : Nat.nth P (Nat.count P z) = z := Nat.nth_count hPz
    have hlt1 : i < Nat.count P z :=
      (Nat.nth_lt_nth hinf (k := i) (n := Nat.count P z)).mp (by rw [hcz]; exact hxz)
    have hlt2 : Nat.count P z < i + 1 :=
      (Nat.nth_lt_nth hinf (k := Nat.count P z) (n := i + 1)).mp (by rw [hcz]; exact hzy)
    omega
  omega
