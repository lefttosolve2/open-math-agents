import OMAStatements.S_oeis_a376358

open OMA.S_oeis_a376358

-- Places above the largest square contribute zero digits.
private theorem skip (n b : ℕ) (h : n.sqrt ≤ b) : rep n b = A007961 n := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    have lt := Nat.sqrt_lt'.mp (show n.sqrt < b + 1 by omega)
    simp [rep, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, ih]

private def digit (n : ℕ) := A007961 n % 10

private theorem step (n : ℕ) (hn : 4 ≤ n) : digit n = digit (n % n.sqrt ^ 2) := by
  have hs : 2 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  obtain ⟨k, hk⟩ : ∃ k, n.sqrt = k + 2 := ⟨n.sqrt - 2, by omega⟩
  have hr : (n % (k + 2) ^ 2).sqrt ≤ k + 1 := by
    have := Nat.sqrt_lt'.mpr (Nat.mod_lt n (show 0 < (k + 2) ^ 2 by positivity))
    omega
  unfold digit A007961
  rw [hk, rep, skip _ _ hr]
  rw [pow_succ 10, ← Nat.mul_assoc, Nat.mul_add_mod']
  rfl

private abbrev lo := 7789633076174397
private abbrev P (n : ℕ) := 1 ≤ n ∧ digit n = 1

-- Only the endpoints have final digit 1 in the square-place representation.
private theorem window (i : ℕ) (hi : i ≤ 8) : P (lo + i) ↔ i = 0 ∨ i = 8 := by
  interval_cases i <;> norm_num [P, lo] <;>
    repeat' (rw [step]; rotate_left; decide; norm_num)
  all_goals norm_num [digit, A007961, rep]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376358.main) := by
  intro eq
  obtain ⟨x, hx⟩ : ∃ x, ∀ i ≤ 8, P (x + i) ↔ i = 0 ∨ i = 8 := ⟨lo, window⟩
  have left : P x := (hx 0 (by decide)).2 (Or.inl rfl)
  have right : P (x + 8) := (hx 8 (by decide)).2 (Or.inr rfl)
  have hc : Nat.count P (x + 8) = Nat.count P x + 1 := by
    have empty : Nat.count (fun k => P (x + 1 + k)) 7 = 0 := by
      apply Nat.count_of_forall_not
      intro i hi hp
      have := (hx (1 + i) (by omega)).1 (by simpa only [Nat.add_assoc] using hp)
      omega
    rw [show x + 8 = x + 1 + 7 by rfl, Nat.count_add P (x + 1) 7, empty,
      Nat.count_succ_eq_succ_count left, Nat.add_zero]
  have bad : (8 : ℕ) ∈ ({2, 3, 4, 5, 6, 7} : Set ℕ) := by
    rw [← eq]
    refine ⟨Nat.count P x + 1, by omega, ?_⟩
    simp only [a, Nat.add_sub_cancel]
    change Nat.nth P (Nat.count P x + 1) - Nat.nth P (Nat.count P x) = 8
    rw [← hc, Nat.nth_count right, Nat.nth_count left]
    omega
  norm_num at bad
