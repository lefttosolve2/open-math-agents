import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4
-- Credit: @coolab342
-- H1 := forall n p : Nat, p.Prime -> 2 < p -> 2 * (n % p) < p ->
--   ((exists r, 1 <= r and p <= 2 * ((n / p ^ r) % p)) <->
--     (exists j, 2 <= j and p ^ j <= 2 * (n % p ^ j)))

/-- The base-`p` digit recursion: `n % p ^ (j + 1)` is `n % p ^ j` plus the `j`-th base-`p`
digit times `p ^ j`. -/
theorem oma_mod_pow_succ (n p j : ℕ) (hp : 0 < p) :
    n % p ^ (j + 1) = n % p ^ j + ((n / p ^ j) % p) * p ^ j := by
  set d := (n / p ^ j) % p with hd
  set k := n / p ^ (j + 1) with hk
  have hpm : 0 < p ^ j := pow_pos hp j
  have hd_lt : d < p := hd ▸ Nat.mod_lt _ hp
  have hr_lt : n % p ^ j < p ^ j := Nat.mod_lt _ hpm
  have hA : n = p ^ j * (n / p ^ j) + n % p ^ j := (Nat.div_add_mod n (p ^ j)).symm
  have hB : n / p ^ j = p * k + d := by
    have hk' : k = (n / p ^ j) / p := by
      rw [hk, pow_succ, Nat.div_div_eq_div_mul]
    rw [hk', hd]
    exact (Nat.div_add_mod (n / p ^ j) p).symm
  have hsub : p ^ j * (n / p ^ j) = p ^ (j + 1) * k + d * p ^ j := by
    rw [hB, pow_succ]
    ring
  have hlt : d * p ^ j + n % p ^ j < p ^ (j + 1) := by
    rw [pow_succ, Nat.mul_comm (p ^ j) p]
    calc d * p ^ j + n % p ^ j < d * p ^ j + p ^ j := Nat.add_lt_add_left hr_lt _
      _ = (d + 1) * p ^ j := (Nat.succ_mul d (p ^ j)).symm
      _ ≤ p * p ^ j := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd_lt)
  have hn : n = p ^ (j + 1) * k + (d * p ^ j + n % p ^ j) := by
    calc n = p ^ j * (n / p ^ j) + n % p ^ j := hA
      _ = (p ^ (j + 1) * k + d * p ^ j) + n % p ^ j := by rw [hsub]
      _ = p ^ (j + 1) * k + (d * p ^ j + n % p ^ j) := by ring
  have hfin : (p ^ (j + 1) * k + (d * p ^ j + n % p ^ j)) % p ^ (j + 1) =
      d * p ^ j + n % p ^ j :=
    (Nat.mul_add_mod (p ^ (j + 1)) k _).trans (Nat.mod_eq_of_lt hlt)
  calc n % p ^ (j + 1) = (p ^ (j + 1) * k + (d * p ^ j + n % p ^ j)) % p ^ (j + 1) := by
        nth_rewrite 1 [hn]
        rfl
    _ = d * p ^ j + n % p ^ j := hfin
    _ = n % p ^ j + d * p ^ j := by ring
    _ = n % p ^ j + ((n / p ^ j) % p) * p ^ j := by rw [hd]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp hp2 h0
  have hp0 : 0 < p := hp.pos
  have key : ∀ j : ℕ, 2 * (n % p ^ (j + 1)) =
      2 * (n % p ^ j) + 2 * (((n / p ^ j) % p) * p ^ j) := by
    intro j
    rw [oma_mod_pow_succ n p j hp0]
    ring
  have up : ∀ j : ℕ, p ≤ 2 * ((n / p ^ j) % p) → p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
    intro j hd
    have hle : p * p ^ j ≤ 2 * (((n / p ^ j) % p) * p ^ j) := by
      calc p * p ^ j ≤ (2 * ((n / p ^ j) % p)) * p ^ j := Nat.mul_le_mul_right _ hd
        _ = 2 * (((n / p ^ j) % p) * p ^ j) := by ring
    calc p ^ (j + 1) = p * p ^ j := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 * (((n / p ^ j) % p) * p ^ j) := hle
      _ ≤ 2 * (n % p ^ j) + 2 * (((n / p ^ j) % p) * p ^ j) := Nat.le_add_left _ _
      _ = 2 * (n % p ^ (j + 1)) := (key j).symm
  have down : ∀ j : ℕ, p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) →
      p ^ j ≤ 2 * (n % p ^ j) ∨ p ≤ 2 * ((n / p ^ j) % p) := by
    intro j hC
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hpP : 0 < p ^ j := pow_pos hp0 j
    have hstep : 2 * (n % p ^ (j + 1)) < p ^ (j + 1) := by
      rw [key j]
      nlinarith [h1, h2, hpP, pow_succ p j]
    omega
  have descend : ∀ j : ℕ, 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) →
      p ^ 1 ≤ 2 * (n % p ^ 1) ∨ ∃ r : ℕ, 1 ≤ r ∧ r < j ∧ p ≤ 2 * ((n / p ^ r) % p) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj hC
      rcases Nat.eq_zero_or_pos j with h0j | hjpos
      · left
        rw [h0j] at hC
        simpa using hC
      · rcases down j hC with h | h
        · rcases ih (by omega) h with h1 | ⟨r, hr1, hr2, hr3⟩
          · exact Or.inl h1
          · exact Or.inr ⟨r, hr1, by omega, hr3⟩
        · exact Or.inr ⟨j, by omega, by omega, h⟩
  constructor
  · rintro ⟨r, hr1, hdr⟩
    exact ⟨r + 1, by omega, up r hdr⟩
  · rintro ⟨j, hj2, hC⟩
    rcases descend j (by omega) hC with h1 | ⟨r, hr1, hr2, hdr⟩
    · have : p ≤ 2 * (n % p) := by simpa using h1
      omega
    · exact ⟨r, hr1, hdr⟩
