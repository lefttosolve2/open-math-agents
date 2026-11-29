import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R3.H4.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R3.H4.R3
-- Credit: @theopavlove
-- H1 := ∀ p X : ℕ, p.Prime → (Nat.centralBinom X).factorization p ≤ ∑ j ∈ Ico 1 (2 * X + 1), ((2 * X) / p ^ j - 2 * (X / p ^ j))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R3_H4_R3.H1 := by
  intro p X hp
  -- each summand is the carry indicator
  have hcar : ∀ j : ℕ, (X + X) / p ^ j - 2 * (X / p ^ j)
      = if p ^ j ≤ 2 * (X % p ^ j) then 1 else 0 := by
    intro j
    have hm : 0 < p ^ j := pow_pos hp.pos j
    have hr : X % p ^ j < p ^ j := Nat.mod_lt _ hm
    have hdm : p ^ j * (X / p ^ j) + X % p ^ j = X := Nat.div_add_mod X (p ^ j)
    have hsplit : X + X = 2 * (X % p ^ j) + p ^ j * (2 * (X / p ^ j)) := by
      calc X + X = 2 * X := (two_mul X).symm
        _ = 2 * (p ^ j * (X / p ^ j) + X % p ^ j) := by rw [hdm]
        _ = 2 * (X % p ^ j) + p ^ j * (2 * (X / p ^ j)) := by ring
    rw [hsplit, Nat.add_mul_div_left _ _ hm, Nat.add_sub_cancel]
    by_cases hle : p ^ j ≤ 2 * (X % p ^ j)
    · rw [if_pos hle]
      have hlo : 1 * p ^ j ≤ 2 * (X % p ^ j) := by omega
      have hhi : 2 * (X % p ^ j) < 2 * p ^ j := by omega
      rw [Nat.div_eq_of_lt_le hlo hhi]
    · rw [if_neg hle]
      have hlt : 2 * (X % p ^ j) < p ^ j := by omega
      rw [Nat.div_eq_of_lt hlt]
  -- Kummer: the factorization equals the number of carries, as a filtered card
  have hb := Nat.factorization_choose' (p := p) (n := X) (k := X)
      (b := Nat.log p (X + X) + 1) hp (Nat.lt_succ_self _)
  have hicc : Finset.Ico 1 (Nat.log p (X + X) + 1) = Finset.Icc 1 (Nat.log p (X + X)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hicc] at hb
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.two_mul]
  have hsum : ∑ j ∈ Finset.Ico 1 (X + X + 1), ((X + X) / p ^ j - 2 * (X / p ^ j))
      = ∑ j ∈ Finset.Ico 1 (X + X + 1), (if p ^ j ≤ 2 * (X % p ^ j) then 1 else 0) :=
    Finset.sum_congr rfl (fun j _ => hcar j)
  rw [hsum, Finset.sum_boole]
  simp only [Nat.two_mul]
  -- the carry condition forces p ^ j ≤ 2 * X, hence j ≤ log p (2 * X)
  have hrange : ∀ j ∈ (Finset.Ico 1 (X + X + 1)).filter (fun j => p ^ j ≤ X % p ^ j + X % p ^ j),
      j ≤ Nat.log p (X + X) := by
    intro j hj
    have hcond := (Finset.mem_filter.mp hj).2
    have hmod : X % p ^ j ≤ X := Nat.mod_le _ _
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    by_contra hc
    have hne : X + X ≠ 0 := by omega
    have hlt : Nat.log p (X + X) < j := by omega
    have hcontra := (Nat.log_lt_iff_lt_pow hp.one_lt hne).mp hlt
    omega
  have hfil : ((Finset.Ico 1 (X + X + 1)).filter (fun j => p ^ j ≤ X % p ^ j + X % p ^ j)).card
      = ((Finset.Icc 1 (Nat.log p (X + X))).filter (fun j => p ^ j ≤ X % p ^ j + X % p ^ j)).card := by
    have hset : (Finset.Ico 1 (X + X + 1)).filter (fun j => p ^ j ≤ X % p ^ j + X % p ^ j)
        = (Finset.Icc 1 (Nat.log p (X + X))).filter (fun j => p ^ j ≤ X % p ^ j + X % p ^ j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, hrange x (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩)⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, by have hlg := Nat.log_le_self p (X + X); omega⟩, h3⟩
    rw [hset]
  exact (hb.trans hfil.symm).le
