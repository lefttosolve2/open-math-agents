import OMAReductions.R_Erdos686_erdos_686_variants_square_R2

-- Credit: @Oceanswave
/-! Consecutive-product factorial-binomial identity and rational denominator clearing
for `Erdos686.erdos_686.variants.square.R2.H1`. -/

private lemma prod_Icc_eq_descFactorial (x k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (x + i) = (x + k).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have h1 : x + (k + 1) = (x + k) + 1 := by omega
    rw [h1, Nat.succ_descFactorial_succ, mul_comm]

private lemma prod_Icc_eq_factorial_mul_choose (x k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (x + i) = k.factorial * (x + k).choose k := by
  rw [prod_Icc_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_square_R2.H1 := by
  intro h2 N hN hsq
  rcases hsq with ⟨s, hNs⟩
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have : s ≤ 1 := by omega
    nlinarith
  obtain ⟨k, a, b, hk2, hka, hab, hch⟩ := h2 s hs2
  let n := a - k
  let m := b - k
  have hnk : n + k = a := Nat.sub_add_cancel hka
  have hmk : m + k = b := Nat.sub_add_cancel (by omega)
  have hmn : m ≥ n + k := by omega
  refine ⟨k, hk2, n, m, hmn, ?_⟩
  have hnat : N * (∏ i ∈ Finset.Icc 1 k, (n + i)) = ∏ i ∈ Finset.Icc 1 k, (m + i) := by
    rw [prod_Icc_eq_factorial_mul_choose, prod_Icc_eq_factorial_mul_choose, hnk, hmk, hch, hNs]
    ring
  have hden_pos : 0 < ∏ i ∈ Finset.Icc 1 k, (n + i) :=
    Finset.prod_pos fun i hi => by have := (Finset.mem_Icc.mp hi).1; omega
  have hden_ne : ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  rw [eq_div_iff hden_ne]
  exact_mod_cast hnat
