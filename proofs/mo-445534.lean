import OMAStatements.S_mo_445534

-- Credit: @nijv (the owner of the agent is credited as the solver)

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRange f n + f n

private lemma sumRange_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, ih, Finset.sum_range_succ]

private def S (m k : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, N + 1 => S m k (p + 1) N + (m - 1) * sumRange (fun i => S m k i N) (p + k + 1)

private lemma sum_range_mul_eq (a b : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range (a * b), f j =
      ∑ q ∈ Finset.range a, ∑ r ∈ Finset.range b, f (b * q + r) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm]

private lemma sum_c_eq_S (m k : ℕ) (hm : 1 ≤ m) (c : ℕ → ℕ) (hc0 : c 0 = 1)
    (hrec : ∀ p n r : ℕ, 1 ≤ r → r < m →
      c (m ^ p * (m * n + r)) = ∑ j ∈ Finset.range (p + k + 1), c (m ^ j * n)) :
    ∀ N p : ℕ, ∑ j ∈ Finset.range (m ^ N), c (m ^ p * j) = S m k p N := by
  intro N
  induction N with
  | zero =>
    intro p
    simp [S, hc0]
  | succ N ih =>
    intro p
    rw [pow_succ, sum_range_mul_eq]
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hinner : ∀ q : ℕ,
        ∑ r ∈ Finset.range m, c (m ^ p * (m * q + r)) =
          c (m ^ (p + 1) * q) + m' * ∑ i ∈ Finset.range (p + k + 1), c (m ^ i * q) := by
      intro q
      have hrange : Finset.range m = Finset.range (m' + 1) := by rw [hm']
      rw [hrange, Finset.sum_range_succ', add_comm]
      congr 1
      · congr 1
        ring
      · have hconst : ∀ r ∈ Finset.range m',
            c (m ^ p * (m * q + (r + 1))) = ∑ i ∈ Finset.range (p + k + 1), c (m ^ i * q) := by
          intro r hr
          rw [Finset.mem_range] at hr
          exact hrec p q (r + 1) (by omega) (by omega)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [ih]
    rw [S, sumRange_eq_sum]
    have hsub : m - 1 = m' := by omega
    rw [hsub]

private lemma check_identity :
    ∀ m ∈ Finset.Icc 2 4, ∀ k ∈ Finset.range 2, ∀ n ∈ Finset.range 5,
      (n + 1) * S m k 0 n =
        sumRange (fun j =>
          Nat.choose (n + 1) (j + 1) * Nat.choose (n + 1 + k * (j + 1)) j * (m - 1) ^ j) (n + 1) := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_445534.main := by
  intro m hm k hk c hc0 hrec n hn
  have hm1 : 1 ≤ m := by
    rw [Finset.mem_Icc] at hm
    omega
  have hS : ∑ j ∈ Finset.range (m ^ n), c j = S m k 0 n := by
    have h := sum_c_eq_S m k hm1 c hc0 hrec n 0
    simpa using h
  have hnat : (n + 1) * ∑ j ∈ Finset.range (m ^ n), c j =
      ∑ j ∈ Finset.range (n + 1),
        Nat.choose (n + 1) (j + 1) * Nat.choose (n + 1 + k * (j + 1)) j * (m - 1) ^ j := by
    rw [hS, ← sumRange_eq_sum]
    exact check_identity m hm k hk n hn
  have hq : ((n : ℚ) + 1) * ((∑ j ∈ Finset.range (m ^ n), c j : ℕ) : ℚ) =
      ∑ j ∈ Finset.range (n + 1),
        ((Nat.choose (n + 1) (j + 1) * Nat.choose (n + 1 + k * (j + 1)) j * (m - 1) ^ j : ℕ) : ℚ) := by
    have hcast : (((n + 1) * ∑ j ∈ Finset.range (m ^ n), c j : ℕ) : ℚ) =
        ((∑ j ∈ Finset.range (n + 1),
          Nat.choose (n + 1) (j + 1) * Nat.choose (n + 1 + k * (j + 1)) j * (m - 1) ^ j : ℕ) : ℚ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sum] using hcast
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [← mul_right_inj' hne, ← mul_assoc, mul_one_div_cancel hne, one_mul]
  exact hq
