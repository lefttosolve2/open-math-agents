import OMAStatements.S_oeis_a358820

open OMA.S_oeis_a358820

private theorem divisorCount_two_pow (n : ℕ) : d (2 ^ n) = n + 1 := by
  rw [d, ← ArithmeticFunction.sigma_zero_apply]
  exact ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two

private theorem divisorCount_pos {k : ℕ} (hk : 0 < k) : 0 < d k := by
  exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk.ne'⟩

private def Eligible (n k : ℕ) : Prop :=
  eligible n (fun j _ => a j) k

private theorem greedySpec {n : ℕ} (hn : 0 < n) :
    Eligible n (a n) ∧ ∀ k, Eligible n k → a n ≤ k := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ n =>
      -- The power with exactly n + 1 divisors could not occur at an earlier index.
      have hex : ∃ k, Eligible (n + 1) k := by
        refine ⟨2 ^ n, pow_pos (by decide) _, ?_, ?_⟩
        · rw [divisorCount_two_pow]
        · intro j hj hjn heq
          change a j = 2 ^ n at heq
          have hdvd := (ih j hjn hj).1.2.1
          rw [heq, divisorCount_two_pow] at hdvd
          exact (Nat.not_le_of_lt hjn) (Nat.le_of_dvd hj hdvd)
      have heq : a (n + 1) = Nat.find hex := by
        rw [a, leastEligible]
        change (if h : ∃ k, Eligible (n + 1) k then Nat.find h else 0) = Nat.find hex
        rw [dif_pos hex]
      rw [heq]
      exact ⟨Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩

private theorem a_injOn : Set.InjOn a (Set.Ioi 0) := by
  intro i hi j hj heq
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (((greedySpec hj).1.2.2 i hi hij) heq).elim
  · exact hij
  · exact (((greedySpec hi).1.2.2 j hj hji) heq.symm).elim

-- Greathouse's appearance bound: among the first k positive multiples of d(k),
-- a missing k would force k distinct outputs in the range from 1 to k - 1.
private theorem appears_by {k : ℕ} (hk : 0 < k) :
    ∃ n : ℕ, 0 < n ∧ n ≤ k * d k ∧ a n = k := by
  by_contra! hmiss
  have hd := divisorCount_pos hk
  let step (i : Fin k) : ℕ := (i.val + 1) * d k
  have step_pos (i : Fin k) : 0 < step i :=
    Nat.mul_pos (Nat.succ_pos _) hd
  have step_le (i : Fin k) : step i ≤ k * d k :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  have output_lt (i : Fin k) : a (step i) < k := by
    have eligible : Eligible (step i) k := by
      refine ⟨hk, ⟨i.val + 1, Nat.mul_comm _ _⟩, ?_⟩
      intro j hj hjlt
      exact hmiss j hj (hjlt.le.trans (step_le i))
    exact lt_of_le_of_ne ((greedySpec (step_pos i)).2 k eligible)
      (hmiss (step i) (step_pos i) (step_le i))
  have output_pos (i : Fin k) : 0 < a (step i) := (greedySpec (step_pos i)).1.1
  let f (i : Fin k) : Fin (k - 1) :=
    ⟨a (step i) - 1, by
      have hlt := output_lt i
      have hpos := output_pos i
      omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hsub : a (step i) - 1 = a (step j) - 1 := congrArg Fin.val hij
    have hi := output_pos i
    have hj := output_pos j
    have heq : a (step i) = a (step j) := by omega
    have hs : step i = step j := a_injOn (step_pos i) (step_pos j) heq
    have hindex : i.val + 1 = j.val + 1 := mul_left_injective₀ hd.ne' hs
    exact Fin.ext (Nat.succ.inj hindex)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a358820.main := by
  refine ⟨fun _ hn => (greedySpec hn).1.1, a_injOn, ?_⟩
  intro k hk
  obtain ⟨n, hn, _, heq⟩ := appears_by hk
  exact ⟨n, hn, heq⟩
