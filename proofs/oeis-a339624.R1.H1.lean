import OMAReductions.R_oeis_a339624_R1

-- Step oeis-a339624.R1.H1
/-! Finite check of the 192 powers `n ^ k` (`2 ≤ n ≤ 25`, `5 ≤ k ≤ 12`, all below `10 ^ 17`): their decimal
digits are computed by a fuel-bounded, structurally recursive digit function that agrees with
`Nat.digits 10` below `10 ^ fuel`, and the kernel checks that none is a palindrome. -/
namespace OMA.P_oeis_a339624_R1_H1

/-- Decimal digits with explicit fuel (structural recursion, evaluable by the kernel). -/
def digF : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 10) :: digF fuel (n / 10)

theorem digF_eq_digits : ∀ fuel n : ℕ, n < 10 ^ fuel → digF fuel n = Nat.digits 10 n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [digF]
  | succ fuel ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [digF]
    · have hlt : n / 10 < 10 ^ fuel := by
        rw [pow_succ] at hn
        omega
      rw [digF, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih (n / 10) hlt]

theorem table : ∀ n ∈ Finset.Icc 2 25, ∀ k ∈ Finset.Icc 5 12,
    n ^ k < 10 ^ 17 ∧ (digF 17 (n ^ k)).reverse ≠ digF 17 (n ^ k) := by
  decide +kernel

end OMA.P_oeis_a339624_R1_H1

theorem OMA.solution : OMA.R_oeis_a339624_R1.H1 := by
  intro n hn k hk hpal
  obtain ⟨hlt, hne⟩ := OMA.P_oeis_a339624_R1_H1.table n hn k hk
  unfold OMA.S_oeis_a339624.Pal at hpal
  rw [← OMA.P_oeis_a339624_R1_H1.digF_eq_digits 17 _ hlt] at hpal
  exact hne hpal
