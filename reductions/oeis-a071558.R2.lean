import OMAStatements.S_oeis_a071558

-- Reduction oeis-a071558.R2 of A071558: Smallest k such that n*k + 1 and n*k - 1 are twin primes.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a071558_R2

open OMA.S_oeis_a071558

/-- Small primes absent from the index necessarily divide the multiplier. -/
def H1 : Prop := ∀ m k p : ℕ, 17261 < m → 1 ≤ k → (m*k-1).Prime → (m*k+1).Prime →
  (p = 2 ∨ p = 3) → ¬ p ∣ m → p ∣ k

/-- Beyond the two cutoff transitions, only 21 of the 36 residue classes need witnesses. -/
def H2 : Prop := ∀ n : ℕ, 17261 < n → (n ≤ 34522 ∨ n % 4 ≠ 2) →
  (n ≤ 51783 ∨ (n % 9 ≠ 3 ∧ n % 9 ≠ 6)) → ∃ k : ℕ, 1 ≤ k ∧
  (n*k-1).Prime ∧ (n*k+1).Prime ∧ (k : ℝ) < Real.sqrt n * Real.log n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071558.main := by
  intro forced core
  have allW (n : ℕ) : 17261 < n → ∃ k : ℕ, 1 ≤ k ∧ (n*k-1).Prime ∧
      (n*k+1).Prime ∧ (k : ℝ) < Real.sqrt n * Real.log n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hc : ∀ p m : ℕ, (p = 2 ∨ p = 3) → n = p*m → 17261 < m → p ∣ m
      · have h₂ := hc 2 (n/2) (Or.inl rfl)
        have h₃ := hc 3 (n/3) (Or.inr rfl)
        exact core n hn (by omega) (by omega)
      push Not at hc
      obtain ⟨p,m,hp,rfl,hm,hpm⟩ := hc
      have hsmall : m < p*m := by rcases hp with rfl|rfl <;> omega
      obtain ⟨k,hk,hl,hr,hbound⟩ := ih m hsmall hm
      obtain ⟨j,rfl⟩ := forced m k p hm hk hl hr hp hpm
      have heq : p*m*j = m*(p*j) := by ring
      have hj : 1 ≤ j := by by_contra! h; simp [show j=0 by omega] at hk
      have hjk : j ≤ p*j := by rcases hp with rfl|rfl <;> omega
      have hmn : (m : ℝ) ≤ (p*m : ℕ) := by exact_mod_cast hsmall.le
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      refine ⟨j,hj,heq ▸ hl,heq ▸ hr,?_⟩
      exact ((show (j : ℝ) ≤ (p*j : ℕ) by exact_mod_cast hjk).trans_lt hbound).trans_le
        (mul_le_mul (Real.sqrt_le_sqrt hmn) (Real.log_le_log (by linarith) hmn)
          (Real.log_nonneg hm1) (Real.sqrt_nonneg _))
  intro n hn
  obtain ⟨k,hk,hl,hr,hbound⟩ := allW n hn
  have hmin : a n ≤ k := Nat.sInf_le (show k ∈ {j : ℕ | 1 ≤ j ∧ (n*j-1).Prime ∧ (n*j+1).Prime} from ⟨hk,hl,hr⟩)
  exact ⟨⟨k,hk,hl,hr⟩,(show (a n : ℝ) ≤ k by exact_mod_cast hmin).trans_lt hbound⟩

end OMA.R_oeis_a071558_R2
