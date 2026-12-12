import OMAReductions.R_oeis_a338338_R1

/-!
# Prime powers and exact prime supports in the greedy triple-run sequence

Every prime power divides arbitrarily late terms. Values with the same prime
support must occur in numerical order, with no smaller value skipped. Thus
surjectivity reduces to finding unbounded values with each prescribed nonempty
prime support. The recurrence of prime powers supplies additional information
in that remaining problem.
-/

namespace OMA.R_oeis_a338338_R1_H2_R1

open OMA.S_oeis_a338338

/-- A prime occurring on all three preceding terms must be absent. -/
theorem must_stop {a : ℕ → ℕ} (h : Valid a) {p n : ℕ} (hp : p.Prime) (hn : 4 ≤ n)
    (h₁ : p ∣ a (n-1)) (h₂ : p ∣ a (n-2)) (h₃ : p ∣ a (n-3)) : ¬ p ∣ a n := by
  obtain ⟨j,hj,lo,hi,_,_,_,before,after⟩ := h.2.2 p hp (n-1) (by omega) h₁
  have e : j = n-3 ∨ j = n-2 ∨ j = n-1 := by omega
  rcases e with e | e | e
  · simpa only [show j+3 = n by omega] using after
  · exact False.elim (before.elim (by omega) (fun hb => hb (by simpa only [show j-1 = n-3 by omega] using h₃)))
  · exact False.elim (before.elim (by omega) (fun hb => hb (by simpa only [show j-1 = n-2 by omega] using h₂)))

/-- An unfinished prime run at the preceding term must continue. -/
theorem must_follow {a : ℕ → ℕ} (h : Valid a) {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (hd : p ∣ a (n-1)) (short : ¬ (4 ≤ n ∧ p ∣ a (n-2) ∧ p ∣ a (n-3))) : p ∣ a n := by
  obtain ⟨j,hj,lo,hi,h₀,h₁,h₂,_,_⟩ := h.2.2 p hp (n-1) (by omega) hd
  have e : n = j+1 ∨ n = j+2 ∨ n = j+3 := by omega
  rcases e with e | e | e
  · simpa only [e] using h₁
  · simpa only [e] using h₂
  · exact False.elim (short ⟨by omega,by simpa only [show n-2 = j+1 by omega] using h₁,
      by simpa only [show n-3 = j by omega] using h₀⟩)

/-- Every fixed prime power divides terms beyond every cutoff. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Valid a → (∀ n, 1 ≤ n → ∀ v, 0 < v → (∀ i, 1 ≤ i → i < n → a i ≠ v) →
    (∀ p : ℕ, p.Prime → 2 ≤ n → p ∣ a (n-1) →
      ¬ (4 ≤ n ∧ p ∣ a (n-2) ∧ p ∣ a (n-3)) → p ∣ v) →
    (∀ p : ℕ, p.Prime → 4 ≤ n → p ∣ a (n-1) → p ∣ a (n-2) → p ∣ a (n-3) → ¬ p ∣ v) →
    a n ≤ v) → ∀ p : ℕ, p.Prime → ∀ e L : ℕ,
    ∃ n, 1 ≤ n ∧ L ≤ n ∧ p^e ∣ a n

/-- A smaller positive integer with the same prime support must already have occurred. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Valid a → (∀ n, 1 ≤ n → ∀ v, 0 < v → (∀ i, 1 ≤ i → i < n → a i ≠ v) →
    (∀ p : ℕ, p.Prime → 2 ≤ n → p ∣ a (n-1) →
      ¬ (4 ≤ n ∧ p ∣ a (n-2) ∧ p ∣ a (n-3)) → p ∣ v) →
    (∀ p : ℕ, p.Prime → 4 ≤ n → p ∣ a (n-1) → p ∣ a (n-2) → p ∣ a (n-3) → ¬ p ∣ v) →
    a n ≤ v) → ∀ n m : ℕ, 1 ≤ n → 0 < m →
    m < a n → m.primeFactors = (a n).primeFactors → ∃ i, 1 ≤ i ∧ i < n ∧ a i = m

/-- For every prime and chain length there is a single coprime cofactor
such that the first K positive powers times that cofactor all occur. -/
theorem power_chains {a : ℕ → ℕ} (valid : Valid a)
    (power : ∀ p : ℕ, p.Prime → ∀ e L : ℕ, ∃ n, 1 ≤ n ∧ L ≤ n ∧ p^e ∣ a n)
    (support : ∀ n m : ℕ, 1 ≤ n → 0 < m → m < a n →
      m.primeFactors = (a n).primeFactors → ∃ i, 1 ≤ i ∧ i < n ∧ a i = m)
    (p : ℕ) (hp : p.Prime) (K : ℕ) :
    ∃ b, 0 < b ∧ ¬ p ∣ b ∧ ∀ j, 1 ≤ j → j ≤ K → ∃ i, 1 ≤ i ∧ a i = p^j*b := by
  obtain ⟨n,hn,_,div⟩ := power p hp (K+1) 1
  have nz := (valid.1 n hn).ne'
  let v := (a n).factorization p
  let b := (a n) / p^v
  have bp : 0 < b := Nat.ordCompl_pos p nz
  have factor : p^v*b = a n := Nat.ordProj_mul_ordCompl_eq_self (a n) p
  have big : K+1 ≤ v := (hp.pow_dvd_iff_le_factorization nz).mp div
  refine ⟨b,bp,Nat.not_dvd_ordCompl hp nz,?_⟩
  intro j hj le
  have lt : p^j*b < a n := by
    rw [← factor]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega)) bp
  have eq : (p^j*b).primeFactors = (a n).primeFactors := by
    rw [← factor, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) bp.ne',
      Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) bp.ne', Nat.primeFactors_pow p (by omega),
      Nat.primeFactors_pow p (by omega)]
  obtain ⟨i,hi,_,hit⟩ := support n _ hn (Nat.mul_pos (pow_pos hp.pos _) bp) lt eq
  exact ⟨i,hi,hit⟩

/-- The remaining problem is simultaneous control of the exact prime support. -/
def H3 : Prop :=
  ∀ a : ℕ → ℕ, Valid a → (∀ n, 1 ≤ n → ∀ v, 0 < v → (∀ i, 1 ≤ i → i < n → a i ≠ v) →
    (∀ p : ℕ, p.Prime → 2 ≤ n → p ∣ a (n-1) →
      ¬ (4 ≤ n ∧ p ∣ a (n-2) ∧ p ∣ a (n-3)) → p ∣ v) →
    (∀ p : ℕ, p.Prime → 4 ≤ n → p ∣ a (n-1) → p ∣ a (n-2) → p ∣ a (n-3) → ¬ p ∣ v) →
    a n ≤ v) →
    (∀ p : ℕ, p.Prime → ∀ e L : ℕ, ∃ n, 1 ≤ n ∧ L ≤ n ∧ p^e ∣ a n) →
    (∀ p : ℕ, p.Prime → ∀ K : ℕ, ∃ b, 0 < b ∧ ¬ p ∣ b ∧
      ∀ j, 1 ≤ j → j ≤ K → ∃ i, 1 ≤ i ∧ a i = p^j*b) →
    ∀ m : ℕ, 1 < m → ∃ n, 1 ≤ n ∧ m ≤ a n ∧ m.primeFactors = (a n).primeFactors

theorem main : H1 → H2 → H3 → OMA.R_oeis_a338338_R1.H2 := by
  intro power support exactSupport a valid greedy m hm
  by_cases one : m = 1
  · have le := greedy 1 le_rfl 1 Nat.zero_lt_one (by omega) (by omega) (by omega)
    exact ⟨1,le_rfl,by have := valid.1 1 le_rfl; omega⟩
  have recurrent := power a valid greedy
  have chains := power_chains valid recurrent (support a valid greedy)
  obtain ⟨n,hn,le,eq⟩ := exactSupport a valid greedy recurrent chains m (by omega)
  rcases le.eq_or_lt with h | h
  · exact ⟨n,hn,h.symm⟩
  · obtain ⟨i,hi,_,hit⟩ := support a valid greedy n m hn hm h eq
    exact ⟨i,hi,hit⟩

end OMA.R_oeis_a338338_R1_H2_R1
