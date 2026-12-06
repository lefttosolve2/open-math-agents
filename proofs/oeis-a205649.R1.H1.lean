import OMAReductions.R_oeis_a205649_R1

-- Step oeis-a205649.R1.H1
/-! A single twin-prime pair suffices for every `B ≤ 28`: `p = 24159191039` and `p + 2` are prime (odd trial
division up to `√(p + 2)`, run by the kernel) and their binary expansions differ in `29` places. -/
namespace OMA.P_oeis_a205649_R1_H1

/-- Odd trial division from `m` upward, stopping once `m * m` exceeds `p` (`f` is fuel). -/
def tdu (p : ℕ) : ℕ → ℕ → Bool
  | 0, m => decide (p < m * m)
  | f + 1, m => decide (p < m * m) || (p % m != 0 && tdu p f (m + 2))

/-- Trial-division primality test: `2`, or odd with no odd divisor `m ≥ 3` with `m * m ≤ p`. -/
def tpu (p : ℕ) : Bool := p == 2 || (decide (2 ≤ p) && p % 2 != 0 && tdu p 80000 3)

theorem tdu_spec (p : ℕ) : ∀ f m, tdu p f m = true → ∀ k, m ≤ k → k % 2 = m % 2 → k * k ≤ p →
    p % k ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro m h k hk _ hkk
    simp only [tdu, decide_eq_true_eq] at h
    nlinarith
  | succ f ih =>
    intro m h k hk hpar hkk
    simp only [tdu, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨hm, h⟩
    · nlinarith
    · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact hm
      · exact ih (m + 2) h k (by omega) (by omega) hkk

theorem prime_of_tpu (p : ℕ) (h : tpu p = true) : p.Prime := by
  simp only [tpu, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at h
  rcases h with rfl | ⟨⟨h2, hodd⟩, ht⟩
  · exact Nat.prime_two
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun k hk2 hkle hdvd => ?_⟩
  have hkk : k * k ≤ p := Nat.le_sqrt.mp hkle
  have hpk : p % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rcases Nat.mod_two_eq_zero_or_one k with he | ho
  · exact hodd (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero he) hdvd))
  · exact tdu_spec p 80000 3 ht k (by omega) (by omega) hkk hpk


/-- Binary digits with explicit fuel (structural recursion, evaluable by the kernel). -/
def digF : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 2) :: digF fuel (n / 2)

theorem digF_eq_digits : ∀ fuel n : ℕ, n < 2 ^ fuel → digF fuel n = Nat.digits 2 n := by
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
    · have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at hn
        omega
      rw [digF, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih (n / 2) hlt]

theorem hp : tpu 24159191039 = true := by decide +kernel

theorem hp2 : tpu 24159191041 = true := by decide +kernel

theorem hxor : 24159191039 ^^^ 24159191041 < 2 ^ 40 ∧
    28 < (digF 40 (24159191039 ^^^ 24159191041)).sum := by decide +kernel

end OMA.P_oeis_a205649_R1_H1

theorem OMA.solution : OMA.R_oeis_a205649_R1.H1 := by
  intro B hB
  refine ⟨24159191039, OMA.P_oeis_a205649_R1_H1.prime_of_tpu _ OMA.P_oeis_a205649_R1_H1.hp,
    OMA.P_oeis_a205649_R1_H1.prime_of_tpu _ OMA.P_oeis_a205649_R1_H1.hp2, ?_⟩
  unfold OMA.S_oeis_a205649.hammingDist2
  rw [← OMA.P_oeis_a205649_R1_H1.digF_eq_digits 40 _ OMA.P_oeis_a205649_R1_H1.hxor.1]
  have := OMA.P_oeis_a205649_R1_H1.hxor.2
  omega
