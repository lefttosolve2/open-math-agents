import OMAReductions.R_oeis_a338338_R1_H2_R1

/-!
# Recurrence of all prime powers

Suppose a power B of p divides no term. Whenever p may appear, multiplying
an admissible divisor of the current term by B makes an unused candidate.
Consequently a prime larger than B cannot first enter a run at such a step.
At the end of three consecutive such steps all prime factors are at most B,
since a prime cannot occur four times in a row. Multiplying the gcd with B!
by B then bounds the term. These three-step windows occur arbitrarily late,
contradicting the injectivity of the sequence.
-/

namespace PrimeRuns
open OMA.S_oeis_a338338 OMA.R_oeis_a338338_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ce0bb038571b8ff573cf09d6765a983ab676c87/proofs/oeis-a338619.lean#L335-L349 (via LTS Wiki)
private theorem escape {a : ℕ → ℕ} (hV : Valid a) (B : ℕ) :
    ∃ N, ∀ i, N ≤ i → 1 ≤ i → B < a i := by
  let S : Set ℕ := {i | 1 ≤ i ∧ a i ≤ B}
  have hBound : (a '' S).Finite := (Finset.range (B+1)).finite_toSet.subset (by
    rintro _ ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2))
  have hf : S.Finite := hBound.of_finite_image (by
    intro i hi j hj hij
    exact hV.2.1 hi.1 hj.1 hij)
  obtain ⟨M, hM⟩ := hf.bddAbove
  refine ⟨M+1, ?_⟩
  intro i hi hi'
  by_contra! h
  have hb : i ≤ M := hM (show i ∈ S from ⟨hi', h⟩)
  omega

private def blocked (a : ℕ → ℕ) (p n : ℕ) : Prop :=
  4 ≤ n ∧ p ∣ a (n-1) ∧ p ∣ a (n-2) ∧ p ∣ a (n-3)

private theorem window {a : ℕ → ℕ} (h : Valid a) {p : ℕ} (hp : p.Prime) (L : ℕ) :
    ∃ j, L ≤ j ∧ ¬ blocked a p j ∧ ¬ blocked a p (j+1) ∧ ¬ blocked a p (j+2) := by
  by_cases hit : ∃ b, L ≤ b ∧ b ≤ L+2 ∧ blocked a p b
  · obtain ⟨b,hb,_,four,first,second,third⟩ := hit
    have absent := must_stop h hp four first second third
    exact ⟨b+1,by omega,fun h₁ => absent (by simpa using h₁.2.1),
      fun h₂ => absent (by simpa using h₂.2.2.1),
      fun h₃ => absent (by simpa using h₃.2.2.2)⟩
  · exact ⟨L,le_rfl,fun h => hit ⟨L,by omega,by omega,h⟩,
      fun h => hit ⟨L+1,by omega,by omega,h⟩, fun h => hit ⟨L+2,by omega,by omega,h⟩⟩

theorem recurrent : H1 := by
  classical
  intro a valid greedy p hp e L
  by_contra! missing
  let M := (Finset.range L).sup a
  let B := p^(e+M+1)
  have bp : 0 < B := pow_pos hp.pos _
  have big : M < B := by
    calc M < 2^M := Nat.lt_two_pow_self
      _ ≤ p^M := Nat.pow_le_pow_left hp.two_le _
      _ ≤ B := Nat.pow_le_pow_right hp.pos (by omega)
  have noB (i : ℕ) (hi : 1 ≤ i) : ¬ B ∣ a i := by
    intro h
    by_cases early : i < L
    · have le : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr early)
      have := Nat.le_of_dvd (valid.1 i hi) h
      omega
    · exact missing i hi (by omega) ((pow_dvd_pow p (by omega : e ≤ e+M+1)).trans h)
  have bound (n d : ℕ) (hn : 1 ≤ n) (ok : ¬ blocked a p n) (dd : d ∣ a n)
      (covers : ∀ q : ℕ, q.Prime → 2 ≤ n → q ∣ a (n-1) → q ∣ a n → q ∣ d) :
      a n ≤ B*d := by
    have dp := Nat.pos_of_dvd_of_pos dd (valid.1 n hn)
    apply greedy n hn (B*d) (Nat.mul_pos bp dp)
    · intro i hi _ hi'
      exact noB i hi (hi' ▸ dvd_mul_right B d)
    · intro q hq two prev short
      exact dvd_mul_of_dvd_right (covers q hq two prev (must_follow valid hq two prev short)) B
    · intro q hq four h₁ h₂ h₃ div
      rcases hq.dvd_mul.mp div with factor | factor
      · have same := (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow factor)
        rcases same with one | rfl
        · exact hq.ne_one one
        · exact ok ⟨four,h₁,h₂,h₃⟩
      · exact must_stop valid hq four h₁ h₂ h₃ (factor.trans dd)
  have backward (n q : ℕ) (hn : 1 ≤ n) (ok : ¬ blocked a p n)
      (prime : q.Prime) (large : B < q) (div : q ∣ a n) : q ∣ a (n-1) := by
    by_contra fresh
    obtain ⟨t,ht⟩ := div
    have tp : 0 < t := by have := valid.1 n hn; by_contra! z; simp [show t=0 by omega] at ht; omega
    have smaller := bound n t hn ok ⟨q,by simpa [Nat.mul_comm] using ht⟩ (by
      intro r hr _ prev now
      rw [ht] at now
      rcases hr.dvd_mul.mp now with factor | good
      · rcases (Nat.dvd_prime prime).mp factor with one | rfl
        · exact (hr.ne_one one).elim
        · exact (fresh prev).elim
      · exact good)
    rw [ht] at smaller
    exact (Nat.mul_lt_mul_of_pos_right large tp).not_ge smaller
  obtain ⟨N,above⟩ := escape valid (B*B.factorial)
  obtain ⟨j,hj,w₀,w₁,w₂⟩ := window valid hp (N+4)
  let n := j+2
  have hn : 4 ≤ n := by dsimp [n]; omega
  have small (q : ℕ) (prime : q.Prime) (factor : q ∣ a n) : q ≤ B := by
    by_contra! large
    have d₁ := backward (j+2) q (by omega) w₂ prime large factor
    have d₂ := backward (j+1) q (by omega) w₁ prime large (by simpa using d₁)
    have d₃ := backward j q (by omega) w₀ prime large (by simpa using d₂)
    exact must_stop valid prime hn d₁ (by simpa [n] using d₂) (by simpa [n] using d₃) factor
  let d := (a n).gcd B.factorial
  have smallTerm := bound n d (by omega) w₂ (Nat.gcd_dvd_left _ _) (by
    intro q hq _ _ div
    exact Nat.dvd_gcd div (Nat.dvd_factorial hq.pos (small q hq div)))
  have le : d ≤ B.factorial := Nat.le_of_dvd B.factorial_pos (Nat.gcd_dvd_right _ _)
  exact (above n (by dsimp [n]; omega) (by omega)).not_ge (smallTerm.trans (Nat.mul_le_mul_left B le))

end PrimeRuns

theorem OMA.solution : OMA.R_oeis_a338338_R1_H2_R1.H1 := PrimeRuns.recurrent
