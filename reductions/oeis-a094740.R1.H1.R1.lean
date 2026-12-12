import OMAReductions.R_oeis_a094740_R1

-- Reduction oeis-a094740.R1.H1.R1 of step oeis-a094740.R1.H1
-- Credit: @theopavlove

namespace OMA.R_oeis_a094740_R1_H1_R1

/-!
Separate Gauss's squarefree formula from two local counting problems.
For the latter we only need the lower estimate at the first step and
the three-term relation at subsequent steps. No class number at a
nonfundamental discriminant is needed.
-/

/-- Gauss's count only at squarefree inputs not excluded by the local obstruction. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Squarefree m → m % 8 ≠ 7 →
  let D := if m % 4 = 3 then m else 4*m
  let forms := {q : ℤ × ℤ × ℤ | 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧
    ((|q.2.1| = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    q.2.1^2 - 4*q.1*q.2.2 = -(D : ℤ) ∧
    Int.gcd q.1 (Int.gcd q.2.1 q.2.2 : ℤ) = 1}
  let R := fun n : ℕ => {q : ℤ × ℤ × ℤ |
    (n : ℤ) = q.1^2 + q.2.1^2 + q.2.2^2}.ncard
  (if m = 1 then 2 else if m = 3 then 3 else 1) * R m =
    (if m % 8 = 3 then 24 else 12) * forms.ncard

/-- First step on an odd prime-square progression. -/
def H2 : Prop :=
  let R := fun n : ℕ => {q : ℤ × ℤ × ℤ |
    (n : ℤ) = q.1^2 + q.2.1^2 + q.2.2^2}.ncard
  ∀ p n : ℕ, p.Prime → Odd p → 0 < n → ¬ p^2 ∣ n → p * R n ≤ R (p^2*n)

/-- Away from the first step the character term of the Hecke relation vanishes. -/
def H3 : Prop :=
  let R := fun n : ℕ => {q : ℤ × ℤ × ℤ |
    (n : ℤ) = q.1^2 + q.2.1^2 + q.2.2^2}.ncard
  ∀ p n : ℕ, p.Prime → Odd p → 0 < n →
    R (p^2*(p^2*n)) + p * R n = (p+1) * R (p^2*n)

theorem growth (R : ℕ → ℕ)
    (initial : ∀ p n : ℕ, p.Prime → Odd p → 0 < n → ¬ p^2 ∣ n → p * R n ≤ R (p^2*n))
    (next : ∀ p n : ℕ, p.Prime → Odd p → 0 < n →
      R (p^2*(p^2*n)) + p * R n = (p+1) * R (p^2*n))
    (m f : ℕ) (hm : 0 < m) (hf : Odd f) : f * R m ≤ R (f^2*m) := by
  have step (p : ℕ) (hp : p.Prime) (ho : Odd p) (n : ℕ) (hn : 0 < n) :
      p * R n ≤ R (p^2*n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases d : p^2 ∣ n
      · obtain ⟨t,rfl⟩ := d
        have ht : 0 < t := Nat.pos_of_mul_pos_left hn
        have lt : t < p^2*t := by
          have := hp.two_le
          exact lt_mul_of_one_lt_left ht (by nlinarith)
        have a := ih t lt ht
        have b := next p t hp ho ht
        rw [add_mul, one_mul] at b
        omega
      · exact initial p n hp ho hn d
  induction f using Nat.strong_induction_on with
  | h f ih =>
    by_cases one : f = 1
    · simp [one]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨t,rfl⟩ := d
    have ho := hf.of_dvd_nat (dvd_mul_right p t)
    have ht := hf.of_dvd_nat (dvd_mul_left t p)
    have pos : 0 < t := by obtain ⟨j,hj⟩ := ht; omega
    have lower := ih t (lt_mul_of_one_lt_left pos hp.one_lt) ht
    rw [mul_pow, mul_assoc, mul_assoc]
    exact (Nat.mul_le_mul_left p lower).trans (step p hp ho _ (by positivity))

private theorem forms_info (m : ℕ) (hm : 0 < m) :
    let D := if m % 4 = 3 then m else 4*m
    let S := {q : ℤ × ℤ × ℤ | 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧
    ((|q.2.1| = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    q.2.1^2 - 4*q.1*q.2.2 = -(D : ℤ) ∧
    Int.gcd q.1 (Int.gcd q.2.1 q.2.2 : ℤ) = 1}
    0 < S.ncard ∧ ((m = 1 ∨ m = 3) → S.ncard = 1) := by
  intro D S
  have bounds (a b c : ℤ) (h : (a,b,c) ∈ S) :
      0 < a ∧ -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧ 3*a^2 ≤ (D:ℤ) ∧ c ≤ (D:ℤ) := by
    obtain ⟨ha,hb,hc,_,he,_⟩ := h
    change |b| ≤ a at hb
    change a ≤ c at hc
    change 0 < a at ha
    change b^2 - 4*a*c = -(D:ℤ) at he
    obtain ⟨lo,hi⟩ := abs_le.mp hb
    have sq : b^2 ≤ a^2 := by nlinarith
    refine ⟨ha,lo,hi,hc,?_,?_⟩
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ c by omega)]
  have fin : S.Finite := by
    apply ((Set.finite_Icc (-(D:ℤ)) (D:ℤ)).prod
      ((Set.finite_Icc (-(D:ℤ)) (D:ℤ)).prod (Set.finite_Icc (-(D:ℤ)) (D:ℤ)))).subset
    rintro ⟨a,b,c⟩ h
    obtain ⟨_,_,_,_,_,_⟩ := bounds a b c h
    simp only [Set.mem_prod, Set.mem_Icc]
    omega
  have principal : S.Nonempty := by
    by_cases t : m % 4 = 3
    · refine ⟨(1,1,(↑(m / 4) : ℤ)+1), ?_⟩
      simp [S, D, t]
      omega
    · refine ⟨(1,0,(m:ℤ)), ?_⟩
      simp [S, D, t]
      omega
  refine ⟨(Set.ncard_pos fin).mpr principal, ?_⟩
  intro special
  have d : (D:ℤ) = 4 ∨ (D:ℤ) = 3 := by
    rcases special with rfl | rfl <;> norm_num [D]
  apply Set.ncard_eq_one.mpr
  refine ⟨(1,4-(D:ℤ),1), ?_⟩
  have single : ∀ q ∈ S, q = (1,4-(D:ℤ),1) := by
    rintro ⟨a,b,c⟩ h
    obtain ⟨ha,lo,hi,hc,sq,_⟩ := bounds a b c h
    have a1 : a = 1 := by nlinarith [show (D:ℤ) ≤ 4 by omega]
    obtain ⟨_,_,_,sign,eq,_⟩ := h
    change (|b| = a ∨ a = c) → 0 ≤ b at sign
    change b^2 - 4*a*c = -(D:ℤ) at eq
    subst a
    have b0 : 0 ≤ b := by
      by_contra! neg
      exact neg.not_ge (sign (.inl (by rw [abs_of_neg neg]; omega)))
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
      norm_num at eq ⊢ <;> omega
  exact Set.Subset.antisymm (fun q h => Set.mem_singleton_iff.mpr (single q h))
    (Set.singleton_subset_iff.mpr (by obtain ⟨q,h⟩ := principal; rwa [← single q h]))

private theorem obstruct (m f : ℕ) (bad : m % 8 = 7) (hf : Odd f) :
    {q : ℤ × ℤ × ℤ | ((f^2*m : ℕ) : ℤ) = q.1^2 + q.2.1^2 + q.2.2^2}.ncard = 0 := by
  suffices h : {q : ℤ × ℤ × ℤ | ((f^2*m : ℕ) : ℤ) = q.1^2 + q.2.1^2 + q.2.2^2} = ∅ by
    rw [h, Set.ncard_empty]
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨a,b,c⟩ h
  change ((f^2*m : ℕ) : ℤ) = a^2+b^2+c^2 at h
  have eq := congrArg (fun z : ℤ => (z : ZMod 8)) h
  push_cast at eq
  have mm : (m : ZMod 8) = 7 := by
    have l : m = 8*(m/8)+7 := by omega
    rw [l]
    push_cast
    rw [show (8:ZMod 8) = 0 by decide, zero_mul, zero_add]
  obtain ⟨k,rfl⟩ := hf
  push_cast at eq
  have sq : ∀ k : ZMod 8, (2*k+1)^2 = 1 := by decide
  rw [mm, sq, one_mul] at eq
  exact (show ∀ x y z : ZMod 8, 7 ≠ x^2+y^2+z^2 by decide) _ _ _ eq

theorem main : H1 → H2 → H3 → OMA.R_oeis_a094740_R1.H1 := by
  intro base first next m f hm hs hf
  let R := fun n : ℕ => {q : ℤ × ℤ × ℤ |
    (n : ℤ) = q.1^2 + q.2.1^2 + q.2.2^2}.ncard
  let D := if m % 4 = 3 then m else 4*m
  let S := {q : ℤ × ℤ × ℤ | 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧
    ((|q.2.1| = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    q.2.1^2 - 4*q.1*q.2.2 = -(D : ℤ) ∧
    Int.gcd q.1 (Int.gcd q.2.1 q.2.2 : ℤ) = 1}
  let G : ℕ := if m % 8 = 7 then 0 else if m % 8 = 3 then 24 else 12
  let U : ℕ := if m = 1 then 2 else if m = 3 then 3 else 1
  change 0 < S.ncard ∧ ((m = 1 ∨ m = 3) → S.ncard = 1) ∧
    G * S.ncard * f ≤ U * R (f^2*m) ∧ (f = 1 → U * R (f^2*m) = G * S.ncard) ∧
    (G = 0 → R (f^2*m) = 0)
  obtain ⟨pos,exception⟩ := forms_info m hm
  refine ⟨pos,exception,?_⟩
  by_cases bad : m % 8 = 7
  · have z : R (f^2*m) = 0 := obstruct m f bad hf
    simp [z,G,bad]
  · have e : U * R m = G * S.ncard := by
      dsimp only [G]
      rw [if_neg bad]
      exact base m hm hs bad
    refine ⟨?_,?_,?_⟩
    · rw [← e, mul_assoc, mul_comm (R m) f]
      exact Nat.mul_le_mul_left _ (growth R first next m f hm hf)
    · rintro rfl
      simpa using e
    · by_cases h : m % 8 = 3 <;> simp [G,bad,h]

end OMA.R_oeis_a094740_R1_H1_R1
