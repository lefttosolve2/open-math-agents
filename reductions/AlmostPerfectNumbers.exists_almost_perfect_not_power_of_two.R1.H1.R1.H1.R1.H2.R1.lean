import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1

-- Credit: @ledester
/- An odd square solution must avoid every divisor whose abundancy
is at least 4/3. Use four explicit obstructions and the mod 32 condition
to separate the two possible small-prime patterns. -/
namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1
open scoped ArithmeticFunction.sigma
open Finset

/-- With 5 present, the other prime divisors are at least 17. -/
def H1 : Prop := ∀ s : ℕ, Odd s → 1 < s → 3 ≤ (s^2).primeFactors.card →
    5 ∣ s → ¬ 3 ∣ s → ¬ 7 ∣ s → ¬ 11 ∣ s → ¬ 13 ∣ s →
    σ 1 (s^2) % 160 = 33 → 1 + 3 * σ 1 (s^2) ≠ 4*s^2

/-- Without 5, at least one of 7, 11 and 13 must also be absent. -/
def H2 : Prop := ∀ s : ℕ, Odd s → 1 < s → 3 ≤ (s^2).primeFactors.card →
    ¬ 5 ∣ s → ¬ 3 ∣ s → ¬ 1001 ∣ s →
    σ 1 (s^2) % 32 = 1 → 1 + 3 * σ 1 (s^2) ≠ 4*s^2

section Proof

private theorem obstruction {s d : ℕ} (hs : 1 < s)
    (eq : 1 + 3 * σ 1 (s^2) = 4*s^2)
    (large : 4*d^2 ≤ 3 * σ 1 (d^2)) : ¬ d ∣ s := by
  intro hd
  obtain ⟨k,hk⟩ := pow_dvd_pow_of_dvd hd 2
  have hpos : 0 < s^2 := by positivity
  have kp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hpos : 0 < d^2*k)
  have sub : ((d^2).divisors.image (fun x => x*k)) ⊆ (s^2).divisors := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply Nat.mem_divisors.mpr
    exact ⟨hk.symm ▸ (Nat.mul_dvd_mul (Nat.mem_divisors.mp hx).1 (dvd_refl k)),hpos.ne'⟩
  have bound : σ 1 (d^2) * k ≤ σ 1 (s^2) := by
    rw [ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply,sum_mul]
    have he := sum_le_sum_of_subset (f := fun x : ℕ => x) sub
    rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right kp e)] at he
    exact he
  have bad : 4*s^2 ≤ 3 * σ 1 (s^2) := by
    calc
      _ = 4*d^2*k := by rw [hk]; ring
      _ ≤ 3 * σ 1 (d^2)*k := Nat.mul_le_mul_right _ large
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ bound
  omega

private theorem sqSigma {p : ℕ} (hp : p.Prime) :
    σ 1 (p^2) = 1+p+p^2 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [sum_range_succ]

private theorem pairSigma (p q : ℕ) (h : Nat.Coprime (p^2) (q^2)) :
    σ 1 ((p*q)^2) = σ 1 (p^2) * σ 1 (q^2) := by
  rw [mul_pow,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]

theorem main : H1 → H2 →
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1.H2 := by
  intro a b m odd hm sq card eq
  obtain ⟨s,rfl⟩ := sq
  rw [← pow_two] at odd hm card eq
  have hs : 1 < s := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have os : Odd s := by
    rw [pow_two] at odd
    exact (Nat.odd_mul.mp odd).1
  have e : 1 + 3 * σ 1 (s^2) = 4*s^2 := by norm_num at eq; omega
  have h3 : ¬ 3 ∣ s := by
    intro h
    have : 3 ∣ s^2 := dvd_pow h (by decide)
    omega
  have mod8 : s^2 % 8 = 1 := by
    rw [pow_two,Nat.mul_mod]
    have h : s%8 = 1 ∨ s%8 = 3 ∨ s%8 = 5 ∨ s%8 = 7 := by
      obtain ⟨k,hk⟩ := os
      omega
    rcases h with h|h|h|h <;> rw [h]
  have mod32 : σ 1 (s^2) % 32 = 1 := by omega
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  by_cases h5 : 5 ∣ s
  · have d5 : 5 ∣ s^2 := dvd_pow h5 (by decide)
    refine a s os hs card h5 h3 ?_ ?_ ?_ (by omega) e
    · intro h
      apply obstruction hs e (d := 5*7) _ ((by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5 h)
      rw [pairSigma 5 7 (by decide),sqSigma p5,sqSigma p7]
      decide
    · intro h
      apply obstruction hs e (d := 5*11) _ ((by decide : Nat.Coprime 5 11).mul_dvd_of_dvd_of_dvd h5 h)
      rw [pairSigma 5 11 (by decide),sqSigma p5,sqSigma p11]
      decide
    · intro h
      apply obstruction hs e (d := 5*13) _ ((by decide : Nat.Coprime 5 13).mul_dvd_of_dvd_of_dvd h5 h)
      rw [pairSigma 5 13 (by decide),sqSigma p5,sqSigma p13]
      decide
  · refine b s os hs card h5 h3 (obstruction hs e ?_) mod32 e
    rw [show (1001:ℕ) = 7*11*13 by decide]
    rw [pairSigma (7*11) 13 (by decide),pairSigma 7 11 (by decide),
      sqSigma p7,sqSigma p11,sqSigma p13]
    decide

end Proof
end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1_H2_R1

