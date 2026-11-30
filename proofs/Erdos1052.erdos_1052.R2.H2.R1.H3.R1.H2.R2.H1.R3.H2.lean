import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R3

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1.R3.H2`

Lower-bounds `(∏ p ∈ P, (1 + p ^ e p)).factorization 3` by the count of bases `p ∈ P`
with `p % 3 = 2` and `Odd (e p)`.
-/

open scoped BigOperators Classical

private lemma pow_two_mul_mod_three_of_two {p : ℕ} (hp : p % 3 = 2) (k : ℕ) :
    (p ^ (2 * k)) % 3 = 1 := by
  have h4 : (2 ^ 2) % 3 = 1 := rfl
  rw [Nat.pow_mod, hp, pow_mul, Nat.pow_mod, h4, one_pow]; rfl

private lemma three_dvd_one_add_pow {p e : ℕ} (hp : p % 3 = 2) (he : Odd e) :
    3 ∣ 1 + p ^ e := by
  rcases he with ⟨k, rfl⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, pow_succ, Nat.mul_mod, pow_two_mul_mod_three_of_two hp k, hp]

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R3.H2 := by
  intro P e
  let F := P.filter (fun p => p % 3 = 2 ∧ Odd (e p))
  have hnz : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun _ _ => by positivity
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
  calc F.card
      = ∑ _p ∈ F, 1 := by simp
    _ ≤ ∑ p ∈ F, (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, hp2, hodd⟩ := Finset.mem_filter.mp hp
        exact Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by positivity)
          (three_dvd_one_add_pow hp2 hodd)
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ P)
