import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1

/-- The chains left after removing those reached from small Mersenne primes
have total abundancy at most the large-prime tail in Graham's Lemma 3. -/
def H1 : Prop :=
  ∀ (S T : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (∃ k : ℕ, (∏ p ∈ S, (p + 1)) ∣ 2 ^ k * S.prod id) →
    (∀ p ∈ S, p ∈ T ↔ (∃ q ∈ S, q ≤ 127 ∧ (∃ j : ℕ, q + 1 = 2 ^ j) ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ x ∣ y + 1) q p)) →
    3071 * (∏ p ∈ S \ T, (p + 1)) ≤ 3072 * (S \ T).prod id

/-- The congruence cases for the dyadic numerator bound the contribution
from chains starting at 3, 7, 31 and 127 in a deficient odd part. -/
def H2 : Prop :=
  ∀ (a : ℕ) (S T : Finset ℕ), 10 ≤ a → (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    (∃ k : ℕ, (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) ∣ 2 ^ k * S.prod id) →
    (∏ p ∈ S, (p + 1)) < 2 * S.prod id →
    T ⊆ S → (∀ p ∈ S, p ∈ T ↔ (∃ q ∈ S, q ≤ 127 ∧ (∃ j : ℕ, q + 1 = 2 ^ j) ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ x ∣ y + 1) q p)) →
    1000 * (∏ p ∈ T, (p + 1)) ≤ 1997 * T.prod id

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro tail small a S ha hp he
  let T := S.filter (fun p => (∃ q ∈ S, q ≤ 127 ∧ (∃ j : ℕ, q + 1 = 2 ^ j) ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ x ∣ y + 1) q p))
  have sub : T ⊆ S := Finset.filter_subset _ _
  have mem : ∀ p ∈ S, p ∈ T ↔ (∃ q ∈ S, q ≤ 127 ∧ (∃ j : ℕ, q + 1 = 2 ^ j) ∧
        Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ x ∣ y + 1) q p) := by
    intro p h
    simp [T, h]
  have pos : 0 < ∏ p ∈ S, (p + 1) := Finset.prod_pos (by intros; positivity)
  have deficient : (∏ p ∈ S, (p + 1)) < 2 * S.prod id := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (2 ^ a) h]
  have dv : (2 ^ a + 1) * (∏ p ∈ S, (p + 1)) ∣ 2 ^ (a+1) * S.prod id := by
    rw [he, pow_succ]
    exact dvd_of_eq (by ring)
  have ht := tail S T hp ⟨a+1, dvd_trans (dvd_mul_left _ _) dv⟩ mem
  have hs := small a S T ha hp ⟨a+1, dv⟩ deficient sub mem
  have bound := Nat.mul_le_mul ht hs
  have total : 3071000 * (∏ p ∈ S, (p+1)) ≤ 6134784 * S.prod id := by
    rw [← Finset.prod_sdiff sub (f := fun p => p+1), ← Finset.prod_sdiff sub (f := id)]
    nlinarith only [bound]
  have power : (1024 : ℕ) ≤ 2 ^ a := (Nat.pow_le_pow_right (by decide) ha : 2 ^ 10 ≤ 2 ^ a)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le power
  rw [hd] at he
  nlinarith only [he, total, pos, Nat.mul_le_mul_left d deficient.le]

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1
