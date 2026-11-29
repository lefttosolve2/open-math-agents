import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Count only the strict jumps beyond doubling.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
          ∃ r : ℕ → Fin K, ∀ q ∈ S, ∀ p ∈ S,
            q % 3 = 1 → p % 3 = 1 → q < p → q ∣ p+1 →
              r q ≤ r p ∧ (2*q < p+1 → r q < r p)

-- Every doubling orbit from a good prime has an early missing term.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7 →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
          ∀ q ∈ S, q % 3 = 1 →
            ∃ i ≤ K, 2^i*(q-1)+1 ∉ S

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro jumps gaps c hc hm hn
  obtain ⟨J,hJ⟩ := jumps c hc hm hn
  obtain ⟨L,hL⟩ := gaps c hc hm hn
  refine ⟨J*(L+1), ?_⟩
  intro a ha
  dsimp only
  intro S hs sub primes eqn
  obtain ⟨r,hr⟩ := hJ a ha S hs sub primes eqn
  have gap := hL a ha S hs sub primes eqn
  let good := fun q => q ∈ S ∧ q % 3 = 1
  let d := fun q => if h : good q then Nat.find (gap q h.1 h.2) else 0
  have spec {q} (h : good q) : d q ≤ L ∧ 2^(d q)*(q-1)+1 ∉ S := by
    simpa only [d, dif_pos h] using Nat.find_spec (gap q h.1 h.2)
  have block {i j : ℕ} (h : i < j) (x : ℕ) :
      i*(L+1)+(L-d x) < j*(L+1) := by
    have m := Nat.mul_le_mul_right (L+1) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at m
    omega
  refine ⟨fun x => ⟨(r x).val*(L+1)+(L-d x), block (r x).isLt x⟩, ?_⟩
  intro q hq p hp gq gp lt dvd
  change (r q).val*(L+1)+(L-d q) < (r p).val*(L+1)+(L-d p)
  obtain ⟨mono,jump⟩ := hr q hq p hp gq gp lt dvd
  by_cases inc : r q < r p
  · exact lt_of_lt_of_le (block inc q) (Nat.le_add_right _ _)
  have same := le_antisymm mono (le_of_not_gt inc)
  rw [same]
  apply Nat.add_lt_add_left
  have small : p+1 ≤ 2*q := by by_contra! big; exact inc (jump big)
  obtain ⟨k,hk⟩ := dvd
  have two : k = 2 := by
    rcases k with _|_|k
    · simp at hk
    · simp at hk; omega
    · by_contra! ne
      have pos := (primes q hq).1.pos
      have m := Nat.mul_lt_mul_of_pos_left (show 2 < k+1+1 by omega) pos
      rw [Nat.mul_comm 2 q] at small
      omega
  have step : p-1 = 2*(q-1) := by rw [two] at hk; omega
  have qpos := (primes q hq).1.pos
  have Q : good q := ⟨hq,gq⟩
  have P : good p := ⟨hp,gp⟩
  obtain ⟨bd,miss⟩ := spec Q
  cases e : d q with
  | zero =>
    rw [e] at miss
    simp only [pow_zero, one_mul] at miss
    exact False.elim (miss (by rwa [show q-1+1=q by omega]))
  | succ n =>
    have m : 2^n*(p-1)+1 ∉ S := by
      rw [step, ← Nat.mul_assoc]
      simpa only [e, pow_succ] using miss
    have dn : d p ≤ n := by
      simp only [d, dif_pos P]
      exact Nat.find_min' (gap p P.1 P.2) ⟨by omega,m⟩
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
