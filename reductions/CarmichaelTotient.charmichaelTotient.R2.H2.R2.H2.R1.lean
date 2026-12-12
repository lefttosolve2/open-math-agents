import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2

-- Reduction CarmichaelTotient.charmichaelTotient.R2.H2.R2.H2.R1
-- Credit: @para1lel
namespace OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2_H2_R1

open Nat

/-- The exact finite divisor test for a single replacement. -/
def H1 : Prop :=
  ∀ (A B C : Finset ℕ), let S := insert 2 (A ∪ B ∪ C)
    (∀ p ∈ S, p.Prime) → 2 ∉ A → 2 ∉ B → 2 ∉ C →
    Disjoint A B → Disjoint A C → Disjoint B C →
    ((∀ (U : Finset ℕ) (P : ℕ), U ⊆ A → P.Prime →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) →
      (∀ r ∈ U, (P - 1).factorization r = 1 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ insert 2 A \ U, (P - 1).factorization r ≤ 1 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ B, (P - 1).factorization r ≤ 2 + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ C, (P - 1).factorization r ≤ 3 + ∑ p ∈ U, (p - 1).factorization r) → P ∈ S) ↔
    (∀ U ∈ A.powerset, (∀ p ∈ U, (p - 1).primeFactors ⊆ S) →
      ∀ d ∈ ((2 * (∏ p ∈ A, p) * (∏ p ∈ B, p^2) * (∏ p ∈ C, p^3)) * (∏ p ∈ U, (p - 1))).divisors,
      (d+1).Prime → (∀ r ∈ U, d.factorization r = 1 + ∑ p ∈ U, (p-1).factorization r) → d+1 ∈ S))

/-- A single maximal divisor family replaces the quantifier over all finite prime families. -/
def H2 : Prop :=
  ∀ (T A U : Finset ℕ) (k b : ℕ), (∀ p ∈ T, p.Prime) → (∀ p ∈ A, p.Prime) → 2 ∉ T → 2 ∉ A →
    Disjoint T A → U ⊆ T → 0 < k →
    let S := insert 2 (T ∪ A)
    let D := 2 ^ ((1 + ∑ p ∈ U, (p-1).factorization 2) / k) * ∏ r ∈ T, r
    (((D.divisors.filter (fun d => (d+1).Prime ∧ (∏ r ∈ U, r) ∣ d)).map
      ⟨Nat.succ, @Nat.succ.inj⟩ \ S).card ≤ b ↔
    ∀ F : Finset ℕ, (∀ P ∈ F, P.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ P-1 → r ∈ S) ∧
      (∀ r ∈ U, (P-1).factorization r = 1) ∧ (∀ r ∈ T \ U, (P-1).factorization r ≤ 1) ∧
      (∀ r ∈ A, ¬ r ∣ P-1) ∧ k * (P-1).factorization 2 ≤ 1 + ∑ p ∈ U, (p-1).factorization 2) →
      (F \ S).card ≤ b)

/-- Every finite support must fail at least one of the three finite divisor tests. -/
def H3 : Prop :=
  ¬ ∃ A B C : Finset ℕ, let S := insert 2 (A ∪ B ∪ C)
    let smooth := fun (U : Finset ℕ) => ∀ p ∈ U, (p-1).primeFactors ⊆ S
    let family := fun (T U : Finset ℕ) (k : ℕ) =>
      let D := 2 ^ ((1 + ∑ p ∈ U, (p-1).factorization 2) / k) * ∏ r ∈ T, r
      ((D.divisors.filter (fun d => (d+1).Prime ∧ (∏ r ∈ U, r) ∣ d)).map
        ⟨Nat.succ, @Nat.succ.inj⟩ \ S).card
    let anti := fun (U : Finset ℕ) => ∀ p ∈ U, ∀ r ∈ U, ¬ r ∣ p-1
    (∀ p ∈ S, p.Prime) ∧ 2 ∉ A ∧ 2 ∉ B ∧ 2 ∉ C ∧ Disjoint A B ∧ Disjoint A C ∧
    Disjoint B C ∧ C.Nonempty ∧ 3 ∈ B ∪ C ∧ 7 ∈ S ∧ 19 ∈ S ∧ 43 ∈ S ∧ 127 ∈ S ∧
    (∀ U ∈ A.powerset, smooth U →
      ∀ d ∈ ((2 * (∏ p ∈ A, p) * (∏ p ∈ B, p^2) * (∏ p ∈ C, p^3)) * (∏ p ∈ U, (p - 1))).divisors,
      (d+1).Prime → (∀ r ∈ U, d.factorization r = 1 + ∑ p ∈ U, (p-1).factorization r) → d+1 ∈ S) ∧
    (∀ U ∈ B.powerset, smooth U → anti U → family (B ∪ C) U 2 ≤ 1) ∧
    (∀ U ∈ C.powerset, smooth U → anti U → family C U 3 ≤ 2)

theorem main : H1 → H2 → H3 → OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2.H2 := by
  classical
  intro one many finite
  rintro ⟨A,B,C,hprime,ha,hb,hc,hab,hac,hbc,hne,h3,h7,h19,h43,h127,h1,h2,h4⟩
  let S := insert 2 (A ∪ B ∪ C)
  have hs {U : Finset ℕ} (h : ∀ p ∈ U, (p-1).primeFactors ⊆ S) (hu : U ⊆ S) :
      ∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p-1 → r ∈ S := by
    intro p hp r hr hd
    exact h p hp (Nat.mem_primeFactors.mpr ⟨hr,hd, by have := (hprime p (hu hp)).two_le; omega⟩)
  refine finite ⟨A,B,C,hprime,ha,hb,hc,hab,hac,hbc,hne,h3,h7,h19,h43,h127,
    (one A B C hprime ha hb hc hab hac hbc).mp h1, ?_, ?_⟩
  · intro U hU smooth anti
    have ub := Finset.mem_powerset.mp hU
    have hut : U ⊆ B ∪ C := ub.trans Finset.subset_union_left
    have he : insert 2 ((B ∪ C) ∪ A) = S := by simp [S, Finset.union_assoc, Finset.union_comm, Finset.union_left_comm]
    have inc : B ∪ C ⊆ S := by rw [← he]; exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
    have exc : A ⊆ S := by rw [← he]; exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
    have h := (many (B ∪ C) A U 2 1 (fun p hp => hprime p (inc hp)) (fun p hp => hprime p (exc hp)) (by simp [hb,hc]) ha
      (Finset.disjoint_union_left.mpr ⟨hab.symm,hac.symm⟩) hut (by decide)).mpr
    simp only [he] at h
    exact h (fun F => h2 U F ub (hs smooth (hut.trans inc)) anti)
  · intro U hU smooth anti
    have uc := Finset.mem_powerset.mp hU
    have he : insert 2 (C ∪ (A ∪ B)) = S := by simp [S, Finset.union_assoc, Finset.union_comm, Finset.union_left_comm]
    have inc : C ⊆ S := by rw [← he]; exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
    have exc : A ∪ B ⊆ S := by rw [← he]; exact Finset.subset_union_right.trans (Finset.subset_insert _ _)
    have h := (many C (A ∪ B) U 3 2 (fun p hp => hprime p (inc hp)) (fun p hp => hprime p (exc hp)) hc (by simp [ha,hb])
      (Finset.disjoint_union_right.mpr ⟨hac.symm,hbc.symm⟩) uc (by decide)).mpr
    simp only [he] at h
    exact h (fun F => h4 U F uc (hs smooth (uc.trans inc)) anti)

end OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2_H2_R1
