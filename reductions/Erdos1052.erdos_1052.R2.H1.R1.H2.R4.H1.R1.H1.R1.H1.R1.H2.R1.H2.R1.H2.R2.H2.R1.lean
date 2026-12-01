import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    min k n.primeFactors.card ≤ C

def H2 : Prop :=
  ∀ C : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ C}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro tradeoff finiteCount q
  obtain ⟨C, hc⟩ := tradeoff q
  let F := (finiteCount C).toFinset
  refine ⟨max C (F.sup (fun n => n.factorization q)), ?_⟩
  intro n hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv p hp _ _ _ hd
  have hm := hc n hn hs hr ha hq ho hk hx hy hv
  have cap : n.factorization q ≤ max C (F.sup (fun m => m.factorization q)) := by
    rcases le_total (n.factorization q) n.primeFactors.card with h | h
    · rw [min_eq_left h] at hm
      exact hm.trans (le_max_left _ _)
    · rw [min_eq_right h] at hm
      have mem : n ∈ F := (finiteCount C).mem_toFinset.mpr ⟨hn, hm⟩
      exact (Finset.le_sup (f := fun m : ℕ => m.factorization q) mem).trans (le_max_right _ _)
  have term := Finset.single_le_sum (f := fun t : ℕ => (t + 1).factorization q)
    (fun t _ => Nat.zero_le _) hp
  have large := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp hd
  change max C (F.sup (fun m => m.factorization q)) + 1 ≤ (p + 1).factorization q at large
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1
