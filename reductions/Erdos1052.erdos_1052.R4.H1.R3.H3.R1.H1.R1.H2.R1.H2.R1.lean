import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H2_R1

/-! A divisibility rank partitions qualifying half-successors into primitive sets. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H2_R1_H2_R1

-- Uniform height of divisibility chains among the half-successors.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime →
    ∀ T : Finset ℕ, (∀ d ∈ T, d ∈ n.divisors ∧ q ∣ d ∧ ¬ d.Prime ∧
      d % 3 = 1 ∧ n.factorization (2 * d - 1) = 1) →
    (∀ x ∈ T, ∀ y ∈ T, x ∣ y ∨ y ∣ x) → T.card ≤ A

-- Uniform width of primitive sets among the same half-successors.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime →
    ∀ T : Finset ℕ, (∀ d ∈ T, d ∈ n.divisors ∧ q ∣ d ∧ ¬ d.Prime ∧
      d % 3 = 1 ∧ n.factorization (2 * d - 1) = 1) →
    (∀ x ∈ T, ∀ y ∈ T, x ∣ y → x = y) → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * (A + 1), fun n hn q hq => ?_⟩
  let S := n.divisors.filter (fun d => q ∣ d ∧ ¬ d.Prime ∧ d % 3 = 1 ∧
    n.factorization (2 * d - 1) = 1)
  change S.card ≤ _
  let C (d : ℕ) := S.powerset.filter (fun T =>
    (∀ x ∈ T, x ∣ d) ∧ (∀ x ∈ T, ∀ y ∈ T, x ∣ y ∨ y ∣ x))
  let rank (d : ℕ) := (C d).sup Finset.card
  have bounded d : rank d ≤ A := by
    apply Finset.sup_le
    intro T hT
    obtain ⟨hs, _, hc⟩ := Finset.mem_filter.mp hT
    exact hA n q hn hq T (fun x hx => Finset.mem_filter.mp
      (Finset.mem_powerset.mp hs hx)) hc
  have strict {x y : ℕ} (hy : y ∈ S) (hxy : x ∣ y) (hne : x ≠ y) :
      rank x < rank y := by
    have hempty : ∅ ∈ C x := by simp [C]
    obtain ⟨T, hT, ht⟩ := Finset.exists_mem_eq_sup (C x) ⟨_, hempty⟩ Finset.card
    obtain ⟨hs, hd, hc⟩ := Finset.mem_filter.mp hT
    have hnew : y ∉ T := fun h => hne (Nat.dvd_antisymm hxy (hd y h))
    have hi : insert y T ∈ C y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy (Finset.mem_powerset.mp hs)), ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact dvd_rfl
        · exact (hd a ha).trans hxy
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with hay | haT <;>
          rcases Finset.mem_insert.mp hb with hby | hbT
        · rw [hay, hby]
          exact Or.inl dvd_rfl
        · rw [hay]
          exact Or.inr ((hd b hbT).trans hxy)
        · rw [hby]
          exact Or.inl ((hd a haT).trans hxy)
        · exact hc a haT b hbT
    have hh := Finset.le_sup (f := Finset.card) hi
    rw [Finset.card_insert_of_notMem hnew] at hh
    exact lt_of_lt_of_le (by change (C x).sup Finset.card < T.card + 1; omega) hh
  apply (Finset.card_le_mul_card_image (f := rank) S B ?_).trans
  · apply Nat.mul_le_mul_left
    apply le_trans (Finset.card_le_card (t := Finset.range (A + 1)) ?_) (Finset.card_range _).le
    intro i hi
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded d))
  intro i _
  apply hB n q hn hq
  · intro d hd
    exact Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
  · intro x hx y hy hxy
    obtain ⟨_, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
    by_contra hne
    have hh := strict hy hxy hne
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H2_R1_H2_R1
