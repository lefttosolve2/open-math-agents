import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H2_R2

/-! Partition first exponents by the length of a longest divisibility chain below them. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H2_R2_H1_R1

/-- Bound the length of divisibility chains of first exponents. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    let e := n.factorization q
    let W := fun p d : ℕ => d ∈ e.divisors ∧ Odd (e / d) ∧
      2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1
    ∀ S : Finset ℕ, (∀ d ∈ S, ∃ p ∈ n.primeFactors, p ≠ 2 ∧ W p d ∧ ∀ t < d, ¬ W p t) →
      (∀ a ∈ S, ∀ b ∈ S, a ∣ b ∨ b ∣ a) → S.card ≤ K

/-- Bound families of pairwise incomparable first exponents. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    let e := n.factorization q
    let W := fun p d : ℕ => d ∈ e.divisors ∧ Odd (e / d) ∧
      2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1
    ∀ S : Finset ℕ, (∀ d ∈ S, ∃ p ∈ n.primeFactors, p ≠ 2 ∧ W p d ∧ ∀ t < d, ¬ W p t) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ a ∣ b) → S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨L, hL⟩ ⟨B, hB⟩
  refine ⟨(L + 1) * B, fun n hn q hq => ?_⟩
  let e := n.factorization q
  let W := fun p d : ℕ => d ∈ e.divisors ∧ Odd (e / d) ∧
    2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1
  let D := e.divisors.filter (fun d => ∃ p ∈ n.primeFactors, p ≠ 2 ∧ W p d ∧
    ∀ t < d, ¬ W p t)
  change D.card ≤ _
  have witnesses (S : Finset ℕ) (hs : S ⊆ D) (d : ℕ) (hd : d ∈ S) :=
    (Finset.mem_filter.mp (hs hd)).2
  let chains := fun d : ℕ => D.powerset.filter (fun S =>
    (∀ a ∈ S, a ∣ d) ∧ (∀ a ∈ S, ∀ b ∈ S, a ∣ b ∨ b ∣ a))
  let rank := fun d : ℕ => (chains d).sup Finset.card
  have bounded (d : ℕ) : rank d ≤ L := by
    apply Finset.sup_le
    intro S hS
    obtain ⟨hsub, _, hchain⟩ := Finset.mem_filter.mp hS
    exact hL n hn q hq S (witnesses S (Finset.mem_powerset.mp hsub)) hchain
  have grows {a b : ℕ} (hb : b ∈ D) (hab : a ∣ b) (hne : a ≠ b) :
      rank a < rank b := by
    have hnon : (chains a).Nonempty := ⟨∅, by simp [chains]⟩
    obtain ⟨S, hS, hmax⟩ := Finset.exists_mem_eq_sup (s := chains a) hnon Finset.card
    obtain ⟨hsub, hdiv, hchain⟩ := Finset.mem_filter.mp hS
    have hbs : b ∉ S := fun h => hne (Nat.dvd_antisymm hab (hdiv b h))
    have hins : insert b S ∈ chains b := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hb (Finset.mem_powerset.mp hsub)), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact dvd_refl _
        · exact (hdiv x hx).trans hab
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with hxb | hxs
        · rw [hxb]
          rcases Finset.mem_insert.mp hy with hyb | hys
          · rw [hyb]
            exact Or.inl (dvd_refl _)
          · exact Or.inr ((hdiv y hys).trans hab)
        · rcases Finset.mem_insert.mp hy with hyb | hys
          · rw [hyb]
            exact Or.inl ((hdiv x hxs).trans hab)
          · exact hchain x hxs y hys
    have hh : (insert b S).card ≤ rank b := Finset.le_sup hins
    rw [Finset.card_insert_of_notMem hbs] at hh
    change (chains a).sup Finset.card < _
    omega
  let F := fun i : ℕ => D.filter (fun d => rank d = i)
  let I := Finset.range (L + 1)
  have cover : D ⊆ I.biUnion F := by
    intro d hd
    exact Finset.mem_biUnion.mpr ⟨rank d, Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded d)),
      Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
  apply (Finset.card_le_card cover).trans
  have hf (i : ℕ) : (F i).card ≤ B := by
    apply hB n hn q hq (F i) (witnesses _ (Finset.filter_subset _ _))
    intro a ha b hb hne hab
    obtain ⟨_, hra⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbD, hrb⟩ := Finset.mem_filter.mp hb
    have hlt := grows hbD hab hne
    change rank a = i at hra
    change rank b = i at hrb
    omega
  simpa [I] using Finset.card_biUnion_le_card_mul I F B (fun i _ => hf i)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R1_H2_R1_H2_R2_H1_R1
