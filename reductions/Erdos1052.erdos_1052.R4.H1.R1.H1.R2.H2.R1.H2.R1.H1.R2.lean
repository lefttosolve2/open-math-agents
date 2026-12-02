import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1

/-! Bound the number of first exponents by the product of divisibility height and width. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R2

def H1 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    let b := ordCompl[q] a
    let S := (Finset.range (b + 1)).filter (fun d => ∃ p ∈ m.primeFactors,
      p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p ∧
      p ∣ 1 + 2 ^ d ∧ ∀ e < d, ¬ p ∣ 1 + 2 ^ e)
    ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ∣ y ∨ y ∣ x) → T.card ≤ C

def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    let b := ordCompl[q] a
    let S := (Finset.range (b + 1)).filter (fun d => ∃ p ∈ m.primeFactors,
      p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p ∧
      p ∣ 1 + 2 ^ d ∧ ∀ e < d, ¬ p ∣ 1 + 2 ^ e)
    ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ x ∣ y ∧ ¬ y ∣ x) → T.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨B * A, ?_⟩
  intro n q hn ha hq hne
  dsimp only
  intro hv hs
  let b := ordCompl[q] (n.factorization 2)
  let m := 1 + 2 ^ b
  let S := (Finset.range (b + 1)).filter (fun d => ∃ p ∈ m.primeFactors,
      p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p ∧
      p ∣ 1 + 2 ^ d ∧ ∀ e < d, ¬ p ∣ 1 + 2 ^ e)
  change S.card ≤ B * A
  let chain := fun T : Finset ℕ => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ∣ y ∨ y ∣ x
  let family := fun x : ℕ => S.powerset.filter (fun T => chain T ∧ ∀ z ∈ T, z ∣ x)
  let rank := fun x : ℕ => (family x).sup Finset.card
  have att (x : ℕ) : ∃ T ∈ family x, T.card = rank x := by
    have he : ∅ ∈ family x := by simp [family, chain]
    exact (Finset.exists_mem_eq_sup (family x) ⟨∅, he⟩ Finset.card).imp fun T h => ⟨h.1, h.2.symm⟩
  have strict {x y : ℕ} (hy : y ∈ S) (hxy : x ∣ y) (hne' : x ≠ y) :
      rank x < rank y := by
    obtain ⟨T, hT, hcard⟩ := att x
    obtain ⟨hsub, hc, hd⟩ := Finset.mem_filter.mp hT
    have hyt : y ∉ T := fun h => hne' (Nat.dvd_antisymm hxy (hd y h))
    have hi : insert y T ∈ family y := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy (Finset.mem_powerset.mp hsub)), ?_, ?_⟩
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with rfl | hiT
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact False.elim (hij rfl)
          · exact Or.inr ((hd j hj).trans hxy)
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inl ((hd i hiT).trans hxy)
          · exact hc i hiT j hj hij
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact dvd_rfl
        · exact (hd z hz).trans hxy
    have hh : (insert y T).card ≤ rank y := Finset.le_sup hi
    rw [Finset.card_insert_of_notMem hyt, hcard] at hh
    exact hh
  have lim (x : ℕ) (hx : x ∈ S) : rank x ∈ Finset.Icc 1 A := by
    obtain ⟨T, hT, hc⟩ := att x
    have hsing : {x} ∈ family x := by simp [family, chain, hx]
    have hl : ({x} : Finset ℕ).card ≤ rank x := Finset.le_sup hsing
    obtain ⟨hsub, hchain, _⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_Icc.mpr ⟨by simpa using hl, hc ▸ hA n q hn ha hq hne hv hs T
      (Finset.mem_powerset.mp hsub) hchain⟩
  have him : (S.image rank).card ≤ A := by
    have hsub : S.image rank ⊆ Finset.Icc 1 A := Finset.image_subset_iff.mpr lim
    simpa using Finset.card_le_card hsub
  apply (Finset.card_le_mul_card_image S B (fun r _ => ?_)).trans (Nat.mul_le_mul_left B him)
  apply hB n q hn ha hq hne hv hs _ (Finset.filter_subset _ _)
  intro x hx y hy hne'
  obtain ⟨hx, hxr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy, hyr⟩ := Finset.mem_filter.mp hy
  exact ⟨fun h => (ne_of_lt (strict hy h hne')) (hxr.trans hyr.symm),
    fun h => (ne_of_lt (strict hx h hne'.symm)) (hyr.trans hxr.symm)⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R1_H2_R1_H1_R2
