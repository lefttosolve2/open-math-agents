import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H2_R1_H1_R1

-- Uniform length of multiplicatively separated sequences of least factors.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ T : Finset ℕ,
    (∀ q ∈ T, ∃ d ∈ n.divisors, ¬ d.Prime ∧ d % 3 = 1 ∧
      n.factorization (2 * d - 1) = 1 ∧ d.minFac = q) →
    (∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x < y) → T.card ≤ K

-- Uniform concentration inside a single multiplicative interval.
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ a : ℕ,
    ((n.divisors.filter (fun d => ¬ d.Prime ∧ d % 3 = 1 ∧
      n.factorization (2 * d - 1) = 1 ∧ a ≤ d.minFac ∧ d.minFac ≤ 2 * a)).image
      Nat.minFac).card ≤ L

lemma packing_bound (K L : ℕ) (S : Finset ℕ)
    (pack : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x < y) → T.card ≤ K)
    (localBound : ∀ a, (S.filter (fun x => a ≤ x ∧ x ≤ 2 * a)).card ≤ L) :
    S.card ≤ K * L := by
  induction K generalizing S with
  | zero =>
    by_contra! h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by simpa using h)
    have hs := pack {a} (by simpa using ha) (by simp)
    simp at hs
  | succ K ih =>
    by_cases h : S.Nonempty
    · let a := S.min' h
      have ha : a ∈ S := S.min'_mem h
      have hlo : ∀ x ∈ S, a ≤ x := fun x hx => S.min'_le x hx
      let U := S.filter (fun x => 2 * a < x)
      have hu := ih U (by
        intro T hT hsep
        have high : ∀ x ∈ T, 2 * a < x := fun x hx => (Finset.mem_filter.mp (hT hx)).2
        have fresh : a ∉ T := by
          intro hm
          have := high a hm
          omega
        have hb := pack (insert a T) (Finset.insert_subset ha (hT.trans (Finset.filter_subset _ _))) (by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx
          · rcases Finset.mem_insert.mp hy with rfl | hy
            · omega
            · exact high y hy
          · rcases Finset.mem_insert.mp hy with rfl | hy
            · have := high x hx
              omega
            · exact hsep x hx y hy hxy)
        rw [Finset.card_insert_of_notMem fresh] at hb
        omega) (by
          intro b
          exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))) (localBound b))
      have cover : S ⊆ U ∪ S.filter (fun x => a ≤ x ∧ x ≤ 2 * a) := by
        intro x hx
        by_cases hh : 2 * a < x
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hh⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hlo x hx, by omega⟩)
      exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
        (by simpa [Nat.succ_mul] using Nat.add_le_add hu (localBound a)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨K * L, fun n hn => packing_bound K L _ ?_ ?_⟩
  · intro T hT
    apply hK n hn T
    intro q hq
    obtain ⟨d, hd, he⟩ := Finset.mem_image.mp (hT hq)
    obtain ⟨hm, hp, hr, hv⟩ := Finset.mem_filter.mp hd
    exact ⟨d, hm, hp, hr, hv, he⟩
  · intro a
    apply le_trans (Finset.card_le_card ?_) (hL n hn a)
    intro q hq
    obtain ⟨hq, lo, hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hm, hp, hr, hv⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hm, hp, hr, hv, lo, hi⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R1_H2_R1_H1_R1
