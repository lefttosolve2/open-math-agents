import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R2

open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ d : ℕ, ∀ L ⊆ T.filter (fun p => orderOf (2 : ZMod p) = d),
        (∀ x ∈ L, ∀ y ∈ L, x < y → x ^ 2 < y) → L.card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ d m : ℕ, ((T.filter (fun p => orderOf (2 : ZMod p) = d)).filter
        (fun p => m ≤ p ∧ p ≤ m ^ 2)).card ≤ K

lemma cover_bound (A B : ℕ) (X : Finset ℕ)
    (pack : ∀ L ⊆ X, (∀ x ∈ L, ∀ y ∈ L, x < y → x ^ 2 < y) → L.card ≤ A)
    (localBound : ∀ m : ℕ, (X.filter (fun p => m ≤ p ∧ p ≤ m ^ 2)).card ≤ B) :
    X.card ≤ A * B := by
  classical
  induction A generalizing X with
  | zero =>
    by_contra! h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by simpa using h)
    have := pack {x} (by simpa) (by simp)
    simp at this
  | succ A ih =>
    by_cases h : X.Nonempty
    · let m := X.min' h
      have hm : m ∈ X := X.min'_mem h
      have hmin : ∀ x ∈ X, m ≤ x := fun x hx => X.min'_le x hx
      have hs : m ≤ m ^ 2 := by simpa [pow_two] using Nat.le_mul_self m
      let Y := X.filter (fun p => m ^ 2 < p)
      have hY (y) (hy : y ∈ Y) := Finset.mem_filter.mp hy
      have bound : Y.card ≤ A * B := by
        apply ih
        · intro L hL hsep
          have hmL : m ∉ L := fun hh => (Nat.not_lt_of_ge hs) (hY m (hL hh)).2
          have hv := pack (insert m L) (Finset.insert_subset hm
            (fun y hy => (hY y (hL hy)).1)) (by
              intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hx
              · rcases Finset.mem_insert.mp hy with rfl | hy
                · omega
                · exact (hY y (hL hy)).2
              · rcases Finset.mem_insert.mp hy with rfl | hy
                · exact False.elim ((Nat.not_lt_of_ge (hmin x (hY x (hL hx)).1)) hxy)
                · exact hsep x hx y hy hxy)
          rw [Finset.card_insert_of_notMem hmL] at hv
          omega
        · intro r
          exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))) (localBound r)
      have cover : X ⊆ X.filter (fun p => m ≤ p ∧ p ≤ m ^ 2) ∪ Y := by
        intro x hx
        by_cases hh : x ≤ m ^ 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hmin x hx, hh⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
      have hv := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
      have hl := localBound m
      rw [Nat.succ_mul]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro pack windows c hc hp
  obtain ⟨A, hA⟩ := pack c hc hp
  obtain ⟨B, hB⟩ := windows c hc hp
  refine ⟨A * B, ?_⟩
  intro t S a b u ha hcard hsub hprime heq T d
  exact cover_bound A B _ (hA t S ha hcard hsub hprime heq d)
    (hB t S ha hcard hsub hprime heq d)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H2_R2
