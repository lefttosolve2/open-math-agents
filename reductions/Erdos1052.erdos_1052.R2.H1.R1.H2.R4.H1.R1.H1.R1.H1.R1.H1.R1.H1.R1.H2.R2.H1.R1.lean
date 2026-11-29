import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2

/-! A greedy partition into intervals whose left endpoints successively double. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    let F := (1 + q ^ k).primeFactors.filter (fun p => q ∣ p + 1)
    ∀ d ∈ F.image (fun p => orderOf (q : ZMod p)), ∀ T : Finset ℕ,
      T ⊆ F.filter (fun p => orderOf (q : ZMod p) = d) →
      StrictMonoOn (fun p : ℕ => (p + 1).factorization q) (T : Set ℕ) →
      (∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x ≤ y) → T.card ≤ C

def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    let F := (1 + q ^ k).primeFactors.filter (fun p => q ∣ p + 1)
    ∀ d ∈ F.image (fun p => orderOf (q : ZMod p)), ∀ T : Finset ℕ,
      T ⊆ F.filter (fun p => orderOf (q : ZMod p) = d) →
      StrictMonoOn (fun p : ℕ => (p + 1).factorization q) (T : Set ℕ) →
      ∀ b : ℕ, (∀ x ∈ T, b ≤ x ∧ x < 2 * b) → T.card ≤ C

lemma cover_bound (T : Finset ℕ) (A B : ℕ)
    (far : ∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, x < y → 2 * x ≤ y) → U.card ≤ A)
    (near : ∀ U ⊆ T, ∀ b : ℕ, (∀ x ∈ U, b ≤ x ∧ x < 2 * b) → U.card ≤ B)
    (pos : ∀ x ∈ T, 0 < x) : T.card ≤ A * B := by
  classical
  let rec pack (U : Finset ℕ) (sub : U ⊆ T) :
      ∃ V ⊆ U, (∀ x ∈ V, ∀ y ∈ V, x < y → 2 * x ≤ y) ∧ U.card ≤ V.card * B := by
    by_cases ne : U.Nonempty
    · let b := U.min' ne
      have hb : b ∈ U := U.min'_mem ne
      let W := U.filter (fun x => 2 * b ≤ x)
      let L := U.filter (fun x => x < 2 * b)
      have ws : W ⊆ U := Finset.filter_subset _ _
      have ls : L ⊆ U := Finset.filter_subset _ _
      have bp := pos b (sub hb)
      have bw : b ∉ W := by
        intro h
        have hh := (Finset.mem_filter.mp h).2
        omega
      have smaller : W.card < U.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨ws, fun e => bw (e ▸ hb)⟩)
      obtain ⟨V, vs, sep, count⟩ := pack W (ws.trans sub)
      have bn : b ∉ V := fun h => bw (vs h)
      have big (x) (hx : x ∈ V) : 2 * b ≤ x := (Finset.mem_filter.mp (vs hx)).2
      refine ⟨insert b V, Finset.insert_subset hb (vs.trans ws), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx <;>
          rcases Finset.mem_insert.mp hy with rfl | hy
        · omega
        · exact big _ hy
        · have := big _ hx
          omega
        · exact sep _ hx _ hy hxy
      · have hl := near L (ls.trans sub) b (fun x hx =>
          ⟨U.min'_le x (ls hx), (Finset.mem_filter.mp hx).2⟩)
        have split : U ⊆ L ∪ W := by
          intro x hx
          by_cases h : x < 2 * b
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,le_of_not_gt h⟩)
        have total := (Finset.card_le_card split).trans (Finset.card_union_le L W)
        rw [Finset.card_insert_of_notMem bn, Nat.add_mul]
        omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  termination_by U.card
  obtain ⟨V,vs,sep,h⟩ := pack T (by rfl)
  exact h.trans (Nat.mul_le_mul_right B (far V vs sep))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨A * B, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hsq hf hv d hd T ht mono
  apply cover_bound T A B
  · intro U sub
    exact hA n q hn hs hr ha hq ho hk hsq hf hv d hd U (sub.trans ht) (mono.mono sub)
  · intro U sub
    exact hB n q hn hs hr ha hq ho hk hsq hf hv d hd U (sub.trans ht) (mono.mono sub)
  · intro x hx
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp
      (Finset.mem_filter.mp (ht hx)).1).1).pos

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H1_R1
