import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2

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
      T.card ≤ C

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
      AntitoneOn (fun p : ℕ => (p + 1).factorization q) (T : Set ℕ) →
      (T.image (fun p => (p + 1).factorization q)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨(A + 1) * B, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hsq hf hv d hd
  let F := (1 + q ^ n.factorization q).primeFactors.filter (fun p => q ∣ p + 1)
  let P := F.filter (fun p => orderOf (q : ZMod p) = d)
  let v := fun p : ℕ => (p + 1).factorization q
  have inc : ∀ T ⊆ P, StrictMonoOn v (T : Set ℕ) → T.card ≤ A :=
    hA n q hn hs hr ha hq ho hk hsq hf hv d hd
  have dec : ∀ T ⊆ P, AntitoneOn v (T : Set ℕ) → (T.image v).card ≤ B :=
    hB n q hn hs hr ha hq ho hk hsq hf hv d hd
  let chains : Finset (Finset ℕ) := P.powerset.filter (fun (T : Finset ℕ) => StrictMonoOn v (T : Set ℕ))
  let below : ℕ → Finset (Finset ℕ) := fun x : ℕ => chains.filter (fun T => ∀ z ∈ T, z < x ∧ v z < v x)
  let rank := fun x => (below x).sup Finset.card
  have emptyMem (x : ℕ) : ∅ ∈ below x := by
    simp [below, chains, StrictMonoOn]
  have bounded (x : ℕ) : rank x ≤ A := by
    apply Finset.sup_le
    intro T hT
    obtain ⟨hc, _⟩ := Finset.mem_filter.mp hT
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hc
    exact inc T (Finset.mem_powerset.mp hp) hm
  have rises {x y : ℕ} (hx : x ∈ P) (hxy : x < y) (hval : v x < v y) :
      rank x < rank y := by
    obtain ⟨T, hT, he⟩ := Finset.exists_mem_eq_sup (s := below x) ⟨_, emptyMem x⟩ Finset.card
    obtain ⟨hc, hb⟩ := Finset.mem_filter.mp hT
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hc
    have hnew : insert x T ∈ below y := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx (Finset.mem_powerset.mp hp)), ?_⟩
        intro a aM b bM hab
        rcases Finset.mem_insert.mp aM with rfl | hat <;>
          rcases Finset.mem_insert.mp bM with rfl | hbt
        · exact False.elim (lt_irrefl _ hab)
        · exact False.elim (lt_asymm hab (hb _ hbt).1)
        · exact (hb _ hat).2
        · exact hm hat hbt hab
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨hxy, hval⟩
        · exact ⟨lt_trans (hb _ hz).1 hxy, lt_trans (hb _ hz).2 hval⟩
    have hle := Finset.le_sup (f := Finset.card) hnew
    have hnot : x ∉ T := fun hxT => lt_irrefl x (hb x hxT).1
    change (below x).sup Finset.card < (below y).sup Finset.card
    rw [he]
    simpa [Finset.card_insert_of_notMem hnot, Nat.succ_le_iff] using hle
  let layer := fun j => P.filter (fun x => rank x = j)
  have layerBound (j : ℕ) : ((layer j).image v).card ≤ B := by
    apply dec _ (Finset.filter_subset _ _)
    intro x hx y hy hxy
    obtain ⟨hxP, hxj⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hyj⟩ := Finset.mem_filter.mp hy
    by_contra! h
    have hlt : x < y := lt_of_le_of_ne hxy (fun e => (ne_of_lt h) (congrArg v e))
    have := rises hxP hlt h
    omega
  have cover : P.image v ⊆ (Finset.range (A + 1)).biUnion (fun j => (layer j).image v) := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_biUnion.mpr ⟨rank x, Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded x)),
      Finset.mem_image_of_mem v (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (A + 1), B := Finset.sum_le_sum (fun j _ => layerBound j)
    _ = _ := by simp

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2
