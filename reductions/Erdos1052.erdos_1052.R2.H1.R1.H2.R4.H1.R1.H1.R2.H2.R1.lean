import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R2_H2_R1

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
    let T := S.filter (fun p => q ∣ p + 1)
    ∀ j : ℕ,
      let F := T.filter (fun p => (p + 1).factorization 2 = j)
      ((F.filter (fun p => p + 1 = 2 ^ j * q ^ (p + 1).factorization q)).image
        (fun p => (p + 1).factorization q)).card ≤ C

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
    let T := S.filter (fun p => q ∣ p + 1)
    ∀ j : ℕ,
      let F := T.filter (fun p => (p + 1).factorization 2 = j)
      (F.biUnion (fun p => (p + 1).primeFactors.erase 2 |>.erase q)).card ≤ C

def H3 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    let T := S.filter (fun p => q ∣ p + 1)
    ∀ p ∈ T, ∀ s ∈ T, ∀ r ∈ (p + 1).primeFactors, r ≠ 2 → r ≠ q →
      r ∣ s + 1 → p = s

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ huniq
  refine ⟨A + B, ?_⟩
  intro n q hn
  dsimp only
  intro hs hr ha hq ho hk hsq hforced hv j
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let T := S.filter (fun p => q ∣ p + 1)
  let F := T.filter (fun p => (p + 1).factorization 2 = j)
  let E := fun p : ℕ => (p + 1).factorization q
  let good := fun p : ℕ => p + 1 = 2 ^ j * q ^ E p
  let U := F.biUnion (fun p => (p + 1).primeFactors.erase 2 |>.erase q)
  have h1 : ((F.filter good).image E).card ≤ A :=
    hA n q hn hs hr ha hq ho hk hsq hforced hv j
  have h2 : U.card ≤ B := hB n q hn hs hr ha hq ho hk hsq hforced hv j
  have h3 := huniq n q hn hs hr ha hq ho hk hsq hforced hv
  have hg : (F.filter good).card ≤ A := by
    rw [Finset.card_image_of_injOn] at h1
    · exact h1
    · intro p hp s hmem he
      have ep : p + 1 = 2 ^ j * q ^ E p := (Finset.mem_filter.mp hp).2
      have es : s + 1 = 2 ^ j * q ^ E s := (Finset.mem_filter.mp hmem).2
      rw [he] at ep
      omega
  have witness : ∀ p ∈ F.filter (fun p => ¬ good p),
      ∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r ≠ q := by
    intro p hp
    obtain ⟨hf, hbad⟩ := Finset.mem_filter.mp hp
    by_contra! h
    apply hbad
    have sub : (p + 1).primeFactors ⊆ {2, q} := by
      intro r hr
      simpa using (or_iff_not_imp_left.mpr (h r hr))
    have eqn := Finset.prod_subset (f := fun r => r ^ (p + 1).factorization r) sub
      (fun r _ hnot => by
        have hz : (p + 1).factorization r = 0 := by
          exact Finsupp.notMem_support_iff.mp hnot
        simp [hz])
    rw [← Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p), Finset.prod_insert (by simpa using Ne.symm ho),
      Finset.prod_singleton, (Finset.mem_filter.mp hf).2] at eqn
    exact eqn
  choose g hmem hne using witness
  have hb : (F.filter (fun p => ¬ good p)).card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun p => if h : p ∈ F.filter (fun p => ¬ good p) then g p h else 0)
    · intro p hp
      change p ∈ F.filter (fun p => ¬ good p) at hp
      simp only [dif_pos hp]
      exact Finset.mem_biUnion.mpr ⟨p, (Finset.mem_filter.mp hp).1,
        Finset.mem_erase.mpr ⟨(hne p hp).2, Finset.mem_erase.mpr ⟨(hne p hp).1, hmem p hp⟩⟩⟩
    · intro p hp s hmems he
      change p ∈ F.filter (fun p => ¬ good p) at hp
      change s ∈ F.filter (fun p => ¬ good p) at hmems
      simp only [dif_pos hp, dif_pos hmems] at he
      apply h3 p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1 s
        (Finset.mem_filter.mp (Finset.mem_filter.mp hmems).1).1 _ (hmem p hp) (hne p hp).1 (hne p hp).2
      rw [he]
      exact Nat.dvd_of_mem_primeFactors (hmem s hmems)
  change F.card ≤ A + B
  rw [← Finset.card_filter_add_card_filter_not good]
  exact Nat.add_le_add hg (hb.trans h2)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R2_H2_R1
