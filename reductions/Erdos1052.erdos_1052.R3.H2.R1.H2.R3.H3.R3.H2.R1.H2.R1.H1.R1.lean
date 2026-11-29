import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H1_R1

/-- Each odd prime divisor receives a contribution from a successor factor. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors.erase 2, ∃ q ∈ n.primeFactors,
      q ≠ p ∧ p ∣ q ^ n.factorization q + 1

/-- Uniform bound on independent odd primes supplied by one component. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ q ∈ n.primeFactors, ∀ U ⊆ n.primeFactors.erase 2,
      (∀ p ∈ U, p ∣ q ^ n.factorization q + 1) →
      (∀ p ∈ U, ∀ r ∈ U, p ∣ r ^ n.factorization r + 1 → p = r) → U.card ≤ D

/-- Bound the size of a matching from outside suppliers to independent odd primes. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 10 ≤ n.primeFactors.card →
    ∀ U ⊆ n.primeFactors.erase 2, ∀ g : ℕ → ℕ, Set.InjOn g (↑U : Set ℕ) →
      (∀ p ∈ U, g p ∈ n.primeFactors ∧ g p ∉ U ∧ p ∣ g p ^ n.factorization (g p) + 1) →
      (∀ p ∈ U, ∀ r ∈ U, p ∣ r ^ n.factorization r + 1 → p = r) → U.card ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1.H1 := by
  classical
  rintro hs ⟨D, hd⟩ ⟨M, hm⟩
  refine ⟨M * D, ?_⟩
  intro n hn hk T hT hind
  have supply (p : ℕ) (hp : p ∈ T) := hs n hn p (hT hp)
  let g (p : ℕ) := if h : p ∈ T then (supply p h).choose else 0
  have spec (p : ℕ) (hp : p ∈ T) :
      g p ∈ n.primeFactors ∧ g p ∉ T ∧ p ∣ g p ^ n.factorization (g p) + 1 := by
    have h := (supply p hp).choose_spec
    simp only [g, dif_pos hp]
    exact ⟨h.1, fun hh => h.2.1 (hind p hp _ hh h.2.2).symm, h.2.2⟩
  let S := T.image g
  have pre (q : ℕ) (hq : q ∈ S) := Finset.mem_image.mp hq
  let r (q : ℕ) := if h : q ∈ S then (pre q h).choose else 0
  have rep (q : ℕ) (hq : q ∈ S) : r q ∈ T ∧ g (r q) = q := by
    simpa [r, hq] using (pre q hq).choose_spec
  let U := S.image r
  have sub : U ⊆ T := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (rep q hq).1
  have inj : Set.InjOn g (↑U : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨s, hss, rfl⟩ := Finset.mem_image.mp hb
    rw [(rep q hq).2, (rep s hss).2] at hab
    exact congrArg r hab
  have bound := hm n hn hk U (sub.trans hT) g inj (fun p hp =>
    ⟨(spec p (sub hp)).1, fun h => (spec p (sub hp)).2.1 (sub h), (spec p (sub hp)).2.2⟩)
    (fun p hp q hq => hind p (sub hp) q (sub hq))
  have size : S.card ≤ M := by
    have eqc : U.card = S.card := Finset.card_image_of_injOn (fun q hq s hss he =>
      (rep q hq).2.symm.trans ((congrArg g he).trans (rep s hss).2))
    omega
  let F := fun q => T.filter fun p => g p = q
  have cover : T ⊆ S.biUnion F := fun p hp =>
    Finset.mem_biUnion.mpr ⟨g p, Finset.mem_image_of_mem g hp, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  calc
    T.card ≤ (S.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ q ∈ S, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ S, D := Finset.sum_le_sum fun q hq => by
      have qmem := (spec _ (rep q hq).1).1
      rw [(rep q hq).2] at qmem
      apply hd n hn hk q qmem (F q) ((Finset.filter_subset _ _).trans hT)
      · intro p hp
        obtain ⟨ht, he⟩ := Finset.mem_filter.mp hp
        simpa only [← he] using (spec p ht).2.2
      · intro p hp s hss
        exact hind p (Finset.mem_filter.mp hp).1 s (Finset.mem_filter.mp hss).1
    _ = S.card * D := by simp
    _ ≤ M * D := Nat.mul_le_mul_right D size

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R1_H2_R1_H1_R1
