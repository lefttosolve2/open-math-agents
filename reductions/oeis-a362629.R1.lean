import OMAStatements.S_oeis_a362629

/-!
A finite extension criterion for A362629, starting with the 15-term
configuration from desk note 2441218. In fact the union constructed
below retains all members of the starting set.

The shifts for a new prime are 0 and x+1 for the old vertices x.
H2 tests local admissibility without any prime-tuples conjecture.
H3 is the remaining number-theoretic input, a restricted instance of
Dickson's conjecture. Compare Tao and Ziegler, arXiv:2301.10303, Thm 1.3.
This is a sufficient condition, not an assertion that the infinite-set
question requires every such finite configuration to be extendible.
-/

namespace OMA.R_oeis_a362629_R1
open OMA.S_oeis_a362629

/-- A seed at the first index beyond the published table of 14 terms. -/
def H1 : Prop :=
  ∃ S : Finset ℕ, S.card = 15 ∧ HasProperty (S : Set ℕ) ∧
    ∀ x ∈ S, 3 < x ∧ x ≤ 160169

/-- No prime divides at least one of the proposed forms at every input. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, HasProperty (S : Set ℕ) → (∀ x ∈ S, 3 < x) →
    ∀ p : ℕ, p.Prime → ∃ y : ℕ, ¬ p ∣ y ∧ ∀ x ∈ S, ¬ p ∣ y + x + 1

/-- Only one new vertex is needed at each finite stage. -/
def H3 : Prop :=
  ∀ S : Finset ℕ, HasProperty (S : Set ℕ) → (∀ x ∈ S, 3 < x) →
    15 ≤ (S.filter (· ≤ 160169)).card →
    (∀ p : ℕ, p.Prime → ∃ y : ℕ, ¬ p ∣ y ∧ ∀ x ∈ S, ¬ p ∣ y + x + 1) →
    ∃ q : ℕ, q ∉ S ∧ 3 < q ∧ q.Prime ∧ ∀ x ∈ S, (q + x + 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a362629.main := by
  rintro ⟨A, hcard, hA, hbounds⟩ localTest extend
  let V := {S : Finset ℕ // A ⊆ S ∧ HasProperty (S : Set ℕ) ∧ ∀ x ∈ S, 3 < x}
  have grow (S : V) : ∃ T : V, S.val ⊆ T.val ∧ S.val.card < T.val.card := by
    obtain ⟨sub, hp, large⟩ := S.property
    have hc : 15 ≤ (S.val.filter (· ≤ 160169)).card := by
      rw [← hcard]
      exact Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨sub hx, (hbounds x hx).2⟩
    obtain ⟨q, hnew, hq, prime, edges⟩ :=
      extend S.val hp large hc (localTest S.val hp large)
    have good : HasProperty (↑(insert q S.val : Finset ℕ) : Set ℕ) := by
      rw [Finset.coe_insert]
      constructor
      · rintro x (rfl | hx)
        · exact prime
        · exact hp.1 x hx
      · intro x hx y hy ne
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact (ne rfl).elim
        · exact edges y hy
        · rw [Nat.add_comm x]
          exact edges x hx
        · exact hp.2 x hx y hy ne
    have inc := Finset.subset_insert q S.val
    refine ⟨⟨insert q S.val, sub.trans inc, good, ?_⟩, inc, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact hq
      · exact large x h
    · change S.val.card < (insert q S.val).card
      rw [Finset.card_insert_of_notMem hnew]
      exact Nat.lt_succ_self _
  choose step hs using grow
  let f : ℕ → V := Nat.rec (motive := fun _ => V)
    ⟨A, Finset.Subset.refl A, hA, fun x hx => (hbounds x hx).1⟩ (fun _ => step)
  have mono : Monotone (fun i => (f i).val) :=
    monotone_nat_of_le_succ fun i => (hs (f i)).1
  have bigger : StrictMono (fun i => (f i).val.card) :=
    strictMono_nat_of_lt_succ fun i => (hs (f i)).2
  refine ⟨⋃ i, ((f i).val : Set ℕ), ?_, ?_, ?_⟩
  · intro finite
    let N := finite.toFinset.card
    have hle : (f (N+1)).val.card ≤ N := by
      apply Finset.card_le_card
      exact fun x hx => finite.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨N+1,hx⟩)
    exact (Nat.not_succ_le_self N) ((bigger.id_le (N+1)).trans hle)
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact (f i).property.2.1.1 x hi
  · intro x hx y hy hne
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    exact (f (max i j)).property.2.1.2 x (mono (le_max_left i j) hi)
      y (mono (le_max_right i j) hj) hne

end OMA.R_oeis_a362629_R1
