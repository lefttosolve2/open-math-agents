import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R3

/-! A uniform rank on the residue class one modulo three extends across the exceptional primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R3_H2_R1

open scoped Classical BigOperators

-- Every prime congruent to two modulo three contributes a factor of three
-- on the left. The squarefree support contributes at most one on the right.
def H1 : Prop :=
  ∀ (d b c : ℕ) (T : Finset ℕ), 0 < d → 0 < c →
    (∀ p ∈ T, p.Prime) →
    c * (∏ p ∈ T, (1 + p)) = 2 ^ b * d * (∏ p ∈ T, p) →
    (T.filter (fun p => p % 3 ≠ 1)).card ≤ d + 2

-- Within the remaining residue class only odd dyadic exponents occur.
def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ D : ℕ, ∀ a : ℕ, max 5 k ≤ a → ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ D) ∧
        ∀ p ∈ T, ∀ q ∈ T, p % 3 = 1 → q % 3 = 1 → (∃ j : ℕ, p + 1 = 2 ^ j * q) → rank q < rank p
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R3.H2 := by
  classical
  intro count core d k ho hd hlo hhi hone hno
  obtain ⟨B, bound⟩ := core d k ho hd hlo hhi hone hno
  refine ⟨((d + 2) + (d + 2)) * (B + 1) + B, ?_⟩
  intro a ha T hp bal
  obtain ⟨r, hr, drop⟩ := bound a ha T hp bal
  let E := T.filter (fun p => p % 3 ≠ 1)
  have size : E.card ≤ d + 2 :=
    count d _ _ T (by omega) (by positivity) (fun p h => (hp p h).1) bal
  let lo (p : ℕ) := E.filter (fun x => x < p)
  let hi (p : ℕ) := E.filter (fun x => x ≤ p)
  refine ⟨fun p => ((lo p).card + (hi p).card) * (B+1) + r p, ?_, ?_⟩
  · intro p h
    apply Nat.add_le_add _ (hr p h)
    apply Nat.mul_le_mul_right
    exact Nat.add_le_add ((Finset.card_le_card (Finset.filter_subset _ _)).trans size)
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans size)
  · intro p h q hq edge
    obtain ⟨j, hj⟩ := edge
    have plt := (hp p h).1.odd_of_ne_two (hp p h).2.1
    have qlt := (hp q hq).1.odd_of_ne_two (hp q hq).2.1
    have hlt : q < p := by
      cases j with
      | zero =>
        simp at hj
        obtain ⟨u, hu⟩ := plt
        obtain ⟨v, hv⟩ := qlt
        omega
      | succ j =>
        have pos : 0 < 2 ^ j := by positivity
        have two := (hp q hq).1.two_le
        rw [pow_succ] at hj
        nlinarith [Nat.mul_le_mul_right q (show 1 ≤ 2 ^ j by omega)]
    have inc : hi q ⊆ lo p := by
      intro x hx
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hm, lt_of_le_of_lt he hlt⟩
    have sub (x : ℕ) : lo x ⊆ hi x := by
      intro y hy
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hm, le_of_lt he⟩
    have strict (x : ℕ) (hx : x ∈ E) : (lo x).card < (hi x).card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨sub x, fun eq => ?_⟩
      have mem : x ∈ hi x := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
      exact (lt_irrefl x) (Finset.mem_filter.mp (eq.symm ▸ mem : x ∈ lo x)).2
    have h₁ := Finset.card_le_card (sub q)
    have h₂ := Finset.card_le_card inc
    have h₃ := Finset.card_le_card (sub p)
    by_cases good : p % 3 = 1 ∧ q % 3 = 1
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (by omega))
        (drop p h q hq good.1 good.2 ⟨j, hj⟩)
    · have jump : (lo q).card + (hi q).card + 1 ≤ (lo p).card + (hi p).card := by
        by_cases ep : p % 3 = 1
        · have := strict q (Finset.mem_filter.mpr ⟨hq, fun eq => good ⟨ep, eq⟩⟩)
          omega
        · have := strict p (Finset.mem_filter.mpr ⟨h, ep⟩)
          omega
      have big := Nat.mul_le_mul_right (B+1) jump
      rw [Nat.succ_mul] at big
      have := hr q hq
      dsimp only
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R3_H2_R3_H2_R1
