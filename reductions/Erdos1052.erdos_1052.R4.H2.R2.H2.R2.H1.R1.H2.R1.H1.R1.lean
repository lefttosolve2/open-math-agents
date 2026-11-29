import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R1_H2_R1

/-! Bound the deletion set by twice the size of a largest family of disjoint collision pairs. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1

open Finset

/-- A uniform bound on disjoint pairs of components witnessing odd prime collisions. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ M : Finset (Finset ℕ), (∀ e ∈ M, ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors,
      q ≠ r ∧ e = {q, r} ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
        p ∣ q ^ n.factorization q + 1 ∧ p ∣ r ^ n.factorization r + 1) →
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ B

/-- The endpoints of a maximal matching cover all edges of a finite graph. -/
def H2 : Prop :=
  ∀ (V : Finset ℕ) (E : Finset (Finset ℕ)) (B : ℕ),
    (∀ e ∈ E, e ⊆ V ∧ e.card = 2) →
    (∀ M ⊆ E, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) → M.card ≤ B) →
    ∃ t ⊆ V, t.card ≤ 2 * B ∧ ∀ e ∈ E, ∃ q ∈ e, q ∈ t

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨B, hB⟩ cover
  refine ⟨2 * B, fun n hn => ?_⟩
  let collision := fun e : Finset ℕ => ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors,
    q ≠ r ∧ e = {q, r} ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      p ∣ q ^ n.factorization q + 1 ∧ p ∣ r ^ n.factorization r + 1
  let E := n.primeFactors.powerset.filter collision
  have shape : ∀ e ∈ E, e ⊆ n.primeFactors ∧ e.card = 2 := by
    intro e he
    obtain ⟨hs, q, _, r, _, hne, rfl, _⟩ := mem_filter.mp he
    exact ⟨mem_powerset.mp hs, by simp [hne]⟩
  obtain ⟨t, ht, hsize, hits⟩ := cover n.primeFactors E B shape
    (fun M hM => hB n hn M fun e he => (mem_filter.mp (hM he)).2)
  refine ⟨t, ht, hsize, ?_⟩
  intro q hq r hr hne p hp hp2 hpq hpr
  obtain ⟨hqn, hqt⟩ := mem_sdiff.mp hq
  obtain ⟨hrn, hrt⟩ := mem_sdiff.mp hr
  have edge : {q, r} ∈ E := mem_filter.mpr
    ⟨mem_powerset.mpr (by
      intro x hx
      rcases mem_insert.mp hx with h | h
      · exact h.symm ▸ hqn
      · exact (mem_singleton.mp h).symm ▸ hrn), q, hqn, r, hrn, hne, rfl, p, hp, hp2, hpq, hpr⟩
  obtain ⟨x, hx, hxt⟩ := hits _ edge
  rcases mem_insert.mp hx with h | h
  · exact hqt (h ▸ hxt)
  · exact hrt (mem_singleton.mp h ▸ hxt)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R1_H2_R1_H1_R1
