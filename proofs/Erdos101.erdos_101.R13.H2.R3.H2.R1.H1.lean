import OMAReductions.R_Erdos101_erdos_101_R13_H2_R3_H2_R1
import Mathlib

-- Proof of Erdos101.erdos_101.R13.H2.R3.H2.R1.H1
-- Credit: @joffewilliam

/-!
# Proof of Rainbow-Preserving Minimum-Degree Core Peeling (`R13.H2.R3.H2.R1.H1`)

Original proof of `OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1.H1`:

Set `U = P0 ∪ P1 ∪ P2 ∪ P3` and threshold `τ = (3 / 64) * η * |U|`.
By strong induction on `|A|` over subsets `A ⊆ U` and `M ⊆ Q` satisfying:
- every `q ∈ M` has its 4 incident points `(U.filter (inc · q)) ⊆ A` (so intersecting `A` with each
  `Pi` preserves exact 1-point incidence on every `q ∈ M`), and
- the linear budget invariant `(Q.card : ℝ) - (M.card : ℝ) ≤ τ * ((U.card : ℝ) - (A.card : ℝ))`,
we iteratively delete any point `p₀ ∈ A` of `M`-degree strictly below `τ` together with all
`q ∈ M` incident to `p₀`. At termination, every surviving `p ∈ A'` has `deg_{M'}(p) ≥ τ`,
`P_i' = P_i ∩ A'` retains exact 1-point incidence on every `q ∈ M'`, and
`|M'| ≥ |Q| - τ * |U| ≥ (3 / 64) * η * |U|^2`.
-/

namespace OMA.Proof_Erdos101_R13_H2_R3_H2_R1_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

lemma peel_rainbow_ind (P0 P1 P2 P3 Q : Finset ℝ²) (τ : ℝ) :
    let U := P0 ∪ P1 ∪ P2 ∪ P3
    ∀ m : ℕ, ∀ (A M : Finset ℝ²),
      A.card = m → A ⊆ U → M ⊆ Q →
      (∀ q ∈ M,
        P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A ∧ P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A ∧
        P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A ∧ P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A) →
      (Q.card : ℝ) - (M.card : ℝ) ≤ τ * ((U.card : ℝ) - (A.card : ℝ)) →
      ∃ (A' M' : Finset ℝ²), A' ⊆ A ∧ M' ⊆ M ∧
        (∀ q ∈ M',
          P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A' ∧ P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A' ∧
          P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A' ∧ P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A') ∧
        (Q.card : ℝ) - (M'.card : ℝ) ≤ τ * ((U.card : ℝ) - (A'.card : ℝ)) ∧
        (∀ p ∈ A', τ ≤ ((M'.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card : ℝ)) := by
  intro U m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A M hm hAU hMQ htrace hinv
    by_cases hlow : ∃ p ∈ A, ((M.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card : ℝ) < τ
    · obtain ⟨p₀, hp₀, hlt⟩ := hlow
      set A' := A.erase p₀
      set M' := M.filter (fun q => ¬ (p₀ 0 * q 0 + p₀ 1 * q 1 = 1))
      have hdrop : A'.card + 1 = A.card := Finset.card_erase_add_one hp₀
      have hm' : A'.card < m := by omega
      have hsplit : (M.filter (fun q => p₀ 0 * q 0 + p₀ 1 * q 1 = 1)).card + M'.card = M.card :=
        Finset.card_filter_add_card_filter_not (s := M) (p := fun q => p₀ 0 * q 0 + p₀ 1 * q 1 = 1)
      have hsplitR : ((M.filter (fun q => p₀ 0 * q 0 + p₀ 1 * q 1 = 1)).card : ℝ) + (M'.card : ℝ) = (M.card : ℝ) := by
        exact_mod_cast hsplit
      have hdropR : (A'.card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast hdrop
      have hinv' : (Q.card : ℝ) - (M'.card : ℝ) ≤ τ * ((U.card : ℝ) - (A'.card : ℝ)) := by
        rw [← hdropR] at hinv; linarith
      have hsub_part : ∀ (X : Finset ℝ²) (q : ℝ²), q ∈ M' →
          X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A → X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A' := by
        intro X q hq hsub p hp
        have hnot : ¬ (p₀ 0 * q 0 + p₀ 1 * q 1 = 1) := (Finset.mem_filter.mp hq).2
        have hpq : p 0 * q 0 + p 1 * q 1 = 1 := (Finset.mem_filter.mp hp).2
        have hpne : p ≠ p₀ := fun h => hnot (h ▸ hpq)
        exact Finset.mem_erase.mpr ⟨hpne, hsub hp⟩
      have htrace' : ∀ q ∈ M',
          P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A' ∧ P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A' ∧
          P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A' ∧ P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A' := by
        intro q hq
        have ht := htrace q (Finset.mem_filter.mp hq).1
        exact ⟨hsub_part P0 q hq ht.1, hsub_part P1 q hq ht.2.1,
          hsub_part P2 q hq ht.2.2.1, hsub_part P3 q hq ht.2.2.2⟩
      obtain ⟨Af, Mf, hAf, hMf, htrf, hinvf, hdegf⟩ :=
        ih _ hm' A' M' rfl ((Finset.erase_subset p₀ A).trans hAU)
          ((Finset.filter_subset _ M).trans hMQ) htrace' hinv'
      exact ⟨Af, Mf, hAf.trans (Finset.erase_subset p₀ A),
        hMf.trans (Finset.filter_subset _ M), htrf, hinvf, hdegf⟩
    · push Not at hlow
      exact ⟨A, M, Finset.Subset.rfl, Finset.Subset.rfl, htrace, hinv, hlow⟩

end OMA.Proof_Erdos101_R13_H2_R3_H2_R1_H1

open EuclideanGeometry Finset OMA.Proof_Erdos101_R13_H2_R3_H2_R1_H1
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1.H1 := by
  intro η hη _ P0 P1 P2 P3 Q hd01 hd02 hd03 hd12 hd13 hd23 hrb hQge
  dsimp only at *
  set U := P0 ∪ P1 ∪ P2 ∪ P3
  have hUcard : U.card = P0.card + P1.card + P2.card + P3.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hd01]
    · exact Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  set τ : ℝ := (3 / 64 : ℝ) * η * (U.card : ℝ)
  have htr0 : ∀ q ∈ Q,
      P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ U ∧ P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ U ∧
      P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ U ∧ P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ U := by
    intro q _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp; simp [U, (Finset.mem_filter.mp hp).1]
    · intro p hp; simp [U, (Finset.mem_filter.mp hp).1]
    · intro p hp; simp [U, (Finset.mem_filter.mp hp).1]
    · intro p hp; simp [U, (Finset.mem_filter.mp hp).1]
  have hinv0 : (Q.card : ℝ) - (Q.card : ℝ) ≤ τ * ((U.card : ℝ) - (U.card : ℝ)) := by simp
  obtain ⟨A', Q', hA'U, hQ'Q, htr', hinv', hdeg'⟩ :=
    peel_rainbow_ind P0 P1 P2 P3 Q τ U.card U Q rfl Finset.Subset.rfl Finset.Subset.rfl htr0 hinv0
  set P0' := P0 ∩ A'
  set P1' := P1 ∩ A'
  set P2' := P2 ∩ A'
  set P3' := P3 ∩ A'
  have hunion' : P0' ∪ P1' ∪ P2' ∪ P3' = A' := by
    ext p
    simp only [P0', P1', P2', P3', Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
    · intro hpA
      have hpU := hA'U hpA
      simp only [U, Finset.mem_union] at hpU
      rcases hpU with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl ⟨h, hpA⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨h, hpA⟩))
      · exact Or.inl (Or.inr ⟨h, hpA⟩)
      · exact Or.inr ⟨h, hpA⟩
  have hfil_eq : ∀ {X : Finset ℝ²} {q : ℝ²}, X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) ⊆ A' →
      (X ∩ A').filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) = X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) := by
    intro X q hsub
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨⟨hX, _⟩, hinc⟩ => ⟨hX, hinc⟩,
      fun ⟨hX, hinc⟩ => ⟨⟨hX, hsub (Finset.mem_filter.mpr ⟨hX, hinc⟩)⟩, hinc⟩⟩
  have hQ'ge : (3 / 64 : ℝ) * η * ((P0.card + P1.card + P2.card + P3.card : ℕ) : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
    rw [← hUcard] at hQge ⊢
    have hτnn : (0 : ℝ) ≤ τ := by dsimp only [τ]; positivity
    have hprod_nn : (0 : ℝ) ≤ τ * (A'.card : ℝ) := mul_nonneg hτnn (Nat.cast_nonneg _)
    dsimp only [τ] at hinv' hprod_nn
    nlinarith
  refine ⟨P0', P1', P2', P3', Q',
    Finset.inter_subset_left, Finset.inter_subset_left,
    Finset.inter_subset_left, Finset.inter_subset_left, hQ'Q, hQ'ge, ?_, ?_⟩
  · intro q hq
    have hqQ := hQ'Q hq
    have htrq := htr' q hq
    have hrbq := hrb q hqQ
    exact ⟨by rw [hfil_eq htrq.1]; exact hrbq.1,
      by rw [hfil_eq htrq.2.1]; exact hrbq.2.1,
      by rw [hfil_eq htrq.2.2.1]; exact hrbq.2.2.1,
      by rw [hfil_eq htrq.2.2.2]; exact hrbq.2.2.2⟩
  · intro p hp
    rw [hunion'] at hp
    simpa [τ, hUcard] using hdeg' p hp
